import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part64
import Submission.ConwayDiagram.SharedPL.Part70

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem extruded_upper_cone_and_slab_extension : BoxTetExtensionSpec →
    ∀ (R₀ z_0 z_cut z_hi y_L y_R : ℝ) (v_top : R3)
      (L_low : List (Tet3 × Tet3))
      (Φ_low Φ_low_inv : R3 → R3)
      (domTris_cut tgtTris_cut : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (φ_cut φ_cut_inv : ℝ × ℝ → ℝ × ℝ),
      2 < R₀ →
      z_0 < z_cut →
      z_cut < z_hi →
      z_hi < v_top 2 →
      |v_top 0| < R₀ / 2 →
      |v_top 1| < R₀ / 2 →
      |y_L| < R₀ / 2 →
      |y_R| < R₀ / 2 →
      IsSlabTetBijection R₀ z_0 z_cut L_low Φ_low Φ_low_inv →
      (∀ p ∈ closedSquare2 R₀,
        Φ_low (liftPt2D z_0 p) = liftPt2D z_0 p ∧
        Φ_low_inv (liftPt2D z_0 p) = liftPt2D z_0 p ∧
        Φ_low (liftPt2D z_cut p) = liftPt2D z_cut (φ_cut p) ∧
        Φ_low_inv (liftPt2D z_cut p) = liftPt2D z_cut (φ_cut_inv p)) →
      IsPairedTri2D (closedSquare2 R₀) domTris_cut tgtTris_cut φ_cut φ_cut_inv →
      (∀ k : Fin 6,
        let s_rim := (vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])
        (∃ d ∈ domTris_cut,
          segment ℝ s_rim.1 s_rim.2 ∈
            ({segment ℝ d.1 d.2.1, segment ℝ d.2.1 d.2.2, segment ℝ d.2.2 d.1} :
              Set (Set (ℝ × ℝ)))) ∧
        (∃ u ∈ tgtTris_cut,
          segment ℝ s_rim.1 s_rim.2 ∈
            ({segment ℝ u.1 u.2.1, segment ℝ u.2.1 u.2.2, segment ℝ u.2.2 u.1} :
              Set (Set (ℝ × ℝ)))) ∧
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          φ_cut ((1 - α) • s_rim.1 + α • s_rim.2) = (1 - α) • s_rim.1 + α • s_rim.2 ∧
          φ_cut_inv ((1 - α) • s_rim.1 + α • s_rim.2) = (1 - α) • s_rim.1 + α • s_rim.2) →
      ∃ Φ Φ_inv : R3 → R3,
        IsGlobalPLHomeoR3 Φ Φ_inv ∧
        (∀ x : R3, x ∉ openBox3D R₀ z_0 (v_top 2 + 1) → Φ x = x ∧ Φ_inv x = x) ∧
        (∀ x ∈ box3D R₀ z_0 z_cut, Φ x = Φ_low x ∧ Φ_inv x = Φ_low_inv x) ∧
        (∀ E : Set (ℝ × ℝ), E ⊆ closedSquare2 R₀ →
          Φ '' {y : R3 | z_cut ≤ y 2 ∧ y 2 ≤ z_hi ∧ (y 0, y 1) ∈ E} =
            {y : R3 | z_cut ≤ y 2 ∧ y 2 ≤ z_hi ∧ (y 0, y 1) ∈ φ_cut '' E} ∧
          Φ '' coneSet3D v_top (liftPt2D z_hi '' E) =
            coneSet3D v_top (liftPt2D z_hi '' (φ_cut '' E))) :=
by
  classical
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hLift0 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 0 = p.1 := fun _ _ => rfl
  have hLift1 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 1 = p.2 := fun _ _ => rfl
  have hLift2 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 2 = z := fun _ _ => rfl
  have hEqR3 : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2; ext i; fin_cases i; exact h0; exact h1; exact h2
  have hLiftXY : ∀ x : R3, liftPt2D (x 2) (x 0, x 1) = x :=
    fun _ => hEqR3 rfl rfl rfl
  have hNormMkR3 : ∀ a b c : ℝ, ‖BraidClosure.mkR3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    intro a b c
    have hsq : ‖BraidClosure.mkR3 a b c‖ ^ 2 =
        ∑ i : Fin 3, ‖(BraidClosure.mkR3 a b c).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (BraidClosure.mkR3 a b c)
    rw [Fin.sum_univ_three] at hsq
    simpa [BraidClosure.mkR3, Real.norm_eq_abs, sq_abs, add_assoc] using hsq
  have hInnerExpand : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring

  
  have hCrossTriple : ∀ u₁ u₂ u₃ : R3,
      inner ℝ (crossR3 u₂ u₃) u₁ = det3Vec u₁ u₂ u₃ ∧
      inner ℝ (crossR3 u₂ u₃) u₂ = 0 ∧
      inner ℝ (crossR3 u₂ u₃) u₃ = 0 ∧
      inner ℝ (crossR3 u₃ u₁) u₁ = 0 ∧
      inner ℝ (crossR3 u₃ u₁) u₂ = det3Vec u₁ u₂ u₃ ∧
      inner ℝ (crossR3 u₃ u₁) u₃ = 0 ∧
      inner ℝ (crossR3 u₁ u₂) u₁ = 0 ∧
      inner ℝ (crossR3 u₁ u₂) u₂ = 0 ∧
      inner ℝ (crossR3 u₁ u₂) u₃ = det3Vec u₁ u₂ u₃ := by
    intro u₁ u₂ u₃
    simp only [hInnerExpand, crossR3, det3Vec, hMk0, hMk1, hMk2]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

  have hCramer : ∀ (u₁ u₂ u₃ w : R3),
      det3Vec u₁ u₂ u₃ • w =
        inner ℝ (crossR3 u₂ u₃) w • u₁ +
        inner ℝ (crossR3 u₃ u₁) w • u₂ +
        inner ℝ (crossR3 u₁ u₂) w • u₃ := by
    intro u₁ u₂ u₃ w
    refine hEqR3 ?_ ?_ ?_ <;> {
      simp only [hInnerExpand, crossR3, det3Vec, PiLp.add_apply, PiLp.smul_apply,
        hMk0, hMk1, hMk2, smul_eq_mul]
      ring
    }

  have hTetRecon : ∀ (T : Tet3) (x : R3), 0 < tetDet T →
      x = tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
          tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 := by
    intro T x hDT
    have hne : tetDet T ≠ 0 := ne_of_gt hDT
    have hc := hCramer (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) (x - T.1)
    change tetDet T • (x - T.1) =
      inner ℝ (tetNormal1 T) (x - T.1) • (T.2.1 - T.1) +
      inner ℝ (tetNormal2 T) (x - T.1) • (T.2.2.1 - T.1) +
      inner ℝ (tetNormal3 T) (x - T.1) • (T.2.2.2 - T.1) at hc
    have hc' := congrArg (fun v : R3 => (tetDet T)⁻¹ • v) hc
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul] at hc'
    have hdiff : x - T.1 =
        tetBary1 T x • (T.2.1 - T.1) +
        tetBary2 T x • (T.2.2.1 - T.1) +
        tetBary3 T x • (T.2.2.2 - T.1) := by
      simpa only [tetBary1, tetBary2, tetBary3, div_eq_inv_mul] using hc'
    have hx : x = T.1 + (x - T.1) := by abel
    conv_lhs => rw [hx, hdiff]
    dsimp only [tetBary0]
    simp only [sub_smul, smul_sub, one_smul]
    abel

  have hTetUniq : ∀ (T : Tet3) (w₀ w₁ w₂ w₃ : ℝ), 0 < tetDet T →
      w₀ + w₁ + w₂ + w₃ = 1 →
      let x := w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2
      tetBary0 T x = w₀ ∧ tetBary1 T x = w₁ ∧ tetBary2 T x = w₂ ∧ tetBary3 T x = w₃ := by
    intro T w₀ w₁ w₂ w₃ hDT hsum
    have hne : tetDet T ≠ 0 := ne_of_gt hDT
    let x := w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2
    have hw0 : w₀ = 1 - w₁ - w₂ - w₃ := by linarith
    have hx_sub : x - T.1 =
        w₁ • (T.2.1 - T.1) + w₂ • (T.2.2.1 - T.1) + w₃ • (T.2.2.2 - T.1) := by
      dsimp only [x]
      rw [hw0]
      simp only [sub_smul, smul_sub, one_smul]
      abel
    obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ :=
      hCrossTriple (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1)
    have hb1 : tetBary1 T x = w₁ := by
      dsimp only [tetBary1, tetNormal1, tetDet]
      rw [hx_sub]
      simp only [inner_add_right, inner_smul_right, h11, h12, h13, mul_zero, add_zero]
      exact mul_div_cancel_right₀ w₁ hne
    have hb2 : tetBary2 T x = w₂ := by
      dsimp only [tetBary2, tetNormal2, tetDet]
      rw [hx_sub]
      simp only [inner_add_right, inner_smul_right, h21, h22, h23, mul_zero, zero_add, add_zero]
      exact mul_div_cancel_right₀ w₂ hne
    have hb3 : tetBary3 T x = w₃ := by
      dsimp only [tetBary3, tetNormal3, tetDet]
      rw [hx_sub]
      simp only [inner_add_right, inner_smul_right, h31, h32, h33, mul_zero, zero_add]
      exact mul_div_cancel_right₀ w₃ hne
    have hb0 : tetBary0 T x = w₀ := by
      dsimp only [tetBary0]
      rw [hb1, hb2, hb3, hw0]
    exact ⟨hb0, hb1, hb2, hb3⟩

  have hTetAffBary : ∀ (T S : Tet3) (w₀ w₁ w₂ w₃ : ℝ), 0 < tetDet T →
      w₀ + w₁ + w₂ + w₃ = 1 →
      tetAffineMap T S (w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2) =
        w₀ • S.1 + w₁ • S.2.1 + w₂ • S.2.2.1 + w₃ • S.2.2.2 := by
    intro T S w₀ w₁ w₂ w₃ hDT hsum
    let x := w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2
    obtain ⟨_, hb1, hb2, hb3⟩ := hTetUniq T w₀ w₁ w₂ w₃ hDT hsum
    have hEv : tetAffineMap T S x = S.1 + tetLinearPart T S (x - T.1) := by
      change tetLinearPart T S x + (S.1 - tetLinearPart T S T.1) =
        S.1 + tetLinearPart T S (x - T.1)
      rw [map_sub]
      abel
    have hLP : tetLinearPart T S (x - T.1) =
        tetBary1 T x • (S.2.1 - S.1) +
        tetBary2 T x • (S.2.2.1 - S.1) +
        tetBary3 T x • (S.2.2.2 - S.1) := rfl
    have hw0 : w₀ = 1 - w₁ - w₂ - w₃ := by linarith
    change tetAffineMap T S x = w₀ • S.1 + w₁ • S.2.1 + w₂ • S.2.2.1 + w₃ • S.2.2.2
    rw [hEv, hLP, hb1, hb2, hb3, hw0]
    simp only [sub_smul, smul_sub, one_smul]
    abel

  have hTetCellBarySign : ∀ (T : Tet3) (x : R3), 0 < tetDet T →
      (x ∈ polyCellSet (tetCell T) ↔
        0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x) := by
    intro T x hDT
    constructor
    · intro hx
      have hx1 : inner ℝ (-tetNormal1 T) x ≤ inner ℝ (-tetNormal1 T) T.1 :=
        hx (-tetNormal1 T, inner ℝ (-tetNormal1 T) T.1) (by simp [tetCell])
      have hx2 : inner ℝ (-tetNormal2 T) x ≤ inner ℝ (-tetNormal2 T) T.1 :=
        hx (-tetNormal2 T, inner ℝ (-tetNormal2 T) T.1) (by simp [tetCell])
      have hx3 : inner ℝ (-tetNormal3 T) x ≤ inner ℝ (-tetNormal3 T) T.1 :=
        hx (-tetNormal3 T, inner ℝ (-tetNormal3 T) T.1) (by simp [tetCell])
      have hx0 : inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T :=
        hx (tetNormal0 T, inner ℝ (tetNormal0 T) T.1 + tetDet T) (by simp [tetCell])
      rw [inner_neg_left, inner_neg_left] at hx1 hx2 hx3
      have hn1 : 0 ≤ inner ℝ (tetNormal1 T) (x - T.1) := by rw [inner_sub_right]; linarith
      have hn2 : 0 ≤ inner ℝ (tetNormal2 T) (x - T.1) := by rw [inner_sub_right]; linarith
      have hn3 : 0 ≤ inner ℝ (tetNormal3 T) (x - T.1) := by rw [inner_sub_right]; linarith
      have hn0 : inner ℝ (tetNormal1 T) (x - T.1) +
          inner ℝ (tetNormal2 T) (x - T.1) +
          inner ℝ (tetNormal3 T) (x - T.1) ≤ tetDet T := by
        have hsub : inner ℝ (tetNormal0 T) (x - T.1) ≤ tetDet T := by
          rw [inner_sub_right]; linarith
        simpa only [tetNormal0, inner_add_left] using hsub
      have hb1 : 0 ≤ tetBary1 T x := div_nonneg hn1 (le_of_lt hDT)
      have hb2 : 0 ≤ tetBary2 T x := div_nonneg hn2 (le_of_lt hDT)
      have hb3 : 0 ≤ tetBary3 T x := div_nonneg hn3 (le_of_lt hDT)
      have hsum_le : tetBary1 T x + tetBary2 T x + tetBary3 T x ≤ 1 := by
        dsimp only [tetBary1, tetBary2, tetBary3]
        rw [← add_div, ← add_div]
        exact (div_le_one hDT).mpr hn0
      exact ⟨by dsimp only [tetBary0]; linarith, hb1, hb2, hb3⟩
    · rintro ⟨hb0, hb1, hb2, hb3⟩ p hp
      simp only [tetCell, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · dsimp only
        rw [inner_neg_left, inner_neg_left]
        have hn1 : 0 ≤ inner ℝ (tetNormal1 T) (x - T.1) := by
          have h := mul_nonneg hb1 (le_of_lt hDT)
          dsimp only [tetBary1] at h
          rwa [div_mul_cancel₀ _ (ne_of_gt hDT)] at h
        rw [inner_sub_right] at hn1; linarith
      · dsimp only
        rw [inner_neg_left, inner_neg_left]
        have hn2 : 0 ≤ inner ℝ (tetNormal2 T) (x - T.1) := by
          have h := mul_nonneg hb2 (le_of_lt hDT)
          dsimp only [tetBary2] at h
          rwa [div_mul_cancel₀ _ (ne_of_gt hDT)] at h
        rw [inner_sub_right] at hn2; linarith
      · dsimp only
        rw [inner_neg_left, inner_neg_left]
        have hn3 : 0 ≤ inner ℝ (tetNormal3 T) (x - T.1) := by
          have h := mul_nonneg hb3 (le_of_lt hDT)
          dsimp only [tetBary3] at h
          rwa [div_mul_cancel₀ _ (ne_of_gt hDT)] at h
        rw [inner_sub_right] at hn3; linarith
      · dsimp only
        have hsum_le : tetBary1 T x + tetBary2 T x + tetBary3 T x ≤ 1 := by
          dsimp only [tetBary0] at hb0; linarith
        have hn0 : inner ℝ (tetNormal1 T) (x - T.1) +
            inner ℝ (tetNormal2 T) (x - T.1) +
            inner ℝ (tetNormal3 T) (x - T.1) ≤ tetDet T := by
          dsimp only [tetBary1, tetBary2, tetBary3] at hsum_le
          rw [← add_div, ← add_div] at hsum_le
          exact (div_le_one hDT).mp hsum_le
        have hsub : inner ℝ (tetNormal0 T) (x - T.1) ≤ tetDet T := by
          simpa only [tetNormal0, inner_add_left] using hn0
        rw [inner_sub_right] at hsub; linarith

  have hTetCellIff : ∀ (T : Tet3), 0 < tetDet T → ∀ x : R3,
      x ∈ polyCellSet (tetCell T) ↔
        ∃ w₀ w₁ w₂ w₃ : ℝ,
          0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧
          w₀ + w₁ + w₂ + w₃ = 1 ∧
          x = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2 := by
    intro T hDT x
    rw [hTetCellBarySign T x hDT]
    constructor
    · rintro ⟨hb0, hb1, hb2, hb3⟩
      refine ⟨tetBary0 T x, tetBary1 T x, tetBary2 T x, tetBary3 T x,
        hb0, hb1, hb2, hb3, by dsimp only [tetBary0]; ring, hTetRecon T x hDT⟩
    · rintro ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hsum, rfl⟩
      obtain ⟨hb0, hb1, hb2, hb3⟩ := hTetUniq T w₀ w₁ w₂ w₃ hDT hsum
      rw [hb0, hb1, hb2, hb3]
      exact ⟨hw0, hw1, hw2, hw3⟩

  have hTetIntIff : ∀ (T : Tet3), 0 < tetDet T →
      (∀ x : R3, x ∈ interior (polyCellSet (tetCell T)) ↔
        ∃ w₀ w₁ w₂ w₃ : ℝ,
          0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧
          w₀ + w₁ + w₂ + w₃ = 1 ∧
          x = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2) ∧
      (interior (polyCellSet (tetCell T))).Nonempty := by
    intro T hDT
    have hne : tetDet T ≠ 0 := ne_of_gt hDT
    have hCont1 : Continuous (tetBary1 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const (tetDet T)
    have hCont2 : Continuous (tetBary2 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const (tetDet T)
    have hCont3 : Continuous (tetBary3 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const (tetDet T)
    have hCont0 : Continuous (tetBary0 T) :=
      ((continuous_const.sub hCont1).sub hCont2).sub hCont3
    let O_T : Set R3 :=
      {x : R3 | 0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x}
    have hOpen_O : IsOpen O_T :=
      (isOpen_lt continuous_const hCont0).inter
        ((isOpen_lt continuous_const hCont1).inter
          ((isOpen_lt continuous_const hCont2).inter (isOpen_lt continuous_const hCont3)))
    have hSub_O : O_T ⊆ interior (polyCellSet (tetCell T)) := by
      refine interior_maximal ?_ hOpen_O
      intro x ⟨h0, h1, h2, h3⟩
      rw [hTetCellBarySign T x hDT]
      exact ⟨le_of_lt h0, le_of_lt h1, le_of_lt h2, le_of_lt h3⟩
    have hIff : ∀ x : R3, x ∈ interior (polyCellSet (tetCell T)) ↔
        ∃ w₀ w₁ w₂ w₃ : ℝ,
          0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧
          w₀ + w₁ + w₂ + w₃ = 1 ∧
          x = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2 := by
      intro x
      constructor
      · intro hx_int
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
        have hStepIn : ∀ d : R3, ∃ δ : ℝ, 0 < δ ∧
            0 ≤ tetBary0 T (x + δ • d) ∧
            0 ≤ tetBary1 T (x + δ • d) ∧
            0 ≤ tetBary2 T (x + δ • d) ∧
            0 ≤ tetBary3 T (x + δ • d) := by
          intro d
          have hden_pos : 0 < ‖d‖ + 1 := by linarith [norm_nonneg d]
          let δ : ℝ := (ε / 2) / (‖d‖ + 1)
          have hδ_pos : 0 < δ := div_pos (by linarith) hden_pos
          have hInBall : x + δ • d ∈ Metric.ball x ε := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt hδ_pos)]
            have hle : δ * ‖d‖ ≤ δ * (‖d‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ_pos)
            have heq : δ * (‖d‖ + 1) = ε / 2 := div_mul_cancel₀ _ (ne_of_gt hden_pos)
            linarith
          exact ⟨δ, hδ_pos, (hTetCellBarySign T (x + δ • d) hDT).mp (interior_subset (hBall hInBall))⟩
        obtain ⟨h11, _, _, h21, h22, _, h31, _, h33⟩ :=
          hCrossTriple (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1)
        change inner ℝ (tetNormal1 T) (T.2.1 - T.1) = tetDet T at h11
        change inner ℝ (tetNormal2 T) (T.2.1 - T.1) = 0 at h21
        change inner ℝ (tetNormal2 T) (T.2.2.1 - T.1) = tetDet T at h22
        change inner ℝ (tetNormal3 T) (T.2.1 - T.1) = 0 at h31
        change inner ℝ (tetNormal3 T) (T.2.2.2 - T.1) = tetDet T at h33
        have h1_pos : 0 < tetBary1 T x := by
          obtain ⟨δ, hδ, _, hb1, _, _⟩ := hStepIn (-(T.2.1 - T.1))
          have hev : tetBary1 T (x + δ • -(T.2.1 - T.1)) = tetBary1 T x - δ := by
            dsimp only [tetBary1]
            rw [show x + δ • -(T.2.1 - T.1) - T.1 = (x - T.1) - δ • (T.2.1 - T.1) by
              rw [smul_neg]; abel]
            rw [inner_sub_right, inner_smul_right, h11, sub_div, mul_div_cancel_right₀ _ hne]
          linarith
        have h2_pos : 0 < tetBary2 T x := by
          obtain ⟨δ, hδ, _, _, hb2, _⟩ := hStepIn (-(T.2.2.1 - T.1))
          have hev : tetBary2 T (x + δ • -(T.2.2.1 - T.1)) = tetBary2 T x - δ := by
            dsimp only [tetBary2]
            rw [show x + δ • -(T.2.2.1 - T.1) - T.1 = (x - T.1) - δ • (T.2.2.1 - T.1) by
              rw [smul_neg]; abel]
            rw [inner_sub_right, inner_smul_right, h22, sub_div, mul_div_cancel_right₀ _ hne]
          linarith
        have h3_pos : 0 < tetBary3 T x := by
          obtain ⟨δ, hδ, _, _, _, hb3⟩ := hStepIn (-(T.2.2.2 - T.1))
          have hev : tetBary3 T (x + δ • -(T.2.2.2 - T.1)) = tetBary3 T x - δ := by
            dsimp only [tetBary3]
            rw [show x + δ • -(T.2.2.2 - T.1) - T.1 = (x - T.1) - δ • (T.2.2.2 - T.1) by
              rw [smul_neg]; abel]
            rw [inner_sub_right, inner_smul_right, h33, sub_div, mul_div_cancel_right₀ _ hne]
          linarith
        have h0_pos : 0 < tetBary0 T x := by
          obtain ⟨δ, hδ, hb0, _, _, _⟩ := hStepIn (T.2.1 - T.1)
          have hsub_eq : x + δ • (T.2.1 - T.1) - T.1 = (x - T.1) + δ • (T.2.1 - T.1) := by abel
          have hev1 : tetBary1 T (x + δ • (T.2.1 - T.1)) = tetBary1 T x + δ := by
            dsimp only [tetBary1]
            rw [hsub_eq, inner_add_right, inner_smul_right, h11, add_div,
              mul_div_cancel_right₀ _ hne]
          have hev2 : tetBary2 T (x + δ • (T.2.1 - T.1)) = tetBary2 T x := by
            dsimp only [tetBary2]
            rw [hsub_eq, inner_add_right, inner_smul_right, h21, mul_zero, add_zero]
          have hev3 : tetBary3 T (x + δ • (T.2.1 - T.1)) = tetBary3 T x := by
            dsimp only [tetBary3]
            rw [hsub_eq, inner_add_right, inner_smul_right, h31, mul_zero, add_zero]
          dsimp only [tetBary0] at hb0 ⊢
          rw [hev1, hev2, hev3] at hb0
          linarith
        exact ⟨tetBary0 T x, tetBary1 T x, tetBary2 T x, tetBary3 T x,
          h0_pos, h1_pos, h2_pos, h3_pos, by dsimp only [tetBary0]; ring, hTetRecon T x hDT⟩
      · rintro ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hsum, rfl⟩
        apply hSub_O
        obtain ⟨hb0, hb1, hb2, hb3⟩ := hTetUniq T w₀ w₁ w₂ w₃ hDT hsum
        change 0 < tetBary0 T _ ∧ 0 < tetBary1 T _ ∧ 0 < tetBary2 T _ ∧ 0 < tetBary3 T _
        rw [hb0, hb1, hb2, hb3]
        exact ⟨hw0, hw1, hw2, hw3⟩
    refine ⟨hIff, ?_⟩
    let c_T : R3 :=
      (1 / 4 : ℝ) • T.1 + (1 / 4 : ℝ) • T.2.1 + (1 / 4 : ℝ) • T.2.2.1 + (1 / 4 : ℝ) • T.2.2.2
    exact ⟨c_T, (hIff c_T).mpr ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩⟩

  
  have hTriUniq2D : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∀ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ,
        α₁ + β₁ + γ₁ = 1 → α₂ + β₂ + γ₂ = 1 →
        α₁ • t.1 + β₁ • t.2.1 + γ₁ • t.2.2 = α₂ • t.1 + β₂ • t.2.1 + γ₂ • t.2.2 →
        α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ := by
    intro t hDet α₁ β₁ γ₁ α₂ β₂ γ₂ hsum1 hsum2 hEq
    have hne : det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 := ne_of_gt hDet
    have h1 : α₁ * t.1.1 + β₁ * t.2.1.1 + γ₁ * t.2.2.1 =
        α₂ * t.1.1 + β₂ * t.2.1.1 + γ₂ * t.2.2.1 := by
      simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hEq
    have h2 : α₁ * t.1.2 + β₁ * t.2.1.2 + γ₁ * t.2.2.2 =
        α₂ * t.1.2 + β₂ * t.2.1.2 + γ₂ * t.2.2.2 := by
      simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hEq
    have hβ_det : (β₁ - β₂) * det2D (t.2.1 - t.1) (t.2.2 - t.1) = 0 := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
      linear_combination
        (t.2.2.2 - t.1.2) * h1 - (t.2.2.1 - t.1.1) * h2 -
        ((t.2.2.2 - t.1.2) * t.1.1 - (t.2.2.1 - t.1.1) * t.1.2) * hsum1 +
        ((t.2.2.2 - t.1.2) * t.1.1 - (t.2.2.1 - t.1.1) * t.1.2) * hsum2
    have hγ_det : (γ₁ - γ₂) * det2D (t.2.1 - t.1) (t.2.2 - t.1) = 0 := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
      linear_combination
        (t.2.1.1 - t.1.1) * h2 - (t.2.1.2 - t.1.2) * h1 -
        ((t.2.1.1 - t.1.1) * t.1.2 - (t.2.1.2 - t.1.2) * t.1.1) * hsum1 +
        ((t.2.1.1 - t.1.1) * t.1.2 - (t.2.1.2 - t.1.2) * t.1.1) * hsum2
    have hβ : β₁ = β₂ := sub_eq_zero.mp ((mul_eq_zero.mp hβ_det).resolve_right hne)
    have hγ : γ₁ = γ₂ := sub_eq_zero.mp ((mul_eq_zero.mp hγ_det).resolve_right hne)
    exact ⟨by linarith, hβ, hγ⟩

  have hTriHullIff : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      p ∈ triHull2D t ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          p = α • t.1 + β • t.2.1 + γ • t.2.2 := by
    intro t p
    constructor
    · intro hp
      let S_t : Set (ℝ × ℝ) :=
        {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          q = α • t.1 + β • t.2.1 + γ • t.2.2}
      have hSub : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆ S_t := by
        rintro q (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ S_t := by
        rintro q₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, rfl⟩
          q₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, rfl⟩ a b ha hb hab
        refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
          by positivity, by positivity, by positivity,
          by linear_combination a * hs₁ + b * hs₂ + hab, ?_⟩
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
      exact convexHull_min hSub hConv hp
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      let w : Fin 3 → ℝ := ![α, β, γ]
      let z : Fin 3 → ℝ × ℝ := ![t.1, t.2.1, t.2.2]
      have hmem := (convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ))).sum_mem
        (t := Finset.univ) (w := w) (z := z)
        (fun i _ => by fin_cases i <;> simp [w, hα, hβ, hγ])
        (by rw [Fin.sum_univ_three]; exact hsum)
        (fun i _ => by apply subset_convexHull; fin_cases i <;> simp [z])
      rw [Fin.sum_univ_three] at hmem
      exact hmem

  have hTriIntIff : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∀ p : ℝ × ℝ, p ∈ triInt2D t ↔
        ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
          p = α • t.1 + β • t.2.1 + γ • t.2.2 := by
    intro t hDet p
    constructor
    · rintro ⟨hp_hull, hp_not_ed⟩
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hp_eq⟩ := (hTriHullIff t p).mp hp_hull
      have hα_pos : 0 < α := by
        rcases eq_or_lt_of_le hα with h0 | hpos
        · exfalso
          apply hp_not_ed; left; right
          rw [segment_eq_image]
          refine ⟨γ, ⟨hγ, by linarith⟩, ?_⟩
          rw [hp_eq, ← h0, zero_smul, zero_add, show β = 1 - γ by linarith]
        · exact hpos
      have hβ_pos : 0 < β := by
        rcases eq_or_lt_of_le hβ with h0 | hpos
        · exfalso
          apply hp_not_ed; right
          rw [segment_eq_image]
          refine ⟨α, ⟨hα, by linarith⟩, ?_⟩
          rw [hp_eq, ← h0, zero_smul, add_zero, show γ = 1 - α by linarith]
          abel
        · exact hpos
      have hγ_pos : 0 < γ := by
        rcases eq_or_lt_of_le hγ with h0 | hpos
        · exfalso
          apply hp_not_ed; left; left
          rw [segment_eq_image]
          refine ⟨β, ⟨hβ, by linarith⟩, ?_⟩
          rw [hp_eq, ← h0, zero_smul, add_zero, show α = 1 - β by linarith]
        · exact hpos
      exact ⟨α, β, γ, hα_pos, hβ_pos, hγ_pos, hsum, hp_eq⟩
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, hp_eq⟩
      refine ⟨(hTriHullIff t p).mpr ⟨α, β, γ, le_of_lt hα, le_of_lt hβ, le_of_lt hγ, hsum, hp_eq⟩,
        ?_⟩
      rintro ((hseg1 | hseg2) | hseg3)
      · rw [segment_eq_image] at hseg1
        rcases hseg1 with ⟨θ, _, hθ_eq⟩
        dsimp only at hθ_eq
        have hEq : (1 - θ) • t.1 + θ • t.2.1 + (0 : ℝ) • t.2.2 =
            α • t.1 + β • t.2.1 + γ • t.2.2 := by
          rw [zero_smul, add_zero, hθ_eq, hp_eq]
        linarith [(hTriUniq2D t hDet (1 - θ) θ 0 α β γ (by ring) hsum hEq).2.2]
      · rw [segment_eq_image] at hseg2
        rcases hseg2 with ⟨θ, _, hθ_eq⟩
        dsimp only at hθ_eq
        have hEq : (0 : ℝ) • t.1 + (1 - θ) • t.2.1 + θ • t.2.2 =
            α • t.1 + β • t.2.1 + γ • t.2.2 := by
          rw [zero_smul, zero_add, hθ_eq, hp_eq]
        linarith [(hTriUniq2D t hDet 0 (1 - θ) θ α β γ (by ring) hsum hEq).1]
      · rw [segment_eq_image] at hseg3
        rcases hseg3 with ⟨θ, _, hθ_eq⟩
        dsimp only at hθ_eq
        have hEq : θ • t.1 + (0 : ℝ) • t.2.1 + (1 - θ) • t.2.2 =
            α • t.1 + β • t.2.1 + γ • t.2.2 := by
          calc θ • t.1 + (0 : ℝ) • t.2.1 + (1 - θ) • t.2.2
              = (1 - θ) • t.2.2 + θ • t.1 := by rw [zero_smul, add_zero, add_comm]
            _ = α • t.1 + β • t.2.1 + γ • t.2.2 := by rw [hθ_eq, hp_eq]
        linarith [(hTriUniq2D t hDet θ 0 (1 - θ) α β γ (by ring) hsum hEq).2.1]

  have hPairedSymm : ∀ {X : Set (ℝ × ℝ)}
      {domTris tgtTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))}
      {φ φ_inv : ℝ × ℝ → ℝ × ℝ},
      IsPairedTri2D X domTris tgtTris φ φ_inv →
      IsPairedTri2D X tgtTris domTris φ_inv φ := by
    rintro X domTris tgtTris φ φ_inv
      ⟨hNe, hLen, hDetD, hDetU, hPwD, hPwU, hCovD, hCovU, hMapD, hMapU, hInvL, hInvR, hBary⟩
    have hNeU : tgtTris ≠ [] := by
      intro h; rw [h, List.length_nil] at hLen; exact hNe (List.eq_nil_of_length_eq_zero hLen)
    refine ⟨hNeU, hLen.symm, hDetU, hDetD, hPwU, hPwD, hCovU, hCovD,
      hMapU, hMapD, hInvR, hInvL, ?_⟩
    intro r hr; dsimp only; intro α β γ hα hβ hγ hsum
    obtain ⟨h1, h2⟩ := hBary ⟨r.val, hr⟩ r.isLt α β γ hα hβ hγ hsum
    exact ⟨h2, h1⟩

  have hBoxBary4 : ∀ {R₀ z_a z_b : ℝ} {V₀ V₁ V₂ V₃ : R3} {w₀ w₁ w₂ w₃ : ℝ},
      V₀ ∈ box3D R₀ z_a z_b → V₁ ∈ box3D R₀ z_a z_b →
      V₂ ∈ box3D R₀ z_a z_b → V₃ ∈ box3D R₀ z_a z_b →
      0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₀ + w₁ + w₂ + w₃ = 1 →
      w₀ • V₀ + w₁ • V₁ + w₂ • V₂ + w₃ • V₃ ∈ box3D R₀ z_a z_b := by
    intro R₀ z_a z_b V₀ V₁ V₂ V₃ w₀ w₁ w₂ w₃ h0 h1 h2 h3 hw0 hw1 hw2 hw3 hsum
    have hBound1D : ∀ (a b c₀ c₁ c₂ c₃ : ℝ),
        a ≤ c₀ → c₀ ≤ b → a ≤ c₁ → c₁ ≤ b → a ≤ c₂ → c₂ ≤ b → a ≤ c₃ → c₃ ≤ b →
        a ≤ w₀ * c₀ + w₁ * c₁ + w₂ * c₂ + w₃ * c₃ ∧
        w₀ * c₀ + w₁ * c₁ + w₂ * c₂ + w₃ * c₃ ≤ b := by
      intro a b c₀ c₁ c₂ c₃ ha0 hb0 ha1 hb1 ha2 hb2 ha3 hb3
      constructor
      · calc a = (w₀ + w₁ + w₂ + w₃) * a := by rw [hsum, one_mul]
          _ = w₀ * a + w₁ * a + w₂ * a + w₃ * a := by ring
          _ ≤ w₀ * c₀ + w₁ * c₁ + w₂ * c₂ + w₃ * c₃ :=
            add_le_add (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left ha0 hw0)
              (mul_le_mul_of_nonneg_left ha1 hw1))
              (mul_le_mul_of_nonneg_left ha2 hw2))
              (mul_le_mul_of_nonneg_left ha3 hw3)
      · calc w₀ * c₀ + w₁ * c₁ + w₂ * c₂ + w₃ * c₃
          ≤ w₀ * b + w₁ * b + w₂ * b + w₃ * b :=
            add_le_add (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hb0 hw0)
              (mul_le_mul_of_nonneg_left hb1 hw1))
              (mul_le_mul_of_nonneg_left hb2 hw2))
              (mul_le_mul_of_nonneg_left hb3 hw3)
          _ = (w₀ + w₁ + w₂ + w₃) * b := by ring
          _ = b := by rw [hsum, one_mul]
    rcases abs_le.mp h0.1 with ⟨h00a, h00b⟩
    rcases abs_le.mp h1.1 with ⟨h10a, h10b⟩
    rcases abs_le.mp h2.1 with ⟨h20a, h20b⟩
    rcases abs_le.mp h3.1 with ⟨h30a, h30b⟩
    rcases abs_le.mp h0.2.1 with ⟨h01a, h01b⟩
    rcases abs_le.mp h1.2.1 with ⟨h11a, h11b⟩
    rcases abs_le.mp h2.2.1 with ⟨h21a, h21b⟩
    rcases abs_le.mp h3.2.1 with ⟨h31a, h31b⟩
    have hc0 := hBound1D (-R₀) R₀ (V₀ 0) (V₁ 0) (V₂ 0) (V₃ 0)
      h00a h00b h10a h10b h20a h20b h30a h30b
    have hc1 := hBound1D (-R₀) R₀ (V₀ 1) (V₁ 1) (V₂ 1) (V₃ 1)
      h01a h01b h11a h11b h21a h21b h31a h31b
    have hc2 := hBound1D z_a z_b (V₀ 2) (V₁ 2) (V₂ 2) (V₃ 2)
      h0.2.2.1 h0.2.2.2 h1.2.2.1 h1.2.2.2 h2.2.2.1 h2.2.2.2 h3.2.2.1 h3.2.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using abs_le.mpr hc0
    · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using abs_le.mpr hc1
    · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hc2.1
    · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hc2.2

  
  have hFlatMap3Len : ∀ {α β : Type} (f : α → List β),
      (∀ a, (f a).length = 3) → ∀ L : List α, (L.flatMap f).length = 3 * L.length := by
    intro α β f hf L
    induction L with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, hf a, ih]; omega

  have hFlatMap3Get : ∀ {α β : Type} (f : α → List β) (hf : ∀ a, (f a).length = 3)
      (L : List α) (idx : ℕ) (hidx : idx < (L.flatMap f).length) (hdiv : idx / 3 < L.length),
      (L.flatMap f)[idx]'hidx =
        (f (L[idx / 3]'hdiv))[idx % 3]'(by rw [hf]; omega) := by
    intro α β f hf L
    induction L with
    | nil => intro idx _ hdiv; simp at hdiv
    | cons a rest ih =>
      intro idx hidx hdiv
      simp only [List.flatMap_cons]
      by_cases hlt : idx < 3
      · have hlt' : idx < (f a).length := by rw [hf a]; exact hlt
        rw [List.getElem_append_left hlt']
        have hd0 : idx / 3 = 0 := by omega
        have hm0 : idx % 3 = idx := by omega
        have hc_head : (a :: rest)[idx / 3]'hdiv = a := by simp [hd0]
        simp only [hc_head, hm0]
      · have hge : (f a).length ≤ idx := by rw [hf a]; omega
        rw [List.getElem_append_right hge]
        have hsub3 : idx - (f a).length = idx - 3 := by rw [hf a]
        have hidx3 : idx - 3 < (rest.flatMap f).length := by
          simp only [List.flatMap_cons, List.length_append, hf a] at hidx; omega
        have hdiv' : (idx - 3) / 3 < rest.length := by
          simp only [List.length_cons] at hdiv; omega
        have hcongr1 : (rest.flatMap f)[idx - (f a).length]'(by rw [hsub3]; exact hidx3) =
            (rest.flatMap f)[idx - 3]'hidx3 := by congr 1
        rw [hcongr1, ih (idx - 3) hidx3 hdiv']
        have hd_eq : (a :: rest)[idx / 3]'hdiv = rest[(idx - 3) / 3]'hdiv' := by
          have hk : idx / 3 = (idx - 3) / 3 + 1 := by omega
          simp [hk]
        have hm_eq : (idx - 3) % 3 = idx % 3 := by omega
        simp only [hd_eq, hm_eq]

  have hCylLen3 : ∀ (z_a z_b : ℝ) (d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (euce_cylTriTets z_a z_b d).length = 3 := fun _ _ _ => rfl

  have hCylTetDet : ∀ (z_a z_b : ℝ) (d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
      (m : ℕ) (hm : m < 3),
      tetDet ((euce_cylTriTets z_a z_b d)[m]'(by rw [hCylLen3]; exact hm)) =
        (z_b - z_a) * det2D (d.2.1 - d.1) (d.2.2 - d.1) := by
    intro z_a z_b d m hm
    interval_cases m <;> {
      unfold euce_cylTriTets
      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, tetDet, det3Vec, det2D, liftPt2D]
      simp only [PiLp.sub_apply, hMk0, hMk1, hMk2, Prod.fst_sub, Prod.snd_sub]
      ring
    }

  have hPrismPart : ∀ (R₀ z_a z_b : ℝ)
      (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      z_a < z_b →
      (∀ d ∈ tris, 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1)) →
      List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) tris →
      (⋃ d ∈ tris, triHull2D d) = closedSquare2 R₀ →
      let T_list := tris.flatMap (euce_cylTriTets z_a z_b)
      (∀ T ∈ T_list, 0 < tetDet T) ∧
      IsPolyCellPartition (box3D R₀ z_a z_b) (T_list.map tetCell) := by
    intro R₀ z_a z_b tris hzab hDet2 hPw hCov
    let T_list := tris.flatMap (euce_cylTriTets z_a z_b)
    have hDz : 0 < z_b - z_a := by linarith
    have hDz_ne : z_b - z_a ≠ 0 := ne_of_gt hDz
    have hLen3 := hCylLen3 z_a z_b
    have hDets : ∀ T ∈ T_list, 0 < tetDet T := by
      intro T hT
      rcases List.mem_flatMap.mp hT with ⟨d, hd, hTd⟩
      rcases List.getElem_of_mem hTd with ⟨m, hm, rfl⟩
      rw [hCylTetDet z_a z_b d m (by rwa [hLen3] at hm)]
      exact mul_pos hDz (hDet2 d hd)
    refine ⟨hDets, ?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨T, hT, rfl⟩
      exact (hTetIntIff T (hDets T hT)).2
    · intro i j hij
      have hiT : i.val < T_list.length := by simpa only [List.length_map] using i.isLt
      have hjT : j.val < T_list.length := by simpa only [List.length_map] using j.isLt
      have hLenT : T_list.length = 3 * tris.length := hFlatMap3Len _ hLen3 tris
      have hu₁ : i.val / 3 < tris.length := by omega
      have hu₂ : j.val / 3 < tris.length := by omega
      let m₁ := i.val % 3
      let m₂ := j.val % 3
      have hm₁ : m₁ < 3 := by omega
      have hm₂ : m₂ < 3 := by omega
      have hCylIntProj : ∀ (d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
          (hd : 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1))
          (m : ℕ) (hm : m < 3) (x : R3),
          x ∈ interior (polyCellSet (tetCell ((euce_cylTriTets z_a z_b d)[m]'(by rw [hLen3]; exact hm)))) →
          ∃ α β γ : ℝ,
            0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
            (x 0, x 1) = α • d.1 + β • d.2.1 + γ • d.2.2 ∧
            let lam := (x 2 - z_a) / (z_b - z_a)
            (m = 0 → lam < γ) ∧
            (m = 1 → γ < lam ∧ lam < β + γ) ∧
            (m = 2 → β + γ < lam) := by
        intro d hd m hm x hx_int
        have hDT : 0 < tetDet ((euce_cylTriTets z_a z_b d)[m]'(by rw [hLen3]; exact hm)) := by
          rw [hCylTetDet z_a z_b d m hm]; exact mul_pos hDz hd
        obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hsum, hx_eq⟩ :=
          ((hTetIntIff _ hDT).1 x).mp hx_int
        interval_cases m
        · refine ⟨w₀, w₁, w₂ + w₃, hw0, hw1, by linarith, by linarith, ?_, ?_⟩
          · rw [hx_eq]; unfold euce_cylTriTets; dsimp only [List.getElem_cons_zero, liftPt2D]
            ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, hMk0, hMk1,
              Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          · have hz : (x 2 - z_a) / (z_b - z_a) = w₃ := by
              have hx2 : x 2 = z_a + w₃ * (z_b - z_a) := by
                rw [hx_eq]; unfold euce_cylTriTets; dsimp only [List.getElem_cons_zero, liftPt2D]
                simp only [PiLp.add_apply, PiLp.smul_apply, hMk2, smul_eq_mul]
                linear_combination z_a * hsum
              rw [hx2, add_sub_cancel_left, mul_div_cancel_right₀ _ hDz_ne]
            exact ⟨fun _ => by linarith, by intro h; omega, by intro h; omega⟩
        · refine ⟨w₀, w₁ + w₃, w₂, hw0, by linarith, hw2, by linarith, ?_, ?_⟩
          · rw [hx_eq]; unfold euce_cylTriTets; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, liftPt2D]
            ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, hMk0, hMk1,
              Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          · have hz : (x 2 - z_a) / (z_b - z_a) = w₂ + w₃ := by
              have hx2 : x 2 = z_a + (w₂ + w₃) * (z_b - z_a) := by
                rw [hx_eq]; unfold euce_cylTriTets; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, liftPt2D]
                simp only [PiLp.add_apply, PiLp.smul_apply, hMk2, smul_eq_mul]
                linear_combination z_a * hsum
              rw [hx2, add_sub_cancel_left, mul_div_cancel_right₀ _ hDz_ne]
            exact ⟨by intro h; omega, fun _ => ⟨by linarith, by linarith⟩, by intro h; omega⟩
        · refine ⟨w₀ + w₁, w₂, w₃, by linarith, hw2, hw3, by linarith, ?_, ?_⟩
          · rw [hx_eq]; unfold euce_cylTriTets; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, liftPt2D]
            ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, hMk0, hMk1,
              Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          · have hz : (x 2 - z_a) / (z_b - z_a) = w₁ + w₂ + w₃ := by
              have hx2 : x 2 = z_a + (w₁ + w₂ + w₃) * (z_b - z_a) := by
                rw [hx_eq]; unfold euce_cylTriTets; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, liftPt2D]
                simp only [PiLp.add_apply, PiLp.smul_apply, hMk2, smul_eq_mul]
                linear_combination z_a * hsum
              rw [hx2, add_sub_cancel_left, mul_div_cancel_right₀ _ hDz_ne]
            exact ⟨by intro h; omega, by intro h; omega, fun _ => by linarith⟩
      rw [Set.disjoint_left]
      intro x hx_i hx_j
      change x ∈ interior (polyCellSet ((T_list.map tetCell)[i.val]'i.isLt)) at hx_i
      change x ∈ interior (polyCellSet ((T_list.map tetCell)[j.val]'j.isLt)) at hx_j
      rw [List.getElem_map, hFlatMap3Get _ hLen3 tris i.val hiT hu₁] at hx_i
      rw [List.getElem_map, hFlatMap3Get _ hLen3 tris j.val hjT hu₂] at hx_j
      have hd₁_pos := hDet2 (tris[i.val / 3]'hu₁) (List.getElem_mem _)
      have hd₂_pos := hDet2 (tris[j.val / 3]'hu₂) (List.getElem_mem _)
      obtain ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, hxy₁, hb₁_0, hb₁_1, hb₁_2⟩ :=
        hCylIntProj (tris[i.val / 3]'hu₁) hd₁_pos m₁ hm₁ x hx_i
      obtain ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, hxy₂, hb₂_0, hb₂_1, hb₂_2⟩ :=
        hCylIntProj (tris[j.val / 3]'hu₂) hd₂_pos m₂ hm₂ x hx_j
      by_cases hu_eq : i.val / 3 = j.val / 3
      · have hm_ne : m₁ ≠ m₂ := by
          intro hm_eq; apply hij; ext; dsimp only [m₁, m₂] at hm_eq; omega
        have hd_eq : tris[i.val / 3]'hu₁ = tris[j.val / 3]'hu₂ := by congr 1
        rw [← hd_eq] at hxy₂
        obtain ⟨_, rfl, rfl⟩ :=
          hTriUniq2D (tris[i.val / 3]'hu₁) hd₁_pos α₁ β₁ γ₁ α₂ β₂ γ₂ hs₁ hs₂
            (hxy₁.symm.trans hxy₂)
        interval_cases m₁ <;> interval_cases m₂
        · exact hm_ne rfl
        · linarith [hb₁_0 rfl, (hb₂_1 rfl).1]
        · linarith [hb₁_0 rfl, hb₂_2 rfl]
        · linarith [(hb₁_1 rfl).1, hb₂_0 rfl]
        · exact hm_ne rfl
        · linarith [(hb₁_1 rfl).2, hb₂_2 rfl]
        · linarith [hb₁_2 rfl, hb₂_0 rfl]
        · linarith [hb₁_2 rfl, (hb₂_1 rfl).2]
        · exact hm_ne rfl
      · have hin₁ : (x 0, x 1) ∈ triInt2D (tris[i.val / 3]'hu₁) :=
          (hTriIntIff _ hd₁_pos _).mpr ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, hxy₁⟩
        have hin₂ : (x 0, x 1) ∈ triInt2D (tris[j.val / 3]'hu₂) :=
          (hTriIntIff _ hd₂_pos _).mpr ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, hxy₂⟩
        have hPwGet := List.pairwise_iff_getElem.mp hPw
        rcases lt_or_gt_of_ne hu_eq with hlt | hgt
        · exact Set.disjoint_left.mp (hPwGet _ _ hu₁ hu₂ hlt) hin₁ hin₂
        · exact Set.disjoint_left.mp (hPwGet _ _ hu₂ hu₁ hgt) hin₂ hin₁
    · ext x
      constructor
      · intro hx
        have hxy_sq : (x 0, x 1) ∈ closedSquare2 R₀ := ⟨hx.1, hx.2.1⟩
        rw [← hCov, Set.mem_iUnion₂] at hxy_sq
        rcases hxy_sq with ⟨d, hd, hxy_d⟩
        obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hxy_eq⟩ := (hTriHullIff d _).mp hxy_d
        let lam : ℝ := (x 2 - z_a) / (z_b - z_a)
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith [hx.2.2.1]) (le_of_lt hDz)
        have hlam1 : lam ≤ 1 := (div_le_one hDz).mpr (by linarith [hx.2.2.2])
        have hz_lam : (1 - lam) * z_a + lam * z_b = x 2 := by
          dsimp only [lam]; field_simp [hDz_ne]; ring
        have hxy0 : x 0 = α * d.1.1 + β * d.2.1.1 + γ * d.2.2.1 := by
          simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hxy_eq
        have hxy1 : x 1 = α * d.1.2 + β * d.2.1.2 + γ * d.2.2.2 := by
          simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hxy_eq
        by_cases hc1 : lam ≤ γ
        · let T := (euce_cylTriTets z_a z_b d)[0]'(by rw [hLen3]; decide)
          have hT_mem : T ∈ T_list := List.mem_flatMap.mpr ⟨d, hd, List.getElem_mem _⟩
          refine ⟨tetCell T, List.mem_map.mpr ⟨T, hT_mem, rfl⟩,
            (hTetCellIff T (hDets T hT_mem) x).mpr
              ⟨α, β, γ - lam, lam, hα, hβ, by linarith, hlam0, by linarith, ?_⟩⟩
          dsimp only [T]; unfold euce_cylTriTets; dsimp only [List.getElem_cons_zero, liftPt2D]
          refine hEqR3 ?_ ?_ ?_
          · simp only [PiLp.add_apply, PiLp.smul_apply, hMk0, smul_eq_mul]; linear_combination hxy0
          · simp only [PiLp.add_apply, PiLp.smul_apply, hMk1, smul_eq_mul]; linear_combination hxy1
          · simp only [PiLp.add_apply, PiLp.smul_apply, hMk2, smul_eq_mul]; linear_combination -hz_lam - z_a * hsum
        · by_cases hc2 : lam ≤ β + γ
          · let T := (euce_cylTriTets z_a z_b d)[1]'(by rw [hLen3]; decide)
            have hT_mem : T ∈ T_list := List.mem_flatMap.mpr ⟨d, hd, List.getElem_mem _⟩
            refine ⟨tetCell T, List.mem_map.mpr ⟨T, hT_mem, rfl⟩,
              (hTetCellIff T (hDets T hT_mem) x).mpr
                ⟨α, β + γ - lam, γ, lam - γ, hα, by linarith, hγ, by linarith, by linarith, ?_⟩⟩
            dsimp only [T]; unfold euce_cylTriTets; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, liftPt2D]
            refine hEqR3 ?_ ?_ ?_
            · simp only [PiLp.add_apply, PiLp.smul_apply, hMk0, smul_eq_mul]; linear_combination hxy0
            · simp only [PiLp.add_apply, PiLp.smul_apply, hMk1, smul_eq_mul]; linear_combination hxy1
            · simp only [PiLp.add_apply, PiLp.smul_apply, hMk2, smul_eq_mul]; linear_combination -hz_lam - z_a * hsum
          · let T := (euce_cylTriTets z_a z_b d)[2]'(by rw [hLen3]; decide)
            have hT_mem : T ∈ T_list := List.mem_flatMap.mpr ⟨d, hd, List.getElem_mem _⟩
            refine ⟨tetCell T, List.mem_map.mpr ⟨T, hT_mem, rfl⟩,
              (hTetCellIff T (hDets T hT_mem) x).mpr
                ⟨1 - lam, α - 1 + lam, β, γ, by linarith, by linarith, hβ, hγ, by linarith, ?_⟩⟩
            dsimp only [T]; unfold euce_cylTriTets; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, liftPt2D]
            refine hEqR3 ?_ ?_ ?_
            · simp only [PiLp.add_apply, PiLp.smul_apply, hMk0, smul_eq_mul]; linear_combination hxy0
            · simp only [PiLp.add_apply, PiLp.smul_apply, hMk1, smul_eq_mul]; linear_combination hxy1
            · simp only [PiLp.add_apply, PiLp.smul_apply, hMk2, smul_eq_mul]; linear_combination -hz_lam - z_b * hsum
      · rintro ⟨_, hH, hx⟩
        rcases List.mem_map.mp hH with ⟨T, hT, rfl⟩
        obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hsum, rfl⟩ :=
          (hTetCellIff T (hDets T hT) x).mp hx
        rcases List.mem_flatMap.mp hT with ⟨d, hd, hTd⟩
        have hd_sub : triHull2D d ⊆ closedSquare2 R₀ := by
          rw [← hCov]; exact Set.subset_biUnion_of_mem hd
        have hLiftInBox : ∀ p ∈ ({d.1, d.2.1, d.2.2} : Set (ℝ × ℝ)),
            liftPt2D z_a p ∈ box3D R₀ z_a z_b ∧ liftPt2D z_b p ∈ box3D R₀ z_a z_b := by
          intro p hp
          have hp_sq : p ∈ closedSquare2 R₀ := hd_sub (subset_convexHull ℝ _ hp)
          exact ⟨⟨hp_sq.1, hp_sq.2, le_rfl, le_of_lt hzab⟩,
            ⟨hp_sq.1, hp_sq.2, le_of_lt hzab, le_rfl⟩⟩
        have hp1 := hLiftInBox d.1 (by simp)
        have hp2 := hLiftInBox d.2.1 (by simp)
        have hp3 := hLiftInBox d.2.2 (by simp)
        unfold euce_cylTriTets at hTd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hTd
        rcases hTd with rfl | rfl | rfl
        · exact hBoxBary4 hp1.1 hp2.1 hp3.1 hp3.2 hw0 hw1 hw2 hw3 hsum
        · exact hBoxBary4 hp1.1 hp2.1 hp3.2 hp2.2 hw0 hw1 hw2 hw3 hsum
        · exact hBoxBary4 hp1.1 hp1.2 hp2.2 hp3.2 hw0 hw1 hw2 hw3 hsum

  have hCylSlab : ∀ (R₀ z_a z_b : ℝ)
      (domTris tgtTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (φ φ_inv : ℝ × ℝ → ℝ × ℝ),
      z_a < z_b →
      IsPairedTri2D (closedSquare2 R₀) domTris tgtTris φ φ_inv →
      (∀ p ∈ closedSquare2 R₀, max (|p.1|) (|p.2|) = R₀ → φ p = p ∧ φ_inv p = p) →
      ∃ L_cyl : List (Tet3 × Tet3),
        IsSlabTetBijection R₀ z_a z_b L_cyl
          (euce_cylSlabMap φ) (euce_cylSlabMap φ_inv) := by
    intro R₀ z_a z_b domTris tgtTris φ φ_inv hzab hPaired hRimId
    have hPaired_inv := hPairedSymm hPaired
    have ⟨hNeD, hLenDU, hDetD, hDetU, hPwD, hPwU, hCovD, hCovU, _, _, _, _, _⟩ := hPaired
    have hLen3 := hCylLen3 z_a z_b
    let L_dom := domTris.flatMap (euce_cylTriTets z_a z_b)
    let L_tgt := tgtTris.flatMap (euce_cylTriTets z_a z_b)
    let L_cyl := List.zip L_dom L_tgt
    have hLenL : L_dom.length = L_tgt.length := by
      rw [hFlatMap3Len _ hLen3 domTris, hFlatMap3Len _ hLen3 tgtTris, hLenDU]
    have hLenZip : L_cyl.length = L_dom.length := by
      dsimp only [L_cyl]; rw [List.length_zip, hLenL, min_self]
    have hNeCyl : L_cyl ≠ [] := by
      have hposD : 0 < domTris.length := List.length_pos_of_ne_nil hNeD
      have hposZip : 0 < L_cyl.length := by
        rw [hLenZip, hFlatMap3Len _ hLen3 domTris]; omega
      exact List.ne_nil_of_length_pos hposZip
    obtain ⟨hDets_dom, hPart_dom⟩ := hPrismPart R₀ z_a z_b domTris hzab hDetD hPwD hCovD
    obtain ⟨hDets_tgt, hPart_tgt⟩ := hPrismPart R₀ z_a z_b tgtTris hzab hDetU hPwU hCovU
    have hMapFst : L_cyl.map Prod.fst = L_dom := List.map_fst_zip (le_of_eq hLenL)
    have hMapSnd : L_cyl.map Prod.snd = L_tgt := List.map_snd_zip (le_of_eq hLenL.symm)
    have hCylAgree : ∀ (dTris uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (ψ ψ_inv : ℝ × ℝ → ℝ × ℝ),
        IsPairedTri2D (closedSquare2 R₀) dTris uTris ψ ψ_inv →
        ∀ (r : ℕ) (hr_d : r < dTris.length) (hr_u : r < uTris.length)
          (m : ℕ) (hm : m < 3) (x : R3),
          let T := (euce_cylTriTets z_a z_b (dTris[r]'hr_d))[m]'(by rw [hLen3]; exact hm)
          let S := (euce_cylTriTets z_a z_b (uTris[r]'hr_u))[m]'(by rw [hLen3]; exact hm)
          x ∈ polyCellSet (tetCell T) →
          tetAffineMap T S x = euce_cylSlabMap ψ x := by
      intro dTris uTris ψ ψ_inv hP r hr_d hr_u m hm x
      dsimp only
      intro hx
      let d := dTris[r]'hr_d
      let u := uTris[r]'hr_u
      let T := (euce_cylTriTets z_a z_b d)[m]'(by rw [hLen3]; exact hm)
      let S := (euce_cylTriTets z_a z_b u)[m]'(by rw [hLen3]; exact hm)
      have hDT : 0 < tetDet T := by
        rw [hCylTetDet z_a z_b d m hm]
        exact mul_pos (by linarith) (hP.2.2.1 d (List.getElem_mem _))
      obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hsum, hx_eq⟩ :=
        (hTetCellIff T hDT x).mp hx
      have hAff := hTetAffBary T S w₀ w₁ w₂ w₃ hDT hsum
      rw [← hx_eq] at hAff
      rw [hAff]
      have hBary := hP.2.2.2.2.2.2.2.2.2.2.2.2 ⟨r, hr_d⟩ hr_u
      dsimp only at hBary
      interval_cases m
      · have hxy : (x 0, x 1) = w₀ • d.1 + w₁ • d.2.1 + (w₂ + w₃) • d.2.2 := by
          rw [hx_eq]; dsimp only [T]; unfold euce_cylTriTets; dsimp only [List.getElem_cons_zero, liftPt2D]
          ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, hMk0, hMk1,
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        have hψ := (hBary w₀ w₁ (w₂ + w₃) hw0 hw1 (by linarith) (by linarith)).1
        unfold euce_cylSlabMap
        rw [hxy, hψ, hx_eq]
        dsimp only [S, T, u]; unfold euce_cylTriTets; dsimp only [List.getElem_cons_zero, liftPt2D]
        refine hEqR3 ?_ ?_ ?_
        · simp only [PiLp.add_apply, PiLp.smul_apply, hMk0, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, hMk1, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, hMk2, smul_eq_mul]
      · have hxy : (x 0, x 1) = w₀ • d.1 + (w₁ + w₃) • d.2.1 + w₂ • d.2.2 := by
          rw [hx_eq]; dsimp only [T]; unfold euce_cylTriTets; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, liftPt2D]
          ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, hMk0, hMk1,
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        have hψ := (hBary w₀ (w₁ + w₃) w₂ hw0 (by linarith) hw2 (by linarith)).1
        unfold euce_cylSlabMap
        rw [hxy, hψ, hx_eq]
        dsimp only [S, T, u]; unfold euce_cylTriTets; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, liftPt2D]
        refine hEqR3 ?_ ?_ ?_
        · simp only [PiLp.add_apply, PiLp.smul_apply, hMk0, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, hMk1, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, hMk2, smul_eq_mul]
      · have hxy : (x 0, x 1) = (w₀ + w₁) • d.1 + w₂ • d.2.1 + w₃ • d.2.2 := by
          rw [hx_eq]; dsimp only [T]; unfold euce_cylTriTets; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, liftPt2D]
          ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, hMk0, hMk1,
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        have hψ := (hBary (w₀ + w₁) w₂ w₃ (by linarith) hw2 hw3 (by linarith)).1
        unfold euce_cylSlabMap
        rw [hxy, hψ, hx_eq]
        dsimp only [S, T, u]; unfold euce_cylTriTets; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, liftPt2D]
        refine hEqR3 ?_ ?_ ?_
        · simp only [PiLp.add_apply, PiLp.smul_apply, hMk0, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, hMk1, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, hMk2, smul_eq_mul]
    refine ⟨L_cyl, hNeCyl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.getElem_of_mem hp with ⟨idx, hidx, rfl⟩
      rw [List.getElem_zip]
      exact ⟨hDets_dom _ (List.getElem_mem _), hDets_tgt _ (List.getElem_mem _)⟩
    · have hm1 : L_cyl.map (fun p => tetCell p.1) = L_dom.map tetCell := by
        simpa only [List.map_map, Function.comp_def] using congrArg (List.map tetCell) hMapFst
      rw [hm1]; exact hPart_dom
    · have hm2 : L_cyl.map (fun p => tetCell p.2) = L_tgt.map tetCell := by
        simpa only [List.map_map, Function.comp_def] using congrArg (List.map tetCell) hMapSnd
      rw [hm2]; exact hPart_tgt
    · intro p hp x hx
      rcases List.getElem_of_mem hp with ⟨idx, hidx, rfl⟩
      have hidxD : idx < (domTris.flatMap (euce_cylTriTets z_a z_b)).length := by rwa [← hLenZip]
      have hidxU : idx < (tgtTris.flatMap (euce_cylTriTets z_a z_b)).length := by rwa [← hLenL]
      have hrD : idx / 3 < domTris.length := by
        have h1 := hFlatMap3Len _ hLen3 domTris; omega
      have hrU : idx / 3 < tgtTris.length := by omega
      have hm : idx % 3 < 3 := by omega
      rw [List.getElem_zip] at hx ⊢
      dsimp only at hx ⊢
      rw [hFlatMap3Get _ hLen3 domTris idx hidxD hrD] at hx ⊢
      rw [hFlatMap3Get _ hLen3 tgtTris idx hidxU hrU]
      exact hCylAgree domTris tgtTris φ φ_inv hPaired (idx / 3) hrD hrU (idx % 3) hm x hx
    · intro p hp y hy
      rcases List.getElem_of_mem hp with ⟨idx, hidx, rfl⟩
      have hidxD : idx < (domTris.flatMap (euce_cylTriTets z_a z_b)).length := by rwa [← hLenZip]
      have hidxU : idx < (tgtTris.flatMap (euce_cylTriTets z_a z_b)).length := by rwa [← hLenL]
      have hrD : idx / 3 < domTris.length := by
        have h1 := hFlatMap3Len _ hLen3 domTris; omega
      have hrU : idx / 3 < tgtTris.length := by omega
      have hm : idx % 3 < 3 := by omega
      rw [List.getElem_zip] at hy ⊢
      dsimp only at hy ⊢
      rw [hFlatMap3Get _ hLen3 tgtTris idx hidxU hrU] at hy ⊢
      rw [hFlatMap3Get _ hLen3 domTris idx hidxD hrD]
      exact hCylAgree tgtTris domTris φ_inv φ hPaired_inv (idx / 3) hrU hrD (idx % 3) hm y hy
    · intro x hx hmax
      obtain ⟨h1, h2⟩ := hRimId (x 0, x 1) ⟨hx.1, hx.2.1⟩ hmax
      exact ⟨by unfold euce_cylSlabMap; rw [h1, hLiftXY],
             by unfold euce_cylSlabMap; rw [h2, hLiftXY]⟩

  
  have hPG_nonneg : ∀ {v a b t : ℝ}, 0 < a → 0 < b → 0 ≤ euce_pairGauge v a b t := by
    intro v a b t ha hb
    unfold euce_pairGauge
    rcases le_total v t with h | h
    · exact le_trans (div_nonneg (by linarith) (le_of_lt ha)) (le_max_left _ _)
    · exact le_trans (div_nonneg (by linarith) (le_of_lt hb)) (le_max_right _ _)

  have hPG_le : ∀ {v a b t c : ℝ}, 0 < a → 0 < b →
      (euce_pairGauge v a b t ≤ c ↔ t - v ≤ c * a ∧ v - t ≤ c * b) := by
    intro v a b t c ha hb
    unfold euce_pairGauge
    rw [max_le_iff, div_le_iff₀ ha, div_le_iff₀ hb]

  have hPG_zero : ∀ {v a b t : ℝ}, 0 < a → 0 < b →
      (euce_pairGauge v a b t = 0 ↔ t = v) := by
    intro v a b t ha hb
    constructor
    · intro h0
      have hle := (hPG_le ha hb).mp (le_of_eq h0)
      linarith
    · rintro rfl
      exact le_antisymm ((hPG_le ha hb).mpr ⟨by linarith, by linarith⟩) (hPG_nonneg ha hb)

  have hPG_symm_one : ∀ {R v t : ℝ}, |v| < R →
      (euce_pairGauge v (R - v) (R + v) t ≤ 1 ↔ |t| ≤ R) ∧
      (euce_pairGauge v (R - v) (R + v) t = 1 ↔ |t| ≤ R ∧ (t = R ∨ t = -R)) := by
    intro R v t hv
    rcases abs_lt.mp hv with ⟨hv_lo, hv_hi⟩
    have ha : 0 < R - v := by linarith
    have hb : 0 < R + v := by linarith
    have hLe : euce_pairGauge v (R - v) (R + v) t ≤ 1 ↔ |t| ≤ R := by
      rw [hPG_le ha hb, abs_le]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    refine ⟨hLe, ?_⟩
    constructor
    · intro h1
      have htR : |t| ≤ R := hLe.mp (le_of_eq h1)
      refine ⟨htR, ?_⟩
      unfold euce_pairGauge at h1
      rcases max_choice ((t - v) / (R - v)) ((v - t) / (R + v)) with hm | hm
      · rw [hm, div_eq_one_iff_eq (ne_of_gt ha)] at h1
        exact Or.inl (by linarith)
      · rw [hm, div_eq_one_iff_eq (ne_of_gt hb)] at h1
        exact Or.inr (by linarith)
    · rintro ⟨htR, rfl | rfl⟩
      · refine le_antisymm (hLe.mpr htR) ?_
        unfold euce_pairGauge
        rw [div_self (ne_of_gt ha)]
        exact le_max_left _ _
      · refine le_antisymm (hLe.mpr htR) ?_
        unfold euce_pairGauge
        have hsub : v - -R = R + v := by ring
        rw [hsub, div_self (ne_of_gt hb)]
        exact le_max_right _ _

  have hPG_z_one : ∀ {z_hi v₂ z_top t : ℝ}, z_hi < v₂ → v₂ < z_top →
      (euce_pairGauge v₂ (z_top - v₂) (v₂ - z_hi) t ≤ 1 ↔ z_hi ≤ t ∧ t ≤ z_top) ∧
      (euce_pairGauge v₂ (z_top - v₂) (v₂ - z_hi) t = 1 ↔
        (z_hi ≤ t ∧ t ≤ z_top) ∧ (t = z_top ∨ t = z_hi)) := by
    intro z_hi v₂ z_top t hlo hhi
    have ha : 0 < z_top - v₂ := by linarith
    have hb : 0 < v₂ - z_hi := by linarith
    have hLe : euce_pairGauge v₂ (z_top - v₂) (v₂ - z_hi) t ≤ 1 ↔ z_hi ≤ t ∧ t ≤ z_top := by
      rw [hPG_le ha hb]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    refine ⟨hLe, ?_⟩
    constructor
    · intro h1
      have htz := hLe.mp (le_of_eq h1)
      refine ⟨htz, ?_⟩
      unfold euce_pairGauge at h1
      rcases max_choice ((t - v₂) / (z_top - v₂)) ((v₂ - t) / (v₂ - z_hi)) with hm | hm
      · rw [hm, div_eq_one_iff_eq (ne_of_gt ha)] at h1
        exact Or.inl (by linarith)
      · rw [hm, div_eq_one_iff_eq (ne_of_gt hb)] at h1
        exact Or.inr (by linarith)
    · rintro ⟨htz, rfl | rfl⟩
      · refine le_antisymm (hLe.mpr htz) ?_
        unfold euce_pairGauge
        rw [div_self (ne_of_gt ha)]
        exact le_max_left _ _
      · refine le_antisymm (hLe.mpr htz) ?_
        unfold euce_pairGauge
        rw [div_self (ne_of_gt hb)]
        exact le_max_right _ _

  have hPG_homog : ∀ {v a b s d : ℝ}, 0 ≤ s →
      euce_pairGauge v a b (v + s * d) = s * euce_pairGauge v a b (v + d) := by
    intro v a b s d hs
    unfold euce_pairGauge
    rw [show (v + s * d - v) / a = s * ((v + d - v) / a) by ring,
        show (v - (v + s * d)) / b = s * ((v - (v + d)) / b) by ring,
        ← mul_max_of_nonneg _ _ hs]

  have hParaCov : ∀ (v_top P₀₀ P₁₀ P₁₁ P₀₁ : R3),
      P₀₁ = P₀₀ + P₁₁ - P₁₀ →
      ∀ {s ξ ζ : ℝ}, 0 ≤ s → s ≤ 1 → 0 ≤ ξ → ξ ≤ 1 → 0 ≤ ζ → ζ ≤ 1 →
      let b := P₀₀ + ξ • (P₁₀ - P₀₀) + ζ • (P₁₁ - P₁₀)
      let x := (1 - s) • v_top + s • b
      (ζ ≤ ξ →
        ∃ w₀ w₁ w₂ w₃ : ℝ,
          0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₀ + w₁ + w₂ + w₃ = 1 ∧
          x = w₀ • v_top + w₁ • P₀₀ + w₂ • P₁₀ + w₃ • P₁₁) ∧
      (ξ ≤ ζ →
        ∃ w₀ w₁ w₂ w₃ : ℝ,
          0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₀ + w₁ + w₂ + w₃ = 1 ∧
          x = w₀ • v_top + w₁ • P₀₀ + w₂ • P₁₁ + w₃ • P₀₁) := by
    intro v_top P₀₀ P₁₀ P₁₁ P₀₁ hPara s ξ ζ hs0 hs1 hξ0 hξ1 hζ0 hζ1
    dsimp only
    constructor
    · intro hle
      refine ⟨1 - s, s * (1 - ξ), s * (ξ - ζ), s * ζ,
        by linarith, mul_nonneg hs0 (by linarith), mul_nonneg hs0 (by linarith),
        mul_nonneg hs0 hζ0, by ring, ?_⟩
      refine hEqR3 ?_ ?_ ?_ <;> {
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      }
    · intro hle
      refine ⟨1 - s, s * (1 - ζ), s * ξ, s * (ζ - ξ),
        by linarith, mul_nonneg hs0 (by linarith), mul_nonneg hs0 hξ0,
        mul_nonneg hs0 (by linarith), by ring, ?_⟩
      refine hEqR3 ?_ ?_ ?_ <;> {
        rw [hPara]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      }

  have hParaIntLo : ∀ (v_top P₀₀ P₁₀ P₁₁ : R3) {w₀ w₁ w₂ w₃ : ℝ},
      0 < w₀ → 0 < w₁ → 0 < w₂ → 0 < w₃ → w₀ + w₁ + w₂ + w₃ = 1 →
      ∃ s' ξ ζ : ℝ,
        0 < s' ∧ 0 < ζ ∧ ζ < ξ ∧ ξ < 1 ∧
        w₀ • v_top + w₁ • P₀₀ + w₂ • P₁₀ + w₃ • P₁₁ =
          (1 - s') • v_top + s' • (P₀₀ + ξ • (P₁₀ - P₀₀) + ζ • (P₁₁ - P₁₀)) := by
    intro v_top P₀₀ P₁₀ P₁₁ w₀ w₁ w₂ w₃ hw0 hw1 hw2 hw3 hsum
    let s' : ℝ := w₁ + w₂ + w₃
    have hs' : 0 < s' := by dsimp only [s']; linarith
    have hs'_ne : s' ≠ 0 := ne_of_gt hs'
    let ξ : ℝ := (w₂ + w₃) / s'
    let ζ : ℝ := w₃ / s'
    have hζ0 : 0 < ζ := div_pos hw3 hs'
    have hζξ : ζ < ξ := (div_lt_div_iff_of_pos_right hs').mpr (by linarith)
    have hξ1 : ξ < 1 := (div_lt_one hs').mpr (by dsimp only [s']; linarith)
    have hsξ : s' * ξ = w₂ + w₃ := mul_div_cancel₀ _ hs'_ne
    have hsζ : s' * ζ = w₃ := mul_div_cancel₀ _ hs'_ne
    refine ⟨s', ξ, ζ, hs', hζ0, hζξ, hξ1, ?_⟩
    refine hEqR3 ?_ ?_ ?_ <;> {
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination
        -((P₁₀ _ - P₀₀ _)) * hsξ - ((P₁₁ _ - P₁₀ _)) * hsζ + (v_top _) * hsum
    }

  have hParaIntHi : ∀ (v_top P₀₀ P₁₀ P₁₁ P₀₁ : R3),
      P₀₁ = P₀₀ + P₁₁ - P₁₀ →
      ∀ {w₀ w₁ w₂ w₃ : ℝ},
        0 < w₀ → 0 < w₁ → 0 < w₂ → 0 < w₃ → w₀ + w₁ + w₂ + w₃ = 1 →
        ∃ s' ξ ζ : ℝ,
          0 < s' ∧ 0 < ξ ∧ ξ < ζ ∧ ζ < 1 ∧
          w₀ • v_top + w₁ • P₀₀ + w₂ • P₁₁ + w₃ • P₀₁ =
            (1 - s') • v_top + s' • (P₀₀ + ξ • (P₁₀ - P₀₀) + ζ • (P₁₁ - P₁₀)) := by
    intro v_top P₀₀ P₁₀ P₁₁ P₀₁ hPara w₀ w₁ w₂ w₃ hw0 hw1 hw2 hw3 hsum
    let s' : ℝ := w₁ + w₂ + w₃
    have hs' : 0 < s' := by dsimp only [s']; linarith
    have hs'_ne : s' ≠ 0 := ne_of_gt hs'
    let ξ : ℝ := w₂ / s'
    let ζ : ℝ := (w₂ + w₃) / s'
    have hξ0 : 0 < ξ := div_pos hw2 hs'
    have hξζ : ξ < ζ := (div_lt_div_iff_of_pos_right hs').mpr (by linarith)
    have hζ1 : ζ < 1 := (div_lt_one hs').mpr (by dsimp only [s']; linarith)
    have hsξ : s' * ξ = w₂ := mul_div_cancel₀ _ hs'_ne
    have hsζ : s' * ζ = w₂ + w₃ := mul_div_cancel₀ _ hs'_ne
    refine ⟨s', ξ, ζ, hs', hξ0, hξζ, hζ1, ?_⟩
    refine hEqR3 ?_ ?_ ?_ <;> {
      rw [hPara]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination
        -((P₁₀ _ - P₀₀ _)) * hsξ - ((P₁₁ _ - P₁₀ _)) * hsζ + (v_top _) * hsum
    }

  
  intro hBoxExt R₀ z_0 z_cut z_hi y_L y_R v_top L_low Φ_low Φ_low_inv
    domTris_cut tgtTris_cut φ_cut φ_cut_inv
    hR₀ hz_0_cut hz_cut_hi hz_hi_v hv_x hv_y hy_L hy_R
    hSlab_low hEnds_low hPaired hRim

  have hR₀_pos : 0 < R₀ := by linarith
  have h2R₀_pos : 0 < 2 * R₀ := by linarith
  have h2R₀_ne : 2 * R₀ ≠ 0 := ne_of_gt h2R₀_pos
  have hz_v_top : v_top 2 < v_top 2 + 1 := by linarith
  have hz_hi_top : z_hi < v_top 2 + 1 := by linarith
  have hDzc_pos : 0 < (v_top 2 + 1) - z_hi := by linarith
  have hDzc_ne : (v_top 2 + 1) - z_hi ≠ 0 := ne_of_gt hDzc_pos

  have hRimId : ∀ p ∈ closedSquare2 R₀, max (|p.1|) (|p.2|) = R₀ →
      φ_cut p = p ∧ φ_cut_inv p = p := by
    intro p ⟨hp1, hp2⟩ hmax
    rcases abs_le.mp hp1 with ⟨hp1_lo, hp1_hi⟩
    rcases abs_le.mp hp2 with ⟨hp2_lo, hp2_hi⟩
    rcases abs_lt.mp hy_L with ⟨hyL_lo, hyL_hi⟩
    rcases abs_lt.mp hy_R with ⟨hyR_lo, hyR_hi⟩
    have hmax_or : |p.1| = R₀ ∨ |p.2| = R₀ := by
      rcases max_choice (|p.1|) (|p.2|) with hm | hm
      · exact Or.inl (hm.symm.trans hmax)
      · exact Or.inr (hm.symm.trans hmax)
    rcases hmax_or with h1_abs | h2_abs
    · rcases (abs_eq (le_of_lt hR₀_pos)).mp h1_abs with hp1_eq | hp1_eq
      · rcases le_total p.2 y_R with hy | hy
        · have hden : 0 < y_R + R₀ := by linarith
          let α : ℝ := (p.2 + R₀) / (y_R + R₀)
          have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) (le_of_lt hden), (div_le_one hden).mpr (by linarith)⟩
          have hseg := (hRim ⟨1, by decide⟩).2.2 α hα
          have hpt : (1 - α) • (R₀, -R₀) + α • (R₀, y_R) = p := by
            ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hp1_eq]; ring
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
              dsimp only [α]; field_simp [ne_of_gt hden]; ring
          change φ_cut ((1 - α) • (R₀, -R₀) + α • (R₀, y_R)) = (1 - α) • (R₀, -R₀) + α • (R₀, y_R) ∧
            φ_cut_inv ((1 - α) • (R₀, -R₀) + α • (R₀, y_R)) = (1 - α) • (R₀, -R₀) + α • (R₀, y_R) at hseg
          rwa [hpt] at hseg
        · have hden : 0 < R₀ - y_R := by linarith
          let α : ℝ := (p.2 - y_R) / (R₀ - y_R)
          have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) (le_of_lt hden), (div_le_one hden).mpr (by linarith)⟩
          have hseg := (hRim ⟨2, by decide⟩).2.2 α hα
          have hpt : (1 - α) • (R₀, y_R) + α • (R₀, R₀) = p := by
            ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hp1_eq]; ring
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
              dsimp only [α]; field_simp [ne_of_gt hden]; ring
          change φ_cut ((1 - α) • (R₀, y_R) + α • (R₀, R₀)) = (1 - α) • (R₀, y_R) + α • (R₀, R₀) ∧
            φ_cut_inv ((1 - α) • (R₀, y_R) + α • (R₀, R₀)) = (1 - α) • (R₀, y_R) + α • (R₀, R₀) at hseg
          rwa [hpt] at hseg
      · rcases le_total y_L p.2 with hy | hy
        · have hden : 0 < R₀ - y_L := by linarith
          let α : ℝ := (R₀ - p.2) / (R₀ - y_L)
          have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) (le_of_lt hden), (div_le_one hden).mpr (by linarith)⟩
          have hseg := (hRim ⟨4, by decide⟩).2.2 α hα
          have hpt : (1 - α) • (-R₀, R₀) + α • (-R₀, y_L) = p := by
            ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hp1_eq]; ring
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
              dsimp only [α]; field_simp [ne_of_gt hden]; ring
          change φ_cut ((1 - α) • (-R₀, R₀) + α • (-R₀, y_L)) = (1 - α) • (-R₀, R₀) + α • (-R₀, y_L) ∧
            φ_cut_inv ((1 - α) • (-R₀, R₀) + α • (-R₀, y_L)) = (1 - α) • (-R₀, R₀) + α • (-R₀, y_L) at hseg
          rwa [hpt] at hseg
        · have hden : 0 < y_L + R₀ := by linarith
          let α : ℝ := (y_L - p.2) / (y_L + R₀)
          have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) (le_of_lt hden), (div_le_one hden).mpr (by linarith)⟩
          have hseg := (hRim ⟨5, by decide⟩).2.2 α hα
          have hpt : (1 - α) • (-R₀, y_L) + α • (-R₀, -R₀) = p := by
            ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hp1_eq]; ring
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
              dsimp only [α]; field_simp [ne_of_gt hden]; ring
          change φ_cut ((1 - α) • (-R₀, y_L) + α • (-R₀, -R₀)) = (1 - α) • (-R₀, y_L) + α • (-R₀, -R₀) ∧
            φ_cut_inv ((1 - α) • (-R₀, y_L) + α • (-R₀, -R₀)) = (1 - α) • (-R₀, y_L) + α • (-R₀, -R₀) at hseg
          rwa [hpt] at hseg
    · rcases (abs_eq (le_of_lt hR₀_pos)).mp h2_abs with hp2_eq | hp2_eq
      · let α : ℝ := (R₀ - p.1) / (2 * R₀)
        have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) (le_of_lt h2R₀_pos), (div_le_one h2R₀_pos).mpr (by linarith)⟩
        have hseg := (hRim ⟨3, by decide⟩).2.2 α hα
        have hpt : (1 - α) • (R₀, R₀) + α • (-R₀, R₀) = p := by
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            dsimp only [α]; field_simp [h2R₀_ne]; ring
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hp2_eq]; ring
        change φ_cut ((1 - α) • (R₀, R₀) + α • (-R₀, R₀)) = (1 - α) • (R₀, R₀) + α • (-R₀, R₀) ∧
          φ_cut_inv ((1 - α) • (R₀, R₀) + α • (-R₀, R₀)) = (1 - α) • (R₀, R₀) + α • (-R₀, R₀) at hseg
        rwa [hpt] at hseg
      · let α : ℝ := (p.1 + R₀) / (2 * R₀)
        have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) (le_of_lt h2R₀_pos), (div_le_one h2R₀_pos).mpr (by linarith)⟩
        have hseg := (hRim ⟨0, by decide⟩).2.2 α hα
        have hpt : (1 - α) • (-R₀, -R₀) + α • (R₀, -R₀) = p := by
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            dsimp only [α]; field_simp [h2R₀_ne]; ring
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hp2_eq]; ring
        change φ_cut ((1 - α) • (-R₀, -R₀) + α • (R₀, -R₀)) = (1 - α) • (-R₀, -R₀) + α • (R₀, -R₀) ∧
          φ_cut_inv ((1 - α) • (-R₀, -R₀) + α • (R₀, -R₀)) = (1 - α) • (-R₀, -R₀) + α • (R₀, -R₀) at hseg
        rwa [hpt] at hseg

  obtain ⟨L_cyl, hSlab_cyl⟩ :=
    hCylSlab R₀ z_cut z_hi domTris_cut tgtTris_cut φ_cut φ_cut_inv hz_cut_hi hPaired hRimId

  
  have hv_xR : |v_top 0| < R₀ := by linarith
  have hv_yR : |v_top 1| < R₀ := by linarith
  rcases abs_lt.mp hv_xR with ⟨hvx_lo, hvx_hi⟩
  rcases abs_lt.mp hv_yR with ⟨hvy_lo, hvy_hi⟩

  have hμ_nonneg : ∀ x : R3, 0 ≤ euce_upperBoxGauge R₀ z_hi v_top x := fun x =>
    le_trans (hPG_nonneg (by linarith) (by linarith)) (le_max_left _ _)

  have hμ_zero : ∀ x : R3, euce_upperBoxGauge R₀ z_hi v_top x = 0 ↔ x = v_top := by
    intro x
    have h0_nn : 0 ≤ euce_pairGauge (v_top 0) (R₀ - v_top 0) (R₀ + v_top 0) (x 0) :=
      hPG_nonneg (by linarith) (by linarith)
    have h1_nn : 0 ≤ euce_pairGauge (v_top 1) (R₀ - v_top 1) (R₀ + v_top 1) (x 1) :=
      hPG_nonneg (by linarith) (by linarith)
    have h2_nn : 0 ≤ euce_pairGauge (v_top 2) ((v_top 2 + 1) - v_top 2) (v_top 2 - z_hi) (x 2) :=
      hPG_nonneg (by linarith) (by linarith)
    constructor
    · intro h0
      have hle : euce_upperBoxGauge R₀ z_hi v_top x ≤ 0 := le_of_eq h0
      unfold euce_upperBoxGauge at hle
      dsimp only at hle
      rcases max_le_iff.mp hle with ⟨hle0, hle12⟩
      rcases max_le_iff.mp hle12 with ⟨hle1, hle2⟩
      exact hEqR3
        ((hPG_zero (by linarith) (by linarith)).mp (le_antisymm hle0 h0_nn))
        ((hPG_zero (by linarith) (by linarith)).mp (le_antisymm hle1 h1_nn))
        ((hPG_zero (by linarith) (by linarith)).mp (le_antisymm hle2 h2_nn))
    · rintro rfl
      unfold euce_upperBoxGauge; dsimp only
      rw [(hPG_zero (by linarith) (by linarith)).mpr rfl,
          (hPG_zero (by linarith) (by linarith)).mpr rfl,
          (hPG_zero (by linarith) (by linarith)).mpr rfl, max_self, max_self]

  have hμ_le_one : ∀ x : R3,
      euce_upperBoxGauge R₀ z_hi v_top x ≤ 1 ↔ x ∈ box3D R₀ z_hi (v_top 2 + 1) := by
    intro x
    unfold euce_upperBoxGauge box3D; dsimp only
    rw [max_le_iff, max_le_iff,
        (hPG_symm_one hv_xR).1, (hPG_symm_one hv_yR).1,
        (hPG_z_one hz_hi_v hz_v_top).1]
    simp only [Set.mem_ofPred_eq]

  have hμ_eq_one : ∀ b : R3, euce_upperBoxGauge R₀ z_hi v_top b = 1 ↔
      b ∈ box3D R₀ z_hi (v_top 2 + 1) ∧
        (b 0 = R₀ ∨ b 0 = -R₀ ∨ b 1 = R₀ ∨ b 1 = -R₀ ∨ b 2 = v_top 2 + 1 ∨ b 2 = z_hi) := by
    intro b
    constructor
    · intro h1
      have hbox : b ∈ box3D R₀ z_hi (v_top 2 + 1) := (hμ_le_one b).mp (le_of_eq h1)
      refine ⟨hbox, ?_⟩
      unfold euce_upperBoxGauge at h1; dsimp only at h1
      rcases max_choice (euce_pairGauge (v_top 0) (R₀ - v_top 0) (R₀ + v_top 0) (b 0))
          (max (euce_pairGauge (v_top 1) (R₀ - v_top 1) (R₀ + v_top 1) (b 1))
               (euce_pairGauge (v_top 2) ((v_top 2 + 1) - v_top 2) (v_top 2 - z_hi) (b 2))) with hm0 | hm12
      · rw [hm0] at h1
        rcases ((hPG_symm_one hv_xR).2.mp h1).2 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rw [hm12] at h1
        rcases max_choice (euce_pairGauge (v_top 1) (R₀ - v_top 1) (R₀ + v_top 1) (b 1))
            (euce_pairGauge (v_top 2) ((v_top 2 + 1) - v_top 2) (v_top 2 - z_hi) (b 2)) with hm1 | hm2
        · rw [hm1] at h1
          rcases ((hPG_symm_one hv_yR).2.mp h1).2 with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · rw [hm2] at h1
          rcases ((hPG_z_one hz_hi_v hz_v_top).2.mp h1).2 with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · rintro ⟨hbox, hface⟩
      refine le_antisymm ((hμ_le_one b).mpr hbox) ?_
      unfold euce_upperBoxGauge; dsimp only
      rcases hface with h0 | h0 | h1 | h1 | h2 | h2
      · rw [(hPG_symm_one hv_xR).2.mpr ⟨hbox.1, Or.inl h0⟩]; exact le_max_left _ _
      · rw [(hPG_symm_one hv_xR).2.mpr ⟨hbox.1, Or.inr h0⟩]; exact le_max_left _ _
      · rw [(hPG_symm_one hv_yR).2.mpr ⟨hbox.2.1, Or.inl h1⟩]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [(hPG_symm_one hv_yR).2.mpr ⟨hbox.2.1, Or.inr h1⟩]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [(hPG_z_one hz_hi_v hz_v_top).2.mpr ⟨⟨hbox.2.2.1, hbox.2.2.2⟩, Or.inl h2⟩]
        exact le_trans (le_max_right _ _) (le_max_right _ _)
      · rw [(hPG_z_one hz_hi_v hz_v_top).2.mpr ⟨⟨hbox.2.2.1, hbox.2.2.2⟩, Or.inr h2⟩]
        exact le_trans (le_max_right _ _) (le_max_right _ _)

  have hμ_homog : ∀ (u : R3) (s : ℝ), 0 ≤ s →
      euce_upperBoxGauge R₀ z_hi v_top (v_top + s • u) =
        s * euce_upperBoxGauge R₀ z_hi v_top (v_top + u) := by
    intro u s hs
    unfold euce_upperBoxGauge; dsimp only
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hPG_homog hs, hPG_homog hs, hPG_homog hs,
        ← mul_max_of_nonneg _ _ hs, ← mul_max_of_nonneg _ _ hs]

  have hμ_ray : ∀ (b : R3) (s : ℝ), 0 < s → euce_upperBoxGauge R₀ z_hi v_top b = 1 →
      let x := (1 - s) • v_top + s • b
      euce_upperBoxGauge R₀ z_hi v_top x = s ∧
        v_top + (euce_upperBoxGauge R₀ z_hi v_top x)⁻¹ • (x - v_top) = b := by
    intro b s hs hμb
    have hs_ne : s ≠ 0 := ne_of_gt hs
    let x := (1 - s) • v_top + s • b
    have hx_ray : x = v_top + s • (b - v_top) := by
      dsimp only [x]; simp only [sub_smul, smul_sub, one_smul]; abel
    have hbv : v_top + (b - v_top) = b := by abel
    have hμx : euce_upperBoxGauge R₀ z_hi v_top x = s := by
      rw [hx_ray, hμ_homog (b - v_top) s (le_of_lt hs), hbv, hμb, mul_one]
    refine ⟨hμx, ?_⟩
    rw [hμx, show x - v_top = s • (b - v_top) by rw [hx_ray]; abel,
        smul_smul, inv_mul_cancel₀ hs_ne, one_smul, hbv]

  have hUpperMapEval : ∀ (φ : ℝ × ℝ → ℝ × ℝ) (x : R3),
      euce_upperConeMap R₀ z_hi v_top φ x =
        let s := euce_upperBoxGauge R₀ z_hi v_top x
        if s = 0 then v_top
        else
          let b := v_top + s⁻¹ • (x - v_top)
          if b 2 = z_hi then (1 - s) • v_top + s • liftPt2D z_hi (φ (b 0, b 1))
          else x := by
    intro φ x; unfold euce_upperConeMap; simp only [decide_eq_true_eq]

  have hBotConeDet : ∀ d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      tetDet (euce_botCone z_hi v_top d) = (v_top 2 - z_hi) * det2D (d.2.1 - d.1) (d.2.2 - d.1) := by
    intro d; unfold euce_botCone
    dsimp only [tetDet, det3Vec, det2D, liftPt2D]
    simp only [PiLp.sub_apply, hMk0, hMk1, hMk2, Prod.fst_sub, Prod.snd_sub]; ring

  have hOuterLen : (euce_outerTets R₀ z_hi v_top).length = 10 := rfl

  have hOuterDetPos : ∀ (k : ℕ) (hk : k < 10),
      0 < tetDet ((euce_outerTets R₀ z_hi v_top)[k]'(by rw [hOuterLen]; exact hk)) := by
    intro k hk
    interval_cases k
    · have hd : tetDet ((euce_outerTets R₀ z_hi v_top)[0]'(by simp [euce_outerTets])) = 4 * R₀ ^ 2 := by
        unfold euce_outerTets; dsimp only [List.getElem_cons_zero, tetDet, det3Vec]
        simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
      rw [hd]; positivity
    · have hd : tetDet ((euce_outerTets R₀ z_hi v_top)[1]'(by simp [euce_outerTets])) = 4 * R₀ ^ 2 := by
        unfold euce_outerTets; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero, tetDet, det3Vec]
        simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
      rw [hd]; positivity
    · have hd : tetDet ((euce_outerTets R₀ z_hi v_top)[2]'(by simp [euce_outerTets])) =
          2 * R₀ * (R₀ + v_top 1) * ((v_top 2 + 1) - z_hi) := by
        unfold euce_outerTets; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero, tetDet, det3Vec]
        simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
      rw [hd]; exact mul_pos (mul_pos h2R₀_pos (by linarith)) hDzc_pos
    · have hd : tetDet ((euce_outerTets R₀ z_hi v_top)[3]'(by simp [euce_outerTets])) =
          2 * R₀ * (R₀ + v_top 1) * ((v_top 2 + 1) - z_hi) := by
        unfold euce_outerTets; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero, tetDet, det3Vec]
        simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
      rw [hd]; exact mul_pos (mul_pos h2R₀_pos (by linarith)) hDzc_pos
    · have hd : tetDet ((euce_outerTets R₀ z_hi v_top)[4]'(by simp [euce_outerTets])) =
          2 * R₀ * (R₀ - v_top 1) * ((v_top 2 + 1) - z_hi) := by
        unfold euce_outerTets; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero, tetDet, det3Vec]
        simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
      rw [hd]; exact mul_pos (mul_pos h2R₀_pos (by linarith)) hDzc_pos
    · have hd : tetDet ((euce_outerTets R₀ z_hi v_top)[5]'(by simp [euce_outerTets])) =
          2 * R₀ * (R₀ - v_top 1) * ((v_top 2 + 1) - z_hi) := by
        unfold euce_outerTets; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero, tetDet, det3Vec]
        simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
      rw [hd]; exact mul_pos (mul_pos h2R₀_pos (by linarith)) hDzc_pos
    · have hd : tetDet ((euce_outerTets R₀ z_hi v_top)[6]'(by simp [euce_outerTets])) =
          2 * R₀ * (R₀ + v_top 0) * ((v_top 2 + 1) - z_hi) := by
        unfold euce_outerTets; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero, tetDet, det3Vec]
        simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
      rw [hd]; exact mul_pos (mul_pos h2R₀_pos (by linarith)) hDzc_pos
    · have hd : tetDet ((euce_outerTets R₀ z_hi v_top)[7]'(by simp [euce_outerTets])) =
          2 * R₀ * (R₀ + v_top 0) * ((v_top 2 + 1) - z_hi) := by
        unfold euce_outerTets; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero, tetDet, det3Vec]
        simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
      rw [hd]; exact mul_pos (mul_pos h2R₀_pos (by linarith)) hDzc_pos
    · have hd : tetDet ((euce_outerTets R₀ z_hi v_top)[8]'(by simp [euce_outerTets])) =
          2 * R₀ * (R₀ - v_top 0) * ((v_top 2 + 1) - z_hi) := by
        unfold euce_outerTets; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero, tetDet, det3Vec]
        simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
      rw [hd]; exact mul_pos (mul_pos h2R₀_pos (by linarith)) hDzc_pos
    · have hd : tetDet ((euce_outerTets R₀ z_hi v_top)[9]'(by simp [euce_outerTets])) =
          2 * R₀ * (R₀ - v_top 0) * ((v_top 2 + 1) - z_hi) := by
        unfold euce_outerTets; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero, tetDet, det3Vec]
        simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
      rw [hd]; exact mul_pos (mul_pos h2R₀_pos (by linarith)) hDzc_pos

  have hv_in_box : v_top ∈ box3D R₀ z_hi (v_top 2 + 1) :=
    ⟨le_of_lt hv_xR, le_of_lt hv_yR, le_of_lt hz_hi_v, le_of_lt hz_v_top⟩

  have hCornerInBox : ∀ (sx sy : ℝ) (z : ℝ),
      (sx = R₀ ∨ sx = -R₀) → (sy = R₀ ∨ sy = -R₀) → (z = z_hi ∨ z = v_top 2 + 1) →
      BraidClosure.mkR3 sx sy z ∈ box3D R₀ z_hi (v_top 2 + 1) := by
    intro sx sy z hsx hsy hz
    have hx_abs : |(BraidClosure.mkR3 sx sy z) 0| ≤ R₀ := by
      rw [hMk0]; rcases hsx with rfl | rfl <;> simp [abs_of_pos hR₀_pos]
    have hy_abs : |(BraidClosure.mkR3 sx sy z) 1| ≤ R₀ := by
      rw [hMk1]; rcases hsy with rfl | rfl <;> simp [abs_of_pos hR₀_pos]
    have hz_bd : z_hi ≤ (BraidClosure.mkR3 sx sy z) 2 ∧ (BraidClosure.mkR3 sx sy z) 2 ≤ v_top 2 + 1 := by
      rw [hMk2]
      rcases hz with rfl | rfl
      · exact ⟨le_rfl, le_of_lt hz_hi_top⟩
      · exact ⟨le_of_lt hz_hi_top, le_rfl⟩
    exact ⟨hx_abs, hy_abs, hz_bd.1, hz_bd.2⟩

  have hTriIntOpenSq : ∀ (d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (d.2.1 - d.1) (d.2.2 - d.1) →
      triHull2D d ⊆ closedSquare2 R₀ →
      ∀ {α β γ : ℝ}, 0 < α → 0 < β → 0 < γ → α + β + γ = 1 →
        let q := α • d.1 + β • d.2.1 + γ • d.2.2
        |q.1| < R₀ ∧ |q.2| < R₀ := by
    intro d hDet hd_sub α β γ hα hβ hγ hsum
    have h1 := hd_sub (subset_convexHull ℝ _ (by simp : d.1 ∈ ({d.1, d.2.1, d.2.2} : Set _)))
    have h2 := hd_sub (subset_convexHull ℝ _ (by simp : d.2.1 ∈ ({d.1, d.2.1, d.2.2} : Set _)))
    have h3 := hd_sub (subset_convexHull ℝ _ (by simp : d.2.2 ∈ ({d.1, d.2.1, d.2.2} : Set _)))
    rcases abs_le.mp h1.1 with ⟨h1x_lo, h1x_hi⟩
    rcases abs_le.mp h2.1 with ⟨h2x_lo, h2x_hi⟩
    rcases abs_le.mp h3.1 with ⟨h3x_lo, h3x_hi⟩
    rcases abs_le.mp h1.2 with ⟨h1y_lo, h1y_hi⟩
    rcases abs_le.mp h2.2 with ⟨h2y_lo, h2y_hi⟩
    rcases abs_le.mp h3.2 with ⟨h3y_lo, h3y_hi⟩
    dsimp only [det2D, Prod.fst_sub, Prod.snd_sub] at hDet
    have hStrictLo : ∀ {c₁ c₂ c₃ : ℝ},
        -R₀ ≤ c₁ → -R₀ ≤ c₂ → -R₀ ≤ c₃ →
        ¬ (c₁ = -R₀ ∧ c₂ = -R₀ ∧ c₃ = -R₀) →
        -R₀ < α * c₁ + β * c₂ + γ * c₃ := by
      intro c₁ c₂ c₃ hc1 hc2 hc3 hnot
      have hm1 : 0 ≤ α * (c₁ + R₀) := mul_nonneg (le_of_lt hα) (by linarith)
      have hm2 : 0 ≤ β * (c₂ + R₀) := mul_nonneg (le_of_lt hβ) (by linarith)
      have hm3 : 0 ≤ γ * (c₃ + R₀) := mul_nonneg (le_of_lt hγ) (by linarith)
      have hsum_R : α * (c₁ + R₀) + β * (c₂ + R₀) + γ * (c₃ + R₀) =
          (α * c₁ + β * c₂ + γ * c₃) + R₀ := by linear_combination R₀ * hsum
      by_contra hle
      have heq1 : c₁ + R₀ = 0 :=
        (mul_eq_zero.mp (by linarith : α * (c₁ + R₀) = 0)).resolve_left (ne_of_gt hα)
      have heq2 : c₂ + R₀ = 0 :=
        (mul_eq_zero.mp (by linarith : β * (c₂ + R₀) = 0)).resolve_left (ne_of_gt hβ)
      have heq3 : c₃ + R₀ = 0 :=
        (mul_eq_zero.mp (by linarith : γ * (c₃ + R₀) = 0)).resolve_left (ne_of_gt hγ)
      exact hnot ⟨by linarith, by linarith, by linarith⟩
    have hStrictHi : ∀ {c₁ c₂ c₃ : ℝ},
        c₁ ≤ R₀ → c₂ ≤ R₀ → c₃ ≤ R₀ →
        ¬ (c₁ = R₀ ∧ c₂ = R₀ ∧ c₃ = R₀) →
        α * c₁ + β * c₂ + γ * c₃ < R₀ := by
      intro c₁ c₂ c₃ hc1 hc2 hc3 hnot
      have hm1 : 0 ≤ α * (R₀ - c₁) := mul_nonneg (le_of_lt hα) (by linarith)
      have hm2 : 0 ≤ β * (R₀ - c₂) := mul_nonneg (le_of_lt hβ) (by linarith)
      have hm3 : 0 ≤ γ * (R₀ - c₃) := mul_nonneg (le_of_lt hγ) (by linarith)
      have hsum_R : α * (R₀ - c₁) + β * (R₀ - c₂) + γ * (R₀ - c₃) =
          R₀ - (α * c₁ + β * c₂ + γ * c₃) := by linear_combination R₀ * hsum
      by_contra hge
      have heq1 : R₀ - c₁ = 0 :=
        (mul_eq_zero.mp (by linarith : α * (R₀ - c₁) = 0)).resolve_left (ne_of_gt hα)
      have heq2 : R₀ - c₂ = 0 :=
        (mul_eq_zero.mp (by linarith : β * (R₀ - c₂) = 0)).resolve_left (ne_of_gt hβ)
      have heq3 : R₀ - c₃ = 0 :=
        (mul_eq_zero.mp (by linarith : γ * (R₀ - c₃) = 0)).resolve_left (ne_of_gt hγ)
      exact hnot ⟨by linarith, by linarith, by linarith⟩
    refine ⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      exact hStrictLo h1x_lo h2x_lo h3x_lo (fun ⟨e1, e2, e3⟩ => by rw [e1, e2, e3] at hDet; linarith)
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      exact hStrictHi h1x_hi h2x_hi h3x_hi (fun ⟨e1, e2, e3⟩ => by rw [e1, e2, e3] at hDet; linarith)
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      exact hStrictLo h1y_lo h2y_lo h3y_lo (fun ⟨e1, e2, e3⟩ => by rw [e1, e2, e3] at hDet; linarith)
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      exact hStrictHi h1y_hi h2y_hi h3y_hi (fun ⟨e1, e2, e3⟩ => by rw [e1, e2, e3] at hDet; linarith)

  
  have hConePart : ∀ (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      (∀ d ∈ tris, 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1)) →
      List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) tris →
      (⋃ d ∈ tris, triHull2D d) = closedSquare2 R₀ →
      (∀ T ∈ euce_coneTets R₀ z_hi v_top tris, 0 < tetDet T) ∧
      IsPolyCellPartition (box3D R₀ z_hi (v_top 2 + 1))
        ((euce_coneTets R₀ z_hi v_top tris).map tetCell) := by
    intro tris hDet2 hPw hCov
    have hDets : ∀ T ∈ euce_coneTets R₀ z_hi v_top tris, 0 < tetDet T := by
      intro T hT
      unfold euce_coneTets at hT
      rcases List.mem_append.mp hT with hBot | hOut
      · rcases List.mem_map.mp hBot with ⟨d, hd, rfl⟩
        rw [hBotConeDet d]
        exact mul_pos (by linarith) (hDet2 d hd)
      · rcases List.getElem_of_mem hOut with ⟨k, hk, rfl⟩
        exact hOuterDetPos k (by rwa [hOuterLen] at hk)
    have hLinAbsPos : ∀ {u : ℝ}, 0 < u → u < 1 → |-R₀ + 2 * R₀ * u| < R₀ := by
      intro u hu0 hu1
      have hlo : 0 < 2 * R₀ * u := mul_pos h2R₀_pos hu0
      have hhi : 2 * R₀ * u < 2 * R₀ * 1 := mul_lt_mul_of_pos_left hu1 h2R₀_pos
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hLinAbsNeg : ∀ {u : ℝ}, 0 < u → u < 1 → |R₀ - 2 * R₀ * u| < R₀ := by
      intro u hu0 hu1
      have hlo : 0 < 2 * R₀ * u := mul_pos h2R₀_pos hu0
      have hhi : 2 * R₀ * u < 2 * R₀ * 1 := mul_lt_mul_of_pos_left hu1 h2R₀_pos
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hLinZ : ∀ {u : ℝ}, 0 < u → u < 1 →
        z_hi < z_hi + ((v_top 2 + 1) - z_hi) * u ∧
        z_hi + ((v_top 2 + 1) - z_hi) * u < v_top 2 + 1 := by
      intro u hu0 hu1
      have hlo : 0 < ((v_top 2 + 1) - z_hi) * u := mul_pos hDzc_pos hu0
      have hhi : ((v_top 2 + 1) - z_hi) * u < ((v_top 2 + 1) - z_hi) * 1 :=
        mul_lt_mul_of_pos_left hu1 hDzc_pos
      exact ⟨by linarith, by linarith⟩
    have hOuterIntRay : ∀ (k : ℕ) (hk : k < 10) (x : R3),
        x ∈ interior (polyCellSet (tetCell ((euce_outerTets R₀ z_hi v_top)[k]'(by rw [hOuterLen]; exact hk)))) →
        let b := v_top + (euce_upperBoxGauge R₀ z_hi v_top x)⁻¹ • (x - v_top)
        (k / 2 = 0 → b 2 = v_top 2 + 1 ∧ |b 0| < R₀ ∧ |b 1| < R₀ ∧
          (k = 0 → (b 1 + R₀) / (2 * R₀) < (b 0 + R₀) / (2 * R₀)) ∧
          (k = 1 → (b 0 + R₀) / (2 * R₀) < (b 1 + R₀) / (2 * R₀))) ∧
        (k / 2 = 1 → b 1 = -R₀ ∧ |b 0| < R₀ ∧ z_hi < b 2 ∧ b 2 < v_top 2 + 1 ∧
          (k = 2 → (b 2 - z_hi) / ((v_top 2 + 1) - z_hi) < (b 0 + R₀) / (2 * R₀)) ∧
          (k = 3 → (b 0 + R₀) / (2 * R₀) < (b 2 - z_hi) / ((v_top 2 + 1) - z_hi))) ∧
        (k / 2 = 2 → b 1 = R₀ ∧ |b 0| < R₀ ∧ z_hi < b 2 ∧ b 2 < v_top 2 + 1 ∧
          (k = 4 → (b 2 - z_hi) / ((v_top 2 + 1) - z_hi) < (R₀ - b 0) / (2 * R₀)) ∧
          (k = 5 → (R₀ - b 0) / (2 * R₀) < (b 2 - z_hi) / ((v_top 2 + 1) - z_hi))) ∧
        (k / 2 = 3 → b 0 = -R₀ ∧ |b 1| < R₀ ∧ z_hi < b 2 ∧ b 2 < v_top 2 + 1 ∧
          (k = 6 → (b 2 - z_hi) / ((v_top 2 + 1) - z_hi) < (R₀ - b 1) / (2 * R₀)) ∧
          (k = 7 → (R₀ - b 1) / (2 * R₀) < (b 2 - z_hi) / ((v_top 2 + 1) - z_hi))) ∧
        (k / 2 = 4 → b 0 = R₀ ∧ |b 1| < R₀ ∧ z_hi < b 2 ∧ b 2 < v_top 2 + 1 ∧
          (k = 8 → (b 2 - z_hi) / ((v_top 2 + 1) - z_hi) < (b 1 + R₀) / (2 * R₀)) ∧
          (k = 9 → (b 1 + R₀) / (2 * R₀) < (b 2 - z_hi) / ((v_top 2 + 1) - z_hi))) := by
      intro k hk x hx_int
      have hDT := hOuterDetPos k hk
      obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hsum, hx_eq⟩ :=
        ((hTetIntIff _ hDT).1 x).mp hx_int
      let z_top := v_top 2 + 1
      interval_cases k
      · change x = w₀ • v_top + w₁ • BraidClosure.mkR3 (-R₀) (-R₀) z_top + w₂ • BraidClosure.mkR3 R₀ (-R₀) z_top + w₃ • BraidClosure.mkR3 R₀ R₀ z_top at hx_eq
        obtain ⟨s', ξ, ζ, hs', hζ0, hζξ, hξ1, hray⟩ :=
          hParaIntLo v_top (BraidClosure.mkR3 (-R₀) (-R₀) z_top) (BraidClosure.mkR3 R₀ (-R₀) z_top) (BraidClosure.mkR3 R₀ R₀ z_top)
            hw0 hw1 hw2 hw3 hsum
        let b' := BraidClosure.mkR3 (-R₀) (-R₀) z_top +
          ξ • (BraidClosure.mkR3 R₀ (-R₀) z_top - BraidClosure.mkR3 (-R₀) (-R₀) z_top) +
          ζ • (BraidClosure.mkR3 R₀ R₀ z_top - BraidClosure.mkR3 R₀ (-R₀) z_top)
        have hb'0 : b' 0 = -R₀ + 2 * R₀ * ξ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk0, smul_eq_mul]; ring
        have hb'1 : b' 1 = -R₀ + 2 * R₀ * ζ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk1, smul_eq_mul]; ring
        have hb'2 : b' 2 = v_top 2 + 1 := by
          dsimp only [b', z_top]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk2, smul_eq_mul]; ring
        have hb'_abs0 : |b' 0| < R₀ := by rw [hb'0]; exact hLinAbsPos (lt_trans hζ0 hζξ) hξ1
        have hb'_abs1 : |b' 1| < R₀ := by rw [hb'1]; exact hLinAbsPos hζ0 (lt_trans hζξ hξ1)
        have hμb' : euce_upperBoxGauge R₀ z_hi v_top b' = 1 := (hμ_eq_one b').mpr
          ⟨⟨le_of_lt hb'_abs0, le_of_lt hb'_abs1, by linarith, by linarith⟩,
           Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb'2))))⟩
        have hb_eq : v_top + (euce_upperBoxGauge R₀ z_hi v_top x)⁻¹ • (x - v_top) = b' := by
          rw [hx_eq.trans hray]; exact (hμ_ray b' s' hs' hμb').2
        dsimp only
        rw [hb_eq]
        refine ⟨fun _ => ⟨hb'2, hb'_abs0, hb'_abs1, fun _ => ?_, by intro h; omega⟩,
          by intro h; omega, by intro h; omega, by intro h; omega, by intro h; omega⟩
        rw [hb'0, hb'1, show (-R₀ + 2 * R₀ * ζ + R₀) / (2 * R₀) = ζ by field_simp [h2R₀_ne]; ring,
            show (-R₀ + 2 * R₀ * ξ + R₀) / (2 * R₀) = ξ by field_simp [h2R₀_ne]; ring]
        exact hζξ
      · change x = w₀ • v_top + w₁ • BraidClosure.mkR3 (-R₀) (-R₀) z_top + w₂ • BraidClosure.mkR3 R₀ R₀ z_top + w₃ • BraidClosure.mkR3 (-R₀) R₀ z_top at hx_eq
        have hPara : BraidClosure.mkR3 (-R₀) R₀ z_top =
            BraidClosure.mkR3 (-R₀) (-R₀) z_top + BraidClosure.mkR3 R₀ R₀ z_top - BraidClosure.mkR3 R₀ (-R₀) z_top := by
          refine hEqR3 ?_ ?_ ?_ <;> simp only [PiLp.add_apply, PiLp.sub_apply, hMk0, hMk1, hMk2] <;> ring
        obtain ⟨s', ξ, ζ, hs', hξ0, hξζ, hζ1, hray⟩ :=
          hParaIntHi v_top _ (BraidClosure.mkR3 R₀ (-R₀) z_top) _ _ hPara hw0 hw1 hw2 hw3 hsum
        let b' := BraidClosure.mkR3 (-R₀) (-R₀) z_top +
          ξ • (BraidClosure.mkR3 R₀ (-R₀) z_top - BraidClosure.mkR3 (-R₀) (-R₀) z_top) +
          ζ • (BraidClosure.mkR3 R₀ R₀ z_top - BraidClosure.mkR3 R₀ (-R₀) z_top)
        have hb'0 : b' 0 = -R₀ + 2 * R₀ * ξ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk0, smul_eq_mul]; ring
        have hb'1 : b' 1 = -R₀ + 2 * R₀ * ζ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk1, smul_eq_mul]; ring
        have hb'2 : b' 2 = v_top 2 + 1 := by
          dsimp only [b', z_top]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk2, smul_eq_mul]; ring
        have hb'_abs0 : |b' 0| < R₀ := by rw [hb'0]; exact hLinAbsPos hξ0 (lt_trans hξζ hζ1)
        have hb'_abs1 : |b' 1| < R₀ := by rw [hb'1]; exact hLinAbsPos (lt_trans hξ0 hξζ) hζ1
        have hμb' : euce_upperBoxGauge R₀ z_hi v_top b' = 1 := (hμ_eq_one b').mpr
          ⟨⟨le_of_lt hb'_abs0, le_of_lt hb'_abs1, by linarith, by linarith⟩,
           Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb'2))))⟩
        have hb_eq : v_top + (euce_upperBoxGauge R₀ z_hi v_top x)⁻¹ • (x - v_top) = b' := by
          rw [hx_eq.trans hray]; exact (hμ_ray b' s' hs' hμb').2
        dsimp only
        rw [hb_eq]
        refine ⟨fun _ => ⟨hb'2, hb'_abs0, hb'_abs1, by intro h; omega, fun _ => ?_⟩,
          by intro h; omega, by intro h; omega, by intro h; omega, by intro h; omega⟩
        rw [hb'0, hb'1, show (-R₀ + 2 * R₀ * ξ + R₀) / (2 * R₀) = ξ by field_simp [h2R₀_ne]; ring,
            show (-R₀ + 2 * R₀ * ζ + R₀) / (2 * R₀) = ζ by field_simp [h2R₀_ne]; ring]
        exact hξζ
      · change x = w₀ • v_top + w₁ • BraidClosure.mkR3 (-R₀) (-R₀) z_hi + w₂ • BraidClosure.mkR3 R₀ (-R₀) z_hi + w₃ • BraidClosure.mkR3 R₀ (-R₀) z_top at hx_eq
        obtain ⟨s', ξ, ζ, hs', hζ0, hζξ, hξ1, hray⟩ :=
          hParaIntLo v_top (BraidClosure.mkR3 (-R₀) (-R₀) z_hi) (BraidClosure.mkR3 R₀ (-R₀) z_hi) (BraidClosure.mkR3 R₀ (-R₀) z_top)
            hw0 hw1 hw2 hw3 hsum
        let b' := BraidClosure.mkR3 (-R₀) (-R₀) z_hi +
          ξ • (BraidClosure.mkR3 R₀ (-R₀) z_hi - BraidClosure.mkR3 (-R₀) (-R₀) z_hi) +
          ζ • (BraidClosure.mkR3 R₀ (-R₀) z_top - BraidClosure.mkR3 R₀ (-R₀) z_hi)
        have hb'0 : b' 0 = -R₀ + 2 * R₀ * ξ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk0, smul_eq_mul]; ring
        have hb'1 : b' 1 = -R₀ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk1, smul_eq_mul]; ring
        have hb'2 : b' 2 = z_hi + ((v_top 2 + 1) - z_hi) * ζ := by
          dsimp only [b', z_top]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk2, smul_eq_mul]; ring
        have hb'_abs0 : |b' 0| < R₀ := by rw [hb'0]; exact hLinAbsPos (lt_trans hζ0 hζξ) hξ1
        have hb'_z := hLinZ hζ0 (lt_trans hζξ hξ1)
        rw [← hb'2] at hb'_z
        have hμb' : euce_upperBoxGauge R₀ z_hi v_top b' = 1 := (hμ_eq_one b').mpr
          ⟨⟨le_of_lt hb'_abs0, by rw [hb'1, abs_neg, abs_of_pos hR₀_pos],
            le_of_lt hb'_z.1, le_of_lt hb'_z.2⟩,
           Or.inr (Or.inr (Or.inr (Or.inl hb'1)))⟩
        have hb_eq : v_top + (euce_upperBoxGauge R₀ z_hi v_top x)⁻¹ • (x - v_top) = b' := by
          rw [hx_eq.trans hray]; exact (hμ_ray b' s' hs' hμb').2
        dsimp only
        rw [hb_eq]
        refine ⟨by intro h; omega, fun _ => ⟨hb'1, hb'_abs0, hb'_z.1, hb'_z.2, fun _ => ?_, by intro h; omega⟩,
          by intro h; omega, by intro h; omega, by intro h; omega⟩
        rw [hb'0, hb'2, show (z_hi + ((v_top 2 + 1) - z_hi) * ζ - z_hi) / ((v_top 2 + 1) - z_hi) = ζ by field_simp [hDzc_ne]; ring,
            show (-R₀ + 2 * R₀ * ξ + R₀) / (2 * R₀) = ξ by field_simp [h2R₀_ne]; ring]
        exact hζξ
      · change x = w₀ • v_top + w₁ • BraidClosure.mkR3 (-R₀) (-R₀) z_hi + w₂ • BraidClosure.mkR3 R₀ (-R₀) z_top + w₃ • BraidClosure.mkR3 (-R₀) (-R₀) z_top at hx_eq
        have hPara : BraidClosure.mkR3 (-R₀) (-R₀) z_top =
            BraidClosure.mkR3 (-R₀) (-R₀) z_hi + BraidClosure.mkR3 R₀ (-R₀) z_top - BraidClosure.mkR3 R₀ (-R₀) z_hi := by
          refine hEqR3 ?_ ?_ ?_ <;> simp only [PiLp.add_apply, PiLp.sub_apply, hMk0, hMk1, hMk2] <;> ring
        obtain ⟨s', ξ, ζ, hs', hξ0, hξζ, hζ1, hray⟩ :=
          hParaIntHi v_top _ (BraidClosure.mkR3 R₀ (-R₀) z_hi) _ _ hPara hw0 hw1 hw2 hw3 hsum
        let b' := BraidClosure.mkR3 (-R₀) (-R₀) z_hi +
          ξ • (BraidClosure.mkR3 R₀ (-R₀) z_hi - BraidClosure.mkR3 (-R₀) (-R₀) z_hi) +
          ζ • (BraidClosure.mkR3 R₀ (-R₀) z_top - BraidClosure.mkR3 R₀ (-R₀) z_hi)
        have hb'0 : b' 0 = -R₀ + 2 * R₀ * ξ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk0, smul_eq_mul]; ring
        have hb'1 : b' 1 = -R₀ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk1, smul_eq_mul]; ring
        have hb'2 : b' 2 = z_hi + ((v_top 2 + 1) - z_hi) * ζ := by
          dsimp only [b', z_top]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk2, smul_eq_mul]; ring
        have hb'_abs0 : |b' 0| < R₀ := by rw [hb'0]; exact hLinAbsPos hξ0 (lt_trans hξζ hζ1)
        have hb'_z := hLinZ (lt_trans hξ0 hξζ) hζ1
        rw [← hb'2] at hb'_z
        have hμb' : euce_upperBoxGauge R₀ z_hi v_top b' = 1 := (hμ_eq_one b').mpr
          ⟨⟨le_of_lt hb'_abs0, by rw [hb'1, abs_neg, abs_of_pos hR₀_pos],
            le_of_lt hb'_z.1, le_of_lt hb'_z.2⟩,
           Or.inr (Or.inr (Or.inr (Or.inl hb'1)))⟩
        have hb_eq : v_top + (euce_upperBoxGauge R₀ z_hi v_top x)⁻¹ • (x - v_top) = b' := by
          rw [hx_eq.trans hray]; exact (hμ_ray b' s' hs' hμb').2
        dsimp only
        rw [hb_eq]
        refine ⟨by intro h; omega, fun _ => ⟨hb'1, hb'_abs0, hb'_z.1, hb'_z.2, by intro h; omega, fun _ => ?_⟩,
          by intro h; omega, by intro h; omega, by intro h; omega⟩
        rw [hb'0, hb'2, show (-R₀ + 2 * R₀ * ξ + R₀) / (2 * R₀) = ξ by field_simp [h2R₀_ne]; ring,
            show (z_hi + ((v_top 2 + 1) - z_hi) * ζ - z_hi) / ((v_top 2 + 1) - z_hi) = ζ by field_simp [hDzc_ne]; ring]
        exact hξζ
      · change x = w₀ • v_top + w₁ • BraidClosure.mkR3 R₀ R₀ z_hi + w₂ • BraidClosure.mkR3 (-R₀) R₀ z_hi + w₃ • BraidClosure.mkR3 (-R₀) R₀ z_top at hx_eq
        obtain ⟨s', ξ, ζ, hs', hζ0, hζξ, hξ1, hray⟩ :=
          hParaIntLo v_top (BraidClosure.mkR3 R₀ R₀ z_hi) (BraidClosure.mkR3 (-R₀) R₀ z_hi) (BraidClosure.mkR3 (-R₀) R₀ z_top)
            hw0 hw1 hw2 hw3 hsum
        let b' := BraidClosure.mkR3 R₀ R₀ z_hi +
          ξ • (BraidClosure.mkR3 (-R₀) R₀ z_hi - BraidClosure.mkR3 R₀ R₀ z_hi) +
          ζ • (BraidClosure.mkR3 (-R₀) R₀ z_top - BraidClosure.mkR3 (-R₀) R₀ z_hi)
        have hb'0 : b' 0 = R₀ - 2 * R₀ * ξ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk0, smul_eq_mul]; ring
        have hb'1 : b' 1 = R₀ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk1, smul_eq_mul]; ring
        have hb'2 : b' 2 = z_hi + ((v_top 2 + 1) - z_hi) * ζ := by
          dsimp only [b', z_top]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk2, smul_eq_mul]; ring
        have hb'_abs0 : |b' 0| < R₀ := by rw [hb'0]; exact hLinAbsNeg (lt_trans hζ0 hζξ) hξ1
        have hb'_z := hLinZ hζ0 (lt_trans hζξ hξ1)
        rw [← hb'2] at hb'_z
        have hμb' : euce_upperBoxGauge R₀ z_hi v_top b' = 1 := (hμ_eq_one b').mpr
          ⟨⟨le_of_lt hb'_abs0, by rw [hb'1, abs_of_pos hR₀_pos],
            le_of_lt hb'_z.1, le_of_lt hb'_z.2⟩,
           Or.inr (Or.inr (Or.inl hb'1))⟩
        have hb_eq : v_top + (euce_upperBoxGauge R₀ z_hi v_top x)⁻¹ • (x - v_top) = b' := by
          rw [hx_eq.trans hray]; exact (hμ_ray b' s' hs' hμb').2
        dsimp only
        rw [hb_eq]
        refine ⟨by intro h; omega, by intro h; omega,
          fun _ => ⟨hb'1, hb'_abs0, hb'_z.1, hb'_z.2, fun _ => ?_, by intro h; omega⟩,
          by intro h; omega, by intro h; omega⟩
        rw [hb'0, hb'2, show (z_hi + ((v_top 2 + 1) - z_hi) * ζ - z_hi) / ((v_top 2 + 1) - z_hi) = ζ by field_simp [hDzc_ne]; ring,
            show (R₀ - (R₀ - 2 * R₀ * ξ)) / (2 * R₀) = ξ by field_simp [h2R₀_ne]; ring]
        exact hζξ
      · change x = w₀ • v_top + w₁ • BraidClosure.mkR3 R₀ R₀ z_hi + w₂ • BraidClosure.mkR3 (-R₀) R₀ z_top + w₃ • BraidClosure.mkR3 R₀ R₀ z_top at hx_eq
        have hPara : BraidClosure.mkR3 R₀ R₀ z_top =
            BraidClosure.mkR3 R₀ R₀ z_hi + BraidClosure.mkR3 (-R₀) R₀ z_top - BraidClosure.mkR3 (-R₀) R₀ z_hi := by
          refine hEqR3 ?_ ?_ ?_ <;> simp only [PiLp.add_apply, PiLp.sub_apply, hMk0, hMk1, hMk2] <;> ring
        obtain ⟨s', ξ, ζ, hs', hξ0, hξζ, hζ1, hray⟩ :=
          hParaIntHi v_top _ (BraidClosure.mkR3 (-R₀) R₀ z_hi) _ _ hPara hw0 hw1 hw2 hw3 hsum
        let b' := BraidClosure.mkR3 R₀ R₀ z_hi +
          ξ • (BraidClosure.mkR3 (-R₀) R₀ z_hi - BraidClosure.mkR3 R₀ R₀ z_hi) +
          ζ • (BraidClosure.mkR3 (-R₀) R₀ z_top - BraidClosure.mkR3 (-R₀) R₀ z_hi)
        have hb'0 : b' 0 = R₀ - 2 * R₀ * ξ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk0, smul_eq_mul]; ring
        have hb'1 : b' 1 = R₀ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk1, smul_eq_mul]; ring
        have hb'2 : b' 2 = z_hi + ((v_top 2 + 1) - z_hi) * ζ := by
          dsimp only [b', z_top]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk2, smul_eq_mul]; ring
        have hb'_abs0 : |b' 0| < R₀ := by rw [hb'0]; exact hLinAbsNeg hξ0 (lt_trans hξζ hζ1)
        have hb'_z := hLinZ (lt_trans hξ0 hξζ) hζ1
        rw [← hb'2] at hb'_z
        have hμb' : euce_upperBoxGauge R₀ z_hi v_top b' = 1 := (hμ_eq_one b').mpr
          ⟨⟨le_of_lt hb'_abs0, by rw [hb'1, abs_of_pos hR₀_pos],
            le_of_lt hb'_z.1, le_of_lt hb'_z.2⟩,
           Or.inr (Or.inr (Or.inl hb'1))⟩
        have hb_eq : v_top + (euce_upperBoxGauge R₀ z_hi v_top x)⁻¹ • (x - v_top) = b' := by
          rw [hx_eq.trans hray]; exact (hμ_ray b' s' hs' hμb').2
        dsimp only
        rw [hb_eq]
        refine ⟨by intro h; omega, by intro h; omega,
          fun _ => ⟨hb'1, hb'_abs0, hb'_z.1, hb'_z.2, by intro h; omega, fun _ => ?_⟩,
          by intro h; omega, by intro h; omega⟩
        rw [hb'0, hb'2, show (R₀ - (R₀ - 2 * R₀ * ξ)) / (2 * R₀) = ξ by field_simp [h2R₀_ne]; ring,
            show (z_hi + ((v_top 2 + 1) - z_hi) * ζ - z_hi) / ((v_top 2 + 1) - z_hi) = ζ by field_simp [hDzc_ne]; ring]
        exact hξζ
      · change x = w₀ • v_top + w₁ • BraidClosure.mkR3 (-R₀) R₀ z_hi + w₂ • BraidClosure.mkR3 (-R₀) (-R₀) z_hi + w₃ • BraidClosure.mkR3 (-R₀) (-R₀) z_top at hx_eq
        obtain ⟨s', ξ, ζ, hs', hζ0, hζξ, hξ1, hray⟩ :=
          hParaIntLo v_top (BraidClosure.mkR3 (-R₀) R₀ z_hi) (BraidClosure.mkR3 (-R₀) (-R₀) z_hi) (BraidClosure.mkR3 (-R₀) (-R₀) z_top)
            hw0 hw1 hw2 hw3 hsum
        let b' := BraidClosure.mkR3 (-R₀) R₀ z_hi +
          ξ • (BraidClosure.mkR3 (-R₀) (-R₀) z_hi - BraidClosure.mkR3 (-R₀) R₀ z_hi) +
          ζ • (BraidClosure.mkR3 (-R₀) (-R₀) z_top - BraidClosure.mkR3 (-R₀) (-R₀) z_hi)
        have hb'0 : b' 0 = -R₀ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk0, smul_eq_mul]; ring
        have hb'1 : b' 1 = R₀ - 2 * R₀ * ξ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk1, smul_eq_mul]; ring
        have hb'2 : b' 2 = z_hi + ((v_top 2 + 1) - z_hi) * ζ := by
          dsimp only [b', z_top]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk2, smul_eq_mul]; ring
        have hb'_abs1 : |b' 1| < R₀ := by rw [hb'1]; exact hLinAbsNeg (lt_trans hζ0 hζξ) hξ1
        have hb'_z := hLinZ hζ0 (lt_trans hζξ hξ1)
        rw [← hb'2] at hb'_z
        have hμb' : euce_upperBoxGauge R₀ z_hi v_top b' = 1 := (hμ_eq_one b').mpr
          ⟨⟨by rw [hb'0, abs_neg, abs_of_pos hR₀_pos], le_of_lt hb'_abs1,
            le_of_lt hb'_z.1, le_of_lt hb'_z.2⟩,
           Or.inr (Or.inl hb'0)⟩
        have hb_eq : v_top + (euce_upperBoxGauge R₀ z_hi v_top x)⁻¹ • (x - v_top) = b' := by
          rw [hx_eq.trans hray]; exact (hμ_ray b' s' hs' hμb').2
        dsimp only
        rw [hb_eq]
        refine ⟨by intro h; omega, by intro h; omega, by intro h; omega,
          fun _ => ⟨hb'0, hb'_abs1, hb'_z.1, hb'_z.2, fun _ => ?_, by intro h; omega⟩,
          by intro h; omega⟩
        rw [hb'1, hb'2, show (z_hi + ((v_top 2 + 1) - z_hi) * ζ - z_hi) / ((v_top 2 + 1) - z_hi) = ζ by field_simp [hDzc_ne]; ring,
            show (R₀ - (R₀ - 2 * R₀ * ξ)) / (2 * R₀) = ξ by field_simp [h2R₀_ne]; ring]
        exact hζξ
      · change x = w₀ • v_top + w₁ • BraidClosure.mkR3 (-R₀) R₀ z_hi + w₂ • BraidClosure.mkR3 (-R₀) (-R₀) z_top + w₃ • BraidClosure.mkR3 (-R₀) R₀ z_top at hx_eq
        have hPara : BraidClosure.mkR3 (-R₀) R₀ z_top =
            BraidClosure.mkR3 (-R₀) R₀ z_hi + BraidClosure.mkR3 (-R₀) (-R₀) z_top - BraidClosure.mkR3 (-R₀) (-R₀) z_hi := by
          refine hEqR3 ?_ ?_ ?_ <;> simp only [PiLp.add_apply, PiLp.sub_apply, hMk0, hMk1, hMk2] <;> ring
        obtain ⟨s', ξ, ζ, hs', hξ0, hξζ, hζ1, hray⟩ :=
          hParaIntHi v_top _ (BraidClosure.mkR3 (-R₀) (-R₀) z_hi) _ _ hPara hw0 hw1 hw2 hw3 hsum
        let b' := BraidClosure.mkR3 (-R₀) R₀ z_hi +
          ξ • (BraidClosure.mkR3 (-R₀) (-R₀) z_hi - BraidClosure.mkR3 (-R₀) R₀ z_hi) +
          ζ • (BraidClosure.mkR3 (-R₀) (-R₀) z_top - BraidClosure.mkR3 (-R₀) (-R₀) z_hi)
        have hb'0 : b' 0 = -R₀ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk0, smul_eq_mul]; ring
        have hb'1 : b' 1 = R₀ - 2 * R₀ * ξ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk1, smul_eq_mul]; ring
        have hb'2 : b' 2 = z_hi + ((v_top 2 + 1) - z_hi) * ζ := by
          dsimp only [b', z_top]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk2, smul_eq_mul]; ring
        have hb'_abs1 : |b' 1| < R₀ := by rw [hb'1]; exact hLinAbsNeg hξ0 (lt_trans hξζ hζ1)
        have hb'_z := hLinZ (lt_trans hξ0 hξζ) hζ1
        rw [← hb'2] at hb'_z
        have hμb' : euce_upperBoxGauge R₀ z_hi v_top b' = 1 := (hμ_eq_one b').mpr
          ⟨⟨by rw [hb'0, abs_neg, abs_of_pos hR₀_pos], le_of_lt hb'_abs1,
            le_of_lt hb'_z.1, le_of_lt hb'_z.2⟩,
           Or.inr (Or.inl hb'0)⟩
        have hb_eq : v_top + (euce_upperBoxGauge R₀ z_hi v_top x)⁻¹ • (x - v_top) = b' := by
          rw [hx_eq.trans hray]; exact (hμ_ray b' s' hs' hμb').2
        dsimp only
        rw [hb_eq]
        refine ⟨by intro h; omega, by intro h; omega, by intro h; omega,
          fun _ => ⟨hb'0, hb'_abs1, hb'_z.1, hb'_z.2, by intro h; omega, fun _ => ?_⟩,
          by intro h; omega⟩
        rw [hb'1, hb'2, show (R₀ - (R₀ - 2 * R₀ * ξ)) / (2 * R₀) = ξ by field_simp [h2R₀_ne]; ring,
            show (z_hi + ((v_top 2 + 1) - z_hi) * ζ - z_hi) / ((v_top 2 + 1) - z_hi) = ζ by field_simp [hDzc_ne]; ring]
        exact hξζ
      · change x = w₀ • v_top + w₁ • BraidClosure.mkR3 R₀ (-R₀) z_hi + w₂ • BraidClosure.mkR3 R₀ R₀ z_hi + w₃ • BraidClosure.mkR3 R₀ R₀ z_top at hx_eq
        obtain ⟨s', ξ, ζ, hs', hζ0, hζξ, hξ1, hray⟩ :=
          hParaIntLo v_top (BraidClosure.mkR3 R₀ (-R₀) z_hi) (BraidClosure.mkR3 R₀ R₀ z_hi) (BraidClosure.mkR3 R₀ R₀ z_top)
            hw0 hw1 hw2 hw3 hsum
        let b' := BraidClosure.mkR3 R₀ (-R₀) z_hi +
          ξ • (BraidClosure.mkR3 R₀ R₀ z_hi - BraidClosure.mkR3 R₀ (-R₀) z_hi) +
          ζ • (BraidClosure.mkR3 R₀ R₀ z_top - BraidClosure.mkR3 R₀ R₀ z_hi)
        have hb'0 : b' 0 = R₀ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk0, smul_eq_mul]; ring
        have hb'1 : b' 1 = -R₀ + 2 * R₀ * ξ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk1, smul_eq_mul]; ring
        have hb'2 : b' 2 = z_hi + ((v_top 2 + 1) - z_hi) * ζ := by
          dsimp only [b', z_top]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk2, smul_eq_mul]; ring
        have hb'_abs1 : |b' 1| < R₀ := by rw [hb'1]; exact hLinAbsPos (lt_trans hζ0 hζξ) hξ1
        have hb'_z := hLinZ hζ0 (lt_trans hζξ hξ1)
        rw [← hb'2] at hb'_z
        have hμb' : euce_upperBoxGauge R₀ z_hi v_top b' = 1 := (hμ_eq_one b').mpr
          ⟨⟨by rw [hb'0, abs_of_pos hR₀_pos], le_of_lt hb'_abs1,
            le_of_lt hb'_z.1, le_of_lt hb'_z.2⟩,
           Or.inl hb'0⟩
        have hb_eq : v_top + (euce_upperBoxGauge R₀ z_hi v_top x)⁻¹ • (x - v_top) = b' := by
          rw [hx_eq.trans hray]; exact (hμ_ray b' s' hs' hμb').2
        dsimp only
        rw [hb_eq]
        refine ⟨by intro h; omega, by intro h; omega, by intro h; omega, by intro h; omega,
          fun _ => ⟨hb'0, hb'_abs1, hb'_z.1, hb'_z.2, fun _ => ?_, by intro h; omega⟩⟩
        rw [hb'1, hb'2, show (z_hi + ((v_top 2 + 1) - z_hi) * ζ - z_hi) / ((v_top 2 + 1) - z_hi) = ζ by field_simp [hDzc_ne]; ring,
            show (-R₀ + 2 * R₀ * ξ + R₀) / (2 * R₀) = ξ by field_simp [h2R₀_ne]; ring]
        exact hζξ
      · change x = w₀ • v_top + w₁ • BraidClosure.mkR3 R₀ (-R₀) z_hi + w₂ • BraidClosure.mkR3 R₀ R₀ z_top + w₃ • BraidClosure.mkR3 R₀ (-R₀) z_top at hx_eq
        have hPara : BraidClosure.mkR3 R₀ (-R₀) z_top =
            BraidClosure.mkR3 R₀ (-R₀) z_hi + BraidClosure.mkR3 R₀ R₀ z_top - BraidClosure.mkR3 R₀ R₀ z_hi := by
          refine hEqR3 ?_ ?_ ?_ <;> simp only [PiLp.add_apply, PiLp.sub_apply, hMk0, hMk1, hMk2] <;> ring
        obtain ⟨s', ξ, ζ, hs', hξ0, hξζ, hζ1, hray⟩ :=
          hParaIntHi v_top _ (BraidClosure.mkR3 R₀ R₀ z_hi) _ _ hPara hw0 hw1 hw2 hw3 hsum
        let b' := BraidClosure.mkR3 R₀ (-R₀) z_hi +
          ξ • (BraidClosure.mkR3 R₀ R₀ z_hi - BraidClosure.mkR3 R₀ (-R₀) z_hi) +
          ζ • (BraidClosure.mkR3 R₀ R₀ z_top - BraidClosure.mkR3 R₀ R₀ z_hi)
        have hb'0 : b' 0 = R₀ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk0, smul_eq_mul]; ring
        have hb'1 : b' 1 = -R₀ + 2 * R₀ * ξ := by
          dsimp only [b']; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk1, smul_eq_mul]; ring
        have hb'2 : b' 2 = z_hi + ((v_top 2 + 1) - z_hi) * ζ := by
          dsimp only [b', z_top]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk2, smul_eq_mul]; ring
        have hb'_abs1 : |b' 1| < R₀ := by rw [hb'1]; exact hLinAbsPos hξ0 (lt_trans hξζ hζ1)
        have hb'_z := hLinZ (lt_trans hξ0 hξζ) hζ1
        rw [← hb'2] at hb'_z
        have hμb' : euce_upperBoxGauge R₀ z_hi v_top b' = 1 := (hμ_eq_one b').mpr
          ⟨⟨by rw [hb'0, abs_of_pos hR₀_pos], le_of_lt hb'_abs1,
            le_of_lt hb'_z.1, le_of_lt hb'_z.2⟩,
           Or.inl hb'0⟩
        have hb_eq : v_top + (euce_upperBoxGauge R₀ z_hi v_top x)⁻¹ • (x - v_top) = b' := by
          rw [hx_eq.trans hray]; exact (hμ_ray b' s' hs' hμb').2
        dsimp only
        rw [hb_eq]
        refine ⟨by intro h; omega, by intro h; omega, by intro h; omega, by intro h; omega,
          fun _ => ⟨hb'0, hb'_abs1, hb'_z.1, hb'_z.2, by intro h; omega, fun _ => ?_⟩⟩
        rw [hb'1, hb'2, show (-R₀ + 2 * R₀ * ξ + R₀) / (2 * R₀) = ξ by field_simp [h2R₀_ne]; ring,
            show (z_hi + ((v_top 2 + 1) - z_hi) * ζ - z_hi) / ((v_top 2 + 1) - z_hi) = ζ by field_simp [hDzc_ne]; ring]
        exact hξζ

    have hBotIntRay : ∀ (d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        d ∈ tris → ∀ x : R3,
        x ∈ interior (polyCellSet (tetCell (euce_botCone z_hi v_top d))) →
        let b := v_top + (euce_upperBoxGauge R₀ z_hi v_top x)⁻¹ • (x - v_top)
        b 2 = z_hi ∧ |b 0| < R₀ ∧ |b 1| < R₀ ∧ (b 0, b 1) ∈ triInt2D d := by
      intro d hd x hx_int
      have hDet_d := hDet2 d hd
      have hDT : 0 < tetDet (euce_botCone z_hi v_top d) := by
        rw [hBotConeDet d]; exact mul_pos (by linarith) hDet_d
      obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hsum, hx_eq⟩ :=
        ((hTetIntIff _ hDT).1 x).mp hx_int
      let s' : ℝ := w₁ + w₂ + w₃
      have hs' : 0 < s' := by dsimp only [s']; linarith
      have hs'_ne : s' ≠ 0 := ne_of_gt hs'
      let α : ℝ := w₁ / s'
      let β : ℝ := w₃ / s'
      let γ : ℝ := w₂ / s'
      have hα : 0 < α := div_pos hw1 hs'
      have hβ : 0 < β := div_pos hw3 hs'
      have hγ : 0 < γ := div_pos hw2 hs'
      have hsum_2d : α + β + γ = 1 := by
        dsimp only [α, β, γ, s']; field_simp [hs'_ne]; ring
      let p_xy : ℝ × ℝ := α • d.1 + β • d.2.1 + γ • d.2.2
      have hd_sub : triHull2D d ⊆ closedSquare2 R₀ := by
        rw [← hCov]; exact Set.subset_biUnion_of_mem hd
      obtain ⟨hp_abs0, hp_abs1⟩ := hTriIntOpenSq d hDet_d hd_sub hα hβ hγ hsum_2d
      let b' : R3 := liftPt2D z_hi p_xy
      have hμb' : euce_upperBoxGauge R₀ z_hi v_top b' = 1 := (hμ_eq_one b').mpr
        ⟨⟨le_of_lt hp_abs0, le_of_lt hp_abs1, le_rfl, le_of_lt hz_hi_top⟩,
         Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
      have hsα : s' * α = w₁ := mul_div_cancel₀ _ hs'_ne
      have hsβ : s' * β = w₃ := mul_div_cancel₀ _ hs'_ne
      have hsγ : s' * γ = w₂ := mul_div_cancel₀ _ hs'_ne
      have hx_ray : x = (1 - s') • v_top + s' • b' := by
        rw [hx_eq]
        unfold euce_botCone
        dsimp only [b', liftPt2D, p_xy]
        refine hEqR3 ?_ ?_ ?_
        · simp only [PiLp.add_apply, PiLp.smul_apply, hMk0, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          linear_combination -(d.1.1) * hsα - (d.2.1.1) * hsβ - (d.2.2.1) * hsγ + (v_top 0) * hsum
        · simp only [PiLp.add_apply, PiLp.smul_apply, hMk1, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          linear_combination -(d.1.2) * hsα - (d.2.1.2) * hsβ - (d.2.2.2) * hsγ + (v_top 1) * hsum
        · simp only [PiLp.add_apply, PiLp.smul_apply, hMk2, smul_eq_mul]
          linear_combination (v_top 2) * hsum
      have hb_eq : v_top + (euce_upperBoxGauge R₀ z_hi v_top x)⁻¹ • (x - v_top) = b' := by
        rw [hx_ray]; exact (hμ_ray b' s' hs' hμb').2
      dsimp only
      rw [hb_eq]
      exact ⟨rfl, hp_abs0, hp_abs1,
        (hTriIntIff d hDet_d p_xy).mpr ⟨α, β, γ, hα, hβ, hγ, hsum_2d, rfl⟩⟩

    refine ⟨hDets, ?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨T, hT, rfl⟩
      exact (hTetIntIff T (hDets T hT)).2
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hx_i hx_j
      change x ∈ interior (polyCellSet (((euce_coneTets R₀ z_hi v_top tris).map tetCell)[i.val]'i.isLt)) at hx_i
      change x ∈ interior (polyCellSet (((euce_coneTets R₀ z_hi v_top tris).map tetCell)[j.val]'j.isLt)) at hx_j
      rw [List.getElem_map] at hx_i hx_j
      have hiC : i.val < (tris.map (euce_botCone z_hi v_top)).length + (euce_outerTets R₀ z_hi v_top).length := by
        simpa only [List.length_map, euce_coneTets, List.length_append] using i.isLt
      have hjC : j.val < (tris.map (euce_botCone z_hi v_top)).length + (euce_outerTets R₀ z_hi v_top).length := by
        simpa only [List.length_map, euce_coneTets, List.length_append] using j.isLt
      have hLenBot : (tris.map (euce_botCone z_hi v_top)).length = tris.length := List.length_map _
      let b := v_top + (euce_upperBoxGauge R₀ z_hi v_top x)⁻¹ • (x - v_top)
      have hOuterZgt : ∀ {k : ℕ} (hk : k < 10),
          x ∈ interior (polyCellSet (tetCell ((euce_outerTets R₀ z_hi v_top)[k]'(by rw [hOuterLen]; exact hk)))) →
          z_hi < b 2 := by
        intro k hk hxk
        obtain ⟨hf0, hf1, hf2, hf3, hf4⟩ := hOuterIntRay k hk x hxk
        rcases (by omega : k / 2 = 0 ∨ k / 2 = 1 ∨ k / 2 = 2 ∨ k / 2 = 3 ∨ k / 2 = 4) with
          h | h | h | h | h
        · linarith [(hf0 h).1]
        · exact (hf1 h).2.2.1
        · exact (hf2 h).2.2.1
        · exact (hf3 h).2.2.1
        · exact (hf4 h).2.2.1
      by_cases hi : i.val < tris.length <;> by_cases hj : j.val < tris.length
      · have hi' : i.val < (tris.map (euce_botCone z_hi v_top)).length := by omega
        have hj' : j.val < (tris.map (euce_botCone z_hi v_top)).length := by omega
        unfold euce_coneTets at hx_i hx_j
        rw [List.getElem_append_left hi', List.getElem_map] at hx_i
        rw [List.getElem_append_left hj', List.getElem_map] at hx_j
        obtain ⟨_, _, _, hin_i⟩ := hBotIntRay (tris[i.val]'hi) (List.getElem_mem _) x hx_i
        obtain ⟨_, _, _, hin_j⟩ := hBotIntRay (tris[j.val]'hj) (List.getElem_mem _) x hx_j
        have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hPwGet := List.pairwise_iff_getElem.mp hPw
        rcases lt_or_gt_of_ne hij_val with hlt | hgt
        · exact Set.disjoint_left.mp (hPwGet _ _ hi hj hlt) hin_i hin_j
        · exact Set.disjoint_left.mp (hPwGet _ _ hj hi hgt) hin_j hin_i
      · have hi' : i.val < (tris.map (euce_botCone z_hi v_top)).length := by omega
        have hj' : (tris.map (euce_botCone z_hi v_top)).length ≤ j.val := by omega
        have hk_j : j.val - (tris.map (euce_botCone z_hi v_top)).length < 10 := by omega
        unfold euce_coneTets at hx_i hx_j
        rw [List.getElem_append_left hi', List.getElem_map] at hx_i
        rw [List.getElem_append_right hj'] at hx_j
        have hbz_eq : b 2 = z_hi := (hBotIntRay (tris[i.val]'hi) (List.getElem_mem _) x hx_i).1
        have hbz_gt : z_hi < b 2 := hOuterZgt hk_j hx_j
        linarith
      · have hi' : (tris.map (euce_botCone z_hi v_top)).length ≤ i.val := by omega
        have hj' : j.val < (tris.map (euce_botCone z_hi v_top)).length := by omega
        have hk_i : i.val - (tris.map (euce_botCone z_hi v_top)).length < 10 := by omega
        unfold euce_coneTets at hx_i hx_j
        rw [List.getElem_append_right hi'] at hx_i
        rw [List.getElem_append_left hj', List.getElem_map] at hx_j
        have hbz_gt : z_hi < b 2 := hOuterZgt hk_i hx_i
        have hbz_eq : b 2 = z_hi := (hBotIntRay (tris[j.val]'hj) (List.getElem_mem _) x hx_j).1
        linarith
      · have hi' : (tris.map (euce_botCone z_hi v_top)).length ≤ i.val := by omega
        have hj' : (tris.map (euce_botCone z_hi v_top)).length ≤ j.val := by omega
        let k₁ := i.val - (tris.map (euce_botCone z_hi v_top)).length
        let k₂ := j.val - (tris.map (euce_botCone z_hi v_top)).length
        have hk₁ : k₁ < 10 := by dsimp only [k₁]; omega
        have hk₂ : k₂ < 10 := by dsimp only [k₂]; omega
        have hk_ne : k₁ ≠ k₂ := by
          intro h; apply hij; ext; dsimp only [k₁, k₂] at h; omega
        unfold euce_coneTets at hx_i hx_j
        rw [List.getElem_append_right hi'] at hx_i
        rw [List.getElem_append_right hj'] at hx_j
        obtain ⟨hi0, hi1, hi2, hi3, hi4⟩ := hOuterIntRay k₁ hk₁ x hx_i
        obtain ⟨hj0, hj1, hj2, hj3, hj4⟩ := hOuterIntRay k₂ hk₂ x hx_j
        by_cases hf_eq : k₁ / 2 = k₂ / 2
        · rcases (by omega : k₁ / 2 = 0 ∨ k₁ / 2 = 1 ∨ k₁ / 2 = 2 ∨ k₁ / 2 = 3 ∨ k₁ / 2 = 4) with
            hf | hf | hf | hf | hf
          · rcases (by omega : k₁ = 0 ∨ k₁ = 1) with e1 | e1 <;>
              rcases (by omega : k₂ = 0 ∨ k₂ = 1) with e2 | e2
            · exact hk_ne (e1.trans e2.symm)
            · linarith [(hi0 hf).2.2.2.1 e1, (hj0 (hf_eq ▸ hf)).2.2.2.2 e2]
            · linarith [(hi0 hf).2.2.2.2 e1, (hj0 (hf_eq ▸ hf)).2.2.2.1 e2]
            · exact hk_ne (e1.trans e2.symm)
          · rcases (by omega : k₁ = 2 ∨ k₁ = 3) with e1 | e1 <;>
              rcases (by omega : k₂ = 2 ∨ k₂ = 3) with e2 | e2
            · exact hk_ne (e1.trans e2.symm)
            · linarith [(hi1 hf).2.2.2.2.1 e1, (hj1 (hf_eq ▸ hf)).2.2.2.2.2 e2]
            · linarith [(hi1 hf).2.2.2.2.2 e1, (hj1 (hf_eq ▸ hf)).2.2.2.2.1 e2]
            · exact hk_ne (e1.trans e2.symm)
          · rcases (by omega : k₁ = 4 ∨ k₁ = 5) with e1 | e1 <;>
              rcases (by omega : k₂ = 4 ∨ k₂ = 5) with e2 | e2
            · exact hk_ne (e1.trans e2.symm)
            · linarith [(hi2 hf).2.2.2.2.1 e1, (hj2 (hf_eq ▸ hf)).2.2.2.2.2 e2]
            · linarith [(hi2 hf).2.2.2.2.2 e1, (hj2 (hf_eq ▸ hf)).2.2.2.2.1 e2]
            · exact hk_ne (e1.trans e2.symm)
          · rcases (by omega : k₁ = 6 ∨ k₁ = 7) with e1 | e1 <;>
              rcases (by omega : k₂ = 6 ∨ k₂ = 7) with e2 | e2
            · exact hk_ne (e1.trans e2.symm)
            · linarith [(hi3 hf).2.2.2.2.1 e1, (hj3 (hf_eq ▸ hf)).2.2.2.2.2 e2]
            · linarith [(hi3 hf).2.2.2.2.2 e1, (hj3 (hf_eq ▸ hf)).2.2.2.2.1 e2]
            · exact hk_ne (e1.trans e2.symm)
          · rcases (by omega : k₁ = 8 ∨ k₁ = 9) with e1 | e1 <;>
              rcases (by omega : k₂ = 8 ∨ k₂ = 9) with e2 | e2
            · exact hk_ne (e1.trans e2.symm)
            · linarith [(hi4 hf).2.2.2.2.1 e1, (hj4 (hf_eq ▸ hf)).2.2.2.2.2 e2]
            · linarith [(hi4 hf).2.2.2.2.2 e1, (hj4 (hf_eq ▸ hf)).2.2.2.2.1 e2]
            · exact hk_ne (e1.trans e2.symm)
        · rcases (by omega : k₁ / 2 = 0 ∨ k₁ / 2 = 1 ∨ k₁ / 2 = 2 ∨ k₁ / 2 = 3 ∨ k₁ / 2 = 4) with
            h1 | h1 | h1 | h1 | h1 <;>
            rcases (by omega : k₂ / 2 = 0 ∨ k₂ / 2 = 1 ∨ k₂ / 2 = 2 ∨ k₂ / 2 = 3 ∨ k₂ / 2 = 4) with
              h2 | h2 | h2 | h2 | h2
          · exact hf_eq (h1.trans h2.symm)
          · linarith [(hi0 h1).1, (hj1 h2).2.2.2.1]
          · linarith [(hi0 h1).1, (hj2 h2).2.2.2.1]
          · linarith [(hi0 h1).1, (hj3 h2).2.2.2.1]
          · linarith [(hi0 h1).1, (hj4 h2).2.2.2.1]
          · linarith [(hi1 h1).2.2.2.1, (hj0 h2).1]
          · exact hf_eq (h1.trans h2.symm)
          · linarith [(hi1 h1).1, (hj2 h2).1]
          · linarith [(abs_lt.mp (hi1 h1).2.1).1, (hj3 h2).1]
          · linarith [(abs_lt.mp (hi1 h1).2.1).2, (hj4 h2).1]
          · linarith [(hi2 h1).2.2.2.1, (hj0 h2).1]
          · linarith [(hi2 h1).1, (hj1 h2).1]
          · exact hf_eq (h1.trans h2.symm)
          · linarith [(abs_lt.mp (hi2 h1).2.1).1, (hj3 h2).1]
          · linarith [(abs_lt.mp (hi2 h1).2.1).2, (hj4 h2).1]
          · linarith [(hi3 h1).2.2.2.1, (hj0 h2).1]
          · linarith [(hi3 h1).1, (abs_lt.mp (hj1 h2).2.1).1]
          · linarith [(hi3 h1).1, (abs_lt.mp (hj2 h2).2.1).1]
          · exact hf_eq (h1.trans h2.symm)
          · linarith [(hi3 h1).1, (hj4 h2).1]
          · linarith [(hi4 h1).2.2.2.1, (hj0 h2).1]
          · linarith [(hi4 h1).1, (abs_lt.mp (hj1 h2).2.1).2]
          · linarith [(hi4 h1).1, (abs_lt.mp (hj2 h2).2.1).2]
          · linarith [(hi4 h1).1, (hj3 h2).1]
          · exact hf_eq (h1.trans h2.symm)
    · ext x
      constructor
      · intro hx
        let s := euce_upperBoxGauge R₀ z_hi v_top x
        have hs0 : 0 ≤ s := hμ_nonneg x
        have hs1 : s ≤ 1 := (hμ_le_one x).mpr hx
        rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
        · have hxv : x = v_top := (hμ_zero x).mp hs_zero.symm
          let T := (euce_outerTets R₀ z_hi v_top)[0]'(by rw [hOuterLen]; decide)
          have hT_mem : T ∈ euce_coneTets R₀ z_hi v_top tris :=
            List.mem_append_right _ (List.getElem_mem _)
          refine ⟨tetCell T, List.mem_map.mpr ⟨T, hT_mem, rfl⟩,
            (hTetCellIff T (hDets T hT_mem) x).mpr
              ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩⟩
          rw [hxv]; change v_top = (1 : ℝ) • v_top + (0 : ℝ) • _ + (0 : ℝ) • _ + (0 : ℝ) • _; simp
        · have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          let b : R3 := v_top + s⁻¹ • (x - v_top)
          have hμb : euce_upperBoxGauge R₀ z_hi v_top b = 1 := by
            have h1 := hμ_homog (x - v_top) s⁻¹ (inv_nonneg.mpr (le_of_lt hs_pos))
            have hxv : v_top + (x - v_top) = x := by abel
            rw [hxv] at h1
            dsimp only [b]
            rw [h1]
            exact inv_mul_cancel₀ hs_ne
          have hx_ray : x = (1 - s) • v_top + s • b := by
            dsimp only [b]
            simp only [smul_add, smul_smul, mul_inv_cancel₀ hs_ne, sub_smul, one_smul]
            abel
          obtain ⟨hbox_b, hface_b⟩ := (hμ_eq_one b).mp hμb
          rcases abs_le.mp hbox_b.1 with ⟨hb0_lo, hb0_hi⟩
          rcases abs_le.mp hbox_b.2.1 with ⟨hb1_lo, hb1_hi⟩
          have hMemOut : ∀ (k : ℕ) (hk : k < 10),
              (∃ w₀ w₁ w₂ w₃ : ℝ,
                0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₀ + w₁ + w₂ + w₃ = 1 ∧
                x = w₀ • ((euce_outerTets R₀ z_hi v_top)[k]'(by rw [hOuterLen]; exact hk)).1 +
                    w₁ • ((euce_outerTets R₀ z_hi v_top)[k]'(by rw [hOuterLen]; exact hk)).2.1 +
                    w₂ • ((euce_outerTets R₀ z_hi v_top)[k]'(by rw [hOuterLen]; exact hk)).2.2.1 +
                    w₃ • ((euce_outerTets R₀ z_hi v_top)[k]'(by rw [hOuterLen]; exact hk)).2.2.2) →
              ∃ H ∈ (euce_coneTets R₀ z_hi v_top tris).map tetCell, x ∈ polyCellSet H := by
            intro k hk hw
            let T := (euce_outerTets R₀ z_hi v_top)[k]'(by rw [hOuterLen]; exact hk)
            have hT_mem : T ∈ euce_coneTets R₀ z_hi v_top tris :=
              List.mem_append_right _ (List.getElem_mem _)
            exact ⟨tetCell T, List.mem_map.mpr ⟨T, hT_mem, rfl⟩,
              (hTetCellIff T (hDets T hT_mem) x).mpr hw⟩
          let z_top := v_top 2 + 1
          rcases hface_b with hb0 | hb0 | hb1 | hb1 | hb2 | hb2
          · let ξ := (b 1 + R₀) / (2 * R₀)
            let ζ := (b 2 - z_hi) / (z_top - z_hi)
            have hξ0 : 0 ≤ ξ := div_nonneg (by linarith) (le_of_lt h2R₀_pos)
            have hξ1 : ξ ≤ 1 := (div_le_one h2R₀_pos).mpr (by linarith)
            have hζ0 : 0 ≤ ζ := div_nonneg (by linarith [hbox_b.2.2.1]) (le_of_lt hDzc_pos)
            have hζ1 : ζ ≤ 1 := (div_le_one hDzc_pos).mpr (by linarith [hbox_b.2.2.2])
            have hPara : BraidClosure.mkR3 R₀ (-R₀) z_top =
                BraidClosure.mkR3 R₀ (-R₀) z_hi + BraidClosure.mkR3 R₀ R₀ z_top - BraidClosure.mkR3 R₀ R₀ z_hi := by
              refine hEqR3 ?_ ?_ ?_ <;> simp only [PiLp.add_apply, PiLp.sub_apply, hMk0, hMk1, hMk2] <;> ring
            have hb_rep : b = BraidClosure.mkR3 R₀ (-R₀) z_hi +
                ξ • (BraidClosure.mkR3 R₀ R₀ z_hi - BraidClosure.mkR3 R₀ (-R₀) z_hi) +
                ζ • (BraidClosure.mkR3 R₀ R₀ z_top - BraidClosure.mkR3 R₀ R₀ z_hi) := by
              refine hEqR3 ?_ ?_ ?_
              · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk0, smul_eq_mul, hb0]; ring
              · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk1, smul_eq_mul]
                dsimp only [ξ]; field_simp [h2R₀_ne]; ring
              · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk2, smul_eq_mul]
                dsimp only [ζ, z_top]; field_simp [hDzc_ne]; ring
            obtain ⟨hLo, hHi⟩ := hParaCov v_top _ _ _ _ hPara hs0 hs1 hξ0 hξ1 hζ0 hζ1
            rw [← hb_rep, ← hx_ray] at hLo hHi
            rcases le_total ζ ξ with hle | hge
            · exact hMemOut 8 (by decide) (hLo hle)
            · exact hMemOut 9 (by decide) (hHi hge)
          · let ξ := (R₀ - b 1) / (2 * R₀)
            let ζ := (b 2 - z_hi) / (z_top - z_hi)
            have hξ0 : 0 ≤ ξ := div_nonneg (by linarith) (le_of_lt h2R₀_pos)
            have hξ1 : ξ ≤ 1 := (div_le_one h2R₀_pos).mpr (by linarith)
            have hζ0 : 0 ≤ ζ := div_nonneg (by linarith [hbox_b.2.2.1]) (le_of_lt hDzc_pos)
            have hζ1 : ζ ≤ 1 := (div_le_one hDzc_pos).mpr (by linarith [hbox_b.2.2.2])
            have hPara : BraidClosure.mkR3 (-R₀) R₀ z_top =
                BraidClosure.mkR3 (-R₀) R₀ z_hi + BraidClosure.mkR3 (-R₀) (-R₀) z_top - BraidClosure.mkR3 (-R₀) (-R₀) z_hi := by
              refine hEqR3 ?_ ?_ ?_ <;> simp only [PiLp.add_apply, PiLp.sub_apply, hMk0, hMk1, hMk2] <;> ring
            have hb_rep : b = BraidClosure.mkR3 (-R₀) R₀ z_hi +
                ξ • (BraidClosure.mkR3 (-R₀) (-R₀) z_hi - BraidClosure.mkR3 (-R₀) R₀ z_hi) +
                ζ • (BraidClosure.mkR3 (-R₀) (-R₀) z_top - BraidClosure.mkR3 (-R₀) (-R₀) z_hi) := by
              refine hEqR3 ?_ ?_ ?_
              · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk0, smul_eq_mul, hb0]; ring
              · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk1, smul_eq_mul]
                dsimp only [ξ]; field_simp [h2R₀_ne]; ring
              · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk2, smul_eq_mul]
                dsimp only [ζ, z_top]; field_simp [hDzc_ne]; ring
            obtain ⟨hLo, hHi⟩ := hParaCov v_top _ _ _ _ hPara hs0 hs1 hξ0 hξ1 hζ0 hζ1
            rw [← hb_rep, ← hx_ray] at hLo hHi
            rcases le_total ζ ξ with hle | hge
            · exact hMemOut 6 (by decide) (hLo hle)
            · exact hMemOut 7 (by decide) (hHi hge)
          · let ξ := (R₀ - b 0) / (2 * R₀)
            let ζ := (b 2 - z_hi) / (z_top - z_hi)
            have hξ0 : 0 ≤ ξ := div_nonneg (by linarith) (le_of_lt h2R₀_pos)
            have hξ1 : ξ ≤ 1 := (div_le_one h2R₀_pos).mpr (by linarith)
            have hζ0 : 0 ≤ ζ := div_nonneg (by linarith [hbox_b.2.2.1]) (le_of_lt hDzc_pos)
            have hζ1 : ζ ≤ 1 := (div_le_one hDzc_pos).mpr (by linarith [hbox_b.2.2.2])
            have hPara : BraidClosure.mkR3 R₀ R₀ z_top =
                BraidClosure.mkR3 R₀ R₀ z_hi + BraidClosure.mkR3 (-R₀) R₀ z_top - BraidClosure.mkR3 (-R₀) R₀ z_hi := by
              refine hEqR3 ?_ ?_ ?_ <;> simp only [PiLp.add_apply, PiLp.sub_apply, hMk0, hMk1, hMk2] <;> ring
            have hb_rep : b = BraidClosure.mkR3 R₀ R₀ z_hi +
                ξ • (BraidClosure.mkR3 (-R₀) R₀ z_hi - BraidClosure.mkR3 R₀ R₀ z_hi) +
                ζ • (BraidClosure.mkR3 (-R₀) R₀ z_top - BraidClosure.mkR3 (-R₀) R₀ z_hi) := by
              refine hEqR3 ?_ ?_ ?_
              · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk0, smul_eq_mul]
                dsimp only [ξ]; field_simp [h2R₀_ne]; ring
              · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk1, smul_eq_mul, hb1]; ring
              · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk2, smul_eq_mul]
                dsimp only [ζ, z_top]; field_simp [hDzc_ne]; ring
            obtain ⟨hLo, hHi⟩ := hParaCov v_top _ _ _ _ hPara hs0 hs1 hξ0 hξ1 hζ0 hζ1
            rw [← hb_rep, ← hx_ray] at hLo hHi
            rcases le_total ζ ξ with hle | hge
            · exact hMemOut 4 (by decide) (hLo hle)
            · exact hMemOut 5 (by decide) (hHi hge)
          · let ξ := (b 0 + R₀) / (2 * R₀)
            let ζ := (b 2 - z_hi) / (z_top - z_hi)
            have hξ0 : 0 ≤ ξ := div_nonneg (by linarith) (le_of_lt h2R₀_pos)
            have hξ1 : ξ ≤ 1 := (div_le_one h2R₀_pos).mpr (by linarith)
            have hζ0 : 0 ≤ ζ := div_nonneg (by linarith [hbox_b.2.2.1]) (le_of_lt hDzc_pos)
            have hζ1 : ζ ≤ 1 := (div_le_one hDzc_pos).mpr (by linarith [hbox_b.2.2.2])
            have hPara : BraidClosure.mkR3 (-R₀) (-R₀) z_top =
                BraidClosure.mkR3 (-R₀) (-R₀) z_hi + BraidClosure.mkR3 R₀ (-R₀) z_top - BraidClosure.mkR3 R₀ (-R₀) z_hi := by
              refine hEqR3 ?_ ?_ ?_ <;> simp only [PiLp.add_apply, PiLp.sub_apply, hMk0, hMk1, hMk2] <;> ring
            have hb_rep : b = BraidClosure.mkR3 (-R₀) (-R₀) z_hi +
                ξ • (BraidClosure.mkR3 R₀ (-R₀) z_hi - BraidClosure.mkR3 (-R₀) (-R₀) z_hi) +
                ζ • (BraidClosure.mkR3 R₀ (-R₀) z_top - BraidClosure.mkR3 R₀ (-R₀) z_hi) := by
              refine hEqR3 ?_ ?_ ?_
              · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk0, smul_eq_mul]
                dsimp only [ξ]; field_simp [h2R₀_ne]; ring
              · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk1, smul_eq_mul, hb1]; ring
              · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk2, smul_eq_mul]
                dsimp only [ζ, z_top]; field_simp [hDzc_ne]; ring
            obtain ⟨hLo, hHi⟩ := hParaCov v_top _ _ _ _ hPara hs0 hs1 hξ0 hξ1 hζ0 hζ1
            rw [← hb_rep, ← hx_ray] at hLo hHi
            rcases le_total ζ ξ with hle | hge
            · exact hMemOut 2 (by decide) (hLo hle)
            · exact hMemOut 3 (by decide) (hHi hge)
          · let ξ := (b 0 + R₀) / (2 * R₀)
            let ζ := (b 1 + R₀) / (2 * R₀)
            have hξ0 : 0 ≤ ξ := div_nonneg (by linarith) (le_of_lt h2R₀_pos)
            have hξ1 : ξ ≤ 1 := (div_le_one h2R₀_pos).mpr (by linarith)
            have hζ0 : 0 ≤ ζ := div_nonneg (by linarith) (le_of_lt h2R₀_pos)
            have hζ1 : ζ ≤ 1 := (div_le_one h2R₀_pos).mpr (by linarith)
            have hPara : BraidClosure.mkR3 (-R₀) R₀ z_top =
                BraidClosure.mkR3 (-R₀) (-R₀) z_top + BraidClosure.mkR3 R₀ R₀ z_top - BraidClosure.mkR3 R₀ (-R₀) z_top := by
              refine hEqR3 ?_ ?_ ?_ <;> simp only [PiLp.add_apply, PiLp.sub_apply, hMk0, hMk1, hMk2] <;> ring
            have hb_rep : b = BraidClosure.mkR3 (-R₀) (-R₀) z_top +
                ξ • (BraidClosure.mkR3 R₀ (-R₀) z_top - BraidClosure.mkR3 (-R₀) (-R₀) z_top) +
                ζ • (BraidClosure.mkR3 R₀ R₀ z_top - BraidClosure.mkR3 R₀ (-R₀) z_top) := by
              refine hEqR3 ?_ ?_ ?_
              · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk0, smul_eq_mul]
                dsimp only [ξ]; field_simp [h2R₀_ne]; ring
              · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk1, smul_eq_mul]
                dsimp only [ζ]; field_simp [h2R₀_ne]; ring
              · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hMk2, smul_eq_mul, hb2]
                dsimp only [z_top]; ring
            obtain ⟨hLo, hHi⟩ := hParaCov v_top _ _ _ _ hPara hs0 hs1 hξ0 hξ1 hζ0 hζ1
            rw [← hb_rep, ← hx_ray] at hLo hHi
            rcases le_total ζ ξ with hle | hge
            · exact hMemOut 0 (by decide) (hLo hle)
            · exact hMemOut 1 (by decide) (hHi hge)
          · have hb_sq : (b 0, b 1) ∈ closedSquare2 R₀ := ⟨hbox_b.1, hbox_b.2.1⟩
            rw [← hCov, Set.mem_iUnion₂] at hb_sq
            rcases hb_sq with ⟨d, hd, hb_d⟩
            obtain ⟨α, β, γ, hα, hβ, hγ, hsum_2d, hb_xy⟩ := (hTriHullIff d _).mp hb_d
            have hb0_eq : b 0 = α * d.1.1 + β * d.2.1.1 + γ * d.2.2.1 := by
              simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hb_xy
            have hb1_eq : b 1 = α * d.1.2 + β * d.2.1.2 + γ * d.2.2.2 := by
              simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hb_xy
            let T := euce_botCone z_hi v_top d
            have hT_mem : T ∈ euce_coneTets R₀ z_hi v_top tris :=
              List.mem_append_left _ (List.mem_map.mpr ⟨d, hd, rfl⟩)
            refine ⟨tetCell T, List.mem_map.mpr ⟨T, hT_mem, rfl⟩,
              (hTetCellIff T (hDets T hT_mem) x).mpr
                ⟨1 - s, s * α, s * γ, s * β,
                 by linarith, mul_nonneg hs0 hα, mul_nonneg hs0 hγ, mul_nonneg hs0 hβ,
                 by linear_combination s * hsum_2d, ?_⟩⟩
            rw [hx_ray]
            dsimp only [T]
            unfold euce_botCone
            dsimp only [liftPt2D]
            refine hEqR3 ?_ ?_ ?_
            · simp only [PiLp.add_apply, PiLp.smul_apply, hMk0, smul_eq_mul]; linear_combination s * hb0_eq
            · simp only [PiLp.add_apply, PiLp.smul_apply, hMk1, smul_eq_mul]; linear_combination s * hb1_eq
            · simp only [PiLp.add_apply, PiLp.smul_apply, hMk2, smul_eq_mul, hb2]
              linear_combination -s * z_hi * hsum_2d
      · rintro ⟨_, hH, hx⟩
        rcases List.mem_map.mp hH with ⟨T, hT, rfl⟩
        obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hsum, rfl⟩ :=
          (hTetCellIff T (hDets T hT) x).mp hx
        unfold euce_coneTets at hT
        rcases List.mem_append.mp hT with hBot | hOut
        · rcases List.mem_map.mp hBot with ⟨d, hd, rfl⟩
          have hd_sub : triHull2D d ⊆ closedSquare2 R₀ := by
            rw [← hCov]; exact Set.subset_biUnion_of_mem hd
          have hp1 := hd_sub (subset_convexHull ℝ _ (by simp : d.1 ∈ ({d.1, d.2.1, d.2.2} : Set _)))
          have hp2 := hd_sub (subset_convexHull ℝ _ (by simp : d.2.1 ∈ ({d.1, d.2.1, d.2.2} : Set _)))
          have hp3 := hd_sub (subset_convexHull ℝ _ (by simp : d.2.2 ∈ ({d.1, d.2.1, d.2.2} : Set _)))
          exact hBoxBary4 hv_in_box
            ⟨hp1.1, hp1.2, le_rfl, le_of_lt hz_hi_top⟩
            ⟨hp3.1, hp3.2, le_rfl, le_of_lt hz_hi_top⟩
            ⟨hp2.1, hp2.2, le_rfl, le_of_lt hz_hi_top⟩
            hw0 hw1 hw2 hw3 hsum
        · unfold euce_outerTets at hOut
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hOut
          have hc_mm_t := hCornerInBox (-R₀) (-R₀) (v_top 2 + 1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
          have hc_pm_t := hCornerInBox R₀ (-R₀) (v_top 2 + 1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
          have hc_pp_t := hCornerInBox R₀ R₀ (v_top 2 + 1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
          have hc_mp_t := hCornerInBox (-R₀) R₀ (v_top 2 + 1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
          have hc_mm_h := hCornerInBox (-R₀) (-R₀) z_hi (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
          have hc_pm_h := hCornerInBox R₀ (-R₀) z_hi (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
          have hc_pp_h := hCornerInBox R₀ R₀ z_hi (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          have hc_mp_h := hCornerInBox (-R₀) R₀ z_hi (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
          rcases hOut with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hBoxBary4 hv_in_box hc_mm_t hc_pm_t hc_pp_t hw0 hw1 hw2 hw3 hsum
          · exact hBoxBary4 hv_in_box hc_mm_t hc_pp_t hc_mp_t hw0 hw1 hw2 hw3 hsum
          · exact hBoxBary4 hv_in_box hc_mm_h hc_pm_h hc_pm_t hw0 hw1 hw2 hw3 hsum
          · exact hBoxBary4 hv_in_box hc_mm_h hc_pm_t hc_mm_t hw0 hw1 hw2 hw3 hsum
          · exact hBoxBary4 hv_in_box hc_pp_h hc_mp_h hc_mp_t hw0 hw1 hw2 hw3 hsum
          · exact hBoxBary4 hv_in_box hc_pp_h hc_mp_t hc_pp_t hw0 hw1 hw2 hw3 hsum
          · exact hBoxBary4 hv_in_box hc_mp_h hc_mm_h hc_mm_t hw0 hw1 hw2 hw3 hsum
          · exact hBoxBary4 hv_in_box hc_mp_h hc_mm_t hc_mp_t hw0 hw1 hw2 hw3 hsum
          · exact hBoxBary4 hv_in_box hc_pm_h hc_pp_h hc_pp_t hw0 hw1 hw2 hw3 hsum
          · exact hBoxBary4 hv_in_box hc_pm_h hc_pp_t hc_pm_t hw0 hw1 hw2 hw3 hsum

  
  have hPaired_inv := hPairedSymm hPaired
  have ⟨hNeD, hLenDU, hDetD, hDetU, hPwD, hPwU, hCovD, hCovU, _, _, _, _, _⟩ := hPaired
  let C_dom := euce_coneTets R₀ z_hi v_top domTris_cut
  let C_tgt := euce_coneTets R₀ z_hi v_top tgtTris_cut
  let L_top := List.zip C_dom C_tgt
  have hLenC : C_dom.length = C_tgt.length := by
    dsimp only [C_dom, C_tgt]; unfold euce_coneTets
    rw [List.length_append, List.length_append, List.length_map, List.length_map, hLenDU]
  have hLenTop : L_top.length = C_dom.length := by
    dsimp only [L_top]; rw [List.length_zip, hLenC, min_self]
  have hNeTop : L_top ≠ [] := by
    have hpos : 0 < L_top.length := by
      rw [hLenTop]; dsimp only [C_dom]; unfold euce_coneTets
      rw [List.length_append, hOuterLen]; omega
    exact List.ne_nil_of_length_pos hpos
  obtain ⟨hDetsC_dom, hPartC_dom⟩ := hConePart domTris_cut hDetD hPwD hCovD
  obtain ⟨hDetsC_tgt, hPartC_tgt⟩ := hConePart tgtTris_cut hDetU hPwU hCovU

  have hConeAgree : ∀ (dTris uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (ψ ψ_inv : ℝ × ℝ → ℝ × ℝ),
      IsPairedTri2D (closedSquare2 R₀) dTris uTris ψ ψ_inv →
      (∀ p ∈ closedSquare2 R₀, max (|p.1|) (|p.2|) = R₀ → ψ p = p) →
      ∀ (idx : ℕ) (hidx_d : idx < (euce_coneTets R₀ z_hi v_top dTris).length)
        (hidx_u : idx < (euce_coneTets R₀ z_hi v_top uTris).length) (x : R3),
        let T := (euce_coneTets R₀ z_hi v_top dTris)[idx]'hidx_d
        let S := (euce_coneTets R₀ z_hi v_top uTris)[idx]'hidx_u
        x ∈ polyCellSet (tetCell T) →
        tetAffineMap T S x = euce_upperConeMap R₀ z_hi v_top ψ x := by
    intro dTris uTris ψ ψ_inv hP hRimψ idx hidx_d hidx_u x
    dsimp only
    intro hx
    have hLenCD : (euce_coneTets R₀ z_hi v_top dTris).length = dTris.length + 10 := by
      unfold euce_coneTets; rw [List.length_append, List.length_map, hOuterLen]
    have hLenDU' : dTris.length = uTris.length := hP.2.1
    by_cases hbot : idx < dTris.length
    · have hbot_d : idx < (dTris.map (euce_botCone z_hi v_top)).length := by simpa using hbot
      have hbot_u : idx < (uTris.map (euce_botCone z_hi v_top)).length := by simpa [← hLenDU'] using hbot
      unfold euce_coneTets at hidx_d hidx_u hx ⊢
      rw [List.getElem_append_left hbot_d, List.getElem_map] at hx ⊢
      rw [List.getElem_append_left hbot_u, List.getElem_map]
      let d := dTris[idx]'hbot
      let u := uTris[idx]'(by omega)
      have hDT : 0 < tetDet (euce_botCone z_hi v_top d) := by
        rw [hBotConeDet d]; exact mul_pos (by linarith) (hP.2.2.1 d (List.getElem_mem _))
      obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hsum, hx_eq⟩ :=
        (hTetCellIff (euce_botCone z_hi v_top d) hDT x).mp hx
      have hAff := hTetAffBary (euce_botCone z_hi v_top d) (euce_botCone z_hi v_top u) w₀ w₁ w₂ w₃ hDT hsum
      rw [← hx_eq] at hAff
      rw [hAff]
      let s' := w₁ + w₂ + w₃
      have hs'0 : 0 ≤ s' := by dsimp only [s']; linarith
      rcases eq_or_lt_of_le hs'0 with hs_zero | hs_pos
      · have hw1_0 : w₁ = 0 := by dsimp only [s'] at hs_zero; linarith
        have hw2_0 : w₂ = 0 := by dsimp only [s'] at hs_zero; linarith
        have hw3_0 : w₃ = 0 := by dsimp only [s'] at hs_zero; linarith
        have hw0_1 : w₀ = 1 := by linarith
        have hxv : x = v_top := by
          rw [hx_eq, hw0_1, hw1_0, hw2_0, hw3_0]; unfold euce_botCone; simp
        rw [hxv, hw0_1, hw1_0, hw2_0, hw3_0, hUpperMapEval]
        dsimp only
        rw [(hμ_zero v_top).mpr rfl]
        unfold euce_botCone; simp
      · have hs'_ne : s' ≠ 0 := ne_of_gt hs_pos
        let α := w₁ / s'
        let β := w₃ / s'
        let γ := w₂ / s'
        have hα0 : 0 ≤ α := div_nonneg hw1 (le_of_lt hs_pos)
        have hβ0 : 0 ≤ β := div_nonneg hw3 (le_of_lt hs_pos)
        have hγ0 : 0 ≤ γ := div_nonneg hw2 (le_of_lt hs_pos)
        have hsum_2d : α + β + γ = 1 := by
          dsimp only [α, β, γ]
          rw [← add_div, ← add_div, div_eq_one_iff_eq hs'_ne]
          dsimp only [s']; ring
        let p_xy := α • d.1 + β • d.2.1 + γ • d.2.2
        have hd_sub : triHull2D d ⊆ closedSquare2 R₀ := by
          rw [← hP.2.2.2.2.2.2.1]; exact Set.subset_biUnion_of_mem (List.getElem_mem _)
        have hp_sq : p_xy ∈ closedSquare2 R₀ :=
          hd_sub ((hTriHullIff d p_xy).mpr ⟨α, β, γ, hα0, hβ0, hγ0, hsum_2d, rfl⟩)
        let b' := liftPt2D z_hi p_xy
        have hμb' : euce_upperBoxGauge R₀ z_hi v_top b' = 1 := (hμ_eq_one b').mpr
          ⟨⟨hp_sq.1, hp_sq.2, le_rfl, le_of_lt hz_hi_top⟩,
           Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
        have hsα : s' * α = w₁ := mul_div_cancel₀ _ hs'_ne
        have hsβ : s' * β = w₃ := mul_div_cancel₀ _ hs'_ne
        have hsγ : s' * γ = w₂ := mul_div_cancel₀ _ hs'_ne
        have hx_ray : x = (1 - s') • v_top + s' • b' := by
          rw [hx_eq]
          unfold euce_botCone
          dsimp only [b', liftPt2D, p_xy]
          refine hEqR3 ?_ ?_ ?_
          · simp only [PiLp.add_apply, PiLp.smul_apply, hMk0, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            linear_combination -(d.1.1) * hsα - (d.2.1.1) * hsβ - (d.2.2.1) * hsγ + (v_top 0) * hsum
          · simp only [PiLp.add_apply, PiLp.smul_apply, hMk1, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            linear_combination -(d.1.2) * hsα - (d.2.1.2) * hsβ - (d.2.2.2) * hsγ + (v_top 1) * hsum
          · simp only [PiLp.add_apply, PiLp.smul_apply, hMk2, smul_eq_mul]
            linear_combination (v_top 2) * hsum
        obtain ⟨hμx, hbx⟩ := hμ_ray b' s' hs_pos hμb'
        rw [← hx_ray] at hμx hbx
        rw [hμx] at hbx
        have hBary := (hP.2.2.2.2.2.2.2.2.2.2.2.2 ⟨idx, hbot⟩ (by omega) α β γ hα0 hβ0 hγ0 hsum_2d).1
        rw [hUpperMapEval]
        dsimp only
        rw [hμx, ite_eq_right hs'_ne, hbx]
        have hb'2 : b' 2 = z_hi := rfl
        have hb'xy : (b' 0, b' 1) = p_xy := rfl
        rw [ite_eq_left hb'2, hb'xy]
        dsimp only [p_xy]
        rw [hBary]
        unfold euce_botCone
        dsimp only [u, liftPt2D]
        refine hEqR3 ?_ ?_ ?_
        · simp only [PiLp.add_apply, PiLp.smul_apply, hMk0, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          linear_combination -((uTris[idx]'(by omega)).1.1) * hsα - ((uTris[idx]'(by omega)).2.1.1) * hsβ - ((uTris[idx]'(by omega)).2.2.1) * hsγ + (v_top 0) * hsum
        · simp only [PiLp.add_apply, PiLp.smul_apply, hMk1, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          linear_combination -((uTris[idx]'(by omega)).1.2) * hsα - ((uTris[idx]'(by omega)).2.1.2) * hsβ - ((uTris[idx]'(by omega)).2.2.2) * hsγ + (v_top 1) * hsum
        · simp only [PiLp.add_apply, PiLp.smul_apply, hMk2, smul_eq_mul]
          linear_combination (v_top 2) * hsum
    · have hge_d : (dTris.map (euce_botCone z_hi v_top)).length ≤ idx := by simp; omega
      have hge_u : (uTris.map (euce_botCone z_hi v_top)).length ≤ idx := by simp [← hLenDU']; omega
      let k := idx - dTris.length
      have hk : k < 10 := by dsimp only [k]; omega
      have hget_eq : ∀ {i j : ℕ} (hi : i < (euce_outerTets R₀ z_hi v_top).length)
          (hj : j < (euce_outerTets R₀ z_hi v_top).length), i = j →
          (euce_outerTets R₀ z_hi v_top)[i]'hi = (euce_outerTets R₀ z_hi v_top)[j]'hj := by
        rintro i j hi hj rfl; rfl
      have hc1 : ∀ (hi : idx - (dTris.map (euce_botCone z_hi v_top)).length < (euce_outerTets R₀ z_hi v_top).length),
          (euce_outerTets R₀ z_hi v_top)[idx - (dTris.map (euce_botCone z_hi v_top)).length]'hi =
            (euce_outerTets R₀ z_hi v_top)[k]'(by rw [hOuterLen]; exact hk) :=
        fun hi => hget_eq hi _ (by dsimp only [k]; simp)
      have hc2 : ∀ (hu : idx - (uTris.map (euce_botCone z_hi v_top)).length < (euce_outerTets R₀ z_hi v_top).length),
          (euce_outerTets R₀ z_hi v_top)[idx - (uTris.map (euce_botCone z_hi v_top)).length]'hu =
            (euce_outerTets R₀ z_hi v_top)[k]'(by rw [hOuterLen]; exact hk) :=
        fun hu => hget_eq hu _ (by dsimp only [k]; simp [← hLenDU'])
      unfold euce_coneTets at hidx_d hidx_u hx ⊢
      rw [List.getElem_append_right hge_d] at hx ⊢
      rw [List.getElem_append_right hge_u]
      rw [hc1] at hx ⊢
      rw [hc2]
      let cT := (euce_outerTets R₀ z_hi v_top)[k]'(by rw [hOuterLen]; exact hk)
      have hDT : 0 < tetDet cT := hOuterDetPos k hk
      obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hsum, hx_eq⟩ :=
        (hTetCellIff cT hDT x).mp hx
      have hIdAff : tetAffineMap cT cT x = x := by
        rw [hx_eq]; exact hTetAffBary cT cT w₀ w₁ w₂ w₃ hDT hsum
      rw [hIdAff]
      let s' := w₁ + w₂ + w₃
      have hs'0 : 0 ≤ s' := by dsimp only [s']; linarith
      rcases eq_or_lt_of_le hs'0 with hs_zero | hs_pos
      · have hw1_0 : w₁ = 0 := by dsimp only [s'] at hs_zero; linarith
        have hw2_0 : w₂ = 0 := by dsimp only [s'] at hs_zero; linarith
        have hw3_0 : w₃ = 0 := by dsimp only [s'] at hs_zero; linarith
        have hw0_1 : w₀ = 1 := by linarith
        have hcT1 : cT.1 = v_top := by dsimp only [cT]; interval_cases k <;> rfl
        have hxv : x = v_top := by
          rw [hx_eq, hw0_1, hw1_0, hw2_0, hw3_0, hcT1]; simp
        rw [hxv, hUpperMapEval]
        dsimp only
        rw [(hμ_zero v_top).mpr rfl]; simp
      · have hs'_ne : s' ≠ 0 := ne_of_gt hs_pos
        let q₁ := w₁ / s'
        let q₂ := w₂ / s'
        let q₃ := w₃ / s'
        have hq₁ : 0 ≤ q₁ := div_nonneg hw1 (le_of_lt hs_pos)
        have hq₂ : 0 ≤ q₂ := div_nonneg hw2 (le_of_lt hs_pos)
        have hq₃ : 0 ≤ q₃ := div_nonneg hw3 (le_of_lt hs_pos)
        have hq_sum : q₁ + q₂ + q₃ = 1 := by
          dsimp only [q₁, q₂, q₃]
          rw [← add_div, ← add_div, div_eq_one_iff_eq hs'_ne]
        let b' := q₁ • cT.2.1 + q₂ • cT.2.2.1 + q₃ • cT.2.2.2
        have hsq₁ : s' * q₁ = w₁ := mul_div_cancel₀ _ hs'_ne
        have hsq₂ : s' * q₂ = w₂ := mul_div_cancel₀ _ hs'_ne
        have hsq₃ : s' * q₃ = w₃ := mul_div_cancel₀ _ hs'_ne
        have hcT1 : cT.1 = v_top := by dsimp only [cT]; interval_cases k <;> rfl
        have hx_ray : x = (1 - s') • v_top + s' • b' := by
          rw [hx_eq, hcT1]
          dsimp only [b']
          refine hEqR3 ?_ ?_ ?_
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination -(cT.2.1 0) * hsq₁ - (cT.2.2.1 0) * hsq₂ - (cT.2.2.2 0) * hsq₃ + (v_top 0) * hsum
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination -(cT.2.1 1) * hsq₁ - (cT.2.2.1 1) * hsq₂ - (cT.2.2.2 1) * hsq₃ + (v_top 1) * hsum
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination -(cT.2.1 2) * hsq₁ - (cT.2.2.1 2) * hsq₂ - (cT.2.2.2 2) * hsq₃ + (v_top 2) * hsum
        have hb'_props : b' ∈ box3D R₀ z_hi (v_top 2 + 1) ∧
            (b' 2 = v_top 2 + 1 ∨ b' 0 = R₀ ∨ b' 0 = -R₀ ∨ b' 1 = R₀ ∨ b' 1 = -R₀) := by
          have hc_mm_t := hCornerInBox (-R₀) (-R₀) (v_top 2 + 1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
          have hc_pm_t := hCornerInBox R₀ (-R₀) (v_top 2 + 1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
          have hc_pp_t := hCornerInBox R₀ R₀ (v_top 2 + 1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
          have hc_mp_t := hCornerInBox (-R₀) R₀ (v_top 2 + 1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
          have hc_mm_h := hCornerInBox (-R₀) (-R₀) z_hi (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
          have hc_pm_h := hCornerInBox R₀ (-R₀) z_hi (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
          have hc_pp_h := hCornerInBox R₀ R₀ z_hi (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          have hc_mp_h := hCornerInBox (-R₀) R₀ z_hi (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
          have hBary3Box : ∀ {U₁ U₂ U₃ : R3},
              U₁ ∈ box3D R₀ z_hi (v_top 2 + 1) → U₂ ∈ box3D R₀ z_hi (v_top 2 + 1) → U₃ ∈ box3D R₀ z_hi (v_top 2 + 1) →
              q₁ • U₁ + q₂ • U₂ + q₃ • U₃ ∈ box3D R₀ z_hi (v_top 2 + 1) := by
            intro U₁ U₂ U₃ h1 h2 h3
            simpa using hBoxBary4 hv_in_box h1 h2 h3 le_rfl hq₁ hq₂ hq₃ (by linarith)
          dsimp only [b', cT]
          interval_cases k
          · refine ⟨hBary3Box hc_mm_t hc_pm_t hc_pp_t, Or.inl ?_⟩
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change q₁ * (v_top 2 + 1) + q₂ * (v_top 2 + 1) + q₃ * (v_top 2 + 1) = v_top 2 + 1
            linear_combination (v_top 2 + 1) * hq_sum
          · refine ⟨hBary3Box hc_mm_t hc_pp_t hc_mp_t, Or.inl ?_⟩
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change q₁ * (v_top 2 + 1) + q₂ * (v_top 2 + 1) + q₃ * (v_top 2 + 1) = v_top 2 + 1
            linear_combination (v_top 2 + 1) * hq_sum
          · refine ⟨hBary3Box hc_mm_h hc_pm_h hc_pm_t, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change q₁ * (-R₀) + q₂ * (-R₀) + q₃ * (-R₀) = -R₀
            linear_combination -R₀ * hq_sum
          · refine ⟨hBary3Box hc_mm_h hc_pm_t hc_mm_t, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change q₁ * (-R₀) + q₂ * (-R₀) + q₃ * (-R₀) = -R₀
            linear_combination -R₀ * hq_sum
          · refine ⟨hBary3Box hc_pp_h hc_mp_h hc_mp_t, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change q₁ * R₀ + q₂ * R₀ + q₃ * R₀ = R₀
            linear_combination R₀ * hq_sum
          · refine ⟨hBary3Box hc_pp_h hc_mp_t hc_pp_t, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change q₁ * R₀ + q₂ * R₀ + q₃ * R₀ = R₀
            linear_combination R₀ * hq_sum
          · refine ⟨hBary3Box hc_mp_h hc_mm_h hc_mm_t, Or.inr (Or.inr (Or.inl ?_))⟩
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change q₁ * (-R₀) + q₂ * (-R₀) + q₃ * (-R₀) = -R₀
            linear_combination -R₀ * hq_sum
          · refine ⟨hBary3Box hc_mp_h hc_mm_t hc_mp_t, Or.inr (Or.inr (Or.inl ?_))⟩
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change q₁ * (-R₀) + q₂ * (-R₀) + q₃ * (-R₀) = -R₀
            linear_combination -R₀ * hq_sum
          · refine ⟨hBary3Box hc_pm_h hc_pp_h hc_pp_t, Or.inr (Or.inl ?_)⟩
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change q₁ * R₀ + q₂ * R₀ + q₃ * R₀ = R₀
            linear_combination R₀ * hq_sum
          · refine ⟨hBary3Box hc_pm_h hc_pp_t hc_pm_t, Or.inr (Or.inl ?_)⟩
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change q₁ * R₀ + q₂ * R₀ + q₃ * R₀ = R₀
            linear_combination R₀ * hq_sum
        have hμb' : euce_upperBoxGauge R₀ z_hi v_top b' = 1 := by
          apply (hμ_eq_one b').mpr
          refine ⟨hb'_props.1, ?_⟩
          rcases hb'_props.2 with h2 | h0 | h0 | h1 | h1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
          · exact Or.inl h0
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
        obtain ⟨hμx, hbx⟩ := hμ_ray b' s' hs_pos hμb'
        rw [← hx_ray] at hμx hbx
        rw [hμx] at hbx
        rw [hUpperMapEval]
        dsimp only
        rw [hμx, ite_eq_right hs'_ne, hbx]
        by_cases hb'z : b' 2 = z_hi
        · rw [ite_eq_left hb'z]
          have hmax_b' : max (|b' 0|) (|b' 1|) = R₀ := by
            refine le_antisymm (max_le hb'_props.1.1 hb'_props.1.2.1) ?_
            rcases hb'_props.2 with h2 | h0 | h0 | h1 | h1
            · linarith
            · rw [h0, abs_of_pos hR₀_pos]; exact le_max_left _ _
            · rw [h0, abs_neg, abs_of_pos hR₀_pos]; exact le_max_left _ _
            · rw [h1, abs_of_pos hR₀_pos]; exact le_max_right _ _
            · rw [h1, abs_neg, abs_of_pos hR₀_pos]; exact le_max_right _ _
          have hψ_id := hRimψ (b' 0, b' 1) ⟨hb'_props.1.1, hb'_props.1.2.1⟩ hmax_b'
          have hLift_b' : liftPt2D z_hi (b' 0, b' 1) = b' := by
            rw [← hb'z]; exact hLiftXY b'
          rw [hψ_id, hLift_b', ← hx_ray]
        · rw [ite_eq_right hb'z]

  have hUpperMapRim : ∀ (ψ : ℝ × ℝ → ℝ × ℝ),
      (∀ p ∈ closedSquare2 R₀, max (|p.1|) (|p.2|) = R₀ → ψ p = p) →
      ∀ x ∈ box3D R₀ z_hi (v_top 2 + 1), max (|x 0|) (|x 1|) = R₀ →
        euce_upperConeMap R₀ z_hi v_top ψ x = x := by
    intro ψ hRimψ x hx hmax
    have hμx : euce_upperBoxGauge R₀ z_hi v_top x = 1 := by
      apply (hμ_eq_one x).mpr ⟨hx, ?_⟩
      rcases max_choice (|x 0|) (|x 1|) with hm | hm
      · rcases (abs_eq (le_of_lt hR₀_pos)).mp (hm.symm.trans hmax) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases (abs_eq (le_of_lt hR₀_pos)).mp (hm.symm.trans hmax) with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    have hbx : v_top + (1 : ℝ)⁻¹ • (x - v_top) = x := by simp
    rw [hUpperMapEval]
    dsimp only
    rw [hμx, ite_eq_right one_ne_zero, hbx]
    by_cases hxz : x 2 = z_hi
    · have hLift_x : liftPt2D z_hi (x 0, x 1) = x := by rw [← hxz]; exact hLiftXY x
      rw [ite_eq_left hxz, hRimψ (x 0, x 1) ⟨hx.1, hx.2.1⟩ hmax, hLift_x]; simp
    · rw [ite_eq_right hxz]

  have hSlab_top : IsSlabTetBijection R₀ z_hi (v_top 2 + 1) L_top
      (euce_upperConeMap R₀ z_hi v_top φ_cut) (euce_upperConeMap R₀ z_hi v_top φ_cut_inv) := by
    have hMapFst : L_top.map Prod.fst = C_dom := List.map_fst_zip (le_of_eq hLenC)
    have hMapSnd : L_top.map Prod.snd = C_tgt := List.map_snd_zip (le_of_eq hLenC.symm)
    refine ⟨hNeTop, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.getElem_of_mem hp with ⟨idx, hidx, rfl⟩
      rw [List.getElem_zip]
      exact ⟨hDetsC_dom _ (List.getElem_mem _), hDetsC_tgt _ (List.getElem_mem _)⟩
    · have hm1 : L_top.map (fun p => tetCell p.1) = C_dom.map tetCell := by
        simpa only [List.map_map, Function.comp_def] using congrArg (List.map tetCell) hMapFst
      rw [hm1]; exact hPartC_dom
    · have hm2 : L_top.map (fun p => tetCell p.2) = C_tgt.map tetCell := by
        simpa only [List.map_map, Function.comp_def] using congrArg (List.map tetCell) hMapSnd
      rw [hm2]; exact hPartC_tgt
    · intro p hp x hx
      rcases List.getElem_of_mem hp with ⟨idx, hidx, rfl⟩
      have hidxD : idx < C_dom.length := by rwa [← hLenTop]
      have hidxU : idx < C_tgt.length := by rwa [← hLenC]
      rw [List.getElem_zip] at hx ⊢
      exact hConeAgree domTris_cut tgtTris_cut φ_cut φ_cut_inv
        hPaired (fun q hq hm => (hRimId q hq hm).1) idx hidxD hidxU x hx
    · intro p hp y hy
      rcases List.getElem_of_mem hp with ⟨idx, hidx, rfl⟩
      have hidxD : idx < C_dom.length := by rwa [← hLenTop]
      have hidxU : idx < C_tgt.length := by rwa [← hLenC]
      rw [List.getElem_zip] at hy ⊢
      exact hConeAgree tgtTris_cut domTris_cut φ_cut_inv φ_cut
        hPaired_inv (fun q hq hm => (hRimId q hq hm).2) idx hidxU hidxD y hy
    · intro x hx hmax
      exact ⟨hUpperMapRim φ_cut (fun q hq hm => (hRimId q hq hm).1) x hx hmax,
             hUpperMapRim φ_cut_inv (fun q hq hm => (hRimId q hq hm).2) x hx hmax⟩

  have hSlice_top : ∀ (ψ : ℝ × ℝ → ℝ × ℝ), ∀ p ∈ closedSquare2 R₀,
      euce_upperConeMap R₀ z_hi v_top ψ (liftPt2D z_hi p) = liftPt2D z_hi (ψ p) := by
    intro ψ p hp
    let x := liftPt2D z_hi p
    have hμx : euce_upperBoxGauge R₀ z_hi v_top x = 1 := (hμ_eq_one x).mpr
      ⟨⟨hp.1, hp.2, le_rfl, le_of_lt hz_hi_top⟩,
       Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
    have hbx : v_top + (1 : ℝ)⁻¹ • (x - v_top) = x := by simp
    have hxz : x 2 = z_hi := rfl
    rw [hUpperMapEval]
    dsimp only
    rw [hμx, ite_eq_right one_ne_zero, hbx, ite_eq_left hxz]
    change (1 - (1 : ℝ)) • v_top + (1 : ℝ) • liftPt2D z_hi (ψ p) = liftPt2D z_hi (ψ p)
    simp

  have hLid_top : ∀ x : R3, |x 0| ≤ R₀ → |x 1| ≤ R₀ → x 2 = v_top 2 + 1 →
      euce_upperConeMap R₀ z_hi v_top φ_cut x = x := by
    intro x hx0 hx1 hx2
    have hμx : euce_upperBoxGauge R₀ z_hi v_top x = 1 := (hμ_eq_one x).mpr
      ⟨⟨hx0, hx1, by linarith, by linarith⟩,
       Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx2))))⟩
    have hbx : v_top + (1 : ℝ)⁻¹ • (x - v_top) = x := by simp
    rw [hUpperMapEval]
    dsimp only
    rw [hμx, ite_eq_right one_ne_zero, hbx, ite_eq_right (by linarith)]

  have hCone_top : ∀ E : Set (ℝ × ℝ), E ⊆ closedSquare2 R₀ →
      euce_upperConeMap R₀ z_hi v_top φ_cut '' coneSet3D v_top (liftPt2D z_hi '' E) =
        coneSet3D v_top (liftPt2D z_hi '' (φ_cut '' E)) := by
    intro E hE
    have hRayPt : ∀ p ∈ closedSquare2 R₀, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        euce_upperConeMap R₀ z_hi v_top φ_cut ((1 - s) • v_top + s • liftPt2D z_hi p) =
          (1 - s) • v_top + s • liftPt2D z_hi (φ_cut p) := by
      intro p hp s ⟨hs0, _⟩
      have hμbp : euce_upperBoxGauge R₀ z_hi v_top (liftPt2D z_hi p) = 1 :=
        (hμ_eq_one (liftPt2D z_hi p)).mpr
          ⟨⟨hp.1, hp.2, le_rfl, le_of_lt hz_hi_top⟩,
           Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · simp only [sub_zero, one_smul, zero_smul, add_zero]
        rw [hUpperMapEval]; dsimp only
        rw [(hμ_zero v_top).mpr rfl]; simp
      · obtain ⟨hμx, hbx⟩ := hμ_ray (liftPt2D z_hi p) s hs_pos hμbp
        rw [hμx] at hbx
        rw [hUpperMapEval]; dsimp only
        rw [hμx, ite_eq_right (ne_of_gt hs_pos), hbx,
            ite_eq_left (hLift2 z_hi p), hLift0, hLift1]
    have hSegImg : ∀ p ∈ closedSquare2 R₀,
        euce_upperConeMap R₀ z_hi v_top φ_cut '' segment ℝ v_top (liftPt2D z_hi p) =
          segment ℝ v_top (liftPt2D z_hi (φ_cut p)) := by
      intro p hp
      rw [segment_eq_image ℝ v_top (liftPt2D z_hi p),
          segment_eq_image ℝ v_top (liftPt2D z_hi (φ_cut p)),
          ← Set.image_comp]
      refine Set.image_congr ?_
      intro s hs
      exact hRayPt p hp s hs
    dsimp only [coneSet3D]
    rw [Set.biUnion_image, Set.biUnion_image, Set.biUnion_image,
        Set.image_iUnion]
    refine Set.iUnion_congr fun p => ?_
    rw [Set.image_iUnion]
    refine Set.iUnion_congr fun hp => hSegImg p (hE hp)

  
  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ →
      IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := by
      intro H hH x hx; rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := by
      intro H hH x hx; rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        refine hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ?_
        intro h; exact hij (Fin.ext (Fin.mk.inj h))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hDisjInt.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
          (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact hDisjInt.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
          (interior_mono (hSub₁ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        have hi_len : i.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using i.isLt
        have hj_len : j.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using j.isLt
        have hi2 : i.val - L₁.length < L₂.length := by omega
        have hj2 : j.val - L₁.length < L₂.length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
        intro h
        have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    · ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  have hSlabConcat : ∀ {z_a z_m z_b : ℝ} {L₁ L₂ : List (Tet3 × Tet3)}
      {Φ₁ Φ₁_inv Φ₂ Φ₂_inv : R3 → R3},
      z_a ≤ z_m → z_m ≤ z_b →
      IsSlabTetBijection R₀ z_a z_m L₁ Φ₁ Φ₁_inv →
      IsSlabTetBijection R₀ z_m z_b L₂ Φ₂ Φ₂_inv →
      (∀ p ∈ closedSquare2 R₀,
        Φ₁ (liftPt2D z_m p) = Φ₂ (liftPt2D z_m p) ∧
        Φ₁_inv (liftPt2D z_m p) = Φ₂_inv (liftPt2D z_m p)) →
      IsSlabTetBijection R₀ z_a z_b (L₁ ++ L₂)
        (fun x => if x 2 ≤ z_m then Φ₁ x else Φ₂ x)
        (fun y => if y 2 ≤ z_m then Φ₁_inv y else Φ₂_inv y) := by
    intro z_a z_m z_b L₁ L₂ Φ₁ Φ₁_inv Φ₂ Φ₂_inv hzam hzmb
      ⟨hNe1, hDets1, hP1_dom, hP1_tgt, hEq1_dom, hEq1_tgt, hRim1⟩
      ⟨_, hDets2, hP2_dom, hP2_tgt, hEq2_dom, hEq2_tgt, hRim2⟩ hGlue
    have hBoxUnion : box3D R₀ z_a z_b = box3D R₀ z_a z_m ∪ box3D R₀ z_m z_b := by
      ext x
      simp only [box3D, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨hx0, hx1, hza, hzb⟩
        rcases le_total (x 2) z_m with hle | hge
        · exact Or.inl ⟨hx0, hx1, hza, hle⟩
        · exact Or.inr ⟨hx0, hx1, hge, hzb⟩
      · rintro (⟨hx0, hx1, hza, hzm⟩ | ⟨hx0, hx1, hzm, hzb⟩)
        · exact ⟨hx0, hx1, hza, le_trans hzm hzmb⟩
        · exact ⟨hx0, hx1, le_trans hzam hzm, hzb⟩
    have hDisjBoxes : Disjoint (interior (box3D R₀ z_a z_m)) (interior (box3D R₀ z_m z_b)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx1
      let δ : ℝ := r / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      let v : R3 := BraidClosure.mkR3 0 0 δ
      have hv_norm : ‖v‖ = δ := by
        have hsq : ‖v‖ ^ 2 = δ ^ 2 := by simpa [v] using hNormMkR3 0 0 δ
        have hnn : 0 ≤ ‖v‖ := norm_nonneg v
        nlinarith
      have hx_plus : x + v ∈ box3D R₀ z_a z_m := by
        apply interior_subset (hBall ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]
        dsimp only [δ]; linarith
      have hz1 : (x + v) 2 ≤ z_m := hx_plus.2.2.2
      have hz1' : x 2 + δ ≤ z_m := by simpa [v, hMk2] using hz1
      have hz2 : z_m ≤ x 2 := (interior_subset hx2).2.2.1
      linarith
    refine ⟨List.append_ne_nil_of_left_ne_nil hNe1 L₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hDets1 p hp1
      · exact hDets2 p hp2
    · rw [List.map_append, hBoxUnion]
      exact hAppendPart hP1_dom hP2_dom hDisjBoxes
    · rw [List.map_append, hBoxUnion]
      exact hAppendPart hP1_tgt hP2_tgt hDisjBoxes
    · intro p hp x hx
      rcases List.mem_append.mp hp with hp1 | hp2
      · have hx_box : x ∈ box3D R₀ z_a z_m := by
          rw [hP1_dom.2.2]; exact ⟨tetCell p.1, List.mem_map.mpr ⟨p, hp1, rfl⟩, hx⟩
        simp only [hx_box.2.2.2, ↓reduceIte]
        exact hEq1_dom p hp1 x hx
      · have hx_box : x ∈ box3D R₀ z_m z_b := by
          rw [hP2_dom.2.2]; exact ⟨tetCell p.1, List.mem_map.mpr ⟨p, hp2, rfl⟩, hx⟩
        by_cases hle : x 2 ≤ z_m
        · simp only [hle, ↓reduceIte]
          have hxm : x 2 = z_m := le_antisymm hle hx_box.2.2.1
          have hxy_sq : (x 0, x 1) ∈ closedSquare2 R₀ := ⟨hx_box.1, hx_box.2.1⟩
          have hx_lift : x = liftPt2D z_m (x 0, x 1) := by
            rw [← hxm]; exact (hLiftXY x).symm
          rw [hEq2_dom p hp2 x hx, hx_lift, (hGlue (x 0, x 1) hxy_sq).1]
        · simp only [hle, ↓reduceIte]
          exact hEq2_dom p hp2 x hx
    · intro p hp y hy
      rcases List.mem_append.mp hp with hp1 | hp2
      · have hy_box : y ∈ box3D R₀ z_a z_m := by
          rw [hP1_tgt.2.2]; exact ⟨tetCell p.2, List.mem_map.mpr ⟨p, hp1, rfl⟩, hy⟩
        simp only [hy_box.2.2.2, ↓reduceIte]
        exact hEq1_tgt p hp1 y hy
      · have hy_box : y ∈ box3D R₀ z_m z_b := by
          rw [hP2_tgt.2.2]; exact ⟨tetCell p.2, List.mem_map.mpr ⟨p, hp2, rfl⟩, hy⟩
        by_cases hle : y 2 ≤ z_m
        · simp only [hle, ↓reduceIte]
          have hym : y 2 = z_m := le_antisymm hle hy_box.2.2.1
          have hyx_sq : (y 0, y 1) ∈ closedSquare2 R₀ := ⟨hy_box.1, hy_box.2.1⟩
          have hy_lift : y = liftPt2D z_m (y 0, y 1) := by
            rw [← hym]; exact (hLiftXY y).symm
          rw [hEq2_tgt p hp2 y hy, hy_lift, (hGlue (y 0, y 1) hyx_sq).2]
        · simp only [hle, ↓reduceIte]
          exact hEq2_tgt p hp2 y hy
    · intro x hx hmax
      rw [hBoxUnion] at hx
      rcases hx with hx1 | hx2
      · simp only [hx1.2.2.2, ↓reduceIte]
        exact hRim1 x hx1 hmax
      · by_cases hle : x 2 ≤ z_m
        · simp only [hle, ↓reduceIte]
          have hx1' : x ∈ box3D R₀ z_a z_m := ⟨hx2.1, hx2.2.1, le_trans hzam hx2.2.2.1, hle⟩
          exact hRim1 x hx1' hmax
        · simp only [hle, ↓reduceIte]
          exact hRim2 x hx2 hmax

  let Φ_0_hi : R3 → R3 := fun x => if x 2 ≤ z_cut then Φ_low x else euce_cylSlabMap φ_cut x
  let Φ_0_hi_inv : R3 → R3 := fun y => if y 2 ≤ z_cut then Φ_low_inv y else euce_cylSlabMap φ_cut_inv y
  have hSlab_0_hi : IsSlabTetBijection R₀ z_0 z_hi (L_low ++ L_cyl) Φ_0_hi Φ_0_hi_inv := by
    refine hSlabConcat (le_of_lt hz_0_cut) (le_of_lt hz_cut_hi) hSlab_low hSlab_cyl ?_
    intro p hp
    exact ⟨(hEnds_low p hp).2.2.1, (hEnds_low p hp).2.2.2⟩

  let L_all := (L_low ++ L_cyl) ++ L_top
  let Φ_all : R3 → R3 := fun x =>
    if x 2 ≤ z_hi then Φ_0_hi x else euce_upperConeMap R₀ z_hi v_top φ_cut x
  let Φ_all_inv : R3 → R3 := fun y =>
    if y 2 ≤ z_hi then Φ_0_hi_inv y else euce_upperConeMap R₀ z_hi v_top φ_cut_inv y
  have hSlab_all : IsSlabTetBijection R₀ z_0 (v_top 2 + 1) L_all Φ_all Φ_all_inv := by
    refine hSlabConcat (le_of_lt (lt_trans hz_0_cut hz_cut_hi)) (le_of_lt hz_hi_top)
      hSlab_0_hi hSlab_top ?_
    intro p hp
    have hnot_le : ¬ z_hi ≤ z_cut := not_le_of_gt hz_cut_hi
    dsimp only [Φ_0_hi, Φ_0_hi_inv]
    simp only [hLift2, hnot_le, ↓reduceIte]
    exact ⟨(hSlice_top φ_cut p hp).symm, (hSlice_top φ_cut_inv p hp).symm⟩

  obtain ⟨hNe_all, hDets_all, hPart_all_dom, hPart_all_tgt, hEq_all_dom, hEq_all_tgt, hRim_all⟩ :=
    hSlab_all

  obtain ⟨Φ, Φ_inv, hPL, hΦ_cell, hΦinv_cell, hOut⟩ :=
    hBoxExt R₀ z_0 (v_top 2 + 1) L_all hR₀_pos (by linarith) hNe_all hDets_all
      hPart_all_dom hPart_all_tgt
      (fun p hp q hq x hxp hxq => (hEq_all_dom p hp x hxp).trans (hEq_all_dom q hq x hxq).symm)
      (fun p hp q hq y hyp hyq => (hEq_all_tgt p hp y hyp).trans (hEq_all_tgt q hq y hyq).symm)
      (by
        rintro p hp x ⟨hxp, hx_box, hx_not_open⟩
        rw [hEq_all_dom p hp x hxp]
        by_cases hlat : |x 0| = R₀ ∨ |x 1| = R₀
        · have hmax : max (|x 0|) (|x 1|) = R₀ := by
            refine le_antisymm (max_le hx_box.1 hx_box.2.1) ?_
            rcases hlat with h0 | h1
            · rw [h0]; exact le_max_left _ _
            · rw [h1]; exact le_max_right _ _
          exact (hRim_all x hx_box hmax).1
        · rcases not_or.mp hlat with ⟨hne0, hne1⟩
          have hx0_lt : |x 0| < R₀ := lt_of_le_of_ne hx_box.1 hne0
          have hx1_lt : |x 1| < R₀ := lt_of_le_of_ne hx_box.2.1 hne1
          have hxz_end : x 2 = z_0 ∨ x 2 = v_top 2 + 1 := by
            by_contra hne_z
            rcases not_or.mp hne_z with ⟨hnez0, hnezt⟩
            exact hx_not_open ⟨hx0_lt, hx1_lt,
              lt_of_le_of_ne hx_box.2.2.1 (Ne.symm hnez0),
              lt_of_le_of_ne hx_box.2.2.2 hnezt⟩
          rcases hxz_end with hxz0 | hxzt
          · have hle_hi : x 2 ≤ z_hi := by linarith
            have hle_cut : x 2 ≤ z_cut := by linarith
            dsimp only [Φ_all, Φ_0_hi]
            simp only [hle_hi, hle_cut, ↓reduceIte]
            have hx_lift : x = liftPt2D z_0 (x 0, x 1) := by
              rw [← hxz0]; exact (hLiftXY x).symm
            rw [hx_lift, (hEnds_low (x 0, x 1) ⟨hx_box.1, hx_box.2.1⟩).1]
          · have hnot_hi : ¬ x 2 ≤ z_hi := by linarith
            dsimp only [Φ_all]
            simp only [hnot_hi, ↓reduceIte]
            exact hLid_top x hx_box.1 hx_box.2.1 hxzt)

  have hΦ_eq_all : ∀ x ∈ box3D R₀ z_0 (v_top 2 + 1), Φ x = Φ_all x := by
    intro x hx
    have hx_mem : x ∈ {w : R3 | ∃ H ∈ L_all.map (fun p => tetCell p.1), w ∈ polyCellSet H} := by
      rwa [← hPart_all_dom.2.2]
    rcases hx_mem with ⟨_, hH, hxH⟩
    rcases List.mem_map.mp hH with ⟨p, hp, rfl⟩
    exact (hΦ_cell p hp hxH).trans (hEq_all_dom p hp x hxH)

  have hΦinv_eq_all : ∀ y ∈ box3D R₀ z_0 (v_top 2 + 1), Φ_inv y = Φ_all_inv y := by
    intro y hy
    have hy_mem : y ∈ {w : R3 | ∃ H ∈ L_all.map (fun p => tetCell p.2), w ∈ polyCellSet H} := by
      rwa [← hPart_all_tgt.2.2]
    rcases hy_mem with ⟨_, hH, hyH⟩
    rcases List.mem_map.mp hH with ⟨p, hp, rfl⟩
    exact (hΦinv_cell p hp hyH).trans (hEq_all_tgt p hp y hyH)

  refine ⟨Φ, Φ_inv, hPL, hOut, ?_, ?_⟩
  · intro x hx
    have hx_big : x ∈ box3D R₀ z_0 (v_top 2 + 1) :=
      ⟨hx.1, hx.2.1, hx.2.2.1, by linarith [hx.2.2.2]⟩
    have hle_hi : x 2 ≤ z_hi := by linarith [hx.2.2.2]
    rw [hΦ_eq_all x hx_big, hΦinv_eq_all x hx_big]
    dsimp only [Φ_all, Φ_all_inv, Φ_0_hi, Φ_0_hi_inv]
    simp only [hle_hi, hx.2.2.2, ↓reduceIte, and_self]
  · intro E hE
    have hEqCyl : ∀ y ∈ box3D R₀ z_cut z_hi, Φ y = euce_cylSlabMap φ_cut y := by
      intro y hy
      have hy_big : y ∈ box3D R₀ z_0 (v_top 2 + 1) :=
        ⟨hy.1, hy.2.1, by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩
      rw [hΦ_eq_all y hy_big]
      dsimp only [Φ_all, Φ_0_hi]
      simp only [hy.2.2.2, ↓reduceIte]
      by_cases hle : y 2 ≤ z_cut
      · simp only [hle, ↓reduceIte]
        have hyz : y 2 = z_cut := le_antisymm hle hy.2.2.1
        have hy_lift : y = liftPt2D z_cut (y 0, y 1) := by
          rw [← hyz]; exact (hLiftXY y).symm
        rw [hy_lift, (hEnds_low (y 0, y 1) ⟨hy.1, hy.2.1⟩).2.2.1]
        rfl
      · simp only [hle, ↓reduceIte]
    have hEqTop : Set.EqOn Φ (euce_upperConeMap R₀ z_hi v_top φ_cut)
        (box3D R₀ z_hi (v_top 2 + 1)) := by
      intro y hy
      have hy_big : y ∈ box3D R₀ z_0 (v_top 2 + 1) :=
        ⟨hy.1, hy.2.1, by linarith [hy.2.2.1], hy.2.2.2⟩
      rw [hΦ_eq_all y hy_big]
      dsimp only [Φ_all, Φ_0_hi]
      by_cases hle : y 2 ≤ z_hi
      · simp only [hle, ↓reduceIte]
        have hyz : y 2 = z_hi := le_antisymm hle hy.2.2.1
        have hnot_cut : ¬ y 2 ≤ z_cut := by linarith
        simp only [hnot_cut, ↓reduceIte]
        have hy_lift : y = liftPt2D z_hi (y 0, y 1) := by
          rw [← hyz]; exact (hLiftXY y).symm
        rw [hy_lift, hSlice_top φ_cut (y 0, y 1) ⟨hy.1, hy.2.1⟩]
        rfl
      · simp only [hle, ↓reduceIte]
    constructor
    · apply Set.Subset.antisymm
      · rintro w ⟨y, ⟨hy1, hy2, hyE⟩, rfl⟩
        have hy_sq : (y 0, y 1) ∈ closedSquare2 R₀ := hE hyE
        rw [hEqCyl y ⟨hy_sq.1, hy_sq.2, hy1, hy2⟩]
        exact ⟨hy1, hy2, Set.mem_image_of_mem φ_cut hyE⟩
      · rintro w ⟨hw1, hw2, ⟨p, hpE, hp_eq⟩⟩
        have hp_sq : p ∈ closedSquare2 R₀ := hE hpE
        let y := liftPt2D (w 2) p
        refine ⟨y, ⟨hw1, hw2, hpE⟩, ?_⟩
        rw [hEqCyl y ⟨hp_sq.1, hp_sq.2, hw1, hw2⟩]
        unfold euce_cylSlabMap
        dsimp only [y]
        rw [hLift0, hLift1, hLift2, hp_eq, hLiftXY w]
    · have hConeSub : coneSet3D v_top (liftPt2D z_hi '' E) ⊆ box3D R₀ z_hi (v_top 2 + 1) := by
        rintro y hy
        simp only [coneSet3D, Set.mem_iUnion] at hy
        rcases hy with ⟨_, ⟨p, hpE, rfl⟩, hy_seg⟩
        rw [segment_eq_image] at hy_seg
        rcases hy_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        have hp_sq : p ∈ closedSquare2 R₀ := hE hpE
        have hb_box : liftPt2D z_hi p ∈ box3D R₀ z_hi (v_top 2 + 1) :=
          ⟨hp_sq.1, hp_sq.2, le_rfl, le_of_lt hz_hi_top⟩
        simpa using hBoxBary4 hv_in_box hb_box hb_box hb_box
          (by linarith) hθ0 le_rfl le_rfl (by ring)
      rw [(hEqTop.mono hConeSub).image_eq, hCone_top E hE]


theorem intermediate_vertex_box_cone_hybrid_sweep_step (hPL_comp : ∀ (Φ₁ Φ₁_inv Φ₂ Φ₂_inv : R3 → R3),
      IsGlobalPLHomeoR3 Φ₁ Φ₁_inv →
      IsGlobalPLHomeoR3 Φ₂ Φ₂_inv →
      IsGlobalPLHomeoR3 (Φ₂ ∘ Φ₁) (Φ₁_inv ∘ Φ₂_inv))
    (hBoxExt : BoxTetExtensionSpec)
    (hPoly2D : RelPolyHomeo2DSpec)
    (S : Set R3) (R₀ : ℝ) (v_k v_top : R3) (ε z_hi : ℝ) (Q_lo Q_hi : List (ℝ × ℝ))
    (hSlabStep : ∀ (a b : ℝ) (P_a P_b : List (ℝ × ℝ)),
      ValidSlabPolygonFlow S R₀ a b P_a P_b →
      b ≤ z_hi →
      ∃ Φ Φ_inv : R3 → R3,
        IsGlobalPLHomeoR3 Φ Φ_inv ∧
        Φ '' hybridSweepSurf S P_b b z_hi v_top = hybridSweepSurf S P_a a z_hi v_top)
    (hCone : ValidVertexBoxCone S R₀ v_k ε Q_lo Q_hi)
    (hz_cone : v_k 2 + ε ≤ z_hi)
    (hz_top : z_hi < v_top 2)
    (hv_x : |v_top 0| < R₀ / 2)
    (hv_y : |v_top 1| < R₀ / 2) :
    ∃ Φ Φ_inv : R3 → R3,
      IsGlobalPLHomeoR3 Φ Φ_inv ∧
      Φ '' hybridSweepSurf S Q_hi (v_k 2 + ε) z_hi v_top =
        hybridSweepSurf S Q_lo (v_k 2 - ε) z_hi v_top :=
by
  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hLift0 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 0 = p.1 := fun _ _ => rfl
  have hLift1 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 1 = p.2 := fun _ _ => rfl
  have hLift2 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 2 = z := fun _ _ => rfl
  have hLiftXY : ∀ x : R3, liftPt2D (x 2) (x 0, x 1) = x := by
    intro x
    ext i
    fin_cases i <;> simp [liftPt2D, BraidClosure.mkR3]
  have hNormMkR3 : ∀ a b c : ℝ, ‖BraidClosure.mkR3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    intro a b c
    have hsq : ‖BraidClosure.mkR3 a b c‖ ^ 2 =
        ∑ i : Fin 3, ‖(BraidClosure.mkR3 a b c).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (BraidClosure.mkR3 a b c)
    rw [Fin.sum_univ_three] at hsq
    simpa [BraidClosure.mkR3, Real.norm_eq_abs, sq_abs, add_assoc] using hsq
  have hInnerExpand : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring

  have hCrossTriple : ∀ u₁ u₂ u₃ : R3,
      inner ℝ (crossR3 u₂ u₃) u₁ = det3Vec u₁ u₂ u₃ ∧
      inner ℝ (crossR3 u₂ u₃) u₂ = 0 ∧
      inner ℝ (crossR3 u₂ u₃) u₃ = 0 ∧
      inner ℝ (crossR3 u₃ u₁) u₁ = 0 ∧
      inner ℝ (crossR3 u₃ u₁) u₂ = det3Vec u₁ u₂ u₃ ∧
      inner ℝ (crossR3 u₃ u₁) u₃ = 0 ∧
      inner ℝ (crossR3 u₁ u₂) u₁ = 0 ∧
      inner ℝ (crossR3 u₁ u₂) u₂ = 0 ∧
      inner ℝ (crossR3 u₁ u₂) u₃ = det3Vec u₁ u₂ u₃ := by
    intro u₁ u₂ u₃
    simp only [hInnerExpand, crossR3, det3Vec, hMkR3_0, hMkR3_1, hMkR3_2]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

  have hCramer : ∀ (u₁ u₂ u₃ w : R3),
      det3Vec u₁ u₂ u₃ • w =
        inner ℝ (crossR3 u₂ u₃) w • u₁ +
        inner ℝ (crossR3 u₃ u₁) w • u₂ +
        inner ℝ (crossR3 u₁ u₂) w • u₃ := by
    intro u₁ u₂ u₃ w
    ext i
    fin_cases i <;>
      simp [hInnerExpand, crossR3, det3Vec, BraidClosure.mkR3] <;>
      ring

  have hTetLP : ∀ (T S : Tet3) (w : R3),
      tetLinearPart T S w =
        (inner ℝ (tetNormal1 T) w / tetDet T) • (S.2.1 - S.1) +
        (inner ℝ (tetNormal2 T) w / tetDet T) • (S.2.2.1 - S.1) +
        (inner ℝ (tetNormal3 T) w / tetDet T) • (S.2.2.2 - S.1) :=
    fun _ _ _ => rfl

  have hTetEval : ∀ (T S : Tet3) (x : R3),
      tetAffineMap T S x - S.1 = tetLinearPart T S (x - T.1) := by
    intro T S x
    change (tetLinearPart T S x + (S.1 - tetLinearPart T S T.1)) - S.1 =
      tetLinearPart T S (x - T.1)
    rw [map_sub]
    abel

  have hTetNormalEval : ∀ (T S : Tet3) (x : R3),
      inner ℝ (tetNormal1 S) (tetAffineMap T S x - S.1) =
        (inner ℝ (tetNormal1 T) (x - T.1) / tetDet T) * tetDet S ∧
      inner ℝ (tetNormal2 S) (tetAffineMap T S x - S.1) =
        (inner ℝ (tetNormal2 T) (x - T.1) / tetDet T) * tetDet S ∧
      inner ℝ (tetNormal3 S) (tetAffineMap T S x - S.1) =
        (inner ℝ (tetNormal3 T) (x - T.1) / tetDet T) * tetDet S := by
    intro T S x
    rw [hTetEval, hTetLP]
    obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ :=
      hCrossTriple (S.2.1 - S.1) (S.2.2.1 - S.1) (S.2.2.2 - S.1)
    dsimp only [tetNormal1, tetNormal2, tetNormal3, tetDet]
    simp only [inner_add_right, inner_smul_right,
      h11, h12, h13, h21, h22, h23, h31, h32, h33]
    exact ⟨by ring, by ring, by ring⟩

  have hTetSelfId : ∀ (T : Tet3) (w : R3), 0 < tetDet T → tetLinearPart T T w = w := by
    intro T w hDet
    have hne : tetDet T ≠ 0 := ne_of_gt hDet
    have hc := hCramer (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) w
    change tetDet T • w =
      inner ℝ (tetNormal1 T) w • (T.2.1 - T.1) +
      inner ℝ (tetNormal2 T) w • (T.2.2.1 - T.1) +
      inner ℝ (tetNormal3 T) w • (T.2.2.2 - T.1) at hc
    have hc' := congrArg (fun v : R3 => (tetDet T)⁻¹ • v) hc
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul] at hc'
    rw [hTetLP]
    simpa only [div_eq_inv_mul] using hc'.symm

  have hTetLeftInv : ∀ (T S : Tet3) (x : R3),
      0 < tetDet T → 0 < tetDet S → tetAffineMap S T (tetAffineMap T S x) = x := by
    intro T S x hDT hDS
    have hneS : tetDet S ≠ 0 := ne_of_gt hDS
    obtain ⟨hn1, hn2, hn3⟩ := hTetNormalEval T S x
    have h1 : inner ℝ (tetNormal1 S) (tetAffineMap T S x - S.1) / tetDet S =
        inner ℝ (tetNormal1 T) (x - T.1) / tetDet T := by
      rw [hn1, mul_div_cancel_right₀ _ hneS]
    have h2 : inner ℝ (tetNormal2 S) (tetAffineMap T S x - S.1) / tetDet S =
        inner ℝ (tetNormal2 T) (x - T.1) / tetDet T := by
      rw [hn2, mul_div_cancel_right₀ _ hneS]
    have h3 : inner ℝ (tetNormal3 S) (tetAffineMap T S x - S.1) / tetDet S =
        inner ℝ (tetNormal3 T) (x - T.1) / tetDet T := by
      rw [hn3, mul_div_cancel_right₀ _ hneS]
    have hLinEq : tetLinearPart S T (tetAffineMap T S x - S.1) = tetLinearPart T T (x - T.1) := by
      rw [hTetLP, hTetLP, h1, h2, h3]
    have hEv := hTetEval S T (tetAffineMap T S x)
    rw [hLinEq, hTetSelfId T (x - T.1) hDT] at hEv
    calc tetAffineMap S T (tetAffineMap T S x)
        = T.1 + (tetAffineMap S T (tetAffineMap T S x) - T.1) := by abel
      _ = T.1 + (x - T.1) := by rw [hEv]
      _ = x := by abel

  have hTetMapsCell : ∀ (T S : Tet3) (x : R3),
      0 < tetDet T → 0 < tetDet S →
      x ∈ polyCellSet (tetCell T) →
      tetAffineMap T S x ∈ polyCellSet (tetCell S) := by
    intro T S x hDT hDS hx
    obtain ⟨hn1, hn2, hn3⟩ := hTetNormalEval T S x
    have hx1 : inner ℝ (-tetNormal1 T) x ≤ inner ℝ (-tetNormal1 T) T.1 :=
      hx (-tetNormal1 T, inner ℝ (-tetNormal1 T) T.1) (by simp [tetCell])
    have hx2 : inner ℝ (-tetNormal2 T) x ≤ inner ℝ (-tetNormal2 T) T.1 :=
      hx (-tetNormal2 T, inner ℝ (-tetNormal2 T) T.1) (by simp [tetCell])
    have hx3 : inner ℝ (-tetNormal3 T) x ≤ inner ℝ (-tetNormal3 T) T.1 :=
      hx (-tetNormal3 T, inner ℝ (-tetNormal3 T) T.1) (by simp [tetCell])
    have hx0 : inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T :=
      hx (tetNormal0 T, inner ℝ (tetNormal0 T) T.1 + tetDet T) (by simp [tetCell])
    rw [inner_neg_left, inner_neg_left] at hx1 hx2 hx3
    have hb1 : 0 ≤ inner ℝ (tetNormal1 T) (x - T.1) := by
      rw [inner_sub_right]; linarith
    have hb2 : 0 ≤ inner ℝ (tetNormal2 T) (x - T.1) := by
      rw [inner_sub_right]; linarith
    have hb3 : 0 ≤ inner ℝ (tetNormal3 T) (x - T.1) := by
      rw [inner_sub_right]; linarith
    have hb0 : inner ℝ (tetNormal0 T) (x - T.1) ≤ tetDet T := by
      rw [inner_sub_right]; linarith
    have hb0_sum : inner ℝ (tetNormal1 T) (x - T.1) +
        inner ℝ (tetNormal2 T) (x - T.1) +
        inner ℝ (tetNormal3 T) (x - T.1) ≤ tetDet T := by
      simpa only [tetNormal0, inner_add_left] using hb0
    intro p hp
    simp only [tetCell, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · dsimp only
      rw [inner_neg_left, inner_neg_left]
      have hge : 0 ≤ inner ℝ (tetNormal1 S) (tetAffineMap T S x - S.1) := by
        rw [hn1]; exact mul_nonneg (div_nonneg hb1 (le_of_lt hDT)) (le_of_lt hDS)
      rw [inner_sub_right] at hge; linarith
    · dsimp only
      rw [inner_neg_left, inner_neg_left]
      have hge : 0 ≤ inner ℝ (tetNormal2 S) (tetAffineMap T S x - S.1) := by
        rw [hn2]; exact mul_nonneg (div_nonneg hb2 (le_of_lt hDT)) (le_of_lt hDS)
      rw [inner_sub_right] at hge; linarith
    · dsimp only
      rw [inner_neg_left, inner_neg_left]
      have hge : 0 ≤ inner ℝ (tetNormal3 S) (tetAffineMap T S x - S.1) := by
        rw [hn3]; exact mul_nonneg (div_nonneg hb3 (le_of_lt hDT)) (le_of_lt hDS)
      rw [inner_sub_right] at hge; linarith
    · dsimp only
      have hle : inner ℝ (tetNormal0 S) (tetAffineMap T S x - S.1) ≤ tetDet S := by
        dsimp only [tetNormal0]
        rw [inner_add_left, inner_add_left, hn1, hn2, hn3]
        have hmul := mul_le_mul_of_nonneg_right
          ((div_le_one hDT).mpr hb0_sum) (le_of_lt hDS)
        have hring : (inner ℝ (tetNormal1 T) (x - T.1) / tetDet T) * tetDet S +
            (inner ℝ (tetNormal2 T) (x - T.1) / tetDet T) * tetDet S +
            (inner ℝ (tetNormal3 T) (x - T.1) / tetDet T) * tetDet S =
            ((inner ℝ (tetNormal1 T) (x - T.1) + inner ℝ (tetNormal2 T) (x - T.1) +
              inner ℝ (tetNormal3 T) (x - T.1)) / tetDet T) * tetDet S := by ring
        linarith
      rw [inner_sub_right] at hle; linarith

  have hSlabMapsAndInv : ∀ {z_a z_b : ℝ} {L : List (Tet3 × Tet3)} {Φ_ref Φ_ref_inv : R3 → R3},
      IsSlabTetBijection R₀ z_a z_b L Φ_ref Φ_ref_inv →
      ∀ x ∈ box3D R₀ z_a z_b, Φ_ref x ∈ box3D R₀ z_a z_b ∧ Φ_ref_inv (Φ_ref x) = x := by
    intro z_a z_b L Φ_ref Φ_ref_inv hSlab x hx
    obtain ⟨_, hDets, hPart1, hPart2, hEq1, hEq2, _⟩ := hSlab
    have hx_mem : x ∈ {w : R3 | ∃ H ∈ L.map (fun p => tetCell p.1), w ∈ polyCellSet H} := by
      rwa [← hPart1.2.2]
    rcases hx_mem with ⟨_, hH, hxH⟩
    rcases List.mem_map.mp hH with ⟨p, hp, rfl⟩
    obtain ⟨hD1, hD2⟩ := hDets p hp
    have hyH : tetAffineMap p.1 p.2 x ∈ polyCellSet (tetCell p.2) :=
      hTetMapsCell p.1 p.2 x hD1 hD2 hxH
    have hΦx : Φ_ref x = tetAffineMap p.1 p.2 x := (hEq1 p hp x hxH).symm
    have hy_box : Φ_ref x ∈ box3D R₀ z_a z_b := by
      rw [hΦx, hPart2.2.2]
      exact ⟨tetCell p.2, List.mem_map.mpr ⟨p, hp, rfl⟩, hyH⟩
    have hinv : Φ_ref_inv (Φ_ref x) = x := by
      rw [hΦx, ← hEq2 p hp (tetAffineMap p.1 p.2 x) hyH]
      exact hTetLeftInv p.1 p.2 x hD1 hD2
    exact ⟨hy_box, hinv⟩

  have hSlabSwap : ∀ {z_a z_b : ℝ} {L : List (Tet3 × Tet3)} {Φ_ref Φ_ref_inv : R3 → R3},
      IsSlabTetBijection R₀ z_a z_b L Φ_ref Φ_ref_inv →
      IsSlabTetBijection R₀ z_a z_b (L.map Prod.swap) Φ_ref_inv Φ_ref := by
    intro z_a z_b L Φ_ref Φ_ref_inv ⟨hNe, hDets, hPart1, hPart2, hEq1, hEq2, hRim⟩
    have hNeSwap : L.map Prod.swap ≠ [] := by
      cases L with
      | nil => exact absurd rfl hNe
      | cons _ _ => simp
    refine ⟨hNeSwap, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact ⟨(hDets p hp).2, (hDets p hp).1⟩
    · simpa only [List.map_map, Function.comp_def, Prod.fst_swap] using hPart2
    · simpa only [List.map_map, Function.comp_def, Prod.snd_swap] using hPart1
    · intro q hq y hy
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact hEq2 p hp y hy
    · intro q hq x hx
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact hEq1 p hp x hx
    · intro x hx hmax
      exact ⟨(hRim x hx hmax).2, (hRim x hx hmax).1⟩

  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ →
      IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := by
      intro H hH x hx; rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := by
      intro H hH x hx; rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        refine hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ?_
        intro h; exact hij (Fin.ext (Fin.mk.inj h))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hDisjInt.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
          (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact hDisjInt.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
          (interior_mono (hSub₁ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        have hi_len : i.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using i.isLt
        have hj_len : j.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using j.isLt
        have hi2 : i.val - L₁.length < L₂.length := by omega
        have hj2 : j.val - L₁.length < L₂.length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
        intro h
        have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    · ext x
      simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  have hSlabConcat : ∀ {z_a z_m z_b : ℝ} {L₁ L₂ : List (Tet3 × Tet3)}
      {Φ₁ Φ₁_inv Φ₂ Φ₂_inv : R3 → R3},
      z_a ≤ z_m → z_m ≤ z_b →
      IsSlabTetBijection R₀ z_a z_m L₁ Φ₁ Φ₁_inv →
      IsSlabTetBijection R₀ z_m z_b L₂ Φ₂ Φ₂_inv →
      (∀ p ∈ closedSquare2 R₀,
        Φ₁ (liftPt2D z_m p) = Φ₂ (liftPt2D z_m p) ∧
        Φ₁_inv (liftPt2D z_m p) = Φ₂_inv (liftPt2D z_m p)) →
      IsSlabTetBijection R₀ z_a z_b (L₁ ++ L₂)
        (fun x => if x 2 ≤ z_m then Φ₁ x else Φ₂ x)
        (fun y => if y 2 ≤ z_m then Φ₁_inv y else Φ₂_inv y) := by
    intro z_a z_m z_b L₁ L₂ Φ₁ Φ₁_inv Φ₂ Φ₂_inv hzam hzmb
      ⟨hNe1, hDets1, hP1_dom, hP1_tgt, hEq1_dom, hEq1_tgt, hRim1⟩
      ⟨_, hDets2, hP2_dom, hP2_tgt, hEq2_dom, hEq2_tgt, hRim2⟩ hGlue
    have hBoxUnion : box3D R₀ z_a z_b = box3D R₀ z_a z_m ∪ box3D R₀ z_m z_b := by
      ext x
      simp only [box3D, Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro ⟨hx0, hx1, hza, hzb⟩
        rcases le_total (x 2) z_m with hle | hge
        · exact Or.inl ⟨hx0, hx1, hza, hle⟩
        · exact Or.inr ⟨hx0, hx1, hge, hzb⟩
      · rintro (⟨hx0, hx1, hza, hzm⟩ | ⟨hx0, hx1, hzm, hzb⟩)
        · exact ⟨hx0, hx1, hza, le_trans hzm hzmb⟩
        · exact ⟨hx0, hx1, le_trans hzam hzm, hzb⟩
    have hDisjBoxes : Disjoint (interior (box3D R₀ z_a z_m)) (interior (box3D R₀ z_m z_b)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx1
      let δ : ℝ := r / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      let v : R3 := BraidClosure.mkR3 0 0 δ
      have hv_norm : ‖v‖ = δ := by
        have hsq : ‖v‖ ^ 2 = δ ^ 2 := by simpa [v] using hNormMkR3 0 0 δ
        have hnn : 0 ≤ ‖v‖ := norm_nonneg v
        nlinarith
      have hx_plus : x + v ∈ box3D R₀ z_a z_m := by
        apply interior_subset (hBall ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]
        dsimp only [δ]; linarith
      have hz1 : (x + v) 2 ≤ z_m := hx_plus.2.2.2
      have hz1' : x 2 + δ ≤ z_m := by simpa [v, hMkR3_2] using hz1
      have hz2 : z_m ≤ x 2 := (interior_subset hx2).2.2.1
      linarith
    refine ⟨List.append_ne_nil_of_left_ne_nil hNe1 L₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hDets1 p hp1
      · exact hDets2 p hp2
    · rw [List.map_append, hBoxUnion]
      exact hAppendPart hP1_dom hP2_dom hDisjBoxes
    · rw [List.map_append, hBoxUnion]
      exact hAppendPart hP1_tgt hP2_tgt hDisjBoxes
    · intro p hp x hx
      rcases List.mem_append.mp hp with hp1 | hp2
      · have hx_box : x ∈ box3D R₀ z_a z_m := by
          rw [hP1_dom.2.2]; exact ⟨tetCell p.1, List.mem_map.mpr ⟨p, hp1, rfl⟩, hx⟩
        simp only [hx_box.2.2.2, ↓reduceIte]
        exact hEq1_dom p hp1 x hx
      · have hx_box : x ∈ box3D R₀ z_m z_b := by
          rw [hP2_dom.2.2]; exact ⟨tetCell p.1, List.mem_map.mpr ⟨p, hp2, rfl⟩, hx⟩
        by_cases hle : x 2 ≤ z_m
        · simp only [hle, ↓reduceIte]
          have hxm : x 2 = z_m := le_antisymm hle hx_box.2.2.1
          have hxy_sq : (x 0, x 1) ∈ closedSquare2 R₀ := ⟨hx_box.1, hx_box.2.1⟩
          have hx_lift : x = liftPt2D z_m (x 0, x 1) := by
            rw [← hxm]; exact (hLiftXY x).symm
          rw [hEq2_dom p hp2 x hx, hx_lift, (hGlue (x 0, x 1) hxy_sq).1]
        · simp only [hle, ↓reduceIte]
          exact hEq2_dom p hp2 x hx
    · intro p hp y hy
      rcases List.mem_append.mp hp with hp1 | hp2
      · have hy_box : y ∈ box3D R₀ z_a z_m := by
          rw [hP1_tgt.2.2]; exact ⟨tetCell p.2, List.mem_map.mpr ⟨p, hp1, rfl⟩, hy⟩
        simp only [hy_box.2.2.2, ↓reduceIte]
        exact hEq1_tgt p hp1 y hy
      · have hy_box : y ∈ box3D R₀ z_m z_b := by
          rw [hP2_tgt.2.2]; exact ⟨tetCell p.2, List.mem_map.mpr ⟨p, hp2, rfl⟩, hy⟩
        by_cases hle : y 2 ≤ z_m
        · simp only [hle, ↓reduceIte]
          have hym : y 2 = z_m := le_antisymm hle hy_box.2.2.1
          have hyx_sq : (y 0, y 1) ∈ closedSquare2 R₀ := ⟨hy_box.1, hy_box.2.1⟩
          have hy_lift : y = liftPt2D z_m (y 0, y 1) := by
            rw [← hym]; exact (hLiftXY y).symm
          rw [hEq2_tgt p hp2 y hy, hy_lift, (hGlue (y 0, y 1) hyx_sq).2]
        · simp only [hle, ↓reduceIte]
          exact hEq2_tgt p hp2 y hy
    · intro x hx hmax
      rw [hBoxUnion] at hx
      rcases hx with hx1 | hx2
      · simp only [hx1.2.2.2, ↓reduceIte]
        exact hRim1 x hx1 hmax
      · by_cases hle : x 2 ≤ z_m
        · simp only [hle, ↓reduceIte]
          have hxm : x 2 = z_m := le_antisymm hle hx2.2.2.1
          have hx1' : x ∈ box3D R₀ z_a z_m := ⟨hx2.1, hx2.2.1, by linarith, hle⟩
          exact hRim1 x hx1' hmax
        · simp only [hle, ↓reduceIte]
          exact hRim2 x hx2 hmax

  have hDropLastEdges : ∀ (γ β Q : List (ℝ × ℝ))
      (hγ2 : 2 ≤ γ.length) (hβ3 : 3 ≤ β.length)
      (hγ0 : 0 < γ.length) (hγL : γ.length - 1 < γ.length)
      (hβ0 : 0 < β.length) (hβL : β.length - 1 < β.length),
      β[0]'hβ0 = γ[γ.length - 1]'hγL →
      β[β.length - 1]'hβL = γ[0]'hγ0 →
      Q = γ.dropLast ++ β.dropLast →
      polyEdgeSet2D Q = polyChainSet2D γ ∪ polyChainSet2D β := by
    intro γ β Q hγ2 hβ3 hγ0 hγL hβ0 hβL hβ0_eq hβL_eq hQ_eq
    subst hQ_eq
    have hLenDL_γ : γ.dropLast.length = γ.length - 1 := List.length_dropLast
    have hLenDL_β : β.dropLast.length = β.length - 1 := List.length_dropLast
    have hLenApp : (γ.dropLast ++ β.dropLast).length = (γ.length - 1) + (β.length - 1) := by
      rw [List.length_append, hLenDL_γ, hLenDL_β]
    have hPosApp : 0 < (γ.dropLast ++ β.dropLast).length := by omega
    have hSegAtLeft : ∀ (i : ℕ) (hi : i < γ.length - 1),
        let hi_app : i < (γ.dropLast ++ β.dropLast).length := by omega
        let hi1_mod : (i + 1) % (γ.dropLast ++ β.dropLast).length <
            (γ.dropLast ++ β.dropLast).length := Nat.mod_lt _ hPosApp
        (γ.dropLast ++ β.dropLast)[i]'hi_app = γ[i]'(by omega) ∧
        (γ.dropLast ++ β.dropLast)[(i + 1) % (γ.dropLast ++ β.dropLast).length]'hi1_mod =
          γ[i + 1]'(by omega) := by
      intro i hi
      have hi_dl : i < γ.dropLast.length := by omega
      have h1 : (γ.dropLast ++ β.dropLast)[i]'(by omega) = γ[i]'(by omega) := by
        rw [List.getElem_append_left hi_dl, List.getElem_dropLast hi_dl]
      have hmod : (i + 1) % (γ.dropLast ++ β.dropLast).length = i + 1 :=
        Nat.mod_eq_of_lt (by omega)
      refine ⟨h1, ?_⟩
      have hcongr : (γ.dropLast ++ β.dropLast)[(i + 1) % (γ.dropLast ++ β.dropLast).length]'(Nat.mod_lt _ hPosApp) =
          (γ.dropLast ++ β.dropLast)[i + 1]'(by omega) := by
        congr 1
      rw [hcongr]
      by_cases hi1 : i + 1 < γ.dropLast.length
      · rw [List.getElem_append_left hi1, List.getElem_dropLast hi1]
      · have hi1_eq : i + 1 = γ.dropLast.length := by omega
        rw [List.getElem_append_right (by omega)]
        have hsub0 : i + 1 - γ.dropLast.length = 0 := by omega
        have hb0_dl : 0 < β.dropLast.length := by omega
        have hcongr2 : β.dropLast[i + 1 - γ.dropLast.length]'(by omega) = β.dropLast[0]'hb0_dl := by
          congr 1
        rw [hcongr2, List.getElem_dropLast hb0_dl, hβ0_eq]
        congr 1; omega
    have hSegAtRight : ∀ (j : ℕ) (hj : j < β.length - 1),
        let r := (γ.length - 1) + j
        let hr_app : r < (γ.dropLast ++ β.dropLast).length := by omega
        let hr1_mod : (r + 1) % (γ.dropLast ++ β.dropLast).length <
            (γ.dropLast ++ β.dropLast).length := Nat.mod_lt _ hPosApp
        (γ.dropLast ++ β.dropLast)[r]'hr_app = β[j]'(by omega) ∧
        (γ.dropLast ++ β.dropLast)[(r + 1) % (γ.dropLast ++ β.dropLast).length]'hr1_mod =
          β[j + 1]'(by omega) := by
      intro j hj
      dsimp only
      have hj_dl : j < β.dropLast.length := by omega
      have h1 : (γ.dropLast ++ β.dropLast)[(γ.length - 1) + j]'(by omega) = β[j]'(by omega) := by
        rw [List.getElem_append_right (by omega)]
        have hcongr : β.dropLast[(γ.length - 1) + j - γ.dropLast.length]'(by omega) =
            β.dropLast[j]'hj_dl := by congr 1; omega
        rw [hcongr, List.getElem_dropLast hj_dl]
      refine ⟨h1, ?_⟩
      by_cases hj1 : j + 1 < β.length - 1
      · have hmod : ((γ.length - 1) + j + 1) % (γ.dropLast ++ β.dropLast).length =
            (γ.length - 1) + (j + 1) := by
          have hlt : (γ.length - 1) + j + 1 < (γ.dropLast ++ β.dropLast).length := by omega
          rw [Nat.mod_eq_of_lt hlt]; omega
        have hcongr : (γ.dropLast ++ β.dropLast)[((γ.length - 1) + j + 1) % (γ.dropLast ++ β.dropLast).length]'(Nat.mod_lt _ hPosApp) =
            (γ.dropLast ++ β.dropLast)[(γ.length - 1) + (j + 1)]'(by omega) := by
          congr 1
        rw [hcongr, List.getElem_append_right (by omega)]
        have hj1_dl : j + 1 < β.dropLast.length := by omega
        have hcongr2 : β.dropLast[(γ.length - 1) + (j + 1) - γ.dropLast.length]'(by omega) =
            β.dropLast[j + 1]'hj1_dl := by congr 1; omega
        rw [hcongr2, List.getElem_dropLast hj1_dl]
      · have hj1_eq : j + 1 = β.length - 1 := by omega
        have hsum_eq : (γ.length - 1) + j + 1 = (γ.dropLast ++ β.dropLast).length := by omega
        have hmod0 : ((γ.length - 1) + j + 1) % (γ.dropLast ++ β.dropLast).length = 0 := by
          rw [hsum_eq, Nat.mod_self]
        have h0_dl : 0 < γ.dropLast.length := by omega
        have hcongr : (γ.dropLast ++ β.dropLast)[((γ.length - 1) + j + 1) % (γ.dropLast ++ β.dropLast).length]'(Nat.mod_lt _ hPosApp) =
            (γ.dropLast ++ β.dropLast)[0]'hPosApp := by
          congr 1
        rw [hcongr, List.getElem_append_left h0_dl, List.getElem_dropLast h0_dl, ← hβL_eq]
        congr 1; omega
    ext p
    simp only [polyEdgeSet2D, polyChainSet2D, Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨r, hp⟩
      by_cases hr : r.val < γ.length - 1
      · left
        obtain ⟨heq1, heq2⟩ := hSegAtLeft r.val hr
        refine ⟨⟨r.val, hr⟩, ?_⟩
        dsimp only at heq1 heq2 ⊢
        rwa [← heq1, ← heq2]
      · right
        have hj : r.val - (γ.length - 1) < β.length - 1 := by omega
        obtain ⟨heq1, heq2⟩ := hSegAtRight (r.val - (γ.length - 1)) hj
        refine ⟨⟨r.val - (γ.length - 1), hj⟩, ?_⟩
        dsimp only at heq1 heq2 ⊢
        have hr_eq : (γ.length - 1) + (r.val - (γ.length - 1)) = r.val := by omega
        have hc1 : (γ.dropLast ++ β.dropLast)[(γ.length - 1) + (r.val - (γ.length - 1))]'(by omega) =
            (γ.dropLast ++ β.dropLast)[r.val]'r.isLt := by congr 1
        have hc2 : (γ.dropLast ++ β.dropLast)[((γ.length - 1) + (r.val - (γ.length - 1)) + 1) % (γ.dropLast ++ β.dropLast).length]'(Nat.mod_lt _ hPosApp) =
            (γ.dropLast ++ β.dropLast)[(r.val + 1) % (γ.dropLast ++ β.dropLast).length]'(Nat.mod_lt _ hPosApp) := by
          congr 1; rw [hr_eq]
        rw [hc1] at heq1
        rw [hc2] at heq2
        rwa [← heq1, ← heq2]
    · rintro (⟨i, hp⟩ | ⟨j, hp⟩)
      · obtain ⟨heq1, heq2⟩ := hSegAtLeft i.val i.isLt
        refine ⟨⟨i.val, by omega⟩, ?_⟩
        dsimp only at heq1 heq2 ⊢
        rwa [heq1, heq2]
      · obtain ⟨heq1, heq2⟩ := hSegAtRight j.val j.isLt
        refine ⟨⟨(γ.length - 1) + j.val, by omega⟩, ?_⟩
        dsimp only at heq1 heq2 ⊢
        rwa [heq1, heq2]

  
  obtain ⟨hR₀, hε, _, _, d_k, ρ_d, ρ_n, β_lo, β_hi,
      hd_unit, hρ_d, hρ_n, hB_sub, hβ_len, hβ_eq, hβ_par,
      ⟨γ_lo₀, γ_hi₀, hSlice₀⟩, hSubFlow, hβ_flow⟩ := hCone
  let c_k : ℝ × ℝ := (v_k 0, v_k 1)
  let n_k : ℝ × ℝ := (-d_k.2, d_k.1)
  let B_k : Set (ℝ × ℝ) := rotRect2D c_k d_k n_k ρ_d ρ_n
  let B_k_open : Set (ℝ × ℝ) := openRotRect2D c_k d_k n_k ρ_d ρ_n
  let Ω_k : Set (ℝ × ℝ) := closedSquare2 R₀ \ B_k_open

  have hLerpLen : ∀ θ : ℝ, (lerpChain2D β_lo β_hi θ).length = β_lo.length := by
    intro θ
    dsimp only [lerpChain2D]
    rw [List.length_zipWith, hβ_eq, min_self]
  have hLerpGet : ∀ (θ : ℝ) (i : ℕ) (hi_lerp : i < (lerpChain2D β_lo β_hi θ).length)
      (hi_lo : i < β_lo.length) (hi_hi : i < β_hi.length),
      (lerpChain2D β_lo β_hi θ)[i]'hi_lerp = (1 - θ) • (β_lo[i]'hi_lo) + θ • (β_hi[i]'hi_hi) := by
    intro θ i hi_lerp _ _
    dsimp only [lerpChain2D] at hi_lerp ⊢
    rw [List.getElem_zipWith]

  have hβ_ends : ∀ (hblo0 : 0 < β_lo.length) (hbloL : β_lo.length - 1 < β_lo.length)
      (hbhi0 : 0 < β_hi.length) (hbhiL : β_hi.length - 1 < β_hi.length),
      ((β_lo[0]'hblo0).1 - c_k.1) * d_k.1 + ((β_lo[0]'hblo0).2 - c_k.2) * d_k.2 = ρ_d ∧
      |((β_lo[0]'hblo0).1 - c_k.1) * n_k.1 + ((β_lo[0]'hblo0).2 - c_k.2) * n_k.2| < ρ_n ∧
      ((β_hi[0]'hbhi0).1 - c_k.1) * d_k.1 + ((β_hi[0]'hbhi0).2 - c_k.2) * d_k.2 = ρ_d ∧
      |((β_hi[0]'hbhi0).1 - c_k.1) * n_k.1 + ((β_hi[0]'hbhi0).2 - c_k.2) * n_k.2| < ρ_n ∧
      ((β_lo[β_lo.length - 1]'hbloL).1 - c_k.1) * d_k.1 +
        ((β_lo[β_lo.length - 1]'hbloL).2 - c_k.2) * d_k.2 = -ρ_d ∧
      |((β_lo[β_lo.length - 1]'hbloL).1 - c_k.1) * n_k.1 +
        ((β_lo[β_lo.length - 1]'hbloL).2 - c_k.2) * n_k.2| < ρ_n ∧
      ((β_hi[β_hi.length - 1]'hbhiL).1 - c_k.1) * d_k.1 +
        ((β_hi[β_hi.length - 1]'hbhiL).2 - c_k.2) * d_k.2 = -ρ_d ∧
      |((β_hi[β_hi.length - 1]'hbhiL).1 - c_k.1) * n_k.1 +
        ((β_hi[β_hi.length - 1]'hbhiL).2 - c_k.2) * n_k.2| < ρ_n := by
    intro hblo0 hbloL hbhi0 hbhiL
    obtain ⟨_, _, hγlo₀_2, hγhi₀_2, hSl₀⟩ := hSlice₀
    let θ₀_lo : ℝ := (ε - ε) / (2 * ε)
    let θ₀_hi : ℝ := (ε + ε) / (2 * ε)
    have hθ₀_lo : θ₀_lo = 0 := by dsimp only [θ₀_lo]; rw [sub_self, zero_div]
    have hθ₀_hi : θ₀_hi = 1 := by
      dsimp only [θ₀_hi]
      have h2ε : 2 * ε ≠ 0 := by linarith
      rw [show ε + ε = 2 * ε by ring, div_self h2ε]
    have hlo0' : 0 < γ_lo₀.length := by omega
    have hloL' : γ_lo₀.length - 1 < γ_lo₀.length := by omega
    have hhi0' : 0 < γ_hi₀.length := by omega
    have hhiL' : γ_hi₀.length - 1 < γ_hi₀.length := by omega
    have hblo0' : 0 < (lerpChain2D β_lo β_hi θ₀_lo).length := by rw [hLerpLen]; exact hblo0
    have hbloL' : (lerpChain2D β_lo β_hi θ₀_lo).length - 1 <
        (lerpChain2D β_lo β_hi θ₀_lo).length := by rw [hLerpLen]; exact hbloL
    have hbhi0' : 0 < (lerpChain2D β_lo β_hi θ₀_hi).length := by rw [hLerpLen]; exact hblo0
    have hbhiL' : (lerpChain2D β_lo β_hi θ₀_hi).length - 1 <
        (lerpChain2D β_lo β_hi θ₀_hi).length := by rw [hLerpLen]; exact hbloL
    obtain ⟨hb0_lo, hbL_lo, hb0_hi, hbL_hi, _, _, haL_lo, haL_hi, haR_lo, haR_hi, _⟩ :=
      hSl₀ hlo0' hloL' hhi0' hhiL' hblo0' hbloL' hbhi0' hbhiL'
    have heq_lo0 : (lerpChain2D β_lo β_hi θ₀_lo)[0]'hblo0' = β_lo[0]'hblo0 := by
      rw [hLerpGet θ₀_lo 0 hblo0' hblo0 hbhi0, hθ₀_lo, sub_zero, one_smul, zero_smul, add_zero]
    have heq_loL : (lerpChain2D β_lo β_hi θ₀_lo)[(lerpChain2D β_lo β_hi θ₀_lo).length - 1]'hbloL' =
        β_lo[β_lo.length - 1]'hbloL := by
      have hidx : (lerpChain2D β_lo β_hi θ₀_lo).length - 1 = β_lo.length - 1 := by rw [hLerpLen]
      have hc : (lerpChain2D β_lo β_hi θ₀_lo)[(lerpChain2D β_lo β_hi θ₀_lo).length - 1]'hbloL' =
          (lerpChain2D β_lo β_hi θ₀_lo)[β_lo.length - 1]'(by rw [hLerpLen]; exact hbloL) := by
        congr 1
      rw [hc, hLerpGet θ₀_lo (β_lo.length - 1) _ hbloL (by omega),
        hθ₀_lo, sub_zero, one_smul, zero_smul, add_zero]
    have heq_hi0 : (lerpChain2D β_lo β_hi θ₀_hi)[0]'hbhi0' = β_hi[0]'hbhi0 := by
      rw [hLerpGet θ₀_hi 0 hbhi0' hblo0 hbhi0, hθ₀_hi, sub_self, zero_smul, one_smul, zero_add]
    have heq_hiL : (lerpChain2D β_lo β_hi θ₀_hi)[(lerpChain2D β_lo β_hi θ₀_hi).length - 1]'hbhiL' =
        β_hi[β_hi.length - 1]'hbhiL := by
      have hidx : (lerpChain2D β_lo β_hi θ₀_hi).length - 1 = β_hi.length - 1 := by
        rw [hLerpLen, hβ_eq]
      have hc : (lerpChain2D β_lo β_hi θ₀_hi)[(lerpChain2D β_lo β_hi θ₀_hi).length - 1]'hbhiL' =
          (lerpChain2D β_lo β_hi θ₀_hi)[β_hi.length - 1]'(by rw [hLerpLen, hβ_eq]; exact hbhiL) := by
        congr 1
      rw [hc, hLerpGet θ₀_hi (β_hi.length - 1) _ (by omega) hbhiL,
        hθ₀_hi, sub_self, zero_smul, one_smul, zero_add]
    rw [heq_lo0] at hb0_lo
    rw [heq_loL] at hbL_lo
    rw [heq_hi0] at hb0_hi
    rw [heq_hiL] at hbL_hi
    rw [hb0_lo, hbL_lo, hb0_hi, hbL_hi]
    exact ⟨haR_lo.1, haR_lo.2, haR_hi.1, haR_hi.2, haL_lo.1, haL_lo.2, haL_hi.1, haL_hi.2⟩

  
  obtain ⟨ε₁, y_L, y_R, tris_Ω_lo, tris_Ω_hi, ψ_Ω, ψ_Ω_inv, L_Ω_mid, Φ_Ω, Φ_Ω_inv,
      hε₁, hy_L, hy_R, hPaired_Ω, hImg_ψΩ_β, hRim_Ω, hWall_Ω_raw,
      hNe_Ω, hDets_Ω, hPart_Ω_dom, hPart_Ω_tgt, hEq_Ω_dom, hEq_Ω_tgt,
      hEnds_ΦΩ, hLat_ΦΩ, hSweep_ΦΩ⟩ :=
    annular_complement_small_eps_prism_layer hPoly2D R₀ ε v_k d_k ρ_d ρ_n β_lo β_hi
      hR₀ hε hd_unit hρ_d hρ_n hB_sub hβ_len hβ_eq hβ_par hβ_ends
      (fun θ hθ h1 h2 h3 h4 => ⟨(hβ_flow θ hθ h1 h2 h3 h4).1, (hβ_flow θ hθ h1 h2 h3 h4).2.1⟩)

  have hε₁_pos : 0 < ε₁ := hε₁.1
  have hε₁_lt_q : ε₁ < ε / 4 := hε₁.2
  have hε₁_lt : ε₁ < ε := by linarith

  
  obtain ⟨γ_lo₁, γ_hi₁, Q_lo₁, Q_hi₁, hFlow_lo, hFlow_hi, hSlice₁⟩ :=
    hSubFlow ε₁ ⟨hε₁_pos, hε₁_lt⟩
  obtain ⟨_, _, hγ_lo_len, hγ_hi_len, hSl₁⟩ := hSlice₁

  let z_0 : ℝ := v_k 2 - 3 * ε₁
  let z_lo : ℝ := v_k 2 - ε₁
  let z_hi₁ : ℝ := v_k 2 + ε₁
  let θ_lo : ℝ := (ε - ε₁) / (2 * ε)
  let θ_hi : ℝ := (ε + ε₁) / (2 * ε)
  let β_lo₁ : List (ℝ × ℝ) := lerpChain2D β_lo β_hi θ_lo
  let β_hi₁ : List (ℝ × ℝ) := lerpChain2D β_lo β_hi θ_hi

  have hlo0 : 0 < γ_lo₁.length := by omega
  have hloL : γ_lo₁.length - 1 < γ_lo₁.length := by omega
  have hhi0 : 0 < γ_hi₁.length := by omega
  have hhiL : γ_hi₁.length - 1 < γ_hi₁.length := by omega
  have hblo0_orig : 0 < β_lo.length := by omega
  have hbloL_orig : β_lo.length - 1 < β_lo.length := by omega
  have hbhi0_orig : 0 < β_hi.length := by omega
  have hbhiL_orig : β_hi.length - 1 < β_hi.length := by omega
  have hblo₁_len : 3 ≤ β_lo₁.length := by dsimp only [β_lo₁]; rw [hLerpLen]; exact hβ_len
  have hbhi₁_len : 3 ≤ β_hi₁.length := by dsimp only [β_hi₁]; rw [hLerpLen]; exact hβ_len
  have hblo0 : 0 < β_lo₁.length := by omega
  have hbloL : β_lo₁.length - 1 < β_lo₁.length := by omega
  have hbhi0 : 0 < β_hi₁.length := by omega
  have hbhiL : β_hi₁.length - 1 < β_hi₁.length := by omega

  obtain ⟨hβlo_0, hβlo_L, hβhi_0, hβhi_L, hQlo₁_eq, hQhi₁_eq,
      haL_lo_coords, haL_hi_coords, haR_lo_coords, haR_hi_coords,
      hγlo_in, hγhi_in, hγlo_segs, hγhi_segs, hSCone⟩ :=
    hSl₁ hlo0 hloL hhi0 hhiL hblo0 hbloL hbhi0 hbhiL

  let aL_lo : ℝ × ℝ := γ_lo₁[0]'hlo0
  let aR_lo : ℝ × ℝ := γ_lo₁[γ_lo₁.length - 1]'hloL
  let aL_hi : ℝ × ℝ := γ_hi₁[0]'hhi0
  let aR_hi : ℝ × ℝ := γ_hi₁[γ_hi₁.length - 1]'hhiL

  have hz_0_lt_lo : z_0 < z_lo := by dsimp only [z_0, z_lo]; linarith
  have hz_lo_lt_hi₁ : z_lo < z_hi₁ := by dsimp only [z_lo, z_hi₁]; linarith
  have hz_0_lt_hi₁ : z_0 < z_hi₁ := by linarith
  have hz_hi₁_lt_hi : z_hi₁ < z_hi := by dsimp only [z_hi₁]; linarith
  have hz_lo_lt_hi : z_lo < z_hi := by linarith

  
  have hBk_sub_sq : B_k ⊆ closedSquare2 R₀ := by
    intro p hp
    obtain ⟨h1, h2⟩ := hB_sub p hp
    exact ⟨by linarith, by linarith⟩
  have hOpen_sub_Bk : B_k_open ⊆ B_k := fun _ hp => ⟨le_of_lt hp.1, le_of_lt hp.2⟩
  have hConv_Bk : Convex ℝ B_k := by
    intro p hp q hq a b ha hb hab
    have hb_eq : b = 1 - a := by linarith
    have hd_eq' : ((a • p + b • q).1 - c_k.1) * d_k.1 + ((a • p + b • q).2 - c_k.2) * d_k.2 =
        a * ((p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2) +
        b * ((q.1 - c_k.1) * d_k.1 + (q.2 - c_k.2) * d_k.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hb_eq]
      ring
    have hn_eq' : ((a • p + b • q).1 - c_k.1) * n_k.1 + ((a • p + b • q).2 - c_k.2) * n_k.2 =
        a * ((p.1 - c_k.1) * n_k.1 + (p.2 - c_k.2) * n_k.2) +
        b * ((q.1 - c_k.1) * n_k.1 + (q.2 - c_k.2) * n_k.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hb_eq]
      ring
    refine ⟨?_, ?_⟩
    · change |((a • p + b • q).1 - c_k.1) * d_k.1 + ((a • p + b • q).2 - c_k.2) * d_k.2| ≤ ρ_d
      rw [hd_eq']
      calc |a * ((p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2) +
            b * ((q.1 - c_k.1) * d_k.1 + (q.2 - c_k.2) * d_k.2)|
          ≤ |a * ((p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2)| +
            |b * ((q.1 - c_k.1) * d_k.1 + (q.2 - c_k.2) * d_k.2)| := abs_add_le _ _
        _ = a * |(p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2| +
            b * |(q.1 - c_k.1) * d_k.1 + (q.2 - c_k.2) * d_k.2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * ρ_d + b * ρ_d :=
              add_le_add (mul_le_mul_of_nonneg_left hp.1 ha)
                (mul_le_mul_of_nonneg_left hq.1 hb)
        _ = (a + b) * ρ_d := by ring
        _ = ρ_d := by rw [hab, one_mul]
    · change |((a • p + b • q).1 - c_k.1) * n_k.1 + ((a • p + b • q).2 - c_k.2) * n_k.2| ≤ ρ_n
      rw [hn_eq']
      calc |a * ((p.1 - c_k.1) * n_k.1 + (p.2 - c_k.2) * n_k.2) +
            b * ((q.1 - c_k.1) * n_k.1 + (q.2 - c_k.2) * n_k.2)|
          ≤ |a * ((p.1 - c_k.1) * n_k.1 + (p.2 - c_k.2) * n_k.2)| +
            |b * ((q.1 - c_k.1) * n_k.1 + (q.2 - c_k.2) * n_k.2)| := abs_add_le _ _
        _ = a * |(p.1 - c_k.1) * n_k.1 + (p.2 - c_k.2) * n_k.2| +
            b * |(q.1 - c_k.1) * n_k.1 + (q.2 - c_k.2) * n_k.2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * ρ_n + b * ρ_n :=
              add_le_add (mul_le_mul_of_nonneg_left hp.2 ha)
                (mul_le_mul_of_nonneg_left hq.2 hb)
        _ = (a + b) * ρ_n := by ring
        _ = ρ_n := by rw [hab, one_mul]

  have haL_lo_Bk : aL_lo ∈ B_k :=
    ⟨by rw [haL_lo_coords.1, abs_neg, abs_of_pos hρ_d], le_of_lt haL_lo_coords.2⟩
  have haR_lo_Bk : aR_lo ∈ B_k :=
    ⟨by rw [haR_lo_coords.1, abs_of_pos hρ_d], le_of_lt haR_lo_coords.2⟩
  have haL_hi_Bk : aL_hi ∈ B_k :=
    ⟨by rw [haL_hi_coords.1, abs_neg, abs_of_pos hρ_d], le_of_lt haL_hi_coords.2⟩
  have haR_hi_Bk : aR_hi ∈ B_k :=
    ⟨by rw [haR_hi_coords.1, abs_of_pos hρ_d], le_of_lt haR_hi_coords.2⟩

  have hγlo_sub_Bk : polyChainSet2D γ_lo₁ ⊆ B_k := by
    intro p hp
    by_cases hEnd : p ∈ ({aL_lo, aR_lo} : Set (ℝ × ℝ))
    · rcases hEnd with rfl | rfl
      · exact haL_lo_Bk
      · exact haR_lo_Bk
    · exact hOpen_sub_Bk (hγlo_in ⟨hp, hEnd⟩)
  have hγhi_sub_Bk : polyChainSet2D γ_hi₁ ⊆ B_k := by
    intro p hp
    by_cases hEnd : p ∈ ({aL_hi, aR_hi} : Set (ℝ × ℝ))
    · rcases hEnd with rfl | rfl
      · exact haL_hi_Bk
      · exact haR_hi_Bk
    · exact hOpen_sub_Bk (hγhi_in ⟨hp, hEnd⟩)
  have hSegLo_sub_Bk : segment ℝ aL_lo aR_lo ⊆ B_k :=
    hConv_Bk.segment_subset haL_lo_Bk haR_lo_Bk

  have hβ_sub_Ω : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      polyChainSet2D (lerpChain2D β_lo β_hi θ) ⊆ Ω_k := by
    intro θ hθ p hp
    obtain ⟨hbR0_d, hbR0_n, hbR1_d, hbR1_n, hbL0_d, hbL0_n, hbL1_d, hbL1_n⟩ :=
      hβ_ends hblo0_orig hbloL_orig hbhi0_orig hbhiL_orig
    let aR_θ := (1 - θ) • (β_lo[0]'hblo0_orig) + θ • (β_hi[0]'hbhi0_orig)
    let aL_θ := (1 - θ) • (β_lo[β_lo.length - 1]'hbloL_orig) +
        θ • (β_hi[β_hi.length - 1]'hbhiL_orig)
    have haR0_Bk : β_lo[0]'hblo0_orig ∈ B_k :=
      ⟨by rw [hbR0_d, abs_of_pos hρ_d], le_of_lt hbR0_n⟩
    have haR1_Bk : β_hi[0]'hbhi0_orig ∈ B_k :=
      ⟨by rw [hbR1_d, abs_of_pos hρ_d], le_of_lt hbR1_n⟩
    have haL0_Bk : β_lo[β_lo.length - 1]'hbloL_orig ∈ B_k :=
      ⟨by rw [hbL0_d, abs_neg, abs_of_pos hρ_d], le_of_lt hbL0_n⟩
    have haL1_Bk : β_hi[β_hi.length - 1]'hbhiL_orig ∈ B_k :=
      ⟨by rw [hbL1_d, abs_neg, abs_of_pos hρ_d], le_of_lt hbL1_n⟩
    by_cases hEnd : p ∈ ({aR_θ, aL_θ} : Set (ℝ × ℝ))
    · rcases hEnd with rfl | rfl
      · have hBk_pt : aR_θ ∈ B_k :=
          hConv_Bk haR0_Bk haR1_Bk (by linarith [hθ.2]) hθ.1 (by ring)
        refine ⟨hBk_sub_sq hBk_pt, ?_⟩
        intro hopen
        have hd_val : (aR_θ.1 - c_k.1) * d_k.1 + (aR_θ.2 - c_k.2) * d_k.2 = ρ_d := by
          dsimp only [aR_θ]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          linear_combination (1 - θ) * hbR0_d + θ * hbR1_d
        have hlt : |(aR_θ.1 - c_k.1) * d_k.1 + (aR_θ.2 - c_k.2) * d_k.2| < ρ_d := hopen.1
        rw [hd_val, abs_of_pos hρ_d] at hlt
        linarith
      · have hBk_pt : aL_θ ∈ B_k :=
          hConv_Bk haL0_Bk haL1_Bk (by linarith [hθ.2]) hθ.1 (by ring)
        refine ⟨hBk_sub_sq hBk_pt, ?_⟩
        intro hopen
        have hd_val : (aL_θ.1 - c_k.1) * d_k.1 + (aL_θ.2 - c_k.2) * d_k.2 = -ρ_d := by
          dsimp only [aL_θ]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          linear_combination (1 - θ) * hbL0_d + θ * hbL1_d
        have hlt : |(aL_θ.1 - c_k.1) * d_k.1 + (aL_θ.2 - c_k.2) * d_k.2| < ρ_d := hopen.1
        rw [hd_val, abs_neg, abs_of_pos hρ_d] at hlt
        linarith
    · obtain ⟨hp1, hp2, hp_not_Bk⟩ :=
        (hβ_flow θ hθ hblo0_orig hbloL_orig hbhi0_orig hbhiL_orig).2.1 p ⟨hp, hEnd⟩
      exact ⟨⟨by linarith, by linarith⟩, fun ho => hp_not_Bk (hOpen_sub_Bk ho)⟩

  have hθ_lo_mem : θ_lo ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [θ_lo]
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hθ_hi_mem : θ_hi ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [θ_hi]
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

  have hβlo₁_sub_Ω : polyChainSet2D β_lo₁ ⊆ Ω_k := hβ_sub_Ω θ_lo hθ_lo_mem
  have hβhi₁_sub_Ω : polyChainSet2D β_hi₁ ⊆ Ω_k := hβ_sub_Ω θ_hi hθ_hi_mem

  have hEdges_Qlo₁ : polyEdgeSet2D Q_lo₁ = polyChainSet2D γ_lo₁ ∪ polyChainSet2D β_lo₁ :=
    hDropLastEdges γ_lo₁ β_lo₁ Q_lo₁ hγ_lo_len hblo₁_len hlo0 hloL hblo0 hbloL
      hβlo_0 hβlo_L hQlo₁_eq
  have hEdges_Qhi₁ : polyEdgeSet2D Q_hi₁ = polyChainSet2D γ_hi₁ ∪ polyChainSet2D β_hi₁ :=
    hDropLastEdges γ_hi₁ β_hi₁ Q_hi₁ hγ_hi_len hbhi₁_len hhi0 hhiL hbhi0 hbhiL
      hβhi_0 hβhi_L hQhi₁_eq

  
  obtain ⟨dom_B_lo, tgt_B_lo, hk_inv, hk, hPaired_Blo, hImg_hk_inv, hBdry_Blo⟩ :=
    rot_rect_chord_straightening_2d hPoly2D c_k d_k ρ_d ρ_n γ_lo₁ aL_lo aR_lo
      hd_unit hρ_d hρ_n hγ_lo_len
      (fun h0' hL' => by
        have hc0 : γ_lo₁[0]'h0' = aL_lo := rfl
        have hcL : γ_lo₁[γ_lo₁.length - 1]'hL' = aR_lo := rfl
        rw [hc0, hcL]
        exact ⟨haL_lo_coords, haR_lo_coords, hγlo_in, hγlo_segs⟩)
      haL_lo_coords haR_lo_coords hlo0 hloL

  obtain ⟨dom_B_hi, tgt_B_hi, gk_plus, gk_plus_inv, hPaired_Bhi, hImg_gk_plus, hBdry_Bhi⟩ :=
    rot_rect_chord_straightening_2d hPoly2D c_k d_k ρ_d ρ_n γ_hi₁ aL_lo aR_lo
      hd_unit hρ_d hρ_n hγ_hi_len
      (fun h0' hL' => by
        have hc0 : γ_hi₁[0]'h0' = aL_hi := rfl
        have hcL : γ_hi₁[γ_hi₁.length - 1]'hL' = aR_hi := rfl
        rw [hc0, hcL]
        exact ⟨haL_hi_coords, haR_hi_coords, hγhi_in, hγhi_segs⟩)
      haL_lo_coords haR_lo_coords hhi0 hhiL

  
  have hWall6_combined : ∀ k : Fin 6,
      let s_lo := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_lo aR_lo)[k.val]'(by simp [vboxBdrySegs])
      let s_hi := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_hi aR_hi)[k.val]'(by simp [vboxBdrySegs])
      (∃ d ∈ dom_B_lo,
        segment ℝ s_lo.1 s_lo.2 ∈
          ({segment ℝ d.1 d.2.1, segment ℝ d.2.1 d.2.2, segment ℝ d.2.2 d.1} :
            Set (Set (ℝ × ℝ)))) ∧
      (∃ d ∈ dom_B_hi,
        segment ℝ s_hi.1 s_hi.2 ∈
          ({segment ℝ d.1 d.2.1, segment ℝ d.2.1 d.2.2, segment ℝ d.2.2 d.1} :
            Set (Set (ℝ × ℝ)))) ∧
      (∃ t ∈ tris_Ω_lo,
        segment ℝ s_lo.1 s_lo.2 ∈
          ({segment ℝ t.1 t.2.1, segment ℝ t.2.1 t.2.2, segment ℝ t.2.2 t.1} :
            Set (Set (ℝ × ℝ)))) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        hk_inv ((1 - α) • s_lo.1 + α • s_lo.2) = (1 - α) • s_lo.1 + α • s_lo.2 ∧
        hk ((1 - α) • s_lo.1 + α • s_lo.2) = (1 - α) • s_lo.1 + α • s_lo.2 ∧
        gk_plus ((1 - α) • s_hi.1 + α • s_hi.2) = (1 - α) • s_lo.1 + α • s_lo.2 ∧
        gk_plus_inv ((1 - α) • s_lo.1 + α • s_lo.2) = (1 - α) • s_hi.1 + α • s_hi.2 ∧
        ψ_Ω ((1 - α) • s_hi.1 + α • s_hi.2) = (1 - α) • s_lo.1 + α • s_lo.2 ∧
        ψ_Ω_inv ((1 - α) • s_lo.1 + α • s_lo.2) = (1 - α) • s_hi.1 + α • s_hi.2) ∧
      (∀ pair ∈ vboxWall2Tris z_lo z_hi₁ s_lo.1 s_lo.2 s_hi.1 s_hi.2
          s_lo.1 s_lo.2 s_lo.1 s_lo.2 s_lo.1 s_lo.2,
        ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
          Φ_Ω (α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2) =
            α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2 ∧
          Φ_Ω_inv (α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2) =
            α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2) := by
    intro k
    obtain ⟨hd_lo, _, haff_lo⟩ := hBdry_Blo k
    obtain ⟨hd_hi, _, haff_hi⟩ := hBdry_Bhi k
    have hΩ_k := hWall_Ω_raw hblo0 hbloL hbhi0 hbhiL k
    simp only [hβlo_0, hβlo_L, hβhi_0, hβhi_L] at hΩ_k
    obtain ⟨ht_Ω, _, haff_Ω, hwall_Ω⟩ := hΩ_k
    refine ⟨hd_lo, hd_hi, ht_Ω, ?_, hwall_Ω⟩
    intro α hα
    exact ⟨(haff_lo α hα).1, (haff_lo α hα).2,
      (haff_hi α hα).1, (haff_hi α hα).2,
      (haff_Ω α hα).1, (haff_Ω α hα).2⟩

  obtain ⟨L_collar, L_mid, Φ_col, Φ_col_inv, Φ_mid_slab, Φ_mid_slab_inv,
      ψ₁, ψ₁_inv, hk_ext, hk_ext_inv,
      hPaired_ψ₁, hPaired_hk, hOn_Bk, hOn_Ωk,
      hSlab_col, hEnds_col, hSlab_mid, hEnds_mid, hMid_eq_Ω, hImg_mid_cone⟩ :=
    vertex_box_cone_and_collar_slab_bijections S R₀ ε₁ v_k d_k ρ_d ρ_n γ_lo₁ γ_hi₁
      dom_B_lo tgt_B_lo dom_B_hi tgt_B_hi tris_Ω_lo tris_Ω_hi
      hk_inv hk gk_plus gk_plus_inv ψ_Ω ψ_Ω_inv L_Ω_mid Φ_Ω Φ_Ω_inv
      hR₀ hε₁_pos hd_unit hρ_d hρ_n hB_sub hlo0 hloL hhi0 hhiL
      haL_lo_coords haR_lo_coords haL_hi_coords haR_hi_coords
      hγlo_sub_Bk hγhi_sub_Bk hSCone
      hPaired_Blo hImg_hk_inv hPaired_Bhi hImg_gk_plus hPaired_Ω
      hWall6_combined hNe_Ω hDets_Ω hPart_Ω_dom hPart_Ω_tgt
      hEq_Ω_dom hEq_Ω_tgt hEnds_ΦΩ hLat_ΦΩ

  
  have hRimSeg_mem : ∀ s_rim ∈ vboxOuterRimSegs R₀ y_L y_R, ∀ α : ℝ,
      0 ≤ α → α ≤ 1 →
      let q := (1 - α) • s_rim.1 + α • s_rim.2
      q ∈ closedSquare2 R₀ ∧ (|q.1| = R₀ ∨ |q.2| = R₀) := by
    intro s_rim hs α hα0 hα1
    have h1α : 0 ≤ 1 - α := by linarith
    rcases abs_lt.mp hy_L with ⟨hyL_lo, hyL_hi⟩
    rcases abs_lt.mp hy_R with ⟨hyR_lo, hyR_hi⟩
    simp only [vboxOuterRimSegs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [closedSquare2, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · have hq2 : |(1 - α) * -R₀ + α * -R₀| = R₀ := by
        rw [show (1 - α) * -R₀ + α * -R₀ = -R₀ by ring, abs_neg, abs_of_pos (by linarith)]
      exact ⟨⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, le_of_eq hq2⟩, Or.inr hq2⟩
    · have hq1 : |(1 - α) * R₀ + α * R₀| = R₀ := by
        rw [show (1 - α) * R₀ + α * R₀ = R₀ by ring, abs_of_pos (by linarith)]
      exact ⟨⟨le_of_eq hq1, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩, Or.inl hq1⟩
    · have hq1 : |(1 - α) * R₀ + α * R₀| = R₀ := by
        rw [show (1 - α) * R₀ + α * R₀ = R₀ by ring, abs_of_pos (by linarith)]
      exact ⟨⟨le_of_eq hq1, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩, Or.inl hq1⟩
    · have hq2 : |(1 - α) * R₀ + α * R₀| = R₀ := by
        rw [show (1 - α) * R₀ + α * R₀ = R₀ by ring, abs_of_pos (by linarith)]
      exact ⟨⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, le_of_eq hq2⟩, Or.inr hq2⟩
    · have hq1 : |(1 - α) * -R₀ + α * -R₀| = R₀ := by
        rw [show (1 - α) * -R₀ + α * -R₀ = -R₀ by ring, abs_neg, abs_of_pos (by linarith)]
      exact ⟨⟨le_of_eq hq1, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩, Or.inl hq1⟩
    · have hq1 : |(1 - α) * -R₀ + α * -R₀| = R₀ := by
        rw [show (1 - α) * -R₀ + α * -R₀ = -R₀ by ring, abs_neg, abs_of_pos (by linarith)]
      exact ⟨⟨le_of_eq hq1, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩, Or.inl hq1⟩

  have hRimPt_in_Ω : ∀ (k : Fin 6) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      let s_rim := (vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])
      (1 - α) • s_rim.1 + α • s_rim.2 ∈ Ω_k := by
    intro k α ⟨hα0, hα1⟩
    obtain ⟨hq_sq, hq_rim⟩ :=
      hRimSeg_mem ((vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs]))
        (List.getElem_mem _) α hα0 hα1
    refine ⟨hq_sq, ?_⟩
    intro hopen
    obtain ⟨hq1, hq2⟩ := hB_sub _ (hOpen_sub_Bk hopen)
    rcases hq_rim with h1 | h2 <;> linarith

  
  let Φ_low₁ : R3 → R3 := fun x => if x 2 ≤ z_lo then Φ_col x else Φ_mid_slab x
  let Φ_low₁_inv : R3 → R3 := fun y => if y 2 ≤ z_lo then Φ_col_inv y else Φ_mid_slab_inv y
  have hSlab_low₁ : IsSlabTetBijection R₀ z_0 z_hi₁ (L_collar ++ L_mid) Φ_low₁ Φ_low₁_inv := by
    refine hSlabConcat (le_of_lt hz_0_lt_lo) (le_of_lt hz_lo_lt_hi₁) hSlab_col hSlab_mid ?_
    intro p hp
    exact ⟨(hEnds_col p hp).2.2.1.trans (hEnds_mid p hp).1.symm,
      (hEnds_col p hp).2.2.2.trans (hEnds_mid p hp).2.1.symm⟩

  have hEnds_low₁ : ∀ p ∈ closedSquare2 R₀,
      Φ_low₁ (liftPt2D z_0 p) = liftPt2D z_0 p ∧
      Φ_low₁_inv (liftPt2D z_0 p) = liftPt2D z_0 p ∧
      Φ_low₁ (liftPt2D z_hi₁ p) = liftPt2D z_hi₁ (ψ₁ p) ∧
      Φ_low₁_inv (liftPt2D z_hi₁ p) = liftPt2D z_hi₁ (ψ₁_inv p) := by
    intro p hp
    have hz0_le : (liftPt2D z_0 p) 2 ≤ z_lo := by rw [hLift2]; exact le_of_lt hz_0_lt_lo
    have hzhi₁_nle : ¬ ((liftPt2D z_hi₁ p) 2 ≤ z_lo) := by
      rw [hLift2]; exact not_le.mpr hz_lo_lt_hi₁
    dsimp only [Φ_low₁, Φ_low₁_inv]
    simp only [hz0_le, hzhi₁_nle, ↓reduceIte]
    exact ⟨(hEnds_col p hp).1, (hEnds_col p hp).2.1,
      (hEnds_mid p hp).2.2.1, (hEnds_mid p hp).2.2.2⟩

  have hRim_ψ₁ : ∀ k : Fin 6,
      let s_rim := (vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])
      (∃ d ∈ dom_B_hi ++ tris_Ω_hi,
        segment ℝ s_rim.1 s_rim.2 ∈
          ({segment ℝ d.1 d.2.1, segment ℝ d.2.1 d.2.2, segment ℝ d.2.2 d.1} :
            Set (Set (ℝ × ℝ)))) ∧
      (∃ u ∈ tgt_B_hi ++ tris_Ω_lo,
        segment ℝ s_rim.1 s_rim.2 ∈
          ({segment ℝ u.1 u.2.1, segment ℝ u.2.1 u.2.2, segment ℝ u.2.2 u.1} :
            Set (Set (ℝ × ℝ)))) ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ψ₁ ((1 - α) • s_rim.1 + α • s_rim.2) = (1 - α) • s_rim.1 + α • s_rim.2 ∧
        ψ₁_inv ((1 - α) • s_rim.1 + α • s_rim.2) = (1 - α) • s_rim.1 + α • s_rim.2 := by
    intro k
    obtain ⟨⟨t, ht, ht_seg⟩, ⟨u, hu, hu_seg⟩, haff_rim⟩ := hRim_Ω k
    refine ⟨⟨u, List.mem_append_right _ hu, hu_seg⟩,
      ⟨t, List.mem_append_right _ ht, ht_seg⟩, ?_⟩
    intro α hα
    have hq_Ω : (1 - α) • ((vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])).1 +
        α • ((vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])).2 ∈ Ω_k :=
      hRimPt_in_Ω k α hα
    have hψ₁_eq : ψ₁ ((1 - α) • ((vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])).1 +
        α • ((vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])).2) =
        (1 - α) • ((vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])).1 +
        α • ((vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])).2 := by
      rw [(hOn_Ωk _ hq_Ω).1, (haff_rim α hα).1]
    refine ⟨hψ₁_eq, ?_⟩
    have hinv := hPaired_ψ₁.2.2.2.2.2.2.2.2.2.2.1 _ hq_Ω.1
    rwa [hψ₁_eq] at hinv

  obtain ⟨F₁, F₁_inv, hPL_F₁, hOut_F₁, hLow_F₁, hUp_F₁⟩ :=
    extruded_upper_cone_and_slab_extension hBoxExt R₀ z_0 z_hi₁ z_hi y_L y_R v_top
      (L_collar ++ L_mid) Φ_low₁ Φ_low₁_inv
      (dom_B_hi ++ tris_Ω_hi) (tgt_B_hi ++ tris_Ω_lo) ψ₁ ψ₁_inv
      hR₀ hz_0_lt_hi₁ hz_hi₁_lt_hi hz_top hv_x hv_y hy_L hy_R
      hSlab_low₁ hEnds_low₁ hPaired_ψ₁ hRim_ψ₁

  
  have hSlab_col_inv : IsSlabTetBijection R₀ z_0 z_lo (L_collar.map Prod.swap) Φ_col_inv Φ_col :=
    hSlabSwap hSlab_col

  have hEnds_col_inv : ∀ p ∈ closedSquare2 R₀,
      Φ_col_inv (liftPt2D z_0 p) = liftPt2D z_0 p ∧
      Φ_col (liftPt2D z_0 p) = liftPt2D z_0 p ∧
      Φ_col_inv (liftPt2D z_lo p) = liftPt2D z_lo (hk_ext p) ∧
      Φ_col (liftPt2D z_lo p) = liftPt2D z_lo (hk_ext_inv p) := by
    intro p hp
    exact ⟨(hEnds_col p hp).2.1, (hEnds_col p hp).1,
      (hEnds_col p hp).2.2.2, (hEnds_col p hp).2.2.1⟩

  have hRim_hk : ∀ k : Fin 6,
      let s_rim := (vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])
      (∃ d ∈ tgt_B_lo ++ tris_Ω_lo,
        segment ℝ s_rim.1 s_rim.2 ∈
          ({segment ℝ d.1 d.2.1, segment ℝ d.2.1 d.2.2, segment ℝ d.2.2 d.1} :
            Set (Set (ℝ × ℝ)))) ∧
      (∃ u ∈ dom_B_lo ++ tris_Ω_lo,
        segment ℝ s_rim.1 s_rim.2 ∈
          ({segment ℝ u.1 u.2.1, segment ℝ u.2.1 u.2.2, segment ℝ u.2.2 u.1} :
            Set (Set (ℝ × ℝ)))) ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        hk_ext ((1 - α) • s_rim.1 + α • s_rim.2) = (1 - α) • s_rim.1 + α • s_rim.2 ∧
        hk_ext_inv ((1 - α) • s_rim.1 + α • s_rim.2) = (1 - α) • s_rim.1 + α • s_rim.2 := by
    intro k
    obtain ⟨⟨t, ht, ht_seg⟩, _, _⟩ := hRim_Ω k
    refine ⟨⟨t, List.mem_append_right _ ht, ht_seg⟩,
      ⟨t, List.mem_append_right _ ht, ht_seg⟩, ?_⟩
    intro α hα
    have hq_Ω : (1 - α) • ((vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])).1 +
        α • ((vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])).2 ∈ Ω_k :=
      hRimPt_in_Ω k α hα
    have hhk_eq : hk_ext ((1 - α) • ((vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])).1 +
        α • ((vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])).2) =
        (1 - α) • ((vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])).1 +
        α • ((vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])).2 :=
      (hOn_Ωk _ hq_Ω).2
    refine ⟨hhk_eq, ?_⟩
    have hinv := hPaired_hk.2.2.2.2.2.2.2.2.2.2.1 _ hq_Ω.1
    rwa [hhk_eq] at hinv

  obtain ⟨F₂, F₂_inv, hPL_F₂, hOut_F₂, hLow_F₂, hUp_F₂⟩ :=
    extruded_upper_cone_and_slab_extension hBoxExt R₀ z_0 z_lo z_hi y_L y_R v_top
      (L_collar.map Prod.swap) Φ_col_inv Φ_col
      (tgt_B_lo ++ tris_Ω_lo) (dom_B_lo ++ tris_Ω_lo) hk_ext hk_ext_inv
      hR₀ hz_0_lt_lo hz_lo_lt_hi hz_top hv_x hv_y hy_L hy_R
      hSlab_col_inv hEnds_col_inv hPaired_hk hRim_hk

  
  have hFixBelow : ∀ x : R3, x 2 ≤ z_lo → F₂ (F₁ x) = x := by
    intro x hx_le
    by_cases hInBox : x ∈ box3D R₀ z_0 z_lo
    · have hInBig : x ∈ box3D R₀ z_0 z_hi₁ :=
        ⟨hInBox.1, hInBox.2.1, hInBox.2.2.1, le_trans hx_le (le_of_lt hz_lo_lt_hi₁)⟩
      have hF₁x : F₁ x = Φ_col x := by
        rw [(hLow_F₁ x hInBig).1]
        dsimp only [Φ_low₁]
        simp only [hx_le, ↓reduceIte]
      obtain ⟨hy_box, hy_inv⟩ := hSlabMapsAndInv hSlab_col x hInBox
      rw [hF₁x, (hLow_F₂ (Φ_col x) hy_box).1, hy_inv]
    · have hNotOpen : x ∉ openBox3D R₀ z_0 (v_top 2 + 1) := by
        intro hOpen
        exact hInBox ⟨le_of_lt hOpen.1, le_of_lt hOpen.2.1, le_of_lt hOpen.2.2.1, hx_le⟩
      rw [(hOut_F₁ x hNotOpen).1, (hOut_F₂ x hNotOpen).1]

  
  have hF₁_eq_mid : ∀ x ∈ box3D R₀ z_lo z_hi₁, F₁ x = Φ_mid_slab x := by
    intro x hx
    have hInBig : x ∈ box3D R₀ z_0 z_hi₁ :=
      ⟨hx.1, hx.2.1, le_trans (le_of_lt hz_0_lt_lo) hx.2.2.1, hx.2.2.2⟩
    rw [(hLow_F₁ x hInBig).1]
    dsimp only [Φ_low₁]
    by_cases hle : x 2 ≤ z_lo
    · simp only [hle, ↓reduceIte]
      have hxz : x 2 = z_lo := le_antisymm hle hx.2.2.1
      have hx_lift : x = liftPt2D z_lo (x 0, x 1) := by
        rw [← hxz]; exact (hLiftXY x).symm
      rw [hx_lift, (hEnds_col (x 0, x 1) ⟨hx.1, hx.2.1⟩).2.2.1,
        (hEnds_mid (x 0, x 1) ⟨hx.1, hx.2.1⟩).1]
    · simp only [hle, ↓reduceIte]

  
  let I_lo : Set (ℝ × ℝ) := segment ℝ aL_lo aR_lo ∪ polyChainSet2D β_lo₁
  have hQhi₁_sub_sq : polyEdgeSet2D Q_hi₁ ⊆ closedSquare2 R₀ := by
    rw [hEdges_Qhi₁]
    rintro p (hp | hp)
    · exact hBk_sub_sq (hγhi_sub_Bk hp)
    · exact (hβhi₁_sub_Ω hp).1
  have hIlo_sub_sq : I_lo ⊆ closedSquare2 R₀ := by
    rintro p (hp | hp)
    · exact hBk_sub_sq (hSegLo_sub_Bk hp)
    · exact (hβlo₁_sub_Ω hp).1
  have hImg_ψ₁_Qhi₁ : ψ₁ '' polyEdgeSet2D Q_hi₁ = I_lo := by
    have hEq_γ : Set.EqOn ψ₁ gk_plus (polyChainSet2D γ_hi₁) :=
      fun p hp => (hOn_Bk p (hγhi_sub_Bk hp)).1
    have hEq_β : Set.EqOn ψ₁ ψ_Ω (polyChainSet2D β_hi₁) :=
      fun p hp => (hOn_Ωk p (hβhi₁_sub_Ω hp)).1
    rw [hEdges_Qhi₁, Set.image_union, hEq_γ.image_eq, hEq_β.image_eq,
      hImg_gk_plus, hImg_ψΩ_β]
  have hImg_hk_Ilo : hk_ext '' I_lo = polyEdgeSet2D Q_lo₁ := by
    have hEq_seg : Set.EqOn hk_ext hk (segment ℝ aL_lo aR_lo) :=
      fun p hp => (hOn_Bk p (hSegLo_sub_Bk hp)).2
    have hEq_β : Set.EqOn hk_ext id (polyChainSet2D β_lo₁) :=
      fun p hp => (hOn_Ωk p (hβlo₁_sub_Ω hp)).2
    have hImg_hk_seg : hk '' segment ℝ aL_lo aR_lo = polyChainSet2D γ_lo₁ := by
      rw [← hImg_hk_inv, ← Set.image_comp]
      have hIdOn : Set.EqOn (hk ∘ hk_inv) id (polyChainSet2D γ_lo₁) :=
        fun p hp => hPaired_Blo.2.2.2.2.2.2.2.2.2.2.1 p (hγlo_sub_Bk hp)
      rw [hIdOn.image_eq, Set.image_id]
    dsimp only [I_lo]
    rw [Set.image_union, hEq_seg.image_eq, hEq_β.image_eq, hImg_hk_seg,
      Set.image_id, hEdges_Qlo₁]

  
  let A_low : Set R3 := {y ∈ S | y 2 ≤ z_lo}
  let A_box : Set R3 := S ∩ {y : R3 | (y 0, y 1) ∈ B_k ∧ z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁}
  let A_ext : Set R3 := S ∩ {y : R3 | (y 0, y 1) ∉ B_k_open ∧ z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁}

  have hSublevelSplit : {y ∈ S | y 2 ≤ z_hi₁} = A_low ∪ (A_box ∪ A_ext) := by
    ext y
    simp only [A_low, A_box, A_ext, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff]
    constructor
    · rintro ⟨hyS, hy_hi₁⟩
      by_cases hle : y 2 ≤ z_lo
      · exact Or.inl ⟨hyS, hle⟩
      · right
        have hge : z_lo ≤ y 2 := le_of_not_ge hle
        by_cases hyB : (y 0, y 1) ∈ B_k
        · exact Or.inl ⟨hyS, hyB, hge, hy_hi₁⟩
        · exact Or.inr ⟨hyS, fun ho => hyB (hOpen_sub_Bk ho), hge, hy_hi₁⟩
    · rintro (⟨hyS, hle⟩ | ⟨hyS, _, _, hhi⟩ | ⟨hyS, _, _, hhi⟩)
      · exact ⟨hyS, le_trans hle (le_of_lt hz_lo_lt_hi₁)⟩
      · exact ⟨hyS, hhi⟩
      · exact ⟨hyS, hhi⟩

  have hAext_eq : A_ext =
      {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧
        (y 0, y 1) ∈ polyChainSet2D (lerpChain2D β_lo β_hi ((y 2 - (v_k 2 - ε)) / (2 * ε)))} := by
    ext y
    simp only [A_ext, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hyS, hnotO, hz1, hz2⟩
      let θ_y : ℝ := (y 2 - (v_k 2 - ε)) / (2 * ε)
      have hθy : θ_y ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [θ_y, z_lo, z_hi₁] at hz1 hz2 ⊢
        exact ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith)⟩
      have hz_eq : (1 - θ_y) * (v_k 2 - ε) + θ_y * (v_k 2 + ε) = y 2 := by
        dsimp only [θ_y]
        have h2ε : 2 * ε ≠ 0 := by linarith
        field_simp [h2ε]
        ring
      have hSliceY := (hβ_flow θ_y hθy hblo0_orig hbloL_orig hbhi0_orig hbhiL_orig).2.2
      dsimp only at hSliceY
      rw [hz_eq] at hSliceY
      have hy_in : y ∈ S ∩ {w : R3 | w 2 = y 2 ∧ (w 0, w 1) ∉ B_k_open} :=
        ⟨hyS, rfl, hnotO⟩
      rw [hSliceY] at hy_in
      rcases hy_in with ⟨p, hp, hp_eq⟩
      have hp0 : p.1 = y 0 := by simpa [hLift0] using congrArg (fun w : R3 => w 0) hp_eq
      have hp1 : p.2 = y 1 := by simpa [hLift1] using congrArg (fun w : R3 => w 1) hp_eq
      have hp_pair : (y 0, y 1) = p := Prod.ext hp0.symm hp1.symm
      rw [hp_pair]
      exact ⟨hz1, hz2, hp⟩
    · rintro ⟨hz1, hz2, hp⟩
      let θ_y : ℝ := (y 2 - (v_k 2 - ε)) / (2 * ε)
      have hθy : θ_y ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [θ_y, z_lo, z_hi₁] at hz1 hz2 ⊢
        exact ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith)⟩
      have hz_eq : (1 - θ_y) * (v_k 2 - ε) + θ_y * (v_k 2 + ε) = y 2 := by
        dsimp only [θ_y]
        have h2ε : 2 * ε ≠ 0 := by linarith
        field_simp [h2ε]
        ring
      have hSliceY := (hβ_flow θ_y hθy hblo0_orig hbloL_orig hbhi0_orig hbhiL_orig).2.2
      dsimp only at hSliceY
      rw [hz_eq] at hSliceY
      have hy_lift : y ∈ liftPt2D (y 2) '' polyChainSet2D (lerpChain2D β_lo β_hi θ_y) :=
        ⟨(y 0, y 1), hp, hLiftXY y⟩
      rw [← hSliceY] at hy_lift
      exact ⟨hy_lift.1, hy_lift.2.2, hz1, hz2⟩

  have hImg_F₁_Abox : F₁ '' A_box =
      {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧ (y 0, y 1) ∈ segment ℝ aL_lo aR_lo} := by
    have hEq : Set.EqOn F₁ Φ_mid_slab A_box := by
      rintro y ⟨_, hyB, hz1, hz2⟩
      have hy_sq : (y 0, y 1) ∈ closedSquare2 R₀ := hBk_sub_sq hyB
      exact hF₁_eq_mid y ⟨hy_sq.1, hy_sq.2, hz1, hz2⟩
    rw [hEq.image_eq, hImg_mid_cone]

  have hImg_F₁_Aext : F₁ '' A_ext =
      {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧ (y 0, y 1) ∈ polyChainSet2D β_lo₁} := by
    rw [hAext_eq]
    have hEq : Set.EqOn F₁ Φ_Ω
        {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧
          (y 0, y 1) ∈ polyChainSet2D (lerpChain2D β_lo β_hi ((y 2 - (v_k 2 - ε)) / (2 * ε)))} := by
      rintro y ⟨hz1, hz2, hp⟩
      have hθy : (y 2 - (v_k 2 - ε)) / (2 * ε) ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [z_lo, z_hi₁] at hz1 hz2
        exact ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith)⟩
      have hy_Ω : (y 0, y 1) ∈ Ω_k := hβ_sub_Ω _ hθy hp
      rw [hF₁_eq_mid y ⟨hy_Ω.1.1, hy_Ω.1.2, hz1, hz2⟩, hMid_eq_Ω y hy_Ω hz1 hz2]
    rw [hEq.image_eq, hSweep_ΦΩ]

  have hImg_F₂F₁_Alow : (F₂ ∘ F₁) '' A_low = A_low := by
    have hId : Set.EqOn (F₂ ∘ F₁) id A_low := fun x hx => hFixBelow x hx.2
    rw [hId.image_eq, Set.image_id]

  have hCylMerge :
      ({y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧ (y 0, y 1) ∈ segment ℝ aL_lo aR_lo} ∪
       {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧ (y 0, y 1) ∈ polyChainSet2D β_lo₁}) ∪
      {y : R3 | z_hi₁ ≤ y 2 ∧ y 2 ≤ z_hi ∧ (y 0, y 1) ∈ I_lo} =
        {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi ∧ (y 0, y 1) ∈ I_lo} := by
    ext y
    simp only [I_lo, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro ((⟨h1, h2, hseg⟩ | ⟨h1, h2, hβ⟩) | ⟨h1, h2, hI⟩)
      · exact ⟨h1, le_trans h2 (le_of_lt hz_hi₁_lt_hi), Or.inl hseg⟩
      · exact ⟨h1, le_trans h2 (le_of_lt hz_hi₁_lt_hi), Or.inr hβ⟩
      · exact ⟨le_trans (le_of_lt hz_lo_lt_hi₁) h1, h2, hI⟩
    · rintro ⟨h1, h2, hI⟩
      rcases le_total (y 2) z_hi₁ with hle | hge
      · left
        rcases hI with hseg | hβ
        · exact Or.inl ⟨h1, hle, hseg⟩
        · exact Or.inr ⟨h1, hle, hβ⟩
      · exact Or.inr ⟨hge, h2, hI⟩

  have hHybrid_F₂F₁ :
      (F₂ ∘ F₁) '' hybridSweepSurf S Q_hi₁ z_hi₁ z_hi v_top =
        hybridSweepSurf S Q_lo₁ z_lo z_hi v_top := by
    have hF₁_rest : F₁ '' ((A_box ∪ A_ext) ∪
        {y : R3 | z_hi₁ ≤ y 2 ∧ y 2 ≤ z_hi ∧ (y 0, y 1) ∈ polyEdgeSet2D Q_hi₁}) =
        {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi ∧ (y 0, y 1) ∈ I_lo} := by
      rw [Set.image_union, Set.image_union, hImg_F₁_Abox, hImg_F₁_Aext,
        (hUp_F₁ (polyEdgeSet2D Q_hi₁) hQhi₁_sub_sq).1, hImg_ψ₁_Qhi₁, hCylMerge]
    have hF₂F₁_rest : (F₂ ∘ F₁) '' ((A_box ∪ A_ext) ∪
        {y : R3 | z_hi₁ ≤ y 2 ∧ y 2 ≤ z_hi ∧ (y 0, y 1) ∈ polyEdgeSet2D Q_hi₁}) =
        {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi ∧ (y 0, y 1) ∈ polyEdgeSet2D Q_lo₁} := by
      rw [Set.image_comp, hF₁_rest, (hUp_F₂ I_lo hIlo_sub_sq).1, hImg_hk_Ilo]
    have hTopCone :
        (F₂ ∘ F₁) '' coneSet3D v_top (liftPt2D z_hi '' polyEdgeSet2D Q_hi₁) =
          coneSet3D v_top (liftPt2D z_hi '' polyEdgeSet2D Q_lo₁) := by
      rw [Set.image_comp,
        (hUp_F₁ (polyEdgeSet2D Q_hi₁) hQhi₁_sub_sq).2, hImg_ψ₁_Qhi₁,
        (hUp_F₂ I_lo hIlo_sub_sq).2, hImg_hk_Ilo]
    dsimp only [hybridSweepSurf]
    rw [hSublevelSplit, Set.union_assoc A_low, Set.image_union, Set.image_union,
      hImg_F₂F₁_Alow, hF₂F₁_rest, hTopCone]

  
  obtain ⟨Φ_hi, Φ_hi_inv, hPL_hi, hImg_hi⟩ :=
    hSlabStep z_hi₁ (v_k 2 + ε) Q_hi₁ Q_hi hFlow_hi hz_cone
  obtain ⟨Φ_lo, Φ_lo_inv, hPL_lo, hImg_lo⟩ :=
    hSlabStep (v_k 2 - ε) z_lo Q_lo Q_lo₁ hFlow_lo (le_of_lt hz_lo_lt_hi)

  have hPL_mid : IsGlobalPLHomeoR3 (F₂ ∘ F₁) (F₁_inv ∘ F₂_inv) :=
    hPL_comp F₁ F₁_inv F₂ F₂_inv hPL_F₁ hPL_F₂
  have hPL_12 : IsGlobalPLHomeoR3 ((F₂ ∘ F₁) ∘ Φ_hi) (Φ_hi_inv ∘ (F₁_inv ∘ F₂_inv)) :=
    hPL_comp Φ_hi Φ_hi_inv (F₂ ∘ F₁) (F₁_inv ∘ F₂_inv) hPL_hi hPL_mid
  refine ⟨Φ_lo ∘ ((F₂ ∘ F₁) ∘ Φ_hi), (Φ_hi_inv ∘ (F₁_inv ∘ F₂_inv)) ∘ Φ_lo_inv,
    hPL_comp ((F₂ ∘ F₁) ∘ Φ_hi) (Φ_hi_inv ∘ (F₁_inv ∘ F₂_inv)) Φ_lo Φ_lo_inv hPL_12 hPL_lo, ?_⟩
  rw [Set.image_comp, Set.image_comp, hImg_hi, hHybrid_F₂F₁, hImg_lo]


theorem zero_saddle_sphere_global_pl_straightening (K : List (R3 × R3 × R3)) (e_dir : R3)
    (hSphere : IsPoly2Sphere K)
    (hGen : IsGenericHeightDir K e_dir)
    (hZero : sphereSaddleMult K e_dir = 0) :
    ∃ Ψ Ψ_inv : R3 → R3,
      IsGlobalPLHomeoR3 Ψ Ψ_inv ∧
      Ψ '' surfCarrier K = plCubeBdry 1 :=
by
  obtain ⟨hPL_comp, hBoxExt, hPoly2D, hOrtho, hBicone⟩ :=
    planar_polygon_schoenflies_and_extruded_bicone
  obtain ⟨O, O_inv, K', hPL_O, hCarrier_K', hSphere_K', hGen_K', hZero_K'⟩ :=
    hOrtho K e_dir hSphere hGen hZero
  obtain ⟨R₀, verts, ε, P_slab_lo, P_slab_hi, Q_bot, Q_top,
      hR₀, hε, hLenVerts, _, hStepZ, hEnds, hSlabs, hVertCones⟩ :=
    zero_saddle_sphere_euler_and_slice_structure K' hSphere_K' hGen_K' hZero_K'
  have hHybridCongr : ∀ (S : Set R3) (Q₁ Q₂ : List (ℝ × ℝ)) (t z_hi : ℝ) (v_top : R3),
      polyEdgeSet2D Q₁ = polyEdgeSet2D Q₂ →
      hybridSweepSurf S Q₁ t z_hi v_top = hybridSweepSurf S Q₂ t z_hi v_top := by
    intro S Q₁ Q₂ t z_hi v_top hEq
    simp only [hybridSweepSurf, hEq]
  have hVertGap : ∀ (i d : ℕ) (h : i + d + 1 < verts.length),
      (verts[i]'(by omega)) 2 + 4 * ε < (verts[i + d + 1]'h) 2 := by
    intro i d
    induction d with
    | zero =>
      intro h
      simpa only [Nat.add_zero] using hStepZ i h
    | succ d ih =>
      intro h
      have h1 : (verts[i]'(by omega)) 2 + 4 * ε < (verts[i + d + 1]'(by omega)) 2 :=
        ih (by omega)
      have h2 : (verts[i + d + 1]'(by omega)) 2 + 4 * ε <
          (verts[(i + d + 1) + 1]'(by omega)) 2 :=
        hStepZ (i + d + 1) (by omega)
      have hidx : (verts[(i + d + 1) + 1]'(by omega)) = (verts[i + (d + 1) + 1]'h) := rfl
      rw [hidx] at h2
      linarith
  have hLtVertZ : ∀ (a b : ℕ) (ha : a < b) (hb : b < verts.length),
      (verts[a]'(Nat.lt_trans ha hb)) 2 + 4 * ε < (verts[b]'hb) 2 := by
    intro a b ha hb
    have h := hVertGap a (b - a - 1) (by omega)
    have hcongr : verts[a + (b - a - 1) + 1]'(by omega) = verts[b]'hb := by
      congr 1; omega
    rw [hcongr] at h
    exact h
  have hLeVertZ : ∀ (a b : ℕ) (hle : a ≤ b) (hb : b < verts.length),
      (verts[a]'(Nat.lt_of_le_of_lt hle hb)) 2 ≤ (verts[b]'hb) 2 := by
    intro a b hle hb
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · linarith [hLtVertZ a b hlt hb]
  have h0 : 0 < verts.length := by omega
  have hN : verts.length - 1 < verts.length := by omega
  obtain ⟨hv₀_x, hv₀_y, hvN_x, hvN_y, hSimp0, hBound0, hBotCone, hTopCone, hTopSlice⟩ :=
    hEnds h0 hN
  let v₀ : R3 := verts[0]'h0
  let v_N : R3 := verts[verts.length - 1]'hN
  let z_hi : ℝ := v_N 2 - ε
  have hz_hi_lt : z_hi < v_N 2 := by
    dsimp only [z_hi]
    linarith
  have hInitSurf :
      hybridSweepSurf (surfCarrier K') (P_slab_hi (verts.length - 2)) z_hi z_hi v_N =
        surfCarrier K' := by
    apply Set.Subset.antisymm
    · intro y hy
      rcases hy with (hy_lo | hy_mid) | hy_cone
      · exact hy_lo.1
      · rcases hy_mid with ⟨hlo, hhi, hxy⟩
        have hy2 : y 2 = z_hi := le_antisymm hhi hlo
        have hy_lift : liftPt2D z_hi (y 0, y 1) = y := by
          ext i
          fin_cases i <;> simp [liftPt2D, BraidClosure.mkR3, hy2]
        have hmem : y ∈ liftPt2D z_hi '' polyEdgeSet2D (P_slab_hi (verts.length - 2)) :=
          ⟨(y 0, y 1), hxy, hy_lift⟩
        dsimp only [z_hi, v_N] at hmem
        rw [← hTopSlice] at hmem
        exact hmem.1
      · dsimp only [z_hi, v_N] at hy_cone
        rw [← hTopCone] at hy_cone
        exact hy_cone.1
    · intro y hy
      rcases le_total (y 2) z_hi with hle | hge
      · exact Or.inl (Or.inl ⟨hy, hle⟩)
      · right
        dsimp only [z_hi, v_N] at hge ⊢
        rw [← hTopCone]
        exact ⟨hy, hge⟩
  have hSlabCb : ∀ (a b : ℝ) (P_a P_b : List (ℝ × ℝ)),
      ValidSlabPolygonFlow (surfCarrier K') R₀ a b P_a P_b →
      b ≤ z_hi →
      ∃ Φ Φ_inv : R3 → R3,
        IsGlobalPLHomeoR3 Φ Φ_inv ∧
        Φ '' hybridSweepSurf (surfCarrier K') P_b b z_hi v_N =
          hybridSweepSurf (surfCarrier K') P_a a z_hi v_N := by
    intro a b P_a P_b hFlow hb
    exact slab_polygon_flow_hybrid_sweep_step hPL_comp hBoxExt hPoly2D
      (surfCarrier K') R₀ a b z_hi P_a P_b v_N hFlow hb hz_hi_lt hvN_x hvN_y
  have hSweep : ∀ (j : ℕ) (hj1 : j + 1 < verts.length),
      ∃ Ψ_j Ψ_j_inv : R3 → R3,
        IsGlobalPLHomeoR3 Ψ_j Ψ_j_inv ∧
        Ψ_j '' hybridSweepSurf (surfCarrier K') (P_slab_hi j)
            ((verts[j + 1]'hj1) 2 - ε) z_hi v_N =
          hybridSweepSurf (surfCarrier K') (P_slab_lo 0) (v₀ 2 + ε) z_hi v_N := by
    intro j
    induction j with
    | zero =>
      intro hj1
      have hv1_le : (verts[1]'hj1) 2 ≤ v_N 2 :=
        hLeVertZ 1 (verts.length - 1) (by omega) hN
      have hb_le : (verts[1]'hj1) 2 - ε ≤ z_hi := by
        dsimp only [z_hi]; linarith
      exact hSlabCb (v₀ 2 + ε) ((verts[1]'hj1) 2 - ε) (P_slab_lo 0) (P_slab_hi 0)
        (hSlabs 0 hj1) hb_le
    | succ j ih =>
      intro hj2
      have hj1 : j + 1 < verts.length := Nat.lt_of_succ_lt hj2
      obtain ⟨Ψ_j, Ψ_j_inv, hPL_j, hImg_j⟩ := ih hj1
      have hv2_le : (verts[j + 2]'hj2) 2 ≤ v_N 2 :=
        hLeVertZ (j + 2) (verts.length - 1) (by omega) hN
      have hb_slab : (verts[j + 2]'hj2) 2 - ε ≤ z_hi := by
        dsimp only [z_hi]; linarith
      obtain ⟨Φ_slab, Φ_slab_inv, hPL_slab, hImg_slab⟩ :=
        hSlabCb ((verts[j + 1]'hj1) 2 + ε) ((verts[j + 2]'hj2) 2 - ε)
          (P_slab_lo (j + 1)) (P_slab_hi (j + 1))
          (hSlabs (j + 1) hj2) hb_slab
      obtain ⟨hEdgeBot, hEdgeTop, hVCone⟩ :=
        hVertCones (j + 1) (by omega) hj2
      have hv1_lt : (verts[j + 1]'hj1) 2 + 4 * ε < v_N 2 :=
        hLtVertZ (j + 1) (verts.length - 1) (by omega) hN
      have hb_vert : (verts[j + 1]'hj1) 2 + ε ≤ z_hi := by
        dsimp only [z_hi]; linarith
      obtain ⟨Φ_vert, Φ_vert_inv, hPL_vert, hImg_vert⟩ :=
        intermediate_vertex_box_cone_hybrid_sweep_step hPL_comp hBoxExt hPoly2D
          (surfCarrier K') R₀ (verts[j + 1]'hj1) v_N ε z_hi
          (Q_bot (j + 1)) (Q_top (j + 1))
          hSlabCb hVCone hb_vert hz_hi_lt hvN_x hvN_y
      refine ⟨Ψ_j ∘ (Φ_vert ∘ Φ_slab), (Φ_slab_inv ∘ Φ_vert_inv) ∘ Ψ_j_inv,
        hPL_comp (Φ_vert ∘ Φ_slab) (Φ_slab_inv ∘ Φ_vert_inv) Ψ_j Ψ_j_inv
          (hPL_comp Φ_slab Φ_slab_inv Φ_vert Φ_vert_inv hPL_slab hPL_vert) hPL_j, ?_⟩
      rw [Set.image_comp, Set.image_comp, hImg_slab,
        ← hHybridCongr (surfCarrier K') (Q_top (j + 1)) (P_slab_lo (j + 1))
            ((verts[j + 1]'hj1) 2 + ε) z_hi v_N hEdgeTop,
        hImg_vert,
        hHybridCongr (surfCarrier K') (Q_bot (j + 1)) (P_slab_hi j)
            ((verts[j + 1]'hj1) 2 - ε) z_hi v_N hEdgeBot,
        hImg_j]
  have hj_top : (verts.length - 2) + 1 < verts.length := by omega
  obtain ⟨Ψ_sweep, Ψ_sweep_inv, hPL_sweep, hImg_sweep⟩ :=
    hSweep (verts.length - 2) hj_top
  have hIdxTop : verts[(verts.length - 2) + 1]'hj_top = v_N := by
    dsimp only [v_N]
    congr 1
    omega
  have hZTop : (verts[(verts.length - 2) + 1]'hj_top) 2 - ε = z_hi := by
    rw [hIdxTop]
  rw [hZTop, hInitSurf] at hImg_sweep
  have hEndEqBicone :
      hybridSweepSurf (surfCarrier K') (P_slab_lo 0) (v₀ 2 + ε) z_hi v_N =
        extrudedBiconeSurf (P_slab_lo 0) (v₀ 2 + ε) z_hi v₀ v_N := by
    dsimp only [hybridSweepSurf, extrudedBiconeSurf, v₀]
    rw [hBotCone]
  have hv0_lt_vN : v₀ 2 + 4 * ε < v_N 2 :=
    hLtVertZ 0 (verts.length - 1) (by omega) hN
  have hz_lo_lt_hi : v₀ 2 + ε < z_hi := by
    dsimp only [z_hi]
    linarith
  have hv0_lt_lo : v₀ 2 < v₀ 2 + ε := by linarith
  obtain ⟨Ψ_bicone, Ψ_bicone_inv, hPL_bicone, hImg_bicone⟩ :=
    hBicone R₀ (v₀ 2 + ε) z_hi (P_slab_lo 0) v₀ v_N
      hR₀ hz_lo_lt_hi hv0_lt_lo hz_hi_lt hv₀_x hv₀_y hvN_x hvN_y hSimp0 hBound0
  refine ⟨Ψ_bicone ∘ (Ψ_sweep ∘ O), (O_inv ∘ Ψ_sweep_inv) ∘ Ψ_bicone_inv,
    hPL_comp (Ψ_sweep ∘ O) (O_inv ∘ Ψ_sweep_inv) Ψ_bicone Ψ_bicone_inv
      (hPL_comp O O_inv Ψ_sweep Ψ_sweep_inv hPL_O hPL_sweep) hPL_bicone, ?_⟩
  rw [Set.image_comp, Set.image_comp, ← hCarrier_K', hImg_sweep, hEndEqBicone, hImg_bicone]


theorem open_face_patch_normalization (hCompPL : ∀ Φ₁ Φ₁_inv Φ₂ Φ₂_inv : R3 → R3,
      IsGlobalPLHomeoR3 Φ₁ Φ₁_inv →
      IsGlobalPLHomeoR3 Φ₂ Φ₂_inv →
      IsGlobalPLHomeoR3 (Φ₂ ∘ Φ₁) (Φ₁_inv ∘ Φ₂_inv))
    (hSplitCube : ∀ (R : ℝ), 0 < R → ∀ (planes : List (R3 × ℝ)),
      ∃ cells : List PolyCell3,
        IsPolyCellPartition (closedCube3 R) cells ∧
        ∀ H ∈ cells, ∀ p ∈ planes,
          (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x))
    (A_pos A_cap Γ : Set R3)
    (hClosed_pos : IsClosed A_pos)
    (hUnion : A_pos ∪ A_cap = plCubeBdry 1)
    (hInter : A_pos ∩ A_cap = Γ)
    (hNe_cap : (A_cap \ Γ).Nonempty) :
    ∃ Ψ_norm Ψ_norm_inv : R3 → R3,
      IsGlobalPLHomeoR3 Ψ_norm Ψ_norm_inv ∧
      Ψ_norm '' closedCube3 1 = closedCube3 1 ∧
      Ψ_norm '' plCubeBdry 1 = plCubeBdry 1 ∧
      plCubeBotPatch ⊆ Ψ_norm '' (A_cap \ Γ) :=
by
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_mkR3 : ∀ {f₀ f₁ f₂ : R3 → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x : R3 => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro f₀ f₁ f₂ hf₀ hf₁ hf₂
    unfold BraidClosure.mkR3
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simpa using hf₀
    · simpa using hf₁
    · simpa using hf₂
  have hLinearPA : ∀ {Φ : R3 → R3},
      Continuous Φ →
      (∀ x y : R3, Φ (x + y) = Φ x + Φ y) →
      (∀ (r : ℝ) (x : R3), Φ (r • x) = r • Φ x) →
      ∀ R : ℝ, 0 < R → IsPiecewiseAffineMapOn (closedCube3 R) Φ := by
    intro Φ hCont hAdd hSmul R hR
    obtain ⟨cells, hPart, _⟩ := hSplitCube R hR []
    let L : R3 →ₗ[ℝ] R3 := {
      toFun := Φ
      map_add' := hAdd
      map_smul' := fun r x => by simpa using hSmul r x
    }
    refine ⟨hCont.continuousOn, cells, hPart, ?_⟩
    intro H _
    exact ⟨L.toAffineMap, fun _ _ => rfl⟩
  have hCubeBdryEq : ∀ {Φ Φ_inv : R3 → R3},
      (∀ y : R3, Φ (Φ_inv y) = y) →
      (∀ x : R3, x ∈ closedCube3 1 ↔ Φ x ∈ closedCube3 1) →
      (∀ x : R3, x ∈ openCube3 1 ↔ Φ x ∈ openCube3 1) →
      Φ '' closedCube3 1 = closedCube3 1 ∧ Φ '' plCubeBdry 1 = plCubeBdry 1 := by
    intro Φ Φ_inv hRight hClosedIff hOpenIff
    constructor
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hClosedIff x).mp hx
      · intro hy
        refine ⟨Φ_inv y, ?_, hRight y⟩
        apply (hClosedIff (Φ_inv y)).mpr
        rwa [hRight y]
    · have hBdryIff : ∀ x : R3, x ∈ plCubeBdry 1 ↔ Φ x ∈ plCubeBdry 1 := by
        intro x
        exact and_congr (hClosedIff x) (not_congr (hOpenIff x))
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hBdryIff x).mp hx
      · intro hy
        refine ⟨Φ_inv y, ?_, hRight y⟩
        apply (hBdryIff (Φ_inv y)).mpr
        rwa [hRight y]
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun a b c => by simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun a b c => by simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun a b c => by simp [BraidClosure.mkR3]

  
  have hDiffEq : A_cap \ Γ = plCubeBdry 1 \ A_pos := by
    ext x
    constructor
    · rintro ⟨hx_cap, hx_not_Γ⟩
      refine ⟨?_, ?_⟩
      · rw [← hUnion]
        exact Or.inr hx_cap
      · intro hx_pos
        apply hx_not_Γ
        rw [← hInter]
        exact ⟨hx_pos, hx_cap⟩
    · rintro ⟨hx_bdry, hx_not_pos⟩
      refine ⟨?_, ?_⟩
      · rw [← hUnion] at hx_bdry
        rcases hx_bdry with hx_pos | hx_cap
        · exact absurd hx_pos hx_not_pos
        · exact hx_cap
      · intro hx_Γ
        rw [← hInter] at hx_Γ
        exact hx_not_pos hx_Γ.1
  have hNe_bdry : (plCubeBdry 1 \ A_pos).Nonempty := by rwa [← hDiffEq]
  obtain ⟨p_raw, hp_bdry, hp_not_pos⟩ := hNe_bdry
  obtain ⟨δ, hδ_pos, hBall⟩ := Metric.isOpen_iff.mp hClosed_pos.isOpen_compl p_raw hp_not_pos
  have hp_le : ∀ i : Fin 3, |p_raw i| ≤ 1 := hp_bdry.1
  have hp_not_open : ¬ ∀ i : Fin 3, |p_raw i| < 1 := hp_bdry.2
  obtain ⟨k, hk_not_lt⟩ := not_forall.mp hp_not_open
  have hk_abs : |p_raw k| = 1 := le_antisymm (hp_le k) (not_lt.mp hk_not_lt)
  let σ : ℝ := p_raw k
  have hσ : σ = 1 ∨ σ = -1 := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hk_abs
  have hσ_abs_one : |σ| = 1 := hk_abs
  let η : ℝ := min (1 / 2) (δ / 4)
  let r₀ : ℝ := η / 2
  let p₀ : R3 := (1 - η) • p_raw
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_le_δ : η ≤ δ / 4 := min_le_right _ _
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
  have h1η_pos : 0 < 1 - η := by linarith
  have hp₀_apply : ∀ i : Fin 3, p₀ i = (1 - η) * p_raw i := by
    intro i
    simp [p₀]
  have hMargin : ∀ i : Fin 3, |p₀ i| + r₀ < 1 := by
    intro i
    rw [hp₀_apply i, abs_mul, abs_of_pos h1η_pos]
    have hmul : (1 - η) * |p_raw i| ≤ (1 - η) * 1 :=
      mul_le_mul_of_nonneg_left (hp_le i) (le_of_lt h1η_pos)
    dsimp only [r₀]
    linarith
  have hPatchSub : ∀ x : R3, x k = σ → (∀ j : Fin 3, j ≠ k → |x j - p₀ j| ≤ r₀) →
      x ∈ A_cap \ Γ := by
    intro x hxk hxj
    rw [hDiffEq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      by_cases hik : i = k
      · rw [hik, hxk, hσ_abs_one]
      · have h1 : |x i| ≤ |x i - p₀ i| + |p₀ i| := by
          simpa only [sub_add_cancel] using abs_add_le (x i - p₀ i) (p₀ i)
        have h2 : |x i - p₀ i| ≤ r₀ := hxj i hik
        have h3 : |p₀ i| + r₀ < 1 := hMargin i
        linarith
    · intro hopen
      have hlt : |x k| < 1 := hopen k
      rw [hxk, hσ_abs_one] at hlt
      linarith
    · have hx_coord_dist : ∀ i : Fin 3, |x i - p_raw i| ≤ (3 / 8) * δ := by
        intro i
        by_cases hik : i = k
        · rw [hik, hxk]
          change |σ - σ| ≤ (3 / 8) * δ
          simp only [sub_self, abs_zero]
          linarith
        · have hsplit : x i - p_raw i = (x i - p₀ i) + (-(η * p_raw i)) := by
            rw [hp₀_apply i]
            ring
          rw [hsplit]
          have htri : |(x i - p₀ i) + -(η * p_raw i)| ≤ |x i - p₀ i| + |-(η * p_raw i)| :=
            abs_add_le _ _
          have hneg : |-(η * p_raw i)| = η * |p_raw i| := by
            rw [abs_neg, abs_mul, abs_of_pos hη_pos]
          have h2 : |x i - p₀ i| ≤ r₀ := hxj i hik
          have h3 : η * |p_raw i| ≤ η * 1 :=
            mul_le_mul_of_nonneg_left (hp_le i) (le_of_lt hη_pos)
          dsimp only [r₀] at h2
          linarith
      have hsq : ∀ i : Fin 3, |x i - p_raw i| ^ 2 ≤ (9 / 64) * δ ^ 2 := by
        intro i
        have hhi : |x i - p_raw i| ≤ (3 / 8) * δ := hx_coord_dist i
        have hlo : 0 ≤ |x i - p_raw i| := abs_nonneg _
        nlinarith
      have hdist_sq : dist x p_raw ^ 2 =
          |x 0 - p_raw 0| ^ 2 + |x 1 - p_raw 1| ^ 2 + |x 2 - p_raw 2| ^ 2 := by
        rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_three]
        simp only [Real.dist_eq]
      have hsq0 := hsq 0
      have hsq1 := hsq 1
      have hsq2 := hsq 2
      have hdist_nonneg : 0 ≤ dist x p_raw := dist_nonneg
      have hdist_lt : dist x p_raw < δ := by nlinarith
      exact hBall (Metric.mem_ball.mpr hdist_lt)

  
  have hσ_mul : ∀ t : ℝ, σ * (σ * t) = t := by
    intro t
    rcases hσ with hσ1 | hσ1 <;> rw [hσ1] <;> ring
  have hStep3 : ∃ (P_perm P_perm_inv : R3 → R3) (a₀ b₀ : ℝ),
      IsGlobalPLHomeoR3 P_perm P_perm_inv ∧
      P_perm '' closedCube3 1 = closedCube3 1 ∧
      P_perm '' plCubeBdry 1 = plCubeBdry 1 ∧
      |a₀| + r₀ < 1 ∧
      |b₀| + r₀ < 1 ∧
      (∀ y : R3, y 2 = -1 → |y 0 - a₀| ≤ r₀ → |y 1 - b₀| ≤ r₀ →
        (P_perm_inv y) k = σ ∧ ∀ j : Fin 3, j ≠ k → |(P_perm_inv y) j - p₀ j| ≤ r₀) := by
    fin_cases k
    · let P_perm : R3 → R3 := fun x => BraidClosure.mkR3 (x 1) (x 2) ((-σ) * x 0)
      let P_perm_inv : R3 → R3 := fun y => BraidClosure.mkR3 ((-σ) * y 2) (y 0) (y 1)
      have hCont : Continuous P_perm :=
        hCont_mkR3 (hCont_coord 1) (hCont_coord 2) (continuous_const.mul (hCont_coord 0))
      have hCont_inv : Continuous P_perm_inv :=
        hCont_mkR3 (continuous_const.mul (hCont_coord 2)) (hCont_coord 0) (hCont_coord 1)
      have hAdd : ∀ x y : R3, P_perm (x + y) = P_perm x + P_perm y := by
        intro x y; ext i; fin_cases i <;> simp [P_perm, BraidClosure.mkR3]; ring
      have hSmul : ∀ (r : ℝ) (x : R3), P_perm (r • x) = r • P_perm x := by
        intro r x; ext i; fin_cases i <;> simp [P_perm, BraidClosure.mkR3]; ring
      have hAdd_inv : ∀ x y : R3, P_perm_inv (x + y) = P_perm_inv x + P_perm_inv y := by
        intro x y; ext i; fin_cases i <;> simp [P_perm_inv, BraidClosure.mkR3]; ring
      have hSmul_inv : ∀ (r : ℝ) (x : R3), P_perm_inv (r • x) = r • P_perm_inv x := by
        intro r x; ext i; fin_cases i <;> simp [P_perm_inv, BraidClosure.mkR3]; ring
      have hLeft : ∀ x : R3, P_perm_inv (P_perm x) = x := by
        intro x
        ext i
        fin_cases i
        · simp [P_perm, P_perm_inv, BraidClosure.mkR3, hσ_mul]
        · simp [P_perm, P_perm_inv, BraidClosure.mkR3]
        · simp [P_perm, P_perm_inv, BraidClosure.mkR3]
      have hRight : ∀ y : R3, P_perm (P_perm_inv y) = y := by
        intro y
        ext i
        fin_cases i
        · simp [P_perm, P_perm_inv, BraidClosure.mkR3]
        · simp [P_perm, P_perm_inv, BraidClosure.mkR3]
        · simp [P_perm, P_perm_inv, BraidClosure.mkR3, hσ_mul]
      have hPL : IsGlobalPLHomeoR3 P_perm P_perm_inv :=
        ⟨hCont, hCont_inv, hLeft, hRight, fun R hR =>
          ⟨hLinearPA hCont hAdd hSmul R hR, hLinearPA hCont_inv hAdd_inv hSmul_inv R hR⟩⟩
      have hClosedIff : ∀ x : R3, x ∈ closedCube3 1 ↔ P_perm x ∈ closedCube3 1 := by
        intro x
        constructor
        · intro hx i
          fin_cases i
          · simpa [P_perm, BraidClosure.mkR3] using hx 1
          · simpa [P_perm, BraidClosure.mkR3] using hx 2
          · simpa [P_perm, BraidClosure.mkR3, hσ_abs_one] using hx 0
        · intro hx i
          fin_cases i
          · simpa [P_perm, BraidClosure.mkR3, hσ_abs_one] using hx 2
          · simpa [P_perm, BraidClosure.mkR3] using hx 0
          · simpa [P_perm, BraidClosure.mkR3] using hx 1
      have hOpenIff : ∀ x : R3, x ∈ openCube3 1 ↔ P_perm x ∈ openCube3 1 := by
        intro x
        constructor
        · intro hx i
          fin_cases i
          · simpa [P_perm, BraidClosure.mkR3] using hx 1
          · simpa [P_perm, BraidClosure.mkR3] using hx 2
          · simpa [P_perm, BraidClosure.mkR3, hσ_abs_one] using hx 0
        · intro hx i
          fin_cases i
          · simpa [P_perm, BraidClosure.mkR3, hσ_abs_one] using hx 2
          · simpa [P_perm, BraidClosure.mkR3] using hx 0
          · simpa [P_perm, BraidClosure.mkR3] using hx 1
      obtain ⟨hCube, hBdry⟩ := hCubeBdryEq hRight hClosedIff hOpenIff
      refine ⟨P_perm, P_perm_inv, p₀ 1, p₀ 2, hPL, hCube, hBdry, hMargin 1, hMargin 2, ?_⟩
      intro y hy2 hy0 hy1
      refine ⟨?_, ?_⟩
      · simp [P_perm_inv, BraidClosure.mkR3, hy2]
      · intro j hj
        fin_cases j
        · exact absurd rfl hj
        · simpa [P_perm_inv, BraidClosure.mkR3] using hy0
        · simpa [P_perm_inv, BraidClosure.mkR3] using hy1
    · let P_perm : R3 → R3 := fun x => BraidClosure.mkR3 (x 0) (x 2) ((-σ) * x 1)
      let P_perm_inv : R3 → R3 := fun y => BraidClosure.mkR3 (y 0) ((-σ) * y 2) (y 1)
      have hCont : Continuous P_perm :=
        hCont_mkR3 (hCont_coord 0) (hCont_coord 2) (continuous_const.mul (hCont_coord 1))
      have hCont_inv : Continuous P_perm_inv :=
        hCont_mkR3 (hCont_coord 0) (continuous_const.mul (hCont_coord 2)) (hCont_coord 1)
      have hAdd : ∀ x y : R3, P_perm (x + y) = P_perm x + P_perm y := by
        intro x y; ext i; fin_cases i <;> simp [P_perm, BraidClosure.mkR3]; ring
      have hSmul : ∀ (r : ℝ) (x : R3), P_perm (r • x) = r • P_perm x := by
        intro r x; ext i; fin_cases i <;> simp [P_perm, BraidClosure.mkR3]; ring
      have hAdd_inv : ∀ x y : R3, P_perm_inv (x + y) = P_perm_inv x + P_perm_inv y := by
        intro x y; ext i; fin_cases i <;> simp [P_perm_inv, BraidClosure.mkR3]; ring
      have hSmul_inv : ∀ (r : ℝ) (x : R3), P_perm_inv (r • x) = r • P_perm_inv x := by
        intro r x; ext i; fin_cases i <;> simp [P_perm_inv, BraidClosure.mkR3]; ring
      have hLeft : ∀ x : R3, P_perm_inv (P_perm x) = x := by
        intro x
        ext i
        fin_cases i
        · simp [P_perm, P_perm_inv, BraidClosure.mkR3]
        · simp [P_perm, P_perm_inv, BraidClosure.mkR3, hσ_mul]
        · simp [P_perm, P_perm_inv, BraidClosure.mkR3]
      have hRight : ∀ y : R3, P_perm (P_perm_inv y) = y := by
        intro y
        ext i
        fin_cases i
        · simp [P_perm, P_perm_inv, BraidClosure.mkR3]
        · simp [P_perm, P_perm_inv, BraidClosure.mkR3]
        · simp [P_perm, P_perm_inv, BraidClosure.mkR3, hσ_mul]
      have hPL : IsGlobalPLHomeoR3 P_perm P_perm_inv :=
        ⟨hCont, hCont_inv, hLeft, hRight, fun R hR =>
          ⟨hLinearPA hCont hAdd hSmul R hR, hLinearPA hCont_inv hAdd_inv hSmul_inv R hR⟩⟩
      have hClosedIff : ∀ x : R3, x ∈ closedCube3 1 ↔ P_perm x ∈ closedCube3 1 := by
        intro x
        constructor
        · intro hx i
          fin_cases i
          · simpa [P_perm, BraidClosure.mkR3] using hx 0
          · simpa [P_perm, BraidClosure.mkR3] using hx 2
          · simpa [P_perm, BraidClosure.mkR3, hσ_abs_one] using hx 1
        · intro hx i
          fin_cases i
          · simpa [P_perm, BraidClosure.mkR3] using hx 0
          · simpa [P_perm, BraidClosure.mkR3, hσ_abs_one] using hx 2
          · simpa [P_perm, BraidClosure.mkR3] using hx 1
      have hOpenIff : ∀ x : R3, x ∈ openCube3 1 ↔ P_perm x ∈ openCube3 1 := by
        intro x
        constructor
        · intro hx i
          fin_cases i
          · simpa [P_perm, BraidClosure.mkR3] using hx 0
          · simpa [P_perm, BraidClosure.mkR3] using hx 2
          · simpa [P_perm, BraidClosure.mkR3, hσ_abs_one] using hx 1
        · intro hx i
          fin_cases i
          · simpa [P_perm, BraidClosure.mkR3] using hx 0
          · simpa [P_perm, BraidClosure.mkR3, hσ_abs_one] using hx 2
          · simpa [P_perm, BraidClosure.mkR3] using hx 1
      obtain ⟨hCube, hBdry⟩ := hCubeBdryEq hRight hClosedIff hOpenIff
      refine ⟨P_perm, P_perm_inv, p₀ 0, p₀ 2, hPL, hCube, hBdry, hMargin 0, hMargin 2, ?_⟩
      intro y hy2 hy0 hy1
      refine ⟨?_, ?_⟩
      · simp [P_perm_inv, BraidClosure.mkR3, hy2]
      · intro j hj
        fin_cases j
        · simpa [P_perm_inv, BraidClosure.mkR3] using hy0
        · exact absurd rfl hj
        · simpa [P_perm_inv, BraidClosure.mkR3] using hy1
    · let P_perm : R3 → R3 := fun x => BraidClosure.mkR3 (x 0) (x 1) ((-σ) * x 2)
      let P_perm_inv : R3 → R3 := fun y => BraidClosure.mkR3 (y 0) (y 1) ((-σ) * y 2)
      have hCont : Continuous P_perm :=
        hCont_mkR3 (hCont_coord 0) (hCont_coord 1) (continuous_const.mul (hCont_coord 2))
      have hCont_inv : Continuous P_perm_inv :=
        hCont_mkR3 (hCont_coord 0) (hCont_coord 1) (continuous_const.mul (hCont_coord 2))
      have hAdd : ∀ x y : R3, P_perm (x + y) = P_perm x + P_perm y := by
        intro x y; ext i; fin_cases i <;> simp [P_perm, BraidClosure.mkR3]; ring
      have hSmul : ∀ (r : ℝ) (x : R3), P_perm (r • x) = r • P_perm x := by
        intro r x; ext i; fin_cases i <;> simp [P_perm, BraidClosure.mkR3]; ring
      have hAdd_inv : ∀ x y : R3, P_perm_inv (x + y) = P_perm_inv x + P_perm_inv y := by
        intro x y; ext i; fin_cases i <;> simp [P_perm_inv, BraidClosure.mkR3]; ring
      have hSmul_inv : ∀ (r : ℝ) (x : R3), P_perm_inv (r • x) = r • P_perm_inv x := by
        intro r x; ext i; fin_cases i <;> simp [P_perm_inv, BraidClosure.mkR3]; ring
      have hLeft : ∀ x : R3, P_perm_inv (P_perm x) = x := by
        intro x
        ext i
        fin_cases i
        · simp [P_perm, P_perm_inv, BraidClosure.mkR3]
        · simp [P_perm, P_perm_inv, BraidClosure.mkR3]
        · simp [P_perm, P_perm_inv, BraidClosure.mkR3, hσ_mul]
      have hRight : ∀ y : R3, P_perm (P_perm_inv y) = y := by
        intro y
        ext i
        fin_cases i
        · simp [P_perm, P_perm_inv, BraidClosure.mkR3]
        · simp [P_perm, P_perm_inv, BraidClosure.mkR3]
        · simp [P_perm, P_perm_inv, BraidClosure.mkR3, hσ_mul]
      have hPL : IsGlobalPLHomeoR3 P_perm P_perm_inv :=
        ⟨hCont, hCont_inv, hLeft, hRight, fun R hR =>
          ⟨hLinearPA hCont hAdd hSmul R hR, hLinearPA hCont_inv hAdd_inv hSmul_inv R hR⟩⟩
      have hClosedIff : ∀ x : R3, x ∈ closedCube3 1 ↔ P_perm x ∈ closedCube3 1 := by
        intro x
        constructor
        · intro hx i
          fin_cases i
          · simpa [P_perm, BraidClosure.mkR3] using hx 0
          · simpa [P_perm, BraidClosure.mkR3] using hx 1
          · simpa [P_perm, BraidClosure.mkR3, hσ_abs_one] using hx 2
        · intro hx i
          fin_cases i
          · simpa [P_perm, BraidClosure.mkR3] using hx 0
          · simpa [P_perm, BraidClosure.mkR3] using hx 1
          · simpa [P_perm, BraidClosure.mkR3, hσ_abs_one] using hx 2
      have hOpenIff : ∀ x : R3, x ∈ openCube3 1 ↔ P_perm x ∈ openCube3 1 := by
        intro x
        constructor
        · intro hx i
          fin_cases i
          · simpa [P_perm, BraidClosure.mkR3] using hx 0
          · simpa [P_perm, BraidClosure.mkR3] using hx 1
          · simpa [P_perm, BraidClosure.mkR3, hσ_abs_one] using hx 2
        · intro hx i
          fin_cases i
          · simpa [P_perm, BraidClosure.mkR3] using hx 0
          · simpa [P_perm, BraidClosure.mkR3] using hx 1
          · simpa [P_perm, BraidClosure.mkR3, hσ_abs_one] using hx 2
      obtain ⟨hCube, hBdry⟩ := hCubeBdryEq hRight hClosedIff hOpenIff
      refine ⟨P_perm, P_perm_inv, p₀ 0, p₀ 1, hPL, hCube, hBdry, hMargin 0, hMargin 1, ?_⟩
      intro y hy2 hy0 hy1
      refine ⟨?_, ?_⟩
      · simp [P_perm_inv, BraidClosure.mkR3, hy2]
      · intro j hj
        fin_cases j
        · simpa [P_perm_inv, BraidClosure.mkR3] using hy0
        · simpa [P_perm_inv, BraidClosure.mkR3] using hy1
        · exact absurd rfl hj
  obtain ⟨P_perm, P_perm_inv, a₀, b₀, hPL_P, hCube_P, hBdry_P, ha₀, hb₀, hPre_P⟩ := hStep3

  
  let pl1D5Piece : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
    fun t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ t =>
      let m₁ : ℝ := (s₂ - s₁) / (t₂ - t₁)
      let m₂ : ℝ := (s₃ - s₂) / (t₃ - t₂)
      let m₃ : ℝ := (s₄ - s₃) / (t₄ - t₃)
      s₁ + (t - t₁) +
        (m₁ - 1) * max 0 (t - t₁) +
        (m₂ - m₁) * max 0 (t - t₂) +
        (m₃ - m₂) * max 0 (t - t₃) +
        (1 - m₃) * max 0 (t - t₄)
  have hCont1D : ∀ (t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ : ℝ),
      Continuous (pl1D5Piece t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄) := by
    intro t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄
    dsimp only [pl1D5Piece]
    have hsub : ∀ c : ℝ, Continuous (fun t : ℝ => t - c) :=
      fun _ => continuous_id.sub continuous_const
    have hhinge : ∀ a c : ℝ, Continuous (fun t : ℝ => a * max 0 (t - c)) :=
      fun _ c => continuous_const.mul (continuous_const.max (hsub c))
    exact (((((continuous_const.add (hsub t₁)).add (hhinge _ t₁)).add
      (hhinge _ t₂)).add (hhinge _ t₃)).add (hhinge _ t₄))
  have hHingeSign : ∀ {S : Set R3} (i : Fin 3) (c : ℝ),
      ((∀ x ∈ S, x i ≤ c) ∨ (∀ x ∈ S, c ≤ x i)) →
      ∃ a b : ℝ, ∀ x ∈ S, max 0 (x i - c) = a * x i + b := by
    intro S i c hsign
    rcases hsign with hle | hge
    · refine ⟨0, 0, fun x hx => ?_⟩
      rw [max_eq_left (by linarith [hle x hx])]
      ring
    · refine ⟨1, -c, fun x hx => ?_⟩
      rw [max_eq_right (by linarith [hge x hx])]
      ring
  have h1DSignAff : ∀ {S : Set R3} (i : Fin 3) (t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ : ℝ),
      ((∀ x ∈ S, x i ≤ t₁) ∨ (∀ x ∈ S, t₁ ≤ x i)) →
      ((∀ x ∈ S, x i ≤ t₂) ∨ (∀ x ∈ S, t₂ ≤ x i)) →
      ((∀ x ∈ S, x i ≤ t₃) ∨ (∀ x ∈ S, t₃ ≤ x i)) →
      ((∀ x ∈ S, x i ≤ t₄) ∨ (∀ x ∈ S, t₄ ≤ x i)) →
      ∃ α β : ℝ, ∀ x ∈ S, pl1D5Piece t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ (x i) = α * x i + β := by
    intro S i t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ hs1 hs2 hs3 hs4
    obtain ⟨a₁, b₁, h1⟩ := hHingeSign i t₁ hs1
    obtain ⟨a₂, b₂, h2⟩ := hHingeSign i t₂ hs2
    obtain ⟨a₃, b₃, h3⟩ := hHingeSign i t₃ hs3
    obtain ⟨a₄, b₄, h4⟩ := hHingeSign i t₄ hs4
    let m₁ : ℝ := (s₂ - s₁) / (t₂ - t₁)
    let m₂ : ℝ := (s₃ - s₂) / (t₃ - t₂)
    let m₃ : ℝ := (s₄ - s₃) / (t₄ - t₃)
    refine ⟨1 + (m₁ - 1) * a₁ + (m₂ - m₁) * a₂ + (m₃ - m₂) * a₃ + (1 - m₃) * a₄,
      s₁ - t₁ + (m₁ - 1) * b₁ + (m₂ - m₁) * b₂ + (m₃ - m₂) * b₃ + (1 - m₃) * b₄, ?_⟩
    intro x hx
    dsimp only [pl1D5Piece]
    rw [h1 x hx, h2 x hx, h3 x hx, h4 x hx]
    ring
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  have he₀ : ∀ x : R3, inner ℝ e₀ x = x 0 := by
    intro x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [e₀, BraidClosure.mkR3]
  have he₁ : ∀ x : R3, inner ℝ e₁ x = x 1 := by
    intro x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [e₁, BraidClosure.mkR3]
  have hTensor5PiecePA : ∀ (t₁₀ t₂₀ t₃₀ t₄₀ s₁₀ s₂₀ s₃₀ s₄₀
      t₁₁ t₂₁ t₃₁ t₄₁ s₁₁ s₂₁ s₃₁ s₄₁ : ℝ),
      let f₀ := pl1D5Piece t₁₀ t₂₀ t₃₀ t₄₀ s₁₀ s₂₀ s₃₀ s₄₀
      let f₁ := pl1D5Piece t₁₁ t₂₁ t₃₁ t₄₁ s₁₁ s₂₁ s₃₁ s₄₁
      let F : R3 → R3 := fun y => BraidClosure.mkR3 (f₀ (y 0)) (f₁ (y 1)) (y 2)
      Continuous F ∧ ∀ R : ℝ, 0 < R → IsPiecewiseAffineMapOn (closedCube3 R) F := by
    intro t₁₀ t₂₀ t₃₀ t₄₀ s₁₀ s₂₀ s₃₀ s₄₀ t₁₁ t₂₁ t₃₁ t₄₁ s₁₁ s₂₁ s₃₁ s₄₁
    let f₀ := pl1D5Piece t₁₀ t₂₀ t₃₀ t₄₀ s₁₀ s₂₀ s₃₀ s₄₀
    let f₁ := pl1D5Piece t₁₁ t₂₁ t₃₁ t₄₁ s₁₁ s₂₁ s₃₁ s₄₁
    let F : R3 → R3 := fun y => BraidClosure.mkR3 (f₀ (y 0)) (f₁ (y 1)) (y 2)
    have hContF : Continuous F :=
      hCont_mkR3
        ((hCont1D t₁₀ t₂₀ t₃₀ t₄₀ s₁₀ s₂₀ s₃₀ s₄₀).comp (hCont_coord 0))
        ((hCont1D t₁₁ t₂₁ t₃₁ t₄₁ s₁₁ s₂₁ s₃₁ s₄₁).comp (hCont_coord 1))
        (hCont_coord 2)
    refine ⟨hContF, fun R hR => ?_⟩
    let planes : List (R3 × ℝ) :=
      [(e₀, t₁₀), (e₀, t₂₀), (e₀, t₃₀), (e₀, t₄₀),
       (e₁, t₁₁), (e₁, t₂₁), (e₁, t₃₁), (e₁, t₄₁)]
    obtain ⟨cells, hPart, hSigns⟩ := hSplitCube R hR planes
    refine ⟨hContF.continuousOn, cells, hPart, ?_⟩
    intro H hH
    have hS₀ : ∀ c : ℝ, (e₀, c) ∈ planes →
        (∀ x ∈ polyCellSet H, x 0 ≤ c) ∨ (∀ x ∈ polyCellSet H, c ≤ x 0) := by
      intro c hc
      rcases hSigns H hH (e₀, c) hc with hle | hge
      · exact Or.inl fun x hx => by simpa only [he₀ x] using hle x hx
      · exact Or.inr fun x hx => by simpa only [he₀ x] using hge x hx
    have hS₁ : ∀ c : ℝ, (e₁, c) ∈ planes →
        (∀ x ∈ polyCellSet H, x 1 ≤ c) ∨ (∀ x ∈ polyCellSet H, c ≤ x 1) := by
      intro c hc
      rcases hSigns H hH (e₁, c) hc with hle | hge
      · exact Or.inl fun x hx => by simpa only [he₁ x] using hle x hx
      · exact Or.inr fun x hx => by simpa only [he₁ x] using hge x hx
    obtain ⟨α₀, β₀, hAff₀⟩ := h1DSignAff 0 t₁₀ t₂₀ t₃₀ t₄₀ s₁₀ s₂₀ s₃₀ s₄₀
      (hS₀ t₁₀ (by simp [planes])) (hS₀ t₂₀ (by simp [planes]))
      (hS₀ t₃₀ (by simp [planes])) (hS₀ t₄₀ (by simp [planes]))
    obtain ⟨α₁, β₁, hAff₁⟩ := h1DSignAff 1 t₁₁ t₂₁ t₃₁ t₄₁ s₁₁ s₂₁ s₃₁ s₄₁
      (hS₁ t₁₁ (by simp [planes])) (hS₁ t₂₁ (by simp [planes]))
      (hS₁ t₃₁ (by simp [planes])) (hS₁ t₄₁ (by simp [planes]))
    let L : R3 →ₗ[ℝ] R3 := {
      toFun := fun x => BraidClosure.mkR3 (α₀ * x 0) (α₁ * x 1) (x 2)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    }
    let A : R3 →ᵃ[ℝ] R3 := L.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 β₀ β₁ 0)
    refine ⟨A, ?_⟩
    intro y hy
    ext i
    fin_cases i
    · simp [A, L, BraidClosure.mkR3, hAff₀ y hy]
    · simp [A, L, BraidClosure.mkR3, hAff₁ y hy]
    · simp [A, L, BraidClosure.mkR3]
  have hEval1 : ∀ {t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ t : ℝ},
      t₁ < t₂ → t₂ < t₃ → t₃ < t₄ → t ≤ t₁ →
      pl1D5Piece t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ t = s₁ + (t - t₁) := by
    intro t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ t ht12 ht23 ht34 ht
    dsimp only [pl1D5Piece]
    rw [max_eq_left (by linarith : t - t₁ ≤ 0),
        max_eq_left (by linarith : t - t₂ ≤ 0),
        max_eq_left (by linarith : t - t₃ ≤ 0),
        max_eq_left (by linarith : t - t₄ ≤ 0)]
    ring
  have hEval2 : ∀ {t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ t : ℝ},
      t₁ < t₂ → t₂ < t₃ → t₃ < t₄ → t₁ ≤ t → t ≤ t₂ →
      pl1D5Piece t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ t = s₁ + ((s₂ - s₁) / (t₂ - t₁)) * (t - t₁) := by
    intro t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ t ht12 ht23 ht34 hlo hhi
    dsimp only [pl1D5Piece]
    rw [max_eq_right (by linarith : 0 ≤ t - t₁),
        max_eq_left (by linarith : t - t₂ ≤ 0),
        max_eq_left (by linarith : t - t₃ ≤ 0),
        max_eq_left (by linarith : t - t₄ ≤ 0)]
    ring
  have hEval3 : ∀ {t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ t : ℝ},
      t₁ < t₂ → t₂ < t₃ → t₃ < t₄ → t₂ ≤ t → t ≤ t₃ →
      pl1D5Piece t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ t = s₂ + ((s₃ - s₂) / (t₃ - t₂)) * (t - t₂) := by
    intro t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ t ht12 ht23 ht34 hlo hhi
    have hm₁ : ((s₂ - s₁) / (t₂ - t₁)) * (t₂ - t₁) = s₂ - s₁ :=
      div_mul_cancel₀ _ (by linarith)
    dsimp only [pl1D5Piece]
    rw [max_eq_right (by linarith : 0 ≤ t - t₁),
        max_eq_right (by linarith : 0 ≤ t - t₂),
        max_eq_left (by linarith : t - t₃ ≤ 0),
        max_eq_left (by linarith : t - t₄ ≤ 0)]
    calc s₁ + (t - t₁) +
          ((s₂ - s₁) / (t₂ - t₁) - 1) * (t - t₁) +
          ((s₃ - s₂) / (t₃ - t₂) - (s₂ - s₁) / (t₂ - t₁)) * (t - t₂) +
          ((s₄ - s₃) / (t₄ - t₃) - (s₃ - s₂) / (t₃ - t₂)) * 0 +
          (1 - (s₄ - s₃) / (t₄ - t₃)) * 0
        = s₁ + ((s₂ - s₁) / (t₂ - t₁)) * (t₂ - t₁) + ((s₃ - s₂) / (t₃ - t₂)) * (t - t₂) := by ring
      _ = s₂ + ((s₃ - s₂) / (t₃ - t₂)) * (t - t₂) := by rw [hm₁]; ring
  have hEval4 : ∀ {t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ t : ℝ},
      t₁ < t₂ → t₂ < t₃ → t₃ < t₄ → t₃ ≤ t → t ≤ t₄ →
      pl1D5Piece t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ t = s₃ + ((s₄ - s₃) / (t₄ - t₃)) * (t - t₃) := by
    intro t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ t ht12 ht23 ht34 hlo hhi
    have hm₁ : ((s₂ - s₁) / (t₂ - t₁)) * (t₂ - t₁) = s₂ - s₁ :=
      div_mul_cancel₀ _ (by linarith)
    have hm₂ : ((s₃ - s₂) / (t₃ - t₂)) * (t₃ - t₂) = s₃ - s₂ :=
      div_mul_cancel₀ _ (by linarith)
    dsimp only [pl1D5Piece]
    rw [max_eq_right (by linarith : 0 ≤ t - t₁),
        max_eq_right (by linarith : 0 ≤ t - t₂),
        max_eq_right (by linarith : 0 ≤ t - t₃),
        max_eq_left (by linarith : t - t₄ ≤ 0)]
    calc s₁ + (t - t₁) +
          ((s₂ - s₁) / (t₂ - t₁) - 1) * (t - t₁) +
          ((s₃ - s₂) / (t₃ - t₂) - (s₂ - s₁) / (t₂ - t₁)) * (t - t₂) +
          ((s₄ - s₃) / (t₄ - t₃) - (s₃ - s₂) / (t₃ - t₂)) * (t - t₃) +
          (1 - (s₄ - s₃) / (t₄ - t₃)) * 0
        = s₁ + ((s₂ - s₁) / (t₂ - t₁)) * (t₂ - t₁) +
            ((s₃ - s₂) / (t₃ - t₂)) * (t₃ - t₂) +
            ((s₄ - s₃) / (t₄ - t₃)) * (t - t₃) := by ring
      _ = s₃ + ((s₄ - s₃) / (t₄ - t₃)) * (t - t₃) := by rw [hm₁, hm₂]; ring
  have hEval5 : ∀ {t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ t : ℝ},
      t₁ < t₂ → t₂ < t₃ → t₃ < t₄ → t₄ ≤ t →
      pl1D5Piece t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ t = s₄ + (t - t₄) := by
    intro t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ t ht12 ht23 ht34 hlo
    have hm₁ : ((s₂ - s₁) / (t₂ - t₁)) * (t₂ - t₁) = s₂ - s₁ :=
      div_mul_cancel₀ _ (by linarith)
    have hm₂ : ((s₃ - s₂) / (t₃ - t₂)) * (t₃ - t₂) = s₃ - s₂ :=
      div_mul_cancel₀ _ (by linarith)
    have hm₃ : ((s₄ - s₃) / (t₄ - t₃)) * (t₄ - t₃) = s₄ - s₃ :=
      div_mul_cancel₀ _ (by linarith)
    dsimp only [pl1D5Piece]
    rw [max_eq_right (by linarith : 0 ≤ t - t₁),
        max_eq_right (by linarith : 0 ≤ t - t₂),
        max_eq_right (by linarith : 0 ≤ t - t₃),
        max_eq_right (by linarith : 0 ≤ t - t₄)]
    calc s₁ + (t - t₁) +
          ((s₂ - s₁) / (t₂ - t₁) - 1) * (t - t₁) +
          ((s₃ - s₂) / (t₃ - t₂) - (s₂ - s₁) / (t₂ - t₁)) * (t - t₂) +
          ((s₄ - s₃) / (t₄ - t₃) - (s₃ - s₂) / (t₃ - t₂)) * (t - t₃) +
          (1 - (s₄ - s₃) / (t₄ - t₃)) * (t - t₄)
        = s₁ + ((s₂ - s₁) / (t₂ - t₁)) * (t₂ - t₁) +
            ((s₃ - s₂) / (t₃ - t₂)) * (t₃ - t₂) +
            ((s₄ - s₃) / (t₄ - t₃)) * (t₄ - t₃) + (t - t₄) := by ring
      _ = s₄ + (t - t₄) := by rw [hm₁, hm₂, hm₃]; ring
  have hLeftInv1D : ∀ {t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ : ℝ},
      t₁ < t₂ → t₂ < t₃ → t₃ < t₄ →
      s₁ < s₂ → s₂ < s₃ → s₃ < s₄ →
      ∀ t : ℝ,
        pl1D5Piece s₁ s₂ s₃ s₄ t₁ t₂ t₃ t₄
          (pl1D5Piece t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ t) = t := by
    intro t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ ht12 ht23 ht34 hs12 hs23 hs34 t
    rcases le_total t t₁ with h1 | h1
    · have hf := hEval1 (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s₄ := s₄) ht12 ht23 ht34 h1
      rw [hf, hEval1 hs12 hs23 hs34 (by linarith)]
      ring
    · rcases le_total t t₂ with h2 | h2
      · have hf := hEval2 (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s₄ := s₄) ht12 ht23 ht34 h1 h2
        have hm₁_pos : 0 < (s₂ - s₁) / (t₂ - t₁) := div_pos (by linarith) (by linarith)
        have hm₁_mul : ((s₂ - s₁) / (t₂ - t₁)) * (t₂ - t₁) = s₂ - s₁ :=
          div_mul_cancel₀ _ (by linarith)
        have hflo : s₁ ≤ s₁ + ((s₂ - s₁) / (t₂ - t₁)) * (t - t₁) := by
          linarith [mul_nonneg (le_of_lt hm₁_pos) (show 0 ≤ t - t₁ by linarith)]
        have hfhi : s₁ + ((s₂ - s₁) / (t₂ - t₁)) * (t - t₁) ≤ s₂ := by
          have hle := mul_le_mul_of_nonneg_left (show t - t₁ ≤ t₂ - t₁ by linarith) (le_of_lt hm₁_pos)
          linarith
        rw [hf, hEval2 hs12 hs23 hs34 hflo hfhi]
        have ht_ne : t₂ - t₁ ≠ 0 := by linarith
        have hs_ne : s₂ - s₁ ≠ 0 := by linarith
        field_simp [ht_ne, hs_ne]
        ring
      · rcases le_total t t₃ with h3 | h3
        · have hf := hEval3 (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s₄ := s₄) ht12 ht23 ht34 h2 h3
          have hm₂_pos : 0 < (s₃ - s₂) / (t₃ - t₂) := div_pos (by linarith) (by linarith)
          have hm₂_mul : ((s₃ - s₂) / (t₃ - t₂)) * (t₃ - t₂) = s₃ - s₂ :=
            div_mul_cancel₀ _ (by linarith)
          have hflo : s₂ ≤ s₂ + ((s₃ - s₂) / (t₃ - t₂)) * (t - t₂) := by
            linarith [mul_nonneg (le_of_lt hm₂_pos) (show 0 ≤ t - t₂ by linarith)]
          have hfhi : s₂ + ((s₃ - s₂) / (t₃ - t₂)) * (t - t₂) ≤ s₃ := by
            have hle := mul_le_mul_of_nonneg_left (show t - t₂ ≤ t₃ - t₂ by linarith) (le_of_lt hm₂_pos)
            linarith
          rw [hf, hEval3 hs12 hs23 hs34 hflo hfhi]
          have ht_ne : t₃ - t₂ ≠ 0 := by linarith
          have hs_ne : s₃ - s₂ ≠ 0 := by linarith
          field_simp [ht_ne, hs_ne]
          ring
        · rcases le_total t t₄ with h4 | h4
          · have hf := hEval4 (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s₄ := s₄) ht12 ht23 ht34 h3 h4
            have hm₃_pos : 0 < (s₄ - s₃) / (t₄ - t₃) := div_pos (by linarith) (by linarith)
            have hm₃_mul : ((s₄ - s₃) / (t₄ - t₃)) * (t₄ - t₃) = s₄ - s₃ :=
              div_mul_cancel₀ _ (by linarith)
            have hflo : s₃ ≤ s₃ + ((s₄ - s₃) / (t₄ - t₃)) * (t - t₃) := by
              linarith [mul_nonneg (le_of_lt hm₃_pos) (show 0 ≤ t - t₃ by linarith)]
            have hfhi : s₃ + ((s₄ - s₃) / (t₄ - t₃)) * (t - t₃) ≤ s₄ := by
              have hle := mul_le_mul_of_nonneg_left (show t - t₃ ≤ t₄ - t₃ by linarith) (le_of_lt hm₃_pos)
              linarith
            rw [hf, hEval4 hs12 hs23 hs34 hflo hfhi]
            have ht_ne : t₄ - t₃ ≠ 0 := by linarith
            have hs_ne : s₄ - s₃ ≠ 0 := by linarith
            field_simp [ht_ne, hs_ne]
            ring
          · have hf := hEval5 (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) (s₄ := s₄) ht12 ht23 ht34 h4
            rw [hf, hEval5 hs12 hs23 hs34 (by linarith)]
            ring
  have hIcc1D : ∀ {t₂ t₃ s₂ s₃ t : ℝ},
      -1 < t₂ → t₂ < t₃ → t₃ < 1 →
      -1 < s₂ → s₂ < s₃ → s₃ < 1 →
      |t| ≤ 1 → |pl1D5Piece (-1) t₂ t₃ 1 (-1) s₂ s₃ 1 t| ≤ 1 := by
    intro t₂ t₃ s₂ s₃ t ht12 ht23 ht34 hs12 hs23 hs34 ht
    rcases abs_le.mp ht with ⟨htlo, hthi⟩
    rcases le_total t t₂ with h2 | h2
    · rw [hEval2 ht12 ht23 ht34 htlo h2]
      have hm₁_pos : 0 < (s₂ - (-1)) / (t₂ - (-1)) := div_pos (by linarith) (by linarith)
      have hm₁_mul : ((s₂ - (-1)) / (t₂ - (-1))) * (t₂ - (-1)) = s₂ - (-1) :=
        div_mul_cancel₀ _ (by linarith)
      have h0 : 0 ≤ ((s₂ - (-1)) / (t₂ - (-1))) * (t - (-1)) :=
        mul_nonneg (le_of_lt hm₁_pos) (by linarith)
      have h1 : ((s₂ - (-1)) / (t₂ - (-1))) * (t - (-1)) ≤ s₂ - (-1) := by
        have hle := mul_le_mul_of_nonneg_left (show t - (-1) ≤ t₂ - (-1) by linarith) (le_of_lt hm₁_pos)
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rcases le_total t t₃ with h3 | h3
      · rw [hEval3 ht12 ht23 ht34 h2 h3]
        have hm₂_pos : 0 < (s₃ - s₂) / (t₃ - t₂) := div_pos (by linarith) (by linarith)
        have hm₂_mul : ((s₃ - s₂) / (t₃ - t₂)) * (t₃ - t₂) = s₃ - s₂ :=
          div_mul_cancel₀ _ (by linarith)
        have h0 : 0 ≤ ((s₃ - s₂) / (t₃ - t₂)) * (t - t₂) :=
          mul_nonneg (le_of_lt hm₂_pos) (by linarith)
        have h1 : ((s₃ - s₂) / (t₃ - t₂)) * (t - t₂) ≤ s₃ - s₂ := by
          have hle := mul_le_mul_of_nonneg_left (show t - t₂ ≤ t₃ - t₂ by linarith) (le_of_lt hm₂_pos)
          linarith
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [hEval4 ht12 ht23 ht34 h3 hthi]
        have hm₃_pos : 0 < (1 - s₃) / (1 - t₃) := div_pos (by linarith) (by linarith)
        have hm₃_mul : ((1 - s₃) / (1 - t₃)) * (1 - t₃) = 1 - s₃ :=
          div_mul_cancel₀ _ (by linarith)
        have h0 : 0 ≤ ((1 - s₃) / (1 - t₃)) * (t - t₃) :=
          mul_nonneg (le_of_lt hm₃_pos) (by linarith)
        have h1 : ((1 - s₃) / (1 - t₃)) * (t - t₃) ≤ 1 - s₃ := by
          have hle := mul_le_mul_of_nonneg_left (show t - t₃ ≤ 1 - t₃ by linarith) (le_of_lt hm₃_pos)
          linarith
        exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hIoo1D : ∀ {t₂ t₃ s₂ s₃ t : ℝ},
      -1 < t₂ → t₂ < t₃ → t₃ < 1 →
      -1 < s₂ → s₂ < s₃ → s₃ < 1 →
      |t| < 1 → |pl1D5Piece (-1) t₂ t₃ 1 (-1) s₂ s₃ 1 t| < 1 := by
    intro t₂ t₃ s₂ s₃ t ht12 ht23 ht34 hs12 hs23 hs34 ht
    rcases abs_lt.mp ht with ⟨htlo, hthi⟩
    rcases le_total t t₂ with h2 | h2
    · rw [hEval2 ht12 ht23 ht34 (le_of_lt htlo) h2]
      have hm₁_pos : 0 < (s₂ - (-1)) / (t₂ - (-1)) := div_pos (by linarith) (by linarith)
      have hm₁_mul : ((s₂ - (-1)) / (t₂ - (-1))) * (t₂ - (-1)) = s₂ - (-1) :=
        div_mul_cancel₀ _ (by linarith)
      have h0 : 0 < ((s₂ - (-1)) / (t₂ - (-1))) * (t - (-1)) :=
        mul_pos hm₁_pos (by linarith)
      have h1 : ((s₂ - (-1)) / (t₂ - (-1))) * (t - (-1)) ≤ s₂ - (-1) := by
        have hle := mul_le_mul_of_nonneg_left (show t - (-1) ≤ t₂ - (-1) by linarith) (le_of_lt hm₁_pos)
        linarith
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · rcases le_total t t₃ with h3 | h3
      · rw [hEval3 ht12 ht23 ht34 h2 h3]
        have hm₂_pos : 0 < (s₃ - s₂) / (t₃ - t₂) := div_pos (by linarith) (by linarith)
        have hm₂_mul : ((s₃ - s₂) / (t₃ - t₂)) * (t₃ - t₂) = s₃ - s₂ :=
          div_mul_cancel₀ _ (by linarith)
        have h0 : 0 ≤ ((s₃ - s₂) / (t₃ - t₂)) * (t - t₂) :=
          mul_nonneg (le_of_lt hm₂_pos) (by linarith)
        have h1 : ((s₃ - s₂) / (t₃ - t₂)) * (t - t₂) ≤ s₃ - s₂ := by
          have hle := mul_le_mul_of_nonneg_left (show t - t₂ ≤ t₃ - t₂ by linarith) (le_of_lt hm₂_pos)
          linarith
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · rw [hEval4 ht12 ht23 ht34 h3 (le_of_lt hthi)]
        have hm₃_pos : 0 < (1 - s₃) / (1 - t₃) := div_pos (by linarith) (by linarith)
        have hm₃_mul : ((1 - s₃) / (1 - t₃)) * (1 - t₃) = 1 - s₃ :=
          div_mul_cancel₀ _ (by linarith)
        have h0 : 0 ≤ ((1 - s₃) / (1 - t₃)) * (t - t₃) :=
          mul_nonneg (le_of_lt hm₃_pos) (by linarith)
        have h1 : ((1 - s₃) / (1 - t₃)) * (t - t₃) < 1 - s₃ := by
          have hlt := mul_lt_mul_of_pos_left (show t - t₃ < 1 - t₃ by linarith) hm₃_pos
          linarith
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hMidPull1D : ∀ {a r s : ℝ},
      0 < r → |a| + r < 1 → |s| ≤ 1 / 2 →
      |pl1D5Piece (-1) (-1 / 2) (1 / 2) 1 (-1) (a - r) (a + r) 1 s - a| ≤ r := by
    intro a r s hr ha hs
    rcases abs_le.mp hs with ⟨hslo, hshi⟩
    have hs12 : (-1 : ℝ) < -1 / 2 := by norm_num
    have hs23 : (-1 / 2 : ℝ) < 1 / 2 := by norm_num
    have hs34 : (1 / 2 : ℝ) < 1 := by norm_num
    rw [hEval3 hs12 hs23 hs34 (by linarith : (-1 / 2 : ℝ) ≤ s) hshi]
    have hcalc : (a - r) + (((a + r) - (a - r)) / ((1 / 2 : ℝ) - (-1 / 2))) * (s - (-1 / 2)) - a =
        2 * r * s := by ring
    rw [hcalc]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

  have ha12 : -1 < a₀ - r₀ := by linarith [neg_le_abs a₀]
  have ha23 : a₀ - r₀ < a₀ + r₀ := by linarith
  have ha34 : a₀ + r₀ < 1 := by linarith [le_abs_self a₀]
  have hb12 : -1 < b₀ - r₀ := by linarith [neg_le_abs b₀]
  have hb23 : b₀ - r₀ < b₀ + r₀ := by linarith
  have hb34 : b₀ + r₀ < 1 := by linarith [le_abs_self b₀]
  have hs12 : (-1 : ℝ) < -1 / 2 := by norm_num
  have hs23 : (-1 / 2 : ℝ) < 1 / 2 := by norm_num
  have hs34 : (1 / 2 : ℝ) < 1 := by norm_num

  let τ₀ : ℝ → ℝ := pl1D5Piece (-1) (a₀ - r₀) (a₀ + r₀) 1 (-1) (-1 / 2) (1 / 2) 1
  let τ₀_inv : ℝ → ℝ := pl1D5Piece (-1) (-1 / 2) (1 / 2) 1 (-1) (a₀ - r₀) (a₀ + r₀) 1
  let τ₁ : ℝ → ℝ := pl1D5Piece (-1) (b₀ - r₀) (b₀ + r₀) 1 (-1) (-1 / 2) (1 / 2) 1
  let τ₁_inv : ℝ → ℝ := pl1D5Piece (-1) (-1 / 2) (1 / 2) 1 (-1) (b₀ - r₀) (b₀ + r₀) 1
  let T_center : R3 → R3 := fun y => BraidClosure.mkR3 (τ₀ (y 0)) (τ₁ (y 1)) (y 2)
  let T_center_inv : R3 → R3 := fun z => BraidClosure.mkR3 (τ₀_inv (z 0)) (τ₁_inv (z 1)) (z 2)

  have hτ₀_left : ∀ t : ℝ, τ₀_inv (τ₀ t) = t :=
    hLeftInv1D ha12 ha23 ha34 hs12 hs23 hs34
  have hτ₀_right : ∀ s : ℝ, τ₀ (τ₀_inv s) = s :=
    hLeftInv1D hs12 hs23 hs34 ha12 ha23 ha34
  have hτ₁_left : ∀ t : ℝ, τ₁_inv (τ₁ t) = t :=
    hLeftInv1D hb12 hb23 hb34 hs12 hs23 hs34
  have hτ₁_right : ∀ s : ℝ, τ₁ (τ₁_inv s) = s :=
    hLeftInv1D hs12 hs23 hs34 hb12 hb23 hb34

  have hLeft_T : ∀ y : R3, T_center_inv (T_center y) = y := by
    intro y
    ext i
    fin_cases i
    · change τ₀_inv ((BraidClosure.mkR3 (τ₀ (y 0)) (τ₁ (y 1)) (y 2)) 0) = y 0
      rw [hMk0, hτ₀_left]
    · change τ₁_inv ((BraidClosure.mkR3 (τ₀ (y 0)) (τ₁ (y 1)) (y 2)) 1) = y 1
      rw [hMk1, hτ₁_left]
    · change (BraidClosure.mkR3 (τ₀ (y 0)) (τ₁ (y 1)) (y 2)) 2 = y 2
      rw [hMk2]
  have hRight_T : ∀ z : R3, T_center (T_center_inv z) = z := by
    intro z
    ext i
    fin_cases i
    · change τ₀ ((BraidClosure.mkR3 (τ₀_inv (z 0)) (τ₁_inv (z 1)) (z 2)) 0) = z 0
      rw [hMk0, hτ₀_right]
    · change τ₁ ((BraidClosure.mkR3 (τ₀_inv (z 0)) (τ₁_inv (z 1)) (z 2)) 1) = z 1
      rw [hMk1, hτ₁_right]
    · change (BraidClosure.mkR3 (τ₀_inv (z 0)) (τ₁_inv (z 1)) (z 2)) 2 = z 2
      rw [hMk2]
  obtain ⟨hCont_T, hPA_T⟩ := hTensor5PiecePA
    (-1) (a₀ - r₀) (a₀ + r₀) 1 (-1) (-1 / 2) (1 / 2) 1
    (-1) (b₀ - r₀) (b₀ + r₀) 1 (-1) (-1 / 2) (1 / 2) 1
  obtain ⟨hCont_Tinv, hPA_Tinv⟩ := hTensor5PiecePA
    (-1) (-1 / 2) (1 / 2) 1 (-1) (a₀ - r₀) (a₀ + r₀) 1
    (-1) (-1 / 2) (1 / 2) 1 (-1) (b₀ - r₀) (b₀ + r₀) 1
  have hPL_T : IsGlobalPLHomeoR3 T_center T_center_inv :=
    ⟨hCont_T, hCont_Tinv, hLeft_T, hRight_T, fun R hR => ⟨hPA_T R hR, hPA_Tinv R hR⟩⟩
  have hClosedIff_T : ∀ y : R3, y ∈ closedCube3 1 ↔ T_center y ∈ closedCube3 1 := by
    intro y
    constructor
    · intro hy i
      fin_cases i
      · change |τ₀ (y 0)| ≤ 1
        exact hIcc1D ha12 ha23 ha34 hs12 hs23 hs34 (hy 0)
      · change |τ₁ (y 1)| ≤ 1
        exact hIcc1D hb12 hb23 hb34 hs12 hs23 hs34 (hy 1)
      · simpa [T_center, BraidClosure.mkR3] using hy 2
    · intro hy i
      fin_cases i
      · have h0 : |τ₀ (y 0)| ≤ 1 := by simpa [T_center, BraidClosure.mkR3] using hy 0
        have h1 := hIcc1D hs12 hs23 hs34 ha12 ha23 ha34 h0
        change |τ₀_inv (τ₀ (y 0))| ≤ 1 at h1
        rw [hτ₀_left] at h1
        exact h1
      · have h0 : |τ₁ (y 1)| ≤ 1 := by simpa [T_center, BraidClosure.mkR3] using hy 1
        have h1 := hIcc1D hs12 hs23 hs34 hb12 hb23 hb34 h0
        change |τ₁_inv (τ₁ (y 1))| ≤ 1 at h1
        rw [hτ₁_left] at h1
        exact h1
      · simpa [T_center, BraidClosure.mkR3] using hy 2
  have hOpenIff_T : ∀ y : R3, y ∈ openCube3 1 ↔ T_center y ∈ openCube3 1 := by
    intro y
    constructor
    · intro hy i
      fin_cases i
      · change |τ₀ (y 0)| < 1
        exact hIoo1D ha12 ha23 ha34 hs12 hs23 hs34 (hy 0)
      · change |τ₁ (y 1)| < 1
        exact hIoo1D hb12 hb23 hb34 hs12 hs23 hs34 (hy 1)
      · simpa [T_center, BraidClosure.mkR3] using hy 2
    · intro hy i
      fin_cases i
      · have h0 : |τ₀ (y 0)| < 1 := by simpa [T_center, BraidClosure.mkR3] using hy 0
        have h1 := hIoo1D hs12 hs23 hs34 ha12 ha23 ha34 h0
        change |τ₀_inv (τ₀ (y 0))| < 1 at h1
        rw [hτ₀_left] at h1
        exact h1
      · have h0 : |τ₁ (y 1)| < 1 := by simpa [T_center, BraidClosure.mkR3] using hy 1
        have h1 := hIoo1D hs12 hs23 hs34 hb12 hb23 hb34 h0
        change |τ₁_inv (τ₁ (y 1))| < 1 at h1
        rw [hτ₁_left] at h1
        exact h1
      · simpa [T_center, BraidClosure.mkR3] using hy 2
  obtain ⟨hCube_T, hBdry_T⟩ := hCubeBdryEq hRight_T hClosedIff_T hOpenIff_T

  
  let Ψ_norm : R3 → R3 := T_center ∘ P_perm
  let Ψ_norm_inv : R3 → R3 := P_perm_inv ∘ T_center_inv
  refine ⟨Ψ_norm, Ψ_norm_inv,
    hCompPL P_perm P_perm_inv T_center T_center_inv hPL_P hPL_T, ?_, ?_, ?_⟩
  · dsimp only [Ψ_norm]
    rw [Set.image_comp, hCube_P, hCube_T]
  · dsimp only [Ψ_norm]
    rw [Set.image_comp, hBdry_P, hBdry_T]
  · rintro z ⟨hz2, hz0, hz1⟩
    let y : R3 := T_center_inv z
    let x : R3 := P_perm_inv y
    have hy2 : y 2 = -1 := by
      dsimp only [y, T_center_inv]
      rw [hMk2, hz2]
    have hy0 : |y 0 - a₀| ≤ r₀ := by
      dsimp only [y, T_center_inv]
      rw [hMk0]
      exact hMidPull1D hr₀_pos ha₀ hz0
    have hy1 : |y 1 - b₀| ≤ r₀ := by
      dsimp only [y, T_center_inv]
      rw [hMk1]
      exact hMidPull1D hr₀_pos hb₀ hz1
    obtain ⟨hxk, hxj⟩ := hPre_P y hy2 hy0 hy1
    refine ⟨x, hPatchSub x hxk hxj, ?_⟩
    change T_center (P_perm (P_perm_inv (T_center_inv z))) = z
    rw [hPL_P.2.2.2.1 (T_center_inv z), hRight_T z]

