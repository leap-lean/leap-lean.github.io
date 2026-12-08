import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part68

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem slicewise_homeo_3d_prism_partition_transfer : ∀ (hTetCramer : ∀ (T S : Tet3), 0 < tetDet T → 0 < tetDet S →
        polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
        (interior (polyCellSet (tetCell T))).Nonempty ∧
        Set.MapsTo (tetAffineMap T S) (polyCellSet (tetCell T)) (polyCellSet (tetCell S)) ∧
        (∀ x : R3, tetAffineMap S T (tetAffineMap T S x) = x) ∧
        (∀ α₀ α₁ α₂ α₃ : ℝ, α₀ + α₁ + α₂ + α₃ = 1 →
          tetAffineMap T S (α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2.1 + α₃ • T.2.2.2) =
            α₀ • S.1 + α₁ • S.2.1 + α₂ • S.2.2.1 + α₃ • S.2.2.2))
      (R₀ z_lo z_hi₁ η : ℝ) (Ω_k : Set (ℝ × ℝ)) (L_Ω_mid : List (Tet3 × Tet3))
      (G Ψ : ℝ → ℝ × ℝ → ℝ × ℝ),
      z_lo < z_hi₁ →
      0 ≤ η →
      (∀ p : ℝ × ℝ, G 0 p = (0, 0) ∧ Ψ 0 p = p) →
      (∀ lam : ℝ, ∀ p : ℝ × ℝ, R₀ ≤ max (|p.1|) (|p.2|) → G lam p = (0, 0) ∧ Ψ lam p = p) →
      (∀ lam : ℝ, ∀ p : ℝ × ℝ, Ψ lam (p + G lam p) = p) →
      (∀ lam : ℝ, ∀ w : ℝ × ℝ, Ψ lam w + G lam (Ψ lam w) = w) →
      (∀ lam₁ lam₂ : ℝ, ∀ p₁ p₂ : ℝ × ℝ,
        dist (G lam₁ p₁) (G lam₂ p₂) ≤ (1 / 2) * dist p₁ p₂ + 3 * η * |lam₁ - lam₂|) →
      (∀ lam₁ lam₂ : ℝ, ∀ w₁ w₂ : ℝ × ℝ,
        dist (Ψ lam₁ w₁) (Ψ lam₂ w₂) ≤ 2 * dist w₁ w₂ + 6 * η * |lam₁ - lam₂|) →
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, (fun p => p + G lam p) '' Ω_k = Ω_k) →
      (∀ p ∈ L_Ω_mid, 0 < tetDet p.1 ∧ 0 < tetDet p.2) →
      IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ Ω_k ∧ z_lo ≤ x 2 ∧ x 2 ≤ z_hi₁}
        (L_Ω_mid.map (fun p => tetCell p.2)) →
      (∀ p ∈ L_Ω_mid, ∀ y ∈ polyCellSet (tetCell p.2),
        tetAffineMap p.2 p.1 y =
          liftPt2D (y 2) ((y 0, y 1) + G ((y 2 - z_lo) / (z_hi₁ - z_lo)) (y 0, y 1))) →
      ∃ (Φ_Ω Φ_Ω_inv : R3 → R3),
        IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ Ω_k ∧ z_lo ≤ x 2 ∧ x 2 ≤ z_hi₁}
          (L_Ω_mid.map (fun p => tetCell p.1)) ∧
        (∀ p ∈ L_Ω_mid, ∀ x ∈ polyCellSet (tetCell p.1), tetAffineMap p.1 p.2 x = Φ_Ω x) ∧
        (∀ p ∈ L_Ω_mid, ∀ y ∈ polyCellSet (tetCell p.2), tetAffineMap p.2 p.1 y = Φ_Ω_inv y) ∧
        (∀ p ∈ Ω_k,
          Φ_Ω (liftPt2D z_lo p) = liftPt2D z_lo p ∧
          Φ_Ω_inv (liftPt2D z_lo p) = liftPt2D z_lo p ∧
          Φ_Ω (liftPt2D z_hi₁ p) = liftPt2D z_hi₁ (Ψ 1 p) ∧
          Φ_Ω_inv (liftPt2D z_hi₁ p) = liftPt2D z_hi₁ (p + G 1 p)) ∧
        (∀ x : R3, (x 0, x 1) ∈ Ω_k → z_lo ≤ x 2 → x 2 ≤ z_hi₁ →
          max (|x 0|) (|x 1|) = R₀ → Φ_Ω x = x ∧ Φ_Ω_inv x = x) :=
by
  intro hTetCramer R₀ z_lo z_hi₁ η Ω_k L_Ω_mid G Ψ
    hz_lt hη_nn hG_zero hG_rim hΨ_left hΨ_right
    hG_lip hΨ_lip hInv_Ω hDets hPart2 hAff2_raw
  have hLiftXY : ∀ (z : ℝ) (q : ℝ × ℝ), ((liftPt2D z q) 0, (liftPt2D z q) 1) = q := by
    intro z q
    ext <;> simp [liftPt2D, BraidClosure.mkR3]
  have hLiftZ : ∀ (z : ℝ) (q : ℝ × ℝ), (liftPt2D z q) 2 = z := by
    intro z q
    simp [liftPt2D, BraidClosure.mkR3]
  have hLiftSelf : ∀ x : R3, liftPt2D (x 2) (x 0, x 1) = x := by
    intro x
    ext i
    fin_cases i <;> simp [liftPt2D, BraidClosure.mkR3]
  have hAddZero2D : ∀ q : ℝ × ℝ, q + ((0 : ℝ), (0 : ℝ)) = q := add_zero
  let τ : ℝ → ℝ := fun z => (z - z_lo) / (z_hi₁ - z_lo)
  have hΔz_pos : 0 < z_hi₁ - z_lo := sub_pos.mpr hz_lt
  have hΔz_ne : z_hi₁ - z_lo ≠ 0 := ne_of_gt hΔz_pos
  have hτ_lo : τ z_lo = 0 := by
    dsimp only [τ]
    rw [sub_self, zero_div]
  have hτ_hi : τ z_hi₁ = 1 := by
    dsimp only [τ]
    exact div_self hΔz_ne
  have hτ_Icc : ∀ z : ℝ, z_lo ≤ z → z ≤ z_hi₁ → τ z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z hlo hhi
    exact ⟨div_nonneg (by linarith) (le_of_lt hΔz_pos),
      (div_le_one hΔz_pos).mpr (by linarith)⟩
  have hCont_τ : Continuous τ :=
    (continuous_id.sub continuous_const).div_const (z_hi₁ - z_lo)
  have hCont_G : Continuous (fun u : ℝ × (ℝ × ℝ) => G u.1 u.2) := by
    refine (LipschitzWith.of_dist_le' (K := 1 / 2 + 3 * η) ?_).continuous
    intro u₁ u₂
    have h1 : |u₁.1 - u₂.1| ≤ dist u₁ u₂ := by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_left _ _
    have h2 : dist u₁.2 u₂.2 ≤ dist u₁ u₂ := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    have hstep := hG_lip u₁.1 u₂.1 u₁.2 u₂.2
    have hmul1 : 3 * η * |u₁.1 - u₂.1| ≤ 3 * η * dist u₁ u₂ :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  have hCont_Ψ : Continuous (fun u : ℝ × (ℝ × ℝ) => Ψ u.1 u.2) := by
    refine (LipschitzWith.of_dist_le' (K := 2 + 6 * η) ?_).continuous
    intro u₁ u₂
    have h1 : |u₁.1 - u₂.1| ≤ dist u₁ u₂ := by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_left _ _
    have h2 : dist u₁.2 u₂.2 ≤ dist u₁ u₂ := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    have hstep := hΨ_lip u₁.1 u₂.1 u₁.2 u₂.2
    have hmul1 : 6 * η * |u₁.1 - u₂.1| ≤ 6 * η * dist u₁ u₂ :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  let fwd : R3 → R3 := fun y =>
    liftPt2D (y 2) ((y 0, y 1) + G (τ (y 2)) (y 0, y 1))
  let bwd : R3 → R3 := fun x =>
    liftPt2D (x 2) (Ψ (τ (x 2)) (x 0, x 1))
  have hCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hXY : Continuous (fun x : R3 => (x 0, x 1)) :=
    (hCoord 0).prodMk (hCoord 1)
  have hIn : Continuous (fun x : R3 => (τ (x 2), (x 0, x 1))) :=
    (hCont_τ.comp (hCoord 2)).prodMk hXY
  have hContLift : ∀ (f_xy : R3 → ℝ × ℝ) (f_z : R3 → ℝ),
      Continuous f_xy → Continuous f_z →
      Continuous (fun x : R3 => liftPt2D (f_z x) (f_xy x)) := by
    intro f_xy f_z hxy hz
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [liftPt2D, BraidClosure.mkR3]
    · exact continuous_fst.comp hxy
    · exact continuous_snd.comp hxy
    · exact hz
  have hCont_fwd : Continuous fwd :=
    hContLift (fun y => (y 0, y 1) + G (τ (y 2)) (y 0, y 1)) (fun y => y 2)
      (hXY.add (hCont_G.comp hIn)) (hCoord 2)
  have hCont_bwd : Continuous bwd :=
    hContLift (fun x => Ψ (τ (x 2)) (x 0, x 1)) (fun x => x 2)
      (hCont_Ψ.comp hIn) (hCoord 2)
  have hLeftInv : ∀ y : R3, bwd (fwd y) = y := by
    intro y
    dsimp only [bwd, fwd]
    rw [hLiftZ, hLiftXY, hΨ_left, hLiftSelf]
  have hRightInv : ∀ x : R3, fwd (bwd x) = x := by
    intro x
    dsimp only [fwd, bwd]
    rw [hLiftZ, hLiftXY, hΨ_right, hLiftSelf]
  let H : R3 ≃ₜ R3 := {
    toFun := fwd
    invFun := bwd
    left_inv := hLeftInv
    right_inv := hRightInv
    continuous_toFun := hCont_fwd
    continuous_invFun := hCont_bwd
  }
  let C_Ω : Set R3 := {x : R3 | (x 0, x 1) ∈ Ω_k ∧ z_lo ≤ x 2 ∧ x 2 ≤ z_hi₁}
  have hH_eval : ∀ y : R3, H y = fwd y := fun _ => rfl
  have hHsymm_eval : ∀ x : R3, H.symm x = bwd x := fun _ => rfl
  have hImgC : H '' C_Ω = C_Ω := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, ⟨hy_Ω, hy_lo, hy_hi⟩, rfl⟩
      have hτ_mem : τ (y 2) ∈ Set.Icc (0 : ℝ) 1 := hτ_Icc (y 2) hy_lo hy_hi
      have hxy_H : ((H y) 0, (H y) 1) = (y 0, y 1) + G (τ (y 2)) (y 0, y 1) := by
        rw [hH_eval]
        exact hLiftXY _ _
      have hz_H : (H y) 2 = y 2 := by
        rw [hH_eval]
        exact hLiftZ _ _
      refine ⟨?_, ?_, ?_⟩
      · rw [hxy_H, ← hInv_Ω (τ (y 2)) hτ_mem]
        exact ⟨(y 0, y 1), hy_Ω, rfl⟩
      · rw [hz_H]; exact hy_lo
      · rw [hz_H]; exact hy_hi
    · rintro x ⟨hx_Ω, hx_lo, hx_hi⟩
      have hτ_mem : τ (x 2) ∈ Set.Icc (0 : ℝ) 1 := hτ_Icc (x 2) hx_lo hx_hi
      have hx_in_img : (x 0, x 1) ∈ (fun p => p + G (τ (x 2)) p) '' Ω_k := by
        rwa [hInv_Ω (τ (x 2)) hτ_mem]
      rcases hx_in_img with ⟨q, hq_Ω, hq_eq⟩
      dsimp only at hq_eq
      refine ⟨liftPt2D (x 2) q, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · rw [hLiftXY]; exact hq_Ω
        · rw [hLiftZ]; exact hx_lo
        · rw [hLiftZ]; exact hx_hi
      · rw [hH_eval]
        dsimp only [fwd]
        rw [hLiftZ, hLiftXY, hq_eq, hLiftSelf]
  have hAff2 : ∀ p ∈ L_Ω_mid, ∀ y ∈ polyCellSet (tetCell p.2), tetAffineMap p.2 p.1 y = H y := by
    intro p hp y hy
    exact hAff2_raw p hp y hy
  have hAff1 : ∀ p ∈ L_Ω_mid, ∀ x ∈ polyCellSet (tetCell p.1), tetAffineMap p.1 p.2 x = H.symm x := by
    intro p hp x hx
    rcases hDets p hp with ⟨hd1, hd2⟩
    rcases hTetCramer p.1 p.2 hd1 hd2 with ⟨_, _, hMaps12, hInv21, _⟩
    let y : R3 := tetAffineMap p.1 p.2 x
    have hy : y ∈ polyCellSet (tetCell p.2) := hMaps12 hx
    have hHy : H y = x := by
      calc H y = tetAffineMap p.2 p.1 y := (hAff2 p hp y hy).symm
        _ = x := hInv21 x
    calc tetAffineMap p.1 p.2 x = H.symm (H y) := (H.symm_apply_apply y).symm
      _ = H.symm x := by rw [hHy]
  have hCellImg : ∀ p ∈ L_Ω_mid,
      polyCellSet (tetCell p.1) = H '' polyCellSet (tetCell p.2) := by
    intro p hp
    rcases hDets p hp with ⟨hd1, hd2⟩
    rcases hTetCramer p.1 p.2 hd1 hd2 with ⟨_, _, hMaps12, hInv21, _⟩
    rcases hTetCramer p.2 p.1 hd2 hd1 with ⟨_, _, hMaps21, _, _⟩
    apply Set.Subset.antisymm
    · intro x hx
      refine ⟨tetAffineMap p.1 p.2 x, hMaps12 hx, ?_⟩
      rw [← hAff2 p hp _ (hMaps12 hx), hInv21 x]
    · rintro _ ⟨y, hy, rfl⟩
      rw [← hAff2 p hp y hy]
      exact hMaps21 hy
  have hPartTransfer : ∀ (c₁ c₂ : Tet3 × Tet3 → PolyCell3),
      (∀ p ∈ L_Ω_mid, (interior (polyCellSet (c₁ p))).Nonempty) →
      (∀ p ∈ L_Ω_mid, polyCellSet (c₁ p) = H '' polyCellSet (c₂ p)) →
      IsPolyCellPartition C_Ω (L_Ω_mid.map c₂) →
      IsPolyCellPartition C_Ω (L_Ω_mid.map c₁) := by
    intro c₁ c₂ hInt1 hImg12 hP2
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_map.mp hc with ⟨p, hp, hc_eq⟩
      rw [← hc_eq]
      exact hInt1 p hp
    · intro i j hij
      have hi_len : i.val < L_Ω_mid.length := by simpa only [List.length_map] using i.isLt
      have hj_len : j.val < L_Ω_mid.length := by simpa only [List.length_map] using j.isLt
      have hi2 : i.val < (L_Ω_mid.map c₂).length := by simpa only [List.length_map] using hi_len
      have hj2 : j.val < (L_Ω_mid.map c₂).length := by simpa only [List.length_map] using hj_len
      have hij2 : (⟨i.val, hi2⟩ : Fin (L_Ω_mid.map c₂).length) ≠ ⟨j.val, hj2⟩ := by
        intro hEq
        exact hij (Fin.ext (Fin.mk.inj hEq))
      have hD := hP2.2.1 ⟨i.val, hi2⟩ ⟨j.val, hj2⟩ hij2
      simp only [Fin.getElem_fin, List.getElem_map] at hD ⊢
      rw [hImg12 L_Ω_mid[i.val] (List.getElem_mem _),
          hImg12 L_Ω_mid[j.val] (List.getElem_mem _),
          ← H.image_interior, ← H.image_interior]
      exact Set.disjoint_image_of_injective H.injective hD
    · ext x
      constructor
      · intro hx
        have hx_img : x ∈ H '' C_Ω := by rwa [hImgC]
        rcases hx_img with ⟨y, hy_C, rfl⟩
        have hy_un : y ∈ {z : R3 | ∃ c ∈ L_Ω_mid.map c₂, z ∈ polyCellSet c} := by
          rwa [← hP2.2.2]
        rcases hy_un with ⟨c, hc, hy_c⟩
        rcases List.mem_map.mp hc with ⟨p, hp, hc_eq⟩
        rw [← hc_eq] at hy_c
        refine ⟨c₁ p, List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
        rw [hImg12 p hp]
        exact ⟨y, hy_c, rfl⟩
      · rintro ⟨c, hc, hx_c⟩
        rcases List.mem_map.mp hc with ⟨p, hp, hc_eq⟩
        rw [← hc_eq, hImg12 p hp] at hx_c
        rcases hx_c with ⟨y, hy_p2, rfl⟩
        have hy_C : y ∈ C_Ω := by
          rw [hP2.2.2]
          exact ⟨c₂ p, List.mem_map.mpr ⟨p, hp, rfl⟩, hy_p2⟩
        rw [← hImgC]
        exact ⟨y, hy_C, rfl⟩
  have hPart1 : IsPolyCellPartition C_Ω (L_Ω_mid.map (fun p => tetCell p.1)) :=
    hPartTransfer (fun p => tetCell p.1) (fun p => tetCell p.2)
      (fun p hp => (hTetCramer p.1 p.1 (hDets p hp).1 (hDets p hp).1).2.1)
      hCellImg hPart2
  refine ⟨⇑H.symm, ⇑H, hPart1, hAff1, hAff2, ?_, ?_⟩
  · intro p _hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hHsymm_eval]
      dsimp only [bwd]
      rw [hLiftZ, hLiftXY, hτ_lo, (hG_zero p).2]
    · rw [hH_eval]
      dsimp only [fwd]
      rw [hLiftZ, hLiftXY, hτ_lo, (hG_zero p).1, hAddZero2D]
    · rw [hHsymm_eval]
      dsimp only [bwd]
      rw [hLiftZ, hLiftXY, hτ_hi]
    · rw [hH_eval]
      dsimp only [fwd]
      rw [hLiftZ, hLiftXY, hτ_hi]
  · intro x _hx_Ω _hx_lo _hx_hi hmax
    have hrim_le : R₀ ≤ max (|(x 0, x 1).1|) (|(x 0, x 1).2|) :=
      le_of_eq hmax.symm
    rcases hG_rim (τ (x 2)) (x 0, x 1) hrim_le with ⟨hG_eq, hΨ_eq⟩
    refine ⟨?_, ?_⟩
    · rw [hHsymm_eval]
      dsimp only [bwd]
      rw [hΨ_eq, hLiftSelf]
    · rw [hH_eval]
      dsimp only [fwd]
      rw [hG_eq, hAddZero2D, hLiftSelf]


theorem perturbed_square_kf_banach_homeo : (∀ (T S : Tet3), 0 < tetDet T → 0 < tetDet S →
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      (interior (polyCellSet (tetCell T))).Nonempty ∧
      Set.MapsTo (tetAffineMap T S) (polyCellSet (tetCell T)) (polyCellSet (tetCell S)) ∧
      (∀ x : R3, tetAffineMap S T (tetAffineMap T S x) = x) ∧
      (∀ α₀ α₁ α₂ α₃ : ℝ, α₀ + α₁ + α₂ + α₃ = 1 →
        tetAffineMap T S (α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2.1 + α₃ • T.2.2.2) =
          α₀ • S.1 + α₁ • S.2.1 + α₂ • S.2.2.1 + α₃ • S.2.2.2)) →
    (∀ (V_lo V_hi : List (ℝ × ℝ)) (e : ℕ × ℕ × ℕ) (z_lo z_hi : ℝ),
      z_lo < z_hi →
      let ka := V_lo.getD e.1 (0, 0)
      let kb := V_lo.getD e.2.1 (0, 0)
      let kc := V_lo.getD e.2.2 (0, 0)
      let s_lo := annLexSortTriple ka kb kc ka kb kc
      let s_hi := annLexSortTriple ka kb kc
        (V_hi.getD e.1 (0, 0)) (V_hi.getD e.2.1 (0, 0)) (V_hi.getD e.2.2 (0, 0))
      let σ : ℝ := if annLexSortPos ka kb kc then 1 else -1
      0 < σ * det2D (s_lo.2.1 - s_lo.1) (s_lo.2.2 - s_lo.1) →
      0 < σ * det2D (s_lo.2.1 - s_lo.1) (s_hi.2.2 - s_hi.2.1) →
      0 < σ * det2D (s_hi.2.1 - s_hi.1) (s_hi.2.2 - s_hi.1) →
      (∀ p ∈ annLexKfPrismPairs V_lo V_hi e z_lo z_hi,
        0 < tetDet p.1 ∧ 0 < tetDet p.2 ∧
        ∀ y ∈ polyCellSet (tetCell p.2),
          tetAffineMap p.2 p.1 y =
            liftPt2D (y 2) ((y 0, y 1) +
              annKfSliceDisp s_lo.1 s_lo.2.1 s_lo.2.2
                (s_hi.1 - s_lo.1) (s_hi.2.1 - s_lo.2.1) (s_hi.2.2 - s_lo.2.2)
                ((y 2 - z_lo) / (z_hi - z_lo)) (y 0, y 1)))) →
    (∀ (X : Set (ℝ × ℝ)) (V_lo V_hi : List (ℝ × ℝ)) (idxTris : List (ℕ × ℕ × ℕ)) (z_lo z_hi : ℝ),
      z_lo < z_hi →
      idxTris ≠ [] →
      (∀ e ∈ idxTris,
        0 < det2D ((annEvalIdxTri V_lo e).2.1 - (annEvalIdxTri V_lo e).1)
                  ((annEvalIdxTri V_lo e).2.2 - (annEvalIdxTri V_lo e).1)) →
      List.Pairwise (fun e₁ e₂ =>
        Disjoint (triInt2D (annEvalIdxTri V_lo e₁)) (triInt2D (annEvalIdxTri V_lo e₂))) idxTris →
      (⋃ e ∈ idxTris, triHull2D (annEvalIdxTri V_lo e)) = X →
      let L := idxTris.flatMap (fun e => annLexKfPrismPairs V_lo V_hi e z_lo z_hi)
      L ≠ [] ∧
      IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ X ∧ z_lo ≤ x 2 ∧ x 2 ≤ z_hi}
        (L.map (fun p => tetCell p.2))) →
    ∀ (R₀ ε y_L y_R : ℝ) (v_k : R3) (d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ)
      (β_lo β_hi : List (ℝ × ℝ)) (idxTris_Ω : List (ℕ × ℕ × ℕ)),
      2 < R₀ →
      0 < ε →
      d_k.1 ^ 2 + d_k.2 ^ 2 = 1 →
      0 < ρ_d →
      0 < ρ_n →
      (∀ p ∈ rotRect2D (v_k 0, v_k 1) d_k (-d_k.2, d_k.1) ρ_d ρ_n,
        |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) →
      3 ≤ β_lo.length →
      β_lo.length = β_hi.length →
      (∀ hblo0 : 0 < β_lo.length, ∀ hbloL : β_lo.length - 1 < β_lo.length,
       ∀ hbhi0 : 0 < β_hi.length, ∀ hbhiL : β_hi.length - 1 < β_hi.length,
        let c_k := (v_k 0, v_k 1)
        let n_k := (-d_k.2, d_k.1)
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
          ((β_hi[β_hi.length - 1]'hbhiL).2 - c_k.2) * n_k.2| < ρ_n) →
      (∀ θ ∈ Set.Icc (0 : ℝ) 1,
        ∀ hblo0 : 0 < β_lo.length, ∀ hbloL : β_lo.length - 1 < β_lo.length,
        ∀ hbhi0 : 0 < β_hi.length, ∀ hbhiL : β_hi.length - 1 < β_hi.length,
        let β_θ := lerpChain2D β_lo β_hi θ
        let aR_θ := (1 - θ) • (β_lo[0]'hblo0) + θ • (β_hi[0]'hbhi0)
        let aL_θ := (1 - θ) • (β_lo[β_lo.length - 1]'hbloL) + θ • (β_hi[β_hi.length - 1]'hbhiL)
        IsSimplePoly2D β_θ ∧
        (∀ p ∈ polyChainSet2D β_θ \ {aR_θ, aL_θ},
          |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 ∧
          p ∉ rotRect2D (v_k 0, v_k 1) d_k (-d_k.2, d_k.1) ρ_d ρ_n)) →
      IsIndexedAnnularMesh2D R₀ y_L y_R (v_k 0, v_k 1) d_k ρ_d ρ_n
        (lerpChain2D β_lo β_hi (1 / 2)) idxTris_Ω →
      ∃ (ε₁ : ℝ) (ψ_Ω ψ_Ω_inv : ℝ × ℝ → ℝ × ℝ) (Φ_Ω Φ_Ω_inv : R3 → R3),
        ε₁ ∈ Set.Ioo (0 : ℝ) (ε / 4) ∧
        let c_k := (v_k 0, v_k 1)
        let n_k := (-d_k.2, d_k.1)
        let Ω_k := closedSquare2 R₀ \ openRotRect2D c_k d_k n_k ρ_d ρ_n
        let z_lo := v_k 2 - ε₁
        let z_hi₁ := v_k 2 + ε₁
        let θ_lo := (ε - ε₁) / (2 * ε)
        let θ_hi := (ε + ε₁) / (2 * ε)
        let V_lo := annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n (lerpChain2D β_lo β_hi θ_lo)
        let V_hi := annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n (lerpChain2D β_lo β_hi θ_hi)
        let tris_Ω_lo := idxTris_Ω.map (annEvalIdxTri V_lo)
        let tris_Ω_hi := idxTris_Ω.map (annEvalIdxTri V_hi)
        let L_Ω_mid := idxTris_Ω.flatMap (fun e => annLexKfPrismPairs V_lo V_hi e z_lo z_hi₁)
        V_lo.Nodup ∧
        IsPairedTri2D Ω_k tris_Ω_hi tris_Ω_lo ψ_Ω ψ_Ω_inv ∧
        L_Ω_mid ≠ [] ∧
        (∀ p ∈ L_Ω_mid, 0 < tetDet p.1 ∧ 0 < tetDet p.2) ∧
        IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ Ω_k ∧ z_lo ≤ x 2 ∧ x 2 ≤ z_hi₁}
          (L_Ω_mid.map (fun p => tetCell p.1)) ∧
        IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ Ω_k ∧ z_lo ≤ x 2 ∧ x 2 ≤ z_hi₁}
          (L_Ω_mid.map (fun p => tetCell p.2)) ∧
        (∀ p ∈ L_Ω_mid, ∀ x ∈ polyCellSet (tetCell p.1), tetAffineMap p.1 p.2 x = Φ_Ω x) ∧
        (∀ p ∈ L_Ω_mid, ∀ y ∈ polyCellSet (tetCell p.2), tetAffineMap p.2 p.1 y = Φ_Ω_inv y) ∧
        (∀ p ∈ Ω_k,
          Φ_Ω (liftPt2D z_lo p) = liftPt2D z_lo p ∧
          Φ_Ω_inv (liftPt2D z_lo p) = liftPt2D z_lo p ∧
          Φ_Ω (liftPt2D z_hi₁ p) = liftPt2D z_hi₁ (ψ_Ω p) ∧
          Φ_Ω_inv (liftPt2D z_hi₁ p) = liftPt2D z_hi₁ (ψ_Ω_inv p)) ∧
        (∀ x : R3, (x 0, x 1) ∈ Ω_k → z_lo ≤ x 2 → x 2 ≤ z_hi₁ →
          max (|x 0|) (|x 1|) = R₀ → Φ_Ω x = x ∧ Φ_Ω_inv x = x) :=
by
  intro hTetCramer hLexKfDet hStaticPart
    R₀ ε y_L y_R v_k d_k ρ_d ρ_n β_lo β_hi idxTris_Ω
    hR₀ hε hdk hρd hρn hBk_in hβ_len hβ_eq hβ_ends hβ_flow hMesh_half
  let c_k : ℝ × ℝ := (v_k 0, v_k 1)
  let n_k : ℝ × ℝ := (-d_k.2, d_k.1)
  let Ω_k : Set (ℝ × ℝ) := closedSquare2 R₀ \ openRotRect2D c_k d_k n_k ρ_d ρ_n
  have hR₀_pos : 0 < R₀ := by linarith

  obtain ⟨ε₁, μ_half, η₀, η₁,
      hε₁, hμ_pos, hη₀_nn, hη₁_nn, hLip₀, hLip₁,
      hLen_half, hLen_lo, hLen_hi,
      hDist₀, hDist₁, hEndsOrtho, hDetBounds, hLexBounds⟩ :=
    annular_perturbation_radius_and_lex_det_bounds
      R₀ ε y_L y_R c_k d_k ρ_d ρ_n β_lo β_hi idxTris_Ω
      hR₀ hε hdk hρd hρn hBk_in hβ_len hβ_eq hβ_ends hβ_flow hMesh_half

  let z_lo : ℝ := v_k 2 - ε₁
  let z_hi₁ : ℝ := v_k 2 + ε₁
  let θ_lo : ℝ := (ε - ε₁) / (2 * ε)
  let θ_hi : ℝ := (ε + ε₁) / (2 * ε)
  let β_half : List (ℝ × ℝ) := lerpChain2D β_lo β_hi (1 / 2)
  let β_lo₁ : List (ℝ × ℝ) := lerpChain2D β_lo β_hi θ_lo
  let β_hi₁ : List (ℝ × ℝ) := lerpChain2D β_lo β_hi θ_hi
  let V_half : List (ℝ × ℝ) := annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n β_half
  let V_lo : List (ℝ × ℝ) := annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n β_lo₁
  let V_hi : List (ℝ × ℝ) := annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n β_hi₁
  let tris_Ω_lo : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := idxTris_Ω.map (annEvalIdxTri V_lo)
  let tris_Ω_hi : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := idxTris_Ω.map (annEvalIdxTri V_hi)
  let L_Ω_mid : List (Tet3 × Tet3) :=
    idxTris_Ω.flatMap (fun e => annLexKfPrismPairs V_lo V_hi e z_lo z_hi₁)
  let idxTris_full : List (ℕ × ℕ × ℕ) := annFanIdxTris β_lo.length ++ idxTris_Ω

  have hz_lt : z_lo < z_hi₁ := by dsimp only [z_lo, z_hi₁]; linarith [hε₁.1]
  have hμ2_pos : 0 < μ_half / 2 := by linarith
  have hFull_half : annFanIdxTris β_half.length ++ idxTris_Ω = idxTris_full := by
    dsimp only [idxTris_full]; rw [hLen_half]
  have hFull_lo : annFanIdxTris β_lo₁.length ++ idxTris_Ω = idxTris_full := by
    dsimp only [idxTris_full]; rw [hLen_lo]

  
  have hMesh_half_copy := hMesh_half
  rcases hMesh_half_copy with
    ⟨_, _, hNodup_half, _, hIdx_half, _, _, _, hCov_half, hConf_half, _, _, _⟩
  obtain ⟨G₀, Ψ₀, hG₀_eval, _, hG₀_rim, hΨ₀_left, hΨ₀_right, hG₀_lip, _, hG₀_bary⟩ :=
    ann_kf_slice_global_lipschitz_contraction
      R₀ μ_half η₀ V_half V_lo idxTris_full
      hR₀_pos hμ_pos hη₀_nn hLip₀ hNodup_half
      (fun e he => by
        have he' : e ∈ annFanIdxTris β_half.length ++ idxTris_Ω := hFull_half ▸ he
        rcases hIdx_half e he' with ⟨h1, h2, h3, _⟩
        exact ⟨h1, h2, h3, (hDetBounds e he).1⟩)
      (by rw [← hFull_half]; exact hCov_half)
      (fun e₁ he₁ e₂ he₂ =>
        hConf_half e₁ (hFull_half ▸ he₁) e₂ (hFull_half ▸ he₂))
      hDist₀

  have hβ_half_len3 : 3 ≤ β_half.length := by rw [hLen_half]; exact hβ_len
  have hβ_lo₁_eq_half : β_lo₁.length = β_half.length := by rw [hLen_lo, hLen_half]
  have h0_hi_aux : 0 < β_hi₁.length := by rw [hLen_hi]; omega
  have hL_hi_aux : β_hi₁.length - 1 < β_hi₁.length := by rw [hLen_hi]; omega

  obtain ⟨_, hMesh_lo, _⟩ :=
    annular_box_invariance_and_2d_mesh_transfer
      R₀ y_L y_R c_k d_k ρ_d ρ_n β_half β_lo₁ idxTris_Ω G₀ Ψ₀
      hR₀ hdk hρd hρn hβ_half_len3 hβ_lo₁_eq_half
      (fun h0_s hL_s h0_d hL_d => by
        rcases hEndsOrtho h0_s hL_s h0_d hL_d h0_hi_aux hL_hi_aux with ⟨h1, h2, _, _⟩
        exact ⟨h1, h2⟩)
      hMesh_half
      (fun e he => by
        have he' : e ∈ idxTris_full := hFull_half ▸ he
        linarith [(hDetBounds e he').2.1])
      (fun lam hlam e he p hp => hG₀_eval lam hlam e (hFull_half ▸ he) p hp)
      (fun lam p hp => (hG₀_rim lam p hp).1)
      hΨ₀_left hΨ₀_right
      (fun lam p₁ p₂ => by
        simpa only [sub_self, abs_zero, mul_zero, add_zero] using hG₀_lip lam lam p₁ p₂)
      (fun e he α β γ hα hβ hγ hsum =>
        hG₀_bary e (hFull_half ▸ he) α β γ hα hβ hγ hsum)

  
  have hMesh_lo_copy := hMesh_lo
  rcases hMesh_lo_copy with
    ⟨_, _, hNodup_lo, hΩ_ne, hIdx_lo, hPw_lo_full,
      hCov_lo_Ω, _, hCov_lo_full, hConf_lo, _, _, _⟩
  obtain ⟨G₁, Ψ₁, hG₁_eval, hG₁_zero, hG₁_rim, hΨ₁_left, hΨ₁_right,
      hG₁_lip, hΨ₁_lip, hG₁_bary⟩ :=
    ann_kf_slice_global_lipschitz_contraction
      R₀ (μ_half / 2) η₁ V_lo V_hi idxTris_full
      hR₀_pos hμ2_pos hη₁_nn hLip₁ hNodup_lo
      (fun e he => by
        have he' : e ∈ annFanIdxTris β_lo₁.length ++ idxTris_Ω := hFull_lo ▸ he
        rcases hIdx_lo e he' with ⟨h1, h2, h3, _⟩
        exact ⟨h1, h2, h3, (hDetBounds e he).2.1⟩)
      (by rw [← hFull_lo]; exact hCov_lo_full)
      (fun e₁ he₁ e₂ he₂ =>
        hConf_lo e₁ (hFull_lo ▸ he₁) e₂ (hFull_lo ▸ he₂))
      hDist₁

  have hβ_lo₁_len3 : 3 ≤ β_lo₁.length := by rw [hLen_lo]; exact hβ_len
  have hβ_hi₁_eq_lo₁ : β_hi₁.length = β_lo₁.length := by rw [hLen_hi, hLen_lo]
  have h0_half_aux : 0 < β_half.length := by rw [hLen_half]; omega
  have hL_half_aux : β_half.length - 1 < β_half.length := by rw [hLen_half]; omega

  obtain ⟨hInv_Ω, _, hPaired_Ω⟩ :=
    annular_box_invariance_and_2d_mesh_transfer
      R₀ y_L y_R c_k d_k ρ_d ρ_n β_lo₁ β_hi₁ idxTris_Ω G₁ Ψ₁
      hR₀ hdk hρd hρn hβ_lo₁_len3 hβ_hi₁_eq_lo₁
      (fun h0_s hL_s h0_d hL_d => by
        rcases hEndsOrtho h0_half_aux hL_half_aux h0_s hL_s h0_d hL_d with ⟨_, _, h3, h4⟩
        exact ⟨h3, h4⟩)
      hMesh_lo
      (fun e he => by
        have he' : e ∈ idxTris_full := hFull_lo ▸ he
        linarith [(hDetBounds e he').2.2])
      (fun lam hlam e he p hp => hG₁_eval lam hlam e (hFull_lo ▸ he) p hp)
      (fun lam p hp => (hG₁_rim lam p hp).1)
      hΨ₁_left hΨ₁_right
      (fun lam p₁ p₂ => by
        simpa only [sub_self, abs_zero, mul_zero, add_zero] using hG₁_lip lam lam p₁ p₂)
      (fun e he α β γ hα hβ hγ hsum =>
        hG₁_bary e (hFull_lo ▸ he) α β γ hα hβ hγ hsum)

  
  have hPw_lo_Ω :
      List.Pairwise (fun e₁ e₂ =>
        Disjoint (triInt2D (annEvalIdxTri V_lo e₁)) (triInt2D (annEvalIdxTri V_lo e₂))) idxTris_Ω :=
    (List.pairwise_append.mp hPw_lo_full).2.1
  have hDetPos_lo_Ω :
      ∀ e ∈ idxTris_Ω,
        0 < det2D ((annEvalIdxTri V_lo e).2.1 - (annEvalIdxTri V_lo e).1)
                  ((annEvalIdxTri V_lo e).2.2 - (annEvalIdxTri V_lo e).1) :=
    fun e he => (hIdx_lo e (List.mem_append_right _ he)).2.2.2

  obtain ⟨hL_ne, hPart2⟩ :=
    hStaticPart Ω_k V_lo V_hi idxTris_Ω z_lo z_hi₁
      hz_lt hΩ_ne hDetPos_lo_Ω hPw_lo_Ω hCov_lo_Ω

  have hLiftXY : ∀ (z : ℝ) (q : ℝ × ℝ), ((liftPt2D z q) 0, (liftPt2D z q) 1) = q := by
    intro z q
    ext <;> simp [liftPt2D, BraidClosure.mkR3]

  have hConvPreXY : ∀ S : Set (ℝ × ℝ), Convex ℝ S → Convex ℝ {x : R3 | (x 0, x 1) ∈ S} := by
    intro S hS x hx y hy a b ha hb hab
    have hxy : ((a • x + b • y) 0, (a • x + b • y) 1) = a • (x 0, x 1) + b • (y 0, y 1) := by
      ext <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change ((a • x + b • y) 0, (a • x + b • y) 1) ∈ S
    rw [hxy]
    exact hS hx hy ha hb hab

  have hLexSortMem : ∀ (ka kb kc : ℝ × ℝ),
      let s := annLexSortTriple ka kb kc ka kb kc
      s.1 ∈ ({ka, kb, kc} : Set (ℝ × ℝ)) ∧
      s.2.1 ∈ ({ka, kb, kc} : Set (ℝ × ℝ)) ∧
      s.2.2 ∈ ({ka, kb, kc} : Set (ℝ × ℝ)) := by
    intro ka kb kc
    dsimp only [annLexSortTriple]
    split_ifs <;> simp

  have hL_dets_and_aff :
      (∀ p ∈ L_Ω_mid, 0 < tetDet p.1 ∧ 0 < tetDet p.2) ∧
      (∀ p ∈ L_Ω_mid, ∀ y ∈ polyCellSet (tetCell p.2),
        tetAffineMap p.2 p.1 y =
          liftPt2D (y 2) ((y 0, y 1) + G₁ ((y 2 - z_lo) / (z_hi₁ - z_lo)) (y 0, y 1))) := by
    constructor
    · intro p hp
      rcases List.mem_flatMap.mp hp with ⟨e, he, hp_e⟩
      rcases hLexBounds e he with ⟨hB1, hB2, hB3⟩
      rcases hLexKfDet V_lo V_hi e z_lo z_hi₁ hz_lt hB1 hB2 hB3 p hp_e with ⟨hd1, hd2, _⟩
      exact ⟨hd1, hd2⟩
    · intro p hp y hy
      rcases List.mem_flatMap.mp hp with ⟨e, he, hp_e⟩
      rcases hLexBounds e he with ⟨hB1, hB2, hB3⟩
      rcases hLexKfDet V_lo V_hi e z_lo z_hi₁ hz_lt hB1 hB2 hB3 p hp_e with ⟨_, hd2, hAff_y⟩
      have hy_C : y ∈ {x : R3 | (x 0, x 1) ∈ Ω_k ∧ z_lo ≤ x 2 ∧ x 2 ≤ z_hi₁} := by
        rw [hPart2.2.2]
        exact ⟨tetCell p.2, List.mem_map.mpr ⟨p, hp, rfl⟩, hy⟩
      have hlam : (y 2 - z_lo) / (z_hi₁ - z_lo) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hy_C.2.1]) (by linarith [hz_lt]),
          (div_le_one (by linarith [hz_lt])).mpr (by linarith [hy_C.2.2])⟩
      have hy_hull : y ∈ convexHull ℝ ({p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2} : Set R3) := by
        rwa [← (hTetCramer p.2 p.2 hd2 hd2).1]
      let ka := V_lo.getD e.1 (0, 0)
      let kb := V_lo.getD e.2.1 (0, 0)
      let kc := V_lo.getD e.2.2 (0, 0)
      let s_lo := annLexSortTriple ka kb kc ka kb kc
      have hSubTri : ({ka, kb, kc} : Set (ℝ × ℝ)) ⊆ triHull2D (annEvalIdxTri V_lo e) :=
        subset_convexHull ℝ ({ka, kb, kc} : Set (ℝ × ℝ))
      rcases hLexSortMem ka kb kc with ⟨hs1_set, hs2_set, hs3_set⟩
      have hs1_tri : s_lo.1 ∈ triHull2D (annEvalIdxTri V_lo e) := hSubTri hs1_set
      have hs2_tri : s_lo.2.1 ∈ triHull2D (annEvalIdxTri V_lo e) := hSubTri hs2_set
      have hs3_tri : s_lo.2.2 ∈ triHull2D (annEvalIdxTri V_lo e) := hSubTri hs3_set
      have hVertsInCyl :
          ({p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2} : Set R3) ⊆
            {x : R3 | (x 0, x 1) ∈ triHull2D (annEvalIdxTri V_lo e)} := by
        have hp_e' := hp_e
        dsimp only [annLexKfPrismPairs] at hp_e'
        split_ifs at hp_e' <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_e' <;>
          rcases hp_e' with rfl | rfl | rfl <;>
          (intro v hv;
           simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv;
           rcases hv with rfl | rfl | rfl | rfl <;>
             simpa only [Set.mem_ofPred_eq, hLiftXY] using
               (by assumption : _ ∈ triHull2D (annEvalIdxTri V_lo e)))
      have hy_tri : (y 0, y 1) ∈ triHull2D (annEvalIdxTri V_lo e) :=
        convexHull_min hVertsInCyl (hConvPreXY _ (convex_convexHull ℝ _)) hy_hull
      have hhe_full : e ∈ idxTris_full := List.mem_append_right _ he
      rw [hAff_y y hy, ← hG₁_eval ((y 2 - z_lo) / (z_hi₁ - z_lo)) hlam e hhe_full (y 0, y 1) hy_tri]

  obtain ⟨Φ_Ω, Φ_Ω_inv, hPart1, hAff1, hAff2, hSlices, hOuterFix⟩ :=
    slicewise_homeo_3d_prism_partition_transfer
      hTetCramer R₀ z_lo z_hi₁ η₁ Ω_k L_Ω_mid G₁ Ψ₁
      hz_lt hη₁_nn hG₁_zero hG₁_rim hΨ₁_left hΨ₁_right
      hG₁_lip hΨ₁_lip hInv_Ω hL_dets_and_aff.1 hPart2 hL_dets_and_aff.2

  exact ⟨ε₁, Ψ₁ 1, fun p => p + G₁ 1 p, Φ_Ω, Φ_Ω_inv,
    hε₁, hNodup_lo, hPaired_Ω, hL_ne, hL_dets_and_aff.1, hPart1, hPart2,
    hAff1, hAff2, hSlices, hOuterFix⟩


theorem parallel_chain_wall_and_trapezoid_sweep : (∀ (T S : Tet3), 0 < tetDet T → 0 < tetDet S →
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      (∀ α₀ α₁ α₂ α₃ : ℝ, α₀ + α₁ + α₂ + α₃ = 1 →
        tetAffineMap T S (α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2.1 + α₃ • T.2.2.2) =
          α₀ • S.1 + α₁ • S.2.1 + α₂ • S.2.2.1 + α₃ • S.2.2.2)) →
    ∀ (R₀ ε ε₁ y_L y_R : ℝ) (v_k : R3) (d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ)
      (β_lo β_hi : List (ℝ × ℝ)) (idxTris_Ω : List (ℕ × ℕ × ℕ))
      (ψ_Ω ψ_Ω_inv : ℝ × ℝ → ℝ × ℝ) (Φ_Ω Φ_Ω_inv : R3 → R3),
      0 < ε →
      ε₁ ∈ Set.Ioo (0 : ℝ) (ε / 4) →
      3 ≤ β_lo.length →
      β_lo.length = β_hi.length →
      (∀ i : Fin (β_lo.length - 1),
        ∀ hi0 : i.val < β_hi.length, ∀ hi1 : i.val + 1 < β_hi.length,
        ∃ κ : ℝ, 0 < κ ∧
          (β_hi[i.val + 1]'hi1 - β_hi[i.val]'hi0) =
            κ • (β_lo[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) -
                 β_lo[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))) →
      let c_k := (v_k 0, v_k 1)
      let n_k := (-d_k.2, d_k.1)
      let Ω_k := closedSquare2 R₀ \ openRotRect2D c_k d_k n_k ρ_d ρ_n
      let z_lo := v_k 2 - ε₁
      let z_hi₁ := v_k 2 + ε₁
      let θ_lo := (ε - ε₁) / (2 * ε)
      let θ_hi := (ε + ε₁) / (2 * ε)
      let β_lo₁ := lerpChain2D β_lo β_hi θ_lo
      let β_hi₁ := lerpChain2D β_lo β_hi θ_hi
      let V_lo := annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n β_lo₁
      let V_hi := annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n β_hi₁
      let tris_Ω_lo := idxTris_Ω.map (annEvalIdxTri V_lo)
      let tris_Ω_hi := idxTris_Ω.map (annEvalIdxTri V_hi)
      let L_Ω_mid := idxTris_Ω.flatMap (fun e => annLexKfPrismPairs V_lo V_hi e z_lo z_hi₁)
      V_lo.Nodup →
      (∀ e ∈ idxTris_Ω, e.1 < V_lo.length ∧ e.2.1 < V_lo.length ∧ e.2.2 < V_lo.length) →
      (∀ i : Fin (β_lo.length - 1), ∃ e ∈ idxTris_Ω,
        ({i.val, i.val + 1} : Set ℕ) ⊆ ({e.1, e.2.1, e.2.2} : Set ℕ)) →
      (∀ k : Fin 6,
        let r := (annOuterRimIdx β_lo.length)[k.val]'(by simp [annOuterRimIdx])
        ∃ e ∈ idxTris_Ω, ({r.1, r.2} : Set ℕ) ⊆ ({e.1, e.2.1, e.2.2} : Set ℕ)) →
      (∀ k : Fin 6,
        let b := (annBdryIdx β_lo.length)[k.val]'(by simp [annBdryIdx])
        ∃ e ∈ idxTris_Ω, ({b.1, b.2} : Set ℕ) ⊆ ({e.1, e.2.1, e.2.2} : Set ℕ)) →
      IsPairedTri2D Ω_k tris_Ω_hi tris_Ω_lo ψ_Ω ψ_Ω_inv →
      (∀ p ∈ L_Ω_mid, 0 < tetDet p.1 ∧ 0 < tetDet p.2) →
      (∀ p ∈ L_Ω_mid, ∀ x ∈ polyCellSet (tetCell p.1), tetAffineMap p.1 p.2 x = Φ_Ω x) →
      (∀ p ∈ L_Ω_mid, ∀ y ∈ polyCellSet (tetCell p.2), tetAffineMap p.2 p.1 y = Φ_Ω_inv y) →
      ψ_Ω '' polyChainSet2D β_hi₁ = polyChainSet2D β_lo₁ ∧
      (∀ k : Fin 6,
        let s_rim := (vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])
        (∃ t ∈ tris_Ω_lo,
          segment ℝ s_rim.1 s_rim.2 ∈
            ({segment ℝ t.1 t.2.1, segment ℝ t.2.1 t.2.2, segment ℝ t.2.2 t.1} :
              Set (Set (ℝ × ℝ)))) ∧
        (∃ u ∈ tris_Ω_hi,
          segment ℝ s_rim.1 s_rim.2 ∈
            ({segment ℝ u.1 u.2.1, segment ℝ u.2.1 u.2.2, segment ℝ u.2.2 u.1} :
              Set (Set (ℝ × ℝ)))) ∧
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          ψ_Ω ((1 - α) • s_rim.1 + α • s_rim.2) = (1 - α) • s_rim.1 + α • s_rim.2 ∧
          ψ_Ω_inv ((1 - α) • s_rim.1 + α • s_rim.2) = (1 - α) • s_rim.1 + α • s_rim.2) ∧
      (∀ hlo0 : 0 < β_lo₁.length, ∀ hloL : β_lo₁.length - 1 < β_lo₁.length,
       ∀ hhi0 : 0 < β_hi₁.length, ∀ hhiL : β_hi₁.length - 1 < β_hi₁.length,
       ∀ k : Fin 6,
        let s_lo := (vboxBdrySegs c_k d_k ρ_d ρ_n
          (β_lo₁[β_lo₁.length - 1]'hloL) (β_lo₁[0]'hlo0))[k.val]'(by simp [vboxBdrySegs])
        let s_hi := (vboxBdrySegs c_k d_k ρ_d ρ_n
          (β_hi₁[β_hi₁.length - 1]'hhiL) (β_hi₁[0]'hhi0))[k.val]'(by simp [vboxBdrySegs])
        (∃ t ∈ tris_Ω_lo,
          segment ℝ s_lo.1 s_lo.2 ∈
            ({segment ℝ t.1 t.2.1, segment ℝ t.2.1 t.2.2, segment ℝ t.2.2 t.1} :
              Set (Set (ℝ × ℝ)))) ∧
        (∃ u ∈ tris_Ω_hi,
          segment ℝ s_hi.1 s_hi.2 ∈
            ({segment ℝ u.1 u.2.1, segment ℝ u.2.1 u.2.2, segment ℝ u.2.2 u.1} :
              Set (Set (ℝ × ℝ)))) ∧
        (∀ α ∈ Set.Icc (0 : ℝ) 1,
          ψ_Ω ((1 - α) • s_hi.1 + α • s_hi.2) = (1 - α) • s_lo.1 + α • s_lo.2 ∧
          ψ_Ω_inv ((1 - α) • s_lo.1 + α • s_lo.2) = (1 - α) • s_hi.1 + α • s_hi.2) ∧
        (∀ pair ∈ vboxWall2Tris z_lo z_hi₁ s_lo.1 s_lo.2 s_hi.1 s_hi.2
            s_lo.1 s_lo.2 s_lo.1 s_lo.2 s_lo.1 s_lo.2,
          ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
            Φ_Ω (α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2) =
              α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2 ∧
            Φ_Ω_inv (α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2) =
              α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2)) ∧
      Φ_Ω '' {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧
        (y 0, y 1) ∈ polyChainSet2D (lerpChain2D β_lo β_hi ((y 2 - (v_k 2 - ε)) / (2 * ε)))} =
        {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧ (y 0, y 1) ∈ polyChainSet2D β_lo₁} :=
by
  intro hTet R₀ ε ε₁ y_L y_R v_k d_k ρ_d ρ_n β_lo β_hi idxTris_Ω
    ψ_Ω ψ_Ω_inv Φ_Ω Φ_Ω_inv
    hε hε₁ hβ_len hβ_eq hβ_par
    c_k n_k Ω_k z_lo z_hi₁ θ_lo θ_hi β_lo₁ β_hi₁ V_lo V_hi tris_Ω_lo tris_Ω_hi L_Ω_mid
    _hNodup_Vlo _hIdx_Vlo hEdge_chain hEdge_rim hEdge_bdry
    hPair hL_det hAff1 hAff2

  have h2DEdge : ∀ (a_idx b_idx : ℕ), a_idx ≠ b_idx →
      (∃ e ∈ idxTris_Ω, ({a_idx, b_idx} : Set ℕ) ⊆ ({e.1, e.2.1, e.2.2} : Set ℕ)) →
      let p_lo := V_lo.getD a_idx (0, 0)
      let q_lo := V_lo.getD b_idx (0, 0)
      let p_hi := V_hi.getD a_idx (0, 0)
      let q_hi := V_hi.getD b_idx (0, 0)
      (∃ t ∈ tris_Ω_lo,
        segment ℝ p_lo q_lo ∈
          ({segment ℝ t.1 t.2.1, segment ℝ t.2.1 t.2.2, segment ℝ t.2.2 t.1} :
            Set (Set (ℝ × ℝ)))) ∧
      (∃ u ∈ tris_Ω_hi,
        segment ℝ p_hi q_hi ∈
          ({segment ℝ u.1 u.2.1, segment ℝ u.2.1 u.2.2, segment ℝ u.2.2 u.1} :
            Set (Set (ℝ × ℝ)))) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        ψ_Ω ((1 - α) • p_hi + α • q_hi) = (1 - α) • p_lo + α • q_lo ∧
        ψ_Ω_inv ((1 - α) • p_lo + α • q_lo) = (1 - α) • p_hi + α • q_hi) := by
    intro a_idx b_idx hab_ne ⟨e, he_mem, hSub⟩
    dsimp only
    rcases List.mem_iff_getElem.mp he_mem with ⟨r, hr, rfl⟩
    let e := idxTris_Ω[r]'hr
    have he_in : e ∈ idxTris_Ω := List.getElem_mem hr
    let t := annEvalIdxTri V_lo e
    let d := annEvalIdxTri V_hi e
    have ht_mem : t ∈ tris_Ω_lo := List.mem_map_of_mem he_in
    have hd_mem : d ∈ tris_Ω_hi := List.mem_map_of_mem he_in
    have hr_hi : r < tris_Ω_hi.length := by simpa [tris_Ω_hi] using hr
    have hr_lo : r < tris_Ω_lo.length := by simpa [tris_Ω_lo] using hr
    have hBaryRaw := hPair.2.2.2.2.2.2.2.2.2.2.2.2 ⟨r, hr_hi⟩ hr_lo
    have hd_eq : tris_Ω_hi[r]'hr_hi = d := by simp [tris_Ω_hi, d, e]
    have ht_eq : tris_Ω_lo[r]'hr_lo = t := by simp [tris_Ω_lo, t, e]
    dsimp only at hBaryRaw
    rw [hd_eq, ht_eq] at hBaryRaw
    have ha : a_idx = e.1 ∨ a_idx = e.2.1 ∨ a_idx = e.2.2 := by
      simpa using hSub (by simp)
    have hb : b_idx = e.1 ∨ b_idx = e.2.1 ∨ b_idx = e.2.2 := by
      simpa using hSub (by simp)
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · exact absurd (ha.trans hb.symm) hab_ne
    · refine ⟨⟨t, ht_mem, by rw [ha, hb]; exact Set.mem_insert _ _⟩,
        ⟨d, hd_mem, by rw [ha, hb]; exact Set.mem_insert _ _⟩, fun α ⟨hα0, hα1⟩ => ?_⟩
      rw [ha, hb]
      simpa only [t, d, annEvalIdxTri, zero_smul, add_zero] using
        hBaryRaw (1 - α) α 0 (by linarith) hα0 le_rfl (by ring)
    · refine ⟨⟨t, ht_mem, by
          rw [ha, hb]; exact Or.inr (Or.inr (segment_symm ℝ t.1 t.2.2))⟩,
        ⟨d, hd_mem, by
          rw [ha, hb]; exact Or.inr (Or.inr (segment_symm ℝ d.1 d.2.2))⟩,
        fun α ⟨hα0, hα1⟩ => ?_⟩
      rw [ha, hb]
      simpa only [t, d, annEvalIdxTri, zero_smul, add_zero] using
        hBaryRaw (1 - α) 0 α (by linarith) le_rfl hα0 (by ring)
    · refine ⟨⟨t, ht_mem, by
          rw [ha, hb]; exact Or.inl (segment_symm ℝ t.2.1 t.1)⟩,
        ⟨d, hd_mem, by
          rw [ha, hb]; exact Or.inl (segment_symm ℝ d.2.1 d.1)⟩,
        fun α ⟨hα0, hα1⟩ => ?_⟩
      rw [ha, hb]
      have h := hBaryRaw α (1 - α) 0 hα0 (by linarith) le_rfl (by ring)
      simpa only [t, d, annEvalIdxTri, zero_smul, zero_add, add_zero, add_comm] using h
    · exact absurd (ha.trans hb.symm) hab_ne
    · refine ⟨⟨t, ht_mem, by rw [ha, hb]; exact Or.inr (Or.inl rfl)⟩,
        ⟨d, hd_mem, by rw [ha, hb]; exact Or.inr (Or.inl rfl)⟩, fun α ⟨hα0, hα1⟩ => ?_⟩
      rw [ha, hb]
      simpa only [t, d, annEvalIdxTri, zero_smul, zero_add] using
        hBaryRaw 0 (1 - α) α le_rfl (by linarith) hα0 (by ring)
    · refine ⟨⟨t, ht_mem, by rw [ha, hb]; exact Or.inr (Or.inr rfl)⟩,
        ⟨d, hd_mem, by rw [ha, hb]; exact Or.inr (Or.inr rfl)⟩, fun α ⟨hα0, hα1⟩ => ?_⟩
      rw [ha, hb]
      have h := hBaryRaw α 0 (1 - α) hα0 le_rfl (by linarith) (by ring)
      simpa only [t, d, annEvalIdxTri, zero_smul, zero_add, add_zero, add_comm] using h
    · refine ⟨⟨t, ht_mem, by
          rw [ha, hb]; exact Or.inr (Or.inl (segment_symm ℝ t.2.2 t.2.1))⟩,
        ⟨d, hd_mem, by
          rw [ha, hb]; exact Or.inr (Or.inl (segment_symm ℝ d.2.2 d.2.1))⟩,
        fun α ⟨hα0, hα1⟩ => ?_⟩
      rw [ha, hb]
      have h := hBaryRaw 0 α (1 - α) le_rfl hα0 (by linarith) (by ring)
      simpa only [t, d, annEvalIdxTri, zero_smul, zero_add, add_comm] using h
    · exact absurd (ha.trans hb.symm) hab_ne

  have hTetMem : ∀ (T : Tet3), 0 < tetDet T →
      ∀ α₀ α₁ α₂ α₃ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ →
      α₀ + α₁ + α₂ + α₃ = 1 →
      α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2.1 + α₃ • T.2.2.2 ∈ polyCellSet (tetCell T) := by
    intro T hDetT α₀ α₁ α₂ α₃ h0 h1 h2 h3 hsum
    rw [(hTet T T hDetT hDetT).1]
    let w : Fin 4 → ℝ := ![α₀, α₁, α₂, α₃]
    let z : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 4)), w i = 1 := by
      rw [Fin.sum_univ_four]; dsimp [w]; linarith
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := by
      intro i _; fin_cases i <;> simp [w, h0, h1, h2, h3]
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin 4)), z i ∈ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) := by
      intro i _; fin_cases i <;> simp [z]
    have hmem := (Finset.univ : Finset (Fin 4)).centerMass_mem_convexHull hw0 (by linarith) hz
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum, Fin.sum_univ_four] at hmem
    simpa [w, z, add_assoc] using hmem

  have hTetEval : ∀ p ∈ L_Ω_mid,
      ∀ α₀ α₁ α₂ α₃ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ →
      α₀ + α₁ + α₂ + α₃ = 1 →
      Φ_Ω (α₀ • p.1.1 + α₁ • p.1.2.1 + α₂ • p.1.2.2.1 + α₃ • p.1.2.2.2) =
        α₀ • p.2.1 + α₁ • p.2.2.1 + α₂ • p.2.2.2.1 + α₃ • p.2.2.2.2 ∧
      Φ_Ω_inv (α₀ • p.2.1 + α₁ • p.2.2.1 + α₂ • p.2.2.2.1 + α₃ • p.2.2.2.2) =
        α₀ • p.1.1 + α₁ • p.1.2.1 + α₂ • p.1.2.2.1 + α₃ • p.1.2.2.2 := by
    intro p hp α₀ α₁ α₂ α₃ h0 h1 h2 h3 hsum
    rcases hL_det p hp with ⟨hd1, hd2⟩
    have hx := hTetMem p.1 hd1 α₀ α₁ α₂ α₃ h0 h1 h2 h3 hsum
    have hy := hTetMem p.2 hd2 α₀ α₁ α₂ α₃ h0 h1 h2 h3 hsum
    refine ⟨?_, ?_⟩
    · rw [← hAff1 p hp _ hx, (hTet p.1 p.2 hd1 hd2).2 α₀ α₁ α₂ α₃ hsum]
    · rw [← hAff2 p hp _ hy, (hTet p.2 p.1 hd2 hd1).2 α₀ α₁ α₂ α₃ hsum]

  have hLexIrrefl : ∀ p : ℝ × ℝ, ¬ LexLt2D p p := by
    rintro p (h | ⟨_, h⟩) <;> linarith

  have hLexAsym : ∀ {p q : ℝ × ℝ}, LexLt2D p q → ¬ LexLt2D q p := by
    rintro p q (h1 | ⟨h1, h2⟩) (g1 | ⟨g1, g2⟩) <;> linarith

  have hLexTrans : ∀ {p q r : ℝ × ℝ}, LexLt2D p q → LexLt2D q r → LexLt2D p r := by
    rintro p q r (h1 | ⟨h1, h2⟩) (g1 | ⟨g1, g2⟩)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩

  have hLexTrich : ∀ {p q : ℝ × ℝ}, p ≠ q → LexLt2D p q ∨ LexLt2D q p := by
    intro p q hne
    rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact absurd (Prod.ext h1 h2) hne
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inr (Or.inl h1)

  have hSortStrict : ∀ (ka kb kc ha hb hc : ℝ × ℝ),
      ka ≠ kb → kb ≠ kc → ka ≠ kc →
      let s_lo := annLexSortTriple ka kb kc ka kb kc
      let s_hi := annLexSortTriple ka kb kc ha hb hc
      let slots : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
        {(s_lo.1, s_hi.1), (s_lo.2.1, s_hi.2.1), (s_lo.2.2, s_hi.2.2)}
      LexLt2D s_lo.1 s_lo.2.1 ∧ LexLt2D s_lo.2.1 s_lo.2.2 ∧ LexLt2D s_lo.1 s_lo.2.2 ∧
      (ka, ha) ∈ slots ∧ (kb, hb) ∈ slots ∧ (kc, hc) ∈ slots := by
    intro ka kb kc ha hb hc hab_ne hbc_ne hac_ne
    dsimp only
    by_cases hab : LexLt2D ka kb <;>
      by_cases hbc : LexLt2D kb kc <;>
      by_cases hac : LexLt2D ka kc
    · simp [annLexSortTriple, hab, hbc, hac]
    · exact absurd (hLexTrans hab hbc) hac
    · have hcb : LexLt2D kc kb := (hLexTrich hbc_ne).resolve_left hbc
      simp [annLexSortTriple, hab, hbc, hac, hcb]
    · have hca : LexLt2D kc ka := (hLexTrich hac_ne).resolve_left hac
      have hcb : LexLt2D kc kb := (hLexTrich hbc_ne).resolve_left hbc
      simp [annLexSortTriple, hab, hbc, hac, hca, hcb]
    · have hba : LexLt2D kb ka := (hLexTrich hab_ne).resolve_left hab
      simp [annLexSortTriple, hab, hbc, hac, hba]
    · have hba : LexLt2D kb ka := (hLexTrich hab_ne).resolve_left hab
      have hca : LexLt2D kc ka := (hLexTrich hac_ne).resolve_left hac
      simp [annLexSortTriple, hab, hbc, hac, hba, hca]
    · have hba : LexLt2D kb ka := (hLexTrich hab_ne).resolve_left hab
      have hcb : LexLt2D kc kb := (hLexTrich hbc_ne).resolve_left hbc
      exact absurd (hLexTrans hcb hba) (hLexAsym hac)
    · have hba : LexLt2D kb ka := (hLexTrich hab_ne).resolve_left hab
      have hcb : LexLt2D kc kb := (hLexTrich hbc_ne).resolve_left hbc
      have hca : LexLt2D kc ka := (hLexTrich hac_ne).resolve_left hac
      simp [annLexSortTriple, hab, hbc, hac, hba, hcb, hca]

  have hWallOrdered : ∀ e ∈ idxTris_Ω,
      let ka := V_lo.getD e.1 (0, 0)
      let kb := V_lo.getD e.2.1 (0, 0)
      let kc := V_lo.getD e.2.2 (0, 0)
      let s_lo := annLexSortTriple ka kb kc ka kb kc
      let s_hi := annLexSortTriple ka kb kc
        (V_hi.getD e.1 (0, 0)) (V_hi.getD e.2.1 (0, 0)) (V_hi.getD e.2.2 (0, 0))
      let slots : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
        {(s_lo.1, s_hi.1), (s_lo.2.1, s_hi.2.1), (s_lo.2.2, s_hi.2.2)}
      LexLt2D s_lo.1 s_lo.2.1 → LexLt2D s_lo.2.1 s_lo.2.2 → LexLt2D s_lo.1 s_lo.2.2 →
      ∀ (p_lo q_lo p_hi q_hi : ℝ × ℝ),
        (p_lo, p_hi) ∈ slots → (q_lo, q_hi) ∈ slots → LexLt2D p_lo q_lo →
        ∀ pair ∈ vboxWall2Tris z_lo z_hi₁ p_lo q_lo p_hi q_hi
            p_lo q_lo p_lo q_lo p_lo q_lo,
          ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
            Φ_Ω (α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2) =
              α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2 ∧
            Φ_Ω_inv (α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2) =
              α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2 := by
    intro e he_mem
    dsimp only
    let ka := V_lo.getD e.1 (0, 0)
    let kb := V_lo.getD e.2.1 (0, 0)
    let kc := V_lo.getD e.2.2 (0, 0)
    let s_lo := annLexSortTriple ka kb kc ka kb kc
    let s_hi := annLexSortTriple ka kb kc
      (V_hi.getD e.1 (0, 0)) (V_hi.getD e.2.1 (0, 0)) (V_hi.getD e.2.2 (0, 0))
    let U₀ := liftPt2D z_lo s_lo.1
    let V₀ := liftPt2D z_lo s_lo.2.1
    let W₀ := liftPt2D z_lo s_lo.2.2
    let U₁ := liftPt2D z_hi₁ s_hi.1
    let V₁ := liftPt2D z_hi₁ s_hi.2.1
    let W₁ := liftPt2D z_hi₁ s_hi.2.2
    let U₁' := liftPt2D z_hi₁ s_lo.1
    let V₁' := liftPt2D z_hi₁ s_lo.2.1
    let W₁' := liftPt2D z_hi₁ s_lo.2.2
    have hPrismEq :
        annLexKfPrismPairs V_lo V_hi e z_lo z_hi₁ =
          if annLexSortPos ka kb kc then
            [((U₀, V₀, W₀, W₁), (U₀, V₀, W₀, W₁')),
             ((U₀, V₀, W₁, V₁), (U₀, V₀, W₁', V₁')),
             ((U₀, U₁, V₁, W₁), (U₀, U₁', V₁', W₁'))]
          else
            [((U₀, V₀, W₁, W₀), (U₀, V₀, W₁', W₀)),
             ((U₀, V₀, V₁, W₁), (U₀, V₀, V₁', W₁')),
             ((U₀, U₁, W₁, V₁), (U₀, U₁', W₁', V₁'))] := rfl
    have hPrismSub : ∀ p ∈ annLexKfPrismPairs V_lo V_hi e z_lo z_hi₁, p ∈ L_Ω_mid :=
      fun p hp => List.mem_flatMap.mpr ⟨e, he_mem, hp⟩
    have hSwap34 : ∀ (A B C D A' B' C' D' : R3),
        ((A, B, D, C), (A', B', D', C')) ∈ L_Ω_mid →
        ∀ α₀ α₁ α₂ α₃ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ →
        α₀ + α₁ + α₂ + α₃ = 1 →
        Φ_Ω (α₀ • A + α₁ • B + α₂ • C + α₃ • D) =
          α₀ • A' + α₁ • B' + α₂ • C' + α₃ • D' ∧
        Φ_Ω_inv (α₀ • A' + α₁ • B' + α₂ • C' + α₃ • D') =
          α₀ • A + α₁ • B + α₂ • C + α₃ • D := by
      intro A B C D A' B' C' D' hp α₀ α₁ α₂ α₃ h0 h1 h2 h3 hsum
      have h := hTetEval ((A, B, D, C), (A', B', D', C')) hp α₀ α₁ α₃ α₂ h0 h1 h3 h2 (by linarith)
      have hL : α₀ • A + α₁ • B + α₃ • D + α₂ • C = α₀ • A + α₁ • B + α₂ • C + α₃ • D := by abel
      have hR : α₀ • A' + α₁ • B' + α₃ • D' + α₂ • C' = α₀ • A' + α₁ • B' + α₂ • C' + α₃ • D' := by abel
      rwa [hL, hR] at h
    have hK1 : ∀ α₀ α₁ α₂ α₃ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ →
        α₀ + α₁ + α₂ + α₃ = 1 →
        Φ_Ω (α₀ • U₀ + α₁ • V₀ + α₂ • W₀ + α₃ • W₁) =
          α₀ • U₀ + α₁ • V₀ + α₂ • W₀ + α₃ • W₁' ∧
        Φ_Ω_inv (α₀ • U₀ + α₁ • V₀ + α₂ • W₀ + α₃ • W₁') =
          α₀ • U₀ + α₁ • V₀ + α₂ • W₀ + α₃ • W₁ := by
      cases hPos : annLexSortPos ka kb kc
      · exact hSwap34 U₀ V₀ W₀ W₁ U₀ V₀ W₀ W₁'
          (hPrismSub _ (by rw [hPrismEq, hPos]; simp))
      · exact hTetEval ((U₀, V₀, W₀, W₁), (U₀, V₀, W₀, W₁'))
          (hPrismSub _ (by rw [hPrismEq, hPos]; simp))
    have hK2 : ∀ α₀ α₁ α₂ α₃ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ →
        α₀ + α₁ + α₂ + α₃ = 1 →
        Φ_Ω (α₀ • U₀ + α₁ • V₀ + α₂ • W₁ + α₃ • V₁) =
          α₀ • U₀ + α₁ • V₀ + α₂ • W₁' + α₃ • V₁' ∧
        Φ_Ω_inv (α₀ • U₀ + α₁ • V₀ + α₂ • W₁' + α₃ • V₁') =
          α₀ • U₀ + α₁ • V₀ + α₂ • W₁ + α₃ • V₁ := by
      cases hPos : annLexSortPos ka kb kc
      · exact hSwap34 U₀ V₀ W₁ V₁ U₀ V₀ W₁' V₁'
          (hPrismSub _ (by rw [hPrismEq, hPos]; simp))
      · exact hTetEval ((U₀, V₀, W₁, V₁), (U₀, V₀, W₁', V₁'))
          (hPrismSub _ (by rw [hPrismEq, hPos]; simp))
    have hK3 : ∀ α₀ α₁ α₂ α₃ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ →
        α₀ + α₁ + α₂ + α₃ = 1 →
        Φ_Ω (α₀ • U₀ + α₁ • U₁ + α₂ • V₁ + α₃ • W₁) =
          α₀ • U₀ + α₁ • U₁' + α₂ • V₁' + α₃ • W₁' ∧
        Φ_Ω_inv (α₀ • U₀ + α₁ • U₁' + α₂ • V₁' + α₃ • W₁') =
          α₀ • U₀ + α₁ • U₁ + α₂ • V₁ + α₃ • W₁ := by
      cases hPos : annLexSortPos ka kb kc
      · exact hSwap34 U₀ U₁ V₁ W₁ U₀ U₁' V₁' W₁'
          (hPrismSub _ (by rw [hPrismEq, hPos]; simp))
      · exact hTetEval ((U₀, U₁, V₁, W₁), (U₀, U₁', V₁', W₁'))
          (hPrismSub _ (by rw [hPrismEq, hPos]; simp))
    intro h01 h12 h02 p_lo q_lo p_hi q_hi hp_slot hq_slot hLex
      pair hpair α β γ hα hβ hγ hsum
    simp only [vboxWall2Tris, hLex, decide_true, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false] at hpair
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hp_slot hq_slot
    rcases hp_slot with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hq_slot with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
    · rw [← hq1] at hLex; exact absurd hLex (hLexIrrefl _)
    · rw [hq1, hq2] at hpair
      rcases hpair with rfl | rfl
      · have h := hK2 α β 0 γ hα hβ le_rfl hγ (by linarith)
        simpa only [zero_smul, add_zero] using h
      · have h := hK3 α γ β 0 hα hγ hβ le_rfl (by linarith)
        have hL : α • U₀ + γ • U₁ + β • V₁ + (0 : ℝ) • W₁ = α • U₀ + β • V₁ + γ • U₁ := by
          simp only [zero_smul, add_zero]; abel
        have hR : α • U₀ + γ • U₁' + β • V₁' + (0 : ℝ) • W₁' = α • U₀ + β • V₁' + γ • U₁' := by
          simp only [zero_smul, add_zero]; abel
        rwa [hL, hR] at h
    · rw [hq1, hq2] at hpair
      rcases hpair with rfl | rfl
      · have h := hK1 α 0 β γ hα le_rfl hβ hγ (by linarith)
        simpa only [zero_smul, add_zero] using h
      · have h := hK3 α γ 0 β hα hγ le_rfl hβ (by linarith)
        have hL : α • U₀ + γ • U₁ + (0 : ℝ) • V₁ + β • W₁ = α • U₀ + β • W₁ + γ • U₁ := by
          simp only [zero_smul, add_zero]; abel
        have hR : α • U₀ + γ • U₁' + (0 : ℝ) • V₁' + β • W₁' = α • U₀ + β • W₁' + γ • U₁' := by
          simp only [zero_smul, add_zero]; abel
        rwa [hL, hR] at h
    · rw [hq1] at hLex; exact absurd hLex (hLexAsym h01)
    · rw [← hq1] at hLex; exact absurd hLex (hLexIrrefl _)
    · rw [hq1, hq2] at hpair
      rcases hpair with rfl | rfl
      · have h := hK1 0 α β γ le_rfl hα hβ hγ (by linarith)
        simpa only [zero_smul, zero_add] using h
      · have h := hK2 0 α β γ le_rfl hα hβ hγ (by linarith)
        simpa only [zero_smul, zero_add] using h
    · rw [hq1] at hLex; exact absurd hLex (hLexAsym h02)
    · rw [hq1] at hLex; exact absurd hLex (hLexAsym h12)
    · rw [← hq1] at hLex; exact absurd hLex (hLexIrrefl _)

  have h3DWall : ∀ (a_idx b_idx : ℕ), a_idx ≠ b_idx →
      (∃ e ∈ idxTris_Ω, ({a_idx, b_idx} : Set ℕ) ⊆ ({e.1, e.2.1, e.2.2} : Set ℕ)) →
      let p_lo := V_lo.getD a_idx (0, 0)
      let q_lo := V_lo.getD b_idx (0, 0)
      let p_hi := V_hi.getD a_idx (0, 0)
      let q_hi := V_hi.getD b_idx (0, 0)
      ∀ pair ∈ vboxWall2Tris z_lo z_hi₁ p_lo q_lo p_hi q_hi
          p_lo q_lo p_lo q_lo p_lo q_lo,
        ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
          Φ_Ω (α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2) =
            α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2 ∧
          Φ_Ω_inv (α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2) =
            α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2 := by
    intro a_idx b_idx hab_ne ⟨e, he_mem, hSub⟩
    dsimp only
    let ka := V_lo.getD e.1 (0, 0)
    let kb := V_lo.getD e.2.1 (0, 0)
    let kc := V_lo.getD e.2.2 (0, 0)
    let ha := V_hi.getD e.1 (0, 0)
    let hb := V_hi.getD e.2.1 (0, 0)
    let hc := V_hi.getD e.2.2 (0, 0)
    have hDet : 0 < det2D (kb - ka) (kc - ka) := by
      have ht : annEvalIdxTri V_lo e ∈ tris_Ω_lo := List.mem_map_of_mem he_mem
      simpa [annEvalIdxTri, ka, kb, kc] using hPair.2.2.2.1 _ ht
    have hab_k : ka ≠ kb := by
      intro h; rw [h] at hDet; simp [det2D] at hDet
    have hbc_k : kb ≠ kc := by
      intro h; rw [h] at hDet
      have h0 : det2D (kc - ka) (kc - ka) = 0 := by simp [det2D]; ring
      linarith
    have hac_k : ka ≠ kc := by
      intro h; rw [h] at hDet; simp [det2D] at hDet
    rcases hSortStrict ka kb kc ha hb hc hab_k hbc_k hac_k with
      ⟨h01, h12, h02, hSlotA, hSlotB, hSlotC⟩
    let p_lo := V_lo.getD a_idx (0, 0)
    let q_lo := V_lo.getD b_idx (0, 0)
    let p_hi := V_hi.getD a_idx (0, 0)
    let q_hi := V_hi.getD b_idx (0, 0)
    have ha_idx : a_idx = e.1 ∨ a_idx = e.2.1 ∨ a_idx = e.2.2 := by
      simpa using hSub (by simp)
    have hb_idx : b_idx = e.1 ∨ b_idx = e.2.1 ∨ b_idx = e.2.2 := by
      simpa using hSub (by simp)
    have hSlotsAndNe :
        (p_lo, p_hi) ∈
          ({((annLexSortTriple ka kb kc ka kb kc).1, (annLexSortTriple ka kb kc ha hb hc).1),
            ((annLexSortTriple ka kb kc ka kb kc).2.1, (annLexSortTriple ka kb kc ha hb hc).2.1),
            ((annLexSortTriple ka kb kc ka kb kc).2.2, (annLexSortTriple ka kb kc ha hb hc).2.2)} :
            Set ((ℝ × ℝ) × (ℝ × ℝ))) ∧
        (q_lo, q_hi) ∈
          ({((annLexSortTriple ka kb kc ka kb kc).1, (annLexSortTriple ka kb kc ha hb hc).1),
            ((annLexSortTriple ka kb kc ka kb kc).2.1, (annLexSortTriple ka kb kc ha hb hc).2.1),
            ((annLexSortTriple ka kb kc ka kb kc).2.2, (annLexSortTriple ka kb kc ha hb hc).2.2)} :
            Set ((ℝ × ℝ) × (ℝ × ℝ))) ∧
        p_lo ≠ q_lo := by
      dsimp only [p_lo, q_lo, p_hi, q_hi]
      rcases ha_idx with ha_i | ha_i | ha_i <;> rcases hb_idx with hb_i | hb_i | hb_i
      · exact absurd (ha_i.trans hb_i.symm) hab_ne
      · rw [ha_i, hb_i]; exact ⟨hSlotA, hSlotB, hab_k⟩
      · rw [ha_i, hb_i]; exact ⟨hSlotA, hSlotC, hac_k⟩
      · rw [ha_i, hb_i]; exact ⟨hSlotB, hSlotA, hab_k.symm⟩
      · exact absurd (ha_i.trans hb_i.symm) hab_ne
      · rw [ha_i, hb_i]; exact ⟨hSlotB, hSlotC, hbc_k⟩
      · rw [ha_i, hb_i]; exact ⟨hSlotC, hSlotA, hac_k.symm⟩
      · rw [ha_i, hb_i]; exact ⟨hSlotC, hSlotB, hbc_k.symm⟩
      · exact absurd (ha_i.trans hb_i.symm) hab_ne
    rcases hSlotsAndNe with ⟨hp_slot, hq_slot, hpq_ne⟩
    by_cases hLex : LexLt2D p_lo q_lo
    · exact hWallOrdered e he_mem h01 h12 h02 p_lo q_lo p_hi q_hi hp_slot hq_slot hLex
    · have hLex' : LexLt2D q_lo p_lo := (hLexTrich hpq_ne).resolve_left hLex
      have hWallEq :
          vboxWall2Tris z_lo z_hi₁ p_lo q_lo p_hi q_hi p_lo q_lo p_lo q_lo p_lo q_lo =
          vboxWall2Tris z_lo z_hi₁ q_lo p_lo q_hi p_hi q_lo p_lo q_lo p_lo q_lo p_lo := by
        simp [vboxWall2Tris, hLex, hLex']
      rw [hWallEq]
      exact hWallOrdered e he_mem h01 h12 h02 q_lo p_lo q_hi p_hi hq_slot hp_slot hLex'

  let baryHull : R3 × R3 × R3 → Set R3 := fun T =>
    {y : R3 | ∃ w₀ w₁ w₂ : ℝ,
      0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      y = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2}

  have hR3Eq : ∀ (y : R3) (w₀ w₁ w₂ z₀ z₁ z₂ : ℝ) (P₀ P₁ P₂ : ℝ × ℝ),
      y 0 = w₀ * P₀.1 + w₁ * P₁.1 + w₂ * P₂.1 →
      y 1 = w₀ * P₀.2 + w₁ * P₁.2 + w₂ * P₂.2 →
      y 2 = w₀ * z₀ + w₁ * z₁ + w₂ * z₂ →
      y = w₀ • liftPt2D z₀ P₀ + w₁ • liftPt2D z₁ P₁ + w₂ • liftPt2D z₂ P₂ := by
    intro y w₀ w₁ w₂ z₀ z₁ z₂ P₀ P₁ P₂ h0 h1 h2
    ext i
    fin_cases i
    · simpa [liftPt2D, BraidClosure.mkR3] using h0
    · simpa [liftPt2D, BraidClosure.mkR3] using h1
    · simpa [liftPt2D, BraidClosure.mkR3] using h2

  have hBaryCoord : ∀ (w₀ w₁ w₂ z₀ z₁ z₂ : ℝ) (P₀ P₁ P₂ : ℝ × ℝ),
      let y := w₀ • liftPt2D z₀ P₀ + w₁ • liftPt2D z₁ P₁ + w₂ • liftPt2D z₂ P₂
      y 0 = w₀ * P₀.1 + w₁ * P₁.1 + w₂ * P₂.1 ∧
      y 1 = w₀ * P₀.2 + w₁ * P₁.2 + w₂ * P₂.2 ∧
      y 2 = w₀ * z₀ + w₁ * z₁ + w₂ * z₂ := by
    intro w₀ w₁ w₂ z₀ z₁ z₂ P₀ P₁ P₂
    exact ⟨by simp [liftPt2D, BraidClosure.mkR3],
           by simp [liftPt2D, BraidClosure.mkR3],
           by simp [liftPt2D, BraidClosure.mkR3]⟩

  have hBaryImg : ∀ (T S : R3 × R3 × R3),
      (∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        Φ_Ω (α • T.1 + β • T.2.1 + γ • T.2.2) = α • S.1 + β • S.2.1 + γ • S.2.2) →
      Φ_Ω '' baryHull T = baryHull S := by
    intro T S hAffTS
    apply Set.Subset.antisymm
    · rintro _ ⟨x, ⟨w₀, w₁, w₂, hw0, hw1, hw2, hsum, rfl⟩, rfl⟩
      exact ⟨w₀, w₁, w₂, hw0, hw1, hw2, hsum, hAffTS w₀ w₁ w₂ hw0 hw1 hw2 hsum⟩
    · rintro y ⟨w₀, w₁, w₂, hw0, hw1, hw2, hsum, rfl⟩
      exact ⟨w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2,
        ⟨w₀, w₁, w₂, hw0, hw1, hw2, hsum, rfl⟩,
        hAffTS w₀ w₁ w₂ hw0 hw1 hw2 hsum⟩

  have hz_lt : z_lo < z_hi₁ := by
    dsimp [z_lo, z_hi₁]; linarith [hε₁.1]
  have hdz_pos : 0 < z_hi₁ - z_lo := by linarith
  have hdz_ne : z_hi₁ - z_lo ≠ 0 := ne_of_gt hdz_pos

  have hTrapDecomp : ∀ (A_lo B_lo A_hi B_hi : ℝ × ℝ) (κ : ℝ),
      0 < κ → B_hi - A_hi = κ • (B_lo - A_lo) →
      {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧
        let lam := (y 2 - z_lo) / (z_hi₁ - z_lo)
        (y 0, y 1) ∈ segment ℝ ((1 - lam) • A_lo + lam • A_hi) ((1 - lam) • B_lo + lam • B_hi)} =
      baryHull (liftPt2D z_lo A_lo, liftPt2D z_lo B_lo, liftPt2D z_hi₁ B_hi) ∪
      baryHull (liftPt2D z_lo A_lo, liftPt2D z_hi₁ B_hi, liftPt2D z_hi₁ A_hi) := by
    intro A_lo B_lo A_hi B_hi κ hκ hPar
    let v : ℝ × ℝ := B_lo - A_lo
    have hBlo1 : B_lo.1 = A_lo.1 + v.1 := by simp [v]
    have hBlo2 : B_lo.2 = A_lo.2 + v.2 := by simp [v]
    have hBhi_eq : B_hi = A_hi + κ • v := by
      have := eq_add_of_sub_eq hPar
      simpa [v, add_comm] using this
    have hBhi1 : B_hi.1 = A_hi.1 + κ * v.1 := by simp [hBhi_eq]
    have hBhi2 : B_hi.2 = A_hi.2 + κ * v.2 := by simp [hBhi_eq]
    ext y
    simp only [Set.mem_ofPred, Set.mem_union]
    constructor
    · rintro ⟨hz1, hz2, hseg⟩
      let lam : ℝ := (y 2 - z_lo) / (z_hi₁ - z_lo)
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hdz_pos)
      have hlam1 : lam ≤ 1 := (div_le_one hdz_pos).mpr (by linarith)
      have h1lam : 0 ≤ 1 - lam := by linarith
      have hy2 : (1 - lam) * z_lo + lam * z_hi₁ = y 2 := by
        dsimp [lam]; field_simp [hdz_ne]; ring
      let D : ℝ := (1 - lam) + lam * κ
      have hD : 0 < D := by
        dsimp [D]; rcases le_or_gt κ 1 with h1 | h1 <;> nlinarith
      rw [segment_eq_image] at hseg
      rcases hseg with ⟨α, ⟨hα0, hα1⟩, hα_pt⟩
      have h1α : 0 ≤ 1 - α := by linarith
      have hy0_raw : ((1 - α) • ((1 - lam) • A_lo + lam • A_hi) +
          α • ((1 - lam) • B_lo + lam • B_hi)).1 = y 0 := congrArg Prod.fst hα_pt
      have hy1_raw : ((1 - α) • ((1 - lam) • A_lo + lam • A_hi) +
          α • ((1 - lam) • B_lo + lam • B_hi)).2 = y 1 := congrArg Prod.snd hα_pt
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, hBlo1, hBlo2, hBhi1, hBhi2] at hy0_raw hy1_raw
      have hy0 : y 0 = (1 - lam) * A_lo.1 + lam * A_hi.1 + α * D * v.1 := by
        dsimp [D]; linarith [hy0_raw]
      have hy1 : y 1 = (1 - lam) * A_lo.2 + lam * A_hi.2 + α * D * v.2 := by
        dsimp [D]; linarith [hy1_raw]
      rcases le_total (lam * κ) (α * D) with hSeam | hSeam
      · left
        refine ⟨(1 - α) * D, α * D - lam * κ, lam,
          mul_nonneg h1α (le_of_lt hD), by linarith, hlam0, by dsimp [D]; ring,
          hR3Eq y ((1 - α) * D) (α * D - lam * κ) lam z_lo z_lo z_hi₁ A_lo B_lo B_hi ?_ ?_ ?_⟩
        · rw [hBlo1, hBhi1]; dsimp [D] at hy0 ⊢; linarith
        · rw [hBlo2, hBhi2]; dsimp [D] at hy1 ⊢; linarith
        · dsimp [D]; linarith [hy2]
      · right
        let u₁ : ℝ := (α * D) / κ
        have hu₁_0 : 0 ≤ u₁ := div_nonneg (mul_nonneg hα0 (le_of_lt hD)) (le_of_lt hκ)
        have hu₁_le : u₁ ≤ lam := (div_le_iff₀ hκ).mpr hSeam
        have hu₁_mul : u₁ * κ = α * D := div_mul_cancel₀ (α * D) (ne_of_gt hκ)
        refine ⟨1 - lam, u₁, lam - u₁, h1lam, hu₁_0, by linarith, by ring,
          hR3Eq y (1 - lam) u₁ (lam - u₁) z_lo z_hi₁ z_hi₁ A_lo B_hi A_hi ?_ ?_ ?_⟩
        · rw [hBhi1, hy0, ← hu₁_mul]; ring
        · rw [hBhi2, hy1, ← hu₁_mul]; ring
        · linarith [hy2]
    · rintro (⟨w₀, w₁, w₂, hw0, hw1, hw2, hsum, rfl⟩ | ⟨u₀, u₁, u₂, hu0, hu1, hu2, hsum, rfl⟩)
      · rcases hBaryCoord w₀ w₁ w₂ z_lo z_lo z_hi₁ A_lo B_lo B_hi with ⟨hc0, hc1, hc2⟩
        have hw01 : w₀ + w₁ = 1 - w₂ := by linarith
        have hy2 :
            (w₀ • liftPt2D z_lo A_lo + w₁ • liftPt2D z_lo B_lo + w₂ • liftPt2D z_hi₁ B_hi) 2 =
              (1 - w₂) * z_lo + w₂ * z_hi₁ := by
          rw [hc2]
          calc w₀ * z_lo + w₁ * z_lo + w₂ * z_hi₁
              = (w₀ + w₁) * z_lo + w₂ * z_hi₁ := by ring
            _ = (1 - w₂) * z_lo + w₂ * z_hi₁ := by rw [hw01]
        have hw2_le1 : w₂ ≤ 1 := by linarith
        have hz1 : z_lo ≤ (w₀ • liftPt2D z_lo A_lo + w₁ • liftPt2D z_lo B_lo + w₂ • liftPt2D z_hi₁ B_hi) 2 := by
          rw [hy2]; nlinarith
        have hz2 : (w₀ • liftPt2D z_lo A_lo + w₁ • liftPt2D z_lo B_lo + w₂ • liftPt2D z_hi₁ B_hi) 2 ≤ z_hi₁ := by
          rw [hy2]; nlinarith
        have hlam_eq :
            ((w₀ • liftPt2D z_lo A_lo + w₁ • liftPt2D z_lo B_lo + w₂ • liftPt2D z_hi₁ B_hi) 2 - z_lo) /
              (z_hi₁ - z_lo) = w₂ := by
          rw [hy2]; field_simp [hdz_ne]; ring
        refine ⟨hz1, hz2, ?_⟩
        dsimp only
        rw [hlam_eq, segment_eq_image]
        let D : ℝ := (1 - w₂) + w₂ * κ
        have hD : 0 < D := by dsimp [D]; rcases le_or_gt κ 1 with h1 | h1 <;> nlinarith
        let α : ℝ := (w₁ + w₂ * κ) / D
        have hα0 : 0 ≤ α := div_nonneg (by nlinarith) (le_of_lt hD)
        have hα1 : α ≤ 1 := (div_le_one hD).mpr (by dsimp [D]; linarith)
        have hαD : α * D = w₁ + w₂ * κ := div_mul_cancel₀ _ (ne_of_gt hD)
        refine ⟨α, ⟨hα0, hα1⟩, Prod.ext ?_ ?_⟩
        · rw [hc0]
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hBlo1, hBhi1]
          have halg :
              (1 - α) * ((1 - w₂) * A_lo.1 + w₂ * A_hi.1) +
                α * ((1 - w₂) * (A_lo.1 + v.1) + w₂ * (A_hi.1 + κ * v.1)) =
              (1 - w₂) * A_lo.1 + w₂ * A_hi.1 + (α * D) * v.1 := by
            dsimp [D]; ring
          rw [halg, hαD, ← hw01]
          ring
        · rw [hc1]
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hBlo2, hBhi2]
          have halg :
              (1 - α) * ((1 - w₂) * A_lo.2 + w₂ * A_hi.2) +
                α * ((1 - w₂) * (A_lo.2 + v.2) + w₂ * (A_hi.2 + κ * v.2)) =
              (1 - w₂) * A_lo.2 + w₂ * A_hi.2 + (α * D) * v.2 := by
            dsimp [D]; ring
          rw [halg, hαD, ← hw01]
          ring
      · rcases hBaryCoord u₀ u₁ u₂ z_lo z_hi₁ z_hi₁ A_lo B_hi A_hi with ⟨hc0, hc1, hc2⟩
        have hu12 : u₁ + u₂ = 1 - u₀ := by linarith
        have hy2 :
            (u₀ • liftPt2D z_lo A_lo + u₁ • liftPt2D z_hi₁ B_hi + u₂ • liftPt2D z_hi₁ A_hi) 2 =
              u₀ * z_lo + (1 - u₀) * z_hi₁ := by
          rw [hc2]
          calc u₀ * z_lo + u₁ * z_hi₁ + u₂ * z_hi₁
              = u₀ * z_lo + (u₁ + u₂) * z_hi₁ := by ring
            _ = u₀ * z_lo + (1 - u₀) * z_hi₁ := by rw [hu12]
        have hu0_le1 : u₀ ≤ 1 := by linarith
        have hz1 : z_lo ≤ (u₀ • liftPt2D z_lo A_lo + u₁ • liftPt2D z_hi₁ B_hi + u₂ • liftPt2D z_hi₁ A_hi) 2 := by
          rw [hy2]; nlinarith
        have hz2 : (u₀ • liftPt2D z_lo A_lo + u₁ • liftPt2D z_hi₁ B_hi + u₂ • liftPt2D z_hi₁ A_hi) 2 ≤ z_hi₁ := by
          rw [hy2]; nlinarith
        have hlam_eq :
            ((u₀ • liftPt2D z_lo A_lo + u₁ • liftPt2D z_hi₁ B_hi + u₂ • liftPt2D z_hi₁ A_hi) 2 - z_lo) /
              (z_hi₁ - z_lo) = 1 - u₀ := by
          rw [hy2]; field_simp [hdz_ne]; ring
        refine ⟨hz1, hz2, ?_⟩
        dsimp only
        rw [hlam_eq, segment_eq_image]
        let D : ℝ := u₀ + (1 - u₀) * κ
        have hD : 0 < D := by dsimp [D]; rcases le_or_gt κ 1 with h1 | h1 <;> nlinarith
        let α : ℝ := (u₁ * κ) / D
        have hα0 : 0 ≤ α := div_nonneg (by nlinarith) (le_of_lt hD)
        have hα1 : α ≤ 1 := (div_le_one hD).mpr (by dsimp [D]; nlinarith)
        have hαD : α * D = u₁ * κ := div_mul_cancel₀ _ (ne_of_gt hD)
        refine ⟨α, ⟨hα0, hα1⟩, Prod.ext ?_ ?_⟩
        · rw [hc0]
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hBlo1, hBhi1]
          have halg :
              (1 - α) * ((1 - (1 - u₀)) * A_lo.1 + (1 - u₀) * A_hi.1) +
                α * ((1 - (1 - u₀)) * (A_lo.1 + v.1) + (1 - u₀) * (A_hi.1 + κ * v.1)) =
              u₀ * A_lo.1 + (1 - u₀) * A_hi.1 + (α * D) * v.1 := by
            dsimp [D]; ring
          rw [halg, hαD, ← hu12]
          ring
        · rw [hc1]
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hBlo2, hBhi2]
          have halg :
              (1 - α) * ((1 - (1 - u₀)) * A_lo.2 + (1 - u₀) * A_hi.2) +
                α * ((1 - (1 - u₀)) * (A_lo.2 + v.2) + (1 - u₀) * (A_hi.2 + κ * v.2)) =
              u₀ * A_lo.2 + (1 - u₀) * A_hi.2 + (α * D) * v.2 := by
            dsimp [D]; ring
          rw [halg, hαD, ← hu12]
          ring

  have hRectDecomp : ∀ (A_lo B_lo : ℝ × ℝ),
      {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧ (y 0, y 1) ∈ segment ℝ A_lo B_lo} =
      baryHull (liftPt2D z_lo A_lo, liftPt2D z_lo B_lo, liftPt2D z_hi₁ B_lo) ∪
      baryHull (liftPt2D z_lo A_lo, liftPt2D z_hi₁ B_lo, liftPt2D z_hi₁ A_lo) := by
    intro A_lo B_lo
    have h1 := hTrapDecomp A_lo B_lo A_lo B_lo 1 one_pos (by simp)
    have hSimp : ∀ (lam : ℝ) (P : ℝ × ℝ), (1 - lam) • P + lam • P = P := by
      intro lam P; rw [← add_smul, sub_add_cancel, one_smul]
    simpa only [hSimp] using h1

  have hSweepSeg : ∀ (p_lo q_lo p_hi q_hi : ℝ × ℝ) (κ : ℝ),
      0 < κ → q_hi - p_hi = κ • (q_lo - p_lo) →
      (∀ pair ∈ vboxWall2Tris z_lo z_hi₁ p_lo q_lo p_hi q_hi
          p_lo q_lo p_lo q_lo p_lo q_lo,
        ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
          Φ_Ω (α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2) =
            α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2) →
      Φ_Ω '' {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧
        let lam := (y 2 - z_lo) / (z_hi₁ - z_lo)
        (y 0, y 1) ∈ segment ℝ ((1 - lam) • p_lo + lam • p_hi) ((1 - lam) • q_lo + lam • q_hi)} =
      {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧ (y 0, y 1) ∈ segment ℝ p_lo q_lo} := by
    intro p_lo q_lo p_hi q_hi κ hκ hPar hWall
    by_cases hLex : LexLt2D p_lo q_lo
    · have hp1 := hWall
        ((liftPt2D z_lo p_lo, liftPt2D z_lo q_lo, liftPt2D z_hi₁ q_hi),
         (liftPt2D z_lo p_lo, liftPt2D z_lo q_lo, liftPt2D z_hi₁ q_lo))
        (by simp [vboxWall2Tris, hLex])
      have hp2 := hWall
        ((liftPt2D z_lo p_lo, liftPt2D z_hi₁ q_hi, liftPt2D z_hi₁ p_hi),
         (liftPt2D z_lo p_lo, liftPt2D z_hi₁ q_lo, liftPt2D z_hi₁ p_lo))
        (by simp [vboxWall2Tris, hLex])
      rw [hTrapDecomp p_lo q_lo p_hi q_hi κ hκ hPar, Set.image_union,
        hBaryImg _ _ hp1, hBaryImg _ _ hp2, ← hRectDecomp p_lo q_lo]
    · have hp1 := hWall
        ((liftPt2D z_lo q_lo, liftPt2D z_lo p_lo, liftPt2D z_hi₁ p_hi),
         (liftPt2D z_lo q_lo, liftPt2D z_lo p_lo, liftPt2D z_hi₁ p_lo))
        (by simp [vboxWall2Tris, hLex])
      have hp2 := hWall
        ((liftPt2D z_lo q_lo, liftPt2D z_hi₁ p_hi, liftPt2D z_hi₁ q_hi),
         (liftPt2D z_lo q_lo, liftPt2D z_hi₁ p_lo, liftPt2D z_hi₁ q_lo))
        (by simp [vboxWall2Tris, hLex])
      have hPar' : p_hi - q_hi = κ • (p_lo - q_lo) := by
        rw [← neg_sub q_hi p_hi, hPar, ← smul_neg, neg_sub]
      have hSegSwap :
          {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧
            let lam := (y 2 - z_lo) / (z_hi₁ - z_lo)
            (y 0, y 1) ∈ segment ℝ ((1 - lam) • p_lo + lam • p_hi) ((1 - lam) • q_lo + lam • q_hi)} =
          {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧
            let lam := (y 2 - z_lo) / (z_hi₁ - z_lo)
            (y 0, y 1) ∈ segment ℝ ((1 - lam) • q_lo + lam • q_hi) ((1 - lam) • p_lo + lam • p_hi)} := by
        ext y; simp only [Set.mem_ofPred, segment_symm ℝ]
      rw [hSegSwap, hTrapDecomp q_lo p_lo q_hi p_hi κ hκ hPar', Set.image_union,
        hBaryImg _ _ hp1, hBaryImg _ _ hp2, ← hRectDecomp q_lo p_lo, segment_symm ℝ]

  let L := β_lo.length
  have hGetCongr : ∀ (xs : List (ℝ × ℝ)) (i j : ℕ), i = j →
      ∀ (hi : i < xs.length) (hj : j < xs.length), xs[i]'hi = xs[j]'hj := by
    intro xs i j hij hi _; cases hij; rfl

  have hLerpLen : ∀ θ : ℝ, (lerpChain2D β_lo β_hi θ).length = L := by
    intro θ; simp [lerpChain2D, List.length_zipWith, hβ_eq, L]

  have hLen_lo₁ : β_lo₁.length = L := hLerpLen θ_lo
  have hLen_hi₁ : β_hi₁.length = L := hLerpLen θ_hi

  have hLerpGet : ∀ (θ : ℝ) (m : ℕ) (hm : m < L)
      (hL : m < (lerpChain2D β_lo β_hi θ).length),
      (lerpChain2D β_lo β_hi θ)[m]'hL =
        (1 - θ) • (β_lo[m]'hm) + θ • (β_hi[m]'(by omega)) := by
    intro θ m hm hL
    simp [lerpChain2D, List.getElem_zipWith]

  let tail := annFixedTail2D R₀ y_L y_R c_k d_k ρ_d ρ_n

  have hVlo_chain : ∀ (m : ℕ) (hm : m < β_lo₁.length),
      V_lo.getD m (0, 0) = β_lo₁[m]'hm := by
    intro m hm
    have hmV : m < V_lo.length := by simp [V_lo, annMeshVerts2D]; omega
    rw [List.getD_eq_getElem V_lo (0, 0) hmV]
    exact List.getElem_append_left hm

  have hVhi_chain : ∀ (m : ℕ) (hm : m < β_hi₁.length),
      V_hi.getD m (0, 0) = β_hi₁[m]'hm := by
    intro m hm
    have hmV : m < V_hi.length := by simp [V_hi, annMeshVerts2D]; omega
    rw [List.getD_eq_getElem V_hi (0, 0) hmV]
    exact List.getElem_append_left hm

  have hVlo_tail : ∀ (j : ℕ) (hj : j < 11),
      V_lo.getD (L + j) (0, 0) = tail[j]'(by simp [tail, annFixedTail2D]; omega) := by
    intro j hj
    have hjV : L + j < V_lo.length := by
      simp [V_lo, annMeshVerts2D, annFixedTail2D, hLen_lo₁]; omega
    rw [List.getD_eq_getElem V_lo (0, 0) hjV]
    have hge : β_lo₁.length ≤ L + j := by omega
    have happ : V_lo[L + j]'hjV = tail[L + j - β_lo₁.length]'(by simp [tail, annFixedTail2D, hLen_lo₁]; omega) :=
      List.getElem_append_right hge
    rw [happ]
    exact hGetCongr tail _ _ (by omega) _ _

  have hVhi_tail : ∀ (j : ℕ) (hj : j < 11),
      V_hi.getD (L + j) (0, 0) = tail[j]'(by simp [tail, annFixedTail2D]; omega) := by
    intro j hj
    have hjV : L + j < V_hi.length := by
      simp [V_hi, annMeshVerts2D, annFixedTail2D, hLen_hi₁]; omega
    rw [List.getD_eq_getElem V_hi (0, 0) hjV]
    have hge : β_hi₁.length ≤ L + j := by omega
    have happ : V_hi[L + j]'hjV = tail[L + j - β_hi₁.length]'(by simp [tail, annFixedTail2D, hLen_hi₁]; omega) :=
      List.getElem_append_right hge
    rw [happ]
    exact hGetCongr tail _ _ (by omega) _ _

  have hConj1 : ψ_Ω '' polyChainSet2D β_hi₁ = polyChainSet2D β_lo₁ := by
    have hSegImg : ∀ (i : ℕ) (hi : i < L - 1),
        ψ_Ω '' segment ℝ (β_hi₁[i]'(by omega)) (β_hi₁[i + 1]'(by omega)) =
          segment ℝ (β_lo₁[i]'(by omega)) (β_lo₁[i + 1]'(by omega)) := by
      intro i hi
      obtain ⟨_, _, hAffSeg⟩ := h2DEdge i (i + 1) (by omega) (hEdge_chain ⟨i, hi⟩)
      rw [hVlo_chain i (by omega), hVlo_chain (i + 1) (by omega),
          hVhi_chain i (by omega), hVhi_chain (i + 1) (by omega)] at hAffSeg
      rw [segment_eq_image, segment_eq_image, ← Set.image_comp]
      exact Set.EqOn.image_eq (fun α hα => (hAffSeg α hα).1)
    have hHiSet : polyChainSet2D β_hi₁ =
        ⋃ i : Fin (L - 1), segment ℝ (β_hi₁[i.val]'(by omega)) (β_hi₁[i.val + 1]'(by omega)) := by
      ext p
      simp only [polyChainSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨⟨i, hi⟩, hp⟩; exact ⟨⟨i, by omega⟩, hp⟩
      · rintro ⟨⟨i, hi⟩, hp⟩; exact ⟨⟨i, by omega⟩, hp⟩
    have hLoSet : polyChainSet2D β_lo₁ =
        ⋃ i : Fin (L - 1), segment ℝ (β_lo₁[i.val]'(by omega)) (β_lo₁[i.val + 1]'(by omega)) := by
      ext p
      simp only [polyChainSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨⟨i, hi⟩, hp⟩; exact ⟨⟨i, by omega⟩, hp⟩
      · rintro ⟨⟨i, hi⟩, hp⟩; exact ⟨⟨i, by omega⟩, hp⟩
    rw [hHiSet, hLoSet, Set.image_iUnion]
    exact iSup_congr (fun i => hSegImg i.val i.isLt)

  have hConj2 : ∀ k : Fin 6,
      let s_rim := (vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])
      (∃ t ∈ tris_Ω_lo,
        segment ℝ s_rim.1 s_rim.2 ∈
          ({segment ℝ t.1 t.2.1, segment ℝ t.2.1 t.2.2, segment ℝ t.2.2 t.1} :
            Set (Set (ℝ × ℝ)))) ∧
      (∃ u ∈ tris_Ω_hi,
        segment ℝ s_rim.1 s_rim.2 ∈
          ({segment ℝ u.1 u.2.1, segment ℝ u.2.1 u.2.2, segment ℝ u.2.2 u.1} :
            Set (Set (ℝ × ℝ)))) ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ψ_Ω ((1 - α) • s_rim.1 + α • s_rim.2) = (1 - α) • s_rim.1 + α • s_rim.2 ∧
        ψ_Ω_inv ((1 - α) • s_rim.1 + α • s_rim.2) = (1 - α) • s_rim.1 + α • s_rim.2 := by
    intro k
    dsimp only
    let r := (annOuterRimIdx L)[k.val]'(by simp [annOuterRimIdx])
    let s_rim := (vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])
    have hr_props : r.1 ≠ r.2 ∧
        V_lo.getD r.1 (0, 0) = s_rim.1 ∧ V_lo.getD r.2 (0, 0) = s_rim.2 ∧
        V_hi.getD r.1 (0, 0) = s_rim.1 ∧ V_hi.getD r.2 (0, 0) = s_rim.2 := by
      fin_cases k <;>
        simp only [r, s_rim, annOuterRimIdx, vboxOuterRimSegs,
          List.getElem_cons_zero, List.getElem_cons_succ]
      · exact ⟨by omega,
          by simpa [tail, annFixedTail2D] using hVlo_tail 5 (by omega),
          by simpa [tail, annFixedTail2D] using hVlo_tail 6 (by omega),
          by simpa [tail, annFixedTail2D] using hVhi_tail 5 (by omega),
          by simpa [tail, annFixedTail2D] using hVhi_tail 6 (by omega)⟩
      · exact ⟨by omega,
          by simpa [tail, annFixedTail2D] using hVlo_tail 6 (by omega),
          by simpa [tail, annFixedTail2D] using hVlo_tail 7 (by omega),
          by simpa [tail, annFixedTail2D] using hVhi_tail 6 (by omega),
          by simpa [tail, annFixedTail2D] using hVhi_tail 7 (by omega)⟩
      · exact ⟨by omega,
          by simpa [tail, annFixedTail2D] using hVlo_tail 7 (by omega),
          by simpa [tail, annFixedTail2D] using hVlo_tail 8 (by omega),
          by simpa [tail, annFixedTail2D] using hVhi_tail 7 (by omega),
          by simpa [tail, annFixedTail2D] using hVhi_tail 8 (by omega)⟩
      · exact ⟨by omega,
          by simpa [tail, annFixedTail2D] using hVlo_tail 8 (by omega),
          by simpa [tail, annFixedTail2D] using hVlo_tail 9 (by omega),
          by simpa [tail, annFixedTail2D] using hVhi_tail 8 (by omega),
          by simpa [tail, annFixedTail2D] using hVhi_tail 9 (by omega)⟩
      · exact ⟨by omega,
          by simpa [tail, annFixedTail2D] using hVlo_tail 9 (by omega),
          by simpa [tail, annFixedTail2D] using hVlo_tail 10 (by omega),
          by simpa [tail, annFixedTail2D] using hVhi_tail 9 (by omega),
          by simpa [tail, annFixedTail2D] using hVhi_tail 10 (by omega)⟩
      · exact ⟨by omega,
          by simpa [tail, annFixedTail2D] using hVlo_tail 10 (by omega),
          by simpa [tail, annFixedTail2D] using hVlo_tail 5 (by omega),
          by simpa [tail, annFixedTail2D] using hVhi_tail 10 (by omega),
          by simpa [tail, annFixedTail2D] using hVhi_tail 5 (by omega)⟩
    rcases hr_props with ⟨hr_ne, hlo1, hlo2, hhi1, hhi2⟩
    have h2d := h2DEdge r.1 r.2 hr_ne (hEdge_rim k)
    dsimp only at h2d
    rwa [hlo1, hlo2, hhi1, hhi2] at h2d

  have hConj3 :
      ∀ hlo0 : 0 < β_lo₁.length, ∀ hloL : β_lo₁.length - 1 < β_lo₁.length,
      ∀ hhi0 : 0 < β_hi₁.length, ∀ hhiL : β_hi₁.length - 1 < β_hi₁.length,
      ∀ k : Fin 6,
        let s_lo := (vboxBdrySegs c_k d_k ρ_d ρ_n
          (β_lo₁[β_lo₁.length - 1]'hloL) (β_lo₁[0]'hlo0))[k.val]'(by simp [vboxBdrySegs])
        let s_hi := (vboxBdrySegs c_k d_k ρ_d ρ_n
          (β_hi₁[β_hi₁.length - 1]'hhiL) (β_hi₁[0]'hhi0))[k.val]'(by simp [vboxBdrySegs])
        (∃ t ∈ tris_Ω_lo,
          segment ℝ s_lo.1 s_lo.2 ∈
            ({segment ℝ t.1 t.2.1, segment ℝ t.2.1 t.2.2, segment ℝ t.2.2 t.1} :
              Set (Set (ℝ × ℝ)))) ∧
        (∃ u ∈ tris_Ω_hi,
          segment ℝ s_hi.1 s_hi.2 ∈
            ({segment ℝ u.1 u.2.1, segment ℝ u.2.1 u.2.2, segment ℝ u.2.2 u.1} :
              Set (Set (ℝ × ℝ)))) ∧
        (∀ α ∈ Set.Icc (0 : ℝ) 1,
          ψ_Ω ((1 - α) • s_hi.1 + α • s_hi.2) = (1 - α) • s_lo.1 + α • s_lo.2 ∧
          ψ_Ω_inv ((1 - α) • s_lo.1 + α • s_lo.2) = (1 - α) • s_hi.1 + α • s_hi.2) ∧
        (∀ pair ∈ vboxWall2Tris z_lo z_hi₁ s_lo.1 s_lo.2 s_hi.1 s_hi.2
            s_lo.1 s_lo.2 s_lo.1 s_lo.2 s_lo.1 s_lo.2,
          ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
            Φ_Ω (α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2) =
              α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2 ∧
            Φ_Ω_inv (α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2) =
              α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2) := by
    intro hlo0 hloL hhi0 hhiL k
    dsimp only
    let b := (annBdryIdx L)[k.val]'(by simp [annBdryIdx])
    let s_lo := (vboxBdrySegs c_k d_k ρ_d ρ_n
      (β_lo₁[β_lo₁.length - 1]'hloL) (β_lo₁[0]'hlo0))[k.val]'(by simp [vboxBdrySegs])
    let s_hi := (vboxBdrySegs c_k d_k ρ_d ρ_n
      (β_hi₁[β_hi₁.length - 1]'hhiL) (β_hi₁[0]'hhi0))[k.val]'(by simp [vboxBdrySegs])
    have hVlo_L : V_lo.getD (L - 1) (0, 0) = β_lo₁[β_lo₁.length - 1]'hloL := by
      rw [hVlo_chain (L - 1) (by omega)]
      exact hGetCongr β_lo₁ _ _ (by omega) _ _
    have hVhi_L : V_hi.getD (L - 1) (0, 0) = β_hi₁[β_hi₁.length - 1]'hhiL := by
      rw [hVhi_chain (L - 1) (by omega)]
      exact hGetCongr β_hi₁ _ _ (by omega) _ _
    have hb_props : b.1 ≠ b.2 ∧
        V_lo.getD b.1 (0, 0) = s_lo.1 ∧ V_lo.getD b.2 (0, 0) = s_lo.2 ∧
        V_hi.getD b.1 (0, 0) = s_hi.1 ∧ V_hi.getD b.2 (0, 0) = s_hi.2 := by
      fin_cases k <;>
        simp only [b, s_lo, s_hi, annBdryIdx, vboxBdrySegs,
          List.getElem_cons_zero, List.getElem_cons_succ]
      · exact ⟨by omega,
          by simpa [tail, annFixedTail2D] using hVlo_tail 0 (by omega),
          by simpa [tail, annFixedTail2D] using hVlo_tail 1 (by omega),
          by simpa [tail, annFixedTail2D] using hVhi_tail 0 (by omega),
          by simpa [tail, annFixedTail2D] using hVhi_tail 1 (by omega)⟩
      · exact ⟨by omega,
          by simpa [tail, annFixedTail2D] using hVlo_tail 1 (by omega),
          hVlo_chain 0 hlo0,
          by simpa [tail, annFixedTail2D] using hVhi_tail 1 (by omega),
          hVhi_chain 0 hhi0⟩
      · exact ⟨by omega,
          hVlo_chain 0 hlo0,
          by simpa [tail, annFixedTail2D] using hVlo_tail 2 (by omega),
          hVhi_chain 0 hhi0,
          by simpa [tail, annFixedTail2D] using hVhi_tail 2 (by omega)⟩
      · exact ⟨by omega,
          by simpa [tail, annFixedTail2D] using hVlo_tail 2 (by omega),
          by simpa [tail, annFixedTail2D] using hVlo_tail 3 (by omega),
          by simpa [tail, annFixedTail2D] using hVhi_tail 2 (by omega),
          by simpa [tail, annFixedTail2D] using hVhi_tail 3 (by omega)⟩
      · exact ⟨by omega,
          by simpa [tail, annFixedTail2D] using hVlo_tail 3 (by omega),
          hVlo_L,
          by simpa [tail, annFixedTail2D] using hVhi_tail 3 (by omega),
          hVhi_L⟩
      · exact ⟨by omega,
          hVlo_L,
          by simpa [tail, annFixedTail2D] using hVlo_tail 0 (by omega),
          hVhi_L,
          by simpa [tail, annFixedTail2D] using hVhi_tail 0 (by omega)⟩
    rcases hb_props with ⟨hb_ne, hlo1, hlo2, hhi1, hhi2⟩
    have h2d := h2DEdge b.1 b.2 hb_ne (hEdge_bdry k)
    have h3d := h3DWall b.1 b.2 hb_ne (hEdge_bdry k)
    dsimp only at h2d h3d
    rw [hlo1, hlo2, hhi1, hhi2] at h2d h3d
    exact ⟨h2d.1, h2d.2.1, h2d.2.2, h3d⟩

  have hConj4 :
      Φ_Ω '' {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧
        (y 0, y 1) ∈ polyChainSet2D (lerpChain2D β_lo β_hi ((y 2 - (v_k 2 - ε)) / (2 * ε)))} =
        {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧ (y 0, y 1) ∈ polyChainSet2D β_lo₁} := by
    have hε₁_pos : 0 < ε₁ := hε₁.1
    have hε₁_lt : ε₁ < ε / 4 := hε₁.2
    have hθ_lo_pos : 0 < θ_lo := div_pos (by linarith) (by linarith)
    have h1θ_lo_pos : 0 < 1 - θ_lo := by
      have hlt : θ_lo < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have hθ_hi_pos : 0 < θ_hi := div_pos (by linarith) (by linarith)
    have h1θ_hi_pos : 0 < 1 - θ_hi := by
      have hlt : θ_hi < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have hLerpZ : ∀ (z : ℝ) (m : ℕ) (hm : m < L)
        (hLz : m < (lerpChain2D β_lo β_hi ((z - (v_k 2 - ε)) / (2 * ε))).length),
        (lerpChain2D β_lo β_hi ((z - (v_k 2 - ε)) / (2 * ε)))[m]'hLz =
          let lam := (z - z_lo) / (z_hi₁ - z_lo)
          (1 - lam) • (β_lo₁[m]'(by omega)) + lam • (β_hi₁[m]'(by omega)) := by
      intro z m hm hLz
      dsimp only
      let lam := (z - z_lo) / (z_hi₁ - z_lo)
      let θ_z := (z - (v_k 2 - ε)) / (2 * ε)
      have hθz_eq : θ_z = (1 - lam) * θ_lo + lam * θ_hi := by
        dsimp [θ_z, lam, z_lo, z_hi₁, θ_lo, θ_hi]
        have h2ε : 2 * ε ≠ 0 := by linarith
        have h2ε₁ : v_k 2 + ε₁ - (v_k 2 - ε₁) ≠ 0 := by linarith
        field_simp [h2ε, h2ε₁]
        ring
      rw [hLerpGet θ_z m hm hLz,
          show β_lo₁[m]'(by omega) = (1 - θ_lo) • (β_lo[m]'hm) + θ_lo • (β_hi[m]'(by omega)) from
            hLerpGet θ_lo m hm (by rw [hLerpLen]; exact hm),
          show β_hi₁[m]'(by omega) = (1 - θ_hi) • (β_lo[m]'hm) + θ_hi • (β_hi[m]'(by omega)) from
            hLerpGet θ_hi m hm (by rw [hLerpLen]; exact hm)]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hθz_eq]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hθz_eq]; ring
    have hEdgeSweep : ∀ (i : ℕ) (hi : i < L - 1),
        Φ_Ω '' {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧
          let lam := (y 2 - z_lo) / (z_hi₁ - z_lo)
          (y 0, y 1) ∈ segment ℝ
            ((1 - lam) • (β_lo₁[i]'(by omega)) + lam • (β_hi₁[i]'(by omega)))
            ((1 - lam) • (β_lo₁[i + 1]'(by omega)) + lam • (β_hi₁[i + 1]'(by omega)))} =
        {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧
          (y 0, y 1) ∈ segment ℝ (β_lo₁[i]'(by omega)) (β_lo₁[i + 1]'(by omega))} := by
      intro i hi
      let p_lo := β_lo₁[i]'(by omega)
      let q_lo := β_lo₁[i + 1]'(by omega)
      let p_hi := β_hi₁[i]'(by omega)
      let q_hi := β_hi₁[i + 1]'(by omega)
      obtain ⟨κ, hκ, hκ_eq⟩ := hβ_par ⟨i, hi⟩ (by omega) (by omega)
      let v₀ := β_lo[i + 1]'(by omega) - β_lo[i]'(by omega)
      let c_lo := (1 - θ_lo) + θ_lo * κ
      let c_hi := (1 - θ_hi) + θ_hi * κ
      have hc_lo : 0 < c_lo := by dsimp [c_lo]; nlinarith
      have hc_hi : 0 < c_hi := by dsimp [c_hi]; nlinarith
      have hq_lo_sub : q_lo - p_lo = c_lo • v₀ := by
        have hp : p_lo = (1 - θ_lo) • (β_lo[i]'(by omega)) + θ_lo • (β_hi[i]'(by omega)) :=
          hLerpGet θ_lo i (by omega) (by rw [hLerpLen]; omega)
        have hq : q_lo = (1 - θ_lo) • (β_lo[i + 1]'(by omega)) + θ_lo • (β_hi[i + 1]'(by omega)) :=
          hLerpGet θ_lo (i + 1) (by omega) (by rw [hLerpLen]; omega)
        have hsub :
            ((1 - θ_lo) • (β_lo[i + 1]'(by omega)) + θ_lo • (β_hi[i + 1]'(by omega))) -
              ((1 - θ_lo) • (β_lo[i]'(by omega)) + θ_lo • (β_hi[i]'(by omega))) =
            (1 - θ_lo) • v₀ + θ_lo • (β_hi[i + 1]'(by omega) - β_hi[i]'(by omega)) := by
          simp only [v₀, smul_sub]; abel
        rw [hq, hp, hsub, hκ_eq, smul_smul, ← add_smul]
      have hq_hi_sub : q_hi - p_hi = c_hi • v₀ := by
        have hp : p_hi = (1 - θ_hi) • (β_lo[i]'(by omega)) + θ_hi • (β_hi[i]'(by omega)) :=
          hLerpGet θ_hi i (by omega) (by rw [hLerpLen]; omega)
        have hq : q_hi = (1 - θ_hi) • (β_lo[i + 1]'(by omega)) + θ_hi • (β_hi[i + 1]'(by omega)) :=
          hLerpGet θ_hi (i + 1) (by omega) (by rw [hLerpLen]; omega)
        have hsub :
            ((1 - θ_hi) • (β_lo[i + 1]'(by omega)) + θ_hi • (β_hi[i + 1]'(by omega))) -
              ((1 - θ_hi) • (β_lo[i]'(by omega)) + θ_hi • (β_hi[i]'(by omega))) =
            (1 - θ_hi) • v₀ + θ_hi • (β_hi[i + 1]'(by omega) - β_hi[i]'(by omega)) := by
          simp only [v₀, smul_sub]; abel
        rw [hq, hp, hsub, hκ_eq, smul_smul, ← add_smul]
      let κ_tilde := c_hi / c_lo
      have hκ_tilde_pos : 0 < κ_tilde := div_pos hc_hi hc_lo
      have hPar_i : q_hi - p_hi = κ_tilde • (q_lo - p_lo) := by
        rw [hq_lo_sub, hq_hi_sub, smul_smul, div_mul_cancel₀ _ (ne_of_gt hc_lo)]
      have hWall_i := h3DWall i (i + 1) (by omega) (hEdge_chain ⟨i, hi⟩)
      dsimp only at hWall_i
      rw [hVlo_chain i (by omega), hVlo_chain (i + 1) (by omega),
          hVhi_chain i (by omega), hVhi_chain (i + 1) (by omega)] at hWall_i
      exact hSweepSeg p_lo q_lo p_hi q_hi κ_tilde hκ_tilde_pos hPar_i
        (fun pair hpair α β γ hα hβ hγ hsum => (hWall_i pair hpair α β γ hα hβ hγ hsum).1)
    have hDomUnion :
        {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧
          (y 0, y 1) ∈ polyChainSet2D (lerpChain2D β_lo β_hi ((y 2 - (v_k 2 - ε)) / (2 * ε)))} =
        ⋃ i : Fin (L - 1),
          {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧
            let lam := (y 2 - z_lo) / (z_hi₁ - z_lo)
            (y 0, y 1) ∈ segment ℝ
              ((1 - lam) • (β_lo₁[i.val]'(by omega)) + lam • (β_hi₁[i.val]'(by omega)))
              ((1 - lam) • (β_lo₁[i.val + 1]'(by omega)) + lam • (β_hi₁[i.val + 1]'(by omega)))} := by
      ext y
      simp only [polyChainSet2D, Set.mem_ofPred, Set.mem_iUnion]
      constructor
      · rintro ⟨hz1, hz2, ⟨i, hi⟩, hseg⟩
        have hiL : i < L - 1 := by
          have hlen := hLerpLen ((y 2 - (v_k 2 - ε)) / (2 * ε))
          omega
        rw [hLerpZ (y 2) i (by omega) _, hLerpZ (y 2) (i + 1) (by omega) _] at hseg
        exact ⟨⟨i, hiL⟩, hz1, hz2, hseg⟩
      · rintro ⟨⟨i, hiL⟩, hz1, hz2, hseg⟩
        have hi' : i < (lerpChain2D β_lo β_hi ((y 2 - (v_k 2 - ε)) / (2 * ε))).length - 1 := by
          rw [hLerpLen]; exact hiL
        refine ⟨hz1, hz2, ⟨i, hi'⟩, ?_⟩
        rw [hLerpZ (y 2) i (by omega) _, hLerpZ (y 2) (i + 1) (by omega) _]
        exact hseg
    have hTgtUnion :
        {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧ (y 0, y 1) ∈ polyChainSet2D β_lo₁} =
        ⋃ i : Fin (L - 1),
          {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧
            (y 0, y 1) ∈ segment ℝ (β_lo₁[i.val]'(by omega)) (β_lo₁[i.val + 1]'(by omega))} := by
      ext y
      simp only [polyChainSet2D, Set.mem_ofPred, Set.mem_iUnion]
      constructor
      · rintro ⟨hz1, hz2, ⟨i, hi⟩, hseg⟩
        exact ⟨⟨i, by omega⟩, hz1, hz2, hseg⟩
      · rintro ⟨⟨i, hiL⟩, hz1, hz2, hseg⟩
        exact ⟨hz1, hz2, ⟨i, by omega⟩, hseg⟩
    rw [hDomUnion, hTgtUnion, Set.image_iUnion]
    exact iSup_congr (fun i => hEdgeSweep i.val i.isLt)

  exact ⟨hConj1, hConj2, hConj3, hConj4⟩


theorem annular_complement_small_eps_prism_layer : RelPolyHomeo2DSpec →
    ∀ (R₀ ε : ℝ) (v_k : R3) (d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ) (β_lo β_hi : List (ℝ × ℝ)),
      2 < R₀ →
      0 < ε →
      d_k.1 ^ 2 + d_k.2 ^ 2 = 1 →
      0 < ρ_d →
      0 < ρ_n →
      (∀ p ∈ rotRect2D (v_k 0, v_k 1) d_k (-d_k.2, d_k.1) ρ_d ρ_n,
        |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) →
      3 ≤ β_lo.length →
      β_lo.length = β_hi.length →
      (∀ i : Fin (β_lo.length - 1),
        ∀ hi0 : i.val < β_hi.length, ∀ hi1 : i.val + 1 < β_hi.length,
        ∃ κ : ℝ, 0 < κ ∧
          (β_hi[i.val + 1]'hi1 - β_hi[i.val]'hi0) =
            κ • (β_lo[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) -
                 β_lo[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))) →
      (∀ hblo0 : 0 < β_lo.length, ∀ hbloL : β_lo.length - 1 < β_lo.length,
       ∀ hbhi0 : 0 < β_hi.length, ∀ hbhiL : β_hi.length - 1 < β_hi.length,
        let c_k := (v_k 0, v_k 1)
        let n_k := (-d_k.2, d_k.1)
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
          ((β_hi[β_hi.length - 1]'hbhiL).2 - c_k.2) * n_k.2| < ρ_n) →
      (∀ θ ∈ Set.Icc (0 : ℝ) 1,
        ∀ hblo0 : 0 < β_lo.length, ∀ hbloL : β_lo.length - 1 < β_lo.length,
        ∀ hbhi0 : 0 < β_hi.length, ∀ hbhiL : β_hi.length - 1 < β_hi.length,
        let β_θ := lerpChain2D β_lo β_hi θ
        let aR_θ := (1 - θ) • (β_lo[0]'hblo0) + θ • (β_hi[0]'hbhi0)
        let aL_θ := (1 - θ) • (β_lo[β_lo.length - 1]'hbloL) + θ • (β_hi[β_hi.length - 1]'hbhiL)
        IsSimplePoly2D β_θ ∧
        (∀ p ∈ polyChainSet2D β_θ \ {aR_θ, aL_θ},
          |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 ∧
          p ∉ rotRect2D (v_k 0, v_k 1) d_k (-d_k.2, d_k.1) ρ_d ρ_n)) →
      ∃ (ε₁ y_L y_R : ℝ)
        (tris_Ω_lo tris_Ω_hi : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (ψ_Ω ψ_Ω_inv : ℝ × ℝ → ℝ × ℝ)
        (L_Ω_mid : List (Tet3 × Tet3))
        (Φ_Ω Φ_Ω_inv : R3 → R3),
        ε₁ ∈ Set.Ioo (0 : ℝ) (ε / 4) ∧
        |y_L| < R₀ / 2 ∧
        |y_R| < R₀ / 2 ∧
        let c_k := (v_k 0, v_k 1)
        let n_k := (-d_k.2, d_k.1)
        let B_k_open := openRotRect2D c_k d_k n_k ρ_d ρ_n
        let Ω_k := closedSquare2 R₀ \ B_k_open
        let z_lo := v_k 2 - ε₁
        let z_hi₁ := v_k 2 + ε₁
        let θ_lo := (ε - ε₁) / (2 * ε)
        let θ_hi := (ε + ε₁) / (2 * ε)
        let β_lo₁ := lerpChain2D β_lo β_hi θ_lo
        let β_hi₁ := lerpChain2D β_lo β_hi θ_hi
        IsPairedTri2D Ω_k tris_Ω_hi tris_Ω_lo ψ_Ω ψ_Ω_inv ∧
        ψ_Ω '' polyChainSet2D β_hi₁ = polyChainSet2D β_lo₁ ∧
        (∀ k : Fin 6,
          let s_rim := (vboxOuterRimSegs R₀ y_L y_R)[k.val]'(by simp [vboxOuterRimSegs])
          (∃ t ∈ tris_Ω_lo,
            segment ℝ s_rim.1 s_rim.2 ∈
              ({segment ℝ t.1 t.2.1, segment ℝ t.2.1 t.2.2, segment ℝ t.2.2 t.1} :
                Set (Set (ℝ × ℝ)))) ∧
          (∃ u ∈ tris_Ω_hi,
            segment ℝ s_rim.1 s_rim.2 ∈
              ({segment ℝ u.1 u.2.1, segment ℝ u.2.1 u.2.2, segment ℝ u.2.2 u.1} :
                Set (Set (ℝ × ℝ)))) ∧
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            ψ_Ω ((1 - α) • s_rim.1 + α • s_rim.2) = (1 - α) • s_rim.1 + α • s_rim.2 ∧
            ψ_Ω_inv ((1 - α) • s_rim.1 + α • s_rim.2) = (1 - α) • s_rim.1 + α • s_rim.2) ∧
        (∀ hlo0 : 0 < β_lo₁.length, ∀ hloL : β_lo₁.length - 1 < β_lo₁.length,
         ∀ hhi0 : 0 < β_hi₁.length, ∀ hhiL : β_hi₁.length - 1 < β_hi₁.length,
         ∀ k : Fin 6,
          let s_lo := (vboxBdrySegs c_k d_k ρ_d ρ_n
            (β_lo₁[β_lo₁.length - 1]'hloL) (β_lo₁[0]'hlo0))[k.val]'(by simp [vboxBdrySegs])
          let s_hi := (vboxBdrySegs c_k d_k ρ_d ρ_n
            (β_hi₁[β_hi₁.length - 1]'hhiL) (β_hi₁[0]'hhi0))[k.val]'(by simp [vboxBdrySegs])
          (∃ t ∈ tris_Ω_lo,
            segment ℝ s_lo.1 s_lo.2 ∈
              ({segment ℝ t.1 t.2.1, segment ℝ t.2.1 t.2.2, segment ℝ t.2.2 t.1} :
                Set (Set (ℝ × ℝ)))) ∧
          (∃ u ∈ tris_Ω_hi,
            segment ℝ s_hi.1 s_hi.2 ∈
              ({segment ℝ u.1 u.2.1, segment ℝ u.2.1 u.2.2, segment ℝ u.2.2 u.1} :
                Set (Set (ℝ × ℝ)))) ∧
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            ψ_Ω ((1 - α) • s_hi.1 + α • s_hi.2) = (1 - α) • s_lo.1 + α • s_lo.2 ∧
            ψ_Ω_inv ((1 - α) • s_lo.1 + α • s_lo.2) = (1 - α) • s_hi.1 + α • s_hi.2) ∧
          (∀ pair ∈ vboxWall2Tris z_lo z_hi₁ s_lo.1 s_lo.2 s_hi.1 s_hi.2
              s_lo.1 s_lo.2 s_lo.1 s_lo.2 s_lo.1 s_lo.2,
            ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
              Φ_Ω (α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2) =
                α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2 ∧
              Φ_Ω_inv (α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2) =
                α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2)) ∧
        L_Ω_mid ≠ [] ∧
        (∀ p ∈ L_Ω_mid, 0 < tetDet p.1 ∧ 0 < tetDet p.2) ∧
        IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ Ω_k ∧ z_lo ≤ x 2 ∧ x 2 ≤ z_hi₁}
          (L_Ω_mid.map (fun p => tetCell p.1)) ∧
        IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ Ω_k ∧ z_lo ≤ x 2 ∧ x 2 ≤ z_hi₁}
          (L_Ω_mid.map (fun p => tetCell p.2)) ∧
        (∀ p ∈ L_Ω_mid, ∀ x ∈ polyCellSet (tetCell p.1), tetAffineMap p.1 p.2 x = Φ_Ω x) ∧
        (∀ p ∈ L_Ω_mid, ∀ y ∈ polyCellSet (tetCell p.2), tetAffineMap p.2 p.1 y = Φ_Ω_inv y) ∧
        (∀ p ∈ Ω_k,
          Φ_Ω (liftPt2D z_lo p) = liftPt2D z_lo p ∧
          Φ_Ω_inv (liftPt2D z_lo p) = liftPt2D z_lo p ∧
          Φ_Ω (liftPt2D z_hi₁ p) = liftPt2D z_hi₁ (ψ_Ω p) ∧
          Φ_Ω_inv (liftPt2D z_hi₁ p) = liftPt2D z_hi₁ (ψ_Ω_inv p)) ∧
        (∀ x : R3, (x 0, x 1) ∈ Ω_k → z_lo ≤ x 2 → x 2 ≤ z_hi₁ →
          max (|x 0|) (|x 1|) = R₀ → Φ_Ω x = x ∧ Φ_Ω_inv x = x) ∧
        Φ_Ω '' {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧
          (y 0, y 1) ∈ polyChainSet2D (lerpChain2D β_lo β_hi ((y 2 - (v_k 2 - ε)) / (2 * ε)))} =
          {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧ (y 0, y 1) ∈ polyChainSet2D β_lo₁} :=
by
  intro hPoly2D R₀ ε v_k d_k ρ_d ρ_n β_lo β_hi
    hR₀ hε hdk hρd hρn hBk_in hβ_len hβ_eq hβ_par hβ_ends hβ_flow
  have hLerpLen : ∀ θ : ℝ, (lerpChain2D β_lo β_hi θ).length = β_lo.length := by
    intro θ
    simp [lerpChain2D, List.length_zipWith, hβ_eq]
  have hblo0 : 0 < β_lo.length := by omega
  have hbloL : β_lo.length - 1 < β_lo.length := by omega
  have hbhi0 : 0 < β_hi.length := by omega
  have hbhiL : β_hi.length - 1 < β_hi.length := by omega
  let c_k : ℝ × ℝ := (v_k 0, v_k 1)
  let n_k : ℝ × ℝ := (-d_k.2, d_k.1)
  let β_half : List (ℝ × ℝ) := lerpChain2D β_lo β_hi (1 / 2)
  have hβ_half_len_eq : β_half.length = β_lo.length := hLerpLen (1 / 2)
  have hβ_half_len3 : 3 ≤ β_half.length := by
    rw [hβ_half_len_eq]
    exact hβ_len
  have hHalfMem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hFlowHalf := hβ_flow (1 / 2) hHalfMem hblo0 hbloL hbhi0 hbhiL
  rcases hβ_ends hblo0 hbloL hbhi0 hbhiL with
    ⟨hu_lo0, hv_lo0, hu_hi0, hv_hi0, hu_loL, hv_loL, hu_hiL, hv_hiL⟩
  have hGetCongr : ∀ (xs : List (ℝ × ℝ)) (i j : ℕ), i = j →
      ∀ (hi : i < xs.length) (hj : j < xs.length), xs[i]'hi = xs[j]'hj := by
    intro xs i j hij hi _
    cases hij
    rfl
  have hHalfProps :
      ∀ h0 : 0 < β_half.length, ∀ hL : β_half.length - 1 < β_half.length,
        let n_k' := (-d_k.2, d_k.1)
        let aR := β_half[0]'h0
        let aL := β_half[β_half.length - 1]'hL
        ((aR.1 - c_k.1) * d_k.1 + (aR.2 - c_k.2) * d_k.2 = ρ_d ∧
          |(aR.1 - c_k.1) * n_k'.1 + (aR.2 - c_k.2) * n_k'.2| < ρ_n) ∧
        ((aL.1 - c_k.1) * d_k.1 + (aL.2 - c_k.2) * d_k.2 = -ρ_d ∧
          |(aL.1 - c_k.1) * n_k'.1 + (aL.2 - c_k.2) * n_k'.2| < ρ_n) ∧
        (∀ p ∈ polyChainSet2D β_half \ {aR, aL},
          |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 ∧ p ∉ rotRect2D c_k d_k n_k' ρ_d ρ_n) := by
    intro h0 hL
    have haR_eq :
        β_half[0]'h0 =
          (1 - (1 / 2 : ℝ)) • (β_lo[0]'hblo0) + (1 / 2 : ℝ) • (β_hi[0]'hbhi0) := by
      simp [β_half, lerpChain2D, List.getElem_zipWith]
    have haL_eq :
        β_half[β_half.length - 1]'hL =
          (1 - (1 / 2 : ℝ)) • (β_lo[β_lo.length - 1]'hbloL) +
          (1 / 2 : ℝ) • (β_hi[β_hi.length - 1]'hbhiL) := by
      have hidx_lo : β_half.length - 1 = β_lo.length - 1 := by rw [hβ_half_len_eq]
      have hidx_hi : β_half.length - 1 = β_hi.length - 1 := by rw [hβ_half_len_eq, hβ_eq]
      have hlo_lt : β_half.length - 1 < β_lo.length := by omega
      have hhi_lt : β_half.length - 1 < β_hi.length := by omega
      have hget :
          β_half[β_half.length - 1]'hL =
            (1 - (1 / 2 : ℝ)) • (β_lo[β_half.length - 1]'hlo_lt) +
            (1 / 2 : ℝ) • (β_hi[β_half.length - 1]'hhi_lt) := by
        simp [β_half, lerpChain2D, List.getElem_zipWith]
      have hlo_eq : β_lo[β_half.length - 1]'hlo_lt = β_lo[β_lo.length - 1]'hbloL :=
        hGetCongr β_lo _ _ hidx_lo hlo_lt hbloL
      have hhi_eq : β_hi[β_half.length - 1]'hhi_lt = β_hi[β_hi.length - 1]'hbhiL :=
        hGetCongr β_hi _ _ hidx_hi hhi_lt hbhiL
      rw [hget, hlo_eq, hhi_eq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · have hlin :
          ((β_half[0]'h0).1 - c_k.1) * d_k.1 + ((β_half[0]'h0).2 - c_k.2) * d_k.2 =
            (1 / 2 : ℝ) * (((β_lo[0]'hblo0).1 - c_k.1) * d_k.1 +
                           ((β_lo[0]'hblo0).2 - c_k.2) * d_k.2) +
            (1 / 2 : ℝ) * (((β_hi[0]'hbhi0).1 - c_k.1) * d_k.1 +
                           ((β_hi[0]'hbhi0).2 - c_k.2) * d_k.2) := by
        simp only [haR_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hlin, hu_lo0, hu_hi0]
      ring
    · have hlin :
          ((β_half[0]'h0).1 - c_k.1) * (-d_k.2) + ((β_half[0]'h0).2 - c_k.2) * d_k.1 =
            (1 / 2 : ℝ) * (((β_lo[0]'hblo0).1 - c_k.1) * (-d_k.2) +
                           ((β_lo[0]'hblo0).2 - c_k.2) * d_k.1) +
            (1 / 2 : ℝ) * (((β_hi[0]'hbhi0).1 - c_k.1) * (-d_k.2) +
                           ((β_hi[0]'hbhi0).2 - c_k.2) * d_k.1) := by
        simp only [haR_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hlin]
      have htri := abs_add_le
        ((1 / 2 : ℝ) * (((β_lo[0]'hblo0).1 - c_k.1) * (-d_k.2) +
                        ((β_lo[0]'hblo0).2 - c_k.2) * d_k.1))
        ((1 / 2 : ℝ) * (((β_hi[0]'hbhi0).1 - c_k.1) * (-d_k.2) +
                        ((β_hi[0]'hbhi0).2 - c_k.2) * d_k.1))
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
      linarith [hv_lo0, hv_hi0]
    · have hlin :
          ((β_half[β_half.length - 1]'hL).1 - c_k.1) * d_k.1 +
            ((β_half[β_half.length - 1]'hL).2 - c_k.2) * d_k.2 =
            (1 / 2 : ℝ) * (((β_lo[β_lo.length - 1]'hbloL).1 - c_k.1) * d_k.1 +
                           ((β_lo[β_lo.length - 1]'hbloL).2 - c_k.2) * d_k.2) +
            (1 / 2 : ℝ) * (((β_hi[β_hi.length - 1]'hbhiL).1 - c_k.1) * d_k.1 +
                           ((β_hi[β_hi.length - 1]'hbhiL).2 - c_k.2) * d_k.2) := by
        simp only [haL_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hlin, hu_loL, hu_hiL]
      ring
    · have hlin :
          ((β_half[β_half.length - 1]'hL).1 - c_k.1) * (-d_k.2) +
            ((β_half[β_half.length - 1]'hL).2 - c_k.2) * d_k.1 =
            (1 / 2 : ℝ) * (((β_lo[β_lo.length - 1]'hbloL).1 - c_k.1) * (-d_k.2) +
                           ((β_lo[β_lo.length - 1]'hbloL).2 - c_k.2) * d_k.1) +
            (1 / 2 : ℝ) * (((β_hi[β_hi.length - 1]'hbhiL).1 - c_k.1) * (-d_k.2) +
                           ((β_hi[β_hi.length - 1]'hbhiL).2 - c_k.2) * d_k.1) := by
        simp only [haL_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hlin]
      have htri := abs_add_le
        ((1 / 2 : ℝ) * (((β_lo[β_lo.length - 1]'hbloL).1 - c_k.1) * (-d_k.2) +
                        ((β_lo[β_lo.length - 1]'hbloL).2 - c_k.2) * d_k.1))
        ((1 / 2 : ℝ) * (((β_hi[β_hi.length - 1]'hbhiL).1 - c_k.1) * (-d_k.2) +
                        ((β_hi[β_hi.length - 1]'hbhiL).2 - c_k.2) * d_k.1))
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
      linarith [hv_loL, hv_hiL]
    · intro p hp
      rw [haR_eq, haL_eq] at hp
      exact hFlowHalf.2 p hp
  obtain ⟨y_L, y_R, idxTris_Ω, hMesh⟩ :=
    annular_complement_static_2d_mesh w_ray_engine_and_triangle hPoly2D
      R₀ c_k d_k ρ_d ρ_n β_half hR₀ hdk hρd hρn hBk_in hβ_half_len3 hFlowHalf.1 hHalfProps
  rcases hMesh with
    ⟨hy_L, hy_R, hNodup_Vhalf, hΩ_ne, hIdx_full, hPw_full,
     hCov_Ω, hCov_fan, hCov_full, hConf_full, hEdge_chain, hEdge_rim, hEdge_bdry⟩
  have hMesh' : IsIndexedAnnularMesh2D R₀ y_L y_R c_k d_k ρ_d ρ_n β_half idxTris_Ω :=
    ⟨hy_L, hy_R, hNodup_Vhalf, hΩ_ne, hIdx_full, hPw_full,
     hCov_Ω, hCov_fan, hCov_full, hConf_full, hEdge_chain, hEdge_rim, hEdge_bdry⟩
  obtain ⟨hTetCramer, hLexKfDet, hStaticPart⟩ := tet3_cramer_and_lex_kf_prism_props
  obtain ⟨ε₁, ψ_Ω, ψ_Ω_inv, Φ_Ω, Φ_Ω_inv,
      hε₁, hNodup_Vlo, hPair, hL_ne, hL_det, hPart1, hPart2,
      hAff1, hAff2, hSlices, hOuterFix⟩ :=
    perturbed_square_kf_banach_homeo hTetCramer hLexKfDet hStaticPart
      R₀ ε y_L y_R v_k d_k ρ_d ρ_n β_lo β_hi idxTris_Ω
      hR₀ hε hdk hρd hρn hBk_in hβ_len hβ_eq hβ_ends hβ_flow hMesh'
  let z_lo : ℝ := v_k 2 - ε₁
  let z_hi₁ : ℝ := v_k 2 + ε₁
  let θ_lo : ℝ := (ε - ε₁) / (2 * ε)
  let θ_hi : ℝ := (ε + ε₁) / (2 * ε)
  let β_lo₁ : List (ℝ × ℝ) := lerpChain2D β_lo β_hi θ_lo
  let β_hi₁ : List (ℝ × ℝ) := lerpChain2D β_lo β_hi θ_hi
  let V_lo : List (ℝ × ℝ) := annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n β_lo₁
  let V_hi : List (ℝ × ℝ) := annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n β_hi₁
  let tris_Ω_lo : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := idxTris_Ω.map (annEvalIdxTri V_lo)
  let tris_Ω_hi : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := idxTris_Ω.map (annEvalIdxTri V_hi)
  let L_Ω_mid : List (Tet3 × Tet3) :=
    idxTris_Ω.flatMap (fun e => annLexKfPrismPairs V_lo V_hi e z_lo z_hi₁)
  have hV_len_eq :
      (annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n β_half).length = V_lo.length := by
    simp [V_lo, annMeshVerts2D, β_lo₁, hLerpLen, hβ_half_len_eq]
  have hIdx_Vlo : ∀ e ∈ idxTris_Ω,
      e.1 < V_lo.length ∧ e.2.1 < V_lo.length ∧ e.2.2 < V_lo.length := by
    intro e he
    have hmem : e ∈ annFanIdxTris β_half.length ++ idxTris_Ω := List.mem_append_right _ he
    rcases hIdx_full e hmem with ⟨h1, h2, h3, _⟩
    rw [hV_len_eq] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hEdge_chain' : ∀ i : Fin (β_lo.length - 1), ∃ e ∈ idxTris_Ω,
      ({i.val, i.val + 1} : Set ℕ) ⊆ ({e.1, e.2.1, e.2.2} : Set ℕ) := by
    intro i
    exact hEdge_chain ⟨i.val, by rw [hβ_half_len_eq]; exact i.isLt⟩
  have hEdge_rim' : ∀ k : Fin 6,
      let r := (annOuterRimIdx β_lo.length)[k.val]'(by simp [annOuterRimIdx])
      ∃ e ∈ idxTris_Ω, ({r.1, r.2} : Set ℕ) ⊆ ({e.1, e.2.1, e.2.2} : Set ℕ) := by
    simpa only [hβ_half_len_eq] using hEdge_rim
  have hEdge_bdry' : ∀ k : Fin 6,
      let b := (annBdryIdx β_lo.length)[k.val]'(by simp [annBdryIdx])
      ∃ e ∈ idxTris_Ω, ({b.1, b.2} : Set ℕ) ⊆ ({e.1, e.2.1, e.2.2} : Set ℕ) := by
    simpa only [hβ_half_len_eq] using hEdge_bdry
  obtain ⟨hChainImg, hRimSegs, hBdrySegs, hSweep3D⟩ :=
    parallel_chain_wall_and_trapezoid_sweep
      (fun T S hT hS => ⟨(hTetCramer T S hT hS).1, (hTetCramer T S hT hS).2.2.2.2⟩)
      R₀ ε ε₁ y_L y_R v_k d_k ρ_d ρ_n β_lo β_hi idxTris_Ω
      ψ_Ω ψ_Ω_inv Φ_Ω Φ_Ω_inv
      hε hε₁ hβ_len hβ_eq hβ_par
      hNodup_Vlo hIdx_Vlo hEdge_chain' hEdge_rim' hEdge_bdry'
      hPair hL_det hAff1 hAff2
  exact ⟨ε₁, y_L, y_R, tris_Ω_lo, tris_Ω_hi, ψ_Ω, ψ_Ω_inv, L_Ω_mid, Φ_Ω, Φ_Ω_inv,
    hε₁, hy_L, hy_R, hPair, hChainImg, hRimSegs, hBdrySegs,
    hL_ne, hL_det, hPart1, hPart2, hAff1, hAff2, hSlices, hOuterFix, hSweep3D⟩


theorem paired_tri_square_paste_and_bdry_2d : ∀ (R₀ : ℝ) (c_k d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ)
      (aL_lo aR_lo aL_hi aR_hi : ℝ × ℝ)
      (dom_B_lo tgt_B_lo dom_B_hi tgt_B_hi tris_Ω_lo tris_Ω_hi :
        List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (hk_inv hk gk_plus gk_plus_inv ψ_Ω ψ_Ω_inv : ℝ × ℝ → ℝ × ℝ),
      2 < R₀ →
      d_k.1 ^ 2 + d_k.2 ^ 2 = 1 →
      0 < ρ_d →
      0 < ρ_n →
      (∀ p ∈ rotRect2D c_k d_k (-d_k.2, d_k.1) ρ_d ρ_n,
        |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) →
      let n_k := (-d_k.2, d_k.1)
      let B_k := rotRect2D c_k d_k n_k ρ_d ρ_n
      let B_k_open := openRotRect2D c_k d_k n_k ρ_d ρ_n
      let Ω_k := closedSquare2 R₀ \ B_k_open
      ((aL_lo.1 - c_k.1) * d_k.1 + (aL_lo.2 - c_k.2) * d_k.2 = -ρ_d ∧
        |(aL_lo.1 - c_k.1) * n_k.1 + (aL_lo.2 - c_k.2) * n_k.2| < ρ_n) →
      ((aR_lo.1 - c_k.1) * d_k.1 + (aR_lo.2 - c_k.2) * d_k.2 = ρ_d ∧
        |(aR_lo.1 - c_k.1) * n_k.1 + (aR_lo.2 - c_k.2) * n_k.2| < ρ_n) →
      ((aL_hi.1 - c_k.1) * d_k.1 + (aL_hi.2 - c_k.2) * d_k.2 = -ρ_d ∧
        |(aL_hi.1 - c_k.1) * n_k.1 + (aL_hi.2 - c_k.2) * n_k.2| < ρ_n) →
      ((aR_hi.1 - c_k.1) * d_k.1 + (aR_hi.2 - c_k.2) * d_k.2 = ρ_d ∧
        |(aR_hi.1 - c_k.1) * n_k.1 + (aR_hi.2 - c_k.2) * n_k.2| < ρ_n) →
      IsPairedTri2D B_k dom_B_lo tgt_B_lo hk_inv hk →
      IsPairedTri2D B_k dom_B_hi tgt_B_hi gk_plus gk_plus_inv →
      IsPairedTri2D Ω_k tris_Ω_hi tris_Ω_lo ψ_Ω ψ_Ω_inv →
      (∀ k : Fin 6,
        let s_lo := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_lo aR_lo)[k.val]'(by simp [vboxBdrySegs])
        let s_hi := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_hi aR_hi)[k.val]'(by simp [vboxBdrySegs])
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          hk_inv ((1 - α) • s_lo.1 + α • s_lo.2) = (1 - α) • s_lo.1 + α • s_lo.2 ∧
          hk ((1 - α) • s_lo.1 + α • s_lo.2) = (1 - α) • s_lo.1 + α • s_lo.2 ∧
          gk_plus ((1 - α) • s_hi.1 + α • s_hi.2) = (1 - α) • s_lo.1 + α • s_lo.2 ∧
          gk_plus_inv ((1 - α) • s_lo.1 + α • s_lo.2) = (1 - α) • s_hi.1 + α • s_hi.2 ∧
          ψ_Ω ((1 - α) • s_hi.1 + α • s_hi.2) = (1 - α) • s_lo.1 + α • s_lo.2 ∧
          ψ_Ω_inv ((1 - α) • s_lo.1 + α • s_lo.2) = (1 - α) • s_hi.1 + α • s_hi.2) →
      (B_k \ B_k_open = ⋃ k : Fin 6,
        let s_lo := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_lo aR_lo)[k.val]'(by simp [vboxBdrySegs])
        segment ℝ s_lo.1 s_lo.2) ∧
      (B_k \ B_k_open = ⋃ k : Fin 6,
        let s_hi := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_hi aR_hi)[k.val]'(by simp [vboxBdrySegs])
        segment ℝ s_hi.1 s_hi.2) ∧
      ∃ (ψ₁ ψ₁_inv hk_ext hk_ext_inv : ℝ × ℝ → ℝ × ℝ),
        IsPairedTri2D (closedSquare2 R₀) (dom_B_hi ++ tris_Ω_hi) (tgt_B_hi ++ tris_Ω_lo)
          ψ₁ ψ₁_inv ∧
        IsPairedTri2D (closedSquare2 R₀) (tgt_B_lo ++ tris_Ω_lo) (dom_B_lo ++ tris_Ω_lo)
          hk_ext hk_ext_inv ∧
        (∀ p ∈ B_k,
          ψ₁ p = gk_plus p ∧ ψ₁_inv p = gk_plus_inv p ∧
          hk_ext p = hk p ∧ hk_ext_inv p = hk_inv p) ∧
        (∀ p ∈ Ω_k,
          ψ₁ p = ψ_Ω p ∧ ψ₁_inv p = ψ_Ω_inv p ∧
          hk_ext p = p ∧ hk_ext_inv p = p) :=
by
  classical
  intro R₀ c_k d_k ρ_d ρ_n aL_lo aR_lo aL_hi aR_hi
    dom_B_lo tgt_B_lo dom_B_hi tgt_B_hi tris_Ω_lo tris_Ω_hi
    hk_inv hk gk_plus gk_plus_inv ψ_Ω ψ_Ω_inv
    hR₀ hdk hρd hρn hBk_in
    n_k B_k B_k_open Ω_k
    haL_lo haR_lo haL_hi haR_hi
    hPaired_Blo hPaired_Bhi hPaired_Ω hWall

  
  let u : ℝ × ℝ → ℝ := fun p => (p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2
  let v : ℝ × ℝ → ℝ := fun p => (p.1 - c_k.1) * (-d_k.2) + (p.2 - c_k.2) * d_k.1
  have hRec : ∀ p : ℝ × ℝ, vboxPtDN c_k d_k (u p) (v p) = p := by
    intro p
    ext <;> dsimp only [vboxPtDN, u, v]
    · linear_combination (p.1 - c_k.1) * hdk
    · linear_combination (p.2 - c_k.2) * hdk
  have hEvalU : ∀ u₀ v₀ : ℝ, u (vboxPtDN c_k d_k u₀ v₀) = u₀ := by
    intro u₀ v₀
    dsimp only [vboxPtDN, u]
    linear_combination u₀ * hdk
  have hEvalV : ∀ u₀ v₀ : ℝ, v (vboxPtDN c_k d_k u₀ v₀) = v₀ := by
    intro u₀ v₀
    dsimp only [vboxPtDN, v]
    linear_combination v₀ * hdk
  have hLerpPt : ∀ u₁ v₁ u₂ v₂ α : ℝ,
      (1 - α) • vboxPtDN c_k d_k u₁ v₁ + α • vboxPtDN c_k d_k u₂ v₂ =
        vboxPtDN c_k d_k ((1 - α) * u₁ + α * u₂) ((1 - α) * v₁ + α * v₂) := by
    intro u₁ v₁ u₂ v₂ α
    ext <;> simp [vboxPtDN] <;> ring
  have hPtBdry : ∀ u₀ v₀ : ℝ,
      |u₀| ≤ ρ_d → |v₀| ≤ ρ_n → (|u₀| = ρ_d ∨ |v₀| = ρ_n) →
      vboxPtDN c_k d_k u₀ v₀ ∈ B_k \ B_k_open := by
    intro u₀ v₀ hu₀ hv₀ hEq
    have h1 : u (vboxPtDN c_k d_k u₀ v₀) = u₀ := hEvalU u₀ v₀
    have h2 : v (vboxPtDN c_k d_k u₀ v₀) = v₀ := hEvalV u₀ v₀
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change |u (vboxPtDN c_k d_k u₀ v₀)| ≤ ρ_d; rwa [h1]
    · change |v (vboxPtDN c_k d_k u₀ v₀)| ≤ ρ_n; rwa [h2]
    · intro hOpen
      have ho1 : |u (vboxPtDN c_k d_k u₀ v₀)| < ρ_d := hOpen.1
      have ho2 : |v (vboxPtDN c_k d_k u₀ v₀)| < ρ_n := hOpen.2
      rw [h1] at ho1
      rw [h2] at ho2
      rcases hEq with hEqU | hEqV <;> linarith

  have hBdrySegs : ∀ (aL aR : ℝ × ℝ),
      (u aL = -ρ_d ∧ |v aL| < ρ_n) →
      (u aR = ρ_d ∧ |v aR| < ρ_n) →
      B_k \ B_k_open = ⋃ k : Fin 6,
        let s := (vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[k.val]'(by simp [vboxBdrySegs])
        segment ℝ s.1 s.2 := by
    intro aL aR haL haR
    let vL : ℝ := v aL
    let vR : ℝ := v aR
    have hvL_bounds : -ρ_n < vL ∧ vL < ρ_n := abs_lt.mp haL.2
    have hvR_bounds : -ρ_n < vR ∧ vR < ρ_n := abs_lt.mp haR.2
    have haL_pt : aL = vboxPtDN c_k d_k (-ρ_d) vL := by
      dsimp only [vL]; rw [← haL.1]; exact (hRec aL).symm
    have haR_pt : aR = vboxPtDN c_k d_k ρ_d vR := by
      dsimp only [vR]; rw [← haR.1]; exact (hRec aR).symm
    have hSeg0 : (vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[0]'(by simp [vboxBdrySegs]) =
        (vboxPtDN c_k d_k (-ρ_d) (-ρ_n), vboxPtDN c_k d_k ρ_d (-ρ_n)) := rfl
    have hSeg1 : (vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[1]'(by simp [vboxBdrySegs]) =
        (vboxPtDN c_k d_k ρ_d (-ρ_n), vboxPtDN c_k d_k ρ_d vR) :=
      Prod.ext rfl haR_pt
    have hSeg2 : (vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[2]'(by simp [vboxBdrySegs]) =
        (vboxPtDN c_k d_k ρ_d vR, vboxPtDN c_k d_k ρ_d ρ_n) :=
      Prod.ext haR_pt rfl
    have hSeg3 : (vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[3]'(by simp [vboxBdrySegs]) =
        (vboxPtDN c_k d_k ρ_d ρ_n, vboxPtDN c_k d_k (-ρ_d) ρ_n) := rfl
    have hSeg4 : (vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[4]'(by simp [vboxBdrySegs]) =
        (vboxPtDN c_k d_k (-ρ_d) ρ_n, vboxPtDN c_k d_k (-ρ_d) vL) :=
      Prod.ext rfl haL_pt
    have hSeg5 : (vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[5]'(by simp [vboxBdrySegs]) =
        (vboxPtDN c_k d_k (-ρ_d) vL, vboxPtDN c_k d_k (-ρ_d) (-ρ_n)) :=
      Prod.ext haL_pt rfl
    have hMemSeg : ∀ (p : ℝ × ℝ) (idx : Fin 6) (α : ℝ),
        0 ≤ α → α ≤ 1 →
        let s := (vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[idx.val]'(by simp [vboxBdrySegs])
        (1 - α) • s.1 + α • s.2 = p →
        p ∈ ⋃ k : Fin 6,
          let s := (vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[k.val]'(by simp [vboxBdrySegs])
          segment ℝ s.1 s.2 := by
      intro p idx α hα0 hα1 s hpEq
      rw [Set.mem_iUnion]
      refine ⟨idx, ?_⟩
      dsimp only
      rw [segment_eq_image ℝ]
      exact ⟨α, ⟨hα0, hα1⟩, hpEq⟩
    apply Set.Subset.antisymm
    · intro p hp
      have hu_abs : |u p| ≤ ρ_d := hp.1.1
      have hv_abs : |v p| ≤ ρ_n := hp.1.2
      have hu_bounds : -ρ_d ≤ u p ∧ u p ≤ ρ_d := abs_le.mp hu_abs
      have hv_bounds : -ρ_n ≤ v p ∧ v p ≤ ρ_n := abs_le.mp hv_abs
      have hNotOpen : ¬ (|u p| < ρ_d ∧ |v p| < ρ_n) := hp.2
      have hEdge : |u p| = ρ_d ∨ |v p| = ρ_n := by
        rcases lt_or_eq_of_le hu_abs with hu_lt | hu_eq
        · rcases lt_or_eq_of_le hv_abs with hv_lt | hv_eq
          · exact absurd ⟨hu_lt, hv_lt⟩ hNotOpen
          · exact Or.inr hv_eq
        · exact Or.inl hu_eq
      have hAbsEq : ∀ {x M : ℝ}, 0 < M → |x| = M → x = M ∨ x = -M := by
        intro x M _ hx
        rcases le_or_gt 0 x with hx0 | hx0
        · left; rwa [abs_of_nonneg hx0] at hx
        · right; rw [abs_of_neg hx0] at hx; linarith
      rcases hEdge with hu_eq | hv_eq
      · rcases hAbsEq hρd hu_eq with hu_pos | hu_neg
        · rcases le_total (v p) vR with hv_le | hv_ge
          · refine hMemSeg p ⟨1, by decide⟩ ((v p + ρ_n) / (vR + ρ_n))
              (div_nonneg (by linarith) (by linarith))
              ((div_le_one (by linarith)).mpr (by linarith)) ?_
            dsimp only
            rw [hSeg1, hLerpPt]
            have h1 : (1 - (v p + ρ_n) / (vR + ρ_n)) * ρ_d +
                (v p + ρ_n) / (vR + ρ_n) * ρ_d = u p := by rw [hu_pos]; ring
            have h2 : (1 - (v p + ρ_n) / (vR + ρ_n)) * (-ρ_n) +
                (v p + ρ_n) / (vR + ρ_n) * vR = v p := by
              have hden : vR + ρ_n ≠ 0 := by linarith
              field_simp [hden]; ring
            rw [h1, h2, hRec p]
          · refine hMemSeg p ⟨2, by decide⟩ ((v p - vR) / (ρ_n - vR))
              (div_nonneg (by linarith) (by linarith))
              ((div_le_one (by linarith)).mpr (by linarith)) ?_
            dsimp only
            rw [hSeg2, hLerpPt]
            have h1 : (1 - (v p - vR) / (ρ_n - vR)) * ρ_d +
                (v p - vR) / (ρ_n - vR) * ρ_d = u p := by rw [hu_pos]; ring
            have h2 : (1 - (v p - vR) / (ρ_n - vR)) * vR +
                (v p - vR) / (ρ_n - vR) * ρ_n = v p := by
              have hden : ρ_n - vR ≠ 0 := by linarith
              field_simp [hden]; ring
            rw [h1, h2, hRec p]
        · rcases le_total vL (v p) with hv_ge | hv_le
          · refine hMemSeg p ⟨4, by decide⟩ ((ρ_n - v p) / (ρ_n - vL))
              (div_nonneg (by linarith) (by linarith))
              ((div_le_one (by linarith)).mpr (by linarith)) ?_
            dsimp only
            rw [hSeg4, hLerpPt]
            have h1 : (1 - (ρ_n - v p) / (ρ_n - vL)) * (-ρ_d) +
                (ρ_n - v p) / (ρ_n - vL) * (-ρ_d) = u p := by rw [hu_neg]; ring
            have h2 : (1 - (ρ_n - v p) / (ρ_n - vL)) * ρ_n +
                (ρ_n - v p) / (ρ_n - vL) * vL = v p := by
              have hden : ρ_n - vL ≠ 0 := by linarith
              field_simp [hden]; ring
            rw [h1, h2, hRec p]
          · refine hMemSeg p ⟨5, by decide⟩ ((vL - v p) / (vL + ρ_n))
              (div_nonneg (by linarith) (by linarith))
              ((div_le_one (by linarith)).mpr (by linarith)) ?_
            dsimp only
            rw [hSeg5, hLerpPt]
            have h1 : (1 - (vL - v p) / (vL + ρ_n)) * (-ρ_d) +
                (vL - v p) / (vL + ρ_n) * (-ρ_d) = u p := by rw [hu_neg]; ring
            have h2 : (1 - (vL - v p) / (vL + ρ_n)) * vL +
                (vL - v p) / (vL + ρ_n) * (-ρ_n) = v p := by
              have hden : vL + ρ_n ≠ 0 := by linarith
              field_simp [hden]; ring
            rw [h1, h2, hRec p]
      · rcases hAbsEq hρn hv_eq with hv_pos | hv_neg
        · refine hMemSeg p ⟨3, by decide⟩ ((ρ_d - u p) / (2 * ρ_d))
            (div_nonneg (by linarith) (by linarith))
            ((div_le_one (by linarith)).mpr (by linarith)) ?_
          dsimp only
          rw [hSeg3, hLerpPt]
          have h1 : (1 - (ρ_d - u p) / (2 * ρ_d)) * ρ_d +
              (ρ_d - u p) / (2 * ρ_d) * (-ρ_d) = u p := by
            have hden : 2 * ρ_d ≠ 0 := by linarith
            field_simp [hden]; ring
          have h2 : (1 - (ρ_d - u p) / (2 * ρ_d)) * ρ_n +
              (ρ_d - u p) / (2 * ρ_d) * ρ_n = v p := by rw [hv_pos]; ring
          rw [h1, h2, hRec p]
        · refine hMemSeg p ⟨0, by decide⟩ ((u p + ρ_d) / (2 * ρ_d))
            (div_nonneg (by linarith) (by linarith))
            ((div_le_one (by linarith)).mpr (by linarith)) ?_
          dsimp only
          rw [hSeg0, hLerpPt]
          have h1 : (1 - (u p + ρ_d) / (2 * ρ_d)) * (-ρ_d) +
              (u p + ρ_d) / (2 * ρ_d) * ρ_d = u p := by
            have hden : 2 * ρ_d ≠ 0 := by linarith
            field_simp [hden]; ring
          have h2 : (1 - (u p + ρ_d) / (2 * ρ_d)) * (-ρ_n) +
              (u p + ρ_d) / (2 * ρ_d) * (-ρ_n) = v p := by rw [hv_neg]; ring
          rw [h1, h2, hRec p]
    · intro p hp
      rw [Set.mem_iUnion] at hp
      rcases hp with ⟨k, hk⟩
      dsimp only at hk
      rw [segment_eq_image ℝ] at hk
      rcases hk with ⟨α, ⟨hα0, hα1⟩, rfl⟩
      have hρd_abs : |ρ_d| = ρ_d := abs_of_pos hρd
      have hρd_nabs : |-ρ_d| = ρ_d := by rw [abs_neg, hρd_abs]
      have hρn_abs : |ρ_n| = ρ_n := abs_of_pos hρn
      have hρn_nabs : |-ρ_n| = ρ_n := by rw [abs_neg, hρn_abs]
      fin_cases k
      · change (1 - α) • ((vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[0]'(by simp [vboxBdrySegs])).1 +
          α • ((vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[0]'(by simp [vboxBdrySegs])).2 ∈ B_k \ B_k_open
        rw [hSeg0, hLerpPt]
        refine hPtBdry _ _ (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) ?_ (Or.inr ?_)
        · rw [show (1 - α) * (-ρ_n) + α * (-ρ_n) = -ρ_n by ring, hρn_nabs]
        · rw [show (1 - α) * (-ρ_n) + α * (-ρ_n) = -ρ_n by ring, hρn_nabs]
      · change (1 - α) • ((vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[1]'(by simp [vboxBdrySegs])).1 +
          α • ((vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[1]'(by simp [vboxBdrySegs])).2 ∈ B_k \ B_k_open
        rw [hSeg1, hLerpPt]
        refine hPtBdry _ _ ?_ (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (Or.inl ?_)
        · rw [show (1 - α) * ρ_d + α * ρ_d = ρ_d by ring, hρd_abs]
        · rw [show (1 - α) * ρ_d + α * ρ_d = ρ_d by ring, hρd_abs]
      · change (1 - α) • ((vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[2]'(by simp [vboxBdrySegs])).1 +
          α • ((vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[2]'(by simp [vboxBdrySegs])).2 ∈ B_k \ B_k_open
        rw [hSeg2, hLerpPt]
        refine hPtBdry _ _ ?_ (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (Or.inl ?_)
        · rw [show (1 - α) * ρ_d + α * ρ_d = ρ_d by ring, hρd_abs]
        · rw [show (1 - α) * ρ_d + α * ρ_d = ρ_d by ring, hρd_abs]
      · change (1 - α) • ((vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[3]'(by simp [vboxBdrySegs])).1 +
          α • ((vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[3]'(by simp [vboxBdrySegs])).2 ∈ B_k \ B_k_open
        rw [hSeg3, hLerpPt]
        refine hPtBdry _ _ (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) ?_ (Or.inr ?_)
        · rw [show (1 - α) * ρ_n + α * ρ_n = ρ_n by ring, hρn_abs]
        · rw [show (1 - α) * ρ_n + α * ρ_n = ρ_n by ring, hρn_abs]
      · change (1 - α) • ((vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[4]'(by simp [vboxBdrySegs])).1 +
          α • ((vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[4]'(by simp [vboxBdrySegs])).2 ∈ B_k \ B_k_open
        rw [hSeg4, hLerpPt]
        refine hPtBdry _ _ ?_ (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (Or.inl ?_)
        · rw [show (1 - α) * (-ρ_d) + α * (-ρ_d) = -ρ_d by ring, hρd_nabs]
        · rw [show (1 - α) * (-ρ_d) + α * (-ρ_d) = -ρ_d by ring, hρd_nabs]
      · change (1 - α) • ((vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[5]'(by simp [vboxBdrySegs])).1 +
          α • ((vboxBdrySegs c_k d_k ρ_d ρ_n aL aR)[5]'(by simp [vboxBdrySegs])).2 ∈ B_k \ B_k_open
        rw [hSeg5, hLerpPt]
        refine hPtBdry _ _ ?_ (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (Or.inl ?_)
        · rw [show (1 - α) * (-ρ_d) + α * (-ρ_d) = -ρ_d by ring, hρd_nabs]
        · rw [show (1 - α) * (-ρ_d) + α * (-ρ_d) = -ρ_d by ring, hρd_nabs]

  
  have hBaryMem : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (α β γ : ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • t.1 + β • t.2.1 + γ • t.2.2 ∈ triHull2D t := by
    intro t α β γ hα hβ hγ hsum
    have hA : t.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
    have hB : t.2.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
    have hC : t.2.2 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
    have hConv : Convex ℝ (triHull2D t) := convex_convexHull ℝ _
    rcases eq_or_lt_of_le (add_nonneg hβ hγ : 0 ≤ β + γ) with hbg0 | hbg_pos
    · have hβ0 : β = 0 := by linarith
      have hγ0 : γ = 0 := by linarith
      have hα1 : α = 1 := by linarith
      simpa [hα1, hβ0, hγ0] using hA
    · let q : ℝ × ℝ := (β / (β + γ)) • t.2.1 + (γ / (β + γ)) • t.2.2
      have hq : q ∈ triHull2D t := by
        refine hConv hB hC (div_nonneg hβ (le_of_lt hbg_pos))
          (div_nonneg hγ (le_of_lt hbg_pos)) ?_
        have hne : β + γ ≠ 0 := ne_of_gt hbg_pos
        field_simp [hne]
      have hAq : α • t.1 + (β + γ) • q ∈ triHull2D t :=
        hConv hA hq hα (le_of_lt hbg_pos) (by linarith)
      have hEqPt : α • t.1 + (β + γ) • q = α • t.1 + β • t.2.1 + γ • t.2.2 := by
        have hne : β + γ ≠ 0 := ne_of_gt hbg_pos
        ext <;> dsimp only [q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> field_simp [hne] <;> ring
      rwa [← hEqPt]

  have hHullSubBary : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      triHull2D t ⊆ {p : ℝ × ℝ | ∃ α β γ : ℝ,
        0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ p = α • t.1 + β • t.2.1 + γ • t.2.2} := by
    intro t
    refine convexHull_min ?_ ?_
    · intro p hp
      rcases hp with rfl | rfl | hp3
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · have hpC : p = t.2.2 := hp3
        subst hpC
        exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      rcases hp₁ with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
      rcases hp₂ with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩
      refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
        by positivity, by positivity, by positivity,
        by linear_combination a * hsum₁ + b * hsum₂ + hab, ?_⟩
      ext <;> simp <;> ring

  have hStrictAbsConv : ∀ {α β γ xA xB xC M : ℝ},
      0 < α → 0 < β → 0 < γ → α + β + γ = 1 →
      |xA| ≤ M → |xB| ≤ M → |xC| ≤ M →
      ¬ (xA = xB ∧ xB = xC) →
      |α * xA + β * xB + γ * xC| < M := by
    intro α β γ xA xB xC M hα hβ hγ hsum hxA hxB hxC hNotAllEq
    rcases abs_le.mp hxA with ⟨hxA1, hxA2⟩
    rcases abs_le.mp hxB with ⟨hxB1, hxB2⟩
    rcases abs_le.mp hxC with ⟨hxC1, hxC2⟩
    refine abs_lt.mpr ⟨lt_of_not_ge fun hle => ?_, lt_of_not_ge fun hge => ?_⟩
    · have heA : xA = -M := by nlinarith
      have heB : xB = -M := by nlinarith
      have heC : xC = -M := by nlinarith
      exact hNotAllEq ⟨heA.trans heB.symm, heB.trans heC.symm⟩
    · have heA : xA = M := by nlinarith
      have heB : xB = M := by nlinarith
      have heC : xC = M := by nlinarith
      exact hNotAllEq ⟨heA.trans heB.symm, heB.trans heC.symm⟩

  have hTriIntOpen : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      triHull2D t ⊆ B_k →
      triInt2D t ⊆ B_k_open := by
    intro t hdet hSub p hp
    rcases hHullSubBary t hp.1 with ⟨α, β, γ, hα0, hβ0, hγ0, hsum, hp_eq⟩
    have hNotEdges : p ∉ triEdges2D t := hp.2
    have hα_pos : 0 < α := by
      rcases eq_or_lt_of_le hα0 with rfl | hpos
      · exfalso
        refine hNotEdges (Or.inl (Or.inr ?_))
        rw [segment_eq_image ℝ]
        refine ⟨γ, ⟨hγ0, by linarith⟩, ?_⟩
        have hβ_eq : β = 1 - γ := by linarith
        rw [hp_eq, hβ_eq]
        simp
      · exact hpos
    have hβ_pos : 0 < β := by
      rcases eq_or_lt_of_le hβ0 with rfl | hpos
      · exfalso
        refine hNotEdges (Or.inr ?_)
        rw [segment_eq_image ℝ]
        refine ⟨α, ⟨hα0, by linarith⟩, ?_⟩
        have hγ_eq : γ = 1 - α := by linarith
        rw [hp_eq, hγ_eq]
        ext <;> simp <;> ring
      · exact hpos
    have hγ_pos : 0 < γ := by
      rcases eq_or_lt_of_le hγ0 with rfl | hpos
      · exfalso
        refine hNotEdges (Or.inl (Or.inl ?_))
        rw [segment_eq_image ℝ]
        refine ⟨β, ⟨hβ0, by linarith⟩, ?_⟩
        have hα_eq : α = 1 - β := by linarith
        rw [hp_eq, hα_eq]
        simp
      · exact hpos
    have hA_in : t.1 ∈ B_k := hSub (subset_convexHull ℝ _ (by simp))
    have hB_in : t.2.1 ∈ B_k := hSub (subset_convexHull ℝ _ (by simp))
    have hC_in : t.2.2 ∈ B_k := hSub (subset_convexHull ℝ _ (by simp))
    have hDetUV : det2D (t.2.1 - t.1) (t.2.2 - t.1) =
        (u t.2.1 - u t.1) * (v t.2.2 - v t.1) - (v t.2.1 - v t.1) * (u t.2.2 - u t.1) := by
      dsimp only [det2D, u, v, Prod.fst_sub, Prod.snd_sub]
      linear_combination -((t.2.1.1 - t.1.1) * (t.2.2.2 - t.1.2) -
        (t.2.1.2 - t.1.2) * (t.2.2.1 - t.1.1)) * hdk
    have hNotEqU : ¬ (u t.1 = u t.2.1 ∧ u t.2.1 = u t.2.2) := by
      rintro ⟨h12, h23⟩
      rw [hDetUV, h12, h23] at hdet
      linarith
    have hNotEqV : ¬ (v t.1 = v t.2.1 ∧ v t.2.1 = v t.2.2) := by
      rintro ⟨h12, h23⟩
      rw [hDetUV, h12, h23] at hdet
      linarith
    have hu_p : u p = α * u t.1 + β * u t.2.1 + γ * u t.2.2 := by
      rw [hp_eq]
      dsimp only [u, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination (c_k.1 * d_k.1 + c_k.2 * d_k.2) * hsum
    have hv_p : v p = α * v t.1 + β * v t.2.1 + γ * v t.2.2 := by
      rw [hp_eq]
      dsimp only [v, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination (c_k.1 * (-d_k.2) + c_k.2 * d_k.1) * hsum
    refine ⟨?_, ?_⟩
    · change |u p| < ρ_d
      rw [hu_p]
      exact hStrictAbsConv hα_pos hβ_pos hγ_pos hsum hA_in.1 hB_in.1 hC_in.1 hNotEqU
    · change |v p| < ρ_n
      rw [hv_p]
      exact hStrictAbsConv hα_pos hβ_pos hγ_pos hsum hA_in.2 hB_in.2 hC_in.2 hNotEqV

  
  have hPairedSymm : ∀ {X : Set (ℝ × ℝ)}
      {dom tgt : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))}
      {φ φ_inv : ℝ × ℝ → ℝ × ℝ},
      IsPairedTri2D X dom tgt φ φ_inv →
      IsPairedTri2D X tgt dom φ_inv φ ∧ IsPairedTri2D X tgt tgt (fun p => p) (fun p => p) := by
    intro X dom tgt φ φ_inv hP
    rcases hP with ⟨hNe, hLen, hDetD, hDetT, hPwD, hPwT, hCovD, hCovT,
      hMaps, hMapsInv, hLeft, hRight, hAff⟩
    have hTgtNe : tgt ≠ [] := by
      intro hnil
      have hpos : 0 < dom.length := List.length_pos_of_ne_nil hNe
      rw [hLen, hnil] at hpos
      simp at hpos
    refine ⟨?_, ?_⟩
    · refine ⟨hTgtNe, hLen.symm, hDetT, hDetD, hPwT, hPwD, hCovT, hCovD,
        hMapsInv, hMaps, hRight, hLeft, ?_⟩
      intro r hr _d _u α β γ hα hβ hγ hsum
      have h := hAff ⟨r.val, hr⟩ r.isLt α β γ hα hβ hγ hsum
      exact ⟨h.2, h.1⟩
    · refine ⟨hTgtNe, rfl, hDetT, hDetT, hPwT, hPwT, hCovT, hCovT,
        fun _ hp => hp, fun _ hp => hp, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
      intro _ _ _d _u _ _ _ _ _ _ _
      exact ⟨rfl, rfl⟩

  have hPairedPaste : ∀ {X₁ X₂ X : Set (ℝ × ℝ)}
      {dom₁ tgt₁ dom₂ tgt₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))}
      {φ₁ φ₁_inv φ₂ φ₂_inv : ℝ × ℝ → ℝ × ℝ},
      X₁ ∪ X₂ = X →
      IsPairedTri2D X₁ dom₁ tgt₁ φ₁ φ₁_inv →
      IsPairedTri2D X₂ dom₂ tgt₂ φ₂ φ₂_inv →
      (∀ t ∈ dom₁, ∀ u ∈ dom₂, Disjoint (triInt2D t) (triInt2D u)) →
      (∀ t ∈ tgt₁, ∀ u ∈ tgt₂, Disjoint (triInt2D t) (triInt2D u)) →
      (∀ p ∈ X₁ ∩ X₂, φ₁ p = φ₂ p ∧ φ₁_inv p = φ₂_inv p) →
      ∃ (φ φ_inv : ℝ × ℝ → ℝ × ℝ),
        IsPairedTri2D X (dom₁ ++ dom₂) (tgt₁ ++ tgt₂) φ φ_inv ∧
        (∀ p ∈ X₁, φ p = φ₁ p ∧ φ_inv p = φ₁_inv p) ∧
        (∀ p ∈ X₂, φ p = φ₂ p ∧ φ_inv p = φ₂_inv p) := by
    intro X₁ X₂ X dom₁ tgt₁ dom₂ tgt₂ φ₁ φ₁_inv φ₂ φ₂_inv
      hUnion hP₁ hP₂ hDisjDom hDisjTgt hSeam
    rcases hP₁ with ⟨hNe₁, hLen₁, hDetD₁, hDetT₁, hPwD₁, hPwT₁, hCovD₁, hCovT₁,
      hMaps₁, hMapsInv₁, hLeft₁, hRight₁, hAff₁⟩
    rcases hP₂ with ⟨_, hLen₂, hDetD₂, hDetT₂, hPwD₂, hPwT₂, hCovD₂, hCovT₂,
      hMaps₂, hMapsInv₂, hLeft₂, hRight₂, hAff₂⟩
    let φ : ℝ × ℝ → ℝ × ℝ := fun p => if p ∈ X₁ then φ₁ p else φ₂ p
    let φ_inv : ℝ × ℝ → ℝ × ℝ := fun q => if q ∈ X₁ then φ₁_inv q else φ₂_inv q
    have hEq₁ : ∀ p ∈ X₁, φ p = φ₁ p ∧ φ_inv p = φ₁_inv p := by
      intro p hp
      simp [φ, φ_inv, hp]
    have hEq₂ : ∀ p ∈ X₂, φ p = φ₂ p ∧ φ_inv p = φ₂_inv p := by
      intro p hp₂
      by_cases hp₁ : p ∈ X₁
      · simp only [φ, φ_inv, hp₁, ↓reduceIte]
        exact hSeam p ⟨hp₁, hp₂⟩
      · simp [φ, φ_inv, hp₁]
    refine ⟨φ, φ_inv, ?_, hEq₁, hEq₂⟩
    refine ⟨List.append_ne_nil_of_left_ne_nil hNe₁ dom₂,
      by rw [List.length_append, List.length_append, hLen₁, hLen₂],
      ?_, ?_,
      List.pairwise_append.mpr ⟨hPwD₁, hPwD₂, hDisjDom⟩,
      List.pairwise_append.mpr ⟨hPwT₁, hPwT₂, hDisjTgt⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with h1 | h2
      · exact hDetD₁ t h1
      · exact hDetD₂ t h2
    · intro t ht
      rcases List.mem_append.mp ht with h1 | h2
      · exact hDetT₁ t h1
      · exact hDetT₂ t h2
    · have hSplitCov : (⋃ t ∈ dom₁ ++ dom₂, triHull2D t) =
          (⋃ t ∈ dom₁, triHull2D t) ∪ (⋃ t ∈ dom₂, triHull2D t) := by
        ext p; simp [List.mem_append, or_and_right, exists_or]
      rw [hSplitCov, hCovD₁, hCovD₂, hUnion]
    · have hSplitCov : (⋃ t ∈ tgt₁ ++ tgt₂, triHull2D t) =
          (⋃ t ∈ tgt₁, triHull2D t) ∪ (⋃ t ∈ tgt₂, triHull2D t) := by
        ext p; simp [List.mem_append, or_and_right, exists_or]
      rw [hSplitCov, hCovT₁, hCovT₂, hUnion]
    · intro p hp
      rw [← hUnion] at hp ⊢
      rcases hp with hp₁ | hp₂
      · rw [(hEq₁ p hp₁).1]; exact Or.inl (hMaps₁ hp₁)
      · rw [(hEq₂ p hp₂).1]; exact Or.inr (hMaps₂ hp₂)
    · intro q hq
      rw [← hUnion] at hq ⊢
      rcases hq with hq₁ | hq₂
      · rw [(hEq₁ q hq₁).2]; exact Or.inl (hMapsInv₁ hq₁)
      · rw [(hEq₂ q hq₂).2]; exact Or.inr (hMapsInv₂ hq₂)
    · intro p hp
      rw [← hUnion] at hp
      rcases hp with hp₁ | hp₂
      · rw [(hEq₁ p hp₁).1, (hEq₁ (φ₁ p) (hMaps₁ hp₁)).2, hLeft₁ p hp₁]
      · rw [(hEq₂ p hp₂).1, (hEq₂ (φ₂ p) (hMaps₂ hp₂)).2, hLeft₂ p hp₂]
    · intro q hq
      rw [← hUnion] at hq
      rcases hq with hq₁ | hq₂
      · rw [(hEq₁ q hq₁).2, (hEq₁ (φ₁_inv q) (hMapsInv₁ hq₁)).1, hRight₁ q hq₁]
      · rw [(hEq₂ q hq₂).2, (hEq₂ (φ₂_inv q) (hMapsInv₂ hq₂)).1, hRight₂ q hq₂]
    · intro r hr d_full u_full α β γ hα hβ hγ hsum
      dsimp only [d_full, u_full]
      by_cases hlt : r.val < dom₁.length
      · have hlt_tgt : r.val < tgt₁.length := hLen₁ ▸ hlt
        rw [List.getElem_append_left hlt, List.getElem_append_left hlt_tgt]
        let d := dom₁[r.val]'hlt
        let w := tgt₁[r.val]'hlt_tgt
        have hx : α • d.1 + β • d.2.1 + γ • d.2.2 ∈ X₁ := by
          rw [← hCovD₁, Set.mem_iUnion]
          exact ⟨d, Set.mem_iUnion.mpr ⟨List.getElem_mem _, hBaryMem d α β γ hα hβ hγ hsum⟩⟩
        have hy : α • w.1 + β • w.2.1 + γ • w.2.2 ∈ X₁ := by
          rw [← hCovT₁, Set.mem_iUnion]
          exact ⟨w, Set.mem_iUnion.mpr ⟨List.getElem_mem _, hBaryMem w α β γ hα hβ hγ hsum⟩⟩
        rw [(hEq₁ _ hx).1, (hEq₁ _ hy).2]
        exact hAff₁ ⟨r.val, hlt⟩ hlt_tgt α β γ hα hβ hγ hsum
      · have hle_dom : dom₁.length ≤ r.val := Nat.le_of_not_lt hlt
        have hle_tgt : tgt₁.length ≤ r.val := hLen₁ ▸ hle_dom
        have hlen_dom : (dom₁ ++ dom₂).length = dom₁.length + dom₂.length := List.length_append
        have hlen_tgt : (tgt₁ ++ tgt₂).length = tgt₁.length + tgt₂.length := List.length_append
        have hr_lt : r.val < (dom₁ ++ dom₂).length := r.isLt
        have hk_dom : r.val - dom₁.length < dom₂.length := by omega
        have hk_tgt : r.val - dom₁.length < tgt₂.length := by omega
        have hTgtElem : (tgt₁ ++ tgt₂)[r.val]'hr = tgt₂[r.val - dom₁.length]'hk_tgt := by
          rw [List.getElem_append_right hle_tgt]
          congr 1
          omega
        rw [List.getElem_append_right hle_dom, hTgtElem]
        let d := dom₂[r.val - dom₁.length]'hk_dom
        let w := tgt₂[r.val - dom₁.length]'hk_tgt
        have hx : α • d.1 + β • d.2.1 + γ • d.2.2 ∈ X₂ := by
          rw [← hCovD₂, Set.mem_iUnion]
          exact ⟨d, Set.mem_iUnion.mpr ⟨List.getElem_mem _, hBaryMem d α β γ hα hβ hγ hsum⟩⟩
        have hy : α • w.1 + β • w.2.1 + γ • w.2.2 ∈ X₂ := by
          rw [← hCovT₂, Set.mem_iUnion]
          exact ⟨w, Set.mem_iUnion.mpr ⟨List.getElem_mem _, hBaryMem w α β γ hα hβ hγ hsum⟩⟩
        rw [(hEq₂ _ hx).1, (hEq₂ _ hy).2]
        exact hAff₂ ⟨r.val - dom₁.length, hk_dom⟩ hk_tgt α β γ hα hβ hγ hsum

  
  have hBdryLo : B_k \ B_k_open = ⋃ k : Fin 6,
      let s_lo := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_lo aR_lo)[k.val]'(by simp [vboxBdrySegs])
      segment ℝ s_lo.1 s_lo.2 :=
    hBdrySegs aL_lo aR_lo haL_lo haR_lo
  have hBdryHi : B_k \ B_k_open = ⋃ k : Fin 6,
      let s_hi := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_hi aR_hi)[k.val]'(by simp [vboxBdrySegs])
      segment ℝ s_hi.1 s_hi.2 :=
    hBdrySegs aL_hi aR_hi haL_hi haR_hi

  have hBk_sub_sq : B_k ⊆ closedSquare2 R₀ := by
    intro p hp
    obtain ⟨h1, h2⟩ := hBk_in p hp
    exact ⟨by linarith, by linarith⟩
  have hOpen_sub_Bk : B_k_open ⊆ B_k := fun _ hp => ⟨le_of_lt hp.1, le_of_lt hp.2⟩
  have hUnion_sq : B_k ∪ Ω_k = closedSquare2 R₀ := by
    ext p
    constructor
    · rintro (hpB | hpΩ)
      · exact hBk_sub_sq hpB
      · exact hpΩ.1
    · intro hpSq
      by_cases hpB : p ∈ B_k
      · exact Or.inl hpB
      · exact Or.inr ⟨hpSq, fun ho => hpB (hOpen_sub_Bk ho)⟩
  have hInter_seam : B_k ∩ Ω_k = B_k \ B_k_open := by
    ext p
    exact ⟨fun ⟨hpB, _, hno⟩ => ⟨hpB, hno⟩, fun ⟨hpB, hno⟩ => ⟨hpB, hBk_sub_sq hpB, hno⟩⟩

  have hCrossDisj : ∀ (L_B L_Ω : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      (∀ t ∈ L_B, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) →
      (⋃ t ∈ L_B, triHull2D t) = B_k →
      (⋃ w ∈ L_Ω, triHull2D w) = Ω_k →
      ∀ t ∈ L_B, ∀ w ∈ L_Ω, Disjoint (triInt2D t) (triInt2D w) := by
    intro L_B L_Ω hDetB hCovB hCovΩ t ht w hw
    have ht_sub : triHull2D t ⊆ B_k := by
      intro p hp
      rw [← hCovB, Set.mem_iUnion]
      exact ⟨t, Set.mem_iUnion.mpr ⟨ht, hp⟩⟩
    have ht_open : triInt2D t ⊆ B_k_open := hTriIntOpen t (hDetB t ht) ht_sub
    rw [Set.disjoint_left]
    intro p hpt hpw
    have hp_in_Ω : p ∈ Ω_k := by
      rw [← hCovΩ, Set.mem_iUnion]
      exact ⟨w, Set.mem_iUnion.mpr ⟨hw, hpw.1⟩⟩
    exact hp_in_Ω.2 (ht_open hpt)

  have hSeam_ψ₁ : ∀ p ∈ B_k ∩ Ω_k, gk_plus p = ψ_Ω p ∧ gk_plus_inv p = ψ_Ω_inv p := by
    intro p hp
    have hp_bdry : p ∈ B_k \ B_k_open := by rwa [← hInter_seam]
    refine ⟨?_, ?_⟩
    · have hp_hi : p ∈ ⋃ k : Fin 6,
          let s_hi := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_hi aR_hi)[k.val]'(by simp [vboxBdrySegs])
          segment ℝ s_hi.1 s_hi.2 := by rwa [← hBdryHi]
      rw [Set.mem_iUnion] at hp_hi
      rcases hp_hi with ⟨k, hk⟩
      dsimp only at hk
      rw [segment_eq_image ℝ] at hk
      rcases hk with ⟨α, hα, rfl⟩
      have hw := hWall k α hα
      exact hw.2.2.1.trans hw.2.2.2.2.1.symm
    · have hp_lo : p ∈ ⋃ k : Fin 6,
          let s_lo := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_lo aR_lo)[k.val]'(by simp [vboxBdrySegs])
          segment ℝ s_lo.1 s_lo.2 := by rwa [← hBdryLo]
      rw [Set.mem_iUnion] at hp_lo
      rcases hp_lo with ⟨k, hk⟩
      dsimp only at hk
      rw [segment_eq_image ℝ] at hk
      rcases hk with ⟨α, hα, rfl⟩
      have hw := hWall k α hα
      exact hw.2.2.2.1.trans hw.2.2.2.2.2.symm

  have hSeam_hk : ∀ p ∈ B_k ∩ Ω_k, hk p = p ∧ hk_inv p = p := by
    intro p hp
    have hp_bdry : p ∈ B_k \ B_k_open := by rwa [← hInter_seam]
    have hp_lo : p ∈ ⋃ k : Fin 6,
        let s_lo := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_lo aR_lo)[k.val]'(by simp [vboxBdrySegs])
        segment ℝ s_lo.1 s_lo.2 := by rwa [← hBdryLo]
    rw [Set.mem_iUnion] at hp_lo
    rcases hp_lo with ⟨k, hk_mem⟩
    dsimp only at hk_mem
    rw [segment_eq_image ℝ] at hk_mem
    rcases hk_mem with ⟨α, hα, rfl⟩
    have hw := hWall k α hα
    exact ⟨hw.2.1, hw.1⟩

  obtain ⟨ψ₁, ψ₁_inv, hPaired_ψ₁, hψ₁_B, hψ₁_Ω⟩ :=
    hPairedPaste hUnion_sq hPaired_Bhi hPaired_Ω
      (hCrossDisj dom_B_hi tris_Ω_hi hPaired_Bhi.2.2.1 hPaired_Bhi.2.2.2.2.2.2.1
        hPaired_Ω.2.2.2.2.2.2.1)
      (hCrossDisj tgt_B_hi tris_Ω_lo hPaired_Bhi.2.2.2.1 hPaired_Bhi.2.2.2.2.2.2.2.1
        hPaired_Ω.2.2.2.2.2.2.2.1)
      hSeam_ψ₁

  have hPaired_Blo_symm : IsPairedTri2D B_k tgt_B_lo dom_B_lo hk hk_inv :=
    (hPairedSymm hPaired_Blo).1
  have hPaired_Ω_id : IsPairedTri2D Ω_k tris_Ω_lo tris_Ω_lo (fun p => p) (fun p => p) :=
    (hPairedSymm hPaired_Ω).2

  obtain ⟨hk_ext, hk_ext_inv, hPaired_hk, hhk_B, hhk_Ω⟩ :=
    hPairedPaste hUnion_sq hPaired_Blo_symm hPaired_Ω_id
      (hCrossDisj tgt_B_lo tris_Ω_lo hPaired_Blo_symm.2.2.1 hPaired_Blo_symm.2.2.2.2.2.2.1
        hPaired_Ω_id.2.2.2.2.2.2.1)
      (hCrossDisj dom_B_lo tris_Ω_lo hPaired_Blo_symm.2.2.2.1 hPaired_Blo_symm.2.2.2.2.2.2.2.1
        hPaired_Ω_id.2.2.2.2.2.2.2.1)
      hSeam_hk

  exact ⟨hBdryLo, hBdryHi, ψ₁, ψ₁_inv, hk_ext, hk_ext_inv, hPaired_ψ₁, hPaired_hk,
    fun p hp => ⟨(hψ₁_B p hp).1, (hψ₁_B p hp).2, (hhk_B p hp).1, (hhk_B p hp).2⟩,
    fun p hp => ⟨(hψ₁_Ω p hp).1, (hψ₁_Ω p hp).2, (hhk_Ω p hp).1, (hhk_Ω p hp).2⟩⟩


theorem tet_bary_and_static_prism_slab_glue : TetBarySpec ∧
    (∀ (X : Set (ℝ × ℝ)) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (z_a z_b : ℝ),
      tris ≠ [] →
      (∀ t ∈ tris, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) →
      List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) tris →
      (⋃ t ∈ tris, triHull2D t) = X →
      z_a < z_b →
      ∃ L_ext : List (Tet3 × Tet3),
        L_ext ≠ [] ∧
        (∀ p ∈ L_ext, 0 < tetDet p.1 ∧ 0 < tetDet p.2) ∧
        IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ X ∧ z_a ≤ x 2 ∧ x 2 ≤ z_b}
          (L_ext.map (fun p => tetCell p.1)) ∧
        IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ X ∧ z_a ≤ x 2 ∧ x 2 ≤ z_b}
          (L_ext.map (fun p => tetCell p.2)) ∧
        (∀ p ∈ L_ext, ∀ x : R3,
          tetAffineMap p.1 p.2 x = x ∧ tetAffineMap p.2 p.1 x = x)) ∧
    (∀ (R₀ z_a z_b : ℝ) (c_k d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ)
        (L_B L_Ω : List (Tet3 × Tet3)) (Φ_B Φ_B_inv Φ_Ω Φ_Ω_inv : R3 → R3),
      2 < R₀ →
      z_a < z_b →
      d_k.1 ^ 2 + d_k.2 ^ 2 = 1 →
      0 < ρ_d →
      0 < ρ_n →
      (∀ p ∈ rotRect2D c_k d_k (-d_k.2, d_k.1) ρ_d ρ_n,
        |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) →
      let n_k := (-d_k.2, d_k.1)
      let B_k := rotRect2D c_k d_k n_k ρ_d ρ_n
      let B_k_open := openRotRect2D c_k d_k n_k ρ_d ρ_n
      let Ω_k := closedSquare2 R₀ \ B_k_open
      L_B ≠ [] →
      (∀ p ∈ L_B, 0 < tetDet p.1 ∧ 0 < tetDet p.2) →
      IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ B_k ∧ z_a ≤ x 2 ∧ x 2 ≤ z_b}
        (L_B.map (fun p => tetCell p.1)) →
      IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ B_k ∧ z_a ≤ x 2 ∧ x 2 ≤ z_b}
        (L_B.map (fun p => tetCell p.2)) →
      (∀ p ∈ L_B, ∀ x ∈ polyCellSet (tetCell p.1), tetAffineMap p.1 p.2 x = Φ_B x) →
      (∀ p ∈ L_B, ∀ y ∈ polyCellSet (tetCell p.2), tetAffineMap p.2 p.1 y = Φ_B_inv y) →
      (∀ p ∈ L_Ω, 0 < tetDet p.1 ∧ 0 < tetDet p.2) →
      IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ Ω_k ∧ z_a ≤ x 2 ∧ x 2 ≤ z_b}
        (L_Ω.map (fun p => tetCell p.1)) →
      IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ Ω_k ∧ z_a ≤ x 2 ∧ x 2 ≤ z_b}
        (L_Ω.map (fun p => tetCell p.2)) →
      (∀ p ∈ L_Ω, ∀ x ∈ polyCellSet (tetCell p.1), tetAffineMap p.1 p.2 x = Φ_Ω x) →
      (∀ p ∈ L_Ω, ∀ y ∈ polyCellSet (tetCell p.2), tetAffineMap p.2 p.1 y = Φ_Ω_inv y) →
      (∀ x : R3, (x 0, x 1) ∈ B_k \ B_k_open → z_a ≤ x 2 → x 2 ≤ z_b →
        Φ_B x = Φ_Ω x ∧ Φ_B_inv x = Φ_Ω_inv x) →
      (∀ x : R3, (x 0, x 1) ∈ Ω_k → z_a ≤ x 2 → x 2 ≤ z_b →
        max (|x 0|) (|x 1|) = R₀ → Φ_Ω x = x ∧ Φ_Ω_inv x = x) →
      ∃ Φ_slab Φ_slab_inv : R3 → R3,
        IsSlabTetBijection R₀ z_a z_b (L_B ++ L_Ω) Φ_slab Φ_slab_inv ∧
        (∀ x : R3, (x 0, x 1) ∈ B_k → z_a ≤ x 2 → x 2 ≤ z_b →
          Φ_slab x = Φ_B x ∧ Φ_slab_inv x = Φ_B_inv x) ∧
        (∀ x : R3, (x 0, x 1) ∈ Ω_k → z_a ≤ x 2 → x 2 ≤ z_b →
          Φ_slab x = Φ_Ω x ∧ Φ_slab_inv x = Φ_Ω_inv x)) :=
by
  classical
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hLift0 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 0 = p.1 := fun _ _ => rfl
  have hLift1 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 1 = p.2 := fun _ _ => rfl
  have hLift2 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 2 = z := fun _ _ => rfl
  have hAddC : ∀ (u v : R3) (i : Fin 3), (u + v) i = u i + v i := fun _ _ _ => rfl
  have hSubC : ∀ (u v : R3) (i : Fin 3), (u - v) i = u i - v i := fun _ _ _ => rfl
  have hSmulC : ∀ (a : ℝ) (u : R3) (i : Fin 3), (a • u) i = a * u i := fun _ _ _ => rfl
  have hEqR3 : ∀ u v : R3, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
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
    ext i
    fin_cases i <;>
      simp [hInnerExpand, crossR3, det3Vec, BraidClosure.mkR3] <;>
      ring
  have hAffineComb : ∀ (V₀ V₁ V₂ V₃ : R3) (b₀ b₁ b₂ b₃ : ℝ),
      b₀ + b₁ + b₂ + b₃ = 1 →
      V₀ + b₁ • (V₁ - V₀) + b₂ • (V₂ - V₀) + b₃ • (V₃ - V₀) =
        b₀ • V₀ + b₁ • V₁ + b₂ • V₂ + b₃ • V₃ := by
    intro V₀ V₁ V₂ V₃ b₀ b₁ b₂ b₃ hsum
    have hb₀ : b₀ = 1 - b₁ - b₂ - b₃ := by linarith
    rw [hb₀]
    simp only [sub_smul, smul_sub, one_smul]
    abel
  have hTetEval : ∀ (T S : Tet3) (x : R3),
      tetAffineMap T S x = S.1 + tetLinearPart T S (x - T.1) := by
    intro T S x
    change tetLinearPart T S x + (S.1 - tetLinearPart T S T.1) =
      S.1 + tetLinearPart T S (x - T.1)
    rw [map_sub]
    abel

  have hTetBary : TetBarySpec := by
    intro T S hDT
    have hD_ne : tetDet T ≠ 0 := ne_of_gt hDT
    have hReconstruct : ∀ x : R3,
        x = tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
            tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 := by
      intro x
      have hc := hCramer (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) (x - T.1)
      change tetDet T • (x - T.1) =
        inner ℝ (tetNormal1 T) (x - T.1) • (T.2.1 - T.1) +
        inner ℝ (tetNormal2 T) (x - T.1) • (T.2.2.1 - T.1) +
        inner ℝ (tetNormal3 T) (x - T.1) • (T.2.2.2 - T.1) at hc
      have hc' := congrArg (fun v : R3 => (tetDet T)⁻¹ • v) hc
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hD_ne, one_smul] at hc'
      have hdiff : x - T.1 =
          tetBary1 T x • (T.2.1 - T.1) +
          tetBary2 T x • (T.2.2.1 - T.1) +
          tetBary3 T x • (T.2.2.2 - T.1) := by
        simpa only [tetBary1, tetBary2, tetBary3, div_eq_inv_mul] using hc'
      have hsum : tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 := by
        dsimp only [tetBary0]; ring
      calc x = T.1 + (x - T.1) := by abel
        _ = T.1 + tetBary1 T x • (T.2.1 - T.1) +
            tetBary2 T x • (T.2.2.1 - T.1) + tetBary3 T x • (T.2.2.2 - T.1) := by
            rw [hdiff]; abel
        _ = tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
            tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 :=
            hAffineComb T.1 T.2.1 T.2.2.1 T.2.2.2 _ _ _ _ hsum
    have hUniqueAndAff : ∀ (b₀ b₁ b₂ b₃ : ℝ), b₀ + b₁ + b₂ + b₃ = 1 →
        let x := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
        tetBary0 T x = b₀ ∧ tetBary1 T x = b₁ ∧ tetBary2 T x = b₂ ∧ tetBary3 T x = b₃ ∧
        tetAffineMap T S x = b₀ • S.1 + b₁ • S.2.1 + b₂ • S.2.2.1 + b₃ • S.2.2.2 := by
      intro b₀ b₁ b₂ b₃ hsum
      dsimp only
      set x : R3 := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
      have hx_diff : x - T.1 =
          b₁ • (T.2.1 - T.1) + b₂ • (T.2.2.1 - T.1) + b₃ • (T.2.2.2 - T.1) := by
        have hcomb := hAffineComb T.1 T.2.1 T.2.2.1 T.2.2.2 b₀ b₁ b₂ b₃ hsum
        dsimp only [x]
        rw [← hcomb]
        abel
      obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ :=
        hCrossTriple (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1)
      have hb1 : tetBary1 T x = b₁ := by
        dsimp only [tetBary1, tetNormal1]
        rw [hx_diff]
        simp only [inner_add_right, inner_smul_right, h11, h12, h13]
        have hnum : b₁ * det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) +
            b₂ * 0 + b₃ * 0 = b₁ * tetDet T := by dsimp only [tetDet]; ring
        rw [hnum, mul_div_cancel_right₀ b₁ hD_ne]
      have hb2 : tetBary2 T x = b₂ := by
        dsimp only [tetBary2, tetNormal2]
        rw [hx_diff]
        simp only [inner_add_right, inner_smul_right, h21, h22, h23]
        have hnum : b₁ * 0 + b₂ * det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) +
            b₃ * 0 = b₂ * tetDet T := by dsimp only [tetDet]; ring
        rw [hnum, mul_div_cancel_right₀ b₂ hD_ne]
      have hb3 : tetBary3 T x = b₃ := by
        dsimp only [tetBary3, tetNormal3]
        rw [hx_diff]
        simp only [inner_add_right, inner_smul_right, h31, h32, h33]
        have hnum : b₁ * 0 + b₂ * 0 +
            b₃ * det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) =
            b₃ * tetDet T := by dsimp only [tetDet]; ring
        rw [hnum, mul_div_cancel_right₀ b₃ hD_ne]
      have hb0 : tetBary0 T x = b₀ := by
        dsimp only [tetBary0]
        rw [hb1, hb2, hb3]
        linarith
      have haff : tetAffineMap T S x = b₀ • S.1 + b₁ • S.2.1 + b₂ • S.2.2.1 + b₃ • S.2.2.2 := by
        rw [hTetEval]
        change S.1 + (tetBary1 T x • (S.2.1 - S.1) + tetBary2 T x • (S.2.2.1 - S.1) +
          tetBary3 T x • (S.2.2.2 - S.1)) = b₀ • S.1 + b₁ • S.2.1 + b₂ • S.2.2.1 + b₃ • S.2.2.2
        rw [hb1, hb2, hb3]
        calc S.1 + (b₁ • (S.2.1 - S.1) + b₂ • (S.2.2.1 - S.1) + b₃ • (S.2.2.2 - S.1))
            = S.1 + b₁ • (S.2.1 - S.1) + b₂ • (S.2.2.1 - S.1) + b₃ • (S.2.2.2 - S.1) := by abel
          _ = b₀ • S.1 + b₁ • S.2.1 + b₂ • S.2.2.1 + b₃ • S.2.2.2 :=
              hAffineComb S.1 S.2.1 S.2.2.1 S.2.2.2 b₀ b₁ b₂ b₃ hsum
      exact ⟨hb0, hb1, hb2, hb3, haff⟩
    have hCellIff : ∀ x : R3, x ∈ polyCellSet (tetCell T) ↔
        0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x := by
      intro x
      have hn1 : inner ℝ (tetNormal1 T) (x - T.1) = tetBary1 T x * tetDet T := by
        dsimp only [tetBary1]; exact (div_mul_cancel₀ _ hD_ne).symm
      have hn2 : inner ℝ (tetNormal2 T) (x - T.1) = tetBary2 T x * tetDet T := by
        dsimp only [tetBary2]; exact (div_mul_cancel₀ _ hD_ne).symm
      have hn3 : inner ℝ (tetNormal3 T) (x - T.1) = tetBary3 T x * tetDet T := by
        dsimp only [tetBary3]; exact (div_mul_cancel₀ _ hD_ne).symm
      have hn0 : inner ℝ (tetNormal0 T) (x - T.1) = tetDet T - tetBary0 T x * tetDet T := by
        dsimp only [tetNormal0, tetBary0]
        rw [inner_add_left, inner_add_left, hn1, hn2, hn3]
        ring
      constructor
      · intro hx
        have hx1 := hx (-tetNormal1 T, inner ℝ (-tetNormal1 T) T.1) (by simp [tetCell])
        have hx2 := hx (-tetNormal2 T, inner ℝ (-tetNormal2 T) T.1) (by simp [tetCell])
        have hx3 := hx (-tetNormal3 T, inner ℝ (-tetNormal3 T) T.1) (by simp [tetCell])
        have hx0 := hx (tetNormal0 T, inner ℝ (tetNormal0 T) T.1 + tetDet T) (by simp [tetCell])
        dsimp only at hx1 hx2 hx3 hx0
        rw [inner_neg_left, inner_neg_left] at hx1 hx2 hx3
        have hd1 : 0 ≤ tetBary1 T x * tetDet T := by rw [← hn1, inner_sub_right]; linarith
        have hd2 : 0 ≤ tetBary2 T x * tetDet T := by rw [← hn2, inner_sub_right]; linarith
        have hd3 : 0 ≤ tetBary3 T x * tetDet T := by rw [← hn3, inner_sub_right]; linarith
        have hd0 : 0 ≤ tetBary0 T x * tetDet T := by
          have hsub : inner ℝ (tetNormal0 T) (x - T.1) ≤ tetDet T := by
            rw [inner_sub_right]; linarith
          rw [hn0] at hsub
          linarith
        exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      · rintro ⟨hb0, hb1, hb2, hb3⟩ p hp
        simp only [tetCell, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · dsimp only
          rw [inner_neg_left, inner_neg_left]
          have hge : 0 ≤ inner ℝ (tetNormal1 T) (x - T.1) := by
            rw [hn1]; exact mul_nonneg hb1 (le_of_lt hDT)
          rw [inner_sub_right] at hge; linarith
        · dsimp only
          rw [inner_neg_left, inner_neg_left]
          have hge : 0 ≤ inner ℝ (tetNormal2 T) (x - T.1) := by
            rw [hn2]; exact mul_nonneg hb2 (le_of_lt hDT)
          rw [inner_sub_right] at hge; linarith
        · dsimp only
          rw [inner_neg_left, inner_neg_left]
          have hge : 0 ≤ inner ℝ (tetNormal3 T) (x - T.1) := by
            rw [hn3]; exact mul_nonneg hb3 (le_of_lt hDT)
          rw [inner_sub_right] at hge; linarith
        · dsimp only
          have hle : inner ℝ (tetNormal0 T) (x - T.1) ≤ tetDet T := by
            rw [hn0]
            have hge0 : 0 ≤ tetBary0 T x * tetDet T := mul_nonneg hb0 (le_of_lt hDT)
            linarith
          rw [inner_sub_right] at hle; linarith
    have hContLinear : ∀ n : R3, Continuous (fun x : R3 => inner ℝ n (x - T.1) / tetDet T) := by
      intro n
      have hEq : (fun x : R3 => inner ℝ n (x - T.1) / tetDet T) =
          (fun x : R3 => (n 0 * (x 0 - T.1 0) + n 1 * (x 1 - T.1 1) + n 2 * (x 2 - T.1 2)) /
            tetDet T) := by
        funext x
        rw [hInnerExpand]
        rfl
      rw [hEq]
      exact ((((continuous_const.mul ((hCont_coord 0).sub continuous_const)).add
        (continuous_const.mul ((hCont_coord 1).sub continuous_const))).add
        (continuous_const.mul ((hCont_coord 2).sub continuous_const))).div_const (tetDet T))
    have hContB1 : Continuous (tetBary1 T) := hContLinear (tetNormal1 T)
    have hContB2 : Continuous (tetBary2 T) := hContLinear (tetNormal2 T)
    have hContB3 : Continuous (tetBary3 T) := hContLinear (tetNormal3 T)
    have hContB0 : Continuous (tetBary0 T) :=
      (((continuous_const.sub hContB1).sub hContB2).sub hContB3)
    let O_T : Set R3 :=
      {x : R3 | 0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x}
    have hOpen_OT : IsOpen O_T :=
      (isOpen_lt continuous_const hContB0).inter
        ((isOpen_lt continuous_const hContB1).inter
          ((isOpen_lt continuous_const hContB2).inter (isOpen_lt continuous_const hContB3)))
    have hOT_sub_cell : O_T ⊆ polyCellSet (tetCell T) := by
      intro x hx
      exact (hCellIff x).mpr ⟨le_of_lt hx.1, le_of_lt hx.2.1, le_of_lt hx.2.2.1, le_of_lt hx.2.2.2⟩
    have hOT_sub_int : O_T ⊆ interior (polyCellSet (tetCell T)) :=
      interior_maximal hOT_sub_cell hOpen_OT
    have hIntIff : ∀ x : R3, x ∈ interior (polyCellSet (tetCell T)) ↔
        0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x := by
      intro x
      constructor
      · intro hx
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        let v_sum : R3 := (T.2.1 - T.1) + (T.2.2.1 - T.1) + (T.2.2.2 - T.1)
        have hv_nn : 0 ≤ ‖v_sum‖ := norm_nonneg v_sum
        have hden_pos : 0 < ‖v_sum‖ + 1 := by linarith
        let δ : ℝ := (ε / 2) / (‖v_sum‖ + 1)
        have hδ_pos : 0 < δ := div_pos (by linarith) hden_pos
        have hδ_norm_lt : δ * ‖v_sum‖ < ε := by
          have hle : δ * ‖v_sum‖ ≤ δ * (‖v_sum‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ_pos)
          have heq : δ * (‖v_sum‖ + 1) = ε / 2 := div_mul_cancel₀ (ε / 2) (ne_of_gt hden_pos)
          linarith
        let x_minus : R3 := x - δ • v_sum
        let x_plus : R3 := x + δ • v_sum
        have hxm_in : x_minus ∈ polyCellSet (tetCell T) := by
          apply interior_subset (hBall ?_)
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : x_minus - x = -(δ • v_sum) := by dsimp only [x_minus]; abel
          rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
          exact hδ_norm_lt
        have hxp_in : x_plus ∈ polyCellSet (tetCell T) := by
          apply interior_subset (hBall ?_)
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : x_plus - x = δ • v_sum := by dsimp only [x_plus]; abel
          rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
          exact hδ_norm_lt
        have hsum_x : tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 := by
          dsimp only [tetBary0]; ring
        have hxm_comb : x_minus =
            (tetBary0 T x + 3 * δ) • T.1 + (tetBary1 T x - δ) • T.2.1 +
            (tetBary2 T x - δ) • T.2.2.1 + (tetBary3 T x - δ) • T.2.2.2 := by
          dsimp only [x_minus, v_sum]
          conv_lhs => rw [hReconstruct x]
          have h3 : (3 * δ : ℝ) = δ + δ + δ := by ring
          rw [add_smul, h3, add_smul, add_smul]
          simp only [sub_smul, smul_add, smul_sub]
          abel
        have hxp_comb : x_plus =
            (tetBary0 T x - 3 * δ) • T.1 + (tetBary1 T x + δ) • T.2.1 +
            (tetBary2 T x + δ) • T.2.2.1 + (tetBary3 T x + δ) • T.2.2.2 := by
          dsimp only [x_plus, v_sum]
          conv_lhs => rw [hReconstruct x]
          have h3 : (3 * δ : ℝ) = δ + δ + δ := by ring
          rw [sub_smul, h3, add_smul, add_smul]
          simp only [add_smul, smul_add, smul_sub]
          abel
        have hxm_bary := hUniqueAndAff (tetBary0 T x + 3 * δ) (tetBary1 T x - δ)
          (tetBary2 T x - δ) (tetBary3 T x - δ) (by linarith)
        have hxp_bary := hUniqueAndAff (tetBary0 T x - 3 * δ) (tetBary1 T x + δ)
          (tetBary2 T x + δ) (tetBary3 T x + δ) (by linarith)
        rw [← hxm_comb] at hxm_bary
        rw [← hxp_comb] at hxp_bary
        obtain ⟨_, hm1, hm2, hm3⟩ := (hCellIff x_minus).mp hxm_in
        obtain ⟨hp0, _, _, _⟩ := (hCellIff x_plus).mp hxp_in
        rw [hxm_bary.2.1] at hm1
        rw [hxm_bary.2.2.1] at hm2
        rw [hxm_bary.2.2.2.1] at hm3
        rw [hxp_bary.1] at hp0
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · intro hx
        exact hOT_sub_int hx
    have hNonempty : (interior (polyCellSet (tetCell T))).Nonempty := by
      let c_T : R3 := (1 / 4 : ℝ) • T.1 + (1 / 4 : ℝ) • T.2.1 +
        (1 / 4 : ℝ) • T.2.2.1 + (1 / 4 : ℝ) • T.2.2.2
      obtain ⟨hc0, hc1, hc2, hc3, _⟩ :=
        hUniqueAndAff (1 / 4) (1 / 4) (1 / 4) (1 / 4) (by norm_num)
      refine ⟨c_T, (hIntIff c_T).mpr ?_⟩
      dsimp only [c_T]
      rw [hc0, hc1, hc2, hc3]
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    exact ⟨hCellIff, hIntIff, hNonempty, hUniqueAndAff, hReconstruct⟩

  have hStaticPrism : ∀ (X : Set (ℝ × ℝ)) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (z_a z_b : ℝ),
      tris ≠ [] →
      (∀ t ∈ tris, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) →
      List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) tris →
      (⋃ t ∈ tris, triHull2D t) = X →
      z_a < z_b →
      ∃ L_ext : List (Tet3 × Tet3),
        L_ext ≠ [] ∧
        (∀ p ∈ L_ext, 0 < tetDet p.1 ∧ 0 < tetDet p.2) ∧
        IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ X ∧ z_a ≤ x 2 ∧ x 2 ≤ z_b}
          (L_ext.map (fun p => tetCell p.1)) ∧
        IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ X ∧ z_a ≤ x 2 ∧ x 2 ≤ z_b}
          (L_ext.map (fun p => tetCell p.2)) ∧
        (∀ p ∈ L_ext, ∀ x : R3,
          tetAffineMap p.1 p.2 x = x ∧ tetAffineMap p.2 p.1 x = x) := by
    intro X tris z_a z_b hTrisNe hDet2 hPW hCov2D hz
    have hdz_pos : 0 < z_b - z_a := by linarith
    have hdz_ne : z_b - z_a ≠ 0 := ne_of_gt hdz_pos
    have hZBounds : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β = 1 →
        z_a ≤ α * z_a + β * z_b ∧ α * z_a + β * z_b ≤ z_b := by
      intro α β hα hβ hαβ
      have h1 : 0 ≤ β * (z_b - z_a) := mul_nonneg hβ (le_of_lt hdz_pos)
      have h2 : 0 ≤ α * (z_b - z_a) := mul_nonneg hα (le_of_lt hdz_pos)
      have hα_eq : α = 1 - β := by linarith
      have hβ_eq : β = 1 - α := by linarith
      refine ⟨?_, ?_⟩
      · rw [hα_eq]; linarith
      · rw [hβ_eq]; linarith

    have hTriHullBary : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
        p ∈ triHull2D t ↔
          ∃ c₀ c₁ c₂ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₀ + c₁ + c₂ = 1 ∧
            p = c₀ • t.1 + c₁ • t.2.1 + c₂ • t.2.2 := by
      intro t p
      constructor
      · intro hp
        let S_t : Set (ℝ × ℝ) :=
          {q | ∃ c₀ c₁ c₂ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₀ + c₁ + c₂ = 1 ∧
            q = c₀ • t.1 + c₁ • t.2.1 + c₂ • t.2.2}
        have hSub : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆ S_t := by
          rintro q (rfl | rfl | rfl)
          · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        have hConv : Convex ℝ S_t := by
          rintro x ⟨c₀, c₁, c₂, hc0, hc1, hc2, hcsum, rfl⟩
            y ⟨d₀, d₁, d₂, hd0, hd1, hd2, hdsum, rfl⟩ a b ha hb hab
          refine ⟨a * c₀ + b * d₀, a * c₁ + b * d₁, a * c₂ + b * d₂,
            by positivity, by positivity, by positivity,
            by nlinarith, ?_⟩
          ext <;> simp <;> ring
        exact convexHull_min hSub hConv hp
      · rintro ⟨c₀, c₁, c₂, hc0, hc1, hc2, hcsum, rfl⟩
        let w : Fin 3 → ℝ := ![c₀, c₁, c₂]
        let z : Fin 3 → ℝ × ℝ := ![t.1, t.2.1, t.2.2]
        have hmem : ∑ i : Fin 3, w i • z i ∈ triHull2D t := by
          refine (convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ))).sum_mem ?_ ?_ ?_
          · intro i _
            fin_cases i <;> simpa [w]
          · rw [Fin.sum_univ_three]
            dsimp [w]
            linarith
          · intro i _
            fin_cases i <;> exact subset_convexHull ℝ _ (by simp [z])
        rw [Fin.sum_univ_three] at hmem
        simpa [w, z, add_assoc] using hmem

    have hBary2DUnique : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
        ∀ c₀ c₁ c₂ d₀ d₁ d₂ : ℝ,
          c₀ + c₁ + c₂ = 1 →
          d₀ + d₁ + d₂ = 1 →
          c₀ • t.1 + c₁ • t.2.1 + c₂ • t.2.2 = d₀ • t.1 + d₁ • t.2.1 + d₂ • t.2.2 →
          c₀ = d₀ ∧ c₁ = d₁ ∧ c₂ = d₂ := by
      intro t hΔ c₀ c₁ c₂ d₀ d₁ d₂ hcsum hdsum hpeq
      let p := c₀ • t.1 + c₁ • t.2.1 + c₂ • t.2.2
      have hc₀ : c₀ = 1 - c₁ - c₂ := by linarith
      have hd₀ : d₀ = 1 - d₁ - d₂ := by linarith
      have hc1_det : det2D (p - t.1) (t.2.2 - t.1) = c₁ * det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
        dsimp only [p]; rw [hc₀]; simp [det2D]; ring
      have hd1_det : det2D (p - t.1) (t.2.2 - t.1) = d₁ * det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
        dsimp only [p]; rw [hpeq, hd₀]; simp [det2D]; ring
      have hc2_det : det2D (t.2.1 - t.1) (p - t.1) = c₂ * det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
        dsimp only [p]; rw [hc₀]; simp [det2D]; ring
      have hd2_det : det2D (t.2.1 - t.1) (p - t.1) = d₂ * det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
        dsimp only [p]; rw [hpeq, hd₀]; simp [det2D]; ring
      have h1 : c₁ = d₁ := by nlinarith
      have h2 : c₂ = d₂ := by nlinarith
      exact ⟨by linarith, h1, h2⟩

    have hStrictTriInt2D : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
        ∀ c₀ c₁ c₂ : ℝ, 0 < c₀ → 0 < c₁ → 0 < c₂ → c₀ + c₁ + c₂ = 1 →
          c₀ • t.1 + c₁ • t.2.1 + c₂ • t.2.2 ∈ triInt2D t := by
      intro t hΔ c₀ c₁ c₂ hc0 hc1 hc2 hcsum
      refine ⟨(hTriHullBary t _).mpr ⟨c₀, c₁, c₂, le_of_lt hc0, le_of_lt hc1, le_of_lt hc2,
        hcsum, rfl⟩, ?_⟩
      rintro ((hseg12 | hseg23) | hseg31)
      · rw [segment_eq_image] at hseg12
        rcases hseg12 with ⟨θ, _, hpeq⟩
        have hpeq' : c₀ • t.1 + c₁ • t.2.1 + c₂ • t.2.2 =
            (1 - θ) • t.1 + θ • t.2.1 + (0 : ℝ) • t.2.2 := by
          rw [zero_smul, add_zero, ← hpeq]
        have hu := hBary2DUnique t hΔ c₀ c₁ c₂ (1 - θ) θ 0 hcsum (by ring) hpeq'
        linarith [hu.2.2]
      · rw [segment_eq_image] at hseg23
        rcases hseg23 with ⟨θ, _, hpeq⟩
        have hpeq' : c₀ • t.1 + c₁ • t.2.1 + c₂ • t.2.2 =
            (0 : ℝ) • t.1 + (1 - θ) • t.2.1 + θ • t.2.2 := by
          rw [zero_smul, zero_add, ← hpeq]
        have hu := hBary2DUnique t hΔ c₀ c₁ c₂ 0 (1 - θ) θ hcsum (by ring) hpeq'
        linarith [hu.1]
      · rw [segment_eq_image] at hseg31
        rcases hseg31 with ⟨θ, _, hpeq⟩
        have hpeq' : c₀ • t.1 + c₁ • t.2.1 + c₂ • t.2.2 =
            θ • t.1 + (0 : ℝ) • t.2.1 + (1 - θ) • t.2.2 := by
          ext <;> [have h := congrArg Prod.fst hpeq; have h := congrArg Prod.snd hpeq] <;>
            dsimp at h ⊢ <;> linarith
        have hu := hBary2DUnique t hΔ c₀ c₁ c₂ θ 0 (1 - θ) hcsum (by ring) hpeq'
        linarith [hu.2.1]

    let T₁ : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → Tet3 := fun t =>
      (liftPt2D z_a t.1, liftPt2D z_a t.2.1, liftPt2D z_a t.2.2, liftPt2D z_b t.2.2)
    let T₂ : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → Tet3 := fun t =>
      (liftPt2D z_a t.1, liftPt2D z_a t.2.1, liftPt2D z_b t.2.2, liftPt2D z_b t.2.1)
    let T₃ : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → Tet3 := fun t =>
      (liftPt2D z_a t.1, liftPt2D z_b t.1, liftPt2D z_b t.2.1, liftPt2D z_b t.2.2)
    let prism3 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → List (Tet3 × Tet3) := fun t =>
      [(T₁ t, T₁ t), (T₂ t, T₂ t), (T₃ t, T₃ t)]
    let cell3 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → List PolyCell3 := fun t =>
      [tetCell (T₁ t), tetCell (T₂ t), tetCell (T₃ t)]
    let L_ext : List (Tet3 × Tet3) := tris.flatMap prism3

    have hPrismDet : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        tetDet (T₁ t) = (z_b - z_a) * det2D (t.2.1 - t.1) (t.2.2 - t.1) ∧
        tetDet (T₂ t) = (z_b - z_a) * det2D (t.2.1 - t.1) (t.2.2 - t.1) ∧
        tetDet (T₃ t) = (z_b - z_a) * det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
      intro t
      dsimp only [T₁, T₂, T₃, tetDet, det3Vec, det2D]
      simp only [hSubC, hLift0, hLift1, hLift2, Prod.fst_sub, Prod.snd_sub]
      exact ⟨by ring, by ring, by ring⟩

    have hPrismDetPos : ∀ t ∈ tris,
        0 < tetDet (T₁ t) ∧ 0 < tetDet (T₂ t) ∧ 0 < tetDet (T₃ t) := by
      intro t ht
      have hpos : 0 < (z_b - z_a) * det2D (t.2.1 - t.1) (t.2.2 - t.1) :=
        mul_pos hdz_pos (hDet2 t ht)
      obtain ⟨hd1, hd2, hd3⟩ := hPrismDet t
      exact ⟨hd1 ▸ hpos, hd2 ▸ hpos, hd3 ▸ hpos⟩

    have hLext_ne : L_ext ≠ [] := by
      cases tris with
      | nil => exact absurd rfl hTrisNe
      | cons t₀ ts => simp [L_ext, prism3]

    have hLext_mem : ∀ p ∈ L_ext, ∃ t ∈ tris,
        p = (T₁ t, T₁ t) ∨ p = (T₂ t, T₂ t) ∨ p = (T₃ t, T₃ t) := by
      intro p hp
      rcases List.mem_flatMap.mp hp with ⟨t, ht, hp3⟩
      simp only [prism3, List.mem_cons, List.not_mem_nil, or_false] at hp3
      exact ⟨t, ht, hp3⟩

    have hLext_dets : ∀ p ∈ L_ext, 0 < tetDet p.1 ∧ 0 < tetDet p.2 := by
      intro p hp
      obtain ⟨t, ht, hp_cases⟩ := hLext_mem p hp
      obtain ⟨hd1, hd2, hd3⟩ := hPrismDetPos t ht
      rcases hp_cases with rfl | rfl | rfl
      · exact ⟨hd1, hd1⟩
      · exact ⟨hd2, hd2⟩
      · exact ⟨hd3, hd3⟩

    have hLext_id : ∀ p ∈ L_ext, ∀ x : R3,
        tetAffineMap p.1 p.2 x = x ∧ tetAffineMap p.2 p.1 x = x := by
      intro p hp x
      obtain ⟨t, ht, hp_cases⟩ := hLext_mem p hp
      have hSelfId : ∀ T : Tet3, 0 < tetDet T → tetAffineMap T T x = x := by
        intro T hDT
        obtain ⟨_, _, _, hUniq, hRec⟩ := hTetBary T T hDT
        have hsum : tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 := by
          dsimp only [tetBary0]; ring
        have haff := (hUniq (tetBary0 T x) (tetBary1 T x) (tetBary2 T x) (tetBary3 T x) hsum).2.2.2.2
        rw [← hRec x] at haff
        exact haff
      obtain ⟨hd1, hd2, hd3⟩ := hPrismDetPos t ht
      rcases hp_cases with rfl | rfl | rfl
      · exact ⟨hSelfId (T₁ t) hd1, hSelfId (T₁ t) hd1⟩
      · exact ⟨hSelfId (T₂ t) hd2, hSelfId (T₂ t) hd2⟩
      · exact ⟨hSelfId (T₃ t) hd3, hSelfId (T₃ t) hd3⟩

    have hMap1 : L_ext.map (fun p => tetCell p.1) = tris.flatMap cell3 := by
      simp [L_ext, prism3, cell3, List.map_flatMap]
    have hMap2 : L_ext.map (fun p => tetCell p.2) = tris.flatMap cell3 := by
      simp [L_ext, prism3, cell3, List.map_flatMap]

    have hFlatLen : ∀ l : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        (l.flatMap cell3).length = 3 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, cell3, ih]; omega

    have hFlatGet : ∀ (l : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (k : ℕ)
        (hk : k < (l.flatMap cell3).length),
        ∃ (hq : k / 3 < l.length) (hr : k % 3 < 3),
          (l.flatMap cell3)[k]'hk = (cell3 (l[k / 3]'hq))[k % 3]'hr := by
      intro l
      induction l with
      | nil =>
        intro k hk
        simp at hk
      | cons a as ih =>
        intro k hk
        have hk_len : k < 3 * (a :: as).length := by rwa [← hFlatLen]
        have hq : k / 3 < (a :: as).length := by simp at hk_len ⊢; omega
        have hr : k % 3 < 3 := by omega
        refine ⟨hq, hr, ?_⟩
        by_cases hk3 : k < 3
        · have hk_c : k < (cell3 a).length := by simp [cell3]; exact hk3
          have hgetL : ((a :: as).flatMap cell3)[k]'hk = (cell3 a)[k]'hk_c := by
            simp only [List.flatMap_cons]
            exact List.getElem_append_left hk_c
          rw [hgetL]
          have hdiv0 : k / 3 = 0 := by omega
          have hmod : k % 3 = k := by omega
          have ha_eq : (a :: as)[k / 3]'hq = a := by simp [hdiv0]
          simp [ha_eq, hmod]
        · have hge : (cell3 a).length ≤ k := by simp [cell3]; omega
          have hk_sub : k - (cell3 a).length < (as.flatMap cell3).length := by
            simp [cell3, hFlatLen] at hk_len ⊢; omega
          have hgetR : ((a :: as).flatMap cell3)[k]'hk =
              (as.flatMap cell3)[k - (cell3 a).length]'hk_sub := by
            simp only [List.flatMap_cons]
            exact List.getElem_append_right hge
          rw [hgetR]
          obtain ⟨hq', hr', hih⟩ := ih (k - (cell3 a).length) hk_sub
          rw [hih]
          have hlen_a : (cell3 a).length = 3 := by simp [cell3]
          have hdiv_eq : (k - (cell3 a).length) / 3 + 1 = k / 3 := by rw [hlen_a]; omega
          have hmod_eq : (k - (cell3 a).length) % 3 = k % 3 := by rw [hlen_a]; omega
          have has_eq : (a :: as)[k / 3]'hq = as[(k - (cell3 a).length) / 3]'hq' := by
            have hc : (a :: as)[k / 3]'hq =
                (a :: as)[(k - (cell3 a).length) / 3 + 1]'(by omega) := by
              congr 1; exact hdiv_eq.symm
            rw [hc]
            rfl
          have hc2 : (cell3 (as[(k - (cell3 a).length) / 3]'hq'))[(k - (cell3 a).length) % 3]'hr' =
              (cell3 ((a :: as)[k / 3]'hq))[k % 3]'hr := by
            simp only [has_eq, hmod_eq]
          exact hc2

    have hCell3Int : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)), t ∈ tris →
        ∀ (r : ℕ) (hr : r < 3) (x : R3),
          x ∈ interior (polyCellSet ((cell3 t)[r]'hr)) →
          ∃ c₀ c₁ c₂ : ℝ,
            0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ c₀ + c₁ + c₂ = 1 ∧
            (x 0, x 1) = c₀ • t.1 + c₁ • t.2.1 + c₂ • t.2.2 ∧
            (x 0, x 1) ∈ triInt2D t ∧
            (let lam := (x 2 - z_a) / (z_b - z_a)
             (r = 0 → 0 < lam ∧ lam < c₂) ∧
             (r = 1 → c₂ < lam ∧ lam < c₁ + c₂) ∧
             (r = 2 → c₁ + c₂ < lam ∧ lam < 1)) := by
      intro t ht r hr x hx
      obtain ⟨hd1, hd2, hd3⟩ := hPrismDetPos t ht
      have hΔ : 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := hDet2 t ht
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · change x ∈ interior (polyCellSet (tetCell (T₁ t))) at hx
        obtain ⟨_, hInt, _, _, hRec⟩ := hTetBary (T₁ t) (T₁ t) hd1
        obtain ⟨hb0, hb1, hb2, hb3⟩ := (hInt x).mp hx
        set b₀ := tetBary0 (T₁ t) x
        set b₁ := tetBary1 (T₁ t) x
        set b₂ := tetBary2 (T₁ t) x
        set b₃ := tetBary3 (T₁ t) x
        have hbsum : b₀ + b₁ + b₂ + b₃ = 1 := by dsimp only [b₀, b₁, b₂, b₃, tetBary0]; ring
        have hrec_eq : x = b₀ • liftPt2D z_a t.1 + b₁ • liftPt2D z_a t.2.1 +
            b₂ • liftPt2D z_a t.2.2 + b₃ • liftPt2D z_b t.2.2 := hRec x
        let c₀ := b₀
        let c₁ := b₁
        let c₂ := b₂ + b₃
        have hxy : (x 0, x 1) = c₀ • t.1 + c₁ • t.2.1 + c₂ • t.2.2 := by
          have hx0 := congrArg (fun w : R3 => w 0) hrec_eq
          have hx1 := congrArg (fun w : R3 => w 1) hrec_eq
          simp only [hAddC, hSmulC, hLift0, hLift1] at hx0 hx1
          ext <;> dsimp only [c₀, c₁, c₂, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith
        have hz2 : x 2 = z_a + b₃ * (z_b - z_a) := by
          have hx2 := congrArg (fun w : R3 => w 2) hrec_eq
          simp only [hAddC, hSmulC, hLift2] at hx2
          have hb0_eq : b₀ = 1 - b₁ - b₂ - b₃ := by linarith
          rw [hx2, hb0_eq]; ring
        have hlam : (x 2 - z_a) / (z_b - z_a) = b₃ := by
          rw [hz2, add_sub_cancel_left, mul_div_cancel_right₀ _ hdz_ne]
        have hc_sum : c₀ + c₁ + c₂ = 1 := by dsimp only [c₀, c₁, c₂]; linarith
        refine ⟨c₀, c₁, c₂, hb0, hb1, by dsimp only [c₂]; linarith, hc_sum, hxy,
          hxy ▸ hStrictTriInt2D t hΔ c₀ c₁ c₂ hb0 hb1 (by dsimp only [c₂]; linarith) hc_sum, ?_⟩
        dsimp only
        rw [hlam]
        exact ⟨fun _ => ⟨hb3, by dsimp only [c₂]; linarith⟩,
          fun h => by omega, fun h => by omega⟩
      · change x ∈ interior (polyCellSet (tetCell (T₂ t))) at hx
        obtain ⟨_, hInt, _, _, hRec⟩ := hTetBary (T₂ t) (T₂ t) hd2
        obtain ⟨hb0, hb1, hb2, hb3⟩ := (hInt x).mp hx
        set b₀ := tetBary0 (T₂ t) x
        set b₁ := tetBary1 (T₂ t) x
        set b₂ := tetBary2 (T₂ t) x
        set b₃ := tetBary3 (T₂ t) x
        have hbsum : b₀ + b₁ + b₂ + b₃ = 1 := by dsimp only [b₀, b₁, b₂, b₃, tetBary0]; ring
        have hrec_eq : x = b₀ • liftPt2D z_a t.1 + b₁ • liftPt2D z_a t.2.1 +
            b₂ • liftPt2D z_b t.2.2 + b₃ • liftPt2D z_b t.2.1 := hRec x
        let c₀ := b₀
        let c₁ := b₁ + b₃
        let c₂ := b₂
        have hxy : (x 0, x 1) = c₀ • t.1 + c₁ • t.2.1 + c₂ • t.2.2 := by
          have hx0 := congrArg (fun w : R3 => w 0) hrec_eq
          have hx1 := congrArg (fun w : R3 => w 1) hrec_eq
          simp only [hAddC, hSmulC, hLift0, hLift1] at hx0 hx1
          ext <;> dsimp only [c₀, c₁, c₂, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith
        have hz2 : x 2 = z_a + (b₂ + b₃) * (z_b - z_a) := by
          have hx2 := congrArg (fun w : R3 => w 2) hrec_eq
          simp only [hAddC, hSmulC, hLift2] at hx2
          have hb0_eq : b₀ = 1 - b₁ - b₂ - b₃ := by linarith
          rw [hx2, hb0_eq]; ring
        have hlam : (x 2 - z_a) / (z_b - z_a) = b₂ + b₃ := by
          rw [hz2, add_sub_cancel_left, mul_div_cancel_right₀ _ hdz_ne]
        have hc_sum : c₀ + c₁ + c₂ = 1 := by dsimp only [c₀, c₁, c₂]; linarith
        refine ⟨c₀, c₁, c₂, hb0, by dsimp only [c₁]; linarith, hb2, hc_sum, hxy,
          hxy ▸ hStrictTriInt2D t hΔ c₀ c₁ c₂ hb0 (by dsimp only [c₁]; linarith) hb2 hc_sum, ?_⟩
        dsimp only
        rw [hlam]
        exact ⟨fun h => by omega,
          fun _ => ⟨by dsimp only [c₂]; linarith, by dsimp only [c₁, c₂]; linarith⟩,
          fun h => by omega⟩
      · change x ∈ interior (polyCellSet (tetCell (T₃ t))) at hx
        obtain ⟨_, hInt, _, _, hRec⟩ := hTetBary (T₃ t) (T₃ t) hd3
        obtain ⟨hb0, hb1, hb2, hb3⟩ := (hInt x).mp hx
        set b₀ := tetBary0 (T₃ t) x
        set b₁ := tetBary1 (T₃ t) x
        set b₂ := tetBary2 (T₃ t) x
        set b₃ := tetBary3 (T₃ t) x
        have hbsum : b₀ + b₁ + b₂ + b₃ = 1 := by dsimp only [b₀, b₁, b₂, b₃, tetBary0]; ring
        have hrec_eq : x = b₀ • liftPt2D z_a t.1 + b₁ • liftPt2D z_b t.1 +
            b₂ • liftPt2D z_b t.2.1 + b₃ • liftPt2D z_b t.2.2 := hRec x
        let c₀ := b₀ + b₁
        let c₁ := b₂
        let c₂ := b₃
        have hxy : (x 0, x 1) = c₀ • t.1 + c₁ • t.2.1 + c₂ • t.2.2 := by
          have hx0 := congrArg (fun w : R3 => w 0) hrec_eq
          have hx1 := congrArg (fun w : R3 => w 1) hrec_eq
          simp only [hAddC, hSmulC, hLift0, hLift1] at hx0 hx1
          ext <;> dsimp only [c₀, c₁, c₂, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith
        have hz2 : x 2 = z_a + (b₁ + b₂ + b₃) * (z_b - z_a) := by
          have hx2 := congrArg (fun w : R3 => w 2) hrec_eq
          simp only [hAddC, hSmulC, hLift2] at hx2
          have hb0_eq : b₀ = 1 - b₁ - b₂ - b₃ := by linarith
          rw [hx2, hb0_eq]; ring
        have hlam : (x 2 - z_a) / (z_b - z_a) = b₁ + b₂ + b₃ := by
          rw [hz2, add_sub_cancel_left, mul_div_cancel_right₀ _ hdz_ne]
        have hc_sum : c₀ + c₁ + c₂ = 1 := by dsimp only [c₀, c₁, c₂]; linarith
        refine ⟨c₀, c₁, c₂, by dsimp only [c₀]; linarith, hb2, hb3, hc_sum, hxy,
          hxy ▸ hStrictTriInt2D t hΔ c₀ c₁ c₂ (by dsimp only [c₀]; linarith) hb2 hb3 hc_sum, ?_⟩
        dsimp only
        rw [hlam]
        exact ⟨fun h => by omega, fun h => by omega,
          fun _ => ⟨by dsimp only [c₁, c₂]; linarith, by linarith⟩⟩

    have hPart : IsPolyCellPartition
        {x : R3 | (x 0, x 1) ∈ X ∧ z_a ≤ x 2 ∧ x 2 ≤ z_b} (tris.flatMap cell3) := by
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_flatMap.mp hH with ⟨t, ht, hH3⟩
        obtain ⟨hd1, hd2, hd3⟩ := hPrismDetPos t ht
        simp only [cell3, List.mem_cons, List.not_mem_nil, or_false] at hH3
        rcases hH3 with rfl | rfl | rfl
        · exact (hTetBary (T₁ t) (T₁ t) hd1).2.2.1
        · exact (hTetBary (T₂ t) (T₂ t) hd2).2.2.1
        · exact (hTetBary (T₃ t) (T₃ t) hd3).2.2.1
      · intro i j hij
        rw [Set.disjoint_left]
        intro x hxi hxj
        obtain ⟨hq1, hr1, hget1⟩ := hFlatGet tris i.val i.isLt
        obtain ⟨hq2, hr2, hget2⟩ := hFlatGet tris j.val j.isLt
        change x ∈ interior (polyCellSet ((tris.flatMap cell3)[i.val]'i.isLt)) at hxi
        change x ∈ interior (polyCellSet ((tris.flatMap cell3)[j.val]'j.isLt)) at hxj
        rw [hget1] at hxi
        rw [hget2] at hxj
        obtain ⟨c₀, c₁, c₂, _, hc1_pos, _, hcsum, hxy1, hint1, hlam1⟩ :=
          hCell3Int (tris[i.val / 3]'hq1) (List.getElem_mem _) (i.val % 3) hr1 x hxi
        obtain ⟨d₀, d₁, d₂, _, _, _, hdsum, hxy2, hint2, hlam2⟩ :=
          hCell3Int (tris[j.val / 3]'hq2) (List.getElem_mem _) (j.val % 3) hr2 x hxj
        by_cases hq_eq : i.val / 3 = j.val / 3
        · have hr_ne : i.val % 3 ≠ j.val % 3 := by
            intro hmod_eq
            apply hij
            ext
            omega
          have ht_eq : tris[j.val / 3]'hq2 = tris[i.val / 3]'hq1 := by congr 1; exact hq_eq.symm
          rw [ht_eq] at hxy2
          have hΔ := hDet2 (tris[i.val / 3]'hq1) (List.getElem_mem _)
          obtain ⟨_, hd1_eq, hd2_eq⟩ :=
            hBary2DUnique _ hΔ c₀ c₁ c₂ d₀ d₁ d₂ hcsum hdsum (hxy1.symm.trans hxy2)
          subst hd1_eq; subst hd2_eq
          dsimp only at hlam1 hlam2
          rcases (show i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 by omega) with hi0 | hi1 | hi2 <;>
          rcases (show j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 by omega) with hj0 | hj1 | hj2
          · exact hr_ne (hi0.trans hj0.symm)
          · linarith [hlam1.1 hi0, hlam2.2.1 hj1]
          · linarith [hlam1.1 hi0, hlam2.2.2 hj2]
          · linarith [hlam1.2.1 hi1, hlam2.1 hj0]
          · exact hr_ne (hi1.trans hj1.symm)
          · linarith [hlam1.2.1 hi1, hlam2.2.2 hj2]
          · linarith [hlam1.2.2 hi2, hlam2.1 hj0]
          · linarith [hlam1.2.2 hi2, hlam2.2.1 hj1]
          · exact hr_ne (hi2.trans hj2.symm)
        · have hPW_get := List.pairwise_iff_getElem.mp hPW
          rcases Nat.lt_or_gt_of_ne hq_eq with hlt | hgt
          · exact Set.disjoint_left.mp (hPW_get (i.val / 3) (j.val / 3) hq1 hq2 hlt) hint1 hint2
          · exact Set.disjoint_left.mp (hPW_get (j.val / 3) (i.val / 3) hq2 hq1 hgt) hint2 hint1
      · ext x
        simp only [Set.mem_ofPred_eq, List.mem_flatMap]
        constructor
        · rintro ⟨hxX, hza, hzb⟩
          rw [← hCov2D] at hxX
          simp only [Set.mem_iUnion] at hxX
          rcases hxX with ⟨t, ht, hxt⟩
          obtain ⟨hd1, hd2, hd3⟩ := hPrismDetPos t ht
          obtain ⟨c₀, c₁, c₂, hc0, hc1, hc2, hcsum, hxy⟩ := (hTriHullBary t (x 0, x 1)).mp hxt
          have hx0 : x 0 = c₀ * t.1.1 + c₁ * t.2.1.1 + c₂ * t.2.2.1 :=
            congrArg Prod.fst hxy
          have hx1 : x 1 = c₀ * t.1.2 + c₁ * t.2.1.2 + c₂ * t.2.2.2 :=
            congrArg Prod.snd hxy
          let lam : ℝ := (x 2 - z_a) / (z_b - z_a)
          have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hdz_pos)
          have hlam1 : lam ≤ 1 := (div_le_one hdz_pos).mpr (by linarith)
          have hz_lam : (1 - lam) * z_a + lam * z_b = x 2 := by
            dsimp only [lam]
            field_simp [hdz_ne]
            ring
          have hc0' : c₀ = 1 - c₁ - c₂ := by linarith
          by_cases hcase1 : lam ≤ c₂
          · have hx_eq : x = c₀ • (T₁ t).1 + c₁ • (T₁ t).2.1 +
                (c₂ - lam) • (T₁ t).2.2.1 + lam • (T₁ t).2.2.2 := by
              apply hEqR3 <;> simp only [T₁, hAddC, hSmulC, hLift0, hLift1, hLift2]
              · rw [hx0]; ring
              · rw [hx1]; ring
              · rw [← hz_lam, hc0']; ring
            obtain ⟨hCell, _, _, hUniq, _⟩ := hTetBary (T₁ t) (T₁ t) hd1
            obtain ⟨hb0, hb1, hb2, hb3, _⟩ :=
              hUniq c₀ c₁ (c₂ - lam) lam (by linarith)
            rw [← hx_eq] at hb0 hb1 hb2 hb3
            refine ⟨tetCell (T₁ t), ⟨t, ht, by simp [cell3]⟩, (hCell x).mpr ?_⟩
            rw [hb0, hb1, hb2, hb3]
            exact ⟨hc0, hc1, by linarith, hlam0⟩
          · by_cases hcase2 : lam ≤ c₁ + c₂
            · have hx_eq : x = c₀ • (T₂ t).1 + (c₁ + c₂ - lam) • (T₂ t).2.1 +
                  c₂ • (T₂ t).2.2.1 + (lam - c₂) • (T₂ t).2.2.2 := by
                apply hEqR3 <;> simp only [T₂, hAddC, hSmulC, hLift0, hLift1, hLift2]
                · rw [hx0]; ring
                · rw [hx1]; ring
                · rw [← hz_lam, hc0']; ring
              obtain ⟨hCell, _, _, hUniq, _⟩ := hTetBary (T₂ t) (T₂ t) hd2
              obtain ⟨hb0, hb1, hb2, hb3, _⟩ :=
                hUniq c₀ (c₁ + c₂ - lam) c₂ (lam - c₂) (by linarith)
              rw [← hx_eq] at hb0 hb1 hb2 hb3
              refine ⟨tetCell (T₂ t), ⟨t, ht, by simp [cell3]⟩, (hCell x).mpr ?_⟩
              rw [hb0, hb1, hb2, hb3]
              exact ⟨hc0, by linarith, hc2, by linarith⟩
            · have hx_eq : x = (1 - lam) • (T₃ t).1 + (lam - c₁ - c₂) • (T₃ t).2.1 +
                  c₁ • (T₃ t).2.2.1 + c₂ • (T₃ t).2.2.2 := by
                apply hEqR3 <;> simp only [T₃, hAddC, hSmulC, hLift0, hLift1, hLift2]
                · rw [hx0, hc0']; ring
                · rw [hx1, hc0']; ring
                · rw [← hz_lam]; ring
              obtain ⟨hCell, _, _, hUniq, _⟩ := hTetBary (T₃ t) (T₃ t) hd3
              obtain ⟨hb0, hb1, hb2, hb3, _⟩ :=
                hUniq (1 - lam) (lam - c₁ - c₂) c₁ c₂ (by ring)
              rw [← hx_eq] at hb0 hb1 hb2 hb3
              refine ⟨tetCell (T₃ t), ⟨t, ht, by simp [cell3]⟩, (hCell x).mpr ?_⟩
              rw [hb0, hb1, hb2, hb3]
              exact ⟨by linarith, by linarith, hc1, hc2⟩
        · rintro ⟨H, ⟨t, ht, hH3⟩, hxH⟩
          obtain ⟨hd1, hd2, hd3⟩ := hPrismDetPos t ht
          have ht_sub : triHull2D t ⊆ X := by
            rw [← hCov2D]
            intro q hq
            exact Set.mem_biUnion ht hq
          simp only [cell3, List.mem_cons, List.not_mem_nil, or_false] at hH3
          rcases hH3 with rfl | rfl | rfl
          · obtain ⟨hCell, _, _, _, hRec⟩ := hTetBary (T₁ t) (T₁ t) hd1
            obtain ⟨hb0, hb1, hb2, hb3⟩ := (hCell x).mp hxH
            set b₀ := tetBary0 (T₁ t) x
            set b₁ := tetBary1 (T₁ t) x
            set b₂ := tetBary2 (T₁ t) x
            set b₃ := tetBary3 (T₁ t) x
            have hbsum : b₀ + b₁ + b₂ + b₃ = 1 := by dsimp only [b₀, b₁, b₂, b₃, tetBary0]; ring
            have hrec_eq : x = b₀ • liftPt2D z_a t.1 + b₁ • liftPt2D z_a t.2.1 +
                b₂ • liftPt2D z_a t.2.2 + b₃ • liftPt2D z_b t.2.2 := hRec x
            have hxy : (x 0, x 1) = b₀ • t.1 + b₁ • t.2.1 + (b₂ + b₃) • t.2.2 := by
              have hx0 := congrArg (fun w : R3 => w 0) hrec_eq
              have hx1 := congrArg (fun w : R3 => w 1) hrec_eq
              simp only [hAddC, hSmulC, hLift0, hLift1] at hx0 hx1
              ext <;> dsimp <;> linarith
            have hz2 : x 2 = (b₀ + b₁ + b₂) * z_a + b₃ * z_b := by
              have hx2 := congrArg (fun w : R3 => w 2) hrec_eq
              simp only [hAddC, hSmulC, hLift2] at hx2
              rw [hx2]; ring
            obtain ⟨hz_lo, hz_hi⟩ := hZBounds (b₀ + b₁ + b₂) b₃ (by linarith) hb3 (by linarith)
            rw [← hz2] at hz_lo hz_hi
            exact ⟨ht_sub ((hTriHullBary t _).mpr ⟨_, _, _, hb0, hb1, by linarith,
              by linarith, hxy⟩), hz_lo, hz_hi⟩
          · obtain ⟨hCell, _, _, _, hRec⟩ := hTetBary (T₂ t) (T₂ t) hd2
            obtain ⟨hb0, hb1, hb2, hb3⟩ := (hCell x).mp hxH
            set b₀ := tetBary0 (T₂ t) x
            set b₁ := tetBary1 (T₂ t) x
            set b₂ := tetBary2 (T₂ t) x
            set b₃ := tetBary3 (T₂ t) x
            have hbsum : b₀ + b₁ + b₂ + b₃ = 1 := by dsimp only [b₀, b₁, b₂, b₃, tetBary0]; ring
            have hrec_eq : x = b₀ • liftPt2D z_a t.1 + b₁ • liftPt2D z_a t.2.1 +
                b₂ • liftPt2D z_b t.2.2 + b₃ • liftPt2D z_b t.2.1 := hRec x
            have hxy : (x 0, x 1) = b₀ • t.1 + (b₁ + b₃) • t.2.1 + b₂ • t.2.2 := by
              have hx0 := congrArg (fun w : R3 => w 0) hrec_eq
              have hx1 := congrArg (fun w : R3 => w 1) hrec_eq
              simp only [hAddC, hSmulC, hLift0, hLift1] at hx0 hx1
              ext <;> dsimp <;> linarith
            have hz2 : x 2 = (b₀ + b₁) * z_a + (b₂ + b₃) * z_b := by
              have hx2 := congrArg (fun w : R3 => w 2) hrec_eq
              simp only [hAddC, hSmulC, hLift2] at hx2
              rw [hx2]; ring
            obtain ⟨hz_lo, hz_hi⟩ := hZBounds (b₀ + b₁) (b₂ + b₃) (by linarith) (by linarith)
              (by linarith)
            rw [← hz2] at hz_lo hz_hi
            exact ⟨ht_sub ((hTriHullBary t _).mpr ⟨_, _, _, hb0, by linarith, hb2,
              by linarith, hxy⟩), hz_lo, hz_hi⟩
          · obtain ⟨hCell, _, _, _, hRec⟩ := hTetBary (T₃ t) (T₃ t) hd3
            obtain ⟨hb0, hb1, hb2, hb3⟩ := (hCell x).mp hxH
            set b₀ := tetBary0 (T₃ t) x
            set b₁ := tetBary1 (T₃ t) x
            set b₂ := tetBary2 (T₃ t) x
            set b₃ := tetBary3 (T₃ t) x
            have hbsum : b₀ + b₁ + b₂ + b₃ = 1 := by dsimp only [b₀, b₁, b₂, b₃, tetBary0]; ring
            have hrec_eq : x = b₀ • liftPt2D z_a t.1 + b₁ • liftPt2D z_b t.1 +
                b₂ • liftPt2D z_b t.2.1 + b₃ • liftPt2D z_b t.2.2 := hRec x
            have hxy : (x 0, x 1) = (b₀ + b₁) • t.1 + b₂ • t.2.1 + b₃ • t.2.2 := by
              have hx0 := congrArg (fun w : R3 => w 0) hrec_eq
              have hx1 := congrArg (fun w : R3 => w 1) hrec_eq
              simp only [hAddC, hSmulC, hLift0, hLift1] at hx0 hx1
              ext <;> dsimp <;> linarith
            have hz2 : x 2 = b₀ * z_a + (b₁ + b₂ + b₃) * z_b := by
              have hx2 := congrArg (fun w : R3 => w 2) hrec_eq
              simp only [hAddC, hSmulC, hLift2] at hx2
              rw [hx2]; ring
            obtain ⟨hz_lo, hz_hi⟩ := hZBounds b₀ (b₁ + b₂ + b₃) hb0 (by linarith) (by linarith)
            rw [← hz2] at hz_lo hz_hi
            exact ⟨ht_sub ((hTriHullBary t _).mpr ⟨_, _, _, by linarith, hb2, hb3,
              by linarith, hxy⟩), hz_lo, hz_hi⟩

    refine ⟨L_ext, hLext_ne, hLext_dets, ?_, ?_, hLext_id⟩
    · rw [hMap1]; exact hPart
    · rw [hMap2]; exact hPart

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

  refine ⟨hTetBary, hStaticPrism, ?_⟩
  intro R₀ z_a z_b c_k d_k ρ_d ρ_n L_B L_Ω Φ_B Φ_B_inv Φ_Ω Φ_Ω_inv
    hR₀ _hz hdk _hρd _hρn hBk_in
    n_k B_k B_k_open Ω_k
    hLB_ne hLB_det hPartB1 hPartB2 hAffB1 hAffB2
    hLΩ_det hPartΩ1 hPartΩ2 hAffΩ1 hAffΩ2 hSeam hRimΩ

  let X_B : Set R3 := {x : R3 | (x 0, x 1) ∈ B_k ∧ z_a ≤ x 2 ∧ x 2 ≤ z_b}
  let X_Ω : Set R3 := {x : R3 | (x 0, x 1) ∈ Ω_k ∧ z_a ≤ x 2 ∧ x 2 ≤ z_b}

  have hOpen_sub_Bk : B_k_open ⊆ B_k := fun _ hp => ⟨le_of_lt hp.1, le_of_lt hp.2⟩
  have hBk_sub_sq : B_k ⊆ closedSquare2 R₀ := by
    intro p hp
    obtain ⟨h1, h2⟩ := hBk_in p hp
    exact ⟨by linarith, by linarith⟩

  have hBoxEq : box3D R₀ z_a z_b = X_B ∪ X_Ω := by
    ext x
    simp only [box3D, X_B, X_Ω, Ω_k, closedSquare2, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro ⟨hx0, hx1, hza, hzb⟩
      by_cases hxB : (x 0, x 1) ∈ B_k
      · exact Or.inl ⟨hxB, hza, hzb⟩
      · exact Or.inr ⟨⟨⟨hx0, hx1⟩, fun ho => hxB (hOpen_sub_Bk ho)⟩, hza, hzb⟩
    · rintro (⟨hxB, hza, hzb⟩ | ⟨⟨⟨hx0, hx1⟩, _⟩, hza, hzb⟩)
      · obtain ⟨hx0, hx1⟩ := hBk_sub_sq hxB
        exact ⟨hx0, hx1, hza, hzb⟩
      · exact ⟨hx0, hx1, hza, hzb⟩

  have hDisjInt : Disjoint (interior X_B) (interior X_Ω) := by
    rw [Set.disjoint_left]
    intro x hxB hxΩ
    have hNotOpen : (x 0, x 1) ∉ B_k_open := (interior_subset hxΩ).1.2
    obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hxB
    let δ : ℝ := r / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hδ_lt_r : δ < r := by dsimp only [δ]; linarith
    let v_d : R3 := BraidClosure.mkR3 (δ * d_k.1) (δ * d_k.2) 0
    let v_n : R3 := BraidClosure.mkR3 (δ * n_k.1) (δ * n_k.2) 0
    have hvd_norm : ‖v_d‖ = δ := by
      have hsq : ‖v_d‖ ^ 2 = δ ^ 2 := by
        calc ‖v_d‖ ^ 2 = (δ * d_k.1) ^ 2 + (δ * d_k.2) ^ 2 + 0 ^ 2 := hNormMkR3 _ _ _
          _ = δ ^ 2 * (d_k.1 ^ 2 + d_k.2 ^ 2) := by ring
          _ = δ ^ 2 := by rw [hdk, mul_one]
      have hnn : 0 ≤ ‖v_d‖ := norm_nonneg v_d
      nlinarith
    have hvn_norm : ‖v_n‖ = δ := by
      have hsq : ‖v_n‖ ^ 2 = δ ^ 2 := by
        calc ‖v_n‖ ^ 2 = (δ * n_k.1) ^ 2 + (δ * n_k.2) ^ 2 + 0 ^ 2 := hNormMkR3 _ _ _
          _ = δ ^ 2 * (d_k.1 ^ 2 + d_k.2 ^ 2) := by dsimp only [n_k]; ring
          _ = δ ^ 2 := by rw [hdk, mul_one]
      have hnn : 0 ≤ ‖v_n‖ := norm_nonneg v_n
      nlinarith
    have h_pd : x + v_d ∈ X_B := by
      apply interior_subset (hBall ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hvd_norm]
      exact hδ_lt_r
    have h_md : x - v_d ∈ X_B := by
      apply interior_subset (hBall ?_)
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hvd_norm]
      exact hδ_lt_r
    have h_pn : x + v_n ∈ X_B := by
      apply interior_subset (hBall ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hvn_norm]
      exact hδ_lt_r
    have h_mn : x - v_n ∈ X_B := by
      apply interior_subset (hBall ?_)
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hvn_norm]
      exact hδ_lt_r
    let u_x : ℝ := (x 0 - c_k.1) * d_k.1 + (x 1 - c_k.2) * d_k.2
    let v_x : ℝ := (x 0 - c_k.1) * n_k.1 + (x 1 - c_k.2) * n_k.2
    have h_ud_p : |u_x + δ| ≤ ρ_d := by
      have h1 := h_pd.1.1
      have heq : ((x + v_d) 0 - c_k.1) * d_k.1 + ((x + v_d) 1 - c_k.2) * d_k.2 = u_x + δ := by
        dsimp only [v_d, u_x]
        simp only [hAddC, hMk0, hMk1]
        linear_combination δ * hdk
      rwa [heq] at h1
    have h_ud_m : |u_x - δ| ≤ ρ_d := by
      have h1 := h_md.1.1
      have heq : ((x - v_d) 0 - c_k.1) * d_k.1 + ((x - v_d) 1 - c_k.2) * d_k.2 = u_x - δ := by
        dsimp only [v_d, u_x]
        simp only [hSubC, hMk0, hMk1]
        linear_combination -δ * hdk
      rwa [heq] at h1
    have h_vn_p : |v_x + δ| ≤ ρ_n := by
      have h2 := h_pn.1.2
      have heq : ((x + v_n) 0 - c_k.1) * n_k.1 + ((x + v_n) 1 - c_k.2) * n_k.2 = v_x + δ := by
        dsimp only [v_n, v_x, n_k]
        simp only [hAddC, hMk0, hMk1]
        linear_combination δ * hdk
      rwa [heq] at h2
    have h_vn_m : |v_x - δ| ≤ ρ_n := by
      have h2 := h_mn.1.2
      have heq : ((x - v_n) 0 - c_k.1) * n_k.1 + ((x - v_n) 1 - c_k.2) * n_k.2 = v_x - δ := by
        dsimp only [v_n, v_x, n_k]
        simp only [hSubC, hMk0, hMk1]
        linear_combination -δ * hdk
      rwa [heq] at h2
    have hu_lt : |u_x| < ρ_d :=
      abs_lt.mpr ⟨by linarith [(abs_le.mp h_ud_m).1], by linarith [(abs_le.mp h_ud_p).2]⟩
    have hv_lt : |v_x| < ρ_n :=
      abs_lt.mpr ⟨by linarith [(abs_le.mp h_vn_m).1], by linarith [(abs_le.mp h_vn_p).2]⟩
    exact hNotOpen ⟨hu_lt, hv_lt⟩

  let Φ_slab : R3 → R3 := fun x => if (x 0, x 1) ∈ B_k then Φ_B x else Φ_Ω x
  let Φ_slab_inv : R3 → R3 := fun y => if (y 0, y 1) ∈ B_k then Φ_B_inv y else Φ_Ω_inv y

  have hOnB : ∀ x : R3, (x 0, x 1) ∈ B_k → z_a ≤ x 2 → x 2 ≤ z_b →
      Φ_slab x = Φ_B x ∧ Φ_slab_inv x = Φ_B_inv x := by
    intro x hxB _ _
    dsimp only [Φ_slab, Φ_slab_inv]
    rw [ite_eq_left hxB, ite_eq_left hxB]
    exact ⟨rfl, rfl⟩

  have hOnΩ : ∀ x : R3, (x 0, x 1) ∈ Ω_k → z_a ≤ x 2 → x 2 ≤ z_b →
      Φ_slab x = Φ_Ω x ∧ Φ_slab_inv x = Φ_Ω_inv x := by
    intro x hxΩ hza hzb
    by_cases hxB : (x 0, x 1) ∈ B_k
    · dsimp only [Φ_slab, Φ_slab_inv]
      rw [ite_eq_left hxB, ite_eq_left hxB]
      exact hSeam x ⟨hxB, hxΩ.2⟩ hza hzb
    · dsimp only [Φ_slab, Φ_slab_inv]
      rw [ite_eq_right hxB, ite_eq_right hxB]
      exact ⟨rfl, rfl⟩

  refine ⟨Φ_slab, Φ_slab_inv, ?_, hOnB, hOnΩ⟩
  refine ⟨List.append_ne_nil_of_left_ne_nil hLB_ne L_Ω, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hpB | hpΩ
    · exact hLB_det p hpB
    · exact hLΩ_det p hpΩ
  · rw [List.map_append, hBoxEq]
    exact hAppendPart hPartB1 hPartΩ1 hDisjInt
  · rw [List.map_append, hBoxEq]
    exact hAppendPart hPartB2 hPartΩ2 hDisjInt
  · intro p hp x hx
    rcases List.mem_append.mp hp with hpB | hpΩ
    · have hx_in : x ∈ X_B := by
        dsimp only [X_B]
        rw [hPartB1.2.2]
        exact ⟨tetCell p.1, List.mem_map.mpr ⟨p, hpB, rfl⟩, hx⟩
      rw [hAffB1 p hpB x hx, (hOnB x hx_in.1 hx_in.2.1 hx_in.2.2).1]
    · have hx_in : x ∈ X_Ω := by
        dsimp only [X_Ω]
        rw [hPartΩ1.2.2]
        exact ⟨tetCell p.1, List.mem_map.mpr ⟨p, hpΩ, rfl⟩, hx⟩
      rw [hAffΩ1 p hpΩ x hx, (hOnΩ x hx_in.1 hx_in.2.1 hx_in.2.2).1]
  · intro p hp y hy
    rcases List.mem_append.mp hp with hpB | hpΩ
    · have hy_in : y ∈ X_B := by
        dsimp only [X_B]
        rw [hPartB2.2.2]
        exact ⟨tetCell p.2, List.mem_map.mpr ⟨p, hpB, rfl⟩, hy⟩
      rw [hAffB2 p hpB y hy, (hOnB y hy_in.1 hy_in.2.1 hy_in.2.2).2]
    · have hy_in : y ∈ X_Ω := by
        dsimp only [X_Ω]
        rw [hPartΩ2.2.2]
        exact ⟨tetCell p.2, List.mem_map.mpr ⟨p, hpΩ, rfl⟩, hy⟩
      rw [hAffΩ2 p hpΩ y hy, (hOnΩ y hy_in.1 hy_in.2.1 hy_in.2.2).2]
  · intro x hx hmax
    have hx_notB : (x 0, x 1) ∉ B_k := by
      intro hxB
      obtain ⟨h0, h1⟩ := hBk_in (x 0, x 1) hxB
      have hm : max (|x 0|) (|x 1|) < R₀ / 2 := max_lt h0 h1
      linarith
    have hxΩ : (x 0, x 1) ∈ Ω_k :=
      ⟨⟨hx.1, hx.2.1⟩, fun ho => hx_notB (hOpen_sub_Bk ho)⟩
    obtain ⟨hs1, hs2⟩ := hOnΩ x hxΩ hx.2.2.1 hx.2.2.2
    obtain ⟨hr1, hr2⟩ := hRimΩ x hxΩ hx.2.2.1 hx.2.2.2 hmax
    exact ⟨hs1.trans hr1, hs2.trans hr2⟩

