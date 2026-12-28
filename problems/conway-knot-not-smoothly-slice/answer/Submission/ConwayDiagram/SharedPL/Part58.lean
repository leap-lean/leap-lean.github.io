import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part37
import Submission.ConwayDiagram.SharedPL.Part49
import Submission.ConwayDiagram.SharedPL.Part52
import Submission.ConwayDiagram.SharedPL.Part53
import Submission.ConwayDiagram.SharedPL.Part56
import Submission.ConwayDiagram.SharedPL.Part57

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem residual_link_cap_lid_homeo : PlanarSubdivPolyHomeoProp →
    PuncturedCubeChartSpec →
    ∀ (O_B : Set R3) (K K₁ : CombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (dStarVerts : Fin K₁.n → List (Fin K₁.n))
      (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ)
      (wallTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
      (Ψ_wall : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ))
      (rimSegs : Fin K₁.n → Bool →
        List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n))),
      IsConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      CoherentTwoSidedLinkData K₁ DVerts qPos dTris sideOfTet dStarVerts puncData →
      ValidWallFanFamily K₁ DVerts qPos dTris g₁ sideOfTet dStarVerts wallTris Ψ_wall rimSegs →
      ∃ (lidTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
        (Ψ_lid : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ)),
        ValidLidCapFamily K₁ DVerts qPos dTris sideOfTet Ψ_wall lidTris Ψ_lid :=
by
  classical
  intro hPolyHomeo hChart O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts puncData
    wallTris Ψ_wall rimSegs hConf hSide hWall
  have hOverlay : PlanarOverlayEngineProp :=
    eulerian_winding_refly_and_parabola_overlay hPolyHomeo
  obtain ⟨resFlags, bdryChain, hRes⟩ :=
    residual_cap_flags_and_bdry_cycle O_B K K₁ ι₁ g DVerts qPos dTris g₁
      sideOfTet dStarVerts puncData wallTris Ψ_wall rimSegs hConf hSide hWall
  obtain ⟨alphas, Q_hat, P_list, Θ_inv, hSlice⟩ :=
    cone_plane_slicing_and_2d_chart_projection hChart K₁ DVerts qPos sideOfTet
      puncData rimSegs resFlags bdryChain hRes
  obtain ⟨domTris2D, Φ_lid2D, hStar2D⟩ :=
    dual_star_collinear_subdiv_and_2d_lid_param hOverlay O_B K K₁ ι₁ g DVerts qPos dTris g₁
      sideOfTet dStarVerts puncData wallTris Ψ_wall rimSegs resFlags bdryChain
      alphas Q_hat P_list Θ_inv hConf hSide hWall hRes hSlice
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hSqTri, _, _, hDiskTris, _, _, _, _, _, _, _, _⟩ := hConf

  have hEtaR3 : ∀ y : R3, BraidClosure.mkR3 (y 0) (y 1) (y 2) = y := by
    intro y
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3]

  have hInnerCross : ∀ u_v v_v w_v : R3,
      inner ℝ (crossR3 u_v v_v) w_v = det3Vec w_v u_v v_v := by
    intro u_v v_v w_v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [crossR3, BraidClosure.mkR3, det3Vec]
    ring

  have hConv3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (a b c x : E),
      x ∈ convexHull ℝ ({a, b, c} : Set E) →
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        x = α • a + β • b + γ • c := by
    intro E _ _ a b c x hx
    let S : Set E := {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
      α + β + γ = 1 ∧ q = α • a + β • b + γ • c}
    have hSub : ({a, b, c} : Set E) ⊆ S := by
      rintro q (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
    have hConv : Convex ℝ S := by
      rintro q₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
             q₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ r₁ r₂ hr₁ hr₂ hrsum
      refine ⟨r₁ * α₁ + r₂ * α₂, r₁ * β₁ + r₂ * β₂, r₁ * γ₁ + r₂ * γ₂,
        by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
      module
    exact convexHull_min hSub hConv hx

  have hTetCardLe4 : ∀ t_m : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      (tetFinset t_m).card ≤ 4 := by
    intro t_m
    unfold tetFinset
    let s1 : Finset (Fin K₁.n) := {t_m.2.2.2}
    let s2 : Finset (Fin K₁.n) := insert t_m.2.2.1 s1
    let s3 : Finset (Fin K₁.n) := insert t_m.2.1 s2
    have hc1 : s1.card = 1 := Finset.card_singleton _
    have hc2 : s2.card ≤ s1.card + 1 := Finset.card_insert_le _ _
    have hc3 : s3.card ≤ s2.card + 1 := Finset.card_insert_le _ _
    have hc4 : (insert t_m.1 s3).card ≤ s3.card + 1 := Finset.card_insert_le _ _
    change (insert t_m.1 s3).card ≤ 4
    omega

  have hGammaSubStar : ∀ x : Fin K₁.n,
      dualGammaInt2D qPos dTris x ⊆ dualStar2D qPos dTris x := by
    rintro x p ⟨τ, hτ, hxτ, v, hv, hp_seg⟩
    refine ⟨τ, hτ, hxτ, v, hv, ?_⟩
    rcases hp_seg with ⟨a, b, ha, hb, hab, rfl⟩
    unfold triHull2D
    have hm : (1 / 2 : ℝ) • qPos x + (1 / 2 : ℝ) • qPos v ∈
        convexHull ℝ ({qPos x, (1 / 2 : ℝ) • qPos x + (1 / 2 : ℝ) • qPos v,
          dTriCentroid2D qPos τ} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have hc : dTriCentroid2D qPos τ ∈
        convexHull ℝ ({qPos x, (1 / 2 : ℝ) • qPos x + (1 / 2 : ℝ) • qPos v,
          dTriCentroid2D qPos τ} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    exact (convex_convexHull ℝ _) hm hc ha hb hab

  have hTetIntPos : ∀ (T : Tet3), 0 < tetDet T →
      ∀ x ∈ interior (polyCellSet (tetCell T)),
        0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x := by
    intro T hDet x hx_int
    have hDetNe : tetDet T ≠ 0 := ne_of_gt hDet
    have hCellNonneg : ∀ y ∈ polyCellSet (tetCell T),
        0 ≤ tetBary0 T y ∧ 0 ≤ tetBary1 T y ∧ 0 ≤ tetBary2 T y ∧ 0 ≤ tetBary3 T y := by
      intro y hy
      have h1 : inner ℝ (-tetNormal1 T) y ≤ inner ℝ (-tetNormal1 T) T.1 :=
        hy (-tetNormal1 T, inner ℝ (-tetNormal1 T) T.1) (by simp [tetCell])
      have h2 : inner ℝ (-tetNormal2 T) y ≤ inner ℝ (-tetNormal2 T) T.1 :=
        hy (-tetNormal2 T, inner ℝ (-tetNormal2 T) T.1) (by simp [tetCell])
      have h3 : inner ℝ (-tetNormal3 T) y ≤ inner ℝ (-tetNormal3 T) T.1 :=
        hy (-tetNormal3 T, inner ℝ (-tetNormal3 T) T.1) (by simp [tetCell])
      have h0 : inner ℝ (tetNormal0 T) y ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T :=
        hy (tetNormal0 T, inner ℝ (tetNormal0 T) T.1 + tetDet T) (by simp [tetCell])
      rw [inner_neg_left, inner_neg_left] at h1 h2 h3
      have hi1 : 0 ≤ inner ℝ (tetNormal1 T) (y - T.1) := by rw [inner_sub_right]; linarith
      have hi2 : 0 ≤ inner ℝ (tetNormal2 T) (y - T.1) := by rw [inner_sub_right]; linarith
      have hi3 : 0 ≤ inner ℝ (tetNormal3 T) (y - T.1) := by rw [inner_sub_right]; linarith
      have hb1 : 0 ≤ tetBary1 T y := div_nonneg hi1 (le_of_lt hDet)
      have hb2 : 0 ≤ tetBary2 T y := div_nonneg hi2 (le_of_lt hDet)
      have hb3 : 0 ≤ tetBary3 T y := div_nonneg hi3 (le_of_lt hDet)
      have hi0 : inner ℝ (tetNormal1 T) (y - T.1) + inner ℝ (tetNormal2 T) (y - T.1) +
          inner ℝ (tetNormal3 T) (y - T.1) ≤ tetDet T := by
        have hsum : inner ℝ (tetNormal0 T) (y - T.1) ≤ tetDet T := by
          rw [inner_sub_right]; linarith
        simpa only [tetNormal0, inner_add_left] using hsum
      have hb_sum : tetBary1 T y + tetBary2 T y + tetBary3 T y ≤ 1 := by
        unfold tetBary1 tetBary2 tetBary3
        rw [← add_div, ← add_div, div_le_one hDet]
        exact hi0
      exact ⟨by unfold tetBary0; linarith, hb1, hb2, hb3⟩
    obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
    let v₁ : R3 := T.2.1 - T.1
    let v₂ : R3 := T.2.2.1 - T.1
    let v₃ : R3 := T.2.2.2 - T.1
    have hStepBall : ∀ w : R3, ∃ c : ℝ, 0 < c ∧ x + c • w ∈ polyCellSet (tetCell T) := by
      intro w
      let c : ℝ := r / (2 * (‖w‖ + 1))
      have hw1 : 0 < ‖w‖ + 1 := by linarith [norm_nonneg w]
      have hc_pos : 0 < c := div_pos hr_pos (by linarith)
      refine ⟨c, hc_pos, interior_subset (hBall ?_)⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hc_pos)]
      have hle : c * ‖w‖ ≤ c * (‖w‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hc_pos)
      have heq : c * (‖w‖ + 1) = r / 2 := by
        dsimp only [c]
        field_simp [ne_of_gt hw1]
      linarith
    have hN11 : inner ℝ (tetNormal1 T) v₁ = tetDet T := by
      unfold tetNormal1 tetDet; rw [hInnerCross]
    have hN22 : inner ℝ (tetNormal2 T) v₂ = tetDet T := by
      unfold tetNormal2 tetDet; rw [hInnerCross]; dsimp only [det3Vec, v₁, v₂, v₃]; ring
    have hN33 : inner ℝ (tetNormal3 T) v₃ = tetDet T := by
      unfold tetNormal3 tetDet; rw [hInnerCross]; dsimp only [det3Vec, v₁, v₂, v₃]; ring
    have hN12 : inner ℝ (tetNormal1 T) v₂ = 0 := by
      unfold tetNormal1; rw [hInnerCross]; dsimp only [det3Vec]; ring
    have hN13 : inner ℝ (tetNormal1 T) v₃ = 0 := by
      unfold tetNormal1; rw [hInnerCross]; dsimp only [det3Vec]; ring
    have hN21 : inner ℝ (tetNormal2 T) v₁ = 0 := by
      unfold tetNormal2; rw [hInnerCross]; dsimp only [det3Vec]; ring
    have hN23 : inner ℝ (tetNormal2 T) v₃ = 0 := by
      unfold tetNormal2; rw [hInnerCross]; dsimp only [det3Vec]; ring
    have hN31 : inner ℝ (tetNormal3 T) v₁ = 0 := by
      unfold tetNormal3; rw [hInnerCross]; dsimp only [det3Vec]; ring
    have hN32 : inner ℝ (tetNormal3 T) v₂ = 0 := by
      unfold tetNormal3; rw [hInnerCross]; dsimp only [det3Vec]; ring
    obtain ⟨c₁, hc₁, hy₁⟩ := hStepBall (-v₁)
    obtain ⟨c₂, hc₂, hy₂⟩ := hStepBall (-v₂)
    obtain ⟨c₃, hc₃, hy₃⟩ := hStepBall (-v₃)
    obtain ⟨c₀, hc₀, hy₀⟩ := hStepBall (v₁ + v₂ + v₃)
    have hb₁_pos : 0 < tetBary1 T x := by
      have hnn := (hCellNonneg _ hy₁).2.1
      have heq : tetBary1 T (x + c₁ • (-v₁)) = tetBary1 T x - c₁ := by
        unfold tetBary1
        rw [show x + c₁ • (-v₁) - T.1 = (x - T.1) - c₁ • v₁ by module,
            inner_sub_right, inner_smul_right, hN11, sub_div, mul_div_cancel_right₀ _ hDetNe]
      linarith
    have hb₂_pos : 0 < tetBary2 T x := by
      have hnn := (hCellNonneg _ hy₂).2.2.1
      have heq : tetBary2 T (x + c₂ • (-v₂)) = tetBary2 T x - c₂ := by
        unfold tetBary2
        rw [show x + c₂ • (-v₂) - T.1 = (x - T.1) - c₂ • v₂ by module,
            inner_sub_right, inner_smul_right, hN22, sub_div, mul_div_cancel_right₀ _ hDetNe]
      linarith
    have hb₃_pos : 0 < tetBary3 T x := by
      have hnn := (hCellNonneg _ hy₃).2.2.2
      have heq : tetBary3 T (x + c₃ • (-v₃)) = tetBary3 T x - c₃ := by
        unfold tetBary3
        rw [show x + c₃ • (-v₃) - T.1 = (x - T.1) - c₃ • v₃ by module,
            inner_sub_right, inner_smul_right, hN33, sub_div, mul_div_cancel_right₀ _ hDetNe]
      linarith
    have hb₀_pos : 0 < tetBary0 T x := by
      have hnn := (hCellNonneg _ hy₀).1
      have heq1 : tetBary1 T (x + c₀ • (v₁ + v₂ + v₃)) = tetBary1 T x + c₀ := by
        unfold tetBary1
        rw [show x + c₀ • (v₁ + v₂ + v₃) - T.1 = (x - T.1) + c₀ • (v₁ + v₂ + v₃) by abel,
            inner_add_right, inner_smul_right, inner_add_right, inner_add_right,
            hN11, hN12, hN13, add_zero, add_zero, add_div, mul_div_cancel_right₀ _ hDetNe]
      have heq2 : tetBary2 T (x + c₀ • (v₁ + v₂ + v₃)) = tetBary2 T x + c₀ := by
        unfold tetBary2
        rw [show x + c₀ • (v₁ + v₂ + v₃) - T.1 = (x - T.1) + c₀ • (v₁ + v₂ + v₃) by abel,
            inner_add_right, inner_smul_right, inner_add_right, inner_add_right,
            hN21, hN22, hN23, zero_add, add_zero, add_div, mul_div_cancel_right₀ _ hDetNe]
      have heq3 : tetBary3 T (x + c₀ • (v₁ + v₂ + v₃)) = tetBary3 T x + c₀ := by
        unfold tetBary3
        rw [show x + c₀ • (v₁ + v₂ + v₃) - T.1 = (x - T.1) + c₀ • (v₁ + v₂ + v₃) by abel,
            inner_add_right, inner_smul_right, inner_add_right, inner_add_right,
            hN31, hN32, hN33, zero_add, zero_add, add_div, mul_div_cancel_right₀ _ hDetNe]
      have heq0 : tetBary0 T (x + c₀ • (v₁ + v₂ + v₃)) = tetBary0 T x - 3 * c₀ := by
        unfold tetBary0; rw [heq1, heq2, heq3]; ring
      linarith
    exact ⟨hb₀_pos, hb₁_pos, hb₂_pos, hb₃_pos⟩

  let liftLin : (ℝ × ℝ) →ₗ[ℝ] R3 := {
    toFun := fun p => BraidClosure.mkR3 p.1 p.2 0
    map_add' := fun p q => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    map_smul' := fun r p => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
  }
  let liftAff : Bool → ((ℝ × ℝ) →ᵃ[ℝ] R3) := fun b =>
    liftLin.toAffineMap +
      AffineMap.const ℝ (ℝ × ℝ) (BraidClosure.mkR3 0 0 (if b then (1 : ℝ) else -1))
  have hLiftAff_eq : ∀ (b : Bool) (p : ℝ × ℝ),
      liftAff b p = BraidClosure.mkR3 p.1 p.2 (if b then (1 : ℝ) else -1) := by
    intro b p
    ext i
    fin_cases i <;> simp [liftAff, liftLin, BraidClosure.mkR3]

  let projXYLin : R3 →ₗ[ℝ] (ℝ × ℝ) := {
    toFun := fun y => (y 0, y 1)
    map_add' := fun x y => by ext <;> simp
    map_smul' := fun r x => by ext <;> simp
  }
  have hCont_projXY : Continuous (fun y : R3 => (y 0, y 1)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)

  let liftLidTri : Bool → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → R3 × R3 × R3 := fun b d =>
    if b then
      (liftAff true d.1, liftAff true d.2.1, liftAff true d.2.2)
    else
      (liftAff false d.1, liftAff false d.2.2, liftAff false d.2.1)

  have hSurfHull_eq : ∀ (b : Bool) (d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      surfTriHull (liftLidTri b d) = (liftAff b) '' triHull2D d := by
    intro b d
    unfold surfTriHull triHull2D surfTriVerts
    rw [AffineMap.image_convexHull]
    congr 1
    cases b
    · ext y
      simp only [liftLidTri, Bool.false_eq_true, ↓reduceIte, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨d.1, Or.inl rfl, rfl⟩
        · exact ⟨d.2.2, Or.inr (Or.inr rfl), rfl⟩
        · exact ⟨d.2.1, Or.inr (Or.inl rfl), rfl⟩
      · rintro ⟨_, rfl | rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
    · ext y
      simp only [liftLidTri, ↓reduceIte, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨d.1, Or.inl rfl, rfl⟩
        · exact ⟨d.2.1, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨d.2.2, Or.inr (Or.inr rfl), rfl⟩
      · rintro ⟨_, rfl | rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)

  let lidTris : Fin K₁.n → Bool → List (R3 × R3 × R3) :=
    fun u b => if u ∈ DVerts then (domTris2D u b).map (liftLidTri b) else []
  let Ψ_lid : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ) :=
    fun u b y => if u ∈ DVerts then Φ_lid2D u b (y 0, y 1) else 0

  refine ⟨lidTris, Ψ_lid, ?_⟩
  intro u hu b
  let O_u : R3 := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
  let z_b : ℝ := if b then 1 else -1
  have hlid_eq : lidTris u b = (domTris2D u b).map (liftLidTri b) := by
    dsimp only [lidTris]; simp only [hu, ↓reduceIte]
  have hΨ_eq : ∀ y : R3, Ψ_lid u b y = Φ_lid2D u b (y 0, y 1) := by
    intro y; dsimp only [Ψ_lid]; simp only [hu, ↓reduceIte]

  obtain ⟨_, _, _, _, _, _, _, hRes_items, _, _, _, _, _, _, _, _, _, _⟩ := hRes u hu b
  obtain ⟨_, hDom_car, hDom_det_g, hDom_disj, hDom_cont, hDom_bij, hDom_aff,
    hDom_rim, hDom_bdry⟩ := hStar2D u hu b
  obtain ⟨hWall_car, _, _, _, hWall_inj, hWall_flag, _, _, hWall_seam, _, hWall_rim⟩ :=
    hWall u hu b
  obtain ⟨_, hRim_gam, _, _, _, _, _, hRim_bij, hRim_seg⟩ := hWall_rim

  have hConeDecomp : ∀ d ∈ domTris2D u b,
      let F := liftLidTri b d
      0 < tetDet (O_u, F.1, F.2.1, F.2.2) ∧
      ∀ x ∈ interior (polyCellSet (tetCell (O_u, F.1, F.2.1, F.2.2))),
        0 < |x 2| ∧ |x 2| < 1 ∧
        let s := |x 2|
        let p : ℝ × ℝ := s⁻¹ • ((x 0, x 1) - (1 - s) • qPos u)
        p ∈ triInt2D d ∧ (x 0, x 1) = (1 - s) • qPos u + s • p := by
    intro d hd
    have hdet2 : 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1) := (hDom_det_g d hd).1
    let F := liftLidTri b d
    let T : Tet3 := (O_u, F.1, F.2.1, F.2.2)
    have hdet3_eq : tetDet T = det2D (d.2.1 - d.1) (d.2.2 - d.1) := by
      cases b <;> {
        dsimp only [T, F, O_u, liftLidTri, tetDet, det3Vec, det2D]
        simp only [Bool.false_eq_true, ↓reduceIte, hLiftAff_eq, BraidClosure.mkR3,
          PiLp.sub_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Prod.fst_sub, Prod.snd_sub]
        ring
      }
    have hdet3 : 0 < tetDet T := hdet3_eq ▸ hdet2
    refine ⟨hdet3, ?_⟩
    intro x hx_int
    obtain ⟨hb0, hb1, hb2, hb3⟩ := hTetIntPos T hdet3 x hx_int
    let b₀ := tetBary0 T x
    let b₁ := tetBary1 T x
    let b₂ := tetBary2 T x
    let b₃ := tetBary3 T x
    have hx_sum : b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2 = x := by
      have hDetNe : tetDet T ≠ 0 := ne_of_gt hdet3
      let u_x := x - T.1
      let v₁ := T.2.1 - T.1
      let v₂ := T.2.2.1 - T.1
      let v₃ := T.2.2.2 - T.1
      have hCramer : det3Vec u_x v₂ v₃ • v₁ + det3Vec v₁ u_x v₃ • v₂ +
          det3Vec v₁ v₂ u_x • v₃ = tetDet T • u_x := by
        ext i
        fin_cases i
        · change det3Vec u_x v₂ v₃ * v₁ 0 + det3Vec v₁ u_x v₃ * v₂ 0 +
            det3Vec v₁ v₂ u_x * v₃ 0 = det3Vec v₁ v₂ v₃ * u_x 0
          dsimp only [det3Vec]; ring
        · change det3Vec u_x v₂ v₃ * v₁ 1 + det3Vec v₁ u_x v₃ * v₂ 1 +
            det3Vec v₁ v₂ u_x * v₃ 1 = det3Vec v₁ v₂ v₃ * u_x 1
          dsimp only [det3Vec]; ring
        · change det3Vec u_x v₂ v₃ * v₁ 2 + det3Vec v₁ u_x v₃ * v₂ 2 +
            det3Vec v₁ v₂ u_x * v₃ 2 = det3Vec v₁ v₂ v₃ * u_x 2
          dsimp only [det3Vec]; ring
      have hB1 : b₁ = det3Vec u_x v₂ v₃ / tetDet T := by
        dsimp only [b₁, tetBary1, tetNormal1, u_x, v₂, v₃]; rw [hInnerCross]
      have hB2 : b₂ = det3Vec v₁ u_x v₃ / tetDet T := by
        dsimp only [b₂, tetBary2, tetNormal2, u_x, v₁, v₃]; rw [hInnerCross]; dsimp only [det3Vec]; ring
      have hB3 : b₃ = det3Vec v₁ v₂ u_x / tetDet T := by
        dsimp only [b₃, tetBary3, tetNormal3, u_x, v₁, v₂]; rw [hInnerCross]; dsimp only [det3Vec]; ring
      have hShift : b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2 =
          T.1 + (b₁ • v₁ + b₂ • v₂ + b₃ • v₃) := by
        dsimp only [b₀, b₁, b₂, b₃, tetBary0, v₁, v₂, v₃]; module
      rw [hShift, hB1, hB2, hB3]
      have hDiv : (det3Vec u_x v₂ v₃ / tetDet T) • v₁ + (det3Vec v₁ u_x v₃ / tetDet T) • v₂ +
          (det3Vec v₁ v₂ u_x / tetDet T) • v₃ = u_x := by
        calc (det3Vec u_x v₂ v₃ / tetDet T) • v₁ + (det3Vec v₁ u_x v₃ / tetDet T) • v₂ +
              (det3Vec v₁ v₂ u_x / tetDet T) • v₃
            = (tetDet T)⁻¹ •
                (det3Vec u_x v₂ v₃ • v₁ + det3Vec v₁ u_x v₃ • v₂ + det3Vec v₁ v₂ u_x • v₃) := by
                simp only [div_eq_inv_mul, mul_smul, smul_add]
          _ = (tetDet T)⁻¹ • (tetDet T • u_x) := by rw [hCramer]
          _ = u_x := inv_smul_smul₀ hDetNe u_x
      rw [hDiv]
      dsimp only [u_x]; abel
    have hbsum : b₀ + b₁ + b₂ + b₃ = 1 := by
      dsimp only [b₀, b₁, b₂, b₃, tetBary0]; ring
    let s : ℝ := b₁ + b₂ + b₃
    have hs_pos : 0 < s := by dsimp only [s]; linarith
    have hs_lt1 : s < 1 := by dsimp only [s]; linarith
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hb₀_eq : b₀ = 1 - s := by dsimp only [s]; linarith
    have hx2_abs : |x 2| = s := by
      have hx2 := congrArg (fun v : R3 => v 2) hx_sum
      cases b
      · have hval : x 2 = -s := by
          dsimp only [T, F, O_u, liftLidTri, s] at hx2 ⊢
          simp only [Bool.false_eq_true, ↓reduceIte, hLiftAff_eq, BraidClosure.mkR3,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Fin.isValue,
            Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at hx2
          linarith
        rw [hval, abs_neg, abs_of_pos hs_pos]
      · have hval : x 2 = s := by
          dsimp only [T, F, O_u, liftLidTri, s] at hx2 ⊢
          simp only [↓reduceIte, hLiftAff_eq, BraidClosure.mkR3, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Fin.isValue, Fin.val_two,
            OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at hx2
          linarith
        rw [hval, abs_of_pos hs_pos]
    let w₁ : ℝ := b₁ / s
    let w₂ : ℝ := (if b then b₂ else b₃) / s
    let w₃ : ℝ := (if b then b₃ else b₂) / s
    have hw₁ : 0 < w₁ := div_pos hb1 hs_pos
    have hw₂ : 0 < w₂ := by dsimp only [w₂]; split_ifs <;> exact div_pos ‹_› hs_pos
    have hw₃ : 0 < w₃ := by dsimp only [w₃]; split_ifs <;> exact div_pos ‹_› hs_pos
    have hw_sum : w₁ + w₂ + w₃ = 1 := by
      dsimp only [w₁, w₂, w₃]
      rw [← add_div, ← add_div]
      have hnum : b₁ + (if b then b₂ else b₃) + (if b then b₃ else b₂) = s := by
        cases b
        · dsimp only [s]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
        · dsimp only [s]; simp only [↓reduceIte]
      rw [hnum, div_self hs_ne]
    let p_bary : ℝ × ℝ := w₁ • d.1 + w₂ • d.2.1 + w₃ • d.2.2
    have hxy_eq : (x 0, x 1) = (1 - s) • qPos u + s • p_bary := by
      have hx0 := congrArg (fun v : R3 => v 0) hx_sum
      have hx1 := congrArg (fun v : R3 => v 1) hx_sum
      ext
      · dsimp only [p_bary, w₁, w₂, w₃, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        cases b <;> {
          dsimp only [T, F, O_u, liftLidTri] at hx0
          simp only [Bool.false_eq_true, ↓reduceIte, hLiftAff_eq, BraidClosure.mkR3,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Fin.isValue,
            Fin.val_zero] at hx0 ⊢
          rw [← hx0, hb₀_eq]
          field_simp [hs_ne]
          ring
        }
      · dsimp only [p_bary, w₁, w₂, w₃, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        cases b <;> {
          dsimp only [T, F, O_u, liftLidTri] at hx1
          simp only [Bool.false_eq_true, ↓reduceIte, hLiftAff_eq, BraidClosure.mkR3,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Fin.isValue,
            Fin.val_one, one_ne_zero] at hx1 ⊢
          rw [← hx1, hb₀_eq]
          field_simp [hs_ne]
          ring
        }
    have hp_hull : p_bary ∈ triHull2D d := by
      unfold triHull2D
      have h1 : d.1 ∈ convexHull ℝ ({d.1, d.2.1, d.2.2} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have h2 : d.2.1 ∈ convexHull ℝ ({d.1, d.2.1, d.2.2} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have h3 : d.2.2 ∈ convexHull ℝ ({d.1, d.2.1, d.2.2} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hw23_pos : 0 < w₂ + w₃ := by linarith
      have hw23_ne : w₂ + w₃ ≠ 0 := ne_of_gt hw23_pos
      let q_bc : ℝ × ℝ := (w₂ / (w₂ + w₃)) • d.2.1 + (w₃ / (w₂ + w₃)) • d.2.2
      have hq_bc : q_bc ∈ convexHull ℝ ({d.1, d.2.1, d.2.2} : Set (ℝ × ℝ)) :=
        (convex_convexHull ℝ _) h2 h3
          (div_nonneg (le_of_lt hw₂) (le_of_lt hw23_pos))
          (div_nonneg (le_of_lt hw₃) (le_of_lt hw23_pos))
          (by rw [← add_div, div_self hw23_ne])
      have hcomb : w₁ • d.1 + (w₂ + w₃) • q_bc ∈ convexHull ℝ ({d.1, d.2.1, d.2.2} : Set (ℝ × ℝ)) :=
        (convex_convexHull ℝ _) h1 hq_bc (le_of_lt hw₁) (le_of_lt hw23_pos) (by linarith)
      have heq_p : p_bary = w₁ • d.1 + (w₂ + w₃) • q_bc := by
        dsimp only [p_bary, q_bc]
        ext <;> simp [Prod.smul_fst, Prod.smul_snd] <;> field_simp [hw23_ne] <;> ring
      rwa [heq_p]
    have hp_not_edges : p_bary ∉ triEdges2D d := by
      rintro ((h12 | h23) | h31)
      · rcases h12 with ⟨a, c, _, _, hac, hpeq⟩
        have hd_pos : 0 < det2D (d.2.1 - d.1) (p_bary - d.1) := by
          have hdet_eq : det2D (d.2.1 - d.1) (p_bary - d.1) =
              w₃ * det2D (d.2.1 - d.1) (d.2.2 - d.1) := by
            dsimp only [p_bary, det2D]
            simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            linear_combination ((d.2.1.1 - d.1.1) * d.1.2 - (d.2.1.2 - d.1.2) * d.1.1) * hw_sum
          rw [hdet_eq]; exact mul_pos hw₃ hdet2
        have hd_zero : det2D (d.2.1 - d.1) (p_bary - d.1) = 0 := by
          rw [← hpeq]; dsimp only [det2D]
          simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          linear_combination ((d.2.1.1 - d.1.1) * d.1.2 - (d.2.1.2 - d.1.2) * d.1.1) * hac
        linarith
      · rcases h23 with ⟨a, c, _, _, hac, hpeq⟩
        have hd_pos : 0 < det2D (d.2.2 - d.2.1) (p_bary - d.2.1) := by
          have hdet_eq : det2D (d.2.2 - d.2.1) (p_bary - d.2.1) =
              w₁ * det2D (d.2.1 - d.1) (d.2.2 - d.1) := by
            dsimp only [p_bary, det2D]
            simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            linear_combination ((d.2.2.1 - d.2.1.1) * d.2.1.2 - (d.2.2.2 - d.2.1.2) * d.2.1.1) * hw_sum
          rw [hdet_eq]; exact mul_pos hw₁ hdet2
        have hd_zero : det2D (d.2.2 - d.2.1) (p_bary - d.2.1) = 0 := by
          rw [← hpeq]; dsimp only [det2D]
          simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          linear_combination ((d.2.2.1 - d.2.1.1) * d.2.1.2 - (d.2.2.2 - d.2.1.2) * d.2.1.1) * hac
        linarith
      · rcases h31 with ⟨a, c, _, _, hac, hpeq⟩
        have hd_pos : 0 < det2D (d.1 - d.2.2) (p_bary - d.2.2) := by
          have hdet_eq : det2D (d.1 - d.2.2) (p_bary - d.2.2) =
              w₂ * det2D (d.2.1 - d.1) (d.2.2 - d.1) := by
            dsimp only [p_bary, det2D]
            simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            linear_combination ((d.1.1 - d.2.2.1) * d.2.2.2 - (d.1.2 - d.2.2.2) * d.2.2.1) * hw_sum
          rw [hdet_eq]; exact mul_pos hw₂ hdet2
        have hd_zero : det2D (d.1 - d.2.2) (p_bary - d.2.2) = 0 := by
          rw [← hpeq]; dsimp only [det2D]
          simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          linear_combination ((d.1.1 - d.2.2.1) * d.2.2.2 - (d.1.2 - d.2.2.2) * d.2.2.1) * hac
        linarith
    refine ⟨hx2_abs ▸ hs_pos, hx2_abs ▸ hs_lt1, ?_⟩
    dsimp only
    have hp_inv : |x 2|⁻¹ • ((x 0, x 1) - (1 - |x 2|) • qPos u) = p_bary := by
      rw [hx2_abs, hxy_eq, add_sub_cancel_left, inv_smul_smul₀ hs_ne]
    rw [hp_inv]
    exact ⟨⟨hp_hull, hp_not_edges⟩, hx2_abs ▸ hxy_eq⟩

  have hSeamTop : ∀ p ∈ dualGammaInt2D qPos dTris u,
      Ψ_lid u b (BraidClosure.mkR3 p.1 p.2 z_b) =
        Ψ_wall u b (BraidClosure.mkR3 p.1 p.2 z_b) := by
    intro p hp
    rw [hRim_gam] at hp
    obtain ⟨seg, hseg, ⟨a, c, ha, hc, hac, hpeq⟩⟩ := Set.mem_iUnion₂.mp hp
    have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc, by linarith⟩
    have ha_eq : a = 1 - c := by linarith
    have hp' : p = (1 - c) • seg.1 + c • seg.2.1 := by rw [← hpeq, ha_eq]
    let y := BraidClosure.mkR3 p.1 p.2 z_b
    have hy_xy : (y 0, y 1) = p := by
      ext <;> simp [y, BraidClosure.mkR3]
    rw [hΨ_eq y, hy_xy, hp', hDom_rim seg hseg c hc_mem]
    have hwall_eq := (hRim_seg seg hseg).2.2.2 c hc_mem
    simpa only [hp'] using hwall_eq.symm

  have hRimWitness : ∀ (t_m : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (v_d w_nd : Fin K₁.n) (β₂ β₃ : ℝ),
      t_m ∈ K₁.tets → sideOfTet t_m = b → u ∈ tetFinset t_m →
      v_d ∈ tetFinset t_m → v_d ∈ DVerts → v_d ≠ u →
      w_nd ∈ tetFinset t_m → w_nd ∉ DVerts →
      0 ≤ β₂ → 0 ≤ β₃ → β₂ + β₃ = 1 →
      ∃ p₀ ∈ dualGammaInt2D qPos dTris u,
        let y₀ := BraidClosure.mkR3 p₀.1 p₀.2 z_b
        y₀ ∈ dualLid3D qPos dTris u b ∧
        y₀ ∈ dualWall3D qPos dTris u b ∧
        Ψ_wall u b y₀ =
          β₂ • simpBarycenter K₁.n {u, v_d, w_nd} +
          β₃ • simpBarycenter K₁.n (tetFinset t_m) := by
    intro t_m v_d w_nd β₂ β₃ ht_m hside hu_t hv_t hv_D hvu hw_t hw_notD hβ₂ hβ₃ hβsum
    obtain ⟨k, hk_spec, _⟩ := hRim_bij t_m ht_m hside hu_t v_d hv_t hv_D hvu w_nd hw_t hw_notD
    let seg := (rimSegs u b)[k.val]'k.isLt
    have hseg_mem : seg ∈ rimSegs u b := List.getElem_mem _
    rcases hk_spec with ⟨hsa, hsb⟩ | ⟨hsa, hsb⟩
    · let p₀ : ℝ × ℝ := (1 - β₃) • seg.1 + β₃ • seg.2.1
      have hp₀_seg : p₀ ∈ segment ℝ seg.1 seg.2.1 :=
        ⟨1 - β₃, β₃, by linarith, hβ₃, by ring, rfl⟩
      have hp₀_gam : p₀ ∈ dualGammaInt2D qPos dTris u := by
        rw [hRim_gam]; exact Set.mem_iUnion₂.mpr ⟨seg, hseg_mem, hp₀_seg⟩
      let y₀ := BraidClosure.mkR3 p₀.1 p₀.2 z_b
      have hy₀_xy : (y₀ 0, y₀ 1) = p₀ := by ext <;> simp [y₀, BraidClosure.mkR3]
      have hy₀_z : y₀ 2 = z_b := by simp [y₀, BraidClosure.mkR3]
      refine ⟨p₀, hp₀_gam, ⟨hy₀_xy.symm ▸ hGammaSubStar u hp₀_gam, hy₀_z⟩,
        ⟨hy₀_xy.symm ▸ hp₀_gam, ?_⟩, ?_⟩
      · rw [hy₀_z]; dsimp only [z_b]; cases b <;> norm_num
      · have hwall_eq : Ψ_wall u b y₀ =
            (1 - β₃) • simpBarycenter K₁.n seg.2.2.1 +
              β₃ • simpBarycenter K₁.n seg.2.2.2 :=
          (hRim_seg seg hseg_mem).2.2.2 β₃ ⟨hβ₃, by linarith⟩
        rw [hwall_eq, hsa, hsb, show 1 - β₃ = β₂ by linarith]
    · let p₀ : ℝ × ℝ := (1 - β₂) • seg.1 + β₂ • seg.2.1
      have hp₀_seg : p₀ ∈ segment ℝ seg.1 seg.2.1 :=
        ⟨1 - β₂, β₂, by linarith, hβ₂, by ring, rfl⟩
      have hp₀_gam : p₀ ∈ dualGammaInt2D qPos dTris u := by
        rw [hRim_gam]; exact Set.mem_iUnion₂.mpr ⟨seg, hseg_mem, hp₀_seg⟩
      let y₀ := BraidClosure.mkR3 p₀.1 p₀.2 z_b
      have hy₀_xy : (y₀ 0, y₀ 1) = p₀ := by ext <;> simp [y₀, BraidClosure.mkR3]
      have hy₀_z : y₀ 2 = z_b := by simp [y₀, BraidClosure.mkR3]
      refine ⟨p₀, hp₀_gam, ⟨hy₀_xy.symm ▸ hGammaSubStar u hp₀_gam, hy₀_z⟩,
        ⟨hy₀_xy.symm ▸ hp₀_gam, ?_⟩, ?_⟩
      · rw [hy₀_z]; dsimp only [z_b]; cases b <;> norm_num
      · have hwall_eq : Ψ_wall u b y₀ =
            (1 - β₂) • simpBarycenter K₁.n seg.2.2.1 +
              β₂ • simpBarycenter K₁.n seg.2.2.2 :=
          (hRim_seg seg hseg_mem).2.2.2 β₂ ⟨hβ₂, by linarith⟩
        rw [hwall_eq, hsa, hsb, show 1 - β₂ = β₃ by linarith, add_comm]

  have hInj_lid : Set.InjOn (Ψ_lid u b) (dualLid3D qPos dTris u b) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    rw [hΨ_eq, hΨ_eq] at hEq
    have hxy : (y₁ 0, y₁ 1) = (y₂ 0, y₂ 1) := hDom_bij.injOn hy₁.1 hy₂.1 hEq
    have h0 : y₁ 0 = y₂ 0 := congrArg Prod.fst hxy
    have h1 : y₁ 1 = y₂ 1 := congrArg Prod.snd hxy
    have h2 : y₁ 2 = y₂ 2 := hy₁.2.trans hy₂.2.symm
    calc y₁ = BraidClosure.mkR3 (y₁ 0) (y₁ 1) (y₁ 2) := (hEtaR3 y₁).symm
      _ = BraidClosure.mkR3 (y₂ 0) (y₂ 1) (y₂ 2) := by rw [h0, h1, h2]
      _ = y₂ := hEtaR3 y₂

  refine ⟨?_, ?_, ?_, ?_, hInj_lid, ?_, hSeamTop, ?_, ?_, ?_⟩
  · 
    rw [hlid_eq]
    ext y
    simp only [dualLid3D, Set.mem_setOf_eq, Set.mem_iUnion, List.mem_map]
    constructor
    · rintro ⟨hy_star, hy_z⟩
      rw [← hDom_car] at hy_star
      obtain ⟨d, hd, hp_d⟩ := Set.mem_iUnion₂.mp hy_star
      refine ⟨liftLidTri b d, ⟨d, hd, rfl⟩, ?_⟩
      rw [hSurfHull_eq]
      refine ⟨(y 0, y 1), hp_d, ?_⟩
      rw [hLiftAff_eq, ← hy_z]
      exact hEtaR3 y
    · rintro ⟨_, ⟨d, hd, rfl⟩, hy_hull⟩
      rw [hSurfHull_eq] at hy_hull
      rcases hy_hull with ⟨p, hp_d, rfl⟩
      have hp_star : p ∈ dualStar2D qPos dTris u := by
        rw [← hDom_car]; exact Set.mem_iUnion₂.mpr ⟨d, hd, hp_d⟩
      rw [hLiftAff_eq]
      have h0 : (BraidClosure.mkR3 p.1 p.2 (if b then (1 : ℝ) else -1)) 0 = p.1 := by
        simp [BraidClosure.mkR3]
      have h1 : (BraidClosure.mkR3 p.1 p.2 (if b then (1 : ℝ) else -1)) 1 = p.2 := by
        simp [BraidClosure.mkR3]
      have h2 : (BraidClosure.mkR3 p.1 p.2 (if b then (1 : ℝ) else -1)) 2 =
          (if b then (1 : ℝ) else -1) := by
        simp [BraidClosure.mkR3]
      exact ⟨by rw [h0, h1]; exact hp_star, h2⟩
  · 
    intro F hF
    rw [hlid_eq] at hF
    rcases List.mem_map.mp hF with ⟨d, hd, rfl⟩
    obtain ⟨hdet3, hIntFn⟩ := hConeDecomp d hd
    refine ⟨hdet3, ?_⟩
    intro x hx_int τ hτ huτ v hv_sdiff μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hμsum hxy_μ
    obtain ⟨hs_pos, hs_lt1, hp_int, hxy_s⟩ := hIntFn x hx_int
    let s := |x 2|
    let p : ℝ × ℝ := s⁻¹ • ((x 0, x 1) - (1 - s) • qPos u)
    have hxy_sp : (x 0, x 1) = (1 - s) • qPos u + s • p := hxy_s
    have hvu : v ≠ u := fun heq =>
      (Finset.mem_sdiff.mp hv_sdiff).2 (Finset.mem_singleton.mpr heq)
    have hv_mem : v ∈ dTriFinset τ := (Finset.mem_sdiff.mp hv_sdiff).1
    have hp_lt_all : ∀ i : Fin K₁.n, i ≠ u → g₁ p i < g₁ p u :=
      (hDom_det_g d hd).2 p hp_int
    have hp_star : p ∈ dualStar2D qPos dTris u := by
      rw [← hDom_car]; exact Set.mem_iUnion₂.mpr ⟨d, hd, hp_int.1⟩
    have hg_ray : g₁ (x 0, x 1) = (1 - s) • simpBarycenter K₁.n {u} + s • g₁ p := by
      rw [hxy_sp]
      rcases hp_star with ⟨τ_p, hτ_p, hu_τp, v_p, hv_p_sdiff, hp_tri⟩
      have hv_p_mem : v_p ∈ dTriFinset τ_p := (Finset.mem_sdiff.mp hv_p_sdiff).1
      have hH : ∀ q_x ∈ ({qPos τ_p.1, qPos τ_p.2.1, qPos τ_p.2.2} : Set (ℝ × ℝ)),
          q_x ∈ convexHull ℝ ({qPos τ_p.1, qPos τ_p.2.1, qPos τ_p.2.2} : Set (ℝ × ℝ)) :=
        fun _ hq => subset_convexHull ℝ _ hq
      have hqu_in : qPos u ∈ convexHull ℝ ({qPos τ_p.1, qPos τ_p.2.1, qPos τ_p.2.2} : Set (ℝ × ℝ)) := by
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_τp
        rcases hu_τp with rfl | rfl | rfl <;> exact hH _ (by simp)
      have hqv_in : qPos v_p ∈ convexHull ℝ ({qPos τ_p.1, qPos τ_p.2.1, qPos τ_p.2.2} : Set (ℝ × ℝ)) := by
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv_p_mem
        rcases hv_p_mem with rfl | rfl | rfl <;> exact hH _ (by simp)
      have hmid_in : (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v_p ∈
          convexHull ℝ ({qPos τ_p.1, qPos τ_p.2.1, qPos τ_p.2.2} : Set (ℝ × ℝ)) :=
        (convex_convexHull ℝ _) hqu_in hqv_in (by norm_num) (by norm_num) (by norm_num)
      have hcent_in : dTriCentroid2D qPos τ_p ∈
          convexHull ℝ ({qPos τ_p.1, qPos τ_p.2.1, qPos τ_p.2.2} : Set (ℝ × ℝ)) := by
        have h23 : (1 / 2 : ℝ) • qPos τ_p.2.1 + (1 / 2 : ℝ) • qPos τ_p.2.2 ∈
            convexHull ℝ ({qPos τ_p.1, qPos τ_p.2.1, qPos τ_p.2.2} : Set (ℝ × ℝ)) :=
          (convex_convexHull ℝ _) (hH _ (by simp)) (hH _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
        have h123 : (1 / 3 : ℝ) • qPos τ_p.1 +
            (2 / 3 : ℝ) • ((1 / 2 : ℝ) • qPos τ_p.2.1 + (1 / 2 : ℝ) • qPos τ_p.2.2) ∈
            convexHull ℝ ({qPos τ_p.1, qPos τ_p.2.1, qPos τ_p.2.2} : Set (ℝ × ℝ)) :=
          (convex_convexHull ℝ _) (hH _ (by simp)) h23 (by norm_num) (by norm_num) (by norm_num)
        have heq_c : dTriCentroid2D qPos τ_p =
            (1 / 3 : ℝ) • qPos τ_p.1 +
              (2 / 3 : ℝ) • ((1 / 2 : ℝ) • qPos τ_p.2.1 + (1 / 2 : ℝ) • qPos τ_p.2.2) := by
          unfold dTriCentroid2D; module
        rwa [heq_c]
      have hp_in_τp : p ∈ convexHull ℝ ({qPos τ_p.1, qPos τ_p.2.1, qPos τ_p.2.2} : Set (ℝ × ℝ)) := by
        refine convexHull_min ?_ (convex_convexHull ℝ _) hp_tri
        rintro q (rfl | rfl | rfl)
        · exact hqu_in
        · exact hmid_in
        · exact hcent_in
      obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hcsum, hp_c⟩ := hConv3 _ _ _ p hp_in_τp
      have hg_τp := (hDiskTris τ_p hτ_p).2.2
      have hgp_c : g₁ p = c₁ • simpBarycenter K₁.n {τ_p.1} + c₂ • simpBarycenter K₁.n {τ_p.2.1} +
          c₃ • simpBarycenter K₁.n {τ_p.2.2} := by
        rw [hp_c]; exact hg_τp c₁ c₂ c₃ hc₁ hc₂ hc₃ hcsum
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_τp
      rcases hu_τp with rfl | rfl | rfl
      · have hray_eq : (1 - s) • qPos τ_p.1 + s • p =
            ((1 - s) + s * c₁) • qPos τ_p.1 + (s * c₂) • qPos τ_p.2.1 + (s * c₃) • qPos τ_p.2.2 := by
          rw [hp_c]; module
        rw [hray_eq, hg_τp _ _ _ (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith), hgp_c]
        module
      · have hray_eq : (1 - s) • qPos τ_p.2.1 + s • p =
            (s * c₁) • qPos τ_p.1 + ((1 - s) + s * c₂) • qPos τ_p.2.1 + (s * c₃) • qPos τ_p.2.2 := by
          rw [hp_c]; module
        rw [hray_eq, hg_τp _ _ _ (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith), hgp_c]
        module
      · have hray_eq : (1 - s) • qPos τ_p.2.2 + s • p =
            (s * c₁) • qPos τ_p.1 + (s * c₂) • qPos τ_p.2.1 + ((1 - s) + s * c₃) • qPos τ_p.2.2 := by
          rw [hp_c]; module
        rw [hray_eq, hg_τp _ _ _ (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith), hgp_c]
        module
    have hdet_τ : 0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) :=
      hSqTri.1 _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
    have h12 : τ.1 ≠ τ.2.1 := fun heq => by rw [heq] at hdet_τ; simp [det2D] at hdet_τ
    have h13 : τ.1 ≠ τ.2.2 := fun heq => by rw [heq] at hdet_τ; simp [det2D] at hdet_τ
    have h23 : τ.2.1 ≠ τ.2.2 := fun heq => by rw [heq] at hdet_τ; dsimp [det2D] at hdet_τ; linarith
    have hg_τ := (hDiskTris τ hτ).2.2
    have hdiff_μ : g₁ (x 0, x 1) u - g₁ (x 0, x 1) v = μ₀ := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at huτ hv_mem
      rcases huτ with rfl | rfl | rfl <;> rcases hv_mem with rfl | rfl | rfl
      · exact absurd rfl hvu
      · have hxy' : (x 0, x 1) = (μ₀ + μ₁ / 2 + μ₂ / 3) • qPos τ.1 +
            (μ₁ / 2 + μ₂ / 3) • qPos τ.2.1 + (μ₂ / 3) • qPos τ.2.2 := by
          rw [hxy_μ]; ext <;> simp [dTriCentroid2D, Prod.smul_fst, Prod.smul_snd] <;> ring
        rw [hxy', hg_τ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
        simp [simpBarycenter, h12, h12.symm, h13, h23]
      · have hxy' : (x 0, x 1) = (μ₀ + μ₁ / 2 + μ₂ / 3) • qPos τ.1 +
            (μ₂ / 3) • qPos τ.2.1 + (μ₁ / 2 + μ₂ / 3) • qPos τ.2.2 := by
          rw [hxy_μ]; ext <;> simp [dTriCentroid2D, Prod.smul_fst, Prod.smul_snd] <;> ring
        rw [hxy', hg_τ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
        simp [simpBarycenter, h12, h13, h13.symm, h23.symm]
      · have hxy' : (x 0, x 1) = (μ₁ / 2 + μ₂ / 3) • qPos τ.1 +
            (μ₀ + μ₁ / 2 + μ₂ / 3) • qPos τ.2.1 + (μ₂ / 3) • qPos τ.2.2 := by
          rw [hxy_μ]; ext <;> simp [dTriCentroid2D, Prod.smul_fst, Prod.smul_snd] <;> ring
        rw [hxy', hg_τ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
        simp [simpBarycenter, h12, h12.symm, h13, h23]
      · exact absurd rfl hvu
      · have hxy' : (x 0, x 1) = (μ₂ / 3) • qPos τ.1 +
            (μ₀ + μ₁ / 2 + μ₂ / 3) • qPos τ.2.1 + (μ₁ / 2 + μ₂ / 3) • qPos τ.2.2 := by
          rw [hxy_μ]; ext <;> simp [dTriCentroid2D, Prod.smul_fst, Prod.smul_snd] <;> ring
        rw [hxy', hg_τ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
        simp [simpBarycenter, h12.symm, h13.symm, h23, h23.symm]
      · have hxy' : (x 0, x 1) = (μ₁ / 2 + μ₂ / 3) • qPos τ.1 +
            (μ₂ / 3) • qPos τ.2.1 + (μ₀ + μ₁ / 2 + μ₂ / 3) • qPos τ.2.2 := by
          rw [hxy_μ]; ext <;> simp [dTriCentroid2D, Prod.smul_fst, Prod.smul_snd] <;> ring
        rw [hxy', hg_τ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
        simp [simpBarycenter, h12, h13, h13.symm, h23.symm]
      · have hxy' : (x 0, x 1) = (μ₂ / 3) • qPos τ.1 +
            (μ₁ / 2 + μ₂ / 3) • qPos τ.2.1 + (μ₀ + μ₁ / 2 + μ₂ / 3) • qPos τ.2.2 := by
          rw [hxy_μ]; ext <;> simp [dTriCentroid2D, Prod.smul_fst, Prod.smul_snd] <;> ring
        rw [hxy', hg_τ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
        simp [simpBarycenter, h12.symm, h13.symm, h23, h23.symm]
      · exact absurd rfl hvu
    have hdiff_s : g₁ (x 0, x 1) u - g₁ (x 0, x 1) v = (1 - s) + s * (g₁ p u - g₁ p v) := by
      rw [hg_ray]
      simp [simpBarycenter, hvu]
      ring
    have hp_v : g₁ p v < g₁ p u := hp_lt_all v hvu
    have hs_prod : 0 < s * (g₁ p u - g₁ p v) := mul_pos hs_pos (by linarith)
    dsimp only [s] at hdiff_s hs_prod
    linarith
  · 
    intro i j hij
    have hi_dom : i.val < (domTris2D u b).length := by
      simpa only [hlid_eq, List.length_map] using i.isLt
    have hj_dom : j.val < (domTris2D u b).length := by
      simpa only [hlid_eq, List.length_map] using j.isLt
    have hGet : ∀ k : Fin (lidTris u b).length,
        (lidTris u b)[k.val]'k.isLt =
          liftLidTri b ((domTris2D u b)[k.val]'(by simpa only [hlid_eq, List.length_map] using k.isLt)) := by
      intro k
      have hk_eq : (lidTris u b)[k.val]'k.isLt =
          ((domTris2D u b).map (liftLidTri b))[k.val]'(by simpa only [hlid_eq] using k.isLt) := by
        congr 1
      rw [hk_eq, List.getElem_map]
    change Disjoint
      (interior (polyCellSet (tetCell (O_u,
        ((lidTris u b)[i.val]'i.isLt).1,
        ((lidTris u b)[i.val]'i.isLt).2.1,
        ((lidTris u b)[i.val]'i.isLt).2.2))))
      (interior (polyCellSet (tetCell (O_u,
        ((lidTris u b)[j.val]'j.isLt).1,
        ((lidTris u b)[j.val]'j.isLt).2.1,
        ((lidTris u b)[j.val]'j.isLt).2.2))))
    rw [hGet i, hGet j, Set.disjoint_left]
    intro x hxi hxj
    let d_i := (domTris2D u b)[i.val]'hi_dom
    let d_j := (domTris2D u b)[j.val]'hj_dom
    have hpi : |x 2|⁻¹ • ((x 0, x 1) - (1 - |x 2|) • qPos u) ∈ triInt2D d_i :=
      ((hConeDecomp d_i (List.getElem_mem _)).2 x hxi).2.2.1
    have hpj : |x 2|⁻¹ • ((x 0, x 1) - (1 - |x 2|) • qPos u) ∈ triInt2D d_j :=
      ((hConeDecomp d_j (List.getElem_mem _)).2 x hxj).2.2.1
    have hDisj2D : Disjoint (triInt2D d_i) (triInt2D d_j) := by
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact List.Pairwise.rel_get_of_lt hDom_disj (a := ⟨i.val, hi_dom⟩) (b := ⟨j.val, hj_dom⟩) hlt
      · exact absurd (Fin.ext heq) hij
      · exact (List.Pairwise.rel_get_of_lt hDom_disj (a := ⟨j.val, hj_dom⟩) (b := ⟨i.val, hi_dom⟩) hgt).symm
    exact Set.disjoint_left.mp hDisj2D hpi hpj
  · 
    have hEqOn : Set.EqOn (Ψ_lid u b) ((Φ_lid2D u b) ∘ fun y : R3 => (y 0, y 1))
        (dualLid3D qPos dTris u b) := fun y _ => hΨ_eq y
    refine (hDom_cont.comp hCont_projXY.continuousOn ?_).congr hEqOn
    intro y hy
    exact hy.1
  · 
    intro F hF
    rw [hlid_eq] at hF
    rcases List.mem_map.mp hF with ⟨d, hd, rfl⟩
    obtain ⟨⟨A₂, hA₂⟩, ⟨r, hr_mem, hr_sub⟩⟩ := hDom_aff d hd
    obtain ⟨hw_notD, hwu, ht₁, hside_t₁, hs₁_sub, hs₂_sub, hverts_r, _, _⟩ := hRes_items r hr_mem
    refine ⟨⟨A₂.comp projXYLin.toAffineMap, ?_⟩,
      r.1, r.2.1, r.2.2.1, hw_notD, hwu, ht₁, hside_t₁, hs₁_sub, hs₂_sub, ?_⟩
    · intro y hy
      rw [hSurfHull_eq] at hy
      rcases hy with ⟨p, hp, rfl⟩
      rw [hΨ_eq]
      have hproj : ((liftAff b p) 0, (liftAff b p) 1) = p := by
        rw [hLiftAff_eq]; ext <;> simp [BraidClosure.mkR3]
      change Φ_lid2D u b ((liftAff b p) 0, (liftAff b p) 1) = A₂ ((liftAff b p) 0, (liftAff b p) 1)
      rw [hproj]
      exact hA₂ hp
    · rintro z ⟨y, hy, rfl⟩
      rw [hSurfHull_eq] at hy
      rcases hy with ⟨p, hp, rfl⟩
      have hproj : ((liftAff b p) 0, (liftAff b p) 1) = p := by
        rw [hLiftAff_eq]; ext <;> simp [BraidClosure.mkR3]
      rw [hΨ_eq, hproj]
      have hz_r : Φ_lid2D u b p ∈ flagTriHull r.2.2.2 :=
        hr_sub (Set.mem_image_of_mem _ hp)
      unfold flagTriHull at hz_r
      rwa [hverts_r] at hz_r
  · 
    intro y hy y_w hy_w hEq_lw
    let z := Ψ_lid u b y
    have hz_lid_car : z ∈ ⋃ r ∈ resFlags u b, flagTriHull r.2.2.2 := by
      dsimp only [z]
      rw [hΨ_eq]
      exact hDom_bij.mapsTo hy.1
    obtain ⟨⟨w, s₂_r, t₁_r, fTri_r⟩, hr_mem, hz_r⟩ := Set.mem_iUnion₂.mp hz_lid_car
    obtain ⟨hw_notD, hwu, _, _, _, _, _, _, hr_pts⟩ := hRes_items (w, s₂_r, t₁_r, fTri_r) hr_mem
    have hzu_eq_zw : z u = z w := (hr_pts z hz_r).1
    have hy_w' : y_w ∈ ⋃ F_w ∈ wallTris u b, surfTriHull F_w := hWall_car ▸ hy_w
    obtain ⟨F_w, hFw_mem, hyFw⟩ := Set.mem_iUnion₂.mp hy_w'
    obtain ⟨_, v', s'₂, t'₁, hv'_D, hv'u, ht'₁, hside_t'₁, hs'₁_sub, hs'₂_sub, hImg_w⟩ :=
      hWall_flag F_w hFw_mem
    have hz_wall_hull : z ∈ convexHull ℝ
        ({simpBarycenter K₁.n {u, v'}, simpBarycenter K₁.n s'₂,
          simpBarycenter K₁.n (tetFinset t'₁)} : Set (Fin K₁.n → ℝ)) := by
      dsimp only [z]; rw [hEq_lw]; exact hImg_w (Set.mem_image_of_mem _ hyFw)
    obtain ⟨α₁, α₂, α₃, hα₁, hα₂, hα₃, hα_sum, hz_α⟩ := hConv3 _ _ _ z hz_wall_hull
    have hcard_uv' : ({u, v'} : Finset (Fin K₁.n)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hv'u.symm]), Finset.card_singleton]
    have hlt1 : 2 < s'₂.card := hcard_uv' ▸ Finset.card_lt_card hs'₁_sub
    have hlt2 : s'₂.card < (tetFinset t'₁).card := Finset.card_lt_card hs'₂_sub
    have hle4 : (tetFinset t'₁).card ≤ 4 := hTetCardLe4 t'₁
    have hcard_s'₂ : s'₂.card = 3 := by omega
    have hcard_t'₁ : (tetFinset t'₁).card = 4 := by omega
    have hu_uv' : u ∈ ({u, v'} : Finset (Fin K₁.n)) := by simp
    have hu_s'₂ : u ∈ s'₂ := hs'₁_sub.1 hu_uv'
    have hu_t'₁ : u ∈ tetFinset t'₁ := hs'₂_sub.1 hu_s'₂
    have hv'_t'₁ : v' ∈ tetFinset t'₁ := hs'₂_sub.1 (hs'₁_sub.1 (by simp))
    have hw_ne_v' : w ≠ v' := fun heq => hw_notD (heq ▸ hv'_D)
    have hw_not_uv' : w ∉ ({u, v'} : Finset (Fin K₁.n)) := by simp [hwu, hw_ne_v']
    have hzu_val : z u = α₁ / 2 + α₂ / 3 + α₃ / 4 := by
      rw [hz_α]
      simp [simpBarycenter, hu_uv', hu_s'₂, hu_t'₁, hcard_uv', hcard_s'₂, hcard_t'₁]
      ring
    have hzw_val : z w = α₂ * (if w ∈ s'₂ then (1 / 3 : ℝ) else 0) +
        α₃ * (if w ∈ tetFinset t'₁ then (1 / 4 : ℝ) else 0) := by
      rw [hz_α]
      simp [simpBarycenter, hw_not_uv', hcard_s'₂, hcard_t'₁]
    have hle_s'₂ : (if w ∈ s'₂ then (1 / 3 : ℝ) else 0) ≤ 1 / 3 := by split_ifs <;> norm_num
    have hle_t'₁ : (if w ∈ tetFinset t'₁ then (1 / 4 : ℝ) else 0) ≤ 1 / 4 := by split_ifs <;> norm_num
    have hterm2 : 0 ≤ α₂ * (1 / 3 - if w ∈ s'₂ then (1 / 3 : ℝ) else 0) :=
      mul_nonneg hα₂ (by linarith)
    have hterm3 : 0 ≤ α₃ * (1 / 4 - if w ∈ tetFinset t'₁ then (1 / 4 : ℝ) else 0) :=
      mul_nonneg hα₃ (by linarith)
    have hα₁_zero : α₁ = 0 := by linarith [hzu_eq_zw, hzu_val, hzw_val]
    have hw_in_s'₂ : 0 < α₂ → w ∈ s'₂ := by
      intro hpos
      by_contra hnw
      simp only [hnw, ↓reduceIte] at hzw_val
      have : α₂ * (1 / 3) ≤ 0 := by linarith [hzu_eq_zw, hzu_val, hzw_val, hterm3]
      linarith
    have hw_in_t'₁ : w ∈ tetFinset t'₁ := by
      rcases eq_or_lt_of_le hα₂ with rfl | hα₂_pos
      · have hα₃_one : α₃ = 1 := by linarith
        by_contra hnw
        simp only [hnw, ↓reduceIte] at hzw_val
        rw [hα₁_zero, hα₃_one] at hzu_val
        rw [hα₃_one] at hzw_val
        linarith [hzu_eq_zw]
      · exact hs'₂_sub.1 (hw_in_s'₂ hα₂_pos)
    have hz_comb : z = α₂ • simpBarycenter K₁.n {u, v', w} +
        α₃ • simpBarycenter K₁.n (tetFinset t'₁) := by
      rcases eq_or_lt_of_le hα₂ with rfl | hα₂_pos
      · rw [hz_α, hα₁_zero]; module
      · have hs'₂_eq : s'₂ = {u, v', w} := by
          have hsub : ({u, v', w} : Finset (Fin K₁.n)) ⊆ s'₂ := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl
            · exact hu_s'₂
            · exact hs'₁_sub.1 (by simp)
            · exact hw_in_s'₂ hα₂_pos
          have hcard3 : ({u, v', w} : Finset (Fin K₁.n)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hv'u.symm, hwu.symm]),
                Finset.card_insert_of_notMem (by simp [hw_ne_v'.symm]),
                Finset.card_singleton]
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        rw [hz_α, hα₁_zero, zero_smul, zero_add, hs'₂_eq]
    obtain ⟨p₀, hp₀_gam, hy₀_lid, hy₀_wall, hy₀_weq⟩ :=
      hRimWitness t'₁ v' w α₂ α₃ ht'₁ hside_t'₁ hu_t'₁ hv'_t'₁ hv'_D hv'u hw_in_t'₁ hw_notD
        hα₂ hα₃ (by linarith)
    let y₀ := BraidClosure.mkR3 p₀.1 p₀.2 z_b
    have hy_eq_y₀ : y = y₀ := by
      apply hInj_lid hy hy₀_lid
      calc Ψ_lid u b y = z := rfl
        _ = Ψ_wall u b y₀ := hz_comb.trans hy₀_weq.symm
        _ = Ψ_lid u b y₀ := (hSeamTop p₀ hp₀_gam).symm
    have hyw_eq_y₀ : y_w = y₀ := by
      apply hWall_inj hy_w hy₀_wall
      rw [← hEq_lw, hy₀_weq, ← hz_comb]
    have hy₀_xy : (y₀ 0, y₀ 1) = p₀ := by ext <;> simp [y₀, BraidClosure.mkR3]
    exact ⟨by rw [hy_eq_y₀, hy₀_xy]; exact hp₀_gam, hyw_eq_y₀.trans hy_eq_y₀.symm⟩
  · 
    intro v hv hvu y hy hz_star_v
    let z := Ψ_lid u b y
    have hzu_le_zv : z u ≤ z v := hz_star_v.2 u
    have hz_lid_car : z ∈ ⋃ r ∈ resFlags u b, flagTriHull r.2.2.2 := by
      dsimp only [z]; rw [hΨ_eq]; exact hDom_bij.mapsTo hy.1
    obtain ⟨⟨w, s₂, t₁, fTri⟩, hr_mem, hz_r⟩ := Set.mem_iUnion₂.mp hz_lid_car
    obtain ⟨hw_notD, hwu, ht₁, hside_t₁, hs₁_sub, hs₂_sub, hverts_r, _, _⟩ :=
      hRes_items (w, s₂, t₁, fTri) hr_mem
    unfold flagTriHull at hz_r
    rw [hverts_r] at hz_r
    dsimp only at hw_notD hwu ht₁ hside_t₁ hs₁_sub hs₂_sub hz_r
    obtain ⟨lam₁, lam₂, lam₃, hlam₁, hlam₂, hlam₃, hlam_sum, hz_lam⟩ := hConv3 _ _ _ z hz_r
    have hcard_uw : ({u, w} : Finset (Fin K₁.n)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hwu.symm]), Finset.card_singleton]
    have hlt1 : 2 < s₂.card := hcard_uw ▸ Finset.card_lt_card hs₁_sub
    have hlt2 : s₂.card < (tetFinset t₁).card := Finset.card_lt_card hs₂_sub
    have hle4 : (tetFinset t₁).card ≤ 4 := hTetCardLe4 t₁
    have hcard_s₂ : s₂.card = 3 := by omega
    have hcard_t₁ : (tetFinset t₁).card = 4 := by omega
    have hu_uw : u ∈ ({u, w} : Finset (Fin K₁.n)) := by simp
    have hu_s₂ : u ∈ s₂ := hs₁_sub.1 hu_uw
    have hu_t₁ : u ∈ tetFinset t₁ := hs₂_sub.1 hu_s₂
    have hw_t₁ : w ∈ tetFinset t₁ := hs₂_sub.1 (hs₁_sub.1 (by simp))
    have hv_ne_w : v ≠ w := fun heq => hw_notD (heq ▸ hv)
    have hv_not_uw : v ∉ ({u, w} : Finset (Fin K₁.n)) := by simp [hvu, hv_ne_w]
    have hzu_val : z u = lam₁ / 2 + lam₂ / 3 + lam₃ / 4 := by
      rw [hz_lam]
      simp [simpBarycenter, hu_uw, hu_s₂, hu_t₁, hcard_uw, hcard_s₂, hcard_t₁]
      ring
    have hzv_val : z v = lam₂ * (if v ∈ s₂ then (1 / 3 : ℝ) else 0) +
        lam₃ * (if v ∈ tetFinset t₁ then (1 / 4 : ℝ) else 0) := by
      rw [hz_lam]
      simp [simpBarycenter, hv_not_uw, hcard_s₂, hcard_t₁]
    have hle_s₂ : (if v ∈ s₂ then (1 / 3 : ℝ) else 0) ≤ 1 / 3 := by split_ifs <;> norm_num
    have hle_t₁ : (if v ∈ tetFinset t₁ then (1 / 4 : ℝ) else 0) ≤ 1 / 4 := by split_ifs <;> norm_num
    have hterm2 : 0 ≤ lam₂ * (1 / 3 - if v ∈ s₂ then (1 / 3 : ℝ) else 0) :=
      mul_nonneg hlam₂ (by linarith)
    have hterm3 : 0 ≤ lam₃ * (1 / 4 - if v ∈ tetFinset t₁ then (1 / 4 : ℝ) else 0) :=
      mul_nonneg hlam₃ (by linarith)
    have hlam₁_zero : lam₁ = 0 := by linarith [hzu_le_zv, hzu_val, hzv_val]
    have hv_in_s₂ : 0 < lam₂ → v ∈ s₂ := by
      intro hpos
      by_contra hnv
      simp only [hnv, ↓reduceIte] at hzv_val
      have : lam₂ * (1 / 3) ≤ 0 := by linarith [hzu_le_zv, hzu_val, hzv_val, hterm3]
      linarith
    have hv_in_t₁ : v ∈ tetFinset t₁ := by
      rcases eq_or_lt_of_le hlam₂ with rfl | hlam₂_pos
      · have hlam₃_one : lam₃ = 1 := by linarith
        by_contra hnv
        simp only [hnv, ↓reduceIte] at hzv_val
        rw [hlam₁_zero, hlam₃_one] at hzu_val
        rw [hlam₃_one] at hzv_val
        linarith [hzu_le_zv]
      · exact hs₂_sub.1 (hv_in_s₂ hlam₂_pos)
    have hz_comb : z = lam₂ • simpBarycenter K₁.n {u, v, w} +
        lam₃ • simpBarycenter K₁.n (tetFinset t₁) := by
      rcases eq_or_lt_of_le hlam₂ with rfl | hlam₂_pos
      · rw [hz_lam, hlam₁_zero]; module
      · have hs₂_eq : s₂ = {u, v, w} := by
          have hsub : ({u, v, w} : Finset (Fin K₁.n)) ⊆ s₂ := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl
            · exact hu_s₂
            · exact hv_in_s₂ hlam₂_pos
            · exact hs₁_sub.1 (by simp)
          have hcard3 : ({u, v, w} : Finset (Fin K₁.n)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hvu.symm, hwu.symm]),
                Finset.card_insert_of_notMem (by simp [hv_ne_w]),
                Finset.card_singleton]
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        rw [hz_lam, hlam₁_zero, zero_smul, zero_add, hs₂_eq]
    obtain ⟨p₀, hp₀_gam, hy₀_lid, hy₀_wall, hy₀_weq⟩ :=
      hRimWitness t₁ v w lam₂ lam₃ ht₁ hside_t₁ hu_t₁ hv_in_t₁ hv hvu hw_t₁ hw_notD
        hlam₂ hlam₃ (by linarith)
    let y₀ := BraidClosure.mkR3 p₀.1 p₀.2 z_b
    have hy_eq_y₀ : y = y₀ := by
      apply hInj_lid hy hy₀_lid
      calc Ψ_lid u b y = z := rfl
        _ = Ψ_wall u b y₀ := hz_comb.trans hy₀_weq.symm
        _ = Ψ_lid u b y₀ := (hSeamTop p₀ hp₀_gam).symm
    have hwall_star_v : Ψ_wall u b y₀ ∈ dualStarCarrier3D K₁ v := by
      rw [hy₀_weq, ← hz_comb]; exact hz_star_v
    rw [hy_eq_y₀]
    exact (hWall_seam v hv hvu).1 y₀ hy₀_wall hwall_star_v
  · 
    intro y hy
    rw [hΨ_eq]
    exact hDom_bdry (y 0, y 1) hy.1


theorem conformed_disk_link_collar_and_residual_caps : PlanarSubdivPolyHomeoProp →
    ∀ (O_B : Set R3) (K K₁ : CombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ)),
      IsConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      ∃ (cupTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
        (Ψ_cup : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ)),
        ValidDualCupFamily K₁ DVerts qPos dTris g₁ cupTris Ψ_cup :=
by
  classical
  intro hPolyHomeo O_B K K₁ ι₁ g DVerts qPos dTris g₁ hConf
  have hChart : PuncturedCubeChartSpec := punctured_cube_bdry_18tri_frustum_chart
  obtain ⟨sideOfTet, dStarVerts, puncData, hSide⟩ :=
    conformed_disk_two_sided_link_hemispheres hPolyHomeo.1 hChart
      O_B K K₁ ι₁ g DVerts qPos dTris g₁ hConf
  obtain ⟨wallTris, Ψ_wall, rimSegs, hWall⟩ :=
    unordered_edge_wall_fan_strips hPolyHomeo.1
      O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts puncData hConf hSide
  obtain ⟨lidTris, Ψ_lid, hLid⟩ :=
    residual_link_cap_lid_homeo hPolyHomeo hChart
      O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts puncData
      wallTris Ψ_wall rimSegs hConf hSide hWall
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hSqTri, _, _, hDiskTris, _, _, _, _, _, _, _, _⟩ := hConf

  have hClosed_tri : ∀ F : R3 × R3 × R3, IsClosed (surfTriHull F) := by
    intro F
    let K_box : Set (ℝ × (ℝ × ℝ)) :=
      Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    let K_simp : Set (ℝ × (ℝ × ℝ)) :=
      K_box ∩ {p : ℝ × (ℝ × ℝ) | p.1 + p.2.1 + p.2.2 = 1}
    let φ : ℝ × (ℝ × ℝ) → R3 := fun p => p.1 • F.1 + p.2.1 • F.2.1 + p.2.2 • F.2.2
    have hComp_K : IsCompact K_simp := by
      have hComp_box : IsCompact K_box :=
        isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      have hCl_sum : IsClosed {p : ℝ × (ℝ × ℝ) | p.1 + p.2.1 + p.2.2 = 1} :=
        isClosed_eq
          (((continuous_fst).add (continuous_fst.comp continuous_snd)).add
            (continuous_snd.comp continuous_snd))
          continuous_const
      exact hComp_box.inter_right hCl_sum
    have hCont_φ : Continuous φ :=
      (((continuous_fst).smul continuous_const).add
        ((continuous_fst.comp continuous_snd).smul continuous_const)).add
        ((continuous_snd.comp continuous_snd).smul continuous_const)
    have hHull_eq : surfTriHull F = φ '' K_simp := by
      unfold surfTriHull surfTriVerts
      refine Set.Subset.antisymm ?_ ?_
      · have hSubF : ({F.1, F.2.1, F.2.2} : Set R3) ⊆ φ '' K_simp := by
          rintro x (rfl | rfl | rfl)
          · refine ⟨(1, (0, 0)), ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩,
              by norm_num⟩, ?_⟩
            dsimp [φ]; simp
          · refine ⟨(0, (1, 0)), ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩,
              by norm_num⟩, ?_⟩
            dsimp [φ]; simp
          · refine ⟨(0, (0, 1)), ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩,
              by norm_num⟩, ?_⟩
            dsimp [φ]; simp
        have hConv_img : Convex ℝ (φ '' K_simp) := by
          rintro _ ⟨⟨a₁, b₁, c₁⟩, ⟨⟨⟨ha₁0, _⟩, ⟨hb₁0, _⟩, ⟨hc₁0, _⟩⟩, hsum₁⟩, rfl⟩
                 _ ⟨⟨a₂, b₂, c₂⟩, ⟨⟨⟨ha₂0, _⟩, ⟨hb₂0, _⟩, ⟨hc₂0, _⟩⟩, hsum₂⟩, rfl⟩
                 r₁ r₂ hr₁ hr₂ hrsum
          have hsum₁' : a₁ + b₁ + c₁ = 1 := hsum₁
          have hsum₂' : a₂ + b₂ + c₂ = 1 := hsum₂
          refine ⟨(r₁ * a₁ + r₂ * a₂, (r₁ * b₁ + r₂ * b₂, r₁ * c₁ + r₂ * c₂)),
            ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩,
              by change (r₁ * a₁ + r₂ * a₂) + (r₁ * b₁ + r₂ * b₂) + (r₁ * c₁ + r₂ * c₂) = 1; nlinarith⟩, ?_⟩
          dsimp [φ]
          module
        exact convexHull_min hSubF hConv_img
      · rintro _ ⟨⟨a, b, c⟩, ⟨⟨⟨ha0, _⟩, ⟨hb0, _⟩, ⟨hc0, _⟩⟩, hsum⟩, rfl⟩
        have hsum' : a + b + c = 1 := hsum
        have h1 : F.1 ∈ convexHull ℝ ({F.1, F.2.1, F.2.2} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        have h2 : F.2.1 ∈ convexHull ℝ ({F.1, F.2.1, F.2.2} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        have h3 : F.2.2 ∈ convexHull ℝ ({F.1, F.2.1, F.2.2} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        have hConvH := convex_convexHull ℝ ({F.1, F.2.1, F.2.2} : Set R3)
        dsimp [φ]
        rcases eq_or_lt_of_le (add_nonneg hb0 hc0) with hbc0 | hbc_pos
        · have hb_eq : b = 0 := by linarith
          have hc_eq : c = 0 := by linarith
          have ha_eq : a = 1 := by linarith
          rw [ha_eq, hb_eq, hc_eq]
          simpa using h1
        · have hbc_ne : b + c ≠ 0 := ne_of_gt hbc_pos
          let q : R3 := (b / (b + c)) • F.2.1 + (c / (b + c)) • F.2.2
          have hq : q ∈ convexHull ℝ ({F.1, F.2.1, F.2.2} : Set R3) :=
            hConvH h2 h3 (div_nonneg hb0 (le_of_lt hbc_pos)) (div_nonneg hc0 (le_of_lt hbc_pos))
              (by rw [← add_div, div_self hbc_ne])
          have hcomb : a • F.1 + (b + c) • q ∈ convexHull ℝ ({F.1, F.2.1, F.2.2} : Set R3) :=
            hConvH h1 hq ha0 (le_of_lt hbc_pos) (by linarith)
          have hEqVec : a • F.1 + b • F.2.1 + c • F.2.2 = a • F.1 + (b + c) • q := by
            dsimp only [q]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc_ne,
                mul_div_cancel₀ _ hbc_ne, ← add_assoc]
          rwa [hEqVec]
    rw [hHull_eq]
    exact (hComp_K.image hCont_φ).isClosed

  have hClosed_list : ∀ L : List (R3 × R3 × R3), IsClosed (⋃ F ∈ L, surfTriHull F) := by
    intro L
    induction L with
    | nil =>
      simp
    | cons F rest ih =>
      have hEq : (⋃ x ∈ F :: rest, surfTriHull x) = surfTriHull F ∪ (⋃ x ∈ rest, surfTriHull x) := by
        ext y
        simp
      rw [hEq]
      exact (hClosed_tri F).union ih

  have hTriHull3 : ∀ (a b c p : ℝ × ℝ), p ∈ triHull2D (a, b, c) →
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        p = α • a + β • b + γ • c := by
    intro a b c p hp
    let S : Set (ℝ × ℝ) := {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
      α + β + γ = 1 ∧ q = α • a + β • b + γ • c}
    have hSub : ({a, b, c} : Set (ℝ × ℝ)) ⊆ S := by
      rintro q (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
    have hConv : Convex ℝ S := by
      rintro q₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
             q₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ r₁ r₂ hr₁ hr₂ hrsum
      refine ⟨r₁ * α₁ + r₂ * α₂, r₁ * β₁ + r₂ * β₂, r₁ * γ₁ + r₂ * γ₂,
        by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
      ext <;> simp [Prod.smul_fst, Prod.smul_snd] <;> ring
    exact convexHull_min hSub hConv hp

  have hGammaSubStar : ∀ x : Fin K₁.n,
      dualGammaInt2D qPos dTris x ⊆ dualStar2D qPos dTris x := by
    rintro x p ⟨τ, hτ, hxτ, v, hv, hp_seg⟩
    refine ⟨τ, hτ, hxτ, v, hv, ?_⟩
    rcases hp_seg with ⟨a, b, ha, hb, hab, rfl⟩
    unfold triHull2D
    have hm : (1 / 2 : ℝ) • qPos x + (1 / 2 : ℝ) • qPos v ∈
        convexHull ℝ ({qPos x, (1 / 2 : ℝ) • qPos x + (1 / 2 : ℝ) • qPos v,
          dTriCentroid2D qPos τ} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have hc : dTriCentroid2D qPos τ ∈
        convexHull ℝ ({qPos x, (1 / 2 : ℝ) • qPos x + (1 / 2 : ℝ) • qPos v,
          dTriCentroid2D qPos τ} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    exact (convex_convexHull ℝ _) hm hc ha hb hab

  have hStarMax : ∀ u ∈ DVerts, ∀ p ∈ dualStar2D qPos dTris u,
      (∀ i : Fin K₁.n, g₁ p i ≤ g₁ p u) ∧
      ((∀ i : Fin K₁.n, i ≠ u → g₁ p i < g₁ p u) ∨ p ∈ dualGammaInt2D qPos dTris u) := by
    intro u _ p ⟨τ, hτ, huτ, w, hw_sdiff, hp_tri⟩
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hp_eq⟩ := hTriHull3 _ _ _ p hp_tri
    have hdet : 0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by
      have hmem_map : (qPos τ.1, qPos τ.2.1, qPos τ.2.2) ∈
          dTris.map (fun t => (qPos t.1, qPos t.2.1, qPos t.2.2)) :=
        List.mem_map.mpr ⟨τ, hτ, rfl⟩
      exact hSqTri.1 _ hmem_map
    have h12 : τ.1 ≠ τ.2.1 := by
      intro heq; rw [heq] at hdet; simp [det2D] at hdet
    have h13 : τ.1 ≠ τ.2.2 := by
      intro heq; rw [heq] at hdet; simp [det2D] at hdet
    have h23 : τ.2.1 ≠ τ.2.2 := by
      intro heq; rw [heq] at hdet; dsimp [det2D] at hdet; linarith
    have hw_mem : w ∈ dTriFinset τ := (Finset.mem_sdiff.mp hw_sdiff).1
    have hwu : w ≠ u := by
      intro heq
      exact (Finset.mem_sdiff.mp hw_sdiff).2 (Finset.mem_singleton.mpr heq)
    have hgτ := (hDiskTris τ hτ).2.2
    have hForm : ∃ z : Fin K₁.n, z ≠ u ∧ w ≠ z ∧
        ∀ i : Fin K₁.n, g₁ p i =
          (if i = u then α + β / 2 + γ / 3 else 0) +
          (if i = w then β / 2 + γ / 3 else 0) +
          (if i = z then γ / 3 else 0) := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at huτ hw_mem
      rcases huτ with rfl | rfl | rfl <;> rcases hw_mem with rfl | rfl | rfl
      · exact absurd rfl hwu
      · refine ⟨τ.2.2, h13.symm, h23, fun i => ?_⟩
        have hp' : p = (α + β / 2 + γ / 3) • qPos τ.1 +
            (β / 2 + γ / 3) • qPos τ.2.1 + (γ / 3) • qPos τ.2.2 := by
          rw [hp_eq]
          ext <;> simp [dTriCentroid2D, Prod.smul_fst, Prod.smul_snd] <;> ring
        rw [hp', hgτ (α + β / 2 + γ / 3) (β / 2 + γ / 3) (γ / 3)
          (by linarith) (by linarith) (by linarith) (by linarith)]
        simp [simpBarycenter]
      · refine ⟨τ.2.1, h12.symm, h23.symm, fun i => ?_⟩
        have hp' : p = (α + β / 2 + γ / 3) • qPos τ.1 +
            (γ / 3) • qPos τ.2.1 + (β / 2 + γ / 3) • qPos τ.2.2 := by
          rw [hp_eq]
          ext <;> simp [dTriCentroid2D, Prod.smul_fst, Prod.smul_snd] <;> ring
        rw [hp', hgτ (α + β / 2 + γ / 3) (γ / 3) (β / 2 + γ / 3)
          (by linarith) (by linarith) (by linarith) (by linarith)]
        simp [simpBarycenter]
        ring
      · refine ⟨τ.2.2, h23.symm, h13, fun i => ?_⟩
        have hp' : p = (β / 2 + γ / 3) • qPos τ.1 +
            (α + β / 2 + γ / 3) • qPos τ.2.1 + (γ / 3) • qPos τ.2.2 := by
          rw [hp_eq]
          ext <;> simp [dTriCentroid2D, Prod.smul_fst, Prod.smul_snd] <;> ring
        rw [hp', hgτ (β / 2 + γ / 3) (α + β / 2 + γ / 3) (γ / 3)
          (by linarith) (by linarith) (by linarith) (by linarith)]
        simp [simpBarycenter]
        ring
      · exact absurd rfl hwu
      · refine ⟨τ.1, h12, h13.symm, fun i => ?_⟩
        have hp' : p = (γ / 3) • qPos τ.1 +
            (α + β / 2 + γ / 3) • qPos τ.2.1 + (β / 2 + γ / 3) • qPos τ.2.2 := by
          rw [hp_eq]
          ext <;> simp [dTriCentroid2D, Prod.smul_fst, Prod.smul_snd] <;> ring
        rw [hp', hgτ (γ / 3) (α + β / 2 + γ / 3) (β / 2 + γ / 3)
          (by linarith) (by linarith) (by linarith) (by linarith)]
        simp [simpBarycenter]
        ring
      · refine ⟨τ.2.1, h23, h12, fun i => ?_⟩
        have hp' : p = (β / 2 + γ / 3) • qPos τ.1 +
            (γ / 3) • qPos τ.2.1 + (α + β / 2 + γ / 3) • qPos τ.2.2 := by
          rw [hp_eq]
          ext <;> simp [dTriCentroid2D, Prod.smul_fst, Prod.smul_snd] <;> ring
        rw [hp', hgτ (β / 2 + γ / 3) (γ / 3) (α + β / 2 + γ / 3)
          (by linarith) (by linarith) (by linarith) (by linarith)]
        simp [simpBarycenter]
        ring
      · refine ⟨τ.1, h13, h12.symm, fun i => ?_⟩
        have hp' : p = (γ / 3) • qPos τ.1 +
            (β / 2 + γ / 3) • qPos τ.2.1 + (α + β / 2 + γ / 3) • qPos τ.2.2 := by
          rw [hp_eq]
          ext <;> simp [dTriCentroid2D, Prod.smul_fst, Prod.smul_snd] <;> ring
        rw [hp', hgτ (γ / 3) (β / 2 + γ / 3) (α + β / 2 + γ / 3)
          (by linarith) (by linarith) (by linarith) (by linarith)]
        simp [simpBarycenter]
        ring
      · exact absurd rfl hwu
    obtain ⟨z, hzu, hwz, hgi⟩ := hForm
    have hgu : g₁ p u = α + β / 2 + γ / 3 := by
      rw [hgi u]
      simp [hwu.symm, hzu.symm]
    refine ⟨?_, ?_⟩
    · intro i
      rw [hgu, hgi i]
      by_cases hiu : i = u
      · subst hiu; simp [hwu.symm, hzu.symm]
      · by_cases hiw : i = w
        · subst hiw; simp [hiu, hwz]; linarith
        · by_cases hiz : i = z
          · subst hiz; simp [hiu, hiw]; linarith
          · simp [hiu, hiw, hiz]; linarith
    · rcases eq_or_lt_of_le hα with rfl | hα_pos
      · right
        refine ⟨τ, hτ, huτ, w, hw_sdiff, ?_⟩
        refine ⟨β, γ, hβ, hγ, by linarith, ?_⟩
        rw [hp_eq, zero_smul, zero_add]
      · left
        intro i hiu
        rw [hgu, hgi i]
        by_cases hiw : i = w
        · subst hiw; simp [hiu, hwz]; linarith
        · by_cases hiz : i = z
          · subst hiz; simp [hiu, hiw]; linarith
          · simp [hiu, hiw, hiz]; linarith

  have hStarInter : ∀ u ∈ DVerts, ∀ v ∈ DVerts, v ≠ u →
      ∀ p : ℝ × ℝ, p ∈ dualStar2D qPos dTris u → p ∈ dualStar2D qPos dTris v →
        p ∈ dualGammaInt2D qPos dTris u ∧ p ∈ dualGammaInt2D qPos dTris v := by
    intro u hu v hv hvu p hpu hpv
    have hle_vu : g₁ p u ≤ g₁ p v := (hStarMax v hv p hpv).1 u
    have hle_uv : g₁ p v ≤ g₁ p u := (hStarMax u hu p hpu).1 v
    have hgu : p ∈ dualGammaInt2D qPos dTris u := by
      rcases (hStarMax u hu p hpu).2 with hlt | hgam
      · exfalso; linarith [hlt v hvu]
      · exact hgam
    have hgv : p ∈ dualGammaInt2D qPos dTris v := by
      rcases (hStarMax v hv p hpv).2 with hlt | hgam
      · exfalso; linarith [hlt u hvu.symm]
      · exact hgam
    exact ⟨hgu, hgv⟩

  have hEtaR3 : ∀ y : R3, BraidClosure.mkR3 (y 0) (y 1) (y 2) = y := by
    intro y
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3]

  let cupTris : Fin K₁.n → Bool → List (R3 × R3 × R3) :=
    fun u b => if u ∈ DVerts then wallTris u b ++ lidTris u b else []
  let Ψ_cup : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ) :=
    fun u b y =>
      if u ∈ DVerts then
        if y ∈ dualLid3D qPos dTris u b then Ψ_lid u b y else Ψ_wall u b y
      else 0

  have hCupEq : ∀ u ∈ DVerts, ∀ b : Bool,
      Set.EqOn (Ψ_cup u b) (Ψ_lid u b) (dualLid3D qPos dTris u b) ∧
      Set.EqOn (Ψ_cup u b) (Ψ_wall u b) (dualWall3D qPos dTris u b) := by
    intro u hu b
    obtain ⟨_, _, _, _, _, _, hSeam, _, _, _⟩ := hLid u hu b
    refine ⟨?_, ?_⟩
    · intro y hy
      dsimp only [Ψ_cup]
      simp only [hu, hy, ↓reduceIte]
    · intro y hy
      dsimp only [Ψ_cup]
      simp only [hu, ↓reduceIte]
      by_cases hy_lid : y ∈ dualLid3D qPos dTris u b
      · simp only [hy_lid, ↓reduceIte]
        have hy_mk : y = BraidClosure.mkR3 (y 0) (y 1) (if b then 1 else -1) := by
          rw [← hy_lid.2]
          exact (hEtaR3 y).symm
        rw [hy_mk]
        exact hSeam (y 0, y 1) hy.1
      · simp only [hy_lid, ↓reduceIte]

  have hCupUnion : ∀ u : Fin K₁.n, ∀ b : Bool,
      dualCup3D qPos dTris u b = dualLid3D qPos dTris u b ∪ dualWall3D qPos dTris u b := by
    intro u b
    rfl

  have hSuppSide : ∀ u ∈ DVerts, ∀ b : Bool, ∀ y ∈ dualCup3D qPos dTris u b,
      (∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ u ∈ tetFinset t₁ ∧
        ∀ i : Fin K₁.n, 0 < Ψ_cup u b y i → i ∈ tetFinset t₁) ∧
      (y 2 ≠ 0 → ∃ w ∉ DVerts, 0 < Ψ_cup u b y w) := by
    intro u hu b y hy
    obtain ⟨hEq_lid, hEq_wall⟩ := hCupEq u hu b
    obtain ⟨hWall_car, _, _, _, _, hWall_flag, _, hWall_pos, _, _, _⟩ := hWall u hu b
    obtain ⟨hLid_car, _, _, _, _, hLid_flag, _, _, _, _⟩ := hLid u hu b
    have hZeroOut : ∀ (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
        (s₁ s₂ : Finset (Fin K₁.n)),
        s₁ ⊆ tetFinset t₁ → s₂ ⊆ tetFinset t₁ →
        ∀ z ∈ convexHull ℝ ({simpBarycenter K₁.n s₁, simpBarycenter K₁.n s₂,
          simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)),
        ∀ i : Fin K₁.n, 0 < z i → i ∈ tetFinset t₁ := by
      intro t₁ s₁ s₂ hs₁ hs₂ z hz
      let S₀ : Set (Fin K₁.n → ℝ) := {w | ∀ i : Fin K₁.n, i ∉ tetFinset t₁ → w i = 0}
      have hSub₀ : ({simpBarycenter K₁.n s₁, simpBarycenter K₁.n s₂,
          simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) ⊆ S₀ := by
        rintro w (rfl | rfl | rfl) i hi
        · have hi₁ : i ∉ s₁ := fun h => hi (hs₁ h)
          simp [simpBarycenter, hi₁]
        · have hi₂ : i ∉ s₂ := fun h => hi (hs₂ h)
          simp [simpBarycenter, hi₂]
        · simp [simpBarycenter, hi]
      have hConv₀ : Convex ℝ S₀ := by
        intro w₁ hw₁ w₂ hw₂ a₁ a₂ _ _ _ i hi
        simp [hw₁ i hi, hw₂ i hi]
      have hz₀ : z ∈ S₀ := convexHull_min hSub₀ hConv₀ hz
      intro i hpos
      by_contra hni
      rw [hz₀ i hni] at hpos
      exact lt_irrefl 0 hpos
    rw [hCupUnion] at hy
    rcases hy with hy_lid | hy_wall
    · have hy_lid' : y ∈ ⋃ F ∈ lidTris u b, surfTriHull F := hLid_car ▸ hy_lid
      obtain ⟨F, hF, hyF⟩ := Set.mem_iUnion₂.mp hy_lid'
      obtain ⟨_, w, s₂, t₁, hwNotD, _, ht₁, hSide_t₁, hs₁_sub, hs₂_sub, hImg⟩ := hLid_flag F hF
      have hz_mem : Ψ_cup u b y ∈ convexHull ℝ
          ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
            simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) := by
        rw [hEq_lid hy_lid]
        exact hImg (Set.mem_image_of_mem _ hyF)
      have hu_tet : u ∈ tetFinset t₁ := hs₂_sub.1 (hs₁_sub.1 (by simp))
      refine ⟨⟨t₁, ht₁, hSide_t₁, hu_tet,
        hZeroOut t₁ {u, w} s₂ (hs₁_sub.1.trans hs₂_sub.1) hs₂_sub.1 _ hz_mem⟩, ?_⟩
      intro _
      refine ⟨w, hwNotD, ?_⟩
      let S_pos : Set (Fin K₁.n → ℝ) := {z | 0 < z w}
      have hSub_pos : ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
          simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) ⊆ S_pos := by
        have hw₁ : w ∈ ({u, w} : Finset (Fin K₁.n)) := by simp
        have hw₂ : w ∈ s₂ := hs₁_sub.1 hw₁
        have hw₃ : w ∈ tetFinset t₁ := hs₂_sub.1 hw₂
        rintro z (rfl | rfl | rfl)
        · change 0 < simpBarycenter K₁.n {u, w} w
          simp only [simpBarycenter, hw₁, ↓reduceIte, one_div, inv_pos, Nat.cast_pos]
          exact Finset.card_pos.mpr ⟨w, hw₁⟩
        · change 0 < simpBarycenter K₁.n s₂ w
          simp only [simpBarycenter, hw₂, ↓reduceIte, one_div, inv_pos, Nat.cast_pos]
          exact Finset.card_pos.mpr ⟨w, hw₂⟩
        · change 0 < simpBarycenter K₁.n (tetFinset t₁) w
          simp only [simpBarycenter, hw₃, ↓reduceIte, one_div, inv_pos, Nat.cast_pos]
          exact Finset.card_pos.mpr ⟨w, hw₃⟩
      have hConv_pos : Convex ℝ S_pos := by
        intro z₁ hz₁ z₂ hz₂ a₁ a₂ ha₁ ha₂ hsum_a
        change 0 < a₁ * z₁ w + a₂ * z₂ w
        have hz₁' : 0 < z₁ w := hz₁
        have hz₂' : 0 < z₂ w := hz₂
        rcases eq_or_lt_of_le ha₁ with rfl | ha₁_pos
        · have ha₂_one : a₂ = 1 := by linarith
          rw [ha₂_one]; linarith
        · nlinarith
      exact convexHull_min hSub_pos hConv_pos hz_mem
    · have hy_wall' : y ∈ ⋃ F ∈ wallTris u b, surfTriHull F := hWall_car ▸ hy_wall
      obtain ⟨F, hF, hyF⟩ := Set.mem_iUnion₂.mp hy_wall'
      obtain ⟨_, v, s₂, t₁, _, _, ht₁, hSide_t₁, hs₁_sub, hs₂_sub, hImg⟩ := hWall_flag F hF
      have hz_mem : Ψ_cup u b y ∈ convexHull ℝ
          ({simpBarycenter K₁.n {u, v}, simpBarycenter K₁.n s₂,
            simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) := by
        rw [hEq_wall hy_wall]
        exact hImg (Set.mem_image_of_mem _ hyF)
      have hu_tet : u ∈ tetFinset t₁ := hs₂_sub.1 (hs₁_sub.1 (by simp))
      refine ⟨⟨t₁, ht₁, hSide_t₁, hu_tet,
        hZeroOut t₁ {u, v} s₂ (hs₁_sub.1.trans hs₂_sub.1) hs₂_sub.1 _ hz_mem⟩, ?_⟩
      intro hy2
      rw [hEq_wall hy_wall]
      exact hWall_pos y hy_wall hy2

  refine ⟨cupTris, Ψ_cup, ?_⟩
  intro u hu b
  let O_u : R3 := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
  have hcup_eq_list : cupTris u b = wallTris u b ++ lidTris u b := by
    dsimp only [cupTris]
    simp only [hu, ↓reduceIte]
  obtain ⟨hEq_lid, hEq_wall⟩ := hCupEq u hu b
  obtain ⟨hWall_car, hWall_det, hWall_disj, hWall_cont, hWall_inj, hWall_flag,
    hWall_eq0, _, hWall_seam, hWall_bdry, _⟩ := hWall u hu b
  obtain ⟨hLid_car, hLid_det, hLid_disj, hLid_cont, hLid_inj, hLid_flag,
    _, hLid_sep, hLid_conf, hLid_bdry⟩ := hLid u hu b

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    rw [hCupUnion, hcup_eq_list, hLid_car, hWall_car]
    ext y
    simp only [Set.mem_union, Set.mem_iUnion, List.mem_append]
    constructor
    · rintro (⟨F, hFl, hy⟩ | ⟨F, hFw, hy⟩)
      · exact ⟨F, Or.inr hFl, hy⟩
      · exact ⟨F, Or.inl hFw, hy⟩
    · rintro ⟨F, hFw | hFl, hy⟩
      · exact Or.inr ⟨F, hFw, hy⟩
      · exact Or.inl ⟨F, hFl, hy⟩
  · 
    intro F hF
    rw [hcup_eq_list] at hF
    rcases List.mem_append.mp hF with hFw | hFl
    · exact (hWall_det F hFw).1
    · exact (hLid_det F hFl).1
  · 
    intro i j hij
    have hi_len : i.val < (wallTris u b).length + (lidTris u b).length := by
      simpa only [hcup_eq_list, List.length_append] using i.isLt
    have hj_len : j.val < (wallTris u b).length + (lidTris u b).length := by
      simpa only [hcup_eq_list, List.length_append] using j.isLt
    have hGet : ∀ k : Fin (cupTris u b).length,
        (cupTris u b)[k.val]'k.isLt =
          (wallTris u b ++ lidTris u b)[k.val]'(by simpa only [hcup_eq_list] using k.isLt) := by
      intro k
      congr 1
    change Disjoint
      (interior (polyCellSet (tetCell (O_u,
        ((cupTris u b)[i.val]'i.isLt).1,
        ((cupTris u b)[i.val]'i.isLt).2.1,
        ((cupTris u b)[i.val]'i.isLt).2.2))))
      (interior (polyCellSet (tetCell (O_u,
        ((cupTris u b)[j.val]'j.isLt).1,
        ((cupTris u b)[j.val]'j.isLt).2.1,
        ((cupTris u b)[j.val]'j.isLt).2.2))))
    rw [hGet i, hGet j]
    by_cases hi : i.val < (wallTris u b).length <;> by_cases hj : j.val < (wallTris u b).length
    · rw [List.getElem_append_left hi, List.getElem_append_left hj]
      refine hWall_disj ⟨i.val, hi⟩ ⟨j.val, hj⟩ ?_
      intro h
      exact hij (Fin.ext (Fin.mk.inj h))
    · rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
      rw [Set.disjoint_left]
      intro x hx_w hx_l
      have hFw_mem : (wallTris u b)[i.val]'hi ∈ wallTris u b := List.getElem_mem _
      have hj2 : j.val - (wallTris u b).length < (lidTris u b).length := by omega
      have hFl_mem : (lidTris u b)[j.val - (wallTris u b).length]'hj2 ∈ lidTris u b :=
        List.getElem_mem _
      obtain ⟨τ, hτ, huτ, v, hv, μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hsum, hxy, hlt_w⟩ :=
        (hWall_det _ hFw_mem).2 x hx_w
      have hlt_l : μ₁ + μ₂ < |x 2| :=
        (hLid_det _ hFl_mem).2 x hx_l τ hτ huτ v hv μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hsum hxy
      linarith
    · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
      rw [Set.disjoint_left]
      intro x hx_l hx_w
      have hi2 : i.val - (wallTris u b).length < (lidTris u b).length := by omega
      have hFl_mem : (lidTris u b)[i.val - (wallTris u b).length]'hi2 ∈ lidTris u b :=
        List.getElem_mem _
      have hFw_mem : (wallTris u b)[j.val]'hj ∈ wallTris u b := List.getElem_mem _
      obtain ⟨τ, hτ, huτ, v, hv, μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hsum, hxy, hlt_w⟩ :=
        (hWall_det _ hFw_mem).2 x hx_w
      have hlt_l : μ₁ + μ₂ < |x 2| :=
        (hLid_det _ hFl_mem).2 x hx_l τ hτ huτ v hv μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hsum hxy
      linarith
    · have hi2 : i.val - (wallTris u b).length < (lidTris u b).length := by omega
      have hj2 : j.val - (wallTris u b).length < (lidTris u b).length := by omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
      refine hLid_disj ⟨i.val - (wallTris u b).length, hi2⟩
        ⟨j.val - (wallTris u b).length, hj2⟩ ?_
      intro h
      have hval : i.val - (wallTris u b).length = j.val - (wallTris u b).length := Fin.mk.inj h
      exact hij (Fin.ext (by omega))
  · 
    rw [hCupUnion]
    have hCl_lid : IsClosed (dualLid3D qPos dTris u b) := by
      rw [hLid_car]; exact hClosed_list _
    have hCl_wall : IsClosed (dualWall3D qPos dTris u b) := by
      rw [hWall_car]; exact hClosed_list _
    exact (hLid_cont.congr hEq_lid).union_of_isClosed (hWall_cont.congr hEq_wall) hCl_lid hCl_wall
  · 
    intro y₁ hy₁ y₂ hy₂ hEq
    rw [hCupUnion] at hy₁ hy₂
    rcases hy₁ with hL₁ | hW₁ <;> rcases hy₂ with hL₂ | hW₂
    · rw [hEq_lid hL₁, hEq_lid hL₂] at hEq
      exact hLid_inj hL₁ hL₂ hEq
    · rw [hEq_lid hL₁, hEq_wall hW₂] at hEq
      exact (hLid_sep y₁ hL₁ y₂ hW₂ hEq).2.symm
    · rw [hEq_wall hW₁, hEq_lid hL₂] at hEq
      exact (hLid_sep y₂ hL₂ y₁ hW₁ hEq.symm).2
    · rw [hEq_wall hW₁, hEq_wall hW₂] at hEq
      exact hWall_inj hW₁ hW₂ hEq
  · 
    intro F hF
    rw [hcup_eq_list] at hF
    rcases List.mem_append.mp hF with hFw | hFl
    · have hSub_w : surfTriHull F ⊆ dualWall3D qPos dTris u b := by
        intro y hy
        rw [hWall_car]
        exact Set.mem_iUnion₂.mpr ⟨F, hFw, hy⟩
      obtain ⟨⟨A, hA⟩, v, s₂, t₁, _, hvu, ht₁, _, hs₁_sub, hs₂_sub, hImg⟩ := hWall_flag F hFw
      have hu_ssub : ({u} : Finset (Fin K₁.n)) ⊂ {u, v} := by
        rw [Finset.ssubset_iff_of_subset (by intro x hx; simp at hx; simp [hx])]
        exact ⟨v, by simp, by simp [hvu]⟩
      refine ⟨⟨A, (hEq_wall.mono hSub_w).trans hA⟩, {u, v}, s₂, t₁, ht₁, hu_ssub, hs₁_sub, hs₂_sub, ?_⟩
      rw [(hEq_wall.mono hSub_w).image_eq]
      exact hImg
    · have hSub_l : surfTriHull F ⊆ dualLid3D qPos dTris u b := by
        intro y hy
        rw [hLid_car]
        exact Set.mem_iUnion₂.mpr ⟨F, hFl, hy⟩
      obtain ⟨⟨A, hA⟩, w, s₂, t₁, _, hwu, ht₁, _, hs₁_sub, hs₂_sub, hImg⟩ := hLid_flag F hFl
      have hu_ssub : ({u} : Finset (Fin K₁.n)) ⊂ {u, w} := by
        rw [Finset.ssubset_iff_of_subset (by intro x hx; simp at hx; simp [hx])]
        exact ⟨w, by simp, by simp [hwu]⟩
      refine ⟨⟨A, (hEq_lid.mono hSub_l).trans hA⟩, {u, w}, s₂, t₁, ht₁, hu_ssub, hs₁_sub, hs₂_sub, ?_⟩
      rw [(hEq_lid.mono hSub_l).image_eq]
      exact hImg
  · 
    intro p hp
    have hy_wall : BraidClosure.mkR3 p.1 p.2 0 ∈ dualWall3D qPos dTris u b := by
      refine ⟨?_, ?_⟩
      · have h0 : (BraidClosure.mkR3 p.1 p.2 0) 0 = p.1 := by simp [BraidClosure.mkR3]
        have h1 : (BraidClosure.mkR3 p.1 p.2 0) 1 = p.2 := by simp [BraidClosure.mkR3]
        rw [h0, h1]
        exact hp
      · have h2 : (BraidClosure.mkR3 p.1 p.2 0) 2 = 0 := by simp [BraidClosure.mkR3]
        rw [h2]
        cases b <;> norm_num
    rw [hEq_wall hy_wall]
    exact hWall_eq0 p hp
  · 
    intro y₁ hy₁ y₂ hy₂ hEq_tf
    obtain ⟨⟨t_pos, ht_pos, hSide_pos, hu_pos, hSupp_pos⟩, hPos_pos⟩ := hSuppSide u hu true y₁ hy₁
    obtain ⟨⟨t_neg, ht_neg, hSide_neg, hu_neg, hSupp_neg⟩, hPos_neg⟩ := hSuppSide u hu false y₂ hy₂
    have hSideEq_w : ∀ t_a ∈ K₁.tets, ∀ t_b ∈ K₁.tets,
        u ∈ tetFinset t_a → u ∈ tetFinset t_b →
        ∀ w : Fin K₁.n, w ∉ DVerts → w ∈ tetFinset t_a → w ∈ tetFinset t_b →
          sideOfTet t_a = sideOfTet t_b := (hSide.2.2 u hu true).2.2.1
    refine ⟨?_, ?_⟩
    · by_contra hy₁_ne
      obtain ⟨w, hwNotD, hw_pos₁⟩ := hPos_pos hy₁_ne
      have hw_pos₂ : 0 < Ψ_cup u false y₂ w := hEq_tf ▸ hw_pos₁
      have hEqBool : sideOfTet t_pos = sideOfTet t_neg :=
        hSideEq_w t_pos ht_pos t_neg ht_neg hu_pos hu_neg w hwNotD
          (hSupp_pos w hw_pos₁) (hSupp_neg w hw_pos₂)
      rw [hSide_pos, hSide_neg] at hEqBool
      exact absurd hEqBool Bool.noConfusion
    · by_contra hy₂_ne
      obtain ⟨w, hwNotD, hw_pos₂⟩ := hPos_neg hy₂_ne
      have hw_pos₁ : 0 < Ψ_cup u true y₁ w := hEq_tf.symm ▸ hw_pos₂
      have hEqBool : sideOfTet t_pos = sideOfTet t_neg :=
        hSideEq_w t_pos ht_pos t_neg ht_neg hu_pos hu_neg w hwNotD
          (hSupp_pos w hw_pos₁) (hSupp_neg w hw_pos₂)
      rw [hSide_pos, hSide_neg] at hEqBool
      exact absurd hEqBool Bool.noConfusion
  · 
    intro v hv hvu
    refine ⟨?_, ?_⟩
    · intro y hy hStar_v
      rw [hCupUnion] at hy
      rcases hy with hy_lid | hy_wall
      · rw [hEq_lid hy_lid] at hStar_v
        exact hLid_conf v hv hvu y hy_lid hStar_v
      · rw [hEq_wall hy_wall] at hStar_v
        exact (hWall_seam v hv hvu).1 y hy_wall hStar_v
    · rintro y ⟨hy_u, hy_v⟩
      have hp_u : (y 0, y 1) ∈ dualStar2D qPos dTris u := by
        rcases hy_u with hL | hW
        · exact hL.1
        · exact hGammaSubStar u hW.1
      have hp_v : (y 0, y 1) ∈ dualStar2D qPos dTris v := by
        rcases hy_v with hL | hW
        · exact hL.1
        · exact hGammaSubStar v hW.1
      obtain ⟨hgam_u, hgam_v⟩ := hStarInter u hu v hv hvu (y 0, y 1) hp_u hp_v
      have hz_range : if b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0 := by
        rcases hy_u with hL | hW
        · rw [hL.2]
          cases b <;> norm_num
        · exact hW.2
      have hy_wu : y ∈ dualWall3D qPos dTris u b := ⟨hgam_u, hz_range⟩
      have hy_wv : y ∈ dualWall3D qPos dTris v b := ⟨hgam_v, hz_range⟩
      have hEq_wall_v : Set.EqOn (Ψ_cup v b) (Ψ_wall v b) (dualWall3D qPos dTris v b) :=
        (hCupEq v hv b).2
      rw [hEq_wall hy_wu, hEq_wall_v hy_wv]
      exact (hWall_seam v hv hvu).2 y ⟨hy_wu, hy_wv⟩
  · 
    intro y hy
    rw [hCupUnion] at hy
    rcases hy with hy_lid | hy_wall
    · rw [hEq_lid hy_lid]
      exact hLid_bdry y hy_lid
    · rw [hEq_wall hy_wall]
      exact hWall_bdry y hy_wall


theorem dual_star_cone_prism_bicollar_assembly : ∀ (O_B : Set R3) (K K₁ : CombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
      (cupTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
      (Ψ_cup : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ)),
      IsConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      ValidDualCupFamily K₁ DVerts qPos dTris g₁ cupTris Ψ_cup →
      ∃ (cells : List PolyCell3) (B₁ : R3 → (Fin K₁.n → ℝ)),
        ContinuousOn B₁ (closedCube3 1) ∧
        Set.InjOn B₁ (closedCube3 1) ∧
        Set.MapsTo B₁ (closedCube3 1) K₁.carrier ∧
        IsPolyCellPartition (closedCube3 1) cells ∧
        (∀ H ∈ cells,
          (∃ A₁ : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn B₁ A₁ (polyCellSet H)) ∧
          (∃ u ∈ DVerts, ∃ t₁ ∈ K₁.tets,
            u ∈ tetFinset t₁ ∧ B₁ '' (polyCellSet H) ⊆ simplexCarrier K₁.n (tetFinset t₁))) ∧
        (∀ x ∈ closedCube3 1, B₁ x ∈ K₁.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1) ∧
        (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
          ∃ u ∈ DVerts, max (|(qPos u).1|) (|(qPos u).2|) = 1 ∧ B₁ x ∈ K₁.closedStar u) ∧
        (∀ p ∈ closedSquare2 1, B₁ (BraidClosure.mkR3 p.1 p.2 0) = g₁ p) :=
by
  classical
  intro O_B K K₁ ι₁ g DVerts qPos dTris g₁ cupTris Ψ_cup hConf hCup
  have hR3_eta : ∀ x : R3, BraidClosure.mkR3 (x 0) (x 1) (x 2) = x := by
    intro x
    ext i
    fin_cases i <;> rfl

  rcases hConf with
    ⟨_, _, _, _, _, _, _, _, _, _, _,
     hSq, hInjQ, hDVerts, hTriG₁_raw, _, _, _, _, hVertBdry, _, _, _⟩
  have hTriG₁ : ∀ τ ∈ dTris, ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      g₁ (α • qPos τ.1 + β • qPos τ.2.1 + γ • qPos τ.2.2) =
        α • simpBarycenter K₁.n {τ.1} + β • simpBarycenter K₁.n {τ.2.1} +
          γ • simpBarycenter K₁.n {τ.2.2} :=
    fun τ hτ => (hTriG₁_raw τ hτ).2.2
  obtain ⟨_, hStarProps, hStarSeam, hStarRim, hCubeCover, hPrismDisj, hCupRay⟩ :=
    dual_star_ray_cup_and_half_prism_cover K₁.n DVerts qPos dTris g₁ hSq hInjQ hDVerts hTriG₁
  obtain ⟨hBaryBdry, hCrossSeam, hLinkFlag⟩ :=
    link_flag_cone_inversion_and_bdry_equiv K₁

  let apexOf : Fin K₁.n → R3 := fun u => BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
  let tetOf : Fin K₁.n × Bool × (R3 × R3 × R3) → Tet3 :=
    fun item => (apexOf item.1, item.2.2.1, item.2.2.2.1, item.2.2.2.2)
  let cellOf : Fin K₁.n × Bool × (R3 × R3 × R3) → PolyCell3 :=
    fun item => tetCell (tetOf item)
  let uList : List (Fin K₁.n) := (List.finRange K₁.n).filter (fun u => decide (u ∈ DVerts))
  let triples_ub : Fin K₁.n → Bool → List (Fin K₁.n × Bool × (R3 × R3 × R3)) :=
    fun u b => (cupTris u b).map (fun F => (u, b, F))
  let triples_u : Fin K₁.n → List (Fin K₁.n × Bool × (R3 × R3 × R3)) :=
    fun u => [true, false].flatMap (fun b => triples_ub u b)
  let L : List (Fin K₁.n × Bool × (R3 × R3 × R3)) :=
    bicollarCupTriples K₁.n DVerts cupTris
  let cells : List PolyCell3 := bicollarConeCells K₁.n DVerts qPos cupTris
  let B₁ : R3 → (Fin K₁.n → ℝ) := evalConeTriples K₁.n qPos Ψ_cup L

  have hL_eq : L = uList.flatMap triples_u := rfl
  have hCells_eq : cells = L.map cellOf := rfl
  have huList_nodup : uList.Nodup := (List.nodup_finRange K₁.n).filter _
  have huList_mem : ∀ u : Fin K₁.n, u ∈ uList ↔ u ∈ DVerts := by
    intro u
    simp [uList]
  have hMemL : ∀ item : Fin K₁.n × Bool × (R3 × R3 × R3),
      item ∈ L ↔ item.1 ∈ DVerts ∧ item.2.2 ∈ cupTris item.1 item.2.1 := by
    rintro ⟨u, b, F⟩
    rw [hL_eq]
    simp only [triples_u, triples_ub, List.mem_flatMap, List.mem_map, huList_mem]
    constructor
    · rintro ⟨u', hu', b', _, F', hF', hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
      rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
      exact ⟨hu', hF'⟩
    · rintro ⟨hu, hF⟩
      refine ⟨u, hu, b, ?_, F, hF, rfl⟩
      cases b <;> simp

  
  have hItemProps : ∀ (u : Fin K₁.n) (b : Bool) (F : R3 × R3 × R3),
      u ∈ DVerts → F ∈ cupTris u b →
      0 < tetDet (tetOf (u, b, F)) ∧
      polyCellSet (cellOf (u, b, F)) =
        convexHull ℝ ({apexOf u, F.1, F.2.1, F.2.2} : Set R3) ∧
      IsClosed (polyCellSet (cellOf (u, b, F))) ∧
      (interior (polyCellSet (cellOf (u, b, F)))).Nonempty ∧
      surfTriHull F ⊆ polyCellSet (cellOf (u, b, F)) ∧
      surfTriHull F ⊆ dualCup3D qPos dTris u b ∧
      polyCellSet (cellOf (u, b, F)) ⊆ dualHalfPrism3D qPos dTris u b := by
    intro u b F hu hF
    have hDet : 0 < tetDet (tetOf (u, b, F)) := (hCup u hu b).2.1 F hF
    obtain ⟨_, hHull, hCl, hIntNe, _⟩ := tet_cell_hull_and_bary_cone_affine (tetOf (u, b, F)) hDet
    have hSurfCell : surfTriHull F ⊆ polyCellSet (cellOf (u, b, F)) := by
      dsimp only [cellOf]
      rw [hHull]
      refine convexHull_mono ?_
      intro z hz
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      exact Or.inr hz
    have hSurfCup : surfTriHull F ⊆ dualCup3D qPos dTris u b := by
      rw [(hCup u hu b).1]
      exact Set.subset_biUnion_of_mem hF
    have hCellPrism : polyCellSet (cellOf (u, b, F)) ⊆ dualHalfPrism3D qPos dTris u b := by
      intro x hx
      dsimp only [cellOf] at hx
      rw [hHull] at hx
      dsimp only [tetOf, apexOf] at hx
      rw [(hCupRay u hu b).1 (cupTris u b) (hCup u hu b).1]
      exact Set.mem_biUnion hF hx
    exact ⟨hDet, hHull, hCl, hIntNe, hSurfCell, hSurfCup, hCellPrism⟩

  
  have hAppendPartCells : ∀ {X₁ X₂ : Set R3} {C₁ C₂ : List PolyCell3},
      IsPolyCellPartition X₁ C₁ →
      IsPolyCellPartition X₂ C₂ →
      (∀ H₁ ∈ C₁, ∀ H₂ ∈ C₂, Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) →
      IsPolyCellPartition (X₁ ∪ X₂) (C₁ ++ C₂) := by
    intro X₁ X₂ C₁ C₂ hP₁ hP₂ hCross
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      by_cases hi : i.val < C₁.length <;> by_cases hj : j.val < C₁.length
      · change Disjoint (interior (polyCellSet ((C₁ ++ C₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((C₁ ++ C₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        refine hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ?_
        intro h
        exact hij (Fin.ext (Fin.mk.inj h))
      · change Disjoint (interior (polyCellSet ((C₁ ++ C₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((C₁ ++ C₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hCross _ (List.getElem_mem _) _ (List.getElem_mem _)
      · change Disjoint (interior (polyCellSet ((C₁ ++ C₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((C₁ ++ C₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact (hCross _ (List.getElem_mem _) _ (List.getElem_mem _)).symm
      · change Disjoint (interior (polyCellSet ((C₁ ++ C₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((C₁ ++ C₂)[j.val]'j.isLt)))
        have hi_len : i.val < C₁.length + C₂.length := by
          simpa only [List.length_append] using i.isLt
        have hj_len : j.val < C₁.length + C₂.length := by
          simpa only [List.length_append] using j.isLt
        have hi2 : i.val - C₁.length < C₂.length := by omega
        have hj2 : j.val - C₁.length < C₂.length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
            List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂.2.1 ⟨i.val - C₁.length, hi2⟩ ⟨j.val - C₁.length, hj2⟩ ?_
        intro h
        have hval : i.val - C₁.length = j.val - C₁.length := Fin.mk.inj h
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

  
  have hPart_ub : ∀ u ∈ DVerts, ∀ b : Bool,
      IsPolyCellPartition (dualHalfPrism3D qPos dTris u b) ((triples_ub u b).map cellOf) := by
    intro u hu b
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨item, hitem, rfl⟩
      rcases List.mem_map.mp hitem with ⟨F, hF, rfl⟩
      exact (hItemProps u b F hu hF).2.2.2.1
    · intro i j hij
      have hlen : ((triples_ub u b).map cellOf).length = (cupTris u b).length := by
        simp [triples_ub]
      have hi' : i.val < (cupTris u b).length := hlen ▸ i.isLt
      have hj' : j.val < (cupTris u b).length := hlen ▸ j.isLt
      change Disjoint (interior (polyCellSet (((triples_ub u b).map cellOf)[i.val]'i.isLt)))
        (interior (polyCellSet (((triples_ub u b).map cellOf)[j.val]'j.isLt)))
      simp only [triples_ub, List.getElem_map]
      refine (hCup u hu b).2.2.1 ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ ?_
      intro h
      exact hij (Fin.ext (Fin.mk.inj h))
    · rw [(hCupRay u hu b).1 (cupTris u b) (hCup u hu b).1]
      ext x
      simp only [triples_ub, List.map_map, List.mem_map, Set.mem_iUnion, exists_prop,
        Set.mem_ofPred_eq, Function.comp_apply]
      constructor
      · rintro ⟨F, hF, hx⟩
        refine ⟨cellOf (u, b, F), ⟨F, hF, rfl⟩, ?_⟩
        rwa [(hItemProps u b F hu hF).2.1]
      · rintro ⟨_, ⟨F, hF, rfl⟩, hx⟩
        refine ⟨F, hF, ?_⟩
        rwa [← (hItemProps u b F hu hF).2.1]

  
  have hPart_u : ∀ u ∈ DVerts,
      IsPolyCellPartition
        (dualHalfPrism3D qPos dTris u true ∪ dualHalfPrism3D qPos dTris u false)
        ((triples_u u).map cellOf) := by
    intro u hu
    have hMapEq : (triples_u u).map cellOf =
        (triples_ub u true).map cellOf ++ (triples_ub u false).map cellOf := by
      simp [triples_u]
    rw [hMapEq]
    refine hAppendPartCells (hPart_ub u hu true) (hPart_ub u hu false) ?_
    intro H₁ hH₁ H₂ hH₂
    rcases List.mem_map.mp hH₁ with ⟨_, h1, rfl⟩
    rcases List.mem_map.mp h1 with ⟨F₁, hF₁, rfl⟩
    rcases List.mem_map.mp hH₂ with ⟨_, h2, rfl⟩
    rcases List.mem_map.mp h2 with ⟨F₂, hF₂, rfl⟩
    have hTF : (u, true) ≠ (u, false) := fun h => Bool.noConfusion (Prod.mk.inj h).2
    exact (hPrismDisj u hu u hu true false hTF).mono
      (interior_mono (hItemProps u true F₁ hu hF₁).2.2.2.2.2.2)
      (interior_mono (hItemProps u false F₂ hu hF₂).2.2.2.2.2.2)

  
  have hPart_list : ∀ us : List (Fin K₁.n), us.Nodup → (∀ u ∈ us, u ∈ DVerts) →
      IsPolyCellPartition
        (⋃ u ∈ us, (dualHalfPrism3D qPos dTris u true ∪ dualHalfPrism3D qPos dTris u false))
        ((us.flatMap triples_u).map cellOf) := by
    intro us
    induction us with
    | nil =>
      intro _ _
      have hEmpty :
          (⋃ u ∈ ([] : List (Fin K₁.n)),
            (dualHalfPrism3D qPos dTris u true ∪ dualHalfPrism3D qPos dTris u false)) = ∅ := by
        simp
      rw [hEmpty]
      refine ⟨by rintro _ ⟨⟩, fun i => Fin.elim0 i, ?_⟩
      ext x
      simp
    | cons u rest ih =>
      intro hnodup hsub
      rcases List.nodup_cons.mp hnodup with ⟨hu_not_rest, hrest_nodup⟩
      have hu : u ∈ DVerts := hsub u List.mem_cons_self
      have hrest_sub : ∀ v ∈ rest, v ∈ DVerts :=
        fun v hv => hsub v (List.mem_cons_of_mem _ hv)
      have hUnionCons :
          (⋃ v ∈ u :: rest,
            (dualHalfPrism3D qPos dTris v true ∪ dualHalfPrism3D qPos dTris v false)) =
          (dualHalfPrism3D qPos dTris u true ∪ dualHalfPrism3D qPos dTris u false) ∪
          (⋃ v ∈ rest,
            (dualHalfPrism3D qPos dTris v true ∪ dualHalfPrism3D qPos dTris v false)) := by
        ext x
        simp only [List.mem_cons, Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨v, rfl | hv, hx⟩
          · exact Or.inl hx
          · exact Or.inr ⟨v, hv, hx⟩
        · rintro (hx | ⟨v, hv, hx⟩)
          · exact ⟨u, Or.inl rfl, hx⟩
          · exact ⟨v, Or.inr hv, hx⟩
      have hMapCons : ((u :: rest).flatMap triples_u).map cellOf =
          (triples_u u).map cellOf ++ ((rest.flatMap triples_u).map cellOf) := by
        simp only [List.flatMap_cons, List.map_append]
      rw [hUnionCons, hMapCons]
      refine hAppendPartCells (hPart_u u hu) (ih hrest_nodup hrest_sub) ?_
      intro H₁ hH₁ H₂ hH₂
      rcases List.mem_map.mp hH₁ with ⟨⟨u₁, b₁, F₁⟩, h1, rfl⟩
      rcases List.mem_flatMap.mp h1 with ⟨b₁', _, h1'⟩
      rcases List.mem_map.mp h1' with ⟨F₁', hF₁', hEq1⟩
      rcases Prod.mk.inj hEq1 with ⟨rfl, hEq1b⟩
      rcases Prod.mk.inj hEq1b with ⟨rfl, rfl⟩
      rcases List.mem_map.mp hH₂ with ⟨⟨v, b₂, F₂⟩, h2, rfl⟩
      rcases List.mem_flatMap.mp h2 with ⟨v', hv'_rest, h2'⟩
      rcases List.mem_flatMap.mp h2' with ⟨b₂', _, h2''⟩
      rcases List.mem_map.mp h2'' with ⟨F₂', hF₂', hEq2⟩
      rcases Prod.mk.inj hEq2 with ⟨rfl, hEq2b⟩
      rcases Prod.mk.inj hEq2b with ⟨rfl, rfl⟩
      have hv_D : v' ∈ DVerts := hrest_sub v' hv'_rest
      have huv_ne : u ≠ v' := fun heq => hu_not_rest (heq ▸ hv'_rest)
      have hpair_ne : (u, b₁') ≠ (v', b₂') := fun hp => huv_ne (Prod.mk.inj hp).1
      exact (hPrismDisj u hu v' hv_D b₁' b₂' hpair_ne).mono
        (interior_mono (hItemProps u b₁' F₁' hu hF₁').2.2.2.2.2.2)
        (interior_mono (hItemProps v' b₂' F₂' hv_D hF₂').2.2.2.2.2.2)

  have hPart : IsPolyCellPartition (closedCube3 1) cells := by
    have hCubeUnionEq :
        closedCube3 1 =
        (⋃ u ∈ uList,
          (dualHalfPrism3D qPos dTris u true ∪ dualHalfPrism3D qPos dTris u false)) := by
      rw [hCubeCover]
      ext x
      simp only [Set.mem_iUnion, huList_mem]
    rw [hCubeUnionEq, hCells_eq, hL_eq]
    exact hPart_list uList huList_nodup (fun u hu => (huList_mem u).mp hu)

  
  have hEquat : ∀ item ∈ L, ∀ x ∈ polyCellSet (cellOf item), x 2 = 0 →
      coneTetEval K₁.n item.1 (apexOf item.1) item.2.2 (Ψ_cup item.1 item.2.1) x =
        g₁ (x 0, x 1) := by
    rintro ⟨u, b, F⟩ hitem x hx hx2
    rcases (hMemL (u, b, F)).mp hitem with ⟨hu, hF⟩
    obtain ⟨hDet, _, _, _, _, hSurfCup, hCellPrism⟩ := hItemProps u b F hu hF
    obtain ⟨_, _, _, _, hConeProps⟩ := tet_cell_hull_and_bary_cone_affine (tetOf (u, b, F)) hDet
    obtain ⟨hConeApex, _, _, hConeRay⟩ := hConeProps K₁.n u F (Ψ_cup u b) rfl
    have hp_star : (x 0, x 1) ∈ dualStar2D qPos dTris u := (hCellPrism hx).1
    have hx_mk : x = BraidClosure.mkR3 (x 0) (x 1) 0 := by
      calc x = BraidClosure.mkR3 (x 0) (x 1) (x 2) := (hR3_eta x).symm
        _ = BraidClosure.mkR3 (x 0) (x 1) 0 := by rw [hx2]
    by_cases hp_eq : (x 0, x 1) = qPos u
    · have hx_apex : x = apexOf u := by
        rw [hx_mk]
        dsimp only [apexOf]
        rw [← hp_eq]
      dsimp only [tetOf] at hConeApex ⊢
      rw [hp_eq, (hStarProps u hu).2.2.2.2, hx_apex, hConeApex]
    · have hx_ne : x ≠ apexOf u := by
        intro hEq
        apply hp_eq
        rw [hEq]
        exact Prod.ext rfl rfl
      have hAffCup : ∃ A_cup : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ),
          Set.EqOn (Ψ_cup u b) A_cup (surfTriHull F) :=
        ((hCup u hu b).2.2.2.2.2.1 F hF).1
      obtain ⟨s, hs, y, hyF, hx_ray1, hCone_eq⟩ := hConeRay hAffCup x hx hx_ne
      obtain ⟨r, hr, q, hq_gam, hx_ray2_mk, hq_cup, hg₁_ray⟩ :=
        (hCupRay u hu b).2.2 (x 0, x 1) hp_star hp_eq
      have hx_ray2 : x = (1 - r) • apexOf u + r • BraidClosure.mkR3 q.1 q.2 0 :=
        hx_mk.trans hx_ray2_mk
      have hRayEq :
          (1 - s) • apexOf u + s • y =
            (1 - r) • apexOf u + r • BraidClosure.mkR3 q.1 q.2 0 :=
        hx_ray1.symm.trans hx_ray2
      obtain ⟨hsr, hyq⟩ :=
        (hCupRay u hu b).2.1 s hs r hr y (hSurfCup hyF) (BraidClosure.mkR3 q.1 q.2 0) hq_cup hRayEq
      dsimp only at hCone_eq ⊢
      rw [hCone_eq, hsr, hyq, (hCup u hu b).2.2.2.2.2.2.1 q hq_gam, hg₁_ray]

  
  have hSeamAgree : ∀ item₁ ∈ L, ∀ item₂ ∈ L, ∀ x : R3,
      x ∈ polyCellSet (cellOf item₁) →
      x ∈ polyCellSet (cellOf item₂) →
      coneTetEval K₁.n item₁.1 (apexOf item₁.1) item₁.2.2 (Ψ_cup item₁.1 item₁.2.1) x =
        coneTetEval K₁.n item₂.1 (apexOf item₂.1) item₂.2.2 (Ψ_cup item₂.1 item₂.2.1) x := by
    rintro ⟨u₁, b₁, F₁⟩ hL₁ ⟨u₂, b₂, F₂⟩ hL₂ x hx₁ hx₂
    rcases (hMemL (u₁, b₁, F₁)).mp hL₁ with ⟨hu₁, hF₁⟩
    rcases (hMemL (u₂, b₂, F₂)).mp hL₂ with ⟨hu₂, hF₂⟩
    obtain ⟨hDet₁, _, _, _, _, hSurfCup₁, hCellPrism₁⟩ := hItemProps u₁ b₁ F₁ hu₁ hF₁
    obtain ⟨hDet₂, _, _, _, _, hSurfCup₂, hCellPrism₂⟩ := hItemProps u₂ b₂ F₂ hu₂ hF₂
    obtain ⟨hConeApex₁, _, _, hConeRay₁⟩ :=
      (tet_cell_hull_and_bary_cone_affine (tetOf (u₁, b₁, F₁)) hDet₁).2.2.2.2
        K₁.n u₁ F₁ (Ψ_cup u₁ b₁) rfl
    obtain ⟨hConeApex₂, _, _, hConeRay₂⟩ :=
      (tet_cell_hull_and_bary_cone_affine (tetOf (u₂, b₂, F₂)) hDet₂).2.2.2.2
        K₁.n u₂ F₂ (Ψ_cup u₂ b₂) rfl
    by_cases hb : b₁ = b₂
    · subst hb
      by_cases hu : u₁ = u₂
      · subst hu
        by_cases hx : x = apexOf u₁
        · dsimp only at hConeApex₁ hConeApex₂ ⊢
          rw [hx, hConeApex₁, hConeApex₂]
        · obtain ⟨s₁, hs₁, y₁, hy₁, hxr₁, hce₁⟩ :=
            hConeRay₁ ((hCup u₁ hu₁ b₁).2.2.2.2.2.1 F₁ hF₁).1 x hx₁ hx
          obtain ⟨s₂, hs₂, y₂, hy₂, hxr₂, hce₂⟩ :=
            hConeRay₂ ((hCup u₁ hu₁ b₁).2.2.2.2.2.1 F₂ hF₂).1 x hx₂ hx
          obtain ⟨hs_eq, hy_eq⟩ :=
            (hCupRay u₁ hu₁ b₁).2.1 s₁ hs₁ s₂ hs₂ y₁ (hSurfCup₁ hy₁) y₂ (hSurfCup₂ hy₂)
              (hxr₁.symm.trans hxr₂)
          dsimp only at hce₁ hce₂ ⊢
          rw [hce₁, hce₂, hs_eq, hy_eq]
      · have hx_p1 : x ∈ dualHalfPrism3D qPos dTris u₁ b₁ := hCellPrism₁ hx₁
        have hx_p2 : x ∈ dualHalfPrism3D qPos dTris u₂ b₁ := hCellPrism₂ hx₂
        have hp_inter : (x 0, x 1) ∈ dualStar2D qPos dTris u₁ ∩ dualStar2D qPos dTris u₂ :=
          ⟨hx_p1.1, hx_p2.1⟩
        rw [hStarSeam u₁ hu₁ u₂ hu₂ hu] at hp_inter
        have hx_ne₁ : x ≠ apexOf u₁ := by
          intro hEq
          have hq1 : (x 0, x 1) = qPos u₁ := by
            rw [hEq]
            exact Prod.ext rfl rfl
          exact (hStarProps u₁ hu₁).2.1 (hq1 ▸ hp_inter.1)
        have hx_ne₂ : x ≠ apexOf u₂ := by
          intro hEq
          have hq2 : (x 0, x 1) = qPos u₂ := by
            rw [hEq]
            exact Prod.ext rfl rfl
          exact (hStarProps u₂ hu₂).2.1 (hq2 ▸ hp_inter.2)
        have hx_cup₁ : x ∈ dualCup3D qPos dTris u₁ b₁ := Or.inr ⟨hp_inter.1, hx_p1.2⟩
        have hx_cup₂ : x ∈ dualCup3D qPos dTris u₂ b₁ := Or.inr ⟨hp_inter.2, hx_p2.2⟩
        have h1_Ioc : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
        have hx_triv₁ : (1 - (1 : ℝ)) • apexOf u₁ + (1 : ℝ) • x = x := by simp
        have hx_triv₂ : (1 - (1 : ℝ)) • apexOf u₂ + (1 : ℝ) • x = x := by simp
        obtain ⟨s₁, hs₁, y₁, hy₁, hxr₁, hce₁⟩ :=
          hConeRay₁ ((hCup u₁ hu₁ b₁).2.2.2.2.2.1 F₁ hF₁).1 x hx₁ hx_ne₁
        obtain ⟨s₂, hs₂, y₂, hy₂, hxr₂, hce₂⟩ :=
          hConeRay₂ ((hCup u₂ hu₂ b₁).2.2.2.2.2.1 F₂ hF₂).1 x hx₂ hx_ne₂
        obtain ⟨hs₁_1, hy₁_x⟩ :=
          (hCupRay u₁ hu₁ b₁).2.1 s₁ hs₁ 1 h1_Ioc y₁ (hSurfCup₁ hy₁) x hx_cup₁
            (hxr₁.symm.trans hx_triv₁.symm)
        obtain ⟨hs₂_1, hy₂_x⟩ :=
          (hCupRay u₂ hu₂ b₁).2.1 s₂ hs₂ 1 h1_Ioc y₂ (hSurfCup₂ hy₂) x hx_cup₂
            (hxr₂.symm.trans hx_triv₂.symm)
        have hVal₁ : coneTetEval K₁.n u₁ (apexOf u₁) F₁ (Ψ_cup u₁ b₁) x = Ψ_cup u₁ b₁ x := by
          dsimp only [tetOf] at hce₁
          rw [hce₁, hs₁_1, hy₁_x]
          simp
        have hVal₂ : coneTetEval K₁.n u₂ (apexOf u₂) F₂ (Ψ_cup u₂ b₁) x = Ψ_cup u₂ b₁ x := by
          dsimp only [tetOf] at hce₂
          rw [hce₂, hs₂_1, hy₂_x]
          simp
        dsimp only
        rw [hVal₁, hVal₂]
        exact ((hCup u₁ hu₁ b₁).2.2.2.2.2.2.2.2.1 u₂ hu₂ (Ne.symm hu)).2 x ⟨hx_cup₁, hx_cup₂⟩
    · have hz₁ := (hCellPrism₁ hx₁).2
      have hz₂ := (hCellPrism₂ hx₂).2
      have hx2 : x 2 = 0 := by
        cases b₁ <;> cases b₂
        · exact absurd rfl hb
        · simp only [↓reduceIte, Bool.false_eq_true] at hz₁ hz₂
          linarith
        · simp only [↓reduceIte, Bool.false_eq_true] at hz₁ hz₂
          linarith
        · exact absurd rfl hb
      rw [hEquat (u₁, b₁, F₁) hL₁ x hx₁ hx2, hEquat (u₂, b₂, F₂) hL₂ x hx₂ hx2]

  
  have hPasteList : ∀ M : List (Fin K₁.n × Bool × (R3 × R3 × R3)),
      (∀ item ∈ M, item ∈ L) →
      (∀ item ∈ M,
        Set.EqOn (evalConeTriples K₁.n qPos Ψ_cup M)
          (coneTetEval K₁.n item.1 (apexOf item.1) item.2.2 (Ψ_cup item.1 item.2.1))
          (polyCellSet (cellOf item))) ∧
      IsClosed (⋃ item ∈ M, polyCellSet (cellOf item)) ∧
      ContinuousOn (evalConeTriples K₁.n qPos Ψ_cup M)
        (⋃ item ∈ M, polyCellSet (cellOf item)) := by
    intro M
    induction M with
    | nil =>
      intro _
      have hEmp : (⋃ item ∈ ([] : List (Fin K₁.n × Bool × (R3 × R3 × R3))),
          polyCellSet (cellOf item)) = ∅ := by simp
      rw [hEmp]
      exact ⟨by rintro _ ⟨⟩, isClosed_empty, continuousOn_empty _⟩
    | cons item₀ rest ih =>
      rcases item₀ with ⟨u₀, b₀, F₀⟩
      intro hSub
      have h₀L : (u₀, b₀, F₀) ∈ L := hSub (u₀, b₀, F₀) List.mem_cons_self
      have hRestL : ∀ item ∈ rest, item ∈ L :=
        fun item h => hSub item (List.mem_cons_of_mem _ h)
      obtain ⟨ih_eq, ih_closed, ih_cont⟩ := ih hRestL
      rcases (hMemL (u₀, b₀, F₀)).mp h₀L with ⟨hu₀, hF₀⟩
      obtain ⟨hDet₀, _, hCl₀, _, _, _, _⟩ := hItemProps u₀ b₀ F₀ hu₀ hF₀
      obtain ⟨_, ⟨A₀, hA₀⟩, _, _⟩ :=
        (tet_cell_hull_and_bary_cone_affine (tetOf (u₀, b₀, F₀)) hDet₀).2.2.2.2
          K₁.n u₀ F₀ (Ψ_cup u₀ b₀) rfl
      have hEqCons : ∀ item ∈ (u₀, b₀, F₀) :: rest,
          Set.EqOn (evalConeTriples K₁.n qPos Ψ_cup ((u₀, b₀, F₀) :: rest))
            (coneTetEval K₁.n item.1 (apexOf item.1) item.2.2 (Ψ_cup item.1 item.2.1))
            (polyCellSet (cellOf item)) := by
        intro item hitem x hx
        change (@ite _ (x ∈ polyCellSet (cellOf (u₀, b₀, F₀))) (Classical.propDecidable _)
          (coneTetEval K₁.n u₀ (apexOf u₀) F₀ (Ψ_cup u₀ b₀) x)
          (evalConeTriples K₁.n qPos Ψ_cup rest x)) =
          coneTetEval K₁.n item.1 (apexOf item.1) item.2.2 (Ψ_cup item.1 item.2.1) x
        by_cases hx₀ : x ∈ polyCellSet (cellOf (u₀, b₀, F₀))
        · simp only [hx₀, ↓reduceIte]
          exact hSeamAgree (u₀, b₀, F₀) h₀L item (hSub item hitem) x hx₀ hx
        · simp only [hx₀, ↓reduceIte]
          rcases List.mem_cons.mp hitem with rfl | hmem_rest
          · exact absurd hx hx₀
          · exact ih_eq item hmem_rest hx
      have hUnionEq :
          (⋃ item ∈ (u₀, b₀, F₀) :: rest, polyCellSet (cellOf item)) =
          polyCellSet (cellOf (u₀, b₀, F₀)) ∪
            (⋃ item ∈ rest, polyCellSet (cellOf item)) := by
        ext x
        simp only [List.mem_cons, Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨item, rfl | hmem, hx⟩
          · exact Or.inl hx
          · exact Or.inr ⟨item, hmem, hx⟩
        · rintro (hx | ⟨item, hmem, hx⟩)
          · exact ⟨(u₀, b₀, F₀), Or.inl rfl, hx⟩
          · exact ⟨item, Or.inr hmem, hx⟩
      refine ⟨hEqCons, ?_, ?_⟩
      · rw [hUnionEq]
        exact hCl₀.union ih_closed
      · rw [hUnionEq]
        have hCont₀ : ContinuousOn (evalConeTriples K₁.n qPos Ψ_cup ((u₀, b₀, F₀) :: rest))
            (polyCellSet (cellOf (u₀, b₀, F₀))) := by
          have hContCone₀ : Continuous (coneTetEval K₁.n u₀ (apexOf u₀) F₀ (Ψ_cup u₀ b₀)) := by
            have hFunEq : coneTetEval K₁.n u₀ (apexOf u₀) F₀ (Ψ_cup u₀ b₀) = A₀ :=
              funext hA₀
            rw [hFunEq]
            exact A₀.continuous_of_finiteDimensional
          exact hContCone₀.continuousOn.congr (hEqCons (u₀, b₀, F₀) List.mem_cons_self)
        have hContRest : ContinuousOn (evalConeTriples K₁.n qPos Ψ_cup ((u₀, b₀, F₀) :: rest))
            (⋃ item ∈ rest, polyCellSet (cellOf item)) := by
          refine ih_cont.congr ?_
          intro x hx
          rcases Set.mem_iUnion₂.mp hx with ⟨item, hmem_rest, hx_item⟩
          exact (hEqCons item (List.mem_cons_of_mem _ hmem_rest) hx_item).trans
            (ih_eq item hmem_rest hx_item).symm
        exact hCont₀.union_of_isClosed hContRest hCl₀ ih_closed

  obtain ⟨hB₁_eq_cone, _, hCont_union⟩ := hPasteList L (fun _ h => h)
  have hUnionL_eq_cube : (⋃ item ∈ L, polyCellSet (cellOf item)) = closedCube3 1 := by
    rw [hPart.2.2, hCells_eq]
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, List.mem_map, exists_prop]
    constructor
    · rintro ⟨item, hitem, hx⟩
      exact ⟨cellOf item, ⟨item, hitem, rfl⟩, hx⟩
    · rintro ⟨_, ⟨item, hitem, rfl⟩, hx⟩
      exact ⟨item, hitem, hx⟩
  have hCont_B₁ : ContinuousOn B₁ (closedCube3 1) := by
    rwa [hUnionL_eq_cube] at hCont_union

  
  have hItemCodomain : ∀ (u : Fin K₁.n) (b : Bool) (F : R3 × R3 × R3),
      (u, b, F) ∈ L →
      (∃ A₁ : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn B₁ A₁ (polyCellSet (cellOf (u, b, F)))) ∧
      (Finset.univ.erase u).Nonempty ∧
      (∃ (s₁ s₂ : Finset (Fin K₁.n)) (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        t₁ ∈ K₁.tets ∧ ({u} : Finset (Fin K₁.n)) ⊂ s₁ ∧ s₁ ⊂ s₂ ∧ s₂ ⊂ tetFinset t₁ ∧
        u ∈ tetFinset t₁ ∧
        B₁ '' (polyCellSet (cellOf (u, b, F))) ⊆
          simplexCarrier K₁.n (tetFinset t₁) ∩ dualStarCarrier3D K₁ u ∧
        ∀ x ∈ polyCellSet (cellOf (u, b, F)),
          ∃ s ∈ Set.Icc (0 : ℝ) 1,
          ∃ z ∈ convexHull ℝ ({simpBarycenter K₁.n s₁, simpBarycenter K₁.n s₂,
              simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)),
            B₁ x = (1 - s) • simpBarycenter K₁.n {u} + s • z ∧
            z ∈ dualStarCarrier3D K₁ u ∧
            ((s = 0 ∧ x = apexOf u) ∨
             (0 < s ∧ ∃ y ∈ surfTriHull F,
                x = (1 - s) • apexOf u + s • y ∧ z = Ψ_cup u b y))) := by
    intro u b F hitemL
    rcases (hMemL (u, b, F)).mp hitemL with ⟨hu, hF⟩
    obtain ⟨hDet, _, _, _, _, _, _⟩ := hItemProps u b F hu hF
    obtain ⟨hConeApex, ⟨A₁, hA₁⟩, hConeImg, hConeRay⟩ :=
      (tet_cell_hull_and_bary_cone_affine (tetOf (u, b, F)) hDet).2.2.2.2
        K₁.n u F (Ψ_cup u b) rfl
    obtain ⟨hAffCup, ⟨s₁, s₂, t₁, ht₁, hs₁, hs₂, hs₃, hCupSub⟩⟩ :=
      (hCup u hu b).2.2.2.2.2.1 F hF
    obtain ⟨hu_t₁, hHullSub, hEraseNe, _⟩ := hLinkFlag u s₁ s₂ t₁ ht₁ hs₁ hs₂ hs₃
    have hEqA₁ : Set.EqOn B₁ A₁ (polyCellSet (cellOf (u, b, F))) := by
      intro x hx
      exact (hB₁_eq_cone (u, b, F) hitemL hx).trans (hA₁ x)
    let S₃ : Set (Fin K₁.n → ℝ) :=
      {simpBarycenter K₁.n s₁, simpBarycenter K₁.n s₂, simpBarycenter K₁.n (tetFinset t₁)}
    let S₄ : Set (Fin K₁.n → ℝ) :=
      {simpBarycenter K₁.n {u}, simpBarycenter K₁.n s₁, simpBarycenter K₁.n s₂,
        simpBarycenter K₁.n (tetFinset t₁)}
    have hS₃_sub_S₄ : convexHull ℝ S₃ ⊆ convexHull ℝ S₄ := by
      refine convexHull_mono ?_
      intro w hw
      simp only [S₃, S₄, Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
      exact Or.inr hw
    have hVertsInS₄ :
        ({simpBarycenter K₁.n {u}, Ψ_cup u b F.1, Ψ_cup u b F.2.1, Ψ_cup u b F.2.2} :
          Set (Fin K₁.n → ℝ)) ⊆ convexHull ℝ S₄ := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact subset_convexHull ℝ S₄ (by simp [S₄])
      · exact hS₃_sub_S₄ (hCupSub (Set.mem_image_of_mem _
          (subset_convexHull ℝ (surfTriVerts F) (by simp [surfTriVerts]))))
      · exact hS₃_sub_S₄ (hCupSub (Set.mem_image_of_mem _
          (subset_convexHull ℝ (surfTriVerts F) (by simp [surfTriVerts]))))
      · exact hS₃_sub_S₄ (hCupSub (Set.mem_image_of_mem _
          (subset_convexHull ℝ (surfTriVerts F) (by simp [surfTriVerts]))))
    have hImgSub : B₁ '' (polyCellSet (cellOf (u, b, F))) ⊆
        simplexCarrier K₁.n (tetFinset t₁) ∩ dualStarCarrier3D K₁ u := by
      rw [(hB₁_eq_cone (u, b, F) hitemL).image_eq]
      exact Set.Subset.trans hConeImg
        (Set.Subset.trans (convexHull_min hVertsInS₄ (convex_convexHull ℝ S₄)) hHullSub)
    refine ⟨⟨A₁, hEqA₁⟩, hEraseNe, s₁, s₂, t₁, ht₁, hs₁, hs₂, hs₃, hu_t₁, hImgSub, ?_⟩
    intro x hx
    have hBx_eq : B₁ x = coneTetEval K₁.n u (apexOf u) F (Ψ_cup u b) x :=
      hB₁_eq_cone (u, b, F) hitemL hx
    by_cases hx_apex : x = apexOf u
    · have hz₀_mem : simpBarycenter K₁.n s₁ ∈ convexHull ℝ S₃ :=
        subset_convexHull ℝ S₃ (by simp [S₃])
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, simpBarycenter K₁.n s₁, hz₀_mem, ?_,
        (hHullSub (hS₃_sub_S₄ hz₀_mem)).2, Or.inl ⟨rfl, hx_apex⟩⟩
      dsimp only [tetOf] at hConeApex
      rw [hBx_eq, hx_apex, hConeApex]
      simp
    · obtain ⟨s, hs, y, hyF, hx_ray, hCone_eq⟩ := hConeRay hAffCup x hx hx_apex
      have hz_mem : Ψ_cup u b y ∈ convexHull ℝ S₃ :=
        hCupSub (Set.mem_image_of_mem _ hyF)
      refine ⟨s, ⟨le_of_lt hs.1, hs.2⟩, Ψ_cup u b y, hz_mem, ?_,
        (hHullSub (hS₃_sub_S₄ hz_mem)).2, Or.inr ⟨hs.1, y, hyF, hx_ray, rfl⟩⟩
      dsimp only [tetOf] at hCone_eq
      rw [hBx_eq, hCone_eq]

  
  have hFindCell : ∀ x ∈ closedCube3 1,
      ∃ u b F, (u, b, F) ∈ L ∧ x ∈ polyCellSet (cellOf (u, b, F)) := by
    intro x hx
    rw [hPart.2.2, hCells_eq] at hx
    rcases hx with ⟨_, hmem, hx_cell⟩
    rcases List.mem_map.mp hmem with ⟨⟨u, b, F⟩, hitemL, rfl⟩
    exact ⟨u, b, F, hitemL, hx_cell⟩

  
  have hInjSameU : ∀ (u : Fin K₁.n) (b₁ b₂ : Bool) (F₁ F₂ : R3 × R3 × R3) (x₁ x₂ : R3),
      (u, b₁, F₁) ∈ L → (u, b₂, F₂) ∈ L →
      x₁ ∈ polyCellSet (cellOf (u, b₁, F₁)) →
      x₂ ∈ polyCellSet (cellOf (u, b₂, F₂)) →
      B₁ x₁ = B₁ x₂ → x₁ = x₂ := by
    intro u b₁ b₂ F₁ F₂ x₁ x₂ hL₁ hL₂ hx₁ hx₂ hBeq
    rcases (hMemL (u, b₁, F₁)).mp hL₁ with ⟨hu, hF₁⟩
    rcases (hMemL (u, b₂, F₂)).mp hL₂ with ⟨_, hF₂⟩
    obtain ⟨_, hEraseNe, s₁₁, s₁₂, t₁₁, ht₁₁, hs₁₁, hs₁₂, hs₁₃, _, _, hDec₁⟩ :=
      hItemCodomain u b₁ F₁ hL₁
    obtain ⟨_, _, s₂₁, s₂₂, t₂₁, ht₂₁, hs₂₁, hs₂₂, hs₂₃, _, _, hDec₂⟩ :=
      hItemCodomain u b₂ F₂ hL₂
    obtain ⟨s₁, hs₁_Icc, z₁, hz₁_hull, hBx₁, _, hBr₁⟩ := hDec₁ x₁ hx₁
    obtain ⟨s₂, hs₂_Icc, z₂, hz₂_hull, hBx₂, _, hBr₂⟩ := hDec₂ x₂ hx₂
    have hInv₁ :=
      ((hLinkFlag u s₁₁ s₁₂ t₁₁ ht₁₁ hs₁₁ hs₁₂ hs₁₃).2.2.2 z₁ hz₁_hull s₁ hs₁_Icc).1 hEraseNe
    have hInv₂ :=
      ((hLinkFlag u s₂₁ s₂₂ t₂₁ ht₂₁ hs₂₁ hs₂₂ hs₂₃).2.2.2 z₂ hz₂_hull s₂ hs₂_Icc).1 hEraseNe
    have hw_eq :
        (1 - s₁) • simpBarycenter K₁.n {u} + s₁ • z₁ =
        (1 - s₂) • simpBarycenter K₁.n {u} + s₂ • z₂ := by
      rw [← hBx₁, ← hBx₂, hBeq]
    have hs_eq : s₁ = s₂ := by
      rw [← hInv₁, ← hInv₂, hw_eq]
    rcases hBr₁ with ⟨hs₁_0, hx₁_apex⟩ | ⟨hs₁_pos, y₁, hy₁F, hx₁_ray, hz₁_eq⟩
    · rcases hBr₂ with ⟨_, hx₂_apex⟩ | ⟨hs₂_pos, _⟩
      · exact hx₁_apex.trans hx₂_apex.symm
      · exfalso
        linarith
    · rcases hBr₂ with ⟨hs₂_0, _⟩ | ⟨_, y₂, hy₂F, hx₂_ray, hz₂_eq⟩
      · exfalso
        linarith
      · subst hs_eq
        have hs_ne : s₁ ≠ 0 := ne_of_gt hs₁_pos
        have hsz_eq : s₁ • z₁ = s₁ • z₂ := by
          have hadd := congrArg (fun w => w - (1 - s₁) • simpBarycenter K₁.n {u}) hw_eq
          simpa only [add_sub_cancel_left] using hadd
        have hz_eq : z₁ = z₂ := by
          calc z₁ = s₁⁻¹ • (s₁ • z₁) := (inv_smul_smul₀ hs_ne z₁).symm
            _ = s₁⁻¹ • (s₁ • z₂) := by rw [hsz_eq]
            _ = z₂ := inv_smul_smul₀ hs_ne z₂
        have hΨ_eq : Ψ_cup u b₁ y₁ = Ψ_cup u b₂ y₂ := by
          rwa [hz₁_eq, hz₂_eq] at hz_eq
        have hy₁_cup : y₁ ∈ dualCup3D qPos dTris u b₁ :=
          (hItemProps u b₁ F₁ hu hF₁).2.2.2.2.2.1 hy₁F
        have hy₂_cup : y₂ ∈ dualCup3D qPos dTris u b₂ :=
          (hItemProps u b₂ F₂ hu hF₂).2.2.2.2.2.1 hy₂F
        have hy_eq : y₁ = y₂ := by
          by_cases hb : b₁ = b₂
          · subst hb
            exact (hCup u hu b₁).2.2.2.2.1 hy₁_cup hy₂_cup hΨ_eq
          · have hCrossOpp : ∀ (yT yF : R3),
                yT ∈ dualCup3D qPos dTris u true →
                yF ∈ dualCup3D qPos dTris u false →
                Ψ_cup u true yT = Ψ_cup u false yF → yT = yF := by
              intro yT yF hyT hyF_c hEqTF
              obtain ⟨_, hyF_z⟩ := (hCup u hu true).2.2.2.2.2.2.2.1 yT hyT yF hyF_c hEqTF
              have hyF_gam : (yF 0, yF 1) ∈ dualGammaInt2D qPos dTris u := by
                rcases hyF_c with ⟨_, hneg1⟩ | ⟨hgam, _⟩
                · simp only [Bool.false_eq_true, ↓reduceIte] at hneg1
                  linarith
                · exact hgam
              have hyF_mk : yF = BraidClosure.mkR3 (yF 0) (yF 1) 0 := by
                calc yF = BraidClosure.mkR3 (yF 0) (yF 1) (yF 2) := (hR3_eta yF).symm
                  _ = BraidClosure.mkR3 (yF 0) (yF 1) 0 := by rw [hyF_z]
              have hyF_in_true : yF ∈ dualCup3D qPos dTris u true := by
                refine Or.inr ⟨hyF_gam, ?_⟩
                simp only [↓reduceIte, hyF_z, le_rfl, zero_le_one, and_self]
              have hΨF_eq_T : Ψ_cup u false yF = Ψ_cup u true yF := by
                rw [hyF_mk, (hCup u hu false).2.2.2.2.2.2.1 (yF 0, yF 1) hyF_gam,
                    (hCup u hu true).2.2.2.2.2.2.1 (yF 0, yF 1) hyF_gam]
              exact (hCup u hu true).2.2.2.2.1 hyT hyF_in_true (hEqTF.trans hΨF_eq_T)
            cases b₁ <;> cases b₂
            · exact absurd rfl hb
            · exact (hCrossOpp y₂ y₁ hy₂_cup hy₁_cup hΨ_eq.symm).symm
            · exact hCrossOpp y₁ y₂ hy₁_cup hy₂_cup hΨ_eq
            · exact absurd rfl hb
        rw [hx₁_ray, hx₂_ray, hy_eq]

  
  have hInj_B₁ : Set.InjOn B₁ (closedCube3 1) := by
    intro x₁ hx₁_cube x₂ hx₂_cube hBeq
    obtain ⟨u₁, b₁, F₁, hL₁, hx₁⟩ := hFindCell x₁ hx₁_cube
    obtain ⟨u₂, b₂, F₂, hL₂, hx₂⟩ := hFindCell x₂ hx₂_cube
    by_cases hu : u₁ = u₂
    · subst hu
      exact hInjSameU u₁ b₁ b₂ F₁ F₂ x₁ x₂ hL₁ hL₂ hx₁ hx₂ hBeq
    · rcases (hMemL (u₁, b₁, F₁)).mp hL₁ with ⟨hu₁, hF₁⟩
      rcases (hMemL (u₂, b₂, F₂)).mp hL₂ with ⟨hu₂, _⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hDec₁⟩ := hItemCodomain u₁ b₁ F₁ hL₁
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hImg₂, _⟩ := hItemCodomain u₂ b₂ F₂ hL₂
      obtain ⟨s₁, hs₁_Icc, z₁, _, hBx₁, hz₁_star, hBr₁⟩ := hDec₁ x₁ hx₁
      have hBx₂_star : B₁ x₂ ∈ dualStarCarrier3D K₁ u₂ :=
        (hImg₂ (Set.mem_image_of_mem _ hx₂)).2
      have hw_in_u₂ :
          (1 - s₁) • simpBarycenter K₁.n {u₁} + s₁ • z₁ ∈ dualStarCarrier3D K₁ u₂ := by
        rw [← hBx₁, hBeq]
        exact hBx₂_star
      obtain ⟨hs₁_1, hz₁_u₂⟩ := hCrossSeam u₁ u₂ s₁ z₁ (Ne.symm hu) hs₁_Icc hz₁_star hw_in_u₂
      rcases hBr₁ with ⟨hs₁_0, _⟩ | ⟨_, y₁, hy₁F, hx₁_ray, hz₁_eq⟩
      · exfalso
        linarith
      · have hx₁_eq_y₁ : x₁ = y₁ := by
          rw [hx₁_ray, hs₁_1]
          simp
        have hx₁_cup₁ : x₁ ∈ dualCup3D qPos dTris u₁ b₁ :=
          hx₁_eq_y₁ ▸ (hItemProps u₁ b₁ F₁ hu₁ hF₁).2.2.2.2.2.1 hy₁F
        have hΨx₁_u₂ : Ψ_cup u₁ b₁ x₁ ∈ dualStarCarrier3D K₁ u₂ := by
          rwa [hx₁_eq_y₁, ← hz₁_eq]
        have hp_gam : (x₁ 0, x₁ 1) ∈ dualGammaInt2D qPos dTris u₁ ∩ dualGammaInt2D qPos dTris u₂ :=
          ((hCup u₁ hu₁ b₁).2.2.2.2.2.2.2.2.1 u₂ hu₂ (Ne.symm hu)).1 x₁ hx₁_cup₁ hΨx₁_u₂
        have hx₁_z : if b₁ then 0 ≤ x₁ 2 ∧ x₁ 2 ≤ 1 else -1 ≤ x₁ 2 ∧ x₁ 2 ≤ 0 :=
          ((hItemProps u₁ b₁ F₁ hu₁ hF₁).2.2.2.2.2.2 hx₁).2
        have hx₁_cup₂ : x₁ ∈ dualCup3D qPos dTris u₂ b₁ := Or.inr ⟨hp_gam.2, hx₁_z⟩
        rw [(hCup u₂ hu₂ b₁).1] at hx₁_cup₂
        rcases Set.mem_iUnion₂.mp hx₁_cup₂ with ⟨F', hF', hx₁_surf'⟩
        have hL₁' : (u₂, b₁, F') ∈ L := (hMemL (u₂, b₁, F')).mpr ⟨hu₂, hF'⟩
        have hx₁_cell' : x₁ ∈ polyCellSet (cellOf (u₂, b₁, F')) :=
          (hItemProps u₂ b₁ F' hu₂ hF').2.2.2.2.1 hx₁_surf'
        exact hInjSameU u₂ b₁ b₂ F' F₂ x₁ x₂ hL₁' hL₂ hx₁_cell' hx₂ hBeq

  
  refine ⟨cells, B₁, hCont_B₁, hInj_B₁, ?_, hPart, ?_, ?_, ?_, ?_⟩
  · 
    intro x hx_cube
    obtain ⟨u, b, F, hL_item, hx_cell⟩ := hFindCell x hx_cube
    obtain ⟨_, _, _, _, t₁, ht₁, _, _, _, _, hImgSub, _⟩ := hItemCodomain u b F hL_item
    exact ⟨t₁, ht₁, (hImgSub (Set.mem_image_of_mem _ hx_cell)).1⟩
  · 
    intro H hH
    rw [hCells_eq] at hH
    rcases List.mem_map.mp hH with ⟨⟨u, b, F⟩, hL_item, rfl⟩
    rcases (hMemL (u, b, F)).mp hL_item with ⟨hu, _⟩
    obtain ⟨hAff, _, _, _, t₁, ht₁, _, _, _, hu_t₁, hImgSub, _⟩ := hItemCodomain u b F hL_item
    exact ⟨hAff, ⟨u, hu, t₁, ht₁, hu_t₁,
      fun w hw => (hImgSub hw).1⟩⟩
  · 
    intro x hx_cube
    obtain ⟨u, b, F, hL_item, hx_cell⟩ := hFindCell x hx_cube
    rcases (hMemL (u, b, F)).mp hL_item with ⟨hu, hF⟩
    obtain ⟨_, _, s₁, s₂, t₁, ht₁, hs₁, hs₂, hs₃, _, _, hDec⟩ := hItemCodomain u b F hL_item
    obtain ⟨s, hs_Icc, z, hz_hull, hBx, _, hBr⟩ := hDec x hx_cell
    rcases hBr with ⟨hs_0, hx_apex⟩ | ⟨hs_pos, y, hyF, hx_ray, hz_eq⟩
    · have hBx_bary : B₁ x = simpBarycenter K₁.n {u} := by
        rw [hBx, hs_0]
        simp
      have hApexMax : max (|(qPos u).1|) (|(qPos u).2|) = max (|x 0|) (|x 1|) := by
        rw [hx_apex]
        rfl
      rw [hBx_bary, hBaryBdry u, hVertBdry u hu, hApexMax]
    · have hBdryEquiv :=
        ((hLinkFlag u s₁ s₂ t₁ ht₁ hs₁ hs₂ hs₃).2.2.2 z hz_hull s hs_Icc).2 hs_pos
      rw [← hBx, hz_eq] at hBdryEquiv
      have hy_cup : y ∈ dualCup3D qPos dTris u b :=
        (hItemProps u b F hu hF).2.2.2.2.2.1 hyF
      have hy_star : (y 0, y 1) ∈ dualStar2D qPos dTris u :=
        ((hItemProps u b F hu hF).2.2.2.2.2.2
          ((hItemProps u b F hu hF).2.2.2.2.1 hyF)).1
      have hs_Ioc : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs_pos, hs_Icc.2⟩
      have hx0 : x 0 = (1 - s) * (qPos u).1 + s * y 0 := by
        rw [hx_ray]
        rfl
      have hx1 : x 1 = (1 - s) * (qPos u).2 + s * y 1 := by
        rw [hx_ray]
        rfl
      have hRimRay := ((hStarRim u hu (y 0, y 1) hy_star).2 s hs_Ioc).symm
      rw [← hx0, ← hx1] at hRimRay
      exact hBdryEquiv.trans (((hCup u hu b).2.2.2.2.2.2.2.2.2 y hy_cup).trans hRimRay)
  · 
    intro x hx_cube hmax
    obtain ⟨u, b, F, hL_item, hx_cell⟩ := hFindCell x hx_cube
    rcases (hMemL (u, b, F)).mp hL_item with ⟨hu, hF⟩
    have hx_star : (x 0, x 1) ∈ dualStar2D qPos dTris u :=
      ((hItemProps u b F hu hF).2.2.2.2.2.2 hx_cell).1
    have hu_max : max (|(qPos u).1|) (|(qPos u).2|) = 1 :=
      (hStarRim u hu (x 0, x 1) hx_star).1 hmax
    obtain ⟨_, _, _, _, t₁, ht₁, _, _, _, hu_t₁, hImgSub, _⟩ := hItemCodomain u b F hL_item
    exact ⟨u, hu, hu_max, ⟨t₁, ht₁, hu_t₁, (hImgSub (Set.mem_image_of_mem _ hx_cell)).1⟩⟩
  · 
    intro p hp
    let x : R3 := BraidClosure.mkR3 p.1 p.2 0
    have hx_cube : x ∈ closedCube3 1 := by
      intro i
      fin_cases i
      · change |p.1| ≤ 1; exact hp.1
      · change |p.2| ≤ 1; exact hp.2
      · change |(0 : ℝ)| ≤ 1; norm_num
    obtain ⟨u, b, F, hL_item, hx_cell⟩ := hFindCell x hx_cube
    have hx2 : x 2 = 0 := rfl
    calc B₁ x = coneTetEval K₁.n u (apexOf u) F (Ψ_cup u b) x :=
          hB₁_eq_cone (u, b, F) hL_item hx_cell
      _ = g₁ (x 0, x 1) := hEquat (u, b, F) hL_item x hx_cell hx2
      _ = g₁ p := rfl


theorem embedded_pl_disk_cube_bicollar_thickening : ProperDiskBicollarProp :=
by
  intro M O_B K hValid hOpen hDisk
  have hSqPerim : ∀ s : ℝ, sqPerimParam 1 s ∈ closedSquare2 1 := by
    intro s
    have hnot : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    let u : ℝ := s - 8 * (Int.floor (s / 8) : ℝ)
    have hu_lo : 0 ≤ u := by
      dsimp only [u]
      have hfl := Int.floor_le (s / 8)
      linarith
    have hu_hi : u < 8 := by
      dsimp only [u]
      have hfl := Int.lt_floor_add_one (s / 8)
      linarith
    have hEq : sqPerimParam 1 s =
        if u < 2 then (1, -1 + u)
        else if u < 4 then (3 - u, 1)
        else if u < 6 then (-1, 5 - u)
        else (-7 + u, -1) := by
      unfold sqPerimParam
      simp only [hnot, ↓reduceIte]
      norm_num [u]
    rw [hEq]
    split_ifs with h1 h2 h3
    · exact ⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by norm_num⟩
    · exact ⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by norm_num⟩
  obtain ⟨tris, g, hTri, hCont_g, hInj_g, hMaps_g, hAff_g, hProp_g, hRim_g, hEss_g⟩ := hDisk
  obtain ⟨K₁, ι₁, DVerts, qPos, dTris, g₁, hConf⟩ :=
    conforming_full_disk_subdivision M O_B K hValid hOpen tris g
      hTri hCont_g hInj_g hMaps_g hAff_g hProp_g hRim_g
  obtain ⟨cupTris, Ψ_cup, hCup⟩ :=
    conformed_disk_link_collar_and_residual_caps planar_subdivided_polygon_pl_homeo
      O_B K K₁ ι₁ g DVerts qPos dTris g₁ hConf
  obtain ⟨cells, B₁, hCont_B₁, hInj_B₁, hMaps_B₁, hPart, hAff_B₁, hProp_B₁, hStar_B₁,
      hSlice_B₁⟩ :=
    dual_star_cone_prism_bicollar_assembly O_B K K₁ ι₁ g DVerts qPos dTris g₁
      cupTris Ψ_cup hConf hCup
  rcases hConf with
    ⟨hMaps_ι, hInj_ι, _, hSimp_ι, hBdry_ι, _, _, _, _, _, _, _, _, _, _, hLift_g,
      _, _, _, _, _, hRimSafe_ι, _⟩
  let B : R3 → (Fin K.n → ℝ) := fun x => ι₁ (B₁ x)
  refine ⟨cells, B, ?_, ?_, ?_, hPart, ?_, ?_, ?_, ?_⟩
  · exact ι₁.continuous_of_finiteDimensional.comp_continuousOn hCont_B₁
  · intro x₁ hx₁ x₂ hx₂ heq
    exact hInj_B₁ hx₁ hx₂ (hInj_ι (hMaps_B₁ hx₁) (hMaps_B₁ hx₂) heq)
  · intro x hx
    exact hMaps_ι (hMaps_B₁ hx)
  · intro H hH
    obtain ⟨⟨A₁, hEq₁⟩, ⟨_, _, t₁, ht₁, _, hSub₁⟩⟩ := hAff_B₁ H hH
    obtain ⟨t, ht, hSub_t⟩ := hSimp_ι t₁ ht₁
    refine ⟨⟨ι₁.toAffineMap.comp A₁, ?_⟩, ⟨t, ht, ?_⟩⟩
    · intro x hx
      change ι₁ (B₁ x) = ι₁ (A₁ x)
      rw [hEq₁ hx]
    · rintro z ⟨x, hx, rfl⟩
      exact hSub_t (Set.mem_image_of_mem _ (hSub₁ (Set.mem_image_of_mem _ hx)))
  · intro x hx
    exact (hBdry_ι (B₁ x) (hMaps_B₁ hx)).trans (hProp_B₁ x hx)
  · intro x hx hmax
    obtain ⟨u, huD, huMax, hBx_star⟩ := hStar_B₁ x hx hmax
    exact hRimSafe_ι u huD huMax (B₁ x) hBx_star
  · have hLoopEq :
        (fun t => K.geomMap (B (let p := sqPerimParam 1 (8 * t); BraidClosure.mkR3 p.1 p.2 0))) =
        (fun t => K.geomMap (g (sqPerimParam 1 (8 * t)))) := by
      funext t
      let p := sqPerimParam 1 (8 * t)
      have hp : p ∈ closedSquare2 1 := hSqPerim (8 * t)
      have hBp : B (BraidClosure.mkR3 p.1 p.2 0) = g p := by
        change ι₁ (B₁ (BraidClosure.mkR3 p.1 p.2 0)) = g p
        rw [hSlice_B₁ p hp, hLift_g p hp]
      change K.geomMap (B (BraidClosure.mkR3 p.1 p.2 0)) = K.geomMap (g p)
      rw [hBp]
    rw [hLoopEq]
    exact hEss_g


theorem stallings_pl_loop_thickened_disk : StallingsLoopDiskProp :=
by
  intro M cells_M O_B γ₀ hComp hPart hMan hOpen hCont_γ hClosed_γ hMaps_γ hNull_M hNotNull_B
  have hBdrySub : ∀ K : CombMan3, K.bdryCarrier ⊆ K.carrier := by
    rintro K w ⟨f, ⟨_, hlen⟩, hw_f⟩
    cases hL : K.tets.filter (fun t => decide (f ⊆ tetFinset t)) with
    | nil =>
      rw [hL] at hlen
      simp at hlen
    | cons t rest =>
      have ht_mem : t ∈ K.tets.filter (fun t => decide (f ⊆ tetFinset t)) := by
        rw [hL]
        exact List.mem_cons_self
      rw [List.mem_filter] at ht_mem
      have hf_sub : f ⊆ tetFinset t := of_decide_eq_true ht_mem.2
      refine ⟨t, ht_mem.1, hw_f.1, hw_f.2.1, ?_⟩
      intro i hi_not
      exact hw_f.2.2 i (fun hi_f => hi_not (hf_sub hi_f))
  have hPush : ∀ (V K : CombMan3) (ι : (Fin V.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)),
      IsSubmanifoldInclusion V K ι →
      ProperEmbeddedDisk M O_B V →
      ProperEmbeddedDisk M O_B K := by
    rintro V K ι ⟨hMaps_ι, hInj_ι, hGeom_ι, hSimp_ι, hBdry_back, hOld_fwd⟩
      ⟨tris, g, hTri, hCont_g, hInj_g, hMaps_g, hAff_g, hProp_g, hRim_g, hEss_g⟩
    let g' : ℝ × ℝ → (Fin K.n → ℝ) := fun p => ι (g p)
    refine ⟨tris, g', hTri, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ι.continuous_of_finiteDimensional.comp_continuousOn hCont_g
    · intro p₁ hp₁ p₂ hp₂ heq
      exact hInj_g hp₁ hp₂ (hInj_ι (hMaps_g hp₁) (hMaps_g hp₂) heq)
    · intro p hp
      exact hMaps_ι (hMaps_g hp)
    · intro T hT
      obtain ⟨⟨A_T, hEq_T⟩, ⟨t_V, ht_V, hSub_V⟩⟩ := hAff_g T hT
      obtain ⟨t_K, ht_K, hSub_K⟩ := hSimp_ι t_V ht_V
      refine ⟨⟨ι.toAffineMap.comp A_T, ?_⟩, ⟨t_K, ht_K, ?_⟩⟩
      · intro p hp
        change ι (g p) = ι (A_T p)
        rw [hEq_T hp]
      · rintro y ⟨p, hp, rfl⟩
        exact hSub_K (Set.mem_image_of_mem _ (hSub_V (Set.mem_image_of_mem _ hp)))
    · intro p hp
      constructor
      · intro hgp'
        exact (hProp_g p hp).mp (hBdry_back (g p) (hMaps_g hp) hgp')
      · intro hmax
        exact (hOld_fwd (g p) ((hProp_g p hp).mpr hmax) (hRim_g p hp hmax).1).1
    · intro p hp hmax
      have hgp_bdry : g p ∈ V.bdryCarrier := (hProp_g p hp).mpr hmax
      have hgp_rim := hRim_g p hp hmax
      refine ⟨(hOld_fwd (g p) hgp_bdry hgp_rim.1).2, ?_⟩
      change K.geomMap (ι (g p)) ∈ O_B
      rw [hGeom_ι (g p)]
      exact hgp_rim.2
    · have hLoopEq :
          (fun t => K.geomMap (g' (sqPerimParam 1 (8 * t)))) =
          (fun t => V.geomMap (g (sqPerimParam 1 (8 * t)))) := by
        funext t
        exact hGeom_ι (g (sqPerimParam 1 (8 * t)))
      rw [hLoopEq]
      exact hEss_g
  obtain ⟨M₀, K₀, m, f₀, hSub_M₀, hBdry_M₀, hValid₀, hInj₀, hImg₀, hImgBdry₀, _, hDisk₀⟩ :=
    poly_manifold_triangulation_and_simplicial_disk M cells_M O_B γ₀
      hComp hPart hMan hOpen hCont_γ hClosed_γ hMaps_γ hNull_M hNotNull_B
  have hBic : ProperDiskBicollarProp := embedded_pl_disk_cube_bicollar_thickening
  have hTower : ∀ c : ℕ, ∀ (K : CombMan3) (f : GridVert m → Fin K.n),
      gridSingComplexity m f = c →
      IsValidCombMan3 M K →
      IsValidGridDiskMap M O_B m K f →
      ProperEmbeddedDisk M O_B K := by
    intro c
    refine Nat.strongRecOn c ?_
    intro c ih K f hc hValid_K hDisk_K
    obtain ⟨V, ι_V, f_V, hValid_V, hInc_V, hDisk_V, _, hBranch⟩ :=
      unsubdivided_derived_nhd_and_zmod2_cover_step M O_B m K f hValid_K hDisk_K
    rcases hBranch with hTriv | ⟨V_tilde, p_cov, τ_cov, f_tilde, hValid_til, hCov, hDisk_til, hLt⟩
    · exact hPush V K ι_V hInc_V
        (f2_poincare_duality_and_top_tower_disk M O_B m V f_V hOpen hValid_V hDisk_V hTriv)
    · have hLt_c : gridSingComplexity m f_tilde < c := hc ▸ hLt
      have hEmb_til : ProperEmbeddedDisk M O_B V_tilde :=
        ih (gridSingComplexity m f_tilde) hLt_c V_tilde f_tilde rfl hValid_til hDisk_til
      have hEmb_V : ProperEmbeddedDisk M O_B V :=
        double_cover_disk_surgery_descent hBic M O_B V V_tilde p_cov τ_cov
          hOpen hValid_V hValid_til hCov hEmb_til
      exact hPush V K ι_V hInc_V hEmb_V
  have hEmb₀ : ProperEmbeddedDisk M O_B K₀ :=
    hTower (gridSingComplexity m f₀) K₀ f₀ rfl hValid₀ hDisk₀
  obtain ⟨cells, B, hCont_B, hInj_B, hMaps_B, hPart_B, hAff_B, hProp_B, hRim_B, hEss_B⟩ :=
    hBic M O_B K₀ hValid₀ hOpen hEmb₀
  let L₀ : (Fin K₀.n → ℝ) →ₗ[ℝ] R3 := {
    toFun := K₀.geomMap
    map_add' := fun x y => by
      simp only [CombMan3.geomMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      simp only [CombMan3.geomMap, Pi.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, Finset.smul_sum]
  }
  let E_Δ : R3 → R3 := fun x => K₀.geomMap (B x)
  have hE_in_M₀ : ∀ x ∈ closedCube3 1, E_Δ x ∈ M₀ := by
    intro x hx
    rw [← hImg₀]
    exact Set.mem_image_of_mem _ (hMaps_B hx)
  have hE_bdry_iff : ∀ x ∈ closedCube3 1,
      E_Δ x ∈ M \ interior M ↔ max (|x 0|) (|x 1|) = 1 := by
    intro x hx
    have hM_iff : E_Δ x ∈ M \ interior M ↔ E_Δ x ∈ M₀ \ interior M₀ := by
      constructor
      · intro hM
        rw [hBdry_M₀]
        exact ⟨hE_in_M₀ x hx, hM⟩
      · intro hM₀
        rw [hBdry_M₀] at hM₀
        exact hM₀.2
    have hBdry_iff : E_Δ x ∈ M₀ \ interior M₀ ↔ B x ∈ K₀.bdryCarrier := by
      rw [← hImgBdry₀]
      constructor
      · rintro ⟨z, hz_bdry, hz_eq⟩
        have hz_eq_B : z = B x := hInj₀ (hBdrySub K₀ hz_bdry) (hMaps_B hx) hz_eq
        rwa [← hz_eq_B]
      · intro hB_bdry
        exact Set.mem_image_of_mem _ hB_bdry
    exact hM_iff.trans (hBdry_iff.trans (hProp_B x hx))
  refine ⟨E_Δ, ?_, ?_, ?_, hE_bdry_iff, ?_, hEss_B⟩
  · refine ⟨L₀.continuous_of_finiteDimensional.comp_continuousOn hCont_B, cells, hPart_B, ?_⟩
    intro H hH
    obtain ⟨⟨A_H, hEq_H⟩, _⟩ := hAff_B H hH
    refine ⟨L₀.toAffineMap.comp A_H, ?_⟩
    intro x hx
    change K₀.geomMap (B x) = K₀.geomMap (A_H x)
    rw [hEq_H hx]
  · intro x₁ hx₁ x₂ hx₂ heq
    exact hInj_B hx₁ hx₂ (hInj₀ (hMaps_B hx₁) (hMaps_B hx₂) heq)
  · rintro y ⟨x, hx, rfl⟩
    exact hSub_M₀ (hE_in_M₀ x hx)
  · intro x hx hmax
    exact ⟨(hRim_B x hx hmax).2, (hE_bdry_iff x hx).mpr hmax⟩


theorem cube_bdry_tri_radial_coning : ∀ (tris : List (R3 × R3 × R3)) (α : R3 → R3),
      IsConformingTriList tris →
      surfCarrier tris = plCubeBdry 1 →
      (∀ d ∈ tris, ∃ k : Fin 3, ∃ σ : ℝ,
        (σ = 1 ∨ σ = -1) ∧ ∀ v ∈ surfTriVerts d, v ∈ closedCube3 1 ∧ v k = σ) →
      ContinuousOn α (plCubeBdry 1) →
      Set.InjOn α (plCubeBdry 1) →
      α '' plCubeBdry 1 = plCubeBdry 1 →
      (∀ d ∈ tris, ∃ M : R3 →ᵃ[ℝ] R3, Set.EqOn α M (surfTriHull d)) →
      ∃ α_hat : R3 → R3,
        IsPiecewiseAffineMapOn (closedCube3 1) α_hat ∧
        Set.InjOn α_hat (closedCube3 1) ∧
        α_hat '' closedCube3 1 = closedCube3 1 ∧
        (∀ x ∈ plCubeBdry 1, α_hat x = α x) :=
by
  intro tris α hConf hCarrier hFaces _hCont hInj hImg hAff
  classical

  
  have hSubApp : ∀ (a b : R3) (i : Fin 3), (a - b) i = a i - b i := fun _ _ _ => rfl
  have hSmulApp : ∀ (c : ℝ) (a : R3) (i : Fin 3), (c • a) i = c * a i := fun _ _ _ => rfl
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hCont_coord : ∀ i : Fin 3, Continuous (fun z : R3 => z i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hInnerEq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring
  have hContInner : ∀ w : R3, Continuous (fun z : R3 => inner ℝ w z) := by
    intro w
    have hEq : (fun z : R3 => inner ℝ w z) =
        fun z : R3 => w 0 * z 0 + w 1 * z 1 + w 2 * z 2 := by
      funext z
      exact hInnerEq w z
    rw [hEq]
    exact ((continuous_const.mul (hCont_coord 0)).add
      (continuous_const.mul (hCont_coord 1))).add (continuous_const.mul (hCont_coord 2))

  
  let cubeNorm : R3 → ℝ := fun z => max (max (|z 0|) (|z 1|)) (|z 2|)
  let α_hat : R3 → R3 := fun z => (cubeNorm z) • α ((cubeNorm z)⁻¹ • z)

  have hCubeNorm_le_iff : ∀ (z : R3) (r : ℝ), cubeNorm z ≤ r ↔ ∀ i : Fin 3, |z i| ≤ r := by
    intro z r
    constructor
    · intro h i
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) h)
      · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h)
      · exact le_trans (le_max_right _ _) h
    · intro h
      exact max_le (max_le (h 0) (h 1)) (h 2)

  have hMemClosedCube : ∀ z : R3, z ∈ closedCube3 1 ↔ cubeNorm z ≤ 1 :=
    fun z => (hCubeNorm_le_iff z 1).symm

  have hCubeNorm_lt_iff : ∀ (z : R3) (r : ℝ), cubeNorm z < r ↔ ∀ i : Fin 3, |z i| < r := by
    intro z r
    dsimp only [cubeNorm]
    rw [max_lt_iff, max_lt_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · intro h
      exact ⟨⟨h 0, h 1⟩, h 2⟩

  have hMemCubeBdry : ∀ z : R3, z ∈ plCubeBdry 1 ↔ cubeNorm z = 1 := by
    intro z
    change (z ∈ closedCube3 1 ∧ z ∉ openCube3 1) ↔ cubeNorm z = 1
    rw [hMemClosedCube z, show (z ∈ openCube3 1) ↔ cubeNorm z < 1 from (hCubeNorm_lt_iff z 1).symm]
    constructor
    · rintro ⟨hle, hnlt⟩
      linarith [not_lt.mp hnlt]
    · intro heq
      exact ⟨le_of_eq heq, not_lt.mpr (le_of_eq heq.symm)⟩

  have hCubeNorm_nonneg : ∀ z : R3, 0 ≤ cubeNorm z :=
    fun z => le_trans (abs_nonneg (z 2)) (le_max_right _ _)

  have hCubeNorm_eq_zero : ∀ z : R3, cubeNorm z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      ext i
      have hi : |z i| ≤ 0 := (hCubeNorm_le_iff z 0).mp (le_of_eq h) i
      exact abs_nonpos_iff.mp hi
    · rintro rfl
      dsimp only [cubeNorm]
      simp

  have hCubeNorm_smul : ∀ (c : ℝ) (z : R3), 0 ≤ c → cubeNorm (c • z) = c * cubeNorm z := by
    intro c z hc
    dsimp only [cubeNorm]
    simp only [hSmulApp, abs_mul, abs_of_nonneg hc]
    rw [← mul_max_of_nonneg (|z 0|) (|z 1|) hc,
        ← mul_max_of_nonneg (max (|z 0|) (|z 1|)) (|z 2|) hc]

  have hAlphaHat_zero : α_hat 0 = 0 := by
    dsimp only [α_hat]
    rw [(hCubeNorm_eq_zero 0).mpr rfl, zero_smul]

  have hBdry_αhat : ∀ x ∈ plCubeBdry 1, α_hat x = α x := by
    intro x hx
    have hr : cubeNorm x = 1 := (hMemCubeBdry x).mp hx
    dsimp only [α_hat]
    rw [hr, inv_one, one_smul, one_smul]

  have hRayBdry : ∀ z : R3, z ≠ 0 → (cubeNorm z)⁻¹ • z ∈ plCubeBdry 1 := by
    intro z hz
    have hr_ne : cubeNorm z ≠ 0 := mt (hCubeNorm_eq_zero z).mp hz
    have hr_pos : 0 < cubeNorm z := lt_of_le_of_ne (hCubeNorm_nonneg z) hr_ne.symm
    rw [hMemCubeBdry, hCubeNorm_smul (cubeNorm z)⁻¹ z (inv_nonneg.mpr (le_of_lt hr_pos))]
    exact inv_mul_cancel₀ hr_ne

  have hNormPres : ∀ z : R3, cubeNorm (α_hat z) = cubeNorm z := by
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [hAlphaHat_zero]
    · have hu : (cubeNorm z)⁻¹ • z ∈ plCubeBdry 1 := hRayBdry z hz
      have hαu_mem : α ((cubeNorm z)⁻¹ • z) ∈ plCubeBdry 1 := by
        rw [← hImg]
        exact Set.mem_image_of_mem α hu
      have hαu_norm : cubeNorm (α ((cubeNorm z)⁻¹ • z)) = 1 := (hMemCubeBdry _).mp hαu_mem
      dsimp only [α_hat]
      rw [hCubeNorm_smul (cubeNorm z) _ (hCubeNorm_nonneg z), hαu_norm, mul_one]

  have hInj_αhat : Set.InjOn α_hat (closedCube3 1) := by
    intro z₁ _ z₂ _ hEq
    have hr_eq : cubeNorm z₁ = cubeNorm z₂ := by
      calc cubeNorm z₁ = cubeNorm (α_hat z₁) := (hNormPres z₁).symm
        _ = cubeNorm (α_hat z₂) := by rw [hEq]
        _ = cubeNorm z₂ := hNormPres z₂
    by_cases hz₁ : z₁ = 0
    · subst hz₁
      have hr₂ : cubeNorm z₂ = 0 := by rw [← hr_eq, (hCubeNorm_eq_zero 0).mpr rfl]
      exact ((hCubeNorm_eq_zero z₂).mp hr₂).symm
    · let r : ℝ := cubeNorm z₁
      have hr_ne : r ≠ 0 := mt (hCubeNorm_eq_zero z₁).mp hz₁
      have hz₂ : z₂ ≠ 0 := by
        intro h2
        apply hr_ne
        dsimp only [r]
        rw [hr_eq, h2, (hCubeNorm_eq_zero 0).mpr rfl]
      have hEq' : r • α (r⁻¹ • z₁) = r • α (r⁻¹ • z₂) := by
        dsimp only [α_hat] at hEq
        dsimp only [r]
        rwa [← hr_eq] at hEq
      have hα_eq : α (r⁻¹ • z₁) = α (r⁻¹ • z₂) := by
        have h := congr_arg (fun w : R3 => r⁻¹ • w) hEq'
        simpa only [smul_smul, inv_mul_cancel₀ hr_ne, one_smul] using h
      have hu₁ : r⁻¹ • z₁ ∈ plCubeBdry 1 := hRayBdry z₁ hz₁
      have hu₂ : r⁻¹ • z₂ ∈ plCubeBdry 1 := by
        dsimp only [r]
        rw [hr_eq]
        exact hRayBdry z₂ hz₂
      have hRay_eq : r⁻¹ • z₁ = r⁻¹ • z₂ := hInj hu₁ hu₂ hα_eq
      have h := congr_arg (fun w : R3 => r • w) hRay_eq
      simpa only [smul_smul, mul_inv_cancel₀ hr_ne, one_smul] using h

  have hImg_αhat : α_hat '' closedCube3 1 = closedCube3 1 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [hMemClosedCube, hNormPres z]
      exact (hMemClosedCube z).mp hz
    · intro y hy
      have hry : cubeNorm y ≤ 1 := (hMemClosedCube y).mp hy
      by_cases hy0 : y = 0
      · subst hy0
        refine ⟨0, (hMemClosedCube 0).mpr ?_, hAlphaHat_zero⟩
        rw [(hCubeNorm_eq_zero 0).mpr rfl]
        norm_num
      · let r : ℝ := cubeNorm y
        have hr_ne : r ≠ 0 := mt (hCubeNorm_eq_zero y).mp hy0
        have hr_pos : 0 < r := lt_of_le_of_ne (hCubeNorm_nonneg y) hr_ne.symm
        have hy_ray : r⁻¹ • y ∈ α '' plCubeBdry 1 := by
          rw [hImg]
          exact hRayBdry y hy0
        rcases hy_ray with ⟨u, hu_bdry, hαu⟩
        have hu_norm : cubeNorm u = 1 := (hMemCubeBdry u).mp hu_bdry
        let z : R3 := r • u
        have hz_norm : cubeNorm z = r := by
          dsimp only [z]
          rw [hCubeNorm_smul r u (le_of_lt hr_pos), hu_norm, mul_one]
        have hz_mem : z ∈ closedCube3 1 := (hMemClosedCube z).mpr (hz_norm.trans_le hry)
        refine ⟨z, hz_mem, ?_⟩
        dsimp only [α_hat, z]
        rw [hz_norm, smul_smul, inv_mul_cancel₀ hr_ne, one_smul, hαu,
            smul_smul, mul_inv_cancel₀ hr_ne, one_smul]

  
  have hFaceDetNe : ∀ (u v w : R3) (k : Fin 3) (σ : ℝ),
      (σ = 1 ∨ σ = -1) → u k = σ → v k = σ → w k = σ →
      ¬ Collinear ℝ ({u, v, w} : Set R3) → det3Vec u v w ≠ 0 := by
    intro u v w k σ hσ hu hv hw hNotCol hDet0
    apply hNotCol
    let a : R3 := v - u
    let b : R3 := w - u
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have ha_k : a k = 0 := by change v k - u k = 0; linarith
    have hb_k : b k = 0 := by change w k - u k = 0; linarith
    have hProp : ∀ i j : Fin 3, a i * b j = a j * b i := by
      have hMinors :
          a 0 * b 1 = a 1 * b 0 ∧ a 1 * b 2 = a 2 * b 1 ∧ a 2 * b 0 = a 0 * b 2 := by
        fin_cases k
        · change u 0 = σ at hu; change v 0 = σ at hv; change w 0 = σ at hw
          change a 0 = 0 at ha_k; change b 0 = 0 at hb_k
          have hId : det3Vec u v w = σ * (a 1 * b 2 - a 2 * b 1) := by
            dsimp only [a, b]; unfold det3Vec; simp only [hSubApp]; rw [hu, hv, hw]; ring
          have hMin : a 1 * b 2 - a 2 * b 1 = 0 :=
            (mul_eq_zero.mp (hId.symm.trans hDet0)).resolve_left hσ_ne
          refine ⟨by rw [ha_k, hb_k]; ring, by linarith, by rw [ha_k, hb_k]; ring⟩
        · change u 1 = σ at hu; change v 1 = σ at hv; change w 1 = σ at hw
          change a 1 = 0 at ha_k; change b 1 = 0 at hb_k
          have hId : det3Vec u v w = (-σ) * (a 0 * b 2 - a 2 * b 0) := by
            dsimp only [a, b]; unfold det3Vec; simp only [hSubApp]; rw [hu, hv, hw]; ring
          have hMin : a 0 * b 2 - a 2 * b 0 = 0 :=
            (mul_eq_zero.mp (hId.symm.trans hDet0)).resolve_left (neg_ne_zero.mpr hσ_ne)
          refine ⟨by rw [ha_k, hb_k]; ring, by rw [ha_k, hb_k]; ring, by linarith⟩
        · change u 2 = σ at hu; change v 2 = σ at hv; change w 2 = σ at hw
          change a 2 = 0 at ha_k; change b 2 = 0 at hb_k
          have hId : det3Vec u v w = σ * (a 0 * b 1 - a 1 * b 0) := by
            dsimp only [a, b]; unfold det3Vec; simp only [hSubApp]; rw [hu, hv, hw]; ring
          have hMin : a 0 * b 1 - a 1 * b 0 = 0 :=
            (mul_eq_zero.mp (hId.symm.trans hDet0)).resolve_left hσ_ne
          refine ⟨by linarith, by rw [ha_k, hb_k]; ring, by rw [ha_k, hb_k]; ring⟩
      rcases hMinors with ⟨h01, h12, h20⟩
      intro i j
      fin_cases i <;> fin_cases j
      · rfl
      · exact h01
      · exact h20.symm
      · exact h01.symm
      · rfl
      · exact h12
      · exact h20
      · exact h12.symm
      · rfl
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases hAll0 : ∀ i : Fin 3, a i = 0
    · have hvu : v = u := by
        ext i
        have hi := hAll0 i
        change v i - u i = 0 at hi
        linarith
      refine ⟨u, b, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by rw [hvu]; simp⟩
      · exact ⟨1, by simp [b, vadd_eq_add]⟩
    · rw [not_forall] at hAll0
      rcases hAll0 with ⟨i₀, hi₀⟩
      let r : ℝ := b i₀ / a i₀
      have hr_eq : r • a = b := by
        ext j
        change (b i₀ / a i₀) * a j = b j
        calc (b i₀ / a i₀) * a j = (a j * b i₀) / a i₀ := by ring
          _ = (a i₀ * b j) / a i₀ := by rw [hProp j i₀]
          _ = b j := mul_div_cancel_left₀ (b j) hi₀
      refine ⟨u, a, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [a, vadd_eq_add]⟩
      · refine ⟨r, ?_⟩
        rw [vadd_eq_add, hr_eq]
        dsimp only [b]
        abel

  let orientTri : R3 × R3 × R3 → R3 × R3 × R3 := fun d =>
    if 0 < det3Vec d.1 d.2.1 d.2.2 then d else (d.1, d.2.2, d.2.1)
  let orientTet0 : R3 × R3 × R3 → Tet3 := fun d =>
    let t := orientTri d
    (0, t.1, t.2.1, t.2.2)

  have hDetSwap : ∀ a b c : R3, det3Vec a c b = - det3Vec a b c := by
    intro a b c
    unfold det3Vec
    ring

  have hVertsSwap : ∀ a b c : R3, surfTriVerts (a, c, b) = surfTriVerts (a, b, c) := by
    intro a b c
    ext x
    simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

  have hEdgesSwap : ∀ a b c : R3, surfTriEdges (a, c, b) = surfTriEdges (a, b, c) := by
    intro a b c
    ext x
    simp only [surfTriEdges, Set.mem_union]
    rw [segment_symm ℝ a c, segment_symm ℝ c b, segment_symm ℝ b a]
    tauto

  have hOrientVerts : ∀ d : R3 × R3 × R3, surfTriVerts (orientTri d) = surfTriVerts d := by
    intro d
    dsimp only [orientTri]
    split_ifs
    · rfl
    · exact hVertsSwap d.1 d.2.1 d.2.2

  have hOrientHull : ∀ d : R3 × R3 × R3, surfTriHull (orientTri d) = surfTriHull d := by
    intro d
    unfold surfTriHull
    rw [hOrientVerts d]

  have hOrientEdges : ∀ d : R3 × R3 × R3, surfTriEdges (orientTri d) = surfTriEdges d := by
    intro d
    dsimp only [orientTri]
    split_ifs
    · rfl
    · exact hEdgesSwap d.1 d.2.1 d.2.2

  have hOrientOpen : ∀ d : R3 × R3 × R3, surfTriOpen (orientTri d) = surfTriOpen d := by
    intro d
    unfold surfTriOpen
    rw [hOrientHull d, hOrientEdges d]

  have hDetPos : ∀ d ∈ tris, 0 < tetDet (orientTet0 d) := by
    intro d hd
    obtain ⟨k, σ, hσ, hFV⟩ := hFaces d hd
    have h1 := (hFV d.1 (by simp [surfTriVerts])).2
    have h2 := (hFV d.2.1 (by simp [surfTriVerts])).2
    have h3 := (hFV d.2.2 (by simp [surfTriVerts])).2
    have hNe : det3Vec d.1 d.2.1 d.2.2 ≠ 0 :=
      hFaceDetNe d.1 d.2.1 d.2.2 k σ hσ h1 h2 h3 (hConf.2.1 d hd)
    dsimp only [orientTet0, orientTri]
    split_ifs with hPos
    · simp only [tetDet, sub_zero]
      exact hPos
    · simp only [tetDet, sub_zero]
      rw [hDetSwap d.1 d.2.1 d.2.2]
      rcases lt_or_gt_of_ne hNe with hlt | hgt
      · linarith
      · exact absurd hgt hPos

  
  have hCramer0 : ∀ u₁ u₂ u₃ : R3,
      inner ℝ (tetNormal1 (0, u₁, u₂, u₃)) u₁ = tetDet (0, u₁, u₂, u₃) ∧
      inner ℝ (tetNormal2 (0, u₁, u₂, u₃)) u₁ = 0 ∧
      inner ℝ (tetNormal3 (0, u₁, u₂, u₃)) u₁ = 0 ∧
      inner ℝ (tetNormal1 (0, u₁, u₂, u₃)) u₂ = 0 ∧
      inner ℝ (tetNormal2 (0, u₁, u₂, u₃)) u₂ = tetDet (0, u₁, u₂, u₃) ∧
      inner ℝ (tetNormal3 (0, u₁, u₂, u₃)) u₂ = 0 ∧
      inner ℝ (tetNormal1 (0, u₁, u₂, u₃)) u₃ = 0 ∧
      inner ℝ (tetNormal2 (0, u₁, u₂, u₃)) u₃ = 0 ∧
      inner ℝ (tetNormal3 (0, u₁, u₂, u₃)) u₃ = tetDet (0, u₁, u₂, u₃) := by
    intro u₁ u₂ u₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      { simp only [tetNormal1, tetNormal2, tetNormal3, tetDet, crossR3, det3Vec, sub_zero,
          hInnerEq, hMk0, hMk1, hMk2]
        ring }

  have hBaryComb0 : ∀ (u₁ u₂ u₃ : R3),
      0 < tetDet (0, u₁, u₂, u₃) →
      ∀ c₁ c₂ c₃ : ℝ,
        tetBary1 (0, u₁, u₂, u₃) (c₁ • u₁ + c₂ • u₂ + c₃ • u₃) = c₁ ∧
        tetBary2 (0, u₁, u₂, u₃) (c₁ • u₁ + c₂ • u₂ + c₃ • u₃) = c₂ ∧
        tetBary3 (0, u₁, u₂, u₃) (c₁ • u₁ + c₂ • u₂ + c₃ • u₃) = c₃ := by
    intro u₁ u₂ u₃ hDT c₁ c₂ c₃
    have hDT_ne : tetDet (0, u₁, u₂, u₃) ≠ 0 := ne_of_gt hDT
    obtain ⟨h11, h21, h31, h12, h22, h32, h13, h23, h33⟩ := hCramer0 u₁ u₂ u₃
    refine ⟨?_, ?_, ?_⟩
    · unfold tetBary1
      simp only [sub_zero, inner_add_right, real_inner_smul_right]
      rw [h11, h12, h13]
      field_simp
      ring
    · unfold tetBary2
      simp only [sub_zero, inner_add_right, real_inner_smul_right]
      rw [h21, h22, h23]
      field_simp
      ring
    · unfold tetBary3
      simp only [sub_zero, inner_add_right, real_inner_smul_right]
      rw [h31, h32, h33]
      field_simp
      ring

  have hCramerVec0 : ∀ (u₁ u₂ u₃ : R3),
      0 < tetDet (0, u₁, u₂, u₃) →
      ∀ z : R3,
        tetBary1 (0, u₁, u₂, u₃) z • u₁ +
        tetBary2 (0, u₁, u₂, u₃) z • u₂ +
        tetBary3 (0, u₁, u₂, u₃) z • u₃ = z := by
    intro u₁ u₂ u₃ hDT z
    let T : Tet3 := (0, u₁, u₂, u₃)
    have hDT_ne : tetDet T ≠ 0 := ne_of_gt hDT
    have hPoly :
        inner ℝ (tetNormal1 T) z • u₁ + inner ℝ (tetNormal2 T) z • u₂ +
          inner ℝ (tetNormal3 T) z • u₃ = tetDet T • z := by
      ext i
      fin_cases i
      · change inner ℝ (tetNormal1 T) z * u₁ 0 + inner ℝ (tetNormal2 T) z * u₂ 0 +
            inner ℝ (tetNormal3 T) z * u₃ 0 = tetDet T * z 0
        simp only [T, tetNormal1, tetNormal2, tetNormal3, tetDet, crossR3, det3Vec, sub_zero,
          hInnerEq, hMk0, hMk1, hMk2]
        ring
      · change inner ℝ (tetNormal1 T) z * u₁ 1 + inner ℝ (tetNormal2 T) z * u₂ 1 +
            inner ℝ (tetNormal3 T) z * u₃ 1 = tetDet T * z 1
        simp only [T, tetNormal1, tetNormal2, tetNormal3, tetDet, crossR3, det3Vec, sub_zero,
          hInnerEq, hMk0, hMk1, hMk2]
        ring
      · change inner ℝ (tetNormal1 T) z * u₁ 2 + inner ℝ (tetNormal2 T) z * u₂ 2 +
            inner ℝ (tetNormal3 T) z * u₃ 2 = tetDet T * z 2
        simp only [T, tetNormal1, tetNormal2, tetNormal3, tetDet, crossR3, det3Vec, sub_zero,
          hInnerEq, hMk0, hMk1, hMk2]
        ring
    have hScale := congr_arg (fun w : R3 => (tetDet T)⁻¹ • w) hPoly
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hDT_ne, one_smul] at hScale
    unfold tetBary1 tetBary2 tetBary3
    simpa only [T, sub_zero, div_eq_inv_mul] using hScale

  have hTetCellBary : ∀ (T : Tet3), 0 < tetDet T → ∀ z : R3,
      z ∈ polyCellSet (tetCell T) ↔
        0 ≤ tetBary1 T z ∧ 0 ≤ tetBary2 T z ∧ 0 ≤ tetBary3 T z ∧
        tetBary1 T z + tetBary2 T z + tetBary3 T z ≤ 1 := by
    intro T hDT z
    have hNegIff : ∀ n : R3,
        (inner ℝ (-n) z ≤ inner ℝ (-n) T.1) ↔ 0 ≤ inner ℝ n (z - T.1) / tetDet T := by
      intro n
      rw [inner_neg_left, inner_neg_left, le_div_iff₀ hDT, zero_mul, inner_sub_right]
      constructor <;> intro h <;> linarith
    have hN1 : (inner ℝ (-tetNormal1 T) z ≤ inner ℝ (-tetNormal1 T) T.1) ↔
        0 ≤ tetBary1 T z := hNegIff (tetNormal1 T)
    have hN2 : (inner ℝ (-tetNormal2 T) z ≤ inner ℝ (-tetNormal2 T) T.1) ↔
        0 ≤ tetBary2 T z := hNegIff (tetNormal2 T)
    have hN3 : (inner ℝ (-tetNormal3 T) z ≤ inner ℝ (-tetNormal3 T) T.1) ↔
        0 ≤ tetBary3 T z := hNegIff (tetNormal3 T)
    have hSumIff :
        (inner ℝ (tetNormal0 T) z ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T) ↔
          tetBary1 T z + tetBary2 T z + tetBary3 T z ≤ 1 := by
      have hBarySum :
          inner ℝ (tetNormal0 T) (z - T.1) / tetDet T =
            tetBary1 T z + tetBary2 T z + tetBary3 T z := by
        unfold tetNormal0 tetBary1 tetBary2 tetBary3
        simp only [inner_add_left, add_div]
      rw [← hBarySum, div_le_iff₀ hDT, one_mul, inner_sub_right]
      constructor <;> intro h <;> linarith
    simp only [polyCellSet, tetCell, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq]
    rw [hN1, hN2, hN3, hSumIff]

  have hZeroInTet0 : ∀ (u₁ u₂ u₃ : R3),
      0 < tetDet (0, u₁, u₂, u₃) →
        (0 : R3) ∈ polyCellSet (tetCell (0, u₁, u₂, u₃)) ∧
        u₁ ∈ polyCellSet (tetCell (0, u₁, u₂, u₃)) ∧
        u₂ ∈ polyCellSet (tetCell (0, u₁, u₂, u₃)) ∧
        u₃ ∈ polyCellSet (tetCell (0, u₁, u₂, u₃)) := by
    intro u₁ u₂ u₃ hDT
    let T : Tet3 := (0, u₁, u₂, u₃)
    have h0 := hBaryComb0 u₁ u₂ u₃ hDT 0 0 0
    simp only [zero_smul, add_zero] at h0
    have h1 := hBaryComb0 u₁ u₂ u₃ hDT 1 0 0
    simp only [one_smul, zero_smul, add_zero] at h1
    have h2 := hBaryComb0 u₁ u₂ u₃ hDT 0 1 0
    simp only [one_smul, zero_smul, zero_add, add_zero] at h2
    have h3 := hBaryComb0 u₁ u₂ u₃ hDT 0 0 1
    simp only [one_smul, zero_smul, add_zero, zero_add] at h3
    refine ⟨(hTetCellBary T hDT 0).mpr ?_, (hTetCellBary T hDT u₁).mpr ?_,
      (hTetCellBary T hDT u₂).mpr ?_, (hTetCellBary T hDT u₃).mpr ?_⟩
    · rw [h0.1, h0.2.1, h0.2.2]; norm_num
    · rw [h1.1, h1.2.1, h1.2.2]; norm_num
    · rw [h2.1, h2.2.1, h2.2.2]; norm_num
    · rw [h3.1, h3.2.1, h3.2.2]; norm_num

  have hConvCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    change inner ℝ p.1 (a • x + b • y) ≤ p.2
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hConv3 : ∀ {C : Set R3}, Convex ℝ C → ∀ {u₁ u₂ u₃ : R3},
      u₁ ∈ C → u₂ ∈ C → u₃ ∈ C →
      ∀ {μ₁ μ₂ μ₃ : ℝ}, 0 ≤ μ₁ → 0 ≤ μ₂ → 0 ≤ μ₃ → μ₁ + μ₂ + μ₃ = 1 →
        μ₁ • u₁ + μ₂ • u₂ + μ₃ • u₃ ∈ C := by
    intro C hConv u₁ u₂ u₃ hu₁ hu₂ hu₃ μ₁ μ₂ μ₃ h0₁ h0₂ h0₃ hsum
    by_cases h12 : μ₁ + μ₂ = 0
    · have hμ₁ : μ₁ = 0 := by linarith
      have hμ₂ : μ₂ = 0 := by linarith
      have hμ₃ : μ₃ = 1 := by linarith
      simpa [hμ₁, hμ₂, hμ₃] using hu₃
    · let s : ℝ := μ₁ + μ₂
      have hs_pos : 0 < s := lt_of_le_of_ne (by dsimp [s]; linarith) (Ne.symm h12)
      let w : R3 := (μ₁ / s) • u₁ + (μ₂ / s) • u₂
      have hw : w ∈ C :=
        hConv hu₁ hu₂ (div_nonneg h0₁ (le_of_lt hs_pos)) (div_nonneg h0₂ (le_of_lt hs_pos))
          (by rw [← add_div, div_self h12])
      have hsw : s • w + μ₃ • u₃ ∈ C :=
        hConv hw hu₃ (le_of_lt hs_pos) h0₃ (by dsimp [s]; linarith)
      have hEq : s • w + μ₃ • u₃ = μ₁ • u₁ + μ₂ • u₂ + μ₃ • u₃ := by
        dsimp only [w]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12]
      rwa [← hEq]

  have hConeCubeNorm : ∀ d ∈ tris, ∀ l₁ l₂ l₃ : ℝ,
      0 ≤ l₁ → 0 ≤ l₂ → 0 ≤ l₃ →
      cubeNorm (l₁ • (orientTri d).1 + l₂ • (orientTri d).2.1 + l₃ • (orientTri d).2.2) =
        l₁ + l₂ + l₃ := by
    intro d hd l₁ l₂ l₃ hl₁ hl₂ hl₃
    let t := orientTri d
    obtain ⟨k, σ, hσ, hFV⟩ := hFaces d hd
    have ht1 : t.1 ∈ surfTriVerts d := by rw [← hOrientVerts d]; simp [surfTriVerts, t]
    have ht2 : t.2.1 ∈ surfTriVerts d := by rw [← hOrientVerts d]; simp [surfTriVerts, t]
    have ht3 : t.2.2 ∈ surfTriVerts d := by rw [← hOrientVerts d]; simp [surfTriVerts, t]
    obtain ⟨hc1, hk1⟩ := hFV t.1 ht1
    obtain ⟨hc2, hk2⟩ := hFV t.2.1 ht2
    obtain ⟨hc3, hk3⟩ := hFV t.2.2 ht3
    let z : R3 := l₁ • t.1 + l₂ • t.2.1 + l₃ • t.2.2
    apply le_antisymm
    · rw [hCubeNorm_le_iff]
      intro i
      have hcoord : z i = l₁ * t.1 i + l₂ * t.2.1 i + l₃ * t.2.2 i := rfl
      rw [hcoord]
      calc |l₁ * t.1 i + l₂ * t.2.1 i + l₃ * t.2.2 i|
          ≤ |l₁ * t.1 i + l₂ * t.2.1 i| + |l₃ * t.2.2 i| := abs_add_le _ _
        _ ≤ |l₁ * t.1 i| + |l₂ * t.2.1 i| + |l₃ * t.2.2 i| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = l₁ * |t.1 i| + l₂ * |t.2.1 i| + l₃ * |t.2.2 i| := by
            rw [abs_mul, abs_mul, abs_mul,
                abs_of_nonneg hl₁, abs_of_nonneg hl₂, abs_of_nonneg hl₃]
        _ ≤ l₁ * 1 + l₂ * 1 + l₃ * 1 :=
            add_le_add
              (add_le_add (mul_le_mul_of_nonneg_left (hc1 i) hl₁)
                (mul_le_mul_of_nonneg_left (hc2 i) hl₂))
              (mul_le_mul_of_nonneg_left (hc3 i) hl₃)
        _ = l₁ + l₂ + l₃ := by ring
    · have hzk : z k = (l₁ + l₂ + l₃) * σ := by
        change l₁ * t.1 k + l₂ * t.2.1 k + l₃ * t.2.2 k = (l₁ + l₂ + l₃) * σ
        rw [hk1, hk2, hk3]
        ring
      have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have habs_zk : |z k| = l₁ + l₂ + l₃ := by
        rw [hzk, abs_mul, abs_of_nonneg (by linarith), hσ_abs, mul_one]
      have hle : |z k| ≤ cubeNorm z := (hCubeNorm_le_iff z (cubeNorm z)).mp le_rfl k
      linarith

  
  let cells : List PolyCell3 := tris.map (fun d => tetCell (orientTet0 d))

  have hIntToOpen : ∀ d ∈ tris, ∀ z ∈ interior (polyCellSet (tetCell (orientTet0 d))),
      (cubeNorm z)⁻¹ • z ∈ surfTriOpen d := by
    intro d hd z hz
    let t := orientTri d
    let u₁ : R3 := t.1
    let u₂ : R3 := t.2.1
    let u₃ : R3 := t.2.2
    let T : Tet3 := orientTet0 d
    have hDT : 0 < tetDet T := hDetPos d hd
    let l₁ : ℝ := tetBary1 T z
    let l₂ : ℝ := tetBary2 T z
    let l₃ : ℝ := tetBary3 T z
    have hz_eq : l₁ • u₁ + l₂ • u₂ + l₃ • u₃ = z := hCramerVec0 u₁ u₂ u₃ hDT z
    let g : ℝ → R3 := fun s => z + s • (u₁ + u₂ + u₃)
    have hCont_g : Continuous g :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hg0 : g 0 ∈ interior (polyCellSet (tetCell T)) := by simpa [g] using hz
    have hNhds : g ⁻¹' interior (polyCellSet (tetCell T)) ∈ nhds (0 : ℝ) :=
      hCont_g.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hg0)
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hNegInBall : -δ ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ_pos]
      dsimp [δ]
      linarith
    have hgδ_mem : g (-δ) ∈ polyCellSet (tetCell T) := interior_subset (hBall hNegInBall)
    have hgδ_eq : g (-δ) = (l₁ - δ) • u₁ + (l₂ - δ) • u₂ + (l₃ - δ) • u₃ := by
      dsimp only [g]
      rw [← hz_eq]
      ext i
      change (l₁ * u₁ i + l₂ * u₂ i + l₃ * u₃ i) + (-δ) * (u₁ i + u₂ i + u₃ i) =
        (l₁ - δ) * u₁ i + (l₂ - δ) * u₂ i + (l₃ - δ) * u₃ i
      ring
    have hBary_gδ := hBaryComb0 u₁ u₂ u₃ hDT (l₁ - δ) (l₂ - δ) (l₃ - δ)
    change tetBary1 T _ = _ ∧ tetBary2 T _ = _ ∧ tetBary3 T _ = _ at hBary_gδ
    rw [← hgδ_eq] at hBary_gδ
    have hCell_gδ := (hTetCellBary T hDT (g (-δ))).mp hgδ_mem
    have hl₁_pos : 0 < l₁ := by linarith [hCell_gδ.1, hBary_gδ.1]
    have hl₂_pos : 0 < l₂ := by linarith [hCell_gδ.2.1, hBary_gδ.2.1]
    have hl₃_pos : 0 < l₃ := by linarith [hCell_gδ.2.2.1, hBary_gδ.2.2]
    let r : ℝ := cubeNorm z
    have hr_eq : r = l₁ + l₂ + l₃ := by
      dsimp only [r]
      rw [← hz_eq]
      exact hConeCubeNorm d hd l₁ l₂ l₃ (le_of_lt hl₁_pos) (le_of_lt hl₂_pos) (le_of_lt hl₃_pos)
    have hr_pos : 0 < r := by linarith
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    let μ₁ : ℝ := r⁻¹ * l₁
    let μ₂ : ℝ := r⁻¹ * l₂
    let μ₃ : ℝ := r⁻¹ * l₃
    have hμ₁_pos : 0 < μ₁ := mul_pos (inv_pos.mpr hr_pos) hl₁_pos
    have hμ₂_pos : 0 < μ₂ := mul_pos (inv_pos.mpr hr_pos) hl₂_pos
    have hμ₃_pos : 0 < μ₃ := mul_pos (inv_pos.mpr hr_pos) hl₃_pos
    have hμ_sum : μ₁ + μ₂ + μ₃ = 1 := by
      dsimp only [μ₁, μ₂, μ₃]
      rw [← mul_add, ← mul_add, ← hr_eq]
      exact inv_mul_cancel₀ hr_ne
    let x : R3 := r⁻¹ • z
    have hx_comb : x = μ₁ • u₁ + μ₂ • u₂ + μ₃ • u₃ := by
      dsimp only [x, μ₁, μ₂, μ₃]
      rw [← hz_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    have hx_hull : x ∈ surfTriHull t := by
      rw [hx_comb]
      exact hConv3 (convex_convexHull ℝ (surfTriVerts t))
        (subset_convexHull ℝ (surfTriVerts t) (by simp [surfTriVerts, u₁]))
        (subset_convexHull ℝ (surfTriVerts t) (by simp [surfTriVerts, u₂]))
        (subset_convexHull ℝ (surfTriVerts t) (by simp [surfTriVerts, u₃]))
        (le_of_lt hμ₁_pos) (le_of_lt hμ₂_pos) (le_of_lt hμ₃_pos) hμ_sum
    have hBary_x := hBaryComb0 u₁ u₂ u₃ hDT μ₁ μ₂ μ₃
    change tetBary1 T _ = _ ∧ tetBary2 T _ = _ ∧ tetBary3 T _ = _ at hBary_x
    rw [← hx_comb] at hBary_x
    have hx_not_edges : x ∉ surfTriEdges t := by
      rintro ((h12 | h23) | h31)
      · rcases h12 with ⟨a, b, _, _, _, hEq⟩
        have hEq3 : a • u₁ + b • u₂ + (0 : ℝ) • u₃ = x := by simpa using hEq
        have hb3 : tetBary3 T (a • u₁ + b • u₂ + (0 : ℝ) • u₃) = 0 :=
          (hBaryComb0 u₁ u₂ u₃ hDT a b 0).2.2
        rw [hEq3, hBary_x.2.2] at hb3
        linarith
      · rcases h23 with ⟨a, b, _, _, _, hEq⟩
        have hEq1 : (0 : ℝ) • u₁ + a • u₂ + b • u₃ = x := by
          simpa [add_assoc] using hEq
        have hb1 : tetBary1 T ((0 : ℝ) • u₁ + a • u₂ + b • u₃) = 0 :=
          (hBaryComb0 u₁ u₂ u₃ hDT 0 a b).1
        rw [hEq1, hBary_x.1] at hb1
        linarith
      · rcases h31 with ⟨a, b, _, _, _, hEq⟩
        have hEq2 : b • u₁ + (0 : ℝ) • u₂ + a • u₃ = x := by
          rw [zero_smul, add_zero, add_comm]
          exact hEq
        have hb2 : tetBary2 T (b • u₁ + (0 : ℝ) • u₂ + a • u₃) = 0 :=
          (hBaryComb0 u₁ u₂ u₃ hDT b 0 a).2.1
        rw [hEq2, hBary_x.2.1] at hb2
        linarith
    rw [← hOrientOpen d]
    exact ⟨hx_hull, hx_not_edges⟩

  have hPartCone : IsPolyCellPartition (closedCube3 1) cells := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨d, hd, rfl⟩
      let t := orientTri d
      let T : Tet3 := orientTet0 d
      have hDT : 0 < tetDet T := hDetPos d hd
      have hContB1 : Continuous (fun z : R3 => tetBary1 T z) :=
        ((hContInner (tetNormal1 T)).comp (continuous_id.sub continuous_const)).div_const (tetDet T)
      have hContB2 : Continuous (fun z : R3 => tetBary2 T z) :=
        ((hContInner (tetNormal2 T)).comp (continuous_id.sub continuous_const)).div_const (tetDet T)
      have hContB3 : Continuous (fun z : R3 => tetBary3 T z) :=
        ((hContInner (tetNormal3 T)).comp (continuous_id.sub continuous_const)).div_const (tetDet T)
      let U_T : Set R3 :=
        ({z : R3 | 0 < tetBary1 T z} ∩ {z : R3 | 0 < tetBary2 T z}) ∩
        ({z : R3 | 0 < tetBary3 T z} ∩
          {z : R3 | tetBary1 T z + tetBary2 T z + tetBary3 T z < 1})
      have hOpenU : IsOpen U_T :=
        ((isOpen_lt continuous_const hContB1).inter (isOpen_lt continuous_const hContB2)).inter
          ((isOpen_lt continuous_const hContB3).inter
            (isOpen_lt ((hContB1.add hContB2).add hContB3) continuous_const))
      have hSubU : U_T ⊆ polyCellSet (tetCell T) := by
        rintro z ⟨⟨h1, h2⟩, ⟨h3, hsum⟩⟩
        exact (hTetCellBary T hDT z).mpr ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3, le_of_lt hsum⟩
      let z_c : R3 := (1 / 4 : ℝ) • t.1 + (1 / 4 : ℝ) • t.2.1 + (1 / 4 : ℝ) • t.2.2
      have hBary_zc :
          tetBary1 T z_c = 1 / 4 ∧ tetBary2 T z_c = 1 / 4 ∧ tetBary3 T z_c = 1 / 4 :=
        hBaryComb0 t.1 t.2.1 t.2.2 hDT (1 / 4) (1 / 4) (1 / 4)
      have hzc_U : z_c ∈ U_T := by
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · change 0 < tetBary1 T z_c; rw [hBary_zc.1]; norm_num
        · change 0 < tetBary2 T z_c; rw [hBary_zc.2.1]; norm_num
        · change 0 < tetBary3 T z_c; rw [hBary_zc.2.2]; norm_num
        · change tetBary1 T z_c + tetBary2 T z_c + tetBary3 T z_c < 1
          rw [hBary_zc.1, hBary_zc.2.1, hBary_zc.2.2]; norm_num
      exact ⟨z_c, interior_maximal hSubU hOpenU hzc_U⟩
    · intro i j hij
      have hi : i.val < tris.length := by simpa [cells] using i.isLt
      have hj : j.val < tris.length := by simpa [cells] using j.isLt
      have hPair := List.pairwise_iff_getElem.mp hConf.2.2.1
      have hDisjOpen : Disjoint (surfTriOpen tris[i.val]) (surfTriOpen tris[j.val]) := by
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact hPair i.val j.val hi hj hlt
        · exact (hPair j.val i.val hj hi hgt).symm
      change Disjoint (interior (polyCellSet (cells[i.val]'i.isLt)))
        (interior (polyCellSet (cells[j.val]'j.isLt)))
      simp only [cells, List.getElem_map]
      rw [Set.disjoint_left]
      intro z hzi hzj
      have hxi : (cubeNorm z)⁻¹ • z ∈ surfTriOpen tris[i.val] :=
        hIntToOpen tris[i.val] (List.getElem_mem hi) z hzi
      have hxj : (cubeNorm z)⁻¹ • z ∈ surfTriOpen tris[j.val] :=
        hIntToOpen tris[j.val] (List.getElem_mem hj) z hzj
      exact Set.disjoint_left.mp hDisjOpen hxi hxj
    · ext z
      simp only [Set.mem_ofPred_eq, cells, List.mem_map]
      constructor
      · intro hz
        have hr_le : cubeNorm z ≤ 1 := (hMemClosedCube z).mp hz
        by_cases hz0 : z = 0
        · subst hz0
          obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil tris hConf.1
          have hVerts0 := hZeroInTet0 (orientTri d₀).1 (orientTri d₀).2.1 (orientTri d₀).2.2
            (hDetPos d₀ hd₀)
          exact ⟨tetCell (orientTet0 d₀), ⟨d₀, hd₀, rfl⟩, hVerts0.1⟩
        · let r : ℝ := cubeNorm z
          have hr_ne : r ≠ 0 := mt (hCubeNorm_eq_zero z).mp hz0
          have hr_pos : 0 < r := lt_of_le_of_ne (hCubeNorm_nonneg z) hr_ne.symm
          have hx_bdry : r⁻¹ • z ∈ surfCarrier tris := by
            rw [hCarrier]
            exact hRayBdry z hz0
          simp only [surfCarrier, Set.mem_iUnion] at hx_bdry
          rcases hx_bdry with ⟨d, hd, hx_hull⟩
          rw [← hOrientHull d] at hx_hull
          let t := orientTri d
          let T : Tet3 := orientTet0 d
          have hVerts0 := hZeroInTet0 t.1 t.2.1 t.2.2 (hDetPos d hd)
          have hTriSub : surfTriVerts t ⊆ polyCellSet (tetCell T) := by
            intro v hv
            simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
            rcases hv with rfl | rfl | rfl
            · exact hVerts0.2.1
            · exact hVerts0.2.2.1
            · exact hVerts0.2.2.2
          have hx_cell : r⁻¹ • z ∈ polyCellSet (tetCell T) :=
            convexHull_min hTriSub (hConvCell (tetCell T)) hx_hull
          have hz_comb : (1 - r) • (0 : R3) + r • (r⁻¹ • z) ∈ polyCellSet (tetCell T) :=
            hConvCell (tetCell T) hVerts0.1 hx_cell (by linarith) (le_of_lt hr_pos) (by ring)
          simp only [smul_zero, zero_add, smul_smul, mul_inv_cancel₀ hr_ne, one_smul] at hz_comb
          exact ⟨tetCell T, ⟨d, hd, rfl⟩, hz_comb⟩
      · rintro ⟨_, ⟨d, hd, rfl⟩, hzH⟩
        let t := orientTri d
        let T : Tet3 := orientTet0 d
        have hDT : 0 < tetDet T := hDetPos d hd
        obtain ⟨h1, h2, h3, hsum⟩ := (hTetCellBary T hDT z).mp hzH
        have hz_eq : tetBary1 T z • t.1 + tetBary2 T z • t.2.1 + tetBary3 T z • t.2.2 = z :=
          hCramerVec0 t.1 t.2.1 t.2.2 hDT z
        have hr_eq : cubeNorm z = tetBary1 T z + tetBary2 T z + tetBary3 T z := by
          conv_lhs => rw [← hz_eq]
          exact hConeCubeNorm d hd (tetBary1 T z) (tetBary2 T z) (tetBary3 T z) h1 h2 h3
        exact (hMemClosedCube z).mpr (hr_eq.trans_le hsum)

  
  let coneAff : R3 × R3 × R3 → (R3 →ᵃ[ℝ] R3) := fun d =>
    let t := orientTri d
    (tetLinearPart (orientTet0 d) (0, α t.1, α t.2.1, α t.2.2)).toAffineMap

  have hEqCone : ∀ d ∈ tris, Set.EqOn α_hat (coneAff d) (polyCellSet (tetCell (orientTet0 d))) := by
    intro d hd z hzH
    let t := orientTri d
    let u₁ : R3 := t.1
    let u₂ : R3 := t.2.1
    let u₃ : R3 := t.2.2
    let T : Tet3 := orientTet0 d
    have hDT : 0 < tetDet T := hDetPos d hd
    by_cases hz0 : z = 0
    · subst hz0
      rw [hAlphaHat_zero]
      exact ((tetLinearPart T (0, α u₁, α u₂, α u₃)).map_zero).symm
    · obtain ⟨hl₁, hl₂, hl₃, _⟩ := (hTetCellBary T hDT z).mp hzH
      let l₁ : ℝ := tetBary1 T z
      let l₂ : ℝ := tetBary2 T z
      let l₃ : ℝ := tetBary3 T z
      have hz_eq : l₁ • u₁ + l₂ • u₂ + l₃ • u₃ = z := hCramerVec0 u₁ u₂ u₃ hDT z
      let r : ℝ := cubeNorm z
      have hr_eq : r = l₁ + l₂ + l₃ := by
        dsimp only [r]
        rw [← hz_eq]
        exact hConeCubeNorm d hd l₁ l₂ l₃ hl₁ hl₂ hl₃
      have hr_ne : r ≠ 0 := mt (hCubeNorm_eq_zero z).mp hz0
      have hr_pos : 0 < r := lt_of_le_of_ne (hCubeNorm_nonneg z) hr_ne.symm
      let μ₁ : ℝ := r⁻¹ * l₁
      let μ₂ : ℝ := r⁻¹ * l₂
      let μ₃ : ℝ := r⁻¹ * l₃
      have hμ₁ : 0 ≤ μ₁ := mul_nonneg (inv_nonneg.mpr (le_of_lt hr_pos)) hl₁
      have hμ₂ : 0 ≤ μ₂ := mul_nonneg (inv_nonneg.mpr (le_of_lt hr_pos)) hl₂
      have hμ₃ : 0 ≤ μ₃ := mul_nonneg (inv_nonneg.mpr (le_of_lt hr_pos)) hl₃
      have hμ_sum : μ₁ + μ₂ + μ₃ = 1 := by
        dsimp only [μ₁, μ₂, μ₃]
        rw [← mul_add, ← mul_add, ← hr_eq]
        exact inv_mul_cancel₀ hr_ne
      have hx_comb : r⁻¹ • z = μ₁ • u₁ + μ₂ • u₂ + μ₃ • u₃ := by
        dsimp only [μ₁, μ₂, μ₃]
        rw [← hz_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      have hu₁_hull : u₁ ∈ surfTriHull d := by
        rw [← hOrientHull d]
        exact subset_convexHull ℝ (surfTriVerts t) (by simp [surfTriVerts, u₁])
      have hu₂_hull : u₂ ∈ surfTriHull d := by
        rw [← hOrientHull d]
        exact subset_convexHull ℝ (surfTriVerts t) (by simp [surfTriVerts, u₂])
      have hu₃_hull : u₃ ∈ surfTriHull d := by
        rw [← hOrientHull d]
        exact subset_convexHull ℝ (surfTriVerts t) (by simp [surfTriVerts, u₃])
      have hx_hull : r⁻¹ • z ∈ surfTriHull d := by
        rw [hx_comb]
        exact hConv3 (convex_convexHull ℝ (surfTriVerts d))
          hu₁_hull hu₂_hull hu₃_hull hμ₁ hμ₂ hμ₃ hμ_sum
      obtain ⟨M, hEqM⟩ := hAff d hd
      have hM_apply : ∀ y : R3, M y = M.linear y + M 0 :=
        fun y => by simpa using M.map_vadd 0 y
      have hM_comb :
          M (r⁻¹ • z) = μ₁ • M u₁ + μ₂ • M u₂ + μ₃ • M u₃ := by
        rw [hx_comb, hM_apply, hM_apply u₁, hM_apply u₂, hM_apply u₃,
            map_add, map_add, map_smul, map_smul, map_smul]
        have hM0 : M 0 = (μ₁ + μ₂ + μ₃) • M 0 := by rw [hμ_sum, one_smul]
        conv_lhs => rw [hM0]
        simp only [add_smul, smul_add]
        abel
      have hα_ray : α (r⁻¹ • z) = μ₁ • α u₁ + μ₂ • α u₂ + μ₃ • α u₃ := by
        rw [hEqM hx_hull, hM_comb, ← hEqM hu₁_hull, ← hEqM hu₂_hull, ← hEqM hu₃_hull]
      have hHat_val : α_hat z = l₁ • α u₁ + l₂ • α u₂ + l₃ • α u₃ := by
        change r • α (r⁻¹ • z) = l₁ • α u₁ + l₂ • α u₂ + l₃ • α u₃
        rw [hα_ray, smul_add, smul_add]
        dsimp only [μ₁, μ₂, μ₃]
        simp only [smul_smul, ← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]
      have hCone_val : coneAff d z = l₁ • α u₁ + l₂ • α u₂ + l₃ • α u₃ := by
        change (inner ℝ (tetNormal1 T) z / tetDet T) • (α u₁ - 0) +
          (inner ℝ (tetNormal2 T) z / tetDet T) • (α u₂ - 0) +
          (inner ℝ (tetNormal3 T) z / tetDet T) • (α u₃ - 0) =
          tetBary1 T z • α u₁ + tetBary2 T z • α u₂ + tetBary3 T z • α u₃
        unfold tetBary1 tetBary2 tetBary3
        simp only [T, orientTet0, sub_zero]
      exact hHat_val.trans hCone_val.symm

  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
        have hUniv : polyCellSet [] = Set.univ := by
          ext x
          simp [polyCellSet]
        rw [hUniv]
        exact isClosed_univ
    | cons p H' ih =>
        have hCons : polyCellSet (p :: H') = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet H' := by
          ext x
          simp [polyCellSet]
        rw [hCons]
        exact (isClosed_le (hContInner p.1) continuous_const).inter ih

  have hCoverCont : ∀ L : List (R3 × R3 × R3),
      (∀ d ∈ L, Set.EqOn α_hat (coneAff d) (polyCellSet (tetCell (orientTet0 d)))) →
      IsClosed {z : R3 | ∃ d ∈ L, z ∈ polyCellSet (tetCell (orientTet0 d))} ∧
      ContinuousOn α_hat {z : R3 | ∃ d ∈ L, z ∈ polyCellSet (tetCell (orientTet0 d))} := by
    intro L
    induction L with
    | nil =>
        intro _
        have hEmp : {z : R3 | ∃ d ∈ ([] : List (R3 × R3 × R3)),
            z ∈ polyCellSet (tetCell (orientTet0 d))} = ∅ := by
          ext z
          simp
        rw [hEmp]
        exact ⟨isClosed_empty, continuousOn_empty α_hat⟩
    | cons d L' ih =>
        intro hEqL
        obtain ⟨hClL', hContL'⟩ := ih (fun d' hd' => hEqL d' (List.mem_cons_of_mem d hd'))
        have hUnion :
            {z : R3 | ∃ d' ∈ d :: L', z ∈ polyCellSet (tetCell (orientTet0 d'))} =
              polyCellSet (tetCell (orientTet0 d)) ∪
                {z : R3 | ∃ d' ∈ L', z ∈ polyCellSet (tetCell (orientTet0 d'))} := by
          ext z
          simp only [Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp, Set.mem_union]
        rw [hUnion]
        have hClHead : IsClosed (polyCellSet (tetCell (orientTet0 d))) :=
          hClosedCell (tetCell (orientTet0 d))
        have hContHead : ContinuousOn α_hat (polyCellSet (tetCell (orientTet0 d))) :=
          (AffineMap.continuous_of_finiteDimensional (coneAff d)).continuousOn.congr
            (hEqL d List.mem_cons_self)
        exact ⟨hClHead.union hClL', hContHead.union_of_isClosed hContL' hClHead hClL'⟩

  have hCubeEqCover :
      closedCube3 1 = {z : R3 | ∃ d ∈ tris, z ∈ polyCellSet (tetCell (orientTet0 d))} := by
    rw [hPartCone.2.2]
    ext z
    simp only [Set.mem_ofPred_eq, cells, List.mem_map]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, hz⟩
      exact ⟨d, hd, hz⟩
    · rintro ⟨d, hd, hz⟩
      exact ⟨tetCell (orientTet0 d), ⟨d, hd, rfl⟩, hz⟩

  have hCont_αhat : ContinuousOn α_hat (closedCube3 1) := by
    rw [hCubeEqCover]
    exact (hCoverCont tris hEqCone).2

  have hPA_αhat : IsPiecewiseAffineMapOn (closedCube3 1) α_hat := by
    refine ⟨hCont_αhat, cells, hPartCone, ?_⟩
    intro H hH
    rcases List.mem_map.mp hH with ⟨d, hd, rfl⟩
    exact ⟨coneAff d, hEqCone d hd⟩

  exact ⟨α_hat, hPA_αhat, hInj_αhat, hImg_αhat, hBdry_αhat⟩


theorem collar_boundary_triangulation_and_cone_matching : (∀ Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv : R3 → R3,
      IsGlobalPLHomeoR3 Ψ₁ Ψ₁_inv →
      IsGlobalPLHomeoR3 Ψ₂ Ψ₂_inv →
      IsGlobalPLHomeoR3 (Ψ₂ ∘ Ψ₁) (Ψ₁_inv ∘ Ψ₂_inv)) ∧
    ∀ b_collar : R3 → R3,
      IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 1) b_collar →
      Set.InjOn b_collar (plCubeBdry 1) →
      (∃ K₀ : List (R3 × R3 × R3),
        IsPoly2Sphere K₀ ∧
        surfCarrier K₀ = b_collar '' plCubeBdry 1) ∧
      (∀ Ψ Ψ_inv : R3 → R3,
        IsGlobalPLHomeoR3 Ψ Ψ_inv →
        Ψ '' (b_collar '' plCubeBdry 1) = plCubeBdry 1 →
        ∃ G_cube : R3 → R3,
          IsPiecewiseAffineMapOn (closedCube3 1) G_cube ∧
          Set.InjOn G_cube (closedCube3 1) ∧
          G_cube '' closedCube3 1 = Ψ_inv '' closedCube3 1 ∧
          (∀ x ∈ plCubeBdry 1, G_cube x = b_collar x)) :=
by
  classical
  refine ⟨piecewise_affine_and_global_pl_homeo_comp.2, ?_⟩
  intro b_collar hPA_collar hInj_bdry

  have hBdrySubCol : plCubeBdry 1 ⊆ closedCube3 (9 / 8) \ openCube3 1 := by
    rintro x ⟨hx_cl, hx_not_op⟩
    exact ⟨fun i => le_trans (hx_cl i) (by norm_num), hx_not_op⟩
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hOpenCube1 : IsOpen (openCube3 1) := by
    have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
      ext x
      simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x
      simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
      intro i
      have hi : |x i| ≤ 1 := hx i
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
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hCompactBdry1 : IsCompact (plCubeBdry 1) :=
    hCompactCube1.diff hOpenCube1

  have hBaryCellSelect : ∀ {K : Set R3} {cells_K : List PolyCell3},
      IsPolyCellPartition K cells_K →
      ∀ d : R3 × R3 × R3,
        surfTriHull d ⊆ K →
        (∀ p ∈ cells_K.flatten,
          (∀ y ∈ surfTriHull d, inner ℝ p.1 y ≤ p.2) ∨
          (∀ y ∈ surfTriHull d, p.2 ≤ inner ℝ p.1 y)) →
        ∃ H ∈ cells_K, surfTriHull d ⊆ polyCellSet H := by
    intro K cells_K hPart d hSubK hSign
    have hv1 : d.1 ∈ surfTriHull d :=
      subset_convexHull ℝ (surfTriVerts d) (by simp [surfTriVerts])
    have hv2 : d.2.1 ∈ surfTriHull d :=
      subset_convexHull ℝ (surfTriVerts d) (by simp [surfTriVerts])
    have hv3 : d.2.2 ∈ surfTriHull d :=
      subset_convexHull ℝ (surfTriVerts d) (by simp [surfTriVerts])
    have hConvHull : Convex ℝ (surfTriHull d) := convex_convexHull ℝ (surfTriVerts d)
    let m12 : R3 := (1 / 2 : ℝ) • d.1 + (1 / 2 : ℝ) • d.2.1
    have hm12 : m12 ∈ surfTriHull d :=
      hConvHull hv1 hv2 (by norm_num) (by norm_num) (by norm_num)
    let x0 : R3 := (1 / 3 : ℝ) • d.1 + (1 / 3 : ℝ) • d.2.1 + (1 / 3 : ℝ) • d.2.2
    have hx0_eq : (2 / 3 : ℝ) • m12 + (1 / 3 : ℝ) • d.2.2 = x0 := by
      dsimp only [m12, x0]
      ext i
      change (2 / 3 : ℝ) * ((1 / 2 : ℝ) * d.1 i + (1 / 2 : ℝ) * d.2.1 i) + (1 / 3 : ℝ) * d.2.2 i =
        (1 / 3 : ℝ) * d.1 i + (1 / 3 : ℝ) * d.2.1 i + (1 / 3 : ℝ) * d.2.2 i
      ring
    have hx0_hull : x0 ∈ surfTriHull d := by
      rw [← hx0_eq]
      exact hConvHull hm12 hv3 (by norm_num) (by norm_num) (by norm_num)
    have hx0_K : x0 ∈ {x : R3 | ∃ H ∈ cells_K, x ∈ polyCellSet H} := by
      rw [← hPart.2.2]
      exact hSubK hx0_hull
    rcases hx0_K with ⟨H, hH_mem, hx0_H⟩
    refine ⟨H, hH_mem, ?_⟩
    intro y hy p hp
    have hp_flat : p ∈ cells_K.flatten := List.mem_flatten.mpr ⟨H, hH_mem, hp⟩
    have hx0_le : inner ℝ p.1 x0 ≤ p.2 := hx0_H p hp
    have hx0_inner : inner ℝ p.1 x0 =
        (1 / 3 : ℝ) * inner ℝ p.1 d.1 +
        (1 / 3 : ℝ) * inner ℝ p.1 d.2.1 +
        (1 / 3 : ℝ) * inner ℝ p.1 d.2.2 := by
      dsimp only [x0]
      simp only [inner_add_right, real_inner_smul_right]
    rcases hSign p hp_flat with hLe | hGe
    · exact hLe y hy
    · have hg1 : p.2 ≤ inner ℝ p.1 d.1 := hGe d.1 hv1
      have hg2 : p.2 ≤ inner ℝ p.1 d.2.1 := hGe d.2.1 hv2
      have hg3 : p.2 ≤ inner ℝ p.1 d.2.2 := hGe d.2.2 hv3
      have hl1 : inner ℝ p.1 d.1 ≤ p.2 := by linarith
      have hl2 : inner ℝ p.1 d.2.1 ≤ p.2 := by linarith
      have hl3 : inner ℝ p.1 d.2.2 ≤ p.2 := by linarith
      have hConvSp : Convex ℝ {z : R3 | inner ℝ p.1 z ≤ p.2} := by
        intro z1 hz1 z2 hz2 a b ha hb hab
        change inner ℝ p.1 (a • z1 + b • z2) ≤ p.2
        have hz1' : inner ℝ p.1 z1 ≤ p.2 := hz1
        have hz2' : inner ℝ p.1 z2 ≤ p.2 := hz2
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        calc a * inner ℝ p.1 z1 + b * inner ℝ p.1 z2
            ≤ a * p.2 + b * p.2 :=
              add_le_add (mul_le_mul_of_nonneg_left hz1' ha)
                (mul_le_mul_of_nonneg_left hz2' hb)
          _ = (a + b) * p.2 := by ring
          _ = p.2 := by rw [hab, one_mul]
      have hVertsSub : surfTriVerts d ⊆ {z : R3 | inner ℝ p.1 z ≤ p.2} := by
        intro v hv
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl
        · exact hl1
        · exact hl2
        · exact hl3
      exact convexHull_min hVertsSub hConvSp hy

  have hAffApply : ∀ (A : R3 →ᵃ[ℝ] R3) (x : R3), A x = A.linear x + A 0 :=
    fun A x => by simpa using A.map_vadd 0 x

  have hAffComb2 : ∀ (A : R3 →ᵃ[ℝ] R3) (a b : ℝ) (x y : R3),
      a + b = 1 → A (a • x + b • y) = a • A x + b • A y := by
    intro A a b x y hab
    rw [hAffApply A (a • x + b • y), hAffApply A x, hAffApply A y,
      map_add, map_smul, map_smul]
    ext i
    change a * (A.linear x) i + b * (A.linear y) i + (A 0) i =
      a * ((A.linear x) i + (A 0) i) + b * ((A.linear y) i + (A 0) i)
    calc a * (A.linear x) i + b * (A.linear y) i + (A 0) i
        = a * (A.linear x) i + b * (A.linear y) i + (a + b) * (A 0) i := by rw [hab, one_mul]
      _ = a * ((A.linear x) i + (A 0) i) + b * ((A.linear y) i + (A 0) i) := by ring

  have hImgDiffInj : ∀ {U S T : Set R3} {f : R3 → R3},
      Set.InjOn f U → S ⊆ U → T ⊆ U → f '' (S \ T) = (f '' S) \ (f '' T) := by
    intro U S T f hInj hSU hTU
    ext y
    constructor
    · rintro ⟨x, ⟨hxS, hxT⟩, rfl⟩
      refine ⟨Set.mem_image_of_mem f hxS, ?_⟩
      rintro ⟨x', hx'T, hEq⟩
      exact hxT (hInj (hSU hxS) (hTU hx'T) hEq.symm ▸ hx'T)
    · rintro ⟨⟨x, hxS, rfl⟩, hyNotT⟩
      exact ⟨x, ⟨hxS, fun hxT => hyNotT (Set.mem_image_of_mem f hxT)⟩, rfl⟩

  have hImgInterInj : ∀ {U S T : Set R3} {f : R3 → R3},
      Set.InjOn f U → S ⊆ U → T ⊆ U → f '' (S ∩ T) = (f '' S) ∩ (f '' T) := by
    intro U S T f hInj hSU hTU
    ext y
    constructor
    · rintro ⟨x, ⟨hxS, hxT⟩, rfl⟩
      exact ⟨Set.mem_image_of_mem f hxS, Set.mem_image_of_mem f hxT⟩
    · rintro ⟨⟨x1, hx1S, rfl⟩, ⟨x2, hx2T, hEq⟩⟩
      have hx21 : x2 = x1 := hInj (hTU hx2T) (hSU hx1S) hEq
      exact ⟨x1, ⟨hx1S, hx21 ▸ hx2T⟩, rfl⟩

  have hTriVertsImg : ∀ (f : R3 → R3) (d : R3 × R3 × R3),
      surfTriVerts (f d.1, f d.2.1, f d.2.2) = f '' surfTriVerts d := by
    intro f d
    ext y
    simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨d.1, Or.inl rfl, rfl⟩
      · exact ⟨d.2.1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨d.2.2, Or.inr (Or.inr rfl), rfl⟩
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

  have hTriHullImg : ∀ (f : R3 → R3) (d : R3 × R3 × R3) (A : R3 →ᵃ[ℝ] R3),
      Set.EqOn f A (surfTriHull d) →
      surfTriHull (f d.1, f d.2.1, f d.2.2) = f '' surfTriHull d := by
    intro f d A hEqA
    have hVertsSub : surfTriVerts d ⊆ surfTriHull d := subset_convexHull ℝ (surfTriVerts d)
    calc surfTriHull (f d.1, f d.2.1, f d.2.2)
        = convexHull ℝ (f '' surfTriVerts d) := by rw [surfTriHull, hTriVertsImg f d]
      _ = convexHull ℝ (A '' surfTriVerts d) := by rw [(hEqA.mono hVertsSub).image_eq]
      _ = A '' surfTriHull d := (AffineMap.image_convexHull A (surfTriVerts d)).symm
      _ = f '' surfTriHull d := hEqA.image_eq.symm

  have hEdgesSubHull : ∀ d : R3 × R3 × R3, surfTriEdges d ⊆ surfTriHull d := by
    intro d
    have hv1 : d.1 ∈ surfTriHull d :=
      subset_convexHull ℝ (surfTriVerts d) (by simp [surfTriVerts])
    have hv2 : d.2.1 ∈ surfTriHull d :=
      subset_convexHull ℝ (surfTriVerts d) (by simp [surfTriVerts])
    have hv3 : d.2.2 ∈ surfTriHull d :=
      subset_convexHull ℝ (surfTriVerts d) (by simp [surfTriVerts])
    have hConv := convex_convexHull ℝ (surfTriVerts d)
    rintro x ((hx12 | hx23) | hx31)
    · exact hConv.segment_subset hv1 hv2 hx12
    · exact hConv.segment_subset hv2 hv3 hx23
    · exact hConv.segment_subset hv3 hv1 hx31

  have hTriEdgesImg : ∀ (f : R3 → R3) (d : R3 × R3 × R3) (A : R3 →ᵃ[ℝ] R3),
      Set.EqOn f A (surfTriHull d) →
      surfTriEdges (f d.1, f d.2.1, f d.2.2) = f '' surfTriEdges d := by
    intro f d A hEqA
    have hv1 : d.1 ∈ surfTriHull d :=
      subset_convexHull ℝ (surfTriVerts d) (by simp [surfTriVerts])
    have hv2 : d.2.1 ∈ surfTriHull d :=
      subset_convexHull ℝ (surfTriVerts d) (by simp [surfTriVerts])
    have hv3 : d.2.2 ∈ surfTriHull d :=
      subset_convexHull ℝ (surfTriVerts d) (by simp [surfTriVerts])
    have hSegPush : ∀ {u v : R3}, u ∈ surfTriHull d → v ∈ surfTriHull d →
        segment ℝ (f u) (f v) = f '' segment ℝ u v := by
      intro u v hu hv
      have hPairSub : ({u, v} : Set R3) ⊆ surfTriHull d := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hu
        · exact hv
      have hSegSub : segment ℝ u v ⊆ surfTriHull d :=
        (convex_convexHull ℝ (surfTriVerts d)).segment_subset hu hv
      calc segment ℝ (f u) (f v)
          = convexHull ℝ ({f u, f v} : Set R3) := (convexHull_pair (f u) (f v)).symm
        _ = convexHull ℝ (f '' ({u, v} : Set R3)) := by rw [Set.image_pair]
        _ = convexHull ℝ (A '' ({u, v} : Set R3)) := by rw [(hEqA.mono hPairSub).image_eq]
        _ = A '' convexHull ℝ ({u, v} : Set R3) := (AffineMap.image_convexHull A _).symm
        _ = A '' segment ℝ u v := by rw [convexHull_pair]
        _ = f '' segment ℝ u v := (hEqA.mono hSegSub).image_eq.symm
    dsimp only [surfTriEdges]
    rw [Set.image_union, Set.image_union,
      hSegPush hv1 hv2, hSegPush hv2 hv3, hSegPush hv3 hv1]

  have hNotCollinearImg : ∀ (f : R3 → R3) (d : R3 × R3 × R3) (A : R3 →ᵃ[ℝ] R3),
      ¬ Collinear ℝ (surfTriVerts d) →
      Set.EqOn f A (surfTriHull d) →
      Set.InjOn f (surfTriHull d) →
      ¬ Collinear ℝ (surfTriVerts (f d.1, f d.2.1, f d.2.2)) := by
    intro f d A hNotCol hEqA hInjF hColImg
    have hInjA : Set.InjOn A (surfTriHull d) := by
      intro x1 hx1 x2 hx2 hAeq
      exact hInjF hx1 hx2 ((hEqA hx1).trans (hAeq.trans (hEqA hx2).symm))
    have hv1 : d.1 ∈ surfTriHull d :=
      subset_convexHull ℝ (surfTriVerts d) (by simp [surfTriVerts])
    have hv2 : d.2.1 ∈ surfTriHull d :=
      subset_convexHull ℝ (surfTriVerts d) (by simp [surfTriVerts])
    have hv3 : d.2.2 ∈ surfTriHull d :=
      subset_convexHull ℝ (surfTriVerts d) (by simp [surfTriVerts])
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hColImg
    rcases hColImg with ⟨p0, w, hLine⟩
    obtain ⟨r1, hr1⟩ := hLine (f d.1) (by simp [surfTriVerts])
    obtain ⟨r2, hr2⟩ := hLine (f d.2.1) (by simp [surfTriVerts])
    obtain ⟨r3, hr3⟩ := hLine (f d.2.2) (by simp [surfTriVerts])
    rw [hEqA hv1, vadd_eq_add] at hr1
    rw [hEqA hv2, vadd_eq_add] at hr2
    rw [hEqA hv3, vadd_eq_add] at hr3
    have hOrdCol : ∀ (u1 u2 u3 : R3) (s1 s2 s3 : ℝ),
        u1 ∈ surfTriHull d → u2 ∈ surfTriHull d → u3 ∈ surfTriHull d →
        s1 ≤ s2 → s2 ≤ s3 →
        A u1 = s1 • w + p0 → A u2 = s2 • w + p0 → A u3 = s3 • w + p0 →
        Collinear ℝ ({u1, u2, u3} : Set R3) := by
      intro u1 u2 u3 s1 s2 s3 hu1 hu2 hu3 hs12 hs23 hAu1 hAu2 hAu3
      rcases lt_or_eq_of_le (le_trans hs12 hs23) with hlt | heq
      · let θ : ℝ := (s2 - s1) / (s3 - s1)
        have hden_pos : 0 < s3 - s1 := sub_pos.mpr hlt
        have hden_ne : s3 - s1 ≠ 0 := ne_of_gt hden_pos
        have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hs12) (le_of_lt hden_pos)
        have h1θ0 : 0 ≤ 1 - θ := by
          have hsub : 1 - θ = (s3 - s2) / (s3 - s1) := by
            dsimp only [θ]
            field_simp
            ring
          rw [hsub]
          exact div_nonneg (sub_nonneg.mpr hs23) (le_of_lt hden_pos)
        let z : R3 := (1 - θ) • u1 + θ • u3
        have hz_hull : z ∈ surfTriHull d :=
          (convex_convexHull ℝ (surfTriVerts d)) hu1 hu3 h1θ0 hθ0 (by ring)
        have hAz : A z = A u2 := by
          dsimp only [z]
          rw [hAffComb2 A (1 - θ) θ u1 u3 (by ring), hAu1, hAu3, hAu2]
          have hsc : (1 - θ) * s1 + θ * s3 = s2 := by
            dsimp only [θ]
            field_simp
            ring
          ext i
          change (1 - θ) * (s1 * w i + p0 i) + θ * (s3 * w i + p0 i) = s2 * w i + p0 i
          calc (1 - θ) * (s1 * w i + p0 i) + θ * (s3 * w i + p0 i)
              = ((1 - θ) * s1 + θ * s3) * w i + p0 i := by ring
            _ = s2 * w i + p0 i := by rw [hsc]
        have hzu2 : z = u2 := hInjA hz_hull hu2 hAz
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨u1, u3 - u1, ?_⟩
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · refine ⟨θ, ?_⟩
          rw [← hzu2, vadd_eq_add]
          dsimp only [z]
          ext i
          change (1 - θ) * u1 i + θ * u3 i = θ * (u3 i - u1 i) + u1 i
          ring
        · refine ⟨1, ?_⟩
          simp [vadd_eq_add]
      · have hs12_eq : s1 = s2 := le_antisymm hs12 (by linarith)
        have hAu12 : A u1 = A u2 := by rw [hAu1, hAu2, hs12_eq]
        have hu12 : u1 = u2 := hInjA hu1 hu2 hAu12
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨u1, u3 - u1, ?_⟩
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨0, by rw [← hu12]; simp⟩
        · refine ⟨1, ?_⟩
          simp [vadd_eq_add]
    have hColOrig : Collinear ℝ (surfTriVerts d) := by
      rcases le_total r1 r2 with h12 | h21
      · rcases le_total r2 r3 with h23 | h32
        · exact hOrdCol d.1 d.2.1 d.2.2 r1 r2 r3 hv1 hv2 hv3 h12 h23 hr1 hr2 hr3
        · rcases le_total r1 r3 with h13 | h31
          · have hSet : ({d.1, d.2.2, d.2.1} : Set R3) = surfTriVerts d := by
              ext x; simp [surfTriVerts]; tauto
            rw [← hSet]
            exact hOrdCol d.1 d.2.2 d.2.1 r1 r3 r2 hv1 hv3 hv2 h13 h32 hr1 hr3 hr2
          · have hSet : ({d.2.2, d.1, d.2.1} : Set R3) = surfTriVerts d := by
              ext x; simp [surfTriVerts]; tauto
            rw [← hSet]
            exact hOrdCol d.2.2 d.1 d.2.1 r3 r1 r2 hv3 hv1 hv2 h31 h12 hr3 hr1 hr2
      · rcases le_total r1 r3 with h13 | h31
        · have hSet : ({d.2.1, d.1, d.2.2} : Set R3) = surfTriVerts d := by
            ext x; simp [surfTriVerts]; tauto
          rw [← hSet]
          exact hOrdCol d.2.1 d.1 d.2.2 r2 r1 r3 hv2 hv1 hv3 h21 h13 hr2 hr1 hr3
        · rcases le_total r2 r3 with h23 | h32
          · have hSet : ({d.2.1, d.2.2, d.1} : Set R3) = surfTriVerts d := by
              ext x; simp [surfTriVerts]; tauto
            rw [← hSet]
            exact hOrdCol d.2.1 d.2.2 d.1 r2 r3 r1 hv2 hv3 hv1 h23 h31 hr2 hr3 hr1
          · have hSet : ({d.2.2, d.2.1, d.1} : Set R3) = surfTriVerts d := by
              ext x; simp [surfTriVerts]; tauto
            rw [← hSet]
            exact hOrdCol d.2.2 d.2.1 d.1 r3 r2 r1 hv3 hv2 hv1 h32 h21 hr3 hr2 hr1
    exact hNotCol hColOrig

  obtain ⟨hCont_col, cells_col, hPart_col, hAff_col⟩ := hPA_collar
  have hCont_bdry : ContinuousOn b_collar (plCubeBdry 1) := hCont_col.mono hBdrySubCol

  refine ⟨?_, ?_⟩
  · 
    obtain ⟨domTris₀, hConf₀, hCarrier₀, _, hSign₀⟩ :=
      cube_bdry_sign_definite_conforming_triangulation cells_col.flatten
    have hHullSubBdry₀ : ∀ d ∈ domTris₀, surfTriHull d ⊆ plCubeBdry 1 := by
      intro d hd x hx
      rw [← hCarrier₀]
      exact Set.mem_biUnion hd hx
    have hAff_dom₀ : ∀ d ∈ domTris₀, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn b_collar A (surfTriHull d) := by
      intro d hd
      obtain ⟨H, hH_mem, hSubH⟩ :=
        hBaryCellSelect hPart_col d ((hHullSubBdry₀ d hd).trans hBdrySubCol) (hSign₀ d hd)
      obtain ⟨A, hEqA⟩ := hAff_col H hH_mem
      exact ⟨A, hEqA.mono hSubH⟩
    let ϕ : R3 × R3 × R3 → R3 × R3 × R3 :=
      fun d => (b_collar d.1, b_collar d.2.1, b_collar d.2.2)
    let K₀ : List (R3 × R3 × R3) := domTris₀.map ϕ
    have hOpenImg₀ : ∀ d ∈ domTris₀, surfTriOpen (ϕ d) = b_collar '' surfTriOpen d := by
      intro d hd
      obtain ⟨A, hEqA⟩ := hAff_dom₀ d hd
      have hSubB := hHullSubBdry₀ d hd
      dsimp only [surfTriOpen, ϕ]
      rw [hTriHullImg b_collar d A hEqA, hTriEdgesImg b_collar d A hEqA,
        ← hImgDiffInj hInj_bdry hSubB ((hEdgesSubHull d).trans hSubB)]
    have hCarrier_K₀ : surfCarrier K₀ = b_collar '' plCubeBdry 1 := by
      ext y
      simp only [surfCarrier, K₀, Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨_, ⟨d, hd, rfl⟩, hy⟩
        obtain ⟨A, hEqA⟩ := hAff_dom₀ d hd
        rw [hTriHullImg b_collar d A hEqA] at hy
        exact Set.image_mono (hHullSubBdry₀ d hd) hy
      · intro hy
        rw [← hCarrier₀] at hy
        rcases hy with ⟨x, hx, rfl⟩
        simp only [surfCarrier, Set.mem_iUnion] at hx
        rcases hx with ⟨d, hd, hx_hull⟩
        obtain ⟨A, hEqA⟩ := hAff_dom₀ d hd
        refine ⟨ϕ d, ⟨d, hd, rfl⟩, ?_⟩
        dsimp only [ϕ]
        rw [hTriHullImg b_collar d A hEqA]
        exact Set.mem_image_of_mem b_collar hx_hull
    have hConf_K₀ : IsConformingTriList K₀ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hNil
        exact hConf₀.1 (List.map_eq_nil_iff.mp hNil)
      · intro t ht
        rcases List.mem_map.mp ht with ⟨d, hd, rfl⟩
        obtain ⟨A, hEqA⟩ := hAff_dom₀ d hd
        exact hNotCollinearImg b_collar d A (hConf₀.2.1 d hd) hEqA
          (hInj_bdry.mono (hHullSubBdry₀ d hd))
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        have hi0 : i < domTris₀.length := by simpa [K₀] using hi
        have hj0 : j < domTris₀.length := by simpa [K₀] using hj
        have hDisj0 : Disjoint (surfTriOpen domTris₀[i]) (surfTriOpen domTris₀[j]) :=
          (List.pairwise_iff_getElem.mp hConf₀.2.2.1) i j hi0 hj0 hij
        have hd_i : domTris₀[i] ∈ domTris₀ := List.getElem_mem hi0
        have hd_j : domTris₀[j] ∈ domTris₀ := List.getElem_mem hj0
        simp only [K₀, List.getElem_map]
        rw [hOpenImg₀ domTris₀[i] hd_i, hOpenImg₀ domTris₀[j] hd_j, Set.disjoint_left]
        rintro _ ⟨x1, hx1, rfl⟩ ⟨x2, hx2, hEq⟩
        have hx1_bdry : x1 ∈ plCubeBdry 1 := hHullSubBdry₀ domTris₀[i] hd_i hx1.1
        have hx2_bdry : x2 ∈ plCubeBdry 1 := hHullSubBdry₀ domTris₀[j] hd_j hx2.1
        have hx12 : x1 = x2 := hInj_bdry hx1_bdry hx2_bdry hEq.symm
        exact Set.disjoint_left.mp hDisj0 hx1 (hx12 ▸ hx2)
      · intro t1 ht1 t2 ht2
        rcases List.mem_map.mp ht1 with ⟨d1, hd1, rfl⟩
        rcases List.mem_map.mp ht2 with ⟨d2, hd2, rfl⟩
        obtain ⟨A1, hEqA1⟩ := hAff_dom₀ d1 hd1
        obtain ⟨A2, hEqA2⟩ := hAff_dom₀ d2 hd2
        have hSubB1 := hHullSubBdry₀ d1 hd1
        have hSubB2 := hHullSubBdry₀ d2 hd2
        have hVSub1 : surfTriVerts d1 ⊆ plCubeBdry 1 :=
          (subset_convexHull ℝ (surfTriVerts d1)).trans hSubB1
        have hVSub2 : surfTriVerts d2 ⊆ plCubeBdry 1 :=
          (subset_convexHull ℝ (surfTriVerts d2)).trans hSubB2
        have hConvInterSub :
            convexHull ℝ (surfTriVerts d1 ∩ surfTriVerts d2) ⊆ surfTriHull d1 :=
          convexHull_mono Set.inter_subset_left
        have hInterSub1 : surfTriVerts d1 ∩ surfTriVerts d2 ⊆ surfTriHull d1 :=
          Set.inter_subset_left.trans (subset_convexHull ℝ (surfTriVerts d1))
        dsimp only [ϕ]
        rw [hTriHullImg b_collar d1 A1 hEqA1,
          hTriHullImg b_collar d2 A2 hEqA2,
          ← hImgInterInj hInj_bdry hSubB1 hSubB2,
          hConf₀.2.2.2 d1 hd1 d2 hd2,
          (hEqA1.mono hConvInterSub).image_eq,
          AffineMap.image_convexHull,
          ← (hEqA1.mono hInterSub1).image_eq,
          hImgInterInj hInj_bdry hVSub1 hVSub2,
          ← hTriVertsImg b_collar d1,
          ← hTriVertsImg b_collar d2]
    refine ⟨K₀, ⟨hConf_K₀, domTris₀, b_collar, hConf₀, hCarrier₀, hCont_bdry, hInj_bdry,
      hAff_dom₀, hCarrier_K₀.symm⟩, hCarrier_K₀⟩

  · 
    intro Ψ Ψ_inv hPL hImg
    let α : R3 → R3 := Ψ ∘ b_collar
    have hCont_α : ContinuousOn α (plCubeBdry 1) :=
      hPL.1.comp_continuousOn hCont_bdry
    have hInj_α : Set.InjOn α (plCubeBdry 1) :=
      (Function.LeftInverse.injective hPL.2.2.1).comp_injOn hInj_bdry
    have hImg_α : α '' plCubeBdry 1 = plCubeBdry 1 := by
      dsimp only [α]
      rw [Set.image_comp, hImg]

    have hCompactImgB : IsCompact (b_collar '' plCubeBdry 1) :=
      hCompactBdry1.image_of_continuousOn hCont_bdry
    obtain ⟨M_b, hM_b⟩ := hCompactImgB.isBounded.exists_norm_le
    let R_b : ℝ := max M_b 0 + 1
    have hR_b : 0 < R_b := by
      dsimp only [R_b]
      linarith [le_max_right M_b 0]
    have hImgB_sub_Rb : b_collar '' plCubeBdry 1 ⊆ closedCube3 R_b := by
      intro y hy i
      have hnorm : ‖y‖ ≤ M_b := hM_b y hy
      have hcoord : |y i| ≤ ‖y‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      have hMb_le : M_b ≤ max M_b 0 := le_max_left M_b 0
      dsimp only [R_b]
      linarith

    obtain ⟨_, cells_Ψ, hPart_Ψ, hAff_Ψ⟩ := (hPL.2.2.2.2 R_b hR_b).1
    let A_col : Fin cells_col.length → (R3 →ᵃ[ℝ] R3) :=
      fun idx => Classical.choose (hAff_col cells_col[idx] (List.getElem_mem idx.isLt))
    have hA_col_spec : ∀ idx : Fin cells_col.length,
        Set.EqOn b_collar (A_col idx) (polyCellSet cells_col[idx]) :=
      fun idx => Classical.choose_spec (hAff_col cells_col[idx] (List.getElem_mem idx.isLt))

    let pullConstraint : (R3 →ᵃ[ℝ] R3) → R3 × ℝ → R3 × ℝ :=
      fun A p => (LinearMap.adjoint A.linear p.1, p.2 - inner ℝ p.1 (A 0))
    have hPullInner : ∀ (A : R3 →ᵃ[ℝ] R3) (p : R3 × ℝ) (x : R3),
        inner ℝ (pullConstraint A p).1 x = inner ℝ p.1 (A x) - inner ℝ p.1 (A 0) := by
      intro A p x
      dsimp only [pullConstraint]
      rw [LinearMap.adjoint_inner_left, hAffApply A x, inner_add_right]
      ring

    let planes_α : List (R3 × ℝ) :=
      cells_col.flatten ++
        (List.finRange cells_col.length).flatMap (fun idx =>
          cells_Ψ.flatten.map (pullConstraint (A_col idx)))

    obtain ⟨tris_α, hConf_α, hCarrier_α, hFaces_α, hSign_α⟩ :=
      cube_bdry_sign_definite_conforming_triangulation planes_α

    have hAff_α : ∀ d ∈ tris_α, ∃ M : R3 →ᵃ[ℝ] R3, Set.EqOn α M (surfTriHull d) := by
      intro d hd
      have hSubBdry : surfTriHull d ⊆ plCubeBdry 1 := by
        intro x hx
        rw [← hCarrier_α]
        exact Set.mem_biUnion hd hx
      have hSign_col : ∀ p ∈ cells_col.flatten,
          (∀ y ∈ surfTriHull d, inner ℝ p.1 y ≤ p.2) ∨
          (∀ y ∈ surfTriHull d, p.2 ≤ inner ℝ p.1 y) :=
        fun p hp => hSign_α d hd p (List.mem_append_left _ hp)
      obtain ⟨H_col, hH_col_mem, hSub_Hcol⟩ :=
        hBaryCellSelect hPart_col d (hSubBdry.trans hBdrySubCol) hSign_col
      obtain ⟨i_nat, hi_lt, hH_eq⟩ := List.mem_iff_getElem.mp hH_col_mem
      let idx : Fin cells_col.length := ⟨i_nat, hi_lt⟩
      have hEq_b : Set.EqOn b_collar (A_col idx) (surfTriHull d) := by
        refine (hA_col_spec idx).mono ?_
        change surfTriHull d ⊆ polyCellSet cells_col[i_nat]
        rwa [hH_eq]
      let d' : R3 × R3 × R3 := (A_col idx d.1, A_col idx d.2.1, A_col idx d.2.2)
      have hHull_d' : surfTriHull d' = (A_col idx) '' surfTriHull d :=
        hTriHullImg (A_col idx) d (A_col idx) (Set.eqOn_refl _ _)
      have hSub_Rb : surfTriHull d' ⊆ closedCube3 R_b := by
        rw [hHull_d', ← hEq_b.image_eq]
        exact (Set.image_mono hSubBdry).trans hImgB_sub_Rb
      have hSign_Ψ : ∀ p ∈ cells_Ψ.flatten,
          (∀ y ∈ surfTriHull d', inner ℝ p.1 y ≤ p.2) ∨
          (∀ y ∈ surfTriHull d', p.2 ≤ inner ℝ p.1 y) := by
        intro p hp
        let q : R3 × ℝ := pullConstraint (A_col idx) p
        have hq_mem : q ∈ planes_α := by
          apply List.mem_append_right
          exact List.mem_flatMap.mpr
            ⟨idx, List.mem_finRange idx, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
        rcases hSign_α d hd q hq_mem with hLe | hGe
        · left
          intro y hy
          rw [hHull_d'] at hy
          rcases hy with ⟨x, hx, rfl⟩
          have hx_le : inner ℝ q.1 x ≤ q.2 := hLe x hx
          have hIn := hPullInner (A_col idx) p x
          dsimp only [q] at hx_le
          dsimp only [pullConstraint] at hx_le
          linarith
        · right
          intro y hy
          rw [hHull_d'] at hy
          rcases hy with ⟨x, hx, rfl⟩
          have hx_ge : q.2 ≤ inner ℝ q.1 x := hGe x hx
          have hIn := hPullInner (A_col idx) p x
          dsimp only [q] at hx_ge
          dsimp only [pullConstraint] at hx_ge
          linarith
      obtain ⟨H_Ψ, hH_Ψ_mem, hSub_HΨ⟩ :=
        hBaryCellSelect hPart_Ψ d' hSub_Rb hSign_Ψ
      obtain ⟨B_d, hEq_Bd⟩ := hAff_Ψ H_Ψ hH_Ψ_mem
      refine ⟨B_d.comp (A_col idx), ?_⟩
      intro x hx
      have hAx_mem : A_col idx x ∈ polyCellSet H_Ψ := by
        apply hSub_HΨ
        rw [hHull_d']
        exact Set.mem_image_of_mem (A_col idx) hx
      change Ψ (b_collar x) = B_d (A_col idx x)
      rw [hEq_b hx, hEq_Bd hAx_mem]

    obtain ⟨α_hat, hPA_αhat, hInj_αhat, hImg_αhat, hBdry_αhat⟩ :=
      cube_bdry_tri_radial_coning tris_α α hConf_α hCarrier_α hFaces_α
        hCont_α hInj_α hImg_α hAff_α

    let G_cube : R3 → R3 := Ψ_inv ∘ α_hat
    have hMaps_αhat : Set.MapsTo α_hat (closedCube3 1) (closedCube3 1) := by
      intro z hz
      rw [← hImg_αhat]
      exact Set.mem_image_of_mem α_hat hz
    have hPA_Gcube : IsPiecewiseAffineMapOn (closedCube3 1) G_cube :=
      piecewise_affine_and_global_pl_homeo_comp.1 (closedCube3 1) (closedCube3 1)
        α_hat Ψ_inv hPA_αhat hInj_αhat hMaps_αhat (hPL.2.2.2.2 1 one_pos).2
    have hInj_Gcube : Set.InjOn G_cube (closedCube3 1) :=
      (Function.LeftInverse.injective hPL.2.2.2.1).comp_injOn hInj_αhat
    have hImg_Gcube : G_cube '' closedCube3 1 = Ψ_inv '' closedCube3 1 := by
      dsimp only [G_cube]
      rw [Set.image_comp, hImg_αhat]
    have hBdry_Gcube : ∀ x ∈ plCubeBdry 1, G_cube x = b_collar x := by
      intro x hx
      change Ψ_inv (α_hat x) = b_collar x
      rw [hBdry_αhat x hx]
      exact hPL.2.2.1 (b_collar x)
    exact ⟨G_cube, hPA_Gcube, hInj_Gcube, hImg_Gcube, hBdry_Gcube⟩


theorem cube_bdry_nonvert_hinge_chart (domTris : List (R3 × R3 × R3))
    (hConfDom : IsConformingTriList domTris)
    (hCarrierDom : surfCarrier domTris = plCubeBdry 1)
    (x₀ : R3) (hx₀ : x₀ ∈ plCubeBdry 1)
    (hNotVert : x₀ ∉ surfVertFinset domTris) :
    ∃ (d_pos d_neg : R3 × R3 × R3) (v₁ v₂_pos v₂_neg : R3)
      (ψ : ℝ × ℝ → R3) (δ : ℝ),
      0 < δ ∧
      d_pos ∈ domTris ∧
      d_neg ∈ domTris ∧
      Set.InjOn ψ (closedSquare2 1) ∧
      (∀ w : ℝ × ℝ, |w.1| ≤ 1 → 0 ≤ w.2 → w.2 ≤ 1 →
        ψ w = x₀ + w.1 • v₁ + w.2 • v₂_pos ∧ ψ w ∈ surfTriHull d_pos) ∧
      (∀ w : ℝ × ℝ, |w.1| ≤ 1 → -1 ≤ w.2 → w.2 ≤ 0 →
        ψ w = x₀ + w.1 • v₁ + w.2 • v₂_neg ∧ ψ w ∈ surfTriHull d_neg) ∧
      (∀ y ∈ plCubeBdry 1, ‖y - x₀‖ < δ →
        ∃ w : ℝ × ℝ, |w.1| < 1 ∧ |w.2| < 1 ∧ ψ w = y) :=
by
  classical
  have hCoordLeNorm : ∀ (z : R3) (i : Fin 3), |z i| ≤ ‖z‖ := by
    intro z i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hNormSqMk : ∀ a b c : ℝ, ‖BraidClosure.mkR3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    intro a b c
    have hsq : ‖BraidClosure.mkR3 a b c‖ ^ 2 =
        ∑ i : Fin 3, ‖(BraidClosure.mkR3 a b c).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (BraidClosure.mkR3 a b c)
    rw [Fin.sum_univ_three] at hsq
    simpa [BraidClosure.mkR3, Real.norm_eq_abs, sq_abs, add_assoc] using hsq
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have he₁_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by simpa [e₁] using hNormSqMk 0 1 0
    have hnn : 0 ≤ ‖e₁‖ := norm_nonneg e₁
    nlinarith
  have he₂_norm : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by simpa [e₂] using hNormSqMk 0 0 1
    have hnn : 0 ≤ ‖e₂‖ := norm_nonneg e₂
    nlinarith

  
  have hHull3_iff : ∀ (u v w z : R3),
      z ∈ convexHull ℝ ({u, v, w} : Set R3) ↔
        ∃ μ₁ μ₂ μ₃ : ℝ, 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ 0 ≤ μ₃ ∧ μ₁ + μ₂ + μ₃ = 1 ∧
          z = μ₁ • u + μ₂ • v + μ₃ • w := by
    intro u v w z
    constructor
    · intro hz
      let S : Set R3 := {p : R3 | ∃ μ₁ μ₂ μ₃ : ℝ,
        0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ 0 ≤ μ₃ ∧ μ₁ + μ₂ + μ₃ = 1 ∧ p = μ₁ • u + μ₂ • v + μ₃ • w}
      have hSub : ({u, v, w} : Set R3) ⊆ S := by
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ S := by
        rintro x ⟨μ₁, μ₂, μ₃, hμ₁, hμ₂, hμ₃, hμs, rfl⟩
               y ⟨ν₁, ν₂, ν₃, hν₁, hν₂, hν₃, hνs, rfl⟩ a b ha hb hab
        refine ⟨a * μ₁ + b * ν₁, a * μ₂ + b * ν₂, a * μ₃ + b * ν₃,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        module
      exact convexHull_min hSub hConv hz
    · rintro ⟨μ₁, μ₂, μ₃, hμ₁, hμ₂, hμ₃, hμs, rfl⟩
      have hu : u ∈ convexHull ℝ ({u, v, w} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hv : v ∈ convexHull ℝ ({u, v, w} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hw : w ∈ convexHull ℝ ({u, v, w} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hconv : Convex ℝ (convexHull ℝ ({u, v, w} : Set R3)) := convex_convexHull ℝ _
      rcases eq_or_lt_of_le (add_nonneg hμ₂ hμ₃) with hzero | hpos
      · have h20 : μ₂ = 0 := by linarith
        have h30 : μ₃ = 0 := by linarith
        have h11 : μ₁ = 1 := by linarith
        rw [h11, h20, h30]
        simpa using hu
      · have hne : μ₂ + μ₃ ≠ 0 := ne_of_gt hpos
        let q : R3 := (μ₂ / (μ₂ + μ₃)) • v + (μ₃ / (μ₂ + μ₃)) • w
        have hq : q ∈ convexHull ℝ ({u, v, w} : Set R3) := by
          refine hconv hv hw (div_nonneg hμ₂ (le_of_lt hpos)) (div_nonneg hμ₃ (le_of_lt hpos)) ?_
          rw [← add_div, div_self hne]
        have hcomb : μ₁ • u + (μ₂ + μ₃) • q ∈ convexHull ℝ ({u, v, w} : Set R3) :=
          hconv hu hq hμ₁ (le_of_lt hpos) (by linarith)
        have heq : μ₁ • u + (μ₂ + μ₃) • q = μ₁ • u + μ₂ • v + μ₃ • w := by
          dsimp only [q]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne,
            ← add_assoc]
        rwa [← heq]

  have hOpenPosBary : ∀ (d : R3 × R3 × R3) (z : R3),
      z ∈ surfTriOpen d →
      ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ c₁ + c₂ + c₃ = 1 ∧
        z = c₁ • d.1 + c₂ • d.2.1 + c₃ • d.2.2 := by
    rintro ⟨q₁, q₂, q₃⟩ z ⟨hz_hull, hz_nedge⟩
    obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hcs, hzeq⟩ :=
      (hHull3_iff q₁ q₂ q₃ z).mp hz_hull
    refine ⟨c₁, c₂, c₃, ?_, ?_, ?_, hcs, hzeq⟩
    · rcases eq_or_lt_of_le hc₁ with rfl | hpos
      · exfalso
        apply hz_nedge
        left; right
        exact ⟨c₂, c₃, hc₂, hc₃, by linarith, by simp [hzeq]⟩
      · exact hpos
    · rcases eq_or_lt_of_le hc₂ with rfl | hpos
      · exfalso
        apply hz_nedge
        right
        refine ⟨c₃, c₁, hc₃, hc₁, by linarith, ?_⟩
        rw [hzeq, zero_smul, add_zero, add_comm]
      · exact hpos
    · rcases eq_or_lt_of_le hc₃ with rfl | hpos
      · exfalso
        apply hz_nedge
        left; left
        refine ⟨c₁, c₂, hc₁, hc₂, by linarith, ?_⟩
        rw [hzeq, zero_smul, add_zero]
      · exact hpos

  have hVertInFinset : ∀ (L : List (R3 × R3 × R3)) (d : R3 × R3 × R3) (v : R3),
      d ∈ L → v ∈ surfTriVerts d → v ∈ surfVertFinset L := by
    intro L d v hd hv
    dsimp only [surfVertFinset]
    rw [@List.mem_toFinset R3 (Classical.decEq R3), List.mem_flatMap]
    refine ⟨d, hd, ?_⟩
    simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> simp [surfTriVertList]

  have hBaryPerturbBound : ∀ (α₀ L_sgn s_c gap r w₁ d_perp C_b : ℝ),
      0 < α₀ → α₀ < 1 → L_sgn ≠ 0 → 0 < gap → 0 < C_b → 0 < r →
      r ≤ min α₀ (1 - α₀) / (2 * C_b) →
      (1 + |s_c| / gap) / |L_sgn| + 1 / gap ≤ C_b →
      |w₁| ≤ 1 → 0 ≤ d_perp → d_perp ≤ r →
      let μ₃ := d_perp / gap
      let Q := (w₁ * r - μ₃ * s_c) / L_sgn
      0 ≤ (1 - α₀) - μ₃ - Q ∧ 0 ≤ α₀ + Q ∧ 0 ≤ μ₃ := by
    intro α₀ L_sgn s_c gap r w₁ d_perp C_b hα0 hα1 hLne hgap hCb hr hr_le hC_sub hw1 hd0 hdr
    dsimp only
    let μ₃ : ℝ := d_perp / gap
    let Q : ℝ := (w₁ * r - μ₃ * s_c) / L_sgn
    have hLabs : 0 < |L_sgn| := abs_pos.mpr hLne
    have hμ₃_nn : 0 ≤ μ₃ := div_nonneg hd0 (le_of_lt hgap)
    have hμ₃_le : μ₃ ≤ r * (1 / gap) := by
      dsimp only [μ₃]
      calc d_perp / gap ≤ r / gap := div_le_div_of_nonneg_right hdr (le_of_lt hgap)
        _ = r * (1 / gap) := by ring
    have hw1r : |w₁ * r| ≤ r := by
      rw [abs_mul, abs_of_pos hr]
      nlinarith
    have hnum_le : |w₁ * r - μ₃ * s_c| ≤ r * (1 + |s_c| / gap) := by
      have h1 : |w₁ * r - μ₃ * s_c| ≤ |w₁ * r| + |μ₃ * s_c| := by
        simpa [sub_eq_add_neg] using abs_add_le (w₁ * r) (-(μ₃ * s_c))
      rw [abs_mul μ₃ s_c, abs_of_nonneg hμ₃_nn] at h1
      have h2 : μ₃ * |s_c| ≤ (r * (1 / gap)) * |s_c| :=
        mul_le_mul_of_nonneg_right hμ₃_le (abs_nonneg s_c)
      have h3 : (r * (1 / gap)) * |s_c| = r * (|s_c| / gap) := by ring
      linarith
    have hQ_abs : |Q| ≤ r * ((1 + |s_c| / gap) / |L_sgn|) := by
      dsimp only [Q]
      rw [abs_div]
      calc |w₁ * r - μ₃ * s_c| / |L_sgn|
          ≤ (r * (1 + |s_c| / gap)) / |L_sgn| :=
            div_le_div_of_nonneg_right hnum_le (le_of_lt hLabs)
        _ = r * ((1 + |s_c| / gap) / |L_sgn|) := by ring
    have hSum_le1 : μ₃ + |Q| ≤ r * C_b := by
      have h1 : μ₃ + |Q| ≤ r * ((1 + |s_c| / gap) / |L_sgn| + 1 / gap) := by linarith
      have h2 : r * ((1 + |s_c| / gap) / |L_sgn| + 1 / gap) ≤ r * C_b :=
        mul_le_mul_of_nonneg_left hC_sub (le_of_lt hr)
      exact le_trans h1 h2
    have hrcb : r * C_b ≤ min α₀ (1 - α₀) / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hr_le (le_of_lt hCb)
      have hsimp : (min α₀ (1 - α₀) / (2 * C_b)) * C_b = min α₀ (1 - α₀) / 2 := by
        field_simp [ne_of_gt hCb]
      linarith
    have hmin1 : min α₀ (1 - α₀) ≤ α₀ := min_le_left _ _
    have hmin2 : min α₀ (1 - α₀) ≤ 1 - α₀ := min_le_right _ _
    have hQ_lo : -|Q| ≤ Q := neg_abs_le Q
    have hQ_hi : Q ≤ |Q| := le_abs_self Q
    exact ⟨by linarith, by linarith, hμ₃_nn⟩

  
  let s : Fin 3 → ℝ := fun i => if 0 ≤ x₀ i then 1 else -1
  have hs_pm : ∀ i : Fin 3, s i = 1 ∨ s i = -1 := by
    intro i; dsimp only [s]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hs_sq : ∀ i : Fin 3, s i * s i = 1 := by
    intro i; rcases hs_pm i with h | h <;> rw [h] <;> norm_num
  have hs_abs : ∀ i : Fin 3, |s i| = 1 := by
    intro i; rcases hs_pm i with h | h <;> rw [h] <;> norm_num
  have hs_val : ∀ i : Fin 3, s i * x₀ i = |x₀ i| := by
    intro i
    dsimp only [s]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

  let a_abs : Fin 3 → ℝ := fun i => |x₀ i|
  have hSortExists : ∃ π : Equiv.Perm (Fin 3),
      a_abs (π 0) ≤ a_abs (π 1) ∧ a_abs (π 1) ≤ a_abs (π 2) := by
    rcases le_total (a_abs 0) (a_abs 1) with h01 | h10
    · rcases le_total (a_abs 1) (a_abs 2) with h12 | h21
      · exact ⟨Equiv.refl (Fin 3), h01, h12⟩
      · rcases le_total (a_abs 0) (a_abs 2) with h02 | h20
        · refine ⟨Equiv.swap (1 : Fin 3) 2, ?_, ?_⟩
          · have p0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
            have p1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
            rw [p0, p1]; exact h02
          · have p1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
            have p2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
            rw [p1, p2]; exact h21
        · let π₀ := (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2)
          have p0 : π₀ 0 = 2 := by decide
          have p1 : π₀ 1 = 0 := by decide
          have p2 : π₀ 2 = 1 := by decide
          exact ⟨π₀, by rw [p0, p1]; exact h20, by rw [p1, p2]; exact h01⟩
    · rcases le_total (a_abs 0) (a_abs 2) with h02 | h20
      · refine ⟨Equiv.swap (0 : Fin 3) 1, ?_, ?_⟩
        · have p0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
          have p1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
          rw [p0, p1]; exact h10
        · have p1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
          have p2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
          rw [p1, p2]; exact h02
      · rcases le_total (a_abs 1) (a_abs 2) with h12 | h21
        · let π₀ := (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)
          have p0 : π₀ 0 = 1 := by decide
          have p1 : π₀ 1 = 2 := by decide
          have p2 : π₀ 2 = 0 := by decide
          exact ⟨π₀, by rw [p0, p1]; exact h12, by rw [p1, p2]; exact h20⟩
        · refine ⟨Equiv.swap (0 : Fin 3) 2, ?_, ?_⟩
          · have p0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
            have p1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
            rw [p0, p1]; exact h21
          · have p1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
            have p2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
            rw [p1, p2]; exact h10
  obtain ⟨π, hπ01, hπ12⟩ := hSortExists

  let Φ : R3 →ₗ[ℝ] R3 := {
    toFun := fun x => WithLp.toLp 2 (fun i : Fin 3 => s (π i) * x (π i))
    map_add' := fun x y => by
      ext i
      change s (π i) * (x (π i) + y (π i)) = s (π i) * x (π i) + s (π i) * y (π i)
      ring
    map_smul' := fun c x => by
      ext i
      change s (π i) * (c * x (π i)) = c * (s (π i) * x (π i))
      ring
  }
  let Φ_inv : R3 →ₗ[ℝ] R3 := {
    toFun := fun y => WithLp.toLp 2 (fun j : Fin 3 => s j * y (π.symm j))
    map_add' := fun x y => by
      ext j
      change s j * (x (π.symm j) + y (π.symm j)) = s j * x (π.symm j) + s j * y (π.symm j)
      ring
    map_smul' := fun c x => by
      ext j
      change s j * (c * x (π.symm j)) = c * (s j * x (π.symm j))
      ring
  }
  have hΦ_app : ∀ (x : R3) (i : Fin 3), (Φ x) i = s (π i) * x (π i) := fun _ _ => rfl
  have hΦinv_app : ∀ (y : R3) (j : Fin 3), (Φ_inv y) j = s j * y (π.symm j) := fun _ _ => rfl
  have hLeft : ∀ x : R3, Φ_inv (Φ x) = x := by
    intro x; ext j
    change s j * (s (π (π.symm j)) * x (π (π.symm j))) = x j
    rw [π.apply_symm_apply, ← mul_assoc, hs_sq j, one_mul]
  have hRight : ∀ y : R3, Φ (Φ_inv y) = y := by
    intro y; ext i
    change s (π i) * (s (π i) * y (π.symm (π i))) = y i
    rw [π.symm_apply_apply, ← mul_assoc, hs_sq (π i), one_mul]
  have hInjΦ : Function.Injective Φ := Function.LeftInverse.injective hLeft
  have hInjΦinv : Function.Injective Φ_inv := Function.LeftInverse.injective hRight
  have hNormΦ : ∀ z : R3, ‖Φ z‖ = ‖z‖ := by
    intro z
    have h1 : ‖Φ z‖ ^ 2 = ∑ i : Fin 3, ‖(Φ z).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (Φ z)
    have h2 : ‖z‖ ^ 2 = ∑ j : Fin 3, ‖z.ofLp j‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) z
    have hterm : ∀ i : Fin 3, ‖(Φ z).ofLp i‖ ^ 2 = ‖z.ofLp (π i)‖ ^ 2 := by
      intro i
      simp only [Real.norm_eq_abs]
      change |s (π i) * z (π i)| ^ 2 = |z (π i)| ^ 2
      rw [abs_mul, hs_abs (π i), one_mul]
    have hsum : (∑ i : Fin 3, ‖(Φ z).ofLp i‖ ^ 2) = ∑ j : Fin 3, ‖z.ofLp j‖ ^ 2 := by
      calc (∑ i : Fin 3, ‖(Φ z).ofLp i‖ ^ 2)
          = ∑ i : Fin 3, ‖z.ofLp (π i)‖ ^ 2 := Finset.sum_congr rfl fun i _ => hterm i
        _ = ∑ j : Fin 3, ‖z.ofLp j‖ ^ 2 := Equiv.sum_comp π (fun j : Fin 3 => ‖z.ofLp j‖ ^ 2)
    have hsq : ‖Φ z‖ ^ 2 = ‖z‖ ^ 2 := by rw [h1, hsum, ← h2]
    have hnn1 : 0 ≤ ‖Φ z‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖z‖ := norm_nonneg _
    nlinarith

  have hClosedΦ : ∀ z : R3, z ∈ closedCube3 1 → Φ z ∈ closedCube3 1 := by
    intro z hz i
    rw [hΦ_app, abs_mul, hs_abs (π i), one_mul]
    exact hz (π i)
  have hClosedΦinv : ∀ y : R3, y ∈ closedCube3 1 → Φ_inv y ∈ closedCube3 1 := by
    intro y hy j
    rw [hΦinv_app, abs_mul, hs_abs j, one_mul]
    exact hy (π.symm j)
  have hOpenΦ : ∀ z : R3, z ∈ openCube3 1 → Φ z ∈ openCube3 1 := by
    intro z hz i
    rw [hΦ_app, abs_mul, hs_abs (π i), one_mul]
    exact hz (π i)
  have hOpenΦinv : ∀ y : R3, y ∈ openCube3 1 → Φ_inv y ∈ openCube3 1 := by
    intro y hy j
    rw [hΦinv_app, abs_mul, hs_abs j, one_mul]
    exact hy (π.symm j)
  have hBdryΦ : ∀ z : R3, z ∈ plCubeBdry 1 → Φ z ∈ plCubeBdry 1 := by
    rintro z ⟨hc, hno⟩
    exact ⟨hClosedΦ z hc, fun ho => hno (hLeft z ▸ hOpenΦinv (Φ z) ho)⟩
  have hBdryΦinv : ∀ y : R3, y ∈ plCubeBdry 1 → Φ_inv y ∈ plCubeBdry 1 := by
    rintro y ⟨hc, hno⟩
    exact ⟨hClosedΦinv y hc, fun ho => hno (hRight y ▸ hOpenΦ (Φ_inv y) ho)⟩

  let p₀ : R3 := Φ x₀
  have hp₀_bdry : p₀ ∈ plCubeBdry 1 := hBdryΦ x₀ hx₀
  have hp₀_eq : ∀ i : Fin 3, p₀ i = a_abs (π i) := by
    intro i
    change s (π i) * x₀ (π i) = |x₀ (π i)|
    exact hs_val (π i)
  have hp₀_nn : ∀ i : Fin 3, 0 ≤ p₀ i := by
    intro i; rw [hp₀_eq i]; exact abs_nonneg _
  have hp₀_01 : p₀ 0 ≤ p₀ 1 := by rw [hp₀_eq 0, hp₀_eq 1]; exact hπ01
  have hp₀_12 : p₀ 1 ≤ p₀ 2 := by rw [hp₀_eq 1, hp₀_eq 2]; exact hπ12
  have hp₀_2_eq : p₀ 2 = 1 := by
    have hle1 : p₀ 2 ≤ 1 := le_trans (le_abs_self _) (hp₀_bdry.1 2)
    rcases lt_or_eq_of_le hle1 with hlt | heq
    · exfalso
      apply hp₀_bdry.2
      intro i
      rw [abs_of_nonneg (hp₀_nn i)]
      fin_cases i
      · change p₀ 0 < 1; linarith
      · change p₀ 1 < 1; linarith
      · change p₀ 2 < 1; exact hlt
    · exact heq

  let mapTri : R3 × R3 × R3 → R3 × R3 × R3 := fun d => (Φ d.1, Φ d.2.1, Φ d.2.2)
  let domTris' : List (R3 × R3 × R3) := domTris.map mapTri
  have hMapVerts : ∀ d : R3 × R3 × R3, surfTriVerts (mapTri d) = Φ '' surfTriVerts d := by
    intro ⟨q₁, q₂, q₃⟩
    ext y
    simp only [surfTriVerts, mapTri, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨q₁, Or.inl rfl, rfl⟩
      · exact ⟨q₂, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨q₃, Or.inr (Or.inr rfl), rfl⟩
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hMapHull : ∀ d : R3 × R3 × R3, surfTriHull (mapTri d) = Φ '' surfTriHull d := by
    intro d
    dsimp only [surfTriHull]
    rw [hMapVerts d, ← Φ.image_convexHull]
  have hMapSeg : ∀ u v : R3, segment ℝ (Φ u) (Φ v) = Φ '' segment ℝ u v := by
    intro u v
    rw [← convexHull_pair (𝕜 := ℝ) (Φ u) (Φ v), ← convexHull_pair (𝕜 := ℝ) u v,
      Φ.image_convexHull, Set.image_pair]
  have hMapEdges : ∀ d : R3 × R3 × R3, surfTriEdges (mapTri d) = Φ '' surfTriEdges d := by
    intro ⟨q₁, q₂, q₃⟩
    dsimp only [surfTriEdges, mapTri]
    rw [hMapSeg, hMapSeg, hMapSeg, ← Set.image_union, ← Set.image_union]
  have hMapOpen : ∀ d : R3 × R3 × R3, surfTriOpen (mapTri d) = Φ '' surfTriOpen d := by
    intro d
    dsimp only [surfTriOpen]
    rw [hMapHull d, hMapEdges d, ← Set.image_sdiff hInjΦ]

  have hConfDom' : IsConformingTriList domTris' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hnil
      dsimp only [domTris'] at hnil
      cases h : domTris with
      | nil => exact hConfDom.1 h
      | cons hd tl =>
        rw [h] at hnil
        cases hnil
    · intro d' hd' hcol'
      rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
      apply hConfDom.2.1 d hd
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol' ⊢
      rcases hcol' with ⟨p_b, v_dir, hline⟩
      refine ⟨Φ_inv p_b, Φ_inv v_dir, ?_⟩
      intro u hu
      have hΦu : Φ u ∈ surfTriVerts (mapTri d) := by
        rw [hMapVerts d]; exact Set.mem_image_of_mem _ hu
      obtain ⟨t_r, ht_r⟩ := hline (Φ u) hΦu
      refine ⟨t_r, ?_⟩
      rw [vadd_eq_add] at ht_r ⊢
      calc u = Φ_inv (Φ u) := (hLeft u).symm
        _ = Φ_inv (t_r • v_dir + p_b) := by rw [ht_r]
        _ = t_r • Φ_inv v_dir + Φ_inv p_b := by rw [map_add, map_smul]
    · dsimp only [domTris']
      rw [List.pairwise_map]
      refine hConfDom.2.2.1.imp ?_
      intro d₁ d₂ hdisj
      rw [hMapOpen d₁, hMapOpen d₂]
      exact (Set.disjoint_image_iff hInjΦ).mpr hdisj
    · intro d'₁ hd'₁ d'₂ hd'₂
      rcases List.mem_map.mp hd'₁ with ⟨d₁, hd₁, rfl⟩
      rcases List.mem_map.mp hd'₂ with ⟨d₂, hd₂, rfl⟩
      rw [hMapHull d₁, hMapHull d₂, ← Set.image_inter hInjΦ, hConfDom.2.2.2 d₁ hd₁ d₂ hd₂,
        Φ.image_convexHull, Set.image_inter hInjΦ, ← hMapVerts d₁, ← hMapVerts d₂]

  have hCarrierDom' : surfCarrier domTris' = plCubeBdry 1 := by
    apply Set.Subset.antisymm
    · intro y hy
      simp only [surfCarrier, domTris', Set.mem_iUnion, List.mem_map] at hy
      rcases hy with ⟨_, ⟨d, hd, rfl⟩, hy_hull⟩
      rw [hMapHull d] at hy_hull
      rcases hy_hull with ⟨x, hx_hull, rfl⟩
      have hx_car : x ∈ surfCarrier domTris := Set.mem_biUnion hd hx_hull
      rw [hCarrierDom] at hx_car
      exact hBdryΦ x hx_car
    · intro y hy
      have hx_bdry : Φ_inv y ∈ plCubeBdry 1 := hBdryΦinv y hy
      rw [← hCarrierDom] at hx_bdry
      simp only [surfCarrier, Set.mem_iUnion] at hx_bdry
      rcases hx_bdry with ⟨d, hd, hx_hull⟩
      simp only [surfCarrier, domTris', Set.mem_iUnion]
      refine ⟨mapTri d, List.mem_map_of_mem hd, ?_⟩
      rw [hMapHull d]
      exact ⟨Φ_inv y, hx_hull, hRight y⟩

  have hNotVert' : p₀ ∉ surfVertFinset domTris' := by
    intro hmem
    apply hNotVert
    dsimp only [surfVertFinset] at hmem ⊢
    rw [@List.mem_toFinset R3 (Classical.decEq R3), List.mem_flatMap] at hmem ⊢
    rcases hmem with ⟨d', hd', hp_list⟩
    rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
    refine ⟨d, hd, ?_⟩
    simp only [surfTriVertList, mapTri, List.mem_cons, List.not_mem_nil, or_false] at hp_list ⊢
    rcases hp_list with h1 | h2 | h3
    · exact Or.inl (hInjΦ h1)
    · exact Or.inr (Or.inl (hInjΦ h2))
    · exact Or.inr (Or.inr (hInjΦ h3))

  have hPullback :
      (∃ (d'_pos d'_neg : R3 × R3 × R3) (v'₁ v'₂_pos v'₂_neg : R3)
        (ψ' : ℝ × ℝ → R3) (δ : ℝ),
        0 < δ ∧
        d'_pos ∈ domTris' ∧
        d'_neg ∈ domTris' ∧
        Set.InjOn ψ' (closedSquare2 1) ∧
        (∀ w : ℝ × ℝ, |w.1| ≤ 1 → 0 ≤ w.2 → w.2 ≤ 1 →
          ψ' w = p₀ + w.1 • v'₁ + w.2 • v'₂_pos ∧ ψ' w ∈ surfTriHull d'_pos) ∧
        (∀ w : ℝ × ℝ, |w.1| ≤ 1 → -1 ≤ w.2 → w.2 ≤ 0 →
          ψ' w = p₀ + w.1 • v'₁ + w.2 • v'₂_neg ∧ ψ' w ∈ surfTriHull d'_neg) ∧
        (∀ y ∈ plCubeBdry 1, ‖y - p₀‖ < δ →
          ∃ w : ℝ × ℝ, |w.1| < 1 ∧ |w.2| < 1 ∧ ψ' w = y)) →
      ∃ (d_pos d_neg : R3 × R3 × R3) (v₁ v₂_pos v₂_neg : R3)
        (ψ : ℝ × ℝ → R3) (δ : ℝ),
        0 < δ ∧
        d_pos ∈ domTris ∧
        d_neg ∈ domTris ∧
        Set.InjOn ψ (closedSquare2 1) ∧
        (∀ w : ℝ × ℝ, |w.1| ≤ 1 → 0 ≤ w.2 → w.2 ≤ 1 →
          ψ w = x₀ + w.1 • v₁ + w.2 • v₂_pos ∧ ψ w ∈ surfTriHull d_pos) ∧
        (∀ w : ℝ × ℝ, |w.1| ≤ 1 → -1 ≤ w.2 → w.2 ≤ 0 →
          ψ w = x₀ + w.1 • v₁ + w.2 • v₂_neg ∧ ψ w ∈ surfTriHull d_neg) ∧
        (∀ y ∈ plCubeBdry 1, ‖y - x₀‖ < δ →
          ∃ w : ℝ × ℝ, |w.1| < 1 ∧ |w.2| < 1 ∧ ψ w = y) := by
    rintro ⟨d'_pos, d'_neg, v'₁, v'₂_pos, v'₂_neg, ψ', δ,
      hδ, hd'_pos, hd'_neg, hInjΨ', hΨ'_pos, hΨ'_neg, hΨ'_surj⟩
    rcases List.mem_map.mp hd'_pos with ⟨d_pos, hd_pos, rfl⟩
    rcases List.mem_map.mp hd'_neg with ⟨d_neg, hd_neg, rfl⟩
    refine ⟨d_pos, d_neg, Φ_inv v'₁, Φ_inv v'₂_pos, Φ_inv v'₂_neg,
      fun w => Φ_inv (ψ' w), δ, hδ, hd_pos, hd_neg, ?_, ?_, ?_, ?_⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      exact hInjΨ' hw₁ hw₂ (hInjΦinv heq)
    · intro w hw1 hw2a hw2b
      obtain ⟨hform, hmem⟩ := hΨ'_pos w hw1 hw2a hw2b
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [hform, map_add, map_add, map_smul, map_smul]
        dsimp only [p₀]
        rw [hLeft x₀]
      · rw [hMapHull d_pos] at hmem
        rcases hmem with ⟨z, hz, hzeq⟩
        dsimp only
        rw [← hzeq, hLeft z]
        exact hz
    · intro w hw1 hw2a hw2b
      obtain ⟨hform, hmem⟩ := hΨ'_neg w hw1 hw2a hw2b
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [hform, map_add, map_add, map_smul, map_smul]
        dsimp only [p₀]
        rw [hLeft x₀]
      · rw [hMapHull d_neg] at hmem
        rcases hmem with ⟨z, hz, hzeq⟩
        dsimp only
        rw [← hzeq, hLeft z]
        exact hz
    · intro y hy hdist
      have hy' : Φ y ∈ plCubeBdry 1 := hBdryΦ y hy
      have hdist' : ‖Φ y - p₀‖ < δ := by
        dsimp only [p₀]
        rw [← map_sub, hNormΦ]
        exact hdist
      obtain ⟨w, hw1, hw2, hψ'w⟩ := hΨ'_surj (Φ y) hy' hdist'
      refine ⟨w, hw1, hw2, ?_⟩
      dsimp only
      rw [hψ'w, hLeft y]

  apply hPullback

  
  have hp₀_car' : p₀ ∈ surfCarrier domTris' := by rw [hCarrierDom']; exact hp₀_bdry
  simp only [surfCarrier, Set.mem_iUnion] at hp₀_car'
  obtain ⟨d₁, hd₁, hp₀_d₁⟩ := hp₀_car'

  have hFaces' : ∀ d ∈ domTris', ∃ k : Fin 3, ∃ σ : ℝ,
      (σ = 1 ∨ σ = -1) ∧ ∀ v ∈ surfTriVerts d, v ∈ closedCube3 1 ∧ v k = σ := by
    rintro ⟨q₁, q₂, q₃⟩ hd
    have hv_cube : ∀ v ∈ surfTriVerts (q₁, q₂, q₃), v ∈ closedCube3 1 := by
      intro v hv
      have hmem : v ∈ surfCarrier domTris' :=
        Set.mem_biUnion hd (subset_convexHull ℝ _ hv)
      rw [hCarrierDom'] at hmem
      exact hmem.1
    let b_d : R3 := (1 / 3 : ℝ) • q₁ + (1 / 3 : ℝ) • q₂ + (1 / 3 : ℝ) • q₃
    have hb_hull : b_d ∈ surfTriHull (q₁, q₂, q₃) :=
      (hHull3_iff q₁ q₂ q₃ b_d).mpr ⟨1 / 3, 1 / 3, 1 / 3,
        by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
    have hb_bdry : b_d ∈ plCubeBdry 1 := by
      rw [← hCarrierDom']
      exact Set.mem_biUnion hd hb_hull
    have hnotopen : ∃ k : Fin 3, 1 ≤ |b_d k| := by
      by_contra hall
      apply hb_bdry.2
      intro i
      exact lt_of_not_ge fun hge => hall ⟨i, hge⟩
    obtain ⟨k, hk_ge⟩ := hnotopen
    have hk_abs : |b_d k| = 1 := le_antisymm (hb_bdry.1 k) hk_ge
    let σ : ℝ := b_d k
    have hσ_pm : σ = 1 ∨ σ = -1 := eq_or_eq_neg_of_abs_eq hk_abs
    have hbk_expand : b_d k = (1 / 3 : ℝ) * q₁ k + (1 / 3 : ℝ) * q₂ k + (1 / 3 : ℝ) * q₃ k := rfl
    have hq1_c := hv_cube q₁ (by simp [surfTriVerts])
    have hq2_c := hv_cube q₂ (by simp [surfTriVerts])
    have hq3_c := hv_cube q₃ (by simp [surfTriVerts])
    rcases abs_le.mp (hq1_c k) with ⟨hq1_lo, hq1_hi⟩
    rcases abs_le.mp (hq2_c k) with ⟨hq2_lo, hq2_hi⟩
    rcases abs_le.mp (hq3_c k) with ⟨hq3_lo, hq3_hi⟩
    refine ⟨k, σ, hσ_pm, ?_⟩
    intro v hv
    refine ⟨hv_cube v hv, ?_⟩
    simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hσ_pm with hpos | hneg
    · have hsum : (1 / 3 : ℝ) * q₁ k + (1 / 3 : ℝ) * q₂ k + (1 / 3 : ℝ) * q₃ k = 1 :=
        hbk_expand.symm.trans hpos
      rw [hpos]
      rcases hv with rfl | rfl | rfl <;> linarith
    · have hsum : (1 / 3 : ℝ) * q₁ k + (1 / 3 : ℝ) * q₂ k + (1 / 3 : ℝ) * q₃ k = -1 :=
        hbk_expand.symm.trans hneg
      rw [hneg]
      rcases hv with rfl | rfl | rfl <;> linarith

  have hClosedUnion : ∀ L : List (R3 × R3 × R3), IsClosed (⋃ d ∈ L, surfTriHull d) := by
    intro L
    induction L with
    | nil => simp
    | cons d ds ih =>
      have hEq : (⋃ x ∈ d :: ds, surfTriHull x) = surfTriHull d ∪ (⋃ x ∈ ds, surfTriHull x) := by
        ext z; simp
      rw [hEq]
      have hFin : (surfTriVerts d).Finite :=
        ((Set.finite_singleton d.2.2).insert d.2.1).insert d.1
      exact ((Set.Finite.isCompact_convexHull ℝ hFin).isClosed).union ih

  let L_miss : List (R3 × R3 × R3) :=
    domTris'.filter (fun d => @decide (p₀ ∉ surfTriHull d) (Classical.propDecidable _))
  let C_miss : Set R3 := ⋃ d ∈ L_miss, surfTriHull d
  have hp₀_not_miss : p₀ ∉ C_miss := by
    simp only [C_miss, L_miss, Set.mem_iUnion, List.mem_filter]
    rintro ⟨d, ⟨_, hdec⟩, hp_hull⟩
    exact (@of_decide_eq_true (p₀ ∉ surfTriHull d) (Classical.propDecidable _) hdec) hp_hull
  have hOpenComplMiss : IsOpen (C_missᶜ) := isOpen_compl_iff.mpr (hClosedUnion L_miss)
  obtain ⟨δ_far, hδ_far, hBallMiss⟩ := Metric.isOpen_iff.mp hOpenComplMiss p₀ hp₀_not_miss
  have hActiveBall : ∀ y ∈ plCubeBdry 1, ‖y - p₀‖ < δ_far →
      ∃ d ∈ domTris', p₀ ∈ surfTriHull d ∧ y ∈ surfTriHull d := by
    intro y hy hdist
    have hy_car : y ∈ surfCarrier domTris' := by rwa [hCarrierDom']
    simp only [surfCarrier, Set.mem_iUnion] at hy_car
    rcases hy_car with ⟨d, hd, hy_hull⟩
    refine ⟨d, hd, ?_, hy_hull⟩
    by_contra hp_notin
    have hy_not_miss : y ∉ C_miss := by
      apply hBallMiss
      rwa [Metric.mem_ball, dist_eq_norm]
    apply hy_not_miss
    simp only [C_miss, L_miss, Set.mem_iUnion, List.mem_filter]
    exact ⟨d, ⟨hd, @decide_eq_true _ (Classical.propDecidable _) hp_notin⟩, hy_hull⟩

  have hp₀_0_lt : p₀ 0 < 1 := by
    have hle1 : p₀ 0 ≤ 1 := by linarith [hp₀_01, hp₀_12, hp₀_2_eq]
    rcases lt_or_eq_of_le hle1 with hlt | heq0
    · exact hlt
    · exfalso
      have hp1 : p₀ 1 = 1 := by linarith [hp₀_01, hp₀_12, hp₀_2_eq]
      rcases d₁ with ⟨q₁, q₂, q₃⟩
      obtain ⟨_, _, _, hFV₁⟩ := hFaces' (q₁, q₂, q₃) hd₁
      have hq1_c := (hFV₁ q₁ (by simp [surfTriVerts])).1
      have hq2_c := (hFV₁ q₂ (by simp [surfTriVerts])).1
      have hq3_c := (hFV₁ q₃ (by simp [surfTriVerts])).1
      obtain ⟨μ₁, μ₂, μ₃, hμ₁, hμ₂, hμ₃, hμs, hp_comb⟩ :=
        (hHull3_iff q₁ q₂ q₃ p₀).mp hp₀_d₁
      have hVertexEq : ∀ (v : R3) (μ : ℝ),
          v ∈ closedCube3 1 → (∀ i : Fin 3, μ * (1 - v i) ≤ 0) → 0 < μ → v = p₀ := by
        intro v μ hv_c hle hpos
        ext i
        have hvi_le : v i ≤ 1 := (abs_le.mp (hv_c i)).2
        have hle_i := hle i
        have hge1 : 1 ≤ v i := by nlinarith
        have hvi : v i = 1 := le_antisymm hvi_le hge1
        fin_cases i
        · change v 0 = p₀ 0; rw [heq0]; exact hvi
        · change v 1 = p₀ 1; rw [hp1]; exact hvi
        · change v 2 = p₀ 2; rw [hp₀_2_eq]; exact hvi
      have hGapZero : ∀ i : Fin 3,
          μ₁ * (1 - q₁ i) + μ₂ * (1 - q₂ i) + μ₃ * (1 - q₃ i) = 0 := by
        intro i
        have hp_i : p₀ i = μ₁ * q₁ i + μ₂ * q₂ i + μ₃ * q₃ i := by
          rw [hp_comb]; rfl
        have hp_val : p₀ i = 1 := by
          fin_cases i
          · exact heq0
          · exact hp1
          · exact hp₀_2_eq
        linarith
      have h1_nn : ∀ i : Fin 3, 0 ≤ 1 - q₁ i := fun i => by linarith [(abs_le.mp (hq1_c i)).2]
      have h2_nn : ∀ i : Fin 3, 0 ≤ 1 - q₂ i := fun i => by linarith [(abs_le.mp (hq2_c i)).2]
      have h3_nn : ∀ i : Fin 3, 0 ≤ 1 - q₃ i := fun i => by linarith [(abs_le.mp (hq3_c i)).2]
      have hpos_or : 0 < μ₁ ∨ 0 < μ₂ ∨ 0 < μ₃ := by
        rcases eq_or_lt_of_le hμ₁ with rfl | hm1
        · rcases eq_or_lt_of_le hμ₂ with rfl | hm2
          · exact Or.inr (Or.inr (by linarith))
          · exact Or.inr (Or.inl hm2)
        · exact Or.inl hm1
      rcases hpos_or with hm1 | hm2 | hm3
      · have hq1_eq : q₁ = p₀ := hVertexEq q₁ μ₁ hq1_c
          (fun i => by nlinarith [hGapZero i, h2_nn i, h3_nn i]) hm1
        exact hNotVert' (hq1_eq ▸ hVertInFinset domTris' (q₁, q₂, q₃) q₁ hd₁ (by simp [surfTriVerts]))
      · have hq2_eq : q₂ = p₀ := hVertexEq q₂ μ₂ hq2_c
          (fun i => by nlinarith [hGapZero i, h1_nn i, h3_nn i]) hm2
        exact hNotVert' (hq2_eq ▸ hVertInFinset domTris' (q₁, q₂, q₃) q₂ hd₁ (by simp [surfTriVerts]))
      · have hq3_eq : q₃ = p₀ := hVertexEq q₃ μ₃ hq3_c
          (fun i => by nlinarith [hGapZero i, h1_nn i, h2_nn i]) hm3
        exact hNotVert' (hq3_eq ▸ hVertInFinset domTris' (q₁, q₂, q₃) q₃ hd₁ (by simp [surfTriVerts]))

  have hp₀_abs0 : |p₀ 0| < 1 := by
    rw [abs_of_nonneg (hp₀_nn 0)]
    exact hp₀_0_lt

  
  have hOpenEdgeStar :
      (∀ d ∈ domTris', p₀ ∈ surfTriHull d → p₀ ∉ surfTriOpen d) →
      ∃ (u₀ w₀ : R3) (α₀ : ℝ),
        u₀ ∈ surfTriVerts d₁ ∧
        w₀ ∈ surfTriVerts d₁ ∧
        u₀ ≠ w₀ ∧
        0 < α₀ ∧ α₀ < 1 ∧
        p₀ = (1 - α₀) • u₀ + α₀ • w₀ ∧
        (∀ d ∈ domTris', p₀ ∈ surfTriHull d →
          ∃ c_d ∈ surfTriVerts d, surfTriVerts d = {u₀, w₀, c_d}) := by
    intro hNoOpen
    have hp₀_edge1 : p₀ ∈ surfTriEdges d₁ := by
      by_contra hnedge
      exact hNoOpen d₁ hd₁ hp₀_d₁ ⟨hp₀_d₁, hnedge⟩
    have hPickEdge : ∃ u₀ w₀ q₃ : R3,
        surfTriVerts d₁ = {u₀, w₀, q₃} ∧ p₀ ∈ segment ℝ u₀ w₀ := by
      rcases d₁ with ⟨q₁, q₂, q₃⟩
      rcases hp₀_edge1 with (h12 | h23) | h31
      · exact ⟨q₁, q₂, q₃, rfl, h12⟩
      · refine ⟨q₂, q₃, q₁, ?_, h23⟩
        ext z; simp [surfTriVerts, or_comm, or_left_comm]
      · refine ⟨q₃, q₁, q₂, ?_, h31⟩
        ext z; simp [surfTriVerts, or_comm, or_left_comm]
    obtain ⟨u₀, w₀, q₃, hVerts1, hp_seg⟩ := hPickEdge
    have hu₀_v1 : u₀ ∈ surfTriVerts d₁ := by rw [hVerts1]; simp
    have hw₀_v1 : w₀ ∈ surfTriVerts d₁ := by rw [hVerts1]; simp
    have hp_ne_u₀ : p₀ ≠ u₀ := fun h => hNotVert' (h ▸ hVertInFinset domTris' d₁ u₀ hd₁ hu₀_v1)
    have hp_ne_w₀ : p₀ ≠ w₀ := fun h => hNotVert' (h ▸ hVertInFinset domTris' d₁ w₀ hd₁ hw₀_v1)
    rcases hp_seg with ⟨a_s, b_s, ha_nn, hb_nn, hab_sum, hab_eq⟩
    have ha_pos : 0 < a_s := by
      rcases eq_or_lt_of_le ha_nn with rfl | hpos
      · exfalso
        have hb1 : b_s = 1 := by linarith
        rw [zero_smul, hb1, one_smul, zero_add] at hab_eq
        exact hp_ne_w₀ hab_eq.symm
      · exact hpos
    have hb_pos : 0 < b_s := by
      rcases eq_or_lt_of_le hb_nn with rfl | hpos
      · exfalso
        have ha1 : a_s = 1 := by linarith
        rw [ha1, one_smul, zero_smul, add_zero] at hab_eq
        exact hp_ne_u₀ hab_eq.symm
      · exact hpos
    have ha_eq : a_s = 1 - b_s := by linarith
    have hb_lt1 : b_s < 1 := by linarith
    have huw_ne : u₀ ≠ w₀ := by
      intro heq
      rw [heq, ← add_smul, hab_sum, one_smul] at hab_eq
      exact hp_ne_w₀ hab_eq.symm
    have hp_comb : p₀ = (1 - b_s) • u₀ + b_s • w₀ := by
      rw [← ha_eq, hab_eq]
    refine ⟨u₀, w₀, b_s, hu₀_v1, hw₀_v1, huw_ne, hb_pos, hb_lt1, hp_comb, ?_⟩
    intro d hd hp_d
    have hp_inter : p₀ ∈ convexHull ℝ (surfTriVerts d₁ ∩ surfTriVerts d) := by
      rw [← hConfDom'.2.2.2 d₁ hd₁ d hd]
      exact ⟨hp₀_d₁, hp_d⟩
    have hu₀_in_d : u₀ ∈ surfTriVerts d := by
      by_contra hu_not
      have hsub : surfTriVerts d₁ ∩ surfTriVerts d ⊆ ({w₀, q₃} : Set R3) := by
        intro z ⟨hz1, hz2⟩
        rw [hVerts1] at hz1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 ⊢
        rcases hz1 with rfl | hrest
        · exact absurd hz2 hu_not
        · exact hrest
      have hseg_wq : p₀ ∈ segment ℝ w₀ q₃ := by
        rw [← convexHull_pair (𝕜 := ℝ) w₀ q₃]
        exact convexHull_mono hsub hp_inter
      rcases hseg_wq with ⟨γ_s, δ_s, _, _, hγδ, hγδ_eq⟩
      have h1mb_ne : 1 - b_s ≠ 0 := by linarith
      let k_s : ℝ := δ_s / (1 - b_s)
      have hu_line : u₀ = k_s • (q₃ - w₀) + w₀ := by
        have hsmul : (1 - b_s) • u₀ = (1 - b_s) • (k_s • (q₃ - w₀) + w₀) := by
          have hk_mul : (1 - b_s) * k_s = δ_s := mul_div_cancel₀ δ_s h1mb_ne
          have hγ_eq : γ_s = 1 - δ_s := by linarith
          calc (1 - b_s) • u₀ = p₀ - b_s • w₀ := by rw [hp_comb]; abel
            _ = (γ_s • w₀ + δ_s • q₃) - b_s • w₀ := by rw [← hγδ_eq]
            _ = δ_s • (q₃ - w₀) + (1 - b_s) • w₀ := by rw [hγ_eq]; module
            _ = ((1 - b_s) * k_s) • (q₃ - w₀) + (1 - b_s) • w₀ := by rw [hk_mul]
            _ = (1 - b_s) • (k_s • (q₃ - w₀) + w₀) := by module
        exact (smul_right_inj h1mb_ne).mp hsmul
      apply hConfDom'.2.1 d₁ hd₁
      rw [hVerts1, collinear_iff_of_mem (by simp : w₀ ∈ ({u₀, w₀, q₃} : Set R3))]
      refine ⟨q₃ - w₀, ?_⟩
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨k_s, by rw [vadd_eq_add, hu_line]⟩
      · exact ⟨0, by simp [vadd_eq_add]⟩
      · exact ⟨1, by rw [one_smul, vadd_eq_add]; abel⟩
    have hw₀_in_d : w₀ ∈ surfTriVerts d := by
      by_contra hw_not
      have hsub : surfTriVerts d₁ ∩ surfTriVerts d ⊆ ({u₀, q₃} : Set R3) := by
        intro z ⟨hz1, hz2⟩
        rw [hVerts1] at hz1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 ⊢
        rcases hz1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hz2 hw_not
        · exact Or.inr rfl
      have hseg_uq : p₀ ∈ segment ℝ u₀ q₃ := by
        rw [← convexHull_pair (𝕜 := ℝ) u₀ q₃]
        exact convexHull_mono hsub hp_inter
      rcases hseg_uq with ⟨γ_s, δ_s, _, _, hγδ, hγδ_eq⟩
      have hb_ne : b_s ≠ 0 := ne_of_gt hb_pos
      let k_s : ℝ := δ_s / b_s
      have hw_line : w₀ = k_s • (q₃ - u₀) + u₀ := by
        have hsmul : b_s • w₀ = b_s • (k_s • (q₃ - u₀) + u₀) := by
          have hk_mul : b_s * k_s = δ_s := mul_div_cancel₀ δ_s hb_ne
          have hγ_eq : γ_s = 1 - δ_s := by linarith
          calc b_s • w₀ = p₀ - (1 - b_s) • u₀ := by rw [hp_comb]; abel
            _ = (γ_s • u₀ + δ_s • q₃) - (1 - b_s) • u₀ := by rw [← hγδ_eq]
            _ = δ_s • (q₃ - u₀) + b_s • u₀ := by rw [hγ_eq]; module
            _ = (b_s * k_s) • (q₃ - u₀) + b_s • u₀ := by rw [hk_mul]
            _ = b_s • (k_s • (q₃ - u₀) + u₀) := by module
        exact (smul_right_inj hb_ne).mp hsmul
      apply hConfDom'.2.1 d₁ hd₁
      rw [hVerts1, collinear_iff_of_mem (by simp : u₀ ∈ ({u₀, w₀, q₃} : Set R3))]
      refine ⟨q₃ - u₀, ?_⟩
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, by simp [vadd_eq_add]⟩
      · exact ⟨k_s, by rw [vadd_eq_add, hw_line]⟩
      · exact ⟨1, by rw [one_smul, vadd_eq_add]; abel⟩
    rcases d with ⟨t₁, t₂, t₃⟩
    let c_d : R3 :=
      if t₁ ≠ u₀ ∧ t₁ ≠ w₀ then t₁
      else if t₂ ≠ u₀ ∧ t₂ ≠ w₀ then t₂
      else t₃
    have hc_in : c_d ∈ surfTriVerts (t₁, t₂, t₃) := by
      dsimp only [c_d]
      split_ifs <;> simp [surfTriVerts]
    refine ⟨c_d, hc_in, ?_⟩
    apply Set.Subset.antisymm
    · intro z hz
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hu₀_in_d hw₀_in_d
      by_cases h1 : t₁ ≠ u₀ ∧ t₁ ≠ w₀
      · have hcd : c_d = t₁ := ite_eq_left h1
        rw [hcd]
        have hu23 : u₀ = t₂ ∨ u₀ = t₃ := hu₀_in_d.resolve_left h1.1.symm
        have hw23 : w₀ = t₂ ∨ w₀ = t₃ := hw₀_in_d.resolve_left h1.2.symm
        rcases hz with rfl | rfl | rfl
        · simp
        · rcases hu23 with rfl | rfl
          · simp
          · rcases hw23 with rfl | rfl
            · simp
            · exact absurd rfl huw_ne
        · rcases hu23 with rfl | rfl
          · rcases hw23 with rfl | rfl
            · exact absurd rfl huw_ne
            · simp
          · simp
      · have h1_or : t₁ = u₀ ∨ t₁ = w₀ := by
          by_cases h1u : t₁ = u₀
          · exact Or.inl h1u
          · exact Or.inr (Classical.not_not.mp (not_and.mp h1 h1u))
        by_cases h2 : t₂ ≠ u₀ ∧ t₂ ≠ w₀
        · have hcd : c_d = t₂ := (ite_eq_right h1).trans (ite_eq_left h2)
          rw [hcd]
          rcases hz with rfl | rfl | rfl
          · rcases h1_or with rfl | rfl <;> simp
          · simp
          · rcases h1_or with rfl | rfl
            · rcases hw₀_in_d with hwu | hwt2 | rfl
              · exact absurd hwu.symm huw_ne
              · exact absurd hwt2.symm h2.2
              · simp
            · rcases hu₀_in_d with huw | hut2 | rfl
              · exact absurd huw huw_ne
              · exact absurd hut2.symm h2.1
              · simp
        · have h2_or : t₂ = u₀ ∨ t₂ = w₀ := by
            by_cases h2u : t₂ = u₀
            · exact Or.inl h2u
            · exact Or.inr (Classical.not_not.mp (not_and.mp h2 h2u))
          have hcd : c_d = t₃ := (ite_eq_right h1).trans (ite_eq_right h2)
          rw [hcd]
          rcases hz with rfl | rfl | rfl
          · rcases h1_or with rfl | rfl <;> simp
          · rcases h2_or with rfl | rfl <;> simp
          · simp
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact hu₀_in_d
      · exact hw₀_in_d
      · exact hc_in

  
  rcases lt_or_eq_of_le (by linarith [hp₀_12, hp₀_2_eq] : p₀ 1 ≤ 1) with hp₀_1_lt | hp₀_1_eq
  · 
    have hp₀_abs1 : |p₀ 1| < 1 := by
      rw [abs_of_nonneg (hp₀_nn 1)]
      exact hp₀_1_lt
    have hActiveTop : ∀ d ∈ domTris', p₀ ∈ surfTriHull d → ∀ v ∈ surfTriVerts d, v 2 = 1 := by
      intro d hd hp_d
      obtain ⟨k, σ, hσ, hFV⟩ := hFaces' d hd
      obtain ⟨a₁, a₂, a₃, _, _, _, has, hp_comb⟩ := (hHull3_iff d.1 d.2.1 d.2.2 p₀).mp hp_d
      have h1k := (hFV d.1 (by simp [surfTriVerts])).2
      have h2k := (hFV d.2.1 (by simp [surfTriVerts])).2
      have h3k := (hFV d.2.2 (by simp [surfTriVerts])).2
      have hpk : p₀ k = σ := by
        have hco : p₀ k = a₁ * d.1 k + a₂ * d.2.1 k + a₃ * d.2.2 k := by rw [hp_comb]; rfl
        rw [hco, h1k, h2k, h3k]
        calc a₁ * σ + a₂ * σ + a₃ * σ = (a₁ + a₂ + a₃) * σ := by ring
          _ = σ := by rw [has, one_mul]
      have habs_pk : |p₀ k| = 1 := by
        rw [hpk]
        rcases hσ with rfl | rfl <;> norm_num
      have hk2 : k = 2 := by
        fin_cases k
        · exfalso
          change |p₀ 0| = 1 at habs_pk
          linarith [hp₀_abs0, habs_pk]
        · exfalso
          change |p₀ 1| = 1 at habs_pk
          linarith [hp₀_abs1, habs_pk]
        · rfl
      subst hk2
      have hσ1 : σ = 1 := hpk.symm.trans hp₀_2_eq
      intro v hv
      exact (hFV v hv).2.trans hσ1

    by_cases hInt : ∃ d₀ ∈ domTris', p₀ ∈ surfTriOpen d₀
    · 
      obtain ⟨d₀, hd₀, hp₀_open⟩ := hInt
      have hTop₀ : ∀ v ∈ surfTriVerts d₀, v 2 = 1 := hActiveTop d₀ hd₀ hp₀_open.1
      rcases d₀ with ⟨q₁, q₂, q₃⟩
      have hq1_2 : q₁ 2 = 1 := hTop₀ q₁ (by simp [surfTriVerts])
      have hq2_2 : q₂ 2 = 1 := hTop₀ q₂ (by simp [surfTriVerts])
      have hq3_2 : q₃ 2 = 1 := hTop₀ q₃ (by simp [surfTriVerts])
      obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hcs, hp_bary⟩ := hOpenPosBary (q₁, q₂, q₃) p₀ hp₀_open
      let a : R3 := q₂ - q₁
      let b : R3 := q₃ - q₁
      have ha2 : a 2 = 0 := by change q₂ 2 - q₁ 2 = 0; linarith
      have hb2 : b 2 = 0 := by change q₃ 2 - q₁ 2 = 0; linarith
      let Δ : ℝ := a 0 * b 1 - a 1 * b 0
      have hΔ_ne : Δ ≠ 0 := by
        intro hΔ0
        have hnc := hConfDom'.2.1 (q₁, q₂, q₃) hd₀
        by_cases ha00 : a 0 = 0 ∧ a 1 = 0
        · have ha_eq0 : a = 0 := by
            ext i; fin_cases i
            · exact ha00.1
            · exact ha00.2
            · exact ha2
          have hq21 : q₂ = q₁ := sub_eq_zero.mp ha_eq0
          have hset : surfTriVerts (q₁, q₂, q₃) = ({q₁, q₃} : Set R3) := by
            rw [hq21]; ext z; simp [surfTriVerts]
          apply hnc
          rw [hset]
          exact collinear_pair ℝ q₁ q₃
        · have hPropB : ∃ t_b : ℝ, b = t_b • a := by
            by_cases ha0 : a 0 ≠ 0
            · refine ⟨b 0 / a 0, ?_⟩
              ext i; fin_cases i
              · change b 0 = (b 0 / a 0) * a 0
                exact (div_mul_cancel₀ _ ha0).symm
              · change b 1 = (b 0 / a 0) * a 1
                have hmul : (b 0 / a 0) * a 1 * a 0 = b 1 * a 0 := by
                  calc (b 0 / a 0) * a 1 * a 0 = (b 0 / a 0 * a 0) * a 1 := by ring
                    _ = b 0 * a 1 := by rw [div_mul_cancel₀ _ ha0]
                    _ = b 1 * a 0 := by dsimp only [Δ] at hΔ0; linarith
                exact mul_right_cancel₀ ha0 hmul.symm
              · change b 2 = (b 0 / a 0) * a 2
                rw [ha2, hb2, mul_zero]
            · have ha0_eq : a 0 = 0 := Classical.not_not.mp ha0
              have ha1 : a 1 ≠ 0 := fun h1 => ha00 ⟨ha0_eq, h1⟩
              refine ⟨b 1 / a 1, ?_⟩
              ext i; fin_cases i
              · change b 0 = (b 1 / a 1) * a 0
                have hb0_eq : b 0 = 0 := by
                  dsimp only [Δ] at hΔ0
                  rw [ha0_eq, zero_mul, zero_sub, neg_eq_zero] at hΔ0
                  exact (mul_eq_zero.mp hΔ0).resolve_left ha1
                rw [ha0_eq, hb0_eq, mul_zero]
              · change b 1 = (b 1 / a 1) * a 1
                exact (div_mul_cancel₀ _ ha1).symm
              · change b 2 = (b 1 / a 1) * a 2
                rw [ha2, hb2, mul_zero]
          obtain ⟨t_b, htb⟩ := hPropB
          apply hnc
          rw [collinear_iff_of_mem (by simp [surfTriVerts] : q₁ ∈ surfTriVerts (q₁, q₂, q₃))]
          refine ⟨a, ?_⟩
          intro z hz
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact ⟨0, by simp [vadd_eq_add]⟩
          · exact ⟨1, by rw [one_smul, vadd_eq_add]; dsimp only [a]; abel⟩
          · refine ⟨t_b, ?_⟩
            rw [vadd_eq_add, ← htb]
            dsimp only [b]; abel

      have hΔ_abs : 0 < |Δ| := abs_pos.mpr hΔ_ne
      let L_lip : ℝ := (|a 0| + |a 1| + |b 0| + |b 1|) / |Δ| + 1
      have hL_pos : 0 < L_lip := by positivity
      let c_min : ℝ := min c₁ (min c₂ c₃)
      have hc_min_pos : 0 < c_min := lt_min hc₁ (lt_min hc₂ hc₃)
      let r : ℝ := min (1 / 2)
        (min (min ((1 - |p₀ 0|) / 2) ((1 - |p₀ 1|) / 2)) (c_min / (2 * L_lip)))
      have hr_pos : 0 < r :=
        lt_min (by norm_num)
          (lt_min (lt_min (by linarith) (by linarith))
            (div_pos hc_min_pos (by positivity)))
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hr_half : r ≤ 1 / 2 := min_le_left _ _
      have hr_p0 : r ≤ (1 - |p₀ 0|) / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      have hr_p1 : r ≤ (1 - |p₀ 1|) / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      have hr_lip : r ≤ c_min / (2 * L_lip) :=
        le_trans (min_le_right _ _) (min_le_right _ _)

      let v₁ : R3 := r • e₀
      let v₂ : R3 := r • e₁
      let ψ' : ℝ × ℝ → R3 := fun w => p₀ + w.1 • v₁ + w.2 • v₂
      have hInHullSq : ∀ w : ℝ × ℝ, |w.1| ≤ 1 → |w.2| ≤ 1 →
          ψ' w ∈ surfTriHull (q₁, q₂, q₃) := by
        intro w hw1 hw2
        let u_x : ℝ := w.1 * r
        let v_y : ℝ := w.2 * r
        have hux : |u_x| ≤ r := by dsimp only [u_x]; rw [abs_mul, abs_of_pos hr_pos]; nlinarith
        have hvy : |v_y| ≤ r := by dsimp only [v_y]; rw [abs_mul, abs_of_pos hr_pos]; nlinarith
        let δ₂ : ℝ := (u_x * b 1 - v_y * b 0) / Δ
        let δ₃ : ℝ := (a 0 * v_y - a 1 * u_x) / Δ
        have hδ₂_abs : |δ₂| ≤ r * ((|b 1| + |b 0|) / |Δ|) := by
          dsimp only [δ₂]
          rw [abs_div]
          have hnum : |u_x * b 1 - v_y * b 0| ≤ r * (|b 1| + |b 0|) := by
            have h1 : |u_x * b 1 - v_y * b 0| ≤ |u_x * b 1| + |v_y * b 0| := by
              simpa [sub_eq_add_neg] using abs_add_le (u_x * b 1) (-(v_y * b 0))
            rw [abs_mul u_x (b 1), abs_mul v_y (b 0)] at h1
            nlinarith [hux, hvy, abs_nonneg (b 1), abs_nonneg (b 0)]
          calc |u_x * b 1 - v_y * b 0| / |Δ|
              ≤ (r * (|b 1| + |b 0|)) / |Δ| := div_le_div_of_nonneg_right hnum (le_of_lt hΔ_abs)
            _ = r * ((|b 1| + |b 0|) / |Δ|) := by ring
        have hδ₃_abs : |δ₃| ≤ r * ((|a 0| + |a 1|) / |Δ|) := by
          dsimp only [δ₃]
          rw [abs_div]
          have hnum : |a 0 * v_y - a 1 * u_x| ≤ r * (|a 0| + |a 1|) := by
            have h1 : |a 0 * v_y - a 1 * u_x| ≤ |a 0 * v_y| + |a 1 * u_x| := by
              simpa [sub_eq_add_neg] using abs_add_le (a 0 * v_y) (-(a 1 * u_x))
            rw [abs_mul (a 0) v_y, abs_mul (a 1) u_x] at h1
            nlinarith [hux, hvy, abs_nonneg (a 0), abs_nonneg (a 1)]
          calc |a 0 * v_y - a 1 * u_x| / |Δ|
              ≤ (r * (|a 0| + |a 1|)) / |Δ| := div_le_div_of_nonneg_right hnum (le_of_lt hΔ_abs)
            _ = r * ((|a 0| + |a 1|) / |Δ|) := by ring
        have hsum_δ : |δ₂| + |δ₃| ≤ c_min / 2 := by
          have h1 : |δ₂| + |δ₃| ≤ r * L_lip := by
            have hsub : (|b 1| + |b 0|) / |Δ| + (|a 0| + |a 1|) / |Δ| ≤ L_lip := by
              dsimp only [L_lip]
              have heq : (|b 1| + |b 0|) / |Δ| + (|a 0| + |a 1|) / |Δ| =
                  (|a 0| + |a 1| + |b 0| + |b 1|) / |Δ| := by ring
              linarith
            nlinarith [hδ₂_abs, hδ₃_abs]
          have h2 : r * L_lip ≤ c_min / 2 := by
            have hmul := mul_le_mul_of_nonneg_right hr_lip (le_of_lt hL_pos)
            have hsimp : (c_min / (2 * L_lip)) * L_lip = c_min / 2 := by
              field_simp [ne_of_gt hL_pos]
            linarith
          exact le_trans h1 h2
        have hcmin1 : c_min ≤ c₁ := min_le_left _ _
        have hcmin2 : c_min ≤ c₂ := le_trans (min_le_right _ _) (min_le_left _ _)
        have hcmin3 : c_min ≤ c₃ := le_trans (min_le_right _ _) (min_le_right _ _)
        refine (hHull3_iff q₁ q₂ q₃ (ψ' w)).mpr
          ⟨c₁ - δ₂ - δ₃, c₂ + δ₂, c₃ + δ₃,
            by linarith [le_abs_self δ₂, le_abs_self δ₃],
            by linarith [neg_abs_le δ₂, abs_nonneg δ₃],
            by linarith [neg_abs_le δ₃, abs_nonneg δ₂],
            by linarith, ?_⟩
        have hdisp : δ₂ • a + δ₃ • b = w.1 • v₁ + w.2 • v₂ := by
          ext i; fin_cases i
          · change δ₂ * a 0 + δ₃ * b 0 = w.1 * (r * 1) + w.2 * (r * 0)
            dsimp only [δ₂, δ₃, u_x, v_y]
            field_simp [hΔ_ne]
            dsimp only [Δ]; ring
          · change δ₂ * a 1 + δ₃ * b 1 = w.1 * (r * 0) + w.2 * (r * 1)
            dsimp only [δ₂, δ₃, u_x, v_y]
            field_simp [hΔ_ne]
            dsimp only [Δ]; ring
          · change δ₂ * a 2 + δ₃ * b 2 = w.1 * (r * 0) + w.2 * (r * 0)
            rw [ha2, hb2]; ring
        calc ψ' w = p₀ + (w.1 • v₁ + w.2 • v₂) := by dsimp only [ψ']; abel
          _ = (c₁ • q₁ + c₂ • q₂ + c₃ • q₃) + (δ₂ • a + δ₃ • b) := by rw [← hp_bary, hdisp]
          _ = (c₁ - δ₂ - δ₃) • q₁ + (c₂ + δ₂) • q₂ + (c₃ + δ₃) • q₃ := by
              dsimp only [a, b]; module

      refine ⟨(q₁, q₂, q₃), (q₁, q₂, q₃), v₁, v₂, v₂, ψ', r,
        hr_pos, hd₀, hd₀, ?_, ?_, ?_, ?_⟩
      · intro w hw w' hw' heq
        have h0 : (ψ' w) 0 = (ψ' w') 0 := congrArg (fun z : R3 => z 0) heq
        have h1 : (ψ' w) 1 = (ψ' w') 1 := congrArg (fun z : R3 => z 1) heq
        change (p₀ 0 + w.1 * (r * 1)) + w.2 * (r * 0) =
          (p₀ 0 + w'.1 * (r * 1)) + w'.2 * (r * 0) at h0
        change (p₀ 1 + w.1 * (r * 0)) + w.2 * (r * 1) =
          (p₀ 1 + w'.1 * (r * 0)) + w'.2 * (r * 1) at h1
        exact Prod.ext (by nlinarith) (by nlinarith)
      · intro w hw1 hw2a hw2b
        exact ⟨rfl, hInHullSq w hw1 (abs_le.mpr ⟨by linarith, hw2b⟩)⟩
      · intro w hw1 hw2a hw2b
        exact ⟨rfl, hInHullSq w hw1 (abs_le.mpr ⟨hw2a, by linarith⟩)⟩
      · intro y hy hdist
        have hd0 : |y 0 - p₀ 0| < r := lt_of_le_of_lt (hCoordLeNorm (y - p₀) 0) hdist
        have hd1 : |y 1 - p₀ 1| < r := lt_of_le_of_lt (hCoordLeNorm (y - p₀) 1) hdist
        have hd2 : |y 2 - p₀ 2| < r := lt_of_le_of_lt (hCoordLeNorm (y - p₀) 2) hdist
        have hy0_lt : |y 0| < 1 := by
          have htri : |y 0| ≤ |p₀ 0| + |y 0 - p₀ 0| := by
            simpa using abs_add_le (p₀ 0) (y 0 - p₀ 0)
          linarith
        have hy1_lt : |y 1| < 1 := by
          have htri : |y 1| ≤ |p₀ 1| + |y 1 - p₀ 1| := by
            simpa using abs_add_le (p₀ 1) (y 1 - p₀ 1)
          linarith
        have hy2_eq1 : y 2 = 1 := by
          have hy2_le1 : y 2 ≤ 1 := le_trans (le_abs_self _) (hy.1 2)
          have hy2_gt0 : 0 < y 2 := by
            rw [hp₀_2_eq] at hd2
            linarith [(abs_lt.mp hd2).1]
          rcases lt_or_eq_of_le hy2_le1 with hlt | heq
          · exfalso
            apply hy.2
            intro i; fin_cases i
            · exact hy0_lt
            · exact hy1_lt
            · change |y 2| < 1
              rw [abs_of_pos hy2_gt0]; exact hlt
          · exact heq
        refine ⟨((y 0 - p₀ 0) / r, (y 1 - p₀ 1) / r), ?_, ?_, ?_⟩
        · rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]; exact hd0
        · rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]; exact hd1
        · ext i; fin_cases i
          · change (p₀ 0 + ((y 0 - p₀ 0) / r) * (r * 1)) + ((y 1 - p₀ 1) / r) * (r * 0) = y 0
            field_simp [hr_ne]; ring
          · change (p₀ 1 + ((y 0 - p₀ 0) / r) * (r * 0)) + ((y 1 - p₀ 1) / r) * (r * 1) = y 1
            field_simp [hr_ne]; ring
          · change (p₀ 2 + ((y 0 - p₀ 0) / r) * (r * 0)) + ((y 1 - p₀ 1) / r) * (r * 0) = y 2
            rw [hp₀_2_eq, hy2_eq1]; ring

    · 
      have hNoOpen : ∀ d ∈ domTris', p₀ ∈ surfTriHull d → p₀ ∉ surfTriOpen d :=
        fun d hd _ hopen => hInt ⟨d, hd, hopen⟩
      obtain ⟨u₀, w₀, α₀, hu₀_v1, hw₀_v1, huw_ne, hα0, hα1, hp_comb, hStar3⟩ :=
        hOpenEdgeStar hNoOpen
      have hu₀_2 : u₀ 2 = 1 := hActiveTop d₁ hd₁ hp₀_d₁ u₀ hu₀_v1
      have hw₀_2 : w₀ 2 = 1 := hActiveTop d₁ hd₁ hp₀_d₁ w₀ hw₀_v1
      let L₀ : ℝ := ‖w₀ - u₀‖
      have hL₀_pos : 0 < L₀ := norm_pos_iff.mpr (sub_ne_zero.mpr huw_ne.symm)
      have hL₀_ne : L₀ ≠ 0 := ne_of_gt hL₀_pos
      let e_par : R3 := L₀⁻¹ • (w₀ - u₀)
      have hepar_norm : ‖e_par‖ = 1 := by
        dsimp only [e_par]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hL₀_pos))]
        exact inv_mul_cancel₀ hL₀_ne
      have hepar_2 : e_par 2 = 0 := by
        change L₀⁻¹ * (w₀ 2 - u₀ 2) = 0
        rw [hw₀_2, hu₀_2, sub_self, mul_zero]
      have hepar_L : L₀ • e_par = w₀ - u₀ := by
        dsimp only [e_par]
        rw [smul_smul, mul_inv_cancel₀ hL₀_ne, one_smul]
      have hepar_sq : (e_par 0) ^ 2 + (e_par 1) ^ 2 = 1 := by
        have hsq : ‖e_par‖ ^ 2 = ∑ i : Fin 3, ‖e_par.ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) e_par
        rw [hepar_norm, one_pow, Fin.sum_univ_three] at hsq
        have h0' : ‖e_par.ofLp 0‖ ^ 2 = (e_par 0) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
        have h1' : ‖e_par.ofLp 1‖ ^ 2 = (e_par 1) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
        have h2' : ‖e_par.ofLp 2‖ ^ 2 = 0 := by
          have : e_par.ofLp 2 = 0 := hepar_2
          simp [this]
        linarith
      let e_perp : R3 := BraidClosure.mkR3 (-e_par 1) (e_par 0) 0
      have heperp_2 : e_perp 2 = 0 := rfl
      have heperp_norm : ‖e_perp‖ = 1 := by
        have hsq : ‖e_perp‖ ^ 2 = (-e_par 1) ^ 2 + (e_par 0) ^ 2 + 0 ^ 2 :=
          hNormSqMk (-e_par 1) (e_par 0) 0
        have h1 : ‖e_perp‖ ^ 2 = 1 := by linarith [hepar_sq]
        have hnn : 0 ≤ ‖e_perp‖ := norm_nonneg _
        nlinarith
      have hInner3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
        intro x y
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp
        ring
      have hInner_par_par : inner ℝ e_par e_par = 1 := by
        rw [real_inner_self_eq_norm_sq, hepar_norm, one_pow]
      have hInner_perp_perp : inner ℝ e_perp e_perp = 1 := by
        rw [real_inner_self_eq_norm_sq, heperp_norm, one_pow]
      have hInner_par_perp : inner ℝ e_par e_perp = 0 := by
        rw [hInner3]
        change e_par 0 * (-e_par 1) + e_par 1 * e_par 0 + e_par 2 * 0 = 0
        ring
      have hInner_perp_par : inner ℝ e_perp e_par = 0 := by
        rw [real_inner_comm, hInner_par_perp]
      have hInner_wu_perp : inner ℝ (w₀ - u₀) e_perp = 0 := by
        rw [← hepar_L, real_inner_smul_left, hInner_par_perp, mul_zero]
      have hDecomp2D : ∀ z : R3, z 2 = 0 →
          (inner ℝ z e_par) • e_par + (inner ℝ z e_perp) • e_perp = z := by
        intro z hz2
        ext i; fin_cases i
        · rw [hInner3 z e_par, hInner3 z e_perp]
          change (z 0 * e_par 0 + z 1 * e_par 1 + z 2 * e_par 2) * e_par 0 +
            (z 0 * (-e_par 1) + z 1 * e_par 0 + z 2 * 0) * (-e_par 1) = z 0
          rw [hz2]
          linear_combination z 0 * hepar_sq
        · rw [hInner3 z e_par, hInner3 z e_perp]
          change (z 0 * e_par 0 + z 1 * e_par 1 + z 2 * e_par 2) * e_par 1 +
            (z 0 * (-e_par 1) + z 1 * e_par 0 + z 2 * 0) * e_par 0 = z 1
          rw [hz2]
          linear_combination z 1 * hepar_sq
        · change inner ℝ z e_par * e_par 2 + inner ℝ z e_perp * e_perp 2 = z 2
          rw [hepar_2, heperp_2, hz2]; ring

      let δ₁ : ℝ := min δ_far (min (1 / 2) (min ((1 - |p₀ 0|) / 2) ((1 - |p₀ 1|) / 2)))
      have hδ₁_pos : 0 < δ₁ :=
        lt_min hδ_far (lt_min (by norm_num) (lt_min (by linarith) (by linarith)))
      have hδ₁_far : δ₁ ≤ δ_far := min_le_left _ _
      have hδ₁_half : δ₁ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ₁_p0 : δ₁ ≤ (1 - |p₀ 0|) / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have hδ₁_p1 : δ₁ ≤ (1 - |p₀ 1|) / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      let r₀ : ℝ := δ₁ / 2
      have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith

      have hProbeInBdry : ∀ t : ℝ, |t| ≤ r₀ →
          p₀ + t • e_perp ∈ plCubeBdry 1 ∧ ‖(p₀ + t • e_perp) - p₀‖ < δ_far := by
        intro t ht
        have hnorm_diff : ‖(p₀ + t • e_perp) - p₀‖ = |t| := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, heperp_norm, mul_one]
        have hlt_δ₁ : |t| < δ₁ := by dsimp only [r₀] at ht; linarith
        have h0_lt : |(p₀ + t • e_perp) 0| < 1 := by
          have hd0 : |(p₀ + t • e_perp) 0 - p₀ 0| ≤ |t| := by
            rw [← hnorm_diff]; exact hCoordLeNorm ((p₀ + t • e_perp) - p₀) 0
          have htri : |(p₀ + t • e_perp) 0| ≤ |p₀ 0| + |(p₀ + t • e_perp) 0 - p₀ 0| := by
            simpa using abs_add_le (p₀ 0) ((p₀ + t • e_perp) 0 - p₀ 0)
          linarith
        have h1_lt : |(p₀ + t • e_perp) 1| < 1 := by
          have hd1 : |(p₀ + t • e_perp) 1 - p₀ 1| ≤ |t| := by
            rw [← hnorm_diff]; exact hCoordLeNorm ((p₀ + t • e_perp) - p₀) 1
          have htri : |(p₀ + t • e_perp) 1| ≤ |p₀ 1| + |(p₀ + t • e_perp) 1 - p₀ 1| := by
            simpa using abs_add_le (p₀ 1) ((p₀ + t • e_perp) 1 - p₀ 1)
          linarith
        have h2_eq : (p₀ + t • e_perp) 2 = 1 := by
          change p₀ 2 + t * e_perp 2 = 1
          rw [hp₀_2_eq, heperp_2, mul_zero, add_zero]
        refine ⟨⟨?_, ?_⟩, by linarith⟩
        · intro i; fin_cases i
          · exact le_of_lt h0_lt
          · exact le_of_lt h1_lt
          · change |(p₀ + t • e_perp) 2| ≤ 1; rw [h2_eq]; norm_num
        · intro hopen
          have hlt2 := hopen 2
          rw [h2_eq] at hlt2; norm_num at hlt2

      obtain ⟨hy_pos_bdry, hy_pos_dist⟩ :=
        hProbeInBdry r₀ (by rw [abs_of_pos hr₀_pos])
      obtain ⟨d_pos, hd_pos, hp_dpos, hy_dpos⟩ :=
        hActiveBall (p₀ + r₀ • e_perp) hy_pos_bdry hy_pos_dist
      obtain ⟨c_pos, hc_pos_v, hVerts_pos⟩ := hStar3 d_pos hd_pos hp_dpos
      have hc_pos_2 : c_pos 2 = 1 := hActiveTop d_pos hd_pos hp_dpos c_pos hc_pos_v
      let s_pos : ℝ := inner ℝ (c_pos - u₀) e_par
      let h_pos : ℝ := inner ℝ (c_pos - u₀) e_perp
      have hh_pos : 0 < h_pos := by
        have hy_hull : p₀ + r₀ • e_perp ∈ convexHull ℝ ({u₀, w₀, c_pos} : Set R3) := by
          simpa only [surfTriHull, hVerts_pos] using hy_dpos
        obtain ⟨a₁, a₂, a₃, _, _, ha₃, has, hy_comb⟩ :=
          (hHull3_iff u₀ w₀ c_pos (p₀ + r₀ • e_perp)).mp hy_hull
        have hdiff1 : (p₀ + r₀ • e_perp) - u₀ = α₀ • (w₀ - u₀) + r₀ • e_perp := by
          rw [hp_comb]; module
        have hdiff2 : (p₀ + r₀ • e_perp) - u₀ = a₂ • (w₀ - u₀) + a₃ • (c_pos - u₀) := by
          have ha₁_eq : a₁ = 1 - a₂ - a₃ := by linarith
          rw [hy_comb, ha₁_eq]; module
        have hin1 : inner ℝ ((p₀ + r₀ • e_perp) - u₀) e_perp = r₀ := by
          rw [hdiff1, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            hInner_wu_perp, hInner_perp_perp]
          ring
        have hin2 : inner ℝ ((p₀ + r₀ • e_perp) - u₀) e_perp = a₃ * h_pos := by
          rw [hdiff2, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            hInner_wu_perp]
          dsimp only [h_pos]; ring
        nlinarith

      obtain ⟨hy_neg_bdry, hy_neg_dist⟩ :=
        hProbeInBdry (-r₀) (by rw [abs_neg, abs_of_pos hr₀_pos])
      obtain ⟨d_neg, hd_neg, hp_dneg, hy_dneg⟩ :=
        hActiveBall (p₀ + (-r₀) • e_perp) hy_neg_bdry hy_neg_dist
      obtain ⟨c_neg, hc_neg_v, hVerts_neg⟩ := hStar3 d_neg hd_neg hp_dneg
      have hc_neg_2 : c_neg 2 = 1 := hActiveTop d_neg hd_neg hp_dneg c_neg hc_neg_v
      let s_neg : ℝ := inner ℝ (c_neg - u₀) e_par
      let h_neg : ℝ := inner ℝ (c_neg - u₀) e_perp
      have hh_neg : h_neg < 0 := by
        have hy_hull : p₀ + (-r₀) • e_perp ∈ convexHull ℝ ({u₀, w₀, c_neg} : Set R3) := by
          simpa only [surfTriHull, hVerts_neg] using hy_dneg
        obtain ⟨b₁, b₂, b₃, _, _, hb₃, hbs, hy_comb⟩ :=
          (hHull3_iff u₀ w₀ c_neg (p₀ + (-r₀) • e_perp)).mp hy_hull
        have hdiff1 : (p₀ + (-r₀) • e_perp) - u₀ = α₀ • (w₀ - u₀) + (-r₀) • e_perp := by
          rw [hp_comb]; module
        have hdiff2 : (p₀ + (-r₀) • e_perp) - u₀ = b₂ • (w₀ - u₀) + b₃ • (c_neg - u₀) := by
          have hb₁_eq : b₁ = 1 - b₂ - b₃ := by linarith
          rw [hy_comb, hb₁_eq]; module
        have hin1 : inner ℝ ((p₀ + (-r₀) • e_perp) - u₀) e_perp = -r₀ := by
          rw [hdiff1, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            hInner_wu_perp, hInner_perp_perp]
          ring
        have hin2 : inner ℝ ((p₀ + (-r₀) • e_perp) - u₀) e_perp = b₃ * h_neg := by
          rw [hdiff2, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            hInner_wu_perp]
          dsimp only [h_neg]; ring
        nlinarith

      have hh_neg_pos : 0 < -h_neg := by linarith
      let C_b : ℝ :=
        (1 + |s_pos| / h_pos + |s_neg| / (-h_neg)) / L₀ + 1 / h_pos + 1 / (-h_neg) + 1
      have hCb_pos : 0 < C_b := by positivity
      let r : ℝ := min δ₁ (min α₀ (1 - α₀) / (2 * C_b))
      have hr_pos : 0 < r :=
        lt_min hδ₁_pos (div_pos (lt_min hα0 (by linarith)) (by positivity))
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hr_δ₁ : r ≤ δ₁ := min_le_left _ _
      have hr_cb : r ≤ min α₀ (1 - α₀) / (2 * C_b) := min_le_right _ _

      let v₁ : R3 := r • e_par
      let v₂ : R3 := r • e_perp
      let ψ' : ℝ × ℝ → R3 := fun w => p₀ + w.1 • v₁ + w.2 • v₂
      refine ⟨d_pos, d_neg, v₁, v₂, v₂, ψ', r, hr_pos, hd_pos, hd_neg, ?_, ?_, ?_, ?_⟩
      · intro w _ w' _ heq
        have hdiff : ((w.1 - w'.1) * r) • e_par + ((w.2 - w'.2) * r) • e_perp = 0 := by
          calc ((w.1 - w'.1) * r) • e_par + ((w.2 - w'.2) * r) • e_perp
              = ψ' w - ψ' w' := by dsimp only [ψ', v₁, v₂]; module
            _ = 0 := sub_eq_zero.mpr heq
        have hin_par : (w.1 - w'.1) * r = 0 := by
          have h : inner ℝ (((w.1 - w'.1) * r) • e_par + ((w.2 - w'.2) * r) • e_perp) e_par =
              inner ℝ (0 : R3) e_par := congrArg (fun z : R3 => inner ℝ z e_par) hdiff
          rw [inner_add_left, real_inner_smul_left, hInner_par_par,
            real_inner_smul_left, hInner_perp_par, inner_zero_left] at h
          linarith
        have hin_perp : (w.2 - w'.2) * r = 0 := by
          have h : inner ℝ (((w.1 - w'.1) * r) • e_par + ((w.2 - w'.2) * r) • e_perp) e_perp =
              inner ℝ (0 : R3) e_perp := congrArg (fun z : R3 => inner ℝ z e_perp) hdiff
          rw [inner_add_left, real_inner_smul_left, hInner_par_perp,
            real_inner_smul_left, hInner_perp_perp, inner_zero_left] at h
          linarith
        exact Prod.ext (by nlinarith) (by nlinarith)
      · intro w hw1 hw2a hw2b
        refine ⟨rfl, ?_⟩
        dsimp only [surfTriHull]
        rw [hVerts_pos]
        let μ₃ : ℝ := (w.2 * r) / h_pos
        let Q : ℝ := (w.1 * r - μ₃ * s_pos) / L₀
        have hC_sub : (1 + |s_pos| / h_pos) / |L₀| + 1 / h_pos ≤ C_b := by
          rw [abs_of_pos hL₀_pos]
          dsimp only [C_b]
          have hrem : 0 ≤ (|s_neg| / (-h_neg)) / L₀ + 1 / (-h_neg) + 1 := by positivity
          have hsplit : (1 + |s_pos| / h_pos + |s_neg| / (-h_neg)) / L₀ =
              (1 + |s_pos| / h_pos) / L₀ + (|s_neg| / (-h_neg)) / L₀ := add_div _ _ _
          linarith
        obtain ⟨hμ₁_nn, hμ₂_nn, hμ₃_nn⟩ :=
          hBaryPerturbBound α₀ L₀ s_pos h_pos r w.1 (w.2 * r) C_b
            hα0 hα1 hL₀_ne hh_pos hCb_pos hr_pos hr_cb hC_sub hw1
            (mul_nonneg hw2a (le_of_lt hr_pos)) (by nlinarith)
        refine (hHull3_iff u₀ w₀ c_pos (ψ' w)).mpr
          ⟨(1 - α₀) - μ₃ - Q, α₀ + Q, μ₃, hμ₁_nn, hμ₂_nn, hμ₃_nn, by ring, ?_⟩
        have hc_decomp : c_pos - u₀ = s_pos • e_par + h_pos • e_perp :=
          (hDecomp2D (c_pos - u₀) (by change c_pos 2 - u₀ 2 = 0; linarith)).symm
        have hQL : Q * L₀ = w.1 * r - μ₃ * s_pos := div_mul_cancel₀ _ hL₀_ne
        have hμh : μ₃ * h_pos = w.2 * r := div_mul_cancel₀ _ (ne_of_gt hh_pos)
        exact (calc ((1 - α₀) - μ₃ - Q) • u₀ + (α₀ + Q) • w₀ + μ₃ • c_pos
            = ((1 - α₀) • u₀ + α₀ • w₀) + Q • (w₀ - u₀) + μ₃ • (c_pos - u₀) := by module
          _ = p₀ + Q • (L₀ • e_par) + μ₃ • (s_pos • e_par + h_pos • e_perp) := by
              rw [← hp_comb, ← hepar_L, hc_decomp]
          _ = p₀ + (Q * L₀ + μ₃ * s_pos) • e_par + (μ₃ * h_pos) • e_perp := by module
          _ = p₀ + (w.1 * r) • e_par + (w.2 * r) • e_perp := by rw [hQL, hμh]; abel_nf
          _ = ψ' w := by dsimp only [ψ', v₁, v₂]; module).symm
      · intro w hw1 hw2a hw2b
        refine ⟨rfl, ?_⟩
        dsimp only [surfTriHull]
        rw [hVerts_neg]
        let μ₃ : ℝ := (-w.2 * r) / (-h_neg)
        let Q : ℝ := (w.1 * r - μ₃ * s_neg) / L₀
        have hC_sub : (1 + |s_neg| / (-h_neg)) / |L₀| + 1 / (-h_neg) ≤ C_b := by
          rw [abs_of_pos hL₀_pos]
          dsimp only [C_b]
          have hrem : 0 ≤ (|s_pos| / h_pos) / L₀ + 1 / h_pos + 1 := by positivity
          have hsplit : (1 + |s_pos| / h_pos + |s_neg| / (-h_neg)) / L₀ =
              (1 + |s_neg| / (-h_neg)) / L₀ + (|s_pos| / h_pos) / L₀ := by ring
          linarith
        obtain ⟨hμ₁_nn, hμ₂_nn, hμ₃_nn⟩ :=
          hBaryPerturbBound α₀ L₀ s_neg (-h_neg) r w.1 (-w.2 * r) C_b
            hα0 hα1 hL₀_ne hh_neg_pos hCb_pos hr_pos hr_cb hC_sub hw1
            (by nlinarith) (by nlinarith)
        refine (hHull3_iff u₀ w₀ c_neg (ψ' w)).mpr
          ⟨(1 - α₀) - μ₃ - Q, α₀ + Q, μ₃, hμ₁_nn, hμ₂_nn, hμ₃_nn, by ring, ?_⟩
        have hc_decomp : c_neg - u₀ = s_neg • e_par + h_neg • e_perp :=
          (hDecomp2D (c_neg - u₀) (by change c_neg 2 - u₀ 2 = 0; linarith)).symm
        have hQL : Q * L₀ = w.1 * r - μ₃ * s_neg := div_mul_cancel₀ _ hL₀_ne
        have hμh : μ₃ * h_neg = w.2 * r := by
          have h1 : μ₃ * (-h_neg) = -w.2 * r := div_mul_cancel₀ _ (ne_of_gt hh_neg_pos)
          linarith
        exact (calc ((1 - α₀) - μ₃ - Q) • u₀ + (α₀ + Q) • w₀ + μ₃ • c_neg
            = ((1 - α₀) • u₀ + α₀ • w₀) + Q • (w₀ - u₀) + μ₃ • (c_neg - u₀) := by module
          _ = p₀ + Q • (L₀ • e_par) + μ₃ • (s_neg • e_par + h_neg • e_perp) := by
              rw [← hp_comb, ← hepar_L, hc_decomp]
          _ = p₀ + (Q * L₀ + μ₃ * s_neg) • e_par + (μ₃ * h_neg) • e_perp := by module
          _ = p₀ + (w.1 * r) • e_par + (w.2 * r) • e_perp := by rw [hQL, hμh]; abel_nf
          _ = ψ' w := by dsimp only [ψ', v₁, v₂]; module).symm
      · intro y hy hdist
        have hd0 : |y 0 - p₀ 0| < δ₁ :=
          lt_of_le_of_lt (hCoordLeNorm (y - p₀) 0) (lt_of_lt_of_le hdist hr_δ₁)
        have hd1 : |y 1 - p₀ 1| < δ₁ :=
          lt_of_le_of_lt (hCoordLeNorm (y - p₀) 1) (lt_of_lt_of_le hdist hr_δ₁)
        have hd2 : |y 2 - p₀ 2| < δ₁ :=
          lt_of_le_of_lt (hCoordLeNorm (y - p₀) 2) (lt_of_lt_of_le hdist hr_δ₁)
        have hy0_lt : |y 0| < 1 := by
          have htri : |y 0| ≤ |p₀ 0| + |y 0 - p₀ 0| := by
            simpa using abs_add_le (p₀ 0) (y 0 - p₀ 0)
          linarith
        have hy1_lt : |y 1| < 1 := by
          have htri : |y 1| ≤ |p₀ 1| + |y 1 - p₀ 1| := by
            simpa using abs_add_le (p₀ 1) (y 1 - p₀ 1)
          linarith
        have hy2_eq1 : y 2 = 1 := by
          have hy2_le1 : y 2 ≤ 1 := le_trans (le_abs_self _) (hy.1 2)
          have hy2_gt0 : 0 < y 2 := by
            rw [hp₀_2_eq] at hd2
            linarith [(abs_lt.mp hd2).1]
          rcases lt_or_eq_of_le hy2_le1 with hlt | heq
          · exfalso
            apply hy.2
            intro i; fin_cases i
            · exact hy0_lt
            · exact hy1_lt
            · change |y 2| < 1
              rw [abs_of_pos hy2_gt0]; exact hlt
          · exact heq
        have hdiff_2 : (y - p₀) 2 = 0 := by
          change y 2 - p₀ 2 = 0; rw [hy2_eq1, hp₀_2_eq, sub_self]
        let w : ℝ × ℝ := (inner ℝ (y - p₀) e_par / r, inner ℝ (y - p₀) e_perp / r)
        refine ⟨w, ?_, ?_, ?_⟩
        · dsimp only [w]
          rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]
          have hcs := abs_real_inner_le_norm (y - p₀) e_par
          rw [hepar_norm, mul_one] at hcs
          exact lt_of_le_of_lt hcs hdist
        · dsimp only [w]
          rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]
          have hcs := abs_real_inner_le_norm (y - p₀) e_perp
          rw [heperp_norm, mul_one] at hcs
          exact lt_of_le_of_lt hcs hdist
        · have hw1_smul : w.1 • v₁ = (inner ℝ (y - p₀) e_par) • e_par := by
            dsimp only [w, v₁]
            rw [← mul_smul, div_mul_cancel₀ _ hr_ne]
          have hw2_smul : w.2 • v₂ = (inner ℝ (y - p₀) e_perp) • e_perp := by
            dsimp only [w, v₂]
            rw [← mul_smul, div_mul_cancel₀ _ hr_ne]
          dsimp only [ψ']
          rw [hw1_smul, hw2_smul, add_assoc, hDecomp2D (y - p₀) hdiff_2, add_sub_cancel]

  · 
    have hNoOpen : ∀ d ∈ domTris', p₀ ∈ surfTriHull d → p₀ ∉ surfTriOpen d := by
      rintro ⟨q₁, q₂, q₃⟩ hd _ hp_open
      obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hcs, hp_bary⟩ :=
        hOpenPosBary (q₁, q₂, q₃) p₀ hp_open
      obtain ⟨_, _, _, hFV⟩ := hFaces' (q₁, q₂, q₃) hd
      have hq1_c := (hFV q₁ (by simp [surfTriVerts])).1
      have hq2_c := (hFV q₂ (by simp [surfTriVerts])).1
      have hq3_c := (hFV q₃ (by simp [surfTriVerts])).1
      have hCoordEq1 : ∀ j : Fin 3, p₀ j = 1 → q₁ j = 1 ∧ q₂ j = 1 ∧ q₃ j = 1 := by
        intro j hpj
        have hp_co : p₀ j = c₁ * q₁ j + c₂ * q₂ j + c₃ * q₃ j := by rw [hp_bary]; rfl
        have h1_le : q₁ j ≤ 1 := (abs_le.mp (hq1_c j)).2
        have h2_le : q₂ j ≤ 1 := (abs_le.mp (hq2_c j)).2
        have h3_le : q₃ j ≤ 1 := (abs_le.mp (hq3_c j)).2
        have hgap : c₁ * (1 - q₁ j) + c₂ * (1 - q₂ j) + c₃ * (1 - q₃ j) = 0 := by linarith
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      obtain ⟨hq1_1, hq2_1, hq3_1⟩ := hCoordEq1 1 hp₀_1_eq
      obtain ⟨hq1_2, hq2_2, hq3_2⟩ := hCoordEq1 2 hp₀_2_eq
      apply hConfDom'.2.1 (q₁, q₂, q₃) hd
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨BraidClosure.mkR3 0 1 1, e₀, ?_⟩
      intro z hz
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      refine ⟨z 0, ?_⟩
      rw [vadd_eq_add]
      rcases hz with rfl | rfl | rfl <;>
        (ext i; fin_cases i <;>
          simp [e₀, BraidClosure.mkR3, hq1_1, hq2_1, hq3_1, hq1_2, hq2_2, hq3_2])

    obtain ⟨u₀, w₀, α₀, hu₀_v1, hw₀_v1, huw_ne, hα0, hα1, hp_comb, hStar3⟩ :=
      hOpenEdgeStar hNoOpen
    obtain ⟨_, _, _, hFV₁⟩ := hFaces' d₁ hd₁
    have hu₀_c := (hFV₁ u₀ hu₀_v1).1
    have hw₀_c := (hFV₁ w₀ hw₀_v1).1
    have huw_12 : ∀ j : Fin 3, p₀ j = 1 → u₀ j = 1 ∧ w₀ j = 1 := by
      intro j hpj
      have hp_co : p₀ j = (1 - α₀) * u₀ j + α₀ * w₀ j := by rw [hp_comb]; rfl
      have hu_le : u₀ j ≤ 1 := (abs_le.mp (hu₀_c j)).2
      have hw_le : w₀ j ≤ 1 := (abs_le.mp (hw₀_c j)).2
      have hgap : (1 - α₀) * (1 - u₀ j) + α₀ * (1 - w₀ j) = 0 := by linarith
      exact ⟨by nlinarith, by nlinarith⟩
    obtain ⟨hu₀_1, hw₀_1⟩ := huw_12 1 hp₀_1_eq
    obtain ⟨hu₀_2, hw₀_2⟩ := huw_12 2 hp₀_2_eq
    have hwu0_ne : w₀ 0 - u₀ 0 ≠ 0 := by
      intro h0
      apply huw_ne
      ext i; fin_cases i
      · change u₀ 0 = w₀ 0; linarith
      · change u₀ 1 = w₀ 1; rw [hu₀_1, hw₀_1]
      · change u₀ 2 = w₀ 2; rw [hu₀_2, hw₀_2]
    let L_x : ℝ := |w₀ 0 - u₀ 0|
    have hLx_pos : 0 < L_x := abs_pos.mpr hwu0_ne

    let δ₁ : ℝ := min δ_far (min (1 / 2) ((1 - |p₀ 0|) / 2))
    have hδ₁_pos : 0 < δ₁ :=
      lt_min hδ_far (lt_min (by norm_num) (by linarith))
    have hδ₁_far : δ₁ ≤ δ_far := min_le_left _ _
    have hδ₁_half : δ₁ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ₁_p0 : δ₁ ≤ (1 - |p₀ 0|) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    let r₀ : ℝ := δ₁ / 2
    have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
    have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith

    let y_pos : R3 := p₀ - r₀ • e₁
    have hy_pos_0 : y_pos 0 = p₀ 0 := by
      change p₀ 0 - r₀ * 0 = p₀ 0; ring
    have hy_pos_1 : y_pos 1 = 1 - r₀ := by
      change p₀ 1 - r₀ * 1 = 1 - r₀; rw [hp₀_1_eq]; ring
    have hy_pos_2 : y_pos 2 = 1 := by
      change p₀ 2 - r₀ * 0 = 1; rw [hp₀_2_eq]; ring
    have hy_pos_abs1 : |y_pos 1| < 1 := by
      rw [hy_pos_1, abs_of_pos (by linarith)]; linarith
    have hy_pos_bdry : y_pos ∈ plCubeBdry 1 := by
      refine ⟨?_, ?_⟩
      · intro i; fin_cases i
        · change |y_pos 0| ≤ 1; rw [hy_pos_0]; exact le_of_lt hp₀_abs0
        · change |y_pos 1| ≤ 1; exact le_of_lt hy_pos_abs1
        · change |y_pos 2| ≤ 1; rw [hy_pos_2]; norm_num
      · intro hopen
        have hlt2 := hopen 2
        rw [hy_pos_2] at hlt2; norm_num at hlt2
    have hy_pos_dist : ‖y_pos - p₀‖ < δ_far := by
      have hsub : y_pos - p₀ = (-r₀) • e₁ := by dsimp only [y_pos]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr₀_pos, he₁_norm, mul_one]
      dsimp only [r₀]; linarith
    obtain ⟨d_pos, hd_pos, hp_dpos, hy_dpos⟩ := hActiveBall y_pos hy_pos_bdry hy_pos_dist
    obtain ⟨c_pos, hc_pos_v, hVerts_pos⟩ := hStar3 d_pos hd_pos hp_dpos
    obtain ⟨k_pos, σ_pos, hσ_pos, hFV_pos⟩ := hFaces' d_pos hd_pos
    have hc_pos_c := (hFV_pos c_pos hc_pos_v).1
    have hc_pos_2 : c_pos 2 = 1 := by
      have hy_hull : y_pos ∈ convexHull ℝ ({u₀, w₀, c_pos} : Set R3) := by
        simpa only [surfTriHull, hVerts_pos] using hy_dpos
      obtain ⟨a₁, a₂, a₃, _, _, _, has, hy_comb⟩ :=
        (hHull3_iff u₀ w₀ c_pos y_pos).mp hy_hull
      have hu_k := (hFV_pos u₀ (by rw [hVerts_pos]; simp)).2
      have hw_k := (hFV_pos w₀ (by rw [hVerts_pos]; simp)).2
      have hc_k := (hFV_pos c_pos hc_pos_v).2
      have hy_k : y_pos k_pos = σ_pos := by
        have hco : y_pos k_pos = a₁ * u₀ k_pos + a₂ * w₀ k_pos + a₃ * c_pos k_pos := by
          rw [hy_comb]; rfl
        rw [hco, hu_k, hw_k, hc_k]
        calc a₁ * σ_pos + a₂ * σ_pos + a₃ * σ_pos = (a₁ + a₂ + a₃) * σ_pos := by ring
          _ = σ_pos := by rw [has, one_mul]
      have hy_abs_k : |y_pos k_pos| = 1 := by
        rw [hy_k]; rcases hσ_pos with rfl | rfl <;> norm_num
      have hk2 : k_pos = 2 := by
        fin_cases k_pos
        · exfalso
          change |y_pos 0| = 1 at hy_abs_k
          rw [hy_pos_0] at hy_abs_k; linarith [hp₀_abs0]
        · exfalso
          change |y_pos 1| = 1 at hy_abs_k
          linarith [hy_pos_abs1, hy_abs_k]
        · rfl
      subst hk2
      exact hc_k.trans (hy_k.symm.trans hy_pos_2)
    let gap_pos : ℝ := 1 - c_pos 1
    have hgap_pos : 0 < gap_pos := by
      have hle1 : c_pos 1 ≤ 1 := (abs_le.mp (hc_pos_c 1)).2
      rcases lt_or_eq_of_le hle1 with hlt | heq1
      · dsimp only [gap_pos]; linarith
      · exfalso
        apply hConfDom'.2.1 d_pos hd_pos
        rw [hVerts_pos, collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨BraidClosure.mkR3 0 1 1, e₀, ?_⟩
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        refine ⟨z 0, ?_⟩
        rw [vadd_eq_add]
        rcases hz with rfl | rfl | rfl <;>
          (ext i; fin_cases i <;>
            simp [e₀, BraidClosure.mkR3, hu₀_1, hw₀_1, heq1, hu₀_2, hw₀_2, hc_pos_2])

    let y_neg : R3 := p₀ - r₀ • e₂
    have hy_neg_0 : y_neg 0 = p₀ 0 := by
      change p₀ 0 - r₀ * 0 = p₀ 0; ring
    have hy_neg_1 : y_neg 1 = 1 := by
      change p₀ 1 - r₀ * 0 = 1; rw [hp₀_1_eq]; ring
    have hy_neg_2 : y_neg 2 = 1 - r₀ := by
      change p₀ 2 - r₀ * 1 = 1 - r₀; rw [hp₀_2_eq]; ring
    have hy_neg_abs2 : |y_neg 2| < 1 := by
      rw [hy_neg_2, abs_of_pos (by linarith)]; linarith
    have hy_neg_bdry : y_neg ∈ plCubeBdry 1 := by
      refine ⟨?_, ?_⟩
      · intro i; fin_cases i
        · change |y_neg 0| ≤ 1; rw [hy_neg_0]; exact le_of_lt hp₀_abs0
        · change |y_neg 1| ≤ 1; rw [hy_neg_1]; norm_num
        · change |y_neg 2| ≤ 1; exact le_of_lt hy_neg_abs2
      · intro hopen
        have hlt1 := hopen 1
        rw [hy_neg_1] at hlt1; norm_num at hlt1
    have hy_neg_dist : ‖y_neg - p₀‖ < δ_far := by
      have hsub : y_neg - p₀ = (-r₀) • e₂ := by dsimp only [y_neg]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr₀_pos, he₂_norm, mul_one]
      dsimp only [r₀]; linarith
    obtain ⟨d_neg, hd_neg, hp_dneg, hy_dneg⟩ := hActiveBall y_neg hy_neg_bdry hy_neg_dist
    obtain ⟨c_neg, hc_neg_v, hVerts_neg⟩ := hStar3 d_neg hd_neg hp_dneg
    obtain ⟨k_neg, σ_neg, hσ_neg, hFV_neg⟩ := hFaces' d_neg hd_neg
    have hc_neg_c := (hFV_neg c_neg hc_neg_v).1
    have hc_neg_1 : c_neg 1 = 1 := by
      have hy_hull : y_neg ∈ convexHull ℝ ({u₀, w₀, c_neg} : Set R3) := by
        simpa only [surfTriHull, hVerts_neg] using hy_dneg
      obtain ⟨b₁, b₂, b₃, _, _, _, hbs, hy_comb⟩ :=
        (hHull3_iff u₀ w₀ c_neg y_neg).mp hy_hull
      have hu_k := (hFV_neg u₀ (by rw [hVerts_neg]; simp)).2
      have hw_k := (hFV_neg w₀ (by rw [hVerts_neg]; simp)).2
      have hc_k := (hFV_neg c_neg hc_neg_v).2
      have hy_k : y_neg k_neg = σ_neg := by
        have hco : y_neg k_neg = b₁ * u₀ k_neg + b₂ * w₀ k_neg + b₃ * c_neg k_neg := by
          rw [hy_comb]; rfl
        rw [hco, hu_k, hw_k, hc_k]
        calc b₁ * σ_neg + b₂ * σ_neg + b₃ * σ_neg = (b₁ + b₂ + b₃) * σ_neg := by ring
          _ = σ_neg := by rw [hbs, one_mul]
      have hy_abs_k : |y_neg k_neg| = 1 := by
        rw [hy_k]; rcases hσ_neg with rfl | rfl <;> norm_num
      have hk1 : k_neg = 1 := by
        fin_cases k_neg
        · exfalso
          change |y_neg 0| = 1 at hy_abs_k
          rw [hy_neg_0] at hy_abs_k; linarith [hp₀_abs0]
        · rfl
        · exfalso
          change |y_neg 2| = 1 at hy_abs_k
          linarith [hy_neg_abs2, hy_abs_k]
      subst hk1
      exact hc_k.trans (hy_k.symm.trans hy_neg_1)
    let gap_neg : ℝ := 1 - c_neg 2
    have hgap_neg : 0 < gap_neg := by
      have hle1 : c_neg 2 ≤ 1 := (abs_le.mp (hc_neg_c 2)).2
      rcases lt_or_eq_of_le hle1 with hlt | heq2
      · dsimp only [gap_neg]; linarith
      · exfalso
        apply hConfDom'.2.1 d_neg hd_neg
        rw [hVerts_neg, collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨BraidClosure.mkR3 0 1 1, e₀, ?_⟩
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        refine ⟨z 0, ?_⟩
        rw [vadd_eq_add]
        rcases hz with rfl | rfl | rfl <;>
          (ext i; fin_cases i <;>
            simp [e₀, BraidClosure.mkR3, hu₀_1, hw₀_1, hc_neg_1, hu₀_2, hw₀_2, heq2])

    let C_b : ℝ :=
      (1 + |c_pos 0 - u₀ 0| / gap_pos + |c_neg 0 - u₀ 0| / gap_neg) / L_x +
        1 / gap_pos + 1 / gap_neg + 1
    have hCb_pos : 0 < C_b := by positivity
    let r : ℝ := min δ₁ (min α₀ (1 - α₀) / (2 * C_b))
    have hr_pos : 0 < r :=
      lt_min hδ₁_pos (div_pos (lt_min hα0 (by linarith)) (by positivity))
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_δ₁ : r ≤ δ₁ := min_le_left _ _
    have hr_cb : r ≤ min α₀ (1 - α₀) / (2 * C_b) := min_le_right _ _

    let v₁ : R3 := r • e₀
    let v₂_pos : R3 := (-r) • e₁
    let v₂_neg : R3 := r • e₂
    let ψ' : ℝ × ℝ → R3 := fun w =>
      if 0 ≤ w.2 then p₀ + w.1 • v₁ + w.2 • v₂_pos
      else p₀ + w.1 • v₁ + w.2 • v₂_neg

    refine ⟨d_pos, d_neg, v₁, v₂_pos, v₂_neg, ψ', r, hr_pos, hd_pos, hd_neg, ?_, ?_, ?_, ?_⟩
    · intro w _ w' _ heq
      have hψ0 : ∀ q : ℝ × ℝ, (ψ' q) 0 = p₀ 0 + q.1 * r := by
        intro q; dsimp only [ψ']
        split_ifs <;>
          (change (p₀ 0 + q.1 * (r * 1)) + q.2 * _ = _;
           simp [v₂_pos, v₂_neg, e₁, e₂, BraidClosure.mkR3])
      have hw1_eq : w.1 = w'.1 := by
        have h0 := congrArg (fun z : R3 => z 0) heq
        rw [hψ0 w, hψ0 w'] at h0
        nlinarith
      by_cases hw2 : 0 ≤ w.2 <;> by_cases hw'2 : 0 ≤ w'.2
      · have h1 := congrArg (fun z : R3 => z 1) heq
        dsimp only [ψ'] at h1
        simp only [hw2, hw'2, ↓reduceIte] at h1
        change (p₀ 1 + w.1 * (r * 0)) + w.2 * ((-r) * 1) =
          (p₀ 1 + w'.1 * (r * 0)) + w'.2 * ((-r) * 1) at h1
        exact Prod.ext hw1_eq (by nlinarith)
      · exfalso
        have h2 := congrArg (fun z : R3 => z 2) heq
        dsimp only [ψ'] at h2
        simp only [hw2, hw'2, ↓reduceIte] at h2
        change (p₀ 2 + w.1 * (r * 0)) + w.2 * ((-r) * 0) =
          (p₀ 2 + w'.1 * (r * 0)) + w'.2 * (r * 1) at h2
        nlinarith [lt_of_not_ge hw'2]
      · exfalso
        have h2 := congrArg (fun z : R3 => z 2) heq
        dsimp only [ψ'] at h2
        simp only [hw2, hw'2, ↓reduceIte] at h2
        change (p₀ 2 + w.1 * (r * 0)) + w.2 * (r * 1) =
          (p₀ 2 + w'.1 * (r * 0)) + w'.2 * ((-r) * 0) at h2
        nlinarith [lt_of_not_ge hw2]
      · have h2 := congrArg (fun z : R3 => z 2) heq
        dsimp only [ψ'] at h2
        simp only [hw2, hw'2, ↓reduceIte] at h2
        change (p₀ 2 + w.1 * (r * 0)) + w.2 * (r * 1) =
          (p₀ 2 + w'.1 * (r * 0)) + w'.2 * (r * 1) at h2
        exact Prod.ext hw1_eq (by nlinarith)
    · intro w hw1 hw2a hw2b
      have hψ_eq : ψ' w = p₀ + w.1 • v₁ + w.2 • v₂_pos := by
        dsimp only [ψ']; simp only [hw2a, ↓reduceIte]
      refine ⟨hψ_eq, ?_⟩
      dsimp only [surfTriHull]
      rw [hVerts_pos]
      let μ₃ : ℝ := (w.2 * r) / gap_pos
      let Q : ℝ := (w.1 * r - μ₃ * (c_pos 0 - u₀ 0)) / (w₀ 0 - u₀ 0)
      have hC_sub : (1 + |c_pos 0 - u₀ 0| / gap_pos) / |w₀ 0 - u₀ 0| + 1 / gap_pos ≤ C_b := by
        dsimp only [C_b, L_x]
        have hrem : 0 ≤ (|c_neg 0 - u₀ 0| / gap_neg) / |w₀ 0 - u₀ 0| + 1 / gap_neg + 1 := by
          positivity
        have hsplit :
            (1 + |c_pos 0 - u₀ 0| / gap_pos + |c_neg 0 - u₀ 0| / gap_neg) / |w₀ 0 - u₀ 0| =
            (1 + |c_pos 0 - u₀ 0| / gap_pos) / |w₀ 0 - u₀ 0| +
              (|c_neg 0 - u₀ 0| / gap_neg) / |w₀ 0 - u₀ 0| := add_div _ _ _
        linarith
      obtain ⟨hμ₁_nn, hμ₂_nn, hμ₃_nn⟩ :=
        hBaryPerturbBound α₀ (w₀ 0 - u₀ 0) (c_pos 0 - u₀ 0) gap_pos r w.1 (w.2 * r) C_b
          hα0 hα1 hwu0_ne hgap_pos hCb_pos hr_pos hr_cb hC_sub hw1
          (mul_nonneg hw2a (le_of_lt hr_pos)) (by nlinarith)
      refine (hHull3_iff u₀ w₀ c_pos (ψ' w)).mpr
        ⟨(1 - α₀) - μ₃ - Q, α₀ + Q, μ₃, hμ₁_nn, hμ₂_nn, hμ₃_nn, by ring, ?_⟩
      have hQ_mul : Q * (w₀ 0 - u₀ 0) = w.1 * r - μ₃ * (c_pos 0 - u₀ 0) :=
        div_mul_cancel₀ _ hwu0_ne
      have hμ_mul : μ₃ * gap_pos = w.2 * r := div_mul_cancel₀ _ (ne_of_gt hgap_pos)
      have hp0_co : p₀ 0 = (1 - α₀) * u₀ 0 + α₀ * w₀ 0 := by rw [hp_comb]; rfl
      rw [hψ_eq]
      ext i; fin_cases i
      · change (p₀ 0 + w.1 * (r * 1)) + w.2 * ((-r) * 0) =
          (((1 - α₀) - μ₃ - Q) * u₀ 0 + (α₀ + Q) * w₀ 0) + μ₃ * c_pos 0
        linarith
      · change (p₀ 1 + w.1 * (r * 0)) + w.2 * ((-r) * 1) =
          (((1 - α₀) - μ₃ - Q) * u₀ 1 + (α₀ + Q) * w₀ 1) + μ₃ * c_pos 1
        rw [hp₀_1_eq, hu₀_1, hw₀_1]
        dsimp only [gap_pos] at hμ_mul
        linarith
      · change (p₀ 2 + w.1 * (r * 0)) + w.2 * ((-r) * 0) =
          (((1 - α₀) - μ₃ - Q) * u₀ 2 + (α₀ + Q) * w₀ 2) + μ₃ * c_pos 2
        rw [hp₀_2_eq, hu₀_2, hw₀_2, hc_pos_2]; ring
    · intro w hw1 hw2a hw2b
      have hψ_eq : ψ' w = p₀ + w.1 • v₁ + w.2 • v₂_neg := by
        dsimp only [ψ']
        split_ifs with h0
        · have hw20 : w.2 = 0 := le_antisymm hw2b h0
          rw [hw20, zero_smul, zero_smul]
        · rfl
      refine ⟨hψ_eq, ?_⟩
      dsimp only [surfTriHull]
      rw [hVerts_neg]
      let μ₃ : ℝ := (-w.2 * r) / gap_neg
      let Q : ℝ := (w.1 * r - μ₃ * (c_neg 0 - u₀ 0)) / (w₀ 0 - u₀ 0)
      have hC_sub : (1 + |c_neg 0 - u₀ 0| / gap_neg) / |w₀ 0 - u₀ 0| + 1 / gap_neg ≤ C_b := by
        dsimp only [C_b, L_x]
        have hrem : 0 ≤ (|c_pos 0 - u₀ 0| / gap_pos) / |w₀ 0 - u₀ 0| + 1 / gap_pos + 1 := by
          positivity
        have hsplit :
            (1 + |c_pos 0 - u₀ 0| / gap_pos + |c_neg 0 - u₀ 0| / gap_neg) / |w₀ 0 - u₀ 0| =
            (1 + |c_neg 0 - u₀ 0| / gap_neg) / |w₀ 0 - u₀ 0| +
              (|c_pos 0 - u₀ 0| / gap_pos) / |w₀ 0 - u₀ 0| := by ring
        linarith
      obtain ⟨hμ₁_nn, hμ₂_nn, hμ₃_nn⟩ :=
        hBaryPerturbBound α₀ (w₀ 0 - u₀ 0) (c_neg 0 - u₀ 0) gap_neg r w.1 (-w.2 * r) C_b
          hα0 hα1 hwu0_ne hgap_neg hCb_pos hr_pos hr_cb hC_sub hw1
          (by nlinarith) (by nlinarith)
      refine (hHull3_iff u₀ w₀ c_neg (ψ' w)).mpr
        ⟨(1 - α₀) - μ₃ - Q, α₀ + Q, μ₃, hμ₁_nn, hμ₂_nn, hμ₃_nn, by ring, ?_⟩
      have hQ_mul : Q * (w₀ 0 - u₀ 0) = w.1 * r - μ₃ * (c_neg 0 - u₀ 0) :=
        div_mul_cancel₀ _ hwu0_ne
      have hμ_mul : μ₃ * gap_neg = -w.2 * r := div_mul_cancel₀ _ (ne_of_gt hgap_neg)
      have hp0_co : p₀ 0 = (1 - α₀) * u₀ 0 + α₀ * w₀ 0 := by rw [hp_comb]; rfl
      rw [hψ_eq]
      ext i; fin_cases i
      · change (p₀ 0 + w.1 * (r * 1)) + w.2 * (r * 0) =
          (((1 - α₀) - μ₃ - Q) * u₀ 0 + (α₀ + Q) * w₀ 0) + μ₃ * c_neg 0
        linarith
      · change (p₀ 1 + w.1 * (r * 0)) + w.2 * (r * 0) =
          (((1 - α₀) - μ₃ - Q) * u₀ 1 + (α₀ + Q) * w₀ 1) + μ₃ * c_neg 1
        rw [hp₀_1_eq, hu₀_1, hw₀_1, hc_neg_1]; ring
      · change (p₀ 2 + w.1 * (r * 0)) + w.2 * (r * 1) =
          (((1 - α₀) - μ₃ - Q) * u₀ 2 + (α₀ + Q) * w₀ 2) + μ₃ * c_neg 2
        rw [hp₀_2_eq, hu₀_2, hw₀_2]
        dsimp only [gap_neg] at hμ_mul
        linarith
    · intro y hy hdist
      have hd0 : |y 0 - p₀ 0| < r := lt_of_le_of_lt (hCoordLeNorm (y - p₀) 0) hdist
      have hd1 : |y 1 - p₀ 1| < r := lt_of_le_of_lt (hCoordLeNorm (y - p₀) 1) hdist
      have hd2 : |y 2 - p₀ 2| < r := lt_of_le_of_lt (hCoordLeNorm (y - p₀) 2) hdist
      have hy0_lt : |y 0| < 1 := by
        have htri : |y 0| ≤ |p₀ 0| + |y 0 - p₀ 0| := by
          simpa using abs_add_le (p₀ 0) (y 0 - p₀ 0)
        linarith [hr_δ₁, hδ₁_p0]
      have hy1_le1 : y 1 ≤ 1 := le_trans (le_abs_self _) (hy.1 1)
      have hy2_le1 : y 2 ≤ 1 := le_trans (le_abs_self _) (hy.1 2)
      have hy1_gt0 : 0 < y 1 := by
        rw [hp₀_1_eq] at hd1
        linarith [(abs_lt.mp hd1).1, hr_δ₁, hδ₁_half]
      have hy2_gt0 : 0 < y 2 := by
        rw [hp₀_2_eq] at hd2
        linarith [(abs_lt.mp hd2).1, hr_δ₁, hδ₁_half]
      have h1my1_lt : 1 - y 1 < r := by
        rw [hp₀_1_eq] at hd1
        linarith [(abs_lt.mp hd1).1]
      have h1my2_lt : 1 - y 2 < r := by
        rw [hp₀_2_eq] at hd2
        linarith [(abs_lt.mp hd2).1]
      have hw1_lt : |(y 0 - p₀ 0) / r| < 1 := by
        rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]; exact hd0
      by_cases hy2_eq1 : y 2 = 1
      · let w : ℝ × ℝ := ((y 0 - p₀ 0) / r, (1 - y 1) / r)
        have hw2_nn : 0 ≤ w.2 := div_nonneg (by linarith) (le_of_lt hr_pos)
        refine ⟨w, hw1_lt, ?_, ?_⟩
        · dsimp only [w]
          rw [abs_of_nonneg hw2_nn, div_lt_one hr_pos]
          exact h1my1_lt
        · dsimp only [ψ']
          simp only [hw2_nn, ↓reduceIte]
          ext i; fin_cases i
          · change (p₀ 0 + ((y 0 - p₀ 0) / r) * (r * 1)) + ((1 - y 1) / r) * ((-r) * 0) = y 0
            field_simp [hr_ne]; ring
          · change (p₀ 1 + ((y 0 - p₀ 0) / r) * (r * 0)) + ((1 - y 1) / r) * ((-r) * 1) = y 1
            rw [hp₀_1_eq]; field_simp [hr_ne]; ring
          · change (p₀ 2 + ((y 0 - p₀ 0) / r) * (r * 0)) + ((1 - y 1) / r) * ((-r) * 0) = y 2
            rw [hp₀_2_eq, hy2_eq1]; ring
      · have hy2_lt1 : y 2 < 1 := lt_of_le_of_ne hy2_le1 hy2_eq1
        have hy1_eq1 : y 1 = 1 := by
          rcases lt_or_eq_of_le hy1_le1 with hlt1 | heq1
          · exfalso
            apply hy.2
            intro i; fin_cases i
            · exact hy0_lt
            · change |y 1| < 1; rw [abs_of_pos hy1_gt0]; exact hlt1
            · change |y 2| < 1; rw [abs_of_pos hy2_gt0]; exact hy2_lt1
          · exact heq1
        let w : ℝ × ℝ := ((y 0 - p₀ 0) / r, -((1 - y 2) / r))
        have hw2_neg : w.2 < 0 := by
          dsimp only [w]
          have hpos : 0 < (1 - y 2) / r := div_pos (by linarith) hr_pos
          linarith
        have hw2_not_nn : ¬ 0 ≤ w.2 := not_le_of_gt hw2_neg
        refine ⟨w, hw1_lt, ?_, ?_⟩
        · dsimp only [w]
          rw [abs_neg, abs_of_pos (div_pos (by linarith) hr_pos), div_lt_one hr_pos]
          exact h1my2_lt
        · dsimp only [ψ']
          simp only [hw2_not_nn, ↓reduceIte]
          ext i; fin_cases i
          · change (p₀ 0 + ((y 0 - p₀ 0) / r) * (r * 1)) + (-((1 - y 2) / r)) * (r * 0) = y 0
            field_simp [hr_ne]; ring
          · change (p₀ 1 + ((y 0 - p₀ 0) / r) * (r * 0)) + (-((1 - y 2) / r)) * (r * 0) = y 1
            rw [hp₀_1_eq, hy1_eq1]; ring
          · change (p₀ 2 + ((y 0 - p₀ 0) / r) * (r * 0)) + (-((1 - y 2) / r)) * (r * 1) = y 2
            rw [hp₀_2_eq]; field_simp [hr_ne]; ring

