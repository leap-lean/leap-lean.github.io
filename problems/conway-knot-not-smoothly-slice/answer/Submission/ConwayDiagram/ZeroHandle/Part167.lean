import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part166

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem srb_star_annulus_and_near_collar_chart : ∀ (B₀ B₁ B₂ : R3)
    (P_prism R_star : Set R3)
    (Ψ_in Ψ_in_inv Ψ_prism Ψ_prism_inv Ψ_star Ψ_star_inv : R3 → R3),
    let B'₀ := srbBp B₀ B₁ B₂ 0
    let B'₁ := srbBp B₀ B₁ B₂ 1
    let B'₂ := srbBp B₀ B₁ B₂ 2
    let Δ_top := wtDeltaTop B'₀ B'₁ B'₂
    let M_b0 := wtTabMid B'₀ B'₁ B'₂ B'₀
    let M_b1 := wtTabMid B'₀ B'₁ B'₂ B'₁
    let M_b2 := wtTabMid B'₀ B'₁ B'₂ B'₂
    let D_prism_model := {u : R3 | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1 ∧ 0 ≤ u 2 ∧ u 2 ≤ 1}
    let U_in_tet := wtClosedHomTet (1 / 4)
    let F₁ := (closedCube3 (1 / 8) \ openCube3 (1 / 8)) \ wtRelOpenTri3 B'₀ B'₁ B'₂
    let F₂ := P_prism ∩ R_star
    let F₃ := Δ_top ∩ R_star
    let F_surf := F₁ ∪ F₂ ∪ F₃
    let F₁_far := {y₀ ∈ F₁ | 9 / 8 ≤ srbRhoHatPlus B₀ B₁ B₂ y₀}
    let F₃_far := {y₀ ∈ F₃ | 9 / 8 ≤ srbRhoHatIn (Ψ_in y₀)}
    let F_near := {y₀ ∈ F₁ | srbRhoHatPlus B₀ B₁ B₂ y₀ ≤ 5 / 4} ∪ F₂ ∪
      {y₀ ∈ F₃ | srbRhoHatIn (Ψ_in y₀) ≤ 5 / 4}
    let C_near_surf := {c : R3 | 1 ≤ srbRhoTri (c 0) (c 1) ∧ srbRhoTri (c 0) (c 1) ≤ 5 / 4 ∧
      |c 2| ≤ 3 / 2 ∧ (srbRhoTri (c 0) (c 1) = 1 ∨ |c 2| = 3 / 2)}
    let C_bic := closedCube3 (5 / 4) \ openCube3 (3 / 4)
    let O_bic := openCube3 (5 / 4) \ closedCube3 (3 / 4)
    IsClosed Δ_top →
    IsClosed P_prism →
    IsClosed R_star →
    Δ_top ⊆ openCube3 (1 / 8) →
    P_prism ∩ (closedCube3 (1 / 8) \ openCube3 (1 / 8)) = convexHull ℝ {B'₀, B'₁, B'₂} →
    R_star ∩ (closedCube3 (1 / 8) \ openCube3 (1 / 8)) = F₁ →
    Δ_top ∩ P_prism = convexHull ℝ {M_b0, M_b1, M_b2} →
    Δ_top ∩ R_star = (Δ_top \ interior Δ_top) \ wtRelOpenTri3 M_b0 M_b1 M_b2 →
    P_prism ∩ R_star =
      {y : R3 | ∃ u ∈ D_prism_model, (u 0 = 0 ∨ u 1 = 0 ∨ u 0 + u 1 = 1) ∧ y = Ψ_prism u} →
    ContinuousOn Ψ_in Δ_top →
    ContinuousOn Ψ_in_inv U_in_tet →
    Set.MapsTo Ψ_in Δ_top U_in_tet →
    Set.MapsTo Ψ_in_inv U_in_tet Δ_top →
    (∀ y ∈ Δ_top, Ψ_in_inv (Ψ_in y) = y) →
    (∀ u ∈ U_in_tet, Ψ_in (Ψ_in_inv u) = u) →
    Ψ_in '' (Δ_top \ interior Δ_top) = wtBdryHomTet (1 / 4) →
    ContinuousOn Ψ_prism D_prism_model →
    ContinuousOn Ψ_prism_inv P_prism →
    Set.MapsTo Ψ_prism D_prism_model P_prism →
    Set.MapsTo Ψ_prism_inv P_prism D_prism_model →
    (∀ u ∈ D_prism_model, Ψ_prism_inv (Ψ_prism u) = u) →
    (∀ y ∈ P_prism, Ψ_prism (Ψ_prism_inv y) = y) →
    (∀ u ∈ D_prism_model, u 2 = 0 →
      Ψ_prism u = (1 - u 0 - u 1) • B'₀ + u 0 • B'₁ + u 1 • B'₂) →
    (∀ u ∈ D_prism_model, u 2 = 1 →
      Ψ_prism u = (1 - u 0 - u 1) • M_b0 + u 0 • M_b1 + u 1 • M_b2 ∧
      Ψ_in (Ψ_prism u) = srbBetaIn (u 0) (u 1)) →
    ContinuousOn Ψ_star (closedCube3 1) →
    ContinuousOn Ψ_star_inv R_star →
    Set.MapsTo Ψ_star (closedCube3 1) R_star →
    Set.MapsTo Ψ_star_inv R_star (closedCube3 1) →
    (∀ x ∈ closedCube3 1, Ψ_star_inv (Ψ_star x) = x) →
    (∀ y ∈ R_star, Ψ_star (Ψ_star_inv y) = y) →
    Ψ_star '' (closedCube3 1 \ openCube3 1) = F_surf →
    Continuous (fun p : ℝ × ℝ => srbBetaPlus B₀ B₁ B₂ p.1 p.2) →
    Continuous (srbUPlus B₀ B₁ B₂) →
    Continuous (srbRhoHatPlus B₀ B₁ B₂) →
    Continuous (fun p : ℝ × ℝ => srbBetaIn p.1 p.2) →
    Continuous srbUIn →
    Continuous srbRhoHatIn →
    (∀ u0 u1 : ℝ, srbRhoTri u0 u1 ≤ 5 / 4 →
      srbBetaPlus B₀ B₁ B₂ u0 u1 ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) ∧
      srbUPlus B₀ B₁ B₂ (srbBetaPlus B₀ B₁ B₂ u0 u1) = (u0, u1) ∧
      srbRhoHatPlus B₀ B₁ B₂ (srbBetaPlus B₀ B₁ B₂ u0 u1) = srbRhoTri u0 u1 ∧
      srbBetaIn u0 u1 ∈ wtBdryHomTet (1 / 4) ∧
      srbUIn (srbBetaIn u0 u1) = (u0, u1) ∧
      srbRhoHatIn (srbBetaIn u0 u1) = srbRhoTri u0 u1) →
    (∀ y₀ ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8),
      (srbRhoHatPlus B₀ B₁ B₂ y₀ < 1 ↔ y₀ ∈ wtRelOpenTri3 B'₀ B'₁ B'₂) ∧
      (srbRhoHatPlus B₀ B₁ B₂ y₀ ≤ 5 / 4 ↔
        (y₀ 2 = -(1 / 8 : ℝ) ∧
         srbRhoTri (srbUPlus B₀ B₁ B₂ y₀).1 (srbUPlus B₀ B₁ B₂ y₀).2 ≤ 5 / 4 ∧
         srbBetaPlus B₀ B₁ B₂ (srbUPlus B₀ B₁ B₂ y₀).1 (srbUPlus B₀ B₁ B₂ y₀).2 = y₀))) →
    (∀ q₀ ∈ wtBdryHomTet (1 / 4),
      (srbRhoHatIn q₀ < 1 ↔ (∃ u0 u1 : ℝ, 0 < u0 ∧ 0 < u1 ∧ u0 + u1 < 1 ∧ q₀ = srbBetaIn u0 u1)) ∧
      (srbRhoHatIn q₀ ≤ 5 / 4 ↔
        (q₀ 2 = (3 / 16 : ℝ) ∧
         srbRhoTri (srbUIn q₀).1 (srbUIn q₀).2 ≤ 5 / 4 ∧
         srbBetaIn (srbUIn q₀).1 (srbUIn q₀).2 = q₀))) →
    ContinuousOn (srbPiBic Ψ_star) C_bic ∧
    Set.MapsTo (srbPiBic Ψ_star) C_bic (F_surf ×ˢ Set.Icc (1 / 2 : ℝ) (3 / 2)) ∧
    (∀ x ∈ C_bic,
      srbPiBicInv Ψ_star_inv (srbPiBic Ψ_star x).1 (srbPiBic Ψ_star x).2 = x ∧
      (x ∈ O_bic ↔ (srbPiBic Ψ_star x).2 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)) ∧
      (x ∈ closedCube3 1 \ openCube3 1 ↔ (srbPiBic Ψ_star x).2 = 1) ∧
      (x ∈ closedCube3 1 \ openCube3 1 → (srbPiBic Ψ_star x).1 = Ψ_star x) ∧
      (x ∈ closedCube3 1 \ openCube3 (3 / 4) ↔ (srbPiBic Ψ_star x).2 ∈ Set.Icc (1 / 2 : ℝ) 1) ∧
      (x ∈ closedCube3 (5 / 4) \ openCube3 1 ↔ (srbPiBic Ψ_star x).2 ∈ Set.Icc 1 (3 / 2))) ∧
    (∀ y₀ ∈ F_surf, ∀ s ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      srbPiBicInv Ψ_star_inv y₀ s ∈ C_bic ∧ srbPiBic Ψ_star (srbPiBicInv Ψ_star_inv y₀ s) = (y₀, s)) ∧
    IsClosed F₁_far ∧
    IsClosed F_near ∧
    IsClosed F₃_far ∧
    F_surf = F₁_far ∪ F_near ∪ F₃_far ∧
    Disjoint F₁_far F₃_far ∧
    (∀ y₀ : R3, y₀ ∈ F₁ ↔ (y₀ ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) ∧ 1 ≤ srbRhoHatPlus B₀ B₁ B₂ y₀)) ∧
    (∀ y₀ ∈ F₃, Ψ_in y₀ ∈ wtBdryHomTet (1 / 4) ∧ 1 ≤ srbRhoHatIn (Ψ_in y₀)) ∧
    (∀ q₀ ∈ wtBdryHomTet (1 / 4), 1 ≤ srbRhoHatIn q₀ → Ψ_in_inv q₀ ∈ F₃) ∧
    (∃ J_near J_near_inv : R3 → R3,
      ContinuousOn J_near C_near_surf ∧
      ContinuousOn J_near_inv F_near ∧
      Set.MapsTo J_near C_near_surf F_near ∧
      Set.MapsTo J_near_inv F_near C_near_surf ∧
      (∀ c ∈ C_near_surf, J_near_inv (J_near c) = c) ∧
      (∀ y₀ ∈ F_near, J_near (J_near_inv y₀) = y₀) ∧
      (∀ c ∈ C_near_surf, c 2 = -(3 / 2 : ℝ) → J_near c = srbBetaPlus B₀ B₁ B₂ (c 0) (c 1)) ∧
      (∀ c ∈ C_near_surf, srbRhoTri (c 0) (c 1) = 1 →
        J_near c = Ψ_prism (BraidClosure.mkR3 (c 0) (c 1) ((c 2 + 3 / 2) / 3))) ∧
      (∀ c ∈ C_near_surf, c 2 = (3 / 2 : ℝ) → J_near c = Ψ_in_inv (srbBetaIn (c 0) (c 1))) ∧
      (∀ y₀ ∈ F₁_far ∩ F_near,
        let c := J_near_inv y₀
        9 / 8 ≤ srbRhoTri (c 0) (c 1) ∧ c 2 = -(3 / 2 : ℝ) ∧ srbBetaPlus B₀ B₁ B₂ (c 0) (c 1) = y₀) ∧
      (∀ y₀ ∈ F₃_far ∩ F_near,
        let c := J_near_inv y₀
        9 / 8 ≤ srbRhoTri (c 0) (c 1) ∧ c 2 = (3 / 2 : ℝ) ∧ srbBetaIn (c 0) (c 1) = Ψ_in y₀) ∧
      (∀ y₀ ∈ F_surf, y₀ ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) →
        (y₀ ∈ F₁_far ∨
         (y₀ ∈ F_near ∧ (J_near_inv y₀) 2 = -(3 / 2 : ℝ) ∧
          srbBetaPlus B₀ B₁ B₂ (J_near_inv y₀ 0) (J_near_inv y₀ 1) = y₀))) ∧
      (∀ y₀ ∈ F_surf, y₀ ∈ P_prism →
        y₀ ∈ F_near ∧
        let c := J_near_inv y₀
        srbRhoTri (c 0) (c 1) = 1 ∧
        BraidClosure.mkR3 (c 0) (c 1) ((c 2 + 3 / 2) / 3) = Ψ_prism_inv y₀) ∧
      (∀ y₀ ∈ F_surf, y₀ ∈ Δ_top →
        (y₀ ∈ F₃_far ∨
         (y₀ ∈ F_near ∧ (J_near_inv y₀) 2 = (3 / 2 : ℝ) ∧
          srbBetaIn (J_near_inv y₀ 0) (J_near_inv y₀ 1) = Ψ_in y₀)))) :=
by
  classical
  intro B₀ B₁ B₂ P_prism R_star Ψ_in Ψ_in_inv Ψ_prism Ψ_prism_inv Ψ_star Ψ_star_inv
    B'₀ B'₁ B'₂ Δ_top M_b0 M_b1 M_b2 D_prism_model U_in_tet
    F₁ F₂ F₃ F_surf F₁_far F₃_far F_near C_near_surf C_bic O_bic
    hClosed_Δtop hClosed_Pprism hClosed_Rstar hΔtop_sub18
    hInter_Pbdry hInter_Rbdry hInter_ΔP hInter_ΔR hInter_PR
    hCont_Ψin hCont_Ψin_inv _hMaps_Ψin _hMaps_Ψin_inv hLeft_Ψin hRight_Ψin hImg_Ψin_bdry
    hCont_Ψprism hCont_Ψprism_inv _hMaps_Ψprism _hMaps_Ψprism_inv hLeft_Ψprism hRight_Ψprism
    hΨprism_0 hΨprism_1
    hCont_Ψstar _hCont_Ψstar_inv _hMaps_Ψstar _hMaps_Ψstar_inv hLeft_Ψstar _hRight_Ψstar
    hImg_Ψstar_bdry
    hCont_betaPlus hCont_uPlus hCont_rhoHatPlus hCont_betaIn hCont_uIn hCont_rhoHatIn
    hBeta_props hCubeBdry18_props hTetBdry14_props

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_mkR3 : ∀ {X : Type} [TopologicalSpace X] {f₀ f₁ f₂ : X → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro X _ f₀ f₁ f₂ h0 h1 h2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> [exact h0; exact h1; exact h2]
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hMkR3_eta : ∀ u : R3, BraidClosure.mkR3 (u 0) (u 1) (u 2) = u := by
    intro u; ext i; fin_cases i <;> rfl

  have hOpenCube : ∀ r : ℝ, IsOpen (openCube3 r) := by
    intro r
    have hEq : openCube3 r = ⋂ i : Fin 3, {x : R3 | |x i| < r} := by ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube : ∀ r : ℝ, IsClosed (closedCube3 r) := by
    intro r
    have hEq : closedCube3 r = ⋂ i : Fin 3, {x : R3 | |x i| ≤ r} := by ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCont_cubeNorm : Continuous srbCubeNorm :=
    (hCont_coord 0).abs.max ((hCont_coord 1).abs.max (hCont_coord 2).abs)

  have hClosedCube_iff : ∀ (r : ℝ) (x : R3), x ∈ closedCube3 r ↔ srbCubeNorm x ≤ r := by
    intro r x
    dsimp only [closedCube3, srbCubeNorm, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact max_le (h 0) (max_le (h 1) (h 2))
    · intro h i
      rw [max_le_iff, max_le_iff] at h
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
  have hOpenCube_iff : ∀ (r : ℝ) (x : R3), x ∈ openCube3 r ↔ srbCubeNorm x < r := by
    intro r x
    dsimp only [openCube3, srbCubeNorm, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact max_lt (h 0) (max_lt (h 1) (h 2))
    · intro h i
      rw [max_lt_iff, max_lt_iff] at h
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
  have hCubeBdry_iff : ∀ (r : ℝ) (x : R3),
      x ∈ closedCube3 r \ openCube3 r ↔ srbCubeNorm x = r := by
    intro r x
    rw [Set.mem_sdiff, hClosedCube_iff, hOpenCube_iff, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩
  have hCubeNorm_smul : ∀ (c : ℝ), 0 ≤ c → ∀ x : R3,
      srbCubeNorm (c • x) = c * srbCubeNorm x := by
    intro c hc x
    have hsm : ∀ i : Fin 3, |(c • x) i| = c * |x i| := by
      intro i
      have h1 : (c • x) i = c * x i := by simp [PiLp.smul_apply, smul_eq_mul]
      rw [h1, abs_mul, abs_of_nonneg hc]
    dsimp only [srbCubeNorm]
    rw [hsm 0, hsm 1, hsm 2, ← mul_max_of_nonneg _ _ hc, ← mul_max_of_nonneg _ _ hc]

  have hConvHull3 : ∀ (P₀ P₁ P₂ y : R3),
      y ∈ convexHull ℝ ({P₀, P₁, P₂} : Set R3) ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          y = α₀ • P₀ + α₁ • P₁ + α₂ • P₂ := by
    intro P₀ P₁ P₂ y
    let S : Set R3 := {z : R3 | ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧
      α₀ + α₁ + α₂ = 1 ∧ z = α₀ • P₀ + α₁ • P₁ + α₂ • P₂}
    constructor
    · intro hy
      have hSub : ({P₀, P₁, P₂} : Set R3) ⊆ S := by
        intro z hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
      have hConvS : Convex ℝ S := by
        rintro z₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hasum, rfl⟩
               z₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hbsum, rfl⟩ t₁ t₂ ht₁ ht₂ htsum
        refine ⟨t₁ * a₀ + t₂ * b₀, t₁ * a₁ + t₂ * b₁, t₁ * a₂ + t₂ * b₂,
          add_nonneg (mul_nonneg ht₁ ha₀) (mul_nonneg ht₂ hb₀),
          add_nonneg (mul_nonneg ht₁ ha₁) (mul_nonneg ht₂ hb₁),
          add_nonneg (mul_nonneg ht₁ ha₂) (mul_nonneg ht₂ hb₂), ?_, ?_⟩
        · calc (t₁ * a₀ + t₂ * b₀) + (t₁ * a₁ + t₂ * b₁) + (t₁ * a₂ + t₂ * b₂)
              = t₁ * (a₀ + a₁ + a₂) + t₂ * (b₀ + b₁ + b₂) := by ring
            _ = t₁ * 1 + t₂ * 1 := by rw [hasum, hbsum]
            _ = 1 := by linarith
        · module
      exact convexHull_min hSub hConvS hy
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩
      let H := convexHull ℝ ({P₀, P₁, P₂} : Set R3)
      have hP0 : P₀ ∈ H := subset_convexHull ℝ _ (Or.inl rfl)
      have hP1 : P₁ ∈ H := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
      have hP2 : P₂ ∈ H := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
      have hConvH : Convex ℝ H := convex_convexHull ℝ _
      by_cases hs : α₁ + α₂ = 0
      · have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        rw [h0, h1, h2]
        simpa using hP0
      · have hs_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (add_nonneg hα₁ hα₂) (Ne.symm hs)
        let s := α₁ + α₂
        have hs_ne : s ≠ 0 := hs
        have hw : (α₁ / s) • P₁ + (α₂ / s) • P₂ ∈ H :=
          hConvH hP1 hP2 (div_nonneg hα₁ (le_of_lt hs_pos))
            (div_nonneg hα₂ (le_of_lt hs_pos))
            (by dsimp [s]; rw [← add_div, div_self hs_ne])
        have hyH : α₀ • P₀ + s • ((α₁ / s) • P₁ + (α₂ / s) • P₂) ∈ H :=
          hConvH hP0 hw hα₀ (le_of_lt hs_pos) (by dsimp [s]; linarith)
        have hEq : α₀ • P₀ + s • ((α₁ / s) • P₁ + (α₂ / s) • P₂) =
            α₀ • P₀ + α₁ • P₁ + α₂ • P₂ := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne,
              mul_div_cancel₀ _ hs_ne, add_assoc]
        rwa [← hEq]

  have hCont_rhoTri2 : Continuous (fun c : R3 => srbRhoTri (c 0) (c 1)) := by
    unfold srbRhoTri
    exact (continuous_const.sub (continuous_const.mul (hCont_coord 0))).max
      ((continuous_const.sub (continuous_const.mul (hCont_coord 1))).max
        ((continuous_const.mul ((hCont_coord 0).add (hCont_coord 1))).sub continuous_const))

  have hRhoTri_le1 : ∀ u0 u1 : ℝ,
      srbRhoTri u0 u1 ≤ 1 ↔ (0 ≤ u0 ∧ 0 ≤ u1 ∧ u0 + u1 ≤ 1) := by
    intro u0 u1
    dsimp only [srbRhoTri]
    rw [max_le_iff, max_le_iff]
    exact ⟨fun ⟨h0, h1, h2⟩ => ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h0, h1, h2⟩ => ⟨by linarith, by linarith, by linarith⟩⟩

  have hRhoTri_eq1 : ∀ u0 u1 : ℝ,
      srbRhoTri u0 u1 = 1 ↔
        (0 ≤ u0 ∧ 0 ≤ u1 ∧ u0 + u1 ≤ 1 ∧ (u0 = 0 ∨ u1 = 0 ∨ u0 + u1 = 1)) := by
    intro u0 u1
    constructor
    · intro h
      obtain ⟨h0, h1, h2⟩ := (hRhoTri_le1 u0 u1).mp (le_of_eq h)
      refine ⟨h0, h1, h2, ?_⟩
      by_contra hne
      push Not at hne
      have hlt0 : 0 < u0 := lt_of_le_of_ne h0 hne.1.symm
      have hlt1 : 0 < u1 := lt_of_le_of_ne h1 hne.2.1.symm
      have hlt2 : u0 + u1 < 1 := lt_of_le_of_ne h2 hne.2.2
      have hlt_rho : srbRhoTri u0 u1 < 1 := by
        dsimp only [srbRhoTri]
        exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
      linarith
    · rintro ⟨h0, h1, h2, hbdry⟩
      have hle : srbRhoTri u0 u1 ≤ 1 := (hRhoTri_le1 u0 u1).mpr ⟨h0, h1, h2⟩
      have hge : 1 ≤ srbRhoTri u0 u1 := by
        dsimp only [srbRhoTri]
        rcases hbdry with rfl | rfl | hsum
        · exact le_trans (by norm_num) (le_max_left _ _)
        · exact le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _))
        · rw [hsum]
          exact le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact le_antisymm hle hge

  
  have hCbic_bounds : ∀ x ∈ C_bic, 3 / 4 ≤ srbCubeNorm x ∧ srbCubeNorm x ≤ 5 / 4 := by
    intro x hx
    exact ⟨not_lt.mp ((hOpenCube_iff (3 / 4) x).not.mp hx.2),
      (hClosedCube_iff (5 / 4) x).mp hx.1⟩
  have hCbic_proj_bdry : ∀ x ∈ C_bic,
      (srbCubeNorm x)⁻¹ • x ∈ closedCube3 1 \ openCube3 1 := by
    intro x hx
    obtain ⟨hlo, _⟩ := hCbic_bounds x hx
    have hpos : 0 < srbCubeNorm x := by linarith
    have hne : srbCubeNorm x ≠ 0 := ne_of_gt hpos
    rw [hCubeBdry_iff 1, hCubeNorm_smul _ (inv_nonneg.mpr (le_of_lt hpos)) x,
      inv_mul_cancel₀ hne]

  have hCont_piBic : ContinuousOn (srbPiBic Ψ_star) C_bic := by
    have hCont_proj1 : ContinuousOn (fun x : R3 => (srbCubeNorm x)⁻¹ • x) C_bic :=
      (hCont_cubeNorm.continuousOn.inv₀
        (fun x hx => ne_of_gt (by linarith [(hCbic_bounds x hx).1]))).smul
        continuous_id.continuousOn
    have hMaps_proj1 : Set.MapsTo (fun x : R3 => (srbCubeNorm x)⁻¹ • x) C_bic (closedCube3 1) :=
      fun x hx => (hCbic_proj_bdry x hx).1
    exact (hCont_Ψstar.comp hCont_proj1 hMaps_proj1).prodMk
      ((continuous_const.mul hCont_cubeNorm).sub continuous_const).continuousOn

  have hMaps_piBic : Set.MapsTo (srbPiBic Ψ_star) C_bic
      (F_surf ×ˢ Set.Icc (1 / 2 : ℝ) (3 / 2)) := by
    intro x hx
    obtain ⟨hlo, hhi⟩ := hCbic_bounds x hx
    refine ⟨?_, ⟨by dsimp [srbPiBic]; linarith, by dsimp [srbPiBic]; linarith⟩⟩
    dsimp only [srbPiBic]
    rw [← hImg_Ψstar_bdry]
    exact Set.mem_image_of_mem _ (hCbic_proj_bdry x hx)

  have hPiBic_left : ∀ x ∈ C_bic,
      srbPiBicInv Ψ_star_inv (srbPiBic Ψ_star x).1 (srbPiBic Ψ_star x).2 = x ∧
      (x ∈ O_bic ↔ (srbPiBic Ψ_star x).2 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)) ∧
      (x ∈ closedCube3 1 \ openCube3 1 ↔ (srbPiBic Ψ_star x).2 = 1) ∧
      (x ∈ closedCube3 1 \ openCube3 1 → (srbPiBic Ψ_star x).1 = Ψ_star x) ∧
      (x ∈ closedCube3 1 \ openCube3 (3 / 4) ↔ (srbPiBic Ψ_star x).2 ∈ Set.Icc (1 / 2 : ℝ) 1) ∧
      (x ∈ closedCube3 (5 / 4) \ openCube3 1 ↔ (srbPiBic Ψ_star x).2 ∈ Set.Icc 1 (3 / 2)) := by
    intro x hx
    obtain ⟨hlo, _⟩ := hCbic_bounds x hx
    have hne : srbCubeNorm x ≠ 0 := by linarith
    have hx_hat : (srbCubeNorm x)⁻¹ • x ∈ closedCube3 1 := (hCbic_proj_bdry x hx).1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [srbPiBicInv, srbPiBic]
      rw [hLeft_Ψstar _ hx_hat, smul_smul]
      have hsc : ((2 * srbCubeNorm x - 1 + 1) / 2) * (srbCubeNorm x)⁻¹ = 1 := by
        field_simp [hne]; ring
      rw [hsc, one_smul]
    · dsimp only [O_bic, srbPiBic]
      rw [Set.mem_sdiff, hOpenCube_iff, hClosedCube_iff, not_le, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
    · dsimp only [srbPiBic]
      rw [hCubeBdry_iff]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    · intro hx1
      have hr1 : srbCubeNorm x = 1 := (hCubeBdry_iff 1 x).mp hx1
      dsimp only [srbPiBic]
      rw [hr1, inv_one, one_smul]
    · dsimp only [srbPiBic]
      rw [Set.mem_sdiff, hClosedCube_iff, hOpenCube_iff, not_lt, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
    · dsimp only [srbPiBic]
      rw [Set.mem_sdiff, hClosedCube_iff, hOpenCube_iff, not_lt, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

  have hPiBic_right : ∀ y₀ ∈ F_surf, ∀ s ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      srbPiBicInv Ψ_star_inv y₀ s ∈ C_bic ∧
      srbPiBic Ψ_star (srbPiBicInv Ψ_star_inv y₀ s) = (y₀, s) := by
    intro y₀ hy₀ s ⟨hs1, hs2⟩
    rw [← hImg_Ψstar_bdry] at hy₀
    obtain ⟨x₀, hx₀_bdry, rfl⟩ := hy₀
    have hx₀_inv : Ψ_star_inv (Ψ_star x₀) = x₀ := hLeft_Ψstar x₀ hx₀_bdry.1
    have hx₀_norm : srbCubeNorm x₀ = 1 := (hCubeBdry_iff 1 x₀).mp hx₀_bdry
    let c : ℝ := (s + 1) / 2
    have hc_lo : 3 / 4 ≤ c := by dsimp [c]; linarith
    have hc_hi : c ≤ 5 / 4 := by dsimp [c]; linarith
    have hc_nn : 0 ≤ c := by linarith
    have hc_ne : c ≠ 0 := by linarith
    have hnorm_inv : srbCubeNorm (srbPiBicInv Ψ_star_inv (Ψ_star x₀) s) = c := by
      dsimp only [srbPiBicInv]
      rw [hx₀_inv, hCubeNorm_smul c hc_nn x₀, hx₀_norm, mul_one]
    refine ⟨⟨(hClosedCube_iff (5 / 4) _).mpr (by linarith),
        by rw [hOpenCube_iff, not_lt]; linarith⟩, ?_⟩
    dsimp only [srbPiBic]
    rw [hnorm_inv]
    dsimp only [srbPiBicInv]
    rw [hx₀_inv, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    exact Prod.ext rfl (by dsimp [c]; ring)

  
  have hFsurf_sub_Rstar : F_surf ⊆ R_star := by
    rintro y₀ ((hy1 | hy2) | hy3)
    · rw [← hInter_Rbdry] at hy1; exact hy1.1
    · exact hy2.2
    · exact hy3.2

  have hF1_iff_hat : ∀ y₀ : R3,
      y₀ ∈ F₁ ↔ (y₀ ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) ∧
        1 ≤ srbRhoHatPlus B₀ B₁ B₂ y₀) := by
    intro y₀
    dsimp only [F₁]
    rw [Set.mem_sdiff]
    exact ⟨fun ⟨hy, hnot⟩ => ⟨hy, not_lt.mp (mt ((hCubeBdry18_props y₀ hy).1).mp hnot)⟩,
      fun ⟨hy, hge⟩ => ⟨hy, fun htri => not_lt.mpr hge (((hCubeBdry18_props y₀ hy).1).mpr htri)⟩⟩

  have hRelOpenM_iff : ∀ y₀ ∈ Δ_top,
      y₀ ∈ wtRelOpenTri3 M_b0 M_b1 M_b2 ↔
        ∃ u0 u1 : ℝ, 0 < u0 ∧ 0 < u1 ∧ u0 + u1 < 1 ∧ Ψ_in y₀ = srbBetaIn u0 u1 := by
    intro y₀ hy₀_Δ
    constructor
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩
      let u : R3 := BraidClosure.mkR3 α₁ α₂ 1
      have hu_mod : u ∈ D_prism_model :=
        ⟨le_of_lt hα₁, le_of_lt hα₂, by change α₁ + α₂ ≤ 1; linarith, zero_le_one, le_rfl⟩
      obtain ⟨h1, h2⟩ := hΨprism_1 u hu_mod rfl
      have hy_eq : Ψ_prism u = α₀ • M_b0 + α₁ • M_b1 + α₂ • M_b2 := by
        rw [h1, hMk0, hMk1, show 1 - α₁ - α₂ = α₀ by linarith]
      refine ⟨α₁, α₂, hα₁, hα₂, by linarith, ?_⟩
      rw [← hy_eq, h2]; rfl
    · rintro ⟨u0, u1, hu0, hu1, hu01, hpsi_eq⟩
      let u : R3 := BraidClosure.mkR3 u0 u1 1
      have hu_mod : u ∈ D_prism_model :=
        ⟨le_of_lt hu0, le_of_lt hu1, le_of_lt hu01, zero_le_one, le_rfl⟩
      obtain ⟨h1, h2⟩ := hΨprism_1 u hu_mod rfl
      have hu_tri : Ψ_prism u ∈ wtRelOpenTri3 M_b0 M_b1 M_b2 :=
        ⟨1 - u0 - u1, u0, u1, by linarith, hu0, hu1, by ring, by rw [h1]; rfl⟩
      have hu_conv : Ψ_prism u ∈ convexHull ℝ ({M_b0, M_b1, M_b2} : Set R3) :=
        (hConvHull3 M_b0 M_b1 M_b2 (Ψ_prism u)).mpr
          ⟨1 - u0 - u1, u0, u1, by linarith, le_of_lt hu0, le_of_lt hu1, by ring,
            by rw [h1]; rfl⟩
      have hu_Δ : Ψ_prism u ∈ Δ_top := by
        rw [← hInter_ΔP] at hu_conv; exact hu_conv.1
      have hy_eq : y₀ = Ψ_prism u := by
        calc y₀ = Ψ_in_inv (Ψ_in y₀) := (hLeft_Ψin y₀ hy₀_Δ).symm
          _ = Ψ_in_inv (srbBetaIn u0 u1) := by rw [hpsi_eq]
          _ = Ψ_in_inv (Ψ_in (Ψ_prism u)) := by rw [h2]; rfl
          _ = Ψ_prism u := hLeft_Ψin (Ψ_prism u) hu_Δ
      rwa [hy_eq]

  have hF3_hat_ge1 : ∀ y₀ ∈ F₃,
      Ψ_in y₀ ∈ wtBdryHomTet (1 / 4) ∧ 1 ≤ srbRhoHatIn (Ψ_in y₀) := by
    intro y₀ hy₀
    have hy_Δ : y₀ ∈ Δ_top := hy₀.1
    have hy_diff : y₀ ∈ (Δ_top \ interior Δ_top) \ wtRelOpenTri3 M_b0 M_b1 M_b2 := by
      rwa [← hInter_ΔR]
    have hq_bdry : Ψ_in y₀ ∈ wtBdryHomTet (1 / 4) := by
      rw [← hImg_Ψin_bdry]; exact Set.mem_image_of_mem _ hy_diff.1
    refine ⟨hq_bdry, not_lt.mp (fun hlt => ?_)⟩
    obtain ⟨u0, u1, hu0, hu1, hu01, hq_eq⟩ := ((hTetBdry14_props (Ψ_in y₀) hq_bdry).1).mp hlt
    exact hy_diff.2 ((hRelOpenM_iff y₀ hy_Δ).mpr ⟨u0, u1, hu0, hu1, hu01, hq_eq⟩)

  have hF3_of_hat_ge1 : ∀ q₀ ∈ wtBdryHomTet (1 / 4),
      1 ≤ srbRhoHatIn q₀ → Ψ_in_inv q₀ ∈ F₃ := by
    intro q₀ hq₀ hge
    have hq_img : q₀ ∈ Ψ_in '' (Δ_top \ interior Δ_top) := by rwa [hImg_Ψin_bdry]
    obtain ⟨y', hy'_bdry, hy'_eq⟩ := hq_img
    have hinv_eq : Ψ_in_inv q₀ = y' := by rw [← hy'_eq, hLeft_Ψin y' hy'_bdry.1]
    dsimp only [F₃]
    rw [hInter_ΔR, hinv_eq]
    refine ⟨hy'_bdry, fun htri => ?_⟩
    obtain ⟨u0, u1, hu0, hu1, hu01, hpsi⟩ := (hRelOpenM_iff y' hy'_bdry.1).mp htri
    rw [hy'_eq] at hpsi
    have hlt : srbRhoHatIn q₀ < 1 :=
      ((hTetBdry14_props q₀ hq₀).1).mpr ⟨u0, u1, hu0, hu1, hu01, hpsi⟩
    linarith

  let F₁_near : Set R3 := {y₀ ∈ F₁ | srbRhoHatPlus B₀ B₁ B₂ y₀ ≤ 5 / 4}
  let F₃_near : Set R3 := {y₀ ∈ F₃ | srbRhoHatIn (Ψ_in y₀) ≤ 5 / 4}

  have hClosed_F1 : IsClosed F₁ := by
    rw [← hInter_Rbdry]
    exact hClosed_Rstar.inter ((hClosedCube (1 / 8)).sdiff (hOpenCube (1 / 8)))
  have hClosed_F2 : IsClosed F₂ := hClosed_Pprism.inter hClosed_Rstar
  have hClosed_F3 : IsClosed F₃ := hClosed_Δtop.inter hClosed_Rstar

  have hClosed_F1far : IsClosed F₁_far := by
    have hEq : F₁_far = F₁ ∩ {y₀ : R3 | 9 / 8 ≤ srbRhoHatPlus B₀ B₁ B₂ y₀} := rfl
    rw [hEq]
    exact hClosed_F1.inter (isClosed_le continuous_const hCont_rhoHatPlus)
  have hClosed_F1near : IsClosed F₁_near := by
    have hEq : F₁_near = F₁ ∩ {y₀ : R3 | srbRhoHatPlus B₀ B₁ B₂ y₀ ≤ 5 / 4} := rfl
    rw [hEq]
    exact hClosed_F1.inter (isClosed_le hCont_rhoHatPlus continuous_const)

  have hCont_hatIn_F3 : ContinuousOn (fun y₀ : R3 => srbRhoHatIn (Ψ_in y₀)) F₃ :=
    hCont_rhoHatIn.comp_continuousOn (hCont_Ψin.mono Set.inter_subset_left)

  have hClosed_F3far : IsClosed F₃_far := by
    have hEq : F₃_far = F₃ ∩ (fun y₀ : R3 => srbRhoHatIn (Ψ_in y₀)) ⁻¹' Set.Ici (9 / 8) := rfl
    rw [hEq]
    exact hCont_hatIn_F3.preimage_isClosed_of_isClosed hClosed_F3 isClosed_Ici
  have hClosed_F3near : IsClosed F₃_near := by
    have hEq : F₃_near = F₃ ∩ (fun y₀ : R3 => srbRhoHatIn (Ψ_in y₀)) ⁻¹' Set.Iic (5 / 4) := rfl
    rw [hEq]
    exact hCont_hatIn_F3.preimage_isClosed_of_isClosed hClosed_F3 isClosed_Iic

  have hClosed_Fnear : IsClosed F_near :=
    (hClosed_F1near.union hClosed_F2).union hClosed_F3near

  have hFsurf_union : F_surf = F₁_far ∪ F_near ∪ F₃_far := by
    ext y₀
    constructor
    · rintro ((hy1 | hy2) | hy3)
      · by_cases hle : srbRhoHatPlus B₀ B₁ B₂ y₀ ≤ 5 / 4
        · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨hy1, hle⟩)))
        · exact Or.inl (Or.inl ⟨hy1, by linarith⟩)
      · exact Or.inl (Or.inr (Or.inl (Or.inr hy2)))
      · by_cases hle : srbRhoHatIn (Ψ_in y₀) ≤ 5 / 4
        · exact Or.inl (Or.inr (Or.inr ⟨hy3, hle⟩))
        · exact Or.inr ⟨hy3, by linarith⟩
    · rintro ((hy1f | ((hy1n | hy2) | hy3n)) | hy3f)
      · exact Or.inl (Or.inl hy1f.1)
      · exact Or.inl (Or.inl hy1n.1)
      · exact Or.inl (Or.inr hy2)
      · exact Or.inr hy3n.1
      · exact Or.inr hy3f.1

  have hDisj_F1_F3 : Disjoint F₁ F₃ := by
    rw [Set.disjoint_left]
    intro y₀ hy1 hy3
    exact hy1.1.2 (hΔtop_sub18 hy3.1)

  have hDisj_F13far : Disjoint F₁_far F₃_far :=
    hDisj_F1_F3.mono (fun _ hy => hy.1) (fun _ hy => hy.1)
  have hDisj_F13near : Disjoint F₁_near F₃_near :=
    hDisj_F1_F3.mono (fun _ hy => hy.1) (fun _ hy => hy.1)

  
  let C₁ : Set R3 := {c ∈ C_near_surf | c 2 = -(3 / 2 : ℝ)}
  let C₂ : Set R3 := {c ∈ C_near_surf | srbRhoTri (c 0) (c 1) = 1}
  let C₃ : Set R3 := {c ∈ C_near_surf | c 2 = (3 / 2 : ℝ)}

  have hClosed_Cnear : IsClosed C_near_surf := by
    have hEq : C_near_surf =
        {c : R3 | 1 ≤ srbRhoTri (c 0) (c 1)} ∩
        ({c : R3 | srbRhoTri (c 0) (c 1) ≤ 5 / 4} ∩
         ({c : R3 | |c 2| ≤ 3 / 2} ∩
          ({c : R3 | srbRhoTri (c 0) (c 1) = 1} ∪ {c : R3 | |c 2| = 3 / 2}))) := by
      ext c; simp [C_near_surf]
    rw [hEq]
    exact (isClosed_le continuous_const hCont_rhoTri2).inter
      ((isClosed_le hCont_rhoTri2 continuous_const).inter
        ((isClosed_le (hCont_coord 2).abs continuous_const).inter
          ((isClosed_eq hCont_rhoTri2 continuous_const).union
            (isClosed_eq (hCont_coord 2).abs continuous_const))))
  have hClosed_C1 : IsClosed C₁ :=
    hClosed_Cnear.inter (isClosed_eq (hCont_coord 2) continuous_const)
  have hClosed_C2 : IsClosed C₂ :=
    hClosed_Cnear.inter (isClosed_eq hCont_rhoTri2 continuous_const)
  have hClosed_C3 : IsClosed C₃ :=
    hClosed_Cnear.inter (isClosed_eq (hCont_coord 2) continuous_const)

  have hCnear_union : C_near_surf = C₁ ∪ C₂ ∪ C₃ := by
    ext c
    constructor
    · intro hc
      rcases hc.2.2.2 with hrho1 | habs
      · exact Or.inl (Or.inr ⟨hc, hrho1⟩)
      · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 2)).mp habs with hc3 | hc1
        · exact Or.inr ⟨hc, hc3⟩
        · exact Or.inl (Or.inl ⟨hc, hc1⟩)
    · rintro ((hc | hc) | hc) <;> exact hc.1

  let J_1 : R3 → R3 := fun c => srbBetaPlus B₀ B₁ B₂ (c 0) (c 1)
  let J_2 : R3 → R3 := fun c => Ψ_prism (BraidClosure.mkR3 (c 0) (c 1) ((c 2 + 3 / 2) / 3))
  let J_3 : R3 → R3 := fun c => Ψ_in_inv (srbBetaIn (c 0) (c 1))
  obtain ⟨J_near, hJnear_def⟩ : ∃ J_near : R3 → R3,
      ∀ c, J_near c = if c 2 = -(3 / 2 : ℝ) then J_1 c
                      else if c 2 = (3 / 2 : ℝ) then J_3 c
                      else J_2 c := ⟨_, fun _ => rfl⟩

  let K_1 : R3 → R3 := fun y₀ =>
    BraidClosure.mkR3 (srbUPlus B₀ B₁ B₂ y₀).1 (srbUPlus B₀ B₁ B₂ y₀).2 (-(3 / 2 : ℝ))
  let K_2 : R3 → R3 := fun y₀ =>
    BraidClosure.mkR3 (Ψ_prism_inv y₀ 0) (Ψ_prism_inv y₀ 1) (3 * Ψ_prism_inv y₀ 2 - 3 / 2)
  let K_3 : R3 → R3 := fun y₀ =>
    BraidClosure.mkR3 (srbUIn (Ψ_in y₀)).1 (srbUIn (Ψ_in y₀)).2 (3 / 2 : ℝ)
  obtain ⟨J_near_inv, hJinv_def⟩ : ∃ J_near_inv : R3 → R3,
      ∀ y₀, J_near_inv y₀ = if y₀ ∈ F₁_near then K_1 y₀
                            else if y₀ ∈ F₂ then K_2 y₀
                            else K_3 y₀ := ⟨_, fun _ => rfl⟩

  
  have hEqOn_J1 : Set.EqOn J_near J_1 C₁ := by
    intro c hc; rw [hJnear_def, ite_eq_left_iff]; exact fun h => absurd hc.2 h
  have hEqOn_J3 : Set.EqOn J_near J_3 C₃ := by
    intro c hc; rw [hJnear_def, hc.2]
    norm_num
  have hEqOn_J2 : Set.EqOn J_near J_2 C₂ := by
    intro c hc
    obtain ⟨hc0, hc1, hc01, _⟩ := (hRhoTri_eq1 (c 0) (c 1)).mp hc.2
    rw [hJnear_def]
    by_cases hbot : c 2 = -(3 / 2 : ℝ)
    · simp only [hbot, ↓reduceIte]
      let u : R3 := BraidClosure.mkR3 (c 0) (c 1) ((c 2 + 3 / 2) / 3)
      have hu2 : u 2 = 0 := by change (c 2 + 3 / 2) / 3 = 0; rw [hbot]; norm_num
      have hu_mod : u ∈ D_prism_model :=
        ⟨hc0, hc1, hc01, by rw [hu2], by rw [hu2]; exact zero_le_one⟩
      have hp := hΨprism_0 u hu_mod hu2
      dsimp only [J_1, J_2, srbBetaPlus]
      exact hp.symm
    · simp only [hbot, ↓reduceIte]
      by_cases htop : c 2 = (3 / 2 : ℝ)
      · simp only [htop, ↓reduceIte]
        let u : R3 := BraidClosure.mkR3 (c 0) (c 1) ((c 2 + 3 / 2) / 3)
        have hu2 : u 2 = 1 := by change (c 2 + 3 / 2) / 3 = 1; rw [htop]; norm_num
        have hu_mod : u ∈ D_prism_model :=
          ⟨hc0, hc1, hc01, by rw [hu2]; exact zero_le_one, by rw [hu2]⟩
        obtain ⟨hp1, hp2⟩ := hΨprism_1 u hu_mod hu2
        have hu_conv : Ψ_prism u ∈ convexHull ℝ ({M_b0, M_b1, M_b2} : Set R3) :=
          (hConvHull3 M_b0 M_b1 M_b2 (Ψ_prism u)).mpr
            ⟨1 - c 0 - c 1, c 0, c 1, by linarith, hc0, hc1, by ring, hp1⟩
        have hu_Δ : Ψ_prism u ∈ Δ_top := by
          rw [← hInter_ΔP] at hu_conv; exact hu_conv.1
        dsimp only [J_2, J_3]
        change Ψ_in_inv (srbBetaIn (c 0) (c 1)) = Ψ_prism u
        have hp2' : Ψ_in (Ψ_prism u) = srbBetaIn (c 0) (c 1) := hp2
        rw [← hp2', hLeft_Ψin (Ψ_prism u) hu_Δ]
      · simp only [htop, ↓reduceIte]
  clear hJnear_def

  have hCont_J1 : ContinuousOn J_1 C₁ :=
    (hCont_betaPlus.comp ((hCont_coord 0).prodMk (hCont_coord 1))).continuousOn
  have hCont_J2 : ContinuousOn J_2 C₂ := by
    have hCont_g2 : Continuous (fun c : R3 =>
        BraidClosure.mkR3 (c 0) (c 1) ((c 2 + 3 / 2) / 3)) :=
      hCont_mkR3 (hCont_coord 0) (hCont_coord 1)
        (((hCont_coord 2).add continuous_const).div_const 3)
    refine hCont_Ψprism.comp hCont_g2.continuousOn (fun c hc => ?_)
    obtain ⟨hc0, hc1, hc01, _⟩ := (hRhoTri_eq1 (c 0) (c 1)).mp hc.2
    obtain ⟨hc2_lo, hc2_hi⟩ := abs_le.mp hc.1.2.2.1
    exact ⟨hc0, hc1, hc01,
      by change 0 ≤ (c 2 + 3 / 2) / 3; linarith,
      by change (c 2 + 3 / 2) / 3 ≤ 1; linarith⟩
  have hCont_J3 : ContinuousOn J_3 C₃ := by
    have hCont_g3 : Continuous (fun c : R3 => srbBetaIn (c 0) (c 1)) :=
      hCont_betaIn.comp ((hCont_coord 0).prodMk (hCont_coord 1))
    refine hCont_Ψin_inv.comp hCont_g3.continuousOn (fun c hc => ?_)
    exact (hBeta_props (c 0) (c 1) hc.1.2.1).2.2.2.1.1

  have hCont_Jnear : ContinuousOn J_near C_near_surf := by
    rw [hCnear_union]
    exact ((hCont_J1.congr hEqOn_J1).union_of_isClosed
      (hCont_J2.congr hEqOn_J2) hClosed_C1 hClosed_C2).union_of_isClosed
      (hCont_J3.congr hEqOn_J3) (hClosed_C1.union hClosed_C2) hClosed_C3

  
  have hPbdry_beta : ∀ y₀ : R3,
      y₀ ∈ P_prism → y₀ ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) →
      ∃ α₁ α₂ : ℝ, 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₁ + α₂ ≤ 1 ∧
        y₀ = srbBetaPlus B₀ B₁ B₂ α₁ α₂ ∧
        Ψ_prism_inv y₀ = BraidClosure.mkR3 α₁ α₂ 0 := by
    intro y₀ hyP hyB
    have hy_conv : y₀ ∈ convexHull ℝ ({B'₀, B'₁, B'₂} : Set R3) := by
      rw [← hInter_Pbdry]; exact ⟨hyP, hyB⟩
    obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩ := (hConvHull3 B'₀ B'₁ B'₂ y₀).mp hy_conv
    let u_p : R3 := BraidClosure.mkR3 α₁ α₂ 0
    have hu_mod : u_p ∈ D_prism_model :=
      ⟨hα₁, hα₂, by change α₁ + α₂ ≤ 1; linarith, le_rfl, zero_le_one⟩
    have hp0 : Ψ_prism u_p = α₀ • B'₀ + α₁ • B'₁ + α₂ • B'₂ := by
      rw [hΨprism_0 u_p hu_mod rfl, hMk0, hMk1, show 1 - α₁ - α₂ = α₀ by linarith]
    refine ⟨α₁, α₂, hα₁, hα₂, by linarith, ?_, ?_⟩
    · dsimp only [srbBetaPlus]
      rw [show 1 - α₁ - α₂ = α₀ by linarith]
    · rw [← hp0, hLeft_Ψprism u_p hu_mod]

  have hΔP_beta : ∀ y₀ : R3,
      y₀ ∈ Δ_top → y₀ ∈ P_prism →
      ∃ α₁ α₂ : ℝ, 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₁ + α₂ ≤ 1 ∧
        Ψ_in y₀ = srbBetaIn α₁ α₂ ∧
        Ψ_prism_inv y₀ = BraidClosure.mkR3 α₁ α₂ 1 := by
    intro y₀ hyΔ hyP
    have hy_conv : y₀ ∈ convexHull ℝ ({M_b0, M_b1, M_b2} : Set R3) := by
      rw [← hInter_ΔP]; exact ⟨hyΔ, hyP⟩
    obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩ := (hConvHull3 M_b0 M_b1 M_b2 y₀).mp hy_conv
    let u_p : R3 := BraidClosure.mkR3 α₁ α₂ 1
    have hu_mod : u_p ∈ D_prism_model :=
      ⟨hα₁, hα₂, by change α₁ + α₂ ≤ 1; linarith, zero_le_one, le_rfl⟩
    obtain ⟨hp1, hp2⟩ := hΨprism_1 u_p hu_mod rfl
    have hp1' : Ψ_prism u_p = α₀ • M_b0 + α₁ • M_b1 + α₂ • M_b2 := by
      rw [hp1, hMk0, hMk1, show 1 - α₁ - α₂ = α₀ by linarith]
    refine ⟨α₁, α₂, hα₁, hα₂, by linarith, ?_, ?_⟩
    · rw [← hp1', hp2]; rfl
    · rw [← hp1', hLeft_Ψprism u_p hu_mod]

  have hEqOn_K1 : Set.EqOn J_near_inv K_1 F₁_near := by
    intro y₀ hy; rw [hJinv_def]; simp only [hy, ↓reduceIte]
  have hEqOn_K2 : Set.EqOn J_near_inv K_2 F₂ := by
    intro y₀ hy; rw [hJinv_def]
    by_cases h1 : y₀ ∈ F₁_near
    · simp only [h1, ↓reduceIte]
      obtain ⟨α₁, α₂, hα₁, hα₂, hα12, hy_beta, hinv_p⟩ := hPbdry_beta y₀ hy.1 h1.1.1
      have hrho54 : srbRhoTri α₁ α₂ ≤ 5 / 4 :=
        le_trans ((hRhoTri_le1 α₁ α₂).mpr ⟨hα₁, hα₂, hα12⟩) (by norm_num)
      have huP : srbUPlus B₀ B₁ B₂ y₀ = (α₁, α₂) := by
        rw [hy_beta]; exact (hBeta_props α₁ α₂ hrho54).2.1
      dsimp only [K_1, K_2]
      rw [huP, hinv_p, hMk0, hMk1, hMk2]
      norm_num
    · simp only [h1, hy, ↓reduceIte]
  have hEqOn_K3 : Set.EqOn J_near_inv K_3 F₃_near := by
    intro y₀ hy; rw [hJinv_def]
    have hn1 : y₀ ∉ F₁_near := Set.disjoint_right.mp hDisj_F13near hy
    simp only [hn1, ↓reduceIte]
    by_cases h2 : y₀ ∈ F₂
    · simp only [h2, ↓reduceIte]
      obtain ⟨α₁, α₂, hα₁, hα₂, hα12, hpsi_beta, hinv_p⟩ := hΔP_beta y₀ hy.1.1 h2.1
      have hrho54 : srbRhoTri α₁ α₂ ≤ 5 / 4 :=
        le_trans ((hRhoTri_le1 α₁ α₂).mpr ⟨hα₁, hα₂, hα12⟩) (by norm_num)
      have huI : srbUIn (Ψ_in y₀) = (α₁, α₂) := by
        rw [hpsi_beta]; exact (hBeta_props α₁ α₂ hrho54).2.2.2.2.1
      dsimp only [K_2, K_3]
      rw [hinv_p, huI, hMk0, hMk1, hMk2]
      norm_num
    · simp only [h2, ↓reduceIte]
  clear hJinv_def

  have hCont_K1 : ContinuousOn K_1 F₁_near := by
    change ContinuousOn
      (fun y₀ : R3 => BraidClosure.mkR3 ((srbUPlus B₀ B₁ B₂ y₀).1) ((srbUPlus B₀ B₁ B₂ y₀).2) (-(3 / 2 : ℝ)))
      F₁_near
    exact (hCont_mkR3 (continuous_fst.comp hCont_uPlus) (continuous_snd.comp hCont_uPlus)
      continuous_const).continuousOn
  have hCont_K2 : ContinuousOn K_2 F₂ := by
    have hCont_g : Continuous (fun u : R3 => BraidClosure.mkR3 (u 0) (u 1) (3 * u 2 - 3 / 2)) :=
      hCont_mkR3 (hCont_coord 0) (hCont_coord 1)
        ((continuous_const.mul (hCont_coord 2)).sub continuous_const)
    exact hCont_g.comp_continuousOn (hCont_Ψprism_inv.mono Set.inter_subset_left)
  have hCont_K3 : ContinuousOn K_3 F₃_near := by
    have hCont_g : Continuous (fun q : R3 => BraidClosure.mkR3 (srbUIn q).1 (srbUIn q).2 (3 / 2)) :=
      hCont_mkR3 (continuous_fst.comp hCont_uIn) (continuous_snd.comp hCont_uIn) continuous_const
    exact hCont_g.comp_continuousOn (hCont_Ψin.mono (fun _ hy => hy.1.1))

  have hCont_Jnear_inv : ContinuousOn J_near_inv F_near :=
    ((hCont_K1.congr hEqOn_K1).union_of_isClosed
      (hCont_K2.congr hEqOn_K2) hClosed_F1near hClosed_F2).union_of_isClosed
      (hCont_K3.congr hEqOn_K3) (hClosed_F1near.union hClosed_F2) hClosed_F3near

  
  have hPiece1_fwd : ∀ c ∈ C₁, J_1 c ∈ F₁_near ∧ K_1 (J_1 c) = c := by
    intro c hc
    obtain ⟨hbdry, huP, hrhP, _, _, _⟩ := hBeta_props (c 0) (c 1) hc.1.2.1
    have hge1 : 1 ≤ srbRhoHatPlus B₀ B₁ B₂ (J_1 c) := by
      dsimp only [J_1]; rw [hrhP]; exact hc.1.1
    have hle54 : srbRhoHatPlus B₀ B₁ B₂ (J_1 c) ≤ 5 / 4 := by
      dsimp only [J_1]; rw [hrhP]; exact hc.1.2.1
    refine ⟨⟨(hF1_iff_hat (J_1 c)).mpr ⟨hbdry, hge1⟩, hle54⟩, ?_⟩
    dsimp only [K_1, J_1]
    rw [huP, ← hc.2]
    exact hMkR3_eta c

  have hPiece2_fwd : ∀ c ∈ C₂, J_2 c ∈ F₂ ∧ K_2 (J_2 c) = c := by
    intro c hc
    obtain ⟨hc0, hc1, hc01, hrim⟩ := (hRhoTri_eq1 (c 0) (c 1)).mp hc.2
    obtain ⟨hc2_lo, hc2_hi⟩ := abs_le.mp hc.1.2.2.1
    let u : R3 := BraidClosure.mkR3 (c 0) (c 1) ((c 2 + 3 / 2) / 3)
    have hu_mod : u ∈ D_prism_model :=
      ⟨hc0, hc1, hc01,
        by change 0 ≤ (c 2 + 3 / 2) / 3; linarith,
        by change (c 2 + 3 / 2) / 3 ≤ 1; linarith⟩
    have hJ2_F2 : J_2 c ∈ F₂ := by
      dsimp only [F₂, J_2]
      rw [hInter_PR]
      exact ⟨u, hu_mod, hrim, rfl⟩
    refine ⟨hJ2_F2, ?_⟩
    dsimp only [K_2, J_2]
    rw [hLeft_Ψprism u hu_mod, hMk0, hMk1, hMk2]
    have hz : 3 * ((c 2 + 3 / 2) / 3) - 3 / 2 = c 2 := by ring
    rw [hz]
    exact hMkR3_eta c

  have hPiece3_fwd : ∀ c ∈ C₃, J_3 c ∈ F₃_near ∧ K_3 (J_3 c) = c := by
    intro c hc
    obtain ⟨_, _, _, hbdryIn, huI, hrhIn⟩ := hBeta_props (c 0) (c 1) hc.1.2.1
    let q₀ := srbBetaIn (c 0) (c 1)
    have hge1 : 1 ≤ srbRhoHatIn q₀ := by dsimp [q₀]; rw [hrhIn]; exact hc.1.1
    have hJ3_F3 : J_3 c ∈ F₃ := hF3_of_hat_ge1 q₀ hbdryIn hge1
    have hpsi_J3 : Ψ_in (J_3 c) = q₀ := hRight_Ψin q₀ hbdryIn.1
    have hle54 : srbRhoHatIn (Ψ_in (J_3 c)) ≤ 5 / 4 := by
      rw [hpsi_J3]; dsimp [q₀]; rw [hrhIn]; exact hc.1.2.1
    refine ⟨⟨hJ3_F3, hle54⟩, ?_⟩
    dsimp only [K_3]
    rw [hpsi_J3, huI, ← hc.2]
    exact hMkR3_eta c

  have hPiece1_bwd : ∀ y₀ ∈ F₁_near,
      K_1 y₀ ∈ C₁ ∧ J_1 (K_1 y₀) = y₀ ∧
      srbRhoTri (K_1 y₀ 0) (K_1 y₀ 1) = srbRhoHatPlus B₀ B₁ B₂ y₀ := by
    intro y₀ ⟨hy1, hle54⟩
    obtain ⟨hy_bdry, hge1⟩ := (hF1_iff_hat y₀).mp hy1
    obtain ⟨_, hrho_le54, hbeta_y⟩ := ((hCubeBdry18_props y₀ hy_bdry).2).mp hle54
    let u := srbUPlus B₀ B₁ B₂ y₀
    have hrh_eq : srbRhoTri u.1 u.2 = srbRhoHatPlus B₀ B₁ B₂ y₀ := by
      have h := (hBeta_props u.1 u.2 hrho_le54).2.2.1
      rw [hbeta_y] at h; exact h.symm
    have habs : |(-(3 / 2 : ℝ))| = 3 / 2 := by norm_num
    have hc_C1 : K_1 y₀ ∈ C₁ := by
      refine ⟨⟨?_, ?_, ?_, Or.inr ?_⟩, rfl⟩
      · change 1 ≤ srbRhoTri u.1 u.2; linarith
      · exact hrho_le54
      · change |(-(3 / 2 : ℝ))| ≤ 3 / 2; rw [habs]
      · exact habs
    exact ⟨hc_C1, hbeta_y, hrh_eq⟩

  have hPiece2_bwd : ∀ y₀ ∈ F₂, K_2 y₀ ∈ C₂ ∧ J_2 (K_2 y₀) = y₀ := by
    intro y₀ hy2
    have hy_PR : y₀ ∈ P_prism ∩ R_star := hy2
    rw [hInter_PR] at hy_PR
    obtain ⟨u, hu_mod, hrim, rfl⟩ := hy_PR
    have hinv_u : Ψ_prism_inv (Ψ_prism u) = u := hLeft_Ψprism u hu_mod
    have hrho1 : srbRhoTri (u 0) (u 1) = 1 :=
      (hRhoTri_eq1 (u 0) (u 1)).mpr ⟨hu_mod.1, hu_mod.2.1, hu_mod.2.2.1, hrim⟩
    have habs_le : |3 * u 2 - 3 / 2| ≤ 3 / 2 :=
      abs_le.mpr ⟨by linarith [hu_mod.2.2.2.1], by linarith [hu_mod.2.2.2.2]⟩
    have hc_C2 : K_2 (Ψ_prism u) ∈ C₂ := by
      dsimp only [C₂, C_near_surf, K_2, Set.mem_ofPred_eq]
      rw [hinv_u, hMk0, hMk1, hMk2]
      exact ⟨⟨by linarith, by linarith, habs_le, Or.inl hrho1⟩, hrho1⟩
    refine ⟨hc_C2, ?_⟩
    dsimp only [J_2, K_2]
    rw [hinv_u, hMk0, hMk1, hMk2]
    have hz : (3 * u 2 - 3 / 2 + 3 / 2) / 3 = u 2 := by ring
    rw [hz, hMkR3_eta u]

  have hPiece3_bwd : ∀ y₀ ∈ F₃_near,
      K_3 y₀ ∈ C₃ ∧ J_3 (K_3 y₀) = y₀ ∧
      srbBetaIn (K_3 y₀ 0) (K_3 y₀ 1) = Ψ_in y₀ ∧
      srbRhoTri (K_3 y₀ 0) (K_3 y₀ 1) = srbRhoHatIn (Ψ_in y₀) := by
    intro y₀ ⟨hy3, hle54⟩
    obtain ⟨hq_bdry, hge1⟩ := hF3_hat_ge1 y₀ hy3
    obtain ⟨_, hrho_le54, hbeta_q⟩ := ((hTetBdry14_props (Ψ_in y₀) hq_bdry).2).mp hle54
    let u := srbUIn (Ψ_in y₀)
    have hrh_eq : srbRhoTri u.1 u.2 = srbRhoHatIn (Ψ_in y₀) := by
      have h := (hBeta_props u.1 u.2 hrho_le54).2.2.2.2.2
      rw [hbeta_q] at h; exact h.symm
    have habs : |(3 / 2 : ℝ)| = 3 / 2 := by norm_num
    have hc_C3 : K_3 y₀ ∈ C₃ := by
      refine ⟨⟨?_, ?_, ?_, Or.inr ?_⟩, rfl⟩
      · change 1 ≤ srbRhoTri u.1 u.2; linarith
      · exact hrho_le54
      · change |(3 / 2 : ℝ)| ≤ 3 / 2; rw [habs]
      · exact habs
    have hJ3_eq : J_3 (K_3 y₀) = y₀ := by
      dsimp only [J_3, K_3]
      rw [hMk0, hMk1, hbeta_q]
      exact hLeft_Ψin y₀ hy3.1
    exact ⟨hc_C3, hJ3_eq, hbeta_q, hrh_eq⟩

  have hMaps_Jnear : Set.MapsTo J_near C_near_surf F_near := by
    intro c hc
    rw [hCnear_union] at hc
    rcases hc with (hc1 | hc2) | hc3
    · rw [hEqOn_J1 hc1]; exact Or.inl (Or.inl (hPiece1_fwd c hc1).1)
    · rw [hEqOn_J2 hc2]; exact Or.inl (Or.inr (hPiece2_fwd c hc2).1)
    · rw [hEqOn_J3 hc3]; exact Or.inr (hPiece3_fwd c hc3).1

  have hMaps_Jnear_inv : Set.MapsTo J_near_inv F_near C_near_surf := by
    rintro y₀ ((hy1 | hy2) | hy3)
    · rw [hEqOn_K1 hy1]; exact (hPiece1_bwd y₀ hy1).1.1
    · rw [hEqOn_K2 hy2]; exact (hPiece2_bwd y₀ hy2).1.1
    · rw [hEqOn_K3 hy3]; exact (hPiece3_bwd y₀ hy3).1.1

  have hLeft_Jnear : ∀ c ∈ C_near_surf, J_near_inv (J_near c) = c := by
    intro c hc
    rw [hCnear_union] at hc
    rcases hc with (hc1 | hc2) | hc3
    · obtain ⟨hmem, hinv⟩ := hPiece1_fwd c hc1
      rw [hEqOn_J1 hc1, hEqOn_K1 hmem, hinv]
    · obtain ⟨hmem, hinv⟩ := hPiece2_fwd c hc2
      rw [hEqOn_J2 hc2, hEqOn_K2 hmem, hinv]
    · obtain ⟨hmem, hinv⟩ := hPiece3_fwd c hc3
      rw [hEqOn_J3 hc3, hEqOn_K3 hmem, hinv]

  have hRight_Jnear : ∀ y₀ ∈ F_near, J_near (J_near_inv y₀) = y₀ := by
    rintro y₀ ((hy1 | hy2) | hy3)
    · obtain ⟨hmem, hinv, _⟩ := hPiece1_bwd y₀ hy1
      rw [hEqOn_K1 hy1, hEqOn_J1 hmem, hinv]
    · obtain ⟨hmem, hinv⟩ := hPiece2_bwd y₀ hy2
      rw [hEqOn_K2 hy2, hEqOn_J2 hmem, hinv]
    · obtain ⟨hmem, hinv, _, _⟩ := hPiece3_bwd y₀ hy3
      rw [hEqOn_K3 hy3, hEqOn_J3 hmem, hinv]

  
  have hInter_F1_near : ∀ y₀ ∈ F₁_far ∩ F_near,
      let c := J_near_inv y₀
      9 / 8 ≤ srbRhoTri (c 0) (c 1) ∧ c 2 = -(3 / 2 : ℝ) ∧
        srbBetaPlus B₀ B₁ B₂ (c 0) (c 1) = y₀ := by
    rintro y₀ ⟨⟨hy1, hge98⟩, hy_near⟩
    have hy_1n : y₀ ∈ F₁_near := by
      rcases hy_near with (h1n | h2) | h3n
      · exact h1n
      · exfalso
        obtain ⟨α₁, α₂, hα₁, hα₂, hα12, hy_beta, _⟩ := hPbdry_beta y₀ h2.1 hy1.1
        have hrho1 : srbRhoTri α₁ α₂ ≤ 1 := (hRhoTri_le1 α₁ α₂).mpr ⟨hα₁, hα₂, hα12⟩
        have hrh_eq := (hBeta_props α₁ α₂ (le_trans hrho1 (by norm_num))).2.2.1
        rw [hy_beta, hrh_eq] at hge98
        linarith
      · exact False.elim (Set.disjoint_left.mp hDisj_F1_F3 hy1 h3n.1)
    obtain ⟨hc_C1, hbeta_y, hrh_eq⟩ := hPiece1_bwd y₀ hy_1n
    dsimp only
    rw [hEqOn_K1 hy_1n]
    exact ⟨by linarith, hc_C1.2, hbeta_y⟩

  have hInter_F3_near : ∀ y₀ ∈ F₃_far ∩ F_near,
      let c := J_near_inv y₀
      9 / 8 ≤ srbRhoTri (c 0) (c 1) ∧ c 2 = (3 / 2 : ℝ) ∧
        srbBetaIn (c 0) (c 1) = Ψ_in y₀ := by
    rintro y₀ ⟨⟨hy3, hge98⟩, hy_near⟩
    have hy_3n : y₀ ∈ F₃_near := by
      rcases hy_near with (h1n | h2) | h3n
      · exact False.elim (Set.disjoint_left.mp hDisj_F1_F3 h1n.1 hy3)
      · exfalso
        obtain ⟨α₁, α₂, hα₁, hα₂, hα12, hpsi_beta, _⟩ := hΔP_beta y₀ hy3.1 h2.1
        have hrho1 : srbRhoTri α₁ α₂ ≤ 1 := (hRhoTri_le1 α₁ α₂).mpr ⟨hα₁, hα₂, hα12⟩
        have hrh_eq := (hBeta_props α₁ α₂ (le_trans hrho1 (by norm_num))).2.2.2.2.2
        rw [hpsi_beta, hrh_eq] at hge98
        linarith
      · exact h3n
    obtain ⟨hc_C3, _, hbeta_q, hrh_eq⟩ := hPiece3_bwd y₀ hy_3n
    dsimp only
    rw [hEqOn_K3 hy_3n]
    exact ⟨by linarith, hc_C3.2, hbeta_q⟩

  have hFsurf_bdry_cube : ∀ y₀ ∈ F_surf, y₀ ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) →
      (y₀ ∈ F₁_far ∨
       (y₀ ∈ F_near ∧ (J_near_inv y₀) 2 = -(3 / 2 : ℝ) ∧
        srbBetaPlus B₀ B₁ B₂ (J_near_inv y₀ 0) (J_near_inv y₀ 1) = y₀)) := by
    intro y₀ hy_surf hy_bdry
    have hy1 : y₀ ∈ F₁ := by rw [← hInter_Rbdry]; exact ⟨hFsurf_sub_Rstar hy_surf, hy_bdry⟩
    by_cases hle : srbRhoHatPlus B₀ B₁ B₂ y₀ ≤ 5 / 4
    · have hy_1n : y₀ ∈ F₁_near := ⟨hy1, hle⟩
      obtain ⟨hc_C1, hbeta_y, _⟩ := hPiece1_bwd y₀ hy_1n
      refine Or.inr ⟨Or.inl (Or.inl hy_1n), ?_, ?_⟩
      · rw [hEqOn_K1 hy_1n]; exact hc_C1.2
      · rw [hEqOn_K1 hy_1n]; exact hbeta_y
    · exact Or.inl ⟨hy1, by linarith⟩

  have hFsurf_bdry_prism : ∀ y₀ ∈ F_surf, y₀ ∈ P_prism →
      y₀ ∈ F_near ∧
      let c := J_near_inv y₀
      srbRhoTri (c 0) (c 1) = 1 ∧
      BraidClosure.mkR3 (c 0) (c 1) ((c 2 + 3 / 2) / 3) = Ψ_prism_inv y₀ := by
    intro y₀ hy_surf hyP
    have hy2 : y₀ ∈ F₂ := ⟨hyP, hFsurf_sub_Rstar hy_surf⟩
    obtain ⟨hc_C2, _⟩ := hPiece2_bwd y₀ hy2
    refine ⟨Or.inl (Or.inr hy2), ?_⟩
    dsimp only
    rw [hEqOn_K2 hy2]
    refine ⟨hc_C2.2, ?_⟩
    dsimp only [K_2]
    rw [hMk0, hMk1, hMk2]
    have hz : (3 * Ψ_prism_inv y₀ 2 - 3 / 2 + 3 / 2) / 3 = Ψ_prism_inv y₀ 2 := by ring
    rw [hz]
    exact hMkR3_eta (Ψ_prism_inv y₀)

  have hFsurf_bdry_Δ : ∀ y₀ ∈ F_surf, y₀ ∈ Δ_top →
      (y₀ ∈ F₃_far ∨
       (y₀ ∈ F_near ∧ (J_near_inv y₀) 2 = (3 / 2 : ℝ) ∧
        srbBetaIn (J_near_inv y₀ 0) (J_near_inv y₀ 1) = Ψ_in y₀)) := by
    intro y₀ hy_surf hyΔ
    have hy3 : y₀ ∈ F₃ := ⟨hyΔ, hFsurf_sub_Rstar hy_surf⟩
    by_cases hle : srbRhoHatIn (Ψ_in y₀) ≤ 5 / 4
    · have hy_3n : y₀ ∈ F₃_near := ⟨hy3, hle⟩
      obtain ⟨hc_C3, _, hbeta_q, _⟩ := hPiece3_bwd y₀ hy_3n
      refine Or.inr ⟨Or.inr hy_3n, ?_, ?_⟩
      · rw [hEqOn_K3 hy_3n]; exact hc_C3.2
      · rw [hEqOn_K3 hy_3n]; exact hbeta_q
    · exact Or.inl ⟨hy3, by linarith⟩

  exact ⟨hCont_piBic, hMaps_piBic, hPiBic_left, hPiBic_right,
    hClosed_F1far, hClosed_Fnear, hClosed_F3far, hFsurf_union, hDisj_F13far,
    hF1_iff_hat, hF3_hat_ge1, hF3_of_hat_ge1,
    ⟨J_near, J_near_inv, hCont_Jnear, hCont_Jnear_inv, hMaps_Jnear, hMaps_Jnear_inv,
     hLeft_Jnear, hRight_Jnear,
     fun c hc h2 => hEqOn_J1 ⟨hc, h2⟩,
     fun c hc hr => hEqOn_J2 ⟨hc, hr⟩,
     fun c hc h2 => hEqOn_J3 ⟨hc, h2⟩,
     hInter_F1_near, hInter_F3_near,
     hFsurf_bdry_cube, hFsurf_bdry_prism, hFsurf_bdry_Δ⟩⟩


theorem srb_drilled_shell_open_interior_and_bdry_charts : ∀ (W₁₁ M₃ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι₃_m : (Fin M₃.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X_skel : Set (Fin W₁₁.n → ℝ))
    (S_bdry₃ B_in₃ : Set (Fin M₃.n → ℝ))
    (g_skel : (Fin W₁₁.n → ℝ) → Torus3)
    (g_skel_inv : Torus3 → (Fin W₁₁.n → ℝ))
    (B₀ B₁ B₂ : R3)
    (P_prism R_star : Set R3)
    (Ψ_in Ψ_in_inv Ψ_prism Ψ_prism_inv : R3 → R3)
    (b_flip : Bool)
    (Φ_tube : R3 → (Fin M₃.n → ℝ)),
    let P_ext := (Set.univ : Set Torus3) \ (torus3Proj '' openCube3 (1 / 8))
    let B₃ := (ι₃_m '' M₃.carrier) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4))
    let B'₀ := srbBp B₀ B₁ B₂ 0
    let B'₁ := srbBp B₀ B₁ B₂ 1
    let B'₂ := srbBp B₀ B₁ B₂ 2
    let Δ_top := wtDeltaTop B'₀ B'₁ B'₂
    let M_b0 := wtTabMid B'₀ B'₁ B'₂ B'₀
    let M_b1 := wtTabMid B'₀ B'₁ B'₂ B'₁
    let M_b2 := wtTabMid B'₀ B'₁ B'₂ B'₂
    let D_prism_model := {u : R3 | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1 ∧ 0 ≤ u 2 ∧ u 2 ≤ 1}
    let D_prism_open := {u ∈ D_prism_model | 0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 < 1}
    let U_in_tet := wtClosedHomTet (1 / 4)
    let F₁ := (closedCube3 (1 / 8) \ openCube3 (1 / 8)) \ wtRelOpenTri3 B'₀ B'₁ B'₂
    let F₂ := P_prism ∩ R_star
    let F₃ := Δ_top ∩ R_star
    let Q_cap_W := ι₃_m '' (M₃.carrier \ Φ_tube '' D_prism_open)
    let S_cap := ((g_skel_inv ∘ torus3Proj) '' F₁) ∪
      ((ι₃_m ∘ Φ_tube ∘ Ψ_prism_inv) '' F₂) ∪
      ((zhStdTetEmbed W₁₁.n t₀ ∘ srbFlip b_flip ∘ Ψ_in) '' F₃)
    IsZHOrientablePLMan3 W₁₁ →
    t₀ ∈ W₁₁.tets →
    IsZHOrientablePLMan3 M₃ →
    Set.InjOn ι₃_m M₃.carrier →
    IsCompact X_skel →
    Disjoint (ι₃_m '' M₃.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) →
    X_skel ∪ B₃ = W₁₁.carrier →
    IsClosed S_bdry₃ →
    IsClosed B_in₃ →
    Disjoint S_bdry₃ B_in₃ →
    M₃.bdryCarrier = S_bdry₃ ∪ B_in₃ →
    ι₃_m '' B_in₃ = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) →
    X_skel ∩ B₃ = ι₃_m '' S_bdry₃ →
    ContinuousOn g_skel X_skel →
    ContinuousOn g_skel_inv P_ext →
    Set.MapsTo g_skel X_skel P_ext →
    Set.MapsTo g_skel_inv P_ext X_skel →
    (∀ w ∈ X_skel, g_skel_inv (g_skel w) = w) →
    (∀ q ∈ P_ext, g_skel (g_skel_inv q) = q) →
    g_skel '' (ι₃_m '' S_bdry₃) =
      torus3Proj '' (closedCube3 (1 / 8) \ openCube3 (1 / 8)) →
    P_prism ∩ (closedCube3 (1 / 8) \ openCube3 (1 / 8)) = convexHull ℝ {B'₀, B'₁, B'₂} →
    Δ_top ∩ P_prism = convexHull ℝ {M_b0, M_b1, M_b2} →
    Δ_top ∩ R_star = (Δ_top \ interior Δ_top) \ wtRelOpenTri3 M_b0 M_b1 M_b2 →
    P_prism ∩ R_star =
      {y : R3 | ∃ u ∈ D_prism_model, (u 0 = 0 ∨ u 1 = 0 ∨ u 0 + u 1 = 1) ∧ y = Ψ_prism u} →
    ContinuousOn Ψ_in Δ_top →
    ContinuousOn Ψ_in_inv U_in_tet →
    Set.MapsTo Ψ_in Δ_top U_in_tet →
    Set.MapsTo Ψ_in_inv U_in_tet Δ_top →
    (∀ y ∈ Δ_top, Ψ_in_inv (Ψ_in y) = y) →
    (∀ u ∈ U_in_tet, Ψ_in (Ψ_in_inv u) = u) →
    Ψ_in '' (Δ_top \ interior Δ_top) = wtBdryHomTet (1 / 4) →
    ContinuousOn Ψ_prism D_prism_model →
    ContinuousOn Ψ_prism_inv P_prism →
    Set.MapsTo Ψ_prism D_prism_model P_prism →
    Set.MapsTo Ψ_prism_inv P_prism D_prism_model →
    (∀ u ∈ D_prism_model, Ψ_prism_inv (Ψ_prism u) = u) →
    (∀ y ∈ P_prism, Ψ_prism (Ψ_prism_inv y) = y) →
    (∀ u ∈ D_prism_model, u 2 = 1 →
      Ψ_prism u = (1 - u 0 - u 1) • M_b0 + u 0 • M_b1 + u 1 • M_b2 ∧
      Ψ_in (Ψ_prism u) =
        ((2 / 3 - (u 0 + u 1) / 2) • wtInnerTetVert 0) +
        ((1 / 6 + u 0 / 2) • wtInnerTetVert 1) +
        ((1 / 6 + u 1 / 2) • wtInnerTetVert 2)) →
    ContinuousOn Φ_tube D_prism_model →
    Set.InjOn Φ_tube D_prism_model →
    Set.MapsTo Φ_tube D_prism_model M₃.carrier →
    (∀ u ∈ D_prism_model, Φ_tube u ∈ M₃.bdryCarrier ↔ (u 2 = 0 ∨ u 2 = 1)) →
    (∀ u ∈ D_prism_model, u 2 = 0 →
      ι₃_m (Φ_tube u) = g_skel_inv (torus3Proj ((1 - u 0 - u 1) • B'₀ + u 0 • B'₁ + u 1 • B'₂))) →
    (∀ u ∈ D_prism_model, u 2 = 1 →
      ι₃_m (Φ_tube u) = zhStdTetEmbed W₁₁.n t₀ (srbFlip b_flip (
        ((2 / 3 - (u 0 + u 1) / 2) • wtInnerTetVert 0) +
        ((1 / 6 + u 0 / 2) • wtInnerTetVert 1) +
        ((1 / 6 + u 1 / 2) • wtInnerTetVert 2)))) →
    Function.Injective (zhStdTetEmbed W₁₁.n t₀) ∧
    IsCompact W₁₁.carrier ∧
    Q_cap_W ⊆ B₃ ∧
    S_cap ⊆ Q_cap_W ∧
    (Q_cap_W \ S_cap = W₁₁.carrier \
      (X_skel ∪ ι₃_m '' (Φ_tube '' D_prism_model) ∪
       zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4))) ∧
    (∃ U_int : Set (Fin W₁₁.n → ℝ), IsOpen U_int ∧ U_int ∩ W₁₁.carrier = Q_cap_W \ S_cap) ∧
    (∃ (b_plus : R3 → (Fin M₃.n → ℝ)) (y_plus_of : (Fin M₃.n → ℝ) → R3)
       (b_minus : R3 → (Fin M₃.n → ℝ)) (q_minus_of : (Fin M₃.n → ℝ) → R3),
      ContinuousOn b_plus (closedCube3 (1 / 8) \ openCube3 (1 / 8)) ∧
      ContinuousOn y_plus_of S_bdry₃ ∧
      Set.MapsTo b_plus (closedCube3 (1 / 8) \ openCube3 (1 / 8)) S_bdry₃ ∧
      Set.MapsTo y_plus_of S_bdry₃ (closedCube3 (1 / 8) \ openCube3 (1 / 8)) ∧
      (∀ y ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8),
        y_plus_of (b_plus y) = y ∧ ι₃_m (b_plus y) = g_skel_inv (torus3Proj y)) ∧
      (∀ z ∈ S_bdry₃, b_plus (y_plus_of z) = z) ∧
      ContinuousOn b_minus (wtBdryHomTet (1 / 4)) ∧
      ContinuousOn q_minus_of B_in₃ ∧
      Set.MapsTo b_minus (wtBdryHomTet (1 / 4)) B_in₃ ∧
      Set.MapsTo q_minus_of B_in₃ (wtBdryHomTet (1 / 4)) ∧
      (∀ q ∈ wtBdryHomTet (1 / 4),
        q_minus_of (b_minus q) = q ∧ ι₃_m (b_minus q) = zhStdTetEmbed W₁₁.n t₀ q) ∧
      (∀ z ∈ B_in₃, b_minus (q_minus_of z) = z)) :=
by
  classical
  intro W₁₁ M₃ t₀ ι₃_m X_skel S_bdry₃ B_in₃ g_skel g_skel_inv
    B₀ B₁ B₂ P_prism R_star Ψ_in Ψ_in_inv Ψ_prism Ψ_prism_inv b_flip Φ_tube
    P_ext B₃ B'₀ B'₁ B'₂ Δ_top M_b0 M_b1 M_b2 D_prism_model D_prism_open U_in_tet
    F₁ F₂ F₃ Q_cap_W S_cap
    hMan_W ht₀ _hMan_M3 hInj_ι3 hComp_Xskel hDisj_M3 hUnion_W
    hClosed_S3 hClosed_Bin3 hDisj_S3Bin3 hBdry_M3 hImg_Bin3 hInter_XB3
    _hCont_gskel hCont_gskel_inv _hMaps_gskel hMaps_gskel_inv hLeft_gskel hRight_gskel hImg_S3
    hInter_Pbdry hInter_ΔP hInter_ΔR hInter_PR
    _hCont_Ψin _hCont_Ψin_inv hMaps_Ψin _hMaps_Ψin_inv hLeft_Ψin _hRight_Ψin hImg_Ψin_bdry
    _hCont_Ψprism _hCont_Ψprism_inv _hMaps_Ψprism hMaps_Ψprism_inv hLeft_Ψprism _hRight_Ψprism
    hΨprism_1
    hCont_Φtube hInj_Φtube hMaps_Φtube hBdry_Φtube hΦtube_0 hΦtube_1

  
  have hCompactBijInv : ∀ {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
      [T2Space β] [Nonempty α] {A : Set α} {B : Set β} {f : α → β},
      IsCompact A → ContinuousOn f A → Set.MapsTo f A B → Set.InjOn f A → Set.SurjOn f A B →
      ∃ g : β → α,
        ContinuousOn g B ∧ Set.MapsTo g B A ∧
        (∀ x ∈ A, g (f x) = x) ∧ (∀ y ∈ B, f (g y) = y) := by
    intro α β _ _ _ _ A B f hComp hCont hMaps hInj hSurj
    have : CompactSpace ↥A := isCompact_iff_compactSpace.mp hComp
    let f_sub : ↥A → ↥B := fun x => ⟨f x.1, hMaps x.2⟩
    have hBij : Function.Bijective f_sub := by
      refine ⟨fun x₁ x₂ hEq => ?_, fun y => ?_⟩
      · exact Subtype.ext (hInj x₁.2 x₂.2 (congrArg Subtype.val hEq))
      · obtain ⟨x, hxA, hfx⟩ := hSurj y.2
        exact ⟨⟨x, hxA⟩, Subtype.ext hfx⟩
    let e : ↥A ≃ ↥B := Equiv.ofBijective f_sub hBij
    have hCont_e : Continuous ⇑e := by
      have hEq : (⇑e : ↥A → ↥B) = fun x => ⟨(A.domRestrict f) x, hMaps x.2⟩ := by
        funext x; rfl
      rw [hEq]
      exact (continuousOn_iff_continuous_domRestrict.mp hCont).subtype_mk (fun x => hMaps x.2)
    have hCont_symm : Continuous ⇑e.symm := hCont_e.continuous_symm_of_equiv_compact_to_t2
    let g : β → α := fun y => if hy : y ∈ B then (e.symm ⟨y, hy⟩).1 else Classical.arbitrary α
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq_g : B.domRestrict g = Subtype.val ∘ ⇑e.symm := by
        funext y
        simp only [Set.domRestrict_apply, Function.comp_apply, g, y.2, ↓reduceDIte, Subtype.eta]
      rw [hEq_g]
      exact continuous_subtype_val.comp hCont_symm
    · intro y hy
      simp only [g, hy, ↓reduceDIte]
      exact (e.symm ⟨y, hy⟩).2
    · intro x hx
      have hfx : f x ∈ B := hMaps hx
      simp only [g, hfx, ↓reduceDIte]
      have he_x : (⟨f x, hfx⟩ : ↥B) = e ⟨x, hx⟩ := rfl
      rw [he_x, e.symm_apply_apply]
    · intro y hy
      simp only [g, hy, ↓reduceDIte]
      have h1 : f (e.symm ⟨y, hy⟩).1 = (e (e.symm ⟨y, hy⟩)).1 := rfl
      rw [h1, e.apply_symm_apply]

  
  have hConvHull3 : ∀ (P₀ P₁ P₂ x : R3),
      x ∈ convexHull ℝ ({P₀, P₁, P₂} : Set R3) ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          x = α₀ • P₀ + α₁ • P₁ + α₂ • P₂ := by
    intro P₀ P₁ P₂ x
    let S : Set R3 := {y | ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧
      α₀ + α₁ + α₂ = 1 ∧ y = α₀ • P₀ + α₁ • P₁ + α₂ • P₂}
    have hSub : ({P₀, P₁, P₂} : Set R3) ⊆ S := by
      intro y hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
    have hConv : Convex ℝ S := by
      rintro y ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩
        z ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, rfl⟩ a b ha hb hab
      refine ⟨a * α₀ + b * β₀, a * α₁ + b * β₁, a * α₂ + b * β₂,
        by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
      module
    constructor
    · intro hx
      exact convexHull_min hSub hConv hx
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩
      have h0 : P₀ ∈ convexHull ℝ ({P₀, P₁, P₂} : Set R3) := subset_convexHull ℝ _ (by simp)
      have h1 : P₁ ∈ convexHull ℝ ({P₀, P₁, P₂} : Set R3) := subset_convexHull ℝ _ (by simp)
      have h2 : P₂ ∈ convexHull ℝ ({P₀, P₁, P₂} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hC : Convex ℝ (convexHull ℝ ({P₀, P₁, P₂} : Set R3)) := convex_convexHull ℝ _
      by_cases h12 : α₁ + α₂ = 0
      · have hα₁0 : α₁ = 0 := by linarith
        have hα₂0 : α₂ = 0 := by linarith
        have hα₀1 : α₀ = 1 := by linarith
        rw [hα₀1, hα₁0, hα₂0]
        simpa using h0
      · have hpos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have hq : (α₁ / (α₁ + α₂)) • P₁ + (α₂ / (α₁ + α₂)) • P₂ ∈
            convexHull ℝ ({P₀, P₁, P₂} : Set R3) :=
          hC h1 h2 (div_nonneg hα₁ hpos.le) (div_nonneg hα₂ hpos.le)
            (by rw [← add_div, div_self h12])
        have hx_mem : α₀ • P₀ + (α₁ + α₂) • ((α₁ / (α₁ + α₂)) • P₁ + (α₂ / (α₁ + α₂)) • P₂) ∈
            convexHull ℝ ({P₀, P₁, P₂} : Set R3) :=
          hC h0 hq hα₀ hpos.le (by linarith)
        have hvec : α₀ • P₀ + (α₁ + α₂) • ((α₁ / (α₁ + α₂)) • P₁ + (α₂ / (α₁ + α₂)) • P₂) =
            α₀ • P₀ + α₁ • P₁ + α₂ • P₂ := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12, add_assoc]
        rwa [hvec] at hx_mem

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_ι3 : Continuous ι₃_m := ι₃_m.continuous_of_finiteDimensional
  have hCont_tetEmbed : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
    unfold zhStdTetEmbed zhTetBaryComb
    exact (((continuous_const.sub (hCont_coord 0) |>.sub (hCont_coord 1) |>.sub (hCont_coord 2)).smul
      continuous_const).add ((hCont_coord 0).smul continuous_const) |>.add
      ((hCont_coord 1).smul continuous_const) |>.add ((hCont_coord 2).smul continuous_const))
  have hCont_proj : Continuous torus3Proj :=
    (continuous_quot_mk.comp (hCont_coord 0)).prodMk
      ((continuous_quot_mk.comp (hCont_coord 1)).prodMk (continuous_quot_mk.comp (hCont_coord 2)))

  
  have hInj_tetEmbed : Function.Injective (zhStdTetEmbed W₁₁.n t₀) := by
    have hcard : (zhTetFinset t₀).card = 4 := hMan_W.2.2.1 t₀ ht₀
    let vt : Fin 4 → Fin W₁₁.n := ![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2]
    have hImg_vt : (Finset.univ : Finset (Fin 4)).image vt = zhTetFinset t₀ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, zhTetFinset,
        Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ, Fin.isValue,
        IsEmpty.exists_iff, or_false, vt, Matrix.cons_val_zero]
      tauto
    have hInjOn_vt : Set.InjOn vt ↑(Finset.univ : Finset (Fin 4)) := by
      refine Finset.card_image_iff.mp ?_
      rw [hImg_vt, hcard]
      rfl
    have hInj_vt : Function.Injective vt :=
      fun i j h => hInjOn_vt (Finset.mem_coe.mpr (Finset.mem_univ i))
        (Finset.mem_coe.mpr (Finset.mem_univ j)) h
    have hne : ∀ (i j : Fin 4), i ≠ j → vt i ≠ vt j := fun i j hij h => hij (hInj_vt h)
    have hEval : ∀ u : R3,
        zhStdTetEmbed W₁₁.n t₀ u (vt 1) = u 0 ∧
        zhStdTetEmbed W₁₁.n t₀ u (vt 2) = u 1 ∧
        zhStdTetEmbed W₁₁.n t₀ u (vt 3) = u 2 := by
      intro u
      have h01 := hne 1 0 (by decide)
      have h21 := hne 1 2 (by decide)
      have h31 := hne 1 3 (by decide)
      have h02 := hne 2 0 (by decide)
      have h12 := hne 2 1 (by decide)
      have h32 := hne 2 3 (by decide)
      have h03 := hne 3 0 (by decide)
      have h13 := hne 3 1 (by decide)
      have h23 := hne 3 2 (by decide)
      refine ⟨?_, ?_, ?_⟩
      · simp only [zhStdTetEmbed, zhTetBaryComb, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change (1 - u 0 - u 1 - u 2) * (Pi.single (vt 0) (1 : ℝ) : Fin W₁₁.n → ℝ) (vt 1) +
          u 0 * (Pi.single (vt 1) (1 : ℝ) : Fin W₁₁.n → ℝ) (vt 1) +
          u 1 * (Pi.single (vt 2) (1 : ℝ) : Fin W₁₁.n → ℝ) (vt 1) +
          u 2 * (Pi.single (vt 3) (1 : ℝ) : Fin W₁₁.n → ℝ) (vt 1) = u 0
        rw [Pi.single_eq_of_ne h01, Pi.single_eq_same, Pi.single_eq_of_ne h21, Pi.single_eq_of_ne h31]
        ring
      · simp only [zhStdTetEmbed, zhTetBaryComb, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change (1 - u 0 - u 1 - u 2) * (Pi.single (vt 0) (1 : ℝ) : Fin W₁₁.n → ℝ) (vt 2) +
          u 0 * (Pi.single (vt 1) (1 : ℝ) : Fin W₁₁.n → ℝ) (vt 2) +
          u 1 * (Pi.single (vt 2) (1 : ℝ) : Fin W₁₁.n → ℝ) (vt 2) +
          u 2 * (Pi.single (vt 3) (1 : ℝ) : Fin W₁₁.n → ℝ) (vt 2) = u 1
        rw [Pi.single_eq_of_ne h02, Pi.single_eq_of_ne h12, Pi.single_eq_same, Pi.single_eq_of_ne h32]
        ring
      · simp only [zhStdTetEmbed, zhTetBaryComb, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change (1 - u 0 - u 1 - u 2) * (Pi.single (vt 0) (1 : ℝ) : Fin W₁₁.n → ℝ) (vt 3) +
          u 0 * (Pi.single (vt 1) (1 : ℝ) : Fin W₁₁.n → ℝ) (vt 3) +
          u 1 * (Pi.single (vt 2) (1 : ℝ) : Fin W₁₁.n → ℝ) (vt 3) +
          u 2 * (Pi.single (vt 3) (1 : ℝ) : Fin W₁₁.n → ℝ) (vt 3) = u 2
        rw [Pi.single_eq_of_ne h03, Pi.single_eq_of_ne h13, Pi.single_eq_of_ne h23, Pi.single_eq_same]
        ring
    intro u₁ u₂ hEq
    ext i
    fin_cases i
    · change u₁ 0 = u₂ 0; rw [← (hEval u₁).1, ← (hEval u₂).1, hEq]
    · change u₁ 1 = u₂ 1; rw [← (hEval u₁).2.1, ← (hEval u₂).2.1, hEq]
    · change u₁ 2 = u₂ 2; rw [← (hEval u₁).2.2, ← (hEval u₂).2.2, hEq]

  have hFlip_inv : ∀ u : R3, srbFlip b_flip (srbFlip b_flip u) = u := by
    intro u; cases b_flip <;> [rfl; (ext i; fin_cases i <;> rfl)]

  have hFlip_hom : ∀ (α : ℝ) (v : R3),
      srbFlip b_flip ((1 - α) • wtBary3 + α • v) =
        (1 - α) • wtBary3 + α • srbFlip b_flip v := by
    intro α v
    cases b_flip
    · rfl
    · ext i; fin_cases i <;> simp [srbFlip, wtBary3, BraidClosure.mkR3]

  have hFlip_closedTet : ∀ q ∈ wtClosedHomTet (1 / 4),
      srbFlip b_flip q ∈ wtClosedHomTet (1 / 4) := by
    rintro q ⟨v, hv, rfl⟩
    refine ⟨srbFlip b_flip v, ?_, hFlip_hom (1 / 4) v⟩
    cases b_flip
    · exact hv
    · refine ⟨hv.2.1, hv.1, hv.2.2.1, ?_⟩
      change v 1 + v 0 + v 2 ≤ 1
      linarith [hv.2.2.2]

  have hFlip_bdry14 : ∀ q ∈ wtBdryHomTet (1 / 4),
      srbFlip b_flip q ∈ wtBdryHomTet (1 / 4) := by
    rintro q ⟨hq_cl, hnot_open⟩
    refine ⟨hFlip_closedTet q hq_cl, ?_⟩
    rintro ⟨w, hw, hw_eq⟩
    apply hnot_open
    refine ⟨srbFlip b_flip w, ?_, ?_⟩
    · cases b_flip
      · exact hw
      · refine ⟨hw.2.1, hw.1, hw.2.2.1, ?_⟩
        change w 1 + w 0 + w 2 < 1
        linarith [hw.2.2.2]
    · calc q = srbFlip b_flip (srbFlip b_flip q) := (hFlip_inv q).symm
        _ = srbFlip b_flip ((1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • w) := by rw [hw_eq]
        _ = (1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • srbFlip b_flip w := hFlip_hom (1 / 4) w

  have hInnerCombo_bdry14 : ∀ u ∈ D_prism_model,
      srbFlip b_flip (
        ((2 / 3 - (u 0 + u 1) / 2) • wtInnerTetVert 0) +
        ((1 / 6 + u 0 / 2) • wtInnerTetVert 1) +
        ((1 / 6 + u 1 / 2) • wtInnerTetVert 2)) ∈ wtBdryHomTet (1 / 4) := by
    intro u hu
    refine hFlip_bdry14 _ ?_
    let v_u : R3 := BraidClosure.mkR3 (1 / 6 + u 0 / 2) (1 / 6 + u 1 / 2) 0
    have hq_eq :
        ((2 / 3 - (u 0 + u 1) / 2) • wtInnerTetVert 0) +
        ((1 / 6 + u 0 / 2) • wtInnerTetVert 1) +
        ((1 / 6 + u 1 / 2) • wtInnerTetVert 2) =
        (1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • v_u := by
      ext i
      fin_cases i <;> simp [v_u, wtInnerTetVert, wtBary3, BraidClosure.mkR3] <;> ring
    rw [hq_eq]
    refine ⟨⟨v_u, ⟨by change 0 ≤ 1 / 6 + u 0 / 2; linarith [hu.1],
        by change 0 ≤ 1 / 6 + u 1 / 2; linarith [hu.2.1],
        by change (0 : ℝ) ≤ 0; linarith,
        by change (1 / 6 + u 0 / 2) + (1 / 6 + u 1 / 2) + 0 ≤ 1; linarith [hu.2.2.1]⟩, rfl⟩, ?_⟩
    rintro ⟨w, hw, hw_eq⟩
    have h2 := congrArg (fun x : R3 => x 2) hw_eq
    simp only [v_u, wtBary3, BraidClosure.mkR3, Fin.isValue, Fin.val_two, OfNat.ofNat_ne_zero,
      Nat.reduceEqDiff, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
    linarith [hw.2.2.1]

  
  have hComp_simplex : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    have hClosed : IsClosed (zhSimplexCarrier n s) := by
      have hEq : zhSimplexCarrier n s =
          (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
          {w : Fin n → ℝ | ∑ i : Fin n, w i = 1} ∩
          (⋂ i : Fin n, {w : Fin n → ℝ | i ∉ s → w i = 0}) := by
        ext w
        simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        tauto
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
        (isClosed_iInter fun i => ?_)
      by_cases hi : i ∈ s
      · have hEq_i : {w : Fin n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
        rw [hEq_i]; exact isClosed_univ
      · have hEq_i : {w : Fin n → ℝ | i ∉ s → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hEq_i]; exact isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1)) hClosed ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    rw [← hw.2.1]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

  have hComp_man : ∀ K : ZHCombMan3, IsCompact K.carrier := by
    intro K
    have hEq : K.carrier = ⋃ t ∈ K.tets.toFinset, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K.tets.toFinset.isCompact_biUnion fun t _ => hComp_simplex K.n (zhTetFinset t)

  have hComp_W11 : IsCompact W₁₁.carrier := hComp_man W₁₁
  have hComp_M3 : IsCompact M₃.carrier := hComp_man M₃

  have hBdrySubCarr_M3 : M₃.bdryCarrier ⊆ M₃.carrier := by
    rintro w ⟨f, hf, hw⟩
    have hlen : 0 < (M₃.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      rw [hf.2]; exact zero_lt_one
    obtain ⟨t, ht_mem⟩ := List.exists_mem_of_length_pos hlen
    rw [List.mem_filter] at ht_mem
    have hf_sub_t : f ⊆ zhTetFinset t := of_decide_eq_true ht_mem.2
    exact ⟨t, ht_mem.1, hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hif => hi (hf_sub_t hif))⟩

  have hS3_sub_M3 : S_bdry₃ ⊆ M₃.carrier :=
    fun z hz => hBdrySubCarr_M3 (by rw [hBdry_M3]; exact Or.inl hz)
  have hBin3_sub_M3 : B_in₃ ⊆ M₃.carrier :=
    fun z hz => hBdrySubCarr_M3 (by rw [hBdry_M3]; exact Or.inr hz)
  have hComp_S3 : IsCompact S_bdry₃ := hComp_M3.of_isClosed_subset hClosed_S3 hS3_sub_M3
  have hComp_Bin3 : IsCompact B_in₃ := hComp_M3.of_isClosed_subset hClosed_Bin3 hBin3_sub_M3

  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| < B} := by ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M := le_max_right B 0
    have hBM : B ≤ M := le_max_left B 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := by
      intro i; have hi : |x i| ≤ M := le_trans (hx i) hBM; have h0 := abs_nonneg (x i); nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnn := norm_nonneg x
    nlinarith

  let C_bdry18 : Set R3 := closedCube3 (1 / 8) \ openCube3 (1 / 8)
  have hComp_bdry18 : IsCompact C_bdry18 := (hCompactCube (1 / 8)).diff (hOpenCube (1 / 8))

  have hComp_Dprism : IsCompact D_prism_model := by
    have hClosed_Dp : IsClosed D_prism_model := by
      have hEq : D_prism_model =
          {u : R3 | 0 ≤ u 0} ∩ {u : R3 | 0 ≤ u 1} ∩ {u : R3 | u 0 + u 1 ≤ 1} ∩
          {u : R3 | 0 ≤ u 2} ∩ {u : R3 | u 2 ≤ 1} := by
        ext u
        simp only [D_prism_model, Set.mem_ofPred_eq, Set.mem_inter_iff]
        tauto
      rw [hEq]
      exact ((((isClosed_le continuous_const (hCont_coord 0)).inter
        (isClosed_le continuous_const (hCont_coord 1))).inter
        (isClosed_le ((hCont_coord 0).add (hCont_coord 1)) continuous_const)).inter
        (isClosed_le continuous_const (hCont_coord 2))).inter
        (isClosed_le (hCont_coord 2) continuous_const)
    refine IsCompact.of_isClosed_subset (hCompactCube 1) hClosed_Dp ?_
    intro u ⟨hu0, hu1, hu01, hu2lo, hu2hi⟩ i
    fin_cases i
    · change |u 0| ≤ 1; rw [abs_le]; constructor <;> linarith
    · change |u 1| ≤ 1; rw [abs_le]; constructor <;> linarith
    · change |u 2| ≤ 1; rw [abs_le]; constructor <;> linarith

  have hComp_stdTet : IsCompact stdTetSet3 := by
    have hClosed_st : IsClosed stdTetSet3 := by
      have hEq : stdTetSet3 =
          {u : R3 | 0 ≤ u 0} ∩ {u : R3 | 0 ≤ u 1} ∩ {u : R3 | 0 ≤ u 2} ∩
          {u : R3 | u 0 + u 1 + u 2 ≤ 1} := by
        ext u
        simp only [stdTetSet3, Set.mem_ofPred_eq, Set.mem_inter_iff]
        tauto
      rw [hEq]
      exact (((isClosed_le continuous_const (hCont_coord 0)).inter
        (isClosed_le continuous_const (hCont_coord 1))).inter
        (isClosed_le continuous_const (hCont_coord 2))).inter
        (isClosed_le (((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2)) continuous_const)
    refine IsCompact.of_isClosed_subset (hCompactCube 1) hClosed_st ?_
    intro u ⟨hu0, hu1, hu2, husum⟩ i
    fin_cases i
    · change |u 0| ≤ 1; rw [abs_le]; constructor <;> linarith
    · change |u 1| ≤ 1; rw [abs_le]; constructor <;> linarith
    · change |u 2| ≤ 1; rw [abs_le]; constructor <;> linarith

  have hComp_Uin : IsCompact (wtClosedHomTet (1 / 4)) := by
    have hEq : wtClosedHomTet (1 / 4) =
        (fun v : R3 => (1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • v) '' stdTetSet3 := by
      ext u
      simp [wtClosedHomTet, eq_comm]
    rw [hEq]
    exact hComp_stdTet.image (continuous_const.add (continuous_id'.const_smul (1 / 4 : ℝ)))

  have hComp_bdryHomTet14 : IsCompact (wtBdryHomTet (1 / 4)) := by
    have hOpen_openTet3 : IsOpen wtOpenTet3 := by
      have hEq : wtOpenTet3 =
          {v : R3 | 0 < v 0} ∩ {v : R3 | 0 < v 1} ∩ {v : R3 | 0 < v 2} ∩
          {v : R3 | v 0 + v 1 + v 2 < 1} := by
        ext v
        simp only [wtOpenTet3, Set.mem_ofPred_eq, Set.mem_inter_iff]
        tauto
      rw [hEq]
      exact (((isOpen_lt continuous_const (hCont_coord 0)).inter
        (isOpen_lt continuous_const (hCont_coord 1))).inter
        (isOpen_lt continuous_const (hCont_coord 2))).inter
        (isOpen_lt (((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2)) continuous_const)
    let h_hom_inv : R3 → R3 := fun q => (4 : ℝ) • (q - (1 - (1 / 4 : ℝ)) • wtBary3)
    have hCont_hinv : Continuous h_hom_inv :=
      (continuous_id'.sub continuous_const).const_smul (4 : ℝ)
    have hEq_open : wtOpenHomTet (1 / 4) = h_hom_inv ⁻¹' wtOpenTet3 := by
      ext q
      simp only [wtOpenHomTet, Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hv_eq : h_hom_inv ((1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • v) = v := by
          dsimp only [h_hom_inv]; module
        rwa [hv_eq]
      · intro hq
        refine ⟨h_hom_inv q, hq, ?_⟩
        dsimp only [h_hom_inv]; module
    have hOpen_hom14 : IsOpen (wtOpenHomTet (1 / 4)) := by
      rw [hEq_open]; exact hOpen_openTet3.preimage hCont_hinv
    exact hComp_Uin.diff hOpen_hom14

  have hQcap_sub_B3 : Q_cap_W ⊆ B₃ := by
    rintro _ ⟨z, ⟨hz, _⟩, rfl⟩
    exact Or.inl (Set.mem_image_of_mem _ hz)

  
  have hQuot1_inj : ∀ a b : ℝ, |a| ≤ 1 / 8 → |b| ≤ 1 / 8 →
      (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = QuotientAddGroup.mk b → a = b := by
    intro a b ha hb hm
    have hsub : (QuotientAddGroup.mk (a - b) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, hm, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hsub
    rw [zsmul_eq_mul, mul_one] at hk
    rcases abs_le.mp ha with ⟨ha1, ha2⟩
    rcases abs_le.mp hb with ⟨hb1, hb2⟩
    have hk_lo : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
    have hk_hi : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hk0 : k = 0 := by
      have h1 : (-1 : ℤ) < k := Int.cast_lt.mp hk_lo
      have h2 : k < (1 : ℤ) := Int.cast_lt.mp hk_hi
      omega
    rw [hk0, Int.cast_zero] at hk
    linarith

  have hInj_cube18 : Set.InjOn torus3Proj (closedCube3 (1 / 8)) := by
    intro x hx y hy hEq
    ext i
    fin_cases i
    · exact hQuot1_inj (x 0) (y 0) (hx 0) (hy 0) (congrArg Prod.fst hEq)
    · exact hQuot1_inj (x 1) (y 1) (hx 1) (hy 1) (congrArg (fun p => p.2.1) hEq)
    · exact hQuot1_inj (x 2) (y 2) (hx 2) (hy 2) (congrArg (fun p => p.2.2) hEq)

  have hBdry18_Pext : ∀ y ∈ C_bdry18, torus3Proj y ∈ P_ext := by
    intro y hy
    refine ⟨Set.mem_univ _, ?_⟩
    rintro ⟨x, hx_open, hx_eq⟩
    have hx_cl : x ∈ closedCube3 (1 / 8) := fun i => le_of_lt (hx_open i)
    exact hy.2 (hInj_cube18 hx_cl hy.1 hx_eq ▸ hx_open)

  let W_S3 : Set (Fin W₁₁.n → ℝ) := ι₃_m '' S_bdry₃
  have hWS3_sub_X : W_S3 ⊆ X_skel := by
    intro w hw
    have hw_inter : w ∈ X_skel ∩ B₃ := by rwa [hInter_XB3]
    exact hw_inter.1

  obtain ⟨ι_S3_inv, hCont_ιS3_inv, hMaps_ιS3_inv, hLeft_ιS3, hRight_ιS3⟩ :=
    hCompactBijInv hComp_S3 hCont_ι3.continuousOn (Set.mapsTo_image ι₃_m S_bdry₃)
      (hInj_ι3.mono hS3_sub_M3) (Set.surjOn_image ι₃_m S_bdry₃)

  let ψ_plus_W : R3 → (Fin W₁₁.n → ℝ) := fun y => g_skel_inv (torus3Proj y)
  have hCont_ψplus : ContinuousOn ψ_plus_W C_bdry18 :=
    hCont_gskel_inv.comp hCont_proj.continuousOn hBdry18_Pext
  have hMaps_ψplus : Set.MapsTo ψ_plus_W C_bdry18 W_S3 := by
    intro y hy
    have hp : torus3Proj y ∈ g_skel '' W_S3 := by
      rw [hImg_S3]; exact Set.mem_image_of_mem _ hy
    obtain ⟨w, hw, hw_eq⟩ := hp
    dsimp only [ψ_plus_W]
    rw [← hw_eq, hLeft_gskel w (hWS3_sub_X hw)]
    exact hw
  have hInj_ψplus : Set.InjOn ψ_plus_W C_bdry18 := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have hp_eq : torus3Proj y₁ = torus3Proj y₂ := by
      rw [← hRight_gskel _ (hBdry18_Pext y₁ hy₁), ← hRight_gskel _ (hBdry18_Pext y₂ hy₂)]
      exact congrArg g_skel hEq
    exact hInj_cube18 hy₁.1 hy₂.1 hp_eq
  have hSurj_ψplus : Set.SurjOn ψ_plus_W C_bdry18 W_S3 := by
    intro w hw
    have hgw : g_skel w ∈ torus3Proj '' C_bdry18 := by
      rw [← hImg_S3]; exact Set.mem_image_of_mem _ hw
    obtain ⟨y, hy, hy_eq⟩ := hgw
    refine ⟨y, hy, ?_⟩
    dsimp only [ψ_plus_W]
    rw [hy_eq, hLeft_gskel w (hWS3_sub_X hw)]

  obtain ⟨ψ_plus_W_inv, hCont_ψplus_inv, hMaps_ψplus_inv, hLeft_ψplus, hRight_ψplus⟩ :=
    hCompactBijInv hComp_bdry18 hCont_ψplus hMaps_ψplus hInj_ψplus hSurj_ψplus

  let b_plus : R3 → (Fin M₃.n → ℝ) := fun y => ι_S3_inv (ψ_plus_W y)
  let y_plus_of : (Fin M₃.n → ℝ) → R3 := fun z => ψ_plus_W_inv (ι₃_m z)

  have hCont_bplus : ContinuousOn b_plus C_bdry18 :=
    hCont_ιS3_inv.comp hCont_ψplus hMaps_ψplus
  have hCont_yplus : ContinuousOn y_plus_of S_bdry₃ :=
    hCont_ψplus_inv.comp hCont_ι3.continuousOn (Set.mapsTo_image ι₃_m S_bdry₃)
  have hMaps_bplus : Set.MapsTo b_plus C_bdry18 S_bdry₃ :=
    hMaps_ιS3_inv.comp hMaps_ψplus
  have hMaps_yplus : Set.MapsTo y_plus_of S_bdry₃ C_bdry18 :=
    hMaps_ψplus_inv.comp (Set.mapsTo_image ι₃_m S_bdry₃)
  have hSpec_bplus : ∀ y ∈ C_bdry18,
      y_plus_of (b_plus y) = y ∧ ι₃_m (b_plus y) = g_skel_inv (torus3Proj y) := by
    intro y hy
    have hι : ι₃_m (b_plus y) = ψ_plus_W y := hRight_ιS3 (ψ_plus_W y) (hMaps_ψplus hy)
    refine ⟨?_, hι⟩
    dsimp only [y_plus_of]
    rw [hι, hLeft_ψplus y hy]
  have hRight_bplus : ∀ z ∈ S_bdry₃, b_plus (y_plus_of z) = z := by
    intro z hz
    dsimp only [b_plus, y_plus_of]
    rw [hRight_ψplus (ι₃_m z) (Set.mem_image_of_mem _ hz), hLeft_ιS3 z hz]

  let W_Bin3 : Set (Fin W₁₁.n → ℝ) := ι₃_m '' B_in₃
  obtain ⟨ι_Bin3_inv, hCont_ιBin3_inv, hMaps_ιBin3_inv, hLeft_ιBin3, hRight_ιBin3⟩ :=
    hCompactBijInv hComp_Bin3 hCont_ι3.continuousOn (Set.mapsTo_image ι₃_m B_in₃)
      (hInj_ι3.mono hBin3_sub_M3) (Set.surjOn_image ι₃_m B_in₃)

  have hMaps_ψminus : Set.MapsTo (zhStdTetEmbed W₁₁.n t₀) (wtBdryHomTet (1 / 4)) W_Bin3 := by
    intro q hq
    dsimp only [W_Bin3]
    rw [hImg_Bin3]
    exact Set.mem_image_of_mem _ hq
  have hSurj_ψminus : Set.SurjOn (zhStdTetEmbed W₁₁.n t₀) (wtBdryHomTet (1 / 4)) W_Bin3 := by
    intro w hw
    dsimp only [W_Bin3] at hw
    rwa [hImg_Bin3] at hw

  obtain ⟨ψ_minus_W_inv, hCont_ψminus_inv, hMaps_ψminus_inv, hLeft_ψminus, hRight_ψminus⟩ :=
    hCompactBijInv hComp_bdryHomTet14 hCont_tetEmbed.continuousOn
      hMaps_ψminus hInj_tetEmbed.injOn hSurj_ψminus

  let b_minus : R3 → (Fin M₃.n → ℝ) := fun q => ι_Bin3_inv (zhStdTetEmbed W₁₁.n t₀ q)
  let q_minus_of : (Fin M₃.n → ℝ) → R3 := fun z => ψ_minus_W_inv (ι₃_m z)

  have hCont_bminus : ContinuousOn b_minus (wtBdryHomTet (1 / 4)) :=
    hCont_ιBin3_inv.comp hCont_tetEmbed.continuousOn hMaps_ψminus
  have hCont_qminus : ContinuousOn q_minus_of B_in₃ :=
    hCont_ψminus_inv.comp hCont_ι3.continuousOn (Set.mapsTo_image ι₃_m B_in₃)
  have hMaps_bminus : Set.MapsTo b_minus (wtBdryHomTet (1 / 4)) B_in₃ :=
    hMaps_ιBin3_inv.comp hMaps_ψminus
  have hMaps_qminus : Set.MapsTo q_minus_of B_in₃ (wtBdryHomTet (1 / 4)) :=
    hMaps_ψminus_inv.comp (Set.mapsTo_image ι₃_m B_in₃)
  have hSpec_bminus : ∀ q ∈ wtBdryHomTet (1 / 4),
      q_minus_of (b_minus q) = q ∧ ι₃_m (b_minus q) = zhStdTetEmbed W₁₁.n t₀ q := by
    intro q hq
    have hι : ι₃_m (b_minus q) = zhStdTetEmbed W₁₁.n t₀ q :=
      hRight_ιBin3 _ (hMaps_ψminus hq)
    refine ⟨?_, hι⟩
    dsimp only [q_minus_of]
    rw [hι, hLeft_ψminus q hq]
  have hRight_bminus : ∀ z ∈ B_in₃, b_minus (q_minus_of z) = z := by
    intro z hz
    dsimp only [b_minus, q_minus_of]
    rw [hRight_ψminus (ι₃_m z) (Set.mem_image_of_mem _ hz), hLeft_ιBin3 z hz]

  
  have hScap_sub_Qcap : S_cap ⊆ Q_cap_W := by
    rintro w ((⟨y, hyF1, rfl⟩ | ⟨y, hyF2, rfl⟩) | ⟨y, hyF3, rfl⟩)
    · 
      rcases hyF1 with ⟨hy_bdry, hy_not_tri⟩
      dsimp only [Function.comp_apply]
      rw [← (hSpec_bplus y hy_bdry).2]
      refine Set.mem_image_of_mem _ ⟨hS3_sub_M3 (hMaps_bplus hy_bdry), ?_⟩
      rintro ⟨u, ⟨hu_mod, hu0, hu1, hu01⟩, hu_eq⟩
      have hbdry_u : Φ_tube u ∈ M₃.bdryCarrier := by
        rw [hu_eq, hBdry_M3]; exact Or.inl (hMaps_bplus hy_bdry)
      rcases (hBdry_Φtube u hu_mod).mp hbdry_u with hu2_0 | hu2_1
      · let p_u : R3 := (1 - u 0 - u 1) • B'₀ + u 0 • B'₁ + u 1 • B'₂
        have hp_tri : p_u ∈ wtRelOpenTri3 B'₀ B'₁ B'₂ :=
          ⟨1 - u 0 - u 1, u 0, u 1, by linarith, hu0, hu1, by ring, rfl⟩
        have hp_conv : p_u ∈ convexHull ℝ ({B'₀, B'₁, B'₂} : Set R3) :=
          (hConvHull3 B'₀ B'₁ B'₂ p_u).mpr
            ⟨1 - u 0 - u 1, u 0, u 1, by linarith, le_of_lt hu0, le_of_lt hu1, by ring, rfl⟩
        rw [← hInter_Pbdry] at hp_conv
        have hψ_eq : ψ_plus_W p_u = ψ_plus_W y := by
          dsimp only [ψ_plus_W, p_u]
          rw [← hΦtube_0 u hu_mod hu2_0, hu_eq, (hSpec_bplus y hy_bdry).2]
        exact hy_not_tri (hInj_ψplus hp_conv.2 hy_bdry hψ_eq ▸ hp_tri)
      · let q_f : R3 := srbFlip b_flip (
          ((2 / 3 - (u 0 + u 1) / 2) • wtInnerTetVert 0) +
          ((1 / 6 + u 0 / 2) • wtInnerTetVert 1) +
          ((1 / 6 + u 1 / 2) • wtInnerTetVert 2))
        have hqf_bdry : q_f ∈ wtBdryHomTet (1 / 4) := hInnerCombo_bdry14 u hu_mod
        have hι_eq : ι₃_m (b_plus y) = ι₃_m (b_minus q_f) := by
          rw [← hu_eq, hΦtube_1 u hu_mod hu2_1, ← (hSpec_bminus q_f hqf_bdry).2]
        have hb_eq : b_plus y = b_minus q_f :=
          hInj_ι3 (hS3_sub_M3 (hMaps_bplus hy_bdry)) (hBin3_sub_M3 (hMaps_bminus hqf_bdry)) hι_eq
        exact Set.disjoint_left.mp hDisj_S3Bin3 (hMaps_bplus hy_bdry)
          (hb_eq ▸ hMaps_bminus hqf_bdry)
    · 
      have hy_PR : y ∈ P_prism ∩ R_star := hyF2
      rw [hInter_PR] at hy_PR
      obtain ⟨u, hu_mod, hu_rim, rfl⟩ := hy_PR
      dsimp only [Function.comp_apply]
      rw [hLeft_Ψprism u hu_mod]
      refine Set.mem_image_of_mem _ ⟨hMaps_Φtube hu_mod, ?_⟩
      rintro ⟨u', ⟨hu'_mod, hu'0, hu'1, hu'01⟩, hu'_eq⟩
      have hu_eq : u' = u := hInj_Φtube hu'_mod hu_mod hu'_eq
      rw [hu_eq] at hu'0 hu'1 hu'01
      rcases hu_rim with h0 | h1 | h01 <;> linarith
    · 
      have hy_ΔR : y ∈ Δ_top ∩ R_star := hyF3
      rw [hInter_ΔR] at hy_ΔR
      rcases hy_ΔR with ⟨hy_bdryΔ, hy_not_triM⟩
      have hψy_bdry : Ψ_in y ∈ wtBdryHomTet (1 / 4) := by
        rw [← hImg_Ψin_bdry]; exact Set.mem_image_of_mem _ hy_bdryΔ
      let q : R3 := srbFlip b_flip (Ψ_in y)
      have hq_bdry : q ∈ wtBdryHomTet (1 / 4) := hFlip_bdry14 _ hψy_bdry
      dsimp only [Function.comp_apply]
      change zhStdTetEmbed W₁₁.n t₀ q ∈ Q_cap_W
      rw [← (hSpec_bminus q hq_bdry).2]
      refine Set.mem_image_of_mem _ ⟨hBin3_sub_M3 (hMaps_bminus hq_bdry), ?_⟩
      rintro ⟨u, ⟨hu_mod, hu0, hu1, hu01⟩, hu_eq⟩
      have hbdry_u : Φ_tube u ∈ M₃.bdryCarrier := by
        rw [hu_eq, hBdry_M3]; exact Or.inr (hMaps_bminus hq_bdry)
      rcases (hBdry_Φtube u hu_mod).mp hbdry_u with hu2_0 | hu2_1
      · let p_u : R3 := (1 - u 0 - u 1) • B'₀ + u 0 • B'₁ + u 1 • B'₂
        have hp_conv : p_u ∈ convexHull ℝ ({B'₀, B'₁, B'₂} : Set R3) :=
          (hConvHull3 B'₀ B'₁ B'₂ p_u).mpr
            ⟨1 - u 0 - u 1, u 0, u 1, by linarith, le_of_lt hu0, le_of_lt hu1, by ring, rfl⟩
        rw [← hInter_Pbdry] at hp_conv
        have hι_eq : ι₃_m (b_minus q) = ι₃_m (b_plus p_u) := by
          rw [← hu_eq, hΦtube_0 u hu_mod hu2_0, ← (hSpec_bplus p_u hp_conv.2).2]
        have hb_eq : b_minus q = b_plus p_u :=
          hInj_ι3 (hBin3_sub_M3 (hMaps_bminus hq_bdry)) (hS3_sub_M3 (hMaps_bplus hp_conv.2)) hι_eq
        exact Set.disjoint_left.mp hDisj_S3Bin3 (hb_eq ▸ hMaps_bplus hp_conv.2)
          (hMaps_bminus hq_bdry)
      · obtain ⟨hΨp_eq, hΨin_eq⟩ := hΨprism_1 u hu_mod hu2_1
        have hΨp_tri : Ψ_prism u ∈ wtRelOpenTri3 M_b0 M_b1 M_b2 :=
          ⟨1 - u 0 - u 1, u 0, u 1, by linarith, hu0, hu1, by ring, hΨp_eq⟩
        have hΨp_conv : Ψ_prism u ∈ convexHull ℝ ({M_b0, M_b1, M_b2} : Set R3) :=
          (hConvHull3 M_b0 M_b1 M_b2 (Ψ_prism u)).mpr
            ⟨1 - u 0 - u 1, u 0, u 1, by linarith, le_of_lt hu0, le_of_lt hu1, by ring, hΨp_eq⟩
        rw [← hInter_ΔP] at hΨp_conv
        have htet_eq : zhStdTetEmbed W₁₁.n t₀ (srbFlip b_flip (Ψ_in y)) =
            zhStdTetEmbed W₁₁.n t₀ (srbFlip b_flip (Ψ_in (Ψ_prism u))) := by
          change zhStdTetEmbed W₁₁.n t₀ q = _
          rw [← (hSpec_bminus q hq_bdry).2, ← hu_eq, hΦtube_1 u hu_mod hu2_1, ← hΨin_eq]
        have hflip_eq : srbFlip b_flip (Ψ_in y) = srbFlip b_flip (Ψ_in (Ψ_prism u)) :=
          hInj_tetEmbed htet_eq
        have hpsi_eq : Ψ_in y = Ψ_in (Ψ_prism u) := by
          rw [← hFlip_inv (Ψ_in y), hflip_eq, hFlip_inv]
        have hy_eq : y = Ψ_prism u := by
          rw [← hLeft_Ψin y hy_bdryΔ.1, hpsi_eq, hLeft_Ψin (Ψ_prism u) hΨp_conv.1]
        exact hy_not_triM (hy_eq ▸ hΨp_tri)

  
  let E_comp : Set (Fin W₁₁.n → ℝ) :=
    X_skel ∪ ι₃_m '' (Φ_tube '' D_prism_model) ∪
      zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4)

  have hScap_sub_Ecomp : S_cap ⊆ E_comp := by
    rintro w ((⟨y, hyF1, rfl⟩ | ⟨y, hyF2, rfl⟩) | ⟨y, hyF3, rfl⟩)
    · exact Or.inl (Or.inl (hMaps_gskel_inv (hBdry18_Pext y hyF1.1)))
    · exact Or.inl (Or.inr
        (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (hMaps_Ψprism_inv hyF2.1))))
    · exact Or.inr (Set.mem_image_of_mem _ (hFlip_closedTet _ (hMaps_Ψin hyF3.1)))

  have hQint_compl_eq : Q_cap_W \ S_cap = W₁₁.carrier \ E_comp := by
    ext w
    constructor
    · rintro ⟨⟨z, ⟨hzM, hz_nop⟩, rfl⟩, hw_nS⟩
      refine ⟨?_, ?_⟩
      · rw [← hUnion_W]
        exact Or.inr (Or.inl (Set.mem_image_of_mem _ hzM))
      · rintro ((hwX | ⟨_, ⟨u, hu_mod, rfl⟩, hu_eq⟩) | ⟨q, hq_cl, hq_eq⟩)
        · have hw_S3 : ι₃_m z ∈ ι₃_m '' S_bdry₃ := by
            rw [← hInter_XB3]
            exact ⟨hwX, Or.inl (Set.mem_image_of_mem _ hzM)⟩
          obtain ⟨z', hz'S3, hz'_eq⟩ := hw_S3
          have hz_eq : z' = z := hInj_ι3 (hS3_sub_M3 hz'S3) hzM hz'_eq
          have hzS3 : z ∈ S_bdry₃ := hz_eq ▸ hz'S3
          let y : R3 := y_plus_of z
          have hy_bdry : y ∈ C_bdry18 := hMaps_yplus hzS3
          have hbp_y : b_plus y = z := hRight_bplus z hzS3
          have hw_proj : g_skel_inv (torus3Proj y) = ι₃_m z := by
            rw [← (hSpec_bplus y hy_bdry).2, hbp_y]
          by_cases hy_tri : y ∈ wtRelOpenTri3 B'₀ B'₁ B'₂
          · obtain ⟨α₀, α₁, α₂, hα0, hα1, hα2, hαsum, hy_eq⟩ := hy_tri
            let u : R3 := BraidClosure.mkR3 α₁ α₂ 0
            have hu_mod : u ∈ D_prism_model :=
              ⟨le_of_lt hα1, le_of_lt hα2, by change α₁ + α₂ ≤ 1; linarith, le_rfl, zero_le_one⟩
            have hu_open : u ∈ D_prism_open :=
              ⟨hu_mod, hα1, hα2, by change α₁ + α₂ < 1; linarith⟩
            have hp_eq : (1 - u 0 - u 1) • B'₀ + u 0 • B'₁ + u 1 • B'₂ = y := by
              change (1 - α₁ - α₂) • B'₀ + α₁ • B'₁ + α₂ • B'₂ = y
              have h1 : 1 - α₁ - α₂ = α₀ := by linarith
              rw [h1, hy_eq]
            have hιu : ι₃_m (Φ_tube u) = ι₃_m z := by
              rw [hΦtube_0 u hu_mod rfl, hp_eq, hw_proj]
            exact hz_nop ⟨u, hu_open, hInj_ι3 (hMaps_Φtube hu_mod) hzM hιu⟩
          · exact hw_nS (Or.inl (Or.inl ⟨y, ⟨hy_bdry, hy_tri⟩, hw_proj⟩))
        · have hzu : Φ_tube u = z := hInj_ι3 (hMaps_Φtube hu_mod) hzM hu_eq
          have hu_rim : u 0 = 0 ∨ u 1 = 0 ∨ u 0 + u 1 = 1 := by
            by_contra hnot
            rw [not_or, not_or] at hnot
            exact hz_nop ⟨u, ⟨hu_mod,
              lt_of_le_of_ne hu_mod.1 (Ne.symm hnot.1),
              lt_of_le_of_ne hu_mod.2.1 (Ne.symm hnot.2.1),
              lt_of_le_of_ne hu_mod.2.2.1 hnot.2.2⟩, hzu⟩
          let y : R3 := Ψ_prism u
          have hyF2 : y ∈ F₂ := by
            change y ∈ P_prism ∩ R_star
            rw [hInter_PR]
            exact ⟨u, hu_mod, hu_rim, rfl⟩
          refine hw_nS (Or.inl (Or.inr ⟨y, hyF2, ?_⟩))
          dsimp only [Function.comp_apply, y]
          rw [hLeft_Ψprism u hu_mod, hzu]
        · have hq_nopen : q ∉ wtOpenHomTet (1 / 4) := fun hop =>
            Set.disjoint_left.mp hDisj_M3 (Set.mem_image_of_mem _ hzM)
              (hq_eq ▸ Set.mem_image_of_mem _ hop)
          have hqf_bdry : srbFlip b_flip q ∈ Ψ_in '' (Δ_top \ interior Δ_top) := by
            rw [hImg_Ψin_bdry]
            exact hFlip_bdry14 q ⟨hq_cl, hq_nopen⟩
          obtain ⟨y, hy_bdryΔ, hy_psi⟩ := hqf_bdry
          have hflip_psi : srbFlip b_flip (Ψ_in y) = q := by
            rw [hy_psi, hFlip_inv]
          by_cases hy_triM : y ∈ wtRelOpenTri3 M_b0 M_b1 M_b2
          · obtain ⟨α₀, α₁, α₂, hα0, hα1, hα2, hαsum, hy_eq⟩ := hy_triM
            let u : R3 := BraidClosure.mkR3 α₁ α₂ 1
            have hu_mod : u ∈ D_prism_model :=
              ⟨le_of_lt hα1, le_of_lt hα2, by change α₁ + α₂ ≤ 1; linarith, zero_le_one, le_rfl⟩
            have hu_open : u ∈ D_prism_open :=
              ⟨hu_mod, hα1, hα2, by change α₁ + α₂ < 1; linarith⟩
            obtain ⟨hΨp_eq, hΨin_eq⟩ := hΨprism_1 u hu_mod rfl
            have hΨp_y : Ψ_prism u = y := by
              rw [hΨp_eq]
              change (1 - α₁ - α₂) • M_b0 + α₁ • M_b1 + α₂ • M_b2 = y
              have h1 : 1 - α₁ - α₂ = α₀ := by linarith
              rw [h1, hy_eq]
            rw [hΨp_y] at hΨin_eq
            have hιu : ι₃_m (Φ_tube u) = ι₃_m z := by
              rw [hΦtube_1 u hu_mod rfl, ← hΨin_eq, hflip_psi, hq_eq]
            exact hz_nop ⟨u, hu_open, hInj_ι3 (hMaps_Φtube hu_mod) hzM hιu⟩
          · have hyF3 : y ∈ F₃ := by
              change y ∈ Δ_top ∩ R_star
              rw [hInter_ΔR]
              exact ⟨hy_bdryΔ, hy_triM⟩
            refine hw_nS (Or.inr ⟨y, hyF3, ?_⟩)
            dsimp only [Function.comp_apply]
            rw [hflip_psi, hq_eq]
    · rintro ⟨hwW, hw_nE⟩
      rw [← hUnion_W] at hwW
      have hwB3 : w ∈ B₃ := hwW.resolve_left (fun hX => hw_nE (Or.inl (Or.inl hX)))
      have hwM3 : w ∈ ι₃_m '' M₃.carrier := hwB3.resolve_right (fun hT => hw_nE (Or.inr hT))
      obtain ⟨z, hzM, rfl⟩ := hwM3
      refine ⟨⟨z, ⟨hzM, ?_⟩, rfl⟩, fun hS => hw_nE (hScap_sub_Ecomp hS)⟩
      rintro ⟨u, hu_open, rfl⟩
      exact hw_nE (Or.inl (Or.inr (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hu_open.1))))

  have hComp_Ecomp : IsCompact E_comp :=
    (hComp_Xskel.union ((hComp_Dprism.image_of_continuousOn hCont_Φtube).image hCont_ι3)).union
      (hComp_Uin.image hCont_tetEmbed)

  have hOpen_Qint_W : ∃ U_int : Set (Fin W₁₁.n → ℝ),
      IsOpen U_int ∧ U_int ∩ W₁₁.carrier = Q_cap_W \ S_cap := by
    refine ⟨E_compᶜ, hComp_Ecomp.isClosed.isOpen_compl, ?_⟩
    rw [hQint_compl_eq]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
    exact and_comm

  exact ⟨hInj_tetEmbed, hComp_W11, hQcap_sub_B3, hScap_sub_Qcap, hQint_compl_eq, hOpen_Qint_W,
    ⟨b_plus, y_plus_of, b_minus, q_minus_of,
     hCont_bplus, hCont_yplus, hMaps_bplus, hMaps_yplus, hSpec_bplus, hRight_bplus,
     hCont_bminus, hCont_qminus, hMaps_bminus, hMaps_qminus, hSpec_bminus, hRight_bminus⟩⟩


theorem surgered_shell_corner_rounded_bicollar : ∀ (W₁₁ M₃ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι₃_m : (Fin M₃.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X_skel : Set (Fin W₁₁.n → ℝ))
    (S_bdry₃ B_in₃ : Set (Fin M₃.n → ℝ))
    (g_skel : (Fin W₁₁.n → ℝ) → Torus3)
    (g_skel_inv : Torus3 → (Fin W₁₁.n → ℝ))
    (f_plus f_minus : Finset (Fin M₃.n))
    (v_plus v_minus : Fin 3 → Fin M₃.n)
    (B₀ B₁ B₂ : R3)
    (P_prism R_star : Set R3)
    (Ψ_in Ψ_in_inv Ψ_prism Ψ_prism_inv Ψ_star Ψ_star_inv : R3 → R3)
    (H_col : ((Fin M₃.n → ℝ) × ℝ) → (Fin M₃.n → ℝ))
    (H_col_inv : (Fin M₃.n → ℝ) → ((Fin M₃.n → ℝ) × ℝ))
    (b_flip : Bool)
    (Φ_wide : R3 → (Fin M₃.n → ℝ)),
    let P_ext := (Set.univ : Set Torus3) \ (torus3Proj '' openCube3 (1 / 8))
    let B₃ := (ι₃_m '' M₃.carrier) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4))
    let O_dom := B₃ ∪ (g_skel_inv ∘ torus3Proj) '' (openCube3 (5 / 32) \ openCube3 (1 / 8))
    let B'₀ := (2 / 3 : ℝ) • B₀ + (1 / 6 : ℝ) • B₁ + (1 / 6 : ℝ) • B₂
    let B'₁ := (1 / 6 : ℝ) • B₀ + (2 / 3 : ℝ) • B₁ + (1 / 6 : ℝ) • B₂
    let B'₂ := (1 / 6 : ℝ) • B₀ + (1 / 6 : ℝ) • B₁ + (2 / 3 : ℝ) • B₂
    let Δ_top := wtDeltaTop B'₀ B'₁ B'₂
    let M_b0 := wtTabMid B'₀ B'₁ B'₂ B'₀
    let M_b1 := wtTabMid B'₀ B'₁ B'₂ B'₁
    let M_b2 := wtTabMid B'₀ B'₁ B'₂ B'₂
    let D_prism_model := {u : R3 | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1 ∧ 0 ≤ u 2 ∧ u 2 ≤ 1}
    let U_in_tet := wtClosedHomTet (1 / 4)
    let M₃_ext := (M₃.bdryCarrier ×ˢ Set.Icc (-1 : ℝ) 0) ∪ (M₃.carrier ×ˢ {(0 : ℝ)})
    let D_wide := {u : R3 | -(1 / 12 : ℝ) ≤ u 0 ∧ -(1 / 12 : ℝ) ≤ u 1 ∧
      u 0 + u 1 ≤ 13 / 12 ∧ 0 ≤ u 2 ∧ u 2 ≤ 1}
    let O_wide_full := {u : R3 | -(1 / 12 : ℝ) < u 0 ∧ -(1 / 12 : ℝ) < u 1 ∧
      u 0 + u 1 < 13 / 12 ∧ 0 ≤ u 2 ∧ u 2 ≤ 1}
    let wtFlip_b : R3 → R3 := fun u => if b_flip then BraidClosure.mkR3 (u 1) (u 0) (u 2) else u
    IsZHOrientablePLMan3 W₁₁ →
    t₀ ∈ W₁₁.tets →
    IsZHOrientablePLMan3 M₃ →
    Set.InjOn ι₃_m M₃.carrier →
    IsCompact X_skel →
    Disjoint X_skel (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) →
    Disjoint (ι₃_m '' M₃.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) →
    X_skel ∪ B₃ = W₁₁.carrier →
    IsClosed S_bdry₃ →
    IsClosed B_in₃ →
    Disjoint S_bdry₃ B_in₃ →
    M₃.bdryCarrier = S_bdry₃ ∪ B_in₃ →
    ι₃_m '' B_in₃ = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) →
    X_skel ∩ B₃ = ι₃_m '' S_bdry₃ →
    ContinuousOn g_skel X_skel →
    ContinuousOn g_skel_inv P_ext →
    Set.MapsTo g_skel X_skel P_ext →
    Set.MapsTo g_skel_inv P_ext X_skel →
    (∀ w ∈ X_skel, g_skel_inv (g_skel w) = w) →
    (∀ q ∈ P_ext, g_skel (g_skel_inv q) = q) →
    g_skel '' (ι₃_m '' S_bdry₃) =
      torus3Proj '' (closedCube3 (1 / 8) \ openCube3 (1 / 8)) →
    M₃.isBdryFace f_plus →
    zhSimplexCarrier M₃.n f_plus ⊆ S_bdry₃ →
    wtNonCollinearBase B₀ B₁ B₂ →
    Function.Injective v_plus →
    Finset.univ.image v_plus = f_plus →
    (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      ι₃_m (α₀ • Pi.single (v_plus 0) 1 + α₁ • Pi.single (v_plus 1) 1 + α₂ • Pi.single (v_plus 2) 1) =
        g_skel_inv (torus3Proj (α₀ • B₀ + α₁ • B₁ + α₂ • B₂))) →
    M₃.isBdryFace f_minus →
    zhSimplexCarrier M₃.n f_minus ⊆ B_in₃ →
    Function.Injective v_minus →
    Finset.univ.image v_minus = f_minus →
    (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      ι₃_m (α₀ • Pi.single (v_minus 0) 1 + α₁ • Pi.single (v_minus 1) 1 + α₂ • Pi.single (v_minus 2) 1) =
        zhStdTetEmbed W₁₁.n t₀ (α₀ • wtInnerTetVert 0 + α₁ • wtInnerTetVert 1 + α₂ • wtInnerTetVert 2)) →
    IsClosed Δ_top →
    IsClosed P_prism →
    IsClosed R_star →
    Δ_top ⊆ openCube3 (1 / 8) →
    Δ_top ∪ P_prism ∪ R_star = closedCube3 (1 / 8) →
    Δ_top ∩ P_prism = convexHull ℝ {M_b0, M_b1, M_b2} →
    P_prism ∩ (closedCube3 (1 / 8) \ openCube3 (1 / 8)) = convexHull ℝ {B'₀, B'₁, B'₂} →
    R_star ∩ (closedCube3 (1 / 8) \ openCube3 (1 / 8)) =
      (closedCube3 (1 / 8) \ openCube3 (1 / 8)) \ wtRelOpenTri3 B'₀ B'₁ B'₂ →
    Δ_top ∩ R_star = (Δ_top \ interior Δ_top) \ wtRelOpenTri3 M_b0 M_b1 M_b2 →
    P_prism ∩ R_star =
      {y : R3 | ∃ u ∈ D_prism_model, (u 0 = 0 ∨ u 1 = 0 ∨ u 0 + u 1 = 1) ∧ y = Ψ_prism u} →
    ContinuousOn Ψ_in Δ_top →
    ContinuousOn Ψ_in_inv U_in_tet →
    Set.MapsTo Ψ_in Δ_top U_in_tet →
    Set.MapsTo Ψ_in_inv U_in_tet Δ_top →
    (∀ y ∈ Δ_top, Ψ_in_inv (Ψ_in y) = y) →
    (∀ u ∈ U_in_tet, Ψ_in (Ψ_in_inv u) = u) →
    Ψ_in '' (Δ_top \ interior Δ_top) = wtBdryHomTet (1 / 4) →
    ContinuousOn Ψ_prism D_prism_model →
    ContinuousOn Ψ_prism_inv P_prism →
    Set.MapsTo Ψ_prism D_prism_model P_prism →
    Set.MapsTo Ψ_prism_inv P_prism D_prism_model →
    (∀ u ∈ D_prism_model, Ψ_prism_inv (Ψ_prism u) = u) →
    (∀ y ∈ P_prism, Ψ_prism (Ψ_prism_inv y) = y) →
    (∀ u ∈ D_prism_model, u 2 = 0 →
      Ψ_prism u = (1 - u 0 - u 1) • B'₀ + u 0 • B'₁ + u 1 • B'₂) →
    (∀ u ∈ D_prism_model, u 2 = 1 →
      Ψ_prism u = (1 - u 0 - u 1) • M_b0 + u 0 • M_b1 + u 1 • M_b2 ∧
      Ψ_in (Ψ_prism u) =
        ((2 / 3 - (u 0 + u 1) / 2) • wtInnerTetVert 0) +
        ((1 / 6 + u 0 / 2) • wtInnerTetVert 1) +
        ((1 / 6 + u 1 / 2) • wtInnerTetVert 2)) →
    ContinuousOn Ψ_star (closedCube3 1) →
    ContinuousOn Ψ_star_inv R_star →
    Set.MapsTo Ψ_star (closedCube3 1) R_star →
    Set.MapsTo Ψ_star_inv R_star (closedCube3 1) →
    (∀ x ∈ closedCube3 1, Ψ_star_inv (Ψ_star x) = x) →
    (∀ y ∈ R_star, Ψ_star (Ψ_star_inv y) = y) →
    Ψ_star '' (closedCube3 1 \ openCube3 1) =
      ((closedCube3 (1 / 8) \ openCube3 (1 / 8)) \ wtRelOpenTri3 B'₀ B'₁ B'₂) ∪
      (P_prism ∩ R_star) ∪ (Δ_top ∩ R_star) →
    ContinuousOn H_col M₃_ext →
    ContinuousOn H_col_inv M₃.carrier →
    Set.MapsTo H_col M₃_ext M₃.carrier →
    Set.MapsTo H_col_inv M₃.carrier M₃_ext →
    (∀ p ∈ M₃_ext, H_col_inv (H_col p) = p) →
    (∀ w ∈ M₃.carrier, H_col (H_col_inv w) = w) →
    (∀ b ∈ M₃.bdryCarrier, H_col (b, -1) = b) →
    (∀ p ∈ M₃_ext, H_col p ∈ M₃.bdryCarrier ↔ (p.1 ∈ M₃.bdryCarrier ∧ p.2 = -1)) →
    ContinuousOn Φ_wide D_wide →
    Set.InjOn Φ_wide D_wide →
    Set.MapsTo Φ_wide D_wide M₃.carrier →
    (∀ u ∈ D_wide, Φ_wide u ∈ M₃.bdryCarrier ↔ (u 2 = 0 ∨ u 2 = 1)) →
    (∀ u ∈ D_wide, u 2 = 0 →
      Φ_wide u = ((2 / 3 - (u 0 + u 1) / 2) • Pi.single (v_plus 0) 1) +
        ((1 / 6 + u 0 / 2) • Pi.single (v_plus 1) 1) +
        ((1 / 6 + u 1 / 2) • Pi.single (v_plus 2) 1)) →
    (∀ u ∈ D_wide, u 2 = 1 →
      Φ_wide u = ((2 / 3 - (u 0 + u 1) / 2) • Pi.single (v_minus 0) 1) +
        ((1 / 6 + u 0 / 2) • Pi.single (v_minus (if b_flip then 2 else 1)) 1) +
        ((1 / 6 + u 1 / 2) • Pi.single (v_minus (if b_flip then 1 else 2)) 1)) →
    (∃ U_tube : Set (Fin M₃.n → ℝ), IsOpen U_tube ∧ U_tube ∩ M₃.carrier = Φ_wide '' O_wide_full) →
    ∃ (Φ_tube : R3 → (Fin M₃.n → ℝ))
      (Q_cap_W S_cap : Set (Fin W₁₁.n → ℝ))
      (e_W : R3 → (Fin W₁₁.n → ℝ)),
      ContinuousOn Φ_tube D_prism_model ∧
      Set.InjOn Φ_tube D_prism_model ∧
      Set.MapsTo Φ_tube D_prism_model M₃.carrier ∧
      (∀ u ∈ D_prism_model, Φ_tube u ∈ M₃.bdryCarrier ↔ (u 2 = 0 ∨ u 2 = 1)) ∧
      (∀ u ∈ D_prism_model, u 2 = 0 →
        ι₃_m (Φ_tube u) = g_skel_inv (torus3Proj ((1 - u 0 - u 1) • B'₀ + u 0 • B'₁ + u 1 • B'₂))) ∧
      (∀ u ∈ D_prism_model, u 2 = 1 →
        ι₃_m (Φ_tube u) = zhStdTetEmbed W₁₁.n t₀ (wtFlip_b (
          ((2 / 3 - (u 0 + u 1) / 2) • wtInnerTetVert 0) +
          ((1 / 6 + u 0 / 2) • wtInnerTetVert 1) +
          ((1 / 6 + u 1 / 2) • wtInnerTetVert 2)))) ∧
      Q_cap_W = ι₃_m '' (M₃.carrier \
        Φ_tube '' {u ∈ D_prism_model | 0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 < 1}) ∧
      IsCompact Q_cap_W ∧
      Q_cap_W ⊆ B₃ ∧
      S_cap ⊆ Q_cap_W ∧
      (∃ U_int : Set (Fin W₁₁.n → ℝ), IsOpen U_int ∧ U_int ∩ W₁₁.carrier = Q_cap_W \ S_cap) ∧
      ContinuousOn e_W (closedCube3 (5 / 4) \ openCube3 (3 / 4)) ∧
      Set.InjOn e_W (closedCube3 (5 / 4) \ openCube3 (3 / 4)) ∧
      Set.MapsTo e_W (closedCube3 (5 / 4) \ openCube3 (3 / 4)) O_dom ∧
      (∃ U_bic : Set (Fin W₁₁.n → ℝ),
        IsOpen U_bic ∧ U_bic ∩ W₁₁.carrier = e_W '' (openCube3 (5 / 4) \ closedCube3 (3 / 4))) ∧
      e_W '' (closedCube3 1 \ openCube3 1) = S_cap ∧
      e_W '' (closedCube3 1 \ openCube3 (3 / 4)) ⊆ Q_cap_W ∧
      (∀ x ∈ closedCube3 (5 / 4) \ openCube3 1, e_W x ∈ Q_cap_W → x ∈ closedCube3 1 \ openCube3 1) ∧
      ((Q_cap_W \ S_cap) \ e_W '' (closedCube3 1 \ openCube3 (3 / 4))).Nonempty ∧
      (∀ x ∈ closedCube3 1 \ openCube3 1,
        Ψ_star x ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) →
          e_W x = g_skel_inv (torus3Proj (Ψ_star x))) ∧
      (∀ x ∈ closedCube3 1 \ openCube3 1,
        Ψ_star x ∈ P_prism →
          e_W x = ι₃_m (Φ_tube (Ψ_prism_inv (Ψ_star x)))) ∧
      (∀ x ∈ closedCube3 1 \ openCube3 1,
        Ψ_star x ∈ Δ_top →
          e_W x = zhStdTetEmbed W₁₁.n t₀ (wtFlip_b (Ψ_in (Ψ_star x)))) :=
by
  classical
  intro W₁₁ M₃ t₀ ι₃_m X_skel S_bdry₃ B_in₃ g_skel g_skel_inv f_plus f_minus v_plus v_minus
    B₀ B₁ B₂ P_prism R_star Ψ_in Ψ_in_inv Ψ_prism Ψ_prism_inv Ψ_star Ψ_star_inv
    H_col H_col_inv b_flip Φ_wide
    P_ext B₃ O_dom B'₀ B'₁ B'₂ Δ_top M_b0 M_b1 M_b2 D_prism_model U_in_tet
    M₃_ext D_wide O_wide_full wtFlip_b
    hMan_W ht₀ hMan_M3 hInj_ι3 hComp_Xskel _hDisj_Xskel hDisj_M3 hUnion_W
    hClosed_S3 hClosed_Bin3 hDisj_S3Bin3 hBdry_M3 hImg_Bin3 hInter_XB3
    hCont_gskel hCont_gskel_inv hMaps_gskel hMaps_gskel_inv hLeft_gskel hRight_gskel hImg_S3
    _hf_plus_bdry _hf_plus_sub hNonColl_B _hInj_vplus _hImg_vplus hvplus_combo
    _hf_minus_bdry _hf_minus_sub _hInj_vminus _hImg_vminus hvminus_combo
    hClosed_Δtop hClosed_Pprism hClosed_Rstar hΔtop_sub18 _hUnion_cube18
    hInter_ΔP hInter_Pbdry hInter_Rbdry hInter_ΔR hInter_PR
    hCont_Ψin hCont_Ψin_inv hMaps_Ψin hMaps_Ψin_inv hLeft_Ψin hRight_Ψin hImg_Ψin_bdry
    hCont_Ψprism hCont_Ψprism_inv hMaps_Ψprism hMaps_Ψprism_inv hLeft_Ψprism hRight_Ψprism
    hΨprism_0 hΨprism_1
    hCont_Ψstar hCont_Ψstar_inv hMaps_Ψstar hMaps_Ψstar_inv hLeft_Ψstar hRight_Ψstar
    hImg_Ψstar_bdry
    hCont_Hcol hCont_Hcol_inv hMaps_Hcol hMaps_Hcol_inv hLeft_Hcol hRight_Hcol
    hBdryFix_Hcol hBdryIff_Hcol
    hCont_Φwide hInj_Φwide hMaps_Φwide hBdry_Φwide hΦwide_0 hΦwide_1 hOpen_Φwide

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_mkR3 : ∀ {X : Type} [TopologicalSpace X] {f₀ f₁ f₂ : X → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro X _ f₀ f₁ f₂ h0 h1 h2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> [exact h0; exact h1; exact h2]
  have hMkR3_eta : ∀ u : R3, BraidClosure.mkR3 (u 0) (u 1) (u 2) = u := by
    intro u; ext i; fin_cases i <;> rfl
  have hCont_ι3 : Continuous ι₃_m := ι₃_m.continuous_of_finiteDimensional
  have hCont_tetEmbed : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
    unfold zhStdTetEmbed zhTetBaryComb
    exact (((continuous_const.sub (hCont_coord 0) |>.sub (hCont_coord 1) |>.sub (hCont_coord 2)).smul
      continuous_const).add ((hCont_coord 0).smul continuous_const) |>.add
      ((hCont_coord 1).smul continuous_const) |>.add ((hCont_coord 2).smul continuous_const))
  have hCont_proj : Continuous torus3Proj :=
    (continuous_quot_mk.comp (hCont_coord 0)).prodMk
      ((continuous_quot_mk.comp (hCont_coord 1)).prodMk (continuous_quot_mk.comp (hCont_coord 2)))
  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| < B} := by ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M := le_max_right B 0
    have hBM : B ≤ M := le_max_left B 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := by
      intro i; have hi : |x i| ≤ M := le_trans (hx i) hBM; have h0 := abs_nonneg (x i); nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnn := norm_nonneg x
    nlinarith

  have hBdrySubCarr_M3 : M₃.bdryCarrier ⊆ M₃.carrier := by
    rintro w ⟨f, hf, hw⟩
    have hlen : 0 < (M₃.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      rw [hf.2]; exact zero_lt_one
    obtain ⟨t, ht_mem⟩ := List.exists_mem_of_length_pos hlen
    rw [List.mem_filter] at ht_mem
    have hf_sub_t : f ⊆ zhTetFinset t := of_decide_eq_true ht_mem.2
    exact ⟨t, ht_mem.1, hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hif => hi (hf_sub_t hif))⟩

  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl

  
  obtain ⟨hCont_rhoTri, _hCont_clampRho, _hCont_clampSig, hCont_invS,
      _hRhoTri_nn, _hRhoTri_scale, _hScale_comp, _hScale_one, hRhoTri_iff,
      hCont_clamp3, _hCont_invClamp3, hMaps_clamp3, hMaps_invClamp3,
      hClamp3_spec, hRight_clamp3, hInvS_98_iff⟩ := srb_clamp_bicollar_coord_bijection

  have hClosed_bdryM3 : IsClosed M₃.bdryCarrier := by
    rw [hBdry_M3]; exact hClosed_S3.union hClosed_Bin3

  let Φ_tube : R3 → (Fin M₃.n → ℝ) := srbPhiTube H_col Φ_wide
  let D_prism_open : Set R3 := {u ∈ D_prism_model | 0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 < 1}

  obtain ⟨hCont_extTube, hInj_extTube, hMaps_extTube, hComp_extDiff,
      hCont_Φtube, hInj_Φtube, hMaps_Φtube, hBdry_Φtube,
      hΦtube_wide0, hΦtube_wide1, hComp_M3_drill⟩ :=
    srb_extended_wide_tube_and_collar_openness M₃ H_col H_col_inv Φ_wide
      hClosed_bdryM3 hCont_Hcol hCont_Hcol_inv hMaps_Hcol hMaps_Hcol_inv
      hLeft_Hcol hRight_Hcol hBdryFix_Hcol hBdryIff_Hcol
      hCont_Φwide hInj_Φwide hMaps_Φwide hBdry_Φwide hOpen_Φwide

  obtain ⟨hCont_cubeNorm, hCont_betaPlus, hCont_uPlus, hCont_rhoHatPlus,
      hCont_betaIn, hCont_uIn, hCont_rhoHatIn, hCont_tetGauge, hCont_flip, hFlip_inv,
      hCube_iff_norm, hCubeNorm_smul, hBeta_wide_props, hBetaIn_ident,
      hCubeBdry18_props, hTet_iff_gauge, hGauge_flip, hGauge_homog,
      hTetBdry14_props, hInj_proj_532, hCout_proj_Pext, hClosed_Pext532⟩ :=
    srb_end_cap_gauges_and_collar_shells B₀ B₁ B₂ b_flip hNonColl_B

  
  have hWide0_iota : ∀ u0 u1 : ℝ, srbRhoTri u0 u1 ≤ 5 / 4 →
      ι₃_m (Φ_wide (BraidClosure.mkR3 u0 u1 0)) =
        g_skel_inv (torus3Proj (srbBetaPlus B₀ B₁ B₂ u0 u1)) := by
    intro u0 u1 hrho
    obtain ⟨hu0, hu1, hu01⟩ := ((hRhoTri_iff u0 u1).2.2.1).mp hrho
    have hu_wide : BraidClosure.mkR3 u0 u1 0 ∈ D_wide :=
      ⟨hu0, hu1, hu01, le_rfl, zero_le_one⟩
    obtain ⟨hα0, hα1, hα2, hαsum, hBetaEq, _⟩ := hBeta_wide_props u0 u1 hrho
    rw [hΦwide_0 _ hu_wide rfl]
    change ι₃_m (((2 / 3 - (u0 + u1) / 2) • Pi.single (v_plus 0) 1) +
      ((1 / 6 + u0 / 2) • Pi.single (v_plus 1) 1) +
      ((1 / 6 + u1 / 2) • Pi.single (v_plus 2) 1)) = _
    rw [hvplus_combo _ _ _ hα0 hα1 hα2 hαsum, ← hBetaEq]

  have hWide1_iota : ∀ u0 u1 : ℝ, srbRhoTri u0 u1 ≤ 5 / 4 →
      ι₃_m (Φ_wide (BraidClosure.mkR3 u0 u1 1)) =
        zhStdTetEmbed W₁₁.n t₀ (srbFlip b_flip (srbBetaIn u0 u1)) := by
    intro u0 u1 hrho
    obtain ⟨hu0, hu1, hu01⟩ := ((hRhoTri_iff u0 u1).2.2.1).mp hrho
    have hu_wide : BraidClosure.mkR3 u0 u1 1 ∈ D_wide :=
      ⟨hu0, hu1, hu01, zero_le_one, le_rfl⟩
    obtain ⟨hα0, hα1, hα2, hαsum, _⟩ := hBeta_wide_props u0 u1 hrho
    have hFlipBeta := (hBetaIn_ident u0 u1).2.2
    rw [hΦwide_1 _ hu_wide rfl]
    cases b_flip
    · simp only [Bool.false_eq_true, ↓reduceIte] at hFlipBeta ⊢
      change ι₃_m (((2 / 3 - (u0 + u1) / 2) • Pi.single (v_minus 0) 1) +
        ((1 / 6 + u0 / 2) • Pi.single (v_minus 1) 1) +
        ((1 / 6 + u1 / 2) • Pi.single (v_minus 2) 1)) = _
      rw [hvminus_combo _ _ _ hα0 hα1 hα2 hαsum, ← hFlipBeta]
    · simp only [↓reduceIte] at hFlipBeta ⊢
      change ι₃_m (((2 / 3 - (u0 + u1) / 2) • Pi.single (v_minus 0) 1) +
        ((1 / 6 + u0 / 2) • Pi.single (v_minus 2) 1) +
        ((1 / 6 + u1 / 2) • Pi.single (v_minus 1) 1)) = _
      have hcomm :
          ((2 / 3 - (u0 + u1) / 2) • Pi.single (v_minus 0) 1) +
          ((1 / 6 + u0 / 2) • Pi.single (v_minus 2) 1) +
          ((1 / 6 + u1 / 2) • Pi.single (v_minus 1) 1) =
          ((2 / 3 - (u0 + u1) / 2) • Pi.single (v_minus 0) 1) +
          ((1 / 6 + u1 / 2) • Pi.single (v_minus 1) 1) +
          ((1 / 6 + u0 / 2) • Pi.single (v_minus 2) 1) := by abel
      have hsum' : (2 / 3 - (u0 + u1) / 2) + (1 / 6 + u1 / 2) + (1 / 6 + u0 / 2) = 1 := by linarith
      rw [hcomm, hvminus_combo _ _ _ hα0 hα2 hα1 hsum', ← hFlipBeta]

  have hΦtube_0 : ∀ u ∈ D_prism_model, u 2 = 0 →
      ι₃_m (Φ_tube u) = g_skel_inv (torus3Proj ((1 - u 0 - u 1) • B'₀ + u 0 • B'₁ + u 1 • B'₂)) := by
    intro u hu hu2
    have hrho1 : srbRhoTri (u 0) (u 1) ≤ 1 := ((hRhoTri_iff (u 0) (u 1)).1).mpr ⟨hu.1, hu.2.1, hu.2.2.1⟩
    dsimp only [Φ_tube]
    rw [hΦtube_wide0 u hu hu2, hWide0_iota (u 0) (u 1) (le_trans hrho1 (by norm_num))]
    rfl

  have hΦtube_1 : ∀ u ∈ D_prism_model, u 2 = 1 →
      ι₃_m (Φ_tube u) = zhStdTetEmbed W₁₁.n t₀ (wtFlip_b (
        ((2 / 3 - (u 0 + u 1) / 2) • wtInnerTetVert 0) +
        ((1 / 6 + u 0 / 2) • wtInnerTetVert 1) +
        ((1 / 6 + u 1 / 2) • wtInnerTetVert 2))) := by
    intro u hu hu2
    have hrho1 : srbRhoTri (u 0) (u 1) ≤ 1 := ((hRhoTri_iff (u 0) (u 1)).1).mpr ⟨hu.1, hu.2.1, hu.2.2.1⟩
    dsimp only [Φ_tube]
    rw [hΦtube_wide1 u hu hu2, hWide1_iota (u 0) (u 1) (le_trans hrho1 (by norm_num)),
      (hBetaIn_ident (u 0) (u 1)).1]
    rfl

  
  let F₁ : Set R3 := (closedCube3 (1 / 8) \ openCube3 (1 / 8)) \ wtRelOpenTri3 B'₀ B'₁ B'₂
  let F₂ : Set R3 := P_prism ∩ R_star
  let F₃ : Set R3 := Δ_top ∩ R_star
  let F_surf : Set R3 := F₁ ∪ F₂ ∪ F₃
  let F₁_far : Set R3 := {y₀ ∈ F₁ | 9 / 8 ≤ srbRhoHatPlus B₀ B₁ B₂ y₀}
  let F₃_far : Set R3 := {y₀ ∈ F₃ | 9 / 8 ≤ srbRhoHatIn (Ψ_in y₀)}
  let F_near : Set R3 := {y₀ ∈ F₁ | srbRhoHatPlus B₀ B₁ B₂ y₀ ≤ 5 / 4} ∪ F₂ ∪
    {y₀ ∈ F₃ | srbRhoHatIn (Ψ_in y₀) ≤ 5 / 4}
  let C_near_surf : Set R3 := {c : R3 | 1 ≤ srbRhoTri (c 0) (c 1) ∧ srbRhoTri (c 0) (c 1) ≤ 5 / 4 ∧
    |c 2| ≤ 3 / 2 ∧ (srbRhoTri (c 0) (c 1) = 1 ∨ |c 2| = 3 / 2)}
  let W_near : Set R3 := {w : R3 | srbRhoTri (w 0) (w 1) ≤ 5 / 4 ∧
    srbInvS (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2) ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)}
  let C_bic : Set R3 := closedCube3 (5 / 4) \ openCube3 (3 / 4)
  let O_bic : Set R3 := openCube3 (5 / 4) \ closedCube3 (3 / 4)
  let S_1 : Set R3 := closedCube3 1 \ openCube3 1
  let C_in : Set R3 := closedCube3 1 \ openCube3 (3 / 4)
  let C_out_b : Set R3 := closedCube3 (5 / 4) \ openCube3 1
  let Q_cap_W : Set (Fin W₁₁.n → ℝ) := ι₃_m '' (M₃.carrier \ Φ_tube '' D_prism_open)
  let S_cap : Set (Fin W₁₁.n → ℝ) := ((g_skel_inv ∘ torus3Proj) '' F₁) ∪
    ((ι₃_m ∘ Φ_tube ∘ Ψ_prism_inv) '' F₂) ∪
    ((zhStdTetEmbed W₁₁.n t₀ ∘ srbFlip b_flip ∘ Ψ_in) '' F₃)

  have hComp_Qcap : IsCompact Q_cap_W := hComp_M3_drill.image hCont_ι3

  have hΨprism_1_beta : ∀ u ∈ D_prism_model, u 2 = 1 →
      Ψ_prism u = (1 - u 0 - u 1) • M_b0 + u 0 • M_b1 + u 1 • M_b2 ∧
      Ψ_in (Ψ_prism u) = srbBetaIn (u 0) (u 1) := by
    intro u hu hu2
    obtain ⟨h1, h2⟩ := hΨprism_1 u hu hu2
    exact ⟨h1, h2.trans (hBetaIn_ident (u 0) (u 1)).1.symm⟩

  obtain ⟨hCont_piBic, hMaps_piBic, hPiBic_left, hPiBic_right,
      hClosed_F1far, hClosed_Fnear, hClosed_F3far, hFsurf_union, hDisj_F13far,
      hF1_iff_hat, hF3_hat_ge1, hF3_of_hat_ge1,
      ⟨J_near, J_near_inv, _hCont_Jnear, hCont_Jnear_inv, hMaps_Jnear, hMaps_Jnear_inv,
       hLeft_Jnear, hRight_Jnear, _hJnear_bot, _hJnear_wall, _hJnear_top,
       hInter_F1_near, hInter_F3_near, hFsurf_bdry_cube, hFsurf_bdry_prism, hFsurf_bdry_Δ⟩⟩ :=
    srb_star_annulus_and_near_collar_chart B₀ B₁ B₂ P_prism R_star
      Ψ_in Ψ_in_inv Ψ_prism Ψ_prism_inv Ψ_star Ψ_star_inv
      hClosed_Δtop hClosed_Pprism hClosed_Rstar hΔtop_sub18
      hInter_Pbdry hInter_Rbdry hInter_ΔP hInter_ΔR hInter_PR
      hCont_Ψin hCont_Ψin_inv hMaps_Ψin hMaps_Ψin_inv hLeft_Ψin hRight_Ψin hImg_Ψin_bdry
      hCont_Ψprism hCont_Ψprism_inv hMaps_Ψprism hMaps_Ψprism_inv hLeft_Ψprism hRight_Ψprism
      hΨprism_0 hΨprism_1_beta
      hCont_Ψstar hCont_Ψstar_inv hMaps_Ψstar hMaps_Ψstar_inv hLeft_Ψstar hRight_Ψstar
      hImg_Ψstar_bdry
      hCont_betaPlus hCont_uPlus hCont_rhoHatPlus hCont_betaIn hCont_uIn hCont_rhoHatIn
      (fun u0 u1 hr => by
        obtain ⟨_, _, _, _, _, _, hbdry, _, huP, hrhP, hbdryIn, hrhIn⟩ := hBeta_wide_props u0 u1 hr
        exact ⟨hbdry, huP, hrhP, hbdryIn, (hBetaIn_ident u0 u1).2.1, hrhIn⟩)
      (fun y₀ hy₀ => ⟨(hCubeBdry18_props y₀ hy₀).2.1, (hCubeBdry18_props y₀ hy₀).2.2⟩)
      hTetBdry14_props

  obtain ⟨hInj_tetEmbed, _hComp_W11, hQcap_sub_B3, hScap_sub_Qcap, hQint_compl_eq,
      hOpen_Qint_W,
      ⟨b_plus, y_plus_of, b_minus, q_minus_of,
       hCont_bplus, _hCont_yplus, hMaps_bplus, hMaps_yplus, hBplus_spec, hRight_bplus,
       hCont_bminus, _hCont_qminus, hMaps_bminus, hMaps_qminus, hBminus_spec, hRight_bminus⟩⟩ :=
    srb_drilled_shell_open_interior_and_bdry_charts W₁₁ M₃ t₀ ι₃_m X_skel S_bdry₃ B_in₃
      g_skel g_skel_inv B₀ B₁ B₂ P_prism R_star Ψ_in Ψ_in_inv Ψ_prism Ψ_prism_inv b_flip Φ_tube
      hMan_W ht₀ hMan_M3 hInj_ι3 hComp_Xskel hDisj_M3 hUnion_W
      hClosed_S3 hClosed_Bin3 hDisj_S3Bin3 hBdry_M3 hImg_Bin3 hInter_XB3
      hCont_gskel hCont_gskel_inv hMaps_gskel hMaps_gskel_inv hLeft_gskel hRight_gskel hImg_S3
      hInter_Pbdry hInter_ΔP hInter_ΔR hInter_PR
      hCont_Ψin hCont_Ψin_inv hMaps_Ψin hMaps_Ψin_inv hLeft_Ψin hRight_Ψin hImg_Ψin_bdry
      hCont_Ψprism hCont_Ψprism_inv hMaps_Ψprism hMaps_Ψprism_inv hLeft_Ψprism hRight_Ψprism
      hΨprism_1
      hCont_Φtube hInj_Φtube hMaps_Φtube hBdry_Φtube hΦtube_0 hΦtube_1

  have hImg_Ψstar_bdry : Ψ_star '' S_1 = F_surf := hImg_Ψstar_bdry
  have hPiBic_left : ∀ x ∈ C_bic,
      srbPiBicInv Ψ_star_inv (srbPiBic Ψ_star x).1 (srbPiBic Ψ_star x).2 = x ∧
      (x ∈ O_bic ↔ (srbPiBic Ψ_star x).2 ∈ Set.Ioo (1 / 2) (3 / 2)) ∧
      (x ∈ S_1 ↔ (srbPiBic Ψ_star x).2 = 1) ∧
      (x ∈ S_1 → (srbPiBic Ψ_star x).1 = Ψ_star x) ∧
      (x ∈ C_in ↔ (srbPiBic Ψ_star x).2 ∈ Set.Icc (1 / 2) 1) ∧
      (x ∈ C_out_b ↔ (srbPiBic Ψ_star x).2 ∈ Set.Icc 1 (3 / 2)) := hPiBic_left
  have hFsurf_union : F_surf = F₁_far ∪ F_near ∪ F₃_far := hFsurf_union
  have hFsurf_bdry_cube : ∀ y₀ ∈ F_surf, y₀ ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) →
      y₀ ∈ F₁_far ∨ (y₀ ∈ F_near ∧ (J_near_inv y₀) 2 = -(3 / 2) ∧
        srbBetaPlus B₀ B₁ B₂ ((J_near_inv y₀) 0) ((J_near_inv y₀) 1) = y₀) := hFsurf_bdry_cube
  have hFsurf_bdry_prism : ∀ y₀ ∈ F_surf, y₀ ∈ P_prism →
      y₀ ∈ F_near ∧
      (let c := J_near_inv y₀
       srbRhoTri (c 0) (c 1) = 1 ∧
       BraidClosure.mkR3 (c 0) (c 1) ((c 2 + 3 / 2) / 3) = Ψ_prism_inv y₀) := hFsurf_bdry_prism
  have hFsurf_bdry_Δ : ∀ y₀ ∈ F_surf, y₀ ∈ Δ_top →
      y₀ ∈ F₃_far ∨ (y₀ ∈ F_near ∧ (J_near_inv y₀) 2 = 3 / 2 ∧
        srbBetaIn ((J_near_inv y₀) 0) ((J_near_inv y₀) 1) = Ψ_in y₀) := hFsurf_bdry_Δ
  have hQint_compl_eq : Q_cap_W \ S_cap =
      W₁₁.carrier \ (X_skel ∪ ι₃_m '' (Φ_tube '' D_prism_model) ∪
        zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4)) := hQint_compl_eq

  have hS3_sub_M3 : S_bdry₃ ⊆ M₃.carrier := fun z hz => hBdrySubCarr_M3 (by rw [hBdry_M3]; exact Or.inl hz)
  have hBin3_sub_M3 : B_in₃ ⊆ M₃.carrier := fun z hz => hBdrySubCarr_M3 (by rw [hBdry_M3]; exact Or.inr hz)
  have hFlip_bdry14 : ∀ q ∈ wtBdryHomTet (1 / 4), srbFlip b_flip q ∈ wtBdryHomTet (1 / 4) := by
    intro q hq
    have h14 : (0 : ℝ) < 1 / 4 := by norm_num
    rw [(hTet_iff_gauge (1 / 4) h14 _).2.2, hGauge_flip]
    exact ((hTet_iff_gauge (1 / 4) h14 q).2.2).mp hq

  have hBplus_eq_wide : ∀ u0 u1 : ℝ, srbRhoTri u0 u1 ≤ 5 / 4 →
      b_plus (srbBetaPlus B₀ B₁ B₂ u0 u1) = Φ_wide (BraidClosure.mkR3 u0 u1 0) := by
    intro u0 u1 hrho
    obtain ⟨hu0, hu1, hu01⟩ := ((hRhoTri_iff u0 u1).2.2.1).mp hrho
    have hbdry := (hBeta_wide_props u0 u1 hrho).2.2.2.2.2.2.1
    have h1 : b_plus (srbBetaPlus B₀ B₁ B₂ u0 u1) ∈ M₃.carrier := hS3_sub_M3 (hMaps_bplus hbdry)
    have h2 : Φ_wide (BraidClosure.mkR3 u0 u1 0) ∈ M₃.carrier :=
      hMaps_Φwide ⟨hu0, hu1, hu01, le_rfl, zero_le_one⟩
    exact hInj_ι3 h1 h2 ((hBplus_spec _ hbdry).2.trans (hWide0_iota u0 u1 hrho).symm)

  have hBminus_eq_wide : ∀ u0 u1 : ℝ, srbRhoTri u0 u1 ≤ 5 / 4 →
      b_minus (srbFlip b_flip (srbBetaIn u0 u1)) = Φ_wide (BraidClosure.mkR3 u0 u1 1) := by
    intro u0 u1 hrho
    obtain ⟨hu0, hu1, hu01⟩ := ((hRhoTri_iff u0 u1).2.2.1).mp hrho
    have hbdryIn := hFlip_bdry14 _ (hBeta_wide_props u0 u1 hrho).2.2.2.2.2.2.2.2.2.2.1
    have h1 : b_minus (srbFlip b_flip (srbBetaIn u0 u1)) ∈ M₃.carrier :=
      hBin3_sub_M3 (hMaps_bminus hbdryIn)
    have h2 : Φ_wide (BraidClosure.mkR3 u0 u1 1) ∈ M₃.carrier :=
      hMaps_Φwide ⟨hu0, hu1, hu01, zero_le_one, le_rfl⟩
    exact hInj_ι3 h1 h2 ((hBminus_spec _ hbdryIn).2.trans (hWide1_iota u0 u1 hrho).symm)

  
  let D_xi : Set R3 := {w : R3 | srbRhoTri (w 0) (w 1) ≤ 5 / 4 ∧ -(1 / 16 : ℝ) ≤ w 2 ∧ w 2 ≤ 49 / 16}
  let D_xi_out : Set R3 := {w ∈ D_xi | w 2 ≤ 0}
  let D_xi_mid : Set R3 := {w ∈ D_xi | 0 ≤ w 2 ∧ w 2 ≤ 3}
  let D_xi_in : Set R3 := {w ∈ D_xi | 3 ≤ w 2}
  let Ξ_out : R3 → (Fin W₁₁.n → ℝ) := fun w =>
    g_skel_inv (torus3Proj ((1 - w 2 / 2) • srbBetaPlus B₀ B₁ B₂ (w 0) (w 1)))
  let Ξ_mid : R3 → (Fin W₁₁.n → ℝ) := fun w => ι₃_m (H_col (srbExtTube Φ_wide w))
  let Ξ_in : R3 → (Fin W₁₁.n → ℝ) := fun w =>
    let lam := 1 - (w 2 - 3) / 2
    zhStdTetEmbed W₁₁.n t₀ ((1 - lam) • wtBary3 + lam • srbFlip b_flip (srbBetaIn (w 0) (w 1)))
  obtain ⟨Ξ, hΞ_def⟩ : ∃ Ξ : R3 → (Fin W₁₁.n → ℝ),
      ∀ w, Ξ w = if w 2 ≤ 0 then Ξ_out w else if w 2 ≤ 3 then Ξ_mid w else Ξ_in w :=
    ⟨_, fun _ => rfl⟩

  have hCont_wRho : Continuous (fun w : R3 => srbRhoTri (w 0) (w 1)) :=
    hCont_rhoTri.comp ((hCont_coord 0).prodMk (hCont_coord 1))
  have hClosed_Dxi : IsClosed D_xi :=
    (isClosed_le hCont_wRho continuous_const).inter
      ((isClosed_le continuous_const (hCont_coord 2)).inter (isClosed_le (hCont_coord 2) continuous_const))
  have hClosed_Dxi_out : IsClosed D_xi_out := hClosed_Dxi.inter (isClosed_le (hCont_coord 2) continuous_const)
  have hClosed_Dxi_mid : IsClosed D_xi_mid :=
    hClosed_Dxi.inter ((isClosed_le continuous_const (hCont_coord 2)).inter
      (isClosed_le (hCont_coord 2) continuous_const))
  have hClosed_Dxi_in : IsClosed D_xi_in := hClosed_Dxi.inter (isClosed_le continuous_const (hCont_coord 2))
  have hDxi_union : D_xi = D_xi_out ∪ D_xi_mid ∪ D_xi_in := by
    ext w; constructor
    · intro hw
      by_cases h0 : w 2 ≤ 0
      · exact Or.inl (Or.inl ⟨hw, h0⟩)
      · by_cases h3 : w 2 ≤ 3
        · exact Or.inl (Or.inr ⟨hw, le_of_lt (not_le.mp h0), h3⟩)
        · exact Or.inr ⟨hw, le_of_lt (not_le.mp h3)⟩
    · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
  have hDxi_mid_eq_ext : D_xi_mid = srbDExtWide := by
    ext w; simp only [D_xi_mid, D_xi, srbDExtWide, Set.mem_setOf_eq]
    rw [(hRhoTri_iff (w 0) (w 1)).2.2.1]
    constructor
    · rintro ⟨⟨⟨h0, h1, h01⟩, _, _⟩, hw0, hw3⟩; exact ⟨h0, h1, h01, hw0, hw3⟩
    · rintro ⟨h0, h1, h01, hw0, hw3⟩; exact ⟨⟨⟨h0, h1, h01⟩, by linarith, by linarith⟩, hw0, hw3⟩

  have hOutRay_mem : ∀ y₀ : R3, srbCubeNorm y₀ = 1 / 8 → ∀ c : ℝ, c ∈ Set.Icc (1 : ℝ) (33 / 32) →
      c • y₀ ∈ closedCube3 (5 / 32) \ openCube3 (1 / 8) ∧
      (1 < c → c • y₀ ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8)) := by
    intro y₀ hy₀ c ⟨hc1, hc2⟩
    have hc_nn : 0 ≤ c := by linarith
    have hnorm : srbCubeNorm (c • y₀) = c * (1 / 8) := by rw [hCubeNorm_smul c hc_nn y₀, hy₀]
    refine ⟨⟨(hCube_iff_norm (5 / 32) _).1.mpr (by linarith), ?_⟩, fun hc_gt => ⟨?_, ?_⟩⟩
    · rw [(hCube_iff_norm (1 / 8) _).2, not_lt]; linarith
    · exact (hCube_iff_norm (5 / 32) _).2.mpr (by linarith)
    · rw [(hCube_iff_norm (1 / 8) _).1, not_le]; linarith

  have hOutStrict_not_B3 : ∀ y ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8),
      g_skel_inv (torus3Proj y) ∈ O_dom \ B₃ := by
    intro y ⟨hy_op, hy_ncl⟩
    have hy_cout : y ∈ closedCube3 (5 / 32) \ openCube3 (1 / 8) :=
      ⟨fun i => le_of_lt (hy_op i), fun hop => hy_ncl (fun i => le_of_lt (hop i))⟩
    refine ⟨Or.inr ⟨y, ⟨hy_op, hy_cout.2⟩, rfl⟩, fun hwB => ?_⟩
    have hwX : g_skel_inv (torus3Proj y) ∈ X_skel := hMaps_gskel_inv (hCout_proj_Pext y hy_cout)
    have hw_S3 : g_skel_inv (torus3Proj y) ∈ ι₃_m '' S_bdry₃ := by
      rw [← hInter_XB3]; exact ⟨hwX, hwB⟩
    have hproj_bdry : torus3Proj y ∈ torus3Proj '' (closedCube3 (1 / 8) \ openCube3 (1 / 8)) := by
      rw [← hImg_S3, ← hRight_gskel _ (hCout_proj_Pext y hy_cout)]
      exact Set.mem_image_of_mem _ hw_S3
    obtain ⟨y', hy'_bdry, hy'_eq⟩ := hproj_bdry
    have hy'_532 : y' ∈ closedCube3 (5 / 32) := fun i => le_trans (hy'_bdry.1 i) (by norm_num)
    have heq : y' = y := hInj_proj_532 hy'_532 hy_cout.1 hy'_eq
    exact hy_ncl (heq ▸ hy'_bdry.1)

  have hInRay_mem : ∀ q₀ ∈ wtBdryHomTet (1 / 4), ∀ lam : ℝ, lam ∈ Set.Icc (31 / 32 : ℝ) 1 →
      let q := (1 - lam) • wtBary3 + lam • q₀
      wtTetGauge q = lam * (1 / 4) ∧
      q ∈ wtClosedHomTet (1 / 4) ∧
      (lam < 1 → q ∈ wtOpenHomTet (1 / 4)) := by
    intro q₀ hq₀ lam ⟨hlam_lo, hlam_hi⟩
    have h14 : (0 : ℝ) < 1 / 4 := by norm_num
    have hq₀_g : wtTetGauge q₀ = 1 / 4 := ((hTet_iff_gauge (1 / 4) h14 q₀).2.2).mp hq₀
    have hlam_nn : 0 ≤ lam := by linarith
    have hEq_aff : (1 - lam) • wtBary3 + lam • q₀ = wtBary3 + lam • (q₀ - wtBary3) := by module
    have hg : wtTetGauge ((1 - lam) • wtBary3 + lam • q₀) = lam * (1 / 4) := by
      rw [hEq_aff, hGauge_homog lam hlam_nn q₀, hq₀_g]
    refine ⟨hg, (hTet_iff_gauge (1 / 4) h14 _).1.mpr (by linarith), fun hlt => ?_⟩
    exact (hTet_iff_gauge (1 / 4) h14 _).2.1.mpr (by linarith)

  have hCont_Ξout : ContinuousOn Ξ_out D_xi_out := by
    have hCont_ray : Continuous (fun w : R3 => (1 - w 2 / 2) • srbBetaPlus B₀ B₁ B₂ (w 0) (w 1)) :=
      (continuous_const.sub ((hCont_coord 2).div_const 2)).smul
        (hCont_betaPlus.comp ((hCont_coord 0).prodMk (hCont_coord 1)))
    refine hCont_gskel_inv.comp (hCont_proj.comp hCont_ray).continuousOn (fun w ⟨hw, hw0⟩ => ?_)
    have hnorm_bp := (hBeta_wide_props (w 0) (w 1) hw.1).2.2.2.2.2.2.2.1
    have hc_mem : 1 - w 2 / 2 ∈ Set.Icc (1 : ℝ) (33 / 32) := ⟨by linarith [hw0], by linarith [hw.2.1]⟩
    exact hCout_proj_Pext _ (hOutRay_mem _ hnorm_bp _ hc_mem).1

  have hCont_Ξmid : ContinuousOn Ξ_mid D_xi_mid := by
    rw [hDxi_mid_eq_ext]
    exact hCont_ι3.comp_continuousOn (hCont_Hcol.comp hCont_extTube hMaps_extTube)

  have hCont_Ξin : ContinuousOn Ξ_in D_xi_in := by
    have hCont_in_glob : Continuous Ξ_in :=
      hCont_tetEmbed.comp
        (((continuous_const.sub (continuous_const.sub (((hCont_coord 2).sub continuous_const).div_const 2))).smul
          continuous_const).add
        ((continuous_const.sub (((hCont_coord 2).sub continuous_const).div_const 2)).smul
          (hCont_flip.comp (hCont_betaIn.comp ((hCont_coord 0).prodMk (hCont_coord 1))))))
    exact hCont_in_glob.continuousOn

  have hAgree_Ξ0 : ∀ w ∈ D_xi_out ∩ D_xi_mid, Ξ_out w = Ξ_mid w := by
    rintro w ⟨⟨hw, hw_le0⟩, ⟨_, hw_ge0, _⟩⟩
    have hw2 : w 2 = 0 := le_antisymm hw_le0 hw_ge0
    obtain ⟨hu0, hu1, hu01⟩ := ((hRhoTri_iff (w 0) (w 1)).2.2.1).mp hw.1
    have hu_wide : BraidClosure.mkR3 (w 0) (w 1) 0 ∈ D_wide := ⟨hu0, hu1, hu01, le_rfl, zero_le_one⟩
    have hbdry_w : Φ_wide (BraidClosure.mkR3 (w 0) (w 1) 0) ∈ M₃.bdryCarrier :=
      (hBdry_Φwide _ hu_wide).mpr (Or.inl rfl)
    have hext_eq : srbExtTube Φ_wide w = (Φ_wide (BraidClosure.mkR3 (w 0) (w 1) 0), -1) := by
      simp [srbExtTube, hw2]
    dsimp [Ξ_out, Ξ_mid]
    rw [hw2, hext_eq, hBdryFix_Hcol _ hbdry_w, hWide0_iota (w 0) (w 1) hw.1]
    have h1 : (1 - (0 : ℝ) / 2) = 1 := by norm_num
    rw [h1, one_smul]

  have hAgree_Ξ3 : ∀ w ∈ D_xi_mid ∩ D_xi_in, Ξ_mid w = Ξ_in w := by
    rintro w ⟨⟨hw, _, hw_le3⟩, ⟨_, hw_ge3⟩⟩
    have hw2 : w 2 = 3 := le_antisymm hw_le3 hw_ge3
    obtain ⟨hu0, hu1, hu01⟩ := ((hRhoTri_iff (w 0) (w 1)).2.2.1).mp hw.1
    have hu_wide : BraidClosure.mkR3 (w 0) (w 1) 1 ∈ D_wide := ⟨hu0, hu1, hu01, zero_le_one, le_rfl⟩
    have hbdry_w : Φ_wide (BraidClosure.mkR3 (w 0) (w 1) 1) ∈ M₃.bdryCarrier :=
      (hBdry_Φwide _ hu_wide).mpr (Or.inr rfl)
    have hext_eq : srbExtTube Φ_wide w = (Φ_wide (BraidClosure.mkR3 (w 0) (w 1) 1), -1) := by
      simp only [srbExtTube, hw2]; norm_num
    dsimp [Ξ_mid, Ξ_in]
    rw [hw2, hext_eq, hBdryFix_Hcol _ hbdry_w, hWide1_iota (w 0) (w 1) hw.1]
    have h1 : (1 : ℝ) - ((3 : ℝ) - 3) / 2 = 1 := by norm_num
    rw [h1, sub_self, zero_smul, zero_add, one_smul]

  have hEqOn_Ξ_out : Set.EqOn Ξ Ξ_out D_xi_out := by
    intro w hw; rw [hΞ_def]; exact if_pos hw.2
  have hEqOn_Ξ_mid : Set.EqOn Ξ Ξ_mid D_xi_mid := by
    intro w hw; rw [hΞ_def]
    by_cases h0 : w 2 ≤ 0
    · rw [if_pos h0]; exact hAgree_Ξ0 w ⟨⟨hw.1, h0⟩, hw⟩
    · rw [if_neg h0, if_pos hw.2.2]
  have hEqOn_Ξ_in : Set.EqOn Ξ Ξ_in D_xi_in := by
    intro w hw; rw [hΞ_def]
    have hn0 : ¬ w 2 ≤ 0 := by linarith [hw.2]
    rw [if_neg hn0]
    by_cases h3 : w 2 ≤ 3
    · rw [if_pos h3]; exact hAgree_Ξ3 w ⟨⟨hw.1, by linarith [hw.2], h3⟩, hw⟩
    · exact if_neg h3
  clear hΞ_def
  have hΞ_out : ∀ w, w ∈ D_xi_out → Ξ w = Ξ_out w := fun w hw => hEqOn_Ξ_out hw
  have hΞ_mid : ∀ w, w ∈ D_xi_mid → Ξ w = Ξ_mid w := fun w hw => hEqOn_Ξ_mid hw
  have hΞ_in : ∀ w, w ∈ D_xi_in → Ξ w = Ξ_in w := fun w hw => hEqOn_Ξ_in hw

  have hCont_Ξ : ContinuousOn Ξ D_xi := by
    rw [hDxi_union]
    exact ((hCont_Ξout.congr hEqOn_Ξ_out).union_of_isClosed
      (hCont_Ξmid.congr hEqOn_Ξ_mid) hClosed_Dxi_out hClosed_Dxi_mid).union_of_isClosed
      (hCont_Ξin.congr hEqOn_Ξ_in) (hClosed_Dxi_out.union hClosed_Dxi_mid) hClosed_Dxi_in

  have hMaps_Ξ : Set.MapsTo Ξ D_xi O_dom := by
    intro w hw
    by_cases h0 : w 2 < 0
    · rw [hEqOn_Ξ_out ⟨hw, le_of_lt h0⟩]
      have hnorm_bp := (hBeta_wide_props (w 0) (w 1) hw.1).2.2.2.2.2.2.2.1
      have hc_mem : 1 - w 2 / 2 ∈ Set.Icc (1 : ℝ) (33 / 32) := ⟨by linarith, by linarith [hw.2.1]⟩
      exact (hOutStrict_not_B3 _ ((hOutRay_mem _ hnorm_bp _ hc_mem).2 (by linarith))).1
    · by_cases h3 : w 2 ≤ 3
      · have hmid : w ∈ D_xi_mid := ⟨hw, not_lt.mp h0, h3⟩
        rw [hEqOn_Ξ_mid hmid]
        exact Or.inl (Or.inl (Set.mem_image_of_mem _
          (hMaps_Hcol (hMaps_extTube (hDxi_mid_eq_ext ▸ hmid)))))
      · have hin : w ∈ D_xi_in := ⟨hw, le_of_lt (not_le.mp h3)⟩
        rw [hEqOn_Ξ_in hin]
        have hbdryIn := hFlip_bdry14 _ (hBeta_wide_props (w 0) (w 1) hw.1).2.2.2.2.2.2.2.2.2.2.1
        have hlam_mem : 1 - (w 2 - 3) / 2 ∈ Set.Icc (31 / 32 : ℝ) 1 :=
          ⟨by linarith [hw.2.2], by linarith⟩
        exact Or.inl (Or.inr (Set.mem_image_of_mem _ (hInRay_mem _ hbdryIn _ hlam_mem).2.1))

  
  let I_bic : Set ℝ := Set.Icc (1 / 2 : ℝ) (3 / 2)
  let D_ebic : Set (R3 × ℝ) := F_surf ×ˢ I_bic
  let E_near : R3 × ℝ → (Fin W₁₁.n → ℝ) := fun p => Ξ (srbClamp3 (J_near_inv p.1) p.2)
  let E_1far : R3 × ℝ → (Fin W₁₁.n → ℝ) := fun p =>
    if p.2 ≤ 1 then ι₃_m (H_col (b_plus p.1, -1 + (1 - p.2) / 8))
    else g_skel_inv (torus3Proj ((1 + (p.2 - 1) / 16) • p.1))
  let E_3far : R3 × ℝ → (Fin W₁₁.n → ℝ) := fun p =>
    let q_f := srbFlip b_flip (Ψ_in p.1)
    if p.2 ≤ 1 then ι₃_m (H_col (b_minus q_f, -1 + (1 - p.2) / 8))
    else
      let lam := 1 - (p.2 - 1) / 16
      zhStdTetEmbed W₁₁.n t₀ ((1 - lam) • wtBary3 + lam • q_f)
  obtain ⟨E_bic, hEbic_def⟩ : ∃ E_bic : R3 × ℝ → (Fin W₁₁.n → ℝ),
      ∀ p, E_bic p = if p.1 ∈ F_near then E_near p else if p.1 ∈ F₁_far then E_1far p else E_3far p :=
    ⟨_, fun _ => rfl⟩
  let e_W : R3 → (Fin W₁₁.n → ℝ) := fun x => E_bic (srbPiBic Ψ_star x)

  have hCont_Enear : ContinuousOn E_near (F_near ×ˢ I_bic) := by
    have hCont_Jprod : ContinuousOn (fun p : R3 × ℝ => (J_near_inv p.1, p.2)) (F_near ×ˢ I_bic) :=
      (hCont_Jnear_inv.comp continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk
        continuous_snd.continuousOn
    have hCont_cl : ContinuousOn (fun p : R3 × ℝ => srbClamp3 (J_near_inv p.1) p.2) (F_near ×ˢ I_bic) :=
      (hCont_clamp3.comp hCont_Jprod (fun _ hp => ⟨hMaps_Jnear_inv hp.1, hp.2⟩)).congr (fun _ _ => rfl)
    refine (hCont_Ξ.comp hCont_cl ?_).congr (fun _ _ => rfl)
    intro p hp
    have hsp := hClamp3_spec (J_near_inv p.1) (hMaps_Jnear_inv hp.1) p.2 hp.2
    exact ⟨hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩

  have hCont_E1far : ContinuousOn E_1far (F₁_far ×ˢ I_bic) := by
    let S_lo : Set (R3 × ℝ) := F₁_far ×ˢ Set.Icc (1 / 2 : ℝ) 1
    let S_hi : Set (R3 × ℝ) := F₁_far ×ˢ Set.Icc 1 (3 / 2 : ℝ)
    let f_lo : R3 × ℝ → (Fin W₁₁.n → ℝ) := fun p => ι₃_m (H_col (b_plus p.1, -1 + (1 - p.2) / 8))
    let f_hi : R3 × ℝ → (Fin W₁₁.n → ℝ) := fun p =>
      g_skel_inv (torus3Proj ((1 + (p.2 - 1) / 16) • p.1))
    have hUnion_1 : F₁_far ×ˢ I_bic = S_lo ∪ S_hi := by
      ext ⟨y₀, s⟩; simp only [S_lo, S_hi, I_bic, Set.mem_prod, Set.mem_union, Set.mem_Icc]
      constructor
      · rintro ⟨hy, hs1, hs2⟩
        by_cases hs : s ≤ 1
        · exact Or.inl ⟨hy, hs1, hs⟩
        · exact Or.inr ⟨hy, le_of_lt (not_le.mp hs), hs2⟩
      · rintro (⟨hy, hs1, hs2⟩ | ⟨hy, hs1, hs2⟩) <;> exact ⟨hy, by linarith, by linarith⟩
    have hCl_lo : IsClosed S_lo := hClosed_F1far.prod isClosed_Icc
    have hCl_hi : IsClosed S_hi := hClosed_F1far.prod isClosed_Icc
    have hC_lo : ContinuousOn f_lo S_lo := by
      have hC_pair : ContinuousOn (fun p : R3 × ℝ => (b_plus p.1, -1 + (1 - p.2) / 8)) S_lo :=
        (hCont_bplus.comp continuous_fst.continuousOn (fun _ hp => hp.1.1.1)).prodMk
          (continuous_const.add ((continuous_const.sub continuous_snd).div_const 8)).continuousOn
      refine hCont_ι3.comp_continuousOn (hCont_Hcol.comp hC_pair ?_)
      intro p ⟨hp1, hs_lo, hs_hi⟩
      refine Or.inl ⟨?_, by linarith, by linarith⟩
      rw [hBdry_M3]; exact Or.inl (hMaps_bplus hp1.1.1)
    have hC_hi : ContinuousOn f_hi S_hi := by
      have hC_ray : Continuous (fun p : R3 × ℝ => (1 + (p.2 - 1) / 16) • p.1) :=
        (continuous_const.add ((continuous_snd.sub continuous_const).div_const 16)).smul continuous_fst
      refine hCont_gskel_inv.comp (hCont_proj.comp hC_ray).continuousOn (fun p ⟨hp1, hs1, hs2⟩ => ?_)
      have hnorm_y := (hCubeBdry18_props p.1 hp1.1.1).1
      exact hCout_proj_Pext _ (hOutRay_mem p.1 hnorm_y _ ⟨by linarith, by linarith⟩).1
    have hEq_lo : Set.EqOn E_1far f_lo S_lo := fun _ hp => if_pos hp.2.2
    have hEq_hi : Set.EqOn E_1far f_hi S_hi := by
      intro p ⟨hp1, hs1, _⟩; dsimp only [E_1far]
      by_cases hs : p.2 ≤ 1
      · have hs_eq : p.2 = 1 := le_antisymm hs hs1
        have hbdry_bp : b_plus p.1 ∈ M₃.bdryCarrier := by
          rw [hBdry_M3]; exact Or.inl (hMaps_bplus hp1.1.1)
        rw [if_pos hs, hs_eq]
        have hneg1 : (-1 : ℝ) + (1 - 1) / 8 = -1 := by norm_num
        have hone : (1 : ℝ) + (1 - 1) / 16 = 1 := by norm_num
        dsimp [f_hi]
        rw [hs_eq, hneg1, hone, one_smul, hBdryFix_Hcol _ hbdry_bp, (hBplus_spec p.1 hp1.1.1).2]
      · exact if_neg hs
    rw [hUnion_1]
    exact (hC_lo.congr hEq_lo).union_of_isClosed (hC_hi.congr hEq_hi) hCl_lo hCl_hi

  have hCont_E3far : ContinuousOn E_3far (F₃_far ×ˢ I_bic) := by
    let S_lo : Set (R3 × ℝ) := F₃_far ×ˢ Set.Icc (1 / 2 : ℝ) 1
    let S_hi : Set (R3 × ℝ) := F₃_far ×ˢ Set.Icc 1 (3 / 2 : ℝ)
    let f_lo : R3 × ℝ → (Fin W₁₁.n → ℝ) := fun p =>
      ι₃_m (H_col (b_minus (srbFlip b_flip (Ψ_in p.1)), -1 + (1 - p.2) / 8))
    let f_hi : R3 × ℝ → (Fin W₁₁.n → ℝ) := fun p =>
      let lam := 1 - (p.2 - 1) / 16
      zhStdTetEmbed W₁₁.n t₀ ((1 - lam) • wtBary3 + lam • srbFlip b_flip (Ψ_in p.1))
    have hUnion_3 : F₃_far ×ˢ I_bic = S_lo ∪ S_hi := by
      ext ⟨y₀, s⟩; simp only [S_lo, S_hi, I_bic, Set.mem_prod, Set.mem_union, Set.mem_Icc]
      constructor
      · rintro ⟨hy, hs1, hs2⟩
        by_cases hs : s ≤ 1
        · exact Or.inl ⟨hy, hs1, hs⟩
        · exact Or.inr ⟨hy, le_of_lt (not_le.mp hs), hs2⟩
      · rintro (⟨hy, hs1, hs2⟩ | ⟨hy, hs1, hs2⟩) <;> exact ⟨hy, by linarith, by linarith⟩
    have hCl_lo : IsClosed S_lo := hClosed_F3far.prod isClosed_Icc
    have hCl_hi : IsClosed S_hi := hClosed_F3far.prod isClosed_Icc
    have hC_qf : ContinuousOn (fun y₀ : R3 => srbFlip b_flip (Ψ_in y₀)) F₃_far :=
      hCont_flip.comp_continuousOn (hCont_Ψin.mono (fun _ hy => hy.1.1))
    have hMaps_qf : Set.MapsTo (fun y₀ : R3 => srbFlip b_flip (Ψ_in y₀)) F₃_far (wtBdryHomTet (1 / 4)) :=
      fun y₀ hy₀ => hFlip_bdry14 _ (hF3_hat_ge1 y₀ hy₀.1).1
    have hC_lo : ContinuousOn f_lo S_lo := by
      have hC_pair : ContinuousOn
          (fun p : R3 × ℝ => (b_minus (srbFlip b_flip (Ψ_in p.1)), -1 + (1 - p.2) / 8)) S_lo :=
        ((hCont_bminus.comp hC_qf hMaps_qf).comp continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk
          (continuous_const.add ((continuous_const.sub continuous_snd).div_const 8)).continuousOn
      refine hCont_ι3.comp_continuousOn (hCont_Hcol.comp hC_pair ?_)
      intro p ⟨hp1, hs_lo, hs_hi⟩
      refine Or.inl ⟨?_, by linarith, by linarith⟩
      rw [hBdry_M3]; exact Or.inr (hMaps_bminus (hMaps_qf hp1))
    have hC_hi : ContinuousOn f_hi S_hi := by
      have hC_lam : Continuous (fun p : R3 × ℝ => 1 - (p.2 - 1) / 16) :=
        continuous_const.sub ((continuous_snd.sub continuous_const).div_const 16)
      exact hCont_tetEmbed.comp_continuousOn
        ((((continuous_const.sub hC_lam).smul continuous_const).continuousOn).add
          (hC_lam.continuousOn.smul (hC_qf.comp continuous_fst.continuousOn (fun _ hp => hp.1))))
    have hEq_lo : Set.EqOn E_3far f_lo S_lo := fun _ hp => if_pos hp.2.2
    have hEq_hi : Set.EqOn E_3far f_hi S_hi := by
      intro p ⟨hp1, hs1, _⟩; dsimp only [E_3far]
      by_cases hs : p.2 ≤ 1
      · have hs_eq : p.2 = 1 := le_antisymm hs hs1
        have hqf_b : srbFlip b_flip (Ψ_in p.1) ∈ wtBdryHomTet (1 / 4) := hMaps_qf hp1
        have hbdry_bm : b_minus (srbFlip b_flip (Ψ_in p.1)) ∈ M₃.bdryCarrier := by
          rw [hBdry_M3]; exact Or.inr (hMaps_bminus hqf_b)
        rw [if_pos hs, hs_eq]
        have hneg1 : (-1 : ℝ) + (1 - 1) / 8 = -1 := by norm_num
        have hone : (1 : ℝ) - (1 - 1) / 16 = 1 := by norm_num
        dsimp [f_hi]
        rw [hs_eq, hneg1, hone, sub_self, zero_smul, zero_add, one_smul,
          hBdryFix_Hcol _ hbdry_bm, (hBminus_spec _ hqf_b).2]
      · exact if_neg hs
    rw [hUnion_3]
    exact (hC_lo.congr hEq_lo).union_of_isClosed (hC_hi.congr hEq_hi) hCl_lo hCl_hi

  have hAgree_1near : ∀ p ∈ (F₁_far ∩ F_near) ×ˢ I_bic, E_near p = E_1far p := by
    rintro ⟨y₀, s⟩ ⟨hy, hs⟩
    obtain ⟨hrho_ge, hc2, hbeta_eq⟩ := hInter_F1_near y₀ hy
    let c := J_near_inv y₀
    have hc_mem : c ∈ C_near_surf := hMaps_Jnear_inv hy.2
    have hsp := hClamp3_spec c hc_mem s hs
    have hw_eq : srbClamp3 c s = BraidClosure.mkR3 (c 0) (c 1) ((1 - s) / 8) :=
      hsp.2.2.2.2.2.2.2.1 hrho_ge hc2
    dsimp [E_near, E_1far]
    rw [hw_eq]
    by_cases hs1 : s ≤ 1
    · rw [if_pos hs1]
      have hw_mid : BraidClosure.mkR3 (c 0) (c 1) ((1 - s) / 8) ∈ D_xi_mid := by
        simp only [D_xi_mid, D_xi, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
        exact ⟨⟨hc_mem.2.1, by linarith [hs.2], by linarith [hs.1]⟩, by linarith [hs1], by linarith [hs.1]⟩
      rw [hΞ_mid _ hw_mid]
      dsimp [Ξ_mid]
      have hext_eq : srbExtTube Φ_wide (BraidClosure.mkR3 (c 0) (c 1) ((1 - s) / 8)) =
          (Φ_wide (BraidClosure.mkR3 (c 0) (c 1) 0), -1 + (1 - s) / 8) := by
        have hle1 : ((1 - s) / 8 : ℝ) ≤ 1 := by linarith [hs.1]
        have hsub : (1 - s) / 8 - 1 = -1 + (1 - s) / 8 := by ring
        dsimp only [srbExtTube]
        rw [hMk0, hMk1, hMk2, if_pos hle1, hsub]
      rw [hext_eq, ← hBplus_eq_wide (c 0) (c 1) hc_mem.2.1, hbeta_eq]
    · rw [if_neg hs1]
      have hw_out : BraidClosure.mkR3 (c 0) (c 1) ((1 - s) / 8) ∈ D_xi_out := by
        simp only [D_xi_out, D_xi, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
        exact ⟨⟨hc_mem.2.1, by linarith [hs.2], by linarith [hs.1]⟩, by linarith [not_le.mp hs1]⟩
      rw [hΞ_out _ hw_out]
      dsimp [Ξ_out]
      have hsc : (1 : ℝ) - ((1 - s) / 8) / 2 = 1 + (s - 1) / 16 := by ring
      change g_skel_inv (torus3Proj ((1 - ((1 - s) / 8) / 2) • srbBetaPlus B₀ B₁ B₂ (c 0) (c 1))) = _
      rw [hsc, hbeta_eq]

  have hAgree_3near : ∀ p ∈ (F₃_far ∩ F_near) ×ˢ I_bic, E_near p = E_3far p := by
    rintro ⟨y₀, s⟩ ⟨hy, hs⟩
    obtain ⟨hrho_ge, hc2, hbeta_eq⟩ := hInter_F3_near y₀ hy
    let c := J_near_inv y₀
    have hc_mem : c ∈ C_near_surf := hMaps_Jnear_inv hy.2
    have hsp := hClamp3_spec c hc_mem s hs
    have hw_eq : srbClamp3 c s = BraidClosure.mkR3 (c 0) (c 1) (3 + (s - 1) / 8) :=
      hsp.2.2.2.2.2.2.2.2 hrho_ge hc2
    dsimp [E_near, E_3far]
    rw [hw_eq]
    by_cases hs1 : s ≤ 1
    · rw [if_pos hs1]
      have hw_mid : BraidClosure.mkR3 (c 0) (c 1) (3 + (s - 1) / 8) ∈ D_xi_mid := by
        simp only [D_xi_mid, D_xi, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
        exact ⟨⟨hc_mem.2.1, by linarith [hs.1], by linarith [hs.2]⟩, by linarith [hs.1], by linarith [hs1]⟩
      rw [hΞ_mid _ hw_mid]
      dsimp [Ξ_mid]
      have hext_eq : srbExtTube Φ_wide (BraidClosure.mkR3 (c 0) (c 1) (3 + (s - 1) / 8)) =
          (Φ_wide (BraidClosure.mkR3 (c 0) (c 1) 1), -1 + (1 - s) / 8) := by
        have hn1 : ¬ (3 + (s - 1) / 8 : ℝ) ≤ 1 := by linarith [hs.1]
        have hn2 : ¬ (3 + (s - 1) / 8 : ℝ) ≤ 2 := by linarith [hs.1]
        have hsub : 2 - (3 + (s - 1) / 8) = -1 + (1 - s) / 8 := by ring
        dsimp only [srbExtTube]
        rw [hMk0, hMk1, hMk2, if_neg hn1, if_neg hn2, hsub]
      rw [hext_eq, ← hBminus_eq_wide (c 0) (c 1) hc_mem.2.1, hbeta_eq]
    · rw [if_neg hs1]
      have hw_in : BraidClosure.mkR3 (c 0) (c 1) (3 + (s - 1) / 8) ∈ D_xi_in := by
        simp only [D_xi_in, D_xi, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
        exact ⟨⟨hc_mem.2.1, by linarith [hs.1], by linarith [hs.2]⟩, by linarith [not_le.mp hs1]⟩
      rw [hΞ_in _ hw_in]
      dsimp [Ξ_in]
      have hsc : (1 : ℝ) - ((3 + (s - 1) / 8) - 3) / 2 = 1 - (s - 1) / 16 := by ring
      change zhStdTetEmbed W₁₁.n t₀
        ((1 - (1 - ((3 + (s - 1) / 8) - 3) / 2)) • wtBary3 +
         (1 - ((3 + (s - 1) / 8) - 3) / 2) • srbFlip b_flip (srbBetaIn (c 0) (c 1))) = _
      rw [hsc, hbeta_eq]

  have hEqOn_E_near : Set.EqOn E_bic E_near (F_near ×ˢ I_bic) := by
    intro p hp; rw [hEbic_def]; exact if_pos hp.1
  have hEqOn_E_1far : Set.EqOn E_bic E_1far (F₁_far ×ˢ I_bic) := by
    intro p hp; rw [hEbic_def]
    by_cases hn : p.1 ∈ F_near
    · rw [if_pos hn]; exact hAgree_1near p ⟨⟨hp.1, hn⟩, hp.2⟩
    · rw [if_neg hn, if_pos hp.1]
  have hEqOn_E_3far : Set.EqOn E_bic E_3far (F₃_far ×ˢ I_bic) := by
    intro p hp; rw [hEbic_def]
    by_cases hn : p.1 ∈ F_near
    · rw [if_pos hn]; exact hAgree_3near p ⟨⟨hp.1, hn⟩, hp.2⟩
    · have hn1 : p.1 ∉ F₁_far := Set.disjoint_right.mp hDisj_F13far hp.1
      rw [if_neg hn, if_neg hn1]
  clear hEbic_def
  have hE_near : ∀ y₀ s, y₀ ∈ F_near → s ∈ I_bic → E_bic (y₀, s) = E_near (y₀, s) :=
    fun y₀ s hy hs => hEqOn_E_near (x := (y₀, s)) ⟨hy, hs⟩
  have hE_1far : ∀ y₀ s, y₀ ∈ F₁_far → s ∈ I_bic → E_bic (y₀, s) = E_1far (y₀, s) :=
    fun y₀ s hy hs => hEqOn_E_1far (x := (y₀, s)) ⟨hy, hs⟩
  have hE_3far : ∀ y₀ s, y₀ ∈ F₃_far → s ∈ I_bic → E_bic (y₀, s) = E_3far (y₀, s) :=
    fun y₀ s hy hs => hEqOn_E_3far (x := (y₀, s)) ⟨hy, hs⟩

  have hDebic_union : D_ebic = (F₁_far ×ˢ I_bic) ∪ (F_near ×ˢ I_bic) ∪ (F₃_far ×ˢ I_bic) := by
    ext ⟨y₀, s⟩
    simp only [D_ebic, Set.mem_prod, Set.mem_union]
    rw [hFsurf_union]; simp only [Set.mem_union]; tauto

  have hCont_Ebic : ContinuousOn E_bic D_ebic := by
    rw [hDebic_union]
    exact ((hCont_E1far.congr hEqOn_E_1far).union_of_isClosed
      (hCont_Enear.congr hEqOn_E_near)
      (hClosed_F1far.prod isClosed_Icc) (hClosed_Fnear.prod isClosed_Icc)).union_of_isClosed
      (hCont_E3far.congr hEqOn_E_3far)
      ((hClosed_F1far.prod isClosed_Icc).union (hClosed_Fnear.prod isClosed_Icc))
      (hClosed_F3far.prod isClosed_Icc)

  have hMaps_Ebic : Set.MapsTo E_bic D_ebic O_dom := by
    intro p hp
    rw [hDebic_union] at hp
    rcases hp with (hp1 | hpn) | hp3
    · rw [hEqOn_E_1far hp1]; dsimp [E_1far]
      by_cases hs1 : p.2 ≤ 1
      · rw [if_pos hs1]
        have hm : (b_plus p.1, -1 + (1 - p.2) / 8) ∈ M₃_ext := by
          refine Or.inl ⟨?_, by linarith [hp1.2.2], by linarith [hp1.2.1]⟩
          rw [hBdry_M3]; exact Or.inl (hMaps_bplus hp1.1.1.1)
        exact Or.inl (Or.inl (Set.mem_image_of_mem _ (hMaps_Hcol hm)))
      · rw [if_neg hs1]
        have hnorm_y := (hCubeBdry18_props p.1 hp1.1.1.1).1
        exact (hOutStrict_not_B3 _
          ((hOutRay_mem p.1 hnorm_y _ ⟨by linarith, by linarith [hp1.2.2]⟩).2 (by linarith))).1
    · rw [hEqOn_E_near hpn]
      have hsp := hClamp3_spec (J_near_inv p.1) (hMaps_Jnear_inv hpn.1) p.2 hpn.2
      exact hMaps_Ξ ⟨hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩
    · rw [hEqOn_E_3far hp3]; dsimp [E_3far]
      have hqf_b : srbFlip b_flip (Ψ_in p.1) ∈ wtBdryHomTet (1 / 4) :=
        hFlip_bdry14 _ (hF3_hat_ge1 p.1 hp3.1.1).1
      by_cases hs1 : p.2 ≤ 1
      · rw [if_pos hs1]
        have hm : (b_minus (srbFlip b_flip (Ψ_in p.1)), -1 + (1 - p.2) / 8) ∈ M₃_ext := by
          refine Or.inl ⟨?_, by linarith [hp3.2.2], by linarith [hp3.2.1]⟩
          rw [hBdry_M3]; exact Or.inr (hMaps_bminus hqf_b)
        exact Or.inl (Or.inl (Set.mem_image_of_mem _ (hMaps_Hcol hm)))
      · rw [if_neg hs1]
        exact Or.inl (Or.inr (Set.mem_image_of_mem _
          (hInRay_mem _ hqf_b _ ⟨by linarith [hp3.2.2], by linarith⟩).2.1))

  have hCont_eW : ContinuousOn e_W C_bic := hCont_Ebic.comp hCont_piBic hMaps_piBic
  have hMaps_eW : Set.MapsTo e_W C_bic O_dom := hMaps_Ebic.comp hMaps_piBic

  
  have hS1_sub_bic : S_1 ⊆ C_bic :=
    fun x hx => ⟨fun i => le_trans (hx.1 i) (by norm_num),
      fun hi => hx.2 (fun j => lt_trans (hi j) (by norm_num))⟩
  have hCin_sub_bic : C_in ⊆ C_bic :=
    fun x hx => ⟨fun i => le_trans (hx.1 i) (by norm_num), hx.2⟩
  have hCout_sub_bic : C_out_b ⊆ C_bic :=
    fun x hx => ⟨hx.1, fun hi => hx.2 (fun j => lt_trans (hi j) (by norm_num))⟩

  have hEbic_s1_cube : ∀ y₀ ∈ F_surf, y₀ ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) →
      E_bic (y₀, 1) = g_skel_inv (torus3Proj y₀) := by
    intro y₀ hy₀ hy_bdry
    have h1_mem : (1 : ℝ) ∈ I_bic := ⟨by norm_num, by norm_num⟩
    rcases hFsurf_bdry_cube y₀ hy₀ hy_bdry with hy1f | ⟨hyn, hc2, hbeta_eq⟩
    · rw [hE_1far y₀ 1 hy1f h1_mem]; dsimp [E_1far]; simp only [le_rfl, ↓reduceIte]
      have hbdry_bp : b_plus y₀ ∈ M₃.bdryCarrier := by rw [hBdry_M3]; exact Or.inl (hMaps_bplus hy_bdry)
      have hneg1 : (-1 : ℝ) + (1 - 1) / 8 = -1 := by norm_num
      rw [hneg1, hBdryFix_Hcol _ hbdry_bp, (hBplus_spec y₀ hy_bdry).2]
    · rw [hE_near y₀ 1 hyn h1_mem]; dsimp [E_near]
      let c := J_near_inv y₀
      have hc_mem : c ∈ C_near_surf := hMaps_Jnear_inv hyn
      have hw1 := (hClamp3_spec c hc_mem 1 h1_mem).2.2.2.2.2.1 rfl
      rw [hw1, hc2]
      have h0 : (-(3 / 2 : ℝ) + 3 / 2) = 0 := by norm_num
      rw [h0]
      have hw_out : BraidClosure.mkR3 (c 0) (c 1) 0 ∈ D_xi_out := by
        simp only [D_xi_out, D_xi, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
        exact ⟨⟨hc_mem.2.1, by norm_num, by norm_num⟩, le_rfl⟩
      rw [hΞ_out _ hw_out]; dsimp [Ξ_out]
      have hone : (1 : ℝ) - (0 : ℝ) / 2 = 1 := by norm_num
      change g_skel_inv (torus3Proj ((1 - (0 : ℝ) / 2) • srbBetaPlus B₀ B₁ B₂ (c 0) (c 1))) = _
      rw [hone, one_smul, hbeta_eq]

  have hEbic_s1_prism : ∀ y₀ ∈ F_surf, y₀ ∈ P_prism →
      E_bic (y₀, 1) = ι₃_m (Φ_tube (Ψ_prism_inv y₀)) := by
    intro y₀ hy₀ hyP
    have h1_mem : (1 : ℝ) ∈ I_bic := ⟨by norm_num, by norm_num⟩
    obtain ⟨hyn, _hrho1, hu_eq⟩ := hFsurf_bdry_prism y₀ hy₀ hyP
    rw [hE_near y₀ 1 hyn h1_mem]; dsimp [E_near]
    let c := J_near_inv y₀
    have hc_mem : c ∈ C_near_surf := hMaps_Jnear_inv hyn
    have hw1 := (hClamp3_spec c hc_mem 1 h1_mem).2.2.2.2.2.1 rfl
    rw [hw1]
    have hu_mod : Ψ_prism_inv y₀ ∈ D_prism_model := hMaps_Ψprism_inv hyP
    have hc0 : c 0 = (Ψ_prism_inv y₀) 0 := by rw [← hu_eq]; rfl
    have hc1 : c 1 = (Ψ_prism_inv y₀) 1 := by rw [← hu_eq]; rfl
    have hc2 : c 2 + 3 / 2 = 3 * (Ψ_prism_inv y₀) 2 := by
      have h := congrArg (fun v : R3 => v 2) hu_eq
      change (c 2 + 3 / 2) / 3 = (Ψ_prism_inv y₀) 2 at h
      linarith
    rw [hc0, hc1, hc2]
    have hrho_u : srbRhoTri ((Ψ_prism_inv y₀) 0) ((Ψ_prism_inv y₀) 1) ≤ 5 / 4 :=
      le_trans (((hRhoTri_iff _ _).1).mpr ⟨hu_mod.1, hu_mod.2.1, hu_mod.2.2.1⟩) (by norm_num)
    have hw_mid : BraidClosure.mkR3 ((Ψ_prism_inv y₀) 0) ((Ψ_prism_inv y₀) 1)
        (3 * (Ψ_prism_inv y₀) 2) ∈ D_xi_mid := by
      simp only [D_xi_mid, D_xi, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
      exact ⟨⟨hrho_u, by linarith [hu_mod.2.2.2.1], by linarith [hu_mod.2.2.2.2]⟩,
        by linarith [hu_mod.2.2.2.1], by linarith [hu_mod.2.2.2.2]⟩
    rw [hΞ_mid _ hw_mid]; rfl

  have hEbic_s1_Δ : ∀ y₀ ∈ F_surf, y₀ ∈ Δ_top →
      E_bic (y₀, 1) = zhStdTetEmbed W₁₁.n t₀ (wtFlip_b (Ψ_in y₀)) := by
    intro y₀ hy₀ hyΔ
    have h1_mem : (1 : ℝ) ∈ I_bic := ⟨by norm_num, by norm_num⟩
    rcases hFsurf_bdry_Δ y₀ hy₀ hyΔ with hy3f | ⟨hyn, hc2, hbeta_eq⟩
    · rw [hE_3far y₀ 1 hy3f h1_mem]; dsimp [E_3far]; simp only [le_rfl, ↓reduceIte]
      have hqf_b : srbFlip b_flip (Ψ_in y₀) ∈ wtBdryHomTet (1 / 4) :=
        hFlip_bdry14 _ (hF3_hat_ge1 y₀ hy3f.1).1
      have hbdry_bm : b_minus (srbFlip b_flip (Ψ_in y₀)) ∈ M₃.bdryCarrier := by
        rw [hBdry_M3]; exact Or.inr (hMaps_bminus hqf_b)
      have hneg1 : (-1 : ℝ) + (1 - 1) / 8 = -1 := by norm_num
      rw [hneg1, hBdryFix_Hcol _ hbdry_bm, (hBminus_spec _ hqf_b).2]; rfl
    · rw [hE_near y₀ 1 hyn h1_mem]; dsimp [E_near]
      let c := J_near_inv y₀
      have hc_mem : c ∈ C_near_surf := hMaps_Jnear_inv hyn
      have hw1 := (hClamp3_spec c hc_mem 1 h1_mem).2.2.2.2.2.1 rfl
      rw [hw1, hc2]
      have h3 : ((3 / 2 : ℝ) + 3 / 2) = 3 := by norm_num
      rw [h3]
      have hw_in : BraidClosure.mkR3 (c 0) (c 1) 3 ∈ D_xi_in := by
        simp only [D_xi_in, D_xi, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
        exact ⟨⟨hc_mem.2.1, by norm_num, by norm_num⟩, le_rfl⟩
      rw [hΞ_in _ hw_in]; dsimp [Ξ_in]
      have hone : (1 : ℝ) - ((3 : ℝ) - 3) / 2 = 1 := by norm_num
      change zhStdTetEmbed W₁₁.n t₀
        ((1 - (1 - ((3 : ℝ) - 3) / 2)) • wtBary3 +
         (1 - ((3 : ℝ) - 3) / 2) • srbFlip b_flip (srbBetaIn (c 0) (c 1))) = _
      rw [hone, sub_self, zero_smul, zero_add, one_smul, hbeta_eq]; rfl

  have heW_bdry_cube : ∀ x ∈ S_1, Ψ_star x ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) →
      e_W x = g_skel_inv (torus3Proj (Ψ_star x)) := by
    intro x hx hy
    have hpi := hPiBic_left x (hS1_sub_bic hx)
    have hpair : srbPiBic Ψ_star x = (Ψ_star x, 1) := Prod.ext (hpi.2.2.2.1 hx) (hpi.2.2.1.mp hx)
    have hy_surf : Ψ_star x ∈ F_surf := by rw [← hImg_Ψstar_bdry]; exact Set.mem_image_of_mem _ hx
    dsimp [e_W]; rw [hpair]; exact hEbic_s1_cube (Ψ_star x) hy_surf hy

  have heW_bdry_prism : ∀ x ∈ S_1, Ψ_star x ∈ P_prism →
      e_W x = ι₃_m (Φ_tube (Ψ_prism_inv (Ψ_star x))) := by
    intro x hx hy
    have hpi := hPiBic_left x (hS1_sub_bic hx)
    have hpair : srbPiBic Ψ_star x = (Ψ_star x, 1) := Prod.ext (hpi.2.2.2.1 hx) (hpi.2.2.1.mp hx)
    have hy_surf : Ψ_star x ∈ F_surf := by rw [← hImg_Ψstar_bdry]; exact Set.mem_image_of_mem _ hx
    dsimp [e_W]; rw [hpair]; exact hEbic_s1_prism (Ψ_star x) hy_surf hy

  have heW_bdry_Δ : ∀ x ∈ S_1, Ψ_star x ∈ Δ_top →
      e_W x = zhStdTetEmbed W₁₁.n t₀ (wtFlip_b (Ψ_in (Ψ_star x))) := by
    intro x hx hy
    have hpi := hPiBic_left x (hS1_sub_bic hx)
    have hpair : srbPiBic Ψ_star x = (Ψ_star x, 1) := Prod.ext (hpi.2.2.2.1 hx) (hpi.2.2.1.mp hx)
    have hy_surf : Ψ_star x ∈ F_surf := by rw [← hImg_Ψstar_bdry]; exact Set.mem_image_of_mem _ hx
    dsimp [e_W]; rw [hpair]; exact hEbic_s1_Δ (Ψ_star x) hy_surf hy

  have hImg_eW_S1 : e_W '' S_1 = S_cap := by
    have hEq_img : e_W '' S_1 = (fun y₀ => E_bic (y₀, 1)) '' F_surf := by
      ext w; constructor
      · rintro ⟨x, hx, rfl⟩
        have hpi := hPiBic_left x (hS1_sub_bic hx)
        have hpair : srbPiBic Ψ_star x = (Ψ_star x, 1) := Prod.ext (hpi.2.2.2.1 hx) (hpi.2.2.1.mp hx)
        refine ⟨Ψ_star x, ?_, by dsimp [e_W]; rw [hpair]⟩
        rw [← hImg_Ψstar_bdry]; exact Set.mem_image_of_mem _ hx
      · rintro ⟨y₀, hy₀, rfl⟩
        rw [← hImg_Ψstar_bdry] at hy₀
        obtain ⟨x, hx, rfl⟩ := hy₀
        have hpi := hPiBic_left x (hS1_sub_bic hx)
        have hpair : srbPiBic Ψ_star x = (Ψ_star x, 1) := Prod.ext (hpi.2.2.2.1 hx) (hpi.2.2.1.mp hx)
        exact ⟨x, hx, by dsimp [e_W]; rw [hpair]⟩
    have hI1 : (fun y₀ => E_bic (y₀, 1)) '' F₁ = (g_skel_inv ∘ torus3Proj) '' F₁ :=
      Set.image_congr (fun y₀ hy₀ => hEbic_s1_cube y₀ (Or.inl (Or.inl hy₀)) hy₀.1)
    have hI2 : (fun y₀ => E_bic (y₀, 1)) '' F₂ = (ι₃_m ∘ Φ_tube ∘ Ψ_prism_inv) '' F₂ :=
      Set.image_congr (fun y₀ hy₀ => hEbic_s1_prism y₀ (Or.inl (Or.inr hy₀)) hy₀.1)
    have hI3 : (fun y₀ => E_bic (y₀, 1)) '' F₃ =
        (zhStdTetEmbed W₁₁.n t₀ ∘ srbFlip b_flip ∘ Ψ_in) '' F₃ :=
      Set.image_congr (fun y₀ hy₀ => hEbic_s1_Δ y₀ (Or.inr hy₀) hy₀.1)
    rw [hEq_img]
    dsimp only [F_surf, S_cap]
    rw [Set.image_union, Set.image_union, hI1, hI2, hI3]

  
  have hImg_eW_Cin : e_W '' C_in ⊆ Q_cap_W := by
    rintro _ ⟨x, hx_in, rfl⟩
    have hx_bic := hCin_sub_bic hx_in
    let p := srbPiBic Ψ_star x
    have hp_ebic : p ∈ D_ebic := hMaps_piBic hx_bic
    have hs_in : p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 := ((hPiBic_left x hx_bic).2.2.2.2.1).mp hx_in
    rw [hDebic_union] at hp_ebic
    dsimp [e_W]
    rcases hp_ebic with (hp1 | hpn) | hp3
    · rw [hEqOn_E_1far hp1]; dsimp [E_1far]; rw [if_pos hs_in.2]
      have hm : (b_plus p.1, -1 + (1 - p.2) / 8) ∈ M₃_ext := by
        refine Or.inl ⟨?_, by linarith [hs_in.2], by linarith [hs_in.1]⟩
        rw [hBdry_M3]; exact Or.inl (hMaps_bplus hp1.1.1.1)
      refine Set.mem_image_of_mem _ ⟨hMaps_Hcol hm, ?_⟩
      rintro ⟨u, ⟨hu_mod, hu0, hu1, hu01⟩, hEq⟩
      have hrho_u : srbRhoTri (u 0) (u 1) < 1 := ((hRhoTri_iff _ _).2.1).mpr ⟨hu0, hu1, hu01⟩
      have hu_ext : BraidClosure.mkR3 (u 0) (u 1) (3 * u 2) ∈ srbDExtWide := by
        obtain ⟨h0, h1, h01⟩ := ((hRhoTri_iff _ _).2.2.1).mp (le_of_lt (lt_trans hrho_u (by norm_num)))
        simp only [srbDExtWide, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
        exact ⟨h0, h1, h01, by linarith [hu_mod.2.2.2.1], by linarith [hu_mod.2.2.2.2]⟩
      have hp_eq : (b_plus p.1, -1 + (1 - p.2) / 8) =
          srbExtTube Φ_wide (BraidClosure.mkR3 (u 0) (u 1) (3 * u 2)) := by
        calc (b_plus p.1, -1 + (1 - p.2) / 8)
            = H_col_inv (H_col (b_plus p.1, -1 + (1 - p.2) / 8)) := (hLeft_Hcol _ hm).symm
          _ = H_col_inv (Φ_tube u) := by rw [← hEq]
          _ = srbExtTube Φ_wide (BraidClosure.mkR3 (u 0) (u 1) (3 * u 2)) :=
              hLeft_Hcol _ (hMaps_extTube hu_ext)
      have hsnd_neg : -1 + (1 - p.2) / 8 < 0 := by linarith [hs_in.1]
      by_cases h3u1 : 3 * u 2 ≤ 1
      · simp only [srbExtTube, hMk0, hMk1, hMk2, h3u1, ↓reduceIte, Prod.mk.injEq] at hp_eq
        have hbp_eq : b_plus p.1 = b_plus (srbBetaPlus B₀ B₁ B₂ (u 0) (u 1)) :=
          hp_eq.1.trans (hBplus_eq_wide (u 0) (u 1) (le_of_lt (lt_trans hrho_u (by norm_num)))).symm
        have hbdry_u := (hBeta_wide_props (u 0) (u 1)
          (le_of_lt (lt_trans hrho_u (by norm_num)))).2.2.2.2.2.2.1
        have hp1_eq : p.1 = srbBetaPlus B₀ B₁ B₂ (u 0) (u 1) := by
          rw [← (hBplus_spec p.1 hp1.1.1.1).1, hbp_eq, (hBplus_spec _ hbdry_u).1]
        have hrh_eq := (hBeta_wide_props (u 0) (u 1)
          (le_of_lt (lt_trans hrho_u (by norm_num)))).2.2.2.2.2.2.2.2.2.1
        have hge : (9 / 8 : ℝ) ≤ srbRhoHatPlus B₀ B₁ B₂ p.1 := hp1.1.2
        rw [hp1_eq, hrh_eq] at hge; linarith
      · by_cases h3u2 : 3 * u 2 ≤ 2
        · simp only [srbExtTube, hMk0, hMk1, hMk2, h3u1, h3u2, ↓reduceIte, Prod.mk.injEq] at hp_eq
          linarith [hp_eq.2]
        · simp only [srbExtTube, hMk0, hMk1, hMk2, h3u1, h3u2, ↓reduceIte, Prod.mk.injEq] at hp_eq
          have hbm_eq : b_plus p.1 = b_minus (srbFlip b_flip (srbBetaIn (u 0) (u 1))) :=
            hp_eq.1.trans (hBminus_eq_wide (u 0) (u 1) (le_of_lt (lt_trans hrho_u (by norm_num)))).symm
          have hbdryIn := hFlip_bdry14 _
            (hBeta_wide_props (u 0) (u 1) (le_of_lt (lt_trans hrho_u (by norm_num)))).2.2.2.2.2.2.2.2.2.2.1
          exact Set.disjoint_left.mp hDisj_S3Bin3 (hMaps_bplus hp1.1.1.1)
            (hbm_eq ▸ hMaps_bminus hbdryIn)
    · rw [hEqOn_E_near hpn]; dsimp [E_near]
      let c := J_near_inv p.1
      have hc_mem : c ∈ C_near_surf := hMaps_Jnear_inv hpn.1
      have hsp := hClamp3_spec c hc_mem p.2 hpn.2
      obtain ⟨hrho_ge1, hw0, hw3⟩ := (hsp.2.2.2.2.2.2.1).mp hs_in.2
      let w := srbClamp3 c p.2
      have hw_mid : w ∈ D_xi_mid := ⟨⟨hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩, hw0, hw3⟩
      have hw_ext : w ∈ srbDExtWide := hDxi_mid_eq_ext ▸ hw_mid
      rw [hΞ_mid _ hw_mid]; dsimp [Ξ_mid]
      refine Set.mem_image_of_mem _ ⟨hMaps_Hcol (hMaps_extTube hw_ext), ?_⟩
      rintro ⟨u, ⟨hu_mod, hu0, hu1, hu01⟩, hEq⟩
      have hrho_u : srbRhoTri (u 0) (u 1) < 1 := ((hRhoTri_iff _ _).2.1).mpr ⟨hu0, hu1, hu01⟩
      have hu_ext : BraidClosure.mkR3 (u 0) (u 1) (3 * u 2) ∈ srbDExtWide := by
        obtain ⟨h0, h1, h01⟩ := ((hRhoTri_iff _ _).2.2.1).mp (le_of_lt (lt_trans hrho_u (by norm_num)))
        simp only [srbDExtWide, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
        exact ⟨h0, h1, h01, by linarith [hu_mod.2.2.2.1], by linarith [hu_mod.2.2.2.2]⟩
      have hext_eq : srbExtTube Φ_wide (BraidClosure.mkR3 (u 0) (u 1) (3 * u 2)) = srbExtTube Φ_wide w := by
        rw [← hLeft_Hcol _ (hMaps_extTube hu_ext), ← hLeft_Hcol _ (hMaps_extTube hw_ext)]
        exact congrArg H_col_inv hEq
      have hw_eq := hInj_extTube hu_ext hw_ext hext_eq
      have h0_eq : u 0 = w 0 := by
        have h := congrArg (fun v : R3 => v 0) hw_eq
        rwa [hMk0] at h
      have h1_eq : u 1 = w 1 := by
        have h := congrArg (fun v : R3 => v 1) hw_eq
        rwa [hMk1] at h
      rw [h0_eq, h1_eq] at hrho_u; linarith
    · rw [hEqOn_E_3far hp3]; dsimp [E_3far]; rw [if_pos hs_in.2]
      let q_f := srbFlip b_flip (Ψ_in p.1)
      have hqf_b : q_f ∈ wtBdryHomTet (1 / 4) := hFlip_bdry14 _ (hF3_hat_ge1 p.1 hp3.1.1).1
      have hm : (b_minus q_f, -1 + (1 - p.2) / 8) ∈ M₃_ext := by
        refine Or.inl ⟨?_, by linarith [hs_in.2], by linarith [hs_in.1]⟩
        rw [hBdry_M3]; exact Or.inr (hMaps_bminus hqf_b)
      refine Set.mem_image_of_mem _ ⟨hMaps_Hcol hm, ?_⟩
      rintro ⟨u, ⟨hu_mod, hu0, hu1, hu01⟩, hEq⟩
      have hrho_u : srbRhoTri (u 0) (u 1) < 1 := ((hRhoTri_iff _ _).2.1).mpr ⟨hu0, hu1, hu01⟩
      have hu_ext : BraidClosure.mkR3 (u 0) (u 1) (3 * u 2) ∈ srbDExtWide := by
        obtain ⟨h0, h1, h01⟩ := ((hRhoTri_iff _ _).2.2.1).mp (le_of_lt (lt_trans hrho_u (by norm_num)))
        simp only [srbDExtWide, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
        exact ⟨h0, h1, h01, by linarith [hu_mod.2.2.2.1], by linarith [hu_mod.2.2.2.2]⟩
      have hp_eq : (b_minus q_f, -1 + (1 - p.2) / 8) =
          srbExtTube Φ_wide (BraidClosure.mkR3 (u 0) (u 1) (3 * u 2)) := by
        calc (b_minus q_f, -1 + (1 - p.2) / 8)
            = H_col_inv (H_col (b_minus q_f, -1 + (1 - p.2) / 8)) := (hLeft_Hcol _ hm).symm
          _ = H_col_inv (Φ_tube u) := by rw [← hEq]
          _ = srbExtTube Φ_wide (BraidClosure.mkR3 (u 0) (u 1) (3 * u 2)) :=
              hLeft_Hcol _ (hMaps_extTube hu_ext)
      have hsnd_neg : -1 + (1 - p.2) / 8 < 0 := by linarith [hs_in.1]
      by_cases h3u1 : 3 * u 2 ≤ 1
      · simp only [srbExtTube, hMk0, hMk1, hMk2, h3u1, ↓reduceIte, Prod.mk.injEq] at hp_eq
        have hbp_eq : b_minus q_f = b_plus (srbBetaPlus B₀ B₁ B₂ (u 0) (u 1)) :=
          hp_eq.1.trans (hBplus_eq_wide (u 0) (u 1) (le_of_lt (lt_trans hrho_u (by norm_num)))).symm
        have hbdry_u := (hBeta_wide_props (u 0) (u 1)
          (le_of_lt (lt_trans hrho_u (by norm_num)))).2.2.2.2.2.2.1
        exact Set.disjoint_left.mp hDisj_S3Bin3
          (hbp_eq.symm ▸ hMaps_bplus hbdry_u) (hMaps_bminus hqf_b)
      · by_cases h3u2 : 3 * u 2 ≤ 2
        · simp only [srbExtTube, hMk0, hMk1, hMk2, h3u1, h3u2, ↓reduceIte, Prod.mk.injEq] at hp_eq
          linarith [hp_eq.2]
        · simp only [srbExtTube, hMk0, hMk1, hMk2, h3u1, h3u2, ↓reduceIte, Prod.mk.injEq] at hp_eq
          have hbm_eq : b_minus q_f = b_minus (srbFlip b_flip (srbBetaIn (u 0) (u 1))) :=
            hp_eq.1.trans (hBminus_eq_wide (u 0) (u 1) (le_of_lt (lt_trans hrho_u (by norm_num)))).symm
          have hbdryIn := hFlip_bdry14 _
            (hBeta_wide_props (u 0) (u 1) (le_of_lt (lt_trans hrho_u (by norm_num)))).2.2.2.2.2.2.2.2.2.2.1
          have hqf_eq : q_f = srbFlip b_flip (srbBetaIn (u 0) (u 1)) := by
            rw [← (hBminus_spec q_f hqf_b).1, hbm_eq, (hBminus_spec _ hbdryIn).1]
          have hpsi_eq : Ψ_in p.1 = srbBetaIn (u 0) (u 1) := by
            dsimp only [q_f] at hqf_eq
            rw [← hFlip_inv (Ψ_in p.1), hqf_eq, hFlip_inv]
          have hrh_eq := (hBeta_wide_props (u 0) (u 1)
            (le_of_lt (lt_trans hrho_u (by norm_num)))).2.2.2.2.2.2.2.2.2.2.2
          have hge : (9 / 8 : ℝ) ≤ srbRhoHatIn (Ψ_in p.1) := hp3.1.2
          rw [hpsi_eq, hrh_eq] at hge; linarith

  have heW_Cout_sep : ∀ x ∈ C_out_b, e_W x ∈ Q_cap_W → x ∈ S_1 := by
    intro x hx_out hmem_Q
    have hx_bic := hCout_sub_bic hx_out
    let p := srbPiBic Ψ_star x
    have hp_ebic : p ∈ D_ebic := hMaps_piBic hx_bic
    have hs_out : p.2 ∈ Set.Icc 1 (3 / 2 : ℝ) := ((hPiBic_left x hx_bic).2.2.2.2.2).mp hx_out
    rw [(hPiBic_left x hx_bic).2.2.1]
    by_contra hs_ne1
    have hs_gt1 : 1 < p.2 := lt_of_le_of_ne hs_out.1 (Ne.symm hs_ne1)
    have hn_le1 : ¬ p.2 ≤ 1 := not_le.mpr hs_gt1
    rw [hDebic_union] at hp_ebic
    dsimp [e_W] at hmem_Q
    rcases hp_ebic with (hp1 | hpn) | hp3
    · rw [hEqOn_E_1far hp1] at hmem_Q; dsimp [E_1far] at hmem_Q; rw [if_neg hn_le1] at hmem_Q
      have hnorm_y := (hCubeBdry18_props p.1 hp1.1.1.1).1
      have hnotB3 := (hOutStrict_not_B3 ((1 + (p.2 - 1) / 16) • p.1)
        ((hOutRay_mem p.1 hnorm_y (1 + (p.2 - 1) / 16)
          ⟨by linarith [hs_gt1], by linarith [hs_out.2]⟩).2 (by linarith [hs_gt1]))).2
      exact hnotB3 (hQcap_sub_B3 hmem_Q)
    · rw [hEqOn_E_near hpn] at hmem_Q; dsimp [E_near] at hmem_Q
      let c := J_near_inv p.1
      have hc_mem : c ∈ C_near_surf := hMaps_Jnear_inv hpn.1
      have hsp := hClamp3_spec c hc_mem p.2 hpn.2
      let w := srbClamp3 c p.2
      have hw2_lo : -(1 / 16 : ℝ) ≤ w 2 := hsp.2.2.2.1
      have hw2_hi : w 2 ≤ 49 / 16 := hsp.2.2.2.2.1
      by_cases hw0 : w 2 < 0
      · rw [hΞ_out w ⟨⟨hsp.2.2.1, hw2_lo, hw2_hi⟩, le_of_lt hw0⟩] at hmem_Q
        dsimp [Ξ_out] at hmem_Q
        have hnorm_bp : srbCubeNorm (srbBetaPlus B₀ B₁ B₂ (w 0) (w 1)) = 1 / 8 :=
          (hBeta_wide_props (w 0) (w 1) hsp.2.2.1).2.2.2.2.2.2.2.1
        have hnotB3 := (hOutStrict_not_B3 ((1 - w 2 / 2) • srbBetaPlus B₀ B₁ B₂ (w 0) (w 1))
          ((hOutRay_mem (srbBetaPlus B₀ B₁ B₂ (w 0) (w 1)) hnorm_bp (1 - w 2 / 2)
            ⟨by linarith [hw0], by linarith [hw2_lo]⟩).2 (by linarith [hw0]))).2
        exact hnotB3 (hQcap_sub_B3 hmem_Q)
      · by_cases hw3 : w 2 ≤ 3
        · have hrho_lt1 : srbRhoTri (w 0) (w 1) < 1 := by
            by_contra hge1
            exact hn_le1 ((hsp.2.2.2.2.2.2.1).mpr ⟨not_lt.mp hge1, not_lt.mp hw0, hw3⟩)
          have hw_mid : w ∈ D_xi_mid :=
            ⟨⟨hsp.2.2.1, hw2_lo, hw2_hi⟩, not_lt.mp hw0, hw3⟩
          rw [hEqOn_Ξ_mid hw_mid] at hmem_Q; dsimp [Ξ_mid] at hmem_Q
          obtain ⟨hu0, hu1, hu01⟩ := ((hRhoTri_iff (w 0) (w 1)).2.1).mp hrho_lt1
          let u : R3 := BraidClosure.mkR3 (w 0) (w 1) (w 2 / 3)
          have hu_mod : u ∈ D_prism_model :=
            ⟨le_of_lt hu0, le_of_lt hu1, le_of_lt hu01,
             by change 0 ≤ w 2 / 3; linarith [not_lt.mp hw0],
             by change w 2 / 3 ≤ 1; linarith⟩
          have hu_open : u ∈ D_prism_open := ⟨hu_mod, hu0, hu1, hu01⟩
          have hmk_eq : BraidClosure.mkR3 (u 0) (u 1) (3 * u 2) = w := by
            have h3u : 3 * u 2 = w 2 := by change 3 * (w 2 / 3) = w 2; ring
            rw [h3u]; exact hMkR3_eta w
          have htube_eq : H_col (srbExtTube Φ_wide w) = Φ_tube u := by
            dsimp [Φ_tube, srbPhiTube]; rw [hmk_eq]
          rw [htube_eq] at hmem_Q
          obtain ⟨z, ⟨hzM, hz_nop⟩, hz_eq⟩ := hmem_Q
          have hzu : z = Φ_tube u := hInj_ι3 hzM (hMaps_Φtube hu_mod) hz_eq
          exact hz_nop (hzu ▸ Set.mem_image_of_mem _ hu_open)
        · have hw3_gt : 3 < w 2 := not_le.mp hw3
          have hw_in : w ∈ D_xi_in :=
            ⟨⟨hsp.2.2.1, hw2_lo, hw2_hi⟩, le_of_lt hw3_gt⟩
          rw [hEqOn_Ξ_in hw_in] at hmem_Q; dsimp [Ξ_in] at hmem_Q
          have hbdryIn : srbFlip b_flip (srbBetaIn (w 0) (w 1)) ∈ wtBdryHomTet (1 / 4) :=
            hFlip_bdry14 _ (hBeta_wide_props (w 0) (w 1) hsp.2.2.1).2.2.2.2.2.2.2.2.2.2.1
          have hopen := (hInRay_mem (srbFlip b_flip (srbBetaIn (w 0) (w 1))) hbdryIn
            (1 - (w 2 - 3) / 2) ⟨by linarith [hw2_hi], by linarith [hw3_gt]⟩).2.2
            (by linarith [hw3_gt])
          obtain ⟨z, ⟨hzM, _⟩, hz_eq⟩ := hmem_Q
          exact Set.disjoint_left.mp hDisj_M3 (Set.mem_image_of_mem _ hzM)
            (hz_eq ▸ Set.mem_image_of_mem _ hopen)
    · rw [hEqOn_E_3far hp3] at hmem_Q; dsimp [E_3far] at hmem_Q; rw [if_neg hn_le1] at hmem_Q
      have hqf_b : srbFlip b_flip (Ψ_in p.1) ∈ wtBdryHomTet (1 / 4) :=
        hFlip_bdry14 _ (hF3_hat_ge1 p.1 hp3.1.1).1
      have hopen := (hInRay_mem (srbFlip b_flip (Ψ_in p.1)) hqf_b (1 - (p.2 - 1) / 16)
        ⟨by linarith [hs_out.2], by linarith [hs_gt1]⟩).2.2 (by linarith [hs_gt1])
      obtain ⟨z, ⟨hzM, _⟩, hz_eq⟩ := hmem_Q
      exact Set.disjoint_left.mp hDisj_M3 (Set.mem_image_of_mem _ hzM)
        (hz_eq ▸ Set.mem_image_of_mem _ hopen)

  have hNe_Qint : ((Q_cap_W \ S_cap) \ e_W '' C_in).Nonempty := by
    let y_top : R3 := BraidClosure.mkR3 0 0 (1 / 8)
    have hy_top_bdry : y_top ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) := by
      refine ⟨fun i => ?_, fun hop => ?_⟩
      · fin_cases i
        · change |(0 : ℝ)| ≤ 1 / 8; norm_num
        · change |(0 : ℝ)| ≤ 1 / 8; norm_num
        · change |(1 / 8 : ℝ)| ≤ 1 / 8; norm_num
      · have h2 := hop 2
        change |(1 / 8 : ℝ)| < 1 / 8 at h2
        rw [abs_of_pos (by norm_num)] at h2; linarith
    let b_top := b_plus y_top
    have hb_top_S3 : b_top ∈ S_bdry₃ := hMaps_bplus hy_top_bdry
    have hb_top_bdry : b_top ∈ M₃.bdryCarrier := by rw [hBdry_M3]; exact Or.inl hb_top_S3
    let p_wit : (Fin M₃.n → ℝ) × ℝ := (b_top, -(1 / 2 : ℝ))
    have hp_wit_ext : p_wit ∈ M₃_ext := Or.inl ⟨hb_top_bdry, by norm_num, by norm_num⟩
    let z_wit := H_col p_wit
    have hz_wit_M : z_wit ∈ M₃.carrier := hMaps_Hcol hp_wit_ext
    have hz_wit_nbdry : z_wit ∉ M₃.bdryCarrier := by
      intro hbd
      have h := ((hBdryIff_Hcol p_wit hp_wit_ext).mp hbd).2
      dsimp [p_wit] at h; norm_num at h
    have hp_wit_not_tube : p_wit ∉ srbExtTube Φ_wide '' srbDExtWide := by
      rintro ⟨w, hw, hw_eq⟩
      have hrho_w : srbRhoTri (w 0) (w 1) ≤ 5 / 4 :=
        ((hRhoTri_iff (w 0) (w 1)).2.2.1).mpr ⟨hw.1, hw.2.1, hw.2.2.1⟩
      by_cases hw1 : w 2 ≤ 1
      · simp only [srbExtTube, hw1, ↓reduceIte, p_wit, Prod.mk.injEq] at hw_eq
        have hbp_eq : b_top = b_plus (srbBetaPlus B₀ B₁ B₂ (w 0) (w 1)) :=
          hw_eq.1.symm.trans (hBplus_eq_wide (w 0) (w 1) hrho_w).symm
        have hbdry_w := (hBeta_wide_props (w 0) (w 1) hrho_w).2.2.2.2.2.2.1
        have hy_eq : y_top = srbBetaPlus B₀ B₁ B₂ (w 0) (w 1) := by
          dsimp only [b_top] at hbp_eq
          rw [← (hBplus_spec y_top hy_top_bdry).1, hbp_eq, (hBplus_spec _ hbdry_w).1]
        have hbase_w := (hBeta_wide_props (w 0) (w 1) hrho_w).2.2.2.2.2.1
        have hy2 : y_top 2 = -(1 / 8 : ℝ) := hy_eq ▸ hbase_w.2.2
        change (1 / 8 : ℝ) = -(1 / 8 : ℝ) at hy2; norm_num at hy2
      · by_cases hw2 : w 2 ≤ 2
        · simp only [srbExtTube, hw1, hw2, ↓reduceIte, p_wit, Prod.mk.injEq] at hw_eq
          norm_num at hw_eq
        · simp only [srbExtTube, hw1, hw2, ↓reduceIte, p_wit, Prod.mk.injEq] at hw_eq
          have hbm_eq : b_top = b_minus (srbFlip b_flip (srbBetaIn (w 0) (w 1))) :=
            hw_eq.1.symm.trans (hBminus_eq_wide (w 0) (w 1) hrho_w).symm
          have hbdryIn := hFlip_bdry14 _ (hBeta_wide_props (w 0) (w 1) hrho_w).2.2.2.2.2.2.2.2.2.2.1
          exact Set.disjoint_left.mp hDisj_S3Bin3 hb_top_S3 (hbm_eq ▸ hMaps_bminus hbdryIn)
    refine ⟨ι₃_m z_wit, ?_, ?_⟩
    · rw [hQint_compl_eq]
      refine ⟨?_, ?_⟩
      · rw [← hUnion_W]; exact Or.inr (Or.inl (Set.mem_image_of_mem _ hz_wit_M))
      · rintro ((hwX | ⟨_, ⟨u, hu_mod, rfl⟩, hu_eq⟩) | ⟨q, hq_cl, hq_eq⟩)
        · have hw_S3 : ι₃_m z_wit ∈ ι₃_m '' S_bdry₃ := by
            rw [← hInter_XB3]; exact ⟨hwX, Or.inl (Set.mem_image_of_mem _ hz_wit_M)⟩
          obtain ⟨z', hz'_S3, hz'_eq⟩ := hw_S3
          have hzz : z' = z_wit := hInj_ι3 (hS3_sub_M3 hz'_S3) hz_wit_M hz'_eq
          exact hz_wit_nbdry (by rw [← hzz, hBdry_M3]; exact Or.inl hz'_S3)
        · have hzu : Φ_tube u = z_wit := hInj_ι3 (hMaps_Φtube hu_mod) hz_wit_M hu_eq
          have hrho1 : srbRhoTri (u 0) (u 1) ≤ 1 :=
            ((hRhoTri_iff (u 0) (u 1)).1).mpr ⟨hu_mod.1, hu_mod.2.1, hu_mod.2.2.1⟩
          obtain ⟨h0, h1, h01⟩ := ((hRhoTri_iff _ _).2.2.1).mp (le_trans hrho1 (by norm_num))
          have hu_ext : BraidClosure.mkR3 (u 0) (u 1) (3 * u 2) ∈ srbDExtWide := by
            simp only [srbDExtWide, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
            exact ⟨h0, h1, h01, by linarith [hu_mod.2.2.2.1], by linarith [hu_mod.2.2.2.2]⟩
          have hp_eq : srbExtTube Φ_wide (BraidClosure.mkR3 (u 0) (u 1) (3 * u 2)) = p_wit := by
            rw [← hLeft_Hcol _ (hMaps_extTube hu_ext), ← hLeft_Hcol _ hp_wit_ext]
            exact congrArg H_col_inv hzu
          exact hp_wit_not_tube ⟨_, hu_ext, hp_eq⟩
        · have hq_bdry : q ∈ wtBdryHomTet (1 / 4) :=
            ⟨hq_cl, fun hop => Set.disjoint_left.mp hDisj_M3
              (Set.mem_image_of_mem _ hz_wit_M) (hq_eq ▸ Set.mem_image_of_mem _ hop)⟩
          have hw_Bin3 : ι₃_m z_wit ∈ ι₃_m '' B_in₃ := by
            rw [hImg_Bin3, ← hq_eq]; exact Set.mem_image_of_mem _ hq_bdry
          obtain ⟨z', hz'_B, hz'_eq⟩ := hw_Bin3
          have hzz : z' = z_wit := hInj_ι3 (hBin3_sub_M3 hz'_B) hz_wit_M hz'_eq
          exact hz_wit_nbdry (by rw [← hzz, hBdry_M3]; exact Or.inr hz'_B)
    · rintro ⟨x, hx_in, hx_eq⟩
      have hx_bic := hCin_sub_bic hx_in
      let p := srbPiBic Ψ_star x
      have hp_ebic : p ∈ D_ebic := hMaps_piBic hx_bic
      have hs_in : p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 := ((hPiBic_left x hx_bic).2.2.2.2.1).mp hx_in
      rw [hDebic_union] at hp_ebic
      dsimp [e_W] at hx_eq
      rcases hp_ebic with (hp1 | hpn) | hp3
      · rw [hEqOn_E_1far hp1] at hx_eq; dsimp [E_1far] at hx_eq; rw [if_pos hs_in.2] at hx_eq
        have hm : (b_plus p.1, -1 + (1 - p.2) / 8) ∈ M₃_ext := by
          refine Or.inl ⟨?_, by linarith [hs_in.2], by linarith [hs_in.1]⟩
          rw [hBdry_M3]; exact Or.inl (hMaps_bplus hp1.1.1.1)
        have hz_eq := hInj_ι3 (hMaps_Hcol hm) hz_wit_M hx_eq
        have hp_eq : (b_plus p.1, -1 + (1 - p.2) / 8) = p_wit := by
          rw [← hLeft_Hcol _ hm, ← hLeft_Hcol _ hp_wit_ext]; exact congrArg H_col_inv hz_eq
        have hsnd : -1 + (1 - p.2) / 8 = -(1 / 2 : ℝ) := congrArg Prod.snd hp_eq
        linarith [hs_in.1]
      · rw [hEqOn_E_near hpn] at hx_eq; dsimp [E_near] at hx_eq
        let c := J_near_inv p.1
        have hc_mem : c ∈ C_near_surf := hMaps_Jnear_inv hpn.1
        have hsp := hClamp3_spec c hc_mem p.2 hpn.2
        obtain ⟨_, hw0, hw3⟩ := (hsp.2.2.2.2.2.2.1).mp hs_in.2
        let w := srbClamp3 c p.2
        have hw_mid : w ∈ D_xi_mid := ⟨⟨hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩, hw0, hw3⟩
        have hw_ext : w ∈ srbDExtWide := hDxi_mid_eq_ext ▸ hw_mid
        rw [hEqOn_Ξ_mid hw_mid] at hx_eq; dsimp [Ξ_mid] at hx_eq
        have hz_eq := hInj_ι3 (hMaps_Hcol (hMaps_extTube hw_ext)) hz_wit_M hx_eq
        have hp_eq : srbExtTube Φ_wide w = p_wit := by
          rw [← hLeft_Hcol _ (hMaps_extTube hw_ext), ← hLeft_Hcol _ hp_wit_ext]
          exact congrArg H_col_inv hz_eq
        exact hp_wit_not_tube ⟨w, hw_ext, hp_eq⟩
      · rw [hEqOn_E_3far hp3] at hx_eq; dsimp [E_3far] at hx_eq; rw [if_pos hs_in.2] at hx_eq
        let q_f := srbFlip b_flip (Ψ_in p.1)
        have hqf_b : q_f ∈ wtBdryHomTet (1 / 4) := hFlip_bdry14 _ (hF3_hat_ge1 p.1 hp3.1.1).1
        have hm : (b_minus q_f, -1 + (1 - p.2) / 8) ∈ M₃_ext := by
          refine Or.inl ⟨?_, by linarith [hs_in.2], by linarith [hs_in.1]⟩
          rw [hBdry_M3]; exact Or.inr (hMaps_bminus hqf_b)
        have hz_eq := hInj_ι3 (hMaps_Hcol hm) hz_wit_M hx_eq
        have hp_eq : (b_minus q_f, -1 + (1 - p.2) / 8) = p_wit := by
          rw [← hLeft_Hcol _ hm, ← hLeft_Hcol _ hp_wit_ext]; exact congrArg H_col_inv hz_eq
        have hsnd : -1 + (1 - p.2) / 8 = -(1 / 2 : ℝ) := congrArg Prod.snd hp_eq
        linarith [hs_in.1]

  
  have hUniq_out : ∀ y₁ ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8),
      ∀ y₂ ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8),
      g_skel_inv (torus3Proj y₁) = g_skel_inv (torus3Proj y₂) → y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have hc1 : y₁ ∈ closedCube3 (5 / 32) \ openCube3 (1 / 8) :=
      ⟨fun i => le_of_lt (hy₁.1 i), fun hop => hy₁.2 (fun i => le_of_lt (hop i))⟩
    have hc2 : y₂ ∈ closedCube3 (5 / 32) \ openCube3 (1 / 8) :=
      ⟨fun i => le_of_lt (hy₂.1 i), fun hop => hy₂.2 (fun i => le_of_lt (hop i))⟩
    have hp_eq : torus3Proj y₁ = torus3Proj y₂ := by
      rw [← hRight_gskel _ (hCout_proj_Pext y₁ hc1), ← hRight_gskel _ (hCout_proj_Pext y₂ hc2), hEq]
    exact hInj_proj_532 hc1.1 hc2.1 hp_eq

  obtain ⟨inv_Ebic, hInvEbic_def⟩ : ∃ inv_Ebic : (Fin W₁₁.n → ℝ) → R3 × ℝ,
      ∀ w_amb, inv_Ebic w_amb =
        if h1 : ∃ y ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8), g_skel_inv (torus3Proj y) = w_amb then
          let y := Classical.choose h1
          let y_proj := (8 * srbCubeNorm y)⁻¹ • y
          if srbRhoHatPlus B₀ B₁ B₂ y_proj ≤ 5 / 4 then
            let u := srbUPlus B₀ B₁ B₂ y_proj
            let cs := srbInvClamp3 (BraidClosure.mkR3 u.1 u.2 (2 * (1 - 8 * srbCubeNorm y)))
            (J_near cs.1, cs.2)
          else
            (y_proj, 128 * srbCubeNorm y - 15)
        else if h2 : ∃ q ∈ wtOpenHomTet (1 / 4), zhStdTetEmbed W₁₁.n t₀ q = w_amb then
          let q := Classical.choose h2
          let q_proj := wtBary3 + (4 * wtTetGauge q)⁻¹ • (q - wtBary3)
          let q_unflip := srbFlip b_flip q_proj
          if srbRhoHatIn q_unflip ≤ 5 / 4 then
            let u := srbUIn q_unflip
            let cs := srbInvClamp3 (BraidClosure.mkR3 u.1 u.2 (3 + 2 * (1 - 4 * wtTetGauge q)))
            (J_near cs.1, cs.2)
          else
            (Ψ_in_inv q_unflip, 17 - 64 * wtTetGauge q)
        else if h3 : ∃ z ∈ M₃.carrier, ι₃_m z = w_amb then
          let z := Classical.choose h3
          let p_m := H_col_inv z
          if hext : ∃ w ∈ srbDExtWide, srbExtTube Φ_wide w = p_m then
            let w := Classical.choose hext
            let cs := srbInvClamp3 w
            (J_near cs.1, cs.2)
          else if p_m.1 ∈ S_bdry₃ then
            (y_plus_of p_m.1, 1 - 8 * (p_m.2 + 1))
          else
            (Ψ_in_inv (srbFlip b_flip (q_minus_of p_m.1)), 1 - 8 * (p_m.2 + 1))
        else (0, 0) :=
    ⟨_, fun _ => rfl⟩

  have hCol_not_extTube_S : ∀ y₀ ∈ F₁_far, ¬ y₀ ∈ F_near → ∀ s_col : ℝ, s_col < 0 →
      ¬ ∃ w ∈ srbDExtWide, srbExtTube Φ_wide w = (b_plus y₀, s_col) := by
    intro y₀ hy1 hn_near s_col hs_neg ⟨w, hw, hw_eq⟩
    have hrho_w : srbRhoTri (w 0) (w 1) ≤ 5 / 4 :=
      ((hRhoTri_iff (w 0) (w 1)).2.2.1).mpr ⟨hw.1, hw.2.1, hw.2.2.1⟩
    by_cases hw1 : w 2 ≤ 1
    · simp only [srbExtTube, hw1, ↓reduceIte, Prod.mk.injEq] at hw_eq
      have hbp_eq : b_plus y₀ = b_plus (srbBetaPlus B₀ B₁ B₂ (w 0) (w 1)) :=
        hw_eq.1.symm.trans (hBplus_eq_wide (w 0) (w 1) hrho_w).symm
      have hbdry_w := (hBeta_wide_props (w 0) (w 1) hrho_w).2.2.2.2.2.2.1
      have hy_eq : y₀ = srbBetaPlus B₀ B₁ B₂ (w 0) (w 1) := by
        rw [← (hBplus_spec y₀ hy1.1.1).1, hbp_eq, (hBplus_spec _ hbdry_w).1]
      have hrh_eq := (hBeta_wide_props (w 0) (w 1) hrho_w).2.2.2.2.2.2.2.2.2.1
      exact hn_near (Or.inl (Or.inl ⟨hy1.1, by rw [hy_eq, hrh_eq]; exact hrho_w⟩))
    · by_cases hw2 : w 2 ≤ 2
      · simp only [srbExtTube, hw1, hw2, ↓reduceIte, Prod.mk.injEq] at hw_eq
        linarith [hw_eq.2]
      · simp only [srbExtTube, hw1, hw2, ↓reduceIte, Prod.mk.injEq] at hw_eq
        have hbm_eq : b_plus y₀ = b_minus (srbFlip b_flip (srbBetaIn (w 0) (w 1))) :=
          hw_eq.1.symm.trans (hBminus_eq_wide (w 0) (w 1) hrho_w).symm
        have hbdryIn := hFlip_bdry14 _ (hBeta_wide_props (w 0) (w 1) hrho_w).2.2.2.2.2.2.2.2.2.2.1
        exact Set.disjoint_left.mp hDisj_S3Bin3 (hMaps_bplus hy1.1.1) (hbm_eq ▸ hMaps_bminus hbdryIn)

  have hCol_not_extTube_B : ∀ y₀ ∈ F₃_far, ¬ y₀ ∈ F_near → ∀ s_col : ℝ, s_col < 0 →
      ¬ ∃ w ∈ srbDExtWide, srbExtTube Φ_wide w = (b_minus (srbFlip b_flip (Ψ_in y₀)), s_col) := by
    intro y₀ hy3 hn_near s_col hs_neg ⟨w, hw, hw_eq⟩
    have hqf_b : srbFlip b_flip (Ψ_in y₀) ∈ wtBdryHomTet (1 / 4) :=
      hFlip_bdry14 _ (hF3_hat_ge1 y₀ hy3.1).1
    have hrho_w : srbRhoTri (w 0) (w 1) ≤ 5 / 4 :=
      ((hRhoTri_iff (w 0) (w 1)).2.2.1).mpr ⟨hw.1, hw.2.1, hw.2.2.1⟩
    by_cases hw1 : w 2 ≤ 1
    · simp only [srbExtTube, hw1, ↓reduceIte, Prod.mk.injEq] at hw_eq
      have hbp_eq : b_minus (srbFlip b_flip (Ψ_in y₀)) = b_plus (srbBetaPlus B₀ B₁ B₂ (w 0) (w 1)) :=
        hw_eq.1.symm.trans (hBplus_eq_wide (w 0) (w 1) hrho_w).symm
      have hbdry_w := (hBeta_wide_props (w 0) (w 1) hrho_w).2.2.2.2.2.2.1
      exact Set.disjoint_left.mp hDisj_S3Bin3
        (hbp_eq.symm ▸ hMaps_bplus hbdry_w) (hMaps_bminus hqf_b)
    · by_cases hw2 : w 2 ≤ 2
      · simp only [srbExtTube, hw1, hw2, ↓reduceIte, Prod.mk.injEq] at hw_eq
        linarith [hw_eq.2]
      · simp only [srbExtTube, hw1, hw2, ↓reduceIte, Prod.mk.injEq] at hw_eq
        have hbm_eq : b_minus (srbFlip b_flip (Ψ_in y₀)) =
            b_minus (srbFlip b_flip (srbBetaIn (w 0) (w 1))) :=
          hw_eq.1.symm.trans (hBminus_eq_wide (w 0) (w 1) hrho_w).symm
        have hbdryIn := hFlip_bdry14 _ (hBeta_wide_props (w 0) (w 1) hrho_w).2.2.2.2.2.2.2.2.2.2.1
        have hqf_eq : srbFlip b_flip (Ψ_in y₀) = srbFlip b_flip (srbBetaIn (w 0) (w 1)) := by
          rw [← (hBminus_spec _ hqf_b).1, hbm_eq, (hBminus_spec _ hbdryIn).1]
        have hpsi_eq : Ψ_in y₀ = srbBetaIn (w 0) (w 1) := by
          rw [← hFlip_inv (Ψ_in y₀), ← hFlip_inv (srbBetaIn (w 0) (w 1)), hqf_eq]
        have hrh_eq := (hBeta_wide_props (w 0) (w 1) hrho_w).2.2.2.2.2.2.2.2.2.2.2
        exact hn_near (Or.inr ⟨hy3.1, by rw [hpsi_eq, hrh_eq]; exact hrho_w⟩)

  have hLeft_inv_Ebic : ∀ p ∈ D_ebic, inv_Ebic (E_bic p) = p := by
    rintro ⟨y₀, s⟩ hp
    have hs : s ∈ I_bic := hp.2
    by_cases hyn : y₀ ∈ F_near
    · rw [hE_near y₀ s hyn hs]; dsimp [E_near]
      let c := J_near_inv y₀
      have hc_mem : c ∈ C_near_surf := hMaps_Jnear_inv hyn
      have hsp := hClamp3_spec c hc_mem s hs
      let w := srbClamp3 c s
      by_cases hw0 : w 2 < 0
      · rw [hΞ_out w ⟨⟨hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩, le_of_lt hw0⟩]; dsimp [Ξ_out]
        let bp := srbBetaPlus B₀ B₁ B₂ (w 0) (w 1)
        let y := (1 - w 2 / 2) • bp
        have hbp_props := hBeta_wide_props (w 0) (w 1) hsp.2.2.1
        have hnorm_bp : srbCubeNorm bp = 1 / 8 := hbp_props.2.2.2.2.2.2.2.1
        have hy_out : y ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8) :=
          (hOutRay_mem bp hnorm_bp (1 - w 2 / 2) ⟨by linarith, by linarith [hsp.2.2.2.1]⟩).2 (by linarith)
        have h1_ex : ∃ y' ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8),
            g_skel_inv (torus3Proj y') = g_skel_inv (torus3Proj y) := ⟨y, hy_out, rfl⟩
        rw [hInvEbic_def, dif_pos h1_ex]; dsimp only
        have hy_ch : Classical.choose h1_ex = y :=
          hUniq_out _ (Classical.choose_spec h1_ex).1 y hy_out (Classical.choose_spec h1_ex).2
        rw [hy_ch]
        have hnorm_y : srbCubeNorm y = (1 - w 2 / 2) * (1 / 8) := by
          rw [hCubeNorm_smul _ (by linarith) bp, hnorm_bp]
        have h8norm : 8 * srbCubeNorm y = 1 - w 2 / 2 := by linarith
        have hne0 : (1 - w 2 / 2) ≠ 0 := by linarith
        have hy_proj : (8 * srbCubeNorm y)⁻¹ • y = bp := by
          dsimp [y]; rw [h8norm, smul_smul, inv_mul_cancel₀ hne0, one_smul]
        rw [hy_proj]
        have hrh_le : srbRhoHatPlus B₀ B₁ B₂ bp ≤ 5 / 4 := by
          rw [hbp_props.2.2.2.2.2.2.2.2.2.1]; exact hsp.2.2.1
        rw [if_pos hrh_le]
        have hu_eq : srbUPlus B₀ B₁ B₂ bp = (w 0, w 1) := hbp_props.2.2.2.2.2.2.2.2.1
        have hz_eq : 2 * (1 - 8 * srbCubeNorm y) = w 2 := by linarith
        rw [hu_eq, hz_eq]; dsimp only
        rw [hMkR3_eta w, hsp.1]; dsimp only
        rw [hRight_Jnear y₀ hyn]
      · by_cases hw3 : w 2 ≤ 3
        · have hw_mid : w ∈ D_xi_mid :=
            ⟨⟨hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩, not_lt.mp hw0, hw3⟩
          have hw_ext : w ∈ srbDExtWide := hDxi_mid_eq_ext ▸ hw_mid
          rw [hΞ_mid _ hw_mid]; dsimp [Ξ_mid]
          let z := H_col (srbExtTube Φ_wide w)
          have hz_M : z ∈ M₃.carrier := hMaps_Hcol (hMaps_extTube hw_ext)
          have hn1 : ¬ ∃ y' ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8),
              g_skel_inv (torus3Proj y') = ι₃_m z := by
            rintro ⟨y', hy', hEq⟩
            exact (hOutStrict_not_B3 y' hy').2 (hEq ▸ Or.inl (Set.mem_image_of_mem _ hz_M))
          have hn2 : ¬ ∃ q' ∈ wtOpenHomTet (1 / 4), zhStdTetEmbed W₁₁.n t₀ q' = ι₃_m z := by
            rintro ⟨q', hq', hEq⟩
            exact Set.disjoint_left.mp hDisj_M3 (Set.mem_image_of_mem _ hz_M)
              (hEq ▸ Set.mem_image_of_mem _ hq')
          have h3_ex : ∃ z' ∈ M₃.carrier, ι₃_m z' = ι₃_m z := ⟨z, hz_M, rfl⟩
          rw [hInvEbic_def, dif_neg hn1, dif_neg hn2, dif_pos h3_ex]; dsimp only
          have hz_ch : Classical.choose h3_ex = z :=
            hInj_ι3 (Classical.choose_spec h3_ex).1 hz_M (Classical.choose_spec h3_ex).2
          have hpm : H_col_inv (Classical.choose h3_ex) = srbExtTube Φ_wide w := by
            rw [hz_ch]; exact hLeft_Hcol _ (hMaps_extTube hw_ext)
          have hext_ex : ∃ w' ∈ srbDExtWide,
              srbExtTube Φ_wide w' = H_col_inv (Classical.choose h3_ex) :=
            ⟨w, hw_ext, hpm.symm⟩
          rw [dif_pos hext_ex]
          have hw_ch : Classical.choose hext_ex = w :=
            hInj_extTube (Classical.choose_spec hext_ex).1 hw_ext
              ((Classical.choose_spec hext_ex).2.trans hpm)
          rw [hw_ch, hsp.1]; dsimp only
          rw [hRight_Jnear y₀ hyn]
        · have hw_gt3 : 3 < w 2 := not_le.mp hw3
          have hw_in : w ∈ D_xi_in := ⟨⟨hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩, le_of_lt hw_gt3⟩
          rw [hΞ_in _ hw_in]; dsimp [Ξ_in]
          let q_f := srbFlip b_flip (srbBetaIn (w 0) (w 1))
          let lam := 1 - (w 2 - 3) / 2
          have hlam_def : lam = 1 - (w 2 - 3) / 2 := rfl
          let q := (1 - lam) • wtBary3 + lam • q_f
          have hbp_props := hBeta_wide_props (w 0) (w 1) hsp.2.2.1
          have hqf_b : q_f ∈ wtBdryHomTet (1 / 4) := hFlip_bdry14 _ hbp_props.2.2.2.2.2.2.2.2.2.2.1
          have hray := hInRay_mem q_f hqf_b lam ⟨by linarith [hlam_def, hsp.2.2.2.2.1], by linarith [hlam_def]⟩
          have hq_open : q ∈ wtOpenHomTet (1 / 4) := hray.2.2 (by linarith [hlam_def])
          have hn1 : ¬ ∃ y' ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8),
              g_skel_inv (torus3Proj y') = zhStdTetEmbed W₁₁.n t₀ q := by
            rintro ⟨y', hy', hEq⟩
            exact (hOutStrict_not_B3 y' hy').2 (hEq ▸ Or.inr (Set.mem_image_of_mem _ hray.2.1))
          have h2_ex : ∃ q' ∈ wtOpenHomTet (1 / 4),
              zhStdTetEmbed W₁₁.n t₀ q' = zhStdTetEmbed W₁₁.n t₀ q := ⟨q, hq_open, rfl⟩
          rw [hInvEbic_def, dif_neg hn1, dif_pos h2_ex]; dsimp only
          have hq_ch : Classical.choose h2_ex = q := hInj_tetEmbed (Classical.choose_spec h2_ex).2
          rw [hq_ch]
          have h4g : 4 * wtTetGauge q = lam := by rw [hray.1]; ring
          have hlam_ne0 : lam ≠ 0 := by linarith [hlam_def, hsp.2.2.2.2.1]
          have hq_proj : wtBary3 + (4 * wtTetGauge q)⁻¹ • (q - wtBary3) = q_f := by
            rw [h4g]
            have hsub : q - wtBary3 = lam • (q_f - wtBary3) := by dsimp [q]; module
            rw [hsub, smul_smul, inv_mul_cancel₀ hlam_ne0, one_smul, add_sub_cancel]
          have hqun : srbFlip b_flip (wtBary3 + (4 * wtTetGauge q)⁻¹ • (q - wtBary3)) =
              srbBetaIn (w 0) (w 1) := by
            rw [hq_proj]; exact hFlip_inv _
          rw [hqun]
          have hrh_le : srbRhoHatIn (srbBetaIn (w 0) (w 1)) ≤ 5 / 4 := by
            rw [hbp_props.2.2.2.2.2.2.2.2.2.2.2]; exact hsp.2.2.1
          rw [if_pos hrh_le]
          have hu_eq : srbUIn (srbBetaIn (w 0) (w 1)) = (w 0, w 1) := (hBetaIn_ident (w 0) (w 1)).2.1
          have hz_eq : 3 + 2 * (1 - 4 * wtTetGauge q) = w 2 := by rw [h4g]; dsimp [lam]; ring
          rw [hu_eq, hz_eq]; dsimp only
          rw [hMkR3_eta w, hsp.1]; dsimp only
          rw [hRight_Jnear y₀ hyn]
    · have hy_surf : y₀ ∈ F_surf := hp.1
      rw [hFsurf_union] at hy_surf
      rcases hy_surf with (hy1 | hyn') | hy3
      · rw [hE_1far y₀ s hy1 hs]; dsimp [E_1far]
        have hn_le54 : ¬ srbRhoHatPlus B₀ B₁ B₂ y₀ ≤ 5 / 4 :=
          fun hle => hyn (Or.inl (Or.inl ⟨hy1.1, hle⟩))
        by_cases hs1 : s ≤ 1
        · rw [if_pos hs1]
          let p_m : (Fin M₃.n → ℝ) × ℝ := (b_plus y₀, -1 + (1 - s) / 8)
          have hpm_ext : p_m ∈ M₃_ext := by
            refine Or.inl ⟨?_, by dsimp [p_m]; linarith [hs.2], by dsimp [p_m]; linarith [hs.1]⟩
            rw [hBdry_M3]; exact Or.inl (hMaps_bplus hy1.1.1)
          let z := H_col p_m
          have hz_M : z ∈ M₃.carrier := hMaps_Hcol hpm_ext
          have hn1 : ¬ ∃ y' ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8),
              g_skel_inv (torus3Proj y') = ι₃_m z := by
            rintro ⟨y', hy', hEq⟩
            exact (hOutStrict_not_B3 y' hy').2 (hEq ▸ Or.inl (Set.mem_image_of_mem _ hz_M))
          have hn2 : ¬ ∃ q' ∈ wtOpenHomTet (1 / 4), zhStdTetEmbed W₁₁.n t₀ q' = ι₃_m z := by
            rintro ⟨q', hq', hEq⟩
            exact Set.disjoint_left.mp hDisj_M3 (Set.mem_image_of_mem _ hz_M)
              (hEq ▸ Set.mem_image_of_mem _ hq')
          have h3_ex : ∃ z' ∈ M₃.carrier, ι₃_m z' = ι₃_m z := ⟨z, hz_M, rfl⟩
          rw [hInvEbic_def, dif_neg hn1, dif_neg hn2, dif_pos h3_ex]; dsimp only
          have hz_ch : Classical.choose h3_ex = z :=
            hInj_ι3 (Classical.choose_spec h3_ex).1 hz_M (Classical.choose_spec h3_ex).2
          have hpm_eq : H_col_inv (Classical.choose h3_ex) = p_m := by
            rw [hz_ch]; exact hLeft_Hcol _ hpm_ext
          have hnot_ext : ¬ ∃ w' ∈ srbDExtWide,
              srbExtTube Φ_wide w' = H_col_inv (Classical.choose h3_ex) := by
            rw [hpm_eq]; exact hCol_not_extTube_S y₀ hy1 hyn (-1 + (1 - s) / 8) (by linarith [hs.1])
          rw [dif_neg hnot_ext, hpm_eq, if_pos (hMaps_bplus hy1.1.1)]
          refine Prod.ext (hBplus_spec y₀ hy1.1.1).1 ?_
          dsimp [p_m]; ring
        · rw [if_neg hs1]
          let y := (1 + (s - 1) / 16) • y₀
          have hnorm_y0 : srbCubeNorm y₀ = 1 / 8 := (hCubeBdry18_props y₀ hy1.1.1).1
          have hy_out : y ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8) :=
            (hOutRay_mem y₀ hnorm_y0 _ ⟨by linarith, by linarith [hs.2]⟩).2 (by linarith)
          have h1_ex : ∃ y' ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8),
              g_skel_inv (torus3Proj y') = g_skel_inv (torus3Proj y) := ⟨y, hy_out, rfl⟩
          rw [hInvEbic_def, dif_pos h1_ex]; dsimp only
          have hy_ch : Classical.choose h1_ex = y :=
            hUniq_out _ (Classical.choose_spec h1_ex).1 y hy_out (Classical.choose_spec h1_ex).2
          rw [hy_ch]
          have hnorm_y : srbCubeNorm y = (1 + (s - 1) / 16) * (1 / 8) := by
            rw [hCubeNorm_smul _ (by linarith) y₀, hnorm_y0]
          have h8norm : 8 * srbCubeNorm y = 1 + (s - 1) / 16 := by linarith
          have hne0 : (1 + (s - 1) / 16) ≠ 0 := by linarith
          have hy_proj : (8 * srbCubeNorm y)⁻¹ • y = y₀ := by
            dsimp [y]; rw [h8norm, smul_smul, inv_mul_cancel₀ hne0, one_smul]
          rw [hy_proj, if_neg hn_le54]
          exact Prod.ext rfl (by linarith)
      · exact False.elim (hyn hyn')
      · rw [hE_3far y₀ s hy3 hs]; dsimp [E_3far]
        have hn_le54 : ¬ srbRhoHatIn (Ψ_in y₀) ≤ 5 / 4 :=
          fun hle => hyn (Or.inr ⟨hy3.1, hle⟩)
        let q_f := srbFlip b_flip (Ψ_in y₀)
        have hqf_b : q_f ∈ wtBdryHomTet (1 / 4) := hFlip_bdry14 _ (hF3_hat_ge1 y₀ hy3.1).1
        by_cases hs1 : s ≤ 1
        · rw [if_pos hs1]
          let p_m : (Fin M₃.n → ℝ) × ℝ := (b_minus q_f, -1 + (1 - s) / 8)
          have hpm_ext : p_m ∈ M₃_ext := by
            refine Or.inl ⟨?_, by dsimp [p_m]; linarith [hs.2], by dsimp [p_m]; linarith [hs.1]⟩
            rw [hBdry_M3]; exact Or.inr (hMaps_bminus hqf_b)
          let z := H_col p_m
          have hz_M : z ∈ M₃.carrier := hMaps_Hcol hpm_ext
          have hn1 : ¬ ∃ y' ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8),
              g_skel_inv (torus3Proj y') = ι₃_m z := by
            rintro ⟨y', hy', hEq⟩
            exact (hOutStrict_not_B3 y' hy').2 (hEq ▸ Or.inl (Set.mem_image_of_mem _ hz_M))
          have hn2 : ¬ ∃ q' ∈ wtOpenHomTet (1 / 4), zhStdTetEmbed W₁₁.n t₀ q' = ι₃_m z := by
            rintro ⟨q', hq', hEq⟩
            exact Set.disjoint_left.mp hDisj_M3 (Set.mem_image_of_mem _ hz_M)
              (hEq ▸ Set.mem_image_of_mem _ hq')
          have h3_ex : ∃ z' ∈ M₃.carrier, ι₃_m z' = ι₃_m z := ⟨z, hz_M, rfl⟩
          rw [hInvEbic_def, dif_neg hn1, dif_neg hn2, dif_pos h3_ex]; dsimp only
          have hz_ch : Classical.choose h3_ex = z :=
            hInj_ι3 (Classical.choose_spec h3_ex).1 hz_M (Classical.choose_spec h3_ex).2
          have hpm_eq : H_col_inv (Classical.choose h3_ex) = p_m := by
            rw [hz_ch]; exact hLeft_Hcol _ hpm_ext
          have hnot_ext : ¬ ∃ w' ∈ srbDExtWide,
              srbExtTube Φ_wide w' = H_col_inv (Classical.choose h3_ex) := by
            rw [hpm_eq]; exact hCol_not_extTube_B y₀ hy3 hyn (-1 + (1 - s) / 8) (by linarith [hs.1])
          have hn_S3 : p_m.1 ∉ S_bdry₃ :=
            fun hS => Set.disjoint_left.mp hDisj_S3Bin3 hS (hMaps_bminus hqf_b)
          rw [dif_neg hnot_ext, hpm_eq, if_neg hn_S3]
          refine Prod.ext ?_ (by dsimp [p_m]; ring)
          dsimp [p_m]
          rw [(hBminus_spec q_f hqf_b).1, hFlip_inv, hLeft_Ψin y₀ hy3.1.1]
        · rw [if_neg hs1]
          let lam := 1 - (s - 1) / 16
          have hlam_def : lam = 1 - (s - 1) / 16 := rfl
          let q := (1 - lam) • wtBary3 + lam • q_f
          have hray := hInRay_mem q_f hqf_b lam ⟨by linarith [hlam_def, hs.2], by linarith [hlam_def]⟩
          have hq_open : q ∈ wtOpenHomTet (1 / 4) := hray.2.2 (by linarith [hlam_def])
          have hn1 : ¬ ∃ y' ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8),
              g_skel_inv (torus3Proj y') = zhStdTetEmbed W₁₁.n t₀ q := by
            rintro ⟨y', hy', hEq⟩
            exact (hOutStrict_not_B3 y' hy').2 (hEq ▸ Or.inr (Set.mem_image_of_mem _ hray.2.1))
          have h2_ex : ∃ q' ∈ wtOpenHomTet (1 / 4),
              zhStdTetEmbed W₁₁.n t₀ q' = zhStdTetEmbed W₁₁.n t₀ q := ⟨q, hq_open, rfl⟩
          rw [hInvEbic_def, dif_neg hn1, dif_pos h2_ex]; dsimp only
          have hq_ch : Classical.choose h2_ex = q := hInj_tetEmbed (Classical.choose_spec h2_ex).2
          rw [hq_ch]
          have h4g : 4 * wtTetGauge q = lam := by rw [hray.1]; ring
          have hlam_ne0 : lam ≠ 0 := by linarith [hlam_def, hs.2]
          have hq_proj : wtBary3 + (4 * wtTetGauge q)⁻¹ • (q - wtBary3) = q_f := by
            rw [h4g]
            have hsub : q - wtBary3 = lam • (q_f - wtBary3) := by dsimp [q]; module
            rw [hsub, smul_smul, inv_mul_cancel₀ hlam_ne0, one_smul, add_sub_cancel]
          have hqun : srbFlip b_flip (wtBary3 + (4 * wtTetGauge q)⁻¹ • (q - wtBary3)) = Ψ_in y₀ := by
            rw [hq_proj]; exact hFlip_inv _
          rw [hqun, if_neg hn_le54, hLeft_Ψin y₀ hy3.1.1]
          exact Prod.ext rfl (by rw [hray.1]; dsimp [lam]; ring)

  have hInj_eW : Set.InjOn e_W C_bic := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hp_eq : srbPiBic Ψ_star x₁ = srbPiBic Ψ_star x₂ := by
      calc srbPiBic Ψ_star x₁ = inv_Ebic (E_bic (srbPiBic Ψ_star x₁)) :=
            (hLeft_inv_Ebic _ (hMaps_piBic hx₁)).symm
        _ = inv_Ebic (E_bic (srbPiBic Ψ_star x₂)) := by dsimp [e_W] at hEq; rw [hEq]
        _ = srbPiBic Ψ_star x₂ := hLeft_inv_Ebic _ (hMaps_piBic hx₂)
    calc x₁ = srbPiBicInv Ψ_star_inv (srbPiBic Ψ_star x₁).1 (srbPiBic Ψ_star x₁).2 :=
          (hPiBic_left x₁ hx₁).1.symm
      _ = srbPiBicInv Ψ_star_inv (srbPiBic Ψ_star x₂).1 (srbPiBic Ψ_star x₂).2 := by rw [hp_eq]
      _ = x₂ := (hPiBic_left x₂ hx₂).1

  
  let f_X : R3 → ℝ := fun y =>
    max (9 - 8 * srbRhoHatPlus B₀ B₁ B₂ ((8 * max (srbCubeNorm y) (1 / 8))⁻¹ • y))
      (128 * srbCubeNorm y - 15)
  let f_Δ : R3 → ℝ := fun q =>
    max (9 - 8 * srbRhoHatIn (srbFlip b_flip (wtBary3 + (4 * max (wtTetGauge q) (3 / 16))⁻¹ • (q - wtBary3))))
      (17 - 64 * wtTetGauge q)

  have hCont_fX : Continuous f_X := by
    have hDen_ne : ∀ y : R3, 8 * max (srbCubeNorm y) (1 / 8) ≠ 0 := by
      intro y; have h := le_max_right (srbCubeNorm y) (1 / 8); linarith
    have hC_inv : Continuous (fun y : R3 => (8 * max (srbCubeNorm y) (1 / 8))⁻¹) :=
      (continuous_const.mul (hCont_cubeNorm.max continuous_const)).inv₀ hDen_ne
    exact (continuous_const.sub (continuous_const.mul
      (hCont_rhoHatPlus.comp (hC_inv.smul continuous_id)))).max
      ((continuous_const.mul hCont_cubeNorm).sub continuous_const)

  have hCont_fΔ : Continuous f_Δ := by
    have hDen_ne : ∀ q : R3, 4 * max (wtTetGauge q) (3 / 16) ≠ 0 := by
      intro q; have h := le_max_right (wtTetGauge q) (3 / 16); linarith
    have hC_inv : Continuous (fun q : R3 => (4 * max (wtTetGauge q) (3 / 16))⁻¹) :=
      (continuous_const.mul (hCont_tetGauge.max continuous_const)).inv₀ hDen_ne
    exact (continuous_const.sub (continuous_const.mul
      (hCont_rhoHatIn.comp (hCont_flip.comp
        (continuous_const.add (hC_inv.smul (continuous_id.sub continuous_const))))))).max
      (continuous_const.sub (continuous_const.mul hCont_tetGauge))

  let C_out_532 : Set R3 := closedCube3 (5 / 32) \ openCube3 (1 / 8)
  let K_T1 : Set Torus3 := (Set.univ : Set Torus3) \ (torus3Proj '' openCube3 (5 / 32))
  let K_T2 : Set Torus3 := torus3Proj '' {y ∈ C_out_532 | 3 / 2 ≤ f_X y}
  let K_out_X : Set (Fin W₁₁.n → ℝ) := g_skel_inv '' (K_T1 ∪ K_T2)

  let Z₁ : Set ((Fin M₃.n → ℝ) × ℝ) :=
    {p ∈ M₃_ext \ srbExtTube Φ_wide '' {w ∈ srbDExtWide | srbRhoTri (w 0) (w 1) < 9 / 8} |
      -(15 / 16 : ℝ) ≤ p.2}
  let Z₂ : Set ((Fin M₃.n → ℝ) × ℝ) :=
    srbExtTube Φ_wide '' {w ∈ srbDExtWide | srbRhoTri (w 0) (w 1) ≤ 9 / 8 ∧
      (srbInvS (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2) ≤ 1 / 2 ∨
       3 / 2 ≤ srbInvS (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2))}
  let K_out_M : Set (Fin W₁₁.n → ℝ) := ι₃_m '' (H_col '' (Z₁ ∪ Z₂))

  let K_Δ_set : Set R3 :=
    wtClosedHomTet (3 / 16) ∪ {q ∈ wtClosedHomTet (1 / 4) \ wtOpenHomTet (3 / 16) | 3 / 2 ≤ f_Δ q}
  let K_out_Δ : Set (Fin W₁₁.n → ℝ) := zhStdTetEmbed W₁₁.n t₀ '' K_Δ_set

  have hComp_KoutX : IsCompact K_out_X := by
    have hPext_eq : P_ext = g_skel '' X_skel := by
      ext q; constructor
      · intro hq; exact ⟨g_skel_inv q, hMaps_gskel_inv hq, hRight_gskel q hq⟩
      · rintro ⟨w, hw, rfl⟩; exact hMaps_gskel hw
    have hComp_Pext : IsCompact P_ext := by
      rw [hPext_eq]; exact hComp_Xskel.image_of_continuousOn hCont_gskel
    have hKT1_sub : K_T1 ⊆ P_ext := by
      rintro q ⟨_, hnq⟩
      refine ⟨Set.mem_univ _, ?_⟩
      rintro ⟨y, hy, hyeq⟩
      exact hnq ⟨y, fun i => lt_trans (hy i) (by norm_num), hyeq⟩
    have hComp_KT1 : IsCompact K_T1 := IsCompact.of_isClosed_subset hComp_Pext hClosed_Pext532 hKT1_sub
    have hComp_Cout532 : IsCompact C_out_532 := (hCompactCube (5 / 32)).diff (hOpenCube (1 / 8))
    have hClosed_Cout532 : IsClosed C_out_532 := (hClosedCube (5 / 32)).sdiff (hOpenCube (1 / 8))
    have hComp_sub532 : IsCompact {y ∈ C_out_532 | 3 / 2 ≤ f_X y} :=
      IsCompact.of_isClosed_subset hComp_Cout532
        (hClosed_Cout532.inter (isClosed_le continuous_const hCont_fX)) (fun _ hy => hy.1)
    have hComp_KT2 : IsCompact K_T2 := hComp_sub532.image hCont_proj
    have hKT2_sub : K_T2 ⊆ P_ext := by
      rintro _ ⟨y, ⟨hy, _⟩, rfl⟩; exact hCout_proj_Pext y hy
    exact (hComp_KT1.union hComp_KT2).image_of_continuousOn
      (hCont_gskel_inv.mono (Set.union_subset hKT1_sub hKT2_sub))

  have hComp_Dext : IsCompact srbDExtWide := by
    have hClosed_ext : IsClosed srbDExtWide := by
      have hEq : srbDExtWide =
          {w : R3 | -(1 / 12 : ℝ) ≤ w 0} ∩ {w : R3 | -(1 / 12 : ℝ) ≤ w 1} ∩
          {w : R3 | w 0 + w 1 ≤ 13 / 12} ∩ {w : R3 | 0 ≤ w 2} ∩ {w : R3 | w 2 ≤ 3} := by
        ext w; simp [srbDExtWide, and_assoc]
      rw [hEq]
      exact ((((isClosed_le continuous_const (hCont_coord 0)).inter
        (isClosed_le continuous_const (hCont_coord 1))).inter
        (isClosed_le ((hCont_coord 0).add (hCont_coord 1)) continuous_const)).inter
        (isClosed_le continuous_const (hCont_coord 2))).inter
        (isClosed_le (hCont_coord 2) continuous_const)
    refine IsCompact.of_isClosed_subset (hCompactCube 3) hClosed_ext ?_
    intro w ⟨h0, h1, h01, h2a, h2b⟩ i
    fin_cases i
    · change |w 0| ≤ 3; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · change |w 1| ≤ 3; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · change |w 2| ≤ 3; rw [abs_le]; exact ⟨by linarith, by linarith⟩

  have hComp_KoutM : IsCompact K_out_M := by
    have hComp_base1 := hComp_extDiff (9 / 8) (by norm_num)
    have hComp_Z1 : IsCompact Z₁ :=
      IsCompact.of_isClosed_subset hComp_base1
        (hComp_base1.isClosed.inter (isClosed_le continuous_const continuous_snd))
        (fun _ hp => hp.1)
    have hCont_wInvS : Continuous (fun w : R3 => srbInvS (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2)) :=
      hCont_invS.comp (hCont_wRho.prodMk ((hCont_coord 2).sub continuous_const))
    let D_Z2 : Set R3 := {w ∈ srbDExtWide | srbRhoTri (w 0) (w 1) ≤ 9 / 8 ∧
      (srbInvS (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2) ≤ 1 / 2 ∨
       3 / 2 ≤ srbInvS (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2))}
    have hClosed_DZ2 : IsClosed D_Z2 :=
      hComp_Dext.isClosed.inter ((isClosed_le hCont_wRho continuous_const).inter
        ((isClosed_le hCont_wInvS continuous_const).union (isClosed_le continuous_const hCont_wInvS)))
    have hComp_DZ2 : IsCompact D_Z2 :=
      IsCompact.of_isClosed_subset hComp_Dext hClosed_DZ2 (fun _ hw => hw.1)
    have hComp_Z2 : IsCompact Z₂ :=
      hComp_DZ2.image_of_continuousOn (hCont_extTube.mono (fun _ hw => hw.1))
    have hSub_ext : Z₁ ∪ Z₂ ⊆ M₃_ext := by
      rintro p (hp1 | ⟨w, hw, rfl⟩)
      · exact hp1.1.1
      · exact hMaps_extTube hw.1
    exact ((hComp_Z1.union hComp_Z2).image_of_continuousOn (hCont_Hcol.mono hSub_ext)).image hCont_ι3

  have hComp_KoutΔ : IsCompact K_out_Δ := by
    have h14 : (0 : ℝ) < 1 / 4 := by norm_num
    have h316 : (0 : ℝ) < 3 / 16 := by norm_num
    have hClosed_14 : IsClosed (wtClosedHomTet (1 / 4)) := by
      have hEq : wtClosedHomTet (1 / 4) = {q : R3 | wtTetGauge q ≤ 1 / 4} := by
        ext q; exact (hTet_iff_gauge (1 / 4) h14 q).1
      rw [hEq]; exact isClosed_le hCont_tetGauge continuous_const
    have hComp_14 : IsCompact (wtClosedHomTet (1 / 4)) := by
      refine IsCompact.of_isClosed_subset (hCompactCube 1) hClosed_14 ?_
      rintro q ⟨v, ⟨hv0, hv1, hv2, hvsum⟩, rfl⟩ i
      fin_cases i
      · change |(1 - 1 / 4 : ℝ) * (1 / 4) + (1 / 4) * v 0| ≤ 1
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      · change |(1 - 1 / 4 : ℝ) * (1 / 4) + (1 / 4) * v 1| ≤ 1
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      · change |(1 - 1 / 4 : ℝ) * (1 / 4) + (1 / 4) * v 2| ≤ 1
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hClosed_316 : IsClosed (wtClosedHomTet (3 / 16)) := by
      have hEq : wtClosedHomTet (3 / 16) = {q : R3 | wtTetGauge q ≤ 3 / 16} := by
        ext q; exact (hTet_iff_gauge (3 / 16) h316 q).1
      rw [hEq]; exact isClosed_le hCont_tetGauge continuous_const
    have hSub_316 : wtClosedHomTet (3 / 16) ⊆ wtClosedHomTet (1 / 4) := by
      intro q hq
      exact (hTet_iff_gauge (1 / 4) h14 q).1.mpr
        (le_trans ((hTet_iff_gauge (3 / 16) h316 q).1.mp hq) (by norm_num))
    have hOpen_316 : IsOpen (wtOpenHomTet (3 / 16)) := by
      have hEq : wtOpenHomTet (3 / 16) = {q : R3 | wtTetGauge q < 3 / 16} := by
        ext q; exact (hTet_iff_gauge (3 / 16) h316 q).2.1
      rw [hEq]; exact isOpen_lt hCont_tetGauge continuous_const
    have hClosed_shell : IsClosed {q ∈ wtClosedHomTet (1 / 4) \ wtOpenHomTet (3 / 16) | 3 / 2 ≤ f_Δ q} :=
      (hClosed_14.sdiff hOpen_316).inter (isClosed_le continuous_const hCont_fΔ)
    have hComp_KΔ : IsCompact K_Δ_set :=
      (IsCompact.of_isClosed_subset hComp_14 hClosed_316 hSub_316).union
        (IsCompact.of_isClosed_subset hComp_14 hClosed_shell (fun _ hq => hq.1.1))
    exact hComp_KΔ.image hCont_tetEmbed

  have hInvS_out_eq : ∀ ρ σ : ℝ, σ < -(3 / 2 : ℝ) →
      srbInvS ρ σ = max (9 - 8 * ρ) (1 - 8 * (σ + 3 / 2)) := by
    intro ρ σ hσ
    have h1 : |σ| = -σ := abs_of_neg (by linarith)
    have h2 : 0 ≤ max (9 / 8 - ρ) (|σ| - 11 / 8) :=
      le_trans (by rw [h1]; linarith) (le_max_right _ _)
    dsimp [srbInvS]
    rw [max_eq_right h2, mul_max_of_nonneg _ _ (by norm_num), h1]
    congr 1 <;> ring

  have hInvS_in_eq : ∀ ρ σ : ℝ, (3 / 2 : ℝ) < σ →
      srbInvS ρ σ = max (9 - 8 * ρ) (1 + 8 * (σ - 3 / 2)) := by
    intro ρ σ hσ
    have h1 : |σ| = σ := abs_of_pos (by linarith)
    have h2 : 0 ≤ max (9 / 8 - ρ) (|σ| - 11 / 8) :=
      le_trans (by rw [h1]; linarith) (le_max_right _ _)
    dsimp [srbInvS]
    rw [max_eq_right h2, mul_max_of_nonneg _ _ (by norm_num), h1]
    congr 1 <;> ring

  let K_out_all : Set (Fin W₁₁.n → ℝ) := K_out_X ∪ K_out_M ∪ K_out_Δ
  have hClosed_Kout : IsClosed K_out_all :=
    ((hComp_KoutX.union hComp_KoutM).union hComp_KoutΔ).isClosed

  have hDisj_Obic_Kout : Disjoint (e_W '' O_bic) K_out_all := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx_obic, rfl⟩ hmem_K
    have hx_bic : x ∈ C_bic :=
      ⟨fun i => le_of_lt (hx_obic.1 i), fun hop => hx_obic.2 (fun i => le_of_lt (hop i))⟩
    let p := srbPiBic Ψ_star x
    have hp_ebic : p ∈ D_ebic := hMaps_piBic hx_bic
    have hs_oo : p.2 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := ((hPiBic_left x hx_bic).2.1).mp hx_obic
    have hinv_eq : inv_Ebic (e_W x) = p := hLeft_inv_Ebic p hp_ebic
    have hinv_snd : (inv_Ebic (e_W x)).2 = p.2 := congrArg Prod.snd hinv_eq
    rcases hmem_K with (hKX | hKM) | hKΔ
    · rcases hKX with ⟨q, hKT1 | ⟨y, ⟨hy_cout, hfX_ge⟩, rfl⟩, hq_eq⟩
      · have hw_Odom : e_W x ∈ O_dom := hMaps_eW hx_bic
        rcases hw_Odom with hwB3 | ⟨y', ⟨hy'_op, hy'_nop⟩, hy'_eq⟩
        · have hq_Pext : q ∈ P_ext :=
            ⟨Set.mem_univ _, by
              rintro ⟨y', hy', hyeq⟩
              exact hKT1.2 ⟨y', fun i => lt_trans (hy' i) (by norm_num), hyeq⟩⟩
          have hwX : e_W x ∈ X_skel := hq_eq ▸ hMaps_gskel_inv hq_Pext
          have hw_S3 : e_W x ∈ ι₃_m '' S_bdry₃ := by rw [← hInter_XB3]; exact ⟨hwX, hwB3⟩
          have hq_S3 : q ∈ torus3Proj '' (closedCube3 (1 / 8) \ openCube3 (1 / 8)) := by
            rw [← hImg_S3, ← hRight_gskel q hq_Pext, hq_eq]
            exact Set.mem_image_of_mem _ hw_S3
          obtain ⟨y', hy'_bdry, rfl⟩ := hq_S3
          exact hKT1.2 ⟨y', fun i => lt_of_le_of_lt (hy'_bdry.1 i) (by norm_num), rfl⟩
        · dsimp only [Function.comp_apply] at hy'_eq
          have hy'_cout : y' ∈ C_out_532 := ⟨fun i => le_of_lt (hy'_op i), hy'_nop⟩
          have hq_Pext : q ∈ P_ext :=
            ⟨Set.mem_univ _, by
              rintro ⟨z, hz, hzeq⟩
              exact hKT1.2 ⟨z, fun i => lt_trans (hz i) (by norm_num), hzeq⟩⟩
          have hproj_eq : q = torus3Proj y' := by
            rw [← hRight_gskel q hq_Pext, hq_eq, ← hy'_eq,
              hRight_gskel _ (hCout_proj_Pext y' hy'_cout)]
          exact hKT1.2 ⟨y', hy'_op, hproj_eq.symm⟩
      · have hy_ge18 : 1 / 8 ≤ srbCubeNorm y :=
          not_lt.mp (((hCube_iff_norm (1 / 8) y).2).not.mp hy_cout.2)
        have hmax_y : max (srbCubeNorm y) (1 / 8) = srbCubeNorm y := max_eq_left hy_ge18
        dsimp [f_X] at hfX_ge; rw [hmax_y] at hfX_ge
        by_cases hy_eq18 : srbCubeNorm y = 1 / 8
        · have hy_bdry : y ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) :=
            ⟨(hCube_iff_norm (1 / 8) y).1.mpr (le_of_eq hy_eq18), hy_cout.2⟩
          have h1 : (8 * srbCubeNorm y)⁻¹ • y = y := by
            have hc : ((8 : ℝ) * (1 / 8))⁻¹ = 1 := by norm_num
            rw [hy_eq18, hc, one_smul]
          rw [h1, hy_eq18] at hfX_ge
          have hrh_le : srbRhoHatPlus B₀ B₁ B₂ y ≤ 15 / 16 := by
            rcases le_max_iff.mp hfX_ge with hge | hge <;> linarith
          obtain ⟨_, hrho_le54, hbeta_y⟩ :=
            ((hCubeBdry18_props y hy_bdry).2.2).mp (le_trans hrh_le (by norm_num))
          let u := srbUPlus B₀ B₁ B₂ y
          have hrh_eq : srbRhoTri u.1 u.2 = srbRhoHatPlus B₀ B₁ B₂ y := by
            have h := (hBeta_wide_props u.1 u.2 hrho_le54).2.2.2.2.2.2.2.2.2.1
            rw [hbeta_y] at h; exact h.symm
          let w0 := BraidClosure.mkR3 u.1 u.2 0
          obtain ⟨hu0, hu1, hu01⟩ := ((hRhoTri_iff u.1 u.2).2.2.1).mp hrho_le54
          have hw0_ext : w0 ∈ srbDExtWide := by
            simp only [srbDExtWide, w0, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
            exact ⟨hu0, hu1, hu01, le_rfl, by norm_num⟩
          have hext_w0 : srbExtTube Φ_wide w0 = (Φ_wide w0, -1) := by
            dsimp only [srbExtTube, w0]
            rw [hMk0, hMk1, hMk2, if_pos zero_le_one]
            norm_num
          have hbdry_w0 : Φ_wide w0 ∈ M₃.bdryCarrier :=
            (hBdry_Φwide w0 ⟨hu0, hu1, hu01, le_rfl, zero_le_one⟩).mpr (Or.inl rfl)
          have hw_eq_M : e_W x = ι₃_m (H_col (srbExtTube Φ_wide w0)) := by
            rw [← hq_eq, ← hbeta_y, ← hWide0_iota u.1 u.2 hrho_le54, hext_w0, hBdryFix_Hcol _ hbdry_w0]
          have hz_M : H_col (srbExtTube Φ_wide w0) ∈ M₃.carrier := hMaps_Hcol (hMaps_extTube hw0_ext)
          have hn1 : ¬ ∃ y' ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8),
              g_skel_inv (torus3Proj y') = e_W x := by
            rintro ⟨y', hy', hEq⟩
            exact (hOutStrict_not_B3 y' hy').2 (hEq ▸ hw_eq_M ▸ Or.inl (Set.mem_image_of_mem _ hz_M))
          have hn2 : ¬ ∃ q' ∈ wtOpenHomTet (1 / 4), zhStdTetEmbed W₁₁.n t₀ q' = e_W x := by
            rintro ⟨q', hq', hEq⟩
            exact Set.disjoint_left.mp hDisj_M3 (Set.mem_image_of_mem _ hz_M)
              (hw_eq_M ▸ hEq ▸ Set.mem_image_of_mem _ hq')
          have h3_ex : ∃ z' ∈ M₃.carrier, ι₃_m z' = e_W x := ⟨_, hz_M, hw_eq_M.symm⟩
          rw [hInvEbic_def, dif_neg hn1, dif_neg hn2, dif_pos h3_ex] at hinv_snd
          dsimp only at hinv_snd
          have hz_ch : Classical.choose h3_ex = H_col (srbExtTube Φ_wide w0) :=
            hInj_ι3 (Classical.choose_spec h3_ex).1 hz_M ((Classical.choose_spec h3_ex).2.trans hw_eq_M)
          have hpm : H_col_inv (Classical.choose h3_ex) = srbExtTube Φ_wide w0 := by
            rw [hz_ch]; exact hLeft_Hcol _ (hMaps_extTube hw0_ext)
          have hext_ex : ∃ w' ∈ srbDExtWide,
              srbExtTube Φ_wide w' = H_col_inv (Classical.choose h3_ex) := ⟨w0, hw0_ext, hpm.symm⟩
          rw [dif_pos hext_ex] at hinv_snd; dsimp only at hinv_snd
          have hw_ch : Classical.choose hext_ex = w0 :=
            hInj_extTube (Classical.choose_spec hext_ex).1 hw0_ext
              ((Classical.choose_spec hext_ex).2.trans hpm)
          rw [hw_ch] at hinv_snd
          change srbInvS (srbRhoTri u.1 u.2) (0 - 3 / 2) = p.2 at hinv_snd
          have hge_s : 3 / 2 ≤ srbInvS (srbRhoTri u.1 u.2) (0 - 3 / 2) := by
            dsimp [srbInvS]
            have hle1 : (3 / 16 : ℝ) ≤ 9 / 8 - srbRhoTri u.1 u.2 := by rw [hrh_eq]; linarith
            have hle2 : 9 / 8 - srbRhoTri u.1 u.2 ≤
                max 0 (max (9 / 8 - srbRhoTri u.1 u.2) (|(0 : ℝ) - 3 / 2| - 11 / 8)) :=
              le_trans (le_max_left _ _) (le_max_right _ _)
            linarith
          linarith [hs_oo.2]
        · have hy_gt18 : 1 / 8 < srbCubeNorm y := lt_of_le_of_ne hy_ge18 (Ne.symm hy_eq18)
          have hy_out : y ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8) := by
            refine ⟨(hCube_iff_norm (5 / 32) y).2.mpr ?_, ?_⟩
            · by_contra hge
              have h532 : srbCubeNorm y = 5 / 32 :=
                le_antisymm ((hCube_iff_norm (5 / 32) y).1.mp hy_cout.1) (not_lt.mp hge)
              have hex_s : ∃ y' ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8),
                  g_skel_inv (torus3Proj y') = e_W x := by
                have hw_O := hMaps_eW hx_bic
                rcases hw_O with hwB3 | ⟨y', ⟨hy'_op, hy'_nop⟩, hy'_eq⟩
                · exfalso
                  have hwX : e_W x ∈ X_skel := hq_eq ▸ hMaps_gskel_inv (hCout_proj_Pext y hy_cout)
                  have hw_S3 : e_W x ∈ ι₃_m '' S_bdry₃ := by rw [← hInter_XB3]; exact ⟨hwX, hwB3⟩
                  have hp_S3 : torus3Proj y ∈ torus3Proj '' (closedCube3 (1 / 8) \ openCube3 (1 / 8)) := by
                    rw [← hImg_S3, ← hRight_gskel _ (hCout_proj_Pext y hy_cout), hq_eq]
                    exact Set.mem_image_of_mem _ hw_S3
                  obtain ⟨y'', hy''_b, hy''_eq⟩ := hp_S3
                  have heq := hInj_proj_532 (fun i => le_trans (hy''_b.1 i) (by norm_num))
                    hy_cout.1 hy''_eq
                  have hn := (hCubeBdry18_props y'' hy''_b).1
                  rw [heq, h532] at hn; norm_num at hn
                · dsimp only [Function.comp_apply] at hy'_eq
                  refine ⟨y', ⟨hy'_op, fun hcl => ?_⟩, hy'_eq⟩
                  have hy'_cout : y' ∈ C_out_532 := ⟨fun i => le_of_lt (hy'_op i), hy'_nop⟩
                  have hp_eq : torus3Proj y' = torus3Proj y := by
                    rw [← hRight_gskel _ (hCout_proj_Pext y' hy'_cout), hy'_eq, ← hq_eq,
                      hRight_gskel _ (hCout_proj_Pext y hy_cout)]
                  have heq := hInj_proj_532 hy'_cout.1 hy_cout.1 hp_eq
                  have hlt532 : srbCubeNorm y' < 5 / 32 := (hCube_iff_norm (5 / 32) y').2.mp hy'_op
                  rw [heq, h532] at hlt532; linarith
              obtain ⟨y', hy'_out, hy'_eq⟩ := hex_s
              have hy'_cout : y' ∈ C_out_532 :=
                ⟨fun i => le_of_lt (hy'_out.1 i), fun hop => hy'_out.2 (fun i => le_of_lt (hop i))⟩
              have hp_eq : torus3Proj y' = torus3Proj y := by
                rw [← hRight_gskel _ (hCout_proj_Pext y' hy'_cout), hy'_eq, ← hq_eq,
                  hRight_gskel _ (hCout_proj_Pext y hy_cout)]
              have heq := hInj_proj_532 hy'_cout.1 hy_cout.1 hp_eq
              have hlt532 : srbCubeNorm y' < 5 / 32 := (hCube_iff_norm (5 / 32) y').2.mp hy'_out.1
              rw [heq, h532] at hlt532; linarith
            · rw [(hCube_iff_norm (1 / 8) y).1, not_le]; exact hy_gt18
          have h1_ex : ∃ y' ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8),
              g_skel_inv (torus3Proj y') = e_W x := ⟨y, hy_out, hq_eq⟩
          rw [hInvEbic_def, dif_pos h1_ex] at hinv_snd; dsimp only at hinv_snd
          have hy_ch : Classical.choose h1_ex = y :=
            hUniq_out _ (Classical.choose_spec h1_ex).1 y hy_out
              ((Classical.choose_spec h1_ex).2.trans hq_eq.symm)
          rw [hy_ch] at hinv_snd
          let y_proj := (8 * srbCubeNorm y)⁻¹ • y
          change 3 / 2 ≤ max (9 - 8 * srbRhoHatPlus B₀ B₁ B₂ y_proj) (128 * srbCubeNorm y - 15) at hfX_ge
          have hy_proj_bdry : y_proj ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) := by
            have hnorm_p : srbCubeNorm y_proj = 1 / 8 := by
              dsimp [y_proj]
              rw [hCubeNorm_smul _ (inv_nonneg.mpr (by linarith)) y]
              have hne : srbCubeNorm y ≠ 0 := by linarith
              field_simp [hne]
            exact ⟨(hCube_iff_norm (1 / 8) y_proj).1.mpr (le_of_eq hnorm_p),
              by rw [(hCube_iff_norm (1 / 8) y_proj).2, hnorm_p]; norm_num⟩
          by_cases hrh : srbRhoHatPlus B₀ B₁ B₂ y_proj ≤ 5 / 4
          · have hrh' : srbRhoHatPlus B₀ B₁ B₂ ((8 * srbCubeNorm y)⁻¹ • y) ≤ 5 / 4 := hrh
            rw [if_pos hrh'] at hinv_snd; dsimp only at hinv_snd
            obtain ⟨_, hrho_le54, hbeta_y⟩ := ((hCubeBdry18_props y_proj hy_proj_bdry).2.2).mp hrh
            let u := srbUPlus B₀ B₁ B₂ y_proj
            have hrh_eq : srbRhoTri u.1 u.2 = srbRhoHatPlus B₀ B₁ B₂ y_proj := by
              have h := (hBeta_wide_props u.1 u.2 hrho_le54).2.2.2.2.2.2.2.2.2.1
              rw [hbeta_y] at h; exact h.symm
            change srbInvS (srbRhoTri u.1 u.2) (2 * (1 - 8 * srbCubeNorm y) - 3 / 2) = p.2 at hinv_snd
            rw [hInvS_out_eq _ _ (by linarith), hrh_eq] at hinv_snd
            have h2 : 1 - 8 * (2 * (1 - 8 * srbCubeNorm y) - 3 / 2 + 3 / 2) = 128 * srbCubeNorm y - 15 := by ring
            rw [h2] at hinv_snd; rw [hinv_snd] at hfX_ge; linarith [hs_oo.2]
          · have hrh' : ¬ srbRhoHatPlus B₀ B₁ B₂ ((8 * srbCubeNorm y)⁻¹ • y) ≤ 5 / 4 := hrh
            rw [if_neg hrh'] at hinv_snd; dsimp only at hinv_snd
            have hle1 : 9 - 8 * srbRhoHatPlus B₀ B₁ B₂ y_proj ≤ 128 * srbCubeNorm y - 15 := by linarith
            rw [max_eq_right hle1] at hfX_ge
            linarith [hs_oo.2]
    · obtain ⟨z_m, ⟨p_m, hp_Z, rfl⟩, hz_eq⟩ := hKM
      have hpm_ext : p_m ∈ M₃_ext := by
        rcases hp_Z with hp1 | ⟨w, hw, rfl⟩
        · exact hp1.1.1
        · exact hMaps_extTube hw.1
      have hz_M : H_col p_m ∈ M₃.carrier := hMaps_Hcol hpm_ext
      have hn1 : ¬ ∃ y' ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8),
          g_skel_inv (torus3Proj y') = e_W x := by
        rintro ⟨y', hy', hEq⟩
        exact (hOutStrict_not_B3 y' hy').2 (hEq ▸ hz_eq ▸ Or.inl (Set.mem_image_of_mem _ hz_M))
      have hn2 : ¬ ∃ q' ∈ wtOpenHomTet (1 / 4), zhStdTetEmbed W₁₁.n t₀ q' = e_W x := by
        rintro ⟨q', hq', hEq⟩
        exact Set.disjoint_left.mp hDisj_M3 (Set.mem_image_of_mem _ hz_M)
          (hz_eq ▸ hEq ▸ Set.mem_image_of_mem _ hq')
      have h3_ex : ∃ z' ∈ M₃.carrier, ι₃_m z' = e_W x := ⟨H_col p_m, hz_M, hz_eq⟩
      rw [hInvEbic_def, dif_neg hn1, dif_neg hn2, dif_pos h3_ex] at hinv_snd
      dsimp only at hinv_snd
      have hz_ch : Classical.choose h3_ex = H_col p_m :=
        hInj_ι3 (Classical.choose_spec h3_ex).1 hz_M
          ((Classical.choose_spec h3_ex).2.trans hz_eq.symm)
      have hpm_eq : H_col_inv (Classical.choose h3_ex) = p_m := by
        rw [hz_ch]; exact hLeft_Hcol p_m hpm_ext
      rcases hp_Z with ⟨⟨_, hn_lt98⟩, hsnd_ge⟩ | ⟨w, ⟨hw_ext, hrho_le98, hs_out⟩, rfl⟩
      · by_cases hext_ex : ∃ w' ∈ srbDExtWide,
            srbExtTube Φ_wide w' = H_col_inv (Classical.choose h3_ex)
        · rw [dif_pos hext_ex] at hinv_snd; dsimp only at hinv_snd
          let w' := Classical.choose hext_ex
          have hw'_ext : w' ∈ srbDExtWide := (Classical.choose_spec hext_ex).1
          have hw'_eq : srbExtTube Φ_wide w' = p_m :=
            (Classical.choose_spec hext_ex).2.trans hpm_eq
          have hrho_ge98 : 9 / 8 ≤ srbRhoTri (w' 0) (w' 1) :=
            not_lt.mp (fun hlt => hn_lt98 ⟨w', ⟨hw'_ext, hlt⟩, hw'_eq⟩)
          have hrho_le54 : srbRhoTri (w' 0) (w' 1) ≤ 5 / 4 :=
            ((hRhoTri_iff _ _).2.2.1).mpr ⟨hw'_ext.1, hw'_ext.2.1, hw'_ext.2.2.1⟩
          change srbInvS (srbRhoTri (w' 0) (w' 1)) (w' 2 - 3 / 2) = p.2 at hinv_snd
          have hiff := hInvS_98_iff (srbRhoTri (w' 0) (w' 1)) (w' 2 - 3 / 2) hrho_le54
            (by linarith [hw'_ext.2.2.2.1]) (by linarith [hw'_ext.2.2.2.2]) hrho_ge98
          rw [hinv_snd] at hiff
          rcases hiff.mp hs_oo with hw2_lo | hw2_hi
          · have hle1 : w' 2 ≤ 1 := by linarith
            rw [← hw'_eq] at hsnd_ge; simp only [srbExtTube, hle1, ↓reduceIte] at hsnd_ge
            linarith
          · have hn1' : ¬ w' 2 ≤ 1 := by linarith
            have hn2' : ¬ w' 2 ≤ 2 := by linarith
            rw [← hw'_eq] at hsnd_ge; simp only [srbExtTube, hn1', hn2', ↓reduceIte] at hsnd_ge
            linarith
        · rw [dif_neg hext_ex, hpm_eq] at hinv_snd
          by_cases hS : p_m.1 ∈ S_bdry₃
          · rw [if_pos hS] at hinv_snd; dsimp only at hinv_snd
            linarith [hs_oo.1]
          · rw [if_neg hS] at hinv_snd; dsimp only at hinv_snd
            linarith [hs_oo.1]
      · have hext_ex : ∃ w' ∈ srbDExtWide,
            srbExtTube Φ_wide w' = H_col_inv (Classical.choose h3_ex) :=
          ⟨w, hw_ext, hpm_eq.symm⟩
        rw [dif_pos hext_ex] at hinv_snd; dsimp only at hinv_snd
        have hw_ch : Classical.choose hext_ex = w :=
          hInj_extTube (Classical.choose_spec hext_ex).1 hw_ext
            ((Classical.choose_spec hext_ex).2.trans hpm_eq)
        rw [hw_ch] at hinv_snd
        change srbInvS (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2) = p.2 at hinv_snd
        rcases hs_out with hle | hge <;> linarith [hs_oo.1, hs_oo.2]
    · obtain ⟨q, hq_K, hq_eq⟩ := hKΔ
      have h14 : (0 : ℝ) < 1 / 4 := by norm_num
      have h316 : (0 : ℝ) < 3 / 16 := by norm_num
      rcases hq_K with hq_316 | ⟨⟨hq_14, hnq_316⟩, hfΔ_ge⟩
      · have hg_le : wtTetGauge q ≤ 3 / 16 := ((hTet_iff_gauge (3 / 16) h316 q).1).mp hq_316
        have hq_open : q ∈ wtOpenHomTet (1 / 4) :=
          ((hTet_iff_gauge (1 / 4) h14 q).2.1).mpr (lt_of_le_of_lt hg_le (by norm_num))
        have hq_cl : q ∈ wtClosedHomTet (1 / 4) :=
          ((hTet_iff_gauge (1 / 4) h14 q).1).mpr (by linarith)
        have hn1 : ¬ ∃ y' ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8),
            g_skel_inv (torus3Proj y') = e_W x := by
          rintro ⟨y', hy', hEq⟩
          exact (hOutStrict_not_B3 y' hy').2
            (hEq ▸ hq_eq ▸ Or.inr (Set.mem_image_of_mem _ hq_cl))
        have h2_ex : ∃ q' ∈ wtOpenHomTet (1 / 4), zhStdTetEmbed W₁₁.n t₀ q' = e_W x :=
          ⟨q, hq_open, hq_eq⟩
        rw [hInvEbic_def, dif_neg hn1, dif_pos h2_ex] at hinv_snd; dsimp only at hinv_snd
        have hq_ch : Classical.choose h2_ex = q :=
          hInj_tetEmbed ((Classical.choose_spec h2_ex).2.trans hq_eq.symm)
        rw [hq_ch] at hinv_snd
        by_cases hrh : srbRhoHatIn (srbFlip b_flip (wtBary3 + (4 * wtTetGauge q)⁻¹ • (q - wtBary3))) ≤ 5 / 4
        · rw [if_pos hrh] at hinv_snd; dsimp only at hinv_snd
          let u := srbUIn (srbFlip b_flip (wtBary3 + (4 * wtTetGauge q)⁻¹ • (q - wtBary3)))
          change srbInvS (srbRhoTri u.1 u.2)
            (3 + 2 * (1 - 4 * wtTetGauge q) - 3 / 2) = p.2 at hinv_snd
          rw [hInvS_in_eq _ _ (by linarith)] at hinv_snd
          have hle_max : 1 + 8 * (3 + 2 * (1 - 4 * wtTetGauge q) - 3 / 2 - 3 / 2) ≤ p.2 := by
            rw [← hinv_snd]; exact le_max_right _ _
          linarith [hs_oo.2]
        · rw [if_neg hrh] at hinv_snd; dsimp only at hinv_snd
          linarith [hs_oo.2]
      · have hg_ge316 : 3 / 16 ≤ wtTetGauge q :=
          not_lt.mp (((hTet_iff_gauge (3 / 16) h316 q).2.1).not.mp hnq_316)
        have hg_le14 : wtTetGauge q ≤ 1 / 4 := ((hTet_iff_gauge (1 / 4) h14 q).1).mp hq_14
        have hmax_q : max (wtTetGauge q) (3 / 16) = wtTetGauge q := max_eq_left hg_ge316
        dsimp [f_Δ] at hfΔ_ge; rw [hmax_q] at hfΔ_ge
        by_cases hg_eq14 : wtTetGauge q = 1 / 4
        · have hq_bdry : q ∈ wtBdryHomTet (1 / 4) :=
            ((hTet_iff_gauge (1 / 4) h14 q).2.2).mpr hg_eq14
          have h1 : wtBary3 + (4 * wtTetGauge q)⁻¹ • (q - wtBary3) = q := by
            have hc : ((4 : ℝ) * (1 / 4))⁻¹ = 1 := by norm_num
            rw [hg_eq14, hc, one_smul, add_sub_cancel]
          rw [h1, hg_eq14] at hfΔ_ge
          let q_un := srbFlip b_flip q
          have hqun_bdry : q_un ∈ wtBdryHomTet (1 / 4) := hFlip_bdry14 q hq_bdry
          have hrh_le : srbRhoHatIn q_un ≤ 15 / 16 := by
            rcases le_max_iff.mp hfΔ_ge with hge | hge <;> linarith
          obtain ⟨_, hrho_le54, hbeta_q⟩ :=
            ((hTetBdry14_props q_un hqun_bdry).2).mp (le_trans hrh_le (by norm_num))
          let u := srbUIn q_un
          have hrh_eq : srbRhoTri u.1 u.2 = srbRhoHatIn q_un := by
            have h := (hBeta_wide_props u.1 u.2 hrho_le54).2.2.2.2.2.2.2.2.2.2.2
            rw [hbeta_q] at h; exact h.symm
          let w3 := BraidClosure.mkR3 u.1 u.2 3
          obtain ⟨hu0, hu1, hu01⟩ := ((hRhoTri_iff u.1 u.2).2.2.1).mp hrho_le54
          have hw3_ext : w3 ∈ srbDExtWide := by
            simp only [srbDExtWide, w3, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
            exact ⟨hu0, hu1, hu01, by norm_num, le_rfl⟩
          have hext_w3 : srbExtTube Φ_wide w3 = (Φ_wide (BraidClosure.mkR3 u.1 u.2 1), -1) := by
            dsimp only [srbExtTube, w3]
            rw [hMk0, hMk1, hMk2]
            norm_num
          have hbdry_w1 : Φ_wide (BraidClosure.mkR3 u.1 u.2 1) ∈ M₃.bdryCarrier :=
            (hBdry_Φwide _ ⟨hu0, hu1, hu01, zero_le_one, le_rfl⟩).mpr (Or.inr rfl)
          have hq_flip : srbFlip b_flip (srbBetaIn u.1 u.2) = q := by
            rw [hbeta_q]; exact hFlip_inv q
          have hw_eq_M : e_W x = ι₃_m (H_col (srbExtTube Φ_wide w3)) := by
            rw [← hq_eq, ← hq_flip, ← hWide1_iota u.1 u.2 hrho_le54, hext_w3, hBdryFix_Hcol _ hbdry_w1]
          have hz_M : H_col (srbExtTube Φ_wide w3) ∈ M₃.carrier := hMaps_Hcol (hMaps_extTube hw3_ext)
          have hn1 : ¬ ∃ y' ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8),
              g_skel_inv (torus3Proj y') = e_W x := by
            rintro ⟨y', hy', hEq⟩
            exact (hOutStrict_not_B3 y' hy').2 (hEq ▸ hw_eq_M ▸ Or.inl (Set.mem_image_of_mem _ hz_M))
          have hn2 : ¬ ∃ q' ∈ wtOpenHomTet (1 / 4), zhStdTetEmbed W₁₁.n t₀ q' = e_W x := by
            rintro ⟨q', hq', hEq⟩
            exact Set.disjoint_left.mp hDisj_M3 (Set.mem_image_of_mem _ hz_M)
              (hw_eq_M ▸ hEq ▸ Set.mem_image_of_mem _ hq')
          have h3_ex : ∃ z' ∈ M₃.carrier, ι₃_m z' = e_W x := ⟨_, hz_M, hw_eq_M.symm⟩
          rw [hInvEbic_def, dif_neg hn1, dif_neg hn2, dif_pos h3_ex] at hinv_snd
          dsimp only at hinv_snd
          have hz_ch : Classical.choose h3_ex = H_col (srbExtTube Φ_wide w3) :=
            hInj_ι3 (Classical.choose_spec h3_ex).1 hz_M ((Classical.choose_spec h3_ex).2.trans hw_eq_M)
          have hpm : H_col_inv (Classical.choose h3_ex) = srbExtTube Φ_wide w3 := by
            rw [hz_ch]; exact hLeft_Hcol _ (hMaps_extTube hw3_ext)
          have hext_ex : ∃ w' ∈ srbDExtWide,
              srbExtTube Φ_wide w' = H_col_inv (Classical.choose h3_ex) := ⟨w3, hw3_ext, hpm.symm⟩
          rw [dif_pos hext_ex] at hinv_snd; dsimp only at hinv_snd
          have hw_ch : Classical.choose hext_ex = w3 :=
            hInj_extTube (Classical.choose_spec hext_ex).1 hw3_ext
              ((Classical.choose_spec hext_ex).2.trans hpm)
          rw [hw_ch] at hinv_snd
          change srbInvS (srbRhoTri u.1 u.2) (3 - 3 / 2) = p.2 at hinv_snd
          have hge_s : 3 / 2 ≤ srbInvS (srbRhoTri u.1 u.2) (3 - 3 / 2) := by
            dsimp [srbInvS]
            have hle1 : (3 / 16 : ℝ) ≤ 9 / 8 - srbRhoTri u.1 u.2 := by rw [hrh_eq]; linarith
            have hle2 : 9 / 8 - srbRhoTri u.1 u.2 ≤
                max 0 (max (9 / 8 - srbRhoTri u.1 u.2) (|(3 : ℝ) - 3 / 2| - 11 / 8)) :=
              le_trans (le_max_left _ _) (le_max_right _ _)
            linarith
          linarith [hs_oo.2]
        · have hg_lt14 : wtTetGauge q < 1 / 4 := lt_of_le_of_ne hg_le14 hg_eq14
          have hq_open : q ∈ wtOpenHomTet (1 / 4) :=
            ((hTet_iff_gauge (1 / 4) h14 q).2.1).mpr hg_lt14
          have hn1 : ¬ ∃ y' ∈ openCube3 (5 / 32) \ closedCube3 (1 / 8),
              g_skel_inv (torus3Proj y') = e_W x := by
            rintro ⟨y', hy', hEq⟩
            exact (hOutStrict_not_B3 y' hy').2 (hEq ▸ hq_eq ▸ Or.inr (Set.mem_image_of_mem _ hq_14))
          have h2_ex : ∃ q' ∈ wtOpenHomTet (1 / 4), zhStdTetEmbed W₁₁.n t₀ q' = e_W x :=
            ⟨q, hq_open, hq_eq⟩
          rw [hInvEbic_def, dif_neg hn1, dif_pos h2_ex] at hinv_snd; dsimp only at hinv_snd
          have hq_ch : Classical.choose h2_ex = q :=
            hInj_tetEmbed ((Classical.choose_spec h2_ex).2.trans hq_eq.symm)
          rw [hq_ch] at hinv_snd
          let q_proj := wtBary3 + (4 * wtTetGauge q)⁻¹ • (q - wtBary3)
          let q_un := srbFlip b_flip q_proj
          change 3 / 2 ≤ max (9 - 8 * srbRhoHatIn q_un) (17 - 64 * wtTetGauge q) at hfΔ_ge
          have hqun_bdry : q_un ∈ wtBdryHomTet (1 / 4) := by
            refine hFlip_bdry14 _ (((hTet_iff_gauge (1 / 4) h14 q_proj).2.2).mpr ?_)
            dsimp [q_proj]
            rw [hGauge_homog _ (inv_nonneg.mpr (by linarith)) q]
            have hne : wtTetGauge q ≠ 0 := by linarith
            field_simp [hne]
          by_cases hrh : srbRhoHatIn q_un ≤ 5 / 4
          · have hrh' : srbRhoHatIn (srbFlip b_flip (wtBary3 + (4 * wtTetGauge q)⁻¹ • (q - wtBary3))) ≤ 5 / 4 := hrh
            rw [if_pos hrh'] at hinv_snd; dsimp only at hinv_snd
            obtain ⟨_, hrho_le54, hbeta_q⟩ := ((hTetBdry14_props q_un hqun_bdry).2).mp hrh
            let u := srbUIn q_un
            have hrh_eq : srbRhoTri u.1 u.2 = srbRhoHatIn q_un := by
              have h := (hBeta_wide_props u.1 u.2 hrho_le54).2.2.2.2.2.2.2.2.2.2.2
              rw [hbeta_q] at h; exact h.symm
            change srbInvS (srbRhoTri u.1 u.2)
              (3 + 2 * (1 - 4 * wtTetGauge q) - 3 / 2) = p.2 at hinv_snd
            rw [hInvS_in_eq _ _ (by linarith), hrh_eq] at hinv_snd
            have h2 : 1 + 8 * (3 + 2 * (1 - 4 * wtTetGauge q) - 3 / 2 - 3 / 2) =
                17 - 64 * wtTetGauge q := by ring
            rw [h2] at hinv_snd; rw [hinv_snd] at hfΔ_ge; linarith [hs_oo.2]
          · have hrh' : ¬ srbRhoHatIn (srbFlip b_flip (wtBary3 + (4 * wtTetGauge q)⁻¹ • (q - wtBary3))) ≤ 5 / 4 := hrh
            rw [if_neg hrh'] at hinv_snd; dsimp only at hinv_snd
            have hle1 : 9 - 8 * srbRhoHatIn q_un ≤ 17 - 64 * wtTetGauge q := by linarith
            rw [max_eq_right hle1] at hfΔ_ge
            linarith [hs_oo.2]

  have hCover_M3 : ∀ z ∈ M₃.carrier, ι₃_m z ∉ K_out_M → ι₃_m z ∈ e_W '' O_bic := by
    intro z hz_M hn_KM
    let p_m := H_col_inv z
    have hpm_ext : p_m ∈ M₃_ext := hMaps_Hcol_inv hz_M
    have hz_eq : H_col p_m = z := hRight_Hcol z hz_M
    have hn_Z1 : p_m ∉ Z₁ := fun h => hn_KM ⟨z, ⟨p_m, Or.inl h, hz_eq⟩, rfl⟩
    have hn_Z2 : p_m ∉ Z₂ := fun h => hn_KM ⟨z, ⟨p_m, Or.inr h, hz_eq⟩, rfl⟩
    by_cases hlt98 : p_m ∈ srbExtTube Φ_wide '' {w ∈ srbDExtWide | srbRhoTri (w 0) (w 1) < 9 / 8}
    · obtain ⟨w, ⟨hw_ext, hrho_lt⟩, hw_eq⟩ := hlt98
      have hs_oo : srbInvS (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2) ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := by
        refine ⟨?_, ?_⟩
        · by_contra hle
          exact hn_Z2 ⟨w, ⟨hw_ext, le_of_lt hrho_lt, Or.inl (not_lt.mp hle)⟩, hw_eq⟩
        · by_contra hge
          exact hn_Z2 ⟨w, ⟨hw_ext, le_of_lt hrho_lt, Or.inr (not_lt.mp hge)⟩, hw_eq⟩
      have hrho_le54 : srbRhoTri (w 0) (w 1) ≤ 5 / 4 := le_trans (le_of_lt hrho_lt) (by norm_num)
      have hw_Wnear : w ∈ W_near := ⟨hrho_le54, le_of_lt hs_oo.1, le_of_lt hs_oo.2⟩
      let cs := srbInvClamp3 w
      have hcs_mem := hMaps_invClamp3 hw_Wnear
      let y₀ := J_near cs.1
      have hy₀_near : y₀ ∈ F_near := hMaps_Jnear hcs_mem.1
      have hy₀_surf : y₀ ∈ F_surf := by rw [hFsurf_union]; exact Or.inl (Or.inr hy₀_near)
      have hcs2_bic : cs.2 ∈ I_bic := ⟨le_of_lt hs_oo.1, le_of_lt hs_oo.2⟩
      let x := srbPiBicInv Ψ_star_inv y₀ cs.2
      obtain ⟨hx_bic, hpi_x⟩ := hPiBic_right y₀ hy₀_surf cs.2 hcs2_bic
      have hx_obic : x ∈ O_bic := ((hPiBic_left x hx_bic).2.1).mpr (by rw [hpi_x]; exact hs_oo)
      refine ⟨x, hx_obic, ?_⟩
      dsimp [e_W]; rw [hpi_x, hE_near y₀ cs.2 hy₀_near hcs2_bic]
      dsimp [E_near]
      rw [hLeft_Jnear cs.1 hcs_mem.1, hRight_clamp3 w hw_Wnear]
      have hw_mid : w ∈ D_xi_mid := hDxi_mid_eq_ext.symm ▸ hw_ext
      rw [hΞ_mid _ hw_mid]; dsimp [Ξ_mid]; rw [hw_eq, hz_eq]
    · have hsnd_lt : p_m.2 < -(15 / 16 : ℝ) :=
        not_le.mp (fun hge => hn_Z1 ⟨⟨hpm_ext, hlt98⟩, hge⟩)
      rcases hpm_ext with ⟨hb_bdry, hs_lo, _⟩ | ⟨_, hs0⟩
      · let s := 1 - 8 * (p_m.2 + 1)
        have hs_oo : s ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := ⟨by linarith, by linarith⟩
        have hs_bic : s ∈ I_bic := ⟨le_of_lt hs_oo.1, le_of_lt hs_oo.2⟩
        have hs_le1 : s ≤ 1 := by linarith
        have hs_back : -1 + (1 - s) / 8 = p_m.2 := by dsimp [s]; ring
        rw [hBdry_M3] at hb_bdry
        rcases hb_bdry with hb_S3 | hb_Bin3
        · let y₀ := y_plus_of p_m.1
          have hy₀_bdry : y₀ ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) := hMaps_yplus hb_S3
          have hrh_ge98 : 9 / 8 ≤ srbRhoHatPlus B₀ B₁ B₂ y₀ := by
            by_contra hlt
            have hlt' : srbRhoHatPlus B₀ B₁ B₂ y₀ < 9 / 8 := not_le.mp hlt
            obtain ⟨_, hrho_le54, hbeta_y⟩ :=
              ((hCubeBdry18_props y₀ hy₀_bdry).2.2).mp (le_trans (le_of_lt hlt') (by norm_num))
            let u := srbUPlus B₀ B₁ B₂ y₀
            have hrh_eq : srbRhoTri u.1 u.2 = srbRhoHatPlus B₀ B₁ B₂ y₀ := by
              have h := (hBeta_wide_props u.1 u.2 hrho_le54).2.2.2.2.2.2.2.2.2.1
              rw [hbeta_y] at h; exact h.symm
            obtain ⟨hu0, hu1, hu01⟩ := ((hRhoTri_iff u.1 u.2).2.2.1).mp hrho_le54
            let w := BraidClosure.mkR3 u.1 u.2 (p_m.2 + 1)
            have hw_ext : w ∈ srbDExtWide := by
              simp only [srbDExtWide, w, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
              exact ⟨hu0, hu1, hu01, by linarith, by linarith⟩
            have hext_w : srbExtTube Φ_wide w = p_m := by
              have hle1 : p_m.2 + 1 ≤ 1 := by linarith
              dsimp only [srbExtTube, w]
              rw [hMk0, hMk1, hMk2, if_pos hle1]
              refine Prod.ext ?_ (by ring)
              change Φ_wide (BraidClosure.mkR3 u.1 u.2 0) = p_m.1
              rw [← hBplus_eq_wide u.1 u.2 hrho_le54, hbeta_y, hRight_bplus _ hb_S3]
            exact hlt98 ⟨w, ⟨hw_ext, by change srbRhoTri u.1 u.2 < 9 / 8; linarith⟩, hext_w⟩
          have hy₀_F1 : y₀ ∈ F₁ := (hF1_iff_hat y₀).mpr ⟨hy₀_bdry, by linarith⟩
          have hy₀_1f : y₀ ∈ F₁_far := ⟨hy₀_F1, hrh_ge98⟩
          have hy₀_surf : y₀ ∈ F_surf := by rw [hFsurf_union]; exact Or.inl (Or.inl hy₀_1f)
          let x := srbPiBicInv Ψ_star_inv y₀ s
          obtain ⟨hx_bic, hpi_x⟩ := hPiBic_right y₀ hy₀_surf s hs_bic
          have hx_obic : x ∈ O_bic := ((hPiBic_left x hx_bic).2.1).mpr (by rw [hpi_x]; exact hs_oo)
          refine ⟨x, hx_obic, ?_⟩
          dsimp [e_W]; rw [hpi_x, hE_1far y₀ s hy₀_1f hs_bic]
          dsimp [E_1far]; rw [if_pos hs_le1, hs_back, hRight_bplus _ hb_S3, Prod.mk.eta, hz_eq]
        · let q := q_minus_of p_m.1
          have hq_bdry : q ∈ wtBdryHomTet (1 / 4) := hMaps_qminus hb_Bin3
          let q_un := srbFlip b_flip q
          have hqun_bdry : q_un ∈ wtBdryHomTet (1 / 4) := hFlip_bdry14 q hq_bdry
          have hrh_ge98 : 9 / 8 ≤ srbRhoHatIn q_un := by
            by_contra hlt
            have hlt' : srbRhoHatIn q_un < 9 / 8 := not_le.mp hlt
            obtain ⟨_, hrho_le54, hbeta_q⟩ :=
              ((hTetBdry14_props q_un hqun_bdry).2).mp (le_trans (le_of_lt hlt') (by norm_num))
            let u := srbUIn q_un
            have hrh_eq : srbRhoTri u.1 u.2 = srbRhoHatIn q_un := by
              have h := (hBeta_wide_props u.1 u.2 hrho_le54).2.2.2.2.2.2.2.2.2.2.2
              rw [hbeta_q] at h; exact h.symm
            obtain ⟨hu0, hu1, hu01⟩ := ((hRhoTri_iff u.1 u.2).2.2.1).mp hrho_le54
            let w := BraidClosure.mkR3 u.1 u.2 (2 - p_m.2)
            have hw_ext : w ∈ srbDExtWide := by
              simp only [srbDExtWide, w, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
              exact ⟨hu0, hu1, hu01, by linarith, by linarith⟩
            have hext_w : srbExtTube Φ_wide w = p_m := by
              have hn1' : ¬ (2 - p_m.2) ≤ 1 := by linarith
              have hn2' : ¬ (2 - p_m.2) ≤ 2 := by linarith
              dsimp only [srbExtTube, w]
              rw [hMk0, hMk1, hMk2, if_neg hn1', if_neg hn2']
              refine Prod.ext ?_ (by ring)
              change Φ_wide (BraidClosure.mkR3 u.1 u.2 1) = p_m.1
              have hqf : srbFlip b_flip (srbBetaIn u.1 u.2) = q := by
                rw [hbeta_q]; exact hFlip_inv q
              rw [← hBminus_eq_wide u.1 u.2 hrho_le54, hqf, hRight_bminus _ hb_Bin3]
            exact hlt98 ⟨w, ⟨hw_ext, by change srbRhoTri u.1 u.2 < 9 / 8; linarith⟩, hext_w⟩
          let y₀ := Ψ_in_inv q_un
          have hy₀_F3 : y₀ ∈ F₃ := hF3_of_hat_ge1 q_un hqun_bdry (by linarith)
          have hpsi_y0 : Ψ_in y₀ = q_un := hRight_Ψin q_un hqun_bdry.1
          have hy₀_3f : y₀ ∈ F₃_far := ⟨hy₀_F3, by rwa [hpsi_y0]⟩
          have hy₀_surf : y₀ ∈ F_surf := by rw [hFsurf_union]; exact Or.inr hy₀_3f
          let x := srbPiBicInv Ψ_star_inv y₀ s
          obtain ⟨hx_bic, hpi_x⟩ := hPiBic_right y₀ hy₀_surf s hs_bic
          have hx_obic : x ∈ O_bic := ((hPiBic_left x hx_bic).2.1).mpr (by rw [hpi_x]; exact hs_oo)
          refine ⟨x, hx_obic, ?_⟩
          dsimp [e_W]; rw [hpi_x, hE_3far y₀ s hy₀_3f hs_bic]
          dsimp [E_3far]; rw [if_pos hs_le1, hpsi_y0, hFlip_inv q, hs_back,
            hRight_bminus _ hb_Bin3, Prod.mk.eta, hz_eq]
      · rw [Set.mem_singleton_iff] at hs0; linarith

  have hCover_compl : ∀ w_amb ∈ W₁₁.carrier, w_amb ∉ K_out_all → w_amb ∈ e_W '' O_bic := by
    intro w_amb hw_W hn_K
    have hn_KX : w_amb ∉ K_out_X := fun h => hn_K (Or.inl (Or.inl h))
    have hn_KM : w_amb ∉ K_out_M := fun h => hn_K (Or.inl (Or.inr h))
    have hn_KΔ : w_amb ∉ K_out_Δ := fun h => hn_K (Or.inr h)
    rw [← hUnion_W] at hw_W
    by_cases hw_B3 : w_amb ∈ B₃
    · rcases hw_B3 with ⟨z, hz_M, rfl⟩ | ⟨q, hq_14, rfl⟩
      · exact hCover_M3 z hz_M hn_KM
      · by_cases hq_open : q ∈ wtOpenHomTet (1 / 4)
        · have h14 : (0 : ℝ) < 1 / 4 := by norm_num
          have h316 : (0 : ℝ) < 3 / 16 := by norm_num
          have hg_lt14 : wtTetGauge q < 1 / 4 := ((hTet_iff_gauge (1 / 4) h14 q).2.1).mp hq_open
          have hnq_316 : q ∉ wtClosedHomTet (3 / 16) :=
            fun h => hn_KΔ ⟨q, Or.inl h, rfl⟩
          have hg_gt316 : 3 / 16 < wtTetGauge q :=
            not_le.mp (((hTet_iff_gauge (3 / 16) h316 q).1).not.mp hnq_316)
          have hnq_op316 : q ∉ wtOpenHomTet (3 / 16) := by
            rw [(hTet_iff_gauge (3 / 16) h316 q).2.1, not_lt]; exact le_of_lt hg_gt316
          have hfΔ_lt : f_Δ q < 3 / 2 :=
            not_le.mp (fun hge => hn_KΔ ⟨q, Or.inr ⟨⟨hq_14, hnq_op316⟩, hge⟩, rfl⟩)
          have hmax_q : max (wtTetGauge q) (3 / 16) = wtTetGauge q :=
            max_eq_left (le_of_lt hg_gt316)
          dsimp [f_Δ] at hfΔ_lt; rw [hmax_q] at hfΔ_lt
          have h17_lt : 17 - 64 * wtTetGauge q < 3 / 2 := lt_of_le_of_lt (le_max_right _ _) hfΔ_lt
          let q_proj := wtBary3 + (4 * wtTetGauge q)⁻¹ • (q - wtBary3)
          have hqp_bdry : q_proj ∈ wtBdryHomTet (1 / 4) := by
            refine ((hTet_iff_gauge (1 / 4) h14 q_proj).2.2).mpr ?_
            dsimp [q_proj]
            rw [hGauge_homog _ (inv_nonneg.mpr (by linarith)) q]
            have hne : wtTetGauge q ≠ 0 := by linarith
            field_simp [hne]
          let q_un := srbFlip b_flip q_proj
          have hqun_bdry : q_un ∈ wtBdryHomTet (1 / 4) := hFlip_bdry14 q_proj hqp_bdry
          have hq_recon : (1 - 4 * wtTetGauge q) • wtBary3 + (4 * wtTetGauge q) • q_proj = q := by
            dsimp [q_proj]
            have hne : 4 * wtTetGauge q ≠ 0 := by linarith
            rw [smul_add, smul_smul, mul_inv_cancel₀ hne, one_smul]
            module
          by_cases hrh : srbRhoHatIn q_un ≤ 5 / 4
          · obtain ⟨_, hrho_le54, hbeta_q⟩ := ((hTetBdry14_props q_un hqun_bdry).2).mp hrh
            let u := srbUIn q_un
            have hrh_eq : srbRhoTri u.1 u.2 = srbRhoHatIn q_un := by
              have h := (hBeta_wide_props u.1 u.2 hrho_le54).2.2.2.2.2.2.2.2.2.2.2
              rw [hbeta_q] at h; exact h.symm
            let w := BraidClosure.mkR3 u.1 u.2 (3 + 2 * (1 - 4 * wtTetGauge q))
            have hs_eq : srbInvS (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2) =
                max (9 - 8 * srbRhoHatIn q_un) (17 - 64 * wtTetGauge q) := by
              change srbInvS (srbRhoTri u.1 u.2) (3 + 2 * (1 - 4 * wtTetGauge q) - 3 / 2) = _
              rw [hInvS_in_eq _ _ (by linarith), hrh_eq]
              congr 1; ring
            have hs_oo : srbInvS (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2) ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := by
              rw [hs_eq]
              refine ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), hfΔ_lt⟩
            have hw_Wnear : w ∈ W_near := ⟨hrho_le54, le_of_lt hs_oo.1, le_of_lt hs_oo.2⟩
            let cs := srbInvClamp3 w
            have hcs_mem := hMaps_invClamp3 hw_Wnear
            let y₀ := J_near cs.1
            have hy₀_near : y₀ ∈ F_near := hMaps_Jnear hcs_mem.1
            have hy₀_surf : y₀ ∈ F_surf := by rw [hFsurf_union]; exact Or.inl (Or.inr hy₀_near)
            have hcs2_bic : cs.2 ∈ I_bic := ⟨le_of_lt hs_oo.1, le_of_lt hs_oo.2⟩
            let x := srbPiBicInv Ψ_star_inv y₀ cs.2
            obtain ⟨hx_bic, hpi_x⟩ := hPiBic_right y₀ hy₀_surf cs.2 hcs2_bic
            have hx_obic : x ∈ O_bic := ((hPiBic_left x hx_bic).2.1).mpr (by rw [hpi_x]; exact hs_oo)
            refine ⟨x, hx_obic, ?_⟩
            dsimp [e_W]; rw [hpi_x, hE_near y₀ cs.2 hy₀_near hcs2_bic]
            dsimp [E_near]; rw [hLeft_Jnear cs.1 hcs_mem.1, hRight_clamp3 w hw_Wnear]
            have hw_in : w ∈ D_xi_in :=
              ⟨⟨hrho_le54, by change -(1 / 16 : ℝ) ≤ 3 + 2 * (1 - 4 * wtTetGauge q); linarith,
                by change 3 + 2 * (1 - 4 * wtTetGauge q) ≤ 49 / 16; linarith⟩,
               by change 3 ≤ 3 + 2 * (1 - 4 * wtTetGauge q); linarith⟩
            rw [hΞ_in _ hw_in]; dsimp [Ξ_in]
            have hlam : 1 - (w 2 - 3) / 2 = 4 * wtTetGauge q := by
              change 1 - ((3 + 2 * (1 - 4 * wtTetGauge q)) - 3) / 2 = _; ring
            have hqf : srbFlip b_flip (srbBetaIn (w 0) (w 1)) = q_proj := by
              change srbFlip b_flip (srbBetaIn u.1 u.2) = q_proj
              rw [hbeta_q]; exact hFlip_inv q_proj
            rw [hlam, hqf, hq_recon]
          · let s := 17 - 64 * wtTetGauge q
            have hs_gt1 : 1 < s := by dsimp [s]; linarith
            have hs_oo : s ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := ⟨by linarith, h17_lt⟩
            have hs_bic : s ∈ I_bic := ⟨le_of_lt hs_oo.1, le_of_lt hs_oo.2⟩
            let y₀ := Ψ_in_inv q_un
            have hy₀_F3 : y₀ ∈ F₃ := hF3_of_hat_ge1 q_un hqun_bdry (by linarith [not_le.mp hrh])
            have hpsi_y0 : Ψ_in y₀ = q_un := hRight_Ψin q_un hqun_bdry.1
            have hy₀_3f : y₀ ∈ F₃_far := ⟨hy₀_F3, by rw [hpsi_y0]; linarith [not_le.mp hrh]⟩
            have hy₀_surf : y₀ ∈ F_surf := by rw [hFsurf_union]; exact Or.inr hy₀_3f
            let x := srbPiBicInv Ψ_star_inv y₀ s
            obtain ⟨hx_bic, hpi_x⟩ := hPiBic_right y₀ hy₀_surf s hs_bic
            have hx_obic : x ∈ O_bic := ((hPiBic_left x hx_bic).2.1).mpr (by rw [hpi_x]; exact hs_oo)
            refine ⟨x, hx_obic, ?_⟩
            dsimp [e_W]; rw [hpi_x, hE_3far y₀ s hy₀_3f hs_bic]
            dsimp [E_3far]; rw [if_neg (not_le.mpr hs_gt1), hpsi_y0, hFlip_inv q_proj]
            have hlam : 1 - (s - 1) / 16 = 4 * wtTetGauge q := by dsimp [s]; ring
            rw [hlam, hq_recon]
        · have hq_bdry : q ∈ wtBdryHomTet (1 / 4) := ⟨hq_14, hq_open⟩
          have hw_Bin3 : zhStdTetEmbed W₁₁.n t₀ q ∈ ι₃_m '' B_in₃ := by
            rw [hImg_Bin3]; exact Set.mem_image_of_mem _ hq_bdry
          obtain ⟨z, hz_Bin3, hz_eq⟩ := hw_Bin3
          rw [← hz_eq]
          exact hCover_M3 z (hBin3_sub_M3 hz_Bin3) (hz_eq.symm ▸ hn_KM)
    · 
      have hwX : w_amb ∈ X_skel := hw_W.resolve_right hw_B3
      let q_t := g_skel w_amb
      have hqt_Pext : q_t ∈ P_ext := hMaps_gskel hwX
      have hw_g : g_skel_inv q_t = w_amb := hLeft_gskel w_amb hwX
      have hqt_op532 : q_t ∈ torus3Proj '' openCube3 (5 / 32) := by
        by_contra hn
        exact hn_KX ⟨q_t, Or.inl ⟨Set.mem_univ _, hn⟩, hw_g⟩
      obtain ⟨y, hy_op532, hy_proj_eq⟩ := hqt_op532
      have hy_nop18 : y ∉ openCube3 (1 / 8) :=
        fun hop => hqt_Pext.2 ⟨y, hop, hy_proj_eq⟩
      have hy_cout : y ∈ C_out_532 := ⟨fun i => le_of_lt (hy_op532 i), hy_nop18⟩
      have hy_ncl18 : y ∉ closedCube3 (1 / 8) := by
        intro hcl
        have hbdry : y ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) := ⟨hcl, hy_nop18⟩
        have hq_S3 : q_t ∈ g_skel '' (ι₃_m '' S_bdry₃) := by
          rw [hImg_S3, ← hy_proj_eq]; exact Set.mem_image_of_mem _ hbdry
        obtain ⟨w', hw'_S3, hw'_eq⟩ := hq_S3
        have hw'_XB : w' ∈ X_skel ∩ B₃ := by rwa [hInter_XB3]
        have hw'_amb : w' = w_amb := by
          rw [← hLeft_gskel w' hw'_XB.1, hw'_eq, hw_g]
        exact hw_B3 (hw'_amb ▸ hw'_XB.2)
      have hy_gt18 : 1 / 8 < srbCubeNorm y :=
        not_le.mp (((hCube_iff_norm (1 / 8) y).1).not.mp hy_ncl18)
      have hfX_lt : f_X y < 3 / 2 :=
        not_le.mp (fun hge => hn_KX ⟨q_t, Or.inr ⟨y, ⟨hy_cout, hge⟩, hy_proj_eq⟩, hw_g⟩)
      have hmax_y : max (srbCubeNorm y) (1 / 8) = srbCubeNorm y := max_eq_left (le_of_lt hy_gt18)
      dsimp [f_X] at hfX_lt; rw [hmax_y] at hfX_lt
      have h128_lt : 128 * srbCubeNorm y - 15 < 3 / 2 := lt_of_le_of_lt (le_max_right _ _) hfX_lt
      let y_proj := (8 * srbCubeNorm y)⁻¹ • y
      have hy_proj_bdry : y_proj ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) := by
        have hnorm_p : srbCubeNorm y_proj = 1 / 8 := by
          dsimp [y_proj]
          rw [hCubeNorm_smul _ (inv_nonneg.mpr (by linarith)) y]
          have hne : srbCubeNorm y ≠ 0 := by linarith
          field_simp [hne]
        exact ⟨(hCube_iff_norm (1 / 8) y_proj).1.mpr (le_of_eq hnorm_p),
          by rw [(hCube_iff_norm (1 / 8) y_proj).2, hnorm_p]; norm_num⟩
      have hy_recon : (8 * srbCubeNorm y) • y_proj = y := by
        dsimp [y_proj]
        have hne : 8 * srbCubeNorm y ≠ 0 := by linarith
        rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
      by_cases hrh : srbRhoHatPlus B₀ B₁ B₂ y_proj ≤ 5 / 4
      · obtain ⟨_, hrho_le54, hbeta_y⟩ := ((hCubeBdry18_props y_proj hy_proj_bdry).2.2).mp hrh
        let u := srbUPlus B₀ B₁ B₂ y_proj
        have hrh_eq : srbRhoTri u.1 u.2 = srbRhoHatPlus B₀ B₁ B₂ y_proj := by
          have h := (hBeta_wide_props u.1 u.2 hrho_le54).2.2.2.2.2.2.2.2.2.1
          rw [hbeta_y] at h; exact h.symm
        let w := BraidClosure.mkR3 u.1 u.2 (2 * (1 - 8 * srbCubeNorm y))
        have hs_eq : srbInvS (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2) =
            max (9 - 8 * srbRhoHatPlus B₀ B₁ B₂ y_proj) (128 * srbCubeNorm y - 15) := by
          change srbInvS (srbRhoTri u.1 u.2) (2 * (1 - 8 * srbCubeNorm y) - 3 / 2) = _
          rw [hInvS_out_eq _ _ (by linarith), hrh_eq]
          congr 1; ring
        have hs_oo : srbInvS (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2) ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := by
          rw [hs_eq]
          exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), hfX_lt⟩
        have hw_Wnear : w ∈ W_near := ⟨hrho_le54, le_of_lt hs_oo.1, le_of_lt hs_oo.2⟩
        let cs := srbInvClamp3 w
        have hcs_mem := hMaps_invClamp3 hw_Wnear
        let y₀ := J_near cs.1
        have hy₀_near : y₀ ∈ F_near := hMaps_Jnear hcs_mem.1
        have hy₀_surf : y₀ ∈ F_surf := by rw [hFsurf_union]; exact Or.inl (Or.inr hy₀_near)
        have hcs2_bic : cs.2 ∈ I_bic := ⟨le_of_lt hs_oo.1, le_of_lt hs_oo.2⟩
        let x := srbPiBicInv Ψ_star_inv y₀ cs.2
        obtain ⟨hx_bic, hpi_x⟩ := hPiBic_right y₀ hy₀_surf cs.2 hcs2_bic
        have hx_obic : x ∈ O_bic := ((hPiBic_left x hx_bic).2.1).mpr (by rw [hpi_x]; exact hs_oo)
        refine ⟨x, hx_obic, ?_⟩
        dsimp [e_W]; rw [hpi_x, hE_near y₀ cs.2 hy₀_near hcs2_bic]
        dsimp [E_near]; rw [hLeft_Jnear cs.1 hcs_mem.1, hRight_clamp3 w hw_Wnear]
        have hlt532 : srbCubeNorm y < 5 / 32 := (hCube_iff_norm (5 / 32) y).2.mp hy_op532
        have hw_out : w ∈ D_xi_out :=
          ⟨⟨hrho_le54,
            by change -(1 / 16 : ℝ) ≤ 2 * (1 - 8 * srbCubeNorm y); linarith,
            by change 2 * (1 - 8 * srbCubeNorm y) ≤ 49 / 16; linarith⟩,
           by change 2 * (1 - 8 * srbCubeNorm y) ≤ 0; linarith⟩
        rw [hΞ_out _ hw_out]; dsimp [Ξ_out]
        have hsc : 1 - w 2 / 2 = 8 * srbCubeNorm y := by
          change 1 - (2 * (1 - 8 * srbCubeNorm y)) / 2 = _; ring
        change g_skel_inv (torus3Proj ((1 - w 2 / 2) • srbBetaPlus B₀ B₁ B₂ u.1 u.2)) = _
        rw [hsc, hbeta_y, hy_recon, hy_proj_eq, hw_g]
      · let s := 128 * srbCubeNorm y - 15
        have hs_gt1 : 1 < s := by dsimp [s]; linarith
        have hs_oo : s ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := ⟨by linarith, h128_lt⟩
        have hs_bic : s ∈ I_bic := ⟨le_of_lt hs_oo.1, le_of_lt hs_oo.2⟩
        have hy₀_F1 : y_proj ∈ F₁ := (hF1_iff_hat y_proj).mpr ⟨hy_proj_bdry, by linarith [not_le.mp hrh]⟩
        have hy₀_1f : y_proj ∈ F₁_far := ⟨hy₀_F1, by linarith [not_le.mp hrh]⟩
        have hy₀_surf : y_proj ∈ F_surf := by rw [hFsurf_union]; exact Or.inl (Or.inl hy₀_1f)
        let x := srbPiBicInv Ψ_star_inv y_proj s
        obtain ⟨hx_bic, hpi_x⟩ := hPiBic_right y_proj hy₀_surf s hs_bic
        have hx_obic : x ∈ O_bic := ((hPiBic_left x hx_bic).2.1).mpr (by rw [hpi_x]; exact hs_oo)
        refine ⟨x, hx_obic, ?_⟩
        dsimp [e_W]; rw [hpi_x, hE_1far y_proj s hy₀_1f hs_bic]
        dsimp [E_1far]; rw [if_neg (not_le.mpr hs_gt1)]
        have hsc : 1 + (s - 1) / 16 = 8 * srbCubeNorm y := by dsimp [s]; ring
        rw [hsc, hy_recon, hy_proj_eq, hw_g]

  have hObic_sub_W : e_W '' O_bic ⊆ W₁₁.carrier := by
    rintro _ ⟨x, hx_obic, rfl⟩
    have hx_bic : x ∈ C_bic :=
      ⟨fun i => le_of_lt (hx_obic.1 i), fun hop => hx_obic.2 (fun i => le_of_lt (hop i))⟩
    rcases hMaps_eW hx_bic with hwB3 | ⟨y, ⟨hy_op, hy_nop⟩, hy_eq⟩
    · rw [← hUnion_W]; exact Or.inr hwB3
    · dsimp only [Function.comp_apply] at hy_eq
      rw [← hy_eq, ← hUnion_W]
      exact Or.inl (hMaps_gskel_inv (hCout_proj_Pext y ⟨fun i => le_of_lt (hy_op i), hy_nop⟩))

  have hOpen_ebic_W : ∃ U_bic : Set (Fin W₁₁.n → ℝ),
      IsOpen U_bic ∧ U_bic ∩ W₁₁.carrier = e_W '' O_bic := by
    refine ⟨K_out_allᶜ, hClosed_Kout.isOpen_compl, ?_⟩
    ext w_amb; simp only [Set.mem_inter_iff, Set.mem_compl_iff]
    exact ⟨fun ⟨hnK, hwW⟩ => hCover_compl w_amb hwW hnK,
      fun hmem => ⟨Set.disjoint_left.mp hDisj_Obic_Kout hmem, hObic_sub_W hmem⟩⟩

  exact ⟨Φ_tube, Q_cap_W, S_cap, e_W,
    hCont_Φtube, hInj_Φtube, hMaps_Φtube, hBdry_Φtube, hΦtube_0, hΦtube_1,
    rfl, hComp_Qcap, hQcap_sub_B3, hScap_sub_Qcap, hOpen_Qint_W,
    hCont_eW, hInj_eW, hMaps_eW, hOpen_ebic_W,
    hImg_eW_S1, hImg_eW_Cin, heW_Cout_sep, hNe_Qint,
    heW_bdry_cube, heW_bdry_prism, heW_bdry_Δ⟩

