import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.TorusShell.Part34

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem conical_chart_normal_sector_alignment (hTK : PAOrientedToolkitProp)
    (σ_ori : ℝ) (domTris : List AnnTri3) (f_ann : R3 → R3)
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (hPA_f : IsPAOnTriSurf domTris annModelMid f_ann)
    (hInj_f : Set.InjOn f_ann annModelMid)
    (u₀ : R3) (δ₀ ρ : ℝ) (Ψ₀ Ψ₀_inv : R3 → R3)
    (hδ₀ : 0 < δ₀) (hρ : 0 < ρ)
    (hu₀ : u₀ ∈ annModelMid)
    (hSq_sub : {u : R3 | u 1 = 0 ∧ |u 0 - u₀ 0| ≤ δ₀ ∧ |u 2 - u₀ 2| ≤ δ₀} ⊆ annModelMid)
    (hSq_disj : ∀ d ∈ domTris, u₀ ∉ annTriSet d →
      Disjoint {u : R3 | u 1 = 0 ∧ |u 0 - u₀ 0| ≤ δ₀ ∧ |u 2 - u₀ 2| ≤ δ₀} (annTriSet d))
    (hPre_sq : ∀ u ∈ annModelMid, (∀ i : Fin 3, |f_ann u i - f_ann u₀ i| ≤ ρ) →
      u 1 = 0 ∧ |u 0 - u₀ 0| < δ₀ ∧ |u 2 - u₀ 2| < δ₀)
    (hHomeo₀ : IsPLHomeoOn (closedCube3 1) {y : R3 | ∀ i : Fin 3, |y i - f_ann u₀ i| ≤ ρ} Ψ₀ Ψ₀_inv)
    (hOpen₀ : Ψ₀ '' openCube3 1 = {y : R3 | ∀ i : Fin 3, |y i - f_ann u₀ i| < ρ})
    (hSurf₀ : {y : R3 | ∀ i : Fin 3, |y i - f_ann u₀ i| ≤ ρ} ∩ (f_ann '' annModelMid) =
      Ψ₀ '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0}) :
    ∃ ε_side : ℝ, (ε_side = 1 ∨ ε_side = -1) ∧
      ∀ d ∈ domTris, ∀ u_star ∈ surfTriOpen d,
        f_ann u_star ∈ Ψ₀ '' openCube3 1 →
        ∀ A_d : R3 →ᵃ[ℝ] R3, Set.EqOn f_ann A_d (annTriSet d) →
        let w₀ := A_d.linear (BraidClosure.mkR3 1 0 0)
        let w₂ := A_d.linear (BraidClosure.mkR3 0 0 1)
        let ν := σ_ori • crossR3 w₂ w₀
        ∃ δ_n : ℝ, 0 < δ_n ∧ ∀ s ∈ Set.Ioo (0 : ℝ) δ_n,
          f_ann u_star + s • ν ∈ Ψ₀ '' {x : R3 | x ∈ openCube3 1 ∧ 0 < ε_side * x 1} ∧
          f_ann u_star - s • ν ∈ Ψ₀ '' {x : R3 | x ∈ openCube3 1 ∧ ε_side * x 1 < 0} :=
by
  let _ := hTK
  let y₀ : R3 := f_ann u₀
  let U : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ}
  let O_U : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ}
  let S_surf : Set R3 := f_ann '' annModelMid
  let φ : R3 → ℝ := fun y => (Ψ₀_inv y) 1

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hOpen_OU : IsOpen O_U := by
    have hEq : O_U = ⋂ i : Fin 3, {y : R3 | |y i - y₀ i| < ρ} := by
      ext y; simp [O_U]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((hCont_coord i).sub continuous_const).abs continuous_const
  have hy₀_OU : y₀ ∈ O_U := by
    intro i; simp [hρ]
  have hOU_sub_U : O_U ⊆ U := fun _ hy i => le_of_lt (hy i)
  have hOpenSubClosedCube : openCube3 1 ⊆ closedCube3 1 := fun _ hx i => le_of_lt (hx i)

  have hInv_mem_open : ∀ y ∈ O_U, Ψ₀_inv y ∈ openCube3 1 := by
    intro y hy
    have hy_img : y ∈ Ψ₀ '' openCube3 1 := hOpen₀.symm ▸ hy
    rcases hy_img with ⟨x, hx, rfl⟩
    rw [hHomeo₀.2.2.2.2.1 x (hOpenSubClosedCube hx)]
    exact hx
  have hRight_OU : ∀ y ∈ O_U, Ψ₀ (Ψ₀_inv y) = y :=
    fun y hy => hHomeo₀.2.2.2.2.2 y (hOU_sub_U hy)

  have hPhi_zero_iff : ∀ y ∈ O_U, φ y = 0 ↔ y ∈ S_surf := by
    intro y hy
    constructor
    · intro hφ0
      have hx_open : Ψ₀_inv y ∈ openCube3 1 := hInv_mem_open y hy
      have hy_slice : y ∈ Ψ₀ '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} :=
        ⟨Ψ₀_inv y, ⟨hOpenSubClosedCube hx_open, hφ0⟩, hRight_OU y hy⟩
      rw [← hSurf₀] at hy_slice
      exact hy_slice.2
    · intro hy_surf
      have hy_inter : y ∈ U ∩ S_surf := ⟨hOU_sub_U hy, hy_surf⟩
      rw [hSurf₀] at hy_inter
      rcases hy_inter with ⟨x, ⟨hx_cl, hx1⟩, rfl⟩
      dsimp only [φ]
      rw [hHomeo₀.2.2.2.2.1 x hx_cl, hx1]

  have hPos_iff : ∀ (ε : ℝ) (y : R3),
      y ∈ Ψ₀ '' {x : R3 | x ∈ openCube3 1 ∧ 0 < ε * x 1} ↔ (y ∈ O_U ∧ 0 < ε * φ y) := by
    intro ε y
    constructor
    · rintro ⟨x, ⟨hx_open, hx_pos⟩, rfl⟩
      have hy_OU : Ψ₀ x ∈ O_U := by
        change Ψ₀ x ∈ {y : R3 | ∀ i : Fin 3, |y i - f_ann u₀ i| < ρ}
        rw [← hOpen₀]
        exact ⟨x, hx_open, rfl⟩
      refine ⟨hy_OU, ?_⟩
      dsimp only [φ]
      rw [hHomeo₀.2.2.2.2.1 x (hOpenSubClosedCube hx_open)]
      exact hx_pos
    · rintro ⟨hy_OU, hφ_pos⟩
      exact ⟨Ψ₀_inv y, ⟨hInv_mem_open y hy_OU, hφ_pos⟩, hRight_OU y hy_OU⟩

  have hCont_φ : ContinuousOn φ O_U :=
    (hCont_coord 1).comp_continuousOn (hHomeo₀.2.1.1.mono hOU_sub_U)

  have hSameSignOnBridge : ∀ {P : Set R3} {p₁ p₂ : R3} {ε₁ ε₂ : ℝ},
      IsPreconnected P →
      P ⊆ O_U →
      Disjoint P S_surf →
      p₁ ∈ P → p₂ ∈ P →
      (ε₁ = 1 ∨ ε₁ = -1) →
      (ε₂ = 1 ∨ ε₂ = -1) →
      0 < ε₁ * φ p₁ →
      0 < ε₂ * φ p₂ →
      ε₁ = ε₂ := by
    intro P p₁ p₂ ε₁ ε₂ hPreP hP_OU hDisjP hp₁ hp₂ hε₁ hε₂ hpos₁ hpos₂
    let V_pos : Set R3 := O_U ∩ φ ⁻¹' Set.Ioi 0
    let V_neg : Set R3 := O_U ∩ φ ⁻¹' Set.Iio 0
    have hOpen_Vp : IsOpen V_pos := hCont_φ.isOpen_inter_preimage hOpen_OU isOpen_Ioi
    have hOpen_Vn : IsOpen V_neg := hCont_φ.isOpen_inter_preimage hOpen_OU isOpen_Iio
    have hDisj_V : Disjoint V_pos V_neg := by
      rw [Set.disjoint_left]
      intro y hy_p hy_n
      have h1 : 0 < φ y := hy_p.2
      have h2 : φ y < 0 := hy_n.2
      linarith
    have hP_union : P ⊆ V_pos ∪ V_neg := by
      intro y hy
      have hy_OU : y ∈ O_U := hP_OU hy
      have hy_not_surf : y ∉ S_surf := Set.disjoint_left.mp hDisjP hy
      have hne : φ y ≠ 0 := fun h0 => hy_not_surf ((hPhi_zero_iff y hy_OU).mp h0)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hy_OU, hlt⟩
      · exact Or.inl ⟨hy_OU, hgt⟩
    rcases hε₁ with rfl | rfl
    · have hp₁_Vp : p₁ ∈ V_pos := ⟨hP_OU hp₁, show 0 < φ p₁ by linarith⟩
      have hSub_Vp : P ⊆ V_pos :=
        hPreP.subset_left_of_subset_union hOpen_Vp hOpen_Vn hDisj_V hP_union ⟨p₁, hp₁, hp₁_Vp⟩
      have hp₂_pos : 0 < φ p₂ := (hSub_Vp hp₂).2
      rcases hε₂ with rfl | rfl
      · rfl
      · exfalso; linarith
    · have hp₁_Vn : p₁ ∈ V_neg := ⟨hP_OU hp₁, show φ p₁ < 0 by linarith⟩
      have hSub_Vn : P ⊆ V_neg :=
        hPreP.subset_right_of_subset_union hOpen_Vp hOpen_Vn hDisj_V hP_union ⟨p₁, hp₁, hp₁_Vn⟩
      have hp₂_neg : φ p₂ < 0 := (hSub_Vn hp₂).2
      rcases hε₂ with rfl | rfl
      · exfalso; linarith
      · rfl

  have hConstSignOnPreconn : ∀ {S : Set R3} {P : ℝ → R3 → Prop},
      IsPreconnected S →
      (∀ x ∈ S, ¬ (P 1 x ∧ P (-1) x)) →
      (∀ x ∈ S, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ y ∈ S, ‖y - x‖ < r₀ → P ε y) →
      ∀ x₀ ∈ S, ∀ ε₀ : ℝ, (ε₀ = 1 ∨ ε₀ = -1) → P ε₀ x₀ →
        ∀ x ∈ S, P ε₀ x := by
    intro S P hPreS hExcl hLoc x₀ hx₀ ε₀ hε₀ hPx₀
    let U_sgn : ℝ → Set R3 := fun ε =>
      {w : R3 | ∃ x ∈ S, ∃ r : ℝ, 0 < r ∧
        (∀ y ∈ S, ‖y - x‖ < 2 * r → P ε y) ∧ w ∈ Metric.ball x r}
    have hOpen_Usgn : ∀ ε : ℝ, IsOpen (U_sgn ε) := by
      intro ε
      rw [Metric.isOpen_iff]
      rintro w ⟨x, hx, r, hr, hP_ball, hw⟩
      rw [Metric.mem_ball] at hw
      refine ⟨r - dist w x, by linarith, ?_⟩
      intro w' hw'
      rw [Metric.mem_ball] at hw'
      refine ⟨x, hx, r, hr, hP_ball, ?_⟩
      rw [Metric.mem_ball]
      linarith [dist_triangle w' w x]
    have hDisj_Usgn : Disjoint (U_sgn 1) (U_sgn (-1)) := by
      rw [Set.disjoint_left]
      rintro w ⟨x₁, hx₁, r₁, hr₁, hP₁, hw₁⟩ ⟨x₂, hx₂, r₂, hr₂, hP₂, hw₂⟩
      rw [Metric.mem_ball] at hw₁ hw₂
      have hdist_12 : ‖x₁ - x₂‖ < r₁ + r₂ := by
        rw [← dist_eq_norm]
        have htri : dist x₁ x₂ ≤ dist x₁ w + dist w x₂ := dist_triangle x₁ w x₂
        rw [dist_comm x₁ w] at htri
        linarith
      rcases le_total r₁ r₂ with hle | hge
      · have h1 : P 1 x₁ := hP₁ x₁ hx₁ (by simp [hr₁])
        have h2 : P (-1) x₁ := hP₂ x₁ hx₁ (by linarith)
        exact hExcl x₁ hx₁ ⟨h1, h2⟩
      · have h21 : ‖x₂ - x₁‖ < 2 * r₁ := by
          rw [norm_sub_rev]; linarith
        have h1 : P 1 x₂ := hP₁ x₂ hx₂ h21
        have h2 : P (-1) x₂ := hP₂ x₂ hx₂ (by simp [hr₂])
        exact hExcl x₂ hx₂ ⟨h1, h2⟩
    have hSub_Usgn : S ⊆ U_sgn 1 ∪ U_sgn (-1) := by
      intro x hx
      obtain ⟨ε, hε, r₀, hr₀, hPr₀⟩ := hLoc x hx
      have hmem : x ∈ U_sgn ε := by
        refine ⟨x, hx, r₀ / 2, by linarith, ?_, Metric.mem_ball_self (by linarith)⟩
        intro y hy hlt
        exact hPr₀ y hy (by linarith)
      rcases hε with rfl | rfl
      · exact Or.inl hmem
      · exact Or.inr hmem
    have hEval_Usgn : ∀ (ε : ℝ), ∀ x ∈ S, x ∈ U_sgn ε → P ε x := by
      rintro ε x hx ⟨x₁, _, r₁, hr₁, hP₁, hx_ball⟩
      rw [Metric.mem_ball, dist_eq_norm] at hx_ball
      exact hP₁ x hx (by linarith)
    rcases hε₀ with rfl | rfl
    · have hx₀_in1 : x₀ ∈ U_sgn 1 := by
        rcases hSub_Usgn hx₀ with h1 | hm1
        · exact h1
        · exfalso
          exact hExcl x₀ hx₀ ⟨hPx₀, hEval_Usgn (-1) x₀ hx₀ hm1⟩
      have hS_sub : S ⊆ U_sgn 1 :=
        hPreS.subset_left_of_subset_union (hOpen_Usgn 1) (hOpen_Usgn (-1)) hDisj_Usgn
          hSub_Usgn ⟨x₀, hx₀, hx₀_in1⟩
      exact fun x hx => hEval_Usgn 1 x hx (hS_sub hx)
    · have hx₀_inm1 : x₀ ∈ U_sgn (-1) := by
        rcases hSub_Usgn hx₀ with h1 | hm1
        · exfalso
          exact hExcl x₀ hx₀ ⟨hEval_Usgn 1 x₀ hx₀ h1, hPx₀⟩
        · exact hm1
      have hS_sub : S ⊆ U_sgn (-1) :=
        hPreS.subset_right_of_subset_union (hOpen_Usgn 1) (hOpen_Usgn (-1)) hDisj_Usgn
          hSub_Usgn ⟨x₀, hx₀, hx₀_inm1⟩
      exact fun x hx => hEval_Usgn (-1) x hx (hS_sub hx)

  let HasSideSign : ℝ → AnnTri3 → R3 → Prop := fun ε d u =>
    ∀ A_d : R3 →ᵃ[ℝ] R3, Set.EqOn f_ann A_d (annTriSet d) →
      let w₀ := A_d.linear (BraidClosure.mkR3 1 0 0)
      let w₂ := A_d.linear (BraidClosure.mkR3 0 0 1)
      let ν := σ_ori • crossR3 w₂ w₀
      ∃ δ_n : ℝ, 0 < δ_n ∧ ∀ s ∈ Set.Ioo (0 : ℝ) δ_n,
        f_ann u + s • ν ∈ Ψ₀ '' {x : R3 | x ∈ openCube3 1 ∧ 0 < ε * x 1} ∧
        f_ann u - s • ν ∈ Ψ₀ '' {x : R3 | x ∈ openCube3 1 ∧ ε * x 1 < 0}

  have hExcl_SideSign : ∀ d ∈ domTris, ∀ u : R3, ¬ (HasSideSign 1 d u ∧ HasSideSign (-1) d u) := by
    rintro d hd u ⟨h1, hm1⟩
    obtain ⟨A_d, hEq_Ad⟩ := hPA_f.2.2.2 d hd
    obtain ⟨δ₁, hδ₁, hRay₁⟩ := h1 A_d hEq_Ad
    obtain ⟨δ₂, hδ₂, hRay₂⟩ := hm1 A_d hEq_Ad
    let s₀ : ℝ := min δ₁ δ₂ / 2
    have hs₀_pos : 0 < s₀ := by
      dsimp only [s₀]
      exact div_pos (lt_min hδ₁ hδ₂) (by norm_num)
    have hs₀_1 : s₀ ∈ Set.Ioo (0 : ℝ) δ₁ :=
      ⟨hs₀_pos, lt_of_lt_of_le (div_two_lt_of_pos (lt_min hδ₁ hδ₂)) (min_le_left _ _)⟩
    have hs₀_2 : s₀ ∈ Set.Ioo (0 : ℝ) δ₂ :=
      ⟨hs₀_pos, lt_of_lt_of_le (div_two_lt_of_pos (lt_min hδ₁ hδ₂)) (min_le_right _ _)⟩
    have hp₁ := ((hPos_iff 1 _).mp (hRay₁ s₀ hs₀_1).1).2
    have hp₂ := ((hPos_iff (-1) _).mp (hRay₂ s₀ hs₀_2).1).2
    linarith

  have hTriSubMid : ∀ d ∈ domTris, annTriSet d ⊆ annModelMid := by
    intro d hd u hu
    rw [← hPA_f.2.1]
    exact ⟨d, hd, hu⟩

  have hOpenSubTri : ∀ d : AnnTri3, surfTriOpen d ⊆ annTriSet d := fun _ _ hu => hu.1

  obtain ⟨ε_O, hε_O, hBall_OU⟩ := Metric.isOpen_iff.mp hOpen_OU y₀ hy₀_OU
  obtain ⟨δ_c, hδ_c, hCont_δc⟩ :=
    Metric.continuousOn_iff.mp hPA_f.2.2.1 u₀ hu₀ ε_O hε_O
  let δ₁ : ℝ := min (δ₀ / 2) (δ_c / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (by linarith)
  have hδ₁_le_δ₀ : δ₁ ≤ δ₀ / 2 := min_le_left _ _
  have hδ₁_le_δc : δ₁ ≤ δ_c / 2 := min_le_right _ _

  let U_tiny : Set R3 := {u : R3 | u 1 = 0 ∧ |u 0 - u₀ 0| < δ₁ ∧ |u 2 - u₀ 2| < δ₁}
  have hUtiny_sub : U_tiny ⊆ annModelMid := by
    intro u ⟨hu1, hu0_lt, hu2_lt⟩
    exact hSq_sub ⟨hu1, by linarith, by linarith⟩

  have hUtiny_in_OU : ∀ u ∈ U_tiny, f_ann u ∈ Ψ₀ '' openCube3 1 := by
    intro u hu
    rw [hOpen₀]
    have hu_mid : u ∈ annModelMid := hUtiny_sub hu
    have hu₀_1 : u₀ 1 = 0 := hu₀.2.2.2
    have hnorm_sq : ‖u - u₀‖ ^ 2 = ∑ i : Fin 3, ‖(u - u₀).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (u - u₀)
    rw [Fin.sum_univ_three] at hnorm_sq
    have hc0 : ‖(u - u₀).ofLp 0‖ ^ 2 = |u 0 - u₀ 0| ^ 2 := by simp [Real.norm_eq_abs]
    have hc1 : ‖(u - u₀).ofLp 1‖ ^ 2 = 0 := by simp [hu.1, hu₀_1]
    have hc2 : ‖(u - u₀).ofLp 2‖ ^ 2 = |u 2 - u₀ 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 : |u 0 - u₀ 0| ^ 2 < δ₁ ^ 2 := by nlinarith [abs_nonneg (u 0 - u₀ 0), hu.2.1]
    have hsq2 : |u 2 - u₀ 2| ^ 2 < δ₁ ^ 2 := by nlinarith [abs_nonneg (u 2 - u₀ 2), hu.2.2]
    have hdist_lt : dist u u₀ < δ_c := by
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (u - u₀)]
    exact hBall_OU (hCont_δc u hu_mid hdist_lt)

  obtain ⟨hComp_mid, hTriProps, hTriDisj, hPunct⟩ :=
    planar_tri_surf_open_dichotomy_and_punctured_sq domTris hPA_f.1 hPA_f.2.1
  obtain ⟨hPre_Z, ⟨u_seed, hu_seed_Z, d₀, hd₀_mem, hu_seed_open⟩, hDichot⟩ :=
    hPunct u₀ δ₁ hu₀ hδ₁_pos hUtiny_sub

  let Z : Set R3 :=
    {u : R3 | (u 1 = 0 ∧ |u 0 - u₀ 0| < δ₁ ∧ |u 2 - u₀ 2| < δ₁) ∧ u ∉ annSurfVerts domTris}
  let P_Z : ℝ → R3 → Prop := fun ε z =>
    ∃ η : ℝ, 0 < η ∧ ∀ u : R3, u 1 = 0 → ‖u - z‖ < η →
      u ∈ Z ∧ ∀ d ∈ domTris, u ∈ surfTriOpen d → HasSideSign ε d u

  have hExcl_PZ : ∀ z ∈ Z, ¬ (P_Z 1 z ∧ P_Z (-1) z) := by
    rintro z hz ⟨⟨η₁, hη₁, hPZ1⟩, ⟨η₂, hη₂, hPZm1⟩⟩
    have hz_mid : z ∈ annModelMid := hUtiny_sub hz.1
    rw [← hPA_f.2.1] at hz_mid
    rcases hz_mid with ⟨d, hd, hz_d⟩
    obtain ⟨m_d, hm_d⟩ := (hTriProps d hd).1
    let η_min : ℝ := min η₁ η₂
    have hη_min : 0 < η_min := lt_min hη₁ hη₂
    let D_mz : ℝ := ‖m_d - z‖ + 1
    have hDmz_pos : 0 < D_mz := by dsimp [D_mz]; linarith [norm_nonneg (m_d - z)]
    let t_s : ℝ := min (1 / 2) (η_min / (2 * D_mz))
    have hts_pos : 0 < t_s := lt_min (by norm_num) (div_pos hη_min (by linarith))
    have hts_le1 : t_s ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    have hts_bound : t_s ≤ η_min / (2 * D_mz) := min_le_right _ _
    let u_t : R3 := (1 - t_s) • z + t_s • m_d
    have hut_open : u_t ∈ surfTriOpen d :=
      (hTriProps d hd).2.2 z hz_d m_d hm_d t_s ⟨hts_pos, hts_le1⟩
    have hut_1 : u_t 1 = 0 := (hTriSubMid d hd (hOpenSubTri d hut_open)).2.2.2
    have hut_dist : ‖u_t - z‖ < η_min := by
      have hsub : u_t - z = t_s • (m_d - z) := by
        dsimp only [u_t]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hts_pos)]
      have hle1 : t_s * ‖m_d - z‖ ≤ (η_min / (2 * D_mz)) * D_mz := by
        refine mul_le_mul hts_bound ?_ (norm_nonneg _) (le_of_lt (div_pos hη_min (by linarith)))
        dsimp [D_mz]; linarith
      have hle2 : (η_min / (2 * D_mz)) * D_mz = η_min / 2 := by
        field_simp [ne_of_gt hDmz_pos]
      linarith
    have hS1 : HasSideSign 1 d u_t :=
      (hPZ1 u_t hut_1 (lt_of_lt_of_le hut_dist (min_le_left _ _))).2 d hd hut_open
    have hSm1 : HasSideSign (-1) d u_t :=
      (hPZm1 u_t hut_1 (lt_of_lt_of_le hut_dist (min_le_right _ _))).2 d hd hut_open
    exact hExcl_SideSign d hd u_t ⟨hS1, hSm1⟩

  have hLoc_SingleTri : ∀ d ∈ domTris, ∀ u_s ∈ surfTriOpen d, f_ann u_s ∈ Ψ₀ '' openCube3 1 →
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ r_nbhd : ℝ, 0 < r_nbhd ∧
        ∀ u' ∈ surfTriOpen d, ‖u' - u_s‖ < r_nbhd → HasSideSign ε d u' := by
    intro d hd u_s hu_s hfu_s
    obtain ⟨A_d, hEq_Ad⟩ := hPA_f.2.2.2 d hd
    obtain ⟨_, ε, r_nbhd, hε, hr_nbhd, hNbhd⟩ :=
      single_tri_chart_normal_halfball_dichotomy σ_ori domTris f_ann hσ_ori hPA_f hInj_f
        y₀ ρ Ψ₀ Ψ₀_inv hρ hHomeo₀ hOpen₀ hSurf₀ d hd u_s hu_s hfu_s A_d hEq_Ad
    exact ⟨ε, hε, r_nbhd, hr_nbhd, fun u' hu' hlt A'_d hEq'_d => (hNbhd u' hu' hlt A'_d hEq'_d).2⟩

  have hLoc_PZ : ∀ z ∈ Z, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ r : ℝ, 0 < r ∧
      ∀ z' ∈ Z, ‖z' - z‖ < r → P_Z ε z' := by
    intro z hz
    rcases hDichot z hz with
      ⟨d₁, hd₁, η_z, hη_z, hz_open, hDiskA⟩ |
      ⟨d_pos, d_neg, a, b, η_z, hd_pos, hd_neg, hne_dn, hη_z, ha1, hb1, hab,
        ha_inter, hb_inter, hza_orth, hDiskB⟩
    · 
      obtain ⟨ε_z, hε_z, r_nbhd, hr_nbhd, hNbhd⟩ :=
        hLoc_SingleTri d₁ hd₁ z hz_open (hUtiny_in_OU z hz.1)
      let r : ℝ := min η_z (r_nbhd / 2)
      have hr_pos : 0 < r := lt_min hη_z (by linarith)
      refine ⟨ε_z, hε_z, r, hr_pos, ?_⟩
      intro z' _ hdist_z'
      refine ⟨r, hr_pos, ?_⟩
      intro u hu1 hdist_u
      have hdist_uz : ‖u - z‖ < 2 * r := by
        calc ‖u - z‖ = ‖(u - z') + (z' - z)‖ := by congr 1; abel
          _ ≤ ‖u - z'‖ + ‖z' - z‖ := norm_add_le _ _
          _ < r + r := add_lt_add hdist_u hdist_z'
          _ = 2 * r := by ring
      have hr_le1 : r ≤ η_z := min_le_left _ _
      have hr_le2 : r ≤ r_nbhd / 2 := min_le_right _ _
      obtain ⟨hu_Z, hu_open1⟩ := hDiskA u hu1 (by linarith)
      refine ⟨hu_Z, ?_⟩
      intro d hd hu_open_d
      by_cases hdd₁ : d = d₁
      · subst hdd₁
        exact hNbhd u hu_open1 (by linarith)
      · exfalso
        exact Set.disjoint_left.mp (hTriDisj d hd d₁ hd₁ hdd₁) hu_open_d (hOpenSubTri d₁ hu_open1)
    · 
      let n_dom : R3 := BraidClosure.mkR3 (-(b 2 - a 2)) 0 (b 0 - a 0)
      have hz1 : z 1 = 0 := hz.1.1
      have hndom_1 : n_dom 1 = 0 := by simp [n_dom, BraidClosure.mkR3]
      have hndom_ne : n_dom ≠ 0 := by
        intro h0
        have hc0 : n_dom 0 = 0 := by rw [h0]; simp
        have hc2 : n_dom 2 = 0 := by rw [h0]; simp
        dsimp only [n_dom] at hc0 hc2
        simp [BraidClosure.mkR3] at hc0 hc2
        apply hab
        ext i
        fin_cases i
        · change a 0 = b 0; linarith
        · change a 1 = b 1; rw [ha1, hb1]
        · change a 2 = b 2; linarith
      have hndom_pos : 0 < ‖n_dom‖ := norm_pos_iff.mpr hndom_ne
      have hndom_ne_norm : ‖n_dom‖ ≠ 0 := ne_of_gt hndom_pos

      obtain ⟨A_pos, hEq_pos⟩ := hPA_f.2.2.2 d_pos hd_pos
      obtain ⟨A_neg, hEq_neg⟩ := hPA_f.2.2.2 d_neg hd_neg
      have hEq_a : A_pos a = A_neg a := (hEq_pos ha_inter.1).symm.trans (hEq_neg ha_inter.2)
      have hEq_b : A_pos b = A_neg b := (hEq_pos hb_inter.1).symm.trans (hEq_neg hb_inter.2)
      have hz_inter : z ∈ annTriSet d_pos ∩ annTriSet d_neg :=
        (hDiskB z hz1 (by simp [hη_z])).2.2.2 (by simp)
      have hAp_z : A_pos z = f_ann z := (hEq_pos hz_inter.1).symm

      
      let u_tp : R3 := z + (η_z / ‖n_dom‖) • n_dom
      have hutp_1 : u_tp 1 = 0 := by simp [u_tp, hz1, hndom_1]
      have hutp_sub : u_tp - z = (η_z / ‖n_dom‖) • n_dom := add_sub_cancel_left _ _
      have hutp_norm : ‖u_tp - z‖ < 2 * η_z := by
        rw [hutp_sub, norm_smul, Real.norm_of_nonneg (le_of_lt (div_pos hη_z hndom_pos)),
          div_mul_cancel₀ _ hndom_ne_norm]
        linarith
      have hutp_in : 0 < inner ℝ n_dom (u_tp - z) := by
        rw [hutp_sub, inner_smul_right, real_inner_self_eq_norm_sq]
        have hval : (η_z / ‖n_dom‖) * ‖n_dom‖ ^ 2 = η_z * ‖n_dom‖ := by
          field_simp [hndom_ne_norm]
        rw [hval]
        exact mul_pos hη_z hndom_pos
      have hutp_Z : u_tp ∈ Z := (hDiskB u_tp hutp_1 hutp_norm).1
      have hutp_open : u_tp ∈ surfTriOpen d_pos := (hDiskB u_tp hutp_1 hutp_norm).2.1 hutp_in
      have hν_pos_ne :
          σ_ori • crossR3 (A_pos.linear (BraidClosure.mkR3 0 0 1))
            (A_pos.linear (BraidClosure.mkR3 1 0 0)) ≠ 0 :=
        (single_tri_chart_normal_halfball_dichotomy σ_ori domTris f_ann hσ_ori hPA_f hInj_f
          y₀ ρ Ψ₀ Ψ₀_inv hρ hHomeo₀ hOpen₀ hSurf₀ d_pos hd_pos u_tp hutp_open
          (hUtiny_in_OU u_tp hutp_Z.1) A_pos hEq_pos).1

      let u_tm : R3 := z - (η_z / ‖n_dom‖) • n_dom
      have hutm_1 : u_tm 1 = 0 := by simp [u_tm, hz1, hndom_1]
      have hutm_sub : u_tm - z = -(η_z / ‖n_dom‖) • n_dom := by
        dsimp only [u_tm]; module
      have hutm_norm : ‖u_tm - z‖ < 2 * η_z := by
        rw [hutm_sub, neg_smul, norm_neg, norm_smul,
          Real.norm_of_nonneg (le_of_lt (div_pos hη_z hndom_pos)),
          div_mul_cancel₀ _ hndom_ne_norm]
        linarith
      have hutm_in : inner ℝ n_dom (u_tm - z) < 0 := by
        rw [hutm_sub, inner_smul_right, real_inner_self_eq_norm_sq]
        have hval : -(η_z / ‖n_dom‖) * ‖n_dom‖ ^ 2 = -(η_z * ‖n_dom‖) := by
          field_simp [hndom_ne_norm]
        rw [hval]
        linarith [mul_pos hη_z hndom_pos]
      have hutm_Z : u_tm ∈ Z := (hDiskB u_tm hutm_1 hutm_norm).1
      have hutm_open : u_tm ∈ surfTriOpen d_neg := (hDiskB u_tm hutm_1 hutm_norm).2.2.1 hutm_in
      have hν_neg_ne :
          σ_ori • crossR3 (A_neg.linear (BraidClosure.mkR3 0 0 1))
            (A_neg.linear (BraidClosure.mkR3 1 0 0)) ≠ 0 :=
        (single_tri_chart_normal_halfball_dichotomy σ_ori domTris f_ann hσ_ori hPA_f hInj_f
          y₀ ρ Ψ₀ Ψ₀_inv hρ hHomeo₀ hOpen₀ hSurf₀ d_neg hd_neg u_tm hutm_open
          (hUtiny_in_OU u_tm hutm_Z.1) A_neg hEq_neg).1

      
      let proj02 : R3 → R3 := fun w => BraidClosure.mkR3 (w 0) 0 (w 2)
      have hCont_proj02 : Continuous proj02 := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> dsimp [proj02, BraidClosure.mkR3]
        · exact hCont_coord 0
        · exact continuous_const
        · exact hCont_coord 2
      have hProj02_eq : ∀ u : R3, u 1 = 0 → proj02 u = u := by
        intro u hu1
        ext i
        fin_cases i
        · change (proj02 u) 0 = u 0; simp [proj02, BraidClosure.mkR3]
        · change (proj02 u) 1 = u 1; simp [proj02, BraidClosure.mkR3, hu1]
        · change (proj02 u) 2 = u 2; simp [proj02, BraidClosure.mkR3]
      let B_cyl : Set R3 := {w : R3 | ‖proj02 w - z‖ < 2 * η_z}
      have hOpen_Bcyl : IsOpen B_cyl :=
        isOpen_lt (hCont_proj02.sub continuous_const).norm continuous_const
      let K_far : Set R3 := annModelMid \ B_cyl
      have hClosed_img_Kfar : IsClosed (f_ann '' K_far) :=
        ((hComp_mid.diff hOpen_Bcyl).image_of_continuousOn
          (hPA_f.2.2.1.mono Set.sdiff_subset)).isClosed
      have hfz_OU : f_ann z ∈ O_U := by
        change f_ann z ∈ {y : R3 | ∀ i : Fin 3, |y i - f_ann u₀ i| < ρ}
        rw [← hOpen₀]
        exact hUtiny_in_OU z hz.1
      have hfz_not_Kfar : f_ann z ∉ f_ann '' K_far := by
        rintro ⟨u, ⟨hu_mid, hu_not_cyl⟩, hEq_fu⟩
        have huz : u = z := hInj_f hu_mid (hUtiny_sub hz.1) hEq_fu
        subst huz
        apply hu_not_cyl
        change ‖proj02 u - u‖ < 2 * η_z
        rw [hProj02_eq u hu_mid.2.2.2, sub_self, norm_zero]
        linarith
      have hOpen_target : IsOpen (O_U ∩ (f_ann '' K_far)ᶜ) :=
        hOpen_OU.inter hClosed_img_Kfar.isOpen_compl
      obtain ⟨r_z, hr_z, hBall_rz⟩ :=
        Metric.isOpen_iff.mp hOpen_target (A_pos z) (by rw [hAp_z]; exact ⟨hfz_OU, hfz_not_Kfar⟩)

      have hDisj_half : ∀ u_p u_m : R3,
          u_p 1 = 0 → ‖u_p - z‖ < η_z → 0 < inner ℝ n_dom (u_p - z) →
          u_m 1 = 0 → ‖u_m - z‖ < η_z → inner ℝ n_dom (u_m - z) < 0 →
          A_pos u_p ≠ A_neg u_m := by
        intro u_p u_m hup1 hup_lt hup_in hum1 hum_lt hum_in hEq_A
        have hup_2 : ‖u_p - z‖ < 2 * η_z := by linarith
        have hum_2 : ‖u_m - z‖ < 2 * η_z := by linarith
        have hup_open : u_p ∈ surfTriOpen d_pos := (hDiskB u_p hup1 hup_2).2.1 hup_in
        have hum_open : u_m ∈ surfTriOpen d_neg := (hDiskB u_m hum1 hum_2).2.2.1 hum_in
        have hup_mid : u_p ∈ annModelMid := hUtiny_sub (hDiskB u_p hup1 hup_2).1.1
        have hum_mid : u_m ∈ annModelMid := hUtiny_sub (hDiskB u_m hum1 hum_2).1.1
        have hf_eq : f_ann u_p = f_ann u_m := by
          rw [hEq_pos (hOpenSubTri d_pos hup_open), hEq_A, ← hEq_neg (hOpenSubTri d_neg hum_open)]
        have hup_eq_um : u_p = u_m := hInj_f hup_mid hum_mid hf_eq
        rw [hup_eq_um] at hup_in
        linarith

      obtain ⟨u_p, u_m, hup1, hup_lt, hup_in, hum1, hum_lt, hum_in, hWedgeGen⟩ :=
        dihedral_crease_perpendicular_wedge_bridge σ_ori a b z A_pos A_neg η_z r_z
          hσ_ori ha1 hb1 hz1 hab hza_orth hEq_a hEq_b hν_pos_ne hν_neg_ne hη_z hr_z hDisj_half

      have hup_2 : ‖u_p - z‖ < 2 * η_z := by linarith
      have hum_2 : ‖u_m - z‖ < 2 * η_z := by linarith
      have hup_Z : u_p ∈ Z := (hDiskB u_p hup1 hup_2).1
      have hum_Z : u_m ∈ Z := (hDiskB u_m hum1 hum_2).1
      have hup_open : u_p ∈ surfTriOpen d_pos := (hDiskB u_p hup1 hup_2).2.1 hup_in
      have hum_open : u_m ∈ surfTriOpen d_neg := (hDiskB u_m hum1 hum_2).2.2.1 hum_in

      obtain ⟨ε_pos, hε_pos, r_up, hr_up, hNbhd_up⟩ :=
        hLoc_SingleTri d_pos hd_pos u_p hup_open (hUtiny_in_OU u_p hup_Z.1)
      obtain ⟨ε_neg, hε_neg, r_um, hr_um, hNbhd_um⟩ :=
        hLoc_SingleTri d_neg hd_neg u_m hum_open (hUtiny_in_OU u_m hum_Z.1)
      have hSide_up : HasSideSign ε_pos d_pos u_p :=
        hNbhd_up u_p hup_open (by simp [hr_up])
      have hSide_um : HasSideSign ε_neg d_neg u_m :=
        hNbhd_um u_m hum_open (by simp [hr_um])

      obtain ⟨δ_pos, hδ_pos, hRay_pos⟩ := hSide_up A_pos hEq_pos
      obtain ⟨δ_neg, hδ_neg, hRay_neg⟩ := hSide_um A_neg hEq_neg
      obtain ⟨s_pos, hs_pos, s_neg, hs_neg, P_wedge, hPre_wedge, hSub_wedge_ball,
          hq₁_mem, hq₂_mem, hDisj_Hpos, hDisj_Hneg⟩ :=
        hWedgeGen δ_pos δ_neg hδ_pos hδ_neg

      have hWedge_OU : P_wedge ⊆ O_U :=
        fun y hy => (hBall_rz (hSub_wedge_ball hy)).1
      have hWedge_disj_surf : Disjoint P_wedge S_surf := by
        rw [Set.disjoint_left]
        rintro y hy ⟨u, hu_mid, rfl⟩
        have hy_ball : f_ann u ∈ Metric.ball (A_pos z) r_z := hSub_wedge_ball hy
        have hy_not_far : f_ann u ∉ f_ann '' K_far := (hBall_rz hy_ball).2
        have hu_cyl : u ∈ B_cyl := by
          by_contra hu_ncyl
          exact hy_not_far ⟨u, ⟨hu_mid, hu_ncyl⟩, rfl⟩
        have hu1 : u 1 = 0 := hu_mid.2.2.2
        have hu_norm : ‖u - z‖ < 2 * η_z := by
          have hc : ‖proj02 u - z‖ < 2 * η_z := hu_cyl
          rwa [hProj02_eq u hu1] at hc
        rcases lt_trichotomy (inner ℝ n_dom (u - z)) 0 with hneg_u | hzero_u | hpos_u
        · have hu_open_n : u ∈ surfTriOpen d_neg := (hDiskB u hu1 hu_norm).2.2.1 hneg_u
          have hy_Hn : f_ann u ∈ A_neg '' {u' : R3 | u' 1 = 0 ∧ inner ℝ n_dom (u' - z) ≤ 0} :=
            ⟨u, ⟨hu1, le_of_lt hneg_u⟩, (hEq_neg (hOpenSubTri d_neg hu_open_n)).symm⟩
          exact Set.disjoint_left.mp hDisj_Hneg hy hy_Hn
        · have hu_inter : u ∈ annTriSet d_pos ∩ annTriSet d_neg :=
            (hDiskB u hu1 hu_norm).2.2.2 hzero_u
          have hy_Hp : f_ann u ∈ A_pos '' {u' : R3 | u' 1 = 0 ∧ 0 ≤ inner ℝ n_dom (u' - z)} :=
            ⟨u, ⟨hu1, le_of_eq hzero_u.symm⟩, (hEq_pos hu_inter.1).symm⟩
          exact Set.disjoint_left.mp hDisj_Hpos hy hy_Hp
        · have hu_open_p : u ∈ surfTriOpen d_pos := (hDiskB u hu1 hu_norm).2.1 hpos_u
          have hy_Hp : f_ann u ∈ A_pos '' {u' : R3 | u' 1 = 0 ∧ 0 ≤ inner ℝ n_dom (u' - z)} :=
            ⟨u, ⟨hu1, le_of_lt hpos_u⟩, (hEq_pos (hOpenSubTri d_pos hu_open_p)).symm⟩
          exact Set.disjoint_left.mp hDisj_Hpos hy hy_Hp

      have hAp_up : f_ann u_p = A_pos u_p := hEq_pos (hOpenSubTri d_pos hup_open)
      have hAn_um : f_ann u_m = A_neg u_m := hEq_neg (hOpenSubTri d_neg hum_open)
      have hφ_q₁ : 0 < ε_pos * φ (A_pos u_p + s_pos •
          (σ_ori • crossR3 (A_pos.linear (BraidClosure.mkR3 0 0 1))
            (A_pos.linear (BraidClosure.mkR3 1 0 0)))) := by
        have hm := (hRay_pos s_pos hs_pos).1
        rw [hAp_up] at hm
        exact ((hPos_iff ε_pos _).mp hm).2
      have hφ_q₂ : 0 < ε_neg * φ (A_neg u_m + s_neg •
          (σ_ori • crossR3 (A_neg.linear (BraidClosure.mkR3 0 0 1))
            (A_neg.linear (BraidClosure.mkR3 1 0 0)))) := by
        have hm := (hRay_neg s_neg hs_neg).1
        rw [hAn_um] at hm
        exact ((hPos_iff ε_neg _).mp hm).2
      have hε_eq : ε_pos = ε_neg :=
        hSameSignOnBridge hPre_wedge hWedge_OU hWedge_disj_surf hq₁_mem hq₂_mem
          hε_pos hε_neg hφ_q₁ hφ_q₂

      
      let D_pos : Set R3 := {u : R3 | u 1 = 0 ∧ ‖u - z‖ < 2 * η_z ∧ 0 < inner ℝ n_dom (u - z)}
      let D_neg : Set R3 := {u : R3 | u 1 = 0 ∧ ‖u - z‖ < 2 * η_z ∧ inner ℝ n_dom (u - z) < 0}
      have hConv_Dpos : Convex ℝ D_pos := by
        intro u₁ hu₁ u₂ hu₂ α β hα hβ hαβ
        refine ⟨by simp [hu₁.1, hu₂.1], ?_, ?_⟩
        · have hb₁ : u₁ ∈ Metric.ball z (2 * η_z) := by
            rw [Metric.mem_ball, dist_eq_norm]; exact hu₁.2.1
          have hb₂ : u₂ ∈ Metric.ball z (2 * η_z) := by
            rw [Metric.mem_ball, dist_eq_norm]; exact hu₂.2.1
          have hb := convex_ball z (2 * η_z) hb₁ hb₂ hα hβ hαβ
          rwa [Metric.mem_ball, dist_eq_norm] at hb
        · have hsub : (α • u₁ + β • u₂) - z = α • (u₁ - z) + β • (u₂ - z) := by
            have hmod : (α • u₁ + β • u₂) - (α + β) • z = α • (u₁ - z) + β • (u₂ - z) := by
              module
            rwa [hαβ, one_smul] at hmod
          rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
          rcases eq_or_lt_of_le hα with rfl | hα_pos
          · have hβ1 : β = 1 := by linarith
            subst hβ1; simp [hu₂.2.2]
          · nlinarith [hu₁.2.2, hu₂.2.2]
      have hConv_Dneg : Convex ℝ D_neg := by
        intro u₁ hu₁ u₂ hu₂ α β hα hβ hαβ
        refine ⟨by simp [hu₁.1, hu₂.1], ?_, ?_⟩
        · have hb₁ : u₁ ∈ Metric.ball z (2 * η_z) := by
            rw [Metric.mem_ball, dist_eq_norm]; exact hu₁.2.1
          have hb₂ : u₂ ∈ Metric.ball z (2 * η_z) := by
            rw [Metric.mem_ball, dist_eq_norm]; exact hu₂.2.1
          have hb := convex_ball z (2 * η_z) hb₁ hb₂ hα hβ hαβ
          rwa [Metric.mem_ball, dist_eq_norm] at hb
        · have hsub : (α • u₁ + β • u₂) - z = α • (u₁ - z) + β • (u₂ - z) := by
            have hmod : (α • u₁ + β • u₂) - (α + β) • z = α • (u₁ - z) + β • (u₂ - z) := by
              module
            rwa [hαβ, one_smul] at hmod
          rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
          rcases eq_or_lt_of_le hα with rfl | hα_pos
          · have hβ1 : β = 1 := by linarith
            subst hβ1; simp [hu₂.2.2]
          · nlinarith [hu₁.2.2, hu₂.2.2]

      have hAll_Dpos : ∀ u ∈ D_pos, HasSideSign ε_pos d_pos u := by
        refine hConstSignOnPreconn (P := fun ε u => HasSideSign ε d_pos u)
          hConv_Dpos.isPreconnected
          (fun u _ => hExcl_SideSign d_pos hd_pos u) ?_
          u_p ⟨hup1, hup_2, hup_in⟩ ε_pos hε_pos hSide_up
        intro u hu
        have hu_Z : u ∈ Z := (hDiskB u hu.1 hu.2.1).1
        have hu_op : u ∈ surfTriOpen d_pos := (hDiskB u hu.1 hu.2.1).2.1 hu.2.2
        obtain ⟨ε_u, hε_u, r_u, hr_u, hNb_u⟩ :=
          hLoc_SingleTri d_pos hd_pos u hu_op (hUtiny_in_OU u hu_Z.1)
        exact ⟨ε_u, hε_u, r_u, hr_u, fun u' hu' hlt =>
          hNb_u u' ((hDiskB u' hu'.1 hu'.2.1).2.1 hu'.2.2) hlt⟩

      have hAll_Dneg : ∀ u ∈ D_neg, HasSideSign ε_pos d_neg u := by
        rw [hε_eq]
        refine hConstSignOnPreconn (P := fun ε u => HasSideSign ε d_neg u)
          hConv_Dneg.isPreconnected
          (fun u _ => hExcl_SideSign d_neg hd_neg u) ?_
          u_m ⟨hum1, hum_2, hum_in⟩ ε_neg hε_neg hSide_um
        intro u hu
        have hu_Z : u ∈ Z := (hDiskB u hu.1 hu.2.1).1
        have hu_op : u ∈ surfTriOpen d_neg := (hDiskB u hu.1 hu.2.1).2.2.1 hu.2.2
        obtain ⟨ε_u, hε_u, r_u, hr_u, hNb_u⟩ :=
          hLoc_SingleTri d_neg hd_neg u hu_op (hUtiny_in_OU u hu_Z.1)
        exact ⟨ε_u, hε_u, r_u, hr_u, fun u' hu' hlt =>
          hNb_u u' ((hDiskB u' hu'.1 hu'.2.1).2.2.1 hu'.2.2) hlt⟩

      refine ⟨ε_pos, hε_pos, η_z, hη_z, ?_⟩
      intro z' _ hdist_z'
      refine ⟨η_z, hη_z, ?_⟩
      intro u hu1 hdist_u
      have hdist_uz : ‖u - z‖ < 2 * η_z := by
        calc ‖u - z‖ = ‖(u - z') + (z' - z)‖ := by congr 1; abel
          _ ≤ ‖u - z'‖ + ‖z' - z‖ := norm_add_le _ _
          _ < η_z + η_z := add_lt_add hdist_u hdist_z'
          _ = 2 * η_z := by ring
      have hDB := hDiskB u hu1 hdist_uz
      refine ⟨hDB.1, ?_⟩
      intro d hd hu_open_d
      rcases lt_trichotomy (inner ℝ n_dom (u - z)) 0 with hneg_u | hzero_u | hpos_u
      · have hu_op_n : u ∈ surfTriOpen d_neg := hDB.2.2.1 hneg_u
        by_cases hdd : d = d_neg
        · subst hdd
          exact hAll_Dneg u ⟨hu1, hdist_uz, hneg_u⟩
        · exfalso
          exact Set.disjoint_left.mp (hTriDisj d hd d_neg hd_neg hdd)
            hu_open_d (hOpenSubTri d_neg hu_op_n)
      · exfalso
        have hu_inter : u ∈ annTriSet d_pos ∩ annTriSet d_neg := hDB.2.2.2 hzero_u
        by_cases hdd : d = d_pos
        · subst hdd
          exact Set.disjoint_left.mp (hTriDisj d hd d_neg hd_neg hne_dn)
            hu_open_d hu_inter.2
        · exact Set.disjoint_left.mp (hTriDisj d hd d_pos hd_pos hdd)
            hu_open_d hu_inter.1
      · have hu_op_p : u ∈ surfTriOpen d_pos := hDB.2.1 hpos_u
        by_cases hdd : d = d_pos
        · subst hdd
          exact hAll_Dpos u ⟨hu1, hdist_uz, hpos_u⟩
        · exfalso
          exact Set.disjoint_left.mp (hTriDisj d hd d_pos hd_pos hdd)
            hu_open_d (hOpenSubTri d_pos hu_op_p)

  
  obtain ⟨ε_side, hε_side, r_seed, hr_seed, hSeed_nbhd⟩ := hLoc_PZ u_seed hu_seed_Z
  have hPZ_seed : P_Z ε_side u_seed :=
    hSeed_nbhd u_seed hu_seed_Z (by simp [hr_seed])
  have hPZ_all : ∀ z ∈ Z, P_Z ε_side z :=
    hConstSignOnPreconn hPre_Z hExcl_PZ hLoc_PZ u_seed hu_seed_Z ε_side hε_side hPZ_seed

  have hZ_sign : ∀ z ∈ Z, ∀ d ∈ domTris, z ∈ surfTriOpen d → HasSideSign ε_side d z := by
    intro z hz d hd hz_open
    obtain ⟨η, hη, hη_ball⟩ := hPZ_all z hz
    exact (hη_ball z hz.1.1 (by simp [hη])).2 d hd hz_open

  
  refine ⟨ε_side, hε_side, ?_⟩
  intro d hd u_star hu_star hfu_star
  have hu_star_mid : u_star ∈ annModelMid := hTriSubMid d hd (hOpenSubTri d hu_star)
  have hfu_star_OU : f_ann u_star ∈ O_U := by
    change f_ann u_star ∈ {y : R3 | ∀ i : Fin 3, |y i - f_ann u₀ i| < ρ}
    rwa [← hOpen₀]
  obtain ⟨hu_star_1, hu_star_0, hu_star_2⟩ :=
    hPre_sq u_star hu_star_mid (fun i => le_of_lt (hfu_star_OU i))
  have hu_star_sq : u_star ∈ {u : R3 | u 1 = 0 ∧ |u 0 - u₀ 0| ≤ δ₀ ∧ |u 2 - u₀ 2| ≤ δ₀} :=
    ⟨hu_star_1, le_of_lt hu_star_0, le_of_lt hu_star_2⟩
  have hu₀_d : u₀ ∈ annTriSet d := by
    by_contra hu₀_not
    exact Set.disjoint_left.mp (hSq_disj d hd hu₀_not) hu_star_sq (hOpenSubTri d hu_star)

  let t₀ : ℝ := δ₁ / (2 * δ₀)
  have ht₀_pos : 0 < t₀ := div_pos hδ₁_pos (by linarith)
  have ht₀_le1 : t₀ ≤ 1 := by
    dsimp only [t₀]
    rw [div_le_one (by linarith)]
    linarith
  let u_in : R3 := (1 - t₀) • u₀ + t₀ • u_star
  have hu_in_open : u_in ∈ surfTriOpen d :=
    (hTriProps d hd).2.2 u₀ hu₀_d u_star hu_star t₀ ⟨ht₀_pos, ht₀_le1⟩
  have hu_in_Z : u_in ∈ Z := by
    refine ⟨⟨?_, ?_, ?_⟩, (hTriProps d hd).2.1 u_in hu_in_open⟩
    · simp [u_in, hu₀.2.2.2, hu_star_1]
    · have hc : u_in 0 - u₀ 0 = t₀ * (u_star 0 - u₀ 0) := by
        dsimp only [u_in]; simp; ring
      rw [hc, abs_mul, abs_of_pos ht₀_pos]
      have hle : t₀ * |u_star 0 - u₀ 0| ≤ t₀ * δ₀ :=
        mul_le_mul_of_nonneg_left (le_of_lt hu_star_0) (le_of_lt ht₀_pos)
      have hval : t₀ * δ₀ = δ₁ / 2 := by
        dsimp only [t₀]; field_simp [ne_of_gt hδ₀]
      linarith
    · have hc : u_in 2 - u₀ 2 = t₀ * (u_star 2 - u₀ 2) := by
        dsimp only [u_in]; simp; ring
      rw [hc, abs_mul, abs_of_pos ht₀_pos]
      have hle : t₀ * |u_star 2 - u₀ 2| ≤ t₀ * δ₀ :=
        mul_le_mul_of_nonneg_left (le_of_lt hu_star_2) (le_of_lt ht₀_pos)
      have hval : t₀ * δ₀ = δ₁ / 2 := by
        dsimp only [t₀]; field_simp [ne_of_gt hδ₀]
      linarith

  let S_ray : Set R3 := segment ℝ u_in u_star
  have hRay_props : ∀ u ∈ S_ray, u ∈ surfTriOpen d ∧ f_ann u ∈ Ψ₀ '' openCube3 1 := by
    intro u hu_seg
    dsimp only [S_ray] at hu_seg
    rw [segment_eq_image] at hu_seg
    rcases hu_seg with ⟨α, ⟨hα0, hα1⟩, rfl⟩
    let t : ℝ := (1 - α) * t₀ + α
    have ht_pos : 0 < t := by
      have h1 : (1 - α) * t₀ + α * t₀ ≤ t := by
        dsimp only [t]
        nlinarith
      have h2 : (1 - α) * t₀ + α * t₀ = t₀ := by ring
      linarith
    have ht_le1 : t ≤ 1 := by
      dsimp only [t]
      nlinarith
    have hEq_u : (1 - α) • u_in + α • u_star = (1 - t) • u₀ + t • u_star := by
      dsimp only [u_in, t]
      module
    dsimp only
    rw [hEq_u]
    have hu_op : (1 - t) • u₀ + t • u_star ∈ surfTriOpen d :=
      (hTriProps d hd).2.2 u₀ hu₀_d u_star hu_star t ⟨ht_pos, ht_le1⟩
    refine ⟨hu_op, ?_⟩
    rw [hOpen₀]
    obtain ⟨A_d, hEq_Ad⟩ := hPA_f.2.2.2 d hd
    have hfu_eq : f_ann ((1 - t) • u₀ + t • u_star) = (1 - t) • y₀ + t • f_ann u_star := by
      rw [hEq_Ad (hOpenSubTri d hu_op),
        ← AffineMap.lineMap_apply_module u₀ u_star t,
        AffineMap.apply_lineMap,
        AffineMap.lineMap_apply_module,
        ← hEq_Ad hu₀_d, ← hEq_Ad (hOpenSubTri d hu_star)]
    intro i
    rw [hfu_eq]
    have hcoord : ((1 - t) • y₀ + t • f_ann u_star) i - y₀ i = t * (f_ann u_star i - y₀ i) := by
      simp; ring
    rw [hcoord, abs_mul, abs_of_pos ht_pos]
    have hlt_i : |f_ann u_star i - y₀ i| < ρ := hfu_star_OU i
    nlinarith [abs_nonneg (f_ann u_star i - y₀ i)]

  have hSide_uin : HasSideSign ε_side d u_in :=
    hZ_sign u_in hu_in_Z d hd hu_in_open
  have hSide_ustar : HasSideSign ε_side d u_star := by
    refine hConstSignOnPreconn (P := fun ε u => HasSideSign ε d u)
      (convex_segment u_in u_star).isPreconnected
      (fun u _ => hExcl_SideSign d hd u) ?_
      u_in (left_mem_segment ℝ u_in u_star) ε_side hε_side hSide_uin
      u_star (right_mem_segment ℝ u_in u_star)
    intro u hu_ray
    obtain ⟨hu_op, hfu_op⟩ := hRay_props u hu_ray
    obtain ⟨ε_u, hε_u, r_u, hr_u, hNb_u⟩ := hLoc_SingleTri d hd u hu_op hfu_op
    exact ⟨ε_u, hε_u, r_u, hr_u, fun u' hu'_ray hlt => hNb_u u' (hRay_props u' hu'_ray).1 hlt⟩

  exact hSide_ustar


theorem interior_tri_surf_link_cube_charts (hTK : PAOrientedToolkitProp)
    (σ_ori : ℝ) (domTris : List AnnTri3) (f_ann : R3 → R3)
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (hPA_f : IsPAOnTriSurf domTris annModelMid f_ann)
    (hInj_f : Set.InjOn f_ann annModelMid) :
    HasAlignedSurfCubeCharts σ_ori domTris f_ann :=
by
  intro u₀ hu₀ hLo hHi O_amb hOpen_amb hy₀_amb
  obtain ⟨δ₀, ρ, V_γ, hδ₀, hρ, hU_sub, hSsq_sub, hSsq_disj, hSimp_γ, hBdry_γ, hCone, hPre_sq⟩ :=
    interior_surf_conical_cube_link_loop domTris f_ann hPA_f hInj_f u₀ hu₀ hLo hHi
      O_amb hOpen_amb hy₀_amb
  let y₀ : R3 := f_ann u₀
  let U : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ}
  obtain ⟨α_hat, α_hat_inv, hHomeo_α, hZero_α, hOpen_α, hSlice_α⟩ :=
    cube_bdry_simple_loop_homogenized_cone_chart hTK V_γ hSimp_γ hBdry_γ
  have hPA_post : ∀ {X : Set R3} {G : R3 → R3} (B : R3 →ᵃ[ℝ] R3),
      IsPiecewiseAffineMapOn X G → IsPiecewiseAffineMapOn X (fun x => B (G x)) := by
    rintro X G B ⟨hCont_G, cells, hPart, hAff_G⟩
    refine ⟨B.continuous_of_finiteDimensional.comp_continuousOn hCont_G, cells, hPart, ?_⟩
    intro H hH
    rcases hAff_G H hH with ⟨A_H, hEq_H⟩
    refine ⟨B.comp A_H, fun x hx => ?_⟩
    change B (G x) = (B.comp A_H) x
    rw [AffineMap.comp_apply, hEq_H hx]
  have hPA_pre : ∀ {X : Set R3} {G : R3 → R3} (A A_inv : R3 →ᵃ[ℝ] R3),
      (∀ x : R3, A_inv (A x) = x) →
      (∀ y : R3, A (A_inv y) = y) →
      IsPiecewiseAffineMapOn X G →
      IsPiecewiseAffineMapOn (A '' X) (fun y => G (A_inv y)) := by
    rintro X G A A_inv hLeft hRight ⟨hCont_G, cells, ⟨hNonempty, hDisj, hX_eq⟩, hAff_G⟩
    let hHomeo_A : R3 ≃ₜ R3 := {
      toFun := A
      invFun := A_inv
      left_inv := hLeft
      right_inv := hRight
      continuous_toFun := A.continuous_of_finiteDimensional
      continuous_invFun := A_inv.continuous_of_finiteDimensional
    }
    let pushCell : PolyCell3 → PolyCell3 := fun H =>
      H.map (fun p => (LinearMap.adjoint A_inv.linear p.1, p.2 - inner ℝ p.1 (A_inv 0)))
    have hAff_decomp : ∀ y : R3, A_inv y = A_inv.linear y + A_inv 0 := by
      intro y
      have h := A_inv.map_vadd 0 y
      simpa [vadd_eq_add, add_comm] using h
    have hCell_eq : ∀ H : PolyCell3, polyCellSet (pushCell H) = A '' polyCellSet H := by
      intro H
      ext y
      constructor
      · intro hy
        refine ⟨A_inv y, ?_, hRight y⟩
        intro p hp
        have hy_p := hy (LinearMap.adjoint A_inv.linear p.1, p.2 - inner ℝ p.1 (A_inv 0))
          (List.mem_map.mpr ⟨p, hp, rfl⟩)
        dsimp only at hy_p
        rw [LinearMap.adjoint_inner_left] at hy_p
        rw [hAff_decomp y, inner_add_right]
        linarith
      · rintro ⟨x, hx, rfl⟩ q hq
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        dsimp only
        rw [LinearMap.adjoint_inner_left]
        have hx_p : inner ℝ p.1 (A_inv (A x)) ≤ p.2 := by
          rw [hLeft x]
          exact hx p hp
        rw [hAff_decomp (A x), inner_add_right] at hx_p
        linarith
    have hInt_eq : ∀ H : PolyCell3,
        interior (polyCellSet (pushCell H)) = A '' interior (polyCellSet H) := by
      intro H
      rw [hCell_eq H]
      exact (hHomeo_A.image_interior (polyCellSet H)).symm
    refine ⟨hCont_G.comp A_inv.continuous_of_finiteDimensional.continuousOn ?_, cells.map pushCell,
      ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro y ⟨x, hx, rfl⟩
      rw [hLeft x]
      exact hx
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
      rw [hInt_eq H]
      exact (hNonempty H hH).image A
    · intro i j hij
      have hi_lt : i.val < cells.length := by simpa using i.isLt
      have hj_lt : j.val < cells.length := by simpa using j.isLt
      have hij' : (⟨i.val, hi_lt⟩ : Fin cells.length) ≠ ⟨j.val, hj_lt⟩ := by
        intro hEq
        apply hij
        ext
        exact congrArg (fun k : Fin cells.length => k.val) hEq
      have hD := hDisj ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ hij'
      change Disjoint (interior (polyCellSet ((cells.map pushCell)[i.val]'i.isLt)))
        (interior (polyCellSet ((cells.map pushCell)[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map, hInt_eq, hInt_eq]
      exact Set.disjoint_image_of_injective hHomeo_A.injective hD
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hX_eq] at hx
        rcases hx with ⟨H, hH, hxH⟩
        refine ⟨pushCell H, List.mem_map.mpr ⟨H, hH, rfl⟩, ?_⟩
        rw [hCell_eq H]
        exact ⟨x, hxH, rfl⟩
      · rintro ⟨H', hH', hyH'⟩
        rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
        rw [hCell_eq H] at hyH'
        rcases hyH' with ⟨x, hxH, rfl⟩
        refine ⟨x, ?_, rfl⟩
        rw [hX_eq]
        exact ⟨H, hH, hxH⟩
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
      rcases hAff_G H hH with ⟨A_H, hEq_H⟩
      refine ⟨A_H.comp A_inv, fun y hy => ?_⟩
      rw [hCell_eq H] at hy
      rcases hy with ⟨x, hxH, rfl⟩
      change G (A_inv (A x)) = (A_H.comp A_inv) (A x)
      rw [AffineMap.comp_apply, hLeft x, hEq_H hxH]
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
  have hρ_inv_pos : 0 < ρ⁻¹ := inv_pos.mpr hρ
  let scaleFwd : R3 →ᵃ[ℝ] R3 :=
    (ρ • (LinearMap.id : R3 →ₗ[ℝ] R3)).toAffineMap + AffineMap.const ℝ R3 y₀
  let scaleInv : R3 →ᵃ[ℝ] R3 :=
    (ρ⁻¹ • (LinearMap.id : R3 →ₗ[ℝ] R3)).toAffineMap + AffineMap.const ℝ R3 (-(ρ⁻¹ • y₀))
  have hScaleFwd_apply : ∀ z : R3, scaleFwd z = y₀ + ρ • z := by
    intro z
    change ρ • z + y₀ = y₀ + ρ • z
    exact add_comm _ _
  have hScaleInv_apply : ∀ y : R3, scaleInv y = ρ⁻¹ • (y - y₀) := by
    intro y
    change ρ⁻¹ • y + -(ρ⁻¹ • y₀) = ρ⁻¹ • (y - y₀)
    rw [← sub_eq_add_neg, ← smul_sub]
  have hScale_left : ∀ z : R3, scaleInv (scaleFwd z) = z := by
    intro z
    rw [hScaleFwd_apply, hScaleInv_apply, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρ_ne,
      one_smul]
  have hScale_right : ∀ y : R3, scaleFwd (scaleInv y) = y := by
    intro y
    rw [hScaleInv_apply, hScaleFwd_apply, smul_smul, mul_inv_cancel₀ hρ_ne, one_smul,
      add_sub_cancel]
  have hMaps_scaleFwd : Set.MapsTo scaleFwd (closedCube3 1) U := by
    intro z hz i
    rw [hScaleFwd_apply]
    have hcoord : (y₀ + ρ • z) i - y₀ i = ρ * z i := by simp
    rw [hcoord, abs_mul, abs_of_pos hρ]
    calc ρ * |z i| ≤ ρ * 1 := mul_le_mul_of_nonneg_left (hz i) (le_of_lt hρ)
      _ = ρ := mul_one ρ
  have hMaps_scaleInv : Set.MapsTo scaleInv U (closedCube3 1) := by
    intro y hy i
    rw [hScaleInv_apply]
    have hcoord : (ρ⁻¹ • (y - y₀)) i = ρ⁻¹ * (y i - y₀ i) := by simp
    rw [hcoord, abs_mul, abs_of_pos hρ_inv_pos]
    calc ρ⁻¹ * |y i - y₀ i| ≤ ρ⁻¹ * ρ := mul_le_mul_of_nonneg_left (hy i) (le_of_lt hρ_inv_pos)
      _ = 1 := inv_mul_cancel₀ hρ_ne
  have hScaleFwd_cube : scaleFwd '' closedCube3 1 = U := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hMaps_scaleFwd hz
    · intro hy
      exact ⟨scaleInv y, hMaps_scaleInv hy, hScale_right y⟩
  have hScaleFwd_open : scaleFwd '' openCube3 1 = {y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩ i
      rw [hScaleFwd_apply]
      have hcoord : (y₀ + ρ • z) i - y₀ i = ρ * z i := by simp
      rw [hcoord, abs_mul, abs_of_pos hρ]
      calc ρ * |z i| < ρ * 1 := mul_lt_mul_of_pos_left (hz i) hρ
        _ = ρ := mul_one ρ
    · intro hy
      refine ⟨scaleInv y, ?_, hScale_right y⟩
      intro i
      rw [hScaleInv_apply]
      have hcoord : (ρ⁻¹ • (y - y₀)) i = ρ⁻¹ * (y i - y₀ i) := by simp
      rw [hcoord, abs_mul, abs_of_pos hρ_inv_pos]
      calc ρ⁻¹ * |y i - y₀ i| < ρ⁻¹ * ρ := mul_lt_mul_of_pos_left (hy i) hρ_inv_pos
        _ = 1 := inv_mul_cancel₀ hρ_ne
  let Ψ₀ : R3 → R3 := fun x => scaleFwd (α_hat x)
  let Ψ₀_inv : R3 → R3 := fun y => α_hat_inv (scaleInv y)
  have hPA_Ψ₀ : IsPiecewiseAffineMapOn (closedCube3 1) Ψ₀ :=
    hPA_post scaleFwd hHomeo_α.1
  have hPA_Ψ₀_inv : IsPiecewiseAffineMapOn U Ψ₀_inv := by
    have hPA_img : IsPiecewiseAffineMapOn (scaleFwd '' closedCube3 1) Ψ₀_inv :=
      hPA_pre scaleFwd scaleInv hScale_left hScale_right hHomeo_α.2.1
    rwa [hScaleFwd_cube] at hPA_img
  have hHomeo₀ : IsPLHomeoOn (closedCube3 1) U Ψ₀ Ψ₀_inv := by
    refine ⟨hPA_Ψ₀, hPA_Ψ₀_inv, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact hMaps_scaleFwd (hHomeo_α.2.2.1 hx)
    · intro y hy
      exact hHomeo_α.2.2.2.1 (hMaps_scaleInv hy)
    · intro x hx
      change α_hat_inv (scaleInv (scaleFwd (α_hat x))) = x
      rw [hScale_left, hHomeo_α.2.2.2.2.1 x hx]
    · intro y hy
      change scaleFwd (α_hat (α_hat_inv (scaleInv y))) = y
      rw [hHomeo_α.2.2.2.2.2 (scaleInv y) (hMaps_scaleInv hy), hScale_right]
  have hOpen₀ : Ψ₀ '' openCube3 1 = {y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ} := by
    change (scaleFwd ∘ α_hat) '' openCube3 1 = _
    rw [Set.image_comp, hOpen_α, hScaleFwd_open]
  have hSurf₀ : U ∩ (f_ann '' annModelMid) = Ψ₀ '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} := by
    change U ∩ (f_ann '' annModelMid) = (scaleFwd ∘ α_hat) '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0}
    rw [Set.image_comp, hSlice_α, hCone]
    ext y
    constructor
    · rintro ⟨s, hs, q, hq, rfl⟩
      refine ⟨s • q, ⟨s, hs, q, hq, rfl⟩, ?_⟩
      rw [hScaleFwd_apply, smul_smul]
    · rintro ⟨_, ⟨s, hs, q, hq, rfl⟩, rfl⟩
      exact ⟨s, hs, q, hq, by rw [hScaleFwd_apply, smul_smul]⟩
  obtain ⟨ε_side, hε_side, hAlign₀⟩ :=
    conical_chart_normal_sector_alignment hTK σ_ori domTris f_ann hσ_ori hPA_f hInj_f
      u₀ δ₀ ρ Ψ₀ Ψ₀_inv hδ₀ hρ hu₀
      (fun u hu => (hSsq_sub hu).1) hSsq_disj hPre_sq hHomeo₀ hOpen₀ hSurf₀
  have hε_sq : ε_side * ε_side = 1 := by
    rcases hε_side with rfl | rfl <;> norm_num
  have hε_abs : |ε_side| = 1 := by
    rcases hε_side with rfl | rfl <;> norm_num
  have hε_ne : ε_side ≠ 0 := by
    rcases hε_side with rfl | rfl <;> norm_num
  let flipLin : R3 →ₗ[ℝ] R3 := {
    toFun := fun x => BraidClosure.mkR3 (x 0) (ε_side * x 1) (x 2)
    map_add' := fun x y => by
      ext i
      fin_cases i
      · simp [BraidClosure.mkR3]
      · simp [BraidClosure.mkR3]; ring
      · simp [BraidClosure.mkR3]
    map_smul' := fun r x => by
      ext i
      fin_cases i
      · simp [BraidClosure.mkR3]
      · simp [BraidClosure.mkR3]; ring
      · simp [BraidClosure.mkR3]
  }
  let flipY : R3 →ᵃ[ℝ] R3 := flipLin.toAffineMap
  have hFlip_coord0 : ∀ x : R3, (flipY x) 0 = x 0 := fun x => by simp [flipY, flipLin, BraidClosure.mkR3]
  have hFlip_coord1 : ∀ x : R3, (flipY x) 1 = ε_side * x 1 := fun x => by simp [flipY, flipLin, BraidClosure.mkR3]
  have hFlip_coord2 : ∀ x : R3, (flipY x) 2 = x 2 := fun x => by simp [flipY, flipLin, BraidClosure.mkR3]
  have hFlip_inv : ∀ x : R3, flipY (flipY x) = x := by
    intro x
    ext i
    fin_cases i
    · change (flipY (flipY x)) 0 = x 0
      rw [hFlip_coord0, hFlip_coord0]
    · change (flipY (flipY x)) 1 = x 1
      rw [hFlip_coord1, hFlip_coord1, ← mul_assoc, hε_sq, one_mul]
    · change (flipY (flipY x)) 2 = x 2
      rw [hFlip_coord2, hFlip_coord2]
  have hFlip_zero : flipY 0 = 0 := by
    change flipLin 0 = 0
    exact flipLin.map_zero
  have hFlip_maps_cube : Set.MapsTo flipY (closedCube3 1) (closedCube3 1) := by
    intro x hx i
    fin_cases i
    · change |(flipY x) 0| ≤ 1
      rw [hFlip_coord0]; exact hx 0
    · change |(flipY x) 1| ≤ 1
      rw [hFlip_coord1, abs_mul, hε_abs, one_mul]; exact hx 1
    · change |(flipY x) 2| ≤ 1
      rw [hFlip_coord2]; exact hx 2
  have hFlip_cube : flipY '' closedCube3 1 = closedCube3 1 := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hFlip_maps_cube hz
    · intro hx
      exact ⟨flipY x, hFlip_maps_cube hx, hFlip_inv x⟩
  have hFlip_maps_open : Set.MapsTo flipY (openCube3 1) (openCube3 1) := by
    intro x hx i
    fin_cases i
    · change |(flipY x) 0| < 1
      rw [hFlip_coord0]; exact hx 0
    · change |(flipY x) 1| < 1
      rw [hFlip_coord1, abs_mul, hε_abs, one_mul]; exact hx 1
    · change |(flipY x) 2| < 1
      rw [hFlip_coord2]; exact hx 2
  have hFlip_open : flipY '' openCube3 1 = openCube3 1 := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hFlip_maps_open hz
    · intro hx
      exact ⟨flipY x, hFlip_maps_open hx, hFlip_inv x⟩
  have hFlip_slice : flipY '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} =
      {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} := by
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hz1⟩, rfl⟩
      exact ⟨hFlip_maps_cube hz, by rw [hFlip_coord1, hz1, mul_zero]⟩
    · rintro ⟨hx, hx1⟩
      refine ⟨flipY x, ⟨hFlip_maps_cube hx, ?_⟩, hFlip_inv x⟩
      rw [hFlip_coord1, hx1, mul_zero]
  have hFlip_pos : flipY '' {x : R3 | x ∈ openCube3 1 ∧ 0 < x 1} =
      {z : R3 | z ∈ openCube3 1 ∧ 0 < ε_side * z 1} := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hx1⟩, rfl⟩
      refine ⟨hFlip_maps_open hx, ?_⟩
      rw [hFlip_coord1, ← mul_assoc, hε_sq, one_mul]
      exact hx1
    · rintro ⟨hz, hz1⟩
      refine ⟨flipY z, ⟨hFlip_maps_open hz, ?_⟩, hFlip_inv z⟩
      rwa [hFlip_coord1]
  have hFlip_neg : flipY '' {x : R3 | x ∈ openCube3 1 ∧ x 1 < 0} =
      {z : R3 | z ∈ openCube3 1 ∧ ε_side * z 1 < 0} := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hx1⟩, rfl⟩
      refine ⟨hFlip_maps_open hx, ?_⟩
      rw [hFlip_coord1, ← mul_assoc, hε_sq, one_mul]
      exact hx1
    · rintro ⟨hz, hz1⟩
      refine ⟨flipY z, ⟨hFlip_maps_open hz, ?_⟩, hFlip_inv z⟩
      rwa [hFlip_coord1]
  let Ψ : R3 → R3 := fun x => Ψ₀ (flipY x)
  let Ψ_inv : R3 → R3 := fun y => flipY (Ψ₀_inv y)
  have hPA_Ψ : IsPiecewiseAffineMapOn (closedCube3 1) Ψ := by
    have hPA_img : IsPiecewiseAffineMapOn (flipY '' closedCube3 1) Ψ :=
      hPA_pre flipY flipY hFlip_inv hFlip_inv hHomeo₀.1
    rwa [hFlip_cube] at hPA_img
  have hPA_Ψ_inv : IsPiecewiseAffineMapOn U Ψ_inv :=
    hPA_post flipY hHomeo₀.2.1
  have hHomeo : IsPLHomeoOn (closedCube3 1) U Ψ Ψ_inv := by
    refine ⟨hPA_Ψ, hPA_Ψ_inv, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact hHomeo₀.2.2.1 (hFlip_maps_cube hx)
    · intro y hy
      exact hFlip_maps_cube (hHomeo₀.2.2.2.1 hy)
    · intro x hx
      change flipY (Ψ₀_inv (Ψ₀ (flipY x))) = x
      rw [hHomeo₀.2.2.2.2.1 (flipY x) (hFlip_maps_cube hx), hFlip_inv]
    · intro y hy
      change Ψ₀ (flipY (flipY (Ψ₀_inv y))) = y
      rw [hFlip_inv, hHomeo₀.2.2.2.2.2 y hy]
  have hSurf_Ψ : U ∩ (f_ann '' annModelMid) = Ψ '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} := by
    change U ∩ (f_ann '' annModelMid) = (Ψ₀ ∘ flipY) '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0}
    rw [Set.image_comp, hFlip_slice, ← hSurf₀]
  have hOpen_Ψ : Ψ '' openCube3 1 = Ψ₀ '' openCube3 1 := by
    change (Ψ₀ ∘ flipY) '' openCube3 1 = Ψ₀ '' openCube3 1
    rw [Set.image_comp, hFlip_open]
  refine ⟨U, Ψ, Ψ_inv, hU_sub, ?_, hHomeo, hSurf_Ψ, ?_, ?_⟩
  · change scaleFwd (α_hat (flipY 0)) = y₀
    rw [hFlip_zero, hZero_α, hScaleFwd_apply, smul_zero, add_zero]
  · rw [← hSurf_Ψ]
    rintro y ⟨hyU, u, hu_mid, rfl⟩
    obtain ⟨hu1, hu0_lt, hu2_lt⟩ := hPre_sq u hu_mid hyU
    have hu_Ssq : u ∈ {u : R3 | u 1 = 0 ∧ |u 0 - u₀ 0| ≤ δ₀ ∧ |u 2 - u₀ 2| ≤ δ₀} :=
      ⟨hu1, le_of_lt hu0_lt, le_of_lt hu2_lt⟩
    exact ⟨u, hSsq_sub hu_Ssq, rfl⟩
  · intro d hd u_star hu_star hfu_in A_d hEq_Ad
    rw [hOpen_Ψ] at hfu_in
    obtain ⟨δ_n, hδ_n, hRay⟩ := hAlign₀ d hd u_star hu_star hfu_in A_d hEq_Ad
    refine ⟨δ_n, hδ_n, ?_⟩
    intro s hs
    obtain ⟨hPos, hNeg⟩ := hRay s hs
    have hPos_Ψ : Ψ '' {x : R3 | x ∈ openCube3 1 ∧ 0 < x 1} =
        Ψ₀ '' {z : R3 | z ∈ openCube3 1 ∧ 0 < ε_side * z 1} := by
      change (Ψ₀ ∘ flipY) '' {x : R3 | x ∈ openCube3 1 ∧ 0 < x 1} = _
      rw [Set.image_comp, hFlip_pos]
    have hNeg_Ψ : Ψ '' {x : R3 | x ∈ openCube3 1 ∧ x 1 < 0} =
        Ψ₀ '' {z : R3 | z ∈ openCube3 1 ∧ ε_side * z 1 < 0} := by
      change (Ψ₀ ∘ flipY) '' {x : R3 | x ∈ openCube3 1 ∧ x 1 < 0} = _
      rw [Set.image_comp, hFlip_neg]
    rw [hPos_Ψ, hNeg_Ψ]
    exact ⟨hPos, hNeg⟩


theorem ann_mid_radial_confinement_and_miter_partition (V_out O_sub : Set R3)
    (β_out β_in Φ_col f_ann : R3 → R3)
    (c : ℝ)
    (K : List AnnTri3)
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hSurf : IsCollarAlignedSurf (annSubShell V_out O_sub Φ_col) β_out β_in Φ_col c K)
    (hInj_f : Set.InjOn f_ann annModelMid)
    (hImg_f : f_ann '' annModelMid = annSurfCarrier K)
    (hOut_f : ∀ u ∈ annModelMid, 57 / 128 ≤ plTorusDist u →
      f_ann u = β_out (BraidClosure.mkR3 (u 0) c (u 2)))
    (hIn_f : ∀ v ∈ annModelMid, plTorusDist v ≤ 39 / 128 →
      f_ann v = β_in (BraidClosure.mkR3 (v 0) c (v 2))) :
    (∀ (x : R3) (y₁ : ℝ), max (|x 0 - 2|) (|x 2|) ≤ 1 / 2 → |y₁| ≤ 5 / 16 →
      3 / 2 ≤ x 0 ∧ plTorusDist (BraidClosure.mkR3 (x 0) y₁ (x 2)) = max (|x 0 - 2|) (|x 2|)) ∧
    (∀ r_a r_b : ℝ, 0 < r_a → r_a < r_b →
      IsClosed (cecc_ann2DClosed r_a r_b) ∧
      IsCompact (chartSlice (cecc_ann2DClosed r_a r_b) (-1) 1) ∧
      ∀ t₁ t₂ : ℝ, t₁ < t₂ →
        ∃ cells : List PolyCell3,
          IsPolyCellPartition (chartSlice (cecc_ann2DClosed r_a r_b) t₁ t₂) cells) ∧
    (∀ u ∈ annModelMid, 39 / 128 < plTorusDist u → plTorusDist u < 57 / 128 →
      39 / 128 < plTorusDist (Φ_col (f_ann u)) ∧ plTorusDist (Φ_col (f_ann u)) < 57 / 128) ∧
    (∀ u ∈ annModelMid, 19 / 64 < plTorusDist u → plTorusDist u < 29 / 64 →
      19 / 64 < plTorusDist (Φ_col (f_ann u)) ∧ plTorusDist (Φ_col (f_ann u)) < 29 / 64) ∧
    (∀ u ∈ annModelMid, 153 / 512 ≤ plTorusDist u → plTorusDist u ≤ 231 / 512 →
      305 / 1024 < plTorusDist (Φ_col (f_ann u)) ∧ plTorusDist (Φ_col (f_ann u)) < 463 / 1024) :=
by
  have hMk0 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 0 = a := by
    intro a b d; simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 1 = b := by
    intro a b d; simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 2 = d := by
    intro a b d; simp [BraidClosure.mkR3]

  have hConj1 : ∀ (x : R3) (y₁ : ℝ), max (|x 0 - 2|) (|x 2|) ≤ 1 / 2 → |y₁| ≤ 5 / 16 →
      3 / 2 ≤ x 0 ∧ plTorusDist (BraidClosure.mkR3 (x 0) y₁ (x 2)) = max (|x 0 - 2|) (|x 2|) := by
    intro x y₁ hmax hy₁
    have h1 : |x 0 - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hmax
    have hx0_ge : 3 / 2 ≤ x 0 := by linarith [(abs_le.mp h1).1]
    have hx0_abs : |x 0| = x 0 := abs_of_nonneg (by linarith)
    have hmax_xy : max (|x 0|) (|y₁|) = x 0 := by
      rw [hx0_abs]
      exact max_eq_left (by linarith)
    refine ⟨hx0_ge, ?_⟩
    unfold plTorusDist
    rw [hMk0, hMk1, hMk2, hmax_xy]

  have hSliceRad : ∀ w : R3, 0 ≤ w 0 → |w 1| ≤ 5 / 16 → plTorusDist w ≤ 1 / 2 →
      3 / 2 ≤ w 0 ∧ plTorusDist w = max (|w 0 - 2|) (|w 2|) := by
    intro w hw0 hw1 hwd
    have h1 : |max (|w 0|) (|w 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hwd
    have hm_ge : 3 / 2 ≤ max (|w 0|) (|w 1|) := by linarith [(abs_le.mp h1).1]
    have hw0_abs_ge : 3 / 2 ≤ |w 0| := by
      rcases le_max_iff.mp hm_ge with h0 | h1'
      · exact h0
      · linarith
    have hw0_abs : |w 0| = w 0 := abs_of_nonneg hw0
    have hw0_ge : 3 / 2 ≤ w 0 := by linarith
    have hmax_w : max (|w 0|) (|w 1|) = w 0 := by
      rw [hw0_abs]
      exact max_eq_left (by linarith)
    refine ⟨hw0_ge, ?_⟩
    unfold plTorusDist
    rw [hmax_w]

  have hMidRad : ∀ u ∈ annModelMid,
      3 / 2 ≤ u 0 ∧ plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
    intro u hu
    have hu0 : 0 ≤ u 0 := hu.1.2.1
    have hu1 : u 1 = 0 := hu.2.2.2
    have hu1_abs : |u 1| ≤ 5 / 16 := by rw [hu1]; norm_num
    have hud_le : plTorusDist u ≤ 1 / 2 := by linarith [hu.2.2.1]
    exact hSliceRad u hu0 hu1_abs hud_le

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_ρ02 : Continuous (fun x : R3 => max (|x 0 - 2|) (|x 2|)) :=
    (((hCont_coord 0).sub continuous_const).abs).max (hCont_coord 2).abs

  have hSliceIff : ∀ (r_a r_b t₁ t₂ : ℝ) (x : R3),
      x ∈ chartSlice (cecc_ann2DClosed r_a r_b) t₁ t₂ ↔
        r_a ≤ max (|x 0 - 2|) (|x 2|) ∧ max (|x 0 - 2|) (|x 2|) ≤ r_b ∧
        t₁ ≤ x 1 ∧ x 1 ≤ t₂ := by
    intro r_a r_b t₁ t₂ x
    dsimp only [chartSlice, cecc_ann2DClosed]
    change ((r_a ≤ max (|(BraidClosure.mkR3 (x 0) 0 (x 2)) 0 - 2|)
                (|(BraidClosure.mkR3 (x 0) 0 (x 2)) 2|) ∧
              max (|(BraidClosure.mkR3 (x 0) 0 (x 2)) 0 - 2|)
                (|(BraidClosure.mkR3 (x 0) 0 (x 2)) 2|) ≤ r_b ∧
              (BraidClosure.mkR3 (x 0) 0 (x 2)) 1 = 0) ∧
            t₁ ≤ x 1 ∧ x 1 ≤ t₂) ↔ _
    rw [hMk0, hMk1, hMk2]
    tauto

  have hInnerMk : ∀ (a b d : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b d) x = a * x 0 + b * x 1 + d * x 2 := by
    intro a b d x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring

  let boxCell : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → PolyCell3 := fun a₀ b₀ a₁ b₁ a₂ b₂ =>
    [(BraidClosure.mkR3 (-1) 0 0, -a₀), (BraidClosure.mkR3 1 0 0, b₀),
     (BraidClosure.mkR3 0 (-1) 0, -a₁), (BraidClosure.mkR3 0 1 0, b₁),
     (BraidClosure.mkR3 0 0 (-1), -a₂), (BraidClosure.mkR3 0 0 1, b₂)]

  have hMemBox : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) (x : R3),
      x ∈ polyCellSet (boxCell a₀ b₀ a₁ b₁ a₂ b₂) ↔
        a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂ := by
    intro a₀ b₀ a₁ b₁ a₂ b₂ x
    dsimp only [polyCellSet, boxCell]
    change (∀ p ∈ [(BraidClosure.mkR3 (-1) 0 0, -a₀), (BraidClosure.mkR3 1 0 0, b₀),
                   (BraidClosure.mkR3 0 (-1) 0, -a₁), (BraidClosure.mkR3 0 1 0, b₁),
                   (BraidClosure.mkR3 0 0 (-1), -a₂), (BraidClosure.mkR3 0 0 1, b₂)],
              inner ℝ p.1 x ≤ p.2) ↔ _
    simp only [List.forall_mem_cons, hInnerMk]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, _⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        fun _ hp => False.elim (List.not_mem_nil hp)⟩

  have hIntBox : ∀ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ,
      a₀ < b₀ → a₁ < b₁ → a₂ < b₂ →
      (interior (polyCellSet (boxCell a₀ b₀ a₁ b₁ a₂ b₂))).Nonempty := by
    intro a₀ b₀ a₁ b₁ a₂ b₂ h0 h1 h2
    let U : Set R3 :=
      {x : R3 | a₀ < x 0} ∩ ({x : R3 | x 0 < b₀} ∩
      ({x : R3 | a₁ < x 1} ∩ ({x : R3 | x 1 < b₁} ∩
      ({x : R3 | a₂ < x 2} ∩ {x : R3 | x 2 < b₂}))))
    have hOpenU : IsOpen U :=
      (isOpen_lt continuous_const (hCont_coord 0)).inter
        ((isOpen_lt (hCont_coord 0) continuous_const).inter
          ((isOpen_lt continuous_const (hCont_coord 1)).inter
            ((isOpen_lt (hCont_coord 1) continuous_const).inter
              ((isOpen_lt continuous_const (hCont_coord 2)).inter
                (isOpen_lt (hCont_coord 2) continuous_const)))))
    have hSubU : U ⊆ polyCellSet (boxCell a₀ b₀ a₁ b₁ a₂ b₂) := by
      rintro x ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
      exact (hMemBox a₀ b₀ a₁ b₁ a₂ b₂ x).mpr
        ⟨le_of_lt hx0a, le_of_lt hx0b, le_of_lt hx1a, le_of_lt hx1b, le_of_lt hx2a, le_of_lt hx2b⟩
    refine ⟨BraidClosure.mkR3 ((a₀ + b₀) / 2) ((a₁ + b₁) / 2) ((a₂ + b₂) / 2),
      interior_maximal hSubU hOpenU ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change a₀ < (BraidClosure.mkR3 ((a₀ + b₀) / 2) ((a₁ + b₁) / 2) ((a₂ + b₂) / 2)) 0
      rw [hMk0]; linarith
    · change (BraidClosure.mkR3 ((a₀ + b₀) / 2) ((a₁ + b₁) / 2) ((a₂ + b₂) / 2)) 0 < b₀
      rw [hMk0]; linarith
    · change a₁ < (BraidClosure.mkR3 ((a₀ + b₀) / 2) ((a₁ + b₁) / 2) ((a₂ + b₂) / 2)) 1
      rw [hMk1]; linarith
    · change (BraidClosure.mkR3 ((a₀ + b₀) / 2) ((a₁ + b₁) / 2) ((a₂ + b₂) / 2)) 1 < b₁
      rw [hMk1]; linarith
    · change a₂ < (BraidClosure.mkR3 ((a₀ + b₀) / 2) ((a₁ + b₁) / 2) ((a₂ + b₂) / 2)) 2
      rw [hMk2]; linarith
    · change (BraidClosure.mkR3 ((a₀ + b₀) / 2) ((a₁ + b₁) / 2) ((a₂ + b₂) / 2)) 2 < b₂
      rw [hMk2]; linarith

  have hDisjX0 : ∀ {S₁ S₂ : Set R3} (d : ℝ),
      (∀ x ∈ S₁, x 0 ≤ d) →
      (∀ x ∈ S₂, d ≤ x 0) →
      Disjoint (interior S₁) (interior S₂) := by
    intro S₁ S₂ d hS₁ hS₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₁
    let x' : R3 := BraidClosure.mkR3 (x 0 + ε / 2) (x 1) (x 2)
    have hd0 : (x' - x) 0 = ε / 2 := by
      change x' 0 - x 0 = ε / 2
      rw [hMk0]; ring
    have hd1 : (x' - x) 1 = 0 := by
      change x' 1 - x 1 = 0
      rw [hMk1]; ring
    have hd2 : (x' - x) 2 = 0 := by
      change x' 2 - x 2 = 0
      rw [hMk2]; ring
    have hnorm_sq : ‖x' - x‖ ^ 2 = ∑ i : Fin 3, ‖(x' - x).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (x' - x)
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖(x' - x).ofLp 0‖ ^ 2 = |(x' - x) 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖(x' - x).ofLp 1‖ ^ 2 = |(x' - x) 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖(x' - x).ofLp 2‖ ^ 2 = |(x' - x) 2| ^ 2 := by simp [Real.norm_eq_abs]
    rw [h0', h1', h2', hd0, hd1, hd2, abs_of_pos (by linarith), abs_zero] at hnorm_sq
    have hlt_ε : ‖x' - x‖ < ε := by nlinarith [norm_nonneg (x' - x)]
    have hx'_mem : x' ∈ S₁ := by
      refine interior_subset (hBall ?_)
      rw [Metric.mem_ball, dist_eq_norm]
      exact hlt_ε
    have hle_d : x' 0 ≤ d := hS₁ x' hx'_mem
    rw [hMk0] at hle_d
    have hge_d : d ≤ x 0 := hS₂ x (interior_subset hx₂)
    linarith

  have hConj2 : ∀ r_a r_b : ℝ, 0 < r_a → r_a < r_b →
      IsClosed (cecc_ann2DClosed r_a r_b) ∧
      IsCompact (chartSlice (cecc_ann2DClosed r_a r_b) (-1) 1) ∧
      ∀ t₁ t₂ : ℝ, t₁ < t₂ →
        ∃ cells : List PolyCell3,
          IsPolyCellPartition (chartSlice (cecc_ann2DClosed r_a r_b) t₁ t₂) cells := by
    intro r_a r_b hra hrab
    refine ⟨?_, ?_, ?_⟩
    · have hEq : cecc_ann2DClosed r_a r_b =
          {x : R3 | r_a ≤ max (|x 0 - 2|) (|x 2|)} ∩
          ({x : R3 | max (|x 0 - 2|) (|x 2|) ≤ r_b} ∩ {x : R3 | x 1 = 0}) := by
        ext x; simp [cecc_ann2DClosed]
      rw [hEq]
      exact (isClosed_le continuous_const hCont_ρ02).inter
        ((isClosed_le hCont_ρ02 continuous_const).inter
          (isClosed_eq (hCont_coord 1) continuous_const))
    · have hEq : chartSlice (cecc_ann2DClosed r_a r_b) (-1) 1 =
          {x : R3 | r_a ≤ max (|x 0 - 2|) (|x 2|)} ∩
          ({x : R3 | max (|x 0 - 2|) (|x 2|) ≤ r_b} ∩
           ({x : R3 | (-1 : ℝ) ≤ x 1} ∩ {x : R3 | x 1 ≤ 1})) := by
        ext x
        exact hSliceIff r_a r_b (-1) 1 x
      have hClosed : IsClosed (chartSlice (cecc_ann2DClosed r_a r_b) (-1) 1) := by
        rw [hEq]
        exact (isClosed_le continuous_const hCont_ρ02).inter
          ((isClosed_le hCont_ρ02 continuous_const).inter
            ((isClosed_le continuous_const (hCont_coord 1)).inter
              (isClosed_le (hCont_coord 1) continuous_const)))
      let B : ℝ := 2 + r_b
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * B)) hClosed ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      rcases (hSliceIff r_a r_b (-1) 1 x).mp hx with ⟨_, hrb, hx1_lo, hx1_hi⟩
      have hx0_sub : |x 0 - 2| ≤ r_b := le_trans (le_max_left _ _) hrb
      have hx2_abs : |x 2| ≤ r_b := le_trans (le_max_right _ _) hrb
      have hx0_abs : |x 0| ≤ B := abs_le.mpr
        ⟨by dsimp [B]; linarith [(abs_le.mp hx0_sub).1],
         by dsimp [B]; linarith [(abs_le.mp hx0_sub).2]⟩
      have hx1_abs : |x 1| ≤ B := abs_le.mpr
        ⟨by dsimp [B]; linarith, by dsimp [B]; linarith⟩
      have hx2_le_B : |x 2| ≤ B := by dsimp [B]; linarith
      have hB_pos : 0 < B := by dsimp [B]; linarith
      have hsq0 : |x 0| ^ 2 ≤ B ^ 2 := by nlinarith [abs_nonneg (x 0)]
      have hsq1 : |x 1| ^ 2 ≤ B ^ 2 := by nlinarith [abs_nonneg (x 1)]
      have hsq2 : |x 2| ^ 2 ≤ B ^ 2 := by nlinarith [abs_nonneg (x 2)]
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg x]
    · intro t₁ t₂ ht
      let R_W : PolyCell3 := boxCell (2 - r_b) (2 - r_a) t₁ t₂ (-r_b) r_b
      let R_N : PolyCell3 := boxCell (2 - r_a) (2 + r_a) t₁ t₂ r_a r_b
      let R_S : PolyCell3 := boxCell (2 - r_a) (2 + r_a) t₁ t₂ (-r_b) (-r_a)
      let R_E : PolyCell3 := boxCell (2 + r_a) (2 + r_b) t₁ t₂ (-r_b) r_b
      have hWN : Disjoint (interior (polyCellSet R_W)) (interior (polyCellSet R_N)) :=
        hDisjX0 (2 - r_a)
          (fun x hx => ((hMemBox _ _ _ _ _ _ x).mp hx).2.1)
          (fun x hx => ((hMemBox _ _ _ _ _ _ x).mp hx).1)
      have hWS : Disjoint (interior (polyCellSet R_W)) (interior (polyCellSet R_S)) :=
        hDisjX0 (2 - r_a)
          (fun x hx => ((hMemBox _ _ _ _ _ _ x).mp hx).2.1)
          (fun x hx => ((hMemBox _ _ _ _ _ _ x).mp hx).1)
      have hWE : Disjoint (interior (polyCellSet R_W)) (interior (polyCellSet R_E)) :=
        hDisjX0 (2 - r_a)
          (fun x hx => ((hMemBox _ _ _ _ _ _ x).mp hx).2.1)
          (fun x hx => by linarith [((hMemBox _ _ _ _ _ _ x).mp hx).1])
      have hNE : Disjoint (interior (polyCellSet R_N)) (interior (polyCellSet R_E)) :=
        hDisjX0 (2 + r_a)
          (fun x hx => ((hMemBox _ _ _ _ _ _ x).mp hx).2.1)
          (fun x hx => ((hMemBox _ _ _ _ _ _ x).mp hx).1)
      have hSE : Disjoint (interior (polyCellSet R_S)) (interior (polyCellSet R_E)) :=
        hDisjX0 (2 + r_a)
          (fun x hx => ((hMemBox _ _ _ _ _ _ x).mp hx).2.1)
          (fun x hx => ((hMemBox _ _ _ _ _ _ x).mp hx).1)
      have hNS : Disjoint (interior (polyCellSet R_N)) (interior (polyCellSet R_S)) := by
        rw [Set.disjoint_left]
        intro x hxN hxS
        have hN := ((hMemBox _ _ _ _ _ _ x).mp (interior_subset hxN)).2.2.2.2.1
        have hS := ((hMemBox _ _ _ _ _ _ x).mp (interior_subset hxS)).2.2.2.2.2
        linarith
      refine ⟨[R_W, R_N, R_S, R_E], ?_, ?_, ?_⟩
      · intro H hH
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
        rcases hH with rfl | rfl | rfl | rfl
        · exact hIntBox _ _ _ _ _ _ (by linarith) ht (by linarith)
        · exact hIntBox _ _ _ _ _ _ (by linarith) ht hrab
        · exact hIntBox _ _ _ _ _ _ (by linarith) ht (by linarith)
        · exact hIntBox _ _ _ _ _ _ (by linarith) ht (by linarith)
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hWN
        · exact hWS
        · exact hWE
        · exact hWN.symm
        · exact absurd rfl hij
        · exact hNS
        · exact hNE
        · exact hWS.symm
        · exact hNS.symm
        · exact absurd rfl hij
        · exact hSE
        · exact hWE.symm
        · exact hNE.symm
        · exact hSE.symm
        · exact absurd rfl hij
      · ext x
        rw [hSliceIff]
        change _ ↔ ∃ H ∈ [R_W, R_N, R_S, R_E], x ∈ polyCellSet H
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
        constructor
        · rintro ⟨h_lo, h_hi, ht₁, ht₂⟩
          have hx0_sub : |x 0 - 2| ≤ r_b := le_trans (le_max_left _ _) h_hi
          have hx2_abs : |x 2| ≤ r_b := le_trans (le_max_right _ _) h_hi
          rcases abs_le.mp hx0_sub with ⟨hx0_lo, hx0_hi⟩
          rcases abs_le.mp hx2_abs with ⟨hx2_lo, hx2_hi⟩
          rcases le_or_gt r_a (|x 0 - 2|) with h0_big | h0_small
          · rcases le_total (x 0) 2 with hx0_le2 | hx0_ge2
            · left
              have habs : |x 0 - 2| = -(x 0 - 2) := abs_of_nonpos (by linarith)
              exact (hMemBox _ _ _ _ _ _ x).mpr
                ⟨by linarith, by linarith, ht₁, ht₂, hx2_lo, hx2_hi⟩
            · right; right; right
              have habs : |x 0 - 2| = x 0 - 2 := abs_of_nonneg (by linarith)
              exact (hMemBox _ _ _ _ _ _ x).mpr
                ⟨by linarith, by linarith, ht₁, ht₂, hx2_lo, hx2_hi⟩
          · rcases abs_lt.mp h0_small with ⟨hx0_gt, hx0_lt⟩
            have h2_big : r_a ≤ |x 2| := by
              rcases le_max_iff.mp h_lo with h0_ge | h2_ge
              · linarith
              · exact h2_ge
            rcases le_total 0 (x 2) with hx2_nonneg | hx2_nonpos
            · right; left
              have habs2 : |x 2| = x 2 := abs_of_nonneg hx2_nonneg
              exact (hMemBox _ _ _ _ _ _ x).mpr
                ⟨by linarith, by linarith, ht₁, ht₂, by linarith, hx2_hi⟩
            · right; right; left
              have habs2 : |x 2| = -(x 2) := abs_of_nonpos hx2_nonpos
              exact (hMemBox _ _ _ _ _ _ x).mpr
                ⟨by linarith, by linarith, ht₁, ht₂, hx2_lo, by linarith⟩
        · rintro (hW | hN | hS | hE)
          · rcases (hMemBox _ _ _ _ _ _ x).mp hW with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
            refine ⟨le_trans (by linarith [neg_le_abs (x 0 - 2)]) (le_max_left _ _),
              max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨hx2a, hx2b⟩),
              hx1a, hx1b⟩
          · rcases (hMemBox _ _ _ _ _ _ x).mp hN with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
            refine ⟨le_trans (by linarith [le_abs_self (x 2)]) (le_max_right _ _),
              max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, hx2b⟩),
              hx1a, hx1b⟩
          · rcases (hMemBox _ _ _ _ _ _ x).mp hS with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
            refine ⟨le_trans (by linarith [neg_le_abs (x 2)]) (le_max_right _ _),
              max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨hx2a, by linarith⟩),
              hx1a, hx1b⟩
          · rcases (hMemBox _ _ _ _ _ _ x).mp hE with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
            refine ⟨le_trans (by linarith [le_abs_self (x 0 - 2)]) (le_max_left _ _),
              max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨hx2a, hx2b⟩),
              hx1a, hx1b⟩

  have hc : c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) := hSurf.1
  have hc_abs : |c| ≤ 5 / 16 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  obtain ⟨δ_col, hδ_pos, hδ_le, hCol_out, hCol_in⟩ := hSurf.2.2.2.2.2.2.1

  have hEndOut : ∀ u ∈ annModelMid, 57 / 128 ≤ plTorusDist u →
      plTorusDist (Φ_col (f_ann u)) = plTorusDist u := by
    intro u hu h57
    have hu_rad : plTorusDist u = max (|u 0 - 2|) (|u 2|) := (hMidRad u hu).2
    have hu_le29 : plTorusDist u ≤ 29 / 64 := hu.2.2.1
    let w : R3 := BraidClosure.mkR3 (u 0) c (u 2)
    have hw_dist : plTorusDist w = plTorusDist u := by
      have hd := (hConj1 u c (by linarith) hc_abs).2
      exact hd.trans hu_rad.symm
    have hw_sh : w ∈ plTorusShell (7 / 16) (1 / 2) :=
      ⟨by linarith [hw_dist], by linarith [hw_dist]⟩
    rw [hOut_f u hu h57, hInv_βout w hw_sh, hw_dist]

  have hEndIn : ∀ v ∈ annModelMid, plTorusDist v ≤ 39 / 128 →
      plTorusDist (Φ_col (f_ann v)) = plTorusDist v := by
    intro v hv h39
    have hv_rad : plTorusDist v = max (|v 0 - 2|) (|v 2|) := (hMidRad v hv).2
    have hv_ge19 : 19 / 64 ≤ plTorusDist v := hv.2.1
    let w : R3 := BraidClosure.mkR3 (v 0) c (v 2)
    have hw_dist : plTorusDist w = plTorusDist v := by
      have hd := (hConj1 v c (by linarith) hc_abs).2
      exact hd.trans hv_rad.symm
    have hw_sh : w ∈ plTorusShell (1 / 4) (5 / 16) :=
      ⟨by linarith [hw_dist], by linarith [hw_dist]⟩
    rw [hIn_f v hv h39, hInv_βin w hw_sh, hw_dist]

  have hConj3 : ∀ u ∈ annModelMid, 39 / 128 < plTorusDist u → plTorusDist u < 57 / 128 →
      39 / 128 < plTorusDist (Φ_col (f_ann u)) ∧ plTorusDist (Φ_col (f_ann u)) < 57 / 128 := by
    intro u hu h39_lt hlt_57
    have hf_mem : f_ann u ∈ annSurfCarrier K := by
      rw [← hImg_f]
      exact Set.mem_image_of_mem f_ann hu
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hle : plTorusDist (Φ_col (f_ann u)) ≤ 39 / 128 := not_lt.mp hnot
      have hmem_in : f_ann u ∈
          {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} :=
        ⟨hf_mem, by linarith⟩
      rw [hCol_in] at hmem_in
      rcases hmem_in with ⟨v, ⟨hv_sh0, hv0, hv1⟩, hβv⟩
      have hv_ge19 : 19 / 64 ≤ plTorusDist v := hv_sh0.1
      have hv_le_d : plTorusDist v ≤ 39 / 128 + δ_col := hv_sh0.2
      have hv_sh : v ∈ plTorusShell (1 / 4) (5 / 16) := ⟨by linarith, by linarith⟩
      have hΦv : Φ_col (f_ann u) = v := by rw [← hβv, hInv_βin v hv_sh]
      rw [hΦv] at hle
      have hv1_abs : |v 1| ≤ 5 / 16 := by rw [hv1]; exact hc_abs
      have hv_rad : plTorusDist v = max (|v 0 - 2|) (|v 2|) :=
        (hSliceRad v hv0 hv1_abs (by linarith)).2
      let v' : R3 := BraidClosure.mkR3 (v 0) 0 (v 2)
      have hv'_dist : plTorusDist v' = plTorusDist v := by
        have hd := (hConj1 v 0 (by linarith) (by norm_num)).2
        exact hd.trans hv_rad.symm
      have hv'_mid : v' ∈ annModelMid := by
        refine ⟨⟨⟨by linarith, by linarith⟩, ?_, ?_⟩, by linarith, by linarith, hMk1 _ _ _⟩
        · rw [hMk0]; exact hv0
        · rw [hMk1]; norm_num
      have hv'_mk : BraidClosure.mkR3 (v' 0) c (v' 2) = v := by
        ext i
        fin_cases i <;> simp [v', BraidClosure.mkR3, hv1]
      have hfv' : f_ann v' = f_ann u := by
        rw [hIn_f v' hv'_mid (by linarith), hv'_mk, hβv]
      have hv'_eq : v' = u := hInj_f hv'_mid hu hfv'
      rw [hv'_eq] at hv'_dist
      linarith
    · by_contra hnot
      have hge : 57 / 128 ≤ plTorusDist (Φ_col (f_ann u)) := not_lt.mp hnot
      have hmem_out : f_ann u ∈
          {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} :=
        ⟨hf_mem, by linarith⟩
      rw [hCol_out] at hmem_out
      rcases hmem_out with ⟨w, ⟨hw_sh0, hw0, hw1⟩, hβw⟩
      have hw_ge_d : 57 / 128 - δ_col ≤ plTorusDist w := hw_sh0.1
      have hw_le29 : plTorusDist w ≤ 29 / 64 := hw_sh0.2
      have hw_sh : w ∈ plTorusShell (7 / 16) (1 / 2) := ⟨by linarith, by linarith⟩
      have hΦw : Φ_col (f_ann u) = w := by rw [← hβw, hInv_βout w hw_sh]
      rw [hΦw] at hge
      have hw1_abs : |w 1| ≤ 5 / 16 := by rw [hw1]; exact hc_abs
      have hw_rad : plTorusDist w = max (|w 0 - 2|) (|w 2|) :=
        (hSliceRad w hw0 hw1_abs (by linarith)).2
      let u' : R3 := BraidClosure.mkR3 (w 0) 0 (w 2)
      have hu'_dist : plTorusDist u' = plTorusDist w := by
        have hd := (hConj1 w 0 (by linarith) (by norm_num)).2
        exact hd.trans hw_rad.symm
      have hu'_mid : u' ∈ annModelMid := by
        refine ⟨⟨⟨by linarith, by linarith⟩, ?_, ?_⟩, by linarith, by linarith, hMk1 _ _ _⟩
        · rw [hMk0]; exact hw0
        · rw [hMk1]; norm_num
      have hu'_mk : BraidClosure.mkR3 (u' 0) c (u' 2) = w := by
        ext i
        fin_cases i <;> simp [u', BraidClosure.mkR3, hw1]
      have hfu' : f_ann u' = f_ann u := by
        rw [hOut_f u' hu'_mid (by linarith), hu'_mk, hβw]
      have hu'_eq : u' = u := hInj_f hu'_mid hu hfu'
      rw [hu'_eq] at hu'_dist
      linarith

  have hConj4 : ∀ u ∈ annModelMid, 19 / 64 < plTorusDist u → plTorusDist u < 29 / 64 →
      19 / 64 < plTorusDist (Φ_col (f_ann u)) ∧ plTorusDist (Φ_col (f_ann u)) < 29 / 64 := by
    intro u hu h19 h29
    rcases le_or_gt (57 / 128) (plTorusDist u) with h57 | hlt57
    · have hd := hEndOut u hu h57
      exact ⟨by linarith, by linarith⟩
    · rcases le_or_gt (plTorusDist u) (39 / 128) with h39 | hgt39
      · have hd := hEndIn u hu h39
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨hd_lo, hd_hi⟩ := hConj3 u hu hgt39 hlt57
        exact ⟨by linarith, by linarith⟩

  have hConj5 : ∀ u ∈ annModelMid, 153 / 512 ≤ plTorusDist u → plTorusDist u ≤ 231 / 512 →
      305 / 1024 < plTorusDist (Φ_col (f_ann u)) ∧ plTorusDist (Φ_col (f_ann u)) < 463 / 1024 := by
    intro u hu h153 h231
    rcases le_or_gt (57 / 128) (plTorusDist u) with h57 | hlt57
    · have hd := hEndOut u hu h57
      exact ⟨by linarith, by linarith⟩
    · rcases le_or_gt (plTorusDist u) (39 / 128) with h39 | hgt39
      · have hd := hEndIn u hu h39
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨hd_lo, hd_hi⟩ := hConj3 u hu hgt39 hlt57
        exact ⟨by linarith, by linarith⟩

  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5⟩


theorem collar_end_charts_geom_and_end_slices (hTK : PAOrientedToolkitProp)
    (hPAOpen : PAOpenAndSubPartitionProp)
    (hLat : scddGlobalPALatticeSpec)
    (V_out O_sub : Set R3)
    (c : ℝ)
    (β_out β_in Φ_col f_ann : R3 → R3)
    (K : List AnnTri3)
    (hDistIndep : ∀ (x : R3) (y₁ : ℝ), max (|x 0 - 2|) (|x 2|) ≤ 1 / 2 → |y₁| ≤ 5 / 16 →
      3 / 2 ≤ x 0 ∧ plTorusDist (BraidClosure.mkR3 (x 0) y₁ (x 2)) = max (|x 0 - 2|) (|x 2|))
    (hMiter : ∀ r_a r_b : ℝ, 0 < r_a → r_a < r_b →
      IsClosed (cecc_ann2DClosed r_a r_b) ∧
      IsCompact (chartSlice (cecc_ann2DClosed r_a r_b) (-1) 1) ∧
      ∀ t₁ t₂ : ℝ, t₁ < t₂ →
        ∃ cells : List PolyCell3,
          IsPolyCellPartition (chartSlice (cecc_ann2DClosed r_a r_b) t₁ t₂) cells)
    (hPA_βout : IsPiecewiseAffineMapOn (plTorusShell (7 / 16) (1 / 2)) β_out)
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hPA_βin : IsPiecewiseAffineMapOn (plTorusShell (1 / 4) (5 / 16)) β_in)
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hDisj_β : Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)))
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hSurf : IsCollarAlignedSurf (annSubShell V_out O_sub Φ_col) β_out β_in Φ_col c K)
    (hImg_f : f_ann '' annModelMid = annSurfCarrier K)
    (hOut_f : ∀ u ∈ annModelMid, 57 / 128 ≤ plTorusDist u →
      f_ann u = β_out (BraidClosure.mkR3 (u 0) c (u 2)))
    (hIn_f : ∀ v ∈ annModelMid, plTorusDist v ≤ 39 / 128 →
      f_ann v = β_in (BraidClosure.mkR3 (v 0) c (v 2))) :
    let C_out := cecc_mkOuterCollarChart c β_out Φ_col
    let C_in := cecc_mkInnerCollarChart c β_in Φ_col
    cecc_IsCollarChartGeomProps V_out O_sub Φ_col f_ann C_out ∧
    cecc_IsCollarChartGeomProps V_out O_sub Φ_col f_ann C_in ∧
    Disjoint (C_out.Ψ '' chartSlice C_out.S_ext (-1) 1) (C_in.Ψ '' chartSlice C_in.S_ext (-1) 1) ∧
    (∀ u₀ ∈ annModelMid, 231 / 512 ≤ plTorusDist u₀ →
      C_out.Ψ u₀ = f_ann u₀ ∧
      C_out.Ψ_inv (f_ann u₀) = u₀ ∧
      u₀ ∈ C_out.S_supp ∧
      C_out.baseHat u₀ = 1 / 2 ∧
      ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        C_out.Ψ (BraidClosure.mkR3 (u₀ 0) z (u₀ 2)) =
          β_out (BraidClosure.mkR3 (u₀ 0) (c + (1 / 64 : ℝ) * z) (u₀ 2))) ∧
    (∀ v₀ ∈ annModelMid, plTorusDist v₀ ≤ 153 / 512 →
      f_ann v₀ ∉ C_out.Ψ '' chartSlice C_out.S_ext (-1) 1 ∧
      C_in.Ψ v₀ = f_ann v₀ ∧
      C_in.Ψ_inv (f_ann v₀) = v₀ ∧
      v₀ ∈ C_in.S_supp ∧
      C_in.baseHat v₀ = 1 / 2 ∧
      ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        C_in.Ψ (BraidClosure.mkR3 (v₀ 0) z (v₀ 2)) =
          β_in (BraidClosure.mkR3 (v₀ 0) (c + (1 / 64 : ℝ) * z) (v₀ 2))) :=
by
  have _ := hInj_βout
  have _ := hInj_βin
  dsimp only
  let C_out := cecc_mkOuterCollarChart c β_out Φ_col
  let C_in := cecc_mkInnerCollarChart c β_in Φ_col
  let rad02 : R3 → ℝ := fun x => max (|x 0 - 2|) (|x 2|)
  have hc : c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) := hSurf.1

  
  have hMk0 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 0 = a :=
    fun a b d => by simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 1 = b :=
    fun a b d => by simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 2 = d :=
    fun a b d => by simp [BraidClosure.mkR3]
  have hMkId : ∀ x : R3, BraidClosure.mkR3 (x 0) (x 1) (x 2) = x := by
    intro x
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3]
  have hMkZero : ∀ x : R3, x 1 = 0 → BraidClosure.mkR3 (x 0) 0 (x 2) = x := by
    intro x hx1
    rw [← hx1]
    exact hMkId x
  have hRadMk : ∀ (x : R3) (y₁ : ℝ), rad02 (BraidClosure.mkR3 (x 0) y₁ (x 2)) = rad02 x := by
    intro x y₁
    dsimp only [rad02]
    rw [hMk0, hMk2]
  have hSliceClosed_iff : ∀ (r₁ r₂ a b : ℝ) (x : R3),
      x ∈ chartSlice (cecc_ann2DClosed r₁ r₂) a b ↔
        r₁ ≤ rad02 x ∧ rad02 x ≤ r₂ ∧ a ≤ x 1 ∧ x 1 ≤ b := by
    intro r₁ r₂ a b x
    simp only [chartSlice, cecc_ann2DClosed, Set.mem_ofPred_eq, hMk0, hMk1, hMk2, and_true]
    dsimp only [rad02]
    tauto
  have hOpenSlice_iff : ∀ (r₁ r₂ δ : ℝ) (x : R3),
      x ∈ chartOpenSlice (cecc_ann2DOpen r₁ r₂) δ ↔
        r₁ < rad02 x ∧ rad02 x < r₂ ∧ |x 1| < δ := by
    intro r₁ r₂ δ x
    simp only [chartOpenSlice, cecc_ann2DOpen, Set.mem_ofPred_eq, hMk0, hMk1, hMk2, and_true]
    dsimp only [rad02]
    tauto

  have hGPA_const : ∀ d : ℝ, IsGlobalPA (fun _ : R3 => d) := by
    intro d
    simpa only [inner_zero_left, zero_add] using hLat.1 0 d
  have hGPA_0 : IsGlobalPA (fun x : R3 => x 0) := by
    have h := hLat.1 (BraidClosure.mkR3 1 0 0) 0
    have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 1 0 0) x + 0) = (fun x : R3 => x 0) := by
      funext x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3]
    rwa [hEq] at h
  have hGPA_1 : IsGlobalPA (fun x : R3 => x 1) := by
    have h := hLat.1 (BraidClosure.mkR3 0 1 0) 0
    have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 1 0) x + 0) = (fun x : R3 => x 1) := by
      funext x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3]
    rwa [hEq] at h
  have hGPA_2 : IsGlobalPA (fun x : R3 => x 2) := by
    have h := hLat.1 (BraidClosure.mkR3 0 0 1) 0
    have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 0 1) x + 0) = (fun x : R3 => x 2) := by
      funext x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3]
    rwa [hEq] at h
  have hGPA_abs : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => |f x|) := by
    intro f hf
    have hneg : IsGlobalPA (fun x => -f x) := by
      have hm := hLat.2.1 (-1) f hf
      have hEq : (fun x => (-1 : ℝ) * f x) = (fun x => -f x) := by funext x; ring
      rwa [hEq] at hm
    have hmax := (hLat.2.2.1 f (fun x => -f x) hf hneg).2.2.1
    have hEq : (fun x => max (f x) (-f x)) = (fun x => |f x|) := by
      funext x
      exact abs_eq_max_neg.symm
    rwa [hEq] at hmax
  have hGPA_rad02 : IsGlobalPA rad02 :=
    (hLat.2.2.1 _ _
      (hGPA_abs ((hLat.2.2.1 _ _ hGPA_0 (hGPA_const 2)).2.1))
      (hGPA_abs hGPA_2)).2.2.1
  have hCont_rad02 : Continuous rad02 := hGPA_rad02.1
  have hCont_1 : Continuous (fun x : R3 => x 1) := hGPA_1.1

  
  have hCollarEngine : ∀ (r_ext_a r_ext_b r_sh_a r_sh_b : ℝ) (β : R3 → R3),
      0 < r_ext_a → r_ext_a < r_ext_b → r_ext_b ≤ 1 / 2 →
      r_sh_a ≤ r_ext_a → r_ext_b ≤ r_sh_b →
      IsPiecewiseAffineMapOn (plTorusShell r_sh_a r_sh_b) β →
      Set.MapsTo β (plTorusShell r_sh_a r_sh_b) (V_out \ O_sub) →
      (∀ w ∈ plTorusShell r_sh_a r_sh_b, Φ_col (β w) = w) →
      let X_ext := chartSlice (cecc_ann2DClosed r_ext_a r_ext_b) (-1) 1
      let Ψ : R3 → R3 := fun x => β (BraidClosure.mkR3 (x 0) (c + (1 / 64 : ℝ) * x 1) (x 2))
      let Ψ_inv : R3 → R3 := fun y =>
        BraidClosure.mkR3 ((Φ_col y) 0) (64 * ((Φ_col y) 1 - c)) ((Φ_col y) 2)
      IsPLHomeoOn X_ext (Ψ '' X_ext) Ψ Ψ_inv ∧
      Ψ '' X_ext ⊆ β '' plTorusShell r_sh_a r_sh_b ∧
      Ψ '' X_ext ⊆ V_out \ O_sub ∧
      (∀ x ∈ X_ext,
        Φ_col (Ψ x) = BraidClosure.mkR3 (x 0) (c + (1 / 64 : ℝ) * x 1) (x 2) ∧
        plTorusDist (Φ_col (Ψ x)) = rad02 x ∧
        Ψ_inv (Ψ x) = x) ∧
      (∀ (r₁ r₂ δ : ℝ), r_ext_a ≤ r₁ → r₂ ≤ r_ext_b → δ ∈ Set.Ioo (0 : ℝ) 1 →
        IsOpen (Ψ '' chartOpenSlice (cecc_ann2DOpen r₁ r₂) δ)) ∧
      (∀ (r₁ r₂ δ : ℝ), r_ext_a < r₁ → r₂ < r_ext_b → δ ∈ Set.Ioo (0 : ℝ) 1 →
        chartSlice (cecc_ann2DClosed r₁ r₂) (-δ) δ ⊆ interior X_ext) := by
    intro r_ext_a r_ext_b r_sh_a r_sh_b β hr_pos hr_lt hr_half hsh_lo hsh_hi
      hPA_β hMaps_β hInv_β
    dsimp only
    let X_ext := chartSlice (cecc_ann2DClosed r_ext_a r_ext_b) (-1) 1
    let T_fwd : R3 → R3 := fun x => BraidClosure.mkR3 (x 0) (c + (1 / 64 : ℝ) * x 1) (x 2)
    let Ψ : R3 → R3 := fun x => β (T_fwd x)
    let Ψ_inv : R3 → R3 := fun y =>
      BraidClosure.mkR3 ((Φ_col y) 0) (64 * ((Φ_col y) 1 - c)) ((Φ_col y) 2)
    have hMit := hMiter r_ext_a r_ext_b hr_pos hr_lt
    have hComp_ext : IsCompact X_ext := hMit.2.1
    obtain ⟨cells_ext, hPart_ext⟩ := hMit.2.2 (-1) 1 (by norm_num)
    have hGPA_c1 : IsGlobalPA (fun x : R3 => c + (1 / 64 : ℝ) * x 1) :=
      (hLat.2.2.1 _ _ (hGPA_const c) (hLat.2.1 (1 / 64) _ hGPA_1)).1
    have hPA_Tfwd : IsPiecewiseAffineMapOn X_ext T_fwd :=
      hLat.2.2.2 X_ext cells_ext _ _ _ hPart_ext hGPA_0 hGPA_c1 hGPA_2
    have hTfwd_dist : ∀ x ∈ X_ext, plTorusDist (T_fwd x) = rad02 x := by
      intro x hx
      rw [hSliceClosed_iff] at hx
      rcases hx with ⟨hlo, hhi, hx1_lo, hx1_hi⟩
      exact (hDistIndep x (c + (1 / 64 : ℝ) * x 1) (by linarith)
        (abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩)).2
    have hMaps_Tfwd : Set.MapsTo T_fwd X_ext (plTorusShell r_sh_a r_sh_b) := by
      intro x hx
      have hd := hTfwd_dist x hx
      rw [hSliceClosed_iff] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2.1]⟩
    have hSub_sh : Ψ '' X_ext ⊆ β '' plTorusShell r_sh_a r_sh_b := by
      rintro y ⟨x, hx, rfl⟩
      exact Set.mem_image_of_mem β (hMaps_Tfwd hx)
    have hSub_W : Ψ '' X_ext ⊆ V_out \ O_sub :=
      Set.Subset.trans hSub_sh hMaps_β.image_subset
    have hEval : ∀ x ∈ X_ext,
        Φ_col (Ψ x) = T_fwd x ∧
        plTorusDist (Φ_col (Ψ x)) = rad02 x ∧
        Ψ_inv (Ψ x) = x := by
      intro x hx
      have hΦ : Φ_col (Ψ x) = T_fwd x := hInv_β (T_fwd x) (hMaps_Tfwd hx)
      refine ⟨hΦ, ?_, ?_⟩
      · rw [hΦ]
        exact hTfwd_dist x hx
      · dsimp only [Ψ_inv]
        rw [hΦ]
        dsimp only [T_fwd]
        rw [hMk0, hMk1, hMk2, show 64 * (c + (1 / 64 : ℝ) * x 1 - c) = x 1 by ring]
        exact hMkId x
    have hPA_Ψ : IsPiecewiseAffineMapOn X_ext Ψ :=
      hTK.1 X_ext (plTorusShell r_sh_a r_sh_b) T_fwd β hPA_Tfwd hMaps_Tfwd hPA_β
    have hInj_Ψ : Set.InjOn Ψ X_ext := by
      intro x₁ hx₁ x₂ hx₂ hEq
      calc x₁ = Ψ_inv (Ψ x₁) := ((hEval x₁ hx₁).2.2).symm
        _ = Ψ_inv (Ψ x₂) := by rw [hEq]
        _ = x₂ := (hEval x₂ hx₂).2.2
    obtain ⟨F_inv, hPL_F⟩ := (hPAOpen.1 X_ext Ψ hComp_ext hPA_Ψ hInj_Ψ).2
    have hEqOn_inv : Set.EqOn Ψ_inv F_inv (Ψ '' X_ext) := by
      rintro y ⟨x, hx, rfl⟩
      rw [(hEval x hx).2.2, hPL_F.2.2.2.2.1 x hx]
    obtain ⟨hCont_Finv, cells_Y, hPart_Y, hAff_Y⟩ := hPL_F.2.1
    have hPA_Ψinv : IsPiecewiseAffineMapOn (Ψ '' X_ext) Ψ_inv := by
      refine ⟨hCont_Finv.congr hEqOn_inv, cells_Y, hPart_Y, ?_⟩
      intro H hH
      obtain ⟨A, hEqA⟩ := hAff_Y H hH
      refine ⟨A, (hEqOn_inv.mono ?_).trans hEqA⟩
      intro y hy
      rw [hPart_Y.2.2]
      exact ⟨H, hH, hy⟩
    have hPL_Ψ : IsPLHomeoOn X_ext (Ψ '' X_ext) Ψ Ψ_inv := by
      refine ⟨hPA_Ψ, hPA_Ψinv,
        fun x hx => Set.mem_image_of_mem Ψ hx, ?_,
        fun x hx => (hEval x hx).2.2, ?_⟩
      · rintro y ⟨x, hx, rfl⟩
        rw [(hEval x hx).2.2]
        exact hx
      · rintro y ⟨x, hx, rfl⟩
        rw [(hEval x hx).2.2]
    have hOpen_U : ∀ r₁ r₂ δ : ℝ, IsOpen (chartOpenSlice (cecc_ann2DOpen r₁ r₂) δ) := by
      intro r₁ r₂ δ
      have hEq : chartOpenSlice (cecc_ann2DOpen r₁ r₂) δ =
          {x : R3 | r₁ < rad02 x} ∩ ({x : R3 | rad02 x < r₂} ∩ {x : R3 | |x 1| < δ}) := by
        ext x
        rw [hOpenSlice_iff]
        rfl
      rw [hEq]
      exact (isOpen_lt continuous_const hCont_rad02).inter
        ((isOpen_lt hCont_rad02 continuous_const).inter
          (isOpen_lt hCont_1.abs continuous_const))
    have hSub_int : ∀ r₁ r₂ δ : ℝ, r_ext_a ≤ r₁ → r₂ ≤ r_ext_b → δ ≤ 1 →
        chartOpenSlice (cecc_ann2DOpen r₁ r₂) δ ⊆ interior X_ext := by
      intro r₁ r₂ δ h1 h2 hδ
      refine interior_maximal ?_ (hOpen_U r₁ r₂ δ)
      intro x hx
      rw [hOpenSlice_iff] at hx
      rw [hSliceClosed_iff]
      rcases abs_lt.mp hx.2.2 with ⟨hx1_lo, hx1_hi⟩
      exact ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith, by linarith⟩
    refine ⟨hPL_Ψ, hSub_sh, hSub_W, hEval, ?_, ?_⟩
    · intro r₁ r₂ δ h1 h2 hδ
      exact hTK.2.2.1 X_ext (chartOpenSlice (cecc_ann2DOpen r₁ r₂) δ) Ψ
        hComp_ext hPA_Ψ hInj_Ψ (hOpen_U r₁ r₂ δ) (hSub_int r₁ r₂ δ h1 h2 (le_of_lt hδ.2))
    · intro r₁ r₂ δ h1 h2 hδ x hx
      apply hSub_int r_ext_a r_ext_b 1 le_rfl le_rfl le_rfl
      rw [hSliceClosed_iff] at hx
      rw [hOpenSlice_iff]
      exact ⟨by linarith [hx.1], by linarith [hx.2.1],
        abs_lt.mpr ⟨by linarith [hx.2.2.1, hδ.2], by linarith [hx.2.2.2, hδ.2]⟩⟩

  
  let p₂ : R3 := BraidClosure.mkR3 2 0 0
  have hRadStep : ∀ (x₀ : R3) (lam r : ℝ),
      x₀ 1 = 0 → rad02 x₀ < 1 / 2 → 0 < lam → 0 < r → |lam - 1| ≤ r / 2 →
      let x' : R3 := p₂ + lam • (x₀ - p₂)
      x' 1 = 0 ∧ rad02 x' = lam * rad02 x₀ ∧ ‖x' - x₀‖ < r := by
    intro x₀ lam r hx1 hx_half hlam hr hstep
    dsimp only
    let v : R3 := x₀ - p₂
    let x' : R3 := p₂ + lam • v
    have hv0 : |v 0| < 1 / 2 := by
      have hle : |x₀ 0 - 2| ≤ rad02 x₀ := le_max_left _ _
      have heq : v 0 = x₀ 0 - 2 := by simp [v, p₂, BraidClosure.mkR3]
      rw [heq]; linarith
    have hv1 : v 1 = 0 := by simp [v, p₂, BraidClosure.mkR3, hx1]
    have hv2 : |v 2| < 1 / 2 := by
      have hle : |x₀ 2| ≤ rad02 x₀ := le_max_right _ _
      have heq : v 2 = x₀ 2 := by simp [v, p₂, BraidClosure.mkR3]
      rw [heq]; linarith
    have hnorm_v : ‖v‖ < 1 := by
      have hsq : ‖v‖ ^ 2 = ∑ i : Fin 3, ‖v.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) v
      rw [Fin.sum_univ_three] at hsq
      have h0' : ‖v.ofLp 0‖ ^ 2 = |v 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖v.ofLp 1‖ ^ 2 = |v 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖v.ofLp 2‖ ^ 2 = |v 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hs0 : |v 0| ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (v 0)]
      have hs1 : |v 1| ^ 2 = 0 := by rw [hv1]; norm_num
      have hs2 : |v 2| ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (v 2)]
      nlinarith [norm_nonneg v]
    have hx'1 : x' 1 = 0 := by simp [x', v, p₂, BraidClosure.mkR3, hx1]
    have hx'0 : x' 0 - 2 = lam * (x₀ 0 - 2) := by simp [x', v, p₂, BraidClosure.mkR3]
    have hx'2 : x' 2 = lam * x₀ 2 := by simp [x', v, p₂, BraidClosure.mkR3]
    have hrad : rad02 x' = lam * rad02 x₀ := by
      dsimp only [rad02]
      rw [hx'0, hx'2, abs_mul, abs_mul, abs_of_pos hlam,
        ← mul_max_of_nonneg _ _ (le_of_lt hlam)]
    have hdiff : x' - x₀ = (lam - 1) • v := by
      ext i
      fin_cases i <;> simp [x', v, p₂, BraidClosure.mkR3, hx1] <;> ring
    refine ⟨hx'1, hrad, ?_⟩
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    nlinarith [abs_nonneg (lam - 1), norm_nonneg v]

  have hGPA_hat_out : IsGlobalPA C_out.baseHat :=
    (hLat.2.2.1 _ _ (hGPA_const 0)
      ((hLat.2.2.1 _ _ (hGPA_const (1 / 2))
        (hLat.2.1 256 _ ((hLat.2.2.1 _ _ hGPA_rad02 (hGPA_const (115 / 256))).2.1))).2.2.2)).2.2.1
  have hGPA_hat_in : IsGlobalPA C_in.baseHat :=
    (hLat.2.2.1 _ _ (hGPA_const 0)
      ((hLat.2.2.1 _ _ (hGPA_const (1 / 2))
        (hLat.2.1 256 _ ((hLat.2.2.1 _ _ (hGPA_const (77 / 256)) hGPA_rad02).2.1))).2.2.2)).2.2.1

  have hHatOut_zero : ∀ x : R3, rad02 x ≤ 115 / 256 → C_out.baseHat x = 0 := by
    intro x hle
    change max (0 : ℝ) (min (1 / 2) (256 * (rad02 x - 115 / 256))) = 0
    exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
  have hHatOut_half : ∀ x : R3, 231 / 512 ≤ rad02 x → C_out.baseHat x = 1 / 2 := by
    intro x hge
    change max (0 : ℝ) (min (1 / 2) (256 * (rad02 x - 115 / 256))) = 1 / 2
    rw [min_eq_left (by linarith)]
    norm_num
  have hHatIn_zero : ∀ x : R3, 77 / 256 ≤ rad02 x → C_in.baseHat x = 0 := by
    intro x hge
    change max (0 : ℝ) (min (1 / 2) (256 * (77 / 256 - rad02 x))) = 0
    exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
  have hHatIn_half : ∀ x : R3, rad02 x ≤ 153 / 512 → C_in.baseHat x = 1 / 2 := by
    intro x hle
    change max (0 : ℝ) (min (1 / 2) (256 * (77 / 256 - rad02 x))) = 1 / 2
    rw [min_eq_left (by linarith)]
    norm_num

  
  have hMid_to_rad : ∀ u ∈ annModelMid,
      plTorusDist u = rad02 u ∧ 19 / 64 ≤ rad02 u ∧ rad02 u ≤ 29 / 64 ∧ u 1 = 0 := by
    intro u hu
    have hu0 : 0 ≤ u 0 := hu.1.2.1
    have hu1 : u 1 = 0 := hu.2.2.2
    have hd : plTorusDist u = rad02 u := by
      dsimp only [plTorusDist, rad02]
      rw [hu1, abs_zero, abs_of_nonneg hu0, max_eq_left hu0]
    exact ⟨hd, hd ▸ hu.2.1, hd ▸ hu.2.2.1, hu1⟩
  have hRad_to_mid : ∀ x : R3, x 1 = 0 → 19 / 64 ≤ rad02 x → rad02 x ≤ 29 / 64 →
      x ∈ annModelMid ∧ plTorusDist x = rad02 x := by
    intro x hx1 hlo hhi
    obtain ⟨hx0_ge, hd_mk⟩ := hDistIndep x 0 (by linarith) (by norm_num)
    rw [hMkZero x hx1] at hd_mk
    refine ⟨⟨⟨⟨by linarith, by linarith⟩, by linarith, by rw [hx1, abs_zero]; norm_num⟩,
      by linarith, by linarith, hx1⟩, hd_mk⟩
  have hSurf_out_eq : ∀ x : R3, x 1 = 0 → 57 / 128 ≤ rad02 x → rad02 x ≤ 29 / 64 →
      C_out.Ψ x = f_ann x ∧ C_out.Ψ x ∈ f_ann '' annModelMid := by
    intro x hx1 hlo hhi
    obtain ⟨hx_mid, hd_x⟩ := hRad_to_mid x hx1 (by linarith) hhi
    have hΨx : C_out.Ψ x = f_ann x := by
      change β_out (BraidClosure.mkR3 (x 0) (c + (1 / 64 : ℝ) * x 1) (x 2)) = f_ann x
      rw [hx1, show c + (1 / 64 : ℝ) * 0 = c by ring, ← hOut_f x hx_mid (by linarith)]
    exact ⟨hΨx, hΨx ▸ Set.mem_image_of_mem f_ann hx_mid⟩
  have hSurf_in_eq : ∀ x : R3, x 1 = 0 → 19 / 64 ≤ rad02 x → rad02 x ≤ 39 / 128 →
      C_in.Ψ x = f_ann x ∧ C_in.Ψ x ∈ f_ann '' annModelMid := by
    intro x hx1 hlo hhi
    obtain ⟨hx_mid, hd_x⟩ := hRad_to_mid x hx1 hlo (by linarith)
    have hΨx : C_in.Ψ x = f_ann x := by
      change β_in (BraidClosure.mkR3 (x 0) (c + (1 / 64 : ℝ) * x 1) (x 2)) = f_ann x
      rw [hx1, show c + (1 / 64 : ℝ) * 0 = c by ring, ← hIn_f x hx_mid (by linarith)]
    exact ⟨hΨx, hΨx ▸ Set.mem_image_of_mem f_ann hx_mid⟩

  
  obtain ⟨hPL_out, hSubSh_out, hSubW_out, hEval_out, hOpen_out, hInt_out⟩ :=
    hCollarEngine (57 / 128) (15 / 32) (7 / 16) (1 / 2) β_out
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hPA_βout hMaps_βout hInv_βout
  obtain ⟨hPL_in, hSubSh_in, hSubW_in, hEval_in, hOpen_in, hInt_in⟩ :=
    hCollarEngine (9 / 32) (39 / 128) (1 / 4) (5 / 16) β_in
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hPA_βin hMaps_βin hInv_βin

  have hEval_out' : ∀ x ∈ chartSlice C_out.S_ext (-1) 1,
      Φ_col (C_out.Ψ x) = BraidClosure.mkR3 (x 0) (c + (1 / 64 : ℝ) * x 1) (x 2) ∧
      plTorusDist (Φ_col (C_out.Ψ x)) = rad02 x ∧
      C_out.Ψ_inv (C_out.Ψ x) = x := hEval_out
  have hEval_in' : ∀ x ∈ chartSlice C_in.S_ext (-1) 1,
      Φ_col (C_in.Ψ x) = BraidClosure.mkR3 (x 0) (c + (1 / 64 : ℝ) * x 1) (x 2) ∧
      plTorusDist (Φ_col (C_in.Ψ x)) = rad02 x ∧
      C_in.Ψ_inv (C_in.Ψ x) = x := hEval_in
  have hOut_Sext : C_out.S_ext = cecc_ann2DClosed (57 / 128) (15 / 32) := rfl
  have hOut_Strim : C_out.S_trim = cecc_ann2DClosed (229 / 512) (29 / 64) := rfl
  have hOut_SmidAmb : C_out.S_midAmb = cecc_ann2DClosed (459 / 1024) (235 / 512) := rfl
  have hOut_SfullOpen : C_out.S_fullOpen = cecc_ann2DOpen (229 / 512) (15 / 32) := rfl
  have hIn_Sext : C_in.S_ext = cecc_ann2DClosed (9 / 32) (39 / 128) := rfl
  have hIn_Strim : C_in.S_trim = cecc_ann2DClosed (19 / 64) (155 / 512) := rfl
  have hIn_SmidAmb : C_in.S_midAmb = cecc_ann2DClosed (37 / 128) (309 / 1024) := rfl
  have hIn_SfullOpen : C_in.S_fullOpen = cecc_ann2DOpen (9 / 32) (155 / 512) := rfl

  obtain ⟨δ_col, hδ_pos, hδ_le, hCol_out, hCol_in⟩ := hSurf.2.2.2.2.2.2.1
  have hZero_out : ∀ x ∈ chartSlice C_out.S_ext (-1) 1,
      C_out.Ψ x ∈ f_ann '' annModelMid → x 1 = 0 := by
    intro x hx hy
    have hEv := hEval_out' x hx
    have hx_lo : 57 / 128 ≤ rad02 x := ((hSliceClosed_iff _ _ _ _ x).mp hx).1
    have hy_K : C_out.Ψ x ∈ annSurfCarrier K := hImg_f ▸ hy
    have hy_set : C_out.Ψ x ∈
        {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} :=
      ⟨hy_K, by rw [hEv.2.1]; linarith⟩
    rw [hCol_out] at hy_set
    rcases hy_set with ⟨u, ⟨hu_sh, _, hu1⟩, hu_eq⟩
    have hu_dom : u ∈ plTorusShell (7 / 16) (1 / 2) :=
      ⟨by linarith [hu_sh.1], by linarith [hu_sh.2]⟩
    have hu_w : u = BraidClosure.mkR3 (x 0) (c + (1 / 64 : ℝ) * x 1) (x 2) := by
      calc u = Φ_col (β_out u) := (hInv_βout u hu_dom).symm
        _ = Φ_col (C_out.Ψ x) := by rw [hu_eq]
        _ = BraidClosure.mkR3 (x 0) (c + (1 / 64 : ℝ) * x 1) (x 2) := hEv.1
    have hc_eq : u 1 = c + (1 / 64 : ℝ) * x 1 := by rw [hu_w, hMk1]
    linarith
  have hZero_in : ∀ x ∈ chartSlice C_in.S_ext (-1) 1,
      C_in.Ψ x ∈ f_ann '' annModelMid → x 1 = 0 := by
    intro x hx hy
    have hEv := hEval_in' x hx
    have hx_hi : rad02 x ≤ 39 / 128 := ((hSliceClosed_iff _ _ _ _ x).mp hx).2.1
    have hy_K : C_in.Ψ x ∈ annSurfCarrier K := hImg_f ▸ hy
    have hy_set : C_in.Ψ x ∈
        {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} :=
      ⟨hy_K, by rw [hEv.2.1]; linarith⟩
    rw [hCol_in] at hy_set
    rcases hy_set with ⟨v, ⟨hv_sh, _, hv1⟩, hv_eq⟩
    have hv_dom : v ∈ plTorusShell (1 / 4) (5 / 16) :=
      ⟨by linarith [hv_sh.1], by linarith [hv_sh.2]⟩
    have hv_w : v = BraidClosure.mkR3 (x 0) (c + (1 / 64 : ℝ) * x 1) (x 2) := by
      calc v = Φ_col (β_in v) := (hInv_βin v hv_dom).symm
        _ = Φ_col (C_in.Ψ x) := by rw [hv_eq]
        _ = BraidClosure.mkR3 (x 0) (c + (1 / 64 : ℝ) * x 1) (x 2) := hEv.1
    have hc_eq : v 1 = c + (1 / 64 : ℝ) * x 1 := by rw [hv_w, hMk1]
    linarith

  
  have hSext_in_Xout : ∀ z ∈ C_out.S_ext, z ∈ chartSlice C_out.S_ext (-1) 1 := by
    intro z hz
    rw [hOut_Sext, hSliceClosed_iff]
    exact ⟨hz.1, hz.2.1, by linarith [hz.2.2], by linarith [hz.2.2]⟩
  have hGeom_out : cecc_IsCollarChartGeomProps V_out O_sub Φ_col f_ann C_out := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hPL_out, hSubW_out, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hZero_out,
      hGPA_hat_out, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact hx.2.2
    · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2⟩
    · intro x hx; exact ⟨by linarith [hx.1], hx.2.1, hx.2.2⟩
    · intro x hx; exact ⟨le_of_lt hx.1, le_of_lt hx.2.1, hx.2.2⟩
    · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2⟩
    · intro x hx; exact ⟨by linarith [hx.1], le_of_lt hx.2.1, hx.2.2⟩
    · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2⟩
    · exact (hMiter (57 / 128) (15 / 32) (by norm_num) (by norm_num)).2.1
    · exact (hMiter (229 / 512) (29 / 64) (by norm_num) (by norm_num)).1
    · exact (hMiter (459 / 1024) (235 / 512) (by norm_num) (by norm_num)).1
    · intro δ hδ
      have hMt := (hMiter (229 / 512) (29 / 64) (by norm_num) (by norm_num)).2.2
      have hMm := (hMiter (459 / 1024) (235 / 512) (by norm_num) (by norm_num)).2.2
      exact ⟨hOpen_out (229 / 512) (15 / 32) δ (by norm_num) le_rfl hδ,
        hOpen_out (459 / 1024) (235 / 512) δ (by norm_num) (by norm_num) hδ,
        hInt_out (229 / 512) (29 / 64) δ (by norm_num) (by norm_num) hδ,
        hInt_out (459 / 1024) (235 / 512) δ (by norm_num) (by norm_num) hδ,
        hMt 0 δ hδ.1, hMt (-δ) 0 (by linarith [hδ.1]),
        hMt (-δ) δ (by linarith [hδ.1]), hMm (-δ) δ (by linarith [hδ.1])⟩
    · rintro y ⟨x, hx, rfl⟩
      rw [hOut_Strim, hSliceClosed_iff] at hx
      have hx_ext : x ∈ chartSlice C_out.S_ext (-1) 1 := by
        rw [hOut_Sext, hSliceClosed_iff]
        exact ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2.1, hx.2.2.2⟩
      exact ⟨hSubW_out (Set.mem_image_of_mem _ hx_ext),
        by rw [(hEval_out' x hx_ext).2.1]; linarith [hx.1],
        by rw [(hEval_out' x hx_ext).2.1]; exact hx.2.1⟩
    · intro x hx hW
      rw [hOut_SmidAmb, hSliceClosed_iff] at hx
      have hx_ext : x ∈ chartSlice C_out.S_ext (-1) 1 := by
        rw [hOut_Sext, hSliceClosed_iff]
        exact ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2.1, hx.2.2.2⟩
      have hd := (hEval_out' x hx_ext).2.1
      refine ⟨?_, ?_, hMk1 _ _ _⟩
      · change 229 / 512 ≤ rad02 (BraidClosure.mkR3 (x 0) 0 (x 2))
        rw [hRadMk]; linarith [hx.1]
      · change rad02 (BraidClosure.mkR3 (x 0) 0 (x 2)) ≤ 29 / 64
        rw [hRadMk, ← hd]; exact hW.2.2
    · intro x hx hW
      rw [hOut_SfullOpen, hOpenSlice_iff] at hx
      rcases abs_lt.mp hx.2.2 with ⟨hx1_lo, hx1_hi⟩
      have hx_ext : x ∈ chartSlice C_out.S_ext (-1) 1 := by
        rw [hOut_Sext, hSliceClosed_iff]
        exact ⟨by linarith [hx.1], le_of_lt hx.2.1, le_of_lt hx1_lo, le_of_lt hx1_hi⟩
      have hd := (hEval_out' x hx_ext).2.1
      refine ⟨?_, ?_, hMk1 _ _ _⟩
      · change 229 / 512 ≤ rad02 (BraidClosure.mkR3 (x 0) 0 (x 2))
        rw [hRadMk]; linarith [hx.1]
      · change rad02 (BraidClosure.mkR3 (x 0) 0 (x 2)) ≤ 29 / 64
        rw [hRadMk, ← hd]; exact hW.2.2
    · intro x₀ hx₀ h19 h29 r hr
      have hx₀_ext : x₀ ∈ chartSlice C_out.S_ext (-1) 1 :=
        hSext_in_Xout x₀ ⟨by linarith [hx₀.1.1], by linarith [hx₀.1.2.1], hx₀.1.2.2⟩
      rw [(hEval_out' x₀ hx₀_ext).2.1] at h19 h29
      have hx₀_eq : rad02 x₀ = 459 / 1024 := by
        have hnot : ¬ (459 / 1024 < rad02 x₀) := fun hgt =>
          hx₀.2 ⟨hgt, by linarith, hx₀.1.2.2⟩
        linarith [hx₀.1.1]
      let ε : ℝ := min (r / 2) (1 / 512)
      have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
      have hε_r : ε ≤ r / 2 := min_le_left _ _
      have hε_512 : ε ≤ 1 / 512 := min_le_right _ _
      have hstep_eq : |(1 - ε) - 1| ≤ r / 2 := by
        rw [show (1 - ε) - 1 = -ε by ring, abs_neg, abs_of_pos hε_pos]
        exact hε_r
      obtain ⟨hx'1, hrad', hnorm'⟩ :=
        hRadStep x₀ (1 - ε) r hx₀.1.2.2 (by linarith) (by linarith) hr hstep_eq
      rw [hx₀_eq] at hrad'
      let x' : R3 := p₂ + (1 - ε) • (x₀ - p₂)
      have hx'_ext_base : x' ∈ C_out.S_ext :=
        ⟨by nlinarith, by nlinarith, hx'1⟩
      have hx'_not_mid : x' ∉ C_out.S_midAmb := fun hm => by
        have hle : 459 / 1024 ≤ rad02 x' := hm.1
        nlinarith
      have hd' := (hEval_out' x' (hSext_in_Xout x' hx'_ext_base)).2.1
      exact ⟨x', ⟨hx'_ext_base, hx'_not_mid⟩, hnorm',
        by rw [hd']; nlinarith, by rw [hd']; nlinarith⟩
    · intro x hx
      exact (hSurf_out_eq x hx.2.2 (by linarith [hx.1]) hx.2.1).2
    · intro x hx h19 h29
      rw [(hEval_out' x (hSext_in_Xout x hx)).2.1] at h29
      exact (hSurf_out_eq x hx.2.2 hx.1 (le_of_lt h29)).2
    · intro x
      refine ⟨?_, le_max_left 0 _, max_le (by norm_num) (min_le_left _ _)⟩
      change max (0 : ℝ) (min (1 / 2) (256 * (rad02 (BraidClosure.mkR3 (x 0) 0 (x 2)) - 115 / 256))) =
        max (0 : ℝ) (min (1 / 2) (256 * (rad02 x - 115 / 256)))
      rw [hRadMk]
    · intro x hx hW hnot
      have hd := (hEval_out' x (hSext_in_Xout x hx)).2.1
      have hhi : rad02 x ≤ 29 / 64 := by linarith [hd, hW.2.2]
      have hnot_gt : ¬ (459 / 1024 < rad02 x) := fun hgt =>
        hnot ⟨hgt, by linarith, hx.2.2⟩
      exact hHatOut_zero x (by linarith)
    · intro x₀ hx₀
      have hnot_gt : ¬ (229 / 512 < rad02 x₀) := fun hgt =>
        hx₀.2 ⟨hgt, by linarith [hx₀.1.2.1], hx₀.1.2.2⟩
      exact hHatOut_zero x₀ (by linarith)
    · intro x hx h19 h29
      rw [hOut_Strim, hSliceClosed_iff] at hx
      have hx_ext : x ∈ chartSlice C_out.S_ext (-1) 1 := by
        rw [hOut_Sext, hSliceClosed_iff]
        exact ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2.1, hx.2.2.2⟩
      have hx0_ext : BraidClosure.mkR3 (x 0) 0 (x 2) ∈ chartSlice C_out.S_ext (-1) 1 := by
        rw [hOut_Sext, hSliceClosed_iff, hRadMk, hMk1]
        exact ⟨by linarith [hx.1], by linarith [hx.2.1], by norm_num, by norm_num⟩
      rw [(hEval_out' _ hx0_ext).2.1, hRadMk] at h19 h29
      rw [(hEval_out' x hx_ext).2.1]
      exact ⟨h19, h29⟩

  
  have hSext_in_Xin : ∀ z ∈ C_in.S_ext, z ∈ chartSlice C_in.S_ext (-1) 1 := by
    intro z hz
    rw [hIn_Sext, hSliceClosed_iff]
    exact ⟨hz.1, hz.2.1, by linarith [hz.2.2], by linarith [hz.2.2]⟩
  have hGeom_in : cecc_IsCollarChartGeomProps V_out O_sub Φ_col f_ann C_in := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hPL_in, hSubW_in, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hZero_in,
      hGPA_hat_in, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact hx.2.2
    · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2⟩
    · intro x hx; exact ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩
    · intro x hx; exact ⟨le_of_lt hx.1, le_of_lt hx.2.1, hx.2.2⟩
    · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2⟩
    · intro x hx; exact ⟨le_of_lt hx.1, by linarith [hx.2.1], hx.2.2⟩
    · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2⟩
    · exact (hMiter (9 / 32) (39 / 128) (by norm_num) (by norm_num)).2.1
    · exact (hMiter (19 / 64) (155 / 512) (by norm_num) (by norm_num)).1
    · exact (hMiter (37 / 128) (309 / 1024) (by norm_num) (by norm_num)).1
    · intro δ hδ
      have hMt := (hMiter (19 / 64) (155 / 512) (by norm_num) (by norm_num)).2.2
      have hMm := (hMiter (37 / 128) (309 / 1024) (by norm_num) (by norm_num)).2.2
      exact ⟨hOpen_in (9 / 32) (155 / 512) δ le_rfl (by norm_num) hδ,
        hOpen_in (37 / 128) (309 / 1024) δ (by norm_num) (by norm_num) hδ,
        hInt_in (19 / 64) (155 / 512) δ (by norm_num) (by norm_num) hδ,
        hInt_in (37 / 128) (309 / 1024) δ (by norm_num) (by norm_num) hδ,
        hMt 0 δ hδ.1, hMt (-δ) 0 (by linarith [hδ.1]),
        hMt (-δ) δ (by linarith [hδ.1]), hMm (-δ) δ (by linarith [hδ.1])⟩
    · rintro y ⟨x, hx, rfl⟩
      rw [hIn_Strim, hSliceClosed_iff] at hx
      have hx_ext : x ∈ chartSlice C_in.S_ext (-1) 1 := by
        rw [hIn_Sext, hSliceClosed_iff]
        exact ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2.1, hx.2.2.2⟩
      exact ⟨hSubW_in (Set.mem_image_of_mem _ hx_ext),
        by rw [(hEval_in' x hx_ext).2.1]; exact hx.1,
        by rw [(hEval_in' x hx_ext).2.1]; linarith [hx.2.1]⟩
    · intro x hx hW
      rw [hIn_SmidAmb, hSliceClosed_iff] at hx
      have hx_ext : x ∈ chartSlice C_in.S_ext (-1) 1 := by
        rw [hIn_Sext, hSliceClosed_iff]
        exact ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2.1, hx.2.2.2⟩
      have hd := (hEval_in' x hx_ext).2.1
      refine ⟨?_, ?_, hMk1 _ _ _⟩
      · change 19 / 64 ≤ rad02 (BraidClosure.mkR3 (x 0) 0 (x 2))
        rw [hRadMk, ← hd]; exact hW.2.1
      · change rad02 (BraidClosure.mkR3 (x 0) 0 (x 2)) ≤ 155 / 512
        rw [hRadMk]; linarith [hx.2.1]
    · intro x hx hW
      rw [hIn_SfullOpen, hOpenSlice_iff] at hx
      rcases abs_lt.mp hx.2.2 with ⟨hx1_lo, hx1_hi⟩
      have hx_ext : x ∈ chartSlice C_in.S_ext (-1) 1 := by
        rw [hIn_Sext, hSliceClosed_iff]
        exact ⟨le_of_lt hx.1, by linarith [hx.2.1], le_of_lt hx1_lo, le_of_lt hx1_hi⟩
      have hd := (hEval_in' x hx_ext).2.1
      refine ⟨?_, ?_, hMk1 _ _ _⟩
      · change 19 / 64 ≤ rad02 (BraidClosure.mkR3 (x 0) 0 (x 2))
        rw [hRadMk, ← hd]; exact hW.2.1
      · change rad02 (BraidClosure.mkR3 (x 0) 0 (x 2)) ≤ 155 / 512
        rw [hRadMk]; linarith [hx.2.1]
    · intro x₀ hx₀ h19 h29 r hr
      have hx₀_ext : x₀ ∈ chartSlice C_in.S_ext (-1) 1 :=
        hSext_in_Xin x₀ ⟨by linarith [hx₀.1.1], by linarith [hx₀.1.2.1], hx₀.1.2.2⟩
      rw [(hEval_in' x₀ hx₀_ext).2.1] at h19 h29
      have hx₀_eq : rad02 x₀ = 309 / 1024 := by
        have hnot : ¬ (rad02 x₀ < 309 / 1024) := fun hlt =>
          hx₀.2 ⟨by linarith, hlt, hx₀.1.2.2⟩
        linarith [hx₀.1.2.1]
      let ε : ℝ := min (r / 2) (1 / 512)
      have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
      have hε_r : ε ≤ r / 2 := min_le_left _ _
      have hε_512 : ε ≤ 1 / 512 := min_le_right _ _
      have hstep_eq : |(1 + ε) - 1| ≤ r / 2 := by
        rw [show (1 + ε) - 1 = ε by ring, abs_of_pos hε_pos]
        exact hε_r
      obtain ⟨hx'1, hrad', hnorm'⟩ :=
        hRadStep x₀ (1 + ε) r hx₀.1.2.2 (by linarith) (by linarith) hr hstep_eq
      rw [hx₀_eq] at hrad'
      let x' : R3 := p₂ + (1 + ε) • (x₀ - p₂)
      have hx'_ext_base : x' ∈ C_in.S_ext :=
        ⟨by nlinarith, by nlinarith, hx'1⟩
      have hx'_not_mid : x' ∉ C_in.S_midAmb := fun hm => by
        have hle : rad02 x' ≤ 309 / 1024 := hm.2.1
        nlinarith
      have hd' := (hEval_in' x' (hSext_in_Xin x' hx'_ext_base)).2.1
      exact ⟨x', ⟨hx'_ext_base, hx'_not_mid⟩, hnorm',
        by rw [hd']; nlinarith, by rw [hd']; nlinarith⟩
    · intro x hx
      exact (hSurf_in_eq x hx.2.2 hx.1 (by linarith [hx.2.1])).2
    · intro x hx h19 h29
      rw [(hEval_in' x (hSext_in_Xin x hx)).2.1] at h19
      exact (hSurf_in_eq x hx.2.2 (le_of_lt h19) hx.2.1).2
    · intro x
      refine ⟨?_, le_max_left 0 _, max_le (by norm_num) (min_le_left _ _)⟩
      change max (0 : ℝ) (min (1 / 2) (256 * (77 / 256 - rad02 (BraidClosure.mkR3 (x 0) 0 (x 2))))) =
        max (0 : ℝ) (min (1 / 2) (256 * (77 / 256 - rad02 x)))
      rw [hRadMk]
    · intro x hx hW hnot
      have hd := (hEval_in' x (hSext_in_Xin x hx)).2.1
      have hlo : 19 / 64 ≤ rad02 x := by linarith [hd, hW.2.1]
      have hnot_lt : ¬ (rad02 x < 309 / 1024) := fun hlt =>
        hnot ⟨by linarith, hlt, hx.2.2⟩
      exact hHatIn_zero x (by linarith)
    · intro x₀ hx₀
      have hnot_lt : ¬ (rad02 x₀ < 155 / 512) := fun hlt =>
        hx₀.2 ⟨by linarith [hx₀.1.1], hlt, hx₀.1.2.2⟩
      exact hHatIn_zero x₀ (by linarith)
    · intro x hx h19 h29
      rw [hIn_Strim, hSliceClosed_iff] at hx
      have hx_ext : x ∈ chartSlice C_in.S_ext (-1) 1 := by
        rw [hIn_Sext, hSliceClosed_iff]
        exact ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2.1, hx.2.2.2⟩
      have hx0_ext : BraidClosure.mkR3 (x 0) 0 (x 2) ∈ chartSlice C_in.S_ext (-1) 1 := by
        rw [hIn_Sext, hSliceClosed_iff, hRadMk, hMk1]
        exact ⟨by linarith [hx.1], by linarith [hx.2.1], by norm_num, by norm_num⟩
      rw [(hEval_in' _ hx0_ext).2.1, hRadMk] at h19 h29
      rw [(hEval_in' x hx_ext).2.1]
      exact ⟨h19, h29⟩

  
  have hDisj_end :
      Disjoint (C_out.Ψ '' chartSlice C_out.S_ext (-1) 1)
        (C_in.Ψ '' chartSlice C_in.S_ext (-1) 1) :=
    Disjoint.mono hSubSh_out hSubSh_in hDisj_β

  refine ⟨hGeom_out, hGeom_in, hDisj_end, ?_, ?_⟩
  · intro u₀ hu₀ h231
    obtain ⟨hd_u₀, _, hhi_u₀, hu₀_1⟩ := hMid_to_rad u₀ hu₀
    have hrad_lo : 231 / 512 ≤ rad02 u₀ := hd_u₀ ▸ h231
    have hu₀_ext : u₀ ∈ chartSlice C_out.S_ext (-1) 1 :=
      hSext_in_Xout u₀ ⟨by linarith, by linarith, hu₀_1⟩
    have hΨ_u₀ : C_out.Ψ u₀ = f_ann u₀ :=
      (hSurf_out_eq u₀ hu₀_1 (by linarith) hhi_u₀).1
    refine ⟨hΨ_u₀, ?_, ⟨by linarith, hhi_u₀, hu₀_1⟩, hHatOut_half u₀ hrad_lo, ?_⟩
    · rw [← hΨ_u₀]
      exact (hEval_out u₀ hu₀_ext).2.2
    · intro z _
      dsimp only [C_out, cecc_mkOuterCollarChart]
      rw [hMk0, hMk1, hMk2]
  · intro v₀ hv₀ h153
    obtain ⟨hd_v₀, hlo_v₀, _, hv₀_1⟩ := hMid_to_rad v₀ hv₀
    have hrad_hi : rad02 v₀ ≤ 153 / 512 := hd_v₀ ▸ h153
    have hv₀_ext : v₀ ∈ chartSlice C_in.S_ext (-1) 1 :=
      hSext_in_Xin v₀ ⟨by linarith, by linarith, hv₀_1⟩
    have hΨ_v₀ : C_in.Ψ v₀ = f_ann v₀ :=
      (hSurf_in_eq v₀ hv₀_1 hlo_v₀ (by linarith)).1
    have hnot_out : f_ann v₀ ∉ C_out.Ψ '' chartSlice C_out.S_ext (-1) 1 := by
      have hin_img : f_ann v₀ ∈ C_in.Ψ '' chartSlice C_in.S_ext (-1) 1 :=
        hΨ_v₀ ▸ Set.mem_image_of_mem _ hv₀_ext
      exact Set.disjoint_right.mp hDisj_end hin_img
    refine ⟨hnot_out, hΨ_v₀, ?_, ⟨hlo_v₀, by linarith, hv₀_1⟩, hHatIn_half v₀ hrad_hi, ?_⟩
    · rw [← hΨ_v₀]
      exact (hEval_in v₀ hv₀_ext).2.2
    · intro z _
      dsimp only [C_in, cecc_mkInnerCollarChart]
      rw [hMk0, hMk1, hMk2]


theorem collar_end_chart_normal_sign_alignment (hTK : PAOrientedToolkitProp)
    (hLat : scddGlobalPALatticeSpec)
    (V_out O_sub : Set R3)
    (σ_ori c r_lo r_hi r_sh_lo r_sh_hi : ℝ)
    (β Φ_col f_ann : R3 → R3)
    (domTris : List AnnTri3)
    (C : AlignedCollarChart)
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (hc : c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64))
    (hr : 1 / 4 ≤ r_sh_lo ∧ r_sh_lo < r_lo ∧ r_lo < r_hi ∧ r_hi < r_sh_hi ∧ r_sh_hi ≤ 1 / 2)
    (hDistIndep : ∀ (x : R3) (y₁ : ℝ), max (|x 0 - 2|) (|x 2|) ≤ 1 / 2 → |y₁| ≤ 5 / 16 →
      3 / 2 ≤ x 0 ∧ plTorusDist (BraidClosure.mkR3 (x 0) y₁ (x 2)) = max (|x 0 - 2|) (|x 2|))
    (hComp_ext : IsCompact (chartSlice (cecc_ann2DClosed r_lo r_hi) (-1) 1))
    (hPart_ext : ∃ cells_ext : List PolyCell3,
      IsPolyCellPartition (chartSlice (cecc_ann2DClosed r_lo r_hi) (-1) 1) cells_ext)
    (hOri_β : HasOrientedPAOn σ_ori (plTorusShell r_sh_lo r_sh_hi) β)
    (hMaps_β : Set.MapsTo β (plTorusShell r_sh_lo r_sh_hi) (V_out \ O_sub))
    (hInv_β : ∀ w ∈ plTorusShell r_sh_lo r_sh_hi, Φ_col (β w) = w)
    (hCont_Φcol : ContinuousOn Φ_col (V_out \ O_sub))
    (hPA_f : IsPAOnTriSurf domTris annModelMid f_ann)
    (hInj_f : Set.InjOn f_ann annModelMid)
    (hSub_surf : f_ann '' annModelMid ⊆ annSubShell V_out O_sub Φ_col)
    (hEq_f : ∀ u ∈ annModelMid,
      r_lo < max (|u 0 - 2|) (|u 2|) → max (|u 0 - 2|) (|u 2|) < r_hi →
      f_ann u = β (BraidClosure.mkR3 (u 0) c (u 2)))
    (hC_ext : C.S_ext = cecc_ann2DClosed r_lo r_hi)
    (hC_Ψ : ∀ x : R3, C.Ψ x = β (BraidClosure.mkR3 (x 0) (c + (1 / 64 : ℝ) * x 1) (x 2)))
    (hC_Ψinv : ∀ y : R3,
      C.Ψ_inv y = BraidClosure.mkR3 ((Φ_col y) 0) (64 * ((Φ_col y) 1 - c)) ((Φ_col y) 2))
    (hC_zero : ∀ x ∈ chartSlice C.S_ext (-1) 1, C.Ψ x ∈ f_ann '' annModelMid → x 1 = 0) :
    cecc_HasChartNormalSignAlign σ_ori f_ann domTris C :=
by
  classical
  have _ : True := (fun _ _ => trivial) hMaps_β hCont_Φcol
  
  have hmk0 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 0 = a :=
    fun a b d => by simp [BraidClosure.mkR3]
  have hmk1 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 1 = b :=
    fun a b d => by simp [BraidClosure.mkR3]
  have hmk2 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 2 = d :=
    fun a b d => by simp [BraidClosure.mkR3]
  have hExtR3 : ∀ x y : R3, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hInnerR3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hNormSqR3 : ∀ x : R3, ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq, hInnerR3]
    ring
  have hNormPos_of_sq : ∀ x : R3, 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 → 0 < ‖x‖ := by
    intro x hsq
    have h1 : 0 < ‖x‖ ^ 2 := by rw [hNormSqR3]; exact hsq
    nlinarith [norm_nonneg x]
  have hNormLe_of_sq : ∀ (x : R3) (R : ℝ), 0 ≤ R →
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ R ^ 2 → ‖x‖ ≤ R := by
    intro x R hR hsq
    have h1 : ‖x‖ ^ 2 ≤ R ^ 2 := by rw [hNormSqR3]; exact hsq
    nlinarith [norm_nonneg x]
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_inner_const : ∀ v : R3, Continuous (fun x : R3 => inner ℝ v x) := by
    intro v
    have h_eq : (fun x : R3 => inner ℝ v x) =
        fun x : R3 => v 0 * x 0 + v 1 * x 1 + v 2 * x 2 := by
      ext x; exact hInnerR3 v x
    rw [h_eq]
    exact ((continuous_const.mul (hCont_coord 0)).add
      (continuous_const.mul (hCont_coord 1))).add (continuous_const.mul (hCont_coord 2))
  have hAff_sub : ∀ (A : R3 →ᵃ[ℝ] R3) (x y : R3), A x - A y = A.linear (x - y) :=
    fun A x y => by simpa [vsub_eq_sub] using (AffineMap.linear_apply_vsub A x y).symm
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hDecompR3 : ∀ x : R3, x = (x 0) • e₀ + (x 1) • e₁ + (x 2) • e₂ := by
    intro x
    apply hExtR3 <;> simp [e₀, e₁, e₂, hmk0, hmk1, hmk2]
  have hMkR3_decomp : ∀ a b d : ℝ, BraidClosure.mkR3 a b d = a • e₀ + b • e₁ + d • e₂ := by
    intro a b d
    apply hExtR3 <;> simp [e₀, e₁, e₂, hmk0, hmk1, hmk2]
  have hNorm_e0 : ‖e₀‖ = 1 := by
    have h1 : ‖e₀‖ ^ 2 = 1 := by simp [hNormSqR3, e₀, hmk0, hmk1, hmk2]
    nlinarith [norm_nonneg e₀]
  have hNorm_e1 : ‖e₁‖ = 1 := by
    have h1 : ‖e₁‖ ^ 2 = 1 := by simp [hNormSqR3, e₁, hmk0, hmk1, hmk2]
    nlinarith [norm_nonneg e₁]
  have hNorm_e2 : ‖e₂‖ = 1 := by
    have h1 : ‖e₂‖ ^ 2 = 1 := by simp [hNormSqR3, e₂, hmk0, hmk1, hmk2]
    nlinarith [norm_nonneg e₂]
  have hσ_sq : σ_ori ^ 2 = 1 := by
    rcases hσ_ori with h | h <;> simp [h]

  
  unfold cecc_HasChartNormalSignAlign
  intro d hd u_star hu_star hImg_star A_d hEq_Ad w₀ w₂ ν

  
  
  
  let v₀ : R3 := d.1
  let v₁ : R3 := d.2.1
  let v₂ : R3 := d.2.2
  let c_w : R3 := crossR3 w₂ w₀
  have hw₀_def : w₀ = A_d.linear e₀ := rfl
  have hw₂_def : w₂ = A_d.linear e₂ := rfl
  have hν_def : ν = σ_ori • c_w := rfl

  have hNotCol : ¬ Collinear ℝ ({v₀, v₁, v₂} : Set R3) := hPA_f.1.2.2.1 d hd
  have hCarrier : annSurfCarrier domTris = annModelMid := hPA_f.2.1
  have hCont_f : ContinuousOn f_ann annModelMid := hPA_f.2.2.1
  have hTri_sub_mid : annTriSet d ⊆ annModelMid := by
    intro z hz
    rw [← hCarrier]
    exact ⟨d, hd, hz⟩
  have hv₀_mid : v₀ ∈ annModelMid :=
    hTri_sub_mid (subset_convexHull ℝ ({v₀, v₁, v₂} : Set R3) (by simp))
  have hv₁_mid : v₁ ∈ annModelMid :=
    hTri_sub_mid (subset_convexHull ℝ ({v₀, v₁, v₂} : Set R3) (by simp))
  have hv₂_mid : v₂ ∈ annModelMid :=
    hTri_sub_mid (subset_convexHull ℝ ({v₀, v₁, v₂} : Set R3) (by simp))
  have hu_star_tri : u_star ∈ annTriSet d := hu_star.1
  have hu_star_mid : u_star ∈ annModelMid := hTri_sub_mid hu_star_tri
  have hv₀_1 : v₀ 1 = 0 := hv₀_mid.2.2.2
  have hv₁_1 : v₁ 1 = 0 := hv₁_mid.2.2.2
  have hv₂_1 : v₂ 1 = 0 := hv₂_mid.2.2.2
  have hu_star_1 : u_star 1 = 0 := hu_star_mid.2.2.2

  
  let Δ₀₂ : ℝ := (v₁ 0 - v₀ 0) * (v₂ 2 - v₀ 2) - (v₁ 2 - v₀ 2) * (v₂ 0 - v₀ 0)
  have hΔ_ne : Δ₀₂ ≠ 0 := by
    intro hΔ0
    apply hNotCol
    rw [collinear_iff_of_mem (Set.mem_insert v₀ {v₁, v₂})]
    let p₁ : R3 := v₁ - v₀
    let p₂ : R3 := v₂ - v₀
    have hp₁_1 : p₁ 1 = 0 := by simp [p₁, hv₁_1, hv₀_1]
    have hdet_p : p₁ 0 * p₂ 2 - p₁ 2 * p₂ 0 = 0 := hΔ0
    by_cases hp10 : p₁ 0 = 0
    · by_cases hp12 : p₁ 2 = 0
      · refine ⟨p₂, ?_⟩
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · refine ⟨0, ?_⟩
          apply hExtR3
          · have : v₁ 0 - v₀ 0 = 0 := hp10
            simp; linarith
          · simp [hv₁_1, hv₀_1]
          · have : v₁ 2 - v₀ 2 = 0 := hp12
            simp; linarith
        · refine ⟨1, ?_⟩
          simp [p₂]
      · have hp20 : p₂ 0 = 0 := by
          have hmul : p₁ 2 * p₂ 0 = 0 := by
            have hd := hdet_p
            rw [hp10, zero_mul, zero_sub, neg_eq_zero] at hd
            exact hd
          rcases mul_eq_zero.mp hmul with h | h
          · exact absurd h hp12
          · exact h
        refine ⟨p₁, ?_⟩
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp [p₁]⟩
        · refine ⟨p₂ 2 / p₁ 2, ?_⟩
          apply hExtR3
          · have h0a : v₁ 0 - v₀ 0 = 0 := hp10
            have h0b : v₂ 0 - v₀ 0 = 0 := hp20
            simp [p₁, h0a]; linarith
          · simp [p₁, hp₁_1, hv₂_1, hv₀_1]
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            rw [div_mul_cancel₀ _ hp12]
            simp [p₂]
    · refine ⟨p₁, ?_⟩
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [p₁]⟩
      · refine ⟨p₂ 0 / p₁ 0, ?_⟩
        apply hExtR3
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [div_mul_cancel₀ _ hp10]
          simp [p₂]
        · simp [p₁, hp₁_1, hv₂_1, hv₀_1]
        · have h2eq : (p₂ 0 / p₁ 0) * p₁ 2 = p₂ 2 := by
            rw [div_mul_eq_mul_div, div_eq_iff hp10]
            linarith [hdet_p]
          simpa [p₁, p₂] using congrArg (· + v₀ 2) h2eq.symm

  
  let lam₁ : R3 → ℝ := fun u =>
    ((u 0 - v₀ 0) * (v₂ 2 - v₀ 2) - (u 2 - v₀ 2) * (v₂ 0 - v₀ 0)) / Δ₀₂
  let lam₂ : R3 → ℝ := fun u =>
    ((v₁ 0 - v₀ 0) * (u 2 - v₀ 2) - (v₁ 2 - v₀ 2) * (u 0 - v₀ 0)) / Δ₀₂
  let lam₀ : R3 → ℝ := fun u => 1 - lam₁ u - lam₂ u
  have hCont_lam₁ : Continuous lam₁ :=
    ((((hCont_coord 0).sub continuous_const).mul continuous_const).sub
      (((hCont_coord 2).sub continuous_const).mul continuous_const)).div_const Δ₀₂
  have hCont_lam₂ : Continuous lam₂ :=
    (((continuous_const.mul ((hCont_coord 2).sub continuous_const))).sub
      ((continuous_const.mul ((hCont_coord 0).sub continuous_const)))).div_const Δ₀₂
  have hCont_lam₀ : Continuous lam₀ :=
    (continuous_const.sub hCont_lam₁).sub hCont_lam₂

  have hBary_rec : ∀ u : R3, u 1 = 0 → lam₀ u • v₀ + lam₁ u • v₁ + lam₂ u • v₂ = u := by
    intro u hu1
    apply hExtR3
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lam₀, lam₁, lam₂]
      field_simp [hΔ_ne]
      dsimp only [Δ₀₂]
      ring
    · simp [hv₀_1, hv₁_1, hv₂_1, hu1]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lam₀, lam₁, lam₂]
      field_simp [hΔ_ne]
      dsimp only [Δ₀₂]
      ring

  have hBary_uniq : ∀ (a₀ a₁ a₂ : ℝ), a₀ + a₁ + a₂ = 1 →
      let u := a₀ • v₀ + a₁ • v₁ + a₂ • v₂
      lam₀ u = a₀ ∧ lam₁ u = a₁ ∧ lam₂ u = a₂ := by
    intro a₀ a₁ a₂ hsum
    dsimp only
    set u := a₀ • v₀ + a₁ • v₁ + a₂ • v₂
    have ha₀ : a₀ = 1 - a₁ - a₂ := by linarith
    have hu0 : u 0 = a₀ * v₀ 0 + a₁ * v₁ 0 + a₂ * v₂ 0 := by simp [u]
    have hu2 : u 2 = a₀ * v₀ 2 + a₁ * v₁ 2 + a₂ * v₂ 2 := by simp [u]
    have h1 : lam₁ u = a₁ := by
      dsimp only [lam₁]
      rw [hu0, hu2, ha₀]
      field_simp [hΔ_ne]
      dsimp only [Δ₀₂]
      ring
    have h2 : lam₂ u = a₂ := by
      dsimp only [lam₂]
      rw [hu0, hu2, ha₀]
      field_simp [hΔ_ne]
      dsimp only [Δ₀₂]
      ring
    refine ⟨?_, h1, h2⟩
    dsimp only [lam₀]
    rw [h1, h2]
    linarith

  
  have hTri_weights : ∀ x : R3, x ∈ annTriSet d ↔
      ∃ a₀ a₁ a₂ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ a₀ + a₁ + a₂ = 1 ∧
        x = a₀ • v₀ + a₁ • v₁ + a₂ • v₂ := by
    let S_Δ : Set R3 := {x : R3 | ∃ a₀ a₁ a₂ : ℝ,
      0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ a₀ + a₁ + a₂ = 1 ∧ x = a₀ • v₀ + a₁ • v₁ + a₂ • v₂}
    have hSub_one : annTriSet d ⊆ S_Δ := by
      apply convexHull_min
      · intro x hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp [v₀]⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp [v₁]⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp [v₂]⟩
      · intro x hx y hy α β hα hβ hαβ
        rcases hx with ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, rfl⟩
        rcases hy with ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum_b, rfl⟩
        refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁, α * a₂ + β * b₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext i
        simp
        ring
    have hSub_two : S_Δ ⊆ annTriSet d := by
      rintro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, rfl⟩
      have hv0_in : v₀ ∈ annTriSet d := subset_convexHull ℝ ({v₀, v₁, v₂} : Set R3) (by simp)
      have hv1_in : v₁ ∈ annTriSet d := subset_convexHull ℝ ({v₀, v₁, v₂} : Set R3) (by simp)
      have hv2_in : v₂ ∈ annTriSet d := subset_convexHull ℝ ({v₀, v₁, v₂} : Set R3) (by simp)
      have hConv_tri : Convex ℝ (annTriSet d) := convex_convexHull ℝ ({v₀, v₁, v₂} : Set R3)
      by_cases h12 : a₁ + a₂ = 0
      · have ha₁_0 : a₁ = 0 := by linarith
        have ha₂_0 : a₂ = 0 := by linarith
        have ha₀_1 : a₀ = 1 := by linarith
        simpa [ha₀_1, ha₁_0, ha₂_0] using hv0_in
      · have h12_pos : 0 < a₁ + a₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        let q : R3 := (a₁ / (a₁ + a₂)) • v₁ + (a₂ / (a₁ + a₂)) • v₂
        have hq_in : q ∈ annTriSet d := by
          apply hConv_tri hv1_in hv2_in (div_nonneg ha₁ (le_of_lt h12_pos))
            (div_nonneg ha₂ (le_of_lt h12_pos))
          field_simp [h12]
        have hx_in : a₀ • v₀ + (a₁ + a₂) • q ∈ annTriSet d :=
          hConv_tri hv0_in hq_in ha₀ (le_of_lt h12_pos) (by linarith)
        have h_eq : a₀ • v₀ + (a₁ + a₂) • q = a₀ • v₀ + a₁ • v₁ + a₂ • v₂ := by
          dsimp only [q]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12,
            ← add_assoc]
        rwa [← h_eq]
    intro x
    exact ⟨fun hx => hSub_one hx, fun hx => hSub_two hx⟩

  have hlam_pos_star : 0 < lam₀ u_star ∧ 0 < lam₁ u_star ∧ 0 < lam₂ u_star := by
    obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, hu_eq⟩ := (hTri_weights u_star).mp hu_star.1
    obtain ⟨h0_eq, h1_eq, h2_eq⟩ := hBary_uniq a₀ a₁ a₂ hsum
    rw [← hu_eq] at h0_eq h1_eq h2_eq
    rw [h0_eq, h1_eq, h2_eq]
    have ha₀_ne : a₀ ≠ 0 := by
      intro h0
      apply hu_star.2
      refine Or.inl (Or.inr ?_)
      rw [segment]
      refine ⟨a₁, a₂, ha₁, ha₂, by linarith, ?_⟩
      simpa [h0] using hu_eq.symm
    have ha₁_ne : a₁ ≠ 0 := by
      intro h1
      apply hu_star.2
      refine Or.inr ?_
      rw [segment]
      refine ⟨a₂, a₀, ha₂, ha₀, by linarith, ?_⟩
      rw [hu_eq, h1]
      simp [v₀, v₂, add_comm]
    have ha₂_ne : a₂ ≠ 0 := by
      intro h2
      apply hu_star.2
      refine Or.inl (Or.inl ?_)
      rw [segment]
      refine ⟨a₀, a₁, ha₀, ha₁, by linarith, ?_⟩
      simpa [h2] using hu_eq.symm
    exact ⟨lt_of_le_of_ne ha₀ (Ne.symm ha₀_ne),
      lt_of_le_of_ne ha₁ (Ne.symm ha₁_ne),
      lt_of_le_of_ne ha₂ (Ne.symm ha₂_ne)⟩

  have hOpen_crit : ∀ u : R3, u 1 = 0 →
      0 < lam₀ u → 0 < lam₁ u → 0 < lam₂ u → u ∈ surfTriOpen d := by
    intro u hu1 h0 h1 h2
    refine ⟨?_, ?_⟩
    · change u ∈ annTriSet d
      rw [hTri_weights]
      refine ⟨lam₀ u, lam₁ u, lam₂ u, le_of_lt h0, le_of_lt h1, le_of_lt h2, ?_,
        (hBary_rec u hu1).symm⟩
      dsimp only [lam₀]
      ring
    · rintro ((h01 | h12) | h20)
      · rcases h01 with ⟨a, b, _, _, hab, hab_eq⟩
        have hu_ab : u = a • v₀ + b • v₁ + (0 : ℝ) • v₂ := by simpa using hab_eq.symm
        have huniq := (hBary_uniq a b 0 (by linarith)).2.2
        rw [← hu_ab] at huniq
        linarith
      · rcases h12 with ⟨a, b, _, _, hab, hab_eq⟩
        have hu_ab : u = (0 : ℝ) • v₀ + a • v₁ + b • v₂ := by simpa using hab_eq.symm
        have huniq := (hBary_uniq 0 a b (by linarith)).1
        rw [← hu_ab] at huniq
        linarith
      · rcases h20 with ⟨a, b, _, _, hab, hab_eq⟩
        have hu_ab : u = b • v₀ + (0 : ℝ) • v₁ + a • v₂ := by
          rw [← hab_eq]
          simp [v₀, v₂, add_comm]
        have huniq := (hBary_uniq b 0 a (by linarith)).2.1
        rw [← hu_ab] at huniq
        linarith

  let G_bary : Set R3 := {u : R3 | 0 < lam₀ u ∧ 0 < lam₁ u ∧ 0 < lam₂ u}
  have hOpen_Gbary : IsOpen G_bary :=
    (isOpen_lt continuous_const hCont_lam₀).inter
      ((isOpen_lt continuous_const hCont_lam₁).inter (isOpen_lt continuous_const hCont_lam₂))
  obtain ⟨ρ_raw, hρ_raw_pos, hBall_bary⟩ :=
    Metric.isOpen_iff.mp hOpen_Gbary u_star hlam_pos_star
  let ρ₀ : ℝ := min ρ_raw (1 / 16)
  have hρ₀_pos : 0 < ρ₀ := lt_min hρ_raw_pos (by norm_num)
  have hρ₀_le16 : ρ₀ ≤ 1 / 16 := min_le_right _ _
  let U₀ : Set R3 := {u : R3 | u 1 = 0 ∧ ‖u - u_star‖ < ρ₀}
  have hu_star_U₀ : u_star ∈ U₀ := ⟨hu_star_1, by simpa using hρ₀_pos⟩
  have hU₀_sub_open : U₀ ⊆ surfTriOpen d := by
    intro u ⟨hu1, hdist⟩
    have hball : u ∈ Metric.ball u_star ρ_raw := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_lt_of_le hdist (min_le_left _ _)
    obtain ⟨h0, h1, h2⟩ := hBall_bary hball
    exact hOpen_crit u hu1 h0 h1 h2
  have hU₀_sub_tri : U₀ ⊆ annTriSet d := fun u hu => (hU₀_sub_open hu).1
  have hU₀_sub_mid : U₀ ⊆ annModelMid := fun u hu => hTri_sub_mid (hU₀_sub_tri hu)

  
  have hcw_w0 : inner ℝ c_w w₀ = 0 := by
    simp [hInnerR3, c_w, crossR3, hmk0, hmk1, hmk2]
    ring
  have hcw_w2 : inner ℝ c_w w₂ = 0 := by
    simp [hInnerR3, c_w, crossR3, hmk0, hmk1, hmk2]
    ring
  have hcw_lagrange : ‖c_w‖ ^ 2 + (inner ℝ w₂ w₀) ^ 2 = ‖w₂‖ ^ 2 * ‖w₀‖ ^ 2 := by
    simp only [hNormSqR3, hInnerR3, c_w, crossR3, hmk0, hmk1, hmk2]
    ring
  have hν_w0 : inner ℝ ν w₀ = 0 := by
    have h0 := hcw_w0
    rw [hInnerR3] at h0 ⊢
    simp only [hν_def, PiLp.smul_apply, smul_eq_mul]
    linear_combination σ_ori * h0
  have hν_w2 : inner ℝ ν w₂ = 0 := by
    have h2 := hcw_w2
    rw [hInnerR3] at h2 ⊢
    simp only [hν_def, PiLp.smul_apply, smul_eq_mul]
    linear_combination σ_ori * h2
  have hNorm_ν_eq : ‖ν‖ = ‖c_w‖ := by
    rw [hν_def, norm_smul, Real.norm_eq_abs]
    rcases hσ_ori with h | h <;> simp [h]

  have hInj_Ad : Set.InjOn A_d U₀ := by
    intro u₁ hu₁ u₂ hu₂ hEq
    apply hInj_f (hU₀_sub_mid hu₁) (hU₀_sub_mid hu₂)
    rw [hEq_Ad (hU₀_sub_tri hu₁), hEq_Ad (hU₀_sub_tri hu₂), hEq]

  have hNorm_cw_pos : 0 < ‖c_w‖ := by
    by_contra h_not
    have hcw_zero : ‖c_w‖ = 0 := le_antisymm (not_lt.mp h_not) (norm_nonneg c_w)
    have hcol_w : ‖w₂‖ ^ 2 * ‖w₀‖ ^ 2 = (inner ℝ w₂ w₀) ^ 2 := by
      linarith [hcw_lagrange, sq_eq_zero_iff.mpr hcw_zero]
    by_cases hw2 : ‖w₂‖ = 0
    · have hw2_z : w₂ = 0 := norm_eq_zero.mp hw2
      let u₁ : R3 := u_star + (ρ₀ / 2) • e₂
      have hu₁_U₀ : u₁ ∈ U₀ := by
        refine ⟨?_, ?_⟩
        · simp [u₁, hu_star_1, e₂, hmk1]
        · have hdiff : u₁ - u_star = (ρ₀ / 2) • e₂ := by simp [u₁]
          rw [hdiff, norm_smul, Real.norm_eq_abs, hNorm_e2, mul_one,
            abs_of_pos (half_pos hρ₀_pos)]
          linarith
      have hAd_eq : A_d u₁ = A_d u_star := by
        apply sub_eq_zero.mp
        rw [hAff_sub]
        have hdiff : u₁ - u_star = (ρ₀ / 2) • e₂ := by simp [u₁]
        rw [hdiff, map_smul, ← hw₂_def, hw2_z, smul_zero]
      have hu_eq : u₁ = u_star := hInj_Ad hu₁_U₀ hu_star_U₀ hAd_eq
      have h2_eq : u₁ 2 = u_star 2 := congrArg (fun x : R3 => x 2) hu_eq
      simp [u₁, e₂, hmk2] at h2_eq
      linarith
    · have hw2_pos : 0 < ‖w₂‖ := lt_of_le_of_ne (norm_nonneg w₂) (Ne.symm hw2)
      have hw2_sq_pos : 0 < ‖w₂‖ ^ 2 := sq_pos_of_pos hw2_pos
      let a : ℝ := ‖w₂‖ ^ 2
      let b : ℝ := inner ℝ w₂ w₀
      let z : R3 := a • e₀ - b • e₂
      have hz0 : z 0 = a := by simp [z, e₀, e₂, hmk0]
      have hz1 : z 1 = 0 := by simp [z, e₀, e₂, hmk1]
      have hz_pos : 0 < ‖z‖ := by
        apply hNormPos_of_sq
        rw [hz0, hz1]
        nlinarith [sq_nonneg (z 2), hw2_sq_pos]
      have hAz_lin : A_d.linear z = a • w₀ - b • w₂ := by
        dsimp only [z]
        rw [map_sub, map_smul, map_smul, ← hw₀_def, ← hw₂_def]
      have hAz_sq : ‖A_d.linear z‖ ^ 2 = 0 := by
        rw [hAz_lin, hNormSqR3]
        have hw0_sq := hNormSqR3 w₀
        have hw2_sq := hNormSqR3 w₂
        have hb_eq : b = w₂ 0 * w₀ 0 + w₂ 1 * w₀ 1 + w₂ 2 * w₀ 2 := hInnerR3 w₂ w₀
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        calc
          (a * w₀ 0 - b * w₂ 0) ^ 2 + (a * w₀ 1 - b * w₂ 1) ^ 2 + (a * w₀ 2 - b * w₂ 2) ^ 2
              = a ^ 2 * (w₀ 0 ^ 2 + w₀ 1 ^ 2 + w₀ 2 ^ 2) -
                2 * a * b * (w₂ 0 * w₀ 0 + w₂ 1 * w₀ 1 + w₂ 2 * w₀ 2) +
                b ^ 2 * (w₂ 0 ^ 2 + w₂ 1 ^ 2 + w₂ 2 ^ 2) := by ring
          _ = a ^ 2 * ‖w₀‖ ^ 2 - 2 * a * b * b + b ^ 2 * ‖w₂‖ ^ 2 := by
                rw [← hw0_sq, ← hb_eq, ← hw2_sq]
          _ = ‖w₂‖ ^ 2 * (‖w₂‖ ^ 2 * ‖w₀‖ ^ 2 - (inner ℝ w₂ w₀) ^ 2) := by
                dsimp only [a, b]; ring
          _ = 0 := by rw [hcol_w, sub_self, mul_zero]
      have hAz_zero : A_d.linear z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hAz_sq)
      let t : ℝ := ρ₀ / (2 * ‖z‖)
      have ht_pos : 0 < t := div_pos hρ₀_pos (by positivity)
      let u₁ : R3 := u_star + t • z
      have hu₁_U₀ : u₁ ∈ U₀ := by
        refine ⟨?_, ?_⟩
        · simp [u₁, hu_star_1, hz1]
        · have hdiff : u₁ - u_star = t • z := by simp [u₁]
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
          have ht_mul : t * ‖z‖ = ρ₀ / 2 := by
            dsimp only [t]
            field_simp [ne_of_gt hz_pos]
          rw [ht_mul]
          linarith
      have hAd_eq : A_d u₁ = A_d u_star := by
        apply sub_eq_zero.mp
        rw [hAff_sub]
        have hdiff : u₁ - u_star = t • z := by simp [u₁]
        rw [hdiff, map_smul, hAz_zero, smul_zero]
      have hu_eq : u₁ = u_star := hInj_Ad hu₁_U₀ hu_star_U₀ hAd_eq
      have h0_eq : u₁ 0 = u_star 0 := congrArg (fun x : R3 => x 0) hu_eq
      simp [u₁, hz0] at h0_eq
      rcases h0_eq with h | h
      · linarith
      · dsimp only [a] at h
        linarith
  have hNorm_ν_pos : 0 < ‖ν‖ := by rwa [hNorm_ν_eq]

  
  
  
  let rad02 : R3 → ℝ := fun x => max (|x 0 - 2|) (|x 2|)
  have hCont_rad02 : Continuous rad02 :=
    ((hCont_coord 0).sub continuous_const).abs.max (hCont_coord 2).abs

  have hScale2D : ∀ (x : R3) (τ : ℝ), rad02 x ≤ 1 / 2 → |τ| < 1 / 2 →
      let x_τ := x + τ • BraidClosure.mkR3 (x 0 - 2) 0 (x 2)
      x_τ 1 = x 1 ∧ rad02 x_τ = (1 + τ) * rad02 x ∧ ‖x_τ - x‖ ≤ |τ| := by
    intro x τ hrad hτ
    dsimp only
    set v_r : R3 := BraidClosure.mkR3 (x 0 - 2) 0 (x 2)
    set x_τ : R3 := x + τ • v_r
    have hτ_bounds : -(1 / 2 : ℝ) < τ ∧ τ < 1 / 2 := abs_lt.mp hτ
    have h1τ : 0 < 1 + τ := by linarith
    have hx1 : x_τ 1 = x 1 := by simp [x_τ, v_r, hmk1]
    have hx0 : x_τ 0 - 2 = (1 + τ) * (x 0 - 2) := by
      simp [x_τ, v_r, hmk0]
      ring
    have hx2 : x_τ 2 = (1 + τ) * x 2 := by
      simp [x_τ, v_r, hmk2]
      ring
    have hrad_τ : rad02 x_τ = (1 + τ) * rad02 x := by
      dsimp only [rad02]
      rw [hx0, hx2, abs_mul, abs_mul, abs_of_pos h1τ]
      cases le_total (|x 0 - 2|) (|x 2|) with
      | inl hle =>
          rw [max_eq_right hle,
            max_eq_right (mul_le_mul_of_nonneg_left hle (le_of_lt h1τ))]
      | inr hge =>
          rw [max_eq_left hge,
            max_eq_left (mul_le_mul_of_nonneg_left hge (le_of_lt h1τ))]
    have hvr_norm : ‖v_r‖ ≤ 1 := by
      apply hNormLe_of_sq v_r 1 (by norm_num)
      have h0_le : |x 0 - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hrad
      have h2_le : |x 2| ≤ 1 / 2 := le_trans (le_max_right _ _) hrad
      have h0_b := abs_le.mp h0_le
      have h2_b := abs_le.mp h2_le
      simp only [v_r, hmk0, hmk1, hmk2]
      nlinarith
    have hdist_τ : ‖x_τ - x‖ ≤ |τ| := by
      have hdiff : x_τ - x = τ • v_r := by simp [x_τ]
      rw [hdiff, norm_smul, Real.norm_eq_abs]
      nlinarith [abs_nonneg τ]
    exact ⟨hx1, hrad_τ, hdist_τ⟩

  have hMid_iff : ∀ u : R3,
      u ∈ annModelMid ↔ 19 / 64 ≤ rad02 u ∧ rad02 u ≤ 29 / 64 ∧ u 1 = 0 := by
    intro u
    constructor
    · rintro ⟨hu_ann, h19, h29, hu1⟩
      have hu0 : 0 ≤ u 0 := hu_ann.2.1
      have hpl : plTorusDist u = rad02 u := by
        dsimp only [plTorusDist, rad02]
        rw [hu1, abs_zero, abs_of_nonneg hu0, max_eq_left hu0]
      rw [hpl] at h19 h29
      exact ⟨h19, h29, hu1⟩
    · rintro ⟨h19, h29, hu1⟩
      have hu_mk : BraidClosure.mkR3 (u 0) 0 (u 2) = u := by
        apply hExtR3
        · exact hmk0 _ _ _
        · rw [hmk1, hu1]
        · exact hmk2 _ _ _
      obtain ⟨hu0_32, hpl⟩ :=
        hDistIndep u 0 (by dsimp only [rad02] at h29; linarith) (by norm_num)
      rw [hu_mk] at hpl
      refine ⟨⟨⟨?_, ?_⟩, by linarith, ?_⟩, ?_, ?_, hu1⟩
      · rw [hpl]; dsimp only [rad02] at h19; linarith
      · rw [hpl]; dsimp only [rad02] at h29; linarith
      · rw [hu1, abs_zero]; norm_num
      · rw [hpl]; exact h19
      · rw [hpl]; exact h29

  have hu_star_rad : 19 / 64 < rad02 u_star ∧ rad02 u_star < 29 / 64 := by
    obtain ⟨h19, h29, _⟩ := (hMid_iff u_star).mp hu_star_mid
    let τ₀ : ℝ := min (ρ₀ / 2) (1 / 4)
    have hτ₀_pos : 0 < τ₀ := lt_min (half_pos hρ₀_pos) (by norm_num)
    have hτ₀_lt12 : τ₀ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hτ₀_ltρ₀ : τ₀ < ρ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    
    obtain ⟨hp1, hprad, hpnorm⟩ :=
      hScale2D u_star τ₀ (by linarith) (by rwa [abs_of_pos hτ₀_pos])
    set u_p := u_star + τ₀ • BraidClosure.mkR3 (u_star 0 - 2) 0 (u_star 2)
    have hup_U₀ : u_p ∈ U₀ := by
      refine ⟨by rw [hp1, hu_star_1], ?_⟩
      rw [abs_of_pos hτ₀_pos] at hpnorm
      exact lt_of_le_of_lt hpnorm hτ₀_ltρ₀
    have hup_29 : rad02 u_p ≤ 29 / 64 := ((hMid_iff u_p).mp (hU₀_sub_mid hup_U₀)).2.1
    
    obtain ⟨hm1, hmrad, hmnorm⟩ :=
      hScale2D u_star (-τ₀) (by linarith) (by rwa [abs_neg, abs_of_pos hτ₀_pos])
    set u_m := u_star + (-τ₀) • BraidClosure.mkR3 (u_star 0 - 2) 0 (u_star 2)
    have hum_U₀ : u_m ∈ U₀ := by
      refine ⟨by rw [hm1, hu_star_1], ?_⟩
      rw [abs_neg, abs_of_pos hτ₀_pos] at hmnorm
      exact lt_of_le_of_lt hmnorm hτ₀_ltρ₀
    have hum_19 : 19 / 64 ≤ rad02 u_m := ((hMid_iff u_m).mp (hU₀_sub_mid hum_U₀)).1
    have hmul_pos : 0 < τ₀ * rad02 u_star := mul_pos hτ₀_pos (by linarith)
    constructor <;> linarith

  
  let X_ext : Set R3 := chartSlice C.S_ext (-1) 1
  let O_ext : Set R3 := {x : R3 | r_lo < rad02 x ∧ rad02 x < r_hi ∧ |x 1| < 1}
  have hXext_iff : ∀ x : R3,
      x ∈ X_ext ↔ r_lo ≤ rad02 x ∧ rad02 x ≤ r_hi ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 := by
    intro x
    simp only [X_ext, chartSlice, hC_ext, cecc_ann2DClosed, Set.mem_setOf,
      hmk0, hmk1, hmk2, rad02]
    tauto
  have hOpen_Oext : IsOpen O_ext :=
    (isOpen_lt continuous_const hCont_rad02).inter
      ((isOpen_lt hCont_rad02 continuous_const).inter
        (isOpen_lt (hCont_coord 1).abs continuous_const))
  have hInt_Xext : interior X_ext = O_ext := by
    apply Set.Subset.antisymm
    · intro x hx
      have hx_ext := (hXext_iff x).mp (interior_subset hx)
      obtain ⟨η, hη_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have hBall_ext : Metric.ball x η ⊆ X_ext := Set.Subset.trans hBall interior_subset
      
      have hx1_lt : x 1 < 1 := by
        let y := x + (η / 2) • e₁
        have hy : y ∈ X_ext := by
          apply hBall_ext
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : y - x = (η / 2) • e₁ := by simp [y]
          rw [hdiff, norm_smul, Real.norm_eq_abs, hNorm_e1, mul_one,
            abs_of_pos (half_pos hη_pos)]
          linarith
        have hy1 := ((hXext_iff y).mp hy).2.2.2
        simp [y, e₁, hmk1] at hy1
        linarith
      have hx1_gt : -1 < x 1 := by
        let y := x - (η / 2) • e₁
        have hy : y ∈ X_ext := by
          apply hBall_ext
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : y - x = -((η / 2) • e₁) := by simp [y]
          rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, hNorm_e1, mul_one,
            abs_of_pos (half_pos hη_pos)]
          linarith
        have hy1 := ((hXext_iff y).mp hy).2.2.1
        simp [y, e₁, hmk1] at hy1
        linarith
      
      let τ₁ : ℝ := min (η / 2) (1 / 4)
      have hτ₁_pos : 0 < τ₁ := lt_min (half_pos hη_pos) (by norm_num)
      have hτ₁_lt12 : τ₁ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hτ₁_ltη : τ₁ < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hrad_le12 : rad02 x ≤ 1 / 2 := by linarith [hx_ext.2.1, hr.2.2.2.1, hr.2.2.2.2]
      have hrad_pos : 0 < rad02 x := by linarith [hx_ext.1, hr.1, hr.2.1]
      obtain ⟨_, hprad, hpnorm⟩ :=
        hScale2D x τ₁ hrad_le12 (by rwa [abs_of_pos hτ₁_pos])
      have hxp_ext : x + τ₁ • BraidClosure.mkR3 (x 0 - 2) 0 (x 2) ∈ X_ext := by
        apply hBall_ext
        rw [Metric.mem_ball, dist_eq_norm]
        rw [abs_of_pos hτ₁_pos] at hpnorm
        exact lt_of_le_of_lt hpnorm hτ₁_ltη
      have hxp_hi := ((hXext_iff _).mp hxp_ext).2.1
      obtain ⟨_, hmrad, hmnorm⟩ :=
        hScale2D x (-τ₁) hrad_le12 (by rwa [abs_neg, abs_of_pos hτ₁_pos])
      have hxm_ext : x + (-τ₁) • BraidClosure.mkR3 (x 0 - 2) 0 (x 2) ∈ X_ext := by
        apply hBall_ext
        rw [Metric.mem_ball, dist_eq_norm]
        rw [abs_neg, abs_of_pos hτ₁_pos] at hmnorm
        exact lt_of_le_of_lt hmnorm hτ₁_ltη
      have hxm_lo := ((hXext_iff _).mp hxm_ext).1
      have hmul_pos : 0 < τ₁ * rad02 x := mul_pos hτ₁_pos hrad_pos
      exact ⟨by linarith, by linarith, abs_lt.mpr ⟨hx1_gt, hx1_lt⟩⟩
    · apply interior_maximal _ hOpen_Oext
      intro x ⟨hlo, hhi, hx1⟩
      obtain ⟨h1_gt, h1_lt⟩ := abs_lt.mp hx1
      exact (hXext_iff x).mpr ⟨le_of_lt hlo, le_of_lt hhi, le_of_lt h1_gt, le_of_lt h1_lt⟩

  obtain ⟨x_star, hx_star_int, hΨ_xstar⟩ := hImg_star
  have hx_star_O : x_star ∈ O_ext := hInt_Xext ▸ hx_star_int
  have hx_star_ext : x_star ∈ X_ext := interior_subset hx_star_int
  have hx_star_1 : x_star 1 = 0 :=
    hC_zero x_star hx_star_ext (hΨ_xstar ▸ ⟨u_star, hu_star_mid, rfl⟩)
  have hx_star_eq_u : x_star = u_star := by
    let w_star : R3 := BraidClosure.mkR3 (x_star 0) c (x_star 2)
    have hΨ_w : C.Ψ x_star = β w_star := by
      rw [hC_Ψ x_star, hx_star_1, mul_zero, add_zero]
    have hc_le : |c| ≤ 5 / 16 :=
      abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hrad_x_le : rad02 x_star ≤ 1 / 2 := by
      linarith [hx_star_O.2.1, hr.2.2.2.1, hr.2.2.2.2]
    have hpl_w : plTorusDist w_star = rad02 x_star :=
      (hDistIndep x_star c hrad_x_le hc_le).2
    have hw_sh : w_star ∈ plTorusShell r_sh_lo r_sh_hi :=
      ⟨by linarith [hpl_w, hx_star_O.1, hr.2.1],
       by linarith [hpl_w, hx_star_O.2.1, hr.2.2.2.1]⟩
    have hφ_w : Φ_col (C.Ψ x_star) = w_star := by
      rw [hΨ_w]; exact hInv_β w_star hw_sh
    have hsub_star : C.Ψ x_star ∈ annSubShell V_out O_sub Φ_col :=
      hSub_surf ⟨u_star, hu_star_mid, hΨ_xstar.symm⟩
    have hx_19 : 19 / 64 ≤ rad02 x_star := by
      have := hsub_star.2.1; rwa [hφ_w, hpl_w] at this
    have hx_29 : rad02 x_star ≤ 29 / 64 := by
      have := hsub_star.2.2; rwa [hφ_w, hpl_w] at this
    have hx_mid : x_star ∈ annModelMid :=
      (hMid_iff x_star).mpr ⟨hx_19, hx_29, hx_star_1⟩
    have hf_x : f_ann x_star = β w_star :=
      hEq_f x_star hx_mid hx_star_O.1 hx_star_O.2.1
    apply hInj_f hx_mid hu_star_mid
    rw [hf_x, ← hΨ_w, hΨ_xstar]

  let r_min : ℝ := max r_lo (19 / 64)
  let r_max : ℝ := min r_hi (29 / 64)
  have hu_star_rmin : r_min < rad02 u_star :=
    max_lt (hx_star_eq_u ▸ hx_star_O.1) hu_star_rad.1
  have hu_star_rmax : rad02 u_star < r_max :=
    lt_min (hx_star_eq_u ▸ hx_star_O.2.1) hu_star_rad.2

  
  let T_fwd : R3 → R3 := fun x => BraidClosure.mkR3 (x 0) (c + (1 / 64 : ℝ) * x 1) (x 2)
  obtain ⟨cells_ext, hPart_cells_ext⟩ := hPart_ext
  have hPart_Xext : IsPolyCellPartition X_ext cells_ext := by
    simpa [X_ext, hC_ext] using hPart_cells_ext
  have hPA_Tfwd : IsPiecewiseAffineMapOn X_ext T_fwd := by
    have hg0 : IsGlobalPA (fun x : R3 => x 0) := by
      have h := hLat.1 e₀ 0
      have heq : (fun x : R3 => inner ℝ e₀ x + 0) = (fun x : R3 => x 0) := by
        ext x; simp [hInnerR3, e₀, hmk0, hmk1, hmk2]
      rwa [heq] at h
    have hg1 : IsGlobalPA (fun x : R3 => c + (1 / 64 : ℝ) * x 1) := by
      have h := hLat.1 ((1 / 64 : ℝ) • e₁) c
      have heq : (fun x : R3 => inner ℝ ((1 / 64 : ℝ) • e₁) x + c) =
          (fun x : R3 => c + (1 / 64 : ℝ) * x 1) := by
        ext x; simp [hInnerR3, e₁, hmk0, hmk1, hmk2]; ring
      rwa [heq] at h
    have hg2 : IsGlobalPA (fun x : R3 => x 2) := by
      have h := hLat.1 e₂ 0
      have heq : (fun x : R3 => inner ℝ e₂ x + 0) = (fun x : R3 => x 2) := by
        ext x; simp [hInnerR3, e₂, hmk0, hmk1, hmk2]
      rwa [heq] at h
    exact hLat.2.2.2 X_ext cells_ext _ _ _ hPart_Xext hg0 hg1 hg2

  have hMaps_Tfwd : Set.MapsTo T_fwd X_ext (plTorusShell r_sh_lo r_sh_hi) := by
    intro x hx
    obtain ⟨hlo, hhi, h1a, h1b⟩ := (hXext_iff x).mp hx
    have hy1_le : |c + (1 / 64 : ℝ) * x 1| ≤ 5 / 16 :=
      abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hpl : plTorusDist (T_fwd x) = rad02 x :=
      (hDistIndep x (c + (1 / 64 : ℝ) * x 1) (by linarith [hr.2.2.2.1, hr.2.2.2.2]) hy1_le).2
    exact ⟨by linarith [hpl, hr.2.1], by linarith [hpl, hr.2.2.2.1]⟩

  rcases hOri_β with ⟨hCont_β, cells_β, hPart_β, hAff_β⟩
  have hPA_β : IsPiecewiseAffineMapOn (plTorusShell r_sh_lo r_sh_hi) β :=
    ⟨hCont_β, cells_β, hPart_β, fun H hH =>
      let ⟨B, _, hEq⟩ := hAff_β H hH
      ⟨B, hEq⟩⟩
  have hPA_Ψ : IsPiecewiseAffineMapOn X_ext C.Ψ := by
    have hcomp := hTK.1 X_ext (plTorusShell r_sh_lo r_sh_hi) T_fwd β hPA_Tfwd hMaps_Tfwd hPA_β
    have heq : (fun x : R3 => β (T_fwd x)) = C.Ψ := funext (fun x => (hC_Ψ x).symm)
    rwa [heq] at hcomp

  have hLeftInv_Ψ : ∀ x ∈ X_ext, C.Ψ_inv (C.Ψ x) = x := by
    intro x hx
    have hw : T_fwd x ∈ plTorusShell r_sh_lo r_sh_hi := hMaps_Tfwd hx
    have hφ : Φ_col (C.Ψ x) = T_fwd x := by
      rw [hC_Ψ x]; exact hInv_β (T_fwd x) hw
    rw [hC_Ψinv (C.Ψ x), hφ]
    apply hExtR3 <;> simp [T_fwd, hmk0, hmk1, hmk2]

  have hInj_Ψ : Set.InjOn C.Ψ X_ext := by
    intro x₁ hx₁ x₂ hx₂ hEq
    rw [← hLeftInv_Ψ x₁ hx₁, ← hLeftInv_Ψ x₂ hx₂, hEq]

  have hComp_Xext : IsCompact X_ext := by simpa [X_ext, hC_ext] using hComp_ext
  let X_core : Set R3 := {x : R3 | r_min < rad02 x ∧ rad02 x < r_max ∧ |x 1| < 1}
  let X_core_p : Set R3 := {x : R3 | x ∈ X_core ∧ 0 < x 1}
  let X_core_m : Set R3 := {x : R3 | x ∈ X_core ∧ x 1 < 0}
  have hOpen_Xcore : IsOpen X_core :=
    (isOpen_lt continuous_const hCont_rad02).inter
      ((isOpen_lt hCont_rad02 continuous_const).inter
        (isOpen_lt (hCont_coord 1).abs continuous_const))
  have hOpen_Xcore_p : IsOpen X_core_p :=
    hOpen_Xcore.inter (isOpen_lt continuous_const (hCont_coord 1))
  have hOpen_Xcore_m : IsOpen X_core_m :=
    hOpen_Xcore.inter (isOpen_lt (hCont_coord 1) continuous_const)
  have hXcore_sub_int : X_core ⊆ interior X_ext := by
    rw [hInt_Xext]
    intro x ⟨hlo, hhi, hx1⟩
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hlo,
      lt_of_lt_of_le hhi (min_le_left _ _), hx1⟩

  let V_core : Set R3 := C.Ψ '' X_core
  let V_core_p : Set R3 := C.Ψ '' X_core_p
  let V_core_m : Set R3 := C.Ψ '' X_core_m
  have hOpen_Vcore : IsOpen V_core :=
    hTK.2.2.1 X_ext X_core C.Ψ hComp_Xext hPA_Ψ hInj_Ψ hOpen_Xcore hXcore_sub_int
  have hOpen_Vp : IsOpen V_core_p :=
    hTK.2.2.1 X_ext X_core_p C.Ψ hComp_Xext hPA_Ψ hInj_Ψ hOpen_Xcore_p
      (fun _ hx => hXcore_sub_int hx.1)
  have hOpen_Vm : IsOpen V_core_m :=
    hTK.2.2.1 X_ext X_core_m C.Ψ hComp_Xext hPA_Ψ hInj_Ψ hOpen_Xcore_m
      (fun _ hx => hXcore_sub_int hx.1)
  have hDisj_V : Disjoint V_core_p V_core_m := by
    rw [Set.disjoint_left]
    rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    have hx_eq : x₁ = x₂ :=
      hInj_Ψ (interior_subset (hXcore_sub_int hx₁.1))
        (interior_subset (hXcore_sub_int hx₂.1)) hEq.symm
    subst hx_eq
    linarith [hx₁.2, hx₂.2]
  have hVcore_split : V_core \ (f_ann '' annModelMid) ⊆ V_core_p ∪ V_core_m := by
    rintro y ⟨⟨x, hx_core, rfl⟩, hy_not_surf⟩
    rcases lt_trichotomy (x 1) 0 with hneg | hzero | hpos
    · exact Or.inr ⟨x, ⟨hx_core, hneg⟩, rfl⟩
    · exfalso
      apply hy_not_surf
      have hx_mid : x ∈ annModelMid :=
        (hMid_iff x).mpr ⟨le_of_lt (lt_of_le_of_lt (le_max_right _ _) hx_core.1),
          le_of_lt (lt_of_lt_of_le hx_core.2.1 (min_le_right _ _)), hzero⟩
      refine ⟨x, hx_mid, ?_⟩
      rw [hEq_f x hx_mid (lt_of_le_of_lt (le_max_left _ _) hx_core.1)
        (lt_of_lt_of_le hx_core.2.1 (min_le_left _ _)),
        hC_Ψ x, hzero, mul_zero, add_zero]
    · exact Or.inl ⟨x, ⟨hx_core, hpos⟩, rfl⟩

  
  have hu_star_core : u_star ∈ X_core :=
    ⟨hu_star_rmin, hu_star_rmax, by simp [hu_star_1]⟩
  have hf_star_Vcore : f_ann u_star ∈ V_core :=
    ⟨u_star, hu_star_core, hx_star_eq_u ▸ hΨ_xstar⟩
  obtain ⟨R_V, hRV_pos, hBall_RV⟩ :=
    Metric.isOpen_iff.mp hOpen_Vcore (f_ann u_star) hf_star_Vcore

  let K_near : Set R3 := {u : R3 | u 1 = 0 ∧ ‖u - u_star‖ ≤ ρ₀ / 2}
  have hKnear_U₀ : K_near ⊆ U₀ :=
    fun u ⟨hu1, hle⟩ => ⟨hu1, lt_of_le_of_lt hle (by linarith)⟩
  have hKnear_mid : K_near ⊆ annModelMid := fun u hu => hU₀_sub_mid (hKnear_U₀ hu)
  have hComp_Knear : IsCompact K_near := by
    apply IsCompact.of_isClosed_subset (isCompact_closedBall u_star (ρ₀ / 2))
    · exact (isClosed_eq (hCont_coord 1) continuous_const).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
    · intro u hu
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hu.2

  let K_rest : Set R3 := {u : R3 | u ∈ annModelMid ∧ ρ₀ ≤ ‖u - u_star‖}
  have hClosed_mid : IsClosed annModelMid := by
    have heq : annModelMid =
        {u : R3 | 19 / 64 ≤ rad02 u ∧ rad02 u ≤ 29 / 64 ∧ u 1 = 0} :=
      Set.ext hMid_iff
    rw [heq]
    exact (isClosed_le continuous_const hCont_rad02).inter
      ((isClosed_le hCont_rad02 continuous_const).inter
        (isClosed_eq (hCont_coord 1) continuous_const))
  have hComp_Krest : IsCompact K_rest := by
    apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 4)
    · exact hClosed_mid.inter
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    · intro u ⟨hu_mid, _⟩
      obtain ⟨_, h29, hu1⟩ := (hMid_iff u).mp hu_mid
      rw [Metric.mem_closedBall, dist_zero_right]
      apply hNormLe_of_sq u 4 (by norm_num)
      have h0_b := abs_le.mp (le_trans (le_max_left _ _) h29)
      have h2_b := abs_le.mp (le_trans (le_max_right _ _) h29)
      rw [hu1]
      nlinarith
  have hNe_Krest : K_rest.Nonempty := by
    let p_a : R3 := BraidClosure.mkR3 (2 + 19 / 64) 0 0
    let p_b : R3 := BraidClosure.mkR3 (2 + 29 / 64) 0 0
    have hpa_mid : p_a ∈ annModelMid := by
      rw [hMid_iff]
      simp [p_a, rad02, hmk0, hmk1, hmk2]
      norm_num
    have hpb_mid : p_b ∈ annModelMid := by
      rw [hMid_iff]
      simp [p_b, rad02, hmk0, hmk1, hmk2]
      norm_num
    by_cases ha : ρ₀ ≤ ‖p_a - u_star‖
    · exact ⟨p_a, hpa_mid, ha⟩
    · refine ⟨p_b, hpb_mid, ?_⟩
      by_contra hb
      have ha_lt : ‖p_a - u_star‖ < ρ₀ := not_le.mp ha
      have hb_lt : ‖p_b - u_star‖ < ρ₀ := not_le.mp hb
      have hdiff_eq : p_b - p_a = (p_b - u_star) - (p_a - u_star) := by abel
      have htri : ‖p_b - p_a‖ ≤ ‖p_b - u_star‖ + ‖p_a - u_star‖ := by
        rw [hdiff_eq]; exact norm_sub_le _ _
      have h0_diff : (p_b - p_a) 0 = 5 / 32 := by
        simp [p_a, p_b, hmk0]
        norm_num
      have hnorm_sq := hNormSqR3 (p_b - p_a)
      rw [h0_diff] at hnorm_sq
      have hnorm_ge : 5 / 32 ≤ ‖p_b - p_a‖ := by
        nlinarith [norm_nonneg (p_b - p_a), sq_nonneg ((p_b - p_a) 1), sq_nonneg ((p_b - p_a) 2)]
      linarith [hρ₀_le16]

  let K_prod : Set (R3 × R3) := (f_ann '' K_near) ×ˢ (f_ann '' K_rest)
  have hComp_Kprod : IsCompact K_prod :=
    (hComp_Knear.image_of_continuousOn (hCont_f.mono hKnear_mid)).prod
      (hComp_Krest.image_of_continuousOn (hCont_f.mono (fun _ hu => hu.1)))
  have hNe_Kprod : K_prod.Nonempty := by
    obtain ⟨u_r, hu_r⟩ := hNe_Krest
    exact ⟨(f_ann u_star, f_ann u_r),
      ⟨u_star, ⟨hu_star_1, by simpa using le_of_lt (half_pos hρ₀_pos)⟩, rfl⟩,
      ⟨u_r, hu_r, rfl⟩⟩
  obtain ⟨q_min, hq_min_in, hq_min_le⟩ :=
    hComp_Kprod.exists_isMinOn hNe_Kprod (continuous_fst.sub continuous_snd).norm.continuousOn
  let d_clear : ℝ := ‖q_min.1 - q_min.2‖
  have hd_clear_pos : 0 < d_clear := by
    rcases hq_min_in with ⟨⟨u_a, hu_a, ha_eq⟩, ⟨u_b, hu_b, hb_eq⟩⟩
    dsimp only [d_clear]
    rw [← ha_eq, ← hb_eq, norm_sub_pos_iff]
    intro hf_eq
    have hu_eq : u_a = u_b := hInj_f (hKnear_mid hu_a) hu_b.1 hf_eq
    subst hu_eq
    linarith [hu_a.2, hu_b.2, hρ₀_pos]
  have hd_clear_bound : ∀ u ∈ K_near, ∀ u' ∈ K_rest, d_clear ≤ ‖f_ann u - f_ann u'‖ := by
    intro u hu u' hu'
    exact isMinOn_iff.mp hq_min_le (f_ann u, f_ann u') ⟨⟨u, hu, rfl⟩, ⟨u', hu', rfl⟩⟩

  have hCont_Ad : Continuous A_d := AffineMap.continuous_of_finiteDimensional A_d
  have hf_star_Ad : f_ann u_star = A_d u_star := hEq_Ad hu_star_tri
  obtain ⟨ρ_A, hρA_pos, hBall_ρA⟩ :=
    Metric.continuous_iff.mp hCont_Ad u_star (R_V / 2) (half_pos hRV_pos)

  let ρ₁ : ℝ := min (ρ₀ / 2) ρ_A
  have hρ₁_pos : 0 < ρ₁ := lt_min (half_pos hρ₀_pos) hρA_pos
  let D_ρ₁ : Set R3 := {u : R3 | u 1 = 0 ∧ ‖u - u_star‖ < ρ₁}
  let δ_n : ℝ := min (R_V / (2 * ‖ν‖)) (d_clear / ‖ν‖)
  have hδn_pos : 0 < δ_n :=
    lt_min (div_pos hRV_pos (by positivity)) (div_pos hd_clear_pos hNorm_ν_pos)
  let Ω : Set (R3 × ℝ) := D_ρ₁ ×ˢ Set.Ioo (0 : ℝ) δ_n
  let Φ_p : R3 × ℝ → R3 := fun p => A_d p.1 + p.2 • ν
  let Φ_m : R3 × ℝ → R3 := fun p => A_d p.1 - p.2 • ν
  have hCont_Φp : Continuous Φ_p :=
    (hCont_Ad.comp continuous_fst).add (continuous_snd.smul continuous_const)
  have hCont_Φm : Continuous Φ_m :=
    (hCont_Ad.comp continuous_fst).sub (continuous_snd.smul continuous_const)

  
  have hΦ_maps : ∀ (ε_s : ℝ), (ε_s = 1 ∨ ε_s = -1) →
      ∀ p ∈ Ω, A_d p.1 + (ε_s * p.2) • ν ∈ V_core_p ∪ V_core_m := by
    rintro ε_s hε_s ⟨u, s⟩ ⟨⟨hu1, hu_dist⟩, ⟨hs_pos, hs_lt⟩⟩
    dsimp only at hu1 hu_dist hs_pos hs_lt ⊢
    have hε_abs : |ε_s| = 1 := by rcases hε_s with rfl | rfl <;> norm_num
    have hu_Knear : u ∈ K_near := ⟨hu1, le_trans (le_of_lt hu_dist) (min_le_left _ _)⟩
    have hu_ρA : dist u u_star < ρ_A := by
      rw [dist_eq_norm]; exact lt_of_lt_of_le hu_dist (min_le_right _ _)
    have hAd_u_close : ‖A_d u - f_ann u_star‖ < R_V / 2 := by
      rw [hf_star_Ad, ← dist_eq_norm]
      exact hBall_ρA u hu_ρA
    have hs_RV : s * ‖ν‖ < R_V / 2 := by
      have hs1 : s < R_V / (2 * ‖ν‖) := lt_of_lt_of_le hs_lt (min_le_left _ _)
      have hmul := mul_lt_mul_of_pos_right hs1 hNorm_ν_pos
      have hrhs : (R_V / (2 * ‖ν‖)) * ‖ν‖ = R_V / 2 := by
        field_simp [ne_of_gt hNorm_ν_pos]
      rwa [hrhs] at hmul
    have hs_dc : s * ‖ν‖ < d_clear := by
      have hs1 : s < d_clear / ‖ν‖ := lt_of_lt_of_le hs_lt (min_le_right _ _)
      rwa [lt_div_iff₀ hNorm_ν_pos] at hs1
    apply hVcore_split
    refine ⟨?_, ?_⟩
    · apply hBall_RV
      rw [Metric.mem_ball, dist_eq_norm]
      have hsplit : A_d u + (ε_s * s) • ν - f_ann u_star =
          (A_d u - f_ann u_star) + (ε_s * s) • ν := by abel
      rw [hsplit]
      have htri := norm_add_le (A_d u - f_ann u_star) ((ε_s * s) • ν)
      have hsm : ‖(ε_s * s) • ν‖ = s * ‖ν‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, hε_abs, one_mul, abs_of_pos hs_pos]
      linarith
    · rintro ⟨u', hu'_mid, hEq_surf⟩
      have hf_u : f_ann u = A_d u := hEq_Ad (hU₀_sub_tri (hKnear_U₀ hu_Knear))
      have hnorm_diff : ‖f_ann u - f_ann u'‖ < d_clear := by
        have hdiff : f_ann u - f_ann u' = -((ε_s * s) • ν) := by
          rw [hf_u, hEq_surf]; abel
        rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul, hε_abs, one_mul,
          abs_of_pos hs_pos]
        exact hs_dc
      have hu'_not_rest : u' ∉ K_rest :=
        fun hrest => not_le_of_gt hnorm_diff (hd_clear_bound u hu_Knear u' hrest)
      have hu'_lt_ρ₀ : ‖u' - u_star‖ < ρ₀ :=
        not_le.mp (fun hge => hu'_not_rest ⟨hu'_mid, hge⟩)
      have hu'_U₀ : u' ∈ U₀ := ⟨hu'_mid.2.2.2, hu'_lt_ρ₀⟩
      have hf_u' : f_ann u' = A_d u' := hEq_Ad (hU₀_sub_tri hu'_U₀)
      have hu'_sub_u : u' - u = (u' 0 - u 0) • e₀ + (u' 2 - u 2) • e₂ := by
        apply hExtR3 <;> simp [e₀, e₂, hmk0, hmk1, hmk2, hu'_mid.2.2.2, hu1]
      have hlin_eq : (ε_s * s) • ν = (u' 0 - u 0) • w₀ + (u' 2 - u 2) • w₂ := by
        have h1 : A_d u' - A_d u = (ε_s * s) • ν := by
          rw [← hf_u', hEq_surf]; abel
        rw [← h1, hAff_sub, hu'_sub_u, map_add, map_smul, map_smul, ← hw₀_def, ← hw₂_def]
      have hinner_eq := congrArg (inner ℝ ν) hlin_eq
      rw [inner_smul_right, real_inner_self_eq_norm_sq, inner_add_right,
        inner_smul_right, inner_smul_right, hν_w0, hν_w2] at hinner_eq
      simp only [mul_zero, add_zero] at hinner_eq
      have hsq_pos : 0 < s * ‖ν‖ ^ 2 := mul_pos hs_pos (sq_pos_of_pos hNorm_ν_pos)
      rcases hε_s with rfl | rfl <;> linarith

  have hΦp_Ω : ∀ p ∈ Ω, Φ_p p ∈ V_core_p ∪ V_core_m := by
    intro p hp
    simpa [Φ_p] using hΦ_maps 1 (Or.inl rfl) p hp
  have hΦm_Ω : ∀ p ∈ Ω, Φ_m p ∈ V_core_p ∪ V_core_m := by
    intro p hp
    have h := hΦ_maps (-1) (Or.inr rfl) p hp
    have heq : A_d p.1 + ((-1 : ℝ) * p.2) • ν = Φ_m p := by
      simp [Φ_m, sub_eq_add_neg]
    rwa [heq] at h

  
  
  
  let w_lift : R3 → R3 := fun u => BraidClosure.mkR3 (u 0) c (u 2)
  have hCont_wlift : Continuous w_lift := by
    have heq : w_lift = fun u : R3 => (u 0) • e₀ + c • e₁ + (u 2) • e₂ :=
      funext (fun u => hMkR3_decomp (u 0) c (u 2))
    rw [heq]
    exact (((hCont_coord 0).smul continuous_const).add continuous_const).add
      ((hCont_coord 2).smul continuous_const)

  let G_reg : Set R3 := {x : R3 | ‖x - u_star‖ < ρ₁ ∧ r_min < rad02 x ∧ rad02 x < r_max}
  have hOpen_Greg : IsOpen G_reg :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
      ((isOpen_lt continuous_const hCont_rad02).inter (isOpen_lt hCont_rad02 continuous_const))
  have hu_star_Greg : u_star ∈ G_reg :=
    ⟨by simpa using hρ₁_pos, hu_star_rmin, hu_star_rmax⟩

  have hOpen_avoid : ∀ L : List (R3 × ℝ),
      IsOpen {u : R3 | ∀ p ∈ L, inner ℝ p.1 (w_lift u) ≠ p.2} := by
    intro L
    induction L with
    | nil =>
        have heq : {u : R3 | ∀ p ∈ ([] : List (R3 × ℝ)), inner ℝ p.1 (w_lift u) ≠ p.2} =
            Set.univ := by ext u; simp
        rw [heq]; exact isOpen_univ
    | cons q L' ih =>
        have heq : {u : R3 | ∀ p ∈ q :: L', inner ℝ p.1 (w_lift u) ≠ p.2} =
            {u : R3 | inner ℝ q.1 (w_lift u) = q.2}ᶜ ∩
              {u : R3 | ∀ p ∈ L', inner ℝ p.1 (w_lift u) ≠ p.2} := by
          ext u; simp
        rw [heq]
        exact ((isClosed_eq ((hCont_inner_const q.1).comp hCont_wlift)
          continuous_const).isOpen_compl).inter ih

  have hAvoidTrans : ∀ L : List (R3 × ℝ),
      (∀ p ∈ L, p.1 0 ≠ 0 ∨ p.1 2 ≠ 0) →
      ∃ u ∈ G_reg, u 1 = 0 ∧ ∀ p ∈ L, inner ℝ p.1 (w_lift u) ≠ p.2 := by
    intro L hL
    induction L with
    | nil => exact ⟨u_star, hu_star_Greg, hu_star_1, by simp⟩
    | cons q L' ih =>
        have hq : q.1 0 ≠ 0 ∨ q.1 2 ≠ 0 := hL q (by simp)
        obtain ⟨u', hu'_G, hu'_1, hu'_avoid⟩ := ih (fun p hp => hL p (by simp [hp]))
        by_cases hq_hit : inner ℝ q.1 (w_lift u') = q.2
        · let G' : Set R3 := G_reg ∩ {u : R3 | ∀ p ∈ L', inner ℝ p.1 (w_lift u) ≠ p.2}
          have hOpen_G' : IsOpen G' := hOpen_Greg.inter (hOpen_avoid L')
          obtain ⟨η, hη_pos, hBall_G'⟩ :=
            Metric.isOpen_iff.mp hOpen_G' u' ⟨hu'_G, hu'_avoid⟩
          let d_q : R3 := BraidClosure.mkR3 (q.1 0) 0 (q.1 2)
          have hdq_sq_pos : 0 < (q.1 0) ^ 2 + (q.1 2) ^ 2 := by
            rcases hq with h0 | h2
            · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (q.1 2)]
            · have := sq_pos_of_ne_zero h2; nlinarith [sq_nonneg (q.1 0)]
          have hdq_pos : 0 < ‖d_q‖ := by
            apply hNormPos_of_sq
            simp only [d_q, hmk0, hmk1, hmk2]
            linarith
          let t : ℝ := η / (2 * ‖d_q‖)
          have ht_pos : 0 < t := div_pos hη_pos (by positivity)
          let u : R3 := u' + t • d_q
          have hu_in_G' : u ∈ G' := by
            apply hBall_G'
            rw [Metric.mem_ball, dist_eq_norm]
            have hdiff : u - u' = t • d_q := by simp [u]
            rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
            have htmul : t * ‖d_q‖ = η / 2 := by
              dsimp only [t]
              field_simp [ne_of_gt hdq_pos]
            rw [htmul]
            linarith
          refine ⟨u, hu_in_G'.1, by simp [u, hu'_1, d_q, hmk1], ?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with hp_eq | hp'
          · rw [hp_eq]
            have hshift : inner ℝ q.1 (w_lift u) =
                inner ℝ q.1 (w_lift u') + t * ((q.1 0) ^ 2 + (q.1 2) ^ 2) := by
              simp [hInnerR3, w_lift, u, d_q, hmk0, hmk1, hmk2]
              ring
            rw [hshift, hq_hit]
            exact ne_of_gt (by linarith [mul_pos ht_pos hdq_sq_pos])
          · exact hu_in_G'.2 p hp'
        · exact ⟨u', hu'_G, hu'_1, fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hq_hit
            · exact hu'_avoid p hp'⟩

  let L_all : List (R3 × ℝ) := cells_β.flatMap id
  let L_trans : List (R3 × ℝ) := L_all.filter (fun p => decide (p.1 0 ≠ 0 ∨ p.1 2 ≠ 0))
  obtain ⟨u_reg, hu_reg_G, hu_reg_1, hu_reg_avoid⟩ :=
    hAvoidTrans L_trans (fun p hp => by
      have h := List.mem_filter.mp hp
      simpa using h.2)
  let w_reg : R3 := w_lift u_reg

  
  let W_sh : Set R3 := {w : R3 | r_sh_lo < rad02 w ∧ rad02 w < r_sh_hi ∧ |w 1| < 5 / 16}
  have hOpen_Wsh : IsOpen W_sh :=
    (isOpen_lt continuous_const hCont_rad02).inter
      ((isOpen_lt hCont_rad02 continuous_const).inter
        (isOpen_lt (hCont_coord 1).abs continuous_const))
  have hw_reg_Wsh : w_reg ∈ W_sh := by
    have hrad_eq : rad02 w_reg = rad02 u_reg := by simp [w_reg, w_lift, rad02, hmk0, hmk2]
    refine ⟨?_, ?_, ?_⟩
    · rw [hrad_eq]
      exact lt_of_lt_of_le hr.2.1 (le_trans (le_max_left _ _) (le_of_lt hu_reg_G.2.1))
    · rw [hrad_eq]
      exact lt_of_le_of_lt (le_trans (le_of_lt hu_reg_G.2.2) (min_le_left _ _)) hr.2.2.2.1
    · simp only [w_reg, w_lift, hmk1]
      exact abs_lt.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hWsh_sub_sh : W_sh ⊆ plTorusShell r_sh_lo r_sh_hi := by
    intro w ⟨hlo, hhi, hw1⟩
    have hmk_w : BraidClosure.mkR3 (w 0) (w 1) (w 2) = w := by
      apply hExtR3
      · exact hmk0 _ _ _
      · exact hmk1 _ _ _
      · exact hmk2 _ _ _
    have hpl := (hDistIndep w (w 1) (by linarith [hr.2.2.2.2]) (le_of_lt hw1)).2
    rw [hmk_w] at hpl
    exact ⟨by linarith [hpl], by linarith [hpl]⟩

  have hClosed_cell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
        have heq : polyCellSet [] = Set.univ := by ext w; simp [polyCellSet]
        rw [heq]; exact isClosed_univ
    | cons q H' ih =>
        have heq : polyCellSet (q :: H') =
            {w : R3 | inner ℝ q.1 w ≤ q.2} ∩ polyCellSet H' := by
          ext w; simp [polyCellSet]
        rw [heq]
        exact (isClosed_le (hCont_inner_const q.1) continuous_const).inter ih

  let W_cells : Set R3 :=
    {w : R3 | ∀ H ∈ cells_β, w_reg ∉ polyCellSet H → w ∉ polyCellSet H}
  have hOpen_Wcells : IsOpen W_cells := by
    suffices h : ∀ cs : List PolyCell3,
        IsOpen {w : R3 | ∀ H ∈ cs, w_reg ∉ polyCellSet H → w ∉ polyCellSet H} from h cells_β
    intro cs
    induction cs with
    | nil =>
        have heq : {w : R3 | ∀ H ∈ ([] : List PolyCell3),
            w_reg ∉ polyCellSet H → w ∉ polyCellSet H} = Set.univ := by ext w; simp
        rw [heq]; exact isOpen_univ
    | cons H cs' ih =>
        by_cases hwH : w_reg ∈ polyCellSet H
        · have heq : {w : R3 | ∀ H' ∈ H :: cs',
              w_reg ∉ polyCellSet H' → w ∉ polyCellSet H'} =
              {w : R3 | ∀ H' ∈ cs', w_reg ∉ polyCellSet H' → w ∉ polyCellSet H'} := by
            ext w; simp [hwH]
          rw [heq]; exact ih
        · have heq : {w : R3 | ∀ H' ∈ H :: cs',
              w_reg ∉ polyCellSet H' → w ∉ polyCellSet H'} =
              (polyCellSet H)ᶜ ∩
                {w : R3 | ∀ H' ∈ cs', w_reg ∉ polyCellSet H' → w ∉ polyCellSet H'} := by
            ext w; simp [hwH]
          rw [heq]; exact (hClosed_cell H).isOpen_compl.inter ih
  have hw_reg_Wcells : w_reg ∈ W_cells := fun _ _ hnot => hnot

  let W_slack : Set R3 :=
    {w : R3 | ∀ p ∈ L_all, inner ℝ p.1 w_reg < p.2 → inner ℝ p.1 w < p.2}
  have hOpen_Wslack : IsOpen W_slack := by
    suffices h : ∀ L : List (R3 × ℝ),
        IsOpen {w : R3 | ∀ p ∈ L, inner ℝ p.1 w_reg < p.2 → inner ℝ p.1 w < p.2} from h L_all
    intro L
    induction L with
    | nil =>
        have heq : {w : R3 | ∀ p ∈ ([] : List (R3 × ℝ)),
            inner ℝ p.1 w_reg < p.2 → inner ℝ p.1 w < p.2} = Set.univ := by ext w; simp
        rw [heq]; exact isOpen_univ
    | cons q L' ih =>
        by_cases hq : inner ℝ q.1 w_reg < q.2
        · have heq : {w : R3 | ∀ p ∈ q :: L',
              inner ℝ p.1 w_reg < p.2 → inner ℝ p.1 w < p.2} =
              {w : R3 | inner ℝ q.1 w < q.2} ∩
                {w : R3 | ∀ p ∈ L', inner ℝ p.1 w_reg < p.2 → inner ℝ p.1 w < p.2} := by
            ext w; simp [hq]
          rw [heq]
          exact (isOpen_lt (hCont_inner_const q.1) continuous_const).inter ih
        · have heq : {w : R3 | ∀ p ∈ q :: L',
              inner ℝ p.1 w_reg < p.2 → inner ℝ p.1 w < p.2} =
              {w : R3 | ∀ p ∈ L', inner ℝ p.1 w_reg < p.2 → inner ℝ p.1 w < p.2} := by
            ext w; simp [hq]
          rw [heq]; exact ih
  have hw_reg_Wslack : w_reg ∈ W_slack := fun _ _ hlt => hlt

  obtain ⟨ε_W, hεW_pos, hBall_εW⟩ :=
    Metric.isOpen_iff.mp (hOpen_Wsh.inter (hOpen_Wcells.inter hOpen_Wslack))
      w_reg ⟨hw_reg_Wsh, hw_reg_Wcells, hw_reg_Wslack⟩
  obtain ⟨ε_G, hεG_pos, hBall_εG⟩ :=
    Metric.isOpen_iff.mp hOpen_Greg u_reg hu_reg_G
  let ε₀ : ℝ := min ε_W ε_G
  have hε₀_pos : 0 < ε₀ := lt_min hεW_pos hεG_pos
  have hBall_wreg : Metric.ball w_reg ε₀ ⊆ W_sh ∩ (W_cells ∩ W_slack) :=
    fun w hw => hBall_εW (Metric.ball_subset_ball (min_le_left _ _) hw)
  have hBall_ureg : Metric.ball u_reg ε₀ ⊆ G_reg :=
    fun u hu => hBall_εG (Metric.ball_subset_ball (min_le_right _ _) hu)

  
  let w_plus : R3 := w_reg + (ε₀ / 2) • e₁
  let w_minus : R3 := w_reg - (ε₀ / 2) • e₁
  have hw_plus_ball : w_plus ∈ Metric.ball w_reg ε₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : w_plus - w_reg = (ε₀ / 2) • e₁ := by simp [w_plus]
    rw [hdiff, norm_smul, Real.norm_eq_abs, hNorm_e1, mul_one,
      abs_of_pos (half_pos hε₀_pos)]
    linarith
  have hw_minus_ball : w_minus ∈ Metric.ball w_reg ε₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : w_minus - w_reg = -((ε₀ / 2) • e₁) := by simp [w_minus]
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, hNorm_e1, mul_one,
      abs_of_pos (half_pos hε₀_pos)]
    linarith
  have hw_plus_sh : w_plus ∈ plTorusShell r_sh_lo r_sh_hi :=
    hWsh_sub_sh (hBall_wreg hw_plus_ball).1
  have hw_minus_sh : w_minus ∈ plTorusShell r_sh_lo r_sh_hi :=
    hWsh_sub_sh (hBall_wreg hw_minus_ball).1
  rw [hPart_β.2.2] at hw_plus_sh hw_minus_sh
  obtain ⟨H_p, hHp_mem, hw_plus_Hp⟩ := hw_plus_sh
  obtain ⟨H_m, hHm_mem, hw_minus_Hm⟩ := hw_minus_sh

  have hw_reg_Hp : w_reg ∈ polyCellSet H_p := by
    by_contra hnot
    exact ((hBall_wreg hw_plus_ball).2.1 H_p hHp_mem hnot) hw_plus_Hp
  have hw_reg_Hm : w_reg ∈ polyCellSet H_m := by
    by_contra hnot
    exact ((hBall_wreg hw_minus_ball).2.1 H_m hHm_mem hnot) hw_minus_Hm

  have hHalfBall_p : ∀ w ∈ Metric.ball w_reg ε₀, c ≤ w 1 → w ∈ polyCellSet H_p := by
    intro w hw_ball hcw p hp
    have hp_all : p ∈ L_all := List.mem_flatMap.mpr ⟨H_p, hHp_mem, hp⟩
    rcases lt_or_eq_of_le (hw_reg_Hp p hp) with hlt | heq
    · exact le_of_lt ((hBall_wreg hw_ball).2.2 p hp_all hlt)
    · have hp_not_trans : ¬ (p.1 0 ≠ 0 ∨ p.1 2 ≠ 0) := by
        intro htr
        have hp_tr : p ∈ L_trans :=
          List.mem_filter.mpr ⟨hp_all, decide_eq_true htr⟩
        exact hu_reg_avoid p hp_tr heq
      have hp0 : p.1 0 = 0 := by tauto
      have hp2 : p.1 2 = 0 := by tauto
      have hinner_p : ∀ z : R3, inner ℝ p.1 z = p.1 1 * z 1 := by
        intro z; simp [hInnerR3, hp0, hp2]
      have hreg_eq : p.1 1 * c = p.2 := by
        have h := heq; rw [hinner_p w_reg] at h
        simpa [w_reg, w_lift, hmk1] using h
      have hplus_le : p.1 1 * (c + ε₀ / 2) ≤ p.2 := by
        have h := hw_plus_Hp p hp; rw [hinner_p w_plus] at h
        simpa [w_plus, w_reg, w_lift, e₁, hmk1] using h
      have hp1_nonpos : p.1 1 ≤ 0 := by nlinarith [hε₀_pos]
      rw [hinner_p w]
      have hprod_nonpos : p.1 1 * (w 1 - c) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hp1_nonpos (by linarith)
      linarith

  have hHalfBall_m : ∀ w ∈ Metric.ball w_reg ε₀, w 1 ≤ c → w ∈ polyCellSet H_m := by
    intro w hw_ball hwc p hp
    have hp_all : p ∈ L_all := List.mem_flatMap.mpr ⟨H_m, hHm_mem, hp⟩
    rcases lt_or_eq_of_le (hw_reg_Hm p hp) with hlt | heq
    · exact le_of_lt ((hBall_wreg hw_ball).2.2 p hp_all hlt)
    · have hp_not_trans : ¬ (p.1 0 ≠ 0 ∨ p.1 2 ≠ 0) := by
        intro htr
        have hp_tr : p ∈ L_trans :=
          List.mem_filter.mpr ⟨hp_all, decide_eq_true htr⟩
        exact hu_reg_avoid p hp_tr heq
      have hp0 : p.1 0 = 0 := by tauto
      have hp2 : p.1 2 = 0 := by tauto
      have hinner_p : ∀ z : R3, inner ℝ p.1 z = p.1 1 * z 1 := by
        intro z; simp [hInnerR3, hp0, hp2]
      have hreg_eq : p.1 1 * c = p.2 := by
        have h := heq; rw [hinner_p w_reg] at h
        simpa [w_reg, w_lift, hmk1] using h
      have hminus_le : p.1 1 * (c - ε₀ / 2) ≤ p.2 := by
        have h := hw_minus_Hm p hp; rw [hinner_p w_minus] at h
        simpa [w_minus, w_reg, w_lift, e₁, hmk1] using h
      have hp1_nonneg : 0 ≤ p.1 1 := by nlinarith [hε₀_pos]
      rw [hinner_p w]
      have hprod_nonpos : p.1 1 * (w 1 - c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hp1_nonneg (by linarith)
      linarith

  
  
  
  obtain ⟨B_p, hDet_Bp, hEq_Bp⟩ := hAff_β H_p hHp_mem
  obtain ⟨B_m, hDet_Bm, hEq_Bm⟩ := hAff_β H_m hHm_mem

  have hAgree_horiz : ∀ u : R3, ‖u - u_reg‖ < ε₀ → u 1 = 0 →
      B_p (w_lift u) = A_d u ∧ B_m (w_lift u) = A_d u := by
    intro u hu_dist hu1
    have hu_ball : u ∈ Metric.ball u_reg ε₀ := by
      rwa [Metric.mem_ball, dist_eq_norm]
    have hu_G : u ∈ G_reg := hBall_ureg hu_ball
    have hu_U₀ : u ∈ U₀ :=
      ⟨hu1, lt_of_lt_of_le hu_G.1 (le_trans (min_le_left _ _) (by linarith))⟩
    have hu_mid : u ∈ annModelMid := hU₀_sub_mid hu_U₀
    have hw_diff : w_lift u - w_reg = u - u_reg := by
      apply hExtR3 <;> simp [w_reg, w_lift, hmk0, hmk1, hmk2, hu1, hu_reg_1]
    have hw_ball : w_lift u ∈ Metric.ball w_reg ε₀ := by
      rw [Metric.mem_ball, dist_eq_norm, hw_diff]
      exact hu_dist
    have hw1 : (w_lift u) 1 = c := hmk1 _ _ _
    have hf_eq_β : f_ann u = β (w_lift u) :=
      hEq_f u hu_mid (lt_of_le_of_lt (le_max_left _ _) hu_G.2.1)
        (lt_of_lt_of_le hu_G.2.2 (min_le_left _ _))
    have hf_eq_Ad : f_ann u = A_d u := hEq_Ad (hU₀_sub_tri hu_U₀)
    have hBp : B_p (w_lift u) = β (w_lift u) :=
      (hEq_Bp (hHalfBall_p (w_lift u) hw_ball (le_of_eq hw1.symm))).symm
    have hBm : B_m (w_lift u) = β (w_lift u) :=
      (hEq_Bm (hHalfBall_m (w_lift u) hw_ball (le_of_eq hw1))).symm
    exact ⟨by rw [hBp, ← hf_eq_β, hf_eq_Ad], by rw [hBm, ← hf_eq_β, hf_eq_Ad]⟩

  obtain ⟨hBp_reg, hBm_reg⟩ := hAgree_horiz u_reg (by simpa using hε₀_pos) hu_reg_1

  have hBp_e0 : B_p.linear e₀ = w₀ ∧ B_m.linear e₀ = w₀ := by
    let u₁ : R3 := u_reg + (ε₀ / 2) • e₀
    have hu₁_dist : ‖u₁ - u_reg‖ < ε₀ := by
      have hdiff : u₁ - u_reg = (ε₀ / 2) • e₀ := by simp [u₁]
      rw [hdiff, norm_smul, Real.norm_eq_abs, hNorm_e0, mul_one,
        abs_of_pos (half_pos hε₀_pos)]
      linarith
    obtain ⟨h1p, h1m⟩ := hAgree_horiz u₁ hu₁_dist (by simp [u₁, hu_reg_1, e₀, hmk1])
    have hw_diff : w_lift u₁ - w_reg = (ε₀ / 2) • e₀ := by
      apply hExtR3 <;> simp [w_reg, w_lift, u₁, e₀, hmk0, hmk1, hmk2]
    have hu_diff : u₁ - u_reg = (ε₀ / 2) • e₀ := by simp [u₁]
    have hlin_p : (ε₀ / 2) • B_p.linear e₀ = (ε₀ / 2) • w₀ := by
      rw [← map_smul, ← hw_diff, ← hAff_sub, h1p, hBp_reg, hAff_sub, hu_diff, map_smul, hw₀_def]
    have hlin_m : (ε₀ / 2) • B_m.linear e₀ = (ε₀ / 2) • w₀ := by
      rw [← map_smul, ← hw_diff, ← hAff_sub, h1m, hBm_reg, hAff_sub, hu_diff, map_smul, hw₀_def]
    exact ⟨(smul_right_inj (ne_of_gt (half_pos hε₀_pos))).mp hlin_p,
      (smul_right_inj (ne_of_gt (half_pos hε₀_pos))).mp hlin_m⟩

  have hBp_e2 : B_p.linear e₂ = w₂ ∧ B_m.linear e₂ = w₂ := by
    let u₂ : R3 := u_reg + (ε₀ / 2) • e₂
    have hu₂_dist : ‖u₂ - u_reg‖ < ε₀ := by
      have hdiff : u₂ - u_reg = (ε₀ / 2) • e₂ := by simp [u₂]
      rw [hdiff, norm_smul, Real.norm_eq_abs, hNorm_e2, mul_one,
        abs_of_pos (half_pos hε₀_pos)]
      linarith
    obtain ⟨h2p, h2m⟩ := hAgree_horiz u₂ hu₂_dist (by simp [u₂, hu_reg_1, e₂, hmk1])
    have hw_diff : w_lift u₂ - w_reg = (ε₀ / 2) • e₂ := by
      apply hExtR3 <;> simp [w_reg, w_lift, u₂, e₂, hmk0, hmk1, hmk2]
    have hu_diff : u₂ - u_reg = (ε₀ / 2) • e₂ := by simp [u₂]
    have hlin_p : (ε₀ / 2) • B_p.linear e₂ = (ε₀ / 2) • w₂ := by
      rw [← map_smul, ← hw_diff, ← hAff_sub, h2p, hBp_reg, hAff_sub, hu_diff, map_smul, hw₂_def]
    have hlin_m : (ε₀ / 2) • B_m.linear e₂ = (ε₀ / 2) • w₂ := by
      rw [← map_smul, ← hw_diff, ← hAff_sub, h2m, hBm_reg, hAff_sub, hu_diff, map_smul, hw₂_def]
    exact ⟨(smul_right_inj (ne_of_gt (half_pos hε₀_pos))).mp hlin_p,
      (smul_right_inj (ne_of_gt (half_pos hε₀_pos))).mp hlin_m⟩

  
  have hSolveFrame : ∀ B : R3 →ᵃ[ℝ] R3,
      0 < σ_ori * LinearMap.det B.linear →
      B.linear e₀ = w₀ → B.linear e₂ = w₂ →
      ∃ ξ : R3, 0 < ξ 1 ∧ B.linear ξ = ν := by
    intro B hDet hBe0 hBe2
    let v₁B : R3 := B.linear e₁
    let b_std : Module.Basis (Fin 3) ℝ R3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have hb0 : b_std 0 = e₀ := by
      ext i; fin_cases i <;>
        simp [b_std, e₀, BraidClosure.mkR3, OrthonormalBasis.coe_toBasis,
          EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    have hb1 : b_std 1 = e₁ := by
      ext i; fin_cases i <;>
        simp [b_std, e₁, BraidClosure.mkR3, OrthonormalBasis.coe_toBasis,
          EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    have hb2 : b_std 2 = e₂ := by
      ext i; fin_cases i <;>
        simp [b_std, e₂, BraidClosure.mkR3, OrthonormalBasis.coe_toBasis,
          EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    have hRepr : ∀ (v : R3) (i : Fin 3), (b_std.repr v) i = v i := by
      intro v i
      simp [b_std, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    let D : ℝ := LinearMap.det B.linear
    have hv₁B_def : B.linear e₁ = v₁B := rfl
    have hD_eq : D = inner ℝ c_w v₁B := by
      dsimp only [D]
      rw [← LinearMap.det_toMatrix b_std B.linear, Matrix.det_fin_three]
      simp only [LinearMap.toMatrix_apply, hRepr, hb0, hb1, hb2, hBe0, hBe2, hv₁B_def,
        hInnerR3, c_w, crossR3, hmk0, hmk1, hmk2]
      ring
    have hD_ne : D ≠ 0 := by
      intro h0
      change 0 < σ_ori * D at hDet
      rw [h0, mul_zero] at hDet
      exact lt_irrefl 0 hDet
    let ξ : R3 := BraidClosure.mkR3
      (inner ℝ (crossR3 v₁B w₂) ν / D)
      (inner ℝ c_w ν / D)
      (inner ℝ (crossR3 w₀ v₁B) ν / D)
    have hξ1_pos : 0 < ξ 1 := by
      simp only [ξ, hmk1]
      rw [hν_def, inner_smul_right, real_inner_self_eq_norm_sq]
      have hdiv : (σ_ori * ‖c_w‖ ^ 2) / D = ‖c_w‖ ^ 2 / (σ_ori * D) := by
        rw [div_eq_div_iff hD_ne (ne_of_gt hDet)]
        linear_combination (‖c_w‖ ^ 2 * D) * hσ_sq
      rw [hdiv]
      exact div_pos (sq_pos_of_pos hNorm_cw_pos) hDet
    have hBξ : B.linear ξ = ν := by
      have hξ_lin : B.linear ξ = (ξ 0) • w₀ + (ξ 1) • v₁B + (ξ 2) • w₂ := by
        conv_lhs => rw [hDecompR3 ξ]
        rw [map_add, map_add, map_smul, map_smul, map_smul, hBe0, hBe2]
      rw [hξ_lin]
      apply hExtR3
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ξ, hmk0, hmk1, hmk2]
        field_simp [hD_ne]
        rw [hD_eq]
        simp only [hInnerR3, c_w, crossR3, hmk0, hmk1, hmk2]
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ξ, hmk0, hmk1, hmk2]
        field_simp [hD_ne]
        rw [hD_eq]
        simp only [hInnerR3, c_w, crossR3, hmk0, hmk1, hmk2]
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ξ, hmk0, hmk1, hmk2]
        field_simp [hD_ne]
        rw [hD_eq]
        simp only [hInnerR3, c_w, crossR3, hmk0, hmk1, hmk2]
        ring
    exact ⟨ξ, hξ1_pos, hBξ⟩

  obtain ⟨ξ_p, hξp_1, hBp_ξ⟩ := hSolveFrame B_p hDet_Bp hBp_e0.1 hBp_e2.1
  obtain ⟨ξ_m, hξm_1, hBm_ξ⟩ := hSolveFrame B_m hDet_Bm hBp_e0.2 hBp_e2.2

  
  let denom_ξ : ℝ := ‖ξ_p‖ + ‖ξ_m‖ + 1
  have hden_pos : 0 < denom_ξ := by
    dsimp only [denom_ξ]
    linarith [norm_nonneg ξ_p, norm_nonneg ξ_m]
  let s_reg : ℝ := (1 / 2 : ℝ) * min δ_n (ε₀ / denom_ξ)
  have hs_reg_pos : 0 < s_reg :=
    mul_pos (by norm_num) (lt_min hδn_pos (div_pos hε₀_pos hden_pos))
  have hs_reg_lt : s_reg < δ_n := by
    have hle : min δ_n (ε₀ / denom_ξ) ≤ δ_n := min_le_left _ _
    dsimp only [s_reg]
    linarith
  have hs_reg_bound : s_reg * denom_ξ ≤ ε₀ / 2 := by
    have hle : min δ_n (ε₀ / denom_ξ) ≤ ε₀ / denom_ξ := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hden_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt hden_pos)] at hmul
    dsimp only [s_reg]
    linarith

  let p_reg : R3 × ℝ := (u_reg, s_reg)
  have hp_reg_Ω : p_reg ∈ Ω := ⟨⟨hu_reg_1, hu_reg_G.1⟩, ⟨hs_reg_pos, hs_reg_lt⟩⟩

  let w_hit_p : R3 := w_reg + s_reg • ξ_p
  let w_hit_m : R3 := w_reg - s_reg • ξ_m
  have hw_hit_p_ball : w_hit_p ∈ Metric.ball w_reg ε₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : w_hit_p - w_reg = s_reg • ξ_p := by simp [w_hit_p]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hs_reg_pos]
    have hlt : s_reg * ‖ξ_p‖ < s_reg * denom_ξ := by
      dsimp only [denom_ξ]
      nlinarith [norm_nonneg ξ_m, hs_reg_pos]
    linarith [hε₀_pos]
  have hw_hit_m_ball : w_hit_m ∈ Metric.ball w_reg ε₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : w_hit_m - w_reg = -(s_reg • ξ_m) := by simp [w_hit_m]
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs_reg_pos]
    have hlt : s_reg * ‖ξ_m‖ < s_reg * denom_ξ := by
      dsimp only [denom_ξ]
      nlinarith [norm_nonneg ξ_p, hs_reg_pos]
    linarith [hε₀_pos]

  have hw_hit_p_1 : (w_hit_p) 1 = c + s_reg * ξ_p 1 := by
    simp [w_hit_p, w_reg, w_lift, hmk1]
  have hw_hit_m_1 : (w_hit_m) 1 = c - s_reg * ξ_m 1 := by
    simp [w_hit_m, w_reg, w_lift, hmk1]
  have hβ_hit_p : β w_hit_p = Φ_p p_reg := by
    have hin : w_hit_p ∈ polyCellSet H_p :=
      hHalfBall_p w_hit_p hw_hit_p_ball (by rw [hw_hit_p_1]; linarith [mul_pos hs_reg_pos hξp_1])
    rw [hEq_Bp hin]
    have hsub : B_p w_hit_p - B_p w_reg = s_reg • ν := by
      rw [hAff_sub]
      have hdiff : w_hit_p - w_reg = s_reg • ξ_p := by simp [w_hit_p]
      rw [hdiff, map_smul, hBp_ξ]
    rw [← sub_add_cancel (B_p w_hit_p) (B_p w_reg), hsub, hBp_reg]
    simp [Φ_p, p_reg, add_comm]
  have hβ_hit_m : β w_hit_m = Φ_m p_reg := by
    have hin : w_hit_m ∈ polyCellSet H_m :=
      hHalfBall_m w_hit_m hw_hit_m_ball (by rw [hw_hit_m_1]; linarith [mul_pos hs_reg_pos hξm_1])
    rw [hEq_Bm hin]
    have hsub : B_m w_hit_m - B_m w_reg = -(s_reg • ν) := by
      rw [hAff_sub]
      have hdiff : w_hit_m - w_reg = -(s_reg • ξ_m) := by simp [w_hit_m]
      rw [hdiff, map_neg, map_smul, hBm_ξ]
    rw [← sub_add_cancel (B_m w_hit_m) (B_m w_reg), hsub, hBm_reg]
    dsimp only [Φ_m, p_reg]
    abel

  have hHit_p : Φ_p p_reg ∈ V_core_p := by
    rcases hΦp_Ω p_reg hp_reg_Ω with hp_in | ⟨x_m, hx_m, hΨ_eq⟩
    · exact hp_in
    · exfalso
      have hw_sh : w_hit_p ∈ plTorusShell r_sh_lo r_sh_hi :=
        hWsh_sub_sh (hBall_wreg hw_hit_p_ball).1
      have hx_eq : x_m = C.Ψ_inv (β w_hit_p) := by
        rw [hβ_hit_p, ← hΨ_eq,
          hLeftInv_Ψ x_m (interior_subset (hXcore_sub_int hx_m.1))]
      have hx1_eq : x_m 1 = 64 * (s_reg * ξ_p 1) := by
        rw [hx_eq, hC_Ψinv, hInv_β w_hit_p hw_sh, hmk1, hw_hit_p_1]
        ring
      have hx1_pos : 0 < x_m 1 := by
        rw [hx1_eq]; positivity
      linarith [hx_m.2]

  have hHit_m : Φ_m p_reg ∈ V_core_m := by
    rcases hΦm_Ω p_reg hp_reg_Ω with ⟨x_p, hx_p, hΨ_eq⟩ | hm_in
    · exfalso
      have hw_sh : w_hit_m ∈ plTorusShell r_sh_lo r_sh_hi :=
        hWsh_sub_sh (hBall_wreg hw_hit_m_ball).1
      have hx_eq : x_p = C.Ψ_inv (β w_hit_m) := by
        rw [hβ_hit_m, ← hΨ_eq,
          hLeftInv_Ψ x_p (interior_subset (hXcore_sub_int hx_p.1))]
      have hx1_eq : x_p 1 = -(64 * (s_reg * ξ_m 1)) := by
        rw [hx_eq, hC_Ψinv, hInv_β w_hit_m hw_sh, hmk1, hw_hit_m_1]
        ring
      have hx1_neg : x_p 1 < 0 := by
        rw [hx1_eq]
        linarith [mul_pos hs_reg_pos hξm_1]
      linarith [hx_p.2]
    · exact hm_in

  
  have hConv_D : Convex ℝ D_ρ₁ := by
    have heq : D_ρ₁ = {u : R3 | u 1 = 0} ∩ Metric.ball u_star ρ₁ := by
      ext u; simp [D_ρ₁, Metric.mem_ball, dist_eq_norm]
    rw [heq]
    have hConv_plane : Convex ℝ {u : R3 | u 1 = 0} := by
      intro x hx y hy a b _ _ _
      simp only [Set.mem_setOf] at hx hy ⊢
      simp [hx, hy]
    exact hConv_plane.inter (convex_ball u_star ρ₁)
  have hPreconn_Ω : IsPreconnected Ω :=
    (hConv_D.prod (convex_Ioo (0 : ℝ) δ_n)).isPreconnected

  have hSub_Ω_p : Ω ⊆ Φ_p ⁻¹' V_core_p :=
    hPreconn_Ω.subset_left_of_subset_union
      (hOpen_Vp.preimage hCont_Φp)
      (hOpen_Vm.preimage hCont_Φp)
      (hDisj_V.preimage Φ_p)
      (fun p hp => hΦp_Ω p hp)
      ⟨p_reg, hp_reg_Ω, hHit_p⟩

  have hSub_Ω_m : Ω ⊆ Φ_m ⁻¹' V_core_m :=
    hPreconn_Ω.subset_left_of_subset_union
      (hOpen_Vm.preimage hCont_Φm)
      (hOpen_Vp.preimage hCont_Φm)
      (hDisj_V.symm.preimage Φ_m)
      (fun p hp => (hΦm_Ω p hp).symm)
      ⟨p_reg, hp_reg_Ω, hHit_m⟩

  
  refine ⟨δ_n, hδn_pos, ?_⟩
  intro s hs
  have hp_star_Ω : (u_star, s) ∈ Ω := ⟨⟨hu_star_1, by simpa using hρ₁_pos⟩, hs⟩
  obtain ⟨x_p, hx_p, hΨ_p⟩ := hSub_Ω_p hp_star_Ω
  obtain ⟨x_m, hx_m, hΨ_m⟩ := hSub_Ω_m hp_star_Ω
  refine ⟨⟨x_p, ⟨hXcore_sub_int hx_p.1, hx_p.2⟩, ?_⟩,
    ⟨x_m, ⟨hXcore_sub_int hx_m.1, hx_m.2⟩, ?_⟩⟩
  · simpa [Φ_p, hf_star_Ad] using hΨ_p
  · simpa [Φ_m, hf_star_Ad] using hΨ_m


theorem core_cube_charts_finite_cover (hTK : PAOrientedToolkitProp)
    (hLat : scddGlobalPALatticeSpec)
    (V_out O_in N_in O_sub : Set R3)
    (σ_ori : ℝ)
    (Φ_col f_ann : R3 → R3)
    (domTris : List AnnTri3)
    (hInt_W : interior (V_out \ O_sub) = O_in \ N_in)
    (hSub_mid : annSubShell V_out O_sub Φ_col ⊆ O_in \ N_in)
    (hPA_Φcol : IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col)
    (hPA_f : IsPAOnTriSurf domTris annModelMid f_ann)
    (hSub_surf : f_ann '' annModelMid ⊆ annSubShell V_out O_sub Φ_col)
    (hRadCore : ∀ u ∈ annModelMid, 153 / 512 ≤ plTorusDist u → plTorusDist u ≤ 231 / 512 →
      305 / 1024 < plTorusDist (Φ_col (f_ann u)) ∧ plTorusDist (Φ_col (f_ann u)) < 463 / 1024)
    (hCharts : HasAlignedSurfCubeCharts σ_ori domTris f_ann) :
    ∃ coreCharts : List AlignedCollarChart,
      (∀ C ∈ coreCharts,
        cecc_IsCollarChartGeomProps V_out O_sub Φ_col f_ann C ∧
        cecc_HasChartNormalSignAlign σ_ori f_ann domTris C ∧
        C.Ψ '' chartSlice C.S_ext (-1) 1 ⊆
          {y : R3 | y ∈ annSubShell V_out O_sub Φ_col ∧
            305 / 1024 < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < 463 / 1024}) ∧
      (∀ u ∈ annModelMid, 153 / 512 ≤ plTorusDist u → plTorusDist u ≤ 231 / 512 →
        ∃ C ∈ coreCharts,
          f_ann u ∈ C.Ψ '' C.S_supp ∧ C.baseHat (C.Ψ_inv (f_ann u)) = 1 / 2) :=
by
  classical
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by simp [BraidClosure.mkR3]
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hInner_e₀ : ∀ x : R3, inner ℝ e₀ x = x 0 := by
    intro x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₀, BraidClosure.mkR3]
  have hInner_ne₀ : ∀ x : R3, inner ℝ (-e₀) x = -(x 0) :=
    fun x => by rw [inner_neg_left, hInner_e₀]
  have hInner_e₁ : ∀ x : R3, inner ℝ e₁ x = x 1 := by
    intro x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₁, BraidClosure.mkR3]
  have hInner_ne₁ : ∀ x : R3, inner ℝ (-e₁) x = -(x 1) :=
    fun x => by rw [inner_neg_left, hInner_e₁]
  have hInner_e₂ : ∀ x : R3, inner ℝ e₂ x = x 2 := by
    intro x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₂, BraidClosure.mkR3]
  have hInner_ne₂ : ∀ x : R3, inner ℝ (-e₂) x = -(x 2) :=
    fun x => by rw [inner_neg_left, hInner_e₂]
  have hNorm_e₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = ∑ i : Fin 3, ‖e₀.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) e₀
    rw [Fin.sum_univ_three] at hsq
    have h0 : ‖e₀.ofLp 0‖ ^ 2 = 1 := by simp [e₀, BraidClosure.mkR3]
    have h1 : ‖e₀.ofLp 1‖ ^ 2 = 0 := by simp [e₀, BraidClosure.mkR3]
    have h2 : ‖e₀.ofLp 2‖ ^ 2 = 0 := by simp [e₀, BraidClosure.mkR3]
    rw [h0, h1, h2] at hsq
    nlinarith [norm_nonneg e₀]
  have hNorm_e₁ : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = ∑ i : Fin 3, ‖e₁.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) e₁
    rw [Fin.sum_univ_three] at hsq
    have h0 : ‖e₁.ofLp 0‖ ^ 2 = 0 := by simp [e₁, BraidClosure.mkR3]
    have h1 : ‖e₁.ofLp 1‖ ^ 2 = 1 := by simp [e₁, BraidClosure.mkR3]
    have h2 : ‖e₁.ofLp 2‖ ^ 2 = 0 := by simp [e₁, BraidClosure.mkR3]
    rw [h0, h1, h2] at hsq
    nlinarith [norm_nonneg e₁]
  have hNorm_e₂ : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = ∑ i : Fin 3, ‖e₂.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) e₂
    rw [Fin.sum_univ_three] at hsq
    have h0 : ‖e₂.ofLp 0‖ ^ 2 = 0 := by simp [e₂, BraidClosure.mkR3]
    have h1 : ‖e₂.ofLp 1‖ ^ 2 = 0 := by simp [e₂, BraidClosure.mkR3]
    have h2 : ‖e₂.ofLp 2‖ ^ 2 = 1 := by simp [e₂, BraidClosure.mkR3]
    rw [h0, h1, h2] at hsq
    nlinarith [norm_nonneg e₂]

  
  let O_core : Set R3 :=
    (O_in \ N_in) ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Ioo (305 / 1024 : ℝ) (463 / 1024)
  let O_core_tgt : Set R3 :=
    {y : R3 | y ∈ annSubShell V_out O_sub Φ_col ∧
      305 / 1024 < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < 463 / 1024}
  have hOpen_OinNin : IsOpen (O_in \ N_in) := hInt_W ▸ isOpen_interior
  have hSub_W : O_in \ N_in ⊆ V_out \ O_sub := hInt_W ▸ interior_subset
  have hCont_rΦ : ContinuousOn (fun y : R3 => plTorusDist (Φ_col y)) (O_in \ N_in) :=
    hCont_dist.comp_continuousOn (hPA_Φcol.1.mono hSub_W)
  have hOpen_Ocore : IsOpen O_core :=
    hCont_rΦ.isOpen_inter_preimage hOpen_OinNin isOpen_Ioo
  have hSub_Ocore_tgt : O_core ⊆ O_core_tgt := by
    rintro y ⟨hy_in, hlo, hhi⟩
    exact ⟨⟨hSub_W hy_in, by linarith, by linarith⟩, hlo, hhi⟩
  let A_core : Set R3 :=
    {u : R3 | u ∈ annModelMid ∧ 153 / 512 ≤ plTorusDist u ∧ plTorusDist u ≤ 231 / 512}
  have hAcore_props : ∀ u ∈ A_core,
      19 / 64 < plTorusDist u ∧ plTorusDist u < 29 / 64 ∧ f_ann u ∈ O_core := by
    rintro u ⟨hu_mid, h153, h231⟩
    have hfu_mid : f_ann u ∈ annSubShell V_out O_sub Φ_col :=
      hSub_surf (Set.mem_image_of_mem f_ann hu_mid)
    have hfu_in : f_ann u ∈ O_in \ N_in := hSub_mid hfu_mid
    have hrad := hRadCore u hu_mid h153 h231
    exact ⟨by linarith, by linarith, hfu_in, hrad⟩

  
  have hSlice_iff : ∀ (r a b : ℝ) (x : R3),
      x ∈ chartSlice (cecc_sq2DClosed r) a b ↔
        |x 0| ≤ r ∧ |x 2| ≤ r ∧ a ≤ x 1 ∧ x 1 ≤ b := by
    intro r a b x
    simp [chartSlice, cecc_sq2DClosed, hMk0, hMk1, hMk2, and_assoc]
  have hSlice1_eq : chartSlice (cecc_sq2DClosed 1) (-1) 1 = closedCube3 1 := by
    ext x
    rw [hSlice_iff]
    constructor
    · rintro ⟨h0, h2, h1a, h1b⟩ i
      fin_cases i
      · exact h0
      · exact abs_le.mpr ⟨h1a, h1b⟩
      · exact h2
    · intro hx
      exact ⟨hx 0, hx 2, (abs_le.mp (hx 1)).1, (abs_le.mp (hx 1)).2⟩
  have hOpenSlice_open : ∀ (r δ : ℝ), IsOpen (chartOpenSlice (cecc_sq2DOpen r) δ) := by
    intro r δ
    have hEq : chartOpenSlice (cecc_sq2DOpen r) δ =
        {x : R3 | |x 0| < r} ∩ ({x : R3 | |x 2| < r} ∩ {x : R3 | |x 1| < δ}) := by
      ext x
      simp [chartOpenSlice, cecc_sq2DOpen, hMk0, hMk1, hMk2, and_assoc]
    rw [hEq]
    exact (isOpen_lt (hCont_coord 0).abs continuous_const).inter
      ((isOpen_lt (hCont_coord 2).abs continuous_const).inter
        (isOpen_lt (hCont_coord 1).abs continuous_const))
  have hSqClosed_closed : ∀ r : ℝ, IsClosed (cecc_sq2DClosed r) := by
    intro r
    have hEq : cecc_sq2DClosed r =
        {x : R3 | |x 0| ≤ r} ∩ ({x : R3 | |x 2| ≤ r} ∩ {x : R3 | x 1 = 0}) := by
      ext x; simp [cecc_sq2DClosed]
    rw [hEq]
    exact (isClosed_le (hCont_coord 0).abs continuous_const).inter
      ((isClosed_le (hCont_coord 2).abs continuous_const).inter
        (isClosed_eq (hCont_coord 1) continuous_const))
  have hOpenCube : ∀ R : ℝ, IsOpen (openCube3 R) := by
    intro R
    have hEq : openCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| < R} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube : ∀ R : ℝ, IsClosed (closedCube3 R) := by
    intro R
    have hEq : closedCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| ≤ R} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompCube : ∀ R : ℝ, IsCompact (closedCube3 R) := by
    intro R
    let M : ℝ := max R 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M))
      (hClosedCube R) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M := le_max_right R 0
    have hRM : R ≤ M := le_max_left R 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := by
      intro i
      have hi : |x i| ≤ M := le_trans (hx i) hRM
      nlinarith [abs_nonneg (x i)]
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
  have hIntCube1 : interior (closedCube3 1) = openCube3 1 := by
    refine Set.Subset.antisymm ?_
      (interior_maximal (fun x hx i => le_of_lt (hx i)) (hOpenCube 1))
    intro x hx i
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hPert : ∀ (v : R3), ‖v‖ = 1 → ∀ c : ℝ, |c| < ε → x + c • v ∈ closedCube3 1 := by
      intro v hv c hc
      apply interior_subset
      apply hBall
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        hv, mul_one]
      exact hc
    have hc_pos : |ε / 2| < ε := by rw [abs_of_pos (by linarith)]; linarith
    have hc_neg : |-(ε / 2)| < ε := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
    fin_cases i
    · change |x 0| < 1
      have hp := (hPert e₀ hNorm_e₀ (ε / 2) hc_pos) 0
      have hm := (hPert e₀ hNorm_e₀ (-(ε / 2)) hc_neg) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀, hMk0, mul_one] at hp hm
      exact abs_lt.mpr ⟨by linarith [(abs_le.mp hm).1], by linarith [(abs_le.mp hp).2]⟩
    · change |x 1| < 1
      have hp := (hPert e₁ hNorm_e₁ (ε / 2) hc_pos) 1
      have hm := (hPert e₁ hNorm_e₁ (-(ε / 2)) hc_neg) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₁, hMk1, mul_one] at hp hm
      exact abs_lt.mpr ⟨by linarith [(abs_le.mp hm).1], by linarith [(abs_le.mp hp).2]⟩
    · change |x 2| < 1
      have hp := (hPert e₂ hNorm_e₂ (ε / 2) hc_pos) 2
      have hm := (hPert e₂ hNorm_e₂ (-(ε / 2)) hc_neg) 2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₂, hMk2, mul_one] at hp hm
      exact abs_lt.mpr ⟨by linarith [(abs_le.mp hm).1], by linarith [(abs_le.mp hp).2]⟩

  
  let H_box : ℝ → ℝ → ℝ → PolyCell3 := fun r t₁ t₂ =>
    [(-e₀, r), (e₀, r), (-e₁, -t₁), (e₁, t₂), (-e₂, r), (e₂, r)]
  have hBoxSet : ∀ (r t₁ t₂ : ℝ),
      polyCellSet (H_box r t₁ t₂) = chartSlice (cecc_sq2DClosed r) t₁ t₂ := by
    intro r t₁ t₂
    ext x
    rw [hSlice_iff]
    simp only [polyCellSet, H_box, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, hInner_ne₀, hInner_e₀, hInner_ne₁, hInner_e₁,
      hInner_ne₂, hInner_e₂]
    constructor
    · rintro ⟨h0n, h0p, h1n, h1p, h2n, h2p⟩
      exact ⟨abs_le.mpr ⟨by linarith, h0p⟩, abs_le.mpr ⟨by linarith, h2p⟩, by linarith, h1p⟩
    · rintro ⟨h0, h2, h1a, h1b⟩
      exact ⟨by linarith [(abs_le.mp h0).1], (abs_le.mp h0).2,
        by linarith, h1b, by linarith [(abs_le.mp h2).1], (abs_le.mp h2).2⟩
  have hBoxPart : ∀ (r t₁ t₂ : ℝ), 0 < r → t₁ < t₂ →
      IsPolyCellPartition (chartSlice (cecc_sq2DClosed r) t₁ t₂) [H_box r t₁ t₂] := by
    intro r t₁ t₂ hr ht
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      simp only [List.mem_singleton] at hH
      rw [hH, hBoxSet]
      let B_open : Set R3 := {x : R3 | |x 0| < r ∧ |x 2| < r ∧ t₁ < x 1 ∧ x 1 < t₂}
      have hOpen_B : IsOpen B_open := by
        have hEq : B_open = {x : R3 | |x 0| < r} ∩ ({x : R3 | |x 2| < r} ∩
            ({x : R3 | t₁ < x 1} ∩ {x : R3 | x 1 < t₂})) := by
          ext x; simp [B_open]
        rw [hEq]
        exact (isOpen_lt (hCont_coord 0).abs continuous_const).inter
          ((isOpen_lt (hCont_coord 2).abs continuous_const).inter
            ((isOpen_lt continuous_const (hCont_coord 1)).inter
              (isOpen_lt (hCont_coord 1) continuous_const)))
      have hSub_B : B_open ⊆ chartSlice (cecc_sq2DClosed r) t₁ t₂ := by
        intro x hx
        rw [hSlice_iff]
        exact ⟨le_of_lt hx.1, le_of_lt hx.2.1, le_of_lt hx.2.2.1, le_of_lt hx.2.2.2⟩
      refine ⟨BraidClosure.mkR3 0 ((t₁ + t₂) / 2) 0, interior_maximal hSub_B hOpen_B ?_⟩
      dsimp only [B_open]
      rw [Set.mem_ofPred_eq, hMk0, hMk1, hMk2, abs_zero]
      exact ⟨hr, hr, by linarith, by linarith⟩
    · intro i j hij
      exfalso
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact hij (Fin.ext (by omega))
    · ext x
      simp only [Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left, hBoxSet]

  
  let h_core : R3 → ℝ := fun x => max 0 (min (1 / 2) (2 * (3 / 4 - max (|x 0|) (|x 2|))))
  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ : R3 => c) := by
    intro c
    have hEq : (fun _ : R3 => c) = (fun x : R3 => inner ℝ (0 : R3) x + c) := by
      funext x; simp
    rw [hEq]
    exact hLat.1 0 c
  have hGPA_x0 : IsGlobalPA (fun x : R3 => x 0) := by
    have hEq : (fun x : R3 => x 0) = (fun x : R3 => inner ℝ e₀ x + 0) := by
      funext x; rw [hInner_e₀, add_zero]
    rw [hEq]; exact hLat.1 e₀ 0
  have hGPA_nx0 : IsGlobalPA (fun x : R3 => -(x 0)) := by
    have hEq : (fun x : R3 => -(x 0)) = (fun x : R3 => inner ℝ (-e₀) x + 0) := by
      funext x; rw [hInner_ne₀, add_zero]
    rw [hEq]; exact hLat.1 (-e₀) 0
  have hGPA_abs0 : IsGlobalPA (fun x : R3 => |x 0|) := by
    have hEq : (fun x : R3 => |x 0|) = (fun x : R3 => max (x 0) (-(x 0))) := by
      funext x; exact abs_eq_max_neg
    rw [hEq]; exact (hLat.2.2.1 _ _ hGPA_x0 hGPA_nx0).2.2.1
  have hGPA_x2 : IsGlobalPA (fun x : R3 => x 2) := by
    have hEq : (fun x : R3 => x 2) = (fun x : R3 => inner ℝ e₂ x + 0) := by
      funext x; rw [hInner_e₂, add_zero]
    rw [hEq]; exact hLat.1 e₂ 0
  have hGPA_nx2 : IsGlobalPA (fun x : R3 => -(x 2)) := by
    have hEq : (fun x : R3 => -(x 2)) = (fun x : R3 => inner ℝ (-e₂) x + 0) := by
      funext x; rw [hInner_ne₂, add_zero]
    rw [hEq]; exact hLat.1 (-e₂) 0
  have hGPA_abs2 : IsGlobalPA (fun x : R3 => |x 2|) := by
    have hEq : (fun x : R3 => |x 2|) = (fun x : R3 => max (x 2) (-(x 2))) := by
      funext x; exact abs_eq_max_neg
    rw [hEq]; exact (hLat.2.2.1 _ _ hGPA_x2 hGPA_nx2).2.2.1
  have hGPA_max02 : IsGlobalPA (fun x : R3 => max (|x 0|) (|x 2|)) :=
    (hLat.2.2.1 _ _ hGPA_abs0 hGPA_abs2).2.2.1
  have hGPA_sub : IsGlobalPA (fun x : R3 => 3 / 4 - max (|x 0|) (|x 2|)) :=
    (hLat.2.2.1 _ _ (hGPA_const (3 / 4)) hGPA_max02).2.1
  have hGPA_mul : IsGlobalPA (fun x : R3 => 2 * (3 / 4 - max (|x 0|) (|x 2|))) :=
    hLat.2.1 2 _ hGPA_sub
  have hGPA_min : IsGlobalPA (fun x : R3 => min (1 / 2) (2 * (3 / 4 - max (|x 0|) (|x 2|)))) :=
    (hLat.2.2.1 _ _ (hGPA_const (1 / 2)) hGPA_mul).2.2.2
  have hGPA_coreHat : IsGlobalPA h_core :=
    (hLat.2.2.1 _ _ (hGPA_const 0) hGPA_min).2.2.1

  
  have hWrapChart : ∀ (U : Set R3) (Ψ Ψ_inv : R3 → R3),
      U ⊆ O_core →
      IsPLHomeoOn (closedCube3 1) U Ψ Ψ_inv →
      U ∩ (f_ann '' annModelMid) = Ψ '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} →
      (∀ d ∈ domTris, ∀ u_star ∈ surfTriOpen d,
        f_ann u_star ∈ Ψ '' openCube3 1 →
        ∀ A_d : R3 →ᵃ[ℝ] R3, Set.EqOn f_ann A_d (annTriSet d) →
        let w₀ := A_d.linear (BraidClosure.mkR3 1 0 0)
        let w₂ := A_d.linear (BraidClosure.mkR3 0 0 1)
        let ν := σ_ori • crossR3 w₂ w₀
        ∃ δ_n : ℝ, 0 < δ_n ∧ ∀ s ∈ Set.Ioo (0 : ℝ) δ_n,
          f_ann u_star + s • ν ∈ Ψ '' {x : R3 | x ∈ openCube3 1 ∧ 0 < x 1} ∧
          f_ann u_star - s • ν ∈ Ψ '' {x : R3 | x ∈ openCube3 1 ∧ x 1 < 0}) →
      let C := cecc_mkCoreCubeChart Ψ Ψ_inv
      (∀ x ∈ closedCube3 1, Ψ x ∈ f_ann '' annModelMid → x 1 = 0) ∧
      cecc_IsCollarChartGeomProps V_out O_sub Φ_col f_ann C ∧
      cecc_HasChartNormalSignAlign σ_ori f_ann domTris C ∧
      C.Ψ '' chartSlice C.S_ext (-1) 1 ⊆ O_core_tgt := by
    intro U Ψ Ψ_inv hU_sub hPL hInter_surf hAlign_cube
    dsimp only
    let C : AlignedCollarChart := cecc_mkCoreCubeChart Ψ Ψ_inv
    have hImg_U : Ψ '' closedCube3 1 = U := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hPL.2.2.1 hx
      · intro hy
        exact ⟨Ψ_inv y, hPL.2.2.2.1 hy, hPL.2.2.2.2.2 y hy⟩
    have hInj_Ψ : Set.InjOn Ψ (closedCube3 1) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      calc x₁ = Ψ_inv (Ψ x₁) := (hPL.2.2.2.2.1 x₁ hx₁).symm
        _ = Ψ_inv (Ψ x₂) := by rw [hEq]
        _ = x₂ := hPL.2.2.2.2.1 x₂ hx₂
    have hSurfZero : ∀ x ∈ closedCube3 1, Ψ x ∈ f_ann '' annModelMid → x 1 = 0 := by
      intro x hx hΨ_surf
      have hmem : Ψ x ∈ U ∩ (f_ann '' annModelMid) := ⟨hPL.2.2.1 hx, hΨ_surf⟩
      rw [hInter_surf] at hmem
      rcases hmem with ⟨z, ⟨hz_cube, hz1⟩, hz_eq⟩
      have hzx : z = x := hInj_Ψ hz_cube hx hz_eq
      rw [← hzx]
      exact hz1
    have hSext_sub_cube : ∀ x : R3, x ∈ cecc_sq2DClosed 1 → x ∈ closedCube3 1 ∧ x 1 = 0 := by
      rintro x ⟨h0, h2, h1⟩
      refine ⟨?_, h1⟩
      intro i
      fin_cases i
      · exact h0
      · change |x 1| ≤ 1; rw [h1, abs_zero]; norm_num
      · exact h2
    have hSext_in_surf : ∀ x ∈ cecc_sq2DClosed 1, Ψ x ∈ f_ann '' annModelMid := by
      intro x hx
      have hx' := hSext_sub_cube x hx
      have hmem : Ψ x ∈ Ψ '' {z : R3 | z ∈ closedCube3 1 ∧ z 1 = 0} :=
        Set.mem_image_of_mem Ψ hx'
      rw [← hInter_surf] at hmem
      exact hmem.2
    have hCube_in_Ocore : ∀ x ∈ closedCube3 1, Ψ x ∈ O_core :=
      fun x hx => hU_sub (hPL.2.2.1 hx)
    refine ⟨hSurfZero, ?_, ?_, ?_⟩
    · 
      dsimp only [cecc_IsCollarChartGeomProps, C, cecc_mkCoreCubeChart]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩
      · 
        exact fun x hx => hx.2.2
      · 
        rintro x ⟨h0, h2, h1⟩
        exact ⟨by linarith, by linarith, h1⟩
      · 
        rintro x ⟨h0, h2, h1⟩
        exact ⟨by linarith, by linarith, h1⟩
      · 
        rintro x ⟨h0, h2, h1⟩
        exact ⟨le_of_lt h0, le_of_lt h2, h1⟩
      · 
        rintro x ⟨h0, h2, h1⟩
        exact ⟨by linarith, by linarith, h1⟩
      · 
        rintro x ⟨h0, h2, h1⟩
        exact ⟨le_of_lt (by linarith), le_of_lt (by linarith), h1⟩
      · 
        rintro x ⟨h0, h2, h1⟩
        exact ⟨by linarith, by linarith, h1⟩
      · 
        rw [hSlice1_eq]
        exact hCompCube 1
      · 
        exact hSqClosed_closed (7 / 8)
      · 
        exact hSqClosed_closed (13 / 16)
      · 
        rw [hSlice1_eq, hImg_U]
        exact hPL
      · 
        rw [hSlice1_eq, hImg_U]
        intro y hy
        exact (hSub_Ocore_tgt (hU_sub hy)).1.1
      · 
        rintro δ ⟨hδ0, hδ1⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · refine hTK.2.2.1 (closedCube3 1) (chartOpenSlice (cecc_sq2DOpen (7 / 8)) δ) Ψ
            (hCompCube 1) hPL.1 hInj_Ψ (hOpenSlice_open (7 / 8) δ) ?_
          rw [hIntCube1]
          rintro x ⟨⟨h0, h2, _⟩, h1⟩ i
          rw [hMk0] at h0
          rw [hMk2] at h2
          fin_cases i
          · change |x 0| < 1; linarith
          · change |x 1| < 1; linarith
          · change |x 2| < 1; linarith
        · refine hTK.2.2.1 (closedCube3 1) (chartOpenSlice (cecc_sq2DOpen (13 / 16)) δ) Ψ
            (hCompCube 1) hPL.1 hInj_Ψ (hOpenSlice_open (13 / 16) δ) ?_
          rw [hIntCube1]
          rintro x ⟨⟨h0, h2, _⟩, h1⟩ i
          rw [hMk0] at h0
          rw [hMk2] at h2
          fin_cases i
          · change |x 0| < 1; linarith
          · change |x 1| < 1; linarith
          · change |x 2| < 1; linarith
        · rw [hSlice1_eq, hIntCube1]
          intro x hx i
          rw [hSlice_iff] at hx
          rcases hx with ⟨h0, h2, h1a, h1b⟩
          fin_cases i
          · exact lt_of_le_of_lt h0 (by norm_num)
          · exact lt_of_le_of_lt (abs_le.mpr ⟨h1a, h1b⟩) hδ1
          · exact lt_of_le_of_lt h2 (by norm_num)
        · rw [hSlice1_eq, hIntCube1]
          intro x hx i
          rw [hSlice_iff] at hx
          rcases hx with ⟨h0, h2, h1a, h1b⟩
          fin_cases i
          · exact lt_of_le_of_lt h0 (by norm_num)
          · exact lt_of_le_of_lt (abs_le.mpr ⟨h1a, h1b⟩) hδ1
          · exact lt_of_le_of_lt h2 (by norm_num)
        · exact ⟨[H_box (7 / 8) 0 δ], hBoxPart (7 / 8) 0 δ (by norm_num) hδ0⟩
        · exact ⟨[H_box (7 / 8) (-δ) 0], hBoxPart (7 / 8) (-δ) 0 (by norm_num) (by linarith)⟩
        · exact ⟨[H_box (7 / 8) (-δ) δ], hBoxPart (7 / 8) (-δ) δ (by norm_num) (by linarith)⟩
        · exact ⟨[H_box (13 / 16) (-δ) δ], hBoxPart (13 / 16) (-δ) δ (by norm_num) (by linarith)⟩
      · 
        rintro y ⟨x, hx, rfl⟩
        rw [hSlice_iff] at hx
        have hx_cube : x ∈ closedCube3 1 := by
          rw [← hSlice1_eq, hSlice_iff]
          exact ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2.1, hx.2.2.2⟩
        exact (hSub_Ocore_tgt (hCube_in_Ocore x hx_cube)).1
      · 
        rintro x ⟨⟨h0, h2, h1⟩, _, _⟩ _
        exact ⟨by linarith, by linarith, h1⟩
      · 
        rintro x ⟨⟨h0, h2, h1⟩, _⟩ _
        exact ⟨le_of_lt h0, le_of_lt h2, h1⟩
      · 
        rintro x₀ ⟨⟨hx₀_0, hx₀_2, hx₀_1⟩, hx₀_not_open⟩ _ _ r hr
        have hnorm_lt2 : ‖x₀‖ < 2 := by
          have hsq : ‖x₀‖ ^ 2 = ∑ i : Fin 3, ‖x₀.ofLp i‖ ^ 2 :=
            PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x₀
          rw [Fin.sum_univ_three] at hsq
          have h0' : ‖x₀.ofLp 0‖ ^ 2 = |x₀ 0| ^ 2 := by simp [Real.norm_eq_abs]
          have h1' : ‖x₀.ofLp 1‖ ^ 2 = 0 := by
            have hx1' : x₀.ofLp 1 = 0 := hx₀_1
            simp [hx1']
          have h2' : ‖x₀.ofLp 2‖ ^ 2 = |x₀ 2| ^ 2 := by simp [Real.norm_eq_abs]
          rw [h0', h1', h2'] at hsq
          have hsq0 : |x₀ 0| ^ 2 ≤ (13 / 16 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x₀ 0)]
          have hsq2 : |x₀ 2| ^ 2 ≤ (13 / 16 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x₀ 2)]
          nlinarith [norm_nonneg x₀]
        let ε : ℝ := min (r / 4) (1 / 16)
        have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
        have hε_le_r : ε ≤ r / 4 := min_le_left _ _
        have hε_le_16 : ε ≤ 1 / 16 := min_le_right _ _
        have h1ε_pos : 0 < 1 + ε := by linarith
        let x' : R3 := (1 + ε) • x₀
        have hx'0 : x' 0 = (1 + ε) * x₀ 0 := by simp [x']
        have hx'1 : x' 1 = 0 := by simp [x', hx₀_1]
        have hx'2 : x' 2 = (1 + ε) * x₀ 2 := by simp [x']
        have hx'_ext : x' ∈ cecc_sq2DClosed 1 := by
          refine ⟨?_, ?_, hx'1⟩
          · rw [hx'0, abs_mul, abs_of_pos h1ε_pos]
            nlinarith [abs_nonneg (x₀ 0)]
          · rw [hx'2, abs_mul, abs_of_pos h1ε_pos]
            nlinarith [abs_nonneg (x₀ 2)]
        have hx'_not_mid : x' ∉ cecc_sq2DClosed (13 / 16) := by
          rintro ⟨h0_le, h2_le, _⟩
          rw [hx'0, abs_mul, abs_of_pos h1ε_pos] at h0_le
          rw [hx'2, abs_mul, abs_of_pos h1ε_pos] at h2_le
          apply hx₀_not_open
          refine ⟨?_, ?_, hx₀_1⟩
          · nlinarith [abs_nonneg (x₀ 0)]
          · nlinarith [abs_nonneg (x₀ 2)]
        have hx'_diff : x' - x₀ = ε • x₀ := by
          dsimp only [x']
          rw [add_smul, one_smul, add_sub_cancel_left]
        have hx'_dist : ‖x' - x₀‖ < r := by
          rw [hx'_diff, norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
          nlinarith [norm_nonneg x₀]
        have hΨx'_tgt : Ψ x' ∈ O_core_tgt :=
          hSub_Ocore_tgt (hCube_in_Ocore x' (hSext_sub_cube x' hx'_ext).1)
        exact ⟨x', ⟨hx'_ext, hx'_not_mid⟩, hx'_dist,
          by linarith [hΨx'_tgt.2.1], by linarith [hΨx'_tgt.2.2]⟩
      · 
        intro x ⟨h0, h2, h1⟩
        exact hSext_in_surf x ⟨by linarith, by linarith, h1⟩
      · 
        intro x hx _ _
        exact hSext_in_surf x hx
      · 
        change ∀ x ∈ chartSlice (cecc_sq2DClosed 1) (-1) 1,
          Ψ x ∈ f_ann '' annModelMid → x 1 = 0
        rw [hSlice1_eq]
        exact hSurfZero
      · 
        exact hGPA_coreHat
      · 
        intro x
        refine ⟨?_, le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
        change max 0 (min (1 / 2) (2 * (3 / 4 - max (|(BraidClosure.mkR3 (x 0) 0 (x 2)) 0|)
          (|(BraidClosure.mkR3 (x 0) 0 (x 2)) 2|)))) =
          max 0 (min (1 / 2) (2 * (3 / 4 - max (|x 0|) (|x 2|))))
        rw [hMk0, hMk2]
      · 
        intro x hx _ hx_not_open
        have hmax_ge : 13 / 16 ≤ max (|x 0|) (|x 2|) := by
          by_contra hlt
          have hlt' : max (|x 0|) (|x 2|) < 13 / 16 := not_le.mp hlt
          exact hx_not_open ⟨lt_of_le_of_lt (le_max_left _ _) hlt',
            lt_of_le_of_lt (le_max_right _ _) hlt', hx.2.2⟩
        change max 0 (min (1 / 2) (2 * (3 / 4 - max (|x 0|) (|x 2|)))) = 0
        exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
      · 
        rintro x₀ ⟨hx₀_trim, hx₀_not_open⟩
        have hmax_ge : 7 / 8 ≤ max (|x₀ 0|) (|x₀ 2|) := by
          by_contra hlt
          have hlt' : max (|x₀ 0|) (|x₀ 2|) < 7 / 8 := not_le.mp hlt
          exact hx₀_not_open ⟨lt_of_le_of_lt (le_max_left _ _) hlt',
            lt_of_le_of_lt (le_max_right _ _) hlt', hx₀_trim.2.2⟩
        change max 0 (min (1 / 2) (2 * (3 / 4 - max (|x₀ 0|) (|x₀ 2|)))) = 0
        exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
      · 
        intro x hx _ _
        rw [hSlice_iff] at hx
        have hx_cube : x ∈ closedCube3 1 := by
          rw [← hSlice1_eq, hSlice_iff]
          exact ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2.1, hx.2.2.2⟩
        have hΨx_tgt : Ψ x ∈ O_core_tgt := hSub_Ocore_tgt (hCube_in_Ocore x hx_cube)
        exact ⟨by linarith [hΨx_tgt.2.1], by linarith [hΨx_tgt.2.2]⟩
    · 
      unfold cecc_HasChartNormalSignAlign
      change ∀ d ∈ domTris, ∀ u_star ∈ surfTriOpen d,
        f_ann u_star ∈ Ψ '' interior (chartSlice (cecc_sq2DClosed 1) (-1) 1) →
        ∀ A_d : R3 →ᵃ[ℝ] R3, Set.EqOn f_ann A_d (annTriSet d) →
        let w₀ := A_d.linear (BraidClosure.mkR3 1 0 0)
        let w₂ := A_d.linear (BraidClosure.mkR3 0 0 1)
        let ν := σ_ori • crossR3 w₂ w₀
        ∃ δ_n : ℝ, 0 < δ_n ∧ ∀ s ∈ Set.Ioo (0 : ℝ) δ_n,
          f_ann u_star + s • ν ∈ Ψ '' {x : R3 | x ∈ interior (chartSlice (cecc_sq2DClosed 1) (-1) 1) ∧ 0 < x 1} ∧
          f_ann u_star - s • ν ∈ Ψ '' {x : R3 | x ∈ interior (chartSlice (cecc_sq2DClosed 1) (-1) 1) ∧ x 1 < 0}
      rw [hSlice1_eq, hIntCube1]
      exact hAlign_cube
    · 
      change Ψ '' chartSlice (cecc_sq2DClosed 1) (-1) 1 ⊆ O_core_tgt
      rw [hSlice1_eq, hImg_U]
      exact Set.Subset.trans hU_sub hSub_Ocore_tgt

  
  have hClosed_Acore : IsClosed A_core := by
    have hClosed_shell : IsClosed (plTorusShell (1 / 4) (1 / 2)) :=
      (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)
    have hClosed_ann : IsClosed shellPieceAnn :=
      hClosed_shell.inter ((isClosed_le continuous_const (hCont_coord 0)).inter
        (isClosed_le (hCont_coord 1).abs continuous_const))
    have hClosed_mid : IsClosed annModelMid :=
      hClosed_ann.inter ((isClosed_le continuous_const hCont_dist).inter
        ((isClosed_le hCont_dist continuous_const).inter
          (isClosed_eq (hCont_coord 1) continuous_const)))
    exact hClosed_mid.inter ((isClosed_le continuous_const hCont_dist).inter
      (isClosed_le hCont_dist continuous_const))
  have hComp_Acore : IsCompact A_core := by
    refine IsCompact.of_isClosed_subset (hCompCube 3) hClosed_Acore ?_
    intro u hu i
    have hd : max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) ≤ 1 / 2 := hu.1.1.1.2
    have h1 : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hd
    have h2 : |u 2| ≤ 1 / 2 := le_trans (le_max_right _ _) hd
    have hm : max (|u 0|) (|u 1|) ≤ 5 / 2 := by linarith [(abs_le.mp h1).2]
    fin_cases i
    · change |u 0| ≤ 3; linarith [le_max_left (|u 0|) (|u 1|)]
    · change |u 1| ≤ 3; linarith [le_max_right (|u 0|) (|u 1|)]
    · change |u 2| ≤ 3; linarith
  have hComp_Kcore : IsCompact (f_ann '' A_core) :=
    hComp_Acore.image_of_continuousOn (hPA_f.2.2.1.mono (fun _ hu => hu.1))

  have hex_chart : ∀ p : A_core,
      ∃ (U : Set R3) (Ψ Ψ_inv : R3 → R3),
        U ⊆ O_core ∧
        Ψ 0 = f_ann p.1 ∧
        IsPLHomeoOn (closedCube3 1) U Ψ Ψ_inv ∧
        U ∩ (f_ann '' annModelMid) = Ψ '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} ∧
        Ψ '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} ⊆
          f_ann '' {u : R3 | u ∈ annModelMid ∧ 19 / 64 < plTorusDist u ∧ plTorusDist u < 29 / 64} ∧
        (∀ d ∈ domTris, ∀ u_star ∈ surfTriOpen d,
          f_ann u_star ∈ Ψ '' openCube3 1 →
          ∀ A_d : R3 →ᵃ[ℝ] R3, Set.EqOn f_ann A_d (annTriSet d) →
          let w₀ := A_d.linear (BraidClosure.mkR3 1 0 0)
          let w₂ := A_d.linear (BraidClosure.mkR3 0 0 1)
          let ν := σ_ori • crossR3 w₂ w₀
          ∃ δ_n : ℝ, 0 < δ_n ∧ ∀ s ∈ Set.Ioo (0 : ℝ) δ_n,
            f_ann u_star + s • ν ∈ Ψ '' {x : R3 | x ∈ openCube3 1 ∧ 0 < x 1} ∧
            f_ann u_star - s • ν ∈ Ψ '' {x : R3 | x ∈ openCube3 1 ∧ x 1 < 0}) := by
    intro p
    obtain ⟨h19, h29, hfo⟩ := hAcore_props p.1 p.2
    exact hCharts p.1 p.2.1 h19 h29 O_core hOpen_Ocore hfo

  let U_fn : A_core → Set R3 := fun p => Classical.choose (hex_chart p)
  let Ψ_fn : A_core → R3 → R3 := fun p => Classical.choose (Classical.choose_spec (hex_chart p))
  let Ψ_inv_fn : A_core → R3 → R3 := fun p =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_chart p)))
  have hSpec_fn : ∀ p : A_core,
      U_fn p ⊆ O_core ∧
      Ψ_fn p 0 = f_ann p.1 ∧
      IsPLHomeoOn (closedCube3 1) (U_fn p) (Ψ_fn p) (Ψ_inv_fn p) ∧
      U_fn p ∩ (f_ann '' annModelMid) = Ψ_fn p '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} ∧
      Ψ_fn p '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} ⊆
        f_ann '' {u : R3 | u ∈ annModelMid ∧ 19 / 64 < plTorusDist u ∧ plTorusDist u < 29 / 64} ∧
      (∀ d ∈ domTris, ∀ u_star ∈ surfTriOpen d,
        f_ann u_star ∈ Ψ_fn p '' openCube3 1 →
        ∀ A_d : R3 →ᵃ[ℝ] R3, Set.EqOn f_ann A_d (annTriSet d) →
        let w₀ := A_d.linear (BraidClosure.mkR3 1 0 0)
        let w₂ := A_d.linear (BraidClosure.mkR3 0 0 1)
        let ν := σ_ori • crossR3 w₂ w₀
        ∃ δ_n : ℝ, 0 < δ_n ∧ ∀ s ∈ Set.Ioo (0 : ℝ) δ_n,
          f_ann u_star + s • ν ∈ Ψ_fn p '' {x : R3 | x ∈ openCube3 1 ∧ 0 < x 1} ∧
          f_ann u_star - s • ν ∈ Ψ_fn p '' {x : R3 | x ∈ openCube3 1 ∧ x 1 < 0}) :=
    fun p => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_chart p)))

  let C_fn : A_core → AlignedCollarChart := fun p => cecc_mkCoreCubeChart (Ψ_fn p) (Ψ_inv_fn p)
  let V_fn : A_core → Set R3 := fun p => Ψ_fn p '' openCube3 (1 / 2)

  have hOpen_Vfn : ∀ p : A_core, IsOpen (V_fn p) := by
    intro p
    have hPL_p := (hSpec_fn p).2.2.1
    have hInj_p : Set.InjOn (Ψ_fn p) (closedCube3 1) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      calc x₁ = Ψ_inv_fn p (Ψ_fn p x₁) := (hPL_p.2.2.2.2.1 x₁ hx₁).symm
        _ = Ψ_inv_fn p (Ψ_fn p x₂) := by rw [hEq]
        _ = x₂ := hPL_p.2.2.2.2.1 x₂ hx₂
    refine hTK.2.2.1 (closedCube3 1) (openCube3 (1 / 2)) (Ψ_fn p)
      (hCompCube 1) hPL_p.1 hInj_p (hOpenCube (1 / 2)) ?_
    rw [hIntCube1]
    intro x hx i
    exact lt_trans (hx i) (by norm_num)

  have hCover_Kcore : f_ann '' A_core ⊆ ⋃ p : A_core, V_fn p := by
    rintro _ ⟨u, hu, rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨u, hu⟩, 0, ?_, (hSpec_fn ⟨u, hu⟩).2.1⟩
    intro i
    simp only [PiLp.zero_apply, abs_zero]
    norm_num

  obtain ⟨t, ht_cov⟩ := hComp_Kcore.elim_finite_subcover V_fn hOpen_Vfn hCover_Kcore
  let coreCharts : List AlignedCollarChart := t.toList.map C_fn
  refine ⟨coreCharts, ?_, ?_⟩
  · intro C hC
    rcases List.mem_map.mp hC with ⟨p, _, rfl⟩
    obtain ⟨hU_p, _, hPL_p, hInter_p, _, hAlign_p⟩ := hSpec_fn p
    exact (hWrapChart (U_fn p) (Ψ_fn p) (Ψ_inv_fn p) hU_p hPL_p hInter_p hAlign_p).2
  · intro u hu h153 h231
    have hu_core : u ∈ A_core := ⟨hu, h153, h231⟩
    have hfu_mem : f_ann u ∈ ⋃ p ∈ t, V_fn p := ht_cov (Set.mem_image_of_mem f_ann hu_core)
    rcases Set.mem_iUnion₂.mp hfu_mem with ⟨p, hp_t, x, hx_half, hx_eq⟩
    obtain ⟨hU_p, _, hPL_p, hInter_p, _, hAlign_p⟩ := hSpec_fn p
    have hSurfZero_p := (hWrapChart (U_fn p) (Ψ_fn p) (Ψ_inv_fn p) hU_p hPL_p hInter_p hAlign_p).1
    have hx_cube1 : x ∈ closedCube3 1 :=
      fun i => le_of_lt (lt_trans (hx_half i) (by norm_num))
    have hx1_zero : x 1 = 0 :=
      hSurfZero_p x hx_cube1 (hx_eq ▸ Set.mem_image_of_mem f_ann hu)
    have hx_supp : x ∈ (C_fn p).S_supp :=
      ⟨le_of_lt (lt_trans (hx_half 0) (by norm_num)),
       le_of_lt (lt_trans (hx_half 2) (by norm_num)),
       hx1_zero⟩
    have hC_mem : C_fn p ∈ coreCharts :=
      List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hp_t, rfl⟩
    refine ⟨C_fn p, hC_mem, ⟨x, hx_supp, hx_eq⟩, ?_⟩
    have hinv_eq : (C_fn p).Ψ_inv (f_ann u) = x := by
      change Ψ_inv_fn p (f_ann u) = x
      rw [← hx_eq]
      exact hPL_p.2.2.2.2.1 x hx_cube1
    rw [hinv_eq]
    change max 0 (min (1 / 2) (2 * (3 / 4 - max (|x 0|) (|x 2|)))) = 1 / 2
    have hmax_lt : max (|x 0|) (|x 2|) < 1 / 2 := max_lt (hx_half 0) (hx_half 2)
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]


theorem collar_end_charts_and_core_cover (hTK : PAOrientedToolkitProp)
    (V_out O_in N_in O_sub : Set R3)
    (σ_ori : ℝ)
    (β_out β_in Φ_col f_ann : R3 → R3)
    (c : ℝ)
    (K domTris : List AnnTri3)
    (hComp_V : IsCompact V_out)
    (hOpen_Oin : IsOpen O_in)
    (hSub_Oin : O_in ⊆ V_out)
    (hOpen_Osub : IsOpen O_sub)
    (hSub_Osub : O_sub ⊆ N_in)
    (hSub_Nin : N_in ⊆ O_in)
    (hInt_W : interior (V_out \ O_sub) = O_in \ N_in)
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
    (hSurf : IsCollarAlignedSurf (annSubShell V_out O_sub Φ_col) β_out β_in Φ_col c K)
    (hPA_f : IsPAOnTriSurf domTris annModelMid f_ann)
    (hInj_f : Set.InjOn f_ann annModelMid)
    (hImg_f : f_ann '' annModelMid = annSurfCarrier K)
    (hOut_f : ∀ u ∈ annModelMid, 57 / 128 ≤ plTorusDist u →
      f_ann u = β_out (BraidClosure.mkR3 (u 0) c (u 2)))
    (hIn_f : ∀ v ∈ annModelMid, plTorusDist v ≤ 39 / 128 →
      f_ann v = β_in (BraidClosure.mkR3 (v 0) c (v 2)))
    (hCharts : HasAlignedSurfCubeCharts σ_ori domTris f_ann) :
    ∃ charts : List AlignedCollarChart,
      IsAlignedCollarChartSystem V_out O_sub σ_ori c β_out β_in Φ_col f_ann domTris charts :=
by
  have hPAOpen : PAOpenAndSubPartitionProp := pa_open_image_and_sub_partition
  have hLat : scddGlobalPALatticeSpec :=
    ⟨global_pa_lattice_and_mcshane_approx.1,
     global_pa_lattice_and_mcshane_approx.2.1,
     global_pa_lattice_and_mcshane_approx.2.2.1,
     global_pa_lattice_and_mcshane_approx.2.2.2.1⟩
  have hOriToPA : ∀ {σ : ℝ} {X : Set R3} {F : R3 → R3},
      HasOrientedPAOn σ X F → IsPiecewiseAffineMapOn X F := by
    rintro σ X F ⟨hCont, cells, hPart, hAff⟩
    exact ⟨hCont, cells, hPart, fun H hH => let ⟨A, _, hEq⟩ := hAff H hH; ⟨A, hEq⟩⟩
  have hPA_βout : IsPiecewiseAffineMapOn (plTorusShell (7 / 16) (1 / 2)) β_out :=
    hOriToPA hOri_βout
  have hPA_βin : IsPiecewiseAffineMapOn (plTorusShell (1 / 4) (5 / 16)) β_in :=
    hOriToPA hOri_βin
  have hSub_surf : f_ann '' annModelMid ⊆ annSubShell V_out O_sub Φ_col := by
    rw [hImg_f]
    exact hSurf.2.2.2.2.1
  obtain ⟨hDistIndep, hMiter, _, hRad19_29, hRadCore⟩ :=
    ann_mid_radial_confinement_and_miter_partition V_out O_sub β_out β_in Φ_col f_ann c K
      hInv_βout hInv_βin hSurf hInj_f hImg_f hOut_f hIn_f
  let C_out : AlignedCollarChart := cecc_mkOuterCollarChart c β_out Φ_col
  let C_in : AlignedCollarChart := cecc_mkInnerCollarChart c β_in Φ_col
  obtain ⟨hGeom_out, hGeom_in, hDisj_end, hEnd_out, hEnd_in⟩ :=
    collar_end_charts_geom_and_end_slices hTK hPAOpen hLat V_out O_sub c
      β_out β_in Φ_col f_ann K hDistIndep hMiter
      hPA_βout hInj_βout hMaps_βout hPA_βin hInj_βin hMaps_βin
      hDisj_β hInv_βout hInv_βin hSurf hImg_f hOut_f hIn_f
  have hExtractZero : ∀ {C : AlignedCollarChart},
      cecc_IsCollarChartGeomProps V_out O_sub Φ_col f_ann C →
      (∀ x ∈ chartSlice C.S_ext (-1) 1, C.Ψ x ∈ f_ann '' annModelMid → x 1 = 0) := by
    rintro C ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h20, _⟩
    exact h20
  have hMidDistEq : ∀ u ∈ annModelMid,
      max (|u 0 - 2|) (|u 2|) ≤ 1 / 2 →
      plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
    intro u hu hle
    have hu_eq : BraidClosure.mkR3 (u 0) 0 (u 2) = u := by
      ext i
      fin_cases i <;> simp [BraidClosure.mkR3, hu.2.2.2]
    have hd := (hDistIndep u 0 hle (by norm_num)).2
    rwa [hu_eq] at hd
  have hNorm_out : cecc_HasChartNormalSignAlign σ_ori f_ann domTris C_out := by
    have hM_out := hMiter (57 / 128) (15 / 32) (by norm_num) (by norm_num)
    refine collar_end_chart_normal_sign_alignment hTK hLat V_out O_sub σ_ori c
      (57 / 128) (15 / 32) (7 / 16) (1 / 2) β_out Φ_col f_ann domTris C_out
      hσ_ori hSurf.1 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      hDistIndep hM_out.2.1 (hM_out.2.2 (-1) 1 (by norm_num))
      hOri_βout hMaps_βout hInv_βout hPA_Φcol.1 hPA_f hInj_f hSub_surf ?_
      rfl (fun _ => rfl) (fun _ => rfl) (hExtractZero hGeom_out)
    intro u hu hlo hhi
    have hd : plTorusDist u = max (|u 0 - 2|) (|u 2|) :=
      hMidDistEq u hu (by linarith)
    exact hOut_f u hu (by linarith)
  have hNorm_in : cecc_HasChartNormalSignAlign σ_ori f_ann domTris C_in := by
    have hM_in := hMiter (9 / 32) (39 / 128) (by norm_num) (by norm_num)
    refine collar_end_chart_normal_sign_alignment hTK hLat V_out O_sub σ_ori c
      (9 / 32) (39 / 128) (1 / 4) (5 / 16) β_in Φ_col f_ann domTris C_in
      hσ_ori hSurf.1 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      hDistIndep hM_in.2.1 (hM_in.2.2 (-1) 1 (by norm_num))
      hOri_βin hMaps_βin hInv_βin hPA_Φcol.1 hPA_f hInj_f hSub_surf ?_
      rfl (fun _ => rfl) (fun _ => rfl) (hExtractZero hGeom_in)
    intro u hu _ hhi
    have hd : plTorusDist u = max (|u 0 - 2|) (|u 2|) :=
      hMidDistEq u hu (by linarith)
    exact hIn_f u hu (by linarith)
  obtain ⟨coreCharts, hCoreProps, hCoreCover⟩ :=
    core_cube_charts_finite_cover hTK hLat V_out O_in N_in O_sub σ_ori
      Φ_col f_ann domTris hInt_W hSub_mid hPA_Φcol hPA_f hSub_surf hRadCore hCharts
  let charts : List AlignedCollarChart := [C_out, C_in] ++ coreCharts
  refine ⟨charts, ?_, hRad19_29, ?_, ?_, ?_, ?_⟩
  · dsimp only [charts]
    simp
  · intro C hC
    have hBoth : cecc_IsCollarChartGeomProps V_out O_sub Φ_col f_ann C ∧
        cecc_HasChartNormalSignAlign σ_ori f_ann domTris C := by
      dsimp only [charts] at hC
      rcases List.mem_append.mp hC with hEnd | hCore
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hEnd
        rcases hEnd with rfl | rfl
        · exact ⟨hGeom_out, hNorm_out⟩
        · exact ⟨hGeom_in, hNorm_in⟩
      · exact ⟨(hCoreProps C hCore).1, (hCoreProps C hCore).2.1⟩
    rcases hBoth with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩, h26⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26⟩
  · intro u hu
    by_cases h231 : 231 / 512 ≤ plTorusDist u
    · obtain ⟨hΨu, hΨinv, hu_supp, hHat, _⟩ := hEnd_out u hu h231
      refine ⟨C_out, ?_, ⟨u, hu_supp, hΨu⟩, ?_⟩
      · dsimp only [charts]; simp
      · rw [hΨinv]; exact hHat
    · by_cases h153 : plTorusDist u ≤ 153 / 512
      · obtain ⟨_, hΨu, hΨinv, hu_supp, hHat, _⟩ := hEnd_in u hu h153
        refine ⟨C_in, ?_, ⟨u, hu_supp, hΨu⟩, ?_⟩
        · dsimp only [charts]; simp
        · rw [hΨinv]; exact hHat
      · obtain ⟨C, hC_mem, hSupp, hHat⟩ :=
          hCoreCover u hu (by linarith) (by linarith)
        exact ⟨C, List.mem_append.mpr (Or.inr hC_mem), hSupp, hHat⟩
  · intro k hk2
    have hlen_pre : ([C_out, C_in] : List AlignedCollarChart).length ≤ k.val := hk2
    have hk_mem : charts[k.val]'k.isLt ∈ coreCharts := by
      dsimp only [charts]
      rw [List.getElem_append_right hlen_pre]
      exact List.getElem_mem _
    exact (hCoreProps _ hk_mem).2.2
  · intro h0 h1
    exact ⟨hDisj_end, hEnd_out, hEnd_in⟩

