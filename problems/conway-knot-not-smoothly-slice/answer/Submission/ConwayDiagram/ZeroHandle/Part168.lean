import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part164
import Submission.ConwayDiagram.ZeroHandle.Part165
import Submission.ConwayDiagram.ZeroHandle.Part167

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem residual_shell_prism_tube_and_double_schoenflies : ∀ (W₁₁ M₃ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₃_m : (Fin M₃.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X_skel : Set (Fin W₁₁.n → ℝ))
      (S_bdry₃ B_in₃ : Set (Fin M₃.n → ℝ))
      (g_skel : (Fin W₁₁.n → ℝ) → Torus3)
      (g_skel_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (f_plus f_minus : Finset (Fin M₃.n))
      (B₀ B₁ B₂ : R3)
      (Φ₁₁' : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ₁₁'_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (Φ_til_B3 : (Fin W₁₁.n → ℝ) → R3)
      (P_prism R_star : Set R3)
      (Ψ_in Ψ_in_inv Ψ_prism Ψ_prism_inv Ψ_star Ψ_star_inv : R3 → R3),
      let P_ext := (Set.univ : Set Torus3) \ (torus3Proj '' openCube3 (1 / 8))
      let B₃ := (ι₃_m '' M₃.carrier) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4))
      let B'₀ := (2 / 3 : ℝ) • B₀ + (1 / 6 : ℝ) • B₁ + (1 / 6 : ℝ) • B₂
      let B'₁ := (1 / 6 : ℝ) • B₀ + (2 / 3 : ℝ) • B₁ + (1 / 6 : ℝ) • B₂
      let B'₂ := (1 / 6 : ℝ) • B₀ + (1 / 6 : ℝ) • B₁ + (2 / 3 : ℝ) • B₂
      let Δ_top := wtDeltaTop B'₀ B'₁ B'₂
      let M_b0 := wtTabMid B'₀ B'₁ B'₂ B'₀
      let M_b1 := wtTabMid B'₀ B'₁ B'₂ B'₁
      let M_b2 := wtTabMid B'₀ B'₁ B'₂ B'₂
      let D_prism_model := {u : R3 | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1 ∧ 0 ≤ u 2 ∧ u 2 ≤ 1}
      let U_in_tet := wtClosedHomTet (1 / 4)
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₃ →
      IsPreconnected M₃.carrier →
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
      ι₃_m '' zhSimplexCarrier M₃.n f_plus =
        (g_skel_inv ∘ torus3Proj) '' convexHull ℝ {B₀, B₁, B₂} →
      (∃ A_f : R3 →ᵃ[ℝ] (Fin M₃.n → ℝ),
        ∀ x ∈ convexHull ℝ {B₀, B₁, B₂},
          A_f x ∈ zhSimplexCarrier M₃.n f_plus ∧
          ι₃_m (A_f x) = g_skel_inv (torus3Proj x)) →
      M₃.isBdryFace f_minus →
      zhSimplexCarrier M₃.n f_minus ⊆ B_in₃ →
      ι₃_m '' zhSimplexCarrier M₃.n f_minus =
        zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
          {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} →
      (∃ A_m₃ : R3 →ᵃ[ℝ] (Fin M₃.n → ℝ),
        ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
          A_m₃ u ∈ zhSimplexCarrier M₃.n f_minus ∧
          ι₃_m (A_m₃ u) = zhStdTetEmbed W₁₁.n t₀ u) →
      ContinuousOn Φ₁₁' W₁₁.carrier →
      Continuous Φ₁₁'_inv →
      Set.MapsTo Φ₁₁'_inv Set.univ W₁₁.carrier →
      (∀ w ∈ W₁₁.carrier, Φ₁₁'_inv (Φ₁₁' w) = w) →
      (∀ p : Torus3, Φ₁₁' (Φ₁₁'_inv p) = p) →
      ContinuousOn Φ_til_B3 B₃ →
      (∀ w ∈ B₃, torus3Proj (Φ_til_B3 w) = Φ₁₁' w) →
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
      BrownSchoenflies3DProp →
      ∃ (b_flip : Bool)
        (g_ball : (Fin W₁₁.n → ℝ) → R3)
        (g_ball_inv : R3 → (Fin W₁₁.n → ℝ)),
        ContinuousOn g_ball B₃ ∧
        ContinuousOn g_ball_inv (closedCube3 (1 / 8)) ∧
        Set.MapsTo g_ball B₃ (closedCube3 (1 / 8)) ∧
        Set.MapsTo g_ball_inv (closedCube3 (1 / 8)) B₃ ∧
        (∀ w ∈ B₃, g_ball_inv (g_ball w) = w) ∧
        (∀ y ∈ closedCube3 (1 / 8), g_ball (g_ball_inv y) = y) ∧
        (∀ y ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8),
          g_ball_inv y = g_skel_inv (torus3Proj y)) ∧
        (∀ y ∈ Δ_top,
          g_ball_inv y = zhStdTetEmbed W₁₁.n t₀
            (if b_flip then BraidClosure.mkR3 (Ψ_in y 1) (Ψ_in y 0) (Ψ_in y 2) else Ψ_in y)) :=
by
  classical
  intro W₁₁ M₃ t₀ ι₃_m X_skel S_bdry₃ B_in₃ g_skel g_skel_inv f_plus f_minus B₀ B₁ B₂
    Φ₁₁' Φ₁₁'_inv Φ_til_B3 P_prism R_star Ψ_in Ψ_in_inv Ψ_prism Ψ_prism_inv Ψ_star Ψ_star_inv
    P_ext B₃ B'₀ B'₁ B'₂ Δ_top M_b0 M_b1 M_b2 D_prism_model U_in_tet
    hMan_W _hBdry_W ht₀ hMan_M3 hPreconn_M3 hInj_ι3 hComp_Xskel hDisj_Xskel hDisj_M3 hUnion_W
    hClosed_S3 hClosed_Bin3 hDisj_S3Bin3 hBdry_M3 hImg_Bin3 hInter_XB3
    hCont_gskel hCont_gskel_inv hMaps_gskel hMaps_gskel_inv hLeft_gskel hRight_gskel hImg_S3
    hf_plus_bdry hf_plus_sub hNonColl_B hf_plus_img hAf
    hf_minus_bdry hf_minus_sub hf_minus_img hAm3
    hCont_Φ11' hCont_Φ11'_inv hMaps_Φ11'_inv hLeft_Φ11' hRight_Φ11' hCont_Φtil hProj_Φtil
    hClosed_Δtop hClosed_Pprism hClosed_Rstar hΔtop_sub18 hUnion_cube18
    hInter_ΔP hInter_Pbdry hInter_Rbdry hInter_ΔR hInter_PR
    hCont_Ψin hCont_Ψin_inv hMaps_Ψin hMaps_Ψin_inv hLeft_Ψin hRight_Ψin hImg_Ψin_bdry
    hCont_Ψprism hCont_Ψprism_inv hMaps_Ψprism hMaps_Ψprism_inv hLeft_Ψprism hRight_Ψprism
    hΨprism_0 hΨprism_1
    hCont_Ψstar hCont_Ψstar_inv hMaps_Ψstar hMaps_Ψstar_inv hLeft_Ψstar hRight_Ψstar
    hImg_Ψstar_bdry hBrown

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCoord_le_norm : ∀ (u : R3) (i : Fin 3), |u i| ≤ ‖u‖ := by
    intro u i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i; have hi := hle i; have h0 : 0 ≤ |u i| := abs_nonneg _; nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith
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
    exact hNorm_le_two_sup x M (le_max_right B 0) (fun i => le_trans (hx i) (le_max_left B 0))

  
  have hCompactBijInv : ∀ {α β : Type} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]
      {A : Set α} {B : Set β} {f : α → β} [Nonempty α],
      IsCompact A → ContinuousOn f A →
      Set.MapsTo f A B → Set.InjOn f A → Set.SurjOn f A B →
      ∃ g : β → α,
        ContinuousOn g B ∧
        Set.MapsTo g B A ∧
        (∀ x ∈ A, g (f x) = x) ∧
        (∀ y ∈ B, f (g y) = y) := by
    intro α β _ _ _ A B f _ hComp hCont hMaps hInj hSurj
    have _ : CompactSpace ↥A := isCompact_iff_compactSpace.mp hComp
    let f_sub : ↥A → ↥B := fun x => ⟨f x.1, hMaps x.2⟩
    have hBij : Function.Bijective f_sub := by
      refine ⟨fun x₁ x₂ h => Subtype.ext (hInj x₁.2 x₂.2 (congrArg Subtype.val h)), fun y => ?_⟩
      obtain ⟨x, hxA, hfx⟩ := hSurj y.2
      exact ⟨⟨x, hxA⟩, Subtype.ext hfx⟩
    let e : ↥A ≃ ↥B := Equiv.ofBijective f_sub hBij
    have hCont_e : Continuous ⇑e :=
      (continuousOn_iff_continuous_domRestrict.mp hCont).subtype_mk _
    have hCont_symm : Continuous ⇑e.symm := hCont_e.continuous_symm_of_equiv_compact_to_t2
    let d₀ : α := Classical.arbitrary α
    let g : β → α := fun y => if hy : y ∈ B then (e.symm ⟨y, hy⟩).1 else d₀
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : B.domRestrict g = Subtype.val ∘ ⇑e.symm := by
        funext ⟨y, hy⟩
        change (if hy' : y ∈ B then (e.symm ⟨y, hy'⟩).1 else d₀) = (e.symm ⟨y, hy⟩).1
        simp [hy]
      rw [hEq]
      exact continuous_subtype_val.comp hCont_symm
    · intro y hy
      simp only [g, hy, ↓reduceDIte]
      exact (e.symm ⟨y, hy⟩).2
    · intro x hx
      have hfx : f x ∈ B := hMaps hx
      simp only [g, hfx, ↓reduceDIte]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
    · intro y hy
      simp only [g, hy, ↓reduceDIte]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)

  
  have hConvHull3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (P₀ P₁ P₂ x : E),
      x ∈ convexHull ℝ ({P₀, P₁, P₂} : Set E) ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          x = α₀ • P₀ + α₁ • P₁ + α₂ • P₂ := by
    intro E _ _ P₀ P₁ P₂ x
    let S : Set E := {y | ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
      y = α₀ • P₀ + α₁ • P₁ + α₂ • P₂}
    have hSub_base : ({P₀, P₁, P₂} : Set E) ⊆ S := by
      rintro y (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    have hConvS : Convex ℝ S := by
      rintro y₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hasum, rfl⟩
        y₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hbsum, rfl⟩ u v hu hv huv
      refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
        by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
      module
    constructor
    · exact fun hx => convexHull_min hSub_base hConvS hx
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩
      have hC := convex_convexHull ℝ ({P₀, P₁, P₂} : Set E)
      have hP₀ : P₀ ∈ convexHull ℝ ({P₀, P₁, P₂} : Set E) :=
        subset_convexHull ℝ _ (Set.mem_insert _ _)
      have hP₁ : P₁ ∈ convexHull ℝ ({P₀, P₁, P₂} : Set E) :=
        subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hP₂ : P₂ ∈ convexHull ℝ ({P₀, P₁, P₂} : Set E) :=
        subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      by_cases h12 : α₁ + α₂ = 0
      · have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        rw [h0, h1, h2]
        simpa using hP₀
      · have h12_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have h12_ne : α₁ + α₂ ≠ 0 := ne_of_gt h12_pos
        have hq_mem : (α₁ / (α₁ + α₂)) • P₁ + (α₂ / (α₁ + α₂)) • P₂ ∈
            convexHull ℝ ({P₀, P₁, P₂} : Set E) :=
          hC hP₁ hP₂ (div_nonneg hα₁ (le_of_lt h12_pos)) (div_nonneg hα₂ (le_of_lt h12_pos))
            (by rw [← add_div, div_self h12_ne])
        have hcomb := hC hP₀ hq_mem hα₀ (le_of_lt h12_pos) (by linarith)
        have hEq : α₀ • P₀ + (α₁ + α₂) • ((α₁ / (α₁ + α₂)) • P₁ + (α₂ / (α₁ + α₂)) • P₂) =
            α₀ • P₀ + α₁ • P₁ + α₂ • P₂ := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12_ne, mul_div_cancel₀ _ h12_ne,
            add_assoc]
        rwa [hEq] at hcomb

  have hAffCombo3 : ∀ {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
      (A : E →ᵃ[ℝ] F) (P₀ P₁ P₂ : E) (α₀ α₁ α₂ : ℝ),
      α₀ + α₁ + α₂ = 1 →
      A (α₀ • P₀ + α₁ • P₁ + α₂ • P₂) = α₀ • A P₀ + α₁ • A P₁ + α₂ • A P₂ := by
    intro E F _ _ _ _ A P₀ P₁ P₂ α₀ α₁ α₂ hsum
    have hα₀ : α₀ = 1 - α₁ - α₂ := by linarith
    have hvadd_in : α₀ • P₀ + α₁ • P₁ + α₂ • P₂ = (α₁ • (P₁ -ᵥ P₀) + α₂ • (P₂ -ᵥ P₀)) +ᵥ P₀ := by
      rw [hα₀, vsub_eq_sub, vsub_eq_sub, vadd_eq_add]; module
    rw [hvadd_in, AffineMap.map_vadd, map_add, map_smul, map_smul,
      AffineMap.linearMap_vsub, AffineMap.linearMap_vsub]
    simp only [vsub_eq_sub, vadd_eq_add]
    rw [hα₀]; module

  
  
  
  have hBdryFaceSubCarr : ∀ f : Finset (Fin M₃.n), M₃.isBdryFace f →
      zhSimplexCarrier M₃.n f ⊆ M₃.carrier := by
    intro f hf w hw
    have hlen : 0 < (M₃.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      rw [hf.2]; exact zero_lt_one
    obtain ⟨t, ht_mem⟩ := List.exists_mem_of_length_pos hlen
    rw [List.mem_filter] at ht_mem
    have hf_sub_t : f ⊆ zhTetFinset t := of_decide_eq_true ht_mem.2
    refine ⟨t, ht_mem.1, hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hif => hi (hf_sub_t hif))⟩

  have hBdrySubCarr_M3 : M₃.bdryCarrier ⊆ M₃.carrier := by
    rintro w ⟨f, hf, hw⟩
    exact hBdryFaceSubCarr f hf hw

  have hPiSingleMem : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n}, v ∈ s →
      Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hv
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = v
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · simp
    · have hne : i ≠ v := fun h => hi (h ▸ hv)
      exact Pi.single_eq_of_ne hne 1

  have hSimplexEqSingle : ∀ {n : ℕ} {s : Finset (Fin n)} {w : Fin n → ℝ} {v : Fin n},
      w ∈ zhSimplexCarrier n s → w v = 1 → w = Pi.single v (1 : ℝ) := by
    intro n s w v hw hwv
    have hsum_erase : ∑ i ∈ (Finset.univ : Finset (Fin n)).erase v, w i = 0 := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) w (Finset.mem_univ v)
      rw [hw.2.1, hwv] at hsplit
      linarith
    have hzero_erase : ∀ i ∈ (Finset.univ : Finset (Fin n)).erase v, w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw.1 i)).mp hsum_erase
    funext i
    by_cases hiv : i = v
    · subst hiv; simpa using hwv
    · rw [Pi.single_eq_of_ne hiv]
      exact hzero_erase i (Finset.mem_erase.mpr ⟨hiv, Finset.mem_univ i⟩)

  have hExtractEnum : ∀ (P₀ P₁ P₂ : R3) (f : Finset (Fin M₃.n))
      (A : R3 →ᵃ[ℝ] (Fin M₃.n → ℝ)) (g : R3 → (Fin W₁₁.n → ℝ)),
      M₃.isBdryFace f →
      ι₃_m '' zhSimplexCarrier M₃.n f = g '' convexHull ℝ {P₀, P₁, P₂} →
      (∀ x ∈ convexHull ℝ {P₀, P₁, P₂},
        A x ∈ zhSimplexCarrier M₃.n f ∧ ι₃_m (A x) = g x) →
      ∃ v_enum : Fin 3 → Fin M₃.n,
        Function.Injective v_enum ∧
        Finset.univ.image v_enum = f ∧
        (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          ι₃_m (α₀ • Pi.single (v_enum 0) 1 + α₁ • Pi.single (v_enum 1) 1 +
                α₂ • Pi.single (v_enum 2) 1) =
            g (α₀ • P₀ + α₁ • P₁ + α₂ • P₂)) := by
    intro P₀ P₁ P₂ f A g hf_bdry hf_img hA_spec
    let P : Fin 3 → R3 := ![P₀, P₁, P₂]
    have hPk_hull : ∀ k : Fin 3, P k ∈ convexHull ℝ {P₀, P₁, P₂} := by
      intro k
      fin_cases k
      · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
      · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact subset_convexHull ℝ _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hAPk_le1 : ∀ (k : Fin 3) (v : Fin M₃.n), A (P k) v ≤ 1 := by
      intro k v
      have hmem := (hA_spec (P k) (hPk_hull k)).1
      calc A (P k) v ≤ ∑ i : Fin M₃.n, A (P k) i :=
            Finset.single_le_sum (fun i _ => hmem.1 i) (Finset.mem_univ v)
        _ = 1 := hmem.2.1
    have hVertInAP : ∀ v ∈ f,
        Pi.single v (1 : ℝ) ∈ (Finset.univ : Finset (Fin 3)).image (fun k => A (P k)) := by
      intro v hv
      have hv_carr : Pi.single v (1 : ℝ) ∈ zhSimplexCarrier M₃.n f := hPiSingleMem hv
      have h_in_img : ι₃_m (Pi.single v (1 : ℝ)) ∈ g '' convexHull ℝ {P₀, P₁, P₂} := by
        rw [← hf_img]
        exact Set.mem_image_of_mem _ hv_carr
      obtain ⟨x_v, hxv_hull, hg_eq⟩ := h_in_img
      have hAx_spec := hA_spec x_v hxv_hull
      have hAx_eq : A x_v = Pi.single v (1 : ℝ) :=
        hInj_ι3 (hBdryFaceSubCarr f hf_bdry hAx_spec.1) (hBdryFaceSubCarr f hf_bdry hv_carr)
          (hAx_spec.2.trans hg_eq)
      obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαsum, rfl⟩ := (hConvHull3 P₀ P₁ P₂ x_v).mp hxv_hull
      have hAff_eq := hAffCombo3 A P₀ P₁ P₂ α₀ α₁ α₂ hαsum
      rw [hAx_eq] at hAff_eq
      have hval_v : 1 = α₀ * A (P 0) v + α₁ * A (P 1) v + α₂ * A (P 2) v := by
        have hv1 := congrFun hAff_eq v
        simpa [P] using hv1
      have hd0 : 0 ≤ 1 - A (P 0) v := by linarith [hAPk_le1 0 v]
      have hd1 : 0 ≤ 1 - A (P 1) v := by linarith [hAPk_le1 1 v]
      have hd2 : 0 ≤ 1 - A (P 2) v := by linarith [hAPk_le1 2 v]
      have hzero_comb : α₀ * (1 - A (P 0) v) + α₁ * (1 - A (P 1) v) + α₂ * (1 - A (P 2) v) = 0 := by
        linarith
      have hk_ex : ∃ k : Fin 3, A (P k) v = 1 := by
        by_cases h0_pos : 0 < α₀
        · refine ⟨0, ?_⟩
          have : α₀ * (1 - A (P 0) v) ≤ 0 := by nlinarith
          nlinarith
        · by_cases h1_pos : 0 < α₁
          · refine ⟨1, ?_⟩
            have : α₁ * (1 - A (P 1) v) ≤ 0 := by nlinarith
            nlinarith
          · have h2_pos : 0 < α₂ := by linarith
            refine ⟨2, ?_⟩
            have : α₂ * (1 - A (P 2) v) ≤ 0 := by nlinarith
            nlinarith
      obtain ⟨k, hk1⟩ := hk_ex
      have hAPk_eq : A (P k) = Pi.single v (1 : ℝ) :=
        hSimplexEqSingle (hA_spec (P k) (hPk_hull k)).1 hk1
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hAPk_eq⟩
    let singleFn : Fin M₃.n → (Fin M₃.n → ℝ) := fun v => Pi.single v (1 : ℝ)
    have hInjSingle : Function.Injective singleFn := by
      intro v₁ v₂ hEq
      by_contra hne
      have h1 := congrFun hEq v₁
      simp [singleFn, Pi.single_eq_of_ne hne] at h1
    let S_f := f.image singleFn
    let S_P := (Finset.univ : Finset (Fin 3)).image (fun k => A (P k))
    have hSub_fP : S_f ⊆ S_P := by
      rintro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact hVertInAP v hv
    have hCard_Sf : S_f.card = 3 := by
      rw [Finset.card_image_of_injective f hInjSingle, hf_bdry.1]
    have hCard_SP_le : S_P.card ≤ 3 := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin 3))) (f := fun k => A (P k))
    have hEq_fP : S_f = S_P :=
      Finset.eq_of_subset_of_card_le hSub_fP (by linarith)
    have hCard_SP : S_P.card = 3 := by rw [← hEq_fP, hCard_Sf]
    have hInj_AP : Function.Injective (fun k : Fin 3 => A (P k)) := by
      have hCard_eq : ((Finset.univ : Finset (Fin 3)).image (fun k => A (P k))).card =
          (Finset.univ : Finset (Fin 3)).card := by simpa [S_P] using hCard_SP
      have hInjOn := Finset.card_image_iff.mp hCard_eq
      exact fun k₁ k₂ h => hInjOn (Finset.mem_univ k₁) (Finset.mem_univ k₂) h
    have hex_v : ∀ k : Fin 3, ∃ v ∈ f, singleFn v = A (P k) := by
      intro k
      have hk_in : A (P k) ∈ S_f := by
        rw [hEq_fP]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
      exact Finset.mem_image.mp hk_in
    let v_enum : Fin 3 → Fin M₃.n := fun k => Classical.choose (hex_v k)
    have hv_mem : ∀ k : Fin 3, v_enum k ∈ f := fun k => (Classical.choose_spec (hex_v k)).1
    have hv_eq : ∀ k : Fin 3, Pi.single (v_enum k) (1 : ℝ) = A (P k) :=
      fun k => (Classical.choose_spec (hex_v k)).2
    have hInj_venum : Function.Injective v_enum := by
      intro k₁ k₂ hEq
      apply hInj_AP
      dsimp only
      rw [← hv_eq k₁, ← hv_eq k₂, hEq]
    have hImg_venum : Finset.univ.image v_enum = f := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro v hv
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
        exact hv_mem k
      · rw [Finset.card_image_of_injective _ hInj_venum, hf_bdry.1]
        simp
    refine ⟨v_enum, hInj_venum, hImg_venum, ?_⟩
    intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hαsum
    have hx_hull : α₀ • P₀ + α₁ • P₁ + α₂ • P₂ ∈ convexHull ℝ {P₀, P₁, P₂} :=
      (hConvHull3 P₀ P₁ P₂ _).mpr ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαsum, rfl⟩
    have hv0 : Pi.single (v_enum 0) (1 : ℝ) = A P₀ := hv_eq 0
    have hv1 : Pi.single (v_enum 1) (1 : ℝ) = A P₁ := hv_eq 1
    have hv2 : Pi.single (v_enum 2) (1 : ℝ) = A P₂ := hv_eq 2
    rw [← (hA_spec _ hx_hull).2, hAffCombo3 A P₀ P₁ P₂ α₀ α₁ α₂ hαsum, ← hv0, ← hv1, ← hv2]

  obtain ⟨A_f, hAf_spec⟩ := hAf
  obtain ⟨v_plus, hInj_vplus, hImg_vplus, hvplus_combo⟩ :=
    hExtractEnum B₀ B₁ B₂ f_plus A_f (g_skel_inv ∘ torus3Proj) hf_plus_bdry hf_plus_img hAf_spec

  obtain ⟨A_m₃, hAm3_spec⟩ := hAm3
  obtain ⟨v_minus, hInj_vminus, hImg_vminus, hvminus_combo⟩ :=
    hExtractEnum (wtInnerTetVert 0) (wtInnerTetVert 1) (wtInnerTetVert 2)
      f_minus A_m₃ (zhStdTetEmbed W₁₁.n t₀) hf_minus_bdry hf_minus_img hAm3_spec

  have hDisj_fpm : Disjoint f_plus f_minus := by
    rw [Finset.disjoint_left]
    intro v hv_p hv_m
    exact Set.disjoint_left.mp hDisj_S3Bin3
      (hf_plus_sub (hPiSingleMem hv_p)) (hf_minus_sub (hPiSingleMem hv_m))

  
  have hComp_Simp : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    let box_n : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)
    have hComp_box : IsCompact box_n := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed_simp : IsClosed (zhSimplexCarrier n s) := by
      have hEq : zhSimplexCarrier n s =
          (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
          {w : Fin n → ℝ | ∑ i : Fin n, w i = 1} ∩
          (⋂ i : Fin n, {w : Fin n → ℝ | i ∉ s → w i = 0}) := by
        ext w; simp [zhSimplexCarrier, and_assoc]
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)).inter
        (isClosed_iInter fun i => ?_)
      by_cases his : i ∈ s
      · have hEq_i : {w : Fin n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [his]
        rw [hEq_i]; exact isClosed_univ
      · have hEq_i : {w : Fin n → ℝ | i ∉ s → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
          ext w; simp [his]
        rw [hEq_i]; exact isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hComp_box hClosed_simp ?_
    intro w hw i _
    exact ⟨hw.1 i, le_trans (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i))
      (le_of_eq hw.2.1)⟩

  have hComp_M3 : IsCompact M₃.carrier := by
    have hEq : M₃.carrier = ⋃ t ∈ M₃.tets.toFinset, zhSimplexCarrier M₃.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact M₃.tets.toFinset.isCompact_biUnion (fun t _ => hComp_Simp M₃.n (zhTetFinset t))

  have hComp_stdTet : IsCompact stdTetSet3 := by
    have hClosed_tet : IsClosed stdTetSet3 := by
      have hEq : stdTetSet3 =
          {u : R3 | 0 ≤ u 0} ∩ {u : R3 | 0 ≤ u 1} ∩ {u : R3 | 0 ≤ u 2} ∩
          {u : R3 | u 0 + u 1 + u 2 ≤ 1} := by
        ext u; simp [stdTetSet3, and_assoc]
      rw [hEq]
      exact (((isClosed_le continuous_const (hCont_coord 0)).inter
        (isClosed_le continuous_const (hCont_coord 1))).inter
        (isClosed_le continuous_const (hCont_coord 2))).inter
        (isClosed_le (((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2)) continuous_const)
    refine IsCompact.of_isClosed_subset (hCompactCube 1) hClosed_tet ?_
    intro u ⟨h0, h1, h2, hsum⟩ i
    fin_cases i
    · change |u 0| ≤ 1; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · change |u 1| ≤ 1; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · change |u 2| ≤ 1; rw [abs_le]; exact ⟨by linarith, by linarith⟩

  have hComp_Uin : IsCompact (wtClosedHomTet (1 / 4)) := by
    have hEq : wtClosedHomTet (1 / 4) =
        (fun v : R3 => (1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • v) '' stdTetSet3 := by
      ext u; simp [wtClosedHomTet, eq_comm]
    rw [hEq]
    exact hComp_stdTet.image (continuous_const.add (continuous_id.const_smul (1 / 4 : ℝ)))

  have hCont_tetEmbed : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
    unfold zhStdTetEmbed zhTetBaryComb
    refine (((continuous_const.sub (hCont_coord 0) |>.sub (hCont_coord 1) |>.sub (hCont_coord 2)).smul
      continuous_const).add ((hCont_coord 0).smul continuous_const) |>.add
      ((hCont_coord 1).smul continuous_const) |>.add ((hCont_coord 2).smul continuous_const))

  have hComp_B3 : IsCompact B₃ :=
    (hComp_M3.image ι₃_m.continuous_of_finiteDimensional).union (hComp_Uin.image hCont_tetEmbed)

  
  
  
  obtain ⟨H_col, H_col_inv, hCont_Hcol, hCont_Hcol_inv, hMaps_Hcol, hMaps_Hcol_inv,
      hLeft_Hcol, hRight_Hcol, hBdryFix_Hcol, hBdryIff_Hcol⟩ :=
    zh_comb_man3_external_collar_absorption M₃ hMan_M3

  obtain ⟨b_flip, Φ_wide, hCont_Φwide, hInj_Φwide, hMaps_Φwide, hBdry_Φwide,
      hΦwide_0, hΦwide_1, hOpen_Φwide⟩ :=
    zh_comb_man3_wide_prism_tube_between_bdry_faces M₃ f_plus f_minus v_plus v_minus
      hMan_M3 hPreconn_M3 hf_plus_bdry hf_minus_bdry hDisj_fpm
      hInj_vplus hInj_vminus hImg_vplus hImg_vminus

  obtain ⟨Φ_tube, Q_cap_W, S_cap, e_W,
      hCont_Φtube, hInj_Φtube, hMaps_Φtube, hBdry_Φtube, hΦtube_0, hΦtube_1,
      hQcap_def, hComp_Qcap, hQcap_sub_B3, hScap_sub_Qcap, hOpen_Qint_W,
      hCont_eW, hInj_eW, hMaps_eW, hOpen_ebic_W, hImg_eW_S1, hImg_eW_Cin,
      heW_Cout_sep, hNe_Qint, heW_bdry_cube, heW_bdry_prism, heW_bdry_Δ⟩ :=
    surgered_shell_corner_rounded_bicollar W₁₁ M₃ t₀ ι₃_m X_skel S_bdry₃ B_in₃
      g_skel g_skel_inv f_plus f_minus v_plus v_minus B₀ B₁ B₂ P_prism R_star
      Ψ_in Ψ_in_inv Ψ_prism Ψ_prism_inv Ψ_star Ψ_star_inv H_col H_col_inv b_flip Φ_wide
      hMan_W ht₀ hMan_M3 hInj_ι3 hComp_Xskel hDisj_Xskel hDisj_M3 hUnion_W
      hClosed_S3 hClosed_Bin3 hDisj_S3Bin3 hBdry_M3 hImg_Bin3 hInter_XB3
      hCont_gskel hCont_gskel_inv hMaps_gskel hMaps_gskel_inv hLeft_gskel hRight_gskel hImg_S3
      hf_plus_bdry hf_plus_sub hNonColl_B hInj_vplus hImg_vplus hvplus_combo
      hf_minus_bdry hf_minus_sub hInj_vminus hImg_vminus hvminus_combo
      hClosed_Δtop hClosed_Pprism hClosed_Rstar hΔtop_sub18 hUnion_cube18
      hInter_ΔP hInter_Pbdry hInter_Rbdry hInter_ΔR hInter_PR
      hCont_Ψin hCont_Ψin_inv hMaps_Ψin hMaps_Ψin_inv hLeft_Ψin hRight_Ψin hImg_Ψin_bdry
      hCont_Ψprism hCont_Ψprism_inv hMaps_Ψprism hMaps_Ψprism_inv hLeft_Ψprism hRight_Ψprism
      hΨprism_0 hΨprism_1
      hCont_Ψstar hCont_Ψstar_inv hMaps_Ψstar hMaps_Ψstar_inv hLeft_Ψstar hRight_Ψstar
      hImg_Ψstar_bdry
      hCont_Hcol hCont_Hcol_inv hMaps_Hcol hMaps_Hcol_inv hLeft_Hcol hRight_Hcol
      hBdryFix_Hcol hBdryIff_Hcol
      hCont_Φwide hInj_Φwide hMaps_Φwide hBdry_Φwide hΦwide_0 hΦwide_1 hOpen_Φwide

  
  
  
  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hCont_q1 : Continuous q1 := continuous_quot_mk
  have hc1 : IsCoveringMap q1 := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hCont_proj : Continuous torus3Proj :=
    (hCont_q1.comp (hCont_coord 0)).prodMk
      ((hCont_q1.comp (hCont_coord 1)).prodMk (hCont_q1.comp (hCont_coord 2)))
  have hq1_eq_zero_iff : ∀ a : ℝ, q1 a = 0 ↔ ∃ k : ℤ, (k : ℝ) = a := by
    intro a; rw [AddCircle.coe_eq_zero_iff (1 : ℝ)]; simp
  have hq1_int : ∀ k : ℤ, q1 (k : ℝ) = 0 := fun k => (hq1_eq_zero_iff (k : ℝ)).mpr ⟨k, rfl⟩
  let projTorus : Fin 3 → Torus3 → AddCircle (1 : ℝ) := fun i p =>
    if i.val = 0 then p.1 else if i.val = 1 then p.2.1 else p.2.2
  have hCont_projTorus : ∀ i : Fin 3, Continuous (projTorus i) := by
    intro i; fin_cases i <;> dsimp [projTorus]
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  have hTorus3_ext : ∀ p₁ p₂ : Torus3,
      (∀ i : Fin 3, projTorus i p₁ = projTorus i p₂) → p₁ = p₂ := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

  have hProj_eq_iff_int : ∀ x y : R3,
      torus3Proj x = torus3Proj y ↔ ∀ i : Fin 3, ∃ k : ℤ, (k : ℝ) = x i - y i := by
    intro x y
    constructor
    · intro hEq i
      have hi : q1 (x i) = q1 (y i) := by
        have h := congrArg (projTorus i) hEq
        fin_cases i <;> exact h
      have hsub : q1 (x i - y i) = 0 := by
        change QuotientAddGroup.mk (x i - y i) = (0 : AddCircle (1 : ℝ))
        rw [QuotientAddGroup.mk_sub]
        exact sub_eq_zero.mpr hi
      exact (hq1_eq_zero_iff (x i - y i)).mp hsub
    · intro hInt
      refine hTorus3_ext _ _ (fun i => ?_)
      obtain ⟨k, hk⟩ := hInt i
      have hsub : q1 (x i - y i) = 0 := by rw [← hk]; exact hq1_int k
      have hmk : q1 (x i) - q1 (y i) = 0 := by
        simpa only [q1, QuotientAddGroup.mk_sub] using hsub
      have hi := sub_eq_zero.mp hmk
      fin_cases i <;> exact hi

  have hInj_proj_532 : Set.InjOn torus3Proj (closedCube3 (5 / 32)) := by
    intro x hx y hy hEq
    ext i
    obtain ⟨k, hk⟩ := (hProj_eq_iff_int x y).mp hEq i
    have hxi := abs_le.mp (hx i)
    have hyi := abs_le.mp (hy i)
    have hk_lt1 : |(k : ℝ)| < 1 := by
      rw [hk, abs_lt]; constructor <;> linarith
    rcases abs_lt.mp hk_lt1 with ⟨h1, h2⟩
    have h1z : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2z : k < (1 : ℤ) := by exact_mod_cast h2
    have hk0 : k = 0 := by omega
    rw [hk0] at hk
    push_cast at hk
    linarith

  let C_out_cube : Set R3 := closedCube3 (5 / 32) \ openCube3 (1 / 8)
  let C_out : Set (Fin W₁₁.n → ℝ) := (g_skel_inv ∘ torus3Proj) '' C_out_cube
  let O_dom : Set (Fin W₁₁.n → ℝ) :=
    B₃ ∪ (g_skel_inv ∘ torus3Proj) '' (openCube3 (5 / 32) \ openCube3 (1 / 8))

  have hComp_Cout_cube : IsCompact C_out_cube :=
    (hCompactCube (5 / 32)).diff (hOpenCube (1 / 8))

  have hCout_proj_Pext : ∀ x ∈ C_out_cube, torus3Proj x ∈ P_ext := by
    rintro x ⟨hx_cl, hx_nopen⟩
    refine ⟨Set.mem_univ _, ?_⟩
    rintro ⟨y, hy_open, hy_eq⟩
    have hy_532 : y ∈ closedCube3 (5 / 32) := fun i => le_of_lt (lt_trans (hy_open i) (by norm_num))
    have hxy : y = x := hInj_proj_532 hy_532 hx_cl hy_eq
    exact hx_nopen (hxy ▸ hy_open)

  let supNorm3 : R3 → ℝ := fun x => max (|x 0|) (max (|x 1|) (|x 2|))
  have hCont_sup : Continuous supNorm3 :=
    (hCont_coord 0).abs.max ((hCont_coord 1).abs.max (hCont_coord 2).abs)
  have hCoord_le_sup : ∀ (x : R3) (i : Fin 3), |x i| ≤ supNorm3 x := by
    intro x i; fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hSup_smul : ∀ (c : ℝ) (x : R3), 0 ≤ c → supNorm3 (c • x) = c * supNorm3 x := by
    intro c x hc
    change max (|c * x 0|) (max (|c * x 1|) (|c * x 2|)) = c * max (|x 0|) (max (|x 1|) (|x 2|))
    simp only [abs_mul, abs_of_nonneg hc, ← mul_max_of_nonneg _ _ hc]
  have hOpenCube_iff_sup : ∀ (r : ℝ) (x : R3), x ∈ openCube3 r ↔ supNorm3 x < r := by
    intro r x
    exact ⟨fun hx => max_lt (hx 0) (max_lt (hx 1) (hx 2)),
      fun hx i => lt_of_le_of_lt (hCoord_le_sup x i) hx⟩
  have hClosedCube_iff_sup : ∀ (r : ℝ) (x : R3), x ∈ closedCube3 r ↔ supNorm3 x ≤ r := by
    intro r x
    exact ⟨fun hx => max_le (hx 0) (max_le (hx 1) (hx 2)),
      fun hx i => le_trans (hCoord_le_sup x i) hx⟩

  have hSup_Cout_bounds : ∀ x ∈ C_out_cube, 1 / 8 ≤ supNorm3 x ∧ supNorm3 x ≤ 5 / 32 := by
    rintro x ⟨hx_cl, hx_nop⟩
    exact ⟨not_lt.mp ((hOpenCube_iff_sup (1 / 8) x).not.mp hx_nop),
      (hClosedCube_iff_sup (5 / 32) x).mp hx_cl⟩

  let ρ_out : ↑unitInterval × ↥C_out_cube → R3 :=
    fun tx => ((1 - (tx.1 : ℝ)) / (8 * supNorm3 tx.2.1) + (tx.1 : ℝ)) • tx.2.1
  have hCont_ρout : Continuous ρ_out := by
    have hDen_ne : ∀ tx : ↑unitInterval × ↥C_out_cube, 8 * supNorm3 tx.2.1 ≠ 0 := by
      intro tx; have hb := (hSup_Cout_bounds tx.2.1 tx.2.2).1; linarith
    refine ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
      (continuous_const.mul (hCont_sup.comp (continuous_subtype_val.comp continuous_snd)))
      hDen_ne).add (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd))

  have hρout_sup : ∀ (t : unitInterval) (x : ↥C_out_cube),
      supNorm3 (ρ_out (t, x)) = (1 - (t : ℝ)) * (1 / 8) + (t : ℝ) * supNorm3 x.1 := by
    intro t x
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hb := hSup_Cout_bounds x.1 x.2
    have hsup_pos : 0 < supNorm3 x.1 := by linarith
    have hsup_ne : supNorm3 x.1 ≠ 0 := ne_of_gt hsup_pos
    have hc_nn : 0 ≤ (1 - (t : ℝ)) / (8 * supNorm3 x.1) + (t : ℝ) :=
      add_nonneg (div_nonneg (by linarith) (by linarith)) ht0
    dsimp only [ρ_out]
    rw [hSup_smul _ _ hc_nn]
    field_simp [hsup_ne]

  have hρout_mem : ∀ tx : ↑unitInterval × ↥C_out_cube, ρ_out tx ∈ C_out_cube := by
    rintro ⟨t, x⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hb := hSup_Cout_bounds x.1 x.2
    have hs := hρout_sup t x
    refine ⟨(hClosedCube_iff_sup (5 / 32) _).mpr (by nlinarith), ?_⟩
    rw [hOpenCube_iff_sup, not_lt]
    nlinarith

  let w_hom : ↑unitInterval × ↥C_out_cube → (Fin W₁₁.n → ℝ) :=
    fun tx => g_skel_inv (torus3Proj (ρ_out tx))
  have hCont_whom : Continuous w_hom :=
    hCont_gskel_inv.comp_continuous (hCont_proj.comp hCont_ρout)
      (fun tx => hCout_proj_Pext (ρ_out tx) (hρout_mem tx))
  have hwhom_W : ∀ tx, w_hom tx ∈ W₁₁.carrier := by
    intro tx
    have hx_X : w_hom tx ∈ X_skel :=
      hMaps_gskel_inv (hCout_proj_Pext (ρ_out tx) (hρout_mem tx))
    rw [← hUnion_W]; exact Or.inl hx_X
  have hBdry18_in_B3 : ∀ y ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8),
      g_skel_inv (torus3Proj y) ∈ X_skel ∩ B₃ := by
    intro y hy
    have hproj_mem : torus3Proj y ∈ g_skel '' (ι₃_m '' S_bdry₃) := by
      rw [hImg_S3]; exact Set.mem_image_of_mem _ hy
    obtain ⟨w, hw_S3, hgw⟩ := hproj_mem
    have hw_XB : w ∈ X_skel ∩ B₃ := by rwa [hInter_XB3]
    rw [← hgw, hLeft_gskel w hw_XB.1]
    exact hw_XB
  have hwhom0_B3 : ∀ x : ↥C_out_cube, w_hom (0, x) ∈ B₃ := by
    intro x
    have hs0 : supNorm3 (ρ_out (0, x)) = 1 / 8 := by
      have h := hρout_sup 0 x
      simpa using h
    have hρ0_bdry : ρ_out (0, x) ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) := by
      refine ⟨(hClosedCube_iff_sup (1 / 8) _).mpr (le_of_eq hs0), ?_⟩
      rw [hOpenCube_iff_sup, hs0]; norm_num
    exact (hBdry18_in_B3 (ρ_out (0, x)) hρ0_bdry).2

  have hCoordLift_Cout : ∀ i : Fin 3, ∃ f_i : ↥C_out_cube → ℝ,
      Continuous f_i ∧
      (∀ x : ↥C_out_cube, q1 (f_i x) = projTorus i (Φ₁₁' (g_skel_inv (torus3Proj x.1)))) ∧
      (∀ x : ↥C_out_cube, x.1 ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) →
        f_i x = (Φ_til_B3 (g_skel_inv (torus3Proj x.1))) i) := by
    intro i
    let f_init : C(↥C_out_cube, ℝ) :=
      ⟨fun x => (Φ_til_B3 (w_hom (0, x))) i,
       (hCont_coord i).comp (hCont_Φtil.comp_continuous
         (hCont_whom.comp (continuous_const.prodMk continuous_id)) hwhom0_B3)⟩
    let H_i : C(↑unitInterval × ↥C_out_cube, AddCircle (1 : ℝ)) :=
      ⟨fun tx => projTorus i (Φ₁₁' (w_hom tx)),
       (hCont_projTorus i).comp (hCont_Φ11'.comp_continuous hCont_whom hwhom_W)⟩
    have hH0 : ∀ x : ↥C_out_cube, H_i (0, x) = q1 (f_init x) := by
      intro x
      change projTorus i (Φ₁₁' (w_hom (0, x))) = q1 ((Φ_til_B3 (w_hom (0, x))) i)
      rw [← hProj_Φtil (w_hom (0, x)) (hwhom0_B3 x)]
      fin_cases i <;> rfl
    let H_lift := hc1.liftHomotopy H_i f_init hH0
    let f_i : ↥C_out_cube → ℝ := fun x => H_lift ((1 : unitInterval), x)
    have hCont_fi : Continuous f_i :=
      H_lift.continuous.comp (continuous_const.prodMk continuous_id)
    have hLifts_all : ∀ (t : unitInterval) (x : ↥C_out_cube),
        q1 (H_lift (t, x)) = H_i (t, x) :=
      fun t x => congrFun (hc1.liftHomotopy_lifts H_i f_init hH0) (t, x)
    have hρ1 : ∀ x : ↥C_out_cube, ρ_out (1, x) = x.1 := by
      intro x; dsimp [ρ_out]; simp
    refine ⟨f_i, hCont_fi, ?_, ?_⟩
    · intro x
      have h1 := hLifts_all 1 x
      dsimp [f_i, H_i, w_hom] at h1 ⊢
      rwa [hρ1 x] at h1
    · intro x hx_bdry
      have hsup_x : supNorm3 x.1 = 1 / 8 :=
        le_antisymm ((hClosedCube_iff_sup (1 / 8) x.1).mp hx_bdry.1)
          (not_lt.mp ((hOpenCube_iff_sup (1 / 8) x.1).not.mp hx_bdry.2))
      have hρ_const : ∀ t : unitInterval, ρ_out (t, x) = x.1 := by
        intro t
        dsimp [ρ_out]
        rw [hsup_x]
        have hsc : (1 - (t : ℝ)) / (8 * (1 / 8 : ℝ)) + (t : ℝ) = 1 := by ring
        rw [hsc, one_smul]
      let γ₁ : unitInterval → ℝ := fun t => H_lift (t, x)
      let γ₂ : unitInterval → ℝ := fun _ => f_init x
      have hCγ₁ : Continuous γ₁ := H_lift.continuous.comp (continuous_id.prodMk continuous_const)
      have hcomp_γ : q1 ∘ γ₁ = q1 ∘ γ₂ := by
        funext t
        dsimp [γ₁, γ₂]
        rw [hLifts_all t x, ← hH0 x]
        change projTorus i (Φ₁₁' (g_skel_inv (torus3Proj (ρ_out (t, x))))) =
          projTorus i (Φ₁₁' (g_skel_inv (torus3Proj (ρ_out (0, x)))))
        rw [hρ_const t, hρ_const 0]
      have hγ0 : γ₁ 0 = γ₂ 0 := hc1.liftHomotopy_zero H_i f_init hH0 x
      have heq1 := congrFun (hc1.eq_of_comp_eq hCγ₁ continuous_const hcomp_γ 0 hγ0) 1
      dsimp [γ₁, γ₂, f_i, f_init, w_hom] at heq1 ⊢
      rwa [hρ_const 0] at heq1

  obtain ⟨f_c0, hCf_c0, hf_c0_proj, hf_c0_bdry⟩ := hCoordLift_Cout 0
  obtain ⟨f_c1, hCf_c1, hf_c1_proj, hf_c1_bdry⟩ := hCoordLift_Cout 1
  obtain ⟨f_c2, hCf_c2, hf_c2_proj, hf_c2_bdry⟩ := hCoordLift_Cout 2
  let F_cube : ↥C_out_cube → R3 := fun x => BraidClosure.mkR3 (f_c0 x) (f_c1 x) (f_c2 x)
  have hCont_Fcube : Continuous F_cube := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> [exact hCf_c0; exact hCf_c1; exact hCf_c2]

  have hContOn_gproj_Cout : ContinuousOn (g_skel_inv ∘ torus3Proj) C_out_cube :=
    hCont_gskel_inv.comp hCont_proj.continuousOn hCout_proj_Pext
  have hInjOn_gproj_Cout : Set.InjOn (g_skel_inv ∘ torus3Proj) C_out_cube := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hp_eq : torus3Proj x₁ = torus3Proj x₂ := by
      calc torus3Proj x₁ = g_skel (g_skel_inv (torus3Proj x₁)) :=
            (hRight_gskel _ (hCout_proj_Pext x₁ hx₁)).symm
        _ = g_skel (g_skel_inv (torus3Proj x₂)) := by rw [Function.comp_apply, Function.comp_apply] at hEq; rw [hEq]
        _ = torus3Proj x₂ := hRight_gskel _ (hCout_proj_Pext x₂ hx₂)
    exact hInj_proj_532 hx₁.1 hx₂.1 hp_eq

  obtain ⟨ψ_cout, hCont_ψcout, hMaps_ψcout, hLeft_ψcout, hRight_ψcout⟩ :=
    hCompactBijInv hComp_Cout_cube hContOn_gproj_Cout
      (Set.mapsTo_image _ _) hInjOn_gproj_Cout (Set.surjOn_image _ _)

  have hComp_Cout : IsCompact C_out :=
    hComp_Cout_cube.image_of_continuousOn hContOn_gproj_Cout
  have hComp_B3_Cout : IsCompact (B₃ ∪ C_out) := hComp_B3.union hComp_Cout
  have hCout_sub_Xskel : C_out ⊆ X_skel := by
    rintro w ⟨x, hx, rfl⟩
    exact hMaps_gskel_inv (hCout_proj_Pext x hx)
  have hB3_Cout_sub_W : B₃ ∪ C_out ⊆ W₁₁.carrier := by
    rintro w (hwB | hwC)
    · rw [← hUnion_W]; exact Or.inr hwB
    · rw [← hUnion_W]; exact Or.inl (hCout_sub_Xskel hwC)

  let F_cout : (Fin W₁₁.n → ℝ) → R3 := fun w =>
    if hw : w ∈ C_out then F_cube ⟨ψ_cout w, hMaps_ψcout hw⟩ else 0
  have hContOn_Fcout : ContinuousOn F_cout C_out := by
    have hCont_sub : Continuous (fun w : ↥C_out => F_cube ⟨ψ_cout w.1, hMaps_ψcout w.2⟩) :=
      hCont_Fcube.comp ((continuousOn_iff_continuous_domRestrict.mp hCont_ψcout).subtype_mk _)
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : C_out.domRestrict F_cout = fun w : ↥C_out => F_cube ⟨ψ_cout w.1, hMaps_ψcout w.2⟩ := by
      funext ⟨w, hw⟩; simp [F_cout, hw]
    rwa [hEq]

  let Φ_til_ext : (Fin W₁₁.n → ℝ) → R3 := fun w =>
    if w ∈ B₃ then Φ_til_B3 w else F_cout w

  have hAgree_B3_Cout : ∀ w ∈ B₃ ∩ C_out, Φ_til_B3 w = F_cout w := by
    rintro w ⟨hwB, hwC⟩
    have hwX : w ∈ X_skel := hCout_sub_Xskel hwC
    have hw_S3 : w ∈ ι₃_m '' S_bdry₃ := by rw [← hInter_XB3]; exact ⟨hwX, hwB⟩
    let x := ψ_cout w
    have hx_mem : x ∈ C_out_cube := hMaps_ψcout hwC
    have hgx : g_skel_inv (torus3Proj x) = w := hRight_ψcout w hwC
    have hproj_x : torus3Proj x = g_skel w := by
      rw [← hgx, hRight_gskel _ (hCout_proj_Pext x hx_mem)]
    have hgw_bdry : g_skel w ∈ torus3Proj '' (closedCube3 (1 / 8) \ openCube3 (1 / 8)) := by
      rw [← hImg_S3]; exact Set.mem_image_of_mem _ hw_S3
    obtain ⟨y, hy_bdry, hy_eq⟩ := hgw_bdry
    have hy_532 : y ∈ closedCube3 (5 / 32) :=
      fun i => le_trans (hy_bdry.1 i) (by norm_num)
    have hxy : y = x := hInj_proj_532 hy_532 hx_mem.1 (hy_eq.trans hproj_x.symm)
    have hx_bdry : x ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) := hxy ▸ hy_bdry
    simp only [F_cout, hwC, ↓reduceDIte]
    ext i
    fin_cases i
    · change (Φ_til_B3 w) 0 = f_c0 ⟨x, hx_mem⟩
      rw [hf_c0_bdry ⟨x, hx_mem⟩ hx_bdry, hgx]
    · change (Φ_til_B3 w) 1 = f_c1 ⟨x, hx_mem⟩
      rw [hf_c1_bdry ⟨x, hx_mem⟩ hx_bdry, hgx]
    · change (Φ_til_B3 w) 2 = f_c2 ⟨x, hx_mem⟩
      rw [hf_c2_bdry ⟨x, hx_mem⟩ hx_bdry, hgx]

  have hEqOn_Φext_B3 : Set.EqOn Φ_til_ext Φ_til_B3 B₃ := fun w hw => if_pos hw
  have hEqOn_Φext_Cout : Set.EqOn Φ_til_ext F_cout C_out := by
    intro w hw
    dsimp only [Φ_til_ext]
    by_cases hwB : w ∈ B₃
    · rw [if_pos hwB]; exact hAgree_B3_Cout w ⟨hwB, hw⟩
    · exact if_neg hwB

  have hCont_Φext : ContinuousOn Φ_til_ext (B₃ ∪ C_out) :=
    (hCont_Φtil.congr hEqOn_Φext_B3).union_of_isClosed
      (hContOn_Fcout.congr hEqOn_Φext_Cout) hComp_B3.isClosed hComp_Cout.isClosed

  have hProj_Φext : ∀ w ∈ B₃ ∪ C_out, torus3Proj (Φ_til_ext w) = Φ₁₁' w := by
    rintro w (hwB | hwC)
    · rw [hEqOn_Φext_B3 hwB]; exact hProj_Φtil w hwB
    · rw [hEqOn_Φext_Cout hwC]
      simp only [F_cout, hwC, ↓reduceDIte]
      have hgx : g_skel_inv (torus3Proj (ψ_cout w)) = w := hRight_ψcout w hwC
      refine hTorus3_ext _ _ (fun i => ?_)
      fin_cases i
      · change q1 (f_c0 ⟨ψ_cout w, hMaps_ψcout hwC⟩) = projTorus 0 (Φ₁₁' w)
        exact (hf_c0_proj ⟨ψ_cout w, hMaps_ψcout hwC⟩).trans (by rw [hgx])
      · change q1 (f_c1 ⟨ψ_cout w, hMaps_ψcout hwC⟩) = projTorus 1 (Φ₁₁' w)
        exact (hf_c1_proj ⟨ψ_cout w, hMaps_ψcout hwC⟩).trans (by rw [hgx])
      · change q1 (f_c2 ⟨ψ_cout w, hMaps_ψcout hwC⟩) = projTorus 2 (Φ₁₁' w)
        exact (hf_c2_proj ⟨ψ_cout w, hMaps_ψcout hwC⟩).trans (by rw [hgx])

  have hInj_Φext : Set.InjOn Φ_til_ext (B₃ ∪ C_out) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hp : Φ₁₁' w₁ = Φ₁₁' w₂ := by
      rw [← hProj_Φext w₁ hw₁, ← hProj_Φext w₂ hw₂, hEq]
    calc w₁ = Φ₁₁'_inv (Φ₁₁' w₁) := (hLeft_Φ11' w₁ (hB3_Cout_sub_W hw₁)).symm
      _ = Φ₁₁'_inv (Φ₁₁' w₂) := by rw [hp]
      _ = w₂ := hLeft_Φ11' w₂ (hB3_Cout_sub_W hw₂)

  
  let B_til_ext : Set R3 := Φ_til_ext '' (B₃ ∪ C_out)
  have hComp_Btil_ext : IsCompact B_til_ext :=
    hComp_B3_Cout.image_of_continuousOn hCont_Φext
  let ι_lat := {k : ℤ × ℤ × ℤ // k ≠ (0, 0, 0)}
  let shiftLat : (ℤ × ℤ × ℤ) → R3 :=
    fun k => BraidClosure.mkR3 (k.1 : ℝ) (k.2.1 : ℝ) (k.2.2 : ℝ)
  let F_other : Set R3 := ⋃ k : ι_lat, (fun z => z + shiftLat k.1) '' B_til_ext

  have hClosed_Fother : IsClosed F_other := by
    obtain ⟨R_B, _, hRB_sub⟩ := hComp_Btil_ext.isBounded.subset_closedBall_lt 0 (0 : R3)
    have hNorm_B : ∀ z ∈ B_til_ext, ‖z‖ ≤ R_B := by
      intro z hz; simpa [Metric.mem_closedBall, dist_zero_right] using hRB_sub hz
    have hLF : LocallyFinite (fun k : ι_lat => (fun z => z + shiftLat k.1) '' B_til_ext) := by
      intro y₀
      refine ⟨Metric.ball y₀ 1, Metric.ball_mem_nhds y₀ zero_lt_one, ?_⟩
      let M : ℕ := Nat.ceil (‖y₀‖ + 1 + R_B)
      let boxZ : Finset (ℤ × ℤ × ℤ) :=
        (Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ
          ((Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ (Finset.Icc (-(M : ℤ)) (M : ℤ)))
      have hFinBox : ({k : ι_lat | k.1 ∈ boxZ} : Set ι_lat).Finite :=
        boxZ.finite_toSet.preimage Subtype.val_injective.injOn
      refine hFinBox.subset ?_
      rintro k ⟨y, ⟨⟨z, hzB, rfl⟩, hy_ball⟩⟩
      rw [Metric.mem_ball, dist_eq_norm] at hy_ball
      have hnorm_shift : ‖shiftLat k.1‖ ≤ ‖y₀‖ + 1 + R_B := by
        have h1 : ‖shiftLat k.1‖ = ‖(z + shiftLat k.1 - y₀) + y₀ - z‖ := by congr 1; abel
        have h2 := norm_sub_le ((z + shiftLat k.1 - y₀) + y₀) z
        have h3 := norm_add_le (z + shiftLat k.1 - y₀) y₀
        linarith [hNorm_B z hzB]
      have hBound_coord : ∀ (m : ℤ) (i : Fin 3), (m : ℝ) = shiftLat k.1 i →
          m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
        intro m i hm
        have hci := hCoord_le_norm (shiftLat k.1) i
        have hm_abs : |(m : ℝ)| ≤ (M : ℝ) := by
          rw [hm]; exact le_trans hci (le_trans hnorm_shift (Nat.le_ceil _))
        rcases abs_le.mp hm_abs with ⟨hlo, hhi⟩
        rw [Finset.mem_Icc]
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      rcases k with ⟨⟨k₀, k₁, k₂⟩, _⟩
      simp only [Set.mem_setOf_eq, boxZ, Finset.mem_product]
      exact ⟨hBound_coord k₀ 0 rfl, hBound_coord k₁ 1 rfl, hBound_coord k₂ 2 rfl⟩
    exact hLF.isClosed_iUnion (fun k =>
      (hComp_Btil_ext.image (continuous_id.add continuous_const)).isClosed)

  have hDisj_Btil_Fother : Disjoint B_til_ext F_other := by
    rw [Set.disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ hy_other
    rw [Set.mem_iUnion] at hy_other
    obtain ⟨k, _, ⟨w₂, hw₂, rfl⟩, hEq⟩ := hy_other
    have hproj_shift : torus3Proj (Φ_til_ext w₂ + shiftLat k.1) = torus3Proj (Φ_til_ext w₂) := by
      refine (hProj_eq_iff_int _ _).mpr (fun i => ?_)
      fin_cases i
      · exact ⟨k.1.1, by simp [shiftLat, BraidClosure.mkR3]⟩
      · exact ⟨k.1.2.1, by simp [shiftLat, BraidClosure.mkR3]⟩
      · exact ⟨k.1.2.2, by simp [shiftLat, BraidClosure.mkR3]⟩
    have hΦ11_eq : Φ₁₁' w₁ = Φ₁₁' w₂ := by
      rw [← hProj_Φext w₁ hw₁, ← hEq, hproj_shift, hProj_Φext w₂ hw₂]
    have hw_eq : w₁ = w₂ := by
      calc w₁ = Φ₁₁'_inv (Φ₁₁' w₁) := (hLeft_Φ11' w₁ (hB3_Cout_sub_W hw₁)).symm
        _ = Φ₁₁'_inv (Φ₁₁' w₂) := by rw [hΦ11_eq]
        _ = w₂ := hLeft_Φ11' w₂ (hB3_Cout_sub_W hw₂)
    rw [hw_eq] at hEq
    have hshift0 : shiftLat k.1 = 0 := by
      have h := congrArg (fun z => z - Φ_til_ext w₂) hEq
      simpa using h
    apply k.2
    rcases k with ⟨⟨k₀, k₁, k₂⟩, _⟩
    have h0 : (k₀ : ℝ) = 0 := by simpa [shiftLat, BraidClosure.mkR3] using congrArg (fun u : R3 => u 0) hshift0
    have h1 : (k₁ : ℝ) = 0 := by simpa [shiftLat, BraidClosure.mkR3] using congrArg (fun u : R3 => u 1) hshift0
    have h2 : (k₂ : ℝ) = 0 := by simpa [shiftLat, BraidClosure.mkR3] using congrArg (fun u : R3 => u 2) hshift0
    simp only [Prod.mk.injEq]
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩

  have hOpenTransfer : ∀ V : Set (Fin W₁₁.n → ℝ), V ⊆ B₃ ∪ C_out →
      (∃ U : Set (Fin W₁₁.n → ℝ), IsOpen U ∧ U ∩ W₁₁.carrier = V) →
      IsOpen (Φ_til_ext '' V) := by
    intro V hV_sub ⟨U, hOpen_U, hUW⟩
    have hImg_Φ11' : Φ₁₁' '' V = Φ₁₁'_inv ⁻¹' U := by
      ext p
      constructor
      · rintro ⟨w, hwV, rfl⟩
        rw [Set.mem_preimage, hLeft_Φ11' w (hB3_Cout_sub_W (hV_sub hwV))]
        rw [← hUW] at hwV; exact hwV.1
      · intro hp
        have hw_W : Φ₁₁'_inv p ∈ W₁₁.carrier := hMaps_Φ11'_inv (Set.mem_univ p)
        have hw_V : Φ₁₁'_inv p ∈ V := by rw [← hUW]; exact ⟨hp, hw_W⟩
        exact ⟨Φ₁₁'_inv p, hw_V, hRight_Φ11' p⟩
    have hEq_R3 : Φ_til_ext '' V = (torus3Proj ⁻¹' (Φ₁₁' '' V)) \ F_other := by
      ext y
      constructor
      · rintro ⟨w, hwV, rfl⟩
        refine ⟨?_, Set.disjoint_left.mp hDisj_Btil_Fother (Set.mem_image_of_mem _ (hV_sub hwV))⟩
        rw [Set.mem_preimage, hProj_Φext w (hV_sub hwV)]
        exact Set.mem_image_of_mem _ hwV
      · rintro ⟨hy_pre, hy_not_other⟩
        rcases hy_pre with ⟨w, hwV, hΦw_eq⟩
        have hproj_eq : torus3Proj y = torus3Proj (Φ_til_ext w) := by
          rw [hProj_Φext w (hV_sub hwV), hΦw_eq]
        have hint := (hProj_eq_iff_int y (Φ_til_ext w)).mp hproj_eq
        obtain ⟨k₀, hk₀⟩ := hint 0
        obtain ⟨k₁, hk₁⟩ := hint 1
        obtain ⟨k₂, hk₂⟩ := hint 2
        let k : ℤ × ℤ × ℤ := (k₀, k₁, k₂)
        have hy_shift : y = Φ_til_ext w + shiftLat k := by
          ext i; fin_cases i
          · change y 0 = Φ_til_ext w 0 + (k₀ : ℝ); linarith
          · change y 1 = Φ_til_ext w 1 + (k₁ : ℝ); linarith
          · change y 2 = Φ_til_ext w 2 + (k₂ : ℝ); linarith
        by_cases hk0 : k = (0, 0, 0)
        · have hsh0 : shiftLat (0, 0, 0) = 0 := by
            ext i; fin_cases i <;> simp [shiftLat, BraidClosure.mkR3]
          rw [hy_shift, hk0, hsh0, add_zero]
          exact Set.mem_image_of_mem _ hwV
        · exfalso
          apply hy_not_other
          rw [Set.mem_iUnion]
          exact ⟨⟨k, hk0⟩, Φ_til_ext w, Set.mem_image_of_mem _ (hV_sub hwV), hy_shift.symm⟩
    rw [hEq_R3, hImg_Φ11']
    exact ((hOpen_U.preimage hCont_Φ11'_inv).preimage hCont_proj).sdiff hClosed_Fother

  
  
  
  have hOdom_sub : O_dom ⊆ B₃ ∪ C_out := by
    rintro w (hwB | ⟨x, ⟨hx_op, hx_nop⟩, rfl⟩)
    · exact Or.inl hwB
    · exact Or.inr ⟨x, ⟨fun i => le_of_lt (hx_op i), hx_nop⟩, rfl⟩

  have hQcap_sub_ext : Q_cap_W ⊆ B₃ ∪ C_out :=
    fun w hw => Or.inl (hQcap_sub_B3 hw)
  have hScap_sub_ext : S_cap ⊆ B₃ ∪ C_out :=
    fun w hw => hQcap_sub_ext (hScap_sub_Qcap hw)
  let C_bic : Set R3 := closedCube3 (5 / 4) \ openCube3 (3 / 4)
  let O_bic : Set R3 := openCube3 (5 / 4) \ closedCube3 (3 / 4)
  let C_in : Set R3 := closedCube3 1 \ openCube3 (3 / 4)
  let C_out_b : Set R3 := closedCube3 (5 / 4) \ openCube3 1
  let S_1 : Set R3 := closedCube3 1 \ openCube3 1

  have hMaps_eW_ext : Set.MapsTo e_W C_bic (B₃ ∪ C_out) :=
    hMaps_eW.mono_right hOdom_sub

  let K_cap : Set R3 := Φ_til_ext '' Q_cap_W
  let S_cap_R3 : Set R3 := Φ_til_ext '' S_cap
  let e_R3 : R3 → R3 := Φ_til_ext ∘ e_W

  have hComp_Kcap : IsCompact K_cap :=
    hComp_Qcap.image_of_continuousOn (hCont_Φext.mono hQcap_sub_ext)
  have hCont_eR3 : ContinuousOn e_R3 C_bic :=
    hCont_Φext.comp hCont_eW hMaps_eW_ext
  have hInj_eR3 : Set.InjOn e_R3 C_bic :=
    hInj_Φext.comp hInj_eW hMaps_eW_ext
  have hOpen_Kint : IsOpen (K_cap \ S_cap_R3) := by
    have hDiffEq : K_cap \ S_cap_R3 = Φ_til_ext '' (Q_cap_W \ S_cap) := by
      have h1 := (hInj_Φext.mono hQcap_sub_ext).image_sdiff (t := S_cap)
      rw [Set.inter_eq_self_of_subset_right hScap_sub_Qcap] at h1
      exact h1.symm
    rw [hDiffEq]
    exact hOpenTransfer (Q_cap_W \ S_cap) (fun w hw => hQcap_sub_ext hw.1) hOpen_Qint_W
  have hOpen_eR3_Obic : IsOpen (e_R3 '' O_bic) := by
    rw [Set.image_comp]
    refine hOpenTransfer (e_W '' O_bic) ?_ hOpen_ebic_W
    rintro _ ⟨x, hx, rfl⟩
    exact hMaps_eW_ext ⟨fun i => le_of_lt (hx.1 i),
      fun hi => hx.2 (fun j => le_of_lt (hi j))⟩

  have hImg_eR3_S1 : e_R3 '' S_1 = S_cap_R3 := by
    rw [Set.image_comp, hImg_eW_S1]
  have hImg_eR3_Cin : e_R3 '' C_in ⊆ K_cap := by
    rw [Set.image_comp]
    exact Set.image_mono hImg_eW_Cin
  have heR3_Cout_sep : ∀ x ∈ C_out_b, e_R3 x ∈ K_cap → x ∈ S_1 := by
    intro x hx hmem
    obtain ⟨w, hwQ, hw_eq⟩ := hmem
    have hx_bic : x ∈ C_bic :=
      ⟨hx.1, fun hi => hx.2 (fun j => lt_trans (hi j) (by norm_num))⟩
    have heW_eq : e_W x = w :=
      hInj_Φext (hMaps_eW_ext hx_bic) (hQcap_sub_ext hwQ) hw_eq.symm
    exact heW_Cout_sep x hx (heW_eq ▸ hwQ)

  let U_in : Set R3 := K_cap \ e_R3 '' C_in
  let U_out : Set R3 := (K_cap ∪ e_R3 '' C_out_b)ᶜ

  have hCin_sub_bic : C_in ⊆ C_bic :=
    fun x hx => ⟨fun i => le_trans (hx.1 i) (by norm_num), hx.2⟩
  have hCout_sub_bic : C_out_b ⊆ C_bic :=
    fun x hx => ⟨hx.1, fun hi => hx.2 (fun j => lt_trans (hi j) (by norm_num))⟩
  have hS1_sub_Cin : S_1 ⊆ C_in :=
    fun x hx => ⟨hx.1, fun hi => hx.2 (fun j => lt_trans (hi j) (by norm_num))⟩
  have hS1_sub_Cout : S_1 ⊆ C_out_b :=
    fun x hx => ⟨fun i => le_trans (hx.1 i) (by norm_num), hx.2⟩

  have hComp_eCin : IsCompact (e_R3 '' C_in) :=
    ((hCompactCube 1).diff (hOpenCube (3 / 4))).image_of_continuousOn (hCont_eR3.mono hCin_sub_bic)
  have hComp_eCout : IsCompact (e_R3 '' C_out_b) :=
    ((hCompactCube (5 / 4)).diff (hOpenCube 1)).image_of_continuousOn (hCont_eR3.mono hCout_sub_bic)

  have hUin_eq_diff2 : U_in = (K_cap \ S_cap_R3) \ e_R3 '' C_in := by
    have hSub : S_cap_R3 ⊆ e_R3 '' C_in := by
      rw [← hImg_eR3_S1]; exact Set.image_mono hS1_sub_Cin
    ext y; simp only [U_in, Set.mem_diff]; tauto

  have hOpen_Uin : IsOpen U_in := by
    rw [hUin_eq_diff2]
    exact hOpen_Kint.sdiff hComp_eCin.isClosed
  have hOpen_Uout : IsOpen U_out :=
    (hComp_Kcap.isClosed.union hComp_eCout.isClosed).isOpen_compl
  have hNe_Uin : U_in.Nonempty := by
    obtain ⟨w₀, ⟨hw₀_Q, hw₀_nS⟩, hw₀_nCin⟩ := hNe_Qint
    refine ⟨Φ_til_ext w₀, ⟨Set.mem_image_of_mem _ hw₀_Q, ?_⟩⟩
    rintro ⟨x, hx_Cin, hx_eq⟩
    have heW_eq : e_W x = w₀ :=
      hInj_Φext (hMaps_eW_ext (hCin_sub_bic hx_Cin)) (hQcap_sub_ext hw₀_Q) hx_eq
    exact hw₀_nCin ⟨x, hx_Cin, heW_eq⟩
  have hNe_Uout : U_out.Nonempty := by
    obtain ⟨R_u, hRu_pos, hRu_sub⟩ :=
      (hComp_Kcap.union hComp_eCout).isBounded.subset_closedBall_lt 0 (0 : R3)
    let p_far : R3 := BraidClosure.mkR3 (R_u + 1) 0 0
    refine ⟨p_far, fun hp => ?_⟩
    have hle : dist p_far 0 ≤ R_u := hRu_sub hp
    rw [dist_zero_right] at hle
    have hc0 : |p_far 0| ≤ ‖p_far‖ := hCoord_le_norm p_far 0
    have hp0 : p_far 0 = R_u + 1 := rfl
    rw [hp0, abs_of_pos (by linarith)] at hc0
    linarith
  have hBdd_Uin : Bornology.IsBounded U_in :=
    hComp_Kcap.isBounded.subset Set.diff_subset
  have hDisj_U : Disjoint U_in U_out :=
    Set.disjoint_left.mpr (fun _ hy1 hy2 => hy2 (Or.inl hy1.1))

  have hBic_split : C_bic = C_in ∪ C_out_b := by
    ext x
    constructor
    · rintro ⟨hx54, hx34⟩
      by_cases hx1 : x ∈ openCube3 1
      · exact Or.inl ⟨fun i => le_of_lt (hx1 i), hx34⟩
      · exact Or.inr ⟨hx54, hx1⟩
    · rintro (h | h)
      · exact hCin_sub_bic h
      · exact hCout_sub_bic h

  have hCompl_ebic : (e_R3 '' C_bic)ᶜ = U_in ∪ U_out := by
    rw [hBic_split, Set.image_union]
    ext y
    simp only [Set.mem_compl_iff, Set.mem_union, U_in, U_out, Set.mem_diff]
    by_cases hyK : y ∈ K_cap
    · constructor
      · intro hnot
        exact Or.inl ⟨hyK, fun h => hnot (Or.inl h)⟩
      · rintro (⟨_, hnCin⟩ | hnOut)
        · rintro (hCin | ⟨x, hxCout, rfl⟩)
          · exact hnCin hCin
          · exact hnCin (Set.mem_image_of_mem _ (hS1_sub_Cin (heR3_Cout_sep x hxCout hyK)))
        · exact False.elim (hnOut (Or.inl hyK))
    · constructor
      · intro hnot
        exact Or.inr (fun h => h.elim hyK (fun hCout => hnot (Or.inr hCout)))
      · rintro (⟨hK, _⟩ | hnOut)
        · exact False.elim (hyK hK)
        · rintro (hCin | hCout)
          · exact hyK (hImg_eR3_Cin hCin)
          · exact hnOut (Or.inr hCout)

  have hObic_sub_bic : O_bic ⊆ C_bic :=
    fun x hx => ⟨fun i => le_of_lt (hx.1 i), fun hi => hx.2 (fun j => le_of_lt (hi j))⟩

  have hBdry_Uin : closure U_in \ U_in ⊆ e_R3 '' (closedCube3 (3 / 4) \ openCube3 (3 / 4)) := by
    rintro y ⟨hy_cl, hy_nU⟩
    have hyK : y ∈ K_cap :=
      closure_minimal Set.diff_subset hComp_Kcap.isClosed hy_cl
    have hy_Cin : y ∈ e_R3 '' C_in := by
      by_contra hn
      exact hy_nU ⟨hyK, hn⟩
    obtain ⟨x, hx_Cin, rfl⟩ := hy_Cin
    refine ⟨x, ⟨?_, hx_Cin.2⟩, rfl⟩
    by_contra hx_ncl34
    have hx_Obic : x ∈ O_bic :=
      ⟨fun i => lt_of_le_of_lt (hx_Cin.1 i) (by norm_num), hx_ncl34⟩
    obtain ⟨z, hz_Obic, hz_Uin⟩ :=
      mem_closure_iff.mp hy_cl (e_R3 '' O_bic) hOpen_eR3_Obic (Set.mem_image_of_mem _ hx_Obic)
    have hz_bic : z ∈ e_R3 '' C_bic := Set.image_mono hObic_sub_bic hz_Obic
    have hz_compl : z ∈ (e_R3 '' C_bic)ᶜ := by rw [hCompl_ebic]; exact Or.inl hz_Uin
    exact hz_compl hz_bic

  have hBdry_Uout : closure U_out \ U_out ⊆ e_R3 '' (closedCube3 (5 / 4) \ openCube3 (5 / 4)) := by
    rintro y ⟨hy_cl, hy_nU⟩
    have hy_union : y ∈ K_cap ∪ e_R3 '' C_out_b := not_not.mp hy_nU
    have hy_not_Kint : y ∉ K_cap \ S_cap_R3 := by
      intro hy_int
      obtain ⟨z, hz_int, hz_Uout⟩ := mem_closure_iff.mp hy_cl _ hOpen_Kint hy_int
      exact hz_Uout (Or.inl hz_int.1)
    have hy_Cout : y ∈ e_R3 '' C_out_b := by
      rcases hy_union with hyK | hyC
      · have hyS : y ∈ S_cap_R3 := by
          by_contra hnS; exact hy_not_Kint ⟨hyK, hnS⟩
        rw [← hImg_eR3_S1] at hyS
        exact Set.image_mono hS1_sub_Cout hyS
      · exact hyC
    obtain ⟨x, hx_Cout, rfl⟩ := hy_Cout
    refine ⟨x, ⟨hx_Cout.1, ?_⟩, rfl⟩
    intro hx_op54
    have hx_Obic : x ∈ O_bic :=
      ⟨hx_op54, fun hcl34 => hx_Cout.2 (fun i => lt_of_le_of_lt (hcl34 i) (by norm_num))⟩
    obtain ⟨z, hz_Obic, hz_Uout⟩ :=
      mem_closure_iff.mp hy_cl (e_R3 '' O_bic) hOpen_eR3_Obic (Set.mem_image_of_mem _ hx_Obic)
    have hz_bic : z ∈ e_R3 '' C_bic := Set.image_mono hObic_sub_bic hz_Obic
    have hz_compl : z ∈ (e_R3 '' C_bic)ᶜ := by rw [hCompl_ebic]; exact Or.inr hz_Uout
    exact hz_compl hz_bic

  obtain ⟨B_homeo, B_homeo_inv, hCont_Bhom, _hCont_Bhom_inv, hMaps_Bhom, _hMaps_Bhom_inv,
      hLeft_Bhom, _hRight_Bhom, hBdry_Bhom⟩ :=
    hBrown e_R3 U_in U_out hCont_eR3 hInj_eR3 hOpen_Uin hOpen_Uout
      hNe_Uin hNe_Uout hBdd_Uin hDisj_U hCompl_ebic hBdry_Uin hBdry_Uout

  have hEin_eq_Kcap : U_in ∪ e_R3 '' C_in = K_cap :=
    Set.sdiff_union_of_subset hImg_eR3_Cin
  have hMaps_Bhom_Kcap : Set.MapsTo B_homeo (closedCube3 1) K_cap := by
    rwa [hEin_eq_Kcap] at hMaps_Bhom

  obtain ⟨Φ_qcap_inv, hCont_Φqinv, hMaps_Φqinv, hLeft_Φqinv, hRight_Φqinv⟩ :=
    hCompactBijInv hComp_Qcap (hCont_Φext.mono hQcap_sub_ext)
      (Set.mapsTo_image _ _) (hInj_Φext.mono hQcap_sub_ext) (Set.surjOn_image _ _)

  let B_cap : R3 → (Fin W₁₁.n → ℝ) := Φ_qcap_inv ∘ B_homeo
  have hCont_Bcap : ContinuousOn B_cap (closedCube3 1) :=
    hCont_Φqinv.comp hCont_Bhom hMaps_Bhom_Kcap
  have hMaps_Bcap : Set.MapsTo B_cap (closedCube3 1) Q_cap_W :=
    hMaps_Φqinv.comp hMaps_Bhom_Kcap
  have hSurj_Bcap : Set.SurjOn B_cap (closedCube3 1) Q_cap_W := by
    intro w hwQ
    have hy_Ein : Φ_til_ext w ∈ U_in ∪ e_R3 '' C_in := by
      rw [hEin_eq_Kcap]; exact Set.mem_image_of_mem _ hwQ
    let x := B_homeo_inv (Φ_til_ext w)
    have hx_cube : x ∈ closedCube3 1 := _hMaps_Bhom_inv hy_Ein
    refine ⟨x, hx_cube, ?_⟩
    dsimp [B_cap]
    rw [_hRight_Bhom (Φ_til_ext w) hy_Ein, hLeft_Φqinv w hwQ]
  have hInj_Bcap : Set.InjOn B_cap (closedCube3 1) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hB_eq : B_homeo x₁ = B_homeo x₂ := by
      calc B_homeo x₁ = Φ_til_ext (Φ_qcap_inv (B_homeo x₁)) :=
            (hRight_Φqinv _ (hMaps_Bhom_Kcap hx₁)).symm
        _ = Φ_til_ext (Φ_qcap_inv (B_homeo x₂)) := by
            dsimp [B_cap] at hEq; rw [hEq]
        _ = B_homeo x₂ := hRight_Φqinv _ (hMaps_Bhom_Kcap hx₂)
    calc x₁ = B_homeo_inv (B_homeo x₁) := (hLeft_Bhom x₁ hx₁).symm
      _ = B_homeo_inv (B_homeo x₂) := by rw [hB_eq]
      _ = x₂ := hLeft_Bhom x₂ hx₂
  have hBcap_S1 : ∀ x ∈ S_1, B_cap x = e_W x := by
    intro x hx
    have heW_Q : e_W x ∈ Q_cap_W := by
      apply hScap_sub_Qcap; rw [← hImg_eW_S1]; exact Set.mem_image_of_mem _ hx
    dsimp [B_cap]
    rw [hBdry_Bhom x hx]
    exact hLeft_Φqinv (e_W x) heW_Q

  
  
  
  let wtFlip_b : R3 → R3 :=
    fun u => if b_flip then BraidClosure.mkR3 (u 1) (u 0) (u 2) else u
  have hCont_flip : Continuous wtFlip_b := by
    dsimp [wtFlip_b]
    cases b_flip
    · exact continuous_id
    · simp only [↓reduceIte]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact hCont_coord 1
      · exact hCont_coord 0
      · exact hCont_coord 2
  have hFlip_inv : ∀ u : R3, wtFlip_b (wtFlip_b u) = u := by
    intro u; dsimp [wtFlip_b]
    cases b_flip
    · rfl
    · ext i; fin_cases i <;> rfl
  have hFlip_closedTet : ∀ u : R3, u ∈ wtClosedHomTet (1 / 4) → wtFlip_b u ∈ wtClosedHomTet (1 / 4) := by
    rintro u ⟨v, ⟨hv0, hv1, hv2, hvsum⟩, rfl⟩
    dsimp [wtFlip_b]
    cases b_flip
    · exact ⟨v, ⟨hv0, hv1, hv2, hvsum⟩, rfl⟩
    · simp only [↓reduceIte]
      refine ⟨BraidClosure.mkR3 (v 1) (v 0) (v 2), ?_, ?_⟩
      · refine ⟨hv1, hv0, hv2, ?_⟩
        change v 1 + v 0 + v 2 ≤ 1; linarith
      · ext i; fin_cases i <;> simp [wtBary3, BraidClosure.mkR3]
  have hFlip_openTet : ∀ u : R3, u ∈ wtOpenHomTet (1 / 4) → wtFlip_b u ∈ wtOpenHomTet (1 / 4) := by
    rintro u ⟨v, ⟨hv0, hv1, hv2, hvsum⟩, rfl⟩
    dsimp [wtFlip_b]
    cases b_flip
    · exact ⟨v, ⟨hv0, hv1, hv2, hvsum⟩, rfl⟩
    · simp only [↓reduceIte]
      refine ⟨BraidClosure.mkR3 (v 1) (v 0) (v 2), ?_, ?_⟩
      · refine ⟨hv1, hv0, hv2, ?_⟩
        change v 1 + v 0 + v 2 < 1; linarith
      · ext i; fin_cases i <;> simp [wtBary3, BraidClosure.mkR3]

  have hInj_tetEmbed : Function.Injective (zhStdTetEmbed W₁₁.n t₀) := by
    have hcard4 : (zhTetFinset t₀).card = 4 := hMan_W.2.2.1 t₀ ht₀
    let vt : Fin 4 → Fin W₁₁.n := ![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2]
    have hImg_vt : (Finset.univ : Finset (Fin 4)).image vt = zhTetFinset t₀ := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, zhTetFinset,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨j, rfl⟩
        fin_cases j <;> simp [vt]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    have hCard_vt : ((Finset.univ : Finset (Fin 4)).image vt).card = 4 := by
      rw [hImg_vt, hcard4]
    have hInj_vt : Function.Injective vt := by
      have hCard_eq : ((Finset.univ : Finset (Fin 4)).image vt).card =
          (Finset.univ : Finset (Fin 4)).card := by simpa using hCard_vt
      have hInjOn := Finset.card_image_iff.mp hCard_eq
      exact fun j₁ j₂ h => hInjOn (Finset.mem_univ j₁) (Finset.mem_univ j₂) h
    have hEval : ∀ u : R3,
        (zhStdTetEmbed W₁₁.n t₀ u) (vt 1) = u 0 ∧
        (zhStdTetEmbed W₁₁.n t₀ u) (vt 2) = u 1 ∧
        (zhStdTetEmbed W₁₁.n t₀ u) (vt 3) = u 2 := by
      intro u
      have h01 : vt 1 ≠ vt 0 := fun h => by have := hInj_vt h; omega
      have h12 : vt 1 ≠ vt 2 := fun h => by have := hInj_vt h; omega
      have h13 : vt 1 ≠ vt 3 := fun h => by have := hInj_vt h; omega
      have h20 : vt 2 ≠ vt 0 := fun h => by have := hInj_vt h; omega
      have h23 : vt 2 ≠ vt 3 := fun h => by have := hInj_vt h; omega
      have h30 : vt 3 ≠ vt 0 := fun h => by have := hInj_vt h; omega
      let e_v : Fin 4 → (Fin W₁₁.n → ℝ) := fun j => Pi.single (vt j) (1 : ℝ)
      unfold zhStdTetEmbed zhTetBaryComb
      refine ⟨?_, ?_, ?_⟩
      · change (1 - u 0 - u 1 - u 2) * e_v 0 (vt 1) +
          u 0 * e_v 1 (vt 1) + u 1 * e_v 2 (vt 1) + u 2 * e_v 3 (vt 1) = u 0
        simp [e_v, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h13]
      · change (1 - u 0 - u 1 - u 2) * e_v 0 (vt 2) +
          u 0 * e_v 1 (vt 2) + u 1 * e_v 2 (vt 2) + u 2 * e_v 3 (vt 2) = u 1
        simp [e_v, Pi.single_eq_of_ne h20, Pi.single_eq_of_ne h12.symm, Pi.single_eq_of_ne h23]
      · change (1 - u 0 - u 1 - u 2) * e_v 0 (vt 3) +
          u 0 * e_v 1 (vt 3) + u 1 * e_v 2 (vt 3) + u 2 * e_v 3 (vt 3) = u 2
        simp [e_v, Pi.single_eq_of_ne h30, Pi.single_eq_of_ne h13.symm, Pi.single_eq_of_ne h23.symm]
    intro u₁ u₂ hEq
    ext i
    fin_cases i
    · change u₁ 0 = u₂ 0; rw [← (hEval u₁).1, ← (hEval u₂).1, hEq]
    · change u₁ 1 = u₂ 1; rw [← (hEval u₁).2.1, ← (hEval u₂).2.1, hEq]
    · change u₁ 2 = u₂ 2; rw [← (hEval u₁).2.2, ← (hEval u₂).2.2, hEq]

  let g_Δ : R3 → (Fin W₁₁.n → ℝ) := fun y => zhStdTetEmbed W₁₁.n t₀ (wtFlip_b (Ψ_in y))
  let g_prism : R3 → (Fin W₁₁.n → ℝ) := fun y => ι₃_m (Φ_tube (Ψ_prism_inv y))
  let g_star : R3 → (Fin W₁₁.n → ℝ) := fun y => B_cap (Ψ_star_inv y)
  let g_ball_inv : R3 → (Fin W₁₁.n → ℝ) := fun y =>
    if y ∈ Δ_top then g_Δ y
    else if y ∈ P_prism then g_prism y
    else g_star y

  have hAgree_ΔP : ∀ y ∈ Δ_top ∩ P_prism, g_Δ y = g_prism y := by
    intro y hy
    have hy_hull : y ∈ convexHull ℝ {M_b0, M_b1, M_b2} := by rwa [← hInter_ΔP]
    obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαsum, rfl⟩ := (hConvHull3 M_b0 M_b1 M_b2 y).mp hy_hull
    let u : R3 := BraidClosure.mkR3 α₁ α₂ 1
    have hu_mod : u ∈ D_prism_model := by
      refine ⟨hα₁, hα₂, ?_, zero_le_one, le_rfl⟩
      change α₁ + α₂ ≤ 1; linarith
    obtain ⟨hΨp_u, hΨin_u⟩ := hΨprism_1 u hu_mod rfl
    have hy_eq : Ψ_prism u = α₀ • M_b0 + α₁ • M_b1 + α₂ • M_b2 := by
      rw [hΨp_u]
      have h0 : 1 - u 0 - u 1 = α₀ := by change 1 - α₁ - α₂ = α₀; linarith
      rw [h0]; rfl
    have hpinv : Ψ_prism_inv (α₀ • M_b0 + α₁ • M_b1 + α₂ • M_b2) = u := by
      rw [← hy_eq, hLeft_Ψprism u hu_mod]
    dsimp [g_Δ, g_prism]
    rw [hpinv, hΦtube_1 u hu_mod rfl, ← hΨin_u, hy_eq]

  have hAgree_PR : ∀ y ∈ P_prism ∩ R_star, g_prism y = g_star y := by
    intro y hy
    have hy_img : y ∈ Ψ_star '' S_1 := by
      rw [hImg_Ψstar_bdry]
      exact Or.inl (Or.inr hy)
    obtain ⟨x, hx_S1, rfl⟩ := hy_img
    have hsinv : Ψ_star_inv (Ψ_star x) = x := hLeft_Ψstar x hx_S1.1
    dsimp [g_prism, g_star]
    rw [hsinv, hBcap_S1 x hx_S1, heW_bdry_prism x hx_S1 hy.1]

  have hAgree_ΔR : ∀ y ∈ Δ_top ∩ R_star, g_Δ y = g_star y := by
    intro y hy
    have hy_img : y ∈ Ψ_star '' S_1 := by
      rw [hImg_Ψstar_bdry]
      exact Or.inr hy
    obtain ⟨x, hx_S1, rfl⟩ := hy_img
    have hsinv : Ψ_star_inv (Ψ_star x) = x := hLeft_Ψstar x hx_S1.1
    dsimp [g_Δ, g_star]
    rw [hsinv, hBcap_S1 x hx_S1, heW_bdry_Δ x hx_S1 hy.1]

  have hEqOn_g_Δ : Set.EqOn g_ball_inv g_Δ Δ_top := fun y hy => if_pos hy
  have hEqOn_g_prism : Set.EqOn g_ball_inv g_prism P_prism := by
    intro y hy
    dsimp only [g_ball_inv]
    by_cases hyΔ : y ∈ Δ_top
    · rw [if_pos hyΔ]; exact hAgree_ΔP y ⟨hyΔ, hy⟩
    · rw [if_neg hyΔ, if_pos hy]
  have hEqOn_g_star : Set.EqOn g_ball_inv g_star R_star := by
    intro y hy
    dsimp only [g_ball_inv]
    by_cases hyΔ : y ∈ Δ_top
    · rw [if_pos hyΔ]; exact hAgree_ΔR y ⟨hyΔ, hy⟩
    · rw [if_neg hyΔ]
      by_cases hyP : y ∈ P_prism
      · rw [if_pos hyP]; exact hAgree_PR y ⟨hyP, hy⟩
      · exact if_neg hyP

  have hCont_gΔ : ContinuousOn g_Δ Δ_top :=
    (hCont_tetEmbed.comp hCont_flip).comp_continuousOn hCont_Ψin
  have hCont_gprism : ContinuousOn g_prism P_prism :=
    ι₃_m.continuous_of_finiteDimensional.comp_continuousOn
      (hCont_Φtube.comp hCont_Ψprism_inv hMaps_Ψprism_inv)
  have hCont_gstar : ContinuousOn g_star R_star :=
    hCont_Bcap.comp hCont_Ψstar_inv hMaps_Ψstar_inv

  have hCont_gball_inv : ContinuousOn g_ball_inv (closedCube3 (1 / 8)) := by
    rw [← hUnion_cube18]
    exact ((hCont_gΔ.congr hEqOn_g_Δ).union_of_isClosed
      (hCont_gprism.congr hEqOn_g_prism) hClosed_Δtop hClosed_Pprism).union_of_isClosed
      (hCont_gstar.congr hEqOn_g_star) (hClosed_Δtop.union hClosed_Pprism) hClosed_Rstar

  have hMaps_gball_inv : Set.MapsTo g_ball_inv (closedCube3 (1 / 8)) B₃ := by
    intro y hy
    rw [← hUnion_cube18] at hy
    rcases hy with (hyΔ | hyP) | hyR
    · rw [hEqOn_g_Δ hyΔ]
      exact Or.inr (Set.mem_image_of_mem _ (hFlip_closedTet _ (hMaps_Ψin hyΔ)))
    · rw [hEqOn_g_prism hyP]
      exact Or.inl (Set.mem_image_of_mem _ (hMaps_Φtube (hMaps_Ψprism_inv hyP)))
    · rw [hEqOn_g_star hyR]
      exact hQcap_sub_B3 (hMaps_Bcap (hMaps_Ψstar_inv hyR))

  let D_prism_open : Set R3 := {u ∈ D_prism_model | 0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 < 1}
  have hSurj_gball_inv : Set.SurjOn g_ball_inv (closedCube3 (1 / 8)) B₃ := by
    rintro w (⟨z, hzM, rfl⟩ | ⟨u, hu_tet, rfl⟩)
    · by_cases hz_open : z ∈ Φ_tube '' D_prism_open
      · obtain ⟨u, ⟨hu_mod, _⟩, rfl⟩ := hz_open
        let y := Ψ_prism u
        have hyP : y ∈ P_prism := hMaps_Ψprism hu_mod
        have hy_cube : y ∈ closedCube3 (1 / 8) := by
          rw [← hUnion_cube18]; exact Or.inl (Or.inr hyP)
        refine ⟨y, hy_cube, ?_⟩
        rw [hEqOn_g_prism hyP]
        dsimp [g_prism, y]
        rw [hLeft_Ψprism u hu_mod]
      · have hw_Q : ι₃_m z ∈ Q_cap_W := by
          rw [hQcap_def]; exact Set.mem_image_of_mem _ ⟨hzM, hz_open⟩
        obtain ⟨x, hx1, hBx⟩ := hSurj_Bcap hw_Q
        let y := Ψ_star x
        have hyR : y ∈ R_star := hMaps_Ψstar hx1
        have hy_cube : y ∈ closedCube3 (1 / 8) := by
          rw [← hUnion_cube18]; exact Or.inr hyR
        refine ⟨y, hy_cube, ?_⟩
        rw [hEqOn_g_star hyR]
        dsimp [g_star, y]
        rw [hLeft_Ψstar x hx1, hBx]
    · let u' := wtFlip_b u
      have hu'_tet : u' ∈ U_in_tet := hFlip_closedTet u hu_tet
      let y := Ψ_in_inv u'
      have hyΔ : y ∈ Δ_top := hMaps_Ψin_inv hu'_tet
      have hy_cube : y ∈ closedCube3 (1 / 8) := by
        rw [← hUnion_cube18]; exact Or.inl (Or.inl hyΔ)
      refine ⟨y, hy_cube, ?_⟩
      rw [hEqOn_g_Δ hyΔ]
      dsimp [g_Δ, y, u']
      rw [hRight_Ψin u' hu'_tet, hFlip_inv u]

  
  have hInj_gΔ : Set.InjOn g_Δ Δ_top := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have hu_eq : wtFlip_b (Ψ_in y₁) = wtFlip_b (Ψ_in y₂) := hInj_tetEmbed hEq
    have hΨ_eq : Ψ_in y₁ = Ψ_in y₂ := by
      rw [← hFlip_inv (Ψ_in y₁), ← hFlip_inv (Ψ_in y₂), hu_eq]
    calc y₁ = Ψ_in_inv (Ψ_in y₁) := (hLeft_Ψin y₁ hy₁).symm
      _ = Ψ_in_inv (Ψ_in y₂) := by rw [hΨ_eq]
      _ = y₂ := hLeft_Ψin y₂ hy₂

  have hInj_gprism : Set.InjOn g_prism P_prism := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have hΦ_eq : Φ_tube (Ψ_prism_inv y₁) = Φ_tube (Ψ_prism_inv y₂) :=
      hInj_ι3 (hMaps_Φtube (hMaps_Ψprism_inv hy₁)) (hMaps_Φtube (hMaps_Ψprism_inv hy₂)) hEq
    have hu_eq : Ψ_prism_inv y₁ = Ψ_prism_inv y₂ :=
      hInj_Φtube (hMaps_Ψprism_inv hy₁) (hMaps_Ψprism_inv hy₂) hΦ_eq
    calc y₁ = Ψ_prism (Ψ_prism_inv y₁) := (hRight_Ψprism y₁ hy₁).symm
      _ = Ψ_prism (Ψ_prism_inv y₂) := by rw [hu_eq]
      _ = y₂ := hRight_Ψprism y₂ hy₂

  have hInj_gstar : Set.InjOn g_star R_star := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have hx_eq : Ψ_star_inv y₁ = Ψ_star_inv y₂ :=
      hInj_Bcap (hMaps_Ψstar_inv hy₁) (hMaps_Ψstar_inv hy₂) hEq
    calc y₁ = Ψ_star (Ψ_star_inv y₁) := (hRight_Ψstar y₁ hy₁).symm
      _ = Ψ_star (Ψ_star_inv y₂) := by rw [hx_eq]
      _ = y₂ := hRight_Ψstar y₂ hy₂

  have hCross_ΔP : ∀ y₁ ∈ Δ_top, ∀ y₂ ∈ P_prism, g_Δ y₁ = g_prism y₂ → y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ hEq
    let u := Ψ_prism_inv y₂
    have hEq' : zhStdTetEmbed W₁₁.n t₀ (wtFlip_b (Ψ_in y₁)) = ι₃_m (Φ_tube u) := hEq
    have hu_mod : u ∈ D_prism_model := hMaps_Ψprism_inv hy₂
    have hfu_M : Φ_tube u ∈ M₃.carrier := hMaps_Φtube hu_mod
    have hfu_img : ι₃_m (Φ_tube u) ∈ ι₃_m '' M₃.carrier := Set.mem_image_of_mem _ hfu_M
    have hflip_cl : wtFlip_b (Ψ_in y₁) ∈ wtClosedHomTet (1 / 4) :=
      hFlip_closedTet _ (hMaps_Ψin hy₁)
    have hflip_bdry : wtFlip_b (Ψ_in y₁) ∈ wtBdryHomTet (1 / 4) := by
      refine ⟨hflip_cl, fun hopen => ?_⟩
      exact Set.disjoint_left.mp hDisj_M3 hfu_img (hEq' ▸ Set.mem_image_of_mem _ hopen)
    have hι_in_Bin3 : ι₃_m (Φ_tube u) ∈ ι₃_m '' B_in₃ := by
      rw [hImg_Bin3, ← hEq']
      exact Set.mem_image_of_mem _ hflip_bdry
    obtain ⟨b_m, hbm_Bin3, hbm_eq⟩ := hι_in_Bin3
    have hbm_M : b_m ∈ M₃.carrier := by
      apply hBdrySubCarr_M3; rw [hBdry_M3]; exact Or.inr hbm_Bin3
    have hfu_Bin3 : Φ_tube u ∈ B_in₃ := (hInj_ι3 hbm_M hfu_M hbm_eq) ▸ hbm_Bin3
    have hfu_bdry : Φ_tube u ∈ M₃.bdryCarrier := by rw [hBdry_M3]; exact Or.inr hfu_Bin3
    rcases (hBdry_Φtube u hu_mod).mp hfu_bdry with hu0 | hu1
    · exfalso
      let p : R3 := (1 - u 0 - u 1) • B'₀ + u 0 • B'₁ + u 1 • B'₂
      have hp_hull : p ∈ convexHull ℝ {B'₀, B'₁, B'₂} :=
        (hConvHull3 B'₀ B'₁ B'₂ p).mpr ⟨1 - u 0 - u 1, u 0, u 1,
          by linarith [hu_mod.2.2.1], hu_mod.1, hu_mod.2.1, by ring, rfl⟩
      have hp_bdry18 : p ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) := by
        rw [← hInter_Pbdry] at hp_hull; exact hp_hull.2
      have hgp_XB : g_skel_inv (torus3Proj p) ∈ X_skel ∩ B₃ := hBdry18_in_B3 p hp_bdry18
      rw [hInter_XB3] at hgp_XB
      obtain ⟨b_s, hbs_S3, hbs_eq⟩ := hgp_XB
      have hbs_M : b_s ∈ M₃.carrier := by
        apply hBdrySubCarr_M3; rw [hBdry_M3]; exact Or.inl hbs_S3
      have hι_eq : ι₃_m b_s = ι₃_m (Φ_tube u) :=
        hbs_eq.trans (hΦtube_0 u hu_mod hu0).symm
      have hfu_S3 : Φ_tube u ∈ S_bdry₃ := (hInj_ι3 hbs_M hfu_M hι_eq) ▸ hbs_S3
      exact Set.disjoint_left.mp hDisj_S3Bin3 hfu_S3 hfu_Bin3
    · have hy₂_hull : y₂ ∈ convexHull ℝ {M_b0, M_b1, M_b2} := by
        rw [← hRight_Ψprism y₂ hy₂, (hΨprism_1 u hu_mod hu1).1]
        exact (hConvHull3 M_b0 M_b1 M_b2 _).mpr ⟨1 - u 0 - u 1, u 0, u 1,
          by linarith [hu_mod.2.2.1], hu_mod.1, hu_mod.2.1, by ring, rfl⟩
      have hy₂_Δ : y₂ ∈ Δ_top := by
        rw [← hInter_ΔP] at hy₂_hull; exact hy₂_hull.1
      exact hInj_gΔ hy₁ hy₂_Δ (hEq.trans (hAgree_ΔP y₂ ⟨hy₂_Δ, hy₂⟩).symm)

  have hCross_PR : ∀ y₁ ∈ P_prism, ∀ y₂ ∈ R_star, g_prism y₁ = g_star y₂ → y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ hEq
    let u := Ψ_prism_inv y₁
    have hu_mod : u ∈ D_prism_model := hMaps_Ψprism_inv hy₁
    have hfu_M : Φ_tube u ∈ M₃.carrier := hMaps_Φtube hu_mod
    have hgs_Q : g_star y₂ ∈ Q_cap_W := hMaps_Bcap (hMaps_Ψstar_inv hy₂)
    rw [← hEq, hQcap_def] at hgs_Q
    obtain ⟨z, ⟨hzM, hz_nopen⟩, hz_eq⟩ := hgs_Q
    have hfu_eq : z = Φ_tube u := hInj_ι3 hzM hfu_M hz_eq
    have hu_nopen : u ∉ D_prism_open := fun hu_op =>
      hz_nopen (hfu_eq ▸ Set.mem_image_of_mem _ hu_op)
    have hu_wall : u 0 = 0 ∨ u 1 = 0 ∨ u 0 + u 1 = 1 := by
      by_contra hnot
      push_neg at hnot
      exact hu_nopen ⟨hu_mod, lt_of_le_of_ne hu_mod.1 (Ne.symm hnot.1),
        lt_of_le_of_ne hu_mod.2.1 (Ne.symm hnot.2.1),
        lt_of_le_of_ne hu_mod.2.2.1 hnot.2.2⟩
    have hy₁_PR : y₁ ∈ P_prism ∩ R_star := by
      rw [hInter_PR]
      exact ⟨u, hu_mod, hu_wall, (hRight_Ψprism y₁ hy₁).symm⟩
    exact hInj_gstar hy₁_PR.2 hy₂ ((hAgree_PR y₁ hy₁_PR).symm.trans hEq)

  have hCross_ΔR : ∀ y₁ ∈ Δ_top, ∀ y₂ ∈ R_star, g_Δ y₁ = g_star y₂ → y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have hgs_Q : g_star y₂ ∈ Q_cap_W := hMaps_Bcap (hMaps_Ψstar_inv hy₂)
    have hgΔ_Q : g_Δ y₁ ∈ Q_cap_W := hEq ▸ hgs_Q
    rw [hQcap_def] at hgΔ_Q
    obtain ⟨z, ⟨hzM, hz_nopen⟩, hz_eq⟩ := hgΔ_Q
    have hflip_cl : wtFlip_b (Ψ_in y₁) ∈ wtClosedHomTet (1 / 4) :=
      hFlip_closedTet _ (hMaps_Ψin hy₁)
    have hflip_bdry : wtFlip_b (Ψ_in y₁) ∈ wtBdryHomTet (1 / 4) := by
      refine ⟨hflip_cl, fun hopen => ?_⟩
      exact Set.disjoint_left.mp hDisj_M3 (Set.mem_image_of_mem _ hzM)
        (hz_eq ▸ Set.mem_image_of_mem _ hopen)
    have hΨ_bdry : Ψ_in y₁ ∈ wtBdryHomTet (1 / 4) := by
      refine ⟨hMaps_Ψin hy₁, fun hopen => hflip_bdry.2 (hFlip_openTet _ hopen)⟩
    have hy₁_bdryΔ : y₁ ∈ Δ_top \ interior Δ_top := by
      rw [← hImg_Ψin_bdry] at hΨ_bdry
      obtain ⟨y', hy'_b, hy'_eq⟩ := hΨ_bdry
      have hy_eq : y' = y₁ := by
        calc y' = Ψ_in_inv (Ψ_in y') := (hLeft_Ψin y' hy'_b.1).symm
          _ = Ψ_in_inv (Ψ_in y₁) := by rw [hy'_eq]
          _ = y₁ := hLeft_Ψin y₁ hy₁
      exact hy_eq ▸ hy'_b
    have hy₁_nrel : y₁ ∉ wtRelOpenTri3 M_b0 M_b1 M_b2 := by
      rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαsum, rfl⟩
      let u : R3 := BraidClosure.mkR3 α₁ α₂ 1
      have hu_mod : u ∈ D_prism_model := by
        refine ⟨le_of_lt hα₁, le_of_lt hα₂, ?_, zero_le_one, le_rfl⟩
        change α₁ + α₂ ≤ 1; linarith
      have hu_open : u ∈ D_prism_open := by
        refine ⟨hu_mod, hα₁, hα₂, ?_⟩
        change α₁ + α₂ < 1; linarith
      obtain ⟨hΨp_u, hΨin_u⟩ := hΨprism_1 u hu_mod rfl
      have hy_eq : Ψ_prism u = α₀ • M_b0 + α₁ • M_b1 + α₂ • M_b2 := by
        rw [hΨp_u]
        have h0 : 1 - u 0 - u 1 = α₀ := by change 1 - α₁ - α₂ = α₀; linarith
        rw [h0]; rfl
      have hgΔ_tube : ι₃_m (Φ_tube u) = g_Δ (α₀ • M_b0 + α₁ • M_b1 + α₂ • M_b2) := by
        rw [hΦtube_1 u hu_mod rfl, ← hΨin_u, hy_eq]
      have hz_tube : z = Φ_tube u :=
        hInj_ι3 hzM (hMaps_Φtube hu_mod) (hz_eq.trans hgΔ_tube.symm)
      exact hz_nopen (hz_tube ▸ Set.mem_image_of_mem _ hu_open)
    have hy₁_ΔR : y₁ ∈ Δ_top ∩ R_star := by
      rw [hInter_ΔR]; exact ⟨hy₁_bdryΔ, hy₁_nrel⟩
    exact hInj_gstar hy₁_ΔR.2 hy₂ ((hAgree_ΔR y₁ hy₁_ΔR).symm.trans hEq)

  have hInj_gball_inv : Set.InjOn g_ball_inv (closedCube3 (1 / 8)) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    rw [← hUnion_cube18] at hy₁ hy₂
    rcases hy₁ with (h1Δ | h1P) | h1R <;> rcases hy₂ with (h2Δ | h2P) | h2R
    · rw [hEqOn_g_Δ h1Δ, hEqOn_g_Δ h2Δ] at hEq; exact hInj_gΔ h1Δ h2Δ hEq
    · rw [hEqOn_g_Δ h1Δ, hEqOn_g_prism h2P] at hEq; exact hCross_ΔP y₁ h1Δ y₂ h2P hEq
    · rw [hEqOn_g_Δ h1Δ, hEqOn_g_star h2R] at hEq; exact hCross_ΔR y₁ h1Δ y₂ h2R hEq
    · rw [hEqOn_g_prism h1P, hEqOn_g_Δ h2Δ] at hEq; exact (hCross_ΔP y₂ h2Δ y₁ h1P hEq.symm).symm
    · rw [hEqOn_g_prism h1P, hEqOn_g_prism h2P] at hEq; exact hInj_gprism h1P h2P hEq
    · rw [hEqOn_g_prism h1P, hEqOn_g_star h2R] at hEq; exact hCross_PR y₁ h1P y₂ h2R hEq
    · rw [hEqOn_g_star h1R, hEqOn_g_Δ h2Δ] at hEq; exact (hCross_ΔR y₂ h2Δ y₁ h1R hEq.symm).symm
    · rw [hEqOn_g_star h1R, hEqOn_g_prism h2P] at hEq; exact (hCross_PR y₂ h2P y₁ h1R hEq.symm).symm
    · rw [hEqOn_g_star h1R, hEqOn_g_star h2R] at hEq; exact hInj_gstar h1R h2R hEq

  
  obtain ⟨g_ball, hCont_gball, hMaps_gball, hLeft_gball, hRight_gball⟩ :=
    hCompactBijInv (hCompactCube (1 / 8)) hCont_gball_inv
      hMaps_gball_inv hInj_gball_inv hSurj_gball_inv

  refine ⟨b_flip, g_ball, g_ball_inv, hCont_gball, hCont_gball_inv, hMaps_gball, hMaps_gball_inv,
    hRight_gball, hLeft_gball, ?_, ?_⟩
  · intro y hy_bdry
    have hy_nΔ : y ∉ Δ_top := fun hΔ => hy_bdry.2 (hΔtop_sub18 hΔ)
    have hy_cube : y ∈ closedCube3 (1 / 8) := hy_bdry.1
    rw [← hUnion_cube18] at hy_cube
    rcases hy_cube with (hyΔ | hyP) | hyR
    · exact False.elim (hy_nΔ hyΔ)
    · rw [hEqOn_g_prism hyP]
      have hy_hull : y ∈ convexHull ℝ {B'₀, B'₁, B'₂} := by
        rw [← hInter_Pbdry]; exact ⟨hyP, hy_bdry⟩
      obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαsum, rfl⟩ := (hConvHull3 B'₀ B'₁ B'₂ y).mp hy_hull
      let u : R3 := BraidClosure.mkR3 α₁ α₂ 0
      have hu_mod : u ∈ D_prism_model := by
        refine ⟨hα₁, hα₂, ?_, le_rfl, zero_le_one⟩
        change α₁ + α₂ ≤ 1; linarith
      have hy_eq : Ψ_prism u = α₀ • B'₀ + α₁ • B'₁ + α₂ • B'₂ := by
        rw [hΨprism_0 u hu_mod rfl]
        have h0 : 1 - u 0 - u 1 = α₀ := by change 1 - α₁ - α₂ = α₀; linarith
        rw [h0]; rfl
      have hpinv : Ψ_prism_inv (α₀ • B'₀ + α₁ • B'₁ + α₂ • B'₂) = u := by
        rw [← hy_eq, hLeft_Ψprism u hu_mod]
      dsimp [g_prism]
      rw [hpinv, hΦtube_0 u hu_mod rfl]
      have h0 : 1 - u 0 - u 1 = α₀ := by change 1 - α₁ - α₂ = α₀; linarith
      have hu0 : u 0 = α₁ := rfl
      have hu1 : u 1 = α₂ := rfl
      rw [h0, hu0, hu1]
    · rw [hEqOn_g_star hyR]
      by_cases hyP : y ∈ P_prism
      · rw [← hAgree_PR y ⟨hyP, hyR⟩]
        have hy_hull : y ∈ convexHull ℝ {B'₀, B'₁, B'₂} := by
          rw [← hInter_Pbdry]; exact ⟨hyP, hy_bdry⟩
        obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαsum, rfl⟩ := (hConvHull3 B'₀ B'₁ B'₂ y).mp hy_hull
        let u : R3 := BraidClosure.mkR3 α₁ α₂ 0
        have hu_mod : u ∈ D_prism_model := by
          refine ⟨hα₁, hα₂, ?_, le_rfl, zero_le_one⟩
          change α₁ + α₂ ≤ 1; linarith
        have hy_eq : Ψ_prism u = α₀ • B'₀ + α₁ • B'₁ + α₂ • B'₂ := by
          rw [hΨprism_0 u hu_mod rfl]
          have h0 : 1 - u 0 - u 1 = α₀ := by change 1 - α₁ - α₂ = α₀; linarith
          rw [h0]; rfl
        have hpinv : Ψ_prism_inv (α₀ • B'₀ + α₁ • B'₁ + α₂ • B'₂) = u := by
          rw [← hy_eq, hLeft_Ψprism u hu_mod]
        dsimp [g_prism]
        rw [hpinv, hΦtube_0 u hu_mod rfl]
        have h0 : 1 - u 0 - u 1 = α₀ := by change 1 - α₁ - α₂ = α₀; linarith
        have hu0 : u 0 = α₁ := rfl
        have hu1 : u 1 = α₂ := rfl
        rw [h0, hu0, hu1]
      · have hy_nrel : y ∉ wtRelOpenTri3 B'₀ B'₁ B'₂ := by
          rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαsum, rfl⟩
          have hhull : α₀ • B'₀ + α₁ • B'₁ + α₂ • B'₂ ∈ convexHull ℝ {B'₀, B'₁, B'₂} :=
            (hConvHull3 B'₀ B'₁ B'₂ _).mpr
              ⟨α₀, α₁, α₂, le_of_lt hα₀, le_of_lt hα₁, le_of_lt hα₂, hαsum, rfl⟩
          rw [← hInter_Pbdry] at hhull
          exact hyP hhull.1
        have hy_img : y ∈ Ψ_star '' S_1 := by
          rw [hImg_Ψstar_bdry]
          exact Or.inl (Or.inl ⟨hy_bdry, hy_nrel⟩)
        obtain ⟨x, hx_S1, rfl⟩ := hy_img
        dsimp [g_star]
        rw [hLeft_Ψstar x hx_S1.1, hBcap_S1 x hx_S1, heW_bdry_cube x hx_S1 hy_bdry]
  · intro y hyΔ
    exact hEqOn_g_Δ hyΔ


theorem waldhausen_torus3_straightening_and_cap : ∀ (W₁₁ : ZHCombMan3)
      (Q_buf : List (Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n))
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ψ_buf : R3 → (Fin W₁₁.n → ℝ))
      (φ_buf : (Fin W₁₁.n → ℝ) → R3)
      (A_t0 : R3 →ᵃ[ℝ] R3)
      (Φ₁₁ : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ₁₁_inv : Torus3 → (Fin W₁₁.n → ℝ)),
      let B_buf := {w : Fin W₁₁.n → ℝ | ∃ t ∈ Q_buf, w ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t)}
      let E_ext := {w : Fin W₁₁.n → ℝ | ∃ t ∈ W₁₁.tets, t ∉ Q_buf ∧ w ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t)}
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      IsPreconnected W₁₁.carrier →
      (∀ t ∈ Q_buf, t ∈ W₁₁.tets) →
      t₀ ∈ Q_buf →
      IsZHChartPAOn (closedCube3 1) ψ_buf →
      ContinuousOn φ_buf B_buf →
      Set.MapsTo ψ_buf (closedCube3 1) B_buf →
      Set.MapsTo φ_buf B_buf (closedCube3 1) →
      (∀ x ∈ closedCube3 1, φ_buf (ψ_buf x) = x) →
      (∀ w ∈ B_buf, ψ_buf (φ_buf w) = w) →
      B_buf ∩ E_ext = ψ_buf '' (closedCube3 1 \ openCube3 1) →
      Function.Injective A_t0 →
      A_t0 '' stdTetSet3 ⊆ openCube3 (1 / 2) →
      (∀ u ∈ stdTetSet3, ψ_buf (A_t0 u) = zhStdTetEmbed W₁₁.n t₀ u) →
      ContinuousOn Φ₁₁ W₁₁.carrier →
      Continuous Φ₁₁_inv →
      Set.MapsTo Φ₁₁_inv Set.univ W₁₁.carrier →
      (∀ w ∈ W₁₁.carrier, Φ₁₁_inv (Φ₁₁ w) = w) →
      (∀ p : Torus3, Φ₁₁ (Φ₁₁_inv p) = p) →
      Φ₁₁ (zhTetBaryComb W₁₁.n t₀ (fun _ => 1 / 4)) = 0 →
      BrownSchoenflies3DProp →
      ZHCombLoopDiskProp →
      ∃ (Θ Θ_inv : Torus3 → Torus3) (δ₁ : ℝ) (Λ : R3 →ᵃ[ℝ] (Fin 4 → ℝ)),
        Continuous Θ ∧
        Continuous Θ_inv ∧
        (∀ p : Torus3, Θ_inv (Θ p) = p) ∧
        (∀ q : Torus3, Θ (Θ_inv q) = q) ∧
        Θ 0 = 0 ∧
        δ₁ ∈ Set.Ioo (0 : ℝ) (1 / 16) ∧
        Λ 0 = (fun _ => 1 / 4) ∧
        (∀ z ∈ closedCube3 δ₁,
          (∀ j : Fin 4, 0 ≤ Λ z j) ∧
          (∑ j : Fin 4, Λ z j = 1) ∧
          Θ (Φ₁₁ (zhTetBaryComb W₁₁.n t₀ (Λ z))) = torus3Proj z) :=
by
  classical
  intro W₁₁ Q_buf t₀ ψ_buf φ_buf A_t0 Φ₁₁ Φ₁₁_inv B_buf E_ext
    hMan hBdryEmpty hPreconnW hQ_sub ht₀_mem
    _hPA_ψ _hCont_φ _hMaps_ψ _hMaps_φ _hLeft_buf _hRight_buf _hInter_buf
    _hInj_At0 _hAt0_sub _hAt0_eq
    hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11 hΦ11_bary
    hBrown hLoop
  have ht₀ : t₀ ∈ W₁₁.tets := hQ_sub t₀ ht₀_mem

  
  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hCont_q1 : Continuous q1 := continuous_quot_mk
  have hc1 : IsCoveringMap q1 := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_proj : Continuous torus3Proj :=
    (hCont_q1.comp (hCont_coord 0)).prodMk
      ((hCont_q1.comp (hCont_coord 1)).prodMk (hCont_q1.comp (hCont_coord 2)))
  have hProj_add : ∀ x y : R3, torus3Proj (x + y) = torus3Proj x + torus3Proj y := by
    intro x y
    change (q1 ((x + y) 0), q1 ((x + y) 1), q1 ((x + y) 2)) =
      (q1 (x 0) + q1 (y 0), q1 (x 1) + q1 (y 1), q1 (x 2) + q1 (y 2))
    simp only [PiLp.add_apply, q1, QuotientAddGroup.mk_add]
  have hq1_eq_zero_iff : ∀ a : ℝ, q1 a = 0 ↔ ∃ k : ℤ, (k : ℝ) = a := by
    intro a
    rw [AddCircle.coe_eq_zero_iff (1 : ℝ)]
    simp

  let I_open : Set ℝ := Set.Ioo (-(1 / 8 : ℝ)) (1 / 8)
  have hOpenCubeProj : torus3Proj '' openCube3 (1 / 8) =
      (q1 '' I_open) ×ˢ ((q1 '' I_open) ×ˢ (q1 '' I_open)) := by
    ext ⟨a₀, a₁, a₂⟩
    constructor
    · rintro ⟨x, hx, hEq⟩
      rcases Prod.mk.inj hEq with ⟨h0, h12⟩
      rcases Prod.mk.inj h12 with ⟨h1, h2⟩
      exact ⟨⟨x 0, abs_lt.mp (hx 0), h0⟩,
             ⟨x 1, abs_lt.mp (hx 1), h1⟩,
             ⟨x 2, abs_lt.mp (hx 2), h2⟩⟩
    · rintro ⟨⟨x₀, hx₀, rfl⟩, ⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
      refine ⟨BraidClosure.mkR3 x₀ x₁ x₂, ?_, rfl⟩
      intro i
      fin_cases i
      · exact abs_lt.mpr hx₀
      · exact abs_lt.mpr hx₁
      · exact abs_lt.mpr hx₂
  have hOpen_qI : IsOpen (q1 '' I_open) := hc1.isOpenMap I_open isOpen_Ioo
  have hOpen_proj18 : IsOpen (torus3Proj '' openCube3 (1 / 8)) := by
    rw [hOpenCubeProj]
    exact hOpen_qI.prod (hOpen_qI.prod hOpen_qI)

  let P_ext : Set Torus3 := (Set.univ : Set Torus3) \ (torus3Proj '' openCube3 (1 / 8))
  have hP_ext_compl : P_ext = (torus3Proj '' openCube3 (1 / 8))ᶜ := by
    ext q; simp [P_ext]
  have hClosed_Pext : IsClosed P_ext := by
    rw [hP_ext_compl]
    exact isClosed_compl_iff.mpr hOpen_proj18

  have hClosed_cube18 : IsClosed (closedCube3 (1 / 8)) := by
    have hEq : closedCube3 (1 / 8) = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1 / 8} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompact_cube18 : IsCompact (closedCube3 (1 / 8)) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (1 / 4)) hClosed_cube18 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      intro i; have hi := hx i; have h0 := abs_nonneg (x i); nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnn := norm_nonneg x
    nlinarith

  let C_torus : Set Torus3 := torus3Proj '' closedCube3 (1 / 8)
  have hClosed_Ctorus : IsClosed C_torus :=
    (hCompact_cube18.image hCont_proj).isClosed

  have hInj_cube18 : Set.InjOn torus3Proj (closedCube3 (1 / 8)) := by
    intro x hx y hy hEq
    rcases Prod.mk.inj hEq with ⟨h0, h12⟩
    rcases Prod.mk.inj h12 with ⟨h1, h2⟩
    have hCoordEq : ∀ i : Fin 3, q1 (x i) = q1 (y i) := by
      intro i; fin_cases i <;> assumption
    ext i
    have hSub0 : q1 (x i - y i) = 0 := by
      change QuotientAddGroup.mk (x i - y i) = (0 : AddCircle (1 : ℝ))
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]
      exact hCoordEq i
    obtain ⟨k, hk⟩ := (hq1_eq_zero_iff (x i - y i)).mp hSub0
    rcases abs_le.mp (hx i) with ⟨hxa, hxb⟩
    rcases abs_le.mp (hy i) with ⟨hya, hyb⟩
    have hk_lo : (-1 : ℝ) < (k : ℝ) := by linarith
    have hk_hi : (k : ℝ) < (1 : ℝ) := by linarith
    have hk_zlo : (-1 : ℤ) < k := by exact_mod_cast hk_lo
    have hk_zhi : k < (1 : ℤ) := by exact_mod_cast hk_hi
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero] at hk
    linarith

  haveI : CompactSpace ↥(closedCube3 (1 / 8)) :=
    isCompact_iff_compactSpace.mp hCompact_cube18
  let e_cube : ↥(closedCube3 (1 / 8)) ≃ ↥C_torus :=
    Equiv.ofBijective
      (fun x => ⟨torus3Proj x.1, ⟨x.1, x.2, rfl⟩⟩)
      ⟨fun x₁ x₂ h => Subtype.ext (hInj_cube18 x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨_, x, hx, hxq⟩ => ⟨⟨x, hx⟩, Subtype.ext hxq⟩⟩
  have hCont_ecube : Continuous ⇑e_cube :=
    (hCont_proj.comp continuous_subtype_val).subtype_mk _
  have hCont_ecube_symm : Continuous ⇑e_cube.symm :=
    hCont_ecube.continuous_symm_of_equiv_compact_to_t2
  let s_cube : Torus3 → R3 := fun q =>
    if hq : q ∈ C_torus then (e_cube.symm ⟨q, hq⟩).1 else 0
  have hContOn_scube : ContinuousOn s_cube C_torus := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : C_torus.domRestrict s_cube = fun q : ↥C_torus => (e_cube.symm q).1 := by
      funext ⟨q, hq⟩
      change (if hq' : q ∈ C_torus then (e_cube.symm ⟨q, hq'⟩).1 else 0) = (e_cube.symm ⟨q, hq⟩).1
      exact dif_pos hq
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_ecube_symm
  have hs_cube_mem : ∀ q ∈ C_torus, s_cube q ∈ closedCube3 (1 / 8) := by
    intro q hq
    dsimp [s_cube]; rw [dif_pos hq]; exact (e_cube.symm ⟨q, hq⟩).2
  have hs_cube_right : ∀ q ∈ C_torus, torus3Proj (s_cube q) = q := by
    intro q hq
    dsimp [s_cube]; rw [dif_pos hq]
    exact Subtype.ext_iff.mp (e_cube.apply_symm_apply ⟨q, hq⟩)
  have hs_cube_left : ∀ x ∈ closedCube3 (1 / 8), s_cube (torus3Proj x) = x := by
    intro x hx
    have hq : torus3Proj x ∈ C_torus := ⟨x, hx, rfl⟩
    dsimp [s_cube]; rw [dif_pos hq]
    exact congrArg Subtype.val (e_cube.symm_apply_apply ⟨x, hx⟩)

  
  obtain ⟨M₀, ι₀, f_minus₀, φ₀, H₀,
      hMan_M0, hPre_M0, hInj_ι0, hImg_M0, hBdry_M0,
      hf_minus0_bdry, hf_minus0_sub, hf_minus0_img, hAm0, hLoopPush0,
      hCont_φ0, hCont_H0, hH0_ends, hφ0_zero⟩ :=
    punctured_simplex_shell_and_homotopy_crush W₁₁ t₀ Φ₁₁
      hMan hBdryEmpty hPreconnW ht₀ hCont_Φ11 hΦ11_bary

  obtain ⟨L_inv, L_fwd, M₁, ι₁, X₁, T_minus, T_plus, B_in₁, f_minus₁,
      g₁_slab, g₁_slab_inv, Φ_hat₁,
      hCont_Linv, hCont_Lfwd, hL_left, hL_right, hLinv_0,
      hMan_M1, hPre_M1, hInj_ι1, hComp_X1, hDisj_X1, hDisj_M1, hUnion_M1,
      hCl_Tm, hCl_Tp, hCl_Bin1, hDisj_TmTp, hDisj_TmBin, hDisj_TpBin, hBdry_M1,
      hImg_Bin1, hf_minus1_bdry, hf_minus1_sub, hf_minus1_img, hAm1, hInter_X1M1,
      hCont_g1, hCont_g1inv, hMaps_g1, hMaps_g1inv, hLeft_g1, hRight_g1,
      hImg_Tm, hImg_Tp, hPA_slab_neg, hPA_slab_pos,
      hCont_Φhat1, hΦhat1_eq, hLoopRefl1⟩ :=
    comb_torus3_first_cut_slab_box_charts W₁₁ M₀ t₀ ι₀ f_minus₀ Φ₁₁ Φ₁₁_inv φ₀ H₀
      hMan hBdryEmpty hPreconnW ht₀
      hMan_M0 hPre_M0 hInj_ι0 hImg_M0 hBdry_M0
      hf_minus0_bdry hf_minus0_sub hf_minus0_img hAm0 hLoopPush0
      hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11 hΦ11_bary
      hCont_φ0 hCont_H0 hH0_ends hφ0_zero hBrown hLoop

  let Φ₁₁' : (Fin W₁₁.n → ℝ) → Torus3 := fun w => L_inv (Φ₁₁ w)
  let Φ₁₁'_inv : Torus3 → (Fin W₁₁.n → ℝ) := fun p => Φ₁₁_inv (L_fwd p)
  have hCont_Φ11' : ContinuousOn Φ₁₁' W₁₁.carrier := hCont_Linv.comp_continuousOn hCont_Φ11
  have hCont_Φ11'inv : Continuous Φ₁₁'_inv := hCont_Φ11inv.comp hCont_Lfwd
  have hMaps_Φ11'inv : Set.MapsTo Φ₁₁'_inv Set.univ W₁₁.carrier :=
    fun p _ => hMaps_Φ11inv (Set.mem_univ (L_fwd p))
  have hLeft_Φ11' : ∀ w ∈ W₁₁.carrier, Φ₁₁'_inv (Φ₁₁' w) = w := by
    intro w hw; dsimp [Φ₁₁', Φ₁₁'_inv]; rw [hL_left, hLeft_Φ11 w hw]
  have hRight_Φ11' : ∀ p : Torus3, Φ₁₁' (Φ₁₁'_inv p) = p := by
    intro p; dsimp [Φ₁₁', Φ₁₁'_inv]; rw [hRight_Φ11, hL_right]

  obtain ⟨M₃, ι₃_m, X_skel, S_bdry₃, B_in₃, g_skel, g_skel_inv,
      f_plus, f_minus, B₀, B₁, B₂, Φ_til_B3,
      hMan_M3, hPre_M3, hInj_ι3, hComp_Xskel, hDisj_Xskel, hDisj_M3, hUnion_B3,
      hCl_Sbdry3, hCl_Bin3, hDisj_S3Bin3, hBdry_M3, hImg_Bin3, hInter_XskelB3,
      hCont_gskel, hCont_gskel_inv, hMaps_gskel, hMaps_gskel_inv,
      hLeft_gskel, hRight_gskel, hImg_Sbdry3,
      hf_plus_bdry, hf_plus_sub, hNonColl_B, hf_plus_img, hAf,
      hf_minus_bdry, hf_minus_sub, hf_minus_img, hAm3,
      hCont_Φtil, hΦtil_proj⟩ :=
    comb_slab_box_annulus_and_meridional_cuts W₁₁ M₁ t₀ ι₁ X₁ T_minus T_plus B_in₁ f_minus₁
      g₁_slab g₁_slab_inv Φ₁₁' Φ₁₁'_inv Φ_hat₁
      hMan hBdryEmpty hPreconnW ht₀
      hMan_M1 hPre_M1 hInj_ι1 hComp_X1 hDisj_X1 hDisj_M1 hUnion_M1
      hCl_Tm hCl_Tp hCl_Bin1 hDisj_TmTp hDisj_TmBin hDisj_TpBin hBdry_M1
      hImg_Bin1 hf_minus1_bdry hf_minus1_sub hf_minus1_img hAm1 hInter_X1M1
      hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
      hImg_Tm hImg_Tp hPA_slab_neg hPA_slab_pos
      hCont_Φ11' hCont_Φ11'inv hMaps_Φ11'inv hLeft_Φ11' hRight_Φ11'
      hCont_Φhat1 hΦhat1_eq hLoopRefl1 hBrown hLoop

  
  let B'₀ : R3 := (2 / 3 : ℝ) • B₀ + (1 / 6 : ℝ) • B₁ + (1 / 6 : ℝ) • B₂
  let B'₁ : R3 := (1 / 6 : ℝ) • B₀ + (2 / 3 : ℝ) • B₁ + (1 / 6 : ℝ) • B₂
  let B'₂ : R3 := (1 / 6 : ℝ) • B₀ + (1 / 6 : ℝ) • B₁ + (2 / 3 : ℝ) • B₂
  have hNonColl_B' : wtNonCollinearBase B'₀ B'₁ B'₂ := by
    obtain ⟨hB0_f, hB1_f, hB2_f, hArea⟩ := hNonColl_B
    have hCombFace : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 1 →
        a • B₀ + b • B₁ + c • B₂ ∈ wtBaseFace3 := by
      intro a b c ha hb hc habc
      rcases abs_lt.mp hB0_f.1 with ⟨h00a, h00b⟩
      rcases abs_lt.mp hB1_f.1 with ⟨h10a, h10b⟩
      rcases abs_lt.mp hB2_f.1 with ⟨h20a, h20b⟩
      rcases abs_lt.mp hB0_f.2.1 with ⟨h01a, h01b⟩
      rcases abs_lt.mp hB1_f.2.1 with ⟨h11a, h11b⟩
      rcases abs_lt.mp hB2_f.2.1 with ⟨h21a, h21b⟩
      have h20 := hB0_f.2.2; have h21 := hB1_f.2.2; have h22 := hB2_f.2.2
      refine ⟨?_, ?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact abs_lt.mpr
          ⟨by linarith [mul_lt_mul_of_pos_left h00a ha, mul_lt_mul_of_pos_left h10a hb,
                        mul_lt_mul_of_pos_left h20a hc],
           by linarith [mul_lt_mul_of_pos_left h00b ha, mul_lt_mul_of_pos_left h10b hb,
                        mul_lt_mul_of_pos_left h20b hc]⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact abs_lt.mpr
          ⟨by linarith [mul_lt_mul_of_pos_left h01a ha, mul_lt_mul_of_pos_left h11a hb,
                        mul_lt_mul_of_pos_left h21a hc],
           by linarith [mul_lt_mul_of_pos_left h01b ha, mul_lt_mul_of_pos_left h11b hb,
                        mul_lt_mul_of_pos_left h21b hc]⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [h20, h21, h22]; linarith
    refine ⟨hCombFace (2 / 3) (1 / 6) (1 / 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
            hCombFace (1 / 6) (2 / 3) (1 / 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
            hCombFace (1 / 6) (1 / 6) (2 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
            ?_⟩
    simp only [B'₀, B'₁, B'₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hDetEq :
        ((1 / 6 * B₀ 0 + 2 / 3 * B₁ 0 + 1 / 6 * B₂ 0) -
          (2 / 3 * B₀ 0 + 1 / 6 * B₁ 0 + 1 / 6 * B₂ 0)) *
        ((1 / 6 * B₀ 1 + 1 / 6 * B₁ 1 + 2 / 3 * B₂ 1) -
          (2 / 3 * B₀ 1 + 1 / 6 * B₁ 1 + 1 / 6 * B₂ 1)) -
        ((1 / 6 * B₀ 1 + 2 / 3 * B₁ 1 + 1 / 6 * B₂ 1) -
          (2 / 3 * B₀ 1 + 1 / 6 * B₁ 1 + 1 / 6 * B₂ 1)) *
        ((1 / 6 * B₀ 0 + 1 / 6 * B₁ 0 + 2 / 3 * B₂ 0) -
          (2 / 3 * B₀ 0 + 1 / 6 * B₁ 0 + 1 / 6 * B₂ 0)) =
        (1 / 4 : ℝ) * ((B₁ 0 - B₀ 0) * (B₂ 1 - B₀ 1) - (B₁ 1 - B₀ 1) * (B₂ 0 - B₀ 0)) := by ring
    rw [hDetEq]
    linarith

  obtain ⟨P_prism, R_star, Ψ_in, Ψ_in_inv, Ψ_prism, Ψ_prism_inv, Ψ_star, Ψ_star_inv, δ₁, Λ₀,
      hCl_Δtop, hCl_Pprism, hCl_Rstar, hΔtop_sub18, hUnion_cube18,
      hInter_ΔP, hInter_Pbdry, hInter_Rbdry, hInter_ΔR, hInter_PR,
      hCont_Ψin, hCont_Ψin_inv, hMaps_Ψin, hMaps_Ψin_inv, hLeft_Ψin, hRight_Ψin,
      _hΨin_cdt, hImg_Ψin_bdry,
      hCont_Ψprism, hCont_Ψprism_inv, hMaps_Ψprism, hMaps_Ψprism_inv,
      hLeft_Ψprism, hRight_Ψprism, hΨprism_0, hΨprism_1,
      hCont_Ψstar, hCont_Ψstar_inv, hMaps_Ψstar, hMaps_Ψstar_inv,
      hLeft_Ψstar, hRight_Ψstar, hImg_Ψstar_bdry,
      hδ₁_mem, hΛ₀_zero, hΛ₀_cube⟩ :=
    star_shaped_tab_partition_and_barycentric_affine_map B'₀ B'₁ B'₂ hNonColl_B'

  obtain ⟨b_flip, g_ball, g_ball_inv,
      hCont_gball, hCont_gball_inv, hMaps_gball, hMaps_gball_inv,
      hLeft_gball, hRight_gball, hg_ball_bdry, hg_ball_Δ⟩ :=
    residual_shell_prism_tube_and_double_schoenflies W₁₁ M₃ t₀ ι₃_m X_skel S_bdry₃ B_in₃
      g_skel g_skel_inv f_plus f_minus B₀ B₁ B₂ Φ₁₁' Φ₁₁'_inv Φ_til_B3
      P_prism R_star Ψ_in Ψ_in_inv Ψ_prism Ψ_prism_inv Ψ_star Ψ_star_inv
      hMan hBdryEmpty ht₀
      hMan_M3 hPre_M3 hInj_ι3 hComp_Xskel hDisj_Xskel hDisj_M3 hUnion_B3
      hCl_Sbdry3 hCl_Bin3 hDisj_S3Bin3 hBdry_M3 hImg_Bin3 hInter_XskelB3
      hCont_gskel hCont_gskel_inv hMaps_gskel hMaps_gskel_inv
      hLeft_gskel hRight_gskel hImg_Sbdry3
      hf_plus_bdry hf_plus_sub hNonColl_B hf_plus_img hAf
      hf_minus_bdry hf_minus_sub hf_minus_img hAm3
      hCont_Φ11' hCont_Φ11'inv hMaps_Φ11'inv hLeft_Φ11' hRight_Φ11'
      hCont_Φtil hΦtil_proj
      hCl_Δtop hCl_Pprism hCl_Rstar hΔtop_sub18 hUnion_cube18
      hInter_ΔP hInter_Pbdry hInter_Rbdry hInter_ΔR hInter_PR
      hCont_Ψin hCont_Ψin_inv hMaps_Ψin hMaps_Ψin_inv hLeft_Ψin hRight_Ψin hImg_Ψin_bdry
      hCont_Ψprism hCont_Ψprism_inv hMaps_Ψprism hMaps_Ψprism_inv
      hLeft_Ψprism hRight_Ψprism hΨprism_0 hΨprism_1
      hCont_Ψstar hCont_Ψstar_inv hMaps_Ψstar hMaps_Ψstar_inv
      hLeft_Ψstar hRight_Ψstar hImg_Ψstar_bdry hBrown

  
  let B₃ : Set (Fin W₁₁.n → ℝ) :=
    (ι₃_m '' M₃.carrier) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4))
  let G_W_inv : Torus3 → (Fin W₁₁.n → ℝ) := fun q =>
    if q ∈ C_torus then g_ball_inv (s_cube q) else g_skel_inv q
  let G_W : (Fin W₁₁.n → ℝ) → Torus3 := fun w =>
    if w ∈ B₃ then torus3Proj (g_ball w) else g_skel w

  have hCover_Torus : C_torus ∪ P_ext = Set.univ := by
    ext q
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hq : q ∈ torus3Proj '' openCube3 (1 / 8)
    · left
      rcases hq with ⟨x, hx, rfl⟩
      exact ⟨x, fun i => le_of_lt (hx i), rfl⟩
    · exact Or.inr ⟨ trivial, hq ⟩

  have hEqOn_Pext : Set.EqOn G_W_inv g_skel_inv P_ext := by
    intro q hq
    by_cases hqc : q ∈ C_torus
    · dsimp [G_W_inv]
      simp only [hqc, ↓reduceIte]
      have hy_mem : s_cube q ∈ closedCube3 (1 / 8) := hs_cube_mem q hqc
      have hy_not_open : s_cube q ∉ openCube3 (1 / 8) := by
        intro ho
        exact hq.2 ⟨s_cube q, ho, hs_cube_right q hqc⟩
      rw [hg_ball_bdry (s_cube q) ⟨hy_mem, hy_not_open⟩, hs_cube_right q hqc]
    · dsimp [G_W_inv]
      simp only [hqc, ↓reduceIte]

  have hCont_GWinv : Continuous G_W_inv := by
    rw [← continuousOn_univ, ← hCover_Torus]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hClosed_Ctorus hClosed_Pext
    · refine (hCont_gball_inv.comp hContOn_scube hs_cube_mem).congr ?_
      intro q hq; dsimp [G_W_inv]; simp only [hq, ↓reduceIte]
    · exact hCont_gskel_inv.congr hEqOn_Pext

  have hGW_mem : ∀ q : Torus3, G_W_inv q ∈ W₁₁.carrier := by
    intro q
    rw [← hUnion_B3]
    by_cases hqc : q ∈ C_torus
    · right
      dsimp [G_W_inv]; simp only [hqc, ↓reduceIte]
      exact hMaps_gball_inv (hs_cube_mem q hqc)
    · left
      have hqp : q ∈ P_ext := by
        have hmem : q ∈ C_torus ∪ P_ext := by rw [hCover_Torus]; trivial
        rcases hmem with hc | hp
        · exact absurd hc hqc
        · exact hp
      dsimp [G_W_inv]; simp only [hqc, ↓reduceIte]
      exact hMaps_gskel_inv hqp

  have hGW_left : ∀ q : Torus3, G_W (G_W_inv q) = q := by
    intro q
    by_cases hqc : q ∈ C_torus
    · have hw_B3 : g_ball_inv (s_cube q) ∈ B₃ := hMaps_gball_inv (hs_cube_mem q hqc)
      dsimp [G_W_inv, G_W]
      simp only [hqc, ↓reduceIte, hw_B3]
      rw [hRight_gball (s_cube q) (hs_cube_mem q hqc), hs_cube_right q hqc]
    · have hqp : q ∈ P_ext := by
        have hmem : q ∈ C_torus ∪ P_ext := by rw [hCover_Torus]; trivial
        rcases hmem with hc | hp
        · exact absurd hc hqc
        · exact hp
      have hw_not_B3 : g_skel_inv q ∉ B₃ := by
        intro hwB3
        have hw_inter : g_skel_inv q ∈ X_skel ∩ B₃ := ⟨hMaps_gskel_inv hqp, hwB3⟩
        rw [hInter_XskelB3] at hw_inter
        have hq_bdry : q ∈ g_skel '' (ι₃_m '' S_bdry₃) := by
          rw [← hRight_gskel q hqp]
          exact Set.mem_image_of_mem g_skel hw_inter
        rw [hImg_Sbdry3] at hq_bdry
        rcases hq_bdry with ⟨x, hx, rfl⟩
        exact hqc ⟨x, hx.1, rfl⟩
      dsimp [G_W_inv, G_W]
      simp only [hqc, ↓reduceIte, hw_not_B3]
      exact hRight_gskel q hqp

  have hGW_right : ∀ w ∈ W₁₁.carrier, G_W_inv (G_W w) = w := by
    intro w hw
    by_cases hwB3 : w ∈ B₃
    · have hy_mem : g_ball w ∈ closedCube3 (1 / 8) := hMaps_gball hwB3
      have hqc : torus3Proj (g_ball w) ∈ C_torus := ⟨g_ball w, hy_mem, rfl⟩
      dsimp [G_W, G_W_inv]
      simp only [hwB3, ↓reduceIte, hqc]
      rw [hs_cube_left (g_ball w) hy_mem, hLeft_gball w hwB3]
    · have hwX : w ∈ X_skel := by
        rw [← hUnion_B3] at hw
        rcases hw with hx | hb
        · exact hx
        · exact absurd hb hwB3
      have hqp : g_skel w ∈ P_ext := hMaps_gskel hwX
      have hGWw : G_W w = g_skel w := by dsimp [G_W]; simp only [hwB3, ↓reduceIte]
      rw [hGWw, hEqOn_Pext hqp, hLeft_gskel w hwX]

  
  let Θ₀_inv : Torus3 → Torus3 := fun q => Φ₁₁' (G_W_inv q)
  let Θ₀_cand : Torus3 → Torus3 := fun p => G_W (Φ₁₁'_inv p)
  have hCont_Θ₀_inv : Continuous Θ₀_inv :=
    hCont_Φ11'.comp_continuous hCont_GWinv hGW_mem
  have hΘ₀_left : ∀ q : Torus3, Θ₀_cand (Θ₀_inv q) = q := by
    intro q
    dsimp [Θ₀_inv, Θ₀_cand]
    rw [hLeft_Φ11' (G_W_inv q) (hGW_mem q), hGW_left q]
  have hΘ₀_right : ∀ p : Torus3, Θ₀_inv (Θ₀_cand p) = p := by
    intro p
    dsimp [Θ₀_inv, Θ₀_cand]
    rw [hGW_right (Φ₁₁'_inv p) (hMaps_Φ11'inv (Set.mem_univ p)), hRight_Φ11' p]
  let e_Θ₀ : Torus3 ≃ Torus3 :=
    { toFun := Θ₀_inv
      invFun := Θ₀_cand
      left_inv := hΘ₀_left
      right_inv := hΘ₀_right }
  have hCont_Θ₀_cand : Continuous Θ₀_cand :=
    (show Continuous ⇑e_Θ₀ from hCont_Θ₀_inv).continuous_symm_of_equiv_compact_to_t2

  
  let swap12_lin : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun v j => v (![0, 2, 1, 3] j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Λ : R3 →ᵃ[ℝ] (Fin 4 → ℝ) :=
    if b_flip then swap12_lin.toAffineMap.comp Λ₀ else Λ₀

  have hΛ_zero : Λ 0 = (fun _ => 1 / 4) := by
    dsimp [Λ]
    cases b_flip
    · exact hΛ₀_zero
    · simp only [↓reduceIte, AffineMap.comp_apply, LinearMap.coe_toAffineMap, hΛ₀_zero]
      funext j; fin_cases j <;> rfl

  let c_dt : R3 := wtDeltaTopBary B'₀ B'₁ B'₂
  have hMaster_δ1 : ∀ z ∈ closedCube3 δ₁,
      (∀ j : Fin 4, 0 ≤ Λ z j) ∧
      (∑ j : Fin 4, Λ z j = 1) ∧
      Θ₀_cand (L_inv (Φ₁₁ (zhTetBaryComb W₁₁.n t₀ (Λ z)))) = torus3Proj (c_dt + z) := by
    intro z hz
    obtain ⟨hcdt_mem, hΛ₀_nn, hΛ₀_sum, hΛ₀_vec⟩ := hΛ₀_cube z hz
    have hΛ_nn : ∀ j : Fin 4, 0 ≤ Λ z j := by
      intro j; dsimp [Λ]
      cases b_flip
      · exact hΛ₀_nn j
      · exact hΛ₀_nn (![0, 2, 1, 3] j)
    have hΛ_sum : ∑ j : Fin 4, Λ z j = 1 := by
      dsimp [Λ]
      cases b_flip
      · exact hΛ₀_sum
      · simp only [↓reduceIte, AffineMap.comp_apply, LinearMap.coe_toAffineMap]
        rw [Fin.sum_univ_four] at hΛ₀_sum ⊢
        dsimp [swap12_lin]
        linarith
    have hg_eq_bary : g_ball_inv (c_dt + z) = zhTetBaryComb W₁₁.n t₀ (Λ z) := by
      rw [hg_ball_Δ (c_dt + z) hcdt_mem]
      unfold zhStdTetEmbed
      congr 1
      have h0_eq : Λ₀ z 0 = 1 - Ψ_in (c_dt + z) 0 - Ψ_in (c_dt + z) 1 - Ψ_in (c_dt + z) 2 :=
        (congrFun hΛ₀_vec 0).symm
      have h1_eq : Λ₀ z 1 = Ψ_in (c_dt + z) 0 := (congrFun hΛ₀_vec 1).symm
      have h2_eq : Λ₀ z 2 = Ψ_in (c_dt + z) 1 := (congrFun hΛ₀_vec 2).symm
      have h3_eq : Λ₀ z 3 = Ψ_in (c_dt + z) 2 := (congrFun hΛ₀_vec 3).symm
      cases b_flip
      · simpa [Λ] using hΛ₀_vec
      · simp only [Λ, ↓reduceIte, AffineMap.comp_apply, LinearMap.coe_toAffineMap]
        funext j
        fin_cases j
        · change 1 - Ψ_in (c_dt + z) 1 - Ψ_in (c_dt + z) 0 - Ψ_in (c_dt + z) 2 = Λ₀ z 0
          rw [h0_eq]; ring
        · exact h2_eq.symm
        · exact h1_eq.symm
        · exact h3_eq.symm
    have hcdt_cube18 : c_dt + z ∈ closedCube3 (1 / 8) :=
      fun i => le_of_lt (hΔtop_sub18 hcdt_mem i)
    have hqz_C : torus3Proj (c_dt + z) ∈ C_torus := ⟨c_dt + z, hcdt_cube18, rfl⟩
    have hGW_qz : G_W_inv (torus3Proj (c_dt + z)) = zhTetBaryComb W₁₁.n t₀ (Λ z) := by
      dsimp [G_W_inv]
      simp only [hqz_C, ↓reduceIte]
      rw [hs_cube_left (c_dt + z) hcdt_cube18, hg_eq_bary]
    have hΘ₀_qz : Θ₀_inv (torus3Proj (c_dt + z)) =
        L_inv (Φ₁₁ (zhTetBaryComb W₁₁.n t₀ (Λ z))) := by
      dsimp [Θ₀_inv, Φ₁₁']
      rw [hGW_qz]
    refine ⟨hΛ_nn, hΛ_sum, ?_⟩
    rw [← hΘ₀_qz, hΘ₀_left]

  have h0_in_δ1 : (0 : R3) ∈ closedCube3 δ₁ := by
    intro i; simp [le_of_lt hδ₁_mem.1]
  have hΘ₀_at_0 : Θ₀_cand 0 = torus3Proj c_dt := by
    have h0 := (hMaster_δ1 0 h0_in_δ1).2.2
    rw [hΛ_zero, hΦ11_bary, hLinv_0, add_zero] at h0
    exact h0

  let Θ : Torus3 → Torus3 := fun p => Θ₀_cand (L_inv p) - torus3Proj c_dt
  let Θ_inv : Torus3 → Torus3 := fun q => L_fwd (Θ₀_inv (q + torus3Proj c_dt))

  refine ⟨Θ, Θ_inv, δ₁, Λ,
    (hCont_Θ₀_cand.comp hCont_Linv).sub continuous_const,
    hCont_Lfwd.comp (hCont_Θ₀_inv.comp (continuous_id.add continuous_const)),
    ?_, ?_, ?_, hδ₁_mem, hΛ_zero, ?_⟩
  · intro p
    dsimp [Θ, Θ_inv]
    rw [sub_add_cancel, hΘ₀_right, hL_left]
  · intro q
    dsimp [Θ, Θ_inv]
    rw [hL_right, hΘ₀_left, add_sub_cancel_right]
  · dsimp [Θ]
    rw [hLinv_0, hΘ₀_at_0, sub_self]
  · intro z hz
    obtain ⟨hnn, hsum, heq⟩ := hMaster_δ1 z hz
    refine ⟨hnn, hsum, ?_⟩
    dsimp [Θ]
    rw [heq, hProj_add, add_sub_cancel_left]


theorem zero_handle_pl_straightening : ∀ (h h_inv : R3 → R3),
      Continuous h →
      Continuous h_inv →
      (∀ x : R3, h_inv (h x) = x) →
      (∀ y : R3, h (h_inv y) = y) →
      ∃ (r₀ : ℝ) (h' h'_inv : R3 → R3) (E : ℝ × R3 → R3),
        r₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
        Continuous h' ∧
        Continuous h'_inv ∧
        (∀ x : R3, h'_inv (h' x) = x) ∧
        (∀ y : R3, h' (h'_inv y) = y) ∧
        (∀ x : R3, x ∉ openCube3 2 → h' x = h x) ∧
        IsPiecewiseAffineMapOn (closedCube3 r₀) h' ∧
        Continuous E ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => E (s, x))) ∧
        (∀ x : R3, E (0, x) = h x) ∧
        (∀ x : R3, E (1, x) = h' x) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : R3, x ∉ openCube3 2 → E (s, x) = h x) :=
by
  classical
  intro h h_inv hCont hCont_inv hLeft hRight

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCoord_le_norm : ∀ (u : R3) (i : Fin 3), |u i| ≤ ‖u‖ := by
    intro u i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i; have hi := hle i; have h0 : 0 ≤ |u i| := abs_nonneg _; nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith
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
    exact hNorm_le_two_sup x M (le_max_right B 0) (fun i => le_trans (hx i) (le_max_left B 0))

  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hCont_q1 : Continuous q1 := continuous_quot_mk
  have hc1 : IsCoveringMap q1 := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hCont_proj : Continuous torus3Proj :=
    (hCont_q1.comp (hCont_coord 0)).prodMk
      ((hCont_q1.comp (hCont_coord 1)).prodMk (hCont_q1.comp (hCont_coord 2)))
  have hProj_zero : torus3Proj 0 = 0 := by
    simp [torus3Proj, QuotientAddGroup.mk_zero]
  have hProj_add : ∀ x y : R3, torus3Proj (x + y) = torus3Proj x + torus3Proj y := by
    intro x y
    change (q1 ((x + y) 0), q1 ((x + y) 1), q1 ((x + y) 2)) =
      (q1 (x 0) + q1 (y 0), q1 (x 1) + q1 (y 1), q1 (x 2) + q1 (y 2))
    simp only [PiLp.add_apply, q1, QuotientAddGroup.mk_add]
  have hq1_int : ∀ k : ℤ, q1 (k : ℝ) = 0 := by
    intro k
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩
  have hq1_eq_zero_iff : ∀ a : ℝ, q1 a = 0 ↔ ∃ k : ℤ, (k : ℝ) = a := by
    intro a
    rw [AddCircle.coe_eq_zero_iff (1 : ℝ)]
    simp

  obtain ⟨ι₃, hι_cont, hι_maps, hι_id, hι_loc⟩ := punctured_torus3_pl_immersion
  have hBrown : BrownSchoenflies3DProp := brown_bicollared_schoenflies_3d
  have hLoop : ZHCombLoopDiskProp := comb_man3_stallings_loop_disk
  obtain ⟨W₁₁, Q_buf, t₀, ψ_buf, φ_buf, A_t0, w_t0, Φ₁₁, Φ₁₁_inv,
      hMan, hBdryEmpty, hPreconnW, hQ_sub, ht₀_mem, hPA_ψ, hCont_φ, hMaps_ψ, hMaps_φ,
      hLeft_buf, hRight_buf, hInter_buf, hInj_At0, hAt0_sub, hAt0_eq,
      hCont_Φ11, hCont_Φ11inv, hMaps_Φ11inv, hLeft_Φ11, hRight_Φ11,
      hw_bary, hΦ11_bary, hΦ11_t0⟩ :=
    pullback_pl_torus3_capping h h_inv ι₃ hCont hCont_inv hLeft hRight
      hι_cont hι_maps hι_id hι_loc hBrown hLoop
  obtain ⟨Θ, Θ_inv, δ₁, Λ, hCont_Θ, hCont_Θinv, hΘ_left, hΘ_right, hΘ0, hδ₁, hΛ0, hΛ_cube⟩ :=
    waldhausen_torus3_straightening_and_cap W₁₁ Q_buf t₀ ψ_buf φ_buf A_t0 Φ₁₁ Φ₁₁_inv
      hMan hBdryEmpty hPreconnW hQ_sub ht₀_mem hPA_ψ hCont_φ hMaps_ψ hMaps_φ
      hLeft_buf hRight_buf hInter_buf hInj_At0 hAt0_sub hAt0_eq
      hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11 hΦ11_bary hBrown hLoop

  let A₀ : R3 →ᵃ[ℝ] R3 := (zhGeomLin w_t0).toAffineMap.comp Λ
  have hA₀_apply : ∀ z : R3, A₀ z = ∑ j : Fin 4, (Λ z j) • w_t0 j := fun _ => rfl
  have hA₀_0 : A₀ 0 = h 0 := by
    rw [hA₀_apply, hΛ0, ← Finset.smul_sum, hw_bary]
  have hA₀_proj : ∀ z ∈ closedCube3 δ₁, Θ (torus3Proj (h_inv (A₀ z))) = torus3Proj z := by
    intro z hz
    obtain ⟨hΛ_nn, hΛ_sum, hΘ_z⟩ := hΛ_cube z hz
    rw [hA₀_apply, ← hΦ11_t0 (Λ z) hΛ_nn hΛ_sum, hΘ_z]
  have hΘinv0 : Θ_inv 0 = 0 := by
    calc Θ_inv 0 = Θ_inv (Θ 0) := by rw [hΘ0]
      _ = 0 := hΘ_left 0

  let projTorus : Fin 3 → Torus3 → AddCircle (1 : ℝ) := fun i p =>
    if i.val = 0 then p.1 else if i.val = 1 then p.2.1 else p.2.2
  have hCont_projTorus : ∀ i : Fin 3, Continuous (projTorus i) := by
    intro i
    fin_cases i <;> dsimp [projTorus]
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  have hProjTorus_zero : ∀ i : Fin 3, projTorus i 0 = 0 := by
    intro i; fin_cases i <;> rfl
  have hTorus3_ext : ∀ p₁ p₂ : Torus3, (∀ i : Fin 3, projTorus i p₁ = projTorus i p₂) → p₁ = p₂ := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    dsimp [projTorus] at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2)

  have hUniqueLift : ∀ {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
      (g₁ g₂ : Y → R3) (y₀ : Y),
      Continuous g₁ → Continuous g₂ →
      (∀ y : Y, torus3Proj (g₁ y) = torus3Proj (g₂ y)) →
      g₁ y₀ = g₂ y₀ →
      ∀ y : Y, g₁ y = g₂ y := by
    intro Y _ _ g₁ g₂ y₀ hg₁ hg₂ hcomp hy₀ y
    ext i
    have hcomp_i : q1 ∘ (fun z : Y => g₁ z i) = q1 ∘ (fun z : Y => g₂ z i) := by
      funext z
      have hz := congrArg (projTorus i) (hcomp z)
      fin_cases i <;> exact hz
    have hfn := hc1.eq_of_comp_eq ((hCont_coord i).comp hg₁) ((hCont_coord i).comp hg₂)
      hcomp_i y₀ (congrArg (fun u : R3 => u i) hy₀)
    exact congrFun hfn y

  have hLiftPointed : ∀ (F : Torus3 → Torus3),
      Continuous F → F 0 = 0 →
      ∃ F_til : R3 → R3,
        Continuous F_til ∧
        F_til 0 = 0 ∧
        (∀ x : R3, torus3Proj (F_til x) = F (torus3Proj x)) := by
    intro F hCF hF0
    let f_zero : C(R3, ℝ) := ContinuousMap.const R3 0
    have hCoordLift : ∀ i : Fin 3, ∃ g_i : R3 → ℝ,
        Continuous g_i ∧ g_i 0 = 0 ∧ ∀ x : R3, q1 (g_i x) = projTorus i (F (torus3Proj x)) := by
      intro i
      let H_i : C(↑unitInterval × R3, AddCircle (1 : ℝ)) :=
        ⟨fun tx => projTorus i (F (torus3Proj ((tx.1 : ℝ) • tx.2))),
         (hCont_projTorus i).comp (hCF.comp (hCont_proj.comp
           ((continuous_subtype_val.comp continuous_fst).smul continuous_snd)))⟩
      have hH0 : ∀ x : R3, H_i (0, x) = q1 (f_zero x) := by
        intro x
        change projTorus i (F (torus3Proj ((0 : ℝ) • x))) = q1 0
        rw [zero_smul, hProj_zero, hF0, hProjTorus_zero i]
        simpa using (hq1_int 0).symm
      let H_lift := hc1.liftHomotopy H_i f_zero hH0
      let g_i : R3 → ℝ := fun x => H_lift ((1 : unitInterval), x)
      have hCont_gi : Continuous g_i :=
        H_lift.continuous.comp (continuous_const.prodMk continuous_id)
      have hLifts_all : ∀ (t : unitInterval) (x : R3), q1 (H_lift (t, x)) = H_i (t, x) := by
        intro t x
        exact congrFun (hc1.liftHomotopy_lifts H_i f_zero hH0) (t, x)
      have hgi_0 : g_i 0 = 0 := by
        let γ₁ : unitInterval → ℝ := fun t => H_lift (t, 0)
        let γ₂ : unitInterval → ℝ := fun _ => 0
        have hCγ₁ : Continuous γ₁ := H_lift.continuous.comp (continuous_id.prodMk continuous_const)
        have hcomp_γ : q1 ∘ γ₁ = q1 ∘ γ₂ := by
          funext t
          dsimp [γ₁, γ₂]
          rw [hLifts_all t 0]
          change projTorus i (F (torus3Proj ((t : ℝ) • (0 : R3)))) = q1 0
          rw [smul_zero, hProj_zero, hF0, hProjTorus_zero i]
          simpa using (hq1_int 0).symm
        have hγ0 : γ₁ 0 = γ₂ 0 := hc1.liftHomotopy_zero H_i f_zero hH0 0
        exact congrFun (hc1.eq_of_comp_eq hCγ₁ continuous_const hcomp_γ 0 hγ0) 1
      refine ⟨g_i, hCont_gi, hgi_0, fun x => ?_⟩
      have h1 := hLifts_all 1 x
      simpa [g_i, H_i] using h1
    obtain ⟨g₀, hCg₀, hg₀_0, hg₀_p⟩ := hCoordLift 0
    obtain ⟨g₁, hCg₁, hg₁_0, hg₁_p⟩ := hCoordLift 1
    obtain ⟨g₂, hCg₂, hg₂_0, hg₂_p⟩ := hCoordLift 2
    let F_til : R3 → R3 := fun x => BraidClosure.mkR3 (g₀ x) (g₁ x) (g₂ x)
    have hCont_Ftil : Continuous F_til := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> [exact hCg₀; exact hCg₁; exact hCg₂]
    have hFtil_0 : F_til 0 = 0 := by
      ext i; fin_cases i <;> simp [F_til, BraidClosure.mkR3, hg₀_0, hg₁_0, hg₂_0]
    refine ⟨F_til, hCont_Ftil, hFtil_0, fun x => hTorus3_ext _ _ (fun i => ?_)⟩
    fin_cases i
    · exact hg₀_p x
    · exact hg₁_p x
    · exact hg₂_p x

  obtain ⟨Θ_til, hCont_Θtil, hΘtil_0, hΘtil_proj⟩ := hLiftPointed Θ hCont_Θ hΘ0
  obtain ⟨Θ_inv_til, hCont_Θinvtil, hΘinvtil_0, hΘinvtil_proj⟩ :=
    hLiftPointed Θ_inv hCont_Θinv hΘinv0

  have hΘtil_left : ∀ x : R3, Θ_inv_til (Θ_til x) = x :=
    @hUniqueLift R3 _ _ (Θ_inv_til ∘ Θ_til) id 0
      (hCont_Θinvtil.comp hCont_Θtil) continuous_id
      (fun x => by simp only [Function.comp_apply, id_eq, hΘinvtil_proj, hΘtil_proj, hΘ_left])
      (by simp only [Function.comp_apply, id_eq, hΘtil_0, hΘinvtil_0])
  have hΘtil_right : ∀ y : R3, Θ_til (Θ_inv_til y) = y :=
    @hUniqueLift R3 _ _ (Θ_til ∘ Θ_inv_til) id 0
      (hCont_Θtil.comp hCont_Θinvtil) continuous_id
      (fun y => by simp only [Function.comp_apply, id_eq, hΘtil_proj, hΘinvtil_proj, hΘ_right])
      (by simp only [Function.comp_apply, id_eq, hΘinvtil_0, hΘtil_0])

  have hConv_δ₁ : Convex ℝ (closedCube3 δ₁) := by
    intro x hx y hy a b ha hb hab i
    change |a * x i + b * y i| ≤ δ₁
    calc |a * x i + b * y i|
        ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * δ₁ + b * δ₁ := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
            (mul_le_mul_of_nonneg_left (hy i) hb)
      _ = (a + b) * δ₁ := by ring
      _ = δ₁ := by rw [hab, one_mul]
  have h0_mem_δ₁ : (0 : R3) ∈ closedCube3 δ₁ := by
    intro i; simp [le_of_lt hδ₁.1]
  have hΘinvtil_eq_hA₀ : ∀ z ∈ closedCube3 δ₁, Θ_inv_til z = h_inv (A₀ z) := by
    have _ : PreconnectedSpace ↥(closedCube3 δ₁) :=
      isPreconnected_iff_preconnectedSpace.mp hConv_δ₁.isPreconnected
    intro z hz
    exact hUniqueLift
      (fun u : ↥(closedCube3 δ₁) => Θ_inv_til u.1)
      (fun u : ↥(closedCube3 δ₁) => h_inv (A₀ u.1))
      ⟨0, h0_mem_δ₁⟩
      (hCont_Θinvtil.comp continuous_subtype_val)
      (hCont_inv.comp (A₀.continuous_of_finiteDimensional.comp continuous_subtype_val))
      (fun u => by
        rw [hΘinvtil_proj u.1, ← hA₀_proj u.1 u.2, hΘ_left])
      (by dsimp only; rw [hΘinvtil_0, hA₀_0, hLeft 0])
      ⟨z, hz⟩

  have hShift_Θtil : ∀ v : R3, torus3Proj v = 0 → ∀ x : R3, Θ_til (x + v) = Θ_til x + Θ_til v := by
    intro v hv
    have hΘv_proj : torus3Proj (Θ_til v) = 0 := by rw [hΘtil_proj, hv, hΘ0]
    exact hUniqueLift (fun x => Θ_til (x + v)) (fun x => Θ_til x + Θ_til v) 0
      (hCont_Θtil.comp (continuous_id.add continuous_const))
      (hCont_Θtil.add continuous_const)
      (fun x => by rw [hΘtil_proj, hProj_add, hv, add_zero, ← hΘtil_proj, hProj_add, hΘv_proj, add_zero])
      (by simp [hΘtil_0])
  have hShift_Θinvtil : ∀ v : R3, torus3Proj v = 0 →
      ∀ x : R3, Θ_inv_til (x + v) = Θ_inv_til x + Θ_inv_til v := by
    intro v hv
    have hΘv_proj : torus3Proj (Θ_inv_til v) = 0 := by rw [hΘinvtil_proj, hv, hΘinv0]
    exact hUniqueLift (fun x => Θ_inv_til (x + v)) (fun x => Θ_inv_til x + Θ_inv_til v) 0
      (hCont_Θinvtil.comp (continuous_id.add continuous_const))
      (hCont_Θinvtil.add continuous_const)
      (fun x => by rw [hΘinvtil_proj, hProj_add, hv, add_zero, ← hΘinvtil_proj, hProj_add, hΘv_proj, add_zero])
      (by simp [hΘinvtil_0])

  have hZsmul_map : ∀ (F_til : R3 → R3),
      F_til 0 = 0 →
      (∀ v : R3, torus3Proj v = 0 → ∀ x : R3, F_til (x + v) = F_til x + F_til v) →
      ∀ (v : R3), torus3Proj v = 0 → ∀ k : ℤ, F_til ((k : ℝ) • v) = (k : ℝ) • F_til v := by
    intro F_til hF0 hAdd v hv
    have hNat : ∀ n : ℕ, F_til ((n : ℝ) • v) = (n : ℝ) • F_til v := by
      intro n; induction n with
      | zero => simp [hF0]
      | succ n ih =>
        push_cast
        rw [add_smul, one_smul, hAdd v hv, ih, add_smul, one_smul]
    intro k
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact_mod_cast hNat n
    · have hkv : torus3Proj ((n : ℝ) • v) = 0 := by
        induction n with
        | zero => simp [hProj_zero]
        | succ m ihm =>
          push_cast; rw [add_smul, one_smul, hProj_add, ihm, hv, add_zero]
      have hsum_F : F_til (-((n : ℝ) • v)) + F_til ((n : ℝ) • v) = 0 := by
        rw [← hAdd _ hkv, neg_add_cancel, hF0]
      have hneg_F : F_til (-((n : ℝ) • v)) = - F_til ((n : ℝ) • v) := eq_neg_of_add_eq_zero_left hsum_F
      push_cast
      rw [neg_smul, hneg_F, hNat n, neg_smul]

  have hMkR3_proj_int : ∀ a b c : ℤ, torus3Proj (BraidClosure.mkR3 (a : ℝ) (b : ℝ) (c : ℝ)) = 0 := by
    intro a b c
    apply hTorus3_ext; intro i
    fin_cases i
    · change q1 (a : ℝ) = 0; exact hq1_int a
    · change q1 (b : ℝ) = 0; exact hq1_int b
    · change q1 (c : ℝ) = 0; exact hq1_int c

  let eBasis : Fin 3 → R3 := fun j =>
    BraidClosure.mkR3 (if j.val = 0 then 1 else 0) (if j.val = 1 then 1 else 0) (if j.val = 2 then 1 else 0)
  have heBasis_proj : ∀ j : Fin 3, torus3Proj (eBasis j) = 0 := by
    intro j
    fin_cases j
    · simpa [eBasis] using hMkR3_proj_int 1 0 0
    · simpa [eBasis] using hMkR3_proj_int 0 1 0
    · simpa [eBasis] using hMkR3_proj_int 0 0 1
  have hDecomp_R3 : ∀ x : R3, x = ∑ j : Fin 3, (x j) • eBasis j := by
    intro x; ext i
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp [eBasis, BraidClosure.mkR3]

  let L_M : R3 →ₗ[ℝ] R3 :=
    { toFun := fun x => ∑ j : Fin 3, (x j) • Θ_til (eBasis j)
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  let L_Minv : R3 →ₗ[ℝ] R3 :=
    { toFun := fun y => ∑ j : Fin 3, (y j) • Θ_inv_til (eBasis j)
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }

  have hKer_eq_LM : ∀ v : R3, torus3Proj v = 0 →
      Θ_til v = L_M v ∧ Θ_inv_til v = L_Minv v := by
    intro v hv
    have hv_int : ∀ j : Fin 3, ∃ k : ℤ, (k : ℝ) = v j := by
      intro j
      have hj : q1 (v j) = 0 := by
        have := congrArg (projTorus j) hv
        fin_cases j <;> simpa [projTorus, torus3Proj, q1, hProjTorus_zero] using this
      exact (hq1_eq_zero_iff (v j)).mp hj
    obtain ⟨k₀, hk₀⟩ := hv_int 0
    obtain ⟨k₁, hk₁⟩ := hv_int 1
    obtain ⟨k₂, hk₂⟩ := hv_int 2
    have hv_eq : v = ((k₀ : ℝ) • eBasis 0 + (k₁ : ℝ) • eBasis 1) + (k₂ : ℝ) • eBasis 2 := by
      rw [hDecomp_R3 v, Fin.sum_univ_three, ← hk₀, ← hk₁, ← hk₂, add_assoc]
    have hp0 : torus3Proj ((k₀ : ℝ) • eBasis 0) = 0 := by
      have h_eq : (k₀ : ℝ) • eBasis 0 = BraidClosure.mkR3 (k₀ : ℝ) ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) := by
        ext i; fin_cases i <;> simp [eBasis, BraidClosure.mkR3]
      rw [h_eq]; exact hMkR3_proj_int k₀ 0 0
    have hp1 : torus3Proj ((k₁ : ℝ) • eBasis 1) = 0 := by
      have h_eq : (k₁ : ℝ) • eBasis 1 = BraidClosure.mkR3 ((0 : ℤ) : ℝ) (k₁ : ℝ) ((0 : ℤ) : ℝ) := by
        ext i; fin_cases i <;> simp [eBasis, BraidClosure.mkR3]
      rw [h_eq]; exact hMkR3_proj_int 0 k₁ 0
    have hp2 : torus3Proj ((k₂ : ℝ) • eBasis 2) = 0 := by
      have h_eq : (k₂ : ℝ) • eBasis 2 = BraidClosure.mkR3 ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) (k₂ : ℝ) := by
        ext i; fin_cases i <;> simp [eBasis, BraidClosure.mkR3]
      rw [h_eq]; exact hMkR3_proj_int 0 0 k₂
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [hv_eq]
      rw [hShift_Θtil _ hp2, hShift_Θtil _ hp1,
          hZsmul_map Θ_til hΘtil_0 hShift_Θtil _ (heBasis_proj 0) k₀,
          hZsmul_map Θ_til hΘtil_0 hShift_Θtil _ (heBasis_proj 1) k₁,
          hZsmul_map Θ_til hΘtil_0 hShift_Θtil _ (heBasis_proj 2) k₂,
          hk₀, hk₁, hk₂]
      change _ = ∑ j : Fin 3, (v j) • Θ_til (eBasis j)
      rw [Fin.sum_univ_three, add_assoc]
    · conv_lhs => rw [hv_eq]
      rw [hShift_Θinvtil _ hp2, hShift_Θinvtil _ hp1,
          hZsmul_map Θ_inv_til hΘinvtil_0 hShift_Θinvtil _ (heBasis_proj 0) k₀,
          hZsmul_map Θ_inv_til hΘinvtil_0 hShift_Θinvtil _ (heBasis_proj 1) k₁,
          hZsmul_map Θ_inv_til hΘinvtil_0 hShift_Θinvtil _ (heBasis_proj 2) k₂,
          hk₀, hk₁, hk₂]
      change _ = ∑ j : Fin 3, (v j) • Θ_inv_til (eBasis j)
      rw [Fin.sum_univ_three, add_assoc]

  have hLM_basis : ∀ i : Fin 3, L_M (eBasis i) = Θ_til (eBasis i) := by
    intro i
    change ∑ j : Fin 3, ((eBasis i) j) • Θ_til (eBasis j) = Θ_til (eBasis i)
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp [eBasis, BraidClosure.mkR3]
  have hLMinv_basis : ∀ i : Fin 3, L_Minv (eBasis i) = Θ_inv_til (eBasis i) := by
    intro i
    change ∑ j : Fin 3, ((eBasis i) j) • Θ_inv_til (eBasis j) = Θ_inv_til (eBasis i)
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp [eBasis, BraidClosure.mkR3]
  have hLM_left : ∀ x : R3, L_Minv (L_M x) = x := by
    intro x
    conv_lhs => rw [hDecomp_R3 x]
    conv_rhs => rw [hDecomp_R3 x]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => congrArg ((x j) • ·) ?_
    rw [hLM_basis j]
    have hp : torus3Proj (Θ_til (eBasis j)) = 0 := by rw [hΘtil_proj, heBasis_proj j, hΘ0]
    rw [← (hKer_eq_LM _ hp).2, hΘtil_left]
  have hLM_right : ∀ y : R3, L_M (L_Minv y) = y := by
    intro y
    conv_lhs => rw [hDecomp_R3 y]
    conv_rhs => rw [hDecomp_R3 y]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => congrArg ((y j) • ·) ?_
    rw [hLMinv_basis j]
    have hp : torus3Proj (Θ_inv_til (eBasis j)) = 0 := by rw [hΘinvtil_proj, heBasis_proj j, hΘinv0]
    rw [← (hKer_eq_LM _ hp).1, hΘtil_right]

  let g_til : R3 → R3 := fun x => L_Minv (Θ_til x)
  let g_til_inv : R3 → R3 := fun y => Θ_inv_til (L_M y)
  have hCont_LM : Continuous L_M := L_M.continuous_of_finiteDimensional
  have hCont_LMinv : Continuous L_Minv := L_Minv.continuous_of_finiteDimensional
  have hCont_gtil : Continuous g_til := hCont_LMinv.comp hCont_Θtil
  have hCont_gtil_inv : Continuous g_til_inv := hCont_Θinvtil.comp hCont_LM
  have hgtil_0 : g_til_inv 0 = 0 := by simp [g_til_inv, hΘinvtil_0]
  have hgtil_left : ∀ x : R3, g_til_inv (g_til x) = x := by
    intro x; dsimp [g_til, g_til_inv]; rw [hLM_right, hΘtil_left]
  have hgtil_right : ∀ y : R3, g_til (g_til_inv y) = y := by
    intro y; dsimp [g_til, g_til_inv]; rw [hΘtil_right, hLM_left]

  have hgtil_periodic : ∀ (x v : R3), torus3Proj v = 0 → g_til (x + v) - (x + v) = g_til x - x := by
    intro x v hv
    dsimp [g_til]
    rw [hShift_Θtil v hv, map_add, (hKer_eq_LM v hv).1, hLM_left v]
    abel

  have hCube1_ne : (closedCube3 1).Nonempty := ⟨0, fun _ => by simp⟩
  obtain ⟨u_max, _, hu_max⟩ :=
    (hCompactCube 1).exists_isMaxOn hCube1_ne
      ((hCont_gtil.sub continuous_id).norm.continuousOn)
  have hu_max' : ∀ u ∈ closedCube3 1, ‖g_til u - u‖ ≤ ‖g_til u_max - u_max‖ :=
    isMaxOn_iff.mp hu_max
  let C_bd : ℝ := max ‖g_til u_max - u_max‖ 1
  have hC_bd_ge1 : 1 ≤ C_bd := le_max_right _ _
  have hC_bd_pos : 0 < C_bd := by linarith
  have hgtil_bound : ∀ x : R3, ‖g_til x - x‖ ≤ C_bd := by
    intro x
    let v : R3 := BraidClosure.mkR3 ((-Int.floor (x 0) : ℤ) : ℝ)
      ((-Int.floor (x 1) : ℤ) : ℝ) ((-Int.floor (x 2) : ℤ) : ℝ)
    have hv_proj : torus3Proj v = 0 :=
      hMkR3_proj_int (-Int.floor (x 0)) (-Int.floor (x 1)) (-Int.floor (x 2))
    have hxv_mem : x + v ∈ closedCube3 1 := by
      intro i
      fin_cases i <;> dsimp [v, BraidClosure.mkR3]
      · change |x 0 + ((-Int.floor (x 0) : ℤ) : ℝ)| ≤ 1
        push_cast; rw [abs_le]; constructor <;> linarith [Int.floor_le (x 0), Int.lt_floor_add_one (x 0)]
      · change |x 1 + ((-Int.floor (x 1) : ℤ) : ℝ)| ≤ 1
        push_cast; rw [abs_le]; constructor <;> linarith [Int.floor_le (x 1), Int.lt_floor_add_one (x 1)]
      · change |x 2 + ((-Int.floor (x 2) : ℤ) : ℝ)| ≤ 1
        push_cast; rw [abs_le]; constructor <;> linarith [Int.floor_le (x 2), Int.lt_floor_add_one (x 2)]
    rw [← hgtil_periodic x v hv_proj]
    exact le_trans (hu_max' (x + v) hxv_mem) (le_max_left _ _)
  have hgtil_inv_bound : ∀ y : R3, ‖g_til_inv y - y‖ ≤ C_bd := by
    intro y
    calc ‖g_til_inv y - y‖
        = ‖g_til_inv y - g_til (g_til_inv y)‖ := by rw [hgtil_right y]
      _ = ‖g_til (g_til_inv y) - g_til_inv y‖ := norm_sub_rev _ _
      _ ≤ C_bd := hgtil_bound (g_til_inv y)

  let supNorm3 : R3 → ℝ := fun x => max (|x 0|) (max (|x 1|) (|x 2|))
  have hCont_sup : Continuous supNorm3 :=
    (hCont_coord 0).abs.max ((hCont_coord 1).abs.max (hCont_coord 2).abs)
  have hSup_nonneg : ∀ x : R3, 0 ≤ supNorm3 x :=
    fun x => le_trans (abs_nonneg (x 0)) (le_max_left _ _)
  have hCoord_le_sup : ∀ (x : R3) (i : Fin 3), |x i| ≤ supNorm3 x := by
    intro x i
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hNorm_le_sup : ∀ x : R3, ‖x‖ ≤ 2 * supNorm3 x :=
    fun x => hNorm_le_two_sup x (supNorm3 x) (hSup_nonneg x) (hCoord_le_sup x)
  have hSup_lipschitz : ∀ x y : R3, |supNorm3 x - supNorm3 y| ≤ ‖x - y‖ := by
    intro x y
    have hle : ∀ a b : R3, supNorm3 a - supNorm3 b ≤ ‖a - b‖ := by
      intro a b
      have hall : ∀ i : Fin 3, |a i| ≤ supNorm3 b + ‖a - b‖ := by
        intro i
        have h1 : |a i| = |(a - b) i + b i| := by congr 1; simp [PiLp.sub_apply]
        calc |a i| = |(a - b) i + b i| := h1
          _ ≤ |(a - b) i| + |b i| := abs_add_le _ _
          _ ≤ ‖a - b‖ + supNorm3 b := add_le_add (hCoord_le_norm (a - b) i) (hCoord_le_sup b i)
          _ = supNorm3 b + ‖a - b‖ := add_comm _ _
      have hm : supNorm3 a ≤ supNorm3 b + ‖a - b‖ :=
        max_le (hall 0) (max_le (hall 1) (hall 2))
      linarith
    rw [abs_le]
    exact ⟨by have := hle y x; rw [norm_sub_rev] at this; linarith, hle x y⟩
  have hSup_smul : ∀ (c : ℝ) (x : R3), 0 ≤ c → supNorm3 (c • x) = c * supNorm3 x := by
    intro c x hc
    change max (|c * x 0|) (max (|c * x 1|) (|c * x 2|)) = c * max (|x 0|) (max (|x 1|) (|x 2|))
    simp only [abs_mul, abs_of_nonneg hc, ← mul_max_of_nonneg _ _ hc]
  have hOpenCube_iff_sup : ∀ (r : ℝ) (x : R3), x ∈ openCube3 r ↔ supNorm3 x < r := by
    intro r x
    constructor
    · intro hx; exact max_lt (hx 0) (max_lt (hx 1) (hx 2))
    · intro hx i; exact lt_of_le_of_lt (hCoord_le_sup x i) hx
  have hClosedCube_iff_sup : ∀ (r : ℝ) (x : R3), x ∈ closedCube3 r ↔ supNorm3 x ≤ r := by
    intro r x
    constructor
    · intro hx; exact max_le (hx 0) (max_le (hx 1) (hx 2))
    · intro hx i; exact le_trans (hCoord_le_sup x i) hx

  let ψ_rad : R3 → R3 := fun u =>
    let R := max (supNorm3 u) 1
    ((2 - R⁻¹) / R) • u
  let ψ_rad_inv : R3 → R3 := fun x =>
    let r := max (supNorm3 x) 1
    (1 / ((2 - r) * r)) • x

  have hψ_rad_le1 : ∀ u : R3, supNorm3 u ≤ 1 → ψ_rad u = u := by
    intro u hu
    dsimp [ψ_rad]
    rw [max_eq_right hu]
    norm_num
  have hψ_rad_gt1 : ∀ u : R3, 1 < supNorm3 u →
      ψ_rad u = ((2 - (supNorm3 u)⁻¹) / supNorm3 u) • u := by
    intro u hu
    dsimp [ψ_rad]
    rw [max_eq_left (le_of_lt hu)]
  have hψ_rad_inv_le1 : ∀ x : R3, supNorm3 x ≤ 1 → ψ_rad_inv x = x := by
    intro x hx
    dsimp [ψ_rad_inv]
    rw [max_eq_right hx]
    norm_num
  have hψ_rad_inv_gt1 : ∀ x : R3, 1 < supNorm3 x →
      ψ_rad_inv x = (1 / ((2 - supNorm3 x) * supNorm3 x)) • x := by
    intro x hx
    dsimp [ψ_rad_inv]
    rw [max_eq_left (le_of_lt hx)]

  have hCont_max1 : Continuous (fun u : R3 => max (supNorm3 u) 1) :=
    hCont_sup.max continuous_const
  have hMax1_ne0 : ∀ u : R3, max (supNorm3 u) 1 ≠ 0 :=
    fun u => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hCont_ψrad : Continuous ψ_rad :=
    ((continuous_const.sub (hCont_max1.inv₀ hMax1_ne0)).div hCont_max1 hMax1_ne0).smul continuous_id

  have hContOn_ψrad_inv : ContinuousOn ψ_rad_inv (openCube3 2) := by
    have hScalar : ContinuousOn (fun x : R3 => 1 / ((2 - max (supNorm3 x) 1) * max (supNorm3 x) 1))
        (openCube3 2) := by
      refine ContinuousOn.div continuousOn_const
        ((continuousOn_const.sub hCont_max1.continuousOn).mul hCont_max1.continuousOn) ?_
      intro x hx
      have hx_lt2 : supNorm3 x < 2 := (hOpenCube_iff_sup 2 x).mp hx
      have hmax_lt2 : max (supNorm3 x) 1 < 2 := max_lt hx_lt2 (by norm_num)
      have hmax_ge1 : 1 ≤ max (supNorm3 x) 1 := le_max_right _ _
      exact mul_ne_zero (by linarith) (by linarith)
    exact hScalar.smul continuousOn_id

  have hψ_rad_mem : ∀ u : R3, ψ_rad u ∈ openCube3 2 := by
    intro u
    rw [hOpenCube_iff_sup]
    rcases le_or_gt (supNorm3 u) 1 with hle | hgt
    · rw [hψ_rad_le1 u hle]; linarith
    · rw [hψ_rad_gt1 u hgt]
      set R := supNorm3 u
      have hR_pos : 0 < R := by linarith
      have hR_ne : R ≠ 0 := ne_of_gt hR_pos
      have hRinv_lt1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      have hc_nonneg : 0 ≤ (2 - R⁻¹) / R := div_nonneg (by linarith) (le_of_lt hR_pos)
      rw [hSup_smul _ _ hc_nonneg, div_mul_cancel₀ _ hR_ne]
      have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
      linarith

  have hψ_rad_left : ∀ u : R3, ψ_rad_inv (ψ_rad u) = u := by
    intro u
    rcases le_or_gt (supNorm3 u) 1 with hle | hgt
    · rw [hψ_rad_le1 u hle, hψ_rad_inv_le1 u hle]
    · rw [hψ_rad_gt1 u hgt]
      set R := supNorm3 u
      have hR_pos : 0 < R := by linarith
      have hR_ne : R ≠ 0 := ne_of_gt hR_pos
      have hRinv_lt1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      have hc_nonneg : 0 ≤ (2 - R⁻¹) / R := div_nonneg (by linarith) (le_of_lt hR_pos)
      have hSup_img : supNorm3 (((2 - R⁻¹) / R) • u) = 2 - R⁻¹ := by
        rw [hSup_smul _ _ hc_nonneg, div_mul_cancel₀ _ hR_ne]
      have hgt_img : 1 < supNorm3 (((2 - R⁻¹) / R) • u) := by rw [hSup_img]; linarith
      rw [hψ_rad_inv_gt1 _ hgt_img, hSup_img, smul_smul]
      have h2R_ne : 2 - R⁻¹ ≠ 0 := by linarith
      have hsub : 2 - (2 - R⁻¹) = R⁻¹ := by ring
      have hprod1 : (1 / ((2 - (2 - R⁻¹)) * (2 - R⁻¹))) * ((2 - R⁻¹) / R) = 1 := by
        rw [hsub, inv_mul_eq_div, div_div_eq_mul_div]
        field_simp [hR_ne, h2R_ne]
        exact div_self (by linarith)
      rw [hprod1, one_smul]

  have hψ_rad_right : ∀ x ∈ openCube3 2, ψ_rad (ψ_rad_inv x) = x := by
    intro x hx
    have hx_lt2 : supNorm3 x < 2 := (hOpenCube_iff_sup 2 x).mp hx
    rcases le_or_gt (supNorm3 x) 1 with hle | hgt
    · rw [hψ_rad_inv_le1 x hle, hψ_rad_le1 x hle]
    · set r := supNorm3 x
      rw [hψ_rad_inv_gt1 x hgt]
      have hr_pos : 0 < r := by linarith
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have h2r_pos : 0 < 2 - r := by linarith
      have h2r_ne : 2 - r ≠ 0 := ne_of_gt h2r_pos
      have hc_pos : 0 < 1 / ((2 - r) * r) := div_pos zero_lt_one (mul_pos h2r_pos hr_pos)
      have hSup_u : supNorm3 ((1 / ((2 - r) * r)) • x) = 1 / (2 - r) := by
        rw [hSup_smul _ _ (le_of_lt hc_pos)]
        change (1 / ((2 - r) * r)) * r = 1 / (2 - r)
        field_simp [hr_ne, h2r_ne]
      have hgt_u : 1 < supNorm3 ((1 / ((2 - r) * r)) • x) := by
        rw [hSup_u, one_lt_div h2r_pos]; linarith
      rw [hψ_rad_gt1 _ hgt_u, hSup_u, smul_smul]
      have hinv1 : (1 / (2 - r))⁻¹ = 2 - r := by simp only [one_div, inv_inv]
      have hprod1 : ((2 - (1 / (2 - r))⁻¹) / (1 / (2 - r))) * (1 / ((2 - r) * r)) = 1 := by
        rw [hinv1]
        field_simp [hr_ne, h2r_ne]; ring
      rw [hprod1, one_smul]

  have hSqueezeCont : ∀ (f : R3 → R3),
      Continuous f → (∀ u : R3, ‖f u - u‖ ≤ C_bd) →
      Continuous (fun x : R3 => if x ∈ openCube3 2 then ψ_rad (f (ψ_rad_inv x)) else x) := by
    intro f hCf hf_bd
    rw [continuous_iff_continuousAt]
    intro x₀
    rcases lt_trichotomy (supNorm3 x₀) 2 with h_in | h_bdry | h_out
    · have hx₀_in : x₀ ∈ openCube3 2 := (hOpenCube_iff_sup 2 x₀).mpr h_in
      have hContAt_in : ContinuousAt (fun x => ψ_rad (f (ψ_rad_inv x))) x₀ :=
        hCont_ψrad.continuousAt.comp (hCf.continuousAt.comp
          (hContOn_ψrad_inv.continuousAt ((hOpenCube 2).mem_nhds hx₀_in)))
      refine hContAt_in.congr ?_
      filter_upwards [(hOpenCube 2).mem_nhds hx₀_in] with x hx
      simp [hx]
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hx₀_not : x₀ ∉ openCube3 2 := by rw [hOpenCube_iff_sup, h_bdry]; norm_num
      simp only [hx₀_not, ↓reduceIte]
      let M_big : ℝ := max (2 * C_bd + 2) ((24 * C_bd + 2) / ε)
      have hM_ge1 : 2 * C_bd + 2 ≤ M_big := le_max_left _ _
      have hM_ge2 : (24 * C_bd + 2) / ε ≤ M_big := le_max_right _ _
      have hM_pos : 0 < M_big := by linarith [hC_bd_ge1]
      let δ : ℝ := min (ε / 2) (min (1 / 2) (1 / M_big))
      have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by norm_num) (div_pos zero_lt_one hM_pos))
      have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
      have hδ_le_half : δ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ_le_M : δ ≤ 1 / M_big := le_trans (min_le_right _ _) (min_le_right _ _)
      refine ⟨δ, hδ_pos, ?_⟩
      intro x hx_dist
      rw [dist_eq_norm] at hx_dist ⊢
      by_cases hx_in : x ∈ openCube3 2
      · simp only [hx_in, ↓reduceIte]
        set r := supNorm3 x
        have hr_lt2 : r < 2 := (hOpenCube_iff_sup 2 x).mp hx_in
        have h2r_pos : 0 < 2 - r := by linarith
        have h2r_lt_δ : 2 - r < δ := by
          have hlip := hSup_lipschitz x x₀
          rw [h_bdry] at hlip
          have := (abs_le.mp hlip).1
          linarith
        have hr_gt1 : 1 < r := by linarith
        have hr_pos : 0 < r := by linarith
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        have h2r_ne : 2 - r ≠ 0 := ne_of_gt h2r_pos
        have hc_pos : 0 < 1 / ((2 - r) * r) := div_pos zero_lt_one (mul_pos h2r_pos hr_pos)
        set u := ψ_rad_inv x
        have hu_eq : u = (1 / ((2 - r) * r)) • x := hψ_rad_inv_gt1 x hr_gt1
        set R := supNorm3 u
        have hR_eq : R = 1 / (2 - r) := by
          dsimp [R]; rw [hu_eq, hSup_smul _ _ (le_of_lt hc_pos)]
          change (1 / ((2 - r) * r)) * r = 1 / (2 - r)
          field_simp [hr_ne, h2r_ne]
        have hR_gt_M : M_big < R := by
          rw [hR_eq]
          refine (lt_div_iff₀ h2r_pos).mpr ?_
          have h1 : (2 - r) * M_big < (1 / M_big) * M_big :=
            mul_lt_mul_of_pos_right (lt_of_lt_of_le h2r_lt_δ hδ_le_M) hM_pos
          rw [one_div_mul_cancel (ne_of_gt hM_pos)] at h1
          linarith
        have hR_gt1 : 1 < R := by linarith [hC_bd_ge1]
        have hR_pos : 0 < R := by linarith
        have hx_ψu : x = ψ_rad u := (hψ_rad_right x hx_in).symm
        set v := f u
        set R' := supNorm3 v
        have hvu_bd : ‖v - u‖ ≤ C_bd := hf_bd u
        have hRR'_diff : |R' - R| ≤ C_bd := le_trans (hSup_lipschitz v u) hvu_bd
        have hR'_ge_half : R / 2 < R' := by
          have h1 := (abs_le.mp hRR'_diff).1
          linarith
        have hR'_gt2 : 2 < R' := by linarith [hC_bd_ge1]
        have hR'_gt1 : 1 < R' := by linarith
        have hR'_pos : 0 < R' := by linarith
        let α : ℝ := (2 - R⁻¹) / R
        let α' : ℝ := (2 - (R')⁻¹) / R'
        have hψu : ψ_rad u = α • u := hψ_rad_gt1 u hR_gt1
        have hψv : ψ_rad v = α' • v := hψ_rad_gt1 v hR'_gt1
        have hDecomp_diff : ψ_rad v - x = α' • (v - u) + (α' - α) • u := by
          rw [hx_ψu, hψu, hψv, smul_sub, sub_smul]; abel
        have hα'_pos : 0 < α' := by
          dsimp [α']
          have : (R')⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR'_gt1
          exact div_pos (by linarith) hR'_pos
        have hα'_le : α' ≤ 2 / R' := by
          dsimp [α']
          exact div_le_div_of_nonneg_right (by linarith [inv_pos.mpr hR'_pos]) (le_of_lt hR'_pos)
        have hTerm1 : ‖α' • (v - u)‖ ≤ (2 * C_bd) / R' := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hα'_pos)]
          calc α' * ‖v - u‖
              ≤ (2 / R') * C_bd := mul_le_mul hα'_le hvu_bd (norm_nonneg _) (div_nonneg (by norm_num) (le_of_lt hR'_pos))
            _ = (2 * C_bd) / R' := by ring
        have hDiff_α : α' - α = ((R - R') / (R * R')) * (2 - (R + R') / (R * R')) := by
          dsimp [α, α']
          have hR_ne : R ≠ 0 := ne_of_gt hR_pos
          have hR'_ne : R' ≠ 0 := ne_of_gt hR'_pos
          field_simp [hR_ne, hR'_ne]; ring
        have hFactor_abs : |2 - (R + R') / (R * R')| ≤ 2 := by
          have hsum_pos : 0 < (R + R') / (R * R') :=
            div_pos (by linarith) (mul_pos hR_pos hR'_pos)
          have hsum_le : (R + R') / (R * R') ≤ 2 := by
            rw [div_le_iff₀ (mul_pos hR_pos hR'_pos)]
            nlinarith
          rw [abs_le]
          exact ⟨by linarith, by linarith⟩
        have hAbs_α : |α' - α| ≤ (2 * C_bd) / (R * R') := by
          rw [hDiff_α, abs_mul, abs_div, abs_mul, abs_of_pos hR_pos, abs_of_pos hR'_pos]
          have hRR'_le : |R - R'| ≤ C_bd := by rwa [abs_sub_comm]
          calc (|R - R'| / (R * R')) * |2 - (R + R') / (R * R')|
              ≤ (C_bd / (R * R')) * 2 := mul_le_mul
                (div_le_div_of_nonneg_right hRR'_le (le_of_lt (mul_pos hR_pos hR'_pos)))
                hFactor_abs (abs_nonneg _) (div_nonneg (le_of_lt hC_bd_pos) (le_of_lt (mul_pos hR_pos hR'_pos)))
            _ = (2 * C_bd) / (R * R') := by ring
        have hu_norm : ‖u‖ ≤ 2 * R := hNorm_le_sup u
        have hTerm2 : ‖(α' - α) • u‖ ≤ (4 * C_bd) / R' := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |α' - α| * ‖u‖
              ≤ ((2 * C_bd) / (R * R')) * (2 * R) :=
                mul_le_mul hAbs_α hu_norm (norm_nonneg _)
                  (div_nonneg (by linarith) (le_of_lt (mul_pos hR_pos hR'_pos)))
            _ = (4 * C_bd) / R' := by
                have hR_ne : R ≠ 0 := ne_of_gt hR_pos
                have hR'_ne : R' ≠ 0 := ne_of_gt hR'_pos
                field_simp [hR_ne, hR'_ne]; ring
        have h6_lt_half : (6 * C_bd) / R' < ε / 2 := by
          rw [div_lt_iff₀ hR'_pos]
          have hM_mul : 24 * C_bd + 2 ≤ M_big * ε := (div_le_iff₀ hε).mp hM_ge2
          have hR'_mul : (M_big / 2) * ε < R' * ε := mul_lt_mul_of_pos_right (by linarith) hε
          linarith
        have hDiff_vx : ‖ψ_rad v - x‖ < ε / 2 := by
          rw [hDecomp_diff]
          calc ‖α' • (v - u) + (α' - α) • u‖
              ≤ ‖α' • (v - u)‖ + ‖(α' - α) • u‖ := norm_add_le _ _
            _ ≤ (2 * C_bd) / R' + (4 * C_bd) / R' := add_le_add hTerm1 hTerm2
            _ = (6 * C_bd) / R' := by ring
            _ < ε / 2 := h6_lt_half
        calc ‖ψ_rad v - x₀‖
            ≤ ‖ψ_rad v - x‖ + ‖x - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ x _
          _ < ε / 2 + ε / 2 := by linarith
          _ = ε := by ring
      · simp only [hx_in, ↓reduceIte]
        linarith
    · have hNhds_out : {x : R3 | 2 < supNorm3 x} ∈ nhds x₀ :=
        (isOpen_lt continuous_const hCont_sup).mem_nhds h_out
      refine continuousAt_id.congr ?_
      filter_upwards [hNhds_out] with x (hx : 2 < supNorm3 x)
      have hx_not : x ∉ openCube3 2 := by rw [hOpenCube_iff_sup]; linarith
      simp [hx_not]

  let G : R3 → R3 := fun x => if x ∈ openCube3 2 then ψ_rad (g_til (ψ_rad_inv x)) else x
  let G_inv : R3 → R3 := fun y => if y ∈ openCube3 2 then ψ_rad (g_til_inv (ψ_rad_inv y)) else y
  have hCont_G : Continuous G := hSqueezeCont g_til hCont_gtil hgtil_bound
  have hCont_Ginv : Continuous G_inv := hSqueezeCont g_til_inv hCont_gtil_inv hgtil_inv_bound
  have hG_left : ∀ x : R3, G_inv (G x) = x := by
    intro x
    by_cases hx : x ∈ openCube3 2
    · have hGx_mem : ψ_rad (g_til (ψ_rad_inv x)) ∈ openCube3 2 := hψ_rad_mem _
      dsimp [G, G_inv]
      simp only [hx, ↓reduceIte, hGx_mem, hψ_rad_left, hgtil_left, hψ_rad_right x hx]
    · simp [G, G_inv, hx]
  have hG_right : ∀ y : R3, G (G_inv y) = y := by
    intro y
    by_cases hy : y ∈ openCube3 2
    · have hGy_mem : ψ_rad (g_til_inv (ψ_rad_inv y)) ∈ openCube3 2 := hψ_rad_mem _
      dsimp [G, G_inv]
      simp only [hy, ↓reduceIte, hGy_mem, hψ_rad_left, hgtil_right, hψ_rad_right y hy]
    · simp [G, G_inv, hy]
  have hGinv_out : ∀ x : R3, x ∉ openCube3 2 → G_inv x = x := by
    intro x hx; simp [G_inv, hx]

  have h0_in_pre : (0 : R3) ∈ (L_M ⁻¹' openCube3 δ₁) ∩ (g_til_inv ⁻¹' openCube3 (1 / 2)) := by
    refine ⟨?_, ?_⟩
    · change L_M 0 ∈ openCube3 δ₁
      rw [map_zero]; intro i; simp [hδ₁.1]
    · change g_til_inv 0 ∈ openCube3 (1 / 2)
      rw [hgtil_0]; intro i; norm_num
  have hOpen_pre : IsOpen ((L_M ⁻¹' openCube3 δ₁) ∩ (g_til_inv ⁻¹' openCube3 (1 / 2))) :=
    ((hOpenCube δ₁).preimage hCont_LM).inter ((hOpenCube (1 / 2)).preimage hCont_gtil_inv)
  obtain ⟨ε_r, hε_r, hBall_r⟩ := Metric.isOpen_iff.mp hOpen_pre 0 h0_in_pre
  let r₀ : ℝ := min (ε_r / 4) (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by norm_num)
  have hr₀_le_half : r₀ ≤ 1 / 2 := min_le_right _ _
  have hr₀_le_eps : r₀ ≤ ε_r / 4 := min_le_left _ _
  have hr₀_mem : r₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr₀_pos, by linarith⟩

  let h' : R3 → R3 := fun y => h (G_inv y)
  let h'_inv : R3 → R3 := fun w => G (h_inv w)
  have hCont_h' : Continuous h' := hCont.comp hCont_Ginv
  have hCont_h'inv : Continuous h'_inv := hCont_G.comp hCont_inv
  have hLeft_h' : ∀ x : R3, h'_inv (h' x) = x := by
    intro x; dsimp [h', h'_inv]; rw [hLeft, hG_right]
  have hRight_h' : ∀ y : R3, h' (h'_inv y) = y := by
    intro y; dsimp [h', h'_inv]; rw [hG_left, hRight]
  have hOut_h' : ∀ x : R3, x ∉ openCube3 2 → h' x = h x := by
    intro x hx; dsimp [h']; rw [hGinv_out x hx]

  let A_final : R3 →ᵃ[ℝ] R3 := A₀.comp L_M.toAffineMap
  have hEqOn_r₀ : Set.EqOn h' A_final (closedCube3 r₀) := by
    intro y hy
    have hy_norm : ‖y‖ < ε_r := by
      have hle : ‖y‖ ≤ 2 * r₀ := hNorm_le_two_sup y r₀ (le_of_lt hr₀_pos) hy
      linarith
    have hy_ball : y ∈ Metric.ball (0 : R3) ε_r := by
      rwa [Metric.mem_ball, dist_zero_right]
    obtain ⟨hy_LM, hy_gtil⟩ := hBall_r hy_ball
    have hy_sup_le1 : supNorm3 y ≤ 1 := by
      have := (hClosedCube_iff_sup r₀ y).mp hy; linarith
    have hy_in2 : y ∈ openCube3 2 := (hOpenCube_iff_sup 2 y).mpr (by linarith)
    have hgy_sup_le1 : supNorm3 (g_til_inv y) ≤ 1 := by
      have := (hOpenCube_iff_sup (1 / 2) (g_til_inv y)).mp hy_gtil; linarith
    have hLMy_closed : L_M y ∈ closedCube3 δ₁ := fun i => le_of_lt (hy_LM i)
    have hGinv_y : G_inv y = h_inv (A₀ (L_M y)) := by
      dsimp [G_inv]
      simp only [hy_in2, ↓reduceIte, hψ_rad_inv_le1 y hy_sup_le1,
        hψ_rad_le1 (g_til_inv y) hgy_sup_le1]
      dsimp [g_til_inv]
      exact hΘinvtil_eq_hA₀ (L_M y) hLMy_closed
    dsimp [h', A_final]
    rw [hGinv_y, hRight]

  let negR₀ : R3 := BraidClosure.mkR3 (-r₀) (-r₀) (-r₀)
  let posR₀ : R3 := BraidClosure.mkR3 r₀ r₀ r₀
  let H_box : PolyCell3 := boxPolyCell negR₀ posR₀
  have hCell_eq : polyCellSet H_box = closedCube3 r₀ := by
    ext x
    simp only [H_box, polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedCube3]
    change (inner ℝ (BraidClosure.mkR3 1 0 0) x ≤ posR₀ 0 ∧
            inner ℝ (BraidClosure.mkR3 (-1) 0 0) x ≤ -(negR₀ 0) ∧
            inner ℝ (BraidClosure.mkR3 0 1 0) x ≤ posR₀ 1 ∧
            inner ℝ (BraidClosure.mkR3 0 (-1) 0) x ≤ -(negR₀ 1) ∧
            inner ℝ (BraidClosure.mkR3 0 0 1) x ≤ posR₀ 2 ∧
            inner ℝ (BraidClosure.mkR3 0 0 (-1)) x ≤ -(negR₀ 2)) ↔
           ∀ i : Fin 3, |x i| ≤ r₀
    have hInner : ∀ (c₀ c₁ c₂ : ℝ),
        inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) x = c₀ * x 0 + c₁ * x 1 + c₂ * x 2 := by
      intro c₀ c₁ c₂
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change x 0 * c₀ + x 1 * c₁ + x 2 * c₂ = c₀ * x 0 + c₁ * x 1 + c₂ * x 2
      ring
    rw [hInner, hInner, hInner, hInner, hInner, hInner]
    have hp0 : posR₀ 0 = r₀ := rfl
    have hp1 : posR₀ 1 = r₀ := rfl
    have hp2 : posR₀ 2 = r₀ := rfl
    have hn0 : negR₀ 0 = -r₀ := rfl
    have hn1 : negR₀ 1 = -r₀ := rfl
    have hn2 : negR₀ 2 = -r₀ := rfl
    rw [hp0, hp1, hp2, hn0, hn1, hn2]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> dsimp <;> rw [abs_le] <;> exact ⟨by linarith, by linarith⟩
    · intro hx
      rcases abs_le.mp (hx 0) with ⟨h0a, h0b⟩
      rcases abs_le.mp (hx 1) with ⟨h1a, h1b⟩
      rcases abs_le.mp (hx 2) with ⟨h2a, h2b⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hPA_h' : IsPiecewiseAffineMapOn (closedCube3 r₀) h' := by
    refine ⟨hCont_h'.continuousOn, [H_box], ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      rw [List.mem_singleton.mp hH, hCell_eq]
      have hSubOpen : openCube3 r₀ ⊆ closedCube3 r₀ := fun z hz i => le_of_lt (hz i)
      refine ⟨0, interior_maximal hSubOpen (hOpenCube r₀) ?_⟩
      intro i; simp [hr₀_pos]
    · intro i j hij
      exfalso
      have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
      exact hij (Fin.ext (hi.trans hj.symm))
    · ext x
      simp [hCell_eq]
    · intro H hH
      rw [List.mem_singleton.mp hH]
      exact ⟨A_final, by rwa [hCell_eq]⟩

  have hGinv_bound : ∀ y : R3, ‖G_inv y - y‖ ≤ 8 := by
    intro y
    by_cases hy : y ∈ openCube3 2
    · have hGy_in : G_inv y ∈ openCube3 2 := by
        dsimp [G_inv]; simp only [hy, ↓reduceIte]; exact hψ_rad_mem _
      have h1 : ‖G_inv y‖ ≤ 2 * 2 :=
        hNorm_le_two_sup _ 2 (by norm_num) (fun i => le_of_lt (hGy_in i))
      have h2 : ‖y‖ ≤ 2 * 2 :=
        hNorm_le_two_sup _ 2 (by norm_num) (fun i => le_of_lt (hy i))
      calc ‖G_inv y - y‖ ≤ ‖G_inv y‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ 8 := by linarith
    · rw [hGinv_out y hy, sub_self, norm_zero]; norm_num

  let Ψ_le1 : ℝ × R3 → R3 := fun p =>
    if p.1 ≤ 0 then p.2 else p.1 • G_inv (p.1⁻¹ • p.2)
  have hCont_Ψle1 : Continuous Ψ_le1 := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s₀, x₀⟩
    rcases lt_trichotomy s₀ 0 with hs_neg | rfl | hs_pos
    · refine ContinuousAt.congr continuousAt_snd ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hs_neg] with p hp
      change p.2 = Ψ_le1 p
      have hle : p.1 ≤ 0 := le_of_lt hp
      simp [Ψ_le1, hle]
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hΨ0 : Ψ_le1 (0, x₀) = x₀ := by simp [Ψ_le1]
      rw [hΨ0]
      let δ_s : ℝ := ε / 17
      have hδs_pos : 0 < δ_s := div_pos hε (by norm_num)
      refine ⟨min δ_s (ε / 2), lt_min hδs_pos (by linarith), ?_⟩
      rintro ⟨s, x⟩ hp
      rw [Prod.dist_eq] at hp
      have hs_dist : dist s 0 < δ_s :=
        lt_of_le_of_lt (le_max_left (dist s 0) (dist x x₀)) (lt_of_lt_of_le hp (min_le_left _ _))
      have hx_dist : ‖x - x₀‖ < ε / 2 := by
        simpa [dist_eq_norm] using
          lt_of_le_of_lt (le_max_right (dist s 0) (dist x x₀)) (lt_of_lt_of_le hp (min_le_right _ _))
      rw [Real.dist_eq, sub_zero] at hs_dist
      by_cases hs0 : s ≤ 0
      · change dist (if s ≤ 0 then x else s • G_inv (s⁻¹ • x)) x₀ < ε
        simp only [hs0, ↓reduceIte, dist_eq_norm]; linarith
      · have hs0_pos : 0 < s := not_le.mp hs0
        change dist (if s ≤ 0 then x else s • G_inv (s⁻¹ • x)) x₀ < ε
        simp only [hs0, ↓reduceIte, dist_eq_norm]
        have hdiff : s • G_inv (s⁻¹ • x) - x = s • (G_inv (s⁻¹ • x) - s⁻¹ • x) := by
          rw [smul_sub, smul_inv_smul₀ (ne_of_gt hs0_pos)]
        have hnorm_diff : ‖s • G_inv (s⁻¹ • x) - x‖ ≤ 8 * s := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hs0_pos)]
          nlinarith [hGinv_bound (s⁻¹ • x)]
        have hprod : s * 17 < ε :=
          (lt_div_iff₀ (by norm_num : (0 : ℝ) < 17)).mp (lt_of_le_of_lt (le_abs_self s) hs_dist)
        calc ‖s • G_inv (s⁻¹ • x) - x₀‖
            ≤ ‖s • G_inv (s⁻¹ • x) - x‖ + ‖x - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ x _
          _ < ε / 2 + ε / 2 := by linarith
          _ = ε := by ring
    · let f_mid : ℝ × R3 → R3 := fun p => p.1 • G_inv (p.1⁻¹ • p.2)
      have hContAt_mid : ContinuousAt f_mid (s₀, x₀) :=
        continuousAt_fst.smul (hCont_Ginv.continuousAt.comp
          ((continuousAt_fst.inv₀ (ne_of_gt hs_pos)).smul continuousAt_snd))
      refine hContAt_mid.congr ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hs_pos] with p hp
      change p.1 • G_inv (p.1⁻¹ • p.2) = if p.1 ≤ 0 then p.2 else p.1 • G_inv (p.1⁻¹ • p.2)
      simp only [not_le.mpr hp, ↓reduceIte]

  let Ψ_alex : ℝ × R3 → R3 := fun p =>
    if p.1 ≤ 0 then p.2
    else if 1 ≤ p.1 then G_inv p.2
    else p.1 • G_inv (p.1⁻¹ • p.2)
  have hCont_Ψalex : Continuous Ψ_alex := by
    rw [← continuousOn_univ]
    have hUniv : (Set.univ : Set (ℝ × R3)) =
        {p | p.1 ≤ (1 : ℝ)} ∪ {p | (1 : ℝ) ≤ p.1} := by
      ext p; simp [le_total p.1 1]
    rw [hUniv]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le continuous_fst continuous_const)
      (isClosed_le continuous_const continuous_fst)
    · refine hCont_Ψle1.continuousOn.congr (fun p hp => ?_)
      change p.1 ≤ 1 at hp
      by_cases h0 : p.1 ≤ 0
      · simp [Ψ_alex, Ψ_le1, h0]
      · rcases lt_or_eq_of_le hp with hlt | heq
        · simp [Ψ_alex, Ψ_le1, h0, not_le.mpr hlt]
        · simp [Ψ_alex, Ψ_le1, heq]
    · refine (hCont_Ginv.comp continuous_snd).continuousOn.congr (fun p hp => ?_)
      change 1 ≤ p.1 at hp
      have hn0 : ¬ (p.1 ≤ 0) := by linarith
      simp [Ψ_alex, hn0, hp]

  let E : ℝ × R3 → R3 := fun p => h (Ψ_alex p)
  have hInj_Ginv : Function.Injective G_inv := Function.LeftInverse.injective hG_right
  refine ⟨r₀, h', h'_inv, E, hr₀_mem, hCont_h', hCont_h'inv, hLeft_h', hRight_h', hOut_h',
    hPA_h', hCont.comp hCont_Ψalex, ?_, ?_, ?_, ?_⟩
  · intro s _ x₁ x₂ hEq
    have hΨeq : Ψ_alex (s, x₁) = Ψ_alex (s, x₂) := (Function.LeftInverse.injective hLeft) hEq
    by_cases hs0 : s ≤ 0
    · simpa [Ψ_alex, hs0] using hΨeq
    · by_cases hs1 : 1 ≤ s
      · simp only [Ψ_alex, hs0, hs1, ↓reduceIte] at hΨeq; exact hInj_Ginv hΨeq
      · have hs0_pos : 0 < s := not_le.mp hs0
        simp only [Ψ_alex, hs0, hs1, ↓reduceIte] at hΨeq
        have hGeq : G_inv (s⁻¹ • x₁) = G_inv (s⁻¹ • x₂) :=
          smul_right_injective R3 (ne_of_gt hs0_pos) hΨeq
        exact smul_right_injective R3 (inv_ne_zero (ne_of_gt hs0_pos)) (hInj_Ginv hGeq)
  · intro x; simp [E, Ψ_alex]
  · intro x
    have h10 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp [E, Ψ_alex, h10, h']
  · intro s _ x hx
    dsimp [E]
    by_cases hs0 : s ≤ 0
    · simp [Ψ_alex, hs0]
    · by_cases hs1 : 1 ≤ s
      · simp [Ψ_alex, hs0, hs1, hGinv_out x hx]
      · have hs0_pos : 0 < s := not_le.mp hs0
        have hs1_lt : s < 1 := not_le.mp hs1
        have hsinv_out : s⁻¹ • x ∉ openCube3 2 := by
          intro h_in; apply hx; intro i
          have hi : |s⁻¹ * x i| < 2 := h_in i
          rw [abs_mul, abs_inv, abs_of_pos hs0_pos] at hi
          have hs_inv_gt1 : 1 < s⁻¹ := (one_lt_inv₀ hs0_pos).mpr hs1_lt
          nlinarith [abs_nonneg (x i)]
        simp only [Ψ_alex, hs0, hs1, ↓reduceIte,
          hGinv_out (s⁻¹ • x) hsinv_out, smul_inv_smul₀ (ne_of_gt hs0_pos)]

