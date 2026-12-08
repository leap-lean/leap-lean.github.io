import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem slit_core_pl_manifold_with_bdry_charts (_hTK : PAOrientedToolkitProp)
    (hArr : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid)
    (h_tilde Φ_step : R3 → R3) (Y_m : Set R3)
    (p : ℝ × ℝ) (r₀ δ_r μ_r ℓ_b ℓ₂ c_shell c_slit η₀ R_box : ℝ)
    (Ψ_K f₂_fn G₁ : R3 → ℝ) (planes_1 planes_2 : List (R3 × ℝ)) :
    let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
    let W_core : Set R3 := {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧ |ρ_step z - r₀| ≤ c_shell}
    let M_K : Set R3 := {z : R3 | z ∈ W_core ∧ c_slit ≤ Ψ_K z}
    0 < R_box →
    Y_m ⊆ openCube3 R_box →
    W_core ⊆ interior Y_m →
    0 < δ_r → 4 * δ_r ≤ r₀ → 0 < μ_r → 2 * μ_r ≤ δ_r →
    0 < ℓ_b → ℓ_b < ℓ₂ →
    c_shell ∈ Set.Ioo (δ_r - (11 / 8 : ℝ) * μ_r) (δ_r - (10 / 8 : ℝ) * μ_r) →
    c_slit ∈ Set.Ioo (15 / 32 : ℝ) (17 / 32) →
    0 < η₀ → 2 * c_slit * η₀ < δ_r - (15 / 8 : ℝ) * μ_r →
    (∀ i : Fin 3, IsGlobalPA (fun z => Φ_step z i)) →
    ContinuousOn Ψ_K W_core →
    ContinuousOn f₂_fn W_core →
    (∀ y ∈ W_core, 0 ≤ f₂_fn y) →
    (∀ z ∈ W_core, δ_r - (13 / 8 : ℝ) * μ_r ≤ |ρ_step z - r₀| → Ψ_K z = 1) →
    (let X_end : Set R3 :=
       {x : R3 | ℓ_b ≤ |x 0| ∧ |x 0| ≤ ℓ₂ + (ℓ₂ - ℓ_b) / 2 ∧
         r₀ - δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
         max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + δ_r}
     IsCompact X_end ∧
     IsPiecewiseAffineMapOn X_end h_tilde ∧
     Set.InjOn h_tilde X_end ∧
     (∀ x ∈ X_end, Φ_step (h_tilde x) = x) ∧
     (∀ z ∈ Y_m, ℓ_b < |Φ_step z 0| → |Φ_step z 0| < ℓ₂ + (ℓ₂ - ℓ_b) / 2 →
       |ρ_step z - r₀| < δ_r → Φ_step z ∈ X_end ∧ h_tilde (Φ_step z) = z) ∧
     (∀ x : R3, ℓ_b ≤ |x 0| → |x 0| ≤ ℓ₂ →
       |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤ c_shell →
       h_tilde x ∈ W_core ∧
       Ψ_K (h_tilde x) = min 1
         (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂_fn (h_tilde x))
              (|max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| / (2 * η₀))))) →
    IsGlobalPA G₁ →
    (∀ y ∈ W_core, G₁ y = -Ψ_K y) →
    HasCubeGridPlanes planes_1 R_box 1 →
    (∃ cells_G₁ : List PolyCell3, IsPolyCellPartition Set.univ cells_G₁ ∧
      (∀ H ∈ cells_G₁, (∃ w c, ∀ x ∈ polyCellSet H, G₁ x = inner ℝ w x + c) ∧
        ∀ q ∈ H, q.1 ≠ 0 → q ∈ planes_1)) →
    (∀ ν ∈ arrRealizable planes_1 R_box, arrRank planes_1 ν = 0 →
      G₁ (arrBary planes_1 R_box ν) ≠ -c_slit) →
    HasCubeGridPlanes planes_2 R_box 1 →
    (∃ cells_G₂ : List PolyCell3, IsPolyCellPartition Set.univ cells_G₂ ∧
      (∀ H ∈ cells_G₂, (∃ w c, ∀ x ∈ polyCellSet H, |ρ_step x - r₀| = inner ℝ w x + c) ∧
        ∀ q ∈ H, q.1 ≠ 0 → q ∈ planes_2)) →
    (∀ ν ∈ arrRealizable planes_2 R_box, arrRank planes_2 ν = 0 →
      |ρ_step (arrBary planes_2 R_box ν) - r₀| ≠ c_shell) →
    IsPLManifoldWithBdry3 M_K :=
by
  classical
  intro ρ_step W_core M_K _hR_box hY_sub_box hW_sub_intY
    hδ_pos hr₀_ge hμ_pos hμ_le hℓ_b_pos hℓ_b_lt
    hc_shell hc_slit hη₀_pos h_rslit_lt
    hGPA_Φ _hCont_Ψ _hCont_f₂ hf₂_nonneg hΨ_rad_guard
    hX_end_bundle
    hGPA_G₁ hG₁_eq hGrid_1 hCells_G₁_ex hAvoid_1
    hGrid_2 hCells_G₂_ex hAvoid_2

  
  
  
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]
  have hR3_ext : ∀ {a b : R3}, a 0 = b 0 → a 1 = b 1 → a 2 = b 2 → a = b := by
    intro a b h0 h1 h2
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_mkR3 : ∀ {f₀ f₁ f₂ : R3 → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x : R3 => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro f₀ f₁ f₂ hc0 hc1 hc2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simpa using hc0
    · simpa using hc1
    · simpa using hc2
  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| < B} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hNormSq3 : ∀ u : R3, ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
    intro u
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hInner3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring
  have hCompactCube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) (hClosedCube 1) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq0 : (x 0) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx 0)]
    have hsq1 : (x 1) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx 1)]
    have hsq2 : (x 2) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx 2)]
    have hns := hNormSq3 x
    have hnn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hOpenSubClosed1 : openCube3 1 ⊆ closedCube3 1 := fun _ hx i => le_of_lt (hx i)
  have hCube1_sub_int : openCube3 1 ⊆ interior (closedCube3 1) :=
    interior_maximal hOpenSubClosed1 (hOpenCube 1)
  have hZero_in_openCube1 : (0 : R3) ∈ openCube3 1 := by
    intro i; simp
  let mkLin3 (w₀ w₁ w₂ : R3) : R3 →ₗ[ℝ] R3 :=
    { toFun := fun x => BraidClosure.mkR3 (inner ℝ w₀ x) (inner ℝ w₁ x) (inner ℝ w₂ x)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right]
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_smul_right] }
  let mkAff3 (w₀ w₁ w₂ : R3) (d₀ d₁ d₂ : ℝ) : R3 →ᵃ[ℝ] R3 :=
    (mkLin3 w₀ w₁ w₂).toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 d₀ d₁ d₂)
  have hMkAff3_eval : ∀ (w₀ w₁ w₂ : R3) (d₀ d₁ d₂ : ℝ) (x : R3),
      (mkAff3 w₀ w₁ w₂ d₀ d₁ d₂ x) 0 = inner ℝ w₀ x + d₀ ∧
      (mkAff3 w₀ w₁ w₂ d₀ d₁ d₂ x) 1 = inner ℝ w₁ x + d₁ ∧
      (mkAff3 w₀ w₁ w₂ d₀ d₁ d₂ x) 2 = inner ℝ w₂ x + d₂ := by
    intro w₀ w₁ w₂ d₀ d₁ d₂ x
    change (mkLin3 w₀ w₁ w₂ x + BraidClosure.mkR3 d₀ d₁ d₂) 0 = _ ∧
      (mkLin3 w₀ w₁ w₂ x + BraidClosure.mkR3 d₀ d₁ d₂) 1 = _ ∧
      (mkLin3 w₀ w₁ w₂ x + BraidClosure.mkR3 d₀ d₁ d₂) 2 = _
    simp [mkLin3, BraidClosure.mkR3]

  
  
  
  let disInt : PolyCell3 → PolyCell3 → Prop :=
    fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))
  have hPW_iff : ∀ L : List PolyCell3,
      List.Pairwise disInt L ↔
        ∀ i j : Fin L.length, i ≠ j →
          Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j])) := by
    intro L
    rw [List.pairwise_iff_getElem]
    constructor
    · intro hPW i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hPW i.val j.val i.isLt j.isLt hlt
      · exact (hPW j.val i.val j.isLt i.isLt hgt).symm
    · intro h i j hi hj hlt
      exact h ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ne_of_lt hlt)

  have hPA_to_PLHomeo : ∀ φ : R3 → R3,
      IsPiecewiseAffineMapOn (closedCube3 1) φ →
      Set.InjOn φ (closedCube3 1) →
      ∃ φ_inv : R3 → R3, IsPLHomeoOn (closedCube3 1) (φ '' closedCube3 1) φ φ_inv := by
    intro φ hPA hInj
    obtain ⟨hCont, cells, hPart, hAff⟩ := hPA
    let X : Set R3 := closedCube3 1
    let Y : Set R3 := φ '' X
    have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hCompactCube1
    let ev : ↥X ≃ ↥Y := hInj.bijOn_image.equiv φ
    have hCont_ev : Continuous ev :=
      (continuousOn_iff_continuous_domRestrict.mp hCont).subtype_mk
        (fun x => Set.mem_image_of_mem φ x.2)
    let hHomeo : ↥X ≃ₜ ↥Y := Continuous.homeoOfEquivCompactToT2 hCont_ev
    let φ_inv : R3 → R3 := fun y => if hy : y ∈ Y then (hHomeo.symm ⟨y, hy⟩).1 else 0
    have hLeft : ∀ x ∈ X, φ_inv (φ x) = x := by
      intro x hx
      have hy : φ x ∈ Y := Set.mem_image_of_mem φ hx
      dsimp [φ_inv]
      rw [dite_eq_left_of_eq_true (eq_true hy)]
      exact congrArg Subtype.val (hHomeo.symm_apply_apply ⟨x, hx⟩)
    have hRight : ∀ y ∈ Y, φ (φ_inv y) = y := by
      intro y hy
      dsimp [φ_inv]
      rw [dite_eq_left_of_eq_true (eq_true hy)]
      exact congrArg Subtype.val (hHomeo.apply_symm_apply ⟨y, hy⟩)
    have hMaps_inv : Set.MapsTo φ_inv Y X := by
      intro y hy
      dsimp [φ_inv]
      rw [dite_eq_left_of_eq_true (eq_true hy)]
      exact (hHomeo.symm ⟨y, hy⟩).2
    have hCont_inv : ContinuousOn φ_inv Y := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq_res : Y.domRestrict φ_inv = fun q : ↥Y => (hHomeo.symm q).1 := by
        ext ⟨y, hy⟩
        dsimp [Set.domRestrict, φ_inv]
        rw [dite_eq_left_of_eq_true (eq_true hy)]
      rw [hEq_res]
      exact continuous_subtype_val.comp hHomeo.continuous_symm
    have hCellInv : ∀ H ∈ cells, ∃ (K : PolyCell3) (B : R3 →ᵃ[ℝ] R3),
        polyCellSet K = φ '' polyCellSet H ∧
        interior (polyCellSet K) = φ '' interior (polyCellSet H) ∧
        (interior (polyCellSet K)).Nonempty ∧
        Set.EqOn φ_inv B (polyCellSet K) := by
      intro H hH
      obtain ⟨A, hEqA⟩ := hAff H hH
      have hSub_HX : polyCellSet H ⊆ X := by
        intro x hx
        change x ∈ closedCube3 1
        rw [hPart.2.2]
        exact ⟨H, hH, hx⟩
      obtain ⟨x₀, hx₀_int⟩ := hPart.1 H hH
      obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
      have hInj_lin : Function.Injective A.linear := by
        intro u v huv
        by_contra hne
        have hdiff_ne : u - v ≠ 0 := sub_ne_zero.mpr hne
        have hn_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr hdiff_ne
        let t : ℝ := r / (2 * ‖u - v‖)
        have ht_pos : 0 < t := div_pos hr_pos (by linarith)
        let x₁ : R3 := x₀ + t • (u - v)
        have hx₁_H : x₁ ∈ polyCellSet H := by
          apply interior_subset; apply hBall
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hcalc : r / (2 * ‖u - v‖) * ‖u - v‖ = r / 2 := by field_simp [ne_of_gt hn_pos]
          linarith
        have hx₀_H : x₀ ∈ polyCellSet H := interior_subset hx₀_int
        have hAx₁ : A x₁ = A x₀ := by
          have hvadd := A.map_vadd x₀ (t • (u - v))
          have hlin0 : A.linear (t • (u - v)) = 0 := by
            rw [map_smul, map_sub, huv, sub_self, smul_zero]
          simpa [x₁, vadd_eq_add, add_comm, hlin0] using hvadd
        have hφ_eq : φ x₁ = φ x₀ := by rw [hEqA hx₁_H, hEqA hx₀_H, hAx₁]
        have hx_eq : x₁ = x₀ := hInj (hSub_HX hx₁_H) (hSub_HX hx₀_H) hφ_eq
        have hsmul0 : t • (u - v) = 0 := by
          have := congrArg (fun z => z - x₀) hx_eq
          simpa [x₁] using this
        exact (smul_eq_zero.mp hsmul0).elim (ne_of_gt ht_pos) hdiff_ne
      let eL : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo A.linear hInj_lin
      let B : R3 →ᵃ[ℝ] R3 :=
        eL.symm.toLinearMap.toAffineMap + AffineMap.const ℝ R3 (- eL.symm (A 0))
      have hA_decomp : ∀ x : R3, A x = eL x + A 0 := by
        intro x
        have hv := A.map_vadd 0 x
        simpa [eL, vadd_eq_add] using hv
      have hBA : ∀ x : R3, B (A x) = x := by
        intro x
        change eL.symm (A x) + (- eL.symm (A 0)) = x
        rw [hA_decomp x, map_add, eL.symm_apply_apply, add_neg_cancel_right]
      have hAB : ∀ y : R3, A (B y) = y := by
        intro y
        rw [hA_decomp (B y)]
        change eL (eL.symm y + (- eL.symm (A 0))) + A 0 = y
        rw [map_add, map_neg, eL.apply_symm_apply, eL.apply_symm_apply, neg_add_cancel_right]
      let hHomeoA : R3 ≃ₜ R3 :=
        { toFun := A
          invFun := B
          left_inv := hBA
          right_inv := hAB
          continuous_toFun := A.continuous_of_finiteDimensional
          continuous_invFun := B.continuous_of_finiteDimensional }
      let K : PolyCell3 := H.map (fun q => (LinearMap.adjoint B.linear q.1, q.2 - inner ℝ q.1 (B 0)))
      have hB_decomp : ∀ y : R3, B y = B.linear y + B 0 := by
        intro y
        have hv := B.map_vadd 0 y
        simpa [vadd_eq_add] using hv
      have hK_eq_A : polyCellSet K = A '' polyCellSet H := by
        ext y
        simp only [polyCellSet, K, List.mem_map, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · intro hyK
          refine ⟨B y, fun q hq => ?_, hAB y⟩
          have h1 := hyK q hq
          rw [LinearMap.adjoint_inner_left] at h1
          have h2 : inner ℝ q.1 (B y) = inner ℝ q.1 (B.linear y) + inner ℝ q.1 (B 0) := by
            rw [hB_decomp y, inner_add_right]
          linarith
        · rintro ⟨x, hxH, rfl⟩ q hq
          rw [LinearMap.adjoint_inner_left]
          have h1 := hxH q hq
          have h2 : inner ℝ q.1 (B (A x)) = inner ℝ q.1 (B.linear (A x)) + inner ℝ q.1 (B 0) := by
            rw [hB_decomp (A x), inner_add_right]
          rw [hBA x] at h2
          linarith
      have hA_eq_φ : A '' polyCellSet H = φ '' polyCellSet H :=
        Set.image_congr hEqA.symm
      have hK_eq : polyCellSet K = φ '' polyCellSet H := hK_eq_A.trans hA_eq_φ
      have hInt_eq : interior (polyCellSet K) = φ '' interior (polyCellSet H) := by
        rw [hK_eq_A]
        change interior (hHomeoA '' polyCellSet H) = φ '' interior (polyCellSet H)
        rw [← hHomeoA.image_interior]
        exact Set.image_congr ((hEqA.mono interior_subset).symm)
      refine ⟨K, B, hK_eq, hInt_eq, ?_, ?_⟩
      · rw [hInt_eq]; exact ⟨φ x₀, Set.mem_image_of_mem φ hx₀_int⟩
      · intro y hyK
        rw [hK_eq] at hyK
        rcases hyK with ⟨x, hxH, rfl⟩
        rw [hLeft x (hSub_HX hxH), hEqA hxH, hBA x]
    let cells_Y : List PolyCell3 := cells.attach.map (fun ⟨H, hH⟩ => Classical.choose (hCellInv H hH))
    refine ⟨φ_inv, ⟨hCont, cells, hPart, hAff⟩, ⟨hCont_inv, cells_Y, ?_, ?_⟩,
      Set.mapsTo_image φ X, hMaps_inv, hLeft, hRight⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro K hK
        rcases List.mem_map.mp hK with ⟨⟨H, hH⟩, _, rfl⟩
        exact (Classical.choose_spec (hCellInv H hH)).choose_spec.2.2.1
      · rw [← hPW_iff]
        rw [List.pairwise_map]
        have hPW_cells := (hPW_iff cells).mpr hPart.2.1
        rw [List.pairwise_iff_getElem] at hPW_cells ⊢
        intro i j hi hj hlt
        simp only [List.length_attach] at hi hj
        have hHi : cells[i] ∈ cells := List.getElem_mem hi
        have hHj : cells[j] ∈ cells := List.getElem_mem hj
        have hSpec_i := (Classical.choose_spec (hCellInv cells[i] hHi)).choose_spec
        have hSpec_j := (Classical.choose_spec (hCellInv cells[j] hHj)).choose_spec
        dsimp [disInt]
        simp only [List.getElem_attach]
        rw [hSpec_i.2.1, hSpec_j.2.1]
        refine Set.disjoint_left.mpr ?_
        rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
        have hx₁X : x₁ ∈ X := by
          change x₁ ∈ closedCube3 1; rw [hPart.2.2]; exact ⟨cells[i], hHi, interior_subset hx₁⟩
        have hx₂X : x₂ ∈ X := by
          change x₂ ∈ closedCube3 1; rw [hPart.2.2]; exact ⟨cells[j], hHj, interior_subset hx₂⟩
        have hxeq : x₁ = x₂ := hInj hx₁X hx₂X heq.symm
        subst hxeq
        exact Set.disjoint_left.mp (hPW_cells i j hi hj hlt) hx₁ hx₂
      · ext y
        constructor
        · rintro ⟨x, hxX, rfl⟩
          change x ∈ closedCube3 1 at hxX
          rw [hPart.2.2] at hxX
          rcases hxX with ⟨H, hH, hxH⟩
          refine ⟨Classical.choose (hCellInv H hH), ?_, ?_⟩
          · exact List.mem_map.mpr ⟨⟨H, hH⟩, List.mem_attach _ _, rfl⟩
          · rw [(Classical.choose_spec (hCellInv H hH)).choose_spec.1]
            exact Set.mem_image_of_mem φ hxH
        · rintro ⟨K, hK, hyK⟩
          rcases List.mem_map.mp hK with ⟨⟨H, hH⟩, _, rfl⟩
          rw [(Classical.choose_spec (hCellInv H hH)).choose_spec.1] at hyK
          rcases hyK with ⟨x, hxH, rfl⟩
          refine ⟨x, ?_, rfl⟩
          change x ∈ closedCube3 1
          rw [hPart.2.2]
          exact ⟨H, hH, hxH⟩
    · intro K hK
      rcases List.mem_map.mp hK with ⟨⟨H, hH⟩, _, rfl⟩
      exact ⟨Classical.choose (Classical.choose_spec (hCellInv H hH)),
        (Classical.choose_spec (hCellInv H hH)).choose_spec.2.2.2⟩

  
  
  
  have hStrictOnInt : ∀ {S : Set R3} {x₀ : R3} {v : R3} {b : ℝ},
      x₀ ∈ interior S → v ≠ 0 →
      ((∀ x ∈ S, inner ℝ v x ≤ b) → inner ℝ v x₀ < b) ∧
      ((∀ x ∈ S, b ≤ inner ℝ v x) → b < inner ℝ v x₀) := by
    intro S x₀ v b hx₀ hv
    obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have ht_pos : 0 < r / (2 * ‖v‖) := div_pos hr_pos (by linarith)
    constructor
    · intro hle
      let z : R3 := x₀ + (r / (2 * ‖v‖)) • v
      have hz_mem : z ∈ S := by
        apply interior_subset; apply hBall
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hcalc : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [ne_of_gt hv_pos]
        linarith
      have hz_le := hle z hz_mem
      have hiz : inner ℝ v z = inner ℝ v x₀ + (r / (2 * ‖v‖)) * ‖v‖ ^ 2 := by
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hpos_term : 0 < (r / (2 * ‖v‖)) * ‖v‖ ^ 2 := mul_pos ht_pos (pow_pos hv_pos 2)
      linarith
    · intro hge
      let z : R3 := x₀ - (r / (2 * ‖v‖)) • v
      have hz_mem : z ∈ S := by
        apply interior_subset; apply hBall
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hcalc : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [ne_of_gt hv_pos]
        linarith
      have hz_ge := hge z hz_mem
      have hiz : inner ℝ v z = inner ℝ v x₀ - (r / (2 * ‖v‖)) * ‖v‖ ^ 2 := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hpos_term : 0 < (r / (2 * ‖v‖)) * ‖v‖ ^ 2 := mul_pos ht_pos (pow_pos hv_pos 2)
      linarith

  let ax₀ : R3 := BraidClosure.mkR3 1 0 0
  let ax₁ : R3 := BraidClosure.mkR3 0 1 0
  let ax₂ : R3 := BraidClosure.mkR3 0 0 1
  let cubeCell1 : PolyCell3 :=
    [(ax₀, 1), (-ax₀, 1), (ax₁, 1), (-ax₁, 1), (ax₂, 1), (-ax₂, 1)]
  have hCubeEq : polyCellSet cubeCell1 = closedCube3 1 := by
    ext x
    simp only [polyCellSet, cubeCell1, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedCube3, Set.mem_ofPred_eq, inner_neg_left]
    have hi0 : inner ℝ ax₀ x = x 0 := by rw [hInner3]; simp [ax₀, BraidClosure.mkR3]
    have hi1 : inner ℝ ax₁ x = x 1 := by rw [hInner3]; simp [ax₁, BraidClosure.mkR3]
    have hi2 : inner ℝ ax₂ x = x 2 := by rw [hInner3]; simp [ax₂, BraidClosure.mkR3]
    rw [hi0, hi1, hi2]
    constructor
    · rintro ⟨h0p, h0m, h1p, h1m, h2p, h2m⟩ i
      fin_cases i
      · change |x 0| ≤ 1; exact abs_le.mpr ⟨by linarith, h0p⟩
      · change |x 1| ≤ 1; exact abs_le.mpr ⟨by linarith, h1p⟩
      · change |x 2| ≤ 1; exact abs_le.mpr ⟨by linarith, h2p⟩
    · intro h
      have h0 := abs_le.mp (h 0)
      have h1 := abs_le.mp (h 1)
      have h2 := abs_le.mp (h 2)
      exact ⟨h0.2, by linarith, h1.2, by linarith, h2.2, by linarith⟩
  have hPart1 : IsPolyCellPartition (closedCube3 1) [cubeCell1] := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      simp only [List.mem_singleton] at hH; subst hH
      rw [hCubeEq]
      exact ⟨0, hCube1_sub_int hZero_in_openCube1⟩
    · intro i j hij
      have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
      exact absurd (Fin.ext (hi0.trans hj0.symm)) hij
    · ext x; simp [hCubeEq]

  have hSplitCube : ∀ ps : List (R3 × ℝ),
      IsPolyCellPartition (closedCube3 1) (ocSplitPolyCellsMany ps [cubeCell1]) ∧
      ∀ Q ∈ ocSplitPolyCellsMany ps [cubeCell1],
        polyCellSet Q ⊆ closedCube3 1 ∧
        ∀ q ∈ ps, q.1 ≠ 0 →
          (∀ x ∈ polyCellSet Q, inner ℝ q.1 x ≤ q.2) ∨
          (∀ x ∈ polyCellSet Q, q.2 ≤ inner ℝ q.1 x) := by
    have hPolyAppend : ∀ H₁ H₂ : PolyCell3,
        polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
      intro H₁ H₂; ext x
      simp only [polyCellSet, List.mem_append, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun h => ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩,
        fun ⟨h1, h2⟩ q hq => hq.elim (h1 q) (h2 q)⟩
    have hSplitOneCell : ∀ (q : R3 × ℝ) (H : PolyCell3),
        (interior (polyCellSet H)).Nonempty →
        (∀ Q ∈ ocSplitPolyCellByPlane q H, (interior (polyCellSet Q)).Nonempty) ∧
        List.Pairwise disInt (ocSplitPolyCellByPlane q H) ∧
        polyCellSet H = {x : R3 | ∃ Q ∈ ocSplitPolyCellByPlane q H, x ∈ polyCellSet Q} ∧
        (∀ Q ∈ ocSplitPolyCellByPlane q H, polyCellSet Q ⊆ polyCellSet H ∧
          (q.1 ≠ 0 →
            (∀ x ∈ polyCellSet Q, inner ℝ q.1 x ≤ q.2) ∨
            (∀ x ∈ polyCellSet Q, q.2 ≤ inner ℝ q.1 x))) := by
      intro q H hIntH
      dsimp only [ocSplitPolyCellByPlane]
      by_cases hq0 : @decide (q.1 = 0) (Classical.propDecidable _) = true
      · have hq_zero : q.1 = 0 := @of_decide_eq_true (q.1 = 0) (Classical.propDecidable _) hq0
        rw [ite_eq_left_iff.mpr (fun h => absurd hq0 h)]
        refine ⟨?_, List.pairwise_singleton disInt H, ?_, ?_⟩
        · intro Q hQ; simp only [List.mem_singleton] at hQ; subst hQ; exact hIntH
        · ext x; simp
        · intro Q hQ; simp only [List.mem_singleton] at hQ; subst hQ
          exact ⟨Set.Subset.rfl, fun hne => absurd hq_zero hne⟩
      · have hq_ne : q.1 ≠ 0 :=
          @of_decide_eq_false (q.1 = 0) (Classical.propDecidable _) (Bool.eq_false_iff.mpr hq0)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hq0)]
        let Hp : PolyCell3 := H ++ [q]
        let Hm : PolyCell3 := H ++ [(-q.1, -q.2)]
        have hHp_set : polyCellSet Hp = polyCellSet H ∩ {x : R3 | inner ℝ q.1 x ≤ q.2} := by
          rw [hPolyAppend]; ext x; simp [polyCellSet]
        have hHm_set : polyCellSet Hm = polyCellSet H ∩ {x : R3 | q.2 ≤ inner ℝ q.1 x} := by
          rw [hPolyAppend]; ext x; simp only [polyCellSet, List.mem_singleton, forall_eq,
            Set.mem_inter_iff, Set.mem_ofPred_eq, inner_neg_left]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩⟩
        have hCont_q : Continuous (fun x : R3 => inner ℝ q.1 x) :=
          continuous_const.inner continuous_id
        have hSubHp : interior (polyCellSet H) ∩ {u : R3 | inner ℝ q.1 u < q.2} ⊆
            polyCellSet Hp := by
          intro u hu; rw [hHp_set]
          exact ⟨interior_subset hu.1, show inner ℝ q.1 u ≤ q.2 from le_of_lt hu.2⟩
        have hSubHm : interior (polyCellSet H) ∩ {u : R3 | q.2 < inner ℝ q.1 u} ⊆
            polyCellSet Hm := by
          intro u hu; rw [hHm_set]
          exact ⟨interior_subset hu.1, show q.2 ≤ inner ℝ q.1 u from le_of_lt hu.2⟩
        have hOpenIntLt : interior (polyCellSet H) ∩ {u : R3 | inner ℝ q.1 u < q.2} ⊆
            interior (polyCellSet Hp) :=
          interior_maximal hSubHp (isOpen_interior.inter (isOpen_lt hCont_q continuous_const))
        have hOpenIntGt : interior (polyCellSet H) ∩ {u : R3 | q.2 < inner ℝ q.1 u} ⊆
            interior (polyCellSet Hm) :=
          interior_maximal hSubHm (isOpen_interior.inter (isOpen_lt continuous_const hCont_q))
        have hDisj_pm : disInt Hp Hm := by
          refine Set.disjoint_left.mpr ?_
          intro x hx_p hx_m
          have hlt1 : inner ℝ q.1 x < q.2 :=
            (hStrictOnInt hx_p hq_ne).1 (fun z hz => by rw [hHp_set] at hz; exact hz.2)
          have hlt2 : q.2 < inner ℝ q.1 x :=
            (hStrictOnInt hx_m hq_ne).2 (fun z hz => by rw [hHm_set] at hz; exact hz.2)
          linarith
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro Q hQ
          exact @of_decide_eq_true (interior (polyCellSet Q)).Nonempty
            (Classical.propDecidable _) (List.mem_filter.mp hQ).2
        · apply List.Pairwise.filter
          rw [List.pairwise_cons]
          exact ⟨fun Q hQ => by simp only [List.mem_singleton] at hQ; subst hQ; exact hDisj_pm,
            List.pairwise_singleton disInt Hm⟩
        · ext x
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro hxH
            obtain ⟨x₀, hx₀_int⟩ := hIntH
            obtain ⟨r₀, hr₀_pos, hBall₀⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
            have hComboInt : ∀ t : ℝ, 0 < t → t < 1 →
                (1 - t) • x + t • x₀ ∈ interior (polyCellSet H) := by
              intro t ht0 _ht1
              let xt := (1 - t) • x + t • x₀
              have htr_pos : 0 < t * r₀ := mul_pos ht0 hr₀_pos
              refine interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self htr_pos)
              intro z hz r hr_mem
              let w : R3 := x₀ + t⁻¹ • (z - xt)
              have hw_mem : w ∈ polyCellSet H := by
                apply interior_subset; apply hBall₀
                rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                  Real.norm_of_nonneg (le_of_lt (inv_pos.mpr ht0))]
                have hzn : ‖z - xt‖ < t * r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
                calc t⁻¹ * ‖z - xt‖ < t⁻¹ * (t * r₀) := mul_lt_mul_of_pos_left hzn (inv_pos.mpr ht0)
                  _ = r₀ := inv_mul_cancel_left₀ (ne_of_gt ht0) r₀
              have hz_eq : z = (1 - t) • x + t • w := by
                dsimp [w, xt]
                rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt ht0), one_smul]
                abel
              rw [hz_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
              have hqx := hxH r hr_mem
              have hqw := hw_mem r hr_mem
              nlinarith
            rcases lt_trichotomy (inner ℝ q.1 x) q.2 with hlt | heq | hgt
            · let D : ℝ := |inner ℝ q.1 x₀ - inner ℝ q.1 x| + 1
              have hD_pos : 0 < D := by positivity
              let t : ℝ := min (1 / 2) ((q.2 - inner ℝ q.1 x) / (2 * D))
              have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
              have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
              let xt := (1 - t) • x + t • x₀
              have hxt_intH : xt ∈ interior (polyCellSet H) := hComboInt t ht0 ht1
              have hxt_lt : inner ℝ q.1 xt < q.2 := by
                dsimp [xt]
                rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
                have htle : t ≤ (q.2 - inner ℝ q.1 x) / (2 * D) := min_le_right _ _
                have htd : t * (2 * D) ≤ q.2 - inner ℝ q.1 x := (le_div_iff₀ (by linarith)).mp htle
                have hdiff_le : inner ℝ q.1 x₀ - inner ℝ q.1 x ≤ D := by
                  dsimp [D]; linarith [le_abs_self (inner ℝ q.1 x₀ - inner ℝ q.1 x)]
                have : (1 - t) * inner ℝ q.1 x + t * inner ℝ q.1 x₀ =
                    inner ℝ q.1 x + t * (inner ℝ q.1 x₀ - inner ℝ q.1 x) := by ring
                nlinarith
              have hxt_intHp : xt ∈ interior (polyCellSet Hp) := hOpenIntLt ⟨hxt_intH, hxt_lt⟩
              refine ⟨Hp, List.mem_filter.mpr ⟨by simp [Hp],
                @decide_eq_true _ (Classical.propDecidable _) ⟨xt, hxt_intHp⟩⟩, ?_⟩
              rw [hHp_set]; exact ⟨hxH, le_of_lt hlt⟩
            · rcases lt_trichotomy (inner ℝ q.1 x₀) q.2 with hlt0 | heq0 | hgt0
              · have hx₀_intHp : x₀ ∈ interior (polyCellSet Hp) := hOpenIntLt ⟨hx₀_int, hlt0⟩
                refine ⟨Hp, List.mem_filter.mpr ⟨by simp [Hp],
                  @decide_eq_true _ (Classical.propDecidable _) ⟨x₀, hx₀_intHp⟩⟩, ?_⟩
                rw [hHp_set]; exact ⟨hxH, le_of_eq heq⟩
              · have hv_pos : 0 < ‖q.1‖ := norm_pos_iff.mpr hq_ne
                have hs_pos : 0 < r₀ / (2 * ‖q.1‖) := div_pos hr₀_pos (by linarith)
                let x' : R3 := x₀ - (r₀ / (2 * ‖q.1‖)) • q.1
                have hx'_intH : x' ∈ interior (polyCellSet H) := by
                  apply hBall₀
                  rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
                    Real.norm_of_nonneg (le_of_lt hs_pos)]
                  have hcalc : r₀ / (2 * ‖q.1‖) * ‖q.1‖ = r₀ / 2 := by field_simp [ne_of_gt hv_pos]
                  linarith
                have hx'_lt : inner ℝ q.1 x' < q.2 := by
                  dsimp [x']
                  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, heq0]
                  have : 0 < (r₀ / (2 * ‖q.1‖)) * ‖q.1‖ ^ 2 := mul_pos hs_pos (pow_pos hv_pos 2)
                  linarith
                have hx'_intHp : x' ∈ interior (polyCellSet Hp) := hOpenIntLt ⟨hx'_intH, hx'_lt⟩
                refine ⟨Hp, List.mem_filter.mpr ⟨by simp [Hp],
                  @decide_eq_true _ (Classical.propDecidable _) ⟨x', hx'_intHp⟩⟩, ?_⟩
                rw [hHp_set]; exact ⟨hxH, le_of_eq heq⟩
              · have hx₀_intHm : x₀ ∈ interior (polyCellSet Hm) := hOpenIntGt ⟨hx₀_int, hgt0⟩
                refine ⟨Hm, List.mem_filter.mpr ⟨by simp [Hm],
                  @decide_eq_true _ (Classical.propDecidable _) ⟨x₀, hx₀_intHm⟩⟩, ?_⟩
                rw [hHm_set]; exact ⟨hxH, le_of_eq heq.symm⟩
            · let D : ℝ := |inner ℝ q.1 x - inner ℝ q.1 x₀| + 1
              have hD_pos : 0 < D := by positivity
              let t : ℝ := min (1 / 2) ((inner ℝ q.1 x - q.2) / (2 * D))
              have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
              have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
              let xt := (1 - t) • x + t • x₀
              have hxt_intH : xt ∈ interior (polyCellSet H) := hComboInt t ht0 ht1
              have hxt_gt : q.2 < inner ℝ q.1 xt := by
                dsimp [xt]
                rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
                have htle : t ≤ (inner ℝ q.1 x - q.2) / (2 * D) := min_le_right _ _
                have htd : t * (2 * D) ≤ inner ℝ q.1 x - q.2 := (le_div_iff₀ (by linarith)).mp htle
                have hdiff_le : inner ℝ q.1 x - inner ℝ q.1 x₀ ≤ D := by
                  dsimp [D]; linarith [le_abs_self (inner ℝ q.1 x - inner ℝ q.1 x₀)]
                have : (1 - t) * inner ℝ q.1 x + t * inner ℝ q.1 x₀ =
                    inner ℝ q.1 x - t * (inner ℝ q.1 x - inner ℝ q.1 x₀) := by ring
                nlinarith
              have hxt_intHm : xt ∈ interior (polyCellSet Hm) := hOpenIntGt ⟨hxt_intH, hxt_gt⟩
              refine ⟨Hm, List.mem_filter.mpr ⟨by simp [Hm],
                @decide_eq_true _ (Classical.propDecidable _) ⟨xt, hxt_intHm⟩⟩, ?_⟩
              rw [hHm_set]; exact ⟨hxH, le_of_lt hgt⟩
          · rintro ⟨Q, hQ, hxQ⟩
            have hmem := (List.mem_filter.mp hQ).1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl
            · rw [hHp_set] at hxQ; exact hxQ.1
            · rw [hHm_set] at hxQ; exact hxQ.1
        · intro Q hQ
          have hmem := (List.mem_filter.mp hQ).1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · refine ⟨fun x hx => by rw [hHp_set] at hx; exact hx.1,
              fun _ => Or.inl (fun x hx => by rw [hHp_set] at hx; exact hx.2)⟩
          · refine ⟨fun x hx => by rw [hHm_set] at hx; exact hx.1,
              fun _ => Or.inr (fun x hx => by rw [hHm_set] at hx; exact hx.2)⟩
    have hSplitList : ∀ (q : R3 × ℝ) (cells : List PolyCell3),
        (∀ H ∈ cells, (interior (polyCellSet H)).Nonempty) →
        List.Pairwise disInt cells →
        (∀ Q ∈ ocSplitPolyCellsList q cells, (interior (polyCellSet Q)).Nonempty) ∧
        List.Pairwise disInt (ocSplitPolyCellsList q cells) ∧
        {x : R3 | ∃ H ∈ cells, x ∈ polyCellSet H} =
          {x : R3 | ∃ Q ∈ ocSplitPolyCellsList q cells, x ∈ polyCellSet Q} ∧
        (∀ Q ∈ ocSplitPolyCellsList q cells,
          (∃ H ∈ cells, polyCellSet Q ⊆ polyCellSet H) ∧
          (q.1 ≠ 0 →
            (∀ x ∈ polyCellSet Q, inner ℝ q.1 x ≤ q.2) ∨
            (∀ x ∈ polyCellSet Q, q.2 ≤ inner ℝ q.1 x))) := by
      intro q cells
      induction cells with
      | nil =>
        intro _ _; simp [ocSplitPolyCellsList]
      | cons H rest ih =>
        intro hInt hPW
        rw [List.pairwise_cons] at hPW
        have hOne := hSplitOneCell q H (hInt H List.mem_cons_self)
        have hRest := ih (fun H' hH' => hInt H' (List.mem_cons_of_mem _ hH')) hPW.2
        dsimp only [ocSplitPolyCellsList]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro Q hQ
          rcases List.mem_append.mp hQ with h1 | h2
          · exact hOne.1 Q h1
          · exact hRest.1 Q h2
        · rw [List.pairwise_append]
          refine ⟨hOne.2.1, hRest.2.1, fun Q₁ hQ₁ Q₂ hQ₂ => ?_⟩
          have hSub₁ := (hOne.2.2.2 Q₁ hQ₁).1
          obtain ⟨H₂, hH₂, hSub₂⟩ := (hRest.2.2.2 Q₂ hQ₂).1
          exact (hPW.1 H₂ hH₂).mono (interior_mono hSub₁) (interior_mono hSub₂)
        · ext x
          simp only [List.mem_cons, List.mem_append, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨H', rfl | hH', hx⟩
            · rw [hOne.2.2.1] at hx; rcases hx with ⟨Q, hQ, hxQ⟩; exact ⟨Q, Or.inl hQ, hxQ⟩
            · have hx' : x ∈ {z : R3 | ∃ H'' ∈ rest, z ∈ polyCellSet H''} := ⟨H', hH', hx⟩
              rw [hRest.2.2.1] at hx'; rcases hx' with ⟨Q, hQ, hxQ⟩; exact ⟨Q, Or.inr hQ, hxQ⟩
          · rintro ⟨Q, hQ₁ | hQ₂, hxQ⟩
            · refine ⟨H, Or.inl rfl, (hOne.2.2.2 Q hQ₁).1 hxQ⟩
            · obtain ⟨H₂, hH₂, hSub₂⟩ := (hRest.2.2.2 Q hQ₂).1
              exact ⟨H₂, Or.inr hH₂, hSub₂ hxQ⟩
        · intro Q hQ
          rcases List.mem_append.mp hQ with h1 | h2
          · exact ⟨⟨H, List.mem_cons_self, (hOne.2.2.2 Q h1).1⟩, (hOne.2.2.2 Q h1).2⟩
          · obtain ⟨⟨H₂, hH₂, hSub₂⟩, hp₂⟩ := hRest.2.2.2 Q h2
            exact ⟨⟨H₂, List.mem_cons_of_mem _ hH₂, hSub₂⟩, hp₂⟩
    have hSplitManyGen : ∀ (ps : List (R3 × ℝ)) (X : Set R3) (cells : List PolyCell3),
        IsPolyCellPartition X cells →
        IsPolyCellPartition X (ocSplitPolyCellsMany ps cells) ∧
        ∀ Q ∈ ocSplitPolyCellsMany ps cells,
          (∃ H ∈ cells, polyCellSet Q ⊆ polyCellSet H) ∧
          ∀ q ∈ ps, q.1 ≠ 0 →
            (∀ x ∈ polyCellSet Q, inner ℝ q.1 x ≤ q.2) ∨
            (∀ x ∈ polyCellSet Q, q.2 ≤ inner ℝ q.1 x) := by
      intro ps
      induction ps with
      | nil =>
        intro X cells hPart
        exact ⟨hPart, fun Q hQ => ⟨⟨Q, hQ, Set.Subset.rfl⟩, fun _ hq => absurd hq List.not_mem_nil⟩⟩
      | cons q ps_rest ih =>
        intro X cells hPart
        have hStep := hSplitList q cells hPart.1 ((hPW_iff cells).mpr hPart.2.1)
        have hPart' : IsPolyCellPartition X (ocSplitPolyCellsList q cells) :=
          ⟨hStep.1, (hPW_iff _).mp hStep.2.1, hPart.2.2.trans hStep.2.2.1⟩
        obtain ⟨hPartMany, hPropsMany⟩ := ih X (ocSplitPolyCellsList q cells) hPart'
        dsimp only [ocSplitPolyCellsMany]
        refine ⟨hPartMany, fun Q hQ => ?_⟩
        obtain ⟨⟨Q₀, hQ₀, hSub₀⟩, hRestPlanes⟩ := hPropsMany Q hQ
        obtain ⟨⟨H₀, hH₀, hSubH₀⟩, hp₀⟩ := hStep.2.2.2 Q₀ hQ₀
        refine ⟨⟨H₀, hH₀, hSub₀.trans hSubH₀⟩, ?_⟩
        intro r hr hr_ne
        rcases List.mem_cons.mp hr with rfl | hr_rest
        · rcases hp₀ hr_ne with hle | hge
          · exact Or.inl (fun x hx => hle x (hSub₀ hx))
          · exact Or.inr (fun x hx => hge x (hSub₀ hx))
        · exact hRestPlanes r hr_rest hr_ne
    intro ps
    obtain ⟨hPM, hSubM⟩ := hSplitManyGen ps (closedCube3 1) [cubeCell1] hPart1
    refine ⟨hPM, fun Q hQ => ?_⟩
    obtain ⟨⟨H₀, hH₀, hSub₀⟩, hPlanes⟩ := hSubM Q hQ
    simp only [List.mem_singleton] at hH₀
    subst hH₀
    rw [hCubeEq] at hSub₀
    exact ⟨hSub₀, hPlanes⟩

  
  
  
  have hGenericSublevelChart :
      ∀ (planes : List (R3 × ℝ)) (c : ℝ) (G : R3 → ℝ)
        (cells_G : List PolyCell3) (V_open : Set R3) (y : R3),
        HasCubeGridPlanes planes R_box 1 →
        Continuous G →
        IsPolyCellPartition Set.univ cells_G →
        (∀ H ∈ cells_G,
          (∃ w d, ∀ x ∈ polyCellSet H, G x = inner ℝ w x + d) ∧
          ∀ q ∈ H, q.1 ≠ 0 → q ∈ planes) →
        (∀ ν ∈ arrRealizable planes R_box, arrRank planes ν = 0 →
          G (arrBary planes R_box ν) ≠ c) →
        IsOpen V_open →
        y ∈ V_open →
        y ∈ openCube3 R_box →
        G y = c →
        V_open ∩ M_K = {z : R3 | z ∈ V_open ∧ G z ≤ c} →
        ∃ (U : Set R3) (φ φ_inv : R3 → R3),
          y ∈ interior U ∧
          IsPLHomeoOn (closedCube3 1) U φ φ_inv ∧
          U ∩ M_K = φ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} := by
    intro planes c G cells_G V_open y hGrid hCont_G hPart_G hCells_G hAvoid
      hOpen_V hy_V hy_box hy_val hVM_eq
    obtain ⟨hArr_refl, hArr_trans, hArr_anti, hArr_pt, hArr_memFace, hArr_subFace,
        hArr_rk, hArr_lt, hArr_nhd, hArr_verts0, hArr_rest⟩ := hArr planes R_box 1 hGrid
    clear hArr_trans hArr_anti hArr_rk hArr_lt hArr_rest

    
    have hFaceSub : ∀ z ∈ closedCube3 R_box, ∀ H ∈ cells_G, z ∈ polyCellSet H →
        arrClosedFace planes R_box (arrPtSign planes z) ⊆ polyCellSet H := by
      intro z _hz_box H hH hz_H x hx_face q hq
      by_cases hq0 : q.1 = 0
      · have hz_q := hz_H q hq
        rw [hq0, inner_zero_left] at hz_q ⊢
        exact hz_q
      · have hq_in : q ∈ planes := (hCells_G H hH).2 q hq hq0
        obtain ⟨idx, hidx, hq_eq⟩ := List.mem_iff_getElem.mp hq_in
        let i : Fin planes.length := ⟨idx, hidx⟩
        have hz_le : inner ℝ (planes[i.val]'i.isLt).1 z ≤ (planes[i.val]'i.isLt).2 := by
          simpa only [i, hq_eq] using hz_H q hq
        have h_ne2 : arrPtSign planes z i ≠ 2 := by
          dsimp [arrPtSign]
          split_ifs with h1 h2
          · decide
          · decide
          · exact False.elim ((lt_or_eq_of_le hz_le).elim h1 h2)
        have hx_le := (hx_face.2 i).1 h_ne2
        simpa only [i, hq_eq] using hx_le

    
    have hy_closed : y ∈ closedCube3 R_box := fun j => le_of_lt (hy_box j)
    let τ_y : ArrSign planes.length := arrPtSign planes y
    have hτ_real : τ_y ∈ arrRealizable planes R_box := (hArr_pt y hy_closed).1
    have hy_rel : y ∈ arrRelInt planes R_box τ_y := (hArr_pt y hy_closed).2
    have hy_face : y ∈ arrClosedFace planes R_box τ_y :=
      (hArr_memFace τ_y hτ_real y hy_closed).mpr (hArr_refl τ_y)
    have hy_univ : y ∈ Set.univ := Set.mem_univ y
    rw [hPart_G.2.2] at hy_univ
    obtain ⟨H₀, hH₀, hy_H₀⟩ := hy_univ
    obtain ⟨⟨w₀, d₀, hG_H₀⟩, _⟩ := hCells_G H₀ hH₀
    obtain ⟨ν, hν_verts0⟩ := (hArr_verts0 τ_y hτ_real).1
    obtain ⟨hν_real, hν_rk, hν_le⟩ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν_verts0
    let x₀ : R3 := arrBary planes R_box ν
    have hx₀_rel : x₀ ∈ arrRelInt planes R_box ν := (hArr_verts0 ν hν_real).2.2.1
    have hx₀_face_ν : x₀ ∈ arrClosedFace planes R_box ν :=
      (hArr_memFace ν hν_real x₀ hx₀_rel.1).mpr (by rw [hx₀_rel.2]; exact hArr_refl ν)
    have hx₀_face : x₀ ∈ arrClosedFace planes R_box τ_y :=
      ((hArr_subFace ν hν_real τ_y hτ_real).mpr hν_le) hx₀_face_ν
    have hx₀_H₀ : x₀ ∈ polyCellSet H₀ :=
      hFaceSub y hy_closed H₀ hH₀ hy_H₀ hx₀_face
    have hdiff_submod : y - x₀ ∈ arrDirSubmod planes τ_y := by
      intro i hi1
      have hy_i := hy_face.2 i
      have hx₀_i := hx₀_face.2 i
      have h12 : τ_y i ≠ 2 := by rw [hi1]; decide
      have h10 : τ_y i ≠ 0 := by rw [hi1]; decide
      have heq_y : inner ℝ (planes[i.val]'i.isLt).1 y = (planes[i.val]'i.isLt).2 :=
        le_antisymm (hy_i.1 h12) (hy_i.2 h10)
      have heq_x₀ : inner ℝ (planes[i.val]'i.isLt).1 x₀ = (planes[i.val]'i.isLt).2 :=
        le_antisymm (hx₀_i.1 h12) (hx₀_i.2 h10)
      rw [inner_sub_right, heq_y, heq_x₀, sub_self]
    have hw₀_diff_ne : inner ℝ w₀ (y - x₀) ≠ 0 := by
      intro h0
      have hGy := hG_H₀ y hy_H₀
      have hGx₀ := hG_H₀ x₀ hx₀_H₀
      have hsub : inner ℝ w₀ (y - x₀) = G y - G x₀ := by
        rw [inner_sub_right, hGy, hGx₀]; ring
      have hGx₀_eq : G x₀ = c := by linarith [hy_val]
      exact hAvoid ν hν_real hν_rk hGx₀_eq
    let s_dir : ℝ := if 0 < inner ℝ w₀ (y - x₀) then 1 else -1
    let v_dir : R3 := s_dir • (y - x₀)
    have hv_dir_submod : v_dir ∈ arrDirSubmod planes τ_y :=
      (arrDirSubmod planes τ_y).smul_mem s_dir hdiff_submod
    have hv_dir_pos_inner : 0 < inner ℝ w₀ v_dir := by
      dsimp [v_dir, s_dir]
      rw [real_inner_smul_right]
      split_ifs with hpos
      · linarith
      · have hlt : inner ℝ w₀ (y - x₀) < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hw₀_diff_ne
        linarith
    have hv_dir_ne : v_dir ≠ 0 := by
      intro h0; rw [h0, inner_zero_right] at hv_dir_pos_inner; linarith
    have hv_dir_norm_pos : 0 < ‖v_dir‖ := norm_pos_iff.mpr hv_dir_ne
    let e₃ : R3 := ‖v_dir‖⁻¹ • v_dir
    have he₃_submod : e₃ ∈ arrDirSubmod planes τ_y :=
      (arrDirSubmod planes τ_y).smul_mem ‖v_dir‖⁻¹ hv_dir_submod
    have he₃_norm : ‖e₃‖ = 1 := by
      dsimp [e₃]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv_dir_norm_pos)),
        inv_mul_cancel₀ (ne_of_gt hv_dir_norm_pos)]
    let α : ℝ := inner ℝ w₀ e₃
    have hα_pos : 0 < α := by
      dsimp [α, e₃]
      rw [real_inner_smul_right]
      exact mul_pos (inv_pos.mpr hv_dir_norm_pos) hv_dir_pos_inner

    
    have hCross_orth1 : ∀ a b : R3, inner ℝ (crossR3 a b) a = 0 := by
      intro a b; rw [hInner3]; dsimp [crossR3]; rw [hMk0, hMk1, hMk2]; ring
    have hCross_orth2 : ∀ a b : R3, inner ℝ (crossR3 a b) b = 0 := by
      intro a b; rw [hInner3]; dsimp [crossR3]; rw [hMk0, hMk1, hMk2]; ring
    have hCross_lagrange : ∀ a b : R3,
        ‖crossR3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 := by
      intro a b
      rw [hNormSq3, hNormSq3, hNormSq3, hInner3]
      dsimp [crossR3]; rw [hMk0, hMk1, hMk2]; ring
    let u₀ : R3 := if |e₃ 0| ≤ 1 / 2 then ax₀ else ax₁
    let v₁ : R3 := crossR3 e₃ u₀
    have hv₁_norm_pos : 0 < ‖v₁‖ := by
      have he₃_sq : (e₃ 0) ^ 2 + (e₃ 1) ^ 2 + (e₃ 2) ^ 2 = 1 := by
        have h := hNormSq3 e₃; rw [he₃_norm] at h; linarith
      have hv₁_sq_pos : 0 < ‖v₁‖ ^ 2 := by
        rw [hNormSq3]
        dsimp [v₁, u₀, crossR3]
        split_ifs with hle
        · dsimp [ax₀]; rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]
          have hsq0 : (e₃ 0) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hle]
          nlinarith [sq_nonneg (e₃ 1), sq_nonneg (e₃ 2)]
        · dsimp [ax₁]; rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]
          have hgt : 1 / 2 < |e₃ 0| := lt_of_not_ge hle
          rcases lt_abs.mp hgt with hpos | hneg <;> nlinarith [sq_nonneg (e₃ 2)]
      exact norm_pos_iff.mpr (fun h0 => by rw [h0, norm_zero] at hv₁_sq_pos; norm_num at hv₁_sq_pos)
    let e₁ : R3 := ‖v₁‖⁻¹ • v₁
    have he₁_norm : ‖e₁‖ = 1 := by
      dsimp [e₁]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv₁_norm_pos)),
        inv_mul_cancel₀ (ne_of_gt hv₁_norm_pos)]
    have h₁₃ : inner ℝ e₁ e₃ = 0 := by
      dsimp [e₁, v₁]; rw [real_inner_smul_left, hCross_orth1, mul_zero]
    let e₂ : R3 := crossR3 e₃ e₁
    have h₁₂ : inner ℝ e₁ e₂ = 0 := by
      rw [real_inner_comm]; exact hCross_orth2 e₃ e₁
    have h₂₃ : inner ℝ e₂ e₃ = 0 := hCross_orth1 e₃ e₁
    have he₂_norm : ‖e₂‖ = 1 := by
      have hsq : ‖e₂‖ ^ 2 = 1 := by
        dsimp [e₂]
        rw [hCross_lagrange, he₃_norm, he₁_norm, real_inner_comm e₁ e₃, h₁₃]
        norm_num
      nlinarith [norm_nonneg e₂]

    
    obtain ⟨ε_box, hε_box_pos, hBall_box0⟩ :=
      Metric.isOpen_iff.mp (hOpenCube R_box) y hy_box
    obtain ⟨ε_arr, hε_arr_pos, hArr_ball, hArr_dir⟩ := hArr_nhd τ_y hτ_real y hy_rel
    let ε : ℝ := min ε_box ε_arr
    have hε_pos : 0 < ε := lt_min hε_box_pos hε_arr_pos
    have hBall_box : Metric.ball y ε ⊆ openCube3 R_box :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hBall_box0
    have hSlope : ∀ z ∈ Metric.ball y (ε / 2), ∀ t : ℝ, |t| < ε / 2 →
        G (z + t • e₃) = G z + α * t := by
      intro z hz t ht
      let z' : R3 := z + t • e₃
      have hz_eps : z ∈ Metric.ball y ε :=
        Metric.ball_subset_ball (by linarith) hz
      have hz'_eps : z' ∈ Metric.ball y ε := by
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        have htri : ‖z + t • e₃ - y‖ ≤ ‖z - y‖ + ‖t • e₃‖ := by
          simpa [sub_add_eq_add_sub] using norm_add_le (z - y) (t • e₃)
        rw [norm_smul t e₃, Real.norm_eq_abs, he₃_norm, mul_one] at htri
        linarith
      have hz_closed : z ∈ closedCube3 R_box := fun j => le_of_lt (hBall_box hz_eps j)
      have hz'_closed : z' ∈ closedCube3 R_box := fun j => le_of_lt (hBall_box hz'_eps j)
      have hz_le_arr : arrSignLe τ_y (arrPtSign planes z) :=
        hArr_ball z ⟨Metric.ball_subset_ball (min_le_right _ _) hz_eps, hz_closed⟩
      have hz'_le_arr : arrSignLe τ_y (arrPtSign planes z') :=
        hArr_ball z' ⟨Metric.ball_subset_ball (min_le_right _ _) hz'_eps, hz'_closed⟩
      have hSign_eq : arrPtSign planes z' = arrPtSign planes z := by
        ext i
        by_cases hi1 : τ_y i = 1
        · have he₃_orth : inner ℝ (planes[i.val]'i.isLt).1 e₃ = 0 := he₃_submod i hi1
          have hinner_eq : inner ℝ (planes[i.val]'i.isLt).1 z' =
              inner ℝ (planes[i.val]'i.isLt).1 z := by
            dsimp [z']; rw [inner_add_right, real_inner_smul_right _ e₃, he₃_orth, mul_zero, add_zero]
          simp only [arrPtSign, hinner_eq]
        · have hz_i : τ_y i = arrPtSign planes z i :=
            (hz_le_arr i).resolve_right hi1
          have hz'_i : τ_y i = arrPtSign planes z' i :=
            (hz'_le_arr i).resolve_right hi1
          rw [← hz'_i, ← hz_i]
      have hz_univ : z ∈ Set.univ := Set.mem_univ z
      rw [hPart_G.2.2] at hz_univ
      obtain ⟨H, hH, hz_H⟩ := hz_univ
      obtain ⟨⟨w_H, d_H, hG_H⟩, _⟩ := hCells_G H hH
      have hσz_real : arrPtSign planes z ∈ arrRealizable planes R_box := (hArr_pt z hz_closed).1
      have hFace_z_sub_H : arrClosedFace planes R_box (arrPtSign planes z) ⊆ polyCellSet H :=
        hFaceSub z hz_closed H hH hz_H
      have hz'_face_z : z' ∈ arrClosedFace planes R_box (arrPtSign planes z) :=
        (hArr_memFace (arrPtSign planes z) hσz_real z' hz'_closed).mpr
          (by rw [hSign_eq]; exact hArr_refl _)
      have hz'_H : z' ∈ polyCellSet H := hFace_z_sub_H hz'_face_z
      have hFace_y_sub_z : arrClosedFace planes R_box τ_y ⊆
          arrClosedFace planes R_box (arrPtSign planes z) :=
        (hArr_subFace τ_y hτ_real (arrPtSign planes z) hσz_real).mpr hz_le_arr
      have hy_H : y ∈ polyCellSet H := hFace_z_sub_H (hFace_y_sub_z hy_face)
      let y_step : R3 := y + (ε / 2) • e₃
      have hy_step_rel : y_step ∈ arrRelInt planes R_box τ_y := by
        apply hArr_dir ((ε / 2) • e₃) ((arrDirSubmod planes τ_y).smul_mem (ε / 2) he₃_submod)
        rw [norm_smul (ε / 2) e₃, Real.norm_of_nonneg (by linarith), he₃_norm, mul_one]
        linarith [min_le_right ε_box ε_arr]
      have hy_step_face : y_step ∈ arrClosedFace planes R_box τ_y :=
        (hArr_memFace τ_y hτ_real y_step hy_step_rel.1).mpr
          (by rw [hy_step_rel.2]; exact hArr_refl τ_y)
      have hy_step_H₀ : y_step ∈ polyCellSet H₀ :=
        hFaceSub y hy_closed H₀ hH₀ hy_H₀ hy_step_face
      have hy_step_H : y_step ∈ polyCellSet H :=
        hFace_z_sub_H (hFace_y_sub_z hy_step_face)
      have hSlope_eq : inner ℝ w_H e₃ = α := by
        have h1 : G y_step - G y = (ε / 2) * inner ℝ w_H e₃ := by
          rw [hG_H y_step hy_step_H, hG_H y hy_H]
          dsimp [y_step]; rw [inner_add_right, real_inner_smul_right w_H e₃]; ring
        have h2 : G y_step - G y = (ε / 2) * α := by
          rw [hG_H₀ y_step hy_step_H₀, hG_H₀ y hy_H₀]
          dsimp [y_step, α]; rw [inner_add_right, real_inner_smul_right w₀ e₃]; ring
        have h3 : (ε / 2) * inner ℝ w_H e₃ = (ε / 2) * α := h1.symm.trans h2
        exact mul_left_cancel₀ (by linarith) h3
      rw [hG_H z' hz'_H, hG_H z hz_H]
      dsimp [z']
      rw [inner_add_right, real_inner_smul_right w_H e₃, hSlope_eq]
      ring

    
    obtain ⟨r_amb, hr_amb_pos, hBall_V⟩ := Metric.isOpen_iff.mp hOpen_V y hy_V
    let ε₀ : ℝ := min (ε / 2) (r_amb / 2)
    have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (by linarith)
    obtain ⟨η_G, hη_G_pos, hContAt_G⟩ :=
      Metric.continuousAt_iff.mp (hCont_G.continuousAt (x := y)) (α * ε₀ / 2)
        (div_pos (mul_pos hα_pos hε₀_pos) zero_lt_two)
    let δ : ℝ := (1 / 4 : ℝ) * min ε₀ η_G
    have hδ_pos : 0 < δ := mul_pos (by norm_num) (lt_min hε₀_pos hη_G_pos)
    let q_δ : R3 → R3 := fun x => y + (δ * x 0) • e₁ + (δ * x 1) • e₂
    let s_δ : R3 → ℝ := fun x => α⁻¹ * (c - G (q_δ x)) - δ * x 2
    let φ : R3 → R3 := fun x => q_δ x + (s_δ x) • e₃
    let U : Set R3 := φ '' closedCube3 1

    have hCont_qδ : Continuous q_δ :=
      (continuous_const.add ((continuous_const.mul (hCont_coord 0)).smul continuous_const)).add
        ((continuous_const.mul (hCont_coord 1)).smul continuous_const)
    have hCont_sδ : Continuous s_δ :=
      (continuous_const.mul (continuous_const.sub (hCont_G.comp hCont_qδ))).sub
        (continuous_const.mul (hCont_coord 2))
    have hCont_φ : Continuous φ := hCont_qδ.add (hCont_sδ.smul continuous_const)

    have hPullInner : ∀ (v x : R3),
        inner ℝ v (q_δ x) =
          inner ℝ (BraidClosure.mkR3 (δ * inner ℝ v e₁) (δ * inner ℝ v e₂) 0) x + inner ℝ v y := by
      intro v x
      dsimp [q_δ]
      rw [inner_add_right, inner_add_right, real_inner_smul_right v e₁, real_inner_smul_right v e₂,
        hInner3 (BraidClosure.mkR3 (δ * inner ℝ v e₁) (δ * inner ℝ v e₂) 0) x,
        hMk0, hMk1, hMk2]
      ring

    have hqδ_ball : ∀ x ∈ closedCube3 1,
        ‖q_δ x - y‖ ≤ 2 * δ ∧ q_δ x ∈ Metric.ball y (ε / 2) ∧ dist (q_δ x) y < η_G := by
      intro x hx
      have hx0 : |x 0| ≤ 1 := hx 0
      have hx1 : |x 1| ≤ 1 := hx 1
      have hnorm : ‖q_δ x - y‖ ≤ 2 * δ := by
        have hsub : q_δ x - y = (δ * x 0) • e₁ + (δ * x 1) • e₂ := by dsimp [q_δ]; abel
        rw [hsub]
        calc ‖(δ * x 0) • e₁ + (δ * x 1) • e₂‖
            ≤ ‖(δ * x 0) • e₁‖ + ‖(δ * x 1) • e₂‖ := norm_add_le _ _
          _ = |δ * x 0| + |δ * x 1| := by
              rw [norm_smul (δ * x 0) e₁, norm_smul (δ * x 1) e₂,
                Real.norm_eq_abs, Real.norm_eq_abs, he₁_norm, he₂_norm, mul_one, mul_one]
          _ = δ * |x 0| + δ * |x 1| := by
              rw [abs_mul δ (x 0), abs_mul δ (x 1), abs_of_pos hδ_pos]
          _ ≤ 2 * δ := by
              have h0' : δ * |x 0| ≤ δ * 1 := mul_le_mul_of_nonneg_left hx0 (le_of_lt hδ_pos)
              have h1' : δ * |x 1| ≤ δ * 1 := mul_le_mul_of_nonneg_left hx1 (le_of_lt hδ_pos)
              linarith
      have h4δ_ε₀ : 4 * δ ≤ ε₀ := by
        dsimp [δ]; linarith [min_le_left ε₀ η_G]
      have h4δ_η : 4 * δ ≤ η_G := by
        dsimp [δ]; linarith [min_le_right ε₀ η_G]
      have hε₀_le : ε₀ ≤ ε / 2 := min_le_left _ _
      refine ⟨hnorm, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]; linarith
      · rw [dist_eq_norm]; linarith

    let pullPlanes : List (R3 × ℝ) := planes.map (fun r =>
      (BraidClosure.mkR3 (δ * inner ℝ r.1 e₁) (δ * inner ℝ r.1 e₂) 0, r.2 - inner ℝ r.1 y))
    let cells_φ : List PolyCell3 := ocSplitPolyCellsMany pullPlanes [cubeCell1]
    obtain ⟨hPart_φ, hProps_φ⟩ := hSplitCube pullPlanes

    have hPA_φ : IsPiecewiseAffineMapOn (closedCube3 1) φ := by
      refine ⟨hCont_φ.continuousOn, cells_φ, hPart_φ, ?_⟩
      intro Q hQ
      obtain ⟨hQ_cube, hQ_planes⟩ := hProps_φ Q hQ
      obtain ⟨x_int, hx_int⟩ := hPart_φ.1 Q hQ
      have hx_int_cube : x_int ∈ closedCube3 1 := hQ_cube (interior_subset hx_int)
      let z_int : R3 := q_δ x_int
      have hz_int_eps2 : z_int ∈ Metric.ball y (ε / 2) := (hqδ_ball x_int hx_int_cube).2.1
      have hz_int_closed : z_int ∈ closedCube3 R_box := fun j =>
        le_of_lt (hBall_box (Metric.ball_subset_ball (by linarith) hz_int_eps2) j)
      let σ_Q : ArrSign planes.length := arrPtSign planes z_int
      have hσQ_real : σ_Q ∈ arrRealizable planes R_box := (hArr_pt z_int hz_int_closed).1
      have hz_int_face : z_int ∈ arrClosedFace planes R_box σ_Q :=
        (hArr_memFace σ_Q hσQ_real z_int hz_int_closed).mpr (hArr_refl σ_Q)
      have hz_int_univ : z_int ∈ Set.univ := Set.mem_univ z_int
      rw [hPart_G.2.2] at hz_int_univ
      obtain ⟨H_Q, hH_Q, hz_int_HQ⟩ := hz_int_univ
      obtain ⟨⟨w_Q, d_Q, hG_HQ⟩, _⟩ := hCells_G H_Q hH_Q
      have hFace_sub_HQ : arrClosedFace planes R_box σ_Q ⊆ polyCellSet H_Q :=
        hFaceSub z_int hz_int_closed H_Q hH_Q hz_int_HQ
      have hqδ_in_HQ : ∀ x ∈ polyCellSet Q, q_δ x ∈ polyCellSet H_Q := by
        intro x hxQ
        apply hFace_sub_HQ
        have hx_cube : x ∈ closedCube3 1 := hQ_cube hxQ
        have hqx_eps2 : q_δ x ∈ Metric.ball y (ε / 2) := (hqδ_ball x hx_cube).2.1
        have hqx_closed : q_δ x ∈ closedCube3 R_box := fun j =>
          le_of_lt (hBall_box (Metric.ball_subset_ball (by linarith) hqx_eps2) j)
        refine ⟨hqx_closed, fun i => ?_⟩
        let p_i : R3 × ℝ := planes[i.val]'i.isLt
        let q_pull : R3 × ℝ :=
          (BraidClosure.mkR3 (δ * inner ℝ p_i.1 e₁) (δ * inner ℝ p_i.1 e₂) 0,
            p_i.2 - inner ℝ p_i.1 y)
        have hq_pull_mem : q_pull ∈ pullPlanes :=
          List.mem_map_of_mem (List.getElem_mem i.isLt)
        by_cases hqp0 : q_pull.1 = 0
        · have h_eq_val : inner ℝ p_i.1 (q_δ x) = inner ℝ p_i.1 z_int := by
            rw [hPullInner p_i.1 x, hPullInner p_i.1 x_int]
            change inner ℝ q_pull.1 x + inner ℝ p_i.1 y =
              inner ℝ q_pull.1 x_int + inner ℝ p_i.1 y
            simp only [hqp0, inner_zero_left]
          have hzi := hz_int_face.2 i
          change (σ_Q i ≠ 2 → inner ℝ p_i.1 (q_δ x) ≤ p_i.2) ∧
            (σ_Q i ≠ 0 → p_i.2 ≤ inner ℝ p_i.1 (q_δ x))
          rw [h_eq_val]
          exact hzi
        · rcases hQ_planes q_pull hq_pull_mem hqp0 with hle_all | hge_all
          · have hx_le : inner ℝ p_i.1 (q_δ x) ≤ p_i.2 := by
              have h1 := hle_all x hxQ
              have h2 := hPullInner p_i.1 x
              change inner ℝ p_i.1 (q_δ x) = inner ℝ q_pull.1 x + inner ℝ p_i.1 y at h2
              dsimp [q_pull] at h1
              linarith
            have h_strict : inner ℝ q_pull.1 x_int < q_pull.2 :=
              (hStrictOnInt hx_int hqp0).1 hle_all
            have hz_lt : inner ℝ p_i.1 z_int < p_i.2 := by
              have h2 := hPullInner p_i.1 x_int
              change inner ℝ p_i.1 z_int = inner ℝ q_pull.1 x_int + inner ℝ p_i.1 y at h2
              dsimp [q_pull] at h_strict
              linarith
            have hσ0 : σ_Q i = 0 := by
              dsimp [σ_Q, arrPtSign]
              split_ifs with h1
              · rfl
              · exact absurd hz_lt h1
            exact ⟨fun _ => hx_le, fun hne0 => absurd hσ0 hne0⟩
          · have hx_ge : p_i.2 ≤ inner ℝ p_i.1 (q_δ x) := by
              have h1 := hge_all x hxQ
              have h2 := hPullInner p_i.1 x
              change inner ℝ p_i.1 (q_δ x) = inner ℝ q_pull.1 x + inner ℝ p_i.1 y at h2
              dsimp [q_pull] at h1
              linarith
            have h_strict : q_pull.2 < inner ℝ q_pull.1 x_int :=
              (hStrictOnInt hx_int hqp0).2 hge_all
            have hz_gt : p_i.2 < inner ℝ p_i.1 z_int := by
              have h2 := hPullInner p_i.1 x_int
              change inner ℝ p_i.1 z_int = inner ℝ q_pull.1 x_int + inner ℝ p_i.1 y at h2
              dsimp [q_pull] at h_strict
              linarith
            have hσ2 : σ_Q i = 2 := by
              dsimp [σ_Q, arrPtSign]
              split_ifs with h1 h2
              · exact absurd h1 (not_lt_of_gt hz_gt)
              · exact absurd h2 (ne_of_gt hz_gt)
              · rfl
            exact ⟨fun hne2 => absurd hσ2 hne2, fun _ => hx_ge⟩
      let w_G : R3 := BraidClosure.mkR3 (δ * inner ℝ w_Q e₁) (δ * inner ℝ w_Q e₂) 0
      let d_G : ℝ := inner ℝ w_Q y + d_Q
      let w_s : R3 := (-α⁻¹) • w_G - δ • ax₂
      let d_s : ℝ := α⁻¹ * (c - d_G)
      let W_fn : Fin 3 → R3 := fun k =>
        BraidClosure.mkR3 (δ * e₁ k) (δ * e₂ k) 0 + (e₃ k) • w_s
      let D_fn : Fin 3 → ℝ := fun k => y k + e₃ k * d_s
      refine ⟨mkAff3 (W_fn 0) (W_fn 1) (W_fn 2) (D_fn 0) (D_fn 1) (D_fn 2), ?_⟩
      intro x hxQ
      have hGx : G (q_δ x) = inner ℝ w_G x + d_G := by
        rw [hG_HQ (q_δ x) (hqδ_in_HQ x hxQ), hPullInner w_Q x]
        dsimp [w_G, d_G]; ring
      have hsx : s_δ x = inner ℝ w_s x + d_s := by
        dsimp [s_δ, w_s, d_s]
        rw [hGx, inner_sub_left, real_inner_smul_left w_G x (-α⁻¹),
          real_inner_smul_left ax₂ x δ, hInner3 ax₂ x]
        dsimp [ax₂]; rw [hMk0, hMk1, hMk2]; ring
      have hEval := hMkAff3_eval (W_fn 0) (W_fn 1) (W_fn 2) (D_fn 0) (D_fn 1) (D_fn 2) x
      have hCoord : ∀ k : Fin 3, (φ x) k = inner ℝ (W_fn k) x + D_fn k := by
        intro k
        change y k + (δ * x 0) * e₁ k + (δ * x 1) * e₂ k + s_δ x * e₃ k = _
        rw [hsx]
        dsimp [W_fn, D_fn]
        rw [inner_add_left, real_inner_smul_left w_s x (e₃ k),
          hInner3 (BraidClosure.mkR3 (δ * e₁ k) (δ * e₂ k) 0) x, hMk0, hMk1, hMk2]
        ring
      exact hR3_ext ((hCoord 0).trans hEval.1.symm)
        ((hCoord 1).trans hEval.2.1.symm) ((hCoord 2).trans hEval.2.2.symm)

    have hInj_φ : Set.InjOn φ (closedCube3 1) := by
      intro x₁ _hx₁ x₂ _hx₂ hEq
      have hProj : ∀ x : R3,
          inner ℝ e₁ (φ x - y) = δ * x 0 ∧
          inner ℝ e₂ (φ x - y) = δ * x 1 ∧
          inner ℝ e₃ (φ x - y) = s_δ x := by
        intro x
        have hdiff : φ x - y = (δ * x 0) • e₁ + (δ * x 1) • e₂ + (s_δ x) • e₃ := by
          dsimp [φ, q_δ]; abel
        have he11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm]; norm_num
        have he22 : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, he₂_norm]; norm_num
        have he33 : inner ℝ e₃ e₃ = 1 := by rw [real_inner_self_eq_norm_sq, he₃_norm]; norm_num
        have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, h₁₂]
        have h31 : inner ℝ e₃ e₁ = 0 := by rw [real_inner_comm, h₁₃]
        have h32 : inner ℝ e₃ e₂ = 0 := by rw [real_inner_comm, h₂₃]
        rw [hdiff]
        refine ⟨?_, ?_, ?_⟩
        · rw [inner_add_right, inner_add_right, real_inner_smul_right e₁ e₁,
            real_inner_smul_right e₁ e₂, real_inner_smul_right e₁ e₃, he11, h₁₂, h₁₃]; ring
        · rw [inner_add_right, inner_add_right, real_inner_smul_right e₂ e₁,
            real_inner_smul_right e₂ e₂, real_inner_smul_right e₂ e₃, h21, he22, h₂₃]; ring
        · rw [inner_add_right, inner_add_right, real_inner_smul_right e₃ e₁,
            real_inner_smul_right e₃ e₂, real_inner_smul_right e₃ e₃, h31, h32, he33]; ring
      have hp1 := hProj x₁
      have hp2 := hProj x₂
      rw [hEq] at hp1
      have hx0_eq : x₁ 0 = x₂ 0 := mul_left_cancel₀ (ne_of_gt hδ_pos) (hp1.1.symm.trans hp2.1)
      have hx1_eq : x₁ 1 = x₂ 1 := mul_left_cancel₀ (ne_of_gt hδ_pos) (hp1.2.1.symm.trans hp2.2.1)
      have hq_eq : q_δ x₁ = q_δ x₂ := by dsimp [q_δ]; rw [hx0_eq, hx1_eq]
      have hs_eq : s_δ x₁ = s_δ x₂ := hp1.2.2.symm.trans hp2.2.2
      have hx2_eq : x₁ 2 = x₂ 2 := by
        dsimp [s_δ] at hs_eq
        rw [hq_eq] at hs_eq
        have : δ * x₁ 2 = δ * x₂ 2 := by linarith
        exact mul_left_cancel₀ (ne_of_gt hδ_pos) this
      exact hR3_ext hx0_eq hx1_eq hx2_eq

    obtain ⟨φ_inv, hPLHomeo_φ⟩ := hPA_to_PLHomeo φ hPA_φ hInj_φ
    have hφ0 : φ 0 = y := by
      dsimp [φ, q_δ, s_δ]
      simp only [mul_zero, zero_smul, add_zero, hy_val, sub_self]
    have hOpen_φ_int : IsOpen (φ '' openCube3 1) :=
      _hTK.2.2.1 (closedCube3 1) (openCube3 1) φ hCompactCube1 hPA_φ hInj_φ
        (hOpenCube 1) hCube1_sub_int
    have hy_intU : y ∈ interior U := by
      refine interior_maximal (Set.image_mono hOpenSubClosed1) hOpen_φ_int ?_
      rw [← hφ0]
      exact Set.mem_image_of_mem φ hZero_in_openCube1

    have hUM_eq : U ∩ M_K = φ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} := by
      have hChar_x : ∀ x ∈ closedCube3 1, φ x ∈ V_open ∧ G (φ x) = c - α * δ * x 2 := by
        intro x hx
        obtain ⟨hq_norm, hq_ball, hq_η⟩ := hqδ_ball x hx
        have hG_diff : |G (q_δ x) - c| < α * ε₀ / 2 := by
          simpa [Real.dist_eq, hy_val] using hContAt_G hq_η
        have h_inv_diff : |α⁻¹ * (c - G (q_δ x))| < ε₀ / 2 := by
          rw [abs_mul α⁻¹, abs_of_pos (inv_pos.mpr hα_pos), abs_sub_comm]
          have h1 : α⁻¹ * |G (q_δ x) - c| < α⁻¹ * (α * ε₀ / 2) :=
            mul_lt_mul_of_pos_left hG_diff (inv_pos.mpr hα_pos)
          have h2 : α⁻¹ * (α * ε₀ / 2) = ε₀ / 2 := by field_simp [ne_of_gt hα_pos]
          linarith
        have hx2 : |x 2| ≤ 1 := hx 2
        have h4δ_ε₀ : 4 * δ ≤ ε₀ := by dsimp [δ]; linarith [min_le_left ε₀ η_G]
        have hs_abs : |s_δ x| < ε₀ := by
          dsimp [s_δ]
          have htri : |α⁻¹ * (c - G (q_δ x)) - δ * x 2| ≤
              |α⁻¹ * (c - G (q_δ x))| + |δ * x 2| := abs_sub _ _
          have hdx2 : |δ * x 2| ≤ δ := by
            rw [abs_mul δ (x 2), abs_of_pos hδ_pos]
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hx2 (le_of_lt hδ_pos)
          linarith
        have hε₀_eps : ε₀ ≤ ε / 2 := min_le_left _ _
        have hε₀_ramb : ε₀ ≤ r_amb / 2 := min_le_right _ _
        have hφ_V : φ x ∈ V_open := by
          apply hBall_V
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : φ x - y = (q_δ x - y) + (s_δ x) • e₃ := by dsimp [φ]; abel
          rw [hsub]
          have htri := norm_add_le (q_δ x - y) ((s_δ x) • e₃)
          rw [norm_smul (s_δ x) e₃, Real.norm_eq_abs, he₃_norm, mul_one] at htri
          linarith
        have hG_φ : G (φ x) = c - α * δ * x 2 := by
          dsimp [φ]
          rw [hSlope (q_δ x) hq_ball (s_δ x) (lt_of_lt_of_le hs_abs hε₀_eps)]
          dsimp [s_δ]
          have hα_ne : α ≠ 0 := ne_of_gt hα_pos
          field_simp [hα_ne]
          ring
        exact ⟨hφ_V, hG_φ⟩
      ext z
      simp only [U, Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hzM⟩
        obtain ⟨hφV, hGφ⟩ := hChar_x x hx
        have hzVM : φ x ∈ V_open ∩ M_K := ⟨hφV, hzM⟩
        rw [hVM_eq] at hzVM
        have hle : c - α * δ * x 2 ≤ c := by rw [← hGφ]; exact hzVM.2
        have hαδ_pos : 0 < α * δ := mul_pos hα_pos hδ_pos
        exact ⟨x, ⟨hx, nonneg_of_mul_nonneg_right (by linarith) hαδ_pos⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hx2_nn⟩, rfl⟩
        obtain ⟨hφV, hGφ⟩ := hChar_x x hx
        have hαδ_nn : 0 ≤ α * δ * x 2 :=
          mul_nonneg (le_of_lt (mul_pos hα_pos hδ_pos)) hx2_nn
        have hle : G (φ x) ≤ c := by rw [hGφ]; linarith
        have hzVM : φ x ∈ V_open ∩ M_K := by rw [hVM_eq]; exact ⟨hφV, hle⟩
        exact ⟨⟨x, hx, rfl⟩, hzVM.2⟩

    exact ⟨U, φ, φ_inv, hy_intU, hPLHomeo_φ, hUM_eq⟩

  
  
  
  let cells_quad : List PolyCell3 :=
    ocSplitPolyCellsMany [(ax₀, 0), (ax₁, 0)] [cubeCell1]
  obtain ⟨hPart_quad, hProps_quad⟩ := hSplitCube [(ax₀, 0), (ax₁, 0)]
  let IsQuadAff (g : R3 → ℝ) : Prop :=
    Continuous g ∧ ∀ Q ∈ cells_quad, ∃ (w : R3) (d : ℝ), ∀ u ∈ polyCellSet Q, g u = inner ℝ w u + d
  have hQA_const : ∀ d : ℝ, IsQuadAff (fun _ => d) :=
    fun d => ⟨continuous_const, fun _ _ => ⟨0, d, fun u _ => by dsimp only; rw [inner_zero_left, zero_add]⟩⟩
  have hQA_u0 : IsQuadAff (fun u => u 0) :=
    ⟨hCont_coord 0, fun _ _ => ⟨ax₀, 0, fun u _ => by dsimp only; rw [hInner3]; simp [ax₀, BraidClosure.mkR3]⟩⟩
  have hQA_u1 : IsQuadAff (fun u => u 1) :=
    ⟨hCont_coord 1, fun _ _ => ⟨ax₁, 0, fun u _ => by dsimp only; rw [hInner3]; simp [ax₁, BraidClosure.mkR3]⟩⟩
  have hQA_u2 : IsQuadAff (fun u => u 2) :=
    ⟨hCont_coord 2, fun _ _ => ⟨ax₂, 0, fun u _ => by dsimp only; rw [hInner3]; simp [ax₂, BraidClosure.mkR3]⟩⟩
  have hQA_add : ∀ {f g : R3 → ℝ}, IsQuadAff f → IsQuadAff g → IsQuadAff (fun u => f u + g u) := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, fun Q hQ => ?_⟩
    obtain ⟨w₁, d₁, h₁⟩ := hf.2 Q hQ
    obtain ⟨w₂, d₂, h₂⟩ := hg.2 Q hQ
    exact ⟨w₁ + w₂, d₁ + d₂, fun u hu => by dsimp only; rw [h₁ u hu, h₂ u hu, inner_add_left]; ring⟩
  have hQA_sub : ∀ {f g : R3 → ℝ}, IsQuadAff f → IsQuadAff g → IsQuadAff (fun u => f u - g u) := by
    intro f g hf hg
    refine ⟨hf.1.sub hg.1, fun Q hQ => ?_⟩
    obtain ⟨w₁, d₁, h₁⟩ := hf.2 Q hQ
    obtain ⟨w₂, d₂, h₂⟩ := hg.2 Q hQ
    exact ⟨w₁ - w₂, d₁ - d₂, fun u hu => by dsimp only; rw [h₁ u hu, h₂ u hu, inner_sub_left]; ring⟩
  have hQA_smul : ∀ (a : ℝ) {f : R3 → ℝ}, IsQuadAff f → IsQuadAff (fun u => a * f u) := by
    intro a f hf
    refine ⟨continuous_const.mul hf.1, fun Q hQ => ?_⟩
    obtain ⟨w, d, h⟩ := hf.2 Q hQ
    exact ⟨a • w, a * d, fun u hu => by dsimp only; rw [h u hu, real_inner_smul_left w u a]; ring⟩
  have hAx0_ne : ax₀ ≠ 0 := by
    intro h0; have := congrArg (fun v : R3 => v 0) h0; simp [ax₀, BraidClosure.mkR3] at this
  have hAx1_ne : ax₁ ≠ 0 := by
    intro h0; have := congrArg (fun v : R3 => v 1) h0; simp [ax₁, BraidClosure.mkR3] at this
  have hSign0_quad : ∀ Q ∈ cells_quad,
      (∀ u ∈ polyCellSet Q, u 0 ≤ 0) ∨ (∀ u ∈ polyCellSet Q, 0 ≤ u 0) := by
    intro Q hQ
    have h := (hProps_quad Q hQ).2 (ax₀, 0) List.mem_cons_self hAx0_ne
    have hi0 : ∀ u : R3, inner ℝ ax₀ u = u 0 := fun u => by
      rw [hInner3]; simp [ax₀, BraidClosure.mkR3]
    simpa only [hi0] using h
  have hSign1_quad : ∀ Q ∈ cells_quad,
      (∀ u ∈ polyCellSet Q, u 1 ≤ 0) ∨ (∀ u ∈ polyCellSet Q, 0 ≤ u 1) := by
    intro Q hQ
    have h := (hProps_quad Q hQ).2 (ax₁, 0)
      (List.mem_cons_of_mem _ (List.mem_singleton_self _)) hAx1_ne
    have hi1 : ∀ u : R3, inner ℝ ax₁ u = u 1 := fun u => by
      rw [hInner3]; simp [ax₁, BraidClosure.mkR3]
    simpa only [hi1] using h
  have hQA_p0 : IsQuadAff (fun u => max 0 (u 0)) := by
    refine ⟨continuous_const.max (hCont_coord 0), fun Q hQ => ?_⟩
    rcases hSign0_quad Q hQ with hle | hge
    · exact ⟨0, 0, fun u hu => by dsimp only; rw [max_eq_left (hle u hu), inner_zero_left, add_zero]⟩
    · exact ⟨ax₀, 0, fun u hu => by
        dsimp only; rw [max_eq_right (hge u hu), hInner3]; simp [ax₀, BraidClosure.mkR3]⟩
  have hQA_m0 : IsQuadAff (fun u => max 0 (-u 0)) := by
    refine ⟨continuous_const.max (hCont_coord 0).neg, fun Q hQ => ?_⟩
    rcases hSign0_quad Q hQ with hle | hge
    · exact ⟨-ax₀, 0, fun u hu => by
        dsimp only
        have hnn : 0 ≤ -u 0 := neg_nonneg.mpr (hle u hu)
        rw [max_eq_right hnn, inner_neg_left, hInner3]; simp [ax₀, BraidClosure.mkR3]⟩
    · exact ⟨0, 0, fun u hu => by
        dsimp only
        have hnp : -u 0 ≤ 0 := neg_nonpos.mpr (hge u hu)
        rw [max_eq_left hnp, inner_zero_left, add_zero]⟩
  have hQA_p1 : IsQuadAff (fun u => max 0 (u 1)) := by
    refine ⟨continuous_const.max (hCont_coord 1), fun Q hQ => ?_⟩
    rcases hSign1_quad Q hQ with hle | hge
    · exact ⟨0, 0, fun u hu => by dsimp only; rw [max_eq_left (hle u hu), inner_zero_left, add_zero]⟩
    · exact ⟨ax₁, 0, fun u hu => by
        dsimp only; rw [max_eq_right (hge u hu), hInner3]; simp [ax₁, BraidClosure.mkR3]⟩
  have hQA_m1 : IsQuadAff (fun u => max 0 (-u 1)) := by
    refine ⟨continuous_const.max (hCont_coord 1).neg, fun Q hQ => ?_⟩
    rcases hSign1_quad Q hQ with hle | hge
    · exact ⟨-ax₁, 0, fun u hu => by
        dsimp only
        have hnn : 0 ≤ -u 1 := neg_nonneg.mpr (hle u hu)
        rw [max_eq_right hnn, inner_neg_left, hInner3]; simp [ax₁, BraidClosure.mkR3]⟩
    · exact ⟨0, 0, fun u hu => by
        dsimp only
        have hnp : -u 1 ≤ 0 := neg_nonpos.mpr (hge u hu)
        rw [max_eq_left hnp, inner_zero_left, add_zero]⟩

  have hQA_to_PA : ∀ {g₀ g₁ g₂ : R3 → ℝ},
      IsQuadAff g₀ → IsQuadAff g₁ → IsQuadAff g₂ →
      IsPiecewiseAffineMapOn (closedCube3 1) (fun u => BraidClosure.mkR3 (g₀ u) (g₁ u) (g₂ u)) := by
    intro g₀ g₁ g₂ hg₀ hg₁ hg₂
    refine ⟨(hCont_mkR3 hg₀.1 hg₁.1 hg₂.1).continuousOn, cells_quad, hPart_quad, ?_⟩
    intro Q hQ
    obtain ⟨w₀, d₀, h₀⟩ := hg₀.2 Q hQ
    obtain ⟨w₁, d₁, h₁⟩ := hg₁.2 Q hQ
    obtain ⟨w₂, d₂, h₂⟩ := hg₂.2 Q hQ
    refine ⟨mkAff3 w₀ w₁ w₂ d₀ d₁ d₂, fun u hu => ?_⟩
    have hEval := hMkAff3_eval w₀ w₁ w₂ d₀ d₁ d₂ u
    dsimp only
    exact hR3_ext
      ((hMk0 _ _ _).trans ((h₀ u hu).trans hEval.1.symm))
      ((hMk1 _ _ _).trans ((h₁ u hu).trans hEval.2.1.symm))
      ((hMk2 _ _ _).trans ((h₂ u hu).trans hEval.2.2.symm))

  have hMaxDiff : ∀ t : ℝ, max (0 : ℝ) t - max 0 (-t) = t ∧ min (max (0 : ℝ) t) (max 0 (-t)) = 0 := by
    intro t
    rcases le_total 0 t with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero, min_eq_right h]
      exact ⟨rfl, rfl⟩
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg,
        min_eq_left (neg_nonneg.mpr h)]
      exact ⟨rfl, rfl⟩
  have hAddMin : ∀ a b c : ℝ, min (a + b) (a + c) = a + min b c := by
    intro a b c
    rcases le_total b c with h | h
    · rw [min_eq_left h, min_eq_left (by linarith : a + b ≤ a + c)]
    · rw [min_eq_right h, min_eq_right (by linarith : a + c ≤ a + b)]

  have hSquareFrameChart :
      ∀ (R₁ R₂ δ_pad : ℝ) (x_star : R3),
        0 < R₁ → R₁ < R₂ → 0 < δ_pad →
        |x_star 0| = ℓ₂ →
        R₁ ≤ max (|x_star 1 - p.1|) (|x_star 2 - p.2|) →
        max (|x_star 1 - p.1|) (|x_star 2 - p.2|) ≤ R₂ →
        ∃ ψ : R3 → R3,
          ψ 0 = x_star ∧
          IsPiecewiseAffineMapOn (closedCube3 1) ψ ∧
          Set.InjOn ψ (closedCube3 1) ∧
          (∀ u ∈ closedCube3 1, ‖ψ u - x_star‖ < δ_pad) ∧
          (∀ u ∈ closedCube3 1,
            (|ψ u 0| ≤ ℓ₂ ∧
              R₁ ≤ max (|ψ u 1 - p.1|) (|ψ u 2 - p.2|) ∧
              max (|ψ u 1 - p.1|) (|ψ u 2 - p.2|) ≤ R₂) ↔ 0 ≤ u 2) := by
    intro R₁ R₂ δ_pad x_star hR₁_pos hR₁_lt_R₂ hδ_pad_pos hx₀_abs hx_lo hx_hi
    have hℓ₂_pos : 0 < ℓ₂ := lt_trans hℓ_b_pos hℓ_b_lt
    let w₁_s : ℝ := x_star 1 - p.1
    let w₂_s : ℝ := x_star 2 - p.2
    let s₀ : ℝ := if 0 ≤ x_star 0 then -1 else 1
    let s₁ : ℝ := if 0 ≤ w₁_s then 1 else -1
    let s₂ : ℝ := if 0 ≤ w₂_s then 1 else -1
    have hs₀_sq : s₀ * s₀ = 1 := by dsimp [s₀]; split_ifs <;> norm_num
    have hs₁_sq : s₁ * s₁ = 1 := by dsimp [s₁]; split_ifs <;> norm_num
    have hs₂_sq : s₂ * s₂ = 1 := by dsimp [s₂]; split_ifs <;> norm_num
    have hs₁_abs : |s₁| = 1 := by dsimp [s₁]; split_ifs <;> norm_num
    have hs₂_abs : |s₂| = 1 := by dsimp [s₂]; split_ifs <;> norm_num
    have hs₁_mul : s₁ * |w₁_s| = w₁_s := by
      dsimp [s₁]; split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    have hs₂_mul : s₂ * |w₂_s| = w₂_s := by
      dsimp [s₂]; split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    let q₁_s : ℝ := max (|w₁_s|) (|w₂_s|)
    let q₂_s : ℝ := min (|w₁_s|) (|w₂_s|)
    have hq₁_lo : R₁ ≤ q₁_s := hx_lo
    have hq₁_hi : q₁_s ≤ R₂ := hx_hi
    have hq₂_nn : 0 ≤ q₂_s := le_min (abs_nonneg _) (abs_nonneg _)
    have hq₂_le_q₁ : q₂_s ≤ q₁_s := min_le_max
    let q_star : R3 := BraidClosure.mkR3 0 q₁_s q₂_s

    let T_iso : R3 → R3 := fun q =>
      if |w₁_s| < |w₂_s| then
        BraidClosure.mkR3 (x_star 0 + s₀ * q 0) (p.1 + s₁ * q 2) (p.2 + s₂ * q 1)
      else
        BraidClosure.mkR3 (x_star 0 + s₀ * q 0) (p.1 + s₁ * q 1) (p.2 + s₂ * q 2)
    have hT_qstar : T_iso q_star = x_star := by
      dsimp only [T_iso, q_star]
      split_ifs with hlt
      · have hmax : q₁_s = |w₂_s| := max_eq_right (le_of_lt hlt)
        have hmin : q₂_s = |w₁_s| := min_eq_left (le_of_lt hlt)
        refine hR3_ext ?_ ?_ ?_
        · rw [hMk0, hMk0]; ring
        · rw [hMk1, hMk2, hmin, hs₁_mul]; dsimp [w₁_s]; ring
        · rw [hMk2, hMk1, hmax, hs₂_mul]; dsimp [w₂_s]; ring
      · have hle : |w₂_s| ≤ |w₁_s| := le_of_not_gt hlt
        have hmax : q₁_s = |w₁_s| := max_eq_left hle
        have hmin : q₂_s = |w₂_s| := min_eq_right hle
        refine hR3_ext ?_ ?_ ?_
        · rw [hMk0, hMk0]; ring
        · rw [hMk1, hMk1, hmax, hs₁_mul]; dsimp [w₁_s]; ring
        · rw [hMk2, hMk2, hmin, hs₂_mul]; dsimp [w₂_s]; ring
    have hT_inj : Function.Injective T_iso := by
      intro q q' hEq
      have h0 := congrArg (fun z : R3 => z 0) hEq
      have h1 := congrArg (fun z : R3 => z 1) hEq
      have h2 := congrArg (fun z : R3 => z 2) hEq
      dsimp only [T_iso] at h0 h1 h2
      split_ifs at h0 h1 h2 with hlt
      · rw [hMk0, hMk0] at h0
        rw [hMk1, hMk1] at h1
        rw [hMk2, hMk2] at h2
        refine hR3_ext ?_ ?_ ?_
        · have : (s₀ * s₀) * q 0 = (s₀ * s₀) * q' 0 := by linear_combination s₀ * h0
          rw [hs₀_sq, one_mul, one_mul] at this; exact this
        · have : (s₂ * s₂) * q 1 = (s₂ * s₂) * q' 1 := by linear_combination s₂ * h2
          rw [hs₂_sq, one_mul, one_mul] at this; exact this
        · have : (s₁ * s₁) * q 2 = (s₁ * s₁) * q' 2 := by linear_combination s₁ * h1
          rw [hs₁_sq, one_mul, one_mul] at this; exact this
      · rw [hMk0, hMk0] at h0
        rw [hMk1, hMk1] at h1
        rw [hMk2, hMk2] at h2
        refine hR3_ext ?_ ?_ ?_
        · have : (s₀ * s₀) * q 0 = (s₀ * s₀) * q' 0 := by linear_combination s₀ * h0
          rw [hs₀_sq, one_mul, one_mul] at this; exact this
        · have : (s₁ * s₁) * q 1 = (s₁ * s₁) * q' 1 := by linear_combination s₁ * h1
          rw [hs₁_sq, one_mul, one_mul] at this; exact this
        · have : (s₂ * s₂) * q 2 = (s₂ * s₂) * q' 2 := by linear_combination s₂ * h2
          rw [hs₂_sq, one_mul, one_mul] at this; exact this
    have hT_norm : ∀ q : R3, ‖T_iso q - x_star‖ ^ 2 = ‖q - q_star‖ ^ 2 := by
      intro q
      rw [← hT_qstar, hNormSq3, hNormSq3]
      dsimp only [T_iso, q_star]
      split_ifs with hlt
      · simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]
        calc (x_star 0 + s₀ * q 0 - (x_star 0 + s₀ * 0)) ^ 2 +
              (p.1 + s₁ * q 2 - (p.1 + s₁ * q₂_s)) ^ 2 +
              (p.2 + s₂ * q 1 - (p.2 + s₂ * q₁_s)) ^ 2
            = (s₀ * s₀) * (q 0 - 0) ^ 2 + (s₂ * s₂) * (q 1 - q₁_s) ^ 2 +
              (s₁ * s₁) * (q 2 - q₂_s) ^ 2 := by ring
          _ = (q 0 - 0) ^ 2 + (q 1 - q₁_s) ^ 2 + (q 2 - q₂_s) ^ 2 := by
              rw [hs₀_sq, hs₁_sq, hs₂_sq]; ring
      · simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]
        calc (x_star 0 + s₀ * q 0 - (x_star 0 + s₀ * 0)) ^ 2 +
              (p.1 + s₁ * q 1 - (p.1 + s₁ * q₁_s)) ^ 2 +
              (p.2 + s₂ * q 2 - (p.2 + s₂ * q₂_s)) ^ 2
            = (s₀ * s₀) * (q 0 - 0) ^ 2 + (s₁ * s₁) * (q 1 - q₁_s) ^ 2 +
              (s₂ * s₂) * (q 2 - q₂_s) ^ 2 := by ring
          _ = (q 0 - 0) ^ 2 + (q 1 - q₁_s) ^ 2 + (q 2 - q₂_s) ^ 2 := by
              rw [hs₀_sq, hs₁_sq, hs₂_sq]; ring
    have hT_M2 : ∀ q : R3,
        max (|T_iso q 1 - p.1|) (|T_iso q 2 - p.2|) = max (|q 1|) (|q 2|) := by
      intro q
      dsimp only [T_iso]
      split_ifs with hlt
      · rw [hMk1, hMk2, add_sub_cancel_left, add_sub_cancel_left,
          abs_mul s₁, abs_mul s₂, hs₁_abs, hs₂_abs, one_mul, one_mul, max_comm]
      · rw [hMk1, hMk2, add_sub_cancel_left, add_sub_cancel_left,
          abs_mul s₁, abs_mul s₂, hs₁_abs, hs₂_abs, one_mul, one_mul]
    have hT_x0 : ∀ q : R3, |q 0| ≤ ℓ₂ → (|T_iso q 0| ≤ ℓ₂ ↔ 0 ≤ q 0) := by
      intro q hq0
      have hT0 : T_iso q 0 = x_star 0 + s₀ * q 0 := by
        dsimp only [T_iso]; split_ifs <;> rw [hMk0]
      rw [hT0]
      have hq0_bounds := abs_le.mp hq0
      dsimp [s₀]
      split_ifs with hx0_nn
      · have hx0_eq : x_star 0 = ℓ₂ := by rwa [abs_of_nonneg hx0_nn] at hx₀_abs
        rw [hx0_eq, abs_of_nonneg (by linarith)]
        exact ⟨fun h => by linarith, fun h => by linarith⟩
      · have hx0_eq : x_star 0 = -ℓ₂ := by
          have := abs_of_neg (lt_of_not_ge hx0_nn)
          linarith [hx₀_abs]
        have hneg : -ℓ₂ + 1 * q 0 = -(ℓ₂ - q 0) := by ring
        rw [hx0_eq, hneg, abs_neg, abs_of_nonneg (by linarith)]
        exact ⟨fun h => by linarith, fun h => by linarith⟩
    have hT_PA : ∀ {g₀ g₁ g₂ : R3 → ℝ},
        IsQuadAff g₀ → IsQuadAff g₁ → IsQuadAff g₂ →
        IsPiecewiseAffineMapOn (closedCube3 1)
          (fun u => T_iso (BraidClosure.mkR3 (g₀ u) (g₁ u) (g₂ u))) := by
      intro g₀ g₁ g₂ hg₀ hg₁ hg₂
      dsimp only [T_iso]
      split_ifs with hlt
      · simp only [hMk0, hMk1, hMk2]
        exact hQA_to_PA (hQA_add (hQA_const _) (hQA_smul s₀ hg₀))
          (hQA_add (hQA_const _) (hQA_smul s₁ hg₂))
          (hQA_add (hQA_const _) (hQA_smul s₂ hg₁))
      · simp only [hMk0, hMk1, hMk2]
        exact hQA_to_PA (hQA_add (hQA_const _) (hQA_smul s₀ hg₀))
          (hQA_add (hQA_const _) (hQA_smul s₁ hg₁))
          (hQA_add (hQA_const _) (hQA_smul s₂ hg₂))

    have hFinishModel : ∀ (δ : ℝ) (f₀ f₁ f₂ : R3 → ℝ) (σ₁ σ₂ : ℝ),
        0 < δ → 8 * δ ≤ δ_pad → 8 * δ ≤ ℓ₂ →
        f₀ 0 = 0 → f₁ 0 = 0 → f₂ 0 = 0 →
        IsQuadAff f₀ → IsQuadAff f₁ → IsQuadAff f₂ →
        Function.Injective (fun u => BraidClosure.mkR3 (f₀ u) (f₁ u) (f₂ u)) →
        (σ₁ = 1 ∨ σ₁ = -1) → (σ₂ = 1 ∨ σ₂ = -1) →
        (∀ u ∈ closedCube3 1, |f₀ u| ≤ 3 ∧ |f₁ u| ≤ 3 ∧ |f₂ u| ≤ 3) →
        (∀ u ∈ closedCube3 1,
          (0 ≤ f₂ u ∧
            R₁ ≤ max (|q₁_s + σ₁ * δ * f₀ u|) (|q₂_s + σ₂ * δ * f₁ u|) ∧
            max (|q₁_s + σ₁ * δ * f₀ u|) (|q₂_s + σ₂ * δ * f₁ u|) ≤ R₂) ↔ 0 ≤ u 2) →
        ∃ ψ : R3 → R3,
          ψ 0 = x_star ∧
          IsPiecewiseAffineMapOn (closedCube3 1) ψ ∧
          Set.InjOn ψ (closedCube3 1) ∧
          (∀ u ∈ closedCube3 1, ‖ψ u - x_star‖ < δ_pad) ∧
          (∀ u ∈ closedCube3 1,
            (|ψ u 0| ≤ ℓ₂ ∧
              R₁ ≤ max (|ψ u 1 - p.1|) (|ψ u 2 - p.2|) ∧
              max (|ψ u 1 - p.1|) (|ψ u 2 - p.2|) ≤ R₂) ↔ 0 ≤ u 2) := by
      intro δ f₀ f₁ f₂ σ₁ σ₂ hδ_p h8δ_pad h8δ_ℓ₂ hf00 hf10 hf20
        hqf0 hqf1 hqf2 hInjF hσ₁ hσ₂ hBound3 hIffFrame
      let g₀ : R3 → ℝ := fun u => δ * f₂ u
      let g₁ : R3 → ℝ := fun u => q₁_s + σ₁ * δ * f₀ u
      let g₂ : R3 → ℝ := fun u => q₂_s + σ₂ * δ * f₁ u
      let q_map : R3 → R3 := fun u => BraidClosure.mkR3 (g₀ u) (g₁ u) (g₂ u)
      let ψ : R3 → R3 := fun u => T_iso (q_map u)
      have hqg₀ : IsQuadAff g₀ := hQA_smul δ hqf2
      have hqg₁ : IsQuadAff g₁ := hQA_add (hQA_const q₁_s) (hQA_smul (σ₁ * δ) hqf0)
      have hqg₂ : IsQuadAff g₂ := hQA_add (hQA_const q₂_s) (hQA_smul (σ₂ * δ) hqf1)
      have hσ₁_ne : σ₁ ≠ 0 := by rcases hσ₁ with rfl | rfl <;> norm_num
      have hσ₂_ne : σ₂ ≠ 0 := by rcases hσ₂ with rfl | rfl <;> norm_num
      have hσ₁_sq : σ₁ ^ 2 = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
      have hσ₂_sq : σ₂ ^ 2 = 1 := by rcases hσ₂ with rfl | rfl <;> norm_num
      refine ⟨ψ, ?_, hT_PA hqg₀ hqg₁ hqg₂, ?_, ?_, ?_⟩
      · dsimp [ψ, q_map, g₀, g₁, g₂]
        rw [hf00, hf10, hf20, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
        exact hT_qstar
      · intro u₁ _ u₂ _ hEq
        have hq_eq : q_map u₁ = q_map u₂ := hT_inj hEq
        have hc0 := congrArg (fun z : R3 => z 0) hq_eq
        have hc1 := congrArg (fun z : R3 => z 1) hq_eq
        have hc2 := congrArg (fun z : R3 => z 2) hq_eq
        dsimp only [q_map, g₀, g₁, g₂] at hc0 hc1 hc2
        rw [hMk0, hMk0] at hc0
        rw [hMk1, hMk1] at hc1
        rw [hMk2, hMk2] at hc2
        have hf2_eq : f₂ u₁ = f₂ u₂ := mul_left_cancel₀ (ne_of_gt hδ_p) hc0
        have hf0_eq : f₀ u₁ = f₀ u₂ :=
          mul_left_cancel₀ (mul_ne_zero hσ₁_ne (ne_of_gt hδ_p)) (by linarith)
        have hf1_eq : f₁ u₁ = f₁ u₂ :=
          mul_left_cancel₀ (mul_ne_zero hσ₂_ne (ne_of_gt hδ_p)) (by linarith)
        apply hInjF
        dsimp only
        exact hR3_ext
          ((hMk0 _ _ _).trans (hf0_eq.trans (hMk0 _ _ _).symm))
          ((hMk1 _ _ _).trans (hf1_eq.trans (hMk1 _ _ _).symm))
          ((hMk2 _ _ _).trans (hf2_eq.trans (hMk2 _ _ _).symm))
      · intro u hu
        obtain ⟨hb0, hb1, hb2⟩ := hBound3 u hu
        have hsq_lt : ‖ψ u - x_star‖ ^ 2 < δ_pad ^ 2 := by
          rw [hT_norm (q_map u), hNormSq3]
          dsimp only [q_map, q_star, g₀, g₁, g₂]
          simp only [PiLp.sub_apply, hMk0, hMk1, hMk2, sub_zero, add_sub_cancel_left]
          have hs0 : (f₀ u) ^ 2 ≤ 9 := by nlinarith [abs_le.mp hb0]
          have hs1 : (f₁ u) ^ 2 ≤ 9 := by nlinarith [abs_le.mp hb1]
          have hs2 : (f₂ u) ^ 2 ≤ 9 := by nlinarith [abs_le.mp hb2]
          calc (δ * f₂ u) ^ 2 + (σ₁ * δ * f₀ u) ^ 2 + (σ₂ * δ * f₁ u) ^ 2
              = δ ^ 2 * ((f₂ u) ^ 2 + σ₁ ^ 2 * (f₀ u) ^ 2 + σ₂ ^ 2 * (f₁ u) ^ 2) := by ring
            _ = δ ^ 2 * ((f₂ u) ^ 2 + (f₀ u) ^ 2 + (f₁ u) ^ 2) := by rw [hσ₁_sq, hσ₂_sq]; ring
            _ ≤ 27 * δ ^ 2 := by nlinarith
            _ < (8 * δ) ^ 2 := by nlinarith
            _ ≤ δ_pad ^ 2 := by nlinarith
        nlinarith [norm_nonneg (ψ u - x_star)]
      · intro u hu
        obtain ⟨_hb0, _hb1, hb2⟩ := hBound3 u hu
        have hq0_le : |q_map u 0| ≤ ℓ₂ := by
          dsimp only [q_map, g₀]
          rw [hMk0, abs_mul δ (f₂ u), abs_of_pos hδ_p]
          have h3 : δ * |f₂ u| ≤ δ * 3 := mul_le_mul_of_nonneg_left hb2 (le_of_lt hδ_p)
          linarith
        have hx0_iff : |ψ u 0| ≤ ℓ₂ ↔ 0 ≤ f₂ u := by
          rw [hT_x0 (q_map u) hq0_le]
          dsimp only [q_map, g₀]; rw [hMk0]
          exact ⟨fun h => nonneg_of_mul_nonneg_right h hδ_p,
            fun h => mul_nonneg (le_of_lt hδ_p) h⟩
        have hM2_eq : max (|ψ u 1 - p.1|) (|ψ u 2 - p.2|) =
            max (|q₁_s + σ₁ * δ * f₀ u|) (|q₂_s + σ₂ * δ * f₁ u|) := by
          rw [hT_M2 (q_map u)]; dsimp only [q_map, g₁, g₂]; rw [hMk1, hMk2]
        rw [hx0_iff, hM2_eq]
        exact hIffFrame u hu

    have hQA_v : IsQuadAff (fun u => u 2 + max 0 (u 1)) := hQA_add hQA_u2 hQA_p1
    have hQA_z2 : IsQuadAff (fun u => u 2 + max 0 (-u 1)) := hQA_add hQA_u2 hQA_m1
    have hMin8_4 : ∀ (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
        ∃ δ : ℝ, 0 < δ ∧ 8 * δ ≤ a ∧ 8 * δ ≤ b ∧ 8 * δ ≤ c ∧ 8 * δ ≤ d := by
      intro a b c d ha hb hc hd
      refine ⟨(1 / 8 : ℝ) * min a (min b (min c d)),
        mul_pos (by norm_num) (lt_min ha (lt_min hb (lt_min hc hd))), ?_, ?_, ?_, ?_⟩
      · linarith [min_le_left a (min b (min c d))]
      · linarith [le_trans (min_le_right a (min b (min c d))) (min_le_left b (min c d))]
      · linarith [le_trans (min_le_right a (min b (min c d)))
          (le_trans (min_le_right b (min c d)) (min_le_left c d))]
      · linarith [le_trans (min_le_right a (min b (min c d)))
          (le_trans (min_le_right b (min c d)) (min_le_right c d))]
    have hMin8_5 : ∀ (a b c d e : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → 0 < e →
        ∃ δ : ℝ, 0 < δ ∧ 8 * δ ≤ a ∧ 8 * δ ≤ b ∧ 8 * δ ≤ c ∧ 8 * δ ≤ d ∧ 8 * δ ≤ e := by
      intro a b c d e ha hb hc hd he
      obtain ⟨δ, hp, h1, h2, h3, h45⟩ := hMin8_4 a b c (min d e) ha hb hc (lt_min hd he)
      exact ⟨δ, hp, h1, h2, h3, le_trans h45 (min_le_left d e), le_trans h45 (min_le_right d e)⟩

    
    rcases lt_or_eq_of_le hq₁_lo with hR₁_lt_q₁ | hq₁_eq_R₁
    · rcases lt_or_eq_of_le hq₁_hi with hq₁_lt_R₂ | hq₁_eq_R₂
      · 
        obtain ⟨δ, hδ_p, h8δ_pad, h8δ_ℓ₂, h8δ_lo, h8δ_hi⟩ :=
          hMin8_4 δ_pad ℓ₂ (q₁_s - R₁) (R₂ - q₁_s) hδ_pad_pos hℓ₂_pos (by linarith) (by linarith)
        refine hFinishModel δ (fun u => u 0) (fun u => u 1) (fun u => u 2) 1 1
          hδ_p h8δ_pad h8δ_ℓ₂ rfl rfl rfl hQA_u0 hQA_u1 hQA_u2 ?_ (Or.inl rfl) (Or.inl rfl) ?_ ?_
        · intro u₁ u₂ hEq
          have hc0 := congrArg (fun z : R3 => z 0) hEq
          have hc1 := congrArg (fun z : R3 => z 1) hEq
          have hc2 := congrArg (fun z : R3 => z 2) hEq
          dsimp only at hc0 hc1 hc2
          rw [hMk0, hMk0] at hc0
          rw [hMk1, hMk1] at hc1
          rw [hMk2, hMk2] at hc2
          exact hR3_ext hc0 hc1 hc2
        · intro u hu
          exact ⟨le_trans (hu 0) (by norm_num), le_trans (hu 1) (by norm_num),
            le_trans (hu 2) (by norm_num)⟩
        · intro u hu
          have hu0 := abs_le.mp (hu 0)
          have hu1 := abs_le.mp (hu 1)
          have hd0 : -δ ≤ δ * u 0 ∧ δ * u 0 ≤ δ :=
            ⟨by nlinarith, by nlinarith⟩
          have hd1 : -δ ≤ δ * u 1 ∧ δ * u 1 ≤ δ :=
            ⟨by nlinarith, by nlinarith⟩
          have h1_pos : 0 < q₁_s + 1 * δ * u 0 := by linarith
          have h1_lo : R₁ ≤ |q₁_s + 1 * δ * u 0| := by
            rw [abs_of_pos h1_pos]; linarith
          have h1_hi : |q₁_s + 1 * δ * u 0| ≤ R₂ := by
            rw [abs_of_pos h1_pos]; linarith
          have h2_hi : |q₂_s + 1 * δ * u 1| ≤ R₂ := abs_le.mpr ⟨by linarith, by linarith⟩
          exact ⟨fun h => h.1, fun h => ⟨h, le_trans h1_lo (le_max_left _ _), max_le h1_hi h2_hi⟩⟩
      · 
        rcases lt_or_eq_of_le (hq₁_eq_R₂ ▸ hq₂_le_q₁ : q₂_s ≤ R₂) with hq₂_lt_R₂ | hq₂_eq_R₂
        · 
          have hR₂_pos : 0 < R₂ := lt_trans hR₁_pos hR₁_lt_R₂
          obtain ⟨δ, hδ_p, h8δ_pad, h8δ_ℓ₂, h8δ_dR, h8δ_q₂, h8δ_R₂⟩ :=
            hMin8_5 δ_pad ℓ₂ (R₂ - R₁) (R₂ - q₂_s) R₂ hδ_pad_pos hℓ₂_pos (by linarith) (by linarith) hR₂_pos
          let f₀ : R3 → ℝ := fun u => u 2 + max 0 (u 1)
          let f₁ : R3 → ℝ := fun u => u 0
          let f₂ : R3 → ℝ := fun u => u 2 + max 0 (-u 1)
          refine hFinishModel δ f₀ f₁ f₂ (-1) 1
            hδ_p h8δ_pad h8δ_ℓ₂ (by simp [f₀]) (by simp [f₁]) (by simp [f₂])
            hQA_v hQA_u0 hQA_z2 ?_ (Or.inr rfl) (Or.inl rfl) ?_ ?_
          · intro u₁ u₂ hEq
            have hc0 := congrArg (fun z : R3 => z 0) hEq
            have hc1 := congrArg (fun z : R3 => z 1) hEq
            have hc2 := congrArg (fun z : R3 => z 2) hEq
            dsimp only [f₀, f₁, f₂] at hc0 hc1 hc2
            rw [hMk0, hMk0] at hc0
            rw [hMk1, hMk1] at hc1
            rw [hMk2, hMk2] at hc2
            have hu1_eq : u₁ 1 = u₂ 1 := by
              have h1 := (hMaxDiff (u₁ 1)).1
              have h2 := (hMaxDiff (u₂ 1)).1
              linarith
            have hu2_eq : u₁ 2 = u₂ 2 := by rw [hu1_eq] at hc0; linarith
            exact hR3_ext hc1 hu1_eq hu2_eq
          · intro u hu
            have hu1 := abs_le.mp (hu 1)
            have hu2 := abs_le.mp (hu 2)
            have hp1 : 0 ≤ max 0 (u 1) ∧ max 0 (u 1) ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) hu1.2⟩
            have hm1 : 0 ≤ max 0 (-u 1) ∧ max 0 (-u 1) ≤ 1 :=
              ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
            exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
              le_trans (hu 0) (by norm_num),
              abs_le.mpr ⟨by linarith, by linarith⟩⟩
          · intro u hu
            rw [hq₁_eq_R₂]
            have hu0 := abs_le.mp (hu 0)
            have hu1 := abs_le.mp (hu 1)
            have hu2 := abs_le.mp (hu 2)
            have hp1 : 0 ≤ max 0 (u 1) ∧ max 0 (u 1) ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) hu1.2⟩
            have hf0_hi : f₀ u ≤ 2 := by dsimp [f₀]; linarith
            have hd_f0 : δ * f₀ u ≤ 2 * δ := by nlinarith
            have hd_u0 : -δ ≤ δ * u 0 ∧ δ * u 0 ≤ δ := ⟨by nlinarith, by nlinarith⟩
            have h1_pos : 0 < R₂ + -1 * δ * f₀ u := by linarith
            have h1_ge_R₁ : R₁ ≤ |R₂ + -1 * δ * f₀ u| := by
              rw [abs_of_pos h1_pos]; linarith
            have h2_le_R₂ : |q₂_s + 1 * δ * f₁ u| ≤ R₂ := by
              dsimp [f₁]; exact abs_le.mpr ⟨by linarith, by linarith⟩
            have hmin_eq : min (f₀ u) (f₂ u) = u 2 := by
              dsimp [f₀, f₂]
              rw [hAddMin, (hMaxDiff (u 1)).2, add_zero]
            constructor
            · rintro ⟨hf2_nn, _, hmax_le⟩
              have h1_le : R₂ + -1 * δ * f₀ u ≤ R₂ := by
                have := le_trans (le_max_left _ _) hmax_le
                rwa [abs_of_pos h1_pos] at this
              have hf0_nn : 0 ≤ f₀ u := nonneg_of_mul_nonneg_right (by linarith) hδ_p
              rw [← hmin_eq]
              exact le_min hf0_nn hf2_nn
            · intro hu2_nn
              have hf0_nn : 0 ≤ f₀ u := by dsimp [f₀]; linarith
              have hf2_nn : 0 ≤ f₂ u := by dsimp [f₂]; linarith [le_max_left (0 : ℝ) (-u 1)]
              have h1_le : |R₂ + -1 * δ * f₀ u| ≤ R₂ := by
                rw [abs_of_pos h1_pos]
                have : 0 ≤ δ * f₀ u := mul_nonneg (le_of_lt hδ_p) hf0_nn
                linarith
              exact ⟨hf2_nn, le_trans h1_ge_R₁ (le_max_left _ _), max_le h1_le h2_le_R₂⟩
        · 
          have hR₂_pos : 0 < R₂ := lt_trans hR₁_pos hR₁_lt_R₂
          obtain ⟨δ, hδ_p, h8δ_pad, h8δ_ℓ₂, h8δ_dR, h8δ_R₂⟩ :=
            hMin8_4 δ_pad ℓ₂ (R₂ - R₁) R₂ hδ_pad_pos hℓ₂_pos (by linarith) hR₂_pos
          let f₀ : R3 → ℝ := fun u => (u 2 + max 0 (u 1)) + max 0 (u 0)
          let f₁ : R3 → ℝ := fun u => (u 2 + max 0 (u 1)) + max 0 (-u 0)
          let f₂ : R3 → ℝ := fun u => u 2 + max 0 (-u 1)
          refine hFinishModel δ f₀ f₁ f₂ (-1) (-1)
            hδ_p h8δ_pad h8δ_ℓ₂ (by simp [f₀]) (by simp [f₁]) (by simp [f₂])
            (hQA_add hQA_v hQA_p0) (hQA_add hQA_v hQA_m0) hQA_z2 ?_
            (Or.inr rfl) (Or.inr rfl) ?_ ?_
          · intro u₁ u₂ hEq
            have hc0 := congrArg (fun z : R3 => z 0) hEq
            have hc1 := congrArg (fun z : R3 => z 1) hEq
            have hc2 := congrArg (fun z : R3 => z 2) hEq
            dsimp only [f₀, f₁, f₂] at hc0 hc1 hc2
            rw [hMk0, hMk0] at hc0
            rw [hMk1, hMk1] at hc1
            rw [hMk2, hMk2] at hc2
            have hu0_eq : u₁ 0 = u₂ 0 := by
              have h1 := (hMaxDiff (u₁ 0)).1
              have h2 := (hMaxDiff (u₂ 0)).1
              linarith
            have hv_eq : u₁ 2 + max 0 (u₁ 1) = u₂ 2 + max 0 (u₂ 1) := by
              rw [hu0_eq] at hc0; linarith
            have hu1_eq : u₁ 1 = u₂ 1 := by
              have h1 := (hMaxDiff (u₁ 1)).1
              have h2 := (hMaxDiff (u₂ 1)).1
              linarith
            have hu2_eq : u₁ 2 = u₂ 2 := by rw [hu1_eq] at hv_eq; linarith
            exact hR3_ext hu0_eq hu1_eq hu2_eq
          · intro u hu
            have hu0 := abs_le.mp (hu 0)
            have hu1 := abs_le.mp (hu 1)
            have hu2 := abs_le.mp (hu 2)
            have hp0 : 0 ≤ max 0 (u 0) ∧ max 0 (u 0) ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) hu0.2⟩
            have hm0 : 0 ≤ max 0 (-u 0) ∧ max 0 (-u 0) ≤ 1 :=
              ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
            have hp1 : 0 ≤ max 0 (u 1) ∧ max 0 (u 1) ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) hu1.2⟩
            have hm1 : 0 ≤ max 0 (-u 1) ∧ max 0 (-u 1) ≤ 1 :=
              ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
            exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
              abs_le.mpr ⟨by linarith, by linarith⟩,
              abs_le.mpr ⟨by linarith, by linarith⟩⟩
          · intro u hu
            rw [hq₁_eq_R₂, hq₂_eq_R₂]
            have hu0 := abs_le.mp (hu 0)
            have hu1 := abs_le.mp (hu 1)
            have hu2 := abs_le.mp (hu 2)
            have hp0 : 0 ≤ max 0 (u 0) ∧ max 0 (u 0) ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) hu0.2⟩
            have hm0 : 0 ≤ max 0 (-u 0) ∧ max 0 (-u 0) ≤ 1 :=
              ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
            have hp1 : 0 ≤ max 0 (u 1) ∧ max 0 (u 1) ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) hu1.2⟩
            have hf0_hi : f₀ u ≤ 3 := by dsimp [f₀]; linarith
            have hf1_hi : f₁ u ≤ 3 := by dsimp [f₁]; linarith
            have hd_f0 : δ * f₀ u ≤ 3 * δ := by nlinarith
            have hd_f1 : δ * f₁ u ≤ 3 * δ := by nlinarith
            have h1_pos : 0 < R₂ + -1 * δ * f₀ u := by linarith
            have h2_pos : 0 < R₂ + -1 * δ * f₁ u := by linarith
            have h1_ge_R₁ : R₁ ≤ |R₂ + -1 * δ * f₀ u| := by rw [abs_of_pos h1_pos]; linarith
            have hmin01 : min (f₀ u) (f₁ u) = u 2 + max 0 (u 1) := by
              dsimp [f₀, f₁]; rw [hAddMin, (hMaxDiff (u 0)).2, add_zero]
            have hmin_all : min (min (f₀ u) (f₁ u)) (f₂ u) = u 2 := by
              rw [hmin01]; dsimp [f₂]; rw [hAddMin, (hMaxDiff (u 1)).2, add_zero]
            constructor
            · rintro ⟨hf2_nn, _, hmax_le⟩
              have h1_le : R₂ + -1 * δ * f₀ u ≤ R₂ := by
                have := le_trans (le_max_left _ _) hmax_le
                rwa [abs_of_pos h1_pos] at this
              have h2_le : R₂ + -1 * δ * f₁ u ≤ R₂ := by
                have := le_trans (le_max_right _ _) hmax_le
                rwa [abs_of_pos h2_pos] at this
              have hf0_nn : 0 ≤ f₀ u := nonneg_of_mul_nonneg_right (by linarith) hδ_p
              have hf1_nn : 0 ≤ f₁ u := nonneg_of_mul_nonneg_right (by linarith) hδ_p
              rw [← hmin_all]
              exact le_min (le_min hf0_nn hf1_nn) hf2_nn
            · intro hu2_nn
              have hf0_nn : 0 ≤ f₀ u := by dsimp [f₀]; linarith
              have hf1_nn : 0 ≤ f₁ u := by dsimp [f₁]; linarith
              have hf2_nn : 0 ≤ f₂ u := by dsimp [f₂]; linarith [le_max_left (0 : ℝ) (-u 1)]
              have h1_le : |R₂ + -1 * δ * f₀ u| ≤ R₂ := by
                rw [abs_of_pos h1_pos]
                have : 0 ≤ δ * f₀ u := mul_nonneg (le_of_lt hδ_p) hf0_nn
                linarith
              have h2_le : |R₂ + -1 * δ * f₁ u| ≤ R₂ := by
                rw [abs_of_pos h2_pos]
                have : 0 ≤ δ * f₁ u := mul_nonneg (le_of_lt hδ_p) hf1_nn
                linarith
              exact ⟨hf2_nn, le_trans h1_ge_R₁ (le_max_left _ _), max_le h1_le h2_le⟩
    · 
      have hq₁_R₁ : q₁_s = R₁ := hq₁_eq_R₁.symm
      rcases lt_or_eq_of_le (hq₁_R₁ ▸ hq₂_le_q₁ : q₂_s ≤ R₁) with hq₂_lt_R₁ | hq₂_eq_R₁
      · 
        obtain ⟨δ, hδ_p, h8δ_pad, h8δ_ℓ₂, h8δ_dR, h8δ_gap, h8δ_R₁⟩ :=
          hMin8_5 δ_pad ℓ₂ (R₂ - R₁) (R₁ - q₂_s) R₁ hδ_pad_pos hℓ₂_pos (by linarith) (by linarith) hR₁_pos
        let f₀ : R3 → ℝ := fun u => u 2 + max 0 (u 1)
        let f₁ : R3 → ℝ := fun u => u 0
        let f₂ : R3 → ℝ := fun u => u 2 + max 0 (-u 1)
        refine hFinishModel δ f₀ f₁ f₂ 1 1
          hδ_p h8δ_pad h8δ_ℓ₂ (by simp [f₀]) (by simp [f₁]) (by simp [f₂])
          hQA_v hQA_u0 hQA_z2 ?_ (Or.inl rfl) (Or.inl rfl) ?_ ?_
        · intro u₁ u₂ hEq
          have hc0 := congrArg (fun z : R3 => z 0) hEq
          have hc1 := congrArg (fun z : R3 => z 1) hEq
          have hc2 := congrArg (fun z : R3 => z 2) hEq
          dsimp only [f₀, f₁, f₂] at hc0 hc1 hc2
          rw [hMk0, hMk0] at hc0
          rw [hMk1, hMk1] at hc1
          rw [hMk2, hMk2] at hc2
          have hu1_eq : u₁ 1 = u₂ 1 := by
            have h1 := (hMaxDiff (u₁ 1)).1
            have h2 := (hMaxDiff (u₂ 1)).1
            linarith
          have hu2_eq : u₁ 2 = u₂ 2 := by rw [hu1_eq] at hc0; linarith
          exact hR3_ext hc1 hu1_eq hu2_eq
        · intro u hu
          have hu1 := abs_le.mp (hu 1)
          have hu2 := abs_le.mp (hu 2)
          have hp1 : 0 ≤ max 0 (u 1) ∧ max 0 (u 1) ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) hu1.2⟩
          have hm1 : 0 ≤ max 0 (-u 1) ∧ max 0 (-u 1) ≤ 1 :=
            ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
          exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
            le_trans (hu 0) (by norm_num),
            abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · intro u hu
          rw [hq₁_R₁]
          have hu0 := abs_le.mp (hu 0)
          have hu1 := abs_le.mp (hu 1)
          have hu2 := abs_le.mp (hu 2)
          have hp1 : 0 ≤ max 0 (u 1) ∧ max 0 (u 1) ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) hu1.2⟩
          have hf0_lo : -1 ≤ f₀ u := by dsimp [f₀]; linarith
          have hf0_hi : f₀ u ≤ 2 := by dsimp [f₀]; linarith
          have hd_f0 : -δ ≤ δ * f₀ u ∧ δ * f₀ u ≤ 2 * δ := ⟨by nlinarith, by nlinarith⟩
          have hd_u0 : -δ ≤ δ * u 0 ∧ δ * u 0 ≤ δ := ⟨by nlinarith, by nlinarith⟩
          have h1_pos : 0 < R₁ + 1 * δ * f₀ u := by linarith
          have h2_le_1 : |q₂_s + 1 * δ * f₁ u| ≤ R₁ + 1 * δ * f₀ u := by
            dsimp [f₁]; exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hmax_eq : max (|R₁ + 1 * δ * f₀ u|) (|q₂_s + 1 * δ * f₁ u|) = R₁ + 1 * δ * f₀ u := by
            rw [abs_of_pos h1_pos]
            exact max_eq_left h2_le_1
          have hmin_eq : min (f₀ u) (f₂ u) = u 2 := by
            dsimp [f₀, f₂]; rw [hAddMin, (hMaxDiff (u 1)).2, add_zero]
          rw [hmax_eq]
          constructor
          · rintro ⟨hf2_nn, hR₁_le, _⟩
            have hf0_nn : 0 ≤ f₀ u := nonneg_of_mul_nonneg_right (by linarith) hδ_p
            rw [← hmin_eq]; exact le_min hf0_nn hf2_nn
          · intro hu2_nn
            have hf0_nn : 0 ≤ f₀ u := by dsimp [f₀]; linarith
            have hf2_nn : 0 ≤ f₂ u := by dsimp [f₂]; linarith [le_max_left (0 : ℝ) (-u 1)]
            have hd_nn : 0 ≤ δ * f₀ u := mul_nonneg (le_of_lt hδ_p) hf0_nn
            exact ⟨hf2_nn, by linarith, by linarith⟩
      · 
        obtain ⟨δ, hδ_p, h8δ_pad, h8δ_ℓ₂, h8δ_dR, h8δ_R₁⟩ :=
          hMin8_4 δ_pad ℓ₂ (R₂ - R₁) R₁ hδ_pad_pos hℓ₂_pos (by linarith) hR₁_pos
        let f₀ : R3 → ℝ := fun u => (u 2 + max 0 (u 1)) - max 0 (-u 0)
        let f₁ : R3 → ℝ := fun u => (u 2 + max 0 (u 1)) - max 0 (u 0)
        let f₂ : R3 → ℝ := fun u => u 2 + max 0 (-u 1)
        refine hFinishModel δ f₀ f₁ f₂ 1 1
          hδ_p h8δ_pad h8δ_ℓ₂ (by simp [f₀]) (by simp [f₁]) (by simp [f₂])
          (hQA_sub hQA_v hQA_m0) (hQA_sub hQA_v hQA_p0) hQA_z2 ?_
          (Or.inl rfl) (Or.inl rfl) ?_ ?_
        · intro u₁ u₂ hEq
          have hc0 := congrArg (fun z : R3 => z 0) hEq
          have hc1 := congrArg (fun z : R3 => z 1) hEq
          have hc2 := congrArg (fun z : R3 => z 2) hEq
          dsimp only [f₀, f₁, f₂] at hc0 hc1 hc2
          rw [hMk0, hMk0] at hc0
          rw [hMk1, hMk1] at hc1
          rw [hMk2, hMk2] at hc2
          have hu0_eq : u₁ 0 = u₂ 0 := by
            have h1 := (hMaxDiff (u₁ 0)).1
            have h2 := (hMaxDiff (u₂ 0)).1
            linarith
          have hv_eq : u₁ 2 + max 0 (u₁ 1) = u₂ 2 + max 0 (u₂ 1) := by
            rw [hu0_eq] at hc0; linarith
          have hu1_eq : u₁ 1 = u₂ 1 := by
            have h1 := (hMaxDiff (u₁ 1)).1
            have h2 := (hMaxDiff (u₂ 1)).1
            linarith
          have hu2_eq : u₁ 2 = u₂ 2 := by rw [hu1_eq] at hv_eq; linarith
          exact hR3_ext hu0_eq hu1_eq hu2_eq
        · intro u hu
          have hu0 := abs_le.mp (hu 0)
          have hu1 := abs_le.mp (hu 1)
          have hu2 := abs_le.mp (hu 2)
          have hp0 : 0 ≤ max 0 (u 0) ∧ max 0 (u 0) ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) hu0.2⟩
          have hm0 : 0 ≤ max 0 (-u 0) ∧ max 0 (-u 0) ≤ 1 :=
            ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
          have hp1 : 0 ≤ max 0 (u 1) ∧ max 0 (u 1) ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) hu1.2⟩
          have hm1 : 0 ≤ max 0 (-u 1) ∧ max 0 (-u 1) ≤ 1 :=
            ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
          exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
            abs_le.mpr ⟨by linarith, by linarith⟩,
            abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · intro u hu
          rw [hq₁_R₁, hq₂_eq_R₁]
          have hu0 := abs_le.mp (hu 0)
          have hu1 := abs_le.mp (hu 1)
          have hu2 := abs_le.mp (hu 2)
          have hp0 : 0 ≤ max 0 (u 0) ∧ max 0 (u 0) ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) hu0.2⟩
          have hm0 : 0 ≤ max 0 (-u 0) ∧ max 0 (-u 0) ≤ 1 :=
            ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
          have hp1 : 0 ≤ max 0 (u 1) ∧ max 0 (u 1) ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) hu1.2⟩
          have hf0_b : -2 ≤ f₀ u ∧ f₀ u ≤ 2 := by dsimp [f₀]; exact ⟨by linarith, by linarith⟩
          have hf1_b : -2 ≤ f₁ u ∧ f₁ u ≤ 2 := by dsimp [f₁]; exact ⟨by linarith, by linarith⟩
          have hd0 : -2 * δ ≤ δ * f₀ u ∧ δ * f₀ u ≤ 2 * δ := ⟨by nlinarith, by nlinarith⟩
          have hd1 : -2 * δ ≤ δ * f₁ u ∧ δ * f₁ u ≤ 2 * δ := ⟨by nlinarith, by nlinarith⟩
          have h1_pos : 0 < R₁ + 1 * δ * f₀ u := by linarith
          have h2_pos : 0 < R₁ + 1 * δ * f₁ u := by linarith
          have hmax01 : max (f₀ u) (f₁ u) = u 2 + max 0 (u 1) := by
            dsimp [f₀, f₁]
            rcases le_total 0 (u 0) with h0 | h0
            · rw [max_eq_left (neg_nonpos.mpr h0), max_eq_right h0, sub_zero]
              exact max_eq_left (by linarith)
            · rw [max_eq_right (neg_nonneg.mpr h0), max_eq_left h0, sub_zero]
              exact max_eq_right (by linarith)
          have hmin_v : min (u 2 + max 0 (u 1)) (f₂ u) = u 2 := by
            dsimp [f₂]; rw [hAddMin, (hMaxDiff (u 1)).2, add_zero]
          rw [abs_of_pos h1_pos, abs_of_pos h2_pos]
          constructor
          · rintro ⟨hf2_nn, hmax_ge, _⟩
            have hv_nn : 0 ≤ u 2 + max 0 (u 1) := by
              rw [← hmax01]
              rcases le_max_iff.mp hmax_ge with h1 | h2
              · exact le_trans (nonneg_of_mul_nonneg_right (by linarith) hδ_p) (le_max_left _ _)
              · exact le_trans (nonneg_of_mul_nonneg_right (by linarith) hδ_p) (le_max_right _ _)
            rw [← hmin_v]; exact le_min hv_nn hf2_nn
          · intro hu2_nn
            have hv_nn : 0 ≤ u 2 + max 0 (u 1) := by linarith
            have hf2_nn : 0 ≤ f₂ u := by dsimp [f₂]; linarith [le_max_left (0 : ℝ) (-u 1)]
            have hmax_ge : R₁ ≤ max (R₁ + 1 * δ * f₀ u) (R₁ + 1 * δ * f₁ u) := by
              have h01_nn : 0 ≤ max (f₀ u) (f₁ u) := by rwa [hmax01]
              rcases le_max_iff.mp h01_nn with h0 | h1
              · have : 0 ≤ δ * f₀ u := mul_nonneg (le_of_lt hδ_p) h0
                exact le_trans (by linarith) (le_max_left _ _)
              · have : 0 ≤ δ * f₁ u := mul_nonneg (le_of_lt hδ_p) h1
                exact le_trans (by linarith) (le_max_right _ _)
            exact ⟨hf2_nn, hmax_ge, max_le (by linarith) (by linarith)⟩

  
  
  
  let r_slit : ℝ := 2 * c_slit * η₀
  have hc_slit_pos : 0 < c_slit := by linarith [hc_slit.1]
  have hr_slit_pos : 0 < r_slit := mul_pos (mul_pos zero_lt_two hc_slit_pos) hη₀_pos
  have hc_shell_lt_δ : c_shell < δ_r := by linarith [hc_shell.2]
  have hCont_Φ0 : Continuous (fun z : R3 => Φ_step z 0) := (hGPA_Φ 0).1
  have hCont_ρ : Continuous ρ_step :=
    (((hGPA_Φ 1).1.sub continuous_const).abs).max (((hGPA_Φ 2).1.sub continuous_const).abs)
  let G₂ : R3 → ℝ := fun z => |ρ_step z - r₀|
  have hCont_G₂ : Continuous G₂ := (hCont_ρ.sub continuous_const).abs

  intro y hy_bdry
  have hy_MK : y ∈ M_K := hy_bdry.1
  have hy_nint : y ∉ interior M_K := hy_bdry.2
  have hy_W : y ∈ W_core := hy_MK.1
  have hy_slit : c_slit ≤ Ψ_K y := hy_MK.2
  have hy_Y : y ∈ Y_m := hy_W.1
  have hy_x0_le : |Φ_step y 0| ≤ ℓ₂ := hy_W.2.1
  have hy_rad_le : |ρ_step y - r₀| ≤ c_shell := hy_W.2.2
  have hy_intY : y ∈ interior Y_m := hW_sub_intY hy_W
  have hy_box : y ∈ openCube3 R_box := hY_sub_box hy_Y

  rcases lt_or_eq_of_le hy_x0_le with hy_x0_lt | hy_x0_eq
  · 
    rcases lt_or_eq_of_le hy_rad_le with hy_rad_lt | hy_rad_eq
    · 
      obtain ⟨cells_G₁, hPart_G₁, hCells_G₁⟩ := hCells_G₁_ex
      let V₁ : Set R3 :=
        interior Y_m ∩ {z : R3 | |Φ_step z 0| < ℓ₂} ∩ {z : R3 | G₂ z < c_shell}
      have hOpen_V₁ : IsOpen V₁ :=
        (isOpen_interior.inter (isOpen_lt hCont_Φ0.abs continuous_const)).inter
          (isOpen_lt hCont_G₂ continuous_const)
      have hy_V₁ : y ∈ V₁ := ⟨⟨hy_intY, hy_x0_lt⟩, hy_rad_lt⟩
      have hV₁_sub_W : V₁ ⊆ W_core :=
        fun _ ⟨⟨h1, h2⟩, h3⟩ => ⟨interior_subset h1, le_of_lt h2, le_of_lt h3⟩
      have hV₁M_eq : V₁ ∩ M_K = {z : R3 | z ∈ V₁ ∧ G₁ z ≤ -c_slit} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hzV, hzW, hzΨ⟩
          refine ⟨hzV, ?_⟩
          rw [hG₁_eq z hzW]; linarith
        · rintro ⟨hzV, hzG⟩
          have hzW : z ∈ W_core := hV₁_sub_W hzV
          rw [hG₁_eq z hzW] at hzG
          exact ⟨hzV, hzW, by linarith⟩
      have hy_G₁_val : G₁ y = -c_slit := by
        have hle : G₁ y ≤ -c_slit := by rw [hG₁_eq y hy_W]; linarith
        rcases lt_or_eq_of_le hle with hlt | heq
        · exfalso
          let V₁' : Set R3 := V₁ ∩ {z : R3 | G₁ z < -c_slit}
          have hOpen_V₁' : IsOpen V₁' := hOpen_V₁.inter (isOpen_lt hGPA_G₁.1 continuous_const)
          have hy_V₁' : y ∈ V₁' := ⟨hy_V₁, hlt⟩
          have hSub_MK : V₁' ⊆ M_K := by
            intro z ⟨hzV, hzlt⟩
            have hzVM : z ∈ V₁ ∩ M_K := by rw [hV₁M_eq]; exact ⟨hzV, le_of_lt hzlt⟩
            exact hzVM.2
          exact hy_nint (interior_maximal hSub_MK hOpen_V₁' hy_V₁')
        · exact heq
      exact hGenericSublevelChart planes_1 (-c_slit) G₁ cells_G₁ V₁ y
        hGrid_1 hGPA_G₁.1 hPart_G₁ hCells_G₁ hAvoid_1 hOpen_V₁ hy_V₁ hy_box hy_G₁_val hV₁M_eq

    · 
      obtain ⟨cells_G₂, hPart_G₂, hCells_G₂⟩ := hCells_G₂_ex
      let V₂ : Set R3 :=
        interior Y_m ∩ {z : R3 | |Φ_step z 0| < ℓ₂} ∩ {z : R3 | δ_r - (13 / 8 : ℝ) * μ_r < G₂ z}
      have hOpen_V₂ : IsOpen V₂ :=
        (isOpen_interior.inter (isOpen_lt hCont_Φ0.abs continuous_const)).inter
          (isOpen_lt continuous_const hCont_G₂)
      have hy_V₂ : y ∈ V₂ := ⟨⟨hy_intY, hy_x0_lt⟩, by dsimp [G₂]; linarith [hc_shell.1]⟩
      have hV₂M_eq : V₂ ∩ M_K = {z : R3 | z ∈ V₂ ∧ G₂ z ≤ c_shell} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hzV, ⟨_, _, hzG⟩, _⟩; exact ⟨hzV, hzG⟩
        · rintro ⟨⟨⟨hzIntY, hz0⟩, hzGuard⟩, hzG⟩
          have hzW : z ∈ W_core := ⟨interior_subset hzIntY, le_of_lt hz0, hzG⟩
          have hzΨ : Ψ_K z = 1 := hΨ_rad_guard z hzW (le_of_lt hzGuard)
          exact ⟨⟨⟨hzIntY, hz0⟩, hzGuard⟩, hzW, by rw [hzΨ]; linarith [hc_slit.2]⟩
      exact hGenericSublevelChart planes_2 c_shell G₂ cells_G₂ V₂ y
        hGrid_2 hCont_G₂ hPart_G₂ hCells_G₂ hAvoid_2 hOpen_V₂ hy_V₂ hy_box hy_rad_eq hV₂M_eq

  · 
    let M₂ : R3 → ℝ := fun x => max (|x 1 - p.1|) (|x 2 - p.2|)
    let X_end : Set R3 :=
      {x : R3 | ℓ_b ≤ |x 0| ∧ |x 0| ≤ ℓ₂ + (ℓ₂ - ℓ_b) / 2 ∧
        r₀ - δ_r ≤ M₂ x ∧ M₂ x ≤ r₀ + δ_r}
    obtain ⟨hComp_Xend, hPA_ht, hInj_ht, hLeft_Φ, hRight_ht, hCol_Ψ⟩ := hX_end_bundle

    have hMK_on_Xend : ∀ x ∈ X_end,
        h_tilde x ∈ M_K ↔ (|x 0| ≤ ℓ₂ ∧ r_slit ≤ |M₂ x - r₀| ∧ |M₂ x - r₀| ≤ c_shell) := by
      intro x hx_end
      have hΦx : Φ_step (h_tilde x) = x := hLeft_Φ x hx_end
      have hρx : ρ_step (h_tilde x) = M₂ x := by
        dsimp [ρ_step, M₂]; rw [hΦx]
      constructor
      · rintro ⟨⟨_, hx0_le, hrad_le⟩, hΨ_ge⟩
        rw [hΦx] at hx0_le
        rw [hρx] at hrad_le
        obtain ⟨_hW_x, hΨ_formula⟩ := hCol_Ψ x hx_end.1 hx0_le hrad_le
        rw [hΨ_formula] at hΨ_ge
        have hle_div : c_slit ≤ |M₂ x - r₀| / (2 * η₀) :=
          le_trans hΨ_ge (le_trans (min_le_right _ _) (min_le_right _ _))
        have h2η_pos : 0 < 2 * η₀ := by linarith
        have hr_le : c_slit * (2 * η₀) ≤ |M₂ x - r₀| := (le_div_iff₀ h2η_pos).mp hle_div
        exact ⟨hx0_le, by dsimp [r_slit]; linarith, hrad_le⟩
      · rintro ⟨hx0_le, hr_ge, hrad_le⟩
        obtain ⟨hW_x, hΨ_formula⟩ := hCol_Ψ x hx_end.1 hx0_le hrad_le
        refine ⟨hW_x, ?_⟩
        rw [hΨ_formula]
        have h1 : c_slit ≤ 1 := by linarith [hc_slit.2]
        have h2 : c_slit ≤ (3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂_fn (h_tilde x) := by
          linarith [hc_slit.2, hf₂_nonneg (h_tilde x) hW_x]
        have h3 : c_slit ≤ |M₂ x - r₀| / (2 * η₀) := by
          rw [le_div_iff₀ (by linarith)]
          dsimp [r_slit] at hr_ge
          linarith
        exact le_min h1 (le_min h2 h3)

    let x_star : R3 := Φ_step y
    have hx_star_right : x_star ∈ X_end ∧ h_tilde x_star = y :=
      hRight_ht y hy_Y (by rw [hy_x0_eq]; exact hℓ_b_lt)
        (by rw [hy_x0_eq]; linarith) (lt_of_le_of_lt hy_rad_le hc_shell_lt_δ)
    obtain ⟨hx_star_end, hht_xstar⟩ := hx_star_right
    have hx_star_MK : (|x_star 0| ≤ ℓ₂ ∧ r_slit ≤ |M₂ x_star - r₀| ∧ |M₂ x_star - r₀| ≤ c_shell) :=
      (hMK_on_Xend x_star hx_star_end).mp (by rw [hht_xstar]; exact hy_MK)

    let δ_pad : ℝ := (1 / 2 : ℝ) * min ((ℓ₂ - ℓ_b) / 2) (min r_slit (δ_r - c_shell))
    have hδ_pad_pos : 0 < δ_pad := mul_pos (by norm_num)
      (lt_min (by linarith) (lt_min hr_slit_pos (by linarith)))
    have hδ_pad_ℓ : δ_pad < (ℓ₂ - ℓ_b) / 2 := by
      have := min_le_left ((ℓ₂ - ℓ_b) / 2) (min r_slit (δ_r - c_shell))
      dsimp [δ_pad]; linarith
    have hδ_pad_rslit : δ_pad < r_slit := by
      have := le_trans (min_le_right ((ℓ₂ - ℓ_b) / 2) _) (min_le_left r_slit (δ_r - c_shell))
      dsimp [δ_pad]; linarith
    have hδ_pad_shell : δ_pad < δ_r - c_shell := by
      have := le_trans (min_le_right ((ℓ₂ - ℓ_b) / 2) _) (min_le_right r_slit (δ_r - c_shell))
      dsimp [δ_pad]; linarith

    have hM2_lip : ∀ x : R3, ‖x - x_star‖ < δ_pad → |M₂ x - M₂ x_star| < δ_pad := by
      intro x hnorm
      have hc1 : |x 1 - x_star 1| < δ_pad := by
        have hle : |x 1 - x_star 1| ≤ ‖x - x_star‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - x_star) 1
        linarith
      have hc2 : |x 2 - x_star 2| < δ_pad := by
        have hle : |x 2 - x_star 2| ≤ ‖x - x_star‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - x_star) 2
        linarith
      have hd1 : |(|x 1 - p.1| - |x_star 1 - p.1|)| < δ_pad := by
        have h := abs_abs_sub_abs_le_abs_sub (x 1 - p.1) (x_star 1 - p.1)
        have hsub : (x 1 - p.1) - (x_star 1 - p.1) = x 1 - x_star 1 := by ring
        rw [hsub] at h; linarith
      have hd2 : |(|x 2 - p.2| - |x_star 2 - p.2|)| < δ_pad := by
        have h := abs_abs_sub_abs_le_abs_sub (x 2 - p.2) (x_star 2 - p.2)
        have hsub : (x 2 - p.2) - (x_star 2 - p.2) = x 2 - x_star 2 := by ring
        rw [hsub] at h; linarith
      dsimp [M₂]
      rcases abs_lt.mp hd1 with ⟨h1a, h1b⟩
      rcases abs_lt.mp hd2 with ⟨h2a, h2b⟩
      refine abs_lt.mpr ⟨?_, ?_⟩
      · have hm1 : |x 1 - p.1| ≤ max (|x 1 - p.1|) (|x 2 - p.2|) := le_max_left _ _
        have hm2 : |x 2 - p.2| ≤ max (|x 1 - p.1|) (|x 2 - p.2|) := le_max_right _ _
        have : max (|x_star 1 - p.1|) (|x_star 2 - p.2|) <
            max (|x 1 - p.1|) (|x 2 - p.2|) + δ_pad :=
          max_lt (by linarith) (by linarith)
        linarith
      · have hm1 : |x_star 1 - p.1| ≤ max (|x_star 1 - p.1|) (|x_star 2 - p.2|) := le_max_left _ _
        have hm2 : |x_star 2 - p.2| ≤ max (|x_star 1 - p.1|) (|x_star 2 - p.2|) := le_max_right _ _
        have : max (|x 1 - p.1|) (|x 2 - p.2|) <
            max (|x_star 1 - p.1|) (|x_star 2 - p.2|) + δ_pad :=
          max_lt (by linarith) (by linarith)
        linarith

    have hRingPick : ∃ R₁ R₂ : ℝ,
        0 < R₁ ∧ R₁ < R₂ ∧ R₁ ≤ M₂ x_star ∧ M₂ x_star ≤ R₂ ∧
        ∀ x : R3, ‖x - x_star‖ < δ_pad →
          ((r_slit ≤ |M₂ x - r₀| ∧ |M₂ x - r₀| ≤ c_shell) ↔
            (R₁ ≤ M₂ x ∧ M₂ x ≤ R₂)) := by
      have hr_lt_cs : r_slit < c_shell := by dsimp [r_slit]; linarith [h_rslit_lt, hc_shell.1]
      rcases le_or_gt r₀ (M₂ x_star) with h_outer | h_inner
      · have h_abs_s : |M₂ x_star - r₀| = M₂ x_star - r₀ := abs_of_nonneg (by linarith)
        refine ⟨r₀ + r_slit, r₀ + c_shell, by linarith, by linarith,
          by linarith [hx_star_MK.2.1], by linarith [hx_star_MK.2.2], ?_⟩
        intro x hnorm
        have hlip := abs_lt.mp (hM2_lip x hnorm)
        have hx_pos : 0 < M₂ x - r₀ := by linarith [hx_star_MK.2.1]
        rw [abs_of_pos hx_pos]
        exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
      · have h_abs_s : |M₂ x_star - r₀| = r₀ - M₂ x_star := by
          rw [abs_of_neg (sub_neg.mpr h_inner)]; ring
        refine ⟨r₀ - c_shell, r₀ - r_slit, by linarith, by linarith,
          by linarith [hx_star_MK.2.2], by linarith [hx_star_MK.2.1], ?_⟩
        intro x hnorm
        have hlip := abs_lt.mp (hM2_lip x hnorm)
        have hx_neg : M₂ x - r₀ < 0 := by linarith [hx_star_MK.2.1]
        rw [abs_of_neg hx_neg]
        exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

    obtain ⟨R₁, R₂, hR₁_pos, hR₁_lt_R₂, hx_lo, hx_hi, hRingIff⟩ := hRingPick
    obtain ⟨ψ, hψ0, hPA_ψ, hInj_ψ, hNorm_ψ, hFrame_ψ⟩ :=
      hSquareFrameChart R₁ R₂ δ_pad x_star hR₁_pos hR₁_lt_R₂ hδ_pad_pos
        (by dsimp [x_star]; exact hy_x0_eq) hx_lo hx_hi

    let X_end_open : Set R3 :=
      {x : R3 | ℓ_b < |x 0| ∧ |x 0| < ℓ₂ + (ℓ₂ - ℓ_b) / 2 ∧
        r₀ - δ_r < M₂ x ∧ M₂ x < r₀ + δ_r}
    have hCont_M₂ : Continuous M₂ :=
      (((hCont_coord 1).sub continuous_const).abs).max (((hCont_coord 2).sub continuous_const).abs)
    have hOpen_Xend_open : IsOpen X_end_open :=
      (isOpen_lt continuous_const (hCont_coord 0).abs).inter
        ((isOpen_lt (hCont_coord 0).abs continuous_const).inter
          ((isOpen_lt continuous_const hCont_M₂).inter
            (isOpen_lt hCont_M₂ continuous_const)))
    have hSub_Xend_open : X_end_open ⊆ X_end :=
      fun _ ⟨h1, h2, h3, h4⟩ => ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3, le_of_lt h4⟩
    have hXend_open_sub_int : X_end_open ⊆ interior X_end :=
      interior_maximal hSub_Xend_open hOpen_Xend_open
    have hψ_in_open : ∀ u ∈ closedCube3 1, ψ u ∈ X_end_open := by
      intro u hu
      have hnorm := hNorm_ψ u hu
      have hc0 : |ψ u 0 - x_star 0| < δ_pad := by
        have hle : |ψ u 0 - x_star 0| ≤ ‖ψ u - x_star‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (ψ u - x_star) 0
        linarith
      have h_abs0 := abs_lt.mp (lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub (ψ u 0) (x_star 0)) hc0)
      have hx0_s : |x_star 0| = ℓ₂ := hy_x0_eq
      have hlip_M2 := abs_lt.mp (hM2_lip (ψ u) hnorm)
      have hstar_rad := abs_le.mp hx_star_MK.2.2
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hMaps_ψ_Xend : Set.MapsTo ψ (closedCube3 1) X_end :=
      fun u hu => interior_subset (hXend_open_sub_int (hψ_in_open u hu))

    let φ : R3 → R3 := fun u => h_tilde (ψ u)
    let U : Set R3 := φ '' closedCube3 1
    have hPA_φ : IsPiecewiseAffineMapOn (closedCube3 1) φ :=
      _hTK.1 (closedCube3 1) X_end ψ h_tilde hPA_ψ hMaps_ψ_Xend hPA_ht
    have hInj_φ : Set.InjOn φ (closedCube3 1) :=
      hInj_ht.comp hInj_ψ hMaps_ψ_Xend
    obtain ⟨φ_inv, hPLHomeo_φ⟩ := hPA_to_PLHomeo φ hPA_φ hInj_φ

    have hOpen_ψ_cube : IsOpen (ψ '' openCube3 1) :=
      _hTK.2.2.1 (closedCube3 1) (openCube3 1) ψ hCompactCube1 hPA_ψ hInj_ψ
        (hOpenCube 1) hCube1_sub_int
    have hSub_ψ_int : ψ '' openCube3 1 ⊆ interior X_end := by
      rintro x ⟨u, hu, rfl⟩
      exact hXend_open_sub_int (hψ_in_open u (hOpenSubClosed1 hu))
    have hOpen_φ_cube : IsOpen (φ '' openCube3 1) := by
      have hImgEq : φ '' openCube3 1 = h_tilde '' (ψ '' openCube3 1) :=
        (Set.image_image h_tilde ψ (openCube3 1)).symm
      rw [hImgEq]
      exact _hTK.2.2.1 X_end (ψ '' openCube3 1) h_tilde hComp_Xend hPA_ht hInj_ht
        hOpen_ψ_cube hSub_ψ_int
    have hy_intU : y ∈ interior U := by
      refine interior_maximal (Set.image_mono hOpenSubClosed1) hOpen_φ_cube ?_
      have hφ0 : φ 0 = y := by dsimp [φ]; rw [hψ0, hht_xstar]
      rw [← hφ0]
      exact Set.mem_image_of_mem φ hZero_in_openCube1

    have hUM_eq : U ∩ M_K = φ '' {u : R3 | u ∈ closedCube3 1 ∧ 0 ≤ u 2} := by
      ext z
      simp only [U, Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hzM⟩
        have hMK_u := (hMK_on_Xend (ψ u) (hMaps_ψ_Xend hu)).mp hzM
        have hRing_u := (hRingIff (ψ u) (hNorm_ψ u hu)).mp ⟨hMK_u.2.1, hMK_u.2.2⟩
        have hu2_nn : 0 ≤ u 2 := (hFrame_ψ u hu).mp ⟨hMK_u.1, hRing_u.1, hRing_u.2⟩
        exact ⟨u, ⟨hu, hu2_nn⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hu2_nn⟩, rfl⟩
        have hFr := (hFrame_ψ u hu).mpr hu2_nn
        have hRad := (hRingIff (ψ u) (hNorm_ψ u hu)).mpr ⟨hFr.2.1, hFr.2.2⟩
        have hzM : φ u ∈ M_K := (hMK_on_Xend (ψ u) (hMaps_ψ_Xend hu)).mpr ⟨hFr.1, hRad.1, hRad.2⟩
        exact ⟨⟨u, hu, rfl⟩, hzM⟩

    exact ⟨U, φ, φ_inv, hy_intU, hPLHomeo_φ, hUM_eq⟩


theorem sd2_active_join_stars_and_collar_sheets : ∀ (hStar : SlicePolygonStarProp)
      (h_tilde Φ_step : R3 → R3) (Y_m : Set R3)
      (p : ℝ × ℝ) (r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ : ℝ) (K : List AnnTri3)
      (c_shell c_slit η₀ R_box ε_top ε_bot : ℝ)
      (Ψ_K Φ_bic f₂_fn : R3 → ℝ) (π₀ ρ_out : R3 → R3)
      (cells_core cells_MK : List PolyCell3)
      (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cellsOfTet₁ : (Fin (combSd K₀).n × Fin (combSd K₀).n ×
                      Fin (combSd K₀).n × Fin (combSd K₀).n) → List PolyCell3)
      (planes_1 planes_2 : List (R3 × ℝ)) (G₁ : R3 → ℝ)
      (sgn : ℝ),
      Function.Injective h_tilde →
      (∀ i : Fin 3, IsGlobalPA (fun z => Φ_step z i)) →
      0 < δ_r → 4 * δ_r ≤ r₀ → 0 < μ_r → 2 * μ_r ≤ δ_r →
      0 < ℓ_a → ℓ_a < ℓ_b → ℓ_b < ℓ₁' → ℓ₁' < ℓ₂ →
      (sgn = 1 ∨ sgn = -1) →
      IsSd2CoreSlitBundle h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
        c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
        cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ →
      (let W_core : Set R3 :=
         {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧
           |max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|) - r₀| ≤ c_shell};
       let r_slit : ℝ := 2 * c_slit * η₀;
       ∃ (stars : List ((Fin (combSd K₀).n × Fin (combSd K₀).n ×
                         Fin (combSd K₀).n × Fin (combSd K₀).n) ×
                        PolyCell3 × R3 × List R3))
         (S_raw : List AnnTri3),
         IsSd2RawStarData K₀ V_S₀ sideOfSimp cellsOfTet₁ Ψ_K c_slit sgn stars S_raw ∧
         annSurfCarrier S_raw =
           {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * c_slit} ∧
         {y : R3 | y ∈ annSurfCarrier S_raw ∧ ℓ_b ≤ |Φ_step y 0|} =
           h_tilde '' ({x : R3 | ℓ_b ≤ x 0 ∧ x 0 ≤ ℓ₂ ∧
                         max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ + sgn * ε_top * r_slit} ∪
                       {x : R3 | -ℓ₂ ≤ x 0 ∧ x 0 ≤ -ℓ_b ∧
                         max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ + sgn * ε_bot * r_slit}) ∧
         (∀ t ∈ S_raw,
           |Φ_step t.1 0| < ℓ₂ ∧
           (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (annTriSet t)) ∧
           ((∀ y ∈ annTriSet t, |Φ_step y 0| ≤ ℓ_b) ∨
            ((∀ y ∈ annTriSet t, ℓ_b ≤ |Φ_step y 0|) ∧
             ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn h_tilde A (Φ_step '' annTriSet t))))) :=
by
  intro hStar h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
    c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
    cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ sgn
    _hInj_ht _hGPA_Φ _hδ_pos _hr₀_ge hμ_pos _hμ_le hℓa_pos hℓab hℓb1 hℓ12 hSgn hBundle
    W_core r_slit
  let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
  let F_core : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ₂}
  let K₁ : CombMan3 := combSd K₀
  let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin
  let V_S₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun u => (eV₁.symm u).1 ⊆ V_S₀)
  obtain ⟨hc_shell, hc_slit, hη₀_pos, hr_slit_lt, hRbox_pos, _hYm_sub, hε_top, hε_bot,
    _hLoc_K0, _hInj_K0, _hImg_K0, _hBdry_K0, _hOldBdry_K0, _hSimpBdry_K0,
    hLoc_K1, _hInj_K1, hImg_K1, _hBdry_K1,
    _hVS0_iff, _hVS0_bdry, _hSimp_VS0, _hOri_S0, _hCar_S0, _hChi_S0, _hFace_S0, _hUnique_t0,
    hSide_val, hSide_mono, _hLkConn, hCollar_u,
    _hCont_f2, hf2_bary, _hΨ_tilt, _hCont_Ψ, hBounds_Ψ, hZero_Ψ, _hOne_Ψ,
    hLeft_col, hSlit_bdry, hCol_Ψ,
    _hCont_bic, hAbs_bic, hBic_tet,
    hCells_eq, hPart_W, hTet1_props, hCell_props,
    _hComp_MK, _hPart_MK, _hGPA_G1, _hG1_eq, _hP1_grid, _hCells_G1, _hArr_G1,
    _hP2_grid, _hCells_G2, _hArr_G2,
    _hCont_π, hMaps_π, _hId_π, hπ_bary, _hRest_ρ⟩ := hBundle
  have hImg_K1' : K₁.geomMap '' K₁.carrier = W_core := hImg_K1
  have hPart_W_eq : W_core = {x : R3 | ∃ H ∈ cells_core, x ∈ polyCellSet H} := hPart_W.2.2
  have hπ_bary' : ∀ w ∈ K₁.carrier, f₂_fn (K₁.geomMap w) < 1 →
      π₀ (K₁.geomMap w) =
        K₁.geomMap (fun u => if u ∈ V_S₁ then w u / (1 - f₂_fn (K₁.geomMap w)) else 0) := hπ_bary

  
  have hc_pos : 0 < c_slit := by linarith [hc_slit.1]
  have hc_lt : c_slit < 3 / 4 := by linarith [hc_slit.2]
  have hc_le : c_slit ≤ 3 / 4 := le_of_lt hc_lt
  have hr_slit_pos : 0 < r_slit := mul_pos (mul_pos zero_lt_two hc_pos) hη₀_pos
  have hr_slit_le_shell : r_slit ≤ c_shell := by
    change 2 * c_slit * η₀ ≤ c_shell
    linarith [hc_shell.1, hr_slit_lt, hμ_pos]
  have hℓb2 : ℓ_b < ℓ₂ := lt_trans hℓb1 hℓ12

  
  have hFlag : ∀ t₁ ∈ K₁.tets, (tetFinset t₁ ∩ V_S₁).Nonempty →
      (∀ u ∈ tetFinset t₁, ((eV₁.symm u).1 ∩ V_S₀).Nonempty) ∧
      (∀ u₁ ∈ tetFinset t₁ \ V_S₁, ∀ u₂ ∈ tetFinset t₁ \ V_S₁,
        sideOfSimp (eV₁.symm u₁).1 = sideOfSimp (eV₁.symm u₂).1) := by
    intro t₁ ht₁ hInter
    have ht₁' : t₁ ∈ (combSd K₀).tets := ht₁
    dsimp only [combSd] at ht₁'
    rcases List.mem_map.mp ht₁' with ⟨⟨F, hF⟩, _, ht₁_eq⟩
    have hIsF : IsCombFlag4 F := by
      rcases Finset.mem_biUnion.mp hF with ⟨_, _, hFt⟩
      exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hFt).2
    have h12 : F.1 ⊆ F.2.1 := hIsF.2.2.2.2.1
    have h23 : F.2.1 ⊆ F.2.2.1 := hIsF.2.2.2.2.2.1
    have h34 : F.2.2.1 ⊆ F.2.2.2 := hIsF.2.2.2.2.2.2
    have h13 : F.1 ⊆ F.2.2.1 := h12.trans h23
    have h14 : F.1 ⊆ F.2.2.2 := h13.trans h34
    have h24 : F.2.1 ⊆ F.2.2.2 := h23.trans h34
    have hv_eval : ∀ (u : Fin K₁.n) (s : Finset (Fin K₀.n)) (hs : s ∈ combManSimps K₀),
        u = eV₁ ⟨s, hs⟩ → (eV₁.symm u).1 = s := by
      intro u s hs hu_eq
      rw [hu_eq, Equiv.symm_apply_apply]
    have hTet_verts : ∀ u ∈ tetFinset t₁,
        (eV₁.symm u).1 = F.1 ∨ (eV₁.symm u).1 = F.2.1 ∨
        (eV₁.symm u).1 = F.2.2.1 ∨ (eV₁.symm u).1 = F.2.2.2 := by
      intro u hu
      have hu_or : u = t₁.1 ∨ u = t₁.2.1 ∨ u = t₁.2.2.1 ∨ u = t₁.2.2.2 := by
        simpa only [tetFinset, Finset.mem_insert, Finset.mem_singleton] using hu
      split_ifs at ht₁_eq
      · rcases hu_or with h | h | h | h
        · exact Or.inl (hv_eval u _ _ (h.trans (congrArg (fun q => q.1) ht₁_eq.symm)))
        · exact Or.inr (Or.inl (hv_eval u _ _ (h.trans (congrArg (fun q => q.2.1) ht₁_eq.symm))))
        · exact Or.inr (Or.inr (Or.inl
            (hv_eval u _ _ (h.trans (congrArg (fun q => q.2.2.1) ht₁_eq.symm)))))
        · exact Or.inr (Or.inr (Or.inr
            (hv_eval u _ _ (h.trans (congrArg (fun q => q.2.2.2) ht₁_eq.symm)))))
      · rcases hu_or with h | h | h | h
        · exact Or.inl (hv_eval u _ _ (h.trans (congrArg (fun q => q.1) ht₁_eq.symm)))
        · exact Or.inr (Or.inr (Or.inl
            (hv_eval u _ _ (h.trans (congrArg (fun q => q.2.1) ht₁_eq.symm)))))
        · exact Or.inr (Or.inl (hv_eval u _ _ (h.trans (congrArg (fun q => q.2.2.1) ht₁_eq.symm))))
        · exact Or.inr (Or.inr (Or.inr
            (hv_eval u _ _ (h.trans (congrArg (fun q => q.2.2.2) ht₁_eq.symm)))))
    have hF1_sub : ∀ u ∈ tetFinset t₁, F.1 ⊆ (eV₁.symm u).1 := by
      intro u hu
      rcases hTet_verts u hu with h | h | h | h
      · rw [h]
      · rw [h]; exact h12
      · rw [h]; exact h13
      · rw [h]; exact h14
    have hChain : ∀ u₁ ∈ tetFinset t₁, ∀ u₂ ∈ tetFinset t₁,
        (eV₁.symm u₁).1 ⊆ (eV₁.symm u₂).1 ∨ (eV₁.symm u₂).1 ⊆ (eV₁.symm u₁).1 := by
      intro u₁ hu₁ u₂ hu₂
      rcases hTet_verts u₁ hu₁ with hA | hA | hA | hA <;>
        rcases hTet_verts u₂ hu₂ with hB | hB | hB | hB
      · rw [hA, hB]; exact Or.inl Finset.Subset.rfl
      · rw [hA, hB]; exact Or.inl h12
      · rw [hA, hB]; exact Or.inl h13
      · rw [hA, hB]; exact Or.inl h14
      · rw [hA, hB]; exact Or.inr h12
      · rw [hA, hB]; exact Or.inl Finset.Subset.rfl
      · rw [hA, hB]; exact Or.inl h23
      · rw [hA, hB]; exact Or.inl h24
      · rw [hA, hB]; exact Or.inr h13
      · rw [hA, hB]; exact Or.inr h23
      · rw [hA, hB]; exact Or.inl Finset.Subset.rfl
      · rw [hA, hB]; exact Or.inl h34
      · rw [hA, hB]; exact Or.inr h14
      · rw [hA, hB]; exact Or.inr h24
      · rw [hA, hB]; exact Or.inr h34
      · rw [hA, hB]; exact Or.inl Finset.Subset.rfl
    rcases hInter with ⟨u_star, hu_star⟩
    rcases Finset.mem_inter.mp hu_star with ⟨hu_tet, hu_VS1⟩
    have hu_sub_VS0 : (eV₁.symm u_star).1 ⊆ V_S₀ := (Finset.mem_filter.mp hu_VS1).2
    have hF1_VS0 : F.1 ⊆ V_S₀ := (hF1_sub u_star hu_tet).trans hu_sub_VS0
    have hCard1 : F.1.card = 1 := hIsF.1
    have hF1_ne : F.1.Nonempty := Finset.card_pos.mp (by omega)
    have hOverlap : ∀ u ∈ tetFinset t₁, ((eV₁.symm u).1 ∩ V_S₀).Nonempty := by
      intro u hu
      rcases hF1_ne with ⟨a₀, ha₀⟩
      exact ⟨a₀, Finset.mem_inter.mpr ⟨hF1_sub u hu ha₀, hF1_VS0 ha₀⟩⟩
    refine ⟨hOverlap, ?_⟩
    intro u₁ hu₁ u₂ hu₂
    rcases Finset.mem_sdiff.mp hu₁ with ⟨hu₁_tet, hu₁_nVS⟩
    rcases Finset.mem_sdiff.mp hu₂ with ⟨hu₂_tet, hu₂_nVS⟩
    have hnot₁ : ¬ ((eV₁.symm u₁).1 ⊆ V_S₀) := by
      intro hsub
      exact hu₁_nVS (Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hsub⟩)
    have hnot₂ : ¬ ((eV₁.symm u₂).1 ⊆ V_S₀) := by
      intro hsub
      exact hu₂_nVS (Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, hsub⟩)
    rcases hChain u₁ hu₁_tet u₂ hu₂_tet with hsub12 | hsub21
    · exact hSide_mono (eV₁.symm u₁).1 (eV₁.symm u₁).2 (eV₁.symm u₂).1 (eV₁.symm u₂).2
        hsub12 (hOverlap u₁ hu₁_tet) hnot₁
    · exact (hSide_mono (eV₁.symm u₂).1 (eV₁.symm u₂).2 (eV₁.symm u₁).1 (eV₁.symm u₁).2
        hsub21 (hOverlap u₂ hu₂_tet) hnot₂).symm

  
  have hPosSupport : ∀ t₁ ∈ K₁.tets, ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
      Ψ_K (K₁.geomMap w) = c_slit → ∃ u₀ ∈ tetFinset t₁ \ V_S₁, 0 < w u₀ := by
    intro t₁ ht₁ w hw hΨ_eq
    by_contra hNo
    have hw_car : w ∈ K₁.carrier := ⟨t₁, ht₁, hw⟩
    let y : R3 := K₁.geomMap w
    have hyW : y ∈ W_core := by
      rw [← hImg_K1']
      exact ⟨w, hw_car, rfl⟩
    have hw_zero_out : ∀ u ∈ Finset.univ \ V_S₁, w u = 0 := by
      intro u hu
      have hu_nVS : u ∉ V_S₁ := (Finset.mem_sdiff.mp hu).2
      by_cases hu_tet : u ∈ tetFinset t₁
      · have hu_sdiff : u ∈ tetFinset t₁ \ V_S₁ := Finset.mem_sdiff.mpr ⟨hu_tet, hu_nVS⟩
        have hle : w u ≤ 0 := not_lt.mp (fun hpos => hNo ⟨u, hu_sdiff, hpos⟩)
        exact le_antisymm hle (hw.1 u)
      · exact hw.2.2 u hu_tet
    have hf2_zero : f₂_fn y = 0 := by
      change f₂_fn (K₁.geomMap w) = 0
      rw [hf2_bary w hw_car]
      exact Finset.sum_eq_zero hw_zero_out
    have hπ_eq : π₀ y = y := by
      change π₀ (K₁.geomMap w) = K₁.geomMap w
      rw [hπ_bary' w hw_car (by change f₂_fn y < 1; rw [hf2_zero]; norm_num)]
      congr 1
      funext u
      split_ifs with hu
      · change w u / (1 - f₂_fn y) = w u
        rw [hf2_zero]
        ring
      · exact (hw_zero_out u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)).symm
    have hy_Fcore : y ∈ F_core := by
      rw [← hπ_eq]
      exact hMaps_π ⟨hyW, le_of_eq hΨ_eq⟩
    have hΨ_zero : Ψ_K y = 0 := (hZero_Ψ y hyW).mpr hy_Fcore
    have hΨ_c : Ψ_K y = c_slit := hΨ_eq
    linarith

  
  have hConvCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x₁ hx₁ x₂ hx₂ a b ha hb hab q hq
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ q.1 x₁ + b * inner ℝ q.1 x₂
        ≤ a * q.2 + b * q.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx₁ q hq) ha)
            (mul_le_mul_of_nonneg_left (hx₂ q hq) hb)
      _ = (a + b) * q.2 := by ring
      _ = q.2 := by rw [hab, one_mul]

  have hNodup_tets : K₁.tets.Nodup := List.Nodup.of_map tetFinset hLoc_K1.2.1

  have hNodup_cellsOfTet : ∀ t₁ ∈ K₁.tets, (cellsOfTet₁ t₁).Nodup := by
    intro t₁ ht₁
    let L := cellsOfTet₁ t₁
    have hPart := (hTet1_props t₁ ht₁).2.2.2.1
    rw [List.nodup_iff_injective_get]
    intro i j hij_eq
    by_contra hij_ne
    have hDisj := hPart.2.1 i j hij_ne
    have hEqElem : L[i] = L[j] := hij_eq
    rw [← hEqElem] at hDisj
    rcases hPart.1 L[i] (List.getElem_mem i.isLt) with ⟨x₀, hx₀⟩
    exact Set.disjoint_left.mp hDisj hx₀ hx₀

  let allPairs : List ((Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) × PolyCell3) :=
    K₁.tets.flatMap (fun t₁ => (cellsOfTet₁ t₁).map (fun H => (t₁, H)))
  have hNodup_allPairs : allPairs.Nodup := by
    dsimp only [allPairs]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro t₁ ht₁
      exact (hNodup_cellsOfTet t₁ ht₁).map (fun H₁ H₂ h => (Prod.mk.inj h).2)
    · refine hNodup_tets.imp ?_
      intro t₁ t₂ hne p hp₁ hp₂
      rcases List.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm

  let isActPair (pair : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) × PolyCell3) : Prop :=
    (tetFinset pair.1 ∩ V_S₁).Nonempty ∧
    (tetFinset pair.1 \ V_S₁).Nonempty ∧
    (∀ u ∈ tetFinset pair.1 \ V_S₁, sideOfSimp (eV₁.symm u).1 = sgn) ∧
    {y : R3 | y ∈ polyCellSet pair.2 ∧ Ψ_K y = c_slit}.Nonempty
  let candPairs := allPairs.filter (fun pair => @decide (isActPair pair) (Classical.propDecidable _))
  have hNodup_cand : candPairs.Nodup := hNodup_allPairs.filter _

  have hCand_mem : ∀ pair, pair ∈ candPairs ↔
      (pair.1 ∈ K₁.tets ∧ pair.2 ∈ cellsOfTet₁ pair.1) ∧ isActPair pair := by
    intro pair
    dsimp only [candPairs, allPairs]
    rw [List.mem_filter, @decide_eq_true_eq (isActPair pair) (Classical.propDecidable _),
      List.mem_flatMap]
    constructor
    · rintro ⟨⟨t₁, ht₁, hmap⟩, hact⟩
      rcases List.mem_map.mp hmap with ⟨H, hH, rfl⟩
      exact ⟨⟨ht₁, hH⟩, hact⟩
    · rintro ⟨⟨ht₁, hH⟩, hact⟩
      refine ⟨⟨pair.1, ht₁, List.mem_map.mpr ⟨pair.2, hH, ?_⟩⟩, hact⟩
      cases pair; rfl

  have hCand_core : ∀ x : {pair // pair ∈ candPairs}, x.1.2 ∈ cells_core := by
    intro x
    rcases (hCand_mem x.1).mp x.2 with ⟨⟨ht₁, hH⟩, _⟩
    rw [hCells_eq]
    exact List.mem_flatMap.mpr ⟨x.1.1, ht₁, hH⟩

  have hExAff : ∀ x : {pair // pair ∈ candPairs},
      ∃ wd : R3 × ℝ, ∀ y ∈ polyCellSet x.1.2, Ψ_K y = inner ℝ wd.1 y + wd.2 := by
    intro x
    obtain ⟨w, d, hwd⟩ := (hCell_props x.1.2 (hCand_core x)).2.2.2.2.1
    exact ⟨(w, d), hwd⟩

  have hExStar : ∀ x : {pair // pair ∈ candPairs},
      ∃ bq : R3 × List R3,
        IsSlicePolygonStar x.1.2 (Classical.choose (hExAff x)).1
          (c_slit - (Classical.choose (hExAff x)).2) 1 bq.1 bq.2 := by
    intro x
    let H := x.1.2
    have hH_core : H ∈ cells_core := hCand_core x
    let wd := Classical.choose (hExAff x)
    have hwd : ∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ wd.1 y + wd.2 :=
      Classical.choose_spec (hExAff x)
    obtain ⟨hBox, hNz, _, _, _, hNoVert⟩ := hCell_props H hH_core
    have hIntNe : (interior (polyCellSet H)).Nonempty := hPart_W.1 H hH_core
    rcases ((hCand_mem x.1).mp x.2).2.2.2.2 with ⟨y₀, hy₀H, hy₀Ψ⟩
    have hSliceNe : {y : R3 | y ∈ polyCellSet H ∧ inner ℝ wd.1 y = c_slit - wd.2}.Nonempty := by
      refine ⟨y₀, hy₀H, ?_⟩
      have := hwd y₀ hy₀H
      linarith
    have hSliceNoVert : ∀ q₁ ∈ H, ∀ q₂ ∈ H, ∀ q₃ ∈ H,
        det3Vec q₁.1 q₂.1 q₃.1 ≠ 0 →
        pullbackSolve3 q₁ q₂ q₃ ∈ polyCellSet H →
        inner ℝ wd.1 (pullbackSolve3 q₁ q₂ q₃) ≠ c_slit - wd.2 := by
      intro q₁ hq₁ q₂ hq₂ q₃ hq₃ hdet hmem heq
      have hΨ_v := hwd (pullbackSolve3 q₁ q₂ q₃) hmem
      exact hNoVert q₁ hq₁ q₂ hq₂ q₃ hq₃ hdet hmem (by linarith)
    obtain ⟨b_H, qs_H, hStar_x⟩ :=
      hStar R_box H wd.1 (c_slit - wd.2) 1 hRbox_pos hBox hIntNe hNz (Or.inl rfl)
        hSliceNe hSliceNoVert
    exact ⟨(b_H, qs_H), hStar_x⟩

  let stars : List ((Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) × PolyCell3 × R3 × List R3) :=
    candPairs.attach.map (fun x =>
      let bq := Classical.choose (hExStar x)
      (x.1.1, x.1.2, bq.1, bq.2))
  let S_raw : List AnnTri3 := stars.flatMap (fun s => pullbackStarTris s.2.2.1 s.2.2.2)

  have hStars_map : stars.map (fun s => (s.1, s.2.1)) = candPairs := by
    dsimp only [stars]
    rw [List.map_map]
    have hfn : ((fun s : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) × PolyCell3 × R3 × List R3 =>
        (s.1, s.2.1)) ∘
        fun x : {pair // pair ∈ candPairs} =>
          let bq := Classical.choose (hExStar x)
          (x.1.1, x.1.2, bq.1, bq.2)) = Subtype.val := by
      funext x
      rcases x with ⟨⟨_, _⟩, _⟩
      rfl
    rw [hfn]
    exact List.attach_map_subtype_val candPairs

  have hRaw : IsSd2RawStarData K₀ V_S₀ sideOfSimp cellsOfTet₁ Ψ_K c_slit sgn stars S_raw := by
    refine ⟨?_, rfl, ?_, ?_⟩
    · rw [hStars_map]
      exact hNodup_cand
    · intro t₁ H
      rw [hStars_map, hCand_mem (t₁, H)]
      dsimp only [isActPair]
      tauto
    · intro s hs
      dsimp only [stars] at hs
      rcases List.mem_map.mp hs with ⟨x, _, rfl⟩
      exact ⟨(Classical.choose (hExAff x)).1, (Classical.choose (hExAff x)).2,
        Classical.choose_spec (hExAff x), Classical.choose_spec (hExStar x)⟩

  have hTriAff : ∀ t ∈ S_raw,
      |Φ_step t.1 0| < ℓ₂ ∧
      (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (annTriSet t)) ∧
      ((∀ y ∈ annTriSet t, |Φ_step y 0| ≤ ℓ_b) ∨
       ((∀ y ∈ annTriSet t, ℓ_b ≤ |Φ_step y 0|) ∧
        ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn h_tilde A (Φ_step '' annTriSet t))) := by
    intro t ht
    rcases List.mem_flatMap.mp ht with ⟨s, hs, ht_star⟩
    have hs_pair : (s.1, s.2.1) ∈ stars.map (fun s' => (s'.1, s'.2.1)) :=
      List.mem_map.mpr ⟨s, hs, rfl⟩
    have hs_act := (hRaw.2.2.1 s.1 s.2.1).mp hs_pair
    have hH_core : s.2.1 ∈ cells_core := by
      rw [hCells_eq]
      exact List.mem_flatMap.mpr ⟨s.1, hs_act.1, hs_act.2.2.2.2.1⟩
    have hSubW : polyCellSet s.2.1 ⊆ W_core := by
      intro z hz
      rw [hPart_W_eq]
      exact ⟨s.2.1, hH_core, hz⟩
    obtain ⟨w_H, d_H, hAffΨ, hSlice⟩ := hRaw.2.2.2 s hs
    dsimp only [pullbackStarTris] at ht_star
    rcases List.mem_map.mp ht_star with ⟨j, _, rfl⟩
    let b_H := s.2.2.1
    let qs := s.2.2.2
    have hb_intH : b_H ∈ interior (polyCellSet s.2.1) := hSlice.2.2.1
    have hb_H : b_H ∈ polyCellSet s.2.1 := interior_subset hb_intH
    have hb_intW : b_H ∈ interior W_core := interior_mono hSubW hb_intH
    have hb_W : b_H ∈ W_core := hSubW hb_H
    have hΨ_b : Ψ_K b_H = c_slit := by
      have h1 := hAffΨ b_H hb_H
      have h2 : inner ℝ w_H b_H = c_slit - d_H := hSlice.2.2.2.1
      linarith
    have hb_lt : |Φ_step b_H 0| < ℓ₂ := by
      refine lt_of_le_of_ne hb_W.2.1 ?_
      intro hEq
      have hb_bdry := (hSlit_bdry b_H hb_W hΨ_b).2.mpr hEq
      exact hb_bdry.2 hb_intW
    have hq1_H : (qs[j.val]'j.isLt) ∈ polyCellSet s.2.1 :=
      (hSlice.2.2.2.2.1 _ (List.getElem_mem j.isLt)).1.1
    have hq2_H : (qs[(j.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ∈
        polyCellSet s.2.1 :=
      (hSlice.2.2.2.2.1 _ (List.getElem_mem _)).1.1
    have hTriSubH : annTriSet (b_H, qs[j.val]'j.isLt,
        qs[(j.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ⊆
        polyCellSet s.2.1 := by
      refine convexHull_min ?_ (hConvCell s.2.1)
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact hb_H
      · exact hq1_H
      · exact hq2_H
    obtain ⟨_, _, ⟨B, hB⟩, hDichot, _, _⟩ := hCell_props s.2.1 hH_core
    refine ⟨hb_lt, ⟨B, hB.mono hTriSubH⟩, ?_⟩
    rcases hDichot with hLe | ⟨hGe, A, hA⟩
    · exact Or.inl (fun y hy => hLe y (hTriSubH hy))
    · exact Or.inr ⟨fun y hy => hGe y (hTriSubH hy), ⟨A, hA.mono (Set.image_mono hTriSubH)⟩⟩

  
  have hInnerCross : ∀ u v w : R3, inner ℝ (crossR3 u v) w = det3Vec u v w := by
    intro u v w
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [crossR3, BraidClosure.mkR3, det3Vec, RCLike.inner_apply, conj_trivial]
    dsimp
    ring

  have hCramerVec : ∀ (u v w d : R3), det3Vec u v w ≠ 0 →
      (inner ℝ (crossR3 v w) d / det3Vec u v w) • u +
      (inner ℝ (crossR3 w u) d / det3Vec u v w) • v +
      (inner ℝ (crossR3 u v) d / det3Vec u v w) • w = d := by
    intro u v w d hD
    rw [hInnerCross, hInnerCross, hInnerCross]
    ext i
    fin_cases i <;> {
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      field_simp [hD]
      unfold det3Vec
      ring
    }

  have hTetCramer : ∀ t₁ ∈ K₁.tets,
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      ∀ x ∈ polyCellSet (tetCell T),
        ∃ w ∈ simplexCarrier K₁.n (tetFinset t₁), K₁.geomMap w = x := by
    intro t₁ ht₁ T x hx
    have hDet : 0 < tetDet T := (hTet1_props t₁ ht₁).1
    have hDet_ne : tetDet T ≠ 0 := ne_of_gt hDet
    have hq1 : (-tetNormal1 T, inner ℝ (-tetNormal1 T) T.1) ∈ tetCell T := by
      simp [tetCell]
    have hq2 : (-tetNormal2 T, inner ℝ (-tetNormal2 T) T.1) ∈ tetCell T := by
      simp [tetCell]
    have hq3 : (-tetNormal3 T, inner ℝ (-tetNormal3 T) T.1) ∈ tetCell T := by
      simp [tetCell]
    have hq0 : (tetNormal0 T, inner ℝ (tetNormal0 T) T.1 + tetDet T) ∈ tetCell T := by
      simp [tetCell]
    have hn1 : 0 ≤ inner ℝ (tetNormal1 T) (x - T.1) := by
      have h := hx _ hq1
      rw [inner_neg_left, inner_neg_left] at h
      rw [inner_sub_right]
      linarith
    have hn2 : 0 ≤ inner ℝ (tetNormal2 T) (x - T.1) := by
      have h := hx _ hq2
      rw [inner_neg_left, inner_neg_left] at h
      rw [inner_sub_right]
      linarith
    have hn3 : 0 ≤ inner ℝ (tetNormal3 T) (x - T.1) := by
      have h := hx _ hq3
      rw [inner_neg_left, inner_neg_left] at h
      rw [inner_sub_right]
      linarith
    have hn0 : inner ℝ (tetNormal0 T) (x - T.1) ≤ tetDet T := by
      have h := hx _ hq0
      rw [inner_sub_right]
      linarith
    let b₀ := tetBary0 T x
    let b₁ := tetBary1 T x
    let b₂ := tetBary2 T x
    let b₃ := tetBary3 T x
    have hb₁ : 0 ≤ b₁ := div_nonneg hn1 (le_of_lt hDet)
    have hb₂ : 0 ≤ b₂ := div_nonneg hn2 (le_of_lt hDet)
    have hb₃ : 0 ≤ b₃ := div_nonneg hn3 (le_of_lt hDet)
    have hb_sum_le : b₁ + b₂ + b₃ ≤ 1 := by
      dsimp only [b₁, b₂, b₃, tetBary1, tetBary2, tetBary3]
      rw [← add_div, ← add_div, div_le_one hDet]
      simpa only [tetNormal0, inner_add_left] using hn0
    have hb₀ : 0 ≤ b₀ := by
      dsimp only [b₀, tetBary0, b₁, b₂, b₃]
      linarith
    have hRecon : b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2 = x := by
      have hVec := hCramerVec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) (x - T.1) hDet_ne
      have hLin : b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2 =
          T.1 + (b₁ • (T.2.1 - T.1) + b₂ • (T.2.2.1 - T.1) + b₃ • (T.2.2.2 - T.1)) := by
        dsimp only [b₀, tetBary0, b₁, b₂, b₃]
        module
      rw [hLin]
      change T.1 +
        ((inner ℝ (crossR3 (T.2.2.1 - T.1) (T.2.2.2 - T.1)) (x - T.1) /
            det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1)) • (T.2.1 - T.1) +
         (inner ℝ (crossR3 (T.2.2.2 - T.1) (T.2.1 - T.1)) (x - T.1) /
            det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1)) • (T.2.2.1 - T.1) +
         (inner ℝ (crossR3 (T.2.1 - T.1) (T.2.2.1 - T.1)) (x - T.1) /
            det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1)) • (T.2.2.2 - T.1)) = x
      rw [hVec, add_sub_cancel]
    let w : Fin K₁.n → ℝ := fun u =>
      (if u = t₁.1 then b₀ else 0) +
      (if u = t₁.2.1 then b₁ else 0) +
      (if u = t₁.2.2.1 then b₂ else 0) +
      (if u = t₁.2.2.2 then b₃ else 0)
    refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro u
      dsimp only [w]
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
      · split_ifs <;> linarith
      · split_ifs <;> linarith
      · split_ifs <;> linarith
      · split_ifs <;> linarith
    · dsimp only [w]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [b₀, tetBary0, b₁, b₂, b₃]
      ring
    · intro u hu
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      rcases hu with ⟨h0, h1, h2, h3⟩
      simp only [w, h0, h1, h2, h3, ↓reduceIte, add_zero]
    · dsimp only [CombMan3.geomMap, w]
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hRecon

  have hInTetCellOf : ∀ (T : Tet3) (y : R3),
      0 ≤ inner ℝ (tetNormal1 T) (y - T.1) →
      0 ≤ inner ℝ (tetNormal2 T) (y - T.1) →
      0 ≤ inner ℝ (tetNormal3 T) (y - T.1) →
      inner ℝ (tetNormal0 T) (y - T.1) ≤ tetDet T →
      y ∈ polyCellSet (tetCell T) := by
    intro T y h1 h2 h3 h0 q hq
    simp only [tetCell, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [inner_neg_left, inner_neg_left]; rw [inner_sub_right] at h1; linarith
    · rw [inner_neg_left, inner_neg_left]; rw [inner_sub_right] at h2; linarith
    · rw [inner_neg_left, inner_neg_left]; rw [inner_sub_right] at h3; linarith
    · rw [inner_sub_right] at h0; linarith

  have hVertsInTet : ∀ t₁ ∈ K₁.tets,
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      (∀ u ∈ tetFinset t₁, K₁.pos u ∈ polyCellSet (tetCell T)) ∧
      (∀ w ∈ simplexCarrier K₁.n (tetFinset t₁), K₁.geomMap w ∈ polyCellSet (tetCell T)) := by
    intro t₁ ht₁ T
    have hDet : 0 ≤ tetDet T := le_of_lt (hTet1_props t₁ ht₁).1
    have hV0 : T.1 ∈ polyCellSet (tetCell T) := by
      refine hInTetCellOf T T.1 ?_ ?_ ?_ ?_ <;> simp [sub_self, hDet]
    have hV1 : T.2.1 ∈ polyCellSet (tetCell T) := by
      have e1 : inner ℝ (tetNormal1 T) (T.2.1 - T.1) = tetDet T := by
        dsimp only [tetNormal1, tetDet]; rw [hInnerCross]; unfold det3Vec; ring
      have e2 : inner ℝ (tetNormal2 T) (T.2.1 - T.1) = 0 := by
        dsimp only [tetNormal2]; rw [hInnerCross]; unfold det3Vec; ring
      have e3 : inner ℝ (tetNormal3 T) (T.2.1 - T.1) = 0 := by
        dsimp only [tetNormal3]; rw [hInnerCross]; unfold det3Vec; ring
      have e0 : inner ℝ (tetNormal0 T) (T.2.1 - T.1) = tetDet T := by
        dsimp only [tetNormal0]; rw [inner_add_left, inner_add_left, e1, e2, e3]; ring
      exact hInTetCellOf T T.2.1 (by linarith) (by linarith) (by linarith) (by linarith)
    have hV2 : T.2.2.1 ∈ polyCellSet (tetCell T) := by
      have e1 : inner ℝ (tetNormal1 T) (T.2.2.1 - T.1) = 0 := by
        dsimp only [tetNormal1]; rw [hInnerCross]; unfold det3Vec; ring
      have e2 : inner ℝ (tetNormal2 T) (T.2.2.1 - T.1) = tetDet T := by
        dsimp only [tetNormal2, tetDet]; rw [hInnerCross]; unfold det3Vec; ring
      have e3 : inner ℝ (tetNormal3 T) (T.2.2.1 - T.1) = 0 := by
        dsimp only [tetNormal3]; rw [hInnerCross]; unfold det3Vec; ring
      have e0 : inner ℝ (tetNormal0 T) (T.2.2.1 - T.1) = tetDet T := by
        dsimp only [tetNormal0]; rw [inner_add_left, inner_add_left, e1, e2, e3]; ring
      exact hInTetCellOf T T.2.2.1 (by linarith) (by linarith) (by linarith) (by linarith)
    have hV3 : T.2.2.2 ∈ polyCellSet (tetCell T) := by
      have e1 : inner ℝ (tetNormal1 T) (T.2.2.2 - T.1) = 0 := by
        dsimp only [tetNormal1]; rw [hInnerCross]; unfold det3Vec; ring
      have e2 : inner ℝ (tetNormal2 T) (T.2.2.2 - T.1) = 0 := by
        dsimp only [tetNormal2]; rw [hInnerCross]; unfold det3Vec; ring
      have e3 : inner ℝ (tetNormal3 T) (T.2.2.2 - T.1) = tetDet T := by
        dsimp only [tetNormal3, tetDet]; exact hInnerCross _ _ _
      have e0 : inner ℝ (tetNormal0 T) (T.2.2.2 - T.1) = tetDet T := by
        dsimp only [tetNormal0]; rw [inner_add_left, inner_add_left, e1, e2, e3]; ring
      exact hInTetCellOf T T.2.2.2 (by linarith) (by linarith) (by linarith) (by linarith)
    have hVerts : ∀ u ∈ tetFinset t₁, K₁.pos u ∈ polyCellSet (tetCell T) := by
      intro u hu
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hV0
      · exact hV1
      · exact hV2
      · exact hV3
    refine ⟨hVerts, ?_⟩
    intro w hw
    have hSumW : ∑ u ∈ tetFinset t₁, w u = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ _)]
      · exact hw.2.1
      · intro u _ hu; exact hw.2.2 u hu
    have hGeomEq : K₁.geomMap w = ∑ u ∈ tetFinset t₁, w u • K₁.pos u := by
      dsimp only [CombMan3.geomMap]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro u _ hu
      rw [hw.2.2 u hu, zero_smul]
    rw [hGeomEq]
    exact (hConvCell (tetCell T)).sum_mem (fun u _ => hw.1 u) hSumW hVerts

  have hJoinNonemptyOfSlit : ∀ t₁ ∈ K₁.tets, ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
      Ψ_K (K₁.geomMap w) = c_slit → (tetFinset t₁ ∩ V_S₁).Nonempty := by
    intro t₁ ht₁ w hw hΨ_eq
    by_contra hNot
    have hInterEmpty : tetFinset t₁ ∩ V_S₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNot
    have hw_car : w ∈ K₁.carrier := ⟨t₁, ht₁, hw⟩
    have hyW : K₁.geomMap w ∈ W_core := by
      rw [← hImg_K1']
      exact ⟨w, hw_car, rfl⟩
    have hf2_one : f₂_fn (K₁.geomMap w) = 1 := by
      rw [hf2_bary w hw_car]
      rw [Finset.sum_subset (Finset.sdiff_subset : Finset.univ \ V_S₁ ⊆ Finset.univ)]
      · exact hw.2.1
      · intro u _ hu_not_sdiff
        by_cases hu_tet : u ∈ tetFinset t₁
        · exfalso
          have hu_VS : u ∈ V_S₁ := by
            by_contra hu_nVS
            exact hu_not_sdiff (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_nVS⟩)
          have hmem : u ∈ tetFinset t₁ ∩ V_S₁ := Finset.mem_inter.mpr ⟨hu_tet, hu_VS⟩
          rw [hInterEmpty] at hmem
          simp at hmem
        · exact hw.2.2 u hu_tet
    have hle := (hBounds_Ψ (K₁.geomMap w) hyW).2.1
    linarith

  have hAbsSgn : |sgn * c_slit| = c_slit := by
    rcases hSgn with rfl | rfl
    · rw [one_mul, abs_of_pos hc_pos]
    · rw [neg_one_mul, abs_neg, abs_of_pos hc_pos]

  
  have hCarrier : annSurfCarrier S_raw =
      {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * c_slit} := by
    ext y
    constructor
    · rintro ⟨t, ht_Sraw, hy_tri⟩
      rw [hRaw.2.1] at ht_Sraw
      rcases List.mem_flatMap.mp ht_Sraw with ⟨s, hs_stars, ht_star⟩
      have hs_pair : (s.1, s.2.1) ∈ stars.map (fun s' => (s'.1, s'.2.1)) :=
        List.mem_map.mpr ⟨s, hs_stars, rfl⟩
      have hs_act := (hRaw.2.2.1 s.1 s.2.1).mp hs_pair
      obtain ⟨w_H, d_H, hAffΨ, hSlice⟩ := hRaw.2.2.2 s hs_stars
      have hy_surf : y ∈ annSurfCarrier (pullbackStarTris s.2.2.1 s.2.2.2) :=
        ⟨t, ht_star, hy_tri⟩
      rw [← hSlice.2.2.2.2.2.1] at hy_surf
      have hy_H : y ∈ polyCellSet s.2.1 := hy_surf.1
      have hΨ_y : Ψ_K y = c_slit := by
        have h1 := hAffΨ y hy_H
        have h2 : inner ℝ w_H y = c_slit - d_H := hy_surf.2
        linarith
      have hH_core : s.2.1 ∈ cells_core := by
        rw [hCells_eq]
        exact List.mem_flatMap.mpr ⟨s.1, hs_act.1, hs_act.2.2.2.2.1⟩
      have hy_W : y ∈ W_core := by
        rw [hPart_W_eq]
        exact ⟨s.2.1, hH_core, hy_H⟩
      have hy_tet : y ∈ polyCellSet
          (tetCell (K₁.pos s.1.1, K₁.pos s.1.2.1, K₁.pos s.1.2.2.1, K₁.pos s.1.2.2.2)) := by
        rw [(hTet1_props s.1 hs_act.1).2.2.2.1.2.2]
        exact ⟨s.2.1, hs_act.2.2.2.2.1, hy_H⟩
      obtain ⟨w, hw, hw_eq⟩ := hTetCramer s.1 hs_act.1 y hy_tet
      obtain ⟨u₀, hu₀, hw_u₀⟩ := hPosSupport s.1 hs_act.1 w hw (by rw [hw_eq, hΨ_y])
      have hBic := hBic_tet s.1 hs_act.1 w hw
        (by change Ψ_K (K₁.geomMap w) ≤ 3 / 4; rw [hw_eq, hΨ_y]; exact hc_le) u₀ hu₀ hw_u₀
      change Φ_bic (K₁.geomMap w) = sideOfSimp (eV₁.symm u₀).1 * Ψ_K (K₁.geomMap w) at hBic
      rw [hw_eq, hs_act.2.2.2.1 u₀ hu₀, hΨ_y] at hBic
      exact ⟨hy_W, by linarith [hΨ_y, hc_lt], hBic⟩
    · rintro ⟨hy_W, hy34, hy_bic⟩
      have hΨ_y : Ψ_K y = c_slit := by
        have h := hAbs_bic y hy_W hy34
        rw [hy_bic, hAbsSgn] at h
        exact h.symm
      have hy_W' := hy_W
      rw [hPart_W_eq] at hy_W'
      rcases hy_W' with ⟨H, hH_core, hy_H⟩
      rw [hCells_eq] at hH_core
      rcases List.mem_flatMap.mp hH_core with ⟨t₁, ht₁, hH_tet⟩
      have hy_tet : y ∈ polyCellSet
          (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) := by
        rw [(hTet1_props t₁ ht₁).2.2.2.1.2.2]
        exact ⟨H, hH_tet, hy_H⟩
      obtain ⟨w, hw, hw_eq⟩ := hTetCramer t₁ ht₁ y hy_tet
      have hInter_ne : (tetFinset t₁ ∩ V_S₁).Nonempty :=
        hJoinNonemptyOfSlit t₁ ht₁ w hw (by rw [hw_eq, hΨ_y])
      obtain ⟨u₀, hu₀, hw_u₀⟩ := hPosSupport t₁ ht₁ w hw (by rw [hw_eq, hΨ_y])
      have hBic := hBic_tet t₁ ht₁ w hw
        (by change Ψ_K (K₁.geomMap w) ≤ 3 / 4; rw [hw_eq]; exact hy34) u₀ hu₀ hw_u₀
      change Φ_bic (K₁.geomMap w) = sideOfSimp (eV₁.symm u₀).1 * Ψ_K (K₁.geomMap w) at hBic
      rw [hw_eq, hy_bic, hΨ_y] at hBic
      have hSide_u₀ : sideOfSimp (eV₁.symm u₀).1 = sgn :=
        mul_right_cancel₀ (ne_of_gt hc_pos) hBic.symm
      have hSide_all : ∀ u ∈ tetFinset t₁ \ V_S₁, sideOfSimp (eV₁.symm u).1 = sgn :=
        fun u hu => ((hFlag t₁ ht₁ hInter_ne).2 u hu u₀ hu₀).trans hSide_u₀
      have hPair_mem : (t₁, H) ∈ stars.map (fun s' => (s'.1, s'.2.1)) :=
        (hRaw.2.2.1 t₁ H).mpr ⟨ht₁, hInter_ne, ⟨u₀, hu₀⟩, hSide_all, hH_tet, ⟨y, hy_H, hΨ_y⟩⟩
      rcases List.mem_map.mp hPair_mem with ⟨s, hs_stars, hs_eq⟩
      have hs2 : s.2.1 = H := (Prod.mk.inj hs_eq).2
      obtain ⟨w_H, d_H, hAffΨ, hSlice⟩ := hRaw.2.2.2 s hs_stars
      have hy_sH : y ∈ polyCellSet s.2.1 := by rwa [hs2]
      have hy_PH : y ∈ {z : R3 | z ∈ polyCellSet s.2.1 ∧ inner ℝ w_H z = c_slit - d_H} := by
        refine ⟨hy_sH, ?_⟩
        have := hAffΨ y hy_sH
        linarith [hΨ_y]
      rw [hSlice.2.2.2.2.2.1] at hy_PH
      rcases hy_PH with ⟨t, ht_star, hy_tri⟩
      exact ⟨t, by rw [hRaw.2.1]; exact List.mem_flatMap.mpr ⟨s, hs_stars, ht_star⟩, hy_tri⟩

  
  have hActiveVertForSlit : ∀ y ∈ W_core, Ψ_K y = c_slit →
      ∃ t₁ ∈ K₁.tets, ∃ u₁ ∈ tetFinset t₁ \ V_S₁,
        ((eV₁.symm u₁).1 ∩ V_S₀).Nonempty ∧
        Φ_bic y = sideOfSimp (eV₁.symm u₁).1 * c_slit ∧
        y ∈ polyCellSet (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) ∧
        K₁.pos u₁ ∈ polyCellSet
          (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) := by
    intro y hy_W hΨ_y
    have hy_img : y ∈ K₁.geomMap '' K₁.carrier := by rwa [hImg_K1']
    rcases hy_img with ⟨w, ⟨t₁, ht₁, hw⟩, hw_eq⟩
    have hInter_ne : (tetFinset t₁ ∩ V_S₁).Nonempty :=
      hJoinNonemptyOfSlit t₁ ht₁ w hw (by rw [hw_eq, hΨ_y])
    obtain ⟨u₁, hu₁, hw_u₁⟩ := hPosSupport t₁ ht₁ w hw (by rw [hw_eq, hΨ_y])
    have hu₁_tet : u₁ ∈ tetFinset t₁ := (Finset.mem_sdiff.mp hu₁).1
    have hOverlap_u₁ : ((eV₁.symm u₁).1 ∩ V_S₀).Nonempty :=
      (hFlag t₁ ht₁ hInter_ne).1 u₁ hu₁_tet
    have hBic := hBic_tet t₁ ht₁ w hw
      (by change Ψ_K (K₁.geomMap w) ≤ 3 / 4; rw [hw_eq, hΨ_y]; exact hc_le) u₁ hu₁ hw_u₁
    change Φ_bic (K₁.geomMap w) = sideOfSimp (eV₁.symm u₁).1 * Ψ_K (K₁.geomMap w) at hBic
    rw [hw_eq, hΨ_y] at hBic
    have hVT := hVertsInTet t₁ ht₁
    have hy_tet : y ∈ polyCellSet
        (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) := by
      rw [← hw_eq]
      exact hVT.2 w hw
    exact ⟨t₁, ht₁, u₁, hu₁, hOverlap_u₁, hBic, hy_tet, hVT.1 u₁ hu₁_tet⟩

  have hCollarSupHelper : ∀ (x : R3) (ε_end : ℝ),
      (ε_end = 1 ∨ ε_end = -1) →
      ℓ_b ≤ |x 0| →
      |x 0| ≤ ℓ₂ →
      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ + sgn * ε_end * r_slit →
      (∀ u₁ ∈ Finset.univ \ V_S₁,
        u₁ ∈ Finset.univ.filter (fun w => ((eV₁.symm w).1 ∩ V_S₀).Nonempty) →
        ∀ t₁ ∈ K₁.tets,
        h_tilde x ∈ polyCellSet
          (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) →
        K₁.pos u₁ ∈ polyCellSet
          (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) →
        Φ_step (h_tilde x) = x →
        0 < sideOfSimp (eV₁.symm u₁).1 * ε_end * (ρ_step (K₁.pos u₁) - r₀)) →
      h_tilde x ∈ annSurfCarrier S_raw ∧ ℓ_b ≤ |Φ_step (h_tilde x) 0| := by
    intro x ε_end hε_end hℓb_x hℓ2_x hMx_eq hEndCollar
    let M_x := max (|x 1 - p.1|) (|x 2 - p.2|)
    have hSgnEnd : sgn * ε_end = 1 ∨ sgn * ε_end = -1 := by
      rcases hSgn with rfl | rfl <;> rcases hε_end with rfl | rfl <;> norm_num
    have hAbsM : |M_x - r₀| = r_slit := by
      have hsub : M_x - r₀ = (sgn * ε_end) * r_slit := by
        dsimp only [M_x]
        linarith [hMx_eq]
      rw [hsub]
      rcases hSgnEnd with h1 | h1 <;> rw [h1]
      · rw [one_mul, abs_of_pos hr_slit_pos]
      · rw [neg_one_mul, abs_neg, abs_of_pos hr_slit_pos]
    obtain ⟨hy_W, hΦ_hx, hΨ_min⟩ := hCol_Ψ x hℓb_x hℓ2_x (by
      change |M_x - r₀| ≤ c_shell
      rw [hAbsM]
      exact hr_slit_le_shell)
    have hDiv : |M_x - r₀| / (2 * η₀) = c_slit := by
      rw [hAbsM]
      dsimp only [r_slit]
      have h2η : (2 * η₀ : ℝ) ≠ 0 := by linarith
      field_simp [h2η]
    have hΨ_y : Ψ_K (h_tilde x) = c_slit := by
      change Ψ_K (h_tilde x) = min 1
        (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂_fn (h_tilde x)) (|M_x - r₀| / (2 * η₀))) at hΨ_min
      have hMin1 : min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂_fn (h_tilde x)) c_slit = c_slit :=
        min_eq_right (by linarith [(hBounds_Ψ (h_tilde x) hy_W).1])
      rw [hΨ_min, hDiv, hMin1, min_eq_right (by linarith)]
    obtain ⟨t₁, ht₁, u₁, hu₁, hOverlap_u₁, hBic_u₁, hy_tet, hz₁_tet⟩ :=
      hActiveVertForSlit (h_tilde x) hy_W hΨ_y
    let σ := sideOfSimp (eV₁.symm u₁).1
    have hu₁_nVS : u₁ ∉ V_S₁ := (Finset.mem_sdiff.mp hu₁).2
    have hnot_sub : ¬ ((eV₁.symm u₁).1 ⊆ V_S₀) := fun hsub =>
      hu₁_nVS (Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hsub⟩)
    have hσ_val : σ = 1 ∨ σ = -1 :=
      hSide_val (eV₁.symm u₁).1 (eV₁.symm u₁).2 hOverlap_u₁ hnot_sub
    have hu₁_univ : u₁ ∈ Finset.univ \ V_S₁ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₁, hu₁_nVS⟩
    have hu₁_filt : u₁ ∈ Finset.univ.filter (fun w => ((eV₁.symm w).1 ∩ V_S₀).Nonempty) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hOverlap_u₁⟩
    have hPosProd : 0 < σ * ε_end * (ρ_step (K₁.pos u₁) - r₀) :=
      hEndCollar u₁ hu₁_univ hu₁_filt t₁ ht₁ hy_tet hz₁_tet hΦ_hx
    have hρ_y : ρ_step (h_tilde x) - r₀ = sgn * ε_end * r_slit := by
      dsimp only [ρ_step]
      rw [hΦ_hx]
      linarith [hMx_eq]
    have hσ_eq_sgn : σ = sgn := by
      rcases (hTet1_props t₁ ht₁).2.1 with hR_pos | hR_neg
      · have hy_r := hR_pos (h_tilde x) hy_tet
        rw [hρ_y] at hy_r
        have hz_r := hR_pos (K₁.pos u₁) hz₁_tet
        rcases hσ_val with hσ1 | hσ1 <;> rcases hSgn with rfl | rfl <;>
          rcases hε_end with rfl | rfl <;> rw [hσ1] at hPosProd ⊢ <;> nlinarith
      · have hy_r := hR_neg (h_tilde x) hy_tet
        rw [hρ_y] at hy_r
        have hz_r := hR_neg (K₁.pos u₁) hz₁_tet
        rcases hσ_val with hσ1 | hσ1 <;> rcases hSgn with rfl | rfl <;>
          rcases hε_end with rfl | rfl <;> rw [hσ1] at hPosProd ⊢ <;> nlinarith
    have hy_surf : h_tilde x ∈ annSurfCarrier S_raw := by
      rw [hCarrier]
      exact ⟨hy_W, by linarith [hΨ_y], by rw [hBic_u₁]; change σ * c_slit = sgn * c_slit; rw [hσ_eq_sgn]⟩
    exact ⟨hy_surf, by rw [hΦ_hx]; exact hℓb_x⟩

  have hCollar : {y : R3 | y ∈ annSurfCarrier S_raw ∧ ℓ_b ≤ |Φ_step y 0|} =
      h_tilde '' ({x : R3 | ℓ_b ≤ x 0 ∧ x 0 ≤ ℓ₂ ∧
                    max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ + sgn * ε_top * r_slit} ∪
                  {x : R3 | -ℓ₂ ≤ x 0 ∧ x 0 ≤ -ℓ_b ∧
                    max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ + sgn * ε_bot * r_slit}) := by
    ext y
    constructor
    · rintro ⟨hy_surf, hℓb_y⟩
      rw [hCarrier] at hy_surf
      rcases hy_surf with ⟨hy_W, hy34, hy_bic⟩
      have hΨ_y : Ψ_K y = c_slit := by
        have h := hAbs_bic y hy_W hy34
        rw [hy_bic, hAbsSgn] at h
        exact h.symm
      let x : R3 := Φ_step y
      let M_x : ℝ := max (|x 1 - p.1|) (|x 2 - p.2|)
      have hht_x : h_tilde x = y := hLeft_col y hy_W hℓb_y
      have hx0_le : |x 0| ≤ ℓ₂ := hy_W.2.1
      have hx_rad_le : |M_x - r₀| ≤ c_shell := hy_W.2.2
      have hCol := (hCol_Ψ x hℓb_y hx0_le hx_rad_le).2.2
      change Ψ_K (h_tilde x) = min 1
        (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂_fn (h_tilde x)) (|M_x - r₀| / (2 * η₀))) at hCol
      rw [hht_x, hΨ_y] at hCol
      have hc_le_div : c_slit ≤ |M_x - r₀| / (2 * η₀) := by
        rw [hCol]
        exact le_trans (min_le_right _ _) (min_le_right _ _)
      have hdiv_le_c : |M_x - r₀| / (2 * η₀) ≤ c_slit := by
        by_contra hlt
        have hlt' : c_slit < |M_x - r₀| / (2 * η₀) := not_le.mp hlt
        have h1 : c_slit < min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂_fn y) (|M_x - r₀| / (2 * η₀)) :=
          lt_min (by linarith [(hBounds_Ψ y hy_W).1]) hlt'
        have h2 : c_slit < min 1
            (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂_fn y) (|M_x - r₀| / (2 * η₀))) :=
          lt_min (by linarith) h1
        linarith
      have hDivEq : |M_x - r₀| / (2 * η₀) = c_slit := le_antisymm hdiv_le_c hc_le_div
      have hAbsM : |M_x - r₀| = r_slit := by
        have h2η : (2 * η₀ : ℝ) ≠ 0 := by linarith
        have hmul := (div_eq_iff h2η).mp hDivEq
        dsimp only [r_slit]
        linarith
      obtain ⟨t₁, ht₁, u₁, hu₁, hOverlap_u₁, hBic_u₁, hy_tet, hz₁_tet⟩ :=
        hActiveVertForSlit y hy_W hΨ_y
      have hSide_u₁ : sideOfSimp (eV₁.symm u₁).1 = sgn :=
        mul_right_cancel₀ (ne_of_gt hc_pos) (hBic_u₁.symm.trans hy_bic)
      have hu₁_univ : u₁ ∈ Finset.univ \ V_S₁ :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₁, (Finset.mem_sdiff.mp hu₁).2⟩
      have hu₁_filt : u₁ ∈ Finset.univ.filter (fun w => ((eV₁.symm w).1 ∩ V_S₀).Nonempty) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hOverlap_u₁⟩
      have hRad_sign := (hTet1_props t₁ ht₁).2.1
      have hLon_sign := (hTet1_props t₁ ht₁).2.2.1
      refine ⟨x, ?_, hht_x⟩
      rcases abs_le.mp hx0_le with ⟨hx0_lo, hx0_hi⟩
      rcases le_abs.mp hℓb_y with hx0_top | hx0_bot
      · left
        have hℓa_z1 : ℓ_a ≤ Φ_step (K₁.pos u₁) 0 := by
          rcases hLon_sign with hL1 | hL2 | hL3
          · exfalso; have h := hL1 y hy_tet; change x 0 ≤ -ℓ_a at h; linarith
          · exfalso; have h := (abs_le.mp (hL2 y hy_tet)).2; change x 0 ≤ ℓ_a at h; linarith
          · exact hL3 (K₁.pos u₁) hz₁_tet
        have hℓa_abs_z1 : ℓ_a ≤ |Φ_step (K₁.pos u₁) 0| := le_trans hℓa_z1 (le_abs_self _)
        have hPosProd := (hCollar_u u₁ hu₁_univ hℓa_abs_z1).2.1 ⟨hu₁_filt, hℓa_z1⟩
        rw [hSide_u₁] at hPosProd
        rcases hRad_sign with hR_pos | hR_neg
        · have hy_rad : 0 ≤ M_x - r₀ := hR_pos y hy_tet
          have hz_rad : 0 ≤ ρ_step (K₁.pos u₁) - r₀ := hR_pos (K₁.pos u₁) hz₁_tet
          have hMx : M_x - r₀ = r_slit := by rwa [abs_of_nonneg hy_rad] at hAbsM
          have hSign1 : sgn * ε_top = 1 := by
            rcases hSgn with rfl | rfl <;> rcases hε_top with rfl | rfl <;> nlinarith
          exact ⟨hx0_top, hx0_hi, by change M_x = r₀ + sgn * ε_top * r_slit; rw [hSign1, one_mul]; linarith⟩
        · have hy_rad : M_x - r₀ ≤ 0 := hR_neg y hy_tet
          have hz_rad : ρ_step (K₁.pos u₁) - r₀ ≤ 0 := hR_neg (K₁.pos u₁) hz₁_tet
          have hMx : -(M_x - r₀) = r_slit := by rwa [abs_of_nonpos hy_rad] at hAbsM
          have hSign1 : sgn * ε_top = -1 := by
            rcases hSgn with rfl | rfl <;> rcases hε_top with rfl | rfl <;> nlinarith
          exact ⟨hx0_top, hx0_hi, by change M_x = r₀ + sgn * ε_top * r_slit; rw [hSign1, neg_one_mul]; linarith⟩
      · right
        have hℓa_z1 : Φ_step (K₁.pos u₁) 0 ≤ -ℓ_a := by
          rcases hLon_sign with hL1 | hL2 | hL3
          · exact hL1 (K₁.pos u₁) hz₁_tet
          · exfalso; have h := (abs_le.mp (hL2 y hy_tet)).1; change -ℓ_a ≤ x 0 at h; linarith
          · exfalso; have h := hL3 y hy_tet; change ℓ_a ≤ x 0 at h; linarith
        have hℓa_abs_z1 : ℓ_a ≤ |Φ_step (K₁.pos u₁) 0| :=
          le_trans (by linarith) (neg_le_abs _)
        have hPosProd := (hCollar_u u₁ hu₁_univ hℓa_abs_z1).2.2 ⟨hu₁_filt, hℓa_z1⟩
        rw [hSide_u₁] at hPosProd
        rcases hRad_sign with hR_pos | hR_neg
        · have hy_rad : 0 ≤ M_x - r₀ := hR_pos y hy_tet
          have hz_rad : 0 ≤ ρ_step (K₁.pos u₁) - r₀ := hR_pos (K₁.pos u₁) hz₁_tet
          have hMx : M_x - r₀ = r_slit := by rwa [abs_of_nonneg hy_rad] at hAbsM
          have hSign1 : sgn * ε_bot = 1 := by
            rcases hSgn with rfl | rfl <;> rcases hε_bot with rfl | rfl <;> nlinarith
          exact ⟨hx0_lo, by linarith, by change M_x = r₀ + sgn * ε_bot * r_slit; rw [hSign1, one_mul]; linarith⟩
        · have hy_rad : M_x - r₀ ≤ 0 := hR_neg y hy_tet
          have hz_rad : ρ_step (K₁.pos u₁) - r₀ ≤ 0 := hR_neg (K₁.pos u₁) hz₁_tet
          have hMx : -(M_x - r₀) = r_slit := by rwa [abs_of_nonpos hy_rad] at hAbsM
          have hSign1 : sgn * ε_bot = -1 := by
            rcases hSgn with rfl | rfl <;> rcases hε_bot with rfl | rfl <;> nlinarith
          exact ⟨hx0_lo, by linarith, by change M_x = r₀ + sgn * ε_bot * r_slit; rw [hSign1, neg_one_mul]; linarith⟩
    · rintro ⟨x, hx_union, rfl⟩
      rcases hx_union with ⟨hx0_lo, hx0_hi, hMx_eq⟩ | ⟨hx0_lo, hx0_hi, hMx_eq⟩
      · refine hCollarSupHelper x ε_top hε_top
          (le_trans hx0_lo (le_abs_self _))
          (abs_le.mpr ⟨by linarith, hx0_hi⟩)
          hMx_eq ?_
        intro u₁ hu₁_univ hu₁_filt t₁ ht₁ hy_tet hz₁_tet hΦ_hx
        have hℓa_z1 : ℓ_a ≤ Φ_step (K₁.pos u₁) 0 := by
          rcases (hTet1_props t₁ ht₁).2.2.1 with hL1 | hL2 | hL3
          · exfalso; have h := hL1 (h_tilde x) hy_tet; rw [hΦ_hx] at h; linarith
          · exfalso; have h := (abs_le.mp (hL2 (h_tilde x) hy_tet)).2; rw [hΦ_hx] at h; linarith
          · exact hL3 (K₁.pos u₁) hz₁_tet
        exact (hCollar_u u₁ hu₁_univ (le_trans hℓa_z1 (le_abs_self _))).2.1 ⟨hu₁_filt, hℓa_z1⟩
      · refine hCollarSupHelper x ε_bot hε_bot
          (le_trans (by linarith) (neg_le_abs _))
          (abs_le.mpr ⟨hx0_lo, by linarith⟩)
          hMx_eq ?_
        intro u₁ hu₁_univ hu₁_filt t₁ ht₁ hy_tet hz₁_tet hΦ_hx
        have hℓa_z1 : Φ_step (K₁.pos u₁) 0 ≤ -ℓ_a := by
          rcases (hTet1_props t₁ ht₁).2.2.1 with hL1 | hL2 | hL3
          · exact hL1 (K₁.pos u₁) hz₁_tet
          · exfalso; have h := (abs_le.mp (hL2 (h_tilde x) hy_tet)).1; rw [hΦ_hx] at h; linarith
          · exfalso; have h := hL3 (h_tilde x) hy_tet; rw [hΦ_hx] at h; linarith
        exact (hCollar_u u₁ hu₁_univ (le_trans (by linarith) (neg_le_abs _))).2.2
          ⟨hu₁_filt, hℓa_z1⟩

  exact ⟨stars, S_raw, hRaw, hCarrier, hCollar, hTriAff⟩


theorem sd2_subcell_common_face_and_simplicial_inter : ∀ (h_tilde Φ_step : R3 → R3) (Y_m : Set R3)
      (p : ℝ × ℝ) (r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ : ℝ) (K : List AnnTri3)
      (c_shell c_slit η₀ R_box ε_top ε_bot : ℝ)
      (Ψ_K Φ_bic f₂_fn : R3 → ℝ) (π₀ ρ_out : R3 → R3)
      (cells_core cells_MK : List PolyCell3)
      (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cellsOfTet₁ : (Fin (combSd K₀).n × Fin (combSd K₀).n ×
                      Fin (combSd K₀).n × Fin (combSd K₀).n) → List PolyCell3)
      (planes_1 planes_2 : List (R3 × ℝ)) (G₁ : R3 → ℝ)
      (sgn : ℝ)
      (stars : List ((Fin (combSd K₀).n × Fin (combSd K₀).n ×
                      Fin (combSd K₀).n × Fin (combSd K₀).n) ×
                     PolyCell3 × R3 × List R3))
      (S_raw : List AnnTri3),
      0 < δ_r → 4 * δ_r ≤ r₀ → 0 < μ_r → 2 * μ_r ≤ δ_r →
      0 < ℓ_a → ℓ_a < ℓ_b → ℓ_b < ℓ₁' → ℓ₁' < ℓ₂ →
      (sgn = 1 ∨ sgn = -1) →
      IsSd2CoreSlitBundle h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
        c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
        cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ →
      IsSd2RawStarData K₀ V_S₀ sideOfSimp cellsOfTet₁ Ψ_K c_slit sgn stars S_raw →
      (stars.map (fun s => s.2.2.1)).Nodup ∧
      (∀ s₁ ∈ stars, ∀ s₂ ∈ stars, ∀ q ∈ s₂.2.2.2, s₁.2.2.1 ≠ q) ∧
      S_raw.Nodup ∧
      (∀ t ∈ S_raw, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) ∧
      (∀ t₁ ∈ S_raw, ∀ t₂ ∈ S_raw,
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) ∧
      (∀ s₁ ∈ stars, ∀ j₁ : Fin s₁.2.2.2.length,
        let u₁ := s₁.2.2.2[j₁.val]'j₁.isLt
        let v₁ := s₁.2.2.2[(j₁.val + 1) % s₁.2.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
        ∀ t₂ ∈ S_raw, t₂.1 ≠ s₁.2.2.1 →
          (1 / 2 : ℝ) • (u₁ + v₁) ∈ annTriSet t₂ →
          ({t₂.2.1, t₂.2.2} : Set R3) = {u₁, v₁}) :=
by
  
  have hS1 : ∀ (K₁ : CombMan3),
      Set.InjOn K₁.geomMap K₁.carrier →
      (∀ t₁ ∈ K₁.tets,
        let T₁ : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
        0 < tetDet T₁ →
        polyCellSet (tetCell T₁) = K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁)) ∧
      (∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
        let T₁ : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
        let T₂ : Tet3 := (K₁.pos t₂.1, K₁.pos t₂.2.1, K₁.pos t₂.2.2.1, K₁.pos t₂.2.2.2)
        0 < tetDet T₁ →
        0 < tetDet T₂ →
        ∀ x₁ ∈ polyCellSet (tetCell T₂), ∀ x₂ ∈ polyCellSet (tetCell T₂),
        ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
          (1 - θ) • x₁ + θ • x₂ ∈ polyCellSet (tetCell T₁) →
          x₁ ∈ polyCellSet (tetCell T₁) ∧ x₂ ∈ polyCellSet (tetCell T₁)) := by
    intro K₁ hInj
    have hCrossInner : ∀ u v w : R3, inner ℝ (crossR3 u v) w = det3Vec w u v := by
      intro u v w
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change w 0 * (u 1 * v 2 - u 2 * v 1) + w 1 * (u 2 * v 0 - u 0 * v 2) +
        w 2 * (u 0 * v 1 - u 1 * v 0) = det3Vec w u v
      unfold det3Vec
      ring
    have hCramer : ∀ (T : Tet3) (x : R3), 0 < tetDet T →
        tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
          tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 = x := by
      intro T x hDet
      have hDetNe : tetDet T ≠ 0 := ne_of_gt hDet
      let d : R3 := x - T.1
      have hLin : inner ℝ (tetNormal1 T) d • (T.2.1 - T.1) +
          inner ℝ (tetNormal2 T) d • (T.2.2.1 - T.1) +
          inner ℝ (tetNormal3 T) d • (T.2.2.2 - T.1) = tetDet T • d := by
        ext i
        fin_cases i <;>
        · change inner ℝ (tetNormal1 T) d * (T.2.1 _ - T.1 _) +
              inner ℝ (tetNormal2 T) d * (T.2.2.1 _ - T.1 _) +
              inner ℝ (tetNormal3 T) d * (T.2.2.2 _ - T.1 _) = tetDet T * d _
          rw [tetNormal1, tetNormal2, tetNormal3, hCrossInner, hCrossInner, hCrossInner]
          unfold tetDet det3Vec
          dsimp
          ring
      have hDiv := congrArg (fun v : R3 => (tetDet T)⁻¹ • v) hLin
      simp only [smul_add, smul_smul, inv_mul_eq_div, inv_mul_cancel₀ hDetNe, one_smul] at hDiv
      change tetBary1 T x • (T.2.1 - T.1) + tetBary2 T x • (T.2.2.1 - T.1) +
        tetBary3 T x • (T.2.2.2 - T.1) = x - T.1 at hDiv
      calc tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
            tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2
          = T.1 + (tetBary1 T x • (T.2.1 - T.1) + tetBary2 T x • (T.2.2.1 - T.1) +
              tetBary3 T x • (T.2.2.2 - T.1)) := by
            unfold tetBary0
            module
        _ = T.1 + (x - T.1) := by rw [hDiv]
        _ = x := add_sub_cancel T.1 x
    have hMemIff : ∀ (T : Tet3) (y : R3), y ∈ polyCellSet (tetCell T) ↔
        0 ≤ inner ℝ (tetNormal1 T) (y - T.1) ∧
        0 ≤ inner ℝ (tetNormal2 T) (y - T.1) ∧
        0 ≤ inner ℝ (tetNormal3 T) (y - T.1) ∧
        inner ℝ (tetNormal1 T) (y - T.1) + inner ℝ (tetNormal2 T) (y - T.1) +
          inner ℝ (tetNormal3 T) (y - T.1) ≤ tetDet T := by
      intro T y
      simp only [polyCellSet, tetCell, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq, inner_neg_left, inner_sub_right]
      have hN0 : ∀ z : R3, inner ℝ (tetNormal0 T) z =
          inner ℝ (tetNormal1 T) z + inner ℝ (tetNormal2 T) z + inner ℝ (tetNormal3 T) z := by
        intro z; unfold tetNormal0; rw [inner_add_left, inner_add_left]
      rw [hN0 y, hN0 T.1]
      constructor <;> intro h
      · exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
      · exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
    have hTetVertMem : ∀ (T : Tet3), 0 < tetDet T →
        T.1 ∈ polyCellSet (tetCell T) ∧ T.2.1 ∈ polyCellSet (tetCell T) ∧
        T.2.2.1 ∈ polyCellSet (tetCell T) ∧ T.2.2.2 ∈ polyCellSet (tetCell T) := by
      intro T hDet
      have h11 : inner ℝ (tetNormal1 T) (T.2.1 - T.1) = tetDet T := by
        rw [tetNormal1, hCrossInner]; rfl
      have h12 : inner ℝ (tetNormal1 T) (T.2.2.1 - T.1) = 0 := by
        rw [tetNormal1, hCrossInner]; unfold det3Vec; ring
      have h13 : inner ℝ (tetNormal1 T) (T.2.2.2 - T.1) = 0 := by
        rw [tetNormal1, hCrossInner]; unfold det3Vec; ring
      have h21 : inner ℝ (tetNormal2 T) (T.2.1 - T.1) = 0 := by
        rw [tetNormal2, hCrossInner]; unfold det3Vec; ring
      have h22 : inner ℝ (tetNormal2 T) (T.2.2.1 - T.1) = tetDet T := by
        rw [tetNormal2, hCrossInner]; unfold tetDet det3Vec; ring
      have h23 : inner ℝ (tetNormal2 T) (T.2.2.2 - T.1) = 0 := by
        rw [tetNormal2, hCrossInner]; unfold det3Vec; ring
      have h31 : inner ℝ (tetNormal3 T) (T.2.1 - T.1) = 0 := by
        rw [tetNormal3, hCrossInner]; unfold det3Vec; ring
      have h32 : inner ℝ (tetNormal3 T) (T.2.2.1 - T.1) = 0 := by
        rw [tetNormal3, hCrossInner]; unfold det3Vec; ring
      have h33 : inner ℝ (tetNormal3 T) (T.2.2.2 - T.1) = tetDet T := by
        rw [tetNormal3, hCrossInner]; unfold tetDet det3Vec; ring
      refine ⟨(hMemIff T T.1).mpr ?_, (hMemIff T T.2.1).mpr ?_,
              (hMemIff T T.2.2.1).mpr ?_, (hMemIff T T.2.2.2).mpr ?_⟩
      · simp only [sub_self, inner_zero_right]; exact ⟨le_rfl, le_rfl, le_rfl, by linarith⟩
      · rw [h11, h21, h31]; exact ⟨by linarith, le_rfl, le_rfl, by linarith⟩
      · rw [h12, h22, h32]; exact ⟨le_rfl, by linarith, le_rfl, by linarith⟩
      · rw [h13, h23, h33]; exact ⟨le_rfl, le_rfl, by linarith, by linarith⟩
    have hCarEq : ∀ t₁ ∈ K₁.tets,
        let T₁ : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
        0 < tetDet T₁ →
        polyCellSet (tetCell T₁) = K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) := by
      intro t₁ _ T₁ hDet
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨hn1, hn2, hn3, hn0⟩ := (hMemIff T₁ x).mp hx
        have hb1 : 0 ≤ tetBary1 T₁ x := div_nonneg hn1 (le_of_lt hDet)
        have hb2 : 0 ≤ tetBary2 T₁ x := div_nonneg hn2 (le_of_lt hDet)
        have hb3 : 0 ≤ tetBary3 T₁ x := div_nonneg hn3 (le_of_lt hDet)
        have hb0 : 0 ≤ tetBary0 T₁ x := by
          unfold tetBary0 tetBary1 tetBary2 tetBary3
          have hsum : (inner ℝ (tetNormal1 T₁) (x - T₁.1) + inner ℝ (tetNormal2 T₁) (x - T₁.1) +
              inner ℝ (tetNormal3 T₁) (x - T₁.1)) / tetDet T₁ ≤ 1 :=
            (div_le_one hDet).mpr hn0
          linarith [show inner ℝ (tetNormal1 T₁) (x - T₁.1) / tetDet T₁ +
              inner ℝ (tetNormal2 T₁) (x - T₁.1) / tetDet T₁ +
              inner ℝ (tetNormal3 T₁) (x - T₁.1) / tetDet T₁ =
              (inner ℝ (tetNormal1 T₁) (x - T₁.1) + inner ℝ (tetNormal2 T₁) (x - T₁.1) +
                inner ℝ (tetNormal3 T₁) (x - T₁.1)) / tetDet T₁ by ring]
        let w : Fin K₁.n → ℝ := fun u =>
          (if u = t₁.1 then tetBary0 T₁ x else 0) +
          (if u = t₁.2.1 then tetBary1 T₁ x else 0) +
          (if u = t₁.2.2.1 then tetBary2 T₁ x else 0) +
          (if u = t₁.2.2.2 then tetBary3 T₁ x else 0)
        refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
        · intro u; dsimp only [w]; positivity
        · dsimp only [w]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          unfold tetBary0; ring
        · intro u hu
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          dsimp only [w]
          simp only [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, ↓reduceIte, add_zero]
        · unfold CombMan3.geomMap
          dsimp only [w]
          simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact hCramer T₁ x hDet
      · rintro _ ⟨w, ⟨hw_nn, hw_sum, hw_supp⟩, rfl⟩ p hp
        obtain ⟨hv0, hv1, hv2, hv3⟩ := hTetVertMem T₁ hDet
        unfold CombMan3.geomMap
        rw [inner_sum]
        have hTerm : ∀ i : Fin K₁.n, inner ℝ p.1 (w i • K₁.pos i) ≤ w i * p.2 := by
          intro i
          rw [real_inner_smul_right]
          by_cases hi : i ∈ tetFinset t₁
          · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
            have hpos_le : inner ℝ p.1 (K₁.pos i) ≤ p.2 := by
              rcases hi with rfl | rfl | rfl | rfl
              · exact hv0 p hp
              · exact hv1 p hp
              · exact hv2 p hp
              · exact hv3 p hp
            exact mul_le_mul_of_nonneg_left hpos_le (hw_nn i)
          · rw [hw_supp i hi, zero_mul, zero_mul]
        calc ∑ i : Fin K₁.n, inner ℝ p.1 (w i • K₁.pos i)
            ≤ ∑ i : Fin K₁.n, w i * p.2 := Finset.sum_le_sum (fun i _ => hTerm i)
          _ = (∑ i : Fin K₁.n, w i) * p.2 := (Finset.sum_mul _ _ _).symm
          _ = p.2 := by rw [hw_sum, one_mul]
    refine ⟨hCarEq, ?_⟩
    intro t₁ ht₁ t₂ ht₂ T₁ T₂ hDet₁ hDet₂ x₁ hx₁ x₂ hx₂ θ hθ hz
    rw [hCarEq t₂ ht₂ hDet₂] at hx₁ hx₂
    rw [hCarEq t₁ ht₁ hDet₁] at hz ⊢
    rcases hx₁ with ⟨w₁, hw₁, rfl⟩
    rcases hx₂ with ⟨w₂, hw₂, rfl⟩
    rcases hz with ⟨w', hw', hw'_eq⟩
    let w_θ : Fin K₁.n → ℝ := fun u => (1 - θ) * w₁ u + θ * w₂ u
    have hθ0 : 0 < θ := hθ.1
    have hθ1 : 0 < 1 - θ := sub_pos.mpr hθ.2
    have hw_θ_simp : w_θ ∈ simplexCarrier K₁.n (tetFinset t₂) := by
      refine ⟨fun u => add_nonneg (mul_nonneg (le_of_lt hθ1) (hw₁.1 u))
        (mul_nonneg (le_of_lt hθ0) (hw₂.1 u)), ?_, ?_⟩
      · dsimp only [w_θ]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw₁.2.1, hw₂.2.1]
        ring
      · intro u hu
        dsimp only [w_θ]
        rw [hw₁.2.2 u hu, hw₂.2.2 u hu, mul_zero, mul_zero, add_zero]
    have hGeom_θ : K₁.geomMap w_θ = (1 - θ) • K₁.geomMap w₁ + θ • K₁.geomMap w₂ := by
      unfold CombMan3.geomMap
      dsimp only [w_θ]
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    have hw_eq : w_θ = w' :=
      hInj ⟨t₂, ht₂, hw_θ_simp⟩ ⟨t₁, ht₁, hw'⟩ (hGeom_θ.trans hw'_eq.symm)
    have hSupp₁ : ∀ u : Fin K₁.n, u ∉ tetFinset t₁ → w₁ u = 0 ∧ w₂ u = 0 := by
      intro u hu
      have h0 : (1 - θ) * w₁ u + θ * w₂ u = 0 := by
        calc (1 - θ) * w₁ u + θ * w₂ u = w_θ u := rfl
          _ = w' u := congrFun hw_eq u
          _ = 0 := hw'.2.2 u hu
      have hnn1 := hw₁.1 u
      have hnn2 := hw₂.1 u
      exact ⟨by nlinarith, by nlinarith⟩
    exact ⟨⟨w₁, ⟨hw₁.1, hw₁.2.1, fun u hu => (hSupp₁ u hu).1⟩, rfl⟩,
           ⟨w₂, ⟨hw₂.1, hw₂.2.1, fun u hu => (hSupp₁ u hu).2⟩, rfl⟩⟩

  
  have hS2 :
      (∀ (F₀ F_θ F_r : R3 → ℝ) (T₁ T₂ : Tet3)
         (a₀₁ a_θ₁ a_r₁ a₀₂ a_θ₂ a_r₂ : R3 × ℝ)
         (H₁ H₂ : PolyCell3),
        H₁ ∈ sdSubCellsOfTet T₁ a₀₁ a_θ₁ a_r₁ →
        H₂ ∈ sdSubCellsOfTet T₂ a₀₂ a_θ₂ a_r₂ →
        (∀ y ∈ polyCellSet (tetCell T₁),
          F₀ y = inner ℝ a₀₁.1 y + a₀₁.2 ∧
          F_θ y = inner ℝ a_θ₁.1 y + a_θ₁.2 ∧
          F_r y = inner ℝ a_r₁.1 y + a_r₁.2) →
        (∀ y ∈ polyCellSet (tetCell T₂),
          F₀ y = inner ℝ a₀₂.1 y + a₀₂.2 ∧
          F_θ y = inner ℝ a_θ₂.1 y + a_θ₂.2 ∧
          F_r y = inner ℝ a_r₂.1 y + a_r₂.2) →
        ∀ x₁ ∈ polyCellSet H₂, ∀ x₂ ∈ polyCellSet H₂,
          x₁ ∈ polyCellSet (tetCell T₁) →
          x₂ ∈ polyCellSet (tetCell T₁) →
          ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
            (1 - θ) • x₁ + θ • x₂ ∈ polyCellSet H₁ →
            x₁ ∈ polyCellSet H₁ ∧ x₂ ∈ polyCellSet H₁) ∧
      (∀ {α : Type} (L : List α) (cellsOf : α → List PolyCell3) (X : Set R3),
        L.Nodup →
        IsPolyCellPartition X (L.flatMap cellsOf) →
        ∀ a₁ ∈ L, ∀ H₁ ∈ cellsOf a₁, ∀ a₂ ∈ L, ∀ H₂ ∈ cellsOf a₂,
          (a₁, H₁) ≠ (a₂, H₂) →
          Disjoint (interior (polyCellSet H₁)) (polyCellSet H₂)) := by
    have hConvCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
      intro H x hx y hy a b ha hb hab p hp
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
          ≤ a * p.2 + b * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
              (mul_le_mul_of_nonneg_left (hy p hp) hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]
    refine ⟨?_, ?_⟩
    · have hBoolLen : ∀ (k : ℕ) (σ : List Bool), σ ∈ allBoolLists k → σ.length = k := by
        intro k
        induction k with
        | zero =>
          intro σ hσ; simp [allBoolLists] at hσ; subst hσ; rfl
        | succ k ih =>
          intro σ hσ
          simp only [allBoolLists, List.mem_append, List.mem_map] at hσ
          rcases hσ with ⟨bs, hbs, rfl⟩ | ⟨bs, hbs, rfl⟩ <;> simp [ih bs hbs]
      intro F₀ F_θ F_r T₁ T₂ a₀₁ a_θ₁ a_r₁ a₀₂ a_θ₂ a_r₂ H₁ H₂ hH₁ hH₂ hAff₁ hAff₂
        x₁ hx₁H₂ x₂ hx₂H₂ hx₁T₁ hx₂T₁ θ hθ hzH₁
      let cPlanes₁ := (sdComparisonPlanes a₀₁ a_θ₁ a_r₁).filter
        (fun p => @decide (p.1 ≠ 0) (Classical.propDecidable _))
      let cPlanes₂ := (sdComparisonPlanes a₀₂ a_θ₂ a_r₂).filter
        (fun p => @decide (p.1 ≠ 0) (Classical.propDecidable _))
      rcases List.mem_map.mp (List.mem_filter.mp hH₁).1 with ⟨σ₁, hσ₁_mem, hH₁_eq⟩
      rcases List.mem_map.mp (List.mem_filter.mp hH₂).1 with ⟨σ₂, hσ₂_mem, hH₂_eq⟩
      have hσ₁_len : σ₁.length = cPlanes₁.length := hBoolLen _ σ₁ hσ₁_mem
      have hσ₂_len : σ₂.length = cPlanes₂.length := hBoolLen _ σ₂ hσ₂_mem
      have hx₁T₂ : x₁ ∈ polyCellSet (tetCell T₂) := by
        intro p hp; exact hx₁H₂ p (hH₂_eq ▸ List.mem_append_left _ hp)
      have hx₂T₂ : x₂ ∈ polyCellSet (tetCell T₂) := by
        intro p hp; exact hx₂H₂ p (hH₂_eq ▸ List.mem_append_left _ hp)
      let P₁ := sdComparisonPlanes a₀₁ a_θ₁ a_r₁
      let P₂ := sdComparisonPlanes a₀₂ a_θ₂ a_r₂
      have hPlaneAgree : ∀ (m : Fin 5) (y : R3),
          y ∈ polyCellSet (tetCell T₁) → y ∈ polyCellSet (tetCell T₂) →
          let p₁ := P₁[m.val]'(by change m.val < 5; exact m.isLt)
          let p₂ := P₂[m.val]'(by change m.val < 5; exact m.isLt)
          inner ℝ p₁.1 y - p₁.2 = inner ℝ p₂.1 y - p₂.2 := by
        intro m y hy₁ hy₂
        obtain ⟨hf0_1, hft_1, hfr_1⟩ := hAff₁ y hy₁
        obtain ⟨hf0_2, hft_2, hfr_2⟩ := hAff₂ y hy₂
        fin_cases m <;>
          simp only [P₁, P₂, sdComparisonPlanes, List.getElem_cons_zero, List.getElem_cons_succ,
            inner_sub_left, real_inner_smul_left] <;>
          linarith
      have hSignH₂ : ∀ m : Fin 5,
          let p₂ := P₂[m.val]'(by change m.val < 5; exact m.isLt)
          (∀ y ∈ polyCellSet H₂, inner ℝ p₂.1 y - p₂.2 ≤ 0) ∨
          (∀ y ∈ polyCellSet H₂, 0 ≤ inner ℝ p₂.1 y - p₂.2) := by
        intro m
        let p₂ := P₂[m.val]'(by change m.val < 5; exact m.isLt)
        by_cases hp0 : p₂.1 = 0
        · rcases le_total (-p₂.2) 0 with hle | hge
          · left; intro y _; rw [hp0, inner_zero_left, zero_sub]; exact hle
          · right; intro y _; rw [hp0, inner_zero_left, zero_sub]; exact hge
        · have hp_mem : p₂ ∈ cPlanes₂ := by
            dsimp only [cPlanes₂]
            rw [List.mem_filter]
            exact ⟨List.getElem_mem _, @decide_eq_true _ (Classical.propDecidable _) hp0⟩
          rcases List.mem_iff_getElem.mp hp_mem with ⟨j, hj, hj_eq⟩
          let zw₂ := List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2)) cPlanes₂ σ₂
          have hj_zw : j < zw₂.length := by
            dsimp only [zw₂]; rw [List.length_zipWith, hσ₂_len, min_self]; exact hj
          have hj_σ : j < σ₂.length := hσ₂_len ▸ hj
          have hzw_mem : zw₂[j]'hj_zw ∈ H₂ := hH₂_eq ▸ List.mem_append_right _ (List.getElem_mem hj_zw)
          have hzw_eq : zw₂[j]'hj_zw = if σ₂[j]'hj_σ then p₂ else (-p₂.1, -p₂.2) := by
            dsimp only [zw₂]; rw [List.getElem_zipWith, hj_eq]
          rw [hzw_eq] at hzw_mem
          cases hb : σ₂[j]'hj_σ
          · rw [hb] at hzw_mem
            right; intro y hy
            have h := hy (-p₂.1, -p₂.2) hzw_mem
            simp only [inner_neg_left] at h; linarith
          · rw [hb] at hzw_mem
            left; intro y hy
            have h := hy p₂ hzw_mem; linarith
      have hBoth : ∀ q ∈ H₁, inner ℝ q.1 x₁ ≤ q.2 ∧ inner ℝ q.1 x₂ ≤ q.2 := by
        intro q hq
        rw [← hH₁_eq, List.mem_append] at hq
        rcases hq with hqT | hqZ
        · exact ⟨hx₁T₁ q hqT, hx₂T₁ q hqT⟩
        · rcases List.mem_iff_getElem.mp hqZ with ⟨j, hj, hq_eq⟩
          rw [List.length_zipWith, hσ₁_len, min_self] at hj
          have hj_σ : j < σ₁.length := hσ₁_len ▸ hj
          rw [List.getElem_zipWith] at hq_eq
          set p₁ := cPlanes₁[j]'hj
          have hp₁_P₁ : p₁ ∈ P₁ := (List.mem_filter.mp (List.getElem_mem hj)).1
          rcases List.mem_iff_getElem.mp hp₁_P₁ with ⟨m, hm, hm_eq⟩
          let mFin : Fin 5 := ⟨m, hm⟩
          have hag₁ : inner ℝ p₁.1 x₁ - p₁.2 =
              inner ℝ (P₂[mFin.val]'hm).1 x₁ - (P₂[mFin.val]'hm).2 := by
            rw [← hm_eq]; exact hPlaneAgree mFin x₁ hx₁T₁ hx₁T₂
          have hag₂ : inner ℝ p₁.1 x₂ - p₁.2 =
              inner ℝ (P₂[mFin.val]'hm).1 x₂ - (P₂[mFin.val]'hm).2 := by
            rw [← hm_eq]; exact hPlaneAgree mFin x₂ hx₂T₁ hx₂T₂
          have hSameSign : (inner ℝ q.1 x₁ - q.2 ≤ 0 ∧ inner ℝ q.1 x₂ - q.2 ≤ 0) ∨
              (0 ≤ inner ℝ q.1 x₁ - q.2 ∧ 0 ≤ inner ℝ q.1 x₂ - q.2) := by
            rcases hSignH₂ mFin with hNeg | hPos
            · have h1 : inner ℝ (P₂[mFin.val]'hm).1 x₁ - (P₂[mFin.val]'hm).2 ≤ 0 := hNeg x₁ hx₁H₂
              have h2 : inner ℝ (P₂[mFin.val]'hm).1 x₂ - (P₂[mFin.val]'hm).2 ≤ 0 := hNeg x₂ hx₂H₂
              cases hb₁ : σ₁[j]'hj_σ
              · rw [hb₁] at hq_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hq_eq
                rw [← hq_eq]; simp only [inner_neg_left]; right; exact ⟨by linarith, by linarith⟩
              · rw [hb₁] at hq_eq; simp only [↓reduceIte] at hq_eq
                rw [← hq_eq]; left; exact ⟨by linarith, by linarith⟩
            · have h1 : 0 ≤ inner ℝ (P₂[mFin.val]'hm).1 x₁ - (P₂[mFin.val]'hm).2 := hPos x₁ hx₁H₂
              have h2 : 0 ≤ inner ℝ (P₂[mFin.val]'hm).1 x₂ - (P₂[mFin.val]'hm).2 := hPos x₂ hx₂H₂
              cases hb₁ : σ₁[j]'hj_σ
              · rw [hb₁] at hq_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hq_eq
                rw [← hq_eq]; simp only [inner_neg_left]; left; exact ⟨by linarith, by linarith⟩
              · rw [hb₁] at hq_eq; simp only [↓reduceIte] at hq_eq
                rw [← hq_eq]; right; exact ⟨by linarith, by linarith⟩
          have hqz : inner ℝ q.1 ((1 - θ) • x₁ + θ • x₂) ≤ q.2 :=
            hzH₁ q (hH₁_eq ▸ List.mem_append_right _ hqZ)
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hqz
          have hθ0 : 0 < θ := hθ.1
          have hθ1 : 0 < 1 - θ := sub_pos.mpr hθ.2
          have hCombo : (1 - θ) * (inner ℝ q.1 x₁ - q.2) + θ * (inner ℝ q.1 x₂ - q.2) ≤ 0 := by
            linarith
          rcases hSameSign with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
          · exact ⟨by linarith, by linarith⟩
          · exact ⟨by nlinarith, by nlinarith⟩
      exact ⟨fun q hq => (hBoth q hq).1, fun q hq => (hBoth q hq).2⟩
    · have hFlatIdx : ∀ {α β : Type} (L : List α) (f : α → List β), L.Nodup →
          ∀ a₁ ∈ L, ∀ b₁ ∈ f a₁, ∀ a₂ ∈ L, ∀ b₂ ∈ f a₂, (a₁, b₁) ≠ (a₂, b₂) →
            ∃ i₁ i₂ : Fin (L.flatMap f).length, i₁ ≠ i₂ ∧
              (L.flatMap f)[i₁.val]'i₁.isLt = b₁ ∧ (L.flatMap f)[i₂.val]'i₂.isLt = b₂ := by
        intro α β L f hNd
        induction L with
        | nil => intro a₁ ha₁; simp at ha₁
        | cons hd tl ih =>
          rcases List.nodup_cons.mp hNd with ⟨hd_not_mem, tl_nd⟩
          intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hne
          simp only [List.flatMap_cons]
          rcases List.mem_cons.mp ha₁ with ha₁_eq | ha₁_tl <;>
            rcases List.mem_cons.mp ha₂ with ha₂_eq | ha₂_tl
          · rw [ha₁_eq] at hb₁ hne; rw [ha₂_eq] at hb₂ hne
            have hb_ne : b₁ ≠ b₂ := fun h => hne (congrArg _ h)
            rcases List.mem_iff_getElem.mp hb₁ with ⟨k₁, hk₁, rfl⟩
            rcases List.mem_iff_getElem.mp hb₂ with ⟨k₂, hk₂, rfl⟩
            have hk1_len : k₁ < (f hd ++ tl.flatMap f).length := by rw [List.length_append]; omega
            have hk2_len : k₂ < (f hd ++ tl.flatMap f).length := by rw [List.length_append]; omega
            refine ⟨⟨k₁, hk1_len⟩, ⟨k₂, hk2_len⟩, ?_,
              List.getElem_append_left hk₁, List.getElem_append_left hk₂⟩
            intro hEq; exact hb_ne (by congr 1; exact Fin.mk.inj hEq)
          · rw [ha₁_eq] at hb₁
            rcases List.mem_iff_getElem.mp hb₁ with ⟨k₁, hk₁, rfl⟩
            have hb₂_fm : b₂ ∈ tl.flatMap f := List.mem_flatMap.mpr ⟨a₂, ha₂_tl, hb₂⟩
            rcases List.mem_iff_getElem.mp hb₂_fm with ⟨k₂, hk₂, rfl⟩
            have hk1_len : k₁ < (f hd ++ tl.flatMap f).length := by rw [List.length_append]; omega
            have hk2_len : (f hd).length + k₂ < (f hd ++ tl.flatMap f).length := by
              rw [List.length_append]; omega
            refine ⟨⟨k₁, hk1_len⟩, ⟨(f hd).length + k₂, hk2_len⟩,
              fun hEq => by have := Fin.mk.inj hEq; omega,
              List.getElem_append_left hk₁, ?_⟩
            rw [List.getElem_append_right (Nat.le_add_right _ _)]
            simp only [Nat.add_sub_cancel_left]
          · rw [ha₂_eq] at hb₂
            have hb₁_fm : b₁ ∈ tl.flatMap f := List.mem_flatMap.mpr ⟨a₁, ha₁_tl, hb₁⟩
            rcases List.mem_iff_getElem.mp hb₁_fm with ⟨k₁, hk₁, rfl⟩
            rcases List.mem_iff_getElem.mp hb₂ with ⟨k₂, hk₂, rfl⟩
            have hk1_len : (f hd).length + k₁ < (f hd ++ tl.flatMap f).length := by
              rw [List.length_append]; omega
            have hk2_len : k₂ < (f hd ++ tl.flatMap f).length := by rw [List.length_append]; omega
            refine ⟨⟨(f hd).length + k₁, hk1_len⟩, ⟨k₂, hk2_len⟩,
              fun hEq => by have := Fin.mk.inj hEq; omega, ?_,
              List.getElem_append_left hk₂⟩
            rw [List.getElem_append_right (Nat.le_add_right _ _)]
            simp only [Nat.add_sub_cancel_left]
          · obtain ⟨i₁, i₂, hi_ne, hi₁_eq, hi₂_eq⟩ :=
              ih tl_nd a₁ ha₁_tl b₁ hb₁ a₂ ha₂_tl b₂ hb₂ hne
            have hk1_len : (f hd).length + i₁.val < (f hd ++ tl.flatMap f).length := by
              rw [List.length_append]; exact Nat.add_lt_add_left i₁.isLt _
            have hk2_len : (f hd).length + i₂.val < (f hd ++ tl.flatMap f).length := by
              rw [List.length_append]; exact Nat.add_lt_add_left i₂.isLt _
            refine ⟨⟨(f hd).length + i₁.val, hk1_len⟩, ⟨(f hd).length + i₂.val, hk2_len⟩,
              fun hEq => hi_ne (Fin.ext (by have := Fin.mk.inj hEq; omega)), ?_, ?_⟩
            · rw [List.getElem_append_right (Nat.le_add_right _ _)]
              simpa only [Nat.add_sub_cancel_left] using hi₁_eq
            · rw [List.getElem_append_right (Nat.le_add_right _ _)]
              simpa only [Nat.add_sub_cancel_left] using hi₂_eq
      intro α L cellsOf X hNd hPart a₁ ha₁ H₁ hH₁ a₂ ha₂ H₂ hH₂ hne
      obtain ⟨i₁, i₂, hi_ne, hi₁_eq, hi₂_eq⟩ :=
        hFlatIdx L cellsOf hNd a₁ ha₁ H₁ hH₁ a₂ ha₂ H₂ hH₂ hne
      have hDisjInt : Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂)) := by
        have h := hPart.2.1 i₁ i₂ hi_ne
        change Disjoint (interior (polyCellSet ((L.flatMap cellsOf)[i₁.val]'i₁.isLt)))
          (interior (polyCellSet ((L.flatMap cellsOf)[i₂.val]'i₂.isLt))) at h
        rwa [hi₁_eq, hi₂_eq] at h
      obtain ⟨y₂, hy₂⟩ := hPart.1 H₂ (List.mem_flatMap.mpr ⟨a₂, ha₂, hH₂⟩)
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      let g : ℝ → R3 := fun t => (1 - t) • x + t • y₂
      have hCont_g : Continuous g :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hg0 : g 0 ∈ interior (polyCellSet H₁) := by
        dsimp only [g]; simpa using hx₁
      obtain ⟨δ, hδ_pos, hBall⟩ :=
        Metric.mem_nhds_iff.mp (hCont_g.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hg0))
      let t : ℝ := min (1 / 2) (δ / 2)
      have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
      have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have ht_ltδ : t < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact ht_ltδ
      have hgt_1 : g t ∈ interior (polyCellSet H₁) := hBall ht_ball
      have hgt_2 : g t ∈ interior (polyCellSet H₂) :=
        (hConvCell H₂).combo_self_interior_mem_interior hx₂ hy₂ (by linarith) ht_pos (by ring)
      exact Set.disjoint_left.mp hDisjInt hgt_1 hgt_2

  
  have hS3 :
      ∀ (Ψ_K : R3 → ℝ) (c_slit : ℝ)
        (cellStars : List (PolyCell3 × R3 × List R3))
        (S_raw : List AnnTri3),
        S_raw = cellStars.flatMap (fun c => pullbackStarTris c.2.1 c.2.2) →
        (∀ c ∈ cellStars,
          ∃ (w_H : R3) (d_H : ℝ),
            (∀ y ∈ polyCellSet c.1, Ψ_K y = inner ℝ w_H y + d_H) ∧
            IsSlicePolygonStar c.1 w_H (c_slit - d_H) 1 c.2.1 c.2.2) →
        (∀ i j : Fin cellStars.length, i ≠ j →
          Disjoint (interior (polyCellSet (cellStars[i.val]'i.isLt).1))
            (polyCellSet (cellStars[j.val]'j.isLt).1)) →
        (∀ c₁ ∈ cellStars, ∀ c₂ ∈ cellStars,
          ∀ x₁ ∈ polyCellSet c₂.1, ∀ x₂ ∈ polyCellSet c₂.1,
          ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
            (1 - θ) • x₁ + θ • x₂ ∈ polyCellSet c₁.1 →
            x₁ ∈ polyCellSet c₁.1 ∧ x₂ ∈ polyCellSet c₁.1) →
        (cellStars.map (fun c => c.2.1)).Nodup ∧
        (∀ c₁ ∈ cellStars, ∀ c₂ ∈ cellStars, ∀ q ∈ c₂.2.2, c₁.2.1 ≠ q) ∧
        S_raw.Nodup ∧
        (∀ t ∈ S_raw, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) ∧
        (∀ t₁ ∈ S_raw, ∀ t₂ ∈ S_raw,
          annTriSet t₁ ∩ annTriSet t₂ =
            convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) ∧
        (∀ c₁ ∈ cellStars, ∀ j₁ : Fin c₁.2.2.length,
          let u₁ := c₁.2.2[j₁.val]'j₁.isLt
          let v₁ := c₁.2.2[(j₁.val + 1) % c₁.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
          ∀ t₂ ∈ S_raw, t₂.1 ≠ c₁.2.1 →
            (1 / 2 : ℝ) • (u₁ + v₁) ∈ annTriSet t₂ →
            ({t₂.2.1, t₂.2.2} : Set R3) = {u₁, v₁}) := by
    intro Ψ_K c_slit cellStars S_raw hSraw hSlice hIntDisj hCellFace
    have hConvCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
      intro H x hx y hy a b ha hb hab p hp
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
          ≤ a * p.2 + b * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
              (mul_le_mul_of_nonneg_left (hy p hp) hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]
    let P_slice : PolyCell3 → Set R3 := fun H => {y : R3 | y ∈ polyCellSet H ∧ Ψ_K y = c_slit}
    have hPH_eq : ∀ (H : PolyCell3) (w_H : R3) (d_H : ℝ),
        (∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w_H y + d_H) →
        {y : R3 | y ∈ polyCellSet H ∧ inner ℝ w_H y = c_slit - d_H} = P_slice H := by
      intro H w_H d_H hAff
      ext y
      simp only [P_slice, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hyH, hEq⟩; exact ⟨hyH, by linarith [hAff y hyH]⟩
      · rintro ⟨hyH, hEq⟩; exact ⟨hyH, by linarith [hAff y hyH]⟩
    have hConvSlice : ∀ c ∈ cellStars, Convex ℝ (P_slice c.1) := by
      intro c hc
      obtain ⟨w_H, d_H, hAff, _⟩ := hSlice c hc
      rw [← hPH_eq c.1 w_H d_H hAff]
      intro x hx y hy a b ha hb hab
      refine ⟨hConvCell c.1 hx.1 hy.1 ha hb hab, ?_⟩
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx.2, hy.2]
      calc a * (c_slit - d_H) + b * (c_slit - d_H)
          = (a + b) * (c_slit - d_H) := by ring
        _ = c_slit - d_H := by rw [hab, one_mul]
    have hConj1 : (cellStars.map (fun c => c.2.1)).Nodup := by
      rw [List.nodup_iff_injective_get]
      intro i j hij
      have hi_lt : i.val < cellStars.length := by simpa using i.isLt
      have hj_lt : j.val < cellStars.length := by simpa using j.isLt
      let i' : Fin cellStars.length := ⟨i.val, hi_lt⟩
      let j' : Fin cellStars.length := ⟨j.val, hj_lt⟩
      have hEq_b : (cellStars[i'.val]'i'.isLt).2.1 = (cellStars[j'.val]'j'.isLt).2.1 := by
        simpa [List.get_eq_getElem] using hij
      by_contra hne
      have hne' : i' ≠ j' := fun h => hne (Fin.ext (Fin.mk.inj h))
      obtain ⟨_, _, _, hS_i⟩ := hSlice _ (List.getElem_mem hi_lt)
      obtain ⟨_, _, _, hS_j⟩ := hSlice _ (List.getElem_mem hj_lt)
      have hb_i : (cellStars[i'.val]'i'.isLt).2.1 ∈ interior (polyCellSet (cellStars[i'.val]'i'.isLt).1) :=
        hS_i.2.2.1
      have hb_j : (cellStars[i'.val]'i'.isLt).2.1 ∈ polyCellSet (cellStars[j'.val]'j'.isLt).1 := by
        rw [hEq_b]; exact interior_subset hS_j.2.2.1
      exact Set.disjoint_left.mp (hIntDisj i' j' hne') hb_i hb_j
    have hRimNotInt : ∀ c ∈ cellStars, ∀ q ∈ c.2.2, q ∉ interior (polyCellSet c.1) := by
      intro c hc q hq hq_int
      obtain ⟨w_H, d_H, _, hS⟩ := hSlice c hc
      obtain ⟨_, _, p₁, hp₁, p₂, _, hdet, hp₁_eq, _⟩ := hS.2.2.2.2.1 q hq
      have hp₁_ne : p₁.1 ≠ 0 := by
        intro h0; apply hdet; rw [h0]; simp [det3Vec]
      let g : ℝ → R3 := fun t => q + t • p₁.1
      have hCont_g : Continuous g :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hg0 : g 0 ∈ interior (polyCellSet c.1) := by dsimp only [g]; simpa using hq_int
      obtain ⟨δ, hδ_pos, hBall⟩ :=
        Metric.mem_nhds_iff.mp (hCont_g.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hg0))
      have ht_ball : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
      have hgt_mem : g (δ / 2) ∈ polyCellSet c.1 := interior_subset (hBall ht_ball)
      have hle : inner ℝ p₁.1 (q + (δ / 2) • p₁.1) ≤ p₁.2 := hgt_mem p₁ hp₁
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp₁_eq] at hle
      have hnorm_pos : 0 < ‖p₁.1‖ := norm_pos_iff.mpr hp₁_ne
      have hprod_pos : 0 < (δ / 2) * ‖p₁.1‖ ^ 2 := by positivity
      linarith
    have hConj2 : ∀ c₁ ∈ cellStars, ∀ c₂ ∈ cellStars, ∀ q ∈ c₂.2.2, c₁.2.1 ≠ q := by
      intro c₁ hc₁ c₂ hc₂ q hq hEq
      rcases List.mem_iff_getElem.mp hc₁ with ⟨i₁, hi₁, rfl⟩
      rcases List.mem_iff_getElem.mp hc₂ with ⟨i₂, hi₂, rfl⟩
      by_cases hij : i₁ = i₂
      · subst hij
        obtain ⟨_, _, _, hS₁⟩ := hSlice _ (List.getElem_mem hi₁)
        exact hRimNotInt _ (List.getElem_mem hi₁) q hq (hEq ▸ hS₁.2.2.1)
      · obtain ⟨_, _, _, hS₁⟩ := hSlice _ (List.getElem_mem hi₁)
        obtain ⟨_, _, _, hS₂⟩ := hSlice _ (List.getElem_mem hi₂)
        have hq_cell : q ∈ polyCellSet (cellStars[i₂]'hi₂).1 := (hS₂.2.2.2.2.1 q hq).1.1
        exact Set.disjoint_left.mp
          (hIntDisj ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ (fun h => hij (Fin.mk.inj h)))
          hS₁.2.2.1 (hEq.symm ▸ hq_cell)
    have hConj3 : S_raw.Nodup := by
      rw [hSraw, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro c hc
        obtain ⟨_, _, _, hS⟩ := hSlice c hc
        exact hS.2.2.2.2.2.2.2.2.1
      · refine List.Pairwise.of_map (fun c => c.2.1) ?_ hConj1
        intro c₁ c₂ hne t ht₁ ht₂
        rcases List.mem_map.mp ht₁ with ⟨_, _, rfl⟩
        rcases List.mem_map.mp ht₂ with ⟨_, _, hEq⟩
        exact hne (congrArg Prod.fst hEq).symm
    have hConj4 : ∀ t ∈ S_raw, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro t ht
      rw [hSraw, List.mem_flatMap] at ht
      rcases ht with ⟨c, hc, ht_c⟩
      obtain ⟨_, _, _, hS⟩ := hSlice c hc
      exact hS.2.2.2.2.2.2.2.2.2.2.1 t ht_c
    have hTriHull3 : ∀ (b u v y : R3), y ∈ convexHull ℝ ({b, u, v} : Set R3) →
        ∃ a₀ a₁ a₂ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ a₀ + a₁ + a₂ = 1 ∧
          a₀ • b + a₁ • u + a₂ • v = y := by
      intro b u v y hy
      let S : Set R3 := {z : R3 | ∃ a₀ a₁ a₂ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧
        a₀ + a₁ + a₂ = 1 ∧ a₀ • b + a₁ • u + a₂ • v = z}
      have hSub : ({b, u, v} : Set R3) ⊆ S := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
      have hConvS : Convex ℝ S := by
        rintro x₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, rfl⟩
               x₂ ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hsum_c, rfl⟩ p q hp hq hpq
        refine ⟨p * a₀ + q * c₀, p * a₁ + q * c₁, p * a₂ + q * c₂,
          by positivity, by positivity, by positivity, ?_, ?_⟩
        · calc (p * a₀ + q * c₀) + (p * a₁ + q * c₁) + (p * a₂ + q * c₂)
              = p * (a₀ + a₁ + a₂) + q * (c₀ + c₁ + c₂) := by ring
            _ = 1 := by rw [hsum_a, hsum_c]; linarith
        · module
      exact convexHull_min hSub hConvS hy
    have hBdryRim : ∀ (H : PolyCell3) (b u v y : R3),
        b ∈ interior (polyCellSet H) → u ∈ polyCellSet H → v ∈ polyCellSet H →
        y ∈ annTriSet (b, u, v) → y ∉ interior (polyCellSet H) →
        y ∈ segment ℝ u v := by
      intro H b u v y hb_int hu hv hy hy_nint
      obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, rfl⟩ := hTriHull3 b u v y hy
      rcases eq_or_lt_of_le ha₀ with rfl | ha₀_pos
      · refine ⟨a₁, a₂, ha₁, ha₂, by linarith, ?_⟩
        simp
      · exfalso
        apply hy_nint
        by_cases ha₀_ge1 : 1 ≤ a₀
        · have ha₀_eq : a₀ = 1 := by linarith
          have ha₁_eq : a₁ = 0 := by linarith
          have ha₂_eq : a₂ = 0 := by linarith
          rw [ha₀_eq, ha₁_eq, ha₂_eq]
          simpa using hb_int
        · have h1a₀_pos : 0 < 1 - a₀ := by linarith
          have h1a₀_ne : 1 - a₀ ≠ 0 := ne_of_gt h1a₀_pos
          let w : R3 := (a₁ / (1 - a₀)) • u + (a₂ / (1 - a₀)) • v
          have hw_mem : w ∈ polyCellSet H :=
            hConvCell H hu hv (div_nonneg ha₁ (le_of_lt h1a₀_pos))
              (div_nonneg ha₂ (le_of_lt h1a₀_pos))
              (by rw [← add_div, show a₁ + a₂ = 1 - a₀ by linarith, div_self h1a₀_ne])
          have hw_comb : a₀ • b + (1 - a₀) • w = a₀ • b + a₁ • u + a₂ • v := by
            dsimp only [w]
            rw [smul_add, smul_smul, smul_smul,
                mul_div_cancel₀ _ h1a₀_ne, mul_div_cancel₀ _ h1a₀_ne, ← add_assoc]
          rw [← hw_comb]
          exact (hConvCell H).combo_interior_self_mem_interior hb_int hw_mem
            ha₀_pos (le_of_lt h1a₀_pos) (by ring)
    have hExtremeOnSeg : ∀ c₁ ∈ cellStars, ∀ c₂ ∈ cellStars,
        ∀ q ∈ c₁.2.2, ∀ u₂ ∈ P_slice c₂.1, ∀ v₂ ∈ P_slice c₂.1,
        q ∈ segment ℝ u₂ v₂ → q = u₂ ∨ q = v₂ := by
      intro c₁ hc₁ c₂ hc₂ q hq u₂ hu₂ v₂ hv₂ hq_seg
      obtain ⟨w₁, d₁, hAff₁, hS₁⟩ := hSlice c₁ hc₁
      have hq_P₁ : q ∈ P_slice c₁.1 := by
        rw [← hPH_eq c₁.1 w₁ d₁ hAff₁]; exact (hS₁.2.2.2.2.1 q hq).1
      have hMidExt : ∀ x₁ ∈ P_slice c₂.1, ∀ x₂ ∈ P_slice c₂.1,
          q = (1 / 2 : ℝ) • (x₁ + x₂) → x₁ = x₂ := by
        intro x₁ hx₁ x₂ hx₂ hmid
        have hmid' : (1 - (1 / 2 : ℝ)) • x₁ + (1 / 2 : ℝ) • x₂ ∈ polyCellSet c₁.1 := by
          have hEq : (1 - (1 / 2 : ℝ)) • x₁ + (1 / 2 : ℝ) • x₂ = q := by
            rw [hmid]; module
          rw [hEq]; exact hq_P₁.1
        obtain ⟨hx₁_c₁, hx₂_c₁⟩ :=
          hCellFace c₁ hc₁ c₂ hc₂ x₁ hx₁.1 x₂ hx₂.1 (1 / 2) ⟨by norm_num, by norm_num⟩ hmid'
        have hx₁_PH₁ : x₁ ∈ {y : R3 | y ∈ polyCellSet c₁.1 ∧ inner ℝ w₁ y = c_slit - d₁} := by
          rw [hPH_eq c₁.1 w₁ d₁ hAff₁]; exact ⟨hx₁_c₁, hx₁.2⟩
        have hx₂_PH₁ : x₂ ∈ {y : R3 | y ∈ polyCellSet c₁.1 ∧ inner ℝ w₁ y = c_slit - d₁} := by
          rw [hPH_eq c₁.1 w₁ d₁ hAff₁]; exact ⟨hx₂_c₁, hx₂.2⟩
        exact (hS₁.2.2.2.2.1 q hq).2.1 x₁ hx₁_PH₁ x₂ hx₂_PH₁ hmid
      rcases hq_seg with ⟨a, b, ha, hb, hab, hq_ab⟩
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · right
        have hb1 : b = 1 := by linarith
        rw [← hq_ab, zero_smul, zero_add, hb1, one_smul]
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · left
          have ha1 : a = 1 := by linarith
          rw [← hq_ab, zero_smul, add_zero, ha1, one_smul]
        · left
          let δ : ℝ := min a b
          have hδ_pos : 0 < δ := lt_min ha_pos hb_pos
          have hδ_le_a : δ ≤ a := min_le_left a b
          have hδ_le_b : δ ≤ b := min_le_right a b
          let x₁ : R3 := (a + δ) • u₂ + (b - δ) • v₂
          let x₂ : R3 := (a - δ) • u₂ + (b + δ) • v₂
          have hx₁_mem : x₁ ∈ P_slice c₂.1 :=
            hConvSlice c₂ hc₂ hu₂ hv₂ (by linarith) (by linarith) (by linarith)
          have hx₂_mem : x₂ ∈ P_slice c₂.1 :=
            hConvSlice c₂ hc₂ hu₂ hv₂ (by linarith) (by linarith) (by linarith)
          have hmid_x : q = (1 / 2 : ℝ) • (x₁ + x₂) := by
            rw [← hq_ab]; dsimp only [x₁, x₂]; module
          have hx_eq : x₁ = x₂ := hMidExt x₁ hx₁_mem x₂ hx₂_mem hmid_x
          have hdiff_zero : (2 * δ) • (u₂ - v₂) = 0 := by
            calc (2 * δ) • (u₂ - v₂) = x₁ - x₂ := by dsimp only [x₁, x₂]; module
              _ = 0 := sub_eq_zero.mpr hx_eq
          have hu₂_eq_v₂ : u₂ = v₂ :=
            sub_eq_zero.mp ((smul_eq_zero.mp hdiff_zero).resolve_left (by linarith))
          rw [← hq_ab, hu₂_eq_v₂, ← add_smul, hab, one_smul]
    have hOpenEdgeMatch : ∀ c₁ ∈ cellStars, ∀ c₂ ∈ cellStars,
        ∀ j₁ : Fin c₁.2.2.length, ∀ j₂ : Fin c₂.2.2.length,
        let u₁ := c₁.2.2[j₁.val]'j₁.isLt
        let v₁ := c₁.2.2[(j₁.val + 1) % c₁.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
        let u₂ := c₂.2.2[j₂.val]'j₂.isLt
        let v₂ := c₂.2.2[(j₂.val + 1) % c₂.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₂.isLt))
        ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
          (1 - θ) • u₁ + θ • v₁ ∈ segment ℝ u₂ v₂ →
          ({u₂, v₂} : Set R3) = {u₁, v₁} := by
      intro c₁ hc₁ c₂ hc₂ j₁ j₂ u₁ v₁ u₂ v₂ θ hθ hy_seg
      obtain ⟨w₁, d₁, hAff₁, hS₁⟩ := hSlice c₁ hc₁
      obtain ⟨w₂, d₂, hAff₂, hS₂⟩ := hSlice c₂ hc₂
      have hu₁_P₁ : u₁ ∈ P_slice c₁.1 := by
        rw [← hPH_eq c₁.1 w₁ d₁ hAff₁]; exact (hS₁.2.2.2.2.1 u₁ (List.getElem_mem _)).1
      have hv₁_P₁ : v₁ ∈ P_slice c₁.1 := by
        rw [← hPH_eq c₁.1 w₁ d₁ hAff₁]; exact (hS₁.2.2.2.2.1 v₁ (List.getElem_mem _)).1
      have hu₂_P₂ : u₂ ∈ P_slice c₂.1 := by
        rw [← hPH_eq c₂.1 w₂ d₂ hAff₂]; exact (hS₂.2.2.2.2.1 u₂ (List.getElem_mem _)).1
      have hv₂_P₂ : v₂ ∈ P_slice c₂.1 := by
        rw [← hPH_eq c₂.1 w₂ d₂ hAff₂]; exact (hS₂.2.2.2.2.1 v₂ (List.getElem_mem _)).1
      have hy_P₂ : (1 - θ) • u₁ + θ • v₁ ∈ P_slice c₂.1 :=
        (hConvSlice c₂ hc₂).segment_subset hu₂_P₂ hv₂_P₂ hy_seg
      obtain ⟨hu₁_c₂, hv₁_c₂⟩ :=
        hCellFace c₂ hc₂ c₁ hc₁ u₁ hu₁_P₁.1 v₁ hv₁_P₁.1 θ hθ hy_P₂.1
      have hu₁_PH₂ : u₁ ∈ {y : R3 | y ∈ polyCellSet c₂.1 ∧ inner ℝ w₂ y = c_slit - d₂} := by
        rw [hPH_eq c₂.1 w₂ d₂ hAff₂]; exact ⟨hu₁_c₂, hu₁_P₁.2⟩
      have hv₁_PH₂ : v₁ ∈ {y : R3 | y ∈ polyCellSet c₂.1 ∧ inner ℝ w₂ y = c_slit - d₂} := by
        rw [hPH_eq c₂.1 w₂ d₂ hAff₂]; exact ⟨hv₁_c₂, hv₁_P₁.2⟩
      have hy_PH₂ : (1 - θ) • u₁ + θ • v₁ ∈
          {y : R3 | y ∈ polyCellSet c₂.1 ∧ inner ℝ w₂ y = c_slit - d₂} := by
        rw [hPH_eq c₂.1 w₂ d₂ hAff₂]; exact hy_P₂
      obtain ⟨p, hp_mem, _, hp_iff⟩ := hS₂.2.2.2.2.2.2.2.1 j₂
      have hpu₁_le : inner ℝ p.1 u₁ ≤ p.2 := hu₁_c₂ p hp_mem
      have hpv₁_le : inner ℝ p.1 v₁ ≤ p.2 := hv₁_c₂ p hp_mem
      have hpy_eq : inner ℝ p.1 ((1 - θ) • u₁ + θ • v₁) = p.2 :=
        (hp_iff _ hy_PH₂).mpr hy_seg
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hpy_eq
      have hθ0 : 0 < θ := hθ.1
      have hθ1 : 0 < 1 - θ := sub_pos.mpr hθ.2
      have hpu₁_eq : inner ℝ p.1 u₁ = p.2 := by nlinarith
      have hpv₁_eq : inner ℝ p.1 v₁ = p.2 := by nlinarith
      have hu₁_seg : u₁ ∈ segment ℝ u₂ v₂ := (hp_iff u₁ hu₁_PH₂).mp hpu₁_eq
      have hv₁_seg : v₁ ∈ segment ℝ u₂ v₂ := (hp_iff v₁ hv₁_PH₂).mp hpv₁_eq
      have hu₁_end := hExtremeOnSeg c₁ hc₁ c₂ hc₂ u₁ (List.getElem_mem _) u₂ hu₂_P₂ v₂ hv₂_P₂ hu₁_seg
      have hv₁_end := hExtremeOnSeg c₁ hc₁ c₂ hc₂ v₁ (List.getElem_mem _) u₂ hu₂_P₂ v₂ hv₂_P₂ hv₁_seg
      have huv₁_ne : u₁ ≠ v₁ := by
        intro hEq
        have hidx : j₁.val = (j₁.val + 1) % c₁.2.2.length :=
          (List.Nodup.getElem_inj_iff hS₁.2.1).mp hEq
        have hlen3 : 3 ≤ c₁.2.2.length := hS₁.1
        have hj_lt : j₁.val < c₁.2.2.length := j₁.isLt
        by_cases hlt : j₁.val + 1 < c₁.2.2.length
        · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
        · have heq_len : j₁.val + 1 = c₁.2.2.length := by omega
          rw [heq_len, Nat.mod_self] at hidx; omega
      rcases hu₁_end with hu | hu <;> rcases hv₁_end with hv | hv
      · exact absurd (hu.trans hv.symm) huv₁_ne
      · rw [hu, hv]
      · rw [hu, hv, Set.pair_comm]
      · exact absurd (hu.trans hv.symm) huv₁_ne
    have hTriSubCell : ∀ c ∈ cellStars, ∀ t ∈ pullbackStarTris c.2.1 c.2.2,
        annTriSet t ⊆ polyCellSet c.1 := by
      intro c hc t ht
      obtain ⟨_, _, _, hS⟩ := hSlice c hc
      rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
      refine convexHull_min ?_ (hConvCell c.1)
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact interior_subset hS.2.2.1
      · exact (hS.2.2.2.2.1 _ (List.getElem_mem _)).1.1
      · exact (hS.2.2.2.2.1 _ (List.getElem_mem _)).1.1
    have hConj5 : ∀ t₁ ∈ S_raw, ∀ t₂ ∈ S_raw,
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
      intro t₁ ht₁ t₂ ht₂
      apply Set.Subset.antisymm
      · rw [hSraw, List.mem_flatMap] at ht₁ ht₂
        rcases ht₁ with ⟨c₁, hc₁, ht₁_c⟩
        rcases ht₂ with ⟨c₂, hc₂, ht₂_c⟩
        rcases List.mem_iff_getElem.mp hc₁ with ⟨i₁, hi₁, rfl⟩
        rcases List.mem_iff_getElem.mp hc₂ with ⟨i₂, hi₂, rfl⟩
        by_cases hij : i₁ = i₂
        · subst hij
          obtain ⟨_, _, _, hS₁⟩ := hSlice _ (List.getElem_mem hi₁)
          rw [hS₁.2.2.2.2.2.2.2.2.2.2.2.2 t₁ ht₁_c t₂ ht₂_c]
        · rintro y ⟨hy₁, hy₂⟩
          set c₁ := cellStars[i₁]'hi₁
          set c₂ := cellStars[i₂]'hi₂
          have hc₁_mem : c₁ ∈ cellStars := List.getElem_mem hi₁
          have hc₂_mem : c₂ ∈ cellStars := List.getElem_mem hi₂
          obtain ⟨w₁, d₁, hAff₁, hS₁⟩ := hSlice c₁ hc₁_mem
          obtain ⟨w₂, d₂, hAff₂, hS₂⟩ := hSlice c₂ hc₂_mem
          have hy_c₁ : y ∈ polyCellSet c₁.1 := hTriSubCell c₁ hc₁_mem t₁ ht₁_c hy₁
          have hy_c₂ : y ∈ polyCellSet c₂.1 := hTriSubCell c₂ hc₂_mem t₂ ht₂_c hy₂
          have hy_nint₁ : y ∉ interior (polyCellSet c₁.1) := fun h =>
            Set.disjoint_left.mp (hIntDisj ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ (fun heq => hij (Fin.mk.inj heq))) h hy_c₂
          have hy_nint₂ : y ∉ interior (polyCellSet c₂.1) := fun h =>
            Set.disjoint_left.mp (hIntDisj ⟨i₂, hi₂⟩ ⟨i₁, hi₁⟩ (fun heq => hij (Fin.mk.inj heq).symm)) h hy_c₁
          rcases List.mem_map.mp ht₁_c with ⟨j₁, _, ht₁_eq⟩
          rcases List.mem_map.mp ht₂_c with ⟨j₂, _, ht₂_eq⟩
          set u₁ := c₁.2.2[j₁.val]'j₁.isLt
          set v₁ := c₁.2.2[(j₁.val + 1) % c₁.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
          set u₂ := c₂.2.2[j₂.val]'j₂.isLt
          set v₂ := c₂.2.2[(j₂.val + 1) % c₂.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₂.isLt))
          have hu₁_P₁ : u₁ ∈ P_slice c₁.1 := by
            rw [← hPH_eq c₁.1 w₁ d₁ hAff₁]; exact (hS₁.2.2.2.2.1 u₁ (List.getElem_mem _)).1
          have hv₁_P₁ : v₁ ∈ P_slice c₁.1 := by
            rw [← hPH_eq c₁.1 w₁ d₁ hAff₁]; exact (hS₁.2.2.2.2.1 v₁ (List.getElem_mem _)).1
          have hu₂_P₂ : u₂ ∈ P_slice c₂.1 := by
            rw [← hPH_eq c₂.1 w₂ d₂ hAff₂]; exact (hS₂.2.2.2.2.1 u₂ (List.getElem_mem _)).1
          have hv₂_P₂ : v₂ ∈ P_slice c₂.1 := by
            rw [← hPH_eq c₂.1 w₂ d₂ hAff₂]; exact (hS₂.2.2.2.2.1 v₂ (List.getElem_mem _)).1
          rw [← ht₁_eq] at hy₁ ⊢
          rw [← ht₂_eq] at hy₂ ⊢
          have hy_seg₁ : y ∈ segment ℝ u₁ v₁ :=
            hBdryRim c₁.1 c₁.2.1 u₁ v₁ y hS₁.2.2.1 hu₁_P₁.1 hv₁_P₁.1 hy₁ hy_nint₁
          have hy_seg₂ : y ∈ segment ℝ u₂ v₂ :=
            hBdryRim c₂.1 c₂.2.1 u₂ v₂ y hS₂.2.2.1 hu₂_P₂.1 hv₂_P₂.1 hy₂ hy_nint₂
          rcases hy_seg₁ with ⟨a, b, ha, hb, hab, hy_ab⟩
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hy_eq_v₁ : y = v₁ := by
              have hb1 : b = 1 := by linarith
              rw [← hy_ab, zero_smul, zero_add, hb1, one_smul]
            rw [hy_eq_v₁] at hy_seg₂ ⊢
            have hv₁_end := hExtremeOnSeg c₁ hc₁_mem c₂ hc₂_mem v₁ (List.getElem_mem _)
              u₂ hu₂_P₂ v₂ hv₂_P₂ hy_seg₂
            refine subset_convexHull ℝ _ ⟨by simp, ?_⟩
            rcases hv₁_end with hv | hv <;> simp [hv]
          · rcases eq_or_lt_of_le hb with rfl | hb_pos
            · have hy_eq_u₁ : y = u₁ := by
                have ha1 : a = 1 := by linarith
                rw [← hy_ab, zero_smul, add_zero, ha1, one_smul]
              rw [hy_eq_u₁] at hy_seg₂ ⊢
              have hu₁_end := hExtremeOnSeg c₁ hc₁_mem c₂ hc₂_mem u₁ (List.getElem_mem _)
                u₂ hu₂_P₂ v₂ hv₂_P₂ hy_seg₂
              refine subset_convexHull ℝ _ ⟨by simp, ?_⟩
              rcases hu₁_end with hu | hu <;> simp [hu]
            · have hb_lt1 : b < 1 := by linarith
              have ha_eq : a = 1 - b := by linarith
              have hy_θ : (1 - b) • u₁ + b • v₁ ∈ segment ℝ u₂ v₂ := by
                rwa [← ha_eq, hy_ab]
              have hPairEq : ({u₂, v₂} : Set R3) = {u₁, v₁} :=
                hOpenEdgeMatch c₁ hc₁_mem c₂ hc₂_mem j₁ j₂ b ⟨hb_pos, hb_lt1⟩ hy_θ
              have hSubInter : ({u₁, v₁} : Set R3) ⊆
                  ({c₁.2.1, u₁, v₁} : Set R3) ∩ ({c₂.2.1, u₂, v₂} : Set R3) := by
                intro z hz
                refine ⟨Set.mem_insert_of_mem _ hz, ?_⟩
                rw [← hPairEq] at hz
                exact Set.mem_insert_of_mem _ hz
              have hy_pair : y ∈ convexHull ℝ ({u₁, v₁} : Set R3) := by
                rw [convexHull_pair]
                exact ⟨a, b, ha, hb, hab, hy_ab⟩
              exact convexHull_mono hSubInter hy_pair
      · exact convexHull_min
          (fun z hz => ⟨subset_convexHull ℝ _ hz.1, subset_convexHull ℝ _ hz.2⟩)
          ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))
    refine ⟨hConj1, hConj2, hConj3, hConj4, hConj5, ?_⟩
    intro c₁ hc₁ j₁ u₁ v₁ t₂ ht₂ ht₂_ne hmid_t₂
    rw [hSraw, List.mem_flatMap] at ht₂
    rcases ht₂ with ⟨c₂, hc₂, ht₂_c⟩
    rcases List.mem_iff_getElem.mp hc₁ with ⟨i₁, hi₁, hc₁_eq⟩
    rcases List.mem_iff_getElem.mp hc₂ with ⟨i₂, hi₂, rfl⟩
    set s₂ := cellStars[i₂]'hi₂
    have hs₂_mem : s₂ ∈ cellStars := List.getElem_mem hi₂
    obtain ⟨_, _, _, hS₁⟩ := hSlice c₁ hc₁
    obtain ⟨_, _, _, hS₂⟩ := hSlice s₂ hs₂_mem
    rcases List.mem_map.mp ht₂_c with ⟨j₂, _, ht₂_eq⟩
    have hij : i₁ ≠ i₂ := by
      intro hEq
      subst hEq
      exact ht₂_ne ((congrArg Prod.fst ht₂_eq).symm.trans (congrArg (fun x => x.2.1) hc₁_eq))
    let m : R3 := (1 / 2 : ℝ) • (u₁ + v₁)
    have hu₁_c₁ : u₁ ∈ polyCellSet c₁.1 := (hS₁.2.2.2.2.1 u₁ (List.getElem_mem _)).1.1
    have hv₁_c₁ : v₁ ∈ polyCellSet c₁.1 := (hS₁.2.2.2.2.1 v₁ (List.getElem_mem _)).1.1
    have hm_eq : m = (1 - (1 / 2 : ℝ)) • u₁ + (1 / 2 : ℝ) • v₁ := by dsimp only [m]; module
    have hm_c₁ : m ∈ polyCellSet c₁.1 := by
      rw [hm_eq]; exact hConvCell c₁.1 hu₁_c₁ hv₁_c₁ (by norm_num) (by norm_num) (by norm_num)
    have hm_nint₂ : m ∉ interior (polyCellSet s₂.1) := by
      intro h
      have hm_c₁' : m ∈ polyCellSet (cellStars[i₁]'hi₁).1 := hc₁_eq.symm ▸ hm_c₁
      exact Set.disjoint_left.mp
        (hIntDisj ⟨i₂, hi₂⟩ ⟨i₁, hi₁⟩ (fun heq => hij (Fin.mk.inj heq).symm)) h hm_c₁'
    set u₂ := s₂.2.2[j₂.val]'j₂.isLt
    set v₂ := s₂.2.2[(j₂.val + 1) % s₂.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₂.isLt))
    have hu₂_c₂ : u₂ ∈ polyCellSet s₂.1 := (hS₂.2.2.2.2.1 u₂ (List.getElem_mem _)).1.1
    have hv₂_c₂ : v₂ ∈ polyCellSet s₂.1 := (hS₂.2.2.2.2.1 v₂ (List.getElem_mem _)).1.1
    rw [← ht₂_eq] at hmid_t₂ ⊢
    have hm_seg₂ : m ∈ segment ℝ u₂ v₂ :=
      hBdryRim s₂.1 s₂.2.1 u₂ v₂ m hS₂.2.2.1 hu₂_c₂ hv₂_c₂ hmid_t₂ hm_nint₂
    rw [hm_eq] at hm_seg₂
    exact hOpenEdgeMatch c₁ hc₁ s₂ hs₂_mem j₁ j₂ (1 / 2) ⟨by norm_num, by norm_num⟩ hm_seg₂

  
  intro h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
    c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
    cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁
    sgn stars S_raw
    _hδ_pos _hr₀_ge _hμ_pos _hμ_le _hℓa_pos _hℓab _hℓb1 _hℓ12 _hSgn hBundle hRaw
  let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
  let W_core : Set R3 := {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧ |ρ_step z - r₀| ≤ c_shell}
  let K₁ : CombMan3 := combSd K₀
  obtain ⟨_, _, _, _, _, _, _, _,
      _, _, _, _, _, _,
      hLoc_K1, hInj_K1, _, _,
      _, _, _,
      _, _, _, _, _,
      _, _, _, _,
      _, _, _, _, _, _, _,
      _, _, _,
      _, _, _,
      hCells_eq, hPart_W, hTet1_props, _⟩ := hBundle
  obtain ⟨hNodup_pair, hSraw_eq, hStar_iff, hStar_slice⟩ := hRaw
  have hNodup_K1 : K₁.tets.Nodup := List.Nodup.of_map tetFinset hLoc_K1.2.1
  have hPart_flat : IsPolyCellPartition W_core (K₁.tets.flatMap cellsOfTet₁) :=
    hCells_eq ▸ hPart_W
  have hSubTet : ∀ (T : Tet3) (a₀ a_θ a_r : R3 × ℝ) (H : PolyCell3),
      H ∈ sdSubCellsOfTet T a₀ a_θ a_r → polyCellSet H ⊆ polyCellSet (tetCell T) := by
    intro T a₀ a_θ a_r H hH
    rcases List.mem_map.mp (List.mem_filter.mp hH).1 with ⟨_, _, rfl⟩
    intro y hy q hq
    exact hy q (List.mem_append_left _ hq)
  have hStarMem : ∀ s ∈ stars, s.1 ∈ K₁.tets ∧ s.2.1 ∈ cellsOfTet₁ s.1 := by
    intro s hs
    have hmem : (s.1, s.2.1) ∈ stars.map (fun s => (s.1, s.2.1)) :=
      List.mem_map.mpr ⟨s, hs, rfl⟩
    have h := (hStar_iff s.1 s.2.1).mp hmem
    exact ⟨h.1, h.2.2.2.2.1⟩
  let cellStars : List (PolyCell3 × R3 × List R3) := stars.map Prod.snd
  have hSraw_cs : S_raw = cellStars.flatMap (fun c => pullbackStarTris c.2.1 c.2.2) := by
    dsimp only [cellStars]
    rw [List.flatMap_map]
    exact hSraw_eq
  have hSlice_cs : ∀ c ∈ cellStars,
      ∃ (w_H : R3) (d_H : ℝ),
        (∀ y ∈ polyCellSet c.1, Ψ_K y = inner ℝ w_H y + d_H) ∧
        IsSlicePolygonStar c.1 w_H (c_slit - d_H) 1 c.2.1 c.2.2 := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨s, hs, rfl⟩
    exact hStar_slice s hs
  have hIntDisj_cs : ∀ i j : Fin cellStars.length, i ≠ j →
      Disjoint (interior (polyCellSet (cellStars[i.val]'i.isLt).1))
        (polyCellSet (cellStars[j.val]'j.isLt).1) := by
    intro i j hij
    have hi_s : i.val < stars.length := by simpa [cellStars] using i.isLt
    have hj_s : j.val < stars.length := by simpa [cellStars] using j.isLt
    have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hPairNe : ((stars[i.val]'hi_s).1, (stars[i.val]'hi_s).2.1) ≠
        ((stars[j.val]'hj_s).1, (stars[j.val]'hj_s).2.1) := by
      intro hEq
      have hi_m : i.val < (stars.map (fun s => (s.1, s.2.1))).length := by simpa using hi_s
      have hj_m : j.val < (stars.map (fun s => (s.1, s.2.1))).length := by simpa using hj_s
      have hMapEq : (stars.map (fun s => (s.1, s.2.1)))[i.val]'hi_m =
          (stars.map (fun s => (s.1, s.2.1)))[j.val]'hj_m := by
        simpa only [List.getElem_map] using hEq
      exact hij_val ((List.Nodup.getElem_inj_iff hNodup_pair).mp hMapEq)
    obtain ⟨ht_i, hH_i⟩ := hStarMem _ (List.getElem_mem hi_s)
    obtain ⟨ht_j, hH_j⟩ := hStarMem _ (List.getElem_mem hj_s)
    have hDisj := hS2.2 K₁.tets cellsOfTet₁ W_core hNodup_K1 hPart_flat
      _ ht_i _ hH_i _ ht_j _ hH_j hPairNe
    simpa only [cellStars, List.getElem_map] using hDisj
  have hCellFace_cs : ∀ c₁ ∈ cellStars, ∀ c₂ ∈ cellStars,
      ∀ x₁ ∈ polyCellSet c₂.1, ∀ x₂ ∈ polyCellSet c₂.1,
      ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        (1 - θ) • x₁ + θ • x₂ ∈ polyCellSet c₁.1 →
        x₁ ∈ polyCellSet c₁.1 ∧ x₂ ∈ polyCellSet c₁.1 := by
    intro c₁ hc₁ c₂ hc₂ x₁ hx₁ x₂ hx₂ θ hθ hz
    rcases List.mem_map.mp hc₁ with ⟨s₁, hs₁, rfl⟩
    rcases List.mem_map.mp hc₂ with ⟨s₂, hs₂, rfl⟩
    obtain ⟨ht₁, hH₁⟩ := hStarMem s₁ hs₁
    obtain ⟨ht₂, hH₂⟩ := hStarMem s₂ hs₂
    obtain ⟨hDet₁, _, _, _, ⟨a₀₁, a_θ₁, a_r₁, hSub₁_eq, hAff₁, _⟩, _⟩ := hTet1_props s₁.1 ht₁
    obtain ⟨hDet₂, _, _, _, ⟨a₀₂, a_θ₂, a_r₂, hSub₂_eq, hAff₂, _⟩, _⟩ := hTet1_props s₂.1 ht₂
    let T₁ : Tet3 := (K₁.pos s₁.1.1, K₁.pos s₁.1.2.1, K₁.pos s₁.1.2.2.1, K₁.pos s₁.1.2.2.2)
    let T₂ : Tet3 := (K₁.pos s₂.1.1, K₁.pos s₂.1.2.1, K₁.pos s₂.1.2.2.1, K₁.pos s₂.1.2.2.2)
    have hH₁_sd : s₁.2.1 ∈ sdSubCellsOfTet T₁ a₀₁ a_θ₁ a_r₁ := hSub₁_eq ▸ hH₁
    have hH₂_sd : s₂.2.1 ∈ sdSubCellsOfTet T₂ a₀₂ a_θ₂ a_r₂ := hSub₂_eq ▸ hH₂
    have hx₁T₂ : x₁ ∈ polyCellSet (tetCell T₂) := hSubTet T₂ a₀₂ a_θ₂ a_r₂ s₂.2.1 hH₂_sd hx₁
    have hx₂T₂ : x₂ ∈ polyCellSet (tetCell T₂) := hSubTet T₂ a₀₂ a_θ₂ a_r₂ s₂.2.1 hH₂_sd hx₂
    have hzT₁ : (1 - θ) • x₁ + θ • x₂ ∈ polyCellSet (tetCell T₁) :=
      hSubTet T₁ a₀₁ a_θ₁ a_r₁ s₁.2.1 hH₁_sd hz
    obtain ⟨hx₁T₁, hx₂T₁⟩ :=
      (hS1 K₁ hInj_K1).2 s₁.1 ht₁ s₂.1 ht₂ hDet₁ hDet₂ x₁ hx₁T₂ x₂ hx₂T₂ θ hθ hzT₁
    exact hS2.1 f₂_fn (sdTiltTheta Φ_step ℓ_a ℓ_b) (fun y => |ρ_step y - r₀| / (2 * η₀))
      T₁ T₂ a₀₁ a_θ₁ a_r₁ a₀₂ a_θ₂ a_r₂ s₁.2.1 s₂.2.1 hH₁_sd hH₂_sd hAff₁ hAff₂
      x₁ hx₁ x₂ hx₂ hx₁T₁ hx₂T₁ θ hθ hz
  obtain ⟨hOut1, hOut2, hOut3, hOut4, hOut5, hOut6⟩ :=
    hS3 Ψ_K c_slit cellStars S_raw hSraw_cs hSlice_cs hIntDisj_cs hCellFace_cs
  refine ⟨?_, ?_, hOut3, hOut4, hOut5, ?_⟩
  · dsimp only [cellStars] at hOut1
    rwa [List.map_map] at hOut1
  · intro s₁ hs₁ s₂ hs₂ q hq
    exact hOut2 s₁.2 (List.mem_map.mpr ⟨s₁, hs₁, rfl⟩) s₂.2 (List.mem_map.mpr ⟨s₂, hs₂, rfl⟩) q hq
  · intro s₁ hs₁ j₁
    exact hOut6 s₁.2 (List.mem_map.mpr ⟨s₁, hs₁, rfl⟩) j₁


theorem sd2_join_ray_local_inj_and_ivt_lift : ∀ (h_tilde Φ_step : R3 → R3) (Y_m : Set R3)
      (p : ℝ × ℝ) (r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ : ℝ) (K : List AnnTri3)
      (c_shell c_slit η₀ R_box ε_top ε_bot : ℝ)
      (Ψ_K Φ_bic f₂_fn : R3 → ℝ) (π₀ ρ_out : R3 → R3)
      (cells_core cells_MK : List PolyCell3)
      (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cellsOfTet₁ : (Fin (combSd K₀).n × Fin (combSd K₀).n ×
                      Fin (combSd K₀).n × Fin (combSd K₀).n) → List PolyCell3)
      (planes_1 planes_2 : List (R3 × ℝ)) (G₁ : R3 → ℝ)
      (sgn : ℝ)
      (stars : List ((Fin (combSd K₀).n × Fin (combSd K₀).n ×
                      Fin (combSd K₀).n × Fin (combSd K₀).n) ×
                     PolyCell3 × R3 × List R3))
      (S_raw : List AnnTri3),
      (sgn = 1 ∨ sgn = -1) →
      IsSd2CoreSlitBundle h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
        c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
        cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ →
      IsSd2RawStarData K₀ V_S₀ sideOfSimp cellsOfTet₁ Ψ_K c_slit sgn stars S_raw →
      (let W_core : Set R3 :=
         {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧
           |max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|) - r₀| ≤ c_shell};
       annSurfCarrier S_raw =
         {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * c_slit} →
       HasLocalJoinRayData W_core (annSurfCarrier S_raw)
         (stars.map (fun s => (s.2.2.1, s.2.2.2)))) :=
by
  intro h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
    c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
    cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁
    sgn stars S_raw hSgn hBundle hRaw W_core hCarrier
  let F_core : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ₂}
  let K₁ : CombMan3 := combSd K₀
  let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin
  let V_S₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun u => (eV₁.symm u).1 ⊆ V_S₀)
  let σ₁ : Fin K₁.n → ℝ := fun u => sideOfSimp (eV₁.symm u).1
  obtain ⟨_, hc_slit, _, _, _, _, _, _,
      _, _, _, _, _, _,
      _, hInj_K1_raw, hImg_K1_raw, _,
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, hf2_bary_raw, _, hCont_Ψ_raw, hBounds_Ψ_raw, hZero_Ψ_raw,
      _, _, _, _, _, hAbs_bic_raw, hBic_tet_raw,
      hCells_eq_raw, hPart_W_raw, hTet1_props, hCell_props,
      _, _, _, _, _, _, _, _, _, _,
      _, hMaps_π_raw, _, hπ_bary_raw, _⟩ := hBundle
  have hInj_K1 : Set.InjOn K₁.geomMap K₁.carrier := hInj_K1_raw
  have hImg_K1 : K₁.geomMap '' K₁.carrier = W_core := hImg_K1_raw
  have hf2_bary : ∀ w ∈ K₁.carrier, f₂_fn (K₁.geomMap w) = ∑ u ∈ Finset.univ \ V_S₁, w u :=
    hf2_bary_raw
  have hCont_Ψ : ContinuousOn Ψ_K W_core := hCont_Ψ_raw
  have hBounds_Ψ : ∀ y ∈ W_core, 0 ≤ f₂_fn y ∧ f₂_fn y ≤ Ψ_K y ∧ Ψ_K y ≤ 1 := hBounds_Ψ_raw
  have hZero_Ψ : ∀ y ∈ W_core, Ψ_K y = 0 ↔ y ∈ F_core := hZero_Ψ_raw
  have hAbs_bic : ∀ y ∈ W_core, Ψ_K y ≤ 3 / 4 → |Φ_bic y| = Ψ_K y := hAbs_bic_raw
  have hBic_tet : ∀ t₁ ∈ K₁.tets, ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
      Ψ_K (K₁.geomMap w) ≤ 3 / 4 →
      ∀ u ∈ tetFinset t₁ \ V_S₁, 0 < w u → Φ_bic (K₁.geomMap w) = σ₁ u * Ψ_K (K₁.geomMap w) :=
    hBic_tet_raw
  have hCells_eq : cells_core = K₁.tets.flatMap cellsOfTet₁ := hCells_eq_raw
  have hPart_W : IsPolyCellPartition W_core cells_core := hPart_W_raw
  have hTet_det : ∀ t₁ ∈ K₁.tets,
      0 < tetDet (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2) :=
    fun t₁ ht₁ => (hTet1_props t₁ ht₁).1
  have hTet_part : ∀ t₁ ∈ K₁.tets,
      IsPolyCellPartition
        (polyCellSet (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)))
        (cellsOfTet₁ t₁) :=
    fun t₁ ht₁ => (hTet1_props t₁ ht₁).2.2.2.1
  have hTet_slope : ∀ t₁ ∈ K₁.tets, ∀ H ∈ cellsOfTet₁ t₁,
      (∃ y₀ ∈ polyCellSet H, Ψ_K y₀ < 1) →
      ∀ w : R3, ∀ d : ℝ, (∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d) →
      ∀ q₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁),
      ∀ q₁ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ V_S₁),
        (3 / 10 : ℝ) ≤ inner ℝ w (q₁ - q₀) :=
    fun t₁ ht₁ => (hTet1_props t₁ ht₁).2.2.2.2.2
  have hCell_aff : ∀ H ∈ cells_core,
      ∃ (w : R3) (d : ℝ), ∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d :=
    fun H hH => (hCell_props H hH).2.2.2.2.1
  have hMaps_π : Set.MapsTo π₀ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ c_slit} F_core := hMaps_π_raw
  have hπ_bary : ∀ w ∈ K₁.carrier, f₂_fn (K₁.geomMap w) < 1 →
      π₀ (K₁.geomMap w) =
        K₁.geomMap (fun u => if u ∈ V_S₁ then w u / (1 - f₂_fn (K₁.geomMap w)) else 0) :=
    hπ_bary_raw
  have hRaw_mem : ∀ s ∈ stars, s.1 ∈ K₁.tets ∧ s.2.1 ∈ cellsOfTet₁ s.1 := by
    intro s hs
    have hm := (hRaw.2.2.1 s.1 s.2.1).mp
      (List.mem_map_of_mem (f := fun x => (x.1, x.2.1)) hs)
    exact ⟨hm.1, hm.2.2.2.2.1⟩
  have hc_pos : 0 < c_slit := by linarith [hc_slit.1]
  have hc_lt : c_slit < 3 / 4 := by linarith [hc_slit.2]

  
  have hPosSupport : ∀ w ∈ K₁.carrier, Ψ_K (K₁.geomMap w) = c_slit →
      ∃ u ∈ Finset.univ \ V_S₁, 0 < w u := by
    intro w hw hΨ_w
    rcases hw with ⟨t_w, ht_w, hw_sc⟩
    have hw_car : w ∈ K₁.carrier := ⟨t_w, ht_w, hw_sc⟩
    have hyW : K₁.geomMap w ∈ W_core := by
      rw [← hImg_K1]
      exact Set.mem_image_of_mem _ hw_car
    by_contra hNo
    have hw_zero : ∀ u ∈ Finset.univ \ V_S₁, w u = 0 := by
      intro u hu
      have hnlt : ¬ (0 < w u) := fun hpos => hNo ⟨u, hu, hpos⟩
      exact le_antisymm (not_lt.mp hnlt) (hw_sc.1 u)
    have hf2_zero : f₂_fn (K₁.geomMap w) = 0 := by
      rw [hf2_bary w hw_car]
      exact Finset.sum_eq_zero hw_zero
    have hπ_eq : π₀ (K₁.geomMap w) = K₁.geomMap w := by
      rw [hπ_bary w hw_car (by linarith)]
      congr 1
      funext u
      by_cases hu : u ∈ V_S₁
      · simp [hu, hf2_zero]
      · simp only [hu, ↓reduceIte]
        exact (hw_zero u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)).symm
    have hInF : K₁.geomMap w ∈ F_core := by
      rw [← hπ_eq]
      exact hMaps_π ⟨hyW, le_of_eq hΨ_w⟩
    have hΨ_zero : Ψ_K (K₁.geomMap w) = 0 := (hZero_Ψ (K₁.geomMap w) hyW).mpr hInF
    linarith

  
  have hInnerCross : ∀ a b c : R3, inner ℝ (crossR3 a b) c = det3Vec a b c := by
    intro a b c
    simp only [PiLp.inner_apply, Fin.sum_univ_three, crossR3, BraidClosure.mkR3, det3Vec,
      Fin.val_zero, Fin.val_one, Fin.val_two, RCLike.inner_apply, conj_trivial]
    norm_num
    ring

  have hPolyConv : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    simp only [polyCellSet, Set.mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hPolyClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by
        ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p tl ih =>
      have hEq : polyCellSet (p :: tl) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet tl := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hUnionPolyClosed : ∀ L : List PolyCell3,
      IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hEq]; exact isClosed_empty
    | cons hd tl ih =>
      have hEq : {x : R3 | ∃ H ∈ hd :: tl, x ∈ polyCellSet H} =
          polyCellSet hd ∪ {x : R3 | ∃ H ∈ tl, x ∈ polyCellSet H} := by
        ext x; simp [Set.mem_union]
      rw [hEq]; exact (hPolyClosed hd).union ih

  
  have hCramerVec : ∀ (e₁ e₂ e₃ d : R3),
      (det3Vec e₂ e₃ d) • e₁ + (det3Vec e₃ e₁ d) • e₂ + (det3Vec e₁ e₂ d) • e₃ =
        (det3Vec e₁ e₂ e₃) • d := by
    intro e₁ e₂ e₃ d
    ext i
    fin_cases i <;> simp [det3Vec] <;> ring

  have hTetRecon : ∀ (T : Tet3), 0 < tetDet T → ∀ x : R3,
      tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
        tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 = x := by
    intro T hDet x
    have hDet_ne : tetDet T ≠ 0 := ne_of_gt hDet
    have hLin :
        inner ℝ (tetNormal1 T) (x - T.1) • (T.2.1 - T.1) +
        inner ℝ (tetNormal2 T) (x - T.1) • (T.2.2.1 - T.1) +
        inner ℝ (tetNormal3 T) (x - T.1) • (T.2.2.2 - T.1) =
        tetDet T • (x - T.1) := by
      simp only [tetNormal1, tetNormal2, tetNormal3, tetDet, hInnerCross]
      exact hCramerVec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) (x - T.1)
    have hDiv :
        tetBary1 T x • (T.2.1 - T.1) +
        tetBary2 T x • (T.2.2.1 - T.1) +
        tetBary3 T x • (T.2.2.2 - T.1) = x - T.1 := by
      simp only [tetBary1, tetBary2, tetBary3, div_eq_inv_mul, mul_smul, ← smul_add]
      rw [hLin, smul_smul, inv_mul_cancel₀ hDet_ne, one_smul]
    calc tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
          tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2
        = T.1 + (tetBary1 T x • (T.2.1 - T.1) +
            tetBary2 T x • (T.2.2.1 - T.1) +
            tetBary3 T x • (T.2.2.2 - T.1)) := by
          simp only [tetBary0, sub_smul, one_smul, smul_sub]
          abel
      _ = T.1 + (x - T.1) := by rw [hDiv]
      _ = x := add_sub_cancel T.1 x

  have hCramer : ∀ t₁ ∈ K₁.tets,
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      polyCellSet (tetCell T) = K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) := by
    intro t₁ ht₁
    dsimp only
    let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
    have hDet : 0 < tetDet T := hTet_det t₁ ht₁
    ext x
    constructor
    · intro hx
      simp only [polyCellSet, tetCell, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq] at hx
      rcases hx with ⟨h1, h2, h3, h0⟩
      rw [inner_neg_left, inner_neg_left, neg_le_neg_iff, ← sub_nonneg, ← inner_sub_right] at h1 h2 h3
      have h0' : inner ℝ (tetNormal0 T) (x - T.1) ≤ tetDet T := by
        rw [inner_sub_right]; linarith
      have hb1 : 0 ≤ tetBary1 T x := div_nonneg h1 (le_of_lt hDet)
      have hb2 : 0 ≤ tetBary2 T x := div_nonneg h2 (le_of_lt hDet)
      have hb3 : 0 ≤ tetBary3 T x := div_nonneg h3 (le_of_lt hDet)
      have hb_sum : tetBary1 T x + tetBary2 T x + tetBary3 T x ≤ 1 := by
        have hEqN : tetBary1 T x + tetBary2 T x + tetBary3 T x =
            inner ℝ (tetNormal0 T) (x - T.1) / tetDet T := by
          simp only [tetBary1, tetBary2, tetBary3, tetNormal0, inner_add_left]
          ring
        rw [hEqN]
        exact (div_le_one hDet).mpr h0'
      have hb0 : 0 ≤ tetBary0 T x := by
        dsimp only [tetBary0]; linarith
      let w : Fin K₁.n → ℝ := fun u =>
        (if u = t₁.1 then tetBary0 T x else 0) +
        (if u = t₁.2.1 then tetBary1 T x else 0) +
        (if u = t₁.2.2.1 then tetBary2 T x else 0) +
        (if u = t₁.2.2.2 then tetBary3 T x else 0)
      refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro u
        dsimp only [w]
        have p0 : 0 ≤ if u = t₁.1 then tetBary0 T x else 0 := by split_ifs <;> linarith
        have p1 : 0 ≤ if u = t₁.2.1 then tetBary1 T x else 0 := by split_ifs <;> linarith
        have p2 : 0 ≤ if u = t₁.2.2.1 then tetBary2 T x else 0 := by split_ifs <;> linarith
        have p3 : 0 ≤ if u = t₁.2.2.2 then tetBary3 T x else 0 := by split_ifs <;> linarith
        linarith
      · dsimp only [w]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        dsimp only [tetBary0]
        ring
      · intro u hu
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        rcases hu with ⟨hne0, hne1, hne2, hne3⟩
        simp [w, hne0, hne1, hne2, hne3]
      · simp only [CombMan3.geomMap, w, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact hTetRecon T hDet x
    · rintro ⟨w, ⟨hw0, hw1, hws⟩, rfl⟩
      have hVertMem : ∀ y : R3,
          (y = T.1 ∨ y = T.2.1 ∨ y = T.2.2.1 ∨ y = T.2.2.2) →
          y ∈ polyCellSet (tetCell T) := by
        intro y hy
        simp only [polyCellSet, tetCell, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq, inner_neg_left, neg_le_neg_iff]
        have hSub : ∀ n : R3, inner ℝ n T.1 ≤ inner ℝ n y ↔ 0 ≤ inner ℝ n (y - T.1) := by
          intro n; rw [inner_sub_right]; constructor <;> intro h <;> linarith
        have hSub0 : inner ℝ (tetNormal0 T) y ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T ↔
            inner ℝ (tetNormal0 T) (y - T.1) ≤ tetDet T := by
          rw [inner_sub_right]; constructor <;> intro h <;> linarith
        rw [hSub, hSub, hSub, hSub0]
        simp only [tetNormal0, inner_add_left, tetNormal1, tetNormal2, tetNormal3, hInnerCross]
        rcases hy with rfl | rfl | rfl | rfl
        · simp only [sub_self, det3Vec]; norm_num; exact le_of_lt hDet
        · have d1 : det3Vec (T.2.2.1 - T.1) (T.2.2.2 - T.1) (T.2.1 - T.1) = tetDet T := by
            simp only [tetDet, det3Vec]; ring
          have d2 : det3Vec (T.2.2.2 - T.1) (T.2.1 - T.1) (T.2.1 - T.1) = 0 := by
            simp only [det3Vec]; ring
          have d3 : det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.1 - T.1) = 0 := by
            simp only [det3Vec]; ring
          rw [d1, d2, d3]; exact ⟨le_of_lt hDet, le_rfl, le_rfl, by linarith⟩
        · have d1 : det3Vec (T.2.2.1 - T.1) (T.2.2.2 - T.1) (T.2.2.1 - T.1) = 0 := by
            simp only [det3Vec]; ring
          have d2 : det3Vec (T.2.2.2 - T.1) (T.2.1 - T.1) (T.2.2.1 - T.1) = tetDet T := by
            simp only [tetDet, det3Vec]; ring
          have d3 : det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.1 - T.1) = 0 := by
            simp only [det3Vec]; ring
          rw [d1, d2, d3]; exact ⟨le_rfl, le_of_lt hDet, le_rfl, by linarith⟩
        · have d1 : det3Vec (T.2.2.1 - T.1) (T.2.2.2 - T.1) (T.2.2.2 - T.1) = 0 := by
            simp only [det3Vec]; ring
          have d2 : det3Vec (T.2.2.2 - T.1) (T.2.1 - T.1) (T.2.2.2 - T.1) = 0 := by
            simp only [det3Vec]; ring
          have d3 : det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) = tetDet T := rfl
          rw [d1, d2, d3]; exact ⟨le_rfl, le_rfl, le_of_lt hDet, by linarith⟩
      have hSumW : ∑ u ∈ tetFinset t₁, w u = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ (tetFinset t₁))
          (fun u _ hu => hws u hu), hw1]
      have hGeomEq : K₁.geomMap w = ∑ u ∈ tetFinset t₁, w u • K₁.pos u := by
        symm
        exact Finset.sum_subset (Finset.subset_univ (tetFinset t₁))
          (fun u _ hu => by rw [hws u hu, zero_smul])
      rw [hGeomEq]
      refine (hPolyConv (tetCell T)).sum_mem (fun u _ => hw0 u) hSumW ?_
      intro u hu
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hVertMem _ (Or.inl rfl)
      · exact hVertMem _ (Or.inr (Or.inl rfl))
      · exact hVertMem _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact hVertMem _ (Or.inr (Or.inr (Or.inr rfl)))

  
  have hCompSimp : ∀ s : Finset (Fin K₁.n), IsCompact (simplexCarrier K₁.n s) := by
    intro s
    let B_pi : Set (Fin K₁.n → ℝ) := Set.univ.pi (fun _ : Fin K₁.n => Set.Icc (0 : ℝ) 1)
    have hCompB : IsCompact B_pi := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed : IsClosed (simplexCarrier K₁.n s) := by
      have hEq : simplexCarrier K₁.n s =
          (⋂ i : Fin K₁.n, {w : Fin K₁.n → ℝ | 0 ≤ w i}) ∩
          {w : Fin K₁.n → ℝ | (∑ i : Fin K₁.n, w i) = 1} ∩
          (⋂ (i : Fin K₁.n) (_ : i ∉ s), {w : Fin K₁.n → ℝ | w i = 0}) := by
        ext w
        simp [simplexCarrier, and_assoc]
      rw [hEq]
      exact ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter
        (isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const)
    refine hCompB.of_isClosed_subset hClosed ?_
    intro w hw i _
    exact ⟨hw.1 i, hw.2.1 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩

  have hCompCar : IsCompact K₁.carrier := by
    suffices hList : ∀ L : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        IsCompact {w : Fin K₁.n → ℝ | ∃ t ∈ L, w ∈ simplexCarrier K₁.n (tetFinset t)} from
      hList K₁.tets
    intro L
    induction L with
    | nil =>
      have hEq : {w : Fin K₁.n → ℝ |
          ∃ t ∈ ([] : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)),
            w ∈ simplexCarrier K₁.n (tetFinset t)} = ∅ := by
        ext w; simp
      rw [hEq]; exact isCompact_empty
    | cons hd tl ih =>
      have hEq : {w : Fin K₁.n → ℝ | ∃ t ∈ hd :: tl, w ∈ simplexCarrier K₁.n (tetFinset t)} =
          simplexCarrier K₁.n (tetFinset hd) ∪
          {w : Fin K₁.n → ℝ | ∃ t ∈ tl, w ∈ simplexCarrier K₁.n (tetFinset t)} := by
        ext w; simp [Set.mem_union]
      rw [hEq]; exact (hCompSimp (tetFinset hd)).union ih

  have hContGeom : Continuous K₁.geomMap :=
    continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).smul continuous_const)

  have hBijGeom : Set.BijOn K₁.geomMap K₁.carrier W_core :=
    ⟨fun w hw => hImg_K1 ▸ Set.mem_image_of_mem _ hw,
     hInj_K1,
     fun y hy => by rwa [← hImg_K1] at hy⟩

  have hInvEx : ∃ g_inv : R3 → (Fin K₁.n → ℝ),
      ContinuousOn g_inv W_core ∧
      Set.MapsTo g_inv W_core K₁.carrier ∧
      (∀ y ∈ W_core, K₁.geomMap (g_inv y) = y) ∧
      (∀ w ∈ K₁.carrier, g_inv (K₁.geomMap w) = w) := by
    have : CompactSpace ↥K₁.carrier := isCompact_iff_compactSpace.mp hCompCar
    let e : ↥K₁.carrier ≃ ↥W_core := Set.BijOn.equiv K₁.geomMap hBijGeom
    have hContE : Continuous e :=
      Continuous.subtype_mk (hContGeom.comp continuous_subtype_val) (fun x => hBijGeom.mapsTo x.2)
    let gHomeo : ↥K₁.carrier ≃ₜ ↥W_core := hContE.homeoOfEquivCompactToT2
    let g_inv : R3 → (Fin K₁.n → ℝ) := fun y =>
      @dite _ (y ∈ W_core) (Classical.propDecidable _)
        (fun hy => (gHomeo.symm ⟨y, hy⟩).1) (fun _ => 0)
    refine ⟨g_inv, ?_, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEqDom : W_core.domRestrict g_inv = fun z : ↥W_core => (gHomeo.symm z).1 := by
        funext ⟨y, hy⟩
        simp [Set.domRestrict, g_inv, hy]
      rw [hEqDom]
      exact continuous_subtype_val.comp gHomeo.continuous_symm
    · intro y hy
      simp only [g_inv, hy, ↓reduceDIte]
      exact (gHomeo.symm ⟨y, hy⟩).2
    · intro y hy
      simp only [g_inv, hy, ↓reduceDIte]
      change (gHomeo (gHomeo.symm ⟨y, hy⟩)).1 = y
      rw [gHomeo.apply_symm_apply]
    · intro w hw
      have hy : K₁.geomMap w ∈ W_core := hBijGeom.mapsTo hw
      simp only [g_inv, hy, ↓reduceDIte]
      have hSubEq : (⟨K₁.geomMap w, hy⟩ : ↥W_core) = gHomeo ⟨w, hw⟩ := Subtype.ext rfl
      rw [hSubEq, gHomeo.symm_apply_apply]

  obtain ⟨g_inv, hCont_ginv, hMaps_ginv, hLeft_ginv, hRight_ginv⟩ := hInvEx

  
  have hSimpBary : ∀ (s A : Finset (Fin K₁.n)), s.Nonempty → s ⊆ A →
      simpBarycenter K₁.n s ∈ simplexCarrier K₁.n A ∧
      ∀ u : Fin K₁.n, 0 ≤ simpBarycenter K₁.n s u ∧ simpBarycenter K₁.n s u ≤ 1 := by
    intro s A hs hSubA
    have hCardPos : 0 < s.card := hs.card_pos
    have hCardRPos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hCardPos
    have hCardGe1 : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hCardPos
    have hDivNn : 0 ≤ (1 : ℝ) / (s.card : ℝ) := div_nonneg zero_le_one (le_of_lt hCardRPos)
    have hDivLe1 : (1 : ℝ) / (s.card : ℝ) ≤ 1 := (div_le_one hCardRPos).mpr hCardGe1
    have hBnds : ∀ u : Fin K₁.n, 0 ≤ simpBarycenter K₁.n s u ∧ simpBarycenter K₁.n s u ≤ 1 := by
      intro u
      simp only [simpBarycenter]
      split_ifs
      · exact ⟨hDivNn, hDivLe1⟩
      · exact ⟨le_rfl, zero_le_one⟩
    refine ⟨⟨fun u => (hBnds u).1, ?_, ?_⟩, hBnds⟩
    · simp only [simpBarycenter]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_one_div_cancel (ne_of_gt hCardRPos)]
    · intro u huA
      have huS : u ∉ s := fun hus => huA (hSubA hus)
      simp [simpBarycenter, huS]

  
  have hCarLevel : ∀ y ∈ annSurfCarrier S_raw,
      y ∈ W_core ∧ Ψ_K y = c_slit ∧ Φ_bic y = sgn * c_slit := by
    intro y hy
    rw [hCarrier] at hy
    rcases hy with ⟨hyW, hy34, hyBic⟩
    have hAbs := hAbs_bic y hyW hy34
    rw [hyBic] at hAbs
    have hSgnAbs : |sgn * c_slit| = c_slit := by
      rcases hSgn with rfl | rfl
      · rw [one_mul, abs_of_pos hc_pos]
      · rw [neg_one_mul, abs_neg, abs_of_pos hc_pos]
    rw [hSgnAbs] at hAbs
    exact ⟨hyW, hAbs.symm, hyBic⟩

  
  have hPsiRayGrowth : ∀ (d_q : R3) (cells₀ : List PolyCell3) (y₀ : R3) (η : ℝ),
      0 ≤ η →
      (∀ H ∈ cells₀, polyCellSet H ⊆ W_core) →
      (∀ H ∈ cells₀, (∃ z ∈ polyCellSet H, Ψ_K z < 1) →
        ∃ (w_H : R3) (d_H : ℝ),
          (∀ z ∈ polyCellSet H, Ψ_K z = inner ℝ w_H z + d_H) ∧
          (3 / 10 : ℝ) ≤ inner ℝ w_H d_q) →
      (∀ s ∈ Set.Icc (0 : ℝ) η,
        (∃ H ∈ cells₀, y₀ + s • d_q ∈ polyCellSet H) ∧ Ψ_K (y₀ + s • d_q) < 1) →
      Ψ_K y₀ + (1 / 4 : ℝ) * η ≤ Ψ_K (y₀ + η • d_q) := by
    intro d_q cells₀ y₀ η hη_nn hCellsW hCellsGrad hSeg
    let γ : ℝ → R3 := fun s => y₀ + s • d_q
    have hCont_γ : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hMaps_γ : Set.MapsTo γ (Set.Icc (0 : ℝ) η) W_core := by
      intro s hs
      rcases (hSeg s hs).1 with ⟨H, hH, hyH⟩
      exact hCellsW H hH hyH
    let g : ℝ → ℝ := fun s => Ψ_K (γ s) - (1 / 4 : ℝ) * s
    have hCont_g : ContinuousOn g (Set.Icc (0 : ℝ) η) :=
      (hCont_Ψ.comp hCont_γ.continuousOn hMaps_γ).sub
        (continuous_const.mul continuous_id).continuousOn
    obtain ⟨s_star, hs_star, hMax⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hη_nn) hCont_g
    have hs_eq : s_star = η := by
      by_contra hne
      have hs_lt : s_star < η := lt_of_le_of_ne hs_star.2 hne
      let y_star : R3 := γ s_star
      let C_out : List PolyCell3 :=
        cells₀.filter (fun H => @decide (y_star ∉ polyCellSet H) (Classical.propDecidable _))
      let U_out : Set R3 := {x : R3 | ∃ H ∈ C_out, x ∈ polyCellSet H}
      have hClosed_Uout : IsClosed U_out := hUnionPolyClosed C_out
      have hy_nout : y_star ∉ U_out := by
        rintro ⟨H, hHC, hyH⟩
        have hfilt := List.mem_filter.mp hHC
        have hnot : y_star ∉ polyCellSet H :=
          (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hfilt.2
        exact hnot hyH
      have hOpen_pre : IsOpen (γ ⁻¹' U_outᶜ) := hClosed_Uout.isOpen_compl.preimage hCont_γ
      obtain ⟨ε₁, hε₁_pos, hBall_pre⟩ := Metric.isOpen_iff.mp hOpen_pre s_star hy_nout
      let δ : ℝ := min ((η - s_star) / 2) (ε₁ / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ_le1 : δ ≤ (η - s_star) / 2 := min_le_left _ _
      have hδ_le2 : δ ≤ ε₁ / 2 := min_le_right _ _
      let s' : ℝ := s_star + δ
      have hs'_mem : s' ∈ Set.Icc (0 : ℝ) η := ⟨by linarith [hs_star.1], by linarith⟩
      have hs'_ball : s' ∈ Metric.ball s_star ε₁ := by
        rw [Metric.mem_ball, Real.dist_eq]
        have hdiff : s' - s_star = δ := by dsimp only [s']; ring
        rw [hdiff, abs_of_pos hδ_pos]
        linarith
      have hy'_nout : γ s' ∉ U_out := hBall_pre hs'_ball
      obtain ⟨H_star, hH_in, hy'_H⟩ := (hSeg s' hs'_mem).1
      have hy_star_H : y_star ∈ polyCellSet H_star := by
        by_contra hnot
        have hInCout : H_star ∈ C_out :=
          List.mem_filter.mpr ⟨hH_in, (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hnot⟩
        exact hy'_nout ⟨H_star, hInCout, hy'_H⟩
      obtain ⟨w_H, d_H, hAff_H, hSlope_H⟩ :=
        hCellsGrad H_star hH_in ⟨y_star, hy_star_H, (hSeg s_star hs_star).2⟩
      have hγ_s' : γ s' = y_star + δ • d_q := by
        dsimp only [γ, y_star, s']
        rw [add_smul, add_assoc]
      have hg_star : g s_star = inner ℝ w_H y_star + d_H - (1 / 4 : ℝ) * s_star := by
        dsimp only [g]; rw [hAff_H y_star hy_star_H]
      have hg_s' : g s' = inner ℝ w_H y_star + δ * inner ℝ w_H d_q + d_H - (1 / 4 : ℝ) * s' := by
        dsimp only [g]
        rw [hAff_H (γ s') hy'_H, hγ_s', inner_add_right, inner_smul_right]
      have hle_max : g s' ≤ g s_star := isMaxOn_iff.mp hMax s' hs'_mem
      dsimp only [s'] at hg_s'
      nlinarith
    have h0_le : g 0 ≤ g η := hs_eq ▸ isMaxOn_iff.mp hMax 0 ⟨le_rfl, hη_nn⟩
    dsimp only [g, γ] at h0_le
    rw [zero_smul, add_zero] at h0_le
    linarith

  
  intro q hq_car
  obtain ⟨hqW, hΨ_q, hBic_q⟩ := hCarLevel q hq_car

  
  let w_q : Fin K₁.n → ℝ := g_inv q
  have hw_q_car : w_q ∈ K₁.carrier := hMaps_ginv hqW
  have hw_q_geom : K₁.geomMap w_q = q := hLeft_ginv q hqW
  obtain ⟨t_q, ht_q, hw_q⟩ := hw_q_car
  let F_q : Finset (Fin K₁.n) :=
    @Finset.filter _ (fun u : Fin K₁.n => 0 < w_q u) (Classical.decPred _) Finset.univ
  let F_0 : Finset (Fin K₁.n) := F_q ∩ V_S₁
  let F_1 : Finset (Fin K₁.n) := F_q \ V_S₁

  have hw_q_zero_of_nmem : ∀ u : Fin K₁.n, u ∉ F_q → w_q u = 0 := by
    intro u hu
    have hnlt : ¬ (0 < w_q u) := by
      intro hpos
      exact hu ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ u, hpos⟩)
    exact le_antisymm (not_lt.mp hnlt) (hw_q.1 u)

  have hF0_ne : F_0.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hf2_one : f₂_fn q = 1 := by
      rw [← hw_q_geom, hf2_bary w_q ⟨t_q, ht_q, hw_q⟩]
      rw [Finset.sum_subset (Finset.subset_univ (Finset.univ \ V_S₁)), hw_q.2.1]
      intro u _ hu_nmem
      have hu_VS1 : u ∈ V_S₁ := by
        by_contra hu_n
        exact hu_nmem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_n⟩)
      have hu_nFq : u ∉ F_q := by
        intro hu_Fq
        have hu_F0 : u ∈ F_0 := Finset.mem_inter.mpr ⟨hu_Fq, hu_VS1⟩
        rw [hEmpty] at hu_F0
        exact Finset.notMem_empty u hu_F0
      exact hw_q_zero_of_nmem u hu_nFq
    have hf2_le : f₂_fn q ≤ Ψ_K q := (hBounds_Ψ q hqW).2.1
    linarith

  obtain ⟨u₁, hu₁_sdiff, hu₁_pos⟩ :=
    hPosSupport w_q ⟨t_q, ht_q, hw_q⟩ (by rw [hw_q_geom, hΨ_q])
  have hu₁_nVS1 : u₁ ∉ V_S₁ := (Finset.mem_sdiff.mp hu₁_sdiff).2
  have hu₁_Fq : u₁ ∈ F_q :=
    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ u₁, hu₁_pos⟩
  have hu₁_F1 : u₁ ∈ F_1 := Finset.mem_sdiff.mpr ⟨hu₁_Fq, hu₁_nVS1⟩
  have hF1_ne : F_1.Nonempty := ⟨u₁, hu₁_F1⟩
  have hFq_ne : F_q.Nonempty := ⟨u₁, hu₁_Fq⟩

  have hσ_u1 : σ₁ u₁ = sgn := by
    have hu₁_tq : u₁ ∈ tetFinset t_q := by
      by_contra hnot
      have hz := hw_q.2.2 u₁ hnot
      linarith
    have hEqBic : Φ_bic (K₁.geomMap w_q) = σ₁ u₁ * Ψ_K (K₁.geomMap w_q) :=
      hBic_tet t_q ht_q w_q hw_q (by rw [hw_q_geom, hΨ_q]; linarith)
        u₁ (Finset.mem_sdiff.mpr ⟨hu₁_tq, hu₁_nVS1⟩) hu₁_pos
    rw [hw_q_geom, hBic_q, hΨ_q] at hEqBic
    exact mul_right_cancel₀ (ne_of_gt hc_pos) hEqBic.symm

  let b₀ : Fin K₁.n → ℝ := simpBarycenter K₁.n F_0
  let b₁ : Fin K₁.n → ℝ := simpBarycenter K₁.n F_1
  let δ_q : Fin K₁.n → ℝ := fun u => b₁ u - b₀ u
  let d_q : R3 := K₁.geomMap b₁ - K₁.geomMap b₀

  have hb₀_props := hSimpBary F_0 F_0 hF0_ne Finset.Subset.rfl
  have hb₁_props := hSimpBary F_1 F_1 hF1_ne Finset.Subset.rfl

  have hδ_sum : ∑ u : Fin K₁.n, δ_q u = 0 := by
    dsimp only [δ_q]
    rw [Finset.sum_sub_distrib, hb₁_props.1.2.1, hb₀_props.1.2.1, sub_self]

  have hδ_zero_out : ∀ u : Fin K₁.n, u ∉ F_q → δ_q u = 0 := by
    intro u hu
    have hu0 : u ∉ F_0 := fun h => hu (Finset.inter_subset_left h)
    have hu1 : u ∉ F_1 := fun h => hu (Finset.sdiff_subset h)
    dsimp only [δ_q, b₀, b₁]
    rw [hb₁_props.1.2.2 u hu1, hb₀_props.1.2.2 u hu0, sub_self]

  have hδ_abs : ∀ u : Fin K₁.n, |δ_q u| ≤ 1 := by
    intro u
    have h0 := hb₀_props.2 u
    have h1 := hb₁_props.2 u
    dsimp only [δ_q]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hGeomShift : ∀ (w : Fin K₁.n → ℝ) (c : ℝ),
      K₁.geomMap (fun u => w u + c * δ_q u) = K₁.geomMap w + c • d_q := by
    intro w c
    calc K₁.geomMap (fun u => w u + c * δ_q u)
        = ∑ u : Fin K₁.n, (w u + c * (b₁ u - b₀ u)) • K₁.pos u := rfl
      _ = ∑ u : Fin K₁.n, (w u • K₁.pos u + c • (b₁ u • K₁.pos u - b₀ u • K₁.pos u)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [add_smul, mul_smul, sub_smul]
      _ = (∑ u : Fin K₁.n, w u • K₁.pos u) +
            c • ((∑ u : Fin K₁.n, b₁ u • K₁.pos u) - (∑ u : Fin K₁.n, b₀ u • K₁.pos u)) := by
          rw [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib]
      _ = K₁.geomMap w + c • d_q := rfl

  have hSuppTet : ∀ t₁ ∈ K₁.tets,
      q ∈ polyCellSet (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) →
      F_q ⊆ tetFinset t₁ := by
    intro t₁ ht₁ hq_tet u hu_Fq
    rw [hCramer t₁ ht₁] at hq_tet
    rcases hq_tet with ⟨w', hw', hgw'⟩
    have hw'_car : w' ∈ K₁.carrier := ⟨t₁, ht₁, hw'⟩
    have hw_eq : w_q = w' := by
      dsimp only [w_q]
      rw [← hgw', hRight_ginv w' hw'_car]
    have hu_pos : 0 < w' u := by
      rw [← hw_eq]
      exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu_Fq).2
    by_contra hnot
    have hz := hw'.2.2 u hnot
    linarith

  have hJoinVec : ∀ t₁ ∈ K₁.tets, F_q ⊆ tetFinset t₁ →
      ∃ q₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁),
      ∃ q₁ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ V_S₁),
        d_q = q₁ - q₀ := by
    intro t₁ ht₁ hSub
    have hSub0 : F_0 ⊆ tetFinset t₁ ∩ V_S₁ :=
      Finset.inter_subset_inter hSub Finset.Subset.rfl
    have hSub1 : F_1 ⊆ tetFinset t₁ \ V_S₁ :=
      Finset.sdiff_subset_sdiff hSub Finset.Subset.rfl
    exact ⟨K₁.geomMap b₀, Set.mem_image_of_mem _ (hSimpBary F_0 _ hF0_ne hSub0).1,
      K₁.geomMap b₁, Set.mem_image_of_mem _ (hSimpBary F_1 _ hF1_ne hSub1).1, rfl⟩

  let μ_q : ℝ := F_q.inf' hFq_ne w_q
  have hμ_pos : 0 < μ_q :=
    (Finset.lt_inf'_iff hFq_ne).mpr
      (fun u hu => ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu).2)
  have hμ_le : ∀ u ∈ F_q, μ_q ≤ w_q u := fun u hu => Finset.inf'_le w_q hu

  obtain ⟨δ_w, hδw_pos, hδw_ball⟩ :=
    Metric.continuousOn_iff.mp hCont_ginv q hqW (μ_q / 2) (half_pos hμ_pos)

  have hBallShift : ∀ y ∈ W_core ∩ Metric.ball q δ_w,
      (Ψ_K y = c_slit → Φ_bic y = sgn * c_slit) ∧
      ∃ t₁ ∈ K₁.tets, F_q ⊆ tetFinset t₁ ∧
        ∀ c : ℝ, |c| ≤ μ_q / 2 →
          y + c • d_q ∈ polyCellSet
            (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) := by
    rintro y ⟨hyW, hy_ball⟩
    let w_y : Fin K₁.n → ℝ := g_inv y
    have hwy_car : w_y ∈ K₁.carrier := hMaps_ginv hyW
    have hwy_geom : K₁.geomMap w_y = y := hLeft_ginv y hyW
    obtain ⟨t₁, ht₁, hw_y⟩ := hwy_car
    have hdist_pi : dist w_y w_q < μ_q / 2 := hδw_ball y hyW (Metric.mem_ball.mp hy_ball)
    have hwy_gt : ∀ u ∈ F_q, μ_q / 2 < w_y u := by
      intro u hu
      have hdu : dist (w_y u) (w_q u) < μ_q / 2 :=
        (dist_pi_lt_iff (half_pos hμ_pos)).mp hdist_pi u
      rw [Real.dist_eq] at hdu
      have hlo := (abs_lt.mp hdu).1
      have hge := hμ_le u hu
      linarith
    have hFq_sub : F_q ⊆ tetFinset t₁ := by
      intro u hu
      have hpos : 0 < w_y u := lt_trans (half_pos hμ_pos) (hwy_gt u hu)
      by_contra hnot
      have hz := hw_y.2.2 u hnot
      linarith
    refine ⟨?_, t₁, ht₁, hFq_sub, ?_⟩
    · intro hΨ_y
      have hu₁_t1 : u₁ ∈ tetFinset t₁ \ V_S₁ :=
        Finset.mem_sdiff.mpr ⟨hFq_sub hu₁_Fq, hu₁_nVS1⟩
      have hu₁_wy_pos : 0 < w_y u₁ := lt_trans (half_pos hμ_pos) (hwy_gt u₁ hu₁_Fq)
      have hEqBic : Φ_bic (K₁.geomMap w_y) = σ₁ u₁ * Ψ_K (K₁.geomMap w_y) :=
        hBic_tet t₁ ht₁ w_y hw_y (by rw [hwy_geom, hΨ_y]; linarith)
          u₁ hu₁_t1 hu₁_wy_pos
      rw [hwy_geom, hΨ_y, hσ_u1] at hEqBic
      exact hEqBic
    · intro c hc
      rw [hCramer t₁ ht₁]
      refine ⟨fun u => w_y u + c * δ_q u, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro u
        dsimp only
        by_cases hu : u ∈ F_q
        · have habs : |c * δ_q u| ≤ μ_q / 2 := by
            rw [abs_mul]
            calc |c| * |δ_q u| ≤ (μ_q / 2) * 1 :=
                  mul_le_mul hc (hδ_abs u) (abs_nonneg _) (le_of_lt (half_pos hμ_pos))
              _ = μ_q / 2 := mul_one _
          have hlo := (abs_le.mp habs).1
          have hgt := hwy_gt u hu
          linarith
        · rw [hδ_zero_out u hu, mul_zero, add_zero]
          exact hw_y.1 u
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw_y.2.1, hδ_sum, mul_zero, add_zero]
      · intro u hu_nt
        dsimp only
        have hu_nFq : u ∉ F_q := fun hu => hu_nt (hFq_sub hu)
        rw [hw_y.2.2 u hu_nt, hδ_zero_out u hu_nFq, mul_zero, add_zero]
      · rw [hGeomShift w_y c, hwy_geom]

  
  have hSubCellRay : ∀ y ∈ W_core ∩ Metric.ball q δ_w,
      ∃ cells_y : List PolyCell3,
        (∀ c : ℝ, |c| ≤ μ_q / 2 → ∃ H ∈ cells_y, y + c • d_q ∈ polyCellSet H) ∧
        (∀ H ∈ cells_y,
          polyCellSet H ⊆ W_core ∧
          ((∃ z ∈ polyCellSet H, Ψ_K z < 1) →
            ∃ (w_H : R3) (d_H : ℝ),
              (∀ z ∈ polyCellSet H, Ψ_K z = inner ℝ w_H z + d_H) ∧
              (3 / 10 : ℝ) ≤ inner ℝ w_H d_q)) := by
    intro y hy
    obtain ⟨t₁, ht₁, hFq_t₁, hRay_t₁⟩ := (hBallShift y hy).2
    refine ⟨cellsOfTet₁ t₁, ?_, ?_⟩
    · intro c hc
      have hInTet := hRay_t₁ c hc
      rw [(hTet_part t₁ ht₁).2.2] at hInTet
      exact hInTet
    · intro H hH
      have hH_core : H ∈ cells_core := by
        rw [hCells_eq]
        exact List.mem_flatMap.mpr ⟨t₁, ht₁, hH⟩
      refine ⟨?_, ?_⟩
      · intro z hz
        rw [hPart_W.2.2]
        exact ⟨H, hH_core, hz⟩
      · intro hz_lt
        obtain ⟨w_H, d_H, hAff_H⟩ := hCell_aff H hH_core
        obtain ⟨q₀, hq₀, q₁, hq₁, hd_eq⟩ := hJoinVec t₁ ht₁ hFq_t₁
        have hSlope := hTet_slope t₁ ht₁ H hH hz_lt w_H d_H hAff_H q₀ hq₀ q₁ hq₁
        rw [← hd_eq] at hSlope
        exact ⟨w_H, d_H, hAff_H, hSlope⟩

  
  obtain ⟨cells_q, hRay_q, hProps_q⟩ :=
    hSubCellRay q ⟨hqW, Metric.mem_ball_self hδw_pos⟩

  have hd_ne : d_q ≠ 0 := by
    intro hd0
    have h0_le : |(0 : ℝ)| ≤ μ_q / 2 := by rw [abs_zero]; exact le_of_lt (half_pos hμ_pos)
    obtain ⟨H₀, hH₀, hq_H₀⟩ := hRay_q 0 h0_le
    rw [zero_smul, add_zero] at hq_H₀
    obtain ⟨w₀, d₀, _, hSlope₀⟩ :=
      (hProps_q H₀ hH₀).2 ⟨q, hq_H₀, by linarith⟩
    rw [hd0, inner_zero_right] at hSlope₀
    linarith

  have hd_norm_pos : 0 < ‖d_q‖ := norm_pos_iff.mpr hd_ne

  obtain ⟨δ_Ψ, hδΨ_pos, hδΨ_ball⟩ :=
    Metric.continuousOn_iff.mp hCont_Ψ q hqW (3 / 4 - c_slit) (by linarith)

  have hΨ_lt34 : ∀ y ∈ W_core, dist y q < δ_Ψ → Ψ_K y < 3 / 4 := by
    intro y hyW hdist
    have hd := hδΨ_ball y hyW hdist
    rw [Real.dist_eq, hΨ_q] at hd
    linarith [(abs_lt.mp hd).2]

  let ε_q : ℝ := min (min δ_w δ_Ψ) ((1 / 8 : ℝ) * μ_q * ‖d_q‖)
  have hε_pos : 0 < ε_q :=
    lt_min (lt_min hδw_pos hδΨ_pos)
      (mul_pos (mul_pos (by norm_num) hμ_pos) hd_norm_pos)
  have hε_le_δw : ε_q ≤ δ_w := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le_δΨ : ε_q ≤ δ_Ψ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_le_step : ε_q ≤ (1 / 8 : ℝ) * μ_q * ‖d_q‖ := min_le_right _ _

  have hNoPosShift : ∀ y₁ ∈ W_core ∩ Metric.ball q ε_q,
      ∀ y₂ ∈ W_core ∩ Metric.ball q ε_q,
      Ψ_K y₁ = c_slit → Ψ_K y₂ = c_slit →
      ∀ lam : ℝ, 0 < lam → y₂ - y₁ = lam • d_q → False := by
    rintro y₁ ⟨hy₁W, hy₁B⟩ y₂ ⟨hy₂W, hy₂B⟩ hΨ₁ hΨ₂ lam hlam hdiff
    have hnorm_diff : ‖y₂ - y₁‖ = lam * ‖d_q‖ := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
    have hdist_lt : ‖y₂ - y₁‖ < 2 * ε_q := by
      rw [← dist_eq_norm]
      have hd1 : dist y₁ q < ε_q := Metric.mem_ball.mp hy₁B
      have hd2 : dist y₂ q < ε_q := Metric.mem_ball.mp hy₂B
      have htri : dist y₂ y₁ ≤ dist y₂ q + dist q y₁ := dist_triangle y₂ q y₁
      rw [dist_comm q y₁] at htri
      linarith
    have hlam_lt : lam ≤ μ_q / 2 := by
      have hbound : lam * ‖d_q‖ < (1 / 4 : ℝ) * μ_q * ‖d_q‖ := by linarith
      nlinarith
    have hy₁_δw : y₁ ∈ W_core ∩ Metric.ball q δ_w :=
      ⟨hy₁W, Metric.ball_subset_ball hε_le_δw hy₁B⟩
    obtain ⟨cells₁, hRay₁, hProps₁⟩ := hSubCellRay y₁ hy₁_δw
    have hSeg₁ : ∀ s ∈ Set.Icc (0 : ℝ) lam,
        (∃ H ∈ cells₁, y₁ + s • d_q ∈ polyCellSet H) ∧ Ψ_K (y₁ + s • d_q) < 1 := by
      intro s hs
      have hs_abs : |s| ≤ μ_q / 2 := by
        rw [abs_of_nonneg hs.1]
        exact le_trans hs.2 hlam_lt
      obtain ⟨H, hH, hyH⟩ := hRay₁ s hs_abs
      have hy_s_W : y₁ + s • d_q ∈ W_core := (hProps₁ H hH).1 hyH
      let t : ℝ := s / lam
      have ht0 : 0 ≤ t := div_nonneg hs.1 (le_of_lt hlam)
      have ht1 : t ≤ 1 := (div_le_one hlam).mpr hs.2
      have hConvPt : (1 - t) • y₁ + t • y₂ = y₁ + s • d_q := by
        calc (1 - t) • y₁ + t • y₂
            = y₁ + t • (y₂ - y₁) := by rw [sub_smul, one_smul, smul_sub]; abel
          _ = y₁ + (s / lam) • (lam • d_q) := by rw [hdiff]
          _ = y₁ + s • d_q := by rw [smul_smul, div_mul_cancel₀ s (ne_of_gt hlam)]
      have hy_s_ball : y₁ + s • d_q ∈ Metric.ball q ε_q := by
        rw [← hConvPt]
        exact (convex_ball q ε_q) hy₁B hy₂B (by linarith) ht0 (by ring)
      have hy_s_lt34 : Ψ_K (y₁ + s • d_q) < 3 / 4 :=
        hΨ_lt34 (y₁ + s • d_q) hy_s_W (lt_of_lt_of_le (Metric.mem_ball.mp hy_s_ball) hε_le_δΨ)
      exact ⟨⟨H, hH, hyH⟩, by linarith⟩
    have hGrow := hPsiRayGrowth d_q cells₁ y₁ lam (le_of_lt hlam)
      (fun H hH => (hProps₁ H hH).1) (fun H hH => (hProps₁ H hH).2) hSeg₁
    have hy₂_eq : y₁ + lam • d_q = y₂ := by rw [← hdiff, add_sub_cancel]
    rw [hy₂_eq, hΨ₁, hΨ₂] at hGrow
    linarith

  refine ⟨d_q, ε_q, hd_ne, hε_pos, ?_, ?_, ?_⟩
  · 
    rintro y₁ ⟨hy₁_car, hy₁_ball⟩ y₂ ⟨hy₂_car, hy₂_ball⟩ lam hdiff
    obtain ⟨hy₁W, hΨ₁, _⟩ := hCarLevel y₁ hy₁_car
    obtain ⟨hy₂W, hΨ₂, _⟩ := hCarLevel y₂ hy₂_car
    rcases lt_trichotomy lam 0 with hlt | rfl | hgt
    · exfalso
      have hdiff_neg : y₁ - y₂ = (-lam) • d_q := by
        rw [neg_smul, ← hdiff, neg_sub]
      exact hNoPosShift y₂ ⟨hy₂W, hy₂_ball⟩ y₁ ⟨hy₁W, hy₁_ball⟩ hΨ₂ hΨ₁ (-lam) (by linarith) hdiff_neg
    · rfl
    · exfalso
      exact hNoPosShift y₁ ⟨hy₁W, hy₁_ball⟩ y₂ ⟨hy₂W, hy₂_ball⟩ hΨ₁ hΨ₂ lam hgt hdiff
  · 
    intro s_b hs_b t ht hq_tri
    rcases List.mem_map.mp hs_b with ⟨s, hs, rfl⟩
    obtain ⟨ht₁_s, hH_s⟩ := hRaw_mem s hs
    obtain ⟨w_H, d_H, hAff_H, hSlice⟩ := hRaw.2.2.2 s hs
    have hq_star : q ∈ annSurfCarrier (pullbackStarTris s.2.2.1 s.2.2.2) := ⟨t, ht, hq_tri⟩
    rw [← hSlice.2.2.2.2.2.1] at hq_star
    have hq_H : q ∈ polyCellSet s.2.1 := hq_star.1
    have hq_tet : q ∈ polyCellSet
        (tetCell (K₁.pos s.1.1, K₁.pos s.1.2.1, K₁.pos s.1.2.2.1, K₁.pos s.1.2.2.2)) := by
      rw [(hTet_part s.1 ht₁_s).2.2]
      exact ⟨s.2.1, hH_s, hq_H⟩
    have hFq_s : F_q ⊆ tetFinset s.1 := hSuppTet s.1 ht₁_s hq_tet
    obtain ⟨q₀, hq₀, q₁, hq₁, hd_eq⟩ := hJoinVec s.1 ht₁_s hFq_s
    have hSlope_s : (3 / 10 : ℝ) ≤ inner ℝ w_H d_q := by
      rw [hd_eq]
      exact hTet_slope s.1 ht₁_s s.2.1 hH_s ⟨q, hq_H, by linarith⟩
        w_H d_H hAff_H q₀ hq₀ q₁ hq₁
    have ht1_eq : t.1 = s.2.2.1 := by
      simp only [pullbackStarTris, List.mem_map] at ht
      rcases ht with ⟨_, _, rfl⟩
      rfl
    have hw_pos_gt : c_slit - d_H < inner ℝ w_H (t.1 + d_q) := by
      rw [inner_add_right, ht1_eq, hSlice.2.2.2.1]
      linarith
    have hDetPos := hSlice.2.2.2.2.2.2.2.2.2.2.2.1 t ht (t.1 + d_q) hw_pos_gt
    rw [one_mul, add_sub_cancel_left] at hDetPos
    exact hDetPos
  · 
    intro _hq_int r_q hr_pos hr_lt hSub_cb
    let η : ℝ := min (μ_q / 2) (r_q / (2 * ‖d_q‖))
    have hη_pos : 0 < η :=
      lt_min (half_pos hμ_pos) (div_pos hr_pos (mul_pos zero_lt_two hd_norm_pos))
    have hη_le_μ : η ≤ μ_q / 2 := min_le_left _ _
    have hη_norm : η * ‖d_q‖ ≤ r_q / 2 := by
      have hle : η ≤ r_q / (2 * ‖d_q‖) := min_le_right _ _
      calc η * ‖d_q‖ ≤ (r_q / (2 * ‖d_q‖)) * ‖d_q‖ :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hd_norm_pos)
        _ = r_q / 2 := by field_simp [ne_of_gt hd_norm_pos]
    have hCenterRay : ∀ c : ℝ, |c| ≤ η →
        (∃ H ∈ cells_q, q + c • d_q ∈ polyCellSet H) ∧
        q + c • d_q ∈ W_core ∧
        Ψ_K (q + c • d_q) < 1 := by
      intro c hc
      obtain ⟨H, hH, hqc_H⟩ := hRay_q c (le_trans hc hη_le_μ)
      have hqc_W : q + c • d_q ∈ W_core := (hProps_q H hH).1 hqc_H
      have hdist_qc : dist (q + c • d_q) q < δ_Ψ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have h1 : |c| * ‖d_q‖ ≤ η * ‖d_q‖ :=
          mul_le_mul_of_nonneg_right hc (le_of_lt hd_norm_pos)
        linarith
      have hlt34 : Ψ_K (q + c • d_q) < 3 / 4 := hΨ_lt34 (q + c • d_q) hqc_W hdist_qc
      exact ⟨⟨H, hH, hqc_H⟩, hqc_W, by linarith⟩
    let q_lo : R3 := q - η • d_q
    let q_hi : R3 := q + η • d_q
    have hq_lo_eq : q_lo = q + (-η) • d_q := by
      dsimp only [q_lo]; rw [neg_smul, sub_eq_add_neg]
    have hq_lo_W : q_lo ∈ W_core := by
      rw [hq_lo_eq]; exact (hCenterRay (-η) (by rw [abs_neg, abs_of_pos hη_pos])).2.1
    have hq_hi_W : q_hi ∈ W_core :=
      (hCenterRay η (by rw [abs_of_pos hη_pos])).2.1
    have hLo_le : Ψ_K q_lo + (1 / 4 : ℝ) * η ≤ c_slit := by
      have hGrowLo := hPsiRayGrowth d_q cells_q q_lo η (le_of_lt hη_pos)
        (fun H hH => (hProps_q H hH).1) (fun H hH => (hProps_q H hH).2)
        (fun s hs => by
          have hShift : q_lo + s • d_q = q + (s - η) • d_q := by
            dsimp only [q_lo]; rw [sub_smul]; abel
          rw [hShift]
          have habs : |s - η| ≤ η := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
          exact ⟨(hCenterRay (s - η) habs).1, (hCenterRay (s - η) habs).2.2⟩)
      have hEnd : q_lo + η • d_q = q := sub_add_cancel q (η • d_q)
      rw [hEnd, hΨ_q] at hGrowLo
      exact hGrowLo
    have hHi_ge : c_slit + (1 / 4 : ℝ) * η ≤ Ψ_K q_hi := by
      have hGrowHi := hPsiRayGrowth d_q cells_q q η (le_of_lt hη_pos)
        (fun H hH => (hProps_q H hH).1) (fun H hH => (hProps_q H hH).2)
        (fun s hs => by
          have habs : |s| ≤ η := by rw [abs_of_nonneg hs.1]; exact hs.2
          exact ⟨(hCenterRay s habs).1, (hCenterRay s habs).2.2⟩)
      rwa [hΨ_q] at hGrowHi
    obtain ⟨δ_m, hδm_pos, hδm_ball⟩ :=
      Metric.continuousOn_iff.mp hCont_Ψ q_lo hq_lo_W ((1 / 8 : ℝ) * η) (by linarith)
    obtain ⟨δ_p, hδp_pos, hδp_ball⟩ :=
      Metric.continuousOn_iff.mp hCont_Ψ q_hi hq_hi_W ((1 / 8 : ℝ) * η) (by linarith)
    let δ_lift : ℝ := min (r_q / 2) (min δ_m δ_p)
    have hδ_lift_pos : 0 < δ_lift :=
      lt_min (half_pos hr_pos) (lt_min hδm_pos hδp_pos)
    refine ⟨δ_lift, hδ_lift_pos, ?_⟩
    intro z₀ hz₀
    have hz₀_rq : ‖z₀ - q‖ < r_q / 2 := lt_of_lt_of_le hz₀ (min_le_left _ _)
    have hz₀_δm : ‖z₀ - q‖ < δ_m :=
      lt_of_lt_of_le hz₀ (le_trans (min_le_right _ _) (min_le_left _ _))
    have hz₀_δp : ‖z₀ - q‖ < δ_p :=
      lt_of_lt_of_le hz₀ (le_trans (min_le_right _ _) (min_le_right _ _))
    have hInCB : ∀ s_t ∈ Set.Icc (-η) η, z₀ + s_t • d_q ∈ Metric.closedBall q r_q := by
      intro s_t hs_t
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hEqDiff : z₀ + s_t • d_q - q = (z₀ - q) + s_t • d_q := by abel
      rw [hEqDiff]
      have hs_abs : |s_t| ≤ η := abs_le.mpr ⟨hs_t.1, hs_t.2⟩
      have hsmul_le : ‖s_t • d_q‖ ≤ r_q / 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact le_trans (mul_le_mul_of_nonneg_right hs_abs (le_of_lt hd_norm_pos)) hη_norm
      calc ‖(z₀ - q) + s_t • d_q‖
          ≤ ‖z₀ - q‖ + ‖s_t • d_q‖ := norm_add_le _ _
        _ ≤ r_q / 2 + r_q / 2 := add_le_add (le_of_lt hz₀_rq) hsmul_le
        _ = r_q := add_halves r_q
    let γ_z : ℝ → R3 := fun s_t => z₀ + s_t • d_q
    have hCont_γz : Continuous γ_z :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hMaps_γz : Set.MapsTo γ_z (Set.Icc (-η) η) W_core :=
      fun s_t hs_t => hSub_cb (hInCB s_t hs_t)
    have hCont_fz : ContinuousOn (fun s_t => Ψ_K (γ_z s_t)) (Set.Icc (-η) η) :=
      hCont_Ψ.comp hCont_γz.continuousOn hMaps_γz
    have hLo_z : Ψ_K (γ_z (-η)) ≤ c_slit := by
      have hmW : γ_z (-η) ∈ W_core := hMaps_γz ⟨le_rfl, by linarith⟩
      have hdist_m : dist (γ_z (-η)) q_lo < δ_m := by
        rw [dist_eq_norm]
        have hEq : γ_z (-η) - q_lo = z₀ - q := by
          dsimp only [γ_z, q_lo]; rw [neg_smul]; abel
        rw [hEq]; exact hz₀_δm
      have hd := hδm_ball (γ_z (-η)) hmW hdist_m
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    have hHi_z : c_slit ≤ Ψ_K (γ_z η) := by
      have hpW : γ_z η ∈ W_core := hMaps_γz ⟨by linarith, le_rfl⟩
      have hdist_p : dist (γ_z η) q_hi < δ_p := by
        rw [dist_eq_norm]
        have hEq : γ_z η - q_hi = z₀ - q := by
          dsimp only [γ_z, q_hi]; abel
        rw [hEq]; exact hz₀_δp
      have hd := hδp_ball (γ_z η) hpW hdist_p
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    obtain ⟨s_t, hs_t, hΨ_st⟩ :=
      intermediate_value_Icc (by linarith : -η ≤ η) hCont_fz ⟨hLo_z, hHi_z⟩
    have hy_cb : z₀ + s_t • d_q ∈ Metric.closedBall q r_q := hInCB s_t hs_t
    have hy_W : z₀ + s_t • d_q ∈ W_core := hSub_cb hy_cb
    have hy_δw : z₀ + s_t • d_q ∈ Metric.ball q δ_w := by
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hy_cb) (lt_of_lt_of_le hr_lt hε_le_δw)
    have hBic_st : Φ_bic (z₀ + s_t • d_q) = sgn * c_slit :=
      (hBallShift (z₀ + s_t • d_q) ⟨hy_W, hy_δw⟩).1 hΨ_st
    refine ⟨s_t, ?_, hy_cb⟩
    rw [hCarrier]
    exact ⟨hy_W, by linarith, hBic_st⟩


theorem ortho_join_proj_nodup_dir_edges_and_rim_cancel : ∀ (W_core : Set R3) (stars_base : List (R3 × List R3)) (S_raw : List AnnTri3),
      S_raw = stars_base.flatMap (fun s => pullbackStarTris s.1 s.2) →
      (stars_base.map Prod.fst).Nodup →
      (∀ s ∈ stars_base,
        3 ≤ s.2.length ∧ s.2.Nodup ∧ (annDirEdges (pullbackStarTris s.1 s.2)).Nodup) →
      (∀ s₁ ∈ stars_base, ∀ s₂ ∈ stars_base, ∀ q ∈ s₂.2, s₁.1 ≠ q) →
      (∀ t₁ ∈ S_raw, ∀ t₂ ∈ S_raw,
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) →
      (∀ s₁ ∈ stars_base, ∀ j₁ : Fin s₁.2.length,
        let u₁ := s₁.2[j₁.val]'j₁.isLt
        let v₁ := s₁.2[(j₁.val + 1) % s₁.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
        ∀ t₂ ∈ S_raw, t₂.1 ≠ s₁.1 →
          (1 / 2 : ℝ) • (u₁ + v₁) ∈ annTriSet t₂ →
          ({t₂.2.1, t₂.2.2} : Set R3) = {u₁, v₁}) →
      HasLocalJoinRayData W_core (annSurfCarrier S_raw) stars_base →
      (annDirEdges S_raw).Nodup ∧
      (∀ s ∈ stars_base, ∀ j : Fin s.2.length,
        let u₁ := s.2[j.val]'j.isLt
        let v₁ := s.2[(j.val + 1) % s.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
        (1 / 2 : ℝ) • (u₁ + v₁) ∈ interior W_core →
        (v₁, u₁) ∈ annDirEdges S_raw) :=
by
  classical
  intro W_core stars_base S_raw hSraw hNodup_fst hStarProps hDisj hSimpInter hRimConf hJoin
  let S_car : Set R3 := annSurfCarrier S_raw
  have hInner : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring
  have hNormSq : ∀ u : R3, ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    intro u
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hMidInTri : ∀ (b u v : R3), (1 / 2 : ℝ) • (u + v) ∈ annTriSet (b, u, v) := by
    intro b u v
    rw [smul_add]
    exact (convex_convexHull ℝ ({b, u, v} : Set R3))
      (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))
      (by norm_num) (by norm_num) (by norm_num)
  have hAffineSub : ∀ (z₁ z₂ q₀ : R3) (a c : ℝ), a + c = 1 →
      (a • z₁ + c • z₂) - q₀ = a • (z₁ - q₀) + c • (z₂ - q₀) := by
    intro z₁ z₂ q₀ a c hac
    rw [smul_sub, smul_sub]
    calc (a • z₁ + c • z₂) - q₀
        = (a • z₁ + c • z₂) - (a + c) • q₀ := by rw [hac, one_smul]
      _ = (a • z₁ + c • z₂) - (a • q₀ + c • q₀) := by rw [add_smul]
      _ = (a • z₁ - a • q₀) + (c • z₂ - c • q₀) := by abel
  have hNodup_stars : stars_base.Nodup := List.Nodup.of_map Prod.fst hNodup_fst
  have hInj_fst : ∀ s₁ ∈ stars_base, ∀ s₂ ∈ stars_base, s₁.1 = s₂.1 → s₁ = s₂ := by
    have hAux : ∀ (L : List (R3 × List R3)), (L.map Prod.fst).Nodup →
        ∀ s₁ ∈ L, ∀ s₂ ∈ L, s₁.1 = s₂.1 → s₁ = s₂ := by
      intro L hnd
      induction L with
      | nil => intro s₁ hs₁; cases hs₁
      | cons a as ih =>
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
        rcases hnd with ⟨hnot, hnd_as⟩
        intro s₁ hs₁ s₂ hs₂ heq
        rcases List.mem_cons.mp hs₁ with rfl | hs₁' <;>
          rcases List.mem_cons.mp hs₂ with rfl | hs₂'
        · rfl
        · exfalso; exact hnot ⟨s₂, hs₂', heq.symm⟩
        · exfalso; exact hnot ⟨s₁, hs₁', heq⟩
        · exact ih hnd_as s₁ hs₁' s₂ hs₂' heq
    exact hAux stars_base hNodup_fst

  
  have hChart : ∀ q ∈ S_car,
      ∃ (L_q : R3 →ₗ[ℝ] (ℝ × ℝ)) (ε_q : ℝ),
        0 < ε_q ∧
        Set.InjOn (fun y => L_q (y - q)) (S_car ∩ Metric.ball q ε_q) ∧
        (∀ s ∈ stars_base, ∀ t ∈ pullbackStarTris s.1 s.2,
          q ∈ annTriSet t → 0 < det2D (L_q (t.2.1 - t.1)) (L_q (t.2.2 - t.1))) ∧
        (q ∈ interior W_core →
          ∀ r_q : ℝ, 0 < r_q → r_q < ε_q → Metric.closedBall q r_q ⊆ W_core →
            ∃ δ₀ : ℝ, 0 < δ₀ ∧
              ∀ u : ℝ × ℝ, ‖u‖ ≤ δ₀ →
                ∃ y ∈ S_car ∩ Metric.closedBall q r_q, L_q (y - q) = u) := by
    intro q hq
    obtain ⟨d_q, ε_q, hd_ne, hε_q, hRayInj, hDet3, hRayLift⟩ := hJoin q hq
    have hd_norm_pos : 0 < ‖d_q‖ := norm_pos_iff.mpr hd_ne
    have hd_sq_pos : 0 < ‖d_q‖ ^ 2 := sq_pos_of_pos hd_norm_pos
    let e₁ : R3 :=
      if d_q 0 ≠ 0 ∨ d_q 1 ≠ 0 then BraidClosure.mkR3 (-d_q 1) (d_q 0) 0
      else BraidClosure.mkR3 0 (-d_q 2) (d_q 1)
    let e₂ : R3 := crossR3 e₁ d_q
    have he1_props : 0 < ‖e₁‖ ^ 2 ∧ inner ℝ e₁ d_q = 0 := by
      by_cases h01 : d_q 0 ≠ 0 ∨ d_q 1 ≠ 0
      · have he1_eq : e₁ = BraidClosure.mkR3 (-d_q 1) (d_q 0) 0 := by
          dsimp only [e₁]; simp only [h01, ↓reduceIte]
        have hc0 : e₁ 0 = -d_q 1 := by rw [he1_eq]; rfl
        have hc1 : e₁ 1 = d_q 0 := by rw [he1_eq]; rfl
        have hc2 : e₁ 2 = 0 := by rw [he1_eq]; rfl
        refine ⟨?_, ?_⟩
        · rw [hNormSq, hc0, hc1, hc2]
          rcases h01 with h0 | h1
          · have hsq : 0 < d_q 0 ^ 2 := sq_pos_of_ne_zero h0
            nlinarith
          · have hsq : 0 < d_q 1 ^ 2 := sq_pos_of_ne_zero h1
            nlinarith
        · rw [hInner, hc0, hc1, hc2]; ring
      · have he1_eq : e₁ = BraidClosure.mkR3 0 (-d_q 2) (d_q 1) := by
          dsimp only [e₁]; simp only [h01, ↓reduceIte]
        rw [not_or, not_not, not_not] at h01
        rcases h01 with ⟨hd0, hd1⟩
        have hc0 : e₁ 0 = 0 := by rw [he1_eq]; rfl
        have hc1 : e₁ 1 = -d_q 2 := by rw [he1_eq]; rfl
        have hc2 : e₁ 2 = d_q 1 := by rw [he1_eq]; rfl
        have hd2_sq : 0 < d_q 2 ^ 2 := by
          have htmp := hd_sq_pos
          rw [hNormSq, hd0, hd1] at htmp
          linarith
        refine ⟨?_, ?_⟩
        · rw [hNormSq, hc0, hc1, hc2]; nlinarith
        · rw [hInner, hc0, hc1, hc2]; ring
    have he1_sq_pos : 0 < ‖e₁‖ ^ 2 := he1_props.1
    have he1_dq : inner ℝ e₁ d_q = 0 := he1_props.2
    have he2_0 : e₂ 0 = e₁ 1 * d_q 2 - e₁ 2 * d_q 1 := rfl
    have he2_1 : e₂ 1 = e₁ 2 * d_q 0 - e₁ 0 * d_q 2 := rfl
    have he2_2 : e₂ 2 = e₁ 0 * d_q 1 - e₁ 1 * d_q 0 := rfl
    have he1_e2 : inner ℝ e₁ e₂ = 0 := by
      rw [hInner, he2_0, he2_1, he2_2]; ring
    have he2_e1 : inner ℝ e₂ e₁ = 0 := by
      rw [hInner, he2_0, he2_1, he2_2]; ring
    have he2_dq : inner ℝ e₂ d_q = 0 := by
      rw [hInner, he2_0, he2_1, he2_2]; ring
    have he2_sq_eq : ‖e₂‖ ^ 2 = ‖e₁‖ ^ 2 * ‖d_q‖ ^ 2 := by
      have hLag : ‖e₂‖ ^ 2 + inner ℝ e₁ d_q ^ 2 = ‖e₁‖ ^ 2 * ‖d_q‖ ^ 2 := by
        rw [hNormSq e₂, hNormSq e₁, hNormSq d_q, hInner e₁ d_q, he2_0, he2_1, he2_2]
        ring
      rw [he1_dq] at hLag
      linarith
    have he2_sq_pos : 0 < ‖e₂‖ ^ 2 := by
      rw [he2_sq_eq]
      exact mul_pos he1_sq_pos hd_sq_pos
    have he1_norm_pos : 0 < ‖e₁‖ := by nlinarith [norm_nonneg e₁]
    have he2_norm_pos : 0 < ‖e₂‖ := by nlinarith [norm_nonneg e₂]
    let L_q : R3 →ₗ[ℝ] (ℝ × ℝ) := {
      toFun := fun v => (inner ℝ e₁ v, inner ℝ e₂ v)
      map_add' := fun x y => Prod.ext (inner_add_right e₁ x y) (inner_add_right e₂ x y)
      map_smul' := fun c x => Prod.ext (real_inner_smul_right e₁ x c) (real_inner_smul_right e₂ x c)
    }
    refine ⟨L_q, ε_q, hε_q, ?_, ?_, ?_⟩
    · 
      intro y₁ hy₁ y₂ hy₂ hEqL
      have hEqL' : L_q (y₁ - q) = L_q (y₂ - q) := hEqL
      let v : R3 := y₂ - y₁
      have hv_sub : (y₂ - q) - (y₁ - q) = v := by dsimp [v]; abel
      have hLv : L_q v = 0 := by
        rw [← hv_sub, map_sub, hEqL', sub_self]
      have hv1 : inner ℝ e₁ v = 0 := congrArg Prod.fst hLv
      have hv2 : inner ℝ e₂ v = 0 := congrArg Prod.snd hLv
      have hIdB : ∀ i : Fin 3,
          inner ℝ e₂ v * e₂ i + ‖d_q‖ ^ 2 * inner ℝ e₁ v * e₁ i +
            ‖e₁‖ ^ 2 * inner ℝ d_q v * d_q i - ‖e₁‖ ^ 2 * ‖d_q‖ ^ 2 * v i =
          inner ℝ e₁ d_q * (inner ℝ e₁ v * d_q i + inner ℝ d_q v * e₁ i - inner ℝ e₁ d_q * v i) := by
        intro i
        fin_cases i
        · change inner ℝ e₂ v * e₂ 0 + ‖d_q‖ ^ 2 * inner ℝ e₁ v * e₁ 0 +
              ‖e₁‖ ^ 2 * inner ℝ d_q v * d_q 0 - ‖e₁‖ ^ 2 * ‖d_q‖ ^ 2 * v 0 =
            inner ℝ e₁ d_q * (inner ℝ e₁ v * d_q 0 + inner ℝ d_q v * e₁ 0 - inner ℝ e₁ d_q * v 0)
          rw [hInner e₂ v, hInner e₁ v, hInner d_q v, hInner e₁ d_q, hNormSq d_q, hNormSq e₁,
            he2_0, he2_1, he2_2]
          ring
        · change inner ℝ e₂ v * e₂ 1 + ‖d_q‖ ^ 2 * inner ℝ e₁ v * e₁ 1 +
              ‖e₁‖ ^ 2 * inner ℝ d_q v * d_q 1 - ‖e₁‖ ^ 2 * ‖d_q‖ ^ 2 * v 1 =
            inner ℝ e₁ d_q * (inner ℝ e₁ v * d_q 1 + inner ℝ d_q v * e₁ 1 - inner ℝ e₁ d_q * v 1)
          rw [hInner e₂ v, hInner e₁ v, hInner d_q v, hInner e₁ d_q, hNormSq d_q, hNormSq e₁,
            he2_0, he2_1, he2_2]
          ring
        · change inner ℝ e₂ v * e₂ 2 + ‖d_q‖ ^ 2 * inner ℝ e₁ v * e₁ 2 +
              ‖e₁‖ ^ 2 * inner ℝ d_q v * d_q 2 - ‖e₁‖ ^ 2 * ‖d_q‖ ^ 2 * v 2 =
            inner ℝ e₁ d_q * (inner ℝ e₁ v * d_q 2 + inner ℝ d_q v * e₁ 2 - inner ℝ e₁ d_q * v 2)
          rw [hInner e₂ v, hInner e₁ v, hInner d_q v, hInner e₁ d_q, hNormSq d_q, hNormSq e₁,
            he2_0, he2_1, he2_2]
          ring
      let lam : ℝ := inner ℝ d_q v / ‖d_q‖ ^ 2
      have h_lam_eq : y₂ - y₁ = lam • d_q := by
        change v = lam • d_q
        ext i
        have hi := hIdB i
        rw [hv1, hv2, he1_dq] at hi
        have he1_ne : ‖e₁‖ ^ 2 ≠ 0 := ne_of_gt he1_sq_pos
        have hd_ne_sq : ‖d_q‖ ^ 2 ≠ 0 := ne_of_gt hd_sq_pos
        have hmul : ‖e₁‖ ^ 2 * (inner ℝ d_q v * d_q i - ‖d_q‖ ^ 2 * v i) = 0 := by linarith
        have hrel : inner ℝ d_q v * d_q i - ‖d_q‖ ^ 2 * v i = 0 :=
          (mul_eq_zero.mp hmul).resolve_left he1_ne
        change v i = (inner ℝ d_q v / ‖d_q‖ ^ 2) * d_q i
        field_simp [hd_ne_sq]
        linarith
      have hlam0 : lam = 0 := hRayInj y₁ hy₁ y₂ hy₂ lam h_lam_eq
      rw [hlam0, zero_smul] at h_lam_eq
      exact (sub_eq_zero.mp h_lam_eq).symm
    · 
      intro s hs t ht hq_t
      have hIdC : ∀ u v : R3,
          det2D (L_q u) (L_q v) =
            ‖e₁‖ ^ 2 * det3Vec u d_q v + inner ℝ e₁ d_q * det3Vec e₁ u v := by
        intro u v
        change inner ℝ e₁ u * inner ℝ e₂ v - inner ℝ e₂ u * inner ℝ e₁ v = _
        rw [hInner e₁ u, hInner e₂ v, hInner e₂ u, hInner e₁ v, hNormSq e₁, hInner e₁ d_q,
          he2_0, he2_1, he2_2]
        unfold det3Vec
        ring
      rw [hIdC, he1_dq, zero_mul, add_zero]
      exact mul_pos he1_sq_pos (hDet3 s hs t ht hq_t)
    · 
      intro hq_int r_q hr_pos hr_lt hSubW
      obtain ⟨δ_lift, hδ_lift, hLift⟩ := hRayLift hq_int r_q hr_pos hr_lt hSubW
      let C_lift : ℝ := 1 / ‖e₁‖ + 1 / ‖e₂‖
      have hC_pos : 0 < C_lift := add_pos (div_pos one_pos he1_norm_pos) (div_pos one_pos he2_norm_pos)
      let δ₀ : ℝ := δ_lift / (2 * C_lift)
      have hδ₀_pos : 0 < δ₀ := div_pos hδ_lift (mul_pos zero_lt_two hC_pos)
      refine ⟨δ₀, hδ₀_pos, ?_⟩
      intro u hu
      have hu_norm : max (|u.1|) (|u.2|) ≤ δ₀ := by
        simpa only [Prod.norm_def, Real.norm_eq_abs] using hu
      have hu1_le : |u.1| ≤ δ₀ := le_trans (le_max_left _ _) hu_norm
      have hu2_le : |u.2| ≤ δ₀ := le_trans (le_max_right _ _) hu_norm
      let z₀ : R3 := q + (u.1 / ‖e₁‖ ^ 2) • e₁ + (u.2 / ‖e₂‖ ^ 2) • e₂
      have hz₀_sub : z₀ - q = (u.1 / ‖e₁‖ ^ 2) • e₁ + (u.2 / ‖e₂‖ ^ 2) • e₂ := by
        dsimp [z₀]; abel
      have he1_ne : ‖e₁‖ ≠ 0 := ne_of_gt he1_norm_pos
      have he2_ne : ‖e₂‖ ≠ 0 := ne_of_gt he2_norm_pos
      have hn1 : ‖(u.1 / ‖e₁‖ ^ 2) • e₁‖ = |u.1| / ‖e₁‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos he1_sq_pos]
        field_simp [he1_ne]
      have hn2 : ‖(u.2 / ‖e₂‖ ^ 2) • e₂‖ = |u.2| / ‖e₂‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos he2_sq_pos]
        field_simp [he2_ne]
      have hz₀_lt : ‖z₀ - q‖ < δ_lift := by
        rw [hz₀_sub]
        have htri : ‖(u.1 / ‖e₁‖ ^ 2) • e₁ + (u.2 / ‖e₂‖ ^ 2) • e₂‖ ≤ |u.1| / ‖e₁‖ + |u.2| / ‖e₂‖ := by
          calc ‖(u.1 / ‖e₁‖ ^ 2) • e₁ + (u.2 / ‖e₂‖ ^ 2) • e₂‖
              ≤ ‖(u.1 / ‖e₁‖ ^ 2) • e₁‖ + ‖(u.2 / ‖e₂‖ ^ 2) • e₂‖ := norm_add_le _ _
            _ = |u.1| / ‖e₁‖ + |u.2| / ‖e₂‖ := by rw [hn1, hn2]
        have hbound : |u.1| / ‖e₁‖ + |u.2| / ‖e₂‖ ≤ δ₀ * C_lift := by
          dsimp [C_lift]
          have h1 : |u.1| / ‖e₁‖ ≤ δ₀ / ‖e₁‖ := div_le_div_of_nonneg_right hu1_le (le_of_lt he1_norm_pos)
          have h2 : |u.2| / ‖e₂‖ ≤ δ₀ / ‖e₂‖ := div_le_div_of_nonneg_right hu2_le (le_of_lt he2_norm_pos)
          linarith [show δ₀ * (1 / ‖e₁‖ + 1 / ‖e₂‖) = δ₀ / ‖e₁‖ + δ₀ / ‖e₂‖ by ring]
        have hprod : δ₀ * C_lift = δ_lift / 2 := by
          dsimp [δ₀]
          field_simp [ne_of_gt hC_pos]
        linarith
      obtain ⟨s_t, hy_mem⟩ := hLift z₀ hz₀_lt
      refine ⟨z₀ + s_t • d_q, hy_mem, ?_⟩
      have hy_sub : (z₀ + s_t • d_q) - q =
          (u.1 / ‖e₁‖ ^ 2) • e₁ + (u.2 / ‖e₂‖ ^ 2) • e₂ + s_t • d_q := by
        dsimp [z₀]; abel
      rw [hy_sub]
      ext
      · change inner ℝ e₁ ((u.1 / ‖e₁‖ ^ 2) • e₁ + (u.2 / ‖e₂‖ ^ 2) • e₂ + s_t • d_q) = u.1
        rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, he1_e2, he1_dq]
        field_simp [ne_of_gt he1_sq_pos]
        ring
      · change inner ℝ e₂ ((u.1 / ‖e₁‖ ^ 2) • e₁ + (u.2 / ‖e₂‖ ^ 2) • e₂ + s_t • d_q) = u.2
        rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, he2_e1, he2_dq]
        field_simp [ne_of_gt he2_sq_pos]
        ring

  
  refine ⟨?_, ?_⟩
  · 
    have hFlatEdges : annDirEdges S_raw =
        stars_base.flatMap (fun s => annDirEdges (pullbackStarTris s.1 s.2)) := by
      have hAux : ∀ L : List (R3 × List R3),
          annDirEdges (L.flatMap (fun s => pullbackStarTris s.1 s.2)) =
            L.flatMap (fun s => annDirEdges (pullbackStarTris s.1 s.2)) := by
        intro L
        unfold annDirEdges
        induction L with
        | nil => rfl
        | cons a as ih => simp only [List.flatMap_cons, List.flatMap_append, ih]
      rw [hSraw]
      exact hAux stars_base
    rw [hFlatEdges, List.nodup_flatMap]
    refine ⟨fun s hs => (hStarProps s hs).2.2, hNodup_stars.pairwise_of_forall_ne ?_⟩
    intro s₁ hs₁ s₂ hs₂ hs_ne e he₁ he₂
    have hb_ne : s₁.1 ≠ s₂.1 := fun heq => hs_ne (hInj_fst s₁ hs₁ s₂ hs₂ heq)
    rcases List.mem_flatMap.mp he₁ with ⟨t₁, ht₁_star, he_t₁⟩
    rcases List.mem_flatMap.mp he₂ with ⟨t₂, ht₂_star, he_t₂⟩
    rcases List.mem_map.mp ht₁_star with ⟨j₁, _, ht₁_eq⟩
    rcases List.mem_map.mp ht₂_star with ⟨j₂, _, ht₂_eq⟩
    let b₁ : R3 := s₁.1
    let u₁ : R3 := s₁.2[j₁.val]'j₁.isLt
    let v₁ : R3 := s₁.2[(j₁.val + 1) % s₁.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
    let b₂ : R3 := s₂.1
    let u₂ : R3 := s₂.2[j₂.val]'j₂.isLt
    let v₂ : R3 := s₂.2[(j₂.val + 1) % s₂.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₂.isLt))
    have ht₁_def : t₁ = (b₁, u₁, v₁) := ht₁_eq.symm
    have ht₂_def : t₂ = (b₂, u₂, v₂) := ht₂_eq.symm
    have hu₁_mem : u₁ ∈ s₁.2 := List.getElem_mem _
    have hv₁_mem : v₁ ∈ s₁.2 := List.getElem_mem _
    have hu₂_mem : u₂ ∈ s₂.2 := List.getElem_mem _
    have hv₂_mem : v₂ ∈ s₂.2 := List.getElem_mem _
    have ht₁_raw : t₁ ∈ S_raw := by
      rw [hSraw]; exact List.mem_flatMap.mpr ⟨s₁, hs₁, ht₁_star⟩
    have ht₂_raw : t₂ ∈ S_raw := by
      rw [hSraw]; exact List.mem_flatMap.mpr ⟨s₂, hs₂, ht₂_star⟩
    rw [ht₁_def] at he_t₁
    rw [ht₂_def] at he_t₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t₁ he_t₂
    have hRimEq : u₂ = u₁ ∧ v₂ = v₁ := by
      rcases he_t₁ with rfl | rfl | rfl <;> rcases he_t₂ with h | h | h
      · exact False.elim (hb_ne (Prod.mk.inj h).1)
      · exact False.elim (hDisj s₁ hs₁ s₂ hs₂ u₂ hu₂_mem (Prod.mk.inj h).1)
      · exact False.elim (hDisj s₁ hs₁ s₂ hs₂ v₂ hv₂_mem (Prod.mk.inj h).1)
      · exact False.elim (hDisj s₂ hs₂ s₁ hs₁ u₁ hu₁_mem (Prod.mk.inj h).1.symm)
      · exact ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
      · exact False.elim (hDisj s₂ hs₂ s₁ hs₁ v₁ hv₁_mem (Prod.mk.inj h).2.symm)
      · exact False.elim (hDisj s₂ hs₂ s₁ hs₁ v₁ hv₁_mem (Prod.mk.inj h).1.symm)
      · exact False.elim (hDisj s₁ hs₁ s₂ hs₂ v₂ hv₂_mem (Prod.mk.inj h).2)
      · exact False.elim (hb_ne (Prod.mk.inj h).2)
    have ht₂_def' : t₂ = (b₂, u₁, v₁) := by
      rw [ht₂_def, hRimEq.1, hRimEq.2]
    let q : R3 := (1 / 2 : ℝ) • (u₁ + v₁)
    have hq_t1 : q ∈ annTriSet t₁ := by rw [ht₁_def]; exact hMidInTri b₁ u₁ v₁
    have hq_t2 : q ∈ annTriSet t₂ := by rw [ht₂_def']; exact hMidInTri b₂ u₁ v₁
    have hq_car : q ∈ S_car := ⟨t₁, ht₁_raw, hq_t1⟩
    obtain ⟨L_q, ε_q, hε_q, hInj_L, hDet_L, _⟩ := hChart q hq_car
    let ê : ℝ × ℝ := L_q (v₁ - q)
    let B₁ : ℝ × ℝ := L_q (b₁ - q)
    let B₂ : ℝ × ℝ := L_q (b₂ - q)
    have hu₁_sub_q : u₁ - q = -(v₁ - q) := by
      ext i; dsimp [q]; ring
    have hL_u₁ : L_q (u₁ - q) = -ê := by
      rw [hu₁_sub_q, map_neg]
    have hDetExpand : ∀ (b : R3),
        det2D (L_q (u₁ - b)) (L_q (v₁ - b)) =
          2 * (ê.1 * (L_q (b - q)).2 - ê.2 * (L_q (b - q)).1) := by
      intro b
      have h1 : u₁ - b = (u₁ - q) - (b - q) := by abel
      have h2 : v₁ - b = (v₁ - q) - (b - q) := by abel
      rw [h1, h2, L_q.map_sub (u₁ - q) (b - q), L_q.map_sub (v₁ - q) (b - q), hL_u₁]
      change det2D (-ê - L_q (b - q)) (ê - L_q (b - q)) = _
      dsimp [det2D]
      ring
    let D₁ : ℝ := ê.1 * B₁.2 - ê.2 * B₁.1
    let D₂ : ℝ := ê.1 * B₂.2 - ê.2 * B₂.1
    have hD₁_pos : 0 < D₁ := by
      have hdet := hDet_L s₁ hs₁ t₁ ht₁_star hq_t1
      rw [ht₁_def] at hdet
      change 0 < det2D (L_q (u₁ - b₁)) (L_q (v₁ - b₁)) at hdet
      rw [hDetExpand b₁] at hdet
      dsimp [D₁, B₁] at hdet ⊢
      linarith
    have hD₂_pos : 0 < D₂ := by
      have hdet := hDet_L s₂ hs₂ t₂ ht₂_star hq_t2
      rw [ht₂_def'] at hdet
      change 0 < det2D (L_q (u₁ - b₂)) (L_q (v₁ - b₂)) at hdet
      rw [hDetExpand b₂] at hdet
      dsimp [D₂, B₂] at hdet ⊢
      linarith
    let N : ℝ := ê.1 ^ 2 + ê.2 ^ 2
    have hN_pos : 0 < N := by
      by_contra hle
      have hN_nn : 0 ≤ ê.1 ^ 2 + ê.2 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
      have he1_0 : ê.1 = 0 := by dsimp [N] at hle; nlinarith
      have he2_0 : ê.2 = 0 := by dsimp [N] at hle; nlinarith
      have hD₁_0 : D₁ = 0 := by dsimp [D₁]; rw [he1_0, he2_0]; ring
      linarith
    have hMakeProbe : ∀ (b : R3) (τ : ℝ),
        let B := L_q (b - q)
        let D := ê.1 * B.2 - ê.2 * B.1
        let C := (N + |ê.1 * B.1 + ê.2 * B.2|) / D
        0 < D → 0 < τ → τ * C ≤ 1 / 4 →
        (τ * C) * (‖b - q‖ + ‖v₁ - u₁‖) < ε_q →
        ∃ y ∈ annTriSet (b, u₁, v₁) ∩ Metric.ball q ε_q,
          L_q (y - q) = (-τ * ê.2, τ * ê.1) := by
      intro b τ B D C hD hτ_pos hτ_le hτ_ball
      let τ_b : ℝ := τ * N / D
      let s_b : ℝ := -(τ * (ê.1 * B.1 + ê.2 * B.2)) / D
      let α_b : ℝ := (1 - τ_b - s_b) / 2
      let β_b : ℝ := (1 - τ_b + s_b) / 2
      let y_b : R3 := τ_b • b + α_b • u₁ + β_b • v₁
      have hτb_pos : 0 < τ_b := div_pos (mul_pos hτ_pos hN_pos) hD
      have hsb_abs : |s_b| = τ * |ê.1 * B.1 + ê.2 * B.2| / D := by
        dsimp [s_b]
        rw [neg_div, abs_neg, abs_div, abs_mul, abs_of_pos hτ_pos, abs_of_pos hD]
      have hsum_abs : τ_b + |s_b| = τ * C := by
        rw [hsb_abs]
        dsimp [τ_b, C]
        ring
      have h_abs_s : -|s_b| ≤ s_b ∧ s_b ≤ |s_b| := ⟨neg_abs_le s_b, le_abs_self s_b⟩
      have hα_nn : 0 ≤ α_b := by dsimp [α_b]; linarith
      have hβ_nn : 0 ≤ β_b := by dsimp [β_b]; linarith
      have h1m_pos : 0 < 1 - τ_b := by linarith [abs_nonneg s_b]
      have h1m_ne : 1 - τ_b ≠ 0 := ne_of_gt h1m_pos
      have hy_tri : y_b ∈ annTriSet (b, u₁, v₁) := by
        let w_uv : R3 := (α_b / (1 - τ_b)) • u₁ + (β_b / (1 - τ_b)) • v₁
        have hw_mem : w_uv ∈ annTriSet (b, u₁, v₁) :=
          (convex_convexHull ℝ ({b, u₁, v₁} : Set R3))
            (subset_convexHull ℝ _ (by simp))
            (subset_convexHull ℝ _ (by simp))
            (div_nonneg hα_nn (le_of_lt h1m_pos))
            (div_nonneg hβ_nn (le_of_lt h1m_pos))
            (by dsimp [α_b, β_b]; field_simp [h1m_ne]; ring)
        have hy_eq : y_b = τ_b • b + (1 - τ_b) • w_uv := by
          dsimp [y_b, w_uv]
          rw [smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ _ h1m_ne, mul_div_cancel₀ _ h1m_ne, add_assoc]
        rw [hy_eq]
        exact (convex_convexHull ℝ ({b, u₁, v₁} : Set R3))
          (subset_convexHull ℝ _ (by simp)) hw_mem
          (le_of_lt hτb_pos) (le_of_lt h1m_pos) (by ring)
      have hy_sub : y_b - q = τ_b • (b - q) + (s_b / 2) • (v₁ - u₁) := by
        ext i
        dsimp [y_b, q, α_b, β_b]
        ring
      have hy_ball : y_b ∈ Metric.ball q ε_q := by
        rw [Metric.mem_ball, dist_eq_norm, hy_sub]
        have hn1 : ‖τ_b • (b - q)‖ = τ_b * ‖b - q‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτb_pos]
        have hn2 : ‖(s_b / 2) • (v₁ - u₁)‖ = (|s_b| / 2) * ‖v₁ - u₁‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have htri : ‖τ_b • (b - q) + (s_b / 2) • (v₁ - u₁)‖ ≤
            (τ_b + |s_b|) * (‖b - q‖ + ‖v₁ - u₁‖) := by
          calc ‖τ_b • (b - q) + (s_b / 2) • (v₁ - u₁)‖
              ≤ ‖τ_b • (b - q)‖ + ‖(s_b / 2) • (v₁ - u₁)‖ := norm_add_le _ _
            _ = τ_b * ‖b - q‖ + (|s_b| / 2) * ‖v₁ - u₁‖ := by rw [hn1, hn2]
            _ ≤ (τ_b + |s_b|) * (‖b - q‖ + ‖v₁ - u₁‖) := by
                nlinarith [abs_nonneg s_b, norm_nonneg (b - q), norm_nonneg (v₁ - u₁)]
        rw [hsum_abs] at htri
        linarith
      have hy_L : L_q (y_b - q) = (-τ * ê.2, τ * ê.1) := by
        have hv_u : v₁ - u₁ = (v₁ - q) - (u₁ - q) := by abel
        rw [hy_sub, hv_u, map_add, map_smul, map_smul, L_q.map_sub (v₁ - q) (u₁ - q), hL_u₁]
        have hD_ne : D ≠ 0 := ne_of_gt hD
        ext
        · change τ_b * B.1 + (s_b / 2) * (ê.1 - -ê.1) = -τ * ê.2
          dsimp [τ_b, s_b, N]
          field_simp [hD_ne]
          have hD_def : D = ê.1 * B.2 - ê.2 * B.1 := rfl
          rw [hD_def]
          ring
        · change τ_b * B.2 + (s_b / 2) * (ê.2 - -ê.2) = τ * ê.1
          dsimp [τ_b, s_b, N]
          field_simp [hD_ne]
          have hD_def : D = ê.1 * B.2 - ê.2 * B.1 := rfl
          rw [hD_def]
          ring
      exact ⟨y_b, ⟨hy_tri, hy_ball⟩, hy_L⟩
    let C₁ : ℝ := (N + |ê.1 * B₁.1 + ê.2 * B₁.2|) / D₁
    let C₂ : ℝ := (N + |ê.1 * B₂.1 + ê.2 * B₂.2|) / D₂
    have hC₁_pos : 0 < C₁ := div_pos (by linarith [abs_nonneg (ê.1 * B₁.1 + ê.2 * B₁.2)]) hD₁_pos
    have hC₂_pos : 0 < C₂ := div_pos (by linarith [abs_nonneg (ê.1 * B₂.1 + ê.2 * B₂.2)]) hD₂_pos
    let C_max : ℝ := max C₁ C₂
    have hCmax_pos : 0 < C_max := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
    let M_dist : ℝ := max ‖b₁ - q‖ ‖b₂ - q‖ + ‖v₁ - u₁‖ + 1
    have hMdist_pos : 0 < M_dist := by
      dsimp [M_dist]
      linarith [norm_nonneg (b₁ - q), le_max_left ‖b₁ - q‖ ‖b₂ - q‖, norm_nonneg (v₁ - u₁)]
    let τ : ℝ := min (1 / (4 * C_max)) (ε_q / (2 * C_max * M_dist))
    have hτ_pos : 0 < τ := lt_min
      (div_pos one_pos (mul_pos (by norm_num) hCmax_pos))
      (div_pos hε_q (mul_pos (mul_pos zero_lt_two hCmax_pos) hMdist_pos))
    have hτ_Cmax_le1 : τ * C_max ≤ 1 / 4 := by
      have h1 : τ ≤ 1 / (4 * C_max) := min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hCmax_pos)
      have h3 : (1 / (4 * C_max)) * C_max = 1 / 4 := by field_simp [ne_of_gt hCmax_pos]
      linarith
    have hτ_Cmax_le2 : (τ * C_max) * M_dist ≤ ε_q / 2 := by
      have h1 : τ ≤ ε_q / (2 * C_max * M_dist) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (mul_pos hCmax_pos hMdist_pos))
      have h3 : (ε_q / (2 * C_max * M_dist)) * (C_max * M_dist) = ε_q / 2 := by
        field_simp [ne_of_gt hCmax_pos, ne_of_gt hMdist_pos]
      linarith [show (τ * C_max) * M_dist = τ * (C_max * M_dist) by ring]
    obtain ⟨y₁, ⟨hy₁_t1, hy₁_ball⟩, hy₁_L⟩ := hMakeProbe b₁ τ hD₁_pos hτ_pos
      (le_trans (mul_le_mul_of_nonneg_left (le_max_left C₁ C₂) (le_of_lt hτ_pos)) hτ_Cmax_le1)
      (by
        have hle_C : τ * C₁ ≤ τ * C_max :=
          mul_le_mul_of_nonneg_left (le_max_left C₁ C₂) (le_of_lt hτ_pos)
        have hlt_M : ‖b₁ - q‖ + ‖v₁ - u₁‖ < M_dist := by
          dsimp [M_dist]; linarith [le_max_left ‖b₁ - q‖ ‖b₂ - q‖]
        have hnn_d : 0 ≤ ‖b₁ - q‖ + ‖v₁ - u₁‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
        have hp1 : (τ * C₁) * (‖b₁ - q‖ + ‖v₁ - u₁‖) ≤ (τ * C_max) * (‖b₁ - q‖ + ‖v₁ - u₁‖) :=
          mul_le_mul_of_nonneg_right hle_C hnn_d
        have hp2 : (τ * C_max) * (‖b₁ - q‖ + ‖v₁ - u₁‖) < (τ * C_max) * M_dist :=
          mul_lt_mul_of_pos_left hlt_M (mul_pos hτ_pos hCmax_pos)
        linarith)
    obtain ⟨y₂, ⟨hy₂_t2, hy₂_ball⟩, hy₂_L⟩ := hMakeProbe b₂ τ hD₂_pos hτ_pos
      (le_trans (mul_le_mul_of_nonneg_left (le_max_right C₁ C₂) (le_of_lt hτ_pos)) hτ_Cmax_le1)
      (by
        have hle_C : τ * C₂ ≤ τ * C_max :=
          mul_le_mul_of_nonneg_left (le_max_right C₁ C₂) (le_of_lt hτ_pos)
        have hlt_M : ‖b₂ - q‖ + ‖v₁ - u₁‖ < M_dist := by
          dsimp [M_dist]; linarith [le_max_right ‖b₁ - q‖ ‖b₂ - q‖]
        have hnn_d : 0 ≤ ‖b₂ - q‖ + ‖v₁ - u₁‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
        have hp1 : (τ * C₂) * (‖b₂ - q‖ + ‖v₁ - u₁‖) ≤ (τ * C_max) * (‖b₂ - q‖ + ‖v₁ - u₁‖) :=
          mul_le_mul_of_nonneg_right hle_C hnn_d
        have hp2 : (τ * C_max) * (‖b₂ - q‖ + ‖v₁ - u₁‖) < (τ * C_max) * M_dist :=
          mul_lt_mul_of_pos_left hlt_M (mul_pos hτ_pos hCmax_pos)
        linarith)
    rw [← ht₁_def] at hy₁_t1
    rw [← ht₂_def'] at hy₂_t2
    have hy₁_eq_y₂ : y₁ = y₂ := hInj_L ⟨⟨t₁, ht₁_raw, hy₁_t1⟩, hy₁_ball⟩
      ⟨⟨t₂, ht₂_raw, hy₂_t2⟩, hy₂_ball⟩ (hy₁_L.trans hy₂_L.symm)
    have hy₁_inter : y₁ ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hy₁_t1, hy₁_eq_y₂ ▸ hy₂_t2⟩
    rw [hSimpInter t₁ ht₁_raw t₂ ht₂_raw, ht₁_def, ht₂_def'] at hy₁_inter
    have hVertSub : ({b₁, u₁, v₁} : Set R3) ∩ ({b₂, u₁, v₁} : Set R3) ⊆ ({u₁, v₁} : Set R3) := by
      intro x hx
      rcases hx with ⟨hx1, hx2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2 ⊢
      rcases hx1 with rfl | rfl | rfl
      · rcases hx2 with h | h | h
        · exact False.elim (hb_ne h)
        · exact False.elim (hDisj s₁ hs₁ s₁ hs₁ u₁ hu₁_mem h)
        · exact False.elim (hDisj s₁ hs₁ s₁ hs₁ v₁ hv₁_mem h)
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hy₁_seg : y₁ ∈ convexHull ℝ ({u₁, v₁} : Set R3) :=
      convexHull_mono hVertSub hy₁_inter
    let Z₀ : Set R3 := {z : R3 | det2D (L_q (z - q)) ê = 0}
    have hSub_Z₀ : ({u₁, v₁} : Set R3) ⊆ Z₀ := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · change det2D (L_q (u₁ - q)) ê = 0
        rw [hL_u₁]; dsimp [det2D]; ring
      · change det2D (L_q (v₁ - q)) ê = 0
        change det2D ê ê = 0; dsimp [det2D]; ring
    have hConv_Z₀ : Convex ℝ Z₀ := by
      intro z₁ hz₁ z₂ hz₂ a c ha hc hac
      change det2D (L_q ((a • z₁ + c • z₂) - q)) ê = 0
      rw [hAffineSub z₁ z₂ q a c hac, map_add, map_smul, map_smul]
      have hz₁' : det2D (L_q (z₁ - q)) ê = 0 := hz₁
      have hz₂' : det2D (L_q (z₂ - q)) ê = 0 := hz₂
      dsimp [det2D] at hz₁' hz₂' ⊢
      linear_combination a * hz₁' + c * hz₂'
    have hy₁_Z₀ : det2D (L_q (y₁ - q)) ê = 0 :=
      convexHull_min hSub_Z₀ hConv_Z₀ hy₁_seg
    rw [hy₁_L] at hy₁_Z₀
    have hy₁_neg : det2D (-τ * ê.2, τ * ê.1) ê = -(τ * N) := by
      dsimp [det2D, N]; ring
    rw [hy₁_neg] at hy₁_Z₀
    nlinarith [mul_pos hτ_pos hN_pos]

  · 
    intro s₁ hs₁ j u₁ v₁ hq_int
    let b₁ : R3 := s₁.1
    let qs₁ : List R3 := s₁.2
    let k : ℕ := qs₁.length
    have hk3 : 3 ≤ k := (hStarProps s₁ hs₁).1
    have hNodup_qs₁ : qs₁.Nodup := (hStarProps s₁ hs₁).2.1
    let q : R3 := (1 / 2 : ℝ) • (u₁ + v₁)
    let t₁ : AnnTri3 := (b₁, u₁, v₁)
    have ht₁_star : t₁ ∈ pullbackStarTris b₁ qs₁ :=
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    have ht₁_raw : t₁ ∈ S_raw := by
      rw [hSraw]; exact List.mem_flatMap.mpr ⟨s₁, hs₁, ht₁_star⟩
    have hq_t1 : q ∈ annTriSet t₁ := hMidInTri b₁ u₁ v₁
    have hq_car : q ∈ S_car := ⟨t₁, ht₁_raw, hq_t1⟩
    obtain ⟨L_q, ε_q, hε_q, _, hDet_L, hSurj_L⟩ := hChart q hq_car
    let ê : ℝ × ℝ := L_q (v₁ - q)
    let B₁ : ℝ × ℝ := L_q (b₁ - q)
    have hu₁_sub_q : u₁ - q = -(v₁ - q) := by
      ext i; dsimp [q]; ring
    have hL_u₁ : L_q (u₁ - q) = -ê := by
      rw [hu₁_sub_q, map_neg]
    have hDetExpand : ∀ (b : R3),
        det2D (L_q (u₁ - b)) (L_q (v₁ - b)) = -2 * det2D (L_q (b - q)) ê := by
      intro b
      have h1 : u₁ - b = (u₁ - q) - (b - q) := by abel
      have h2 : v₁ - b = (v₁ - q) - (b - q) := by abel
      rw [h1, h2, L_q.map_sub (u₁ - q) (b - q), L_q.map_sub (v₁ - q) (b - q), hL_u₁]
      change det2D (-ê - L_q (b - q)) (ê - L_q (b - q)) = _
      dsimp [det2D]
      ring
    let D₁ : ℝ := -det2D B₁ ê
    have hD₁_pos : 0 < D₁ := by
      have hdet := hDet_L s₁ hs₁ t₁ ht₁_star hq_t1
      change 0 < det2D (L_q (u₁ - b₁)) (L_q (v₁ - b₁)) at hdet
      rw [hDetExpand b₁] at hdet
      dsimp [D₁, B₁] at hdet ⊢
      linarith
    let N : ℝ := ê.1 ^ 2 + ê.2 ^ 2
    have hN_pos : 0 < N := by
      by_contra hle
      have hN_nn : 0 ≤ ê.1 ^ 2 + ê.2 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
      have he1_0 : ê.1 = 0 := by dsimp [N] at hle; nlinarith
      have he2_0 : ê.2 = 0 := by dsimp [N] at hle; nlinarith
      have hD₁_0 : D₁ = 0 := by dsimp [D₁, det2D]; rw [he1_0, he2_0]; ring
      linarith
    let M_n : ℝ := |ê.1| + |ê.2|
    have hMn_pos : 0 < M_n := by
      by_contra hle
      have h1 : 0 ≤ |ê.1| := abs_nonneg _
      have h2 : 0 ≤ |ê.2| := abs_nonneg _
      have he1_0 : ê.1 = 0 := abs_eq_zero.mp (by dsimp [M_n] at hle; linarith)
      have he2_0 : ê.2 = 0 := abs_eq_zero.mp (by dsimp [M_n] at hle; linarith)
      have hN_0 : N = 0 := by dsimp [N]; rw [he1_0, he2_0]; ring
      linarith
    have hu₁_ne_v₁ : u₁ ≠ v₁ := by
      intro heq
      have hv_sub_0 : v₁ - q = 0 := by
        ext i; dsimp [q]; rw [heq]; simp; ring
      have he_0 : ê = 0 := by
        dsimp [ê]; rw [hv_sub_0, map_zero]
      have hN_0 : N = 0 := by
        dsimp [N]
        have h1 : ê.1 = 0 := congrArg Prod.fst he_0
        have h2 : ê.2 = 0 := congrArg Prod.snd he_0
        rw [h1, h2]; ring
      linarith
    have hHalfPlane : ∀ (b : R3),
        0 < det2D (L_q (u₁ - b)) (L_q (v₁ - b)) →
        ∀ z ∈ annTriSet (b, u₁, v₁), det2D (L_q (z - q)) ê ≤ 0 := by
      intro b hdet_b
      rw [hDetExpand b] at hdet_b
      have hb_le : det2D (L_q (b - q)) ê ≤ 0 := by linarith
      let H_le : Set R3 := {z : R3 | det2D (L_q (z - q)) ê ≤ 0}
      have hSub_H : ({b, u₁, v₁} : Set R3) ⊆ H_le := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact hb_le
        · change det2D (L_q (u₁ - q)) ê ≤ 0
          rw [hL_u₁]; dsimp [det2D]; linarith
        · change det2D (L_q (v₁ - q)) ê ≤ 0
          change det2D ê ê ≤ 0; dsimp [det2D]; linarith
      have hConv_H : Convex ℝ H_le := by
        intro z₁ hz₁ z₂ hz₂ a c ha hc hac
        change det2D (L_q ((a • z₁ + c • z₂) - q)) ê ≤ 0
        rw [hAffineSub z₁ z₂ q a c hac, map_add, map_smul, map_smul]
        have hz₁' : det2D (L_q (z₁ - q)) ê ≤ 0 := hz₁
        have hz₂' : det2D (L_q (z₂ - q)) ê ≤ 0 := hz₂
        have hlin : det2D (a • L_q (z₁ - q) + c • L_q (z₂ - q)) ê =
            a * det2D (L_q (z₁ - q)) ê + c * det2D (L_q (z₂ - q)) ê := by
          dsimp [det2D]; ring
        rw [hlin]
        nlinarith
      exact convexHull_min hSub_H hConv_H

    
    let U_non : Set R3 := {y : R3 | ∃ t ∈ S_raw, q ∉ annTriSet t ∧ y ∈ annTriSet t}
    have hClosed_Unon : IsClosed U_non := by
      have hAux : ∀ L : List AnnTri3,
          IsClosed {y : R3 | ∃ t ∈ L, q ∉ annTriSet t ∧ y ∈ annTriSet t} := by
        intro L
        induction L with
        | nil =>
          have hEmpty : {y : R3 | ∃ t ∈ ([] : List AnnTri3), q ∉ annTriSet t ∧ y ∈ annTriSet t} = ∅ := by
            ext y; simp
          rw [hEmpty]; exact isClosed_empty
        | cons t ts ih =>
          by_cases hqt : q ∈ annTriSet t
          · have hEq : {y : R3 | ∃ τ ∈ t :: ts, q ∉ annTriSet τ ∧ y ∈ annTriSet τ} =
                {y : R3 | ∃ τ ∈ ts, q ∉ annTriSet τ ∧ y ∈ annTriSet τ} := by
              ext y; simp only [List.mem_cons, Set.mem_ofPred_eq]
              constructor
              · rintro ⟨τ, rfl | hτ, hnq, hy⟩
                · exact False.elim (hnq hqt)
                · exact ⟨τ, hτ, hnq, hy⟩
              · rintro ⟨τ, hτ, hnq, hy⟩
                exact ⟨τ, Or.inr hτ, hnq, hy⟩
            rw [hEq]; exact ih
          · have hEq : {y : R3 | ∃ τ ∈ t :: ts, q ∉ annTriSet τ ∧ y ∈ annTriSet τ} =
                annTriSet t ∪ {y : R3 | ∃ τ ∈ ts, q ∉ annTriSet τ ∧ y ∈ annTriSet τ} := by
              ext y; simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_union]
              constructor
              · rintro ⟨τ, rfl | hτ, hnq, hy⟩
                · exact Or.inl hy
                · exact Or.inr ⟨τ, hτ, hnq, hy⟩
              · rintro (hy | ⟨τ, hτ, hnq, hy⟩)
                · exact ⟨t, Or.inl rfl, hqt, hy⟩
                · exact ⟨τ, Or.inr hτ, hnq, hy⟩
            rw [hEq]
            have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite := by simp
            exact (hFin.isCompact_convexHull (𝕜 := ℝ)).isClosed.union ih
      exact hAux S_raw
    have hq_not_Unon : q ∉ U_non := by
      rintro ⟨t, _, hnq, hq_in⟩; exact hnq hq_in
    let V_open : Set R3 := interior W_core ∩ U_nonᶜ
    have hOpen_V : IsOpen V_open := isOpen_interior.inter hClosed_Unon.isOpen_compl
    obtain ⟨ε_open, hε_open, hBall_V⟩ :=
      Metric.isOpen_iff.mp hOpen_V q ⟨hq_int, hq_not_Unon⟩
    let r_q : ℝ := min (ε_q / 2) (ε_open / 2)
    have hr_pos : 0 < r_q := lt_min (by linarith) (by linarith)
    have hr_lt_εq : r_q < ε_q := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hr_lt_εo : r_q < ε_open := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hClosedBall_V : Metric.closedBall q r_q ⊆ V_open :=
      Set.Subset.trans (Metric.closedBall_subset_ball hr_lt_εo) hBall_V
    have hSubW : Metric.closedBall q r_q ⊆ W_core :=
      fun z hz => interior_subset (hClosedBall_V hz).1

    
    obtain ⟨δ₀, hδ₀_pos, hLift⟩ := hSurj_L hq_int r_q hr_pos hr_lt_εq hSubW
    let c_pos : ℝ := δ₀ / (2 * M_n)
    have hc_pos : 0 < c_pos := div_pos hδ₀_pos (mul_pos zero_lt_two hMn_pos)
    let u_pos : ℝ × ℝ := (c_pos * ê.2, -(c_pos * ê.1))
    have hu_pos_norm : ‖u_pos‖ ≤ δ₀ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      dsimp [u_pos]
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos hc_pos]
      have hprod : c_pos * M_n = δ₀ / 2 := by
        dsimp [c_pos]; field_simp [ne_of_gt hMn_pos]
      have h1 : c_pos * |ê.2| ≤ c_pos * M_n :=
        mul_le_mul_of_nonneg_left (by dsimp [M_n]; linarith [abs_nonneg ê.1]) (le_of_lt hc_pos)
      have h2 : c_pos * |ê.1| ≤ c_pos * M_n :=
        mul_le_mul_of_nonneg_left (by dsimp [M_n]; linarith [abs_nonneg ê.2]) (le_of_lt hc_pos)
      exact max_le (by linarith) (by linarith)
    have hu_pos_det : 0 < det2D u_pos ê := by
      have heq : det2D u_pos ê = c_pos * N := by
        dsimp [det2D, u_pos, N]; ring
      rw [heq]
      exact mul_pos hc_pos hN_pos
    obtain ⟨y_pos, ⟨hy_pos_car, hy_pos_cb⟩, hy_pos_L⟩ := hLift u_pos hu_pos_norm
    rcases hy_pos_car with ⟨t₂, ht₂_raw, hy_t2⟩
    have hy_not_Unon : y_pos ∉ U_non := (hClosedBall_V hy_pos_cb).2
    have hq_t2 : q ∈ annTriSet t₂ := by
      by_contra hnq
      exact hy_not_Unon ⟨t₂, ht₂_raw, hnq, hy_t2⟩
    have ht₂_raw' : t₂ ∈ stars_base.flatMap (fun s => pullbackStarTris s.1 s.2) :=
      hSraw ▸ ht₂_raw
    rcases List.mem_flatMap.mp ht₂_raw' with ⟨s₂, hs₂, ht₂_star⟩
    rcases List.mem_map.mp ht₂_star with ⟨j₂_s₂, _, ht₂_s₂_eq⟩
    have ht₂_fst : t₂.1 = s₂.1 := by rw [← ht₂_s₂_eq]
    have hDet_t2 : 0 < det2D (L_q (t₂.2.1 - t₂.1)) (L_q (t₂.2.2 - t₂.1)) :=
      hDet_L s₂ hs₂ t₂ ht₂_star hq_t2

    
    have ht₂_ne_b₁ : t₂.1 ≠ b₁ := by
      intro hSame
      have hs₂_eq_s₁ : s₂ = s₁ := hInj_fst s₂ hs₂ s₁ hs₁ (ht₂_fst.symm.trans hSame)
      have ht₂_star_s₁ : t₂ ∈ pullbackStarTris b₁ qs₁ := by
        simpa only [hs₂_eq_s₁] using ht₂_star
      rcases List.mem_map.mp ht₂_star_s₁ with ⟨j₂, _, ht₂_eq⟩
      let u₂ : R3 := qs₁[j₂.val]'j₂.isLt
      let v₂ : R3 := qs₁[(j₂.val + 1) % k]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₂.isLt))
      have ht₂_def : t₂ = (b₁, u₂, v₂) := ht₂_eq.symm
      by_cases hj_eq : j₂ = j
      · subst hj_eq
        have ht₂_eq_t₁ : t₂ = (b₁, u₁, v₁) := ht₂_def
        rw [ht₂_eq_t₁] at hDet_t2 hy_t2
        have hle0 : det2D (L_q (y_pos - q)) ê ≤ 0 :=
          hHalfPlane b₁ hDet_t2 y_pos hy_t2
        rw [hy_pos_L] at hle0
        linarith
      · have hj_val_ne : j₂.val ≠ j.val := fun hv => hj_eq (Fin.ext hv)
        have hu₁_mem : u₁ ∈ qs₁ := List.getElem_mem _
        have hv₁_mem : v₁ ∈ qs₁ := List.getElem_mem _
        have hNotBoth : ¬ (u₁ ∈ ({b₁, u₂, v₂} : Set R3) ∧ v₁ ∈ ({b₁, u₂, v₂} : Set R3)) := by
          rintro ⟨hu_in, hv_in⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_in hv_in
          have hu_uv : u₁ = u₂ ∨ u₁ = v₂ :=
            hu_in.resolve_left (fun h => hDisj s₁ hs₁ s₁ hs₁ u₁ hu₁_mem h.symm)
          have hv_uv : v₁ = u₂ ∨ v₁ = v₂ :=
            hv_in.resolve_left (fun h => hDisj s₁ hs₁ s₁ hs₁ v₁ hv₁_mem h.symm)
          rcases hu_uv with hu_eq | hu_eq <;> rcases hv_uv with hv_eq | hv_eq
          · exact hu₁_ne_v₁ (hu_eq.trans hv_eq.symm)
          · have hidx : j.val = j₂.val :=
              (List.Nodup.getElem_inj_iff hNodup_qs₁).mp hu_eq
            exact hj_val_ne hidx.symm
          · have hidx1 : j.val = (j₂.val + 1) % k :=
              (List.Nodup.getElem_inj_iff hNodup_qs₁).mp hu_eq
            have hidx2 : (j.val + 1) % k = j₂.val :=
              (List.Nodup.getElem_inj_iff hNodup_qs₁).mp hv_eq
            have hj_lt : j.val < k := j.isLt
            have hj2_lt : j₂.val < k := j₂.isLt
            by_cases hlt1 : j.val + 1 < k <;> by_cases hlt2 : j₂.val + 1 < k
            · rw [Nat.mod_eq_of_lt hlt2] at hidx1
              rw [Nat.mod_eq_of_lt hlt1] at hidx2
              omega
            · have hk_eq2 : j₂.val + 1 = k := by omega
              rw [hk_eq2, Nat.mod_self] at hidx1
              rw [Nat.mod_eq_of_lt hlt1] at hidx2
              omega
            · have hk_eq1 : j.val + 1 = k := by omega
              rw [Nat.mod_eq_of_lt hlt2] at hidx1
              rw [hk_eq1, Nat.mod_self] at hidx2
              omega
            · omega
          · exact hu₁_ne_v₁ (hu_eq.trans hv_eq.symm)
        have hq_inter : q ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hq_t1, hq_t2⟩
        rw [hSimpInter t₁ ht₁_raw t₂ ht₂_raw, ht₂_def] at hq_inter
        change q ∈ convexHull ℝ (({b₁, u₁, v₁} : Set R3) ∩ ({b₁, u₂, v₂} : Set R3)) at hq_inter
        rcases not_and_or.mp hNotBoth with hu_not | hv_not
        · have hSub_bv : ({b₁, u₁, v₁} : Set R3) ∩ ({b₁, u₂, v₂} : Set R3) ⊆ ({b₁, v₁} : Set R3) := by
            intro x ⟨hx1, hx2⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 ⊢
            rcases hx1 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact False.elim (hu_not hx2)
            · exact Or.inr rfl
          have hq_bv : q ∈ convexHull ℝ ({b₁, v₁} : Set R3) :=
            convexHull_mono hSub_bv hq_inter
          let S₂ : Set R3 := {z : R3 | D₁ ≤ det2D (L_q (z - q)) B₁ - det2D (L_q (z - q)) ê}
          have hSub_S₂ : ({b₁, v₁} : Set R3) ⊆ S₂ := by
            intro z hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl
            · change D₁ ≤ det2D B₁ B₁ - det2D B₁ ê
              dsimp [D₁, det2D]; linarith
            · change D₁ ≤ det2D ê B₁ - det2D ê ê
              dsimp [D₁, det2D]; linarith
          have hConv_S₂ : Convex ℝ S₂ := by
            intro z₁ hz₁ z₂ hz₂ a c ha hc hac
            change D₁ ≤ det2D (L_q ((a • z₁ + c • z₂) - q)) B₁ -
              det2D (L_q ((a • z₁ + c • z₂) - q)) ê
            rw [hAffineSub z₁ z₂ q a c hac, map_add, map_smul, map_smul]
            have hz₁' : D₁ ≤ det2D (L_q (z₁ - q)) B₁ - det2D (L_q (z₁ - q)) ê := hz₁
            have hz₂' : D₁ ≤ det2D (L_q (z₂ - q)) B₁ - det2D (L_q (z₂ - q)) ê := hz₂
            have hlin : det2D (a • L_q (z₁ - q) + c • L_q (z₂ - q)) B₁ -
                det2D (a • L_q (z₁ - q) + c • L_q (z₂ - q)) ê =
                a * (det2D (L_q (z₁ - q)) B₁ - det2D (L_q (z₁ - q)) ê) +
                c * (det2D (L_q (z₂ - q)) B₁ - det2D (L_q (z₂ - q)) ê) := by
              dsimp [det2D]; ring
            rw [hlin]
            have hsum_D : a * D₁ + c * D₁ = D₁ := by linear_combination D₁ * hac
            nlinarith
          have hq_S₂ : D₁ ≤ det2D (L_q (q - q)) B₁ - det2D (L_q (q - q)) ê :=
            convexHull_min hSub_S₂ hConv_S₂ hq_bv
          rw [sub_self, map_zero] at hq_S₂
          dsimp [det2D] at hq_S₂
          linarith
        · have hSub_bu : ({b₁, u₁, v₁} : Set R3) ∩ ({b₁, u₂, v₂} : Set R3) ⊆ ({b₁, u₁} : Set R3) := by
            intro x ⟨hx1, hx2⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 ⊢
            rcases hx1 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (hv_not hx2)
          have hq_bu : q ∈ convexHull ℝ ({b₁, u₁} : Set R3) :=
            convexHull_mono hSub_bu hq_inter
          let S₁ : Set R3 := {z : R3 | D₁ ≤ -det2D (L_q (z - q)) B₁ - det2D (L_q (z - q)) ê}
          have hSub_S₁ : ({b₁, u₁} : Set R3) ⊆ S₁ := by
            intro z hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl
            · change D₁ ≤ -det2D B₁ B₁ - det2D B₁ ê
              dsimp [D₁, det2D]; linarith
            · change D₁ ≤ -det2D (L_q (u₁ - q)) B₁ - det2D (L_q (u₁ - q)) ê
              rw [hL_u₁]
              dsimp [D₁, det2D]; linarith
          have hConv_S₁ : Convex ℝ S₁ := by
            intro z₁ hz₁ z₂ hz₂ a c ha hc hac
            change D₁ ≤ -det2D (L_q ((a • z₁ + c • z₂) - q)) B₁ -
              det2D (L_q ((a • z₁ + c • z₂) - q)) ê
            rw [hAffineSub z₁ z₂ q a c hac, map_add, map_smul, map_smul]
            have hz₁' : D₁ ≤ -det2D (L_q (z₁ - q)) B₁ - det2D (L_q (z₁ - q)) ê := hz₁
            have hz₂' : D₁ ≤ -det2D (L_q (z₂ - q)) B₁ - det2D (L_q (z₂ - q)) ê := hz₂
            have hlin : -det2D (a • L_q (z₁ - q) + c • L_q (z₂ - q)) B₁ -
                det2D (a • L_q (z₁ - q) + c • L_q (z₂ - q)) ê =
                a * (-det2D (L_q (z₁ - q)) B₁ - det2D (L_q (z₁ - q)) ê) +
                c * (-det2D (L_q (z₂ - q)) B₁ - det2D (L_q (z₂ - q)) ê) := by
              dsimp [det2D]; ring
            rw [hlin]
            have hsum_D : a * D₁ + c * D₁ = D₁ := by linear_combination D₁ * hac
            nlinarith
          have hq_S₁ : D₁ ≤ -det2D (L_q (q - q)) B₁ - det2D (L_q (q - q)) ê :=
            convexHull_min hSub_S₁ hConv_S₁ hq_bu
          rw [sub_self, map_zero] at hq_S₁
          dsimp [det2D] at hq_S₁
          linarith

    
    have hSetEq : ({t₂.2.1, t₂.2.2} : Set R3) = {u₁, v₁} :=
      hRimConf s₁ hs₁ j t₂ ht₂_raw ht₂_ne_b₁ hq_t2
    have ht21_in : t₂.2.1 ∈ ({u₁, v₁} : Set R3) := by
      rw [← hSetEq]; simp
    have ht22_in : t₂.2.2 ∈ ({u₁, v₁} : Set R3) := by
      rw [← hSetEq]; simp
    have hu1_in : u₁ ∈ ({t₂.2.1, t₂.2.2} : Set R3) := by
      rw [hSetEq]; simp
    have hv1_in : v₁ ∈ ({t₂.2.1, t₂.2.2} : Set R3) := by
      rw [hSetEq]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht21_in ht22_in hu1_in hv1_in
    have hRevPair : t₂.2.1 = v₁ ∧ t₂.2.2 = u₁ := by
      rcases ht21_in with h1 | h1 <;> rcases ht22_in with h2 | h2
      · exfalso
        rw [h1, h2, or_self] at hv1_in
        exact hu₁_ne_v₁ hv1_in.symm
      · exfalso
        have ht₂_eta : t₂ = (t₂.1, u₁, v₁) := Prod.ext rfl (Prod.ext h1 h2)
        rw [h1, h2] at hDet_t2
        rw [ht₂_eta] at hy_t2
        have hle0 : det2D (L_q (y_pos - q)) ê ≤ 0 :=
          hHalfPlane t₂.1 hDet_t2 y_pos hy_t2
        rw [hy_pos_L] at hle0
        linarith
      · exact ⟨h1, h2⟩
      · exfalso
        rw [h1, h2, or_self] at hu1_in
        exact hu₁_ne_v₁ hu1_in
    unfold annDirEdges
    refine List.mem_flatMap.mpr ⟨t₂, ht₂_raw, ?_⟩
    rw [hRevPair.1, hRevPair.2]
    simp

