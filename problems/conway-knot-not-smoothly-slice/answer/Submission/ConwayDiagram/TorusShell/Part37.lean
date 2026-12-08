import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.TorusShell.Part35
import Submission.ConwayDiagram.TorusShell.Part36

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem wide_mid_paste_and_seed_orientation (hTK : PAOrientedToolkitProp)
    (V_out O_sub : Set R3)
    (σ_ori c δ_sep : ℝ)
    (β_out β_in Φ_col f_ann α_plus α_minus : R3 → R3)
    (M_plus M_minus : Set R3)
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (hc : c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64))
    (hδ_pos : 0 < δ_sep)
    (hδ_le : δ_sep ≤ 1 / 2)
    (hOri_βout : HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out)
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hInj_f : Set.InjOn f_ann annModelMid)
    (hSub_Mp : M_plus ⊆ annSubShell V_out O_sub Φ_col)
    (hSub_Mm : M_minus ⊆ annSubShell V_out O_sub Φ_col)
    (hInter_M : M_plus ∩ M_minus = f_ann '' annModelMid)
    (hPA_p : IsPiecewiseAffineMapOn annPrismMax α_plus)
    (hMaps_p : Set.MapsTo α_plus annPrismMax M_plus)
    (hInj_p : Set.InjOn α_plus annPrismMax)
    (hSeam_p : ∀ u ∈ annPrismMax, u 1 = 1 / 2 → α_plus u = f_ann (BraidClosure.mkR3 (u 0) 0 (u 2)))
    (hOff_p : ∀ u ∈ annPrismMax, u 1 < 1 / 2 → α_plus u ∉ f_ann '' annModelMid)
    (hOut_p : ∀ u ∈ annPrismMax, 231 / 512 ≤ plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) →
      α_plus u = β_out (BraidClosure.mkR3 (u 0) (c + (1 / 64 : ℝ) * (δ_sep * ((1 / 2 - u 1) / 2))) (u 2)))
    (hIn_p : ∀ v ∈ annPrismMax, plTorusDist (BraidClosure.mkR3 (v 0) 0 (v 2)) ≤ 153 / 512 →
      α_plus v = β_in (BraidClosure.mkR3 (v 0) (c + (1 / 64 : ℝ) * (δ_sep * ((1 / 2 - v 1) / 2))) (v 2)))
    (hRad_p : ∀ u ∈ annPrismMax,
      19 / 64 < plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) →
      plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) < 29 / 64 →
      19 / 64 < plTorusDist (Φ_col (α_plus u)) ∧ plTorusDist (Φ_col (α_plus u)) < 29 / 64)
    (hPA_m : IsPiecewiseAffineMapOn annPrismMax α_minus)
    (hMaps_m : Set.MapsTo α_minus annPrismMax M_minus)
    (hInj_m : Set.InjOn α_minus annPrismMax)
    (hSeam_m : ∀ u ∈ annPrismMax, u 1 = 1 / 2 → α_minus u = f_ann (BraidClosure.mkR3 (u 0) 0 (u 2)))
    (hOff_m : ∀ u ∈ annPrismMax, u 1 < 1 / 2 → α_minus u ∉ f_ann '' annModelMid)
    (hOut_m : ∀ u ∈ annPrismMax, 231 / 512 ≤ plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) →
      α_minus u = β_out (BraidClosure.mkR3 (u 0) (c - (1 / 64 : ℝ) * (δ_sep * ((1 / 2 - u 1) / 2))) (u 2)))
    (hIn_m : ∀ v ∈ annPrismMax, plTorusDist (BraidClosure.mkR3 (v 0) 0 (v 2)) ≤ 153 / 512 →
      α_minus v = β_in (BraidClosure.mkR3 (v 0) (c - (1 / 64 : ℝ) * (δ_sep * ((1 / 2 - v 1) / 2))) (v 2)))
    (hRad_m : ∀ u ∈ annPrismMax,
      19 / 64 < plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) →
      plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) < 29 / 64 →
      19 / 64 < plTorusDist (Φ_col (α_minus u)) ∧ plTorusDist (Φ_col (α_minus u)) < 29 / 64) :
    ∃ (α₀ : ℝ) (G_mid : R3 → R3),
      0 < α₀ ∧
      α₀ ≤ 1 / 16 ∧
      HasOrientedPAOn σ_ori annModelWideMid G_mid ∧
      Set.InjOn G_mid annModelWideMid ∧
      G_mid '' annModelWideMid ⊆ annSubShell V_out O_sub Φ_col ∧
      (∀ u ∈ annModelWideMid, plTorusDist u = 29 / 64 →
        G_mid u = β_out (BraidClosure.mkR3 (u 0) (c + α₀ * u 1) (u 2)) ∧
        plTorusDist (Φ_col (G_mid u)) = 29 / 64) ∧
      (∀ v ∈ annModelWideMid, plTorusDist v = 19 / 64 →
        G_mid v = β_in (BraidClosure.mkR3 (v 0) (c + α₀ * v 1) (v 2)) ∧
        plTorusDist (Φ_col (G_mid v)) = 19 / 64) ∧
      (∀ u ∈ annModelWideMid, 19 / 64 < plTorusDist u → plTorusDist u < 29 / 64 →
        19 / 64 < plTorusDist (Φ_col (G_mid u)) ∧ plTorusDist (Φ_col (G_mid u)) < 29 / 64) :=
by
  classical
  let _ := hInj_f
  let _ := hOff_p

  
  have hMk : ∀ a b d : ℝ,
      (BraidClosure.mkR3 a b d) 0 = a ∧
      (BraidClosure.mkR3 a b d) 1 = b ∧
      (BraidClosure.mkR3 a b d) 2 = d := by
    intro a b d
    simp [BraidClosure.mkR3]
  have hInnerMk : ∀ (a b d : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b d) x = a * x 0 + b * x 1 + d * x 2 := by
    intro a b d x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_inner : ∀ v : R3, Continuous (fun x : R3 => inner ℝ v x) := by
    intro v
    have hEq : (fun x : R3 => inner ℝ v x) =
        fun x : R3 => v 0 * x 0 + v 1 * x 1 + v 2 * x 2 := by
      ext x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [hEq]
    exact (((continuous_const.mul (hCont_coord 0)).add
      (continuous_const.mul (hCont_coord 1))).add
      (continuous_const.mul (hCont_coord 2)))

  let ρ_ann : R3 → ℝ := fun x => max (|x 0 - 2|) (|x 2|)
  have hCont_rad : Continuous ρ_ann :=
    (((hCont_coord 0).sub continuous_const).abs).max (hCont_coord 2).abs

  have hDist_indep : ∀ x : R3, |x 0 - 2| ≤ 1 / 2 → |x 1| ≤ 5 / 16 →
      0 ≤ x 0 ∧ plTorusDist x = ρ_ann x := by
    intro x hx0 hx1
    have hx0_lo : 3 / 2 ≤ x 0 := by linarith [(abs_le.mp hx0).1]
    have hx0_nonneg : 0 ≤ x 0 := by linarith
    have hx0_abs : |x 0| = x 0 := abs_of_nonneg hx0_nonneg
    have hmax01 : max (|x 0|) (|x 1|) = x 0 := by
      rw [hx0_abs]
      exact max_eq_left (by linarith)
    refine ⟨hx0_nonneg, ?_⟩
    dsimp only [plTorusDist, ρ_ann]
    rw [hmax01]

  have hWideMid_iff : ∀ u : R3,
      u ∈ annModelWideMid ↔ 19 / 64 ≤ ρ_ann u ∧ ρ_ann u ≤ 29 / 64 ∧ |u 1| ≤ 5 / 16 := by
    intro u
    constructor
    · rintro ⟨⟨_, hu0_nonneg, hu1_le⟩, h19, h29⟩
      have hM_sub : |max (|u 0|) (|u 1|) - 2| ≤ 29 / 64 :=
        le_trans (le_max_left _ _) h29
      have hM_lo : 99 / 64 ≤ max (|u 0|) (|u 1|) := by
        linarith [(abs_le.mp hM_sub).1]
      have hmax_eq : max (|u 0|) (|u 1|) = u 0 := by
        rcases max_choice (|u 0|) (|u 1|) with h0 | h1
        · rw [h0, abs_of_nonneg hu0_nonneg]
        · exfalso; linarith
      have hdist_eq : plTorusDist u = ρ_ann u := by
        dsimp only [plTorusDist, ρ_ann]
        rw [hmax_eq]
      rw [hdist_eq] at h19 h29
      exact ⟨h19, h29, hu1_le⟩
    · rintro ⟨h19, h29, hu1_le⟩
      have hu0_sub : |u 0 - 2| ≤ 1 / 2 :=
        le_trans (le_max_left (|u 0 - 2|) (|u 2|)) (le_trans h29 (by norm_num))
      obtain ⟨hu0_nonneg, hdist_eq⟩ := hDist_indep u hu0_sub hu1_le
      refine ⟨⟨⟨?_, ?_⟩, hu0_nonneg, hu1_le⟩, ?_, ?_⟩
      · change 1 / 4 ≤ plTorusDist u; rw [hdist_eq]; linarith
      · change plTorusDist u ≤ 1 / 2; rw [hdist_eq]; linarith
      · rw [hdist_eq]; exact h19
      · rw [hdist_eq]; exact h29

  have hProj_Mid : ∀ u ∈ annModelWideMid,
      BraidClosure.mkR3 (u 0) 0 (u 2) ∈ annModelMid ∧
      plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) = plTorusDist u ∧
      plTorusDist u = ρ_ann u := by
    intro u hu
    obtain ⟨h19, h29, hu1_le⟩ := (hWideMid_iff u).mp hu
    have hu0_sub : |u 0 - 2| ≤ 1 / 2 :=
      le_trans (le_max_left (|u 0 - 2|) (|u 2|)) (le_trans h29 (by norm_num))
    obtain ⟨_, hdist_u⟩ := hDist_indep u hu0_sub hu1_le
    let u₀ : R3 := BraidClosure.mkR3 (u 0) 0 (u 2)
    have hu₀_0 : u₀ 0 = u 0 := (hMk _ _ _).1
    have hu₀_1 : u₀ 1 = 0 := (hMk _ _ _).2.1
    have hu₀_2 : u₀ 2 = u 2 := (hMk _ _ _).2.2
    have hρ_eq : ρ_ann u₀ = ρ_ann u := by
      dsimp only [ρ_ann]
      rw [hu₀_0, hu₀_2]
    obtain ⟨hu₀0_nonneg, hdist_u₀⟩ := hDist_indep u₀
      (by rw [hu₀_0]; exact hu0_sub)
      (by rw [hu₀_1]; norm_num)
    rw [hρ_eq] at hdist_u₀
    refine ⟨⟨⟨⟨by change 1 / 4 ≤ plTorusDist u₀; rw [hdist_u₀]; linarith,
               by change plTorusDist u₀ ≤ 1 / 2; rw [hdist_u₀]; linarith⟩,
      hu₀0_nonneg, by rw [hu₀_1]; norm_num⟩,
      by rw [hdist_u₀]; exact h19,
      by rw [hdist_u₀]; exact h29, hu₀_1⟩,
      by rw [hdist_u₀, hdist_u], hdist_u⟩

  
  let L_mid : ℝ → R3 →ₗ[ℝ] R3 := fun a => {
    toFun := fun u => BraidClosure.mkR3 (u 0) (a * u 1) (u 2)
    map_add' := fun u v => by
      ext i
      fin_cases i
      · simp [BraidClosure.mkR3]
      · simp [BraidClosure.mkR3]; ring
      · simp [BraidClosure.mkR3]
    map_smul' := fun r u => by
      ext i
      fin_cases i
      · simp [BraidClosure.mkR3]
      · simp [BraidClosure.mkR3]; ring
      · simp [BraidClosure.mkR3]
  }
  let T_mid : ℝ → ℝ → R3 →ᵃ[ℝ] R3 := fun a b => {
    toFun := fun u => BraidClosure.mkR3 (u 0) (b + a * u 1) (u 2)
    linear := L_mid a
    map_vadd' := fun p v => by
      ext i
      fin_cases i
      · simp [L_mid, vadd_eq_add, BraidClosure.mkR3]
      · simp [L_mid, vadd_eq_add, BraidClosure.mkR3]; ring
      · simp [L_mid, vadd_eq_add, BraidClosure.mkR3]
  }
  have hT_apply : ∀ (a b : ℝ) (u : R3),
      T_mid a b u = BraidClosure.mkR3 (u 0) (b + a * u 1) (u 2) :=
    fun _ _ _ => rfl
  have hCont_T : ∀ a b : ℝ, Continuous (T_mid a b) :=
    fun a b => (T_mid a b).continuous_of_finiteDimensional
  have hInv_T : ∀ {a : ℝ} (b : ℝ), a ≠ 0 →
      (∀ u : R3, T_mid a⁻¹ (-a⁻¹ * b) (T_mid a b u) = u) ∧
      (∀ w : R3, T_mid a b (T_mid a⁻¹ (-a⁻¹ * b) w) = w) := by
    intro a b ha
    constructor
    · intro u
      ext i
      fin_cases i
      · change (T_mid a⁻¹ (-a⁻¹ * b) (T_mid a b u)) 0 = u 0
        rw [hT_apply, hT_apply, (hMk _ _ _).1, (hMk _ _ _).1]
      · change (T_mid a⁻¹ (-a⁻¹ * b) (T_mid a b u)) 1 = u 1
        rw [hT_apply, hT_apply, (hMk _ _ _).2.1, (hMk _ _ _).2.1]
        field_simp [ha]
        ring
      · change (T_mid a⁻¹ (-a⁻¹ * b) (T_mid a b u)) 2 = u 2
        rw [hT_apply, hT_apply, (hMk _ _ _).2.2, (hMk _ _ _).2.2]
    · intro w
      ext i
      fin_cases i
      · change (T_mid a b (T_mid a⁻¹ (-a⁻¹ * b) w)) 0 = w 0
        rw [hT_apply, hT_apply, (hMk _ _ _).1, (hMk _ _ _).1]
      · change (T_mid a b (T_mid a⁻¹ (-a⁻¹ * b) w)) 1 = w 1
        rw [hT_apply, hT_apply, (hMk _ _ _).2.1, (hMk _ _ _).2.1]
        field_simp [ha]
        ring
      · change (T_mid a b (T_mid a⁻¹ (-a⁻¹ * b) w)) 2 = w 2
        rw [hT_apply, hT_apply, (hMk _ _ _).2.2, (hMk _ _ _).2.2]
  have hInj_T : ∀ {a : ℝ} (b : ℝ), a ≠ 0 → Function.Injective (T_mid a b) :=
    fun b ha => Function.LeftInverse.injective (hInv_T b ha).1
  have hDet_L : ∀ a : ℝ, LinearMap.det (L_mid a) = a := by
    intro a
    let b_std : Module.Basis (Fin 3) ℝ R3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b_std (L_mid a)]
    let M := LinearMap.toMatrix b_std b_std (L_mid a)
    change M.det = a
    have hSingle : ∀ k m : Fin 3,
        (EuclideanSpace.single m (1 : ℝ)) k = if k = m then 1 else 0 := by
      intro k m
      simp [EuclideanSpace.single]
    have hM : ∀ i j : Fin 3, M i j = (L_mid a (EuclideanSpace.single j (1 : ℝ))) i := by
      intro i j
      simp [M, b_std, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr]
    have hL_apply : ∀ (u : R3), L_mid a u = BraidClosure.mkR3 (u 0) (a * u 1) (u 2) :=
      fun _ => rfl
    rw [Matrix.det_fin_three]
    simp only [hM, hL_apply, (hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2, hSingle]
    norm_num

  
  have hOppHalfDisj : ∀ {A B : Set R3} (v : R3) (d : ℝ),
      v ≠ 0 →
      (∀ x ∈ A, inner ℝ v x ≤ d) →
      (∀ x ∈ B, d ≤ inner ℝ v x) →
      Disjoint (interior A) (interior B) := by
    intro A B v d hv hA hB
    rw [Set.disjoint_left]
    intro x hxA hxB
    obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hxA
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hv_inner_pos : 0 < inner ℝ v v := by
      rw [real_inner_self_eq_norm_sq]
      positivity
    let s : ℝ := r / (2 * (‖v‖ + 1))
    have hs_pos : 0 < s := by
      dsimp only [s]
      positivity
    have hInBall : x + s • v ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (le_of_lt hs_pos)]
      have hlt1 : s * ‖v‖ < s * (‖v‖ + 1) :=
        mul_lt_mul_of_pos_left (by linarith) hs_pos
      have heq2 : s * (‖v‖ + 1) = r / 2 := by
        dsimp only [s]
        have hne : ‖v‖ + 1 ≠ 0 := by linarith
        field_simp [hne]
      linarith
    have hle_d : inner ℝ v (x + s • v) ≤ d := hA _ (interior_subset (hBall hInBall))
    rw [inner_add_right, inner_smul_right] at hle_d
    have hge_d : d ≤ inner ℝ v x := hB x (interior_subset hxB)
    have hsv_pos : 0 < s * inner ℝ v v := mul_pos hs_pos hv_inner_pos
    linarith

  have hClosed_cell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (hCont_inner p.1) continuous_const).inter ih

  have hConv_cell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hOpen_strict : ∀ H : PolyCell3, IsOpen {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} := by
    intro H
    induction H with
    | nil =>
      have hEq : {x : R3 | ∀ p ∈ ([] : PolyCell3), inner ℝ p.1 x < p.2} = Set.univ := by
        ext x; simp
      rw [hEq]; exact isOpen_univ
    | cons p ps ih =>
      have hEq : {x : R3 | ∀ q ∈ p :: ps, inner ℝ q.1 x < q.2} =
          {x : R3 | inner ℝ p.1 x < p.2} ∩ {x : R3 | ∀ q ∈ ps, inner ℝ q.1 x < q.2} := by
        ext x; simp
      rw [hEq]
      exact (isOpen_lt (hCont_inner p.1) continuous_const).inter ih

  have hStrict_in_int : ∀ (H : PolyCell3) (x₀ : R3),
      (∀ p ∈ H, inner ℝ p.1 x₀ < p.2) → x₀ ∈ interior (polyCellSet H) := by
    intro H x₀ hx₀
    exact mem_interior.mpr
      ⟨{x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2},
       fun _ hx p hp => le_of_lt (hx p hp),
       hOpen_strict H,
       hx₀⟩

  let S_slab : ℝ → ℝ → Set R3 := fun t₁ t₂ =>
    {u : R3 | 19 / 64 ≤ ρ_ann u ∧ ρ_ann u ≤ 29 / 64 ∧ t₁ ≤ u 1 ∧ u 1 ≤ t₂}
  have hClosed_slab : ∀ t₁ t₂ : ℝ, IsClosed (S_slab t₁ t₂) := fun t₁ t₂ =>
    (isClosed_le continuous_const hCont_rad).inter
      ((isClosed_le hCont_rad continuous_const).inter
        ((isClosed_le continuous_const (hCont_coord 1)).inter
          (isClosed_le (hCont_coord 1) continuous_const)))

  have hSlabPart : ∀ (t₁ t₂ : ℝ), t₁ < t₂ →
      ∃ cells : List PolyCell3, IsPolyCellPartition (S_slab t₁ t₂) cells := by
    intro t₁ t₂ ht
    let H_E : PolyCell3 :=
      [(BraidClosure.mkR3 1 0 0, 157 / 64),
       (BraidClosure.mkR3 (-1) 0 0, -(147 / 64)),
       (BraidClosure.mkR3 (-1) 0 1, -2),
       (BraidClosure.mkR3 (-1) 0 (-1), -2),
       (BraidClosure.mkR3 0 1 0, t₂),
       (BraidClosure.mkR3 0 (-1) 0, -t₁)]
    let H_W : PolyCell3 :=
      [(BraidClosure.mkR3 1 0 0, 109 / 64),
       (BraidClosure.mkR3 (-1) 0 0, -(99 / 64)),
       (BraidClosure.mkR3 1 0 1, 2),
       (BraidClosure.mkR3 1 0 (-1), 2),
       (BraidClosure.mkR3 0 1 0, t₂),
       (BraidClosure.mkR3 0 (-1) 0, -t₁)]
    let H_N : PolyCell3 :=
      [(BraidClosure.mkR3 0 0 1, 29 / 64),
       (BraidClosure.mkR3 0 0 (-1), -(19 / 64)),
       (BraidClosure.mkR3 1 0 (-1), 2),
       (BraidClosure.mkR3 (-1) 0 (-1), -2),
       (BraidClosure.mkR3 0 1 0, t₂),
       (BraidClosure.mkR3 0 (-1) 0, -t₁)]
    let H_S : PolyCell3 :=
      [(BraidClosure.mkR3 0 0 1, -(19 / 64)),
       (BraidClosure.mkR3 0 0 (-1), 29 / 64),
       (BraidClosure.mkR3 1 0 1, 2),
       (BraidClosure.mkR3 (-1) 0 1, -2),
       (BraidClosure.mkR3 0 1 0, t₂),
       (BraidClosure.mkR3 0 (-1) 0, -t₁)]
    have hMem_E : ∀ x : R3, x ∈ polyCellSet H_E ↔
        x 0 ≤ 157 / 64 ∧ 147 / 64 ≤ x 0 ∧ x 2 ≤ x 0 - 2 ∧ -(x 0 - 2) ≤ x 2 ∧
        t₁ ≤ x 1 ∧ x 1 ≤ t₂ := by
      intro x
      simp only [polyCellSet, H_E, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, hInnerMk]
      constructor <;> intro h <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hMem_W : ∀ x : R3, x ∈ polyCellSet H_W ↔
        x 0 ≤ 109 / 64 ∧ 99 / 64 ≤ x 0 ∧ x 2 ≤ 2 - x 0 ∧ -(2 - x 0) ≤ x 2 ∧
        t₁ ≤ x 1 ∧ x 1 ≤ t₂ := by
      intro x
      simp only [polyCellSet, H_W, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, hInnerMk]
      constructor <;> intro h <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hMem_N : ∀ x : R3, x ∈ polyCellSet H_N ↔
        x 2 ≤ 29 / 64 ∧ 19 / 64 ≤ x 2 ∧ x 0 - 2 ≤ x 2 ∧ -(x 2) ≤ x 0 - 2 ∧
        t₁ ≤ x 1 ∧ x 1 ≤ t₂ := by
      intro x
      simp only [polyCellSet, H_N, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, hInnerMk]
      constructor <;> intro h <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hMem_S : ∀ x : R3, x ∈ polyCellSet H_S ↔
        x 2 ≤ -(19 / 64) ∧ -(29 / 64) ≤ x 2 ∧ x 0 - 2 ≤ -x 2 ∧ x 2 ≤ x 0 - 2 ∧
        t₁ ≤ x 1 ∧ x 1 ≤ t₂ := by
      intro x
      simp only [polyCellSet, H_S, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, hInnerMk]
      constructor <;> intro h <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

    let m : ℝ := (t₁ + t₂) / 2
    have hm1 : t₁ < m := by dsimp only [m]; linarith
    have hm2 : m < t₂ := by dsimp only [m]; linarith
    have hNe_E : (interior (polyCellSet H_E)).Nonempty := by
      refine ⟨BraidClosure.mkR3 (19 / 8) m 0, hStrict_in_int H_E _ ?_⟩
      simp only [H_E, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        hInnerMk, (hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2]
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith, by linarith⟩
    have hNe_W : (interior (polyCellSet H_W)).Nonempty := by
      refine ⟨BraidClosure.mkR3 (13 / 8) m 0, hStrict_in_int H_W _ ?_⟩
      simp only [H_W, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        hInnerMk, (hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2]
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith, by linarith⟩
    have hNe_N : (interior (polyCellSet H_N)).Nonempty := by
      refine ⟨BraidClosure.mkR3 2 m (3 / 8), hStrict_in_int H_N _ ?_⟩
      simp only [H_N, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        hInnerMk, (hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2]
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith, by linarith⟩
    have hNe_S : (interior (polyCellSet H_S)).Nonempty := by
      refine ⟨BraidClosure.mkR3 2 m (-(3 / 8)), hStrict_in_int H_S _ ?_⟩
      simp only [H_S, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        hInnerMk, (hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2]
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith, by linarith⟩

    have hDisj_EW : Disjoint (interior (polyCellSet H_E)) (interior (polyCellSet H_W)) := by
      rw [Set.disjoint_left]
      intro x hxE hxW
      have hE := (hMem_E x).mp (interior_subset hxE)
      have hW := (hMem_W x).mp (interior_subset hxW)
      linarith
    have hDisj_NS : Disjoint (interior (polyCellSet H_N)) (interior (polyCellSet H_S)) := by
      rw [Set.disjoint_left]
      intro x hxN hxS
      have hN := (hMem_N x).mp (interior_subset hxN)
      have hS := (hMem_S x).mp (interior_subset hxS)
      linarith
    have hDisj_EN : Disjoint (interior (polyCellSet H_E)) (interior (polyCellSet H_N)) := by
      refine hOppHalfDisj (BraidClosure.mkR3 (-1) 0 1) (-2) ?_ ?_ ?_
      · intro h0
        have h1 : (BraidClosure.mkR3 (-1) 0 1) 0 = (0 : R3) 0 := congrArg (fun v : R3 => v 0) h0
        rw [(hMk _ _ _).1] at h1
        norm_num at h1
      · intro x hx
        rw [hInnerMk]; linarith [((hMem_E x).mp hx).2.2.1]
      · intro x hx
        rw [hInnerMk]; linarith [((hMem_N x).mp hx).2.2.1]
    have hDisj_ES : Disjoint (interior (polyCellSet H_E)) (interior (polyCellSet H_S)) := by
      refine hOppHalfDisj (BraidClosure.mkR3 (-1) 0 (-1)) (-2) ?_ ?_ ?_
      · intro h0
        have h1 : (BraidClosure.mkR3 (-1) 0 (-1)) 0 = (0 : R3) 0 := congrArg (fun v : R3 => v 0) h0
        rw [(hMk _ _ _).1] at h1
        norm_num at h1
      · intro x hx
        rw [hInnerMk]; linarith [((hMem_E x).mp hx).2.2.2.1]
      · intro x hx
        rw [hInnerMk]; linarith [((hMem_S x).mp hx).2.2.1]
    have hDisj_WN : Disjoint (interior (polyCellSet H_W)) (interior (polyCellSet H_N)) := by
      refine hOppHalfDisj (BraidClosure.mkR3 1 0 1) 2 ?_ ?_ ?_
      · intro h0
        have h1 : (BraidClosure.mkR3 1 0 1) 0 = (0 : R3) 0 := congrArg (fun v : R3 => v 0) h0
        rw [(hMk _ _ _).1] at h1
        norm_num at h1
      · intro x hx
        rw [hInnerMk]; linarith [((hMem_W x).mp hx).2.2.1]
      · intro x hx
        rw [hInnerMk]; linarith [((hMem_N x).mp hx).2.2.2.1]
    have hDisj_WS : Disjoint (interior (polyCellSet H_W)) (interior (polyCellSet H_S)) := by
      refine hOppHalfDisj (BraidClosure.mkR3 1 0 (-1)) 2 ?_ ?_ ?_
      · intro h0
        have h1 : (BraidClosure.mkR3 1 0 (-1)) 0 = (0 : R3) 0 := congrArg (fun v : R3 => v 0) h0
        rw [(hMk _ _ _).1] at h1
        norm_num at h1
      · intro x hx
        rw [hInnerMk]; linarith [((hMem_W x).mp hx).2.2.2.1]
      · intro x hx
        rw [hInnerMk]; linarith [((hMem_S x).mp hx).2.2.2.1]

    refine ⟨[H_E, H_W, H_N, H_S], ?_, ?_, ?_⟩
    · intro H hH
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      rcases hH with rfl | rfl | rfl | rfl
      · exact hNe_E
      · exact hNe_W
      · exact hNe_N
      · exact hNe_S
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hDisj_EW
      · exact hDisj_EN
      · exact hDisj_ES
      · exact hDisj_EW.symm
      · exact absurd rfl hij
      · exact hDisj_WN
      · exact hDisj_WS
      · exact hDisj_EN.symm
      · exact hDisj_WN.symm
      · exact absurd rfl hij
      · exact hDisj_NS
      · exact hDisj_ES.symm
      · exact hDisj_WS.symm
      · exact hDisj_NS.symm
      · exact absurd rfl hij
    · ext x
      simp only [S_slab, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left, hMem_E, hMem_W, hMem_N, hMem_S]
      constructor
      · rintro ⟨h19, h29, ht1, ht2⟩
        rcases le_total (|x 2|) (|x 0 - 2|) with h20 | h02
        · have hmax : ρ_ann x = |x 0 - 2| := max_eq_left h20
          rw [hmax] at h19 h29
          rcases le_total 2 (x 0) with hx0_ge | hx0_le
          · have habs0 : |x 0 - 2| = x 0 - 2 := abs_of_nonneg (by linarith)
            rw [habs0] at h19 h29 h20
            rcases abs_le.mp h20 with ⟨h2_lo, h2_hi⟩
            exact Or.inl ⟨by linarith, by linarith, h2_hi, h2_lo, ht1, ht2⟩
          · have habs0 : |x 0 - 2| = 2 - x 0 := by
              rw [← abs_neg, show -(x 0 - 2) = 2 - x 0 by ring]
              exact abs_of_nonneg (by linarith)
            rw [habs0] at h19 h29 h20
            rcases abs_le.mp h20 with ⟨h2_lo, h2_hi⟩
            exact Or.inr (Or.inl ⟨by linarith, by linarith, h2_hi, h2_lo, ht1, ht2⟩)
        · have hmax : ρ_ann x = |x 2| := max_eq_right h02
          rw [hmax] at h19 h29
          rcases le_total 0 (x 2) with hx2_ge | hx2_le
          · have habs2 : |x 2| = x 2 := abs_of_nonneg hx2_ge
            rw [habs2] at h19 h29 h02
            rcases abs_le.mp h02 with ⟨h0_lo, h0_hi⟩
            exact Or.inr (Or.inr (Or.inl ⟨h29, h19, h0_hi, h0_lo, ht1, ht2⟩))
          · have habs2 : |x 2| = -x 2 := abs_of_nonpos hx2_le
            rw [habs2] at h19 h29 h02
            rcases abs_le.mp h02 with ⟨h0_lo, h0_hi⟩
            exact Or.inr (Or.inr (Or.inr
              ⟨by linarith, by linarith, h0_hi, by linarith, ht1, ht2⟩))
      · rintro (hE | hW | hN | hS)
        · rcases hE with ⟨h0_hi, h0_lo, h2_hi, h2_lo, ht1, ht2⟩
          have habs0 : |x 0 - 2| = x 0 - 2 := abs_of_nonneg (by linarith)
          have habs2 : |x 2| ≤ |x 0 - 2| := by
            rw [habs0]; exact abs_le.mpr ⟨h2_lo, h2_hi⟩
          have hmax : ρ_ann x = x 0 - 2 := by
            dsimp only [ρ_ann]; rw [max_eq_left habs2, habs0]
          rw [hmax]
          exact ⟨by linarith, by linarith, ht1, ht2⟩
        · rcases hW with ⟨h0_hi, h0_lo, h2_hi, h2_lo, ht1, ht2⟩
          have habs0 : |x 0 - 2| = 2 - x 0 := by
            rw [← abs_neg, show -(x 0 - 2) = 2 - x 0 by ring]
            exact abs_of_nonneg (by linarith)
          have habs2 : |x 2| ≤ |x 0 - 2| := by
            rw [habs0]; exact abs_le.mpr ⟨h2_lo, h2_hi⟩
          have hmax : ρ_ann x = 2 - x 0 := by
            dsimp only [ρ_ann]; rw [max_eq_left habs2, habs0]
          rw [hmax]
          exact ⟨by linarith, by linarith, ht1, ht2⟩
        · rcases hN with ⟨h2_hi, h2_lo, h0_hi, h0_lo, ht1, ht2⟩
          have habs2 : |x 2| = x 2 := abs_of_nonneg (by linarith)
          have habs0 : |x 0 - 2| ≤ |x 2| := by
            rw [habs2]; exact abs_le.mpr ⟨h0_lo, h0_hi⟩
          have hmax : ρ_ann x = x 2 := by
            dsimp only [ρ_ann]; rw [max_eq_right habs0, habs2]
          rw [hmax]
          exact ⟨h2_lo, h2_hi, ht1, ht2⟩
        · rcases hS with ⟨h2_hi, h2_lo, h0_hi, h0_lo, ht1, ht2⟩
          have habs2 : |x 2| = -x 2 := abs_of_nonpos (by linarith)
          have habs0 : |x 0 - 2| ≤ |x 2| := by
            rw [habs2]; exact abs_le.mpr ⟨by linarith, h0_hi⟩
          have hmax : ρ_ann x = -x 2 := by
            dsimp only [ρ_ann]; rw [max_eq_right habs0, habs2]
          rw [hmax]
          exact ⟨by linarith, by linarith, ht1, ht2⟩

  
  let α₀ : ℝ := (1 / 80 : ℝ) * δ_sep
  have hα₀_pos : 0 < α₀ := by dsimp only [α₀]; linarith
  have hα₀_le : α₀ ≤ 1 / 16 := by dsimp only [α₀]; linarith
  let ψ_p : R3 →ᵃ[ℝ] R3 := T_mid (-(8 / 5 : ℝ)) (1 / 2)
  let ψ_m : R3 →ᵃ[ℝ] R3 := T_mid (8 / 5 : ℝ) (1 / 2)
  let G_mid : R3 → R3 := fun u =>
    if 0 ≤ u 1 then α_plus (ψ_p u) else α_minus (ψ_m u)

  let X_p : Set R3 := {u : R3 | u ∈ annModelWideMid ∧ 0 ≤ u 1}
  let X_m : Set R3 := {u : R3 | u ∈ annModelWideMid ∧ u 1 ≤ 0}
  have hXp_eq : X_p = S_slab 0 (5 / 16) := by
    ext u
    simp only [X_p, S_slab, Set.mem_ofPred_eq, hWideMid_iff, abs_le]
    constructor
    · rintro ⟨⟨h19, h29, _, hu1_hi⟩, hu1_lo⟩
      exact ⟨h19, h29, hu1_lo, hu1_hi⟩
    · rintro ⟨h19, h29, hu1_lo, hu1_hi⟩
      exact ⟨⟨h19, h29, by linarith, hu1_hi⟩, hu1_lo⟩
  have hXm_eq : X_m = S_slab (-(5 / 16)) 0 := by
    ext u
    simp only [X_m, S_slab, Set.mem_ofPred_eq, hWideMid_iff, abs_le]
    constructor
    · rintro ⟨⟨h19, h29, hu1_lo, _⟩, hu1_hi⟩
      exact ⟨h19, h29, hu1_lo, hu1_hi⟩
    · rintro ⟨h19, h29, hu1_lo, hu1_hi⟩
      exact ⟨⟨h19, h29, hu1_lo, by linarith⟩, hu1_hi⟩
  have hUnion_X : X_p ∪ X_m = annModelWideMid := by
    ext u
    simp only [X_p, X_m, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hu
      rcases le_total 0 (u 1) with hpos | hneg
      · exact Or.inl ⟨hu, hpos⟩
      · exact Or.inr ⟨hu, hneg⟩
  have hClosed_Xp : IsClosed X_p := hXp_eq ▸ hClosed_slab 0 (5 / 16)
  have hClosed_Xm : IsClosed X_m := hXm_eq ▸ hClosed_slab (-(5 / 16)) 0
  have hDisj_Xp_Xm : Disjoint (interior X_p) (interior X_m) := by
    refine hOppHalfDisj (BraidClosure.mkR3 0 (-1) 0) 0 ?_ ?_ ?_
    · intro h0
      have h1 : (BraidClosure.mkR3 0 (-1) 0) 1 = (0 : R3) 1 := congrArg (fun v : R3 => v 1) h0
      rw [(hMk _ _ _).2.1] at h1
      norm_num at h1
    · intro x hx
      rw [hInnerMk]; linarith [hx.2]
    · intro x hx
      rw [hInnerMk]; linarith [hx.2]

  have hMaps_ψp : Set.MapsTo ψ_p X_p annPrismMax := by
    rintro u ⟨hu, hu1_nonneg⟩
    have hu1_hi : u 1 ≤ 5 / 16 := (abs_le.mp ((hWideMid_iff u).mp hu).2.2).2
    have h0 : (ψ_p u) 0 = u 0 := (hMk _ _ _).1
    have h1 : (ψ_p u) 1 = 1 / 2 + (-(8 / 5 : ℝ)) * u 1 := (hMk _ _ _).2.1
    have h2 : (ψ_p u) 2 = u 2 := (hMk _ _ _).2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [h0, h2]; exact (hProj_Mid u hu).1
    · rw [h1]; linarith
    · rw [h1]; linarith
  have hMaps_ψm : Set.MapsTo ψ_m X_m annPrismMax := by
    rintro u ⟨hu, hu1_nonpos⟩
    have hu1_lo : -(5 / 16 : ℝ) ≤ u 1 := (abs_le.mp ((hWideMid_iff u).mp hu).2.2).1
    have h0 : (ψ_m u) 0 = u 0 := (hMk _ _ _).1
    have h1 : (ψ_m u) 1 = 1 / 2 + (8 / 5 : ℝ) * u 1 := (hMk _ _ _).2.1
    have h2 : (ψ_m u) 2 = u 2 := (hMk _ _ _).2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [h0, h2]; exact (hProj_Mid u hu).1
    · rw [h1]; linarith
    · rw [h1]; linarith

  obtain ⟨cells_p, hPart_Xp⟩ := hXp_eq ▸ hSlabPart 0 (5 / 16) (by norm_num)
  obtain ⟨cells_m, hPart_Xm⟩ := hXm_eq ▸ hSlabPart (-(5 / 16)) 0 (by norm_num)
  have hPA_ψp : IsPiecewiseAffineMapOn X_p ψ_p :=
    ⟨(hCont_T _ _).continuousOn, cells_p, hPart_Xp, fun _ _ => ⟨ψ_p, Set.eqOn_refl _ _⟩⟩
  have hPA_ψm : IsPiecewiseAffineMapOn X_m ψ_m :=
    ⟨(hCont_T _ _).continuousOn, cells_m, hPart_Xm, fun _ _ => ⟨ψ_m, Set.eqOn_refl _ _⟩⟩
  have hPA_comp_p : IsPiecewiseAffineMapOn X_p (fun u => α_plus (ψ_p u)) :=
    hTK.1 X_p annPrismMax ψ_p α_plus hPA_ψp hMaps_ψp hPA_p
  have hPA_comp_m : IsPiecewiseAffineMapOn X_m (fun u => α_minus (ψ_m u)) :=
    hTK.1 X_m annPrismMax ψ_m α_minus hPA_ψm hMaps_ψm hPA_m

  have hEqOn_Gp : Set.EqOn G_mid (fun u => α_plus (ψ_p u)) X_p := by
    rintro u ⟨_, hu1⟩
    dsimp only [G_mid]
    simp only [hu1, ↓reduceIte]
  have hEqOn_Gm : Set.EqOn G_mid (fun u => α_minus (ψ_m u)) X_m := by
    rintro u ⟨hu, hu1⟩
    rcases lt_or_eq_of_le hu1 with hlt | heq
    · have hnot : ¬ (0 ≤ u 1) := not_le.mpr hlt
      dsimp only [G_mid]
      simp only [hnot, ↓reduceIte]
    · have h0_le : 0 ≤ u 1 := le_of_eq heq.symm
      dsimp only [G_mid]
      simp only [h0_le, ↓reduceIte]
      have hψp_mem : ψ_p u ∈ annPrismMax := hMaps_ψp ⟨hu, h0_le⟩
      have hψm_mem : ψ_m u ∈ annPrismMax := hMaps_ψm ⟨hu, hu1⟩
      have hψp_1 : (ψ_p u) 1 = 1 / 2 := by
        change (BraidClosure.mkR3 (u 0) (1 / 2 + (-(8 / 5 : ℝ)) * u 1) (u 2)) 1 = 1 / 2
        rw [(hMk _ _ _).2.1, heq]; ring
      have hψm_1 : (ψ_m u) 1 = 1 / 2 := by
        change (BraidClosure.mkR3 (u 0) (1 / 2 + (8 / 5 : ℝ) * u 1) (u 2)) 1 = 1 / 2
        rw [(hMk _ _ _).2.1, heq]; ring
      rw [hSeam_p (ψ_p u) hψp_mem hψp_1, hSeam_m (ψ_m u) hψm_mem hψm_1]
      have hp0 : (ψ_p u) 0 = u 0 := (hMk _ _ _).1
      have hp2 : (ψ_p u) 2 = u 2 := (hMk _ _ _).2.2
      have hm0 : (ψ_m u) 0 = u 0 := (hMk _ _ _).1
      have hm2 : (ψ_m u) 2 = u 2 := (hMk _ _ _).2.2
      rw [hp0, hp2, hm0, hm2]

  have hPA_Gmid : IsPiecewiseAffineMapOn annModelWideMid G_mid := by
    rw [← hUnion_X]
    exact hTK.2.1 X_p X_m G_mid (fun u => α_plus (ψ_p u)) (fun u => α_minus (ψ_m u))
      hClosed_Xp hClosed_Xm hDisj_Xp_Xm hPA_comp_p hPA_comp_m hEqOn_Gp hEqOn_Gm

  have hInj_Gmid : Set.InjOn G_mid annModelWideMid := by
    intro u₁ hu₁ u₂ hu₂ hGeq
    by_cases h1 : 0 ≤ u₁ 1 <;> by_cases h2 : 0 ≤ u₂ 1
    · dsimp only [G_mid] at hGeq
      simp only [h1, h2, ↓reduceIte] at hGeq
      have hψeq : ψ_p u₁ = ψ_p u₂ :=
        hInj_p (hMaps_ψp ⟨hu₁, h1⟩) (hMaps_ψp ⟨hu₂, h2⟩) hGeq
      exact hInj_T (1 / 2) (by norm_num : (-(8 / 5 : ℝ)) ≠ 0) hψeq
    · exfalso
      have hu₂_lt : u₂ 1 < 0 := not_le.mp h2
      dsimp only [G_mid] at hGeq
      simp only [h1, h2, ↓reduceIte] at hGeq
      have hInMp : α_minus (ψ_m u₂) ∈ M_plus :=
        hGeq ▸ hMaps_p (hMaps_ψp ⟨hu₁, h1⟩)
      have hInMm : α_minus (ψ_m u₂) ∈ M_minus :=
        hMaps_m (hMaps_ψm ⟨hu₂, le_of_lt hu₂_lt⟩)
      have hInSeam : α_minus (ψ_m u₂) ∈ f_ann '' annModelMid :=
        hInter_M ▸ ⟨hInMp, hInMm⟩
      have hψm_lt : (ψ_m u₂) 1 < 1 / 2 := by
        change (BraidClosure.mkR3 (u₂ 0) (1 / 2 + (8 / 5 : ℝ) * u₂ 1) (u₂ 2)) 1 < 1 / 2
        rw [(hMk _ _ _).2.1]; linarith
      exact hOff_m (ψ_m u₂) (hMaps_ψm ⟨hu₂, le_of_lt hu₂_lt⟩) hψm_lt hInSeam
    · exfalso
      have hu₁_lt : u₁ 1 < 0 := not_le.mp h1
      dsimp only [G_mid] at hGeq
      simp only [h1, h2, ↓reduceIte] at hGeq
      have hInMp : α_minus (ψ_m u₁) ∈ M_plus :=
        hGeq.symm ▸ hMaps_p (hMaps_ψp ⟨hu₂, h2⟩)
      have hInMm : α_minus (ψ_m u₁) ∈ M_minus :=
        hMaps_m (hMaps_ψm ⟨hu₁, le_of_lt hu₁_lt⟩)
      have hInSeam : α_minus (ψ_m u₁) ∈ f_ann '' annModelMid :=
        hInter_M ▸ ⟨hInMp, hInMm⟩
      have hψm_lt : (ψ_m u₁) 1 < 1 / 2 := by
        change (BraidClosure.mkR3 (u₁ 0) (1 / 2 + (8 / 5 : ℝ) * u₁ 1) (u₁ 2)) 1 < 1 / 2
        rw [(hMk _ _ _).2.1]; linarith
      exact hOff_m (ψ_m u₁) (hMaps_ψm ⟨hu₁, le_of_lt hu₁_lt⟩) hψm_lt hInSeam
    · have hu₁_le : u₁ 1 ≤ 0 := le_of_lt (not_le.mp h1)
      have hu₂_le : u₂ 1 ≤ 0 := le_of_lt (not_le.mp h2)
      dsimp only [G_mid] at hGeq
      simp only [h1, h2, ↓reduceIte] at hGeq
      have hψeq : ψ_m u₁ = ψ_m u₂ :=
        hInj_m (hMaps_ψm ⟨hu₁, hu₁_le⟩) (hMaps_ψm ⟨hu₂, hu₂_le⟩) hGeq
      exact hInj_T (1 / 2) (by norm_num : (8 / 5 : ℝ) ≠ 0) hψeq

  have hImg_Gmid : G_mid '' annModelWideMid ⊆ annSubShell V_out O_sub Φ_col := by
    rintro y ⟨u, hu, rfl⟩
    by_cases h1 : 0 ≤ u 1
    · dsimp only [G_mid]
      simp only [h1, ↓reduceIte]
      exact hSub_Mp (hMaps_p (hMaps_ψp ⟨hu, h1⟩))
    · dsimp only [G_mid]
      simp only [h1, ↓reduceIte]
      exact hSub_Mm (hMaps_m (hMaps_ψm ⟨hu, le_of_lt (not_le.mp h1)⟩))

  have hGmid_out : ∀ u ∈ annModelWideMid, 231 / 512 ≤ plTorusDist u →
      G_mid u = β_out (BraidClosure.mkR3 (u 0) (c + α₀ * u 1) (u 2)) := by
    intro u hu h231
    have hd₀ : plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) = plTorusDist u :=
      (hProj_Mid u hu).2.1
    by_cases h1 : 0 ≤ u 1
    · dsimp only [G_mid]
      simp only [h1, ↓reduceIte]
      have hmem : ψ_p u ∈ annPrismMax := hMaps_ψp ⟨hu, h1⟩
      have hp0 : (ψ_p u) 0 = u 0 := (hMk _ _ _).1
      have hp1 : (ψ_p u) 1 = 1 / 2 + (-(8 / 5 : ℝ)) * u 1 := (hMk _ _ _).2.1
      have hp2 : (ψ_p u) 2 = u 2 := (hMk _ _ _).2.2
      rw [hOut_p (ψ_p u) hmem (by rw [hp0, hp2, hd₀]; exact h231), hp0, hp1, hp2]
      have harg : c + (1 / 64 : ℝ) * (δ_sep * ((1 / 2 - (1 / 2 + (-(8 / 5 : ℝ)) * u 1)) / 2)) =
          c + α₀ * u 1 := by
        dsimp only [α₀]; ring
      rw [harg]
    · dsimp only [G_mid]
      simp only [h1, ↓reduceIte]
      have hmem : ψ_m u ∈ annPrismMax := hMaps_ψm ⟨hu, le_of_lt (not_le.mp h1)⟩
      have hm0 : (ψ_m u) 0 = u 0 := (hMk _ _ _).1
      have hm1 : (ψ_m u) 1 = 1 / 2 + (8 / 5 : ℝ) * u 1 := (hMk _ _ _).2.1
      have hm2 : (ψ_m u) 2 = u 2 := (hMk _ _ _).2.2
      rw [hOut_m (ψ_m u) hmem (by rw [hm0, hm2, hd₀]; exact h231), hm0, hm1, hm2]
      have harg : c - (1 / 64 : ℝ) * (δ_sep * ((1 / 2 - (1 / 2 + (8 / 5 : ℝ) * u 1)) / 2)) =
          c + α₀ * u 1 := by
        dsimp only [α₀]; ring
      rw [harg]

  have hGmid_in : ∀ v ∈ annModelWideMid, plTorusDist v ≤ 153 / 512 →
      G_mid v = β_in (BraidClosure.mkR3 (v 0) (c + α₀ * v 1) (v 2)) := by
    intro v hv h153
    have hd₀ : plTorusDist (BraidClosure.mkR3 (v 0) 0 (v 2)) = plTorusDist v :=
      (hProj_Mid v hv).2.1
    by_cases h1 : 0 ≤ v 1
    · dsimp only [G_mid]
      simp only [h1, ↓reduceIte]
      have hmem : ψ_p v ∈ annPrismMax := hMaps_ψp ⟨hv, h1⟩
      have hp0 : (ψ_p v) 0 = v 0 := (hMk _ _ _).1
      have hp1 : (ψ_p v) 1 = 1 / 2 + (-(8 / 5 : ℝ)) * v 1 := (hMk _ _ _).2.1
      have hp2 : (ψ_p v) 2 = v 2 := (hMk _ _ _).2.2
      rw [hIn_p (ψ_p v) hmem (by rw [hp0, hp2, hd₀]; exact h153), hp0, hp1, hp2]
      have harg : c + (1 / 64 : ℝ) * (δ_sep * ((1 / 2 - (1 / 2 + (-(8 / 5 : ℝ)) * v 1)) / 2)) =
          c + α₀ * v 1 := by
        dsimp only [α₀]; ring
      rw [harg]
    · dsimp only [G_mid]
      simp only [h1, ↓reduceIte]
      have hmem : ψ_m v ∈ annPrismMax := hMaps_ψm ⟨hv, le_of_lt (not_le.mp h1)⟩
      have hm0 : (ψ_m v) 0 = v 0 := (hMk _ _ _).1
      have hm1 : (ψ_m v) 1 = 1 / 2 + (8 / 5 : ℝ) * v 1 := (hMk _ _ _).2.1
      have hm2 : (ψ_m v) 2 = v 2 := (hMk _ _ _).2.2
      rw [hIn_m (ψ_m v) hmem (by rw [hm0, hm2, hd₀]; exact h153), hm0, hm1, hm2]
      have harg : c - (1 / 64 : ℝ) * (δ_sep * ((1 / 2 - (1 / 2 + (8 / 5 : ℝ) * v 1)) / 2)) =
          c + α₀ * v 1 := by
        dsimp only [α₀]; ring
      rw [harg]

  have hBdryOut : ∀ u ∈ annModelWideMid, plTorusDist u = 29 / 64 →
      G_mid u = β_out (BraidClosure.mkR3 (u 0) (c + α₀ * u 1) (u 2)) ∧
      plTorusDist (Φ_col (G_mid u)) = 29 / 64 := by
    intro u hu hd
    have hEq := hGmid_out u hu (by linarith)
    refine ⟨hEq, ?_⟩
    let z : R3 := BraidClosure.mkR3 (u 0) (c + α₀ * u 1) (u 2)
    have hρ_u : ρ_ann u = 29 / 64 := by rw [← (hProj_Mid u hu).2.2, hd]
    have hu1_le : |u 1| ≤ 5 / 16 := ((hWideMid_iff u).mp hu).2.2
    rcases abs_le.mp hu1_le with ⟨hu1_lo, hu1_hi⟩
    rcases hc with ⟨hc_lo, hc_hi⟩
    have hz0 : z 0 = u 0 := (hMk _ _ _).1
    have hz1 : z 1 = c + α₀ * u 1 := (hMk _ _ _).2.1
    have hz2 : z 2 = u 2 := (hMk _ _ _).2.2
    have hz0_sub : |z 0 - 2| ≤ 1 / 2 := by
      rw [hz0]
      exact le_trans (le_max_left (|u 0 - 2|) (|u 2|))
        (by change ρ_ann u ≤ 1 / 2; rw [hρ_u]; norm_num)
    have hz1_abs : |z 1| ≤ 5 / 16 := by
      rw [hz1]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hz_dist : plTorusDist z = 29 / 64 := by
      rw [(hDist_indep z hz0_sub hz1_abs).2]
      dsimp only [ρ_ann]
      rw [hz0, hz2]
      exact hρ_u
    have hz_sh : z ∈ plTorusShell (7 / 16) (1 / 2) := ⟨by linarith, by linarith⟩
    rw [hEq, hInv_βout z hz_sh, hz_dist]

  have hBdryIn : ∀ v ∈ annModelWideMid, plTorusDist v = 19 / 64 →
      G_mid v = β_in (BraidClosure.mkR3 (v 0) (c + α₀ * v 1) (v 2)) ∧
      plTorusDist (Φ_col (G_mid v)) = 19 / 64 := by
    intro v hv hd
    have hEq := hGmid_in v hv (by linarith)
    refine ⟨hEq, ?_⟩
    let z : R3 := BraidClosure.mkR3 (v 0) (c + α₀ * v 1) (v 2)
    have hρ_v : ρ_ann v = 19 / 64 := by rw [← (hProj_Mid v hv).2.2, hd]
    have hv1_le : |v 1| ≤ 5 / 16 := ((hWideMid_iff v).mp hv).2.2
    rcases abs_le.mp hv1_le with ⟨hv1_lo, hv1_hi⟩
    rcases hc with ⟨hc_lo, hc_hi⟩
    have hz0 : z 0 = v 0 := (hMk _ _ _).1
    have hz1 : z 1 = c + α₀ * v 1 := (hMk _ _ _).2.1
    have hz2 : z 2 = v 2 := (hMk _ _ _).2.2
    have hz0_sub : |z 0 - 2| ≤ 1 / 2 := by
      rw [hz0]
      exact le_trans (le_max_left (|v 0 - 2|) (|v 2|))
        (by change ρ_ann v ≤ 1 / 2; rw [hρ_v]; norm_num)
    have hz1_abs : |z 1| ≤ 5 / 16 := by
      rw [hz1]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hz_dist : plTorusDist z = 19 / 64 := by
      rw [(hDist_indep z hz0_sub hz1_abs).2]
      dsimp only [ρ_ann]
      rw [hz0, hz2]
      exact hρ_v
    have hz_sh : z ∈ plTorusShell (1 / 4) (5 / 16) := ⟨by linarith, by linarith⟩
    rw [hEq, hInv_βin z hz_sh, hz_dist]

  have hRadInt : ∀ u ∈ annModelWideMid, 19 / 64 < plTorusDist u → plTorusDist u < 29 / 64 →
      19 / 64 < plTorusDist (Φ_col (G_mid u)) ∧ plTorusDist (Φ_col (G_mid u)) < 29 / 64 := by
    intro u hu h19 h29
    have hd₀ : plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) = plTorusDist u :=
      (hProj_Mid u hu).2.1
    by_cases h1 : 0 ≤ u 1
    · dsimp only [G_mid]
      simp only [h1, ↓reduceIte]
      have hp0 : (ψ_p u) 0 = u 0 := (hMk _ _ _).1
      have hp2 : (ψ_p u) 2 = u 2 := (hMk _ _ _).2.2
      exact hRad_p (ψ_p u) (hMaps_ψp ⟨hu, h1⟩)
        (by rw [hp0, hp2, hd₀]; exact h19)
        (by rw [hp0, hp2, hd₀]; exact h29)
    · dsimp only [G_mid]
      simp only [h1, ↓reduceIte]
      have hm0 : (ψ_m u) 0 = u 0 := (hMk _ _ _).1
      have hm2 : (ψ_m u) 2 = u 2 := (hMk _ _ _).2.2
      exact hRad_m (ψ_m u) (hMaps_ψm ⟨hu, le_of_lt (not_le.mp h1)⟩)
        (by rw [hm0, hm2, hd₀]; exact h19)
        (by rw [hm0, hm2, hd₀]; exact h29)

  
  let U_int : Set R3 :=
    {u : R3 | 19 / 64 < ρ_ann u ∧ ρ_ann u < 29 / 64 ∧ |u 1| < 5 / 16}
  have hOpen_Uint : IsOpen U_int :=
    (isOpen_lt continuous_const hCont_rad).inter
      ((isOpen_lt hCont_rad continuous_const).inter
        (isOpen_lt (hCont_coord 1).abs continuous_const))
  have hSub_Uint : U_int ⊆ annModelWideMid := by
    intro u ⟨h19, h29, hu1⟩
    exact (hWideMid_iff u).mpr ⟨le_of_lt h19, le_of_lt h29, le_of_lt hu1⟩

  have hInt_eq : interior annModelWideMid = U_int := by
    refine Set.Subset.antisymm ?_ (hOpen_Uint.subset_interior_iff.mpr hSub_Uint)
    intro u hu
    obtain ⟨h19_le, h29_le, _⟩ := (hWideMid_iff u).mp (interior_subset hu)
    obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
    let δ : ℝ := min (ε / 4) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_le1 : δ ≤ ε / 4 := min_le_left _ _
    have hδ_le2 : δ ≤ 1 / 2 := min_le_right _ _

    have hStep1 : ∀ s : ℝ, |s| ≤ δ → |u 1 + s| ≤ 5 / 16 := by
      intro s hs
      let u' : R3 := BraidClosure.mkR3 (u 0) (u 1 + s) (u 2)
      have hInB : u' ∈ Metric.ball u ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsq : ‖u' - u‖ ^ 2 = ∑ i : Fin 3, ‖(u' - u).ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (u' - u)
        rw [Fin.sum_univ_three] at hsq
        have h0' : ‖(u' - u).ofLp 0‖ ^ 2 = ((u' 0) - u 0) ^ 2 := by simp [Real.norm_eq_abs]
        have h1' : ‖(u' - u).ofLp 1‖ ^ 2 = ((u' 1) - u 1) ^ 2 := by simp [Real.norm_eq_abs]
        have h2' : ‖(u' - u).ofLp 2‖ ^ 2 = ((u' 2) - u 2) ^ 2 := by simp [Real.norm_eq_abs]
        rw [h0', h1', h2', (hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2] at hsq
        have hs_sq : s ^ 2 ≤ δ ^ 2 := by
          have hs_abs : |s| ^ 2 ≤ δ ^ 2 := by nlinarith [abs_nonneg s]
          simpa only [sq_abs] using hs_abs
        nlinarith [norm_nonneg (u' - u)]
      have hu'_mem : u' ∈ annModelWideMid := interior_subset (hBall hInB)
      have hu'_1 : |u' 1| ≤ 5 / 16 := ((hWideMid_iff u').mp hu'_mem).2.2
      rwa [(hMk _ _ _).2.1] at hu'_1

    have hu1_lt : |u 1| < 5 / 16 := by
      have hp := hStep1 δ (by rw [abs_of_pos hδ_pos])
      have hm := hStep1 (-δ) (by rw [abs_neg, abs_of_pos hδ_pos])
      exact abs_lt.mpr ⟨by linarith [(abs_le.mp hm).1], by linarith [(abs_le.mp hp).2]⟩

    have hStepRad : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        19 / 64 ≤ (1 + σ * δ) * ρ_ann u ∧ (1 + σ * δ) * ρ_ann u ≤ 29 / 64 := by
      intro σ hσ
      let lam : ℝ := 1 + σ * δ
      have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hlam_pos : 0 < lam := by
        dsimp only [lam]
        rcases hσ with rfl | rfl <;> linarith
      have hlam_nonneg : 0 ≤ lam := le_of_lt hlam_pos
      let u_σ : R3 := BraidClosure.mkR3 (2 + lam * (u 0 - 2)) (u 1) (lam * u 2)
      have hInB : u_σ ∈ Metric.ball u ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsq : ‖u_σ - u‖ ^ 2 = ∑ i : Fin 3, ‖(u_σ - u).ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (u_σ - u)
        rw [Fin.sum_univ_three] at hsq
        have h0' : ‖(u_σ - u).ofLp 0‖ ^ 2 = ((u_σ 0) - u 0) ^ 2 := by simp [Real.norm_eq_abs]
        have h1' : ‖(u_σ - u).ofLp 1‖ ^ 2 = ((u_σ 1) - u 1) ^ 2 := by simp [Real.norm_eq_abs]
        have h2' : ‖(u_σ - u).ofLp 2‖ ^ 2 = ((u_σ 2) - u 2) ^ 2 := by simp [Real.norm_eq_abs]
        rw [h0', h1', h2', (hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2] at hsq
        have hdiff_sq : ‖u_σ - u‖ ^ 2 = δ ^ 2 * ((u 0 - 2) ^ 2 + (u 2) ^ 2) := by
          rw [hsq]
          dsimp only [lam]
          calc (2 + (1 + σ * δ) * (u 0 - 2) - u 0) ^ 2 + (u 1 - u 1) ^ 2 +
                ((1 + σ * δ) * u 2 - u 2) ^ 2
              = σ ^ 2 * δ ^ 2 * ((u 0 - 2) ^ 2 + (u 2) ^ 2) := by ring
            _ = δ ^ 2 * ((u 0 - 2) ^ 2 + (u 2) ^ 2) := by rw [hσ_sq, one_mul]
        have hu0_abs : |u 0 - 2| ≤ 1 / 2 :=
          le_trans (le_max_left (|u 0 - 2|) (|u 2|)) (le_trans h29_le (by norm_num))
        have hu2_abs : |u 2| ≤ 1 / 2 :=
          le_trans (le_max_right (|u 0 - 2|) (|u 2|)) (le_trans h29_le (by norm_num))
        have hu0_sq : (u 0 - 2) ^ 2 ≤ 1 / 4 := by
          have h := sq_abs (u 0 - 2); nlinarith [abs_nonneg (u 0 - 2)]
        have hu2_sq : (u 2) ^ 2 ≤ 1 / 4 := by
          have h := sq_abs (u 2); nlinarith [abs_nonneg (u 2)]
        nlinarith [norm_nonneg (u_σ - u)]
      have huσ_mem : u_σ ∈ annModelWideMid := interior_subset (hBall hInB)
      obtain ⟨h19', h29', _⟩ := (hWideMid_iff u_σ).mp huσ_mem
      have hρ_σ : ρ_ann u_σ = lam * ρ_ann u := by
        dsimp only [ρ_ann]
        rw [(hMk _ _ _).1, (hMk _ _ _).2.2,
          show 2 + lam * (u 0 - 2) - 2 = lam * (u 0 - 2) by ring,
          abs_mul, abs_mul, abs_of_pos hlam_pos,
          ← mul_max_of_nonneg _ _ hlam_nonneg]
      rw [hρ_σ] at h19' h29'
      exact ⟨h19', h29'⟩

    have h19_lt : 19 / 64 < ρ_ann u := by
      have hm := (hStepRad (-1) (Or.inr rfl)).1
      nlinarith
    have h29_lt : ρ_ann u < 29 / 64 := by
      have hp := (hStepRad 1 (Or.inl rfl)).2
      nlinarith
    exact ⟨h19_lt, h29_lt, hu1_lt⟩

  let B_Eo : Set R3 :=
    {u : R3 | 147 / 64 < u 0 ∧ u 0 < 157 / 64 ∧ -(5 / 16) < u 1 ∧ u 1 < 5 / 16 ∧
      -(29 / 64) < u 2 ∧ u 2 < 29 / 64}
  let B_No : Set R3 :=
    {u : R3 | 99 / 64 < u 0 ∧ u 0 < 157 / 64 ∧ -(5 / 16) < u 1 ∧ u 1 < 5 / 16 ∧
      19 / 64 < u 2 ∧ u 2 < 29 / 64}
  let B_Wo : Set R3 :=
    {u : R3 | 99 / 64 < u 0 ∧ u 0 < 109 / 64 ∧ -(5 / 16) < u 1 ∧ u 1 < 5 / 16 ∧
      -(29 / 64) < u 2 ∧ u 2 < 29 / 64}
  let B_So : Set R3 :=
    {u : R3 | 99 / 64 < u 0 ∧ u 0 < 157 / 64 ∧ -(5 / 16) < u 1 ∧ u 1 < 5 / 16 ∧
      -(29 / 64) < u 2 ∧ u 2 < -(19 / 64)}
  have hConvLoStrict : ∀ {α β a c₀ d₀ : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a < c₀ → a < d₀ →
      a < α * c₀ + β * d₀ := by
    intro α β a c₀ d₀ hα hβ hαβ hc₀ hd₀
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      rw [hβ1]; linarith
    · calc a = (α + β) * a := by rw [hαβ, one_mul]
        _ = α * a + β * a := by ring
        _ < α * c₀ + β * d₀ :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hc₀ hα_pos)
            (mul_le_mul_of_nonneg_left (le_of_lt hd₀) hβ)
  have hConvHiStrict : ∀ {α β b c₀ d₀ : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → c₀ < b → d₀ < b →
      α * c₀ + β * d₀ < b := by
    intro α β b c₀ d₀ hα hβ hαβ hc₀ hd₀
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      rw [hβ1]; linarith
    · calc α * c₀ + β * d₀
          < α * b + β * b :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hc₀ hα_pos)
              (mul_le_mul_of_nonneg_left (le_of_lt hd₀) hβ)
        _ = (α + β) * b := by ring
        _ = b := by rw [hαβ, one_mul]
  have hOpenBoxConv : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ),
      Convex ℝ {x : R3 | a₀ < x 0 ∧ x 0 < b₀ ∧ a₁ < x 1 ∧ x 1 < b₁ ∧ a₂ < x 2 ∧ x 2 < b₂} := by
    intro a₀ b₀ a₁ b₁ a₂ b₂ x hx y hy α β hα hβ hαβ
    rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
    rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
    exact ⟨hConvLoStrict hα hβ hαβ hx0a hy0a, hConvHiStrict hα hβ hαβ hx0b hy0b,
      hConvLoStrict hα hβ hαβ hx1a hy1a, hConvHiStrict hα hβ hαβ hx1b hy1b,
      hConvLoStrict hα hβ hαβ hx2a hy2a, hConvHiStrict hα hβ hαβ hx2b hy2b⟩
  have hPE : IsPreconnected B_Eo := (hOpenBoxConv _ _ _ _ _ _).isPreconnected
  have hPN : IsPreconnected B_No := (hOpenBoxConv _ _ _ _ _ _).isPreconnected
  have hPW : IsPreconnected B_Wo := (hOpenBoxConv _ _ _ _ _ _).isPreconnected
  have hPS : IsPreconnected B_So := (hOpenBoxConv _ _ _ _ _ _).isPreconnected
  have hEN : IsPreconnected (B_Eo ∪ B_No) := by
    refine hPE.union (BraidClosure.mkR3 (19 / 8) 0 (3 / 8)) ?_ ?_ hPN
    · simp [B_Eo, BraidClosure.mkR3]; norm_num
    · simp [B_No, BraidClosure.mkR3]; norm_num
  have hENW : IsPreconnected ((B_Eo ∪ B_No) ∪ B_Wo) := by
    refine hEN.union (BraidClosure.mkR3 (13 / 8) 0 (3 / 8)) ?_ ?_ hPW
    · right; simp [B_No, BraidClosure.mkR3]; norm_num
    · simp [B_Wo, BraidClosure.mkR3]; norm_num
  have hENWS : IsPreconnected (((B_Eo ∪ B_No) ∪ B_Wo) ∪ B_So) := by
    refine hENW.union (BraidClosure.mkR3 (13 / 8) 0 (-(3 / 8))) ?_ ?_ hPS
    · right; simp [B_Wo, BraidClosure.mkR3]; norm_num
    · simp [B_So, BraidClosure.mkR3]; norm_num

  have hUint_boxes : U_int = (((B_Eo ∪ B_No) ∪ B_Wo) ∪ B_So) := by
    ext u
    simp only [U_int, ρ_ann, B_Eo, B_No, B_Wo, B_So, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨h19, h29, hu1⟩
      have h0_lt : |u 0 - 2| < 29 / 64 := lt_of_le_of_lt (le_max_left _ _) h29
      have h2_lt : |u 2| < 29 / 64 := lt_of_le_of_lt (le_max_right _ _) h29
      rcases abs_lt.mp h0_lt with ⟨h0_lo', h0_hi'⟩
      rcases abs_lt.mp hu1 with ⟨hu1_lo, hu1_hi⟩
      rcases abs_lt.mp h2_lt with ⟨hu2_lo, hu2_hi⟩
      have hu0_lo : 99 / 64 < u 0 := by linarith
      have hu0_hi : u 0 < 157 / 64 := by linarith
      rcases lt_max_iff.mp h19 with h0_big | h2_big
      · rcases lt_abs.mp h0_big with h0_pos | h0_neg
        · left; left; left; exact ⟨by linarith, hu0_hi, hu1_lo, hu1_hi, hu2_lo, hu2_hi⟩
        · left; right; exact ⟨hu0_lo, by linarith, hu1_lo, hu1_hi, hu2_lo, hu2_hi⟩
      · rcases lt_abs.mp h2_big with h2_pos | h2_neg
        · left; left; right; exact ⟨hu0_lo, hu0_hi, hu1_lo, hu1_hi, h2_pos, hu2_hi⟩
        · right; exact ⟨hu0_lo, hu0_hi, hu1_lo, hu1_hi, hu2_lo, by linarith⟩
    · intro hu
      rcases hu with ((hE | hN) | hW) | hS
      · rcases hE with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
        refine ⟨lt_of_lt_of_le (by linarith [le_abs_self (u 0 - 2)]) (le_max_left _ _),
          max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨h2a, h2b⟩),
          abs_lt.mpr ⟨h1a, h1b⟩⟩
      · rcases hN with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
        refine ⟨lt_of_lt_of_le (by linarith [le_abs_self (u 2)]) (le_max_right _ _),
          max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, h2b⟩),
          abs_lt.mpr ⟨h1a, h1b⟩⟩
      · rcases hW with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
        refine ⟨lt_of_lt_of_le (by linarith [neg_le_abs (u 0 - 2)]) (le_max_left _ _),
          max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨h2a, h2b⟩),
          abs_lt.mpr ⟨h1a, h1b⟩⟩
      · rcases hS with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
        refine ⟨lt_of_lt_of_le (by linarith [neg_le_abs (u 2)]) (le_max_right _ _),
          max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨h2a, by linarith⟩),
          abs_lt.mpr ⟨h1a, h1b⟩⟩
  have hPreconn_int : IsPreconnected (interior annModelWideMid) := by
    rw [hInt_eq, hUint_boxes]
    exact hENWS

  
  obtain ⟨_, cells_β, hPart_β, hAff_β⟩ := hOri_βout
  let U_seed : Set R3 :=
    {u : R3 | 231 / 512 < u 0 - 2 ∧ u 0 - 2 < 29 / 64 ∧ |u 1| < 5 / 16 ∧ |u 2| < 1 / 8}
  have hOpen_Useed : IsOpen U_seed :=
    (isOpen_lt continuous_const ((hCont_coord 0).sub continuous_const)).inter
      ((isOpen_lt ((hCont_coord 0).sub continuous_const) continuous_const).inter
        ((isOpen_lt (hCont_coord 1).abs continuous_const).inter
          (isOpen_lt (hCont_coord 2).abs continuous_const)))
  have hUseed_sub : ∀ u ∈ U_seed, u ∈ interior annModelWideMid ∧ 231 / 512 ≤ plTorusDist u := by
    intro u ⟨hlo, hhi, hu1, hu2⟩
    have habs0 : |u 0 - 2| = u 0 - 2 := abs_of_pos (by linarith)
    have hρ_eq : ρ_ann u = u 0 - 2 := by
      dsimp only [ρ_ann]
      rw [habs0]
      exact max_eq_left (by linarith)
    have hu_int : u ∈ interior annModelWideMid := by
      rw [hInt_eq]
      exact ⟨by rw [hρ_eq]; linarith, by rw [hρ_eq]; exact hhi, hu1⟩
    have hd_eq : plTorusDist u = u 0 - 2 := by
      rw [(hProj_Mid u (interior_subset hu_int)).2.2, hρ_eq]
    exact ⟨hu_int, by rw [hd_eq]; exact le_of_lt hlo⟩

  have hα₀_ne : α₀ ≠ 0 := ne_of_gt hα₀_pos
  let T_col : R3 →ᵃ[ℝ] R3 := T_mid α₀ c
  let S_col : R3 →ᵃ[ℝ] R3 := T_mid α₀⁻¹ (-α₀⁻¹ * c)
  obtain ⟨hLeft_col, hRight_col⟩ := hInv_T c hα₀_ne
  let W_seed : Set R3 := S_col ⁻¹' U_seed
  have hOpen_Wseed : IsOpen W_seed := hOpen_Useed.preimage (hCont_T _ _)

  let u_seed : R3 := BraidClosure.mkR3 (2511 / 1024) 0 0
  have hu_seed_mem : u_seed ∈ U_seed := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(hMk _ _ _).1]; norm_num
    · rw [(hMk _ _ _).1]; norm_num
    · rw [(hMk _ _ _).2.1]; norm_num
    · rw [(hMk _ _ _).2.2]; norm_num
  let w_seed : R3 := T_col u_seed
  have hw_seed_W : w_seed ∈ W_seed := by
    change S_col (T_col u_seed) ∈ U_seed
    rwa [hLeft_col u_seed]
  have hw_seed_sh : w_seed ∈ plTorusShell (7 / 16) (1 / 2) := by
    have hw0 : w_seed 0 = 2511 / 1024 := by
      change (BraidClosure.mkR3 (u_seed 0) (c + α₀ * u_seed 1) (u_seed 2)) 0 = 2511 / 1024
      rw [(hMk _ _ _).1, (hMk _ _ _).1]
    have hw1 : w_seed 1 = c := by
      change (BraidClosure.mkR3 (u_seed 0) (c + α₀ * u_seed 1) (u_seed 2)) 1 = c
      rw [(hMk _ _ _).2.1, (hMk _ _ _).2.1]; ring
    have hw2 : w_seed 2 = 0 := by
      change (BraidClosure.mkR3 (u_seed 0) (c + α₀ * u_seed 1) (u_seed 2)) 2 = 0
      rw [(hMk _ _ _).2.2, (hMk _ _ _).2.2]
    rcases hc with ⟨hc_lo, hc_hi⟩
    have hd : plTorusDist w_seed = 463 / 1024 := by
      rw [(hDist_indep w_seed (by rw [hw0]; norm_num)
        (by rw [hw1]; exact abs_le.mpr ⟨by linarith, by linarith⟩)).2]
      dsimp only [ρ_ann]
      rw [hw0, hw2]
      norm_num
    exact ⟨by linarith, by linarith⟩

  have hw_seed_cell : w_seed ∈ {x : R3 | ∃ H ∈ cells_β, x ∈ polyCellSet H} :=
    hPart_β.2.2 ▸ hw_seed_sh
  obtain ⟨H₀, hH₀, hw_in_H₀⟩ := hw_seed_cell
  have hClos_H₀ : closure (interior (polyCellSet H₀)) = polyCellSet H₀ := by
    rw [(hConv_cell H₀).closure_interior_eq_closure_of_nonempty_interior (hPart_β.1 H₀ hH₀),
      (hClosed_cell H₀).closure_eq]
  have hw_clos : w_seed ∈ closure (interior (polyCellSet H₀)) := hClos_H₀.symm ▸ hw_in_H₀
  obtain ⟨w₀, hw₀_W, hw₀_int⟩ := mem_closure_iff.mp hw_clos W_seed hOpen_Wseed hw_seed_W

  let x₀ : R3 := S_col w₀
  let V₀ : Set R3 := T_col ⁻¹' (W_seed ∩ interior (polyCellSet H₀))
  have hOpen_V₀ : IsOpen V₀ := (hOpen_Wseed.inter isOpen_interior).preimage (hCont_T _ _)
  have hx₀_V₀ : x₀ ∈ V₀ := by
    change T_col (S_col w₀) ∈ W_seed ∩ interior (polyCellSet H₀)
    rw [hRight_col w₀]
    exact ⟨hw₀_W, hw₀_int⟩
  obtain ⟨r₀, hr₀, hBall_V₀⟩ := Metric.isOpen_iff.mp hOpen_V₀ x₀ hx₀_V₀

  obtain ⟨B₀, hDet_B₀, hEq_B₀⟩ := hAff_β H₀ hH₀
  let A₀ : R3 →ᵃ[ℝ] R3 := B₀.comp T_col
  have hBall_sub : Metric.ball x₀ r₀ ⊆ interior annModelWideMid := by
    intro u hu
    have hu_V₀ : u ∈ V₀ := hBall_V₀ hu
    have hu_Useed : u ∈ U_seed := by
      have hTu_W : T_col u ∈ W_seed := hu_V₀.1
      change S_col (T_col u) ∈ U_seed at hTu_W
      rwa [hLeft_col u] at hTu_W
    exact (hUseed_sub u hu_Useed).1
  have hEq_A₀ : Set.EqOn G_mid A₀ (Metric.ball x₀ r₀) := by
    intro u hu
    have hu_V₀ : u ∈ V₀ := hBall_V₀ hu
    have hu_Useed : u ∈ U_seed := by
      have hTu_W : T_col u ∈ W_seed := hu_V₀.1
      change S_col (T_col u) ∈ U_seed at hTu_W
      rwa [hLeft_col u] at hTu_W
    obtain ⟨hu_int, hu_231⟩ := hUseed_sub u hu_Useed
    have hTu_H₀ : T_col u ∈ polyCellSet H₀ := interior_subset hu_V₀.2
    calc G_mid u = β_out (T_col u) := hGmid_out u (interior_subset hu_int) hu_231
      _ = B₀ (T_col u) := hEq_B₀ hTu_H₀
      _ = A₀ u := rfl
  have hDet_A₀ : 0 < σ_ori * LinearMap.det A₀.linear := by
    have hlin : A₀.linear = B₀.linear.comp (L_mid α₀) := rfl
    rw [hlin, LinearMap.det_comp, hDet_L α₀,
      show σ_ori * (LinearMap.det B₀.linear * α₀) = α₀ * (σ_ori * LinearMap.det B₀.linear) by ring]
    exact mul_pos hα₀_pos hDet_B₀

  have hOri_Gmid : HasOrientedPAOn σ_ori annModelWideMid G_mid :=
    hTK.2.2.2.1 σ_ori annModelWideMid G_mid hσ_ori hPA_Gmid hInj_Gmid hPreconn_int
      ⟨x₀, r₀, hr₀, hBall_sub, A₀, hDet_A₀, hEq_A₀⟩

  exact ⟨α₀, G_mid, hα₀_pos, hα₀_le, hOri_Gmid, hInj_Gmid, hImg_Gmid,
    hBdryOut, hBdryIn, hRadInt⟩


theorem connelly_annulus_bicollar_on_subshell (hTK : PAOrientedToolkitProp)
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
    (hMid_Φcol : ∀ y ∈ V_out \ O_sub,
      y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
      y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
      Φ_col y ∈ plTorusShell (5 / 16) (7 / 16))
    (hSurf : IsCollarAlignedSurf (annSubShell V_out O_sub Φ_col) β_out β_in Φ_col c K)
    (hPA_f : IsPAOnTriSurf domTris annModelMid f_ann)
    (hInj_f : Set.InjOn f_ann annModelMid)
    (hImg_f : f_ann '' annModelMid = annSurfCarrier K)
    (hOut_f : ∀ u ∈ annModelMid, 57 / 128 ≤ plTorusDist u →
      f_ann u = β_out (BraidClosure.mkR3 (u 0) c (u 2)))
    (hIn_f : ∀ v ∈ annModelMid, plTorusDist v ≤ 39 / 128 →
      f_ann v = β_in (BraidClosure.mkR3 (v 0) c (v 2)))
    (hCharts : HasAlignedSurfCubeCharts σ_ori domTris f_ann) :
    ∃ (α₀ : ℝ) (G_mid : R3 → R3),
      0 < α₀ ∧
      α₀ ≤ 1 / 16 ∧
      HasOrientedPAOn σ_ori annModelWideMid G_mid ∧
      Set.InjOn G_mid annModelWideMid ∧
      G_mid '' annModelWideMid ⊆ annSubShell V_out O_sub Φ_col ∧
      (∀ u ∈ annModelWideMid, plTorusDist u = 29 / 64 →
        G_mid u = β_out (BraidClosure.mkR3 (u 0) (c + α₀ * u 1) (u 2)) ∧
        plTorusDist (Φ_col (G_mid u)) = 29 / 64) ∧
      (∀ v ∈ annModelWideMid, plTorusDist v = 19 / 64 →
        G_mid v = β_in (BraidClosure.mkR3 (v 0) (c + α₀ * v 1) (v 2)) ∧
        plTorusDist (Φ_col (G_mid v)) = 19 / 64) ∧
      (∀ u ∈ annModelWideMid, 19 / 64 < plTorusDist u → plTorusDist u < 29 / 64 →
        19 / 64 < plTorusDist (Φ_col (G_mid u)) ∧ plTorusDist (Φ_col (G_mid u)) < 29 / 64) :=
by
  obtain ⟨charts, hChartSys⟩ :=
    collar_end_charts_and_core_cover hTK V_out O_in N_in O_sub σ_ori
      β_out β_in Φ_col f_ann c K domTris
      hComp_V hOpen_Oin hSub_Oin hOpen_Osub hSub_Osub hSub_Nin hInt_W hSub_mid
      hσ_ori hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
      hDisj_β hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
      hSurf hPA_f hInj_f hImg_f hOut_f hIn_f hCharts
  obtain ⟨δ_sep, M_plus, M_minus, Φ_hat, hInter_M, hSys_p, hSys_m⟩ :=
    two_sided_collar_neighborhood_and_ceilings hTK V_out O_sub σ_ori c
      β_out β_in Φ_col f_ann domTris charts hPA_Φcol hPA_f hInj_f hChartSys
  obtain ⟨α_plus, hPA_p, hMaps_p, hInj_p, hSeam_p, hOff_p, hOut_p_raw, hIn_p_raw, hRad_p⟩ :=
    connelly_one_sided_prism_push hTK V_out O_sub Φ_col f_ann domTris
      δ_sep M_plus charts Φ_hat hPA_f hInj_f hSys_p
  obtain ⟨α_minus, hPA_m, hMaps_m, hInj_m, hSeam_m, hOff_m, hOut_m_raw, hIn_m_raw, hRad_m⟩ :=
    connelly_one_sided_prism_push hTK V_out O_sub Φ_col f_ann domTris
      δ_sep M_minus (charts.map flipCollarChart) Φ_hat hPA_f hInj_f hSys_m
  have hlen2 : 2 ≤ charts.length := hChartSys.1
  have h0 : 0 < charts.length := by omega
  have h1 : 1 < charts.length := by omega
  have h0_m : 0 < (charts.map flipCollarChart).length := by simp [h0]
  have h1_m : 1 < (charts.map flipCollarChart).length := by simp [h1]
  have hδ_pos : 0 < δ_sep := hSys_p.1
  have hδ_le : δ_sep ≤ 1 / 2 := hSys_p.2.1
  have hSub_Mp : M_plus ⊆ annSubShell V_out O_sub Φ_col := hSys_p.2.2.2.2.2.2.1
  have hSub_Mm : M_minus ⊆ annSubShell V_out O_sub Φ_col := hSys_m.2.2.2.2.2.2.1
  obtain ⟨_, hEnd_out, hEnd_in⟩ := hChartSys.2.2.2.2.2 h0 h1
  have hFlipMk : ∀ (a z b : ℝ),
      flipMidCoord (BraidClosure.mkR3 a z b) = BraidClosure.mkR3 a (-z) b := by
    intro a z b
    ext i
    fin_cases i <;> simp [flipMidCoord, BraidClosure.mkR3]
  have hMk02 : ∀ u : R3,
      (BraidClosure.mkR3 (u 0) 0 (u 2)) 0 = u 0 ∧
      (BraidClosure.mkR3 (u 0) 0 (u 2)) 2 = u 2 := by
    intro u
    simp [BraidClosure.mkR3]
  have hZ_Icc : ∀ u ∈ annPrismMax,
      let z := δ_sep * ((1 / 2 - u 1) / 2)
      z ∈ Set.Icc (-1 : ℝ) 1 ∧ -z ∈ Set.Icc (-1 : ℝ) 1 := by
    intro u hu
    rcases hu with ⟨_, hu0, hu12⟩
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hOut_p : ∀ u ∈ annPrismMax,
      231 / 512 ≤ plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) →
      α_plus u = β_out (BraidClosure.mkR3 (u 0) (c + (1 / 64 : ℝ) * (δ_sep * ((1 / 2 - u 1) / 2))) (u 2)) := by
    intro u hu h231
    rw [hOut_p_raw h0 u hu h231]
    have hu₀ : BraidClosure.mkR3 (u 0) 0 (u 2) ∈ annModelMid := hu.1
    have hEq := (hEnd_out (BraidClosure.mkR3 (u 0) 0 (u 2)) hu₀ h231).2.2.2.2
      (δ_sep * ((1 / 2 - u 1) / 2)) (hZ_Icc u hu).1
    simpa only [(hMk02 u).1, (hMk02 u).2] using hEq
  have hIn_p : ∀ v ∈ annPrismMax,
      plTorusDist (BraidClosure.mkR3 (v 0) 0 (v 2)) ≤ 153 / 512 →
      α_plus v = β_in (BraidClosure.mkR3 (v 0) (c + (1 / 64 : ℝ) * (δ_sep * ((1 / 2 - v 1) / 2))) (v 2)) := by
    intro v hv h153
    rw [hIn_p_raw h1 v hv h153]
    have hv₀ : BraidClosure.mkR3 (v 0) 0 (v 2) ∈ annModelMid := hv.1
    have hEq := (hEnd_in (BraidClosure.mkR3 (v 0) 0 (v 2)) hv₀ h153).2.2.2.2.2
      (δ_sep * ((1 / 2 - v 1) / 2)) (hZ_Icc v hv).1
    simpa only [(hMk02 v).1, (hMk02 v).2] using hEq
  have hOut_m : ∀ u ∈ annPrismMax,
      231 / 512 ≤ plTorusDist (BraidClosure.mkR3 (u 0) 0 (u 2)) →
      α_minus u = β_out (BraidClosure.mkR3 (u 0) (c - (1 / 64 : ℝ) * (δ_sep * ((1 / 2 - u 1) / 2))) (u 2)) := by
    intro u hu h231
    rw [hOut_m_raw h0_m u hu h231]
    simp only [List.getElem_map, flipCollarChart, hFlipMk]
    have hu₀ : BraidClosure.mkR3 (u 0) 0 (u 2) ∈ annModelMid := hu.1
    have hEq := (hEnd_out (BraidClosure.mkR3 (u 0) 0 (u 2)) hu₀ h231).2.2.2.2
      (-(δ_sep * ((1 / 2 - u 1) / 2))) (hZ_Icc u hu).2
    have hEq' : (charts[0]'h0).Ψ (BraidClosure.mkR3 (u 0) (-(δ_sep * ((1 / 2 - u 1) / 2))) (u 2)) =
        β_out (BraidClosure.mkR3 (u 0) (c + (1 / 64 : ℝ) * -(δ_sep * ((1 / 2 - u 1) / 2))) (u 2)) := by
      simpa only [(hMk02 u).1, (hMk02 u).2] using hEq
    rw [hEq', show c + (1 / 64 : ℝ) * -(δ_sep * ((1 / 2 - u 1) / 2)) =
      c - (1 / 64 : ℝ) * (δ_sep * ((1 / 2 - u 1) / 2)) by ring]
  have hIn_m : ∀ v ∈ annPrismMax,
      plTorusDist (BraidClosure.mkR3 (v 0) 0 (v 2)) ≤ 153 / 512 →
      α_minus v = β_in (BraidClosure.mkR3 (v 0) (c - (1 / 64 : ℝ) * (δ_sep * ((1 / 2 - v 1) / 2))) (v 2)) := by
    intro v hv h153
    rw [hIn_m_raw h1_m v hv h153]
    simp only [List.getElem_map, flipCollarChart, hFlipMk]
    have hv₀ : BraidClosure.mkR3 (v 0) 0 (v 2) ∈ annModelMid := hv.1
    have hEq := (hEnd_in (BraidClosure.mkR3 (v 0) 0 (v 2)) hv₀ h153).2.2.2.2.2
      (-(δ_sep * ((1 / 2 - v 1) / 2))) (hZ_Icc v hv).2
    have hEq' : (charts[1]'h1).Ψ (BraidClosure.mkR3 (v 0) (-(δ_sep * ((1 / 2 - v 1) / 2))) (v 2)) =
        β_in (BraidClosure.mkR3 (v 0) (c + (1 / 64 : ℝ) * -(δ_sep * ((1 / 2 - v 1) / 2))) (v 2)) := by
      simpa only [(hMk02 v).1, (hMk02 v).2] using hEq
    rw [hEq', show c + (1 / 64 : ℝ) * -(δ_sep * ((1 / 2 - v 1) / 2)) =
      c - (1 / 64 : ℝ) * (δ_sep * ((1 / 2 - v 1) / 2)) by ring]
  exact wide_mid_paste_and_seed_orientation hTK V_out O_sub σ_ori c δ_sep
    β_out β_in Φ_col f_ann α_plus α_minus M_plus M_minus
    hσ_ori hSurf.1 hδ_pos hδ_le hOri_βout hInv_βout hInv_βin hInj_f
    hSub_Mp hSub_Mm hInter_M
    hPA_p hMaps_p hInj_p hSeam_p hOff_p hOut_p hIn_p hRad_p
    hPA_m hMaps_m hInj_m hSeam_m hOff_m hOut_m hIn_m hRad_m


theorem wide_flare_extension_and_postcut_tube_manifold (hTK : PAOrientedToolkitProp)
    (V_out O_in N_in O_sub : Set R3)
    (cells_W : List PolyCell3)
    (b_out b_in : R3 → R3)
    (σ_ori c α₀ : ℝ)
    (β_out β_in Φ_col G_mid : R3 → R3)
    (hComp_V : IsCompact V_out)
    (hOpen_Oin : IsOpen O_in)
    (hSub_Oin : O_in ⊆ V_out)
    (hInt_V : interior V_out = O_in)
    (hOpen_Osub : IsOpen O_sub)
    (hSub_Osub : O_sub ⊆ N_in)
    (hInt_N : interior N_in = O_sub)
    (hSub_Nin : N_in ⊆ O_in)
    (hInt_W : interior (V_out \ O_sub) = O_in \ N_in)
    (hFr_W : (V_out \ O_sub) \ interior (V_out \ O_sub) = (V_out \ O_in) ∪ (N_in \ O_sub))
    (hSub_mid : annSubShell V_out O_sub Φ_col ⊆ O_in \ N_in)
    (hPart_W : IsPolyCellPartition (V_out \ O_sub) cells_W)
    (hPA_out : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (3 / 4)) b_out)
    (hInj_out : Set.InjOn b_out (plTorusShell (1 / 2) (3 / 4)))
    (hBdry_out : V_out \ O_in = b_out '' plTorusBdry (1 / 2))
    (hDisj_out : Disjoint V_out (b_out '' (plTorusShell (1 / 2) (3 / 4) \ plTorusBdry (1 / 2))))
    (hPA_in : IsPiecewiseAffineMapOn (plSolidTorus (1 / 4)) b_in)
    (hInj_in : Set.InjOn b_in (plSolidTorus (1 / 4)))
    (hImg_in : b_in '' plSolidTorus (1 / 4) = N_in)
    (hBdry_in : N_in \ O_sub = b_in '' plTorusBdry (1 / 4))
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (hMan_W : IsPLManifoldWithBdry3 (V_out \ O_sub))
    (hOri_βout : HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out)
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hEq_βout : ∀ u ∈ plTorusBdry (1 / 2), β_out u = b_out u)
    (hProp_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2))
    (hAvoid_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∉ N_in)
    (hOri_βin : HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in)
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hEq_βin : ∀ v ∈ plTorusBdry (1 / 4), β_in v = b_in v)
    (hProp_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ N_in \ O_sub ↔ v ∈ plTorusBdry (1 / 4))
    (hInOin_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ O_in)
    (hDisj_β : Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)))
    (hPA_Φcol : IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col)
    (hMaps_Φcol : Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hc : c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64))
    (hα₀_pos : 0 < α₀)
    (hα₀_le : α₀ ≤ 1 / 16)
    (hOri_Gmid : HasOrientedPAOn σ_ori annModelWideMid G_mid)
    (hInj_Gmid : Set.InjOn G_mid annModelWideMid)
    (hImg_Gmid : G_mid '' annModelWideMid ⊆ annSubShell V_out O_sub Φ_col)
    (hEndOut_Gmid : ∀ u ∈ annModelWideMid, plTorusDist u = 29 / 64 →
      G_mid u = β_out (BraidClosure.mkR3 (u 0) (c + α₀ * u 1) (u 2)) ∧
      plTorusDist (Φ_col (G_mid u)) = 29 / 64)
    (hEndIn_Gmid : ∀ v ∈ annModelWideMid, plTorusDist v = 19 / 64 →
      G_mid v = β_in (BraidClosure.mkR3 (v 0) (c + α₀ * v 1) (v 2)) ∧
      plTorusDist (Φ_col (G_mid v)) = 19 / 64)
    (hInt_Gmid : ∀ u ∈ annModelWideMid, 19 / 64 < plTorusDist u → plTorusDist u < 29 / 64 →
      19 / 64 < plTorusDist (Φ_col (G_mid u)) ∧ plTorusDist (Φ_col (G_mid u)) < 29 / 64) :
    ∃ (G_ann : R3 → R3) (cells_tube : List PolyCell3),
      let W_tube : Set R3 :=
        (V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})
      IsPiecewiseAffineMapOn shellPieceAnn G_ann ∧
      HasOrientedPAOn σ_ori shellPieceAnnWide G_ann ∧
      Set.InjOn G_ann shellPieceAnnWide ∧
      G_ann '' shellPieceAnnWide ⊆ V_out \ O_sub ∧
      (∀ u ∈ shellPieceAnnWide, G_ann u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2)) ∧
      (∀ u ∈ shellPieceAnnWide, G_ann u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4)) ∧
      (∀ u ∈ shellPieceAnnWide, 15 / 32 ≤ plTorusDist u → G_ann u = β_out u) ∧
      (∀ v ∈ shellPieceAnnWide, plTorusDist v ≤ 9 / 32 → G_ann v = β_in v) ∧
      IsCompact W_tube ∧
      IsPolyCellPartition W_tube cells_tube ∧
      IsPLManifoldWithBdry3 W_tube ∧
      interior W_tube = (O_in \ N_in) \ (G_ann '' shellPieceAnn) ∧
      W_tube \ interior W_tube =
        ((b_out '' (shellPieceTube ∩ plTorusBdry (1 / 2))) ∪
          (b_in '' (shellPieceTube ∩ plTorusBdry (1 / 4)))) ∪
        (G_ann '' (shellPieceAnn ∩ shellPieceTube)) :=
by
  have hSubPart : PAOpenAndSubPartitionProp := pa_open_image_and_sub_partition
  have hLatFull :
      (∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c)) ∧
      (∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x)) ∧
      (∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
        IsGlobalPA (fun x => f x + g x) ∧
        IsGlobalPA (fun x => f x - g x) ∧
        IsGlobalPA (fun x => max (f x) (g x)) ∧
        IsGlobalPA (fun x => min (f x) (g x))) ∧
      (∀ (X : Set R3) (cells_X : List PolyCell3) (f₀ f₁ f₂ : R3 → ℝ),
        IsPolyCellPartition X cells_X →
        IsGlobalPA f₀ → IsGlobalPA f₁ → IsGlobalPA f₂ →
        IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x))) :=
    ⟨global_pa_lattice_and_mcshane_approx.1,
     global_pa_lattice_and_mcshane_approx.2.1,
     global_pa_lattice_and_mcshane_approx.2.2.1,
     global_pa_lattice_and_mcshane_approx.2.2.2.1⟩
  obtain ⟨hCont_coord, hInner3, hNormSq3, hOpen_openCube1, hClosed_cube1,
          hComp_cube1, hInt_cube1, hCubeCell_eq, hPart_cube1⟩ :
      (∀ i : Fin 3, Continuous (fun x : R3 => x i)) ∧
      (∀ w x : R3, inner ℝ w x = w 0 * x 0 + w 1 * x 1 + w 2 * x 2) ∧
      (∀ x : R3, ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) ∧
      IsOpen (openCube3 1) ∧
      IsClosed (closedCube3 1) ∧
      IsCompact (closedCube3 1) ∧
      interior (closedCube3 1) = openCube3 1 ∧
      polyCellSet (pullbackCubePlanes 1) = closedCube3 1 ∧
      IsPolyCellPartition (closedCube3 1) [pullbackCubePlanes 1] := by
    clear hLatFull hSubPart
      hInt_Gmid hEndIn_Gmid hEndOut_Gmid hImg_Gmid hInj_Gmid hOri_Gmid
      hα₀_le hα₀_pos hc hInv_βin hInv_βout hMaps_Φcol hPA_Φcol hDisj_β
      hInOin_βin hProp_βin hEq_βin hMaps_βin hInj_βin hOri_βin
      hAvoid_βout hProp_βout hEq_βout hMaps_βout hInj_βout hOri_βout
      hMan_W hσ_ori hBdry_in hImg_in hInj_in hPA_in
      hDisj_out hBdry_out hInj_out hPA_out hPart_W hSub_mid hFr_W hInt_W
      hSub_Nin hInt_N hSub_Osub hOpen_Osub hInt_V hSub_Oin hOpen_Oin hComp_V
      G_mid Φ_col β_in β_out α₀ c σ_ori b_in b_out cells_W O_sub N_in O_in V_out hTK
    classical
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hInner3 : ∀ w x : R3, inner ℝ w x = w 0 * x 0 + w 1 * x 1 + w 2 * x 2 := by
      intro w x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have hNormSq3 : ∀ x : R3, ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
      intro x
      have hns := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hns
      have h0 : ‖x.ofLp 0‖ ^ 2 = (x 0) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      have h1 : ‖x.ofLp 1‖ ^ 2 = (x 1) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      have h2 : ‖x.ofLp 2‖ ^ 2 = (x 2) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      linarith
    have hOpen_openCube1 : IsOpen (openCube3 1) := by
      have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by ext x; simp [openCube3]
      rw [hEq]; exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
    have hClosed_cube1 : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by ext x; simp [closedCube3]
      rw [hEq]; exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    have hComp_cube1 : IsCompact (closedCube3 1) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed_cube1 ?_
      intro x hx; rw [Metric.mem_closedBall, dist_zero_right]
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      have hsq0 : (x 0) ^ 2 ≤ 1 := by nlinarith [abs_le.mp h0]
      have hsq1 : (x 1) ^ 2 ≤ 1 := by nlinarith [abs_le.mp h1]
      have hsq2 : (x 2) ^ 2 ≤ 1 := by nlinarith [abs_le.mp h2]
      have hns := hNormSq3 x; nlinarith [norm_nonneg x]
    have hInt_cube1 : interior (closedCube3 1) = openCube3 1 := by
      refine Set.Subset.antisymm ?_ (interior_maximal (fun _ hx i => le_of_lt (hx i)) hOpen_openCube1)
      intro x hx i
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      let d : ℝ := min (ε / 2) 1
      have hd_pos : 0 < d := lt_min (by linarith) (by norm_num)
      have hd_le : d ≤ ε / 2 := min_le_left _ _
      let sgn : ℝ := if 0 ≤ x i then 1 else -1
      let v : R3 :=
        if i.val = 0 then BraidClosure.mkR3 (sgn * d) 0 0
        else if i.val = 1 then BraidClosure.mkR3 0 (sgn * d) 0
        else BraidClosure.mkR3 0 0 (sgn * d)
      have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have hInBall : x + v ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_self_add_left]
        have hns : ‖v‖ ^ 2 = d ^ 2 := by
          rw [hNormSq3]; fin_cases i <;> dsimp [v, BraidClosure.mkR3] <;> nlinarith [hsgn_sq]
        nlinarith [norm_nonneg v]
      have hcoord_le : |(x + v) i| ≤ 1 := (interior_subset (hBall hInBall)) i
      have hvi : v i = sgn * d := by fin_cases i <;> rfl
      have hxvi : (x + v) i = x i + sgn * d := by change x i + v i = _; rw [hvi]
      rw [hxvi] at hcoord_le; dsimp only [sgn] at hcoord_le
      split_ifs at hcoord_le with hnonneg
      · rw [abs_of_nonneg hnonneg]; rw [abs_of_nonneg (by linarith)] at hcoord_le; linarith
      · rw [abs_of_neg (not_le.mp hnonneg)]; rw [abs_of_neg (by linarith)] at hcoord_le; linarith
    have hCubeCell_eq : polyCellSet (pullbackCubePlanes 1) = closedCube3 1 := by
      ext x
      simp only [polyCellSet, pullbackCubePlanes, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, hInner3]; dsimp [BraidClosure.mkR3]
      constructor
      · rintro ⟨h0p, h0m, h1p, h1m, h2p, h2m⟩ i
        fin_cases i
        · change |x 0| ≤ 1; rw [abs_le]; exact ⟨by linarith, by linarith⟩
        · change |x 1| ≤ 1; rw [abs_le]; exact ⟨by linarith, by linarith⟩
        · change |x 2| ≤ 1; rw [abs_le]; exact ⟨by linarith, by linarith⟩
      · intro hx
        have h0 := abs_le.mp (hx 0); have h1 := abs_le.mp (hx 1); have h2 := abs_le.mp (hx 2)
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hPart_cube1 : IsPolyCellPartition (closedCube3 1) [pullbackCubePlanes 1] := by
      refine ⟨?_, ?_, ?_⟩
      · intro H hH; simp only [List.mem_singleton] at hH; subst hH
        rw [hCubeCell_eq, hInt_cube1]; exact ⟨0, fun i => by simp⟩
      · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
      · ext x; simp only [List.mem_singleton, exists_eq_left, Set.mem_ofPred_eq, hCubeCell_eq]
    exact ⟨hCont_coord, hInner3, hNormSq3, hOpen_openCube1, hClosed_cube1,
      hComp_cube1, hInt_cube1, hCubeCell_eq, hPart_cube1⟩
  have hModel : wfe_ModelAnnBandAndCornerProp := by
    clear hInt_Gmid hEndIn_Gmid hEndOut_Gmid hImg_Gmid hInj_Gmid hOri_Gmid
      hα₀_le hα₀_pos hc hInv_βin hInv_βout hMaps_Φcol hPA_Φcol hDisj_β
      hInOin_βin hProp_βin hEq_βin hMaps_βin hInj_βin hOri_βin
      hAvoid_βout hProp_βout hEq_βout hMaps_βout hInj_βout hOri_βout
      hMan_W hσ_ori hBdry_in hImg_in hInj_in hPA_in
      hDisj_out hBdry_out hInj_out hPA_out hPart_W hSub_mid hFr_W hInt_W
      hSub_Nin hInt_N hSub_Osub hOpen_Osub hInt_V hSub_Oin hOpen_Oin hComp_V
      G_mid Φ_col β_in β_out α₀ c σ_ori b_in b_out cells_W O_sub N_in O_in V_out hTK
    classical
    have hCont_dist : Continuous plTorusDist := by
      unfold plTorusDist
      exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
        (hCont_coord 2).abs)
    have hSepDisj : ∀ {S₁ S₂ : Set R3} (w : R3) (c : ℝ),
        w ≠ 0 →
        (∀ x ∈ S₁, inner ℝ w x ≤ c) →
        (∀ x ∈ S₂, c ≤ inner ℝ w x) →
        Disjoint (interior S₁) (interior S₂) := by
      intro S₁ S₂ w c hw h1 h2
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₁
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let δ : ℝ := ε / (2 * ‖w‖)
      have hδ : 0 < δ := div_pos hε (by linarith)
      have hInBall : x + δ • w ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (le_of_lt hδ)]
        have heq : δ * ‖w‖ = ε / 2 := by dsimp [δ]; field_simp [ne_of_gt hwn]
        linarith
      have hle : inner ℝ w (x + δ • w) ≤ c := h1 _ (interior_subset (hBall hInBall))
      have hge : c ≤ inner ℝ w x := h2 x (interior_subset hx₂)
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
      have hpos_prod : 0 < δ * ‖w‖ ^ 2 := mul_pos hδ (sq_pos_of_pos hwn)
      linarith
    have hPart1 : ∀ ρ₁ ρ₂ s_lo s_hi : ℝ,
        0 < ρ₁ → ρ₁ < ρ₂ → ρ₂ ≤ 3 / 4 →
        -(5 / 16 : ℝ) ≤ s_lo → s_lo < s_hi → s_hi ≤ 5 / 16 →
        (∀ u ∈ wfe_annEastBand ρ₁ ρ₂ s_lo s_hi,
          5 / 4 ≤ u 0 ∧ plTorusDist u = max (|u 0 - 2|) (|u 2|)) ∧
        IsClosed (wfe_annEastBand ρ₁ ρ₂ s_lo s_hi) ∧
        IsCompact (wfe_annEastBand ρ₁ ρ₂ s_lo s_hi) ∧
        interior (wfe_annEastBand ρ₁ ρ₂ s_lo s_hi) =
          {u : R3 | ρ₁ < plTorusDist u ∧ plTorusDist u < ρ₂ ∧
            0 < u 0 ∧ s_lo < u 1 ∧ u 1 < s_hi} ∧
        IsPreconnected (interior (wfe_annEastBand ρ₁ ρ₂ s_lo s_hi)) ∧
        (∃ cells : List PolyCell3, IsPolyCellPartition (wfe_annEastBand ρ₁ ρ₂ s_lo s_hi) cells) := by
      intro ρ₁ ρ₂ s_lo s_hi hρ₁_pos hρ₁₂ hρ₂_le hs_lo hs_lh hs_hi
      let B : Set R3 := wfe_annEastBand ρ₁ ρ₂ s_lo s_hi
      have hDec : ∀ u ∈ B, 5 / 4 ≤ u 0 ∧ plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
        rintro u ⟨_, hu_hi, hu0, hu1a, hu1b⟩
        have hm_sub : |max (|u 0|) (|u 1|) - 2| ≤ 3 / 4 :=
          le_trans (le_max_left _ _) (le_trans hu_hi hρ₂_le)
        have hm_lo : 5 / 4 ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp hm_sub).1]
        have hu1_abs : |u 1| ≤ 5 / 16 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hm_eq : max (|u 0|) (|u 1|) = u 0 := by
          rcases le_total (|u 0|) (|u 1|) with hle | hge
          · exfalso; rw [max_eq_right hle] at hm_lo; linarith
          · rw [max_eq_left hge, abs_of_nonneg hu0]
        rw [hm_eq] at hm_lo
        exact ⟨hm_lo, by dsimp only [plTorusDist]; rw [hm_eq]⟩
      have hClosed : IsClosed B :=
        (isClosed_le continuous_const hCont_dist).inter
          ((isClosed_le hCont_dist continuous_const).inter
            ((isClosed_le continuous_const (hCont_coord 0)).inter
              ((isClosed_le continuous_const (hCont_coord 1)).inter
                (isClosed_le (hCont_coord 1) continuous_const))))
      have hCompact : IsCompact B := by
        refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 5) hClosed ?_
        intro u hu
        rw [Metric.mem_closedBall, dist_zero_right]
        obtain ⟨hu0_lo, hdist⟩ := hDec u hu
        have h0_sub : |u 0 - 2| ≤ 3 / 4 :=
          le_trans (le_max_left _ _) (hdist ▸ le_trans hu.2.1 hρ₂_le)
        have h2_abs : |u 2| ≤ 3 / 4 :=
          le_trans (le_max_right _ _) (hdist ▸ le_trans hu.2.1 hρ₂_le)
        have hu0_hi : u 0 ≤ 11 / 4 := by linarith [(abs_le.mp h0_sub).2]
        have hsq0 : (u 0) ^ 2 ≤ (11 / 4 : ℝ) ^ 2 := by nlinarith
        have hsq1 : (u 1) ^ 2 ≤ (5 / 16 : ℝ) ^ 2 := by nlinarith [hu.2.2.2.1, hu.2.2.2.2]
        have hsq2 : (u 2) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith [abs_le.mp h2_abs]
        have hns := hNormSq3 u
        nlinarith [norm_nonneg u]
      let U_int : Set R3 :=
        {u : R3 | ρ₁ < plTorusDist u ∧ plTorusDist u < ρ₂ ∧ 0 < u 0 ∧ s_lo < u 1 ∧ u 1 < s_hi}
      have hOpen_Uint : IsOpen U_int :=
        (isOpen_lt continuous_const hCont_dist).inter
          ((isOpen_lt hCont_dist continuous_const).inter
            ((isOpen_lt continuous_const (hCont_coord 0)).inter
              ((isOpen_lt continuous_const (hCont_coord 1)).inter
                (isOpen_lt (hCont_coord 1) continuous_const))))
      have hInt_eq : interior B = U_int := by
        refine Set.Subset.antisymm ?_
          (interior_maximal (fun _ h => ⟨le_of_lt h.1, le_of_lt h.2.1, le_of_lt h.2.2.1,
            le_of_lt h.2.2.2.1, le_of_lt h.2.2.2.2⟩) hOpen_Uint)
        intro u hu
        have huB : u ∈ B := interior_subset hu
        obtain ⟨hu0_lo, hdist_u⟩ := hDec u huB
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
        let d : ℝ := min (ε / 2) (1 / 8)
        have hd_pos : 0 < d := lt_min (by linarith) (by norm_num)
        have hd_le_ε : d ≤ ε / 2 := min_le_left _ _
        have hInBall_vec : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 ≤ d ^ 2 →
            u + BraidClosure.mkR3 a b c ∈ B := by
          intro a b c hsq
          apply interior_subset
          apply hBall
          rw [Metric.mem_ball, dist_self_add_left]
          have hns : ‖BraidClosure.mkR3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
            rw [hNormSq3]; dsimp [BraidClosure.mkR3]
          nlinarith [norm_nonneg (BraidClosure.mkR3 a b c)]
        have hs1 : s_lo < u 1 := by
          have hm := (hInBall_vec 0 (-d) 0 (by ring_nf; exact le_rfl)).2.2.2.1
          change s_lo ≤ u 1 + -d at hm
          linarith
        have hs2 : u 1 < s_hi := by
          have hp := (hInBall_vec 0 d 0 (by ring_nf; exact le_rfl)).2.2.2.2
          change u 1 + d ≤ s_hi at hp
          linarith
        have hd_lt_ρ₂ : plTorusDist u < ρ₂ := by
          rcases lt_or_eq_of_le huB.2.1 with hlt | heq
          · exact hlt
          · exfalso
            rw [hdist_u] at heq
            rcases max_choice (|u 0 - 2|) (|u 2|) with h0_max | h2_max
            · rw [h0_max] at heq
              let sgn : ℝ := if 2 ≤ u 0 then 1 else -1
              have hsgn2 : (sgn * d) ^ 2 + 0 ^ 2 + 0 ^ 2 ≤ d ^ 2 := by
                dsimp [sgn]; split_ifs <;> nlinarith
              have hu' := hInBall_vec (sgn * d) 0 0 hsgn2
              have hd' := (hDec _ hu').2
              have hle' : plTorusDist (u + BraidClosure.mkR3 (sgn * d) 0 0) ≤ ρ₂ := hu'.2.1
              rw [hd'] at hle'
              have h0_le : |(u + BraidClosure.mkR3 (sgn * d) 0 0) 0 - 2| ≤ ρ₂ :=
                le_trans (le_max_left _ _) hle'
              change |u 0 + sgn * d - 2| ≤ ρ₂ at h0_le
              dsimp only [sgn] at h0_le
              split_ifs at h0_le with hge2
              · rw [abs_of_nonneg (by linarith)] at heq
                rw [abs_of_nonneg (by linarith)] at h0_le
                linarith
              · rw [abs_of_neg (by linarith)] at heq
                rw [abs_of_neg (by linarith)] at h0_le
                linarith
            · rw [h2_max] at heq
              let sgn : ℝ := if 0 ≤ u 2 then 1 else -1
              have hsgn2 : 0 ^ 2 + 0 ^ 2 + (sgn * d) ^ 2 ≤ d ^ 2 := by
                dsimp [sgn]; split_ifs <;> nlinarith
              have hu' := hInBall_vec 0 0 (sgn * d) hsgn2
              have hd' := (hDec _ hu').2
              have hle' : plTorusDist (u + BraidClosure.mkR3 0 0 (sgn * d)) ≤ ρ₂ := hu'.2.1
              rw [hd'] at hle'
              have h2_le : |(u + BraidClosure.mkR3 0 0 (sgn * d)) 2| ≤ ρ₂ :=
                le_trans (le_max_right _ _) hle'
              change |u 2 + sgn * d| ≤ ρ₂ at h2_le
              dsimp only [sgn] at h2_le
              split_ifs at h2_le with hge0
              · rw [abs_of_nonneg hge0] at heq
                rw [abs_of_nonneg (by linarith)] at h2_le
                linarith
              · rw [abs_of_neg (not_le.mp hge0)] at heq
                rw [abs_of_neg (by linarith)] at h2_le
                linarith
        have hd_gt_ρ₁ : ρ₁ < plTorusDist u := by
          rcases lt_or_eq_of_le huB.1 with hgt | heq
          · exact hgt
          · exfalso
            let t : ℝ := min (ε / 4) (1 / 2)
            have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
            have ht_le1 : t ≤ ε / 4 := min_le_left _ _
            have ht_le2 : t ≤ 1 / 2 := min_le_right _ _
            let u' : R3 := BraidClosure.mkR3 (2 + (1 - t) * (u 0 - 2)) (u 1) ((1 - t) * u 2)
            have h0_le : |u 0 - 2| ≤ 3 / 4 :=
              le_trans (le_max_left _ _) (hdist_u ▸ le_trans huB.2.1 hρ₂_le)
            have h2_le : |u 2| ≤ 3 / 4 :=
              le_trans (le_max_right _ _) (hdist_u ▸ le_trans huB.2.1 hρ₂_le)
            have hsq0 : (u 0 - 2) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith [abs_le.mp h0_le]
            have hsq2 : (u 2) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith [abs_le.mp h2_le]
            have hu'_ball : u' ∈ Metric.ball u ε := by
              rw [Metric.mem_ball, dist_eq_norm]
              have hns : ‖u' - u‖ ^ 2 = t ^ 2 * ((u 0 - 2) ^ 2 + (u 2) ^ 2) := by
                rw [hNormSq3]
                change (u' 0 - u 0) ^ 2 + (u' 1 - u 1) ^ 2 + (u' 2 - u 2) ^ 2 = _
                dsimp [u', BraidClosure.mkR3]; ring
              nlinarith [norm_nonneg (u' - u)]
            have hu'B : u' ∈ B := interior_subset (hBall hu'_ball)
            have hd' := (hDec u' hu'B).2
            have hge' : ρ₁ ≤ plTorusDist u' := hu'B.1
            rw [hd'] at hge'
            have hval : max (|u' 0 - 2|) (|u' 2|) = (1 - t) * ρ₁ := by
              change max (|(2 + (1 - t) * (u 0 - 2)) - 2|) (|(1 - t) * u 2|) = (1 - t) * ρ₁
              rw [show (2 + (1 - t) * (u 0 - 2)) - 2 = (1 - t) * (u 0 - 2) by ring,
                abs_mul, abs_mul, abs_of_nonneg (by linarith),
                ← mul_max_of_nonneg _ _ (by linarith), ← hdist_u, ← heq]
            rw [hval] at hge'
            nlinarith
        exact ⟨hd_gt_ρ₁, hd_lt_ρ₂, by linarith, hs1, hs2⟩
      have hBoxOpenConv : ∀ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ,
          Convex ℝ {u : R3 | a₀ < u 0 ∧ u 0 < b₀ ∧ a₁ < u 1 ∧ u 1 < b₁ ∧ a₂ < u 2 ∧ u 2 < b₂} := by
        intro a₀ b₀ a₁ b₁ a₂ b₂ x hx y hy α β hα hβ hαβ
        have hLo : ∀ {a c d : ℝ}, a < c → a < d → a < α * c + β * d := by
          intro a c d hc hd
          rcases eq_or_lt_of_le hα with rfl | hαp
          · simp at hαβ; subst hαβ; simp [hd]
          · calc a = (α + β) * a := by rw [hαβ, one_mul]
              _ = α * a + β * a := by ring
              _ < α * c + β * d := add_lt_add_of_lt_of_le
                  (mul_lt_mul_of_pos_left hc hαp) (mul_le_mul_of_nonneg_left (le_of_lt hd) hβ)
        have hHi : ∀ {b c d : ℝ}, c < b → d < b → α * c + β * d < b := by
          intro b c d hc hd
          rcases eq_or_lt_of_le hα with rfl | hαp
          · simp at hαβ; subst hαβ; simp [hd]
          · calc α * c + β * d
                < α * b + β * b := add_lt_add_of_lt_of_le
                  (mul_lt_mul_of_pos_left hc hαp) (mul_le_mul_of_nonneg_left (le_of_lt hd) hβ)
              _ = (α + β) * b := by ring
              _ = b := by rw [hαβ, one_mul]
        exact ⟨hLo hx.1 hy.1, hHi hx.2.1 hy.2.1,
          hLo hx.2.2.1 hy.2.2.1, hHi hx.2.2.2.1 hy.2.2.2.1,
          hLo hx.2.2.2.2.1 hy.2.2.2.2.1, hHi hx.2.2.2.2.2 hy.2.2.2.2.2⟩
      let B_E := {u : R3 | 2 + ρ₁ < u 0 ∧ u 0 < 2 + ρ₂ ∧ s_lo < u 1 ∧ u 1 < s_hi ∧ -ρ₂ < u 2 ∧ u 2 < ρ₂}
      let B_N := {u : R3 | 2 - ρ₂ < u 0 ∧ u 0 < 2 + ρ₂ ∧ s_lo < u 1 ∧ u 1 < s_hi ∧ ρ₁ < u 2 ∧ u 2 < ρ₂}
      let B_W := {u : R3 | 2 - ρ₂ < u 0 ∧ u 0 < 2 - ρ₁ ∧ s_lo < u 1 ∧ u 1 < s_hi ∧ -ρ₂ < u 2 ∧ u 2 < ρ₂}
      let B_S := {u : R3 | 2 - ρ₂ < u 0 ∧ u 0 < 2 + ρ₂ ∧ s_lo < u 1 ∧ u 1 < s_hi ∧ -ρ₂ < u 2 ∧ u 2 < -ρ₁}
      let r_mid : ℝ := (ρ₁ + ρ₂) / 2
      let s_mid : ℝ := (s_lo + s_hi) / 2
      have hPre_EN : IsPreconnected (B_E ∪ B_N) :=
        (hBoxOpenConv _ _ _ _ _ _).isPreconnected.union (BraidClosure.mkR3 (2 + r_mid) s_mid r_mid)
          (by dsimp [B_E, BraidClosure.mkR3, r_mid, s_mid]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
          (by dsimp [B_N, BraidClosure.mkR3, r_mid, s_mid]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
          (hBoxOpenConv _ _ _ _ _ _).isPreconnected
      have hPre_ENW : IsPreconnected ((B_E ∪ B_N) ∪ B_W) :=
        hPre_EN.union (BraidClosure.mkR3 (2 - r_mid) s_mid r_mid)
          (Or.inr (by dsimp [B_N, BraidClosure.mkR3, r_mid, s_mid]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩))
          (by dsimp [B_W, BraidClosure.mkR3, r_mid, s_mid]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
          (hBoxOpenConv _ _ _ _ _ _).isPreconnected
      have hPre_ENWS : IsPreconnected (((B_E ∪ B_N) ∪ B_W) ∪ B_S) :=
        hPre_ENW.union (BraidClosure.mkR3 (2 - r_mid) s_mid (-r_mid))
          (Or.inr (by dsimp [B_W, BraidClosure.mkR3, r_mid, s_mid]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩))
          (by dsimp [B_S, BraidClosure.mkR3, r_mid, s_mid]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
          (hBoxOpenConv _ _ _ _ _ _).isPreconnected
      have hUint_boxes : U_int = (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
        ext u; constructor
        · intro hu
          have huB : u ∈ B :=
            ⟨le_of_lt hu.1, le_of_lt hu.2.1, le_of_lt hu.2.2.1, le_of_lt hu.2.2.2.1, le_of_lt hu.2.2.2.2⟩
          have hdist := (hDec u huB).2
          have h0_lt : |u 0 - 2| < ρ₂ := lt_of_le_of_lt (le_max_left _ _) (hdist ▸ hu.2.1)
          have h2_lt : |u 2| < ρ₂ := lt_of_le_of_lt (le_max_right _ _) (hdist ▸ hu.2.1)
          rcases abs_lt.mp h0_lt with ⟨h0a, h0b⟩
          rcases abs_lt.mp h2_lt with ⟨h2a, h2b⟩
          have hmax_gt : ρ₁ < max (|u 0 - 2|) (|u 2|) := hdist ▸ hu.1
          rcases lt_max_iff.mp hmax_gt with h0_big | h2_big
          · rcases lt_abs.mp h0_big with hpos | hneg
            · exact Or.inl (Or.inl (Or.inl ⟨by linarith, by linarith, hu.2.2.2.1, hu.2.2.2.2, h2a, h2b⟩))
            · exact Or.inl (Or.inr ⟨by linarith, by linarith, hu.2.2.2.1, hu.2.2.2.2, h2a, h2b⟩)
          · rcases lt_abs.mp h2_big with hpos | hneg
            · exact Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith, hu.2.2.2.1, hu.2.2.2.2, hpos, h2b⟩))
            · exact Or.inr ⟨by linarith, by linarith, hu.2.2.2.1, hu.2.2.2.2, h2a, by linarith⟩
        · intro hu
          have h_all : 2 - ρ₂ < u 0 ∧ u 0 < 2 + ρ₂ ∧ s_lo < u 1 ∧ u 1 < s_hi ∧
              -ρ₂ < u 2 ∧ u 2 < ρ₂ ∧ ρ₁ < max (|u 0 - 2|) (|u 2|) := by
            rcases hu with ((hE | hN) | hW) | hS
            · exact ⟨by linarith [hE.1], hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2,
                lt_of_lt_of_le (by linarith [le_abs_self (u 0 - 2), hE.1]) (le_max_left _ _)⟩
            · exact ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1, by linarith [hN.2.2.2.2.1], hN.2.2.2.2.2,
                lt_of_lt_of_le (by linarith [le_abs_self (u 2), hN.2.2.2.2.1]) (le_max_right _ _)⟩
            · exact ⟨hW.1, by linarith [hW.2.1], hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2,
                lt_of_lt_of_le (by linarith [neg_le_abs (u 0 - 2), hW.2.1]) (le_max_left _ _)⟩
            · exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, by linarith [hS.2.2.2.2.2],
                lt_of_lt_of_le (by linarith [neg_le_abs (u 2), hS.2.2.2.2.2]) (le_max_right _ _)⟩
          have hu0_lo : 5 / 4 < u 0 := by linarith [h_all.1]
          have hu1_abs : |u 1| < 5 / 16 := abs_lt.mpr ⟨by linarith [h_all.2.2.1], by linarith [h_all.2.2.2.1]⟩
          have hm : max (|u 0|) (|u 1|) = u 0 := by
            rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
          have hd : plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
            dsimp only [plTorusDist]; rw [hm]
          refine ⟨hd ▸ h_all.2.2.2.2.2.2, ?_, by linarith, h_all.2.2.1, h_all.2.2.2.1⟩
          rw [hd]
          exact max_lt (abs_lt.mpr ⟨by linarith [h_all.1], by linarith [h_all.2.1]⟩)
            (abs_lt.mpr ⟨h_all.2.2.2.2.1, h_all.2.2.2.2.2.1⟩)
      have hPreconn : IsPreconnected (interior B) := by
        rw [hInt_eq, hUint_boxes]; exact hPre_ENWS
      let cellR : PolyCell3 :=
        [(BraidClosure.mkR3 (-1) 0 0, -(2 + ρ₁)), (BraidClosure.mkR3 1 0 0, 2 + ρ₂),
         (BraidClosure.mkR3 (-1) 0 1, -2), (BraidClosure.mkR3 (-1) 0 (-1), -2),
         (BraidClosure.mkR3 0 (-1) 0, -s_lo), (BraidClosure.mkR3 0 1 0, s_hi)]
      let cellL : PolyCell3 :=
        [(BraidClosure.mkR3 1 0 0, 2 - ρ₁), (BraidClosure.mkR3 (-1) 0 0, -(2 - ρ₂)),
         (BraidClosure.mkR3 1 0 1, 2), (BraidClosure.mkR3 1 0 (-1), 2),
         (BraidClosure.mkR3 0 (-1) 0, -s_lo), (BraidClosure.mkR3 0 1 0, s_hi)]
      let cellT : PolyCell3 :=
        [(BraidClosure.mkR3 0 0 (-1), -ρ₁), (BraidClosure.mkR3 0 0 1, ρ₂),
         (BraidClosure.mkR3 1 0 (-1), 2), (BraidClosure.mkR3 (-1) 0 (-1), -2),
         (BraidClosure.mkR3 0 (-1) 0, -s_lo), (BraidClosure.mkR3 0 1 0, s_hi)]
      let cellB : PolyCell3 :=
        [(BraidClosure.mkR3 0 0 1, -ρ₁), (BraidClosure.mkR3 0 0 (-1), ρ₂),
         (BraidClosure.mkR3 1 0 1, 2), (BraidClosure.mkR3 (-1) 0 1, -2),
         (BraidClosure.mkR3 0 (-1) 0, -s_lo), (BraidClosure.mkR3 0 1 0, s_hi)]
      have hMemR : ∀ x : R3, x ∈ polyCellSet cellR ↔
          ρ₁ ≤ x 0 - 2 ∧ x 0 - 2 ≤ ρ₂ ∧ x 2 ≤ x 0 - 2 ∧ -x 2 ≤ x 0 - 2 ∧ s_lo ≤ x 1 ∧ x 1 ≤ s_hi := by
        intro x; simp only [polyCellSet, cellR, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, hInner3]; dsimp [BraidClosure.mkR3]
        constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      have hMemL : ∀ x : R3, x ∈ polyCellSet cellL ↔
          ρ₁ ≤ 2 - x 0 ∧ 2 - x 0 ≤ ρ₂ ∧ x 2 ≤ 2 - x 0 ∧ -x 2 ≤ 2 - x 0 ∧ s_lo ≤ x 1 ∧ x 1 ≤ s_hi := by
        intro x; simp only [polyCellSet, cellL, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, hInner3]; dsimp [BraidClosure.mkR3]
        constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      have hMemT : ∀ x : R3, x ∈ polyCellSet cellT ↔
          ρ₁ ≤ x 2 ∧ x 2 ≤ ρ₂ ∧ x 0 - 2 ≤ x 2 ∧ 2 - x 0 ≤ x 2 ∧ s_lo ≤ x 1 ∧ x 1 ≤ s_hi := by
        intro x; simp only [polyCellSet, cellT, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, hInner3]; dsimp [BraidClosure.mkR3]
        constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      have hMemB : ∀ x : R3, x ∈ polyCellSet cellB ↔
          ρ₁ ≤ -x 2 ∧ -x 2 ≤ ρ₂ ∧ x 0 - 2 ≤ -x 2 ∧ 2 - x 0 ≤ -x 2 ∧ s_lo ≤ x 1 ∧ x 1 ≤ s_hi := by
        intro x; simp only [polyCellSet, cellB, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, hInner3]; dsimp [BraidClosure.mkR3]
        constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      have hStrictCellOpen : ∀ H : PolyCell3,
          IsOpen {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} ∧
          {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} ⊆ interior (polyCellSet H) := by
        intro H
        have hOp : IsOpen {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} := by
          induction H with
          | nil => simp
          | cons p ps ih =>
            have hEq : {x : R3 | ∀ q ∈ p :: ps, inner ℝ q.1 x < q.2} =
                {x : R3 | inner ℝ p.1 x < p.2} ∩ {x : R3 | ∀ q ∈ ps, inner ℝ q.1 x < q.2} := by
              ext x; simp
            rw [hEq]
            have hCont_in : Continuous (fun x : R3 => inner ℝ p.1 x) := by
              have heq : (fun x : R3 => inner ℝ p.1 x) =
                  fun x : R3 => p.1 0 * x 0 + p.1 1 * x 1 + p.1 2 * x 2 := by
                ext x; exact hInner3 p.1 x
              rw [heq]
              exact (((continuous_const.mul (hCont_coord 0)).add
                (continuous_const.mul (hCont_coord 1))).add
                (continuous_const.mul (hCont_coord 2)))
            exact (isOpen_lt hCont_in continuous_const).inter ih
        exact ⟨hOp, interior_maximal (fun _ hx p hp => le_of_lt (hx p hp)) hOp⟩
      have hNeR : (interior (polyCellSet cellR)).Nonempty := by
        refine ⟨BraidClosure.mkR3 (2 + r_mid) s_mid 0, (hStrictCellOpen cellR).2 ?_⟩
        simp only [Set.mem_setOf_eq, cellR, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, hInner3]; dsimp [BraidClosure.mkR3, r_mid, s_mid]
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      have hNeL : (interior (polyCellSet cellL)).Nonempty := by
        refine ⟨BraidClosure.mkR3 (2 - r_mid) s_mid 0, (hStrictCellOpen cellL).2 ?_⟩
        simp only [Set.mem_setOf_eq, cellL, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, hInner3]; dsimp [BraidClosure.mkR3, r_mid, s_mid]
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      have hNeT : (interior (polyCellSet cellT)).Nonempty := by
        refine ⟨BraidClosure.mkR3 2 s_mid r_mid, (hStrictCellOpen cellT).2 ?_⟩
        simp only [Set.mem_setOf_eq, cellT, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, hInner3]; dsimp [BraidClosure.mkR3, r_mid, s_mid]
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      have hNeB : (interior (polyCellSet cellB)).Nonempty := by
        refine ⟨BraidClosure.mkR3 2 s_mid (-r_mid), (hStrictCellOpen cellB).2 ?_⟩
        simp only [Set.mem_setOf_eq, cellB, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, hInner3]; dsimp [BraidClosure.mkR3, r_mid, s_mid]
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      have hW_ne : ∀ a b c : ℝ, a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 → BraidClosure.mkR3 a b c ≠ 0 := by
        intro a b c h h0
        have h0' : (BraidClosure.mkR3 a b c) 0 = 0 := congrArg (fun x : R3 => x 0) h0
        have h1' : (BraidClosure.mkR3 a b c) 1 = 0 := congrArg (fun x : R3 => x 1) h0
        have h2' : (BraidClosure.mkR3 a b c) 2 = 0 := congrArg (fun x : R3 => x 2) h0
        dsimp [BraidClosure.mkR3] at h0' h1' h2'
        rcases h with ha | hb | hc
        · exact ha h0'
        · exact hb h1'
        · exact hc h2'
      have hDisj_RL : Disjoint (interior (polyCellSet cellR)) (interior (polyCellSet cellL)) :=
        (hSepDisj (BraidClosure.mkR3 1 0 0) 2 (hW_ne 1 0 0 (Or.inl one_ne_zero))
          (fun x hx => by rw [hInner3]; dsimp [BraidClosure.mkR3]; linarith [(hMemL x).mp hx])
          (fun x hx => by rw [hInner3]; dsimp [BraidClosure.mkR3]; linarith [(hMemR x).mp hx])).symm
      have hDisj_RT : Disjoint (interior (polyCellSet cellR)) (interior (polyCellSet cellT)) :=
        hSepDisj (BraidClosure.mkR3 (-1) 0 1) (-2) (hW_ne (-1) 0 1 (Or.inl (by norm_num)))
          (fun x hx => by rw [hInner3]; dsimp [BraidClosure.mkR3]; linarith [(hMemR x).mp hx])
          (fun x hx => by rw [hInner3]; dsimp [BraidClosure.mkR3]; linarith [(hMemT x).mp hx])
      have hDisj_RB : Disjoint (interior (polyCellSet cellR)) (interior (polyCellSet cellB)) :=
        hSepDisj (BraidClosure.mkR3 (-1) 0 (-1)) (-2) (hW_ne (-1) 0 (-1) (Or.inl (by norm_num)))
          (fun x hx => by rw [hInner3]; dsimp [BraidClosure.mkR3]; linarith [(hMemR x).mp hx])
          (fun x hx => by rw [hInner3]; dsimp [BraidClosure.mkR3]; linarith [(hMemB x).mp hx])
      have hDisj_LT : Disjoint (interior (polyCellSet cellL)) (interior (polyCellSet cellT)) :=
        hSepDisj (BraidClosure.mkR3 1 0 1) 2 (hW_ne 1 0 1 (Or.inl one_ne_zero))
          (fun x hx => by rw [hInner3]; dsimp [BraidClosure.mkR3]; linarith [(hMemL x).mp hx])
          (fun x hx => by rw [hInner3]; dsimp [BraidClosure.mkR3]; linarith [(hMemT x).mp hx])
      have hDisj_LB : Disjoint (interior (polyCellSet cellL)) (interior (polyCellSet cellB)) :=
        hSepDisj (BraidClosure.mkR3 1 0 (-1)) 2 (hW_ne 1 0 (-1) (Or.inl one_ne_zero))
          (fun x hx => by rw [hInner3]; dsimp [BraidClosure.mkR3]; linarith [(hMemL x).mp hx])
          (fun x hx => by rw [hInner3]; dsimp [BraidClosure.mkR3]; linarith [(hMemB x).mp hx])
      have hDisj_TB : Disjoint (interior (polyCellSet cellT)) (interior (polyCellSet cellB)) :=
        (hSepDisj (BraidClosure.mkR3 0 0 1) 0 (hW_ne 0 0 1 (Or.inr (Or.inr one_ne_zero)))
          (fun x hx => by rw [hInner3]; dsimp [BraidClosure.mkR3]; linarith [(hMemB x).mp hx])
          (fun x hx => by rw [hInner3]; dsimp [BraidClosure.mkR3]; linarith [(hMemT x).mp hx])).symm
      refine ⟨hDec, hClosed, hCompact, hInt_eq, hPreconn, [cellR, cellL, cellT, cellB], ?_, ?_, ?_⟩
      · intro H hH
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
        rcases hH with rfl | rfl | rfl | rfl
        · exact hNeR
        · exact hNeL
        · exact hNeT
        · exact hNeB
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
        · exact hDisj_RL
        · exact hDisj_RT
        · exact hDisj_RB
        · exact hDisj_RL.symm
        · exact hDisj_LT
        · exact hDisj_LB
        · exact hDisj_RT.symm
        · exact hDisj_LT.symm
        · exact hDisj_TB
        · exact hDisj_RB.symm
        · exact hDisj_LB.symm
        · exact hDisj_TB.symm
      · ext x
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          Set.mem_setOf_eq, hMemR, hMemL, hMemT, hMemB]
        constructor
        · intro hxB
          obtain ⟨_, hd⟩ := hDec x hxB
          have hd_lo : ρ₁ ≤ max (|x 0 - 2|) (|x 2|) := hd ▸ hxB.1
          have hd_hi : max (|x 0 - 2|) (|x 2|) ≤ ρ₂ := hd ▸ hxB.2.1
          rcases le_total (|x 2|) (|x 0 - 2|) with h02 | h20
          · rw [max_eq_left h02] at hd_lo hd_hi
            rcases abs_le.mp h02 with ⟨h2a, h2b⟩
            rcases le_total 2 (x 0) with hx0 | hx0
            · rw [abs_of_nonneg (by linarith)] at hd_lo hd_hi h2a h2b
              exact Or.inl ⟨hd_lo, hd_hi, h2b, by linarith, hxB.2.2.2.1, hxB.2.2.2.2⟩
            · rw [abs_of_nonpos (by linarith)] at hd_lo hd_hi h2a h2b
              exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith,
                hxB.2.2.2.1, hxB.2.2.2.2⟩)
          · rw [max_eq_right h20] at hd_lo hd_hi
            rcases abs_le.mp h20 with ⟨h0a, h0b⟩
            rcases le_total 0 (x 2) with hx2 | hx2
            · rw [abs_of_nonneg hx2] at hd_lo hd_hi h0a h0b
              exact Or.inr (Or.inr (Or.inl ⟨hd_lo, hd_hi, h0b, by linarith,
                hxB.2.2.2.1, hxB.2.2.2.2⟩))
            · rw [abs_of_nonpos hx2] at hd_lo hd_hi h0a h0b
              exact Or.inr (Or.inr (Or.inr ⟨hd_lo, hd_hi, h0b, by linarith,
                hxB.2.2.2.1, hxB.2.2.2.2⟩))
        · intro hCells
          have hBounds : ρ₁ ≤ max (|x 0 - 2|) (|x 2|) ∧ max (|x 0 - 2|) (|x 2|) ≤ ρ₂ ∧
              2 - ρ₂ ≤ x 0 ∧ s_lo ≤ x 1 ∧ x 1 ≤ s_hi := by
            rcases hCells with hR | hL | hT | hBc
            · have habs0 : |x 0 - 2| = x 0 - 2 := abs_of_nonneg (by linarith [hR.1])
              have habs2 : |x 2| ≤ x 0 - 2 := abs_le.mpr ⟨by linarith [hR.2.2.2.1], hR.2.2.1⟩
              rw [habs0, max_eq_left habs2]
              exact ⟨hR.1, hR.2.1, by linarith [hR.1], hR.2.2.2.2.1, hR.2.2.2.2.2⟩
            · have habs0 : |x 0 - 2| = 2 - x 0 := by
                rw [show x 0 - 2 = -(2 - x 0) by ring, abs_neg, abs_of_nonneg (by linarith [hL.1])]
              have habs2 : |x 2| ≤ 2 - x 0 := abs_le.mpr ⟨by linarith [hL.2.2.2.1], hL.2.2.1⟩
              rw [habs0, max_eq_left habs2]
              exact ⟨hL.1, hL.2.1, by linarith [hL.2.1], hL.2.2.2.2.1, hL.2.2.2.2.2⟩
            · have habs2 : |x 2| = x 2 := abs_of_nonneg (by linarith [hT.1])
              have habs0 : |x 0 - 2| ≤ x 2 := abs_le.mpr ⟨by linarith [hT.2.2.2.1], hT.2.2.1⟩
              rw [habs2, max_eq_right habs0]
              exact ⟨hT.1, hT.2.1, by linarith [hT.2.2.2.1, hT.2.1], hT.2.2.2.2.1, hT.2.2.2.2.2⟩
            · have habs2 : |x 2| = -x 2 := abs_of_nonpos (by linarith [hBc.1])
              have habs0 : |x 0 - 2| ≤ -x 2 := abs_le.mpr ⟨by linarith [hBc.2.2.2.1], hBc.2.2.1⟩
              rw [habs2, max_eq_right habs0]
              exact ⟨hBc.1, hBc.2.1, by linarith [hBc.2.2.2.1, hBc.2.1], hBc.2.2.2.2.1, hBc.2.2.2.2.2⟩
          have hx0_lo : 5 / 4 ≤ x 0 := by linarith [hBounds.2.2.1]
          have hx1_abs : |x 1| ≤ 5 / 16 := abs_le.mpr ⟨by linarith [hBounds.2.2.2.1], by linarith [hBounds.2.2.2.2]⟩
          have hm : max (|x 0|) (|x 1|) = x 0 := by
            rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
          have hd : plTorusDist x = max (|x 0 - 2|) (|x 2|) := by
            dsimp only [plTorusDist]; rw [hm]
          exact ⟨hd ▸ hBounds.1, hd ▸ hBounds.2.1, by linarith, hBounds.2.2.2.1, hBounds.2.2.2.2⟩
    let F2 : ℝ → ℝ → ℝ × ℝ := fun a b => (a - b, min a b)
    let F2_inv : ℝ → ℝ → ℝ × ℝ := fun x y => (y + max x 0, y + max (-x) 0)
    let G2 : ℝ → ℝ → ℝ × ℝ := fun a b => (a - b, max a b)
    let G2_inv : ℝ → ℝ → ℝ × ℝ := fun x y => (y - max (-x) 0, y - max x 0)
    let F3 : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ := fun a b c =>
      let p := F2 a b; let q := F2 p.2 c; (p.1, q.1, q.2)
    let F3_inv : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ := fun x₀ x₁ x₂ =>
      let q := F2_inv x₁ x₂; let p := F2_inv x₀ q.1; (p.1, p.2, q.2)
    let H3 : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ := fun a b c =>
      let p := G2 a b; let q := F2 p.2 c; (p.1, q.1, q.2)
    let H3_inv : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ := fun x₀ x₁ x₂ =>
      let q := F2_inv x₁ x₂; let p := G2_inv x₀ q.1; (p.1, p.2, q.2)
    have hF2_left : ∀ a b : ℝ, F2_inv (F2 a b).1 (F2 a b).2 = (a, b) := by
      intro a b; dsimp only [F2, F2_inv]
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_right (by linarith), max_eq_left (by linarith)]; ext <;> dsimp <;> ring
      · rw [min_eq_right h, max_eq_left (by linarith), max_eq_right (by linarith)]; ext <;> dsimp <;> ring
    have hF2_right : ∀ x y : ℝ, F2 (F2_inv x y).1 (F2_inv x y).2 = (x, y) := by
      intro x y; dsimp only [F2, F2_inv]
      rcases le_total x 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), min_eq_left (by linarith)]; ext <;> dsimp <;> ring
      · rw [max_eq_left h, max_eq_right (by linarith), min_eq_right (by linarith)]; ext <;> dsimp <;> ring
    have hF2_bnd : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
        |(F2_inv x y).1| ≤ 2 ∧ |(F2_inv x y).2| ≤ 2 := by
      intro x y hx hy; dsimp only [F2_inv]
      rcases abs_le.mp hx with ⟨hxa, hxb⟩; rcases abs_le.mp hy with ⟨hya, hyb⟩
      rcases le_total x 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rw [max_eq_left h, max_eq_right (by linarith)]
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hG2_left : ∀ a b : ℝ, G2_inv (G2 a b).1 (G2 a b).2 = (a, b) := by
      intro a b; dsimp only [G2, G2_inv]
      rcases le_total a b with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), max_eq_right (by linarith)]; ext <;> dsimp <;> ring
      · rw [max_eq_left h, max_eq_right (by linarith), max_eq_left (by linarith)]; ext <;> dsimp <;> ring
    have hG2_right : ∀ x y : ℝ, G2 (G2_inv x y).1 (G2_inv x y).2 = (x, y) := by
      intro x y; dsimp only [G2, G2_inv]
      rcases le_total x 0 with h | h
      · rw [max_eq_left (by linarith), max_eq_right h, max_eq_right (by linarith)]; ext <;> dsimp <;> ring
      · rw [max_eq_right (by linarith), max_eq_left h, max_eq_left (by linarith)]; ext <;> dsimp <;> ring
    have hG2_bnd : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 2 →
        |(G2_inv x y).1| ≤ 3 ∧ |(G2_inv x y).2| ≤ 3 := by
      intro x y hx hy; dsimp only [G2_inv]
      rcases abs_le.mp hx with ⟨hxa, hxb⟩; rcases abs_le.mp hy with ⟨hya, hyb⟩
      rcases le_total x 0 with h | h
      · rw [max_eq_left (by linarith), max_eq_right h]
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rw [max_eq_right (by linarith), max_eq_left h]
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hF3_left : ∀ a b c : ℝ,
        F3_inv (F3 a b c).1 (F3 a b c).2.1 (F3 a b c).2.2 = (a, b, c) := by
      intro a b c; dsimp only [F3, F3_inv]; rw [hF2_left, hF2_left]
    have hF3_right : ∀ x₀ x₁ x₂ : ℝ,
        F3 (F3_inv x₀ x₁ x₂).1 (F3_inv x₀ x₁ x₂).2.1 (F3_inv x₀ x₁ x₂).2.2 = (x₀, x₁, x₂) := by
      intro x₀ x₁ x₂; dsimp only [F3, F3_inv]; rw [hF2_right, hF2_right]
    have hF3_bnd : ∀ x₀ x₁ x₂ : ℝ, |x₀| ≤ 1 → |x₁| ≤ 1 → |x₂| ≤ 1 →
        |(F3_inv x₀ x₁ x₂).1| ≤ 3 ∧ |(F3_inv x₀ x₁ x₂).2.1| ≤ 3 ∧ |(F3_inv x₀ x₁ x₂).2.2| ≤ 2 := by
      intro x₀ x₁ x₂ h0 h1 h2
      obtain ⟨hq1, hq2⟩ := hF2_bnd x₁ x₂ h1 h2
      let q1 : ℝ := (F2_inv x₁ x₂).1
      rcases abs_le.mp h0 with ⟨h0a, h0b⟩
      rcases abs_le.mp (show |q1| ≤ 2 from hq1) with ⟨hq1a, hq1b⟩
      change |q1 + max x₀ 0| ≤ 3 ∧ |q1 + max (-x₀) 0| ≤ 3 ∧ |(F2_inv x₁ x₂).2| ≤ 2
      rcases le_total x₀ 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩, hq2⟩
      · rw [max_eq_left h, max_eq_right (by linarith)]
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩, hq2⟩
    have hH3_left : ∀ a b c : ℝ,
        H3_inv (H3 a b c).1 (H3 a b c).2.1 (H3 a b c).2.2 = (a, b, c) := by
      intro a b c; dsimp only [H3, H3_inv]; rw [hF2_left, hG2_left]
    have hH3_right : ∀ x₀ x₁ x₂ : ℝ,
        H3 (H3_inv x₀ x₁ x₂).1 (H3_inv x₀ x₁ x₂).2.1 (H3_inv x₀ x₁ x₂).2.2 = (x₀, x₁, x₂) := by
      intro x₀ x₁ x₂; dsimp only [H3, H3_inv]; rw [hG2_right, hF2_right]
    have hH3_bnd : ∀ x₀ x₁ x₂ : ℝ, |x₀| ≤ 1 → |x₁| ≤ 1 → |x₂| ≤ 1 →
        |(H3_inv x₀ x₁ x₂).1| ≤ 3 ∧ |(H3_inv x₀ x₁ x₂).2.1| ≤ 3 ∧ |(H3_inv x₀ x₁ x₂).2.2| ≤ 2 := by
      intro x₀ x₁ x₂ h0 h1 h2; dsimp only [H3_inv]
      obtain ⟨hq1, hq2⟩ := hF2_bnd x₁ x₂ h1 h2
      obtain ⟨hp1, hp2⟩ := hG2_bnd x₀ (F2_inv x₁ x₂).1 h0 hq1
      exact ⟨hp1, hp2, hq2⟩
    have hGPA_const : ∀ d : ℝ, IsGlobalPA (fun _ => d) :=
      fun d => by simpa only [inner_zero_left, zero_add] using hLatFull.1 0 d
    have hGPA_x0 : IsGlobalPA (fun x : R3 => x 0) := by
      have h := hLatFull.1 (BraidClosure.mkR3 1 0 0) 0
      convert h using 1; ext x; rw [hInner3]; dsimp [BraidClosure.mkR3]; ring
    have hGPA_x1 : IsGlobalPA (fun x : R3 => x 1) := by
      have h := hLatFull.1 (BraidClosure.mkR3 0 1 0) 0
      convert h using 1; ext x; rw [hInner3]; dsimp [BraidClosure.mkR3]; ring
    have hGPA_x2 : IsGlobalPA (fun x : R3 => x 2) := by
      have h := hLatFull.1 (BraidClosure.mkR3 0 0 1) 0
      convert h using 1; ext x; rw [hInner3]; dsimp [BraidClosure.mkR3]; ring
    have hGPA_aff1 : ∀ (a b : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a + b * f x) :=
      fun a b f hf => (hLatFull.2.2.1 _ _ (hGPA_const a) (hLatFull.2.1 b f hf)).1
    have hGPA_F2inv : ∀ (fx fy : R3 → ℝ), IsGlobalPA fx → IsGlobalPA fy →
        IsGlobalPA (fun x => (F2_inv (fx x) (fy x)).1) ∧
        IsGlobalPA (fun x => (F2_inv (fx x) (fy x)).2) := by
      intro fx fy hfx hfy
      have hneg : IsGlobalPA (fun x => -fx x) := by
        simpa only [neg_one_mul] using hLatFull.2.1 (-1) fx hfx
      have hm1 := (hLatFull.2.2.1 _ _ hfx (hGPA_const 0)).2.2.1
      have hm2 := (hLatFull.2.2.1 _ _ hneg (hGPA_const 0)).2.2.1
      exact ⟨(hLatFull.2.2.1 _ _ hfy hm1).1, (hLatFull.2.2.1 _ _ hfy hm2).1⟩
    have hGPA_G2inv : ∀ (fx fy : R3 → ℝ), IsGlobalPA fx → IsGlobalPA fy →
        IsGlobalPA (fun x => (G2_inv (fx x) (fy x)).1) ∧
        IsGlobalPA (fun x => (G2_inv (fx x) (fy x)).2) := by
      intro fx fy hfx hfy
      have hneg : IsGlobalPA (fun x => -fx x) := by
        simpa only [neg_one_mul] using hLatFull.2.1 (-1) fx hfx
      have hm1 := (hLatFull.2.2.1 _ _ hneg (hGPA_const 0)).2.2.1
      have hm2 := (hLatFull.2.2.1 _ _ hfx (hGPA_const 0)).2.2.1
      exact ⟨(hLatFull.2.2.1 _ _ hfy hm1).2.1, (hLatFull.2.2.1 _ _ hfy hm2).2.1⟩
    have hGPA_F2 : ∀ (fa fb : R3 → ℝ), IsGlobalPA fa → IsGlobalPA fb →
        IsGlobalPA (fun x => (F2 (fa x) (fb x)).1) ∧
        IsGlobalPA (fun x => (F2 (fa x) (fb x)).2) :=
      fun fa fb hfa hfb => ⟨(hLatFull.2.2.1 _ _ hfa hfb).2.1, (hLatFull.2.2.1 _ _ hfa hfb).2.2.2⟩
    have hGPA_G2 : ∀ (fa fb : R3 → ℝ), IsGlobalPA fa → IsGlobalPA fb →
        IsGlobalPA (fun x => (G2 (fa x) (fb x)).1) ∧
        IsGlobalPA (fun x => (G2 (fa x) (fb x)).2) :=
      fun fa fb hfa hfb => ⟨(hLatFull.2.2.1 _ _ hfa hfb).2.1, (hLatFull.2.2.1 _ _ hfa hfb).2.2.1⟩
    refine ⟨hPart1, ?_⟩
    intro u₀ hu₀_ann hu₀_abs1
    have hu₀_band : u₀ ∈ wfe_annEastBand (1 / 4) (1 / 2) (-(1 / 4)) (1 / 4) :=
      ⟨hu₀_ann.1.1, hu₀_ann.1.2, hu₀_ann.2.1, (abs_le.mp hu₀_ann.2.2).1, (abs_le.mp hu₀_ann.2.2).2⟩
    obtain ⟨_, hdist_u₀⟩ := (hPart1 (1 / 4) (1 / 2) (-(1 / 4)) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 u₀ hu₀_band
    let q₀ : ℝ := u₀ 0 - 2
    let q₂ : ℝ := u₀ 2
    let r₀ : ℝ := max (|q₀|) (|q₂|)
    have hr₀_eq : r₀ = plTorusDist u₀ := hdist_u₀.symm
    have hr₀_lo : 1 / 4 ≤ r₀ := hr₀_eq ▸ hu₀_ann.1.1
    have hr₀_hi : r₀ ≤ 1 / 2 := hr₀_eq ▸ hu₀_ann.1.2
    let s₁ : ℝ := if 0 ≤ u₀ 1 then 1 else -1
    let σ₀ : ℝ := if 0 ≤ q₀ then 1 else -1
    let σ₂ : ℝ := if 0 ≤ q₂ then 1 else -1
    have hs₁_sq : s₁ * s₁ = 1 := by dsimp [s₁]; split_ifs <;> norm_num
    have hσ₀_sq : σ₀ * σ₀ = 1 := by dsimp [σ₀]; split_ifs <;> norm_num
    have hσ₂_sq : σ₂ * σ₂ = 1 := by dsimp [σ₂]; split_ifs <;> norm_num
    have hs₁_abs : |s₁| = 1 := by dsimp [s₁]; split_ifs <;> norm_num
    have hσ₀_abs : |σ₀| = 1 := by dsimp [σ₀]; split_ifs <;> norm_num
    have hσ₂_abs : |σ₂| = 1 := by dsimp [σ₂]; split_ifs <;> norm_num
    have hs₁_val : s₁ * u₀ 1 = 1 / 4 := by
      rw [← hu₀_abs1]; dsimp [s₁]; split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.mp h)]; ring
    have hσ₀_val : σ₀ * q₀ = |q₀| := by
      dsimp [σ₀]; split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.mp h)]; ring
    have hσ₂_val : σ₂ * q₂ = |q₂| := by
      dsimp [σ₂]; split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.mp h)]; ring
    let sw : Bool := decide (|q₀| < |q₂|)
    let S : R3 → R3 := fun v =>
      if sw then BraidClosure.mkR3 (2 + σ₀ * v 2) (s₁ * v 1) (σ₂ * v 0)
      else BraidClosure.mkR3 (2 + σ₀ * v 0) (s₁ * v 1) (σ₂ * v 2)
    let S_inv : R3 → R3 := fun u =>
      if sw then BraidClosure.mkR3 (σ₂ * u 2) (s₁ * u 1) (σ₀ * (u 0 - 2))
      else BraidClosure.mkR3 (σ₀ * (u 0 - 2)) (s₁ * u 1) (σ₂ * u 2)
    have hS_left : ∀ v : R3, S_inv (S v) = v := by
      intro v; dsimp only [S, S_inv]
      by_cases hsw : sw = true
      · simp only [hsw, ↓reduceIte]
        ext i; fin_cases i <;> dsimp [BraidClosure.mkR3]
        · calc σ₂ * (σ₂ * v 0) = (σ₂ * σ₂) * v 0 := by ring
            _ = v 0 := by rw [hσ₂_sq, one_mul]
        · calc s₁ * (s₁ * v 1) = (s₁ * s₁) * v 1 := by ring
            _ = v 1 := by rw [hs₁_sq, one_mul]
        · calc σ₀ * (2 + σ₀ * v 2 - 2) = (σ₀ * σ₀) * v 2 := by ring
            _ = v 2 := by rw [hσ₀_sq, one_mul]
      · simp only [hsw, Bool.false_eq_true, ↓reduceIte]
        ext i; fin_cases i <;> dsimp [BraidClosure.mkR3]
        · calc σ₀ * (2 + σ₀ * v 0 - 2) = (σ₀ * σ₀) * v 0 := by ring
            _ = v 0 := by rw [hσ₀_sq, one_mul]
        · calc s₁ * (s₁ * v 1) = (s₁ * s₁) * v 1 := by ring
            _ = v 1 := by rw [hs₁_sq, one_mul]
        · calc σ₂ * (σ₂ * v 2) = (σ₂ * σ₂) * v 2 := by ring
            _ = v 2 := by rw [hσ₂_sq, one_mul]
    have hS_right : ∀ u : R3, S (S_inv u) = u := by
      intro u; dsimp only [S, S_inv]
      by_cases hsw : sw = true
      · simp only [hsw, ↓reduceIte]
        ext i; fin_cases i <;> dsimp [BraidClosure.mkR3]
        · calc 2 + σ₀ * (σ₀ * (u 0 - 2)) = 2 + (σ₀ * σ₀) * (u 0 - 2) := by ring
            _ = u 0 := by rw [hσ₀_sq]; ring
        · calc s₁ * (s₁ * u 1) = (s₁ * s₁) * u 1 := by ring
            _ = u 1 := by rw [hs₁_sq, one_mul]
        · calc σ₂ * (σ₂ * u 2) = (σ₂ * σ₂) * u 2 := by ring
            _ = u 2 := by rw [hσ₂_sq, one_mul]
      · simp only [hsw, Bool.false_eq_true, ↓reduceIte]
        ext i; fin_cases i <;> dsimp [BraidClosure.mkR3]
        · calc 2 + σ₀ * (σ₀ * (u 0 - 2)) = 2 + (σ₀ * σ₀) * (u 0 - 2) := by ring
            _ = u 0 := by rw [hσ₀_sq]; ring
        · calc s₁ * (s₁ * u 1) = (s₁ * s₁) * u 1 := by ring
            _ = u 1 := by rw [hs₁_sq, one_mul]
        · calc σ₂ * (σ₂ * u 2) = (σ₂ * σ₂) * u 2 := by ring
            _ = u 2 := by rw [hσ₂_sq, one_mul]
    let v_star : R3 := S_inv u₀
    let z₀ : ℝ := v_star 2
    have hv_star_0 : v_star 0 = r₀ := by
      dsimp only [v_star, S_inv, r₀, sw]
      by_cases hlt : |q₀| < |q₂|
      · simp only [decide_eq_true hlt, ↓reduceIte]; dsimp [BraidClosure.mkR3]
        rw [hσ₂_val, max_eq_right (le_of_lt hlt)]
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]; dsimp [BraidClosure.mkR3]
        rw [hσ₀_val, max_eq_left (not_lt.mp hlt)]
    have hv_star_1 : v_star 1 = 1 / 4 := by
      dsimp only [v_star, S_inv]; split_ifs <;> exact hs₁_val
    have hz₀_bounds : 0 ≤ z₀ ∧ z₀ ≤ r₀ := by
      dsimp only [z₀, v_star, S_inv, r₀, sw]
      by_cases hlt : |q₀| < |q₂|
      · simp only [decide_eq_true hlt, ↓reduceIte]; dsimp [BraidClosure.mkR3]
        rw [hσ₀_val]; exact ⟨abs_nonneg _, le_max_left _ _⟩
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]; dsimp [BraidClosure.mkR3]
        rw [hσ₂_val]; exact ⟨abs_nonneg _, le_max_right _ _⟩
    have hInt_ext_eq := (hPart1 (1 / 8) (3 / 4) (-(5 / 16)) (5 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.1
    have hS_box_props : ∀ v : R3,
        |v 0 - r₀| < 1 / 32 → |v 1 - 1 / 4| < 1 / 32 → |v 2 - z₀| < 1 / 32 →
        S v ∈ interior (wfe_annEastBand (1 / 8) (3 / 4) (-(5 / 16)) (5 / 16)) ∧
        (S v ∈ {u : R3 | u ∈ plTorusShell (1 / 4) (1 / 2) ∧ 0 ≤ u 0 ∧ 1 / 4 ≤ |u 1|} ↔
          1 / 4 ≤ max (v 0) (|v 2|) ∧ max (v 0) (|v 2|) ≤ 1 / 2 ∧ 1 / 4 ≤ v 1) := by
      intro v hv0 hv1 hv2
      rcases abs_lt.mp hv0 with ⟨hv0a, hv0b⟩
      rcases abs_lt.mp hv1 with ⟨hv1a, hv1b⟩
      rcases abs_lt.mp hv2 with ⟨hv2a, hv2b⟩
      have hv0_pos : 7 / 32 < v 0 := by linarith
      have hv0_hi : v 0 < 17 / 32 := by linarith
      have hv1_pos : 7 / 32 < v 1 := by linarith
      have hv1_hi : v 1 < 9 / 32 := by linarith
      have hv2_abs : |v 2| < 17 / 32 := abs_lt.mpr ⟨by linarith [hz₀_bounds.1], by linarith [hz₀_bounds.2]⟩
      have hSv1_abs : |(S v) 1| = v 1 := by
        have h1 : (S v) 1 = s₁ * v 1 := by dsimp [S]; split_ifs <;> rfl
        rw [h1, abs_mul, hs₁_abs, one_mul, abs_of_pos (by linarith)]
      have hSv_rad : max (|(S v) 0 - 2|) (|(S v) 2|) = max (v 0) (|v 2|) ∧ 47 / 32 < (S v) 0 := by
        dsimp only [S]
        split_ifs with hsw
        · dsimp [BraidClosure.mkR3]
          have hv0_pos0 : 0 < v 0 := by linarith
          rw [show 2 + σ₀ * v 2 - 2 = σ₀ * v 2 by ring, abs_mul, abs_mul,
            hσ₀_abs, hσ₂_abs, one_mul, one_mul, abs_of_pos hv0_pos0, max_comm]
          have hmul_abs : |σ₀ * v 2| < 17 / 32 := by rwa [abs_mul, hσ₀_abs, one_mul]
          exact ⟨rfl, by linarith [(abs_lt.mp hmul_abs).1]⟩
        · dsimp [BraidClosure.mkR3]
          have hv0_pos0 : 0 < v 0 := by linarith
          rw [show 2 + σ₀ * v 0 - 2 = σ₀ * v 0 by ring, abs_mul, abs_mul,
            hσ₀_abs, hσ₂_abs, one_mul, one_mul, abs_of_pos hv0_pos0]
          have hmul_abs : |σ₀ * v 0| < 17 / 32 := by
            rw [abs_mul, hσ₀_abs, one_mul, abs_of_pos hv0_pos0]; exact hv0_hi
          exact ⟨rfl, by linarith [(abs_lt.mp hmul_abs).1]⟩
      have hSv_max01 : max (|(S v) 0|) (|(S v) 1|) = (S v) 0 := by
        rw [abs_of_pos (by linarith [hSv_rad.2]), hSv1_abs, max_eq_left (by linarith [hSv_rad.2])]
      have hSv_dist : plTorusDist (S v) = max (v 0) (|v 2|) := by
        dsimp only [plTorusDist]; rw [hSv_max01, hSv_rad.1]
      have hmax_lo : 7 / 32 < max (v 0) (|v 2|) := lt_of_lt_of_le hv0_pos (le_max_left _ _)
      have hmax_hi : max (v 0) (|v 2|) < 17 / 32 := max_lt hv0_hi hv2_abs
      refine ⟨?_, ?_⟩
      · rw [hInt_ext_eq, Set.mem_setOf_eq, hSv_dist]
        rcases abs_lt.mp (hSv1_abs ▸ hv1_hi : |(S v) 1| < 9 / 32) with ⟨hs1a, hs1b⟩
        exact ⟨by linarith, by linarith, by linarith [hSv_rad.2], by linarith, by linarith⟩
      · simp only [plTorusShell, Set.mem_setOf_eq, hSv_dist, hSv1_abs]
        have hpos0 : 0 ≤ (S v) 0 := by linarith [hSv_rad.2]
        exact ⟨fun ⟨⟨h1, h2⟩, _, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, hpos0, h3⟩⟩
    have hCanon : ∃ ψ₀ ψ₀_inv : R3 → R3,
        (∀ i : Fin 3, IsGlobalPA (fun x => ψ₀ x i)) ∧
        (∀ i : Fin 3, IsGlobalPA (fun v => ψ₀_inv v i)) ∧
        (∀ x : R3, ψ₀_inv (ψ₀ x) = x) ∧
        (∀ v : R3, ψ₀ (ψ₀_inv v) = v) ∧
        ψ₀ 0 = v_star ∧
        (∀ x ∈ closedCube3 1,
          |ψ₀ x 0 - r₀| < 1 / 32 ∧ |ψ₀ x 1 - 1 / 4| < 1 / 32 ∧ |ψ₀ x 2 - z₀| < 1 / 32 ∧
          ((1 / 4 ≤ max (ψ₀ x 0) (|ψ₀ x 2|) ∧ max (ψ₀ x 0) (|ψ₀ x 2|) ≤ 1 / 2 ∧
            1 / 4 ≤ ψ₀ x 1) ↔ 0 ≤ x 2)) := by
      have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
      have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
      have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
      have hv_eq : BraidClosure.mkR3 r₀ (1 / 4) z₀ = v_star := by
        ext i; fin_cases i
        · exact hv_star_0.symm
        · exact hv_star_1.symm
        · rfl
      clear hPart1 hSepDisj hCont_dist hCont_coord hInner3 hNormSq3
        hOpen_openCube1 hClosed_cube1 hComp_cube1 hInt_cube1 hCubeCell_eq hPart_cube1
        hS_box_props hInt_ext_eq hv_star_1 hv_star_0 hS_right hS_left
        hs₁_val hσ₀_val hσ₂_val hs₁_abs hσ₀_abs hσ₂_abs hs₁_sq hσ₀_sq hσ₂_sq
        hr₀_eq hdist_u₀ hu₀_band hu₀_abs1 hu₀_ann hSubPart
      rcases lt_or_eq_of_le hr₀_lo with hr_gt14 | hr_eq14
      · rcases lt_or_eq_of_le hr₀_hi with hr_lt12 | hr_eq12
        · let δ : ℝ := min (1 / 64) (min ((r₀ - 1 / 4) / 2) ((1 / 2 - r₀) / 2))
          have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
          have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
          have hδ_1 : δ ≤ 1 / 64 := min_le_left _ _
          have hδ_2 : δ ≤ (r₀ - 1 / 4) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
          have hδ_3 : δ ≤ (1 / 2 - r₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
          let ψ₀ : R3 → R3 := fun x => BraidClosure.mkR3 (r₀ + δ * x 0) (1 / 4 + δ * x 2) (z₀ + δ * x 1)
          let ψ₀_inv : R3 → R3 := fun v =>
            BraidClosure.mkR3 (-r₀ / δ + δ⁻¹ * v 0) (-z₀ / δ + δ⁻¹ * v 2) (-(1 / 4) / δ + δ⁻¹ * v 1)
          refine ⟨ψ₀, ψ₀_inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro i; fin_cases i <;> dsimp [ψ₀, BraidClosure.mkR3]
            · exact hGPA_aff1 r₀ δ _ hGPA_x0
            · exact hGPA_aff1 (1 / 4) δ _ hGPA_x2
            · exact hGPA_aff1 z₀ δ _ hGPA_x1
          · intro i; fin_cases i <;> dsimp [ψ₀_inv, BraidClosure.mkR3]
            · exact hGPA_aff1 (-r₀ / δ) δ⁻¹ _ hGPA_x0
            · exact hGPA_aff1 (-z₀ / δ) δ⁻¹ _ hGPA_x2
            · exact hGPA_aff1 (-(1 / 4) / δ) δ⁻¹ _ hGPA_x1
          · intro x; ext i; fin_cases i <;> dsimp [ψ₀, ψ₀_inv, BraidClosure.mkR3] <;> field_simp [hδ_ne] <;> ring
          · intro v; ext i; fin_cases i <;> dsimp [ψ₀, ψ₀_inv, BraidClosure.mkR3] <;> field_simp [hδ_ne] <;> ring
          · dsimp [ψ₀]; simp only [mul_zero, add_zero]; exact hv_eq
          · intro x hx
            have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
            have hb0 : |δ * x 0| ≤ δ := by rw [abs_mul, abs_of_pos hδ_pos]; nlinarith
            have hb1 : |δ * x 1| ≤ δ := by rw [abs_mul, abs_of_pos hδ_pos]; nlinarith
            have hb2 : |δ * x 2| ≤ δ := by rw [abs_mul, abs_of_pos hδ_pos]; nlinarith
            dsimp only [ψ₀]; rw [hMk0, hMk1, hMk2]
            simp only [add_sub_cancel_left]
            refine ⟨by linarith, by linarith, by linarith, ?_⟩
            have hp0_lo : 1 / 4 ≤ r₀ + δ * x 0 := by linarith [(abs_le.mp hb0).1]
            have hp0_hi : r₀ + δ * x 0 ≤ 1 / 2 := by linarith [(abs_le.mp hb0).2]
            have hp2_hi : |z₀ + δ * x 1| ≤ 1 / 2 :=
              abs_le.mpr ⟨by linarith [(abs_le.mp hb1).1, hz₀_bounds.1],
                by linarith [(abs_le.mp hb1).2, hz₀_bounds.2]⟩
            have hm_lo : 1 / 4 ≤ max (r₀ + δ * x 0) (|z₀ + δ * x 1|) := le_trans hp0_lo (le_max_left _ _)
            have hm_hi : max (r₀ + δ * x 0) (|z₀ + δ * x 1|) ≤ 1 / 2 := max_le hp0_hi hp2_hi
            exact ⟨fun ⟨_, _, h3⟩ => by nlinarith, fun hx2_ge => ⟨hm_lo, hm_hi, by nlinarith⟩⟩
        · rcases lt_or_eq_of_le (hr_eq12 ▸ hz₀_bounds.2 : z₀ ≤ 1 / 2) with hz_lt12 | hz_eq12
          · let δ : ℝ := min (1 / 128) ((1 / 2 - z₀) / 4)
            have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
            have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
            have hδ_1 : δ ≤ 1 / 128 := min_le_left _ _
            have hδ_2 : δ ≤ (1 / 2 - z₀) / 4 := min_le_right _ _
            let ψ₀ : R3 → R3 := fun x =>
              let ac := F2_inv (x 0) (x 2)
              BraidClosure.mkR3 (1 / 2 - δ * ac.1) (1 / 4 + δ * ac.2) (z₀ + δ * x 1)
            let ψ₀_inv : R3 → R3 := fun v =>
              let ac := F2 ((1 / 2) / δ + (-δ⁻¹) * v 0) (-(1 / 4) / δ + δ⁻¹ * v 1)
              BraidClosure.mkR3 ac.1 (-z₀ / δ + δ⁻¹ * v 2) ac.2
            refine ⟨ψ₀, ψ₀_inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · obtain ⟨ha, hc⟩ := hGPA_F2inv _ _ hGPA_x0 hGPA_x2
              intro i; fin_cases i <;> dsimp [ψ₀, BraidClosure.mkR3]
              · simpa only [sub_eq_add_neg, neg_mul_eq_neg_mul] using hGPA_aff1 (1 / 2) (-δ) _ ha
              · exact hGPA_aff1 (1 / 4) δ _ hc
              · exact hGPA_aff1 z₀ δ _ hGPA_x1
            · obtain ⟨hx0', hx2'⟩ := hGPA_F2 _ _
                (hGPA_aff1 ((1 / 2) / δ) (-δ⁻¹) _ hGPA_x0)
                (hGPA_aff1 (-(1 / 4) / δ) δ⁻¹ _ hGPA_x1)
              intro i; fin_cases i <;> dsimp [ψ₀_inv, BraidClosure.mkR3]
              · exact hx0'
              · exact hGPA_aff1 (-z₀ / δ) δ⁻¹ _ hGPA_x2
              · exact hx2'
            · intro x
              have ha_eq : (1 / 2) / δ + (-δ⁻¹) * (1 / 2 - δ * (F2_inv (x 0) (x 2)).1) =
                  (F2_inv (x 0) (x 2)).1 := by field_simp [hδ_ne]; ring
              have hc_eq : -(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * (F2_inv (x 0) (x 2)).2) =
                  (F2_inv (x 0) (x 2)).2 := by field_simp [hδ_ne]; ring
              ext i; fin_cases i <;> dsimp [ψ₀, ψ₀_inv, BraidClosure.mkR3]
              · rw [ha_eq, hc_eq, hF2_right]
              · field_simp [hδ_ne]; ring
              · rw [ha_eq, hc_eq, hF2_right]
            · intro v
              let a_v := (1 / 2) / δ + (-δ⁻¹) * v 0
              let c_v := -(1 / 4) / δ + δ⁻¹ * v 1
              have hinv_eq : F2_inv (F2 a_v c_v).1 (F2 a_v c_v).2 = (a_v, c_v) := hF2_left a_v c_v
              ext i; fin_cases i <;> dsimp [ψ₀, ψ₀_inv, BraidClosure.mkR3]
              · change 1 / 2 - δ * (F2_inv (F2 a_v c_v).1 (F2 a_v c_v).2).1 = v 0
                rw [hinv_eq]; dsimp [a_v]; field_simp [hδ_ne]; ring
              · change 1 / 4 + δ * (F2_inv (F2 a_v c_v).1 (F2 a_v c_v).2).2 = v 1
                rw [hinv_eq]; dsimp [c_v]; field_simp [hδ_ne]; ring
              · field_simp [hδ_ne]; ring
            · have hF0 : F2_inv 0 0 = (0, 0) := by dsimp [F2_inv]; simp
              dsimp [ψ₀]; simp only [hF0, mul_zero, sub_zero, add_zero]
              rw [← hv_eq, hr_eq12]
            · intro x hx
              obtain ⟨ha2, hc2⟩ := hF2_bnd (x 0) (x 2) (hx 0) (hx 2)
              have hx1 := hx 1
              have hda : |δ * (F2_inv (x 0) (x 2)).1| ≤ 2 * δ := by
                rw [abs_mul, abs_of_pos hδ_pos]; nlinarith
              have hdc : |δ * (F2_inv (x 0) (x 2)).2| ≤ 2 * δ := by
                rw [abs_mul, abs_of_pos hδ_pos]; nlinarith
              have hd1 : |δ * x 1| ≤ δ := by
                rw [abs_mul, abs_of_pos hδ_pos]; nlinarith
              dsimp only [ψ₀]; rw [hMk0, hMk1, hMk2]
              rw [hr_eq12, show 1 / 2 - δ * (F2_inv (x 0) (x 2)).1 - 1 / 2 = -(δ * (F2_inv (x 0) (x 2)).1) by ring,
                abs_neg, add_sub_cancel_left, add_sub_cancel_left]
              refine ⟨by linarith, by linarith, by linarith, ?_⟩
              have hp0_lo : 1 / 4 ≤ 1 / 2 - δ * (F2_inv (x 0) (x 2)).1 := by linarith [(abs_le.mp hda).2]
              have hp2_lt : |z₀ + δ * x 1| < 1 / 2 :=
                abs_lt.mpr ⟨by linarith [(abs_le.mp hd1).1, hz₀_bounds.1], by linarith [(abs_le.mp hd1).2]⟩
              have hm_lo : 1 / 4 ≤ max (1 / 2 - δ * (F2_inv (x 0) (x 2)).1) (|z₀ + δ * x 1|) :=
                le_trans hp0_lo (le_max_left _ _)
              have hF_x2 : min (F2_inv (x 0) (x 2)).1 (F2_inv (x 0) (x 2)).2 = x 2 :=
                congrArg Prod.snd (hF2_right (x 0) (x 2))
              constructor
              · rintro ⟨_, hm_hi, hc_ge⟩
                have hp0_hi : 1 / 2 - δ * (F2_inv (x 0) (x 2)).1 ≤ 1 / 2 := le_trans (le_max_left _ _) hm_hi
                rw [← hF_x2, le_min_iff]
                exact ⟨by nlinarith, by nlinarith⟩
              · intro hx2_ge
                rw [← hF_x2, le_min_iff] at hx2_ge
                exact ⟨hm_lo, max_le (by nlinarith [hx2_ge.1]) (le_of_lt hp2_lt), by nlinarith [hx2_ge.2]⟩
          · let δ : ℝ := 1 / 128
            have hδ_pos : 0 < δ := by norm_num
            have hδ_ne : δ ≠ 0 := by norm_num
            let ψ₀ : R3 → R3 := fun x =>
              let abc := F3_inv (x 0) (x 1) (x 2)
              BraidClosure.mkR3 (1 / 2 - δ * abc.1) (1 / 4 + δ * abc.2.2) (1 / 2 - δ * abc.2.1)
            let ψ₀_inv : R3 → R3 := fun v =>
              let abc := F3 ((1 / 2) / δ + (-δ⁻¹) * v 0) ((1 / 2) / δ + (-δ⁻¹) * v 2) (-(1 / 4) / δ + δ⁻¹ * v 1)
              BraidClosure.mkR3 abc.1 abc.2.1 abc.2.2
            refine ⟨ψ₀, ψ₀_inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · obtain ⟨hq1, hq2⟩ := hGPA_F2inv _ _ hGPA_x1 hGPA_x2
              obtain ⟨hp1, hp2⟩ := hGPA_F2inv _ _ hGPA_x0 hq1
              intro i; fin_cases i <;> dsimp [ψ₀, F3_inv, BraidClosure.mkR3]
              · simpa only [sub_eq_add_neg, neg_mul_eq_neg_mul] using hGPA_aff1 (1 / 2) (-δ) _ hp1
              · exact hGPA_aff1 (1 / 4) δ _ hq2
              · simpa only [sub_eq_add_neg, neg_mul_eq_neg_mul] using hGPA_aff1 (1 / 2) (-δ) _ hp2
            · obtain ⟨hp1, hp2⟩ := hGPA_F2 _ _
                (hGPA_aff1 ((1 / 2) / δ) (-δ⁻¹) _ hGPA_x0)
                (hGPA_aff1 ((1 / 2) / δ) (-δ⁻¹) _ hGPA_x2)
              obtain ⟨hq1, hq2⟩ := hGPA_F2 _ _ hp2 (hGPA_aff1 (-(1 / 4) / δ) δ⁻¹ _ hGPA_x1)
              intro i; fin_cases i <;> dsimp [ψ₀_inv, F3, BraidClosure.mkR3]
              · exact hp1
              · exact hq1
              · exact hq2
            · intro x
              let abc := F3_inv (x 0) (x 1) (x 2)
              have ha_eq : (1 / 2) / δ + (-δ⁻¹) * (1 / 2 - δ * abc.1) = abc.1 := by dsimp [δ]; ring
              have hb_eq : (1 / 2) / δ + (-δ⁻¹) * (1 / 2 - δ * abc.2.1) = abc.2.1 := by dsimp [δ]; ring
              have hc_eq : -(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * abc.2.2) = abc.2.2 := by dsimp [δ]; ring
              have hF3_eq := hF3_right (x 0) (x 1) (x 2)
              ext i; fin_cases i
              · change (F3 ((1 / 2) / δ + (-δ⁻¹) * (1 / 2 - δ * abc.1)) ((1 / 2) / δ + (-δ⁻¹) * (1 / 2 - δ * abc.2.1)) (-(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * abc.2.2))).1 = x 0
                rw [ha_eq, hb_eq, hc_eq]; exact congrArg Prod.fst hF3_eq
              · change (F3 ((1 / 2) / δ + (-δ⁻¹) * (1 / 2 - δ * abc.1)) ((1 / 2) / δ + (-δ⁻¹) * (1 / 2 - δ * abc.2.1)) (-(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * abc.2.2))).2.1 = x 1
                rw [ha_eq, hb_eq, hc_eq]; exact congrArg (fun p => p.2.1) hF3_eq
              · change (F3 ((1 / 2) / δ + (-δ⁻¹) * (1 / 2 - δ * abc.1)) ((1 / 2) / δ + (-δ⁻¹) * (1 / 2 - δ * abc.2.1)) (-(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * abc.2.2))).2.2 = x 2
                rw [ha_eq, hb_eq, hc_eq]; exact congrArg (fun p => p.2.2) hF3_eq
            · intro v
              let a_v := (1 / 2) / δ + (-δ⁻¹) * v 0
              let b_v := (1 / 2) / δ + (-δ⁻¹) * v 2
              let c_v := -(1 / 4) / δ + δ⁻¹ * v 1
              have hinv_eq := hF3_left a_v b_v c_v
              ext i; fin_cases i <;> dsimp [ψ₀, ψ₀_inv, BraidClosure.mkR3]
              · change 1 / 2 - δ * (F3_inv (F3 a_v b_v c_v).1 (F3 a_v b_v c_v).2.1 (F3 a_v b_v c_v).2.2).1 = v 0
                rw [hinv_eq]; dsimp [a_v, δ]; ring
              · change 1 / 4 + δ * (F3_inv (F3 a_v b_v c_v).1 (F3 a_v b_v c_v).2.1 (F3 a_v b_v c_v).2.2).2.2 = v 1
                rw [hinv_eq]; dsimp [c_v, δ]; ring
              · change 1 / 2 - δ * (F3_inv (F3 a_v b_v c_v).1 (F3 a_v b_v c_v).2.1 (F3 a_v b_v c_v).2.2).2.1 = v 2
                rw [hinv_eq]; dsimp [b_v, δ]; ring
            · have hF0 : F3_inv 0 0 0 = (0, 0, 0) := by dsimp [F3_inv, F2_inv]; simp
              dsimp [ψ₀]; simp only [hF0, mul_zero, sub_zero, add_zero]
              rw [← hv_eq, hr_eq12, hz_eq12]
            · intro x hx
              obtain ⟨ha3, hb3, hc2⟩ := hF3_bnd (x 0) (x 1) (x 2) (hx 0) (hx 1) (hx 2)
              let abc := F3_inv (x 0) (x 1) (x 2)
              rcases abs_le.mp ha3 with ⟨haa, hab⟩
              rcases abs_le.mp hb3 with ⟨hba, hbb⟩
              rcases abs_le.mp hc2 with ⟨hca, hcb⟩
              dsimp only [ψ₀]; rw [hMk0, hMk1, hMk2]
              rw [hr_eq12, hz_eq12]
              have hd0 : |1 / 2 - δ * abc.1 - 1 / 2| < 1 / 32 := by
                rw [show 1 / 2 - δ * abc.1 - 1 / 2 = -(δ * abc.1) by ring, abs_neg, abs_mul, abs_of_pos hδ_pos]
                dsimp [δ]; linarith [ha3]
              have hd1 : |1 / 4 + δ * abc.2.2 - 1 / 4| < 1 / 32 := by
                rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ_pos]; dsimp [δ]; linarith [hc2]
              have hd2 : |1 / 2 - δ * abc.2.1 - 1 / 2| < 1 / 32 := by
                rw [show 1 / 2 - δ * abc.2.1 - 1 / 2 = -(δ * abc.2.1) by ring, abs_neg, abs_mul, abs_of_pos hδ_pos]
                dsimp [δ]; linarith [hb3]
              refine ⟨hd0, hd1, hd2, ?_⟩
              have hp0_lo : 1 / 4 ≤ 1 / 2 - δ * abc.1 := by dsimp [δ]; linarith
              have hp2_pos : 0 ≤ 1 / 2 - δ * abc.2.1 := by dsimp [δ]; linarith
              rw [abs_of_nonneg hp2_pos]
              have hm_lo : 1 / 4 ≤ max (1 / 2 - δ * abc.1) (1 / 2 - δ * abc.2.1) :=
                le_trans hp0_lo (le_max_left _ _)
              have heq : min (min abc.1 abc.2.1) abc.2.2 = x 2 :=
                congrArg (fun p => p.2.2) (hF3_right (x 0) (x 1) (x 2))
              have hF_x2 : (0 ≤ x 2) ↔ (0 ≤ abc.1 ∧ 0 ≤ abc.2.1) ∧ 0 ≤ abc.2.2 := by
                rw [← heq, le_min_iff, le_min_iff]
              rw [hF_x2, max_le_iff]
              change (1 / 4 ≤ max (1 / 2 - δ * abc.1) (1 / 2 - δ * abc.2.1) ∧
                (1 / 2 - δ * abc.1 ≤ 1 / 2 ∧ 1 / 2 - δ * abc.2.1 ≤ 1 / 2) ∧
                1 / 4 ≤ 1 / 4 + δ * abc.2.2) ↔ _
              exact ⟨fun ⟨_, ⟨h1, h2⟩, h3⟩ => ⟨⟨by dsimp [δ] at h1; linarith, by dsimp [δ] at h2; linarith⟩,
                  by dsimp [δ] at h3; linarith⟩,
                fun ⟨⟨h1, h2⟩, h3⟩ => ⟨hm_lo, ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩,
                  by dsimp [δ]; linarith⟩⟩
      · rcases lt_or_eq_of_le (hr_eq14.symm ▸ hz₀_bounds.2 : z₀ ≤ 1 / 4) with hz_lt14 | hz_eq14
        · let δ : ℝ := min (1 / 128) ((1 / 4 - z₀) / 4)
          have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
          have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
          have hδ_1 : δ ≤ 1 / 128 := min_le_left _ _
          have hδ_2 : δ ≤ (1 / 4 - z₀) / 4 := min_le_right _ _
          let ψ₀ : R3 → R3 := fun x =>
            let ac := F2_inv (x 0) (x 2)
            BraidClosure.mkR3 (1 / 4 + δ * ac.1) (1 / 4 + δ * ac.2) (z₀ + δ * x 1)
          let ψ₀_inv : R3 → R3 := fun v =>
            let ac := F2 (-(1 / 4) / δ + δ⁻¹ * v 0) (-(1 / 4) / δ + δ⁻¹ * v 1)
            BraidClosure.mkR3 ac.1 (-z₀ / δ + δ⁻¹ * v 2) ac.2
          refine ⟨ψ₀, ψ₀_inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · obtain ⟨ha, hc⟩ := hGPA_F2inv _ _ hGPA_x0 hGPA_x2
            intro i; fin_cases i <;> dsimp [ψ₀, BraidClosure.mkR3]
            · exact hGPA_aff1 (1 / 4) δ _ ha
            · exact hGPA_aff1 (1 / 4) δ _ hc
            · exact hGPA_aff1 z₀ δ _ hGPA_x1
          · obtain ⟨hx0', hx2'⟩ := hGPA_F2 _ _
              (hGPA_aff1 (-(1 / 4) / δ) δ⁻¹ _ hGPA_x0)
              (hGPA_aff1 (-(1 / 4) / δ) δ⁻¹ _ hGPA_x1)
            intro i; fin_cases i <;> dsimp [ψ₀_inv, BraidClosure.mkR3]
            · exact hx0'
            · exact hGPA_aff1 (-z₀ / δ) δ⁻¹ _ hGPA_x2
            · exact hx2'
          · intro x
            have ha_eq : -(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * (F2_inv (x 0) (x 2)).1) =
                (F2_inv (x 0) (x 2)).1 := by field_simp [hδ_ne]; ring
            have hc_eq : -(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * (F2_inv (x 0) (x 2)).2) =
                (F2_inv (x 0) (x 2)).2 := by field_simp [hδ_ne]; ring
            ext i; fin_cases i <;> dsimp [ψ₀, ψ₀_inv, BraidClosure.mkR3]
            · rw [ha_eq, hc_eq, hF2_right]
            · field_simp [hδ_ne]; ring
            · rw [ha_eq, hc_eq, hF2_right]
          · intro v
            let a_v := -(1 / 4) / δ + δ⁻¹ * v 0
            let c_v := -(1 / 4) / δ + δ⁻¹ * v 1
            have hinv_eq := hF2_left a_v c_v
            ext i; fin_cases i <;> dsimp [ψ₀, ψ₀_inv, BraidClosure.mkR3]
            · change 1 / 4 + δ * (F2_inv (F2 a_v c_v).1 (F2 a_v c_v).2).1 = v 0
              rw [hinv_eq]; dsimp [a_v]; field_simp [hδ_ne]; ring
            · change 1 / 4 + δ * (F2_inv (F2 a_v c_v).1 (F2 a_v c_v).2).2 = v 1
              rw [hinv_eq]; dsimp [c_v]; field_simp [hδ_ne]; ring
            · field_simp [hδ_ne]; ring
          · have hF0 : F2_inv 0 0 = (0, 0) := by dsimp [F2_inv]; simp
            dsimp [ψ₀]; simp only [hF0, mul_zero, add_zero]
            rw [← hv_eq, ← hr_eq14]
          · intro x hx
            obtain ⟨ha2, hc2⟩ := hF2_bnd (x 0) (x 2) (hx 0) (hx 2)
            have hx1 := hx 1
            have hda : |δ * (F2_inv (x 0) (x 2)).1| ≤ 2 * δ := by
              rw [abs_mul, abs_of_pos hδ_pos]; nlinarith
            have hdc : |δ * (F2_inv (x 0) (x 2)).2| ≤ 2 * δ := by
              rw [abs_mul, abs_of_pos hδ_pos]; nlinarith
            have hd1 : |δ * x 1| ≤ δ := by
              rw [abs_mul, abs_of_pos hδ_pos]; nlinarith
            dsimp only [ψ₀]; rw [hMk0, hMk1, hMk2]
            rw [← hr_eq14, add_sub_cancel_left, add_sub_cancel_left, add_sub_cancel_left]
            refine ⟨by linarith, by linarith, by linarith, ?_⟩
            have hp2_lt : |z₀ + δ * x 1| < 1 / 4 :=
              abs_lt.mpr ⟨by linarith [(abs_le.mp hd1).1, hz₀_bounds.1], by linarith [(abs_le.mp hd1).2]⟩
            have hp0_hi : 1 / 4 + δ * (F2_inv (x 0) (x 2)).1 ≤ 1 / 2 := by linarith [(abs_le.mp hda).2]
            have hm_hi : max (1 / 4 + δ * (F2_inv (x 0) (x 2)).1) (|z₀ + δ * x 1|) ≤ 1 / 2 :=
              max_le hp0_hi (by linarith)
            have heq : x 2 = min (F2_inv (x 0) (x 2)).1 (F2_inv (x 0) (x 2)).2 :=
              (congrArg Prod.snd (hF2_right (x 0) (x 2))).symm
            have hF_x2 : (0 ≤ x 2) ↔ 0 ≤ (F2_inv (x 0) (x 2)).1 ∧ 0 ≤ (F2_inv (x 0) (x 2)).2 :=
              (Iff.of_eq (congrArg (fun t => 0 ≤ t) heq)).trans le_min_iff
            rw [hF_x2]
            constructor
            · rintro ⟨hm_lo, _, hc_ge⟩
              rcases le_max_iff.mp hm_lo with hp0_ge | hp2_ge
              · exact ⟨by nlinarith, by nlinarith⟩
              · linarith
            · rintro ⟨ha_ge, hc_ge⟩
              exact ⟨le_trans (by nlinarith) (le_max_left _ _), hm_hi, by nlinarith⟩
        · let δ : ℝ := 1 / 128
          have hδ_pos : 0 < δ := by norm_num
          let ψ₀ : R3 → R3 := fun x =>
            let abc := H3_inv (x 0) (x 1) (x 2)
            BraidClosure.mkR3 (1 / 4 + δ * abc.1) (1 / 4 + δ * abc.2.2) (1 / 4 + δ * abc.2.1)
          let ψ₀_inv : R3 → R3 := fun v =>
            let abc := H3 (-(1 / 4) / δ + δ⁻¹ * v 0) (-(1 / 4) / δ + δ⁻¹ * v 2) (-(1 / 4) / δ + δ⁻¹ * v 1)
            BraidClosure.mkR3 abc.1 abc.2.1 abc.2.2
          refine ⟨ψ₀, ψ₀_inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · obtain ⟨hq1, hq2⟩ := hGPA_F2inv _ _ hGPA_x1 hGPA_x2
            obtain ⟨hp1, hp2⟩ := hGPA_G2inv _ _ hGPA_x0 hq1
            intro i; fin_cases i <;> dsimp [ψ₀, H3_inv, BraidClosure.mkR3]
            · exact hGPA_aff1 (1 / 4) δ _ hp1
            · exact hGPA_aff1 (1 / 4) δ _ hq2
            · exact hGPA_aff1 (1 / 4) δ _ hp2
          · obtain ⟨hp1, hp2⟩ := hGPA_G2 _ _
              (hGPA_aff1 (-(1 / 4) / δ) δ⁻¹ _ hGPA_x0)
              (hGPA_aff1 (-(1 / 4) / δ) δ⁻¹ _ hGPA_x2)
            obtain ⟨hq1, hq2⟩ := hGPA_F2 _ _ hp2 (hGPA_aff1 (-(1 / 4) / δ) δ⁻¹ _ hGPA_x1)
            intro i; fin_cases i <;> dsimp [ψ₀_inv, H3, BraidClosure.mkR3]
            · exact hp1
            · exact hq1
            · exact hq2
          · intro x
            let abc := H3_inv (x 0) (x 1) (x 2)
            have ha_eq : -(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * abc.1) = abc.1 := by dsimp [δ]; ring
            have hb_eq : -(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * abc.2.1) = abc.2.1 := by dsimp [δ]; ring
            have hc_eq : -(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * abc.2.2) = abc.2.2 := by dsimp [δ]; ring
            have hH3_eq := hH3_right (x 0) (x 1) (x 2)
            ext i; fin_cases i
            · change (H3 (-(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * abc.1)) (-(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * abc.2.1)) (-(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * abc.2.2))).1 = x 0
              rw [ha_eq, hb_eq, hc_eq]; exact congrArg Prod.fst hH3_eq
            · change (H3 (-(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * abc.1)) (-(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * abc.2.1)) (-(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * abc.2.2))).2.1 = x 1
              rw [ha_eq, hb_eq, hc_eq]; exact congrArg (fun p => p.2.1) hH3_eq
            · change (H3 (-(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * abc.1)) (-(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * abc.2.1)) (-(1 / 4) / δ + δ⁻¹ * (1 / 4 + δ * abc.2.2))).2.2 = x 2
              rw [ha_eq, hb_eq, hc_eq]; exact congrArg (fun p => p.2.2) hH3_eq
          · intro v
            let a_v := -(1 / 4) / δ + δ⁻¹ * v 0
            let b_v := -(1 / 4) / δ + δ⁻¹ * v 2
            let c_v := -(1 / 4) / δ + δ⁻¹ * v 1
            have hinv_eq := hH3_left a_v b_v c_v
            ext i; fin_cases i <;> dsimp [ψ₀, ψ₀_inv, BraidClosure.mkR3]
            · change 1 / 4 + δ * (H3_inv (H3 a_v b_v c_v).1 (H3 a_v b_v c_v).2.1 (H3 a_v b_v c_v).2.2).1 = v 0
              rw [hinv_eq]; dsimp [a_v, δ]; ring
            · change 1 / 4 + δ * (H3_inv (H3 a_v b_v c_v).1 (H3 a_v b_v c_v).2.1 (H3 a_v b_v c_v).2.2).2.2 = v 1
              rw [hinv_eq]; dsimp [c_v, δ]; ring
            · change 1 / 4 + δ * (H3_inv (H3 a_v b_v c_v).1 (H3 a_v b_v c_v).2.1 (H3 a_v b_v c_v).2.2).2.1 = v 2
              rw [hinv_eq]; dsimp [b_v, δ]; ring
          · have hH0 : H3_inv 0 0 0 = (0, 0, 0) := by dsimp [H3_inv, F2_inv, G2_inv]; simp
            dsimp [ψ₀]; simp only [hH0, mul_zero, add_zero]
            rw [← hv_eq, ← hr_eq14, hz_eq14]
          · intro x hx
            obtain ⟨ha3, hb3, hc2⟩ := hH3_bnd (x 0) (x 1) (x 2) (hx 0) (hx 1) (hx 2)
            let abc := H3_inv (x 0) (x 1) (x 2)
            rcases abs_le.mp ha3 with ⟨haa, hab⟩
            rcases abs_le.mp hb3 with ⟨hba, hbb⟩
            rcases abs_le.mp hc2 with ⟨hca, hcb⟩
            dsimp only [ψ₀]; rw [hMk0, hMk1, hMk2]
            rw [← hr_eq14, hz_eq14, add_sub_cancel_left, add_sub_cancel_left, add_sub_cancel_left]
            have hd0 : |δ * abc.1| < 1 / 32 := by rw [abs_mul, abs_of_pos hδ_pos]; dsimp [δ]; linarith [ha3]
            have hd1 : |δ * abc.2.2| < 1 / 32 := by rw [abs_mul, abs_of_pos hδ_pos]; dsimp [δ]; linarith [hc2]
            have hd2 : |δ * abc.2.1| < 1 / 32 := by rw [abs_mul, abs_of_pos hδ_pos]; dsimp [δ]; linarith [hb3]
            refine ⟨hd0, hd1, hd2, ?_⟩
            have hp2_pos : 0 ≤ 1 / 4 + δ * abc.2.1 := by dsimp [δ]; linarith
            rw [abs_of_nonneg hp2_pos]
            have hm_hi : max (1 / 4 + δ * abc.1) (1 / 4 + δ * abc.2.1) ≤ 1 / 2 :=
              max_le (by dsimp [δ]; linarith) (by dsimp [δ]; linarith)
            have heq : min (max abc.1 abc.2.1) abc.2.2 = x 2 :=
              congrArg (fun p => p.2.2) (hH3_right (x 0) (x 1) (x 2))
            have hH_x2 : (0 ≤ x 2) ↔ (0 ≤ abc.1 ∨ 0 ≤ abc.2.1) ∧ 0 ≤ abc.2.2 := by
              rw [← heq, le_min_iff, le_max_iff]
            rw [hH_x2, le_max_iff]
            change ((1 / 4 ≤ 1 / 4 + δ * abc.1 ∨ 1 / 4 ≤ 1 / 4 + δ * abc.2.1) ∧
              max (1 / 4 + δ * abc.1) (1 / 4 + δ * abc.2.1) ≤ 1 / 2 ∧
              1 / 4 ≤ 1 / 4 + δ * abc.2.2) ↔ _
            constructor
            · rintro ⟨h1 | h2, _, h3⟩
              · exact ⟨Or.inl (by dsimp [δ] at h1; linarith), by dsimp [δ] at h3; linarith⟩
              · exact ⟨Or.inr (by dsimp [δ] at h2; linarith), by dsimp [δ] at h3; linarith⟩
            · rintro ⟨h1 | h2, h3⟩
              · exact ⟨Or.inl (by dsimp [δ]; linarith), hm_hi, by dsimp [δ]; linarith⟩
              · exact ⟨Or.inr (by dsimp [δ]; linarith), hm_hi, by dsimp [δ]; linarith⟩
    obtain ⟨ψ₀, ψ₀_inv, hGPA_ψ₀, hGPA_ψ₀inv, hψ₀_left, hψ₀_right, hψ₀_0, hψ₀_cube⟩ := hCanon
    let ψ : R3 → R3 := fun x => S (ψ₀ x)
    let ψ_glob_inv : R3 → R3 := fun u => ψ₀_inv (S_inv u)
    let C : Set R3 := ψ '' closedCube3 1
    have hGPA_ψ : ∀ i : Fin 3, IsGlobalPA (fun x => ψ x i) := by
      intro i; dsimp only [ψ, S]
      by_cases hsw : sw = true
      · simp only [hsw, ↓reduceIte]
        fin_cases i <;> dsimp [BraidClosure.mkR3]
        · exact hGPA_aff1 2 σ₀ _ (hGPA_ψ₀ 2)
        · exact hLatFull.2.1 s₁ _ (hGPA_ψ₀ 1)
        · exact hLatFull.2.1 σ₂ _ (hGPA_ψ₀ 0)
      · simp only [hsw, Bool.false_eq_true, ↓reduceIte]
        fin_cases i <;> dsimp [BraidClosure.mkR3]
        · exact hGPA_aff1 2 σ₀ _ (hGPA_ψ₀ 0)
        · exact hLatFull.2.1 s₁ _ (hGPA_ψ₀ 1)
        · exact hLatFull.2.1 σ₂ _ (hGPA_ψ₀ 2)
    have hCont_Sinv : Continuous S_inv := by
      by_cases hsw : sw = true
      · have hEq : S_inv = fun u => BraidClosure.mkR3 (σ₂ * u 2) (s₁ * u 1) (σ₀ * (u 0 - 2)) := by
          ext u i; dsimp [S_inv]; simp [hsw]
        rw [hEq]
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> dsimp [BraidClosure.mkR3]
        · exact continuous_const.mul (hCont_coord 2)
        · exact continuous_const.mul (hCont_coord 1)
        · exact continuous_const.mul ((hCont_coord 0).sub continuous_const)
      · have hEq : S_inv = fun u => BraidClosure.mkR3 (σ₀ * (u 0 - 2)) (s₁ * u 1) (σ₂ * u 2) := by
          ext u i; dsimp [S_inv]; simp [hsw]
        rw [hEq]
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> dsimp [BraidClosure.mkR3]
        · exact continuous_const.mul ((hCont_coord 0).sub continuous_const)
        · exact continuous_const.mul (hCont_coord 1)
        · exact continuous_const.mul (hCont_coord 2)
    have hCont_ψ : Continuous ψ := by
      have hEq : ψ = fun x => BraidClosure.mkR3 (ψ x 0) (ψ x 1) (ψ x 2) := by
        ext x i; fin_cases i <;> rfl
      rw [hEq]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact (hGPA_ψ 0).1
      · exact (hGPA_ψ 1).1
      · exact (hGPA_ψ 2).1
    have hCont_ψ₀inv : Continuous ψ₀_inv := by
      have hEq : ψ₀_inv = fun v => BraidClosure.mkR3 (ψ₀_inv v 0) (ψ₀_inv v 1) (ψ₀_inv v 2) := by
        ext v i; fin_cases i <;> rfl
      rw [hEq]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact (hGPA_ψ₀inv 0).1
      · exact (hGPA_ψ₀inv 1).1
      · exact (hGPA_ψ₀inv 2).1
    let ψHomeo : R3 ≃ₜ R3 := {
      toFun := ψ
      invFun := ψ_glob_inv
      left_inv := fun x => by dsimp [ψ, ψ_glob_inv]; rw [hS_left, hψ₀_left]
      right_inv := fun u => by dsimp [ψ, ψ_glob_inv]; rw [hψ₀_right, hS_right]
      continuous_toFun := hCont_ψ
      continuous_invFun := hCont_ψ₀inv.comp hCont_Sinv
    }
    have hψ_mk_eq : ψ = fun x => BraidClosure.mkR3 (ψ x 0) (ψ x 1) (ψ x 2) := by
      ext x i; fin_cases i <;> rfl
    have hPA_ψ : IsPiecewiseAffineMapOn (closedCube3 1) ψ := by
      rw [hψ_mk_eq]
      exact hLatFull.2.2.2 (closedCube3 1) [pullbackCubePlanes 1] _ _ _
        hPart_cube1 (hGPA_ψ 0) (hGPA_ψ 1) (hGPA_ψ 2)
    have hInj_ψ : Set.InjOn ψ (closedCube3 1) := ψHomeo.injective.injOn
    obtain ⟨_, ψ_inv, hPL_ψ⟩ := hSubPart.1 (closedCube3 1) ψ hComp_cube1 hPA_ψ hInj_ψ
    have hu₀_intC : u₀ ∈ interior C := by
      have hIntC : interior C = ψHomeo '' interior (closedCube3 1) :=
        (ψHomeo.image_interior (closedCube3 1)).symm
      rw [hIntC, hInt_cube1]
      refine ⟨0, fun i => by simp, ?_⟩
      change S (ψ₀ 0) = u₀
      rw [hψ₀_0]; exact hS_right u₀
    refine ⟨C, ψ, ψ_inv, ?_, hu₀_intC, hPL_ψ, ?_⟩
    · rintro u ⟨x, hx, rfl⟩
      obtain ⟨hb0, hb1, hb2, _⟩ := hψ₀_cube x hx
      exact (hS_box_props (ψ₀ x) hb0 hb1 hb2).1
    · ext u; constructor
      · rintro ⟨⟨x, hx, rfl⟩, hu_sh⟩
        obtain ⟨hb0, hb1, hb2, hiff⟩ := hψ₀_cube x hx
        have hcond := (hS_box_props (ψ₀ x) hb0 hb1 hb2).2.mp hu_sh
        exact Set.mem_image_of_mem _ ⟨hx, hiff.mp hcond⟩
      · rintro ⟨x, ⟨hx, hx2⟩, rfl⟩
        obtain ⟨hb0, hb1, hb2, hiff⟩ := hψ₀_cube x hx
        have hu_sh := (hS_box_props (ψ₀ x) hb0 hb1 hb2).2.mpr (hiff.mpr hx2)
        exact ⟨Set.mem_image_of_mem _ hx, hu_sh⟩
  classical
  let X_wide_ext : Set R3 := wfe_annEastBand (1 / 8) (3 / 4) (-(5 / 16)) (5 / 16)
  have hExt_props := hModel.1 (1 / 8) (3 / 4) (-(5 / 16)) (5 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hDec_ext := hExt_props.1
  have hComp_ext := hExt_props.2.2.1
  have hInt_ext_eq := hExt_props.2.2.2.1
  obtain ⟨G_ann, hPA_ext, hPA_ann, hOri_wide, hInj_ext, hInj_wide,
          hImg_wide, hStrata_ext, hProp_out, hProp_in, hCol_out, hCol_in,
          hDec_ann, hComp_ann, hSub_ann_wide⟩ :
      ∃ G_ann : R3 → R3,
        IsPiecewiseAffineMapOn X_wide_ext G_ann ∧
        IsPiecewiseAffineMapOn shellPieceAnn G_ann ∧
        HasOrientedPAOn σ_ori shellPieceAnnWide G_ann ∧
        Set.InjOn G_ann X_wide_ext ∧
        Set.InjOn G_ann shellPieceAnnWide ∧
        G_ann '' shellPieceAnnWide ⊆ V_out \ O_sub ∧
        (∀ u ∈ X_wide_ext, G_ann u ∈ V_out \ O_sub ↔ u ∈ shellPieceAnnWide) ∧
        (∀ u ∈ shellPieceAnnWide, G_ann u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2)) ∧
        (∀ u ∈ shellPieceAnnWide, G_ann u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4)) ∧
        (∀ u ∈ shellPieceAnnWide, 15 / 32 ≤ plTorusDist u → G_ann u = β_out u) ∧
        (∀ v ∈ shellPieceAnnWide, plTorusDist v ≤ 9 / 32 → G_ann v = β_in v) ∧
        (∀ u ∈ shellPieceAnn, 5 / 4 ≤ u 0 ∧ plTorusDist u = max (|u 0 - 2|) (|u 2|)) ∧
        IsCompact shellPieceAnn ∧
        shellPieceAnn ⊆ shellPieceAnnWide := by
    clear hMan_W hPart_W hFr_W hInt_W hOpen_Osub hInt_N hInt_V hOpen_Oin hComp_V
      hBdry_out hDisj_β hPA_Φcol hMaps_Φcol
      hOpen_openCube1 hClosed_cube1 hComp_cube1 hInt_cube1 hCubeCell_eq hPart_cube1
    have hc_lo : -(1 / 64 : ℝ) < c := hc.1
    have hc_hi : c < 1 / 64 := hc.2
    have hFlare_mono : ∀ τ_r ∈ Set.Icc (0 : ℝ) 1, ∀ s₁ s₂ : ℝ,
        s₁ < s₂ → wfe_wideFlareCoord c α₀ τ_r s₁ < wfe_wideFlareCoord c α₀ τ_r s₂ := by
      intro τ_r ⟨hτ0, hτ1⟩ s₁ s₂ hlt
      dsimp only [wfe_wideFlareCoord]
      refine lt_min ?_ ?_
      · exact lt_of_le_of_lt (min_le_left _ _) (by nlinarith)
      · exact lt_of_le_of_lt (min_le_right _ _) (by nlinarith)
    have hFlare_inj : ∀ τ_r ∈ Set.Icc (0 : ℝ) 1, ∀ s₁ s₂ : ℝ,
        wfe_wideFlareCoord c α₀ τ_r s₁ = wfe_wideFlareCoord c α₀ τ_r s₂ → s₁ = s₂ := by
      intro τ_r hτ s₁ s₂ heq
      rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
      · linarith [hFlare_mono τ_r hτ s₁ s₂ hlt]
      · rfl
      · linarith [hFlare_mono τ_r hτ s₂ s₁ hgt]
    have hFlare_abs : ∀ τ_r ∈ Set.Icc (0 : ℝ) 1, ∀ s : ℝ, |s| ≤ 5 / 16 →
        |wfe_wideFlareCoord c α₀ τ_r s| ≤ 5 / 16 := by
      intro τ_r ⟨hτ0, hτ1⟩ s hs
      rcases abs_le.mp hs with ⟨hslo, hshi⟩
      rw [abs_le]
      dsimp only [wfe_wideFlareCoord]
      refine ⟨le_min (by nlinarith) (by nlinarith), ?_⟩
      exact le_trans (min_le_right _ _) (by nlinarith)
    have hFlare_zero : ∀ s : ℝ, |s| ≤ 5 / 16 → wfe_wideFlareCoord c α₀ 0 s = c + α₀ * s := by
      intro s hs
      rcases abs_le.mp hs with ⟨hslo, hshi⟩
      dsimp only [wfe_wideFlareCoord]
      rw [min_eq_right (by nlinarith)]
      ring
    have hFlare_one : ∀ s : ℝ, |s| ≤ 5 / 16 → wfe_wideFlareCoord c α₀ 1 s = s := by
      intro s hs
      rcases abs_le.mp hs with ⟨hslo, hshi⟩
      dsimp only [wfe_wideFlareCoord]
      rw [min_eq_left (by nlinarith)]
      ring
    have hGPA_const : ∀ d : ℝ, IsGlobalPA (fun _ => d) := by
      intro d
      simpa only [inner_zero_left, zero_add] using hLatFull.1 0 d
    have hGPA_x0 : IsGlobalPA (fun u : R3 => u 0) := by
      have h := hLatFull.1 (BraidClosure.mkR3 1 0 0) 0
      convert h using 1; ext u; rw [hInner3]; dsimp [BraidClosure.mkR3]; ring
    have hGPA_x1 : IsGlobalPA (fun u : R3 => u 1) := by
      have h := hLatFull.1 (BraidClosure.mkR3 0 1 0) 0
      convert h using 1; ext u; rw [hInner3]; dsimp [BraidClosure.mkR3]; ring
    have hGPA_x2 : IsGlobalPA (fun u : R3 => u 2) := by
      have h := hLatFull.1 (BraidClosure.mkR3 0 0 1) 0
      convert h using 1; ext u; rw [hInner3]; dsimp [BraidClosure.mkR3]; ring
    have hGPA_abs : ∀ f : R3 → ℝ, IsGlobalPA f → IsGlobalPA (fun u => |f u|) := by
      intro f hf
      have hneg : IsGlobalPA (fun u => -f u) := by
        simpa only [neg_one_mul] using hLatFull.2.1 (-1) f hf
      have hmax := (hLatFull.2.2.1 f (fun u => -f u) hf hneg).2.2.1
      simpa only [abs_eq_max_neg] using hmax
    have hGPA_rad : IsGlobalPA (fun u : R3 => max (|u 0 - 2|) (|u 2|)) := by
      have hsub := (hLatFull.2.2.1 _ _ hGPA_x0 (hGPA_const 2)).2.1
      exact (hLatFull.2.2.1 _ _ (hGPA_abs _ hsub) (hGPA_abs _ hGPA_x2)).2.2.1
    have hGPA_flare : ∀ τ : R3 → ℝ, IsGlobalPA τ →
        IsGlobalPA (fun u => wfe_wideFlareCoord c α₀ (τ u) (u 1)) := by
      intro τ hτ
      let w₀ : ℝ := c - (5 / 16) * α₀
      let w₁ : ℝ := c + (5 / 16) * α₀
      let z₀ : ℝ := -(5 / 16)
      let z₁ : ℝ := 5 / 16
      have hτs : IsGlobalPA (fun u : R3 => (8 / 5 : ℝ) * (u 1 + 5 / 16)) :=
        hLatFull.2.1 (8 / 5) _ ((hLatFull.2.2.1 _ _ hGPA_x1 (hGPA_const (5 / 16))).1)
      have hb1 : IsGlobalPA (fun u : R3 =>
          w₀ + τ u * (z₀ - w₀) + ((8 / 5 : ℝ) * (u 1 + 5 / 16)) * (z₁ - z₀)) := by
        have t1 : IsGlobalPA (fun u : R3 => τ u * (z₀ - w₀)) := by
          convert hLatFull.2.1 (z₀ - w₀) τ hτ using 1; ext u; ring
        have t2 : IsGlobalPA (fun u : R3 => ((8 / 5 : ℝ) * (u 1 + 5 / 16)) * (z₁ - z₀)) := by
          convert hLatFull.2.1 (z₁ - z₀) _ hτs using 1; ext u; ring
        exact (hLatFull.2.2.1 _ _ ((hLatFull.2.2.1 _ _ (hGPA_const w₀) t1).1) t2).1
      have hb2 : IsGlobalPA (fun u : R3 =>
          w₀ + ((8 / 5 : ℝ) * (u 1 + 5 / 16)) * (w₁ - w₀) + τ u * (z₁ - w₁)) := by
        have t1 : IsGlobalPA (fun u : R3 => ((8 / 5 : ℝ) * (u 1 + 5 / 16)) * (w₁ - w₀)) := by
          convert hLatFull.2.1 (w₁ - w₀) _ hτs using 1; ext u; ring
        have t2 : IsGlobalPA (fun u : R3 => τ u * (z₁ - w₁)) := by
          convert hLatFull.2.1 (z₁ - w₁) τ hτ using 1; ext u; ring
        exact (hLatFull.2.2.1 _ _ ((hLatFull.2.2.1 _ _ (hGPA_const w₀) t1).1) t2).1
      exact (hLatFull.2.2.1 _ _ hb1 hb2).2.2.2
    let B1 : Set R3 := wfe_annEastBand (1 / 8) (1 / 4) (-(5 / 16)) (5 / 16)
    let B2 : Set R3 := wfe_annEastBand (1 / 4) (9 / 32) (-(5 / 16)) (5 / 16)
    let B3 : Set R3 := wfe_annEastBand (9 / 32) (19 / 64) (-(5 / 16)) (5 / 16)
    let B4 : Set R3 := wfe_annEastBand (19 / 64) (29 / 64) (-(5 / 16)) (5 / 16)
    let B5 : Set R3 := wfe_annEastBand (29 / 64) (15 / 32) (-(5 / 16)) (5 / 16)
    let B6 : Set R3 := wfe_annEastBand (15 / 32) (1 / 2) (-(5 / 16)) (5 / 16)
    let B7 : Set R3 := wfe_annEastBand (1 / 2) (3 / 4) (-(5 / 16)) (5 / 16)
    have hBand_union : ∀ ρ_a ρ_b ρ_c : ℝ, ρ_a ≤ ρ_b → ρ_b ≤ ρ_c →
        wfe_annEastBand ρ_a ρ_b (-(5 / 16)) (5 / 16) ∪ wfe_annEastBand ρ_b ρ_c (-(5 / 16)) (5 / 16) =
          wfe_annEastBand ρ_a ρ_c (-(5 / 16)) (5 / 16) := by
      intro ρ_a ρ_b ρ_c hab hbc
      ext u
      simp only [wfe_annEastBand, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
        · exact ⟨h1, le_trans h2 hbc, h3, h4, h5⟩
        · exact ⟨le_trans hab h1, h2, h3, h4, h5⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        rcases le_total (plTorusDist u) ρ_b with hle | hge
        · exact Or.inl ⟨h1, hle, h3, h4, h5⟩
        · exact Or.inr ⟨hge, h2, h3, h4, h5⟩
    have hBand_disj : ∀ ρ_a ρ_b ρ_c : ℝ,
        0 < ρ_a → ρ_a < ρ_b → ρ_b < ρ_c → ρ_c ≤ 3 / 4 →
        Disjoint (interior (wfe_annEastBand ρ_a ρ_b (-(5 / 16)) (5 / 16)))
                 (interior (wfe_annEastBand ρ_b ρ_c (-(5 / 16)) (5 / 16))) := by
      intro ρ_a ρ_b ρ_c ha hab hbc hc34
      have hInt1 := (hModel.1 ρ_a ρ_b (-(5 / 16)) (5 / 16)
        ha hab (le_trans (le_of_lt hbc) hc34) (by norm_num) (by norm_num) (by norm_num)).2.2.2.1
      have hInt2 := (hModel.1 ρ_b ρ_c (-(5 / 16)) (5 / 16)
        (lt_trans ha hab) hbc hc34 (by norm_num) (by norm_num) (by norm_num)).2.2.2.1
      rw [hInt1, hInt2, Set.disjoint_left]
      intro u hu1 hu2
      linarith [hu1.2.1, hu2.1]
    have hSub_wide_ext : ∀ ρ₁ ρ₂ : ℝ, 1 / 8 ≤ ρ₁ → ρ₂ ≤ 3 / 4 →
        wfe_annEastBand ρ₁ ρ₂ (-(5 / 16)) (5 / 16) ⊆ X_wide_ext := by
      intro ρ₁ ρ₂ h1 h2 u hu
      exact ⟨le_trans h1 hu.1, le_trans hu.2.1 h2, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2⟩
    let F_out : R3 → R3 := fun u =>
      BraidClosure.mkR3 (u 0) (wfe_wideFlareCoord c α₀ (64 * max (|u 0 - 2|) (|u 2|) - 29) (u 1)) (u 2)
    let F_in : R3 → R3 := fun u =>
      BraidClosure.mkR3 (u 0) (wfe_wideFlareCoord c α₀ (19 - 64 * max (|u 0 - 2|) (|u 2|)) (u 1)) (u 2)
    have hFout_dist : ∀ u ∈ B5,
        plTorusDist (F_out u) = plTorusDist u ∧ F_out u ∈ plTorusShell (7 / 16) (1 / 2) := by
      intro u hu
      obtain ⟨hu0, hdist⟩ := hDec_ext u (hSub_wide_ext _ _ (by norm_num) (by norm_num) hu)
      have hτ : 64 * max (|u 0 - 2|) (|u 2|) - 29 ∈ Set.Icc (0 : ℝ) 1 := by
        rw [← hdist]; exact ⟨by linarith [hu.1], by linarith [hu.2.1]⟩
      have habs1 : |(F_out u) 1| ≤ 5 / 16 :=
        hFlare_abs _ hτ (u 1) (abs_le.mpr ⟨hu.2.2.2.1, hu.2.2.2.2⟩)
      have hmax01 : max (|(F_out u) 0|) (|(F_out u) 1|) = u 0 := by
        have h0 : |(F_out u) 0| = u 0 := by
          change |u 0| = u 0; exact abs_of_nonneg (by linarith)
        rw [h0, max_eq_left (by linarith)]
      have hd_eq : plTorusDist (F_out u) = plTorusDist u := by
        dsimp only [plTorusDist]; rw [hmax01]; change max (|u 0 - 2|) (|u 2|) = plTorusDist u
        exact hdist.symm
      exact ⟨hd_eq, by rw [plTorusShell, Set.mem_ofPred_eq, hd_eq]; exact ⟨by linarith [hu.1], by linarith [hu.2.1]⟩⟩
    have hFin_dist : ∀ u ∈ B3,
        plTorusDist (F_in u) = plTorusDist u ∧ F_in u ∈ plTorusShell (1 / 4) (5 / 16) := by
      intro u hu
      obtain ⟨hu0, hdist⟩ := hDec_ext u (hSub_wide_ext _ _ (by norm_num) (by norm_num) hu)
      have hτ : 19 - 64 * max (|u 0 - 2|) (|u 2|) ∈ Set.Icc (0 : ℝ) 1 := by
        rw [← hdist]; exact ⟨by linarith [hu.2.1], by linarith [hu.1]⟩
      have habs1 : |(F_in u) 1| ≤ 5 / 16 :=
        hFlare_abs _ hτ (u 1) (abs_le.mpr ⟨hu.2.2.2.1, hu.2.2.2.2⟩)
      have hmax01 : max (|(F_in u) 0|) (|(F_in u) 1|) = u 0 := by
        have h0 : |(F_in u) 0| = u 0 := by
          change |u 0| = u 0; exact abs_of_nonneg (by linarith)
        rw [h0, max_eq_left (by linarith)]
      have hd_eq : plTorusDist (F_in u) = plTorusDist u := by
        dsimp only [plTorusDist]; rw [hmax01]; change max (|u 0 - 2|) (|u 2|) = plTorusDist u
        exact hdist.symm
      exact ⟨hd_eq, by rw [plTorusShell, Set.mem_ofPred_eq, hd_eq]; exact ⟨by linarith [hu.1], by linarith [hu.2.1]⟩⟩
    have hB4_eq_mid : B4 = annModelWideMid := by
      ext u
      simp only [B4, wfe_annEastBand, annModelWideMid, shellPieceAnnWide, plTorusShell,
        Set.mem_setOf_eq, abs_le]
      constructor
      · rintro ⟨h19, h29, h0, h1a, h1b⟩
        exact ⟨⟨⟨by linarith, by linarith⟩, h0, h1a, h1b⟩, h19, h29⟩
      · rintro ⟨⟨_, h0, h1a, h1b⟩, h19, h29⟩
        exact ⟨h19, h29, h0, h1a, h1b⟩
    have hWide_eq : wfe_annEastBand (1 / 4) (1 / 2) (-(5 / 16)) (5 / 16) = shellPieceAnnWide := by
      ext u
      simp only [wfe_annEastBand, shellPieceAnnWide, plTorusShell, Set.mem_setOf_eq, abs_le]
      tauto
    obtain ⟨G_ann, hEq_B7, hEq_B6, hEq_B5, hEq_B4, hEq_B3, hEq_B2, hEq_B1⟩ :
        ∃ G_ann : R3 → R3,
          Set.EqOn G_ann b_out B7 ∧
          Set.EqOn G_ann β_out B6 ∧
          Set.EqOn G_ann (fun u => β_out (F_out u)) B5 ∧
          Set.EqOn G_ann G_mid B4 ∧
          Set.EqOn G_ann (fun u => β_in (F_in u)) B3 ∧
          Set.EqOn G_ann β_in B2 ∧
          Set.EqOn G_ann b_in B1 := by
      let G_ann : R3 → R3 := wfe_wideAnnExtMap c α₀ b_out b_in β_out β_in G_mid
      have hEq_B7 : Set.EqOn G_ann b_out B7 := by
        intro u hu
        obtain ⟨_, hdist⟩ := hDec_ext u (hSub_wide_ext _ _ (by norm_num) (by norm_num) hu)
        dsimp only [G_ann, wfe_wideAnnExtMap]
        rw [← hdist]
        rcases lt_or_eq_of_le hu.1 with hgt | heq
        · simp only [hgt, ↓reduceIte]
        · have hn1 : ¬ (1 / 2 < plTorusDist u) := by linarith
          have h2 : 15 / 32 ≤ plTorusDist u := by linarith
          simp only [hn1, h2, ↓reduceIte]
          exact hEq_βout u heq.symm
      have hEq_B6 : Set.EqOn G_ann β_out B6 := by
        intro u hu
        obtain ⟨_, hdist⟩ := hDec_ext u (hSub_wide_ext _ _ (by norm_num) (by norm_num) hu)
        dsimp only [G_ann, wfe_wideAnnExtMap]
        rw [← hdist]
        have hn1 : ¬ (1 / 2 < plTorusDist u) := not_lt.mpr hu.2.1
        simp only [hn1, hu.1, ↓reduceIte]
      have hEq_B5 : Set.EqOn G_ann (fun u => β_out (F_out u)) B5 := by
        intro u hu
        obtain ⟨_, hdist⟩ := hDec_ext u (hSub_wide_ext _ _ (by norm_num) (by norm_num) hu)
        have habs1 : |u 1| ≤ 5 / 16 := abs_le.mpr ⟨hu.2.2.2.1, hu.2.2.2.2⟩
        dsimp only [G_ann, wfe_wideAnnExtMap]
        rw [← hdist]
        have hn1 : ¬ (1 / 2 < plTorusDist u) := by linarith [hu.2.1]
        rcases lt_or_eq_of_le hu.2.1 with hlt15 | heq15
        · have hn2 : ¬ (15 / 32 ≤ plTorusDist u) := not_le.mpr hlt15
          rcases lt_or_eq_of_le hu.1 with hgt29 | heq29
          · simp only [hn1, hn2, hgt29, ↓reduceIte]
            dsimp only [F_out]; rw [← hdist]
          · have hn3 : ¬ (29 / 64 < plTorusDist u) := by linarith
            have h4 : 19 / 64 ≤ plTorusDist u := by linarith
            simp only [hn1, hn2, hn3, h4, ↓reduceIte]
            have hu_mid : u ∈ annModelWideMid := by
              rw [← hB4_eq_mid]
              exact ⟨by linarith, le_of_eq heq29.symm, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2⟩
            rw [(hEndOut_Gmid u hu_mid heq29.symm).1]
            dsimp only [F_out]
            rw [← hdist, ← heq29, show (64 : ℝ) * (29 / 64) - 29 = 0 by ring, hFlare_zero (u 1) habs1]
        · simp only [hn1, le_of_eq heq15.symm, ↓reduceIte]
          dsimp only [F_out]
          rw [← hdist, heq15, show (64 : ℝ) * (15 / 32) - 29 = 1 by ring, hFlare_one (u 1) habs1]
          have hu_id : BraidClosure.mkR3 (u 0) (u 1) (u 2) = u := by
            ext i; fin_cases i <;> rfl
          rw [hu_id]
      have hEq_B4 : Set.EqOn G_ann G_mid B4 := by
        intro u hu
        obtain ⟨_, hdist⟩ := hDec_ext u (hSub_wide_ext _ _ (by norm_num) (by norm_num) hu)
        dsimp only [G_ann, wfe_wideAnnExtMap]
        rw [← hdist]
        have hn1 : ¬ (1 / 2 < plTorusDist u) := by linarith [hu.2.1]
        have hn2 : ¬ (15 / 32 ≤ plTorusDist u) := by linarith [hu.2.1]
        have hn3 : ¬ (29 / 64 < plTorusDist u) := not_lt.mpr hu.2.1
        simp only [hn1, hn2, hn3, hu.1, ↓reduceIte]
      have hEq_B3 : Set.EqOn G_ann (fun u => β_in (F_in u)) B3 := by
        intro u hu
        obtain ⟨_, hdist⟩ := hDec_ext u (hSub_wide_ext _ _ (by norm_num) (by norm_num) hu)
        have habs1 : |u 1| ≤ 5 / 16 := abs_le.mpr ⟨hu.2.2.2.1, hu.2.2.2.2⟩
        dsimp only [G_ann, wfe_wideAnnExtMap]
        rw [← hdist]
        have hn1 : ¬ (1 / 2 < plTorusDist u) := by linarith [hu.2.1]
        have hn2 : ¬ (15 / 32 ≤ plTorusDist u) := by linarith [hu.2.1]
        have hn3 : ¬ (29 / 64 < plTorusDist u) := by linarith [hu.2.1]
        rcases lt_or_eq_of_le hu.2.1 with hlt19 | heq19
        · have hn4 : ¬ (19 / 64 ≤ plTorusDist u) := not_le.mpr hlt19
          rcases lt_or_eq_of_le hu.1 with hgt9 | heq9
          · simp only [hn1, hn2, hn3, hn4, hgt9, ↓reduceIte]
            dsimp only [F_in]; rw [← hdist]
          · have hn5 : ¬ (9 / 32 < plTorusDist u) := by linarith
            have h6 : 1 / 4 ≤ plTorusDist u := by linarith
            simp only [hn1, hn2, hn3, hn4, hn5, h6, ↓reduceIte]
            dsimp only [F_in]
            rw [← hdist, ← heq9, show (19 : ℝ) - 64 * (9 / 32) = 1 by ring, hFlare_one (u 1) habs1]
            have hu_id : BraidClosure.mkR3 (u 0) (u 1) (u 2) = u := by
              ext i; fin_cases i <;> rfl
            rw [hu_id]
        · simp only [hn1, hn2, hn3, le_of_eq heq19.symm, ↓reduceIte]
          have hu_mid : u ∈ annModelWideMid := by
            rw [← hB4_eq_mid]
            exact ⟨le_of_eq heq19.symm, by linarith, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2⟩
          rw [(hEndIn_Gmid u hu_mid heq19).1]
          dsimp only [F_in]
          rw [← hdist, heq19, show (19 : ℝ) - 64 * (19 / 64) = 0 by ring, hFlare_zero (u 1) habs1]
      have hEq_B2 : Set.EqOn G_ann β_in B2 := by
        intro u hu
        obtain ⟨_, hdist⟩ := hDec_ext u (hSub_wide_ext _ _ (by norm_num) (by norm_num) hu)
        dsimp only [G_ann, wfe_wideAnnExtMap]
        rw [← hdist]
        have hn1 : ¬ (1 / 2 < plTorusDist u) := by linarith [hu.2.1]
        have hn2 : ¬ (15 / 32 ≤ plTorusDist u) := by linarith [hu.2.1]
        have hn3 : ¬ (29 / 64 < plTorusDist u) := by linarith [hu.2.1]
        have hn4 : ¬ (19 / 64 ≤ plTorusDist u) := by linarith [hu.2.1]
        have hn5 : ¬ (9 / 32 < plTorusDist u) := not_lt.mpr hu.2.1
        simp only [hn1, hn2, hn3, hn4, hn5, hu.1, ↓reduceIte]
      have hEq_B1 : Set.EqOn G_ann b_in B1 := by
        intro u hu
        obtain ⟨_, hdist⟩ := hDec_ext u (hSub_wide_ext _ _ (by norm_num) (by norm_num) hu)
        dsimp only [G_ann, wfe_wideAnnExtMap]
        rw [← hdist]
        have hn1 : ¬ (1 / 2 < plTorusDist u) := by linarith [hu.2.1]
        have hn2 : ¬ (15 / 32 ≤ plTorusDist u) := by linarith [hu.2.1]
        have hn3 : ¬ (29 / 64 < plTorusDist u) := by linarith [hu.2.1]
        have hn4 : ¬ (19 / 64 ≤ plTorusDist u) := by linarith [hu.2.1]
        have hn5 : ¬ (9 / 32 < plTorusDist u) := by linarith [hu.2.1]
        rcases lt_or_eq_of_le hu.2.1 with hlt14 | heq14
        · have hn6 : ¬ (1 / 4 ≤ plTorusDist u) := not_le.mpr hlt14
          simp only [hn1, hn2, hn3, hn4, hn5, hn6, ↓reduceIte]
        · simp only [hn1, hn2, hn3, hn4, hn5, le_of_eq heq14.symm, ↓reduceIte]
          exact hEq_βin u heq14
      exact ⟨G_ann, hEq_B7, hEq_B6, hEq_B5, hEq_B4, hEq_B3, hEq_B2, hEq_B1⟩
    obtain ⟨hPA_wide, hPA_ext, hPA_ann, hDec_ann, hComp_ann, hSub_ann_wide⟩ :
        IsPiecewiseAffineMapOn shellPieceAnnWide G_ann ∧
        IsPiecewiseAffineMapOn X_wide_ext G_ann ∧
        IsPiecewiseAffineMapOn shellPieceAnn G_ann ∧
        (∀ u ∈ shellPieceAnn, 5 / 4 ≤ u 0 ∧ plTorusDist u = max (|u 0 - 2|) (|u 2|)) ∧
        IsCompact shellPieceAnn ∧
        shellPieceAnn ⊆ shellPieceAnnWide := by
      have hPA_βout_raw : IsPiecewiseAffineMapOn (plTorusShell (7 / 16) (1 / 2)) β_out := by
        obtain ⟨hC, L, hP, hA⟩ := hOri_βout
        exact ⟨hC, L, hP, fun H hH => ⟨(hA H hH).choose, (hA H hH).choose_spec.2⟩⟩
      have hPA_βin_raw : IsPiecewiseAffineMapOn (plTorusShell (1 / 4) (5 / 16)) β_in := by
        obtain ⟨hC, L, hP, hA⟩ := hOri_βin
        exact ⟨hC, L, hP, fun H hH => ⟨(hA H hH).choose, (hA H hH).choose_spec.2⟩⟩
      have hPA_Gmid_raw : IsPiecewiseAffineMapOn annModelWideMid G_mid := by
        obtain ⟨hC, L, hP, hA⟩ := hOri_Gmid
        exact ⟨hC, L, hP, fun H hH => ⟨(hA H hH).choose, (hA H hH).choose_spec.2⟩⟩
      obtain ⟨cells_B1, hPart_B1⟩ := (hModel.1 (1 / 8) (1 / 4) (-(5 / 16)) (5 / 16)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2
      obtain ⟨cells_B2, hPart_B2⟩ := (hModel.1 (1 / 4) (9 / 32) (-(5 / 16)) (5 / 16)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2
      obtain ⟨cells_B3, hPart_B3⟩ := (hModel.1 (9 / 32) (19 / 64) (-(5 / 16)) (5 / 16)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2
      obtain ⟨cells_B5, hPart_B5⟩ := (hModel.1 (29 / 64) (15 / 32) (-(5 / 16)) (5 / 16)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2
      obtain ⟨cells_B6, hPart_B6⟩ := (hModel.1 (15 / 32) (1 / 2) (-(5 / 16)) (5 / 16)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2
      obtain ⟨cells_B7, hPart_B7⟩ := (hModel.1 (1 / 2) (3 / 4) (-(5 / 16)) (5 / 16)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2
      have hPA_B1 : IsPiecewiseAffineMapOn B1 b_in :=
        hSubPart.2.2.1 (plSolidTorus (1 / 4)) B1 cells_B1 b_in hPA_in (fun _ hu => hu.2.1) hPart_B1
      have hPA_B2 : IsPiecewiseAffineMapOn B2 β_in :=
        hSubPart.2.2.1 (plTorusShell (1 / 4) (5 / 16)) B2 cells_B2 β_in hPA_βin_raw
          (fun _ hu => ⟨hu.1, by linarith [hu.2.1]⟩) hPart_B2
      have hPA_B3 : IsPiecewiseAffineMapOn B3 (fun u => β_in (F_in u)) := by
        have hτ3 : IsGlobalPA (fun u : R3 => 19 - 64 * max (|u 0 - 2|) (|u 2|)) :=
          (hLatFull.2.2.1 _ _ (hGPA_const 19) (hLatFull.2.1 64 _ hGPA_rad)).2.1
        have hPA_Fin : IsPiecewiseAffineMapOn B3 F_in :=
          hLatFull.2.2.2 B3 cells_B3 _ _ _ hPart_B3 hGPA_x0 (hGPA_flare _ hτ3) hGPA_x2
        exact hTK.1 B3 (plTorusShell (1 / 4) (5 / 16)) F_in β_in hPA_Fin
          (fun u hu => (hFin_dist u hu).2) hPA_βin_raw
      have hPA_B4 : IsPiecewiseAffineMapOn B4 G_mid := by
        rwa [hB4_eq_mid]
      have hPA_B5 : IsPiecewiseAffineMapOn B5 (fun u => β_out (F_out u)) := by
        have hτ5 : IsGlobalPA (fun u : R3 => 64 * max (|u 0 - 2|) (|u 2|) - 29) :=
          (hLatFull.2.2.1 _ _ (hLatFull.2.1 64 _ hGPA_rad) (hGPA_const 29)).2.1
        have hPA_Fout : IsPiecewiseAffineMapOn B5 F_out :=
          hLatFull.2.2.2 B5 cells_B5 _ _ _ hPart_B5 hGPA_x0 (hGPA_flare _ hτ5) hGPA_x2
        exact hTK.1 B5 (plTorusShell (7 / 16) (1 / 2)) F_out β_out hPA_Fout
          (fun u hu => (hFout_dist u hu).2) hPA_βout_raw
      have hPA_B6 : IsPiecewiseAffineMapOn B6 β_out :=
        hSubPart.2.2.1 (plTorusShell (7 / 16) (1 / 2)) B6 cells_B6 β_out hPA_βout_raw
          (fun _ hu => ⟨by linarith [hu.1], hu.2.1⟩) hPart_B6
      have hPA_B7 : IsPiecewiseAffineMapOn B7 b_out :=
        hSubPart.2.2.1 (plTorusShell (1 / 2) (3 / 4)) B7 cells_B7 b_out hPA_out
          (fun _ hu => ⟨hu.1, hu.2.1⟩) hPart_B7
      have hPasteBand : ∀ {ρ_a ρ_b ρ_c : ℝ} {F₁ F₂ : R3 → R3},
          0 < ρ_a → ρ_a < ρ_b → ρ_b < ρ_c → ρ_c ≤ 3 / 4 →
          IsPiecewiseAffineMapOn (wfe_annEastBand ρ_a ρ_b (-(5 / 16)) (5 / 16)) F₁ →
          IsPiecewiseAffineMapOn (wfe_annEastBand ρ_b ρ_c (-(5 / 16)) (5 / 16)) F₂ →
          Set.EqOn G_ann F₁ (wfe_annEastBand ρ_a ρ_b (-(5 / 16)) (5 / 16)) →
          Set.EqOn G_ann F₂ (wfe_annEastBand ρ_b ρ_c (-(5 / 16)) (5 / 16)) →
          IsPiecewiseAffineMapOn (wfe_annEastBand ρ_a ρ_c (-(5 / 16)) (5 / 16)) G_ann := by
        intro ρ_a ρ_b ρ_c F₁ F₂ ha hab hbc hc34 hPA₁ hPA₂ hEq₁ hEq₂
        have hCl₁ := (hModel.1 ρ_a ρ_b (-(5 / 16)) (5 / 16)
          ha hab (le_trans (le_of_lt hbc) hc34) (by norm_num) (by norm_num) (by norm_num)).2.1
        have hCl₂ := (hModel.1 ρ_b ρ_c (-(5 / 16)) (5 / 16)
          (lt_trans ha hab) hbc hc34 (by norm_num) (by norm_num) (by norm_num)).2.1
        rw [← hBand_union ρ_a ρ_b ρ_c (le_of_lt hab) (le_of_lt hbc)]
        exact hTK.2.1 _ _ G_ann F₁ F₂ hCl₁ hCl₂ (hBand_disj ρ_a ρ_b ρ_c ha hab hbc hc34)
          hPA₁ hPA₂ hEq₁ hEq₂
      have hPA_23 : IsPiecewiseAffineMapOn (wfe_annEastBand (1 / 4) (19 / 64) (-(5 / 16)) (5 / 16)) G_ann :=
        hPasteBand (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPA_B2 hPA_B3 hEq_B2 hEq_B3
      have hPA_24 : IsPiecewiseAffineMapOn (wfe_annEastBand (1 / 4) (29 / 64) (-(5 / 16)) (5 / 16)) G_ann :=
        hPasteBand (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hPA_23 hPA_B4 (Set.eqOn_refl _ _) hEq_B4
      have hPA_25 : IsPiecewiseAffineMapOn (wfe_annEastBand (1 / 4) (15 / 32) (-(5 / 16)) (5 / 16)) G_ann :=
        hPasteBand (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hPA_24 hPA_B5 (Set.eqOn_refl _ _) hEq_B5
      have hPA_26 : IsPiecewiseAffineMapOn (wfe_annEastBand (1 / 4) (1 / 2) (-(5 / 16)) (5 / 16)) G_ann :=
        hPasteBand (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hPA_25 hPA_B6 (Set.eqOn_refl _ _) hEq_B6
      have hPA_wide : IsPiecewiseAffineMapOn shellPieceAnnWide G_ann := by
        rwa [← hWide_eq]
      have hPA_16 : IsPiecewiseAffineMapOn (wfe_annEastBand (1 / 8) (1 / 2) (-(5 / 16)) (5 / 16)) G_ann :=
        hPasteBand (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hPA_B1 hPA_26 hEq_B1 (Set.eqOn_refl _ _)
      have hPA_ext : IsPiecewiseAffineMapOn X_wide_ext G_ann :=
        hPasteBand (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hPA_16 hPA_B7 (Set.eqOn_refl _ _) hEq_B7
      have hEq_ann : shellPieceAnn = wfe_annEastBand (1 / 4) (1 / 2) (-(1 / 4)) (1 / 4) := by
        ext u
        simp only [shellPieceAnn, plTorusShell, wfe_annEastBand, Set.mem_setOf_eq, abs_le]
        tauto
      have hAnn_props := hModel.1 (1 / 4) (1 / 2) (-(1 / 4)) (1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hDec_ann : ∀ u ∈ shellPieceAnn, 5 / 4 ≤ u 0 ∧ plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
        rw [hEq_ann]; exact hAnn_props.1
      have hComp_ann : IsCompact shellPieceAnn := by
        rw [hEq_ann]; exact hAnn_props.2.2.1
      obtain ⟨cells_ann, hPart_ann0⟩ := hAnn_props.2.2.2.2.2
      have hPart_ann : IsPolyCellPartition shellPieceAnn cells_ann := by
        rwa [hEq_ann]
      have hSub_ann_wide : shellPieceAnn ⊆ shellPieceAnnWide :=
        fun _ hu => ⟨hu.1, hu.2.1, by linarith [hu.2.2]⟩
      have hPA_ann : IsPiecewiseAffineMapOn shellPieceAnn G_ann :=
        hSubPart.2.2.1 shellPieceAnnWide shellPieceAnn cells_ann G_ann hPA_wide hSub_ann_wide hPart_ann
      exact ⟨hPA_wide, hPA_ext, hPA_ann, hDec_ann, hComp_ann, hSub_ann_wide⟩
    clear hGPA_flare hGPA_rad hGPA_abs hGPA_x2 hGPA_x1 hGPA_x0 hGPA_const
      hFlare_one hFlare_zero hFlare_abs hFlare_mono hLatFull
    have hCol_out : ∀ u ∈ shellPieceAnnWide, 15 / 32 ≤ plTorusDist u → G_ann u = β_out u := by
      intro u hu h15
      exact hEq_B6 ⟨h15, hu.1.2, hu.2.1, (abs_le.mp hu.2.2).1, (abs_le.mp hu.2.2).2⟩
    have hCol_in : ∀ v ∈ shellPieceAnnWide, plTorusDist v ≤ 9 / 32 → G_ann v = β_in v := by
      intro v hv h9
      exact hEq_B2 ⟨hv.1.1, h9, hv.2.1, (abs_le.mp hv.2.2).1, (abs_le.mp hv.2.2).2⟩
    have hOpenTorus_in : b_in '' plOpenSolidTorus (1 / 4) ⊆ O_sub := by
      rintro y ⟨w, hw, rfl⟩
      have hd_lt : plTorusDist w < 1 / 4 := hw
      have hw_sol : w ∈ plSolidTorus (1 / 4) := le_of_lt hd_lt
      have hy_Nin : b_in w ∈ N_in := by rw [← hImg_in]; exact Set.mem_image_of_mem _ hw_sol
      by_contra hy_not_sub
      have hy_bdry : b_in w ∈ N_in \ O_sub := ⟨hy_Nin, hy_not_sub⟩
      rw [hBdry_in] at hy_bdry
      rcases hy_bdry with ⟨v, hv, hEq⟩
      have hd_eq : plTorusDist v = 1 / 4 := hv
      have wv : w = v := hInj_in hw_sol (le_of_eq hd_eq) hEq.symm
      rw [wv, hd_eq] at hd_lt
      linarith
    have hImg_wide : G_ann '' shellPieceAnnWide ⊆ V_out \ O_sub := by
      rintro y ⟨u, hu, rfl⟩
      have habs : -(5 / 16 : ℝ) ≤ u 1 ∧ u 1 ≤ 5 / 16 := abs_le.mp hu.2.2
      rcases le_total (15 / 32) (plTorusDist u) with h15 | h15
      · rw [hCol_out u hu h15]
        exact hMaps_βout ⟨by linarith, hu.1.2⟩
      · rcases le_total (29 / 64) (plTorusDist u) with h29 | h29
        · have hu5 : u ∈ B5 := ⟨h29, h15, hu.2.1, habs.1, habs.2⟩
          rw [hEq_B5 hu5]
          exact hMaps_βout (hFout_dist u hu5).2
        · rcases le_total (19 / 64) (plTorusDist u) with h19 | h19
          · have hu4 : u ∈ B4 := ⟨h19, h29, hu.2.1, habs.1, habs.2⟩
            rw [hEq_B4 hu4]
            have hu_mid : u ∈ annModelWideMid := hB4_eq_mid ▸ hu4
            exact (hImg_Gmid (Set.mem_image_of_mem _ hu_mid)).1
          · rcases le_total (9 / 32) (plTorusDist u) with h9 | h9
            · have hu3 : u ∈ B3 := ⟨h9, h19, hu.2.1, habs.1, habs.2⟩
              rw [hEq_B3 hu3]
              exact hMaps_βin (hFin_dist u hu3).2
            · rw [hCol_in u hu h9]
              exact hMaps_βin ⟨hu.1.1, by linarith⟩
    have hStrata_tri : ∀ u ∈ X_wide_ext,
        (1 / 2 < plTorusDist u → G_ann u ∉ V_out) ∧
        (u ∈ shellPieceAnnWide → G_ann u ∈ V_out \ O_sub) ∧
        (plTorusDist u < 1 / 4 → G_ann u ∈ O_sub) := by
      intro u hu
      refine ⟨?_, fun hw => hImg_wide (Set.mem_image_of_mem _ hw), ?_⟩
      · intro hgt hyV
        have hu7 : u ∈ B7 := ⟨le_of_lt hgt, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2⟩
        rw [hEq_B7 hu7] at hyV
        have hu_diff : u ∈ plTorusShell (1 / 2) (3 / 4) \ plTorusBdry (1 / 2) :=
          ⟨⟨le_of_lt hgt, hu.2.1⟩, fun heq => by change plTorusDist u = 1 / 2 at heq; linarith⟩
        exact Set.disjoint_left.mp hDisj_out hyV (Set.mem_image_of_mem _ hu_diff)
      · intro hlt
        have hu1 : u ∈ B1 := ⟨hu.1, le_of_lt hlt, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2⟩
        rw [hEq_B1 hu1]
        exact hOpenTorus_in (Set.mem_image_of_mem _ hlt)
    have hStrata_ext : ∀ u ∈ X_wide_ext, G_ann u ∈ V_out \ O_sub ↔ u ∈ shellPieceAnnWide := by
      intro u hu
      obtain ⟨hOut, hMid, hIn⟩ := hStrata_tri u hu
      constructor
      · intro hyW
        have hle : plTorusDist u ≤ 1 / 2 := by
          by_contra hgt; exact hOut (not_le.mp hgt) hyW.1
        have hge : 1 / 4 ≤ plTorusDist u := by
          by_contra hlt; exact hyW.2 (hIn (not_le.mp hlt))
        exact ⟨⟨hge, hle⟩, hu.2.2.1, abs_le.mpr ⟨hu.2.2.2.1, hu.2.2.2.2⟩⟩
      · exact hMid
    have hPhi_wide : ∀ u ∈ shellPieceAnnWide,
        (29 / 64 < plTorusDist u → plTorusDist (Φ_col (G_ann u)) = plTorusDist u) ∧
        (19 / 64 ≤ plTorusDist u → plTorusDist u ≤ 29 / 64 →
          19 / 64 ≤ plTorusDist (Φ_col (G_ann u)) ∧ plTorusDist (Φ_col (G_ann u)) ≤ 29 / 64) ∧
        (plTorusDist u < 19 / 64 → plTorusDist (Φ_col (G_ann u)) = plTorusDist u) := by
      intro u hu
      have habs : -(5 / 16 : ℝ) ≤ u 1 ∧ u 1 ≤ 5 / 16 := abs_le.mp hu.2.2
      refine ⟨?_, ?_, ?_⟩
      · intro hgt29
        rcases le_total (15 / 32) (plTorusDist u) with h15 | h15
        · rw [hCol_out u hu h15, hInv_βout u ⟨by linarith, hu.1.2⟩]
        · have hu5 : u ∈ B5 := ⟨le_of_lt hgt29, h15, hu.2.1, habs.1, habs.2⟩
          rw [hEq_B5 hu5, hInv_βout _ (hFout_dist u hu5).2, (hFout_dist u hu5).1]
      · intro h19 h29
        have hu4 : u ∈ B4 := ⟨h19, h29, hu.2.1, habs.1, habs.2⟩
        have hu_mid : u ∈ annModelWideMid := hB4_eq_mid ▸ hu4
        rw [hEq_B4 hu4]
        rcases lt_or_eq_of_le h19 with hgt19 | heq19
        · rcases lt_or_eq_of_le h29 with hlt29 | heq29
          · obtain ⟨hlo, hhi⟩ := hInt_Gmid u hu_mid hgt19 hlt29
            exact ⟨le_of_lt hlo, le_of_lt hhi⟩
          · rw [(hEndOut_Gmid u hu_mid heq29).2]; norm_num
        · rw [(hEndIn_Gmid u hu_mid heq19.symm).2]; norm_num
      · intro hlt19
        rcases le_total (9 / 32) (plTorusDist u) with h9 | h9
        · have hu3 : u ∈ B3 := ⟨h9, le_of_lt hlt19, hu.2.1, habs.1, habs.2⟩
          rw [hEq_B3 hu3, hInv_βin _ (hFin_dist u hu3).2, (hFin_dist u hu3).1]
        · rw [hCol_in u hu h9, hInv_βin u ⟨hu.1.1, by linarith⟩]
    have hInj_wide : Set.InjOn G_ann shellPieceAnnWide := by
      intro u hu v hv hGeq
      have hd_eq : plTorusDist (Φ_col (G_ann u)) = plTorusDist (Φ_col (G_ann v)) :=
        congrArg (fun y => plTorusDist (Φ_col y)) hGeq
      obtain ⟨hOut_u, hMid_u, hIn_u⟩ := hPhi_wide u hu
      obtain ⟨hOut_v, hMid_v, hIn_v⟩ := hPhi_wide v hv
      have habs_u := abs_le.mp hu.2.2
      have habs_v := abs_le.mp hv.2.2
      obtain ⟨_, hdist_u⟩ := hDec_ext u ⟨by linarith [hu.1.1], by linarith [hu.1.2], hu.2.1, habs_u.1, habs_u.2⟩
      obtain ⟨_, hdist_v⟩ := hDec_ext v ⟨by linarith [hv.1.1], by linarith [hv.1.2], hv.2.1, habs_v.1, habs_v.2⟩
      rcases lt_or_ge (29 / 64) (plTorusDist u) with hgt29_u | hle29_u
      · have hdu := hOut_u hgt29_u
        have hgt29_v : 29 / 64 < plTorusDist v := by
          by_contra hle29_v
          have hle := not_lt.mp hle29_v
          rcases le_or_gt (19 / 64) (plTorusDist v) with hge19_v | hlt19_v
          · linarith [(hMid_v hge19_v hle).2]
          · linarith [hIn_v hlt19_v]
        have hdv := hOut_v hgt29_v
        have hr_eq : plTorusDist u = plTorusDist v := by linarith
        rcases le_or_gt (15 / 32) (plTorusDist u) with h15_u | h15_u
        · rw [hCol_out u hu h15_u, hCol_out v hv (hr_eq ▸ h15_u)] at hGeq
          exact hInj_βout ⟨by linarith, hu.1.2⟩ ⟨by linarith, hv.1.2⟩ hGeq
        · have hu5 : u ∈ B5 := ⟨le_of_lt hgt29_u, le_of_lt h15_u, hu.2.1, habs_u.1, habs_u.2⟩
          have hv5 : v ∈ B5 := ⟨le_of_lt hgt29_v, le_of_lt (hr_eq ▸ h15_u), hv.2.1, habs_v.1, habs_v.2⟩
          rw [hEq_B5 hu5, hEq_B5 hv5] at hGeq
          have hF_eq : F_out u = F_out v :=
            hInj_βout (hFout_dist u hu5).2 (hFout_dist v hv5).2 hGeq
          have h0_eq : u 0 = v 0 := by
            change (F_out u) 0 = (F_out v) 0; rw [hF_eq]
          have h2_eq : u 2 = v 2 := by
            change (F_out u) 2 = (F_out v) 2; rw [hF_eq]
          have h1_flare : (F_out u) 1 = (F_out v) 1 := congrArg (fun x : R3 => x 1) hF_eq
          dsimp only [F_out, BraidClosure.mkR3] at h1_flare
          rw [← hdist_u, ← hdist_v, ← hr_eq] at h1_flare
          have hτ : 64 * plTorusDist u - 29 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have h1_eq : u 1 = v 1 := hFlare_inj _ hτ (u 1) (v 1) h1_flare
          ext i; fin_cases i
          · exact h0_eq
          · exact h1_eq
          · exact h2_eq
      · rcases le_or_gt (19 / 64) (plTorusDist u) with hge19_u | hlt19_u
        · have hdu := hMid_u hge19_u hle29_u
          have hle29_v : plTorusDist v ≤ 29 / 64 := by
            by_contra hgt; linarith [hOut_v (not_le.mp hgt), hdu.2]
          have hge19_v : 19 / 64 ≤ plTorusDist v := by
            by_contra hlt; linarith [hIn_v (not_le.mp hlt), hdu.1]
          have hu4 : u ∈ B4 := ⟨hge19_u, hle29_u, hu.2.1, habs_u.1, habs_u.2⟩
          have hv4 : v ∈ B4 := ⟨hge19_v, hle29_v, hv.2.1, habs_v.1, habs_v.2⟩
          rw [hEq_B4 hu4, hEq_B4 hv4] at hGeq
          exact hInj_Gmid (hB4_eq_mid ▸ hu4) (hB4_eq_mid ▸ hv4) hGeq
        · have hdu := hIn_u hlt19_u
          have hlt19_v : plTorusDist v < 19 / 64 := by
            by_contra hge19_v
            have hge := not_lt.mp hge19_v
            rcases le_or_gt (plTorusDist v) (29 / 64) with hle29_v | hgt29_v
            · linarith [(hMid_v hge hle29_v).1]
            · linarith [hOut_v hgt29_v]
          have hdv := hIn_v hlt19_v
          have hr_eq : plTorusDist u = plTorusDist v := by linarith
          rcases le_or_gt (plTorusDist u) (9 / 32) with h9_u | h9_u
          · rw [hCol_in u hu h9_u, hCol_in v hv (hr_eq ▸ h9_u)] at hGeq
            exact hInj_βin ⟨hu.1.1, by linarith⟩ ⟨hv.1.1, by linarith⟩ hGeq
          · have hu3 : u ∈ B3 := ⟨le_of_lt h9_u, le_of_lt hlt19_u, hu.2.1, habs_u.1, habs_u.2⟩
            have hv3 : v ∈ B3 := ⟨le_of_lt (hr_eq ▸ h9_u), le_of_lt hlt19_v, hv.2.1, habs_v.1, habs_v.2⟩
            rw [hEq_B3 hu3, hEq_B3 hv3] at hGeq
            have hF_eq : F_in u = F_in v :=
              hInj_βin (hFin_dist u hu3).2 (hFin_dist v hv3).2 hGeq
            have h0_eq : u 0 = v 0 := by
              change (F_in u) 0 = (F_in v) 0; rw [hF_eq]
            have h2_eq : u 2 = v 2 := by
              change (F_in u) 2 = (F_in v) 2; rw [hF_eq]
            have h1_flare : (F_in u) 1 = (F_in v) 1 := congrArg (fun x : R3 => x 1) hF_eq
            dsimp only [F_in, BraidClosure.mkR3] at h1_flare
            rw [← hdist_u, ← hdist_v, ← hr_eq] at h1_flare
            have hτ : 19 - 64 * plTorusDist u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
            have h1_eq : u 1 = v 1 := hFlare_inj _ hτ (u 1) (v 1) h1_flare
            ext i; fin_cases i
            · exact h0_eq
            · exact h1_eq
            · exact h2_eq
    have hInj_ext : Set.InjOn G_ann X_wide_ext := by
      intro u hu v hv hGeq
      obtain ⟨hOut_u, hMid_u, hIn_u⟩ := hStrata_tri u hu
      obtain ⟨hOut_v, hMid_v, hIn_v⟩ := hStrata_tri v hv
      have hSub_sub_V : O_sub ⊆ V_out := hSub_Osub.trans (hSub_Nin.trans hSub_Oin)
      rcases lt_or_ge (1 / 2) (plTorusDist u) with hgt_u | hle_u
      · have hy_notV : G_ann u ∉ V_out := hOut_u hgt_u
        have hgt_v : 1 / 2 < plTorusDist v := by
          by_contra hle_v
          rcases le_or_gt (1 / 4) (plTorusDist v) with hge_v | hlt_v
          · exact hy_notV (hGeq ▸ (hMid_v ⟨⟨hge_v, not_lt.mp hle_v⟩, hv.2.2.1,
              abs_le.mpr ⟨hv.2.2.2.1, hv.2.2.2.2⟩⟩).1)
          · exact hy_notV (hGeq ▸ hSub_sub_V (hIn_v hlt_v))
        have hu7 : u ∈ B7 := ⟨le_of_lt hgt_u, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2⟩
        have hv7 : v ∈ B7 := ⟨le_of_lt hgt_v, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩
        rw [hEq_B7 hu7, hEq_B7 hv7] at hGeq
        exact hInj_out ⟨le_of_lt hgt_u, hu.2.1⟩ ⟨le_of_lt hgt_v, hv.2.1⟩ hGeq
      · rcases le_or_gt (1 / 4) (plTorusDist u) with hge_u | hlt_u
        · have hu_w : u ∈ shellPieceAnnWide :=
            ⟨⟨hge_u, hle_u⟩, hu.2.2.1, abs_le.mpr ⟨hu.2.2.2.1, hu.2.2.2.2⟩⟩
          have hv_w : v ∈ shellPieceAnnWide :=
            (hStrata_ext v hv).mp (hGeq ▸ hMid_u hu_w)
          exact hInj_wide hu_w hv_w hGeq
        · have hy_sub : G_ann u ∈ O_sub := hIn_u hlt_u
          have hlt_v : plTorusDist v < 1 / 4 := by
            by_contra hge_v
            rcases lt_or_ge (1 / 2) (plTorusDist v) with hgt_v | hle_v
            · exact hOut_v hgt_v (hGeq.symm ▸ hSub_sub_V hy_sub)
            · exact (hMid_v ⟨⟨not_lt.mp hge_v, hle_v⟩, hv.2.2.1,
                abs_le.mpr ⟨hv.2.2.2.1, hv.2.2.2.2⟩⟩).2 (hGeq.symm ▸ hy_sub)
          have hu1 : u ∈ B1 := ⟨hu.1, le_of_lt hlt_u, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2⟩
          have hv1 : v ∈ B1 := ⟨hv.1, le_of_lt hlt_v, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩
          rw [hEq_B1 hu1, hEq_B1 hv1] at hGeq
          exact hInj_in (le_of_lt hlt_u) (le_of_lt hlt_v) hGeq
    have hProp_out : ∀ u ∈ shellPieceAnnWide, G_ann u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2) := by
      intro u hu
      have habs := abs_le.mp hu.2.2
      constructor
      · intro hy
        rcases le_or_gt (15 / 32) (plTorusDist u) with h15 | h15
        · rw [hCol_out u hu h15] at hy
          exact (hProp_βout u ⟨by linarith, hu.1.2⟩).mp hy
        · exfalso
          rcases le_or_gt (29 / 64) (plTorusDist u) with h29 | h29
          · have hu5 : u ∈ B5 := ⟨h29, le_of_lt h15, hu.2.1, habs.1, habs.2⟩
            rw [hEq_B5 hu5] at hy
            have hbdry := (hProp_βout _ (hFout_dist u hu5).2).mp hy
            change plTorusDist (F_out u) = 1 / 2 at hbdry
            rw [(hFout_dist u hu5).1] at hbdry
            linarith
          · rcases le_or_gt (19 / 64) (plTorusDist u) with h19 | h19
            · have hu4 : u ∈ B4 := ⟨h19, le_of_lt h29, hu.2.1, habs.1, habs.2⟩
              rw [hEq_B4 hu4] at hy
              exact hy.2 (hSub_mid (hImg_Gmid (Set.mem_image_of_mem _ (hB4_eq_mid ▸ hu4)))).1
            · rcases le_or_gt (9 / 32) (plTorusDist u) with h9 | h9
              · have hu3 : u ∈ B3 := ⟨h9, le_of_lt h19, hu.2.1, habs.1, habs.2⟩
                rw [hEq_B3 hu3] at hy
                exact hy.2 (hInOin_βin _ (hFin_dist u hu3).2)
              · rw [hCol_in u hu (le_of_lt h9)] at hy
                exact hy.2 (hInOin_βin u ⟨hu.1.1, by linarith⟩)
      · intro hbdry
        have hd : plTorusDist u = 1 / 2 := hbdry
        rw [hCol_out u hu (by linarith)]
        exact (hProp_βout u ⟨by linarith, le_of_eq hd⟩).mpr hbdry
    have hProp_in : ∀ u ∈ shellPieceAnnWide, G_ann u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4) := by
      intro u hu
      have habs := abs_le.mp hu.2.2
      constructor
      · intro hy
        rcases le_or_gt (plTorusDist u) (9 / 32) with h9 | h9
        · rw [hCol_in u hu h9] at hy
          exact (hProp_βin u ⟨hu.1.1, by linarith⟩).mp hy
        · exfalso
          rcases le_or_gt (plTorusDist u) (19 / 64) with h19 | h19
          · have hu3 : u ∈ B3 := ⟨le_of_lt h9, h19, hu.2.1, habs.1, habs.2⟩
            rw [hEq_B3 hu3] at hy
            have hbdry := (hProp_βin _ (hFin_dist u hu3).2).mp hy
            change plTorusDist (F_in u) = 1 / 4 at hbdry
            rw [(hFin_dist u hu3).1] at hbdry
            linarith
          · rcases le_or_gt (plTorusDist u) (29 / 64) with h29 | h29
            · have hu4 : u ∈ B4 := ⟨le_of_lt h19, h29, hu.2.1, habs.1, habs.2⟩
              rw [hEq_B4 hu4] at hy
              exact (hSub_mid (hImg_Gmid (Set.mem_image_of_mem _ (hB4_eq_mid ▸ hu4)))).2 hy.1
            · rcases le_or_gt (15 / 32) (plTorusDist u) with h15 | h15
              · rw [hCol_out u hu h15] at hy
                exact hAvoid_βout u ⟨by linarith, hu.1.2⟩ hy.1
              · have hu5 : u ∈ B5 := ⟨le_of_lt h29, le_of_lt h15, hu.2.1, habs.1, habs.2⟩
                rw [hEq_B5 hu5] at hy
                exact hAvoid_βout _ (hFout_dist u hu5).2 hy.1
      · intro hbdry
        have hd : plTorusDist u = 1 / 4 := hbdry
        rw [hCol_in u hu (by linarith)]
        exact (hProp_βin u ⟨le_of_eq hd.symm, by linarith⟩).mpr hbdry
    have hOri_wide : HasOrientedPAOn σ_ori shellPieceAnnWide G_ann := by
      have hWide_props := hModel.1 (1 / 4) (1 / 2) (-(5 / 16)) (5 / 16)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hPreconn_wide : IsPreconnected (interior shellPieceAnnWide) := by
        rw [← hWide_eq]; exact hWide_props.2.2.2.2.1
      have hInt_B6 := (hModel.1 (15 / 32) (1 / 2) (-(5 / 16)) (5 / 16)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.1
      let p_seed : R3 := BraidClosure.mkR3 (159 / 64) 0 0
      have hp_dist : plTorusDist p_seed = 31 / 64 := by
        dsimp only [plTorusDist, p_seed, BraidClosure.mkR3]
        norm_num
      have hp_intB6 : p_seed ∈ interior B6 := by
        rw [hInt_B6, Set.mem_setOf_eq, hp_dist]
        dsimp only [p_seed, BraidClosure.mkR3]
        norm_num
      have hp_sh : p_seed ∈ plTorusShell (7 / 16) (1 / 2) := by
        rw [plTorusShell, Set.mem_setOf_eq, hp_dist]; norm_num
      obtain ⟨_, cells_βout, hPart_βout, hAff_βout⟩ := hOri_βout
      have hp_union : p_seed ∈ {x : R3 | ∃ H ∈ cells_βout, x ∈ polyCellSet H} :=
        hPart_βout.2.2 ▸ hp_sh
      obtain ⟨H₀, hH₀, hp_H₀⟩ := hp_union
      have hConv_H₀ : Convex ℝ (polyCellSet H₀) := by
        intro x hx y hy a b ha hb hab p hp
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
            ≤ a * p.2 + b * p.2 :=
              add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
                (mul_le_mul_of_nonneg_left (hy p hp) hb)
          _ = (a + b) * p.2 := by ring
          _ = p.2 := by rw [hab, one_mul]
      have hClos_eq : closure (interior (polyCellSet H₀)) = closure (polyCellSet H₀) :=
        hConv_H₀.closure_interior_eq_closure_of_nonempty_interior (hPart_βout.1 H₀ hH₀)
      have hp_clos : p_seed ∈ closure (interior (polyCellSet H₀)) :=
        hClos_eq ▸ subset_closure hp_H₀
      obtain ⟨x₀, hx₀_B6, hx₀_H₀⟩ :=
        mem_closure_iff.mp hp_clos (interior B6) isOpen_interior hp_intB6
      obtain ⟨r₀, hr₀, hBall_sub⟩ :=
        Metric.isOpen_iff.mp (isOpen_interior.inter isOpen_interior) x₀ ⟨hx₀_B6, hx₀_H₀⟩
      obtain ⟨A₀, hDet_A₀, hEq_A₀⟩ := hAff_βout H₀ hH₀
      have hB6_sub_wide : B6 ⊆ shellPieceAnnWide := by
        rw [← hWide_eq]
        intro u hu; exact ⟨by linarith [hu.1], hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2⟩
      have hBall_in_wide : Metric.ball x₀ r₀ ⊆ interior shellPieceAnnWide :=
        fun x hx => interior_mono hB6_sub_wide (hBall_sub hx).1
      have hEq_ball : Set.EqOn G_ann A₀ (Metric.ball x₀ r₀) := by
        intro x hx
        rw [hEq_B6 (interior_subset (hBall_sub hx).1), hEq_A₀ (interior_subset (hBall_sub hx).2)]
      exact hTK.2.2.2.1 σ_ori shellPieceAnnWide G_ann hσ_ori hPA_wide hInj_wide hPreconn_wide
        ⟨x₀, r₀, hr₀, hBall_in_wide, A₀, hDet_A₀, hEq_ball⟩
    exact ⟨G_ann, hPA_ext, hPA_ann, hOri_wide, hInj_ext, hInj_wide,
      hImg_wide, hStrata_ext, hProp_out, hProp_in, hCol_out, hCol_in,
      hDec_ann, hComp_ann, hSub_ann_wide⟩
  let S_cut_open : Set R3 := {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4}
  let W_tube : Set R3 := (V_out \ O_sub) \ (G_ann '' S_cut_open)
  let K_ann : Set R3 := G_ann '' shellPieceAnn
  have hClosed_Kann : IsClosed K_ann := (hComp_ann.image_of_continuousOn hPA_ann.1).isClosed
  have hInt_tube : interior W_tube = (O_in \ N_in) \ K_ann := by
    refine Set.Subset.antisymm ?_ ?_
    · intro y hy
      have hy_intW : y ∈ O_in \ N_in := hInt_W ▸ interior_mono Set.sdiff_subset hy
      refine ⟨hy_intW, ?_⟩
      rintro ⟨u, hu_ann, rfl⟩
      have hy_tube : G_ann u ∈ W_tube := interior_subset hy
      have hnot_lt : ¬ (|u 1| < 1 / 4) := fun hlt =>
        hy_tube.2 (Set.mem_image_of_mem _ ⟨hu_ann, hlt⟩)
      have hu1_eq : |u 1| = 1 / 4 := le_antisymm hu_ann.2.2 (not_lt.mp hnot_lt)
      obtain ⟨hu0_lo, hdist_u⟩ := hDec_ann u hu_ann
      let γ : ℝ → R3 := fun t => BraidClosure.mkR3 (u 0) ((1 - t) * u 1) (u 2)
      have hγ0 : γ 0 = u := by
        ext i; fin_cases i <;> dsimp [γ, BraidClosure.mkR3] <;> ring
      have hCont_γ : Continuous γ := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> dsimp [γ, BraidClosure.mkR3]
        · exact continuous_const
        · exact (continuous_const.sub continuous_id).mul continuous_const
        · exact continuous_const
      have hMaps_γ : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) shellPieceAnn := by
        intro t ⟨ht0, ht1⟩
        have h1_abs : |γ t 1| ≤ 1 / 4 := by
          change |(1 - t) * u 1| ≤ 1 / 4
          rw [abs_mul, abs_of_nonneg (by linarith), hu1_eq]
          linarith
        have hmax_γ : max (|γ t 0|) (|γ t 1|) = u 0 := by
          have h0 : |γ t 0| = u 0 := by
            change |u 0| = u 0; exact abs_of_nonneg (by linarith)
          rw [h0, max_eq_left (by linarith)]
        have hd_γ : plTorusDist (γ t) = plTorusDist u := by
          dsimp only [plTorusDist]; rw [hmax_γ]
          change max (|u 0 - 2|) (|u 2|) = plTorusDist u
          exact hdist_u.symm
        exact ⟨by rw [plTorusShell, Set.mem_ofPred_eq, hd_γ]; exact hu_ann.1,
          show 0 ≤ u 0 by linarith, h1_abs⟩
      have hCont_Gγ : ContinuousOn (fun t : ℝ => G_ann (γ t)) (Set.Icc (0 : ℝ) 1) :=
        hPA_ann.1.comp hCont_γ.continuousOn hMaps_γ
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior (G_ann u) hy
      obtain ⟨δ, hδ, hCont_δ⟩ :=
        Metric.continuousOn_iff.mp hCont_Gγ 0 ⟨le_rfl, zero_le_one⟩ ε hε
      let t₀ : ℝ := min (δ / 2) (1 / 2)
      have ht₀_pos : 0 < t₀ := lt_min (by linarith) (by norm_num)
      have ht₀_le1 : t₀ ≤ δ / 2 := min_le_left _ _
      have ht₀_le2 : t₀ ≤ 1 / 2 := min_le_right _ _
      have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht₀_pos, by linarith⟩
      have hdist_t₀ : dist t₀ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]; linarith
      have hInTube : G_ann (γ t₀) ∈ W_tube := by
        apply interior_subset
        apply hBall
        rw [Metric.mem_ball]
        simpa only [hγ0] using hCont_δ t₀ ht₀_mem hdist_t₀
      have hγ_cut : γ t₀ ∈ S_cut_open := by
        refine ⟨hMaps_γ ht₀_mem, ?_⟩
        change |(1 - t₀) * u 1| < 1 / 4
        rw [abs_mul, abs_of_nonneg (by linarith), hu1_eq]
        linarith
      exact hInTube.2 (Set.mem_image_of_mem _ hγ_cut)
    · refine interior_maximal ?_ ?_
      · intro y ⟨hy_int, hy_notK⟩
        have hy_W : y ∈ V_out \ O_sub := interior_subset (hInt_W.symm ▸ hy_int)
        exact ⟨hy_W, fun hy_cut => hy_notK (Set.image_mono (fun _ h => h.1) hy_cut)⟩
      · rw [← hInt_W]
        exact isOpen_interior.sdiff hClosed_Kann
  have hG_eq_bout : ∀ u ∈ shellPieceAnn, u ∈ plTorusBdry (1 / 2) → G_ann u = b_out u := by
    intro u hu hbdry
    have hd : plTorusDist u = 1 / 2 := hbdry
    rw [hCol_out u (hSub_ann_wide hu) (by linarith), hEq_βout u hbdry]
  have hG_eq_bin : ∀ v ∈ shellPieceAnn, v ∈ plTorusBdry (1 / 4) → G_ann v = b_in v := by
    intro v hv hbdry
    have hd : plTorusDist v = 1 / 4 := hbdry
    rw [hCol_in v (hSub_ann_wide hv) (by linarith), hEq_βin v hbdry]
  clear hInt_Gmid hEndIn_Gmid hEndOut_Gmid hImg_Gmid hInj_Gmid hOri_Gmid
    hα₀_le hα₀_pos hc hInv_βin hInv_βout hMaps_Φcol hPA_Φcol hDisj_β
    hInOin_βin hProp_βin hEq_βin hMaps_βin hInj_βin hOri_βin
    hAvoid_βout hProp_βout hEq_βout hMaps_βout hInj_βout hOri_βout
    hLatFull hSub_mid hPA_out hPA_in hImg_in
  have hShell_union_AT : plTorusShell (1 / 4) (1 / 2) ⊆ shellPieceAnn ∪ shellPieceTube := by
    intro u hu
    rcases le_total (u 0) 0 with h0 | h0
    · exact Or.inr ⟨hu, Or.inl h0⟩
    · rcases le_total (|u 1|) (1 / 4) with h1 | h1
      · exact Or.inl ⟨hu, h0, h1⟩
      · exact Or.inr ⟨hu, Or.inr h1⟩
  have hFr_tube : W_tube \ interior W_tube =
      ((b_out '' (shellPieceTube ∩ plTorusBdry (1 / 2))) ∪
        (b_in '' (shellPieceTube ∩ plTorusBdry (1 / 4)))) ∪
      (G_ann '' (shellPieceAnn ∩ shellPieceTube)) := by
    rw [hInt_tube]
    ext y
    constructor
    · rintro ⟨hy_tube, hy_not_int⟩
      by_cases hyK : y ∈ K_ann
      · rcases hyK with ⟨u, hu_ann, rfl⟩
        have hnot_lt : ¬ (|u 1| < 1 / 4) := fun hlt =>
          hy_tube.2 (Set.mem_image_of_mem _ ⟨hu_ann, hlt⟩)
        exact Or.inr (Set.mem_image_of_mem _ ⟨hu_ann, hu_ann.1, Or.inr (not_lt.mp hnot_lt)⟩)
      · have hy_not_ON : y ∉ O_in \ N_in := fun hON => hy_not_int ⟨hON, hyK⟩
        have hy_frW : y ∈ (V_out \ O_sub) \ interior (V_out \ O_sub) :=
          ⟨hy_tube.1, fun hint => hy_not_ON (hInt_W ▸ hint)⟩
        rw [hFr_W] at hy_frW
        rcases hy_frW with hy_out | hy_in
        · rw [hBdry_out] at hy_out
          rcases hy_out with ⟨u, hu_bdry, rfl⟩
          have hu_eq : plTorusDist u = 1 / 2 := hu_bdry
          have hu_sh : u ∈ plTorusShell (1 / 4) (1 / 2) := ⟨by linarith, le_of_eq hu_eq⟩
          rcases hShell_union_AT hu_sh with hu_ann | hu_tube
          · exfalso
            exact hyK ⟨u, hu_ann, hG_eq_bout u hu_ann hu_bdry⟩
          · exact Or.inl (Or.inl (Set.mem_image_of_mem _ ⟨hu_tube, hu_bdry⟩))
        · rw [hBdry_in] at hy_in
          rcases hy_in with ⟨v, hv_bdry, rfl⟩
          have hv_eq : plTorusDist v = 1 / 4 := hv_bdry
          have hv_sh : v ∈ plTorusShell (1 / 4) (1 / 2) := ⟨le_of_eq hv_eq.symm, by linarith⟩
          rcases hShell_union_AT hv_sh with hv_ann | hv_tube
          · exfalso
            exact hyK ⟨v, hv_ann, hG_eq_bin v hv_ann hv_bdry⟩
          · exact Or.inl (Or.inr (Set.mem_image_of_mem _ ⟨hv_tube, hv_bdry⟩))
    · rintro ((⟨u, ⟨hu_tube, hu_bdry⟩, rfl⟩ | ⟨v, ⟨hv_tube, hv_bdry⟩, rfl⟩) |
        ⟨u, ⟨hu_ann, hu_tube⟩, rfl⟩)
      · have hy_out : b_out u ∈ V_out \ O_in := by
          rw [hBdry_out]; exact Set.mem_image_of_mem _ hu_bdry
        have hy_W : b_out u ∈ V_out \ O_sub :=
          ⟨hy_out.1, fun hsub => hy_out.2 (hSub_Nin (hSub_Osub hsub))⟩
        refine ⟨⟨hy_W, ?_⟩, fun h => hy_out.2 h.1.1⟩
        rintro ⟨w, ⟨hw_ann, hw_lt⟩, hEq⟩
        have hw_bdry : w ∈ plTorusBdry (1 / 2) :=
          (hProp_out w (hSub_ann_wide hw_ann)).mp (hEq ▸ hy_out)
        rw [hG_eq_bout w hw_ann hw_bdry] at hEq
        have hd_u : plTorusDist u = 1 / 2 := hu_bdry
        have hd_w : plTorusDist w = 1 / 2 := hw_bdry
        have hwu : w = u := hInj_out ⟨le_of_eq hd_w.symm, by linarith⟩
          ⟨le_of_eq hd_u.symm, by linarith⟩ hEq
        have hw0 : 5 / 4 ≤ w 0 := (hDec_ann w hw_ann).1
        rw [hwu] at hw0 hw_lt
        rcases hu_tube.2 with hu0 | hu1
        · linarith
        · linarith
      · have hy_in : b_in v ∈ N_in \ O_sub := by
          rw [hBdry_in]; exact Set.mem_image_of_mem _ hv_bdry
        have hy_W : b_in v ∈ V_out \ O_sub :=
          ⟨hSub_Oin (hSub_Nin hy_in.1), hy_in.2⟩
        refine ⟨⟨hy_W, ?_⟩, fun h => h.1.2 hy_in.1⟩
        rintro ⟨w, ⟨hw_ann, hw_lt⟩, hEq⟩
        have hw_bdry : w ∈ plTorusBdry (1 / 4) :=
          (hProp_in w (hSub_ann_wide hw_ann)).mp (hEq ▸ hy_in)
        rw [hG_eq_bin w hw_ann hw_bdry] at hEq
        have hd_v : plTorusDist v = 1 / 4 := hv_bdry
        have hd_w : plTorusDist w = 1 / 4 := hw_bdry
        have hwv : w = v := hInj_in (le_of_eq hd_w) (le_of_eq hd_v) hEq
        have hw0 : 5 / 4 ≤ w 0 := (hDec_ann w hw_ann).1
        rw [hwv] at hw0 hw_lt
        rcases hv_tube.2 with hv0 | hv1
        · linarith
        · linarith
      · have hy_W : G_ann u ∈ V_out \ O_sub :=
          hImg_wide (Set.mem_image_of_mem _ (hSub_ann_wide hu_ann))
        refine ⟨⟨hy_W, ?_⟩, fun h => h.2 (Set.mem_image_of_mem _ hu_ann)⟩
        rintro ⟨w, ⟨hw_ann, hw_lt⟩, hEq⟩
        have hwu : w = u := hInj_wide (hSub_ann_wide hw_ann) (hSub_ann_wide hu_ann) hEq
        have hw0 : 5 / 4 ≤ w 0 := (hDec_ann w hw_ann).1
        rw [hwu] at hw0 hw_lt
        rcases hu_tube.2 with hu0 | hu1
        · linarith
        · linarith
  have hChart_int_coord : ∀ {M_loc U_loc : Set R3} {φ_loc φ_inv_loc : R3 → R3} {y : R3},
      y ∈ interior U_loc →
      y ∈ U_loc ∩ M_loc →
      IsPLHomeoOn (closedCube3 1) U_loc φ_loc φ_inv_loc →
      U_loc ∩ M_loc = φ_loc '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} →
      φ_inv_loc y ∈ openCube3 1 ∧ φ_loc (φ_inv_loc y) = y ∧ 0 ≤ (φ_inv_loc y) 2 ∧
        ((fun x => φ_loc x) '' {x : R3 | x ∈ openCube3 1 ∧ 0 < x 2} ⊆ interior M_loc) := by
    intro M_loc U_loc φ_loc φ_inv_loc y hy_intU hy_UM hPL hHalf
    have hU_eq : U_loc = φ_loc '' closedCube3 1 := by
      ext z; constructor
      · intro hz; exact ⟨φ_inv_loc z, hPL.2.2.2.1 hz, hPL.2.2.2.2.2 z hz⟩
      · rintro ⟨x, hx, rfl⟩; exact hPL.2.2.1 hx
    have hComp_U : IsCompact U_loc := hU_eq ▸ hComp_cube1.image_of_continuousOn hPL.1.1
    have hInj_inv : Set.InjOn φ_inv_loc U_loc := by
      intro z₁ hz₁ z₂ hz₂ heq
      calc z₁ = φ_loc (φ_inv_loc z₁) := (hPL.2.2.2.2.2 z₁ hz₁).symm
        _ = φ_loc (φ_inv_loc z₂) := by rw [heq]
        _ = z₂ := hPL.2.2.2.2.2 z₂ hz₂
    have hInj_fwd : Set.InjOn φ_loc (closedCube3 1) := by
      intro x₁ hx₁ x₂ hx₂ heq
      calc x₁ = φ_inv_loc (φ_loc x₁) := (hPL.2.2.2.2.1 x₁ hx₁).symm
        _ = φ_inv_loc (φ_loc x₂) := by rw [heq]
        _ = x₂ := hPL.2.2.2.2.1 x₂ hx₂
    have hOpen_inv_int : IsOpen (φ_inv_loc '' interior U_loc) :=
      hTK.2.2.1 U_loc (interior U_loc) φ_inv_loc hComp_U hPL.2.1 hInj_inv isOpen_interior Set.Subset.rfl
    have hSub_open1 : φ_inv_loc '' interior U_loc ⊆ openCube3 1 := by
      rw [← hInt_cube1]
      refine interior_maximal ?_ hOpen_inv_int
      rintro x ⟨z, hz, rfl⟩
      exact hPL.2.2.2.1 (interior_subset hz)
    have hx_open : φ_inv_loc y ∈ openCube3 1 := hSub_open1 (Set.mem_image_of_mem _ hy_intU)
    have hφ_y : φ_loc (φ_inv_loc y) = y := hPL.2.2.2.2.2 y hy_UM.1
    have hx_2_nonneg : 0 ≤ (φ_inv_loc y) 2 := by
      rw [hHalf] at hy_UM
      rcases hy_UM with ⟨x, ⟨hx_c, hx2⟩, hEq⟩
      have hx_eq : x = φ_inv_loc y := by rw [← hEq, hPL.2.2.2.2.1 x hx_c]
      rwa [← hx_eq]
    let V_pos : Set R3 := {x : R3 | x ∈ openCube3 1 ∧ 0 < x 2}
    have hOpen_Vpos : IsOpen V_pos :=
      hOpen_openCube1.inter (isOpen_lt continuous_const (hCont_coord 2))
    have hOpen_imgV : IsOpen (φ_loc '' V_pos) :=
      hTK.2.2.1 (closedCube3 1) V_pos φ_loc hComp_cube1 hPL.1 hInj_fwd hOpen_Vpos
        (by rw [hInt_cube1]; intro x hx; exact hx.1)
    have hSub_intM : φ_loc '' V_pos ⊆ interior M_loc := by
      refine interior_maximal ?_ hOpen_imgV
      rintro z ⟨x, ⟨hx_op, hx2⟩, rfl⟩
      have hz_UM : φ_loc x ∈ U_loc ∩ M_loc := by
        rw [hHalf]
        exact Set.mem_image_of_mem _ ⟨fun i => le_of_lt (hx_op i), le_of_lt hx2⟩
      exact hz_UM.2
    exact ⟨hx_open, hφ_y, hx_2_nonneg, hSub_intM⟩
  have hMan_tube : IsPLManifoldWithBdry3 W_tube := by
    intro y₀ hy₀
    by_cases hy₀_K : y₀ ∈ K_ann
    · rcases hy₀_K with ⟨u₀, hu₀_ann, rfl⟩
      have hnot_lt : ¬ (|u₀ 1| < 1 / 4) := fun hlt =>
        hy₀.1.2 (Set.mem_image_of_mem _ ⟨hu₀_ann, hlt⟩)
      have hu₀_abs1 : |u₀ 1| = 1 / 4 := le_antisymm hu₀_ann.2.2 (not_lt.mp hnot_lt)
      obtain ⟨C, ψ, ψ_inv, hC_sub, hu₀_intC, hPL_ψ, hHalf_ψ⟩ := hModel.2 u₀ hu₀_ann hu₀_abs1
      have hC_eq : C = ψ '' closedCube3 1 := by
        ext u; constructor
        · intro hu; exact ⟨ψ_inv u, hPL_ψ.2.2.2.1 hu, hPL_ψ.2.2.2.2.2 u hu⟩
        · rintro ⟨x, hx, rfl⟩; exact hPL_ψ.2.2.1 hx
      let φ : R3 → R3 := fun x => G_ann (ψ x)
      let U : Set R3 := G_ann '' C
      have hU_eq : U = φ '' closedCube3 1 := by
        dsimp only [U, φ]; rw [hC_eq, Set.image_image]
      have hC_sub_ext : C ⊆ X_wide_ext := hC_sub.trans interior_subset
      have hPA_φ : IsPiecewiseAffineMapOn (closedCube3 1) φ :=
        hTK.1 (closedCube3 1) X_wide_ext ψ G_ann hPL_ψ.1
          (fun _ hx => hC_sub_ext (hPL_ψ.2.2.1 hx)) hPA_ext
      have hInj_φ : Set.InjOn φ (closedCube3 1) := by
        intro x₁ hx₁ x₂ hx₂ heq
        have hψ_eq : ψ x₁ = ψ x₂ :=
          hInj_ext (hC_sub_ext (hPL_ψ.2.2.1 hx₁)) (hC_sub_ext (hPL_ψ.2.2.1 hx₂)) heq
        calc x₁ = ψ_inv (ψ x₁) := (hPL_ψ.2.2.2.2.1 x₁ hx₁).symm
          _ = ψ_inv (ψ x₂) := by rw [hψ_eq]
          _ = x₂ := hPL_ψ.2.2.2.2.1 x₂ hx₂
      obtain ⟨_, φ_inv, hPL_φ0⟩ := hSubPart.1 (closedCube3 1) φ hComp_cube1 hPA_φ hInj_φ
      have hPL_φ : IsPLHomeoOn (closedCube3 1) U φ φ_inv := by rwa [hU_eq]
      have hOpen_GintC : IsOpen (G_ann '' interior C) :=
        hTK.2.2.1 X_wide_ext (interior C) G_ann hComp_ext hPA_ext hInj_ext
          isOpen_interior (interior_subset.trans hC_sub)
      have hy₀_intU : G_ann u₀ ∈ interior U :=
        interior_maximal (Set.image_mono interior_subset) hOpen_GintC
          (Set.mem_image_of_mem _ hu₀_intC)
      refine ⟨U, φ, φ_inv, hy₀_intU, hPL_φ, ?_⟩
      have hInter_eq : U ∩ W_tube =
          G_ann '' (C ∩ {u : R3 | u ∈ plTorusShell (1 / 4) (1 / 2) ∧ 0 ≤ u 0 ∧ 1 / 4 ≤ |u 1|}) := by
        ext y; constructor
        · rintro ⟨⟨u, huC, rfl⟩, hy_tube⟩
          have hu_ext : u ∈ X_wide_ext := hC_sub_ext huC
          have hu_wide : u ∈ shellPieceAnnWide := (hStrata_ext u hu_ext).mp hy_tube.1
          have h1_ge : 1 / 4 ≤ |u 1| := by
            by_contra hlt
            exact hy_tube.2 (Set.mem_image_of_mem _ ⟨⟨hu_wide.1, hu_wide.2.1, le_of_lt (not_le.mp hlt)⟩,
              not_le.mp hlt⟩)
          exact Set.mem_image_of_mem _ ⟨huC, hu_wide.1, hu_wide.2.1, h1_ge⟩
        · rintro ⟨u, ⟨huC, hu_sh, hu0, hu1_ge⟩, rfl⟩
          have hu_ext : u ∈ X_wide_ext := hC_sub_ext huC
          have hu_wide : u ∈ shellPieceAnnWide :=
            ⟨hu_sh, hu0, abs_le.mpr ⟨hu_ext.2.2.2.1, hu_ext.2.2.2.2⟩⟩
          refine ⟨Set.mem_image_of_mem _ huC, (hStrata_ext u hu_ext).mpr hu_wide, ?_⟩
          rintro ⟨w, ⟨hw_ann, hw_lt⟩, hEq⟩
          have hw_ext : w ∈ X_wide_ext := by
            have hw_w := hSub_ann_wide hw_ann
            exact ⟨by linarith [hw_w.1.1], by linarith [hw_w.1.2], hw_w.2.1,
              (abs_le.mp hw_w.2.2).1, (abs_le.mp hw_w.2.2).2⟩
          have hwu : w = u := hInj_ext hw_ext hu_ext hEq
          rw [hwu] at hw_lt
          linarith
      rw [hInter_eq, hHalf_ψ, Set.image_image]
    · have hy₀_not_ON : y₀ ∉ O_in \ N_in := by
        intro hON
        apply hy₀.2
        rw [hInt_tube]
        exact ⟨hON, hy₀_K⟩
      have hy₀_frW : y₀ ∈ (V_out \ O_sub) \ interior (V_out \ O_sub) :=
        ⟨hy₀.1.1, fun hint => hy₀_not_ON (hInt_W ▸ hint)⟩
      obtain ⟨U₀, φ₀, φ₀_inv, hy₀_intU₀, hPL₀, hHalf₀⟩ := hMan_W y₀ hy₀_frW
      have hy₀_U₀ : y₀ ∈ U₀ := interior_subset hy₀_intU₀
      obtain ⟨hx_star_open, hφ₀_xstar, hx_star_2_ge, hPos_sub_intW⟩ :=
        hChart_int_coord hy₀_intU₀ ⟨hy₀_U₀, hy₀.1.1⟩ hPL₀ hHalf₀
      let x_star : R3 := φ₀_inv y₀
      have hx_star_cube : x_star ∈ closedCube3 1 := fun i => le_of_lt (hx_star_open i)
      have hx_star_2 : x_star 2 = 0 := by
        rcases lt_or_eq_of_le hx_star_2_ge with hpos | heq
        · exfalso
          exact hy₀_frW.2 (hPos_sub_intW ⟨x_star, ⟨hx_star_open, hpos⟩, hφ₀_xstar⟩)
        · exact heq.symm
      obtain ⟨ε_k, hε_k, hBall_notK⟩ := Metric.isOpen_iff.mp hClosed_Kann.isOpen_compl y₀ hy₀_K
      obtain ⟨δ_c, hδ_c, hCont_δc⟩ :=
        Metric.continuousOn_iff.mp hPL₀.1.1 x_star hx_star_cube ε_k hε_k
      let margin : ℝ := min (1 - |x_star 0|) (min (1 - |x_star 1|) (1 - |x_star 2|))
      have hmargin_pos : 0 < margin :=
        lt_min (by linarith [hx_star_open 0])
          (lt_min (by linarith [hx_star_open 1]) (by linarith [hx_star_open 2]))
      let η : ℝ := min (margin / 2) (δ_c / 4)
      have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
      have hη_le_m : η ≤ margin / 2 := min_le_left _ _
      have hη_le_d : η ≤ δ_c / 4 := min_le_right _ _
      let A_sc : R3 →ᵃ[ℝ] R3 :=
        (η • (LinearMap.id : R3 →ₗ[ℝ] R3)).toAffineMap + AffineMap.const ℝ R3 x_star
      have hAsc_eval : ∀ x : R3, A_sc x = η • x + x_star := fun _ => rfl
      have hPA_Asc : IsPiecewiseAffineMapOn (closedCube3 1) A_sc :=
        ⟨A_sc.continuous_of_finiteDimensional.continuousOn, [pullbackCubePlanes 1], hPart_cube1,
          fun _ _ => ⟨A_sc, Set.eqOn_refl _ _⟩⟩
      have hAsc_in_open : ∀ x ∈ closedCube3 1, A_sc x ∈ openCube3 1 := by
        intro x hx i
        change |η * x i + x_star i| < 1
        have hxi : |x i| ≤ 1 := hx i
        have htri : |η * x i + x_star i| ≤ η * |x i| + |x_star i| := by
          calc |η * x i + x_star i| ≤ |η * x i| + |x_star i| := abs_add_le _ _
            _ = η * |x i| + |x_star i| := by rw [abs_mul, abs_of_pos hη_pos]
        have hm_i : margin ≤ 1 - |x_star i| := by
          fin_cases i
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (min_le_left _ _)
          · exact le_trans (min_le_right _ _) (min_le_right _ _)
        nlinarith
      have hMaps_Asc : Set.MapsTo A_sc (closedCube3 1) (closedCube3 1) :=
        fun x hx i => le_of_lt (hAsc_in_open x hx i)
      have hAvoid_K : ∀ x ∈ closedCube3 1, φ₀ (A_sc x) ∉ K_ann := by
        intro x hx
        apply hBall_notK
        rw [← hφ₀_xstar]
        apply hCont_δc (A_sc x) (hMaps_Asc hx)
        rw [dist_eq_norm, hAsc_eval, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
        have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
        have hsq0 : (x 0) ^ 2 ≤ 1 := by nlinarith [abs_le.mp h0]
        have hsq1 : (x 1) ^ 2 ≤ 1 := by nlinarith [abs_le.mp h1]
        have hsq2 : (x 2) ^ 2 ≤ 1 := by nlinarith [abs_le.mp h2]
        have hns := hNormSq3 x
        have hnorm_x : ‖x‖ ≤ 2 := by nlinarith [norm_nonneg x]
        nlinarith
      let φ : R3 → R3 := fun x => φ₀ (A_sc x)
      let U : Set R3 := φ '' closedCube3 1
      have hPA_φ : IsPiecewiseAffineMapOn (closedCube3 1) φ :=
        hTK.1 (closedCube3 1) (closedCube3 1) A_sc φ₀ hPA_Asc hMaps_Asc hPL₀.1
      have hInj_φ : Set.InjOn φ (closedCube3 1) := by
        intro x₁ hx₁ x₂ hx₂ heq
        dsimp only [φ] at heq
        have hA_eq : A_sc x₁ = A_sc x₂ := by
          calc A_sc x₁ = φ₀_inv (φ₀ (A_sc x₁)) := (hPL₀.2.2.2.2.1 _ (hMaps_Asc hx₁)).symm
            _ = φ₀_inv (φ₀ (A_sc x₂)) := by rw [heq]
            _ = A_sc x₂ := hPL₀.2.2.2.2.1 _ (hMaps_Asc hx₂)
        rw [hAsc_eval, hAsc_eval] at hA_eq
        exact smul_right_injective R3 (ne_of_gt hη_pos) (add_right_cancel hA_eq)
      obtain ⟨hOpen_φint, φ_inv, hPL_φ⟩ := hSubPart.1 (closedCube3 1) φ hComp_cube1 hPA_φ hInj_φ
      have hφ0 : φ 0 = y₀ := by
        dsimp only [φ]; rw [hAsc_eval, smul_zero, zero_add]; exact hφ₀_xstar
      have h0_int : (0 : R3) ∈ interior (closedCube3 1) := by
        rw [hInt_cube1]; intro i; simp
      have hy₀_intU : y₀ ∈ interior U := by
        rw [← hφ0]
        exact interior_maximal (Set.image_mono interior_subset) hOpen_φint
          (Set.mem_image_of_mem _ h0_int)
      refine ⟨U, φ, φ_inv, hy₀_intU, hPL_φ, ?_⟩
      ext y; constructor
      · rintro ⟨⟨x, hx_c, rfl⟩, hy_tube⟩
        have hz_UM : φ₀ (A_sc x) ∈ U₀ ∩ (V_out \ O_sub) :=
          ⟨hPL₀.2.2.1 (hMaps_Asc hx_c), hy_tube.1⟩
        rw [hHalf₀] at hz_UM
        rcases hz_UM with ⟨w, ⟨hw_c, hw2⟩, hw_eq⟩
        have hw_Asc : w = A_sc x := by
          calc w = φ₀_inv (φ₀ w) := (hPL₀.2.2.2.2.1 w hw_c).symm
            _ = φ₀_inv (φ₀ (A_sc x)) := by rw [hw_eq]
            _ = A_sc x := hPL₀.2.2.2.2.1 _ (hMaps_Asc hx_c)
        have hAsc2 : 0 ≤ (A_sc x) 2 := hw_Asc ▸ hw2
        have hAsc2_val : (A_sc x) 2 = η * x 2 := by
          change η * x 2 + x_star 2 = η * x 2; rw [hx_star_2, add_zero]
        rw [hAsc2_val] at hAsc2
        exact Set.mem_image_of_mem _ ⟨hx_c, by nlinarith⟩
      · rintro ⟨x, ⟨hx_c, hx2⟩, rfl⟩
        have hAsc2_ge : 0 ≤ (A_sc x) 2 := by
          change 0 ≤ η * x 2 + x_star 2; rw [hx_star_2]; nlinarith
        have hz_UM : φ₀ (A_sc x) ∈ U₀ ∩ (V_out \ O_sub) := by
          rw [hHalf₀]; exact Set.mem_image_of_mem _ ⟨hMaps_Asc hx_c, hAsc2_ge⟩
        refine ⟨Set.mem_image_of_mem _ hx_c, hz_UM.2, ?_⟩
        intro hy_cut
        exact hAvoid_K x hx_c (Set.image_mono (fun _ h => h.1) hy_cut)
  have hRegClosed : W_tube ⊆ closure (interior W_tube) := by
    intro y hy
    by_cases hint : y ∈ interior W_tube
    · exact subset_closure hint
    · obtain ⟨U, φ, φ_inv, hy_intU, hPL_φ, hHalf_φ⟩ := hMan_tube y ⟨hy, hint⟩
      obtain ⟨hx_open, hφ_x, hx2_ge, hPos_sub⟩ :=
        hChart_int_coord hy_intU ⟨interior_subset hy_intU, hy⟩ hPL_φ hHalf_φ
      let x_star : R3 := φ_inv y
      have hx_cube : x_star ∈ closedCube3 1 := fun i => le_of_lt (hx_open i)
      rw [mem_closure_iff]
      intro O hOpen_O hy_O
      obtain ⟨ε, hε, hBall_O⟩ := Metric.isOpen_iff.mp hOpen_O y hy_O
      obtain ⟨δ, hδ, hCont_δ⟩ :=
        Metric.continuousOn_iff.mp hPL_φ.1.1 x_star hx_cube ε hε
      let step : ℝ := min (δ / 2) ((1 - |x_star 2|) / 2)
      have hstep_pos : 0 < step := lt_min (by linarith) (by linarith [hx_open 2])
      have hstep_le1 : step ≤ δ / 2 := min_le_left _ _
      have hstep_le2 : step ≤ (1 - |x_star 2|) / 2 := min_le_right _ _
      let x_t : R3 := BraidClosure.mkR3 (x_star 0) (x_star 1) (x_star 2 + step)
      have hxt_open : x_t ∈ openCube3 1 := by
        intro i; fin_cases i <;> dsimp [x_t, BraidClosure.mkR3]
        · exact hx_open 0
        · exact hx_open 1
        · rw [abs_lt]; rcases abs_lt.mp (hx_open 2) with ⟨hlo, hhi⟩
          have habs := le_abs_self (x_star 2)
          exact ⟨by linarith, by linarith⟩
      have hxt_cube : x_t ∈ closedCube3 1 := fun i => le_of_lt (hxt_open i)
      have hdist_xt : dist x_t x_star < δ := by
        rw [dist_eq_norm]
        have hns : ‖x_t - x_star‖ ^ 2 = step ^ 2 := by
          rw [hNormSq3]
          change (x_t 0 - x_star 0) ^ 2 + (x_t 1 - x_star 1) ^ 2 + (x_t 2 - x_star 2) ^ 2 = step ^ 2
          dsimp [x_t, BraidClosure.mkR3]; ring
        nlinarith [norm_nonneg (x_t - x_star)]
      have hInO : φ x_t ∈ O := by
        apply hBall_O; rw [← hφ_x]; exact hCont_δ x_t hxt_cube hdist_xt
      have hInInt : φ x_t ∈ interior W_tube :=
        hPos_sub ⟨x_t, ⟨hxt_open, by dsimp [x_t, BraidClosure.mkR3]; linarith⟩, rfl⟩
      exact ⟨φ x_t, hInO, hInInt⟩
  let K₀ : Set R3 := wfe_annEastBand (3 / 16) (5 / 8) (-(1 / 4)) (1 / 4)
  have hK₀_props := hModel.1 (3 / 16) (5 / 8) (-(1 / 4)) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hComp_K₀ : IsCompact K₀ := hK₀_props.2.2.1
  have hInt_K₀_eq := hK₀_props.2.2.2.1
  obtain ⟨cells_K₀, hPart_K₀⟩ := hK₀_props.2.2.2.2.2
  have hSub_K₀_ext : K₀ ⊆ X_wide_ext :=
    fun _ hu => ⟨by linarith [hu.1], by linarith [hu.2.1], hu.2.2.1,
      by linarith [hu.2.2.2.1], by linarith [hu.2.2.2.2]⟩
  have hW_eq_K₀ : (V_out \ O_sub) \ (G_ann '' interior K₀) = W_tube := by
    ext y; simp only [W_tube, Set.mem_diff]
    constructor
    · rintro ⟨hyW, hnot⟩
      refine ⟨hyW, ?_⟩
      rintro ⟨u, ⟨hu_ann, hu_lt⟩, rfl⟩
      apply hnot
      refine Set.mem_image_of_mem _ ?_
      rw [hInt_K₀_eq, Set.mem_setOf_eq]
      have hu0 : 5 / 4 ≤ u 0 := (hDec_ann u hu_ann).1
      rcases abs_lt.mp hu_lt with ⟨h1a, h1b⟩
      exact ⟨by linarith [hu_ann.1.1], by linarith [hu_ann.1.2], by linarith, h1a, h1b⟩
    · rintro ⟨hyW, hnot⟩
      refine ⟨hyW, ?_⟩
      rintro ⟨u, hu_intK₀, rfl⟩
      apply hnot
      have hu_ext : u ∈ X_wide_ext := hSub_K₀_ext (interior_subset hu_intK₀)
      have hu_wide : u ∈ shellPieceAnnWide := (hStrata_ext u hu_ext).mp hyW
      rw [hInt_K₀_eq, Set.mem_setOf_eq] at hu_intK₀
      have h1_lt : |u 1| < 1 / 4 := abs_lt.mpr ⟨hu_intK₀.2.2.2.1, hu_intK₀.2.2.2.2⟩
      exact Set.mem_image_of_mem _ ⟨⟨hu_wide.1, hu_wide.2.1, le_of_lt h1_lt⟩, h1_lt⟩
  have hRegClosed_K₀ :
      (V_out \ O_sub) \ (G_ann '' interior K₀) ⊆
        closure (interior ((V_out \ O_sub) \ (G_ann '' interior K₀))) := by
    rwa [hW_eq_K₀]
  obtain ⟨hComp_tube0, cells_tube, hPart_tube0⟩ :=
    hSubPart.2.2.2 (V_out \ O_sub) X_wide_ext K₀ cells_W cells_K₀ G_ann
      (hComp_V.diff hOpen_Osub) hPart_W hComp_ext hPA_ext hInj_ext
      hComp_K₀ hSub_K₀_ext hPart_K₀ hRegClosed_K₀
  have hComp_tube : IsCompact W_tube := hW_eq_K₀ ▸ hComp_tube0
  have hPart_tube : IsPolyCellPartition W_tube cells_tube := hW_eq_K₀ ▸ hPart_tube0
  exact ⟨G_ann, cells_tube, hPA_ann, hOri_wide, hInj_wide, hImg_wide,
    hProp_out, hProp_in, hCol_out, hCol_in,
    hComp_tube, hPart_tube, hMan_tube, hInt_tube, hFr_tube⟩


theorem annulus_bicollar_wide_flare_and_postcut_tube (V_out O_in N_in O_sub : Set R3)
    (cells_W : List PolyCell3)
    (b_out b_in : R3 → R3)
    (σ_ori : ℝ)
    (β_out β_in Φ_col f_ann : R3 → R3)
    (c : ℝ)
    (K domTris : List AnnTri3)
    (hComp_V : IsCompact V_out)
    (hOpen_Oin : IsOpen O_in)
    (hSub_Oin : O_in ⊆ V_out)
    (hInt_V : interior V_out = O_in)
    (hOpen_Osub : IsOpen O_sub)
    (hSub_Osub : O_sub ⊆ N_in)
    (hInt_N : interior N_in = O_sub)
    (hSub_Nin : N_in ⊆ O_in)
    (hInt_W : interior (V_out \ O_sub) = O_in \ N_in)
    (hFr_W : (V_out \ O_sub) \ interior (V_out \ O_sub) = (V_out \ O_in) ∪ (N_in \ O_sub))
    (hSub_mid : annSubShell V_out O_sub Φ_col ⊆ O_in \ N_in)
    (hPart_W : IsPolyCellPartition (V_out \ O_sub) cells_W)
    (hPA_out : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (3 / 4)) b_out)
    (hInj_out : Set.InjOn b_out (plTorusShell (1 / 2) (3 / 4)))
    (hBdry_out : V_out \ O_in = b_out '' plTorusBdry (1 / 2))
    (hDisj_out : Disjoint V_out (b_out '' (plTorusShell (1 / 2) (3 / 4) \ plTorusBdry (1 / 2))))
    (hPA_in : IsPiecewiseAffineMapOn (plSolidTorus (1 / 4)) b_in)
    (hInj_in : Set.InjOn b_in (plSolidTorus (1 / 4)))
    (hImg_in : b_in '' plSolidTorus (1 / 4) = N_in)
    (hBdry_in : N_in \ O_sub = b_in '' plTorusBdry (1 / 4))
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (hMan_W : IsPLManifoldWithBdry3 (V_out \ O_sub))
    (hOri_βout : HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out)
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hEq_βout : ∀ u ∈ plTorusBdry (1 / 2), β_out u = b_out u)
    (hProp_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2))
    (hAvoid_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∉ N_in)
    (hOri_βin : HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in)
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hEq_βin : ∀ v ∈ plTorusBdry (1 / 4), β_in v = b_in v)
    (hProp_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ N_in \ O_sub ↔ v ∈ plTorusBdry (1 / 4))
    (hInOin_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ O_in)
    (hDisj_β : Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)))
    (hPA_Φcol : IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col)
    (hMaps_Φcol : Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hMid_Φcol : ∀ y ∈ V_out \ O_sub,
      y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
      y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
      Φ_col y ∈ plTorusShell (5 / 16) (7 / 16))
    (hSurf : IsCollarAlignedSurf (annSubShell V_out O_sub Φ_col) β_out β_in Φ_col c K)
    (hPA_f : IsPAOnTriSurf domTris annModelMid f_ann)
    (hInj_f : Set.InjOn f_ann annModelMid)
    (hImg_f : f_ann '' annModelMid = annSurfCarrier K)
    (hOut_f : ∀ u ∈ annModelMid, 57 / 128 ≤ plTorusDist u →
      f_ann u = β_out (BraidClosure.mkR3 (u 0) c (u 2)))
    (hIn_f : ∀ v ∈ annModelMid, plTorusDist v ≤ 39 / 128 →
      f_ann v = β_in (BraidClosure.mkR3 (v 0) c (v 2))) :
    ∃ (G_ann : R3 → R3) (cells_tube : List PolyCell3),
      let W_tube : Set R3 :=
        (V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})
      IsPiecewiseAffineMapOn shellPieceAnn G_ann ∧
      HasOrientedPAOn σ_ori shellPieceAnnWide G_ann ∧
      Set.InjOn G_ann shellPieceAnnWide ∧
      G_ann '' shellPieceAnnWide ⊆ V_out \ O_sub ∧
      (∀ u ∈ shellPieceAnnWide, G_ann u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2)) ∧
      (∀ u ∈ shellPieceAnnWide, G_ann u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4)) ∧
      (∀ u ∈ shellPieceAnnWide, 15 / 32 ≤ plTorusDist u → G_ann u = β_out u) ∧
      (∀ v ∈ shellPieceAnnWide, plTorusDist v ≤ 9 / 32 → G_ann v = β_in v) ∧
      IsCompact W_tube ∧
      IsPolyCellPartition W_tube cells_tube ∧
      IsPLManifoldWithBdry3 W_tube ∧
      interior W_tube = (O_in \ N_in) \ (G_ann '' shellPieceAnn) ∧
      W_tube \ interior W_tube =
        ((b_out '' (shellPieceTube ∩ plTorusBdry (1 / 2))) ∪
          (b_in '' (shellPieceTube ∩ plTorusBdry (1 / 4)))) ∪
        (G_ann '' (shellPieceAnn ∩ shellPieceTube)) :=
by
  have hTK : PAOrientedToolkitProp := pa_oriented_open_map_and_chamber_toolkit
  have hCharts : HasAlignedSurfCubeCharts σ_ori domTris f_ann :=
    interior_tri_surf_link_cube_charts hTK σ_ori domTris f_ann hσ_ori hPA_f hInj_f
  obtain ⟨α₀, G_mid, hα₀_pos, hα₀_le, hOri_Gmid, hInj_Gmid, hImg_Gmid,
      hEndOut_Gmid, hEndIn_Gmid, hInt_Gmid⟩ :=
    connelly_annulus_bicollar_on_subshell hTK V_out O_in N_in O_sub σ_ori
      β_out β_in Φ_col f_ann c K domTris
      hComp_V hOpen_Oin hSub_Oin hOpen_Osub hSub_Osub hSub_Nin hInt_W hSub_mid
      hσ_ori hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
      hDisj_β hPA_Φcol hMaps_Φcol hInv_βout hInv_βin hMid_Φcol
      hSurf hPA_f hInj_f hImg_f hOut_f hIn_f hCharts
  exact wide_flare_extension_and_postcut_tube_manifold hTK
    V_out O_in N_in O_sub cells_W b_out b_in σ_ori c α₀ β_out β_in Φ_col G_mid
    hComp_V hOpen_Oin hSub_Oin hInt_V hOpen_Osub hSub_Osub hInt_N hSub_Nin
    hInt_W hFr_W hSub_mid hPart_W
    hPA_out hInj_out hBdry_out hDisj_out
    hPA_in hInj_in hImg_in hBdry_in
    hσ_ori hMan_W
    hOri_βout hInj_βout hMaps_βout hEq_βout hProp_βout hAvoid_βout
    hOri_βin hInj_βin hMaps_βin hEq_βin hProp_βin hInOin_βin
    hDisj_β hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
    hSurf.1 hα₀_pos hα₀_le hOri_Gmid hInj_Gmid hImg_Gmid
    hEndOut_Gmid hEndIn_Gmid hInt_Gmid


theorem waldhausen_meridional_annulus_slab_cut (hLoop : StallingsLoopDiskProp)
    (V_out O_in N_in O_sub : Set R3)
    (cells_W : List PolyCell3)
    (b_out b_in : R3 → R3)
    (σ_ori : ℝ)
    (β_out β_in Φ_col : R3 → R3)
    (hComp_V : IsCompact V_out)
    (hOpen_Oin : IsOpen O_in)
    (hSub_Oin : O_in ⊆ V_out)
    (hInt_V : interior V_out = O_in)
    (hOpen_Osub : IsOpen O_sub)
    (hSub_Osub : O_sub ⊆ N_in)
    (hInt_N : interior N_in = O_sub)
    (hSub_Nin : N_in ⊆ O_in)
    (hInt_W : interior (V_out \ O_sub) = O_in \ N_in)
    (hFr_W : (V_out \ O_sub) \ interior (V_out \ O_sub) = (V_out \ O_in) ∪ (N_in \ O_sub))
    (hPart_W : IsPolyCellPartition (V_out \ O_sub) cells_W)
    (hNoBallSep : ∀ B : Set R3, ContractibleSpace B → B ⊆ V_out → ¬ (N_in ⊆ B))
    (hPreconn_W : IsPreconnected (V_out \ O_sub))
    (hPA_out : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (3 / 4)) b_out)
    (hInj_out : Set.InjOn b_out (plTorusShell (1 / 2) (3 / 4)))
    (hBdry_out : V_out \ O_in = b_out '' plTorusBdry (1 / 2))
    (hDisj_out : Disjoint V_out (b_out '' (plTorusShell (1 / 2) (3 / 4) \ plTorusBdry (1 / 2))))
    (hPA_in : IsPiecewiseAffineMapOn (plSolidTorus (1 / 4)) b_in)
    (hInj_in : Set.InjOn b_in (plSolidTorus (1 / 4)))
    (hImg_in : b_in '' plSolidTorus (1 / 4) = N_in)
    (hBdry_in : N_in \ O_sub = b_in '' plTorusBdry (1 / 4))
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (hMan_W : IsPLManifoldWithBdry3 (V_out \ O_sub))
    (hOri_βout : HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out)
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hEq_βout : ∀ u ∈ plTorusBdry (1 / 2), β_out u = b_out u)
    (hProp_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2))
    (hAvoid_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∉ N_in)
    (hOri_βin : HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in)
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hEq_βin : ∀ v ∈ plTorusBdry (1 / 4), β_in v = b_in v)
    (hProp_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ N_in \ O_sub ↔ v ∈ plTorusBdry (1 / 4))
    (hInOin_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ O_in)
    (hDisj_β : Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)))
    (hPA_Φcol : IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col)
    (hMaps_Φcol : Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hMid_Φcol : ∀ y ∈ V_out \ O_sub,
      y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
      y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
      Φ_col y ∈ plTorusShell (5 / 16) (7 / 16))
    (hLoopReflect_col : ∀ γ : ℝ → R3,
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (V_out \ O_sub) →
      IsNullhomotopicLoopIn (plTorusShell (1 / 4) (1 / 2)) (Φ_col ∘ γ) →
      IsNullhomotopicLoopIn (V_out \ O_sub) γ) :
    ∃ (G_ann : R3 → R3) (cells_tube : List PolyCell3),
      let W_tube : Set R3 :=
        (V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})
      IsPiecewiseAffineMapOn shellPieceAnn G_ann ∧
      HasOrientedPAOn σ_ori shellPieceAnnWide G_ann ∧
      Set.InjOn G_ann shellPieceAnnWide ∧
      G_ann '' shellPieceAnnWide ⊆ V_out \ O_sub ∧
      (∀ u ∈ shellPieceAnnWide, G_ann u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2)) ∧
      (∀ u ∈ shellPieceAnnWide, G_ann u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4)) ∧
      (∀ u ∈ shellPieceAnnWide, 15 / 32 ≤ plTorusDist u → G_ann u = β_out u) ∧
      (∀ v ∈ shellPieceAnnWide, plTorusDist v ≤ 9 / 32 → G_ann v = β_in v) ∧
      IsCompact W_tube ∧
      IsPolyCellPartition W_tube cells_tube ∧
      IsPLManifoldWithBdry3 W_tube ∧
      interior W_tube = (O_in \ N_in) \ (G_ann '' shellPieceAnn) ∧
      W_tube \ interior W_tube =
        ((b_out '' (shellPieceTube ∩ plTorusBdry (1 / 2))) ∪
          (b_in '' (shellPieceTube ∩ plTorusBdry (1 / 4)))) ∪
        (G_ann '' (shellPieceAnn ∩ shellPieceTube)) :=
by
  classical
  let W : Set R3 := V_out \ O_sub
  let W_mid : Set R3 := annSubShell V_out O_sub Φ_col

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)

  
  have hStrict_out : ∀ y ∈ W, 7 / 16 < plTorusDist (Φ_col y) →
      Φ_col y ∈ plTorusShell (7 / 16) (1 / 2) ∧ β_out (Φ_col y) = y := by
    intro y hy hgt
    have hy_not_in :
        y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} := by
      rintro ⟨v, ⟨hv_sh, hv_lt⟩, rfl⟩
      rw [hInv_βin v hv_sh] at hgt
      linarith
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
      rintro ⟨u, ⟨hu_sh, hu_gt⟩, rfl⟩
      rw [hInv_βout u hu_sh] at hlt
      linarith
    have hy_in_in :
        y ∈ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} := by
      by_contra hnot
      have hmid := (hMid_Φcol y hy hy_not_out hnot).1
      linarith
    rcases hy_in_in with ⟨v, ⟨hv_sh, _⟩, rfl⟩
    rw [hInv_βin v hv_sh]
    exact ⟨hv_sh, rfl⟩

  
  have hSub_mid : W_mid ⊆ O_in \ N_in := by
    rintro y ⟨hyW, h19, h29⟩
    by_contra hnot
    have hy_fr : y ∈ W \ interior W := ⟨hyW, fun hint => hnot (hInt_W ▸ hint)⟩
    rw [hFr_W] at hy_fr
    rcases hy_fr with hy_out | hy_in
    · rw [hBdry_out] at hy_out
      rcases hy_out with ⟨u, hu, rfl⟩
      have hu_eq : plTorusDist u = 1 / 2 := hu
      have hu_sh : u ∈ plTorusShell (7 / 16) (1 / 2) := ⟨by linarith, le_of_eq hu_eq⟩
      rw [← hEq_βout u hu, hInv_βout u hu_sh, hu_eq] at h29
      linarith
    · rw [hBdry_in] at hy_in
      rcases hy_in with ⟨v, hv, rfl⟩
      have hv_eq : plTorusDist v = 1 / 4 := hv
      have hv_sh : v ∈ plTorusShell (1 / 4) (5 / 16) := ⟨le_of_eq hv_eq.symm, by linarith⟩
      rw [← hEq_βin v hv, hInv_βin v hv_sh, hv_eq] at h19
      linarith

  
  let radialClamp : ℝ → R3 → R3 := fun r_tgt u =>
    let r_safe : ℝ := max (plTorusDist u) (1 / 4)
    let M_safe : ℝ := max (max (|u 0|) (|u 1|)) (3 / 2)
    let lam : ℝ := r_tgt / r_safe
    let c_sc : ℝ := (2 + lam * (M_safe - 2)) / M_safe
    BraidClosure.mkR3 (c_sc * u 0) (c_sc * u 1) (lam * u 2)

  have hCont_clamp : ∀ r_tgt : ℝ, Continuous (radialClamp r_tgt) := by
    intro r_tgt
    have hCont_r : Continuous (fun u : R3 => max (plTorusDist u) (1 / 4)) :=
      hCont_dist.max continuous_const
    have hCont_M : Continuous (fun u : R3 => max (max (|u 0|) (|u 1|)) (3 / 2)) :=
      ((hCont_coord 0).abs.max (hCont_coord 1).abs).max continuous_const
    have hNe_r : ∀ u : R3, max (plTorusDist u) (1 / 4) ≠ 0 :=
      fun u => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    have hNe_M : ∀ u : R3, max (max (|u 0|) (|u 1|)) (3 / 2) ≠ 0 :=
      fun u => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    have hCont_lam : Continuous (fun u : R3 => r_tgt / max (plTorusDist u) (1 / 4)) :=
      continuous_const.div hCont_r hNe_r
    have hCont_c : Continuous (fun u : R3 =>
        (2 + (r_tgt / max (plTorusDist u) (1 / 4)) *
          (max (max (|u 0|) (|u 1|)) (3 / 2) - 2)) /
          max (max (|u 0|) (|u 1|)) (3 / 2)) :=
      (continuous_const.add (hCont_lam.mul (hCont_M.sub continuous_const))).div hCont_M hNe_M
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [radialClamp, BraidClosure.mkR3]
    · exact hCont_c.mul (hCont_coord 0)
    · exact hCont_c.mul (hCont_coord 1)
    · exact hCont_lam.mul (hCont_coord 2)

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

  let W_out_cap : Set R3 := {y : R3 | y ∈ W ∧ 29 / 64 ≤ plTorusDist (Φ_col y)}
  let W_in_cap : Set R3 := {y : R3 | y ∈ W ∧ plTorusDist (Φ_col y) ≤ 19 / 64}
  let ret_Wmid : R3 → R3 := fun y =>
    if 29 / 64 < plTorusDist (Φ_col y) then β_out (radialClamp (29 / 64) (Φ_col y))
    else if plTorusDist (Φ_col y) < 19 / 64 then β_in (radialClamp (19 / 64) (Φ_col y))
    else y

  have hComp_W : IsCompact W := hComp_V.diff hOpen_Osub
  have hClosed_W : IsClosed W := hComp_W.isClosed
  have hCont_rΦ : ContinuousOn (fun y : R3 => plTorusDist (Φ_col y)) W :=
    hCont_dist.comp_continuousOn hPA_Φcol.1
  have hClosed_mid : IsClosed W_mid := by
    have hEq : W_mid = W ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Icc (19 / 64 : ℝ) (29 / 64) :=
      rfl
    rw [hEq]
    exact hCont_rΦ.preimage_isClosed_of_isClosed hClosed_W isClosed_Icc
  have hClosed_out_cap : IsClosed W_out_cap := by
    have hEq : W_out_cap = W ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Ici (29 / 64 : ℝ) :=
      rfl
    rw [hEq]
    exact hCont_rΦ.preimage_isClosed_of_isClosed hClosed_W isClosed_Ici
  have hClosed_in_cap : IsClosed W_in_cap := by
    have hEq : W_in_cap = W ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Iic (19 / 64 : ℝ) :=
      rfl
    rw [hEq]
    exact hCont_rΦ.preimage_isClosed_of_isClosed hClosed_W isClosed_Iic

  have hW_union : W = (W_mid ∪ W_out_cap) ∪ W_in_cap := by
    ext y
    constructor
    · intro hy
      rcases le_total (29 / 64) (plTorusDist (Φ_col y)) with h29 | h29
      · exact Or.inl (Or.inr ⟨hy, h29⟩)
      · rcases le_total (plTorusDist (Φ_col y)) (19 / 64) with h19 | h19
        · exact Or.inr ⟨hy, h19⟩
        · exact Or.inl (Or.inl ⟨hy, h19, h29⟩)
    · rintro ((hmid | hout) | hin)
      · exact hmid.1
      · exact hout.1
      · exact hin.1

  have hEqOn_ret_mid : Set.EqOn ret_Wmid (fun y => y) W_mid := by
    rintro y ⟨_, h19, h29⟩
    have hn1 : ¬ (29 / 64 < plTorusDist (Φ_col y)) := not_lt.mpr h29
    have hn2 : ¬ (plTorusDist (Φ_col y) < 19 / 64) := not_lt.mpr h19
    dsimp only [ret_Wmid]
    simp only [hn1, hn2, ↓reduceIte]

  have hEqOn_ret_out : Set.EqOn ret_Wmid
      (fun y => β_out (radialClamp (29 / 64) (Φ_col y))) W_out_cap := by
    rintro y ⟨hyW, h29⟩
    rcases lt_or_eq_of_le h29 with hgt | heq
    · dsimp only [ret_Wmid]
      simp only [hgt, ↓reduceIte]
    · have hn1 : ¬ (29 / 64 < plTorusDist (Φ_col y)) := by linarith
      have hn2 : ¬ (plTorusDist (Φ_col y) < 19 / 64) := by linarith
      dsimp only [ret_Wmid]
      simp only [hn1, hn2, ↓reduceIte]
      have hclamp_id := (hClamp_props (29 / 64) ⟨by norm_num, by norm_num⟩
        (Φ_col y) (hMaps_Φcol hyW)).2 heq.symm
      have hβ_id := (hStrict_out y hyW (by linarith)).2
      rw [hclamp_id, hβ_id]

  have hEqOn_ret_in : Set.EqOn ret_Wmid
      (fun y => β_in (radialClamp (19 / 64) (Φ_col y))) W_in_cap := by
    rintro y ⟨hyW, h19⟩
    rcases lt_or_eq_of_le h19 with hlt | heq
    · have hn1 : ¬ (29 / 64 < plTorusDist (Φ_col y)) := by linarith
      dsimp only [ret_Wmid]
      simp only [hn1, hlt, ↓reduceIte]
    · have hn1 : ¬ (29 / 64 < plTorusDist (Φ_col y)) := by linarith
      have hn2 : ¬ (plTorusDist (Φ_col y) < 19 / 64) := by linarith
      dsimp only [ret_Wmid]
      simp only [hn1, hn2, ↓reduceIte]
      have hclamp_id := (hClamp_props (19 / 64) ⟨by norm_num, by norm_num⟩
        (Φ_col y) (hMaps_Φcol hyW)).2 heq
      have hβ_id := (hStrict_in y hyW (by linarith)).2
      rw [hclamp_id, hβ_id]

  have hMaps_clamp_out : Set.MapsTo (fun y => radialClamp (29 / 64) (Φ_col y))
      W (plTorusShell (7 / 16) (1 / 2)) := by
    intro y hyW
    have hd := (hClamp_props (29 / 64) ⟨by norm_num, by norm_num⟩ (Φ_col y) (hMaps_Φcol hyW)).1
    exact ⟨by linarith, by linarith⟩

  have hMaps_clamp_in : Set.MapsTo (fun y => radialClamp (19 / 64) (Φ_col y))
      W (plTorusShell (1 / 4) (5 / 16)) := by
    intro y hyW
    have hd := (hClamp_props (19 / 64) ⟨by norm_num, by norm_num⟩ (Φ_col y) (hMaps_Φcol hyW)).1
    exact ⟨by linarith, by linarith⟩

  have hCont_ret : ContinuousOn ret_Wmid W := by
    have hCont_mid : ContinuousOn ret_Wmid W_mid :=
      continuousOn_id.congr hEqOn_ret_mid
    have hCont_out : ContinuousOn ret_Wmid W_out_cap := by
      refine (hOri_βout.1.comp
        (((hCont_clamp (29 / 64)).comp_continuousOn hPA_Φcol.1).mono
          (fun _ hy => hy.1))
        (hMaps_clamp_out.mono_left (fun _ hy => hy.1))).congr hEqOn_ret_out
    have hCont_in : ContinuousOn ret_Wmid W_in_cap := by
      refine (hOri_βin.1.comp
        (((hCont_clamp (19 / 64)).comp_continuousOn hPA_Φcol.1).mono
          (fun _ hy => hy.1))
        (hMaps_clamp_in.mono_left (fun _ hy => hy.1))).congr hEqOn_ret_in
    rw [hW_union]
    exact (hCont_mid.union_of_isClosed hCont_out hClosed_mid hClosed_out_cap).union_of_isClosed
      hCont_in (hClosed_mid.union hClosed_out_cap) hClosed_in_cap

  have hMaps_ret : Set.MapsTo ret_Wmid W W_mid := by
    intro y hyW
    rw [hW_union] at hyW
    rcases hyW with (hmid | hout) | hin
    · rw [hEqOn_ret_mid hmid]
      exact hmid
    · rw [hEqOn_ret_out hout]
      have hu_sh := hMaps_clamp_out hout.1
      have hd := (hClamp_props (29 / 64) ⟨by norm_num, by norm_num⟩
        (Φ_col y) (hMaps_Φcol hout.1)).1
      refine ⟨hMaps_βout hu_sh,
        by rw [hInv_βout _ hu_sh, hd]; norm_num,
        by rw [hInv_βout _ hu_sh, hd]⟩
    · rw [hEqOn_ret_in hin]
      have hv_sh := hMaps_clamp_in hin.1
      have hd := (hClamp_props (19 / 64) ⟨by norm_num, by norm_num⟩
        (Φ_col y) (hMaps_Φcol hin.1)).1
      refine ⟨hMaps_βin hv_sh,
        by rw [hInv_βin _ hv_sh, hd],
        by rw [hInv_βin _ hv_sh, hd]; norm_num⟩

  have hRet_null : ∀ γ₀ : ℝ → R3,
      Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) W_mid →
      IsNullhomotopicLoopIn W γ₀ →
      IsNullhomotopicLoopIn W_mid γ₀ := by
    rintro γ₀ hMaps_γ₀ ⟨H, hCont_H, hMaps_H, hEnd_H, hPer_H⟩
    refine ⟨fun p => ret_Wmid (H p), ?_, ?_, ?_, ?_⟩
    · exact hCont_ret.comp hCont_H (fun p hp => hMaps_H p.1 hp.1 p.2 hp.2)
    · intro s hs t ht
      exact hMaps_ret (hMaps_H s hs t ht)
    · intro t ht
      dsimp only
      have h0 : H (0, t) = γ₀ t := (hEnd_H t ht).1
      have h1 : H (1, t) = γ₀ 0 := (hEnd_H t ht).2
      have ht_mid : γ₀ t ∈ W_mid := hMaps_γ₀ ht
      have h0_mid : γ₀ 0 ∈ W_mid := hMaps_γ₀ ⟨le_rfl, zero_le_one⟩
      exact ⟨by rw [h0, hEqOn_ret_mid ht_mid], by rw [h1, hEqOn_ret_mid h0_mid]⟩
    · intro s hs
      dsimp only
      rw [hPer_H s hs]

  
  obtain ⟨c, K₀, hSurf₀⟩ :=
    transverse_meridional_pullback_surface V_out O_in N_in O_sub cells_W σ_ori β_out β_in Φ_col
      hComp_V hOpen_Oin hSub_Oin hInt_V hOpen_Osub hSub_Osub hInt_N hSub_Nin
      hInt_W hSub_mid hPart_W hPreconn_W hσ_ori
      hOri_βout hInj_βout hMaps_βout hProp_βout hAvoid_βout
      hOri_βin hInj_βin hMaps_βin hProp_βin hInOin_βin
      hDisj_β hPA_Φcol hMaps_Φcol hInv_βout hInv_βin hMid_Φcol

  have hCompress : ∀ n : ℕ, ∀ K : List AnnTri3,
      (annNegTwoChi K).toNat = n →
      IsCollarAlignedSurf W_mid β_out β_in Φ_col c K →
      ∃ (K_end domTris : List AnnTri3) (f_ann : R3 → R3),
        IsCollarAlignedSurf W_mid β_out β_in Φ_col c K_end ∧
        IsPAOnTriSurf domTris annModelMid f_ann ∧
        Set.InjOn f_ann annModelMid ∧
        f_ann '' annModelMid = annSurfCarrier K_end ∧
        (∀ u ∈ annModelMid, 57 / 128 ≤ plTorusDist u →
          f_ann u = β_out (BraidClosure.mkR3 (u 0) c (u 2))) ∧
        (∀ v ∈ annModelMid, plTorusDist v ≤ 39 / 128 →
          f_ann v = β_in (BraidClosure.mkR3 (v 0) c (v 2))) := by
    intro n
    refine WellFoundedLT.induction
      (motive := fun n : ℕ => ∀ K : List AnnTri3,
        (annNegTwoChi K).toNat = n →
        IsCollarAlignedSurf W_mid β_out β_in Φ_col c K →
        ∃ (K_end domTris : List AnnTri3) (f_ann : R3 → R3),
          IsCollarAlignedSurf W_mid β_out β_in Φ_col c K_end ∧
          IsPAOnTriSurf domTris annModelMid f_ann ∧
          Set.InjOn f_ann annModelMid ∧
          f_ann '' annModelMid = annSurfCarrier K_end ∧
          (∀ u ∈ annModelMid, 57 / 128 ≤ plTorusDist u →
            f_ann u = β_out (BraidClosure.mkR3 (u 0) c (u 2))) ∧
          (∀ v ∈ annModelMid, plTorusDist v ≤ 39 / 128 →
            f_ann v = β_in (BraidClosure.mkR3 (v 0) c (v 2))))
      n ?_
    intro m ih K hm hSurf
    obtain ⟨hNonneg_K, hSplit⟩ :=
      oriented_surface_rank_nullity_and_annulus_param V_out O_in N_in O_sub σ_ori β_out β_in Φ_col
        c K hComp_V hOpen_Osub hSub_Osub hSub_Nin hSub_Oin hSub_mid hσ_ori
        hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
        hDisj_β hPA_Φcol hMaps_Φcol hInv_βout hInv_βin hMid_Φcol hSurf
    rcases hSplit with ⟨_, domTris, f_ann, hPA_f, hInj_f, hImg_f, hOut_f, hIn_f⟩ |
        ⟨hGe4_K, γ₀, hCont_γ₀, hLoop_γ₀, hMaps_γ₀, hEss_γ₀, hNull_shell⟩
    · exact ⟨K, domTris, f_ann, hSurf, hPA_f, hInj_f, hImg_f, hOut_f, hIn_f⟩
    · have hMaps_γ₀_mid : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) W_mid :=
        fun t ht => hSurf.2.2.2.2.1 (hMaps_γ₀ ht).1
      have hMaps_γ₀_W : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) W :=
        fun t ht => (hMaps_γ₀_mid ht).1
      have hNull_W : IsNullhomotopicLoopIn W γ₀ :=
        hLoopReflect_col γ₀ hCont_γ₀ hLoop_γ₀ hMaps_γ₀_W hNull_shell
      have hNull_mid : IsNullhomotopicLoopIn W_mid γ₀ :=
        hRet_null γ₀ hMaps_γ₀_mid hNull_W
      obtain ⟨K', hSurf', hDec⟩ :=
        single_step_collar_aligned_surface_compression hLoop V_out O_in N_in O_sub cells_W σ_ori
          β_out β_in Φ_col c K γ₀
          hComp_V hOpen_Oin hSub_Oin hInt_V hOpen_Osub hSub_Osub hInt_N hSub_Nin
          hInt_W hSub_mid hPart_W hσ_ori
          hOri_βout hInj_βout hMaps_βout hProp_βout hAvoid_βout
          hOri_βin hInj_βin hMaps_βin hProp_βin hInOin_βin
          hDisj_β hPA_Φcol hMaps_Φcol hInv_βout hInv_βin hMid_Φcol
          hSurf hCont_γ₀ hLoop_γ₀ hMaps_γ₀ hEss_γ₀ hNull_mid
      have hNonneg_K' : 0 ≤ annNegTwoChi K' :=
        (oriented_surface_rank_nullity_and_annulus_param V_out O_in N_in O_sub σ_ori β_out β_in
          Φ_col c K' hComp_V hOpen_Osub hSub_Osub hSub_Nin hSub_Oin hSub_mid hσ_ori
          hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
          hDisj_β hPA_Φcol hMaps_Φcol hInv_βout hInv_βin hMid_Φcol hSurf').1
      have hlt_m : (annNegTwoChi K').toNat < m := by omega
      exact ih (annNegTwoChi K').toNat hlt_m K' rfl hSurf'

  obtain ⟨K_end, domTris, f_ann, hSurf_end, hPA_f, hInj_f, hImg_f, hOut_f, hIn_f⟩ :=
    hCompress (annNegTwoChi K₀).toNat K₀ rfl hSurf₀

  exact annulus_bicollar_wide_flare_and_postcut_tube V_out O_in N_in O_sub cells_W b_out b_in
    σ_ori β_out β_in Φ_col f_ann c K_end domTris
    hComp_V hOpen_Oin hSub_Oin hInt_V hOpen_Osub hSub_Osub hInt_N hSub_Nin
    hInt_W hFr_W hSub_mid hPart_W
    hPA_out hInj_out hBdry_out hDisj_out
    hPA_in hInj_in hImg_in hBdry_in
    hσ_ori hMan_W
    hOri_βout hInj_βout hMaps_βout hEq_βout hProp_βout hAvoid_βout
    hOri_βin hInj_βin hMaps_βin hEq_βin hProp_βin hInOin_βin
    hDisj_β hPA_Φcol hMaps_Φcol hInv_βout hInv_βin hMid_Φcol
    hSurf_end hPA_f hInj_f hImg_f hOut_f hIn_f


theorem peel_and_fatbox_set_and_interior_identities : (∀ (r_in r_out : ℝ),
      r_in ∈ Set.Ioo (1 / 4 : ℝ) (9 / 32) →
      r_out ∈ Set.Ioo (15 / 32 : ℝ) (1 / 2) →
      let r_in' : ℝ := (1 / 4 + r_in) / 2
      let r_out' : ℝ := (r_out + 1 / 2) / 2
      let C_col := tubeCollarSet r_in r_out
      let T_core := tubeModelCore r_in' r_out'
      IsCompact C_col ∧
      IsCompact (tubePeelExtDom r_in r_out) ∧
      IsCompact (tubePeelBlock r_in' r_out') ∧
      tubePeelBlock r_in' r_out' ⊆ tubePeelExtDom r_in r_out ∧
      shellPieceTube \ T_core ⊆ C_col ∧
      interior (tubePeelBlock r_in' r_out') ∩ shellPieceTube = shellPieceTube \ T_core ∧
      (∀ u ∈ interior (tubePeelBlock r_in' r_out'),
        u ∉ shellPieceTube →
        1 / 2 < plTorusDist u ∨ plTorusDist u < 1 / 4 ∨
          (u ∈ shellPieceAnn ∧ |u 1| < 1 / 4)) ∧
      Disjoint (interior (tubeCollarOut r_out)) (interior (tubeCollarIn r_in)) ∧
      Disjoint (interior (tubeCollarOut r_out ∪ tubeCollarIn r_in))
        (interior (tubeCollarLatMid r_in r_out)) ∧
      Disjoint (interior C_col) (interior (plTorusShell (1 / 2) (9 / 16))) ∧
      Disjoint (interior (C_col ∪ plTorusShell (1 / 2) (9 / 16)))
        (interior (plTorusShell (3 / 16) (1 / 4))) ∧
      Disjoint
        (interior ((C_col ∪ plTorusShell (1 / 2) (9 / 16)) ∪ plTorusShell (3 / 16) (1 / 4)))
        (interior shellPieceAnn)) ∧
    (let Ω_out : Set R3 := {u : R3 | u ∈ diskCutFatBox ∧ 1 / 2 ≤ u 2}
     let Ω_in : Set R3 := {u : R3 | u ∈ diskCutFatBox ∧ u 2 ≤ 1 / 4}
     let Ω_ann : Set R3 := {u : R3 | u ∈ diskCutFatBox ∧ 1 / 4 ≤ u 2 ∧ u 2 ≤ 1 / 2 ∧
       0 ≤ u 0 ∧ |u 1| ≤ 1 / 4}
     IsCompact diskCutFatBox ∧
     IsCompact diskCutSlab0 ∧
     diskCutSlab0 ⊆ diskCutFatBox ∧
     diskCutFatBox = ((Ω_out ∪ Ω_in) ∪ Ω_ann) ∪ shellPieceDiskWide ∧
     Disjoint (interior Ω_out) (interior Ω_in) ∧
     Disjoint (interior (Ω_out ∪ Ω_in)) (interior Ω_ann) ∧
     Disjoint (interior ((Ω_out ∪ Ω_in) ∪ Ω_ann)) (interior shellPieceDiskWide)) :=
by
  have hCont_coord : ∀ i : Fin 3, Continuous (fun u : R3 => u i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_maxXY : Continuous (fun u : R3 => max (|u 0|) (|u 1|)) :=
    (hCont_coord 0).abs.max (hCont_coord 1).abs
  have hCont_rad : Continuous (fun u : R3 => |max (|u 0|) (|u 1|) - 2|) :=
    (hCont_maxXY.sub continuous_const).abs
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact hCont_rad.max (hCont_coord 2).abs

  have hShift1_ball : ∀ (u : R3) (δ ε : ℝ), |δ| < ε →
      BraidClosure.mkR3 (u 0) (u 1 + δ) (u 2) ∈ Metric.ball u ε := by
    intro u δ ε hδ
    let v : R3 := BraidClosure.mkR3 (u 0) (u 1 + δ) (u 2)
    rw [Metric.mem_ball, dist_eq_norm]
    have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg δ) hδ
    have hnorm_sq : ‖v - u‖ ^ 2 = ∑ i : Fin 3, ‖(v - u).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (v - u)
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0 : ‖(v - u).ofLp 0‖ ^ 2 = 0 := by
      rw [Real.norm_eq_abs]
      have hsub : (v - u).ofLp 0 = 0 := by change u 0 - u 0 = 0; ring
      rw [hsub]; norm_num
    have h1 : ‖(v - u).ofLp 1‖ ^ 2 = |δ| ^ 2 := by
      rw [Real.norm_eq_abs]
      have hsub : (v - u).ofLp 1 = δ := by change (u 1 + δ) - u 1 = δ; ring
      rw [hsub]
    have h2 : ‖(v - u).ofLp 2‖ ^ 2 = 0 := by
      rw [Real.norm_eq_abs]
      have hsub : (v - u).ofLp 2 = 0 := by change u 2 - u 2 = 0; ring
      rw [hsub]; norm_num
    rw [h0, h1, h2] at hnorm_sq
    nlinarith [norm_nonneg (v - u), abs_nonneg δ]

  have hShift2_ball : ∀ (u : R3) (δ ε : ℝ), |δ| < ε →
      BraidClosure.mkR3 (u 0) (u 1) (u 2 + δ) ∈ Metric.ball u ε := by
    intro u δ ε hδ
    let v : R3 := BraidClosure.mkR3 (u 0) (u 1) (u 2 + δ)
    rw [Metric.mem_ball, dist_eq_norm]
    have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg δ) hδ
    have hnorm_sq : ‖v - u‖ ^ 2 = ∑ i : Fin 3, ‖(v - u).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (v - u)
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0 : ‖(v - u).ofLp 0‖ ^ 2 = 0 := by
      rw [Real.norm_eq_abs]
      have hsub : (v - u).ofLp 0 = 0 := by change u 0 - u 0 = 0; ring
      rw [hsub]; norm_num
    have h1 : ‖(v - u).ofLp 1‖ ^ 2 = 0 := by
      rw [Real.norm_eq_abs]
      have hsub : (v - u).ofLp 1 = 0 := by change u 1 - u 1 = 0; ring
      rw [hsub]; norm_num
    have h2 : ‖(v - u).ofLp 2‖ ^ 2 = |δ| ^ 2 := by
      rw [Real.norm_eq_abs]
      have hsub : (v - u).ofLp 2 = δ := by change (u 2 + δ) - u 2 = δ; ring
      rw [hsub]
    rw [h0, h1, h2] at hnorm_sq
    nlinarith [norm_nonneg (v - u), abs_nonneg δ]

  have hDist_bounds : ∀ {u : R3}, plTorusDist u ≤ 9 / 16 →
      23 / 16 ≤ max (|u 0|) (|u 1|) ∧ max (|u 0|) (|u 1|) ≤ 41 / 16 ∧
      |u 0| ≤ 41 / 16 ∧ |u 1| ≤ 41 / 16 ∧ |u 2| ≤ 9 / 16 := by
    intro u hu
    have h1 : |max (|u 0|) (|u 1|) - 2| ≤ 9 / 16 := le_trans (le_max_left _ _) hu
    have h2 : |u 2| ≤ 9 / 16 := le_trans (le_max_right _ _) hu
    have hm_lo : 23 / 16 ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp h1).1]
    have hm_hi : max (|u 0|) (|u 1|) ≤ 41 / 16 := by linarith [(abs_le.mp h1).2]
    exact ⟨hm_lo, hm_hi, le_trans (le_max_left _ _) hm_hi,
      le_trans (le_max_right _ _) hm_hi, h2⟩

  have hEast_dom : ∀ (u : R3), plTorusDist u ≤ 9 / 16 → |u 1| < 23 / 16 →
      23 / 16 ≤ |u 0| ∧ max (|u 0|) (|u 1|) = |u 0| := by
    intro u hu h1_lt
    have hm_lo : 23 / 16 ≤ max (|u 0|) (|u 1|) := (hDist_bounds hu).1
    rcases le_max_iff.mp hm_lo with h0_ge | h1_ge
    · exact ⟨h0_ge, max_eq_left (by linarith)⟩
    · linarith

  have hCompactOfDistLe : ∀ {S : Set R3}, IsClosed S →
      (∀ u ∈ S, plTorusDist u ≤ 9 / 16) → IsCompact S := by
    intro S hCl hBd
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 5) hCl ?_
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨_, _, h0, h1, h2⟩ := hDist_bounds (hBd u hu)
    have hsq0 : |u 0| ^ 2 ≤ (41 / 16 : ℝ) ^ 2 := by nlinarith [abs_nonneg (u 0)]
    have hsq1 : |u 1| ^ 2 ≤ (41 / 16 : ℝ) ^ 2 := by nlinarith [abs_nonneg (u 1)]
    have hsq2 : |u 2| ^ 2 ≤ (9 / 16 : ℝ) ^ 2 := by nlinarith [abs_nonneg (u 2)]
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg u]

  have hClosed_shell : ∀ r₁ r₂ : ℝ, IsClosed (plTorusShell r₁ r₂) :=
    fun _ _ =>
      (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)
  have hClosed_ann : IsClosed shellPieceAnn :=
    (hClosed_shell (1 / 4) (1 / 2)).inter
      ((isClosed_le continuous_const (hCont_coord 0)).inter
        (isClosed_le (hCont_coord 1).abs continuous_const))
  have hClosed_annWide : IsClosed shellPieceAnnWide :=
    (hClosed_shell (1 / 4) (1 / 2)).inter
      ((isClosed_le continuous_const (hCont_coord 0)).inter
        (isClosed_le (hCont_coord 1).abs continuous_const))
  have hClosed_tube : IsClosed shellPieceTube :=
    (hClosed_shell (1 / 4) (1 / 2)).inter
      ((isClosed_le (hCont_coord 0) continuous_const).union
        (isClosed_le continuous_const (hCont_coord 1).abs))

  let radialScale : R3 → ℝ → R3 := fun u lam =>
    let M : ℝ := max (|u 0|) (|u 1|)
    let c : ℝ := (2 + lam * (M - 2)) / M
    BraidClosure.mkR3 (c * u 0) (c * u 1) (lam * u 2)

  have hRadialProps : ∀ u : R3, plTorusDist u ≤ 9 / 16 →
      radialScale u 1 = u ∧
      Continuous (fun lam : ℝ => radialScale u lam) ∧
      (∀ lam ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
        plTorusDist (radialScale u lam) = lam * plTorusDist u) := by
    intro u hu
    let M : ℝ := max (|u 0|) (|u 1|)
    have h1 : |M - 2| ≤ 9 / 16 := le_trans (le_max_left _ _) hu
    have hM_lo : 23 / 16 ≤ M := by linarith [(abs_le.mp h1).1]
    have hM_pos : 0 < M := by linarith
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    refine ⟨?_, ?_, ?_⟩
    · ext i
      have hc1 : (2 + (1 : ℝ) * (M - 2)) / M = 1 := by
        rw [show 2 + (1 : ℝ) * (M - 2) = M by ring, div_self hM_ne]
      fin_cases i
      · change ((2 + (1 : ℝ) * (M - 2)) / M) * u 0 = u 0; rw [hc1, one_mul]
      · change ((2 + (1 : ℝ) * (M - 2)) / M) * u 1 = u 1; rw [hc1, one_mul]
      · change (1 : ℝ) * u 2 = u 2; rw [one_mul]
    · refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [radialScale, BraidClosure.mkR3]
      · exact (((continuous_const.add (continuous_id.mul continuous_const)).div_const M).mul
          continuous_const)
      · exact (((continuous_const.add (continuous_id.mul continuous_const)).div_const M).mul
          continuous_const)
      · exact continuous_id.mul continuous_const
    · intro lam hlam
      rcases hlam with ⟨hlam_lo, hlam_hi⟩
      have hlam_nonneg : 0 ≤ lam := by linarith
      have hM2_lo : -(9 / 16 : ℝ) ≤ M - 2 := by linarith [(abs_le.mp h1).1]
      have hnum_pos : 0 < 2 + lam * (M - 2) := by nlinarith
      have hc_pos : 0 < (2 + lam * (M - 2)) / M := div_pos hnum_pos hM_pos
      have hc_nonneg : 0 ≤ (2 + lam * (M - 2)) / M := le_of_lt hc_pos
      let c : ℝ := (2 + lam * (M - 2)) / M
      have hr0 : (radialScale u lam) 0 = c * u 0 := rfl
      have hr1 : (radialScale u lam) 1 = c * u 1 := rfl
      have hr2 : (radialScale u lam) 2 = lam * u 2 := rfl
      have hmax_c : max (|c * u 0|) (|c * u 1|) = 2 + lam * (M - 2) := by
        rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ hc_nonneg]
        dsimp only [c, M]
        exact div_mul_cancel₀ _ hM_ne
      dsimp only [plTorusDist]
      rw [hr0, hr1, hr2, hmax_c]
      rw [show 2 + lam * (M - 2) - 2 = lam * (M - 2) by ring,
        abs_mul, abs_mul, abs_of_nonneg hlam_nonneg,
        ← mul_max_of_nonneg _ _ hlam_nonneg]

  have hDistGtOfInt : ∀ {S : Set R3} {a : ℝ}, 0 < a →
      (∀ v ∈ S, a ≤ plTorusDist v) →
      ∀ {u : R3}, u ∈ interior S → plTorusDist u ≤ 9 / 16 → a < plTorusDist u := by
    intro S a ha hSub u hu hd_hi
    have hd_ge : a ≤ plTorusDist u := hSub u (interior_subset hu)
    rcases lt_or_eq_of_le hd_ge with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨hRad1, hRadCont, hRadIcc⟩ := hRadialProps u hd_hi
      have hNhds : (fun lam : ℝ => radialScale u lam) ⁻¹' (interior S) ∈ nhds (1 : ℝ) :=
        hRadCont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hRad1.symm ▸ hu))
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
      let δ : ℝ := min (ε / 2) (1 / 4)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ_le1 : δ ≤ ε / 2 := min_le_left _ _
      have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
      have hInBall : (1 : ℝ) - δ ∈ Metric.ball (1 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, show (1 : ℝ) - δ - 1 = -δ by ring,
          abs_neg, abs_of_pos hδ_pos]
        linarith
      have hMemS : radialScale u (1 - δ) ∈ S := interior_subset (hBall hInBall)
      have h1δ_Icc : (1 : ℝ) - δ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := ⟨by linarith, by linarith⟩
      have hd_new : plTorusDist (radialScale u (1 - δ)) = (1 - δ) * plTorusDist u :=
        hRadIcc (1 - δ) h1δ_Icc
      have hge_new : a ≤ plTorusDist (radialScale u (1 - δ)) := hSub _ hMemS
      rw [hd_new, ← heq] at hge_new
      nlinarith

  have hDistLtOfInt : ∀ {S : Set R3} {b : ℝ}, 0 < b → b ≤ 9 / 16 →
      (∀ v ∈ S, plTorusDist v ≤ b) →
      ∀ {u : R3}, u ∈ interior S → plTorusDist u < b := by
    intro S b hb_pos hb_hi hSub u hu
    have hd_le : plTorusDist u ≤ b := hSub u (interior_subset hu)
    have hd_hi : plTorusDist u ≤ 9 / 16 := le_trans hd_le hb_hi
    rcases lt_or_eq_of_le hd_le with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨hRad1, hRadCont, hRadIcc⟩ := hRadialProps u hd_hi
      have hNhds : (fun lam : ℝ => radialScale u lam) ⁻¹' (interior S) ∈ nhds (1 : ℝ) :=
        hRadCont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hRad1.symm ▸ hu))
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
      let δ : ℝ := min (ε / 2) (1 / 4)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ_le1 : δ ≤ ε / 2 := min_le_left _ _
      have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
      have hInBall : (1 : ℝ) + δ ∈ Metric.ball (1 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, show (1 : ℝ) + δ - 1 = δ by ring,
          abs_of_pos hδ_pos]
        linarith
      have hMemS : radialScale u (1 + δ) ∈ S := interior_subset (hBall hInBall)
      have h1δ_Icc : (1 : ℝ) + δ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := ⟨by linarith, by linarith⟩
      have hd_new : plTorusDist (radialScale u (1 + δ)) = (1 + δ) * plTorusDist u :=
        hRadIcc (1 + δ) h1δ_Icc
      have hle_new : plTorusDist (radialScale u (1 + δ)) ≤ b := hSub _ hMemS
      rw [hd_new, heq] at hle_new
      nlinarith

  refine ⟨?_, ?_⟩
  · 
    intro r_in r_out hr_in hr_out r_in' r_out' C_col T_core
    have hr_in_lo : 1 / 4 < r_in := hr_in.1
    have hr_in_hi : r_in < 9 / 32 := hr_in.2
    have hr_out_lo : 15 / 32 < r_out := hr_out.1
    have hr_out_hi : r_out < 1 / 2 := hr_out.2
    have hr_in'_lo : 1 / 4 < r_in' := by dsimp [r_in']; linarith
    have hr_in'_hi : r_in' < r_in := by dsimp [r_in']; linarith
    have hr_out'_lo : r_out < r_out' := by dsimp [r_out']; linarith
    have hr_out'_hi : r_out' < 1 / 2 := by dsimp [r_out']; linarith

    have hCcol_tube : ∀ u ∈ C_col, u ∈ shellPieceTube := by
      rintro u ((hu | hu) | hu)
      · exact hu.1
      · exact hu.1
      · exact hu.2.1

    have hClosed_colOut : IsClosed (tubeCollarOut r_out) :=
      hClosed_tube.inter (isClosed_le continuous_const hCont_dist)
    have hClosed_colIn : IsClosed (tubeCollarIn r_in) :=
      hClosed_tube.inter (isClosed_le hCont_dist continuous_const)
    have hClosed_colLat : IsClosed (tubeCollarLatMid r_in r_out) :=
      hClosed_annWide.inter (hClosed_tube.inter
        ((isClosed_le continuous_const hCont_dist).inter
          (isClosed_le hCont_dist continuous_const)))
    have hClosed_Ccol : IsClosed C_col :=
      (hClosed_colOut.union hClosed_colIn).union hClosed_colLat

    have hComp_Ccol : IsCompact C_col :=
      hCompactOfDistLe hClosed_Ccol (fun u hu => by linarith [(hCcol_tube u hu).1.2])

    have hClosed_extDom : IsClosed (tubePeelExtDom r_in r_out) :=
      ((hClosed_Ccol.union (hClosed_shell (1 / 2) (9 / 16))).union
        (hClosed_shell (3 / 16) (1 / 4))).union hClosed_ann
    have hComp_extDom : IsCompact (tubePeelExtDom r_in r_out) := by
      refine hCompactOfDistLe hClosed_extDom ?_
      rintro u (((hu | hu) | hu) | hu)
      · linarith [(hCcol_tube u hu).1.2]
      · exact hu.2
      · linarith [hu.2]
      · linarith [hu.1.2]

    have hClosed_peel : IsClosed (tubePeelBlock r_in' r_out') :=
      (hClosed_shell (3 / 16) (9 / 16)).inter
        ((isClosed_le hCont_dist continuous_const).union
          ((isClosed_le continuous_const hCont_dist).union
            ((isClosed_le continuous_const (hCont_coord 0)).inter
              (isClosed_le (hCont_coord 1).abs continuous_const))))
    have hComp_peel : IsCompact (tubePeelBlock r_in' r_out') :=
      hCompactOfDistLe hClosed_peel (fun _ hu => hu.1.2)

    have hSub_peel_ext : tubePeelBlock r_in' r_out' ⊆ tubePeelExtDom r_in r_out := by
      intro u hu
      rcases le_or_gt (plTorusDist u) (1 / 4) with hd_le14 | hd_gt14
      · exact Or.inl (Or.inr ⟨hu.1.1, hd_le14⟩)
      · rcases le_or_gt (1 / 2) (plTorusDist u) with hd_ge12 | hd_lt12
        · exact Or.inl (Or.inl (Or.inr ⟨hd_ge12, hu.1.2⟩))
        · have hu_sh : u ∈ plTorusShell (1 / 4) (1 / 2) := ⟨le_of_lt hd_gt14, le_of_lt hd_lt12⟩
          by_cases hAnn : 0 ≤ u 0 ∧ |u 1| ≤ 1 / 4
          · exact Or.inr ⟨hu_sh, hAnn.1, hAnn.2⟩
          · have hu_tube : u ∈ shellPieceTube := by
              refine ⟨hu_sh, ?_⟩
              rcases le_or_gt (u 0) 0 with h0 | h0
              · exact Or.inl h0
              · rcases le_or_gt (1 / 4) (|u 1|) with h1 | h1
                · exact Or.inr h1
                · exact absurd ⟨le_of_lt h0, le_of_lt h1⟩ hAnn
            rcases le_or_gt r_out (plTorusDist u) with hd_out | hd_lt_out
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hu_tube, hd_out⟩))))
            · rcases le_or_gt (plTorusDist u) r_in with hd_in | hd_gt_in
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hu_tube, hd_in⟩))))
              · rcases hu.2 with hd_in' | hd_out' | hEast
                · linarith
                · linarith
                · have hu_annW : u ∈ shellPieceAnnWide :=
                    ⟨hu_sh, hEast.1, by linarith [hEast.2]⟩
                  exact Or.inl (Or.inl (Or.inl (Or.inr
                    ⟨hu_annW, hu_tube, le_of_lt hd_gt_in, le_of_lt hd_lt_out⟩)))

    have hSub_diff_col : shellPieceTube \ T_core ⊆ C_col := by
      rintro u ⟨hu_tube, hnot_core⟩
      rcases le_or_gt r_out (plTorusDist u) with hd_out | hd_lt_out
      · exact Or.inl (Or.inl ⟨hu_tube, hd_out⟩)
      · rcases le_or_gt (plTorusDist u) r_in with hd_in | hd_gt_in
        · exact Or.inl (Or.inr ⟨hu_tube, hd_in⟩)
        · have hnot_west : ¬ (u 0 ≤ 0 ∨ 9 / 32 ≤ |u 1|) := fun hw =>
            hnot_core ⟨by linarith, by linarith, hw⟩
          have hu0_pos : 0 < u 0 := by
            rcases le_or_gt (u 0) 0 with h0 | h0
            · exact absurd (Or.inl h0) hnot_west
            · exact h0
          have hu1_lt : |u 1| < 9 / 32 := by
            rcases le_or_gt (9 / 32) (|u 1|) with h1 | h1
            · exact absurd (Or.inr h1) hnot_west
            · exact h1
          have hu_annW : u ∈ shellPieceAnnWide :=
            ⟨hu_tube.1, le_of_lt hu0_pos, by linarith⟩
          exact Or.inr ⟨hu_annW, hu_tube, le_of_lt hd_gt_in, le_of_lt hd_lt_out⟩

    let U_peel : Set R3 :=
      {u : R3 | 3 / 16 < plTorusDist u ∧ plTorusDist u < 9 / 16 ∧ u ∉ T_core}
    have hClosed_Tcore : IsClosed T_core :=
      (isClosed_le continuous_const hCont_dist).inter
        ((isClosed_le hCont_dist continuous_const).inter
          ((isClosed_le (hCont_coord 0) continuous_const).union
            (isClosed_le continuous_const (hCont_coord 1).abs)))
    have hOpen_Upeel : IsOpen U_peel :=
      (isOpen_lt continuous_const hCont_dist).inter
        ((isOpen_lt hCont_dist continuous_const).inter hClosed_Tcore.isOpen_compl)
    have hSub_Upeel : U_peel ⊆ tubePeelBlock r_in' r_out' := by
      rintro u ⟨hd_lo, hd_hi, hnot_core⟩
      refine ⟨⟨le_of_lt hd_lo, le_of_lt hd_hi⟩, ?_⟩
      rcases le_or_gt (plTorusDist u) r_in' with h1 | h1
      · exact Or.inl h1
      · rcases le_or_gt r_out' (plTorusDist u) with h2 | h2
        · exact Or.inr (Or.inl h2)
        · right; right
          have hnot_west : ¬ (u 0 ≤ 0 ∨ 9 / 32 ≤ |u 1|) := fun hw =>
            hnot_core ⟨le_of_lt h1, le_of_lt h2, hw⟩
          refine ⟨?_, ?_⟩
          · rcases le_or_gt (u 0) 0 with h0 | h0
            · exact absurd (Or.inl h0) hnot_west
            · exact le_of_lt h0
          · rcases le_or_gt (9 / 32) (|u 1|) with hy | hy
            · exact absurd (Or.inr hy) hnot_west
            · exact le_of_lt hy

    have hInt_peel : interior (tubePeelBlock r_in' r_out') = U_peel := by
      refine Set.Subset.antisymm ?_ (interior_maximal hSub_Upeel hOpen_Upeel)
      intro u hu
      have hu_mem : u ∈ tubePeelBlock r_in' r_out' := interior_subset hu
      have hd_gt : 3 / 16 < plTorusDist u :=
        hDistGtOfInt (by norm_num) (fun _ hv => hv.1.1) hu hu_mem.1.2
      have hd_lt : plTorusDist u < 9 / 16 :=
        hDistLtOfInt (by norm_num) le_rfl (fun _ hv => hv.1.2) hu
      refine ⟨hd_gt, hd_lt, ?_⟩
      intro hu_core
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
      have hStep1 : ∃ v : R3, v ∈ Metric.ball u (ε / 2) ∧
          r_in' ≤ plTorusDist v ∧ plTorusDist v ≤ r_out' ∧
          (v 0 < 0 ∨ 9 / 32 < |v 1|) := by
        by_cases hStrict : u 0 < 0 ∨ 9 / 32 < |u 1|
        · exact ⟨u, Metric.mem_ball_self (by linarith), hu_core.1, hu_core.2.1, hStrict⟩
        · have hu0_nonneg : 0 ≤ u 0 := by
            rcases lt_or_ge (u 0) 0 with h0 | h0
            · exact absurd (Or.inl h0) hStrict
            · exact h0
          have hu1_le : |u 1| ≤ 9 / 32 := by
            rcases lt_or_ge (9 / 32) (|u 1|) with h1 | h1
            · exact absurd (Or.inr h1) hStrict
            · exact h1
          obtain ⟨hu0_abs_ge, hmax_u⟩ := hEast_dom u hu_mem.1.2 (by linarith)
          have hu0_ge : 23 / 16 ≤ u 0 := by rwa [abs_of_nonneg hu0_nonneg] at hu0_abs_ge
          have hu1_ge : 9 / 32 ≤ |u 1| := by
            rcases hu_core.2.2 with h0_le | h1_ge
            · linarith
            · exact h1_ge
          have hu1_eq : |u 1| = 9 / 32 := le_antisymm hu1_le hu1_ge
          let δ₁ : ℝ := min (ε / 4) (1 / 16)
          have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (by norm_num)
          have hδ₁_le1 : δ₁ ≤ ε / 4 := min_le_left _ _
          have hδ₁_le2 : δ₁ ≤ 1 / 16 := min_le_right _ _
          let σ₁ : ℝ := if 0 ≤ u 1 then δ₁ else -δ₁
          let v : R3 := BraidClosure.mkR3 (u 0) (u 1 + σ₁) (u 2)
          have hσ₁_abs : |σ₁| < ε / 2 := by
            dsimp [σ₁]
            split_ifs <;> simp only [abs_neg, abs_of_pos hδ₁_pos] <;> linarith
          have hv_ball : v ∈ Metric.ball u (ε / 2) := hShift1_ball u σ₁ (ε / 2) hσ₁_abs
          have hv1_abs : |v 1| = 9 / 32 + δ₁ := by
            change |u 1 + σ₁| = 9 / 32 + δ₁
            dsimp [σ₁]
            split_ifs with h1_nonneg
            · have hu1_val : u 1 = 9 / 32 := by linarith [abs_of_nonneg h1_nonneg]
              rw [hu1_val, abs_of_pos (by linarith)]
            · have hu1_val : u 1 = -(9 / 32) := by
                linarith [abs_of_neg (not_le.mp h1_nonneg)]
              rw [hu1_val, show -(9 / 32 : ℝ) + -δ₁ = -(9 / 32 + δ₁) by ring,
                abs_neg, abs_of_pos (by linarith)]
          have hmax_v : max (|v 0|) (|v 1|) = |u 0| := by
            change max (|u 0|) (|v 1|) = |u 0|
            exact max_eq_left (by rw [abs_of_nonneg hu0_nonneg, hv1_abs]; linarith)
          have hdist_v : plTorusDist v = plTorusDist u := by
            dsimp only [plTorusDist]
            have hv2 : v 2 = u 2 := rfl
            rw [hmax_v, hmax_u, hv2]
          refine ⟨v, hv_ball, ?_, ?_, Or.inr ?_⟩
          · rw [hdist_v]; exact hu_core.1
          · rw [hdist_v]; exact hu_core.2.1
          · rw [hv1_abs]; linarith
      obtain ⟨v, hv_ball, hdv_lo, hdv_hi, hv_strict⟩ := hStep1
      let r_mid : ℝ := (r_in' + r_out') / 2
      have hrmid_lo : r_in' < r_mid := by dsimp [r_mid]; linarith
      have hrmid_hi : r_mid < r_out' := by dsimp [r_mid]; linarith
      let dv : ℝ := plTorusDist v
      have hdv_pos : 0 < dv := by dsimp [dv]; linarith
      have hdv_ne : dv ≠ 0 := ne_of_gt hdv_pos
      obtain ⟨hRad1_v, hRadCont_v, hRadIcc_v⟩ := hRadialProps v (by linarith)
      let O_strict : Set R3 :=
        Metric.ball v (ε / 2) ∩ {w : R3 | w 0 < 0 ∨ 9 / 32 < |w 1|}
      have hOpen_O : IsOpen O_strict :=
        Metric.isOpen_ball.inter
          ((isOpen_lt (hCont_coord 0) continuous_const).union
            (isOpen_lt continuous_const (hCont_coord 1).abs))
      have hv_O : v ∈ O_strict := ⟨Metric.mem_ball_self (by linarith), hv_strict⟩
      let g : ℝ → R3 := fun t => radialScale v ((1 - t) + t * (r_mid / dv))
      have hg0 : g 0 = v := by
        dsimp [g]
        rw [show (1 - (0 : ℝ)) + 0 * (r_mid / dv) = 1 by ring]
        exact hRad1_v
      have hCont_g : Continuous g :=
        hRadCont_v.comp
          ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const))
      have hNhds_g : g ⁻¹' O_strict ∈ nhds (0 : ℝ) :=
        hCont_g.continuousAt.preimage_mem_nhds (hOpen_O.mem_nhds (hg0.symm ▸ hv_O))
      obtain ⟨η, hη, hBall_η⟩ := Metric.mem_nhds_iff.mp hNhds_g
      let t₀ : ℝ := min (η / 2) (1 / 4)
      have ht₀_pos : 0 < t₀ := lt_min (by linarith) (by norm_num)
      have ht₀_le1 : t₀ ≤ η / 2 := min_le_left _ _
      have ht₀_le2 : t₀ ≤ 1 / 4 := min_le_right _ _
      have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) η := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
        linarith
      have hw_O : g t₀ ∈ O_strict := hBall_η ht₀_ball
      let w : R3 := g t₀
      have hw_ball_u : w ∈ Metric.ball u ε := by
        rw [Metric.mem_ball]
        have h1 : dist w v < ε / 2 := Metric.mem_ball.mp hw_O.1
        have h2 : dist v u < ε / 2 := Metric.mem_ball.mp hv_ball
        linarith [dist_triangle w v u]
      have hw_peel : w ∈ tubePeelBlock r_in' r_out' := interior_subset (hBall hw_ball_u)
      let lam₀ : ℝ := (1 - t₀) + t₀ * (r_mid / dv)
      have hlam_dv : lam₀ * dv = (1 - t₀) * dv + t₀ * r_mid := by
        dsimp [lam₀]
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ hdv_ne]
      have hdv_gt14 : 1 / 4 < dv := by dsimp [dv]; linarith
      have hdv_lt12 : dv < 1 / 2 := by dsimp [dv]; linarith
      have hlam_Icc : lam₀ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := ⟨by nlinarith, by nlinarith⟩
      have hdw_eq : plTorusDist w = (1 - t₀) * dv + t₀ * r_mid := by
        change plTorusDist (radialScale v lam₀) = (1 - t₀) * dv + t₀ * r_mid
        rw [hRadIcc_v lam₀ hlam_Icc]
        exact hlam_dv
      have hdw_gt : r_in' < plTorusDist w := by
        rw [hdw_eq]; dsimp [dv] at hdv_lo ⊢; nlinarith
      have hdw_lt : plTorusDist w < r_out' := by
        rw [hdw_eq]; dsimp [dv] at hdv_hi ⊢; nlinarith
      rcases hw_peel.2 with hw1 | hw2 | hw3
      · linarith
      · linarith
      · rcases hw_O.2 with hw0_neg | hw1_gt
        · linarith [hw3.1]
        · linarith [hw3.2]

    have hConjA6 :
        interior (tubePeelBlock r_in' r_out') ∩ shellPieceTube = shellPieceTube \ T_core := by
      rw [hInt_peel]
      ext u
      constructor
      · rintro ⟨⟨_, _, hnot_core⟩, hu_tube⟩
        exact ⟨hu_tube, hnot_core⟩
      · rintro ⟨hu_tube, hnot_core⟩
        exact ⟨⟨by linarith [hu_tube.1.1], by linarith [hu_tube.1.2], hnot_core⟩, hu_tube⟩

    have hConjA7 : ∀ u ∈ interior (tubePeelBlock r_in' r_out'),
        u ∉ shellPieceTube →
        1 / 2 < plTorusDist u ∨ plTorusDist u < 1 / 4 ∨
          (u ∈ shellPieceAnn ∧ |u 1| < 1 / 4) := by
      intro u _ hnot_tube
      rcases lt_or_ge (1 / 2) (plTorusDist u) with hd_gt | hd_le
      · exact Or.inl hd_gt
      · rcases lt_or_ge (plTorusDist u) (1 / 4) with hd_lt | hd_ge
        · exact Or.inr (Or.inl hd_lt)
        · right; right
          have hu_sh : u ∈ plTorusShell (1 / 4) (1 / 2) := ⟨hd_ge, hd_le⟩
          have hnot_west : ¬ (u 0 ≤ 0 ∨ 1 / 4 ≤ |u 1|) := fun hw => hnot_tube ⟨hu_sh, hw⟩
          have hu0_pos : 0 < u 0 := by
            rcases le_or_gt (u 0) 0 with h0 | h0
            · exact absurd (Or.inl h0) hnot_west
            · exact h0
          have hu1_lt : |u 1| < 1 / 4 := by
            rcases le_or_gt (1 / 4) (|u 1|) with h1 | h1
            · exact absurd (Or.inr h1) hnot_west
            · exact h1
          exact ⟨⟨hu_sh, le_of_lt hu0_pos, le_of_lt hu1_lt⟩, hu1_lt⟩

    have hDisjA8 : Disjoint (interior (tubeCollarOut r_out)) (interior (tubeCollarIn r_in)) := by
      refine Disjoint.mono interior_subset interior_subset ?_
      rw [Set.disjoint_left]
      intro u hu_out hu_in
      linarith [hu_out.2, hu_in.2]

    have hDisjA9 : Disjoint (interior (tubeCollarOut r_out ∪ tubeCollarIn r_in))
        (interior (tubeCollarLatMid r_in r_out)) := by
      refine Disjoint.mono_left interior_subset ?_
      rw [Set.disjoint_left]
      intro u hu_oi hu_lat
      have hu_mem : u ∈ tubeCollarLatMid r_in r_out := interior_subset hu_lat
      have hd_gt : r_in < plTorusDist u :=
        hDistGtOfInt (by linarith) (fun _ hv => hv.2.2.1) hu_lat (by linarith [hu_mem.2.1.1.2])
      have hd_lt : plTorusDist u < r_out :=
        hDistLtOfInt (by linarith) (by linarith) (fun _ hv => hv.2.2.2) hu_lat
      rcases hu_oi with hu_out | hu_in
      · linarith [hu_out.2]
      · linarith [hu_in.2]

    have hDisjA10 : Disjoint (interior C_col) (interior (plTorusShell (1 / 2) (9 / 16))) := by
      refine Disjoint.mono_left interior_subset ?_
      rw [Set.disjoint_left]
      intro u hu_col hu_sh
      have hd_le : plTorusDist u ≤ 1 / 2 := (hCcol_tube u hu_col).1.2
      have hd_gt : 1 / 2 < plTorusDist u :=
        hDistGtOfInt (by norm_num) (fun _ hv => hv.1) hu_sh (interior_subset hu_sh).2
      linarith

    have hDisjA11 : Disjoint (interior (C_col ∪ plTorusShell (1 / 2) (9 / 16)))
        (interior (plTorusShell (3 / 16) (1 / 4))) := by
      refine Disjoint.mono_left interior_subset ?_
      rw [Set.disjoint_left]
      intro u hu_lhs hu_sh
      have hd_lt : plTorusDist u < 1 / 4 :=
        hDistLtOfInt (by norm_num) (by norm_num) (fun _ hv => hv.2) hu_sh
      rcases hu_lhs with hu_col | hu_out
      · linarith [(hCcol_tube u hu_col).1.1]
      · linarith [hu_out.1]

    have hDisjA12 : Disjoint
        (interior ((C_col ∪ plTorusShell (1 / 2) (9 / 16)) ∪ plTorusShell (3 / 16) (1 / 4)))
        (interior shellPieceAnn) := by
      refine Disjoint.mono_left interior_subset ?_
      rw [Set.disjoint_left]
      intro u hu_lhs hu_ann
      have hu_mem : u ∈ shellPieceAnn := interior_subset hu_ann
      have hd_gt : 1 / 4 < plTorusDist u :=
        hDistGtOfInt (by norm_num) (fun _ hv => hv.1.1) hu_ann (by linarith [hu_mem.1.2])
      have hd_lt : plTorusDist u < 1 / 2 :=
        hDistLtOfInt (by norm_num) (by norm_num) (fun _ hv => hv.1.2) hu_ann
      obtain ⟨hu0_abs_ge, _⟩ := hEast_dom u (by linarith [hu_mem.1.2]) (by linarith [hu_mem.2.2])
      have hu0_pos : 0 < u 0 := by
        have h := hu0_abs_ge; rw [abs_of_nonneg hu_mem.2.1] at h; linarith
      have hu1_lt : |u 1| < 1 / 4 := by
        rcases lt_or_eq_of_le hu_mem.2.2 with hlt | heq
        · exact hlt
        · exfalso
          obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior u hu_ann
          let σ : ℝ := if 0 ≤ u 1 then ε / 2 else -(ε / 2)
          have hσ_abs : |σ| < ε := by
            dsimp [σ]; split_ifs <;> simp only [abs_neg, abs_of_pos (by linarith : 0 < ε / 2)] <;>
              linarith
          let v : R3 := BraidClosure.mkR3 (u 0) (u 1 + σ) (u 2)
          have hv_ann : v ∈ shellPieceAnn :=
            interior_subset (hBall (hShift1_ball u σ ε hσ_abs))
          have hv1_gt : 1 / 4 < |v 1| := by
            change 1 / 4 < |u 1 + σ|
            dsimp [σ]
            split_ifs with h1_nonneg
            · have hu1_val : u 1 = 1 / 4 := by linarith [abs_of_nonneg h1_nonneg]
              rw [hu1_val, abs_of_pos (by linarith)]; linarith
            · have hu1_val : u 1 = -(1 / 4) := by
                linarith [abs_of_neg (not_le.mp h1_nonneg)]
              rw [hu1_val, show -(1 / 4 : ℝ) + -(ε / 2) = -(1 / 4 + ε / 2) by ring,
                abs_neg, abs_of_pos (by linarith)]; linarith
          linarith [hv_ann.2.2]
      rcases hu_lhs with (hu_col | hu_out) | hu_in
      · rcases (hCcol_tube u hu_col).2 with h0_le | h1_ge <;> linarith
      · linarith [hu_out.1]
      · linarith [hu_in.2]

    exact ⟨hComp_Ccol, hComp_extDom, hComp_peel, hSub_peel_ext, hSub_diff_col,
      hConjA6, hConjA7, hDisjA8, hDisjA9, hDisjA10, hDisjA11, hDisjA12⟩

  · 
    intro Ω_out Ω_in Ω_ann
    have hClosed_fat : IsClosed diskCutFatBox :=
      (isClosed_le hCont_rad continuous_const).inter
        ((isClosed_le continuous_const (hCont_coord 2)).inter
          (isClosed_le (hCont_coord 2) continuous_const))
    have hComp_fat : IsCompact diskCutFatBox := by
      refine hCompactOfDistLe hClosed_fat ?_
      intro u hu
      exact max_le (by linarith [hu.1]) (abs_le.mpr ⟨by linarith [hu.2.1], hu.2.2⟩)

    have hClosed_slab0 : IsClosed diskCutSlab0 :=
      (isClosed_le hCont_rad continuous_const).inter
        ((isClosed_le continuous_const (hCont_coord 2)).inter
          (isClosed_le (hCont_coord 2) continuous_const))
    have hSub_slab0_fat : diskCutSlab0 ⊆ diskCutFatBox :=
      fun _ hu => ⟨by linarith [hu.1], by linarith [hu.2.1], by linarith [hu.2.2]⟩
    have hComp_slab0 : IsCompact diskCutSlab0 :=
      IsCompact.of_isClosed_subset hComp_fat hClosed_slab0 hSub_slab0_fat

    have hWide_z : ∀ u ∈ shellPieceDiskWide, 1 / 4 ≤ u 2 ∧ u 2 ≤ 1 / 2 := by
      intro u hu
      have hd_lo : 1 / 4 ≤ max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) := hu.1.1.1
      have hd_hi : max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) ≤ 1 / 2 := hu.1.1.2
      have hrad : |max (|u 0|) (|u 1|) - 2| ≤ 5 / 32 := hu.2.1
      have hz0 : 0 ≤ u 2 := hu.2.2
      have habs_z : |u 2| = u 2 := abs_of_nonneg hz0
      have hz_lo : 1 / 4 ≤ u 2 := by
        rcases le_max_iff.mp hd_lo with h1 | h2
        · linarith
        · linarith
      have hz_hi : u 2 ≤ 1 / 2 := by
        have := le_trans (le_max_right _ _) hd_hi
        linarith
      exact ⟨hz_lo, hz_hi⟩

    have hEq_fat : diskCutFatBox = ((Ω_out ∪ Ω_in) ∪ Ω_ann) ∪ shellPieceDiskWide := by
      ext u
      constructor
      · intro hu
        rcases le_or_gt (1 / 2) (u 2) with hz_out | hz_lt12
        · exact Or.inl (Or.inl (Or.inl ⟨hu, hz_out⟩))
        · rcases le_or_gt (u 2) (1 / 4) with hz_in | hz_gt14
          · exact Or.inl (Or.inl (Or.inr ⟨hu, hz_in⟩))
          · by_cases hAnn : 0 ≤ u 0 ∧ |u 1| ≤ 1 / 4
            · exact Or.inl (Or.inr ⟨hu, le_of_lt hz_gt14, le_of_lt hz_lt12, hAnn.1, hAnn.2⟩)
            · right
              have hz0 : 0 ≤ u 2 := by linarith
              have habs_z : |u 2| = u 2 := abs_of_nonneg hz0
              have hd_lo : 1 / 4 ≤ plTorusDist u := by
                unfold plTorusDist
                exact le_trans (by linarith : 1 / 4 ≤ |u 2|) (le_max_right _ _)
              have hd_hi : plTorusDist u ≤ 1 / 2 := by
                unfold plTorusDist
                exact max_le (by linarith [hu.1]) (by linarith)
              have hwest : u 0 ≤ 0 ∨ 1 / 4 ≤ |u 1| := by
                rcases le_or_gt (u 0) 0 with h0 | h0
                · exact Or.inl h0
                · rcases le_or_gt (1 / 4) (|u 1|) with h1 | h1
                  · exact Or.inr h1
                  · exact absurd ⟨le_of_lt h0, le_of_lt h1⟩ hAnn
              exact ⟨⟨⟨hd_lo, hd_hi⟩, hwest⟩, hu.1, hz0⟩
      · rintro (((hu | hu) | hu) | hu)
        · exact hu.1
        · exact hu.1
        · exact hu.1
        · obtain ⟨hz_lo, hz_hi⟩ := hWide_z u hu
          exact ⟨hu.2.1, by linarith, by linarith⟩

    have hDisjB5 : Disjoint (interior Ω_out) (interior Ω_in) := by
      refine Disjoint.mono interior_subset interior_subset ?_
      rw [Set.disjoint_left]
      intro u hu_out hu_in
      linarith [hu_out.2, hu_in.2]

    have hDisjB6 : Disjoint (interior (Ω_out ∪ Ω_in)) (interior Ω_ann) := by
      refine Disjoint.mono_left interior_subset ?_
      rw [Set.disjoint_left]
      intro u hu_oi hu_ann
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior u hu_ann
      have hv_lo : BraidClosure.mkR3 (u 0) (u 1) (u 2 + -(ε / 2)) ∈ Ω_ann :=
        interior_subset (hBall (hShift2_ball u (-(ε / 2)) ε
          (by rw [abs_neg, abs_of_pos (by linarith : 0 < ε / 2)]; linarith)))
      have hv_hi : BraidClosure.mkR3 (u 0) (u 1) (u 2 + ε / 2) ∈ Ω_ann :=
        interior_subset (hBall (hShift2_ball u (ε / 2) ε
          (by rw [abs_of_pos (by linarith : 0 < ε / 2)]; linarith)))
      have hz_gt : 1 / 4 < u 2 := by
        have h : 1 / 4 ≤ u 2 + -(ε / 2) := hv_lo.2.1; linarith
      have hz_lt : u 2 < 1 / 2 := by
        have h : u 2 + ε / 2 ≤ 1 / 2 := hv_hi.2.2.1; linarith
      rcases hu_oi with hu_out | hu_in
      · linarith [hu_out.2]
      · linarith [hu_in.2]

    have hDisjB7 : Disjoint (interior ((Ω_out ∪ Ω_in) ∪ Ω_ann))
        (interior shellPieceDiskWide) := by
      refine Disjoint.mono_left interior_subset ?_
      rw [Set.disjoint_left]
      intro u hu_lhs hu_wide
      have hu_mem : u ∈ shellPieceDiskWide := interior_subset hu_wide
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior u hu_wide
      have hv_lo : BraidClosure.mkR3 (u 0) (u 1) (u 2 + -(ε / 2)) ∈ shellPieceDiskWide :=
        interior_subset (hBall (hShift2_ball u (-(ε / 2)) ε
          (by rw [abs_neg, abs_of_pos (by linarith : 0 < ε / 2)]; linarith)))
      have hv_hi : BraidClosure.mkR3 (u 0) (u 1) (u 2 + ε / 2) ∈ shellPieceDiskWide :=
        interior_subset (hBall (hShift2_ball u (ε / 2) ε
          (by rw [abs_of_pos (by linarith : 0 < ε / 2)]; linarith)))
      have hz_gt : 1 / 4 < u 2 := by
        have h : 1 / 4 ≤ u 2 + -(ε / 2) := (hWide_z _ hv_lo).1; linarith
      have hz_lt : u 2 < 1 / 2 := by
        have h : u 2 + ε / 2 ≤ 1 / 2 := (hWide_z _ hv_hi).2; linarith
      have hnot_ann : ¬ (0 ≤ u 0 ∧ |u 1| ≤ 1 / 4) := by
        rintro ⟨hu0_nonneg, hu1_le⟩
        obtain ⟨hu0_abs_ge, _⟩ := hEast_dom u (by linarith [hu_mem.1.1.2]) (by linarith)
        have hu0_pos : 0 < u 0 := by
          have h := hu0_abs_ge; rw [abs_of_nonneg hu0_nonneg] at h; linarith
        have hu1_ge : 1 / 4 ≤ |u 1| := by
          rcases hu_mem.1.2 with h0_le | h1_ge
          · linarith
          · exact h1_ge
        have hu1_eq : |u 1| = 1 / 4 := le_antisymm hu1_le hu1_ge
        let δ : ℝ := min (ε / 2) (1 / 8)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
        have hδ_le1 : δ ≤ ε / 2 := min_le_left _ _
        have hδ_le2 : δ ≤ 1 / 8 := min_le_right _ _
        let σ : ℝ := if 0 ≤ u 1 then -δ else δ
        have hσ_abs : |σ| < ε := by
          dsimp [σ]; split_ifs <;> simp only [abs_neg, abs_of_pos hδ_pos] <;> linarith
        let v : R3 := BraidClosure.mkR3 (u 0) (u 1 + σ) (u 2)
        have hv_wide : v ∈ shellPieceDiskWide :=
          interior_subset (hBall (hShift1_ball u σ ε hσ_abs))
        have hv1_lt : |v 1| < 1 / 4 := by
          change |u 1 + σ| < 1 / 4
          dsimp [σ]
          split_ifs with h1_nonneg
          · have hu1_val : u 1 = 1 / 4 := by linarith [abs_of_nonneg h1_nonneg]
            rw [hu1_val, show (1 / 4 : ℝ) + -δ = 1 / 4 - δ by ring,
              abs_of_pos (by linarith)]; linarith
          · have hu1_val : u 1 = -(1 / 4) := by
              linarith [abs_of_neg (not_le.mp h1_nonneg)]
            rw [hu1_val, show -(1 / 4 : ℝ) + δ = -(1 / 4 - δ) by ring,
              abs_neg, abs_of_pos (by linarith)]; linarith
        have hv0_pos : 0 < v 0 := hu0_pos
        rcases hv_wide.1.2 with hv0_le | hv1_ge <;> linarith
      rcases hu_lhs with (hu_out | hu_in) | hu_ann
      · linarith [hu_out.2]
      · linarith [hu_in.2]
      · exact hnot_ann ⟨hu_ann.2.2.2.1, hu_ann.2.2.2.2⟩

    exact ⟨hComp_fat, hComp_slab0, hSub_slab0_fat, hEq_fat, hDisjB5, hDisjB6, hDisjB7⟩

