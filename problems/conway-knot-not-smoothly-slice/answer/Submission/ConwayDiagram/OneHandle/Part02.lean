import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part86
import Submission.ConwayDiagram.OneHandle.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem core_tube_interior_vertex_punctured_witness (h_tilde h_tilde_inv Φ_init : R3 → R3)
    (Y_m : Set R3)
    (c₁ δ_x : ℝ) (p : ℝ × ℝ) (r₀ δ_r : ℝ)
    (σ_pos σ_neg R_box : ℝ) (planes : List (R3 × ℝ))
    (sigs_amb sigs_int : List (List Bool))
    (c_rad : ℝ) (stars : List (List Bool × R3 × List R3))
    (q : R3) (δ₁ : ℝ)
    (hGPA_Φ : ∀ i : Fin 3, IsGlobalPA (fun z => Φ_init z i))
    (hδ_pos : 0 < δ_r)
    (hArr : IsAdaptedCoreTubeArrangement h_tilde h_tilde_inv Φ_init Y_m
      c₁ δ_x p r₀ δ_r σ_pos σ_neg R_box planes sigs_amb sigs_int)
    (hc_rad : c_rad ∈ Set.Ioo (r₀ - (1 / 8 : ℝ) * δ_r) (r₀ + (1 / 8 : ℝ) * δ_r))
    (hAvoid : ∀ v ∈ pullbackArrVerts R_box planes,
      max (|Φ_init v 1 - p.1|) (|Φ_init v 2 - p.2|) ≠ c_rad)
    (hBundle : IsActiveCoreTubeStarBundle Φ_init Y_m (c₁ - (9 / 4 : ℝ) * δ_x) p
      c_rad R_box planes sigs_int stars)
    (hq_star : ∃ s₀ ∈ stars, q ∈ s₀.2.2)
    (hq_int : |Φ_init q 0| < c₁ - (9 / 4 : ℝ) * δ_x)
    (hδ₁ : 0 < δ₁) :
    ∃ Z : Set R3,
      IsPreconnected Z ∧
      Z ⊆ (annSurfCarrier (starsTriList stars) ∩ Metric.ball q δ₁) \ {q} ∧
      (∀ s ∈ stars, q ∈ s.2.2 →
        (Z ∩ annSurfCarrier (pullbackStarTris s.2.1 s.2.2)).Nonempty) :=
by
  classical
  let c_slice : ℝ := c₁ - (9 / 4 : ℝ) * δ_x
  let ρ_init : R3 → ℝ := fun z => max (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|)
  let ch : List Bool → PolyCell3 := pullbackSignChamber R_box planes

  have hInner3 : ∀ a b : R3, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    intro a b
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change b 0 * a 0 + b 1 * a 1 + b 2 * a 2 = a 0 * b 0 + a 1 * b 1 + a 2 * b 2
    ring

  have hCross_ortho_left : ∀ a b : R3, inner ℝ (crossR3 a b) a = 0 := by
    intro a b
    rw [hInner3]
    change (a 1 * b 2 - a 2 * b 1) * a 0 + (a 2 * b 0 - a 0 * b 2) * a 1 +
      (a 0 * b 1 - a 1 * b 0) * a 2 = 0
    ring

  have hCross_ortho_right : ∀ a b : R3, inner ℝ (crossR3 a b) b = 0 := by
    intro a b
    rw [hInner3]
    change (a 1 * b 2 - a 2 * b 1) * b 0 + (a 2 * b 0 - a 0 * b 2) * b 1 +
      (a 0 * b 1 - a 1 * b 0) * b 2 = 0
    ring

  have hLagrange : ∀ a b : R3,
      inner ℝ (crossR3 a b) (crossR3 a b) = inner ℝ a a * inner ℝ b b - (inner ℝ a b) ^ 2 := by
    intro a b
    rw [hInner3, hInner3, hInner3, hInner3]
    change (a 1 * b 2 - a 2 * b 1) * (a 1 * b 2 - a 2 * b 1) +
      (a 2 * b 0 - a 0 * b 2) * (a 2 * b 0 - a 0 * b 2) +
      (a 0 * b 1 - a 1 * b 0) * (a 0 * b 1 - a 1 * b 0) =
      (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) -
      (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2
    ring

  have hInner_cross_eq_det : ∀ a b x : R3, inner ℝ x (crossR3 a b) = det3Vec a b x := by
    intro a b x
    rw [hInner3]
    unfold det3Vec
    change x 0 * (a 1 * b 2 - a 2 * b 1) + x 1 * (a 2 * b 0 - a 0 * b 2) +
      x 2 * (a 0 * b 1 - a 1 * b 0) = _
    ring

  have hCramerVec : ∀ a b c x : R3,
      (det3Vec a b c) • x =
        (inner ℝ a x) • crossR3 b c +
        (inner ℝ b x) • crossR3 c a +
        (inner ℝ c x) • crossR3 a b := by
    intro a b c x
    ext i
    have ha := hInner3 a x
    have hb := hInner3 b x
    have hc := hInner3 c x
    fin_cases i
    · change det3Vec a b c * x 0 =
        inner ℝ a x * (b 1 * c 2 - b 2 * c 1) +
        inner ℝ b x * (c 1 * a 2 - c 2 * a 1) +
        inner ℝ c x * (a 1 * b 2 - a 2 * b 1)
      rw [ha, hb, hc]; unfold det3Vec; ring
    · change det3Vec a b c * x 1 =
        inner ℝ a x * (b 2 * c 0 - b 0 * c 2) +
        inner ℝ b x * (c 2 * a 0 - c 0 * a 2) +
        inner ℝ c x * (a 2 * b 0 - a 0 * b 2)
      rw [ha, hb, hc]; unfold det3Vec; ring
    · change det3Vec a b c * x 2 =
        inner ℝ a x * (b 0 * c 1 - b 1 * c 0) +
        inner ℝ b x * (c 0 * a 1 - c 1 * a 0) +
        inner ℝ c x * (a 0 * b 1 - a 1 * b 0)
      rw [ha, hb, hc]; unfold det3Vec; ring

  have hRayId : ∀ (u' v' w : R3) (i : Fin 3),
      (inner ℝ u' u' * inner ℝ v' v' - (inner ℝ u' v') ^ 2) * w i =
        (inner ℝ v' v' * inner ℝ w u' - inner ℝ u' v' * inner ℝ w v') * u' i +
        (inner ℝ u' u' * inner ℝ w v' - inner ℝ u' v' * inner ℝ w u') * v' i +
        inner ℝ w (crossR3 u' v') * (crossR3 u' v') i := by
    intro u' v' w i
    rw [hInner3 u' u', hInner3 v' v', hInner3 u' v', hInner3 w u', hInner3 w v',
      hInner3 w (crossR3 u' v')]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl
    · change _ = _ + _ +
        (w 0 * (u' 1 * v' 2 - u' 2 * v' 1) + w 1 * (u' 2 * v' 0 - u' 0 * v' 2) +
          w 2 * (u' 0 * v' 1 - u' 1 * v' 0)) * (u' 1 * v' 2 - u' 2 * v' 1)
      ring
    · change _ = _ + _ +
        (w 0 * (u' 1 * v' 2 - u' 2 * v' 1) + w 1 * (u' 2 * v' 0 - u' 0 * v' 2) +
          w 2 * (u' 0 * v' 1 - u' 1 * v' 0)) * (u' 2 * v' 0 - u' 0 * v' 2)
      ring
    · change _ = _ + _ +
        (w 0 * (u' 1 * v' 2 - u' 2 * v' 1) + w 1 * (u' 2 * v' 0 - u' 0 * v' 2) +
          w 2 * (u' 0 * v' 1 - u' 1 * v' 0)) * (u' 0 * v' 1 - u' 1 * v' 0)
      ring

  have hSolve3 : ∀ (r₁ r₂ r₃ : R3 × ℝ) (x : R3),
      det3Vec r₁.1 r₂.1 r₃.1 ≠ 0 →
      inner ℝ r₁.1 x = r₁.2 → inner ℝ r₂.1 x = r₂.2 → inner ℝ r₃.1 x = r₃.2 →
      x = pullbackSolve3 r₁ r₂ r₃ := by
    intro r₁ r₂ r₃ x hD h1 h2 h3
    have hVec := hCramerVec r₁.1 r₂.1 r₃.1 x
    rw [h1, h2, h3] at hVec
    calc x = (det3Vec r₁.1 r₂.1 r₃.1)⁻¹ • ((det3Vec r₁.1 r₂.1 r₃.1) • x) :=
        (inv_smul_smul₀ hD x).symm
      _ = (det3Vec r₁.1 r₂.1 r₃.1)⁻¹ •
          (r₁.2 • crossR3 r₂.1 r₃.1 + r₂.2 • crossR3 r₃.1 r₁.1 + r₃.2 • crossR3 r₁.1 r₂.1) := by
        rw [hVec]
      _ = pullbackSolve3 r₁ r₂ r₃ := by
        unfold pullbackSolve3
        dsimp only
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
        simp only [inv_mul_eq_div]

  have hAffShift : ∀ (r_aff : R3 →ᵃ[ℝ] ℝ) (x v : R3) (τ : ℝ),
      r_aff (x + τ • v) = r_aff x + τ * inner ℝ (coreAffGrad r_aff) v := by
    intro r_aff x v τ
    have hv_decomp : v =
        v 0 • BraidClosure.mkR3 1 0 0 +
        v 1 • BraidClosure.mkR3 0 1 0 +
        v 2 • BraidClosure.mkR3 0 0 1 := by
      ext i
      fin_cases i <;> simp [BraidClosure.mkR3]
    have hlin : r_aff.linear v = inner ℝ (coreAffGrad r_aff) v := by
      conv_lhs => rw [hv_decomp]
      rw [map_add, map_add, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hInner3]
      unfold coreAffGrad
      change v 0 * r_aff.linear (BraidClosure.mkR3 1 0 0) +
        v 1 * r_aff.linear (BraidClosure.mkR3 0 1 0) +
        v 2 * r_aff.linear (BraidClosure.mkR3 0 0 1) =
        r_aff.linear (BraidClosure.mkR3 1 0 0) * v 0 +
        r_aff.linear (BraidClosure.mkR3 0 1 0) * v 1 +
        r_aff.linear (BraidClosure.mkR3 0 0 1) * v 2
      ring
    have hdiff : r_aff (x + τ • v) - r_aff x = r_aff.linear ((x + τ • v) - x) := by
      simpa only [vsub_eq_sub] using (r_aff.linear_apply_vsub (x + τ • v) x).symm
    have hsub : (x + τ • v) - x = τ • v := by abel
    rw [hsub, LinearMap.map_smul, smul_eq_mul, hlin] at hdiff
    linarith

  have ⟨_, _, hStars_prop, hCar_all, _, _, _, _, _, hCent_disj, _, _⟩ := hBundle
  have hSubStarCar : ∀ s ∈ stars,
      annSurfCarrier (pullbackStarTris s.2.1 s.2.2) ⊆ annSurfCarrier (starsTriList stars) := by
    intro s hs z ⟨t, ht, hzt⟩
    exact ⟨t, List.mem_flatMap.mpr ⟨s, hs, ht⟩, hzt⟩

  obtain ⟨s₀, hs₀, hq₀⟩ := hq_star
  obtain ⟨_, _, _, r_aff₀, hEq_r₀, hStar₀⟩ := hStars_prop s₀ hs₀
  obtain ⟨hq_PH₀, _, p₁, hp₁, p₂, hp₂, hDet₀, hAct₁, hAct₂⟩ := hStar₀.2.2.2.2.1 q hq₀
  have hP_H₀_eq : {y : R3 | y ∈ polyCellSet (ch s₀.1) ∧
      inner ℝ (coreAffGrad r_aff₀) y = c_rad - r_aff₀ 0} =
      annSurfCarrier (pullbackStarTris s₀.2.1 s₀.2.2) := hStar₀.2.2.2.2.2.1
  have hq_car_all : q ∈ annSurfCarrier (starsTriList stars) := by
    apply hSubStarCar s₀ hs₀
    rw [← hP_H₀_eq]
    exact hq_PH₀
  have hq_Score : q ∈ {z : R3 | z ∈ Y_m ∧ |Φ_init z 0| ≤ c_slice ∧ ρ_init z = c_rad} := by
    rwa [← hCar_all]
  have hq_Y : q ∈ Y_m := hq_Score.1
  have hq_rad : ρ_init q = c_rad := hq_Score.2.2
  have hq_ch₀ : q ∈ polyCellSet (ch s₀.1) := hq_PH₀.1

  let allP : List (R3 × ℝ) := pullbackCubePlanes R_box ++ planes
  let signedAllP : List (R3 × ℝ) := allP ++ allP.map (fun r => (-r.1, -r.2))
  have hMemCh : ∀ (σ : List Bool) (r : R3 × ℝ), r ∈ ch σ →
      ∃ r_tilde ∈ allP, r = r_tilde ∨ r = (-r_tilde.1, -r_tilde.2) := by
    intro σ r hr
    rcases List.mem_append.mp hr with hcube | hzip
    · exact ⟨r, List.mem_append_left _ hcube, Or.inl rfl⟩
    · rcases List.mem_iff_getElem.mp hzip with ⟨i, hi, rfl⟩
      have hi_len : i < min planes.length σ.length := by
        simpa only [List.length_zipWith] using hi
      have hi_p : i < planes.length := lt_of_lt_of_le hi_len (min_le_left _ _)
      simp only [List.getElem_zipWith]
      refine ⟨planes[i]'hi_p, List.mem_append_right _ (List.getElem_mem hi_p), ?_⟩
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hMemSigned : ∀ (σ : List Bool) (r : R3 × ℝ), r ∈ ch σ → r ∈ signedAllP := by
    intro σ r hr
    obtain ⟨r_tilde, hr_tilde, rfl | hneg⟩ := hMemCh σ r hr
    · exact List.mem_append_left _ hr_tilde
    · rw [hneg]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨r_tilde, hr_tilde, rfl⟩)

  let g₀ : R3 := coreAffGrad r_aff₀
  let u_raw : R3 := crossR3 p₁.1 p₂.1
  have hu_raw_dot : inner ℝ g₀ u_raw = det3Vec p₁.1 p₂.1 g₀ := hInner_cross_eq_det p₁.1 p₂.1 g₀
  have hu_raw_nz_dot : inner ℝ g₀ u_raw ≠ 0 := by rwa [hu_raw_dot]
  let u_q : R3 := if 0 < inner ℝ g₀ u_raw then u_raw else -u_raw
  let α₀ : ℝ := inner ℝ g₀ u_q
  have hα₀ : 0 < α₀ := by
    dsimp only [α₀, u_q]
    split_ifs with hpos
    · exact hpos
    · rw [inner_neg_right]
      rcases lt_or_gt_of_ne hu_raw_nz_dot with hneg | hgt
      · linarith
      · exact absurd hgt hpos
  have hu_q : u_q ≠ 0 := by
    intro hz
    have h0 : α₀ = 0 := by dsimp only [α₀]; rw [hz, inner_zero_right]
    linarith
  have hDet_of_u_nz : ∀ w : R3, inner ℝ w u_q ≠ 0 → det3Vec p₁.1 p₂.1 w ≠ 0 := by
    intro w hw_nz hdet0
    apply hw_nz
    have hraw0 : inner ℝ w u_raw = 0 := by rw [hInner_cross_eq_det]; exact hdet0
    dsimp only [u_q]
    split_ifs
    · exact hraw0
    · rw [inner_neg_right, hraw0, neg_zero]

  have hDet_neg1 : ∀ a b c : R3, det3Vec (-a) b c = -det3Vec a b c := by
    intro a b c; unfold det3Vec; change -(a 0) * _ - -(a 1) * _ + -(a 2) * _ = _; ring
  have hDet_neg2 : ∀ a b c : R3, det3Vec a (-b) c = -det3Vec a b c := by
    intro a b c; unfold det3Vec
    change a 0 * (-(b 1) * c 2 - -(b 2) * c 1) - a 1 * (-(b 0) * c 2 - -(b 2) * c 0) +
      a 2 * (-(b 0) * c 1 - -(b 1) * c 0) = _
    ring
  have hDet_neg3 : ∀ a b c : R3, det3Vec a b (-c) = -det3Vec a b c := by
    intro a b c; unfold det3Vec
    change a 0 * (b 1 * -(c 2) - b 2 * -(c 1)) - a 1 * (b 0 * -(c 2) - b 2 * -(c 0)) +
      a 2 * (b 0 * -(c 1) - b 1 * -(c 0)) = _
    ring

  have hUnsignedAct : ∀ (σ : List Bool) (r : R3 × ℝ),
      r ∈ ch σ → inner ℝ r.1 q = r.2 →
      ∃ r_tilde ∈ allP, inner ℝ r_tilde.1 q = r_tilde.2 ∧ (r.1 = r_tilde.1 ∨ r.1 = -r_tilde.1) := by
    intro σ r hr hact
    obtain ⟨r_tilde, hr_tilde, heq | hneg⟩ := hMemCh σ r hr
    · rw [heq] at hact
      exact ⟨r_tilde, hr_tilde, hact, Or.inl (congrArg Prod.fst heq)⟩
    · refine ⟨r_tilde, hr_tilde, ?_, Or.inr (congrArg Prod.fst hneg)⟩
      have h1 : inner ℝ (-r_tilde.1) q = -r_tilde.2 := by
        simpa only [hneg] using hact
      rw [inner_neg_left] at h1
      linarith

  have hActOrtho : ∀ (σ : List Bool) (p₃ : R3 × ℝ),
      p₃ ∈ ch σ → inner ℝ p₃.1 q = p₃.2 → inner ℝ p₃.1 u_q = 0 := by
    intro σ p₃ hp₃ hAct₃
    by_contra hnu
    have hDet123 : det3Vec p₁.1 p₂.1 p₃.1 ≠ 0 := hDet_of_u_nz p₃.1 hnu
    obtain ⟨r₁, hr₁, hEq₁, hs₁⟩ := hUnsignedAct s₀.1 p₁ hp₁ hAct₁
    obtain ⟨r₂_u, hr₂_u, hEq₂, hs₂⟩ := hUnsignedAct s₀.1 p₂ hp₂ hAct₂
    obtain ⟨r₃, hr₃, hEq₃, hs₃⟩ := hUnsignedAct σ p₃ hp₃ hAct₃
    have hDet_tilde : det3Vec r₁.1 r₂_u.1 r₃.1 ≠ 0 := by
      intro hzero
      apply hDet123
      rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2 <;> rcases hs₃ with h3 | h3 <;>
        rw [h1, h2, h3] <;> simp only [hDet_neg1, hDet_neg2, hDet_neg3, hzero, neg_zero]
    have hq_solve : q = pullbackSolve3 r₁ r₂_u r₃ :=
      hSolve3 r₁ r₂_u r₃ q hDet_tilde hEq₁ hEq₂ hEq₃
    have hmem_verts : pullbackSolve3 r₁ r₂_u r₃ ∈ pullbackArrVerts R_box planes := by
      unfold pullbackArrVerts
      refine List.mem_flatMap.mpr ⟨r₁, hr₁, List.mem_flatMap.mpr ⟨r₂_u, hr₂_u,
        List.mem_filterMap.mpr ⟨r₃, hr₃, ?_⟩⟩⟩
      simp [hDet_tilde]
    rw [← hq_solve] at hmem_verts
    exact hAvoid q hmem_verts hq_rad

  have hClearanceList : ∀ L : List (R3 × ℝ),
      ∃ ρ_L : ℝ, 0 < ρ_L ∧
        ∀ r ∈ L, inner ℝ r.1 q ≠ r.2 → ∀ y ∈ Metric.ball q ρ_L,
          (inner ℝ r.1 q < r.2 → inner ℝ r.1 y < r.2) ∧
          (r.2 < inner ℝ r.1 q → r.2 < inner ℝ r.1 y) := by
    intro L
    induction L with
    | nil =>
        exact ⟨1, zero_lt_one, fun _ hmem => False.elim (List.not_mem_nil hmem)⟩
    | cons r rest ih =>
        obtain ⟨ρ_rest, hρ_rest_pos, hρ_rest⟩ := ih
        by_cases hEq : inner ℝ r.1 q = r.2
        · refine ⟨ρ_rest, hρ_rest_pos, ?_⟩
          intro r' hr' hne y hy
          rcases List.mem_cons.mp hr' with hEq_r | hmem
          · rw [hEq_r] at hne
            exact absurd hEq hne
          · exact hρ_rest r' hmem hne y hy
        · let gap : ℝ := |inner ℝ r.1 q - r.2| / (‖r.1‖ + 1)
          have hgap_num : 0 < |inner ℝ r.1 q - r.2| := abs_pos.mpr (sub_ne_zero.mpr hEq)
          have hdenom_pos : 0 < ‖r.1‖ + 1 := by linarith [norm_nonneg r.1]
          have hgap_pos : 0 < gap := div_pos hgap_num hdenom_pos
          refine ⟨min ρ_rest gap, lt_min hρ_rest_pos hgap_pos, ?_⟩
          intro r' hr' hne y hy
          rcases List.mem_cons.mp hr' with hEq_r | hmem
          · rw [hEq_r]
            have hy_gap : dist y q < gap := lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)
            rw [dist_eq_norm] at hy_gap
            have hprod_lt : (‖r.1‖ + 1) * ‖y - q‖ < |inner ℝ r.1 q - r.2| := by
              have hmul := mul_lt_mul_of_pos_left hy_gap hdenom_pos
              dsimp only [gap] at hmul
              rwa [mul_div_cancel₀ _ (ne_of_gt hdenom_pos)] at hmul
            have hcs : |inner ℝ r.1 (y - q)| ≤ ‖r.1‖ * ‖y - q‖ := abs_real_inner_le_norm r.1 (y - q)
            have hdiff_lt : |inner ℝ r.1 y - inner ℝ r.1 q| < |inner ℝ r.1 q - r.2| := by
              rw [← inner_sub_right]
              have hle : ‖r.1‖ * ‖y - q‖ ≤ (‖r.1‖ + 1) * ‖y - q‖ := by
                nlinarith [norm_nonneg (y - q)]
              exact lt_of_le_of_lt (le_trans hcs hle) hprod_lt
            rcases abs_lt.mp hdiff_lt with ⟨hlo, hhi⟩
            refine ⟨fun hlt => ?_, fun hgt => ?_⟩
            · have habs : |inner ℝ r.1 q - r.2| = -(inner ℝ r.1 q - r.2) :=
                abs_of_neg (sub_neg.mpr hlt)
              linarith
            · have habs : |inner ℝ r.1 q - r.2| = inner ℝ r.1 q - r.2 :=
                abs_of_pos (sub_pos.mpr hgt)
              linarith
          · exact hρ_rest r' hmem hne y
              (Metric.ball_subset_ball (min_le_left _ _) hy)

  obtain ⟨ρ_inact, hρ_inact, hInactBall⟩ := hClearanceList signedAllP

  have hCyl : ∀ (σ : List Bool) (x : R3) (τ : ℝ),
      x ∈ Metric.ball q ρ_inact →
      x + τ • u_q ∈ Metric.ball q ρ_inact →
      x ∈ polyCellSet (ch σ) →
      q ∈ polyCellSet (ch σ) ∧ x + τ • u_q ∈ polyCellSet (ch σ) := by
    intro σ x τ hx_ball hxτ_ball hx_cell
    have hq_cell : q ∈ polyCellSet (ch σ) := by
      intro p' hp'
      by_contra hnot
      have hgt : p'.2 < inner ℝ p'.1 q := not_le.mp hnot
      have hp'_signed : p' ∈ signedAllP := hMemSigned σ p' hp'
      have hx_gt : p'.2 < inner ℝ p'.1 x :=
        (hInactBall p' hp'_signed (ne_of_gt hgt) x hx_ball).2 hgt
      linarith [hx_cell p' hp']
    refine ⟨hq_cell, ?_⟩
    intro p' hp'
    rcases lt_or_eq_of_le (hq_cell p' hp') with hlt | heq
    · have hp'_signed : p' ∈ signedAllP := hMemSigned σ p' hp'
      exact le_of_lt ((hInactBall p' hp'_signed (ne_of_lt hlt) (x + τ • u_q) hxτ_ball).1 hlt)
    · have hortho : inner ℝ p'.1 u_q = 0 := hActOrtho σ p' hp' heq
      rw [inner_add_right, inner_smul_right, hortho, mul_zero, add_zero]
      exact hx_cell p' hp'

  have hSlope : ∀ (σ : List Bool) (r_aff : R3 →ᵃ[ℝ] ℝ),
      Set.EqOn ρ_init r_aff (polyCellSet (ch σ)) →
      q ∈ polyCellSet (ch σ) →
      ∀ x ∈ polyCellSet (ch σ), ∀ τ : ℝ, x + τ • u_q ∈ polyCellSet (ch σ) →
        ρ_init (x + τ • u_q) = ρ_init x + τ * α₀ := by
    let t_star : ℝ := ρ_inact / (2 * (‖u_q‖ + 1))
    have hden_u : 0 < 2 * (‖u_q‖ + 1) := by linarith [norm_nonneg u_q]
    have ht_star_pos : 0 < t_star := div_pos hρ_inact hden_u
    have hq_ball : q ∈ Metric.ball q ρ_inact := Metric.mem_ball_self hρ_inact
    have hqt_ball : q + t_star • u_q ∈ Metric.ball q ρ_inact := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_star_pos]
      have hmul : (2 * (‖u_q‖ + 1)) * (t_star * ‖u_q‖) = ρ_inact * ‖u_q‖ := by
        dsimp only [t_star]
        calc (2 * (‖u_q‖ + 1)) * (ρ_inact / (2 * (‖u_q‖ + 1)) * ‖u_q‖)
            = ((2 * (‖u_q‖ + 1)) * (ρ_inact / (2 * (‖u_q‖ + 1)))) * ‖u_q‖ := by ring
          _ = ρ_inact * ‖u_q‖ := by rw [mul_div_cancel₀ _ (ne_of_gt hden_u)]
      have hlt_prod : ρ_inact * ‖u_q‖ < (2 * (‖u_q‖ + 1)) * ρ_inact := by
        nlinarith [norm_nonneg u_q]
      nlinarith
    have hqt_ch₀ : q + t_star • u_q ∈ polyCellSet (ch s₀.1) :=
      (hCyl s₀.1 q t_star hq_ball hqt_ball hq_ch₀).2
    have hρ_diff_star : ρ_init (q + t_star • u_q) - ρ_init q = t_star * α₀ := by
      have h1 : ρ_init (q + t_star • u_q) = r_aff₀ (q + t_star • u_q) := hEq_r₀ hqt_ch₀
      have h2 : ρ_init q = r_aff₀ q := hEq_r₀ hq_ch₀
      rw [h1, h2, hAffShift r_aff₀ q u_q t_star]
      dsimp only [α₀, g₀]
      ring
    intro σ r_aff hEq_r hq_σ x hx_σ τ hxτ_σ
    have hqt_σ : q + t_star • u_q ∈ polyCellSet (ch σ) :=
      (hCyl σ q t_star hq_ball hqt_ball hq_σ).2
    have hgrad_eq : inner ℝ (coreAffGrad r_aff) u_q = α₀ := by
      have h1 : r_aff (q + t_star • u_q) - r_aff q = t_star * inner ℝ (coreAffGrad r_aff) u_q := by
        rw [hAffShift r_aff q u_q t_star]; ring
      have h2 : r_aff (q + t_star • u_q) - r_aff q = t_star * α₀ := by
        rw [← hEq_r hqt_σ, ← hEq_r hq_σ, hρ_diff_star]
      exact mul_left_cancel₀ (ne_of_gt ht_star_pos) (h1.symm.trans h2)
    rw [hEq_r hxτ_σ, hEq_r hx_σ, hAffShift r_aff x u_q τ, hgrad_eq]

  have hCont_ρ : Continuous ρ_init :=
    (((hGPA_Φ 1).1.sub continuous_const).abs).max (((hGPA_Φ 2).1.sub continuous_const).abs)
  let π_q : R3 → R3 := fun x => x + ((c_rad - ρ_init x) / α₀) • u_q
  have hCont_π : Continuous π_q :=
    continuous_id.add (((continuous_const.sub hCont_ρ).div_const α₀).smul continuous_const)

  obtain ⟨_, _, _, _, _, _, _, _, hArr_amb, hArr_cov, _, _, hArr_aff⟩ := hArr
  have hq_rad_lt : |ρ_init q - r₀| < (1 / 2 : ℝ) * δ_r := by
    rw [hq_rad, abs_lt]
    exact ⟨by linarith [hc_rad.1], by linarith [hc_rad.2]⟩
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := (hArr_cov q hq_Y (le_of_lt hq_int) hq_rad_lt).2

  have hOpen_x0 : IsOpen {z : R3 | |Φ_init z 0| < c_slice} :=
    isOpen_lt (hGPA_Φ 0).1.abs continuous_const
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp hOpen_x0 q hq_int

  let ρ : ℝ := min (min ρ₀ ρ_inact) (min δ₁ ε₀)
  have hρ_pos : 0 < ρ := lt_min (lt_min hρ₀_pos hρ_inact) (lt_min hδ₁ hε₀_pos)
  have hρ_le_ρ₀ : ρ ≤ ρ₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hρ_le_inact : ρ ≤ ρ_inact := le_trans (min_le_left _ _) (min_le_right _ _)
  have hρ_le_δ₁ : ρ ≤ δ₁ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ_le_ε₀ : ρ ≤ ε₀ := le_trans (min_le_right _ _) (min_le_right _ _)

  have hBall_ρ : ∀ z ∈ Metric.ball q ρ,
      z ∈ Y_m ∧ |Φ_init z 0| ≤ c_slice ∧ z ∈ Metric.ball q δ₁ ∧
      ∃ (σ : List Bool) (r_aff : R3 →ᵃ[ℝ] ℝ),
        z ∈ polyCellSet (ch σ) ∧ Set.EqOn ρ_init r_aff (polyCellSet (ch σ)) := by
    intro z hz
    obtain ⟨σ, hσ_amb, hz_σ⟩ := hρ₀_sub (Metric.ball_subset_ball hρ_le_ρ₀ hz)
    have hz_W : z ∈ {w : R3 | w ∈ Y_m ∧
        |Φ_init w 0| ≤ c_slice + (1 / 8 : ℝ) * δ_x ∧
        |ρ_init w - r₀| ≤ (3 / 4 : ℝ) * δ_r} :=
      ((hArr_amb σ).mp hσ_amb).2.2 hz_σ
    obtain ⟨r_aff, hEq_r⟩ := (hArr_aff σ hσ_amb).2.1
    have hz_x0 : |Φ_init z 0| < c_slice := hε₀_sub (Metric.ball_subset_ball hρ_le_ε₀ hz)
    exact ⟨hz_W.1, le_of_lt hz_x0, Metric.ball_subset_ball hρ_le_δ₁ hz, σ, r_aff, hz_σ, hEq_r⟩

  have hπ_q_self : π_q q = q := by
    dsimp only [π_q]
    rw [hq_rad, sub_self, zero_div, zero_smul, add_zero]
  have hq_in_pre : q ∈ π_q ⁻¹' Metric.ball q ρ := by
    rw [Set.mem_preimage, hπ_q_self]
    exact Metric.mem_ball_self hρ_pos
  obtain ⟨δ_cont, hδ_cont_pos, hδ_cont_sub⟩ :=
    Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage hCont_π) q hq_in_pre
  let δ₂ : ℝ := min (ρ / 2) δ_cont
  have hδ₂_pos : 0 < δ₂ := lt_min (half_pos hρ_pos) hδ_cont_pos
  have hBall_δ₂ : ∀ x ∈ Metric.ball q δ₂, x ∈ Metric.ball q ρ ∧ π_q x ∈ Metric.ball q ρ := by
    intro x hx
    refine ⟨Metric.ball_subset_ball (le_trans (min_le_left _ _) (by linarith)) hx,
      hδ_cont_sub (Metric.ball_subset_ball (min_le_right _ _) hx)⟩

  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let v₁ : R3 := if crossR3 u_q e₀ ≠ 0 then crossR3 u_q e₀ else crossR3 u_q e₁
  have hv₁_nz : v₁ ≠ 0 := by
    dsimp only [v₁]
    split_ifs with hc0
    · exact hc0
    · have hc0' : crossR3 u_q e₀ = 0 := not_not.mp hc0
      intro hc1
      apply hu_q
      have hu2 : u_q 2 = 0 := by
        have h := congrArg (fun w : R3 => w 1) hc0'
        change u_q 2 * 1 - u_q 0 * 0 = 0 at h
        linarith
      have hu1 : u_q 1 = 0 := by
        have h := congrArg (fun w : R3 => w 2) hc0'
        change u_q 0 * 0 - u_q 1 * 1 = 0 at h
        linarith
      have hu0 : u_q 0 = 0 := by
        have h := congrArg (fun w : R3 => w 2) hc1
        change u_q 0 * 1 - u_q 1 * 0 = 0 at h
        linarith
      ext i
      fin_cases i
      · exact hu0
      · exact hu1
      · exact hu2
  have hv₁_u : inner ℝ v₁ u_q = 0 := by
    dsimp only [v₁]
    split_ifs
    · exact hCross_ortho_left u_q e₀
    · exact hCross_ortho_left u_q e₁
  let v₂ : R3 := crossR3 u_q v₁
  have hv₂_u : inner ℝ v₂ u_q = 0 := hCross_ortho_left u_q v₁
  have hv₂_v₁ : inner ℝ v₂ v₁ = 0 := hCross_ortho_right u_q v₁
  have hu_pos : 0 < inner ℝ u_q u_q := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu_q)
  have hv₁_pos : 0 < inner ℝ v₁ v₁ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv₁_nz)
  have hv₂_sq : inner ℝ v₂ v₂ = inner ℝ u_q u_q * inner ℝ v₁ v₁ := by
    have hL := hLagrange u_q v₁
    have huv₁ : inner ℝ u_q v₁ = 0 := by rw [real_inner_comm]; exact hv₁_u
    dsimp only [v₂]
    rw [hL, huv₁]
    ring
  have hv₂_pos : 0 < inner ℝ v₂ v₂ := by
    rw [hv₂_sq]
    exact mul_pos hu_pos hv₁_pos

  let φ : ℝ × ℝ → R3 := fun pt => q + pt.1 • v₁ + pt.2 • v₂
  have hCont_φ : Continuous φ :=
    (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  have hden_v : 0 < ‖v₁‖ + ‖v₂‖ + 1 := by linarith [norm_nonneg v₁, norm_nonneg v₂]
  let r₂ : ℝ := δ₂ / (‖v₁‖ + ‖v₂‖ + 1)
  have hr₂ : 0 < r₂ := div_pos hδ₂_pos hden_v
  let Sq : Set (ℝ × ℝ) := {pt : ℝ × ℝ | |pt.1| < r₂ ∧ |pt.2| < r₂ ∧ pt ≠ (0, 0)}

  have hPre_Sq : IsPreconnected Sq := by
    have hConvLo : ∀ {α β a c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a < c → a < d →
        a < α * c + β * d := by
      intro α β a c d hα hβ hαβ hc hd
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        rw [hβ1]; linarith
      · have h1 : α * a < α * c := mul_lt_mul_of_pos_left hc hα_pos
        have h2 : β * a ≤ β * d := mul_le_mul_of_nonneg_left (le_of_lt hd) hβ
        calc a = (α + β) * a := by rw [hαβ, one_mul]
          _ = α * a + β * a := by ring
          _ < α * c + β * d := by linarith
    have hConvHi : ∀ {α β b c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → c < b → d < b →
        α * c + β * d < b := by
      intro α β b c d hα hβ hαβ hc hd
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        rw [hβ1]; linarith
      · have h1 : α * c < α * b := mul_lt_mul_of_pos_left hc hα_pos
        have h2 : β * d ≤ β * b := mul_le_mul_of_nonneg_left (le_of_lt hd) hβ
        calc α * c + β * d
            < α * b + β * b := by linarith
          _ = (α + β) * b := by ring
          _ = b := by rw [hαβ, one_mul]
    have hRectConv : ∀ a₁ b₁ a₂ b₂ : ℝ,
        Convex ℝ {pt : ℝ × ℝ | a₁ < pt.1 ∧ pt.1 < b₁ ∧ a₂ < pt.2 ∧ pt.2 < b₂} := by
      intro a₁ b₁ a₂ b₂ x hx y hy α β hα hβ hαβ
      rcases hx with ⟨hx1a, hx1b, hx2a, hx2b⟩
      rcases hy with ⟨hy1a, hy1b, hy2a, hy2b⟩
      change a₁ < α * x.1 + β * y.1 ∧ α * x.1 + β * y.1 < b₁ ∧
        a₂ < α * x.2 + β * y.2 ∧ α * x.2 + β * y.2 < b₂
      exact ⟨hConvLo hα hβ hαβ hx1a hy1a, hConvHi hα hβ hαβ hx1b hy1b,
        hConvLo hα hβ hαβ hx2a hy2a, hConvHi hα hβ hαβ hx2b hy2b⟩
    let R_E : Set (ℝ × ℝ) := {pt | 0 < pt.1 ∧ pt.1 < r₂ ∧ -r₂ < pt.2 ∧ pt.2 < r₂}
    let R_N : Set (ℝ × ℝ) := {pt | -r₂ < pt.1 ∧ pt.1 < r₂ ∧ 0 < pt.2 ∧ pt.2 < r₂}
    let R_W : Set (ℝ × ℝ) := {pt | -r₂ < pt.1 ∧ pt.1 < 0 ∧ -r₂ < pt.2 ∧ pt.2 < r₂}
    let R_S : Set (ℝ × ℝ) := {pt | -r₂ < pt.1 ∧ pt.1 < r₂ ∧ -r₂ < pt.2 ∧ pt.2 < 0}
    have hPE : IsPreconnected R_E := (hRectConv _ _ _ _).isPreconnected
    have hPN : IsPreconnected R_N := (hRectConv _ _ _ _).isPreconnected
    have hPW : IsPreconnected R_W := (hRectConv _ _ _ _).isPreconnected
    have hPS : IsPreconnected R_S := (hRectConv _ _ _ _).isPreconnected
    have hEN : IsPreconnected (R_E ∪ R_N) := by
      refine hPE.union (r₂ / 2, r₂ / 2) ?_ ?_ hPN
      · dsimp [R_E]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · dsimp [R_N]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hENW : IsPreconnected ((R_E ∪ R_N) ∪ R_W) := by
      refine hEN.union (-r₂ / 2, r₂ / 2) ?_ ?_ hPW
      · right; dsimp [R_N]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · dsimp [R_W]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hENWS : IsPreconnected (((R_E ∪ R_N) ∪ R_W) ∪ R_S) := by
      refine hENW.union (-r₂ / 2, -r₂ / 2) ?_ ?_ hPS
      · right; dsimp [R_W]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · dsimp [R_S]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hSq_eq : Sq = (((R_E ∪ R_N) ∪ R_W) ∪ R_S) := by
      ext pt
      simp only [Sq, R_E, R_N, R_W, R_S, Set.mem_union]
      change (|pt.1| < r₂ ∧ |pt.2| < r₂ ∧ pt ≠ (0, 0)) ↔
        (((0 < pt.1 ∧ pt.1 < r₂ ∧ -r₂ < pt.2 ∧ pt.2 < r₂) ∨
          (-r₂ < pt.1 ∧ pt.1 < r₂ ∧ 0 < pt.2 ∧ pt.2 < r₂)) ∨
         (-r₂ < pt.1 ∧ pt.1 < 0 ∧ -r₂ < pt.2 ∧ pt.2 < r₂)) ∨
        (-r₂ < pt.1 ∧ pt.1 < r₂ ∧ -r₂ < pt.2 ∧ pt.2 < 0)
      constructor
      · rintro ⟨h1, h2, hne⟩
        rcases abs_lt.mp h1 with ⟨h1a, h1b⟩
        rcases abs_lt.mp h2 with ⟨h2a, h2b⟩
        rcases lt_trichotomy pt.1 0 with h1neg | h1zero | h1pos
        · exact Or.inl (Or.inr ⟨h1a, h1neg, h2a, h2b⟩)
        · rcases lt_trichotomy pt.2 0 with h2neg | h2zero | h2pos
          · exact Or.inr ⟨h1a, h1b, h2a, h2neg⟩
          · exact absurd (Prod.ext h1zero h2zero) hne
          · exact Or.inl (Or.inl (Or.inr ⟨h1a, h1b, h2pos, h2b⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨h1pos, h1b, h2a, h2b⟩))
      · rintro (((h | h) | h) | h) <;> rcases h with ⟨h1a, h1b, h2a, h2b⟩
        · exact ⟨abs_lt.mpr ⟨by linarith, h1b⟩, abs_lt.mpr ⟨h2a, h2b⟩,
            fun hz => by have := congrArg Prod.fst hz; dsimp at this; linarith⟩
        · exact ⟨abs_lt.mpr ⟨h1a, h1b⟩, abs_lt.mpr ⟨by linarith, h2b⟩,
            fun hz => by have := congrArg Prod.snd hz; dsimp at this; linarith⟩
        · exact ⟨abs_lt.mpr ⟨h1a, by linarith⟩, abs_lt.mpr ⟨h2a, h2b⟩,
            fun hz => by have := congrArg Prod.fst hz; dsimp at this; linarith⟩
        · exact ⟨abs_lt.mpr ⟨h1a, h1b⟩, abs_lt.mpr ⟨h2a, by linarith⟩,
            fun hz => by have := congrArg Prod.snd hz; dsimp at this; linarith⟩
    rw [hSq_eq]
    exact hENWS

  have hSq_props : ∀ pt ∈ Sq, φ pt ∈ Metric.ball q δ₂ ∧ ∀ τ : ℝ, φ pt + τ • u_q ≠ q := by
    rintro pt ⟨hpt1, hpt2, hpt_ne⟩
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : φ pt - q = pt.1 • v₁ + pt.2 • v₂ := by dsimp only [φ]; abel
      rw [hdiff]
      have htri : ‖pt.1 • v₁ + pt.2 • v₂‖ ≤ |pt.1| * ‖v₁‖ + |pt.2| * ‖v₂‖ := by
        calc ‖pt.1 • v₁ + pt.2 • v₂‖
            ≤ ‖pt.1 • v₁‖ + ‖pt.2 • v₂‖ := norm_add_le _ _
          _ = |pt.1| * ‖v₁‖ + |pt.2| * ‖v₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hcomb : |pt.1| * ‖v₁‖ + |pt.2| * ‖v₂‖ ≤ r₂ * (‖v₁‖ + ‖v₂‖) := by
        calc |pt.1| * ‖v₁‖ + |pt.2| * ‖v₂‖
            ≤ r₂ * ‖v₁‖ + r₂ * ‖v₂‖ :=
              add_le_add (mul_le_mul_of_nonneg_right (le_of_lt hpt1) (norm_nonneg v₁))
                (mul_le_mul_of_nonneg_right (le_of_lt hpt2) (norm_nonneg v₂))
          _ = r₂ * (‖v₁‖ + ‖v₂‖) := by ring
      have hlt_δ₂ : r₂ * (‖v₁‖ + ‖v₂‖) < δ₂ := by
        have heq_δ₂ : r₂ * (‖v₁‖ + ‖v₂‖ + 1) = δ₂ := div_mul_cancel₀ δ₂ (ne_of_gt hden_v)
        linarith
      exact lt_of_le_of_lt (le_trans htri hcomb) hlt_δ₂
    · intro τ hEq
      have hd_zero : pt.1 • v₁ + pt.2 • v₂ + τ • u_q = 0 := by
        dsimp only [φ] at hEq
        calc pt.1 • v₁ + pt.2 • v₂ + τ • u_q
            = (q + pt.1 • v₁ + pt.2 • v₂ + τ • u_q) - q := by abel
          _ = q - q := by rw [hEq]
          _ = 0 := sub_self q
      have h_iv1 : inner ℝ (pt.1 • v₁ + pt.2 • v₂ + τ • u_q) v₁ = 0 := by
        rw [hd_zero, inner_zero_left]
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
        hv₂_v₁, show inner ℝ u_q v₁ = 0 by rw [real_inner_comm]; exact hv₁_u] at h_iv1
      have hpt1_zero : pt.1 = 0 := by
        have hmul0 : pt.1 * inner ℝ v₁ v₁ = 0 := by linarith
        exact (mul_eq_zero.mp hmul0).resolve_right (ne_of_gt hv₁_pos)
      have h_iv2 : inner ℝ (pt.1 • v₁ + pt.2 • v₂ + τ • u_q) v₂ = 0 := by
        rw [hd_zero, inner_zero_left]
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
        show inner ℝ v₁ v₂ = 0 by rw [real_inner_comm]; exact hv₂_v₁,
        show inner ℝ u_q v₂ = 0 by rw [real_inner_comm]; exact hv₂_u] at h_iv2
      have hpt2_zero : pt.2 = 0 := by
        have hmul0 : pt.2 * inner ℝ v₂ v₂ = 0 := by linarith
        exact (mul_eq_zero.mp hmul0).resolve_right (ne_of_gt hv₂_pos)
      exact hpt_ne (Prod.ext hpt1_zero hpt2_zero)

  have hRay : ∀ w : R3, w ≠ 0 → inner ℝ w u_q = 0 →
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ t : ℝ, φ (t * a, t * b) = q + t • w := by
    intro w hw_nz hw_u
    let a : ℝ := inner ℝ w v₁ / inner ℝ v₁ v₁
    let b : ℝ := inner ℝ w v₂ / inner ℝ v₂ v₂
    have huv₁ : inner ℝ u_q v₁ = 0 := by rw [real_inner_comm]; exact hv₁_u
    have hw_eq : w = a • v₁ + b • v₂ := by
      ext i
      have hid := hRayId u_q v₁ w i
      change (inner ℝ u_q u_q * inner ℝ v₁ v₁ - (inner ℝ u_q v₁) ^ 2) * w i =
        (inner ℝ v₁ v₁ * inner ℝ w u_q - inner ℝ u_q v₁ * inner ℝ w v₁) * u_q i +
        (inner ℝ u_q u_q * inner ℝ w v₁ - inner ℝ u_q v₁ * inner ℝ w u_q) * v₁ i +
        inner ℝ w v₂ * v₂ i at hid
      rw [huv₁, hw_u] at hid
      have hid' : inner ℝ v₂ v₂ * w i =
          (inner ℝ u_q u_q * inner ℝ w v₁) * v₁ i + inner ℝ w v₂ * v₂ i := by
        rw [hv₂_sq]; linarith
      have hv₂_ne : inner ℝ v₂ v₂ ≠ 0 := ne_of_gt hv₂_pos
      have ha_mul : inner ℝ v₁ v₁ * a = inner ℝ w v₁ :=
        mul_div_cancel₀ (inner ℝ w v₁) (ne_of_gt hv₁_pos)
      have hb_mul : inner ℝ v₂ v₂ * b = inner ℝ w v₂ :=
        mul_div_cancel₀ (inner ℝ w v₂) hv₂_ne
      change w i = a * v₁ i + b * v₂ i
      apply mul_left_cancel₀ hv₂_ne
      calc inner ℝ v₂ v₂ * w i
          = (inner ℝ u_q u_q * inner ℝ w v₁) * v₁ i + inner ℝ w v₂ * v₂ i := hid'
        _ = (inner ℝ u_q u_q * (inner ℝ v₁ v₁ * a)) * v₁ i + (inner ℝ v₂ v₂ * b) * v₂ i := by
            rw [ha_mul, hb_mul]
        _ = (inner ℝ u_q u_q * inner ℝ v₁ v₁) * (a * v₁ i) + inner ℝ v₂ v₂ * (b * v₂ i) := by ring
        _ = inner ℝ v₂ v₂ * (a * v₁ i + b * v₂ i) := by rw [← hv₂_sq]; ring
    have hab_nz : a ≠ 0 ∨ b ≠ 0 := by
      by_cases ha0 : a = 0
      · right
        intro hb0
        apply hw_nz
        rw [hw_eq, ha0, hb0, zero_smul, zero_smul, add_zero]
      · exact Or.inl ha0
    refine ⟨a, b, hab_nz, fun t => ?_⟩
    dsimp only [φ]
    rw [hw_eq, smul_add, mul_smul, mul_smul, add_assoc]

  let Z : Set R3 := (π_q ∘ φ) '' Sq
  refine ⟨Z, hPre_Sq.image (π_q ∘ φ) (hCont_π.comp hCont_φ).continuousOn, ?_, ?_⟩
  · rintro z ⟨pt, hpt, rfl⟩
    dsimp only [Function.comp_apply]
    let x : R3 := φ pt
    let τ_x : ℝ := (c_rad - ρ_init x) / α₀
    obtain ⟨hx_δ₂, hne_q⟩ := hSq_props pt hpt
    obtain ⟨hx_ρ, hπx_ρ⟩ := hBall_δ₂ x hx_δ₂
    have hx_inact : x ∈ Metric.ball q ρ_inact := Metric.ball_subset_ball hρ_le_inact hx_ρ
    have hπx_inact : x + τ_x • u_q ∈ Metric.ball q ρ_inact :=
      Metric.ball_subset_ball hρ_le_inact hπx_ρ
    obtain ⟨_, _, _, σ, r_aff, hx_σ, hEq_r⟩ := hBall_ρ x hx_ρ
    obtain ⟨hq_σ, hπx_σ⟩ := hCyl σ x τ_x hx_inact hπx_inact hx_σ
    have hπx_rad : ρ_init (π_q x) = c_rad := by
      change ρ_init (x + τ_x • u_q) = c_rad
      rw [hSlope σ r_aff hEq_r hq_σ x hx_σ τ_x hπx_σ]
      dsimp only [τ_x]
      rw [div_mul_cancel₀ _ (ne_of_gt hα₀)]
      ring
    obtain ⟨hπx_Y, hπx_x0, hπx_δ₁, _⟩ := hBall_ρ (π_q x) hπx_ρ
    have hπx_car : π_q x ∈ annSurfCarrier (starsTriList stars) := by
      rw [hCar_all]
      exact ⟨hπx_Y, hπx_x0, hπx_rad⟩
    exact ⟨⟨hπx_car, hπx_δ₁⟩, fun hEq => hne_q τ_x (Set.mem_singleton_iff.mp hEq)⟩
  · intro s hs hq_s
    let b_s : R3 := s.2.1
    obtain ⟨_, _, _, r_aff_s, hEq_rs, hStar_s⟩ := hStars_prop s hs
    have hPH_s_eq : {y : R3 | y ∈ polyCellSet (ch s.1) ∧
        inner ℝ (coreAffGrad r_aff_s) y = c_rad - r_aff_s 0} =
        annSurfCarrier (pullbackStarTris b_s s.2.2) := hStar_s.2.2.2.2.2.1
    have hSeg_star : segment ℝ q b_s ⊆ annSurfCarrier (pullbackStarTris b_s s.2.2) := by
      rcases List.mem_iff_getElem.mp hq_s with ⟨j, hj, hqj⟩
      let jf : Fin s.2.2.length := ⟨j, hj⟩
      let t_j : AnnTri3 :=
        (b_s, s.2.2[jf.val]'jf.isLt,
         s.2.2[(jf.val + 1) % s.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jf.isLt)))
      have ht_mem : t_j ∈ pullbackStarTris b_s s.2.2 :=
        List.mem_map_of_mem (List.mem_finRange jf)
      intro y hy
      refine ⟨t_j, ht_mem, ?_⟩
      refine (convex_convexHull ℝ ({t_j.1, t_j.2.1, t_j.2.2} : Set R3)).segment_subset ?_ ?_ hy
      · apply subset_convexHull ℝ
        dsimp only [t_j, jf]
        rw [hqj]
        simp
      · apply subset_convexHull ℝ
        dsimp only [t_j, b_s]
        simp
    have hSeg_props : ∀ y ∈ segment ℝ q b_s,
        y ∈ polyCellSet (ch s.1) ∧ ρ_init y = c_rad := by
      intro y hy
      have hy_star : y ∈ annSurfCarrier (pullbackStarTris b_s s.2.2) := hSeg_star hy
      have hy_PH : y ∈ {w : R3 | w ∈ polyCellSet (ch s.1) ∧
          inner ℝ (coreAffGrad r_aff_s) w = c_rad - r_aff_s 0} := by
        rwa [hPH_s_eq]
      have hy_all : y ∈ annSurfCarrier (starsTriList stars) := hSubStarCar s hs hy_star
      rw [hCar_all] at hy_all
      exact ⟨hy_PH.1, hy_all.2.2⟩
    have hq_ch_s : q ∈ polyCellSet (ch s.1) := (hSeg_props q (left_mem_segment ℝ q b_s)).1
    obtain ⟨hbs_ch_s, hbs_rad⟩ := hSeg_props b_s (right_mem_segment ℝ q b_s)

    let lam_s : ℝ := inner ℝ (b_s - q) u_q / inner ℝ u_q u_q
    let w_s : R3 := (b_s - q) - lam_s • u_q
    have hw_ortho : inner ℝ w_s u_q = 0 := by
      dsimp only [w_s, lam_s]
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        div_mul_cancel₀ _ (ne_of_gt hu_pos), sub_self]
    have hw_nz : w_s ≠ 0 := by
      intro hw0
      have hb_sub : b_s - q = lam_s • u_q := sub_eq_zero.mp hw0
      have hb_eq : q + lam_s • u_q = b_s := by
        calc q + lam_s • u_q = q + (b_s - q) := by rw [← hb_sub]
          _ = b_s := by abel
      have hqlam_ch : q + lam_s • u_q ∈ polyCellSet (ch s.1) := by
        rw [hb_eq]; exact hbs_ch_s
      have hslp := hSlope s.1 r_aff_s hEq_rs hq_ch_s q hq_ch_s lam_s hqlam_ch
      rw [hb_eq, hbs_rad, hq_rad] at hslp
      have hlam0 : lam_s = 0 :=
        (mul_eq_zero.mp (show lam_s * α₀ = 0 by linarith)).resolve_right (ne_of_gt hα₀)
      have hbs_eq_q : s.2.1 = q := by
        change b_s = q
        rw [← hb_eq, hlam0, zero_smul, add_zero]
      exact hCent_disj s hs s hs q hq_s hbs_eq_q

    obtain ⟨a_s, b_s', hab_nz, hφ_ray⟩ := hRay w_s hw_nz hw_ortho
    have hden_ab : 0 < |a_s| + |b_s'| + 1 := by linarith [abs_nonneg a_s, abs_nonneg b_s']
    have hden_bw : 0 < ‖b_s - q‖ + ‖w_s‖ + 1 := by linarith [norm_nonneg (b_s - q), norm_nonneg w_s]
    let t : ℝ := min (1 / 2) (min (r₂ / (|a_s| + |b_s'| + 1)) (ρ / (‖b_s - q‖ + ‖w_s‖ + 1)))
    have ht_pos : 0 < t :=
      lt_min (by norm_num) (lt_min (div_pos hr₂ hden_ab) (div_pos hρ_pos hden_bw))
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_ab : t ≤ r₂ / (|a_s| + |b_s'| + 1) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have ht_bw : t ≤ ρ / (‖b_s - q‖ + ‖w_s‖ + 1) :=
      le_trans (min_le_right _ _) (min_le_right _ _)

    let pt_s : ℝ × ℝ := (t * a_s, t * b_s')
    have hpt_s : pt_s ∈ Sq := by
      have hprod_r₂ : t * (|a_s| + |b_s'| + 1) ≤ r₂ := by
        have hmul := mul_le_mul_of_nonneg_right ht_ab (le_of_lt hden_ab)
        rwa [div_mul_cancel₀ _ (ne_of_gt hden_ab)] at hmul
      refine ⟨?_, ?_, ?_⟩
      · change |t * a_s| < r₂
        rw [abs_mul, abs_of_pos ht_pos]
        nlinarith [abs_nonneg b_s']
      · change |t * b_s'| < r₂
        rw [abs_mul, abs_of_pos ht_pos]
        nlinarith [abs_nonneg a_s]
      · intro hz
        have ha0 : a_s = 0 :=
          (mul_eq_zero.mp (congrArg Prod.fst hz)).resolve_left (ne_of_gt ht_pos)
        have hb0 : b_s' = 0 :=
          (mul_eq_zero.mp (congrArg Prod.snd hz)).resolve_left (ne_of_gt ht_pos)
        rcases hab_nz with hna | hnb
        · exact hna ha0
        · exact hnb hb0

    let y_t : R3 := (1 - t) • q + t • b_s
    have hy_seg : y_t ∈ segment ℝ q b_s :=
      ⟨1 - t, t, by linarith, le_of_lt ht_pos, by ring, rfl⟩
    have hy_star : y_t ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) := hSeg_star hy_seg
    obtain ⟨hy_ch, hy_rad⟩ := hSeg_props y_t hy_seg
    have hy_eq : y_t = q + t • (b_s - q) := by
      dsimp only [y_t]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hy_inact : y_t ∈ Metric.ball q ρ_inact := by
      rw [Metric.mem_ball, dist_eq_norm, hy_eq, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht_pos]
      have hprod_ρ : t * (‖b_s - q‖ + ‖w_s‖ + 1) ≤ ρ := by
        have hmul := mul_le_mul_of_nonneg_right ht_bw (le_of_lt hden_bw)
        rwa [div_mul_cancel₀ _ (ne_of_gt hden_bw)] at hmul
      nlinarith [norm_nonneg w_s, hρ_le_inact]

    have hφ_inact : φ pt_s ∈ Metric.ball q ρ_inact :=
      Metric.ball_subset_ball hρ_le_inact (hBall_δ₂ (φ pt_s) (hSq_props pt_s hpt_s).1).1
    have hφ_shift_y : y_t + (-(t * lam_s)) • u_q = φ pt_s := by
      dsimp only [pt_s]
      rw [hφ_ray t, hy_eq]
      dsimp only [w_s]
      simp only [smul_sub, smul_smul, neg_smul]
      abel
    have hφ_plus_y : φ pt_s + (t * lam_s) • u_q = y_t := by
      rw [← hφ_shift_y, neg_smul]
      abel
    have hφ_ch : φ pt_s ∈ polyCellSet (ch s.1) := by
      rw [← hφ_shift_y]
      exact (hCyl s.1 y_t (-(t * lam_s)) hy_inact (by rwa [hφ_shift_y]) hy_ch).2
    have hτ_eq : (c_rad - ρ_init (φ pt_s)) / α₀ = t * lam_s := by
      have hslp := hSlope s.1 r_aff_s hEq_rs hq_ch_s (φ pt_s) hφ_ch (t * lam_s)
        (by rwa [hφ_plus_y])
      rw [hφ_plus_y, hy_rad] at hslp
      have hmul : (t * lam_s) * α₀ = c_rad - ρ_init (φ pt_s) := by linarith
      exact ((eq_div_iff (ne_of_gt hα₀)).mpr hmul).symm
    have hπφ_eq : (π_q ∘ φ) pt_s = y_t := by
      dsimp only [Function.comp_apply, π_q]
      rw [hτ_eq, hφ_plus_y]
    exact ⟨y_t, ⟨pt_s, hpt_s, hπφ_eq⟩, hy_star⟩


theorem core_tube_seam_bdry_vertex_punctured_witness (h_tilde Φ_init : R3 → R3) (Y_m : Set R3)
    (c_slice δ_col : ℝ) (p : ℝ × ℝ) (c_rad : ℝ)
    (q : R3) (δ₁ : ℝ)
    (hCont_ht : Continuous h_tilde)
    (hCont_Φ : Continuous Φ_init)
    (hδ_col : 0 < δ_col)
    (hc_slice : δ_col ≤ c_slice)
    (hc_rad : 0 < c_rad)
    (hCol_to_S : ∀ x : R3,
      c_slice - δ_col ≤ |x 0| → |x 0| ≤ c_slice →
      max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad →
      h_tilde x ∈ Y_m ∧ Φ_init (h_tilde x) = x)
    (hCol_from_S : ∀ z ∈ {w : R3 | w ∈ Y_m ∧ |Φ_init w 0| ≤ c_slice ∧
        max (|Φ_init w 1 - p.1|) (|Φ_init w 2 - p.2|) = c_rad},
      c_slice - δ_col ≤ |Φ_init z 0| → h_tilde (Φ_init z) = z)
    (hq_S : q ∈ {w : R3 | w ∈ Y_m ∧ |Φ_init w 0| ≤ c_slice ∧
      max (|Φ_init w 1 - p.1|) (|Φ_init w 2 - p.2|) = c_rad})
    (hq_bdry : |Φ_init q 0| = c_slice)
    (hδ₁ : 0 < δ₁) :
    let S_core : Set R3 := {w : R3 | w ∈ Y_m ∧ |Φ_init w 0| ≤ c_slice ∧
      max (|Φ_init w 1 - p.1|) (|Φ_init w 2 - p.2|) = c_rad}
    ∃ Z : Set R3,
      IsPreconnected Z ∧
      Z ⊆ (S_core ∩ Metric.ball q δ₁) \ {q} ∧
      (∀ b : R3, b ≠ q → segment ℝ q b ⊆ S_core → (Z ∩ segment ℝ q b).Nonempty) :=
by
  classical
  dsimp only
  let S_core : Set R3 := {w : R3 | w ∈ Y_m ∧ |Φ_init w 0| ≤ c_slice ∧
    max (|Φ_init w 1 - p.1|) (|Φ_init w 2 - p.2|) = c_rad}
  let x_q : R3 := Φ_init q
  have hc_slice_pos : 0 < c_slice := lt_of_lt_of_le hδ_col hc_slice
  have hxq_bdry : |x_q 0| = c_slice := hq_bdry
  have hxq_rad : max (|x_q 1 - p.1|) (|x_q 2 - p.2|) = c_rad := hq_S.2.2
  have hht_xq : h_tilde x_q = q :=
    hCol_from_S q hq_S (by rw [hq_bdry]; linarith)
  let ε_end : ℝ := if 0 ≤ x_q 0 then 1 else -1
  have hε_props : x_q 0 = ε_end * c_slice ∧ |ε_end| = 1 := by
    dsimp only [ε_end]
    split_ifs with h0
    · have habs : |x_q 0| = x_q 0 := abs_of_nonneg h0
      refine ⟨by linarith [hxq_bdry], by norm_num⟩
    · have habs : |x_q 0| = -x_q 0 := abs_of_neg (not_le.mp h0)
      refine ⟨by linarith [hxq_bdry], by norm_num⟩
  have hxq0_eq : x_q 0 = ε_end * c_slice := hε_props.1
  have hε_abs : |ε_end| = 1 := hε_props.2

  
  obtain ⟨δ_raw, hδ_raw, hBall_ht⟩ :=
    Metric.continuousAt_iff.mp hCont_ht.continuousAt δ₁ hδ₁
  let g : ℝ → ℝ := fun d => if 0 < d then d / 2 else c_rad
  have hgap_pos : ∀ d : ℝ, 0 < g d := by
    intro d
    dsimp only [g]
    split_ifs with hd
    · linarith
    · exact hc_rad
  have hgap_zero : ∀ d s : ℝ, 0 ≤ d → d ≤ s → s ≤ g d → d = 0 := by
    intro d s hd0 hds hsg
    dsimp only [g] at hsg
    split_ifs at hsg with hd_pos
    · linarith
    · linarith
  let d_E : ℝ := |(x_q 1 - p.1) - c_rad|
  let d_W : ℝ := |(x_q 1 - p.1) + c_rad|
  let d_N : ℝ := |(x_q 2 - p.2) - c_rad|
  let d_S : ℝ := |(x_q 2 - p.2) + c_rad|
  let r_gap : ℝ := min (min (g d_E) (g d_W)) (min (g d_N) (g d_S))
  have hr_gap_pos : 0 < r_gap :=
    lt_min (lt_min (hgap_pos d_E) (hgap_pos d_W)) (lt_min (hgap_pos d_N) (hgap_pos d_S))
  let r : ℝ := min (δ_col / 2) (min r_gap (δ_raw / 3))
  have hr_pos : 0 < r :=
    lt_min (by linarith) (lt_min hr_gap_pos (by linarith))
  have hr_le_col : r ≤ δ_col / 2 := min_le_left _ _
  have hr_le_gap : r ≤ r_gap := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_le_raw : r ≤ δ_raw / 3 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hr_lt_cslice : r < c_slice := by linarith
  have hr_le_gE : r ≤ g d_E :=
    le_trans hr_le_gap (le_trans (min_le_left _ _) (min_le_left _ _))
  have hr_le_gW : r ≤ g d_W :=
    le_trans hr_le_gap (le_trans (min_le_left _ _) (min_le_right _ _))
  have hr_le_gN : r ≤ g d_N :=
    le_trans hr_le_gap (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr_le_gS : r ≤ g d_S :=
    le_trans hr_le_gap (le_trans (min_le_right _ _) (min_le_right _ _))

  
  let U : Set R3 := {x : R3 | |x 0| ≤ c_slice ∧ (∀ i : Fin 3, |x i - x_q i| ≤ r) ∧
    max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad ∧ x ≠ x_q}
  let x_star : R3 := WithLp.toLp 2 (fun i : Fin 3 =>
    if i.val = 0 then x_q 0 - ε_end * r else x_q i)
  have hx_star0 : x_star 0 = x_q 0 - ε_end * r := rfl
  have hx_star1 : x_star 1 = x_q 1 := rfl
  have hx_star2 : x_star 2 = x_q 2 := rfl
  have hx_star0_abs : |x_star 0| = c_slice - r := by
    rw [hx_star0, hxq0_eq, show ε_end * c_slice - ε_end * r = ε_end * (c_slice - r) by ring,
      abs_mul, hε_abs, one_mul, abs_of_pos (by linarith)]
  have hx_star_box : ∀ i : Fin 3, |x_star i - x_q i| ≤ r := by
    intro i
    fin_cases i
    · change |x_star 0 - x_q 0| ≤ r
      rw [hx_star0, show x_q 0 - ε_end * r - x_q 0 = -(ε_end * r) by ring,
        abs_neg, abs_mul, hε_abs, one_mul, abs_of_pos hr_pos]
    · change |x_star 1 - x_q 1| ≤ r
      rw [hx_star1, sub_self, abs_zero]
      exact le_of_lt hr_pos
    · change |x_star 2 - x_q 2| ≤ r
      rw [hx_star2, sub_self, abs_zero]
      exact le_of_lt hr_pos

  have hSeg_sub_U : ∀ x ∈ U, segment ℝ x_star x ⊆ U := by
    rintro x ⟨hx0_le, hx_box, hx_rad, hx_ne⟩ y ⟨a, b, ha, hb, hab, rfl⟩
    have hy_coord : ∀ i : Fin 3, (a • x_star + b • x) i = a * x_star i + b * x i :=
      fun _ => rfl
    have hy0_bound : |(a • x_star + b • x) 0| ≤ c_slice - a * r := by
      rw [hy_coord 0]
      calc |a * x_star 0 + b * x 0|
          ≤ |a * x_star 0| + |b * x 0| := abs_add_le _ _
        _ = a * |x_star 0| + b * |x 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (c_slice - r) + b * c_slice := by
            rw [hx_star0_abs]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx0_le hb)
        _ = (a + b) * c_slice - a * r := by ring
        _ = c_slice - a * r := by rw [hab, one_mul]
    have hy0_le : |(a • x_star + b • x) 0| ≤ c_slice := by
      have har : 0 ≤ a * r := mul_nonneg ha (le_of_lt hr_pos)
      linarith
    have hy_ne : a • x_star + b • x ≠ x_q := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hx_ne
      · intro hEq
        have har : 0 < a * r := mul_pos ha_pos hr_pos
        have hlt : |(a • x_star + b • x) 0| < c_slice := by linarith
        rw [hEq, hxq_bdry] at hlt
        linarith
    have hy_box : ∀ i : Fin 3, |(a • x_star + b • x) i - x_q i| ≤ r := by
      intro i
      rw [hy_coord i]
      have hdiff : a * x_star i + b * x i - x_q i =
          a * (x_star i - x_q i) + b * (x i - x_q i) := by
        calc a * x_star i + b * x i - x_q i
            = a * x_star i + b * x i - (a + b) * x_q i := by rw [hab, one_mul]
          _ = a * (x_star i - x_q i) + b * (x i - x_q i) := by ring
      rw [hdiff]
      calc |a * (x_star i - x_q i) + b * (x i - x_q i)|
          ≤ |a * (x_star i - x_q i)| + |b * (x i - x_q i)| := abs_add_le _ _
        _ = a * |x_star i - x_q i| + b * |x i - x_q i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * r + b * r :=
            add_le_add (mul_le_mul_of_nonneg_left (hx_star_box i) ha)
              (mul_le_mul_of_nonneg_left (hx_box i) hb)
        _ = (a + b) * r := by ring
        _ = r := by rw [hab, one_mul]
    have hy_rad_le :
        max (|(a • x_star + b • x) 1 - p.1|) (|(a • x_star + b • x) 2 - p.2|) ≤ c_rad := by
      have hxq1_le : |x_q 1 - p.1| ≤ c_rad := by rw [← hxq_rad]; exact le_max_left _ _
      have hxq2_le : |x_q 2 - p.2| ≤ c_rad := by rw [← hxq_rad]; exact le_max_right _ _
      have hx1_le : |x 1 - p.1| ≤ c_rad := by rw [← hx_rad]; exact le_max_left _ _
      have hx2_le : |x 2 - p.2| ≤ c_rad := by rw [← hx_rad]; exact le_max_right _ _
      refine max_le ?_ ?_
      · rw [hy_coord 1, hx_star1]
        have h1 : a * x_q 1 + b * x 1 - p.1 = a * (x_q 1 - p.1) + b * (x 1 - p.1) := by
          calc a * x_q 1 + b * x 1 - p.1
              = a * x_q 1 + b * x 1 - (a + b) * p.1 := by rw [hab, one_mul]
            _ = a * (x_q 1 - p.1) + b * (x 1 - p.1) := by ring
        rw [h1]
        calc |a * (x_q 1 - p.1) + b * (x 1 - p.1)|
            ≤ |a * (x_q 1 - p.1)| + |b * (x 1 - p.1)| := abs_add_le _ _
          _ = a * |x_q 1 - p.1| + b * |x 1 - p.1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * c_rad + b * c_rad :=
              add_le_add (mul_le_mul_of_nonneg_left hxq1_le ha)
                (mul_le_mul_of_nonneg_left hx1_le hb)
          _ = (a + b) * c_rad := by ring
          _ = c_rad := by rw [hab, one_mul]
      · rw [hy_coord 2, hx_star2]
        have h2 : a * x_q 2 + b * x 2 - p.2 = a * (x_q 2 - p.2) + b * (x 2 - p.2) := by
          calc a * x_q 2 + b * x 2 - p.2
              = a * x_q 2 + b * x 2 - (a + b) * p.2 := by rw [hab, one_mul]
            _ = a * (x_q 2 - p.2) + b * (x 2 - p.2) := by ring
        rw [h2]
        calc |a * (x_q 2 - p.2) + b * (x 2 - p.2)|
            ≤ |a * (x_q 2 - p.2)| + |b * (x 2 - p.2)| := abs_add_le _ _
          _ = a * |x_q 2 - p.2| + b * |x 2 - p.2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * c_rad + b * c_rad :=
              add_le_add (mul_le_mul_of_nonneg_left hxq2_le ha)
                (mul_le_mul_of_nonneg_left hx2_le hb)
          _ = (a + b) * c_rad := by ring
          _ = c_rad := by rw [hab, one_mul]
    have hy_rad_ge :
        c_rad ≤ max (|(a • x_star + b • x) 1 - p.1|) (|(a • x_star + b • x) 2 - p.2|) := by
      rcases max_choice (|x 1 - p.1|) (|x 2 - p.2|) with hm1 | hm2
      · have hx1_abs : |x 1 - p.1| = c_rad := hm1.symm.trans hx_rad
        rcases (abs_eq (le_of_lt hc_rad)).mp hx1_abs with hx1_pos | hx1_neg
        · have hdE_eq : d_E = |x 1 - x_q 1| := by
            dsimp only [d_E]
            rw [← hx1_pos, show (x_q 1 - p.1) - (x 1 - p.1) = x_q 1 - x 1 by ring, abs_sub_comm]
          have hdE_zero : d_E = 0 :=
            hgap_zero d_E r (abs_nonneg _) (hdE_eq ▸ hx_box 1) hr_le_gE
          have hxq1_eq : x_q 1 - p.1 = c_rad :=
            sub_eq_zero.mp (abs_eq_zero.mp hdE_zero)
          have hy1_eq : (a • x_star + b • x) 1 - p.1 = c_rad := by
            rw [hy_coord 1, hx_star1]
            calc a * x_q 1 + b * x 1 - p.1
                = a * x_q 1 + b * x 1 - (a + b) * p.1 := by rw [hab, one_mul]
              _ = a * (x_q 1 - p.1) + b * (x 1 - p.1) := by ring
              _ = a * c_rad + b * c_rad := by rw [hxq1_eq, hx1_pos]
              _ = (a + b) * c_rad := by ring
              _ = c_rad := by rw [hab, one_mul]
          refine le_trans ?_ (le_max_left _ _)
          rw [hy1_eq, abs_of_pos hc_rad]
        · have hdW_eq : d_W = |x 1 - x_q 1| := by
            dsimp only [d_W]
            have hc_eq : c_rad = -(x 1 - p.1) := by linarith
            rw [hc_eq, show (x_q 1 - p.1) + -(x 1 - p.1) = x_q 1 - x 1 by ring, abs_sub_comm]
          have hdW_zero : d_W = 0 :=
            hgap_zero d_W r (abs_nonneg _) (hdW_eq ▸ hx_box 1) hr_le_gW
          have hxq1_eq : x_q 1 - p.1 = -c_rad := by
            have h0 := add_eq_zero_iff_eq_neg.mp (abs_eq_zero.mp hdW_zero)
            exact h0
          have hy1_eq : (a • x_star + b • x) 1 - p.1 = -c_rad := by
            rw [hy_coord 1, hx_star1]
            calc a * x_q 1 + b * x 1 - p.1
                = a * x_q 1 + b * x 1 - (a + b) * p.1 := by rw [hab, one_mul]
              _ = a * (x_q 1 - p.1) + b * (x 1 - p.1) := by ring
              _ = a * (-c_rad) + b * (-c_rad) := by rw [hxq1_eq, hx1_neg]
              _ = (a + b) * (-c_rad) := by ring
              _ = -c_rad := by rw [hab, one_mul]
          refine le_trans ?_ (le_max_left _ _)
          rw [hy1_eq, abs_neg, abs_of_pos hc_rad]
      · have hx2_abs : |x 2 - p.2| = c_rad := hm2.symm.trans hx_rad
        rcases (abs_eq (le_of_lt hc_rad)).mp hx2_abs with hx2_pos | hx2_neg
        · have hdN_eq : d_N = |x 2 - x_q 2| := by
            dsimp only [d_N]
            rw [← hx2_pos, show (x_q 2 - p.2) - (x 2 - p.2) = x_q 2 - x 2 by ring, abs_sub_comm]
          have hdN_zero : d_N = 0 :=
            hgap_zero d_N r (abs_nonneg _) (hdN_eq ▸ hx_box 2) hr_le_gN
          have hxq2_eq : x_q 2 - p.2 = c_rad :=
            sub_eq_zero.mp (abs_eq_zero.mp hdN_zero)
          have hy2_eq : (a • x_star + b • x) 2 - p.2 = c_rad := by
            rw [hy_coord 2, hx_star2]
            calc a * x_q 2 + b * x 2 - p.2
                = a * x_q 2 + b * x 2 - (a + b) * p.2 := by rw [hab, one_mul]
              _ = a * (x_q 2 - p.2) + b * (x 2 - p.2) := by ring
              _ = a * c_rad + b * c_rad := by rw [hxq2_eq, hx2_pos]
              _ = (a + b) * c_rad := by ring
              _ = c_rad := by rw [hab, one_mul]
          refine le_trans ?_ (le_max_right _ _)
          rw [hy2_eq, abs_of_pos hc_rad]
        · have hdS_eq : d_S = |x 2 - x_q 2| := by
            dsimp only [d_S]
            have hc_eq : c_rad = -(x 2 - p.2) := by linarith
            rw [hc_eq, show (x_q 2 - p.2) + -(x 2 - p.2) = x_q 2 - x 2 by ring, abs_sub_comm]
          have hdS_zero : d_S = 0 :=
            hgap_zero d_S r (abs_nonneg _) (hdS_eq ▸ hx_box 2) hr_le_gS
          have hxq2_eq : x_q 2 - p.2 = -c_rad :=
            add_eq_zero_iff_eq_neg.mp (abs_eq_zero.mp hdS_zero)
          have hy2_eq : (a • x_star + b • x) 2 - p.2 = -c_rad := by
            rw [hy_coord 2, hx_star2]
            calc a * x_q 2 + b * x 2 - p.2
                = a * x_q 2 + b * x 2 - (a + b) * p.2 := by rw [hab, one_mul]
              _ = a * (x_q 2 - p.2) + b * (x 2 - p.2) := by ring
              _ = a * (-c_rad) + b * (-c_rad) := by rw [hxq2_eq, hx2_neg]
              _ = (a + b) * (-c_rad) := by ring
              _ = -c_rad := by rw [hab, one_mul]
          refine le_trans ?_ (le_max_right _ _)
          rw [hy2_eq, abs_neg, abs_of_pos hc_rad]
    exact ⟨hy0_le, hy_box, le_antisymm hy_rad_le hy_rad_ge, hy_ne⟩

  
  have hPre_U : IsPreconnected U := by
    refine isPreconnected_of_forall x_star (fun x hx => ?_)
    exact ⟨segment ℝ x_star x, hSeg_sub_U x hx,
      left_mem_segment ℝ x_star x, right_mem_segment ℝ x_star x,
      (convex_segment x_star x).isPreconnected⟩
  let Z : Set R3 := h_tilde '' U
  have hPre_Z : IsPreconnected Z :=
    hPre_U.image h_tilde hCont_ht.continuousOn

  
  have hSub_Z : Z ⊆ (S_core ∩ Metric.ball q δ₁) \ {q} := by
    rintro z ⟨x, ⟨hx0_le, hx_box, hx_rad, hx_ne⟩, rfl⟩
    have hx0_lo : c_slice - δ_col ≤ |x 0| := by
      have htri : c_slice ≤ |x 0| + |x 0 - x_q 0| := by
        calc c_slice = |x_q 0| := hxq_bdry.symm
          _ = |x 0 + (x_q 0 - x 0)| := by ring_nf
          _ ≤ |x 0| + |x_q 0 - x 0| := abs_add_le _ _
          _ = |x 0| + |x 0 - x_q 0| := by rw [abs_sub_comm]
      have hb0 := hx_box 0
      linarith
    obtain ⟨hht_Ym, hΦ_ht⟩ := hCol_to_S x hx0_lo hx0_le hx_rad
    have hmem_Score : h_tilde x ∈ S_core := by
      refine ⟨hht_Ym, ?_, ?_⟩
      · rw [hΦ_ht]; exact hx0_le
      · rw [hΦ_ht]; exact hx_rad
    have hne_q : h_tilde x ≠ q := by
      intro hEq
      have hx_eq : x = x_q := by
        calc x = Φ_init (h_tilde x) := hΦ_ht.symm
          _ = Φ_init q := congrArg Φ_init hEq
          _ = x_q := rfl
      exact hx_ne hx_eq
    have hmem_ball : h_tilde x ∈ Metric.ball q δ₁ := by
      let u : R3 := x - x_q
      have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ r ^ 2 := by
        intro i
        have hi : |u i| ≤ r := hx_box i
        have h0 : 0 ≤ |u i| := abs_nonneg _
        nlinarith
      have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsq0 := hsq 0
      have hsq1 := hsq 1
      have hsq2 := hsq 2
      have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
      have hu_lt : ‖u‖ < δ_raw := by nlinarith
      have hdist_x : dist x x_q < δ_raw := by
        rwa [dist_eq_norm]
      have hdist_ht : dist (h_tilde x) (h_tilde x_q) < δ₁ := hBall_ht hdist_x
      rw [hht_xq] at hdist_ht
      exact Metric.mem_ball.mpr hdist_ht
    exact ⟨⟨hmem_Score, hmem_ball⟩, hne_q⟩

  
  have hHit : ∀ b : R3, b ≠ q → segment ℝ q b ⊆ S_core → (Z ∩ segment ℝ q b).Nonempty := by
    intro b hbq hseg_sub
    obtain ⟨δ_Φ, hδ_Φ, hBall_Φ⟩ :=
      Metric.continuousAt_iff.mp hCont_Φ.continuousAt r hr_pos
    let denom : ℝ := 2 * (‖b - q‖ + 1)
    have hdenom_pos : 0 < denom := by
      dsimp only [denom]
      linarith [norm_nonneg (b - q)]
    let t : ℝ := min 1 (δ_Φ / denom)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ_Φ hdenom_pos)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ δ_Φ / denom := min_le_right _ _
    let z_t : R3 := (1 - t) • q + t • b
    have hzt_seg : z_t ∈ segment ℝ q b :=
      ⟨1 - t, t, by linarith, le_of_lt ht_pos, by ring, rfl⟩
    have hzt_Score : z_t ∈ S_core := hseg_sub hzt_seg
    have hzt_diff : z_t - q = t • (b - q) := by
      dsimp only [z_t]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hzt_ne_q : z_t ≠ q := by
      intro hEq
      have hzero : t • (b - q) = 0 := by rw [← hzt_diff, sub_eq_zero.mpr hEq]
      rcases smul_eq_zero.mp hzero with ht0 | hbq0
      · exact (ne_of_gt ht_pos) ht0
      · exact hbq (sub_eq_zero.mp hbq0)
    have hdist_zt : dist z_t q < δ_Φ := by
      rw [dist_eq_norm, hzt_diff, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      have hmul_le : t * denom ≤ δ_Φ := (le_div_iff₀ hdenom_pos).mp ht_le_div
      dsimp only [denom] at hmul_le
      nlinarith [norm_nonneg (b - q)]
    let x_t : R3 := Φ_init z_t
    have hdist_xt : dist x_t x_q < r := hBall_Φ hdist_zt
    have hnorm_xt : ‖x_t - x_q‖ < r := by rwa [← dist_eq_norm]
    have hxt_box : ∀ i : Fin 3, |x_t i - x_q i| ≤ r := by
      intro i
      have hcoord : |(x_t - x_q) i| ≤ ‖x_t - x_q‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x_t - x_q) i
      exact le_of_lt (lt_of_le_of_lt hcoord hnorm_xt)
    have hxt0_lo : c_slice - δ_col ≤ |x_t 0| := by
      have htri : c_slice ≤ |x_t 0| + |x_t 0 - x_q 0| := by
        calc c_slice = |x_q 0| := hxq_bdry.symm
          _ = |x_t 0 + (x_q 0 - x_t 0)| := by ring_nf
          _ ≤ |x_t 0| + |x_q 0 - x_t 0| := abs_add_le _ _
          _ = |x_t 0| + |x_t 0 - x_q 0| := by rw [abs_sub_comm]
      have hb0 := hxt_box 0
      linarith
    have hht_xt : h_tilde x_t = z_t := hCol_from_S z_t hzt_Score hxt0_lo
    have hxt_ne_xq : x_t ≠ x_q := by
      intro hEq
      have hzt_eq : z_t = q := by
        calc z_t = h_tilde x_t := hht_xt.symm
          _ = h_tilde x_q := congrArg h_tilde hEq
          _ = q := hht_xq
      exact hzt_ne_q hzt_eq
    have hxt_U : x_t ∈ U :=
      ⟨hzt_Score.2.1, hxt_box, hzt_Score.2.2, hxt_ne_xq⟩
    exact ⟨z_t, ⟨x_t, hxt_U, hht_xt⟩, hzt_seg⟩

  exact ⟨Z, hPre_Z, hSub_Z, hHit⟩


theorem core_tube_seam_bdry_carrier_eq (h_tilde Φ_init : R3 → R3) (Y_m : Set R3)
    (c_slice c_rad : ℝ) (p : ℝ × ℝ)
    (K : List AnnTri3)
    (hCont_ht : Continuous h_tilde)
    (hInj_ht : Function.Injective h_tilde)
    (hc_slice_pos : 0 < c_slice)
    (hc_rad_pos : 0 < c_rad)
    (hSeam_to_S : ∀ x : R3, |x 0| = c_slice →
      max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad →
      h_tilde x ∈ Y_m ∧ Φ_init (h_tilde x) = x)
    (hSeam_from_S : ∀ z ∈ Y_m, |Φ_init z 0| = c_slice →
      max (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|) = c_rad →
      h_tilde (Φ_init z) = z)
    (hCarrier : annSurfCarrier K =
      {z : R3 | z ∈ Y_m ∧ |Φ_init z 0| ≤ c_slice ∧
        max (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|) = c_rad})
    (hTris : ∀ t ∈ K,
      |Φ_init t.1 0| < c_slice ∧
      (∃ B_t : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_init B_t (annTriSet t)) ∧
      (t.2.1, t.1) ∈ annDirEdges K ∧
      (t.1, t.2.2) ∈ annDirEdges K ∧
      ((t.2.2, t.2.1) ∈ annDirEdges K ↔
        |Φ_init ((1 / 2 : ℝ) • (t.2.1 + t.2.2)) 0| < c_slice)) :
    annBdryCarrier K =
      (h_tilde '' {x : R3 | x 0 = c_slice ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}) ∪
      (h_tilde '' {x : R3 | x 0 = -c_slice ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}) :=
by
  classical
  have hTri_v0 : ∀ t : AnnTri3, t.1 ∈ annTriSet t := fun t =>
    subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp)
  have hTri_v1 : ∀ t : AnnTri3, t.2.1 ∈ annTriSet t := fun t =>
    subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp)
  have hTri_v2 : ∀ t : AnnTri3, t.2.2 ∈ annTriSet t := fun t =>
    subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp)
  have hTri_seg : ∀ t : AnnTri3, segment ℝ t.2.1 t.2.2 ⊆ annTriSet t := fun t =>
    (convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)).segment_subset (hTri_v1 t) (hTri_v2 t)
  have hTri_mid : ∀ t : AnnTri3, (1 / 2 : ℝ) • (t.2.1 + t.2.2) ∈ annTriSet t := by
    intro t
    apply hTri_seg t
    rw [segment_eq_image]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12, ← smul_add]
  have hTriBary : ∀ (t : AnnTri3) (z : R3), z ∈ annTriSet t →
      ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        z = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := by
    intro t
    let C : Set R3 := {y : R3 | ∃ w₀ w₁ w₂ : ℝ,
      0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      y = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2}
    change annTriSet t ⊆ C
    refine convexHull_min ?_ ?_
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · intro x hx y hy a b ha hb hab
      rcases hx with ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, husum, rfl⟩
      rcases hy with ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvsum, rfl⟩
      refine ⟨a * u₀ + b * v₀, a * u₁ + b * v₁, a * u₂ + b * v₂,
        add_nonneg (mul_nonneg ha hu₀) (mul_nonneg hb hv₀),
        add_nonneg (mul_nonneg ha hu₁) (mul_nonneg hb hv₁),
        add_nonneg (mul_nonneg ha hu₂) (mul_nonneg hb hv₂),
        by nlinarith, ?_⟩
      simp only [smul_add, add_smul, mul_smul]
      abel
  have hAff_decomp : ∀ (B : R3 →ᵃ[ℝ] R3) (v : R3), B v = B.linear v + B 0 := by
    intro B v
    simpa only [vadd_eq_add, add_zero] using B.map_vadd (0 : R3) v
  have hAff2 : ∀ (B : R3 →ᵃ[ℝ] R3) (u v : R3) (a b : ℝ), a + b = 1 →
      B (a • u + b • v) = a • B u + b • B v := by
    intro B u v a b hab
    calc B (a • u + b • v)
        = B.linear (a • u + b • v) + (1 : ℝ) • B 0 := by
            rw [hAff_decomp, one_smul]
      _ = a • B.linear u + b • B.linear v + (a + b) • B 0 := by
            rw [map_add, map_smul, map_smul, ← hab]
      _ = a • (B.linear u + B 0) + b • (B.linear v + B 0) := by
            simp only [add_smul, smul_add]
            abel
      _ = a • B u + b • B v := by
            rw [← hAff_decomp, ← hAff_decomp]
  have hAff3 : ∀ (B : R3 →ᵃ[ℝ] R3) (u v w : R3) (w₀ w₁ w₂ : ℝ), w₀ + w₁ + w₂ = 1 →
      B (w₀ • u + w₁ • v + w₂ • w) = w₀ • B u + w₁ • B v + w₂ • B w := by
    intro B u v w w₀ w₁ w₂ hw
    calc B (w₀ • u + w₁ • v + w₂ • w)
        = B.linear (w₀ • u + w₁ • v + w₂ • w) + (1 : ℝ) • B 0 := by
            rw [hAff_decomp, one_smul]
      _ = w₀ • B.linear u + w₁ • B.linear v + w₂ • B.linear w + (w₀ + w₁ + w₂) • B 0 := by
            rw [map_add, map_add, map_smul, map_smul, map_smul, ← hw]
      _ = w₀ • (B.linear u + B 0) + w₁ • (B.linear v + B 0) + w₂ • (B.linear w + B 0) := by
            simp only [add_smul, smul_add]
            abel
      _ = w₀ • B u + w₁ • B v + w₂ • B w := by
            rw [← hAff_decomp, ← hAff_decomp, ← hAff_decomp]
  have hCarMem : ∀ t ∈ K, ∀ y ∈ annTriSet t,
      y ∈ Y_m ∧ |Φ_init y 0| ≤ c_slice ∧
        max (|Φ_init y 1 - p.1|) (|Φ_init y 2 - p.2|) = c_rad := by
    intro t ht y hy
    have hy_car : y ∈ annSurfCarrier K := ⟨t, ht, hy⟩
    rwa [hCarrier] at hy_car
  let S_pos : Set R3 :=
    h_tilde '' {x : R3 | x 0 = c_slice ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}
  let S_neg : Set R3 :=
    h_tilde '' {x : R3 | x 0 = -c_slice ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}
  have hFwd : annBdryCarrier K ⊆ S_pos ∪ S_neg := by
    rintro z ⟨e, he_bdry, hz_seg⟩
    have he_pair := List.mem_filter.mp he_bdry
    have he_dir : e ∈ annDirEdges K := he_pair.1
    have he_rev_not : (e.2, e.1) ∉ annDirEdges K :=
      @of_decide_eq_true _ (Classical.propDecidable _) he_pair.2
    rcases List.mem_flatMap.mp he_dir with ⟨t, ht, he_in⟩
    obtain ⟨_, ⟨B_t, hBt⟩, hSpoke1, hSpoke2, hMidIff⟩ := hTris t ht
    have he_eq : e = (t.2.1, t.2.2) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
      rcases he_in with rfl | rfl | rfl
      · exfalso; exact he_rev_not hSpoke1
      · rfl
      · exfalso; exact he_rev_not hSpoke2
    subst he_eq
    let m : R3 := (1 / 2 : ℝ) • (t.2.1 + t.2.2)
    have hm_not_lt : ¬ |Φ_init m 0| < c_slice := fun hlt => he_rev_not (hMidIff.mpr hlt)
    have hm_ge : c_slice ≤ |Φ_init m 0| := not_lt.mp hm_not_lt
    have hm_car := hCarMem t ht m (hTri_mid t)
    have hm_abs : |Φ_init m 0| = c_slice := le_antisymm hm_car.2.1 hm_ge
    have hv1_car := hCarMem t ht t.2.1 (hTri_v1 t)
    have hv2_car := hCarMem t ht t.2.2 (hTri_v2 t)
    have hz_tri : z ∈ annTriSet t := hTri_seg t hz_seg
    have hz_car := hCarMem t ht z hz_tri
    have hm_val : Φ_init m 0 = (1 / 2 : ℝ) * Φ_init t.2.1 0 + (1 / 2 : ℝ) * Φ_init t.2.2 0 := by
      calc Φ_init m 0
          = B_t ((1 / 2 : ℝ) • t.2.1 + (1 / 2 : ℝ) • t.2.2) 0 := by
              rw [hBt (hTri_mid t), smul_add]
        _ = ((1 / 2 : ℝ) • B_t t.2.1 + (1 / 2 : ℝ) • B_t t.2.2) 0 := by
              rw [hAff2 B_t t.2.1 t.2.2 (1 / 2) (1 / 2) (by norm_num)]
        _ = (1 / 2 : ℝ) * B_t t.2.1 0 + (1 / 2 : ℝ) * B_t t.2.2 0 := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        _ = (1 / 2 : ℝ) * Φ_init t.2.1 0 + (1 / 2 : ℝ) * Φ_init t.2.2 0 := by
              rw [← hBt (hTri_v1 t), ← hBt (hTri_v2 t)]
    rw [segment_eq_image] at hz_seg
    rcases hz_seg with ⟨θ, _, hz_eq⟩
    dsimp only at hz_eq
    have hz_val : Φ_init z 0 = (1 - θ) * Φ_init t.2.1 0 + θ * Φ_init t.2.2 0 := by
      calc Φ_init z 0
          = B_t ((1 - θ) • t.2.1 + θ • t.2.2) 0 := by
              rw [hBt hz_tri, ← hz_eq]
        _ = ((1 - θ) • B_t t.2.1 + θ • B_t t.2.2) 0 := by
              rw [hAff2 B_t t.2.1 t.2.2 (1 - θ) θ (by ring)]
        _ = (1 - θ) * B_t t.2.1 0 + θ * B_t t.2.2 0 := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        _ = (1 - θ) * Φ_init t.2.1 0 + θ * Φ_init t.2.2 0 := by
              rw [← hBt (hTri_v1 t), ← hBt (hTri_v2 t)]
    rcases abs_le.mp hv1_car.2.1 with ⟨hv1_lo, hv1_hi⟩
    rcases abs_le.mp hv2_car.2.1 with ⟨hv2_lo, hv2_hi⟩
    rcases (abs_eq (le_of_lt hc_slice_pos)).mp hm_abs with hm_pos | hm_neg
    · have hv1_eq : Φ_init t.2.1 0 = c_slice := by linarith
      have hv2_eq : Φ_init t.2.2 0 = c_slice := by linarith
      have hz0_eq : Φ_init z 0 = c_slice := by
        rw [hz_val, hv1_eq, hv2_eq]
        ring
      have hz0_abs : |Φ_init z 0| = c_slice := by
        rw [hz0_eq, abs_of_pos hc_slice_pos]
      have h_ht : h_tilde (Φ_init z) = z :=
        hSeam_from_S z hz_car.1 hz0_abs hz_car.2.2
      exact Or.inl ⟨Φ_init z, ⟨hz0_eq, hz_car.2.2⟩, h_ht⟩
    · have hv1_eq : Φ_init t.2.1 0 = -c_slice := by linarith
      have hv2_eq : Φ_init t.2.2 0 = -c_slice := by linarith
      have hz0_eq : Φ_init z 0 = -c_slice := by
        rw [hz_val, hv1_eq, hv2_eq]
        ring
      have hz0_abs : |Φ_init z 0| = c_slice := by
        rw [hz0_eq, abs_neg, abs_of_pos hc_slice_pos]
      have h_ht : h_tilde (Φ_init z) = z :=
        hSeam_from_S z hz_car.1 hz0_abs hz_car.2.2
      exact Or.inr ⟨Φ_init z, ⟨hz0_eq, hz_car.2.2⟩, h_ht⟩
  let V_raw : List R3 := K.flatMap fun t => [t.1, t.2.1, t.2.2]
  have hRevNonVert : ∀ x : R3, |x 0| = c_slice →
      max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad →
      h_tilde x ∉ V_raw →
      h_tilde x ∈ annBdryCarrier K := by
    intro x hx0 hxm hx_nvert
    let z : R3 := h_tilde x
    obtain ⟨hzY, hΦz⟩ := hSeam_to_S x hx0 hxm
    have hz_car : z ∈ annSurfCarrier K := by
      rw [hCarrier]
      refine ⟨hzY, ?_, ?_⟩
      · rw [hΦz, hx0]
      · rw [hΦz]; exact hxm
    rcases hz_car with ⟨t, ht, hz_tri⟩
    obtain ⟨ht1_lt, ⟨B_t, hBt⟩, _, _, hMidIff⟩ := hTris t ht
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hz_bary⟩ := hTriBary t z hz_tri
    have hv1_car := hCarMem t ht t.2.1 (hTri_v1 t)
    have hv2_car := hCarMem t ht t.2.2 (hTri_v2 t)
    have hx0_val :
        x 0 = w₀ * Φ_init t.1 0 + w₁ * Φ_init t.2.1 0 + w₂ * Φ_init t.2.2 0 := by
      calc x 0
          = Φ_init z 0 := by rw [hΦz]
        _ = B_t (w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2) 0 := by
              rw [hBt hz_tri, hz_bary]
        _ = (w₀ • B_t t.1 + w₁ • B_t t.2.1 + w₂ • B_t t.2.2) 0 := by
              rw [hAff3 B_t t.1 t.2.1 t.2.2 w₀ w₁ w₂ hw_sum]
        _ = w₀ * B_t t.1 0 + w₁ * B_t t.2.1 0 + w₂ * B_t t.2.2 0 := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        _ = w₀ * Φ_init t.1 0 + w₁ * Φ_init t.2.1 0 + w₂ * Φ_init t.2.2 0 := by
              rw [← hBt (hTri_v0 t), ← hBt (hTri_v1 t), ← hBt (hTri_v2 t)]
    have hw₀_zero : w₀ = 0 := by
      by_contra hw₀_ne
      have hw₀_pos : 0 < w₀ := lt_of_le_of_ne hw₀ (Ne.symm hw₀_ne)
      have hterm0 : w₀ * |Φ_init t.1 0| < w₀ * c_slice :=
        mul_lt_mul_of_pos_left ht1_lt hw₀_pos
      have hterm1 : w₁ * |Φ_init t.2.1 0| ≤ w₁ * c_slice :=
        mul_le_mul_of_nonneg_left hv1_car.2.1 hw₁
      have hterm2 : w₂ * |Φ_init t.2.2 0| ≤ w₂ * c_slice :=
        mul_le_mul_of_nonneg_left hv2_car.2.1 hw₂
      have habs_le :
          |x 0| ≤ w₀ * |Φ_init t.1 0| + w₁ * |Φ_init t.2.1 0| + w₂ * |Φ_init t.2.2 0| := by
        rw [hx0_val]
        calc |w₀ * Φ_init t.1 0 + w₁ * Φ_init t.2.1 0 + w₂ * Φ_init t.2.2 0|
            ≤ |w₀ * Φ_init t.1 0 + w₁ * Φ_init t.2.1 0| + |w₂ * Φ_init t.2.2 0| :=
              abs_add_le _ _
          _ ≤ |w₀ * Φ_init t.1 0| + |w₁ * Φ_init t.2.1 0| + |w₂ * Φ_init t.2.2 0| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ = w₀ * |Φ_init t.1 0| + w₁ * |Φ_init t.2.1 0| + w₂ * |Φ_init t.2.2 0| := by
              rw [abs_mul, abs_mul, abs_mul,
                abs_of_nonneg hw₀, abs_of_nonneg hw₁, abs_of_nonneg hw₂]
      have hsum_c : w₀ * c_slice + w₁ * c_slice + w₂ * c_slice = c_slice := by
        calc w₀ * c_slice + w₁ * c_slice + w₂ * c_slice
            = (w₀ + w₁ + w₂) * c_slice := by ring
          _ = c_slice := by rw [hw_sum, one_mul]
      linarith
    have hw₁₂_sum : w₁ + w₂ = 1 := by linarith
    have hz_edge_eq : z = w₁ • t.2.1 + w₂ • t.2.2 := by
      rw [hz_bary, hw₀_zero, zero_smul, zero_add]
    have hz_seg : z ∈ segment ℝ t.2.1 t.2.2 := by
      rw [segment_eq_image]
      refine ⟨w₂, ⟨hw₂, by linarith⟩, ?_⟩
      dsimp only
      have hw₁_eq : 1 - w₂ = w₁ := by linarith
      rw [hw₁_eq, ← hz_edge_eq]
    have hw₁_pos : 0 < w₁ := by
      by_contra hw₁_not_pos
      have hw₁_z : w₁ = 0 := le_antisymm (not_lt.mp hw₁_not_pos) hw₁
      have hw₂_one : w₂ = 1 := by linarith
      have hz_v2 : z = t.2.2 := by
        rw [hz_edge_eq, hw₁_z, hw₂_one, zero_smul, one_smul, zero_add]
      have hv2_mem : t.2.2 ∈ V_raw := List.mem_flatMap.mpr ⟨t, ht, by simp⟩
      rw [← hz_v2] at hv2_mem
      exact hx_nvert hv2_mem
    have hw₂_pos : 0 < w₂ := by
      by_contra hw₂_not_pos
      have hw₂_z : w₂ = 0 := le_antisymm (not_lt.mp hw₂_not_pos) hw₂
      have hw₁_one : w₁ = 1 := by linarith
      have hz_v1 : z = t.2.1 := by
        rw [hz_edge_eq, hw₂_z, hw₁_one, one_smul, zero_smul, add_zero]
      have hv1_mem : t.2.1 ∈ V_raw := List.mem_flatMap.mpr ⟨t, ht, by simp⟩
      rw [← hz_v1] at hv1_mem
      exact hx_nvert hv1_mem
    have hx0_edge : x 0 = w₁ * Φ_init t.2.1 0 + w₂ * Φ_init t.2.2 0 := by
      rw [hx0_val, hw₀_zero, zero_mul, zero_add]
    let m : R3 := (1 / 2 : ℝ) • (t.2.1 + t.2.2)
    have hm_val : Φ_init m 0 = (1 / 2 : ℝ) * Φ_init t.2.1 0 + (1 / 2 : ℝ) * Φ_init t.2.2 0 := by
      calc Φ_init m 0
          = B_t ((1 / 2 : ℝ) • t.2.1 + (1 / 2 : ℝ) • t.2.2) 0 := by
              rw [hBt (hTri_mid t), smul_add]
        _ = ((1 / 2 : ℝ) • B_t t.2.1 + (1 / 2 : ℝ) • B_t t.2.2) 0 := by
              rw [hAff2 B_t t.2.1 t.2.2 (1 / 2) (1 / 2) (by norm_num)]
        _ = (1 / 2 : ℝ) * B_t t.2.1 0 + (1 / 2 : ℝ) * B_t t.2.2 0 := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        _ = (1 / 2 : ℝ) * Φ_init t.2.1 0 + (1 / 2 : ℝ) * Φ_init t.2.2 0 := by
              rw [← hBt (hTri_v1 t), ← hBt (hTri_v2 t)]
    rcases abs_le.mp hv1_car.2.1 with ⟨hv1_lo, hv1_hi⟩
    rcases abs_le.mp hv2_car.2.1 with ⟨hv2_lo, hv2_hi⟩
    have hm_abs : |Φ_init m 0| = c_slice := by
      rcases (abs_eq (le_of_lt hc_slice_pos)).mp hx0 with hx0_pos | hx0_neg
      · have hv1_eq : Φ_init t.2.1 0 = c_slice := by
          by_contra hne
          have hlt : Φ_init t.2.1 0 < c_slice := lt_of_le_of_ne hv1_hi hne
          have h1 : w₁ * Φ_init t.2.1 0 < w₁ * c_slice := mul_lt_mul_of_pos_left hlt hw₁_pos
          have h2 : w₂ * Φ_init t.2.2 0 ≤ w₂ * c_slice := mul_le_mul_of_nonneg_left hv2_hi hw₂
          have hsum : w₁ * c_slice + w₂ * c_slice = c_slice := by
            calc w₁ * c_slice + w₂ * c_slice = (w₁ + w₂) * c_slice := by ring
              _ = c_slice := by rw [hw₁₂_sum, one_mul]
          linarith
        have hv2_eq : Φ_init t.2.2 0 = c_slice := by
          by_contra hne
          have hlt : Φ_init t.2.2 0 < c_slice := lt_of_le_of_ne hv2_hi hne
          have h1 : w₁ * Φ_init t.2.1 0 ≤ w₁ * c_slice := mul_le_mul_of_nonneg_left hv1_hi hw₁
          have h2 : w₂ * Φ_init t.2.2 0 < w₂ * c_slice := mul_lt_mul_of_pos_left hlt hw₂_pos
          have hsum : w₁ * c_slice + w₂ * c_slice = c_slice := by
            calc w₁ * c_slice + w₂ * c_slice = (w₁ + w₂) * c_slice := by ring
              _ = c_slice := by rw [hw₁₂_sum, one_mul]
          linarith
        have hm0_eq : Φ_init m 0 = c_slice := by
          rw [hm_val, hv1_eq, hv2_eq]
          ring
        rw [hm0_eq, abs_of_pos hc_slice_pos]
      · have hv1_eq : Φ_init t.2.1 0 = -c_slice := by
          by_contra hne
          have hgt : -c_slice < Φ_init t.2.1 0 := lt_of_le_of_ne hv1_lo (Ne.symm hne)
          have h1 : w₁ * (-c_slice) < w₁ * Φ_init t.2.1 0 := mul_lt_mul_of_pos_left hgt hw₁_pos
          have h2 : w₂ * (-c_slice) ≤ w₂ * Φ_init t.2.2 0 := mul_le_mul_of_nonneg_left hv2_lo hw₂
          have hsum : w₁ * (-c_slice) + w₂ * (-c_slice) = -c_slice := by
            calc w₁ * (-c_slice) + w₂ * (-c_slice) = (w₁ + w₂) * (-c_slice) := by ring
              _ = -c_slice := by rw [hw₁₂_sum, one_mul]
          linarith
        have hv2_eq : Φ_init t.2.2 0 = -c_slice := by
          by_contra hne
          have hgt : -c_slice < Φ_init t.2.2 0 := lt_of_le_of_ne hv2_lo (Ne.symm hne)
          have h1 : w₁ * (-c_slice) ≤ w₁ * Φ_init t.2.1 0 := mul_le_mul_of_nonneg_left hv1_lo hw₁
          have h2 : w₂ * (-c_slice) < w₂ * Φ_init t.2.2 0 := mul_lt_mul_of_pos_left hgt hw₂_pos
          have hsum : w₁ * (-c_slice) + w₂ * (-c_slice) = -c_slice := by
            calc w₁ * (-c_slice) + w₂ * (-c_slice) = (w₁ + w₂) * (-c_slice) := by ring
              _ = -c_slice := by rw [hw₁₂_sum, one_mul]
          linarith
        have hm0_eq : Φ_init m 0 = -c_slice := by
          rw [hm_val, hv1_eq, hv2_eq]
          ring
        rw [hm0_eq, abs_neg, abs_of_pos hc_slice_pos]
    have hrev_not_dir : (t.2.2, t.2.1) ∉ annDirEdges K := by
      intro hmem
      have hlt : |Φ_init m 0| < c_slice := hMidIff.mp hmem
      linarith
    have h_dir : (t.2.1, t.2.2) ∈ annDirEdges K :=
      List.mem_flatMap.mpr ⟨t, ht, by simp⟩
    have h_bdry : (t.2.1, t.2.2) ∈ annBdryEdges K :=
      List.mem_filter.mpr ⟨h_dir, @decide_eq_true _ (Classical.propDecidable _) hrev_not_dir⟩
    exact ⟨(t.2.1, t.2.2), h_bdry, hz_seg⟩
  have hCompSegUnion : ∀ L : List (R3 × R3),
      IsCompact {y : R3 | ∃ e ∈ L, y ∈ segment ℝ e.1 e.2} := by
    intro L
    induction L with
    | nil =>
        have hEmpty : {y : R3 | ∃ e ∈ ([] : List (R3 × R3)), y ∈ segment ℝ e.1 e.2} = ∅ := by
          ext y
          simp
        rw [hEmpty]
        exact isCompact_empty
    | cons e es ih =>
        have hUnion : {y : R3 | ∃ e' ∈ e :: es, y ∈ segment ℝ e'.1 e'.2} =
            segment ℝ e.1 e.2 ∪ {y : R3 | ∃ e' ∈ es, y ∈ segment ℝ e'.1 e'.2} := by
          ext y
          simp only [Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp, Set.mem_union]
        rw [hUnion]
        have hFin : ({e.1, e.2} : Set R3).Finite := by simp
        have hSegComp : IsCompact (segment ℝ e.1 e.2) := by
          rw [← convexHull_pair (𝕜 := ℝ) e.1 e.2]
          exact hFin.isCompact_convexHull (𝕜 := ℝ)
        exact hSegComp.union ih
  have hClosedBdry : IsClosed (annBdryCarrier K) :=
    (hCompSegUnion (annBdryEdges K)).isClosed
  have hSlide : ∀ (s : ℝ) (x₀ : R3), x₀ 0 = s →
      max (|x₀ 1 - p.1|) (|x₀ 2 - p.2|) = c_rad →
      ∃ γ : ℝ → R3,
        Continuous γ ∧
        Function.Injective γ ∧
        γ 0 = x₀ ∧
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          (γ τ) 0 = s ∧ max (|(γ τ) 1 - p.1|) (|(γ τ) 2 - p.2|) = c_rad := by
    intro s x₀ hx₀_0 hxm₀
    have hx₀_1_le : |x₀ 1 - p.1| ≤ c_rad := by
      rw [← hxm₀]
      exact le_max_left _ _
    have hx₀_2_le : |x₀ 2 - p.2| ≤ c_rad := by
      rw [← hxm₀]
      exact le_max_right _ _
    rcases max_choice (|x₀ 1 - p.1|) (|x₀ 2 - p.2|) with hmax1 | hmax2
    · have hx₀_1_eq : |x₀ 1 - p.1| = c_rad := hmax1.symm.trans hxm₀
      let y_tgt : ℝ := if x₀ 2 ≤ p.2 then p.2 + c_rad else p.2 - c_rad
      have hy_diff_ne : y_tgt - x₀ 2 ≠ 0 := by
        dsimp only [y_tgt]
        split_ifs with hle <;> linarith
      have hy_rad : |y_tgt - p.2| = c_rad := by
        dsimp only [y_tgt]
        split_ifs with hle
        · have hsub : p.2 + c_rad - p.2 = c_rad := by ring
          rw [hsub, abs_of_pos hc_rad_pos]
        · have hsub : p.2 - c_rad - p.2 = -c_rad := by ring
          rw [hsub, abs_neg, abs_of_pos hc_rad_pos]
      let γ : ℝ → R3 := fun τ =>
        BraidClosure.mkR3 s (x₀ 1) ((1 - τ) * x₀ 2 + τ * y_tgt)
      refine ⟨γ, ?_, ?_, ?_, ?_⟩
      · refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const))
      · intro τ₁ τ₂ hEq
        have hEq2 : (γ τ₁) 2 = (γ τ₂) 2 := congrArg (fun v : R3 => v 2) hEq
        change (1 - τ₁) * x₀ 2 + τ₁ * y_tgt = (1 - τ₂) * x₀ 2 + τ₂ * y_tgt at hEq2
        have hmul : (τ₁ - τ₂) * (y_tgt - x₀ 2) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with hd | hy
        · linarith
        · exact absurd hy hy_diff_ne
      · ext i
        fin_cases i <;> simp [γ, BraidClosure.mkR3, hx₀_0]
      · rintro τ ⟨hτ0, hτ1⟩
        have hγ0 : (γ τ) 0 = s := rfl
        have hγ1 : (γ τ) 1 = x₀ 1 := rfl
        have hγ2 : (γ τ) 2 = (1 - τ) * x₀ 2 + τ * y_tgt := rfl
        refine ⟨hγ0, ?_⟩
        rw [hγ1, hγ2, hx₀_1_eq]
        have h1mτ : 0 ≤ 1 - τ := by linarith
        have h2_le : |(1 - τ) * x₀ 2 + τ * y_tgt - p.2| ≤ c_rad := by
          have hlin : (1 - τ) * x₀ 2 + τ * y_tgt - p.2 =
              (1 - τ) * (x₀ 2 - p.2) + τ * (y_tgt - p.2) := by ring
          rw [hlin]
          calc |(1 - τ) * (x₀ 2 - p.2) + τ * (y_tgt - p.2)|
              ≤ |(1 - τ) * (x₀ 2 - p.2)| + |τ * (y_tgt - p.2)| := abs_add_le _ _
            _ = (1 - τ) * |x₀ 2 - p.2| + τ * |y_tgt - p.2| := by
                rw [abs_mul, abs_mul, abs_of_nonneg h1mτ, abs_of_nonneg hτ0]
            _ ≤ (1 - τ) * c_rad + τ * c_rad := by
                rw [hy_rad]
                exact add_le_add (mul_le_mul_of_nonneg_left hx₀_2_le h1mτ) le_rfl
            _ = c_rad := by ring
        exact max_eq_left h2_le
    · have hx₀_2_eq : |x₀ 2 - p.2| = c_rad := hmax2.symm.trans hxm₀
      let y_tgt : ℝ := if x₀ 1 ≤ p.1 then p.1 + c_rad else p.1 - c_rad
      have hy_diff_ne : y_tgt - x₀ 1 ≠ 0 := by
        dsimp only [y_tgt]
        split_ifs with hle <;> linarith
      have hy_rad : |y_tgt - p.1| = c_rad := by
        dsimp only [y_tgt]
        split_ifs with hle
        · have hsub : p.1 + c_rad - p.1 = c_rad := by ring
          rw [hsub, abs_of_pos hc_rad_pos]
        · have hsub : p.1 - c_rad - p.1 = -c_rad := by ring
          rw [hsub, abs_neg, abs_of_pos hc_rad_pos]
      let γ : ℝ → R3 := fun τ =>
        BraidClosure.mkR3 s ((1 - τ) * x₀ 1 + τ * y_tgt) (x₀ 2)
      refine ⟨γ, ?_, ?_, ?_, ?_⟩
      · refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact continuous_const
        · exact (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const))
        · exact continuous_const
      · intro τ₁ τ₂ hEq
        have hEq1 : (γ τ₁) 1 = (γ τ₂) 1 := congrArg (fun v : R3 => v 1) hEq
        change (1 - τ₁) * x₀ 1 + τ₁ * y_tgt = (1 - τ₂) * x₀ 1 + τ₂ * y_tgt at hEq1
        have hmul : (τ₁ - τ₂) * (y_tgt - x₀ 1) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with hd | hy
        · linarith
        · exact absurd hy hy_diff_ne
      · ext i
        fin_cases i <;> simp [γ, BraidClosure.mkR3, hx₀_0]
      · rintro τ ⟨hτ0, hτ1⟩
        have hγ0 : (γ τ) 0 = s := rfl
        have hγ1 : (γ τ) 1 = (1 - τ) * x₀ 1 + τ * y_tgt := rfl
        have hγ2 : (γ τ) 2 = x₀ 2 := rfl
        refine ⟨hγ0, ?_⟩
        rw [hγ1, hγ2, hx₀_2_eq]
        have h1mτ : 0 ≤ 1 - τ := by linarith
        have h1_le : |(1 - τ) * x₀ 1 + τ * y_tgt - p.1| ≤ c_rad := by
          have hlin : (1 - τ) * x₀ 1 + τ * y_tgt - p.1 =
              (1 - τ) * (x₀ 1 - p.1) + τ * (y_tgt - p.1) := by ring
          rw [hlin]
          calc |(1 - τ) * (x₀ 1 - p.1) + τ * (y_tgt - p.1)|
              ≤ |(1 - τ) * (x₀ 1 - p.1)| + |τ * (y_tgt - p.1)| := abs_add_le _ _
            _ = (1 - τ) * |x₀ 1 - p.1| + τ * |y_tgt - p.1| := by
                rw [abs_mul, abs_mul, abs_of_nonneg h1mτ, abs_of_nonneg hτ0]
            _ ≤ (1 - τ) * c_rad + τ * c_rad := by
                rw [hy_rad]
                exact add_le_add (mul_le_mul_of_nonneg_left hx₀_1_le h1mτ) le_rfl
            _ = c_rad := by ring
        exact max_eq_right h1_le
  have hRev : S_pos ∪ S_neg ⊆ annBdryCarrier K := by
    intro z₀ hz₀
    have hUnif : ∃ (s : ℝ) (x₀ : R3), |s| = c_slice ∧ x₀ 0 = s ∧
        max (|x₀ 1 - p.1|) (|x₀ 2 - p.2|) = c_rad ∧ h_tilde x₀ = z₀ := by
      rcases hz₀ with ⟨x₀, ⟨hx₀_0, hxm₀⟩, h_eq⟩ | ⟨x₀, ⟨hx₀_0, hxm₀⟩, h_eq⟩
      · exact ⟨c_slice, x₀, abs_of_pos hc_slice_pos, hx₀_0, hxm₀, h_eq⟩
      · refine ⟨-c_slice, x₀, ?_, hx₀_0, hxm₀, h_eq⟩
        rw [abs_neg, abs_of_pos hc_slice_pos]
    obtain ⟨s, x₀, hs_abs, hx₀_0, hxm₀, h_eq⟩ := hUnif
    obtain ⟨γ, hCont_γ, hInj_γ, hγ0, hγSeam⟩ := hSlide s x₀ hx₀_0 hxm₀
    let f : ℝ → R3 := h_tilde ∘ γ
    have hCont_f : Continuous f := hCont_ht.comp hCont_γ
    have hInj_f : Function.Injective f := hInj_ht.comp hInj_γ
    have hf0 : f 0 = z₀ := by
      change h_tilde (γ 0) = z₀
      rw [hγ0, h_eq]
    rw [← hClosedBdry.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ₀, hδ₀, hBall⟩ := (Metric.continuous_iff.mp hCont_f) 0 ε hε
    let δ : ℝ := min δ₀ 1
    have hδ_pos : 0 < δ := lt_min hδ₀ zero_lt_one
    have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    have hFin_V : ({v : R3 | v ∈ V_raw} : Set R3).Finite := List.finite_toSet V_raw
    have hFin_pre : (f ⁻¹' {v : R3 | v ∈ V_raw}).Finite :=
      hFin_V.preimage hInj_f.injOn
    have hInf_diff : (Set.Ioo (0 : ℝ) δ \ f ⁻¹' {v : R3 | v ∈ V_raw}).Infinite :=
      (Set.Ioo_infinite hδ_pos).sdiff hFin_pre
    obtain ⟨τ, hτ_mem⟩ := hInf_diff.nonempty
    rcases hτ_mem with ⟨⟨hτ_lo, hτ_hi⟩, hτ_npre⟩
    have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hτ_lo, le_of_lt (lt_of_lt_of_le hτ_hi hδ_le1)⟩
    obtain ⟨hγτ_0, hγτ_m⟩ := hγSeam τ hτ_Icc
    have hγτ_abs : |(γ τ) 0| = c_slice := by rw [hγτ_0, hs_abs]
    have hfτ_nvert : h_tilde (γ τ) ∉ V_raw := hτ_npre
    have hfτ_bdry : f τ ∈ annBdryCarrier K :=
      hRevNonVert (γ τ) hγτ_abs hγτ_m hfτ_nvert
    have hdist_τ : dist τ 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hτ_lo]
      exact lt_of_lt_of_le hτ_hi hδ_le0
    have hdist_f : dist z₀ (f τ) < ε := by
      rw [← hf0, dist_comm]
      exact hBall τ hdist_τ
    exact ⟨f τ, hfτ_bdry, hdist_f⟩
  exact Set.Subset.antisymm hFwd hRev


theorem core_tube_slice_oriented_surface_and_bdry (hStar : SlicePolygonStarProp)
    (h_tilde h_tilde_inv Φ_init : R3 → R3)
    (Y_m : Set R3)
    (c₁ δ_x : ℝ) (p : ℝ × ℝ) (r₀ δ_r : ℝ)
    (σ_pos σ_neg R_box : ℝ) (planes : List (R3 × ℝ))
    (sigs_amb sigs_int : List (List Bool))
    (c_rad : ℝ)
    (hCont_ht : Continuous h_tilde)
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hSub_Y : Y_m ⊆ h_tilde '' Set.univ)
    (hGPA_Φ : ∀ i : Fin 3, IsGlobalPA (fun z => Φ_init z i))
    (hδx_pos : 0 < δ_x)
    (hc_slice_pos : 0 < c₁ - (9 / 4 : ℝ) * δ_x)
    (hδ_pos : 0 < δ_r)
    (hr₀_ge : 4 * δ_r ≤ r₀)
    (hArr : IsAdaptedCoreTubeArrangement h_tilde h_tilde_inv Φ_init Y_m
      c₁ δ_x p r₀ δ_r σ_pos σ_neg R_box planes sigs_amb sigs_int)
    (hc_rad : c_rad ∈ Set.Ioo (r₀ - (1 / 8 : ℝ) * δ_r) (r₀ + (1 / 8 : ℝ) * δ_r))
    (hAvoid : ∀ v ∈ pullbackArrVerts R_box planes,
      max (|Φ_init v 1 - p.1|) (|Φ_init v 2 - p.2|) ≠ c_rad) :
    let c_slice : ℝ := c₁ - (9 / 4 : ℝ) * δ_x
    let ρ_init : R3 → ℝ := fun z => max (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|)
    ∃ K_int_all : List AnnTri3,
      IsOrientedTriSurf2 K_int_all ∧
      annSurfCarrier K_int_all =
        {z : R3 | z ∈ Y_m ∧ |Φ_init z 0| ≤ c_slice ∧ ρ_init z = c_rad} ∧
      annBdryCarrier K_int_all =
        (h_tilde '' {x : R3 | x 0 = c_slice ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}) ∪
        (h_tilde '' {x : R3 | x 0 = -c_slice ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}) ∧
      (∀ t ∈ K_int_all,
        |Φ_init t.1 0| < c_slice ∧
        (∃ B_t : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_init B_t (annTriSet t)) ∧
        ((∀ z ∈ annTriSet t, Φ_init z 1 - p.1 = c_rad) ∨
         (∀ z ∈ annTriSet t, Φ_init z 1 - p.1 = -c_rad) ∨
         (∀ z ∈ annTriSet t, Φ_init z 2 - p.2 = c_rad) ∨
         (∀ z ∈ annTriSet t, Φ_init z 2 - p.2 = -c_rad))) :=
by
  classical
  dsimp only
  let c_slice : ℝ := c₁ - (9 / 4 : ℝ) * δ_x
  let ρ_init : R3 → ℝ := fun z => max (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|)
  have hΦ_eq : Φ_init = fun z => WithLp.toLp 2 (fun i : Fin 3 => Φ_init z i) := by
    funext z
    ext i
    rfl
  have hCont_Φ : Continuous Φ_init := by
    rw [hΦ_eq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => (hGPA_Φ i).1)
  have hInj_ht : Function.Injective h_tilde :=
    Function.LeftInverse.injective hLeft_ht
  have hc_rad_pos : 0 < c_rad := by linarith [hc_rad.1]
  have hc_rad_margin : |c_rad - r₀| ≤ (3 / 4 : ℝ) * δ_r := by
    rw [abs_le]
    exact ⟨by linarith [hc_rad.1], by linarith [hc_rad.2]⟩

  have ⟨_, _, _, _, _, _, _, _, _, _, hArr_col_z, hArr_col_x, _⟩ := hArr
  let δ_col : ℝ := min ((1 / 4 : ℝ) * δ_x) ((1 / 2 : ℝ) * c_slice)
  have hδ_col_pos : 0 < δ_col := lt_min (by linarith) (by dsimp [c_slice]; linarith)
  have hδ_col_le_x : δ_col ≤ (1 / 4 : ℝ) * δ_x := min_le_left _ _
  have hδ_col_le_c : δ_col ≤ c_slice :=
    le_trans (min_le_right _ _) (by dsimp [c_slice]; linarith)

  have hCol_to_S : ∀ x : R3,
      c_slice - δ_col ≤ |x 0| → |x 0| ≤ c_slice →
      max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad →
      h_tilde x ∈ Y_m ∧ Φ_init (h_tilde x) = x := by
    intro x hx_lo hx_hi hxm
    have hWx := hArr_col_x x
      (by dsimp [c_slice] at hx_hi ⊢; linarith)
      (by rw [hxm]; exact hc_rad_margin)
      (by dsimp [c_slice] at hx_lo hδ_col_le_x ⊢; linarith)
    exact ⟨hWx.1.1, hWx.2⟩

  have hCol_from_S : ∀ z ∈ {w : R3 | w ∈ Y_m ∧ |Φ_init w 0| ≤ c_slice ∧
        max (|Φ_init w 1 - p.1|) (|Φ_init w 2 - p.2|) = c_rad},
      c_slice - δ_col ≤ |Φ_init z 0| → h_tilde (Φ_init z) = z := by
    rintro z ⟨hzY, hz0_le, hz_rad⟩ hz_lo
    have hzW : z ∈ {w : R3 | w ∈ Y_m ∧
        |Φ_init w 0| ≤ (c₁ - (9 / 4 : ℝ) * δ_x) + (1 / 8 : ℝ) * δ_x ∧
        |max (|Φ_init w 1 - p.1|) (|Φ_init w 2 - p.2|) - r₀| ≤ (3 / 4 : ℝ) * δ_r} := by
      refine ⟨hzY, by dsimp [c_slice] at hz0_le ⊢; linarith, ?_⟩
      rw [hz_rad]
      exact hc_rad_margin
    have hEq := hArr_col_z z hzW (by dsimp [c_slice] at hz_lo hδ_col_le_x ⊢; linarith)
    rw [hEq.1]
    exact hEq.2

  have hSeam_to_S : ∀ x : R3, |x 0| = c_slice →
      max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad →
      h_tilde x ∈ Y_m ∧ Φ_init (h_tilde x) = x :=
    fun x hx0 hxm => hCol_to_S x (by rw [hx0]; linarith) (le_of_eq hx0) hxm

  have hSeam_from_S : ∀ z ∈ Y_m, |Φ_init z 0| = c_slice →
      max (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|) = c_rad →
      h_tilde (Φ_init z) = z :=
    fun z hzY hz0 hzm => hCol_from_S z ⟨hzY, le_of_eq hz0, hzm⟩ (by rw [hz0]; linarith)

  have hValidFanOfDegLe1 : ∀ (v : R3) (arrows : List (R3 × R3)),
      arrows ≠ [] →
      arrows.Nodup →
      (∀ e ∈ arrows, e.1 ≠ v ∧ e.2 ≠ v) →
      (∀ e ∈ arrows, e.1 ≠ e.2) →
      (∀ e ∈ arrows, (e.2, e.1) ∉ arrows) →
      (∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows, e₁.1 = e₂.1 → e₁ = e₂) →
      (∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows, e₁.2 = e₂.2 → e₁ = e₂) →
      (∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows,
        Relation.ReflTransGen
          (fun x y => x ∈ arrows ∧ y ∈ arrows ∧ (x.2 = y.1 ∨ y.2 = x.1)) e₁ e₂) →
      IsValidVertexFan arrows v := by
    intro v arrows hNe hNodup hNoV hNoLoop hNoTwo hOut1 hIn1 hConn
    let IsChain : List R3 → Prop := fun us =>
      2 ≤ us.length ∧
      us.Nodup ∧
      ∀ (i : ℕ) (hi : i + 1 < us.length),
        (us[i]'(Nat.lt_of_succ_lt hi), us[i + 1]'hi) ∈ arrows
    have hChainLen : ∀ us : List R3, IsChain us → us.length ≤ arrows.length + 1 := by
      intro us ⟨h2, hus_nd, hus_mem⟩
      cases us with
      | nil => simp at h2
      | cons u₀ rest =>
          let P : List (R3 × R3) :=
            (List.finRange rest.length).map fun i =>
              ((u₀ :: rest)[i.val]'(Nat.lt_succ_of_lt i.isLt),
               (u₀ :: rest)[i.val + 1]'(Nat.succ_lt_succ i.isLt))
          have hP_nd : P.Nodup := by
            rw [List.nodup_map_iff_inj_on (List.nodup_finRange rest.length)]
            intro x _ y _ hEq
            have hfst : (u₀ :: rest)[x.val]'(Nat.lt_succ_of_lt x.isLt) =
                (u₀ :: rest)[y.val]'(Nat.lt_succ_of_lt y.isLt) := congrArg Prod.fst hEq
            exact Fin.ext ((hus_nd.getElem_inj_iff).mp hfst)
          have hP_sub : P ⊆ arrows := by
            intro e he
            rcases List.mem_map.mp he with ⟨i, _, rfl⟩
            exact hus_mem i.val (Nat.succ_lt_succ i.isLt)
          have hlen : P.length ≤ arrows.length := (hP_nd.subperm hP_sub).length_le
          have hP_len : P.length = rest.length := by simp [P]
          simp only [List.length_cons]
          omega
    have hMaxRec : ∀ (rem : ℕ) (us : List R3),
        IsChain us → arrows.length + 1 ≤ us.length + rem →
        ∃ us_m : List R3, IsChain us_m ∧
          ∀ us' : List R3, IsChain us' → us'.length ≠ us_m.length + 1 := by
      intro rem
      induction rem with
      | zero =>
          intro us hus hrem
          refine ⟨us, hus, fun us' hus' hlen' => ?_⟩
          have hb := hChainLen us' hus'
          omega
      | succ rem ih =>
          intro us hus hrem
          by_cases hExt : ∃ us' : List R3, IsChain us' ∧ us'.length = us.length + 1
          · rcases hExt with ⟨us', hus', hlen'⟩
            exact ih us' hus' (by omega)
          · exact ⟨us, hus, fun us' hus' hlen' => hExt ⟨us', hus', hlen'⟩⟩
    let e₀ : R3 × R3 := arrows.head hNe
    have he₀ : e₀ ∈ arrows := List.head_mem hNe
    have hus₀ : IsChain [e₀.1, e₀.2] := by
      refine ⟨by simp, by simp [hNoLoop e₀ he₀], ?_⟩
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simpa using he₀
    obtain ⟨us, ⟨hk2, hus_nd, hus_arr⟩, hus_max⟩ :=
      hMaxRec arrows.length [e₀.1, e₀.2] hus₀ (by simp)
    have hk_pos : 0 < us.length := by omega
    have hv_not_mem : v ∉ us := by
      intro hv_in
      rcases List.mem_iff_getElem.mp hv_in with ⟨i, hi, hvi⟩
      cases i with
      | zero => exact (hNoV _ (hus_arr 0 (by omega))).1 hvi
      | succ j => exact (hNoV _ (hus_arr j hi)).2 hvi
    let idxL : ℕ := us.length - 1
    have hidxL_lt : idxL < us.length := by omega
    have hidxL_succ : idxL + 1 = us.length := by omega
    let u_first : R3 := us[0]'hk_pos
    let u_last : R3 := us[idxL]'hidxL_lt
    have hForceRight : ∀ e ∈ arrows, e.1 = u_last → (u_last, u_first) ∈ arrows := by
      intro e he he1
      have he2_mem : e.2 ∈ us := by
        by_contra hnot_mem
        let us' : List R3 := us ++ [e.2]
        have hus' : IsChain us' := by
          refine ⟨by simp [us']; omega, ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨hus_nd, List.nodup_singleton _, fun a ha b hb hEq => ?_⟩
            rw [List.mem_singleton] at hb
            subst hb
            subst hEq
            exact hnot_mem ha
          · intro i hi
            have hi_len : i + 1 < us.length + 1 := by simpa [us'] using hi
            by_cases hi1 : i + 1 < us.length
            · have hL0 : us'[i]'(Nat.lt_of_succ_lt hi) = us[i]'(Nat.lt_of_succ_lt hi1) :=
                List.getElem_append_left (Nat.lt_of_succ_lt hi1)
              have hL1 : us'[i + 1]'hi = us[i + 1]'hi1 :=
                List.getElem_append_left hi1
              rw [hL0, hL1]
              exact hus_arr i hi1
            · have hi_eq : i = idxL := by omega
              have hL0 : us'[i]'(Nat.lt_of_succ_lt hi) = u_last := by
                have h := List.getElem_append_left (bs := [e.2]) (hi_eq ▸ hidxL_lt)
                  (h' := Nat.lt_of_succ_lt hi)
                simpa [us', u_last, hi_eq] using h
              have hle_len : us.length ≤ i + 1 := by omega
              have hsub0 : i + 1 - us.length = 0 := by omega
              have hL1 : us'[i + 1]'hi = e.2 := by
                have h := List.getElem_append_right (as := us) (bs := [e.2]) hle_len (h₂ := hi)
                simpa [us', hsub0] using h
              rw [hL0, hL1, ← he1]
              exact he
        exact hus_max us' hus' (by simp [us'])
      rcases List.mem_iff_getElem.mp he2_mem with ⟨m, hm, hm_eq⟩
      cases m with
      | zero =>
          have h2 : e.2 = u_first := hm_eq.symm
          rw [← he1, ← h2]
          exact he
      | succ m' =>
          exfalso
          have he_prev : (us[m']'(Nat.lt_of_succ_lt hm), us[m' + 1]'hm) ∈ arrows :=
            hus_arr m' hm
          have hEq := hIn1 e he _ he_prev hm_eq.symm
          have h1 : us[idxL]'hidxL_lt = us[m']'(Nat.lt_of_succ_lt hm) := by
            calc us[idxL]'hidxL_lt = e.1 := he1.symm
              _ = us[m']'(Nat.lt_of_succ_lt hm) := congrArg Prod.fst hEq
          have hidx_eq : idxL = m' := (hus_nd.getElem_inj_iff).mp h1
          omega
    have hForceLeft : ∀ e ∈ arrows, e.2 = u_first → (u_last, u_first) ∈ arrows := by
      intro e he he2
      have he1_mem : e.1 ∈ us := by
        by_contra hnot_mem
        let us' : List R3 := e.1 :: us
        have hus' : IsChain us' := by
          refine ⟨by simp [us']; omega, List.nodup_cons.mpr ⟨hnot_mem, hus_nd⟩, ?_⟩
          intro i hi
          cases i with
          | zero =>
              change (e.1, u_first) ∈ arrows
              rw [← he2]
              exact he
          | succ j =>
              have hj : j + 1 < us.length := by simpa [us'] using hi
              exact hus_arr j hj
        exact hus_max us' hus' (by simp [us'])
      rcases List.mem_iff_getElem.mp he1_mem with ⟨m, hm, hm_eq⟩
      by_cases hm1 : m + 1 < us.length
      · exfalso
        have he_next : (us[m]'hm, us[m + 1]'hm1) ∈ arrows := hus_arr m hm1
        have hEq := hOut1 e he _ he_next hm_eq.symm
        have h2 : us[0]'hk_pos = us[m + 1]'hm1 := by
          calc us[0]'hk_pos = e.2 := he2.symm
            _ = us[m + 1]'hm1 := congrArg Prod.snd hEq
        have hidx_eq : 0 = m + 1 := (hus_nd.getElem_inj_iff).mp h2
        omega
      · have hm_eq_idxL : m = idxL := by omega
        subst hm_eq_idxL
        have h1 : e.1 = u_last := hm_eq.symm
        rw [← h1, ← he2]
        exact he
    refine ⟨us, hus_nd, hv_not_mem, ?_⟩
    let Rel : (R3 × R3) → (R3 × R3) → Prop :=
      fun x y => x ∈ arrows ∧ y ∈ arrows ∧ (x.2 = y.1 ∨ y.2 = x.1)
    by_cases hClose : (u_last, u_first) ∈ arrows
    · left
      have hk3 : 3 ≤ us.length := by
        by_contra hlt3
        have hk_eq2 : us.length = 2 := by omega
        have hidxL1 : idxL = 1 := by omega
        have he01 : (us[0]'hk_pos, us[1]'(by omega)) ∈ arrows := hus_arr 0 (by omega)
        have he10 : (us[1]'(by omega), us[0]'hk_pos) ∈ arrows := by
          simpa [u_last, u_first, hidxL1] using hClose
        exact hNoTwo _ he01 he10
      let C : List (R3 × R3) :=
        (List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
      have hC_nd : C.Nodup := by
        rw [List.nodup_map_iff_inj_on (List.nodup_finRange us.length)]
        intro x _ y _ hEq
        exact Fin.ext ((hus_nd.getElem_inj_iff).mp (congrArg Prod.fst hEq))
      have hC_sub : ∀ e ∈ C, e ∈ arrows := by
        intro e he
        rcases List.mem_map.mp he with ⟨i, _, rfl⟩
        by_cases hi1 : i.val + 1 < us.length
        · have hmod : (i.val + 1) % us.length = i.val + 1 := Nat.mod_eq_of_lt hi1
          simpa [hmod] using hus_arr i.val hi1
        · have hi_eq : i.val = idxL := by omega
          have hsum : i.val + 1 = us.length := by omega
          have hmod : (i.val + 1) % us.length = 0 := by rw [hsum, Nat.mod_self]
          have hEq_e :
              (us[i.val]'i.isLt,
               us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
              (u_last, u_first) :=
            Prod.ext (by simp [u_last, hi_eq]) (by simp [u_first, hmod])
          exact hEq_e ▸ hClose
      have hStepC : ∀ {x y : R3 × R3}, Rel x y → x ∈ C → y ∈ C := by
        rintro x y ⟨_, hy, hxy⟩ hxC
        rcases List.mem_map.mp hxC with ⟨i, _, rfl⟩
        rcases hxy with hx2y1 | hy2x1
        · let j : Fin us.length := ⟨(i.val + 1) % us.length, Nat.mod_lt _ hk_pos⟩
          have hej_C : (us[j.val]'j.isLt,
              us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ∈ C :=
            List.mem_map_of_mem (List.mem_finRange j)
          have hej_arr := hC_sub _ hej_C
          have hEq := hOut1 y hy _ hej_arr hx2y1.symm
          exact hEq ▸ hej_C
        · cases hival : i.val with
          | zero =>
              let j : Fin us.length := ⟨idxL, hidxL_lt⟩
              have hej_C : (us[j.val]'j.isLt,
                  us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ∈ C :=
                List.mem_map_of_mem (List.mem_finRange j)
              have hej_arr := hC_sub _ hej_C
              have hmod0 : (j.val + 1) % us.length = 0 := by
                change (idxL + 1) % us.length = 0
                rw [hidxL_succ, Nat.mod_self]
              have hsnd : (us[j.val]'j.isLt,
                  us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))).2 = y.2 := by
                dsimp only
                calc us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
                    = us[0]'hk_pos := by simp [hmod0]
                  _ = us[i.val]'i.isLt := by simp [hival]
                  _ = y.2 := hy2x1.symm
              have hEq := hIn1 y hy _ hej_arr hsnd.symm
              exact hEq ▸ hej_C
          | succ j0 =>
              let j : Fin us.length := ⟨j0, by omega⟩
              have hej_C : (us[j.val]'j.isLt,
                  us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ∈ C :=
                List.mem_map_of_mem (List.mem_finRange j)
              have hej_arr := hC_sub _ hej_C
              have hlt : j.val + 1 < us.length := by change j0 + 1 < us.length; omega
              have hmod : (j.val + 1) % us.length = i.val := by
                rw [Nat.mod_eq_of_lt hlt]
                exact hival.symm
              have hsnd : (us[j.val]'j.isLt,
                  us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))).2 = y.2 := by
                dsimp only
                calc us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
                    = us[i.val]'i.isLt := by simp [hmod]
                  _ = y.2 := hy2x1.symm
              have hEq := hIn1 y hy _ hej_arr hsnd.symm
              exact hEq ▸ hej_C
      have he_start_C : (us[0]'hk_pos, us[1]'(by omega)) ∈ C := by
        let i0 : Fin us.length := ⟨0, hk_pos⟩
        have hmem : (us[i0.val]'i0.isLt,
            us[(i0.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i0.isLt))) ∈ C :=
          List.mem_map_of_mem (List.mem_finRange i0)
        have hmod1 : (i0.val + 1) % us.length = 1 :=
          Nat.mod_eq_of_lt (by change 0 + 1 < us.length; omega)
        have hEq_e : (us[i0.val]'i0.isLt,
            us[(i0.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i0.isLt))) =
            (us[0]'hk_pos, us[1]'(by omega)) :=
          Prod.ext rfl (by simp [hmod1])
        exact hEq_e ▸ hmem
      have he_start_arr : (us[0]'hk_pos, us[1]'(by omega)) ∈ arrows := hus_arr 0 (by omega)
      refine ⟨hk3, (List.perm_ext_iff_of_nodup hNodup hC_nd).mpr (fun e => ⟨?_, hC_sub e⟩)⟩
      intro he
      have hRT := hConn _ he_start_arr e he
      induction hRT with
      | refl => exact he_start_C
      | tail _ hstep ih => exact hStepC hstep (ih hstep.1)
    · right
      have hNoOutLast : ∀ e ∈ arrows, e.1 ≠ u_last :=
        fun e he h1 => hClose (hForceRight e he h1)
      have hNoInFirst : ∀ e ∈ arrows, e.2 ≠ u_first :=
        fun e he h2 => hClose (hForceLeft e he h2)
      let P : List (R3 × R3) :=
        (List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(by omega), us[i.val + 1]'(by omega))
      have hP_nd : P.Nodup := by
        rw [List.nodup_map_iff_inj_on (List.nodup_finRange (us.length - 1))]
        intro x _ y _ hEq
        exact Fin.ext ((hus_nd.getElem_inj_iff).mp (congrArg Prod.fst hEq))
      have hP_sub : ∀ e ∈ P, e ∈ arrows := by
        intro e he
        rcases List.mem_map.mp he with ⟨i, _, rfl⟩
        exact hus_arr i.val (by omega)
      have hStepP : ∀ {x y : R3 × R3}, Rel x y → x ∈ P → y ∈ P := by
        rintro x y ⟨_, hy, hxy⟩ hxP
        rcases List.mem_map.mp hxP with ⟨i, _, rfl⟩
        rcases hxy with hx2y1 | hy2x1
        · have hi_not_last : i.val + 1 < us.length - 1 := by
            by_contra hge
            have hi_eq : i.val + 1 = idxL := by omega
            have hy1_last : y.1 = u_last := by
              calc y.1 = us[i.val + 1]'(by omega) := hx2y1.symm
                _ = u_last := by simp [u_last, hi_eq]
            exact hNoOutLast y hy hy1_last
          let j : Fin (us.length - 1) := ⟨i.val + 1, hi_not_last⟩
          have hej_P : (us[j.val]'(by omega), us[j.val + 1]'(by omega)) ∈ P :=
            List.mem_map_of_mem (List.mem_finRange j)
          have hej_arr := hP_sub _ hej_P
          have hEq := hOut1 y hy _ hej_arr hx2y1.symm
          exact hEq ▸ hej_P
        · cases hival : i.val with
          | zero =>
              exfalso
              have hy2_first : y.2 = u_first := by
                calc y.2 = us[i.val]'(by omega) := hy2x1
                  _ = u_first := by simp [u_first, hival]
              exact hNoInFirst y hy hy2_first
          | succ j0 =>
              let j : Fin (us.length - 1) := ⟨j0, by omega⟩
              have hej_P : (us[j.val]'(by omega), us[j.val + 1]'(by omega)) ∈ P :=
                List.mem_map_of_mem (List.mem_finRange j)
              have hej_arr := hP_sub _ hej_P
              have hsnd : (us[j.val]'(by omega), us[j.val + 1]'(by omega)).2 = y.2 := by
                dsimp only
                calc us[j0 + 1]'(by omega)
                    = us[i.val]'(by omega) := by simp [hival]
                  _ = y.2 := hy2x1.symm
              have hEq := hIn1 y hy _ hej_arr hsnd.symm
              exact hEq ▸ hej_P
      have he_start_P : (us[0]'hk_pos, us[1]'(by omega)) ∈ P := by
        let i0 : Fin (us.length - 1) := ⟨0, by omega⟩
        exact List.mem_map_of_mem (f := fun i : Fin (us.length - 1) =>
          (us[i.val]'(by omega), us[i.val + 1]'(by omega))) (List.mem_finRange i0)
      have he_start_arr : (us[0]'hk_pos, us[1]'(by omega)) ∈ arrows := hus_arr 0 (by omega)
      refine ⟨hk2, (List.perm_ext_iff_of_nodup hNodup hP_nd).mpr (fun e => ⟨?_, hP_sub e⟩)⟩
      intro he
      have hRT := hConn _ he_start_arr e he
      induction hRT with
      | refl => exact he_start_P
      | tail _ hstep ih => exact hStepP hstep (ih hstep.1)

  obtain ⟨stars, hBundle⟩ :=
    core_tube_active_stars_simplicial_and_wall_iff hStar h_tilde h_tilde_inv Φ_init Y_m
      c₁ δ_x p r₀ δ_r σ_pos σ_neg R_box planes sigs_amb sigs_int c_rad
      hCont_ht hGPA_Φ hδx_pos hc_slice_pos hδ_pos hr₀_ge hArr hc_rad hAvoid
  have ⟨hNodup_fst, hStars_iff, hStars_prop, hCar_all, hNodup_K, hNodup_E,
      hNonCol, hSimp, hCent_inj, hCent_disj, _, hMid_iff⟩ := hBundle

  let K_int_all : List AnnTri3 := starsTriList stars
  have hPoly : ∀ s ∈ stars, 3 ≤ s.2.2.length ∧ s.2.2.Nodup := by
    intro s hs
    obtain ⟨_, _, _, _, _, hStar_s⟩ := hStars_prop s hs
    exact ⟨hStar_s.1, hStar_s.2.1⟩

  have hStarSpokeChord : ∀ s ∈ stars, ∀ q ∈ s.2.2,
      segment ℝ q s.2.1 ⊆ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) := by
    intro s hs q hq
    rcases List.mem_iff_getElem.mp hq with ⟨j, hj, rfl⟩
    let jf : Fin s.2.2.length := ⟨j, hj⟩
    let t_j : AnnTri3 :=
      (s.2.1, s.2.2[jf.val]'jf.isLt,
       s.2.2[(jf.val + 1) % s.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jf.isLt)))
    have ht_mem : t_j ∈ pullbackStarTris s.2.1 s.2.2 :=
      List.mem_map_of_mem (List.mem_finRange jf)
    intro z hz
    refine ⟨t_j, ht_mem, ?_⟩
    exact ((convex_convexHull ℝ ({t_j.1, t_j.2.1, t_j.2.2} : Set R3)).segment_subset
      (subset_convexHull ℝ _ (by simp [t_j, jf]))
      (subset_convexHull ℝ _ (by simp [t_j, jf]))) hz

  have hSubStarCar : ∀ s ∈ stars,
      annSurfCarrier (pullbackStarTris s.2.1 s.2.2) ⊆ annSurfCarrier K_int_all := by
    intro s hs z ⟨t, ht, hzt⟩
    exact ⟨t, List.mem_flatMap.mpr ⟨s, hs, ht⟩, hzt⟩

  have hOri_all : IsOrientedTriSurf2 K_int_all := by
    refine ⟨hNodup_K, hNodup_E, hNonCol, hSimp, ?_⟩
    intro v hv
    have hWit : (∃ s₀ ∈ stars, v ∈ s₀.2.2) → ∀ δ₁ : ℝ, 0 < δ₁ →
        ∃ Z : Set R3,
          IsPreconnected Z ∧
          Z ⊆ (annSurfCarrier (starsTriList stars) ∩ Metric.ball v δ₁) \ {v} ∧
          (∀ s ∈ stars, v ∈ s.2.2 →
            (Z ∩ annSurfCarrier (pullbackStarTris s.2.1 s.2.2)).Nonempty) := by
      rintro ⟨s₀, hs₀, hv_s₀⟩ δ₁ hδ₁
      have hv_car : v ∈ annSurfCarrier K_int_all :=
        hSubStarCar s₀ hs₀ (hStarSpokeChord s₀ hs₀ v hv_s₀ (left_mem_segment ℝ v s₀.2.1))
      have hv_Score : v ∈ {z : R3 | z ∈ Y_m ∧ |Φ_init z 0| ≤ c_slice ∧ ρ_init z = c_rad} := by
        rwa [← hCar_all]
      rcases lt_or_eq_of_le hv_Score.2.1 with hv_lt | hv_eq
      · exact core_tube_interior_vertex_punctured_witness
          h_tilde h_tilde_inv Φ_init Y_m c₁ δ_x p r₀ δ_r σ_pos σ_neg R_box
          planes sigs_amb sigs_int c_rad stars v δ₁
          hGPA_Φ hδ_pos hArr hc_rad hAvoid hBundle ⟨s₀, hs₀, hv_s₀⟩ hv_lt hδ₁
      · obtain ⟨Z, hPreZ, hSubZ, hHitSeg⟩ :=
          core_tube_seam_bdry_vertex_punctured_witness
            h_tilde Φ_init Y_m c_slice δ_col p c_rad v δ₁
            hCont_ht hCont_Φ hδ_col_pos hδ_col_le_c hc_rad_pos
            hCol_to_S hCol_from_S hv_Score hv_eq hδ₁
        refine ⟨Z, hPreZ, ?_, ?_⟩
        · change Z ⊆ (annSurfCarrier K_int_all ∩ Metric.ball v δ₁) \ {v}
          rwa [hCar_all]
        · intro s hs hv_s
          have hseg_sub : segment ℝ v s.2.1 ⊆
              {w : R3 | w ∈ Y_m ∧ |Φ_init w 0| ≤ c_slice ∧ ρ_init w = c_rad} := by
            rw [← hCar_all]
            exact Set.Subset.trans (hStarSpokeChord s hs v hv_s) (hSubStarCar s hs)
          obtain ⟨z, hzZ, hz_seg⟩ := hHitSeg s.2.1 (hCent_disj s hs s hs v hv_s) hseg_sub
          exact ⟨z, hzZ, hStarSpokeChord s hs v hv_s hz_seg⟩
    obtain ⟨hA_ne, hA_nd, hA_nov, hA_noloop, hA_notwo, hA_out1, hA_in1, hA_conn⟩ :=
      star_bundle_link_arrows_deg_and_clopen_reduction stars v
        hNodup_fst hNodup_E hNonCol hSimp hPoly hCent_inj hCent_disj hv hWit
    exact hValidFanOfDegLe1 v (annLinkArrows K_int_all v)
      hA_ne hA_nd hA_nov hA_noloop hA_notwo hA_out1 hA_in1 hA_conn

  have hPerTri : ∀ t ∈ K_int_all,
      |Φ_init t.1 0| < c_slice ∧
      (∃ B_t : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_init B_t (annTriSet t)) ∧
      ((∀ z ∈ annTriSet t, Φ_init z 1 - p.1 = c_rad) ∨
       (∀ z ∈ annTriSet t, Φ_init z 1 - p.1 = -c_rad) ∨
       (∀ z ∈ annTriSet t, Φ_init z 2 - p.2 = c_rad) ∨
       (∀ z ∈ annTriSet t, Φ_init z 2 - p.2 = -c_rad)) ∧
      (t.2.1, t.1) ∈ annDirEdges K_int_all ∧
      (t.1, t.2.2) ∈ annDirEdges K_int_all ∧
      ((t.2.2, t.2.1) ∈ annDirEdges K_int_all ↔
        |Φ_init ((1 / 2 : ℝ) • (t.2.1 + t.2.2)) 0| < c_slice) := by
    intro t ht
    rcases List.mem_flatMap.mp ht with ⟨s, hs, ht_star⟩
    rcases List.mem_map.mp ht_star with ⟨j, _, rfl⟩
    obtain ⟨hb_lt, ⟨B_s, hBs⟩, hSide_s, r_aff, _, hStar_s⟩ := hStars_prop s hs
    have hk3 : 3 ≤ s.2.2.length := hStar_s.1
    have hP_eq : {y : R3 | y ∈ polyCellSet (pullbackSignChamber R_box planes s.1) ∧
        inner ℝ (coreAffGrad r_aff) y = c_rad - r_aff 0} =
        annSurfCarrier (pullbackStarTris s.2.1 s.2.2) := hStar_s.2.2.2.2.2.1
    have hTri_in_star :
        annTriSet (s.2.1, s.2.2[j.val]'j.isLt,
          s.2.2[(j.val + 1) % s.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ⊆
          annSurfCarrier (pullbackStarTris s.2.1 s.2.2) :=
      fun z hz => ⟨_, List.mem_map_of_mem (List.mem_finRange j), hz⟩
    have hTri_in_cell :
        annTriSet (s.2.1, s.2.2[j.val]'j.isLt,
          s.2.2[(j.val + 1) % s.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ⊆
          polyCellSet (pullbackSignChamber R_box planes s.1) := by
      intro z hz
      have hz_car : z ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) := hTri_in_star hz
      rw [← hP_eq] at hz_car
      exact hz_car.1
    have hSide_tri :
        ((∀ z ∈ annTriSet (s.2.1, s.2.2[j.val]'j.isLt,
            s.2.2[(j.val + 1) % s.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))),
            Φ_init z 1 - p.1 = c_rad) ∨
         (∀ z ∈ annTriSet (s.2.1, s.2.2[j.val]'j.isLt,
            s.2.2[(j.val + 1) % s.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))),
            Φ_init z 1 - p.1 = -c_rad) ∨
         (∀ z ∈ annTriSet (s.2.1, s.2.2[j.val]'j.isLt,
            s.2.2[(j.val + 1) % s.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))),
            Φ_init z 2 - p.2 = c_rad) ∨
         (∀ z ∈ annTriSet (s.2.1, s.2.2[j.val]'j.isLt,
            s.2.2[(j.val + 1) % s.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))),
            Φ_init z 2 - p.2 = -c_rad)) := by
      rcases hSide_s with hE | hW | hN | hS
      · exact Or.inl (fun z hz => hE z (hTri_in_star hz))
      · exact Or.inr (Or.inl (fun z hz => hW z (hTri_in_star hz)))
      · exact Or.inr (Or.inr (Or.inl (fun z hz => hN z (hTri_in_star hz))))
      · exact Or.inr (Or.inr (Or.inr (fun z hz => hS z (hTri_in_star hz))))
    have hSpoke_in : (s.2.2[j.val]'j.isLt, s.2.1) ∈ annDirEdges K_int_all := by
      rcases j with ⟨jval, hjlt⟩
      cases jval with
      | zero =>
          let jp : Fin s.2.2.length := ⟨s.2.2.length - 1, by omega⟩
          let t_prev : AnnTri3 :=
            (s.2.1, s.2.2[jp.val]'jp.isLt,
             s.2.2[(jp.val + 1) % s.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jp.isLt)))
          have ht_prev : t_prev ∈ K_int_all :=
            List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem (List.mem_finRange jp)⟩
          have hmod0 : (jp.val + 1) % s.2.2.length = 0 := by
            have hsum : jp.val + 1 = s.2.2.length := by
              change s.2.2.length - 1 + 1 = s.2.2.length
              omega
            rw [hsum, Nat.mod_self]
          have h3 : (t_prev.2.2, t_prev.1) ∈ annDirEdges K_int_all :=
            List.mem_flatMap.mpr ⟨t_prev, ht_prev, by simp⟩
          have hEq_e : (t_prev.2.2, t_prev.1) = (s.2.2[0]'hjlt, s.2.1) :=
            Prod.ext (by dsimp only [t_prev]; simp [hmod0]) rfl
          exact hEq_e ▸ h3
      | succ j0 =>
          let jp : Fin s.2.2.length := ⟨j0, by omega⟩
          let t_prev : AnnTri3 :=
            (s.2.1, s.2.2[jp.val]'jp.isLt,
             s.2.2[(jp.val + 1) % s.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jp.isLt)))
          have ht_prev : t_prev ∈ K_int_all :=
            List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem (List.mem_finRange jp)⟩
          have hlt : jp.val + 1 < s.2.2.length := hjlt
          have hmod : (jp.val + 1) % s.2.2.length = j0 + 1 := Nat.mod_eq_of_lt hlt
          have h3 : (t_prev.2.2, t_prev.1) ∈ annDirEdges K_int_all :=
            List.mem_flatMap.mpr ⟨t_prev, ht_prev, by simp⟩
          have hEq_e : (t_prev.2.2, t_prev.1) = (s.2.2[j0 + 1]'hjlt, s.2.1) :=
            Prod.ext (by dsimp only [t_prev]; simp [hmod]) rfl
          exact hEq_e ▸ h3
    have hSpoke_out :
        (s.2.1, s.2.2[(j.val + 1) % s.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ∈
          annDirEdges K_int_all := by
      let jn : Fin s.2.2.length :=
        ⟨(j.val + 1) % s.2.2.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
      let t_next : AnnTri3 :=
        (s.2.1, s.2.2[jn.val]'jn.isLt,
         s.2.2[(jn.val + 1) % s.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jn.isLt)))
      have ht_next : t_next ∈ K_int_all :=
        List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem (List.mem_finRange jn)⟩
      exact List.mem_flatMap.mpr ⟨t_next, ht_next, by simp [t_next, jn]⟩
    exact ⟨hb_lt, ⟨B_s, hBs.mono hTri_in_cell⟩, hSide_tri,
      hSpoke_in, hSpoke_out, hMid_iff s hs j⟩

  have hBdry_all : annBdryCarrier K_int_all =
      (h_tilde '' {x : R3 | x 0 = c_slice ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}) ∪
      (h_tilde '' {x : R3 | x 0 = -c_slice ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}) :=
    core_tube_seam_bdry_carrier_eq h_tilde Φ_init Y_m c_slice c_rad p K_int_all
      hCont_ht hInj_ht hc_slice_pos hc_rad_pos hSeam_to_S hSeam_from_S hCar_all
      (fun t ht =>
        let h := hPerTri t ht
        ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)

  refine ⟨K_int_all, hOri_all, hCar_all, hBdry_all, fun t ht => ?_⟩
  have h := hPerTri t ht
  exact ⟨h.1, h.2.1, h.2.2.1⟩


theorem core_tube_winding_component_extraction (hWind : WindingEngineSpec)
    (h_tilde h_tilde_inv Φ_init : R3 → R3)
    (c_slice c_rad : ℝ) (p : ℝ × ℝ)
    (K_int_all : List AnnTri3)
    (hCont_ht : Continuous h_tilde)
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hGPA_Φ : ∀ i : Fin 3, IsGlobalPA (fun z => Φ_init z i))
    (hc_slice_pos : 0 < c_slice)
    (hc_rad_pos : 0 < c_rad)
    (hOri : IsOrientedTriSurf2 K_int_all)
    (hSub : annSurfCarrier K_int_all ⊆
      {z : R3 | |Φ_init z 0| ≤ c_slice ∧ max (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|) = c_rad})
    (hSeam_exact : ∀ x : R3, |x 0| = c_slice →
      max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad → Φ_init (h_tilde x) = x)
    (hBdry : annBdryCarrier K_int_all =
      (h_tilde '' {x : R3 | x 0 = c_slice ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}) ∪
      (h_tilde '' {x : R3 | x 0 = -c_slice ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}))
    (hSides : ∀ t ∈ K_int_all,
      (∃ B_t : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_init B_t (annTriSet t)) ∧
      ((∀ z ∈ annTriSet t, Φ_init z 1 - p.1 = c_rad) ∨
       (∀ z ∈ annTriSet t, Φ_init z 1 - p.1 = -c_rad) ∨
       (∀ z ∈ annTriSet t, Φ_init z 2 - p.2 = c_rad) ∨
       (∀ z ∈ annTriSet t, Φ_init z 2 - p.2 = -c_rad))) :
    ∃ K_int_0 : List AnnTri3,
      (∀ t ∈ K_int_0, t ∈ K_int_all) ∧
      K_int_0 ≠ [] ∧
      IsOrientedTriSurf2 K_int_0 ∧
      IsPreconnected (annSurfCarrier K_int_0) ∧
      annSurfCarrier K_int_0 ⊆ annSurfCarrier K_int_all ∧
      annBdryCarrier K_int_0 =
        (h_tilde '' {x : R3 | x 0 = c_slice ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}) ∪
        (h_tilde '' {x : R3 | x 0 = -c_slice ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}) :=
by
  have _ := hWind
  have _ := hLeft_ht
  have _ := hGPA_Φ
  have _ := hSub
  have hMemSurfVerts : ∀ (L : List AnnTri3) (v : R3),
      v ∈ annSurfVerts L ↔ ∃ t ∈ L, v ∈ ([t.1, t.2.1, t.2.2] : List R3) := by
    intro L v
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
  classical
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hR3_ext : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i <;> assumption

  let Q : ℝ → Set R3 := fun s =>
    {x : R3 | x 0 = s ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}
  let S_pos : Set R3 := h_tilde '' Q c_slice
  let S_neg : Set R3 := h_tilde '' Q (-c_slice)

  have hConvLo : ∀ {α β a c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a ≤ c → a ≤ d →
      a ≤ α * c + β * d := by
    intro α β a c d hα hβ hαβ hc hd
    calc a = (α + β) * a := by rw [hαβ, one_mul]
      _ = α * a + β * a := by ring
      _ ≤ α * c + β * d :=
        add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
  have hConvHi : ∀ {α β b c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → c ≤ b → d ≤ b →
      α * c + β * d ≤ b := by
    intro α β b c d hα hβ hαβ hc hd
    calc α * c + β * d
        ≤ α * b + β * b :=
          add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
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

  have hQ_preconn : ∀ s : ℝ, IsPreconnected (Q s) := by
    intro s
    let L_E : Set R3 := {x | s ≤ x 0 ∧ x 0 ≤ s ∧ p.1 + c_rad ≤ x 1 ∧ x 1 ≤ p.1 + c_rad ∧
      p.2 - c_rad ≤ x 2 ∧ x 2 ≤ p.2 + c_rad}
    let L_N : Set R3 := {x | s ≤ x 0 ∧ x 0 ≤ s ∧ p.1 - c_rad ≤ x 1 ∧ x 1 ≤ p.1 + c_rad ∧
      p.2 + c_rad ≤ x 2 ∧ x 2 ≤ p.2 + c_rad}
    let L_W : Set R3 := {x | s ≤ x 0 ∧ x 0 ≤ s ∧ p.1 - c_rad ≤ x 1 ∧ x 1 ≤ p.1 - c_rad ∧
      p.2 - c_rad ≤ x 2 ∧ x 2 ≤ p.2 + c_rad}
    let L_S : Set R3 := {x | s ≤ x 0 ∧ x 0 ≤ s ∧ p.1 - c_rad ≤ x 1 ∧ x 1 ≤ p.1 + c_rad ∧
      p.2 - c_rad ≤ x 2 ∧ x 2 ≤ p.2 - c_rad}
    have hPE : IsPreconnected L_E := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPN : IsPreconnected L_N := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPW : IsPreconnected L_W := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPS : IsPreconnected L_S := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hEN : IsPreconnected (L_E ∪ L_N) := by
      refine hPE.union (BraidClosure.mkR3 s (p.1 + c_rad) (p.2 + c_rad)) ?_ ?_ hPN
      · simp only [L_E, Set.mem_ofPred_eq, hMk0, hMk1, hMk2]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, by linarith, le_rfl⟩
      · simp only [L_N, Set.mem_ofPred_eq, hMk0, hMk1, hMk2]; exact ⟨le_rfl, le_rfl, by linarith, le_rfl, le_rfl, le_rfl⟩
    have hENW : IsPreconnected ((L_E ∪ L_N) ∪ L_W) := by
      refine hEN.union (BraidClosure.mkR3 s (p.1 - c_rad) (p.2 + c_rad)) ?_ ?_ hPW
      · right; simp only [L_N, Set.mem_ofPred_eq, hMk0, hMk1, hMk2]; exact ⟨le_rfl, le_rfl, le_rfl, by linarith, le_rfl, le_rfl⟩
      · simp only [L_W, Set.mem_ofPred_eq, hMk0, hMk1, hMk2]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, by linarith, le_rfl⟩
    have hENWS : IsPreconnected (((L_E ∪ L_N) ∪ L_W) ∪ L_S) := by
      refine hENW.union (BraidClosure.mkR3 s (p.1 - c_rad) (p.2 - c_rad)) ?_ ?_ hPS
      · right; simp only [L_W, Set.mem_ofPred_eq, hMk0, hMk1, hMk2]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, by linarith⟩
      · simp only [L_S, Set.mem_ofPred_eq, hMk0, hMk1, hMk2]; exact ⟨le_rfl, le_rfl, le_rfl, by linarith, le_rfl, le_rfl⟩
    have hEqQ : Q s = (((L_E ∪ L_N) ∪ L_W) ∪ L_S) := by
      ext x
      simp only [Q, L_E, L_N, L_W, L_S, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨hx0, hxm⟩
        have h1 : |x 1 - p.1| ≤ c_rad := by rw [← hxm]; exact le_max_left _ _
        have h2 : |x 2 - p.2| ≤ c_rad := by rw [← hxm]; exact le_max_right _ _
        rcases abs_le.mp h1 with ⟨h1a, h1b⟩
        rcases abs_le.mp h2 with ⟨h2a, h2b⟩
        rcases max_choice (|x 1 - p.1|) (|x 2 - p.2|) with hm1 | hm2
        · have heq1 : |x 1 - p.1| = c_rad := hm1.symm.trans hxm
          rcases (abs_eq (le_of_lt hc_rad_pos)).mp heq1 with hp1 | hn1
          · left; left; left; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
          · left; right; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
        · have heq2 : |x 2 - p.2| = c_rad := hm2.symm.trans hxm
          rcases (abs_eq (le_of_lt hc_rad_pos)).mp heq2 with hp2 | hn2
          · left; left; right; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
          · right; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · intro hx
        rcases hx with ((hE | hN) | hW) | hS
        · rcases hE with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          refine ⟨by linarith, le_antisymm (max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
            (abs_le.mpr ⟨by linarith, by linarith⟩)) ?_⟩
          exact le_trans (by linarith [le_abs_self (x 1 - p.1)]) (le_max_left _ _)
        · rcases hN with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          refine ⟨by linarith, le_antisymm (max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
            (abs_le.mpr ⟨by linarith, by linarith⟩)) ?_⟩
          exact le_trans (by linarith [le_abs_self (x 2 - p.2)]) (le_max_right _ _)
        · rcases hW with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          refine ⟨by linarith, le_antisymm (max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
            (abs_le.mpr ⟨by linarith, by linarith⟩)) ?_⟩
          exact le_trans (by linarith [neg_le_abs (x 1 - p.1)]) (le_max_left _ _)
        · rcases hS with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          refine ⟨by linarith, le_antisymm (max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
            (abs_le.mpr ⟨by linarith, by linarith⟩)) ?_⟩
          exact le_trans (by linarith [neg_le_abs (x 2 - p.2)]) (le_max_right _ _)
    rw [hEqQ]
    exact hENWS

  have hPre_pos : IsPreconnected S_pos := (hQ_preconn c_slice).image h_tilde hCont_ht.continuousOn
  have hPre_neg : IsPreconnected S_neg := (hQ_preconn (-c_slice)).image h_tilde hCont_ht.continuousOn

  let x_base : R3 := BraidClosure.mkR3 c_slice (p.1 + c_rad) (p.2 + c_rad)
  have hx_base_Q : x_base ∈ Q c_slice := by
    refine ⟨hMk0 _ _ _, ?_⟩
    rw [hMk1, hMk2]
    have hsub1 : p.1 + c_rad - p.1 = c_rad := by ring
    have hsub2 : p.2 + c_rad - p.2 = c_rad := by ring
    rw [hsub1, hsub2, abs_of_pos hc_rad_pos, max_self]
  let z_pos : R3 := h_tilde x_base
  have hz_pos : z_pos ∈ S_pos := ⟨x_base, hx_base_Q, rfl⟩

  have hEdgeMemTri : ∀ {L : List AnnTri3} {e : R3 × R3}, e ∈ annDirEdges L →
      ∃ t ∈ L, e ∈ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (R3 × R3)) ∧
        e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro L e he
    rcases List.mem_flatMap.mp he with ⟨t, ht, het⟩
    refine ⟨t, ht, het, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at het
      rcases het with rfl | rfl | rfl <;> simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at het
      rcases het with rfl | rfl | rfl <;> simp

  have hBdry_sub_Car : annBdryCarrier K_int_all ⊆ annSurfCarrier K_int_all := by
    rintro z ⟨e, he_b, hz_seg⟩
    obtain ⟨t, ht, _, he1, he2⟩ := hEdgeMemTri (List.mem_filter.mp he_b).1
    exact ⟨t, ht, (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ he1) (subset_convexHull ℝ _ he2) hz_seg⟩

  have hz_pos_car : z_pos ∈ annSurfCarrier K_int_all := by
    apply hBdry_sub_Car
    rw [hBdry]
    exact Or.inl hz_pos

  obtain ⟨t_base, ht_base, hz_pos_tri⟩ := hz_pos_car
  let u₀ : R3 := t_base.1
  let R_adj : R3 → R3 → Prop := fun x y =>
    (x, y) ∈ annDirEdges K_int_all ∨ (y, x) ∈ annDirEdges K_int_all
  have hR_symm : ∀ {x y : R3}, R_adj x y → R_adj y x := fun h => h.symm
  have hRTG_symm : ∀ {x y : R3}, Relation.ReflTransGen R_adj x y →
      Relation.ReflTransGen R_adj y x := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hR_symm hbc)).trans ih

  have hTriRel : ∀ t ∈ K_int_all, ∀ v ∈ ({t.1, t.2.1, t.2.2} : Set R3),
      Relation.ReflTransGen R_adj t.1 v ∧ Relation.ReflTransGen R_adj v t.1 := by
    intro t ht v hv
    have hFwd : Relation.ReflTransGen R_adj t.1 v := by
      rcases hv with rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (Or.inl (List.mem_flatMap.mpr ⟨t, ht, by simp⟩))
      · exact Relation.ReflTransGen.single (Or.inr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩))
    exact ⟨hFwd, hRTG_symm hFwd⟩

  let reachPred : AnnTri3 → Bool := fun t =>
    @decide (Relation.ReflTransGen R_adj u₀ t.1) (Classical.propDecidable _)
  let K_int_0 : List AnnTri3 := K_int_all.filter reachPred
  let K_rest : List AnnTri3 := K_int_all.filter (fun t => !reachPred t)

  have hMem0_iff : ∀ t : AnnTri3, t ∈ K_int_0 ↔ t ∈ K_int_all ∧ Relation.ReflTransGen R_adj u₀ t.1 := by
    intro t
    simp [K_int_0, reachPred]
  have hMemRest_iff : ∀ t : AnnTri3, t ∈ K_rest ↔ t ∈ K_int_all ∧ ¬ Relation.ReflTransGen R_adj u₀ t.1 := by
    intro t
    simp [K_rest, reachPred]

  have hSubList : ∀ t ∈ K_int_0, t ∈ K_int_all := fun t ht => ((hMem0_iff t).mp ht).1
  have ht_base_0 : t_base ∈ K_int_0 := (hMem0_iff t_base).mpr ⟨ht_base, Relation.ReflTransGen.refl⟩
  have hNe_0 : K_int_0 ≠ [] := List.ne_nil_of_mem ht_base_0
  have hz_pos_0 : z_pos ∈ annSurfCarrier K_int_0 := ⟨t_base, ht_base_0, hz_pos_tri⟩
  have hu₀_0 : u₀ ∈ annSurfCarrier K_int_0 :=
    ⟨t_base, ht_base_0, subset_convexHull ℝ _ (by simp [u₀])⟩
  have hSubCar_0 : annSurfCarrier K_int_0 ⊆ annSurfCarrier K_int_all := by
    rintro y ⟨t, ht, hy⟩
    exact ⟨t, hSubList t ht, hy⟩
  have hCar_union : annSurfCarrier K_int_all = annSurfCarrier K_int_0 ∪ annSurfCarrier K_rest := by
    ext y
    constructor
    · rintro ⟨t, ht, hy⟩
      by_cases hrt : Relation.ReflTransGen R_adj u₀ t.1
      · exact Or.inl ⟨t, (hMem0_iff t).mpr ⟨ht, hrt⟩, hy⟩
      · exact Or.inr ⟨t, (hMemRest_iff t).mpr ⟨ht, hrt⟩, hy⟩
    · rintro (⟨t, ht, hy⟩ | ⟨t, ht, hy⟩)
      · exact ⟨t, ((hMem0_iff t).mp ht).1, hy⟩
      · exact ⟨t, ((hMemRest_iff t).mp ht).1, hy⟩

  have hCompCar : ∀ L : List AnnTri3, IsCompact (annSurfCarrier L) := by
    intro L
    induction L with
    | nil =>
      have hEmp : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
      rw [hEmp]
      exact isCompact_empty
    | cons t ts ih =>
      have hCons : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext y
        simp only [annSurfCarrier, List.mem_cons, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨t', rfl | ht', hy⟩
          · exact Or.inl hy
          · exact Or.inr ⟨t', ht', hy⟩
        · rintro (hy | ⟨t', ht', hy⟩)
          · exact ⟨t, Or.inl rfl, hy⟩
          · exact ⟨t', Or.inr ht', hy⟩
      rw [hCons]
      have hTriComp : IsCompact (annTriSet t) :=
        Set.Finite.isCompact_convexHull (𝕜 := ℝ) ({t.1, t.2.1, t.2.2} : Set R3).toFinite
      exact hTriComp.union ih

  have hCl_0 : IsClosed (annSurfCarrier K_int_0) := (hCompCar K_int_0).isClosed
  have hCl_rest : IsClosed (annSurfCarrier K_rest) := (hCompCar K_rest).isClosed

  have hDisj_0_rest : Disjoint (annSurfCarrier K_int_0) (annSurfCarrier K_rest) := by
    rw [Set.disjoint_left]
    rintro y ⟨t₁, ht₁_0, hy₁⟩ ⟨t₂, ht₂_r, hy₂⟩
    obtain ⟨ht₁, hrt₁⟩ := (hMem0_iff t₁).mp ht₁_0
    obtain ⟨ht₂, hnrt₂⟩ := (hMemRest_iff t₂).mp ht₂_r
    have hVDisj : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hw₁ hw₂
      exact hnrt₂ ((hrt₁.trans (hTriRel t₁ ht₁ w hw₁).1).trans (hTriRel t₂ ht₂ w hw₂).2)
    have hy_inter : y ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hy₁, hy₂⟩
    rw [hOri.2.2.2.1 t₁ ht₁ t₂ ht₂, hVDisj, convexHull_empty] at hy_inter
    exact hy_inter

  have hDirSublist : ∀ (L : List AnnTri3),
      List.Sublist (annDirEdges (L.filter reachPred)) (annDirEdges L) := by
    intro L
    induction L with
    | nil => simp [annDirEdges]
    | cons t ts ih =>
      by_cases hp : reachPred t = true
      · simp only [List.filter_cons_of_pos hp, annDirEdges, List.flatMap_cons]
        exact ih.append_left _
      · simp only [List.filter_cons_of_neg hp, annDirEdges, List.flatMap_cons]
        exact ih.trans (List.sublist_append_right _ _)

  have hFilterMapEq : ∀ (L : List AnnTri3) (f : AnnTri3 → Option (R3 × R3)),
      (∀ t ∈ L, reachPred t = false → f t = none) →
      (L.filter reachPred).filterMap f = L.filterMap f := by
    intro L f hf
    induction L with
    | nil => rfl
    | cons t ts ih =>
      by_cases hp : reachPred t = true
      · rw [List.filter_cons_of_pos hp, List.filterMap_cons, List.filterMap_cons,
            ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]
      · have hpf : reachPred t = false := Bool.eq_false_iff.mpr hp
        rw [List.filter_cons_of_neg hp, List.filterMap_cons,
            hf t List.mem_cons_self hpf,
            ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]

  have hOri_0 : IsOrientedTriSurf2 K_int_0 := by
    refine ⟨hOri.1.filter reachPred, (hDirSublist K_int_all).nodup hOri.2.1,
      fun t ht => hOri.2.2.1 t (hSubList t ht),
      fun t₁ ht₁ t₂ ht₂ => hOri.2.2.2.1 t₁ (hSubList t₁ ht₁) t₂ (hSubList t₂ ht₂), ?_⟩
    intro v hv
    rcases (hMemSurfVerts K_int_0 v).mp hv with ⟨t_v, ht_v0, hv_tv⟩
    obtain ⟨ht_v, hrt_tv⟩ := (hMem0_iff t_v).mp ht_v0
    have hv_set : v ∈ ({t_v.1, t_v.2.1, t_v.2.2} : Set R3) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_tv
      rcases hv_tv with rfl | rfl | rfl <;> simp
    have hrt_v : Relation.ReflTransGen R_adj u₀ v :=
      hrt_tv.trans (hTriRel t_v ht_v v hv_set).1
    have hv_all : v ∈ annSurfVerts K_int_all :=
      (hMemSurfVerts K_int_all v).mpr ⟨t_v, ht_v, hv_tv⟩
    have hLinkEq : annLinkArrows K_int_0 v = annLinkArrows K_int_all v := by
      unfold annLinkArrows
      apply hFilterMapEq
      intro t ht hpf
      have hnrt_t : ¬ Relation.ReflTransGen R_adj u₀ t.1 := by
        simpa [reachPred] using hpf
      have hv_ne1 : v ≠ t.1 := fun h => hnrt_t (h ▸ hrt_v)
      have hv_ne2 : v ≠ t.2.1 := fun h =>
        hnrt_t (hrt_v.trans (h ▸ (hTriRel t ht t.2.1 (by simp)).2))
      have hv_ne3 : v ≠ t.2.2 := fun h =>
        hnrt_t (hrt_v.trans (h ▸ (hTriRel t ht t.2.2 (by simp)).2))
      simp [hv_ne1, hv_ne2, hv_ne3]
    rw [hLinkEq]
    exact hOri.2.2.2.2 v hv_all

  have hPre_0 : IsPreconnected (annSurfCarrier K_int_0) := by
    intro U V hU hV hCov hHitU hHitV
    by_contra hDisjUV
    have hTriAbsorb : ∀ {A B : Set R3}, IsOpen A → IsOpen B →
        annSurfCarrier K_int_0 ⊆ A ∪ B →
        ¬ (annSurfCarrier K_int_0 ∩ (A ∩ B)).Nonempty →
        ∀ t ∈ K_int_0, ∀ x ∈ annTriSet t, x ∈ A → annTriSet t ⊆ A := by
      intro A B hA hB hCovAB hEmpAB t ht x hx hxA y hy
      by_contra hy_notA
      have hyB : y ∈ B := by
        rcases hCovAB ⟨t, ht, hy⟩ with hyA | hyB
        · exact False.elim (hy_notA hyA)
        · exact hyB
      obtain ⟨z, hz_t, hzAB⟩ :=
        (convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)).isPreconnected A B hA hB
          (fun w hw => hCovAB ⟨t, ht, hw⟩) ⟨x, hx, hxA⟩ ⟨y, hy, hyB⟩
      exact hEmpAB ⟨z, ⟨t, ht, hz_t⟩, hzAB⟩
    have hWalkProp : ∀ {A B : Set R3}, IsOpen A → IsOpen B →
        annSurfCarrier K_int_0 ⊆ A ∪ B →
        ¬ (annSurfCarrier K_int_0 ∩ (A ∩ B)).Nonempty →
        u₀ ∈ A → ∀ x : R3, Relation.ReflTransGen R_adj u₀ x → x ∈ A := by
      intro A B hA hB hCovAB hEmpAB hu₀A x hWalk
      induction hWalk with
      | refl => exact hu₀A
      | tail h_uy h_yx ih =>
        obtain ⟨t, ht, hy_mem, hx_mem⟩ :
            ∃ t ∈ K_int_all, _ ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
              _ ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
          rcases h_yx with h_dir | h_rev
          · obtain ⟨t, ht, _, h1, h2⟩ := hEdgeMemTri h_dir
            exact ⟨t, ht, h1, h2⟩
          · obtain ⟨t, ht, _, h1, h2⟩ := hEdgeMemTri h_rev
            exact ⟨t, ht, h2, h1⟩
        have ht0 : t ∈ K_int_0 :=
          (hMem0_iff t).mpr ⟨ht, h_uy.trans (hTriRel t ht _ hy_mem).2⟩
        exact hTriAbsorb hA hB hCovAB hEmpAB t ht0 _
          (subset_convexHull ℝ _ hy_mem) ih (subset_convexHull ℝ _ hx_mem)
    rcases hCov hu₀_0 with hu₀U | hu₀V
    · obtain ⟨pV, ⟨tV, htV0, hpV_t⟩, hpV⟩ := hHitV
      have htV1_U : tV.1 ∈ U :=
        hWalkProp hU hV hCov hDisjUV hu₀U tV.1 ((hMem0_iff tV).mp htV0).2
      have hpV_U : pV ∈ U :=
        hTriAbsorb hU hV hCov hDisjUV tV htV0 tV.1
          (subset_convexHull ℝ _ (by simp)) htV1_U hpV_t
      exact hDisjUV ⟨pV, ⟨tV, htV0, hpV_t⟩, hpV_U, hpV⟩
    · have hCovVU : annSurfCarrier K_int_0 ⊆ V ∪ U := by
        rw [Set.union_comm]; exact hCov
      have hDisjVU : ¬ (annSurfCarrier K_int_0 ∩ (V ∩ U)).Nonempty := by
        rw [Set.inter_comm V U]; exact hDisjUV
      obtain ⟨pU, ⟨tU, htU0, hpU_t⟩, hpU⟩ := hHitU
      have htU1_V : tU.1 ∈ V :=
        hWalkProp hV hU hCovVU hDisjVU hu₀V tU.1 ((hMem0_iff tU).mp htU0).2
      have hpU_V : pU ∈ V :=
        hTriAbsorb hV hU hCovVU hDisjVU tU htU0 tU.1
          (subset_convexHull ℝ _ (by simp)) htU1_V hpU_t
      exact hDisjUV ⟨pU, ⟨tU, htU0, hpU_t⟩, hpU, hpU_V⟩

  have hDir0_sub : ∀ {e : R3 × R3}, e ∈ annDirEdges K_int_0 → e ∈ annDirEdges K_int_all := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨t, ht0, het⟩
    exact List.mem_flatMap.mpr ⟨t, hSubList t ht0, het⟩

  have hBdry_inter : annBdryCarrier K_int_0 = annBdryCarrier K_int_all ∩ annSurfCarrier K_int_0 := by
    ext z
    constructor
    · rintro ⟨e, he_b0, hz_seg⟩
      have he_dir0 : e ∈ annDirEdges K_int_0 := (List.mem_filter.mp he_b0).1
      have he_nrev0 : (e.2, e.1) ∉ annDirEdges K_int_0 := by
        have h := (List.mem_filter.mp he_b0).2
        simpa using h
      obtain ⟨t₀', ht₀'0, _, he1, he2⟩ := hEdgeMemTri he_dir0
      have hz_car0 : z ∈ annSurfCarrier K_int_0 :=
        ⟨t₀', ht₀'0, (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ he1) (subset_convexHull ℝ _ he2) hz_seg⟩
      have he_nrev_all : (e.2, e.1) ∉ annDirEdges K_int_all := by
        intro hrev_all
        rcases List.mem_flatMap.mp hrev_all with ⟨t', ht', het'⟩
        have he1_t' : e.1 ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at het'
          rcases het' with h | h | h
          · have h2 : e.1 = t'.2.1 := (Prod.mk.inj h).2; rw [h2]; simp
          · have h2 : e.1 = t'.2.2 := (Prod.mk.inj h).2; rw [h2]; simp
          · have h2 : e.1 = t'.1 := (Prod.mk.inj h).2; rw [h2]; simp
        obtain ⟨ht₀', hrt₀'⟩ := (hMem0_iff t₀').mp ht₀'0
        have hrt_t' : Relation.ReflTransGen R_adj u₀ t'.1 :=
          (hrt₀'.trans (hTriRel t₀' ht₀' e.1 he1).1).trans (hTriRel t' ht' e.1 he1_t').2
        have ht'0 : t' ∈ K_int_0 := (hMem0_iff t').mpr ⟨ht', hrt_t'⟩
        exact he_nrev0 (List.mem_flatMap.mpr ⟨t', ht'0, het'⟩)
      have he_ball : e ∈ annBdryEdges K_int_all := by
        unfold annBdryEdges
        exact List.mem_filter.mpr ⟨hDir0_sub he_dir0, by simpa using he_nrev_all⟩
      exact ⟨⟨e, he_ball, hz_seg⟩, hz_car0⟩
    · rintro ⟨⟨e, he_ball, hz_seg⟩, hz_car0⟩
      have he_dir : e ∈ annDirEdges K_int_all := (List.mem_filter.mp he_ball).1
      have he_nrev : (e.2, e.1) ∉ annDirEdges K_int_all := by
        have h := (List.mem_filter.mp he_ball).2
        simpa using h
      obtain ⟨t, ht, het, he1, he2⟩ := hEdgeMemTri he_dir
      have hz_t : z ∈ annTriSet t :=
        (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ he1) (subset_convexHull ℝ _ he2) hz_seg
      have ht0 : t ∈ K_int_0 := by
        by_cases hrt : Relation.ReflTransGen R_adj u₀ t.1
        · exact (hMem0_iff t).mpr ⟨ht, hrt⟩
        · exfalso
          exact Set.disjoint_left.mp hDisj_0_rest hz_car0 ⟨t, (hMemRest_iff t).mpr ⟨ht, hrt⟩, hz_t⟩
      have he_b0 : e ∈ annBdryEdges K_int_0 := by
        unfold annBdryEdges
        refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨t, ht0, het⟩, ?_⟩
        have hn0 : (e.2, e.1) ∉ annDirEdges K_int_0 := fun h0 => he_nrev (hDir0_sub h0)
        simpa using hn0
      exact ⟨e, he_b0, hz_seg⟩

  have hClosedAbsorb : ∀ {A : Set R3}, IsPreconnected A →
      A ⊆ annSurfCarrier K_int_0 ∪ annSurfCarrier K_rest →
      (A ∩ annSurfCarrier K_int_0).Nonempty →
      A ⊆ annSurfCarrier K_int_0 := by
    intro A hPreA hSubA hHitA x hxA
    by_contra hx_not0
    let U : Set R3 := (annSurfCarrier K_rest)ᶜ
    let V : Set R3 := (annSurfCarrier K_int_0)ᶜ
    have hSubUV : A ⊆ U ∪ V := by
      intro y _
      by_cases hy : y ∈ annSurfCarrier K_rest
      · exact Or.inr (Set.disjoint_right.mp hDisj_0_rest hy)
      · exact Or.inl hy
    obtain ⟨zA, hzA, hz0⟩ := hHitA
    have hHitAU : (A ∩ U).Nonempty := ⟨zA, hzA, Set.disjoint_left.mp hDisj_0_rest hz0⟩
    have hHitAV : (A ∩ V).Nonempty := ⟨x, hxA, hx_not0⟩
    obtain ⟨w, hwA, hwU, hwV⟩ :=
      hPreA U V hCl_rest.isOpen_compl hCl_0.isOpen_compl hSubUV hHitAU hHitAV
    rcases hSubA hwA with hw0 | hwr
    · exact hwV hw0
    · exact hwU hwr

  have hSp_sub_all : S_pos ⊆ annSurfCarrier K_int_0 ∪ annSurfCarrier K_rest := by
    rw [← hCar_union]
    exact fun z hz => hBdry_sub_Car (hBdry.symm ▸ Or.inl hz)
  have hSm_sub_all : S_neg ⊆ annSurfCarrier K_int_0 ∪ annSurfCarrier K_rest := by
    rw [← hCar_union]
    exact fun z hz => hBdry_sub_Car (hBdry.symm ▸ Or.inr hz)

  have hSp_sub : S_pos ⊆ annSurfCarrier K_int_0 :=
    hClosedAbsorb hPre_pos hSp_sub_all ⟨z_pos, hz_pos, hz_pos_0⟩

  by_cases hSm_hit : (S_neg ∩ annSurfCarrier K_int_0).Nonempty
  · have hSm_sub : S_neg ⊆ annSurfCarrier K_int_0 :=
      hClosedAbsorb hPre_neg hSm_sub_all hSm_hit
    have hBdry_0_eq : annBdryCarrier K_int_0 = S_pos ∪ S_neg := by
      rw [hBdry_inter, hBdry]
      exact Set.inter_eq_self_of_subset_left (Set.union_subset hSp_sub hSm_sub)
    exact ⟨K_int_0, hSubList, hNe_0, hOri_0, hPre_0, hSubCar_0, hBdry_0_eq⟩
  · exfalso
    have hBdry_only_pos : annBdryCarrier K_int_0 = S_pos := by
      ext z
      rw [hBdry_inter, hBdry]
      constructor
      · rintro ⟨hz_pn | hz_nn, hz0⟩
        · exact hz_pn
        · exact False.elim (hSm_hit ⟨z, hz_nn, hz0⟩)
      · intro hz_p
        exact ⟨Or.inl hz_p, hSp_sub hz_p⟩

    let ψ : R3 → ℤ := fun z => if p.2 < Φ_init z 2 then 1 else 0
    let eastPred : R3 × R3 → Prop := fun e =>
      Φ_init e.1 1 = p.1 + c_rad ∧ Φ_init e.2 1 = p.1 + c_rad
    let eastDiff : R3 × R3 → ℤ := fun e =>
      if eastPred e then ψ e.2 - ψ e.1 else 0

    have hEastAnti : ∀ e : R3 × R3, eastDiff (e.2, e.1) = -eastDiff e := by
      intro ⟨a, b⟩
      by_cases h : eastPred (a, b)
      · have h' : eastPred (b, a) := ⟨h.2, h.1⟩
        simp only [eastDiff, h, h', ↓reduceIte]
        omega
      · have h' : ¬ eastPred (b, a) := fun hba => h ⟨hba.2, hba.1⟩
        simp only [eastDiff, h, h', ↓reduceIte, neg_zero]

    have hTriEastZero : ∀ t ∈ K_int_0,
        eastDiff (t.1, t.2.1) + eastDiff (t.2.1, t.2.2) + eastDiff (t.2.2, t.1) = 0 := by
      intro t ht0
      have ha_t : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have hb_t : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have hc_t : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      rcases (hSides t (hSubList t ht0)).2 with hE | hW | hN | hS
      · have ha : Φ_init t.1 1 = p.1 + c_rad := by linarith [hE t.1 ha_t]
        have hb : Φ_init t.2.1 1 = p.1 + c_rad := by linarith [hE t.2.1 hb_t]
        have hc : Φ_init t.2.2 1 = p.1 + c_rad := by linarith [hE t.2.2 hc_t]
        have hp12 : eastPred (t.1, t.2.1) := ⟨ha, hb⟩
        have hp23 : eastPred (t.2.1, t.2.2) := ⟨hb, hc⟩
        have hp31 : eastPred (t.2.2, t.1) := ⟨hc, ha⟩
        simp only [eastDiff, hp12, hp23, hp31, ↓reduceIte]
        ring
      · have ha : Φ_init t.1 1 ≠ p.1 + c_rad := by linarith [hW t.1 ha_t]
        have hb : Φ_init t.2.1 1 ≠ p.1 + c_rad := by linarith [hW t.2.1 hb_t]
        have hc : Φ_init t.2.2 1 ≠ p.1 + c_rad := by linarith [hW t.2.2 hc_t]
        have hp12 : ¬ eastPred (t.1, t.2.1) := fun h => ha h.1
        have hp23 : ¬ eastPred (t.2.1, t.2.2) := fun h => hb h.1
        have hp31 : ¬ eastPred (t.2.2, t.1) := fun h => hc h.1
        simp [eastDiff, hp12, hp23, hp31]
      · have hb1 : ψ t.2.1 = ψ t.1 := by
          have h1 : Φ_init t.1 2 = p.2 + c_rad := by linarith [hN t.1 ha_t]
          have h2 : Φ_init t.2.1 2 = p.2 + c_rad := by linarith [hN t.2.1 hb_t]
          simp [ψ, h1, h2]
        have hc1 : ψ t.2.2 = ψ t.1 := by
          have h1 : Φ_init t.1 2 = p.2 + c_rad := by linarith [hN t.1 ha_t]
          have h3 : Φ_init t.2.2 2 = p.2 + c_rad := by linarith [hN t.2.2 hc_t]
          simp [ψ, h1, h3]
        dsimp only [eastDiff]
        rw [hb1, hc1]
        simp
      · have hb1 : ψ t.2.1 = ψ t.1 := by
          have h1 : Φ_init t.1 2 = p.2 - c_rad := by linarith [hS t.1 ha_t]
          have h2 : Φ_init t.2.1 2 = p.2 - c_rad := by linarith [hS t.2.1 hb_t]
          simp [ψ, h1, h2]
        have hc1 : ψ t.2.2 = ψ t.1 := by
          have h1 : Φ_init t.1 2 = p.2 - c_rad := by linarith [hS t.1 ha_t]
          have h3 : Φ_init t.2.2 2 = p.2 - c_rad := by linarith [hS t.2.2 hc_t]
          simp [ψ, h1, h3]
        dsimp only [eastDiff]
        rw [hb1, hc1]
        simp

    have hDirSumZero : ((annDirEdges K_int_0).map eastDiff).sum = 0 := by
      have hListZero : ∀ L : List AnnTri3,
          (∀ t ∈ L, eastDiff (t.1, t.2.1) + eastDiff (t.2.1, t.2.2) + eastDiff (t.2.2, t.1) = 0) →
          ((annDirEdges L).map eastDiff).sum = 0 := by
        intro L hL
        induction L with
        | nil => simp [annDirEdges]
        | cons t ts ih =>
          simp only [annDirEdges, List.flatMap_cons, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have ht := hL t List.mem_cons_self
          have hts := ih (fun t' ht' => hL t' (List.mem_cons_of_mem _ ht'))
          unfold annDirEdges at hts
          omega
      exact hListZero K_int_0 hTriEastZero

    let D_fin : Finset (R3 × R3) := (annDirEdges K_int_0).toFinset
    let B_list : List (R3 × R3) := annBdryEdges K_int_0
    have hBNodup : B_list.Nodup := hOri_0.2.1.filter _
    let B_fin : Finset (R3 × R3) := B_list.toFinset
    have hBfin_eq : B_fin = D_fin.filter (fun e => (e.2, e.1) ∉ D_fin) := by
      ext e
      simp [B_fin, B_list, annBdryEdges, D_fin]

    have hBdrySumZero : (B_list.map eastDiff).sum = 0 := by
      have hSumD : ∑ e ∈ D_fin, eastDiff e = 0 := by
        rw [List.sum_toFinset eastDiff hOri_0.2.1]
        exact hDirSumZero
      have hSumB : (B_list.map eastDiff).sum = ∑ e ∈ B_fin, eastDiff e := by
        rw [List.sum_toFinset eastDiff hBNodup]
      let I_fin : Finset (R3 × R3) := D_fin.filter (fun e => (e.2, e.1) ∈ D_fin)
      have hIntZero : ∑ e ∈ I_fin, eastDiff e = 0 := by
        have hEqSwap : ∑ e ∈ I_fin, eastDiff e = ∑ e ∈ I_fin, (-eastDiff e) := by
          refine Finset.sum_equiv (Equiv.prodComm R3 R3) ?_ ?_
          · rintro ⟨a, b⟩
            simp [I_fin, and_comm]
          · rintro ⟨a, b⟩ _
            change eastDiff (a, b) = -eastDiff (b, a)
            rw [hEastAnti (a, b), neg_neg]
        rw [Finset.sum_neg_distrib] at hEqSwap
        omega
      have hSplit := Finset.sum_filter_add_sum_filter_not D_fin (fun e => (e.2, e.1) ∈ D_fin) eastDiff
      dsimp only [I_fin] at hIntZero
      rw [hSumB, hBfin_eq]
      linarith [hSplit, hSumD, hIntZero]

    let π₁₂ : R3 → ℝ × ℝ := fun z => (Φ_init z 1, Φ_init z 2)
    let Sq_loop : Set (ℝ × ℝ) := {y : ℝ × ℝ | max (|y.1 - p.1|) (|y.2 - p.2|) = c_rad}
    let ι_pos : ℝ × ℝ → R3 := fun y => h_tilde (BraidClosure.mkR3 c_slice y.1 y.2)

    have hIota_Spos : ∀ y ∈ Sq_loop, ι_pos y ∈ S_pos ∧ π₁₂ (ι_pos y) = y := by
      intro y hy
      have hmk_Q : BraidClosure.mkR3 c_slice y.1 y.2 ∈ Q c_slice := ⟨hMk0 _ _ _, hy⟩
      have hΦ : Φ_init (ι_pos y) = BraidClosure.mkR3 c_slice y.1 y.2 :=
        hSeam_exact _ (by rw [hMk0, abs_of_pos hc_slice_pos]) hy
      refine ⟨⟨BraidClosure.mkR3 c_slice y.1 y.2, hmk_Q, rfl⟩, ?_⟩
      ext <;> simp [π₁₂, hΦ, hMk1, hMk2]

    have hPi_Spos : ∀ z ∈ S_pos, π₁₂ z ∈ Sq_loop ∧ ι_pos (π₁₂ z) = z := by
      rintro z ⟨x, ⟨hx0, hxm⟩, rfl⟩
      have hΦ : Φ_init (h_tilde x) = x :=
        hSeam_exact x (by rw [hx0, abs_of_pos hc_slice_pos]) hxm
      have hx_eq : BraidClosure.mkR3 c_slice (x 1) (x 2) = x :=
        hR3_ext (by rw [hMk0, hx0]) (hMk1 _ _ _) (hMk2 _ _ _)
      refine ⟨?_, ?_⟩
      · change max (|Φ_init (h_tilde x) 1 - p.1|) (|Φ_init (h_tilde x) 2 - p.2|) = c_rad
        rwa [hΦ]
      · dsimp only [ι_pos, π₁₂]
        rw [hΦ, hx_eq]

    have hPi_inj_Spos : ∀ {z₁ z₂ : R3}, z₁ ∈ S_pos → z₂ ∈ S_pos → π₁₂ z₁ = π₁₂ z₂ → z₁ = z₂ := by
      intro z₁ z₂ hz₁ hz₂ hEq
      calc z₁ = ι_pos (π₁₂ z₁) := (hPi_Spos z₁ hz₁).2.symm
        _ = ι_pos (π₁₂ z₂) := by rw [hEq]
        _ = z₂ := (hPi_Spos z₂ hz₂).2

    have hTriDistinct : ∀ t ∈ K_int_0, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
      intro t ht
      have hnc := hOri_0.2.2.1 t ht
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have hSet : ({t.1, t.2.1, t.2.2} : Set R3) = {t.2.1, t.2.2} := by ext x; simp [h]
        rw [hSet] at hnc
        exact hnc (collinear_pair ℝ t.2.1 t.2.2)
      · intro h
        have hSet : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by ext x; simp [h]
        rw [hSet] at hnc
        exact hnc (collinear_pair ℝ t.1 t.2.2)
      · intro h
        have hSet : ({t.1, t.2.1, t.2.2} : Set R3) = {t.2.2, t.2.1} := by ext x; simp [h]; tauto
        rw [hSet] at hnc
        exact hnc (collinear_pair ℝ t.2.2 t.2.1)

    have hTriHullInter : ∀ t ∈ K_int_0, ∀ s₁ s₂ : Finset R3,
        s₁ ⊆ ({t.1, t.2.1, t.2.2} : Finset R3) →
        s₂ ⊆ ({t.1, t.2.1, t.2.2} : Finset R3) →
        convexHull ℝ (s₁ : Set R3) ∩ convexHull ℝ (s₂ : Set R3) =
          convexHull ℝ ((s₁ : Set R3) ∩ (s₂ : Set R3)) := by
      intro t ht s₁ s₂ hs₁ hs₂
      obtain ⟨hab, hbc, hac⟩ := hTriDistinct t ht
      let V : Finset R3 := {t.1, t.2.1, t.2.2}
      have hAff3 : AffineIndependent ℝ ![t.1, t.2.1, t.2.2] :=
        affineIndependent_iff_not_collinear_set.mpr (hOri_0.2.2.1 t ht)
      let idx : V → Fin 3 := fun x =>
        if x.1 = t.1 then 0 else if x.1 = t.2.1 then 1 else 2
      have hComp : (![t.1, t.2.1, t.2.2] ∘ idx) = (Subtype.val : V → R3) := by
        funext ⟨val, hval⟩
        simp only [V, Finset.mem_insert, Finset.mem_singleton] at hval
        rcases hval with rfl | rfl | rfl
        · simp [idx]
        · simp [idx, hab.symm]
        · simp [idx, hac.symm, hbc.symm]
      have hIdxInj : Function.Injective idx := by
        intro x y hxy
        have hval : (![t.1, t.2.1, t.2.2] ∘ idx) x = (![t.1, t.2.1, t.2.2] ∘ idx) y :=
          congrArg ![t.1, t.2.1, t.2.2] hxy
        rw [hComp] at hval
        exact Subtype.ext hval
      have hAffV : AffineIndependent ℝ (Subtype.val : V → R3) := by
        rw [← hComp]
        exact hAff3.comp_embedding ⟨idx, hIdxInj⟩
      exact (hAffV.convexHull_inter hs₁ hs₂).symm

    have hSegInter : ∀ {e₁ e₂ : R3 × R3}, e₁ ∈ B_list → e₂ ∈ B_list →
        segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2 =
          convexHull ℝ (({e₁.1, e₁.2} : Set R3) ∩ {e₂.1, e₂.2}) := by
      intro e₁ e₂ he₁ he₂
      obtain ⟨t₁, ht₁, _, he₁1, he₁2⟩ := hEdgeMemTri (List.mem_filter.mp he₁).1
      obtain ⟨t₂, ht₂, _, he₂1, he₂2⟩ := hEdgeMemTri (List.mem_filter.mp he₂).1
      let V₁ : Finset R3 := {t₁.1, t₁.2.1, t₁.2.2}
      let V₂ : Finset R3 := {t₂.1, t₂.2.1, t₂.2.2}
      let E₁ : Finset R3 := {e₁.1, e₁.2}
      let E₂ : Finset R3 := {e₂.1, e₂.2}
      have hE₁_sub : E₁ ⊆ V₁ := by
        intro x hx
        simp only [E₁, Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [V₁, Finset.mem_insert, Finset.mem_singleton]
        rcases hx with rfl | rfl <;> simpa using ‹_›
      have hE₂_sub : E₂ ⊆ V₂ := by
        intro x hx
        simp only [E₂, Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [V₂, Finset.mem_insert, Finset.mem_singleton]
        rcases hx with rfl | rfl <;> simpa using ‹_›
      have hCoeV1 : (V₁ : Set R3) = {t₁.1, t₁.2.1, t₁.2.2} := by simp [V₁]
      have hCoeV2 : (V₂ : Set R3) = {t₂.1, t₂.2.1, t₂.2.2} := by simp [V₂]
      have hCoeE1 : (E₁ : Set R3) = {e₁.1, e₁.2} := by simp [E₁]
      have hCoeE2 : (E₂ : Set R3) = {e₂.1, e₂.2} := by simp [E₂]
      have hSub1 : convexHull ℝ (E₁ : Set R3) ⊆ annTriSet t₁ := by
        unfold annTriSet
        rw [← hCoeV1]
        exact convexHull_mono (Finset.coe_subset.mpr hE₁_sub)
      have hSub2 : convexHull ℝ (E₂ : Set R3) ⊆ annTriSet t₂ := by
        unfold annTriSet
        rw [← hCoeV2]
        exact convexHull_mono (Finset.coe_subset.mpr hE₂_sub)
      rw [← convexHull_pair (𝕜 := ℝ) e₁.1 e₁.2, ← convexHull_pair (𝕜 := ℝ) e₂.1 e₂.2,
          ← hCoeE1, ← hCoeE2]
      have hRewrite : convexHull ℝ (E₁ : Set R3) ∩ convexHull ℝ (E₂ : Set R3) =
          (convexHull ℝ (E₁ : Set R3) ∩ (annTriSet t₁ ∩ annTriSet t₂)) ∩ convexHull ℝ (E₂ : Set R3) := by
        ext x
        simp only [Set.mem_inter_iff]
        exact ⟨fun ⟨hx1, hx2⟩ => ⟨⟨hx1, hSub1 hx1, hSub2 hx2⟩, hx2⟩,
               fun ⟨⟨hx1, _⟩, hx2⟩ => ⟨hx1, hx2⟩⟩
      have hCl4 : annTriSet t₁ ∩ annTriSet t₂ = convexHull ℝ ((V₁ ∩ V₂ : Finset R3) : Set R3) := by
        rw [Finset.coe_inter]
        simpa [V₁, V₂] using hOri_0.2.2.2.1 t₁ ht₁ t₂ ht₂
      rw [hRewrite, hCl4]
      have hStep1 := hTriHullInter t₁ ht₁ E₁ (V₁ ∩ V₂) hE₁_sub Finset.inter_subset_left
      rw [← Finset.coe_inter] at hStep1
      rw [hStep1]
      have hSubMid : E₁ ∩ (V₁ ∩ V₂) ⊆ V₂ := fun x hx =>
        (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).2
      have hStep2 := hTriHullInter t₂ ht₂ (E₁ ∩ (V₁ ∩ V₂)) E₂ hSubMid hE₂_sub
      rw [hStep2]
      congr 1
      ext x
      simp only [Finset.coe_inter, E₁, E₂, Set.mem_inter_iff, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨⟨hx1, _⟩, hx2⟩ => ⟨hx1, hx2⟩,
             fun ⟨hx1, hx2⟩ => ⟨⟨hx1,
               by simpa [V₁] using hE₁_sub (by simp [E₁, hx1]),
               by simpa [V₂] using hE₂_sub (by simp [E₂, hx2])⟩, hx2⟩⟩

    have hBdryEdgeProps : ∀ e ∈ B_list,
        e.1 ≠ e.2 ∧
        e.1 ∈ annSurfVerts K_int_0 ∧
        e.2 ∈ annSurfVerts K_int_0 ∧
        segment ℝ e.1 e.2 ⊆ S_pos ∧
        e.1 ∈ S_pos ∧
        e.2 ∈ S_pos ∧
        π₁₂ e.1 ≠ π₁₂ e.2 ∧
        (∀ α ∈ Set.Icc (0 : ℝ) 1,
          π₁₂ ((1 - α) • e.1 + α • e.2) = (1 - α) • π₁₂ e.1 + α • π₁₂ e.2) := by
      rintro ⟨u, v⟩ he
      obtain ⟨t, ht, het, hu_t, hv_t⟩ := hEdgeMemTri (List.mem_filter.mp he).1
      obtain ⟨hab, hbc, hac⟩ := hTriDistinct t ht
      have hne : u ≠ v := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at het
        rcases het with h | h | h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hab
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hbc
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hac.symm
      have hu_v : u ∈ annSurfVerts K_int_0 := by
        refine (hMemSurfVerts K_int_0 u).mpr ⟨t, ht, ?_⟩
        rcases hu_t with rfl | rfl | rfl <;> simp
      have hv_v : v ∈ annSurfVerts K_int_0 := by
        refine (hMemSurfVerts K_int_0 v).mpr ⟨t, ht, ?_⟩
        rcases hv_t with rfl | rfl | rfl <;> simp
      have hSegS : segment ℝ u v ⊆ S_pos := by
        rw [← hBdry_only_pos]
        exact fun z hz => ⟨(u, v), he, hz⟩
      have hu_S : u ∈ S_pos := hSegS (left_mem_segment ℝ u v)
      have hv_S : v ∈ S_pos := hSegS (right_mem_segment ℝ u v)
      have hPi_ne : π₁₂ u ≠ π₁₂ v := fun hEq => hne (hPi_inj_Spos hu_S hv_S hEq)
      obtain ⟨B_t, hBt⟩ := (hSides t (hSubList t ht)).1
      have hSegTri : segment ℝ u v ⊆ annTriSet t :=
        (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ hu_t) (subset_convexHull ℝ _ hv_t)
      have hAffPi : ∀ α ∈ Set.Icc (0 : ℝ) 1,
          π₁₂ ((1 - α) • u + α • v) = (1 - α) • π₁₂ u + α • π₁₂ v := by
        intro α hα
        have hz_seg : (1 - α) • u + α • v ∈ segment ℝ u v :=
          ⟨1 - α, α, by linarith [hα.2], hα.1, by ring, rfl⟩
        have hΦz : Φ_init ((1 - α) • u + α • v) =
            (1 - α) • Φ_init u + α • Φ_init v := by
          rw [hBt (hSegTri hz_seg),
              hBt (hSegTri (left_mem_segment ℝ u v)),
              hBt (hSegTri (right_mem_segment ℝ u v))]
          simpa [AffineMap.lineMap_apply_module] using AffineMap.apply_lineMap B_t u v α
        ext <;> simp [π₁₂, hΦz]
      exact ⟨hne, hu_v, hv_v, hSegS, hu_S, hv_S, hPi_ne, hAffPi⟩

    have hDirOut_iff : ∀ v w : R3,
        (v, w) ∈ annDirEdges K_int_0 ↔ w ∈ (annLinkArrows K_int_0 v).map Prod.fst := by
      intro v w
      constructor
      · intro hvw
        rcases List.mem_flatMap.mp hvw with ⟨t, ht, hmem⟩
        obtain ⟨hab, hbc, hac⟩ := hTriDistinct t ht
        refine List.mem_map.mpr ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          refine ⟨(t.2.1, t.2.2), ?_, rfl⟩
          unfold annLinkArrows
          exact List.mem_filterMap.mpr ⟨t, ht, by simp⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          refine ⟨(t.2.2, t.1), ?_, rfl⟩
          unfold annLinkArrows
          exact List.mem_filterMap.mpr ⟨t, ht, by simp [hab.symm]⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          refine ⟨(t.1, t.2.1), ?_, rfl⟩
          unfold annLinkArrows
          exact List.mem_filterMap.mpr ⟨t, ht, by simp [hac.symm, hbc.symm]⟩
      · intro hw
        rcases List.mem_map.mp hw with ⟨q, hq, rfl⟩
        unfold annLinkArrows at hq
        rcases List.mem_filterMap.mp hq with ⟨t, ht, htq⟩
        by_cases h1 : v = t.1
        · have hd1 : @decide (v = t.1) (Classical.propDecidable _) = true :=
            @decide_eq_true _ (Classical.propDecidable _) h1
          rw [ite_eq_left hd1] at htq
          injection htq with hq_eq
          rw [← hq_eq, h1]
          exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
        · have hd1 : @decide (v = t.1) (Classical.propDecidable _) = false :=
            @decide_eq_false _ (Classical.propDecidable _) h1
          rw [ite_eq_right (by simp [hd1])] at htq
          by_cases h2 : v = t.2.1
          · have hd2 : @decide (v = t.2.1) (Classical.propDecidable _) = true :=
              @decide_eq_true _ (Classical.propDecidable _) h2
            rw [ite_eq_left hd2] at htq
            injection htq with hq_eq
            rw [← hq_eq, h2]
            exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
          · have hd2 : @decide (v = t.2.1) (Classical.propDecidable _) = false :=
              @decide_eq_false _ (Classical.propDecidable _) h2
            rw [ite_eq_right (by simp [hd2])] at htq
            by_cases h3 : v = t.2.2
            · have hd3 : @decide (v = t.2.2) (Classical.propDecidable _) = true :=
                @decide_eq_true _ (Classical.propDecidable _) h3
              rw [ite_eq_left hd3] at htq
              injection htq with hq_eq
              rw [← hq_eq, h3]
              exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
            · have hd3 : @decide (v = t.2.2) (Classical.propDecidable _) = false :=
                @decide_eq_false _ (Classical.propDecidable _) h3
              rw [ite_eq_right (by simp [hd3])] at htq
              exact nomatch htq

    have hDirIn_iff : ∀ v w : R3,
        (w, v) ∈ annDirEdges K_int_0 ↔ w ∈ (annLinkArrows K_int_0 v).map Prod.snd := by
      intro v w
      constructor
      · intro hwv
        rcases List.mem_flatMap.mp hwv with ⟨t, ht, hmem⟩
        obtain ⟨hab, hbc, hac⟩ := hTriDistinct t ht
        refine List.mem_map.mpr ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          refine ⟨(t.2.2, t.1), ?_, rfl⟩
          unfold annLinkArrows
          exact List.mem_filterMap.mpr ⟨t, ht, by simp [hab.symm]⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          refine ⟨(t.1, t.2.1), ?_, rfl⟩
          unfold annLinkArrows
          exact List.mem_filterMap.mpr ⟨t, ht, by simp [hac.symm, hbc.symm]⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          refine ⟨(t.2.1, t.2.2), ?_, rfl⟩
          unfold annLinkArrows
          exact List.mem_filterMap.mpr ⟨t, ht, by simp⟩
      · intro hw
        rcases List.mem_map.mp hw with ⟨q, hq, rfl⟩
        unfold annLinkArrows at hq
        rcases List.mem_filterMap.mp hq with ⟨t, ht, htq⟩
        by_cases h1 : v = t.1
        · have hd1 : @decide (v = t.1) (Classical.propDecidable _) = true :=
            @decide_eq_true _ (Classical.propDecidable _) h1
          rw [ite_eq_left hd1] at htq
          injection htq with hq_eq
          rw [← hq_eq, h1]
          exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
        · have hd1 : @decide (v = t.1) (Classical.propDecidable _) = false :=
            @decide_eq_false _ (Classical.propDecidable _) h1
          rw [ite_eq_right (by simp [hd1])] at htq
          by_cases h2 : v = t.2.1
          · have hd2 : @decide (v = t.2.1) (Classical.propDecidable _) = true :=
              @decide_eq_true _ (Classical.propDecidable _) h2
            rw [ite_eq_left hd2] at htq
            injection htq with hq_eq
            rw [← hq_eq, h2]
            exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
          · have hd2 : @decide (v = t.2.1) (Classical.propDecidable _) = false :=
              @decide_eq_false _ (Classical.propDecidable _) h2
            rw [ite_eq_right (by simp [hd2])] at htq
            by_cases h3 : v = t.2.2
            · have hd3 : @decide (v = t.2.2) (Classical.propDecidable _) = true :=
                @decide_eq_true _ (Classical.propDecidable _) h3
              rw [ite_eq_left hd3] at htq
              injection htq with hq_eq
              rw [← hq_eq, h3]
              exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
            · have hd3 : @decide (v = t.2.2) (Classical.propDecidable _) = false :=
                @decide_eq_false _ (Classical.propDecidable _) h3
              rw [ite_eq_right (by simp [hd3])] at htq
              exact nomatch htq

    have hFanDeg : ∀ v ∈ annSurfVerts K_int_0,
        (∀ w : R3, (v, w) ∉ B_list ∧ (w, v) ∉ B_list) ∨
        (∃ w_in w_out : R3,
          w_in ≠ w_out ∧ w_in ≠ v ∧ w_out ≠ v ∧
          (∀ w : R3, (w, v) ∈ B_list ↔ w = w_in) ∧
          (∀ w : R3, (v, w) ∈ B_list ↔ w = w_out)) := by
      intro v hv
      obtain ⟨us, hus_nodup, hv_not_us, hCyc | hLin⟩ := hOri_0.2.2.2.2 v hv
      · left
        obtain ⟨hk3, hPerm⟩ := hCyc
        have hOut_us : ∀ w : R3, (v, w) ∈ annDirEdges K_int_0 ↔ w ∈ us := by
          intro w
          rw [hDirOut_iff, (hPerm.map Prod.fst).mem_iff, List.map_map]
          simp only [Function.comp_apply, List.mem_map, List.mem_finRange, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact List.getElem_mem _
          · intro hw
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
            exact ⟨⟨j, hj⟩, rfl⟩
        have hIn_us : ∀ w : R3, (w, v) ∈ annDirEdges K_int_0 ↔ w ∈ us := by
          intro w
          rw [hDirIn_iff, (hPerm.map Prod.snd).mem_iff, List.map_map]
          simp only [Function.comp_apply, List.mem_map, List.mem_finRange, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact List.getElem_mem _
          · intro hw
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
            have hk_pos : 0 < us.length := by omega
            let i_val : ℕ := (j + us.length - 1) % us.length
            have hi : i_val < us.length := Nat.mod_lt _ hk_pos
            refine ⟨⟨i_val, hi⟩, ?_⟩
            have hmod : (i_val + 1) % us.length = j := by
              dsimp only [i_val]
              rw [Nat.mod_add_mod]
              have hsub : j + us.length - 1 + 1 = j + us.length := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
            simp [hmod]
        intro w
        constructor
        · intro hB
          have h1 : (v, w) ∈ annDirEdges K_int_0 := (List.mem_filter.mp hB).1
          have h2 : (w, v) ∉ annDirEdges K_int_0 := by simpa using (List.mem_filter.mp hB).2
          exact h2 ((hIn_us w).mpr ((hOut_us w).mp h1))
        · intro hB
          have h1 : (w, v) ∈ annDirEdges K_int_0 := (List.mem_filter.mp hB).1
          have h2 : (v, w) ∉ annDirEdges K_int_0 := by simpa using (List.mem_filter.mp hB).2
          exact h2 ((hOut_us w).mpr ((hIn_us w).mp h1))
      · right
        obtain ⟨hk2, hPerm⟩ := hLin
        let k := us.length
        let w_out : R3 := us[0]'(by omega)
        let w_in : R3 := us[k - 1]'(by omega)
        have hOut_idx : ∀ w : R3, (v, w) ∈ annDirEdges K_int_0 ↔
            ∃ i : Fin (k - 1), us[i.val]'(by omega) = w := by
          intro w
          rw [hDirOut_iff, (hPerm.map Prod.fst).mem_iff, List.map_map]
          simp [k]
        have hIn_idx : ∀ w : R3, (w, v) ∈ annDirEdges K_int_0 ↔
            ∃ j : Fin (k - 1), us[j.val + 1]'(by omega) = w := by
          intro w
          rw [hDirIn_iff, (hPerm.map Prod.snd).mem_iff, List.map_map]
          simp [k]
        have hNodupInj : ∀ {a b : ℕ} (ha : a < k) (hb : b < k),
            us[a]'ha = us[b]'hb → a = b :=
          fun ha hb hEq => (hus_nodup.getElem_inj_iff (hi := ha) (hj := hb)).mp hEq
        have hw_in_ne_out : w_in ≠ w_out := by
          intro hEq
          have hidx := hNodupInj (by omega) (by omega) hEq
          omega
        have hw_in_ne_v : w_in ≠ v := fun hEq => hv_not_us (hEq ▸ List.getElem_mem _)
        have hw_out_ne_v : w_out ≠ v := fun hEq => hv_not_us (hEq ▸ List.getElem_mem _)
        refine ⟨w_in, w_out, hw_in_ne_out, hw_in_ne_v, hw_out_ne_v, ?_, ?_⟩
        · intro w
          simp only [B_list, annBdryEdges, List.mem_filter, decide_eq_true_eq, hIn_idx, hOut_idx]
          constructor
          · rintro ⟨⟨j, rfl⟩, hNotOut⟩
            by_cases hj : j.val + 1 = k - 1
            · simp [w_in, hj]
            · exfalso
              exact hNotOut ⟨⟨j.val + 1, by omega⟩, rfl⟩
          · rintro rfl
            refine ⟨⟨⟨k - 2, by omega⟩, ?_⟩, ?_⟩
            · have hsub : k - 2 + 1 = k - 1 := by omega
              simp [w_in, hsub]
            · rintro ⟨i, hiEq⟩
              have hidx := hNodupInj (by omega) (by omega) hiEq
              omega
        · intro w
          simp only [B_list, annBdryEdges, List.mem_filter, decide_eq_true_eq, hOut_idx, hIn_idx]
          constructor
          · rintro ⟨⟨i, rfl⟩, hNotIn⟩
            by_cases hi0 : i.val = 0
            · simp [w_out, hi0]
            · exfalso
              refine hNotIn ⟨⟨i.val - 1, by omega⟩, ?_⟩
              have hsub : i.val - 1 + 1 = i.val := by omega
              simp [hsub]
          · rintro rfl
            refine ⟨⟨⟨0, by omega⟩, rfl⟩, ?_⟩
            rintro ⟨j, hjEq⟩
            have hidx := hNodupInj (by omega) (by omega) hjEq
            omega

    let q_NE : ℝ × ℝ := (p.1 + c_rad, p.2 + c_rad)
    have hq_NE_sq : q_NE ∈ Sq_loop := by
      change max (|(p.1 + c_rad) - p.1|) (|(p.2 + c_rad) - p.2|) = c_rad
      have h1 : p.1 + c_rad - p.1 = c_rad := by ring
      have h2 : p.2 + c_rad - p.2 = c_rad := by ring
      rw [h1, h2, abs_of_pos hc_rad_pos, max_self]
    let v_NE : R3 := ι_pos q_NE
    have hv_NE_Spos : v_NE ∈ S_pos := (hIota_Spos q_NE hq_NE_sq).1
    have hPi_vNE : π₁₂ v_NE = q_NE := (hIota_Spos q_NE hq_NE_sq).2

    have hv_NE_bdry : v_NE ∈ annBdryCarrier K_int_0 := by
      rwa [hBdry_only_pos]
    obtain ⟨e_ne, he_ne_B, hv_NE_seg⟩ := hv_NE_bdry
    obtain ⟨_, he_ne1_v, he_ne2_v, _, he_ne1_S, he_ne2_S, hPi_ne_ne, hAff_ene⟩ :=
      hBdryEdgeProps e_ne he_ne_B

    have hv_NE_end : v_NE = e_ne.1 ∨ v_NE = e_ne.2 := by
      rcases hv_NE_seg with ⟨a, b, ha, hb, hab1, hv_comb⟩
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq] at hv_comb
      have hb_Icc : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
      have hPi_comb : (1 - b) • π₁₂ e_ne.1 + b • π₁₂ e_ne.2 = q_NE := by
        rw [← hAff_ene b hb_Icc, hv_comb, hPi_vNE]
      have hSq1 : (π₁₂ e_ne.1).1 ≤ p.1 + c_rad ∧ (π₁₂ e_ne.1).2 ≤ p.2 + c_rad := by
        have hm := (hPi_Spos e_ne.1 he_ne1_S).1
        have hle1 : |(π₁₂ e_ne.1).1 - p.1| ≤ c_rad := by rw [← hm]; exact le_max_left _ _
        have hle2 : |(π₁₂ e_ne.1).2 - p.2| ≤ c_rad := by rw [← hm]; exact le_max_right _ _
        exact ⟨by linarith [(abs_le.mp hle1).2], by linarith [(abs_le.mp hle2).2]⟩
      have hSq2 : (π₁₂ e_ne.2).1 ≤ p.1 + c_rad ∧ (π₁₂ e_ne.2).2 ≤ p.2 + c_rad := by
        have hm := (hPi_Spos e_ne.2 he_ne2_S).1
        have hle1 : |(π₁₂ e_ne.2).1 - p.1| ≤ c_rad := by rw [← hm]; exact le_max_left _ _
        have hle2 : |(π₁₂ e_ne.2).2 - p.2| ≤ c_rad := by rw [← hm]; exact le_max_right _ _
        exact ⟨by linarith [(abs_le.mp hle1).2], by linarith [(abs_le.mp hle2).2]⟩
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · left
        rw [← hv_comb]; simp
      · rcases eq_or_lt_of_le hb_Icc.2 with rfl | hb_lt1
        · right
          rw [← hv_comb]; simp
        · exfalso
          have hCoord1 : (1 - b) * (π₁₂ e_ne.1).1 + b * (π₁₂ e_ne.2).1 = p.1 + c_rad :=
            congrArg Prod.fst hPi_comb
          have hCoord2 : (1 - b) * (π₁₂ e_ne.1).2 + b * (π₁₂ e_ne.2).2 = p.2 + c_rad :=
            congrArg Prod.snd hPi_comb
          have hEq1 : (π₁₂ e_ne.1).1 = (π₁₂ e_ne.2).1 := by
            nlinarith [hSq1.1, hSq2.1]
          have hEq2 : (π₁₂ e_ne.1).2 = (π₁₂ e_ne.2).2 := by
            nlinarith [hSq1.2, hSq2.2]
          exact hPi_ne_ne (Prod.ext hEq1 hEq2)

    have hv_NE_verts : v_NE ∈ annSurfVerts K_int_0 := by
      rcases hv_NE_end with h | h <;> [rw [h]; rw [h]] <;> assumption

    let E_fin : Finset (R3 × R3) := B_fin.filter eastPred
    let V_fin : Finset R3 := (annSurfVerts K_int_0).toFinset

    have hSumFiber : (B_list.map eastDiff).sum =
        ∑ v ∈ V_fin, ψ v * (((E_fin.filter (fun e => e.2 = v)).card : ℤ) -
                            ((E_fin.filter (fun e => e.1 = v)).card : ℤ)) := by
      rw [← List.sum_toFinset eastDiff hBNodup]
      change ∑ e ∈ B_fin, (if eastPred e then ψ e.2 - ψ e.1 else 0) = _
      have hFilt : ∑ e ∈ B_fin, (if eastPred e then ψ e.2 - ψ e.1 else 0) =
          ∑ e ∈ E_fin, (ψ e.2 - ψ e.1) := by
        rw [← Finset.sum_filter]
      rw [hFilt, Finset.sum_sub_distrib]
      have hMap1 : ∀ e ∈ E_fin, e.1 ∈ V_fin := fun e he =>
        List.mem_toFinset.mpr (hBdryEdgeProps e (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)).2.1
      have hMap2 : ∀ e ∈ E_fin, e.2 ∈ V_fin := fun e he =>
        List.mem_toFinset.mpr (hBdryEdgeProps e (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)).2.2.1
      have hSnd : ∑ e ∈ E_fin, ψ e.2 =
          ∑ v ∈ V_fin, ψ v * ((E_fin.filter (fun e => e.2 = v)).card : ℤ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) hMap2]
        refine Finset.sum_congr rfl fun v _ => ?_
        calc ∑ e ∈ E_fin.filter (fun e => e.2 = v), ψ e.2
            = ∑ _e ∈ E_fin.filter (fun e => e.2 = v), ψ v :=
                Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
          _ = ((E_fin.filter (fun e => e.2 = v)).card : ℤ) * ψ v := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = ψ v * ((E_fin.filter (fun e => e.2 = v)).card : ℤ) := mul_comm _ _
      have hFst : ∑ e ∈ E_fin, ψ e.1 =
          ∑ v ∈ V_fin, ψ v * ((E_fin.filter (fun e => e.1 = v)).card : ℤ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) hMap1]
        refine Finset.sum_congr rfl fun v _ => ?_
        calc ∑ e ∈ E_fin.filter (fun e => e.1 = v), ψ e.1
            = ∑ _e ∈ E_fin.filter (fun e => e.1 = v), ψ v :=
                Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
          _ = ((E_fin.filter (fun e => e.1 = v)).card : ℤ) * ψ v := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = ψ v * ((E_fin.filter (fun e => e.1 = v)).card : ℤ) := mul_comm _ _
      rw [hSnd, hFst, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring

    have hSingleAtVNE : (B_list.map eastDiff).sum =
        ψ v_NE * (((E_fin.filter (fun e => e.2 = v_NE)).card : ℤ) -
                  ((E_fin.filter (fun e => e.1 = v_NE)).card : ℤ)) := by
      rw [hSumFiber]
      refine Finset.sum_eq_single v_NE ?_ ?_
      · intro v hv_V hv_ne
        have hv_verts : v ∈ annSurfVerts K_int_0 := List.mem_toFinset.mp hv_V
        by_cases hp2 : p.2 < Φ_init v 2
        · by_cases hTouch : (E_fin.filter (fun e => e.2 = v) ∪ E_fin.filter (fun e => e.1 = v)).Nonempty
          · obtain ⟨e_star, he_star_u⟩ := hTouch
            have he_star_E : e_star ∈ E_fin := by
              rcases Finset.mem_union.mp he_star_u with h | h <;> exact (Finset.mem_filter.mp h).1
            have he_star_B : e_star ∈ B_list :=
              List.mem_toFinset.mp (Finset.mem_filter.mp he_star_E).1
            have he_star_pred : eastPred e_star := (Finset.mem_filter.mp he_star_E).2
            have hv_end : e_star.2 = v ∨ e_star.1 = v := by
              rcases Finset.mem_union.mp he_star_u with h | h
              · exact Or.inl (Finset.mem_filter.mp h).2
              · exact Or.inr (Finset.mem_filter.mp h).2
            have hv_1 : Φ_init v 1 = p.1 + c_rad := by
              rcases hv_end with rfl | rfl
              · exact he_star_pred.2
              · exact he_star_pred.1
            have hv_Spos : v ∈ S_pos := by
              obtain ⟨_, _, _, _, hS1, hS2, _, _⟩ := hBdryEdgeProps e_star he_star_B
              rcases hv_end with rfl | rfl <;> assumption
            have hv_2_le : Φ_init v 2 ≤ p.2 + c_rad := by
              have hm := (hPi_Spos v hv_Spos).1
              have hle : |Φ_init v 2 - p.2| ≤ c_rad := by rw [← hm]; exact le_max_right _ _
              linarith [(abs_le.mp hle).2]
            have hv_2_lt : Φ_init v 2 < p.2 + c_rad := by
              rcases lt_or_eq_of_le hv_2_le with hlt | heq
              · exact hlt
              · exfalso
                have hPi_eq : π₁₂ v = π₁₂ v_NE := by
                  rw [hPi_vNE]
                  exact Prod.ext hv_1 heq
                exact hv_ne (hPi_inj_Spos hv_Spos hv_NE_Spos hPi_eq)
            have hForcedEast : ∀ e ∈ B_list, (e.1 = v ∨ e.2 = v) → eastPred e := by
              intro e he hv_e
              obtain ⟨t, ht, _, he1_t, he2_t⟩ := hEdgeMemTri (List.mem_filter.mp he).1
              have he1_tri : e.1 ∈ annTriSet t := subset_convexHull ℝ _ he1_t
              have he2_tri : e.2 ∈ annTriSet t := subset_convexHull ℝ _ he2_t
              have hv_tri : v ∈ annTriSet t := by
                rcases hv_e with h | h <;> [rw [← h]; rw [← h]] <;> assumption
              rcases (hSides t (hSubList t ht)).2 with hE | hW | hN | hS
              · exact ⟨by linarith [hE e.1 he1_tri], by linarith [hE e.2 he2_tri]⟩
              · exfalso; linarith [hW v hv_tri]
              · exfalso; linarith [hN v hv_tri]
              · exfalso; linarith [hS v hv_tri]
            rcases hFanDeg v hv_verts with hNoB | ⟨w_in, w_out, _, _, _, hInB, hOutB⟩
            · exfalso
              have he_pair : (e_star.1, e_star.2) ∈ B_list := he_star_B
              rcases hv_end with hv_eq | hv_eq
              · rw [hv_eq] at he_pair; exact (hNoB e_star.1).2 he_pair
              · rw [hv_eq] at he_pair; exact (hNoB e_star.2).1 he_pair
            · have hInSet : E_fin.filter (fun e => e.2 = v) = {(w_in, v)} := by
                ext ⟨a, b⟩
                simp only [E_fin, B_fin, Finset.mem_filter, List.mem_toFinset,
                  Finset.mem_singleton, Prod.mk.injEq]
                constructor
                · rintro ⟨⟨hab_B, _⟩, hb_eq⟩
                  rw [hb_eq] at hab_B
                  exact ⟨(hInB a).mp hab_B, hb_eq⟩
                · rintro ⟨ha_eq, hb_eq⟩
                  rw [ha_eq, hb_eq]
                  have hB_in : (w_in, v) ∈ B_list := (hInB w_in).mpr rfl
                  exact ⟨⟨hB_in, hForcedEast (w_in, v) hB_in (Or.inr rfl)⟩, rfl⟩
              have hOutSet : E_fin.filter (fun e => e.1 = v) = {(v, w_out)} := by
                ext ⟨a, b⟩
                simp only [E_fin, B_fin, Finset.mem_filter, List.mem_toFinset,
                  Finset.mem_singleton, Prod.mk.injEq]
                constructor
                · rintro ⟨⟨hab_B, _⟩, ha_eq⟩
                  rw [ha_eq] at hab_B
                  exact ⟨ha_eq, (hOutB b).mp hab_B⟩
                · rintro ⟨ha_eq, hb_eq⟩
                  rw [ha_eq, hb_eq]
                  have hB_out : (v, w_out) ∈ B_list := (hOutB w_out).mpr rfl
                  exact ⟨⟨hB_out, hForcedEast (v, w_out) hB_out (Or.inl rfl)⟩, rfl⟩
              rw [hInSet, hOutSet, Finset.card_singleton, Finset.card_singleton]
              ring
          · rw [Finset.not_nonempty_iff_eq_empty] at hTouch
            have h1_emp : E_fin.filter (fun e => e.2 = v) = ∅ :=
              (Finset.union_eq_empty.mp hTouch).1
            have h2_emp : E_fin.filter (fun e => e.1 = v) = ∅ :=
              (Finset.union_eq_empty.mp hTouch).2
            simp [h1_emp, h2_emp]
        · simp [ψ, hp2]
      · intro hv_not
        exact False.elim (hv_not (List.mem_toFinset.mpr hv_NE_verts))

    have hΦ_vNE1 : Φ_init v_NE 1 = p.1 + c_rad := congrArg Prod.fst hPi_vNE
    have hΦ_vNE2 : Φ_init v_NE 2 = p.2 + c_rad := congrArg Prod.snd hPi_vNE
    have hψ_vNE : ψ v_NE = 1 := by
      dsimp only [ψ]
      rw [ite_eq_left (by linarith [hΦ_vNE2])]

    rcases hFanDeg v_NE hv_NE_verts with hNoB_NE | ⟨w_in, w_out, hw_in_ne_out, hw_in_ne_v, hw_out_ne_v, hInB_NE, hOutB_NE⟩
    · exfalso
      have he_pair : (e_ne.1, e_ne.2) ∈ B_list := he_ne_B
      rcases hv_NE_end with h | h
      · rw [← h] at he_pair
        exact (hNoB_NE e_ne.2).1 he_pair
      · rw [← h] at he_pair
        exact (hNoB_NE e_ne.1).2 he_pair
    · let e_in : R3 × R3 := (w_in, v_NE)
      let e_out : R3 × R3 := (v_NE, w_out)
      have he_in_B : e_in ∈ B_list := (hInB_NE w_in).mpr rfl
      have he_out_B : e_out ∈ B_list := (hOutB_NE w_out).mpr rfl

      have hSegInterNE : segment ℝ v_NE w_in ∩ segment ℝ v_NE w_out = {v_NE} := by
        rw [segment_symm ℝ v_NE w_in]
        have hInt := hSegInter he_in_B he_out_B
        dsimp only [e_in, e_out] at hInt
        have hSetEq : ({w_in, v_NE} : Set R3) ∩ {v_NE, w_out} = {v_NE} := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hx1 | hx1, hx2 | hx2⟩
            · exact hx2
            · exfalso; exact hw_in_ne_out (hx1.symm.trans hx2)
            · exact hx1
            · exact hx1
          · rintro rfl
            exact ⟨Or.inr rfl, Or.inl rfl⟩
        rw [hInt, hSetEq, convexHull_singleton]

      obtain ⟨_, _, _, _, hw_in_Spos, _, _, hAff_in_raw⟩ := hBdryEdgeProps e_in he_in_B
      obtain ⟨_, _, _, _, _, hw_out_Spos, _, hAff_out⟩ := hBdryEdgeProps e_out he_out_B

      have hAff_in : ∀ α ∈ Set.Icc (0 : ℝ) 1,
          π₁₂ ((1 - α) • v_NE + α • w_in) = (1 - α) • q_NE + α • π₁₂ w_in := by
        intro α hα
        have h1α : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
        have hraw := hAff_in_raw (1 - α) h1α
        dsimp only [e_in] at hraw
        have hsub : 1 - (1 - α) = α := by ring
        rw [hsub, add_comm (α • w_in), add_comm (α • π₁₂ w_in), hPi_vNE] at hraw
        exact hraw

      have hAff_out' : ∀ α ∈ Set.Icc (0 : ℝ) 1,
          π₁₂ ((1 - α) • v_NE + α • w_out) = (1 - α) • q_NE + α • π₁₂ w_out := by
        intro α hα
        have hraw := hAff_out α hα
        dsimp only [e_out] at hraw
        rwa [hPi_vNE] at hraw

      have hSegIn_Spos : segment ℝ v_NE w_in ⊆ S_pos := by
        rw [segment_symm ℝ v_NE w_in]
        exact (hBdryEdgeProps e_in he_in_B).2.2.2.1
      have hSegOut_Spos : segment ℝ v_NE w_out ⊆ S_pos :=
        (hBdryEdgeProps e_out he_out_B).2.2.2.1

      have hSideAtNE : ∀ {e : R3 × R3} {w : R3}, e ∈ B_list →
          (e = (w, v_NE) ∨ e = (v_NE, w)) → w ∈ S_pos → w ≠ v_NE →
          (eastPred e ∧ ∃ d : ℝ, 0 < d ∧ π₁₂ w = q_NE - d • ((0 : ℝ), (1 : ℝ))) ∨
          (¬ eastPred e ∧ ∃ d : ℝ, 0 < d ∧ π₁₂ w = q_NE - d • ((1 : ℝ), (0 : ℝ))) := by
        intro e w he hw_form hw_S hw_ne
        obtain ⟨t, ht, _, he1_t, he2_t⟩ := hEdgeMemTri (List.mem_filter.mp he).1
        have he1_tri : e.1 ∈ annTriSet t := subset_convexHull ℝ _ he1_t
        have he2_tri : e.2 ∈ annTriSet t := subset_convexHull ℝ _ he2_t
        have hvNE_tri : v_NE ∈ annTriSet t := by
          rcases hw_form with rfl | rfl <;> assumption
        have hw_tri : w ∈ annTriSet t := by
          rcases hw_form with rfl | rfl <;> assumption
        have hPi_w_ne : π₁₂ w ≠ q_NE := fun hEq =>
          hw_ne (hPi_inj_Spos hw_S hv_NE_Spos (hEq.trans hPi_vNE.symm))
        have hm_w := (hPi_Spos w hw_S).1
        have hw1_le : Φ_init w 1 ≤ p.1 + c_rad := by
          have hle : |Φ_init w 1 - p.1| ≤ c_rad := by rw [← hm_w]; exact le_max_left _ _
          linarith [(abs_le.mp hle).2]
        have hw2_le : Φ_init w 2 ≤ p.2 + c_rad := by
          have hle : |Φ_init w 2 - p.2| ≤ c_rad := by rw [← hm_w]; exact le_max_right _ _
          linarith [(abs_le.mp hle).2]
        rcases (hSides t (hSubList t ht)).2 with hE | hW | hN | hS
        · left
          have hw1_eq : Φ_init w 1 = p.1 + c_rad := by linarith [hE w hw_tri]
          have hw2_lt : Φ_init w 2 < p.2 + c_rad := by
            rcases lt_or_eq_of_le hw2_le with hlt | heq
            · exact hlt
            · exact False.elim (hPi_w_ne (Prod.ext hw1_eq heq))
          refine ⟨⟨by linarith [hE e.1 he1_tri], by linarith [hE e.2 he2_tri]⟩,
            (p.2 + c_rad) - Φ_init w 2, by linarith, ?_⟩
          ext <;> simp [π₁₂, q_NE, hw1_eq]
        · exfalso; linarith [hW v_NE hvNE_tri]
        · right
          have hw2_eq : Φ_init w 2 = p.2 + c_rad := by linarith [hN w hw_tri]
          have hw1_lt : Φ_init w 1 < p.1 + c_rad := by
            rcases lt_or_eq_of_le hw1_le with hlt | heq
            · exact hlt
            · exact False.elim (hPi_w_ne (Prod.ext heq hw2_eq))
          have hNotEast : ¬ eastPred e := by
            rcases hw_form with rfl | rfl
            · intro hp; linarith [hp.1]
            · intro hp; linarith [hp.2]
          refine ⟨hNotEast, (p.1 + c_rad) - Φ_init w 1, by linarith, ?_⟩
          ext <;> simp [π₁₂, q_NE, hw2_eq]
        · exfalso; linarith [hS v_NE hvNE_tri]

      have hRayStep : ∀ {w₁ w₂ : R3} {d₁ d₂ : ℝ} {u_dir : ℝ × ℝ},
          w₂ ∈ S_pos → w₂ ≠ v_NE →
          segment ℝ v_NE w₁ ⊆ S_pos →
          segment ℝ v_NE w₁ ∩ segment ℝ v_NE w₂ = {v_NE} →
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            π₁₂ ((1 - α) • v_NE + α • w₁) = (1 - α) • q_NE + α • π₁₂ w₁) →
          0 < d₁ → 0 < d₂ → d₂ ≤ d₁ →
          π₁₂ w₁ = q_NE - d₁ • u_dir →
          π₁₂ w₂ = q_NE - d₂ • u_dir →
          False := by
        intro w₁ w₂ d₁ d₂ u_dir hw₂_S hw₂_ne hSeg1_S hInter hAff1 hd₁ hd₂ hdle hPi1 hPi2
        let α : ℝ := d₂ / d₁
        have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (le_of_lt hd₂) (le_of_lt hd₁), (div_le_one hd₁).mpr hdle⟩
        let z_α : R3 := (1 - α) • v_NE + α • w₁
        have hz_seg1 : z_α ∈ segment ℝ v_NE w₁ :=
          ⟨1 - α, α, by linarith [hα_Icc.2], hα_Icc.1, by ring, rfl⟩
        have hPi_z : π₁₂ z_α = π₁₂ w₂ := by
          dsimp only [z_α]
          rw [hAff1 α hα_Icc, hPi1, hPi2]
          have hmul : α * d₁ = d₂ := div_mul_cancel₀ d₂ (ne_of_gt hd₁)
          ext <;> simp <;>
            linarith [congrArg (· * u_dir.1) hmul, congrArg (· * u_dir.2) hmul]
        have hz_eq_w₂ : z_α = w₂ := hPi_inj_Spos (hSeg1_S hz_seg1) hw₂_S hPi_z
        rw [hz_eq_w₂] at hz_seg1
        have hw₂_inter : w₂ ∈ segment ℝ v_NE w₁ ∩ segment ℝ v_NE w₂ :=
          ⟨hz_seg1, right_mem_segment ℝ v_NE w₂⟩
        rw [hInter, Set.mem_singleton_iff] at hw₂_inter
        exact hw₂_ne hw₂_inter

      have hRayNoBoth : ∀ {u_dir : ℝ × ℝ} {d₁ d₂ : ℝ},
          0 < d₁ → 0 < d₂ →
          π₁₂ w_in = q_NE - d₁ • u_dir →
          π₁₂ w_out = q_NE - d₂ • u_dir →
          False := by
        intro u_dir d₁ d₂ hd₁ hd₂ hPi1 hPi2
        rcases le_total d₂ d₁ with hdle | hdle
        · exact hRayStep hw_out_Spos hw_out_ne_v hSegIn_Spos hSegInterNE hAff_in
            hd₁ hd₂ hdle hPi1 hPi2
        · have hSegSwap : segment ℝ v_NE w_out ∩ segment ℝ v_NE w_in = {v_NE} := by
            rw [Set.inter_comm]; exact hSegInterNE
          exact hRayStep hw_in_Spos hw_in_ne_v hSegOut_Spos hSegSwap hAff_out'
            hd₂ hd₁ hdle hPi2 hPi1

      have hCardIn : (E_fin.filter (fun e => e.2 = v_NE)).card =
          if eastPred e_in then 1 else 0 := by
        by_cases hP : eastPred e_in
        · have hSet : E_fin.filter (fun e => e.2 = v_NE) = {e_in} := by
            ext ⟨a, b⟩
            simp only [E_fin, B_fin, e_in, Finset.mem_filter, List.mem_toFinset,
              Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨hab_B, _⟩, hb_eq⟩
              rw [hb_eq] at hab_B
              exact ⟨(hInB_NE a).mp hab_B, hb_eq⟩
            · rintro ⟨ha_eq, hb_eq⟩
              rw [ha_eq, hb_eq]
              exact ⟨⟨he_in_B, hP⟩, rfl⟩
          rw [hSet, Finset.card_singleton, ite_eq_left hP]
        · have hSet : E_fin.filter (fun e => e.2 = v_NE) = ∅ := by
            ext ⟨a, b⟩
            simp only [E_fin, B_fin, Finset.mem_filter, List.mem_toFinset]
            constructor
            · rintro ⟨⟨hab_B, hab_P⟩, hb_eq⟩
              exfalso
              rw [hb_eq] at hab_B hab_P
              have ha : a = w_in := (hInB_NE a).mp hab_B
              rw [ha] at hab_P
              exact hP hab_P
            · intro h
              exact nomatch h
          rw [hSet, Finset.card_empty, ite_eq_right hP]

      have hCardOut : (E_fin.filter (fun e => e.1 = v_NE)).card =
          if eastPred e_out then 1 else 0 := by
        by_cases hP : eastPred e_out
        · have hSet : E_fin.filter (fun e => e.1 = v_NE) = {e_out} := by
            ext ⟨a, b⟩
            simp only [E_fin, B_fin, e_out, Finset.mem_filter, List.mem_toFinset,
              Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨hab_B, _⟩, ha_eq⟩
              rw [ha_eq] at hab_B
              exact ⟨ha_eq, (hOutB_NE b).mp hab_B⟩
            · rintro ⟨ha_eq, hb_eq⟩
              rw [ha_eq, hb_eq]
              exact ⟨⟨he_out_B, hP⟩, rfl⟩
          rw [hSet, Finset.card_singleton, ite_eq_left hP]
        · have hSet : E_fin.filter (fun e => e.1 = v_NE) = ∅ := by
            ext ⟨a, b⟩
            simp only [E_fin, B_fin, Finset.mem_filter, List.mem_toFinset]
            constructor
            · rintro ⟨⟨hab_B, hab_P⟩, ha_eq⟩
              exfalso
              rw [ha_eq] at hab_B hab_P
              have hb : b = w_out := (hOutB_NE b).mp hab_B
              rw [hb] at hab_P
              exact hP hab_P
            · intro h
              exact nomatch h
          rw [hSet, Finset.card_empty, ite_eq_right hP]

      have hInChoice := hSideAtNE he_in_B (Or.inl rfl) hw_in_Spos hw_in_ne_v
      have hOutChoice := hSideAtNE he_out_B (Or.inr rfl) hw_out_Spos hw_out_ne_v

      rw [hSingleAtVNE, hψ_vNE, one_mul, hCardIn, hCardOut] at hBdrySumZero
      rcases hInChoice with ⟨hInE, d₁, hd₁, hPi1⟩ | ⟨hInN, d₁, hd₁, hPi1⟩
      · rcases hOutChoice with ⟨hOutE, d₂, hd₂, hPi2⟩ | ⟨hOutN, _, _, _⟩
        · exact hRayNoBoth hd₁ hd₂ hPi1 hPi2
        · simp [hInE, hOutN] at hBdrySumZero
      · rcases hOutChoice with ⟨hOutE, _, _, _⟩ | ⟨hOutN, d₂, hd₂, hPi2⟩
        · simp [hInN, hOutE] at hBdrySumZero
        · exact hRayNoBoth hd₁ hd₂ hPi1 hPi2


theorem domain_two_band_square_sleeve_surf (p : ℝ × ℝ) (x_a r_a x_b r_b x_c r_c : ℝ)
    (h_ab : x_a < x_b) (h_bc : x_b < x_c)
    (hr_a : 0 < r_a) (hr_b : 0 < r_b) (hr_c : 0 < r_c) :
    let T_dom := buildSquareSleeve p x_a r_a x_b r_b x_c r_c
    T_dom ≠ [] ∧
    IsOrientedTriSurf2 T_dom ∧
    IsPreconnected (annSurfCarrier T_dom) ∧
    annSurfCarrier T_dom =
      ({x : R3 | x_a ≤ x 0 ∧ x 0 ≤ x_b ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) =
            (1 - (x 0 - x_a) / (x_b - x_a)) * r_a + ((x 0 - x_a) / (x_b - x_a)) * r_b} ∪
       {x : R3 | x_b ≤ x 0 ∧ x 0 ≤ x_c ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) =
            (1 - (x 0 - x_b) / (x_c - x_b)) * r_b + ((x 0 - x_b) / (x_c - x_b)) * r_c}) ∧
    annBdryCarrier T_dom =
      ({x : R3 | x 0 = x_a ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_a} ∪
       {x : R3 | x 0 = x_c ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_c}) ∧
    (∀ e ∈ annBdryEdges T_dom,
      ((∀ y ∈ segment ℝ e.1 e.2, y 0 = x_a) ∧
        ((∀ y ∈ segment ℝ e.1 e.2, y 1 - p.1 = r_a) ∨
         (∀ y ∈ segment ℝ e.1 e.2, y 1 - p.1 = -r_a) ∨
         (∀ y ∈ segment ℝ e.1 e.2, y 2 - p.2 = r_a) ∨
         (∀ y ∈ segment ℝ e.1 e.2, y 2 - p.2 = -r_a))) ∨
      ((∀ y ∈ segment ℝ e.1 e.2, y 0 = x_c) ∧
        ((∀ y ∈ segment ℝ e.1 e.2, y 1 - p.1 = r_c) ∨
         (∀ y ∈ segment ℝ e.1 e.2, y 1 - p.1 = -r_c) ∨
         (∀ y ∈ segment ℝ e.1 e.2, y 2 - p.2 = r_c) ∨
         (∀ y ∈ segment ℝ e.1 e.2, y 2 - p.2 = -r_c)))) :=
by
  intro T_dom
  
  
  
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun x y z => by
    simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun x y z => by
    simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun x y z => by
    simp [BraidClosure.mkR3]
  have hExt3 : ∀ {u w : R3}, u 0 = w 0 → u 1 = w 1 → u 2 = w 2 → u = w := by
    intro u w h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hF0 : ∀ h, (⟨0, h⟩ : Fin 4) = 0 := fun _ => rfl
  have hF1 : ∀ h, (⟨1, h⟩ : Fin 4) = 1 := fun _ => rfl
  have hF2 : ∀ h, (⟨2, h⟩ : Fin 4) = 2 := fun _ => rfl
  have hF3 : ∀ h, (⟨3, h⟩ : Fin 4) = 3 := fun _ => rfl
  have hCR0 : ∀ x₀ r : ℝ, sleeveCornerRing p x₀ r 0 = BraidClosure.mkR3 x₀ (p.1 + r) (p.2 - r) :=
    fun _ _ => rfl
  have hCR1 : ∀ x₀ r : ℝ, sleeveCornerRing p x₀ r 1 = BraidClosure.mkR3 x₀ (p.1 + r) (p.2 + r) :=
    fun _ _ => rfl
  have hCR2 : ∀ x₀ r : ℝ, sleeveCornerRing p x₀ r 2 = BraidClosure.mkR3 x₀ (p.1 - r) (p.2 + r) :=
    fun _ _ => rfl
  have hCR3 : ∀ x₀ r : ℝ, sleeveCornerRing p x₀ r 3 = BraidClosure.mkR3 x₀ (p.1 - r) (p.2 - r) :=
    fun _ _ => rfl

  let rotLin : R3 →ₗ[ℝ] R3 := {
    toFun := fun v => BraidClosure.mkR3 (v 0) (-v 2) (v 1)
    map_add' := fun u v => hExt3
      (by simp [hMk0])
      (by simp [hMk1]; ring)
      (by simp [hMk2])
    map_smul' := fun c v => hExt3
      (by simp [hMk0])
      (by simp [hMk1])
      (by simp [hMk2])
  }
  let rotAff : R3 →ᵃ[ℝ] R3 := {
    toFun := fun x => BraidClosure.mkR3 (x 0) (p.1 - (x 2 - p.2)) (p.2 + (x 1 - p.1))
    linear := rotLin
    map_vadd' := fun q v => hExt3
      (by simp [rotLin, hMk0])
      (by simp [rotLin, hMk1]; ring)
      (by simp [rotLin, hMk2]; ring)
  }
  have hRotAff0 : ∀ x : R3, (rotAff x) 0 = x 0 := fun x => hMk0 _ _ _
  have hRotAff1 : ∀ x : R3, (rotAff x) 1 = p.1 - (x 2 - p.2) := fun x => hMk1 _ _ _
  have hRotAff2 : ∀ x : R3, (rotAff x) 2 = p.2 + (x 1 - p.1) := fun x => hMk2 _ _ _

  let rotIter : ℕ → (R3 →ᵃ[ℝ] R3) := fun k =>
    Nat.rec (AffineMap.id ℝ R3) (fun _ acc => rotAff.comp acc) k
  have hRotIter_zero : ∀ x : R3, rotIter 0 x = x := fun _ => rfl
  have hRotIter_succ : ∀ (k : ℕ) (x : R3), rotIter (k + 1) x = rotAff (rotIter k x) :=
    fun _ _ => rfl
  have hRotIter_add : ∀ (a b : ℕ) (x : R3), rotIter (a + b) x = rotIter a (rotIter b x) := by
    intro a b x
    induction a with
    | zero => rw [Nat.zero_add, hRotIter_zero]
    | succ a ih => rw [Nat.succ_add, hRotIter_succ, hRotIter_succ, ih]
  have hRotIter4 : ∀ x : R3, rotIter 4 x = x := by
    intro x
    apply hExt3
    · simp only [hRotIter_succ, hRotIter_zero, hRotAff0]
    · simp only [hRotIter_succ, hRotIter_zero, hRotAff1, hRotAff2]; ring
    · simp only [hRotIter_succ, hRotIter_zero, hRotAff1, hRotAff2]; ring
  have hRotAff_inj : Function.Injective rotAff := by
    intro x y hxy
    calc x = rotIter 4 x := (hRotIter4 x).symm
      _ = rotIter 3 (rotAff x) := rfl
      _ = rotIter 3 (rotAff y) := by rw [hxy]
      _ = rotIter 4 y := rfl
      _ = y := hRotIter4 y
  have hRotIter_inj : ∀ k : ℕ, Function.Injective (rotIter k) := by
    intro k
    induction k with
    | zero => exact Function.injective_id
    | succ k ih =>
      intro x y hxy
      exact ih (hRotAff_inj hxy)
  have hRotIter_coord0 : ∀ (k : ℕ) (x : R3), (rotIter k x) 0 = x 0 := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih => rw [hRotIter_succ, hRotAff0, ih]
  have hRotIter_mp : ∀ (k : ℕ) (x : R3),
      max (|(rotIter k x) 1 - p.1|) (|(rotIter k x) 2 - p.2|) =
        max (|x 1 - p.1|) (|x 2 - p.2|) := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hRotIter_succ, hRotAff1, hRotAff2]
      have h1 : |(p.1 - ((rotIter k x) 2 - p.2)) - p.1| = |(rotIter k x) 2 - p.2| := by
        rw [show (p.1 - ((rotIter k x) 2 - p.2)) - p.1 = -((rotIter k x) 2 - p.2) by ring, abs_neg]
      have h2 : |(p.2 + ((rotIter k x) 1 - p.1)) - p.2| = |(rotIter k x) 1 - p.1| := by
        rw [show (p.2 + ((rotIter k x) 1 - p.1)) - p.2 = (rotIter k x) 1 - p.1 by ring]
      rw [h1, h2, max_comm, ih]

  let next4 : Fin 4 → Fin 4 := fun j => ⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  let prev4 : Fin 4 → Fin 4 := fun j => ⟨(j.val + 3) % 4, Nat.mod_lt _ (by decide)⟩
  have hN0 : next4 0 = 1 := rfl
  have hN1 : next4 1 = 2 := rfl
  have hN2 : next4 2 = 3 := rfl
  have hN3 : next4 3 = 0 := rfl

  have hRotCorner : ∀ (x₀ r : ℝ) (j : Fin 4),
      rotAff (sleeveCornerRing p x₀ r j) = sleeveCornerRing p x₀ r (next4 j) := by
    intro x₀ r j
    fin_cases j <;> simp only [hF0, hF1, hF2, hF3, hN0, hN1, hN2, hN3] <;> apply hExt3 <;>
      simp only [hCR0, hCR1, hCR2, hCR3, hRotAff0, hRotAff1, hRotAff2, hMk0, hMk1, hMk2] <;> ring
  have hRotRing : ∀ (k : ℕ) (x₀ r : ℝ) (j : Fin 4),
      rotIter k (sleeveCornerRing p x₀ r j) =
        sleeveCornerRing p x₀ r ⟨(j.val + k) % 4, Nat.mod_lt _ (by decide)⟩ := by
    intro k x₀ r j
    induction k with
    | zero =>
      change sleeveCornerRing p x₀ r j = _
      congr 1; ext; simp [Nat.mod_eq_of_lt j.isLt]
    | succ k ih =>
      rw [hRotIter_succ, ih, hRotCorner]
      congr 1; ext; dsimp [next4]; omega
  have hRotRing0 : ∀ (x₀ r : ℝ) (j : Fin 4),
      rotIter j.val (sleeveCornerRing p x₀ r 0) = sleeveCornerRing p x₀ r j := by
    intro x₀ r j
    rw [hRotRing]
    congr 1; ext; simp [Nat.mod_eq_of_lt j.isLt]
  have hRotRing1 : ∀ (x₀ r : ℝ) (j : Fin 4),
      rotIter j.val (sleeveCornerRing p x₀ r 1) = sleeveCornerRing p x₀ r (next4 j) := by
    intro x₀ r j
    rw [hRotRing]
    congr 1; ext; dsimp [next4]; omega
  have hRing0 : ∀ (x₀ r : ℝ) (j : Fin 4), (sleeveCornerRing p x₀ r j) 0 = x₀ := by
    intro x₀ r j
    fin_cases j <;> simp only [hF0, hF1, hF2, hF3, hCR0, hCR1, hCR2, hCR3, hMk0]

  let xRing : Fin 3 → ℝ := fun i =>
    if i.val = 0 then x_a else if i.val = 1 then x_b else x_c
  let rRing : Fin 3 → ℝ := fun i =>
    if i.val = 0 then r_a else if i.val = 1 then r_b else r_c
  let V : Fin 3 → Fin 4 → R3 := fun i j => sleeveCornerRing p (xRing i) (rRing i) j
  let Idx := Fin 3 × Fin 4
  let f : Idx → R3 := fun q => V q.1 q.2

  have hf : Function.Injective f := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have hx_eq : xRing i₁ = xRing i₂ := by
      have h0 := congrArg (fun v : R3 => v 0) heq
      simpa only [f, V, hRing0] using h0
    have hi : i₁ = i₂ := by
      fin_cases i₁ <;> fin_cases i₂ <;> simp [xRing] at hx_eq ⊢ <;> linarith
    subst hi
    have hr_pos : 0 < rRing i₁ := by
      fin_cases i₁ <;> simp [rRing, hr_a, hr_b, hr_c]
    have h1 := congrArg (fun v : R3 => v 1) heq
    have h2 := congrArg (fun v : R3 => v 2) heq
    have hj : j₁ = j₂ := by
      fin_cases j₁ <;> fin_cases j₂ <;> dsimp only [f, V] at h1 h2 ⊢ <;>
        simp only [hF0, hF1, hF2, hF3, hCR0, hCR1, hCR2, hCR3, hMk1, hMk2] at h1 h2 ⊢ <;>
        linarith
    rw [hj]

  
  
  
  let idxBand : Fin 3 → Fin 3 → List (Idx × Idx × Idx) := fun i_lo i_hi =>
    (List.finRange 4).flatMap fun j =>
      [((i_lo, j), (i_lo, next4 j), (i_hi, next4 j)),
       ((i_lo, j), (i_hi, next4 j), (i_hi, j))]
  let idxTris : List (Idx × Idx × Idx) := idxBand 0 1 ++ idxBand 1 2
  let idxDirEdges : List (Idx × Idx) :=
    idxTris.flatMap fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
  let mapTri : (Idx × Idx × Idx) → AnnTri3 := fun τ => (f τ.1, f τ.2.1, f τ.2.2)

  have hMapTri_inj : Function.Injective mapTri := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    simp only [mapTri, Prod.mk.injEq] at h
    exact Prod.ext (hf h.1) (Prod.ext (hf h.2.1) (hf h.2.2))
  have hProd_inj : Function.Injective (Prod.map f f) := hf.prodMap hf

  have hT_map : T_dom = idxTris.map mapTri := rfl
  have hDir_map : annDirEdges T_dom = idxDirEdges.map (Prod.map f f) := rfl

  have hIdxTris_ne : idxTris ≠ [] := by decide
  have hT_ne : T_dom ≠ [] := by
    rw [hT_map]
    intro h
    exact hIdxTris_ne (List.map_eq_nil_iff.mp h)
  have hIdxTris_nodup : idxTris.Nodup := by decide
  have hT_nodup : T_dom.Nodup := by
    rw [hT_map]
    exact hIdxTris_nodup.map hMapTri_inj
  have hIdxDir_nodup : idxDirEdges.Nodup := by decide
  have hDir_nodup : (annDirEdges T_dom).Nodup := by
    rw [hDir_map]
    exact hIdxDir_nodup.map hProd_inj

  have hBdryEdges_eq : annBdryEdges T_dom =
      ((List.finRange 4).map fun j => (V 0 j, V 0 (next4 j))) ++
      ((List.finRange 4).map fun j => (V 2 (next4 j), V 2 j)) := by
    let pR3 : R3 × R3 → Bool := fun e =>
      @decide ((e.2, e.1) ∉ annDirEdges T_dom) (Classical.propDecidable _)
    let pIdx : Idx × Idx → Bool := fun e₀ => decide ((e₀.2, e₀.1) ∉ idxDirEdges)
    have hPred : pR3 ∘ Prod.map f f = pIdx := by
      funext e₀
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply, pR3, pIdx, decide_eq_true_eq]
      rw [hDir_map]
      exact not_congr (List.mem_map_of_injective hProd_inj (a := (e₀.2, e₀.1)))
    have hFilt_idx : idxDirEdges.filter pIdx =
        ((List.finRange 4).map fun j => (((0 : Fin 3), j), ((0 : Fin 3), next4 j))) ++
        ((List.finRange 4).map fun j => (((2 : Fin 3), next4 j), ((2 : Fin 3), j))) := by
      decide
    change (annDirEdges T_dom).filter pR3 = _
    rw [hDir_map, List.filter_map, hPred, hFilt_idx, List.map_append, List.map_map, List.map_map]
    rfl

  have hFans : ∀ v ∈ annSurfVerts T_dom, IsValidVertexFan (annLinkArrows T_dom v) v := by
    intro v hv
    have hv_flat : v ∈ T_dom.flatMap (fun t => [t.1, t.2.1, t.2.2]) :=
      (@List.mem_dedup R3 (Classical.decEq R3) v _).mp hv
    rw [hT_map, List.flatMap_map] at hv_flat
    rcases List.mem_flatMap.mp hv_flat with ⟨τ, _, hv_mem⟩
    simp only [mapTri, List.mem_cons, List.not_mem_nil, or_false] at hv_mem
    have hExQ : ∃ q : Idx, v = f q := by
      rcases hv_mem with rfl | rfl | rfl
      · exact ⟨τ.1, rfl⟩
      · exact ⟨τ.2.1, rfl⟩
      · exact ⟨τ.2.2, rfl⟩
    rcases hExQ with ⟨q, rfl⟩
    let idxLinkStep : Idx → (Idx × Idx × Idx) → Option (Idx × Idx) := fun q₀ τ₀ =>
      if q₀ = τ₀.1 then some (τ₀.2.1, τ₀.2.2)
      else if q₀ = τ₀.2.1 then some (τ₀.2.2, τ₀.1)
      else if q₀ = τ₀.2.2 then some (τ₀.1, τ₀.2.1)
      else none
    let idxLinkArrows : Idx → List (Idx × Idx) := fun q₀ => idxTris.filterMap (idxLinkStep q₀)
    have hLink_map : annLinkArrows T_dom (f q) = (idxLinkArrows q).map (Prod.map f f) := by
      unfold annLinkArrows
      rw [hT_map, List.filterMap_map, List.map_filterMap]
      congr 1
      funext τ₀
      simp only [Function.comp_apply, mapTri, idxLinkStep, decide_eq_true_eq, hf.eq_iff]
      split_ifs <;> rfl
    have hFR3 : List.finRange 3 = [(0 : Fin 3), 1, 2] := by decide
    have hFR6 : List.finRange 6 = [(0 : Fin 6), 1, 2, 3, 4, 5] := by decide
    rcases q with ⟨i, j⟩
    fin_cases i <;> dsimp only at hLink_map ⊢
    · let us₀ : List Idx := [(0, next4 j), (1, next4 j), (1, j), (0, prev4 j)]
      let lin₀ : List (Idx × Idx) :=
        [((0, next4 j), (1, next4 j)), ((1, next4 j), (1, j)), ((1, j), (0, prev4 j))]
      have h0 : us₀.Nodup ∧ ((0 : Fin 3), j) ∉ us₀ ∧ (idxLinkArrows (0, j)).Perm lin₀ := by
        fin_cases j <;> decide
      let u := [f (0, next4 j), f (1, next4 j), f (1, j), f (0, prev4 j)]
      refine ⟨u, h0.1.map hf,
        fun hm => h0.2.1 ((List.mem_map_of_injective hf).mp hm),
        Or.inr ⟨by simp [u], ?_⟩⟩
      have hRhs : ((List.finRange (u.length - 1)).map fun k =>
          (u[k.val]'(by omega), u[k.val + 1]'(by omega))) = lin₀.map (Prod.map f f) := by
        change ((List.finRange 3).map fun k =>
          (u[k.val]'(by simp [u]; omega), u[k.val + 1]'(by simp [u]; omega))) = _
        rw [hFR3]
        rfl
      rw [hLink_map, hRhs]
      exact h0.2.2.map (Prod.map f f)
    · let us₁ : List Idx :=
        [(0, j), (1, next4 j), (2, next4 j), (2, j), (1, prev4 j), (0, prev4 j)]
      let cyc₁ : List (Idx × Idx) :=
        [((0, j), (1, next4 j)), ((1, next4 j), (2, next4 j)),
         ((2, next4 j), (2, j)), ((2, j), (1, prev4 j)),
         ((1, prev4 j), (0, prev4 j)), ((0, prev4 j), (0, j))]
      have h1 : us₁.Nodup ∧ ((1 : Fin 3), j) ∉ us₁ ∧ (idxLinkArrows (1, j)).Perm cyc₁ := by
        fin_cases j <;> decide
      let u := [f (0, j), f (1, next4 j), f (2, next4 j), f (2, j), f (1, prev4 j), f (0, prev4 j)]
      refine ⟨u, h1.1.map hf,
        fun hm => h1.2.1 ((List.mem_map_of_injective hf).mp hm),
        Or.inl ⟨by simp [u], ?_⟩⟩
      have hRhs : ((List.finRange u.length).map fun k =>
          (u[k.val]'k.isLt,
           u[(k.val + 1) % u.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) =
          cyc₁.map (Prod.map f f) := by
        change ((List.finRange 6).map fun k =>
          (u[k.val]'k.isLt,
           u[(k.val + 1) % 6]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) = _
        rw [hFR6]
        rfl
      rw [hLink_map, hRhs]
      exact h1.2.2.map (Prod.map f f)
    · let us₂ : List Idx := [(2, prev4 j), (1, prev4 j), (1, j), (2, next4 j)]
      let lin₂ : List (Idx × Idx) :=
        [((2, prev4 j), (1, prev4 j)), ((1, prev4 j), (1, j)), ((1, j), (2, next4 j))]
      have h2 : us₂.Nodup ∧ ((2 : Fin 3), j) ∉ us₂ ∧ (idxLinkArrows (2, j)).Perm lin₂ := by
        fin_cases j <;> decide
      let u := [f (2, prev4 j), f (1, prev4 j), f (1, j), f (2, next4 j)]
      refine ⟨u, h2.1.map hf,
        fun hm => h2.2.1 ((List.mem_map_of_injective hf).mp hm),
        Or.inr ⟨by simp [u], ?_⟩⟩
      have hRhs : ((List.finRange (u.length - 1)).map fun k =>
          (u[k.val]'(by omega), u[k.val + 1]'(by omega))) = lin₂.map (Prod.map f f) := by
        change ((List.finRange 3).map fun k =>
          (u[k.val]'(by simp [u]; omega), u[k.val + 1]'(by simp [u]; omega))) = _
        rw [hFR3]
        rfl
      rw [hLink_map, hRhs]
      exact h2.2.2.map (Prod.map f f)

  have hBandPreconn : ∀ R_lo R_hi : Fin 4 → R3,
      IsPreconnected (annSurfCarrier (sleeveBandTris R_lo R_hi)) ∧
      R_lo 0 ∈ annSurfCarrier (sleeveBandTris R_lo R_hi) ∧
      R_hi 0 ∈ annSurfCarrier (sleeveBandTris R_lo R_hi) := by
    intro R_lo R_hi
    let panel : Fin 4 → Set R3 := fun j =>
      annTriSet (R_lo j, R_lo (next4 j), R_hi (next4 j)) ∪
      annTriSet (R_lo j, R_hi (next4 j), R_hi j)
    have hPanelPre : ∀ j : Fin 4, IsPreconnected (panel j) := by
      intro j
      refine ((convex_convexHull ℝ _).isPreconnected).union (R_lo j) ?_ ?_
        ((convex_convexHull ℝ _).isPreconnected)
      · exact subset_convexHull ℝ _ (by simp)
      · exact subset_convexHull ℝ _ (by simp)
    have hLoIn : ∀ j : Fin 4, R_lo j ∈ panel j := fun j =>
      Or.inl (subset_convexHull ℝ _ (by simp))
    have hNextIn : ∀ j : Fin 4, R_lo (next4 j) ∈ panel j := fun j =>
      Or.inl (subset_convexHull ℝ _ (by simp))
    have hHiIn : ∀ j : Fin 4, R_hi j ∈ panel j := fun j =>
      Or.inr (subset_convexHull ℝ _ (by simp))
    have hP01 : IsPreconnected (panel 0 ∪ panel 1) :=
      (hPanelPre 0).union (R_lo 1) (hNextIn 0) (hLoIn 1) (hPanelPre 1)
    have hP012 : IsPreconnected ((panel 0 ∪ panel 1) ∪ panel 2) :=
      hP01.union (R_lo 2) (Or.inr (hNextIn 1)) (hLoIn 2) (hPanelPre 2)
    have hP0123 : IsPreconnected (((panel 0 ∪ panel 1) ∪ panel 2) ∪ panel 3) :=
      hP012.union (R_lo 3) (Or.inr (hNextIn 2)) (hLoIn 3) (hPanelPre 3)
    have hPanelSub : ∀ j : Fin 4, panel j ⊆ annSurfCarrier (sleeveBandTris R_lo R_hi) := by
      intro j y hy
      rcases hy with hy1 | hy2
      · exact ⟨(R_lo j, R_lo (next4 j), R_hi (next4 j)),
          List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp [next4]⟩, hy1⟩
      · exact ⟨(R_lo j, R_hi (next4 j), R_hi j),
          List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp [next4]⟩, hy2⟩
    have hEq : annSurfCarrier (sleeveBandTris R_lo R_hi) =
        (((panel 0 ∪ panel 1) ∪ panel 2) ∪ panel 3) := by
      apply Set.Subset.antisymm
      · rintro y ⟨t, ht, hyt⟩
        rcases List.mem_flatMap.mp ht with ⟨j, _, ht_j⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_j
        have hy_p : y ∈ panel j := by
          rcases ht_j with rfl | rfl
          · exact Or.inl hyt
          · exact Or.inr hyt
        fin_cases j <;> dsimp only at hy_p
        · exact Or.inl (Or.inl (Or.inl hy_p))
        · exact Or.inl (Or.inl (Or.inr hy_p))
        · exact Or.inl (Or.inr hy_p)
        · exact Or.inr hy_p
      · exact Set.union_subset
          (Set.union_subset (Set.union_subset (hPanelSub 0) (hPanelSub 1)) (hPanelSub 2))
          (hPanelSub 3)
    rw [hEq]
    exact ⟨hP0123, Or.inl (Or.inl (Or.inl (hLoIn 0))), Or.inl (Or.inl (Or.inl (hHiIn 0)))⟩

  have hSurfSplit : ∀ L₁ L₂ : List AnnTri3,
      annSurfCarrier (L₁ ++ L₂) = annSurfCarrier L₁ ∪ annSurfCarrier L₂ := by
    intro L₁ L₂
    ext y
    constructor
    · rintro ⟨t, ht, hyt⟩
      rcases List.mem_append.mp ht with h1 | h2
      · exact Or.inl ⟨t, h1, hyt⟩
      · exact Or.inr ⟨t, h2, hyt⟩
    · rintro (⟨t, h1, hyt⟩ | ⟨t, h2, hyt⟩)
      · exact ⟨t, List.mem_append.mpr (Or.inl h1), hyt⟩
      · exact ⟨t, List.mem_append.mpr (Or.inr h2), hyt⟩

  have hPreconn : IsPreconnected (annSurfCarrier T_dom) := by
    change IsPreconnected (annSurfCarrier (sleeveBandTris (V 0) (V 1) ++ sleeveBandTris (V 1) (V 2)))
    rw [hSurfSplit]
    exact (hBandPreconn (V 0) (V 1)).1.union (V 1 0)
      (hBandPreconn (V 0) (V 1)).2.2 (hBandPreconn (V 1) (V 2)).2.1
      (hBandPreconn (V 1) (V 2)).1

  
  
  
  have hHull3 : ∀ (a b c : R3) (α β γ : ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • a + β • b + γ • c ∈ convexHull ℝ ({a, b, c} : Set R3) := by
    intro a b c α β γ hα hβ hγ hsum
    let S : Set R3 := {a, b, c}
    have ha : a ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hb : b ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hc : c ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    rcases eq_or_lt_of_le (add_nonneg hβ hγ) with hβγ0 | hβγ_pos
    · have hβ0 : β = 0 := by linarith
      have hγ0 : γ = 0 := by linarith
      have hα1 : α = 1 := by linarith
      rw [hα1, hβ0, hγ0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      exact ha
    · have hne : β + γ ≠ 0 := ne_of_gt hβγ_pos
      let u : R3 := (β / (β + γ)) • b + (γ / (β + γ)) • c
      have hu : u ∈ convexHull ℝ S :=
        (convex_convexHull ℝ S) hb hc (div_nonneg hβ (le_of_lt hβγ_pos))
          (div_nonneg hγ (le_of_lt hβγ_pos)) (by rw [← add_div, div_self hne])
      have hcomb : α • a + (β + γ) • u ∈ convexHull ℝ S :=
        (convex_convexHull ℝ S) ha hu hα (le_of_lt hβγ_pos) (by linarith)
      have hu_eq : α • a + (β + γ) • u = α • a + β • b + γ • c := by
        dsimp only [u]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne,
          ← add_assoc]
      rwa [← hu_eq]

  have hBandGeom : ∀ (x_lo r_lo x_hi r_hi : ℝ),
      x_lo < x_hi → 0 < r_lo → 0 < r_hi →
      (∀ t ∈ sleeveBandTris (sleeveCornerRing p x_lo r_lo) (sleeveCornerRing p x_hi r_hi),
        ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) ∧
      annSurfCarrier (sleeveBandTris (sleeveCornerRing p x_lo r_lo) (sleeveCornerRing p x_hi r_hi)) =
        {x : R3 | x_lo ≤ x 0 ∧ x 0 ≤ x_hi ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) =
            (1 - (x 0 - x_lo) / (x_hi - x_lo)) * r_lo + ((x 0 - x_lo) / (x_hi - x_lo)) * r_hi} := by
    intro x_lo r_lo x_hi r_hi hx hr_lo hr_hi
    let R_lo := sleeveCornerRing p x_lo r_lo
    let R_hi := sleeveCornerRing p x_hi r_hi
    let u₀ := R_lo 0
    let u₁ := R_lo 1
    let w₀ := R_hi 0
    let w₁ := R_hi 1
    have hdx_pos : 0 < x_hi - x_lo := sub_pos.mpr hx
    have hdx_ne : x_hi - x_lo ≠ 0 := ne_of_gt hdx_pos
    refine ⟨?_, ?_⟩
    · intro t ht
      rcases List.mem_flatMap.mp ht with ⟨j, _, ht_j⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_j
      let A := rotIter j.val
      let A_inv := rotIter (4 - j.val)
      have hInv : ∀ z : R3, A_inv (A z) = z := by
        intro z
        dsimp only [A, A_inv]
        rw [← hRotIter_add, show 4 - j.val + j.val = 4 by omega]
        exact hRotIter4 z
      have hSubInv : ∀ y₁ y₂ : R3, A_inv.linear (A y₁ - A y₂) = y₁ - y₂ := by
        intro y₁ y₂
        have hv := AffineMap.linear_apply_vsub A_inv (A y₁) (A y₂)
        simpa only [vsub_eq_sub, hInv] using hv
      rcases ht_j with rfl | rfl
      · intro hCol
        have hMem0 : R_lo j ∈ ({R_lo j, R_lo (next4 j), R_hi (next4 j)} : Set R3) := by simp
        obtain ⟨v, hv⟩ := (collinear_iff_of_mem hMem0).mp hCol
        obtain ⟨s₁, hs₁⟩ := hv (R_lo (next4 j)) (by simp)
        obtain ⟨s₂, hs₂⟩ := hv (R_hi (next4 j)) (by simp)
        dsimp only [R_lo, R_hi] at hs₁ hs₂
        have hd₁ : A u₁ - A u₀ = s₁ • v := by
          dsimp only [A, u₀, u₁, R_lo]
          rw [hRotRing0, hRotRing1, hs₁]
          simp [vadd_eq_add]
        have hd₂ : A w₁ - A u₀ = s₂ • v := by
          dsimp only [A, u₀, w₁, R_lo, R_hi]
          rw [hRotRing0, hRotRing1, hs₂]
          simp [vadd_eq_add]
        let w := A_inv.linear v
        have hw₁ : u₁ - u₀ = s₁ • w := by
          rw [← hSubInv u₁ u₀, hd₁, LinearMap.map_smul]
        have hw₂ : w₁ - u₀ = s₂ • w := by
          rw [← hSubInv w₁ u₀, hd₂, LinearMap.map_smul]
        have hc12 : 2 * r_lo = s₁ * w 2 := by
          have h := congrArg (fun z : R3 => z 2) hw₁
          simp only [u₀, u₁, R_lo, hCR0, hCR1, hMk2, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul] at h
          linarith
        have hs₁_ne : s₁ ≠ 0 := by
          intro hs0; rw [hs0, zero_mul] at hc12; linarith
        have hc10 : s₁ * w 0 = 0 := by
          have h := congrArg (fun z : R3 => z 0) hw₁
          simp only [u₀, u₁, R_lo, hCR0, hCR1, hMk0, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul] at h
          linarith
        have hw0_zero : w 0 = 0 := (mul_eq_zero.mp hc10).resolve_left hs₁_ne
        have hc20 : x_hi - x_lo = s₂ * w 0 := by
          have h := congrArg (fun z : R3 => z 0) hw₂
          simp only [u₀, w₁, R_lo, R_hi, hCR0, hCR1, hMk0, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul] at h
          linarith
        rw [hw0_zero, mul_zero] at hc20
        linarith
      · intro hCol
        have hMem0 : R_hi j ∈ ({R_lo j, R_hi (next4 j), R_hi j} : Set R3) := by simp
        obtain ⟨v, hv⟩ := (collinear_iff_of_mem hMem0).mp hCol
        obtain ⟨s₁, hs₁⟩ := hv (R_hi (next4 j)) (by simp)
        obtain ⟨s₂, hs₂⟩ := hv (R_lo j) (by simp)
        dsimp only [R_lo, R_hi] at hs₁ hs₂
        have hd₁ : A w₁ - A w₀ = s₁ • v := by
          dsimp only [A, w₀, w₁, R_hi]
          rw [hRotRing0, hRotRing1, hs₁]
          simp [vadd_eq_add]
        have hd₂ : A u₀ - A w₀ = s₂ • v := by
          dsimp only [A, u₀, w₀, R_lo, R_hi]
          rw [hRotRing0, hRotRing0, hs₂]
          simp [vadd_eq_add]
        let w := A_inv.linear v
        have hw₁ : w₁ - w₀ = s₁ • w := by
          rw [← hSubInv w₁ w₀, hd₁, LinearMap.map_smul]
        have hw₂ : u₀ - w₀ = s₂ • w := by
          rw [← hSubInv u₀ w₀, hd₂, LinearMap.map_smul]
        have hc12 : 2 * r_hi = s₁ * w 2 := by
          have h := congrArg (fun z : R3 => z 2) hw₁
          simp only [w₀, w₁, R_hi, hCR0, hCR1, hMk2, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul] at h
          linarith
        have hs₁_ne : s₁ ≠ 0 := by
          intro hs0; rw [hs0, zero_mul] at hc12; linarith
        have hc10 : s₁ * w 0 = 0 := by
          have h := congrArg (fun z : R3 => z 0) hw₁
          simp only [w₀, w₁, R_hi, hCR0, hCR1, hMk0, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul] at h
          linarith
        have hw0_zero : w 0 = 0 := (mul_eq_zero.mp hc10).resolve_left hs₁_ne
        have hc20 : x_lo - x_hi = s₂ * w 0 := by
          have h := congrArg (fun z : R3 => z 0) hw₂
          simp only [u₀, w₀, R_lo, R_hi, hCR0, hMk0, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul] at h
          linarith
        rw [hw0_zero, mul_zero] at hc20
        linarith
    · let lam : R3 → ℝ := fun x => (x 0 - x_lo) / (x_hi - x_lo)
      let rho : R3 → ℝ := fun x => (1 - lam x) * r_lo + lam x * r_hi
      let E₀ : Set R3 := {x : R3 | x_lo ≤ x 0 ∧ x 0 ≤ x_hi ∧ x 1 - p.1 = rho x ∧ |x 2 - p.2| ≤ rho x}
      have hRho_pos : ∀ x : R3, x_lo ≤ x 0 → x 0 ≤ x_hi → 0 < rho x := by
        intro x hx_lo hx_hi
        have hlam0 : 0 ≤ lam x := div_nonneg (by linarith) hdx_pos.le
        have hlam1 : lam x ≤ 1 := (div_le_one hdx_pos).mpr (by linarith)
        dsimp only [rho]
        rcases le_total (lam x) (1 / 2) with hhalf | hhalf
        · have hp : 0 < (1 - lam x) * r_lo := mul_pos (by linarith) hr_lo
          have hn : 0 ≤ lam x * r_hi := mul_nonneg hlam0 hr_hi.le
          linarith
        · have hn : 0 ≤ (1 - lam x) * r_lo := mul_nonneg (by linarith) hr_lo.le
          have hp : 0 < lam x * r_hi := mul_pos (by linarith) hr_hi
          linarith
      have hRho_aff : ∀ (x y : R3) (a b : ℝ), a + b = 1 →
          rho (a • x + b • y) = a * rho x + b * rho y := by
        intro x y a b hab
        have hb_eq : b = 1 - a := by linarith
        have hlam_aff : lam (a • x + b • y) = a * lam x + b * lam y := by
          dsimp only [lam]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hnum : a * x 0 + b * y 0 - x_lo = a * (x 0 - x_lo) + b * (y 0 - x_lo) := by
            rw [hb_eq]; ring
          rw [hnum, add_div, mul_div_assoc, mul_div_assoc]
        dsimp only [rho]
        rw [hlam_aff, hb_eq]
        ring
      have hConv_E0 : Convex ℝ E₀ := by
        intro x hxE y hyE a b ha hb hab
        have hb_eq : b = 1 - a := by linarith
        rcases hxE with ⟨hx0a, hx0b, hx1, hx2⟩
        rcases hyE with ⟨hy0a, hy0b, hy1, hy2⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc x_lo = (a + b) * x_lo := by rw [hab, one_mul]
            _ = a * x_lo + b * x_lo := by ring
            _ ≤ a * x 0 + b * y 0 :=
              add_le_add (mul_le_mul_of_nonneg_left hx0a ha) (mul_le_mul_of_nonneg_left hy0a hb)
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc a * x 0 + b * y 0
              ≤ a * x_hi + b * x_hi :=
                add_le_add (mul_le_mul_of_nonneg_left hx0b ha) (mul_le_mul_of_nonneg_left hy0b hb)
            _ = (a + b) * x_hi := by ring
            _ = x_hi := by rw [hab, one_mul]
        · rw [hRho_aff x y a b hab]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hx1' : x 1 = rho x + p.1 := by linarith
          have hy1' : y 1 = rho y + p.1 := by linarith
          rw [hx1', hy1', hb_eq]
          ring
        · rw [hRho_aff x y a b hab]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hsub : a * x 2 + b * y 2 - p.2 = a * (x 2 - p.2) + b * (y 2 - p.2) := by
            rw [hb_eq]; ring
          rw [hsub]
          calc |a * (x 2 - p.2) + b * (y 2 - p.2)|
              ≤ |a * (x 2 - p.2)| + |b * (y 2 - p.2)| := abs_add_le _ _
            _ = a * |x 2 - p.2| + b * |y 2 - p.2| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
            _ ≤ a * rho x + b * rho y :=
                add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)
      have hu0_E : u₀ ∈ E₀ := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [u₀, R_lo, hCR0, rho, lam, hMk0, hMk1, hMk2, sub_self, zero_div]
        · exact le_rfl
        · exact hx.le
        · ring
        · rw [show p.2 - r_lo - p.2 = -r_lo by ring, abs_neg, abs_of_pos hr_lo]; linarith
      have hu1_E : u₁ ∈ E₀ := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [u₁, R_lo, hCR1, rho, lam, hMk0, hMk1, hMk2, sub_self, zero_div]
        · exact le_rfl
        · exact hx.le
        · ring
        · rw [show p.2 + r_lo - p.2 = r_lo by ring, abs_of_pos hr_lo]; linarith
      have hw0_E : w₀ ∈ E₀ := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [w₀, R_hi, hCR0, rho, lam, hMk0, hMk1, hMk2, div_self hdx_ne]
        · exact hx.le
        · exact le_rfl
        · ring
        · rw [show p.2 - r_hi - p.2 = -r_hi by ring, abs_neg, abs_of_pos hr_hi]; linarith
      have hw1_E : w₁ ∈ E₀ := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [w₁, R_hi, hCR1, rho, lam, hMk0, hMk1, hMk2, div_self hdx_ne]
        · exact hx.le
        · exact le_rfl
        · ring
        · rw [show p.2 + r_hi - p.2 = r_hi by ring, abs_of_pos hr_hi]; linarith
      have hEast_eq : annTriSet (u₀, u₁, w₁) ∪ annTriSet (u₀, w₁, w₀) = E₀ := by
        apply Set.Subset.antisymm
        · refine Set.union_subset (convexHull_min ?_ hConv_E0) (convexHull_min ?_ hConv_E0)
          · rintro z (rfl | rfl | rfl); exacts [hu0_E, hu1_E, hw1_E]
          · rintro z (rfl | rfl | rfl); exacts [hu0_E, hw1_E, hw0_E]
        · rintro x ⟨hx0a, hx0b, hx1, hx2⟩
          let lam0 := lam x
          let rho0 := rho x
          let dy := x 2 - p.2
          have hlam0 : 0 ≤ lam0 := div_nonneg (by linarith) hdx_pos.le
          have hlam1 : lam0 ≤ 1 := (div_le_one hdx_pos).mpr (by linarith)
          have hx0_rec : (1 - lam0) * x_lo + lam0 * x_hi = x 0 := by
            have hmul : lam0 * (x_hi - x_lo) = x 0 - x_lo := div_mul_cancel₀ _ hdx_ne
            linear_combination hmul
          rcases abs_le.mp hx2 with ⟨hdy_lo, hdy_hi⟩
          let d_diag := -(1 - lam0) * r_lo + lam0 * r_hi
          rcases le_total d_diag dy with h_up | h_dn
          · left
            let β := (dy - d_diag) / (2 * r_lo)
            let α := (1 - lam0) - β
            let γ := lam0
            have h2r_pos : 0 < 2 * r_lo := by linarith
            have hβ0 : 0 ≤ β := div_nonneg (by linarith) h2r_pos.le
            have hβ_hi : β ≤ 1 - lam0 := by
              rw [div_le_iff₀ h2r_pos]
              have hid : d_diag + (1 - lam0) * (2 * r_lo) = rho0 := by
                dsimp only [d_diag, rho0, rho]; ring
              linarith
            have hα0 : 0 ≤ α := by dsimp only [α]; linarith
            have hpt : α • u₀ + β • u₁ + γ • w₁ = x := by
              apply hExt3
              · simp only [u₀, u₁, w₁, R_lo, R_hi, hCR0, hCR1, hMk0, PiLp.add_apply,
                  PiLp.smul_apply, smul_eq_mul]
                calc α * x_lo + β * x_lo + γ * x_hi
                    = (1 - lam0) * x_lo + lam0 * x_hi := by dsimp only [α, γ]; ring
                  _ = x 0 := hx0_rec
              · simp only [u₀, u₁, w₁, R_lo, R_hi, hCR0, hCR1, hMk1, PiLp.add_apply,
                  PiLp.smul_apply, smul_eq_mul]
                have hρ_eq : (1 - lam0) * r_lo + lam0 * r_hi = x 1 - p.1 := hx1.symm
                dsimp only [α, γ]
                linear_combination hρ_eq
              · simp only [u₀, u₁, w₁, R_lo, R_hi, hCR0, hCR1, hMk2, PiLp.add_apply,
                  PiLp.smul_apply, smul_eq_mul]
                have h2β : 2 * β * r_lo = dy - d_diag := by
                  have hm : β * (2 * r_lo) = dy - d_diag := div_mul_cancel₀ _ (ne_of_gt h2r_pos)
                  linarith
                dsimp only [α, γ, dy, d_diag] at h2β ⊢
                linarith
            rw [← hpt]
            exact hHull3 u₀ u₁ w₁ α β γ hα0 hβ0 hlam0 (by dsimp only [α, γ]; ring)
          · right
            let γ' := (dy + rho0) / (2 * r_hi)
            let α' := 1 - lam0
            let δ' := lam0 - γ'
            have h2r_pos : 0 < 2 * r_hi := by linarith
            have hγ0 : 0 ≤ γ' := div_nonneg (by linarith) h2r_pos.le
            have hγ_hi : γ' ≤ lam0 := by
              rw [div_le_iff₀ h2r_pos]
              have hid : lam0 * (2 * r_hi) - rho0 = d_diag := by
                dsimp only [d_diag, rho0, rho]; ring
              linarith
            have hα0 : 0 ≤ α' := by dsimp only [α']; linarith
            have hδ0 : 0 ≤ δ' := by dsimp only [δ']; linarith
            have hpt : α' • u₀ + γ' • w₁ + δ' • w₀ = x := by
              apply hExt3
              · simp only [u₀, w₁, w₀, R_lo, R_hi, hCR0, hCR1, hMk0, PiLp.add_apply,
                  PiLp.smul_apply, smul_eq_mul]
                calc α' * x_lo + γ' * x_hi + δ' * x_hi
                    = (1 - lam0) * x_lo + lam0 * x_hi := by dsimp only [α', δ']; ring
                  _ = x 0 := hx0_rec
              · simp only [u₀, w₁, w₀, R_lo, R_hi, hCR0, hCR1, hMk1, PiLp.add_apply,
                  PiLp.smul_apply, smul_eq_mul]
                have hρ_eq : (1 - lam0) * r_lo + lam0 * r_hi = x 1 - p.1 := hx1.symm
                dsimp only [α', δ']
                linear_combination hρ_eq
              · simp only [u₀, w₁, w₀, R_lo, R_hi, hCR0, hCR1, hMk2, PiLp.add_apply,
                  PiLp.smul_apply, smul_eq_mul]
                have h2γ : 2 * γ' * r_hi = dy + rho0 := by
                  have hm : γ' * (2 * r_hi) = dy + rho0 := div_mul_cancel₀ _ (ne_of_gt h2r_pos)
                  linarith
                dsimp only [α', δ', dy, rho0, rho] at h2γ ⊢
                linarith
            rw [← hpt]
            exact hHull3 u₀ w₁ w₀ α' γ' δ' hα0 hγ0 hδ0 (by dsimp only [α', δ']; ring)
      have hPanelRot : ∀ j : Fin 4,
          annTriSet (R_lo j, R_lo (next4 j), R_hi (next4 j)) ∪
            annTriSet (R_lo j, R_hi (next4 j), R_hi j) =
          rotIter j.val '' E₀ := by
        intro j
        rw [← hEast_eq, Set.image_union]
        congr 1
        · dsimp only [annTriSet]
          rw [AffineMap.image_convexHull]
          congr 1
          ext z
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact ⟨u₀, Or.inl rfl, hRotRing0 x_lo r_lo j⟩
            · exact ⟨u₁, Or.inr (Or.inl rfl), hRotRing1 x_lo r_lo j⟩
            · exact ⟨w₁, Or.inr (Or.inr rfl), hRotRing1 x_hi r_hi j⟩
          · rintro ⟨y, rfl | rfl | rfl, rfl⟩
            · exact Or.inl (hRotRing0 x_lo r_lo j)
            · exact Or.inr (Or.inl (hRotRing1 x_lo r_lo j))
            · exact Or.inr (Or.inr (hRotRing1 x_hi r_hi j))
        · dsimp only [annTriSet]
          rw [AffineMap.image_convexHull]
          congr 1
          ext z
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact ⟨u₀, Or.inl rfl, hRotRing0 x_lo r_lo j⟩
            · exact ⟨w₁, Or.inr (Or.inl rfl), hRotRing1 x_hi r_hi j⟩
            · exact ⟨w₀, Or.inr (Or.inr rfl), hRotRing0 x_hi r_hi j⟩
          · rintro ⟨y, rfl | rfl | rfl, rfl⟩
            · exact Or.inl (hRotRing0 x_lo r_lo j)
            · exact Or.inr (Or.inl (hRotRing1 x_hi r_hi j))
            · exact Or.inr (Or.inr (hRotRing0 x_hi r_hi j))
      ext x
      have hMemBand : x ∈ annSurfCarrier (sleeveBandTris R_lo R_hi) ↔
          ∃ j : Fin 4, x ∈ rotIter j.val '' E₀ := by
        constructor
        · rintro ⟨t, ht, hxt⟩
          rcases List.mem_flatMap.mp ht with ⟨j, _, ht_j⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_j
          refine ⟨j, ?_⟩
          rw [← hPanelRot j]
          rcases ht_j with rfl | rfl
          · exact Or.inl hxt
          · exact Or.inr hxt
        · rintro ⟨j, hxj⟩
          rw [← hPanelRot j] at hxj
          rcases hxj with hx0 | hx1
          · exact ⟨(R_lo j, R_lo (next4 j), R_hi (next4 j)),
              List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp [next4]⟩, hx0⟩
          · exact ⟨(R_lo j, R_hi (next4 j), R_hi j),
              List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp [next4]⟩, hx1⟩
      rw [hMemBand]
      constructor
      · rintro ⟨j, y, ⟨hy0a, hy0b, hy1, hy2⟩, rfl⟩
        have hc0 : (rotIter j.val y) 0 = y 0 := hRotIter_coord0 j.val y
        have hρ_eq : rho (rotIter j.val y) = rho y := by dsimp only [rho, lam]; rw [hc0]
        have hρ_pos : 0 < rho y := hRho_pos y hy0a hy0b
        refine ⟨hc0.symm ▸ hy0a, hc0.symm ▸ hy0b, ?_⟩
        rw [hRotIter_mp j.val y, hy1, abs_of_pos hρ_pos, max_eq_left hy2]
        exact hρ_eq.symm
      · rintro ⟨hx0a, hx0b, hxm⟩
        change max (|x 1 - p.1|) (|x 2 - p.2|) = rho x at hxm
        have hρ_pos : 0 < rho x := hRho_pos x hx0a hx0b
        have h1_le : |x 1 - p.1| ≤ rho x := hxm ▸ le_max_left _ _
        have h2_le : |x 2 - p.2| ≤ rho x := hxm ▸ le_max_right _ _
        have hρ_rot : ∀ k : ℕ, rho (rotIter k x) = rho x := fun k => by
          dsimp only [rho, lam]; rw [hRotIter_coord0]
        rcases max_choice (|x 1 - p.1|) (|x 2 - p.2|) with hm1 | hm2
        · rcases (abs_eq hρ_pos.le).mp (hm1.symm.trans hxm) with hp1 | hn1
          · exact ⟨0, x, ⟨hx0a, hx0b, hp1, h2_le⟩, rfl⟩
          · refine ⟨2, rotIter 2 x, ⟨?_, ?_, ?_, ?_⟩, hRotIter4 x⟩
            · rwa [hRotIter_coord0]
            · rwa [hRotIter_coord0]
            · rw [hρ_rot 2]
              simp only [hRotIter_succ, hRotIter_zero, hRotAff1, hRotAff2]
              linarith
            · rw [hρ_rot 2]
              simp only [hRotIter_succ, hRotIter_zero, hRotAff1, hRotAff2]
              rwa [show p.2 + (p.1 - (x 2 - p.2) - p.1) - p.2 = -(x 2 - p.2) by ring, abs_neg]
        · rcases (abs_eq hρ_pos.le).mp (hm2.symm.trans hxm) with hp2 | hn2
          · refine ⟨1, rotIter 3 x, ⟨?_, ?_, ?_, ?_⟩, hRotIter4 x⟩
            · rwa [hRotIter_coord0]
            · rwa [hRotIter_coord0]
            · rw [hρ_rot 3]
              simp only [hRotIter_succ, hRotIter_zero, hRotAff1, hRotAff2]
              linarith
            · rw [hρ_rot 3]
              simp only [hRotIter_succ, hRotIter_zero, hRotAff1, hRotAff2]
              rwa [show p.2 + (p.1 - (p.2 + (x 1 - p.1) - p.2) - p.1) - p.2 = -(x 1 - p.1) by ring,
                abs_neg]
          · refine ⟨3, rotIter 1 x, ⟨?_, ?_, ?_, ?_⟩, hRotIter4 x⟩
            · rwa [hRotIter_coord0]
            · rwa [hRotIter_coord0]
            · rw [hρ_rot 1]
              simp only [hRotIter_succ, hRotIter_zero, hRotAff1]
              linarith
            · rw [hρ_rot 1]
              simp only [hRotIter_succ, hRotIter_zero, hRotAff2]
              rwa [show p.2 + (x 1 - p.1) - p.2 = x 1 - p.1 by ring]

  have hLoopGeom : ∀ (x₀ r : ℝ), 0 < r →
      (let R := sleeveCornerRing p x₀ r
       {y : R3 | ∃ j : Fin 4, y ∈ segment ℝ (R j) (R (next4 j))} =
         {x : R3 | x 0 = x₀ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r} ∧
       ∀ j : Fin 4,
         (∀ y ∈ segment ℝ (R j) (R (next4 j)), y 0 = x₀) ∧
         ((∀ y ∈ segment ℝ (R j) (R (next4 j)), y 1 - p.1 = r) ∨
          (∀ y ∈ segment ℝ (R j) (R (next4 j)), y 1 - p.1 = -r) ∨
          (∀ y ∈ segment ℝ (R j) (R (next4 j)), y 2 - p.2 = r) ∨
          (∀ y ∈ segment ℝ (R j) (R (next4 j)), y 2 - p.2 = -r))) := by
    intro x₀ r hr
    let R := sleeveCornerRing p x₀ r
    let L₀ : Set R3 := {x : R3 | x 0 = x₀ ∧ x 1 - p.1 = r ∧ |x 2 - p.2| ≤ r}
    have hSeg0 : segment ℝ (R 0) (R 1) = L₀ := by
      apply Set.Subset.antisymm
      · rintro y ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [R, hCR0, hCR1, hMk0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination x₀ * hab
        · simp only [R, hCR0, hCR1, hMk1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination (p.1 + r) * hab
        · simp only [R, hCR0, hCR1, hMk2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hb_eq : b = 1 - a := by linarith
          have hz2 : a * (p.2 - r) + b * (p.2 + r) - p.2 = (1 - 2 * a) * r := by
            rw [hb_eq]; ring
          rw [hz2, abs_le]
          have har : 0 ≤ a * r := mul_nonneg ha hr.le
          have h1ar : 0 ≤ (1 - a) * r := mul_nonneg (by linarith) hr.le
          exact ⟨by linarith, by linarith⟩
      · rintro x ⟨hx0, hx1, hx2⟩
        rcases abs_le.mp hx2 with ⟨h2_lo, h2_hi⟩
        let b := ((x 2 - p.2) + r) / (2 * r)
        let a := 1 - b
        have h2r : 0 < 2 * r := by linarith
        have hb0 : 0 ≤ b := div_nonneg (by linarith) h2r.le
        have hb1 : b ≤ 1 := (div_le_one h2r).mpr (by linarith)
        refine ⟨a, b, by dsimp [a]; linarith, hb0, by dsimp [a]; ring, ?_⟩
        apply hExt3
        · simp only [R, hCR0, hCR1, hMk0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [← hx0]; dsimp only [a]; ring
        · simp only [R, hCR0, hCR1, hMk1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp only [a]; linarith
        · simp only [R, hCR0, hCR1, hMk2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have h2b : b * (2 * r) = (x 2 - p.2) + r := div_mul_cancel₀ _ (ne_of_gt h2r)
          dsimp only [a]; linarith
    have hSegRot : ∀ j : Fin 4, segment ℝ (R j) (R (next4 j)) = rotIter j.val '' L₀ := by
      intro j
      rw [← hSeg0, ← convexHull_pair (𝕜 := ℝ) (R 0) (R 1),
        ← convexHull_pair (𝕜 := ℝ) (R j) (R (next4 j)),
        AffineMap.image_convexHull]
      congr 1
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨R 0, Or.inl rfl, hRotRing0 x₀ r j⟩
        · exact ⟨R 1, Or.inr rfl, hRotRing1 x₀ r j⟩
      · rintro ⟨y, rfl | rfl, rfl⟩
        · exact Or.inl (hRotRing0 x₀ r j)
        · exact Or.inr (hRotRing1 x₀ r j)
    refine ⟨?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨j, hxj⟩
        rw [hSegRot j] at hxj
        rcases hxj with ⟨y, ⟨hy0, hy1, hy2⟩, rfl⟩
        refine ⟨(hRotIter_coord0 j.val y).trans hy0, ?_⟩
        rw [hRotIter_mp j.val y, hy1, abs_of_pos hr, max_eq_left hy2]
      · rintro ⟨hx0, hxm⟩
        change x 0 = x₀ at hx0
        change max (|x 1 - p.1|) (|x 2 - p.2|) = r at hxm
        have h1_le : |x 1 - p.1| ≤ r := hxm ▸ le_max_left _ _
        have h2_le : |x 2 - p.2| ≤ r := hxm ▸ le_max_right _ _
        rcases max_choice (|x 1 - p.1|) (|x 2 - p.2|) with hm1 | hm2
        · rcases (abs_eq hr.le).mp (hm1.symm.trans hxm) with hp1 | hn1
          · refine ⟨0, ?_⟩
            rw [hSegRot 0]
            exact ⟨x, ⟨hx0, hp1, h2_le⟩, rfl⟩
          · refine ⟨2, ?_⟩
            rw [hSegRot 2]
            refine ⟨rotIter 2 x, ⟨(hRotIter_coord0 2 x).trans hx0, ?_, ?_⟩, hRotIter4 x⟩
            · simp only [hRotIter_succ, hRotIter_zero, hRotAff1, hRotAff2]; linarith
            · simp only [hRotIter_succ, hRotIter_zero, hRotAff1, hRotAff2]
              rwa [show p.2 + (p.1 - (x 2 - p.2) - p.1) - p.2 = -(x 2 - p.2) by ring, abs_neg]
        · rcases (abs_eq hr.le).mp (hm2.symm.trans hxm) with hp2 | hn2
          · refine ⟨1, ?_⟩
            rw [hSegRot 1]
            refine ⟨rotIter 3 x, ⟨(hRotIter_coord0 3 x).trans hx0, ?_, ?_⟩, hRotIter4 x⟩
            · simp only [hRotIter_succ, hRotIter_zero, hRotAff1, hRotAff2]; linarith
            · simp only [hRotIter_succ, hRotIter_zero, hRotAff1, hRotAff2]
              rwa [show p.2 + (p.1 - (p.2 + (x 1 - p.1) - p.2) - p.1) - p.2 = -(x 1 - p.1) by ring,
                abs_neg]
          · refine ⟨3, ?_⟩
            rw [hSegRot 3]
            refine ⟨rotIter 1 x, ⟨(hRotIter_coord0 1 x).trans hx0, ?_, ?_⟩, hRotIter4 x⟩
            · simp only [hRotIter_succ, hRotIter_zero, hRotAff1]; linarith
            · simp only [hRotIter_succ, hRotIter_zero, hRotAff2]
              rwa [show p.2 + (x 1 - p.1) - p.2 = x 1 - p.1 by ring]
    · intro j
      refine ⟨?_, ?_⟩
      · intro y hy
        rw [hSegRot j] at hy
        rcases hy with ⟨z, ⟨hz0, _, _⟩, rfl⟩
        exact (hRotIter_coord0 j.val z).trans hz0
      · fin_cases j <;> simp only [hF0, hF1, hF2, hF3]
        · left
          intro y hy
          change y ∈ segment ℝ (R 0) (R (next4 0)) at hy
          rw [hSegRot 0] at hy
          rcases hy with ⟨z, ⟨_, hz1, _⟩, rfl⟩
          exact hz1
        · right; right; left
          intro y hy
          change y ∈ segment ℝ (R 1) (R (next4 1)) at hy
          rw [hSegRot 1] at hy
          rcases hy with ⟨z, ⟨_, hz1, _⟩, rfl⟩
          change (rotIter 1 z) 2 - p.2 = r
          simp only [hRotIter_succ, hRotIter_zero, hRotAff2]; linarith
        · right; left
          intro y hy
          change y ∈ segment ℝ (R 2) (R (next4 2)) at hy
          rw [hSegRot 2] at hy
          rcases hy with ⟨z, ⟨_, hz1, _⟩, rfl⟩
          change (rotIter 2 z) 1 - p.1 = -r
          simp only [hRotIter_succ, hRotIter_zero, hRotAff1, hRotAff2]; linarith
        · right; right; right
          intro y hy
          change y ∈ segment ℝ (R 3) (R (next4 3)) at hy
          rw [hSegRot 3] at hy
          rcases hy with ⟨z, ⟨_, hz1, _⟩, rfl⟩
          change (rotIter 3 z) 2 - p.2 = -r
          simp only [hRotIter_succ, hRotIter_zero, hRotAff1, hRotAff2]; linarith

  
  
  
  have hSubPair : ∀ (P Q : R3) (S : Set R3), S ⊆ ({P, Q} : Set R3) →
      S = ∅ ∨ S = {P} ∨ S = {Q} ∨ S = {P, Q} := by
    intro P Q S hS
    by_cases hP : P ∈ S <;> by_cases hQ : Q ∈ S
    · right; right; right
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun hx => hS hx, fun hx => hx.elim (· ▸ hP) (· ▸ hQ)⟩
    · right; left
      ext x; simp only [Set.mem_singleton_iff]
      exact ⟨fun hx => (hS hx).resolve_right (fun h => hQ (h ▸ hx)), fun hx => hx ▸ hP⟩
    · right; right; left
      ext x; simp only [Set.mem_singleton_iff]
      exact ⟨fun hx => (hS hx).resolve_left (fun h => hP (h ▸ hx)), fun hx => hx ▸ hQ⟩
    · left
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      intro hx; exact (hS hx).elim (fun h => hP (h ▸ hx)) (fun h => hQ (h ▸ hx))

  have hSingInter : ∀ u w : R3,
      convexHull ℝ ({u} : Set R3) ∩ convexHull ℝ ({w} : Set R3) ⊆
        convexHull ℝ (({u} : Set R3) ∩ {w}) := by
    intro u w x ⟨hx1, hx2⟩
    rw [convexHull_singleton] at hx1 hx2
    exact subset_convexHull ℝ _ ⟨hx1, hx2⟩

  have hTwoPt : ∀ (P Q : R3) (A₀ B₀ : Set R3),
      A₀ ⊆ ({P, Q} : Set R3) → B₀ ⊆ ({P, Q} : Set R3) →
      convexHull ℝ A₀ ∩ convexHull ℝ B₀ ⊆ convexHull ℝ (A₀ ∩ B₀) := by
    intro P Q A₀ B₀ hA₀ hB₀
    rcases hSubPair P Q A₀ hA₀ with rfl | rfl | rfl | rfl
    · rw [convexHull_empty, Set.empty_inter]; exact Set.empty_subset _
    · rcases hSubPair P Q B₀ hB₀ with rfl | rfl | rfl | rfl
      · rw [convexHull_empty, Set.inter_empty]; exact Set.empty_subset _
      · exact hSingInter P P
      · exact hSingInter P Q
      · rw [Set.inter_eq_left.mpr hA₀]; exact Set.inter_subset_left
    · rcases hSubPair P Q B₀ hB₀ with rfl | rfl | rfl | rfl
      · rw [convexHull_empty, Set.inter_empty]; exact Set.empty_subset _
      · exact hSingInter Q P
      · exact hSingInter Q Q
      · rw [Set.inter_eq_left.mpr hA₀]; exact Set.inter_subset_left
    · rw [Set.inter_eq_right.mpr hB₀]; exact Set.inter_subset_right

  let isAff1 : (R3 → ℝ) → Prop := fun ℓ =>
    ∀ (x y : R3) (a b : ℝ), a + b = 1 → ℓ (a • x + b • y) = a * ℓ x + b * ℓ y

  have hFace : ∀ (ℓ : R3 → ℝ), isAff1 ℓ → ∀ (S : Set R3), (∀ v ∈ S, ℓ v ≤ 0) →
      (∀ z ∈ convexHull ℝ S, ℓ z ≤ 0) ∧
      (∀ z ∈ convexHull ℝ S, ℓ z = 0 → z ∈ convexHull ℝ {v ∈ S | ℓ v = 0}) := by
    intro ℓ hℓ S hS
    have hConvLe : Convex ℝ {z : R3 | ℓ z ≤ 0} := by
      intro x hx y hy a b ha hb hab
      change ℓ (a • x + b • y) ≤ 0
      rw [hℓ x y a b hab]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
    have hHullLe : ∀ z ∈ convexHull ℝ S, ℓ z ≤ 0 := convexHull_min hS hConvLe
    let S₀ : Set R3 := {v ∈ S | ℓ v = 0}
    have hConvZero : Convex ℝ {z : R3 | ℓ z = 0} := by
      intro x hx y hy a b _ _ hab
      change ℓ (a • x + b • y) = 0
      rw [hℓ x y a b hab, hx, hy]; ring
    have hHullZero : ∀ z ∈ convexHull ℝ S₀, ℓ z = 0 :=
      convexHull_min (fun _ hv => hv.2) hConvZero
    let C : Set R3 := {z : R3 | ℓ z < 0} ∪ convexHull ℝ S₀
    have hC_le : ∀ z ∈ C, ℓ z ≤ 0 := by
      rintro z (hz_lt | hz_0)
      · exact le_of_lt hz_lt
      · exact le_of_eq (hHullZero z hz_0)
    have hSC : S ⊆ C := by
      intro v hv
      rcases lt_or_eq_of_le (hS v hv) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (subset_convexHull ℝ S₀ ⟨hv, heq⟩)
    have hConvC : Convex ℝ C := by
      intro x hx y hy a b ha hb hab
      have hxl : ℓ x ≤ 0 := hC_le x hx
      have hyl : ℓ y ≤ 0 := hC_le y hy
      rcases hx with hx_lt | hx_0
      · rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using hy
        · left
          change ℓ (a • x + b • y) < 0
          rw [hℓ x y a b hab]
          have h1 : a * ℓ x < 0 := mul_neg_of_pos_of_neg ha_pos hx_lt
          have h2 : b * ℓ y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hyl
          linarith
      · rcases hy with hy_lt | hy_0
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            have hxC : x ∈ C := Or.inr hx_0
            simpa [ha1] using hxC
          · left
            change ℓ (a • x + b • y) < 0
            rw [hℓ x y a b hab]
            have h1 : a * ℓ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hxl
            have h2 : b * ℓ y < 0 := mul_neg_of_pos_of_neg hb_pos hy_lt
            linarith
        · exact Or.inr ((convex_convexHull ℝ S₀) hx_0 hy_0 ha hb hab)
    have hHullC : convexHull ℝ S ⊆ C := convexHull_min hSC hConvC
    refine ⟨hHullLe, ?_⟩
    intro z hz hz0
    rcases hHullC hz with hz_lt | hz_S0
    · exfalso; change ℓ z < 0 at hz_lt; linarith
    · exact hz_S0

  have hSep : ∀ (ℓ : R3 → ℝ) (A B : Set R3),
      isAff1 ℓ →
      (∀ v ∈ A, ℓ v ≤ 0) →
      (∀ w ∈ B, 0 ≤ ℓ w) →
      convexHull ℝ {v ∈ A | ℓ v = 0} ∩ convexHull ℝ {w ∈ B | ℓ w = 0} ⊆
        convexHull ℝ ({v ∈ A | ℓ v = 0} ∩ {w ∈ B | ℓ w = 0}) →
      convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ (A ∩ B) := by
    intro ℓ A B hℓ hA hB hSub0 z ⟨hzA, hzB⟩
    have hNegAff : isAff1 (fun x => -ℓ x) := by
      intro x y a b hab; dsimp only; rw [hℓ x y a b hab]; ring
    have hB_neg : ∀ w ∈ B, -ℓ w ≤ 0 := fun w hw => neg_nonpos.mpr (hB w hw)
    have hFA := hFace ℓ hℓ A hA
    have hFB := hFace (fun x => -ℓ x) hNegAff B hB_neg
    have hz_le : ℓ z ≤ 0 := hFA.1 z hzA
    have hz_ge : 0 ≤ ℓ z := neg_nonpos.mp (hFB.1 z hzB)
    have hz0 : ℓ z = 0 := le_antisymm hz_le hz_ge
    have hzA0 : z ∈ convexHull ℝ {v ∈ A | ℓ v = 0} := hFA.2 z hzA hz0
    have hzB0' : z ∈ convexHull ℝ {w ∈ B | -ℓ w = 0} := hFB.2 z hzB (neg_eq_zero.mpr hz0)
    have hEqB0 : {w ∈ B | -ℓ w = 0} = {w ∈ B | ℓ w = 0} := by
      ext w; simp [neg_eq_zero]
    rw [hEqB0] at hzB0'
    have hz0_inter : z ∈ convexHull ℝ ({v ∈ A | ℓ v = 0} ∩ {w ∈ B | ℓ w = 0}) :=
      hSub0 ⟨hzA0, hzB0'⟩
    have hSubAB : {v ∈ A | ℓ v = 0} ∩ {w ∈ B | ℓ w = 0} ⊆ A ∩ B :=
      fun _ h => ⟨h.1.1, h.2.1⟩
    exact convexHull_mono hSubAB hz0_inter

  have hRotConform : ∀ (k : ℕ) (A B : Set R3),
      convexHull ℝ (rotIter k '' A) ∩ convexHull ℝ (rotIter k '' B) ⊆
        convexHull ℝ ((rotIter k '' A) ∩ (rotIter k '' B)) →
      convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ (A ∩ B) := by
    intro k A B hRot z ⟨hzA, hzB⟩
    have hInj := hRotIter_inj k
    have hz_img : rotIter k z ∈ convexHull ℝ (rotIter k '' A) ∩ convexHull ℝ (rotIter k '' B) := by
      rw [← AffineMap.image_convexHull, ← AffineMap.image_convexHull]
      exact ⟨Set.mem_image_of_mem _ hzA, Set.mem_image_of_mem _ hzB⟩
    have hz_out := hRot hz_img
    rw [← Set.image_inter hInj, ← AffineMap.image_convexHull] at hz_out
    rcases hz_out with ⟨y, hy, hy_eq⟩
    exact hInj hy_eq ▸ hy

  let quadSet : ℝ → ℝ → ℝ → ℝ → Fin 4 → Set R3 := fun x_lo r_lo x_hi r_hi j =>
    {sleeveCornerRing p x_lo r_lo j,
     sleeveCornerRing p x_lo r_lo (next4 j),
     sleeveCornerRing p x_hi r_hi j,
     sleeveCornerRing p x_hi r_hi (next4 j)}

  have hQuadRotSub : ∀ (k : ℕ) (x_lo r_lo x_hi r_hi : ℝ) (j : Fin 4),
      rotIter k '' quadSet x_lo r_lo x_hi r_hi j ⊆
        quadSet x_lo r_lo x_hi r_hi ⟨(j.val + k) % 4, Nat.mod_lt _ (by decide)⟩ := by
    rintro k x_lo r_lo x_hi r_hi j _ ⟨z, hz, rfl⟩
    have hNextEq : (⟨((next4 j).val + k) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
        next4 ⟨(j.val + k) % 4, Nat.mod_lt _ (by decide)⟩ := by
      ext; dsimp only [next4]; omega
    rcases hz with rfl | rfl | rfl | rfl
    · rw [hRotRing]; simp [quadSet]
    · rw [hRotRing, hNextEq]; simp [quadSet]
    · rw [hRotRing]; simp [quadSet]
    · rw [hRotRing, hNextEq]; simp [quadSet]

  have hQuadBase0 : ∀ (x_lo r_lo x_hi r_hi : ℝ), 0 < r_lo → 0 < r_hi →
      ∀ (d : Fin 4), (0 : Fin 4) ≠ d →
      ∀ (S₁ S₂ : Set R3), S₁ ⊆ quadSet x_lo r_lo x_hi r_hi 0 →
        S₂ ⊆ quadSet x_lo r_lo x_hi r_hi d →
        convexHull ℝ S₁ ∩ convexHull ℝ S₂ ⊆ convexHull ℝ (S₁ ∩ S₂) := by
    intro x_lo r_lo x_hi r_hi hr_lo hr_hi d hd S₁ S₂ hS₁ hS₂
    let u₀ := sleeveCornerRing p x_lo r_lo 0
    let u₁ := sleeveCornerRing p x_lo r_lo 1
    let w₀ := sleeveCornerRing p x_hi r_hi 0
    let w₁ := sleeveCornerRing p x_hi r_hi 1
    fin_cases d <;> simp only [hF0, hF1, hF2, hF3] at hS₂
    · exact absurd rfl hd
    · let ℓ_EN : R3 → ℝ := fun x => (x 2 - p.2) - (x 1 - p.1)
      have hAff : isAff1 ℓ_EN := by
        intro x y a b hab
        have hb_eq : b = 1 - a := by linarith
        dsimp only [ℓ_EN]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb_eq]
        ring
      have hA_le : ∀ v ∈ S₁, ℓ_EN v ≤ 0 := by
        intro v hv
        rcases hS₁ hv with rfl | rfl | rfl | rfl <;>
          simp only [ℓ_EN, hN0, hCR0, hCR1, hMk1, hMk2] <;> linarith
      have hB_ge : ∀ w ∈ S₂, 0 ≤ ℓ_EN w := by
        intro w hw
        rcases hS₂ hw with rfl | rfl | rfl | rfl <;>
          simp only [ℓ_EN, hN1, hCR1, hCR2, hMk1, hMk2] <;> linarith
      apply hSep ℓ_EN S₁ S₂ hAff hA_le hB_ge
      apply hTwoPt u₁ w₁
      · rintro v ⟨hv, hv0⟩
        rcases hS₁ hv with rfl | rfl | rfl | rfl
        · exfalso; simp only [ℓ_EN, hCR0, hMk1, hMk2] at hv0; linarith
        · exact Or.inl rfl
        · exfalso; simp only [ℓ_EN, hCR0, hMk1, hMk2] at hv0; linarith
        · exact Or.inr rfl
      · rintro w ⟨hw, hw0⟩
        rcases hS₂ hw with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exfalso; simp only [ℓ_EN, hN1, hCR2, hMk1, hMk2] at hw0; linarith
        · exact Or.inr rfl
        · exfalso; simp only [ℓ_EN, hN1, hCR2, hMk1, hMk2] at hw0; linarith
    · let ℓ_WE : R3 → ℝ := fun x => p.1 - x 1
      have hAff : isAff1 ℓ_WE := by
        intro x y a b hab
        have hb_eq : b = 1 - a := by linarith
        dsimp only [ℓ_WE]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb_eq]
        ring
      have hA_le : ∀ v ∈ S₁, ℓ_WE v ≤ 0 := by
        intro v hv
        rcases hS₁ hv with rfl | rfl | rfl | rfl <;>
          simp only [ℓ_WE, hN0, hCR0, hCR1, hMk1] <;> linarith
      have hB_ge : ∀ w ∈ S₂, 0 ≤ ℓ_WE w := by
        intro w hw
        rcases hS₂ hw with rfl | rfl | rfl | rfl <;>
          simp only [ℓ_WE, hN2, hCR2, hCR3, hMk1] <;> linarith
      apply hSep ℓ_WE S₁ S₂ hAff hA_le hB_ge
      apply hTwoPt u₀ u₀
      · rintro v ⟨hv, hv0⟩
        exfalso
        rcases hS₁ hv with rfl | rfl | rfl | rfl <;>
          simp only [ℓ_WE, hN0, hCR0, hCR1, hMk1] at hv0 <;> linarith
      · rintro w ⟨hw, hw0⟩
        exfalso
        rcases hS₂ hw with rfl | rfl | rfl | rfl <;>
          simp only [ℓ_WE, hN2, hCR2, hCR3, hMk1] at hw0 <;> linarith
    · let ℓ_ES : R3 → ℝ := fun x => -(x 2 - p.2) - (x 1 - p.1)
      have hAff : isAff1 ℓ_ES := by
        intro x y a b hab
        have hb_eq : b = 1 - a := by linarith
        dsimp only [ℓ_ES]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb_eq]
        ring
      have hA_le : ∀ v ∈ S₁, ℓ_ES v ≤ 0 := by
        intro v hv
        rcases hS₁ hv with rfl | rfl | rfl | rfl <;>
          simp only [ℓ_ES, hN0, hCR0, hCR1, hMk1, hMk2] <;> linarith
      have hB_ge : ∀ w ∈ S₂, 0 ≤ ℓ_ES w := by
        intro w hw
        rcases hS₂ hw with rfl | rfl | rfl | rfl <;>
          simp only [ℓ_ES, hN3, hCR0, hCR3, hMk1, hMk2] <;> linarith
      apply hSep ℓ_ES S₁ S₂ hAff hA_le hB_ge
      apply hTwoPt u₀ w₀
      · rintro v ⟨hv, hv0⟩
        rcases hS₁ hv with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exfalso; simp only [ℓ_ES, hN0, hCR1, hMk1, hMk2] at hv0; linarith
        · exact Or.inr rfl
        · exfalso; simp only [ℓ_ES, hN0, hCR1, hMk1, hMk2] at hv0; linarith
      · rintro w ⟨hw, hw0⟩
        rcases hS₂ hw with rfl | rfl | rfl | rfl
        · exfalso; simp only [ℓ_ES, hCR3, hMk1, hMk2] at hw0; linarith
        · exact Or.inl rfl
        · exfalso; simp only [ℓ_ES, hCR3, hMk1, hMk2] at hw0; linarith
        · exact Or.inr rfl

  have hQuadDiffSide : ∀ (x_lo r_lo x_hi r_hi : ℝ), 0 < r_lo → 0 < r_hi →
      ∀ (j₁ j₂ : Fin 4), j₁ ≠ j₂ →
      ∀ (S₁ S₂ : Set R3), S₁ ⊆ quadSet x_lo r_lo x_hi r_hi j₁ →
        S₂ ⊆ quadSet x_lo r_lo x_hi r_hi j₂ →
        convexHull ℝ S₁ ∩ convexHull ℝ S₂ ⊆ convexHull ℝ (S₁ ∩ S₂) := by
    intro x_lo r_lo x_hi r_hi hr_lo hr_hi j₁ j₂ hj S₁ S₂ hS₁ hS₂
    apply hRotConform (4 - j₁.val) S₁ S₂
    let d : Fin 4 := ⟨(j₂.val + (4 - j₁.val)) % 4, Nat.mod_lt _ (by decide)⟩
    have hd : (0 : Fin 4) ≠ d := by
      fin_cases j₁ <;> fin_cases j₂ <;> simp [d] at hj ⊢
    have h0_eq : (⟨(j₁.val + (4 - j₁.val)) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 0 := by
      fin_cases j₁ <;> rfl
    have hSub1 : rotIter (4 - j₁.val) '' S₁ ⊆ quadSet x_lo r_lo x_hi r_hi 0 := by
      rw [← h0_eq]
      exact (Set.image_mono hS₁).trans (hQuadRotSub (4 - j₁.val) x_lo r_lo x_hi r_hi j₁)
    have hSub2 : rotIter (4 - j₁.val) '' S₂ ⊆ quadSet x_lo r_lo x_hi r_hi d :=
      (Set.image_mono hS₂).trans (hQuadRotSub (4 - j₁.val) x_lo r_lo x_hi r_hi j₂)
    exact hQuadBase0 x_lo r_lo x_hi r_hi hr_lo hr_hi d hd _ _ hSub1 hSub2

  have hSameSideDiag : ∀ (x_lo r_lo x_hi r_hi : ℝ),
      x_lo < x_hi → 0 < r_lo → 0 < r_hi → ∀ j : Fin 4,
      let R_lo := sleeveCornerRing p x_lo r_lo
      let R_hi := sleeveCornerRing p x_hi r_hi
      let A : Set R3 := {R_lo j, R_hi (next4 j), R_hi j}
      let B : Set R3 := {R_lo j, R_lo (next4 j), R_hi (next4 j)}
      convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ (A ∩ B) := by
    intro x_lo r_lo x_hi r_hi hx hr_lo hr_hi j R_lo R_hi A B
    apply hRotConform (4 - j.val) A B
    let u₀ := R_lo 0
    let u₁ := R_lo 1
    let w₀ := R_hi 0
    let w₁ := R_hi 1
    have h0_eq : ∀ (x₀ r : ℝ),
        rotIter (4 - j.val) (sleeveCornerRing p x₀ r j) = sleeveCornerRing p x₀ r 0 := by
      intro x₀ r; rw [hRotRing]; congr 1; fin_cases j <;> rfl
    have h1_eq : ∀ (x₀ r : ℝ),
        rotIter (4 - j.val) (sleeveCornerRing p x₀ r (next4 j)) = sleeveCornerRing p x₀ r 1 := by
      intro x₀ r; rw [hRotRing]; congr 1; fin_cases j <;> decide
    have hImgA : rotIter (4 - j.val) '' A ⊆ ({u₀, w₁, w₀} : Set R3) := by
      rintro y ⟨z, rfl | rfl | rfl, rfl⟩
      · dsimp only [R_lo]; rw [h0_eq]; simp [u₀, R_lo]
      · dsimp only [R_hi]; rw [h1_eq]; simp [w₁, R_hi]
      · dsimp only [R_hi]; rw [h0_eq]; simp [w₀, R_hi]
    have hImgB : rotIter (4 - j.val) '' B ⊆ ({u₀, u₁, w₁} : Set R3) := by
      rintro y ⟨z, rfl | rfl | rfl, rfl⟩
      · dsimp only [R_lo]; rw [h0_eq]; simp [u₀, R_lo]
      · dsimp only [R_lo]; rw [h1_eq]; simp [u₁, R_lo]
      · dsimp only [R_hi]; rw [h1_eq]; simp [w₁, R_hi]
    let ℓ_diag : R3 → ℝ := fun x =>
      (x 2 - p.2) * (x_hi - x_lo) + (x_hi - x 0) * r_lo - (x 0 - x_lo) * r_hi
    have hAff : isAff1 ℓ_diag := by
      intro x y a b hab
      have hb_eq : b = 1 - a := by linarith
      dsimp only [ℓ_diag]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb_eq]
      ring
    have hdx_pos : 0 < x_hi - x_lo := sub_pos.mpr hx
    have hw0_neg : ℓ_diag w₀ < 0 := by
      have hpos : 0 < 2 * r_hi * (x_hi - x_lo) := mul_pos (by linarith) hdx_pos
      have heq : ℓ_diag w₀ = -2 * r_hi * (x_hi - x_lo) := by
        dsimp only [ℓ_diag, w₀, R_hi]
        simp only [hCR0, hMk0, hMk2]; ring
      linarith
    have hu1_pos : 0 < ℓ_diag u₁ := by
      have hpos : 0 < 2 * r_lo * (x_hi - x_lo) := mul_pos (by linarith) hdx_pos
      have heq : ℓ_diag u₁ = 2 * r_lo * (x_hi - x_lo) := by
        dsimp only [ℓ_diag, u₁, R_lo]
        simp only [hCR1, hMk0, hMk2]; ring
      linarith
    have hu0_zero : ℓ_diag u₀ = 0 := by
      dsimp only [ℓ_diag, u₀, R_lo]; simp only [hCR0, hMk0, hMk2]; ring
    have hw1_zero : ℓ_diag w₁ = 0 := by
      dsimp only [ℓ_diag, w₁, R_hi]; simp only [hCR1, hMk0, hMk2]; ring
    apply hSep ℓ_diag _ _ hAff
    · intro v hv
      rcases hImgA hv with rfl | rfl | rfl
      · exact hu0_zero.le
      · exact hw1_zero.le
      · exact hw0_neg.le
    · intro w hw
      rcases hImgB hw with rfl | rfl | rfl
      · exact hu0_zero.ge
      · exact hu1_pos.le
      · exact hw1_zero.ge
    · apply hTwoPt u₀ w₁
      · rintro v ⟨hv, hv0⟩
        rcases hImgA hv with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso; linarith
      · rintro w ⟨hw, hw0⟩
        rcases hImgB hw with rfl | rfl | rfl
        · exact Or.inl rfl
        · exfalso; linarith
        · exact Or.inr rfl

  have hSameBandInter : ∀ (x_lo r_lo x_hi r_hi : ℝ),
      x_lo < x_hi → 0 < r_lo → 0 < r_hi →
      ∀ t₁ ∈ sleeveBandTris (sleeveCornerRing p x_lo r_lo) (sleeveCornerRing p x_hi r_hi),
      ∀ t₂ ∈ sleeveBandTris (sleeveCornerRing p x_lo r_lo) (sleeveCornerRing p x_hi r_hi),
      annTriSet t₁ ∩ annTriSet t₂ ⊆
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
    intro x_lo r_lo x_hi r_hi hx hr_lo hr_hi t₁ ht₁ t₂ ht₂
    rcases List.mem_flatMap.mp ht₁ with ⟨j₁, _, ht₁_j⟩
    rcases List.mem_flatMap.mp ht₂ with ⟨j₂, _, ht₂_j⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁_j ht₂_j
    by_cases hj : j₁ = j₂
    · subst hj
      rcases ht₁_j with rfl | rfl <;> rcases ht₂_j with rfl | rfl
      · rw [Set.inter_self, Set.inter_self]; exact Set.Subset.rfl
      · rw [Set.inter_comm (annTriSet _), Set.inter_comm ({_, _, _} : Set R3)]
        exact hSameSideDiag x_lo r_lo x_hi r_hi hx hr_lo hr_hi j₁
      · exact hSameSideDiag x_lo r_lo x_hi r_hi hx hr_lo hr_hi j₁
      · rw [Set.inter_self, Set.inter_self]; exact Set.Subset.rfl
    · refine hQuadDiffSide x_lo r_lo x_hi r_hi hr_lo hr_hi j₁ j₂ hj _ _ ?_ ?_
      · rcases ht₁_j with rfl | rfl <;> (rintro v (rfl | rfl | rfl) <;> simp [quadSet, next4])
      · rcases ht₂_j with rfl | rfl <;> (rintro w (rfl | rfl | rfl) <;> simp [quadSet, next4])

  have hCrossBandInter :
      ∀ t₁ ∈ sleeveBandTris (V 0) (V 1),
      ∀ t₂ ∈ sleeveBandTris (V 1) (V 2),
      annTriSet t₁ ∩ annTriSet t₂ ⊆
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
    intro t₁ ht₁ t₂ ht₂
    rcases List.mem_flatMap.mp ht₁ with ⟨j₁, _, ht₁_j⟩
    rcases List.mem_flatMap.mp ht₂ with ⟨j₂, _, ht₂_j⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁_j ht₂_j
    have hSub1 : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ⊆ quadSet x_a r_a x_b r_b j₁ := by
      rcases ht₁_j with rfl | rfl <;>
        (rintro v (rfl | rfl | rfl) <;> simp [quadSet, V, xRing, rRing, next4])
    have hSub2 : ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ⊆ quadSet x_b r_b x_c r_c j₂ := by
      rcases ht₂_j with rfl | rfl <;>
        (rintro w (rfl | rfl | rfl) <;> simp [quadSet, V, xRing, rRing, next4])
    let ℓ_band : R3 → ℝ := fun x => x 0 - x_b
    have hAff : isAff1 ℓ_band := by
      intro x y a b hab
      have hb_eq : b = 1 - a := by linarith
      dsimp only [ℓ_band]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb_eq]
      ring
    have hA_le : ∀ v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3), ℓ_band v ≤ 0 := by
      intro v hv
      rcases hSub1 hv with rfl | rfl | rfl | rfl <;>
        simp only [ℓ_band, hRing0] <;> linarith
    have hB_ge : ∀ w ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3), 0 ≤ ℓ_band w := by
      intro w hw
      rcases hSub2 hw with rfl | rfl | rfl | rfl <;>
        simp only [ℓ_band, hRing0] <;> linarith
    have hZero1 : {v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) | ℓ_band v = 0} ⊆
        ({V 1 j₁, V 1 (next4 j₁)} : Set R3) := by
      rintro v ⟨hv, hv0⟩
      rcases hSub1 hv with rfl | rfl | rfl | rfl
      · exfalso; simp only [ℓ_band, hRing0] at hv0; linarith
      · exfalso; simp only [ℓ_band, hRing0] at hv0; linarith
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hZero2 : {w ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) | ℓ_band w = 0} ⊆
        ({V 1 j₂, V 1 (next4 j₂)} : Set R3) := by
      rintro w ⟨hw, hw0⟩
      rcases hSub2 hw with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso; simp only [ℓ_band, hRing0] at hw0; linarith
      · exfalso; simp only [ℓ_band, hRing0] at hw0; linarith
    apply hSep ℓ_band _ _ hAff hA_le hB_ge
    by_cases hj : j₁ = j₂
    · subst hj
      exact hTwoPt (V 1 j₁) (V 1 (next4 j₁)) _ _ hZero1 hZero2
    · refine hQuadDiffSide x_b r_b x_b r_b hr_b hr_b j₁ j₂ hj _ _ ?_ ?_
      · exact hZero1.trans (by rintro v (rfl | rfl) <;> simp [quadSet, V, xRing, rRing])
      · exact hZero2.trans (by rintro w (rfl | rfl) <;> simp [quadSet, V, xRing, rRing])

  have hConfAll : ∀ t₁ ∈ T_dom, ∀ t₂ ∈ T_dom,
      annTriSet t₁ ∩ annTriSet t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
    intro t₁ ht₁ t₂ ht₂
    apply Set.Subset.antisymm
    · rcases List.mem_append.mp ht₁ with h10 | h11 <;>
        rcases List.mem_append.mp ht₂ with h20 | h21
      · exact hSameBandInter x_a r_a x_b r_b h_ab hr_a hr_b t₁ h10 t₂ h20
      · exact hCrossBandInter t₁ h10 t₂ h21
      · rw [Set.inter_comm (annTriSet t₁), Set.inter_comm ({t₁.1, t₁.2.1, t₁.2.2} : Set R3)]
        exact hCrossBandInter t₂ h20 t₁ h11
      · exact hSameBandInter x_b r_b x_c r_c h_bc hr_b hr_c t₁ h11 t₂ h21
    · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right)

  
  
  
  obtain ⟨hNC_0, hCar_0⟩ := hBandGeom x_a r_a x_b r_b h_ab hr_a hr_b
  obtain ⟨hNC_1, hCar_1⟩ := hBandGeom x_b r_b x_c r_c h_bc hr_b hr_c
  obtain ⟨hLoop_a, hSides_a⟩ := hLoopGeom x_a r_a hr_a
  obtain ⟨hLoop_c, hSides_c⟩ := hLoopGeom x_c r_c hr_c

  have hNC_all : ∀ t ∈ T_dom, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro t ht
    rcases List.mem_append.mp ht with ht0 | ht1
    · exact hNC_0 t ht0
    · exact hNC_1 t ht1

  have hOri : IsOrientedTriSurf2 T_dom :=
    ⟨hT_nodup, hDir_nodup, hNC_all, hConfAll, hFans⟩

  have hCarrier_eq : annSurfCarrier T_dom =
      ({x : R3 | x_a ≤ x 0 ∧ x 0 ≤ x_b ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) =
            (1 - (x 0 - x_a) / (x_b - x_a)) * r_a + ((x 0 - x_a) / (x_b - x_a)) * r_b} ∪
       {x : R3 | x_b ≤ x 0 ∧ x 0 ≤ x_c ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) =
            (1 - (x 0 - x_b) / (x_c - x_b)) * r_b + ((x 0 - x_b) / (x_c - x_b)) * r_c}) := by
    change annSurfCarrier
      (sleeveBandTris (sleeveCornerRing p x_a r_a) (sleeveCornerRing p x_b r_b) ++
       sleeveBandTris (sleeveCornerRing p x_b r_b) (sleeveCornerRing p x_c r_c)) = _
    rw [hSurfSplit, hCar_0, hCar_1]

  have hBdryCarrier_eq : annBdryCarrier T_dom =
      ({x : R3 | x 0 = x_a ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_a} ∪
       {x : R3 | x 0 = x_c ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_c}) := by
    rw [← hLoop_a, ← hLoop_c]
    ext y
    simp only [annBdryCarrier, hBdryEdges_eq, List.mem_append, List.mem_map, List.mem_finRange,
      true_and, Set.mem_union]
    constructor
    · rintro ⟨e, (⟨j, rfl⟩ | ⟨j, rfl⟩), hy⟩
      · exact Or.inl ⟨j, hy⟩
      · rw [segment_symm ℝ] at hy
        exact Or.inr ⟨j, hy⟩
    · rintro (⟨j, hy⟩ | ⟨j, hy⟩)
      · exact ⟨(V 0 j, V 0 (next4 j)), Or.inl ⟨j, rfl⟩, hy⟩
      · rw [segment_symm ℝ] at hy
        exact ⟨(V 2 (next4 j), V 2 j), Or.inr ⟨j, rfl⟩, hy⟩

  have hBdrySides_all : ∀ e ∈ annBdryEdges T_dom,
      ((∀ y ∈ segment ℝ e.1 e.2, y 0 = x_a) ∧
        ((∀ y ∈ segment ℝ e.1 e.2, y 1 - p.1 = r_a) ∨
         (∀ y ∈ segment ℝ e.1 e.2, y 1 - p.1 = -r_a) ∨
         (∀ y ∈ segment ℝ e.1 e.2, y 2 - p.2 = r_a) ∨
         (∀ y ∈ segment ℝ e.1 e.2, y 2 - p.2 = -r_a))) ∨
      ((∀ y ∈ segment ℝ e.1 e.2, y 0 = x_c) ∧
        ((∀ y ∈ segment ℝ e.1 e.2, y 1 - p.1 = r_c) ∨
         (∀ y ∈ segment ℝ e.1 e.2, y 1 - p.1 = -r_c) ∨
         (∀ y ∈ segment ℝ e.1 e.2, y 2 - p.2 = r_c) ∨
         (∀ y ∈ segment ℝ e.1 e.2, y 2 - p.2 = -r_c))) := by
    intro e he
    rw [hBdryEdges_eq, List.mem_append] at he
    rcases he with he_a | he_c
    · rcases List.mem_map.mp he_a with ⟨j, _, rfl⟩
      exact Or.inl (hSides_a j)
    · rcases List.mem_map.mp he_c with ⟨j, _, rfl⟩
      right
      dsimp only
      rw [segment_symm ℝ (V 2 (next4 j)) (V 2 j)]
      exact hSides_c j

  exact ⟨hT_ne, hOri, hPreconn, hCarrier_eq, hBdryCarrier_eq, hBdrySides_all⟩


theorem pa_cut_and_injective_pushforward_sleeve (hCutPlanes : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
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
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y))))
    (D : Set R3) (h_tilde h_tilde_inv : R3 → R3) (S_dom : List AnnTri3)
    (hCont_ht : Continuous h_tilde)
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_D : IsPiecewiseAffineMapOn D h_tilde)
    (hS_ne : S_dom ≠ [])
    (hS_ori : IsOrientedTriSurf2 S_dom)
    (hS_conn : IsPreconnected (annSurfCarrier S_dom))
    (hS_sub : annSurfCarrier S_dom ⊆ D) :
    ∃ S_push : List AnnTri3,
      S_push ≠ [] ∧
      IsOrientedTriSurf2 S_push ∧
      IsPreconnected (annSurfCarrier S_push) ∧
      annSurfCarrier S_push = h_tilde '' annSurfCarrier S_dom ∧
      annBdryCarrier S_push = h_tilde '' annBdryCarrier S_dom ∧
      (∀ e ∈ annBdryEdges S_push, ∃ e₀ ∈ annBdryEdges S_dom,
        (∀ α ∈ Set.Icc (0 : ℝ) 1,
          h_tilde_inv ((1 - α) • e.1 + α • e.2) =
            (1 - α) • h_tilde_inv e.1 + α • h_tilde_inv e.2) ∧
        (∀ z ∈ segment ℝ e.1 e.2, h_tilde_inv z ∈ segment ℝ e₀.1 e₀.2)) :=
by
  
  have hHullSupp : ∀ (u₀ u₁ u₂ : R3) (S : Set R3),
      S ⊆ ({u₀, u₁, u₂} : Set R3) →
      ∀ y ∈ convexHull ℝ S,
        ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
          (u₀ ∉ S → a = 0) ∧ (u₁ ∉ S → b = 0) ∧ (u₂ ∉ S → c = 0) ∧
          a • u₀ + b • u₁ + c • u₂ = y := by
    intro u₀ u₁ u₂ S hS
    let B : Set R3 := {y : R3 | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      (u₀ ∉ S → a = 0) ∧ (u₁ ∉ S → b = 0) ∧ (u₂ ∉ S → c = 0) ∧
      a • u₀ + b • u₁ + c • u₂ = y}
    have hSub : S ⊆ B := by
      intro z hz
      have hmem : z = u₀ ∨ z = u₁ ∨ z = u₂ := by simpa using hS hz
      rcases hmem with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
          fun h => False.elim (h hz), fun _ => rfl, fun _ => rfl, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
          fun _ => rfl, fun h => False.elim (h hz), fun _ => rfl, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
          fun _ => rfl, fun _ => rfl, fun h => False.elim (h hz), by simp⟩
    have hConv : Convex ℝ B := by
      rintro y₁ ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hsum₁, hu₀₁, hu₁₁, hu₂₁, rfl⟩
             y₂ ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hsum₂, hu₀₂, hu₁₂, hu₂₂, rfl⟩
             α β hα hβ hαβ
      refine ⟨α * a₁ + β * a₂, α * b₁ + β * b₂, α * c₁ + β * c₂,
        by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_⟩
      · calc (α * a₁ + β * a₂) + (α * b₁ + β * b₂) + (α * c₁ + β * c₂)
            = α * (a₁ + b₁ + c₁) + β * (a₂ + b₂ + c₂) := by ring
          _ = α * 1 + β * 1 := by rw [hsum₁, hsum₂]
          _ = 1 := by linarith
      · intro h0; simp [hu₀₁ h0, hu₀₂ h0]
      · intro h1; simp [hu₁₁ h1, hu₁₂ h1]
      · intro h2; simp [hu₂₁ h2, hu₂₂ h2]
      · module
    exact convexHull_min hSub hConv

  have hBaryMemHull : ∀ (u₀ u₁ u₂ : R3) (a b c : ℝ),
      0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      a • u₀ + b • u₁ + c • u₂ ∈ convexHull ℝ ({u₀, u₁, u₂} : Set R3) := by
    intro u₀ u₁ u₂ a b c ha hb hc hsum
    have hu₀ : u₀ ∈ convexHull ℝ ({u₀, u₁, u₂} : Set R3) :=
      subset_convexHull ℝ _ (by simp)
    have hu₁ : u₁ ∈ convexHull ℝ ({u₀, u₁, u₂} : Set R3) :=
      subset_convexHull ℝ _ (by simp)
    have hu₂ : u₂ ∈ convexHull ℝ ({u₀, u₁, u₂} : Set R3) :=
      subset_convexHull ℝ _ (by simp)
    by_cases hbc : b + c = 0
    · have hb0 : b = 0 := by linarith
      have hc0 : c = 0 := by linarith
      have ha1 : a = 1 := by linarith
      simpa [ha1, hb0, hc0] using hu₀
    · have hbc_pos : 0 < b + c := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
      let q : R3 := (b / (b + c)) • u₁ + (c / (b + c)) • u₂
      have hq : q ∈ convexHull ℝ ({u₀, u₁, u₂} : Set R3) := by
        refine (convex_convexHull ℝ _) hu₁ hu₂ (div_nonneg hb hbc_pos.le)
          (div_nonneg hc hbc_pos.le) ?_
        rw [← add_div, div_self hbc]
      have hcomb : a • u₀ + (b + c) • q ∈ convexHull ℝ ({u₀, u₁, u₂} : Set R3) :=
        (convex_convexHull ℝ _) hu₀ hq ha hbc_pos.le (by linarith)
      have hEq : a • u₀ + (b + c) • q = a • u₀ + b • u₁ + c • u₂ := by
        dsimp only [q]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc, mul_div_cancel₀ _ hbc, add_assoc]
      rwa [← hEq]

  have hDiffIndep : ∀ {u₀ u₁ u₂ : R3},
      ¬ Collinear ℝ ({u₀, u₁, u₂} : Set R3) →
      ∀ r s : ℝ, r • (u₁ - u₀) + s • (u₂ - u₀) = 0 → r = 0 ∧ s = 0 := by
    intro u₀ u₁ u₂ hNC r s hEq
    by_cases hr : r = 0
    · rw [hr, zero_smul, zero_add] at hEq
      by_cases hs : s = 0
      · exact ⟨hr, hs⟩
      · exfalso
        have hv20 : u₂ = u₀ := sub_eq_zero.mp ((smul_eq_zero.mp hEq).resolve_left hs)
        refine hNC ((collinear_pair ℝ u₀ u₁).subset ?_)
        intro z hz
        rcases (by simpa using hz : z = u₀ ∨ z = u₁ ∨ z = u₂) with rfl | rfl | rfl
        · simp
        · simp
        · simp [hv20]
    · exfalso
      refine hNC ((collinear_iff_of_mem (p₀ := u₀) (by simp)).mpr ⟨u₂ - u₀, ?_⟩)
      intro z hz
      rcases (by simpa using hz : z = u₀ ∨ z = u₁ ∨ z = u₂) with h | h | h
      · exact ⟨0, by simp [h]⟩
      · refine ⟨-s / r, ?_⟩
        rw [h, vadd_eq_add]
        have h1 : r • (u₁ - u₀) = (-s) • (u₂ - u₀) := by
          calc r • (u₁ - u₀) = (r • (u₁ - u₀) + s • (u₂ - u₀)) - s • (u₂ - u₀) := by abel
            _ = 0 - s • (u₂ - u₀) := by rw [hEq]
            _ = (-s) • (u₂ - u₀) := by module
        have h2 : u₁ - u₀ = (-s / r) • (u₂ - u₀) := by
          calc u₁ - u₀ = r⁻¹ • (r • (u₁ - u₀)) := by rw [inv_smul_smul₀ hr]
            _ = r⁻¹ • ((-s) • (u₂ - u₀)) := by rw [h1]
            _ = (-s / r) • (u₂ - u₀) := by rw [smul_smul, div_eq_inv_mul, mul_comm]
        calc u₁ = (u₁ - u₀) + u₀ := (sub_add_cancel u₁ u₀).symm
          _ = (-s / r) • (u₂ - u₀) + u₀ := by rw [h2]
      · exact ⟨1, by simp [h, vadd_eq_add]⟩

  have hBaryUniq : ∀ {u₀ u₁ u₂ : R3},
      ¬ Collinear ℝ ({u₀, u₁, u₂} : Set R3) →
      ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ,
        a₁ + b₁ + c₁ = 1 → a₂ + b₂ + c₂ = 1 →
        a₁ • u₀ + b₁ • u₁ + c₁ • u₂ = a₂ • u₀ + b₂ • u₁ + c₂ • u₂ →
        a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
    intro u₀ u₁ u₂ hNC a₁ b₁ c₁ a₂ b₂ c₂ h1 h2 hEq
    have hdiff : (b₁ - b₂) • (u₁ - u₀) + (c₁ - c₂) • (u₂ - u₀) = 0 := by
      have ha₁ : a₁ = 1 - b₁ - c₁ := by linarith
      have ha₂ : a₂ = 1 - b₂ - c₂ := by linarith
      calc (b₁ - b₂) • (u₁ - u₀) + (c₁ - c₂) • (u₂ - u₀)
          = ((1 - b₁ - c₁) • u₀ + b₁ • u₁ + c₁ • u₂) -
            ((1 - b₂ - c₂) • u₀ + b₂ • u₁ + c₂ • u₂) := by module
        _ = (a₁ • u₀ + b₁ • u₁ + c₁ • u₂) - (a₂ • u₀ + b₂ • u₁ + c₂ • u₂) := by rw [← ha₁, ← ha₂]
        _ = 0 := sub_eq_zero.mpr hEq
    obtain ⟨hb, hc⟩ := hDiffIndep hNC (b₁ - b₂) (c₁ - c₂) hdiff
    have hb' : b₁ = b₂ := sub_eq_zero.mp hb
    have hc' : c₁ = c₂ := sub_eq_zero.mp hc
    exact ⟨by linarith, hb', hc'⟩

  have hTriVertsNe : ∀ {u₀ u₁ u₂ : R3},
      ¬ Collinear ℝ ({u₀, u₁, u₂} : Set R3) →
      u₀ ≠ u₁ ∧ u₁ ≠ u₂ ∧ u₂ ≠ u₀ := by
    intro u₀ u₁ u₂ hNC
    refine ⟨?_, ?_, ?_⟩
    · intro hEq; rw [hEq] at hNC
      exact hNC ((collinear_pair ℝ u₁ u₂).subset
        (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto))
    · intro hEq; rw [hEq] at hNC
      exact hNC ((collinear_pair ℝ u₀ u₂).subset
        (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto))
    · intro hEq; rw [hEq] at hNC
      exact hNC ((collinear_pair ℝ u₀ u₁).subset
        (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto))

  have hDirEdgeTri : ∀ {S : List AnnTri3}, IsOrientedTriSurf2 S →
      ∀ e ∈ annDirEdges S,
        ∃ t ∈ S, ∃ w : R3,
          ({t.1, t.2.1, t.2.2} : Set R3) = {e.1, e.2, w} ∧
          ¬ Collinear ℝ ({e.1, e.2, w} : Set R3) ∧
          e.1 ≠ e.2 ∧
          e.1 ∈ annTriSet t ∧ e.2 ∈ annTriSet t ∧
          segment ℝ e.1 e.2 ⊆ annTriSet t := by
    intro S hOri e he
    rcases List.mem_flatMap.mp he with ⟨t, ht, he_mem⟩
    have hNC : ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := hOri.2.2.1 t ht
    have hSet : ∃ w : R3, ({t.1, t.2.1, t.2.2} : Set R3) = {e.1, e.2, w} := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_mem
      rcases he_mem with rfl | rfl | rfl
      · exact ⟨t.2.2, rfl⟩
      · refine ⟨t.1, ?_⟩; ext z; simp [or_comm, or_left_comm]
      · refine ⟨t.2.1, ?_⟩; ext z; simp [or_comm, or_left_comm]
    rcases hSet with ⟨w, hSetEq⟩
    have hNC' : ¬ Collinear ℝ ({e.1, e.2, w} : Set R3) := hSetEq ▸ hNC
    have hne : e.1 ≠ e.2 := (hTriVertsNe hNC').1
    have he1 : e.1 ∈ annTriSet t :=
      subset_convexHull ℝ _ (hSetEq.symm ▸ (by simp : e.1 ∈ ({e.1, e.2, w} : Set R3)))
    have he2 : e.2 ∈ annTriSet t :=
      subset_convexHull ℝ _ (hSetEq.symm ▸ (by simp : e.2 ∈ ({e.1, e.2, w} : Set R3)))
    exact ⟨t, ht, w, hSetEq, hNC', hne, he1, he2, (convex_convexHull ℝ _).segment_subset he1 he2⟩

  
  obtain ⟨_, cells, hPart, hAff_cells⟩ := hPA_D
  let planes : List (R3 × ℝ) := cells.flatten
  let S_cut : List AnnTri3 := cutSurfByPlanes planes S_dom
  obtain ⟨hCut_ne_imp, hCut_ori, hCut_car, hCut_bdry, _, hCut_sub, hCut_sign⟩ :=
    hCutPlanes planes S_dom hS_ori
  have hCut_ne : S_cut ≠ [] := hCut_ne_imp hS_ne

  have hAff_cut : ∀ t' ∈ S_cut, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn h_tilde A (annTriSet t') := by
    intro t' ht'
    let a : R3 := t'.1
    let b : R3 := t'.2.1
    let c : R3 := t'.2.2
    have ha : a ∈ annTriSet t' := subset_convexHull ℝ _ (by simp [a])
    have hb : b ∈ annTriSet t' := subset_convexHull ℝ _ (by simp [b])
    have hc : c ∈ annTriSet t' := subset_convexHull ℝ _ (by simp [c])
    let g : R3 := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
    have hg_tri : g ∈ annTriSet t' :=
      hBaryMemHull a b c (1 / 3) (1 / 3) (1 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hg_car : g ∈ annSurfCarrier S_cut := ⟨t', ht', hg_tri⟩
    rw [hCut_car] at hg_car
    have hg_D : g ∈ D := hS_sub hg_car
    rw [hPart.2.2] at hg_D
    rcases hg_D with ⟨H₀, hH₀_mem, hg_H₀⟩
    have hSub_H₀ : annTriSet t' ⊆ polyCellSet H₀ := by
      intro y hy q hq
      have hq_planes : q ∈ planes := List.mem_flatten.mpr ⟨H₀, hH₀_mem, hq⟩
      rcases hCut_sign t' ht' q hq_planes with hle | hge
      · exact hle y hy
      · have hqa : q.2 ≤ inner ℝ q.1 a := hge a ha
        have hqb : q.2 ≤ inner ℝ q.1 b := hge b hb
        have hqc : q.2 ≤ inner ℝ q.1 c := hge c hc
        have hqg : inner ℝ q.1 g ≤ q.2 := hg_H₀ q hq
        have hqg_eq : inner ℝ q.1 g =
            (1 / 3 : ℝ) * inner ℝ q.1 a + (1 / 3 : ℝ) * inner ℝ q.1 b +
              (1 / 3 : ℝ) * inner ℝ q.1 c := by
          dsimp only [g]
          rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
        have ha_le : inner ℝ q.1 a ≤ q.2 := by linarith
        have hb_le : inner ℝ q.1 b ≤ q.2 := by linarith
        have hc_le : inner ℝ q.1 c ≤ q.2 := by linarith
        have hHalfConv : Convex ℝ {z : R3 | inner ℝ q.1 z ≤ q.2} := by
          intro z₁ hz₁ z₂ hz₂ u v hu hv huv
          change inner ℝ q.1 (u • z₁ + v • z₂) ≤ q.2
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          have hz₁' : inner ℝ q.1 z₁ ≤ q.2 := hz₁
          have hz₂' : inner ℝ q.1 z₂ ≤ q.2 := hz₂
          calc u * inner ℝ q.1 z₁ + v * inner ℝ q.1 z₂
              ≤ u * q.2 + v * q.2 :=
                add_le_add (mul_le_mul_of_nonneg_left hz₁' hu)
                  (mul_le_mul_of_nonneg_left hz₂' hv)
            _ = (u + v) * q.2 := by ring
            _ = q.2 := by rw [huv, one_mul]
        have hVertsHalf : ({a, b, c} : Set R3) ⊆ {z : R3 | inner ℝ q.1 z ≤ q.2} := by
          intro z hz
          rcases (by simpa using hz : z = a ∨ z = b ∨ z = c) with rfl | rfl | rfl
          · exact ha_le
          · exact hb_le
          · exact hc_le
        exact convexHull_min hVertsHalf hHalfConv hy
    obtain ⟨A, hEqA⟩ := hAff_cells H₀ hH₀_mem
    exact ⟨A, hEqA.mono hSub_H₀⟩

  
  have hSubSeg : ∀ e' ∈ annBdryEdges S_cut, ∃ e₀ ∈ annBdryEdges S_dom,
      segment ℝ e'.1 e'.2 ⊆ segment ℝ e₀.1 e₀.2 := by
    intro e' he'_bdry
    have he'_dir : e' ∈ annDirEdges S_cut := (List.mem_filter.mp he'_bdry).1
    obtain ⟨t', ht', _, _, _, he'_ne, he'1_t', he'2_t', hSeg_t'⟩ := hDirEdgeTri hCut_ori e' he'_dir
    obtain ⟨t₁, ht₁, hSub_t1⟩ := hCut_sub t' ht'
    have he'1_t1 : e'.1 ∈ annTriSet t₁ := hSub_t1 he'1_t'
    have he'2_t1 : e'.2 ∈ annTriSet t₁ := hSub_t1 he'2_t'
    let m' : R3 := (1 / 2 : ℝ) • e'.1 + (1 / 2 : ℝ) • e'.2
    have hm'_seg' : m' ∈ segment ℝ e'.1 e'.2 := by
      rw [segment_eq_image₂]
      exact ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩
    have hm'_bdry_cut : m' ∈ annBdryCarrier S_cut := ⟨e', he'_bdry, hm'_seg'⟩
    rw [hCut_bdry] at hm'_bdry_cut
    rcases hm'_bdry_cut with ⟨e₀, he₀_bdry, hm'_seg0⟩
    have he₀_dir : e₀ ∈ annDirEdges S_dom := (List.mem_filter.mp he₀_bdry).1
    obtain ⟨t₀, ht₀, w₀, hV₀_eq, hNC₀, he₀_ne, _, _, hSeg_t₀⟩ := hDirEdgeTri hS_ori e₀ he₀_dir
    have hm'_t1 : m' ∈ annTriSet t₁ := hSub_t1 (hSeg_t' hm'_seg')
    have hm'_t0 : m' ∈ annTriSet t₀ := hSeg_t₀ hm'_seg0
    let V₁ : Set R3 := {t₁.1, t₁.2.1, t₁.2.2}
    let V₀ : Set R3 := {t₀.1, t₀.2.1, t₀.2.2}
    have hNC₁ : ¬ Collinear ℝ V₁ := hS_ori.2.2.1 t₁ ht₁
    have hm'_inter : m' ∈ convexHull ℝ (V₁ ∩ V₀) := by
      rw [← hS_ori.2.2.2.1 t₁ ht₁ t₀ ht₀]
      exact ⟨hm'_t1, hm'_t0⟩
    have hSub_V₀ : V₁ ∩ V₀ ⊆ ({e₀.1, e₀.2, w₀} : Set R3) := by
      rw [← hV₀_eq]
      exact Set.inter_subset_right
    obtain ⟨a₀, b₀, c₀, ha₀, hb₀, hc₀, hsum₀, he₀1_zero, he₀2_zero, _, hm'_bary0⟩ :=
      hHullSupp e₀.1 e₀.2 w₀ (V₁ ∩ V₀) hSub_V₀ m' hm'_inter
    have hm'_seg0' : m' ∈ segment ℝ e₀.1 e₀.2 := hm'_seg0
    rw [segment_eq_image₂] at hm'_seg0'
    rcases hm'_seg0' with ⟨⟨α₀, β₀⟩, ⟨hα₀, hβ₀, hαβ₀⟩, hm'_ab⟩
    dsimp only at hm'_ab
    have hm'_ab3 : α₀ • e₀.1 + β₀ • e₀.2 + (0 : ℝ) • w₀ = m' := by
      simpa using hm'_ab
    obtain ⟨ha₀_eq, hb₀_eq, hc₀_eq⟩ :=
      hBaryUniq hNC₀ a₀ b₀ c₀ α₀ β₀ 0 hsum₀ (by linarith) (hm'_bary0.trans hm'_ab3.symm)
    
    have hm'_not_V1 : m' ∉ V₁ := by
      intro hm'_V1
      have hReorder1 : ∃ u w : R3, V₁ = {m', u, w} := by
        rcases (by simpa [V₁] using hm'_V1 : m' = t₁.1 ∨ m' = t₁.2.1 ∨ m' = t₁.2.2) with h | h | h
        · exact ⟨t₁.2.1, t₁.2.2, by rw [h]⟩
        · refine ⟨t₁.1, t₁.2.2, ?_⟩; rw [h]; ext z; simp [V₁, or_left_comm]
        · refine ⟨t₁.1, t₁.2.1, ?_⟩; rw [h]; ext z; simp [V₁, or_comm, or_left_comm]
      rcases hReorder1 with ⟨u, w, hV₁_eq⟩
      have hNC_m : ¬ Collinear ℝ ({m', u, w} : Set R3) := hV₁_eq ▸ hNC₁
      have he'1_m : e'.1 ∈ convexHull ℝ ({m', u, w} : Set R3) := hV₁_eq ▸ he'1_t1
      have he'2_m : e'.2 ∈ convexHull ℝ ({m', u, w} : Set R3) := hV₁_eq ▸ he'2_t1
      obtain ⟨x₀, x₁, x₂, hx₀, hx₁, hx₂, hxsum, _, _, _, hx_eq⟩ :=
        hHullSupp m' u w _ Set.Subset.rfl e'.1 he'1_m
      obtain ⟨y₀, y₁, y₂, hy₀, hy₁, hy₂, hysum, _, _, _, hy_eq⟩ :=
        hHullSupp m' u w _ Set.Subset.rfl e'.2 he'2_m
      have hm_eq : ((x₀ + y₀) / 2) • m' + ((x₁ + y₁) / 2) • u + ((x₂ + y₂) / 2) • w =
          (1 : ℝ) • m' + (0 : ℝ) • u + (0 : ℝ) • w := by
        calc ((x₀ + y₀) / 2) • m' + ((x₁ + y₁) / 2) • u + ((x₂ + y₂) / 2) • w
            = (1 / 2 : ℝ) • (x₀ • m' + x₁ • u + x₂ • w) +
              (1 / 2 : ℝ) • (y₀ • m' + y₁ • u + y₂ • w) := by module
          _ = (1 / 2 : ℝ) • e'.1 + (1 / 2 : ℝ) • e'.2 := by rw [hx_eq, hy_eq]
          _ = m' := rfl
          _ = (1 : ℝ) • m' + (0 : ℝ) • u + (0 : ℝ) • w := by simp
      obtain ⟨_, h1_zero, h2_zero⟩ := hBaryUniq hNC_m
        ((x₀ + y₀) / 2) ((x₁ + y₁) / 2) ((x₂ + y₂) / 2) 1 0 0
        (by linarith) (by norm_num) hm_eq
      have hx₁0 : x₁ = 0 := by linarith
      have hy₁0 : y₁ = 0 := by linarith
      have hx₂0 : x₂ = 0 := by linarith
      have hy₂0 : y₂ = 0 := by linarith
      have hx₀1 : x₀ = 1 := by linarith
      have hy₀1 : y₀ = 1 := by linarith
      have he1_m' : e'.1 = m' := by rw [← hx_eq, hx₀1, hx₁0, hx₂0]; simp
      have he2_m' : e'.2 = m' := by rw [← hy_eq, hy₀1, hy₁0, hy₂0]; simp
      exact he'_ne (he1_m'.trans he2_m'.symm)
    
    have he₀1_V1 : e₀.1 ∈ V₁ := by
      by_contra hnot1
      have hnotS1 : e₀.1 ∉ V₁ ∩ V₀ := fun h => hnot1 h.1
      have ha₀_z : a₀ = 0 := he₀1_zero hnotS1
      have hb₀_1 : b₀ = 1 := by linarith
      have he₀2_inS : e₀.2 ∈ V₁ ∩ V₀ := by
        by_contra hnotS2
        have hb₀_z : b₀ = 0 := he₀2_zero hnotS2
        linarith
      have hm'_eq_e02 : m' = e₀.2 := by
        rw [← hm'_bary0, ha₀_z, hb₀_1, hc₀_eq]; simp
      exact hm'_not_V1 (hm'_eq_e02 ▸ he₀2_inS.1)
    have he₀2_V1 : e₀.2 ∈ V₁ := by
      by_contra hnot2
      have hnotS2 : e₀.2 ∉ V₁ ∩ V₀ := fun h => hnot2 h.1
      have hb₀_z : b₀ = 0 := he₀2_zero hnotS2
      have ha₀_1 : a₀ = 1 := by linarith
      have he₀1_inS : e₀.1 ∈ V₁ ∩ V₀ := by
        by_contra hnotS1
        have ha₀_z : a₀ = 0 := he₀1_zero hnotS1
        linarith
      have hm'_eq_e01 : m' = e₀.1 := by
        rw [← hm'_bary0, ha₀_1, hb₀_z, hc₀_eq]; simp
      exact hm'_not_V1 (hm'_eq_e01 ▸ he₀1_inS.1)
    
    have hReorder2 : ∃ w₁ : R3, V₁ = {e₀.1, e₀.2, w₁} := by
      rcases (by simpa [V₁] using he₀1_V1 : e₀.1 = t₁.1 ∨ e₀.1 = t₁.2.1 ∨ e₀.1 = t₁.2.2) with h1 | h1 | h1 <;>
      rcases (by simpa [V₁] using he₀2_V1 : e₀.2 = t₁.1 ∨ e₀.2 = t₁.2.1 ∨ e₀.2 = t₁.2.2) with h2 | h2 | h2
      · exact False.elim (he₀_ne (h1.trans h2.symm))
      · refine ⟨t₁.2.2, ?_⟩; rw [h1, h2]
      · refine ⟨t₁.2.1, ?_⟩; rw [h1, h2]; ext z; simp [V₁, or_comm]
      · refine ⟨t₁.2.2, ?_⟩; rw [h1, h2]; ext z; simp [V₁, or_left_comm]
      · exact False.elim (he₀_ne (h1.trans h2.symm))
      · refine ⟨t₁.1, ?_⟩; rw [h1, h2]; ext z; simp [V₁, or_comm, or_left_comm]
      · refine ⟨t₁.2.1, ?_⟩; rw [h1, h2]; ext z; simp [V₁, or_comm, or_left_comm]
      · refine ⟨t₁.1, ?_⟩; rw [h1, h2]; ext z; simp [V₁, or_comm, or_left_comm]
      · exact False.elim (he₀_ne (h1.trans h2.symm))
    rcases hReorder2 with ⟨w₁, hV₁_eq2⟩
    have hNC₁' : ¬ Collinear ℝ ({e₀.1, e₀.2, w₁} : Set R3) := hV₁_eq2 ▸ hNC₁
    obtain ⟨x₀, x₁, x₂, hx₀, hx₁, hx₂, hxsum, _, _, _, hx_eq⟩ :=
      hHullSupp e₀.1 e₀.2 w₁ _ Set.Subset.rfl e'.1 (hV₁_eq2 ▸ he'1_t1)
    obtain ⟨y₀, y₁, y₂, hy₀, hy₁, hy₂, hysum, _, _, _, hy_eq⟩ :=
      hHullSupp e₀.1 e₀.2 w₁ _ Set.Subset.rfl e'.2 (hV₁_eq2 ▸ he'2_t1)
    have hm'_eq2 : ((x₀ + y₀) / 2) • e₀.1 + ((x₁ + y₁) / 2) • e₀.2 + ((x₂ + y₂) / 2) • w₁ =
        α₀ • e₀.1 + β₀ • e₀.2 + (0 : ℝ) • w₁ := by
      calc ((x₀ + y₀) / 2) • e₀.1 + ((x₁ + y₁) / 2) • e₀.2 + ((x₂ + y₂) / 2) • w₁
          = (1 / 2 : ℝ) • (x₀ • e₀.1 + x₁ • e₀.2 + x₂ • w₁) +
            (1 / 2 : ℝ) • (y₀ • e₀.1 + y₁ • e₀.2 + y₂ • w₁) := by module
        _ = (1 / 2 : ℝ) • e'.1 + (1 / 2 : ℝ) • e'.2 := by rw [hx_eq, hy_eq]
        _ = m' := rfl
        _ = α₀ • e₀.1 + β₀ • e₀.2 := hm'_ab.symm
        _ = α₀ • e₀.1 + β₀ • e₀.2 + (0 : ℝ) • w₁ := by simp
    obtain ⟨_, _, h2_zero⟩ := hBaryUniq hNC₁'
      ((x₀ + y₀) / 2) ((x₁ + y₁) / 2) ((x₂ + y₂) / 2) α₀ β₀ 0
      (by linarith) (by linarith) hm'_eq2
    have hx₂0 : x₂ = 0 := by linarith
    have hy₂0 : y₂ = 0 := by linarith
    have he'1_seg0 : e'.1 ∈ segment ℝ e₀.1 e₀.2 := by
      rw [segment_eq_image₂]
      refine ⟨(x₀, x₁), ⟨hx₀, hx₁, by linarith⟩, ?_⟩
      simpa [hx₂0] using hx_eq
    have he'2_seg0 : e'.2 ∈ segment ℝ e₀.1 e₀.2 := by
      rw [segment_eq_image₂]
      refine ⟨(y₀, y₁), ⟨hy₀, hy₁, by linarith⟩, ?_⟩
      simpa [hy₂0] using hy_eq
    exact ⟨e₀, he₀_bdry, (convex_segment e₀.1 e₀.2).segment_subset he'1_seg0 he'2_seg0⟩

  
  have hInj : Function.Injective h_tilde := Function.LeftInverse.injective hLeft_ht
  have hInj_pair : Function.Injective (Prod.map h_tilde h_tilde) := hInj.prodMap hInj
  let Φ_tri : AnnTri3 → AnnTri3 := fun t => (h_tilde t.1, h_tilde t.2.1, h_tilde t.2.2)
  have hInj_tri : Function.Injective Φ_tri := by
    intro t₁ t₂ hEq
    rcases t₁ with ⟨a₁, b₁, c₁⟩
    rcases t₂ with ⟨a₂, b₂, c₂⟩
    simp only [Φ_tri, Prod.mk.injEq] at hEq
    exact Prod.ext (hInj hEq.1) (Prod.ext (hInj hEq.2.1) (hInj hEq.2.2))

  have hAff3 : ∀ (A : R3 →ᵃ[ℝ] R3) (p₀ p₁ p₂ : R3) (w₀ w₁ w₂ : ℝ),
      w₀ + w₁ + w₂ = 1 →
      A (w₀ • p₀ + w₁ • p₁ + w₂ • p₂) = w₀ • A p₀ + w₁ • A p₁ + w₂ • A p₂ := by
    intro A p₀ p₁ p₂ w₀ w₁ w₂ hw
    have hw₀ : w₀ = 1 - w₁ - w₂ := by linarith
    have hdecomp : w₀ • p₀ + w₁ • p₁ + w₂ • p₂ = (w₁ • (p₁ -ᵥ p₀) + w₂ • (p₂ -ᵥ p₀)) +ᵥ p₀ := by
      rw [hw₀, vsub_eq_sub, vsub_eq_sub, vadd_eq_add]
      module
    rw [hdecomp, AffineMap.map_vadd, map_add, map_smul, map_smul,
        AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub,
        vsub_eq_sub, vsub_eq_sub, vadd_eq_add, hw₀]
    module

  let S_push : List AnnTri3 := S_cut.map Φ_tri

  have hTriImg : ∀ t' ∈ S_cut, annTriSet (Φ_tri t') = h_tilde '' annTriSet t' := by
    intro t' ht'
    obtain ⟨A, hEqA⟩ := hAff_cut t' ht'
    have hV_sub : ({t'.1, t'.2.1, t'.2.2} : Set R3) ⊆ annTriSet t' :=
      subset_convexHull ℝ _
    have hV_img : ({h_tilde t'.1, h_tilde t'.2.1, h_tilde t'.2.2} : Set R3) =
        (↑A) '' ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
      calc ({h_tilde t'.1, h_tilde t'.2.1, h_tilde t'.2.2} : Set R3)
          = h_tilde '' ({t'.1, t'.2.1, t'.2.2} : Set R3) := by simp
        _ = (↑A) '' ({t'.1, t'.2.1, t'.2.2} : Set R3) := (hEqA.mono hV_sub).image_eq
    change convexHull ℝ ({h_tilde t'.1, h_tilde t'.2.1, h_tilde t'.2.2} : Set R3) =
      h_tilde '' annTriSet t'
    rw [hV_img, ← AffineMap.image_convexHull]
    exact hEqA.image_eq.symm

  have hCar_push_cut : annSurfCarrier S_push = h_tilde '' annSurfCarrier S_cut := by
    ext y
    simp only [annSurfCarrier, S_push, Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨t', ht', rfl⟩, hy⟩
      rw [hTriImg t' ht'] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨t', ht', hx⟩, rfl⟩
    · rintro ⟨x, ⟨t', ht', hx⟩, rfl⟩
      refine ⟨Φ_tri t', ⟨t', ht', rfl⟩, ?_⟩
      rw [hTriImg t' ht']
      exact ⟨x, hx, rfl⟩

  have hDirEq : annDirEdges S_push = (annDirEdges S_cut).map (Prod.map h_tilde h_tilde) := by
    unfold annDirEdges
    dsimp only [S_push]
    rw [List.flatMap_map, List.map_flatMap]
    rfl

  have hArrowsEq : ∀ (L : List AnnTri3) (v : R3),
      annLinkArrows (L.map Φ_tri) (h_tilde v) =
        (annLinkArrows L v).map (Prod.map h_tilde h_tilde) := by
    intro L v
    unfold annLinkArrows
    induction L with
    | nil => rfl
    | cons t ts ih =>
      dsimp only [Φ_tri] at ih ⊢
      simp only [List.map_cons, List.filterMap_cons]
      by_cases h1 : v = t.1
      · have h1' : h_tilde v = h_tilde t.1 := congrArg h_tilde h1
        rw [@decide_eq_true _ (Classical.propDecidable _) h1,
            @decide_eq_true _ (Classical.propDecidable _) h1']
        simp only [↓reduceIte, List.map_cons]
        rw [ih]; rfl
      · have h1' : h_tilde v ≠ h_tilde t.1 := fun h => h1 (hInj h)
        rw [@decide_eq_false _ (Classical.propDecidable _) h1,
            @decide_eq_false _ (Classical.propDecidable _) h1']
        by_cases h2 : v = t.2.1
        · have h2' : h_tilde v = h_tilde t.2.1 := congrArg h_tilde h2
          rw [@decide_eq_true _ (Classical.propDecidable _) h2,
              @decide_eq_true _ (Classical.propDecidable _) h2']
          simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
          rw [ih]; rfl
        · have h2' : h_tilde v ≠ h_tilde t.2.1 := fun h => h2 (hInj h)
          rw [@decide_eq_false _ (Classical.propDecidable _) h2,
              @decide_eq_false _ (Classical.propDecidable _) h2']
          by_cases h3 : v = t.2.2
          · have h3' : h_tilde v = h_tilde t.2.2 := congrArg h_tilde h3
            rw [@decide_eq_true _ (Classical.propDecidable _) h3,
                @decide_eq_true _ (Classical.propDecidable _) h3']
            simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
            rw [ih]; rfl
          · have h3' : h_tilde v ≠ h_tilde t.2.2 := fun h => h3 (hInj h)
            rw [@decide_eq_false _ (Classical.propDecidable _) h3,
                @decide_eq_false _ (Classical.propDecidable _) h3']
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih

  have hOri_push : IsOrientedTriSurf2 S_push := by
    refine ⟨hCut_ori.1.map hInj_tri, ?_, ?_, ?_, ?_⟩
    · 
      rw [hDirEq]
      exact hCut_ori.2.1.map hInj_pair
    · 
      intro τ hτ
      rcases List.mem_map.mp hτ with ⟨t', ht', rfl⟩
      let a : R3 := t'.1
      let b : R3 := t'.2.1
      let c : R3 := t'.2.2
      have hNC : ¬ Collinear ℝ ({a, b, c} : Set R3) := hCut_ori.2.2.1 t' ht'
      obtain ⟨A, hEqA⟩ := hAff_cut t' ht'
      have ha_eq : h_tilde a = A a := hEqA (subset_convexHull ℝ _ (by simp [a]))
      have hb_eq : h_tilde b = A b := hEqA (subset_convexHull ℝ _ (by simp [b]))
      have hc_eq : h_tilde c = A c := hEqA (subset_convexHull ℝ _ (by simp [c]))
      intro hCol
      change Collinear ℝ ({h_tilde a, h_tilde b, h_tilde c} : Set R3) at hCol
      rw [ha_eq, hb_eq, hc_eq] at hCol
      obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := A a) (by simp)).mp hCol
      obtain ⟨r_b, hAb⟩ := hv (A b) (by simp)
      obtain ⟨r_c, hAc⟩ := hv (A c) (by simp)
      rw [vadd_eq_add] at hAb hAc
      let M : ℝ := |r_b| + |r_c| + 1
      have hM_pos : 0 < M := by
        dsimp only [M]
        linarith [abs_nonneg r_b, abs_nonneg r_c]
      have h3M_pos : 0 < 3 * M := by linarith
      have h3M_ne : 3 * M ≠ 0 := ne_of_gt h3M_pos
      let w₀ : ℝ := (M + r_b - r_c) / (3 * M)
      let w₁ : ℝ := (M + r_c) / (3 * M)
      let w₂ : ℝ := (M - r_b) / (3 * M)
      have hw₀ : 0 ≤ w₀ := div_nonneg (by dsimp only [M]; linarith [neg_abs_le r_b, le_abs_self r_c]) h3M_pos.le
      have hw₁ : 0 ≤ w₁ := div_nonneg (by dsimp only [M]; linarith [abs_nonneg r_b, neg_abs_le r_c]) h3M_pos.le
      have hw₂ : 0 ≤ w₂ := div_nonneg (by dsimp only [M]; linarith [le_abs_self r_b, abs_nonneg r_c]) h3M_pos.le
      have hw_sum : w₀ + w₁ + w₂ = 1 := by
        dsimp only [w₀, w₁, w₂]
        calc (M + r_b - r_c) / (3 * M) + (M + r_c) / (3 * M) + (M - r_b) / (3 * M)
            = (3 * M) / (3 * M) := by ring
          _ = 1 := div_self h3M_ne
      let g : R3 := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
      let g' : R3 := w₀ • a + w₁ • b + w₂ • c
      have hg_mem : g ∈ annTriSet t' :=
        hBaryMemHull a b c (1 / 3) (1 / 3) (1 / 3)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hg'_mem : g' ∈ annTriSet t' :=
        hBaryMemHull a b c w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum
      have hcoeff_v : w₁ * r_b + w₂ * r_c = (1 / 3 : ℝ) * r_b + (1 / 3 : ℝ) * r_c := by
        dsimp only [w₁, w₂]
        field_simp [h3M_ne]
        ring
      have hAg_eq : A g' = A g := by
        dsimp only [g', g]
        rw [hAff3 A a b c w₀ w₁ w₂ hw_sum,
            hAff3 A a b c (1 / 3) (1 / 3) (1 / 3) (by norm_num),
            hAb, hAc]
        have hL : w₀ • A a + w₁ • (r_b • v + A a) + w₂ • (r_c • v + A a) =
            (w₀ + w₁ + w₂) • A a + (w₁ * r_b + w₂ * r_c) • v := by module
        have hR : (1 / 3 : ℝ) • A a + (1 / 3 : ℝ) • (r_b • v + A a) + (1 / 3 : ℝ) • (r_c • v + A a) =
            (1 : ℝ) • A a + ((1 / 3 : ℝ) * r_b + (1 / 3 : ℝ) * r_c) • v := by module
        rw [hL, hR, hw_sum, hcoeff_v]
      have hht_eq : h_tilde g' = h_tilde g := by
        rw [hEqA hg'_mem, hEqA hg_mem, hAg_eq]
      have hgg' : g' = g := hInj hht_eq
      have hdiff_zero : (r_c / (3 * M)) • (b - a) + (-r_b / (3 * M)) • (c - a) = 0 := by
        have hw₀_sub : w₀ - 1 / 3 = (r_b - r_c) / (3 * M) := by
          dsimp only [w₀]; field_simp [h3M_ne]; ring
        have hw₁_sub : w₁ - 1 / 3 = r_c / (3 * M) := by
          dsimp only [w₁]; field_simp [h3M_ne]; ring
        have hw₂_sub : w₂ - 1 / 3 = -r_b / (3 * M) := by
          dsimp only [w₂]; field_simp [h3M_ne]; ring
        calc (r_c / (3 * M)) • (b - a) + (-r_b / (3 * M)) • (c - a)
            = ((r_b - r_c) / (3 * M)) • a + (r_c / (3 * M)) • b + (-r_b / (3 * M)) • c := by
                have hsplit : (r_b - r_c) / (3 * M) = -(r_c / (3 * M)) - (-r_b / (3 * M)) := by ring
                rw [hsplit]
                module
          _ = (w₀ - 1 / 3) • a + (w₁ - 1 / 3) • b + (w₂ - 1 / 3) • c := by
                rw [← hw₀_sub, ← hw₁_sub, ← hw₂_sub]
          _ = g' - g := by dsimp only [g', g]; module
          _ = 0 := sub_eq_zero.mpr hgg'
      obtain ⟨_, hrb_div⟩ := hDiffIndep hNC (r_c / (3 * M)) (-r_b / (3 * M)) hdiff_zero
      have hrb0 : r_b = 0 := by
        have : -r_b = 0 := (div_eq_zero_iff.mp hrb_div).resolve_right h3M_ne
        linarith
      have hba : h_tilde b = h_tilde a := by
        rw [hb_eq, ha_eq, hAb, hrb0, zero_smul, zero_add]
      exact (hTriVertsNe hNC).1 (hInj hba).symm
    · 
      intro τ₁ hτ₁ τ₂ hτ₂
      rcases List.mem_map.mp hτ₁ with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp hτ₂ with ⟨t₂, ht₂, rfl⟩
      obtain ⟨A₁, hEqA₁⟩ := hAff_cut t₁ ht₁
      let V₁ : Set R3 := {t₁.1, t₁.2.1, t₁.2.2}
      let V₂ : Set R3 := {t₂.1, t₂.2.1, t₂.2.2}
      have hSub1 : V₁ ∩ V₂ ⊆ annTriSet t₁ :=
        Set.inter_subset_left.trans (subset_convexHull ℝ V₁)
      have hSubHull1 : convexHull ℝ (V₁ ∩ V₂) ⊆ annTriSet t₁ :=
        convexHull_mono Set.inter_subset_left
      calc annTriSet (Φ_tri t₁) ∩ annTriSet (Φ_tri t₂)
          = (h_tilde '' annTriSet t₁) ∩ (h_tilde '' annTriSet t₂) := by
              rw [hTriImg t₁ ht₁, hTriImg t₂ ht₂]
        _ = h_tilde '' (annTriSet t₁ ∩ annTriSet t₂) := (Set.image_inter hInj).symm
        _ = h_tilde '' convexHull ℝ (V₁ ∩ V₂) := by rw [hCut_ori.2.2.2.1 t₁ ht₁ t₂ ht₂]
        _ = (↑A₁) '' convexHull ℝ (V₁ ∩ V₂) := (hEqA₁.mono hSubHull1).image_eq
        _ = convexHull ℝ ((↑A₁) '' (V₁ ∩ V₂)) := AffineMap.image_convexHull A₁ _
        _ = convexHull ℝ (h_tilde '' (V₁ ∩ V₂)) := by rw [← (hEqA₁.mono hSub1).image_eq]
        _ = convexHull ℝ ((h_tilde '' V₁) ∩ (h_tilde '' V₂)) := by rw [Set.image_inter hInj]
        _ = convexHull ℝ (({(Φ_tri t₁).1, (Φ_tri t₁).2.1, (Φ_tri t₁).2.2} : Set R3) ∩
              ({(Φ_tri t₂).1, (Φ_tri t₂).2.1, (Φ_tri t₂).2.2} : Set R3)) := by
              simp [Φ_tri, V₁, V₂]
    · 
      intro w hw
      have hw_ex : ∃ v ∈ annSurfVerts S_cut, w = h_tilde v := by
        unfold annSurfVerts at hw ⊢
        rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap] at hw
        rcases hw with ⟨τ, hτ, hw_τ⟩
        rcases List.mem_map.mp hτ with ⟨t, ht, rfl⟩
        simp only [Φ_tri, List.mem_cons, List.not_mem_nil, or_false] at hw_τ
        rcases hw_τ with rfl | rfl | rfl
        · exact ⟨t.1, (@List.mem_dedup R3 (Classical.decEq R3)).mpr
            (List.mem_flatMap.mpr ⟨t, ht, by simp⟩), rfl⟩
        · exact ⟨t.2.1, (@List.mem_dedup R3 (Classical.decEq R3)).mpr
            (List.mem_flatMap.mpr ⟨t, ht, by simp⟩), rfl⟩
        · exact ⟨t.2.2, (@List.mem_dedup R3 (Classical.decEq R3)).mpr
            (List.mem_flatMap.mpr ⟨t, ht, by simp⟩), rfl⟩
      rcases hw_ex with ⟨v, hv, rfl⟩
      obtain ⟨us, hus_nd, hv_nmem, hFan⟩ := hCut_ori.2.2.2.2 v hv
      refine ⟨us.map h_tilde, hus_nd.map hInj, ?_, ?_⟩
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
        exact hv_nmem (hInj heq.symm ▸ hu)
      · rw [show annLinkArrows S_push (h_tilde v) =
            (annLinkArrows S_cut v).map (Prod.map h_tilde h_tilde) from hArrowsEq S_cut v]
        rcases hFan with ⟨hlen, hPerm⟩ | ⟨hlen, hPerm⟩
        · left
          refine ⟨by simpa using hlen, ?_⟩
          have hListEq :
              ((List.finRange us.length).map (fun i =>
                (us[i.val]'i.isLt,
                 us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))).map
                  (Prod.map h_tilde h_tilde) =
              (List.finRange (us.map h_tilde).length).map (fun i =>
                ((us.map h_tilde)[i.val]'i.isLt,
                 (us.map h_tilde)[(i.val + 1) % (us.map h_tilde).length]'(Nat.mod_lt _
                   (Nat.zero_lt_of_lt i.isLt)))) := by
            refine List.ext_getElem (by simp) ?_
            intro k hk1 hk2
            simp [List.getElem_map, List.getElem_finRange]
          exact hListEq ▸ hPerm.map (Prod.map h_tilde h_tilde)
        · right
          refine ⟨by simpa using hlen, ?_⟩
          have hListEq :
              ((List.finRange (us.length - 1)).map (fun i =>
                (us[i.val]'(by omega), us[i.val + 1]'(by omega)))).map
                  (Prod.map h_tilde h_tilde) =
              (List.finRange ((us.map h_tilde).length - 1)).map (fun i =>
                ((us.map h_tilde)[i.val]'(by omega),
                 (us.map h_tilde)[i.val + 1]'(by omega))) := by
            refine List.ext_getElem (by simp) ?_
            intro k hk1 hk2
            simp [List.getElem_map, List.getElem_finRange]
          exact hListEq ▸ hPerm.map (Prod.map h_tilde h_tilde)

  
  have hBdryEdgesEq : annBdryEdges S_push = (annBdryEdges S_cut).map (Prod.map h_tilde h_tilde) := by
    unfold annBdryEdges
    rw [hDirEq, List.filter_map]
    congr 2
    funext e'
    have hiff : Prod.map h_tilde h_tilde (e'.2, e'.1) ∈ (annDirEdges S_cut).map (Prod.map h_tilde h_tilde) ↔
        (e'.2, e'.1) ∈ annDirEdges S_cut :=
      List.mem_map_of_injective hInj_pair
    by_cases hmem : (e'.2, e'.1) ∈ annDirEdges S_cut
    · have hmem' : (h_tilde e'.2, h_tilde e'.1) ∈ (annDirEdges S_cut).map (Prod.map h_tilde h_tilde) :=
        hiff.mpr hmem
      simp [hmem, hmem']
    · have hmem' : (h_tilde e'.2, h_tilde e'.1) ∉ (annDirEdges S_cut).map (Prod.map h_tilde h_tilde) :=
        fun h => hmem (hiff.mp h)
      simp [hmem, hmem']

  have hEdgeSegImg : ∀ e' ∈ annDirEdges S_cut,
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        h_tilde ((1 - α) • e'.1 + α • e'.2) = (1 - α) • h_tilde e'.1 + α • h_tilde e'.2) ∧
      segment ℝ (h_tilde e'.1) (h_tilde e'.2) = h_tilde '' segment ℝ e'.1 e'.2 := by
    intro e' he'_dir
    obtain ⟨t', ht', _, _, _, _, he'1_t', he'2_t', hSeg_t'⟩ := hDirEdgeTri hCut_ori e' he'_dir
    obtain ⟨A, hEqA⟩ := hAff_cut t' ht'
    have hLine : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        h_tilde ((1 - α) • e'.1 + α • e'.2) = (1 - α) • h_tilde e'.1 + α • h_tilde e'.2 := by
      intro α hα
      have hx_seg : (1 - α) • e'.1 + α • e'.2 ∈ segment ℝ e'.1 e'.2 := by
        rw [segment_eq_image₂]
        exact ⟨(1 - α, α), ⟨sub_nonneg.mpr hα.2, hα.1, sub_add_cancel 1 α⟩, rfl⟩
      have hA_comb : A ((1 - α) • e'.1 + α • e'.2) = (1 - α) • A e'.1 + α • A e'.2 := by
        simpa using hAff3 A e'.1 e'.2 e'.2 (1 - α) α 0 (by ring)
      rw [hEqA (hSeg_t' hx_seg), hEqA he'1_t', hEqA he'2_t', hA_comb]
    refine ⟨hLine, ?_⟩
    ext z
    constructor
    · intro hz
      rw [segment_eq_image₂] at hz
      rcases hz with ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩
      dsimp only
      have hu_eq : u = 1 - v := by linarith
      have hv_mem : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv, by linarith⟩
      rw [hu_eq, ← hLine v hv_mem]
      refine ⟨(1 - v) • e'.1 + v • e'.2, ?_, rfl⟩
      rw [segment_eq_image₂]
      exact ⟨(1 - v, v), ⟨sub_nonneg.mpr hv_mem.2, hv_mem.1, sub_add_cancel 1 v⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [segment_eq_image₂] at hx
      rcases hx with ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩
      dsimp only
      have hu_eq : u = 1 - v := by linarith
      have hv_mem : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv, by linarith⟩
      rw [hu_eq, hLine v hv_mem, segment_eq_image₂]
      exact ⟨(1 - v, v), ⟨sub_nonneg.mpr hv_mem.2, hv_mem.1, sub_add_cancel 1 v⟩, rfl⟩

  have hCar_push : annSurfCarrier S_push = h_tilde '' annSurfCarrier S_dom := by
    rw [hCar_push_cut, hCut_car]

  have hBdry_push : annBdryCarrier S_push = h_tilde '' annBdryCarrier S_dom := by
    rw [← hCut_bdry]
    ext z
    simp only [annBdryCarrier, hBdryEdgesEq, Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨e', he', rfl⟩, hz⟩
      have he'_dir : e' ∈ annDirEdges S_cut := (List.mem_filter.mp he').1
      change z ∈ segment ℝ (h_tilde e'.1) (h_tilde e'.2) at hz
      rw [(hEdgeSegImg e' he'_dir).2] at hz
      rcases hz with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨e', he', hx⟩, rfl⟩
    · rintro ⟨x, ⟨e', he', hx⟩, rfl⟩
      have he'_dir : e' ∈ annDirEdges S_cut := (List.mem_filter.mp he').1
      refine ⟨(h_tilde e'.1, h_tilde e'.2), ⟨e', he', rfl⟩, ?_⟩
      change h_tilde x ∈ segment ℝ (h_tilde e'.1) (h_tilde e'.2)
      rw [(hEdgeSegImg e' he'_dir).2]
      exact ⟨x, hx, rfl⟩

  refine ⟨S_push, mt List.map_eq_nil_iff.mp hCut_ne, hOri_push,
    hCar_push ▸ hS_conn.image h_tilde hCont_ht.continuousOn,
    hCar_push, hBdry_push, ?_⟩
  intro e he
  rw [hBdryEdgesEq] at he
  rcases List.mem_map.mp he with ⟨e', he'_bdry, rfl⟩
  have he'_dir : e' ∈ annDirEdges S_cut := (List.mem_filter.mp he'_bdry).1
  obtain ⟨hLine, hSegEq⟩ := hEdgeSegImg e' he'_dir
  obtain ⟨e₀, he₀, hSegSub⟩ := hSubSeg e' he'_bdry
  refine ⟨e₀, he₀, ?_, ?_⟩
  · intro α hα
    dsimp only [Prod.map]
    rw [← hLine α hα, hLeft_ht, hLeft_ht, hLeft_ht]
  · intro z hz
    dsimp only [Prod.map] at hz
    rw [hSegEq] at hz
    rcases hz with ⟨x, hx, rfl⟩
    rw [hLeft_ht]
    exact hSegSub hx

