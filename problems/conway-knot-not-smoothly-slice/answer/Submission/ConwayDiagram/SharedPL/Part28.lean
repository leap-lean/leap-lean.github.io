import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem punctured_cube_bdry_18tri_frustum_chart : PuncturedCubeChartSpec :=
by
  classical
  
  
  
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun x y z => by simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun x y z => by simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun x y z => by simp [BraidClosure.mkR3]
  have hEtaR3 : ∀ q : R3, BraidClosure.mkR3 (q 0) (q 1) (q 2) = q := by
    intro q; ext i; fin_cases i <;> simp [BraidClosure.mkR3]
  have hContCoord : ∀ i : Fin 3, Continuous (fun q : R3 => q i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hContMkR3 : ∀ {α : Type} [TopologicalSpace α] {f₀ f₁ f₂ : α → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro α _ f₀ f₁ f₂ h0 h1 h2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact h0
    · exact h1
    · exact h2
  have hInner3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change inner ℝ (x 0) (y 0) + inner ℝ (x 1) (y 1) + inner ℝ (x 2) (y 2) = _
    simp [mul_comm]
  have hClosedCubeIff : ∀ (r : ℝ) (z : R3), z ∈ closedCube3 r ↔ cubeNorm3 z ≤ r := by
    intro r z
    simp only [closedCube3, cubeNorm3, Set.mem_ofPred_eq, max_le_iff]
    exact ⟨fun h => ⟨⟨h 0, h 1⟩, h 2⟩, fun ⟨⟨h0, h1⟩, h2⟩ i => by fin_cases i <;> assumption⟩
  have hOpenCubeIff : ∀ (r : ℝ) (z : R3), z ∈ openCube3 r ↔ cubeNorm3 z < r := by
    intro r z
    simp only [openCube3, cubeNorm3, Set.mem_ofPred_eq, max_lt_iff]
    exact ⟨fun h => ⟨⟨h 0, h 1⟩, h 2⟩, fun ⟨⟨h0, h1⟩, h2⟩ i => by fin_cases i <;> assumption⟩
  have hCubeBdryIff : ∀ (r : ℝ) (z : R3), z ∈ plCubeBdry r ↔ cubeNorm3 z = r := by
    intro r z
    simp only [plCubeBdry, Set.mem_sdiff, hClosedCubeIff, hOpenCubeIff, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, le_of_eq h.symm⟩⟩
  have hHull3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (a b c x : E),
      x ∈ convexHull ℝ ({a, b, c} : Set E) ↔
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          x = w₀ • a + w₁ • b + w₂ • c := by
    intro E _ _ a b c x
    constructor
    · intro hx
      let S : Set E := {y | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
        w₀ + w₁ + w₂ = 1 ∧ y = w₀ • a + w₁ • b + w₂ • c}
      have hSub : ({a, b, c} : Set E) ⊆ S := by
        rintro y (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
      have hConv : Convex ℝ S := by
        rintro y₁ ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hsum₁, rfl⟩
               y₂ ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hsum₂, rfl⟩ r₁ r₂ hr₁ hr₂ hrsum
        refine ⟨r₁ * u₀ + r₂ * v₀, r₁ * u₁ + r₂ * v₁, r₁ * u₂ + r₂ * v₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        module
      exact convexHull_min hSub hConv hx
    · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
      have ha_mem : a ∈ convexHull ℝ ({a, b, c} : Set E) := subset_convexHull ℝ _ (by simp)
      have hb_mem : b ∈ convexHull ℝ ({a, b, c} : Set E) := subset_convexHull ℝ _ (by simp)
      have hc_mem : c ∈ convexHull ℝ ({a, b, c} : Set E) := subset_convexHull ℝ _ (by simp)
      have hConvH := convex_convexHull ℝ ({a, b, c} : Set E)
      rcases eq_or_lt_of_le (add_nonneg hw₁ hw₂) with h0 | hpos
      · have hw₁0 : w₁ = 0 := by linarith
        have hw₂0 : w₂ = 0 := by linarith
        have hw₀1 : w₀ = 1 := by linarith
        rw [hw₀1, hw₁0, hw₂0]
        simpa using ha_mem
      · have hne : w₁ + w₂ ≠ 0 := ne_of_gt hpos
        let q : E := (w₁ / (w₁ + w₂)) • b + (w₂ / (w₁ + w₂)) • c
        have hq : q ∈ convexHull ℝ ({a, b, c} : Set E) :=
          hConvH hb_mem hc_mem (div_nonneg hw₁ (le_of_lt hpos)) (div_nonneg hw₂ (le_of_lt hpos))
            (by rw [← add_div, div_self hne])
        have hcomb : w₀ • a + (w₁ + w₂) • q ∈ convexHull ℝ ({a, b, c} : Set E) :=
          hConvH ha_mem hq hw₀ (le_of_lt hpos) (by linarith)
        have hEqVec : w₀ • a + w₁ • b + w₂ • c = w₀ • a + (w₁ + w₂) • q := by
          dsimp only [q]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne,
              mul_div_cancel₀ _ hne, ← add_assoc]
        rwa [hEqVec]
  have hCompInvCont : ∀ {α β : Type} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]
      {K : Set α} {S : Set β} (hK : IsCompact K) {f : α → β} {g : β → α},
      ContinuousOn f K → Set.MapsTo f K S → Set.MapsTo g S K →
      (∀ x ∈ K, g (f x) = x) → (∀ y ∈ S, f (g y) = y) → ContinuousOn g S := by
    intro α β _ _ _ K S hK f g hf_cont hf_maps hg_maps h_gf h_fg
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨f '' (K ∩ t),
      ((hK.inter_right ht).image_of_continuousOn (hf_cont.mono Set.inter_subset_left)).isClosed, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨hgy, hyS⟩
      exact ⟨⟨g y, ⟨hg_maps hyS, hgy⟩, h_fg y hyS⟩, hyS⟩
    · rintro ⟨⟨x, ⟨hxK, hxt⟩, rfl⟩, _⟩
      exact ⟨by rwa [h_gf x hxK], hf_maps hxK⟩

  
  
  
  have hSingleCone : ∀ (S₁ : Set R3) (pi0 : R3 → ℝ × ℝ)
      (T₃ : R3 × R3 × R3) (T₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
      (k_f : Fin 3) (s_f : ℝ),
      (s_f = 1 ∨ s_f = -1) →
      (∀ u ∈ ({T₃.1, T₃.2.1, T₃.2.2} : Set R3), u ∈ closedCube3 1 ∧ u k_f = s_f) →
      0 < det3Vec T₃.1 T₃.2.1 T₃.2.2 →
      0 < det2D (T₂.2.1 - T₂.1) (T₂.2.2 - T₂.1) →
      (∀ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        let q := w₀ • T₃.1 + w₁ • T₃.2.1 + w₂ • T₃.2.2
        q ∈ S₁ ∧ pi0 q = w₀ • T₂.1 + w₁ • T₂.2.1 + w₂ • T₂.2.2) →
      ∀ (v₁' v₂' v₃' : R3),
        let H' := convexHull ℝ ({v₁', v₂', v₃'} : Set R3)
        (∀ v' ∈ H', 0 < cubeNorm3 v') →
        cubeSphereProj 1 ((1 / 3 : ℝ) • v₁' + (1 / 3 : ℝ) • v₂' + (1 / 3 : ℝ) • v₃') ∈
          surfTriHull T₃ →
        (∀ n ∈ ([crossR3 T₃.2.1 T₃.2.2, crossR3 T₃.2.2 T₃.1, crossR3 T₃.1 T₃.2.1] : List R3),
          (∀ v' ∈ H', inner ℝ n v' ≤ 0) ∨ (∀ v' ∈ H', 0 ≤ inner ℝ n v')) →
        let q₁' := cubeSphereProj 1 v₁'
        let q₂' := cubeSphereProj 1 v₂'
        let q₃' := cubeSphereProj 1 v₃'
        let p₁ := pi0 q₁'
        let p₂ := pi0 q₂'
        let p₃ := pi0 q₃'
        (pi0 '' (cubeSphereProj 1 '' H') = triHull2D (p₁, p₂, p₃)) ∧
        (∀ α₁ α₂ α₃ : ℝ, 0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ → α₁ + α₂ + α₃ = 1 →
          α₁ • q₁' + α₂ • q₂' + α₃ • q₃' ∈ S₁ ∧
          pi0 (α₁ • q₁' + α₂ • q₂' + α₃ • q₃') = α₁ • p₁ + α₂ • p₂ + α₃ • p₃) ∧
        (0 < det3Vec v₁' v₂' v₃' → 0 < det2D (p₂ - p₁) (p₃ - p₁)) ∧
        (det3Vec v₁' v₂' v₃' < 0 → det2D (p₂ - p₁) (p₃ - p₁) < 0) := by
    intro S₁ pi0 T₃ T₂ k_f s_f hsf hFace hDet3 hDet2 hBary v₁' v₂' v₃' H' hPosNorm hCentIn hSign
    let u₀ := T₃.1; let u₁ := T₃.2.1; let u₂ := T₃.2.2
    let P₀ := T₂.1; let P₁ := T₂.2.1; let P₂ := T₂.2.2
    let D := det3Vec u₀ u₁ u₂
    have hD_ne : D ≠ 0 := ne_of_gt hDet3
    let n₀ := crossR3 u₁ u₂
    let n₁ := crossR3 u₂ u₀
    let n₂ := crossR3 u₀ u₁
    have hCrossDot : ∀ a b c : R3, inner ℝ (crossR3 b c) a = det3Vec a b c := by
      intro a b c
      rw [hInner3]
      simp [crossR3, det3Vec, BraidClosure.mkR3]
      ring
    have hCramer : ∀ z : R3,
        (inner ℝ n₀ z / D) • u₀ + (inner ℝ n₁ z / D) • u₁ + (inner ℝ n₂ z / D) • u₂ = z := by
      intro z
      ext i
      have hEq : (inner ℝ n₀ z) * u₀ i + (inner ℝ n₁ z) * u₁ i + (inner ℝ n₂ z) * u₂ i = D * z i := by
        rw [hCrossDot z u₁ u₂, hCrossDot z u₂ u₀, hCrossDot z u₀ u₁]
        dsimp only [D]
        fin_cases i <;> simp [det3Vec] <;> ring
      change (inner ℝ n₀ z / D) * u₀ i + (inner ℝ n₁ z / D) * u₁ i + (inner ℝ n₂ z / D) * u₂ i = z i
      field_simp [hD_ne]
      linarith [hEq]
    let vc' : R3 := (1 / 3 : ℝ) • v₁' + (1 / 3 : ℝ) • v₂' + (1 / 3 : ℝ) • v₃'
    have hv1_H : v₁' ∈ H' := subset_convexHull ℝ _ (by simp)
    have hv2_H : v₂' ∈ H' := subset_convexHull ℝ _ (by simp)
    have hv3_H : v₃' ∈ H' := subset_convexHull ℝ _ (by simp)
    have hvc_H : vc' ∈ H' :=
      (hHull3 v₁' v₂' v₃' vc').mpr ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
    have hlc_pos : 0 < cubeNorm3 vc' := hPosNorm vc' hvc_H
    have hlc_ne : cubeNorm3 vc' ≠ 0 := ne_of_gt hlc_pos
    obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, _, hvc_proj⟩ :=
      (hHull3 u₀ u₁ u₂ (cubeSphereProj 1 vc')).mp hCentIn
    have hvc_comb : vc' = (cubeNorm3 vc' * c₀) • u₀ + (cubeNorm3 vc' * c₁) • u₁ +
        (cubeNorm3 vc' * c₂) • u₂ := by
      have h1 : cubeNorm3 vc' • cubeSphereProj 1 vc' = vc' := by
        dsimp only [cubeSphereProj]
        rw [smul_smul, mul_one_div_cancel hlc_ne, one_smul]
      conv_lhs => rw [← h1]
      rw [hvc_proj, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    have hSignNonneg : ∀ n : R3,
        0 ≤ inner ℝ n vc' →
        ((∀ v' ∈ H', inner ℝ n v' ≤ 0) ∨ (∀ v' ∈ H', 0 ≤ inner ℝ n v')) →
        ∀ v' ∈ H', 0 ≤ inner ℝ n v' := by
      intro n hn_vc hbranch
      rcases hbranch with hneg | hpos
      · have h1 := hneg v₁' hv1_H
        have h2 := hneg v₂' hv2_H
        have h3 := hneg v₃' hv3_H
        have hsum_vc : inner ℝ n vc' =
            (1 / 3 : ℝ) * inner ℝ n v₁' + (1 / 3 : ℝ) * inner ℝ n v₂' + (1 / 3 : ℝ) * inner ℝ n v₃' := by
          dsimp only [vc']
          rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
        have heq1 : inner ℝ n v₁' = 0 := by linarith
        have heq2 : inner ℝ n v₂' = 0 := by linarith
        have heq3 : inner ℝ n v₃' = 0 := by linarith
        intro v' hv'
        obtain ⟨a₁, a₂, a₃, _, _, _, _, rfl⟩ := (hHull3 v₁' v₂' v₃' v').mp hv'
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
            heq1, heq2, heq3]
        norm_num
      · exact hpos
    have hn0_vc : 0 ≤ inner ℝ n₀ vc' := by
      have hd0 : inner ℝ n₀ u₀ = D := hCrossDot u₀ u₁ u₂
      have hd1 : inner ℝ n₀ u₁ = 0 := by rw [hCrossDot]; simp [det3Vec]; ring
      have hd2 : inner ℝ n₀ u₂ = 0 := by rw [hCrossDot]; simp [det3Vec]; ring
      rw [hvc_comb, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
          hd0, hd1, hd2]
      have : 0 ≤ cubeNorm3 vc' * c₀ := mul_nonneg (le_of_lt hlc_pos) hc₀
      nlinarith [hDet3]
    have hn1_vc : 0 ≤ inner ℝ n₁ vc' := by
      have hd0 : inner ℝ n₁ u₀ = 0 := by rw [hCrossDot]; simp [det3Vec]; ring
      have hd1 : inner ℝ n₁ u₁ = D := by rw [hCrossDot]; dsimp [D]; simp [det3Vec]; ring
      have hd2 : inner ℝ n₁ u₂ = 0 := by rw [hCrossDot]; simp [det3Vec]; ring
      rw [hvc_comb, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
          hd0, hd1, hd2]
      have : 0 ≤ cubeNorm3 vc' * c₁ := mul_nonneg (le_of_lt hlc_pos) hc₁
      nlinarith [hDet3]
    have hn2_vc : 0 ≤ inner ℝ n₂ vc' := by
      have hd0 : inner ℝ n₂ u₀ = 0 := by rw [hCrossDot]; simp [det3Vec]; ring
      have hd1 : inner ℝ n₂ u₁ = 0 := by rw [hCrossDot]; simp [det3Vec]; ring
      have hd2 : inner ℝ n₂ u₂ = D := by rw [hCrossDot]; dsimp [D]; simp [det3Vec]; ring
      rw [hvc_comb, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
          hd0, hd1, hd2]
      have : 0 ≤ cubeNorm3 vc' * c₂ := mul_nonneg (le_of_lt hlc_pos) hc₂
      nlinarith [hDet3]
    have hn0_H : ∀ v' ∈ H', 0 ≤ inner ℝ n₀ v' :=
      hSignNonneg n₀ hn0_vc (hSign n₀ (by simp [n₀, u₁, u₂]))
    have hn1_H : ∀ v' ∈ H', 0 ≤ inner ℝ n₁ v' :=
      hSignNonneg n₁ hn1_vc (hSign n₁ (by simp [n₁, u₀, u₂]))
    have hn2_H : ∀ v' ∈ H', 0 ≤ inner ℝ n₂ v' :=
      hSignNonneg n₂ hn2_vc (hSign n₂ (by simp [n₂, u₀, u₁]))
    have hu0_face := hFace u₀ (by simp [u₀])
    have hu1_face := hFace u₁ (by simp [u₁])
    have hu2_face := hFace u₂ (by simp [u₂])
    have hsf_sq : s_f * s_f = 1 := by rcases hsf with rfl | rfl <;> norm_num
    have hsf_abs : |s_f| = 1 := by rcases hsf with rfl | rfl <;> norm_num
    have hNormCone : ∀ v' ∈ H',
        let b₀ := inner ℝ n₀ v' / D
        let b₁ := inner ℝ n₁ v' / D
        let b₂ := inner ℝ n₂ v' / D
        0 ≤ b₀ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧
        cubeNorm3 v' = b₀ + b₁ + b₂ ∧ cubeNorm3 v' = s_f * v' k_f := by
      intro v' hv'
      let b₀ := inner ℝ n₀ v' / D
      let b₁ := inner ℝ n₁ v' / D
      let b₂ := inner ℝ n₂ v' / D
      have hb₀ : 0 ≤ b₀ := div_nonneg (hn0_H v' hv') (le_of_lt hDet3)
      have hb₁ : 0 ≤ b₁ := div_nonneg (hn1_H v' hv') (le_of_lt hDet3)
      have hb₂ : 0 ≤ b₂ := div_nonneg (hn2_H v' hv') (le_of_lt hDet3)
      have hv_eq : v' = b₀ • u₀ + b₁ • u₁ + b₂ • u₂ := (hCramer v').symm
      have hle : cubeNorm3 v' ≤ b₀ + b₁ + b₂ := by
        rw [← hClosedCubeIff]
        intro i
        have hi0 : |u₀ i| ≤ 1 := hu0_face.1 i
        have hi1 : |u₁ i| ≤ 1 := hu1_face.1 i
        have hi2 : |u₂ i| ≤ 1 := hu2_face.1 i
        have hvi : v' i = b₀ * u₀ i + b₁ * u₁ i + b₂ * u₂ i := by
          conv_lhs => rw [hv_eq]
          rfl
        rw [hvi]
        calc |b₀ * u₀ i + b₁ * u₁ i + b₂ * u₂ i|
            ≤ |b₀ * u₀ i + b₁ * u₁ i| + |b₂ * u₂ i| := abs_add_le _ _
          _ ≤ (|b₀ * u₀ i| + |b₁ * u₁ i|) + |b₂ * u₂ i| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ = b₀ * |u₀ i| + b₁ * |u₁ i| + b₂ * |u₂ i| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hb₀, abs_of_nonneg hb₁, abs_of_nonneg hb₂]
          _ ≤ b₀ * 1 + b₁ * 1 + b₂ * 1 :=
              add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi0 hb₀)
                (mul_le_mul_of_nonneg_left hi1 hb₁)) (mul_le_mul_of_nonneg_left hi2 hb₂)
          _ = b₀ + b₁ + b₂ := by ring
      have hvkf : v' k_f = (b₀ + b₁ + b₂) * s_f := by
        have hvi : v' k_f = b₀ * u₀ k_f + b₁ * u₁ k_f + b₂ * u₂ k_f := by
          conv_lhs => rw [hv_eq]
          rfl
        rw [hvi, hu0_face.2, hu1_face.2, hu2_face.2]
        ring
      have hge : b₀ + b₁ + b₂ ≤ cubeNorm3 v' := by
        have habs_kf : |v' k_f| = b₀ + b₁ + b₂ := by
          rw [hvkf, abs_mul, hsf_abs, mul_one, abs_of_nonneg (by linarith)]
        rw [← habs_kf]
        dsimp only [cubeNorm3]
        fin_cases k_f
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · exact le_max_right _ _
      have hcn : cubeNorm3 v' = b₀ + b₁ + b₂ := le_antisymm hle hge
      have hsf_mul : s_f * v' k_f = b₀ + b₁ + b₂ := by
        rw [hvkf]
        calc s_f * ((b₀ + b₁ + b₂) * s_f) = (b₀ + b₁ + b₂) * (s_f * s_f) := by ring
          _ = b₀ + b₁ + b₂ := by rw [hsf_sq, mul_one]
      exact ⟨hb₀, hb₁, hb₂, hcn, hcn.trans hsf_mul.symm⟩

    let l₁ := cubeNorm3 v₁'; let l₂ := cubeNorm3 v₂'; let l₃ := cubeNorm3 v₃'
    have hl₁ : 0 < l₁ := hPosNorm v₁' hv1_H
    have hl₂ : 0 < l₂ := hPosNorm v₂' hv2_H
    have hl₃ : 0 < l₃ := hPosNorm v₃' hv3_H
    let q₁' := cubeSphereProj 1 v₁'
    let q₂' := cubeSphereProj 1 v₂'
    let q₃' := cubeSphereProj 1 v₃'
    let p₁ := pi0 q₁'; let p₂ := pi0 q₂'; let p₃ := pi0 q₃'
    have hRayDecomp : ∀ v' ∈ H',
        ∃ m₀ m₁ m₂ : ℝ, 0 ≤ m₀ ∧ 0 ≤ m₁ ∧ 0 ≤ m₂ ∧ m₀ + m₁ + m₂ = 1 ∧
          cubeSphereProj 1 v' = m₀ • u₀ + m₁ • u₁ + m₂ • u₂ ∧
          v' = cubeNorm3 v' • cubeSphereProj 1 v' := by
      intro v' hv'
      have hlv : 0 < cubeNorm3 v' := hPosNorm v' hv'
      have hlv_ne : cubeNorm3 v' ≠ 0 := ne_of_gt hlv
      obtain ⟨hb₀, hb₁, hb₂, hcn, _⟩ := hNormCone v' hv'
      let b₀ := inner ℝ n₀ v' / D
      let b₁ := inner ℝ n₁ v' / D
      let b₂ := inner ℝ n₂ v' / D
      refine ⟨b₀ / cubeNorm3 v', b₁ / cubeNorm3 v', b₂ / cubeNorm3 v',
        div_nonneg hb₀ (le_of_lt hlv), div_nonneg hb₁ (le_of_lt hlv), div_nonneg hb₂ (le_of_lt hlv),
        by rw [← add_div, ← add_div, ← hcn, div_self hlv_ne], ?_, ?_⟩
      · dsimp only [cubeSphereProj]
        have hv_cr : v' = b₀ • u₀ + b₁ • u₁ + b₂ • u₂ := (hCramer v').symm
        calc (1 / cubeNorm3 v') • v'
            = (1 / cubeNorm3 v') • (b₀ • u₀ + b₁ • u₁ + b₂ • u₂) := congrArg ((1 / cubeNorm3 v') • ·) hv_cr
          _ = (b₀ / cubeNorm3 v') • u₀ + (b₁ / cubeNorm3 v') • u₁ + (b₂ / cubeNorm3 v') • u₂ := by
              ext i
              change (1 / cubeNorm3 v') * (b₀ * u₀ i + b₁ * u₁ i + b₂ * u₂ i) =
                (b₀ / cubeNorm3 v') * u₀ i + (b₁ / cubeNorm3 v') * u₁ i + (b₂ / cubeNorm3 v') * u₂ i
              ring
      · dsimp only [cubeSphereProj]
        rw [smul_smul, mul_one_div_cancel hlv_ne, one_smul]

    obtain ⟨μ₁₀, μ₁₁, μ₁₂, hμ₁₀, hμ₁₁, hμ₁₂, hμ₁_sum, hq₁_eq, hv₁_eq⟩ := hRayDecomp v₁' hv1_H
    obtain ⟨μ₂₀, μ₂₁, μ₂₂, hμ₂₀, hμ₂₁, hμ₂₂, hμ₂_sum, hq₂_eq, hv₂_eq⟩ := hRayDecomp v₂' hv2_H
    obtain ⟨μ₃₀, μ₃₁, μ₃₂, hμ₃₀, hμ₃₁, hμ₃₂, hμ₃_sum, hq₃_eq, hv₃_eq⟩ := hRayDecomp v₃' hv3_H
    have hp₁_eq : p₁ = μ₁₀ • P₀ + μ₁₁ • P₁ + μ₁₂ • P₂ := by
      dsimp only [p₁, q₁']
      rw [hq₁_eq]
      exact (hBary μ₁₀ μ₁₁ μ₁₂ hμ₁₀ hμ₁₁ hμ₁₂ hμ₁_sum).2
    have hp₂_eq : p₂ = μ₂₀ • P₀ + μ₂₁ • P₁ + μ₂₂ • P₂ := by
      dsimp only [p₂, q₂']
      rw [hq₂_eq]
      exact (hBary μ₂₀ μ₂₁ μ₂₂ hμ₂₀ hμ₂₁ hμ₂₂ hμ₂_sum).2
    have hp₃_eq : p₃ = μ₃₀ • P₀ + μ₃₁ • P₁ + μ₃₂ • P₂ := by
      dsimp only [p₃, q₃']
      rw [hq₃_eq]
      exact (hBary μ₃₀ μ₃₁ μ₃₂ hμ₃₀ hμ₃₁ hμ₃₂ hμ₃_sum).2

    have hAffQ : ∀ α₁ α₂ α₃ : ℝ, 0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ → α₁ + α₂ + α₃ = 1 →
        α₁ • q₁' + α₂ • q₂' + α₃ • q₃' ∈ S₁ ∧
        pi0 (α₁ • q₁' + α₂ • q₂' + α₃ • q₃') = α₁ • p₁ + α₂ • p₂ + α₃ • p₃ := by
      intro α₁ α₂ α₃ hα₁ hα₂ hα₃ hα_sum
      let w₀ := α₁ * μ₁₀ + α₂ * μ₂₀ + α₃ * μ₃₀
      let w₁ := α₁ * μ₁₁ + α₂ * μ₂₁ + α₃ * μ₃₁
      let w₂ := α₁ * μ₁₂ + α₂ * μ₂₂ + α₃ * μ₃₂
      have hw₀ : 0 ≤ w₀ := by dsimp [w₀]; nlinarith
      have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; nlinarith
      have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; nlinarith
      have hw_sum : w₀ + w₁ + w₂ = 1 := by dsimp [w₀, w₁, w₂]; nlinarith
      have hq_comb : α₁ • q₁' + α₂ • q₂' + α₃ • q₃' = w₀ • u₀ + w₁ • u₁ + w₂ • u₂ := by
        dsimp only [q₁', q₂', q₃', w₀, w₁, w₂]
        rw [hq₁_eq, hq₂_eq, hq₃_eq]
        module
      have hp_comb : w₀ • P₀ + w₁ • P₁ + w₂ • P₂ = α₁ • p₁ + α₂ • p₂ + α₃ • p₃ := by
        rw [hp₁_eq, hp₂_eq, hp₃_eq]
        dsimp only [w₀, w₁, w₂]
        module
      obtain ⟨h_in, h_map⟩ := hBary w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum
      rw [hq_comb]
      exact ⟨h_in, h_map.trans hp_comb⟩

    have hNormLinH : ∀ lam₁ lam₂ lam₃ : ℝ, 0 ≤ lam₁ → 0 ≤ lam₂ → 0 ≤ lam₃ → lam₁ + lam₂ + lam₃ = 1 →
        cubeNorm3 (lam₁ • v₁' + lam₂ • v₂' + lam₃ • v₃') = lam₁ * l₁ + lam₂ * l₂ + lam₃ * l₃ := by
      intro lam₁ lam₂ lam₃ hlam₁ hlam₂ hlam₃ hlam_sum
      let v' := lam₁ • v₁' + lam₂ • v₂' + lam₃ • v₃'
      have hv'_H : v' ∈ H' :=
        (hHull3 v₁' v₂' v₃' v').mpr ⟨lam₁, lam₂, lam₃, hlam₁, hlam₂, hlam₃, hlam_sum, rfl⟩
      have hlin := (hNormCone v' hv'_H).2.2.2.2
      have hlin1 : l₁ = s_f * v₁' k_f := (hNormCone v₁' hv1_H).2.2.2.2
      have hlin2 : l₂ = s_f * v₂' k_f := (hNormCone v₂' hv2_H).2.2.2.2
      have hlin3 : l₃ = s_f * v₃' k_f := (hNormCone v₃' hv3_H).2.2.2.2
      have hvkf : v' k_f = lam₁ * v₁' k_f + lam₂ * v₂' k_f + lam₃ * v₃' k_f := rfl
      rw [hlin, hvkf, hlin1, hlin2, hlin3]
      ring

    have hHullEq : pi0 '' (cubeSphereProj 1 '' H') = triHull2D (p₁, p₂, p₃) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨v', hv', rfl⟩, rfl⟩
        obtain ⟨lam₁, lam₂, lam₃, hlam₁, hlam₂, hlam₃, hlam_sum, rfl⟩ := (hHull3 v₁' v₂' v₃' v').mp hv'
        let S := lam₁ * l₁ + lam₂ * l₂ + lam₃ * l₃
        have hS_eq : cubeNorm3 (lam₁ • v₁' + lam₂ • v₂' + lam₃ • v₃') = S :=
          hNormLinH lam₁ lam₂ lam₃ hlam₁ hlam₂ hlam₃ hlam_sum
        have hS_pos : 0 < S := hS_eq ▸ hPosNorm _ hv'
        have hS_ne : S ≠ 0 := ne_of_gt hS_pos
        let α₁ := (lam₁ * l₁) / S; let α₂ := (lam₂ * l₂) / S; let α₃ := (lam₃ * l₃) / S
        have hα₁ : 0 ≤ α₁ := div_nonneg (mul_nonneg hlam₁ (le_of_lt hl₁)) (le_of_lt hS_pos)
        have hα₂ : 0 ≤ α₂ := div_nonneg (mul_nonneg hlam₂ (le_of_lt hl₂)) (le_of_lt hS_pos)
        have hα₃ : 0 ≤ α₃ := div_nonneg (mul_nonneg hlam₃ (le_of_lt hl₃)) (le_of_lt hS_pos)
        have hα_sum : α₁ + α₂ + α₃ = 1 := by
          dsimp only [α₁, α₂, α₃]
          rw [← add_div, ← add_div]
          exact div_self hS_ne
        have hproj_eq : cubeSphereProj 1 (lam₁ • v₁' + lam₂ • v₂' + lam₃ • v₃') =
            α₁ • q₁' + α₂ • q₂' + α₃ • q₃' := by
          dsimp only [cubeSphereProj]
          rw [hS_eq]
          conv_lhs => rw [hv₁_eq, hv₂_eq, hv₃_eq]
          ext i
          dsimp only [α₁, α₂, α₃, l₁, l₂, l₃]
          change (1 / S) * (lam₁ * (l₁ * q₁' i) + lam₂ * (l₂ * q₂' i) + lam₃ * (l₃ * q₃' i)) =
            ((lam₁ * l₁) / S) * q₁' i + ((lam₂ * l₂) / S) * q₂' i + ((lam₃ * l₃) / S) * q₃' i
          ring
        rw [hproj_eq, (hAffQ α₁ α₂ α₃ hα₁ hα₂ hα₃ hα_sum).2]
        exact (hHull3 p₁ p₂ p₃ _).mpr ⟨α₁, α₂, α₃, hα₁, hα₂, hα₃, hα_sum, rfl⟩
      · intro p hp
        obtain ⟨α₁, α₂, α₃, hα₁, hα₂, hα₃, hα_sum, rfl⟩ := (hHull3 p₁ p₂ p₃ p).mp hp
        let W := α₁ / l₁ + α₂ / l₂ + α₃ / l₃
        have hW_pos : 0 < W := by
          have h1 : 0 ≤ α₁ / l₁ := div_nonneg hα₁ (le_of_lt hl₁)
          have h2 : 0 ≤ α₂ / l₂ := div_nonneg hα₂ (le_of_lt hl₂)
          have h3 : 0 ≤ α₃ / l₃ := div_nonneg hα₃ (le_of_lt hl₃)
          by_cases ha1 : 0 < α₁
          · have : 0 < α₁ / l₁ := div_pos ha1 hl₁; dsimp [W]; linarith
          · by_cases ha2 : 0 < α₂
            · have : 0 < α₂ / l₂ := div_pos ha2 hl₂; dsimp [W]; linarith
            · have ha3 : 0 < α₃ := by linarith
              have : 0 < α₃ / l₃ := div_pos ha3 hl₃; dsimp [W]; linarith
        have hW_ne : W ≠ 0 := ne_of_gt hW_pos
        let lam₁ := (α₁ / l₁) / W; let lam₂ := (α₂ / l₂) / W; let lam₃ := (α₃ / l₃) / W
        have hlam₁ : 0 ≤ lam₁ := div_nonneg (div_nonneg hα₁ (le_of_lt hl₁)) (le_of_lt hW_pos)
        have hlam₂ : 0 ≤ lam₂ := div_nonneg (div_nonneg hα₂ (le_of_lt hl₂)) (le_of_lt hW_pos)
        have hlam₃ : 0 ≤ lam₃ := div_nonneg (div_nonneg hα₃ (le_of_lt hl₃)) (le_of_lt hW_pos)
        have hlam_sum : lam₁ + lam₂ + lam₃ = 1 := by
          dsimp only [lam₁, lam₂, lam₃]
          rw [← add_div, ← add_div]
          exact div_self hW_ne
        let v' := lam₁ • v₁' + lam₂ • v₂' + lam₃ • v₃'
        have hv'_H : v' ∈ H' :=
          (hHull3 v₁' v₂' v₃' v').mpr ⟨lam₁, lam₂, lam₃, hlam₁, hlam₂, hlam₃, hlam_sum, rfl⟩
        have hcn_v' : cubeNorm3 v' = 1 / W := by
          rw [hNormLinH lam₁ lam₂ lam₃ hlam₁ hlam₂ hlam₃ hlam_sum]
          dsimp only [lam₁, lam₂, lam₃]
          have hl1_ne : l₁ ≠ 0 := ne_of_gt hl₁
          have hl2_ne : l₂ ≠ 0 := ne_of_gt hl₂
          have hl3_ne : l₃ ≠ 0 := ne_of_gt hl₃
          calc ((α₁ / l₁) / W) * l₁ + ((α₂ / l₂) / W) * l₂ + ((α₃ / l₃) / W) * l₃
              = (((α₁ / l₁) * l₁) + ((α₂ / l₂) * l₂) + ((α₃ / l₃) * l₃)) / W := by ring
            _ = (α₁ + α₂ + α₃) / W := by
                rw [div_mul_cancel₀ _ hl1_ne, div_mul_cancel₀ _ hl2_ne, div_mul_cancel₀ _ hl3_ne]
            _ = 1 / W := by rw [hα_sum]
        have hproj_v' : cubeSphereProj 1 v' = α₁ • q₁' + α₂ • q₂' + α₃ • q₃' := by
          dsimp only [cubeSphereProj]
          rw [hcn_v', one_div_one_div]
          dsimp only [v', lam₁, lam₂, lam₃]
          conv_lhs => rw [hv₁_eq, hv₂_eq, hv₃_eq]
          have hl1_ne : l₁ ≠ 0 := ne_of_gt hl₁
          have hl2_ne : l₂ ≠ 0 := ne_of_gt hl₂
          have hl3_ne : l₃ ≠ 0 := ne_of_gt hl₃
          ext i
          dsimp only [l₁, l₂, l₃]
          change W * (((α₁ / l₁) / W) * (l₁ * q₁' i) + ((α₂ / l₂) / W) * (l₂ * q₂' i) +
            ((α₃ / l₃) / W) * (l₃ * q₃' i)) =
            α₁ * q₁' i + α₂ * q₂' i + α₃ * q₃' i
          field_simp [hW_ne, hl1_ne, hl2_ne, hl3_ne]
        refine ⟨cubeSphereProj 1 v', Set.mem_image_of_mem _ hv'_H, ?_⟩
        rw [hproj_v', (hAffQ α₁ α₂ α₃ hα₁ hα₂ hα₃ hα_sum).2]

    let deltaMu := (μ₂₁ - μ₁₁) * (μ₃₂ - μ₁₂) - (μ₂₂ - μ₁₂) * (μ₃₁ - μ₁₁)
    have hDet3Factor : det3Vec v₁' v₂' v₃' = (l₁ * l₂ * l₃) * deltaMu * D := by
      have hm1 : μ₁₀ = 1 - μ₁₁ - μ₁₂ := by linarith
      have hm2 : μ₂₀ = 1 - μ₂₁ - μ₂₂ := by linarith
      have hm3 : μ₃₀ = 1 - μ₃₁ - μ₃₂ := by linarith
      have hv1_c : ∀ i : Fin 3, v₁' i = l₁ * ((1 - μ₁₁ - μ₁₂) * u₀ i + μ₁₁ * u₁ i + μ₁₂ * u₂ i) := by
        intro i; conv_lhs => rw [hv₁_eq]; change l₁ * (cubeSphereProj 1 v₁') i; rw [hq₁_eq, hm1]
        rfl
      have hv2_c : ∀ i : Fin 3, v₂' i = l₂ * ((1 - μ₂₁ - μ₂₂) * u₀ i + μ₂₁ * u₁ i + μ₂₂ * u₂ i) := by
        intro i; conv_lhs => rw [hv₂_eq]; change l₂ * (cubeSphereProj 1 v₂') i; rw [hq₂_eq, hm2]
        rfl
      have hv3_c : ∀ i : Fin 3, v₃' i = l₃ * ((1 - μ₃₁ - μ₃₂) * u₀ i + μ₃₁ * u₁ i + μ₃₂ * u₂ i) := by
        intro i; conv_lhs => rw [hv₃_eq]; change l₃ * (cubeSphereProj 1 v₃') i; rw [hq₃_eq, hm3]
        rfl
      dsimp only [det3Vec, deltaMu, D]
      rw [hv1_c 0, hv1_c 1, hv1_c 2, hv2_c 0, hv2_c 1, hv2_c 2, hv3_c 0, hv3_c 1, hv3_c 2]
      ring
    have hDet2Factor : det2D (p₂ - p₁) (p₃ - p₁) = deltaMu * det2D (P₁ - P₀) (P₂ - P₀) := by
      have hm1 : μ₁₀ = 1 - μ₁₁ - μ₁₂ := by linarith
      have hm2 : μ₂₀ = 1 - μ₂₁ - μ₂₂ := by linarith
      have hm3 : μ₃₀ = 1 - μ₃₁ - μ₃₂ := by linarith
      rw [hp₁_eq, hp₂_eq, hp₃_eq, hm1, hm2, hm3]
      simp [det2D, deltaMu]
      ring
    have hPosMult3 : 0 < (l₁ * l₂ * l₃) * D :=
      mul_pos (mul_pos (mul_pos hl₁ hl₂) hl₃) hDet3
    refine ⟨hHullEq, hAffQ, ?_, ?_⟩
    · intro hpos3
      rw [hDet3Factor] at hpos3
      have hΔ_pos : 0 < deltaMu := by nlinarith
      rw [hDet2Factor]
      exact mul_pos hΔ_pos hDet2
    · intro hneg3
      rw [hDet3Factor] at hneg3
      have hΔ_neg : deltaMu < 0 := by nlinarith
      rw [hDet2Factor]
      exact mul_neg_of_neg_of_pos hΔ_neg hDet2

  
  
  
  let stdDomOf (a' c' η' : ℝ) : Set R3 :=
    plCubeBdry 1 \ cubeFacePatchOpen 1 1 1 (BraidClosure.mkR3 a' 1 c') η'

  have hStdChart : ∀ (a c η' : ℝ),
      0 < η' → |a| + η' < 1 → |c| + η' < 1 →
      ∃ (pi0 : R3 → ℝ × ℝ) (pi0Inv : ℝ × ℝ → R3)
        (pairs18 : List ((R3 × R3 × R3) × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))),
        ContinuousOn pi0 (stdDomOf a c η') ∧
        ContinuousOn pi0Inv (closedSquare2 3) ∧
        Set.MapsTo pi0 (stdDomOf a c η') (closedSquare2 3) ∧
        Set.MapsTo pi0Inv (closedSquare2 3) (stdDomOf a c η') ∧
        (∀ q ∈ stdDomOf a c η', pi0Inv (pi0 q) = q) ∧
        (∀ p ∈ closedSquare2 3, pi0 (pi0Inv p) = p) ∧
        (∀ q ∈ stdDomOf a c η', ∃ P ∈ pairs18, q ∈ surfTriHull P.1) ∧
        (∀ P ∈ pairs18,
          (∃ (k_f : Fin 3) (s_f : ℝ), (s_f = 1 ∨ s_f = -1) ∧
            ∀ u ∈ ({P.1.1, P.1.2.1, P.1.2.2} : Set R3), u ∈ closedCube3 1 ∧ u k_f = s_f) ∧
          0 < det3Vec P.1.1 P.1.2.1 P.1.2.2 ∧
          0 < det2D (P.2.2.1 - P.2.1) (P.2.2.2 - P.2.1) ∧
          (∀ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
            let q := w₀ • P.1.1 + w₁ • P.1.2.1 + w₂ • P.1.2.2
            q ∈ stdDomOf a c η' ∧ pi0 q = w₀ • P.2.1 + w₁ • P.2.2.1 + w₂ • P.2.2.2)) := by
    intro a c η' hη' ha hc
    have hη'_lt1 : η' < 1 := by linarith [abs_nonneg a]

    
    have hMaxMin : ∀ (U zlo zhi s₁ s₂ V_star : ℝ),
        0 < s₁ → s₁ < s₂ → -U ≤ V_star → V_star ≤ U →
        zlo + s₁ * (V_star + U) = zhi + s₂ * (V_star - U) →
        let f : ℝ → ℝ := fun V => max (zlo + s₁ * (V + U)) (zhi + s₂ * (V - U))
        let g : ℝ → ℝ := fun z => min ((z - zlo) / s₁ - U) ((z - zhi) / s₂ + U)
        (∀ V : ℝ, V ≤ V_star → f V = zlo + s₁ * (V + U)) ∧
        (∀ V : ℝ, V_star ≤ V → f V = zhi + s₂ * (V - U)) ∧
        (∀ V : ℝ, -U ≤ V → V ≤ U → zlo ≤ f V ∧ f V ≤ zhi ∧ g (f V) = V) ∧
        (∀ z : ℝ, zlo ≤ z → z ≤ zhi → -U ≤ g z ∧ g z ≤ U ∧ f (g z) = z) := by
      intro U zlo zhi s₁ s₂ V_star hs₁ hs₁₂ hVlo hVhi hMeet f g
      have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
      have hs₁_ne : s₁ ≠ 0 := ne_of_gt hs₁
      have hs₂_ne : s₂ ≠ 0 := ne_of_gt hs₂
      let z_star := zlo + s₁ * (V_star + U)
      have hz_star2 : z_star = zhi + s₂ * (V_star - U) := hMeet
      have hf_diff : ∀ V : ℝ,
          (zlo + s₁ * (V + U)) - (zhi + s₂ * (V - U)) = (s₁ - s₂) * (V - V_star) := by
        intro V; linarith [hMeet]
      have hf_le : ∀ V : ℝ, V ≤ V_star → f V = zlo + s₁ * (V + U) := by
        intro V hV
        dsimp only [f]
        exact max_eq_left (by nlinarith [hf_diff V])
      have hf_ge : ∀ V : ℝ, V_star ≤ V → f V = zhi + s₂ * (V - U) := by
        intro V hV
        dsimp only [f]
        exact max_eq_right (by nlinarith [hf_diff V])
      have hg_diff : ∀ z : ℝ,
          ((z - zlo) / s₁ - U) - ((z - zhi) / s₂ + U) =
            ((z - z_star) * (s₂ - s₁)) / (s₁ * s₂) := by
        intro z
        have hzlo_eq : zlo = z_star - s₁ * (V_star + U) := by dsimp [z_star]; ring
        have hzhi_eq : zhi = z_star - s₂ * (V_star - U) := by linarith [hz_star2]
        rw [hzlo_eq, hzhi_eq]
        field_simp [hs₁_ne, hs₂_ne]
        ring
      have hg_le : ∀ z : ℝ, z ≤ z_star → g z = (z - zlo) / s₁ - U := by
        intro z hz
        dsimp only [g]
        refine min_eq_left (sub_nonpos.mp ?_)
        rw [hg_diff z]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt (mul_pos hs₁ hs₂))
      have hg_ge : ∀ z : ℝ, z_star ≤ z → g z = (z - zhi) / s₂ + U := by
        intro z hz
        dsimp only [g]
        refine min_eq_right (sub_nonneg.mp ?_)
        rw [hg_diff z]
        exact div_nonneg (by nlinarith) (le_of_lt (mul_pos hs₁ hs₂))
      refine ⟨hf_le, hf_ge, ?_, ?_⟩
      · intro V hV1 hV2
        rcases le_total V V_star with hle | hge
        · have hfv : f V = zlo + s₁ * (V + U) := hf_le V hle
          have hfv_lo : zlo ≤ f V := by rw [hfv]; nlinarith
          have hfv_star : f V ≤ z_star := by rw [hfv]; dsimp [z_star]; nlinarith
          have hz_star_hi : z_star ≤ zhi := by rw [hz_star2]; nlinarith
          refine ⟨hfv_lo, le_trans hfv_star hz_star_hi, ?_⟩
          rw [hg_le (f V) hfv_star, hfv]
          field_simp [hs₁_ne]; ring
        · have hfv : f V = zhi + s₂ * (V - U) := hf_ge V hge
          have hfv_hi : f V ≤ zhi := by rw [hfv]; nlinarith
          have hfv_star : z_star ≤ f V := by rw [hfv, hz_star2]; nlinarith
          have hz_star_lo : zlo ≤ z_star := by dsimp [z_star]; nlinarith
          refine ⟨le_trans hz_star_lo hfv_star, hfv_hi, ?_⟩
          rw [hg_ge (f V) hfv_star, hfv]
          field_simp [hs₂_ne]; ring
      · intro z hz1 hz2
        rcases le_total z z_star with hle | hge
        · have hgz : g z = (z - zlo) / s₁ - U := hg_le z hle
          have hgz_lo : -U ≤ g z := by
            rw [hgz]
            have : 0 ≤ (z - zlo) / s₁ := div_nonneg (by linarith) (le_of_lt hs₁)
            linarith
          have hgz_star : g z ≤ V_star := by
            rw [hgz]
            have hsub : z - zlo ≤ s₁ * (V_star + U) := by dsimp [z_star] at hle; linarith
            have hdiv : (z - zlo) / s₁ ≤ V_star + U := (div_le_iff₀ hs₁).mpr (by linarith)
            linarith
          refine ⟨hgz_lo, le_trans hgz_star hVhi, ?_⟩
          rw [hf_le (g z) hgz_star, hgz]
          field_simp [hs₁_ne]; ring
        · have hgz : g z = (z - zhi) / s₂ + U := hg_ge z hge
          have hgz_hi : g z ≤ U := by
            rw [hgz]
            have : (z - zhi) / s₂ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hs₂)
            linarith
          have hgz_star : V_star ≤ g z := by
            rw [hgz]
            have hsub : s₂ * (V_star - U) ≤ z - zhi := by linarith [hz_star2]
            have hdiv : V_star - U ≤ (z - zhi) / s₂ := (le_div_iff₀ hs₂).mpr (by linarith)
            linarith
          refine ⟨le_trans hVlo hgz_star, hgz_hi, ?_⟩
          rw [hf_ge (g z) hgz_star, hgz]
          field_simp [hs₂_ne]; ring
    
    let rot2D : ℝ × ℝ → ℝ × ℝ := fun p => (-p.2, p.1)
    let rot2DInv : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, -p.1)
    let rotY : R3 → R3 := fun u => BraidClosure.mkR3 (-u 2) (u 1) (u 0)
    let rotYInv : R3 → R3 := fun u => BraidClosure.mkR3 (u 2) (u 1) (-u 0)
    have hContRot2D : Continuous rot2D := continuous_snd.neg.prodMk continuous_fst
    have hContRot2DInv : Continuous rot2DInv := continuous_snd.prodMk continuous_fst.neg
    have hContRotY : Continuous rotY :=
      hContMkR3 (hContCoord 2).neg (hContCoord 1) (hContCoord 0)
    have hContRotYInv : Continuous rotYInv :=
      hContMkR3 (hContCoord 2) (hContCoord 1) (hContCoord 0).neg
    have hContRot2DIter : ∀ k : ℕ, Continuous (rot2DInv^[k]) := by
      intro k; induction k with
      | zero => exact continuous_id
      | succ k ih => simpa only [Function.iterate_succ'] using hContRot2DInv.comp ih
    have hContRotYIter : ∀ k : ℕ, Continuous (rotY^[k]) := by
      intro k; induction k with
      | zero => exact continuous_id
      | succ k ih => simpa only [Function.iterate_succ'] using hContRotY.comp ih
    have hRot2D_li : ∀ p : ℝ × ℝ, rot2DInv (rot2D p) = p := fun p => by ext <;> dsimp [rot2D, rot2DInv] <;> ring
    have hRot2D_ri : ∀ p : ℝ × ℝ, rot2D (rot2DInv p) = p := fun p => by ext <;> dsimp [rot2D, rot2DInv] <;> ring
    have hRot2DIter_li : ∀ (k : ℕ) (p : ℝ × ℝ), (rot2DInv^[k]) ((rot2D^[k]) p) = p := by
      intro k; induction k with
      | zero => intro p; rfl
      | succ k ih =>
        intro p
        rw [Function.iterate_succ', Function.iterate_succ, Function.comp_apply, Function.comp_apply,
            ih (rot2D p), hRot2D_li]
    have hRot2DIter_ri : ∀ (k : ℕ) (p : ℝ × ℝ), (rot2D^[k]) ((rot2DInv^[k]) p) = p := by
      intro k; induction k with
      | zero => intro p; rfl
      | succ k ih =>
        intro p
        rw [Function.iterate_succ', Function.iterate_succ, Function.comp_apply, Function.comp_apply,
            ih (rot2DInv p), hRot2D_ri]
    have hRot2D_4 : ∀ p : ℝ × ℝ, (rot2D^[4]) p = p := fun p => by
      ext <;> simp [Function.iterate_succ, rot2D]
    have hRot2DInv_4 : ∀ p : ℝ × ℝ, (rot2DInv^[4]) p = p := fun p => by
      ext <;> simp [Function.iterate_succ, rot2DInv]
    have hRot2DInv_max : ∀ (k : ℕ) (p : ℝ × ℝ),
        max (|((rot2DInv^[k]) p).1|) (|((rot2DInv^[k]) p).2|) = max (|p.1|) (|p.2|) := by
      intro k; induction k with
      | zero => intro p; rfl
      | succ k ih =>
        intro p
        rw [Function.iterate_succ', Function.comp_apply]
        dsimp [rot2DInv]
        rw [abs_neg, max_comm, ih]
    have hRotY_li : ∀ u : R3, rotYInv (rotY u) = u := by
      intro u; ext i; fin_cases i <;> simp [rotY, rotYInv, BraidClosure.mkR3]
    have hRotY_ri : ∀ u : R3, rotY (rotYInv u) = u := by
      intro u; ext i; fin_cases i <;> simp [rotY, rotYInv, BraidClosure.mkR3]
    have hRotYIter_li : ∀ (k : ℕ) (u : R3), (rotYInv^[k]) ((rotY^[k]) u) = u := by
      intro k; induction k with
      | zero => intro u; rfl
      | succ k ih =>
        intro u
        rw [Function.iterate_succ', Function.iterate_succ, Function.comp_apply, Function.comp_apply,
            ih (rotY u), hRotY_li]
    have hRotYIter_ri : ∀ (k : ℕ) (u : R3), (rotY^[k]) ((rotYInv^[k]) u) = u := by
      intro k; induction k with
      | zero => intro u; rfl
      | succ k ih =>
        intro u
        rw [Function.iterate_succ', Function.iterate_succ, Function.comp_apply, Function.comp_apply,
            ih (rotYInv u), hRotY_ri]
    have hRotY_4 : ∀ u : R3, (rotY^[4]) u = u := by
      intro u; ext i; fin_cases i <;> simp [Function.iterate_succ, rotY, BraidClosure.mkR3]
    have hRotYInv_4 : ∀ u : R3, (rotYInv^[4]) u = u := by
      intro u; ext i; fin_cases i <;> simp [Function.iterate_succ, rotYInv, BraidClosure.mkR3]
    have hRotY_norm : ∀ u : R3, cubeNorm3 (rotY u) = cubeNorm3 u := by
      intro u
      dsimp only [cubeNorm3, rotY]
      rw [hMk0, hMk1, hMk2, abs_neg]
      exact le_antisymm
        (max_le (max_le (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
          (le_trans (le_max_left _ _) (le_max_left _ _)))
        (max_le (max_le (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
          (le_trans (le_max_left _ _) (le_max_left _ _)))
    have hRotYIter_xz : ∀ (k : ℕ) (u : R3),
        max (|((rotY^[k]) u) 0|) (|((rotY^[k]) u) 2|) = max (|u 0|) (|u 2|) ∧
        ((rotY^[k]) u) 1 = u 1 := by
      intro k; induction k with
      | zero => intro u; exact ⟨rfl, rfl⟩
      | succ k ih =>
        intro u
        rw [Function.iterate_succ', Function.comp_apply]
        dsimp only [rotY]
        rw [hMk0, hMk1, hMk2, abs_neg, max_comm]
        exact ih u
    have hRotY_stdDom : ∀ (a' c' : ℝ) (u : R3),
        rotY u ∈ stdDomOf a' c' η' ↔ u ∈ stdDomOf c' (-a') η' := by
      intro a' c' u
      simp only [stdDomOf, cubeFacePatchOpen, Set.mem_sdiff, Set.mem_ofPred_eq, hCubeBdryIff]
      rw [hRotY_norm]
      have h1 : (rotY u) 1 = u 1 := by dsimp [rotY]; rw [hMk1]
      have hpatch : (∀ j : Fin 3, j ≠ 1 → |(rotY u) j - (BraidClosure.mkR3 a' 1 c') j| < η') ↔
          (∀ j : Fin 3, j ≠ 1 → |u j - (BraidClosure.mkR3 c' 1 (-a')) j| < η') := by
        constructor
        · intro hj j hj1
          fin_cases j
          · have h2 := hj 2 (by decide)
            simp only [rotY, BraidClosure.mkR3, ↓reduceIte] at h2 ⊢
            exact h2
          · exact absurd rfl hj1
          · have h0 := hj 0 (by decide)
            simp only [rotY, BraidClosure.mkR3, Nat.reduceEqDiff, ↓reduceIte] at h0 ⊢
            change |u 2 - -a'| < η'
            have heq : |u 2 - -a'| = |-u 2 - a'| := by
              rw [← abs_neg, show -(u 2 - -a') = -u 2 - a' by ring]
            rwa [heq]
        · intro hj j hj1
          fin_cases j
          · have h2 := hj 2 (by decide)
            simp only [rotY, BraidClosure.mkR3, ↓reduceIte] at h2 ⊢
            change |-u 2 - a'| < η'
            have heq : |-u 2 - a'| = |u 2 - -a'| := by
              rw [← abs_neg, show -(-u 2 - a') = u 2 - -a' by ring]
            rwa [heq]
          · exact absurd rfl hj1
          · have h0 := hj 0 (by decide)
            simp only [rotY, BraidClosure.mkR3, Nat.reduceEqDiff, ↓reduceIte] at h0 ⊢
            exact h0
      rw [h1, hpatch]

    let punc : ℕ → R3 := fun k => (rotYInv^[k]) (BraidClosure.mkR3 a 1 c)
    let ak : ℕ → ℝ := fun k => (punc k) 0
    let ck : ℕ → ℝ := fun k => (punc k) 2
    have hPuncStep : ∀ k : ℕ, punc (k + 1) = BraidClosure.mkR3 (ck k) 1 (-(ak k)) ∧ (punc k) 1 = 1 := by
      intro k; induction k with
      | zero =>
        dsimp [punc, ak, ck]
        rw [hMk0, hMk1, hMk2]
        exact ⟨rfl, rfl⟩
      | succ k ih =>
        have hp1 : (punc (k + 1)) 1 = 1 := by rw [ih.1, hMk1]
        refine ⟨?_, hp1⟩
        have hsucc : punc (k + 1 + 1) = rotYInv (punc (k + 1)) :=
          Function.iterate_succ_apply' rotYInv (k + 1) (BraidClosure.mkR3 a 1 c)
        rw [hsucc]
        dsimp [rotYInv, ak, ck]
        rw [hp1]
    have hPuncMargins : ∀ k : ℕ, |ak k| + η' < 1 ∧ |ck k| + η' < 1 := by
      intro k; induction k with
      | zero =>
        dsimp [ak, ck, punc]; rw [hMk0, hMk2]; exact ⟨ha, hc⟩
      | succ k ih =>
        have hstep := (hPuncStep k).1
        have ha_next : ak (k + 1) = ck k := by dsimp [ak]; rw [hstep, hMk0]
        have hc_next : ck (k + 1) = -(ak k) := by dsimp [ck]; rw [hstep, hMk2]
        rw [ha_next, hc_next, abs_neg]
        exact ⟨ih.2, ih.1⟩
    have hRotYIter_stdDom : ∀ (k : ℕ) (u : R3),
        (rotY^[k]) u ∈ stdDomOf a c η' ↔ u ∈ stdDomOf (ak k) (ck k) η' := by
      intro k; induction k with
      | zero =>
        intro u
        have ha0 : ak 0 = a := by dsimp [ak, punc]; rw [hMk0]
        have hc0 : ck 0 = c := by dsimp [ck, punc]; rw [hMk2]
        rw [ha0, hc0]; rfl
      | succ k ih =>
        intro u
        rw [Function.iterate_succ', Function.comp_apply]
        have hcomm : rotY ((rotY^[k]) u) = (rotY^[k]) (rotY u) := (Function.iterate_succ_apply' rotY k u).symm
        rw [hcomm, ih (rotY u), hRotY_stdDom]
        have hstep := (hPuncStep k).1
        have ha_next : ak (k + 1) = ck k := by dsimp [ak]; rw [hstep, hMk0]
        have hc_next : ck (k + 1) = -(ak k) := by dsimp [ck]; rw [hstep, hMk2]
        rw [ha_next, hc_next]

    
    let fBot : ℝ × ℝ → R3 := fun p => BraidClosure.mkR3 p.1 (-1) p.2
    let eastInvSide : ℝ × ℝ → R3 := fun p =>
      BraidClosure.mkR3 1 (2 * p.1 - 3) (max ((p.2 + p.1) / 2 - 1) (p.2 - p.1 + 1))
    let eastFwdSide : R3 → ℝ × ℝ := fun q =>
      let U := (q 1 + 3) / 2
      (U, min (2 * (q 2 + 1) - U) (q 2 + U - 1))
    let eastInvTop (a' c' : ℝ) : ℝ × ℝ → R3 := fun p =>
      let U := p.1; let V := p.2
      let x := (3 - U) + (U - 2) * (a' + η')
      let zlo := -(3 - U) + (U - 2) * (c' - η')
      let zhi := (3 - U) + (U - 2) * (c' + η')
      BraidClosure.mkR3 x 1 (max (zlo + (η' / 3) * (V + U)) (zhi + (1 / 2 : ℝ) * (V - U)))
    let eastFwdTop (a' c' : ℝ) : R3 → ℝ × ℝ := fun q =>
      let U := 2 + (1 - q 0) / (1 - (a' + η'))
      let zlo := -(3 - U) + (U - 2) * (c' - η')
      let zhi := (3 - U) + (U - 2) * (c' + η')
      (U, min ((3 / η') * (q 2 - zlo) - U) (2 * (q 2 - zhi) + U))
    let fSide (k : ℕ) : ℝ × ℝ → R3 := fun p => (rotY^[k]) (eastInvSide ((rot2DInv^[k]) p))
    let fTop (k : ℕ) : ℝ × ℝ → R3 := fun p =>
      (rotY^[k]) (eastInvTop (ak k) (ck k) ((rot2DInv^[k]) p))

    let D_bot : Set (ℝ × ℝ) := {p | |p.1| ≤ 1 ∧ |p.2| ≤ 1}
    let D_side (k : ℕ) : Set (ℝ × ℝ) :=
      {p | let q := (rot2DInv^[k]) p; 1 ≤ q.1 ∧ q.1 ≤ 2 ∧ |q.2| ≤ q.1}
    let D_top (k : ℕ) : Set (ℝ × ℝ) :=
      {p | let q := (rot2DInv^[k]) p; 2 ≤ q.1 ∧ q.1 ≤ 3 ∧ |q.2| ≤ q.1}

    let pi0Inv : ℝ × ℝ → R3 := fun p =>
      let M := max (|p.1|) (|p.2|)
      if M ≤ 1 then fBot p
      else if M ≤ 2 then
        if p.1 = M then fSide 0 p
        else if p.2 = M then fSide 1 p
        else if -p.1 = M then fSide 2 p
        else fSide 3 p
      else
        if p.1 = M then fTop 0 p
        else if p.2 = M then fTop 1 p
        else if -p.1 = M then fTop 2 p
        else fTop 3 p

    
    have hContFBot : Continuous fBot :=
      hContMkR3 continuous_fst continuous_const continuous_snd
    have hContEastSide : Continuous eastInvSide :=
      hContMkR3 continuous_const ((continuous_const.mul continuous_fst).sub continuous_const)
        ((((continuous_snd.add continuous_fst).div_const 2).sub continuous_const).max
          ((continuous_snd.sub continuous_fst).add continuous_const))
    have hContEastTop : ∀ a' c' : ℝ, Continuous (eastInvTop a' c') := fun a' c' => by
      have hU : Continuous (fun p : ℝ × ℝ => p.1) := continuous_fst
      have hV : Continuous (fun p : ℝ × ℝ => p.2) := continuous_snd
      have hx : Continuous (fun p : ℝ × ℝ => (3 - p.1) + (p.1 - 2) * (a' + η')) :=
        (continuous_const.sub hU).add ((hU.sub continuous_const).mul continuous_const)
      have hzlo : Continuous (fun p : ℝ × ℝ => -(3 - p.1) + (p.1 - 2) * (c' - η')) :=
        (continuous_const.sub hU).neg.add ((hU.sub continuous_const).mul continuous_const)
      have hzhi : Continuous (fun p : ℝ × ℝ => (3 - p.1) + (p.1 - 2) * (c' + η')) :=
        (continuous_const.sub hU).add ((hU.sub continuous_const).mul continuous_const)
      exact hContMkR3 hx continuous_const
        ((hzlo.add (continuous_const.mul (hV.add hU))).max
          (hzhi.add (continuous_const.mul (hV.sub hU))))
    have hContFSide : ∀ k : ℕ, Continuous (fSide k) := fun k =>
      (hContRotYIter k).comp (hContEastSide.comp (hContRot2DIter k))
    have hContFTop : ∀ k : ℕ, Continuous (fTop k) := fun k =>
      (hContRotYIter k).comp ((hContEastTop (ak k) (ck k)).comp (hContRot2DIter k))
    have hClosedBot : IsClosed D_bot :=
      (isClosed_le continuous_fst.abs continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const)
    have hClosedSide : ∀ k : ℕ, IsClosed (D_side k) := fun k => by
      have hq1 : Continuous (fun p => ((rot2DInv^[k]) p).1) := continuous_fst.comp (hContRot2DIter k)
      have hq2 : Continuous (fun p => ((rot2DInv^[k]) p).2) := continuous_snd.comp (hContRot2DIter k)
      exact (isClosed_le continuous_const hq1).inter
        ((isClosed_le hq1 continuous_const).inter (isClosed_le hq2.abs hq1))
    have hClosedTop : ∀ k : ℕ, IsClosed (D_top k) := fun k => by
      have hq1 : Continuous (fun p => ((rot2DInv^[k]) p).1) := continuous_fst.comp (hContRot2DIter k)
      have hq2 : Continuous (fun p => ((rot2DInv^[k]) p).2) := continuous_snd.comp (hContRot2DIter k)
      exact (isClosed_le continuous_const hq1).inter
        ((isClosed_le hq1 continuous_const).inter (isClosed_le hq2.abs hq1))

    
    have hSideSector :
        (∀ p ∈ D_side 0, ∀ a' c' : ℝ, |a'| + η' < 1 →
          eastInvSide p ∈ stdDomOf a' c' η' ∧
          eastFwdSide (eastInvSide p) = p ∧
          (eastInvSide p) 0 = 1 ∧ (eastInvSide p) 1 = 2 * p.1 - 3 ∧ |(eastInvSide p) 2| ≤ 1) ∧
        (∀ q : R3, q 0 = 1 → |q 1| ≤ 1 → |q 2| ≤ 1 →
          eastFwdSide q ∈ D_side 0 ∧ eastInvSide (eastFwdSide q) = q) := by
      refine ⟨?_, ?_⟩
      · intro p hp a' c' ha'
        rcases hp with ⟨hU1, hU2, hVabs⟩
        dsimp at hU1 hU2 hVabs
        rcases abs_le.mp hVabs with ⟨hVlo, hVhi⟩
        obtain ⟨_, _, hV_bij, _⟩ := hMaxMin p.1 (-1) 1 (1 / 2) 1 (3 * p.1 - 4)
          (by norm_num) (by norm_num) (by linarith) (by linarith) (by ring)
        have h1eq : ∀ V : ℝ, -1 + (1 / 2 : ℝ) * (V + p.1) = (V + p.1) / 2 - 1 := fun _ => by ring
        have h2eq : ∀ V : ℝ, 1 + (1 : ℝ) * (V - p.1) = V - p.1 + 1 := fun _ => by ring
        obtain ⟨hz_lo, hz_hi, hgf⟩ := hV_bij p.2 hVlo hVhi
        simp only [h1eq, h2eq] at hz_lo hz_hi hgf
        let z := max ((p.2 + p.1) / 2 - 1) (p.2 - p.1 + 1)
        have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨hz_lo, hz_hi⟩
        have hy_abs : |2 * p.1 - 3| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hbdry : eastInvSide p ∈ plCubeBdry 1 := by
          rw [hCubeBdryIff]
          dsimp only [eastInvSide, cubeNorm3]
          rw [hMk0, hMk1, hMk2, abs_one]
          exact le_antisymm (max_le (max_le le_rfl hy_abs) hz_abs)
            (le_trans (le_max_left _ _) (le_max_left _ _))
        have hnot_patch : eastInvSide p ∉ cubeFacePatchOpen 1 1 1 (BraidClosure.mkR3 a' 1 c') η' := by
          intro hpatch
          have hj0 := hpatch.2.2 0 (by decide)
          dsimp only [eastInvSide] at hj0
          rw [hMk0, hMk0] at hj0
          linarith [le_abs_self a', (abs_lt.mp hj0).2]
        have hfwd : eastFwdSide (eastInvSide p) = p := by
          dsimp only [eastFwdSide, eastInvSide]
          rw [hMk1, hMk2]
          have hU_rec : (2 * p.1 - 3 + 3) / 2 = p.1 := by ring
          rw [hU_rec]
          ext
          · rfl
          · dsimp only
            have hmin_eq : min (2 * (z + 1) - p.1) (z + p.1 - 1) =
                min ((z - -1) / (1 / 2 : ℝ) - p.1) ((z - 1) / (1 : ℝ) + p.1) := by
              congr 1 <;> ring
            rw [hmin_eq]
            exact hgf
        exact ⟨⟨hbdry, hnot_patch⟩, hfwd, hMk0 _ _ _, hMk1 _ _ _, by dsimp [eastInvSide]; rw [hMk2]; exact hz_abs⟩
      · intro q hq0 hq1 hq2
        rcases abs_le.mp hq1 with ⟨hq1_lo, hq1_hi⟩
        rcases abs_le.mp hq2 with ⟨hq2_lo, hq2_hi⟩
        let U := (q 1 + 3) / 2
        have hU1 : 1 ≤ U := by dsimp [U]; linarith
        have hU2 : U ≤ 2 := by dsimp [U]; linarith
        obtain ⟨_, _, _, hz_bij⟩ := hMaxMin U (-1) 1 (1 / 2) 1 (3 * U - 4)
          (by norm_num) (by norm_num) (by linarith) (by linarith) (by ring)
        obtain ⟨hg_lo, hg_hi, hfg⟩ := hz_bij (q 2) hq2_lo hq2_hi
        dsimp only at hfg
        have hg_eq : min (2 * (q 2 + 1) - U) (q 2 + U - 1) =
            min ((q 2 - -1) / (1 / 2 : ℝ) - U) ((q 2 - 1) / (1 : ℝ) + U) := by
          congr 1 <;> ring
        have hf_eq : ∀ V : ℝ, max ((V + U) / 2 - 1) (V - U + 1) =
            max (-1 + (1 / 2 : ℝ) * (V + U)) (1 + (1 : ℝ) * (V - U)) := fun _ => by
          congr 1 <;> ring
        refine ⟨⟨hU1, hU2, abs_le.mpr ?_⟩, ?_⟩
        · change -U ≤ min (2 * (q 2 + 1) - U) (q 2 + U - 1) ∧
            min (2 * (q 2 + 1) - U) (q 2 + U - 1) ≤ U
          rw [hg_eq]; exact ⟨hg_lo, hg_hi⟩
        · dsimp only [eastInvSide, eastFwdSide]
          have h2U : 2 * U - 3 = q 1 := by dsimp [U]; ring
          change BraidClosure.mkR3 1 (2 * U - 3) (max ((min (2 * (q 2 + 1) - U) (q 2 + U - 1) + U) / 2 - 1)
            (min (2 * (q 2 + 1) - U) (q 2 + U - 1) - U + 1)) = q
          rw [h2U, hf_eq, hg_eq, hfg, ← hq0]
          exact hEtaR3 q

    have hTopSector : ∀ (a' c' : ℝ), |a'| + η' < 1 → |c'| + η' < 1 →
        (∀ p ∈ D_top 0,
          let q := eastInvTop a' c' p
          q ∈ stdDomOf a' c' η' ∧
          eastFwdTop a' c' q = p ∧
          q 0 = (3 - p.1) + (p.1 - 2) * (a' + η') ∧
          q 1 = 1 ∧
          -(3 - p.1) + (p.1 - 2) * (c' - η') ≤ q 2 ∧
          q 2 ≤ (3 - p.1) + (p.1 - 2) * (c' + η') ∧
          (2 < p.1 → max (|q 0|) (|q 2|) < 1)) ∧
        (∀ q : R3, q 1 = 1 → a' + η' ≤ q 0 → q 0 ≤ 1 →
          let U := 2 + (1 - q 0) / (1 - (a' + η'));
          -(3 - U) + (U - 2) * (c' - η') ≤ q 2 →
          q 2 ≤ (3 - U) + (U - 2) * (c' + η') →
          eastFwdTop a' c' q ∈ D_top 0 ∧ eastInvTop a' c' (eastFwdTop a' c' q) = q) := by
      intro a' c' ha' hc'
      have h1a_pos : 0 < 1 - (a' + η') := by linarith [le_abs_self a']
      have h1a_ne : 1 - (a' + η') ≠ 0 := ne_of_gt h1a_pos
      have hs1_pos : 0 < η' / 3 := by linarith
      have hs12 : η' / 3 < 1 / 2 := by linarith
      have hη_ne : η' ≠ 0 := ne_of_gt hη'
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases hp with ⟨hU2, hU3, hVabs⟩
        dsimp at hU2 hU3 hVabs
        rcases abs_le.mp hVabs with ⟨hVlo, hVhi⟩
        let U := p.1; let V := p.2
        let x := (3 - U) + (U - 2) * (a' + η')
        let zlo := -(3 - U) + (U - 2) * (c' - η')
        let zhi := (3 - U) + (U - 2) * (c' + η')
        obtain ⟨_, _, hV_bij, _⟩ := hMaxMin U zlo zhi (η' / 3) (1 / 2) (5 * U - 12)
          hs1_pos hs12 (by dsimp [U]; linarith) (by dsimp [U]; linarith)
          (by dsimp [zlo, zhi]; ring)
        obtain ⟨hz_lo, hz_hi, hgf⟩ := hV_bij V hVlo hVhi
        let z := max (zlo + (η' / 3) * (V + U)) (zhi + (1 / 2 : ℝ) * (V - U))
        have hx_lo1 : a' + η' ≤ x := by dsimp [x, U]; nlinarith
        have hx_lo : -1 < x := by linarith [neg_le_abs a']
        have hx_hi : x ≤ 1 := by dsimp [x, U]; nlinarith
        have hzlo_ge : -1 ≤ zlo := by
          have : -1 < c' - η' := by linarith [neg_le_abs c']
          dsimp [zlo, U]; nlinarith
        have hzhi_le : zhi ≤ 1 := by
          have : c' + η' < 1 := by linarith [le_abs_self c']
          dsimp [zhi, U]; nlinarith
        have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨le_of_lt hx_lo, hx_hi⟩
        have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨le_trans hzlo_ge hz_lo, le_trans hz_hi hzhi_le⟩
        have hbdry : eastInvTop a' c' p ∈ plCubeBdry 1 := by
          rw [hCubeBdryIff]
          dsimp only [eastInvTop, cubeNorm3]
          rw [hMk0, hMk1, hMk2, abs_one]
          exact le_antisymm (max_le (max_le hx_abs le_rfl) hz_abs)
            (le_trans (le_max_right _ _) (le_max_left _ _))
        have hnot_patch : eastInvTop a' c' p ∉ cubeFacePatchOpen 1 1 1 (BraidClosure.mkR3 a' 1 c') η' := by
          intro hpatch
          have hj0 := hpatch.2.2 0 (by decide)
          dsimp only [eastInvTop] at hj0
          rw [hMk0, hMk0] at hj0
          linarith [(abs_lt.mp hj0).2, hx_lo1]
        have hfwd : eastFwdTop a' c' (eastInvTop a' c' p) = p := by
          dsimp only [eastFwdTop, eastInvTop]
          rw [hMk0, hMk2]
          have hU_rec : 2 + (1 - ((3 - p.1) + (p.1 - 2) * (a' + η'))) / (1 - (a' + η')) = p.1 := by
            have hnum : 1 - ((3 - p.1) + (p.1 - 2) * (a' + η')) = (p.1 - 2) * (1 - (a' + η')) := by ring
            rw [hnum, mul_div_cancel_right₀ _ h1a_ne]; ring
          rw [hU_rec]
          ext
          · rfl
          · dsimp only
            have hmin_eq : min ((3 / η') * (z - zlo) - U) (2 * (z - zhi) + U) =
                min ((z - zlo) / (η' / 3) - U) ((z - zhi) / (1 / 2 : ℝ) + U) := by
              congr 1
              · field_simp [hη_ne]
              · ring
            rw [hmin_eq]
            exact hgf
        refine ⟨⟨hbdry, hnot_patch⟩, hfwd, hMk0 _ _ _, hMk1 _ _ _, ?_, ?_, ?_⟩
        · dsimp only [eastInvTop]; rw [hMk2]; exact hz_lo
        · dsimp only [eastInvTop]; rw [hMk2]; exact hz_hi
        · intro hU_gt2
          dsimp only [eastInvTop]
          rw [hMk0, hMk2, max_lt_iff]
          have hx_lt1 : x < 1 := by dsimp [x, U]; nlinarith
          have hzlo_gt : -1 < zlo := by
            have : -1 < c' - η' := by linarith [neg_le_abs c']
            dsimp [zlo, U]; nlinarith
          have hzhi_lt : zhi < 1 := by
            have : c' + η' < 1 := by linarith [le_abs_self c']
            dsimp [zhi, U]; nlinarith
          exact ⟨abs_lt.mpr ⟨hx_lo, hx_lt1⟩, abs_lt.mpr ⟨lt_of_lt_of_le hzlo_gt hz_lo, lt_of_le_of_lt hz_hi hzhi_lt⟩⟩
      · intro q hq1 hq0_lo hq0_hi U hz_lo hz_hi
        have hU2 : 2 ≤ U := by
          dsimp [U]; have : 0 ≤ (1 - q 0) / (1 - (a' + η')) := div_nonneg (by linarith) (le_of_lt h1a_pos); linarith
        have hU3 : U ≤ 3 := by
          dsimp [U]; have : (1 - q 0) / (1 - (a' + η')) ≤ 1 := (div_le_one h1a_pos).mpr (by linarith); linarith
        let zlo := -(3 - U) + (U - 2) * (c' - η')
        let zhi := (3 - U) + (U - 2) * (c' + η')
        obtain ⟨_, _, _, hz_bij⟩ := hMaxMin U zlo zhi (η' / 3) (1 / 2) (5 * U - 12)
          hs1_pos hs12 (by linarith) (by linarith) (by dsimp [zlo, zhi]; ring)
        obtain ⟨hg_lo, hg_hi, hfg⟩ := hz_bij (q 2) hz_lo hz_hi
        dsimp only at hfg
        have hg_eq : min ((3 / η') * (q 2 - zlo) - U) (2 * (q 2 - zhi) + U) =
            min ((q 2 - zlo) / (η' / 3) - U) ((q 2 - zhi) / (1 / 2 : ℝ) + U) := by
          have hL1 : (3 / η') * (q 2 - zlo) - U = (q 2 - zlo) / (η' / 3) - U := by field_simp [hη_ne]
          have hL2 : 2 * (q 2 - zhi) + U = (q 2 - zhi) / (1 / 2 : ℝ) + U := by ring
          rw [hL1, hL2]
        refine ⟨⟨hU2, hU3, abs_le.mpr ?_⟩, ?_⟩
        · change -U ≤ min ((3 / η') * (q 2 - zlo) - U) (2 * (q 2 - zhi) + U) ∧
            min ((3 / η') * (q 2 - zlo) - U) (2 * (q 2 - zhi) + U) ≤ U
          rw [hg_eq]; exact ⟨hg_lo, hg_hi⟩
        · dsimp only [eastInvTop, eastFwdTop]
          have hx_rec : (3 - U) + (U - 2) * (a' + η') = q 0 := by
            dsimp [U]
            have hsub : 2 + (1 - q 0) / (1 - (a' + η')) - 2 = (1 - q 0) / (1 - (a' + η')) := by ring
            have hsub3 : 3 - (2 + (1 - q 0) / (1 - (a' + η'))) = 1 - (1 - q 0) / (1 - (a' + η')) := by ring
            rw [hsub, hsub3]
            field_simp [h1a_ne]; ring
          change BraidClosure.mkR3 ((3 - U) + (U - 2) * (a' + η')) 1
            (max (zlo + (η' / 3) * (min ((3 / η') * (q 2 - zlo) - U) (2 * (q 2 - zhi) + U) + U))
              (zhi + (1 / 2 : ℝ) * (min ((3 / η') * (q 2 - zlo) - U) (2 * (q 2 - zhi) + U) - U))) = q
          rw [hx_rec, hg_eq, hfg, ← hq1]
          exact hEtaR3 q

    
    have hSeam1 : ∀ V : ℝ, |V| ≤ 1 → eastInvSide (1, V) = fBot (1, V) := by
      intro V hV
      rcases abs_le.mp hV with ⟨hVlo, _⟩
      dsimp only [eastInvSide, fBot]
      have hz : max ((V + 1) / 2 - 1) (V - 1 + 1) = V := by
        calc max ((V + 1) / 2 - 1) (V - 1 + 1) = V - 1 + 1 := max_eq_right (by linarith)
          _ = V := by ring
      rw [hz]
      ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
    have hFBotCov : ∀ (k : ℕ) (p : ℝ × ℝ), fBot ((rot2D^[k]) p) = (rotY^[k]) (fBot p) := by
      intro k; induction k with
      | zero => intro p; rfl
      | succ k ih =>
        intro p
        rw [Function.iterate_succ', Function.iterate_succ', Function.comp_apply, Function.comp_apply, ← ih p]
        dsimp only [fBot, rot2D, rotY]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    have hSeam2_0 : ∀ U : ℝ, 1 ≤ U → U ≤ 2 →
        eastInvSide (U, U) = rotY (eastInvSide (U, -U)) := by
      intro U hU1 hU2
      dsimp only [eastInvSide, rotY]
      have hz1 : max ((U + U) / 2 - 1) (U - U + 1) = 1 := by
        calc max ((U + U) / 2 - 1) (U - U + 1) = U - U + 1 := max_eq_right (by linarith)
          _ = 1 := by ring
      have hz2 : max ((-U + U) / 2 - 1) (-U - U + 1) = -1 := by
        calc max ((-U + U) / 2 - 1) (-U - U + 1) = (-U + U) / 2 - 1 := max_eq_left (by linarith)
          _ = -1 := by ring
      rw [hz1, hz2, hMk0, hMk1, hMk2]
      ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    have hSeam2 : ∀ (m : ℕ) (U : ℝ), 1 ≤ U → U ≤ 2 →
        fSide m ((rot2D^[m]) (U, U)) = fSide ((m + 1) % 4) ((rot2D^[m]) (U, U)) := by
      intro m U hU1 hU2
      have hper2 : ∀ n : ℕ, ∀ q : ℝ × ℝ, (rot2DInv^[n % 4]) q = (rot2DInv^[n]) q := by
        intro n q
        have hdiv := Nat.div_add_mod n 4
        conv_rhs => rw [← hdiv, Function.iterate_add_apply]
        have h4k : ∀ t : ℕ, ∀ r : ℝ × ℝ, (rot2DInv^[4 * t]) r = r := by
          intro t; induction t with
          | zero => intro r; rfl
          | succ t iht =>
            intro r; rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hRot2DInv_4, iht]
        rw [h4k]
      have hperY : ∀ n : ℕ, ∀ u : R3, (rotY^[n % 4]) u = (rotY^[n]) u := by
        intro n u
        have hdiv := Nat.div_add_mod n 4
        conv_rhs => rw [← hdiv, Function.iterate_add_apply]
        have h4k : ∀ t : ℕ, ∀ w : R3, (rotY^[4 * t]) w = w := by
          intro t; induction t with
          | zero => intro w; rfl
          | succ t iht =>
            intro w; rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hRotY_4, iht]
        rw [h4k]
      have hstep_p : (rot2DInv^[m + 1]) ((rot2D^[m]) (U, U)) = (U, -U) := by
        rw [Function.iterate_succ', Function.comp_apply, hRot2DIter_li]
      dsimp only [fSide]
      rw [hRot2DIter_li, hSeam2_0 U hU1 hU2, hper2, hperY, hstep_p, Function.iterate_succ]
      rfl

    have hSeam3_0 : ∀ (a' c' V : ℝ), |V| ≤ 2 →
        eastInvSide (2, V) = eastInvTop a' c' (2, V) := by
      intro a' c' V hV
      rcases abs_le.mp hV with ⟨hVlo, hVhi⟩
      dsimp only [eastInvSide, eastInvTop]
      have hz1 : max ((V + 2) / 2 - 1) (V - 2 + 1) = V / 2 := by
        have : (V + 2) / 2 - 1 = V / 2 := by ring
        rw [this]
        exact max_eq_left (by linarith)
      have hz2 : max (-(3 - (2 : ℝ)) + ((2 : ℝ) - 2) * (c' - η') + (η' / 3) * (V + 2))
          ((3 - (2 : ℝ)) + ((2 : ℝ) - 2) * (c' + η') + (1 / 2 : ℝ) * (V - 2)) = V / 2 := by
        have hr : (3 - (2 : ℝ)) + ((2 : ℝ) - 2) * (c' + η') + (1 / 2 : ℝ) * (V - 2) = V / 2 := by ring
        have hl : -(3 - (2 : ℝ)) + ((2 : ℝ) - 2) * (c' - η') + (η' / 3) * (V + 2) =
            -1 + (η' / 3) * (V + 2) := by ring
        rw [hr, hl]
        exact max_eq_right (by nlinarith)
      rw [hz1, hz2]
      congr 1 <;> ring

    have hSeam4_0 : ∀ (a' c' U : ℝ), 2 ≤ U → U ≤ 3 →
        eastInvTop a' c' (U, U) = rotY (eastInvTop c' (-a') (U, -U)) := by
      intro a' c' U hU2 hU3
      dsimp only [eastInvTop, rotY]
      have hz1 : max (-(3 - U) + (U - 2) * (c' - η') + (η' / 3) * (U + U))
          ((3 - U) + (U - 2) * (c' + η') + (1 / 2 : ℝ) * (U - U)) =
          (3 - U) + (U - 2) * (c' + η') := by
        have hr : (3 - U) + (U - 2) * (c' + η') + (1 / 2 : ℝ) * (U - U) =
            (3 - U) + (U - 2) * (c' + η') := by ring
        rw [hr]
        exact max_eq_right (by nlinarith)
      have hz2 : max (-(3 - U) + (U - 2) * (-a' - η') + (η' / 3) * (-U + U))
          ((3 - U) + (U - 2) * (-a' + η') + (1 / 2 : ℝ) * (-U - U)) =
          -(3 - U) + (U - 2) * (-a' - η') := by
        have hl : -(3 - U) + (U - 2) * (-a' - η') + (η' / 3) * (-U + U) =
            -(3 - U) + (U - 2) * (-a' - η') := by ring
        rw [hl]
        exact max_eq_left (by nlinarith)
      rw [hz1, hz2, hMk0, hMk1, hMk2]
      ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring

    have hPuncMod4 : ∀ n : ℕ, punc (n % 4) = punc n := by
      intro n
      dsimp only [punc]
      have hdiv := Nat.div_add_mod n 4
      conv_rhs => rw [← hdiv, Function.iterate_add_apply]
      have h4k : ∀ t : ℕ, ∀ u : R3, (rotYInv^[4 * t]) u = u := by
        intro t; induction t with
        | zero => intro u; rfl
        | succ t iht => intro u; rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hRotYInv_4, iht]
      rw [h4k]

    have hSeam4 : ∀ (m : ℕ) (U : ℝ), 2 ≤ U → U ≤ 3 →
        fTop m ((rot2D^[m]) (U, U)) = fTop ((m + 1) % 4) ((rot2D^[m]) (U, U)) := by
      intro m U hU2 hU3
      have hper2 : ∀ n : ℕ, ∀ q : ℝ × ℝ, (rot2DInv^[n % 4]) q = (rot2DInv^[n]) q := by
        intro n q
        have hdiv := Nat.div_add_mod n 4
        conv_rhs => rw [← hdiv, Function.iterate_add_apply]
        have h4k : ∀ t : ℕ, ∀ r : ℝ × ℝ, (rot2DInv^[4 * t]) r = r := by
          intro t; induction t with
          | zero => intro r; rfl
          | succ t iht => intro r; rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hRot2DInv_4, iht]
        rw [h4k]
      have hperY : ∀ n : ℕ, ∀ u : R3, (rotY^[n % 4]) u = (rotY^[n]) u := by
        intro n u
        have hdiv := Nat.div_add_mod n 4
        conv_rhs => rw [← hdiv, Function.iterate_add_apply]
        have h4k : ∀ t : ℕ, ∀ w : R3, (rotY^[4 * t]) w = w := by
          intro t; induction t with
          | zero => intro w; rfl
          | succ t iht => intro w; rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hRotY_4, iht]
        rw [h4k]
      have hstep_p : (rot2DInv^[m + 1]) ((rot2D^[m]) (U, U)) = (U, -U) := by
        rw [Function.iterate_succ', Function.comp_apply, hRot2DIter_li]
      have hak_mod : ak ((m + 1) % 4) = ck m := by
        dsimp [ak]; rw [hPuncMod4, (hPuncStep m).1, hMk0]
      have hck_mod : ck ((m + 1) % 4) = -(ak m) := by
        dsimp [ck]; rw [hPuncMod4, (hPuncStep m).1, hMk2]
      dsimp only [fTop]
      rw [hRot2DIter_li, hSeam4_0 (ak m) (ck m) U hU2 hU3, hak_mod, hck_mod,
          hper2, hperY, hstep_p, Function.iterate_succ]
      rfl

    have hEqOnBot : Set.EqOn pi0Inv fBot D_bot := by
      intro p hp
      have hM : max (|p.1|) (|p.2|) ≤ 1 := max_le hp.1 hp.2
      dsimp only [pi0Inv]
      simp only [hM, ↓reduceIte]

    have hBranchMatch : ∀ (fK : ℕ → ℝ × ℝ → R3) (p : ℝ × ℝ) (k : ℕ),
        k < 4 →
        let M := max (|p.1|) (|p.2|)
        0 < M →
        ((rot2DInv^[k]) p).1 = M →
        |((rot2DInv^[k]) p).2| ≤ M →
        (∀ m : ℕ, fK m ((rot2D^[m]) (M, M)) = fK ((m + 1) % 4) ((rot2D^[m]) (M, M))) →
        (if p.1 = M then fK 0 p
         else if p.2 = M then fK 1 p
         else if -p.1 = M then fK 2 p
         else fK 3 p) = fK k p := by
      intro fK p k hk4 M hM_pos hq1 hq2 hSeamK
      have h01 : p.1 = M → p.2 = M → p = (rot2D^[0]) (M, M) := fun h1 h2 => Prod.ext h1 h2
      have h12 : -p.1 = M → p.2 = M → p = (rot2D^[1]) (M, M) := fun h1 h2 =>
        Prod.ext (by dsimp [rot2D]; linarith) h2
      have h23 : -p.1 = M → -p.2 = M → p = (rot2D^[2]) (M, M) := fun h1 h2 =>
        Prod.ext (by simp [Function.iterate_succ, rot2D]; linarith)
                 (by simp [Function.iterate_succ, rot2D]; linarith)
      have h30 : p.1 = M → -p.2 = M → p = (rot2D^[3]) (M, M) := fun h1 h2 =>
        Prod.ext (by simp [rot2D]; linarith) (by simp [rot2D]; linarith)
      interval_cases k
      · have hp1 : p.1 = M := hq1
        simp only [hp1, ↓reduceIte]
      · have hp2 : p.2 = M := hq1
        by_cases hp1 : p.1 = M
        · simp only [hp1, ↓reduceIte]
          rw [h01 hp1 hp2]; exact hSeamK 0
        · simp only [hp1, hp2, ↓reduceIte]
      · have hnp1 : -p.1 = M := hq1
        have hp1 : p.1 ≠ M := by intro h; linarith
        by_cases hp2 : p.2 = M
        · simp only [hp1, hp2, ↓reduceIte]
          rw [h12 hnp1 hp2]; exact hSeamK 1
        · simp only [hp1, hp2, hnp1, ↓reduceIte]
      · have hnp2 : -p.2 = M := hq1
        have hp2 : p.2 ≠ M := by intro h; linarith
        by_cases hp1 : p.1 = M
        · simp only [hp1, ↓reduceIte]
          rw [h30 hp1 hnp2]; exact (hSeamK 3).symm
        · by_cases hnp1 : -p.1 = M
          · simp only [hp1, hp2, hnp1, ↓reduceIte]
            rw [h23 hnp1 hnp2]; exact hSeamK 2
          · simp only [hp1, hp2, hnp1, ↓reduceIte]

    have hEqOnSide : ∀ k : ℕ, k < 4 → Set.EqOn pi0Inv (fSide k) (D_side k) := by
      intro k hk4 p hp
      rcases hp with ⟨hq1_lo, hq1_hi, hq2_abs⟩
      let q := (rot2DInv^[k]) p
      have hM_eq : max (|p.1|) (|p.2|) = q.1 := by
        rw [← hRot2DInv_max k p]
        change max (|q.1|) (|q.2|) = q.1
        rw [abs_of_pos (by linarith)]
        exact max_eq_left hq2_abs
      by_cases hM1 : max (|p.1|) (|p.2|) ≤ 1
      · dsimp only [pi0Inv]
        simp only [hM1, ↓reduceIte]
        have hq1_one : q.1 = 1 := by linarith
        have hq_pair : q = (1, q.2) := Prod.ext hq1_one rfl
        have hp_rot : p = (rot2D^[k]) (1, q.2) := by
          rw [← hq_pair]; exact (hRot2DIter_ri k p).symm
        have hq2_le1 : |q.2| ≤ 1 := by linarith
        rw [hp_rot, hFBotCov k (1, q.2), ← hSeam1 q.2 hq2_le1]
        dsimp only [fSide]
        rw [hRot2DIter_li]
      · have hM2 : max (|p.1|) (|p.2|) ≤ 2 := by linarith
        dsimp only [pi0Inv]
        simp only [hM1, hM2, ↓reduceIte]
        exact hBranchMatch fSide p k hk4 (by linarith) hM_eq.symm
          (by rw [hM_eq]; exact hq2_abs) (fun m => hSeam2 m _ (by linarith) hM2)

    have hEqOnTop : ∀ k : ℕ, k < 4 → Set.EqOn pi0Inv (fTop k) (D_top k) := by
      intro k hk4 p hp
      rcases hp with ⟨hq1_lo, hq1_hi, hq2_abs⟩
      let q := (rot2DInv^[k]) p
      have hM_eq : max (|p.1|) (|p.2|) = q.1 := by
        rw [← hRot2DInv_max k p]
        change max (|q.1|) (|q.2|) = q.1
        rw [abs_of_pos (by linarith)]
        exact max_eq_left hq2_abs
      have hnotM1 : ¬ max (|p.1|) (|p.2|) ≤ 1 := by linarith
      by_cases hM2 : max (|p.1|) (|p.2|) ≤ 2
      · have hq1_two : q.1 = 2 := by linarith
        have hp_side : p ∈ D_side k := ⟨by linarith, by linarith, hq2_abs⟩
        rw [hEqOnSide k hk4 hp_side]
        dsimp only [fSide, fTop]
        have hq_pair : (rot2DInv^[k]) p = (2, q.2) := Prod.ext hq1_two rfl
        rw [hq_pair, hSeam3_0 (ak k) (ck k) q.2 (by linarith)]
      · dsimp only [pi0Inv]
        simp only [hnotM1, hM2, ↓reduceIte]
        exact hBranchMatch fTop p k hk4 (by linarith) hM_eq.symm
          (by rw [hM_eq]; exact hq2_abs) (fun m => hSeam4 m _ (by linarith) (by linarith))

    have hSqUnion : closedSquare2 3 =
        ((((D_bot ∪ D_side 0) ∪ D_side 1) ∪ D_side 2) ∪ D_side 3) ∪
        (((D_top 0 ∪ D_top 1) ∪ D_top 2) ∪ D_top 3) := by
      ext p
      have hSubQuad : ∀ {k : ℕ} {a b : ℝ}, b ≤ 3 →
          a ≤ ((rot2DInv^[k]) p).1 → ((rot2DInv^[k]) p).1 ≤ b →
          |((rot2DInv^[k]) p).2| ≤ ((rot2DInv^[k]) p).1 → p ∈ closedSquare2 3 := by
        intro k a b hb3 hlo hhi habs
        have hmax : max (|p.1|) (|p.2|) ≤ 3 := by
          rw [← hRot2DInv_max k p]
          have hqpos : 0 ≤ ((rot2DInv^[k]) p).1 := le_trans (abs_nonneg _) habs
          rw [abs_of_nonneg hqpos]
          exact max_le (le_trans hhi hb3) (le_trans habs (le_trans hhi hb3))
        exact ⟨le_trans (le_max_left _ _) hmax, le_trans (le_max_right _ _) hmax⟩
      constructor
      · intro hp
        let M := max (|p.1|) (|p.2|)
        have hM3 : M ≤ 3 := max_le hp.1 hp.2
        have hPickK : ∃ k : ℕ, k < 4 ∧ ((rot2DInv^[k]) p).1 = M ∧ |((rot2DInv^[k]) p).2| ≤ M := by
          have hp1M : |p.1| ≤ M := le_max_left _ _
          have hp2M : |p.2| ≤ M := le_max_right _ _
          rcases max_choice (|p.1|) (|p.2|) with h1 | h2
          · rcases abs_choice p.1 with hp1 | hnp1
            · refine ⟨0, by omega, by dsimp [M]; rw [h1, hp1], by simpa using hp2M⟩
            · refine ⟨2, by omega, ?_, ?_⟩
              · simp only [M, Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rot2DInv]
                rw [h1, hnp1]
              · simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rot2DInv, abs_neg]
                exact hp2M
          · rcases abs_choice p.2 with hp2 | hnp2
            · refine ⟨1, by omega, ?_, ?_⟩
              · simp only [M, Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rot2DInv]
                rw [h2, hp2]
              · simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rot2DInv, abs_neg]
                exact hp1M
            · refine ⟨3, by omega, ?_, ?_⟩
              · simp only [M, Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rot2DInv]
                rw [h2, hnp2]
              · simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rot2DInv, neg_neg]
                exact hp1M
        obtain ⟨k, hk4, hk1, hk2⟩ := hPickK
        by_cases h1 : M ≤ 1
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1⟩))))
        · by_cases h2 : M ≤ 2
          · have hmem : p ∈ D_side k := ⟨by linarith, by linarith, by linarith⟩
            interval_cases k
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hmem))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr hmem)))
            · exact Or.inl (Or.inl (Or.inr hmem))
            · exact Or.inl (Or.inr hmem)
          · have hmem : p ∈ D_top k := ⟨by linarith, by linarith, by linarith⟩
            interval_cases k
            · exact Or.inr (Or.inl (Or.inl (Or.inl hmem)))
            · exact Or.inr (Or.inl (Or.inl (Or.inr hmem)))
            · exact Or.inr (Or.inl (Or.inr hmem))
            · exact Or.inr (Or.inr hmem)
      · rintro (((((hb | hs0) | hs1) | hs2) | hs3) | (((ht0 | ht1) | ht2) | ht3))
        · exact ⟨le_trans hb.1 (by norm_num), le_trans hb.2 (by norm_num)⟩
        · exact hSubQuad (by norm_num) hs0.1 hs0.2.1 hs0.2.2
        · exact hSubQuad (by norm_num) hs1.1 hs1.2.1 hs1.2.2
        · exact hSubQuad (by norm_num) hs2.1 hs2.2.1 hs2.2.2
        · exact hSubQuad (by norm_num) hs3.1 hs3.2.1 hs3.2.2
        · exact hSubQuad (by norm_num) ht0.1 ht0.2.1 ht0.2.2
        · exact hSubQuad (by norm_num) ht1.1 ht1.2.1 ht1.2.2
        · exact hSubQuad (by norm_num) ht2.1 ht2.2.1 ht2.2.2
        · exact hSubQuad (by norm_num) ht3.1 ht3.2.1 ht3.2.2

    have hContInv : ContinuousOn pi0Inv (closedSquare2 3) := by
      have hcB : ContinuousOn pi0Inv D_bot := hContFBot.continuousOn.congr hEqOnBot
      have hcS0 : ContinuousOn pi0Inv (D_side 0) := (hContFSide 0).continuousOn.congr (hEqOnSide 0 (by omega))
      have hcS1 : ContinuousOn pi0Inv (D_side 1) := (hContFSide 1).continuousOn.congr (hEqOnSide 1 (by omega))
      have hcS2 : ContinuousOn pi0Inv (D_side 2) := (hContFSide 2).continuousOn.congr (hEqOnSide 2 (by omega))
      have hcS3 : ContinuousOn pi0Inv (D_side 3) := (hContFSide 3).continuousOn.congr (hEqOnSide 3 (by omega))
      have hcT0 : ContinuousOn pi0Inv (D_top 0) := (hContFTop 0).continuousOn.congr (hEqOnTop 0 (by omega))
      have hcT1 : ContinuousOn pi0Inv (D_top 1) := (hContFTop 1).continuousOn.congr (hEqOnTop 1 (by omega))
      have hcT2 : ContinuousOn pi0Inv (D_top 2) := (hContFTop 2).continuousOn.congr (hEqOnTop 2 (by omega))
      have hcT3 : ContinuousOn pi0Inv (D_top 3) := (hContFTop 3).continuousOn.congr (hEqOnTop 3 (by omega))
      rw [hSqUnion]
      have h1 := hcB.union_of_isClosed hcS0 hClosedBot (hClosedSide 0)
      have hc1 := hClosedBot.union (hClosedSide 0)
      have h2 := h1.union_of_isClosed hcS1 hc1 (hClosedSide 1)
      have hc2 := hc1.union (hClosedSide 1)
      have h3 := h2.union_of_isClosed hcS2 hc2 (hClosedSide 2)
      have hc3 := hc2.union (hClosedSide 2)
      have h4 := h3.union_of_isClosed hcS3 hc3 (hClosedSide 3)
      have hc4 := hc3.union (hClosedSide 3)
      have ht1 := hcT0.union_of_isClosed hcT1 (hClosedTop 0) (hClosedTop 1)
      have hct1 := (hClosedTop 0).union (hClosedTop 1)
      have ht2 := ht1.union_of_isClosed hcT2 hct1 (hClosedTop 2)
      have hct2 := hct1.union (hClosedTop 2)
      have ht3 := ht2.union_of_isClosed hcT3 hct2 (hClosedTop 3)
      have hct3 := hct2.union (hClosedTop 3)
      exact h4.union_of_isClosed ht3 hc4 hct3

    have hMapsInv : Set.MapsTo pi0Inv (closedSquare2 3) (stdDomOf a c η') := by
      intro p hp
      rw [hSqUnion] at hp
      have hmS : ∀ k : ℕ, k < 4 → p ∈ D_side k → pi0Inv p ∈ stdDomOf a c η' := by
        intro k hk4 hpk
        rw [hEqOnSide k hk4 hpk]
        dsimp only [fSide]
        rw [hRotYIter_stdDom k]
        exact (hSideSector.1 ((rot2DInv^[k]) p) hpk (ak k) (ck k) (hPuncMargins k).1).1
      have hmT : ∀ k : ℕ, k < 4 → p ∈ D_top k → pi0Inv p ∈ stdDomOf a c η' := by
        intro k hk4 hpk
        rw [hEqOnTop k hk4 hpk]
        dsimp only [fTop]
        rw [hRotYIter_stdDom k]
        exact ((hTopSector (ak k) (ck k) (hPuncMargins k).1 (hPuncMargins k).2).1
          ((rot2DInv^[k]) p) hpk).1
      rcases hp with (((((hb | hs0) | hs1) | hs2) | hs3) | (((ht0 | ht1) | ht2) | ht3))
      · rw [hEqOnBot hb]
        refine ⟨?_, ?_⟩
        · rw [hCubeBdryIff]; dsimp only [fBot, cubeNorm3]
          rw [hMk0, hMk1, hMk2, show |(-1 : ℝ)| = 1 by norm_num]
          exact le_antisymm (max_le (max_le hb.1 le_rfl) hb.2)
            (le_trans (le_max_right _ _) (le_max_left _ _))
        · intro hpatch; have := hpatch.2.1; dsimp [fBot] at this; rw [hMk1] at this; norm_num at this
      · exact hmS 0 (by omega) hs0
      · exact hmS 1 (by omega) hs1
      · exact hmS 2 (by omega) hs2
      · exact hmS 3 (by omega) hs3
      · exact hmT 0 (by omega) ht0
      · exact hmT 1 (by omega) ht1
      · exact hmT 2 (by omega) ht2
      · exact hmT 3 (by omega) ht3

    
    let topRatio (k : ℕ) (q : R3) : ℝ :=
      (((rotYInv^[k]) q) 0 - (ak k + η')) / (1 - (ak k + η'))
    have hDenomPos : ∀ k : ℕ, 0 < 1 - (ak k + η') := fun k => by
      linarith [le_abs_self (ak k), (hPuncMargins k).1]
    have hTopZBoundsIff : ∀ (k : ℕ) (q : R3) (U : ℝ),
        let qk := (rotYInv^[k]) q
        (topRatio (k + 1) q ≤ 3 - U ↔ qk 2 ≤ (3 - U) + (U - 2) * (ck k + η')) ∧
        (topRatio (k + 3) q ≤ 3 - U ↔ -(3 - U) + (U - 2) * (ck k - η') ≤ qk 2) := by
      intro k q U qk
      have hstep1 := (hPuncStep k).1
      have hak1 : ak (k + 1) = ck k := by dsimp [ak]; rw [hstep1, hMk0]
      have hck1 : ck (k + 1) = -(ak k) := by dsimp [ck]; rw [hstep1, hMk2]
      have hstep2 := (hPuncStep (k + 1)).1
      have hck2 : ck (k + 2) = -(ck k) := by dsimp [ck]; rw [hstep2, hMk2, hak1]
      have hstep3 := (hPuncStep (k + 2)).1
      have hak3 : ak (k + 3) = -(ck k) := by dsimp [ak]; rw [hstep3, hMk0, hck2]
      have hqk1_0 : ((rotYInv^[k + 1]) q) 0 = qk 2 := by
        rw [Function.iterate_succ', Function.comp_apply]; dsimp [rotYInv]; rw [hMk0]
      have hqk3_0 : ((rotYInv^[k + 3]) q) 0 = -(qk 2) := by
        have h3 : (rotYInv^[k + 3]) q = rotYInv (rotYInv (rotYInv qk)) := by
          rw [Nat.add_comm k 3, Function.iterate_add_apply]; rfl
        rw [h3]; dsimp [rotYInv]; rw [hMk0, hMk2, hMk0]
      constructor
      · dsimp only [topRatio]
        rw [hqk1_0, hak1, div_le_iff₀ (by rw [← hak1]; exact hDenomPos (k + 1))]
        constructor <;> intro h <;> linarith
      · dsimp only [topRatio]
        rw [hqk3_0, hak3, div_le_iff₀ (by rw [← hak3]; exact hDenomPos (k + 3))]
        constructor <;> intro h <;> linarith
    have hTopRatioMod4 : ∀ (n : ℕ) (q : R3), topRatio (n % 4) q = topRatio n q := by
      intro n q
      dsimp only [topRatio, ak]
      rw [hPuncMod4]
      have hdiv := Nat.div_add_mod n 4
      have hqmod : (rotYInv^[n]) q = (rotYInv^[n % 4]) q := by
        conv_lhs => rw [← hdiv, Function.iterate_add_apply]
        have h4k : ∀ t : ℕ, ∀ u : R3, (rotYInv^[4 * t]) u = u := by
          intro t; induction t with
          | zero => intro u; rfl
          | succ t iht => intro u; rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hRotYInv_4, iht]
        rw [h4k]
      rw [hqmod]

    have hSurjInv : ∀ q ∈ stdDomOf a c η', ∃ p ∈ closedSquare2 3, pi0Inv p = q := by
      intro q hq
      have hq_norm : cubeNorm3 q = 1 := (hCubeBdryIff 1 q).mp hq.1
      have hq0_le : |q 0| ≤ 1 := by
        dsimp [cubeNorm3] at hq_norm; linarith [le_max_left (|q 0|) (|q 1|), le_max_left (max (|q 0|) (|q 1|)) (|q 2|)]
      have hq1_le : |q 1| ≤ 1 := by
        dsimp [cubeNorm3] at hq_norm; linarith [le_max_right (|q 0|) (|q 1|), le_max_left (max (|q 0|) (|q 1|)) (|q 2|)]
      have hq2_le : |q 2| ≤ 1 := by
        dsimp [cubeNorm3] at hq_norm; linarith [le_max_right (max (|q 0|) (|q 1|)) (|q 2|)]
      by_cases hmxz : max (|q 0|) (|q 2|) = 1
      · 
        have hPickSide : ∃ k : ℕ, k < 4 ∧ ((rotYInv^[k]) q) 0 = 1 := by
          rcases max_choice (|q 0|) (|q 2|) with h0 | h2
          · rcases abs_choice (q 0) with hp | hn
            · exact ⟨0, by omega, by dsimp; linarith⟩
            · refine ⟨2, by omega, ?_⟩
              simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rotYInv, hMk0, hMk2]
              linarith
          · rcases abs_choice (q 2) with hp | hn
            · refine ⟨1, by omega, ?_⟩
              simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rotYInv, hMk0]
              linarith
            · refine ⟨3, by omega, ?_⟩
              simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rotYInv, hMk0, hMk2]
              linarith
        obtain ⟨k, hk4, hqk0⟩ := hPickSide
        let qk := (rotYInv^[k]) q
        have hqk_norm : cubeNorm3 qk = 1 := by
          have : q = (rotY^[k]) qk := (hRotYIter_ri k q).symm
          rw [this] at hq_norm
          have hiter_norm : ∀ m : ℕ, ∀ u : R3, cubeNorm3 ((rotY^[m]) u) = cubeNorm3 u := by
            intro m; induction m with
            | zero => intro u; rfl
            | succ m ihm => intro u; rw [Function.iterate_succ', Function.comp_apply, hRotY_norm, ihm]
          rwa [hiter_norm k qk] at hq_norm
        have hqk1 : |qk 1| ≤ 1 := by
          dsimp [cubeNorm3] at hqk_norm
          linarith [le_max_right (|qk 0|) (|qk 1|), le_max_left (max (|qk 0|) (|qk 1|)) (|qk 2|)]
        have hqk2 : |qk 2| ≤ 1 := by
          dsimp [cubeNorm3] at hqk_norm
          linarith [le_max_right (max (|qk 0|) (|qk 1|)) (|qk 2|)]
        obtain ⟨hp0_in, hp0_inv⟩ := hSideSector.2 qk hqk0 hqk1 hqk2
        let p := (rot2D^[k]) (eastFwdSide qk)
        have hp_side : p ∈ D_side k := by
          change 1 ≤ ((rot2DInv^[k]) p).1 ∧ ((rot2DInv^[k]) p).1 ≤ 2 ∧
            |((rot2DInv^[k]) p).2| ≤ ((rot2DInv^[k]) p).1
          rw [hRot2DIter_li]; exact hp0_in
        have hp_sq : p ∈ closedSquare2 3 := by
          rw [hSqUnion]
          interval_cases k
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hp_side))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr hp_side)))
          · exact Or.inl (Or.inl (Or.inr hp_side))
          · exact Or.inl (Or.inr hp_side)
        refine ⟨p, hp_sq, ?_⟩
        rw [hEqOnSide k hk4 hp_side]
        dsimp only [fSide, p]
        rw [hRot2DIter_li, hp0_inv]
        exact hRotYIter_ri k q
      · have hq1_abs1 : |q 1| = 1 := by
          dsimp [cubeNorm3] at hq_norm
          rcases max_choice (max (|q 0|) (|q 1|)) (|q 2|) with h01 | h2
          · rw [h01] at hq_norm
            rcases max_choice (|q 0|) (|q 1|) with h0 | h1
            · exfalso; apply hmxz; rw [h0] at hq_norm; exact le_antisymm (max_le (le_of_eq hq_norm) hq2_le) (hq_norm ▸ le_max_left _ _)
            · rwa [← h1]
          · exfalso; apply hmxz; rw [h2] at hq_norm; exact le_antisymm (max_le hq0_le (le_of_eq hq_norm)) (hq_norm ▸ le_max_right _ _)
        rcases eq_or_eq_neg_of_abs_eq hq1_abs1 with hq1_pos | hq1_neg
        · 
          have hnot_open : ¬ (|q 0 - a| < η' ∧ |q 2 - c| < η') := by
            intro hboth
            apply hq.2
            refine ⟨hq.1, by linarith, ?_⟩
            intro j hj1
            fin_cases j
            · simp only [BraidClosure.mkR3, ↓reduceIte]; exact hboth.1
            · exact absurd rfl hj1
            · simp only [BraidClosure.mkR3, Nat.reduceEqDiff, ↓reduceIte]; exact hboth.2
          let tMax := max (max (topRatio 0 q) (topRatio 1 q)) (max (topRatio 2 q) (topRatio 3 q))
          have htMax_nonneg : 0 ≤ tMax := by
            by_contra hlt
            rw [not_le] at hlt
            have ht0 : topRatio 0 q < 0 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlt
            have ht1 : topRatio 1 q < 0 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlt
            have ht2 : topRatio 2 q < 0 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlt
            have ht3 : topRatio 3 q < 0 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hlt
            have hn0 : q 0 - (a + η') < 0 := by
              have h := (div_lt_iff₀ (hDenomPos 0)).mp ht0
              dsimp [ak, punc] at h; rw [hMk0] at h; linarith
            have hn1 : q 2 - (c + η') < 0 := by
              have h := (div_lt_iff₀ (hDenomPos 1)).mp ht1
              have hak1 : ak 1 = c := by dsimp [ak]; rw [(hPuncStep 0).1, hMk0]; dsimp [ck, punc]; rw [hMk2]
              have hq1_0 : ((rotYInv^[1]) q) 0 = q 2 := by dsimp [rotYInv]; rw [hMk0]
              rw [hq1_0, hak1] at h; linarith
            have hn2 : -q 0 - (-a + η') < 0 := by
              have h := (div_lt_iff₀ (hDenomPos 2)).mp ht2
              have hak2 : ak 2 = -a := by
                dsimp [ak]; rw [(hPuncStep 1).1, hMk0]; dsimp [ck]; rw [(hPuncStep 0).1, hMk2]; dsimp [ak, punc]; rw [hMk0]
              have hq2_0 : ((rotYInv^[2]) q) 0 = -q 0 := by
                simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rotYInv, hMk0, hMk2]
              rw [hq2_0, hak2] at h; linarith
            have hn3 : -q 2 - (-c + η') < 0 := by
              have h := (div_lt_iff₀ (hDenomPos 3)).mp ht3
              have hak3 : ak 3 = -c := by
                dsimp [ak]; rw [(hPuncStep 2).1, hMk0]; dsimp [ck]; rw [(hPuncStep 1).1, hMk2]
                dsimp [ak]; rw [(hPuncStep 0).1, hMk0]; dsimp [ck, punc]; rw [hMk2]
              have hq3_0 : ((rotYInv^[3]) q) 0 = -q 2 := by
                simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rotYInv, hMk0, hMk2, neg_neg]
              rw [hq3_0, hak3] at h; linarith
            exact hnot_open ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          have hPickTop : ∃ k : ℕ, k < 4 ∧ topRatio k q = tMax := by
            rcases max_choice (max (topRatio 0 q) (topRatio 1 q)) (max (topRatio 2 q) (topRatio 3 q)) with h01 | h23
            · rcases max_choice (topRatio 0 q) (topRatio 1 q) with h0 | h1
              · exact ⟨0, by omega, by dsimp [tMax]; rw [h01, h0]⟩
              · exact ⟨1, by omega, by dsimp [tMax]; rw [h01, h1]⟩
            · rcases max_choice (topRatio 2 q) (topRatio 3 q) with h2 | h3
              · exact ⟨2, by omega, by dsimp [tMax]; rw [h23, h2]⟩
              · exact ⟨3, by omega, by dsimp [tMax]; rw [h23, h3]⟩
          obtain ⟨k, hk4, htk_max⟩ := hPickTop
          have hle_tMax : ∀ j : ℕ, topRatio j q ≤ tMax := by
            intro j
            rw [← hTopRatioMod4 j q]
            have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
            generalize hj_eq : j % 4 = r at hj4
            interval_cases r
            · exact le_trans (le_max_left _ _) (le_max_left _ _)
            · exact le_trans (le_max_right _ _) (le_max_left _ _)
            · exact le_trans (le_max_left _ _) (le_max_right _ _)
            · exact le_trans (le_max_right _ _) (le_max_right _ _)
          let qk := (rotYInv^[k]) q
          have hqk1 : qk 1 = 1 := by
            have : q = (rotY^[k]) qk := (hRotYIter_ri k q).symm
            rw [this, (hRotYIter_xz k qk).2] at hq1_pos; exact hq1_pos
          have hqk0_le1 : qk 0 ≤ 1 := by
            have : q = (rotY^[k]) qk := (hRotYIter_ri k q).symm
            have hxz : max (|qk 0|) (|qk 2|) ≤ 1 := by
              rw [← (hRotYIter_xz k qk).1, ← this]; exact max_le hq0_le hq2_le
            exact le_trans (le_abs_self _) (le_trans (le_max_left _ _) hxz)
          have hqk0_ge : ak k + η' ≤ qk 0 := by
            have h0 : 0 ≤ topRatio k q := htk_max ▸ htMax_nonneg
            have hnum : 0 ≤ qk 0 - (ak k + η') := (div_nonneg_iff.mp h0).resolve_right
              (fun h => absurd h.2 (not_le_of_gt (hDenomPos k))) |>.1
            linarith
          let U := 2 + (1 - qk 0) / (1 - (ak k + η'))
          have h3U : 3 - U = topRatio k q := by
            dsimp only [U, topRatio]
            have hden_ne : 1 - (ak k + η') ≠ 0 := ne_of_gt (hDenomPos k)
            field_simp [hden_ne]; ring
          have hz_hi : qk 2 ≤ (3 - U) + (U - 2) * (ck k + η') :=
            (hTopZBoundsIff k q U).1.mp (by rw [h3U, htk_max]; exact hle_tMax (k + 1))
          have hz_lo : -(3 - U) + (U - 2) * (ck k - η') ≤ qk 2 :=
            (hTopZBoundsIff k q U).2.mp (by rw [h3U, htk_max]; exact hle_tMax (k + 3))
          obtain ⟨hp0_in, hp0_inv⟩ :=
            (hTopSector (ak k) (ck k) (hPuncMargins k).1 (hPuncMargins k).2).2
              qk hqk1 hqk0_ge hqk0_le1 hz_lo hz_hi
          let p := (rot2D^[k]) (eastFwdTop (ak k) (ck k) qk)
          have hp_top : p ∈ D_top k := by
            change 2 ≤ ((rot2DInv^[k]) p).1 ∧ ((rot2DInv^[k]) p).1 ≤ 3 ∧
              |((rot2DInv^[k]) p).2| ≤ ((rot2DInv^[k]) p).1
            rw [hRot2DIter_li]; exact hp0_in
          have hp_sq : p ∈ closedSquare2 3 := by
            rw [hSqUnion]
            interval_cases k
            · exact Or.inr (Or.inl (Or.inl (Or.inl hp_top)))
            · exact Or.inr (Or.inl (Or.inl (Or.inr hp_top)))
            · exact Or.inr (Or.inl (Or.inr hp_top))
            · exact Or.inr (Or.inr hp_top)
          refine ⟨p, hp_sq, ?_⟩
          rw [hEqOnTop k hk4 hp_top]
          dsimp only [fTop, p]
          rw [hRot2DIter_li, hp0_inv]
          exact hRotYIter_ri k q
        · 
          refine ⟨(q 0, q 2), ⟨le_trans hq0_le (by norm_num), le_trans hq2_le (by norm_num)⟩, ?_⟩
          rw [hEqOnBot ⟨hq0_le, hq2_le⟩]
          dsimp only [fBot]
          rw [← hq1_neg]
          exact hEtaR3 q

    have hBandTags : ∀ p ∈ closedSquare2 3,
        let M := max (|p.1|) (|p.2|)
        let q := pi0Inv p
        (M < 1 → q 1 = -1 ∧ max (|q 0|) (|q 2|) < 1) ∧
        (1 ≤ M → M ≤ 2 → max (|q 0|) (|q 2|) = 1 ∧ q 1 = 2 * M - 3) ∧
        (2 < M → q 1 = 1 ∧ max (|q 0|) (|q 2|) < 1 ∧
          ∃ k : ℕ, k < 4 ∧ p ∈ D_top k ∧
            topRatio k q = 3 - M ∧
            ∀ j : ℕ, topRatio j q ≤ 3 - M) := by
      intro p hp M q
      have hPickK : ∃ k : ℕ, k < 4 ∧ ((rot2DInv^[k]) p).1 = M ∧ |((rot2DInv^[k]) p).2| ≤ M := by
        have hp1M : |p.1| ≤ M := le_max_left _ _
        have hp2M : |p.2| ≤ M := le_max_right _ _
        rcases max_choice (|p.1|) (|p.2|) with h1 | h2
        · rcases abs_choice p.1 with hp1 | hnp1
          · exact ⟨0, by omega, by dsimp [M]; rw [h1, hp1], hp2M⟩
          · refine ⟨2, by omega, ?_, ?_⟩
            · simp only [M, Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rot2DInv]
              rw [h1, hnp1]
            · simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rot2DInv, abs_neg]
              exact hp2M
        · rcases abs_choice p.2 with hp2 | hnp2
          · refine ⟨1, by omega, ?_, ?_⟩
            · simp only [M, Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rot2DInv]
              rw [h2, hp2]
            · simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rot2DInv, abs_neg]
              exact hp1M
          · refine ⟨3, by omega, ?_, ?_⟩
            · simp only [M, Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rot2DInv]
              rw [h2, hnp2]
            · simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rot2DInv, neg_neg]
              exact hp1M
      refine ⟨?_, ?_, ?_⟩
      · intro hM_lt1
        have hp_bot : p ∈ D_bot :=
          ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hM_lt1),
           le_of_lt (lt_of_le_of_lt (le_max_right _ _) hM_lt1)⟩
        have hq_eq : q = fBot p := hEqOnBot hp_bot
        rw [hq_eq]
        dsimp only [fBot]
        rw [hMk0, hMk1, hMk2]
        exact ⟨rfl, hM_lt1⟩
      · intro hM1 hM2
        obtain ⟨k, hk4, hk1, hk2⟩ := hPickK
        have hp_side : p ∈ D_side k := ⟨by linarith, by linarith, by linarith⟩
        have hq_eq : q = fSide k p := hEqOnSide k hk4 hp_side
        have hp0_side : (rot2DInv^[k]) p ∈ D_side 0 := by
          dsimp [D_side]; exact ⟨by linarith, by linarith, by linarith⟩
        obtain ⟨_, _, he0, he1, he2⟩ :=
          hSideSector.1 ((rot2DInv^[k]) p) hp0_side (ak k) (ck k) (hPuncMargins k).1
        rw [hq_eq]
        dsimp only [fSide]
        rw [(hRotYIter_xz k _).1, (hRotYIter_xz k _).2, he0, he1, hk1, abs_one]
        exact ⟨max_eq_left he2, rfl⟩
      · intro hM_gt2
        have hM3 : M ≤ 3 := max_le hp.1 hp.2
        obtain ⟨k, hk4, hk1, hk2⟩ := hPickK
        have hp_top : p ∈ D_top k := ⟨by linarith, by linarith, by linarith⟩
        have hq_eq : q = fTop k p := hEqOnTop k hk4 hp_top
        have hp0_top : (rot2DInv^[k]) p ∈ D_top 0 := by
          dsimp [D_top]; exact ⟨by linarith, by linarith, by linarith⟩
        obtain ⟨_, _, he0, he1, he_zlo, he_zhi, he_lt1⟩ :=
          (hTopSector (ak k) (ck k) (hPuncMargins k).1 (hPuncMargins k).2).1
            ((rot2DInv^[k]) p) hp0_top
        have hqk_eq : (rotYInv^[k]) q = eastInvTop (ak k) (ck k) ((rot2DInv^[k]) p) := by
          rw [hq_eq]; dsimp only [fTop]; exact hRotYIter_li k _
        have hq1_one : q 1 = 1 := by
          rw [hq_eq]; dsimp only [fTop]; rw [(hRotYIter_xz k _).2, he1]
        have hq_xz_lt1 : max (|q 0|) (|q 2|) < 1 := by
          rw [hq_eq]; dsimp only [fTop]; rw [(hRotYIter_xz k _).1]
          exact he_lt1 (by linarith)
        have htk : topRatio k q = 3 - M := by
          dsimp only [topRatio]
          rw [hqk_eq, he0, hk1]
          have hden_ne : 1 - (ak k + η') ≠ 0 := ne_of_gt (hDenomPos k)
          field_simp [hden_ne]; ring
        have htk1 : topRatio (k + 1) q ≤ 3 - M :=
          (hTopZBoundsIff k q M).1.mpr (by rw [hqk_eq, ← hk1]; exact he_zhi)
        have htk3 : topRatio (k + 3) q ≤ 3 - M :=
          (hTopZBoundsIff k q M).2.mpr (by rw [hqk_eq, ← hk1]; exact he_zlo)
        have htk2 : topRatio (k + 2) q ≤ 3 - M := by
          have hak2 : ak (k + 2) = -(ak k) := by
            have hs1 := (hPuncStep k).1
            have hs2 := (hPuncStep (k + 1)).1
            have hck1 : ck (k + 1) = -(ak k) := by dsimp [ck]; rw [hs1, hMk2]
            dsimp [ak]; rw [hs2, hMk0, hck1]
          have hqk2_0 : ((rotYInv^[k + 2]) q) 0 = -(((rotYInv^[k]) q) 0) := by
            rw [Nat.add_comm _ 2, Function.iterate_add_apply]
            simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rotYInv, hMk0, hMk2]
          dsimp only [topRatio]
          rw [hqk2_0, hak2, hqk_eq, he0, hk1]
          have hden2 : 0 < 1 - (-ak k + η') := by rw [← hak2]; exact hDenomPos (k + 2)
          have hnum_neg : -((3 - M) + (M - 2) * (ak k + η')) - (-ak k + η') ≤ 0 := by
            have : ak k + η' < 1 := by linarith [le_abs_self (ak k), (hPuncMargins k).1]
            nlinarith
          exact le_trans (div_nonpos_of_nonpos_of_nonneg hnum_neg (le_of_lt hden2)) (by linarith)
        refine ⟨hq1_one, hq_xz_lt1, k, hk4, hp_top, htk, ?_⟩
        intro j
        rw [← hTopRatioMod4 j q]
        let r := (j % 4 + 4 - k) % 4
        have hr4 : r < 4 := Nat.mod_lt _ (by omega)
        have hj_kr : j % 4 = (k + r) % 4 := by omega
        rw [hj_kr, hTopRatioMod4 (k + r) q]
        interval_cases r
        · rw [Nat.add_zero, htk]
        · exact htk1
        · exact htk2
        · exact htk3

    have hInjInv : Set.InjOn pi0Inv (closedSquare2 3) := by
      intro p₁ hp₁ p₂ hp₂ hEq
      let M₁ := max (|p₁.1|) (|p₁.2|)
      let M₂ := max (|p₂.1|) (|p₂.2|)
      obtain ⟨hB1_1, hB2_1, hB3_1⟩ := hBandTags p₁ hp₁
      obtain ⟨hB1_2, hB2_2, hB3_2⟩ := hBandTags p₂ hp₂
      by_cases h1_lt1 : M₁ < 1
      · obtain ⟨hq1_m1, hq_lt1⟩ := hB1_1 h1_lt1
        by_cases h2_lt1 : M₂ < 1
        · have hb1 : p₁ ∈ D_bot :=
            ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) h1_lt1),
             le_of_lt (lt_of_le_of_lt (le_max_right _ _) h1_lt1)⟩
          have hb2 : p₂ ∈ D_bot :=
            ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) h2_lt1),
             le_of_lt (lt_of_le_of_lt (le_max_right _ _) h2_lt1)⟩
          rw [hEqOnBot hb1, hEqOnBot hb2] at hEq
          have h0 := congrArg (fun u : R3 => u 0) hEq
          have h2 := congrArg (fun u : R3 => u 2) hEq
          dsimp [fBot] at h0 h2; rw [hMk0, hMk0] at h0; rw [hMk2, hMk2] at h2
          exact Prod.ext h0 h2
        · exfalso
          by_cases h2_le2 : M₂ ≤ 2
          · obtain ⟨hq_eq1, _⟩ := hB2_2 (not_lt.mp h2_lt1) h2_le2
            rw [← hEq] at hq_eq1; linarith
          · obtain ⟨hq1_p1, _, _⟩ := hB3_2 (not_le.mp h2_le2)
            rw [← hEq] at hq1_p1; linarith
      · by_cases h1_le2 : M₁ ≤ 2
        · obtain ⟨hq_eq1, hq1_M1⟩ := hB2_1 (not_lt.mp h1_lt1) h1_le2
          have h2_ge1 : 1 ≤ M₂ := by
            by_contra hlt; obtain ⟨_, hlt1⟩ := hB1_2 (not_le.mp hlt)
            rw [← hEq] at hlt1; linarith
          have h2_le2 : M₂ ≤ 2 := by
            by_contra hgt; obtain ⟨_, hlt1, _⟩ := hB3_2 (not_le.mp hgt)
            rw [← hEq] at hlt1; linarith
          obtain ⟨_, hq1_M2⟩ := hB2_2 h2_ge1 h2_le2
          have hM_eq : M₁ = M₂ := by rw [hEq] at hq1_M1; linarith
          have hPickS : ∀ p : ℝ × ℝ, 1 ≤ max (|p.1|) (|p.2|) → max (|p.1|) (|p.2|) ≤ 2 →
              ∃ k : ℕ, k < 4 ∧ p ∈ D_side k ∧ ((rot2DInv^[k]) p).1 = max (|p.1|) (|p.2|) := by
            intro p ha1 ha2
            have hp1M : |p.1| ≤ max (|p.1|) (|p.2|) := le_max_left _ _
            have hp2M : |p.2| ≤ max (|p.1|) (|p.2|) := le_max_right _ _
            rcases max_choice (|p.1|) (|p.2|) with h1 | h2
            · rcases abs_choice p.1 with hp1 | hnp1
              · refine ⟨0, by omega, ?_, by dsimp; rw [h1, hp1]⟩
                dsimp [D_side]; exact ⟨by linarith, by linarith, by linarith⟩
              · refine ⟨2, by omega, ?_, ?_⟩
                · simp only [D_side, Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rot2DInv]
                  exact ⟨by linarith, by linarith, by rw [abs_neg]; linarith⟩
                · simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rot2DInv]
                  rw [h1, hnp1]
            · rcases abs_choice p.2 with hp2 | hnp2
              · refine ⟨1, by omega, ?_, ?_⟩
                · simp only [D_side, Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rot2DInv]
                  exact ⟨by linarith, by linarith, by rw [abs_neg]; linarith⟩
                · simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rot2DInv]
                  rw [h2, hp2]
              · refine ⟨3, by omega, ?_, ?_⟩
                · simp only [D_side, Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rot2DInv, neg_neg]
                  exact ⟨by linarith, by linarith, by linarith⟩
                · simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rot2DInv]
                  rw [h2, hnp2]
          obtain ⟨k₁, hk₁4, hp₁_s, hU₁⟩ := hPickS p₁ (not_lt.mp h1_lt1) h1_le2
          obtain ⟨k₂, hk₂4, hp₂_s, hU₂⟩ := hPickS p₂ h2_ge1 h2_le2
          rw [hEqOnSide k₁ hk₁4 hp₁_s, hEqOnSide k₂ hk₂4 hp₂_s] at hEq
          have hr4 : (k₂ + 4 - k₁) % 4 < 4 := Nat.mod_lt _ (by omega)
          generalize hr_eq : (k₂ + 4 - k₁) % 4 = r at hr4
          let q₁_2d := (rot2DInv^[k₁]) p₁
          let q₂_2d := (rot2DInv^[k₂]) p₂
          have hq₁_s0 : q₁_2d ∈ D_side 0 := by dsimp [D_side, q₁_2d]; exact hp₁_s
          have hq₂_s0 : q₂_2d ∈ D_side 0 := by dsimp [D_side, q₂_2d]; exact hp₂_s
          have hRotDiff : (rotYInv^[k₁]) ((rotY^[k₂]) (eastInvSide q₂_2d)) =
              (rotY^[r]) (eastInvSide q₂_2d) := by
            have hk2_eq : k₂ + 4 = k₁ + r + 4 * ((k₂ + 4 - k₁) / 4) := by omega
            have hadd4 : (rotY^[k₂ + 4]) (eastInvSide q₂_2d) = (rotY^[k₂]) (eastInvSide q₂_2d) := by
              rw [Function.iterate_add_apply, hRotY_4]
            rw [← hadd4, hk2_eq]
            have h4t : ∀ t : ℕ, ∀ u : R3, (rotY^[4 * t]) u = u := by
              intro t; induction t with
              | zero => intro u; rfl
              | succ t iht => intro u; rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hRotY_4, iht]
            rw [add_comm (k₁ + r), Function.iterate_add_apply, h4t,
                Function.iterate_add_apply, hRotYIter_li]
          have hEastEq : eastInvSide q₁_2d = (rotY^[r]) (eastInvSide q₂_2d) := by
            have h := congrArg (rotYInv^[k₁]) hEq
            dsimp only [fSide] at h
            rwa [hRotYIter_li, hRotDiff] at h
          have hU_eq : q₁_2d.1 = q₂_2d.1 := by rw [hU₁, hU₂]; exact hM_eq
          have hU_ge1 : 1 ≤ q₁_2d.1 := hq₁_s0.1
          have hU_le2 : q₁_2d.1 ≤ 2 := hq₁_s0.2.1
          interval_cases r
          · 
            have hk_eq : k₁ = k₂ := by omega
            subst hk_eq
            dsimp only [Function.iterate_zero, id_eq] at hEastEq
            have hq_eq2d : q₁_2d = q₂_2d := by
              have h := congrArg eastFwdSide hEastEq
              rwa [(hSideSector.1 q₁_2d hq₁_s0 a c ha).2.1,
                   (hSideSector.1 q₂_2d hq₂_s0 a c ha).2.1] at h
            calc p₁ = (rot2D^[k₁]) q₁_2d := (hRot2DIter_ri k₁ p₁).symm
              _ = (rot2D^[k₁]) q₂_2d := by rw [hq_eq2d]
              _ = p₂ := hRot2DIter_ri k₁ p₂
          · 
            have hx0 := congrArg (fun u : R3 => u 0) hEastEq
            have hz2 := congrArg (fun u : R3 => u 2) hEastEq
            simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, rotY,
              hMk0, hMk2] at hx0 hz2
            rw [(hSideSector.1 q₁_2d hq₁_s0 a c ha).2.2.1] at hx0
            rw [(hSideSector.1 q₂_2d hq₂_s0 a c ha).2.2.1] at hz2
            have he1 : eastInvSide q₁_2d = eastInvSide (q₁_2d.1, q₁_2d.1) := by
              ext i; fin_cases i
              · rfl
              · rfl
              · change (eastInvSide q₁_2d) 2 = (eastInvSide (q₁_2d.1, q₁_2d.1)) 2
                rw [hz2]; dsimp [eastInvSide]; rw [hMk2]
                symm
                calc max ((q₁_2d.1 + q₁_2d.1) / 2 - 1) (q₁_2d.1 - q₁_2d.1 + 1) =
                    q₁_2d.1 - q₁_2d.1 + 1 := max_eq_right (by linarith)
                  _ = 1 := by ring
            have he2 : eastInvSide q₂_2d = eastInvSide (q₁_2d.1, -q₁_2d.1) := by
              ext i; fin_cases i
              · rfl
              · change (eastInvSide q₂_2d) 1 = (eastInvSide (q₁_2d.1, -q₁_2d.1)) 1
                dsimp [eastInvSide]; rw [hMk1, hMk1, hU_eq]
              · change (eastInvSide q₂_2d) 2 = (eastInvSide (q₁_2d.1, -q₁_2d.1)) 2
                rw [show (eastInvSide q₂_2d) 2 = -1 by linarith]
                dsimp [eastInvSide]; rw [hMk2]
                symm
                calc max ((-q₁_2d.1 + q₁_2d.1) / 2 - 1) (-q₁_2d.1 - q₁_2d.1 + 1) =
                    (-q₁_2d.1 + q₁_2d.1) / 2 - 1 := max_eq_left (by linarith)
                  _ = -1 := by ring
            have hq1_pair : q₁_2d = (q₁_2d.1, q₁_2d.1) := by
              have h := congrArg eastFwdSide he1
              have hs_corner : (q₁_2d.1, q₁_2d.1) ∈ D_side 0 := by
                dsimp [D_side]; exact ⟨hU_ge1, hU_le2, by rw [abs_of_pos (by linarith)]⟩
              rwa [(hSideSector.1 q₁_2d hq₁_s0 a c ha).2.1,
                   (hSideSector.1 _ hs_corner a c ha).2.1] at h
            have hq2_pair : q₂_2d = (q₁_2d.1, -q₁_2d.1) := by
              have h := congrArg eastFwdSide he2
              have hs_corner : (q₁_2d.1, -q₁_2d.1) ∈ D_side 0 := by
                dsimp [D_side]; exact ⟨hU_ge1, hU_le2, by rw [abs_neg, abs_of_pos (by linarith)]⟩
              rwa [(hSideSector.1 q₂_2d hq₂_s0 a c ha).2.1,
                   (hSideSector.1 _ hs_corner a c ha).2.1] at h
            have hk2_mod : k₂ = (k₁ + 1) % 4 := by omega
            rw [← hRot2DIter_ri k₁ p₁, ← hRot2DIter_ri k₂ p₂]
            change (rot2D^[k₁]) q₁_2d = (rot2D^[k₂]) q₂_2d
            rw [hq1_pair, hq2_pair, hk2_mod]
            have hrot1 : rot2D (q₁_2d.1, -q₁_2d.1) = (q₁_2d.1, q₁_2d.1) := by
              dsimp [rot2D]; ext <;> ring
            by_cases hk1_3 : k₁ = 3
            · subst hk1_3; norm_num
              ext <;> simp [rot2D]
            · have hmod : (k₁ + 1) % 4 = k₁ + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hmod, Function.iterate_succ, Function.comp_apply, hrot1]
          · 
            exfalso
            have hx0 := congrArg (fun u : R3 => u 0) hEastEq
            simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, rotY,
              hMk0, hMk2] at hx0
            rw [(hSideSector.1 q₁_2d hq₁_s0 a c ha).2.2.1,
                (hSideSector.1 q₂_2d hq₂_s0 a c ha).2.2.1] at hx0
            norm_num at hx0
          · 
            have hx0 := congrArg (fun u : R3 => u 0) hEastEq
            have hz2 := congrArg (fun u : R3 => u 2) hEastEq
            simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, rotY,
              hMk0, hMk2, neg_neg] at hx0 hz2
            rw [(hSideSector.1 q₁_2d hq₁_s0 a c ha).2.2.1] at hx0
            rw [(hSideSector.1 q₂_2d hq₂_s0 a c ha).2.2.1] at hz2
            have he1 : eastInvSide q₁_2d = eastInvSide (q₁_2d.1, -q₁_2d.1) := by
              ext i; fin_cases i
              · rfl
              · rfl
              · change (eastInvSide q₁_2d) 2 = (eastInvSide (q₁_2d.1, -q₁_2d.1)) 2
                rw [hz2]; dsimp [eastInvSide]; rw [hMk2]
                symm
                calc max ((-q₁_2d.1 + q₁_2d.1) / 2 - 1) (-q₁_2d.1 - q₁_2d.1 + 1) =
                    (-q₁_2d.1 + q₁_2d.1) / 2 - 1 := max_eq_left (by linarith)
                  _ = -1 := by ring
            have he2 : eastInvSide q₂_2d = eastInvSide (q₁_2d.1, q₁_2d.1) := by
              ext i; fin_cases i
              · rfl
              · change (eastInvSide q₂_2d) 1 = (eastInvSide (q₁_2d.1, q₁_2d.1)) 1
                dsimp [eastInvSide]; rw [hMk1, hMk1, hU_eq]
              · change (eastInvSide q₂_2d) 2 = (eastInvSide (q₁_2d.1, q₁_2d.1)) 2
                rw [hx0.symm]; dsimp [eastInvSide]; rw [hMk2]
                symm
                calc max ((q₁_2d.1 + q₁_2d.1) / 2 - 1) (q₁_2d.1 - q₁_2d.1 + 1) =
                    q₁_2d.1 - q₁_2d.1 + 1 := max_eq_right (by linarith)
                  _ = 1 := by ring
            have hq1_pair : q₁_2d = (q₁_2d.1, -q₁_2d.1) := by
              have h := congrArg eastFwdSide he1
              have hs_corner : (q₁_2d.1, -q₁_2d.1) ∈ D_side 0 := by
                dsimp [D_side]; exact ⟨hU_ge1, hU_le2, by rw [abs_neg, abs_of_pos (by linarith)]⟩
              rwa [(hSideSector.1 q₁_2d hq₁_s0 a c ha).2.1,
                   (hSideSector.1 _ hs_corner a c ha).2.1] at h
            have hq2_pair : q₂_2d = (q₁_2d.1, q₁_2d.1) := by
              have h := congrArg eastFwdSide he2
              have hs_corner : (q₁_2d.1, q₁_2d.1) ∈ D_side 0 := by
                dsimp [D_side]; exact ⟨hU_ge1, hU_le2, by rw [abs_of_pos (by linarith)]⟩
              rwa [(hSideSector.1 q₂_2d hq₂_s0 a c ha).2.1,
                   (hSideSector.1 _ hs_corner a c ha).2.1] at h
            have hk1_mod : k₁ = (k₂ + 1) % 4 := by omega
            rw [← hRot2DIter_ri k₁ p₁, ← hRot2DIter_ri k₂ p₂]
            change (rot2D^[k₁]) q₁_2d = (rot2D^[k₂]) q₂_2d
            rw [hq1_pair, hq2_pair, hk1_mod]
            have hrot1 : rot2D (q₁_2d.1, -q₁_2d.1) = (q₁_2d.1, q₁_2d.1) := by
              dsimp [rot2D]; ext <;> ring
            by_cases hk2_3 : k₂ = 3
            · subst hk2_3; norm_num
              ext <;> simp [rot2D]
            · have hmod : (k₂ + 1) % 4 = k₂ + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hmod, Function.iterate_succ, Function.comp_apply, hrot1]
        · 
          have h1_gt2 : 2 < M₁ := not_le.mp h1_le2
          obtain ⟨hq1_p1, _, k₁, hk₁4, hp₁_t, htk₁, htle₁⟩ := hB3_1 h1_gt2
          have h2_gt2 : 2 < M₂ := by
            by_contra hle2
            by_cases hlt1 : M₂ < 1
            · obtain ⟨hm1, _⟩ := hB1_2 hlt1; rw [← hEq] at hm1; linarith
            · obtain ⟨heq1, _⟩ := hB2_2 (not_lt.mp hlt1) (not_lt.mp hle2)
              obtain ⟨_, hlt_xz, _⟩ := hB3_1 h1_gt2
              rw [hEq] at hlt_xz; linarith
          obtain ⟨_, _, k₂, hk₂4, hp₂_t, htk₂, htle₂⟩ := hB3_2 h2_gt2
          have hM_eq : M₁ = M₂ := by
            have hleA : 3 - M₂ ≤ 3 - M₁ := by rw [← htk₂, ← hEq]; exact htle₁ k₂
            have hleB : 3 - M₁ ≤ 3 - M₂ := by rw [← htk₁, hEq]; exact htle₂ k₁
            linarith
          have hr4 : (k₂ + 4 - k₁) % 4 < 4 := Nat.mod_lt _ (by omega)
          generalize hr_eq : (k₂ + 4 - k₁) % 4 = r at hr4
          let q₁_2d := (rot2DInv^[k₁]) p₁
          let q₂_2d := (rot2DInv^[k₂]) p₂
          have hq₁_t0 : q₁_2d ∈ D_top 0 := by dsimp [D_top, q₁_2d]; exact hp₁_t
          have hq₂_t0 : q₂_2d ∈ D_top 0 := by dsimp [D_top, q₂_2d]; exact hp₂_t
          have hq₁_ge2 : 2 ≤ q₁_2d.1 := hq₁_t0.1
          have hq₂_ge2 : 2 ≤ q₂_2d.1 := hq₂_t0.1
          have hU₁ : q₁_2d.1 = M₁ := by
            dsimp only [M₁]; rw [← hRot2DInv_max k₁ p₁]
            change q₁_2d.1 = max (|q₁_2d.1|) (|q₁_2d.2|)
            rw [abs_of_pos (by linarith [hq₁_ge2])]
            exact (max_eq_left hq₁_t0.2.2).symm
          have hU₂ : q₂_2d.1 = M₂ := by
            dsimp only [M₂]; rw [← hRot2DInv_max k₂ p₂]
            change q₂_2d.1 = max (|q₂_2d.1|) (|q₂_2d.2|)
            rw [abs_of_pos (by linarith [hq₂_ge2])]
            exact (max_eq_left hq₂_t0.2.2).symm
          have hU_eq : q₁_2d.1 = q₂_2d.1 := by rw [hU₁, hU₂, hM_eq]
          have htk_r : topRatio (k₁ + r) (pi0Inv p₁) = 3 - M₁ := by
            have hmod_r : (k₁ + r) % 4 = k₂ := by omega
            change topRatio k₂ (pi0Inv p₂) = 3 - M₂ at htk₂
            rw [← hTopRatioMod4 (k₁ + r), hmod_r, hEq, htk₂, hM_eq]
          have hqk₁_eq : (rotYInv^[k₁]) (pi0Inv p₁) = eastInvTop (ak k₁) (ck k₁) q₁_2d := by
            rw [hEqOnTop k₁ hk₁4 hp₁_t]; dsimp only [fTop]; exact hRotYIter_li k₁ _
          have hqk₂_eq : (rotYInv^[k₂]) (pi0Inv p₂) = eastInvTop (ak k₂) (ck k₂) q₂_2d := by
            rw [hEqOnTop k₂ hk₂4 hp₂_t]; dsimp only [fTop]; exact hRotYIter_li k₂ _
          interval_cases r
          · 
            have hk_eq : k₁ = k₂ := by omega
            subst hk_eq
            have hEastEq : eastInvTop (ak k₁) (ck k₁) q₁_2d = eastInvTop (ak k₁) (ck k₁) q₂_2d := by
              rw [← hqk₁_eq, hEq, hqk₂_eq]
            have hq_eq2d : q₁_2d = q₂_2d := by
              have h := congrArg (eastFwdTop (ak k₁) (ck k₁)) hEastEq
              rwa [((hTopSector (ak k₁) (ck k₁) (hPuncMargins k₁).1 (hPuncMargins k₁).2).1 q₁_2d hq₁_t0).2.1,
                   ((hTopSector (ak k₁) (ck k₁) (hPuncMargins k₁).1 (hPuncMargins k₁).2).1 q₂_2d hq₂_t0).2.1] at h
            calc p₁ = (rot2D^[k₁]) q₁_2d := (hRot2DIter_ri k₁ p₁).symm
              _ = (rot2D^[k₁]) q₂_2d := by rw [hq_eq2d]
              _ = p₂ := hRot2DIter_ri k₁ p₂
          · 
            have hz1_hi : (eastInvTop (ak k₁) (ck k₁) q₁_2d) 2 =
                (3 - M₁) + (M₁ - 2) * (ck k₁ + η') := by
              have hle1 := ((hTopSector (ak k₁) (ck k₁) (hPuncMargins k₁).1 (hPuncMargins k₁).2).1 q₁_2d hq₁_t0).2.2.2.2.2.1
              rw [hU₁] at hle1
              have hge1 : (3 - M₁) + (M₁ - 2) * (ck k₁ + η') ≤ (eastInvTop (ak k₁) (ck k₁) q₁_2d) 2 := by
                have hstep1 := (hPuncStep k₁).1
                have hak1 : ak (k₁ + 1) = ck k₁ := by dsimp [ak]; rw [hstep1, hMk0]
                have hqk1_0 : ((rotYInv^[k₁ + 1]) (pi0Inv p₁)) 0 = (eastInvTop (ak k₁) (ck k₁) q₁_2d) 2 := by
                  rw [Function.iterate_succ', Function.comp_apply, hqk₁_eq]; dsimp [rotYInv]; rw [hMk0]
                have htr := htk_r
                dsimp only [topRatio] at htr
                rw [hqk1_0, hak1, div_eq_iff (ne_of_gt (by rw [← hak1]; exact hDenomPos (k₁ + 1)))] at htr
                linarith
              exact le_antisymm hle1 hge1
            have he1 : eastInvTop (ak k₁) (ck k₁) q₁_2d = eastInvTop (ak k₁) (ck k₁) (M₁, M₁) := by
              ext i; fin_cases i
              · change (eastInvTop (ak k₁) (ck k₁) q₁_2d) 0 = (eastInvTop (ak k₁) (ck k₁) (M₁, M₁)) 0
                dsimp [eastInvTop]; rw [hMk0, hMk0, hU₁]
              · change (eastInvTop (ak k₁) (ck k₁) q₁_2d) 1 = (eastInvTop (ak k₁) (ck k₁) (M₁, M₁)) 1
                dsimp [eastInvTop]; rw [hMk1, hMk1]
              · change (eastInvTop (ak k₁) (ck k₁) q₁_2d) 2 = (eastInvTop (ak k₁) (ck k₁) (M₁, M₁)) 2
                rw [hz1_hi]; dsimp [eastInvTop]; rw [hMk2]
                have hr : (3 - M₁) + (M₁ - 2) * (ck k₁ + η') + (1 / 2 : ℝ) * (M₁ - M₁) =
                    (3 - M₁) + (M₁ - 2) * (ck k₁ + η') := by ring
                rw [hr]; symm
                refine max_eq_right ?_
                have hM1_le3 : M₁ ≤ 3 := max_le hp₁.1 hp₁.2
                have hdiff : ((3 - M₁) + (M₁ - 2) * (ck k₁ + η')) -
                    (-(3 - M₁) + (M₁ - 2) * (ck k₁ - η') + (η' / 3) * (M₁ + M₁)) =
                    (3 - M₁) * (2 - 4 / 3 * η') := by ring
                nlinarith [hdiff, hM1_le3, hη'_lt1]
            have hq1_pair : q₁_2d = (M₁, M₁) := by
              have h := congrArg (eastFwdTop (ak k₁) (ck k₁)) he1
              have ht_corner : (M₁, M₁) ∈ D_top 0 := by
                dsimp [D_top]; exact ⟨by linarith, max_le hp₁.1 hp₁.2, by rw [abs_of_pos (by linarith)]⟩
              rwa [((hTopSector (ak k₁) (ck k₁) (hPuncMargins k₁).1 (hPuncMargins k₁).2).1 q₁_2d hq₁_t0).2.1,
                   ((hTopSector (ak k₁) (ck k₁) (hPuncMargins k₁).1 (hPuncMargins k₁).2).1 _ ht_corner).2.1] at h
            have hk2_mod : k₂ = (k₁ + 1) % 4 := by omega
            let p_c := (rot2D^[k₁]) (M₁, M₁)
            have hp₁_eq_pc : p₁ = p_c := by
              calc p₁ = (rot2D^[k₁]) q₁_2d := (hRot2DIter_ri k₁ p₁).symm
                _ = p_c := by rw [hq1_pair]
            have hpc_in_k2 : p_c ∈ D_top k₂ := by
              have hrot_pc : (rot2DInv^[k₂]) p_c = (M₁, -M₁) := by
                rw [hk2_mod]
                by_cases hk1_3 : k₁ = 3
                · subst hk1_3; norm_num
                  ext <;> simp [p_c, Function.iterate_succ, Function.comp_apply, rot2D]
                · have hmod : (k₁ + 1) % 4 = k₁ + 1 := Nat.mod_eq_of_lt (by omega)
                  rw [hmod, Function.iterate_succ', Function.comp_apply, hRot2DIter_li]
              dsimp [D_top]; rw [hrot_pc]
              exact ⟨by linarith, max_le hp₁.1 hp₁.2, by dsimp; rw [abs_neg, abs_of_pos (by linarith)]⟩
            have hfTop_eq : fTop k₂ p_c = fTop k₂ p₂ := by
              calc fTop k₂ p_c = fTop ((k₁ + 1) % 4) p_c := by rw [hk2_mod]
                _ = fTop k₁ p_c := (hSeam4 k₁ M₁ (by linarith) (max_le hp₁.1 hp₁.2)).symm
                _ = pi0Inv p₁ := by rw [← hp₁_eq_pc, ← hEqOnTop k₁ hk₁4 hp₁_t]
                _ = pi0Inv p₂ := hEq
                _ = fTop k₂ p₂ := hEqOnTop k₂ hk₂4 hp₂_t
            have hEast2 : eastInvTop (ak k₂) (ck k₂) ((rot2DInv^[k₂]) p_c) =
                eastInvTop (ak k₂) (ck k₂) q₂_2d := by
              have h := congrArg (rotYInv^[k₂]) hfTop_eq
              dsimp only [fTop] at h
              rwa [hRotYIter_li, hRotYIter_li] at h
            have hq2_eq_pc : (rot2DInv^[k₂]) p_c = q₂_2d := by
              have h := congrArg (eastFwdTop (ak k₂) (ck k₂)) hEast2
              rwa [((hTopSector (ak k₂) (ck k₂) (hPuncMargins k₂).1 (hPuncMargins k₂).2).1 _ hpc_in_k2).2.1,
                   ((hTopSector (ak k₂) (ck k₂) (hPuncMargins k₂).1 (hPuncMargins k₂).2).1 q₂_2d hq₂_t0).2.1] at h
            calc p₁ = p_c := hp₁_eq_pc
              _ = (rot2D^[k₂]) ((rot2DInv^[k₂]) p_c) := (hRot2DIter_ri k₂ p_c).symm
              _ = (rot2D^[k₂]) q₂_2d := by rw [hq2_eq_pc]
              _ = p₂ := hRot2DIter_ri k₂ p₂
          · 
            exfalso
            have hak2 : ak (k₁ + 2) = -(ak k₁) := by
              have hs1 := (hPuncStep k₁).1
              have hs2 := (hPuncStep (k₁ + 1)).1
              have hck1 : ck (k₁ + 1) = -(ak k₁) := by dsimp [ck]; rw [hs1, hMk2]
              dsimp [ak]; rw [hs2, hMk0, hck1]
            have hqk2_0 : ((rotYInv^[k₁ + 2]) (pi0Inv p₁)) 0 = -(((rotYInv^[k₁]) (pi0Inv p₁)) 0) := by
              rw [Nat.add_comm _ 2, Function.iterate_add_apply]
              simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply, rotYInv, hMk0, hMk2]
            have he0 := ((hTopSector (ak k₁) (ck k₁) (hPuncMargins k₁).1 (hPuncMargins k₁).2).1 q₁_2d hq₁_t0).2.2.1
            have htr := htk_r
            dsimp only [topRatio] at htr
            rw [hqk2_0, hak2, hqk₁_eq, he0, hU₁] at htr
            have hden2 : 0 < 1 - (-ak k₁ + η') := by rw [← hak2]; exact hDenomPos (k₁ + 2)
            have hM3 : M₁ ≤ 3 := max_le hp₁.1 hp₁.2
            have hnum_lt : -((3 - M₁) + (M₁ - 2) * (ak k₁ + η')) - (-ak k₁ + η') < 0 := by
              have : ak k₁ + η' < 1 := by linarith [le_abs_self (ak k₁), (hPuncMargins k₁).1]
              nlinarith
            have hdiv_lt : (-((3 - M₁) + (M₁ - 2) * (ak k₁ + η')) - (-ak k₁ + η')) / (1 - (-ak k₁ + η')) < 0 :=
              div_neg_of_neg_of_pos hnum_lt hden2
            linarith
          · 
            have hk1_mod : k₁ = (k₂ + 1) % 4 := by omega
            have htk_k2_1 : topRatio (k₂ + 1) (pi0Inv p₂) = 3 - M₂ := by
              change topRatio k₁ (pi0Inv p₁) = 3 - M₁ at htk₁
              rw [← hTopRatioMod4 (k₂ + 1), ← hk1_mod, ← hEq, htk₁, hM_eq]
            have hz2_hi : (eastInvTop (ak k₂) (ck k₂) q₂_2d) 2 =
                (3 - M₂) + (M₂ - 2) * (ck k₂ + η') := by
              have hle1 := ((hTopSector (ak k₂) (ck k₂) (hPuncMargins k₂).1 (hPuncMargins k₂).2).1 q₂_2d hq₂_t0).2.2.2.2.2.1
              rw [hU₂] at hle1
              have hstep1 := (hPuncStep k₂).1
              have hak1 : ak (k₂ + 1) = ck k₂ := by dsimp [ak]; rw [hstep1, hMk0]
              have hqk1_0 : ((rotYInv^[k₂ + 1]) (pi0Inv p₂)) 0 = (eastInvTop (ak k₂) (ck k₂) q₂_2d) 2 := by
                rw [Function.iterate_succ', Function.comp_apply, hqk₂_eq]; dsimp [rotYInv]; rw [hMk0]
              have htr := htk_k2_1
              dsimp only [topRatio] at htr
              rw [hqk1_0, hak1, div_eq_iff (ne_of_gt (by rw [← hak1]; exact hDenomPos (k₂ + 1)))] at htr
              exact le_antisymm hle1 (by linarith)
            have he2 : eastInvTop (ak k₂) (ck k₂) q₂_2d = eastInvTop (ak k₂) (ck k₂) (M₂, M₂) := by
              ext i; fin_cases i
              · change (eastInvTop (ak k₂) (ck k₂) q₂_2d) 0 = (eastInvTop (ak k₂) (ck k₂) (M₂, M₂)) 0
                dsimp [eastInvTop]; rw [hMk0, hMk0, hU₂]
              · change (eastInvTop (ak k₂) (ck k₂) q₂_2d) 1 = (eastInvTop (ak k₂) (ck k₂) (M₂, M₂)) 1
                dsimp [eastInvTop]; rw [hMk1, hMk1]
              · change (eastInvTop (ak k₂) (ck k₂) q₂_2d) 2 = (eastInvTop (ak k₂) (ck k₂) (M₂, M₂)) 2
                rw [hz2_hi]; dsimp [eastInvTop]; rw [hMk2]
                have hr : (3 - M₂) + (M₂ - 2) * (ck k₂ + η') + (1 / 2 : ℝ) * (M₂ - M₂) =
                    (3 - M₂) + (M₂ - 2) * (ck k₂ + η') := by ring
                rw [hr]; symm
                refine max_eq_right ?_
                have hM2_le3 : M₂ ≤ 3 := max_le hp₂.1 hp₂.2
                have hdiff : ((3 - M₂) + (M₂ - 2) * (ck k₂ + η')) -
                    (-(3 - M₂) + (M₂ - 2) * (ck k₂ - η') + (η' / 3) * (M₂ + M₂)) =
                    (3 - M₂) * (2 - 4 / 3 * η') := by ring
                nlinarith [hdiff, hM2_le3, hη'_lt1]
            have hq2_pair : q₂_2d = (M₂, M₂) := by
              have h := congrArg (eastFwdTop (ak k₂) (ck k₂)) he2
              have ht_corner : (M₂, M₂) ∈ D_top 0 := by
                dsimp [D_top]; exact ⟨by linarith, max_le hp₂.1 hp₂.2, by rw [abs_of_pos (by linarith)]⟩
              rwa [((hTopSector (ak k₂) (ck k₂) (hPuncMargins k₂).1 (hPuncMargins k₂).2).1 q₂_2d hq₂_t0).2.1,
                   ((hTopSector (ak k₂) (ck k₂) (hPuncMargins k₂).1 (hPuncMargins k₂).2).1 _ ht_corner).2.1] at h
            let p_c := (rot2D^[k₂]) (M₂, M₂)
            have hp₂_eq_pc : p₂ = p_c := by
              calc p₂ = (rot2D^[k₂]) q₂_2d := (hRot2DIter_ri k₂ p₂).symm
                _ = p_c := by rw [hq2_pair]
            have hpc_in_k1 : p_c ∈ D_top k₁ := by
              have hrot_pc : (rot2DInv^[k₁]) p_c = (M₂, -M₂) := by
                rw [hk1_mod]
                by_cases hk2_3 : k₂ = 3
                · subst hk2_3; norm_num
                  ext <;> simp [p_c, Function.iterate_succ, Function.comp_apply, rot2D]
                · have hmod : (k₂ + 1) % 4 = k₂ + 1 := Nat.mod_eq_of_lt (by omega)
                  rw [hmod, Function.iterate_succ', Function.comp_apply, hRot2DIter_li]
              dsimp [D_top]; rw [hrot_pc]
              exact ⟨by linarith, max_le hp₂.1 hp₂.2, by dsimp; rw [abs_neg, abs_of_pos (by linarith)]⟩
            have hfTop_eq : fTop k₁ p_c = fTop k₁ p₁ := by
              calc fTop k₁ p_c = fTop ((k₂ + 1) % 4) p_c := by rw [hk1_mod]
                _ = fTop k₂ p_c := (hSeam4 k₂ M₂ (by linarith) (max_le hp₂.1 hp₂.2)).symm
                _ = pi0Inv p₂ := by rw [← hp₂_eq_pc, ← hEqOnTop k₂ hk₂4 hp₂_t]
                _ = pi0Inv p₁ := hEq.symm
                _ = fTop k₁ p₁ := hEqOnTop k₁ hk₁4 hp₁_t
            have hEast1 : eastInvTop (ak k₁) (ck k₁) ((rot2DInv^[k₁]) p_c) =
                eastInvTop (ak k₁) (ck k₁) q₁_2d := by
              have h := congrArg (rotYInv^[k₁]) hfTop_eq
              dsimp only [fTop] at h
              rwa [hRotYIter_li, hRotYIter_li] at h
            have hq1_eq_pc : (rot2DInv^[k₁]) p_c = q₁_2d := by
              have h := congrArg (eastFwdTop (ak k₁) (ck k₁)) hEast1
              rwa [((hTopSector (ak k₁) (ck k₁) (hPuncMargins k₁).1 (hPuncMargins k₁).2).1 _ hpc_in_k1).2.1,
                   ((hTopSector (ak k₁) (ck k₁) (hPuncMargins k₁).1 (hPuncMargins k₁).2).1 q₁_2d hq₁_t0).2.1] at h
            calc p₁ = (rot2D^[k₁]) q₁_2d := (hRot2DIter_ri k₁ p₁).symm
              _ = (rot2D^[k₁]) ((rot2DInv^[k₁]) p_c) := by rw [← hq1_eq_pc]
              _ = p_c := hRot2DIter_ri k₁ p_c
              _ = p₂ := hp₂_eq_pc.symm

    
    let pi0 : R3 → ℝ × ℝ := fun q =>
      if h : ∃ p ∈ closedSquare2 3, pi0Inv p = q then Classical.choose h else (0, 0)
    have hMapsFwd : Set.MapsTo pi0 (stdDomOf a c η') (closedSquare2 3) := by
      intro q hq
      have hex := hSurjInv q hq
      dsimp only [pi0]; simp only [hex, ↓reduceDIte]
      exact (Classical.choose_spec hex).1
    have hInvRight : ∀ q ∈ stdDomOf a c η', pi0Inv (pi0 q) = q := by
      intro q hq
      have hex := hSurjInv q hq
      dsimp only [pi0]; simp only [hex, ↓reduceDIte]
      exact (Classical.choose_spec hex).2
    have hInvLeft : ∀ p ∈ closedSquare2 3, pi0 (pi0Inv p) = p := by
      intro p hp
      have hex : ∃ p' ∈ closedSquare2 3, pi0Inv p' = pi0Inv p := ⟨p, hp, rfl⟩
      have hspec := Classical.choose_spec hex
      have hp_eq : pi0 (pi0Inv p) = Classical.choose hex := by
        dsimp only [pi0]; simp only [hex, ↓reduceDIte]
      rw [hp_eq]
      exact hInjInv hspec.1 hp hspec.2
    have hCompSq3 : IsCompact (closedSquare2 3) := by
      have hEqSq : closedSquare2 3 = Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3 := by
        ext ⟨x, y⟩; simp only [closedSquare2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
      rw [hEqSq]
      exact isCompact_Icc.prod isCompact_Icc
    have hContFwd : ContinuousOn pi0 (stdDomOf a c η') :=
      hCompInvCont hCompSq3 hContInv hMapsInv hMapsFwd hInvLeft hInvRight

    
    let quadTris (v₀ v₁ v₂ v₃ : R3) (p₀ p₁ p₂ p₃ : ℝ × ℝ) :
        List ((R3 × R3 × R3) × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :=
      [((v₀, v₁, v₂), (p₀, p₁, p₂)), ((v₀, v₂, v₃), (p₀, p₂, p₃))]
    let botQuad :=
      quadTris (BraidClosure.mkR3 (-1) (-1) (-1)) (BraidClosure.mkR3 1 (-1) (-1)) (BraidClosure.mkR3 1 (-1) 1) (BraidClosure.mkR3 (-1) (-1) 1)
        (-1, -1) (1, -1) (1, 1) (-1, 1)
    let eastSideQuad :=
      quadTris (BraidClosure.mkR3 1 (-1) (-1)) (BraidClosure.mkR3 1 1 (-1)) (BraidClosure.mkR3 1 1 1) (BraidClosure.mkR3 1 (-1) 1)
        (1, -1) (2, -2) (2, 2) (1, 1)
    let eastTopQuad (a' c' : ℝ) :=
      quadTris (BraidClosure.mkR3 1 1 (-1)) (BraidClosure.mkR3 (a' + η') 1 (c' - η')) (BraidClosure.mkR3 (a' + η') 1 (c' + η')) (BraidClosure.mkR3 1 1 1)
        (2, -2) (3, -3) (3, 3) (2, 2)
    let mapPair (k : ℕ) (P : (R3 × R3 × R3) × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :
        (R3 × R3 × R3) × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
      (((rotY^[k]) P.1.1, (rotY^[k]) P.1.2.1, (rotY^[k]) P.1.2.2),
       ((rot2D^[k]) P.2.1, (rot2D^[k]) P.2.2.1, (rot2D^[k]) P.2.2.2))
    let pairs18 :=
      botQuad ++
      ([0, 1, 2, 3].flatMap (fun k => (eastSideQuad).map (mapPair k))) ++
      ([0, 1, 2, 3].flatMap (fun k => (eastTopQuad (ak k) (ck k)).map (mapPair k)))

    have hRotYIter_lin : ∀ (k : ℕ) (w₀ w₁ w₂ : ℝ) (u₀ u₁ u₂ : R3),
        (rotY^[k]) (w₀ • u₀ + w₁ • u₁ + w₂ • u₂) =
          w₀ • (rotY^[k]) u₀ + w₁ • (rotY^[k]) u₁ + w₂ • (rotY^[k]) u₂ := by
      intro k; induction k with
      | zero => intro _ _ _ _ _ _; rfl
      | succ k ih =>
        intro w₀ w₁ w₂ u₀ u₁ u₂
        rw [Function.iterate_succ', Function.comp_apply, ih]
        simp only [Function.comp_apply]
        ext i; fin_cases i <;> simp [rotY, BraidClosure.mkR3] <;> ring
    have hRot2DIter_lin : ∀ (k : ℕ) (w₀ w₁ w₂ : ℝ) (p₀ p₁ p₂ : ℝ × ℝ),
        (rot2D^[k]) (w₀ • p₀ + w₁ • p₁ + w₂ • p₂) =
          w₀ • (rot2D^[k]) p₀ + w₁ • (rot2D^[k]) p₁ + w₂ • (rot2D^[k]) p₂ := by
      intro k; induction k with
      | zero => intro _ _ _ _ _ _; rfl
      | succ k ih =>
        intro w₀ w₁ w₂ p₀ p₁ p₂
        rw [Function.iterate_succ', Function.comp_apply, ih]
        simp only [Function.comp_apply]
        ext <;> dsimp [rot2D] <;> ring
    have hRotYIter_det3 : ∀ (k : ℕ) (u₀ u₁ u₂ : R3),
        det3Vec ((rotY^[k]) u₀) ((rotY^[k]) u₁) ((rotY^[k]) u₂) = det3Vec u₀ u₁ u₂ := by
      intro k; induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro u₀ u₁ u₂
        simp only [Function.iterate_succ', Function.comp_apply]
        have h1 : ∀ a b d : R3, det3Vec (rotY a) (rotY b) (rotY d) = det3Vec a b d := by
          intro a b d; dsimp [rotY, det3Vec]; simp [BraidClosure.mkR3]; ring
        rw [h1, ih]
    have hRot2DIter_det2 : ∀ (k : ℕ) (p₀ p₁ p₂ : ℝ × ℝ),
        det2D ((rot2D^[k]) p₁ - (rot2D^[k]) p₀) ((rot2D^[k]) p₂ - (rot2D^[k]) p₀) =
          det2D (p₁ - p₀) (p₂ - p₀) := by
      intro k; induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro p₀ p₁ p₂
        simp only [Function.iterate_succ', Function.comp_apply]
        have h1 : ∀ a b d : ℝ × ℝ, det2D (rot2D b - rot2D a) (rot2D d - rot2D a) = det2D (b - a) (d - a) := by
          intro a b d; dsimp [rot2D, det2D]; ring
        rw [h1, ih]
    have hRotYIter_face : ∀ (k : ℕ) (T : R3 × R3 × R3),
        (∃ (k_f : Fin 3) (s_f : ℝ), (s_f = 1 ∨ s_f = -1) ∧
          ∀ u ∈ ({T.1, T.2.1, T.2.2} : Set R3), u ∈ closedCube3 1 ∧ u k_f = s_f) →
        ∃ (k_f' : Fin 3) (s_f' : ℝ), (s_f' = 1 ∨ s_f' = -1) ∧
          ∀ u ∈ ({(rotY^[k]) T.1, (rotY^[k]) T.2.1, (rotY^[k]) T.2.2} : Set R3),
            u ∈ closedCube3 1 ∧ u k_f' = s_f' := by
      intro k; induction k with
      | zero => intro T h; exact h
      | succ k ih =>
        intro T h
        simp only [Function.iterate_succ_apply']
        obtain ⟨k_f, s_f, hsf, hT⟩ := ih T h
        have hCubeRot : ∀ v : R3, v ∈ closedCube3 1 → rotY v ∈ closedCube3 1 := by
          intro v hv; rw [hClosedCubeIff] at hv ⊢; rwa [hRotY_norm]
        fin_cases k_f
        · change ∀ u ∈ ({(rotY^[k]) T.1, (rotY^[k]) T.2.1, (rotY^[k]) T.2.2} : Set R3),
            u ∈ closedCube3 1 ∧ u 0 = s_f at hT
          have hStep : ∀ v ∈ ({(rotY^[k]) T.1, (rotY^[k]) T.2.1, (rotY^[k]) T.2.2} : Set R3),
              rotY v ∈ closedCube3 1 ∧ (rotY v) 2 = s_f := fun v hv => by
            obtain ⟨hc1, hf1⟩ := hT v hv
            exact ⟨hCubeRot v hc1, by dsimp [rotY]; rw [hMk2, hf1]⟩
          refine ⟨2, s_f, hsf, ?_⟩
          rintro _ (rfl | rfl | rfl)
          · exact hStep ((rotY^[k]) T.1) (by simp)
          · exact hStep ((rotY^[k]) T.2.1) (by simp)
          · exact hStep ((rotY^[k]) T.2.2) (by simp)
        · change ∀ u ∈ ({(rotY^[k]) T.1, (rotY^[k]) T.2.1, (rotY^[k]) T.2.2} : Set R3),
            u ∈ closedCube3 1 ∧ u 1 = s_f at hT
          have hStep : ∀ v ∈ ({(rotY^[k]) T.1, (rotY^[k]) T.2.1, (rotY^[k]) T.2.2} : Set R3),
              rotY v ∈ closedCube3 1 ∧ (rotY v) 1 = s_f := fun v hv => by
            obtain ⟨hc1, hf1⟩ := hT v hv
            exact ⟨hCubeRot v hc1, by dsimp [rotY]; rw [hMk1, hf1]⟩
          refine ⟨1, s_f, hsf, ?_⟩
          rintro _ (rfl | rfl | rfl)
          · exact hStep ((rotY^[k]) T.1) (by simp)
          · exact hStep ((rotY^[k]) T.2.1) (by simp)
          · exact hStep ((rotY^[k]) T.2.2) (by simp)
        · change ∀ u ∈ ({(rotY^[k]) T.1, (rotY^[k]) T.2.1, (rotY^[k]) T.2.2} : Set R3),
            u ∈ closedCube3 1 ∧ u 2 = s_f at hT
          have hStep : ∀ v ∈ ({(rotY^[k]) T.1, (rotY^[k]) T.2.1, (rotY^[k]) T.2.2} : Set R3),
              rotY v ∈ closedCube3 1 ∧ (rotY v) 0 = -s_f := fun v hv => by
            obtain ⟨hc1, hf1⟩ := hT v hv
            exact ⟨hCubeRot v hc1, by dsimp [rotY]; rw [hMk0, hf1]⟩
          refine ⟨0, -s_f, by rcases hsf with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl (by norm_num)], ?_⟩
          rintro _ (rfl | rfl | rfl)
          · exact hStep ((rotY^[k]) T.1) (by simp)
          · exact hStep ((rotY^[k]) T.2.1) (by simp)
          · exact hStep ((rotY^[k]) T.2.2) (by simp)

    
    have hCornerCube : ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → BraidClosure.mkR3 x y z ∈ closedCube3 1 := by
      intro x y z hx hy hz i; fin_cases i <;> simp [BraidClosure.mkR3, hx, hy, hz]
    have hPairProps18 : ∀ P ∈ pairs18,
        (∃ (k_f : Fin 3) (s_f : ℝ), (s_f = 1 ∨ s_f = -1) ∧
          ∀ u ∈ ({P.1.1, P.1.2.1, P.1.2.2} : Set R3), u ∈ closedCube3 1 ∧ u k_f = s_f) ∧
        0 < det3Vec P.1.1 P.1.2.1 P.1.2.2 ∧
        0 < det2D (P.2.2.1 - P.2.1) (P.2.2.2 - P.2.1) ∧
        (∀ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
          let p := w₀ • P.2.1 + w₁ • P.2.2.1 + w₂ • P.2.2.2
          let q := w₀ • P.1.1 + w₁ • P.1.2.1 + w₂ • P.1.2.2
          p ∈ closedSquare2 3 ∧ pi0Inv p = q) := by
      intro P hP
      dsimp only [pairs18] at hP
      rcases List.mem_append.mp hP with hBS | hTopAll
      · rcases List.mem_append.mp hBS with hBot | hSideAll
        · 
          dsimp only [botQuad, quadTris] at hBot
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hBot
          rcases hBot with rfl | rfl
          · refine ⟨⟨1, -1, Or.inr rfl, ?_⟩, ?_, ?_, ?_⟩
            · rintro u (rfl | rfl | rfl) <;>
                exact ⟨hCornerCube _ _ _ (by norm_num) (by norm_num) (by norm_num), by simp [BraidClosure.mkR3]⟩
            · dsimp only [det3Vec]; simp only [hMk0, hMk1, hMk2]; norm_num
            · dsimp only [det2D]; norm_num
            · intro w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
              let p := w₀ • ((-1 : ℝ), (-1 : ℝ)) + w₁ • ((1 : ℝ), (-1 : ℝ)) + w₂ • ((1 : ℝ), (1 : ℝ))
              have hp_bot : p ∈ D_bot := ⟨abs_le.mpr ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩,
                abs_le.mpr ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩⟩
              refine ⟨⟨le_trans hp_bot.1 (by norm_num), le_trans hp_bot.2 (by norm_num)⟩, ?_⟩
              rw [hEqOnBot hp_bot]
              ext i; fin_cases i <;> simp [fBot, p, BraidClosure.mkR3] <;> linarith
          · refine ⟨⟨1, -1, Or.inr rfl, ?_⟩, ?_, ?_, ?_⟩
            · rintro u (rfl | rfl | rfl) <;>
                exact ⟨hCornerCube _ _ _ (by norm_num) (by norm_num) (by norm_num), by simp [BraidClosure.mkR3]⟩
            · dsimp only [det3Vec]; simp only [hMk0, hMk1, hMk2]; norm_num
            · dsimp only [det2D]; norm_num
            · intro w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
              let p := w₀ • ((-1 : ℝ), (-1 : ℝ)) + w₁ • ((1 : ℝ), (1 : ℝ)) + w₂ • ((-1 : ℝ), (1 : ℝ))
              have hp_bot : p ∈ D_bot := ⟨abs_le.mpr ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩,
                abs_le.mpr ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩⟩
              refine ⟨⟨le_trans hp_bot.1 (by norm_num), le_trans hp_bot.2 (by norm_num)⟩, ?_⟩
              rw [hEqOnBot hp_bot]
              ext i; fin_cases i <;> simp [fBot, p, BraidClosure.mkR3] <;> linarith
        · 
          rw [List.mem_flatMap] at hSideAll
          obtain ⟨k, hk_list, hPk⟩ := hSideAll
          have hk4 : k < 4 := by simp at hk_list; omega
          rw [List.mem_map] at hPk
          obtain ⟨P₀, hP₀, rfl⟩ := hPk
          have hBaseSide :
              (∃ (k_f : Fin 3) (s_f : ℝ), (s_f = 1 ∨ s_f = -1) ∧
                ∀ u ∈ ({P₀.1.1, P₀.1.2.1, P₀.1.2.2} : Set R3), u ∈ closedCube3 1 ∧ u k_f = s_f) ∧
              0 < det3Vec P₀.1.1 P₀.1.2.1 P₀.1.2.2 ∧
              0 < det2D (P₀.2.2.1 - P₀.2.1) (P₀.2.2.2 - P₀.2.1) ∧
              (∀ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
                let p₀ := w₀ • P₀.2.1 + w₁ • P₀.2.2.1 + w₂ • P₀.2.2.2
                p₀ ∈ D_side 0 ∧ eastInvSide p₀ = w₀ • P₀.1.1 + w₁ • P₀.1.2.1 + w₂ • P₀.1.2.2) := by
            dsimp only [eastSideQuad, quadTris] at hP₀
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hP₀
            rcases hP₀ with rfl | rfl
            · refine ⟨⟨0, 1, Or.inl rfl, ?_⟩, ?_, ?_, ?_⟩
              · rintro u (rfl | rfl | rfl) <;>
                  exact ⟨hCornerCube _ _ _ (by norm_num) (by norm_num) (by norm_num), by simp [BraidClosure.mkR3]⟩
              · dsimp only [det3Vec]; simp only [hMk0, hMk1, hMk2]; norm_num
              · dsimp only [det2D]; norm_num
              · intro w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
                let p₀ := w₀ • ((1 : ℝ), (-1 : ℝ)) + w₁ • ((2 : ℝ), (-2 : ℝ)) + w₂ • ((2 : ℝ), (2 : ℝ))
                have hp_s : p₀ ∈ D_side 0 := by
                  dsimp [D_side, p₀]
                  exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
                refine ⟨hp_s, ?_⟩
                dsimp only [eastInvSide]
                have hmax_l : max ((p₀.2 + p₀.1) / 2 - 1) (p₀.2 - p₀.1 + 1) = (p₀.2 + p₀.1) / 2 - 1 :=
                  max_eq_left (by dsimp [p₀]; linarith)
                rw [hmax_l]
                ext i; fin_cases i <;> simp [p₀, BraidClosure.mkR3] <;> linarith
            · refine ⟨⟨0, 1, Or.inl rfl, ?_⟩, ?_, ?_, ?_⟩
              · rintro u (rfl | rfl | rfl) <;>
                  exact ⟨hCornerCube _ _ _ (by norm_num) (by norm_num) (by norm_num), by simp [BraidClosure.mkR3]⟩
              · dsimp only [det3Vec]; simp only [hMk0, hMk1, hMk2]; norm_num
              · dsimp only [det2D]; norm_num
              · intro w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
                let p₀ := w₀ • ((1 : ℝ), (-1 : ℝ)) + w₁ • ((2 : ℝ), (2 : ℝ)) + w₂ • ((1 : ℝ), (1 : ℝ))
                have hp_s : p₀ ∈ D_side 0 := by
                  dsimp [D_side, p₀]
                  exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
                refine ⟨hp_s, ?_⟩
                dsimp only [eastInvSide]
                have hmax_r : max ((p₀.2 + p₀.1) / 2 - 1) (p₀.2 - p₀.1 + 1) = p₀.2 - p₀.1 + 1 :=
                  max_eq_right (by dsimp [p₀]; linarith)
                rw [hmax_r]
                ext i; fin_cases i <;> simp [p₀, BraidClosure.mkR3] <;> linarith
          obtain ⟨hF0, hD3_0, hD2_0, hAff0⟩ := hBaseSide
          dsimp only [mapPair]
          refine ⟨hRotYIter_face k P₀.1 hF0, by rw [hRotYIter_det3]; exact hD3_0,
            by rw [hRot2DIter_det2]; exact hD2_0, ?_⟩
          intro w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
          obtain ⟨hp₀_s0, hp₀_eq⟩ := hAff0 w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
          let p₀ := w₀ • P₀.2.1 + w₁ • P₀.2.2.1 + w₂ • P₀.2.2.2
          have hp_rot : w₀ • (rot2D^[k]) P₀.2.1 + w₁ • (rot2D^[k]) P₀.2.2.1 +
              w₂ • (rot2D^[k]) P₀.2.2.2 = (rot2D^[k]) p₀ := (hRot2DIter_lin k w₀ w₁ w₂ _ _ _).symm
          have hp_sk : (rot2D^[k]) p₀ ∈ D_side k := by
            change 1 ≤ ((rot2DInv^[k]) ((rot2D^[k]) p₀)).1 ∧ _
            rw [hRot2DIter_li]; exact hp₀_s0
          have hp_sq : (rot2D^[k]) p₀ ∈ closedSquare2 3 := by
            rw [hSqUnion]
            interval_cases k
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hp_sk))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr hp_sk)))
            · exact Or.inl (Or.inl (Or.inr hp_sk))
            · exact Or.inl (Or.inr hp_sk)
          rw [hp_rot]
          refine ⟨hp_sq, ?_⟩
          rw [hEqOnSide k hk4 hp_sk]
          dsimp only [fSide]
          rw [hRot2DIter_li, hp₀_eq, hRotYIter_lin]
      · 
        rw [List.mem_flatMap] at hTopAll
        obtain ⟨k, hk_list, hPk⟩ := hTopAll
        have hk4 : k < 4 := by simp at hk_list; omega
        rw [List.mem_map] at hPk
        obtain ⟨P₀, hP₀, rfl⟩ := hPk
        let a' := ak k; let c' := ck k
        have ha' : |a'| + η' < 1 := (hPuncMargins k).1
        have hc' : |c'| + η' < 1 := (hPuncMargins k).2
        have h1a_pos : 0 < 1 - a' - η' := by linarith [le_abs_self a']
        have hRimSE : BraidClosure.mkR3 (a' + η') 1 (c' - η') ∈ closedCube3 1 :=
          hCornerCube _ _ _ (abs_le.mpr ⟨by linarith [neg_le_abs a'], by linarith [le_abs_self a']⟩)
            (by norm_num) (abs_le.mpr ⟨by linarith [neg_le_abs c'], by linarith [le_abs_self c']⟩)
        have hRimNE : BraidClosure.mkR3 (a' + η') 1 (c' + η') ∈ closedCube3 1 :=
          hCornerCube _ _ _ (abs_le.mpr ⟨by linarith [neg_le_abs a'], by linarith [le_abs_self a']⟩)
            (by norm_num) (abs_le.mpr ⟨by linarith [neg_le_abs c'], by linarith [le_abs_self c']⟩)
        have hBaseTop :
            (∃ (k_f : Fin 3) (s_f : ℝ), (s_f = 1 ∨ s_f = -1) ∧
              ∀ u ∈ ({P₀.1.1, P₀.1.2.1, P₀.1.2.2} : Set R3), u ∈ closedCube3 1 ∧ u k_f = s_f) ∧
            0 < det3Vec P₀.1.1 P₀.1.2.1 P₀.1.2.2 ∧
            0 < det2D (P₀.2.2.1 - P₀.2.1) (P₀.2.2.2 - P₀.2.1) ∧
            (∀ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
              let p₀ := w₀ • P₀.2.1 + w₁ • P₀.2.2.1 + w₂ • P₀.2.2.2
              p₀ ∈ D_top 0 ∧ eastInvTop a' c' p₀ = w₀ • P₀.1.1 + w₁ • P₀.1.2.1 + w₂ • P₀.1.2.2) := by
          dsimp only [eastTopQuad, quadTris] at hP₀
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hP₀
          rcases hP₀ with rfl | rfl
          · refine ⟨⟨1, 1, Or.inl rfl, ?_⟩, ?_, ?_, ?_⟩
            · rintro u (rfl | rfl | rfl)
              · exact ⟨hCornerCube _ _ _ (by norm_num) (by norm_num) (by norm_num), by simp [BraidClosure.mkR3]⟩
              · exact ⟨hRimSE, by simp [BraidClosure.mkR3]⟩
              · exact ⟨hRimNE, by simp [BraidClosure.mkR3]⟩
            · have hd : det3Vec (BraidClosure.mkR3 1 1 (-1)) (BraidClosure.mkR3 (a' + η') 1 (c' - η'))
                  (BraidClosure.mkR3 (a' + η') 1 (c' + η')) = 2 * η' * (1 - a' - η') := by
                dsimp only [det3Vec]; simp only [hMk0, hMk1, hMk2]; ring
              rw [hd]; nlinarith
            · dsimp only [det2D]; norm_num
            · intro w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
              let p₀ := w₀ • ((2 : ℝ), (-2 : ℝ)) + w₁ • ((3 : ℝ), (-3 : ℝ)) + w₂ • ((3 : ℝ), (3 : ℝ))
              have hp_t : p₀ ∈ D_top 0 := by
                dsimp [D_top, p₀]
                exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
              refine ⟨hp_t, ?_⟩
              dsimp only [eastInvTop]
              have hmax_l : max (-(3 - p₀.1) + (p₀.1 - 2) * (c' - η') + (η' / 3) * (p₀.2 + p₀.1))
                  ((3 - p₀.1) + (p₀.1 - 2) * (c' + η') + (1 / 2 : ℝ) * (p₀.2 - p₀.1)) =
                  -(3 - p₀.1) + (p₀.1 - 2) * (c' - η') + (η' / 3) * (p₀.2 + p₀.1) := by
                refine max_eq_left ?_
                have hdiff : (-(3 - p₀.1) + (p₀.1 - 2) * (c' - η') + (η' / 3) * (p₀.2 + p₀.1)) -
                    ((3 - p₀.1) + (p₀.1 - 2) * (c' + η') + (1 / 2 : ℝ) * (p₀.2 - p₀.1)) =
                    (1 / 2 - η' / 3) * (5 * p₀.1 - 12 - p₀.2) := by ring
                have hle5 : p₀.2 ≤ 5 * p₀.1 - 12 := by dsimp [p₀]; linarith
                nlinarith [hdiff, hle5]
              rw [hmax_l]
              ext i; fin_cases i <;> simp [p₀, BraidClosure.mkR3] <;>
                (have h0 : w₀ = 1 - w₁ - w₂ := by linarith
                 rw [h0]; ring)
          · refine ⟨⟨1, 1, Or.inl rfl, ?_⟩, ?_, ?_, ?_⟩
            · rintro u (rfl | rfl | rfl)
              · exact ⟨hCornerCube _ _ _ (by norm_num) (by norm_num) (by norm_num), by simp [BraidClosure.mkR3]⟩
              · exact ⟨hRimNE, by simp [BraidClosure.mkR3]⟩
              · exact ⟨hCornerCube _ _ _ (by norm_num) (by norm_num) (by norm_num), by simp [BraidClosure.mkR3]⟩
            · have hd : det3Vec (BraidClosure.mkR3 1 1 (-1)) (BraidClosure.mkR3 (a' + η') 1 (c' + η'))
                  (BraidClosure.mkR3 1 1 1) = 2 * (1 - a' - η') := by
                dsimp only [det3Vec]; simp only [hMk0, hMk1, hMk2]; ring
              rw [hd]; linarith
            · dsimp only [det2D]; norm_num
            · intro w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
              let p₀ := w₀ • ((2 : ℝ), (-2 : ℝ)) + w₁ • ((3 : ℝ), (3 : ℝ)) + w₂ • ((2 : ℝ), (2 : ℝ))
              have hp_t : p₀ ∈ D_top 0 := by
                dsimp [D_top, p₀]
                exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
              refine ⟨hp_t, ?_⟩
              dsimp only [eastInvTop]
              have hmax_r : max (-(3 - p₀.1) + (p₀.1 - 2) * (c' - η') + (η' / 3) * (p₀.2 + p₀.1))
                  ((3 - p₀.1) + (p₀.1 - 2) * (c' + η') + (1 / 2 : ℝ) * (p₀.2 - p₀.1)) =
                  (3 - p₀.1) + (p₀.1 - 2) * (c' + η') + (1 / 2 : ℝ) * (p₀.2 - p₀.1) := by
                refine max_eq_right ?_
                have hdiff : ((3 - p₀.1) + (p₀.1 - 2) * (c' + η') + (1 / 2 : ℝ) * (p₀.2 - p₀.1)) -
                    (-(3 - p₀.1) + (p₀.1 - 2) * (c' - η') + (η' / 3) * (p₀.2 + p₀.1)) =
                    (1 / 2 - η' / 3) * (p₀.2 - (5 * p₀.1 - 12)) := by ring
                have hge5 : 5 * p₀.1 - 12 ≤ p₀.2 := by dsimp [p₀]; linarith
                nlinarith [hdiff, hge5]
              rw [hmax_r]
              ext i; fin_cases i <;> simp [p₀, BraidClosure.mkR3] <;>
                (have h0 : w₀ = 1 - w₁ - w₂ := by linarith
                 rw [h0]; ring)
        obtain ⟨hF0, hD3_0, hD2_0, hAff0⟩ := hBaseTop
        dsimp only [mapPair]
        refine ⟨hRotYIter_face k P₀.1 hF0, by rw [hRotYIter_det3]; exact hD3_0,
          by rw [hRot2DIter_det2]; exact hD2_0, ?_⟩
        intro w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
        obtain ⟨hp₀_t0, hp₀_eq⟩ := hAff0 w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
        let p₀ := w₀ • P₀.2.1 + w₁ • P₀.2.2.1 + w₂ • P₀.2.2.2
        have hp_rot : w₀ • (rot2D^[k]) P₀.2.1 + w₁ • (rot2D^[k]) P₀.2.2.1 +
            w₂ • (rot2D^[k]) P₀.2.2.2 = (rot2D^[k]) p₀ := (hRot2DIter_lin k w₀ w₁ w₂ _ _ _).symm
        have hp_tk : (rot2D^[k]) p₀ ∈ D_top k := by
          change 2 ≤ ((rot2DInv^[k]) ((rot2D^[k]) p₀)).1 ∧ _
          rw [hRot2DIter_li]; exact hp₀_t0
        have hp_sq : (rot2D^[k]) p₀ ∈ closedSquare2 3 := by
          rw [hSqUnion]
          interval_cases k
          · exact Or.inr (Or.inl (Or.inl (Or.inl hp_tk)))
          · exact Or.inr (Or.inl (Or.inl (Or.inr hp_tk)))
          · exact Or.inr (Or.inl (Or.inr hp_tk))
          · exact Or.inr (Or.inr hp_tk)
        rw [hp_rot]
        refine ⟨hp_sq, ?_⟩
        rw [hEqOnTop k hk4 hp_tk]
        dsimp only [fTop]
        rw [hRot2DIter_li, hp₀_eq, hRotYIter_lin]

    
    have hSqCover2D : ∀ p ∈ closedSquare2 3,
        ∃ P ∈ pairs18, ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          p = w₀ • P.2.1 + w₁ • P.2.2.1 + w₂ • P.2.2.2 := by
      intro p hp
      rw [hSqUnion] at hp
      have hSide2D : ∀ k : ℕ, k ∈ ([0, 1, 2, 3] : List ℕ) → p ∈ D_side k →
          ∃ P ∈ pairs18, ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
            p = w₀ • P.2.1 + w₁ • P.2.2.1 + w₂ • P.2.2.2 := by
        intro k hk_mem hpk
        let q := (rot2DInv^[k]) p
        rcases hpk with ⟨hU1, hU2, hVabs⟩
        rcases abs_le.mp hVabs with ⟨hVlo, hVhi⟩
        have hSub : ∀ P₀ ∈ eastSideQuad, mapPair k P₀ ∈ pairs18 := fun P₀ hP₀ =>
          List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
            (List.mem_flatMap.mpr ⟨k, hk_mem, List.mem_map.mpr ⟨P₀, hP₀, rfl⟩⟩))))
        rcases le_total q.2 (3 * q.1 - 4) with hle | hge
        · refine ⟨mapPair k ((BraidClosure.mkR3 1 (-1) (-1), BraidClosure.mkR3 1 1 (-1), BraidClosure.mkR3 1 1 1), ((1, -1), (2, -2), (2, 2))),
            hSub _ (by simp [eastSideQuad, quadTris]),
            2 - q.1, (3 * q.1 - q.2 - 4) / 4, (q.2 + q.1) / 4,
            by linarith, by linarith, by linarith, by ring, ?_⟩
          dsimp only [mapPair]; rw [← hRot2DIter_lin]
          have hq_eq : q = (2 - q.1) • ((1 : ℝ), (-1 : ℝ)) +
              ((3 * q.1 - q.2 - 4) / 4) • ((2 : ℝ), (-2 : ℝ)) +
              ((q.2 + q.1) / 4) • ((2 : ℝ), (2 : ℝ)) := by ext <;> dsimp <;> ring
          rw [← hq_eq]; exact (hRot2DIter_ri k p).symm
        · refine ⟨mapPair k ((BraidClosure.mkR3 1 (-1) (-1), BraidClosure.mkR3 1 1 1, BraidClosure.mkR3 1 (-1) 1), ((1, -1), (2, 2), (1, 1))),
            hSub _ (by simp [eastSideQuad, quadTris]),
            (q.1 - q.2) / 2, q.1 - 1, (q.2 - 3 * q.1 + 4) / 2,
            by linarith, by linarith, by linarith, by ring, ?_⟩
          dsimp only [mapPair]; rw [← hRot2DIter_lin]
          have hq_eq : q = ((q.1 - q.2) / 2) • ((1 : ℝ), (-1 : ℝ)) +
              (q.1 - 1) • ((2 : ℝ), (2 : ℝ)) +
              ((q.2 - 3 * q.1 + 4) / 2) • ((1 : ℝ), (1 : ℝ)) := by ext <;> dsimp <;> ring
          rw [← hq_eq]; exact (hRot2DIter_ri k p).symm
      have hTop2D : ∀ k : ℕ, k ∈ ([0, 1, 2, 3] : List ℕ) → p ∈ D_top k →
          ∃ P ∈ pairs18, ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
            p = w₀ • P.2.1 + w₁ • P.2.2.1 + w₂ • P.2.2.2 := by
        intro k hk_mem hpk
        let q := (rot2DInv^[k]) p
        rcases hpk with ⟨hU2, hU3, hVabs⟩
        rcases abs_le.mp hVabs with ⟨hVlo, hVhi⟩
        have hSub : ∀ P₀ ∈ eastTopQuad (ak k) (ck k), mapPair k P₀ ∈ pairs18 := fun P₀ hP₀ =>
          List.mem_append.mpr (Or.inr
            (List.mem_flatMap.mpr ⟨k, hk_mem, List.mem_map.mpr ⟨P₀, hP₀, rfl⟩⟩))
        rcases le_total q.2 (5 * q.1 - 12) with hle | hge
        · refine ⟨mapPair k ((BraidClosure.mkR3 1 1 (-1), BraidClosure.mkR3 (ak k + η') 1 (ck k - η'), BraidClosure.mkR3 (ak k + η') 1 (ck k + η')),
              ((2, -2), (3, -3), (3, 3))),
            hSub _ (by simp [eastTopQuad, quadTris]),
            3 - q.1, (5 * q.1 - q.2 - 12) / 6, (q.2 + q.1) / 6,
            by linarith, by linarith, by linarith, by ring, ?_⟩
          dsimp only [mapPair]; rw [← hRot2DIter_lin]
          have hq_eq : q = (3 - q.1) • ((2 : ℝ), (-2 : ℝ)) +
              ((5 * q.1 - q.2 - 12) / 6) • ((3 : ℝ), (-3 : ℝ)) +
              ((q.2 + q.1) / 6) • ((3 : ℝ), (3 : ℝ)) := by ext <;> dsimp <;> ring
          rw [← hq_eq]; exact (hRot2DIter_ri k p).symm
        · refine ⟨mapPair k ((BraidClosure.mkR3 1 1 (-1), BraidClosure.mkR3 (ak k + η') 1 (ck k + η'), BraidClosure.mkR3 1 1 1),
              ((2, -2), (3, 3), (2, 2))),
            hSub _ (by simp [eastTopQuad, quadTris]),
            (q.1 - q.2) / 4, q.1 - 2, (q.2 - 5 * q.1 + 12) / 4,
            by linarith, by linarith, by linarith, by ring, ?_⟩
          dsimp only [mapPair]; rw [← hRot2DIter_lin]
          have hq_eq : q = ((q.1 - q.2) / 4) • ((2 : ℝ), (-2 : ℝ)) +
              (q.1 - 2) • ((3 : ℝ), (3 : ℝ)) +
              ((q.2 - 5 * q.1 + 12) / 4) • ((2 : ℝ), (2 : ℝ)) := by ext <;> dsimp <;> ring
          rw [← hq_eq]; exact (hRot2DIter_ri k p).symm
      rcases hp with (((((hb | hs0) | hs1) | hs2) | hs3) | (((ht0 | ht1) | ht2) | ht3))
      · rcases abs_le.mp hb.1 with ⟨hx_lo, hx_hi⟩
        rcases abs_le.mp hb.2 with ⟨hz_lo, hz_hi⟩
        rcases le_total p.2 p.1 with hle | hge
        · refine ⟨((BraidClosure.mkR3 (-1) (-1) (-1), BraidClosure.mkR3 1 (-1) (-1), BraidClosure.mkR3 1 (-1) 1), ((-1, -1), (1, -1), (1, 1))),
            List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (by simp [botQuad, quadTris])))),
            (1 - p.1) / 2, (p.1 - p.2) / 2, (1 + p.2) / 2,
            by linarith, by linarith, by linarith, by ring, ?_⟩
          ext <;> dsimp <;> ring
        · refine ⟨((BraidClosure.mkR3 (-1) (-1) (-1), BraidClosure.mkR3 1 (-1) 1, BraidClosure.mkR3 (-1) (-1) 1), ((-1, -1), (1, 1), (-1, 1))),
            List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (by simp [botQuad, quadTris])))),
            (1 - p.2) / 2, (1 + p.1) / 2, (p.2 - p.1) / 2,
            by linarith, by linarith, by linarith, by ring, ?_⟩
          ext <;> dsimp <;> ring
      · exact hSide2D 0 (by simp) hs0
      · exact hSide2D 1 (by simp) hs1
      · exact hSide2D 2 (by simp) hs2
      · exact hSide2D 3 (by simp) hs3
      · exact hTop2D 0 (by simp) ht0
      · exact hTop2D 1 (by simp) ht1
      · exact hTop2D 2 (by simp) ht2
      · exact hTop2D 3 (by simp) ht3

    refine ⟨pi0, pi0Inv, pairs18, hContFwd, hContInv, hMapsFwd, hMapsInv, hInvRight, hInvLeft, ?_, ?_⟩
    · intro q hq
      obtain ⟨p, hp_sq, rfl⟩ := hSurjInv q hq
      obtain ⟨P, hP_mem, w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩ := hSqCover2D p hp_sq
      obtain ⟨_, _, _, hAff⟩ := hPairProps18 P hP_mem
      refine ⟨P, hP_mem, ?_⟩
      rw [(hAff w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum).2]
      exact (hHull3 P.1.1 P.1.2.1 P.1.2.2 _).mpr ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
    · intro P hP
      obtain ⟨hFace, hD3, hD2, hAff⟩ := hPairProps18 P hP
      refine ⟨hFace, hD3, hD2, ?_⟩
      intro w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
      obtain ⟨hp_sq, hp_eq⟩ := hAff w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
      refine ⟨hp_eq ▸ hMapsInv hp_sq, ?_⟩
      rw [← hp_eq]
      exact hInvLeft _ hp_sq

  
  
  
  intro ρ i₀ σ₀ q_center η hρ hσ₀ hq_bdry hq_face hη hη_margin
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
  have hρ_inv_pos : 0 < ρ⁻¹ := inv_pos.mpr hρ
  have hρ_inv_nonneg : 0 ≤ ρ⁻¹ := le_of_lt hρ_inv_pos
  have hσ_sq : σ₀ * σ₀ = 1 := by rcases hσ₀ with rfl | rfl <;> norm_num
  have hσ_sq2 : σ₀ ^ 2 = 1 := by rcases hσ₀ with rfl | rfl <;> norm_num
  have hσ_abs : |σ₀| = 1 := by rcases hσ₀ with rfl | rfl <;> norm_num
  have hFin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide

  let LFwdLin : R3 →ₗ[ℝ] R3 := {
    toFun := fun z =>
      if i₀.val = 1 then
        BraidClosure.mkR3 (σ₀ * ρ⁻¹ * z 0) (σ₀ * ρ⁻¹ * z 1) (ρ⁻¹ * z 2)
      else if i₀.val = 0 then
        BraidClosure.mkR3 (-σ₀ * ρ⁻¹ * z 1) (σ₀ * ρ⁻¹ * z 0) (ρ⁻¹ * z 2)
      else
        BraidClosure.mkR3 (ρ⁻¹ * z 0) (σ₀ * ρ⁻¹ * z 2) (-σ₀ * ρ⁻¹ * z 1)
    map_add' := fun x y => by
      rcases hFin3 i₀ with h | h | h <;> subst h <;>
        ext k <;> rcases hFin3 k with rfl | rfl | rfl <;> simp [BraidClosure.mkR3] <;> ring
    map_smul' := fun r x => by
      rcases hFin3 i₀ with h | h | h <;> subst h <;>
        ext k <;> rcases hFin3 k with rfl | rfl | rfl <;> simp [BraidClosure.mkR3] <;> ring
  }
  let LInvLin : R3 →ₗ[ℝ] R3 := {
    toFun := fun u =>
      if i₀.val = 1 then
        BraidClosure.mkR3 (σ₀ * ρ * u 0) (σ₀ * ρ * u 1) (ρ * u 2)
      else if i₀.val = 0 then
        BraidClosure.mkR3 (σ₀ * ρ * u 1) (-σ₀ * ρ * u 0) (ρ * u 2)
      else
        BraidClosure.mkR3 (ρ * u 0) (-σ₀ * ρ * u 2) (σ₀ * ρ * u 1)
    map_add' := fun x y => by
      rcases hFin3 i₀ with h | h | h <;> subst h <;>
        ext k <;> rcases hFin3 k with rfl | rfl | rfl <;> simp [BraidClosure.mkR3] <;> ring
    map_smul' := fun r x => by
      rcases hFin3 i₀ with h | h | h <;> subst h <;>
        ext k <;> rcases hFin3 k with rfl | rfl | rfl <;> simp [BraidClosure.mkR3] <;> ring
  }

  have hLFwd_0 : i₀ = 0 → ∀ z : R3, LFwdLin z = BraidClosure.mkR3 (-σ₀ * ρ⁻¹ * z 1) (σ₀ * ρ⁻¹ * z 0) (ρ⁻¹ * z 2) := by
    rintro rfl z; rfl
  have hLFwd_1 : i₀ = 1 → ∀ z : R3, LFwdLin z = BraidClosure.mkR3 (σ₀ * ρ⁻¹ * z 0) (σ₀ * ρ⁻¹ * z 1) (ρ⁻¹ * z 2) := by
    rintro rfl z; rfl
  have hLFwd_2 : i₀ = 2 → ∀ z : R3, LFwdLin z = BraidClosure.mkR3 (ρ⁻¹ * z 0) (σ₀ * ρ⁻¹ * z 2) (-σ₀ * ρ⁻¹ * z 1) := by
    rintro rfl z; rfl
  have hLInv_0 : i₀ = 0 → ∀ u : R3, LInvLin u = BraidClosure.mkR3 (σ₀ * ρ * u 1) (-σ₀ * ρ * u 0) (ρ * u 2) := by
    rintro rfl u; rfl
  have hLInv_1 : i₀ = 1 → ∀ u : R3, LInvLin u = BraidClosure.mkR3 (σ₀ * ρ * u 0) (σ₀ * ρ * u 1) (ρ * u 2) := by
    rintro rfl u; rfl
  have hLInv_2 : i₀ = 2 → ∀ u : R3, LInvLin u = BraidClosure.mkR3 (ρ * u 0) (-σ₀ * ρ * u 2) (σ₀ * ρ * u 1) := by
    rintro rfl u; rfl

  have hL_li : ∀ z : R3, LInvLin (LFwdLin z) = z := by
    intro z
    rcases hFin3 i₀ with hi | hi | hi
    · rw [hLFwd_0 hi, hLInv_0 hi]; ext k; rcases hFin3 k with rfl | rfl | rfl <;>
        simp only [hMk0, hMk1, hMk2] <;> field_simp [hρ_ne] <;> simp [hσ_sq2]
    · rw [hLFwd_1 hi, hLInv_1 hi]; ext k; rcases hFin3 k with rfl | rfl | rfl <;>
        simp only [hMk0, hMk1, hMk2] <;> field_simp [hρ_ne] <;> simp [hσ_sq2]
    · rw [hLFwd_2 hi, hLInv_2 hi]; ext k; rcases hFin3 k with rfl | rfl | rfl <;>
        simp only [hMk0, hMk1, hMk2] <;> field_simp [hρ_ne] <;> simp [hσ_sq2]
  have hL_ri : ∀ u : R3, LFwdLin (LInvLin u) = u := by
    intro u
    rcases hFin3 i₀ with hi | hi | hi
    · rw [hLInv_0 hi, hLFwd_0 hi]; ext k; rcases hFin3 k with rfl | rfl | rfl <;>
        simp only [hMk0, hMk1, hMk2] <;> field_simp [hρ_ne] <;> simp [hσ_sq2]
    · rw [hLInv_1 hi, hLFwd_1 hi]; ext k; rcases hFin3 k with rfl | rfl | rfl <;>
        simp only [hMk0, hMk1, hMk2] <;> field_simp [hρ_ne] <;> simp [hσ_sq2]
    · rw [hLInv_2 hi, hLFwd_2 hi]; ext k; rcases hFin3 k with rfl | rfl | rfl <;>
        simp only [hMk0, hMk1, hMk2] <;> field_simp [hρ_ne] <;> simp [hσ_sq2]
  have hL_norm : ∀ z : R3, cubeNorm3 (LFwdLin z) = ρ⁻¹ * cubeNorm3 z := by
    intro z
    have habs_s : ∀ t : ℝ, |σ₀ * ρ⁻¹ * t| = ρ⁻¹ * |t| := fun t => by
      rw [ mul_assoc, abs_mul, hσ_abs, one_mul, abs_mul, abs_of_pos hρ_inv_pos ]
    have habs_ns : ∀ t : ℝ, |-σ₀ * ρ⁻¹ * t| = ρ⁻¹ * |t| := fun t => by
      rw [ show -σ₀ * ρ⁻¹ * t = -(σ₀ * ρ⁻¹ * t) by ring, abs_neg, habs_s ]
    have habs_r : ∀ t : ℝ, |ρ⁻¹ * t| = ρ⁻¹ * |t| := fun t => by
      rw [ abs_mul, abs_of_pos hρ_inv_pos ]
    rcases hFin3 i₀ with hi | hi | hi
    · rw [hLFwd_0 hi]; dsimp only [cubeNorm3]
      rw [hMk0, hMk1, hMk2, habs_ns, habs_s, habs_r, max_comm (ρ⁻¹ * |z 1|),
          ← mul_max_of_nonneg _ _ hρ_inv_nonneg, ← mul_max_of_nonneg _ _ hρ_inv_nonneg]
    · rw [hLFwd_1 hi]; dsimp only [cubeNorm3]
      rw [hMk0, hMk1, hMk2, habs_s, habs_s, habs_r,
          ← mul_max_of_nonneg _ _ hρ_inv_nonneg, ← mul_max_of_nonneg _ _ hρ_inv_nonneg]
    · rw [hLFwd_2 hi]; dsimp only [cubeNorm3]
      rw [hMk0, hMk1, hMk2, habs_r, habs_s, habs_ns,
          ← mul_max_of_nonneg _ _ hρ_inv_nonneg, ← mul_max_of_nonneg _ _ hρ_inv_nonneg]
      congr 1
      exact le_antisymm
        (max_le (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
          (le_trans (le_max_right _ _) (le_max_left _ _)))
        (max_le (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
          (le_trans (le_max_right _ _) (le_max_left _ _)))

  have hL_proj : ∀ z : R3, LFwdLin (cubeSphereProj ρ z) = cubeSphereProj 1 (LFwdLin z) := by
    intro z
    dsimp only [cubeSphereProj]
    rw [map_smul, hL_norm z]
    by_cases hz : cubeNorm3 z = 0
    · simp [hz]
    · congr 1
      field_simp [hρ_ne, hz]

  have hL_det3 : ∀ u v w : R3,
      det3Vec (LFwdLin u) (LFwdLin v) (LFwdLin w) = (ρ⁻¹) ^ 3 * det3Vec u v w := by
    intro u v w
    rcases hFin3 i₀ with hi | hi | hi
    · rw [hLFwd_0 hi, hLFwd_0 hi, hLFwd_0 hi]
      dsimp only [det3Vec]; simp only [hMk0, hMk1, hMk2]
      calc _ = (σ₀ * σ₀) * ((ρ⁻¹) ^ 3 * (u 0 * (v 1 * w 2 - v 2 * w 1) -
               u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0))) := by ring
        _ = _ := by rw [hσ_sq, one_mul]
    · rw [hLFwd_1 hi, hLFwd_1 hi, hLFwd_1 hi]
      dsimp only [det3Vec]; simp only [hMk0, hMk1, hMk2]
      calc _ = (σ₀ * σ₀) * ((ρ⁻¹) ^ 3 * (u 0 * (v 1 * w 2 - v 2 * w 1) -
               u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0))) := by ring
        _ = _ := by rw [hσ_sq, one_mul]
    · rw [hLFwd_2 hi, hLFwd_2 hi, hLFwd_2 hi]
      dsimp only [det3Vec]; simp only [hMk0, hMk1, hMk2]
      calc _ = (σ₀ * σ₀) * ((ρ⁻¹) ^ 3 * (u 0 * (v 1 * w 2 - v 2 * w 1) -
               u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0))) := by ring
        _ = _ := by rw [hσ_sq, one_mul]

  have hL_adj : ∀ n v : R3, inner ℝ (LInvLin n) v = ρ ^ 2 * inner ℝ n (LFwdLin v) := by
    intro n v
    rw [hInner3, hInner3]
    rcases hFin3 i₀ with hi | hi | hi
    · rw [hLInv_0 hi, hLFwd_0 hi]; simp only [hMk0, hMk1, hMk2]; field_simp [hρ_ne]; ring
    · rw [hLInv_1 hi, hLFwd_1 hi]; simp only [hMk0, hMk1, hMk2]; field_simp [hρ_ne]
    · rw [hLInv_2 hi, hLFwd_2 hi]; simp only [hMk0, hMk1, hMk2]; field_simp [hρ_ne]; ring

  let a := (LFwdLin q_center) 0
  let c := (LFwdLin q_center) 2
  let η' := η / ρ
  have hη'_pos : 0 < η' := div_pos hη hρ
  have hqc_1 : (LFwdLin q_center) 1 = 1 := by
    rcases hFin3 i₀ with hi | hi | hi
    · rw [hLFwd_0 hi, hMk1, ← hi, hq_face]; field_simp [hρ_ne]; exact hσ_sq2
    · rw [hLFwd_1 hi, hMk1, ← hi, hq_face]; field_simp [hρ_ne]; exact hσ_sq2
    · rw [hLFwd_2 hi, hMk1, ← hi, hq_face]; field_simp [hρ_ne]; exact hσ_sq2
  have ha_margin : |a| + η' < 1 := by
    dsimp only [a, η']
    rcases hFin3 i₀ with hi | hi | hi
    · have hm := hη_margin 1 (by rw [hi]; decide)
      rw [hLFwd_0 hi, hMk0, show -σ₀ * ρ⁻¹ * q_center 1 = -(σ₀ * (q_center 1 / ρ)) by ring,
          abs_neg, abs_mul, hσ_abs, one_mul, abs_div, abs_of_pos hρ, ← add_div, div_lt_one hρ]
      exact hm
    · have hm := hη_margin 0 (by rw [hi]; decide)
      rw [hLFwd_1 hi, hMk0, show σ₀ * ρ⁻¹ * q_center 0 = σ₀ * (q_center 0 / ρ) by ring,
          abs_mul, hσ_abs, one_mul, abs_div, abs_of_pos hρ, ← add_div, div_lt_one hρ]
      exact hm
    · have hm := hη_margin 0 (by rw [hi]; decide)
      rw [hLFwd_2 hi, hMk0, show ρ⁻¹ * q_center 0 = q_center 0 / ρ by ring,
          abs_div, abs_of_pos hρ, ← add_div, div_lt_one hρ]
      exact hm
  have hc_margin : |c| + η' < 1 := by
    dsimp only [c, η']
    rcases hFin3 i₀ with hi | hi | hi
    · have hm := hη_margin 2 (by rw [hi]; decide)
      rw [hLFwd_0 hi, hMk2, show ρ⁻¹ * q_center 2 = q_center 2 / ρ by ring,
          abs_div, abs_of_pos hρ, ← add_div, div_lt_one hρ]
      exact hm
    · have hm := hη_margin 2 (by rw [hi]; decide)
      rw [hLFwd_1 hi, hMk2, show ρ⁻¹ * q_center 2 = q_center 2 / ρ by ring,
          abs_div, abs_of_pos hρ, ← add_div, div_lt_one hρ]
      exact hm
    · have hm := hη_margin 1 (by rw [hi]; decide)
      rw [hLFwd_2 hi, hMk2, show -σ₀ * ρ⁻¹ * q_center 1 = -(σ₀ * (q_center 1 / ρ)) by ring,
          abs_neg, abs_mul, hσ_abs, one_mul, abs_div, abs_of_pos hρ, ← add_div, div_lt_one hρ]
      exact hm

  let S_dom := plCubeBdry ρ \ cubeFacePatchOpen ρ i₀ σ₀ q_center η
  have hDomIff : ∀ q : R3, LFwdLin q ∈ stdDomOf a c η' ↔ q ∈ S_dom := by
    intro q
    simp only [stdDomOf, S_dom, cubeFacePatchOpen, Set.mem_sdiff, Set.mem_ofPred_eq, hCubeBdryIff]
    have hnorm_iff : cubeNorm3 (LFwdLin q) = 1 ↔ cubeNorm3 q = ρ := by
      rw [hL_norm]; constructor <;> intro h
      · have this : ρ * (ρ⁻¹ * cubeNorm3 q) = ρ * 1 := by rw [h]
        field_simp [hρ_ne] at this; linarith
      · rw [h, inv_mul_cancel₀ hρ_ne]
    have hface_iff : (LFwdLin q) 1 = 1 * 1 ↔ q i₀ = σ₀ * ρ := by
      rcases hFin3 i₀ with hi | hi | hi
      · rw [hLFwd_0 hi, hMk1, mul_one, hi]; constructor <;> intro h
        · have := congrArg (σ₀ * ρ * ·) h; dsimp at this; field_simp [hρ_ne] at this
          have h2 : σ₀ ^ 2 * q 0 = σ₀ * ρ := by linarith
          rwa [hσ_sq2, one_mul] at h2
        · rw [h]; field_simp [hρ_ne]; exact hσ_sq2
      · rw [hLFwd_1 hi, hMk1, mul_one, hi]; constructor <;> intro h
        · have := congrArg (σ₀ * ρ * ·) h; dsimp at this; field_simp [hρ_ne] at this
          have h2 : σ₀ ^ 2 * q 1 = σ₀ * ρ := by linarith
          rwa [hσ_sq2, one_mul] at h2
        · rw [h]; field_simp [hρ_ne]; exact hσ_sq2
      · rw [hLFwd_2 hi, hMk1, mul_one, hi]; constructor <;> intro h
        · have := congrArg (σ₀ * ρ * ·) h; dsimp at this; field_simp [hρ_ne] at this
          have h2 : σ₀ ^ 2 * q 2 = σ₀ * ρ := by linarith
          rwa [hσ_sq2, one_mul] at h2
        · rw [h]; field_simp [hρ_ne]; exact hσ_sq2
    have hqc_mk : BraidClosure.mkR3 a 1 c = LFwdLin q_center := by
      dsimp only [a, c]; rw [← hqc_1]; exact hEtaR3 (LFwdLin q_center)
    have hpatch_iff : (∀ j : Fin 3, j ≠ 1 → |(LFwdLin q) j - (BraidClosure.mkR3 a 1 c) j| < η') ↔
        (∀ j : Fin 3, j ≠ i₀ → |q j - q_center j| < η) := by
      rw [hqc_mk]
      have hsub : ∀ j : Fin 3, (LFwdLin q) j - (LFwdLin q_center) j = (LFwdLin (q - q_center)) j :=
        fun j => by rw [map_sub]; rfl
      simp only [hsub, η']
      have hscale : ∀ t : ℝ, |σ₀ * ρ⁻¹ * t| < η / ρ ↔ |t| < η := fun t => by
        rw [show σ₀ * ρ⁻¹ * t = σ₀ * (t / ρ) by ring, abs_mul, hσ_abs, one_mul, abs_div, abs_of_pos hρ,
            div_lt_div_iff_of_pos_right hρ]
      have hnscale : ∀ t : ℝ, |-σ₀ * ρ⁻¹ * t| < η / ρ ↔ |t| < η := fun t => by
        rw [show -σ₀ * ρ⁻¹ * t = -(σ₀ * ρ⁻¹ * t) by ring, abs_neg, hscale]
      have hrscale : ∀ t : ℝ, |ρ⁻¹ * t| < η / ρ ↔ |t| < η := fun t => by
        rw [show ρ⁻¹ * t = t / ρ by ring, abs_div, abs_of_pos hρ, div_lt_div_iff_of_pos_right hρ]
      have hdiff0 : (q - q_center) 0 = q 0 - q_center 0 := rfl
      have hdiff1 : (q - q_center) 1 = q 1 - q_center 1 := rfl
      have hdiff2 : (q - q_center) 2 = q 2 - q_center 2 := rfl
      rcases hFin3 i₀ with hi | hi | hi
      · rw [hLFwd_0 hi, hi]
        constructor
        · intro h j hj
          rcases hFin3 j with rfl | rfl | rfl
          · exact absurd rfl hj
          · have h0 := h 0 (by decide); rw [hMk0, hnscale, hdiff1] at h0; exact h0
          · have h2 := h 2 (by decide); rw [hMk2, hrscale, hdiff2] at h2; exact h2
        · intro h j hj
          rcases hFin3 j with rfl | rfl | rfl
          · rw [hMk0, hnscale, hdiff1]; exact h 1 (by decide)
          · exact absurd rfl hj
          · rw [hMk2, hrscale, hdiff2]; exact h 2 (by decide)
      · rw [hLFwd_1 hi, hi]
        constructor
        · intro h j hj
          rcases hFin3 j with rfl | rfl | rfl
          · have h0 := h 0 (by decide); rw [hMk0, hscale, hdiff0] at h0; exact h0
          · exact absurd rfl hj
          · have h2 := h 2 (by decide); rw [hMk2, hrscale, hdiff2] at h2; exact h2
        · intro h j hj
          rcases hFin3 j with rfl | rfl | rfl
          · rw [hMk0, hscale, hdiff0]; exact h 0 (by decide)
          · exact absurd rfl hj
          · rw [hMk2, hrscale, hdiff2]; exact h 2 (by decide)
      · rw [hLFwd_2 hi, hi]
        constructor
        · intro h j hj
          rcases hFin3 j with rfl | rfl | rfl
          · have h0 := h 0 (by decide); rw [hMk0, hrscale, hdiff0] at h0; exact h0
          · have h2 := h 2 (by decide); rw [hMk2, hnscale, hdiff1] at h2; exact h2
          · exact absurd rfl hj
        · intro h j hj
          rcases hFin3 j with rfl | rfl | rfl
          · rw [hMk0, hrscale, hdiff0]; exact h 0 (by decide)
          · exact absurd rfl hj
          · rw [hMk2, hnscale, hdiff1]; exact h 1 (by decide)
    rw [hnorm_iff, hface_iff, hpatch_iff]

  obtain ⟨pi0, pi0Inv, pairs18, hCont_pi0, hCont_pi0inv, hMaps_pi0, hMaps_pi0inv,
    hInvR_pi0, hInvL_pi0, hCover18, hProps18⟩ := hStdChart a c η' hη'_pos ha_margin hc_margin

  let piChart : R3 → ℝ × ℝ := fun q => pi0 (LFwdLin q)
  let piInv : ℝ × ℝ → R3 := fun p => LInvLin (pi0Inv p)
  let conePlanes : List R3 :=
    (pairs18.flatMap (fun P =>
      [crossR3 P.1.2.1 P.1.2.2, crossR3 P.1.2.2 P.1.1, crossR3 P.1.1 P.1.2.1])).map LInvLin

  have hMaps_L : Set.MapsTo LFwdLin S_dom (stdDomOf a c η') := fun q hq => (hDomIff q).mpr hq
  have hMaps_Linv : Set.MapsTo LInvLin (stdDomOf a c η') S_dom := fun u hu =>
    (hDomIff (LInvLin u)).mp (by rwa [hL_ri u])

  refine ⟨piChart, piInv, conePlanes,
    hCont_pi0.comp LFwdLin.continuous_of_finiteDimensional.continuousOn hMaps_L,
    LInvLin.continuous_of_finiteDimensional.comp_continuousOn hCont_pi0inv,
    hMaps_pi0.comp hMaps_L,
    hMaps_Linv.comp hMaps_pi0inv,
    ?_, ?_, ?_⟩
  · intro q hq
    dsimp only [piChart, piInv]
    rw [hInvR_pi0 (LFwdLin q) (hMaps_L hq), hL_li q]
  · intro p hp
    dsimp only [piChart, piInv]
    rw [hL_ri (pi0Inv p), hInvL_pi0 p hp]
  · intro v₁ v₂ v₃ H hH_dom hH_sign
    let v₁' := LFwdLin v₁; let v₂' := LFwdLin v₂; let v₃' := LFwdLin v₃
    let H' := convexHull ℝ ({v₁', v₂', v₃'} : Set R3)
    have hH'_eq : H' = LFwdLin '' H := by
      dsimp only [H', H, v₁', v₂', v₃']
      rw [LFwdLin.image_convexHull]
      simp [Set.image_insert_eq]
    have hPosNorm' : ∀ v' ∈ H', 0 < cubeNorm3 v' := by
      rw [hH'_eq]
      rintro _ ⟨v, hv, rfl⟩
      rw [hL_norm]
      exact mul_pos hρ_inv_pos (hH_dom v hv).1
    let vc : R3 := (1 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂ + (1 / 3 : ℝ) • v₃
    have hvc_H : vc ∈ H :=
      (hHull3 v₁ v₂ v₃ vc).mpr ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
    have hLvc : (1 / 3 : ℝ) • v₁' + (1 / 3 : ℝ) • v₂' + (1 / 3 : ℝ) • v₃' = LFwdLin vc := by
      dsimp only [vc, v₁', v₂', v₃']
      rw [map_add, map_add, map_smul, map_smul, map_smul]
    have hCentS1 : cubeSphereProj 1 ((1 / 3 : ℝ) • v₁' + (1 / 3 : ℝ) • v₂' + (1 / 3 : ℝ) • v₃') ∈
        stdDomOf a c η' := by
      rw [hLvc, ← hL_proj vc]
      exact hMaps_L (hH_dom vc hvc_H).2
    obtain ⟨P, hP_mem, hCentTri⟩ := hCover18 _ hCentS1
    obtain ⟨⟨k_f, s_f, hsf, hFaceP⟩, hDet3P, hDet2P, hBaryP⟩ := hProps18 P hP_mem
    have hSignP : ∀ n ∈ ([crossR3 P.1.2.1 P.1.2.2, crossR3 P.1.2.2 P.1.1, crossR3 P.1.1 P.1.2.1] : List R3),
        (∀ v' ∈ H', inner ℝ n v' ≤ 0) ∨ (∀ v' ∈ H', 0 ≤ inner ℝ n v') := by
      intro n hn
      have hn_cone : LInvLin n ∈ conePlanes := by
        dsimp only [conePlanes]
        exact List.mem_map.mpr ⟨n, List.mem_flatMap.mpr ⟨P, hP_mem, hn⟩, rfl⟩
      have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ
      rcases hH_sign (LInvLin n) hn_cone with hneg | hpos
      · left
        rw [hH'_eq]
        rintro _ ⟨v, hv, rfl⟩
        have h := hneg v hv
        rw [hL_adj n v] at h
        nlinarith
      · right
        rw [hH'_eq]
        rintro _ ⟨v, hv, rfl⟩
        have h := hpos v hv
        rw [hL_adj n v] at h
        nlinarith
    obtain ⟨hHull_out, hAff_out, hDetPos_out, hDetNeg_out⟩ :=
      hSingleCone (stdDomOf a c η') pi0 P.1 P.2 k_f s_f hsf hFaceP hDet3P hDet2P hBaryP
        v₁' v₂' v₃' hPosNorm' hCentTri hSignP
    have hq1_eq : cubeSphereProj 1 v₁' = LFwdLin (cubeSphereProj ρ v₁) := (hL_proj v₁).symm
    have hq2_eq : cubeSphereProj 1 v₂' = LFwdLin (cubeSphereProj ρ v₂) := (hL_proj v₂).symm
    have hq3_eq : cubeSphereProj 1 v₃' = LFwdLin (cubeSphereProj ρ v₃) := (hL_proj v₃).symm
    have hp1_eq : pi0 (cubeSphereProj 1 v₁') = piChart (cubeSphereProj ρ v₁) := by rw [hq1_eq]
    have hp2_eq : pi0 (cubeSphereProj 1 v₂') = piChart (cubeSphereProj ρ v₂) := by rw [hq2_eq]
    have hp3_eq : pi0 (cubeSphereProj 1 v₃') = piChart (cubeSphereProj ρ v₃) := by rw [hq3_eq]
    have hImgEq : pi0 '' (cubeSphereProj 1 '' H') = piChart '' (cubeSphereProj ρ '' H) := by
      rw [hH'_eq, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp]
      refine Set.image_congr fun v _ => ?_
      change pi0 (cubeSphereProj 1 (LFwdLin v)) = pi0 (LFwdLin (cubeSphereProj ρ v))
      rw [hL_proj v]
    rw [hImgEq, hp1_eq, hp2_eq, hp3_eq] at hHull_out
    rw [hp1_eq, hp2_eq, hp3_eq] at hAff_out hDetPos_out hDetNeg_out
    have hρ_inv3_pos : 0 < (ρ⁻¹) ^ 3 := pow_pos hρ_inv_pos 3
    refine ⟨hHull_out, ?_, ?_, ?_⟩
    · intro α₁ α₂ α₃ hα₁ hα₂ hα₃ hα_sum
      obtain ⟨h_in1, h_map1⟩ := hAff_out α₁ α₂ α₃ hα₁ hα₂ hα₃ hα_sum
      have hL_comb : α₁ • cubeSphereProj 1 v₁' + α₂ • cubeSphereProj 1 v₂' +
          α₃ • cubeSphereProj 1 v₃' =
          LFwdLin (α₁ • cubeSphereProj ρ v₁ + α₂ • cubeSphereProj ρ v₂ + α₃ • cubeSphereProj ρ v₃) := by
        rw [hq1_eq, hq2_eq, hq3_eq, map_add, map_add, map_smul, map_smul, map_smul]
      rw [hL_comb] at h_in1 h_map1
      exact ⟨(hDomIff _).mp h_in1, h_map1⟩
    · intro hpos
      apply hDetPos_out
      dsimp only [v₁', v₂', v₃']
      rw [hL_det3]
      exact mul_pos hρ_inv3_pos hpos
    · intro hneg
      apply hDetNeg_out
      dsimp only [v₁', v₂', v₃']
      rw [hL_det3]
      exact mul_neg_of_pos_of_neg hρ_inv3_pos hneg


theorem zh_conformed_disk_2d_conformity_and_vertex_fans : ∀ (N_base : ℕ) (O_B : Set (Fin N_base → ℝ)) (K K₁ : ZHLoopMan3 N_base)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ)),
      IsZHConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      (∀ τ₁ ∈ dTris, ∀ τ₂ ∈ dTris, dTriFinset τ₁ = dTriFinset τ₂ → τ₁ = τ₂) ∧
      ∃ dStarVerts : Fin K₁.n → List (Fin K₁.n),
        ZHValidDiskStarFans K₁ DVerts qPos dTris dStarVerts ∧
        ∀ u ∈ DVerts,
          let zs := dStarVerts u
          (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
            ∀ τ ∈ dTris, u ∈ dTriFinset τ →
              ∃ k : Fin zs.length,
                dTriFinset τ = {u, zs[k.val]'k.isLt,
                  zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}) ∧
          (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
            ∀ τ ∈ dTris, u ∈ dTriFinset τ →
              ∃ k : ℕ, ∃ hk : k + 1 < zs.length,
                dTriFinset τ = {u, zs[k]'(by omega), zs[k + 1]'hk}) :=
by
  classical
  intro N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ hConf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    hSqTri, hInjQ, hDVerts, hDiskTris, _, _, _, _, _, hEdgeProp, _, _⟩ := hConf

  
  
  
  
  have hTriHull3_iff : ∀ (A B C p : ℝ × ℝ),
      p ∈ triHull2D (A, B, C) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          p = α • A + β • B + γ • C := by
    intro A B C p
    constructor
    · intro hp
      let S : Set (ℝ × ℝ) := {q | ∃ α β γ : ℝ,
        0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ q = α • A + β • B + γ • C}
      have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
      have hConv : Convex ℝ S := by
        rintro q₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsa, rfl⟩
          q₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsb, rfl⟩ s t hs ht hst
        refine ⟨s * a₀ + t * b₀, s * a₁ + t * b₁, s * a₂ + t * b₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        ext <;> simp <;> ring
      exact convexHull_min hSub hConv hp
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hVA : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hVB : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hVC : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hConvH : Convex ℝ (triHull2D (A, B, C)) := convex_convexHull ℝ _
      rcases eq_or_lt_of_le (add_nonneg hβ hγ) with hbg0 | hbg_pos
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        rw [hα1, hβ0, hγ0]
        simpa using hVA
      · have hne : β + γ ≠ 0 := ne_of_gt hbg_pos
        let q : ℝ × ℝ := (β / (β + γ)) • B + (γ / (β + γ)) • C
        have hq : q ∈ triHull2D (A, B, C) :=
          hConvH hVB hVC (div_nonneg hβ (le_of_lt hbg_pos))
            (div_nonneg hγ (le_of_lt hbg_pos)) (by field_simp [hne])
        have hcomb : α • A + (β + γ) • q ∈ triHull2D (A, B, C) :=
          hConvH hVA hq hα (le_of_lt hbg_pos) (by linarith)
        have hexp : α • A + (β + γ) • q = α • A + β • B + γ • C := by
          dsimp [q]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne,
            mul_div_cancel₀ _ hne, add_assoc]
        rwa [hexp] at hcomb

  have hTriClosed : ∀ A B C : ℝ × ℝ, IsClosed (triHull2D (A, B, C)) := by
    intro A B C
    let K_simp : Set (ℝ × (ℝ × ℝ)) :=
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) ∩
        {q | q.1 + q.2.1 + q.2.2 = 1}
    have hCompK : IsCompact K_simp :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
        (isClosed_eq ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
          (continuous_snd.comp continuous_snd)) continuous_const)
    let φ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q => q.1 • A + q.2.1 • B + q.2.2 • C
    have hContφ : Continuous φ :=
      ((continuous_fst.smul continuous_const).add
        ((continuous_fst.comp continuous_snd).smul continuous_const)).add
        ((continuous_snd.comp continuous_snd).smul continuous_const)
    have hEq : triHull2D (A, B, C) = φ '' K_simp := by
      ext p
      rw [hTriHull3_iff]
      constructor
      · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
        exact ⟨(α, (β, γ)), ⟨⟨⟨hα, by linarith⟩, ⟨hβ, by linarith⟩, ⟨hγ, by linarith⟩⟩, hsum⟩, rfl⟩
      · rintro ⟨⟨α, β, γ⟩, ⟨⟨⟨hα, _⟩, ⟨hβ, _⟩, ⟨hγ, _⟩⟩, hsum⟩, rfl⟩
        exact ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    rw [hEq]
    exact (hCompK.image hContφ).isClosed

  have hTriIntOfPos : ∀ (A B C : ℝ × ℝ), 0 < det2D (B - A) (C - A) →
      ∀ α β γ : ℝ, 0 < α → 0 < β → 0 < γ → α + β + γ = 1 →
        α • A + β • B + γ • C ∈ interior (triHull2D (A, B, C)) := by
    intro A B C hD α β γ hα hβ hγ hsum
    set D : ℝ := det2D (B - A) (C - A)
    have hD_ne : D ≠ 0 := ne_of_gt hD
    let β_fn : ℝ × ℝ → ℝ := fun p =>
      ((p.1 - A.1) * (C.2 - A.2) - (p.2 - A.2) * (C.1 - A.1)) / D
    let γ_fn : ℝ × ℝ → ℝ := fun p =>
      ((B.1 - A.1) * (p.2 - A.2) - (B.2 - A.2) * (p.1 - A.1)) / D
    let α_fn : ℝ × ℝ → ℝ := fun p => 1 - β_fn p - γ_fn p
    have hContβ : Continuous β_fn :=
      ((((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)).div_const D)
    have hContγ : Continuous γ_fn :=
      (((continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))).div_const D)
    have hContα : Continuous α_fn :=
      (continuous_const.sub hContβ).sub hContγ
    have hComb_fn : ∀ p : ℝ × ℝ, α_fn p • A + β_fn p • B + γ_fn p • C = p := by
      intro p
      ext <;> dsimp only [α_fn, β_fn, γ_fn] <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub] <;>
        field_simp [hD_ne] <;>
        dsimp only [D, det2D] <;>
        simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
    let U : Set (ℝ × ℝ) := {p | 0 < α_fn p ∧ 0 < β_fn p ∧ 0 < γ_fn p}
    have hOpenU : IsOpen U :=
      (isOpen_lt continuous_const hContα).inter
        ((isOpen_lt continuous_const hContβ).inter (isOpen_lt continuous_const hContγ))
    have hSubU : U ⊆ triHull2D (A, B, C) := by
      intro p ⟨h1, h2, h3⟩
      exact (hTriHull3_iff A B C p).mpr
        ⟨α_fn p, β_fn p, γ_fn p, le_of_lt h1, le_of_lt h2, le_of_lt h3,
          by dsimp [α_fn]; ring, (hComb_fn p).symm⟩
    have hα_eq : α = 1 - β - γ := by linarith
    set p₀ := α • A + β • B + γ • C
    have hβ0 : β_fn p₀ = β := by
      dsimp only [p₀, β_fn]
      rw [hα_eq]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      field_simp [hD_ne]
      dsimp only [D, det2D]
      simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have hγ0 : γ_fn p₀ = γ := by
      dsimp only [p₀, γ_fn]
      rw [hα_eq]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      field_simp [hD_ne]
      dsimp only [D, det2D]
      simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have hα0 : α_fn p₀ = α := by
      dsimp only [α_fn]
      rw [hβ0, hγ0]; linarith
    exact interior_maximal hSubU hOpenU ⟨by rwa [hα0], by rwa [hβ0], by rwa [hγ0]⟩

  have hHullOfFinsetEq : ∀ (τ : Fin K₁.n × Fin K₁.n × Fin K₁.n) (u w z : Fin K₁.n),
      dTriFinset τ = {u, w, z} →
      triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) = triHull2D (qPos u, qPos w, qPos z) := by
    intro τ u w z hset
    have hImg : (qPos '' (dTriFinset τ : Set (Fin K₁.n))) =
        (qPos '' (({u, w, z} : Finset (Fin K₁.n)) : Set (Fin K₁.n))) := by
      rw [hset]
    have hVertSet : ({qPos τ.1, qPos τ.2.1, qPos τ.2.2} : Set (ℝ × ℝ)) =
        {qPos u, qPos w, qPos z} := by
      simpa only [dTriFinset, Finset.coe_insert, Finset.coe_singleton,
        Set.image_insert_eq, Set.image_singleton] using hImg
    unfold triHull2D
    rw [hVertSet]

  have hIntUniq : ∀ τ₁ ∈ dTris, ∀ τ₂ ∈ dTris,
      (interior (triHull2D (qPos τ₁.1, qPos τ₁.2.1, qPos τ₁.2.2)) ∩
        interior (triHull2D (qPos τ₂.1, qPos τ₂.2.1, qPos τ₂.2.2))).Nonempty →
      τ₁ = τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂ hNe
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ₁
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ₂
    by_cases hij : i = j
    · subst hij; rfl
    · exfalso
      let mapL := dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2))
      have hiM : i < mapL.length := by simpa [mapL] using hi
      have hjM : j < mapL.length := by simpa [mapL] using hj
      have hDisj := hSqTri.2.1 ⟨i, hiM⟩ ⟨j, hjM⟩ (fun h => hij (Fin.mk.inj h))
      have hEq1 : mapL[i]'hiM = (qPos (dTris[i]'hi).1, qPos (dTris[i]'hi).2.1, qPos (dTris[i]'hi).2.2) := by
        simp [mapL]
      have hEq2 : mapL[j]'hjM = (qPos (dTris[j]'hj).1, qPos (dTris[j]'hj).2.1, qPos (dTris[j]'hj).2.2) := by
        simp [mapL]
      change Disjoint (interior (triHull2D (mapL[i]'hiM))) (interior (triHull2D (mapL[j]'hjM))) at hDisj
      rw [hEq1, hEq2] at hDisj
      exact Set.not_disjoint_iff_nonempty_inter.mpr hNe hDisj

  have hTriUniq : ∀ τ₁ ∈ dTris, ∀ τ₂ ∈ dTris, dTriFinset τ₁ = dTriFinset τ₂ → τ₁ = τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂ hEqSet
    have hHullEq : triHull2D (qPos τ₁.1, qPos τ₁.2.1, qPos τ₁.2.2) =
        triHull2D (qPos τ₂.1, qPos τ₂.2.1, qPos τ₂.2.2) :=
      hHullOfFinsetEq τ₁ τ₂.1 τ₂.2.1 τ₂.2.2 hEqSet
    have hDet1 : 0 < det2D (qPos τ₁.2.1 - qPos τ₁.1) (qPos τ₁.2.2 - qPos τ₁.1) :=
      hSqTri.1 _ (List.mem_map.mpr ⟨τ₁, hτ₁, rfl⟩)
    have hCentIn : (1 / 3 : ℝ) • qPos τ₁.1 + (1 / 3 : ℝ) • qPos τ₁.2.1 + (1 / 3 : ℝ) • qPos τ₁.2.2 ∈
        interior (triHull2D (qPos τ₁.1, qPos τ₁.2.1, qPos τ₁.2.2)) :=
      hTriIntOfPos _ _ _ hDet1 (1 / 3) (1 / 3) (1 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by ring)
    refine hIntUniq τ₁ hτ₁ τ₂ hτ₂ ⟨_, hCentIn, ?_⟩
    rwa [← hHullEq]

  have hTriBasic : ∀ τ ∈ dTris,
      0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) ∧
      τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2 ∧
      (dTriFinset τ).card = 3 ∧
      dTriFinset τ ⊆ DVerts := by
    intro τ hτ
    have hdet : 0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) :=
      hSqTri.1 _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
    have hab : τ.1 ≠ τ.2.1 := by
      intro h; rw [h] at hdet; simp [det2D] at hdet
    have hac : τ.1 ≠ τ.2.2 := by
      intro h; rw [h] at hdet; simp [det2D] at hdet
    have hbc : τ.2.1 ≠ τ.2.2 := by
      intro h; rw [h] at hdet; unfold det2D at hdet; linarith
    have hcard : (dTriFinset τ).card = 3 := by
      dsimp [dTriFinset]
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have hsub : dTriFinset τ ⊆ DVerts :=
      fun x hx => (hDVerts x).mpr ⟨τ, hτ, hx⟩
    exact ⟨hdet, hab, hac, hbc, hcard, hsub⟩

  have hThirdVert : ∀ τ ∈ dTris, ∀ u ∈ dTriFinset τ, ∀ w ∈ dTriFinset τ, u ≠ w →
      ∃ z ∈ DVerts, z ≠ u ∧ z ≠ w ∧ dTriFinset τ = {u, w, z} := by
    intro τ hτ u hu_τ w hw_τ huw
    obtain ⟨_, _, _, _, hcard3, hsubD⟩ := hTriBasic τ hτ
    have huw_sub : ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have huw_card : ({u, w} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair huw
    have hsdiff_card : (dTriFinset τ \ {u, w}).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card huw_sub
      omega
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hz_mem : z ∈ dTriFinset τ \ {u, w} := by rw [hz_eq]; simp
    obtain ⟨hz_τ, hz_not_uw⟩ := Finset.mem_sdiff.mp hz_mem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not_uw
    refine ⟨z, hsubD hz_τ, hz_not_uw.1, hz_not_uw.2, ?_⟩
    ext x
    constructor
    · intro hx
      by_cases hxuw : x ∈ ({u, w} : Finset (Fin K₁.n))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxuw ⊢
        rcases hxuw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hxs : x ∈ dTriFinset τ \ {u, w} := Finset.mem_sdiff.mpr ⟨hx, hxuw⟩
        rw [hz_eq, Finset.mem_singleton] at hxs
        simp [hxs]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption

  have hMidPerturb : ∀ τ ∈ dTris, ∀ u w z : Fin K₁.n,
      dTriFinset τ = {u, w, z} →
      0 < det2D (qPos w - qPos u) (qPos z - qPos u) →
      let v := qPos w - qPos u
      let n_L : ℝ × ℝ := (-v.2, v.1)
      let v_z := qPos z - qPos u
      let n_Lz : ℝ × ℝ := (-v_z.2, v_z.1)
      (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
        (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w + δ • n_L ∈
          interior (triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2))) ∧
      (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
        (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos z - δ • n_Lz ∈
          interior (triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2))) := by
    intro τ _ u w z hset hDet
    dsimp only
    rw [hHullOfFinsetEq τ u w z hset]
    set v := qPos w - qPos u
    set n_L : ℝ × ℝ := (-v.2, v.1)
    set v_z := qPos z - qPos u
    set n_Lz : ℝ × ℝ := (-v_z.2, v_z.1)
    set D := det2D v v_z
    have hD_ne : D ≠ 0 := ne_of_gt hDet
    refine ⟨?_, ?_⟩
    · have hv_sq : 0 < v.1 ^ 2 + v.2 ^ 2 := by
        by_contra hle
        have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
        have hv2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
        have hd0 : det2D v v_z = 0 := by unfold det2D; rw [hv1, hv2]; ring
        linarith
      let c₁ : ℝ := det2D n_L v_z / D
      let c₂ : ℝ := det2D v n_L / D
      have hc₂_pos : 0 < c₂ := by
        dsimp [c₂]
        have hvn : det2D v n_L = v.1 ^ 2 + v.2 ^ 2 := by dsimp [n_L, det2D]; ring
        rw [hvn]
        exact div_pos hv_sq hDet
      have hnL_eq : n_L = c₁ • v + c₂ • v_z := by
        ext <;> dsimp only [c₁, c₂, n_L] <;>
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          field_simp [hD_ne] <;>
          dsimp only [D, n_L, det2D] <;> ring
      let M_c : ℝ := 1 + |c₁| + c₂
      have hMc_pos : 0 < M_c := by dsimp [M_c]; linarith [abs_nonneg c₁]
      let δ₀ : ℝ := 1 / (4 * M_c)
      refine ⟨δ₀, div_pos zero_lt_one (by linarith), ?_⟩
      intro δ ⟨hδ_pos, hδ_lt⟩
      have hδM : δ * M_c < 1 / 4 := by
        have h4 : δ * (4 * M_c) < 1 := (lt_div_iff₀ (by linarith : 0 < 4 * M_c)).mp hδ_lt
        linarith
      have hδ_abs1 : δ * |c₁| ≤ δ * M_c :=
        mul_le_mul_of_nonneg_left (by dsimp [M_c]; linarith) (le_of_lt hδ_pos)
      have hδ_c1_lo : -(1 / 4 : ℝ) < δ * c₁ := by
        have h1 : -|c₁| ≤ c₁ := neg_abs_le c₁
        have h2 : δ * (-|c₁|) ≤ δ * c₁ := mul_le_mul_of_nonneg_left h1 (le_of_lt hδ_pos)
        linarith
      have hδ_c12_hi : δ * (c₁ + c₂) < 1 / 4 := by
        have h1 : c₁ + c₂ ≤ M_c := by dsimp [M_c]; linarith [le_abs_self c₁]
        have h2 : δ * (c₁ + c₂) ≤ δ * M_c := mul_le_mul_of_nonneg_left h1 (le_of_lt hδ_pos)
        linarith
      have hp_eq : (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w + δ • n_L =
          (1 / 2 - δ * (c₁ + c₂)) • qPos u + (1 / 2 + δ * c₁) • qPos w + (δ * c₂) • qPos z := by
        rw [hnL_eq]
        dsimp only [v, v_z]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      rw [hp_eq]
      exact hTriIntOfPos (qPos u) (qPos w) (qPos z) hDet
        (1 / 2 - δ * (c₁ + c₂)) (1 / 2 + δ * c₁) (δ * c₂)
        (by linarith) (by linarith) (mul_pos hδ_pos hc₂_pos) (by ring)
    · have hvz_sq : 0 < v_z.1 ^ 2 + v_z.2 ^ 2 := by
        by_contra hle
        have hv1 : v_z.1 = 0 := by nlinarith [sq_nonneg v_z.1, sq_nonneg v_z.2]
        have hv2 : v_z.2 = 0 := by nlinarith [sq_nonneg v_z.1, sq_nonneg v_z.2]
        have hd0 : det2D v v_z = 0 := by unfold det2D; rw [hv1, hv2]; ring
        linarith
      let c₁' : ℝ := det2D (-n_Lz) v_z / D
      let c₂' : ℝ := det2D v (-n_Lz) / D
      have hc₁'_pos : 0 < c₁' := by
        dsimp [c₁']
        have hvn : det2D (-n_Lz) v_z = v_z.1 ^ 2 + v_z.2 ^ 2 := by dsimp [n_Lz, det2D]; ring
        rw [hvn]
        exact div_pos hvz_sq hDet
      have hnLz_eq : -n_Lz = c₁' • v + c₂' • v_z := by
        ext <;> dsimp only [c₁', c₂', n_Lz] <;>
          simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          field_simp [hD_ne] <;>
          dsimp only [D, n_Lz, det2D] <;>
          simp only [Prod.fst_neg, Prod.snd_neg] <;> ring
      let M_c' : ℝ := 1 + c₁' + |c₂'|
      have hMc'_pos : 0 < M_c' := by dsimp [M_c']; linarith [abs_nonneg c₂']
      let δ₀ : ℝ := 1 / (4 * M_c')
      refine ⟨δ₀, div_pos zero_lt_one (by linarith), ?_⟩
      intro δ ⟨hδ_pos, hδ_lt⟩
      have hδM : δ * M_c' < 1 / 4 := by
        have h4 : δ * (4 * M_c') < 1 := (lt_div_iff₀ (by linarith : 0 < 4 * M_c')).mp hδ_lt
        linarith
      have hδ_abs2 : δ * |c₂'| ≤ δ * M_c' :=
        mul_le_mul_of_nonneg_left (by dsimp [M_c']; linarith) (le_of_lt hδ_pos)
      have hδ_c2_lo : -(1 / 4 : ℝ) < δ * c₂' := by
        have h1 : -|c₂'| ≤ c₂' := neg_abs_le c₂'
        have h2 : δ * (-|c₂'|) ≤ δ * c₂' := mul_le_mul_of_nonneg_left h1 (le_of_lt hδ_pos)
        linarith
      have hδ_c12_hi : δ * (c₁' + c₂') < 1 / 4 := by
        have h1 : c₁' + c₂' ≤ M_c' := by dsimp [M_c']; linarith [le_abs_self c₂']
        have h2 : δ * (c₁' + c₂') ≤ δ * M_c' := mul_le_mul_of_nonneg_left h1 (le_of_lt hδ_pos)
        linarith
      have hp_eq : (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos z - δ • n_Lz =
          (1 / 2 - δ * (c₁' + c₂')) • qPos u + (δ * c₁') • qPos w + (1 / 2 + δ * c₂') • qPos z := by
        have hsub_neg : (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos z - δ • n_Lz =
            (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos z + δ • (-n_Lz) := by
          rw [smul_neg, sub_eq_add_neg]
        rw [hsub_neg, hnLz_eq]
        dsimp only [v, v_z]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      rw [hp_eq]
      exact hTriIntOfPos (qPos u) (qPos w) (qPos z) hDet
        (1 / 2 - δ * (c₁' + c₂')) (δ * c₁') (1 / 2 + δ * c₂')
        (by linarith) (mul_pos hδ_pos hc₁'_pos) (by linarith) (by ring)

  have hG₁_coords : ∀ τ ∈ dTris, ∀ α β γ : ℝ,
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      let p := α • qPos τ.1 + β • qPos τ.2.1 + γ • qPos τ.2.2
      g₁ p τ.1 = α ∧ g₁ p τ.2.1 = β ∧ g₁ p τ.2.2 = γ ∧
        (∀ i : Fin K₁.n, i ∉ dTriFinset τ → g₁ p i = 0) := by
    intro τ hτ α β γ hα hβ hγ hsum
    obtain ⟨_, hab, hac, hbc, _, _⟩ := hTriBasic τ hτ
    have hg := (hDiskTris τ hτ).2.2 α β γ hα hβ hγ hsum
    have heval : ∀ i : Fin K₁.n,
        g₁ (α • qPos τ.1 + β • qPos τ.2.1 + γ • qPos τ.2.2) i =
          α * (if i = τ.1 then 1 else 0) +
          β * (if i = τ.2.1 then 1 else 0) +
          γ * (if i = τ.2.2 then 1 else 0) := by
      intro i
      rw [hg]
      simp [simpBarycenter]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [heval τ.1]; simp [hab, hac]
    · rw [heval τ.2.1]; simp [hab.symm, hbc]
    · rw [heval τ.2.2]; simp [hac.symm, hbc.symm]
    · intro i hi
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [heval i]; simp [hi.1, hi.2.1, hi.2.2]

  have hOutsideZero : ∀ τ ∈ dTris, ∀ p ∈ triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2),
      ∀ i : Fin K₁.n, i ∉ dTriFinset τ → g₁ p i = 0 := by
    intro τ hτ p hp i hi
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hTriHull3_iff _ _ _ p).mp hp
    exact (hG₁_coords τ hτ α β γ hα hβ hγ hsum).2.2.2 i hi

  have hVertConf : ∀ u ∈ DVerts,
      qPos u ∈ closedSquare2 1 ∧
      g₁ (qPos u) u = 1 ∧
      ∀ τ ∈ dTris,
        (qPos u ∈ triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) ↔ u ∈ dTriFinset τ) := by
    intro u hu
    obtain ⟨τ₀, hτ₀, hu_τ₀⟩ := (hDVerts u).mp hu
    have hqu_hull0 : qPos u ∈ triHull2D (qPos τ₀.1, qPos τ₀.2.1, qPos τ₀.2.2) := by
      apply subset_convexHull ℝ _
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_τ₀
      rcases hu_τ₀ with rfl | rfl | rfl <;> simp
    have hqu_sq : qPos u ∈ closedSquare2 1 := by
      rw [hSqTri.2.2]
      exact ⟨_, List.mem_map.mpr ⟨τ₀, hτ₀, rfl⟩, hqu_hull0⟩
    have hgu1 : g₁ (qPos u) u = 1 := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_τ₀
      rcases hu_τ₀ with rfl | rfl | rfl
      · have h := (hG₁_coords τ₀ hτ₀ 1 0 0 zero_le_one le_rfl le_rfl (by ring)).1
        simpa using h
      · have h := (hG₁_coords τ₀ hτ₀ 0 1 0 le_rfl zero_le_one le_rfl (by ring)).2.1
        simpa using h
      · have h := (hG₁_coords τ₀ hτ₀ 0 0 1 le_rfl le_rfl zero_le_one (by ring)).2.2.1
        simpa using h
    refine ⟨hqu_sq, hgu1, ?_⟩
    intro τ hτ
    constructor
    · intro hIn
      by_contra hni
      have hz := hOutsideZero τ hτ (qPos u) hIn u hni
      linarith
    · intro hu_τ
      apply subset_convexHull ℝ _
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_τ
      rcases hu_τ with rfl | rfl | rfl <;> simp

  have hEdgeConf : ∀ τ₀ ∈ dTris, ∀ u ∈ dTriFinset τ₀, ∀ w ∈ dTriFinset τ₀, u ≠ w →
      ∀ τ ∈ dTris,
        ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w ∈
          triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) ↔
          ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ) := by
    intro τ₀ hτ₀ u hu₀ w hw₀ huw τ hτ
    set m : ℝ × ℝ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w
    obtain ⟨_, hab, hac, hbc, _, _⟩ := hTriBasic τ₀ hτ₀
    let wt : Fin K₁.n → ℝ := fun x => (if x = u then (1 / 2 : ℝ) else 0) + (if x = w then (1 / 2 : ℝ) else 0)
    have hwt_nn : ∀ x, 0 ≤ wt x := fun x => by dsimp [wt]; split_ifs <;> norm_num
    have hu_cases : u = τ₀.1 ∨ u = τ₀.2.1 ∨ u = τ₀.2.2 := by
      simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hu₀
    have hw_cases : w = τ₀.1 ∨ w = τ₀.2.1 ∨ w = τ₀.2.2 := by
      simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hw₀
    have hwt_sum : wt τ₀.1 + wt τ₀.2.1 + wt τ₀.2.2 = 1 := by
      rcases hu_cases with rfl | rfl | rfl <;> rcases hw_cases with rfl | rfl | rfl <;>
        (try exact absurd rfl huw) <;>
        simp [wt, hab, hac, hab.symm, hbc, hac.symm, hbc.symm] <;> ring
    have hwt_pt : wt τ₀.1 • qPos τ₀.1 + wt τ₀.2.1 • qPos τ₀.2.1 + wt τ₀.2.2 • qPos τ₀.2.2 = m := by
      rcases hu_cases with rfl | rfl | rfl <;> rcases hw_cases with rfl | rfl | rfl <;>
        (try exact absurd rfl huw) <;>
        (dsimp [wt, m]; simp [hab, hac, hab.symm, hbc, hac.symm, hbc.symm]; try abel)
    have hgm_coords := hG₁_coords τ₀ hτ₀ (wt τ₀.1) (wt τ₀.2.1) (wt τ₀.2.2)
      (hwt_nn _) (hwt_nn _) (hwt_nn _) hwt_sum
    have hgm_u : g₁ m u = 1 / 2 := by
      rw [← hwt_pt]
      rcases hu_cases with rfl | rfl | rfl
      · rw [hgm_coords.1]; dsimp [wt]; simp [huw]
      · rw [hgm_coords.2.1]; dsimp [wt]; simp [huw]
      · rw [hgm_coords.2.2.1]; dsimp [wt]; simp [huw]
    have hgm_w : g₁ m w = 1 / 2 := by
      rw [← hwt_pt]
      rcases hw_cases with rfl | rfl | rfl
      · rw [hgm_coords.1]; dsimp [wt]; simp [huw.symm]
      · rw [hgm_coords.2.1]; dsimp [wt]; simp [huw.symm]
      · rw [hgm_coords.2.2.1]; dsimp [wt]; simp [huw.symm]
    constructor
    · intro hm_in x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxu | hxw
      · rw [hxu]
        by_contra hni
        linarith [hOutsideZero τ hτ m hm_in u hni]
      · rw [hxw]
        by_contra hni
        linarith [hOutsideZero τ hτ m hm_in w hni]
    · intro hsub
      have hu_in : qPos u ∈ triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) :=
        (hVertConf u ((hTriBasic τ₀ hτ₀).2.2.2.2.2 hu₀)).2.2 τ hτ |>.mpr (hsub (by simp))
      have hw_in : qPos w ∈ triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) :=
        (hVertConf w ((hTriBasic τ₀ hτ₀).2.2.2.2.2 hw₀)).2.2 τ hτ |>.mpr (hsub (by simp))
      exact (convex_convexHull ℝ _) hu_in hw_in (by norm_num) (by norm_num) (by ring)

  have hInterConf : ∀ u ∈ DVerts, ∀ τ₁ ∈ dTris, ∀ τ₂ ∈ dTris,
      u ∈ dTriFinset τ₁ → u ∈ dTriFinset τ₂ →
      ∀ p ∈ triHull2D (qPos τ₁.1, qPos τ₁.2.1, qPos τ₁.2.2) ∩
            triHull2D (qPos τ₂.1, qPos τ₂.2.1, qPos τ₂.2.2),
      p ≠ qPos u →
      ∃ w ∈ DVerts, w ≠ u ∧
        ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₁ ∧
        ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₂ := by
    intro u _ τ₁ hτ₁ τ₂ hτ₂ hu₁ hu₂ p ⟨hp₁, hp₂⟩ hp_ne
    obtain ⟨_, hab₁, hac₁, hbc₁, _, hsubD₁⟩ := hTriBasic τ₁ hτ₁
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hp_eq⟩ := (hTriHull3_iff _ _ _ p).mp hp₁
    obtain ⟨hg_a, hg_b, hg_c, _⟩ := hG₁_coords τ₁ hτ₁ α β γ hα hβ hγ hsum
    rw [← hp_eq] at hg_a hg_b hg_c
    have hExPos : ∃ w ∈ dTriFinset τ₁, w ≠ u ∧ 0 < g₁ p w := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu₁
      rcases hu₁ with rfl | rfl | rfl
      · by_cases hβ0 : β = 0
        · by_cases hγ0 : γ = 0
          · exfalso
            have hα1 : α = 1 := by linarith
            apply hp_ne
            rw [hp_eq, hα1, hβ0, hγ0]; simp
          · exact ⟨τ₁.2.2, by simp [dTriFinset], hac₁.symm, by rw [hg_c]; exact lt_of_le_of_ne hγ (Ne.symm hγ0)⟩
        · exact ⟨τ₁.2.1, by simp [dTriFinset], hab₁.symm, by rw [hg_b]; exact lt_of_le_of_ne hβ (Ne.symm hβ0)⟩
      · by_cases hα0 : α = 0
        · by_cases hγ0 : γ = 0
          · exfalso
            have hβ1 : β = 1 := by linarith
            apply hp_ne
            rw [hp_eq, hα0, hβ1, hγ0]; simp
          · exact ⟨τ₁.2.2, by simp [dTriFinset], hbc₁.symm, by rw [hg_c]; exact lt_of_le_of_ne hγ (Ne.symm hγ0)⟩
        · exact ⟨τ₁.1, by simp [dTriFinset], hab₁, by rw [hg_a]; exact lt_of_le_of_ne hα (Ne.symm hα0)⟩
      · by_cases hα0 : α = 0
        · by_cases hβ0 : β = 0
          · exfalso
            have hγ1 : γ = 1 := by linarith
            apply hp_ne
            rw [hp_eq, hα0, hβ0, hγ1]; simp
          · exact ⟨τ₁.2.1, by simp [dTriFinset], hbc₁, by rw [hg_b]; exact lt_of_le_of_ne hβ (Ne.symm hβ0)⟩
        · exact ⟨τ₁.1, by simp [dTriFinset], hac₁, by rw [hg_a]; exact lt_of_le_of_ne hα (Ne.symm hα0)⟩
    obtain ⟨w, hw₁, hwu, hgw_pos⟩ := hExPos
    have hw₂ : w ∈ dTriFinset τ₂ := by
      by_contra hni
      linarith [hOutsideZero τ₂ hτ₂ p hp₂ w hni]
    refine ⟨w, hsubD₁ hw₁, hwu, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption

  
  
  
  
  let sqBdry : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1}

  have hSqConv : Convex ℝ (closedSquare2 1) := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · calc |(a • x + b • y).1| = |a * x.1 + b * y.1| := rfl
        _ ≤ |a * x.1| + |b * y.1| := abs_add_le _ _
        _ = a * |x.1| + b * |y.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
              (mul_le_mul_of_nonneg_left hy.1 hb)
        _ = 1 := by linarith
    · calc |(a • x + b • y).2| = |a * x.2 + b * y.2| := rfl
        _ ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
        _ = a * |x.2| + b * |y.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
              (mul_le_mul_of_nonneg_left hy.2 hb)
        _ = 1 := by linarith

  have hWallLock : ∀ q_u q_w : ℝ × ℝ,
      q_u ∈ closedSquare2 1 → q_w ∈ closedSquare2 1 →
      let m : ℝ × ℝ := (1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q_w
      max (|m.1|) (|m.2|) = 1 ↔
        ((q_u.1 = 1 ∧ q_w.1 = 1) ∨ (q_u.1 = -1 ∧ q_w.1 = -1) ∨
         (q_u.2 = 1 ∧ q_w.2 = 1) ∨ (q_u.2 = -1 ∧ q_w.2 = -1)) := by
    intro q_u q_w hqu hqw m
    have hm_sq : m ∈ closedSquare2 1 :=
      hSqConv hqu hqw (by norm_num) (by norm_num) (by ring)
    rcases abs_le.mp hqu.1 with ⟨hu1_lo, hu1_hi⟩
    rcases abs_le.mp hqu.2 with ⟨hu2_lo, hu2_hi⟩
    rcases abs_le.mp hqw.1 with ⟨hw1_lo, hw1_hi⟩
    rcases abs_le.mp hqw.2 with ⟨hw2_lo, hw2_hi⟩
    have hm1_eq : m.1 = (q_u.1 + q_w.1) / 2 := by dsimp [m]; ring
    have hm2_eq : m.2 = (q_u.2 + q_w.2) / 2 := by dsimp [m]; ring
    constructor
    · intro hmax
      have hor : |m.1| = 1 ∨ |m.2| = 1 := by
        rcases max_choice (|m.1|) (|m.2|) with h1 | h2
        · left; linarith
        · right; linarith
      rcases hor with h1 | h2
      · rw [hm1_eq] at h1
        rcases eq_or_eq_neg_of_abs_eq h1 with hp | hn
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      · rw [hm2_eq] at h2
        rcases eq_or_eq_neg_of_abs_eq h2 with hp | hn
        · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
    · intro hlock
      have hle : max (|m.1|) (|m.2|) ≤ 1 := max_le hm_sq.1 hm_sq.2
      have hge : 1 ≤ max (|m.1|) (|m.2|) := by
        rcases hlock with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : |m.1| = 1 := by rw [hm1_eq, h1, h2]; norm_num
          exact le_trans (by linarith) (le_max_left _ _)
        · have : |m.1| = 1 := by rw [hm1_eq, h1, h2]; norm_num
          exact le_trans (by linarith) (le_max_left _ _)
        · have : |m.2| = 1 := by rw [hm2_eq, h1, h2]; norm_num
          exact le_trans (by linarith) (le_max_right _ _)
        · have : |m.2| = 1 := by rw [hm2_eq, h1, h2]; norm_num
          exact le_trans (by linarith) (le_max_right _ _)
      linarith

  have hSegBdry : ∀ q_u q_w : ℝ × ℝ,
      q_u ∈ closedSquare2 1 → q_w ∈ closedSquare2 1 → q_u ≠ q_w →
      let m : ℝ × ℝ := (1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q_w
      let v : ℝ × ℝ := q_w - q_u
      let n_L : ℝ × ℝ := (-v.2, v.1)
      (segment ℝ q_u q_w ⊆ sqBdry ↔ max (|m.1|) (|m.2|) = 1) ∧
      (¬ (segment ℝ q_u q_w ⊆ sqBdry) →
        ∀ K_avoid : Set (ℝ × ℝ), IsClosed K_avoid → m ∉ K_avoid →
          ∃ δ : ℝ, 0 < δ ∧
            m + δ • n_L ∈ closedSquare2 1 \ K_avoid ∧
            m - δ • n_L ∈ closedSquare2 1 \ K_avoid) ∧
      (segment ℝ q_u q_w ⊆ sqBdry →
        max (|q_u.1|) (|q_u.2|) = 1 ∧
        ∀ δ : ℝ, 0 < δ →
          ¬ (m + δ • n_L ∈ closedSquare2 1 ∧ m - δ • n_L ∈ closedSquare2 1)) := by
    intro q_u q_w hqu hqw hne
    dsimp only
    set m : ℝ × ℝ := (1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q_w
    set v : ℝ × ℝ := q_w - q_u
    set n_L : ℝ × ℝ := (-v.2, v.1)
    have hm_seg : m ∈ segment ℝ q_u q_w :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by ring, rfl⟩
    have hm_sq : m ∈ closedSquare2 1 :=
      hSqConv hqu hqw (by norm_num) (by norm_num) (by ring)
    have hIff : segment ℝ q_u q_w ⊆ sqBdry ↔ max (|m.1|) (|m.2|) = 1 := by
      constructor
      · intro hsub
        exact (hsub hm_seg).2
      · intro hmax p hp
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
        have hp_sq : a • q_u + b • q_w ∈ closedSquare2 1 := hSqConv hqu hqw ha hb hab
        refine ⟨hp_sq, ?_⟩
        have hle : max (|(a • q_u + b • q_w).1|) (|(a • q_u + b • q_w).2|) ≤ 1 :=
          max_le hp_sq.1 hp_sq.2
        have hlock := (hWallLock q_u q_w hqu hqw).mp hmax
        have hge : 1 ≤ max (|(a • q_u + b • q_w).1|) (|(a • q_u + b • q_w).2|) := by
          rcases hlock with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hc : |(a • q_u + b • q_w).1| = 1 := by
              change |a * q_u.1 + b * q_w.1| = 1
              rw [h1, h2, show a * 1 + b * 1 = a + b by ring, hab]; norm_num
            exact le_trans (by linarith) (le_max_left _ _)
          · have hc : |(a • q_u + b • q_w).1| = 1 := by
              change |a * q_u.1 + b * q_w.1| = 1
              rw [h1, h2, show a * (-1) + b * (-1) = -(a + b) by ring, hab]; norm_num
            exact le_trans (by linarith) (le_max_left _ _)
          · have hc : |(a • q_u + b • q_w).2| = 1 := by
              change |a * q_u.2 + b * q_w.2| = 1
              rw [h1, h2, show a * 1 + b * 1 = a + b by ring, hab]; norm_num
            exact le_trans (by linarith) (le_max_right _ _)
          · have hc : |(a • q_u + b • q_w).2| = 1 := by
              change |a * q_u.2 + b * q_w.2| = 1
              rw [h1, h2, show a * (-1) + b * (-1) = -(a + b) by ring, hab]; norm_num
            exact le_trans (by linarith) (le_max_right _ _)
        linarith
    refine ⟨hIff, ?_, ?_⟩
    · intro hnot K_avoid hCl hm_not
      have hmax_ne : max (|m.1|) (|m.2|) ≠ 1 := mt hIff.mpr hnot
      have hmax_lt : max (|m.1|) (|m.2|) < 1 :=
        lt_of_le_of_ne (max_le hm_sq.1 hm_sq.2) hmax_ne
      have hm1_lt : |m.1| < 1 := lt_of_le_of_lt (le_max_left _ _) hmax_lt
      have hm2_lt : |m.2| < 1 := lt_of_le_of_lt (le_max_right _ _) hmax_lt
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hCl.isOpen_compl m hm_not
      let r_sq : ℝ := min (1 - |m.1|) (1 - |m.2|)
      have hrsq_pos : 0 < r_sq := lt_min (by linarith) (by linarith)
      let M_n : ℝ := 1 + |n_L.1| + |n_L.2|
      have hMn_pos : 0 < M_n := by dsimp [M_n]; linarith [abs_nonneg n_L.1, abs_nonneg n_L.2]
      let r_min : ℝ := min ε r_sq
      have hrmin_pos : 0 < r_min := lt_min hε hrsq_pos
      let δ : ℝ := r_min / (2 * M_n)
      have hδ_pos : 0 < δ := div_pos hrmin_pos (by linarith)
      have hδM_eq : δ * M_n = r_min / 2 := by
        dsimp [δ]; field_simp [ne_of_gt hMn_pos]
      have hOff : ∀ s : ℝ, |s| = 1 → m + (s * δ) • n_L ∈ closedSquare2 1 \ K_avoid := by
        intro s hs_abs
        set p := m + (s * δ) • n_L
        have hd1 : |p.1 - m.1| < r_min := by
          have h1 : |p.1 - m.1| = δ * |n_L.1| := by
            change |m.1 + s * δ * n_L.1 - m.1| = δ * |n_L.1|
            rw [add_sub_cancel_left, abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos hδ_pos]
          have h2 : δ * |n_L.1| ≤ δ * M_n :=
            mul_le_mul_of_nonneg_left (by dsimp [M_n]; linarith [abs_nonneg n_L.2]) (le_of_lt hδ_pos)
          linarith
        have hd2 : |p.2 - m.2| < r_min := by
          have h1 : |p.2 - m.2| = δ * |n_L.2| := by
            change |m.2 + s * δ * n_L.2 - m.2| = δ * |n_L.2|
            rw [add_sub_cancel_left, abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos hδ_pos]
          have h2 : δ * |n_L.2| ≤ δ * M_n :=
            mul_le_mul_of_nonneg_left (by dsimp [M_n]; linarith [abs_nonneg n_L.1]) (le_of_lt hδ_pos)
          linarith
        have hr_le_eps : r_min ≤ ε := min_le_left _ _
        have hr_le_sq : r_min ≤ r_sq := min_le_right _ _
        have hr_le_1 : r_sq ≤ 1 - |m.1| := min_le_left _ _
        have hr_le_2 : r_sq ≤ 1 - |m.2| := min_le_right _ _
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · have htri : |p.1| ≤ |p.1 - m.1| + |m.1| := by
            calc |p.1| = |(p.1 - m.1) + m.1| := by ring_nf
              _ ≤ |p.1 - m.1| + |m.1| := abs_add_le _ _
          linarith
        · have htri : |p.2| ≤ |p.2 - m.2| + |m.2| := by
            calc |p.2| = |(p.2 - m.2) + m.2| := by ring_nf
              _ ≤ |p.2 - m.2| + |m.2| := abs_add_le _ _
          linarith
        · refine hBall ?_
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt (lt_of_lt_of_le hd1 hr_le_eps) (lt_of_lt_of_le hd2 hr_le_eps)
      refine ⟨δ, hδ_pos, ?_, ?_⟩
      · simpa using hOff 1 (by norm_num)
      · have hneg : m + ((-1 : ℝ) * δ) • n_L = m - δ • n_L := by
          rw [neg_one_mul, neg_smul, sub_eq_add_neg]
        have h1 := hOff (-1) (by norm_num)
        rwa [hneg] at h1
    · intro hsub
      refine ⟨(hsub (left_mem_segment ℝ q_u q_w)).2, ?_⟩
      intro δ hδ ⟨hp_in, hm_in⟩
      have hlock := (hWallLock q_u q_w hqu hqw).mp (hIff.mp hsub)
      rcases hlock with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hp1 := (abs_le.mp hp_in.1).2
        have hm1 := (abs_le.mp hm_in.1).2
        change (1 / 2 : ℝ) * q_u.1 + (1 / 2 : ℝ) * q_w.1 + δ * (-(q_w.2 - q_u.2)) ≤ 1 at hp1
        change (1 / 2 : ℝ) * q_u.1 + (1 / 2 : ℝ) * q_w.1 - δ * (-(q_w.2 - q_u.2)) ≤ 1 at hm1
        rw [h1, h2] at hp1 hm1
        have hmul0 : δ * (q_w.2 - q_u.2) = 0 := by linarith
        have h2eq : q_w.2 = q_u.2 := by
          rcases mul_eq_zero.mp hmul0 with h0 | h0
          · linarith
          · linarith
        exact hne (Prod.ext (h1.trans h2.symm) h2eq.symm)
      · have hp1 := (abs_le.mp hp_in.1).1
        have hm1 := (abs_le.mp hm_in.1).1
        change -1 ≤ (1 / 2 : ℝ) * q_u.1 + (1 / 2 : ℝ) * q_w.1 + δ * (-(q_w.2 - q_u.2)) at hp1
        change -1 ≤ (1 / 2 : ℝ) * q_u.1 + (1 / 2 : ℝ) * q_w.1 - δ * (-(q_w.2 - q_u.2)) at hm1
        rw [h1, h2] at hp1 hm1
        have hmul0 : δ * (q_w.2 - q_u.2) = 0 := by linarith
        have h2eq : q_w.2 = q_u.2 := by
          rcases mul_eq_zero.mp hmul0 with h0 | h0
          · linarith
          · linarith
        exact hne (Prod.ext (h1.trans h2.symm) h2eq.symm)
      · have hp2 := (abs_le.mp hp_in.2).2
        have hm2 := (abs_le.mp hm_in.2).2
        change (1 / 2 : ℝ) * q_u.2 + (1 / 2 : ℝ) * q_w.2 + δ * (q_w.1 - q_u.1) ≤ 1 at hp2
        change (1 / 2 : ℝ) * q_u.2 + (1 / 2 : ℝ) * q_w.2 - δ * (q_w.1 - q_u.1) ≤ 1 at hm2
        rw [h1, h2] at hp2 hm2
        have hmul0 : δ * (q_w.1 - q_u.1) = 0 := by linarith
        have h1eq : q_w.1 = q_u.1 := by
          rcases mul_eq_zero.mp hmul0 with h0 | h0
          · linarith
          · linarith
        exact hne (Prod.ext h1eq.symm (h1.trans h2.symm))
      · have hp2 := (abs_le.mp hp_in.2).1
        have hm2 := (abs_le.mp hm_in.2).1
        change -1 ≤ (1 / 2 : ℝ) * q_u.2 + (1 / 2 : ℝ) * q_w.2 + δ * (q_w.1 - q_u.1) at hp2
        change -1 ≤ (1 / 2 : ℝ) * q_u.2 + (1 / 2 : ℝ) * q_w.2 - δ * (q_w.1 - q_u.1) at hm2
        rw [h1, h2] at hp2 hm2
        have hmul0 : δ * (q_w.1 - q_u.1) = 0 := by linarith
        have h1eq : q_w.1 = q_u.1 := by
          rcases mul_eq_zero.mp hmul0 with h0 | h0
          · linarith
          · linarith
        exact hne (Prod.ext h1eq.symm (h1.trans h2.symm))

  have hOutRay : ∀ q_u : ℝ × ℝ,
      q_u ∈ closedSquare2 1 → max (|q_u.1|) (|q_u.2|) = 1 →
      ∀ K_avoid : Set (ℝ × ℝ), IsClosed K_avoid → q_u ∉ K_avoid →
      ∃ p_star : ℝ × ℝ,
        p_star ∈ closedSquare2 1 \ K_avoid ∧
        p_star ≠ q_u ∧
        ∀ q₁ q₂ : ℝ × ℝ, q₁ ∈ closedSquare2 1 → q₂ ∈ closedSquare2 1 →
          0 < det2D (q₁ - q_u) (q₂ - q_u) →
          ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
            p_star = α • q_u + β • q₁ + γ • q₂ →
            γ = 0 ∧ 0 < β ∧ segment ℝ q_u q₁ ⊆ sqBdry := by
    intro q_u hqu hmax K_avoid hCl hqu_not
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hCl.isOpen_compl q_u hqu_not
    rcases abs_le.mp hqu.1 with ⟨hu1_lo, hu1_hi⟩
    rcases abs_le.mp hqu.2 with ⟨hu2_lo, hu2_hi⟩
    have hDir : ∃ (d_out : ℝ × ℝ) (t_max : ℝ),
        0 < t_max ∧
        d_out.1 ^ 2 + d_out.2 ^ 2 = 1 ∧
        max (|d_out.1|) (|d_out.2|) = 1 ∧
        (∀ s : ℝ, 0 < s → s ≤ t_max → q_u + s • d_out ∈ closedSquare2 1) ∧
        (∀ q ∈ closedSquare2 1, 0 ≤ det2D d_out (q - q_u)) ∧
        (∀ r : ℝ, 0 < r → q_u + r • d_out ∈ closedSquare2 1 →
          segment ℝ q_u (q_u + r • d_out) ⊆ sqBdry) := by
      by_cases hb1 : q_u.1 = 1 ∧ q_u.2 < 1
      · refine ⟨(0, 1), 1 - q_u.2, by linarith [hb1.2], by norm_num, by norm_num, ?_, ?_, ?_⟩
        · intro s hs hst
          refine ⟨by change |q_u.1 + s * 0| ≤ 1; rw [hb1.1]; norm_num,
                  abs_le.mpr ⟨by change -1 ≤ q_u.2 + s * 1; linarith,
                              by change q_u.2 + s * 1 ≤ 1; linarith⟩⟩
        · intro q hq
          dsimp [det2D]; linarith [hb1.1, (abs_le.mp hq.1).2]
        · intro r hr hqr
          have hne : q_u ≠ q_u + r • ((0 : ℝ), (1 : ℝ)) := by
            intro h; have h2 := congrArg Prod.snd h; dsimp at h2; linarith
          refine (hSegBdry q_u (q_u + r • (0, 1)) hqu hqr hne).1.mpr
            ((hWallLock q_u (q_u + r • (0, 1)) hqu hqr).mpr ?_)
          exact Or.inl ⟨hb1.1, by dsimp; linarith [hb1.1]⟩
      · by_cases hb2 : q_u.2 = 1 ∧ -1 < q_u.1
        · refine ⟨(-1, 0), q_u.1 + 1, by linarith [hb2.2], by norm_num, by norm_num, ?_, ?_, ?_⟩
          · intro s hs hst
            refine ⟨abs_le.mpr ⟨by change -1 ≤ q_u.1 + s * (-1); linarith,
                                by change q_u.1 + s * (-1) ≤ 1; linarith⟩,
                    by change |q_u.2 + s * 0| ≤ 1; rw [hb2.1]; norm_num⟩
          · intro q hq
            dsimp [det2D]; linarith [hb2.1, (abs_le.mp hq.2).2]
          · intro r hr hqr
            have hne : q_u ≠ q_u + r • ((-1 : ℝ), (0 : ℝ)) := by
              intro h; have h1 := congrArg Prod.fst h; dsimp at h1; linarith
            refine (hSegBdry q_u (q_u + r • (-1, 0)) hqu hqr hne).1.mpr
              ((hWallLock q_u (q_u + r • (-1, 0)) hqu hqr).mpr ?_)
            exact Or.inr (Or.inr (Or.inl ⟨hb2.1, by dsimp; linarith [hb2.1]⟩))
        · by_cases hb3 : q_u.1 = -1 ∧ -1 < q_u.2
          · refine ⟨(0, -1), q_u.2 + 1, by linarith [hb3.2], by norm_num, by norm_num, ?_, ?_, ?_⟩
            · intro s hs hst
              refine ⟨by change |q_u.1 + s * 0| ≤ 1; rw [hb3.1]; norm_num,
                      abs_le.mpr ⟨by change -1 ≤ q_u.2 + s * (-1); linarith,
                                  by change q_u.2 + s * (-1) ≤ 1; linarith⟩⟩
            · intro q hq
              dsimp [det2D]; linarith [hb3.1, (abs_le.mp hq.1).1]
            · intro r hr hqr
              have hne : q_u ≠ q_u + r • ((0 : ℝ), (-1 : ℝ)) := by
                intro h; have h2 := congrArg Prod.snd h; dsimp at h2; linarith
              refine (hSegBdry q_u (q_u + r • (0, -1)) hqu hqr hne).1.mpr
                ((hWallLock q_u (q_u + r • (0, -1)) hqu hqr).mpr ?_)
              exact Or.inr (Or.inl ⟨hb3.1, by dsimp; linarith [hb3.1]⟩)
          · have hb4 : q_u.2 = -1 ∧ q_u.1 < 1 := by
              have hor : |q_u.1| = 1 ∨ |q_u.2| = 1 := by
                rcases max_choice (|q_u.1|) (|q_u.2|) with h1 | h2
                · left; linarith
                · right; linarith
              rcases hor with h1 | h2
              · rcases eq_or_eq_neg_of_abs_eq h1 with hp | hn
                · exfalso
                  have hq2_eq1 : q_u.2 = 1 := by
                    by_contra hne2
                    exact hb1 ⟨hp, lt_of_le_of_ne hu2_hi hne2⟩
                  exact hb2 ⟨hq2_eq1, by linarith⟩
                · have hq2_eqm1 : q_u.2 = -1 := by
                    by_contra hne2
                    exact hb3 ⟨hn, lt_of_le_of_ne hu2_lo (Ne.symm hne2)⟩
                  exact ⟨hq2_eqm1, by linarith⟩
              · rcases eq_or_eq_neg_of_abs_eq h2 with hp | hn
                · exfalso
                  have hq1_eqm1 : q_u.1 = -1 := by
                    by_contra hne1
                    exact hb2 ⟨hp, lt_of_le_of_ne hu1_lo (Ne.symm hne1)⟩
                  exact hb3 ⟨hq1_eqm1, by linarith⟩
                · have hq1_lt1 : q_u.1 < 1 := by
                    refine lt_of_le_of_ne hu1_hi (fun hp => hb1 ⟨hp, by linarith⟩)
                  exact ⟨hn, hq1_lt1⟩
            refine ⟨(1, 0), 1 - q_u.1, by linarith [hb4.2], by norm_num, by norm_num, ?_, ?_, ?_⟩
            · intro s hs hst
              refine ⟨abs_le.mpr ⟨by change -1 ≤ q_u.1 + s * 1; linarith,
                                  by change q_u.1 + s * 1 ≤ 1; linarith⟩,
                      by change |q_u.2 + s * 0| ≤ 1; rw [hb4.1]; norm_num⟩
            · intro q hq
              dsimp [det2D]; linarith [hb4.1, (abs_le.mp hq.2).1]
            · intro r hr hqr
              have hne : q_u ≠ q_u + r • ((1 : ℝ), (0 : ℝ)) := by
                intro h; have h1 := congrArg Prod.fst h; dsimp at h1; linarith
              refine (hSegBdry q_u (q_u + r • (1, 0)) hqu hqr hne).1.mpr
                ((hWallLock q_u (q_u + r • (1, 0)) hqu hqr).mpr ?_)
              exact Or.inr (Or.inr (Or.inr ⟨hb4.1, by dsimp; linarith [hb4.1]⟩))
    obtain ⟨d_out, t_max, ht_max, hd_norm, hd_sup, hd_in, hd_supp, hd_bdry⟩ := hDir
    let t : ℝ := min ε t_max / 2
    have ht_pos : 0 < t := div_pos (lt_min hε ht_max) (by norm_num)
    have ht_le_max : t ≤ t_max := by
      have : min ε t_max ≤ t_max := min_le_right _ _
      dsimp [t]; linarith
    have ht_lt_eps : t < ε := by
      have : min ε t_max ≤ ε := min_le_left _ _
      dsimp [t]; linarith
    let p_star : ℝ × ℝ := q_u + t • d_out
    have hp_sq : p_star ∈ closedSquare2 1 := hd_in t ht_pos ht_le_max
    have hp_not_K : p_star ∉ K_avoid := by
      refine hBall ?_
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hd1 : |p_star.1 - q_u.1| = t * |d_out.1| := by
        change |q_u.1 + t * d_out.1 - q_u.1| = t * |d_out.1|
        rw [add_sub_cancel_left, abs_mul, abs_of_pos ht_pos]
      have hd2 : |p_star.2 - q_u.2| = t * |d_out.2| := by
        change |q_u.2 + t * d_out.2 - q_u.2| = t * |d_out.2|
        rw [add_sub_cancel_left, abs_mul, abs_of_pos ht_pos]
      rw [hd1, hd2, ← mul_max_of_nonneg _ _ (le_of_lt ht_pos), hd_sup, mul_one]
      exact ht_lt_eps
    have hp_ne : p_star ≠ q_u := by
      intro heq
      have h1 : t * d_out.1 = 0 := by
        have := congrArg Prod.fst heq; dsimp [p_star] at this; linarith
      have h2 : t * d_out.2 = 0 := by
        have := congrArg Prod.snd heq; dsimp [p_star] at this; linarith
      have hd1 : d_out.1 = 0 := (mul_eq_zero.mp h1).resolve_left (ne_of_gt ht_pos)
      have hd2 : d_out.2 = 0 := (mul_eq_zero.mp h2).resolve_left (ne_of_gt ht_pos)
      rw [hd1, hd2] at hd_norm; norm_num at hd_norm
    refine ⟨p_star, ⟨hp_sq, hp_not_K⟩, hp_ne, ?_⟩
    intro q₁ q₂ hq₁ hq₂ hDet α β γ hα hβ hγ hsum hp_comb
    have hα_eq : α = 1 - β - γ := by linarith
    have htd : t • d_out = β • (q₁ - q_u) + γ • (q₂ - q_u) := by
      have h1 : p_star - q_u = t • d_out := add_sub_cancel_left _ _
      rw [← h1, hp_comb, hα_eq]
      ext <;> simp <;> ring
    have htd1 := congrArg Prod.fst htd
    have htd2 := congrArg Prod.snd htd
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at htd1 htd2
    have hLin : β * det2D d_out (q₁ - q_u) + γ * det2D d_out (q₂ - q_u) = 0 := by
      have h0 : det2D d_out (t • d_out) = 0 := by dsimp [det2D]; ring
      have hexp : det2D d_out (t • d_out) =
          β * det2D d_out (q₁ - q_u) + γ * det2D d_out (q₂ - q_u) := by
        dsimp [det2D]
        rw [htd1, htd2]; ring
      linarith
    have hL₁ : 0 ≤ det2D d_out (q₁ - q_u) := hd_supp q₁ hq₁
    have hL₂ : 0 ≤ det2D d_out (q₂ - q_u) := hd_supp q₂ hq₂
    have hγ0 : γ = 0 := by
      rcases eq_or_lt_of_le hγ with hγ_z | hγ_pos
      · exact hγ_z.symm
      · exfalso
        rcases eq_or_lt_of_le hβ with hβ_z | hβ_pos
        · subst hβ_z
          have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
          have hq2_1 : q₂.1 - q_u.1 = (t / γ) * d_out.1 := by
            field_simp [hγ_ne]; linarith
          have hq2_2 : q₂.2 - q_u.2 = (t / γ) * d_out.2 := by
            field_simp [hγ_ne]; linarith
          have hdet_eq : det2D (q₁ - q_u) (q₂ - q_u) = -(t / γ) * det2D d_out (q₁ - q_u) := by
            dsimp [det2D]; rw [hq2_1, hq2_2]; ring
          have htγ_pos : 0 < t / γ := div_pos ht_pos hγ_pos
          nlinarith
        · have hL₁_0 : det2D d_out (q₁ - q_u) = 0 := by nlinarith
          have hL₂_0 : det2D d_out (q₂ - q_u) = 0 := by nlinarith
          have hIdent : (d_out.1 ^ 2 + d_out.2 ^ 2) * det2D (q₁ - q_u) (q₂ - q_u) =
              det2D d_out (q₂ - q_u) * (d_out.1 * (q₁ - q_u).1 + d_out.2 * (q₁ - q_u).2) -
              det2D d_out (q₁ - q_u) * (d_out.1 * (q₂ - q_u).1 + d_out.2 * (q₂ - q_u).2) := by
            dsimp [det2D]; ring
          rw [hd_norm, one_mul, hL₁_0, hL₂_0, zero_mul, zero_mul, sub_self] at hIdent
          linarith
    have hβ_pos : 0 < β := by
      rcases eq_or_lt_of_le hβ with hβ_z | hβ_p
      · exfalso
        subst hβ_z
        rw [hγ0] at htd1 htd2
        have hd1 : d_out.1 = 0 := by nlinarith
        have hd2 : d_out.2 = 0 := by nlinarith
        rw [hd1, hd2] at hd_norm; norm_num at hd_norm
      · exact hβ_p
    have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
    have hq1_eq : q₁ = q_u + (t / β) • d_out := by
      rw [hγ0] at htd1 htd2
      ext
      · dsimp; field_simp [hβ_ne]; linarith
      · dsimp; field_simp [hβ_ne]; linarith
    refine ⟨hγ0, hβ_pos, ?_⟩
    rw [hq1_eq]
    exact hd_bdry (t / β) (div_pos ht_pos hβ_pos) (hq1_eq ▸ hq₁)

  have hPuncNhd : ∀ q_u : ℝ × ℝ,
      q_u ∈ closedSquare2 1 →
      ∀ K_avoid : Set (ℝ × ℝ), IsClosed K_avoid → q_u ∉ K_avoid →
      ∃ S_u : Set (ℝ × ℝ),
        S_u ⊆ closedSquare2 1 \ (K_avoid ∪ {q_u}) ∧
        IsPreconnected S_u ∧
        ∀ q_w : ℝ × ℝ, q_w ∈ closedSquare2 1 → q_w ≠ q_u →
          (segment ℝ q_u q_w ∩ S_u).Nonempty := by
    intro q_u hqu K_avoid hCl hqu_not
    obtain ⟨r₀, hr₀, hBall⟩ := Metric.isOpen_iff.mp hCl.isOpen_compl q_u hqu_not
    rcases abs_le.mp hqu.1 with ⟨hu1_lo, hu1_hi⟩
    rcases abs_le.mp hqu.2 with ⟨hu2_lo, hu2_hi⟩
    let δ_u : ℝ := r₀ / 2
    have hδ_pos : 0 < δ_u := by dsimp [δ_u]; linarith
    let a₁ : ℝ := max (-1) (q_u.1 - δ_u)
    let b₁ : ℝ := min 1 (q_u.1 + δ_u)
    let a₂ : ℝ := max (-1) (q_u.2 - δ_u)
    let b₂ : ℝ := min 1 (q_u.2 + δ_u)
    have ha₁_ge : -1 ≤ a₁ := le_max_left _ _
    have ha₁_ge' : q_u.1 - δ_u ≤ a₁ := le_max_right _ _
    have ha₁_le_u : a₁ ≤ q_u.1 := max_le hu1_lo (by linarith)
    have hb₁_le : b₁ ≤ 1 := min_le_left _ _
    have hb₁_le' : b₁ ≤ q_u.1 + δ_u := min_le_right _ _
    have hu_le_b₁ : q_u.1 ≤ b₁ := le_min hu1_hi (by linarith)
    have hab₁ : a₁ < b₁ :=
      max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
    have ha₂_ge : -1 ≤ a₂ := le_max_left _ _
    have ha₂_ge' : q_u.2 - δ_u ≤ a₂ := le_max_right _ _
    have ha₂_le_u : a₂ ≤ q_u.2 := max_le hu2_lo (by linarith)
    have hb₂_le : b₂ ≤ 1 := min_le_left _ _
    have hb₂_le' : b₂ ≤ q_u.2 + δ_u := min_le_right _ _
    have hu_le_b₂ : q_u.2 ≤ b₂ := le_min hu2_hi (by linarith)
    have hab₂ : a₂ < b₂ :=
      max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
    let R_u : Set (ℝ × ℝ) := {p | a₁ ≤ p.1 ∧ p.1 ≤ b₁ ∧ a₂ ≤ p.2 ∧ p.2 ≤ b₂}
    let S_u : Set (ℝ × ℝ) := R_u \ {q_u}
    have hSu_sub : S_u ⊆ closedSquare2 1 \ (K_avoid ∪ {q_u}) := by
      rintro p ⟨⟨h1a, h1b, h2a, h2b⟩, hp_ne⟩
      refine ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩, ?_⟩
      rintro (hp_K | hp_eq)
      · refine hBall ?_ hp_K
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have hd1 : |p.1 - q_u.1| < r₀ := by
          rw [abs_lt]; dsimp [δ_u] at ha₁_ge' hb₁_le'; constructor <;> linarith
        have hd2 : |p.2 - q_u.2| < r₀ := by
          rw [abs_lt]; dsimp [δ_u] at ha₂_ge' hb₂_le'; constructor <;> linarith
        exact max_lt hd1 hd2
      · exact hp_ne hp_eq
    let H_E : Set (ℝ × ℝ) := {p | p ∈ R_u ∧ q_u.1 < p.1}
    let H_W : Set (ℝ × ℝ) := {p | p ∈ R_u ∧ p.1 < q_u.1}
    let H_N : Set (ℝ × ℝ) := {p | p ∈ R_u ∧ q_u.2 < p.2}
    let H_S : Set (ℝ × ℝ) := {p | p ∈ R_u ∧ p.2 < q_u.2}
    have hConvRu : Convex ℝ R_u := by
      rintro x ⟨x1a, x1b, x2a, x2b⟩ y ⟨y1a, y1b, y2a, y2b⟩ s t hs ht hst
      refine ⟨?_, ?_, ?_, ?_⟩
      · change a₁ ≤ s * x.1 + t * y.1; nlinarith
      · change s * x.1 + t * y.1 ≤ b₁; nlinarith
      · change a₂ ≤ s * x.2 + t * y.2; nlinarith
      · change s * x.2 + t * y.2 ≤ b₂; nlinarith
    have hConvStrictLo : ∀ (f : ℝ × ℝ → ℝ) (c : ℝ),
        (∀ x y : ℝ × ℝ, ∀ s t : ℝ, f (s • x + t • y) = s * f x + t * f y) →
        Convex ℝ {p | p ∈ R_u ∧ c < f p} := by
      intro f c hlin x ⟨hxR, hxc⟩ y ⟨hyR, hyc⟩ s t hs ht hst
      refine ⟨hConvRu hxR hyR hs ht hst, ?_⟩
      rw [hlin]
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · have ht1 : t = 1 := by linarith
        rw [ht1]; linarith
      · have h1 : s * c < s * f x := mul_lt_mul_of_pos_left hxc hs_pos
        have h2 : t * c ≤ t * f y := mul_le_mul_of_nonneg_left (le_of_lt hyc) ht
        calc c = (s + t) * c := by rw [hst, one_mul]
          _ = s * c + t * c := by ring
          _ < s * f x + t * f y := add_lt_add_of_lt_of_le h1 h2
    have hPE : IsPreconnected H_E :=
      (hConvStrictLo Prod.fst q_u.1 (fun _ _ _ _ => rfl)).isPreconnected
    have hPN : IsPreconnected H_N :=
      (hConvStrictLo Prod.snd q_u.2 (fun _ _ _ _ => rfl)).isPreconnected
    have hPW' : IsPreconnected H_W := by
      have hc : Convex ℝ H_W := by
        intro x ⟨hxR, hxc⟩ y ⟨hyR, hyc⟩ s t hs ht hst
        refine ⟨hConvRu hxR hyR hs ht hst, ?_⟩
        change s * x.1 + t * y.1 < q_u.1
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · have ht1 : t = 1 := by linarith
          rw [ht1]; linarith
        · have h1 : s * x.1 < s * q_u.1 := mul_lt_mul_of_pos_left hxc hs_pos
          have h2 : t * y.1 ≤ t * q_u.1 := mul_le_mul_of_nonneg_left (le_of_lt hyc) ht
          calc s * x.1 + t * y.1 < s * q_u.1 + t * q_u.1 := add_lt_add_of_lt_of_le h1 h2
            _ = (s + t) * q_u.1 := by ring
            _ = q_u.1 := by rw [hst, one_mul]
      exact hc.isPreconnected
    have hPS' : IsPreconnected H_S := by
      have hc : Convex ℝ H_S := by
        intro x ⟨hxR, hxc⟩ y ⟨hyR, hyc⟩ s t hs ht hst
        refine ⟨hConvRu hxR hyR hs ht hst, ?_⟩
        change s * x.2 + t * y.2 < q_u.2
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · have ht1 : t = 1 := by linarith
          rw [ht1]; linarith
        · have h1 : s * x.2 < s * q_u.2 := mul_lt_mul_of_pos_left hxc hs_pos
          have h2 : t * y.2 ≤ t * q_u.2 := mul_le_mul_of_nonneg_left (le_of_lt hyc) ht
          calc s * x.2 + t * y.2 < s * q_u.2 + t * q_u.2 := add_lt_add_of_lt_of_le h1 h2
            _ = (s + t) * q_u.2 := by ring
            _ = q_u.2 := by rw [hst, one_mul]
      exact hc.isPreconnected
    have hV0_ex : ∃ (V₀ : Set (ℝ × ℝ)) (x₀ : ℝ),
        IsPreconnected V₀ ∧ V₀ ⊆ H_E ∪ H_W ∧ a₁ ≤ x₀ ∧ x₀ ≤ b₁ ∧
        ∀ y : ℝ, a₂ ≤ y → y ≤ b₂ → (x₀, y) ∈ V₀ := by
      rcases lt_or_eq_of_le hu_le_b₁ with hlt | heq
      · refine ⟨H_E, b₁, hPE, Set.subset_union_left, le_of_lt hab₁, le_rfl, ?_⟩
        intro y hy1 hy2
        exact ⟨⟨le_of_lt hab₁, le_rfl, hy1, hy2⟩, hlt⟩
      · have ha_lt : a₁ < q_u.1 := by linarith
        refine ⟨H_W, a₁, hPW', Set.subset_union_right, le_rfl, le_of_lt hab₁, ?_⟩
        intro y hy1 hy2
        exact ⟨⟨le_rfl, le_of_lt hab₁, hy1, hy2⟩, ha_lt⟩
    obtain ⟨V₀, x₀, hPV₀, hV₀_sub, hx₀_lo, hx₀_hi, hx₀_mem⟩ := hV0_ex
    have hPVN : IsPreconnected (V₀ ∪ H_N) := by
      rcases lt_or_eq_of_le hu_le_b₂ with hlt | heq
      · refine hPV₀.union (x₀, b₂) (hx₀_mem b₂ (le_of_lt hab₂) le_rfl) ?_ hPN
        exact ⟨⟨hx₀_lo, hx₀_hi, le_of_lt hab₂, le_rfl⟩, hlt⟩
      · have hEmpty : H_N = ∅ := by
          ext p; simp only [H_N, R_u, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, _, _, hp2⟩, hgt⟩; linarith
        rw [hEmpty, Set.union_empty]; exact hPV₀
    have hPVNS : IsPreconnected ((V₀ ∪ H_N) ∪ H_S) := by
      rcases lt_or_eq_of_le ha₂_le_u with hlt | heq
      · refine hPVN.union (x₀, a₂) (Or.inl (hx₀_mem a₂ le_rfl (le_of_lt hab₂))) ?_ hPS'
        exact ⟨⟨hx₀_lo, hx₀_hi, le_rfl, le_of_lt hab₂⟩, hlt⟩
      · have hEmpty : H_S = ∅ := by
          ext p; simp only [H_S, R_u, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, _, hp2, _⟩, hlt⟩; linarith
        rw [hEmpty, Set.union_empty]; exact hPVN
    have hy0_ex : ∃ y₀ : ℝ, a₂ ≤ y₀ ∧ y₀ ≤ b₂ ∧
        ∀ x : ℝ, a₁ ≤ x → x ≤ b₁ → (x, y₀) ∈ (V₀ ∪ H_N) ∪ H_S := by
      rcases lt_or_eq_of_le hu_le_b₂ with hlt | heq
      · refine ⟨b₂, le_of_lt hab₂, le_rfl, fun x hx1 hx2 => Or.inl (Or.inr ?_)⟩
        exact ⟨⟨hx1, hx2, le_of_lt hab₂, le_rfl⟩, hlt⟩
      · have ha_lt : a₂ < q_u.2 := by linarith
        refine ⟨a₂, le_rfl, le_of_lt hab₂, fun x hx1 hx2 => Or.inr ?_⟩
        exact ⟨⟨hx1, hx2, le_rfl, le_of_lt hab₂⟩, ha_lt⟩
    obtain ⟨y₀, hy₀_lo, hy₀_hi, hy₀_mem⟩ := hy0_ex
    have hPVNSE : IsPreconnected (((V₀ ∪ H_N) ∪ H_S) ∪ H_E) := by
      rcases lt_or_eq_of_le hu_le_b₁ with hlt | heq
      · refine hPVNS.union (b₁, y₀) (hy₀_mem b₁ (le_of_lt hab₁) le_rfl) ?_ hPE
        exact ⟨⟨le_of_lt hab₁, le_rfl, hy₀_lo, hy₀_hi⟩, hlt⟩
      · have hEmpty : H_E = ∅ := by
          ext p; simp only [H_E, R_u, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, hp1, _, _⟩, hgt⟩; linarith
        rw [hEmpty, Set.union_empty]; exact hPVNS
    have hPVNSEW : IsPreconnected ((((V₀ ∪ H_N) ∪ H_S) ∪ H_E) ∪ H_W) := by
      rcases lt_or_eq_of_le ha₁_le_u with hlt | heq
      · refine hPVNSE.union (a₁, y₀) (Or.inl (hy₀_mem a₁ le_rfl (le_of_lt hab₁))) ?_ hPW'
        exact ⟨⟨le_rfl, le_of_lt hab₁, hy₀_lo, hy₀_hi⟩, hlt⟩
      · have hEmpty : H_W = ∅ := by
          ext p; simp only [H_W, R_u, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨hp1, _, _, _⟩, hlt⟩; linarith
        rw [hEmpty, Set.union_empty]; exact hPVNSE
    have hEqSu : S_u = ((((V₀ ∪ H_N) ∪ H_S) ∪ H_E) ∪ H_W) := by
      ext p
      constructor
      · rintro ⟨hpR, hp_ne⟩
        by_cases h1 : p.1 = q_u.1
        · have h2 : p.2 ≠ q_u.2 := fun h2 => hp_ne (Prod.ext h1 h2)
          rcases lt_or_gt_of_ne h2 with hlt | hgt
          · exact Or.inl (Or.inl (Or.inr ⟨hpR, hlt⟩))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hpR, hgt⟩)))
        · rcases lt_or_gt_of_ne h1 with hlt | hgt
          · exact Or.inr ⟨hpR, hlt⟩
          · exact Or.inl (Or.inr ⟨hpR, hgt⟩)
      · have hSubSu : ∀ q, (q ∈ H_E ∨ q ∈ H_W ∨ q ∈ H_N ∨ q ∈ H_S) → q ∈ S_u := by
          rintro q (⟨hqR, h⟩ | ⟨hqR, h⟩ | ⟨hqR, h⟩ | ⟨hqR, h⟩)
          · exact ⟨hqR, fun heq => by rw [heq] at h; linarith⟩
          · exact ⟨hqR, fun heq => by rw [heq] at h; linarith⟩
          · exact ⟨hqR, fun heq => by rw [heq] at h; linarith⟩
          · exact ⟨hqR, fun heq => by rw [heq] at h; linarith⟩
        rintro ((((hV | hN) | hS) | hE) | hW)
        · rcases hV₀_sub hV with hE | hW
          · exact hSubSu p (Or.inl hE)
          · exact hSubSu p (Or.inr (Or.inl hW))
        · exact hSubSu p (Or.inr (Or.inr (Or.inl hN)))
        · exact hSubSu p (Or.inr (Or.inr (Or.inr hS)))
        · exact hSubSu p (Or.inl hE)
        · exact hSubSu p (Or.inr (Or.inl hW))
    rw [← hEqSu] at hPVNSEW
    refine ⟨S_u, hSu_sub, hPVNSEW, ?_⟩
    intro q_w hqw hqw_ne
    let M_w : ℝ := 1 + |q_w.1 - q_u.1| + |q_w.2 - q_u.2|
    have hMw_pos : 0 < M_w := by
      dsimp [M_w]; linarith [abs_nonneg (q_w.1 - q_u.1), abs_nonneg (q_w.2 - q_u.2)]
    let t_w : ℝ := min 1 (δ_u / M_w)
    have htw_pos : 0 < t_w := lt_min zero_lt_one (div_pos hδ_pos hMw_pos)
    have htw_le1 : t_w ≤ 1 := min_le_left _ _
    have htw_mul : t_w * M_w ≤ δ_u :=
      (le_div_iff₀ hMw_pos).mp (min_le_right _ _)
    let p_w : ℝ × ℝ := (1 - t_w) • q_u + t_w • q_w
    have hpw_seg : p_w ∈ segment ℝ q_u q_w :=
      ⟨1 - t_w, t_w, by linarith, le_of_lt htw_pos, by ring, rfl⟩
    have hpw_sq : p_w ∈ closedSquare2 1 :=
      hSqConv hqu hqw (by linarith) (le_of_lt htw_pos) (by ring)
    rcases abs_le.mp hpw_sq.1 with ⟨hpw1_lo, hpw1_hi⟩
    rcases abs_le.mp hpw_sq.2 with ⟨hpw2_lo, hpw2_hi⟩
    have hd1 : |p_w.1 - q_u.1| ≤ δ_u := by
      have h1 : |p_w.1 - q_u.1| = t_w * |q_w.1 - q_u.1| := by
        have hexp : p_w.1 - q_u.1 = t_w * (q_w.1 - q_u.1) := by dsimp [p_w]; ring
        rw [hexp, abs_mul, abs_of_pos htw_pos]
      have h2 : t_w * |q_w.1 - q_u.1| ≤ t_w * M_w :=
        mul_le_mul_of_nonneg_left (by dsimp [M_w]; linarith [abs_nonneg (q_w.2 - q_u.2)])
          (le_of_lt htw_pos)
      linarith
    have hd2 : |p_w.2 - q_u.2| ≤ δ_u := by
      have h1 : |p_w.2 - q_u.2| = t_w * |q_w.2 - q_u.2| := by
        have hexp : p_w.2 - q_u.2 = t_w * (q_w.2 - q_u.2) := by dsimp [p_w]; ring
        rw [hexp, abs_mul, abs_of_pos htw_pos]
      have h2 : t_w * |q_w.2 - q_u.2| ≤ t_w * M_w :=
        mul_le_mul_of_nonneg_left (by dsimp [M_w]; linarith [abs_nonneg (q_w.1 - q_u.1)])
          (le_of_lt htw_pos)
      linarith
    rcases abs_le.mp hd1 with ⟨hd1_lo, hd1_hi⟩
    rcases abs_le.mp hd2 with ⟨hd2_lo, hd2_hi⟩
    have hpw_Ru : p_w ∈ R_u :=
      ⟨max_le hpw1_lo (by linarith), le_min hpw1_hi (by linarith),
       max_le hpw2_lo (by linarith), le_min hpw2_hi (by linarith)⟩
    have hpw_ne : p_w ≠ q_u := by
      intro heq
      have h1 : t_w * (q_w.1 - q_u.1) = 0 := by
        have := congrArg Prod.fst heq; dsimp [p_w] at this; linarith
      have h2 : t_w * (q_w.2 - q_u.2) = 0 := by
        have := congrArg Prod.snd heq; dsimp [p_w] at this; linarith
      have heq1 : q_w.1 = q_u.1 := by
        linarith [(mul_eq_zero.mp h1).resolve_left (ne_of_gt htw_pos)]
      have heq2 : q_w.2 = q_u.2 := by
        linarith [(mul_eq_zero.mp h2).resolve_left (ne_of_gt htw_pos)]
      exact hqw_ne (Prod.ext heq1 heq2)
    exact ⟨p_w, hpw_seg, hpw_Ru, hpw_ne⟩

  
  
  
  have hDigraphDecomp : ∀ (W : Finset (Fin K₁.n)) (R : Fin K₁.n → Fin K₁.n → Prop),
      W.Nonempty →
      (∀ x y, R x y → x ∈ W ∧ y ∈ W) →
      (∀ x, ¬ R x x) →
      (∀ x y, R x y → ¬ R y x) →
      (∀ x y₁ y₂, R x y₁ → R x y₂ → y₁ = y₂) →
      (∀ x₁ x₂ y, R x₁ y → R x₂ y → x₁ = x₂) →
      (∀ a ∈ W, ∀ b ∈ W, Relation.ReflTransGen (fun x y => R x y ∨ R y x) a b) →
      ((∀ w ∈ W, (∃ y, R w y) ∧ (∃ x, R x w)) →
        ∃ zs : List (Fin K₁.n),
          zs.Nodup ∧
          3 ≤ zs.length ∧
          (∀ w, w ∈ zs ↔ w ∈ W) ∧
          (∀ k : Fin zs.length,
            R (zs[k.val]'k.isLt)
              (zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) ∧
          (∀ x y, R x y →
            ∃ k : Fin zs.length,
              x = zs[k.val]'k.isLt ∧
              y = zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) ∧
      ((∃ w₀ ∈ W, (∃ y, R w₀ y) ∧ ¬ (∃ x, R x w₀)) →
        ∃ zs : List (Fin K₁.n),
          zs.Nodup ∧
          2 ≤ zs.length ∧
          (∀ w, w ∈ zs ↔ w ∈ W) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < zs.length, R (zs[k]'(by omega)) (zs[k + 1]'hk)) ∧
          (∀ x y, R x y → ∃ k : ℕ, ∃ hk : k + 1 < zs.length,
            x = zs[k]'(by omega) ∧ y = zs[k + 1]'hk) ∧
          (∀ k : Fin zs.length,
            ((∃ y, R (zs[k.val]'k.isLt) y) ∧ (∃ x, R x (zs[k.val]'k.isLt))) ↔
              (k.val ≠ 0 ∧ k.val + 1 ≠ zs.length))) := by
    intro W R hNe hDom hIrrefl hAsymm hOutUniq hInUniq hConn
    let f : Fin K₁.n → Fin K₁.n := fun x =>
      if h : ∃ y, R x y then Classical.choose h else x
    have hf_spec : ∀ {x}, (∃ y, R x y) → R x (f x) := by
      intro x hx; dsimp [f]; rw [dif_pos hx]; exact Classical.choose_spec hx
    have hf_mem : ∀ {x}, x ∈ W → f x ∈ W := by
      intro x hx
      by_cases h : ∃ y, R x y
      · exact (hDom x (f x) (hf_spec h)).2
      · dsimp [f]; rw [dif_neg h]; exact hx
    have hf_iter_mem : ∀ (k : ℕ) {x}, x ∈ W → (f^[k] x) ∈ W := by
      intro k
      induction k with
      | zero => intro x hx; exact hx
      | succ m ih => intro x hx; rw [Function.iterate_succ_apply']; exact hf_mem (ih hx)
    refine ⟨?_, ?_⟩
    · intro hAll
      obtain ⟨w₀, hw₀⟩ := hNe
      have hRf : ∀ {x}, x ∈ W → R x (f x) := fun hx => hf_spec (hAll _ hx).1
      have hInjf : ∀ {x₁ x₂}, x₁ ∈ W → x₂ ∈ W → f x₁ = f x₂ → x₁ = x₂ := by
        intro x₁ x₂ hx₁ hx₂ heq
        have h1 : R x₁ (f x₁) := hRf hx₁
        have h2 : R x₂ (f x₁) := heq ▸ hRf hx₂
        exact hInUniq x₁ x₂ (f x₁) h1 h2
      have hCancel : ∀ (i d : ℕ), f^[i] w₀ = f^[i + d] w₀ → w₀ = f^[d] w₀ := by
        intro i
        induction i with
        | zero => intro d h; simpa using h
        | succ m ih =>
          intro d h
          rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
          exact ih d (hInjf (hf_iter_mem m hw₀) (hf_iter_mem (m + d) hw₀) h)
      have hPer : ∃ m : ℕ, 0 < m ∧ f^[m] w₀ = w₀ := by
        let g_p : Fin (W.card + 1) → ↥W := fun k => ⟨f^[k.val] w₀, hf_iter_mem k.val hw₀⟩
        have hNotInj : ¬ Function.Injective g_p := by
          intro hInj
          have hle := Fintype.card_le_of_injective g_p hInj
          rw [Fintype.card_fin, Fintype.card_coe] at hle
          omega
        obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hNotInj
        have hval_eq : f^[i.val] w₀ = f^[j.val] w₀ := Subtype.ext_iff.mp hij_eq
        have hval_ne : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · refine ⟨j.val - i.val, by omega, ?_⟩
          have hadd : j.val = i.val + (j.val - i.val) := by omega
          rw [hadd] at hval_eq
          exact (hCancel i.val (j.val - i.val) hval_eq).symm
        · refine ⟨i.val - j.val, by omega, ?_⟩
          have hadd : i.val = j.val + (i.val - j.val) := by omega
          rw [hadd] at hval_eq
          exact (hCancel j.val (i.val - j.val) hval_eq.symm).symm
      let L : ℕ := @Nat.find (fun m => 0 < m ∧ f^[m] w₀ = w₀) (Classical.decPred _) hPer
      obtain ⟨hL_pos, hL_eq⟩ : 0 < L ∧ f^[L] w₀ = w₀ :=
        @Nat.find_spec (fun m => 0 < m ∧ f^[m] w₀ = w₀) (Classical.decPred _) hPer
      have hL_min : ∀ m < L, ¬ (0 < m ∧ f^[m] w₀ = w₀) :=
        fun m hm => @Nat.find_min (fun m => 0 < m ∧ f^[m] w₀ = w₀) (Classical.decPred _) hPer m hm
      have hL_ge3 : 3 ≤ L := by
        by_contra hlt3
        have hcases : L = 1 ∨ L = 2 := by omega
        rcases hcases with h1 | h2
        · have hf1 : f w₀ = w₀ := by simpa [h1] using hL_eq
          have hR0 : R w₀ (f w₀) := hRf hw₀
          rw [hf1] at hR0
          exact hIrrefl w₀ hR0
        · have hf2 : f (f w₀) = w₀ := by
            have : f^[2] w₀ = w₀ := by rwa [← h2]
            simpa [Function.iterate_succ_apply'] using this
          have hR0 : R w₀ (f w₀) := hRf hw₀
          have hR1 : R (f w₀) (f (f w₀)) := hRf (hf_mem hw₀)
          rw [hf2] at hR1
          exact hAsymm w₀ (f w₀) hR0 hR1
      let zs : List (Fin K₁.n) := (List.range L).map (fun k => f^[k] w₀)
      have hzs_len : zs.length = L := by simp [zs]
      have hzs_get : ∀ (k : ℕ) (hk : k < zs.length), zs[k]'hk = f^[k] w₀ := by
        intro k hk; simp only [zs, List.getElem_map, List.getElem_range]
      have hzs_nodup : zs.Nodup := by
        refine List.Nodup.map_on ?_ (List.nodup_range)
        intro i hi j hj heq
        rw [List.mem_range] at hi hj
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hadd : j = i + (j - i) := by omega
          rw [hadd] at heq
          exact hL_min (j - i) (by omega) ⟨by omega, (hCancel i (j - i) heq).symm⟩
        · have hadd : i = j + (i - j) := by omega
          rw [hadd] at heq
          exact hL_min (i - j) (by omega) ⟨by omega, (hCancel j (i - j) heq.symm).symm⟩
      have hzs_cyc : ∀ k : Fin zs.length,
          R (zs[k.val]'k.isLt)
            (zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
        intro k
        have hkL : k.val < L := by rw [← hzs_len]; exact k.isLt
        rw [hzs_get k.val k.isLt, hzs_get ((k.val + 1) % zs.length)]
        have hmodL : (k.val + 1) % zs.length = (k.val + 1) % L :=
          congrArg ((k.val + 1) % ·) hzs_len
        rw [hmodL]
        by_cases hk1 : k.val + 1 < L
        · rw [Nat.mod_eq_of_lt hk1, Function.iterate_succ_apply']
          exact hRf (hf_iter_mem k.val hw₀)
        · have heqL : k.val + 1 = L := by omega
          rw [heqL, Nat.mod_self]
          have hstep : f (f^[k.val] w₀) = w₀ := by
            calc f (f^[k.val] w₀) = f^[k.val + 1] w₀ :=
                (Function.iterate_succ_apply' f k.val w₀).symm
              _ = f^[L] w₀ := by rw [heqL]
              _ = w₀ := hL_eq
          change R (f^[k.val] w₀) w₀
          have hR_step : R (f^[k.val] w₀) (f (f^[k.val] w₀)) :=
            hRf (hf_iter_mem k.val hw₀)
          rwa [hstep] at hR_step
      have hReachCyc : ∀ w, Relation.ReflTransGen (fun x y => R x y ∨ R y x) w₀ w → w ∈ zs := by
        intro w hWalk
        induction hWalk with
        | refl =>
          have h0 : 0 < zs.length := by omega
          have hget0 : zs[0]'h0 = w₀ := by rw [hzs_get 0 h0]; rfl
          rw [← hget0]; exact List.getElem_mem h0
        | @tail x y _ hstep ih =>
          obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp ih
          rcases hstep with hxy | hyx
          · have hcyc := hzs_cyc ⟨k, hk⟩
            dsimp only at hcyc
            rw [hxk] at hcyc
            have hy_eq := hOutUniq x y _ hxy hcyc
            rw [hy_eq]; exact List.getElem_mem _
          · let k_prev : ℕ := (k + zs.length - 1) % zs.length
            have hk_prev : k_prev < zs.length := Nat.mod_lt _ (by omega)
            have hmod_back : (k_prev + 1) % zs.length = k := by
              dsimp only [k_prev]
              by_cases hk0 : k = 0
              · subst hk0
                have hsub_lt : zs.length - 1 < zs.length := by omega
                rw [Nat.zero_add, Nat.mod_eq_of_lt hsub_lt,
                    show zs.length - 1 + 1 = zs.length by omega, Nat.mod_self]
              · have hrewrite : k + zs.length - 1 = zs.length + (k - 1) := by omega
                rw [hrewrite, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k - 1 < zs.length),
                    show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]
            have hcyc := hzs_cyc ⟨k_prev, hk_prev⟩
            dsimp only at hcyc
            have hidx_eq : zs[(k_prev + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_prev)) =
                zs[k]'hk := by
              congr 1
            rw [hidx_eq, hxk] at hcyc
            have hy_eq := hInUniq y _ x hyx hcyc
            rw [hy_eq]; exact List.getElem_mem hk_prev
      have hzs_iff : ∀ w, w ∈ zs ↔ w ∈ W := by
        intro w
        constructor
        · intro hw_zs
          rcases List.mem_map.mp hw_zs with ⟨k, _, rfl⟩
          exact hf_iter_mem k hw₀
        · intro hw_W
          exact hReachCyc w (hConn w₀ hw₀ w hw_W)
      refine ⟨zs, hzs_nodup, by omega, hzs_iff, hzs_cyc, ?_⟩
      intro x y hxy
      have hx_zs : x ∈ zs := (hzs_iff x).mpr (hDom x y hxy).1
      obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hx_zs
      have hcyc := hzs_cyc ⟨k, hk⟩
      dsimp only at hcyc
      have hy_eq := hOutUniq x y _ hxy (hxk.symm ▸ hcyc)
      exact ⟨⟨k, hk⟩, hxk.symm, hy_eq⟩
    · rintro ⟨w₀, hw₀_W, hw₀_out, hw₀_no_in⟩
      have hPrefixInj : ∀ (N : ℕ), (∀ m < N, ∃ y, R (f^[m] w₀) y) →
          ∀ i j : ℕ, i < j → j ≤ N → f^[i] w₀ ≠ f^[j] w₀ := by
        intro N hAct i
        induction i with
        | zero =>
          intro j hij hjN heq
          have hj1 : j = (j - 1) + 1 := by omega
          rw [hj1, Function.iterate_succ_apply'] at heq
          have hR_prev : R (f^[j - 1] w₀) (f (f^[j - 1] w₀)) :=
            hf_spec (hAct (j - 1) (by omega))
          rw [← heq] at hR_prev
          exact hw₀_no_in ⟨f^[j - 1] w₀, hR_prev⟩
        | succ i' ih =>
          intro j hij hjN heq
          have hj1 : j = (j - 1) + 1 := by omega
          have h1 : R (f^[i'] w₀) (f (f^[i'] w₀)) := hf_spec (hAct i' (by omega))
          have h2 : R (f^[j - 1] w₀) (f (f^[j - 1] w₀)) := hf_spec (hAct (j - 1) (by omega))
          have hfeq : f (f^[i'] w₀) = f (f^[j - 1] w₀) := by
            have lhs : f^[i' + 1] w₀ = f (f^[i'] w₀) := Function.iterate_succ_apply' f i' w₀
            have rhs : f^[j] w₀ = f (f^[j - 1] w₀) := by
              conv_lhs => rw [hj1]
              exact Function.iterate_succ_apply' f (j - 1) w₀
            rw [← lhs, ← rhs, heq]
          rw [← hfeq] at h2
          exact ih (j - 1) (by omega) (by omega) (hInUniq _ _ _ h1 h2)
      have hStop : ∃ m : ℕ, ¬ (∃ y, R (f^[m] w₀) y) := by
        by_contra hNoStop
        push_neg at hNoStop
        let g_p : Fin (W.card + 1) → ↥W := fun k => ⟨f^[k.val] w₀, hf_iter_mem k.val hw₀_W⟩
        have hInj : Function.Injective g_p := by
          intro i j hij
          have hval_eq : f^[i.val] w₀ = f^[j.val] w₀ := Subtype.ext_iff.mp hij
          by_contra hne
          have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hval_ne with hlt | hgt
          · exact hPrefixInj W.card (fun m _ => hNoStop m) i.val j.val hlt (by omega) hval_eq
          · exact hPrefixInj W.card (fun m _ => hNoStop m) j.val i.val hgt (by omega) hval_eq.symm
        have hle := Fintype.card_le_of_injective g_p hInj
        rw [Fintype.card_fin, Fintype.card_coe] at hle
        omega
      let M : ℕ := @Nat.find (fun m => ¬ ∃ y, R (f^[m] w₀) y) (Classical.decPred _) hStop
      have hM_stop : ¬ ∃ y, R (f^[M] w₀) y :=
        @Nat.find_spec (fun m => ¬ ∃ y, R (f^[m] w₀) y) (Classical.decPred _) hStop
      have hM_act : ∀ m < M, ∃ y, R (f^[m] w₀) y := by
        intro m hm
        exact Classical.not_not.mp
          (@Nat.find_min (fun m => ¬ ∃ y, R (f^[m] w₀) y) (Classical.decPred _) hStop m hm)
      have hM_pos : 0 < M := by
        by_contra h0
        have hm0 : M = 0 := by omega
        exact hM_stop (hm0 ▸ hw₀_out)
      let zs : List (Fin K₁.n) := (List.range (M + 1)).map (fun k => f^[k] w₀)
      have hzs_len : zs.length = M + 1 := by simp [zs]
      have hzs_get : ∀ (k : ℕ) (hk : k < zs.length), zs[k]'hk = f^[k] w₀ := by
        intro k hk; simp only [zs, List.getElem_map, List.getElem_range]
      have hzs_nodup : zs.Nodup := by
        refine List.Nodup.map_on ?_ (List.nodup_range)
        intro i hi j hj heq
        rw [List.mem_range] at hi hj
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hPrefixInj M hM_act i j hlt (by omega) heq
        · exact hPrefixInj M hM_act j i hgt (by omega) heq.symm
      have hzs_step : ∀ (k : ℕ) (hk : k + 1 < zs.length),
          R (zs[k]'(by omega)) (zs[k + 1]'hk) := by
        intro k hk
        rw [hzs_get k (by omega), hzs_get (k + 1) hk, Function.iterate_succ_apply']
        exact hf_spec (hM_act k (by omega))
      have hReachPath : ∀ w, Relation.ReflTransGen (fun x y => R x y ∨ R y x) w₀ w → w ∈ zs := by
        intro w hWalk
        induction hWalk with
        | refl =>
          have h0 : 0 < zs.length := by omega
          have hget0 : zs[0]'h0 = w₀ := by rw [hzs_get 0 h0]; rfl
          rw [← hget0]; exact List.getElem_mem h0
        | @tail x y _ hstep ih =>
          obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp ih
          rcases hstep with hxy | hyx
          · have hk_lt_M : k < M := by
              by_contra hge
              have hkM : k = M := by omega
              have hgetM : zs[k]'hk = f^[M] w₀ := by rw [hzs_get k hk, hkM]
              rw [hxk] at hgetM
              exact hM_stop ⟨y, hgetM ▸ hxy⟩
            have hk1 : k + 1 < zs.length := by omega
            have hst := hzs_step k hk1
            rw [hxk] at hst
            have hy_eq := hOutUniq x y _ hxy hst
            rw [hy_eq]; exact List.getElem_mem hk1
          · have hk_pos : 0 < k := by
              by_contra hle0
              have hk0 : k = 0 := by omega
              have hget0 : zs[k]'hk = w₀ := by rw [hzs_get k hk, hk0]; rfl
              rw [hxk] at hget0
              exact hw₀_no_in ⟨y, hget0 ▸ hyx⟩
            have hkm1 : (k - 1) + 1 < zs.length := by omega
            have hst := hzs_step (k - 1) hkm1
            have hidx_eq : zs[(k - 1) + 1]'hkm1 = zs[k]'hk := by
              congr 1; omega
            rw [hidx_eq, hxk] at hst
            have hy_eq := hInUniq y _ x hyx hst
            rw [hy_eq]; exact List.getElem_mem (by omega : k - 1 < zs.length)
      have hzs_iff : ∀ w, w ∈ zs ↔ w ∈ W := by
        intro w
        constructor
        · intro hw_zs
          rcases List.mem_map.mp hw_zs with ⟨k, _, rfl⟩
          exact hf_iter_mem k hw₀_W
        · intro hw_W
          exact hReachPath w (hConn w₀ hw₀_W w hw_W)
      refine ⟨zs, hzs_nodup, by omega, hzs_iff, hzs_step, ?_, ?_⟩
      · intro x y hxy
        have hx_zs : x ∈ zs := (hzs_iff x).mpr (hDom x y hxy).1
        obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hx_zs
        have hk_lt_M : k < M := by
          by_contra hge
          have hkM : k = M := by omega
          have hgetM : zs[k]'hk = f^[M] w₀ := by rw [hzs_get k hk, hkM]
          rw [hxk] at hgetM
          exact hM_stop ⟨y, hgetM ▸ hxy⟩
        have hk1 : k + 1 < zs.length := by omega
        have hy_eq := hOutUniq x y _ hxy (hxk.symm ▸ hzs_step k hk1)
        exact ⟨k, hk1, hxk.symm, hy_eq⟩
      · intro k
        constructor
        · rintro ⟨hout, hin⟩
          refine ⟨?_, ?_⟩
          · intro hk0
            have hget0 : zs[k.val]'k.isLt = w₀ := by
              rw [hzs_get k.val k.isLt, hk0]; rfl
            rw [hget0] at hin
            exact hw₀_no_in hin
          · intro hkM1
            have hkM : k.val = M := by omega
            have hgetM : zs[k.val]'k.isLt = f^[M] w₀ := by
              rw [hzs_get k.val k.isLt, hkM]
            rw [hgetM] at hout
            exact hM_stop hout
        · rintro ⟨hk0, hkM1⟩
          have hk1 : k.val + 1 < zs.length := by omega
          have hkm1_1 : (k.val - 1) + 1 < zs.length := by omega
          refine ⟨⟨zs[k.val + 1]'hk1, hzs_step k.val hk1⟩, ?_⟩
          refine ⟨zs[k.val - 1]'(by omega), ?_⟩
          have hst := hzs_step (k.val - 1) hkm1_1
          have hidx_eq : zs[(k.val - 1) + 1]'hkm1_1 = zs[k.val]'k.isLt := by
            congr 1; omega
          rwa [hidx_eq] at hst

  
  
  
  have hClosedList : ∀ L : List (Fin K₁.n × Fin K₁.n × Fin K₁.n),
      IsClosed (⋃ τ ∈ L, triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2)) := by
    intro L
    induction L with
    | nil => simp
    | cons τ τs ih =>
      have hEq : (⋃ s ∈ τ :: τs, triHull2D (qPos s.1, qPos s.2.1, qPos s.2.2)) =
          triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) ∪
          (⋃ s ∈ τs, triHull2D (qPos s.1, qPos s.2.1, qPos s.2.2)) := by
        ext p; simp
      rw [hEq]
      exact (hTriClosed _ _ _).union ih

  have hExFan : ∀ u ∈ DVerts,
      ∃ zs : List (Fin K₁.n),
        (zs.Nodup ∧ u ∉ zs ∧ (∀ w ∈ zs, w ∈ DVerts) ∧
         (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
           3 ≤ zs.length ∧
           (∀ w ∈ DVerts, w ≠ u →
             (w ∈ zs ↔ ∃ τ ∈ dTris, ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ)) ∧
           (∀ k : Fin zs.length,
             let w₁ := zs[k.val]'k.isLt
             let w₂ := zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
             0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
             ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂})) ∧
         (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
           2 ≤ zs.length ∧
           (∀ w ∈ DVerts, w ≠ u →
             (w ∈ zs ↔ ∃ τ ∈ dTris, ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ)) ∧
           (∀ k : ℕ, ∀ hk : k + 1 < zs.length,
             let w₁ := zs[k]'(by omega)
             let w₂ := zs[k + 1]'hk
             0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
             ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂}) ∧
           (∀ k : Fin zs.length,
             (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧
               ({u, zs[k.val]'k.isLt} : Finset (Fin K₁.n)) ⊆ f) ↔
               (k.val = 0 ∨ k.val + 1 = zs.length)))) ∧
        ((max (|(qPos u).1|) (|(qPos u).2|) < 1 →
          ∀ τ ∈ dTris, u ∈ dTriFinset τ →
            ∃ k : Fin zs.length,
              dTriFinset τ = {u, zs[k.val]'k.isLt,
                zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}) ∧
         (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
          ∀ τ ∈ dTris, u ∈ dTriFinset τ →
            ∃ k : ℕ, ∃ hk : k + 1 < zs.length,
              dTriFinset τ = {u, zs[k]'(by omega), zs[k + 1]'hk})) := by
    intro u hu
    let W_u : Finset (Fin K₁.n) :=
      (DVerts.erase u).filter (fun w => ∃ τ ∈ dTris, ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ)
    have hMemWu : ∀ w, w ∈ W_u ↔
        (w ∈ DVerts ∧ w ≠ u ∧ ∃ τ ∈ dTris, ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ) := by
      intro w
      simp only [W_u, Finset.mem_filter, Finset.mem_erase]
      tauto
    let SpokeStep : Fin K₁.n → Fin K₁.n → Prop := fun w₁ w₂ =>
      w₁ ∈ W_u ∧ w₂ ∈ W_u ∧
      0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
      ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂}

    have hTriToStep : ∀ τ ∈ dTris, u ∈ dTriFinset τ →
        ∃ w₁ w₂ : Fin K₁.n, SpokeStep w₁ w₂ ∧ dTriFinset τ = {u, w₁, w₂} := by
      intro τ hτ hu_τ
      obtain ⟨hdet, hab, hac, hbc, _, hsubD⟩ := hTriBasic τ hτ
      have hu_cases : u = τ.1 ∨ u = τ.2.1 ∨ u = τ.2.2 := by
        simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hu_τ
      rcases hu_cases with rfl | rfl | rfl
      · have hset : dTriFinset τ = {τ.1, τ.2.1, τ.2.2} := rfl
        have hw1 : τ.2.1 ∈ W_u := (hMemWu _).mpr ⟨hsubD (by simp [dTriFinset]), hab.symm,
          τ, hτ, fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [dTriFinset]⟩
        have hw2 : τ.2.2 ∈ W_u := (hMemWu _).mpr ⟨hsubD (by simp [dTriFinset]), hac.symm,
          τ, hτ, fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [dTriFinset]⟩
        exact ⟨τ.2.1, τ.2.2, ⟨hw1, hw2, hdet, τ, hτ, hset⟩, hset⟩
      · have hset : dTriFinset τ = {τ.2.1, τ.2.2, τ.1} := by
          ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        have hdet' : 0 < det2D (qPos τ.2.2 - qPos τ.2.1) (qPos τ.1 - qPos τ.2.1) := by
          have : det2D (qPos τ.2.2 - qPos τ.2.1) (qPos τ.1 - qPos τ.2.1) =
              det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by dsimp [det2D]; ring
          linarith
        have hw1 : τ.2.2 ∈ W_u := (hMemWu _).mpr ⟨hsubD (by simp [dTriFinset]), hbc.symm,
          τ, hτ, fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [dTriFinset]⟩
        have hw2 : τ.1 ∈ W_u := (hMemWu _).mpr ⟨hsubD (by simp [dTriFinset]), hab,
          τ, hτ, fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [dTriFinset]⟩
        exact ⟨τ.2.2, τ.1, ⟨hw1, hw2, hdet', τ, hτ, hset⟩, hset⟩
      · have hset : dTriFinset τ = {τ.2.2, τ.1, τ.2.1} := by
          ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        have hdet' : 0 < det2D (qPos τ.1 - qPos τ.2.2) (qPos τ.2.1 - qPos τ.2.2) := by
          have : det2D (qPos τ.1 - qPos τ.2.2) (qPos τ.2.1 - qPos τ.2.2) =
              det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by dsimp [det2D]; ring
          linarith
        have hw1 : τ.1 ∈ W_u := (hMemWu _).mpr ⟨hsubD (by simp [dTriFinset]), hac,
          τ, hτ, fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [dTriFinset]⟩
        have hw2 : τ.2.1 ∈ W_u := (hMemWu _).mpr ⟨hsubD (by simp [dTriFinset]), hbc,
          τ, hτ, fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [dTriFinset]⟩
        exact ⟨τ.1, τ.2.1, ⟨hw1, hw2, hdet', τ, hτ, hset⟩, hset⟩

    have hWu_ne : W_u.Nonempty := by
      obtain ⟨τ₀, hτ₀, hu_τ₀⟩ := (hDVerts u).mp hu
      obtain ⟨w₁, _, hst, _⟩ := hTriToStep τ₀ hτ₀ hu_τ₀
      exact ⟨w₁, hst.1⟩

    have hStepDom : ∀ x y, SpokeStep x y → x ∈ W_u ∧ y ∈ W_u :=
      fun _ _ h => ⟨h.1, h.2.1⟩

    have hStepIrrefl : ∀ x, ¬ SpokeStep x x := by
      rintro x ⟨_, _, hdet, _⟩
      dsimp [det2D] at hdet; linarith

    have hStepAsymm : ∀ x y, SpokeStep x y → ¬ SpokeStep y x := by
      rintro x y ⟨_, _, hdet1, _⟩ ⟨_, _, hdet2, _⟩
      dsimp [det2D] at hdet1 hdet2; linarith

    have hStepOutUniq : ∀ w z₁ z₂, SpokeStep w z₁ → SpokeStep w z₂ → z₁ = z₂ := by
      rintro w z₁ z₂ ⟨_, hz₁_W, hdet₁, τ₁, hτ₁, hset₁⟩ ⟨_, _, hdet₂, τ₂, hτ₂, hset₂⟩
      obtain ⟨δ₁, hδ₁, hp₁⟩ := (hMidPerturb τ₁ hτ₁ u w z₁ hset₁ hdet₁).1
      obtain ⟨δ₂, hδ₂, hp₂⟩ := (hMidPerturb τ₂ hτ₂ u w z₂ hset₂ hdet₂).1
      let δ := min δ₁ δ₂ / 2
      have hδ_pos : 0 < δ := div_pos (lt_min hδ₁ hδ₂) (by norm_num)
      have hδ_1 : δ ∈ Set.Ioo (0 : ℝ) δ₁ := ⟨hδ_pos, by have := min_le_left δ₁ δ₂; dsimp [δ]; linarith⟩
      have hδ_2 : δ ∈ Set.Ioo (0 : ℝ) δ₂ := ⟨hδ_pos, by have := min_le_right δ₁ δ₂; dsimp [δ]; linarith⟩
      have hτ_eq : τ₁ = τ₂ := hIntUniq τ₁ hτ₁ τ₂ hτ₂ ⟨_, hp₁ δ hδ_1, hp₂ δ hδ_2⟩
      rw [hτ_eq, hset₂] at hset₁
      have hz₁_in : z₁ ∈ ({u, w, z₂} : Finset (Fin K₁.n)) := by rw [hset₁]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁_in
      rcases hz₁_in with rfl | rfl | rfl
      · exact False.elim (((hMemWu z₁).mp hz₁_W).2.1 rfl)
      · dsimp [det2D] at hdet₁; linarith
      · rfl

    have hStepInUniq : ∀ w₁ w₂ z, SpokeStep w₁ z → SpokeStep w₂ z → w₁ = w₂ := by
      rintro w₁ w₂ z ⟨hw₁_W, _, hdet₁, τ₁, hτ₁, hset₁⟩ ⟨_, _, hdet₂, τ₂, hτ₂, hset₂⟩
      obtain ⟨δ₁, hδ₁, hp₁⟩ := (hMidPerturb τ₁ hτ₁ u w₁ z hset₁ hdet₁).2
      obtain ⟨δ₂, hδ₂, hp₂⟩ := (hMidPerturb τ₂ hτ₂ u w₂ z hset₂ hdet₂).2
      let δ := min δ₁ δ₂ / 2
      have hδ_pos : 0 < δ := div_pos (lt_min hδ₁ hδ₂) (by norm_num)
      have hδ_1 : δ ∈ Set.Ioo (0 : ℝ) δ₁ := ⟨hδ_pos, by have := min_le_left δ₁ δ₂; dsimp [δ]; linarith⟩
      have hδ_2 : δ ∈ Set.Ioo (0 : ℝ) δ₂ := ⟨hδ_pos, by have := min_le_right δ₁ δ₂; dsimp [δ]; linarith⟩
      have hτ_eq : τ₁ = τ₂ := hIntUniq τ₁ hτ₁ τ₂ hτ₂ ⟨_, hp₁ δ hδ_1, hp₂ δ hδ_2⟩
      rw [hτ_eq, hset₂] at hset₁
      have hw₁_in : w₁ ∈ ({u, w₂, z} : Finset (Fin K₁.n)) := by rw [hset₁]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_in
      rcases hw₁_in with rfl | rfl | rfl
      · exact False.elim (((hMemWu w₁).mp hw₁_W).2.1 rfl)
      · rfl
      · dsimp [det2D] at hdet₁; linarith

    let K_away : Set (ℝ × ℝ) :=
      ⋃ τ ∈ dTris.filter (fun τ => !decide (u ∈ dTriFinset τ)),
        triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2)
    have hClosed_away : IsClosed K_away := hClosedList _
    have hu_not_away : qPos u ∉ K_away := by
      intro hmem
      obtain ⟨τ, hτ_filt, hqu_in⟩ := Set.mem_iUnion₂.mp hmem
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hτ_filt
      exact hτ_filt.2 (((hVertConf u hu).2.2 τ hτ_filt.1).mp hqu_in)

    have hConnWu : ∀ a ∈ W_u, ∀ b ∈ W_u,
        Relation.ReflTransGen (fun x y => SpokeStep x y ∨ SpokeStep y x) a b := by
      intro a ha b hb
      by_contra hNotConn
      let SymStep : Fin K₁.n → Fin K₁.n → Prop := fun x y => SpokeStep x y ∨ SpokeStep y x
      let ReachA : Fin K₁.n → Prop := fun x => Relation.ReflTransGen SymStep a x
      have hTriAllOrNone : ∀ τ ∈ dTris, u ∈ dTriFinset τ →
          (∃ w ∈ dTriFinset τ, w ≠ u ∧ ReachA w) →
          ∀ w' ∈ dTriFinset τ, w' ≠ u → ReachA w' := by
        rintro τ hτ hu_τ ⟨w, hw_τ, hwu, hRw⟩ w' hw'_τ hw'u
        obtain ⟨w₁, w₂, hst12, hset⟩ := hTriToStep τ hτ hu_τ
        rw [hset] at hw_τ hw'_τ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_τ hw'_τ
        rcases hw_τ with rfl | rfl | rfl
        · exact absurd rfl hwu
        · rcases hw'_τ with rfl | rfl | rfl
          · exact absurd rfl hw'u
          · exact hRw
          · exact hRw.tail (Or.inl hst12)
        · rcases hw'_τ with rfl | rfl | rfl
          · exact absurd rfl hw'u
          · exact hRw.tail (Or.inr hst12)
          · exact hRw
      obtain ⟨S_u, hSu_sub, hSu_pre, hSu_seg⟩ :=
        hPuncNhd (qPos u) (hVertConf u hu).1 K_away hClosed_away hu_not_away
      let incTris := dTris.filter (fun τ => decide (u ∈ dTriFinset τ))
      let trisA := incTris.filter
        (fun τ => @decide (∃ w ∈ dTriFinset τ, w ≠ u ∧ ReachA w) (Classical.propDecidable _))
      let trisB := incTris.filter
        (fun τ => !@decide (∃ w ∈ dTriFinset τ, w ≠ u ∧ ReachA w) (Classical.propDecidable _))
      let C_A : Set (ℝ × ℝ) := ⋃ τ ∈ trisA, triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2)
      let C_B : Set (ℝ × ℝ) := ⋃ τ ∈ trisB, triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2)
      have hClA : IsClosed C_A := hClosedList _
      have hClB : IsClosed C_B := hClosedList _
      have hSu_cov : S_u ⊆ C_A ∪ C_B := by
        intro p hp
        have hp_sq : p ∈ closedSquare2 1 := (hSu_sub hp).1
        have hp_not_away : p ∉ K_away := fun h => (hSu_sub hp).2 (Or.inl h)
        rw [hSqTri.2.2] at hp_sq
        obtain ⟨_, hT_map, hp_hull⟩ := hp_sq
        rcases List.mem_map.mp hT_map with ⟨τ, hτ, rfl⟩
        have hu_τ : u ∈ dTriFinset τ := by
          by_contra hnu
          apply hp_not_away
          refine Set.mem_iUnion₂.mpr ⟨τ, ?_, hp_hull⟩
          simp [hτ, hnu]
        have hτ_inc : τ ∈ incTris := by simp [incTris, hτ, hu_τ]
        by_cases hR : ∃ w ∈ dTriFinset τ, w ≠ u ∧ ReachA w
        · left
          refine Set.mem_iUnion₂.mpr ⟨τ, List.mem_filter.mpr ⟨hτ_inc, ?_⟩, hp_hull⟩
          exact @decide_eq_true _ (Classical.propDecidable _) hR
        · right
          refine Set.mem_iUnion₂.mpr ⟨τ, List.mem_filter.mpr ⟨hτ_inc, ?_⟩, hp_hull⟩
          simp [@decide_eq_false _ (Classical.propDecidable _) hR]
      have hNeA : (S_u ∩ C_A).Nonempty := by
        obtain ⟨ha_D, ha_ne, τ_a, hτ_a, hua_sub⟩ := (hMemWu a).mp ha
        have hqa_ne : qPos a ≠ qPos u := fun h => ha_ne (hInjQ ha_D hu h)
        obtain ⟨p_a, hp_seg, hp_Su⟩ := hSu_seg (qPos a) (hVertConf a ha_D).1 hqa_ne
        have hu_in : qPos u ∈ triHull2D (qPos τ_a.1, qPos τ_a.2.1, qPos τ_a.2.2) :=
          ((hVertConf u hu).2.2 τ_a hτ_a).mpr (hua_sub (by simp))
        have ha_in : qPos a ∈ triHull2D (qPos τ_a.1, qPos τ_a.2.1, qPos τ_a.2.2) :=
          ((hVertConf a ha_D).2.2 τ_a hτ_a).mpr (hua_sub (by simp))
        have hp_hull : p_a ∈ triHull2D (qPos τ_a.1, qPos τ_a.2.1, qPos τ_a.2.2) :=
          (convex_convexHull ℝ _).segment_subset hu_in ha_in hp_seg
        have hExR : ∃ w ∈ dTriFinset τ_a, w ≠ u ∧ ReachA w :=
          ⟨a, hua_sub (by simp), ha_ne, Relation.ReflTransGen.refl⟩
        have hτa_A : τ_a ∈ trisA := by
          refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hτ_a, decide_eq_true_eq.mpr (hua_sub (by simp))⟩, ?_⟩
          exact @decide_eq_true _ (Classical.propDecidable _) hExR
        exact ⟨p_a, hp_Su, Set.mem_iUnion₂.mpr ⟨τ_a, hτa_A, hp_hull⟩⟩
      have hNeB : (S_u ∩ C_B).Nonempty := by
        obtain ⟨hb_D, hb_ne, τ_b, hτ_b, hub_sub⟩ := (hMemWu b).mp hb
        have hqb_ne : qPos b ≠ qPos u := fun h => hb_ne (hInjQ hb_D hu h)
        obtain ⟨p_b, hp_seg, hp_Su⟩ := hSu_seg (qPos b) (hVertConf b hb_D).1 hqb_ne
        have hu_in : qPos u ∈ triHull2D (qPos τ_b.1, qPos τ_b.2.1, qPos τ_b.2.2) :=
          ((hVertConf u hu).2.2 τ_b hτ_b).mpr (hub_sub (by simp))
        have hb_in : qPos b ∈ triHull2D (qPos τ_b.1, qPos τ_b.2.1, qPos τ_b.2.2) :=
          ((hVertConf b hb_D).2.2 τ_b hτ_b).mpr (hub_sub (by simp))
        have hp_hull : p_b ∈ triHull2D (qPos τ_b.1, qPos τ_b.2.1, qPos τ_b.2.2) :=
          (convex_convexHull ℝ _).segment_subset hu_in hb_in hp_seg
        have hNotExR : ¬ (∃ w ∈ dTriFinset τ_b, w ≠ u ∧ ReachA w) := by
          intro hex
          exact hNotConn (hTriAllOrNone τ_b hτ_b (hub_sub (by simp)) hex b (hub_sub (by simp)) hb_ne)
        have hτb_B : τ_b ∈ trisB := by
          refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hτ_b, decide_eq_true_eq.mpr (hub_sub (by simp))⟩, ?_⟩
          simp [@decide_eq_false _ (Classical.propDecidable _) hNotExR]
        exact ⟨p_b, hp_Su, Set.mem_iUnion₂.mpr ⟨τ_b, hτb_B, hp_hull⟩⟩
      obtain ⟨p, hp_Su, hp_CA, hp_CB⟩ :=
        isPreconnected_closed_iff.mp hSu_pre C_A C_B hClA hClB hSu_cov hNeA hNeB
      have hp_ne_u : p ≠ qPos u := fun h => (hSu_sub hp_Su).2 (Or.inr h)
      obtain ⟨τ₁, hτ₁_A, hp₁⟩ := Set.mem_iUnion₂.mp hp_CA
      obtain ⟨τ₂, hτ₂_B, hp₂⟩ := Set.mem_iUnion₂.mp hp_CB
      obtain ⟨hτ₁_inc, hτ₁_dec⟩ := List.mem_filter.mp hτ₁_A
      obtain ⟨hτ₂_inc, hτ₂_dec⟩ := List.mem_filter.mp hτ₂_B
      obtain ⟨hτ₁, hu₁_dec⟩ := List.mem_filter.mp hτ₁_inc
      obtain ⟨hτ₂, hu₂_dec⟩ := List.mem_filter.mp hτ₂_inc
      have hu₁ : u ∈ dTriFinset τ₁ := decide_eq_true_eq.mp hu₁_dec
      have hu₂ : u ∈ dTriFinset τ₂ := decide_eq_true_eq.mp hu₂_dec
      have hEx₁ : ∃ w ∈ dTriFinset τ₁, w ≠ u ∧ ReachA w := by
        simpa only [decide_eq_true_eq] using hτ₁_dec
      have hNotEx₂ : ¬ (∃ w ∈ dTriFinset τ₂, w ≠ u ∧ ReachA w) := by
        simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hτ₂_dec
      obtain ⟨w_sh, _, hw_ne, hw_sub₁, hw_sub₂⟩ :=
        hInterConf u hu τ₁ hτ₁ τ₂ hτ₂ hu₁ hu₂ p ⟨hp₁, hp₂⟩ hp_ne_u
      have hRw : ReachA w_sh := hTriAllOrNone τ₁ hτ₁ hu₁ hEx₁ w_sh (hw_sub₁ (by simp)) hw_ne
      exact hNotEx₂ ⟨w_sh, hw_sub₂ (by simp), hw_ne, hRw⟩

    have hSpokeDichot : ∀ w ∈ W_u,
        ((∃ y, SpokeStep w y) ∧ (∃ x, SpokeStep x w)) ↔
          ¬ (segment ℝ (qPos u) (qPos w) ⊆ sqBdry) := by
      intro w hw_Wu
      obtain ⟨hw_D, hw_ne, τ₀, hτ₀, huw_sub₀⟩ := (hMemWu w).mp hw_Wu
      have hqu_sq : qPos u ∈ closedSquare2 1 := (hVertConf u hu).1
      have hqw_sq : qPos w ∈ closedSquare2 1 := (hVertConf w hw_D).1
      have hquw_ne : qPos u ≠ qPos w := fun h => hw_ne.symm (hInjQ hu hw_D h)
      set m : ℝ × ℝ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w
      set v : ℝ × ℝ := qPos w - qPos u
      set n_L : ℝ × ℝ := (-v.2, v.1)
      constructor
      · rintro ⟨⟨z₁, _, _, hdet₁, τ₁, hτ₁, hset₁⟩, ⟨z₂, _, _, hdet₂, τ₂, hτ₂, hset₂⟩⟩ hSubBdry
        obtain ⟨δ₁, hδ₁, hp₁⟩ := (hMidPerturb τ₁ hτ₁ u w z₁ hset₁ hdet₁).1
        obtain ⟨δ₂, hδ₂, hp₂⟩ := (hMidPerturb τ₂ hτ₂ u z₂ w hset₂ hdet₂).2
        let δ := min δ₁ δ₂ / 2
        have hδ_pos : 0 < δ := div_pos (lt_min hδ₁ hδ₂) (by norm_num)
        have hδ_1 : δ ∈ Set.Ioo (0 : ℝ) δ₁ := ⟨hδ_pos, by have := min_le_left δ₁ δ₂; dsimp [δ]; linarith⟩
        have hδ_2 : δ ∈ Set.Ioo (0 : ℝ) δ₂ := ⟨hδ_pos, by have := min_le_right δ₁ δ₂; dsimp [δ]; linarith⟩
        have hIn1 : m + δ • n_L ∈ closedSquare2 1 := by
          rw [hSqTri.2.2]
          exact ⟨_, List.mem_map.mpr ⟨τ₁, hτ₁, rfl⟩, interior_subset (hp₁ δ hδ_1)⟩
        have hIn2 : m - δ • n_L ∈ closedSquare2 1 := by
          rw [hSqTri.2.2]
          exact ⟨_, List.mem_map.mpr ⟨τ₂, hτ₂, rfl⟩, interior_subset (hp₂ δ hδ_2)⟩
        exact ((hSegBdry (qPos u) (qPos w) hqu_sq hqw_sq hquw_ne).2.2 hSubBdry).2 δ hδ_pos ⟨hIn1, hIn2⟩
      · intro hNotBdry
        let K_not : Set (ℝ × ℝ) :=
          ⋃ τ ∈ dTris.filter (fun τ => !decide (({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ)),
            triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2)
        have hCl_not : IsClosed K_not := hClosedList _
        have hm_not : m ∉ K_not := by
          intro hmem
          obtain ⟨τ, hτ_filt, hm_in⟩ := Set.mem_iUnion₂.mp hmem
          simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hτ_filt
          exact hτ_filt.2
            ((hEdgeConf τ₀ hτ₀ u (huw_sub₀ (by simp)) w (huw_sub₀ (by simp)) hw_ne.symm τ hτ_filt.1).mp hm_in)
        obtain ⟨δ, hδ, ⟨hp_sq, hp_not⟩, ⟨hm_sq, hm_not'⟩⟩ :=
          (hSegBdry (qPos u) (qPos w) hqu_sq hqw_sq hquw_ne).2.1 hNotBdry K_not hCl_not hm_not
        have hv_sq : 0 < v.1 ^ 2 + v.2 ^ 2 := by
          by_contra hle
          have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
          have hv2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
          exact hquw_ne (Prod.ext (by dsimp [v] at hv1; linarith) (by dsimp [v] at hv2; linarith))
        refine ⟨?_, ?_⟩
        · rw [hSqTri.2.2] at hp_sq
          obtain ⟨_, hTp_map, hp_hull⟩ := hp_sq
          rcases List.mem_map.mp hTp_map with ⟨τ_p, hτ_p, rfl⟩
          have huw_p : ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ_p := by
            by_contra hnsub
            apply hp_not
            refine Set.mem_iUnion₂.mpr ⟨τ_p, ?_, hp_hull⟩
            simp [hτ_p, hnsub]
          obtain ⟨z_p, hz_pD, hz_pu, hz_pw, hset_p⟩ :=
            hThirdVert τ_p hτ_p u (huw_p (by simp)) w (huw_p (by simp)) hw_ne.symm
          rw [hHullOfFinsetEq τ_p u w z_p hset_p] at hp_hull
          obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hp_comb⟩ := (hTriHull3_iff _ _ _ _).mp hp_hull
          have hα_eq : α = 1 - β - γ := by linarith
          have hdet_lhs : det2D v (m + δ • n_L - qPos u) = δ * (v.1 ^ 2 + v.2 ^ 2) := by
            dsimp [m, v, n_L, det2D]; ring
          have hdet_rhs : det2D v (m + δ • n_L - qPos u) = γ * det2D v (qPos z_p - qPos u) := by
            rw [hp_comb, hα_eq]; dsimp [v, det2D]; ring
          have hmul_pos : 0 < γ * det2D v (qPos z_p - qPos u) := by
            rw [← hdet_rhs, hdet_lhs]; exact mul_pos hδ hv_sq
          have hdet_pos : 0 < det2D v (qPos z_p - qPos u) := by
            rcases eq_or_lt_of_le hγ with rfl | hγ_pos
            · rw [zero_mul] at hmul_pos; linarith
            · nlinarith
          have hzp_Wu : z_p ∈ W_u := (hMemWu z_p).mpr ⟨hz_pD, hz_pu, τ_p, hτ_p,
            fun x hx => by rw [hset_p]; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> tauto⟩
          exact ⟨z_p, hw_Wu, hzp_Wu, hdet_pos, τ_p, hτ_p, hset_p⟩
        · rw [hSqTri.2.2] at hm_sq
          obtain ⟨_, hTm_map, hm_hull⟩ := hm_sq
          rcases List.mem_map.mp hTm_map with ⟨τ_m, hτ_m, rfl⟩
          have huw_m : ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ_m := by
            by_contra hnsub
            apply hm_not'
            refine Set.mem_iUnion₂.mpr ⟨τ_m, ?_, hm_hull⟩
            simp [hτ_m, hnsub]
          obtain ⟨z_m, hz_mD, hz_mu, hz_mw, hset_m⟩ :=
            hThirdVert τ_m hτ_m u (huw_m (by simp)) w (huw_m (by simp)) hw_ne.symm
          rw [hHullOfFinsetEq τ_m u w z_m hset_m] at hm_hull
          obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hm_comb⟩ := (hTriHull3_iff _ _ _ _).mp hm_hull
          have hα_eq : α = 1 - β - γ := by linarith
          have hdet_lhs : det2D (m - δ • n_L - qPos u) v = δ * (v.1 ^ 2 + v.2 ^ 2) := by
            dsimp [m, v, n_L, det2D]; ring
          have hdet_rhs : det2D (m - δ • n_L - qPos u) v = γ * det2D (qPos z_m - qPos u) v := by
            rw [hm_comb, hα_eq]; dsimp [v, det2D]; ring
          have hmul_pos : 0 < γ * det2D (qPos z_m - qPos u) v := by
            rw [← hdet_rhs, hdet_lhs]; exact mul_pos hδ hv_sq
          have hdet_pos : 0 < det2D (qPos z_m - qPos u) v := by
            rcases eq_or_lt_of_le hγ with rfl | hγ_pos
            · rw [zero_mul] at hmul_pos; linarith
            · nlinarith
          have hset_m' : dTriFinset τ_m = {u, z_m, w} := by
            rw [hset_m]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          have hzm_Wu : z_m ∈ W_u := (hMemWu z_m).mpr ⟨hz_mD, hz_mu, τ_m, hτ_m,
            fun x hx => by rw [hset_m]; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> tauto⟩
          exact ⟨z_m, hzm_Wu, hw_Wu, hdet_pos, τ_m, hτ_m, hset_m'⟩

    have hqu_sq : qPos u ∈ closedSquare2 1 := (hVertConf u hu).1
    have hmax_le1 : max (|(qPos u).1|) (|(qPos u).2|) ≤ 1 := max_le hqu_sq.1 hqu_sq.2
    obtain ⟨hCycDecomp, hPathDecomp⟩ := hDigraphDecomp W_u SpokeStep
      hWu_ne hStepDom hStepIrrefl hStepAsymm hStepOutUniq hStepInUniq hConnWu
    rcases lt_or_eq_of_le hmax_le1 with hlt1 | heq1
    · have hAllDeg : ∀ w ∈ W_u, (∃ y, SpokeStep w y) ∧ (∃ x, SpokeStep x w) := by
        intro w hw
        refine (hSpokeDichot w hw).mpr (fun hsub => ?_)
        obtain ⟨hw_D, hw_ne, _⟩ := (hMemWu w).mp hw
        have hmax_eq := ((hSegBdry (qPos u) (qPos w) hqu_sq (hVertConf w hw_D).1
          (fun h => hw_ne.symm (hInjQ hu hw_D h))).2.2 hsub).1
        linarith
      obtain ⟨zs, hzs_nodup, hzs_len3, hzs_iff, hzs_cyc, hzs_all_edges⟩ := hCycDecomp hAllDeg
      have hu_not_zs : u ∉ zs := fun h => ((hMemWu u).mp ((hzs_iff u).mp h)).2.1 rfl
      have hzs_in_D : ∀ w ∈ zs, w ∈ DVerts := fun w hw => ((hMemWu w).mp ((hzs_iff w).mp hw)).1
      refine ⟨zs, ⟨hzs_nodup, hu_not_zs, hzs_in_D, ?_, fun h => by linarith⟩,
        ⟨?_, fun h => by linarith⟩⟩
      · intro _
        refine ⟨hzs_len3, ?_, ?_⟩
        · intro w hw_D hwu
          rw [hzs_iff w, hMemWu w]
          exact ⟨fun h => h.2.2, fun h => ⟨hw_D, hwu, h⟩⟩
        · intro k
          obtain ⟨_, _, hdet, τ, hτ, hset⟩ := hzs_cyc k
          exact ⟨hdet, τ, hτ, hset⟩
      · intro _ τ hτ hu_τ
        obtain ⟨w₁, w₂, hst, hset⟩ := hTriToStep τ hτ hu_τ
        obtain ⟨k, rfl, rfl⟩ := hzs_all_edges w₁ w₂ hst
        exact ⟨k, hset⟩
    · obtain ⟨p_star, ⟨hp_sq, hp_not_away⟩, _, hRayIso⟩ :=
        hOutRay (qPos u) hqu_sq heq1 K_away hClosed_away hu_not_away
      rw [hSqTri.2.2] at hp_sq
      obtain ⟨_, hTs_map, hp_hull⟩ := hp_sq
      rcases List.mem_map.mp hTs_map with ⟨τ_s, hτ_s, rfl⟩
      have hu_τs : u ∈ dTriFinset τ_s := by
        by_contra hnu
        apply hp_not_away
        refine Set.mem_iUnion₂.mpr ⟨τ_s, ?_, hp_hull⟩
        simp [hτ_s, hnu]
      obtain ⟨w₁, w₂, hst12, hset_s⟩ := hTriToStep τ_s hτ_s hu_τs
      rw [hHullOfFinsetEq τ_s u w₁ w₂ hset_s] at hp_hull
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hp_comb⟩ := (hTriHull3_iff _ _ _ _).mp hp_hull
      have hw₁_D : w₁ ∈ DVerts := ((hMemWu w₁).mp hst12.1).1
      have hw₂_D : w₂ ∈ DVerts := ((hMemWu w₂).mp hst12.2.1).1
      have hseg_w₁ : segment ℝ (qPos u) (qPos w₁) ⊆ sqBdry :=
        (hRayIso (qPos w₁) (qPos w₂) (hVertConf w₁ hw₁_D).1 (hVertConf w₂ hw₂_D).1
          hst12.2.2.1 α β γ hα hβ hγ hsum hp_comb).2.2
      have hNoIn_w₁ : ¬ (∃ x, SpokeStep x w₁) := by
        intro hex_in
        exact (hSpokeDichot w₁ hst12.1).mp ⟨⟨w₂, hst12⟩, hex_in⟩ hseg_w₁
      obtain ⟨zs, hzs_nodup, hzs_len2, hzs_iff, hzs_step, hzs_all_edges, hzs_ends⟩ :=
        hPathDecomp ⟨w₁, hst12.1, ⟨w₂, hst12⟩, hNoIn_w₁⟩
      have hu_not_zs : u ∉ zs := fun h => ((hMemWu u).mp ((hzs_iff u).mp h)).2.1 rfl
      have hzs_in_D : ∀ w ∈ zs, w ∈ DVerts := fun w hw => ((hMemWu w).mp ((hzs_iff w).mp hw)).1
      refine ⟨zs, ⟨hzs_nodup, hu_not_zs, hzs_in_D, fun h => by linarith, ?_⟩,
        ⟨fun h => by linarith, ?_⟩⟩
      · intro _
        refine ⟨hzs_len2, ?_, ?_, ?_⟩
        · intro w hw_D hwu
          rw [hzs_iff w, hMemWu w]
          exact ⟨fun h => h.2.2, fun h => ⟨hw_D, hwu, h⟩⟩
        · intro k hk
          obtain ⟨_, _, hdet, τ, hτ, hset⟩ := hzs_step k hk
          exact ⟨hdet, τ, hτ, hset⟩
        · intro k
          set w_k := zs[k.val]'k.isLt
          have hwk_Wu : w_k ∈ W_u := (hzs_iff w_k).mp (List.getElem_mem k.isLt)
          obtain ⟨hwk_D, hwk_ne, hex_τ⟩ := (hMemWu w_k).mp hwk_Wu
          rw [hEdgeProp u hu w_k hwk_D hwk_ne.symm hex_τ]
          have hSegIff : segment ℝ (qPos u) (qPos w_k) ⊆ sqBdry ↔
              ¬ ((∃ y, SpokeStep w_k y) ∧ (∃ x, SpokeStep x w_k)) := by
            constructor
            · intro hsub hboth
              exact (hSpokeDichot w_k hwk_Wu).mp hboth hsub
            · intro hnboth
              by_contra hnsub
              exact hnboth ((hSpokeDichot w_k hwk_Wu).mpr hnsub)
          rw [hSegIff, hzs_ends k]
          omega
      · intro _ τ hτ hu_τ
        obtain ⟨w_a, w_b, hst, hset⟩ := hTriToStep τ hτ hu_τ
        obtain ⟨k, hk, rfl, rfl⟩ := hzs_all_edges w_a w_b hst
        exact ⟨k, hk, hset⟩

  have hExFanAll : ∀ u : Fin K₁.n,
      ∃ zs : List (Fin K₁.n),
        u ∈ DVerts →
          (zs.Nodup ∧ u ∉ zs ∧ (∀ w ∈ zs, w ∈ DVerts) ∧
           (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
             3 ≤ zs.length ∧
             (∀ w ∈ DVerts, w ≠ u →
               (w ∈ zs ↔ ∃ τ ∈ dTris, ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ)) ∧
             (∀ k : Fin zs.length,
               let w₁ := zs[k.val]'k.isLt
               let w₂ := zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
               0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
               ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂})) ∧
           (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
             2 ≤ zs.length ∧
             (∀ w ∈ DVerts, w ≠ u →
               (w ∈ zs ↔ ∃ τ ∈ dTris, ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ)) ∧
             (∀ k : ℕ, ∀ hk : k + 1 < zs.length,
               let w₁ := zs[k]'(by omega)
               let w₂ := zs[k + 1]'hk
               0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
               ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂}) ∧
             (∀ k : Fin zs.length,
               (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧
                 ({u, zs[k.val]'k.isLt} : Finset (Fin K₁.n)) ⊆ f) ↔
                 (k.val = 0 ∨ k.val + 1 = zs.length)))) ∧
          ((max (|(qPos u).1|) (|(qPos u).2|) < 1 →
            ∀ τ ∈ dTris, u ∈ dTriFinset τ →
              ∃ k : Fin zs.length,
                dTriFinset τ = {u, zs[k.val]'k.isLt,
                  zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}) ∧
           (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
            ∀ τ ∈ dTris, u ∈ dTriFinset τ →
              ∃ k : ℕ, ∃ hk : k + 1 < zs.length,
                dTriFinset τ = {u, zs[k]'(by omega), zs[k + 1]'hk})) := by
    intro u
    by_cases hu : u ∈ DVerts
    · obtain ⟨zs, h1, h2⟩ := hExFan u hu
      exact ⟨zs, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨[], fun h => absurd h hu⟩
  choose dStarVerts hdStar using hExFanAll
  exact ⟨hTriUniq, dStarVerts, fun u hu => (hdStar u hu).1, fun u hu => (hdStar u hu).2⟩

