import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part01
import Submission.ConwayDiagram.TorusShell.Part15
import Submission.ConwayDiagram.TorusShell.Part16
import Submission.ConwayDiagram.TorusShell.Part17

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem csus_r0l_octant_proj_and_equator_bdry : csus_r0l_OctProjAndEquatorSpec :=
by
  refine ⟨?_, ?_⟩
  · have hCoordLeNorm : ∀ (z : R3) (i : Fin 3), |z i| ≤ cubeNorm3 z := by
      intro z i
      unfold cubeNorm3
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_max_right _ _

    have hCubeNormPos : ∀ {y q₀ : R3}, y ≠ q₀ → 0 < cubeNorm3 (y - q₀) := by
      intro y q₀ hne
      have h_ex : ∃ i : Fin 3, y i ≠ q₀ i := by
        by_contra h_no
        apply hne
        ext i
        by_contra hi
        exact h_no ⟨i, hi⟩
      rcases h_ex with ⟨i, hi⟩
      have hpos : 0 < |(y - q₀) i| := by
        rw [PiLp.sub_apply]
        exact abs_pos.mpr (sub_ne_zero.mpr hi)
      exact lt_of_lt_of_le hpos (hCoordLeNorm (y - q₀) i)

    have hRayInjOn : ∀ (X : Set R3) (q₀ : R3),
        q₀ ∉ X →
        (∀ y₁ ∈ X, ∀ y₂ ∈ X, ∀ s : ℝ, 0 < s → y₂ - q₀ = s • (y₁ - q₀) → y₁ = y₂) →
        Set.InjOn (csus_r0l_cubeUnitProj q₀) X := by
      intro X q₀ hq₀ hRay y₁ hy₁ y₂ hy₂ hEq
      have hc₁ : 0 < cubeNorm3 (y₁ - q₀) := hCubeNormPos (fun h => hq₀ (h ▸ hy₁))
      have hc₂ : 0 < cubeNorm3 (y₂ - q₀) := hCubeNormPos (fun h => hq₀ (h ▸ hy₂))
      have hsc := congrArg (fun z : R3 => cubeNorm3 (y₂ - q₀) • z) hEq
      dsimp only [csus_r0l_cubeUnitProj] at hsc
      rw [smul_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hc₂), one_smul] at hsc
      exact hRay y₁ hy₁ y₂ hy₂ (cubeNorm3 (y₂ - q₀) * (cubeNorm3 (y₁ - q₀))⁻¹)
        (mul_pos hc₂ (inv_pos.mpr hc₁)) hsc.symm

    have hProjBdry : ∀ {y q₀ : R3}, y ≠ q₀ → csus_r0l_cubeUnitProj q₀ y ∈ plCubeBdry 1 := by
      intro y q₀ hne
      have hc : 0 < cubeNorm3 (y - q₀) := hCubeNormPos hne
      have hcinv : 0 < (cubeNorm3 (y - q₀))⁻¹ := inv_pos.mpr hc
      refine ⟨?_, ?_⟩
      · intro i
        dsimp only [csus_r0l_cubeUnitProj]
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hcinv]
        calc (cubeNorm3 (y - q₀))⁻¹ * |(y - q₀) i|
            ≤ (cubeNorm3 (y - q₀))⁻¹ * cubeNorm3 (y - q₀) :=
              mul_le_mul_of_nonneg_left (hCoordLeNorm (y - q₀) i) (le_of_lt hcinv)
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hc)
      · intro hOpen
        have hlt_coord : ∀ i : Fin 3, |(y - q₀) i| < cubeNorm3 (y - q₀) := by
          intro i
          have hi : |csus_r0l_cubeUnitProj q₀ y i| < 1 := hOpen i
          dsimp only [csus_r0l_cubeUnitProj] at hi
          rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hcinv] at hi
          have hm := mul_lt_mul_of_pos_left hi hc
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc), one_mul, mul_one] at hm
          exact hm
        have hmax_lt : cubeNorm3 (y - q₀) < cubeNorm3 (y - q₀) :=
          max_lt (max_lt (hlt_coord 0) (hlt_coord 1)) (hlt_coord 2)
        exact lt_irrefl _ hmax_lt

    have hInnerAxis : ∀ (k : Fin 3) (y : R3), inner ℝ (arrAxisVec k) y = y k := by
      intro k y
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases k <;> simp [arrAxisVec, BraidClosure.mkR3]

    have hPillar1 : ∀ (q₀ : R3) (t : AnnTri3),
        ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
        q₀ ∉ annTriSet t →
        (∀ y₁ ∈ annTriSet t, ∀ y₂ ∈ annTriSet t, ∀ s : ℝ,
          0 < s → y₂ - q₀ = s • (y₁ - q₀) → y₁ = y₂) →
        (∀ p ∈ csus_r0l_octPlanes q₀,
          (∀ y ∈ annTriSet t, inner ℝ p.1 y ≤ p.2) ∨
          (∀ y ∈ annTriSet t, p.2 ≤ inner ℝ p.1 y)) →
        let g := csus_r0l_cubeUnitProj q₀
        (∀ y ∈ annTriSet t, g y ∈ plCubeBdry 1) ∧
        ¬ Collinear ℝ ({g t.1, g t.2.1, g t.2.2} : Set R3) ∧
        (∀ s : Set R3, s ⊆ annTriSet t → g '' convexHull ℝ s = convexHull ℝ (g '' s)) := by
      intro q₀ t hNC hq₀ hRay hOct
      let U : Set R3 := annTriSet t
      let g : R3 → R3 := csus_r0l_cubeUnitProj q₀
      have hConvU : Convex ℝ U := convex_convexHull ℝ _
      have hInj_U : Set.InjOn g U := hRayInjOn U q₀ hq₀ hRay
      have hBdry_U : ∀ y ∈ U, g y ∈ plCubeBdry 1 :=
        fun y hy => hProjBdry (fun h => hq₀ (h ▸ hy))

      have hCoordSign : ∀ k : Fin 3, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∀ y ∈ U, |(y - q₀) k| = σ * (y k - q₀ k) := by
        intro k
        have hmem : (arrAxisVec k, q₀ k) ∈ csus_r0l_octPlanes q₀ := by
          fin_cases k <;> simp [csus_r0l_octPlanes]
        rcases hOct (arrAxisVec k, q₀ k) hmem with hle | hge
        · refine ⟨-1, Or.inr rfl, ?_⟩
          intro y hy
          have hyk : y k ≤ q₀ k := by simpa only [hInnerAxis] using hle y hy
          rw [PiLp.sub_apply, abs_of_nonpos (by linarith)]
          ring
        · refine ⟨1, Or.inl rfl, ?_⟩
          intro y hy
          have hyk : q₀ k ≤ y k := by simpa only [hInnerAxis] using hge y hy
          rw [PiLp.sub_apply, abs_of_nonneg (by linarith)]
          ring

      have hPairCmp : ∀ i j : Fin 3,
          (arrAxisVec i - arrAxisVec j, q₀ i - q₀ j) ∈ csus_r0l_octPlanes q₀ →
          (arrAxisVec i + arrAxisVec j, q₀ i + q₀ j) ∈ csus_r0l_octPlanes q₀ →
          (∀ y ∈ U, |(y - q₀) i| ≤ |(y - q₀) j|) ∨
          (∀ y ∈ U, |(y - q₀) j| ≤ |(y - q₀) i|) := by
        intro i j hSubMem hAddMem
        obtain ⟨σi, hσi, hEq_i⟩ := hCoordSign i
        obtain ⟨σj, hσj, hEq_j⟩ := hCoordSign j
        have hInSub : ∀ y : R3, inner ℝ (arrAxisVec i - arrAxisVec j) y = y i - y j := by
          intro y; rw [inner_sub_left, hInnerAxis, hInnerAxis]
        have hInAdd : ∀ y : R3, inner ℝ (arrAxisVec i + arrAxisVec j) y = y i + y j := by
          intro y; rw [inner_add_left, hInnerAxis, hInnerAxis]
        rcases hσi with rfl | rfl <;> rcases hσj with rfl | rfl
        · rcases hOct _ hSubMem with hle | hge
          · left; intro y hy
            have h := hle y hy; rw [hInSub] at h
            rw [hEq_i y hy, hEq_j y hy]; linarith
          · right; intro y hy
            have h := hge y hy; rw [hInSub] at h
            rw [hEq_i y hy, hEq_j y hy]; linarith
        · rcases hOct _ hAddMem with hle | hge
          · left; intro y hy
            have h := hle y hy; rw [hInAdd] at h
            rw [hEq_i y hy, hEq_j y hy]; linarith
          · right; intro y hy
            have h := hge y hy; rw [hInAdd] at h
            rw [hEq_i y hy, hEq_j y hy]; linarith
        · rcases hOct _ hAddMem with hle | hge
          · right; intro y hy
            have h := hle y hy; rw [hInAdd] at h
            rw [hEq_i y hy, hEq_j y hy]; linarith
          · left; intro y hy
            have h := hge y hy; rw [hInAdd] at h
            rw [hEq_i y hy, hEq_j y hy]; linarith
        · rcases hOct _ hSubMem with hle | hge
          · right; intro y hy
            have h := hle y hy; rw [hInSub] at h
            rw [hEq_i y hy, hEq_j y hy]; linarith
          · left; intro y hy
            have h := hge y hy; rw [hInSub] at h
            rw [hEq_i y hy, hEq_j y hy]; linarith

      have hDomCoord : ∃ k_star : Fin 3, ∀ y ∈ U, cubeNorm3 (y - q₀) = |(y - q₀) k_star| := by
        rcases hPairCmp 0 1 (by simp [csus_r0l_octPlanes]) (by simp [csus_r0l_octPlanes]) with h01 | h10
        · rcases hPairCmp 1 2 (by simp [csus_r0l_octPlanes]) (by simp [csus_r0l_octPlanes]) with h12 | h21
          · refine ⟨2, fun y hy => ?_⟩
            unfold cubeNorm3
            rw [max_eq_right (h01 y hy), max_eq_right (h12 y hy)]
          · refine ⟨1, fun y hy => ?_⟩
            unfold cubeNorm3
            rw [max_eq_right (h01 y hy), max_eq_left (h21 y hy)]
        · rcases hPairCmp 0 2 (by simp [csus_r0l_octPlanes]) (by simp [csus_r0l_octPlanes]) with h02 | h20
          · refine ⟨2, fun y hy => ?_⟩
            unfold cubeNorm3
            rw [max_eq_left (h10 y hy), max_eq_right (h02 y hy)]
          · refine ⟨0, fun y hy => ?_⟩
            unfold cubeNorm3
            rw [max_eq_left (h10 y hy), max_eq_left (h20 y hy)]

      obtain ⟨k_star, hk_star⟩ := hDomCoord
      obtain ⟨σ_star, _, hσ_star⟩ := hCoordSign k_star
      let ℓ : R3 → ℝ := fun y => σ_star * (y k_star - q₀ k_star)
      have hℓ_eq : ∀ y ∈ U, cubeNorm3 (y - q₀) = ℓ y :=
        fun y hy => (hk_star y hy).trans (hσ_star y hy)
      have hℓ_pos : ∀ y ∈ U, 0 < ℓ y := by
        intro y hy
        rw [← hℓ_eq y hy]
        exact hCubeNormPos (fun h => hq₀ (h ▸ hy))
      have hg_eq : ∀ y ∈ U, g y = (ℓ y)⁻¹ • (y - q₀) := by
        intro y hy
        dsimp only [g, csus_r0l_cubeUnitProj]
        rw [hℓ_eq y hy]
      have hℓ_aff2 : ∀ (x₁ x₂ : R3) (a b : ℝ), a + b = 1 →
          ℓ (a • x₁ + b • x₂) = a * ℓ x₁ + b * ℓ x₂ := by
        intro x₁ x₂ a b hab
        dsimp only [ℓ]
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        linear_combination σ_star * q₀ k_star * hab
      have hℓ_aff3 : ∀ (x₀ x₁ x₂ : R3) (a b c : ℝ), a + b + c = 1 →
          ℓ (a • x₀ + b • x₁ + c • x₂) = a * ℓ x₀ + b * ℓ x₁ + c * ℓ x₂ := by
        intro x₀ x₁ x₂ a b c habc
        dsimp only [ℓ]
        rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul]
        linear_combination σ_star * q₀ k_star * habc

      have hHull_U : ∀ s : Set R3, s ⊆ U → g '' convexHull ℝ s = convexHull ℝ (g '' s) := by
        intro s hs
        refine Set.Subset.antisymm ?_ ?_
        · let P : Set R3 := {x : R3 | x ∈ U ∧ g x ∈ convexHull ℝ (g '' s)}
          have hsP : s ⊆ P := fun x hx =>
            ⟨hs hx, subset_convexHull ℝ (g '' s) (Set.mem_image_of_mem g hx)⟩
          have hConvP : Convex ℝ P := by
            intro x₁ hx₁ x₂ hx₂ a b ha hb hab
            have hxU : a • x₁ + b • x₂ ∈ U := hConvU hx₁.1 hx₂.1 ha hb hab
            refine ⟨hxU, ?_⟩
            have hc₁ : 0 < ℓ x₁ := hℓ_pos x₁ hx₁.1
            have hc₂ : 0 < ℓ x₂ := hℓ_pos x₂ hx₂.1
            let C : ℝ := a * ℓ x₁ + b * ℓ x₂
            have hC_pos : 0 < C := by
              dsimp only [C]
              rcases eq_or_lt_of_le ha with rfl | ha_pos
              · have hb1 : b = 1 := by linarith
                rw [hb1]; nlinarith
              · nlinarith [mul_nonneg hb (le_of_lt hc₂)]
            have hC_ne : C ≠ 0 := ne_of_gt hC_pos
            have hc₁_ne : ℓ x₁ ≠ 0 := ne_of_gt hc₁
            have hc₂_ne : ℓ x₂ ≠ 0 := ne_of_gt hc₂
            let μ₁ : ℝ := (a * ℓ x₁) / C
            let μ₂ : ℝ := (b * ℓ x₂) / C
            have hμ₁ : 0 ≤ μ₁ := div_nonneg (mul_nonneg ha (le_of_lt hc₁)) (le_of_lt hC_pos)
            have hμ₂ : 0 ≤ μ₂ := div_nonneg (mul_nonneg hb (le_of_lt hc₂)) (le_of_lt hC_pos)
            have hμ_sum : μ₁ + μ₂ = 1 := by
              dsimp only [μ₁, μ₂]
              rw [← add_div]
              exact div_self hC_ne
            have hgx_eq : g (a • x₁ + b • x₂) = μ₁ • g x₁ + μ₂ • g x₂ := by
              rw [hg_eq _ hxU, hg_eq x₁ hx₁.1, hg_eq x₂ hx₂.1, hℓ_aff2 x₁ x₂ a b hab]
              change C⁻¹ • (a • x₁ + b • x₂ - q₀) =
                μ₁ • ((ℓ x₁)⁻¹ • (x₁ - q₀)) + μ₂ • ((ℓ x₂)⁻¹ • (x₂ - q₀))
              ext m
              simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, μ₁, μ₂]
              have hqm : q₀ m = (a + b) * q₀ m := by rw [hab, one_mul]
              conv_lhs => rw [hqm]
              field_simp [hC_ne, hc₁_ne, hc₂_ne]
              ring
            rw [hgx_eq]
            exact convex_convexHull ℝ (g '' s) hx₁.2 hx₂.2 hμ₁ hμ₂ hμ_sum
          have hSubP : convexHull ℝ s ⊆ P := convexHull_min hsP hConvP
          rintro z ⟨x, hx, rfl⟩
          exact (hSubP hx).2
        · let C_hull : Set R3 := convexHull ℝ s
          have hCU : C_hull ⊆ U := convexHull_min hs hConvU
          have hConvC : Convex ℝ C_hull := convex_convexHull ℝ s
          refine convexHull_min (Set.image_mono (subset_convexHull ℝ s)) ?_
          rintro z₁ ⟨x₁, hx₁C, rfl⟩ z₂ ⟨x₂, hx₂C, rfl⟩ a b ha hb hab
          have hx₁U : x₁ ∈ U := hCU hx₁C
          have hx₂U : x₂ ∈ U := hCU hx₂C
          have hc₁ : 0 < ℓ x₁ := hℓ_pos x₁ hx₁U
          have hc₂ : 0 < ℓ x₂ := hℓ_pos x₂ hx₂U
          have hc₁_ne : ℓ x₁ ≠ 0 := ne_of_gt hc₁
          have hc₂_ne : ℓ x₂ ≠ 0 := ne_of_gt hc₂
          let D : ℝ := a / ℓ x₁ + b / ℓ x₂
          have hD_pos : 0 < D := by
            dsimp only [D]
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · have hb1 : b = 1 := by linarith
              rw [hb1, zero_div, zero_add]
              exact div_pos one_pos hc₂
            · exact add_pos_of_pos_of_nonneg (div_pos ha_pos hc₁)
                (div_nonneg hb (le_of_lt hc₂))
          have hD_ne : D ≠ 0 := ne_of_gt hD_pos
          let lam₁ : ℝ := (a / ℓ x₁) / D
          let lam₂ : ℝ := (b / ℓ x₂) / D
          have hlam₁ : 0 ≤ lam₁ := div_nonneg (div_nonneg ha (le_of_lt hc₁)) (le_of_lt hD_pos)
          have hlam₂ : 0 ≤ lam₂ := div_nonneg (div_nonneg hb (le_of_lt hc₂)) (le_of_lt hD_pos)
          have hlam_sum : lam₁ + lam₂ = 1 := by
            dsimp only [lam₁, lam₂]
            rw [← add_div]
            exact div_self hD_ne
          let x : R3 := lam₁ • x₁ + lam₂ • x₂
          have hxC : x ∈ C_hull := hConvC hx₁C hx₂C hlam₁ hlam₂ hlam_sum
          have hxU : x ∈ U := hCU hxC
          refine ⟨x, hxC, ?_⟩
          have hℓ_x : ℓ x = D⁻¹ := by
            dsimp only [x]
            rw [hℓ_aff2 x₁ x₂ lam₁ lam₂ hlam_sum]
            dsimp only [lam₁, lam₂]
            field_simp [hD_ne, hc₁_ne, hc₂_ne]
            linarith
          rw [hg_eq x hxU, hg_eq x₁ hx₁U, hg_eq x₂ hx₂U, hℓ_x, inv_inv]
          ext m
          dsimp only [x]
          simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, lam₁, lam₂]
          have hqm : q₀ m = (lam₁ + lam₂) * q₀ m := by rw [hlam_sum, one_mul]
          conv_lhs => rw [hqm]
          dsimp only [lam₁, lam₂]
          field_simp [hD_ne, hc₁_ne, hc₂_ne]
          ring

      have hNC_g : ¬ Collinear ℝ ({g t.1, g t.2.1, g t.2.2} : Set R3) := by
        intro hCol
        let p₀ : R3 := t.1
        let p₁ : R3 := t.2.1
        let p₂ : R3 := t.2.2
        let q₀' : R3 := g p₀
        let q₁' : R3 := g p₁
        let q₂' : R3 := g p₂
        have hp₀U : p₀ ∈ U := subset_convexHull ℝ _ (by simp [p₀])
        have hp₁U : p₁ ∈ U := subset_convexHull ℝ _ (by simp [p₁])
        have hp₂U : p₂ ∈ U := subset_convexHull ℝ _ (by simp [p₂])
        have hc₀ : 0 < ℓ p₀ := hℓ_pos p₀ hp₀U
        have hc₁ : 0 < ℓ p₁ := hℓ_pos p₁ hp₁U
        have hc₂ : 0 < ℓ p₂ := hℓ_pos p₂ hp₂U
        have hc₀_ne : ℓ p₀ ≠ 0 := ne_of_gt hc₀
        have hc₁_ne : ℓ p₁ ≠ 0 := ne_of_gt hc₁
        have hc₂_ne : ℓ p₂ ≠ 0 := ne_of_gt hc₂

        have hCombo3 : ∀ {b₀ b₁ b₂ : ℝ}, 0 < b₀ → 0 < b₁ → 0 < b₂ → b₀ + b₁ + b₂ = 1 →
            b₀ • p₀ + b₁ • p₁ + b₂ • p₂ ∈ U := by
          intro b₀ b₁ b₂ hb₀ hb₁ hb₂ hsum
          have hb₁₂ : 0 < b₁ + b₂ := by linarith
          have hb₁₂_ne : b₁ + b₂ ≠ 0 := ne_of_gt hb₁₂
          let q₁₂ : R3 := (b₁ / (b₁ + b₂)) • p₁ + (b₂ / (b₁ + b₂)) • p₂
          have hq₁₂U : q₁₂ ∈ U := hConvU hp₁U hp₂U
            (div_nonneg (le_of_lt hb₁) (le_of_lt hb₁₂))
            (div_nonneg (le_of_lt hb₂) (le_of_lt hb₁₂))
            (by rw [← add_div, div_self hb₁₂_ne])
          have hEq3 : b₀ • p₀ + b₁ • p₁ + b₂ • p₂ = b₀ • p₀ + (b₁ + b₂) • q₁₂ := by
            ext m
            dsimp only [q₁₂]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [hb₁₂_ne]
            ring
          rw [hEq3]
          exact hConvU hp₀U hq₁₂U (le_of_lt hb₀) (le_of_lt hb₁₂) (by linarith)

        have hInvPersp3 : ∀ (b₀ b₁ b₂ : ℝ), 0 < b₀ → 0 < b₁ → 0 < b₂ → b₀ + b₁ + b₂ = 1 →
            let D : ℝ := b₀ / ℓ p₀ + b₁ / ℓ p₁ + b₂ / ℓ p₂
            let lam₀ : ℝ := (b₀ / ℓ p₀) / D
            let lam₁ : ℝ := (b₁ / ℓ p₁) / D
            let lam₂ : ℝ := (b₂ / ℓ p₂) / D
            let x : R3 := lam₀ • p₀ + lam₁ • p₁ + lam₂ • p₂
            0 < D ∧ lam₀ + lam₁ + lam₂ = 1 ∧ x ∈ U ∧
              g x = b₀ • q₀' + b₁ • q₁' + b₂ • q₂' := by
          intro b₀ b₁ b₂ hb₀ hb₁ hb₂ hsum
          dsimp only
          let D : ℝ := b₀ / ℓ p₀ + b₁ / ℓ p₁ + b₂ / ℓ p₂
          have hD_pos : 0 < D :=
            add_pos (add_pos (div_pos hb₀ hc₀) (div_pos hb₁ hc₁)) (div_pos hb₂ hc₂)
          have hD_ne : D ≠ 0 := ne_of_gt hD_pos
          let lam₀ : ℝ := (b₀ / ℓ p₀) / D
          let lam₁ : ℝ := (b₁ / ℓ p₁) / D
          let lam₂ : ℝ := (b₂ / ℓ p₂) / D
          have hlam₀_pos : 0 < lam₀ := div_pos (div_pos hb₀ hc₀) hD_pos
          have hlam₁_pos : 0 < lam₁ := div_pos (div_pos hb₁ hc₁) hD_pos
          have hlam₂_pos : 0 < lam₂ := div_pos (div_pos hb₂ hc₂) hD_pos
          have hlam_sum : lam₀ + lam₁ + lam₂ = 1 := by
            dsimp only [lam₀, lam₁, lam₂]
            rw [← add_div, ← add_div]
            exact div_self hD_ne
          let x : R3 := lam₀ • p₀ + lam₁ • p₁ + lam₂ • p₂
          have hxU : x ∈ U := hCombo3 hlam₀_pos hlam₁_pos hlam₂_pos hlam_sum
          have hℓ_x : ℓ x = D⁻¹ := by
            dsimp only [x]
            rw [hℓ_aff3 p₀ p₁ p₂ lam₀ lam₁ lam₂ hlam_sum]
            dsimp only [lam₀, lam₁, lam₂]
            field_simp [hD_ne, hc₀_ne, hc₁_ne, hc₂_ne]
            linarith
          refine ⟨hD_pos, hlam_sum, hxU, ?_⟩
          dsimp only [q₀', q₁', q₂']
          rw [hg_eq x hxU, hg_eq p₀ hp₀U, hg_eq p₁ hp₁U, hg_eq p₂ hp₂U, hℓ_x, inv_inv]
          ext m
          dsimp only [x]
          simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
          have hqm : q₀ m = (lam₀ + lam₁ + lam₂) * q₀ m := by rw [hlam_sum, one_mul]
          conv_lhs => rw [hqm]
          dsimp only [lam₀, lam₁, lam₂]
          field_simp [hD_ne, hc₀_ne, hc₁_ne, hc₂_ne]
          ring

        obtain ⟨w, hw⟩ :=
          (collinear_iff_of_mem (by simp [q₀', p₀] : q₀' ∈ ({g t.1, g t.2.1, g t.2.2} : Set R3))).mp hCol
        obtain ⟨r₁, hr₁⟩ := hw q₁' (by simp [q₁', p₁])
        obtain ⟨r₂, hr₂⟩ := hw q₂' (by simp [q₂', p₂])
        rw [vadd_eq_add] at hr₁ hr₂
        let M : ℝ := |r₁| + |r₂| + 1
        have hM_pos : 0 < M := by dsimp only [M]; linarith [abs_nonneg r₁, abs_nonneg r₂]
        have h3M_pos : 0 < 3 * M := by linarith
        let ε : ℝ := 1 / (3 * M)
        have hε_pos : 0 < ε := div_pos one_pos h3M_pos
        let a₀ : ℝ := 1 / 3 + ε * (r₁ - r₂)
        let a₁ : ℝ := 1 / 3 + ε * r₂
        let a₂ : ℝ := 1 / 3 - ε * r₁
        have ha₀_pos : 0 < a₀ := by
          have hlt : -(M) < r₁ - r₂ := by
            dsimp only [M]
            linarith [neg_le_abs r₁, le_abs_self r₂]
          have hdiv : -(1 / 3 : ℝ) < (r₁ - r₂) / (3 * M) := by
            rw [lt_div_iff₀ h3M_pos]
            linarith
          dsimp only [a₀, ε]
          linarith [show 1 / (3 * M) * (r₁ - r₂) = (r₁ - r₂) / (3 * M) by ring]
        have ha₁_pos : 0 < a₁ := by
          have hlt : -(M) < r₂ := by dsimp only [M]; linarith [neg_le_abs r₂, abs_nonneg r₁]
          have hdiv : -(1 / 3 : ℝ) < r₂ / (3 * M) := by rw [lt_div_iff₀ h3M_pos]; linarith
          dsimp only [a₁, ε]
          linarith [show 1 / (3 * M) * r₂ = r₂ / (3 * M) by ring]
        have ha₂_pos : 0 < a₂ := by
          have hlt : r₁ < M := by dsimp only [M]; linarith [le_abs_self r₁, abs_nonneg r₂]
          have hdiv : r₁ / (3 * M) < 1 / 3 := by rw [div_lt_iff₀ h3M_pos]; linarith
          dsimp only [a₂, ε]
          linarith [show 1 / (3 * M) * r₁ = r₁ / (3 * M) by ring]
        have ha_sum : a₀ + a₁ + a₂ = 1 := by dsimp only [a₀, a₁, a₂]; ring
        have hq_pert : (1 / 3 : ℝ) • q₀' + (1 / 3 : ℝ) • q₁' + (1 / 3 : ℝ) • q₂' =
            a₀ • q₀' + a₁ • q₁' + a₂ • q₂' := by
          rw [hr₁, hr₂]
          ext m
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a₀, a₁, a₂]
          ring

        let D₀ : ℝ := (1 / 3 : ℝ) / ℓ p₀ + (1 / 3 : ℝ) / ℓ p₁ + (1 / 3 : ℝ) / ℓ p₂
        let D₁ : ℝ := a₀ / ℓ p₀ + a₁ / ℓ p₁ + a₂ / ℓ p₂
        let lam₀₀ : ℝ := ((1 / 3 : ℝ) / ℓ p₀) / D₀
        let lam₀₁ : ℝ := ((1 / 3 : ℝ) / ℓ p₁) / D₀
        let lam₀₂ : ℝ := ((1 / 3 : ℝ) / ℓ p₂) / D₀
        let lam₁₀ : ℝ := (a₀ / ℓ p₀) / D₁
        let lam₁₁ : ℝ := (a₁ / ℓ p₁) / D₁
        let lam₁₂ : ℝ := (a₂ / ℓ p₂) / D₁
        obtain ⟨hD₀_pos, hlam₀_sum, hx₀U, hgx₀⟩ :
            0 < D₀ ∧ lam₀₀ + lam₀₁ + lam₀₂ = 1 ∧
            lam₀₀ • p₀ + lam₀₁ • p₁ + lam₀₂ • p₂ ∈ U ∧
            g (lam₀₀ • p₀ + lam₀₁ • p₁ + lam₀₂ • p₂) =
              (1 / 3 : ℝ) • q₀' + (1 / 3 : ℝ) • q₁' + (1 / 3 : ℝ) • q₂' :=
          hInvPersp3 (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        obtain ⟨hD₁_pos, hlam₁_sum, hx₁U, hgx₁⟩ :
            0 < D₁ ∧ lam₁₀ + lam₁₁ + lam₁₂ = 1 ∧
            lam₁₀ • p₀ + lam₁₁ • p₁ + lam₁₂ • p₂ ∈ U ∧
            g (lam₁₀ • p₀ + lam₁₁ • p₁ + lam₁₂ • p₂) =
              a₀ • q₀' + a₁ • q₁' + a₂ • q₂' :=
          hInvPersp3 a₀ a₁ a₂ ha₀_pos ha₁_pos ha₂_pos ha_sum
        have hx_eq : lam₀₀ • p₀ + lam₀₁ • p₁ + lam₀₂ • p₂ =
            lam₁₀ • p₀ + lam₁₁ • p₁ + lam₁₂ • p₂ :=
          hInj_U hx₀U hx₁U (by rw [hgx₀, hgx₁, hq_pert])

        let δ₁ : ℝ := lam₁₁ - lam₀₁
        let δ₂ : ℝ := lam₁₂ - lam₀₂
        have hrel : δ₁ • (p₁ - p₀) + δ₂ • (p₂ - p₀) = 0 := by
          ext m
          have hm := congrArg (fun z : R3 => z m) hx_eq
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hm
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
          have h0_eq : lam₁₀ - lam₀₀ = -δ₁ - δ₂ := by
            change lam₁₀ - lam₀₀ = -(lam₁₁ - lam₀₁) - (lam₁₂ - lam₀₂)
            linarith [hlam₀_sum, hlam₁_sum]
          calc δ₁ * (p₁ m - p₀ m) + δ₂ * (p₂ m - p₀ m)
              = (-δ₁ - δ₂) * p₀ m + δ₁ * p₁ m + δ₂ * p₂ m := by ring
            _ = (lam₁₀ - lam₀₀) * p₀ m + (lam₁₁ - lam₀₁) * p₁ m + (lam₁₂ - lam₀₂) * p₂ m := by
                rw [← h0_eq]
            _ = (lam₁₀ * p₀ m + lam₁₁ * p₁ m + lam₁₂ * p₂ m) -
                (lam₀₀ * p₀ m + lam₀₁ * p₁ m + lam₀₂ * p₂ m) := by ring
            _ = 0 := by linarith [hm]

        have hδ₂_zero : δ₂ = 0 := by
          by_contra hδ₂_ne
          have hp₂_eq : p₂ = (-δ₁ / δ₂) • (p₁ - p₀) + p₀ := by
            ext m
            have hm := congrArg (fun z : R3 => z m) hrel
            simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
              smul_eq_mul] at hm ⊢
            field_simp [hδ₂_ne]
            linear_combination hm
          apply hNC
          rw [collinear_iff_of_mem (by simp [p₀] : p₀ ∈ ({t.1, t.2.1, t.2.2} : Set R3))]
          refine ⟨p₁ - p₀, ?_⟩
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact ⟨0, by rw [vadd_eq_add, zero_smul, zero_add]⟩
          · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩
          · exact ⟨-δ₁ / δ₂, by rw [vadd_eq_add]; exact hp₂_eq⟩

        have hδ₁_zero : δ₁ = 0 := by
          rw [hδ₂_zero, zero_smul, add_zero] at hrel
          by_contra hδ₁_ne
          rcases smul_eq_zero.mp hrel with h0 | hp_sub
          · exact hδ₁_ne h0
          · have hp₁_eq : p₁ = p₀ := sub_eq_zero.mp hp_sub
            apply hNC
            have hSetEq : ({t.1, t.2.1, t.2.2} : Set R3) = {p₀, p₂} := by
              change ({p₀, p₁, p₂} : Set R3) = {p₀, p₂}
              rw [hp₁_eq]
              exact Set.insert_idem p₀ {p₂}
            rw [hSetEq]
            exact collinear_pair ℝ p₀ p₂

        have hlam₀_eq : lam₁₀ = lam₀₀ := by
          have h1 : lam₁₁ - lam₀₁ = 0 := hδ₁_zero
          have h2 : lam₁₂ - lam₀₂ = 0 := hδ₂_zero
          linarith [hlam₀_sum, hlam₁_sum]
        have hlam₁_eq : lam₁₁ = lam₀₁ := sub_eq_zero.mp hδ₁_zero
        have hlam₂_eq : lam₁₂ = lam₀₂ := sub_eq_zero.mp hδ₂_zero
        have hD₀_ne : D₀ ≠ 0 := ne_of_gt hD₀_pos
        have hD₁_ne : D₁ ≠ 0 := ne_of_gt hD₁_pos
        have ha₀_D : a₀ / D₁ = (1 / 3 : ℝ) / D₀ := by
          have h := congrArg (fun x => x * ℓ p₀) hlam₀_eq
          dsimp only [lam₁₀, lam₀₀] at h
          field_simp [hc₀_ne, hD₀_ne, hD₁_ne] at h ⊢
          linarith
        have ha₁_D : a₁ / D₁ = (1 / 3 : ℝ) / D₀ := by
          have h := congrArg (fun x => x * ℓ p₁) hlam₁_eq
          dsimp only [lam₁₁, lam₀₁] at h
          field_simp [hc₁_ne, hD₀_ne, hD₁_ne] at h ⊢
          linarith
        have ha₂_D : a₂ / D₁ = (1 / 3 : ℝ) / D₀ := by
          have h := congrArg (fun x => x * ℓ p₂) hlam₂_eq
          dsimp only [lam₁₂, lam₀₂] at h
          field_simp [hc₂_ne, hD₀_ne, hD₁_ne] at h ⊢
          linarith
        have hinvD_eq : 1 / D₁ = 1 / D₀ := by
          calc 1 / D₁ = (a₀ + a₁ + a₂) / D₁ := by rw [ha_sum]
            _ = a₀ / D₁ + a₁ / D₁ + a₂ / D₁ := by ring
            _ = (1 / 3 : ℝ) / D₀ + (1 / 3 : ℝ) / D₀ + (1 / 3 : ℝ) / D₀ := by
                rw [ha₀_D, ha₁_D, ha₂_D]
            _ = 1 / D₀ := by ring
        have hD_eq : D₁ = D₀ := by
          field_simp [hD₀_ne, hD₁_ne] at hinvD_eq
          linarith
        rw [hD_eq] at ha₂_D
        have ha₂_eq : a₂ = 1 / 3 := by
          field_simp [hD₀_ne] at ha₂_D
          linarith
        have hr₁_zero : r₁ = 0 := by
          dsimp only [a₂] at ha₂_eq
          have hmul : ε * r₁ = 0 := by linarith
          rcases mul_eq_zero.mp hmul with hε0 | hr0
          · exfalso; linarith
          · exact hr0
        have hq₁_eq : g p₁ = g p₀ := by
          change q₁' = q₀'
          rw [hr₁, hr₁_zero, zero_smul, zero_add]
        have hp₁_eq : p₁ = p₀ := hInj_U hp₁U hp₀U hq₁_eq
        apply hNC
        have hSetEq : ({t.1, t.2.1, t.2.2} : Set R3) = {p₀, p₂} := by
          change ({p₀, p₁, p₂} : Set R3) = {p₀, p₂}
          rw [hp₁_eq]
          exact Set.insert_idem p₀ {p₂}
        rw [hSetEq]
        exact collinear_pair ℝ p₀ p₂

      exact ⟨hBdry_U, hNC_g, hHull_U⟩

    have hPillar2 : ∀ (S : List AnnTri3) (f : R3 → R3),
        IsOrientedTriSurf2 S →
        Set.InjOn f (annSurfCarrier S) →
        (∀ t ∈ S, ¬ Collinear ℝ ({f t.1, f t.2.1, f t.2.2} : Set R3)) →
        (∀ t ∈ S, ∀ s : Set R3, s ⊆ annTriSet t → f '' convexHull ℝ s = convexHull ℝ (f '' s)) →
        (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
         IsOrientedTriSurf2 S' ∧
         annSurfCarrier S' = f '' annSurfCarrier S ∧
         annBdryCarrier S' = f '' annBdryCarrier S ∧
         annNegTwoChi S' = annNegTwoChi S) := by
      intro S f hOri hInj hNC_f hHull
      let mapTri : AnnTri3 → AnnTri3 := fun t => (f t.1, f t.2.1, f t.2.2)
      let S' : List AnnTri3 := S.map mapTri
      let X : Set R3 := annSurfCarrier S
      obtain ⟨hS_nd, hDir_nd, _, hS_inter, hS_fans⟩ := hOri

      have hSub_X : ∀ t ∈ S, annTriSet t ⊆ X :=
        fun t ht y hy => ⟨t, ht, hy⟩
      have ht_X : ∀ t ∈ S, t.1 ∈ X ∧ t.2.1 ∈ X ∧ t.2.2 ∈ X := by
        intro t ht
        exact ⟨hSub_X t ht (subset_convexHull ℝ _ (Set.mem_insert _ _)),
               hSub_X t ht (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))),
               hSub_X t ht (subset_convexHull ℝ _
                 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))⟩
      have hDir_X : ∀ e ∈ annDirEdges S, e.1 ∈ X ∧ e.2 ∈ X := by
        intro e he
        rcases List.mem_flatMap.mp he with ⟨t, ht, he_t⟩
        obtain ⟨h1, h2, h3⟩ := ht_X t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
        rcases he_t with rfl | rfl | rfl
        · exact ⟨h1, h2⟩
        · exact ⟨h2, h3⟩
        · exact ⟨h3, h1⟩
      have hVerts_X : ∀ v ∈ annSurfVerts S, v ∈ X := by
        intro v hv
        unfold annSurfVerts at hv
        rw [@List.mem_dedup R3 (Classical.decEq R3)] at hv
        rcases List.mem_flatMap.mp hv with ⟨t, ht, hv_t⟩
        obtain ⟨h1, h2, h3⟩ := ht_X t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_t
        rcases hv_t with rfl | rfl | rfl <;> assumption
      have hArrow_X : ∀ (v : R3) (p : R3 × R3), p ∈ annLinkArrows S v → p.1 ∈ X ∧ p.2 ∈ X := by
        intro v p hp
        rcases List.mem_filterMap.mp hp with ⟨t, ht, hopt⟩
        obtain ⟨h1, h2, h3⟩ := ht_X t ht
        split_ifs at hopt with c1 c2 c3 <;> cases hopt
        · exact ⟨h2, h3⟩
        · exact ⟨h3, h1⟩
        · exact ⟨h1, h2⟩

      have hTri_img : ∀ t ∈ S, annTriSet (mapTri t) = f '' annTriSet t := by
        intro t ht
        unfold annTriSet
        rw [hHull t ht _ (subset_convexHull ℝ _)]
        dsimp only [mapTri]
        simp only [Set.image_insert_eq, Set.image_singleton]

      have hCarr_eq : annSurfCarrier S' = f '' annSurfCarrier S := by
        ext z
        simp only [annSurfCarrier, S', List.mem_map, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, hz⟩
          rw [hTri_img t ht] at hz
          rcases hz with ⟨y, hy, rfl⟩
          exact ⟨y, ⟨t, ht, hy⟩, rfl⟩
        · rintro ⟨y, ⟨t, ht, hy⟩, rfl⟩
          refine ⟨mapTri t, ⟨t, ht, rfl⟩, ?_⟩
          rw [hTri_img t ht]
          exact Set.mem_image_of_mem f hy

      have hSeg_img : ∀ e ∈ annDirEdges S, segment ℝ (f e.1) (f e.2) = f '' segment ℝ e.1 e.2 := by
        intro e he
        have hPairSub : ∃ t ∈ S, ({e.1, e.2} : Set R3) ⊆ annTriSet t := by
          rcases List.mem_flatMap.mp he with ⟨t, ht, he_t⟩
          refine ⟨t, ht, ?_⟩
          have hV : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ annTriSet t := subset_convexHull ℝ _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
          rcases he_t with rfl | rfl | rfl
          · intro z hz; apply hV
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
            exact hz.elim Or.inl (fun h => Or.inr (Or.inl h))
          · intro z hz; apply hV
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
            exact hz.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))
          · intro z hz; apply hV
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
            exact hz.elim (fun h => Or.inr (Or.inr h)) Or.inl
        obtain ⟨t, ht, hsub⟩ := hPairSub
        rw [← convexHull_pair (f e.1) (f e.2), ← convexHull_pair e.1 e.2,
          hHull t ht _ hsub, Set.image_insert_eq, Set.image_singleton]

      have hDir_eq : annDirEdges S' = (annDirEdges S).map (Prod.map f f) := by
        unfold annDirEdges
        dsimp only [S', mapTri]
        rw [List.flatMap_map, List.map_flatMap]
        rfl

      have hS'_nd : S'.Nodup := by
        refine List.Nodup.map_on ?_ hS_nd
        intro t₁ ht₁ t₂ ht₂ hEq
        dsimp only [mapTri] at hEq
        obtain ⟨h1_1, h1_2, h1_3⟩ := ht_X t₁ ht₁
        obtain ⟨h2_1, h2_2, h2_3⟩ := ht_X t₂ ht₂
        exact Prod.ext (hInj h1_1 h2_1 (congrArg Prod.fst hEq))
          (Prod.ext (hInj h1_2 h2_2 (congrArg (Prod.fst ∘ Prod.snd) hEq))
            (hInj h1_3 h2_3 (congrArg (Prod.snd ∘ Prod.snd) hEq)))

      have hDir'_nd : (annDirEdges S').Nodup := by
        rw [hDir_eq]
        refine List.Nodup.map_on ?_ hDir_nd
        intro e₁ he₁ e₂ he₂ hEq
        obtain ⟨h1_1, h1_2⟩ := hDir_X e₁ he₁
        obtain ⟨h2_1, h2_2⟩ := hDir_X e₂ he₂
        exact Prod.ext (hInj h1_1 h2_1 (congrArg Prod.fst hEq))
          (hInj h1_2 h2_2 (congrArg Prod.snd hEq))

      have hNC'_all : ∀ t' ∈ S', ¬ Collinear ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
        intro t' ht'
        rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
        exact hNC_f t ht

      have hInter' : ∀ t₁' ∈ S', ∀ t₂' ∈ S',
          annTriSet t₁' ∩ annTriSet t₂' =
            convexHull ℝ (({t₁'.1, t₁'.2.1, t₁'.2.2} : Set R3) ∩
              ({t₂'.1, t₂'.2.1, t₂'.2.2} : Set R3)) := by
        intro t₁' ht₁' t₂' ht₂'
        rcases List.mem_map.mp ht₁' with ⟨t₁, ht₁, rfl⟩
        rcases List.mem_map.mp ht₂' with ⟨t₂, ht₂, rfl⟩
        let V₁ : Set R3 := {t₁.1, t₁.2.1, t₁.2.2}
        let V₂ : Set R3 := {t₂.1, t₂.2.1, t₂.2.2}
        have hV₁_sub_tri : V₁ ⊆ annTriSet t₁ := subset_convexHull ℝ V₁
        have hV₁_sub_X : V₁ ⊆ X := hV₁_sub_tri.trans (hSub_X t₁ ht₁)
        have hV₂_sub_X : V₂ ⊆ X := (subset_convexHull ℝ V₂).trans (hSub_X t₂ ht₂)
        have hInterV_sub : V₁ ∩ V₂ ⊆ annTriSet t₁ := Set.inter_subset_left.trans hV₁_sub_tri
        rw [hTri_img t₁ ht₁, hTri_img t₂ ht₂,
          ← hInj.image_inter (hSub_X t₁ ht₁) (hSub_X t₂ ht₂),
          hS_inter t₁ ht₁ t₂ ht₂,
          hHull t₁ ht₁ (V₁ ∩ V₂) hInterV_sub,
          hInj.image_inter hV₁_sub_X hV₂_sub_X]
        dsimp only [mapTri, V₁, V₂]
        simp only [Set.image_insert_eq, Set.image_singleton]

      have hVerts_perm : (annSurfVerts S').Perm ((annSurfVerts S).map f) := by
        have hnd₁ : (annSurfVerts S').Nodup := by
          unfold annSurfVerts
          exact @List.nodup_dedup R3 (Classical.decEq R3) _
        have hnd₂ : ((annSurfVerts S).map f).Nodup :=
          List.Nodup.map_on (fun x hx y hy hEq => hInj (hVerts_X x hx) (hVerts_X y hy) hEq)
            (by unfold annSurfVerts; exact @List.nodup_dedup R3 (Classical.decEq R3) _)
        rw [List.perm_ext_iff_of_nodup hnd₁ hnd₂]
        intro w
        unfold annSurfVerts
        simp only [@List.mem_dedup R3 (Classical.decEq R3), List.mem_map, List.mem_flatMap, S', mapTri]
        constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, hw⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨t.1, ⟨t, ht, List.mem_cons_self⟩, rfl⟩
          · exact ⟨t.2.1, ⟨t, ht, List.mem_cons_of_mem _ List.mem_cons_self⟩, rfl⟩
          · exact ⟨t.2.2, ⟨t, ht, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩, rfl⟩
        · rintro ⟨v, ⟨t, ht, hv⟩, rfl⟩
          refine ⟨(f t.1, f t.2.1, f t.2.2), ⟨t, ht, rfl⟩, ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
          rcases hv with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)

      have hVerts_len : (annSurfVerts S').length = (annSurfVerts S).length :=
        hVerts_perm.length_eq.trans (List.length_map f)

      have hArrows_eq : ∀ v ∈ annSurfVerts S,
          annLinkArrows S' (f v) = (annLinkArrows S v).map (Prod.map f f) := by
        intro v hv
        have hvX : v ∈ X := hVerts_X v hv
        unfold annLinkArrows
        dsimp only [S']
        rw [List.filterMap_map, List.map_filterMap]
        refine List.filterMap_congr ?_
        intro t ht
        obtain ⟨h1, h2, h3⟩ := ht_X t ht
        dsimp only [Function.comp_apply, mapTri]
        by_cases c1 : v = t.1
        · have c1' : f v = f t.1 := congrArg f c1
          rw [@decide_eq_true _ (Classical.propDecidable _) c1,
              @decide_eq_true _ (Classical.propDecidable _) c1']
          simp
          rfl
        · have c1' : f v ≠ f t.1 := fun h => c1 (hInj hvX h1 h)
          rw [@decide_eq_false _ (Classical.propDecidable _) c1,
              @decide_eq_false _ (Classical.propDecidable _) c1']
          by_cases c2 : v = t.2.1
          · have c2' : f v = f t.2.1 := congrArg f c2
            rw [@decide_eq_true _ (Classical.propDecidable _) c2,
                @decide_eq_true _ (Classical.propDecidable _) c2']
            simp
          · have c2' : f v ≠ f t.2.1 := fun h => c2 (hInj hvX h2 h)
            rw [@decide_eq_false _ (Classical.propDecidable _) c2,
                @decide_eq_false _ (Classical.propDecidable _) c2']
            by_cases c3 : v = t.2.2
            · have c3' : f v = f t.2.2 := congrArg f c3
              rw [@decide_eq_true _ (Classical.propDecidable _) c3,
                  @decide_eq_true _ (Classical.propDecidable _) c3']
              simp
            · have c3' : f v ≠ f t.2.2 := fun h => c3 (hInj hvX h3 h)
              rw [@decide_eq_false _ (Classical.propDecidable _) c3,
                  @decide_eq_false _ (Classical.propDecidable _) c3']
              simp

      have hFans' : ∀ v' ∈ annSurfVerts S', IsValidVertexFan (annLinkArrows S' v') v' := by
        intro v' hv'
        rcases List.mem_map.mp (hVerts_perm.mem_iff.mp hv') with ⟨v, hv, rfl⟩
        have hvX : v ∈ X := hVerts_X v hv
        rw [hArrows_eq v hv]
        obtain ⟨us, hus_nd, hv_not, hBranch⟩ := hS_fans v hv
        rcases hBranch with ⟨h3, hPerm⟩ | ⟨h2, hPerm⟩
        · have hus_X : ∀ u ∈ us, u ∈ X := by
            intro u hu
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
            have hmem_rhs : (us[i], us[(i + 1) % us.length]'(Nat.mod_lt _ (by omega))) ∈
                (List.finRange us.length).map (fun j =>
                  (us[j.val]'j.isLt, us[(j.val + 1) % us.length]'(Nat.mod_lt _ (by omega)))) :=
              List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
            exact (hArrow_X v _ (hPerm.mem_iff.mpr hmem_rhs)).1
          refine ⟨us.map f,
            List.Nodup.map_on (fun x hx y hy hEq => hInj (hus_X x hx) (hus_X y hy) hEq) hus_nd,
            ?_, Or.inl ⟨by simpa using h3, ?_⟩⟩
          · rintro hmem
            rcases List.mem_map.mp hmem with ⟨u, hu, hfu⟩
            exact hv_not (hInj (hus_X u hu) hvX hfu ▸ hu)
          · refine (hPerm.map (Prod.map f f)).trans (List.Perm.of_eq ?_)
            apply List.ext_getElem
            · simp
            · intro i hi₁ hi₂
              simp
        · have hus_X : ∀ u ∈ us, u ∈ X := by
            intro u hu
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
            by_cases hi_lt : i < us.length - 1
            · have hmem_rhs : (us[i], us[i + 1]'(by omega)) ∈
                  (List.finRange (us.length - 1)).map (fun j =>
                    (us[j.val]'(by omega), us[j.val + 1]'(by omega))) :=
                List.mem_map.mpr ⟨⟨i, hi_lt⟩, List.mem_finRange _, rfl⟩
              exact (hArrow_X v _ (hPerm.mem_iff.mpr hmem_rhs)).1
            · have hi_eq : i = us.length - 1 := by omega
              have hj_lt : i - 1 < us.length - 1 := by omega
              have hmem_rhs : (us[i - 1]'(by omega), us[(i - 1) + 1]'(by omega)) ∈
                  (List.finRange (us.length - 1)).map (fun j =>
                    (us[j.val]'(by omega), us[j.val + 1]'(by omega))) :=
                List.mem_map.mpr ⟨⟨i - 1, hj_lt⟩, List.mem_finRange _, rfl⟩
              have h2_mem := (hArrow_X v _ (hPerm.mem_iff.mpr hmem_rhs)).2
              have hidx : (i - 1) + 1 = i := by omega
              simpa [hidx] using h2_mem
          refine ⟨us.map f,
            List.Nodup.map_on (fun x hx y hy hEq => hInj (hus_X x hx) (hus_X y hy) hEq) hus_nd,
            ?_, Or.inr ⟨by simpa using h2, ?_⟩⟩
          · rintro hmem
            rcases List.mem_map.mp hmem with ⟨u, hu, hfu⟩
            exact hv_not (hInj (hus_X u hu) hvX hfu ▸ hu)
          · refine (hPerm.map (Prod.map f f)).trans (List.Perm.of_eq ?_)
            apply List.ext_getElem
            · simp
            · intro i hi₁ hi₂
              simp

      have hMemDir_iff : ∀ a ∈ X, ∀ b ∈ X,
          (f a, f b) ∈ annDirEdges S' ↔ (a, b) ∈ annDirEdges S := by
        intro a ha b hb
        rw [hDir_eq, List.mem_map]
        constructor
        · rintro ⟨e, he, hEq⟩
          obtain ⟨he1, he2⟩ := hDir_X e he
          have ha_eq : e.1 = a := hInj he1 ha (congrArg Prod.fst hEq)
          have hb_eq : e.2 = b := hInj he2 hb (congrArg Prod.snd hEq)
          rwa [← Prod.eta e, ha_eq, hb_eq] at he
        · intro he
          exact ⟨(a, b), he, rfl⟩

      have hBdryEdges_eq : annBdryEdges S' = (annBdryEdges S).map (Prod.map f f) := by
        let p_f : R3 × R3 → Bool := fun e =>
          @decide ((e.2, e.1) ∉ annDirEdges S') (Classical.propDecidable _)
        change List.filter p_f (annDirEdges S') = (annBdryEdges S).map (Prod.map f f)
        rw [hDir_eq, List.filter_map]
        unfold annBdryEdges
        refine congrArg (List.map (Prod.map f f)) (List.filter_congr ?_)
        intro e he
        dsimp only [p_f, Function.comp_apply]
        rw [Prod.map_fst, Prod.map_snd]
        obtain ⟨he1, he2⟩ := hDir_X e he
        by_cases hrev : (e.2, e.1) ∈ annDirEdges S
        · have hrev' : (f e.2, f e.1) ∈ annDirEdges S' := (hMemDir_iff e.2 he2 e.1 he1).mpr hrev
          rw [@decide_eq_false _ (Classical.propDecidable _) (not_not.mpr hrev'),
              @decide_eq_false _ (Classical.propDecidable _) (not_not.mpr hrev)]
        · have hrev' : (f e.2, f e.1) ∉ annDirEdges S' :=
            fun h => hrev ((hMemDir_iff e.2 he2 e.1 he1).mp h)
          rw [@decide_eq_true _ (Classical.propDecidable _) hrev',
              @decide_eq_true _ (Classical.propDecidable _) hrev]

      have hBdryCarr_eq : annBdryCarrier S' = f '' annBdryCarrier S := by
        ext z
        simp only [annBdryCarrier, hBdryEdges_eq, List.mem_map, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, ⟨e, he, rfl⟩, hz⟩
          rw [Prod.map_fst, Prod.map_snd, hSeg_img e (List.mem_of_mem_filter he)] at hz
          rcases hz with ⟨y, hy, rfl⟩
          exact ⟨y, ⟨e, he, hy⟩, rfl⟩
        · rintro ⟨y, ⟨e, he, hy⟩, rfl⟩
          refine ⟨Prod.map f f e, ⟨e, he, rfl⟩, ?_⟩
          rw [Prod.map_fst, Prod.map_snd, hSeg_img e (List.mem_of_mem_filter he)]
          exact Set.mem_image_of_mem f hy

      have hChi_eq : annNegTwoChi S' = annNegTwoChi S := by
        unfold annNegTwoChi
        have hlen_S : S'.length = S.length := List.length_map mapTri
        have hlen_B : (annBdryEdges S').length = (annBdryEdges S).length := by
          rw [hBdryEdges_eq, List.length_map]
        rw [hlen_S, hlen_B, hVerts_len]

      exact ⟨⟨hS'_nd, hDir'_nd, hNC'_all, hInter', hFans'⟩, hCarr_eq, hBdryCarr_eq, hChi_eq⟩

    intro S q₀ hOri hq₀ hRay hOct
    let g := csus_r0l_cubeUnitProj q₀
    have hSubS : ∀ t ∈ S, annTriSet t ⊆ annSurfCarrier S := fun t ht y hy => ⟨t, ht, hy⟩
    have hTriAll : ∀ t ∈ S,
        (∀ y ∈ annTriSet t, g y ∈ plCubeBdry 1) ∧
        ¬ Collinear ℝ ({g t.1, g t.2.1, g t.2.2} : Set R3) ∧
        (∀ s : Set R3, s ⊆ annTriSet t → g '' convexHull ℝ s = convexHull ℝ (g '' s)) := by
      intro t ht
      exact hPillar1 q₀ t (hOri.2.2.1 t ht) (fun h => hq₀ (hSubS t ht h))
        (fun y₁ hy₁ y₂ hy₂ s hs hEq =>
          hRay y₁ (hSubS t ht hy₁) y₂ (hSubS t ht hy₂) s hs hEq)
        (hOct t ht)
    have hInj_g : Set.InjOn g (annSurfCarrier S) := hRayInjOn (annSurfCarrier S) q₀ hq₀ hRay
    obtain ⟨hOri', hCarr', hBdry', hChi'⟩ :=
      hPillar2 S g hOri hInj_g (fun t ht => (hTriAll t ht).2.1) (fun t ht => (hTriAll t ht).2.2)
    refine ⟨hOri', hCarr', ?_, hBdry', hChi'⟩
    rw [hCarr']
    rintro z ⟨y, ⟨t, ht, hy⟩, rfl⟩
    exact (hTriAll t ht).1 y hy

  · have hAxisCoord : ∀ (m i : Fin 3), (arrAxisVec m) i = if i = m then 1 else 0 := by
      intro m i
      fin_cases m <;> fin_cases i <;> simp [arrAxisVec, BraidClosure.mkR3]

    have hAxisNorm : ∀ m : Fin 3, ‖arrAxisVec m‖ = 1 := by
      intro m
      have hsq : ‖arrAxisVec m‖ ^ 2 = ∑ i : Fin 3, ‖(arrAxisVec m).ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (arrAxisVec m)
      rw [Fin.sum_univ_three] at hsq
      change ‖arrAxisVec m‖ ^ 2 =
        ‖(arrAxisVec m) 0‖ ^ 2 + ‖(arrAxisVec m) 1‖ ^ 2 + ‖(arrAxisVec m) 2‖ ^ 2 at hsq
      rw [hAxisCoord m 0, hAxisCoord m 1, hAxisCoord m 2] at hsq
      fin_cases m
      · dsimp only at hsq ⊢; norm_num at hsq ⊢
        rcases hsq with h1 | h2; exact h1; linarith [norm_nonneg (arrAxisVec 0)]
      · dsimp only at hsq ⊢; norm_num at hsq ⊢
        rcases hsq with h1 | h2; exact h1; linarith [norm_nonneg (arrAxisVec 1)]
      · dsimp only at hsq ⊢; norm_num at hsq ⊢
        rcases hsq with h1 | h2; exact h1; linarith [norm_nonneg (arrAxisVec 2)]

    have hEqFace02 : ∀ x : R3, x ∈ plCubeBdry 1 → x 1 = 0 → |x 0| = 1 ∨ |x 2| = 1 := by
      intro x ⟨hx_cl, hx_nop⟩ hx1
      by_cases h0 : |x 0| = 1
      · exact Or.inl h0
      · by_cases h2 : |x 2| = 1
        · exact Or.inr h2
        · exfalso
          apply hx_nop
          intro i
          fin_cases i
          · exact lt_of_le_of_ne (hx_cl 0) h0
          · change |x 1| < 1
            rw [hx1, abs_zero]
            norm_num
          · exact lt_of_le_of_ne (hx_cl 2) h2

    have hPillar3 :
        (∀ K : List AnnTri3, IsClosed (annSurfCarrier K) ∧ IsClosed (annBdryCarrier K)) ∧
        (∀ C : Set R3, IsClosed C →
          {x : R3 | x ∈ plCubeBdry 1 ∧ 0 < x 1} ⊆ C →
          C ⊆ {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 1} →
          C = {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 1}) ∧
        (∀ (B : Set R3) (V : List R3), IsClosed B →
          {x : R3 | x ∈ plCubeBdry 1 ∧ x 1 = 0 ∧ (|x 0| < 1 ∨ |x 2| < 1) ∧ x ∉ V} ⊆ B →
          {x : R3 | x ∈ plCubeBdry 1 ∧ x 1 = 0} ⊆ B) := by
      refine ⟨?_, ?_, ?_⟩
      · intro K
        have hCompSurf : ∀ L : List AnnTri3, IsCompact (annSurfCarrier L) := by
          intro L
          induction L with
          | nil =>
            have hEmp : annSurfCarrier [] = ∅ := by
              ext y; simp only [annSurfCarrier, Set.mem_ofPred_eq, List.not_mem_nil, false_and,
                exists_false, Set.mem_empty_iff_false]
            rw [hEmp]; exact isCompact_empty
          | cons t ts ih =>
            have hCons : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
              ext y; simp only [annSurfCarrier, Set.mem_ofPred_eq, List.mem_cons, Set.mem_union,
                or_and_right, exists_or, exists_eq_left]
            rw [hCons]
            exact (Set.Finite.isCompact_convexHull ℝ
              (((Set.finite_singleton t.2.2).insert t.2.1).insert t.1)).union ih
        have hCompSegs : ∀ E : List (R3 × R3),
            IsCompact {y : R3 | ∃ e ∈ E, y ∈ segment ℝ e.1 e.2} := by
          intro E
          induction E with
          | nil =>
            have hEmp : {y : R3 | ∃ e ∈ ([] : List (R3 × R3)), y ∈ segment ℝ e.1 e.2} = ∅ := by
              ext y; simp only [Set.mem_ofPred_eq, List.not_mem_nil, false_and, exists_false,
                Set.mem_empty_iff_false]
            rw [hEmp]; exact isCompact_empty
          | cons e es ih =>
            have hCons : {y : R3 | ∃ e' ∈ (e :: es), y ∈ segment ℝ e'.1 e'.2} =
                segment ℝ e.1 e.2 ∪ {y : R3 | ∃ e' ∈ es, y ∈ segment ℝ e'.1 e'.2} := by
              ext y; simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_union,
                or_and_right, exists_or, exists_eq_left]
            rw [hCons, ← convexHull_pair e.1 e.2]
            exact (Set.Finite.isCompact_convexHull ℝ
              ((Set.finite_singleton e.2).insert e.1)).union ih
        exact ⟨(hCompSurf K).isClosed, (hCompSegs (annBdryEdges K)).isClosed⟩
      · intro C hClC hOpenSub hSub
        refine Set.Subset.antisymm hSub ?_
        rintro x ⟨hx_bdry, hx1⟩
        rcases lt_or_eq_of_le hx1 with hpos | hzero
        · exact hOpenSub ⟨hx_bdry, hpos⟩
        · have hx1_eq : x 1 = 0 := hzero.symm
          have hFace : |x 0| = 1 ∨ |x 2| = 1 := hEqFace02 x hx_bdry hx1_eq
          have hx_cl : x ∈ closure C := by
            rw [mem_closure_iff]
            intro U hU hxU
            obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp hU x hxU
            let t : ℝ := min (1 / 2) (ε / 2)
            have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
            have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
            have ht_lt_ε : t < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
            let y : R3 := x + t • arrAxisVec 1
            have hy0 : y 0 = x 0 := by
              dsimp only [y]
              rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hAxisCoord 1 0]
              norm_num
            have hy1 : y 1 = t := by
              dsimp only [y]
              rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hAxisCoord 1 1, hx1_eq]
              norm_num
            have hy2 : y 2 = x 2 := by
              dsimp only [y]
              rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hAxisCoord 1 2]
              norm_num
            have hy_bdry : y ∈ plCubeBdry 1 := by
              refine ⟨?_, ?_⟩
              · intro i
                fin_cases i
                · change |y 0| ≤ 1; rw [hy0]; exact hx_bdry.1 0
                · change |y 1| ≤ 1; rw [hy1, abs_of_pos ht_pos]; linarith
                · change |y 2| ≤ 1; rw [hy2]; exact hx_bdry.1 2
              · intro hy_op
                rcases hFace with h0 | h2
                · have hlt := hy_op 0; rw [hy0, h0] at hlt; linarith
                · have hlt := hy_op 2; rw [hy2, h2] at hlt; linarith
            have hyC : y ∈ C := hOpenSub ⟨hy_bdry, by rw [hy1]; exact ht_pos⟩
            have hy_dist : dist y x < ε := by
              rw [dist_eq_norm]
              have hsub : y - x = t • arrAxisVec 1 := by dsimp only [y]; abel
              rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hAxisNorm 1, mul_one]
              exact ht_lt_ε
            exact ⟨y, hBall (Metric.mem_ball.mpr hy_dist), hyC⟩
          exact hClC.closure_subset hx_cl
      · intro B V hClB hDense x ⟨hx_bdry, hx1⟩
        have hFace : |x 0| = 1 ∨ |x 2| = 1 := hEqFace02 x hx_bdry hx1
        have hkj_ex : ∃ k j : Fin 3, ((k = 0 ∧ j = 2) ∨ (k = 2 ∧ j = 0)) ∧ |x k| = 1 := by
          rcases hFace with h0 | h2
          · exact ⟨0, 2, Or.inl ⟨rfl, rfl⟩, h0⟩
          · exact ⟨2, 0, Or.inr ⟨rfl, rfl⟩, h2⟩
        obtain ⟨k, j, hkj, hxk_abs⟩ := hkj_ex
        have hxj_abs : |x j| ≤ 1 := hx_bdry.1 j
        have hx_cl : x ∈ closure B := by
          rw [mem_closure_iff]
          intro U hU hxU
          obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp hU x hxU
          let t_target : ℝ := if 0 ≤ x j then -(1 / 2) else 1 / 2
          let d_step : ℝ := t_target - x j
          have ht_abs : |t_target| = 1 / 2 := by
            dsimp only [t_target]
            split_ifs <;> norm_num
          have hd_bounds : 1 / 2 ≤ |d_step| ∧ |d_step| ≤ 3 / 2 := by
            rcases abs_le.mp hxj_abs with ⟨hxj_lo, hxj_hi⟩
            dsimp only [d_step, t_target]
            split_ifs with h0
            · have hneg : -(1 / 2 : ℝ) - x j ≤ 0 := by linarith
              rw [abs_of_nonpos hneg]
              exact ⟨by linarith, by linarith⟩
            · have hpos : 0 ≤ (1 / 2 : ℝ) - x j := by linarith
              rw [abs_of_nonneg hpos]
              exact ⟨by linarith, by linarith⟩
          have hd_ne : d_step ≠ 0 := by
            intro h0
            rw [h0, abs_zero] at hd_bounds
            linarith [hd_bounds.1]
          let δ : ℝ := min (1 / 2) (ε / 2)
          have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
          have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
          have hδ_le_ε : δ ≤ ε / 2 := min_le_right _ _
          let posSteps : List ℝ :=
            (V.map (fun v : R3 => (v j - x j) / d_step)).filter
              (fun r => @decide (0 < r) (Classical.propDecidable _))
          have hFoldMin : ∀ L : List ℝ, (∀ r ∈ L, 0 < r) →
              0 < L.foldr min δ ∧ L.foldr min δ ≤ δ ∧ (∀ r ∈ L, L.foldr min δ ≤ r) := by
            intro L
            induction L with
            | nil =>
              intro _
              exact ⟨hδ_pos, le_rfl, fun _ hr => False.elim (List.not_mem_nil hr)⟩
            | cons a as ih =>
              intro hall
              have ha : 0 < a := hall a List.mem_cons_self
              obtain ⟨hpos_as, hle_δ, hle_as⟩ :=
                ih (fun r hr => hall r (List.mem_cons_of_mem a hr))
              refine ⟨lt_min ha hpos_as, le_trans (min_le_right _ _) hle_δ, ?_⟩
              intro r hr
              rcases List.mem_cons.mp hr with rfl | hr_as
              · exact min_le_left _ _
              · exact le_trans (min_le_right _ _) (hle_as r hr_as)
          have hPosAll : ∀ r ∈ posSteps, 0 < r := by
            intro r hr
            exact @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hr).2
          obtain ⟨hs_min_pos, hs_min_le_δ, hs_min_le_mem⟩ := hFoldMin posSteps hPosAll
          let s_min : ℝ := posSteps.foldr min δ
          let s_star : ℝ := s_min / 2
          have hs_pos : 0 < s_star := by dsimp only [s_star, s_min]; linarith
          have hs_lt_min : s_star < s_min := by dsimp only [s_star, s_min]; linarith
          have hs_le_quarter : s_star ≤ 1 / 4 := by dsimp only [s_star, s_min]; linarith
          have hs_le_ε4 : s_star ≤ ε / 4 := by dsimp only [s_star, s_min]; linarith
          let z : R3 := x + (s_star * d_step) • arrAxisVec j
          have hzk : z k = x k := by
            dsimp only [z]
            rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hAxisCoord j k]
            rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
          have hz1 : z 1 = 0 := by
            dsimp only [z]
            rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hAxisCoord j 1, hx1]
            rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
          have hzj : z j = x j + s_star * d_step := by
            dsimp only [z]
            rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hAxisCoord j j]
            norm_num
          have hzj_lt1 : |z j| < 1 := by
            have h1s_pos : 0 < 1 - s_star := by linarith
            have hzj_conv : z j = (1 - s_star) * x j + s_star * t_target := by
              rw [hzj]; dsimp only [d_step]; ring
            rw [hzj_conv]
            calc |(1 - s_star) * x j + s_star * t_target|
                ≤ |(1 - s_star) * x j| + |s_star * t_target| := abs_add_le _ _
              _ = (1 - s_star) * |x j| + s_star * |t_target| := by
                  rw [abs_mul, abs_mul, abs_of_pos h1s_pos, abs_of_pos hs_pos]
              _ ≤ (1 - s_star) * 1 + s_star * (1 / 2) := by
                  rw [ht_abs]
                  exact add_le_add
                    (mul_le_mul_of_nonneg_left hxj_abs (le_of_lt h1s_pos)) le_rfl
              _ < 1 := by linarith
          have hz_bdry : z ∈ plCubeBdry 1 := by
            refine ⟨?_, ?_⟩
            · intro i
              rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · fin_cases i
                · change |z 0| ≤ 1; rw [hzk, hxk_abs]
                · change |z 1| ≤ 1; rw [hz1, abs_zero]; norm_num
                · change |z 2| ≤ 1; exact le_of_lt hzj_lt1
              · fin_cases i
                · change |z 0| ≤ 1; exact le_of_lt hzj_lt1
                · change |z 1| ≤ 1; rw [hz1, abs_zero]; norm_num
                · change |z 2| ≤ 1; rw [hzk, hxk_abs]
            · intro hz_op
              have hlt := hz_op k
              rw [hzk, hxk_abs] at hlt
              linarith
          have hz_open02 : |z 0| < 1 ∨ |z 2| < 1 := by
            rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr hzj_lt1
            · exact Or.inl hzj_lt1
          have hz_notV : z ∉ V := by
            intro hzV
            have hdiv_eq : (z j - x j) / d_step = s_star := by
              rw [hzj, add_sub_cancel_left, mul_div_cancel_right₀ s_star hd_ne]
            have hmem_map : s_star ∈ V.map (fun v : R3 => (v j - x j) / d_step) :=
              List.mem_map.mpr ⟨z, hzV, hdiv_eq⟩
            have hmem_pos : s_star ∈ posSteps :=
              List.mem_filter.mpr ⟨hmem_map, @decide_eq_true _ (Classical.propDecidable _) hs_pos⟩
            have hle := hs_min_le_mem s_star hmem_pos
            change s_min ≤ s_star at hle
            linarith
          have hzB : z ∈ B := hDense ⟨hz_bdry, hz1, hz_open02, hz_notV⟩
          have hz_dist : dist z x < ε := by
            rw [dist_eq_norm]
            have hsub : z - x = (s_star * d_step) • arrAxisVec j := by dsimp only [z]; abel
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hs_pos,
              hAxisNorm j, mul_one]
            have hmul_le : s_star * |d_step| ≤ (ε / 4) * (3 / 2) :=
              mul_le_mul hs_le_ε4 hd_bounds.2 (abs_nonneg d_step) (by linarith)
            linarith
          exact ⟨z, hBall (Metric.mem_ball.mpr hz_dist), hzB⟩
        exact hClB.closure_subset hx_cl

    have hPillar4 : ∀ (T_cap : List AnnTri3) (x_star : R3),
        IsOrientedTriSurf2 T_cap →
        annSurfCarrier T_cap ⊆ {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 1} →
        x_star ∈ annSurfCarrier T_cap →
        x_star 1 = 0 →
        (|x_star 0| < 1 ∨ |x_star 2| < 1) →
        x_star ∉ annSurfVerts T_cap →
        x_star ∈ annBdryCarrier T_cap := by
      intro T_cap x_star hOri hSub hx_carr hx1 hx_open hx_nvert
      obtain ⟨_, _, hNonCol, hInter, hFans⟩ := hOri

      have hSetRot1 : ∀ x y w : R3, ({y, w, x} : Set R3) = {x, y, w} := by
        intro x y w; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
            (fun h2 => h2.elim (fun h3 => Or.inr (Or.inr h3)) (fun h4 => Or.inl h4)),
          fun h => h.elim (fun h1 => Or.inr (Or.inr h1))
            (fun h2 => h2.elim (fun h3 => Or.inl h3) (fun h4 => Or.inr (Or.inl h4)))⟩
      have hSetRot2 : ∀ x y w : R3, ({w, x, y} : Set R3) = {x, y, w} := by
        intro x y w; rw [← hSetRot1, ← hSetRot1]
      have hSetSwap12 : ∀ x y w : R3, ({y, x, w} : Set R3) = {x, y, w} := by
        intro x y w; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
            (fun h2 => h2.elim (fun h3 => Or.inl h3) (fun h4 => Or.inr (Or.inr h4))),
          fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
            (fun h2 => h2.elim (fun h3 => Or.inl h3) (fun h4 => Or.inr (Or.inr h4)))⟩

      have hBary3 : ∀ p₀ p₁ p₂ y : R3,
          y ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) ↔
            ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
              w₀ + w₁ + w₂ = 1 ∧ y = w₀ • p₀ + w₁ • p₁ + w₂ • p₂ := by
        intro p₀ p₁ p₂ y
        constructor
        · intro hy
          let B : Set R3 := {z : R3 | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
            w₀ + w₁ + w₂ = 1 ∧ z = w₀ • p₀ + w₁ • p₁ + w₂ • p₂}
          have hSubB : ({p₀, p₁, p₂} : Set R3) ⊆ B := by
            intro z hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl | rfl
            · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
                by simp only [one_smul, zero_smul, add_zero]⟩
            · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
                by simp only [one_smul, zero_smul, zero_add, add_zero]⟩
            · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
                by simp only [one_smul, zero_smul, zero_add]⟩
          have hConvB : Convex ℝ B := by
            rintro z₁ ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
              z₂ ⟨w₀', w₁', w₂', hw₀', hw₁', hw₂', hsum', rfl⟩ a b ha hb hab
            refine ⟨a * w₀ + b * w₀', a * w₁ + b * w₁', a * w₂ + b * w₂',
              add_nonneg (mul_nonneg ha hw₀) (mul_nonneg hb hw₀'),
              add_nonneg (mul_nonneg ha hw₁) (mul_nonneg hb hw₁'),
              add_nonneg (mul_nonneg ha hw₂) (mul_nonneg hb hw₂'),
              by linear_combination a * hsum + b * hsum' + hab, ?_⟩
            ext m
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          exact convexHull_min hSubB hConvB hy
        · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
          let U : Set R3 := convexHull ℝ ({p₀, p₁, p₂} : Set R3)
          have hConvU : Convex ℝ U := convex_convexHull ℝ _
          have hp₀U : p₀ ∈ U := subset_convexHull ℝ _ (Set.mem_insert _ _)
          have hp₁U : p₁ ∈ U := subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          have hp₂U : p₂ ∈ U := subset_convexHull ℝ _
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          by_cases hw₁₂ : w₁ + w₂ = 0
          · have hw₁_z : w₁ = 0 := by linarith
            have hw₂_z : w₂ = 0 := by linarith
            have hw₀_1 : w₀ = 1 := by linarith
            rw [hw₀_1, hw₁_z, hw₂_z, one_smul, zero_smul, zero_smul, add_zero, add_zero]
            exact hp₀U
          · have hw₁₂_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm hw₁₂)
            let q : R3 := (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂
            have hqU : q ∈ U := hConvU hp₁U hp₂U
              (div_nonneg hw₁ (le_of_lt hw₁₂_pos))
              (div_nonneg hw₂ (le_of_lt hw₁₂_pos))
              (by rw [← add_div, div_self hw₁₂])
            have hEq : w₀ • p₀ + w₁ • p₁ + w₂ • p₂ = w₀ • p₀ + (w₁ + w₂) • q := by
              ext m
              dsimp only [q]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              field_simp [hw₁₂]
              ring
            rw [hEq]
            exact hConvU hp₀U hqU hw₀ (le_of_lt hw₁₂_pos) (by linarith)

      have hx_bdry : x_star ∈ plCubeBdry 1 := (hSub hx_carr).1
      have hFace02 : |x_star 0| = 1 ∨ |x_star 2| = 1 := hEqFace02 x_star hx_bdry hx1
      have hActiveFace : ∃ (k j : Fin 3) (σ : ℝ),
          ((k = 0 ∧ j = 2) ∨ (k = 2 ∧ j = 0)) ∧
          (σ = 1 ∨ σ = -1) ∧
          x_star k = σ ∧ |x_star j| < 1 := by
        rcases hx_open with h0_lt | h2_lt
        · have h2_abs : |x_star 2| = 1 := by
            rcases hFace02 with h0_eq | h2_eq
            · linarith
            · exact h2_eq
          rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h2_abs with hσ1 | hσn1
          · exact ⟨2, 0, 1, Or.inr ⟨rfl, rfl⟩, Or.inl rfl, hσ1, h0_lt⟩
          · exact ⟨2, 0, -1, Or.inr ⟨rfl, rfl⟩, Or.inr rfl, hσn1, h0_lt⟩
        · have h0_abs : |x_star 0| = 1 := by
            rcases hFace02 with h0_eq | h2_eq
            · exact h0_eq
            · linarith
          rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h0_abs with hσ1 | hσn1
          · exact ⟨0, 2, 1, Or.inl ⟨rfl, rfl⟩, Or.inl rfl, hσ1, h2_lt⟩
          · exact ⟨0, 2, -1, Or.inl ⟨rfl, rfl⟩, Or.inr rfl, hσn1, h2_lt⟩

      obtain ⟨k, j, σ, hkj, hσ_cases, hxk, hxj_lt⟩ := hActiveFace
      have hσ_sq : σ * σ = 1 := by rcases hσ_cases with rfl | rfl <;> norm_num
      have hσ_abs : |σ| = 1 := by rcases hσ_cases with rfl | rfl <;> norm_num

      have hLineCol : ∀ q₀ q₁ q₂ : R3,
          q₀ k = σ → q₀ 1 = 0 →
          q₁ k = σ → q₁ 1 = 0 →
          q₂ k = σ → q₂ 1 = 0 →
          Collinear ℝ ({q₀, q₁, q₂} : Set R3) := by
        intro q₀ q₁ q₂ hq₀k hq₀1 hq₁k hq₁1 hq₂k hq₂1
        rw [collinear_iff_of_mem (Set.mem_insert q₀ _)]
        refine ⟨arrAxisVec j, ?_⟩
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        have hzk1 : z k = σ ∧ z 1 = 0 := by
          rcases hz with rfl | rfl | rfl
          · exact ⟨hq₀k, hq₀1⟩
          · exact ⟨hq₁k, hq₁1⟩
          · exact ⟨hq₂k, hq₂1⟩
        refine ⟨z j - q₀ j, ?_⟩
        rw [vadd_eq_add]
        ext m
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hAxisCoord j m]
        rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases m <;>
          dsimp only <;> norm_num
        · exact hzk1.1.trans hq₀k.symm
        · exact hzk1.2.trans hq₀1.symm
        · exact hzk1.2.trans hq₀1.symm
        · exact hzk1.1.trans hq₀k.symm

      have hPtBounds : ∀ p : R3, p ∈ annSurfCarrier T_cap →
          0 ≤ p 1 ∧ 0 ≤ 1 - σ * p k ∧ -1 ≤ σ * p k := by
        intro p hp
        obtain ⟨hp_bdry, hp1⟩ := hSub hp
        have hpk_abs : |p k| ≤ 1 := hp_bdry.1 k
        rcases abs_le.mp hpk_abs with ⟨hlo, hhi⟩
        rcases hσ_cases with rfl | rfl
        · exact ⟨hp1, by linarith, by linarith⟩
        · exact ⟨hp1, by linarith, by linarith⟩

      have hVertMem : ∀ τ ∈ T_cap,
          τ.1 ∈ annSurfVerts T_cap ∧ τ.2.1 ∈ annSurfVerts T_cap ∧ τ.2.2 ∈ annSurfVerts T_cap := by
        intro τ hτ
        unfold annSurfVerts
        simp only [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap,
          List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨⟨τ, hτ, Or.inl rfl⟩,
               ⟨τ, hτ, Or.inr (Or.inl rfl)⟩,
               ⟨τ, hτ, Or.inr (Or.inr rfl)⟩⟩

      obtain ⟨τ, hτ, hx_τ⟩ := hx_carr
      let p₀ : R3 := τ.1
      let p₁ : R3 := τ.2.1
      let p₂ : R3 := τ.2.2
      obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hx_w⟩ := (hBary3 p₀ p₁ p₂ x_star).mp hx_τ
      have hp₀_carr : p₀ ∈ annSurfCarrier T_cap :=
        ⟨τ, hτ, subset_convexHull ℝ _ (Set.mem_insert _ _)⟩
      have hp₁_carr : p₁ ∈ annSurfCarrier T_cap :=
        ⟨τ, hτ, subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
      have hp₂_carr : p₂ ∈ annSurfCarrier T_cap :=
        ⟨τ, hτ, subset_convexHull ℝ _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
      obtain ⟨hp₀_1_nn, hp₀_k_nn, _⟩ := hPtBounds p₀ hp₀_carr
      obtain ⟨hp₁_1_nn, hp₁_k_nn, _⟩ := hPtBounds p₁ hp₁_carr
      obtain ⟨hp₂_1_nn, hp₂_k_nn, _⟩ := hPtBounds p₂ hp₂_carr
      obtain ⟨hp₀_vert, hp₁_vert, hp₂_vert⟩ := hVertMem τ hτ

      have hSum1 : w₀ * p₀ 1 + w₁ * p₁ 1 + w₂ * p₂ 1 = 0 := by
        have h := congrArg (fun z : R3 => z 1) hx_w
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx1] at h
        exact h.symm
      have hSumk : w₀ * (1 - σ * p₀ k) + w₁ * (1 - σ * p₁ k) + w₂ * (1 - σ * p₂ k) = 0 := by
        have h := congrArg (fun z : R3 => z k) hx_w
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hxk] at h
        linear_combination hw_sum - σ * h.symm - hσ_sq

      have hw0_1_nn : 0 ≤ w₀ * p₀ 1 := mul_nonneg hw₀ hp₀_1_nn
      have hw1_1_nn : 0 ≤ w₁ * p₁ 1 := mul_nonneg hw₁ hp₁_1_nn
      have hw2_1_nn : 0 ≤ w₂ * p₂ 1 := mul_nonneg hw₂ hp₂_1_nn
      have hw0_k_nn : 0 ≤ w₀ * (1 - σ * p₀ k) := mul_nonneg hw₀ hp₀_k_nn
      have hw1_k_nn : 0 ≤ w₁ * (1 - σ * p₁ k) := mul_nonneg hw₁ hp₁_k_nn
      have hw2_k_nn : 0 ≤ w₂ * (1 - σ * p₂ k) := mul_nonneg hw₂ hp₂_k_nn

      have hw₀_pin : 0 < w₀ → p₀ k = σ ∧ p₀ 1 = 0 := by
        intro hpos
        have hm1 : w₀ * p₀ 1 = 0 := by linarith [hSum1, hw0_1_nn, hw1_1_nn, hw2_1_nn]
        have h1 : p₀ 1 = 0 := (mul_eq_zero.mp hm1).resolve_left (ne_of_gt hpos)
        have hmk : w₀ * (1 - σ * p₀ k) = 0 := by linarith [hSumk, hw0_k_nn, hw1_k_nn, hw2_k_nn]
        have hσp : 1 - σ * p₀ k = 0 := (mul_eq_zero.mp hmk).resolve_left (ne_of_gt hpos)
        have hk : p₀ k = σ := by rcases hσ_cases with rfl | rfl <;> linarith
        exact ⟨hk, h1⟩
      have hw₁_pin : 0 < w₁ → p₁ k = σ ∧ p₁ 1 = 0 := by
        intro hpos
        have hm1 : w₁ * p₁ 1 = 0 := by linarith [hSum1, hw0_1_nn, hw1_1_nn, hw2_1_nn]
        have h1 : p₁ 1 = 0 := (mul_eq_zero.mp hm1).resolve_left (ne_of_gt hpos)
        have hmk : w₁ * (1 - σ * p₁ k) = 0 := by linarith [hSumk, hw0_k_nn, hw1_k_nn, hw2_k_nn]
        have hσp : 1 - σ * p₁ k = 0 := (mul_eq_zero.mp hmk).resolve_left (ne_of_gt hpos)
        have hk : p₁ k = σ := by rcases hσ_cases with rfl | rfl <;> linarith
        exact ⟨hk, h1⟩
      have hw₂_pin : 0 < w₂ → p₂ k = σ ∧ p₂ 1 = 0 := by
        intro hpos
        have hm1 : w₂ * p₂ 1 = 0 := by linarith [hSum1, hw0_1_nn, hw1_1_nn, hw2_1_nn]
        have h1 : p₂ 1 = 0 := (mul_eq_zero.mp hm1).resolve_left (ne_of_gt hpos)
        have hmk : w₂ * (1 - σ * p₂ k) = 0 := by linarith [hSumk, hw0_k_nn, hw1_k_nn, hw2_k_nn]
        have hσp : 1 - σ * p₂ k = 0 := (mul_eq_zero.mp hmk).resolve_left (ne_of_gt hpos)
        have hk : p₂ k = σ := by rcases hσ_cases with rfl | rfl <;> linarith
        exact ⟨hk, h1⟩

      have hEdgeEx : ∃ (a b d : R3) (θ : ℝ),
          0 < θ ∧ θ < 1 ∧
          x_star = (1 - θ) • a + θ • b ∧
          a k = σ ∧ a 1 = 0 ∧ b k = σ ∧ b 1 = 0 ∧
          (τ = (a, b, d) ∨ τ = (b, d, a) ∨ τ = (d, a, b)) := by
        rcases eq_or_lt_of_le hw₀ with hw₀_z | hw₀_p <;>
          rcases eq_or_lt_of_le hw₁ with hw₁_z | hw₁_p <;>
          rcases eq_or_lt_of_le hw₂ with hw₂_z | hw₂_p
        · exfalso; linarith
        · exfalso
          have hw₂_1 : w₂ = 1 := by linarith
          have hxeq : x_star = p₂ := by
            rw [hx_w, ← hw₀_z, ← hw₁_z, hw₂_1]
            simp only [zero_smul, one_smul, zero_add]
          exact hx_nvert (hxeq ▸ hp₂_vert)
        · exfalso
          have hw₁_1 : w₁ = 1 := by linarith
          have hxeq : x_star = p₁ := by
            rw [hx_w, ← hw₀_z, hw₁_1, ← hw₂_z]
            simp only [zero_smul, one_smul, zero_add, add_zero]
          exact hx_nvert (hxeq ▸ hp₁_vert)
        · obtain ⟨h1k, h11⟩ := hw₁_pin hw₁_p
          obtain ⟨h2k, h21⟩ := hw₂_pin hw₂_p
          refine ⟨p₁, p₂, p₀, w₂, hw₂_p, by linarith, ?_, h1k, h11, h2k, h21, Or.inr (Or.inr rfl)⟩
          have hw₁_eq : w₁ = 1 - w₂ := by linarith
          rw [hx_w, ← hw₀_z, hw₁_eq, zero_smul, zero_add]
        · exfalso
          have hw₀_1 : w₀ = 1 := by linarith
          have hxeq : x_star = p₀ := by
            rw [hx_w, hw₀_1, ← hw₁_z, ← hw₂_z]
            simp only [zero_smul, one_smul, add_zero]
          exact hx_nvert (hxeq ▸ hp₀_vert)
        · obtain ⟨h0k, h01⟩ := hw₀_pin hw₀_p
          obtain ⟨h2k, h21⟩ := hw₂_pin hw₂_p
          refine ⟨p₂, p₀, p₁, w₀, hw₀_p, by linarith, ?_, h2k, h21, h0k, h01, Or.inr (Or.inl rfl)⟩
          have hw₂_eq : w₂ = 1 - w₀ := by linarith
          rw [hx_w, ← hw₁_z, hw₂_eq, zero_smul, add_zero, add_comm]
        · obtain ⟨h0k, h01⟩ := hw₀_pin hw₀_p
          obtain ⟨h1k, h11⟩ := hw₁_pin hw₁_p
          refine ⟨p₀, p₁, p₂, w₁, hw₁_p, by linarith, ?_, h0k, h01, h1k, h11, Or.inl rfl⟩
          have hw₀_eq : w₀ = 1 - w₁ := by linarith
          rw [hx_w, ← hw₂_z, hw₀_eq, zero_smul, add_zero]
        · exfalso
          obtain ⟨h0k, h01⟩ := hw₀_pin hw₀_p
          obtain ⟨h1k, h11⟩ := hw₁_pin hw₁_p
          obtain ⟨h2k, h21⟩ := hw₂_pin hw₂_p
          exact hNonCol τ hτ (hLineCol p₀ p₁ p₂ h0k h01 h1k h11 h2k h21)

      obtain ⟨a, b, d, θ, hθ_pos, hθ_lt1, hx_ab, hak, ha1, hbk, hb1, hτ_cyc⟩ := hEdgeEx
      have hx_seg : x_star ∈ segment ℝ a b := by
        rw [← convexHull_pair a b, hx_ab]
        exact convex_convexHull ℝ _
          (subset_convexHull ℝ _ (Set.mem_insert _ _))
          (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (by linarith) (by linarith) (by ring)
      have hV_τ : ({τ.1, τ.2.1, τ.2.2} : Set R3) = {a, b, d} := by
        rcases hτ_cyc with h1 | h2 | h3
        · rw [h1]
        · rw [h2]; exact hSetRot1 a b d
        · rw [h3]; exact hSetRot2 a b d
      have hab_dir : (a, b) ∈ annDirEdges T_cap := by
        unfold annDirEdges
        refine List.mem_flatMap.mpr ⟨τ, hτ, ?_⟩
        rcases hτ_cyc with h1 | h2 | h3
        · rw [h1]; exact List.mem_cons_self
        · rw [h2]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rw [h3]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have hab_ne : a ≠ b := by
        intro heq
        apply hNonCol τ hτ
        rw [hV_τ, heq]
        have hpair : ({b, b, d} : Set R3) = {b, d} := Set.insert_idem b {d}
        rw [hpair]
        exact collinear_pair ℝ b d
      have haj_ne_bj : a j ≠ b j := by
        intro heq_j
        apply hab_ne
        ext m
        rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases m
        · exact hak.trans hbk.symm
        · exact ha1.trans hb1.symm
        · exact heq_j
        · exact heq_j
        · exact ha1.trans hb1.symm
        · exact hak.trans hbk.symm

      have hOppFace : ∀ (τ₀ : AnnTri3) (d₀ : R3),
          τ₀ ∈ T_cap →
          ({τ₀.1, τ₀.2.1, τ₀.2.2} : Set R3) = {a, b, d₀} →
          d₀ k = σ ∧ 0 < d₀ 1 := by
        intro τ₀ d₀ hτ₀ hV₀
        have ha_in : a ∈ annTriSet τ₀ := by
          unfold annTriSet; rw [hV₀]; exact subset_convexHull ℝ _ (Set.mem_insert _ _)
        have hb_in : b ∈ annTriSet τ₀ := by
          unfold annTriSet; rw [hV₀]
          exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        have hd₀_in : d₀ ∈ annTriSet τ₀ := by
          unfold annTriSet; rw [hV₀]
          exact subset_convexHull ℝ _
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        have hx_in : x_star ∈ annTriSet τ₀ := by
          rw [hx_ab]
          exact convex_convexHull ℝ _ ha_in hb_in (by linarith) (by linarith) (by ring)
        obtain ⟨hd₀_1_nn, _, hd₀_k_lo⟩ := hPtBounds d₀ ⟨τ₀, hτ₀, hd₀_in⟩
        let D_j : ℝ := 2 * (|d₀ j - x_star j| + 1)
        let D_1 : ℝ := 2 * (|d₀ 1| + 1)
        have hDj_pos : 0 < D_j := by dsimp only [D_j]; linarith [abs_nonneg (d₀ j - x_star j)]
        have hD1_pos : 0 < D_1 := by dsimp only [D_1]; linarith [abs_nonneg (d₀ 1)]
        let δ : ℝ := min (1 / 4) (min ((1 - |x_star j|) / D_j) (1 / D_1))
        have hδ_pos : 0 < δ :=
          lt_min (by norm_num)
            (lt_min (div_pos (by linarith) hDj_pos) (div_pos one_pos hD1_pos))
        have hδ_le_4 : δ ≤ 1 / 4 := min_le_left _ _
        have hδ_le_j : δ * D_j ≤ 1 - |x_star j| :=
          (le_div_iff₀ hDj_pos).mp (le_trans (min_le_right _ _) (min_le_left _ _))
        have hδ_le_1 : δ * D_1 ≤ 1 :=
          (le_div_iff₀ hD1_pos).mp (le_trans (min_le_right _ _) (min_le_right _ _))
        let y_δ : R3 := (1 - δ) • x_star + δ • d₀
        have hy_in : y_δ ∈ annTriSet τ₀ :=
          convex_convexHull ℝ _ hx_in hd₀_in (by linarith) (le_of_lt hδ_pos) (by ring)
        have hy_bdry : y_δ ∈ plCubeBdry 1 := (hSub ⟨τ₀, hτ₀, hy_in⟩).1
        have hy1_lt : |y_δ 1| < 1 := by
          have hy1_eq : y_δ 1 = δ * d₀ 1 := by
            dsimp only [y_δ]; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
              smul_eq_mul, smul_eq_mul, hx1]; ring
          rw [hy1_eq, abs_mul, abs_of_pos hδ_pos]
          have hlt_m : δ * |d₀ 1| < δ * (|d₀ 1| + 1) :=
            mul_lt_mul_of_pos_left (by linarith) hδ_pos
          dsimp only [D_1] at hδ_le_1
          linarith
        have hyj_lt : |y_δ j| < 1 := by
          have hyj_eq : y_δ j = x_star j + δ * (d₀ j - x_star j) := by
            dsimp only [y_δ]; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
              smul_eq_mul, smul_eq_mul]; ring
          rw [hyj_eq]
          have htri : |x_star j + δ * (d₀ j - x_star j)| ≤
              |x_star j| + δ * |d₀ j - x_star j| := by
            calc |x_star j + δ * (d₀ j - x_star j)|
                ≤ |x_star j| + |δ * (d₀ j - x_star j)| := abs_add_le _ _
              _ = |x_star j| + δ * |d₀ j - x_star j| := by
                  rw [abs_mul, abs_of_pos hδ_pos]
          have hlt_m : δ * |d₀ j - x_star j| < δ * (|d₀ j - x_star j| + 1) :=
            mul_lt_mul_of_pos_left (by linarith) hδ_pos
          dsimp only [D_j] at hδ_le_j
          linarith
        have hyk_abs : |y_δ k| = 1 := by
          by_contra hne
          have hlt_k : |y_δ k| < 1 := lt_of_le_of_ne (hy_bdry.1 k) hne
          apply hy_bdry.2
          intro m
          rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases m
          · exact hlt_k
          · exact hy1_lt
          · exact hyj_lt
          · exact hyj_lt
          · exact hy1_lt
          · exact hlt_k
        have hσyk_eq : σ * y_δ k = (1 - δ) + δ * (σ * d₀ k) := by
          dsimp only [y_δ]
          rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hxk]
          linear_combination (1 - δ) * hσ_sq
        have hmul_lo : -δ ≤ δ * (σ * d₀ k) := by
          have h := mul_le_mul_of_nonneg_left hd₀_k_lo (le_of_lt hδ_pos)
          linarith
        have hσyk_pos : 0 < σ * y_δ k := by
          linarith [hσyk_eq, hδ_le_4, hmul_lo]
        have hσyk_one : σ * y_δ k = 1 := by
          have habs : |σ * y_δ k| = 1 := by rw [abs_mul, hσ_abs, hyk_abs, mul_one]
          rw [abs_of_pos hσyk_pos] at habs
          exact habs
        have hσd₀_one : σ * d₀ k = 1 := by
          have hmul0 : δ * (σ * d₀ k - 1) = 0 := by
            linarith [hσyk_eq, hσyk_one]
          have hsub0 : σ * d₀ k - 1 = 0 :=
            (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hδ_pos)
          linarith
        have hd₀_k : d₀ k = σ := by
          rcases hσ_cases with rfl | rfl <;> linarith
        have hd₀_1_pos : 0 < d₀ 1 := by
          rcases eq_or_lt_of_le hd₀_1_nn with hd₀_z | hd₀_p
          · exfalso
            apply hNonCol τ₀ hτ₀
            rw [hV₀]
            exact hLineCol a b d₀ hak ha1 hbk hb1 hd₀_k hd₀_z.symm
          · exact hd₀_p
        exact ⟨hd₀_k, hd₀_1_pos⟩

      have hab_bdry : (a, b) ∈ annBdryEdges T_cap := by
        by_contra hNotBdry
        have hba_dir : (b, a) ∈ annDirEdges T_cap := by
          by_contra hba_not
          exact hNotBdry (List.mem_filter.mpr
            ⟨hab_dir, @decide_eq_true _ (Classical.propDecidable _) hba_not⟩)
        have hτ'_ex : ∃ (τ' : AnnTri3) (d' : R3),
            τ' ∈ T_cap ∧ (τ' = (b, a, d') ∨ τ' = (a, d', b) ∨ τ' = (d', b, a)) := by
          unfold annDirEdges at hba_dir
          rcases List.mem_flatMap.mp hba_dir with ⟨τ', hτ', he_mem⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he_mem
          rcases he_mem with h1 | h2 | h3
          · exact ⟨τ', τ'.2.2, hτ', Or.inl (Prod.ext (congrArg Prod.fst h1).symm
              (Prod.ext (congrArg Prod.snd h1).symm rfl))⟩
          · exact ⟨τ', τ'.1, hτ', Or.inr (Or.inr (Prod.ext rfl
              (Prod.ext (congrArg Prod.fst h2).symm (congrArg Prod.snd h2).symm)))⟩
          · exact ⟨τ', τ'.2.1, hτ', Or.inr (Or.inl (Prod.ext (congrArg Prod.snd h3).symm
              (Prod.ext rfl (congrArg Prod.fst h3).symm)))⟩
        obtain ⟨τ', d', hτ', hτ'_cyc⟩ := hτ'_ex
        have hV_τ' : ({τ'.1, τ'.2.1, τ'.2.2} : Set R3) = {a, b, d'} := by
          rcases hτ'_cyc with h1 | h2 | h3
          · rw [h1]; exact hSetSwap12 a b d'
          · rw [h2]; exact (hSetRot1 b a d').trans (hSetSwap12 a b d')
          · rw [h3]; exact (hSetRot2 b a d').trans (hSetSwap12 a b d')
        obtain ⟨hdk, hd1⟩ := hOppFace τ d hτ hV_τ
        obtain ⟨hd'k, hd'1⟩ := hOppFace τ' d' hτ' hV_τ'
        have hd_ne_a : d ≠ a := fun h => by rw [h, ha1] at hd1; linarith
        have hd_ne_b : d ≠ b := fun h => by rw [h, hb1] at hd1; linarith

        have hd_ne_d' : d ≠ d' := by
          intro hd_eq
          subst hd_eq
          have hd_vert : d ∈ annSurfVerts T_cap := by
            obtain ⟨hv1, hv2, hv3⟩ := hVertMem τ hτ
            rcases hτ_cyc with h1 | h2 | h3
            · rw [h1] at hv3; exact hv3
            · rw [h2] at hv2; exact hv2
            · rw [h3] at hv1; exact hv1
          have hab_arr : (a, b) ∈ annLinkArrows T_cap d := by
            unfold annLinkArrows
            refine List.mem_filterMap.mpr ⟨τ, hτ, ?_⟩
            rcases hτ_cyc with h1 | h2 | h3
            · rw [h1]; dsimp only
              rw [@decide_eq_false _ (Classical.propDecidable _) hd_ne_a,
                  @decide_eq_false _ (Classical.propDecidable _) hd_ne_b,
                  @decide_eq_true _ (Classical.propDecidable _) rfl]
              rfl
            · rw [h2]; dsimp only
              rw [@decide_eq_false _ (Classical.propDecidable _) hd_ne_b,
                  @decide_eq_true _ (Classical.propDecidable _) rfl]
              rfl
            · rw [h3]; dsimp only
              rw [@decide_eq_true _ (Classical.propDecidable _) rfl]
              rfl
          have hba_arr : (b, a) ∈ annLinkArrows T_cap d := by
            unfold annLinkArrows
            refine List.mem_filterMap.mpr ⟨τ', hτ', ?_⟩
            rcases hτ'_cyc with h1 | h2 | h3
            · rw [h1]; dsimp only
              rw [@decide_eq_false _ (Classical.propDecidable _) hd_ne_b,
                  @decide_eq_false _ (Classical.propDecidable _) hd_ne_a,
                  @decide_eq_true _ (Classical.propDecidable _) rfl]
              rfl
            · rw [h2]; dsimp only
              rw [@decide_eq_false _ (Classical.propDecidable _) hd_ne_a,
                  @decide_eq_true _ (Classical.propDecidable _) rfl]
              rfl
            · rw [h3]; dsimp only
              rw [@decide_eq_true _ (Classical.propDecidable _) rfl]
              rfl
          obtain ⟨us, hus_nd, _, hBranch⟩ := hFans d hd_vert
          rcases hBranch with ⟨h3, hPerm⟩ | ⟨h2, hPerm⟩
          · rcases List.mem_map.mp (hPerm.mem_iff.mp hab_arr) with ⟨i, _, hi_eq⟩
            rcases List.mem_map.mp (hPerm.mem_iff.mp hba_arr) with ⟨m, _, hm_eq⟩
            have hi_a : us[i.val]'i.isLt = a := congrArg Prod.fst hi_eq
            have hi_b : us[(i.val + 1) % us.length]'(Nat.mod_lt _ (by omega)) = b :=
              congrArg Prod.snd hi_eq
            have hm_b : us[m.val]'m.isLt = b := congrArg Prod.fst hm_eq
            have hm_a : us[(m.val + 1) % us.length]'(Nat.mod_lt _ (by omega)) = a :=
              congrArg Prod.snd hm_eq
            have h1 : m.val = (i.val + 1) % us.length :=
              (List.Nodup.getElem_inj_iff hus_nd).mp (hm_b.trans hi_b.symm)
            have h2 : (m.val + 1) % us.length = i.val :=
              (List.Nodup.getElem_inj_iff hus_nd).mp (hm_a.trans hi_a.symm)
            by_cases ci : i.val + 1 < us.length <;> by_cases cm : m.val + 1 < us.length
            · rw [Nat.mod_eq_of_lt ci] at h1
              rw [Nat.mod_eq_of_lt cm] at h2
              omega
            · have cm_eq : m.val + 1 = us.length := by have := m.isLt; omega
              rw [Nat.mod_eq_of_lt ci] at h1
              rw [cm_eq, Nat.mod_self] at h2
              omega
            · have ci_eq : i.val + 1 = us.length := by have := i.isLt; omega
              rw [ci_eq, Nat.mod_self] at h1
              rw [Nat.mod_eq_of_lt cm] at h2
              omega
            · have ci_eq : i.val + 1 = us.length := by have := i.isLt; omega
              have cm_eq : m.val + 1 = us.length := by have := m.isLt; omega
              rw [ci_eq, Nat.mod_self] at h1
              rw [cm_eq, Nat.mod_self] at h2
              omega
          · rcases List.mem_map.mp (hPerm.mem_iff.mp hab_arr) with ⟨i, _, hi_eq⟩
            rcases List.mem_map.mp (hPerm.mem_iff.mp hba_arr) with ⟨m, _, hm_eq⟩
            have hi_a : us[i.val]'(by omega) = a := congrArg Prod.fst hi_eq
            have hi_b : us[i.val + 1]'(by omega) = b := congrArg Prod.snd hi_eq
            have hm_b : us[m.val]'(by omega) = b := congrArg Prod.fst hm_eq
            have hm_a : us[m.val + 1]'(by omega) = a := congrArg Prod.snd hm_eq
            have h1 : m.val = i.val + 1 :=
              (List.Nodup.getElem_inj_iff hus_nd).mp (hm_b.trans hi_b.symm)
            have h2 : m.val + 1 = i.val :=
              (List.Nodup.getElem_inj_iff hus_nd).mp (hm_a.trans hi_a.symm)
            omega

        let Δ_ab : ℝ := b j - a j
        have hΔ_ne : Δ_ab ≠ 0 := sub_ne_zero.mpr (Ne.symm haj_ne_bj)
        let epsBd : R3 → ℝ := fun p =>
          let α : ℝ := (p j - a j) / Δ_ab
          (p 1 / 2) * min (θ / (|α| + 1)) ((1 - θ) / (|α - 1| + 1))
        have hepsBd_pos : ∀ p : R3, 0 < p 1 → 0 < epsBd p := by
          intro p hp1
          dsimp only [epsBd]
          let α : ℝ := (p j - a j) / Δ_ab
          exact mul_pos (by linarith)
            (lt_min (div_pos hθ_pos (by linarith [abs_nonneg α]))
              (div_pos (by linarith) (by linarith [abs_nonneg (α - 1)])))
        let ε_q : ℝ := min (epsBd d) (epsBd d')
        have hεq_pos : 0 < ε_q := lt_min (hepsBd_pos d hd1) (hepsBd_pos d' hd'1)
        let q : R3 := x_star + ε_q • arrAxisVec 1

        have hInHull : ∀ p : R3, p k = σ → 0 < p 1 → ε_q ≤ epsBd p →
            q ∈ convexHull ℝ ({a, b, p} : Set R3) := by
          intro p hpk hp1 hε_le
          let α : ℝ := (p j - a j) / Δ_ab
          let v_p : ℝ := ε_q / p 1
          let u_p : ℝ := θ - v_p * α
          let w_p : ℝ := 1 - u_p - v_p
          have hvp_nn : 0 ≤ v_p := div_nonneg (le_of_lt hεq_pos) (le_of_lt hp1)
          have hvp_le1 : v_p ≤ θ / (|α| + 1) := by
            have h1 : ε_q ≤ (p 1 / 2) * (θ / (|α| + 1)) :=
              le_trans hε_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))
            have h2 : v_p ≤ (1 / 2) * (θ / (|α| + 1)) := by
              dsimp only [v_p]
              rw [div_le_iff₀ hp1]
              linarith
            have hpos_r : 0 < θ / (|α| + 1) := div_pos hθ_pos (by linarith [abs_nonneg α])
            linarith
          have hvp_le2 : v_p ≤ (1 - θ) / (|α - 1| + 1) := by
            have h1 : ε_q ≤ (p 1 / 2) * ((1 - θ) / (|α - 1| + 1)) :=
              le_trans hε_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith))
            have h2 : v_p ≤ (1 / 2) * ((1 - θ) / (|α - 1| + 1)) := by
              dsimp only [v_p]
              rw [div_le_iff₀ hp1]
              linarith
            have hpos_r : 0 < (1 - θ) / (|α - 1| + 1) :=
              div_pos (by linarith) (by linarith [abs_nonneg (α - 1)])
            linarith
          have hup_nn : 0 ≤ u_p := by
            have hmul : v_p * (|α| + 1) ≤ θ :=
              (le_div_iff₀ (by linarith [abs_nonneg α])).mp hvp_le1
            have hα_mul : v_p * α ≤ v_p * |α| :=
              mul_le_mul_of_nonneg_left (le_abs_self α) hvp_nn
            have hmul' : v_p * |α| + v_p ≤ θ := by linear_combination hmul
            dsimp only [u_p]
            linarith
          have hwp_nn : 0 ≤ w_p := by
            have hmul : v_p * (|α - 1| + 1) ≤ 1 - θ :=
              (le_div_iff₀ (by linarith [abs_nonneg (α - 1)])).mp hvp_le2
            have h1α_le : 1 - α ≤ |α - 1| := by
              have h := neg_le_abs (α - 1)
              linarith
            have h1α_mul : v_p * (1 - α) ≤ v_p * |α - 1| :=
              mul_le_mul_of_nonneg_left h1α_le hvp_nn
            have hmul' : v_p * |α - 1| + v_p ≤ 1 - θ := by linear_combination hmul
            have hw_eq : w_p = (1 - θ) - v_p * (1 - α) := by dsimp only [w_p, u_p]; ring
            linarith
          have hsum_w : w_p + u_p + v_p = 1 := by dsimp only [w_p]; ring
          refine (hBary3 a b p q).mpr ⟨w_p, u_p, v_p, hwp_nn, hup_nn, hvp_nn, hsum_w, ?_⟩
          ext m
          have hp1_ne : p 1 ≠ 0 := ne_of_gt hp1
          have hvp_cancel : v_p * p 1 = ε_q := div_mul_cancel₀ _ hp1_ne
          have hxj_eq : x_star j = (1 - θ) * a j + θ * b j := by
            rw [hx_ab]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp only [q]
          rw [PiLp.add_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.add_apply,
            PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hAxisCoord 1 m]
          rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases m <;> dsimp only <;> norm_num
          · rw [hxk, hak, hbk, hpk]
            linear_combination -σ * hsum_w
          · rw [hx1, ha1, hb1, zero_add, mul_zero, mul_zero, zero_add, zero_add, hvp_cancel]
          · rw [hxj_eq]
            dsimp only [w_p, u_p, α, Δ_ab]
            field_simp [hΔ_ne]
            ring
          · rw [hxj_eq]
            dsimp only [w_p, u_p, α, Δ_ab]
            field_simp [hΔ_ne]
            ring
          · rw [hx1, ha1, hb1, zero_add, mul_zero, mul_zero, zero_add, zero_add, hvp_cancel]
          · rw [hxk, hak, hbk, hpk]
            linear_combination -σ * hsum_w

        have hq_τ : q ∈ annTriSet τ := by
          unfold annTriSet; rw [hV_τ]
          exact hInHull d hdk hd1 (min_le_left _ _)
        have hq_τ' : q ∈ annTriSet τ' := by
          unfold annTriSet; rw [hV_τ']
          exact hInHull d' hd'k hd'1 (min_le_right _ _)
        have hV_inter : ({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ {τ'.1, τ'.2.1, τ'.2.2} = {a, b} := by
          rw [hV_τ, hV_τ']
          ext z
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, h2⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exfalso
              rcases h2 with hda | hdb | hdd'
              · exact hd_ne_a hda
              · exact hd_ne_b hdb
              · exact hd_ne_d' hdd'
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, Or.inl rfl⟩
            · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
        have hq_ab : q ∈ convexHull ℝ ({a, b} : Set R3) := by
          have h := hInter τ hτ τ' hτ'
          rw [hV_inter] at h
          rw [← h]
          exact ⟨hq_τ, hq_τ'⟩
        have hSubZero : convexHull ℝ ({a, b} : Set R3) ⊆ {z : R3 | z 1 = 0} := by
          refine convexHull_min ?_ ?_
          · intro z hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl
            · exact ha1
            · exact hb1
          · intro z₁ hz₁ z₂ hz₂ u v _ _ _
            change (u • z₁ + v • z₂) 1 = 0
            rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
            change u * z₁ 1 + v * z₂ 1 = 0
            rw [hz₁, hz₂]; ring
        have hq1_zero : q 1 = 0 := hSubZero hq_ab
        have hq1_eps : q 1 = ε_q := by
          dsimp only [q]
          rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx1, hAxisCoord 1 1]
          norm_num
        linarith

      exact ⟨(a, b), hab_bdry, hx_seg⟩

    intro T_cap hOri hOpenSub hSubClosed hBdrySub
    obtain ⟨hClSurf, hClBdry⟩ := hPillar3.1 T_cap
    have hCarrEq : annSurfCarrier T_cap = {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 1} :=
      hPillar3.2.1 (annSurfCarrier T_cap) hClSurf hOpenSub hSubClosed
    refine ⟨hCarrEq, Set.Subset.antisymm hBdrySub ?_⟩
    refine hPillar3.2.2 (annBdryCarrier T_cap) (annSurfVerts T_cap) hClBdry ?_
    rintro x_star ⟨hx_bdry, hx1, hx_open, hx_nvert⟩
    have hx_carr : x_star ∈ annSurfCarrier T_cap := by
      rw [hCarrEq]
      exact ⟨hx_bdry, by rw [hx1]⟩
    exact hPillar4 T_cap x_star hOri hSubClosed hx_carr hx1 hx_open hx_nvert


theorem csus_r0l_interior_cone_hemisphere_cap : csus_r0l_OctProjAndEquatorSpec →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    (∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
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
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y)))) →
    (∀ (S : List AnnTri3) (f : R3 → R3),
      IsOrientedTriSurf2 S →
      Set.InjOn f (annSurfCarrier S) →
      (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
      (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = f '' annSurfCarrier S ∧
       annBdryCarrier S' = f '' annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S)) →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3) (planes : List (R3 × ℝ))
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
      (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ)
      (v₀ : Fin (arrBuildCombMan3 planes R_box chambers).n) (sgn : ℝ) (L_raw : List AnnTri3),
      v₀ ∈ V_S₀ →
      (sgn = 1 ∨ sgn = -1) →
      csus_arr_IsFlagSd1Base V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
        cells_βin cells_βout K K_fcore planes chambers V_S₀ →
      (∀ p ∈ {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂},
        r₁ < plTorusDist (Φ_col p) →
        plTorusDist (Φ_col p) < r₂ →
        ∀ ε : ℝ, 0 < ε →
          ∃ (ρ : ℝ) (V_γ : List R3) (α_hat α_hat_inv : R3 → R3) (ε_p : ℝ)
            (V_p U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
            csus_tsl_IsInteriorConeChart (compCoreShell V_out O_sub Φ_col r₁ r₂)
              {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
              σ_ori Φ_col r₁ r₂ K_fcore p ε
              ρ V_γ α_hat α_hat_inv ε_p V_p U_pos U_neg y_pos y_neg H_pos H_neg) →
      csus_tsl_IsCoherentSideSpec V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ K
        planes chambers V_S₀ sideOfSimp →
      csus_r0l_IsRawHalfLinkSpec V_out O_sub Φ_col r₁ r₂ R_box K
        planes chambers sideOfSimp v₀ sgn L_raw →
      r₁ < plTorusDist (Φ_col ((arrBuildCombMan3 planes R_box chambers).pos v₀)) →
      plTorusDist (Φ_col ((arrBuildCombMan3 planes R_box chambers).pos v₀)) < r₂ →
      (letI := Classical.propDecidable
       let K₀ := arrBuildCombMan3 planes R_box chambers
       let D_tets := (K₀.tets.filter
         (fun t => decide (v₀ ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn))).toFinset
       let D_verts := (Finset.univ : Finset (Fin K₀.n)).filter
         (fun w => w ≠ v₀ ∧ ∃ t ∈ D_tets, w ∈ tetFinset t)
       let D_edges := (Finset.univ : Finset (Finset (Fin K₀.n))).filter
         (fun e => e.card = 2 ∧ v₀ ∉ e ∧ ∃ t ∈ D_tets, e ⊆ tetFinset t)
       ∃ T_cap : List AnnTri3,
         IsOrientedTriSurf2 T_cap ∧
         annSurfCarrier T_cap = {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 1} ∧
         annBdryCarrier T_cap = {x : R3 | x ∈ plCubeBdry 1 ∧ x 1 = 0} ∧
         annNegTwoChi T_cap = (-2 : ℤ) * ((D_verts.card : ℤ) - (D_edges.card : ℤ) + (D_tets.card : ℤ))) :=
by
  intro hOctSpec _hArr hCut hInjAff
    V_out O_sub σ_ori _β_out _β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
    cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp
    v₀ sgn L_raw hv₀ hsgn hFlag hIntCone hSideSpec hRaw hr_gt hr_lt
    K₀ D_tets D_verts D_edges
  let W_core : Set R3 := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core : Set R3 :=
    {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let p₀ : R3 := K₀.pos v₀

  
  have hFlag_ext :
      Set.InjOn K₀.geomMap K₀.carrier ∧
      K₀.geomMap '' K₀.carrier = W_core ∧
      p₀ ∈ F_core := by
    obtain ⟨_, _, _, _, _, _,
        _, _, _, hInj, hImg,
        _, _, _, _, _,
        _, hVS0_mem, _⟩ := id hFlag
    exact ⟨hInj, hImg, (hVS0_mem v₀).mp hv₀⟩
  clear hFlag
  rcases hFlag_ext with ⟨hInj_K₀, hImg_K₀, hp₀⟩

  
  obtain ⟨hRaw_ne, hRaw_ori, hRaw_chi, hRaw_not_mem, hRaw_ray_inj,
      _hRaw_sub_W, hRaw_seg, hRaw_hit, hRaw_tri_tet, hRaw_bdry⟩ := id hRaw
  clear hRaw

  
  have ht_v_ex : ∃ t_v ∈ K₀.tets, v₀ ∈ tetFinset t_v := by
    letI := Classical.propDecidable
    obtain ⟨τ₀, hτ₀⟩ := List.exists_mem_of_ne_nil L_raw hRaw_ne
    obtain ⟨_, _, t_v, ht_v_D, _⟩ := hRaw_tri_tet τ₀ hτ₀
    obtain ⟨ht_v_mem, ht_v_dec⟩ := List.mem_filter.mp (List.mem_toFinset.mp ht_v_D)
    exact ⟨t_v, ht_v_mem, (of_decide_eq_true ht_v_dec).1⟩

  
  have hCubeNorm_coord : ∀ (z : R3) (i : Fin 3), |z i| ≤ cubeNorm3 z := by
    intro z i
    unfold cubeNorm3
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _

  have hCubeNorm_nonneg : ∀ z : R3, 0 ≤ cubeNorm3 z :=
    fun z => le_trans (abs_nonneg (z 0)) (hCubeNorm_coord z 0)

  have hClosedCube_iff : ∀ (r : ℝ) (z : R3), z ∈ closedCube3 r ↔ cubeNorm3 z ≤ r := by
    intro r z
    constructor
    · intro hz
      unfold cubeNorm3
      exact max_le (max_le (hz 0) (hz 1)) (hz 2)
    · intro hz i
      exact le_trans (hCubeNorm_coord z i) hz

  have hOpenCube_iff : ∀ (r : ℝ) (z : R3), z ∈ openCube3 r ↔ cubeNorm3 z < r := by
    intro r z
    constructor
    · intro hz
      unfold cubeNorm3
      exact max_lt (max_lt (hz 0) (hz 1)) (hz 2)
    · intro hz i
      exact lt_of_le_of_lt (hCubeNorm_coord z i) hz

  have hBdryCube_iff : ∀ (r : ℝ) (z : R3), z ∈ plCubeBdry r ↔ cubeNorm3 z = r := by
    intro r z
    simp only [plCubeBdry, Set.mem_diff, hClosedCube_iff, hOpenCube_iff, not_lt]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩

  have hCubeNorm_smul : ∀ (a : ℝ) (z : R3), cubeNorm3 (a • z) = |a| * cubeNorm3 z := by
    intro a z
    unfold cubeNorm3
    have h0 : |(a • z) 0| = |a| * |z 0| := by simp [abs_mul]
    have h1 : |(a • z) 1| = |a| * |z 1| := by simp [abs_mul]
    have h2 : |(a • z) 2| = |a| * |z 2| := by simp [abs_mul]
    rw [h0, h1, h2, ← mul_max_of_nonneg _ _ (abs_nonneg a), ← mul_max_of_nonneg _ _ (abs_nonneg a)]

  have hNorm_le_two_cubeNorm : ∀ v : R3, ‖v‖ ≤ 2 * cubeNorm3 v := by
    intro v
    have hsq_sum : ‖v‖ ^ 2 = ∑ i : Fin 3, ‖v.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) v
    rw [Fin.sum_univ_three] at hsq_sum
    have h0' : ‖v.ofLp 0‖ ^ 2 = |v 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖v.ofLp 1‖ ^ 2 = |v 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖v.ofLp 2‖ ^ 2 = |v 2| ^ 2 := by simp [Real.norm_eq_abs]
    rw [h0', h1', h2'] at hsq_sum
    have hc0 : |v 0| ≤ cubeNorm3 v := hCubeNorm_coord v 0
    have hc1 : |v 1| ≤ cubeNorm3 v := hCubeNorm_coord v 1
    have hc2 : |v 2| ≤ cubeNorm3 v := hCubeNorm_coord v 2
    have hsq0 : |v 0| ^ 2 ≤ (cubeNorm3 v) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (abs_nonneg _) hc0
    have hsq1 : |v 1| ^ 2 ≤ (cubeNorm3 v) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (abs_nonneg _) hc1
    have hsq2 : |v 2| ^ 2 ≤ (cubeNorm3 v) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (abs_nonneg _) hc2
    have hcn_nn : 0 ≤ cubeNorm3 v := hCubeNorm_nonneg v
    have hsq_le : ‖v‖ ^ 2 ≤ (2 * cubeNorm3 v) ^ 2 := by
      have h4 : 3 * (cubeNorm3 v) ^ 2 ≤ (2 * cubeNorm3 v) ^ 2 := by
        have hnn : 0 ≤ (cubeNorm3 v) ^ 2 := sq_nonneg _
        linarith
      linarith
    have h2_nn : 0 ≤ 2 * cubeNorm3 v := by linarith
    exact ( abs_le_of_sq_le_sq' hsq_le h2_nn ).2

  
  have hStage1 : ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ y ∈ annSurfCarrier L_raw, ε₀ ≤ cubeNorm3 (y - p₀)) ∧
      (∀ y ∈ W_core, y ∈ Metric.ball p₀ ε₀ →
        ∃ t₀ ∈ K₀.tets, v₀ ∈ tetFinset t₀ ∧
          ∃ z ∈ simplexCarrier K₀.n (tetFinset t₀), K₀.geomMap z = y) := by
    
    have hClosed_surf : ∀ S : List AnnTri3, IsClosed (annSurfCarrier S) := by
      intro S
      induction S with
      | nil =>
        have hEq : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
        rw [hEq]
        exact isClosed_empty
      | cons t ts ih =>
        have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
          ext y; simp [annSurfCarrier]
        rw [hEq]
        have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite := by simp
        have hComp_t : IsCompact (convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)) :=
          Set.Finite.isCompact_convexHull ℝ hFin
        have hCl_t : IsClosed (annTriSet t) := hComp_t.isClosed
        exact hCl_t.union ih
    obtain ⟨δ_link, hδ_link_pos, hBall_link⟩ :=
      Metric.isOpen_iff.mp (hClosed_surf L_raw).isOpen_compl p₀ hRaw_not_mem
    have hClear_link : ∀ y ∈ annSurfCarrier L_raw, δ_link / 2 ≤ cubeNorm3 (y - p₀) := by
      intro y hy
      have hy_not_ball : y ∉ Metric.ball p₀ δ_link := fun hb => hBall_link hb hy
      rw [Metric.mem_ball, not_lt, dist_eq_norm] at hy_not_ball
      have h2 := hNorm_le_two_cubeNorm (y - p₀)
      linarith

    
    have hCont_geom : Continuous K₀.geomMap := by
      unfold CombMan3.geomMap
      exact continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).smul continuous_const)
    have hClosed_tet : ∀ s : Finset (Fin K₀.n),
        IsClosed (K₀.geomMap '' simplexCarrier K₀.n s) := by
      intro s
      have hBoxComp : IsCompact (Set.univ.pi (fun _ : Fin K₀.n => Set.Icc (0 : ℝ) 1)) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have hSimpClosed : IsClosed (simplexCarrier K₀.n s) := by
        have hEq : simplexCarrier K₀.n s =
            ({w : Fin K₀.n → ℝ | ∀ i, 0 ≤ w i} ∩
             {w : Fin K₀.n → ℝ | ∑ i : Fin K₀.n, w i = 1}) ∩
            {w : Fin K₀.n → ℝ | ∀ i, i ∉ s → w i = 0} := by
          ext w
          simp only [simplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff]
          tauto
        rw [hEq]
        have hc1 : IsClosed {w : Fin K₀.n → ℝ | ∀ i, 0 ≤ w i} := by
          have : {w : Fin K₀.n → ℝ | ∀ i, 0 ≤ w i} = ⋂ i : Fin K₀.n, {w | 0 ≤ w i} := by
            ext w; simp
          rw [this]
          exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
        have hc2 : IsClosed {w : Fin K₀.n → ℝ | ∑ i : Fin K₀.n, w i = 1} :=
          isClosed_eq (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i))
            continuous_const
        have hc3 : IsClosed {w : Fin K₀.n → ℝ | ∀ i, i ∉ s → w i = 0} := by
          have : {w : Fin K₀.n → ℝ | ∀ i, i ∉ s → w i = 0} =
              ⋂ i : Fin K₀.n, if i ∈ s then Set.univ else {w : Fin K₀.n → ℝ | w i = 0} := by
            ext w
            simp only [Set.mem_setOf_eq, Set.mem_iInter]
            refine ⟨fun h i => ?_, fun h i hi => ?_⟩
            · by_cases hm : i ∈ s
              · rw [if_pos hm]; trivial
              · rw [if_neg hm]; exact h i hm
            · have hi' := h i
              rw [if_neg hi] at hi'
              exact hi'
          rw [this]
          refine isClosed_iInter (fun i => ?_)
          by_cases hm : i ∈ s
          · rw [if_pos hm]; exact isClosed_univ
          · rw [if_neg hm]; exact isClosed_eq (continuous_apply i) continuous_const
        exact (hc1.inter hc2).inter hc3
      have hSimpSub : simplexCarrier K₀.n s ⊆
          Set.univ.pi (fun _ : Fin K₀.n => Set.Icc (0 : ℝ) 1) := by
        intro w hw i _
        refine ⟨hw.1 i, ?_⟩
        rw [← hw.2.1]
        exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      exact ((hBoxComp.of_isClosed_subset hSimpClosed hSimpSub).image hCont_geom).isClosed

    let nonIncSet : List (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Set R3 :=
      fun L => {y : R3 | ∃ t ∈ L, v₀ ∉ tetFinset t ∧
        y ∈ K₀.geomMap '' simplexCarrier K₀.n (tetFinset t)}
    have hClosed_nonInc : ∀ L, IsClosed (nonIncSet L) := by
      intro L
      induction L with
      | nil =>
        have hEq : nonIncSet [] = ∅ := by ext y; simp [nonIncSet]
        rw [hEq]
        exact isClosed_empty
      | cons t ts ih =>
        by_cases hv : v₀ ∈ tetFinset t
        · have hEq : nonIncSet (t :: ts) = nonIncSet ts := by
            ext y
            simp only [nonIncSet, Set.mem_setOf_eq, List.mem_cons]
            constructor
            · rintro ⟨t', rfl | ht', hnot, hy⟩
              · exact False.elim (hnot hv)
              · exact ⟨t', ht', hnot, hy⟩
            · rintro ⟨t', ht', hnot, hy⟩
              exact ⟨t', Or.inr ht', hnot, hy⟩
          rw [hEq]
          exact ih
        · have hEq : nonIncSet (t :: ts) =
              (K₀.geomMap '' simplexCarrier K₀.n (tetFinset t)) ∪ nonIncSet ts := by
            ext y
            simp only [nonIncSet, Set.mem_setOf_eq, List.mem_cons, Set.mem_union]
            constructor
            · rintro ⟨t', rfl | ht', hnot, hy⟩
              · exact Or.inl hy
              · exact Or.inr ⟨t', ht', hnot, hy⟩
            · rintro (hy | ⟨t', ht', hnot, hy⟩)
              · exact ⟨t, Or.inl rfl, hv, hy⟩
              · exact ⟨t', Or.inr ht', hnot, hy⟩
          rw [hEq]
          exact (hClosed_tet (tetFinset t)).union ih

    have hp₀_not_nonInc : p₀ ∉ nonIncSet K₀.tets := by
      obtain ⟨t_v, ht_v_mem, hv₀_tv⟩ := ht_v_ex
      let e_v0 : Fin K₀.n → ℝ := fun i => if i = v₀ then 1 else 0
      have he_simp : e_v0 ∈ simplexCarrier K₀.n (tetFinset t_v) := by
        refine ⟨?_, ?_, ?_⟩
        · intro i; dsimp [e_v0]; split_ifs <;> norm_num
        · dsimp [e_v0]
          rw [Finset.sum_ite_eq' Finset.univ v₀ (fun _ => (1 : ℝ))]
          simp
        · intro i hi
          dsimp [e_v0]
          have hne_i : i ≠ v₀ := fun h => hi (h ▸ hv₀_tv)
          exact if_neg hne_i
      have he_carr : e_v0 ∈ K₀.carrier := ⟨t_v, ht_v_mem, he_simp⟩
      have he_geom : K₀.geomMap e_v0 = p₀ := by
        dsimp [CombMan3.geomMap, e_v0, p₀]
        have hite : ∀ i : Fin K₀.n,
            (if i = v₀ then (1 : ℝ) else 0) • K₀.pos i = if i = v₀ then K₀.pos i else 0 := by
          intro i; split_ifs <;> simp
        simp_rw [hite]
        rw [Finset.sum_ite_eq' Finset.univ v₀ K₀.pos]
        simp
      rintro ⟨t, ht_mem, hv₀_not, w, hw_simp, hw_geom⟩
      have hw_carr : w ∈ K₀.carrier := ⟨t, ht_mem, hw_simp⟩
      have hw_eq : w = e_v0 := hInj_K₀ hw_carr he_carr (hw_geom.trans he_geom.symm)
      have h0 : w v₀ = 0 := hw_simp.2.2 v₀ hv₀_not
      have h1 : e_v0 v₀ = 1 := by simp [e_v0]
      rw [hw_eq, h1] at h0
      norm_num at h0

    obtain ⟨δ_star, hδ_star_pos, hBall_star⟩ :=
      Metric.isOpen_iff.mp (hClosed_nonInc K₀.tets).isOpen_compl p₀ hp₀_not_nonInc

    refine ⟨min (δ_link / 2) δ_star, lt_min (by linarith) hδ_star_pos, ?_, ?_⟩
    · intro y hy
      exact le_trans (min_le_left _ _) (hClear_link y hy)
    · intro y hy_W hy_ball
      have hy_img : y ∈ K₀.geomMap '' K₀.carrier := hImg_K₀.symm ▸ hy_W
      rcases hy_img with ⟨z, ⟨t₀, ht₀_mem, hz_simp⟩, hzy⟩
      have hy_star : y ∈ Metric.ball p₀ δ_star :=
        Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hy_ball) (min_le_right _ _))
      have hy_not_nonInc : y ∉ nonIncSet K₀.tets := hBall_star hy_star
      have hv₀_in : v₀ ∈ tetFinset t₀ := by
        by_contra hnot
        exact hy_not_nonInc ⟨t₀, ht₀_mem, hnot, z, hz_simp, hzy⟩
      exact ⟨t₀, ht₀_mem, hv₀_in, z, hz_simp, hzy⟩

  rcases hStage1 with ⟨ε₀, hε₀_pos, hClear, hIso⟩

  
  obtain ⟨ρ, V_γ, α_hat, α_hat_inv, ε_p, V_cone, U_cone_pos, U_cone_neg,
      y_cpos, y_cneg, H_cpos, H_cneg, hConeChart⟩ :=
    hIntCone p₀ hp₀ hr_gt hr_lt ε₀ hε₀_pos
  clear hIntCone

  obtain ⟨hρ_pos, hCube_sub, hVcone_eq, _hSegSimple, hVγ_bdry, hCone_F,
      hPL_α, hα_zero, hα_open, hα_equator, hε_p, hUcone_pos, hUcone_neg, hCalib⟩ :=
    id hConeChart
  clear hConeChart

  have hp₀_intW : p₀ ∈ interior W_core := by
    have hp₀_cube : p₀ ∈ {y : R3 | y - p₀ ∈ closedCube3 ρ} := by
      change p₀ - p₀ ∈ closedCube3 ρ
      rw [sub_self, hClosedCube_iff]
      have h0 : cubeNorm3 (0 : R3) = 0 := by simp [cubeNorm3]
      linarith
    exact (hCube_sub hp₀_cube).1

  have hρ_lt_ε₀ : ρ < ε₀ := by
    let e0 : R3 := BraidClosure.mkR3 1 0 0
    have he0_0 : e0 0 = 1 := by simp [e0, BraidClosure.mkR3]
    have he0_norm : cubeNorm3 e0 = 1 := by
      unfold cubeNorm3
      simp [e0, BraidClosure.mkR3]
    have hpe0_cube : p₀ + ρ • e0 ∈ {y : R3 | y - p₀ ∈ closedCube3 ρ} := by
      change (p₀ + ρ • e0) - p₀ ∈ closedCube3 ρ
      rw [add_sub_cancel_left, hClosedCube_iff, hCubeNorm_smul, he0_norm,
          abs_of_pos hρ_pos, mul_one]
    have hpe0_ball : p₀ + ρ • e0 ∈ Metric.ball p₀ ε₀ := (hCube_sub hpe0_cube).2
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] at hpe0_ball
    have hcoord0 : |(ρ • e0) 0| ≤ ‖ρ • e0‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (ρ • e0) 0
    have hval0 : |(ρ • e0) 0| = ρ := by
      simp [he0_0, abs_of_pos hρ_pos]
    linarith

  obtain ⟨hOpen_Vcone, hp₀_Vcone, _, hOpen_Ucpos, hOpen_Ucneg, _, _, _, _, _,
      _hDisj_Ucone, hPart_Ucone, _⟩ := id hCalib
  clear hCalib

  let W_side : ℝ → Set R3 := fun s =>
    {y : R3 | y ∈ V_cone ∧ 0 < s * (α_hat_inv (ρ⁻¹ • (y - p₀))) 1}

  have hOpen_Ws : ∀ s : ℝ, (s = 1 ∨ s = -1) → IsOpen (W_side s) := by
    intro s hs
    rcases hε_p with rfl | rfl <;> rcases hs with rfl | rfl
    · dsimp [W_side]; rw [← hUcone_pos]; exact hOpen_Ucpos
    · have hEq : W_side (-1) = U_cone_neg := by
        rw [hUcone_neg]
        ext y; simp only [W_side, Set.mem_setOf_eq]; constructor <;> intro ⟨h1, h2⟩ <;>
          exact ⟨h1, by linarith⟩
      exact hEq ▸ hOpen_Ucneg
    · have hEq : W_side 1 = U_cone_neg := by
        rw [hUcone_neg]
        ext y; simp only [W_side, Set.mem_setOf_eq]; constructor <;> intro ⟨h1, h2⟩ <;>
          exact ⟨h1, by linarith⟩
      exact hEq ▸ hOpen_Ucneg
    · dsimp [W_side]; rw [← hUcone_pos]; exact hOpen_Ucpos

  have hDisj_Ws : ∀ s : ℝ, Disjoint (W_side s) (W_side (-s)) := by
    intro s
    rw [Set.disjoint_left]
    intro y hy1 hy2
    have h1 := hy1.2
    have h2 := hy2.2
    linarith

  have hPart_Ws : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      V_cone ∩ (W_core \ F_core) = W_side s ∪ W_side (-s) := by
    intro s hs
    have h1_union : V_cone ∩ (W_core \ F_core) = W_side 1 ∪ W_side (-1) := by
      rcases hε_p with rfl | rfl
      · have hpos_eq : U_cone_pos = W_side 1 := hUcone_pos
        have hneg_eq : U_cone_neg = W_side (-1) := by
          rw [hUcone_neg]
          ext y; simp only [W_side, Set.mem_setOf_eq]; constructor <;> intro ⟨h1, h2⟩ <;>
            exact ⟨h1, by linarith⟩
        rw [hPart_Ucone, hpos_eq, hneg_eq]
      · have hpos_eq : U_cone_pos = W_side (-1) := hUcone_pos
        have hneg_eq : U_cone_neg = W_side 1 := by
          rw [hUcone_neg]
          ext y; simp only [W_side, Set.mem_setOf_eq]; constructor <;> intro ⟨h1, h2⟩ <;>
            exact ⟨h1, by linarith⟩
        rw [hPart_Ucone, hpos_eq, hneg_eq, Set.union_comm]
    rcases hs with rfl | rfl
    · exact h1_union
    · simpa [Set.union_comm] using h1_union

  
  obtain ⟨ε₂, hε₂_pos, hBall_Vcone⟩ := Metric.isOpen_iff.mp hOpen_Vcone p₀ hp₀_Vcone
  have hC9_inst : ∃ (V_coh U_coh_pos U_coh_neg : Set R3)
      (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
      IsOpen V_coh ∧ p₀ ∈ V_coh ∧ V_coh ⊆ V_cone ∧
      Disjoint U_coh_pos U_coh_neg ∧
      V_coh ∩ (W_core \ F_core) = U_coh_pos ∪ U_coh_neg ∧
      (∀ t₀ ∈ K₀.tets, (tetFinset t₀ ∩ V_S₀).Nonempty →
        ∀ z ∈ simplexCarrier K₀.n (tetFinset t₀),
          K₀.geomMap z ∈ V_coh ∩ (W_core \ F_core) →
          (sideOfSimp (tetFinset t₀) = 1 ↔ K₀.geomMap z ∈ U_coh_pos) ∧
          (sideOfSimp (tetFinset t₀) = -1 ↔ K₀.geomMap z ∈ U_coh_neg)) ∧
      y_pos ∈ U_coh_pos ∧ ContinuousOn H_pos (Set.Icc (0 : ℝ) 1 ×ˢ U_coh_pos) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_coh_pos, H_pos (s, y) ∈ U_coh_pos) ∧
      (∀ y ∈ U_coh_pos, H_pos (0, y) = y ∧ H_pos (1, y) = y_pos) ∧
      y_neg ∈ U_coh_neg ∧ ContinuousOn H_neg (Set.Icc (0 : ℝ) 1 ×ˢ U_coh_neg) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_coh_neg, H_neg (s, y) ∈ U_coh_neg) ∧
      (∀ y ∈ U_coh_neg, H_neg (0, y) = y ∧ H_neg (1, y) = y_neg) := by
    obtain ⟨_, _, _, _, _, _, _, _, hC9⟩ := id hSideSpec
    obtain ⟨V_coh, U_coh_pos, U_coh_neg, y_pos, y_neg, H_pos, H_neg,
        hO, hp, hSub_ball, hRest⟩ := hC9 p₀ hp₀ ε₂ hε₂_pos
    exact ⟨V_coh, U_coh_pos, U_coh_neg, y_pos, y_neg, H_pos, H_neg,
      hO, hp, Set.Subset.trans hSub_ball hBall_Vcone, hRest⟩
  clear hSideSpec

  have hStage2 : ∃ (s_flip : ℝ) (V_coh : Set R3),
      (s_flip = 1 ∨ s_flip = -1) ∧
      IsOpen V_coh ∧ p₀ ∈ V_coh ∧ V_coh ⊆ V_cone ∧
      (∀ t₀ ∈ K₀.tets, v₀ ∈ tetFinset t₀ →
        ∀ z ∈ simplexCarrier K₀.n (tetFinset t₀),
          K₀.geomMap z ∈ V_coh ∩ (W_core \ F_core) →
          (sideOfSimp (tetFinset t₀) = sgn ↔
            0 < s_flip * (α_hat_inv (ρ⁻¹ • (K₀.geomMap z - p₀))) 1)) := by
    obtain ⟨V_coh, U_coh_pos, U_coh_neg, y_pos, y_neg, H_pos, H_neg,
        hOpen_Vcoh, hp₀_Vcoh, hVcoh_sub, _hDisj_Ucoh, hPart_Ucoh, hSimp_Ucoh,
        hy_pos, hCont_Hpos, hMaps_Hpos, hEnds_Hpos,
        hy_neg, hCont_Hneg, hMaps_Hneg, hEnds_Hneg⟩ := hC9_inst

    have hUcoh_sub_W : U_coh_pos ∪ U_coh_neg ⊆ W_side 1 ∪ W_side (-1) := by
      rw [← hPart_Ucoh, ← hPart_Ws 1 (Or.inl rfl)]
      exact Set.inter_subset_inter_left _ hVcoh_sub

    
    have hContract_side : ∀ (U_c : Set R3) (y_base : R3) (H_c : ℝ × R3 → R3),
        U_c ⊆ W_side 1 ∪ W_side (-1) →
        y_base ∈ U_c →
        ContinuousOn H_c (Set.Icc (0 : ℝ) 1 ×ˢ U_c) →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_c, H_c (s, y) ∈ U_c) →
        (∀ y ∈ U_c, H_c (0, y) = y ∧ H_c (1, y) = y_base) →
        ∃ s_c : ℝ, (s_c = 1 ∨ s_c = -1) ∧ U_c ⊆ W_side s_c := by
      intro U_c y_base H_c hSub_U hy_base hCont_H hMaps_H hEnds_H
      have hy_in : y_base ∈ W_side 1 ∪ W_side (-1) := hSub_U hy_base
      obtain ⟨s_c, hs_c, hy_sc⟩ :
          ∃ s_c : ℝ, (s_c = 1 ∨ s_c = -1) ∧ y_base ∈ W_side s_c := by
        rcases hy_in with h1 | hm1
        · exact ⟨1, Or.inl rfl, h1⟩
        · exact ⟨-1, Or.inr rfl, hm1⟩
      have hneg_sc : -s_c = 1 ∨ -s_c = -1 := by
        rcases hs_c with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl (by norm_num)]
      have hUnion_sc : W_side 1 ∪ W_side (-1) = W_side s_c ∪ W_side (-s_c) := by
        rw [← hPart_Ws 1 (Or.inl rfl), hPart_Ws s_c hs_c]
      refine ⟨s_c, hs_c, ?_⟩
      intro y hy
      let γ : ℝ → R3 := fun t => H_c (t, y)
      have hCont_γ : ContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
        hCont_H.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun t ht => ⟨ht, hy⟩)
      have hPre_img : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
        isPreconnected_Icc.image γ hCont_γ
      have hImg_sub : γ '' Set.Icc (0 : ℝ) 1 ⊆ W_side s_c ∪ W_side (-s_c) := by
        rw [← hUnion_sc]
        rintro _ ⟨t, ht, rfl⟩
        exact hSub_U (hMaps_H t ht y hy)
      have hNonempty_inter : ((γ '' Set.Icc (0 : ℝ) 1) ∩ W_side s_c).Nonempty :=
        ⟨y_base, ⟨1, ⟨zero_le_one, le_rfl⟩, (hEnds_H y hy).2⟩, hy_sc⟩
      have hImg_left : γ '' Set.Icc (0 : ℝ) 1 ⊆ W_side s_c :=
        hPre_img.subset_left_of_subset_union
          (hOpen_Ws s_c hs_c) (hOpen_Ws (-s_c) hneg_sc)
          (hDisj_Ws s_c) hImg_sub hNonempty_inter
      exact hImg_left ⟨0, ⟨le_rfl, zero_le_one⟩, (hEnds_H y hy).1⟩

    obtain ⟨s_pos, hs_pos, hSub_pos⟩ :=
      hContract_side U_coh_pos y_pos H_pos
        (Set.Subset.trans Set.subset_union_left hUcoh_sub_W)
        hy_pos hCont_Hpos hMaps_Hpos hEnds_Hpos
    obtain ⟨s_neg, hs_neg, hSub_neg⟩ :=
      hContract_side U_coh_neg y_neg H_neg
        (Set.Subset.trans Set.subset_union_right hUcoh_sub_W)
        hy_neg hCont_Hneg hMaps_Hneg hEnds_Hneg

    
    have hs_opp : s_neg = -s_pos := by
      by_contra hne
      have hs_eq : s_neg = s_pos := by
        rcases hs_pos with rfl | rfl <;> rcases hs_neg with rfl | rfl
        · rfl
        · exact False.elim (hne rfl)
        · exact False.elim (hne (by norm_num))
        · rfl
      have hAll_pos : V_coh ∩ (W_core \ F_core) ⊆ W_side s_pos := by
        rw [hPart_Ucoh]
        exact Set.union_subset hSub_pos (hs_eq ▸ hSub_neg)

      let e1 : R3 := BraidClosure.mkR3 0 1 0
      have he1_1 : e1 1 = 1 := by simp [e1, BraidClosure.mkR3]
      have he1_norm : cubeNorm3 e1 = 1 := by
        unfold cubeNorm3
        simp [e1, BraidClosure.mkR3]
      have hs_abs : |s_pos| = 1 := by
        rcases hs_pos with rfl | rfl <;> norm_num
      have hs_sq : (-s_pos) * (-s_pos) = 1 := by
        rcases hs_pos with rfl | rfl <;> norm_num

      let x_pr : ℝ → R3 := fun δ => (-s_pos * δ) • e1
      let ψ : ℝ → R3 := fun δ => p₀ + ρ • α_hat (x_pr δ)
      have hCont_xpr : Continuous x_pr :=
        (continuous_const.mul continuous_id).smul continuous_const
      have hMaps_xpr : Set.MapsTo x_pr (Set.Icc (-1 : ℝ) 1) (closedCube3 1) := by
        intro δ hδ
        rw [hClosedCube_iff]
        dsimp [x_pr]
        rw [hCubeNorm_smul, he1_norm, mul_one, abs_mul, abs_neg, hs_abs, one_mul]
        exact abs_le.mpr hδ
      have hCont_ψ : ContinuousOn ψ (Set.Icc (-1 : ℝ) 1) :=
        continuous_const.continuousOn.add
          ((hPL_α.1.1.comp hCont_xpr.continuousOn hMaps_xpr).const_smul ρ)
      have hContAt_ψ : ContinuousAt ψ 0 :=
        hCont_ψ.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
      have hψ0 : ψ 0 = p₀ := by
        dsimp [ψ, x_pr]
        rw [mul_zero, zero_smul, hα_zero, smul_zero, add_zero]
      have hVcoh_nhds : ψ ⁻¹' V_coh ∈ nhds (0 : ℝ) :=
        hContAt_ψ.preimage_mem_nhds (hOpen_Vcoh.mem_nhds (hψ0.symm ▸ hp₀_Vcoh))
      obtain ⟨r_δ, hr_δ_pos, hBall_ψ⟩ := Metric.mem_nhds_iff.mp hVcoh_nhds
      let δ₀ : ℝ := min (1 / 2 : ℝ) (r_δ / 2)
      have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by linarith)
      have hδ₀_lt1 : δ₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hδ₀_lt_r : δ₀ < r_δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hψ_Vcoh : ψ δ₀ ∈ V_coh := by
        apply hBall_ψ
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ₀_pos]
        exact hδ₀_lt_r
      have hx0_open : x_pr δ₀ ∈ openCube3 1 := by
        rw [hOpenCube_iff]
        dsimp [x_pr]
        rw [hCubeNorm_smul, he1_norm, mul_one, abs_mul, abs_neg, hs_abs, one_mul,
            abs_of_pos hδ₀_pos]
        exact hδ₀_lt1
      have hx0_closed : x_pr δ₀ ∈ closedCube3 1 :=
        (hClosedCube_iff 1 _).mpr (le_of_lt ((hOpenCube_iff 1 _).mp hx0_open))
      let u₀ : R3 := α_hat (x_pr δ₀)
      have hu₀_open : u₀ ∈ openCube3 1 := by
        rw [← hα_open]
        exact Set.mem_image_of_mem α_hat hx0_open
      have hψ_diff_open : ψ δ₀ - p₀ ∈ openCube3 ρ := by
        change (p₀ + ρ • u₀) - p₀ ∈ openCube3 ρ
        rw [add_sub_cancel_left, hOpenCube_iff, hCubeNorm_smul, abs_of_pos hρ_pos]
        have hu₀_lt : cubeNorm3 u₀ < 1 := (hOpenCube_iff 1 u₀).mp hu₀_open
        nlinarith
      have hψ_diff_closed : ψ δ₀ - p₀ ∈ closedCube3 ρ :=
        (hClosedCube_iff ρ _).mpr (le_of_lt ((hOpenCube_iff ρ _).mp hψ_diff_open))
      have hψ_Vcone : ψ δ₀ ∈ V_cone := by
        rw [hVcone_eq]
        exact hψ_diff_open
      have hψ_Wcore : ψ δ₀ ∈ W_core :=
        interior_subset (hCube_sub hψ_diff_closed).1
      have hInv_u0 : α_hat_inv u₀ = x_pr δ₀ :=
        hPL_α.2.2.2.2.1 (x_pr δ₀) hx0_closed
      have hψ_not_F : ψ δ₀ ∉ F_core := by
        intro hInF
        have hInInter : ψ δ₀ ∈ {y : R3 | y - p₀ ∈ closedCube3 ρ} ∩ F_core :=
          ⟨hψ_diff_closed, hInF⟩
        rw [hCone_F] at hInInter
        rcases hInInter with ⟨s, hs_Icc, q, hq_mem, hEq_p⟩
        have hρ_eq : ρ • u₀ = ρ • (s • q) := by
          have h1 : p₀ + ρ • u₀ = p₀ + (s * ρ) • q := hEq_p
          have h2 : (s * ρ) • q = ρ • (s • q) := by rw [mul_comm, mul_smul]
          rw [h2] at h1
          exact add_left_cancel h1
        have hu₀_sq : u₀ = s • q := (smul_right_inj (ne_of_gt hρ_pos)).mp hρ_eq
        have hu₀_eq_img : u₀ ∈ α_hat '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} := by
          rw [hα_equator]
          exact ⟨s, hs_Icc, q, hq_mem, hu₀_sq⟩
        rcases hu₀_eq_img with ⟨x', ⟨hx'_cl, hx'_1⟩, hx'_eq⟩
        have hx'_inv : α_hat_inv u₀ = x' := by
          rw [← hx'_eq]
          exact hPL_α.2.2.2.2.1 x' hx'_cl
        rw [hInv_u0] at hx'_inv
        have hcoord1 : (x_pr δ₀) 1 = x' 1 := congrArg (fun v : R3 => v 1) hx'_inv
        have hxpr1 : (x_pr δ₀) 1 = -s_pos * δ₀ := by
          dsimp [x_pr]
          simp [he1_1]
        rw [hxpr1, hx'_1] at hcoord1
        rcases hs_pos with rfl | rfl <;> linarith
      have hψ_in_pos : ψ δ₀ ∈ W_side s_pos :=
        hAll_pos ⟨hψ_Vcoh, hψ_Wcore, hψ_not_F⟩
      have hψ_in_neg : ψ δ₀ ∈ W_side (-s_pos) := by
        refine ⟨hψ_Vcone, ?_⟩
        have hsub : ρ⁻¹ • (ψ δ₀ - p₀) = u₀ := by
          dsimp [ψ]
          rw [add_sub_cancel_left, inv_smul_smul₀ (ne_of_gt hρ_pos)]
        rw [hsub, hInv_u0]
        have hxpr1 : (x_pr δ₀) 1 = -s_pos * δ₀ := by
          dsimp [x_pr]
          simp [he1_1]
        rw [hxpr1]
        calc 0 < δ₀ := hδ₀_pos
          _ = ((-s_pos) * (-s_pos)) * δ₀ := by rw [hs_sq, one_mul]
          _ = -s_pos * (-s_pos * δ₀) := by ring
      exact Set.disjoint_left.mp (hDisj_Ws s_pos) hψ_in_pos hψ_in_neg

    let s_flip : ℝ := if sgn = 1 then s_pos else s_neg
    have hs_flip : s_flip = 1 ∨ s_flip = -1 := by
      dsimp [s_flip]; split_ifs; exacts [hs_pos, hs_neg]
    refine ⟨s_flip, V_coh, hs_flip, hOpen_Vcoh, hp₀_Vcoh, hVcoh_sub, ?_⟩
    intro t₀ ht₀_mem hv₀_t₀ z hz_simp hz_in
    have hNonempty_inter : (tetFinset t₀ ∩ V_S₀).Nonempty :=
      ⟨v₀, Finset.mem_inter.mpr ⟨hv₀_t₀, hv₀⟩⟩
    obtain ⟨hSide1, hSidem1⟩ := hSimp_Ucoh t₀ ht₀_mem hNonempty_inter z hz_simp hz_in
    rcases hsgn with rfl | rfl
    · have hs_fl_eq : s_flip = s_pos := if_pos rfl
      rw [hs_fl_eq, hSide1]
      constructor
      · intro hInU
        exact (hSub_pos hInU).2
      · intro hPos_val
        have hz_Vcone : K₀.geomMap z ∈ V_cone := hVcoh_sub hz_in.1
        have hz_Ws : K₀.geomMap z ∈ W_side s_pos := ⟨hz_Vcone, hPos_val⟩
        have hz_union : K₀.geomMap z ∈ U_coh_pos ∪ U_coh_neg := hPart_Ucoh ▸ hz_in
        rcases hz_union with hInPos | hInNeg
        · exact hInPos
        · exfalso
          have hz_Wneg : K₀.geomMap z ∈ W_side (-s_pos) := hs_opp ▸ hSub_neg hInNeg
          exact Set.disjoint_left.mp (hDisj_Ws s_pos) hz_Ws hz_Wneg
    · have hs_fl_eq : s_flip = s_neg := if_neg (by norm_num)
      rw [hs_fl_eq, hSidem1]
      constructor
      · intro hInU
        exact (hSub_neg hInU).2
      · intro hNeg_val
        have hz_Vcone : K₀.geomMap z ∈ V_cone := hVcoh_sub hz_in.1
        have hz_Ws : K₀.geomMap z ∈ W_side s_neg := ⟨hz_Vcone, hNeg_val⟩
        have hz_union : K₀.geomMap z ∈ U_coh_pos ∪ U_coh_neg := hPart_Ucoh ▸ hz_in
        rcases hz_union with hInPos | hInNeg
        · exfalso
          have hz_Wpos : K₀.geomMap z ∈ W_side (-s_neg) := by
            have : -s_neg = s_pos := by rw [hs_opp, neg_neg]
            rw [this]
            exact hSub_pos hInPos
          exact Set.disjoint_left.mp (hDisj_Ws s_neg) hz_Ws hz_Wpos
        · exact hInNeg

  rcases hStage2 with ⟨s_flip, V_coh, hs_flip, hOpen_Vcoh, hp₀_Vcoh, _hVcoh_sub, hSign_match⟩
  clear hC9_inst
  obtain ⟨r_coh, hr_coh_pos, hBall_Vcoh⟩ := Metric.isOpen_iff.mp hOpen_Vcoh p₀ hp₀_Vcoh

  
  let flipLin : R3 →ₗ[ℝ] R3 := {
    toFun := fun x => BraidClosure.mkR3 (x 0) (s_flip * x 1) (x 2)
    map_add' := fun x y => by
      ext i; (fin_cases i <;> simp [BraidClosure.mkR3]); ring
    map_smul' := fun r x => by
      ext i; (fin_cases i <;> simp [BraidClosure.mkR3]); ring
  }

  have hs_flip_sq : s_flip * s_flip = 1 := by
    rcases hs_flip with rfl | rfl <;> norm_num
  have hs_flip_abs : |s_flip| = 1 := by
    rcases hs_flip with rfl | rfl <;> norm_num
  have hs_flip_ne : s_flip ≠ 0 := by
    rcases hs_flip with rfl | rfl <;> norm_num

  have hFlip_inv : ∀ x : R3, flipLin (flipLin x) = x := by
    intro x
    ext i
    fin_cases i <;> simp [flipLin, BraidClosure.mkR3]
    rw [← mul_assoc, hs_flip_sq, one_mul]

  have hFlip_1 : ∀ x : R3, (flipLin x) 1 = s_flip * x 1 := by
    intro x; simp [flipLin, BraidClosure.mkR3]

  have hFlip_norm : ∀ x : R3, cubeNorm3 (flipLin x) = cubeNorm3 x := by
    intro x
    unfold cubeNorm3
    have h0 : |(flipLin x) 0| = |x 0| := by simp [flipLin, BraidClosure.mkR3]
    have h1 : |(flipLin x) 1| = |x 1| := by
      simp [flipLin, BraidClosure.mkR3, abs_mul, hs_flip_abs]
    have h2 : |(flipLin x) 2| = |x 2| := by simp [flipLin, BraidClosure.mkR3]
    rw [h0, h1, h2]

  have hFlip_closed : ∀ x : R3, x ∈ closedCube3 1 → flipLin x ∈ closedCube3 1 := by
    intro x hx
    rw [hClosedCube_iff, hFlip_norm, ← hClosedCube_iff]
    exact hx

  have hFlip_bdry : ∀ x : R3, x ∈ plCubeBdry 1 → flipLin x ∈ plCubeBdry 1 := by
    intro x hx
    rw [hBdryCube_iff, hFlip_norm, ← hBdryCube_iff]
    exact hx

  have hBdry_sub_closed : plCubeBdry 1 ⊆ closedCube3 1 := fun _ hx => hx.1
  have hOpen_sub_closed : openCube3 1 ⊆ closedCube3 1 :=
    fun x hx => (hClosedCube_iff 1 x).mpr (le_of_lt ((hOpenCube_iff 1 x).mp hx))

  have hα_open_iff : ∀ x ∈ closedCube3 1, x ∈ openCube3 1 ↔ α_hat x ∈ openCube3 1 := by
    intro x hx
    constructor
    · intro hx_op
      rw [← hα_open]
      exact Set.mem_image_of_mem α_hat hx_op
    · intro hαx_op
      rw [← hα_open] at hαx_op
      rcases hαx_op with ⟨x', hx'_op, hx'_eq⟩
      have hx'_cl : x' ∈ closedCube3 1 := hOpen_sub_closed hx'_op
      have hxeq : x = x' := by
        calc x = α_hat_inv (α_hat x) := (hPL_α.2.2.2.2.1 x hx).symm
          _ = α_hat_inv (α_hat x') := by rw [hx'_eq]
          _ = x' := hPL_α.2.2.2.2.1 x' hx'_cl
      exact hxeq ▸ hx'_op

  have hα_bdry : ∀ x ∈ plCubeBdry 1, α_hat x ∈ plCubeBdry 1 := by
    intro x hx
    exact ⟨hPL_α.2.2.1 hx.1, fun h_op => hx.2 ((hα_open_iff x hx.1).mpr h_op)⟩

  have hαinv_bdry : ∀ u ∈ plCubeBdry 1, α_hat_inv u ∈ plCubeBdry 1 := by
    intro u hu
    have hw_cl : α_hat_inv u ∈ closedCube3 1 := hPL_α.2.2.2.1 hu.1
    refine ⟨hw_cl, fun hw_op => hu.2 ?_⟩
    have hαw : α_hat (α_hat_inv u) = u := hPL_α.2.2.2.2.2 u hu.1
    exact hαw ▸ (hα_open_iff (α_hat_inv u) hw_cl).mp hw_op

  let g : R3 → R3 := csus_r0l_cubeUnitProj p₀
  let f : R3 → R3 := fun u => flipLin (α_hat_inv u)

  have hf_bdry : ∀ u ∈ plCubeBdry 1, f u ∈ plCubeBdry 1 :=
    fun u hu => hFlip_bdry (α_hat_inv u) (hαinv_bdry u hu)

  
  have hZero_iff : ∀ u ∈ closedCube3 1, (α_hat_inv u) 1 = 0 ↔ p₀ + ρ • u ∈ F_core := by
    intro u hu
    have hpu_cube : (p₀ + ρ • u) - p₀ ∈ closedCube3 ρ := by
      rw [add_sub_cancel_left, hClosedCube_iff, hCubeNorm_smul, abs_of_pos hρ_pos]
      have hu_le : cubeNorm3 u ≤ 1 := (hClosedCube_iff 1 u).mp hu
      nlinarith
    constructor
    · intro h0
      have hx_mem : α_hat_inv u ∈ {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} :=
        ⟨hPL_α.2.2.2.1 hu, h0⟩
      have hu_img : u ∈ α_hat '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} :=
        ⟨α_hat_inv u, hx_mem, hPL_α.2.2.2.2.2 u hu⟩
      rw [hα_equator] at hu_img
      rcases hu_img with ⟨s, hs_Icc, q, hq_mem, rfl⟩
      have hInInter : p₀ + ρ • (s • q) ∈ {y : R3 | y - p₀ ∈ closedCube3 ρ} ∩ F_core := by
        rw [hCone_F]
        refine ⟨s, hs_Icc, q, hq_mem, ?_⟩
        rw [← mul_smul, mul_comm]
      exact hInInter.2
    · intro hInF
      have hInInter : p₀ + ρ • u ∈ {y : R3 | y - p₀ ∈ closedCube3 ρ} ∩ F_core :=
        ⟨hpu_cube, hInF⟩
      rw [hCone_F] at hInInter
      rcases hInInter with ⟨s, hs_Icc, q, hq_mem, hEq_p⟩
      have hρ_eq : ρ • u = ρ • (s • q) := by
        have h2 : (s * ρ) • q = ρ • (s • q) := by rw [mul_comm, mul_smul]
        rw [h2] at hEq_p
        exact add_left_cancel hEq_p
      have hu_sq : u = s • q := (smul_right_inj (ne_of_gt hρ_pos)).mp hρ_eq
      have hu_img : u ∈ α_hat '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} := by
        rw [hα_equator]
        exact ⟨s, hs_Icc, q, hq_mem, hu_sq⟩
      rcases hu_img with ⟨x, ⟨hx_cl, hx_1⟩, rfl⟩
      rw [hPL_α.2.2.2.2.1 x hx_cl]
      exact hx_1

  have hCont_coord1 : Continuous (fun v : R3 => v 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1

  
  have hIVT_fwd : ∀ u ∈ plCubeBdry 1, ∀ s₀ ∈ Set.Ioc (0 : ℝ) 1,
      (∀ s ∈ Set.Ioc (0 : ℝ) 1, p₀ + ρ • (s • u) ∉ F_core) →
      0 < s_flip * (α_hat_inv (s₀ • u)) 1 →
      0 < (f u) 1 := by
    intro u hu s₀ hs₀ hNoF hPos0
    have hu_norm : cubeNorm3 u = 1 := (hBdryCube_iff 1 u).mp hu
    let φ : ℝ → ℝ := fun s => s_flip * (α_hat_inv (s • u)) 1
    have hMaps_su : Set.MapsTo (fun s : ℝ => s • u) (Set.Icc s₀ 1) (closedCube3 1) := by
      intro s hs
      rw [hClosedCube_iff, hCubeNorm_smul, hu_norm, mul_one,
          abs_of_pos (lt_of_lt_of_le hs₀.1 hs.1)]
      exact hs.2
    have hCont_φ : ContinuousOn φ (Set.Icc s₀ 1) :=
      continuous_const.continuousOn.mul
        (hCont_coord1.comp_continuousOn
          (hPL_α.2.1.1.comp (continuous_id.smul continuous_const).continuousOn hMaps_su))
    have hNe_φ : ∀ s ∈ Set.Icc s₀ 1, φ s ≠ 0 := by
      intro s hs hZero
      have hsu_cl : s • u ∈ closedCube3 1 := hMaps_su hs
      have h0_coord : (α_hat_inv (s • u)) 1 = 0 :=
        (mul_eq_zero.mp hZero).resolve_left hs_flip_ne
      exact hNoF s ⟨lt_of_lt_of_le hs₀.1 hs.1, hs.2⟩ ((hZero_iff (s • u) hsu_cl).mp h0_coord)
    have hφ1_pos : 0 < φ 1 := by
      by_contra hle
      push_neg at hle
      have h0_mem : (0 : ℝ) ∈ Set.Icc (φ 1) (φ s₀) := ⟨hle, le_of_lt hPos0⟩
      obtain ⟨s_m, hs_m, hφ_sm⟩ := intermediate_value_Icc' hs₀.2 hCont_φ h0_mem
      exact hNe_φ s_m hs_m hφ_sm
    simpa [φ, f, hFlip_1] using hφ1_pos

  
  have hIVT_bwd : ∀ x ∈ plCubeBdry 1, 0 < x 1 →
      let u := α_hat (flipLin x)
      u ∈ plCubeBdry 1 ∧ f u = x ∧
      (∀ s ∈ Set.Ioc (0 : ℝ) 1, p₀ + ρ • (s • u) ∉ F_core) ∧
      (∀ s₀ ∈ Set.Ioc (0 : ℝ) 1, 0 < s_flip * (α_hat_inv (s₀ • u)) 1) := by
    intro x hx_bdry hx1_pos
    let w : R3 := flipLin x
    let u : R3 := α_hat w
    have hw_bdry : w ∈ plCubeBdry 1 := hFlip_bdry x hx_bdry
    have hw_cl : w ∈ closedCube3 1 := hw_bdry.1
    have hu_bdry : u ∈ plCubeBdry 1 := hα_bdry w hw_bdry
    have hu_norm : cubeNorm3 u = 1 := (hBdryCube_iff 1 u).mp hu_bdry
    have hInv_u : α_hat_inv u = w := hPL_α.2.2.2.2.1 w hw_cl
    have hfu : f u = x := by
      dsimp [f]
      rw [hInv_u]
      exact hFlip_inv x
    have hNoF : ∀ s ∈ Set.Ioc (0 : ℝ) 1, p₀ + ρ • (s • u) ∉ F_core := by
      intro s hs hInF
      have hsu_cl : s • u ∈ closedCube3 1 := by
        rw [hClosedCube_iff, hCubeNorm_smul, hu_norm, mul_one, abs_of_pos hs.1]
        exact hs.2
      have hpsu_cube : (p₀ + ρ • (s • u)) - p₀ ∈ closedCube3 ρ := by
        rw [add_sub_cancel_left, hClosedCube_iff, hCubeNorm_smul, abs_of_pos hρ_pos]
        have hle1 : cubeNorm3 (s • u) ≤ 1 := (hClosedCube_iff 1 _).mp hsu_cl
        nlinarith
      have hInInter : p₀ + ρ • (s • u) ∈ {y : R3 | y - p₀ ∈ closedCube3 ρ} ∩ F_core :=
        ⟨hpsu_cube, hInF⟩
      rw [hCone_F] at hInInter
      rcases hInInter with ⟨t, ht_Icc, q, hq_mem, hEq_p⟩
      have hρ_eq : ρ • (s • u) = ρ • (t • q) := by
        have h2 : (t * ρ) • q = ρ • (t • q) := by rw [mul_comm, mul_smul]
        rw [h2] at hEq_p
        exact add_left_cancel hEq_p
      have hsu_tq : s • u = t • q := (smul_right_inj (ne_of_gt hρ_pos)).mp hρ_eq
      have hq_norm : cubeNorm3 q = 1 := (hBdryCube_iff 1 q).mp (hVγ_bdry hq_mem)
      have hst_eq : s = t := by
        have hcn := congrArg cubeNorm3 hsu_tq
        rw [hCubeNorm_smul, hCubeNorm_smul, hu_norm, hq_norm, mul_one, mul_one,
            abs_of_pos hs.1, abs_of_nonneg ht_Icc.1] at hcn
        exact hcn
      subst hst_eq
      have hu_eq_q : u = q := (smul_right_inj (ne_of_gt hs.1)).mp hsu_tq
      have hu_img : u ∈ α_hat '' {z : R3 | z ∈ closedCube3 1 ∧ z 1 = 0} := by
        rw [hα_equator]
        exact ⟨1, ⟨zero_le_one, le_rfl⟩, q, hq_mem, by rw [one_smul, hu_eq_q]⟩
      rcases hu_img with ⟨z, ⟨hz_cl, hz_1⟩, hz_eq⟩
      have hz_w : w = z := by
        rw [← hInv_u, ← hz_eq]
        exact hPL_α.2.2.2.2.1 z hz_cl
      have hw1 : w 1 = 0 := hz_w ▸ hz_1
      rw [hFlip_1] at hw1
      have hx1_zero : x 1 = 0 := (mul_eq_zero.mp hw1).resolve_left hs_flip_ne
      linarith
    refine ⟨hu_bdry, hfu, hNoF, ?_⟩
    intro s₀ hs₀
    let φ : ℝ → ℝ := fun s => s_flip * (α_hat_inv (s • u)) 1
    have hMaps_su : Set.MapsTo (fun s : ℝ => s • u) (Set.Icc s₀ 1) (closedCube3 1) := by
      intro s hs
      rw [hClosedCube_iff, hCubeNorm_smul, hu_norm, mul_one,
          abs_of_pos (lt_of_lt_of_le hs₀.1 hs.1)]
      exact hs.2
    have hCont_φ : ContinuousOn φ (Set.Icc s₀ 1) :=
      continuous_const.continuousOn.mul
        (hCont_coord1.comp_continuousOn
          (hPL_α.2.1.1.comp (continuous_id.smul continuous_const).continuousOn hMaps_su))
    have hNe_φ : ∀ s ∈ Set.Icc s₀ 1, φ s ≠ 0 := by
      intro s hs hZero
      have hsu_cl : s • u ∈ closedCube3 1 := hMaps_su hs
      have h0_coord : (α_hat_inv (s • u)) 1 = 0 :=
        (mul_eq_zero.mp hZero).resolve_left hs_flip_ne
      exact hNoF s ⟨lt_of_lt_of_le hs₀.1 hs.1, hs.2⟩ ((hZero_iff (s • u) hsu_cl).mp h0_coord)
    have hφ1_eq : φ 1 = x 1 := by
      dsimp [φ]
      rw [one_smul, hInv_u, hFlip_1, ← mul_assoc, hs_flip_sq, one_mul]
    by_contra hle
    push_neg at hle
    have h0_mem : (0 : ℝ) ∈ Set.Icc (φ s₀) (φ 1) := ⟨hle, le_of_lt (hφ1_eq ▸ hx1_pos)⟩
    obtain ⟨s_m, hs_m, hφ_sm⟩ := intermediate_value_Icc hs₀.2 hCont_φ h0_mem
    exact hNe_φ s_m hs_m hφ_sm

  
  let L_oct := cutSurfByPlanes (csus_r0l_octPlanes p₀) L_raw
  obtain ⟨_, hOri_Loct, hCarr_Loct, hBdry_Loct, hChi_Loct, _, hSides_Loct⟩ :=
    hCut (csus_r0l_octPlanes p₀) L_raw hRaw_ori

  have hp₀_not_Loct : p₀ ∉ annSurfCarrier L_oct := hCarr_Loct ▸ hRaw_not_mem
  have hRay_Loct : ∀ y₁ ∈ annSurfCarrier L_oct, ∀ y₂ ∈ annSurfCarrier L_oct, ∀ s : ℝ,
      0 < s → y₂ - p₀ = s • (y₁ - p₀) → y₁ = y₂ := by
    rw [hCarr_Loct]
    exact hRaw_ray_inj

  let L_proj := L_oct.map (fun t => (g t.1, g t.2.1, g t.2.2))
  obtain ⟨hOri_Lproj, hCarr_Lproj, hSubBdry_Lproj, hBdry_Lproj, hChi_Lproj⟩ :=
    hOctSpec.1 L_oct p₀ hOri_Loct hp₀_not_Loct hRay_Loct hSides_Loct
  rw [hCarr_Loct] at hCarr_Lproj
  rw [hBdry_Loct] at hBdry_Lproj
  rw [hChi_Loct] at hChi_Lproj

  obtain ⟨cells_inv, hPart_inv, hAff_inv⟩ := hPL_α.2.1.2
  let L_cut := cutSurfByPlanes cells_inv.flatten L_proj
  obtain ⟨_, hOri_Lcut, hCarr_Lcut, hBdry_Lcut, hChi_Lcut, _, hSides_Lcut⟩ :=
    hCut cells_inv.flatten L_proj hOri_Lproj
  have hSubBdry_Lcut : annSurfCarrier L_cut ⊆ plCubeBdry 1 :=
    hCarr_Lcut ▸ hSubBdry_Lproj
  have hSubClosed_Lcut : annSurfCarrier L_cut ⊆ closedCube3 1 :=
    Set.Subset.trans hSubBdry_Lcut hBdry_sub_closed

  have hInj_f : Set.InjOn f (annSurfCarrier L_cut) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hu₁_cl : u₁ ∈ closedCube3 1 := hSubClosed_Lcut hu₁
    have hu₂_cl : u₂ ∈ closedCube3 1 := hSubClosed_Lcut hu₂
    have hInv_eq : α_hat_inv u₁ = α_hat_inv u₂ := by
      calc α_hat_inv u₁ = flipLin (flipLin (α_hat_inv u₁)) := (hFlip_inv _).symm
        _ = flipLin (flipLin (α_hat_inv u₂)) := by exact congrArg flipLin hEq
        _ = α_hat_inv u₂ := hFlip_inv _
    calc u₁ = α_hat (α_hat_inv u₁) := (hPL_α.2.2.2.2.2 u₁ hu₁_cl).symm
      _ = α_hat (α_hat_inv u₂) := by rw [hInv_eq]
      _ = u₂ := hPL_α.2.2.2.2.2 u₂ hu₂_cl

  
  have hAff_f : ∀ t' ∈ L_cut, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t') := by
    intro t' ht'
    let v₁ : R3 := t'.1
    let v₂ : R3 := t'.2.1
    let v₃ : R3 := t'.2.2
    have hConv_t' : Convex ℝ (annTriSet t') := convex_convexHull ℝ ({v₁, v₂, v₃} : Set R3)
    have hv₁_mem : v₁ ∈ annTriSet t' := subset_convexHull ℝ _ (Or.inl rfl)
    have hv₂_mem : v₂ ∈ annTriSet t' := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
    have hv₃_mem : v₃ ∈ annTriSet t' := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
    let m₁₂ : R3 := (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂
    have hm₁₂_mem : m₁₂ ∈ annTriSet t' :=
      hConv_t' hv₁_mem hv₂_mem (by norm_num) (by norm_num) (by norm_num)
    let q_c : R3 := (2 / 3 : ℝ) • m₁₂ + (1 / 3 : ℝ) • v₃
    have hqc_mem : q_c ∈ annTriSet t' :=
      hConv_t' hm₁₂_mem hv₃_mem (by norm_num) (by norm_num) (by norm_num)
    have hqc_eq : q_c = (1 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂ + (1 / 3 : ℝ) • v₃ := by
      dsimp [q_c, m₁₂]
      rw [smul_add, smul_smul, smul_smul]
      norm_num
    have hqc_cl : q_c ∈ closedCube3 1 := hSubClosed_Lcut ⟨t', ht', hqc_mem⟩
    rw [hPart_inv.2.2] at hqc_cl
    rcases hqc_cl with ⟨H₀, hH₀_mem, hqc_H₀⟩
    have hTri_sub_H₀ : annTriSet t' ⊆ polyCellSet H₀ := by
      intro y hy p hp
      have hp_flat : p ∈ cells_inv.flatten := List.mem_flatten.mpr ⟨H₀, hH₀_mem, hp⟩
      rcases hSides_Lcut t' ht' p hp_flat with hLe | hGe
      · exact hLe y hy
      · have hqc_le : inner ℝ p.1 q_c ≤ p.2 := hqc_H₀ p hp
        have hqc_inner : inner ℝ p.1 q_c =
            (1 / 3 : ℝ) * inner ℝ p.1 v₁ + (1 / 3 : ℝ) * inner ℝ p.1 v₂ +
              (1 / 3 : ℝ) * inner ℝ p.1 v₃ := by
          rw [hqc_eq, inner_add_right, inner_add_right,
              inner_smul_right, inner_smul_right, inner_smul_right]
        have hv₁_ge : p.2 ≤ inner ℝ p.1 v₁ := hGe v₁ hv₁_mem
        have hv₂_ge : p.2 ≤ inner ℝ p.1 v₂ := hGe v₂ hv₂_mem
        have hv₃_ge : p.2 ≤ inner ℝ p.1 v₃ := hGe v₃ hv₃_mem
        have hv₁_le : inner ℝ p.1 v₁ ≤ p.2 := by linarith
        have hv₂_le : inner ℝ p.1 v₂ ≤ p.2 := by linarith
        have hv₃_le : inner ℝ p.1 v₃ ≤ p.2 := by linarith
        have hHalfConv : Convex ℝ {z : R3 | inner ℝ p.1 z ≤ p.2} := by
          intro z₁ hz₁ z₂ hz₂ a b ha hb hab
          simp only [Set.mem_setOf_eq] at hz₁ hz₂ ⊢
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          calc a * inner ℝ p.1 z₁ + b * inner ℝ p.1 z₂
              ≤ a * p.2 + b * p.2 :=
                add_le_add (mul_le_mul_of_nonneg_left hz₁ ha)
                  (mul_le_mul_of_nonneg_left hz₂ hb)
            _ = (a + b) * p.2 := by ring
            _ = p.2 := by rw [hab, one_mul]
        have hVerts_sub : ({v₁, v₂, v₃} : Set R3) ⊆ {z : R3 | inner ℝ p.1 z ≤ p.2} := by
          rintro z (rfl | rfl | rfl)
          · exact hv₁_le
          · exact hv₂_le
          · exact hv₃_le
        exact convexHull_min hVerts_sub hHalfConv hy
    obtain ⟨A₀, hA₀_eq⟩ := hAff_inv H₀ hH₀_mem
    refine ⟨flipLin.toAffineMap.comp A₀, ?_⟩
    intro y hy
    change flipLin (α_hat_inv y) = flipLin (A₀ y)
    rw [hA₀_eq (hTri_sub_H₀ hy)]

  let T_cap := L_cut.map (fun t => (f t.1, f t.2.1, f t.2.2))
  obtain ⟨hOri_Tcap, hCarr_Tcap, hBdry_Tcap, hChi_Tcap⟩ :=
    hInjAff L_cut f hOri_Lcut hInj_f hAff_f
  rw [hCarr_Lcut, hCarr_Lproj] at hCarr_Tcap
  rw [hBdry_Lcut, hBdry_Lproj] at hBdry_Tcap
  rw [hChi_Lcut, hChi_Lproj] at hChi_Tcap

  
  
  have hSmall_step : ∀ u : R3,
      let s_star := min (1 / 2 : ℝ) (r_coh / (2 * (‖ρ • u‖ + 1)))
      s_star ∈ Set.Ioc (0 : ℝ) 1 ∧ p₀ + ρ • (s_star • u) ∈ V_coh := by
    intro u
    let D : ℝ := 2 * (‖ρ • u‖ + 1)
    have hnorm_nn : 0 ≤ ‖ρ • u‖ := norm_nonneg _
    have hD_pos : 0 < D := by dsimp [D]; linarith
    let s_star := min (1 / 2 : ℝ) (r_coh / D)
    have hs_pos : 0 < s_star := lt_min (by norm_num) (div_pos hr_coh_pos hD_pos)
    have hs_le : s_star ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    refine ⟨⟨hs_pos, hs_le⟩, hBall_Vcoh ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hsmul_comm : ρ • (s_star • u) = s_star • (ρ • u) := by
      rw [smul_smul, smul_smul, mul_comm]
    rw [hsmul_comm, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
    have hs_div : s_star ≤ r_coh / D := min_le_right _ _
    have hmul1 : s_star * ‖ρ • u‖ ≤ (r_coh / D) * (‖ρ • u‖ + 1) :=
      mul_le_mul hs_div (by linarith) hnorm_nn (le_of_lt (div_pos hr_coh_pos hD_pos))
    have hmul2 : (r_coh / D) * (‖ρ • u‖ + 1) = r_coh / 2 := by
      dsimp [D]
      have hne : ‖ρ • u‖ + 1 ≠ 0 := by linarith
      field_simp [hne]
    linarith

  
  have hProj_ray : ∀ y ∈ annSurfCarrier L_raw,
      g y ∈ plCubeBdry 1 ∧
      0 < ρ / cubeNorm3 (y - p₀) ∧
      ρ / cubeNorm3 (y - p₀) < 1 ∧
      ∀ s : ℝ, p₀ + ρ • (s • g y) =
        (1 - s * (ρ / cubeNorm3 (y - p₀))) • p₀ + (s * (ρ / cubeNorm3 (y - p₀))) • y := by
    intro y hy
    let c_y := cubeNorm3 (y - p₀)
    have hρ_lt_cy : ρ < c_y := lt_of_lt_of_le hρ_lt_ε₀ (hClear y hy)
    have hcy_pos : 0 < c_y := lt_trans hρ_pos hρ_lt_cy
    have hcy_ne : c_y ≠ 0 := ne_of_gt hcy_pos
    have hgy_bdry : g y ∈ plCubeBdry 1 := by
      rw [hBdryCube_iff]
      dsimp [g, csus_r0l_cubeUnitProj]
      rw [hCubeNorm_smul, abs_inv, abs_of_pos hcy_pos]
      exact inv_mul_cancel₀ hcy_ne
    refine ⟨hgy_bdry, div_pos hρ_pos hcy_pos, (div_lt_one hcy_pos).mpr hρ_lt_cy, ?_⟩
    intro s
    dsimp [g, csus_r0l_cubeUnitProj]
    rw [smul_smul, smul_smul]
    have hsc : ρ * s * (cubeNorm3 (y - p₀))⁻¹ = s * (ρ / cubeNorm3 (y - p₀)) := by
      rw [div_eq_mul_inv]; ring
    rw [hsc, smul_sub, sub_smul, one_smul]
    abel

  
  have hInc1 : {x : R3 | x ∈ plCubeBdry 1 ∧ 0 < x 1} ⊆ annSurfCarrier T_cap := by
    rintro x ⟨hx_bdry, hx1_pos⟩
    obtain ⟨hu_bdry, hfu, hRay_noF, hRay_pos⟩ := hIVT_bwd x hx_bdry hx1_pos
    let u := α_hat (flipLin x)
    have hu_norm : cubeNorm3 u = 1 := (hBdryCube_iff 1 u).mp hu_bdry
    obtain ⟨hs_star, hy_star_Vcoh⟩ := hSmall_step u
    let s_star := min (1 / 2 : ℝ) (r_coh / (2 * (‖ρ • u‖ + 1)))
    let y_star := p₀ + ρ • (s_star • u)
    have hy_star_cube : y_star - p₀ ∈ closedCube3 ρ := by
      dsimp [y_star]
      rw [add_sub_cancel_left, hClosedCube_iff, hCubeNorm_smul, hCubeNorm_smul,
          hu_norm, mul_one, abs_of_pos hρ_pos, abs_of_pos hs_star.1]
      exact mul_le_of_le_one_right (le_of_lt hρ_pos) hs_star.2
    have hy_star_int_ball := hCube_sub hy_star_cube
    have hy_star_W : y_star ∈ W_core := interior_subset hy_star_int_ball.1
    have hy_star_noF : y_star ∉ F_core := hRay_noF s_star hs_star
    obtain ⟨t₀, ht₀_mem, hv₀_t₀, z_star, hz_star_simp, hz_star_eq⟩ :=
      hIso y_star hy_star_W hy_star_int_ball.2
    have hInv_y_star : ρ⁻¹ • (K₀.geomMap z_star - p₀) = s_star • u := by
      rw [hz_star_eq]
      dsimp [y_star]
      rw [add_sub_cancel_left, inv_smul_smul₀ (ne_of_gt hρ_pos)]
    have hSide_t₀ : sideOfSimp (tetFinset t₀) = sgn := by
      apply (hSign_match t₀ ht₀_mem hv₀_t₀ z_star hz_star_simp
        ⟨hz_star_eq.symm ▸ hy_star_Vcoh, hz_star_eq.symm ▸ ⟨hy_star_W, hy_star_noF⟩⟩).mpr
      rw [hInv_y_star]
      exact hRay_pos s_star hs_star
    have ht₀_D : t₀ ∈ D_tets := by
      letI := Classical.propDecidable
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht₀_mem, decide_eq_true ⟨hv₀_t₀, hSide_t₀⟩⟩)
    have hz_ne_p₀ : K₀.geomMap z_star ≠ p₀ := by
      rw [hz_star_eq]
      intro hEq
      exact hy_star_noF (hEq.symm ▸ hp₀)
    obtain ⟨y_link, hy_link, Λ, hΛ, hHit_eq⟩ :=
      hRaw_hit t₀ ht₀_D z_star hz_star_simp hz_ne_p₀
    rw [hz_star_eq] at hHit_eq
    have hRay_eq : (s_star * ρ) • u = Λ • (y_link - p₀) := by
      have h1 : y_star - p₀ = (s_star * ρ) • u := by
        dsimp [y_star]
        rw [add_sub_cancel_left, mul_comm, mul_smul]
      exact h1.symm.trans hHit_eq
    have hsρ_pos : 0 < s_star * ρ := mul_pos hs_star.1 hρ_pos
    have hNorm_eq : s_star * ρ = Λ * cubeNorm3 (y_link - p₀) := by
      have hcn := congrArg cubeNorm3 hRay_eq
      rw [hCubeNorm_smul, hCubeNorm_smul, hu_norm, mul_one,
          abs_of_pos hsρ_pos, abs_of_pos hΛ.1] at hcn
      exact hcn
    have hcy_pos : 0 < cubeNorm3 (y_link - p₀) :=
      lt_of_lt_of_le hε₀_pos (hClear y_link hy_link)
    have hgy_eq_u : g y_link = u := by
      apply (smul_right_inj (ne_of_gt hsρ_pos)).mp
      dsimp [g, csus_r0l_cubeUnitProj]
      rw [smul_smul]
      have hsc : s_star * ρ * (cubeNorm3 (y_link - p₀))⁻¹ = Λ := by
        rw [hNorm_eq, mul_inv_cancel_right₀ (ne_of_gt hcy_pos)]
      rw [hsc, ← hRay_eq]
    rw [hCarr_Tcap]
    exact ⟨u, ⟨y_link, hy_link, hgy_eq_u⟩, hfu⟩

  
  have hInc2 : annSurfCarrier T_cap ⊆ {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 1} := by
    rw [hCarr_Tcap]
    rintro x ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨hgy_bdry, hty_pos, hty_lt1, hgy_ray⟩ := hProj_ray y hy
    refine ⟨hf_bdry (g y) hgy_bdry, ?_⟩
    by_cases hyF : y ∈ F_core
    · have hPt_F : p₀ + ρ • g y ∈ F_core := by
        have h1 := hgy_ray 1
        rw [one_smul, one_mul] at h1
        rw [h1]
        exact (hRaw_seg y hy).1 hyF _ ⟨le_of_lt hty_pos, le_of_lt hty_lt1⟩
      have h0 : (α_hat_inv (g y)) 1 = 0 :=
        (hZero_iff (g y) hgy_bdry.1).mpr hPt_F
      dsimp [f]
      rw [hFlip_1, h0, mul_zero]
    · obtain ⟨t₀, ht₀_D, hSeg_out⟩ := (hRaw_seg y hy).2 hyF
      have ht₀_pair : t₀ ∈ K₀.tets ∧ v₀ ∈ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = sgn := by
        letI := Classical.propDecidable
        obtain ⟨ht₀_mem, ht₀_dec⟩ := List.mem_filter.mp (List.mem_toFinset.mp ht₀_D)
        exact ⟨ht₀_mem, of_decide_eq_true ht₀_dec⟩
      obtain ⟨ht₀_mem, hv₀_t₀, hSide_t₀⟩ := ht₀_pair
      have hNoF_gy : ∀ s ∈ Set.Ioc (0 : ℝ) 1, p₀ + ρ • (s • g y) ∉ F_core := by
        intro s hs
        have hθ : s * (ρ / cubeNorm3 (y - p₀)) ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨mul_pos hs.1 hty_pos,
           le_of_lt (lt_of_le_of_lt (mul_le_of_le_one_left (le_of_lt hty_pos) hs.2) hty_lt1)⟩
        obtain ⟨z, _, hz_eq, hz_WF⟩ := hSeg_out _ hθ
        rw [hgy_ray s, ← hz_eq]
        exact hz_WF.2
      obtain ⟨hs₀, hy₀_Vcoh⟩ := hSmall_step (g y)
      let s₀ := min (1 / 2 : ℝ) (r_coh / (2 * (‖ρ • g y‖ + 1)))
      have hθ₀ : s₀ * (ρ / cubeNorm3 (y - p₀)) ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨mul_pos hs₀.1 hty_pos,
         le_of_lt (lt_of_le_of_lt (mul_le_of_le_one_left (le_of_lt hty_pos) hs₀.2) hty_lt1)⟩
      obtain ⟨z₀, hz₀_simp, hz₀_eq, hz₀_WF⟩ := hSeg_out _ hθ₀
      have hz₀_ray : K₀.geomMap z₀ = p₀ + ρ • (s₀ • g y) := hz₀_eq.trans (hgy_ray s₀).symm
      have hPos_s₀ : 0 < s_flip * (α_hat_inv (s₀ • g y)) 1 := by
        have h1 := (hSign_match t₀ ht₀_mem hv₀_t₀ z₀ hz₀_simp
          ⟨hz₀_ray.symm ▸ hy₀_Vcoh, hz₀_WF⟩).mp hSide_t₀
        have hsub : ρ⁻¹ • (K₀.geomMap z₀ - p₀) = s₀ • g y := by
          rw [hz₀_ray, add_sub_cancel_left, inv_smul_smul₀ (ne_of_gt hρ_pos)]
        rwa [hsub] at h1
      exact le_of_lt (hIVT_fwd (g y) hgy_bdry s₀ hs₀ hNoF_gy hPos_s₀)

  
  have hInc3 : annBdryCarrier T_cap ⊆ {x : R3 | x ∈ plCubeBdry 1 ∧ x 1 = 0} := by
    rw [hBdry_Tcap]
    rintro x ⟨_, ⟨y, hy_bdry, rfl⟩, rfl⟩
    have hy_surf : y ∈ annSurfCarrier L_raw := by
      rcases hy_bdry with ⟨e, he_bdry, hy_seg⟩
      have he_dir : e ∈ annDirEdges L_raw := (List.mem_filter.mp he_bdry).1
      rcases List.mem_flatMap.mp he_dir with ⟨t, ht_mem, he_in⟩
      have hConv_t : Convex ℝ (annTriSet t) := convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
      have hv1 : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have hv2 : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have hv3 : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
      rcases he_in with rfl | rfl | rfl
      · exact ⟨t, ht_mem, hConv_t.segment_subset hv1 hv2 hy_seg⟩
      · exact ⟨t, ht_mem, hConv_t.segment_subset hv2 hv3 hy_seg⟩
      · exact ⟨t, ht_mem, hConv_t.segment_subset hv3 hv1 hy_seg⟩
    obtain ⟨hgy_bdry, hty_pos, hty_lt1, hgy_ray⟩ := hProj_ray y hy_surf
    refine ⟨hf_bdry (g y) hgy_bdry, ?_⟩
    rcases hRaw_bdry y hy_bdry with hSeg_F | hSeg_bdryW
    · have hPt_F : p₀ + ρ • g y ∈ F_core := by
        have h1 := hgy_ray 1
        rw [one_smul, one_mul] at h1
        rw [h1]
        exact hSeg_F _ ⟨le_of_lt hty_pos, le_of_lt hty_lt1⟩
      have h0 : (α_hat_inv (g y)) 1 = 0 :=
        (hZero_iff (g y) hgy_bdry.1).mpr hPt_F
      dsimp [f]
      rw [hFlip_1, h0, mul_zero]
    · exfalso
      have hp₀_bdryW := hSeg_bdryW 0 ⟨le_rfl, zero_le_one⟩
      rw [sub_zero, one_smul, zero_smul, add_zero] at hp₀_bdryW
      exact hp₀_bdryW.2 hp₀_intW

  obtain ⟨hCarr_eq, hBdry_eq⟩ := hOctSpec.2 T_cap hOri_Tcap hInc1 hInc2 hInc3
  exact ⟨T_cap, hOri_Tcap, hCarr_eq, hBdry_eq, hChi_Tcap.trans hRaw_chi⟩


theorem csus_cbu_collar_tet_sign_and_face : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (V_out O_sub : Set R3) (Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3) (planes : List (R3 × ℝ))
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
      (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ)
      (v₀ : Fin (arrBuildCombMan3 planes R_box chambers).n) (sgn : ℝ),
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_arr_IsFlagSd1Base V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
        cells_βin cells_βout K K_fcore planes chambers V_S₀ →
      csus_tsl_IsCoherentSideSpec V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ K
        planes chambers V_S₀ sideOfSimp →
      v₀ ∈ V_S₀ →
      (sgn = 1 ∨ sgn = -1) →
      3 / 2 ≤ (Φ_col ((arrBuildCombMan3 planes R_box chambers).pos v₀)) 0 →
      (plTorusDist (Φ_col ((arrBuildCombMan3 planes R_box chambers).pos v₀)) = r₁ ∨
       plTorusDist (Φ_col ((arrBuildCombMan3 planes R_box chambers).pos v₀)) = r₂) →
      ∀ t₀ ∈ (arrBuildCombMan3 planes R_box chambers).tets,
        v₀ ∈ tetFinset t₀ →
        (let K₀ := arrBuildCombMan3 planes R_box chambers
         (∀ σ₃ ∈ chambers,
           K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀) ⊆ arrClosedFace planes R_box σ₃ →
           sideOfSimp (tetFinset t₀) = sgn →
           ∀ y ∈ arrClosedFace planes R_box σ₃, 0 ≤ sgn * ((Φ_col y) 1 - c)) ∧
         (∃ σ₃ ∈ chambers,
           K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀) ⊆ arrClosedFace planes R_box σ₃ ∧
           ∀ y ∈ arrClosedFace planes R_box σ₃,
             0 < sgn * ((Φ_col y) 1 - c) → sideOfSimp (tetFinset t₀) = sgn)) :=
by
  have hCrossDet : ∀ u v w : R3, inner ℝ (crossR3 u v) w = det3Vec u v w := by
    intro u v w
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [RCLike.inner_apply, crossR3, LeanEval.KnotTheory.BraidClosure.mkR3, det3Vec]
    ring
  have hTetEnds : ∀ (T : Tet3), 0 < tetDet T →
      T.1 ∈ polyCellSet (tetCell T) ∧ T.2.2.2 ∈ polyCellSet (tetCell T) := by
    intro T hTdet
    have he13 : det3Vec (T.2.2.1 - T.1) (T.2.2.2 - T.1) (T.2.2.2 - T.1) = 0 := by
      unfold det3Vec; ring
    have he23 : det3Vec (T.2.2.2 - T.1) (T.2.1 - T.1) (T.2.2.2 - T.1) = 0 := by
      unfold det3Vec; ring
    have hn1 : inner ℝ (tetNormal1 T) (T.2.2.2 - T.1) = 0 := by
      unfold tetNormal1; rw [hCrossDet, he13]
    have hn2 : inner ℝ (tetNormal2 T) (T.2.2.2 - T.1) = 0 := by
      unfold tetNormal2; rw [hCrossDet, he23]
    have hn3 : inner ℝ (tetNormal3 T) (T.2.2.2 - T.1) = tetDet T := by
      unfold tetNormal3 tetDet; rw [hCrossDet]
    have hn0 : inner ℝ (tetNormal0 T) (T.2.2.2 - T.1) = tetDet T := by
      unfold tetNormal0; rw [inner_add_left, inner_add_left, hn1, hn2, hn3]; ring
    have hT3_eq : T.2.2.2 = T.1 + (T.2.2.2 - T.1) := by abel
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [tetCell, List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | rfl | hp
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
      · dsimp only; linarith only [hTdet]
      · cases hp
    · intro p hp
      simp only [tetCell, List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | rfl | hp
      · dsimp only; rw [hT3_eq, inner_add_right, inner_neg_left, inner_neg_left, hn1]; linarith only []
      · dsimp only; rw [hT3_eq, inner_add_right, inner_neg_left, inner_neg_left, hn2]; linarith only []
      · dsimp only; rw [hT3_eq, inner_add_right, inner_neg_left, inner_neg_left, hn3]; linarith only [hTdet]
      · dsimp only; rw [hT3_eq, inner_add_right, hn0]
      · cases hp
  have hSd1 : ∀ (M₀ : CombMan3)
      (t₀ : Fin M₀.n × Fin M₀.n × Fin M₀.n × Fin M₀.n) (v₀ : Fin M₀.n),
      t₀ ∈ M₀.tets →
      v₀ ∈ tetFinset t₀ →
      (∀ t₁ ∈ (sdCombMan M₀).tets,
        0 < det3Vec ((sdCombMan M₀).pos t₁.2.1 - (sdCombMan M₀).pos t₁.1)
          ((sdCombMan M₀).pos t₁.2.2.1 - (sdCombMan M₀).pos t₁.1)
          ((sdCombMan M₀).pos t₁.2.2.2 - (sdCombMan M₀).pos t₁.1)) →
      let z_t₀ := M₀.geomMap (simpBarycenter M₀.n (tetFinset t₀))
      z_t₀ ∈ M₀.geomMap '' simplexCarrier M₀.n (tetFinset t₀) ∧
      tetFinset t₀ ∈ sdVertFinset M₀ ∧
      (∃ u_t : Fin (sdCombMan M₀).n,
        sdSimplexDef M₀ u_t = tetFinset t₀ ∧ (sdCombMan M₀).pos u_t = z_t₀) ∧
      (∃ t₁ ∈ (sdCombMan M₀).tets,
        let T : Tet3 := ((sdCombMan M₀).pos t₁.1, (sdCombMan M₀).pos t₁.2.1,
                         (sdCombMan M₀).pos t₁.2.2.1, (sdCombMan M₀).pos t₁.2.2.2)
        M₀.pos v₀ ∈ polyCellSet (tetCell T) ∧ z_t₀ ∈ polyCellSet (tetCell T)) := by
    intro M₀ t₀ v₀ ht₀ hv₀_tet hDet
    dsimp only
    have hs_ne : (tetFinset t₀).Nonempty := ⟨v₀, hv₀_tet⟩
    have hcard_pos : 0 < ((tetFinset t₀).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hs_ne)
    have hcard_ne : ((tetFinset t₀).card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    have hz_img : M₀.geomMap (simpBarycenter M₀.n (tetFinset t₀)) ∈
        M₀.geomMap '' simplexCarrier M₀.n (tetFinset t₀) := by
      refine ⟨simpBarycenter M₀.n (tetFinset t₀), ⟨?_, ?_, ?_⟩, rfl⟩
      · intro i
        unfold simpBarycenter
        split_ifs
        · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
        · exact le_rfl
      · have hsub : ∑ i : Fin M₀.n, simpBarycenter M₀.n (tetFinset t₀) i =
            ∑ i ∈ tetFinset t₀, simpBarycenter M₀.n (tetFinset t₀) i :=
          (Finset.sum_subset (Finset.subset_univ (tetFinset t₀))
            (fun i _ hi => if_neg hi)).symm
        have hcongr : ∑ i ∈ tetFinset t₀, simpBarycenter M₀.n (tetFinset t₀) i =
            ∑ _i ∈ tetFinset t₀, (1 : ℝ) / ((tetFinset t₀).card : ℝ) :=
          Finset.sum_congr rfl (fun i hi => if_pos hi)
        rw [hsub, hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_ne]
      · intro i hi
        exact if_neg hi
    have hv₀_bary : M₀.geomMap (simpBarycenter M₀.n ({v₀} : Finset (Fin M₀.n))) = M₀.pos v₀ := by
      unfold CombMan3.geomMap simpBarycenter
      rw [Finset.sum_eq_single v₀]
      · simp
      · intro b _ hb; simp [hb]
      · intro habs; exact absurd (Finset.mem_univ v₀) habs
    have htet_sd : tetFinset t₀ ∈ sdVertFinset M₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_ne, t₀, ht₀, Finset.Subset.rfl⟩
    have hv₀_sd : ({v₀} : Finset (Fin M₀.n)) ∈ sdVertFinset M₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty v₀,
        t₀, ht₀, Finset.singleton_subset_iff.mpr hv₀_tet⟩
    have hMkSimp : ∀ (s : Finset (Fin M₀.n)), s ∈ sdVertFinset M₀ →
        sdSimplexDef M₀ (sdMkInTet M₀ t₀ ht₀ s) = s := by
      intro s hs
      unfold sdSimplexDef sdMkInTet
      rw [dif_pos hs, Equiv.symm_apply_apply]
    have hMkPos : ∀ (s : Finset (Fin M₀.n)), s ∈ sdVertFinset M₀ →
        (sdCombMan M₀).pos (sdMkInTet M₀ t₀ ht₀ s) = M₀.geomMap (simpBarycenter M₀.n s) := by
      intro s hs
      change sdPos M₀ (sdMkInTet M₀ t₀ ht₀ s) = M₀.geomMap (simpBarycenter M₀.n s)
      unfold sdPos
      rw [hMkSimp s hs]
    let mk := sdMkInTet M₀ t₀ ht₀
    have ht₁_ex : ∃ t₁ ∈ sdTetEmit M₀ t₀ ht₀,
        t₁.1 = mk ({v₀} : Finset (Fin M₀.n)) ∧
        t₁.2.2.2 = mk (tetFinset t₀) := by
      have hv_cases : v₀ = t₀.1 ∨ v₀ = t₀.2.1 ∨ v₀ = t₀.2.2.1 ∨ v₀ = t₀.2.2.2 := by
        simpa only [tetFinset, Finset.mem_insert, Finset.mem_singleton] using hv₀_tet
      rcases hv_cases with hv_eq | hv_eq | hv_eq | hv_eq
      · refine ⟨(mk {t₀.1}, mk {t₀.1, t₀.2.1}, mk {t₀.1, t₀.2.1, t₀.2.2.1},
            mk {t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2}),
          List.Mem.head _, by rw [hv_eq], rfl⟩
      · refine ⟨(mk {t₀.2.1}, mk {t₀.2.1, t₀.1}, mk {t₀.2.1, t₀.1, t₀.2.2.2},
            mk {t₀.2.1, t₀.1, t₀.2.2.2, t₀.2.2.1}),
          List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
          by rw [hv_eq], ?_⟩
        apply congrArg mk; ext x; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨(mk {t₀.2.2.1}, mk {t₀.2.2.1, t₀.1}, mk {t₀.2.2.1, t₀.1, t₀.2.1},
            mk {t₀.2.2.1, t₀.1, t₀.2.1, t₀.2.2.2}),
          List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))),
          by rw [hv_eq], ?_⟩
        apply congrArg mk; ext x; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨(mk {t₀.2.2.2}, mk {t₀.2.2.2, t₀.1}, mk {t₀.2.2.2, t₀.1, t₀.2.2.1},
            mk {t₀.2.2.2, t₀.1, t₀.2.2.1, t₀.2.1}),
          List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))),
          by rw [hv_eq], ?_⟩
        apply congrArg mk; ext x; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    obtain ⟨t₁, ht₁_emit, ht₁_0, ht₁_3⟩ := ht₁_ex
    have ht₁_mem : t₁ ∈ (sdCombMan M₀).tets := by
      change t₁ ∈ sdTets M₀
      unfold sdTets
      exact List.mem_flatMap.mpr ⟨⟨t₀, ht₀⟩, List.mem_attach _ _, ht₁_emit⟩
    let T : Tet3 := ((sdCombMan M₀).pos t₁.1, (sdCombMan M₀).pos t₁.2.1,
                     (sdCombMan M₀).pos t₁.2.2.1, (sdCombMan M₀).pos t₁.2.2.2)
    have hEnds := hTetEnds T (hDet t₁ ht₁_mem)
    have hT1 : T.1 = M₀.pos v₀ := by
      change (sdCombMan M₀).pos t₁.1 = M₀.pos v₀
      rw [ht₁_0, hMkPos _ hv₀_sd, hv₀_bary]
    have hT3 : T.2.2.2 = M₀.geomMap (simpBarycenter M₀.n (tetFinset t₀)) := by
      change (sdCombMan M₀).pos t₁.2.2.2 = M₀.geomMap (simpBarycenter M₀.n (tetFinset t₀))
      rw [ht₁_3, hMkPos _ htet_sd]
    refine ⟨hz_img, htet_sd, ⟨mk (tetFinset t₀), hMkSimp _ htet_sd, hMkPos _ htet_sd⟩,
      ⟨t₁, ht₁_mem, ?_, ?_⟩⟩
    · rw [← hT1]; exact hEnds.1
    · rw [← hT3]; exact hEnds.2
  intro hArr V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ cells_βin cells_βout
    K K_fcore planes chambers V_S₀ sideOfSimp v₀ sgn
    hr₁_lo hr₁_lt hr₁'_hi hr₂'_lo hr₂'_lt hr₂_hi
    hFlag hSideSpec hv₀ hsgn hp₀_x0 hr_bdry t₀ ht₀ hv₀_tet
  let K₀ := arrBuildCombMan3 planes R_box chambers
  let K₁ := sdCombMan K₀
  let z_t₀ := K₀.geomMap (simpBarycenter K₀.n (tetFinset t₀))
  obtain ⟨hGrid, _, hCh_ne, hCh, _, hFaceProps, _, _, _, _, _, _, _,
    hK1_det, _, _, _, _, hVS0_rk, _, _, _, _, _, _, _, hK1_tetProps⟩ := id hFlag
  obtain ⟨_, _, _, hSide_pm, _, _, _, hSide_col, _⟩ := id hSideSpec
  have hPoset := hArr planes R_box 1 hGrid
  obtain ⟨hLe_refl, hLe_trans, _, _, hClosed_iff, _, hFace_props, _, _,
    hBary_props, _, _, _, _, _, _, _, _, _, _, hCombSpec⟩ := id hPoset
  have hComb := hCombSpec chambers hCh_ne (fun τ hτ => ⟨(hCh τ hτ).1, (hCh τ hτ).2.1⟩)
  obtain ⟨_, _, _, hVertPos, _, _, _, _, _, _, _, _, hTetFlags, _⟩ := id hComb
  obtain ⟨hz_img, htet_sd, ⟨u_t, hu_t_def, hu_t_pos⟩, ⟨t₁, ht₁_mem, hp₀_cell, hz_cell⟩⟩ :=
    hSd1 K₀ t₀ v₀ ht₀ hv₀_tet hK1_det
  have htet_map : tetFinset t₀ ∈ K₀.tets.map tetFinset :=
    List.mem_map.mpr ⟨t₀, ht₀, rfl⟩
  obtain ⟨_, F, hF, hImg⟩ := (hTetFlags (tetFinset t₀)).mp htet_map
  have hF_flag : IsArrFlag4 planes R_box chambers F := by
    letI := Classical.propDecidable
    unfold arrFlags at hF
    exact (Finset.mem_filter.mp hF).2
  obtain ⟨hF0_real, hF1_real, hF2_real, hF3_ch,
    _, _, _, _, hLe01, hLe12, hLe23⟩ := hF_flag
  have hF3_real : F.2.2.2 ∈ arrRealizable planes R_box := (hCh F.2.2.2 hF3_ch).1
  have hF3_in_img : F.2.2.2 ∈ (tetFinset t₀).image (arrVertOf planes R_box chambers) := by
    rw [hImg]; simp
  obtain ⟨v₃, hv₃_tet, hv₃_eq⟩ := Finset.mem_image.mp hF3_in_img
  have hnot_sub : ¬ (tetFinset t₀ ⊆ V_S₀) := by
    intro hsub
    have hv₃_rk_le := (hVS0_rk v₃ (hsub hv₃_tet)).1
    have hF3_rk : arrRank planes F.2.2.2 = 3 := (hCh F.2.2.2 hF3_ch).2.1
    rw [hv₃_eq] at hv₃_rk_le
    omega
  have hu_t_sdiff : u_t ∈ Finset.univ \ csus_VS1 K₀ V_S₀ := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hu_in
    letI := Classical.propDecidable
    unfold csus_VS1 at hu_in
    have hsub := (Finset.mem_filter.mp hu_in).2
    rw [hu_t_def] at hsub
    exact hnot_sub hsub
  have hVert_in_face : ∀ v ∈ tetFinset t₀, K₀.pos v ∈ arrClosedFace planes R_box F.2.2.2 := by
    intro v hv
    have hv_img : arrVertOf planes R_box chambers v ∈
        ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes.length)) := by
      rw [← hImg]
      exact Finset.mem_image_of_mem _ hv
    have hv_le : arrVertOf planes R_box chambers v ∈ arrRealizable planes R_box ∧
        arrSignLe (arrVertOf planes R_box chambers v) F.2.2.2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_img
      rcases hv_img with h0 | h1 | h2 | h3
      · rw [h0]
        exact ⟨hF0_real, hLe_trans _ _ _ hLe01 (hLe_trans _ _ _ hLe12 hLe23)⟩
      · rw [h1]
        exact ⟨hF1_real, hLe_trans _ _ _ hLe12 hLe23⟩
      · rw [h2]
        exact ⟨hF2_real, hLe23⟩
      · rw [h3]
        exact ⟨hF3_real, hLe_refl _⟩
    have hpos_eq : K₀.pos v = arrBary planes R_box (arrVertOf planes R_box chambers v) :=
      (hVertPos v).2
    have hbary_rel : K₀.pos v ∈ arrRelInt planes R_box (arrVertOf planes R_box chambers v) := by
      rw [hpos_eq]
      exact (hBary_props _ hv_le.1).2.2.1
    obtain ⟨hpos_cube, hpos_sign⟩ := hbary_rel
    rw [hClosed_iff F.2.2.2 hF3_real (K₀.pos v) hpos_cube, hpos_sign]
    exact hv_le.2
  have hSub_F : K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀) ⊆
      arrClosedFace planes R_box F.2.2.2 := by
    rintro y ⟨w, ⟨hw_nn, hw_sum, hw_supp⟩, rfl⟩
    have hw_sum_tet : ∑ i ∈ tetFinset t₀, w i = 1 := by
      rw [← hw_sum]
      exact Finset.sum_subset (Finset.subset_univ (tetFinset t₀))
        (fun i _ hi => hw_supp i hi)
    have hgeom_tet : K₀.geomMap w = ∑ i ∈ tetFinset t₀, w i • K₀.pos i := by
      unfold CombMan3.geomMap
      exact (Finset.sum_subset (Finset.subset_univ (tetFinset t₀))
        (fun i _ hi => by rw [hw_supp i hi, zero_smul])).symm
    rw [hgeom_tet]
    exact Convex.sum_mem (hFace_props F.2.2.2 hF3_real).2.2.1
      (fun i _ => hw_nn i) hw_sum_tet (fun i hi => hVert_in_face i hi)
  have hTetP := hK1_tetProps t₁ ht₁_mem
  have hx0_tri := hTetP.2.2.2.1
  have hr_cuts := hTetP.2.2.2.2.2.1
  have hz_x0 : 0 ≤ (Φ_col z_t₀) 0 := by
    rcases hx0_tri with h_le0 | h_01 | h_ge1
    · have h0 := h_le0 (K₀.pos v₀) hp₀_cell; linarith only [hp₀_x0, h0]
    · have h0 := (h_01 (K₀.pos v₀) hp₀_cell).2; linarith only [hp₀_x0, h0]
    · have h0 := h_ge1 z_t₀ hz_cell; linarith only [h0]
  have hr₁_lt_rB : r₁ < csus_rB r₁' δ_col := by
    unfold csus_rB; linarith only [hr₁_lt, hr₁'_hi]
  have hrC_lt_r₂ : csus_rC r₂' δ_col < r₂ := by
    unfold csus_rC; linarith only [hr₂'_lo, hr₂'_lt]
  have hz_rad : plTorusDist (Φ_col z_t₀) ≤ csus_rB r₁' δ_col ∨
      csus_rC r₂' δ_col ≤ plTorusDist (Φ_col z_t₀) := by
    rcases hr_bdry with hr1 | hr2
    · have hmem_rB : csus_rB r₁' δ_col ∈
          ([r₁, r₁', csus_rA r₁' δ_col, csus_rB r₁' δ_col,
            csus_rC r₂' δ_col, csus_rD r₂' δ_col, r₂', r₂] : List ℝ) :=
        List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      rcases hr_cuts (csus_rB r₁' δ_col) hmem_rB with h_le | h_ge
      · exact Or.inl (h_le z_t₀ hz_cell)
      · have h0 := h_ge (K₀.pos v₀) hp₀_cell; linarith only [hr1, hr₁_lt_rB, h0]
    · have hmem_rC : csus_rC r₂' δ_col ∈
          ([r₁, r₁', csus_rA r₁' δ_col, csus_rB r₁' δ_col,
            csus_rC r₂' δ_col, csus_rD r₂' δ_col, r₂', r₂] : List ℝ) :=
        List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      rcases hr_cuts (csus_rC r₂' δ_col) hmem_rC with h_le | h_ge
      · have h0 := h_le (K₀.pos v₀) hp₀_cell; linarith only [hr2, hrC_lt_r₂, h0]
      · exact Or.inr (h_ge z_t₀ hz_cell)
  have hv₀_inter_ut : (sdSimplexDef K₀ u_t ∩ V_S₀).Nonempty := by
    rw [hu_t_def]
    exact ⟨v₀, Finset.mem_inter.mpr ⟨hv₀_tet, hv₀⟩⟩
  have h_pin : 0 < sideOfSimp (tetFinset t₀) * ((Φ_col z_t₀) 1 - c) := by
    have hx0_ut : 0 ≤ (Φ_col (K₁.pos u_t)) 0 := by rw [hu_t_pos]; exact hz_x0
    have hrad_ut : plTorusDist (Φ_col (K₁.pos u_t)) ≤ csus_rB r₁' δ_col ∨
        csus_rC r₂' δ_col ≤ plTorusDist (Φ_col (K₁.pos u_t)) := by
      rw [hu_t_pos]; exact hz_rad
    have hraw := (hSide_col u_t hu_t_sdiff hx0_ut hrad_ut).2 hv₀_inter_ut
    rwa [hu_t_def, hu_t_pos] at hraw
  have h_pm : sideOfSimp (tetFinset t₀) = 1 ∨ sideOfSimp (tetFinset t₀) = -1 :=
    hSide_pm (tetFinset t₀) htet_sd ⟨v₀, Finset.mem_inter.mpr ⟨hv₀_tet, hv₀⟩⟩ hnot_sub
  refine ⟨?_, ⟨F.2.2.2, hF3_ch, hSub_F, ?_⟩⟩
  · intro σ₃ hσ₃ hSub hSideEq y hy
    have hz_face : z_t₀ ∈ arrClosedFace planes R_box σ₃ := hSub hz_img
    have h_pin_sgn : 0 < sgn * ((Φ_col z_t₀) 1 - c) := hSideEq ▸ h_pin
    rcases (hFaceProps σ₃ hσ₃).2.2.1 with h_le_c | h_ge_c <;> rcases hsgn with rfl | rfl
    · have h0 := h_le_c z_t₀ hz_face; linarith only [h_pin_sgn, h0]
    · have h0 := h_le_c y hy; linarith only [h0]
    · have h0 := h_ge_c y hy; linarith only [h0]
    · have h0 := h_ge_c z_t₀ hz_face; linarith only [h_pin_sgn, h0]
  · intro y hy hy_pos
    have hz_face : z_t₀ ∈ arrClosedFace planes R_box F.2.2.2 := hSub_F hz_img
    rcases (hFaceProps F.2.2.2 hF3_ch).2.2.1 with h_le_c | h_ge_c <;>
      rcases hsgn with rfl | rfl <;>
      rcases h_pm with h_s1 | h_sm1
    · have h0 := h_le_c y hy; linarith only [hy_pos, h0]
    · have h0 := h_le_c y hy; linarith only [hy_pos, h0]
    · have h0 := h_le_c z_t₀ hz_face
      have hp : 0 < 1 * ((Φ_col z_t₀) 1 - c) := h_s1 ▸ h_pin
      linarith only [hp, h0]
    · exact h_sm1
    · exact h_s1
    · have h0 := h_ge_c z_t₀ hz_face
      have hp : 0 < (-1) * ((Φ_col z_t₀) 1 - c) := h_sm1 ▸ h_pin
      linarith only [hp, h0]
    · have h0 := h_ge_c y hy; linarith only [hy_pos, h0]
    · have h0 := h_ge_c y hy; linarith only [hy_pos, h0]


theorem csus_cbu_collar_pullback_to_cone_link : PAOrientedToolkitProp →
    (∀ (S : List AnnTri3) (f : R3 → R3),
      IsOrientedTriSurf2 S →
      Set.InjOn f (annSurfCarrier S) →
      (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
      (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = f '' annSurfCarrier S ∧
       annBdryCarrier S' = f '' annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S)) →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3) (planes : List (R3 × ℝ))
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
      (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ)
      (v₀ : Fin (arrBuildCombMan3 planes R_box chambers).n) (sgn : ℝ) (L_raw : List AnnTri3),
      (σ_ori = 1 ∨ σ_ori = -1) →
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} =
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} →
      {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_arr_IsTrimmedCoreSurf V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
        R_box cells_βin cells_βout K K_fcore →
      csus_arr_IsFlagSd1Base V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
        cells_βin cells_βout K K_fcore planes chambers V_S₀ →
      ({y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} ⊆
        compCoreShell V_out O_sub Φ_col r₁ r₂) →
      v₀ ∈ V_S₀ →
      (sgn = 1 ∨ sgn = -1) →
      csus_r0l_IsRawHalfLinkSpec V_out O_sub Φ_col r₁ r₂ R_box K
        planes chambers sideOfSimp v₀ sgn L_raw →
      (plTorusDist (Φ_col ((arrBuildCombMan3 planes R_box chambers).pos v₀)) = r₁ ∨
       plTorusDist (Φ_col ((arrBuildCombMan3 planes R_box chambers).pos v₀)) = r₂) →
      (∀ t₀ ∈ (arrBuildCombMan3 planes R_box chambers).tets,
        v₀ ∈ tetFinset t₀ →
        (let K₀ := arrBuildCombMan3 planes R_box chambers
         (∀ σ₃ ∈ chambers,
           K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀) ⊆ arrClosedFace planes R_box σ₃ →
           sideOfSimp (tetFinset t₀) = sgn →
           ∀ y ∈ arrClosedFace planes R_box σ₃, 0 ≤ sgn * ((Φ_col y) 1 - c)) ∧
         (∃ σ₃ ∈ chambers,
           K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀) ⊆ arrClosedFace planes R_box σ₃ ∧
           ∀ y ∈ arrClosedFace planes R_box σ₃,
             0 < sgn * ((Φ_col y) 1 - c) → sideOfSimp (tetFinset t₀) = sgn))) →
      ∃ L_cone : List AnnTri3,
        annNegTwoChi L_cone = annNegTwoChi L_raw ∧
        (csus_cbu_IsConeLinkFor csus_cbu_phiSide L_cone ∨
         csus_cbu_IsConeLinkFor csus_cbu_phiOut L_cone ∨
         csus_cbu_IsConeLinkFor csus_cbu_phiIn L_cone) :=
by
  
  have hS2 : ∀ (u₀ : R3) (c r_star s_rad sgn : ℝ),
      0 < r_star →
      r_star ≤ 1 / 2 →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 ≤ u₀ 0 →
      u₀ 1 = c →
      plTorusDist u₀ = r_star →
      (s_rad = 1 ∨ s_rad = -1) →
      (sgn = 1 ∨ sgn = -1) →
      ∃ (δ_stratum : ℝ) (P_lin P_inv : R3 →ₗ[ℝ] R3) (ψ_rad φ : R3 → ℝ),
        0 < δ_stratum ∧
        (φ = csus_cbu_phiSide ∨ φ = csus_cbu_phiOut ∨ φ = csus_cbu_phiIn) ∧
        (∀ w : R3, P_inv (P_lin w) = w) ∧
        (∀ x : R3, P_lin (P_inv x) = x) ∧
        (∀ x : R3, cubeNorm3 (P_inv x) = cubeNorm3 x) ∧
        (∀ x : R3, sgn * ((u₀ + P_inv x) 1 - c) = x 1) ∧
        (∀ u : R3, cubeNorm3 (u - u₀) < δ_stratum →
          0 ≤ u 0 ∧ |plTorusDist u - r_star| ≤ cubeNorm3 (u - u₀)) ∧
        (∀ x : R3, cubeNorm3 x < δ_stratum →
          s_rad * (plTorusDist (u₀ + P_inv x) - r_star) = ψ_rad x) ∧
        (∀ x : R3, φ x = min (ψ_rad x) (x 1)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ d : R3, ψ_rad (t • d) = t * ψ_rad d) := by
    intro u₀ c r_star s_rad sgn hr_pos hr_le hc hu₀_0 hu₀_1 hdist_u₀ hs_rad hsgn
    have hc_lo : -(1 / 64 : ℝ) < c := hc.1
    have hc_hi : c < 1 / 64 := hc.2
    have hs_sq : s_rad * s_rad = 1 := by rcases hs_rad with rfl | rfl <;> norm_num
    have hs_abs : |s_rad| = 1 := by rcases hs_rad with rfl | rfl <;> norm_num
    have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hu₀_0_ge : 3 / 2 ≤ u₀ 0 := by
      have h1 : |max (|u₀ 0|) (|u₀ 1|) - 2| ≤ r_star := by
        rw [← hdist_u₀]; exact le_max_left _ _
      have h2 : 3 / 2 ≤ max (|u₀ 0|) (|u₀ 1|) := by
        have := (abs_le.mp h1).1; linarith
      have h3 : |u₀ 1| < 3 / 2 := by
        rw [hu₀_1, abs_lt]; constructor <;> linarith
      have h4 : max (|u₀ 0|) (|u₀ 1|) = |u₀ 0| := by
        apply max_eq_left
        by_contra hlt
        have hlt' : |u₀ 0| < |u₀ 1| := lt_of_not_ge hlt
        have : max (|u₀ 0|) (|u₀ 1|) = |u₀ 1| := max_eq_right (le_of_lt hlt')
        linarith
      rw [h4, abs_of_nonneg hu₀_0] at h2
      exact h2
    have hr_eq_max : r_star = max (|u₀ 0 - 2|) (|u₀ 2|) := by
      rw [← hdist_u₀]; unfold plTorusDist
      have h_abs0 : |u₀ 0| = u₀ 0 := abs_of_nonneg hu₀_0
      have h_abs1 : |u₀ 1| ≤ u₀ 0 := by
        rw [hu₀_1]; exact le_trans (le_of_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)) (by linarith)
      rw [h_abs0, max_eq_left h_abs1]
    have hLocalPl : ∀ u : R3, cubeNorm3 (u - u₀) < 1 / 16 →
        0 ≤ u 0 ∧ plTorusDist u = max (|u 0 - 2|) (|u 2|) ∧
        |plTorusDist u - r_star| ≤ cubeNorm3 (u - u₀) := by
      intro u hu
      have h0 : |u 0 - u₀ 0| ≤ cubeNorm3 (u - u₀) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have h1 : |u 1 - u₀ 1| ≤ cubeNorm3 (u - u₀) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have h2 : |u 2 - u₀ 2| ≤ cubeNorm3 (u - u₀) := le_max_right _ _
      have hd0 : |u 0 - u₀ 0| < 1 / 16 := lt_of_le_of_lt h0 hu
      have hd1 : |u 1 - u₀ 1| < 1 / 16 := lt_of_le_of_lt h1 hu
      have hu0_gt : 23 / 16 < u 0 := by
        have := (abs_lt.mp hd0).1; linarith
      have hu0_nn : 0 ≤ u 0 := by linarith
      have hu1_lt : |u 1| ≤ u 0 := by
        have h1a := (abs_lt.mp hd1).1
        have h1b := (abs_lt.mp hd1).2
        rw [hu₀_1] at h1a h1b
        exact le_of_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
      have hpl_u : plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
        unfold plTorusDist
        rw [abs_of_nonneg hu0_nn, max_eq_left hu1_lt]
      have h_lip : |plTorusDist u - r_star| ≤ cubeNorm3 (u - u₀) := by
        rw [hpl_u, hr_eq_max]
        have ha : |(|u 0 - 2| - |u₀ 0 - 2|)| ≤ cubeNorm3 (u - u₀) := by
          calc |(|u 0 - 2| - |u₀ 0 - 2|)| ≤ |(u 0 - 2) - (u₀ 0 - 2)| := abs_abs_sub_abs_le_abs_sub _ _
            _ = |u 0 - u₀ 0| := by ring_nf
            _ ≤ cubeNorm3 (u - u₀) := h0
        have hb : |(|u 2| - |u₀ 2|)| ≤ cubeNorm3 (u - u₀) :=
          le_trans (abs_abs_sub_abs_le_abs_sub _ _) h2
        rw [abs_le]
        obtain ⟨ha1, ha2⟩ := abs_le.mp ha
        obtain ⟨hb1, hb2⟩ := abs_le.mp hb
        constructor
        · have : max (|u₀ 0 - 2|) (|u₀ 2|) ≤ max (|u 0 - 2|) (|u 2|) + cubeNorm3 (u - u₀) := by
            apply max_le
            · linarith [le_max_left (|u 0 - 2|) (|u 2|)]
            · linarith [le_max_right (|u 0 - 2|) (|u 2|)]
          linarith
        · have : max (|u 0 - 2|) (|u 2|) ≤ max (|u₀ 0 - 2|) (|u₀ 2|) + cubeNorm3 (u - u₀) := by
            apply max_le
            · linarith [le_max_left (|u₀ 0 - 2|) (|u₀ 2|)]
            · linarith [le_max_right (|u₀ 0 - 2|) (|u₀ 2|)]
          linarith
      exact ⟨hu0_nn, hpl_u, h_lip⟩
    have hAct : ∀ z : ℝ, |z| = r_star →
        ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ, |t| < r_star → |z + t| = r_star + ε * t := by
      intro z hz
      by_cases hnn : 0 ≤ z
      · refine ⟨1, Or.inl rfl, fun t ht => ?_⟩
        have hz_eq : z = r_star := by rwa [abs_of_nonneg hnn] at hz
        have ht_lo := (abs_lt.mp ht).1
        rw [hz_eq, one_mul, abs_of_pos (by linarith)]
      · refine ⟨-1, Or.inr rfl, fun t ht => ?_⟩
        have hnn' : z < 0 := lt_of_not_ge hnn
        have hz_eq : z = -r_star := by
          have := abs_of_neg hnn'; linarith
        have ht_hi := (abs_lt.mp ht).2
        rw [hz_eq, neg_one_mul, abs_of_neg (by linarith)]
        ring
    let mkDiagLin : ℝ → ℝ → ℝ → (R3 →ₗ[ℝ] R3) := fun a₀ a₁ a₂ =>
      { toFun := fun w => BraidClosure.mkR3 (a₀ * w 0) (a₁ * w 1) (a₂ * w 2)
        map_add' := fun x y => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        map_smul' := fun r x => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }
    let mkSwap02Lin : ℝ → ℝ → ℝ → (R3 →ₗ[ℝ] R3) := fun a₀ a₁ a₂ =>
      { toFun := fun w => BraidClosure.mkR3 (a₀ * w 2) (a₁ * w 1) (a₂ * w 0)
        map_add' := fun x y => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        map_smul' := fun r x => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }
    rcases lt_trichotomy (|u₀ 0 - 2|) (|u₀ 2|) with hS2_lt | hCorner_eq | hS0_gt
    · 
      have hu₀_2_eq : |u₀ 2| = r_star := by
        rw [hr_eq_max, max_eq_right (le_of_lt hS2_lt)]
      obtain ⟨ε₂, hε₂_unit, hε₂_act⟩ := hAct (u₀ 2) hu₀_2_eq
      have hε₂_sq : ε₂ * ε₂ = 1 := by rcases hε₂_unit with rfl | rfl <;> norm_num
      have hε₂_abs : |ε₂| = 1 := by rcases hε₂_unit with rfl | rfl <;> norm_num
      have hα_sq : (s_rad * ε₂) * (s_rad * ε₂) = 1 := by
        calc (s_rad * ε₂) * (s_rad * ε₂) = (s_rad * s_rad) * (ε₂ * ε₂) := by ring
          _ = 1 := by rw [hs_sq, hε₂_sq, mul_one]
      have hα_abs : |s_rad * ε₂| = 1 := by
        rw [abs_mul, hs_abs, hε₂_abs, one_mul]
      let δ_stratum : ℝ := min (1 / 16) (min (r_star / 2) ((r_star - |u₀ 0 - 2|) / 4))
      have hδ_pos : 0 < δ_stratum := by
        refine lt_min (by norm_num) (lt_min (by linarith) ?_)
        linarith
      let P_lin := mkSwap02Lin (s_rad * ε₂) sgn 1
      let P_inv := mkSwap02Lin 1 sgn (s_rad * ε₂)
      refine ⟨δ_stratum, P_lin, P_inv, (fun x => x 0), csus_cbu_phiSide,
        hδ_pos, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w; ext i; fin_cases i <;> simp [P_lin, P_inv, mkSwap02Lin, BraidClosure.mkR3]
        · calc sgn * (sgn * w 1) = (sgn * sgn) * w 1 := by ring
            _ = w 1 := by rw [hsgn_sq, one_mul]
        · calc (s_rad * ε₂) * ((s_rad * ε₂) * w 2) = ((s_rad * ε₂) * (s_rad * ε₂)) * w 2 := by ring
            _ = w 2 := by rw [hα_sq, one_mul]
      · intro x; ext i; fin_cases i <;> simp [P_lin, P_inv, mkSwap02Lin, BraidClosure.mkR3]
        · calc (s_rad * ε₂) * ((s_rad * ε₂) * x 0) = ((s_rad * ε₂) * (s_rad * ε₂)) * x 0 := by ring
            _ = x 0 := by rw [hα_sq, one_mul]
        · calc sgn * (sgn * x 1) = (sgn * sgn) * x 1 := by ring
            _ = x 1 := by rw [hsgn_sq, one_mul]
      · intro x
        have h0 : |(P_inv x) 0| = |x 2| := by simp [P_inv, mkSwap02Lin, BraidClosure.mkR3]
        have h1 : |(P_inv x) 1| = |x 1| := by
          simp [P_inv, mkSwap02Lin, BraidClosure.mkR3, abs_mul, hsgn_abs]
        have h2 : |(P_inv x) 2| = |x 0| := by
          simp [P_inv, mkSwap02Lin, BraidClosure.mkR3, abs_mul, hα_abs]
        unfold cubeNorm3
        rw [h0, h1, h2]
        ac_rfl
      · intro x
        have h1 : (u₀ + P_inv x) 1 = c + sgn * x 1 := by
          simp [P_inv, mkSwap02Lin, BraidClosure.mkR3, hu₀_1]
        rw [h1]; calc sgn * (c + sgn * x 1 - c) = (sgn * sgn) * x 1 := by ring
          _ = x 1 := by rw [hsgn_sq, one_mul]
      · intro u hu
        have hu16 : cubeNorm3 (u - u₀) < 1 / 16 := lt_of_lt_of_le hu (min_le_left _ _)
        exact ⟨(hLocalPl u hu16).1, (hLocalPl u hu16).2.2⟩
      · intro x hx
        let w := P_inv x
        have hw_norm : cubeNorm3 w < δ_stratum := by
          have h0 : |w 0| = |x 2| := by simp [w, P_inv, mkSwap02Lin, BraidClosure.mkR3]
          have h1 : |w 1| = |x 1| := by simp [w, P_inv, mkSwap02Lin, BraidClosure.mkR3, abs_mul, hsgn_abs]
          have h2 : |w 2| = |x 0| := by simp [w, P_inv, mkSwap02Lin, BraidClosure.mkR3, abs_mul, hα_abs]
          have heq : cubeNorm3 w = cubeNorm3 x := by unfold cubeNorm3; rw [h0, h1, h2]; ac_rfl
          rwa [heq]
        have hδ_16 : δ_stratum ≤ 1 / 16 := min_le_left _ _
        have hδ_r2 : δ_stratum ≤ r_star / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hδ_gap : δ_stratum ≤ (r_star - |u₀ 0 - 2|) / 4 :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have hdiff : (u₀ + w) - u₀ = w := add_sub_cancel_left u₀ w
        have hpl : plTorusDist (u₀ + w) = max (|(u₀ + w) 0 - 2|) (|(u₀ + w) 2|) := by
          apply (hLocalPl (u₀ + w) ?_).2.1
          rw [hdiff]; exact lt_of_lt_of_le hw_norm hδ_16
        have hw0_lt : |w 0| < δ_stratum := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hw_norm
        have hw2_lt : |w 2| < δ_stratum := lt_of_le_of_lt (le_max_right _ _) hw_norm
        have h_act2 : |(u₀ + w) 2| = r_star + ε₂ * w 2 := by
          have : (u₀ + w) 2 = u₀ 2 + w 2 := by simp
          rw [this]; exact hε₂_act (w 2) (by linarith)
        have h_inact0 : |(u₀ + w) 0 - 2| ≤ |u₀ 0 - 2| + |w 0| := by
          have : (u₀ + w) 0 - 2 = (u₀ 0 - 2) + w 0 := by simp; ring
          rw [this]; exact abs_add_le _ _
        have h_ew2_abs : |ε₂ * w 2| < δ_stratum := by
          rw [abs_mul, hε₂_abs, one_mul]; exact hw2_lt
        have h_dom : |(u₀ + w) 0 - 2| ≤ |(u₀ + w) 2| := by
          have := (abs_lt.mp h_ew2_abs).1
          linarith
        rw [hpl, max_eq_right h_dom, h_act2]
        have hw2_val : w 2 = (s_rad * ε₂) * x 0 := by simp [w, P_inv, mkSwap02Lin, BraidClosure.mkR3]
        rw [hw2_val]
        calc s_rad * (r_star + ε₂ * (s_rad * ε₂ * x 0) - r_star)
            = (s_rad * s_rad) * (ε₂ * ε₂) * x 0 := by ring
          _ = x 0 := by rw [hs_sq, hε₂_sq]; ring
      · intro x; rfl
      · intro t _ d; simp
    · 
      have hu₀_0_act : |u₀ 0 - 2| = r_star := by
        rw [hr_eq_max, ← hCorner_eq, max_self]
      have hu₀_2_act : |u₀ 2| = r_star := by linarith
      obtain ⟨ε₀, hε₀_unit, hε₀_act⟩ := hAct (u₀ 0 - 2) hu₀_0_act
      obtain ⟨ε₂, hε₂_unit, hε₂_act⟩ := hAct (u₀ 2) hu₀_2_act
      have hε₀_sq : ε₀ * ε₀ = 1 := by rcases hε₀_unit with rfl | rfl <;> norm_num
      have hε₂_sq : ε₂ * ε₂ = 1 := by rcases hε₂_unit with rfl | rfl <;> norm_num
      have hε₀_abs : |ε₀| = 1 := by rcases hε₀_unit with rfl | rfl <;> norm_num
      have hε₂_abs : |ε₂| = 1 := by rcases hε₂_unit with rfl | rfl <;> norm_num
      let δ_stratum : ℝ := min (1 / 16) (r_star / 2)
      have hδ_pos : 0 < δ_stratum := lt_min (by norm_num) (by linarith)
      rcases hs_rad with rfl | rfl
      · 
        let P_lin := mkDiagLin ε₀ sgn ε₂
        refine ⟨δ_stratum, P_lin, P_lin, (fun x => max (x 0) (x 2)), csus_cbu_phiIn,
          hδ_pos, Or.inr (Or.inr rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro w; ext i; fin_cases i <;> simp [P_lin, mkDiagLin, BraidClosure.mkR3]
          · calc ε₀ * (ε₀ * w 0) = (ε₀ * ε₀) * w 0 := by ring
              _ = w 0 := by rw [hε₀_sq, one_mul]
          · calc sgn * (sgn * w 1) = (sgn * sgn) * w 1 := by ring
              _ = w 1 := by rw [hsgn_sq, one_mul]
          · calc ε₂ * (ε₂ * w 2) = (ε₂ * ε₂) * w 2 := by ring
              _ = w 2 := by rw [hε₂_sq, one_mul]
        · intro x; ext i; fin_cases i <;> simp [P_lin, mkDiagLin, BraidClosure.mkR3]
          · calc ε₀ * (ε₀ * x 0) = (ε₀ * ε₀) * x 0 := by ring
              _ = x 0 := by rw [hε₀_sq, one_mul]
          · calc sgn * (sgn * x 1) = (sgn * sgn) * x 1 := by ring
              _ = x 1 := by rw [hsgn_sq, one_mul]
          · calc ε₂ * (ε₂ * x 2) = (ε₂ * ε₂) * x 2 := by ring
              _ = x 2 := by rw [hε₂_sq, one_mul]
        · intro x
          unfold cubeNorm3
          simp [P_lin, mkDiagLin, BraidClosure.mkR3, abs_mul, hε₀_abs, hsgn_abs, hε₂_abs]
        · intro x
          have h1 : (u₀ + P_lin x) 1 = c + sgn * x 1 := by
            simp [P_lin, mkDiagLin, BraidClosure.mkR3, hu₀_1]
          rw [h1]; calc sgn * (c + sgn * x 1 - c) = (sgn * sgn) * x 1 := by ring
            _ = x 1 := by rw [hsgn_sq, one_mul]
        · intro u hu
          have hu16 : cubeNorm3 (u - u₀) < 1 / 16 := lt_of_lt_of_le hu (min_le_left _ _)
          exact ⟨(hLocalPl u hu16).1, (hLocalPl u hu16).2.2⟩
        · intro x hx
          let w := P_lin x
          have hw_norm : cubeNorm3 w < δ_stratum := by
            have : cubeNorm3 w = cubeNorm3 x := by
              unfold cubeNorm3
              simp [w, P_lin, mkDiagLin, BraidClosure.mkR3, abs_mul, hε₀_abs, hsgn_abs, hε₂_abs]
            rwa [this]
          have hpl : plTorusDist (u₀ + w) = max (|(u₀ + w) 0 - 2|) (|(u₀ + w) 2|) := by
            apply (hLocalPl (u₀ + w) ?_).2.1
            rw [add_sub_cancel_left]; exact lt_of_lt_of_le hw_norm (min_le_left _ _)
          have hδ_r2 : δ_stratum ≤ r_star / 2 := min_le_right _ _
          have hw0_lt : |w 0| < r_star := by
            have := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hw_norm
            linarith
          have hw2_lt : |w 2| < r_star := by
            have := lt_of_le_of_lt (le_max_right _ _) hw_norm
            linarith
          have ha0 : |(u₀ + w) 0 - 2| = r_star + x 0 := by
            have : (u₀ + w) 0 - 2 = (u₀ 0 - 2) + w 0 := by simp; ring
            rw [this, hε₀_act (w 0) hw0_lt]
            have hw0_val : w 0 = ε₀ * x 0 := by simp [w, P_lin, mkDiagLin, BraidClosure.mkR3]
            rw [hw0_val]; calc r_star + ε₀ * (ε₀ * x 0) = r_star + (ε₀ * ε₀) * x 0 := by ring
              _ = r_star + x 0 := by rw [hε₀_sq, one_mul]
          have ha2 : |(u₀ + w) 2| = r_star + x 2 := by
            have : (u₀ + w) 2 = u₀ 2 + w 2 := by simp
            rw [this, hε₂_act (w 2) hw2_lt]
            have hw2_val : w 2 = ε₂ * x 2 := by simp [w, P_lin, mkDiagLin, BraidClosure.mkR3]
            rw [hw2_val]; calc r_star + ε₂ * (ε₂ * x 2) = r_star + (ε₂ * ε₂) * x 2 := by ring
              _ = r_star + x 2 := by rw [hε₂_sq, one_mul]
          rw [hpl, ha0, ha2, one_mul]
          apply le_antisymm
          · rw [sub_le_iff_le_add']; apply max_le
            · linarith [le_max_left (x 0) (x 2)]
            · linarith [le_max_right (x 0) (x 2)]
          · apply max_le
            · linarith [le_max_left (r_star + x 0) (r_star + x 2)]
            · linarith [le_max_right (r_star + x 0) (r_star + x 2)]
        · intro x; rfl
        · intro t ht d
          simp [mul_max_of_nonneg _ _ ht]
      · 
        let P_lin := mkDiagLin (-ε₀) sgn (-ε₂)
        refine ⟨δ_stratum, P_lin, P_lin, (fun x => min (x 0) (x 2)), csus_cbu_phiOut,
          hδ_pos, Or.inr (Or.inl rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro w; ext i; fin_cases i <;> simp [P_lin, mkDiagLin, BraidClosure.mkR3]
          · calc ε₀ * (ε₀ * w 0) = (ε₀ * ε₀) * w 0 := by ring
              _ = w 0 := by rw [hε₀_sq, one_mul]
          · calc sgn * (sgn * w 1) = (sgn * sgn) * w 1 := by ring
              _ = w 1 := by rw [hsgn_sq, one_mul]
          · calc ε₂ * (ε₂ * w 2) = (ε₂ * ε₂) * w 2 := by ring
              _ = w 2 := by rw [hε₂_sq, one_mul]
        · intro x; ext i; fin_cases i <;> simp [P_lin, mkDiagLin, BraidClosure.mkR3]
          · calc ε₀ * (ε₀ * x 0) = (ε₀ * ε₀) * x 0 := by ring
              _ = x 0 := by rw [hε₀_sq, one_mul]
          · calc sgn * (sgn * x 1) = (sgn * sgn) * x 1 := by ring
              _ = x 1 := by rw [hsgn_sq, one_mul]
          · calc ε₂ * (ε₂ * x 2) = (ε₂ * ε₂) * x 2 := by ring
              _ = x 2 := by rw [hε₂_sq, one_mul]
        · intro x
          unfold cubeNorm3
          simp [P_lin, mkDiagLin, BraidClosure.mkR3, abs_mul, hε₀_abs, hsgn_abs, hε₂_abs]
        · intro x
          have h1 : (u₀ + P_lin x) 1 = c + sgn * x 1 := by
            simp [P_lin, mkDiagLin, BraidClosure.mkR3, hu₀_1]
          rw [h1]; calc sgn * (c + sgn * x 1 - c) = (sgn * sgn) * x 1 := by ring
            _ = x 1 := by rw [hsgn_sq, one_mul]
        · intro u hu
          have hu16 : cubeNorm3 (u - u₀) < 1 / 16 := lt_of_lt_of_le hu (min_le_left _ _)
          exact ⟨(hLocalPl u hu16).1, (hLocalPl u hu16).2.2⟩
        · intro x hx
          let w := P_lin x
          have hw_norm : cubeNorm3 w < δ_stratum := by
            have : cubeNorm3 w = cubeNorm3 x := by
              unfold cubeNorm3
              simp [w, P_lin, mkDiagLin, BraidClosure.mkR3, abs_mul, hε₀_abs, hsgn_abs, hε₂_abs]
            rwa [this]
          have hpl : plTorusDist (u₀ + w) = max (|(u₀ + w) 0 - 2|) (|(u₀ + w) 2|) := by
            apply (hLocalPl (u₀ + w) ?_).2.1
            rw [add_sub_cancel_left]; exact lt_of_lt_of_le hw_norm (min_le_left _ _)
          have hδ_r2 : δ_stratum ≤ r_star / 2 := min_le_right _ _
          have hw0_lt : |w 0| < r_star := by
            have := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hw_norm
            linarith
          have hw2_lt : |w 2| < r_star := by
            have := lt_of_le_of_lt (le_max_right _ _) hw_norm
            linarith
          have ha0 : |(u₀ + w) 0 - 2| = r_star - x 0 := by
            have : (u₀ + w) 0 - 2 = (u₀ 0 - 2) + w 0 := by simp; ring
            rw [this, hε₀_act (w 0) hw0_lt]
            have hw0_val : w 0 = -ε₀ * x 0 := by simp [w, P_lin, mkDiagLin, BraidClosure.mkR3]
            rw [hw0_val]; calc r_star + ε₀ * (-ε₀ * x 0) = r_star - (ε₀ * ε₀) * x 0 := by ring
              _ = r_star - x 0 := by rw [hε₀_sq, one_mul]
          have ha2 : |(u₀ + w) 2| = r_star - x 2 := by
            have : (u₀ + w) 2 = u₀ 2 + w 2 := by simp
            rw [this, hε₂_act (w 2) hw2_lt]
            have hw2_val : w 2 = -ε₂ * x 2 := by simp [w, P_lin, mkDiagLin, BraidClosure.mkR3]
            rw [hw2_val]; calc r_star + ε₂ * (-ε₂ * x 2) = r_star - (ε₂ * ε₂) * x 2 := by ring
              _ = r_star - x 2 := by rw [hε₂_sq, one_mul]
          rw [hpl, ha0, ha2]
          apply le_antisymm
          · apply le_min
            · linarith [le_max_left (r_star - x 0) (r_star - x 2)]
            · linarith [le_max_right (r_star - x 0) (r_star - x 2)]
          · have : max (r_star - x 0) (r_star - x 2) ≤ r_star - min (x 0) (x 2) := by
              apply max_le
              · linarith [min_le_left (x 0) (x 2)]
              · linarith [min_le_right (x 0) (x 2)]
            linarith
        · intro x; dsimp only; unfold csus_cbu_phiOut; ac_rfl
        · intro t ht d
          simp [mul_min_of_nonneg _ _ ht]
    · 
      have hu₀_0_eq : |u₀ 0 - 2| = r_star := by
        rw [hr_eq_max, max_eq_left (le_of_lt hS0_gt)]
      obtain ⟨ε₀, hε₀_unit, hε₀_act⟩ := hAct (u₀ 0 - 2) hu₀_0_eq
      have hε₀_sq : ε₀ * ε₀ = 1 := by rcases hε₀_unit with rfl | rfl <;> norm_num
      have hε₀_abs : |ε₀| = 1 := by rcases hε₀_unit with rfl | rfl <;> norm_num
      have hα_sq : (s_rad * ε₀) * (s_rad * ε₀) = 1 := by
        calc (s_rad * ε₀) * (s_rad * ε₀) = (s_rad * s_rad) * (ε₀ * ε₀) := by ring
          _ = 1 := by rw [hs_sq, hε₀_sq, mul_one]
      have hα_abs : |s_rad * ε₀| = 1 := by
        rw [abs_mul, hs_abs, hε₀_abs, one_mul]
      let δ_stratum : ℝ := min (1 / 16) (min (r_star / 2) ((r_star - |u₀ 2|) / 4))
      have hδ_pos : 0 < δ_stratum := by
        refine lt_min (by norm_num) (lt_min (by linarith) ?_)
        linarith
      let P_lin := mkDiagLin (s_rad * ε₀) sgn 1
      refine ⟨δ_stratum, P_lin, P_lin, (fun x => x 0), csus_cbu_phiSide,
        hδ_pos, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w; ext i; fin_cases i <;> simp [P_lin, mkDiagLin, BraidClosure.mkR3]
        · calc (s_rad * ε₀) * ((s_rad * ε₀) * w 0) = ((s_rad * ε₀) * (s_rad * ε₀)) * w 0 := by ring
            _ = w 0 := by rw [hα_sq, one_mul]
        · calc sgn * (sgn * w 1) = (sgn * sgn) * w 1 := by ring
            _ = w 1 := by rw [hsgn_sq, one_mul]
      · intro x; ext i; fin_cases i <;> simp [P_lin, mkDiagLin, BraidClosure.mkR3]
        · calc (s_rad * ε₀) * ((s_rad * ε₀) * x 0) = ((s_rad * ε₀) * (s_rad * ε₀)) * x 0 := by ring
            _ = x 0 := by rw [hα_sq, one_mul]
        · calc sgn * (sgn * x 1) = (sgn * sgn) * x 1 := by ring
            _ = x 1 := by rw [hsgn_sq, one_mul]
      · intro x
        unfold cubeNorm3
        simp [P_lin, mkDiagLin, BraidClosure.mkR3, abs_mul, hα_abs, hsgn_abs]
      · intro x
        have h1 : (u₀ + P_lin x) 1 = c + sgn * x 1 := by
          simp [P_lin, mkDiagLin, BraidClosure.mkR3, hu₀_1]
        rw [h1]; calc sgn * (c + sgn * x 1 - c) = (sgn * sgn) * x 1 := by ring
          _ = x 1 := by rw [hsgn_sq, one_mul]
      · intro u hu
        have hu16 : cubeNorm3 (u - u₀) < 1 / 16 := lt_of_lt_of_le hu (min_le_left _ _)
        exact ⟨(hLocalPl u hu16).1, (hLocalPl u hu16).2.2⟩
      · intro x hx
        let w := P_lin x
        have hw_norm : cubeNorm3 w < δ_stratum := by
          have : cubeNorm3 w = cubeNorm3 x := by
            unfold cubeNorm3
            simp [w, P_lin, mkDiagLin, BraidClosure.mkR3, abs_mul, hα_abs, hsgn_abs]
          rwa [this]
        have hδ_16 : δ_stratum ≤ 1 / 16 := min_le_left _ _
        have hδ_r2 : δ_stratum ≤ r_star / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hδ_gap : δ_stratum ≤ (r_star - |u₀ 2|) / 4 :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have hpl : plTorusDist (u₀ + w) = max (|(u₀ + w) 0 - 2|) (|(u₀ + w) 2|) := by
          apply (hLocalPl (u₀ + w) ?_).2.1
          rw [add_sub_cancel_left]; exact lt_of_lt_of_le hw_norm hδ_16
        have hw0_lt : |w 0| < δ_stratum := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hw_norm
        have hw2_lt : |w 2| < δ_stratum := lt_of_le_of_lt (le_max_right _ _) hw_norm
        have h_act0 : |(u₀ + w) 0 - 2| = r_star + ε₀ * w 0 := by
          have : (u₀ + w) 0 - 2 = (u₀ 0 - 2) + w 0 := by simp; ring
          rw [this]; exact hε₀_act (w 0) (by linarith)
        have h_inact2 : |(u₀ + w) 2| ≤ |u₀ 2| + |w 2| := by
          have : (u₀ + w) 2 = u₀ 2 + w 2 := by simp
          rw [this]; exact abs_add_le _ _
        have h_ew0_abs : |ε₀ * w 0| < δ_stratum := by
          rw [abs_mul, hε₀_abs, one_mul]; exact hw0_lt
        have h_dom : |(u₀ + w) 2| ≤ |(u₀ + w) 0 - 2| := by
          have := (abs_lt.mp h_ew0_abs).1
          linarith
        rw [hpl, max_eq_left h_dom, h_act0]
        have hw0_val : w 0 = (s_rad * ε₀) * x 0 := by simp [w, P_lin, mkDiagLin, BraidClosure.mkR3]
        rw [hw0_val]
        calc s_rad * (r_star + ε₀ * (s_rad * ε₀ * x 0) - r_star)
            = (s_rad * s_rad) * (ε₀ * ε₀) * x 0 := by ring
          _ = x 0 := by rw [hs_sq, hε₀_sq]; ring
      · intro x; rfl
      · intro t _ d; simp
  
  have hS1 :
      (∀ (X U : Set R3) (F : R3 → R3),
        IsCompact X →
        IsPiecewiseAffineMapOn X F →
        Set.InjOn F X →
        IsOpen U →
        U ⊆ interior X →
        IsOpen (F '' U)) →
      ∀ (r_sh_lo r_sh_hi δ_bound : ℝ) (β Φ_col : R3 → R3) (cells_β : List PolyCell3)
        (u₀ : R3) (K₀ : CombMan3) (v₀ : Fin K₀.n),
        0 ≤ r_sh_lo →
        0 < δ_bound →
        r_sh_lo < plTorusDist u₀ →
        plTorusDist u₀ < r_sh_hi →
        ContinuousOn β (plTorusShell r_sh_lo r_sh_hi) →
        Set.InjOn β (plTorusShell r_sh_lo r_sh_hi) →
        IsPolyCellPartition (plTorusShell r_sh_lo r_sh_hi) cells_β →
        (∀ H ∈ cells_β, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn β B (polyCellSet H)) →
        (∀ u ∈ plTorusShell r_sh_lo r_sh_hi, Φ_col (β u) = u) →
        β u₀ = K₀.pos v₀ →
        (∃ t₀ ∈ K₀.tets, v₀ ∈ tetFinset t₀) →
        Set.InjOn K₀.geomMap K₀.carrier →
        ∃ δ_mod : ℝ,
          0 < δ_mod ∧
          δ_mod ≤ δ_bound ∧
          (let B_mod := {u : R3 | cubeNorm3 (u - u₀) < δ_mod}
           let V_mod := β '' B_mod
           let p₀ := K₀.pos v₀
           B_mod ⊆ plTorusShell r_sh_lo r_sh_hi ∧
           IsOpen V_mod ∧
           p₀ ∈ V_mod ∧
           (∀ z ∈ V_mod, Φ_col z ∈ B_mod ∧ β (Φ_col z) = z) ∧
           (∀ z₁ ∈ V_mod, ∀ z₂ ∈ V_mod, ∀ t : ℝ, 0 < t →
             (z₂ - p₀ = t • (z₁ - p₀) ↔ Φ_col z₂ - u₀ = t • (Φ_col z₁ - u₀))) ∧
           (∀ z ∈ V_mod, ∀ t ∈ K₀.tets, ∀ w ∈ simplexCarrier K₀.n (tetFinset t),
             K₀.geomMap w = z → v₀ ∈ tetFinset t)) := by
    intro hIoD r_sh_lo r_sh_hi δ_bound β Φ_col cells_β u₀ K₀ v₀
      hr_lo_nn hδ_bound_pos hu₀_gt_lo hu₀_lt_hi hCont_β hInj_β hPart_β hAff_β
      hInv_β hβ_u₀ hex_t₀ hK0_inj
    let X := plTorusShell r_sh_lo r_sh_hi
    let p₀ := K₀.pos v₀
    have hNorm_le : ∀ z : R3, ‖z‖ ≤ 2 * cubeNorm3 z := by
      intro z
      have hc_nn : 0 ≤ cubeNorm3 z := le_trans (abs_nonneg (z 2)) (le_max_right _ _)
      have h0 : |z 0| ≤ cubeNorm3 z := le_trans (le_max_left _ _) (le_max_left _ _)
      have h1 : |z 1| ≤ cubeNorm3 z := le_trans (le_max_right _ _) (le_max_left _ _)
      have h2 : |z 2| ≤ cubeNorm3 z := le_max_right _ _
      have h0_sq : (z 0) ^ 2 ≤ (cubeNorm3 z) ^ 2 := by
        obtain ⟨a, b⟩ := abs_le.mp h0; nlinarith
      have h1_sq : (z 1) ^ 2 ≤ (cubeNorm3 z) ^ 2 := by
        obtain ⟨a, b⟩ := abs_le.mp h1; nlinarith
      have h2_sq : (z 2) ^ 2 ≤ (cubeNorm3 z) ^ 2 := by
        obtain ⟨a, b⟩ := abs_le.mp h2; nlinarith
      have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
      have hnorm_nn : 0 ≤ ‖z‖ := norm_nonneg z
      nlinarith
    have hMaxLip : ∀ a₁ b₁ a₂ b₂ c : ℝ, |a₁ - a₂| ≤ c → |b₁ - b₂| ≤ c →
        |max a₁ b₁ - max a₂ b₂| ≤ c := by
      intro a₁ b₁ a₂ b₂ c ha hb
      obtain ⟨ha1, ha2⟩ := abs_le.mp ha
      obtain ⟨hb1, hb2⟩ := abs_le.mp hb
      rw [abs_le]
      constructor
      · have : max a₂ b₂ ≤ max a₁ b₁ + c :=
          max_le (by linarith [le_max_left a₁ b₁]) (by linarith [le_max_right a₁ b₁])
        linarith
      · have : max a₁ b₁ ≤ max a₂ b₂ + c :=
          max_le (by linarith [le_max_left a₂ b₂]) (by linarith [le_max_right a₂ b₂])
        linarith
    have hPlLip : ∀ u v : R3, |plTorusDist u - plTorusDist v| ≤ cubeNorm3 (u - v) := by
      intro u v
      have h0 : |(|u 0| - |v 0|)| ≤ cubeNorm3 (u - v) := by
        calc |(|u 0| - |v 0|)| ≤ |u 0 - v 0| := abs_abs_sub_abs_le_abs_sub _ _
          _ = |(u - v) 0| := by simp
          _ ≤ cubeNorm3 (u - v) := le_trans (le_max_left _ _) (le_max_left _ _)
      have h1 : |(|u 1| - |v 1|)| ≤ cubeNorm3 (u - v) := by
        calc |(|u 1| - |v 1|)| ≤ |u 1 - v 1| := abs_abs_sub_abs_le_abs_sub _ _
          _ = |(u - v) 1| := by simp
          _ ≤ cubeNorm3 (u - v) := le_trans (le_max_right _ _) (le_max_left _ _)
      have h2 : |(|u 2| - |v 2|)| ≤ cubeNorm3 (u - v) := by
        calc |(|u 2| - |v 2|)| ≤ |u 2 - v 2| := abs_abs_sub_abs_le_abs_sub _ _
          _ = |(u - v) 2| := by simp
          _ ≤ cubeNorm3 (u - v) := le_max_right _ _
      have hm : |max (|u 0|) (|u 1|) - max (|v 0|) (|v 1|)| ≤ cubeNorm3 (u - v) :=
        hMaxLip _ _ _ _ _ h0 h1
      have hm2 : |(|max (|u 0|) (|u 1|) - 2| - |max (|v 0|) (|v 1|) - 2|)| ≤ cubeNorm3 (u - v) := by
        calc |(|max (|u 0|) (|u 1|) - 2| - |max (|v 0|) (|v 1|) - 2|)|
            ≤ |(max (|u 0|) (|u 1|) - 2) - (max (|v 0|) (|v 1|) - 2)| :=
              abs_abs_sub_abs_le_abs_sub _ _
          _ = |max (|u 0|) (|u 1|) - max (|v 0|) (|v 1|)| := by ring_nf
          _ ≤ cubeNorm3 (u - v) := hm
      exact hMaxLip _ _ _ _ _ hm2 h2
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_cube : Continuous cubeNorm3 := by
      unfold cubeNorm3
      exact (((hCont_coord 0).abs.max (hCont_coord 1).abs)).max (hCont_coord 2).abs
    have hCont_pl : Continuous plTorusDist := by
      unfold plTorusDist
      exact ((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
        (hCont_coord 2).abs
    have hComp_X : IsCompact X := by
      have hClosed_X : IsClosed X :=
        IsClosed.inter (isClosed_le continuous_const hCont_pl) (isClosed_le hCont_pl continuous_const)
      refine IsCompact.of_isClosed_subset
        (isCompact_closedBall (0 : R3) (2 * (2 + r_sh_hi))) hClosed_X ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hpl_hi : plTorusDist x ≤ r_sh_hi := hx.2
      have hm_le : |max (|x 0|) (|x 1|) - 2| ≤ r_sh_hi := le_trans (le_max_left _ _) hpl_hi
      have hx2_le : |x 2| ≤ r_sh_hi := le_trans (le_max_right _ _) hpl_hi
      have hm_hi : max (|x 0|) (|x 1|) ≤ 2 + r_sh_hi := by
        have := (abs_le.mp hm_le).2; linarith
      have hc_le : cubeNorm3 x ≤ 2 + r_sh_hi :=
        max_le hm_hi (by linarith)
      linarith [hNorm_le x]
    have hClosed_cell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      induction H with
      | nil =>
        have : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [this]; exact isClosed_univ
      | cons p tl ih =>
        have : polyCellSet (p :: tl) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet tl := by
          ext x; simp [polyCellSet]
        rw [this]
        exact IsClosed.inter
          (isClosed_le (Continuous.inner continuous_const continuous_id) continuous_const) ih
    let U_noninc : Set R3 := {u : R3 | ∃ H ∈ cells_β, u₀ ∉ polyCellSet H ∧ u ∈ polyCellSet H}
    have hClosed_noninc : IsClosed U_noninc := by
      suffices ∀ L : List PolyCell3,
          IsClosed {u : R3 | ∃ H ∈ L, u₀ ∉ polyCellSet H ∧ u ∈ polyCellSet H} from this cells_β
      intro L
      induction L with
      | nil =>
        have : {u : R3 | ∃ H ∈ ([] : List PolyCell3), u₀ ∉ polyCellSet H ∧ u ∈ polyCellSet H} = ∅ := by
          ext u; simp
        rw [this]; exact isClosed_empty
      | cons H tl ih =>
        by_cases hmem : u₀ ∈ polyCellSet H
        · have : {u : R3 | ∃ H' ∈ H :: tl, u₀ ∉ polyCellSet H' ∧ u ∈ polyCellSet H'} =
              {u : R3 | ∃ H' ∈ tl, u₀ ∉ polyCellSet H' ∧ u ∈ polyCellSet H'} := by
            ext u; simp only [Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp]
            constructor
            · rintro (⟨hne, _⟩ | htl)
              · exact False.elim (hne hmem)
              · exact htl
            · exact Or.inr
          rw [this]; exact ih
        · have : {u : R3 | ∃ H' ∈ H :: tl, u₀ ∉ polyCellSet H' ∧ u ∈ polyCellSet H'} =
              polyCellSet H ∪ {u : R3 | ∃ H' ∈ tl, u₀ ∉ polyCellSet H' ∧ u ∈ polyCellSet H'} := by
            ext u; simp only [Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp, Set.mem_union]
            constructor
            · rintro (⟨_, hu⟩ | htl)
              · exact Or.inl hu
              · exact Or.inr htl
            · rintro (hu | htl)
              · exact Or.inl ⟨hmem, hu⟩
              · exact Or.inr htl
          rw [this]; exact IsClosed.union (hClosed_cell H) ih
    have hu₀_not_noninc : u₀ ∉ U_noninc := by
      rintro ⟨H, _, hnot, hmem⟩; exact hnot hmem
    obtain ⟨ε_cells, hε_cells_pos, hε_cells_ball⟩ :=
      Metric.isOpen_iff.mp hClosed_noninc.isOpen_compl u₀ hu₀_not_noninc
    obtain ⟨t₀_wit, ht₀_wit, hv₀_wit⟩ := hex_t₀
    let e_v₀ : Fin K₀.n → ℝ := fun i => if i = v₀ then 1 else 0
    have he_v₀_simp : e_v₀ ∈ simplexCarrier K₀.n (tetFinset t₀_wit) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i; simp only [e_v₀]; split_ifs <;> norm_num
      · simp [e_v₀]
      · intro i hi
        have hne : i ≠ v₀ := fun h => hi (h ▸ hv₀_wit)
        simp [e_v₀, hne]
    have he_v₀_carr : e_v₀ ∈ K₀.carrier := ⟨t₀_wit, ht₀_wit, he_v₀_simp⟩
    have he_v₀_geom : K₀.geomMap e_v₀ = p₀ := by
      simp [CombMan3.geomMap, e_v₀, p₀]
    have hCont_geom : Continuous K₀.geomMap := by
      unfold CombMan3.geomMap
      exact continuous_finsetSum Finset.univ fun i _ =>
        Continuous.smul (continuous_apply i) continuous_const
    have hClosed_tetImg : ∀ t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
        IsClosed (K₀.geomMap '' simplexCarrier K₀.n (tetFinset t)) := by
      intro t
      have hClosed_sc : IsClosed (simplexCarrier K₀.n (tetFinset t)) := by
        have heq : simplexCarrier K₀.n (tetFinset t) =
            ({w : Fin K₀.n → ℝ | ∀ i : Fin K₀.n, 0 ≤ w i} ∩
             {w : Fin K₀.n → ℝ | ∑ i : Fin K₀.n, w i = 1}) ∩
            {w : Fin K₀.n → ℝ | ∀ i : Fin K₀.n, i ∉ tetFinset t → w i = 0} := by
          ext w; simp [simplexCarrier, and_assoc]
        rw [heq]
        have hc1 : IsClosed {w : Fin K₀.n → ℝ | ∀ i : Fin K₀.n, 0 ≤ w i} := by
          have : {w : Fin K₀.n → ℝ | ∀ i : Fin K₀.n, 0 ≤ w i} =
              ⋂ i : Fin K₀.n, {w : Fin K₀.n → ℝ | 0 ≤ w i} := by ext w; simp
          rw [this]; exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
        have hc2 : IsClosed {w : Fin K₀.n → ℝ | ∑ i : Fin K₀.n, w i = 1} :=
          isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
        have hc3 : IsClosed {w : Fin K₀.n → ℝ | ∀ i : Fin K₀.n, i ∉ tetFinset t → w i = 0} := by
          have : {w : Fin K₀.n → ℝ | ∀ i : Fin K₀.n, i ∉ tetFinset t → w i = 0} =
              ⋂ i : Fin K₀.n, ⋂ (_ : i ∉ tetFinset t), {w : Fin K₀.n → ℝ | w i = 0} := by
            ext w; simp
          rw [this]
          exact isClosed_iInter fun i => isClosed_iInter fun _ =>
            isClosed_eq (continuous_apply i) continuous_const
        exact (hc1.inter hc2).inter hc3
      have hComp_sc : IsCompact (simplexCarrier K₀.n (tetFinset t)) := by
        refine IsCompact.of_isClosed_subset
          (isCompact_univ_pi fun _ : Fin K₀.n => isCompact_Icc (a := (0 : ℝ)) (b := 1))
          hClosed_sc ?_
        intro w hw i _
        refine ⟨hw.1 i, ?_⟩
        calc w i ≤ ∑ j : Fin K₀.n, w j :=
            Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
          _ = 1 := hw.2.1
      exact (hComp_sc.image hCont_geom).isClosed
    let U_nonstar : Set R3 :=
      {z : R3 | ∃ t ∈ K₀.tets, v₀ ∉ tetFinset t ∧
        z ∈ K₀.geomMap '' simplexCarrier K₀.n (tetFinset t)}
    have hClosed_nonstar : IsClosed U_nonstar := by
      suffices ∀ L : List (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
          IsClosed {z : R3 | ∃ t ∈ L, v₀ ∉ tetFinset t ∧
            z ∈ K₀.geomMap '' simplexCarrier K₀.n (tetFinset t)} from this K₀.tets
      intro L
      induction L with
      | nil =>
        have : {z : R3 | ∃ t ∈ ([] : List _), v₀ ∉ tetFinset t ∧
            z ∈ K₀.geomMap '' simplexCarrier K₀.n (tetFinset t)} = ∅ := by ext z; simp
        rw [this]; exact isClosed_empty
      | cons t tl ih =>
        by_cases hv : v₀ ∈ tetFinset t
        · have : {z : R3 | ∃ t' ∈ t :: tl, v₀ ∉ tetFinset t' ∧
              z ∈ K₀.geomMap '' simplexCarrier K₀.n (tetFinset t')} =
            {z : R3 | ∃ t' ∈ tl, v₀ ∉ tetFinset t' ∧
              z ∈ K₀.geomMap '' simplexCarrier K₀.n (tetFinset t')} := by
            ext z; simp only [Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp]
            constructor
            · rintro (⟨hnot, _⟩ | htl)
              · exact False.elim (hnot hv)
              · exact htl
            · exact Or.inr
          rw [this]; exact ih
        · have : {z : R3 | ∃ t' ∈ t :: tl, v₀ ∉ tetFinset t' ∧
              z ∈ K₀.geomMap '' simplexCarrier K₀.n (tetFinset t')} =
            (K₀.geomMap '' simplexCarrier K₀.n (tetFinset t)) ∪
            {z : R3 | ∃ t' ∈ tl, v₀ ∉ tetFinset t' ∧
              z ∈ K₀.geomMap '' simplexCarrier K₀.n (tetFinset t')} := by
            ext z; simp only [Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp, Set.mem_union]
            constructor
            · rintro (⟨_, hz⟩ | htl)
              · exact Or.inl hz
              · exact Or.inr htl
            · rintro (hz | htl)
              · exact Or.inl ⟨hv, hz⟩
              · exact Or.inr htl
          rw [this]; exact IsClosed.union (hClosed_tetImg t) ih
    have hp₀_not_nonstar : p₀ ∉ U_nonstar := by
      rintro ⟨t, ht_mem, hv_not, w, hw_sc, hw_geom⟩
      have hw_carr : w ∈ K₀.carrier := ⟨t, ht_mem, hw_sc⟩
      have hw_eq : w = e_v₀ := hK0_inj hw_carr he_v₀_carr (hw_geom.trans he_v₀_geom.symm)
      have h0 : w v₀ = 0 := hw_sc.2.2 v₀ hv_not
      have h1 : w v₀ = 1 := by rw [hw_eq]; simp [e_v₀]
      linarith
    obtain ⟨r_star_tet, hr_tet_pos, hr_tet_ball⟩ :=
      Metric.isOpen_iff.mp hClosed_nonstar.isOpen_compl p₀ hp₀_not_nonstar
    have hu₀_mem_X : u₀ ∈ X := ⟨le_of_lt hu₀_gt_lo, le_of_lt hu₀_lt_hi⟩
    obtain ⟨ε_star, hε_star_pos, hε_star_cont⟩ :=
      Metric.continuousOn_iff.mp hCont_β u₀ hu₀_mem_X r_star_tet hr_tet_pos
    let δ_sh : ℝ := min (plTorusDist u₀ - r_sh_lo) (r_sh_hi - plTorusDist u₀)
    have hδ_sh_pos : 0 < δ_sh := lt_min (by linarith) (by linarith)
    let δ_mod : ℝ := min δ_bound ((1 / 3 : ℝ) * min δ_sh (min ε_cells ε_star))
    have hδ_mod_pos : 0 < δ_mod := by
      refine lt_min hδ_bound_pos ?_
      have : 0 < min δ_sh (min ε_cells ε_star) :=
        lt_min hδ_sh_pos (lt_min hε_cells_pos hε_star_pos)
      linarith
    have hδ_mod_le : δ_mod ≤ δ_bound := min_le_left _ _
    have hδ_3 : 3 * δ_mod ≤ min δ_sh (min ε_cells ε_star) := by
      have : δ_mod ≤ (1 / 3 : ℝ) * min δ_sh (min ε_cells ε_star) := min_le_right _ _
      linarith
    have hδ_lt_sh : δ_mod < δ_sh := by
      have : 3 * δ_mod ≤ δ_sh := le_trans hδ_3 (min_le_left _ _)
      linarith
    have h2δ_lt_cells : 2 * δ_mod < ε_cells := by
      have : 3 * δ_mod ≤ ε_cells :=
        le_trans hδ_3 (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith
    have h2δ_lt_star : 2 * δ_mod < ε_star := by
      have : 3 * δ_mod ≤ ε_star :=
        le_trans hδ_3 (le_trans (min_le_right _ _) (min_le_right _ _))
      linarith
    let B_mod : Set R3 := {u : R3 | cubeNorm3 (u - u₀) < δ_mod}
    let V_mod : Set R3 := β '' B_mod
    have hOpen_Bmod : IsOpen B_mod :=
      isOpen_lt (hCont_cube.comp (continuous_id.sub continuous_const)) continuous_const
    have hu₀_Bmod : u₀ ∈ B_mod := by
      show cubeNorm3 (u₀ - u₀) < δ_mod
      have : cubeNorm3 (0 : R3) = 0 := by unfold cubeNorm3; simp
      rw [sub_self, this]; exact hδ_mod_pos
    have hp₀_Vmod : p₀ ∈ V_mod := ⟨u₀, hu₀_Bmod, hβ_u₀⟩
    let U_sh : Set R3 := {x : R3 | r_sh_lo < plTorusDist x ∧ plTorusDist x < r_sh_hi}
    have hOpen_Ush : IsOpen U_sh :=
      IsOpen.inter (isOpen_lt continuous_const hCont_pl) (isOpen_lt hCont_pl continuous_const)
    have hUsh_sub_X : U_sh ⊆ X := fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hBmod_sub_Ush : B_mod ⊆ U_sh := by
      intro u hu
      have hlip : |plTorusDist u - plTorusDist u₀| < δ_sh :=
        lt_of_le_of_lt (hPlLip u u₀) (lt_trans hu hδ_lt_sh)
      obtain ⟨h1, h2⟩ := abs_lt.mp hlip
      have hsh1 : δ_sh ≤ plTorusDist u₀ - r_sh_lo := min_le_left _ _
      have hsh2 : δ_sh ≤ r_sh_hi - plTorusDist u₀ := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    have hBmod_sub_X : B_mod ⊆ X := fun u hu => hUsh_sub_X (hBmod_sub_Ush hu)
    have hBmod_sub_int : B_mod ⊆ interior X :=
      fun u hu => interior_maximal hUsh_sub_X hOpen_Ush (hBmod_sub_Ush hu)
    have hOpen_Vmod : IsOpen V_mod :=
      hIoD X B_mod β hComp_X ⟨hCont_β, cells_β, hPart_β, hAff_β⟩ hInj_β hOpen_Bmod hBmod_sub_int
    have hVmod_inv : ∀ z ∈ V_mod, Φ_col z ∈ B_mod ∧ β (Φ_col z) = z := by
      rintro z ⟨u, hu_B, rfl⟩
      have hφ : Φ_col (β u) = u := hInv_β u (hBmod_sub_X hu_B)
      exact ⟨hφ.symm ▸ hu_B, congrArg β hφ⟩
    have hSeg_β : ∀ u ∈ B_mod, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        u₀ + s • (u - u₀) ∈ B_mod ∧
        β (u₀ + s • (u - u₀)) = p₀ + s • (β u - p₀) := by
      intro u hu_B s ⟨hs0, hs1⟩
      let u_s : R3 := AffineMap.lineMap u₀ u s
      have hu_s_eq : u_s = u₀ + s • (u - u₀) := by
        dsimp only [u_s]
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
      have hu_s_B : u₀ + s • (u - u₀) ∈ B_mod := by
        show cubeNorm3 ((u₀ + s • (u - u₀)) - u₀) < δ_mod
        rw [add_sub_cancel_left]
        have hscale : cubeNorm3 (s • (u - u₀)) = s * cubeNorm3 (u - u₀) := by
          unfold cubeNorm3
          simp [abs_mul, abs_of_nonneg hs0, mul_max_of_nonneg _ _ hs0]
        rw [hscale]
        have hc_nn : 0 ≤ cubeNorm3 (u - u₀) :=
          le_trans (abs_nonneg ((u - u₀) 2)) (le_max_right _ _)
        have hle : s * cubeNorm3 (u - u₀) ≤ 1 * cubeNorm3 (u - u₀) :=
          mul_le_mul_of_nonneg_right hs1 hc_nn
        linarith [show cubeNorm3 (u - u₀) < δ_mod from hu_B]
      have hu_X : u ∈ plTorusShell r_sh_lo r_sh_hi := hBmod_sub_X hu_B
      rw [hPart_β.2.2] at hu_X
      obtain ⟨H, hH_mem, hu_H⟩ := hu_X
      have hu_dist : dist u u₀ < ε_cells := by
        rw [dist_eq_norm]
        calc ‖u - u₀‖ ≤ 2 * cubeNorm3 (u - u₀) := hNorm_le (u - u₀)
          _ < 2 * δ_mod := by linarith [show cubeNorm3 (u - u₀) < δ_mod from hu_B]
          _ < ε_cells := h2δ_lt_cells
      have hu_not_noninc : u ∉ U_noninc := hε_cells_ball hu_dist
      have hu₀_H : u₀ ∈ polyCellSet H := by
        by_contra hnot
        exact hu_not_noninc ⟨H, hH_mem, hnot, hu_H⟩
      have hu_s_H : u_s ∈ polyCellSet H := by
        intro p hp
        have hp0 : inner ℝ p.1 u₀ ≤ p.2 := hu₀_H p hp
        have hpu : inner ℝ p.1 u ≤ p.2 := hu_H p hp
        have hlin : u_s = (1 - s) • u₀ + s • u := by
          rw [hu_s_eq]; ext i; simp; ring
        rw [hlin, inner_add_right, inner_smul_right, inner_smul_right]
        nlinarith
      obtain ⟨B, hB_eq⟩ := hAff_β H hH_mem
      have hβ_us : β u_s = p₀ + s • (β u - p₀) := by
        calc β u_s = B u_s := hB_eq hu_s_H
          _ = B (AffineMap.lineMap u₀ u s) := rfl
          _ = AffineMap.lineMap (B u₀) (B u) s := AffineMap.apply_lineMap B u₀ u s
          _ = AffineMap.lineMap (β u₀) (β u) s := by rw [← hB_eq hu₀_H, ← hB_eq hu_H]
          _ = p₀ + s • (β u - p₀) := by
            rw [hβ_u₀, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
      rw [← hu_s_eq] at hu_s_B ⊢
      exact ⟨hu_s_B, hβ_us⟩
    have hHomog_le1 : ∀ z_a ∈ V_mod, ∀ z_b ∈ V_mod, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (z_b - p₀ = s • (z_a - p₀) ↔ Φ_col z_b - u₀ = s • (Φ_col z_a - u₀)) := by
      intro z_a hza z_b hzb s hs
      obtain ⟨hua_B, hβ_ua⟩ := hVmod_inv z_a hza
      obtain ⟨hub_B, hβ_ub⟩ := hVmod_inv z_b hzb
      obtain ⟨hus_B, hβ_us⟩ := hSeg_β (Φ_col z_a) hua_B s hs
      rw [hβ_ua] at hβ_us
      constructor
      · intro hzb_eq
        have hzb_val : z_b = β (u₀ + s • (Φ_col z_a - u₀)) := by
          rw [hβ_us]; ext i; have := congrArg (fun v : R3 => v i) hzb_eq; simp at this ⊢; linarith
        have hφ_eq : Φ_col z_b = u₀ + s • (Φ_col z_a - u₀) := by
          rw [hzb_val, hInv_β _ (hBmod_sub_X hus_B)]
        rw [hφ_eq, add_sub_cancel_left]
      · intro hub_eq
        have hub_val : Φ_col z_b = u₀ + s • (Φ_col z_a - u₀) := by
          ext i; have := congrArg (fun v : R3 => v i) hub_eq; simp at this ⊢; linarith
        have hzb_val : z_b = p₀ + s • (z_a - p₀) := by
          calc z_b = β (Φ_col z_b) := (hβ_ub).symm
            _ = β (u₀ + s • (Φ_col z_a - u₀)) := by rw [hub_val]
            _ = p₀ + s • (z_a - p₀) := hβ_us
        rw [hzb_val, add_sub_cancel_left]
    refine ⟨δ_mod, hδ_mod_pos, hδ_mod_le, hBmod_sub_X, hOpen_Vmod, hp₀_Vmod, hVmod_inv, ?_, ?_⟩
    · intro z₁ hz₁ z₂ hz₂ t ht
      by_cases htle : t ≤ 1
      · exact hHomog_le1 z₁ hz₁ z₂ hz₂ t ⟨le_of_lt ht, htle⟩
      · have htle' : 1 < t := lt_of_not_ge htle
        have ht_ne : t ≠ 0 := ne_of_gt ht
        have hs_pos : 0 ≤ t⁻¹ := le_of_lt (inv_pos.mpr ht)
        have hs_le1 : t⁻¹ ≤ 1 := by
          rw [← one_div]; exact (div_le_one ht).mpr (le_of_lt htle')
        have h_symm_z : z₂ - p₀ = t • (z₁ - p₀) ↔ z₁ - p₀ = t⁻¹ • (z₂ - p₀) := by
          constructor
          · intro h; rw [h, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
          · intro h; rw [h, smul_smul, mul_inv_cancel₀ ht_ne, one_smul]
        have h_symm_u : Φ_col z₂ - u₀ = t • (Φ_col z₁ - u₀) ↔
            Φ_col z₁ - u₀ = t⁻¹ • (Φ_col z₂ - u₀) := by
          constructor
          · intro h; rw [h, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
          · intro h; rw [h, smul_smul, mul_inv_cancel₀ ht_ne, one_smul]
        rw [h_symm_z, h_symm_u]
        exact hHomog_le1 z₂ hz₂ z₁ hz₁ t⁻¹ ⟨hs_pos, hs_le1⟩
    · rintro z ⟨u, hu_B, rfl⟩ t ht_mem w hw_sc hw_geom
      have hu_dist : dist u u₀ < ε_star := by
        rw [dist_eq_norm]
        calc ‖u - u₀‖ ≤ 2 * cubeNorm3 (u - u₀) := hNorm_le (u - u₀)
          _ < 2 * δ_mod := by linarith [show cubeNorm3 (u - u₀) < δ_mod from hu_B]
          _ < ε_star := h2δ_lt_star
      have hβ_dist : dist (β u) p₀ < r_star_tet := by
        change dist (β u) (K₀.pos v₀) < r_star_tet
        rw [← hβ_u₀]; exact hε_star_cont u (hBmod_sub_X hu_B) hu_dist
      have hnot_ns : β u ∉ U_nonstar := hr_tet_ball hβ_dist
      by_contra hv_not
      exact hnot_ns ⟨t, ht_mem, hv_not, w, hw_sc, hw_geom⟩
  
  have hS3 :
      (∀ (S : List AnnTri3) (f : R3 → R3),
        IsOrientedTriSurf2 S →
        Set.InjOn f (annSurfCarrier S) →
        (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
        (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
         IsOrientedTriSurf2 S' ∧
         annSurfCarrier S' = f '' annSurfCarrier S ∧
         annBdryCarrier S' = f '' annBdryCarrier S ∧
         annNegTwoChi S' = annNegTwoChi S)) →
      ∀ (V_out O_sub V_mod : Set R3) (Φ_col : R3 → R3)
        (c r₁ r₂ R_box r_star s_rad sgn δ_mod : ℝ) (u₀ : R3)
        (K L_raw : List AnnTri3) (planes : List (R3 × ℝ))
        (chambers : Finset (ArrSign planes.length))
        (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ)
        (v₀ : Fin (arrBuildCombMan3 planes R_box chambers).n)
        (P_lin P_inv : R3 →ₗ[ℝ] R3) (ψ_rad φ : R3 → ℝ),
        (let K₀ := arrBuildCombMan3 planes R_box chambers
         let p₀ := K₀.pos v₀
         let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
         let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
         let B_mod := {u : R3 | cubeNorm3 (u - u₀) < δ_mod}
         0 < R_box →
         W_core ⊆ openCube3 R_box →
         p₀ ∈ W_core →
         0 < δ_mod →
         Φ_col p₀ = u₀ →
         u₀ 1 = c →
         IsOpen V_mod →
         p₀ ∈ V_mod →
         (∀ z ∈ V_mod, Φ_col z ∈ B_mod) →
         Set.InjOn Φ_col V_mod →
         (∀ u ∈ B_mod, ∃ z ∈ V_mod, Φ_col z = u) →
         (∀ z₁ ∈ V_mod, ∀ z₂ ∈ V_mod, ∀ t : ℝ, 0 < t →
           (z₂ - p₀ = t • (z₁ - p₀) ↔ Φ_col z₂ - u₀ = t • (Φ_col z₁ - u₀))) →
         (∀ z ∈ V_mod,
           (z ∈ W_core ↔ 0 ≤ s_rad * (plTorusDist (Φ_col z) - r_star)) ∧
           (z ∈ W_core \ interior W_core ↔ plTorusDist (Φ_col z) - r_star = 0) ∧
           (z ∈ F_core → (Φ_col z) 1 = c) ∧
           (∀ t ∈ K₀.tets, ∀ w ∈ simplexCarrier K₀.n (tetFinset t),
             K₀.geomMap w = z → v₀ ∈ tetFinset t)) →
         (∀ w : R3, P_inv (P_lin w) = w) →
         (∀ x : R3, P_lin (P_inv x) = x) →
         (∀ x : R3, cubeNorm3 (P_inv x) = cubeNorm3 x) →
         (∀ x : R3, sgn * ((u₀ + P_inv x) 1 - c) = x 1) →
         (∀ x : R3, cubeNorm3 x < δ_mod →
           s_rad * (plTorusDist (u₀ + P_inv x) - r_star) = ψ_rad x) →
         (∀ x : R3, φ x = min (ψ_rad x) (x 1)) →
         (∀ t : ℝ, 0 ≤ t → ∀ d : R3, ψ_rad (t • d) = t * ψ_rad d) →
         (∀ σ₃ ∈ chambers, arrClosedFace planes R_box σ₃ ⊆ W_core ∧
           ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (arrClosedFace planes R_box σ₃)) →
         K₀.geomMap '' K₀.carrier = W_core →
         csus_r0l_IsRawHalfLinkSpec V_out O_sub Φ_col r₁ r₂ R_box K
           planes chambers sideOfSimp v₀ sgn L_raw →
         (∀ t₀ ∈ K₀.tets, v₀ ∈ tetFinset t₀ →
           ((∀ σ₃ ∈ chambers,
             K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀) ⊆ arrClosedFace planes R_box σ₃ →
             sideOfSimp (tetFinset t₀) = sgn →
             ∀ y ∈ arrClosedFace planes R_box σ₃, 0 ≤ sgn * ((Φ_col y) 1 - c)) ∧
            (∃ σ₃ ∈ chambers,
             K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀) ⊆ arrClosedFace planes R_box σ₃ ∧
             ∀ y ∈ arrClosedFace planes R_box σ₃,
               0 < sgn * ((Φ_col y) 1 - c) → sideOfSimp (tetFinset t₀) = sgn))) →
         ∃ L_cone : List AnnTri3,
           annNegTwoChi L_cone = annNegTwoChi L_raw ∧
           csus_cbu_IsConeLinkFor φ L_cone) := by
    intro hInjAff V_out O_sub V_mod Φ_col c r₁ r₂ R_box r_star s_rad sgn δ_mod u₀
      K L_raw planes chambers sideOfSimp v₀ P_lin P_inv ψ_rad φ
    dsimp only
    intro hR_pos hW_sub_box hp₀_W hδ_mod_pos hΦ_p₀ hu₀_1 hOpen_Vmod hp₀_Vmod
      hΦ_maps hΦ_inj hΦ_surj hHomog hVmod_props
      hP_left hP_right hP_norm hP_slice hP_rad hφ_def hψ_homog
      hCh_face hK0_carr hRaw hSignPin
    let K₀ := arrBuildCombMan3 planes R_box chambers
    let p₀ := K₀.pos v₀
    let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
    let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
    let B_mod := {u : R3 | cubeNorm3 (u - u₀) < δ_mod}
    rcases hRaw with ⟨_hRaw_ne, hRaw_ori, _hRaw_chi, hRaw_notp0, hRaw_ray,
      hRaw_subW, _hRaw_seg, hRaw_hit, hRaw_tri, hRaw_bdry⟩
    obtain ⟨r_V, hr_V_pos, hr_V_ball⟩ := Metric.isOpen_iff.mp hOpen_Vmod p₀ hp₀_Vmod
    have hBox_norm : ∀ y ∈ W_core, ‖y‖ ≤ 2 * R_box := by
      intro y hy
      have hcube : y ∈ openCube3 R_box := hW_sub_box hy
      have h0_sq : (y 0) ^ 2 ≤ R_box ^ 2 := by
        obtain ⟨a, b⟩ := abs_lt.mp (hcube 0); nlinarith
      have h1_sq : (y 1) ^ 2 ≤ R_box ^ 2 := by
        obtain ⟨a, b⟩ := abs_lt.mp (hcube 1); nlinarith
      have h2_sq : (y 2) ^ 2 ≤ R_box ^ 2 := by
        obtain ⟨a, b⟩ := abs_lt.mp (hcube 2); nlinarith
      have hsq : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
      have hnorm_nn : 0 ≤ ‖y‖ := norm_nonneg y
      nlinarith
    let lam : ℝ := min 1 (r_V / (4 * R_box + 1))
    have h4R_pos : 0 < 4 * R_box + 1 := by linarith
    have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hr_V_pos h4R_pos)
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
    have hlam_le1 : lam ≤ 1 := min_le_left _ _
    have hlam_le_frac : lam ≤ r_V / (4 * R_box + 1) := min_le_right _ _
    let S_lam : R3 → R3 := fun y => p₀ + lam • (y - p₀)
    let f₀ : R3 → R3 := fun y => P_lin (Φ_col (S_lam y) - u₀)
    have hS_lam_conv : ∀ y : R3, S_lam y = (1 - lam) • p₀ + lam • y := by
      intro y; ext i; simp [S_lam, p₀]; ring
    have hS_lam_Vmod : ∀ y ∈ W_core, S_lam y ∈ V_mod := by
      intro y hy
      apply hr_V_ball
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : S_lam y - p₀ = lam • (y - p₀) := add_sub_cancel_left p₀ _
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
      have hyp_le : ‖y - p₀‖ ≤ 4 * R_box := by
        calc ‖y - p₀‖ ≤ ‖y‖ + ‖p₀‖ := norm_sub_le y p₀
          _ ≤ 2 * R_box + 2 * R_box := add_le_add (hBox_norm y hy) (hBox_norm p₀ hp₀_W)
          _ = 4 * R_box := by ring
      have hmul : lam * (4 * R_box + 1) ≤ r_V :=
        (le_div_iff₀ h4R_pos).mp hlam_le_frac
      nlinarith [norm_nonneg (y - p₀)]
    have hInj_f0 : Set.InjOn f₀ (annSurfCarrier L_raw) := by
      intro y₁ hy₁ y₂ hy₂ hf_eq
      have hz₁ : S_lam y₁ ∈ V_mod := hS_lam_Vmod y₁ (hRaw_subW hy₁)
      have hz₂ : S_lam y₂ ∈ V_mod := hS_lam_Vmod y₂ (hRaw_subW hy₂)
      have hsub : Φ_col (S_lam y₁) - u₀ = Φ_col (S_lam y₂) - u₀ := by
        calc Φ_col (S_lam y₁) - u₀ = P_inv (f₀ y₁) := (hP_left _).symm
          _ = P_inv (f₀ y₂) := by rw [hf_eq]
          _ = Φ_col (S_lam y₂) - u₀ := hP_left _
      have hΦ_eq : Φ_col (S_lam y₁) = Φ_col (S_lam y₂) := sub_left_inj.mp hsub
      have hS_eq : S_lam y₁ = S_lam y₂ := hΦ_inj hz₁ hz₂ hΦ_eq
      have hsmul : lam • (y₁ - p₀) = lam • (y₂ - p₀) := add_left_cancel hS_eq
      have hdiff_eq : y₁ - p₀ = y₂ - p₀ := (smul_right_inj hlam_ne).mp hsmul
      exact sub_left_inj.mp hdiff_eq
    have hFace_Slam : ∀ σ₃ : ArrSign planes.length,
        p₀ ∈ arrClosedFace planes R_box σ₃ →
        ∀ y ∈ arrClosedFace planes R_box σ₃, S_lam y ∈ arrClosedFace planes R_box σ₃ := by
      intro σ₃ hp₀_face y hy_face
      rw [hS_lam_conv y]
      have ha_nn : 0 ≤ 1 - lam := by linarith
      have hb_nn : 0 ≤ lam := le_of_lt hlam_pos
      refine ⟨?_, ?_⟩
      · intro i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc |(1 - lam) * p₀ i + lam * y i|
            ≤ |(1 - lam) * p₀ i| + |lam * y i| := abs_add_le _ _
          _ = (1 - lam) * |p₀ i| + lam * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha_nn, abs_of_nonneg hb_nn]
          _ ≤ (1 - lam) * R_box + lam * R_box :=
            add_le_add (mul_le_mul_of_nonneg_left (hp₀_face.1 i) ha_nn)
              (mul_le_mul_of_nonneg_left (hy_face.1 i) hb_nn)
          _ = R_box := by ring
      · intro i
        dsimp only
        obtain ⟨hp_le, hp_ge⟩ := hp₀_face.2 i
        obtain ⟨hy_le, hy_ge⟩ := hy_face.2 i
        constructor
        · intro hne2
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          have h1 := hp_le hne2
          have h2 := hy_le hne2
          nlinarith
        · intro hne0
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          have h1 := hp_ge hne0
          have h2 := hy_ge hne0
          nlinarith
    have hAff_f0 : ∀ τ ∈ L_raw, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f₀ A (annTriSet τ) := by
      intro τ hτ
      obtain ⟨σ₃, hσ₃_mem, _t₀, _ht₀_D, hp₀_face, hτ_sub_tet, htet_sub_face⟩ := hRaw_tri τ hτ
      obtain ⟨_hface_W, A_σ, hA_σ_eq⟩ := hCh_face σ₃ hσ₃_mem
      let g_σ : R3 → R3 := fun y => P_lin (A_σ (S_lam y) - u₀)
      let L_σ : R3 →ₗ[ℝ] R3 := lam • (P_lin.comp A_σ.linear)
      have h_vadd : ∀ p' : R3, g_σ p' = L_σ (p' -ᵥ p₀) +ᵥ g_σ p₀ := by
        intro p'
        have hS_p0 : S_lam p₀ = p₀ := by simp [S_lam, p₀]
        have hS_vp : S_lam p' = (lam • (p' -ᵥ p₀)) +ᵥ p₀ := by
          rw [vsub_eq_sub, vadd_eq_add]
          ext i; simp [S_lam, p₀]; ring
        have hA_vp : A_σ (S_lam p') = A_σ.linear (lam • (p' -ᵥ p₀)) + A_σ p₀ := by
          rw [hS_vp, AffineMap.map_vadd, vadd_eq_add]
        show P_lin (A_σ (S_lam p') - u₀) = L_σ (p' -ᵥ p₀) +ᵥ P_lin (A_σ (S_lam p₀) - u₀)
        rw [hA_vp, hS_p0, vadd_eq_add]
        have hsplit : A_σ.linear (lam • (p' -ᵥ p₀)) + A_σ p₀ - u₀ =
            lam • A_σ.linear (p' -ᵥ p₀) + (A_σ p₀ - u₀) := by
          rw [LinearMap.map_smul]; abel
        rw [hsplit, LinearMap.map_add, LinearMap.map_smul]
        rfl
      let A_τ : R3 →ᵃ[ℝ] R3 := AffineMap.mk' g_σ L_σ p₀ h_vadd
      refine ⟨A_τ, ?_⟩
      intro y hy
      have hy_face : y ∈ arrClosedFace planes R_box σ₃ := htet_sub_face (hτ_sub_tet hy)
      have hSy_face : S_lam y ∈ arrClosedFace planes R_box σ₃ := hFace_Slam σ₃ hp₀_face y hy_face
      change P_lin (Φ_col (S_lam y) - u₀) = A_τ y
      rw [AffineMap.coe_mk']
      show P_lin (Φ_col (S_lam y) - u₀) = P_lin (A_σ (S_lam y) - u₀)
      rw [hA_σ_eq hSy_face]
    obtain ⟨hCone_ori, hCone_surf, hCone_bdry, hCone_chi⟩ :=
      hInjAff L_raw f₀ hRaw_ori hInj_f0 hAff_f0
    let L_cone := L_raw.map (fun t => (f₀ t.1, f₀ t.2.1, f₀ t.2.2))
    refine ⟨L_cone, hCone_chi, hCone_ori, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hCone_surf]
      rintro ⟨y, hy_surf, hy_zero⟩
      have hz_V : S_lam y ∈ V_mod := hS_lam_Vmod y (hRaw_subW hy_surf)
      have hsub0 : Φ_col (S_lam y) - u₀ = 0 := by
        calc Φ_col (S_lam y) - u₀ = P_inv (f₀ y) := (hP_left _).symm
          _ = P_inv 0 := by rw [hy_zero]
          _ = 0 := LinearMap.map_zero P_inv
      have hΦ_eq : Φ_col (S_lam y) = Φ_col p₀ := by
        rw [hΦ_p₀]; exact sub_eq_zero.mp hsub0
      have hS_eq : S_lam y = p₀ := hΦ_inj hz_V hp₀_Vmod hΦ_eq
      have hsmul0 : lam • (y - p₀) = 0 := by
        have : p₀ + lam • (y - p₀) = p₀ + 0 := by rw [add_zero]; exact hS_eq
        exact add_left_cancel this
      have hy_eq : y = p₀ := by
        rcases smul_eq_zero.mp hsmul0 with hlam0 | hdiff0
        · exact False.elim (hlam_ne hlam0)
        · exact sub_eq_zero.mp hdiff0
      rw [hy_eq] at hy_surf
      exact hRaw_notp0 hy_surf
    · rw [hCone_surf]
      rintro x₁ ⟨y₁, hy₁_surf, rfl⟩ x₂ ⟨y₂, hy₂_surf, rfl⟩ s hs_pos hs_eq
      have hz₁_V : S_lam y₁ ∈ V_mod := hS_lam_Vmod y₁ (hRaw_subW hy₁_surf)
      have hz₂_V : S_lam y₂ ∈ V_mod := hS_lam_Vmod y₂ (hRaw_subW hy₂_surf)
      have hΦ_ray : Φ_col (S_lam y₂) - u₀ = s • (Φ_col (S_lam y₁) - u₀) := by
        calc Φ_col (S_lam y₂) - u₀ = P_inv (f₀ y₂) := (hP_left _).symm
          _ = P_inv (s • f₀ y₁) := by rw [hs_eq]
          _ = s • P_inv (f₀ y₁) := LinearMap.map_smul P_inv s _
          _ = s • (Φ_col (S_lam y₁) - u₀) := by rw [hP_left]
      have hS_ray : S_lam y₂ - p₀ = s • (S_lam y₁ - p₀) :=
        (hHomog (S_lam y₁) hz₁_V (S_lam y₂) hz₂_V s hs_pos).mpr hΦ_ray
      have hlam_ray : lam • (y₂ - p₀) = lam • (s • (y₁ - p₀)) := by
        have h1 : S_lam y₁ - p₀ = lam • (y₁ - p₀) := add_sub_cancel_left p₀ _
        have h2 : S_lam y₂ - p₀ = lam • (y₂ - p₀) := add_sub_cancel_left p₀ _
        rw [h1, h2] at hS_ray
        rw [hS_ray, smul_comm]
      have hy_ray : y₂ - p₀ = s • (y₁ - p₀) := (smul_right_inj hlam_ne).mp hlam_ray
      have hy_eq : y₁ = y₂ := hRaw_ray y₁ hy₁_surf y₂ hy₂_surf s hs_pos hy_ray
      rw [hy_eq]
    · have hφ_nonneg : ∀ y ∈ annSurfCarrier L_raw, 0 ≤ φ (f₀ y) := by
        rintro y ⟨τ, hτ_mem, hy_tri⟩
        obtain ⟨σ₃, hσ₃_mem, t₀, ht₀_D, hp₀_face, hτ_sub_tet, htet_sub_face⟩ := hRaw_tri τ hτ_mem
        have ht₀_filt := (@List.mem_toFinset _ (fun a b => Classical.propDecidable (a = b)) _ _).mp ht₀_D
        obtain ⟨ht₀_mem, ht₀_dec⟩ := List.mem_filter.mp ht₀_filt
        obtain ⟨hv₀_t₀, hside_t₀⟩ := @of_decide_eq_true _ (Classical.propDecidable _) ht₀_dec
        have hy_face : y ∈ arrClosedFace planes R_box σ₃ := htet_sub_face (hτ_sub_tet hy_tri)
        have hz_face : S_lam y ∈ arrClosedFace planes R_box σ₃ := hFace_Slam σ₃ hp₀_face y hy_face
        have hz_W : S_lam y ∈ W_core := (hCh_face σ₃ hσ₃_mem).1 hz_face
        have hz_V : S_lam y ∈ V_mod := hS_lam_Vmod y ((hCh_face σ₃ hσ₃_mem).1 hy_face)
        have hu_B : Φ_col (S_lam y) ∈ B_mod := hΦ_maps (S_lam y) hz_V
        have hPinv_f0 : P_inv (f₀ y) = Φ_col (S_lam y) - u₀ := hP_left _
        have hu_eq : u₀ + P_inv (f₀ y) = Φ_col (S_lam y) := by
          rw [hPinv_f0, add_sub_cancel]
        have hx_norm : cubeNorm3 (f₀ y) < δ_mod := by
          rw [← hP_norm (f₀ y), hPinv_f0]
          exact hu_B
        have hpsi_nn : 0 ≤ ψ_rad (f₀ y) := by
          rw [← hP_rad (f₀ y) hx_norm, hu_eq]
          exact ((hVmod_props (S_lam y) hz_V).1).mp hz_W
        have hx1_nn : 0 ≤ (f₀ y) 1 := by
          rw [← hP_slice (f₀ y), hu_eq]
          exact (hSignPin t₀ ht₀_mem hv₀_t₀).1 σ₃ hσ₃_mem htet_sub_face hside_t₀ (S_lam y) hz_face
        rw [hφ_def]
        exact le_min hpsi_nn hx1_nn
      rw [hCone_surf]
      rintro x ⟨y, hy_surf, rfl⟩
      exact hφ_nonneg y hy_surf
    · have hBdry_sub_Surf : annBdryCarrier L_raw ⊆ annSurfCarrier L_raw := by
        rintro y ⟨e, he_bdry, hy_seg⟩
        have he_dir : e ∈ annDirEdges L_raw := (List.mem_filter.mp he_bdry).1
        obtain ⟨t, ht_mem, he_list⟩ := List.mem_flatMap.mp he_dir
        refine ⟨t, ht_mem, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_list
        rcases he_list with rfl | rfl | rfl
        · exact segment_subset_convexHull (by simp) (by simp) hy_seg
        · exact segment_subset_convexHull (by simp) (by simp) hy_seg
        · exact segment_subset_convexHull (by simp) (by simp) hy_seg
      rw [hCone_bdry]
      rintro x ⟨y, hy_bdry, rfl⟩
      have hy_surf : y ∈ annSurfCarrier L_raw := hBdry_sub_Surf hy_bdry
      have h_lo : 0 ≤ φ (f₀ y) := by
        rcases hy_surf with ⟨τ, hτ_mem, hy_tri⟩
        obtain ⟨σ₃, hσ₃_mem, t₀, ht₀_D, hp₀_face, hτ_sub_tet, htet_sub_face⟩ := hRaw_tri τ hτ_mem
        obtain ⟨ht₀_mem, ht₀_dec⟩ :=
          List.mem_filter.mp ((@List.mem_toFinset _ (fun a b => Classical.propDecidable (a = b)) _ _).mp ht₀_D)
        obtain ⟨hv₀_t₀, hside_t₀⟩ := @of_decide_eq_true _ (Classical.propDecidable _) ht₀_dec
        have hz_face : S_lam y ∈ arrClosedFace planes R_box σ₃ :=
          hFace_Slam σ₃ hp₀_face y (htet_sub_face (hτ_sub_tet hy_tri))
        have hz_W : S_lam y ∈ W_core := (hCh_face σ₃ hσ₃_mem).1 hz_face
        have hz_V : S_lam y ∈ V_mod := hS_lam_Vmod y (hRaw_subW ⟨τ, hτ_mem, hy_tri⟩)
        have hPinv_f0 : P_inv (f₀ y) = Φ_col (S_lam y) - u₀ := hP_left _
        have hu_eq : u₀ + P_inv (f₀ y) = Φ_col (S_lam y) := by rw [hPinv_f0, add_sub_cancel]
        have hx_norm : cubeNorm3 (f₀ y) < δ_mod := by
          rw [← hP_norm (f₀ y), hPinv_f0]; exact hΦ_maps (S_lam y) hz_V
        rw [hφ_def]
        refine le_min ?_ ?_
        · rw [← hP_rad (f₀ y) hx_norm, hu_eq]
          exact ((hVmod_props (S_lam y) hz_V).1).mp hz_W
        · rw [← hP_slice (f₀ y), hu_eq]
          exact (hSignPin t₀ ht₀_mem hv₀_t₀).1 σ₃ hσ₃_mem htet_sub_face hside_t₀ (S_lam y) hz_face
      have hz_V : S_lam y ∈ V_mod := hS_lam_Vmod y (hRaw_subW hy_surf)
      have hPinv_f0 : P_inv (f₀ y) = Φ_col (S_lam y) - u₀ := hP_left _
      have hu_eq : u₀ + P_inv (f₀ y) = Φ_col (S_lam y) := by rw [hPinv_f0, add_sub_cancel]
      have hx_norm : cubeNorm3 (f₀ y) < δ_mod := by
        rw [← hP_norm (f₀ y), hPinv_f0]; exact hΦ_maps (S_lam y) hz_V
      have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hlam_pos, hlam_le1⟩
      have h_hi : φ (f₀ y) ≤ 0 := by
        rw [hφ_def]
        rcases hRaw_bdry y hy_bdry with hF | hBdryW
        · have hz_F : S_lam y ∈ F_core := by
            rw [hS_lam_conv y]; exact hF lam hlam_Icc
          have hu1_c : (Φ_col (S_lam y)) 1 = c := (hVmod_props (S_lam y) hz_V).2.2.1 hz_F
          have hx1_0 : (f₀ y) 1 = 0 := by
            rw [← hP_slice (f₀ y), hu_eq, hu1_c, sub_self, mul_zero]
          exact le_trans (min_le_right _ _) (le_of_eq hx1_0)
        · have hz_dW : S_lam y ∈ W_core \ interior W_core := by
            rw [hS_lam_conv y]; exact hBdryW lam hlam_Icc
          have hrad_0 : plTorusDist (Φ_col (S_lam y)) - r_star = 0 :=
            ((hVmod_props (S_lam y) hz_V).2.1).mp hz_dW
          have hpsi_0 : ψ_rad (f₀ y) = 0 := by
            rw [← hP_rad (f₀ y) hx_norm, hu_eq, hrad_0, mul_zero]
          exact le_trans (min_le_left _ _) (le_of_eq hpsi_0)
      exact le_antisymm h_hi h_lo
    · intro d hd_pos
      rw [hφ_def] at hd_pos
      obtain ⟨hpsi_d_pos, hd1_pos⟩ := lt_min_iff.mp hd_pos
      have hcube_d_pos : 0 < cubeNorm3 d :=
        lt_of_lt_of_le hd1_pos
          (le_trans (le_abs_self (d 1)) (le_trans (le_max_right _ _) (le_max_left _ _)))
      let t_star : ℝ := δ_mod / (2 * cubeNorm3 d)
      have ht_star_pos : 0 < t_star := div_pos hδ_mod_pos (by linarith)
      let x_star : R3 := t_star • d
      have hx_star_norm : cubeNorm3 x_star < δ_mod := by
        have hscale : cubeNorm3 x_star = t_star * cubeNorm3 d := by
          unfold cubeNorm3
          simp [x_star, abs_mul, abs_of_pos ht_star_pos,
            mul_max_of_nonneg _ _ (le_of_lt ht_star_pos)]
        rw [hscale]
        have hd_ne : cubeNorm3 d ≠ 0 := ne_of_gt hcube_d_pos
        have : t_star * cubeNorm3 d = δ_mod / 2 := by
          dsimp only [t_star]; field_simp
        linarith
      let u_star : R3 := u₀ + P_inv x_star
      have hu_star_B : u_star ∈ B_mod := by
        show cubeNorm3 (u_star - u₀) < δ_mod
        have : u_star - u₀ = P_inv x_star := add_sub_cancel_left u₀ _
        rw [this, hP_norm]
        exact hx_star_norm
      obtain ⟨y_star, hy_star_V, hΦ_ystar⟩ := hΦ_surj u_star hu_star_B
      have hystar_rad_pos : 0 < s_rad * (plTorusDist (Φ_col y_star) - r_star) := by
        rw [hΦ_ystar, hP_rad x_star hx_star_norm, hψ_homog t_star (le_of_lt ht_star_pos) d]
        exact mul_pos ht_star_pos hpsi_d_pos
      have hystar_W : y_star ∈ W_core :=
        ((hVmod_props y_star hy_star_V).1).mpr (le_of_lt hystar_rad_pos)
      have hystar_slice_pos : 0 < sgn * ((Φ_col y_star) 1 - c) := by
        rw [hΦ_ystar, hP_slice x_star]
        show 0 < t_star * d 1
        exact mul_pos ht_star_pos hd1_pos
      have hystar_ne_p0 : y_star ≠ p₀ := by
        intro heq
        rw [heq, hΦ_p₀, hu₀_1, sub_self, mul_zero] at hystar_slice_pos
        exact lt_irrefl 0 hystar_slice_pos
      have hystar_img : y_star ∈ K₀.geomMap '' K₀.carrier := by rwa [hK0_carr]
      obtain ⟨z_star, ⟨t₀, ht₀_mem, hz_star_sc⟩, hz_star_geom⟩ := hystar_img
      have hv₀_t₀ : v₀ ∈ tetFinset t₀ :=
        (hVmod_props y_star hy_star_V).2.2.2 t₀ ht₀_mem z_star hz_star_sc hz_star_geom
      obtain ⟨σ₃, _hσ₃_mem, htet_sub_face, hpin_pos⟩ := (hSignPin t₀ ht₀_mem hv₀_t₀).2
      have hystar_face : y_star ∈ arrClosedFace planes R_box σ₃ :=
        htet_sub_face ⟨z_star, hz_star_sc, hz_star_geom⟩
      have hside_t₀ : sideOfSimp (tetFinset t₀) = sgn :=
        hpin_pos y_star hystar_face hystar_slice_pos
      have hz_geom_ne : K₀.geomMap z_star ≠ p₀ := by rwa [hz_star_geom]
      obtain ⟨y_link, hy_link_surf, Λ, ⟨hΛ_pos, _hΛ_le1⟩, hray_link⟩ :=
        hRaw_hit t₀
          ((@List.mem_toFinset _ (fun a b => Classical.propDecidable (a = b)) _ _).mpr
            (List.mem_filter.mpr ⟨ht₀_mem, @decide_eq_true _ (Classical.propDecidable _) ⟨hv₀_t₀, hside_t₀⟩⟩))
          z_star hz_star_sc hz_geom_ne
      rw [hz_star_geom] at hray_link
      have hz_link_V : S_lam y_link ∈ V_mod := hS_lam_Vmod y_link (hRaw_subW hy_link_surf)
      have hratio_pos : 0 < Λ / lam := div_pos hΛ_pos hlam_pos
      have hray_Slam : y_star - p₀ = (Λ / lam) • (S_lam y_link - p₀) := by
        have hdiff : S_lam y_link - p₀ = lam • (y_link - p₀) := add_sub_cancel_left p₀ _
        rw [hdiff, smul_smul, div_mul_cancel₀ Λ hlam_ne]
        exact hray_link
      have hΦ_ratio : Φ_col y_star - u₀ = (Λ / lam) • (Φ_col (S_lam y_link) - u₀) :=
        (hHomog (S_lam y_link) hz_link_V y_star hy_star_V (Λ / lam) hratio_pos).mp hray_Slam
      have hx_star_eq : x_star = (Λ / lam) • f₀ y_link := by
        have hu_sub : Φ_col y_star - u₀ = P_inv x_star := by
          rw [hΦ_ystar]; exact add_sub_cancel_left u₀ _
        rw [hu_sub] at hΦ_ratio
        calc x_star = P_lin (P_inv x_star) := (hP_right x_star).symm
          _ = P_lin ((Λ / lam) • (Φ_col (S_lam y_link) - u₀)) := by rw [hΦ_ratio]
          _ = (Λ / lam) • f₀ y_link := LinearMap.map_smul P_lin (Λ / lam) _
      let s : ℝ := (lam * t_star) / Λ
      have hs_pos : 0 < s := div_pos (mul_pos hlam_pos ht_star_pos) hΛ_pos
      have hΛ_ne : Λ ≠ 0 := ne_of_gt hΛ_pos
      refine ⟨s, hs_pos, ?_⟩
      rw [hCone_surf]
      refine ⟨y_link, hy_link_surf, ?_⟩
      have hs_xstar : s • d = (lam / Λ) • x_star := by
        show ((lam * t_star) / Λ) • d = (lam / Λ) • (t_star • d)
        rw [smul_smul]
        congr 1
        ring
      rw [hs_xstar, hx_star_eq, smul_smul]
      have hcancel : (lam / Λ) * (Λ / lam) = 1 := by field_simp
      rw [hcancel, one_smul]
  
  intro hTK hInjAff V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
    cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp v₀ sgn L_raw
    _hσ_ori hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
    _hPA_Φ _hMaps_Φ hInv_βout hInv_βin hc hδ_pos hδ_le hCol_out hCol_in
    hr₁_gt hr₁_lt' hr₁'_lt hr₂'_gt hr₂'_lt hr₂_lt
    hTrim hFlag hF_sub_W hv₀ hsgn hRaw hr_bdry hSignPin
  rcases hTrim with ⟨hR_pos, hW_sub_box, _, _, hInt_Wcore,
    hPart_βin, hAff_βin_ori, hPart_βout, hAff_βout_ori, _⟩
  rcases hFlag with ⟨_, _, _, hCh_props, _, hCh_slabs,
    _, _, _, hK0_inj, hK0_carr, _, _, _, _, _, _, hVS0_mem, _⟩
  let K₀ := arrBuildCombMan3 planes R_box chambers
  let p₀ := K₀.pos v₀
  let u₀ := Φ_col p₀
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  have hCh_face : ∀ σ₃ ∈ chambers, arrClosedFace planes R_box σ₃ ⊆ W_core ∧
      ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (arrClosedFace planes R_box σ₃) :=
    fun σ₃ hσ₃ => ⟨(hCh_props σ₃ hσ₃).2.2, (hCh_slabs σ₃ hσ₃).1⟩
  have hp₀_F : p₀ ∈ F_core := (hVS0_mem v₀).mp hv₀
  have hp₀_W : p₀ ∈ W_core := hF_sub_W hp₀_F
  have hex_t₀ : ∃ t₀ ∈ K₀.tets, v₀ ∈ tetFinset t₀ := by
    obtain ⟨τ₀, hτ₀_mem⟩ := List.exists_mem_of_ne_nil L_raw hRaw.1
    obtain ⟨_σ₃, _hσ₃_mem, t₀, ht₀_D, _⟩ := hRaw.2.2.2.2.2.2.2.2.1 τ₀ hτ₀_mem
    obtain ⟨ht₀_mem, ht₀_dec⟩ :=
      List.mem_filter.mp ((@List.mem_toFinset _ (fun a b => Classical.propDecidable (a = b)) _ _).mp ht₀_D)
    exact ⟨t₀, ht₀_mem, (@of_decide_eq_true _ (Classical.propDecidable _) ht₀_dec).1⟩
  have hAff_βin : ∀ H ∈ cells_βin, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn β_in B (polyCellSet H) := by
    intro H hH; obtain ⟨B, _, hB⟩ := hAff_βin_ori H hH; exact ⟨B, hB⟩
  have hAff_βout : ∀ H ∈ cells_βout, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn β_out B (polyCellSet H) := by
    intro H hH; obtain ⟨B, _, hB⟩ := hAff_βout_ori H hH; exact ⟨B, hB⟩
  rcases hr_bdry with hu₀_r₁ | hu₀_r₂
  · 
    have hp₀_col_in : p₀ ∈ {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} := by
      refine ⟨hp₀_F.1, ?_⟩
      change plTorusDist u₀ ≤ 39 / 128 + δ_col
      linarith
    rw [hCol_in] at hp₀_col_in
    obtain ⟨v_p₀, ⟨hv_sh, hv_0, hv_1⟩, hβin_vp₀⟩ := hp₀_col_in
    have hv_wide : v_p₀ ∈ plTorusShell (1 / 4) (5 / 16) := by
      refine ⟨?_, ?_⟩ <;> linarith [hv_sh.1, hv_sh.2]
    have hv_eq_u₀ : v_p₀ = u₀ := by
      calc v_p₀ = Φ_col (β_in v_p₀) := (hInv_βin v_p₀ hv_wide).symm
        _ = u₀ := by rw [hβin_vp₀]
    have hu₀_0 : 0 ≤ u₀ 0 := hv_eq_u₀ ▸ hv_0
    have hu₀_1 : u₀ 1 = c := hv_eq_u₀ ▸ hv_1
    have hβin_u₀ : β_in u₀ = p₀ := hv_eq_u₀ ▸ hβin_vp₀
    obtain ⟨δ_stratum, P_lin, P_inv, ψ_rad, φ, hδ_str_pos, hφ_cases,
      hP_left, hP_right, hP_norm, hP_slice, hLocal_str, hP_rad_str, hφ_def, hψ_homog⟩ :=
      hS2 u₀ c r₁ 1 sgn (by linarith) (by linarith) hc hu₀_0 hu₀_1 hu₀_r₁
        (Or.inl rfl) hsgn
    let δ_rad : ℝ := min (r₁ - 19 / 64) (min (39 / 128 + δ_col - r₁) (r₂ - r₁))
    have hδ_rad_pos : 0 < δ_rad :=
      lt_min (by linarith) (lt_min (by linarith) (by linarith))
    let δ_bound : ℝ := min δ_stratum δ_rad
    have hδ_bound_pos : 0 < δ_bound := lt_min hδ_str_pos hδ_rad_pos
    obtain ⟨δ_mod, hδ_mod_pos, hδ_mod_le, hBmod_sub, hOpen_Vmod, hp₀_Vmod,
      hVmod_inv, hHomog, hVmod_star⟩ :=
      hS1 hTK.2.2.1 (1 / 4) (5 / 16) δ_bound β_in Φ_col cells_βin u₀ K₀ v₀
        (by norm_num) hδ_bound_pos (by linarith) (by linarith)
        hOri_βin.1 hInj_βin hPart_βin hAff_βin hInv_βin hβin_u₀ hex_t₀ hK0_inj
    let B_mod := {u : R3 | cubeNorm3 (u - u₀) < δ_mod}
    let V_mod := β_in '' B_mod
    have hδ_le_str : δ_mod ≤ δ_stratum := le_trans hδ_mod_le (min_le_left _ _)
    have hδ_le_rad : δ_mod ≤ δ_rad := le_trans hδ_mod_le (min_le_right _ _)
    have hΦ_maps : ∀ z ∈ V_mod, Φ_col z ∈ B_mod := fun z hz => (hVmod_inv z hz).1
    have hΦ_inj : Set.InjOn Φ_col V_mod := by
      intro z₁ hz₁ z₂ hz₂ hφ_eq
      calc z₁ = β_in (Φ_col z₁) := ((hVmod_inv z₁ hz₁).2).symm
        _ = β_in (Φ_col z₂) := by rw [hφ_eq]
        _ = z₂ := (hVmod_inv z₂ hz₂).2
    have hΦ_surj : ∀ u ∈ B_mod, ∃ z ∈ V_mod, Φ_col z = u := by
      intro u hu
      exact ⟨β_in u, ⟨u, hu, rfl⟩, hInv_βin u (hBmod_sub hu)⟩
    have hVmod_props : ∀ z ∈ V_mod,
        (z ∈ W_core ↔ 0 ≤ (1 : ℝ) * (plTorusDist (Φ_col z) - r₁)) ∧
        (z ∈ W_core \ interior W_core ↔ plTorusDist (Φ_col z) - r₁ = 0) ∧
        (z ∈ F_core → (Φ_col z) 1 = c) ∧
        (∀ t ∈ K₀.tets, ∀ w ∈ simplexCarrier K₀.n (tetFinset t),
          K₀.geomMap w = z → v₀ ∈ tetFinset t) := by
      intro z hz
      obtain ⟨hu_B, hβ_z⟩ := hVmod_inv z hz
      have hz_Vout : z ∈ V_out \ O_sub := by
        rw [← hβ_z]; exact hMaps_βin (hBmod_sub hu_B)
      have hu_str : cubeNorm3 (Φ_col z - u₀) < δ_stratum := lt_of_lt_of_le hu_B hδ_le_str
      have hlip_rad : |plTorusDist (Φ_col z) - r₁| < δ_rad :=
        lt_of_le_of_lt ((hLocal_str (Φ_col z) hu_str).2) (lt_of_lt_of_le hu_B hδ_le_rad)
      obtain ⟨hrad_lo, hrad_hi⟩ := abs_lt.mp hlip_rad
      have h_d2 : δ_rad ≤ 39 / 128 + δ_col - r₁ := le_trans (min_le_right _ _) (min_le_left _ _)
      have h_d3 : δ_rad ≤ r₂ - r₁ := le_trans (min_le_right _ _) (min_le_right _ _)
      have hpl_lt_r₂ : plTorusDist (Φ_col z) < r₂ := by linarith
      have hpl_le_col : plTorusDist (Φ_col z) ≤ 39 / 128 + δ_col := by linarith
      refine ⟨?_, ?_, ?_, hVmod_star z hz⟩
      · constructor
        · intro hz_W; linarith [hz_W.2.1]
        · intro h_nn
          exact ⟨hz_Vout, by linarith, le_of_lt hpl_lt_r₂⟩
      · rw [hInt_Wcore]
        constructor
        · rintro ⟨hz_W, hnot_int⟩
          have hr₁_le : r₁ ≤ plTorusDist (Φ_col z) := hz_W.2.1
          have hnot_lt : ¬ (r₁ < plTorusDist (Φ_col z)) :=
            fun hlt => hnot_int ⟨hz_Vout, hlt, hpl_lt_r₂⟩
          linarith
        · intro heq
          refine ⟨⟨hz_Vout, by linarith, le_of_lt hpl_lt_r₂⟩, ?_⟩
          rintro ⟨_, hlt, _⟩; linarith
      · intro hz_F
        have hz_col : z ∈ {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} :=
          ⟨hz_F.1, hpl_le_col⟩
        rw [hCol_in] at hz_col
        obtain ⟨v, ⟨hv_s, _, hv_c⟩, hβ_v⟩ := hz_col
        have hv_w : v ∈ plTorusShell (1 / 4) (5 / 16) :=
          ⟨by linarith [hv_s.1], by linarith [hv_s.2]⟩
        have hφ_z : Φ_col z = v := by
          rw [← hβ_v]; exact hInv_βin v hv_w
        rw [hφ_z, hv_c]
    have hP_rad_mod : ∀ x : R3, cubeNorm3 x < δ_mod →
        (1 : ℝ) * (plTorusDist (u₀ + P_inv x) - r₁) = ψ_rad x :=
      fun x hx => hP_rad_str x (lt_of_lt_of_le hx hδ_le_str)
    obtain ⟨L_cone, hChi, hCone⟩ :=
      hS3 hInjAff V_out O_sub V_mod Φ_col c r₁ r₂ R_box r₁ 1 sgn δ_mod u₀
        K L_raw planes chambers sideOfSimp v₀ P_lin P_inv ψ_rad φ
        hR_pos hW_sub_box hp₀_W hδ_mod_pos rfl hu₀_1 hOpen_Vmod hp₀_Vmod
        hΦ_maps hΦ_inj hΦ_surj hHomog hVmod_props
        hP_left hP_right hP_norm hP_slice hP_rad_mod hφ_def hψ_homog
        hCh_face hK0_carr hRaw hSignPin
    refine ⟨L_cone, hChi, ?_⟩
    rcases hφ_cases with rfl | rfl | rfl
    · exact Or.inl hCone
    · exact Or.inr (Or.inl hCone)
    · exact Or.inr (Or.inr hCone)
  · 
    have hp₀_col_out : p₀ ∈ {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} := by
      refine ⟨hp₀_F.1, ?_⟩
      change 57 / 128 - δ_col ≤ plTorusDist u₀
      linarith
    rw [hCol_out] at hp₀_col_out
    obtain ⟨v_p₀, ⟨hv_sh, hv_0, hv_1⟩, hβout_vp₀⟩ := hp₀_col_out
    have hv_wide : v_p₀ ∈ plTorusShell (7 / 16) (1 / 2) := by
      refine ⟨?_, ?_⟩ <;> linarith [hv_sh.1, hv_sh.2]
    have hv_eq_u₀ : v_p₀ = u₀ := by
      calc v_p₀ = Φ_col (β_out v_p₀) := (hInv_βout v_p₀ hv_wide).symm
        _ = u₀ := by rw [hβout_vp₀]
    have hu₀_0 : 0 ≤ u₀ 0 := hv_eq_u₀ ▸ hv_0
    have hu₀_1 : u₀ 1 = c := hv_eq_u₀ ▸ hv_1
    have hβout_u₀ : β_out u₀ = p₀ := hv_eq_u₀ ▸ hβout_vp₀
    obtain ⟨δ_stratum, P_lin, P_inv, ψ_rad, φ, hδ_str_pos, hφ_cases,
      hP_left, hP_right, hP_norm, hP_slice, hLocal_str, hP_rad_str, hφ_def, hψ_homog⟩ :=
      hS2 u₀ c r₂ (-1) sgn (by linarith) (by linarith) hc hu₀_0 hu₀_1 hu₀_r₂
        (Or.inr rfl) hsgn
    let δ_rad : ℝ := min (r₂ - (57 / 128 - δ_col)) (min (29 / 64 - r₂) (r₂ - r₁))
    have hδ_rad_pos : 0 < δ_rad :=
      lt_min (by linarith) (lt_min (by linarith) (by linarith))
    let δ_bound : ℝ := min δ_stratum δ_rad
    have hδ_bound_pos : 0 < δ_bound := lt_min hδ_str_pos hδ_rad_pos
    obtain ⟨δ_mod, hδ_mod_pos, hδ_mod_le, hBmod_sub, hOpen_Vmod, hp₀_Vmod,
      hVmod_inv, hHomog, hVmod_star⟩ :=
      hS1 hTK.2.2.1 (7 / 16) (1 / 2) δ_bound β_out Φ_col cells_βout u₀ K₀ v₀
        (by norm_num) hδ_bound_pos (by linarith) (by linarith)
        hOri_βout.1 hInj_βout hPart_βout hAff_βout hInv_βout hβout_u₀ hex_t₀ hK0_inj
    let B_mod := {u : R3 | cubeNorm3 (u - u₀) < δ_mod}
    let V_mod := β_out '' B_mod
    have hδ_le_str : δ_mod ≤ δ_stratum := le_trans hδ_mod_le (min_le_left _ _)
    have hδ_le_rad : δ_mod ≤ δ_rad := le_trans hδ_mod_le (min_le_right _ _)
    have hΦ_maps : ∀ z ∈ V_mod, Φ_col z ∈ B_mod := fun z hz => (hVmod_inv z hz).1
    have hΦ_inj : Set.InjOn Φ_col V_mod := by
      intro z₁ hz₁ z₂ hz₂ hφ_eq
      calc z₁ = β_out (Φ_col z₁) := ((hVmod_inv z₁ hz₁).2).symm
        _ = β_out (Φ_col z₂) := by rw [hφ_eq]
        _ = z₂ := (hVmod_inv z₂ hz₂).2
    have hΦ_surj : ∀ u ∈ B_mod, ∃ z ∈ V_mod, Φ_col z = u := by
      intro u hu
      exact ⟨β_out u, ⟨u, hu, rfl⟩, hInv_βout u (hBmod_sub hu)⟩
    have hVmod_props : ∀ z ∈ V_mod,
        (z ∈ W_core ↔ 0 ≤ (-1 : ℝ) * (plTorusDist (Φ_col z) - r₂)) ∧
        (z ∈ W_core \ interior W_core ↔ plTorusDist (Φ_col z) - r₂ = 0) ∧
        (z ∈ F_core → (Φ_col z) 1 = c) ∧
        (∀ t ∈ K₀.tets, ∀ w ∈ simplexCarrier K₀.n (tetFinset t),
          K₀.geomMap w = z → v₀ ∈ tetFinset t) := by
      intro z hz
      obtain ⟨hu_B, hβ_z⟩ := hVmod_inv z hz
      have hz_Vout : z ∈ V_out \ O_sub := by
        rw [← hβ_z]; exact hMaps_βout (hBmod_sub hu_B)
      have hu_str : cubeNorm3 (Φ_col z - u₀) < δ_stratum := lt_of_lt_of_le hu_B hδ_le_str
      have hlip_rad : |plTorusDist (Φ_col z) - r₂| < δ_rad :=
        lt_of_le_of_lt ((hLocal_str (Φ_col z) hu_str).2) (lt_of_lt_of_le hu_B hδ_le_rad)
      obtain ⟨hrad_lo, hrad_hi⟩ := abs_lt.mp hlip_rad
      have h_d1 : δ_rad ≤ r₂ - (57 / 128 - δ_col) := min_le_left _ _
      have h_d3 : δ_rad ≤ r₂ - r₁ := le_trans (min_le_right _ _) (min_le_right _ _)
      have hpl_gt_r₁ : r₁ < plTorusDist (Φ_col z) := by linarith
      have hpl_ge_col : 57 / 128 - δ_col ≤ plTorusDist (Φ_col z) := by linarith
      refine ⟨?_, ?_, ?_, hVmod_star z hz⟩
      · constructor
        · intro hz_W; linarith [hz_W.2.2]
        · intro h_nn
          exact ⟨hz_Vout, le_of_lt hpl_gt_r₁, by linarith⟩
      · rw [hInt_Wcore]
        constructor
        · rintro ⟨hz_W, hnot_int⟩
          have hle_r₂ : plTorusDist (Φ_col z) ≤ r₂ := hz_W.2.2
          have hnot_lt : ¬ (plTorusDist (Φ_col z) < r₂) :=
            fun hlt => hnot_int ⟨hz_Vout, hpl_gt_r₁, hlt⟩
          linarith
        · intro heq
          refine ⟨⟨hz_Vout, le_of_lt hpl_gt_r₁, by linarith⟩, ?_⟩
          rintro ⟨_, _, hlt⟩; linarith
      · intro hz_F
        have hz_col : z ∈ {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} :=
          ⟨hz_F.1, hpl_ge_col⟩
        rw [hCol_out] at hz_col
        obtain ⟨v, ⟨hv_s, _, hv_c⟩, hβ_v⟩ := hz_col
        have hv_w : v ∈ plTorusShell (7 / 16) (1 / 2) :=
          ⟨by linarith [hv_s.1], by linarith [hv_s.2]⟩
        have hφ_z : Φ_col z = v := by
          rw [← hβ_v]; exact hInv_βout v hv_w
        rw [hφ_z, hv_c]
    have hP_rad_mod : ∀ x : R3, cubeNorm3 x < δ_mod →
        (-1 : ℝ) * (plTorusDist (u₀ + P_inv x) - r₂) = ψ_rad x :=
      fun x hx => hP_rad_str x (lt_of_lt_of_le hx hδ_le_str)
    obtain ⟨L_cone, hChi, hCone⟩ :=
      hS3 hInjAff V_out O_sub V_mod Φ_col c r₁ r₂ R_box r₂ (-1) sgn δ_mod u₀
        K L_raw planes chambers sideOfSimp v₀ P_lin P_inv ψ_rad φ
        hR_pos hW_sub_box hp₀_W hδ_mod_pos rfl hu₀_1 hOpen_Vmod hp₀_Vmod
        hΦ_maps hΦ_inj hΦ_surj hHomog hVmod_props
        hP_left hP_right hP_norm hP_slice hP_rad_mod hφ_def hψ_homog
        hCh_face hK0_carr hRaw hSignPin
    refine ⟨L_cone, hChi, ?_⟩
    rcases hφ_cases with rfl | rfl | rfl
    · exact Or.inl hCone
    · exact Or.inr (Or.inl hCone)
    · exact Or.inr (Or.inr hCone)


theorem csus_cbu_cone_unfold_and_hemisphere_proj : csus_r0l_OctProjAndEquatorSpec →
    (∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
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
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y)))) →
    (∀ (S : List AnnTri3) (f : R3 → R3),
      IsOrientedTriSurf2 S →
      Set.InjOn f (annSurfCarrier S) →
      (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
      (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = f '' annSurfCarrier S ∧
       annBdryCarrier S' = f '' annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S)) →
    ∀ L_cone : List AnnTri3,
      (csus_cbu_IsConeLinkFor csus_cbu_phiSide L_cone ∨
       csus_cbu_IsConeLinkFor csus_cbu_phiOut L_cone ∨
       csus_cbu_IsConeLinkFor csus_cbu_phiIn L_cone) →
      ∃ T_cap : List AnnTri3,
        IsOrientedTriSurf2 T_cap ∧
        annSurfCarrier T_cap = {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 1} ∧
        annBdryCarrier T_cap = {x : R3 | x ∈ plCubeBdry 1 ∧ x 1 = 0} ∧
        annNegTwoChi T_cap = annNegTwoChi L_cone :=
by
  intro hOctSpec hCut hInjAff L_cone hCone
  have hsmul_mk : ∀ (s a b c : ℝ),
      s • BraidClosure.mkR3 a b c = BraidClosure.mkR3 (s * a) (s * b) (s * c) := by
    intro s a b c
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3]
  let mkLin3 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (R3 →ₗ[ℝ] R3) :=
    fun a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ =>
      { toFun := fun x =>
          BraidClosure.mkR3
            (a₀ * x 0 + b₀ * x 1 + c₀ * x 2)
            (a₁ * x 0 + b₁ * x 1 + c₁ * x 2)
            (a₂ * x 0 + b₂ * x 1 + c₂ * x 2)
        map_add' := fun x y => by
          ext i
          fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        map_smul' := fun r x => by
          ext i
          fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }
  let IsCreaseUnfold : (R3 → ℝ) → (R3 → ℝ) → R3 → (R3 → R3) → Prop :=
    fun φ₁ φ₂ n_cut Ψ =>
      (∃ Ψ_inv : R3 → R3, (∀ x : R3, Ψ_inv (Ψ x) = x) ∧ (∀ y : R3, Ψ (Ψ_inv y) = y)) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ x : R3, Ψ (s • x) = s • Ψ x) ∧
      (∃ L_le L_ge : R3 →ₗ[ℝ] R3,
        (∀ x : R3, inner ℝ n_cut x ≤ 0 → Ψ x = L_le x) ∧
        (∀ x : R3, 0 ≤ inner ℝ n_cut x → Ψ x = L_ge x)) ∧
      (∀ x : R3, φ₂ (Ψ x) = φ₁ x)
  have hMinDiff1 : ∀ u v : ℝ,
      min u v + max (u - v) 0 = u ∧ min u v + max (-(u - v)) 0 = v := by
    intro u v
    rcases le_total u v with huv | hvu
    · have hmin : min u v = u := min_eq_left huv
      have hmax1 : max (u - v) 0 = 0 := max_eq_right (by linarith)
      have hmax2 : max (-(u - v)) 0 = -(u - v) := max_eq_left (by linarith)
      rw [hmin, hmax1, hmax2]
      exact ⟨by ring, by ring⟩
    · have hmin : min u v = v := min_eq_right hvu
      have hmax1 : max (u - v) 0 = u - v := max_eq_left (by linarith)
      have hmax2 : max (-(u - v)) 0 = 0 := max_eq_right (by linarith)
      rw [hmin, hmax1, hmax2]
      exact ⟨by ring, by ring⟩
  have hMinDiff2 : ∀ d m : ℝ,
      (m + max d 0) - (m + max (-d) 0) = d ∧
      min (m + max d 0) (m + max (-d) 0) = m := by
    intro d m
    rcases le_total d 0 with hd | hd
    · have hmax1 : max d 0 = 0 := max_eq_right hd
      have hmax2 : max (-d) 0 = -d := max_eq_left (by linarith)
      rw [hmax1, hmax2, min_eq_left (by linarith : m + 0 ≤ m + -d)]
      exact ⟨by ring, by ring⟩
    · have hmax1 : max d 0 = d := max_eq_left hd
      have hmax2 : max (-d) 0 = 0 := max_eq_right (by linarith)
      rw [hmax1, hmax2, min_eq_right (by linarith : m + 0 ≤ m + d)]
      exact ⟨by ring, by ring⟩
  have hMaxDiff1 : ∀ u v : ℝ,
      max u v - max (-(u - v)) 0 = u ∧ max u v - max (u - v) 0 = v := by
    intro u v
    rcases le_total u v with huv | hvu
    · have hmax0 : max u v = v := max_eq_right huv
      have hmax1 : max (-(u - v)) 0 = -(u - v) := max_eq_left (by linarith)
      have hmax2 : max (u - v) 0 = 0 := max_eq_right (by linarith)
      rw [hmax0, hmax1, hmax2]
      exact ⟨by ring, by ring⟩
    · have hmax0 : max u v = u := max_eq_left hvu
      have hmax1 : max (-(u - v)) 0 = 0 := max_eq_right (by linarith)
      have hmax2 : max (u - v) 0 = u - v := max_eq_left (by linarith)
      rw [hmax0, hmax1, hmax2]
      exact ⟨by ring, by ring⟩
  have hMaxDiff2 : ∀ d M : ℝ,
      (M - max (-d) 0) - (M - max d 0) = d ∧
      max (M - max (-d) 0) (M - max d 0) = M := by
    intro d M
    rcases le_total d 0 with hd | hd
    · have hmax1 : max (-d) 0 = -d := max_eq_left (by linarith)
      have hmax2 : max d 0 = 0 := max_eq_right hd
      rw [hmax1, hmax2, max_eq_right (by linarith : M - -d ≤ M - 0)]
      exact ⟨by ring, by ring⟩
    · have hmax1 : max (-d) 0 = 0 := max_eq_right (by linarith)
      have hmax2 : max d 0 = d := max_eq_left hd
      rw [hmax1, hmax2, max_eq_left (by linarith : M - d ≤ M - 0)]
      exact ⟨by ring, by ring⟩
  let nSide : R3 := BraidClosure.mkR3 1 (-1) 0
  let nOct1 : R3 := BraidClosure.mkR3 0 1 (-1)
  let nRef1 : R3 := BraidClosure.mkR3 1 0 (-1)
  let psiSide : R3 → R3 := fun x => BraidClosure.mkR3 (x 0 - x 1) (min (x 0) (x 1)) (x 2)
  let psiOct1 : R3 → R3 := fun x => BraidClosure.mkR3 (x 0) (min (x 1) (x 2)) (x 1 - x 2)
  let psiRef1 : R3 → R3 := fun x => BraidClosure.mkR3 (max (x 0) (x 2)) (x 1) (x 0 - x 2)
  have hInnerSide : ∀ x : R3, inner ℝ nSide x = x 0 - x 1 := by
    intro x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [nSide, BraidClosure.mkR3]
    ring
  have hInnerOct1 : ∀ x : R3, inner ℝ nOct1 x = x 1 - x 2 := by
    intro x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [nOct1, BraidClosure.mkR3]
    ring
  have hInnerRef1 : ∀ x : R3, inner ℝ nRef1 x = x 0 - x 2 := by
    intro x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [nRef1, BraidClosure.mkR3]
    ring
  have hMapSide : IsCreaseUnfold csus_cbu_phiSide csus_cbu_phiHalf nSide psiSide := by
    refine ⟨⟨fun y => BraidClosure.mkR3 (y 1 + max (y 0) 0) (y 1 + max (-y 0) 0) (y 2), ?_, ?_⟩,
      ?_, ⟨mkLin3 1 (-1) 0 1 0 0 0 0 1, mkLin3 1 (-1) 0 0 1 0 0 0 1, ?_, ?_⟩, ?_⟩
    · intro x
      ext i
      fin_cases i
      · exact (hMinDiff1 (x 0) (x 1)).1
      · exact (hMinDiff1 (x 0) (x 1)).2
      · rfl
    · intro y
      ext i
      fin_cases i
      · exact (hMinDiff2 (y 0) (y 1)).1
      · exact (hMinDiff2 (y 0) (y 1)).2
      · rfl
    · intro s hs x
      have h0 : (s • x) 0 = s * x 0 := by simp
      have h1 : (s • x) 1 = s * x 1 := by simp
      have h2 : (s • x) 2 = s * x 2 := by simp
      dsimp only [psiSide]
      rw [hsmul_mk, h0, h1, h2,
          show s * x 0 - s * x 1 = s * (x 0 - x 1) by ring,
          (mul_min_of_nonneg (x 0) (x 1) hs).symm]
    · intro x hx
      rw [hInnerSide] at hx
      have hle : x 0 ≤ x 1 := by linarith
      change BraidClosure.mkR3 (x 0 - x 1) (min (x 0) (x 1)) (x 2) =
        BraidClosure.mkR3 (1 * x 0 + (-1) * x 1 + 0 * x 2)
          (1 * x 0 + 0 * x 1 + 0 * x 2) (0 * x 0 + 0 * x 1 + 1 * x 2)
      rw [min_eq_left hle,
          show 1 * x 0 + (-1) * x 1 + 0 * x 2 = x 0 - x 1 by ring,
          show 1 * x 0 + 0 * x 1 + 0 * x 2 = x 0 by ring,
          show 0 * x 0 + 0 * x 1 + 1 * x 2 = x 2 by ring]
    · intro x hx
      rw [hInnerSide] at hx
      have hge : x 1 ≤ x 0 := by linarith
      change BraidClosure.mkR3 (x 0 - x 1) (min (x 0) (x 1)) (x 2) =
        BraidClosure.mkR3 (1 * x 0 + (-1) * x 1 + 0 * x 2)
          (0 * x 0 + 1 * x 1 + 0 * x 2) (0 * x 0 + 0 * x 1 + 1 * x 2)
      rw [min_eq_right hge,
          show 1 * x 0 + (-1) * x 1 + 0 * x 2 = x 0 - x 1 by ring,
          show 0 * x 0 + 1 * x 1 + 0 * x 2 = x 1 by ring,
          show 0 * x 0 + 0 * x 1 + 1 * x 2 = x 2 by ring]
    · intro x
      rfl
  have hMapOct : IsCreaseUnfold csus_cbu_phiOut csus_cbu_phiSide nOct1 psiOct1 := by
    refine ⟨⟨fun y => BraidClosure.mkR3 (y 0) (y 1 + max (y 2) 0) (y 1 + max (-y 2) 0), ?_, ?_⟩,
      ?_, ⟨mkLin3 1 0 0 0 1 0 0 1 (-1), mkLin3 1 0 0 0 0 1 0 1 (-1), ?_, ?_⟩, ?_⟩
    · intro x
      ext i
      fin_cases i
      · rfl
      · exact (hMinDiff1 (x 1) (x 2)).1
      · exact (hMinDiff1 (x 1) (x 2)).2
    · intro y
      ext i
      fin_cases i
      · rfl
      · exact (hMinDiff2 (y 2) (y 1)).2
      · exact (hMinDiff2 (y 2) (y 1)).1
    · intro s hs x
      have h0 : (s • x) 0 = s * x 0 := by simp
      have h1 : (s • x) 1 = s * x 1 := by simp
      have h2 : (s • x) 2 = s * x 2 := by simp
      dsimp only [psiOct1]
      rw [hsmul_mk, h0, h1, h2,
          show s * x 1 - s * x 2 = s * (x 1 - x 2) by ring,
          (mul_min_of_nonneg (x 1) (x 2) hs).symm]
    · intro x hx
      rw [hInnerOct1] at hx
      have hle : x 1 ≤ x 2 := by linarith
      change BraidClosure.mkR3 (x 0) (min (x 1) (x 2)) (x 1 - x 2) =
        BraidClosure.mkR3 (1 * x 0 + 0 * x 1 + 0 * x 2)
          (0 * x 0 + 1 * x 1 + 0 * x 2) (0 * x 0 + 1 * x 1 + (-1) * x 2)
      rw [min_eq_left hle,
          show 1 * x 0 + 0 * x 1 + 0 * x 2 = x 0 by ring,
          show 0 * x 0 + 1 * x 1 + 0 * x 2 = x 1 by ring,
          show 0 * x 0 + 1 * x 1 + (-1) * x 2 = x 1 - x 2 by ring]
    · intro x hx
      rw [hInnerOct1] at hx
      have hge : x 2 ≤ x 1 := by linarith
      change BraidClosure.mkR3 (x 0) (min (x 1) (x 2)) (x 1 - x 2) =
        BraidClosure.mkR3 (1 * x 0 + 0 * x 1 + 0 * x 2)
          (0 * x 0 + 0 * x 1 + 1 * x 2) (0 * x 0 + 1 * x 1 + (-1) * x 2)
      rw [min_eq_right hge,
          show 1 * x 0 + 0 * x 1 + 0 * x 2 = x 0 by ring,
          show 0 * x 0 + 0 * x 1 + 1 * x 2 = x 2 by ring,
          show 0 * x 0 + 1 * x 1 + (-1) * x 2 = x 1 - x 2 by ring]
    · intro x
      rfl
  have hMapRef : IsCreaseUnfold csus_cbu_phiIn csus_cbu_phiSide nRef1 psiRef1 := by
    refine ⟨⟨fun y => BraidClosure.mkR3 (y 0 - max (-y 2) 0) (y 1) (y 0 - max (y 2) 0), ?_, ?_⟩,
      ?_, ⟨mkLin3 0 0 1 0 1 0 1 0 (-1), mkLin3 1 0 0 0 1 0 1 0 (-1), ?_, ?_⟩, ?_⟩
    · intro x
      ext i
      fin_cases i
      · exact (hMaxDiff1 (x 0) (x 2)).1
      · rfl
      · exact (hMaxDiff1 (x 0) (x 2)).2
    · intro y
      ext i
      fin_cases i
      · exact (hMaxDiff2 (y 2) (y 0)).2
      · rfl
      · exact (hMaxDiff2 (y 2) (y 0)).1
    · intro s hs x
      have h0 : (s • x) 0 = s * x 0 := by simp
      have h1 : (s • x) 1 = s * x 1 := by simp
      have h2 : (s • x) 2 = s * x 2 := by simp
      dsimp only [psiRef1]
      rw [hsmul_mk, h0, h1, h2,
          show s * x 0 - s * x 2 = s * (x 0 - x 2) by ring,
          (mul_max_of_nonneg (x 0) (x 2) hs).symm]
    · intro x hx
      rw [hInnerRef1] at hx
      have hle : x 0 ≤ x 2 := by linarith
      change BraidClosure.mkR3 (max (x 0) (x 2)) (x 1) (x 0 - x 2) =
        BraidClosure.mkR3 (0 * x 0 + 0 * x 1 + 1 * x 2)
          (0 * x 0 + 1 * x 1 + 0 * x 2) (1 * x 0 + 0 * x 1 + (-1) * x 2)
      rw [max_eq_right hle,
          show 0 * x 0 + 0 * x 1 + 1 * x 2 = x 2 by ring,
          show 0 * x 0 + 1 * x 1 + 0 * x 2 = x 1 by ring,
          show 1 * x 0 + 0 * x 1 + (-1) * x 2 = x 0 - x 2 by ring]
    · intro x hx
      rw [hInnerRef1] at hx
      have hge : x 2 ≤ x 0 := by linarith
      change BraidClosure.mkR3 (max (x 0) (x 2)) (x 1) (x 0 - x 2) =
        BraidClosure.mkR3 (1 * x 0 + 0 * x 1 + 0 * x 2)
          (0 * x 0 + 1 * x 1 + 0 * x 2) (1 * x 0 + 0 * x 1 + (-1) * x 2)
      rw [max_eq_left hge,
          show 1 * x 0 + 0 * x 1 + 0 * x 2 = x 0 by ring,
          show 0 * x 0 + 1 * x 1 + 0 * x 2 = x 1 by ring,
          show 1 * x 0 + 0 * x 1 + (-1) * x 2 = x 0 - x 2 by ring]
    · intro x
      rfl
  have hUnfoldStep : ∀ (φ₁ φ₂ : R3 → ℝ) (n_cut : R3) (Ψ : R3 → R3) (S : List AnnTri3),
      IsCreaseUnfold φ₁ φ₂ n_cut Ψ →
      csus_cbu_IsConeLinkFor φ₁ S →
      ∃ S' : List AnnTri3,
        csus_cbu_IsConeLinkFor φ₂ S' ∧
        annNegTwoChi S' = annNegTwoChi S := by
    intro φ₁ φ₂ n_cut Ψ S hMap hLink
    rcases hMap with ⟨⟨Ψ_inv, hLeft, hRight⟩, hHom, ⟨L_le, L_ge, hLe, hGe⟩, hPhi⟩
    rcases hLink with ⟨hOri, hZero, hRay, hNonneg, hBdry0, hSurj⟩
    have hInj : Function.Injective Ψ := Function.LeftInverse.injective hLeft
    have hPsi0 : Ψ 0 = 0 := by
      calc Ψ 0 = Ψ ((0 : ℝ) • (0 : R3)) := by rw [zero_smul]
        _ = (0 : ℝ) • Ψ 0 := hHom 0 le_rfl 0
        _ = 0 := zero_smul ℝ (Ψ 0)
    obtain ⟨_, hOri_cut, hCarr_cut, hBdry_cut, hChi_cut, _, hSide_cut⟩ :=
      hCut [(n_cut, (0 : ℝ))] S hOri
    let S_cut := cutSurfByPlanes [(n_cut, (0 : ℝ))] S
    have hAff_cut : ∀ t' ∈ S_cut, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ A (annTriSet t') := by
      intro t' ht'
      rcases hSide_cut t' ht' (n_cut, (0 : ℝ)) (List.mem_singleton.mpr rfl) with hle_t | hge_t
      · refine ⟨L_le.toAffineMap, ?_⟩
        intro y hy
        change Ψ y = L_le.toAffineMap y
        simp only [LinearMap.coe_toAffineMap]
        exact hLe y (hle_t y hy)
      · refine ⟨L_ge.toAffineMap, ?_⟩
        intro y hy
        change Ψ y = L_ge.toAffineMap y
        simp only [LinearMap.coe_toAffineMap]
        exact hGe y (hge_t y hy)
    obtain ⟨hOri', hCarr', hBdry', hChi'⟩ :=
      hInjAff S_cut Ψ hOri_cut hInj.injOn hAff_cut
    let S' := S_cut.map (fun t => (Ψ t.1, Ψ t.2.1, Ψ t.2.2))
    have hCarr_eq : annSurfCarrier S' = Ψ '' annSurfCarrier S :=
      hCarr'.trans (by rw [hCarr_cut])
    have hBdry_eq : annBdryCarrier S' = Ψ '' annBdryCarrier S :=
      hBdry'.trans (by rw [hBdry_cut])
    refine ⟨S', ⟨hOri', ?_, ?_, ?_, ?_, ?_⟩, hChi'.trans hChi_cut⟩
    · rw [hCarr_eq]
      rintro ⟨x, hx, hx0⟩
      have hx_eq : x = 0 := hInj (hx0.trans hPsi0.symm)
      exact hZero (hx_eq ▸ hx)
    · rw [hCarr_eq]
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ s hs hEq
      have hPsi_eq : Ψ x₂ = Ψ (s • x₁) := by
        rw [hEq, hHom s (le_of_lt hs) x₁]
      have hx_eq : x₁ = x₂ := hRay x₁ hx₁ x₂ hx₂ s hs (hInj hPsi_eq)
      rw [hx_eq]
    · rw [hCarr_eq]
      rintro _ ⟨x, hx, rfl⟩
      rw [hPhi x]
      exact hNonneg x hx
    · rw [hBdry_eq]
      rintro _ ⟨x, hx, rfl⟩
      rw [hPhi x]
      exact hBdry0 x hx
    · intro d hd
      let d₀ : R3 := Ψ_inv d
      have hd₀_pos : 0 < φ₁ d₀ := by
        dsimp only [d₀]
        rw [← hPhi (Ψ_inv d), hRight d]
        exact hd
      obtain ⟨s, hs, hsd₀⟩ := hSurj d₀ hd₀_pos
      refine ⟨s, hs, ?_⟩
      rw [hCarr_eq]
      refine ⟨s • d₀, hsd₀, ?_⟩
      dsimp only [d₀]
      rw [hHom s (le_of_lt hs) (Ψ_inv d), hRight d]
  obtain ⟨S_half, hHalf, hChi_half⟩ :
      ∃ S_half : List AnnTri3,
        csus_cbu_IsConeLinkFor csus_cbu_phiHalf S_half ∧
        annNegTwoChi S_half = annNegTwoChi L_cone := by
    rcases hCone with hSide | hOut | hIn
    · exact hUnfoldStep csus_cbu_phiSide csus_cbu_phiHalf nSide psiSide L_cone hMapSide hSide
    · obtain ⟨S_side, hSide, hChi1⟩ :=
        hUnfoldStep csus_cbu_phiOut csus_cbu_phiSide nOct1 psiOct1 L_cone hMapOct hOut
      obtain ⟨S_half, hHalf, hChi2⟩ :=
        hUnfoldStep csus_cbu_phiSide csus_cbu_phiHalf nSide psiSide S_side hMapSide hSide
      exact ⟨S_half, hHalf, hChi2.trans hChi1⟩
    · obtain ⟨S_side, hSide, hChi1⟩ :=
        hUnfoldStep csus_cbu_phiIn csus_cbu_phiSide nRef1 psiRef1 L_cone hMapRef hIn
      obtain ⟨S_half, hHalf, hChi2⟩ :=
        hUnfoldStep csus_cbu_phiSide csus_cbu_phiHalf nSide psiSide S_side hMapSide hSide
      exact ⟨S_half, hHalf, hChi2.trans hChi1⟩
  have hBdrySub : ∀ K : List AnnTri3, annBdryCarrier K ⊆ annSurfCarrier K := by
    rintro K y ⟨e, he_bdry, hy_seg⟩
    have he_dir : e ∈ annDirEdges K := List.mem_of_mem_filter he_bdry
    rw [annDirEdges, List.mem_flatMap] at he_dir
    rcases he_dir with ⟨t, ht_mem, he_tri⟩
    refine ⟨t, ht_mem, ?_⟩
    unfold annTriSet
    let V : Set R3 := {t.1, t.2.1, t.2.2}
    have h1 : t.1 ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have h2 : t.2.1 ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have h3 : t.2.2 ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hConv : Convex ℝ (convexHull ℝ V) := convex_convexHull ℝ V
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_tri
    rcases he_tri with rfl | rfl | rfl
    · exact hConv.segment_subset h1 h2 hy_seg
    · exact hConv.segment_subset h2 h3 hy_seg
    · exact hConv.segment_subset h3 h1 hy_seg
  have hNorm_nonneg : ∀ z : R3, 0 ≤ cubeNorm3 z := by
    intro z
    unfold cubeNorm3
    exact le_trans (abs_nonneg (z 0)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hNorm_smul : ∀ (s : ℝ), 0 ≤ s → ∀ x : R3, cubeNorm3 (s • x) = s * cubeNorm3 x := by
    intro s hs x
    have h0 : |(s • x) 0| = s * |x 0| := by simp [abs_mul, abs_of_nonneg hs]
    have h1 : |(s • x) 1| = s * |x 1| := by simp [abs_mul, abs_of_nonneg hs]
    have h2 : |(s • x) 2| = s * |x 2| := by simp [abs_mul, abs_of_nonneg hs]
    unfold cubeNorm3
    rw [h0, h1, h2, ← mul_max_of_nonneg (|x 0|) (|x 1|) hs,
        ← mul_max_of_nonneg (max (|x 0|) (|x 1|)) (|x 2|) hs]
  have hNorm_bdry : ∀ x ∈ plCubeBdry 1, cubeNorm3 x = 1 := by
    rintro x ⟨hx_cl, hx_not_op⟩
    refine le_antisymm ?_ ?_
    · unfold cubeNorm3
      exact max_le (max_le (hx_cl 0) (hx_cl 1)) (hx_cl 2)
    · have hex : ∃ i : Fin 3, 1 ≤ |x i| := by
        by_contra h_all
        push_neg at h_all
        exact hx_not_op h_all
      rcases hex with ⟨i, hi⟩
      unfold cubeNorm3
      fin_cases i
      · exact le_trans hi (le_trans (le_max_left _ _) (le_max_left _ _))
      · exact le_trans hi (le_trans (le_max_right _ _) (le_max_left _ _))
      · exact le_trans hi (le_max_right _ _)
  rcases hHalf with ⟨hOri_h, hZero_h, hRay_h, hNonneg_h, hBdry0_h, hSurj_h⟩
  obtain ⟨_, hOri_oct, hCarr_oct, hBdry_oct, hChi_oct, _, hPlanes_oct⟩ :=
    hCut (csus_r0l_octPlanes 0) S_half hOri_h
  let S_oct := cutSurfByPlanes (csus_r0l_octPlanes 0) S_half
  have hZero_oct : (0 : R3) ∉ annSurfCarrier S_oct := by
    rw [hCarr_oct]
    exact hZero_h
  have hRay_oct : ∀ y₁ ∈ annSurfCarrier S_oct, ∀ y₂ ∈ annSurfCarrier S_oct, ∀ s : ℝ,
      0 < s → y₂ - 0 = s • (y₁ - 0) → y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ s hs hEq
    rw [hCarr_oct] at hy₁ hy₂
    rw [sub_zero, sub_zero] at hEq
    exact hRay_h y₁ hy₁ y₂ hy₂ s hs hEq
  obtain ⟨hOri_cap, hCarr_cap, hSub_bdry, hBdry_cap, hChi_cap⟩ :=
    hOctSpec.1 S_oct 0 hOri_oct hZero_oct hRay_oct hPlanes_oct
  let g := csus_r0l_cubeUnitProj 0
  let T_cap := S_oct.map (fun t => (g t.1, g t.2.1, g t.2.2))
  have hg_eq : ∀ z : R3, g z = (cubeNorm3 z)⁻¹ • z := by
    intro z
    dsimp [g, csus_r0l_cubeUnitProj]
    rw [sub_zero]
  have hg_coord1 : ∀ z : R3, (g z) 1 = (cubeNorm3 z)⁻¹ * z 1 := by
    intro z
    rw [hg_eq z]
    simp
  have hOpen_sub : {x : R3 | x ∈ plCubeBdry 1 ∧ 0 < x 1} ⊆ annSurfCarrier T_cap := by
    rintro x ⟨hx_bdry, hx_pos⟩
    have hphi_pos : 0 < csus_cbu_phiHalf x := hx_pos
    obtain ⟨s, hs, hsx⟩ := hSurj_h x hphi_pos
    have hnorm_sx : cubeNorm3 (s • x) = s := by
      rw [hNorm_smul s (le_of_lt hs) x, hNorm_bdry x hx_bdry, mul_one]
    have hg_sx : g (s • x) = x := by
      rw [hg_eq (s • x), hnorm_sx, ← mul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul]
    change x ∈ annSurfCarrier T_cap
    rw [hCarr_cap, hCarr_oct]
    exact ⟨s • x, hsx, hg_sx⟩
  have hSurf_sub : annSurfCarrier T_cap ⊆ {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 1} := by
    intro y hy
    refine ⟨hSub_bdry hy, ?_⟩
    have hy' : y ∈ g '' annSurfCarrier S_half := by
      rwa [hCarr_cap, hCarr_oct] at hy
    rcases hy' with ⟨z, hz, rfl⟩
    rw [hg_coord1 z]
    exact mul_nonneg (inv_nonneg.mpr (hNorm_nonneg z)) (hNonneg_h z hz)
  have hEq_sub : annBdryCarrier T_cap ⊆ {x : R3 | x ∈ plCubeBdry 1 ∧ x 1 = 0} := by
    intro y hy
    refine ⟨hSub_bdry (hBdrySub T_cap hy), ?_⟩
    have hy' : y ∈ g '' annBdryCarrier S_half := by
      rwa [hBdry_cap, hBdry_oct] at hy
    rcases hy' with ⟨z, hz, rfl⟩
    rw [hg_coord1 z]
    have hz1 : z 1 = 0 := hBdry0_h z hz
    rw [hz1, mul_zero]
  obtain ⟨hCarr_final, hBdry_final⟩ := hOctSpec.2 T_cap hOri_cap hOpen_sub hSurf_sub hEq_sub
  exact ⟨T_cap, hOri_cap, hCarr_final, hBdry_final, hChi_cap.trans (hChi_oct.trans hChi_half)⟩


theorem csus_r0l_collar_bdry_unfold_hemisphere_cap : PAOrientedToolkitProp →
    csus_r0l_OctProjAndEquatorSpec →
    (∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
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
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y)))) →
    (∀ (S : List AnnTri3) (f : R3 → R3),
      IsOrientedTriSurf2 S →
      Set.InjOn f (annSurfCarrier S) →
      (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
      (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = f '' annSurfCarrier S ∧
       annBdryCarrier S' = f '' annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S)) →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3) (planes : List (R3 × ℝ))
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
      (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ)
      (v₀ : Fin (arrBuildCombMan3 planes R_box chambers).n) (sgn : ℝ) (L_raw : List AnnTri3),
      (σ_ori = 1 ∨ σ_ori = -1) →
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} =
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} →
      {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_arr_IsTrimmedCoreSurf V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
        R_box cells_βin cells_βout K K_fcore →
      csus_arr_IsFlagSd1Base V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
        cells_βin cells_βout K K_fcore planes chambers V_S₀ →
      ({y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} ⊆
        compCoreShell V_out O_sub Φ_col r₁ r₂) →
      csus_tsl_IsCoherentSideSpec V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ K
        planes chambers V_S₀ sideOfSimp →
      v₀ ∈ V_S₀ →
      (sgn = 1 ∨ sgn = -1) →
      csus_r0l_IsRawHalfLinkSpec V_out O_sub Φ_col r₁ r₂ R_box K
        planes chambers sideOfSimp v₀ sgn L_raw →
      (plTorusDist (Φ_col ((arrBuildCombMan3 planes R_box chambers).pos v₀)) = r₁ ∨
       plTorusDist (Φ_col ((arrBuildCombMan3 planes R_box chambers).pos v₀)) = r₂) →
      (letI := Classical.propDecidable
       let K₀ := arrBuildCombMan3 planes R_box chambers
       let D_tets := (K₀.tets.filter
         (fun t => decide (v₀ ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn))).toFinset
       let D_verts := (Finset.univ : Finset (Fin K₀.n)).filter
         (fun w => w ≠ v₀ ∧ ∃ t ∈ D_tets, w ∈ tetFinset t)
       let D_edges := (Finset.univ : Finset (Finset (Fin K₀.n))).filter
         (fun e => e.card = 2 ∧ v₀ ∉ e ∧ ∃ t ∈ D_tets, e ⊆ tetFinset t)
       ∃ T_cap : List AnnTri3,
         IsOrientedTriSurf2 T_cap ∧
         annSurfCarrier T_cap = {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 1} ∧
         annBdryCarrier T_cap = {x : R3 | x ∈ plCubeBdry 1 ∧ x 1 = 0} ∧
         annNegTwoChi T_cap = (-2 : ℤ) * ((D_verts.card : ℤ) - (D_edges.card : ℤ) + (D_tets.card : ℤ))) :=
by
  intro hTK hOctSpec hCut hInjAff
    V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
    cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp v₀ sgn L_raw
    hσ_ori hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
    hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
    hc hδ_pos hδ_le hCol_out hCol_in
    hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hTrim hFlag hF_sub_W hSideSpec hv₀ hsgn hRaw hr_bdry
  obtain ⟨_, _, _, _, _, _,
      _, _, _, _, _,
      _, _, _, _, _,
      _, hVS0_mem, _⟩ := id hFlag
  let p₀ : R3 := (arrBuildCombMan3 planes R_box chambers).pos v₀
  let u₀ : R3 := Φ_col p₀
  have hp₀_K : p₀ ∈ annSurfCarrier K := ((hVS0_mem v₀).mp hv₀).1
  have hu₀_props : 0 ≤ u₀ 0 ∧ u₀ 1 = c ∧ plTorusDist u₀ ≤ 1 / 2 := by
    rcases hr_bdry with hr₁ | hr₂
    · have hp₀_in : p₀ ∈ {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} :=
        ⟨hp₀_K, by change plTorusDist u₀ ≤ _; linarith⟩
      rw [hCol_in] at hp₀_in
      rcases hp₀_in with ⟨v, ⟨⟨hv_lo, hv_hi⟩, hv0, hv1⟩, hβv⟩
      have hv_sh : v ∈ plTorusShell (1 / 4) (5 / 16) := ⟨by linarith, by linarith⟩
      have hu₀_eq : u₀ = v := by
        change Φ_col p₀ = v
        rw [← hβv]
        exact hInv_βin v hv_sh
      rw [hu₀_eq]
      exact ⟨hv0, hv1, by linarith⟩
    · have hp₀_out : p₀ ∈ {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} :=
        ⟨hp₀_K, by change _ ≤ plTorusDist u₀; linarith⟩
      rw [hCol_out] at hp₀_out
      rcases hp₀_out with ⟨u, ⟨⟨hu_lo, hu_hi⟩, hu0, hu1⟩, hβu⟩
      have hu_sh : u ∈ plTorusShell (7 / 16) (1 / 2) := ⟨by linarith, by linarith⟩
      have hu₀_eq : u₀ = u := by
        change Φ_col p₀ = u
        rw [← hβu]
        exact hInv_βout u hu_sh
      rw [hu₀_eq]
      exact ⟨hu0, hu1, by linarith⟩
  rcases hu₀_props with ⟨hu₀_nonneg, hu₀_1, hu₀_dist⟩
  have hu₀_0 : 3 / 2 ≤ u₀ 0 := by
    have hrad : |max (|u₀ 0|) (|u₀ 1|) - 2| ≤ 1 / 2 :=
      le_trans (le_max_left (|max (|u₀ 0|) (|u₀ 1|) - 2|) (|u₀ 2|)) hu₀_dist
    have hmax_lo : 3 / 2 ≤ max (|u₀ 0|) (|u₀ 1|) := by
      linarith [(abs_le.mp hrad).1]
    have hc_abs : |u₀ 1| < 1 / 64 := by
      rw [hu₀_1]
      exact abs_lt.mpr ⟨hc.1, hc.2⟩
    rcases le_max_iff.mp hmax_lo with h0 | h1
    · rwa [abs_of_nonneg hu₀_nonneg] at h0
    · linarith
  have hSignPin :=
    csus_cbu_collar_tet_sign_and_face
      arrangement_face_poset_barycenters_and_carrier_bij
      V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
      cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp v₀ sgn
      hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hFlag hSideSpec hv₀ hsgn hu₀_0 hr_bdry
  obtain ⟨L_cone, hChi_cone, hCone⟩ :=
    csus_cbu_collar_pullback_to_cone_link
      hTK hInjAff
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
      cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp v₀ sgn L_raw
      hσ_ori hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
      hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
      hc hδ_pos hδ_le hCol_out hCol_in
      hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hTrim hFlag hF_sub_W hv₀ hsgn hRaw hr_bdry hSignPin
  obtain ⟨T_cap, hOri_cap, hCarr_cap, hBdry_cap, hChi_cap⟩ :=
    csus_cbu_cone_unfold_and_hemisphere_proj
      hOctSpec hCut hInjAff L_cone hCone
  obtain ⟨_, _, hChi_raw, _⟩ := id hRaw
  exact ⟨T_cap, hOri_cap, hCarr_cap, hBdry_cap, hChi_cap.trans (hChi_cone.trans hChi_raw)⟩


theorem csus_tsl_rank0_link_hemisphere_surf : PAOpenAndSubPartitionProp →
    PAOrientedToolkitProp →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    (∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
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
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y)))) →
    (∀ (S : List AnnTri3) (f : R3 → R3),
      IsOrientedTriSurf2 S →
      Set.InjOn f (annSurfCarrier S) →
      (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
      (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = f '' annSurfCarrier S ∧
       annBdryCarrier S' = f '' annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S)) →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3) (planes : List (R3 × ℝ))
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
      (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ),
      (σ_ori = 1 ∨ σ_ori = -1) →
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} =
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} →
      {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_arr_IsTrimmedCoreSurf V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
        R_box cells_βin cells_βout K K_fcore →
      csus_arr_IsFlagSd1Base V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
        cells_βin cells_βout K K_fcore planes chambers V_S₀ →
      ({y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} ⊆
        compCoreShell V_out O_sub Φ_col r₁ r₂) →
      (∀ p ∈ {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂},
        r₁ < plTorusDist (Φ_col p) →
        plTorusDist (Φ_col p) < r₂ →
        ∀ ε : ℝ, 0 < ε →
          ∃ (ρ : ℝ) (V_γ : List R3) (α_hat α_hat_inv : R3 → R3) (ε_p : ℝ)
            (V_p U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
            csus_tsl_IsInteriorConeChart (compCoreShell V_out O_sub Φ_col r₁ r₂)
              {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
              σ_ori Φ_col r₁ r₂ K_fcore p ε
              ρ V_γ α_hat α_hat_inv ε_p V_p U_pos U_neg y_pos y_neg H_pos H_neg) →
      (∀ p ∈ {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂},
        (plTorusDist (Φ_col p) ≤ csus_rB r₁' δ_col ∨ csus_rC r₂' δ_col ≤ plTorusDist (Φ_col p)) →
        ∀ ε : ℝ, 0 < ε →
          ∃ (V_p O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
            csus_tsl_IsCollarHalfChart (compCoreShell V_out O_sub Φ_col r₁ r₂)
              {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
              σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ K_fcore p ε
              V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg) →
      csus_tsl_IsCoherentSideSpec V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ K
        planes chambers V_S₀ sideOfSimp →
      ∀ v₀ ∈ V_S₀, arrRank planes (arrVertOf planes R_box chambers v₀) = 0 →
        ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
          letI := Classical.propDecidable
          let K₀ := arrBuildCombMan3 planes R_box chambers
          let D_tets := (K₀.tets.filter
            (fun t => decide (v₀ ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn))).toFinset
          let D_verts := (Finset.univ : Finset (Fin K₀.n)).filter
            (fun w => w ≠ v₀ ∧ ∃ t ∈ D_tets, w ∈ tetFinset t)
          let D_edges := (Finset.univ : Finset (Finset (Fin K₀.n))).filter
            (fun e => e.card = 2 ∧ v₀ ∉ e ∧ ∃ t ∈ D_tets, e ⊆ tetFinset t)
          ∃ T_cap : List AnnTri3,
            IsOrientedTriSurf2 T_cap ∧
            annSurfCarrier T_cap = {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 1} ∧
            annBdryCarrier T_cap = {x : R3 | x ∈ plCubeBdry 1 ∧ x 1 = 0} ∧
            annNegTwoChi T_cap = (-2 : ℤ) * ((D_verts.card : ℤ) - (D_edges.card : ℤ) + (D_tets.card : ℤ)) :=
by
  intro _hPAOpen hTK hArr hCut hInjAff
    V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
    cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp
    hσ_ori hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
    hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
    hc hδ_pos hδ_le hCol_out hCol_in
    hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hTrim hFlag hF_sub_W hIntCone hColCharts hSideSpec
    v₀ hv₀ hrk0 sgn hsgn
  have hOctSpec : csus_r0l_OctProjAndEquatorSpec := csus_r0l_octant_proj_and_equator_bdry
  obtain ⟨L_raw, hRaw⟩ :=
    csus_r0l_raw_half_link_surf_and_chi hTK hArr
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
      cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp
      hσ_ori hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
      hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
      hc hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hTrim hFlag hF_sub_W hIntCone hColCharts hSideSpec
      v₀ hv₀ hrk0 sgn hsgn
  obtain ⟨_, _, _, _, _, _,
      _, _, _, _, _,
      _, _, _, _, _,
      _, hVS0_mem, _⟩ := id hFlag
  have hp₀ : (arrBuildCombMan3 planes R_box chambers).pos v₀ ∈
      {y : R3 | y ∈ annSurfCarrier K ∧
        r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} :=
    (hVS0_mem v₀).mp hv₀
  rcases lt_or_eq_of_le hp₀.2.1 with hr_gt | hr_eq1
  · rcases lt_or_eq_of_le hp₀.2.2 with hr_lt | hr_eq2
    · exact csus_r0l_interior_cone_hemisphere_cap hOctSpec hArr hCut hInjAff
        V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
        cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp
        v₀ sgn L_raw hv₀ hsgn hFlag hIntCone hSideSpec hRaw hr_gt hr_lt
    · exact csus_r0l_collar_bdry_unfold_hemisphere_cap hTK hOctSpec hCut hInjAff
        V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
        cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp
        v₀ sgn L_raw
        hσ_ori hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
        hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
        hc hδ_pos hδ_le hCol_out hCol_in
        hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
        hTrim hFlag hF_sub_W hSideSpec hv₀ hsgn hRaw (Or.inr hr_eq2)
  · exact csus_r0l_collar_bdry_unfold_hemisphere_cap hTK hOctSpec hCut hInjAff
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
      cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp
      v₀ sgn L_raw
      hσ_ori hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
      hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
      hc hδ_pos hδ_le hCol_out hCol_in
      hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hTrim hFlag hF_sub_W hSideSpec hv₀ hsgn hRaw (Or.inl hr_eq1.symm)


theorem csus_arr_two_sided_links_and_collar_margin : PAOpenAndSubPartitionProp →
    PAOrientedToolkitProp →
    csus_CubeConeChartProp →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    (∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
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
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y)))) →
    (∀ (S : List AnnTri3) (f : R3 → R3),
      IsOrientedTriSurf2 S →
      Set.InjOn f (annSurfCarrier S) →
      (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
      (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = f '' annSurfCarrier S ∧
       annBdryCarrier S' = f '' annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S)) →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3) (planes : List (R3 × ℝ))
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n)),
      (σ_ori = 1 ∨ σ_ori = -1) →
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} =
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} →
      {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_arr_IsTrimmedCoreSurf V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
        R_box cells_βin cells_βout K K_fcore →
      csus_arr_IsFlagSd1Base V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
        cells_βin cells_βout K K_fcore planes chambers V_S₀ →
      ∃ (η₀ : ℝ) (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ),
        csus_arr_IsTwoSidedLinkBase V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ K
          planes chambers V_S₀ sideOfSimp :=
by
  intro hPAOpen hTK hCone hArr hCut hInjAff
    V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
    cells_βin cells_βout K K_fcore planes chambers V_S₀
    hσ_ori hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
    hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
    hc hδ_pos hδ_le hCol_out hCol_in
    hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hTrim hFlag
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core := {y : R3 | y ∈ annSurfCarrier K ∧
    r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  obtain ⟨_, _, hComp_W, _, hInt_W,
      _, _, _, _, _,
      _, hPre_F, _, _, hCarr_Kf, _, _, hTriProps_Kf⟩ := id hTrim
  have hF_sub_W : F_core ⊆ W_core := by
    have hClosed_Cont : ∀ L : List AnnTri3,
        (∀ t ∈ L, ∃ g_r : R3 →ᵃ[ℝ] ℝ,
          Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r (annTriSet t)) →
        IsClosed (annSurfCarrier L) ∧
        ContinuousOn (fun y => plTorusDist (Φ_col y)) (annSurfCarrier L) := by
      intro L
      induction L with
      | nil =>
        intro _
        have hEmp : annSurfCarrier [] = ∅ := by
          ext y
          simp [annSurfCarrier]
        rw [hEmp]
        exact ⟨isClosed_empty, continuousOn_empty _⟩
      | cons t ts ih =>
        intro hL
        have hCons : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
          ext y
          simp [annSurfCarrier, or_and_right, exists_or]
        have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite := by simp
        have hComp_t : IsCompact (convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)) :=
          Set.Finite.isCompact_convexHull ℝ hFin
        have hCl_t : IsClosed (annTriSet t) := hComp_t.isClosed
        obtain ⟨g_r, hg_r⟩ := hL t List.mem_cons_self
        have hCont_t : ContinuousOn (fun y => plTorusDist (Φ_col y)) (annTriSet t) :=
          g_r.continuous_of_finiteDimensional.continuousOn.congr hg_r
        obtain ⟨hCl_ts, hCont_ts⟩ := ih (fun t' ht' => hL t' (List.mem_cons_of_mem t ht'))
        rw [hCons]
        exact ⟨hCl_t.union hCl_ts, hCont_t.union_of_isClosed hCont_ts hCl_t hCl_ts⟩
    obtain ⟨hClosed_F, hCont_g⟩ :=
      hClosed_Cont K_fcore (fun t ht => (hTriProps_Kf t ht).2.1)
    rw [hCarr_Kf] at hClosed_F hCont_g
    let A : Set R3 := F_core ∩ W_core
    let F_mid : Set R3 := F_core ∩
      (fun y => plTorusDist (Φ_col y)) ⁻¹' Set.Icc (39 / 128 + δ_col) (57 / 128 - δ_col)
    let B : Set R3 := F_mid \ interior W_core
    have hClosed_A : IsClosed A := hClosed_F.inter hComp_W.isClosed
    have hClosed_Fmid : IsClosed F_mid :=
      hCont_g.preimage_isClosed_of_isClosed hClosed_F isClosed_Icc
    have hClosed_B : IsClosed B := hClosed_Fmid.sdiff isOpen_interior
    have hCover : F_core ⊆ A ∪ B := by
      intro y hy
      by_cases hyW : y ∈ W_core
      · exact Or.inl ⟨hy, hyW⟩
      · refine Or.inr ⟨⟨hy, ?_, ?_⟩, fun hyInt => hyW (interior_subset hyInt)⟩
        · by_contra hlt
          have hy_in : y ∈ {z : R3 | z ∈ annSurfCarrier K ∧
              plTorusDist (Φ_col z) ≤ 39 / 128 + δ_col} := ⟨hy.1, le_of_lt (not_le.mp hlt)⟩
          rw [hCol_in] at hy_in
          rcases hy_in with ⟨v, ⟨⟨hv_lo, hv_hi⟩, _, _⟩, rfl⟩
          have hv_sh : v ∈ plTorusShell (1 / 4) (5 / 16) := ⟨by linarith, by linarith⟩
          exact hyW ⟨hMaps_βin hv_sh, hy.2.1, hy.2.2⟩
        · by_contra hgt
          have hy_out : y ∈ {z : R3 | z ∈ annSurfCarrier K ∧
              57 / 128 - δ_col ≤ plTorusDist (Φ_col z)} := ⟨hy.1, le_of_lt (not_le.mp hgt)⟩
          rw [hCol_out] at hy_out
          rcases hy_out with ⟨u, ⟨⟨hu_lo, hu_hi⟩, _, _⟩, rfl⟩
          have hu_sh : u ∈ plTorusShell (7 / 16) (1 / 2) := ⟨by linarith, by linarith⟩
          exact hyW ⟨hMaps_βout hu_sh, hy.2.1, hy.2.2⟩
    have hDisj_AB : F_core ∩ (A ∩ B) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro _ ⟨_, hyW⟩ ⟨⟨_, hy_lo, hy_hi⟩, hy_nint⟩
      apply hy_nint
      rw [hInt_W]
      exact ⟨hyW.1, by linarith, by linarith⟩
    have hCases : F_core ⊆ A ∨ F_core ⊆ B :=
      (isPreconnected_iff_subset_of_disjoint_closed.mp hPre_F) A B
        hClosed_A hClosed_B hCover hDisj_AB
    let v₀ : R3 := BraidClosure.mkR3 (2 + r₁) c 0
    have hv₀_0 : v₀ 0 = 2 + r₁ := by simp [v₀, BraidClosure.mkR3]
    have hv₀_1 : v₀ 1 = c := by simp [v₀, BraidClosure.mkR3]
    have hv₀_2 : v₀ 2 = 0 := by simp [v₀, BraidClosure.mkR3]
    have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc.1, hc.2⟩
    have hv₀_dist : plTorusDist v₀ = r₁ := by
      unfold plTorusDist
      rw [hv₀_0, hv₀_1, hv₀_2]
      have h0_abs : |2 + r₁| = 2 + r₁ := abs_of_pos (by linarith)
      rw [h0_abs, abs_zero]
      have hmax1 : max (2 + r₁) (|c|) = 2 + r₁ := max_eq_left (by linarith)
      rw [hmax1]
      have hsub : (2 + r₁) - 2 = r₁ := by ring
      rw [hsub, abs_of_pos (by linarith), max_eq_left (by linarith)]
    have hv₀_sh1 : v₀ ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) := by
      refine ⟨?_, ?_⟩ <;> rw [hv₀_dist] <;> linarith
    have hv₀_sh2 : v₀ ∈ plTorusShell (1 / 4) (5 / 16) := by
      refine ⟨?_, ?_⟩ <;> rw [hv₀_dist] <;> linarith
    have hy₀_col : β_in v₀ ∈ {z : R3 | z ∈ annSurfCarrier K ∧
        plTorusDist (Φ_col z) ≤ 39 / 128 + δ_col} := by
      rw [hCol_in]
      exact ⟨v₀, ⟨hv₀_sh1, by rw [hv₀_0]; linarith, hv₀_1⟩, rfl⟩
    have hy₀_r : plTorusDist (Φ_col (β_in v₀)) = r₁ := by
      rw [hInv_βin v₀ hv₀_sh2, hv₀_dist]
    have hy₀_F : β_in v₀ ∈ F_core :=
      ⟨hy₀_col.1, by rw [hy₀_r], by rw [hy₀_r]; linarith⟩
    rcases hCases with hSubA | hSubB
    · exact fun y hy => (hSubA hy).2
    · exfalso
      have hy₀_B : β_in v₀ ∈ B := hSubB hy₀_F
      have hlo : 39 / 128 + δ_col ≤ plTorusDist (Φ_col (β_in v₀)) := hy₀_B.1.2.1
      rw [hy₀_r] at hlo
      linarith
  have hIntCone :=
    csus_tsl_interior_cyclic_cone_and_wedge_charts
      hPAOpen hTK hCone
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
      cells_βin cells_βout K K_fcore
      hσ_ori hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
      hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
      hc hδ_pos hδ_le
      hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hTrim hF_sub_W
  have hColCharts :=
    csus_tsl_collar_bdry_charts_and_det_sign
      hPAOpen hTK
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
      cells_βin cells_βout K K_fcore
      hσ_ori hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
      hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
      hc hδ_pos hδ_le hCol_out hCol_in
      hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hTrim hF_sub_W
  obtain ⟨η₀, sideOfSimp, hSideSpec⟩ :=
    csus_tsl_coherent_side_of_simp_and_margin
      hArr
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
      cells_βin cells_βout K K_fcore planes chambers V_S₀
      hσ_ori hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
      hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
      hc hδ_pos hδ_le hCol_out hCol_in
      hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hTrim hFlag hF_sub_W hIntCone hColCharts
  have hRank0Cap :=
    csus_tsl_rank0_link_hemisphere_surf
      hPAOpen hTK hArr hCut hInjAff
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
      cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp
      hσ_ori hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
      hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
      hc hδ_pos hδ_le hCol_out hCol_in
      hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hTrim hFlag hF_sub_W hIntCone hColCharts hSideSpec
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := id hSideSpec
  exact ⟨η₀, sideOfSimp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRank0Cap⟩

