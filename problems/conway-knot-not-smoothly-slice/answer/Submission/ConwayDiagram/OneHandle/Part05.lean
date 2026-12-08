import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem one_sided_collar_plane_slice_split (ℓ_buf ℓ_trim c₁ : ℝ) (p : ℝ × ℝ) (r₀ : ℝ)
    (h_emb Ψ : R3 → R3) (S : List AnnTri3)
    (h_lt1 : ℓ_buf < ℓ_trim)
    (h_lt2 : ℓ_trim < c₁)
    (hr₀ : 0 < r₀)
    (hOri : IsOrientedTriSurf2 S)
    (hCont_emb : Continuous h_emb)
    (hCol : {z : R3 | z ∈ annSurfCarrier S ∧ ℓ_buf ≤ Ψ z 0} =
      h_emb '' {x : R3 | ℓ_buf ≤ x 0 ∧ x 0 ≤ c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀})
    (hLeft_col : ∀ x : R3, ℓ_buf ≤ x 0 → x 0 ≤ c₁ →
      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ → Ψ (h_emb x) = x)
    (hBdry_col : {z : R3 | z ∈ annBdryCarrier S ∧ ℓ_buf ≤ Ψ z 0} =
      h_emb '' {x : R3 | x 0 = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀})
    (hAff_Ψ : ∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ A (annTriSet t))
    (hCut_buf : ∀ t ∈ S,
      (∀ y ∈ annTriSet t, Ψ y 0 ≤ ℓ_buf) ∨ (∀ y ∈ annTriSet t, ℓ_buf ≤ Ψ y 0))
    (hCut_trim : ∀ t ∈ S,
      (∀ y ∈ annTriSet t, Ψ y 0 ≤ ℓ_trim) ∨ (∀ y ∈ annTriSet t, ℓ_trim ≤ Ψ y 0))
    (hMiter : ∀ t ∈ S,
      ((∀ y ∈ annTriSet t, Ψ y 1 - p.1 ≤ Ψ y 2 - p.2) ∨
        (∀ y ∈ annTriSet t, Ψ y 2 - p.2 ≤ Ψ y 1 - p.1)) ∧
      ((∀ y ∈ annTriSet t, Ψ y 1 - p.1 ≤ -(Ψ y 2 - p.2)) ∨
        (∀ y ∈ annTriSet t, -(Ψ y 2 - p.2) ≤ Ψ y 1 - p.1))) :
    ∃ (K_le K_gt : List AnnTri3),
      IsOrientedTriSurf2 K_le ∧
      IsOrientedTriSurf2 K_gt ∧
      (∀ t ∈ K_le, t ∈ S) ∧
      (∀ t ∈ K_gt, t ∈ S) ∧
      annSurfCarrier K_le = {z : R3 | z ∈ annSurfCarrier S ∧ Ψ z 0 ≤ ℓ_trim} ∧
      annSurfCarrier K_gt =
        h_emb '' {x : R3 | ℓ_trim ≤ x 0 ∧ x 0 ≤ c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} ∧
      annBdryCarrier K_le =
        {z : R3 | z ∈ annBdryCarrier S ∧ Ψ z 0 < ℓ_buf} ∪
        h_emb '' {x : R3 | x 0 = ℓ_trim ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} ∧
      annBdryCarrier K_gt =
        h_emb '' {x : R3 | (x 0 = ℓ_trim ∨ x 0 = c₁) ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} ∧
      annNegTwoChi S = annNegTwoChi K_le + annNegTwoChi K_gt :=
by
  classical
  have _ := hCut_buf
  have hS1 :
      (∀ (t : AnnTri3) (Ψ' : R3 → R3) (A : R3 →ᵃ[ℝ] R3),
        ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
        Set.InjOn Ψ' (annTriSet t) →
        Set.EqOn Ψ' A (annTriSet t) →
        (∀ y ∈ annTriSet t, max (|Ψ' y 1 - p.1|) (|Ψ' y 2 - p.2|) = r₀) →
        ((∀ y ∈ annTriSet t, Ψ' y 1 - p.1 ≤ Ψ' y 2 - p.2) ∨
          (∀ y ∈ annTriSet t, Ψ' y 2 - p.2 ≤ Ψ' y 1 - p.1)) →
        ((∀ y ∈ annTriSet t, Ψ' y 1 - p.1 ≤ -(Ψ' y 2 - p.2)) ∨
          (∀ y ∈ annTriSet t, -(Ψ' y 2 - p.2) ≤ Ψ' y 1 - p.1)) →
        ¬ (∀ y ∈ annTriSet t, Ψ' y 0 = ℓ_trim)) ∧
      (∀ x_v : R3,
        x_v 0 = ℓ_trim →
        max (|x_v 1 - p.1|) (|x_v 2 - p.2|) = r₀ →
        ∃ d₁ d₂ : R3,
          ∀ x_u : R3,
            x_u ≠ x_v →
            x_u 0 = ℓ_trim →
            max (|x_u 1 - p.1|) (|x_u 2 - p.2|) = r₀ →
            max (|((1 / 2 : ℝ) • (x_v + x_u)) 1 - p.1|)
                (|((1 / 2 : ℝ) • (x_v + x_u)) 2 - p.2|) = r₀ →
            ∃ α : ℝ, 0 < α ∧ (x_u - x_v = α • d₁ ∨ x_u - x_v = α • d₂)) := by
    refine ⟨?_, ?_⟩
    · intro t Ψ' A hNonCol hInj hEq hMax hM1 hM2 hConst0
      have hLineContra : ∀ (j k : Fin 3) (c_j : ℝ),
          (∀ i : Fin 3, i = 0 ∨ i = j ∨ i = k) →
          (∀ y ∈ annTriSet t, Ψ' y j = c_j) → False := by
        intro j k c_j hCover hConstJ
        let ϕ : R3 → ℝ := fun y => Ψ' y k
        have hSorted : ∀ a b c : R3,
            ({a, b, c} : Set R3) = {t.1, t.2.1, t.2.2} →
            ϕ a ≤ ϕ b → ϕ b ≤ ϕ c → False := by
          intro a b c hSet hab hbc
          have ha_mem : a ∈ annTriSet t := subset_convexHull ℝ _ (hSet ▸ by simp)
          have hb_mem : b ∈ annTriSet t := subset_convexHull ℝ _ (hSet ▸ by simp)
          have hc_mem : c ∈ annTriSet t := subset_convexHull ℝ _ (hSet ▸ by simp)
          rcases eq_or_lt_of_le (le_trans hab hbc) with heq | hlt
          · have hab_eq : ϕ a = ϕ b := le_antisymm hab (heq ▸ hbc)
            have hΨab : Ψ' a = Ψ' b := by
              ext i
              rcases hCover i with rfl | rfl | rfl
              · rw [hConst0 a ha_mem, hConst0 b hb_mem]
              · rw [hConstJ a ha_mem, hConstJ b hb_mem]
              · exact hab_eq
            have hEq_ab : a = b := hInj ha_mem hb_mem hΨab
            have hPair : ({t.1, t.2.1, t.2.2} : Set R3) = {b, c} := by
              rw [← hSet, hEq_ab]; ext x; simp
            have hColPair : Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
              rw [hPair]; exact collinear_pair ℝ b c
            exact hNonCol hColPair
          · let θ : ℝ := (ϕ b - ϕ a) / (ϕ c - ϕ a)
            have hden : 0 < ϕ c - ϕ a := sub_pos.mpr hlt
            have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hab) (le_of_lt hden)
            have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hbc _)
            let q : R3 := AffineMap.lineMap a c θ
            have hq_mem : q ∈ annTriSet t := by
              dsimp only [q]
              rw [AffineMap.lineMap_apply_module]
              exact (convex_convexHull ℝ _) ha_mem hc_mem
                (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
            have hAq : Ψ' q = A q := hEq hq_mem
            have hAa : A a = Ψ' a := (hEq ha_mem).symm
            have hAc : A c = Ψ' c := (hEq hc_mem).symm
            have hqk : Ψ' q k = ϕ b := by
              rw [hAq]
              dsimp only [q, ϕ]
              rw [A.apply_lineMap, AffineMap.lineMap_apply_module, hAa, hAc]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              have hne : Ψ' c k - Ψ' a k ≠ 0 := ne_of_gt hden
              dsimp only [θ, ϕ]
              field_simp [hne]
              ring
            have hΨqb : Ψ' q = Ψ' b := by
              ext i
              rcases hCover i with rfl | rfl | rfl
              · rw [hConst0 q hq_mem, hConst0 b hb_mem]
              · rw [hConstJ q hq_mem, hConstJ b hb_mem]
              · exact hqk
            have hqb : q = b := hInj hq_mem hb_mem hΨqb
            have hb_span : b ∈ affineSpan ℝ ({a, c} : Set R3) := by
              rw [← hqb]; exact AffineMap.lineMap_mem_affineSpan_pair θ a c
            have hCol_t : Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
              have hSetEq : ({b, a, c} : Set R3) = {t.1, t.2.1, t.2.2} := by
                rw [← hSet]; ext x; simp; tauto
              rw [← hSetEq]
              exact collinear_insert_of_mem_affineSpan_pair hb_span
            exact hNonCol hCol_t
        rcases le_total (ϕ t.1) (ϕ t.2.1) with h01 | h10
        · rcases le_total (ϕ t.2.1) (ϕ t.2.2) with h12 | h21
          · exact hSorted t.1 t.2.1 t.2.2 rfl h01 h12
          · rcases le_total (ϕ t.1) (ϕ t.2.2) with h02 | h20
            · exact hSorted t.1 t.2.2 t.2.1 (by ext x; simp; tauto) h02 h21
            · exact hSorted t.2.2 t.1 t.2.1 (by ext x; simp; tauto) h20 h01
        · rcases le_total (ϕ t.1) (ϕ t.2.2) with h02 | h20
          · exact hSorted t.2.1 t.1 t.2.2 (by ext x; simp; tauto) h10 h02
          · rcases le_total (ϕ t.2.1) (ϕ t.2.2) with h12 | h21
            · exact hSorted t.2.1 t.2.2 t.1 (by ext x; simp; tauto) h12 h20
            · exact hSorted t.2.2 t.2.1 t.1 (by ext x; simp; tauto) h21 h10
      have hCov12 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by
        intro i; fin_cases i <;> simp
      have hCov21 : ∀ i : Fin 3, i = 0 ∨ i = 2 ∨ i = 1 := by
        intro i; fin_cases i <;> simp
      rcases hM1 with h1_le_2 | h2_le_1 <;> rcases hM2 with h1_le_n2 | hn2_le_1
      · refine hLineContra 1 2 (p.1 - r₀) hCov12 (fun y hy => ?_)
        have hu1 := h1_le_2 y hy
        have hu2 := h1_le_n2 y hy
        have hm := hMax y hy
        have ha1 : |Ψ' y 1 - p.1| = -(Ψ' y 1 - p.1) := abs_of_nonpos (by linarith)
        have ha2 : |Ψ' y 2 - p.2| ≤ |Ψ' y 1 - p.1| := by
          rw [ha1]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [max_eq_left ha2, ha1] at hm
        linarith
      · refine hLineContra 2 1 (p.2 + r₀) hCov21 (fun y hy => ?_)
        have hu1 := h1_le_2 y hy
        have hu2 := hn2_le_1 y hy
        have hm := hMax y hy
        have ha2 : |Ψ' y 2 - p.2| = Ψ' y 2 - p.2 := abs_of_nonneg (by linarith)
        have ha1 : |Ψ' y 1 - p.1| ≤ |Ψ' y 2 - p.2| := by
          rw [ha2]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [max_eq_right ha1, ha2] at hm
        linarith
      · refine hLineContra 2 1 (p.2 - r₀) hCov21 (fun y hy => ?_)
        have hu1 := h2_le_1 y hy
        have hu2 := h1_le_n2 y hy
        have hm := hMax y hy
        have ha2 : |Ψ' y 2 - p.2| = -(Ψ' y 2 - p.2) := abs_of_nonpos (by linarith)
        have ha1 : |Ψ' y 1 - p.1| ≤ |Ψ' y 2 - p.2| := by
          rw [ha2]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [max_eq_right ha1, ha2] at hm
        linarith
      · refine hLineContra 1 2 (p.1 + r₀) hCov12 (fun y hy => ?_)
        have hu1 := h2_le_1 y hy
        have hu2 := hn2_le_1 y hy
        have hm := hMax y hy
        have ha1 : |Ψ' y 1 - p.1| = Ψ' y 1 - p.1 := abs_of_nonneg (by linarith)
        have ha2 : |Ψ' y 2 - p.2| ≤ |Ψ' y 1 - p.1| := by
          rw [ha1]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [max_eq_left ha2, ha1] at hm
        linarith
    · intro x_v hxv0 hxvm
      let a₁ : ℝ := x_v 1 - p.1
      let a₂ : ℝ := x_v 2 - p.2
      have ha₁_le : |a₁| ≤ r₀ := hxvm ▸ le_max_left (|a₁|) (|a₂|)
      have ha₂_le : |a₂| ≤ r₀ := hxvm ▸ le_max_right (|a₁|) (|a₂|)
      have hMidForce : ∀ (a b : ℝ), |a| ≤ r₀ → |b| ≤ r₀ → |(a + b) / 2| = r₀ →
          |a| = r₀ ∧ b = a := by
        intro a b ha hb hmid
        rcases abs_le.mp ha with ⟨ha_lo, ha_hi⟩
        rcases abs_le.mp hb with ⟨hb_lo, hb_hi⟩
        rcases eq_or_eq_neg_of_abs_eq hmid with hp | hn
        · have ha_eq : a = r₀ := by linarith
          have hb_eq : b = r₀ := by linarith
          exact ⟨by rw [ha_eq, abs_of_pos hr₀], by linarith⟩
        · have ha_eq : a = -r₀ := by linarith
          have hb_eq : b = -r₀ := by linarith
          exact ⟨by rw [ha_eq, abs_neg, abs_of_pos hr₀], by linarith⟩
      rcases lt_or_eq_of_le ha₂_le with ha₂_lt | ha₂_eq
      · refine ⟨BraidClosure.mkR3 0 0 1, BraidClosure.mkR3 0 0 (-1), ?_⟩
        intro x_u hne hxu0 hxum hmid
        have hb₁_le : |x_u 1 - p.1| ≤ r₀ := hxum ▸ le_max_left _ _
        have hb₂_le : |x_u 2 - p.2| ≤ r₀ := hxum ▸ le_max_right _ _
        have hm1 : ((1 / 2 : ℝ) • (x_v + x_u)) 1 - p.1 = (a₁ + (x_u 1 - p.1)) / 2 := by
          simp [a₁]; ring
        have hm2 : ((1 / 2 : ℝ) • (x_v + x_u)) 2 - p.2 = (a₂ + (x_u 2 - p.2)) / 2 := by
          simp [a₂]; ring
        rw [hm1, hm2] at hmid
        rcases max_choice (|(a₁ + (x_u 1 - p.1)) / 2|) (|(a₂ + (x_u 2 - p.2)) / 2|) with hch1 | hch2
        · rw [hch1] at hmid
          have h1 := (hMidForce a₁ (x_u 1 - p.1) ha₁_le hb₁_le hmid).2
          have hxu1 : x_u 1 = x_v 1 := by dsimp [a₁] at h1; linarith
          have hne2 : x_u 2 ≠ x_v 2 := by
            intro hxu2; apply hne; ext i; fin_cases i
            · exact hxu0.trans hxv0.symm
            · exact hxu1
            · exact hxu2
          rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
          · refine ⟨x_v 2 - x_u 2, by linarith, Or.inr ?_⟩
            ext i; fin_cases i <;> simp [BraidClosure.mkR3, hxu0, hxv0, hxu1]
          · refine ⟨x_u 2 - x_v 2, by linarith, Or.inl ?_⟩
            ext i; fin_cases i <;> simp [BraidClosure.mkR3, hxu0, hxv0, hxu1]
        · rw [hch2] at hmid
          have h2 := (hMidForce a₂ (x_u 2 - p.2) ha₂_le hb₂_le hmid).1
          linarith
      · rcases lt_or_eq_of_le ha₁_le with ha₁_lt | ha₁_eq
        · refine ⟨BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 (-1) 0, ?_⟩
          intro x_u hne hxu0 hxum hmid
          have hb₁_le : |x_u 1 - p.1| ≤ r₀ := hxum ▸ le_max_left _ _
          have hb₂_le : |x_u 2 - p.2| ≤ r₀ := hxum ▸ le_max_right _ _
          have hm1 : ((1 / 2 : ℝ) • (x_v + x_u)) 1 - p.1 = (a₁ + (x_u 1 - p.1)) / 2 := by
            simp [a₁]; ring
          have hm2 : ((1 / 2 : ℝ) • (x_v + x_u)) 2 - p.2 = (a₂ + (x_u 2 - p.2)) / 2 := by
            simp [a₂]; ring
          rw [hm1, hm2] at hmid
          rcases max_choice (|(a₁ + (x_u 1 - p.1)) / 2|) (|(a₂ + (x_u 2 - p.2)) / 2|) with hch1 | hch2
          · rw [hch1] at hmid
            have h1 := (hMidForce a₁ (x_u 1 - p.1) ha₁_le hb₁_le hmid).1
            linarith
          · rw [hch2] at hmid
            have h2 := (hMidForce a₂ (x_u 2 - p.2) ha₂_le hb₂_le hmid).2
            have hxu2 : x_u 2 = x_v 2 := by dsimp [a₂] at h2; linarith
            have hne1 : x_u 1 ≠ x_v 1 := by
              intro hxu1; apply hne; ext i; fin_cases i
              · exact hxu0.trans hxv0.symm
              · exact hxu1
              · exact hxu2
            rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
            · refine ⟨x_v 1 - x_u 1, by linarith, Or.inr ?_⟩
              ext i; fin_cases i <;> simp [BraidClosure.mkR3, hxu0, hxv0, hxu2]
            · refine ⟨x_u 1 - x_v 1, by linarith, Or.inl ?_⟩
              ext i; fin_cases i <;> simp [BraidClosure.mkR3, hxu0, hxv0, hxu2]
        · let σ₁ : ℝ := if 0 ≤ a₁ then 1 else -1
          let σ₂ : ℝ := if 0 ≤ a₂ then 1 else -1
          refine ⟨BraidClosure.mkR3 0 0 (-σ₂), BraidClosure.mkR3 0 (-σ₁) 0, ?_⟩
          intro x_u hne hxu0 hxum hmid
          have hb₁_le : |x_u 1 - p.1| ≤ r₀ := hxum ▸ le_max_left _ _
          have hb₂_le : |x_u 2 - p.2| ≤ r₀ := hxum ▸ le_max_right _ _
          rcases abs_le.mp hb₁_le with ⟨hb₁_lo, hb₁_hi⟩
          rcases abs_le.mp hb₂_le with ⟨hb₂_lo, hb₂_hi⟩
          have hm1 : ((1 / 2 : ℝ) • (x_v + x_u)) 1 - p.1 = (a₁ + (x_u 1 - p.1)) / 2 := by
            simp [a₁]; ring
          have hm2 : ((1 / 2 : ℝ) • (x_v + x_u)) 2 - p.2 = (a₂ + (x_u 2 - p.2)) / 2 := by
            simp [a₂]; ring
          rw [hm1, hm2] at hmid
          rcases max_choice (|(a₁ + (x_u 1 - p.1)) / 2|) (|(a₂ + (x_u 2 - p.2)) / 2|) with hch1 | hch2
          · rw [hch1] at hmid
            have h1 := (hMidForce a₁ (x_u 1 - p.1) ha₁_le hb₁_le hmid).2
            have hxu1 : x_u 1 = x_v 1 := by dsimp [a₁] at h1; linarith
            have hne2 : x_u 2 ≠ x_v 2 := by
              intro hxu2; apply hne; ext i; fin_cases i
              · exact hxu0.trans hxv0.symm
              · exact hxu1
              · exact hxu2
            by_cases hs2 : 0 ≤ a₂
            · have ha₂_val : a₂ = r₀ := by rwa [abs_of_nonneg hs2] at ha₂_eq
              have hlt2 : x_u 2 < x_v 2 := by
                have hle2 : x_u 2 ≤ x_v 2 := by dsimp [a₂] at ha₂_val; linarith
                exact lt_of_le_of_ne hle2 hne2
              refine ⟨x_v 2 - x_u 2, by linarith, Or.inl ?_⟩
              have hσ2 : σ₂ = 1 := by simp [σ₂, hs2]
              ext i; fin_cases i <;> simp [BraidClosure.mkR3, hxu0, hxv0, hxu1, hσ2]
            · have ha₂_val : a₂ = -r₀ := by
                rw [abs_of_neg (not_le.mp hs2)] at ha₂_eq; linarith
              have hgt2 : x_v 2 < x_u 2 := by
                have hge2 : x_v 2 ≤ x_u 2 := by dsimp [a₂] at ha₂_val; linarith
                exact lt_of_le_of_ne hge2 hne2.symm
              refine ⟨x_u 2 - x_v 2, by linarith, Or.inl ?_⟩
              have hσ2 : σ₂ = -1 := by simp [σ₂, hs2]
              ext i; fin_cases i <;> simp [BraidClosure.mkR3, hxu0, hxv0, hxu1, hσ2]
          · rw [hch2] at hmid
            have h2 := (hMidForce a₂ (x_u 2 - p.2) ha₂_le hb₂_le hmid).2
            have hxu2 : x_u 2 = x_v 2 := by dsimp [a₂] at h2; linarith
            have hne1 : x_u 1 ≠ x_v 1 := by
              intro hxu1; apply hne; ext i; fin_cases i
              · exact hxu0.trans hxv0.symm
              · exact hxu1
              · exact hxu2
            by_cases hs1 : 0 ≤ a₁
            · have ha₁_val : a₁ = r₀ := by rwa [abs_of_nonneg hs1] at ha₁_eq
              have hlt1 : x_u 1 < x_v 1 := by
                have hle1 : x_u 1 ≤ x_v 1 := by dsimp [a₁] at ha₁_val; linarith
                exact lt_of_le_of_ne hle1 hne1
              refine ⟨x_v 1 - x_u 1, by linarith, Or.inr ?_⟩
              have hσ1 : σ₁ = 1 := by simp [σ₁, hs1]
              ext i; fin_cases i <;> simp [BraidClosure.mkR3, hxu0, hxv0, hxu2, hσ1]
            · have ha₁_val : a₁ = -r₀ := by
                rw [abs_of_neg (not_le.mp hs1)] at ha₁_eq; linarith
              have hgt1 : x_v 1 < x_u 1 := by
                have hge1 : x_v 1 ≤ x_u 1 := by dsimp [a₁] at ha₁_val; linarith
                exact lt_of_le_of_ne hge1 hne1.symm
              refine ⟨x_u 1 - x_v 1, by linarith, Or.inr ?_⟩
              have hσ1 : σ₁ = -1 := by simp [σ₁, hs1]
              ext i; fin_cases i <;> simp [BraidClosure.mkR3, hxu0, hxv0, hxu2, hσ1]

  have hS2 : ∀ (v : R3) (us : List R3) (arrows_le arrows_gt : List (R3 × R3)),
      3 ≤ us.length → us.Nodup → v ∉ us →
      arrows_le ≠ [] → arrows_gt ≠ [] →
      (∀ e ∈ arrows_le, e ∉ arrows_gt) →
      (arrows_le ++ arrows_gt).Perm
        ((List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
      (∃ w₁ w₂ : R3, ∀ u : R3,
        (∃ a ∈ arrows_le, u = a.1 ∨ u = a.2) →
        (∃ b ∈ arrows_gt, u = b.1 ∨ u = b.2) →
        u = w₁ ∨ u = w₂) →
      IsValidVertexFan arrows_le v ∧
      IsValidVertexFan arrows_gt v ∧
      ∃! u : R3, (∃ a ∈ arrows_le, a.1 = u) ∧ (∃ b ∈ arrows_gt, b.2 = u) := by
    intro v us arrows_le arrows_gt hLen hNodup hNotMem hNe_le hNe_gt hDisj hPerm hTwo
    let n : ℕ := us.length
    have hn_pos : 0 < n := by omega
    let eCyc : ℕ → R3 × R3 := fun k =>
      (us[k % n]'(Nat.mod_lt _ hn_pos), us[(k + 1) % n]'(Nat.mod_lt _ hn_pos))
    let cyc : List (R3 × R3) :=
      (List.finRange n).map fun i =>
        (us[i.val]'i.isLt, us[(i.val + 1) % n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
    have heCyc_mod : ∀ k : ℕ, eCyc (k % n) = eCyc k := by
      intro k
      dsimp only [eCyc]
      have h1 : (k % n) % n = k % n := Nat.mod_eq_of_lt (Nat.mod_lt _ hn_pos)
      have h2 : (k % n + 1) % n = (k + 1) % n := Nat.mod_add_mod k n 1
      simp only [h1, h2]
    have heCyc_add : ∀ k : ℕ, eCyc (k + n) = eCyc k := by
      intro k
      rw [← heCyc_mod (k + n), Nat.add_mod_right, heCyc_mod]
    have hModInj : ∀ (base a b : ℕ), base < n → a < n → b < n →
        (base + a) % n = (base + b) % n → a = b := by
      intro base a b hbase ha hb hEq
      by_cases h1 : base + a < n
      · rw [Nat.mod_eq_of_lt h1] at hEq
        by_cases h2 : base + b < n
        · rw [Nat.mod_eq_of_lt h2] at hEq; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq
        by_cases h2 : base + b < n
        · rw [Nat.mod_eq_of_lt h2] at hEq; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
    have hCyc_nodup : cyc.Nodup := by
      refine (List.nodup_map_iff_inj_on (List.nodup_finRange n)).mpr ?_
      intro i _ j _ hEq
      have hfst : us[i.val]'i.isLt = us[j.val]'j.isLt := congrArg Prod.fst hEq
      exact Fin.ext ((hNodup.getElem_inj_iff).mp hfst)
    have hApp_nodup : (arrows_le ++ arrows_gt).Nodup := hPerm.nodup_iff.mpr hCyc_nodup
    rcases List.nodup_append.mp hApp_nodup with ⟨hNodup_le, hNodup_gt, _⟩
    have heCyc_mem_cyc : ∀ k : ℕ, eCyc k ∈ cyc := by
      intro k
      rw [← heCyc_mod k]
      let idx : Fin n := ⟨k % n, Nat.mod_lt _ hn_pos⟩
      have hmem : idx ∈ List.finRange n := List.mem_finRange idx
      refine List.mem_map.mpr ⟨idx, hmem, ?_⟩
      dsimp only [eCyc, idx]
      have h1 : (k % n) % n = k % n := Nat.mod_eq_of_lt (Nat.mod_lt _ hn_pos)
      simp only [h1]
    have hMem_cyc_iff : ∀ e : R3 × R3, e ∈ cyc ↔ ∃ i < n, e = eCyc i := by
      intro e
      constructor
      · intro he
        rcases List.mem_map.mp he with ⟨i, _, rfl⟩
        refine ⟨i.val, i.isLt, ?_⟩
        dsimp only [eCyc]
        simp only [Nat.mod_eq_of_lt i.isLt]
      · rintro ⟨i, _, rfl⟩
        exact heCyc_mem_cyc i
    let c : ℕ → Bool := fun k => decide (eCyc k ∈ arrows_le)
    have hc_mod : ∀ k : ℕ, c (k % n) = c k := fun k => by dsimp only [c]; rw [heCyc_mod]
    have hc_add : ∀ k : ℕ, c (k + n) = c k := fun k => by dsimp only [c]; rw [heCyc_add]
    have hc_true_iff : ∀ k : ℕ, c k = true ↔ eCyc k ∈ arrows_le := fun k => decide_eq_true_iff
    have hc_false_iff : ∀ k : ℕ, c k = false ↔ eCyc k ∈ arrows_gt := by
      intro k
      constructor
      · intro hcf
        have hnot : eCyc k ∉ arrows_le := decide_eq_false_iff_not.mp hcf
        have hmem : eCyc k ∈ arrows_le ++ arrows_gt := hPerm.mem_iff.mpr (heCyc_mem_cyc k)
        rcases List.mem_append.mp hmem with h1 | h2
        · exact False.elim (hnot h1)
        · exact h2
      · intro hgt
        exact decide_eq_false_iff_not.mpr (fun hle => hDisj _ hle hgt)
    obtain ⟨e_t, he_t⟩ := List.exists_mem_of_ne_nil arrows_le hNe_le
    obtain ⟨i_t, hi_t, rfl⟩ := (hMem_cyc_iff e_t).mp (hPerm.mem_iff.mp (List.mem_append_left _ he_t))
    have hc_it : c i_t = true := (hc_true_iff i_t).mpr he_t
    obtain ⟨e_f, he_f⟩ := List.exists_mem_of_ne_nil arrows_gt hNe_gt
    obtain ⟨i_f, hi_f, rfl⟩ := (hMem_cyc_iff e_f).mp (hPerm.mem_iff.mp (List.mem_append_right _ he_f))
    have hc_if : c i_f = false := (hc_false_iff i_f).mpr he_f

    have hEx1 : ∃ d : ℕ, c (i_f + d + 1) = true := by
      refine ⟨(n - 1 - i_f) + i_t, ?_⟩
      have hEq : i_f + ((n - 1 - i_f) + i_t) + 1 = i_t + n := by omega
      rw [hEq, hc_add]
      exact hc_it
    let d₀ : ℕ := Nat.find hEx1
    let k₁ : ℕ := i_f + d₀
    let j₁ : ℕ := (k₁ + 1) % n
    have hj₁_lt : j₁ < n := Nat.mod_lt _ hn_pos
    have hc_k1 : c k₁ = false := by
      rcases Nat.eq_zero_or_pos d₀ with hd0 | hdpos
      · dsimp only [k₁]; rw [hd0, Nat.add_zero]; exact hc_if
      · obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hdpos)
        have hmin := Nat.find_min hEx1 (show d' < d₀ by omega)
        have hEq : k₁ = i_f + d' + 1 := by dsimp only [k₁]; omega
        rw [hEq]
        exact Bool.eq_false_iff.mpr hmin
    have hc_j1 : c j₁ = true := by
      dsimp only [j₁]
      rw [hc_mod]
      exact Nat.find_spec hEx1

    have hEx2 : ∃ d : ℕ, c (j₁ + d + 1) = false := by
      refine ⟨(n - 1 - j₁) + i_f, ?_⟩
      have hEq : j₁ + ((n - 1 - j₁) + i_f) + 1 = i_f + n := by omega
      rw [hEq, hc_add]
      exact hc_if
    let d₁ : ℕ := Nat.find hEx2
    let m : ℕ := d₁ + 1
    have hm_ge1 : 1 ≤ m := by omega
    have hc_before_m : ∀ r < m, c (j₁ + r) = true := by
      intro r hr
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · rw [hr0, Nat.add_zero]; exact hc_j1
      · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hrpos)
        have hmin := Nat.find_min hEx2 (show r' < d₁ by omega)
        have hEq : j₁ + (r' + 1) = j₁ + r' + 1 := by omega
        rw [hEq]
        cases hval : c (j₁ + r' + 1)
        · exact False.elim (hmin hval)
        · rfl
    have hc_at_m : c (j₁ + m) = false := by
      have hEq : j₁ + m = j₁ + d₁ + 1 := by dsimp only [m]; omega
      rw [hEq]
      exact Nat.find_spec hEx2
    have hm_lt_n : m < n := by
      let r_f : ℕ := (i_f + n - j₁) % n
      have hrf_lt : r_f < n := Nat.mod_lt _ hn_pos
      have hrf_mod : (j₁ + r_f) % n = i_f := by
        dsimp only [r_f]
        rw [Nat.add_comm j₁, Nat.mod_add_mod, Nat.sub_add_cancel (by omega),
          Nat.add_mod_right, Nat.mod_eq_of_lt hi_f]
      have hc_rf : c (j₁ + r_f) = false := by
        rw [← hc_mod (j₁ + r_f), hrf_mod]; exact hc_if
      by_contra hnot
      have htr := hc_before_m r_f (by omega)
      rw [hc_rf] at htr
      contradiction

    let j₂ : ℕ := (j₁ + m) % n
    have hj₂_lt : j₂ < n := Nat.mod_lt _ hn_pos
    have hc_j2 : c j₂ = false := by dsimp only [j₂]; rw [hc_mod]; exact hc_at_m
    have hj12_ne : j₁ ≠ j₂ := by
      intro hEq; rw [hEq, hc_j2] at hc_j1; contradiction
    have hus12_ne : us[j₁]'hj₁_lt ≠ us[j₂]'hj₂_lt := by
      intro hEq; exact hj12_ne ((hNodup.getElem_inj_iff).mp hEq)

    rcases hTwo with ⟨w₁, w₂, hw⟩
    have hj1_w : us[j₁]'hj₁_lt = w₁ ∨ us[j₁]'hj₁_lt = w₂ := by
      refine hw (us[j₁]'hj₁_lt) ⟨eCyc j₁, (hc_true_iff j₁).mp hc_j1, Or.inl ?_⟩
        ⟨eCyc k₁, (hc_false_iff k₁).mp hc_k1, Or.inr ?_⟩
      · dsimp only [eCyc]; simp only [Nat.mod_eq_of_lt hj₁_lt]
      · dsimp only [eCyc, j₁]
    have hj2_w : us[j₂]'hj₂_lt = w₁ ∨ us[j₂]'hj₂_lt = w₂ := by
      refine hw (us[j₂]'hj₂_lt) ⟨eCyc (j₁ + d₁), (hc_true_iff _).mp (hc_before_m d₁ (by omega)), Or.inr ?_⟩
        ⟨eCyc (j₁ + m), (hc_false_iff _).mp hc_at_m, Or.inl ?_⟩
      · dsimp only [eCyc, j₂, m]; simp only [← Nat.add_assoc]
      · dsimp only [eCyc, j₂]
    have hw_exhaust : ∀ u : R3, (u = w₁ ∨ u = w₂) → u = us[j₁]'hj₁_lt ∨ u = us[j₂]'hj₂_lt := by
      intro u hu
      rcases hj1_w with h1 | h1 <;> rcases hj2_w with h2 | h2
      · exact False.elim (hus12_ne (h1.trans h2.symm))
      · rcases hu with rfl | rfl
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm
      · rcases hu with rfl | rfl
        · exact Or.inr h2.symm
        · exact Or.inl h1.symm
      · exact False.elim (hus12_ne (h1.trans h2.symm))

    have hc_after_m : ∀ r : ℕ, m ≤ r → r < n → c (j₁ + r) = false := by
      intro r hmr hrn
      by_contra hne_f
      have hEx3 : ∃ r' : ℕ, m ≤ r' ∧ r' < n ∧ c (j₁ + r') = true :=
        ⟨r, hmr, hrn, Bool.eq_true_of_not_eq_false hne_f⟩
      let r₀_idx : ℕ := Nat.find hEx3
      have hSpec3 : m ≤ r₀_idx ∧ r₀_idx < n ∧ c (j₁ + r₀_idx) = true := Nat.find_spec hEx3
      rcases hSpec3 with ⟨hm_le_r0, hr0_lt_n, hc_r0⟩
      have hr0_ne_m : r₀_idx ≠ m := by
        intro hEq; rw [hEq, hc_at_m] at hc_r0; contradiction
      have hm_lt_r0 : m < r₀_idx := lt_of_le_of_ne hm_le_r0 hr0_ne_m.symm
      have hprev_not : ¬ (m ≤ r₀_idx - 1 ∧ r₀_idx - 1 < n ∧ c (j₁ + (r₀_idx - 1)) = true) :=
        Nat.find_min hEx3 (show r₀_idx - 1 < r₀_idx by omega)
      have hc_prev : c (j₁ + (r₀_idx - 1)) = false := by
        cases hval : c (j₁ + (r₀_idx - 1))
        · rfl
        · exact False.elim (hprev_not ⟨by omega, by omega, hval⟩)
      let j₃ : ℕ := (j₁ + r₀_idx) % n
      have hj₃_lt : j₃ < n := Nat.mod_lt _ hn_pos
      have hj3_w : us[j₃]'hj₃_lt = w₁ ∨ us[j₃]'hj₃_lt = w₂ := by
        refine hw (us[j₃]'hj₃_lt) ⟨eCyc (j₁ + r₀_idx), (hc_true_iff _).mp hc_r0, Or.inl ?_⟩
          ⟨eCyc (j₁ + (r₀_idx - 1)), (hc_false_iff _).mp hc_prev, Or.inr ?_⟩
        · dsimp only [eCyc, j₃]
        · dsimp only [eCyc, j₃]
          have hEqIdx : j₁ + (r₀_idx - 1) + 1 = j₁ + r₀_idx := by omega
          simp only [hEqIdx]
      rcases hw_exhaust (us[j₃]'hj₃_lt) hj3_w with hEq1 | hEq2
      · have hj31 : j₃ = j₁ := (hNodup.getElem_inj_iff).mp hEq1
        have h0 : (j₁ + r₀_idx) % n = (j₁ + 0) % n := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt hj₁_lt]; exact hj31
        have hr0_zero : r₀_idx = 0 := hModInj j₁ r₀_idx 0 hj₁_lt hr0_lt_n hn_pos h0
        omega
      · have hj32 : j₃ = j₂ := (hNodup.getElem_inj_iff).mp hEq2
        have hc_j3 : c j₃ = true := by dsimp only [j₃]; rw [hc_mod]; exact hc_r0
        rw [hj32, hc_j2] at hc_j3
        contradiction

    have hShiftSurj : ∀ i < n, ∃ r < n, (j₁ + r) % n = i := by
      intro i hi
      refine ⟨(i + n - j₁) % n, Nat.mod_lt _ hn_pos, ?_⟩
      rw [Nat.add_comm j₁, Nat.mod_add_mod, Nat.sub_add_cancel (by omega),
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]

    have hMem_le_iff : ∀ e : R3 × R3, e ∈ arrows_le ↔ ∃ r < m, e = eCyc (j₁ + r) := by
      intro e
      constructor
      · intro he
        obtain ⟨i, hi, rfl⟩ := (hMem_cyc_iff e).mp (hPerm.mem_iff.mp (List.mem_append_left _ he))
        obtain ⟨r, hrn, hri⟩ := hShiftSurj i hi
        have hcr : c (j₁ + r) = true := by
          rw [← hc_mod (j₁ + r), hri]; exact (hc_true_iff i).mpr he
        have hrm : r < m := by
          by_contra hge
          have hf := hc_after_m r (by omega) hrn
          rw [hf] at hcr; contradiction
        refine ⟨r, hrm, ?_⟩
        rw [← heCyc_mod (j₁ + r), hri]
      · rintro ⟨r, hrm, rfl⟩
        exact (hc_true_iff _).mp (hc_before_m r hrm)

    have hMem_gt_iff : ∀ e : R3 × R3, e ∈ arrows_gt ↔ ∃ s < n - m, e = eCyc (j₁ + m + s) := by
      intro e
      constructor
      · intro he
        obtain ⟨i, hi, rfl⟩ := (hMem_cyc_iff e).mp (hPerm.mem_iff.mp (List.mem_append_right _ he))
        obtain ⟨r, hrn, hri⟩ := hShiftSurj i hi
        have hcr : c (j₁ + r) = false := by
          rw [← hc_mod (j₁ + r), hri]; exact (hc_false_iff i).mpr he
        have hmr : m ≤ r := by
          by_contra hlt
          have ht := hc_before_m r (by omega)
          rw [ht] at hcr; contradiction
        refine ⟨r - m, by omega, ?_⟩
        have hEq : j₁ + m + (r - m) = j₁ + r := by omega
        rw [hEq, ← heCyc_mod (j₁ + r), hri]
      · rintro ⟨s, hs, rfl⟩
        have hEq : j₁ + m + s = j₁ + (m + s) := by omega
        rw [hEq]
        exact (hc_false_iff _).mp (hc_after_m (m + s) (by omega) (by omega))

    refine ⟨?_, ?_, ?_⟩
    · let us_le : List R3 := (List.finRange (m + 1)).map fun r =>
        us[(j₁ + r.val) % n]'(Nat.mod_lt _ hn_pos)
      have hus_le_len : us_le.length = m + 1 := by simp [us_le]
      have hus_le_nodup : us_le.Nodup := by
        refine (List.nodup_map_iff_inj_on (List.nodup_finRange (m + 1))).mpr ?_
        intro r₁ _ r₂ _ hEq
        have hidx := (hNodup.getElem_inj_iff).mp hEq
        exact Fin.ext (hModInj j₁ r₁.val r₂.val hj₁_lt (by omega) (by omega) hidx)
      have hv_not_le : v ∉ us_le := by
        intro hv_in
        rcases List.mem_map.mp hv_in with ⟨r, _, hEq⟩
        exact hNotMem (hEq ▸ List.getElem_mem _)
      refine ⟨us_le, hus_le_nodup, hv_not_le, Or.inr ⟨by omega, ?_⟩⟩
      let fan_le := (List.finRange (us_le.length - 1)).map fun i =>
        (us_le[i.val]'(by omega), us_le[i.val + 1]'(by omega))
      have hfan_le_eq : ∀ i : Fin (us_le.length - 1),
          (us_le[i.val]'(by omega), us_le[i.val + 1]'(by omega)) = eCyc (j₁ + i.val) := by
        intro i
        dsimp only [us_le, eCyc]
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, ← Nat.add_assoc]
      have hfan_nodup : fan_le.Nodup := by
        refine (List.nodup_map_iff_inj_on (List.nodup_finRange _)).mpr ?_
        intro i₁ _ i₂ _ hEq
        rw [hfan_le_eq i₁, hfan_le_eq i₂] at hEq
        have hidx := (hNodup.getElem_inj_iff).mp (congrArg Prod.fst hEq)
        exact Fin.ext (hModInj j₁ i₁.val i₂.val hj₁_lt (by omega) (by omega) hidx)
      refine List.perm_of_nodup_nodup_toFinset_eq hNodup_le hfan_nodup ?_
      ext e
      simp only [List.mem_toFinset, hMem_le_iff]
      constructor
      · rintro ⟨r, hrm, rfl⟩
        let idx : Fin (us_le.length - 1) := ⟨r, by omega⟩
        exact List.mem_map.mpr ⟨idx, List.mem_finRange idx, hfan_le_eq idx⟩
      · intro he
        rcases List.mem_map.mp he with ⟨idx, _, rfl⟩
        exact ⟨idx.val, by omega, (hfan_le_eq idx)⟩
    · let us_gt : List R3 := (List.finRange (n - m + 1)).map fun s =>
        us[(j₂ + s.val) % n]'(Nat.mod_lt _ hn_pos)
      have hus_gt_len : us_gt.length = n - m + 1 := by simp [us_gt]
      have hus_gt_nodup : us_gt.Nodup := by
        refine (List.nodup_map_iff_inj_on (List.nodup_finRange (n - m + 1))).mpr ?_
        intro s₁ _ s₂ _ hEq
        have hidx := (hNodup.getElem_inj_iff).mp hEq
        exact Fin.ext (hModInj j₂ s₁.val s₂.val hj₂_lt (by omega) (by omega) hidx)
      have hv_not_gt : v ∉ us_gt := by
        intro hv_in
        rcases List.mem_map.mp hv_in with ⟨s, _, hEq⟩
        exact hNotMem (hEq ▸ List.getElem_mem _)
      refine ⟨us_gt, hus_gt_nodup, hv_not_gt, Or.inr ⟨by omega, ?_⟩⟩
      let fan_gt := (List.finRange (us_gt.length - 1)).map fun i =>
        (us_gt[i.val]'(by omega), us_gt[i.val + 1]'(by omega))
      have hfan_gt_eq : ∀ i : Fin (us_gt.length - 1),
          (us_gt[i.val]'(by omega), us_gt[i.val + 1]'(by omega)) = eCyc (j₁ + m + i.val) := by
        intro i
        have h1 : (j₂ + i.val) % n = (j₁ + m + i.val) % n := by
          dsimp only [j₂]; exact Nat.mod_add_mod _ _ _
        have h2 : (j₂ + (i.val + 1)) % n = (j₁ + m + i.val + 1) % n := by
          dsimp only [j₂]; rw [Nat.mod_add_mod, ← Nat.add_assoc]
        dsimp only [us_gt, eCyc]
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, h1, h2]
      have hfan_nodup : fan_gt.Nodup := by
        refine (List.nodup_map_iff_inj_on (List.nodup_finRange _)).mpr ?_
        intro i₁ _ i₂ _ hEq
        rw [hfan_gt_eq i₁, hfan_gt_eq i₂] at hEq
        have hidx := (hNodup.getElem_inj_iff).mp (congrArg Prod.fst hEq)
        have hm1 : (j₂ + i₁.val) % n = (j₂ + i₂.val) % n := by
          dsimp only [j₂]; rwa [Nat.mod_add_mod, Nat.mod_add_mod]
        exact Fin.ext (hModInj j₂ i₁.val i₂.val hj₂_lt (by omega) (by omega) hm1)
      refine List.perm_of_nodup_nodup_toFinset_eq hNodup_gt hfan_nodup ?_
      ext e
      simp only [List.mem_toFinset, hMem_gt_iff]
      constructor
      · rintro ⟨s, hs, rfl⟩
        let idx : Fin (us_gt.length - 1) := ⟨s, by omega⟩
        exact List.mem_map.mpr ⟨idx, List.mem_finRange idx, hfan_gt_eq idx⟩
      · intro he
        rcases List.mem_map.mp he with ⟨idx, _, rfl⟩
        exact ⟨idx.val, by omega, hfan_gt_eq idx⟩
    · refine ⟨us[j₁]'hj₁_lt, ⟨?_, ?_⟩, ?_⟩
      · refine ⟨eCyc j₁, (hc_true_iff j₁).mp hc_j1, ?_⟩
        dsimp only [eCyc]; simp only [Nat.mod_eq_of_lt hj₁_lt]
      · refine ⟨eCyc (j₁ + m + (n - 1 - m)), (hMem_gt_iff _).mpr ⟨n - 1 - m, by omega, rfl⟩, ?_⟩
        dsimp only [eCyc]
        have hEq : (j₁ + m + (n - 1 - m) + 1) % n = j₁ := by
          have hsum : j₁ + m + (n - 1 - m) + 1 = j₁ + n := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj₁_lt]
        simp only [hEq]
      · rintro u ⟨⟨a, ha, rfl⟩, ⟨b, hb, hb_eq⟩⟩
        obtain ⟨r, hrm, rfl⟩ := (hMem_le_iff a).mp ha
        obtain ⟨s, hs, rfl⟩ := (hMem_gt_iff b).mp hb
        dsimp only [eCyc] at hb_eq ⊢
        have hidx := (hNodup.getElem_inj_iff).mp hb_eq
        have hsum_le : m + s + 1 ≤ n := by omega
        rcases lt_or_eq_of_le hsum_le with hlt_n | heq_n
        · have hEqMod : (j₁ + (m + s + 1)) % n = (j₁ + r) % n := by
            have h1 : j₁ + m + s + 1 = j₁ + (m + s + 1) := by omega
            rwa [← h1]
          have heq_idx := hModInj j₁ (m + s + 1) r hj₁_lt hlt_n (by omega) hEqMod
          omega
        · rw [← hb_eq]
          have h1 : j₁ + m + s + 1 = j₁ + n := by omega
          have h2 : (j₁ + m + s + 1) % n = j₁ := by
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj₁_lt]
          simp only [h2]

  have hS3 :
      (∀ v ∈ annSurfVerts S, ∀ t ∈ S,
        v ∈ annTriSet t → v ∈ ({t.1, t.2.1, t.2.2} : Set R3)) ∧
      (∀ q_pred : AnnTri3 → Bool,
        let K_le := S.filter q_pred
        let K_gt := S.filter (fun t => !q_pred t)
        (∀ v ∈ annSurfVerts K_le, IsValidVertexFan (annLinkArrows K_le v) v) →
        (∀ v ∈ annSurfVerts K_gt, IsValidVertexFan (annLinkArrows K_gt v) v) →
        (∀ v ∈ annSurfVerts K_le, v ∈ annSurfVerts K_gt →
          ∃! u : R3, (v, u) ∈ annDirEdges K_le ∧ (u, v) ∈ annDirEdges K_gt) →
        IsOrientedTriSurf2 K_le ∧
        IsOrientedTriSurf2 K_gt ∧
        annNegTwoChi S = annNegTwoChi K_le + annNegTwoChi K_gt ∧
        annBdryCarrier K_le =
          {y : R3 | ∃ e ∈ annBdryEdges S, e ∈ annDirEdges K_le ∧ y ∈ segment ℝ e.1 e.2} ∪
          (annSurfCarrier K_le ∩ annSurfCarrier K_gt) ∧
        annBdryCarrier K_gt =
          {y : R3 | ∃ e ∈ annBdryEdges S, e ∈ annDirEdges K_gt ∧ y ∈ segment ℝ e.1 e.2} ∪
          (annSurfCarrier K_le ∩ annSurfCarrier K_gt)) := by
    have hMemVerts : ∀ (K : List AnnTri3) (v : R3),
        v ∈ annSurfVerts K ↔ ∃ t ∈ K, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro K v
      change v ∈ @List.dedup R3 (Classical.decEq R3) (K.flatMap fun t => [t.1, t.2.1, t.2.2]) ↔ _
      rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hNodupVerts : ∀ K : List AnnTri3, (annSurfVerts K).Nodup := by
      intro K
      exact @List.nodup_dedup R3 (Classical.decEq R3) _
    have hVertPersist : ∀ v ∈ annSurfVerts S, ∀ t ∈ S,
        v ∈ annTriSet t → v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro v hv t ht hv_in
      rcases (hMemVerts S v).mp hv with ⟨t₀, ht₀, hv_set0⟩
      have hv_tri0 : v ∈ annTriSet t₀ := subset_convexHull ℝ _ hv_set0
      have hv_inter : v ∈ convexHull ℝ (({t.1, t.2.1, t.2.2} : Set R3) ∩ {t₀.1, t₀.2.1, t₀.2.2}) := by
        rw [← hOri.2.2.2.1 t ht t₀ ht₀]
        exact ⟨hv_in, hv_tri0⟩
      by_contra hv_not
      rcases hv_set0 with hv1 | hv2 | hv3
      · have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ∩ {t₀.1, t₀.2.1, t₀.2.2} ⊆ {t₀.2.1, t₀.2.2} := by
          rintro x ⟨hx1, hx2⟩
          rcases hx2 with hx_eq | hrest
          · exfalso; rw [← hv1] at hx_eq; rw [hx_eq] at hx1; exact hv_not hx1
          · exact hrest
        have hv_sp : t₀.1 ∈ affineSpan ℝ ({t₀.2.1, t₀.2.2} : Set R3) := by
          rw [← hv1]
          exact convexHull_subset_affineSpan _ (convexHull_mono hSub hv_inter)
        exact hOri.2.2.1 t₀ ht₀ (collinear_insert_of_mem_affineSpan_pair hv_sp)
      · have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ∩ {t₀.1, t₀.2.1, t₀.2.2} ⊆ {t₀.1, t₀.2.2} := by
          rintro x ⟨hx1, hx2⟩
          rcases hx2 with rfl | hx_eq | rfl
          · simp
          · exfalso; rw [← hv2] at hx_eq; rw [hx_eq] at hx1; exact hv_not hx1
          · simp
        have hv_sp : t₀.2.1 ∈ affineSpan ℝ ({t₀.1, t₀.2.2} : Set R3) := by
          rw [← hv2]
          exact convexHull_subset_affineSpan _ (convexHull_mono hSub hv_inter)
        have hCol : Collinear ℝ ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) := by
          have hEqSet : ({t₀.2.1, t₀.1, t₀.2.2} : Set R3) = {t₀.1, t₀.2.1, t₀.2.2} := by
            ext x; simp; tauto
          rw [← hEqSet]
          exact collinear_insert_of_mem_affineSpan_pair hv_sp
        exact hOri.2.2.1 t₀ ht₀ hCol
      · have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ∩ {t₀.1, t₀.2.1, t₀.2.2} ⊆ {t₀.1, t₀.2.1} := by
          rintro x ⟨hx1, hx2⟩
          rcases hx2 with rfl | rfl | hx_eq
          · simp
          · simp
          · exfalso; rw [← hv3] at hx_eq; rw [hx_eq] at hx1; exact hv_not hx1
        have hv_sp : t₀.2.2 ∈ affineSpan ℝ ({t₀.1, t₀.2.1} : Set R3) := by
          rw [← hv3]
          exact convexHull_subset_affineSpan _ (convexHull_mono hSub hv_inter)
        have hCol : Collinear ℝ ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) := by
          have hEqSet : ({t₀.2.2, t₀.1, t₀.2.1} : Set R3) = {t₀.1, t₀.2.1, t₀.2.2} := by
            ext x; simp; tauto
          rw [← hEqSet]
          exact collinear_insert_of_mem_affineSpan_pair hv_sp
        exact hOri.2.2.1 t₀ ht₀ hCol

    refine ⟨hVertPersist, ?_⟩
    intro q_pred K_le K_gt hFan_le hFan_gt hUnique
    have hFilterPerm : ∀ {α : Type} (L : List α) (q : α → Bool),
        (L.filter q ++ L.filter (fun x => !q x)).Perm L := by
      intro α L q
      induction L with
      | nil => exact List.Perm.nil
      | cons x xs ih =>
        cases hq : q x
        · simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          exact List.perm_middle.trans (ih.cons x)
        · simp only [List.filter_cons, hq, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
          exact ih.cons x
    have hFlatFilterPerm : ∀ {α β : Type} (L : List α) (q : α → Bool) (f : α → List β),
        ((L.filter q).flatMap f ++ (L.filter (fun x => !q x)).flatMap f).Perm (L.flatMap f) := by
      intro α β L q f
      induction L with
      | nil => exact List.Perm.nil
      | cons x xs ih =>
        cases hq : q x
        · simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
            List.flatMap_cons]
          have hMid : ((xs.filter q).flatMap f ++ (f x ++ (xs.filter (fun y => !q y)).flatMap f)).Perm
              (f x ++ ((xs.filter q).flatMap f ++ (xs.filter (fun y => !q y)).flatMap f)) := by
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.perm_append_comm.append_right _
          exact hMid.trans (ih.append_left (f x))
        · simp only [List.filter_cons, hq, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
            List.flatMap_cons, List.append_assoc]
          exact ih.append_left (f x)

    have hPerm_S : (K_le ++ K_gt).Perm S := hFilterPerm S q_pred
    have hLen_S : K_le.length + K_gt.length = S.length := by
      have h := hPerm_S.length_eq; rw [List.length_append] at h; exact h
    have hPerm_D : (annDirEdges K_le ++ annDirEdges K_gt).Perm (annDirEdges S) :=
      hFlatFilterPerm S q_pred (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])
    rcases List.nodup_append.mp (hPerm_D.nodup_iff.mpr hOri.2.1) with
      ⟨hNodup_Dle, hNodup_Dgt, hDisj_D⟩
    have hSub_le : ∀ t ∈ K_le, t ∈ S := fun _ ht => (List.mem_filter.mp ht).1
    have hSub_gt : ∀ t ∈ K_gt, t ∈ S := fun _ ht => (List.mem_filter.mp ht).1
    have hOri_le : IsOrientedTriSurf2 K_le :=
      ⟨hOri.1.filter _, hNodup_Dle, fun t ht => hOri.2.2.1 t (hSub_le t ht),
        fun t₁ ht₁ t₂ ht₂ => hOri.2.2.2.1 t₁ (hSub_le t₁ ht₁) t₂ (hSub_le t₂ ht₂), hFan_le⟩
    have hOri_gt : IsOrientedTriSurf2 K_gt :=
      ⟨hOri.1.filter _, hNodup_Dgt, fun t ht => hOri.2.2.1 t (hSub_gt t ht),
        fun t₁ ht₁ t₂ ht₂ => hOri.2.2.2.1 t₁ (hSub_gt t₁ ht₁) t₂ (hSub_gt t₂ ht₂), hFan_gt⟩

    have hVertsUnion : ∀ v : R3,
        v ∈ annSurfVerts S ↔ v ∈ annSurfVerts K_le ∨ v ∈ annSurfVerts K_gt := by
      intro v
      rw [hMemVerts, hMemVerts, hMemVerts]
      constructor
      · rintro ⟨t, ht, hv⟩
        have hmem := hPerm_S.mem_iff.mpr ht
        rcases List.mem_append.mp hmem with h1 | h2
        · exact Or.inl ⟨t, h1, hv⟩
        · exact Or.inr ⟨t, h2, hv⟩
      · rintro (⟨t, ht, hv⟩ | ⟨t, ht, hv⟩)
        · exact ⟨t, hSub_le t ht, hv⟩
        · exact ⟨t, hSub_gt t ht, hv⟩

    let V_cap : List R3 := (annSurfVerts K_le).filter (fun v => decide (v ∈ annSurfVerts K_gt))
    let V_gt_only : List R3 := (annSurfVerts K_gt).filter (fun v => decide (v ∉ annSurfVerts K_le))
    have hNodup_Vcap : V_cap.Nodup := (hNodupVerts K_le).filter _
    have hNodup_Vgtonly : V_gt_only.Nodup := (hNodupVerts K_gt).filter _
    have hPerm_VS : (annSurfVerts K_le ++ V_gt_only).Perm (annSurfVerts S) := by
      have hnd : (annSurfVerts K_le ++ V_gt_only).Nodup := by
        refine List.nodup_append.mpr ⟨hNodupVerts K_le, hNodup_Vgtonly, ?_⟩
        intro a ha b hb hEq
        subst hEq
        have hb' := decide_eq_true_iff.mp (List.mem_filter.mp hb).2
        exact hb' ha
      refine List.perm_of_nodup_nodup_toFinset_eq hnd (hNodupVerts S) ?_
      ext v
      simp only [List.mem_toFinset, List.mem_append, V_gt_only, List.mem_filter, decide_eq_true_iff,
        hVertsUnion]
      tauto
    have hPerm_Vgt : (V_cap ++ V_gt_only).Perm (annSurfVerts K_gt) := by
      have hnd : (V_cap ++ V_gt_only).Nodup := by
        refine List.nodup_append.mpr ⟨hNodup_Vcap, hNodup_Vgtonly, ?_⟩
        intro a ha b hb hEq
        subst hEq
        have ha' := (List.mem_filter.mp ha).1
        have hb' := decide_eq_true_iff.mp (List.mem_filter.mp hb).2
        exact hb' ha'
      refine List.perm_of_nodup_nodup_toFinset_eq hnd (hNodupVerts K_gt) ?_
      ext v
      simp only [List.mem_toFinset, List.mem_append, V_cap, V_gt_only, List.mem_filter,
        decide_eq_true_iff]
      tauto
    have hLen_VS : (annSurfVerts K_le).length + V_gt_only.length = (annSurfVerts S).length := by
      have h := hPerm_VS.length_eq; rw [List.length_append] at h; exact h
    have hLen_Vgt : V_cap.length + V_gt_only.length = (annSurfVerts K_gt).length := by
      have h := hPerm_Vgt.length_eq; rw [List.length_append] at h; exact h

    have hD_iff : ∀ e : R3 × R3,
        e ∈ annDirEdges S ↔ e ∈ annDirEdges K_le ∨ e ∈ annDirEdges K_gt := by
      intro e
      rw [← hPerm_D.mem_iff, List.mem_append]
    have hMemBdry : ∀ (K : List AnnTri3) (e : R3 × R3),
        e ∈ annBdryEdges K ↔ e ∈ annDirEdges K ∧ (e.2, e.1) ∉ annDirEdges K := by
      intro K e
      dsimp only [annBdryEdges]
      rw [List.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (@decide_eq_true_iff _ (Classical.propDecidable _)).mp h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h2⟩⟩

    let B_le_old : List (R3 × R3) := (annBdryEdges S).filter (fun e => decide (e ∈ annDirEdges K_le))
    let B_gt_old : List (R3 × R3) := (annBdryEdges S).filter (fun e => decide (e ∈ annDirEdges K_gt))
    let E_12 : List (R3 × R3) :=
      (annDirEdges K_le).filter (fun e => decide ((e.2, e.1) ∈ annDirEdges K_gt))
    let E_21 : List (R3 × R3) :=
      (annDirEdges K_gt).filter (fun e => decide ((e.2, e.1) ∈ annDirEdges K_le))

    have hNodup_BS : (annBdryEdges S).Nodup := hOri.2.1.filter _
    have hNodup_Ble : (annBdryEdges K_le).Nodup := hNodup_Dle.filter _
    have hNodup_Bgt : (annBdryEdges K_gt).Nodup := hNodup_Dgt.filter _
    have hNodup_Ble_old : B_le_old.Nodup := hNodup_BS.filter _
    have hNodup_Bgt_old : B_gt_old.Nodup := hNodup_BS.filter _
    have hNodup_E12 : E_12.Nodup := hNodup_Dle.filter _
    have hNodup_E21 : E_21.Nodup := hNodup_Dgt.filter _

    have hPerm_BS : (B_le_old ++ B_gt_old).Perm (annBdryEdges S) := by
      have hnd : (B_le_old ++ B_gt_old).Nodup := by
        refine List.nodup_append.mpr ⟨hNodup_Ble_old, hNodup_Bgt_old, ?_⟩
        intro a ha b hb hEq
        subst hEq
        have ha' := decide_eq_true_iff.mp (List.mem_filter.mp ha).2
        have hb' := decide_eq_true_iff.mp (List.mem_filter.mp hb).2
        exact hDisj_D a ha' a hb' rfl
      refine List.perm_of_nodup_nodup_toFinset_eq hnd hNodup_BS ?_
      ext e
      simp only [List.mem_toFinset, List.mem_append, B_le_old, B_gt_old, List.mem_filter,
        decide_eq_true_iff, hMemBdry, hD_iff]
      tauto

    have hPerm_Ble : (B_le_old ++ E_12).Perm (annBdryEdges K_le) := by
      have hnd : (B_le_old ++ E_12).Nodup := by
        refine List.nodup_append.mpr ⟨hNodup_Ble_old, hNodup_E12, ?_⟩
        intro a ha b hb hEq
        subst hEq
        have haB := (hMemBdry S a).mp (List.mem_filter.mp ha).1
        have hbG := decide_eq_true_iff.mp (List.mem_filter.mp hb).2
        exact haB.2 ((hD_iff _).mpr (Or.inr hbG))
      refine List.perm_of_nodup_nodup_toFinset_eq hnd hNodup_Ble ?_
      ext e
      simp only [List.mem_toFinset, List.mem_append, B_le_old, E_12, List.mem_filter,
        decide_eq_true_iff, hMemBdry, hD_iff]
      constructor
      · rintro (⟨⟨heD, hnot⟩, heL⟩ | ⟨heL, hswapG⟩)
        · exact ⟨heL, fun hswapL => hnot (Or.inl hswapL)⟩
        · exact ⟨heL, fun hswapL => hDisj_D _ hswapL _ hswapG rfl⟩
      · rintro ⟨heL, hnotL⟩
        by_cases hswapG : (e.2, e.1) ∈ annDirEdges K_gt
        · exact Or.inr ⟨heL, hswapG⟩
        · refine Or.inl ⟨⟨Or.inl heL, ?_⟩, heL⟩
          rintro (h1 | h2)
          · exact hnotL h1
          · exact hswapG h2

    have hPerm_Bgt : (B_gt_old ++ E_21).Perm (annBdryEdges K_gt) := by
      have hnd : (B_gt_old ++ E_21).Nodup := by
        refine List.nodup_append.mpr ⟨hNodup_Bgt_old, hNodup_E21, ?_⟩
        intro a ha b hb hEq
        subst hEq
        have haB := (hMemBdry S a).mp (List.mem_filter.mp ha).1
        have hbL := decide_eq_true_iff.mp (List.mem_filter.mp hb).2
        exact haB.2 ((hD_iff _).mpr (Or.inl hbL))
      refine List.perm_of_nodup_nodup_toFinset_eq hnd hNodup_Bgt ?_
      ext e
      simp only [List.mem_toFinset, List.mem_append, B_gt_old, E_21, List.mem_filter,
        decide_eq_true_iff, hMemBdry, hD_iff]
      constructor
      · rintro (⟨⟨heD, hnot⟩, heG⟩ | ⟨heG, hswapL⟩)
        · exact ⟨heG, fun hswapG => hnot (Or.inr hswapG)⟩
        · exact ⟨heG, fun hswapG => hDisj_D _ hswapL _ hswapG rfl⟩
      · rintro ⟨heG, hnotG⟩
        by_cases hswapL : (e.2, e.1) ∈ annDirEdges K_le
        · exact Or.inr ⟨heG, hswapL⟩
        · refine Or.inl ⟨⟨Or.inr heG, ?_⟩, heG⟩
          rintro (h1 | h2)
          · exact hswapL h1
          · exact hnotG h2

    have hPerm_Swap : (E_12.map Prod.swap).Perm E_21 := by
      have hnd : (E_12.map Prod.swap).Nodup := hNodup_E12.map Prod.swap_injective
      refine List.perm_of_nodup_nodup_toFinset_eq hnd hNodup_E21 ?_
      ext ⟨a, b⟩
      simp only [List.mem_toFinset, List.mem_map, E_12, E_21, List.mem_filter, decide_eq_true_iff,
        Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨x, y, ⟨hxyL, hyxG⟩, rfl, rfl⟩
        exact ⟨hyxG, hxyL⟩
      · rintro ⟨habG, hbaL⟩
        exact ⟨b, a, ⟨hbaL, habG⟩, rfl, rfl⟩

    have hEdgeVerts : ∀ (K : List AnnTri3) (e : R3 × R3),
        e ∈ annDirEdges K → e.1 ∈ annSurfVerts K ∧ e.2 ∈ annSurfVerts K := by
      intro K e he
      dsimp only [annDirEdges] at he
      rcases List.mem_flatMap.mp he with ⟨t, ht, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rw [hMemVerts, hMemVerts]
      rcases hmem with rfl | rfl | rfl
      · exact ⟨⟨t, ht, by simp⟩, ⟨t, ht, by simp⟩⟩
      · exact ⟨⟨t, ht, by simp⟩, ⟨t, ht, by simp⟩⟩
      · exact ⟨⟨t, ht, by simp⟩, ⟨t, ht, by simp⟩⟩

    have hPerm_E12_Vcap : (E_12.map Prod.fst).Perm V_cap := by
      have hnd : (E_12.map Prod.fst).Nodup := by
        refine (List.nodup_map_iff_inj_on hNodup_E12).mpr ?_
        rintro ⟨v₁, u₁⟩ h1 ⟨v₂, u₂⟩ h2 hfst
        dsimp only at hfst
        subst hfst
        have h1L := (List.mem_filter.mp h1).1
        have h1G := decide_eq_true_iff.mp (List.mem_filter.mp h1).2
        have h2L := (List.mem_filter.mp h2).1
        have h2G := decide_eq_true_iff.mp (List.mem_filter.mp h2).2
        have hvL := (hEdgeVerts K_le _ h1L).1
        have hvG := (hEdgeVerts K_gt _ h1G).2
        obtain ⟨u, _, hu_uniq⟩ := hUnique v₁ hvL hvG
        have hu1 : u₁ = u := hu_uniq u₁ ⟨h1L, h1G⟩
        have hu2 : u₂ = u := hu_uniq u₂ ⟨h2L, h2G⟩
        rw [hu1, hu2]
      refine List.perm_of_nodup_nodup_toFinset_eq hnd hNodup_Vcap ?_
      ext v
      simp only [List.mem_toFinset, List.mem_map, E_12, V_cap, List.mem_filter, decide_eq_true_iff,
        Prod.exists]
      constructor
      · rintro ⟨v', u, ⟨hL, hG⟩, rfl⟩
        exact ⟨(hEdgeVerts K_le _ hL).1, (hEdgeVerts K_gt _ hG).2⟩
      · rintro ⟨hvL, hvG⟩
        obtain ⟨u, ⟨hL, hG⟩, _⟩ := hUnique v hvL hvG
        exact ⟨v, u, ⟨hL, hG⟩, rfl⟩

    have hLen_BS : B_le_old.length + B_gt_old.length = (annBdryEdges S).length := by
      have h := hPerm_BS.length_eq; rw [List.length_append] at h; exact h
    have hLen_Ble : B_le_old.length + E_12.length = (annBdryEdges K_le).length := by
      have h := hPerm_Ble.length_eq; rw [List.length_append] at h; exact h
    have hLen_Bgt : B_gt_old.length + E_21.length = (annBdryEdges K_gt).length := by
      have h := hPerm_Bgt.length_eq; rw [List.length_append] at h; exact h
    have hLen_Swap : E_12.length = E_21.length := by
      have h := hPerm_Swap.length_eq; rw [List.length_map] at h; exact h
    have hLen_EV : E_12.length = V_cap.length := by
      have h := hPerm_E12_Vcap.length_eq; rw [List.length_map] at h; exact h

    have hChi : annNegTwoChi S = annNegTwoChi K_le + annNegTwoChi K_gt := by
      dsimp only [annNegTwoChi]
      omega

    have hEdgeSegSub : ∀ (K : List AnnTri3) (e : R3 × R3),
        e ∈ annDirEdges K → segment ℝ e.1 e.2 ⊆ annSurfCarrier K := by
      intro K e he y hy
      dsimp only [annDirEdges] at he
      rcases List.mem_flatMap.mp he with ⟨t, ht, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      refine ⟨t, ht, ?_⟩
      rw [← convexHull_pair] at hy
      refine convexHull_mono ?_ hy
      rcases hmem with rfl | rfl | rfl <;> (rintro x (rfl | rfl) <;> simp)

    have hTriDist : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
      intro t ht
      refine ⟨?_, ?_, ?_⟩
      · intro hEq
        have hPair : ({t.1, t.2.1, t.2.2} : Set R3) = {t.2.1, t.2.2} := by
          rw [hEq]; ext x; simp
        have hCol : Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
          rw [hPair]; exact collinear_pair ℝ t.2.1 t.2.2
        exact hOri.2.2.1 t ht hCol
      · intro hEq
        have hPair : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by
          rw [hEq]; ext x; simp
        have hCol : Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
          rw [hPair]; exact collinear_pair ℝ t.1 t.2.2
        exact hOri.2.2.1 t ht hCol
      · intro hEq
        have hPair : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.1} := by
          rw [hEq]; ext x; simp; tauto
        have hCol : Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
          rw [hPair]; exact collinear_pair ℝ t.1 t.2.1
        exact hOri.2.2.1 t ht hCol

    have hPairInV2 : ∀ (t₂ : AnnTri3), t₂ ∈ K_gt →
        ∀ u₁ u₂ : R3, u₁ ≠ u₂ →
        u₁ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) →
        u₂ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) →
        (u₁, u₂) ∈ annDirEdges K_le →
        (u₁, u₂) ∈ E_12 := by
      intro t₂ ht₂ u₁ u₂ hne12 hu1 hu2 heL
      have hInT2 : (u₁, u₂) ∈ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] ∨
          (u₂, u₁) ∈ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] := by
        rcases hu1 with rfl | rfl | rfl <;> rcases hu2 with rfl | rfl | rfl
        · exact False.elim (hne12 rfl)
        · exact Or.inl (by simp)
        · exact Or.inr (by simp)
        · exact Or.inr (by simp)
        · exact False.elim (hne12 rfl)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr (by simp)
        · exact False.elim (hne12 rfl)
      rcases hInT2 with hSame | hOpp
      · have heG : (u₁, u₂) ∈ annDirEdges K_gt := List.mem_flatMap.mpr ⟨t₂, ht₂, hSame⟩
        exact False.elim (hDisj_D _ heL _ heG rfl)
      · have hswapG : (u₂, u₁) ∈ annDirEdges K_gt := List.mem_flatMap.mpr ⟨t₂, ht₂, hOpp⟩
        exact List.mem_filter.mpr ⟨heL, decide_eq_true_iff.mpr hswapG⟩

    have hSeamEq : {y : R3 | ∃ e ∈ E_12, y ∈ segment ℝ e.1 e.2} =
        annSurfCarrier K_le ∩ annSurfCarrier K_gt := by
      apply Set.Subset.antisymm
      · rintro y ⟨e, he, hy⟩
        have heL := (List.mem_filter.mp he).1
        have heG := decide_eq_true_iff.mp (List.mem_filter.mp he).2
        refine ⟨hEdgeSegSub K_le e heL hy, ?_⟩
        rw [segment_symm] at hy
        exact hEdgeSegSub K_gt (e.2, e.1) heG hy
      · rintro y ⟨⟨t₁, ht₁, hy₁⟩, ⟨t₂, ht₂, hy₂⟩⟩
        let a := t₁.1; let b := t₁.2.1; let c := t₁.2.2
        let V₂ : Set R3 := {t₂.1, t₂.2.1, t₂.2.2}
        have ht₁S : t₁ ∈ S := hSub_le t₁ ht₁
        have ht₂S : t₂ ∈ S := hSub_gt t₂ ht₂
        rcases hTriDist t₁ ht₁S with ⟨hab, hbc, hca⟩
        have hy_inter : y ∈ convexHull ℝ (({a, b, c} : Set R3) ∩ V₂) := by
          dsimp only [a, b, c, V₂]
          rw [← hOri.2.2.2.1 t₁ ht₁S t₂ ht₂S]
          exact ⟨hy₁, hy₂⟩
        have he_ab : (a, b) ∈ annDirEdges K_le :=
          List.mem_flatMap.mpr ⟨t₁, ht₁, by dsimp [a, b]; simp⟩
        have he_bc : (b, c) ∈ annDirEdges K_le :=
          List.mem_flatMap.mpr ⟨t₁, ht₁, by dsimp [b, c]; simp⟩
        have he_ca : (c, a) ∈ annDirEdges K_le :=
          List.mem_flatMap.mpr ⟨t₁, ht₁, by dsimp [c, a]; simp⟩
        have hSingle : ∀ v₀ : R3, v₀ ∈ ({a, b, c} : Set R3) → v₀ ∈ V₂ →
            ∃ e ∈ E_12, v₀ ∈ segment ℝ e.1 e.2 := by
          intro v₀ hv1 hv2
          have hvL : v₀ ∈ annSurfVerts K_le := (hMemVerts K_le v₀).mpr ⟨t₁, ht₁, hv1⟩
          have hvG : v₀ ∈ annSurfVerts K_gt := (hMemVerts K_gt v₀).mpr ⟨t₂, ht₂, hv2⟩
          obtain ⟨u, ⟨hL, hG⟩, _⟩ := hUnique v₀ hvL hvG
          exact ⟨(v₀, u), List.mem_filter.mpr ⟨hL, decide_eq_true_iff.mpr hG⟩,
            left_mem_segment ℝ v₀ u⟩
        by_cases ha : a ∈ V₂ <;> by_cases hb : b ∈ V₂ <;> by_cases hc : c ∈ V₂
        · exfalso
          have hAll2 : (a, b) ∈ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] ∨
              (b, a) ∈ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] := by
            rcases ha with h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2
            · exact False.elim (hab (h1.trans h2.symm))
            · rw [h1, h2]; exact Or.inl (by simp)
            · rw [h1, h2]; exact Or.inr (by simp)
            · rw [h1, h2]; exact Or.inr (by simp)
            · exact False.elim (hab (h1.trans h2.symm))
            · rw [h1, h2]; exact Or.inl (by simp)
            · rw [h1, h2]; exact Or.inl (by simp)
            · rw [h1, h2]; exact Or.inr (by simp)
            · exact False.elim (hab (h1.trans h2.symm))
          rcases hAll2 with hSame | hOpp
          · exact hDisj_D _ he_ab _ (List.mem_flatMap.mpr ⟨t₂, ht₂, hSame⟩) rfl
          · have ht2_rot : t₂ = (b, a, c) ∨ t₂ = (c, b, a) ∨ t₂ = (a, c, b) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hOpp
              rcases hOpp with ⟨hb1, ha2⟩ | ⟨hb2, ha3⟩ | ⟨hb3, ha1⟩
              · rcases hc with hc1 | hc2 | hc3
                · exact False.elim (hbc (hb1.trans hc1.symm))
                · exact False.elim (hca (hc2.trans ha2.symm))
                · left; ext1; exact hb1.symm; ext1; exact ha2.symm; exact hc3.symm
              · rcases hc with hc1 | hc2 | hc3
                · right; left; ext1; exact hc1.symm; ext1; exact hb2.symm; exact ha3.symm
                · exact False.elim (hbc (hb2.trans hc2.symm))
                · exact False.elim (hca (hc3.trans ha3.symm))
              · rcases hc with hc1 | hc2 | hc3
                · exact False.elim (hca (hc1.trans ha1.symm))
                · right; right; ext1; exact ha1.symm; ext1; exact hc2.symm; exact hb3.symm
                · exact False.elim (hbc (hb3.trans hc3.symm))
            have hbc_lk : (b, c) ∈ annLinkArrows S a := by
              dsimp only [annLinkArrows]
              refine List.mem_filterMap.mpr ⟨t₁, ht₁S, ?_⟩
              have ha1 : a = t₁.1 := rfl
              simp only [ha1, decide_true, ↓reduceIte]
              rfl
            have hcb_lk : (c, b) ∈ annLinkArrows S a := by
              dsimp only [annLinkArrows]
              refine List.mem_filterMap.mpr ⟨t₂, ht₂S, ?_⟩
              have hne_ab : a ≠ b := hab
              have hne_ac : a ≠ c := hca.symm
              rcases ht2_rot with rfl | rfl | rfl
              · simp [hne_ab]
              · simp [hne_ac, hne_ab]
              · simp
            have haS : a ∈ annSurfVerts S := (hMemVerts S a).mpr ⟨t₁, ht₁S, by simp [a]⟩
            obtain ⟨us, hus_nd, _, hFanS⟩ := hOri.2.2.2.2 a haS
            rcases hFanS with ⟨hlen3, hperm_c⟩ | ⟨hlen2, hperm_l⟩
            · rcases List.mem_map.mp (hperm_c.mem_iff.mp hbc_lk) with ⟨i, _, hi_eq⟩
              rcases List.mem_map.mp (hperm_c.mem_iff.mp hcb_lk) with ⟨j, _, hj_eq⟩
              have hi1 : us[i.val]'i.isLt = b := congrArg Prod.fst hi_eq
              have hi2 : us[(i.val + 1) % us.length]'(Nat.mod_lt _ (by omega)) = c :=
                congrArg Prod.snd hi_eq
              have hj1 : us[j.val]'j.isLt = c := congrArg Prod.fst hj_eq
              have hj2 : us[(j.val + 1) % us.length]'(Nat.mod_lt _ (by omega)) = b :=
                congrArg Prod.snd hj_eq
              have hji : j.val = (i.val + 1) % us.length :=
                (hus_nd.getElem_inj_iff).mp (hj1.trans hi2.symm)
              have hij : (j.val + 1) % us.length = i.val :=
                (hus_nd.getElem_inj_iff).mp (hj2.trans hi1.symm)
              have hi_mod2 : (i.val + 2) % us.length = i.val := by
                have hstep : ((i.val + 1) % us.length + 1) % us.length = (i.val + 2) % us.length := by
                  rw [Nat.mod_add_mod]
                rw [← hstep, ← hji, hij]
              by_cases hlt : i.val + 2 < us.length
              · rw [Nat.mod_eq_of_lt hlt] at hi_mod2; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hi_mod2; omega
            · rcases List.mem_map.mp (hperm_l.mem_iff.mp hbc_lk) with ⟨i, _, hi_eq⟩
              rcases List.mem_map.mp (hperm_l.mem_iff.mp hcb_lk) with ⟨j, _, hj_eq⟩
              have hi1 : us[i.val]'(by omega) = b := congrArg Prod.fst hi_eq
              have hi2 : us[i.val + 1]'(by omega) = c := congrArg Prod.snd hi_eq
              have hj1 : us[j.val]'(by omega) = c := congrArg Prod.fst hj_eq
              have hj2 : us[j.val + 1]'(by omega) = b := congrArg Prod.snd hj_eq
              have hji : j.val = i.val + 1 := (hus_nd.getElem_inj_iff).mp (hj1.trans hi2.symm)
              have hij : j.val + 1 = i.val := (hus_nd.getElem_inj_iff).mp (hj2.trans hi1.symm)
              omega
        · have hEq : ({a, b, c} : Set R3) ∩ V₂ = {a, b} := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨rfl | rfl | rfl, hx⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact False.elim (hc hx)
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, ha⟩
              · exact ⟨Or.inr (Or.inl rfl), hb⟩
          rw [hEq, convexHull_pair] at hy_inter
          exact ⟨(a, b), hPairInV2 t₂ ht₂ a b hab ha hb he_ab, hy_inter⟩
        · have hEq : ({a, b, c} : Set R3) ∩ V₂ = {c, a} := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨rfl | rfl | rfl, hx⟩
              · exact Or.inr rfl
              · exact False.elim (hb hx)
              · exact Or.inl rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inr rfl), hc⟩
              · exact ⟨Or.inl rfl, ha⟩
          rw [hEq, convexHull_pair] at hy_inter
          exact ⟨(c, a), hPairInV2 t₂ ht₂ c a hca hc ha he_ca, hy_inter⟩
        · have hEq : ({a, b, c} : Set R3) ∩ V₂ = {a} := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨rfl | rfl | rfl, hx⟩
              · rfl
              · exact False.elim (hb hx)
              · exact False.elim (hc hx)
            · rintro rfl; exact ⟨Or.inl rfl, ha⟩
          rw [hEq, convexHull_singleton, Set.mem_singleton_iff] at hy_inter
          rw [hy_inter]
          exact hSingle a (by simp) ha
        · have hEq : ({a, b, c} : Set R3) ∩ V₂ = {b, c} := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨rfl | rfl | rfl, hx⟩
              · exact False.elim (ha hx)
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), hb⟩
              · exact ⟨Or.inr (Or.inr rfl), hc⟩
          rw [hEq, convexHull_pair] at hy_inter
          exact ⟨(b, c), hPairInV2 t₂ ht₂ b c hbc hb hc he_bc, hy_inter⟩
        · have hEq : ({a, b, c} : Set R3) ∩ V₂ = {b} := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨rfl | rfl | rfl, hx⟩
              · exact False.elim (ha hx)
              · rfl
              · exact False.elim (hc hx)
            · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hb⟩
          rw [hEq, convexHull_singleton, Set.mem_singleton_iff] at hy_inter
          rw [hy_inter]
          exact hSingle b (by simp) hb
        · have hEq : ({a, b, c} : Set R3) ∩ V₂ = {c} := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨rfl | rfl | rfl, hx⟩
              · exact False.elim (ha hx)
              · exact False.elim (hb hx)
              · rfl
            · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hc⟩
          rw [hEq, convexHull_singleton, Set.mem_singleton_iff] at hy_inter
          rw [hy_inter]
          exact hSingle c (by simp) hc
        · have hEq : ({a, b, c} : Set R3) ∩ V₂ = ∅ := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false]
            rintro ⟨rfl | rfl | rfl, hx⟩
            · exact ha hx
            · exact hb hx
            · exact hc hx
          rw [hEq, convexHull_empty] at hy_inter
          exact False.elim hy_inter

    have hBdry_le : annBdryCarrier K_le =
        {y : R3 | ∃ e ∈ annBdryEdges S, e ∈ annDirEdges K_le ∧ y ∈ segment ℝ e.1 e.2} ∪
        (annSurfCarrier K_le ∩ annSurfCarrier K_gt) := by
      rw [← hSeamEq]
      ext y
      dsimp only [annBdryCarrier, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e, he, hy⟩
        rcases List.mem_append.mp (hPerm_Ble.symm.mem_iff.mp he) with h1 | h2
        · rcases List.mem_filter.mp h1 with ⟨heB, heL⟩
          exact Or.inl ⟨e, heB, decide_eq_true_iff.mp heL, hy⟩
        · exact Or.inr ⟨e, h2, hy⟩
      · rintro (⟨e, heB, heL, hy⟩ | ⟨e, he12, hy⟩)
        · exact ⟨e, hPerm_Ble.mem_iff.mp (List.mem_append_left _
            (List.mem_filter.mpr ⟨heB, decide_eq_true_iff.mpr heL⟩)), hy⟩
        · exact ⟨e, hPerm_Ble.mem_iff.mp (List.mem_append_right _ he12), hy⟩

    have hBdry_gt : annBdryCarrier K_gt =
        {y : R3 | ∃ e ∈ annBdryEdges S, e ∈ annDirEdges K_gt ∧ y ∈ segment ℝ e.1 e.2} ∪
        (annSurfCarrier K_le ∩ annSurfCarrier K_gt) := by
      rw [← hSeamEq]
      ext y
      dsimp only [annBdryCarrier, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e, he, hy⟩
        rcases List.mem_append.mp (hPerm_Bgt.symm.mem_iff.mp he) with h1 | h2
        · rcases List.mem_filter.mp h1 with ⟨heB, heG⟩
          exact Or.inl ⟨e, heB, decide_eq_true_iff.mp heG, hy⟩
        · rcases List.mem_map.mp (hPerm_Swap.symm.mem_iff.mp h2) with ⟨e', he12, hswap⟩
          refine Or.inr ⟨e', he12, ?_⟩
          have h1 : e.1 = e'.2 := congrArg Prod.fst hswap.symm
          have h2' : e.2 = e'.1 := congrArg Prod.snd hswap.symm
          rw [h1, h2', segment_symm] at hy
          exact hy
      · rintro (⟨e, heB, heG, hy⟩ | ⟨e, he12, hy⟩)
        · exact ⟨e, hPerm_Bgt.mem_iff.mp (List.mem_append_left _
            (List.mem_filter.mpr ⟨heB, decide_eq_true_iff.mpr heG⟩)), hy⟩
        · have h21 : (e.2, e.1) ∈ E_21 :=
            hPerm_Swap.mem_iff.mp (List.mem_map.mpr ⟨e, he12, rfl⟩)
          refine ⟨(e.2, e.1), hPerm_Bgt.mem_iff.mp (List.mem_append_right _ h21), ?_⟩
          dsimp only
          rwa [segment_symm]

    exact ⟨hOri_le, hOri_gt, hChi, hBdry_le, hBdry_gt⟩

  obtain ⟨hMiterNonConst, hTwoRays⟩ := hS1
  obtain ⟨hVertPersist, hSplitThm⟩ := hS3

  have hCol_right : ∀ z ∈ annSurfCarrier S, ℓ_buf ≤ Ψ z 0 →
      h_emb (Ψ z) = z ∧ Ψ z 0 ≤ c₁ ∧ max (|Ψ z 1 - p.1|) (|Ψ z 2 - p.2|) = r₀ := by
    intro z hzS hz0
    have hmem : z ∈ {w : R3 | w ∈ annSurfCarrier S ∧ ℓ_buf ≤ Ψ w 0} := ⟨hzS, hz0⟩
    rw [hCol] at hmem
    rcases hmem with ⟨x, ⟨hx_lo, hx_hi, hxm⟩, rfl⟩
    have hΨx : Ψ (h_emb x) = x := hLeft_col x hx_lo hx_hi hxm
    rw [hΨx]
    exact ⟨rfl, hx_hi, hxm⟩

  have hCol_in : ∀ x : R3, ℓ_buf ≤ x 0 → x 0 ≤ c₁ →
      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ →
      h_emb x ∈ annSurfCarrier S ∧ Ψ (h_emb x) = x := by
    intro x hx_lo hx_hi hxm
    have hmem : h_emb x ∈ h_emb '' {u : R3 | ℓ_buf ≤ u 0 ∧ u 0 ≤ c₁ ∧
        max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} := ⟨x, ⟨hx_lo, hx_hi, hxm⟩, rfl⟩
    rw [← hCol] at hmem
    exact ⟨hmem.1, hLeft_col x hx_lo hx_hi hxm⟩

  have hBdry_dichot : ∀ z ∈ annBdryCarrier S, Ψ z 0 < ℓ_buf ∨ Ψ z 0 = c₁ := by
    intro z hzB
    rcases lt_or_ge (Ψ z 0) ℓ_buf with hlt | hge
    · exact Or.inl hlt
    · have hmem : z ∈ {w : R3 | w ∈ annBdryCarrier S ∧ ℓ_buf ≤ Ψ w 0} := ⟨hzB, hge⟩
      rw [hBdry_col] at hmem
      rcases hmem with ⟨x, ⟨hx0_eq, hxm⟩, rfl⟩
      have hΨx : Ψ (h_emb x) = x :=
        hLeft_col x (by linarith) (le_of_eq hx0_eq) hxm
      exact Or.inr (by rw [hΨx, hx0_eq])

  let cTri : AnnTri3 → R3 := fun t =>
    AffineMap.lineMap t.1 (AffineMap.lineMap t.2.1 t.2.2 (1 / 2 : ℝ)) (2 / 3 : ℝ)
  have hcTri_mem : ∀ t : AnnTri3, cTri t ∈ annTriSet t := by
    intro t
    have hv1 : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hv2 : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hv3 : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hm : AffineMap.lineMap t.2.1 t.2.2 (1 / 2 : ℝ) ∈ annTriSet t := by
      rw [AffineMap.lineMap_apply_module]
      exact (convex_convexHull ℝ _) hv2 hv3 (by norm_num) (by norm_num) (by norm_num)
    dsimp only [cTri]
    rw [AffineMap.lineMap_apply_module]
    exact (convex_convexHull ℝ _) hv1 hm (by norm_num) (by norm_num) (by norm_num)

  have hcTri_ne_trim : ∀ t ∈ S, Ψ (cTri t) 0 ≠ ℓ_trim := by
    intro t ht hc_eq
    obtain ⟨A, hA⟩ := hAff_Ψ t ht
    have hv1 : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hv2 : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hv3 : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hm_mem : AffineMap.lineMap t.2.1 t.2.2 (1 / 2 : ℝ) ∈ annTriSet t := by
      rw [AffineMap.lineMap_apply_module]
      exact (convex_convexHull ℝ _) hv2 hv3 (by norm_num) (by norm_num) (by norm_num)
    have hc_avg : Ψ (cTri t) 0 = (Ψ t.1 0 + Ψ t.2.1 0 + Ψ t.2.2 0) / 3 := by
      rw [hA (hcTri_mem t)]
      dsimp only [cTri]
      rw [A.apply_lineMap, A.apply_lineMap,
        ← hA hv1, ← hA hv2, ← hA hv3,
        AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hVerts_eq : Ψ t.1 0 = ℓ_trim ∧ Ψ t.2.1 0 = ℓ_trim ∧ Ψ t.2.2 0 = ℓ_trim := by
      rcases hCut_trim t ht with hle | hge
      · have h1 := hle t.1 hv1; have h2 := hle t.2.1 hv2; have h3 := hle t.2.2 hv3
        exact ⟨by linarith, by linarith, by linarith⟩
      · have h1 := hge t.1 hv1; have h2 := hge t.2.1 hv2; have h3 := hge t.2.2 hv3
        exact ⟨by linarith, by linarith, by linarith⟩
    have hPlaneConv : Convex ℝ {y : R3 | A y 0 = ℓ_trim} := by
      intro x hx z hz a b _ _ hab
      have hx' : A x 0 = ℓ_trim := hx
      have hz' : A z 0 = ℓ_trim := hz
      have hlin : a • x + b • z = AffineMap.lineMap x z b := by
        rw [AffineMap.lineMap_apply_module]
        have ha : a = 1 - b := by linarith
        rw [ha]
      change A (a • x + b • z) 0 = ℓ_trim
      rw [hlin, A.apply_lineMap, AffineMap.lineMap_apply_module]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx', hz']
      ring
    have hSubPlane : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ {y : R3 | A y 0 = ℓ_trim} := by
      rintro y (rfl | rfl | rfl)
      · change A t.1 0 = ℓ_trim; rw [← hA hv1]; exact hVerts_eq.1
      · change A t.2.1 0 = ℓ_trim; rw [← hA hv2]; exact hVerts_eq.2.1
      · change A t.2.2 0 = ℓ_trim; rw [← hA hv3]; exact hVerts_eq.2.2
    have hConst0 : ∀ y ∈ annTriSet t, Ψ y 0 = ℓ_trim := by
      intro y hy
      rw [hA hy]
      exact convexHull_min hSubPlane hPlaneConv hy
    have hInj_t : Set.InjOn Ψ (annTriSet t) := by
      intro y₁ hy₁ y₂ hy₂ hΨeq
      have hr₁ := (hCol_right y₁ ⟨t, ht, hy₁⟩ (by rw [hConst0 y₁ hy₁]; linarith)).1
      have hr₂ := (hCol_right y₂ ⟨t, ht, hy₂⟩ (by rw [hConst0 y₂ hy₂]; linarith)).1
      calc y₁ = h_emb (Ψ y₁) := hr₁.symm
        _ = h_emb (Ψ y₂) := by rw [hΨeq]
        _ = y₂ := hr₂
    have hMax_t : ∀ y ∈ annTriSet t, max (|Ψ y 1 - p.1|) (|Ψ y 2 - p.2|) = r₀ := by
      intro y hy
      exact (hCol_right y ⟨t, ht, hy⟩ (by rw [hConst0 y hy]; linarith)).2.2
    exact hMiterNonConst t Ψ A (hOri.2.2.1 t ht) hInj_t hA hMax_t
      (hMiter t ht).1 (hMiter t ht).2 hConst0

  let p_le : AnnTri3 → Bool := fun t => decide (Ψ (cTri t) 0 < ℓ_trim)
  let K_le : List AnnTri3 := S.filter p_le
  let K_gt : List AnnTri3 := S.filter (fun t => !p_le t)
  have hSub_le : ∀ t ∈ K_le, t ∈ S := fun _ ht => (List.mem_filter.mp ht).1
  have hSub_gt : ∀ t ∈ K_gt, t ∈ S := fun _ ht => (List.mem_filter.mp ht).1

  have hKle_bound : ∀ t ∈ K_le, ∀ y ∈ annTriSet t, Ψ y 0 ≤ ℓ_trim := by
    intro t ht y hy
    have htS := hSub_le t ht
    have hc_lt : Ψ (cTri t) 0 < ℓ_trim := decide_eq_true_iff.mp (List.mem_filter.mp ht).2
    rcases hCut_trim t htS with hle | hge
    · exact hle y hy
    · linarith [hge (cTri t) (hcTri_mem t)]

  have hKgt_bound : ∀ t ∈ K_gt, ∀ y ∈ annTriSet t, ℓ_trim ≤ Ψ y 0 := by
    intro t ht y hy
    have htS := hSub_gt t ht
    have hc_nlt : ¬ (Ψ (cTri t) 0 < ℓ_trim) := by
      have hf := (List.mem_filter.mp ht).2
      dsimp only [p_le] at hf
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hf
    have hc_gt : ℓ_trim < Ψ (cTri t) 0 :=
      lt_of_le_of_ne (not_lt.mp hc_nlt) (hcTri_ne_trim t htS).symm
    rcases hCut_trim t htS with hle | hge
    · linarith [hle (cTri t) (hcTri_mem t)]
    · exact hge y hy

  have hMemVerts : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K ↔ ∃ t ∈ K, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro K v
    change v ∈ @List.dedup R3 (Classical.decEq R3) (K.flatMap fun t => [t.1, t.2.1, t.2.2]) ↔ _
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]

  have hTriDist : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      have hPair : ({t.1, t.2.1, t.2.2} : Set R3) = {t.2.1, t.2.2} := by rw [hEq]; ext x; simp
      have hCol : Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
        rw [hPair]; exact collinear_pair ℝ t.2.1 t.2.2
      exact hOri.2.2.1 t ht hCol
    · intro hEq
      have hPair : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by rw [hEq]; ext x; simp
      have hCol : Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
        rw [hPair]; exact collinear_pair ℝ t.1 t.2.2
      exact hOri.2.2.1 t ht hCol
    · intro hEq
      have hPair : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.1} := by
        rw [hEq]; ext x; simp; tauto
      have hCol : Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
        rw [hPair]; exact collinear_pair ℝ t.1 t.2.1
      exact hOri.2.2.1 t ht hCol

  have hFilterPerm : ∀ (L : List AnnTri3) (q : AnnTri3 → Bool),
      (L.filter q ++ L.filter (fun x => !q x)).Perm L := by
    intro L q
    induction L with
    | nil => exact List.Perm.nil
    | cons x xs ih =>
      cases hq : q x
      · simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact List.perm_middle.trans (ih.cons x)
      · simp only [List.filter_cons, hq, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        exact ih.cons x

  have hLinkPerm : ∀ v : R3,
      (annLinkArrows K_le v ++ annLinkArrows K_gt v).Perm (annLinkArrows S v) := by
    intro v
    dsimp only [annLinkArrows]
    rw [← List.filterMap_append]
    exact List.Perm.filterMap _ (hFilterPerm S p_le)

  have hLinkOpt : ∀ (v : R3) (t : AnnTri3) (a : R3 × R3),
      (if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
       else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
       else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
       else none) = some a ↔
      (v = t.1 ∧ a = (t.2.1, t.2.2)) ∨
      (v ≠ t.1 ∧ v = t.2.1 ∧ a = (t.2.2, t.1)) ∨
      (v ≠ t.1 ∧ v ≠ t.2.1 ∧ v = t.2.2 ∧ a = (t.1, t.2.1)) := by
    intro v t a
    simp only [decide_eq_true_eq]
    split_ifs with h1 h2 h3
    · simp only [Option.some.injEq]
      exact ⟨fun h => Or.inl ⟨h1, h.symm⟩,
        fun h => by rcases h with ⟨_, rfl⟩ | ⟨hne, _⟩ | ⟨hne, _⟩; rfl; exact False.elim (hne h1); exact False.elim (hne h1)⟩
    · simp only [Option.some.injEq]
      exact ⟨fun h => Or.inr (Or.inl ⟨h1, h2, h.symm⟩),
        fun h => by rcases h with ⟨heq, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hne2, _⟩; exact False.elim (h1 heq); rfl; exact False.elim (hne2 h2)⟩
    · simp only [Option.some.injEq]
      exact ⟨fun h => Or.inr (Or.inr ⟨h1, h2, h3, h.symm⟩),
        fun h => by rcases h with ⟨heq, _⟩ | ⟨_, heq2, _⟩ | ⟨_, _, _, rfl⟩; exact False.elim (h1 heq); exact False.elim (h2 heq2); rfl⟩
    · simp only [false_iff]
      rintro (⟨heq, _⟩ | ⟨_, heq2, _⟩ | ⟨_, _, heq3, _⟩)
      · exact h1 heq
      · exact h2 heq2
      · exact h3 heq3

  have hDirOut_iff : ∀ (K : List AnnTri3), (∀ t ∈ K, t ∈ S) → ∀ v u : R3,
      (v, u) ∈ annDirEdges K ↔ ∃ a ∈ annLinkArrows K v, a.1 = u := by
    intro K hSub v u
    dsimp only [annDirEdges, annLinkArrows]
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hmem⟩
      rcases hTriDist t (hSub t ht) with ⟨h12, h23, h31⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(t.2.1, t.2.2),
          List.mem_filterMap.mpr ⟨t, ht, (hLinkOpt t.1 t _).mpr (Or.inl ⟨rfl, rfl⟩)⟩, rfl⟩
      · exact ⟨(t.2.2, t.1),
          List.mem_filterMap.mpr ⟨t, ht, (hLinkOpt t.2.1 t _).mpr (Or.inr (Or.inl ⟨h12.symm, rfl, rfl⟩))⟩, rfl⟩
      · exact ⟨(t.1, t.2.1),
          List.mem_filterMap.mpr ⟨t, ht, (hLinkOpt t.2.2 t _).mpr (Or.inr (Or.inr ⟨h31, h23.symm, rfl, rfl⟩))⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rcases List.mem_filterMap.mp ha with ⟨t, ht, hopt⟩
      rcases (hLinkOpt v t a).mp hopt with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
      · exact ⟨t, ht, by simp⟩
      · exact ⟨t, ht, by simp⟩
      · exact ⟨t, ht, by simp⟩

  have hDirIn_iff : ∀ (K : List AnnTri3), (∀ t ∈ K, t ∈ S) → ∀ v u : R3,
      (u, v) ∈ annDirEdges K ↔ ∃ b ∈ annLinkArrows K v, b.2 = u := by
    intro K hSub v u
    dsimp only [annDirEdges, annLinkArrows]
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hmem⟩
      rcases hTriDist t (hSub t ht) with ⟨h12, h23, h31⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(t.2.2, t.1),
          List.mem_filterMap.mpr ⟨t, ht, (hLinkOpt t.2.1 t _).mpr (Or.inr (Or.inl ⟨h12.symm, rfl, rfl⟩))⟩, rfl⟩
      · exact ⟨(t.1, t.2.1),
          List.mem_filterMap.mpr ⟨t, ht, (hLinkOpt t.2.2 t _).mpr (Or.inr (Or.inr ⟨h31, h23.symm, rfl, rfl⟩))⟩, rfl⟩
      · exact ⟨(t.2.1, t.2.2),
          List.mem_filterMap.mpr ⟨t, ht, (hLinkOpt t.1 t _).mpr (Or.inl ⟨rfl, rfl⟩)⟩, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      rcases List.mem_filterMap.mp hb with ⟨t, ht, hopt⟩
      rcases (hLinkOpt v t b).mp hopt with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
      · exact ⟨t, ht, by simp⟩
      · exact ⟨t, ht, by simp⟩
      · exact ⟨t, ht, by simp⟩

  have hLink_ne_iff : ∀ (K : List AnnTri3) (v : R3),
      annLinkArrows K v ≠ [] ↔ v ∈ annSurfVerts K := by
    intro K v
    rw [hMemVerts]
    constructor
    · intro hne
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
      rcases List.mem_filterMap.mp ha with ⟨t, ht, hopt⟩
      rcases (hLinkOpt v t a).mp hopt with ⟨hv1, _⟩ | ⟨_, hv2, _⟩ | ⟨_, _, hv3, _⟩
      · exact ⟨t, ht, by simp [hv1]⟩
      · exact ⟨t, ht, by simp [hv2]⟩
      · exact ⟨t, ht, by simp [hv3]⟩
    · rintro ⟨t, ht, hv_set⟩
      intro hEmpty
      have hmem : ∃ a, a ∈ annLinkArrows K v := by
        dsimp only [annLinkArrows]
        by_cases hv1 : v = t.1
        · exact ⟨(t.2.1, t.2.2), List.mem_filterMap.mpr ⟨t, ht, (hLinkOpt v t _).mpr (Or.inl ⟨hv1, rfl⟩)⟩⟩
        · by_cases hv2 : v = t.2.1
          · exact ⟨(t.2.2, t.1), List.mem_filterMap.mpr ⟨t, ht, (hLinkOpt v t _).mpr (Or.inr (Or.inl ⟨hv1, hv2, rfl⟩))⟩⟩
          · have hv3 : v = t.2.2 := by
              rcases hv_set with rfl | rfl | rfl
              · exact False.elim (hv1 rfl)
              · exact False.elim (hv2 rfl)
              · rfl
            exact ⟨(t.1, t.2.1), List.mem_filterMap.mpr ⟨t, ht, (hLinkOpt v t _).mpr (Or.inr (Or.inr ⟨hv1, hv2, hv3, rfl⟩))⟩⟩
      rcases hmem with ⟨a, ha⟩
      rw [hEmpty] at ha
      exact List.not_mem_nil ha

  have hFanPerm : ∀ {l₁ l₂ : List (R3 × R3)} {v : R3},
      l₁.Perm l₂ → IsValidVertexFan l₂ v → IsValidVertexFan l₁ v := by
    rintro l₁ l₂ v hp ⟨us, hnd, hnm, hbr⟩
    refine ⟨us, hnd, hnm, ?_⟩
    rcases hbr with ⟨h3, hpc⟩ | ⟨h2, hpl⟩
    · exact Or.inl ⟨h3, hp.trans hpc⟩
    · exact Or.inr ⟨h2, hp.trans hpl⟩

  have hComp_surf : ∀ L : List AnnTri3, IsCompact (annSurfCarrier L) := by
    intro L
    induction L with
    | nil =>
      have hEmpty : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
      rw [hEmpty]; exact isCompact_empty
    | cons t ts ih =>
      have hUnion : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext y; simp [annSurfCarrier]
      rw [hUnion]
      have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite := by simp
      exact (hFin.isCompact_convexHull (𝕜 := ℝ)).union ih

  have hSeamVertAll : ∀ v ∈ annSurfVerts S, Ψ v 0 = ℓ_trim →
      IsValidVertexFan (annLinkArrows K_le v) v ∧
      IsValidVertexFan (annLinkArrows K_gt v) v ∧
      ∃! u : R3, (v, u) ∈ annDirEdges K_le ∧ (u, v) ∈ annDirEdges K_gt := by
    intro v hvS hv0
    rcases (hMemVerts S v).mp hvS with ⟨t_v, htvS, hvt_set⟩
    have hv_car : v ∈ annSurfCarrier S := ⟨t_v, htvS, subset_convexHull ℝ _ hvt_set⟩
    let x_v : R3 := Ψ v
    obtain ⟨hv_emb, _, hxv_max⟩ := hCol_right v hv_car (by rw [hv0]; linarith)
    have hxv0 : x_v 0 = ℓ_trim := hv0

    obtain ⟨us, hus_nd, hv_not_us, hFan_br⟩ := hOri.2.2.2.2 v hvS
    have hCyc_br : 3 ≤ us.length ∧
        (annLinkArrows S v).Perm ((List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
      rcases hFan_br with hcyc | ⟨hlen2, hlin⟩
      · exact hcyc
      · exfalso
        let u₀ : R3 := us[0]'(by omega)
        have ha_mem : (us[0]'(by omega), us[1]'(by omega)) ∈ annLinkArrows S v := by
          refine hlin.symm.mem_iff.mp ?_
          let idx0 : Fin (us.length - 1) := ⟨0, by omega⟩
          exact List.mem_map.mpr ⟨idx0, List.mem_finRange idx0, rfl⟩
        have hOut : (v, u₀) ∈ annDirEdges S :=
          (hDirOut_iff S (fun _ h => h) v u₀).mpr ⟨_, ha_mem, rfl⟩
        have hNotIn : (u₀, v) ∉ annDirEdges S := by
          intro hIn
          obtain ⟨b, hb, hb2⟩ := (hDirIn_iff S (fun _ h => h) v u₀).mp hIn
          rcases List.mem_map.mp (hlin.mem_iff.mp hb) with ⟨idx, _, hbeq⟩
          have h2 : us[idx.val + 1]'(by omega) = us[0]'(by omega) :=
            (congrArg Prod.snd hbeq).trans hb2
          have hidx := (hus_nd.getElem_inj_iff).mp h2
          omega
        have hBdryEdge : (v, u₀) ∈ annBdryEdges S :=
          List.mem_filter.mpr ⟨hOut, (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hNotIn⟩
        have hv_bdry : v ∈ annBdryCarrier S := ⟨(v, u₀), hBdryEdge, left_mem_segment ℝ v u₀⟩
        rcases hBdry_dichot v hv_bdry with hlt | heq
        · linarith
        · linarith
    rcases hCyc_br with ⟨hus_len3, hPerm_cyc⟩

    let S_non_v : List AnnTri3 :=
      S.filter (fun t => decide (v ∉ ({t.1, t.2.1, t.2.2} : Set R3)))
    have hClosed_non_v : IsClosed (annSurfCarrier S_non_v) := (hComp_surf S_non_v).isClosed
    have hv_not_non_v : v ∈ (annSurfCarrier S_non_v)ᶜ := by
      rintro ⟨t, ht_nv, hv_in_t⟩
      rcases List.mem_filter.mp ht_nv with ⟨htS, hnv⟩
      exact (decide_eq_true_iff.mp hnv) (hVertPersist v hvS t htS hv_in_t)

    let γ : ℝ → R3 := fun s => h_emb (BraidClosure.mkR3 s (x_v 1) (x_v 2))
    have hCont_γ : Continuous γ := by
      refine hCont_emb.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))
      fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact continuous_id
      · exact continuous_const
      · exact continuous_const
    have hγ_trim : γ ℓ_trim = v := by
      have hmk : BraidClosure.mkR3 ℓ_trim (x_v 1) (x_v 2) = x_v := by
        ext i; fin_cases i
        · exact hxv0.symm
        · rfl
        · rfl
      dsimp only [γ]; rw [hmk]; exact hv_emb
    have hOpen_pre : IsOpen (γ ⁻¹' (annSurfCarrier S_non_v)ᶜ) :=
      hClosed_non_v.isOpen_compl.preimage hCont_γ
    have hMem_pre : ℓ_trim ∈ γ ⁻¹' (annSurfCarrier S_non_v)ᶜ := by
      rw [Set.mem_preimage, hγ_trim]; exact hv_not_non_v
    obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp hOpen_pre ℓ_trim hMem_pre
    let η₀ : ℝ := min ε (min (ℓ_trim - ℓ_buf) (c₁ - ℓ_trim)) / 2
    have hη₀_pos : 0 < η₀ := by
      dsimp only [η₀]
      have hm1 : 0 < min (ℓ_trim - ℓ_buf) (c₁ - ℓ_trim) := lt_min (by linarith) (by linarith)
      have hm2 : 0 < min ε (min (ℓ_trim - ℓ_buf) (c₁ - ℓ_trim)) := lt_min hε_pos hm1
      linarith
    have hη₀_lt_ε : η₀ < ε := by
      have hle : min ε (min (ℓ_trim - ℓ_buf) (c₁ - ℓ_trim)) ≤ ε := min_le_left _ _
      dsimp only [η₀]; linarith
    have hη₀_lt_buf : η₀ < ℓ_trim - ℓ_buf := by
      have hle : min ε (min (ℓ_trim - ℓ_buf) (c₁ - ℓ_trim)) ≤ ℓ_trim - ℓ_buf :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      dsimp only [η₀]; linarith
    have hη₀_lt_c1 : η₀ < c₁ - ℓ_trim := by
      have hle : min ε (min (ℓ_trim - ℓ_buf) (c₁ - ℓ_trim)) ≤ c₁ - ℓ_trim :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      dsimp only [η₀]; linarith

    have hNe_le : annLinkArrows K_le v ≠ [] := by
      let x_m : R3 := BraidClosure.mkR3 (ℓ_trim - η₀) (x_v 1) (x_v 2)
      have hxm0 : x_m 0 = ℓ_trim - η₀ := rfl
      have hxm_max : max (|x_m 1 - p.1|) (|x_m 2 - p.2|) = r₀ := hxv_max
      obtain ⟨hz_in_S, hΨz⟩ := hCol_in x_m (by rw [hxm0]; linarith) (by rw [hxm0]; linarith) hxm_max
      have hz_not_nv : h_emb x_m ∉ annSurfCarrier S_non_v := by
        have hdist : ℓ_trim - η₀ ∈ Metric.ball ℓ_trim ε := by
          rw [Metric.mem_ball, Real.dist_eq]
          have habs : |(ℓ_trim - η₀) - ℓ_trim| = η₀ := by
            rw [show (ℓ_trim - η₀) - ℓ_trim = -η₀ by ring, abs_neg, abs_of_pos hη₀_pos]
          linarith
        exact hBall hdist
      rcases hz_in_S with ⟨t_m, htmS, hzm_tri⟩
      have hv_in_tm : v ∈ ({t_m.1, t_m.2.1, t_m.2.2} : Set R3) := by
        by_contra hnv
        exact hz_not_nv ⟨t_m, List.mem_filter.mpr ⟨htmS, decide_eq_true_iff.mpr hnv⟩, hzm_tri⟩
      have htm_le : t_m ∈ K_le := by
        have hAll : t_m ∈ K_le ++ K_gt := (hFilterPerm S p_le).mem_iff.mpr htmS
        rcases List.mem_append.mp hAll with hL | hG
        · exact hL
        · have hge := hKgt_bound t_m hG (h_emb x_m) hzm_tri
          rw [hΨz, hxm0] at hge
          linarith
      exact (hLink_ne_iff K_le v).mpr ((hMemVerts K_le v).mpr ⟨t_m, htm_le, hv_in_tm⟩)

    have hNe_gt : annLinkArrows K_gt v ≠ [] := by
      let x_p : R3 := BraidClosure.mkR3 (ℓ_trim + η₀) (x_v 1) (x_v 2)
      have hxp0 : x_p 0 = ℓ_trim + η₀ := rfl
      have hxp_max : max (|x_p 1 - p.1|) (|x_p 2 - p.2|) = r₀ := hxv_max
      obtain ⟨hz_in_S, hΨz⟩ := hCol_in x_p (by rw [hxp0]; linarith) (by rw [hxp0]; linarith) hxp_max
      have hz_not_nv : h_emb x_p ∉ annSurfCarrier S_non_v := by
        have hdist : ℓ_trim + η₀ ∈ Metric.ball ℓ_trim ε := by
          rw [Metric.mem_ball, Real.dist_eq]
          have habs : |(ℓ_trim + η₀) - ℓ_trim| = η₀ := by
            rw [show (ℓ_trim + η₀) - ℓ_trim = η₀ by ring, abs_of_pos hη₀_pos]
          linarith
        exact hBall hdist
      rcases hz_in_S with ⟨t_p, htpS, hzp_tri⟩
      have hv_in_tp : v ∈ ({t_p.1, t_p.2.1, t_p.2.2} : Set R3) := by
        by_contra hnv
        exact hz_not_nv ⟨t_p, List.mem_filter.mpr ⟨htpS, decide_eq_true_iff.mpr hnv⟩, hzp_tri⟩
      have htp_gt : t_p ∈ K_gt := by
        have hAll : t_p ∈ K_le ++ K_gt := (hFilterPerm S p_le).mem_iff.mpr htpS
        rcases List.mem_append.mp hAll with hL | hG
        · have hle := hKle_bound t_p hL (h_emb x_p) hzp_tri
          rw [hΨz, hxp0] at hle
          linarith
        · exact hG
      exact (hLink_ne_iff K_gt v).mpr ((hMemVerts K_gt v).mpr ⟨t_p, htp_gt, hv_in_tp⟩)

    have hPerm_both : (annLinkArrows K_le v ++ annLinkArrows K_gt v).Perm
        ((List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) :=
      (hLinkPerm v).trans hPerm_cyc

    have hCyc_nd : (((List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))).Nodup := by
      refine (List.nodup_map_iff_inj_on (List.nodup_finRange _)).mpr ?_
      intro i _ j _ hEq
      exact Fin.ext ((hus_nd.getElem_inj_iff).mp (congrArg Prod.fst hEq))

    have hDisj_lk : ∀ e ∈ annLinkArrows K_le v, e ∉ annLinkArrows K_gt v := by
      rcases List.nodup_append.mp (hPerm_both.nodup_iff.mpr hCyc_nd) with ⟨_, _, hd⟩
      intro e heL heG
      exact hd e heL e heG rfl

    obtain ⟨d₁, d₂, hRays⟩ := hTwoRays x_v hxv0 hxv_max
    let R_set : R3 → Set R3 := fun d =>
      {u : R3 | u ≠ v ∧
        (∃ t ∈ S, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ u ∈ ({t.1, t.2.1, t.2.2} : Set R3)) ∧
        Ψ u 0 = ℓ_trim ∧ ∃ α : ℝ, 0 < α ∧ Ψ u - x_v = α • d}

    have hRaySub : ∀ d : R3, (R_set d).Subsingleton := by
      intro d
      have hLtContra : ∀ u₁ ∈ R_set d, ∀ u₂ ∈ R_set d,
          ∀ α₁ α₂ : ℝ, 0 < α₁ → α₁ < α₂ →
          Ψ u₁ - x_v = α₁ • d → Ψ u₂ - x_v = α₂ • d → False := by
        rintro u₁ ⟨hu₁_ne, ⟨t₁, ht₁S, _, hu₁_t1⟩, hu₁0, _⟩
               u₂ ⟨hu₂_ne, ⟨t₂, ht₂S, hv_t2, hu₂_t2⟩, hu₂0, _⟩
               α₁ α₂ hα₁_pos hα_lt hα₁_eq hα₂_eq
        have hu₁_car : u₁ ∈ annSurfCarrier S := ⟨t₁, ht₁S, subset_convexHull ℝ _ hu₁_t1⟩
        have hu₁_emb : h_emb (Ψ u₁) = u₁ := (hCol_right u₁ hu₁_car (by rw [hu₁0]; linarith)).1
        have hd_ne : d ≠ 0 := by
          intro hd0
          rw [hd0, smul_zero, sub_eq_zero] at hα₁_eq
          apply hu₁_ne
          rw [← hu₁_emb, hα₁_eq, hv_emb]
        have hu₁₂_ne : u₁ ≠ u₂ := by
          intro hEq; subst hEq
          have hsub : (α₂ - α₁) • d = 0 := by
            rw [sub_smul, ← hα₂_eq, ← hα₁_eq, sub_self]
          rcases smul_eq_zero.mp hsub with hscal | hd0
          · linarith
          · exact hd_ne hd0
        let θ : ℝ := α₁ / α₂
        have hα₂_pos : 0 < α₂ := lt_trans hα₁_pos hα_lt
        have hθ0 : 0 ≤ θ := le_of_lt (div_pos hα₁_pos hα₂_pos)
        have hθ1 : θ ≤ 1 := le_of_lt ((div_lt_one hα₂_pos).mpr hα_lt)
        let z_star : R3 := AffineMap.lineMap v u₂ θ
        have hv_tri2 : v ∈ annTriSet t₂ := subset_convexHull ℝ _ hv_t2
        have hu₂_tri2 : u₂ ∈ annTriSet t₂ := subset_convexHull ℝ _ hu₂_t2
        have hz_tri2 : z_star ∈ annTriSet t₂ := by
          dsimp only [z_star]; rw [AffineMap.lineMap_apply_module]
          exact (convex_convexHull ℝ _) hv_tri2 hu₂_tri2
            (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
        obtain ⟨A₂, hA₂⟩ := hAff_Ψ t₂ ht₂S
        have hΨz : Ψ z_star = Ψ u₁ := by
          rw [hA₂ hz_tri2]
          dsimp only [z_star]
          rw [A₂.apply_lineMap, ← hA₂ hv_tri2, ← hA₂ hu₂_tri2, AffineMap.lineMap_apply_module]
          have hu₁_val : Ψ u₁ = α₁ • d + x_v := eq_add_of_sub_eq hα₁_eq
          have hu₂_val : Ψ u₂ = α₂ • d + x_v := eq_add_of_sub_eq hα₂_eq
          have hΨv : Ψ v = x_v := rfl
          rw [hΨv, hu₁_val, hu₂_val]
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp only [θ]
          have hne2 : α₂ ≠ 0 := ne_of_gt hα₂_pos
          field_simp [hne2]
          ring
        have hz_emb : h_emb (Ψ z_star) = z_star :=
          (hCol_right z_star ⟨t₂, ht₂S, hz_tri2⟩ (by rw [hΨz, hu₁0]; linarith)).1
        have hz_eq_u1 : z_star = u₁ := by rw [← hz_emb, hΨz, hu₁_emb]
        have hu₁_verts : u₁ ∈ annSurfVerts S := (hMemVerts S u₁).mpr ⟨t₁, ht₁S, hu₁_t1⟩
        have hu₁_in_t2 : u₁ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) :=
          hVertPersist u₁ hu₁_verts t₂ ht₂S (hz_eq_u1 ▸ hz_tri2)
        have hSetEq : ({u₁, v, u₂} : Set R3) = {t₂.1, t₂.2.1, t₂.2.2} := by
          apply Set.Subset.antisymm
          · rintro x (rfl | rfl | rfl)
            · exact hu₁_in_t2
            · exact hv_t2
            · exact hu₂_t2
          · rintro x (rfl | rfl | rfl)
            · by_contra hx
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
              rcases hu₁_in_t2 with h1 | h1 | h1
              · exact hx.1 h1.symm
              · rcases hv_t2 with h2 | h2 | h2
                · exact hx.2.1 h2.symm
                · exact hu₁_ne (h1.trans h2.symm)
                · rcases hu₂_t2 with h3 | h3 | h3
                  · exact hx.2.2 h3.symm
                  · exact hu₁₂_ne (h1.trans h3.symm)
                  · exact hu₂_ne (h3.trans h2.symm)
              · rcases hv_t2 with h2 | h2 | h2
                · exact hx.2.1 h2.symm
                · rcases hu₂_t2 with h3 | h3 | h3
                  · exact hx.2.2 h3.symm
                  · exact hu₂_ne (h3.trans h2.symm)
                  · exact hu₁₂_ne (h1.trans h3.symm)
                · exact hu₁_ne (h1.trans h2.symm)
            · by_contra hx
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
              rcases hu₁_in_t2 with h1 | h1 | h1
              · rcases hv_t2 with h2 | h2 | h2
                · exact hu₁_ne (h1.trans h2.symm)
                · exact hx.2.1 h2.symm
                · rcases hu₂_t2 with h3 | h3 | h3
                  · exact hu₁₂_ne (h1.trans h3.symm)
                  · exact hx.2.2 h3.symm
                  · exact hu₂_ne (h3.trans h2.symm)
              · exact hx.1 h1.symm
              · rcases hv_t2 with h2 | h2 | h2
                · rcases hu₂_t2 with h3 | h3 | h3
                  · exact hu₂_ne (h3.trans h2.symm)
                  · exact hx.2.2 h3.symm
                  · exact hu₁₂_ne (h1.trans h3.symm)
                · exact hx.2.1 h2.symm
                · exact hu₁_ne (h1.trans h2.symm)
            · by_contra hx
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
              rcases hu₁_in_t2 with h1 | h1 | h1
              · rcases hv_t2 with h2 | h2 | h2
                · exact hu₁_ne (h1.trans h2.symm)
                · rcases hu₂_t2 with h3 | h3 | h3
                  · exact hu₁₂_ne (h1.trans h3.symm)
                  · exact hu₂_ne (h3.trans h2.symm)
                  · exact hx.2.2 h3.symm
                · exact hx.2.1 h2.symm
              · rcases hv_t2 with h2 | h2 | h2
                · rcases hu₂_t2 with h3 | h3 | h3
                  · exact hu₂_ne (h3.trans h2.symm)
                  · exact hu₁₂_ne (h1.trans h3.symm)
                  · exact hx.2.2 h3.symm
                · exact hu₁_ne (h1.trans h2.symm)
                · exact hx.2.1 h2.symm
              · exact hx.1 h1.symm
        have hu₁_span : u₁ ∈ affineSpan ℝ ({v, u₂} : Set R3) := by
          rw [← hz_eq_u1]; exact AffineMap.lineMap_mem_affineSpan_pair θ v u₂
        have hCol_t2 : Collinear ℝ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
          rw [← hSetEq]
          exact collinear_insert_of_mem_affineSpan_pair hu₁_span
        exact hOri.2.2.1 t₂ ht₂S hCol_t2
      intro u₁ hu₁ u₂ hu₂
      rcases hu₁.2.2.2 with ⟨α₁, hα₁_pos, hα₁_eq⟩
      rcases hu₂.2.2.2 with ⟨α₂, hα₂_pos, hα₂_eq⟩
      rcases lt_trichotomy α₁ α₂ with hlt | heq | hgt
      · exact False.elim (hLtContra u₁ hu₁ u₂ hu₂ α₁ α₂ hα₁_pos hlt hα₁_eq hα₂_eq)
      · have hΨeq : Ψ u₁ = Ψ u₂ := by
          calc Ψ u₁ = α₁ • d + x_v := eq_add_of_sub_eq hα₁_eq
            _ = α₂ • d + x_v := by rw [heq]
            _ = Ψ u₂ := (eq_add_of_sub_eq hα₂_eq).symm
        rcases hu₁.2.1 with ⟨t₁, ht₁S, _, hu₁_t1⟩
        rcases hu₂.2.1 with ⟨t₂, ht₂S, _, hu₂_t2⟩
        have hr₁ := (hCol_right u₁ ⟨t₁, ht₁S, subset_convexHull ℝ _ hu₁_t1⟩
          (by rw [hu₁.2.2.1]; linarith)).1
        have hr₂ := (hCol_right u₂ ⟨t₂, ht₂S, subset_convexHull ℝ _ hu₂_t2⟩
          (by rw [hu₂.2.2.1]; linarith)).1
        rw [← hr₁, hΨeq, hr₂]
      · exact False.elim (hLtContra u₂ hu₂ u₁ hu₁ α₂ α₁ hα₂_pos hgt hα₂_eq hα₁_eq)

    let w₁ : R3 := if h : (R_set d₁).Nonempty then h.some else v
    let w₂ : R3 := if h : (R_set d₂).Nonempty then h.some else v

    have hArrowVert : ∀ (K : List AnnTri3), (∀ t ∈ K, t ∈ S) →
        ∀ a ∈ annLinkArrows K v, ∀ u : R3, (u = a.1 ∨ u = a.2) →
        u ≠ v ∧ ∃ t ∈ K, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ u ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro K hSub a ha u hu_eq
      rcases List.mem_filterMap.mp ha with ⟨t, htK, hopt⟩
      rcases hTriDist t (hSub t htK) with ⟨h12, h23, h31⟩
      rcases (hLinkOpt v t a).mp hopt with ⟨hv1, ha_eq⟩ | ⟨_, hv2, ha_eq⟩ | ⟨_, _, hv3, ha_eq⟩
      · rw [ha_eq] at hu_eq
        rcases hu_eq with rfl | rfl
        · exact ⟨by rw [hv1]; exact h12.symm, t, htK, by simp [hv1], by simp⟩
        · exact ⟨by rw [hv1]; exact h31, t, htK, by simp [hv1], by simp⟩
      · rw [ha_eq] at hu_eq
        rcases hu_eq with rfl | rfl
        · exact ⟨by rw [hv2]; exact h23.symm, t, htK, by simp [hv2], by simp⟩
        · exact ⟨by rw [hv2]; exact h12, t, htK, by simp [hv2], by simp⟩
      · rw [ha_eq] at hu_eq
        rcases hu_eq with rfl | rfl
        · exact ⟨by rw [hv3]; exact h31.symm, t, htK, by simp [hv3], by simp⟩
        · exact ⟨by rw [hv3]; exact h23, t, htK, by simp [hv3], by simp⟩

    have hTwo_shared : ∃ w₁ w₂ : R3, ∀ u : R3,
        (∃ a ∈ annLinkArrows K_le v, u = a.1 ∨ u = a.2) →
        (∃ b ∈ annLinkArrows K_gt v, u = b.1 ∨ u = b.2) →
        u = w₁ ∨ u = w₂ := by
      refine ⟨w₁, w₂, ?_⟩
      rintro u ⟨a, haL, hua⟩ ⟨b, hbG, hub⟩
      obtain ⟨hu_ne, t_L, htL, hv_tL, hu_tL⟩ := hArrowVert K_le hSub_le a haL u hua
      obtain ⟨_, t_G, htG, _, hu_tG⟩ := hArrowVert K_gt hSub_gt b hbG u hub
      have htLS : t_L ∈ S := hSub_le t_L htL
      have hv_triL : v ∈ annTriSet t_L := subset_convexHull ℝ _ hv_tL
      have hu_triL : u ∈ annTriSet t_L := subset_convexHull ℝ _ hu_tL
      have hu_triG : u ∈ annTriSet t_G := subset_convexHull ℝ _ hu_tG
      have hu0 : Ψ u 0 = ℓ_trim :=
        le_antisymm (hKle_bound t_L htL u hu_triL) (hKgt_bound t_G htG u hu_triG)
      obtain ⟨hu_emb, _, hu_max⟩ :=
        hCol_right u ⟨t_L, htLS, hu_triL⟩ (by rw [hu0]; linarith)
      have hΨu_ne : Ψ u ≠ x_v := by
        intro hEq; apply hu_ne; rw [← hu_emb, hEq, hv_emb]
      let y_mid : R3 := AffineMap.lineMap v u (1 / 2 : ℝ)
      have hymid_triL : y_mid ∈ annTriSet t_L := by
        dsimp only [y_mid]; rw [AffineMap.lineMap_apply_module]
        exact (convex_convexHull ℝ _) hv_triL hu_triL (by norm_num) (by norm_num) (by norm_num)
      obtain ⟨A_L, hA_L⟩ := hAff_Ψ t_L htLS
      have hΨ_mid : Ψ y_mid = (1 / 2 : ℝ) • (x_v + Ψ u) := by
        rw [hA_L hymid_triL]
        dsimp only [y_mid]
        rw [A_L.apply_lineMap, ← hA_L hv_triL, ← hA_L hu_triL, AffineMap.lineMap_apply_module]
        have hΨv : Ψ v = x_v := rfl
        rw [hΨv]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hymid0 : Ψ y_mid 0 = ℓ_trim := by
        rw [hΨ_mid]; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hxv0, hu0]; ring
      have hmid_max : max (|((1 / 2 : ℝ) • (x_v + Ψ u)) 1 - p.1|)
          (|((1 / 2 : ℝ) • (x_v + Ψ u)) 2 - p.2|) = r₀ := by
        rw [← hΨ_mid]
        exact (hCol_right y_mid ⟨t_L, htLS, hymid_triL⟩ (by rw [hymid0]; linarith)).2.2
      obtain ⟨α, hα_pos, hRay_or⟩ := hRays (Ψ u) hΨu_ne hu0 hu_max hmid_max
      rcases hRay_or with h1 | h2
      · have huR1 : u ∈ R_set d₁ := ⟨hu_ne, ⟨t_L, htLS, hv_tL, hu_tL⟩, hu0, ⟨α, hα_pos, h1⟩⟩
        have hne1 : (R_set d₁).Nonempty := ⟨u, huR1⟩
        have hw1_mem : w₁ ∈ R_set d₁ := by
          dsimp only [w₁]; simp only [hne1, ↓reduceDIte]; exact hne1.some_mem
        exact Or.inl (hRaySub d₁ huR1 hw1_mem)
      · have huR2 : u ∈ R_set d₂ := ⟨hu_ne, ⟨t_L, htLS, hv_tL, hu_tL⟩, hu0, ⟨α, hα_pos, h2⟩⟩
        have hne2 : (R_set d₂).Nonempty := ⟨u, huR2⟩
        have hw2_mem : w₂ ∈ R_set d₂ := by
          dsimp only [w₂]; simp only [hne2, ↓reduceDIte]; exact hne2.some_mem
        exact Or.inr (hRaySub d₂ huR2 hw2_mem)

    obtain ⟨hF_le, hF_gt, u_star, ⟨hu_ex_L, hu_ex_G⟩, hu_uniq⟩ :=
      hS2 v us (annLinkArrows K_le v) (annLinkArrows K_gt v)
        hus_len3 hus_nd hv_not_us hNe_le hNe_gt hDisj_lk hPerm_both hTwo_shared
    refine ⟨hF_le, hF_gt, u_star,
      ⟨(hDirOut_iff K_le hSub_le v u_star).mpr hu_ex_L,
       (hDirIn_iff K_gt hSub_gt v u_star).mpr hu_ex_G⟩, ?_⟩
    rintro u' ⟨hOut', hIn'⟩
    exact hu_uniq u' ⟨(hDirOut_iff K_le hSub_le v u').mp hOut',
      (hDirIn_iff K_gt hSub_gt v u').mp hIn'⟩

  have hFan_le_all : ∀ v ∈ annSurfVerts K_le, IsValidVertexFan (annLinkArrows K_le v) v := by
    intro v hvL
    rcases (hMemVerts K_le v).mp hvL with ⟨t, htL, hvt⟩
    have hvS : v ∈ annSurfVerts S := (hMemVerts S v).mpr ⟨t, hSub_le t htL, hvt⟩
    have hv_le : Ψ v 0 ≤ ℓ_trim := hKle_bound t htL v (subset_convexHull ℝ _ hvt)
    rcases lt_or_eq_of_le hv_le with hlt | heq
    · have hEmptyG : annLinkArrows K_gt v = [] := by
        by_contra hne
        have hvG := (hLink_ne_iff K_gt v).mp hne
        rcases (hMemVerts K_gt v).mp hvG with ⟨tG, htG, hvtG⟩
        linarith [hKgt_bound tG htG v (subset_convexHull ℝ _ hvtG)]
      have hPermL : (annLinkArrows K_le v).Perm (annLinkArrows S v) := by
        have hp := hLinkPerm v; rw [hEmptyG, List.append_nil] at hp; exact hp
      exact hFanPerm hPermL (hOri.2.2.2.2 v hvS)
    · exact (hSeamVertAll v hvS heq).1

  have hFan_gt_all : ∀ v ∈ annSurfVerts K_gt, IsValidVertexFan (annLinkArrows K_gt v) v := by
    intro v hvG
    rcases (hMemVerts K_gt v).mp hvG with ⟨t, htG, hvt⟩
    have hvS : v ∈ annSurfVerts S := (hMemVerts S v).mpr ⟨t, hSub_gt t htG, hvt⟩
    have hv_ge : ℓ_trim ≤ Ψ v 0 := hKgt_bound t htG v (subset_convexHull ℝ _ hvt)
    rcases lt_or_eq_of_le hv_ge with hgt | heq
    · have hEmptyL : annLinkArrows K_le v = [] := by
        by_contra hne
        have hvL := (hLink_ne_iff K_le v).mp hne
        rcases (hMemVerts K_le v).mp hvL with ⟨tL, htL, hvtL⟩
        linarith [hKle_bound tL htL v (subset_convexHull ℝ _ hvtL)]
      have hPermG : (annLinkArrows K_gt v).Perm (annLinkArrows S v) := by
        have hp := hLinkPerm v; rw [hEmptyL, List.nil_append] at hp; exact hp
      exact hFanPerm hPermG (hOri.2.2.2.2 v hvS)
    · exact (hSeamVertAll v hvS heq.symm).2.1

  have hUnique_all : ∀ v ∈ annSurfVerts K_le, v ∈ annSurfVerts K_gt →
      ∃! u : R3, (v, u) ∈ annDirEdges K_le ∧ (u, v) ∈ annDirEdges K_gt := by
    intro v hvL hvG
    rcases (hMemVerts K_le v).mp hvL with ⟨tL, htL, hvtL⟩
    rcases (hMemVerts K_gt v).mp hvG with ⟨tG, htG, hvtG⟩
    have hvS : v ∈ annSurfVerts S := (hMemVerts S v).mpr ⟨tL, hSub_le tL htL, hvtL⟩
    have hv0 : Ψ v 0 = ℓ_trim :=
      le_antisymm (hKle_bound tL htL v (subset_convexHull ℝ _ hvtL))
                  (hKgt_bound tG htG v (subset_convexHull ℝ _ hvtG))
    exact (hSeamVertAll v hvS hv0).2.2

  obtain ⟨hOri_le, hOri_gt, hChi_eq, hBdry_le_raw, hBdry_gt_raw⟩ :=
    hSplitThm p_le hFan_le_all hFan_gt_all hUnique_all

  have hTendstoMk : ∀ (s₀ y₁ y₂ δ : ℝ),
      Filter.Tendsto
        (fun n : ℕ => h_emb (BraidClosure.mkR3 (s₀ + δ / ((n : ℝ) + 2)) y₁ y₂))
        Filter.atTop
        (nhds (h_emb (BraidClosure.mkR3 s₀ y₁ y₂))) := by
    intro s₀ y₁ y₂ δ
    have hdiv0 : Filter.Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have hcomp := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) δ).comp
        (Filter.tendsto_add_atTop_nat 2)
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using hcomp
    have hcoord0 : Filter.Tendsto (fun n : ℕ => s₀ + δ / ((n : ℝ) + 2)) Filter.atTop (nhds s₀) := by
      simpa only [add_zero] using tendsto_const_nhds.add hdiv0
    have hpi : Filter.Tendsto
        (fun (n : ℕ) (i : Fin 3) =>
          if i.val = 0 then s₀ + δ / ((n : ℝ) + 2) else if i.val = 1 then y₁ else y₂)
        Filter.atTop
        (nhds (fun i : Fin 3 => if i.val = 0 then s₀ else if i.val = 1 then y₁ else y₂)) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      fin_cases i <;> dsimp
      · exact hcoord0
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
    exact (hCont_emb.tendsto _).comp (((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).tendsto _).comp hpi)

  have hCar_le : annSurfCarrier K_le = {z : R3 | z ∈ annSurfCarrier S ∧ Ψ z 0 ≤ ℓ_trim} := by
    apply Set.Subset.antisymm
    · rintro z ⟨t, htL, hzt⟩
      exact ⟨⟨t, hSub_le t htL, hzt⟩, hKle_bound t htL z hzt⟩
    · have hStrict : ∀ z ∈ annSurfCarrier S, Ψ z 0 < ℓ_trim → z ∈ annSurfCarrier K_le := by
        rintro z ⟨t, htS, hzt⟩ hlt
        have hAll : t ∈ K_le ++ K_gt := (hFilterPerm S p_le).mem_iff.mpr htS
        rcases List.mem_append.mp hAll with hL | hG
        · exact ⟨t, hL, hzt⟩
        · linarith [hKgt_bound t hG z hzt]
      rintro z ⟨hzS, hz_le⟩
      rcases lt_or_eq_of_le hz_le with hlt | heq
      · exact hStrict z hzS hlt
      · let x : R3 := Ψ z
        obtain ⟨hz_emb, _, hx_max⟩ := hCol_right z hzS (by rw [heq]; linarith)
        have hmk : BraidClosure.mkR3 ℓ_trim (x 1) (x 2) = x := by
          ext i; fin_cases i
          · exact heq.symm
          · rfl
          · rfl
        let δ : ℝ := -(ℓ_trim - ℓ_buf)
        have hSeqMem : ∀ n : ℕ,
            h_emb (BraidClosure.mkR3 (ℓ_trim + δ / ((n : ℝ) + 2)) (x 1) (x 2)) ∈
              annSurfCarrier K_le := by
          intro n
          have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hpos_d : 0 < ℓ_trim - ℓ_buf := by linarith
          have hdiv_pos : 0 < (ℓ_trim - ℓ_buf) / ((n : ℝ) + 2) := div_pos hpos_d (by linarith)
          have hdiv_le : (ℓ_trim - ℓ_buf) / ((n : ℝ) + 2) ≤ (ℓ_trim - ℓ_buf) / 2 :=
            div_le_div_of_nonneg_left (le_of_lt hpos_d) (by norm_num) hn2
          let x_n : R3 := BraidClosure.mkR3 (ℓ_trim + δ / ((n : ℝ) + 2)) (x 1) (x 2)
          have hxn0 : x_n 0 = ℓ_trim - (ℓ_trim - ℓ_buf) / ((n : ℝ) + 2) := by
            change ℓ_trim + δ / ((n : ℝ) + 2) = _; dsimp [δ]; ring
          obtain ⟨hznS, hΨzn⟩ := hCol_in x_n
            (by rw [hxn0]; linarith) (by rw [hxn0]; linarith) hx_max
          exact hStrict (h_emb x_n) hznS (by rw [hΨzn, hxn0]; linarith)
        have hLim := hTendstoMk ℓ_trim (x 1) (x 2) δ
        rw [hmk, hz_emb] at hLim
        exact (hComp_surf K_le).isClosed.mem_of_tendsto hLim (Filter.Eventually.of_forall hSeqMem)

  have hCar_gt : annSurfCarrier K_gt =
      h_emb '' {x : R3 | ℓ_trim ≤ x 0 ∧ x 0 ≤ c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
    apply Set.Subset.antisymm
    · rintro z ⟨t, htG, hzt⟩
      have hz0_ge : ℓ_trim ≤ Ψ z 0 := hKgt_bound t htG z hzt
      obtain ⟨hz_emb, hz_hi, hz_max⟩ :=
        hCol_right z ⟨t, hSub_gt t htG, hzt⟩ (by linarith)
      exact ⟨Ψ z, ⟨hz0_ge, hz_hi, hz_max⟩, hz_emb⟩
    · have hStrict : ∀ x : R3, ℓ_trim < x 0 → x 0 ≤ c₁ →
          max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ → h_emb x ∈ annSurfCarrier K_gt := by
        intro x hx_gt hx_hi hxm
        obtain ⟨hzS, hΨz⟩ := hCol_in x (by linarith) hx_hi hxm
        rcases hzS with ⟨t, htS, hzt⟩
        have hAll : t ∈ K_le ++ K_gt := (hFilterPerm S p_le).mem_iff.mpr htS
        rcases List.mem_append.mp hAll with hL | hG
        · have hle := hKle_bound t hL (h_emb x) hzt
          rw [hΨz] at hle; linarith
        · exact ⟨t, hG, hzt⟩
      rintro z ⟨x, ⟨hx_lo, hx_hi, hxm⟩, rfl⟩
      rcases lt_or_eq_of_le hx_lo with hgt | heq
      · exact hStrict x hgt hx_hi hxm
      · have hmk : BraidClosure.mkR3 ℓ_trim (x 1) (x 2) = x := by
          ext i; fin_cases i
          · exact heq
          · rfl
          · rfl
        let δ : ℝ := c₁ - ℓ_trim
        have hSeqMem : ∀ n : ℕ,
            h_emb (BraidClosure.mkR3 (ℓ_trim + δ / ((n : ℝ) + 2)) (x 1) (x 2)) ∈
              annSurfCarrier K_gt := by
          intro n
          have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hpos_d : 0 < δ := by dsimp [δ]; linarith
          have hdiv_pos : 0 < δ / ((n : ℝ) + 2) := div_pos hpos_d (by linarith)
          have hdiv_le : δ / ((n : ℝ) + 2) ≤ δ / 2 :=
            div_le_div_of_nonneg_left (le_of_lt hpos_d) (by norm_num) hn2
          let x_n : R3 := BraidClosure.mkR3 (ℓ_trim + δ / ((n : ℝ) + 2)) (x 1) (x 2)
          have hxn0 : x_n 0 = ℓ_trim + δ / ((n : ℝ) + 2) := rfl
          exact hStrict x_n (by rw [hxn0]; linarith) (by rw [hxn0]; dsimp [δ] at hdiv_le; linarith) hxm
        have hLim := hTendstoMk ℓ_trim (x 1) (x 2) δ
        rw [hmk] at hLim
        exact (hComp_surf K_gt).isClosed.mem_of_tendsto hLim (Filter.Eventually.of_forall hSeqMem)

  have hCar_inter : annSurfCarrier K_le ∩ annSurfCarrier K_gt =
      h_emb '' {x : R3 | x 0 = ℓ_trim ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
    rw [hCar_le, hCar_gt]
    apply Set.Subset.antisymm
    · rintro z ⟨⟨_, hz_le⟩, ⟨x, ⟨hx_lo, hx_hi, hxm⟩, rfl⟩⟩
      have hΨx : Ψ (h_emb x) = x := hLeft_col x (by linarith) hx_hi hxm
      rw [hΨx] at hz_le
      exact ⟨x, ⟨le_antisymm hz_le hx_lo, hxm⟩, rfl⟩
    · rintro z ⟨x, ⟨hx0, hxm⟩, rfl⟩
      obtain ⟨hzS, hΨx⟩ := hCol_in x (by linarith) (by linarith) hxm
      refine ⟨⟨hzS, by rw [hΨx, hx0]⟩, ⟨x, ⟨le_of_eq hx0.symm, by linarith, hxm⟩, rfl⟩⟩

  have hEdgeSegTri : ∀ (K : List AnnTri3) (e : R3 × R3),
      e ∈ annDirEdges K → ∃ t ∈ K, segment ℝ e.1 e.2 ⊆ annTriSet t := by
    intro K e he
    dsimp only [annDirEdges] at he
    rcases List.mem_flatMap.mp he with ⟨t, ht, hmem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    refine ⟨t, ht, ?_⟩
    rw [← convexHull_pair]
    refine convexHull_mono ?_
    rcases hmem with rfl | rfl | rfl <;> (rintro x (rfl | rfl) <;> simp)

  have hPerm_D : (annDirEdges K_le ++ annDirEdges K_gt).Perm (annDirEdges S) := by
    have hFlat : ∀ (L : List AnnTri3),
        ((L.filter p_le).flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]) ++
         (L.filter (fun t => !p_le t)).flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])).Perm
        (L.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])) := by
      intro L
      induction L with
      | nil => exact List.Perm.nil
      | cons x xs ih =>
        cases hq : p_le x
        · simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
            List.flatMap_cons]
          have hMid : ((xs.filter p_le).flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]) ++
              ([(x.1, x.2.1), (x.2.1, x.2.2), (x.2.2, x.1)] ++
                (xs.filter (fun t => !p_le t)).flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]))).Perm
              ([(x.1, x.2.1), (x.2.1, x.2.2), (x.2.2, x.1)] ++
                ((xs.filter p_le).flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]) ++
                 (xs.filter (fun t => !p_le t)).flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]))) := by
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.perm_append_comm.append_right _
          exact hMid.trans (ih.append_left _)
        · simp only [List.filter_cons, hq, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
            List.flatMap_cons, List.append_assoc]
          exact ih.append_left _
    exact hFlat S

  have hOldBdry_le :
      {y : R3 | ∃ e ∈ annBdryEdges S, e ∈ annDirEdges K_le ∧ y ∈ segment ℝ e.1 e.2} =
      {z : R3 | z ∈ annBdryCarrier S ∧ Ψ z 0 < ℓ_buf} := by
    apply Set.Subset.antisymm
    · rintro y ⟨e, heB, heL, hy⟩
      have hyB : y ∈ annBdryCarrier S := ⟨e, heB, hy⟩
      obtain ⟨t, htL, hseg⟩ := hEdgeSegTri K_le e heL
      have hy0_le : Ψ y 0 ≤ ℓ_trim := hKle_bound t htL y (hseg hy)
      rcases hBdry_dichot y hyB with hlt | heq
      · exact ⟨hyB, hlt⟩
      · linarith
    · rintro z ⟨⟨e, heB, hz_seg⟩, hz_lt⟩
      have heD : e ∈ annDirEdges S := (List.mem_filter.mp heB).1
      rcases List.mem_append.mp (hPerm_D.mem_iff.mpr heD) with heL | heG
      · exact ⟨e, heB, heL, hz_seg⟩
      · obtain ⟨t, htG, hseg⟩ := hEdgeSegTri K_gt e heG
        have hz_ge : ℓ_trim ≤ Ψ z 0 := hKgt_bound t htG z (hseg hz_seg)
        linarith

  have hOldBdry_gt :
      {y : R3 | ∃ e ∈ annBdryEdges S, e ∈ annDirEdges K_gt ∧ y ∈ segment ℝ e.1 e.2} =
      h_emb '' {x : R3 | x 0 = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
    rw [← hBdry_col]
    apply Set.Subset.antisymm
    · rintro y ⟨e, heB, heG, hy⟩
      have hyB : y ∈ annBdryCarrier S := ⟨e, heB, hy⟩
      obtain ⟨t, htG, hseg⟩ := hEdgeSegTri K_gt e heG
      have hy0_ge : ℓ_trim ≤ Ψ y 0 := hKgt_bound t htG y (hseg hy)
      exact ⟨hyB, by linarith⟩
    · rintro z ⟨⟨e, heB, hz_seg⟩, hz_ge⟩
      have hz0_c1 : Ψ z 0 = c₁ := by
        rcases hBdry_dichot z ⟨e, heB, hz_seg⟩ with hlt | heq
        · linarith
        · exact heq
      have heD : e ∈ annDirEdges S := (List.mem_filter.mp heB).1
      rcases List.mem_append.mp (hPerm_D.mem_iff.mpr heD) with heL | heG
      · obtain ⟨t, htL, hseg⟩ := hEdgeSegTri K_le e heL
        have hz_le : Ψ z 0 ≤ ℓ_trim := hKle_bound t htL z (hseg hz_seg)
        linarith
      · exact ⟨e, heB, heG, hz_seg⟩

  have hBdry_le : annBdryCarrier K_le =
      {z : R3 | z ∈ annBdryCarrier S ∧ Ψ z 0 < ℓ_buf} ∪
      h_emb '' {x : R3 | x 0 = ℓ_trim ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
    rw [hBdry_le_raw, hOldBdry_le, hCar_inter]

  have hBdry_gt : annBdryCarrier K_gt =
      h_emb '' {x : R3 | (x 0 = ℓ_trim ∨ x 0 = c₁) ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
    rw [hBdry_gt_raw, hOldBdry_gt, hCar_inter, ← Set.image_union]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto

  exact ⟨K_le, K_gt, hOri_le, hOri_gt, hSub_le, hSub_gt,
    hCar_le, hCar_gt, hBdry_le, hBdry_gt, hChi_eq⟩


theorem square_tube_box_torus_shell_retract (c_cut : ℝ) (p : ℝ × ℝ) (r₀ r_band : ℝ)
    (hc_pos : 0 < c_cut)
    (hr_pos : 0 < r_band)
    (hr₀_ge : 2 * r_band ≤ r₀) :
    let D_box : Set R3 :=
      {x : R3 | |x 0| ≤ c_cut ∧ |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤ r_band}
    ∃ (Θ_fwd Θ_back : R3 → R3),
      ContinuousOn Θ_fwd D_box ∧
      Set.MapsTo Θ_fwd D_box (plTorusShell (1 / 4) (1 / 2)) ∧
      ContinuousOn Θ_back (plTorusShell (1 / 4) (1 / 2)) ∧
      Set.MapsTo Θ_back (plTorusShell (1 / 4) (1 / 2)) D_box ∧
      (∀ x ∈ D_box, Θ_back (Θ_fwd x) = x) :=
by
  intro D_box
  let clamp₁ : ℝ → ℝ := fun t => max (-1 : ℝ) (min 1 t)
  let M_box : R3 → ℝ := fun x => max (|x 1 - p.1|) (|x 2 - p.2|)
  let s_rad : R3 → ℝ := fun x => 2 + (1 / 8 : ℝ) * ((M_box x - r₀) / r_band)
  let Θ_fwd : R3 → R3 := fun x =>
    BraidClosure.mkR3
      ((s_rad x / M_box x) * (x 1 - p.1))
      ((s_rad x / M_box x) * (x 2 - p.2))
      ((3 / 8 : ℝ) + (1 / 16 : ℝ) * (x 0 / c_cut))
  let M_tor : R3 → ℝ := fun u => max (|u 0|) (|u 1|)
  let r_back : R3 → ℝ := fun u => r₀ + r_band * clamp₁ (8 * (M_tor u - 2))
  let Θ_back : R3 → R3 := fun u =>
    BraidClosure.mkR3
      (c_cut * clamp₁ (16 * (u 2 - 3 / 8)))
      (p.1 + (r_back u / M_tor u) * u 0)
      (p.2 + (r_back u / M_tor u) * u 1)

  have hCont_clamp : Continuous clamp₁ :=
    continuous_const.max (continuous_const.min continuous_id)
  have hClamp_bounds : ∀ t : ℝ, -1 ≤ clamp₁ t ∧ clamp₁ t ≤ 1 := by
    intro t
    exact ⟨le_max_left (-1) (min 1 t), max_le (by norm_num) (min_le_left 1 t)⟩
  have hClamp_abs : ∀ t : ℝ, |clamp₁ t| ≤ 1 :=
    fun t => abs_le.mpr (hClamp_bounds t)
  have hClamp_id : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → clamp₁ t = t := by
    intro t ht_lo ht_hi
    dsimp only [clamp₁]
    rw [min_eq_right ht_hi, max_eq_right ht_lo]

  have hScaleMax : ∀ {a b s : ℝ}, 0 < max (|a|) (|b|) → 0 < s →
      max (|(s / max (|a|) (|b|)) * a|) (|(s / max (|a|) (|b|)) * b|) = s := by
    intro a b s hM hs
    let M : ℝ := max (|a|) (|b|)
    have hc_pos : 0 < s / M := div_pos hs hM
    have hc_nonneg : 0 ≤ s / M := le_of_lt hc_pos
    have hM_ne : M ≠ 0 := ne_of_gt hM
    change max (|(s / M) * a|) (|(s / M) * b|) = s
    rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ hc_nonneg]
    exact div_mul_cancel₀ s hM_ne

  have hDbox_bounds : ∀ x ∈ D_box,
      0 < M_box x ∧
      (-1 ≤ x 0 / c_cut ∧ x 0 / c_cut ≤ 1) ∧
      (-1 ≤ (M_box x - r₀) / r_band ∧ (M_box x - r₀) / r_band ≤ 1) ∧
      0 < s_rad x ∧
      |s_rad x - 2| ≤ 1 / 8 ∧
      (5 / 16 : ℝ) ≤ (Θ_fwd x) 2 ∧ (Θ_fwd x) 2 ≤ 7 / 16 := by
    intro x hx
    rcases abs_le.mp hx.1 with ⟨hx0_lo, hx0_hi⟩
    have hx_rad : |M_box x - r₀| ≤ r_band := hx.2
    rcases abs_le.mp hx_rad with ⟨hM_lo, hM_hi⟩
    have hM_pos : 0 < M_box x := by linarith
    have hq0_lo : -1 ≤ x 0 / c_cut := by
      rw [le_div_iff₀ hc_pos]; linarith
    have hq0_hi : x 0 / c_cut ≤ 1 := by
      rw [div_le_iff₀ hc_pos]; linarith
    have hqr_lo : -1 ≤ (M_box x - r₀) / r_band := by
      rw [le_div_iff₀ hr_pos]; linarith
    have hqr_hi : (M_box x - r₀) / r_band ≤ 1 := by
      rw [div_le_iff₀ hr_pos]; linarith
    have hs_lo : (15 / 8 : ℝ) ≤ s_rad x := by dsimp only [s_rad]; linarith
    have hs_hi : s_rad x ≤ 17 / 8 := by dsimp only [s_rad]; linarith
    have hs_pos : 0 < s_rad x := by linarith
    have hs_abs : |s_rad x - 2| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hfwd2_eq : (Θ_fwd x) 2 = (3 / 8 : ℝ) + (1 / 16 : ℝ) * (x 0 / c_cut) := rfl
    have hfwd2_lo : (5 / 16 : ℝ) ≤ (Θ_fwd x) 2 := by rw [hfwd2_eq]; linarith
    have hfwd2_hi : (Θ_fwd x) 2 ≤ 7 / 16 := by rw [hfwd2_eq]; linarith
    exact ⟨hM_pos, ⟨hq0_lo, hq0_hi⟩, ⟨hqr_lo, hqr_hi⟩, hs_pos, hs_abs, hfwd2_lo, hfwd2_hi⟩

  have hMtor_pos : ∀ u ∈ plTorusShell (1 / 4) (1 / 2), 0 < M_tor u := by
    intro u hu
    have h1 : |M_tor u - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hu.2
    linarith [(abs_le.mp h1).1]

  have hMtor_fwd : ∀ x ∈ D_box, M_tor (Θ_fwd x) = s_rad x := by
    intro x hx
    obtain ⟨hM_pos, _, _, hs_pos, _, _, _⟩ := hDbox_bounds x hx
    have hf0 : (Θ_fwd x) 0 = (s_rad x / M_box x) * (x 1 - p.1) := rfl
    have hf1 : (Θ_fwd x) 1 = (s_rad x / M_box x) * (x 2 - p.2) := rfl
    dsimp only [M_tor]
    rw [hf0, hf1]
    exact hScaleMax hM_pos hs_pos

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_Mbox : Continuous M_box :=
    (((hCont_coord 1).sub continuous_const).abs).max (((hCont_coord 2).sub continuous_const).abs)
  have hCont_srad : Continuous s_rad :=
    continuous_const.add (continuous_const.mul ((hCont_Mbox.sub continuous_const).div_const r_band))
  have hCont_fwd2 : Continuous (fun x : R3 => (3 / 8 : ℝ) + (1 / 16 : ℝ) * (x 0 / c_cut)) :=
    continuous_const.add (continuous_const.mul ((hCont_coord 0).div_const c_cut))
  have hContOn_cfwd : ContinuousOn (fun x : R3 => s_rad x / M_box x) D_box :=
    hCont_srad.continuousOn.div hCont_Mbox.continuousOn
      (fun x hx => ne_of_gt (hDbox_bounds x hx).1)
  have hCont_fwd : ContinuousOn Θ_fwd D_box := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun i => ?_)
    fin_cases i <;> dsimp [Θ_fwd, BraidClosure.mkR3]
    · exact hContOn_cfwd.mul ((hCont_coord 1).sub continuous_const).continuousOn
    · exact hContOn_cfwd.mul ((hCont_coord 2).sub continuous_const).continuousOn
    · exact hCont_fwd2.continuousOn

  have hMaps_fwd : Set.MapsTo Θ_fwd D_box (plTorusShell (1 / 4) (1 / 2)) := by
    intro x hx
    obtain ⟨_, _, _, _, hs_abs, hfwd2_lo, hfwd2_hi⟩ := hDbox_bounds x hx
    have hMtor_eq : max (|(Θ_fwd x) 0|) (|(Θ_fwd x) 1|) = s_rad x := hMtor_fwd x hx
    have hfwd2_abs : |(Θ_fwd x) 2| = (Θ_fwd x) 2 := abs_of_pos (by linarith)
    change 1 / 4 ≤ max (|max (|(Θ_fwd x) 0|) (|(Θ_fwd x) 1|) - 2|) (|(Θ_fwd x) 2|) ∧
      max (|max (|(Θ_fwd x) 0|) (|(Θ_fwd x) 1|) - 2|) (|(Θ_fwd x) 2|) ≤ 1 / 2
    rw [hMtor_eq, hfwd2_abs]
    exact ⟨le_trans (by linarith) (le_max_right _ _), max_le (by linarith) (by linarith)⟩

  have hCont_Mtor : Continuous M_tor :=
    ((hCont_coord 0).abs).max ((hCont_coord 1).abs)
  have hCont_rback : Continuous r_back :=
    continuous_const.add
      (continuous_const.mul (hCont_clamp.comp (continuous_const.mul (hCont_Mtor.sub continuous_const))))
  have hCont_back0 : Continuous (fun u : R3 => c_cut * clamp₁ (16 * (u 2 - 3 / 8))) :=
    continuous_const.mul
      (hCont_clamp.comp (continuous_const.mul ((hCont_coord 2).sub continuous_const)))
  have hContOn_cback :
      ContinuousOn (fun u : R3 => r_back u / M_tor u) (plTorusShell (1 / 4) (1 / 2)) :=
    hCont_rback.continuousOn.div hCont_Mtor.continuousOn
      (fun u hu => ne_of_gt (hMtor_pos u hu))
  have hCont_back : ContinuousOn Θ_back (plTorusShell (1 / 4) (1 / 2)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun i => ?_)
    fin_cases i <;> dsimp [Θ_back, BraidClosure.mkR3]
    · exact hCont_back0.continuousOn
    · exact continuousOn_const.add (hContOn_cback.mul (hCont_coord 0).continuousOn)
    · exact continuousOn_const.add (hContOn_cback.mul (hCont_coord 1).continuousOn)

  have hMaps_back : Set.MapsTo Θ_back (plTorusShell (1 / 4) (1 / 2)) D_box := by
    intro u hu
    have hM_pos : 0 < M_tor u := hMtor_pos u hu
    let t₀ : ℝ := clamp₁ (16 * (u 2 - 3 / 8))
    let t_r : ℝ := clamp₁ (8 * (M_tor u - 2))
    have ht₀_abs : |t₀| ≤ 1 := hClamp_abs _
    have htr_bounds : -1 ≤ t_r ∧ t_r ≤ 1 := hClamp_bounds _
    have htr_abs : |t_r| ≤ 1 := hClamp_abs _
    have hb0 : (Θ_back u) 0 = c_cut * t₀ := rfl
    have hb1 : (Θ_back u) 1 - p.1 = (r_back u / M_tor u) * u 0 := by
      change (p.1 + (r_back u / M_tor u) * u 0) - p.1 = _
      ring
    have hb2 : (Θ_back u) 2 - p.2 = (r_back u / M_tor u) * u 1 := by
      change (p.2 + (r_back u / M_tor u) * u 1) - p.2 = _
      ring
    have hr_pos' : 0 < r_back u := by
      change 0 < r₀ + r_band * t_r
      nlinarith [htr_bounds.1]
    have hMbox_back : max (|(Θ_back u) 1 - p.1|) (|(Θ_back u) 2 - p.2|) = r_back u := by
      rw [hb1, hb2]
      exact hScaleMax hM_pos hr_pos'
    refine ⟨?_, ?_⟩
    · rw [hb0, abs_mul, abs_of_pos hc_pos]
      nlinarith
    · rw [hMbox_back]
      have hsub : r_back u - r₀ = r_band * t_r := by
        change (r₀ + r_band * t_r) - r₀ = r_band * t_r
        ring
      rw [hsub, abs_mul, abs_of_pos hr_pos]
      nlinarith

  have hLeftInv : ∀ x ∈ D_box, Θ_back (Θ_fwd x) = x := by
    intro x hx
    obtain ⟨hM_pos, ⟨hq0_lo, hq0_hi⟩, ⟨hqr_lo, hqr_hi⟩, hs_pos, _, _, _⟩ := hDbox_bounds x hx
    let u : R3 := Θ_fwd x
    have hMtor_u : M_tor u = s_rad x := hMtor_fwd x hx
    have harg_r : 8 * (M_tor u - 2) = (M_box x - r₀) / r_band := by
      rw [hMtor_u]
      dsimp only [s_rad]
      ring
    have hr_back_u : r_back u = M_box x := by
      dsimp only [r_back]
      rw [harg_r, hClamp_id _ hqr_lo hqr_hi, mul_div_cancel₀ _ (ne_of_gt hr_pos)]
      ring
    have harg_0 : 16 * (u 2 - 3 / 8) = x 0 / c_cut := by
      have hu2 : u 2 = (3 / 8 : ℝ) + (1 / 16 : ℝ) * (x 0 / c_cut) := rfl
      rw [hu2]
      ring
    have hu0 : u 0 = (s_rad x / M_box x) * (x 1 - p.1) := rfl
    have hu1 : u 1 = (s_rad x / M_box x) * (x 2 - p.2) := rfl
    have hM_ne : M_box x ≠ 0 := ne_of_gt hM_pos
    have hs_ne : s_rad x ≠ 0 := ne_of_gt hs_pos
    ext i
    fin_cases i
    · change c_cut * clamp₁ (16 * (u 2 - 3 / 8)) = x 0
      rw [harg_0, hClamp_id _ hq0_lo hq0_hi]
      exact mul_div_cancel₀ (x 0) (ne_of_gt hc_pos)
    · change p.1 + (r_back u / M_tor u) * u 0 = x 1
      rw [hr_back_u, hMtor_u, hu0]
      field_simp [hM_ne, hs_ne]
      ring
    · change p.2 + (r_back u / M_tor u) * u 1 = x 2
      rw [hr_back_u, hMtor_u, hu1]
      field_simp [hM_ne, hs_ne]
      ring

  exact ⟨Θ_fwd, Θ_back, hCont_fwd, hMaps_fwd, hCont_back, hMaps_back, hLeftInv⟩


theorem high_genus_square_tube_essential_loop (hCutPlanes : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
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
    (hFrameZero : ∀ (c r₁ r₂ : ℝ) (T_cap : List AnnTri3),
      0 < r₁ → r₁ < r₂ → IsOrientedTriSurf2 T_cap →
      annSurfCarrier T_cap = planarFrame c r₁ r₂ →
      annBdryCarrier T_cap = planarFrameBdry c r₁ ∪ planarFrameBdry c r₂ →
      annNegTwoChi T_cap = 0)
    (hKernelLoop : ∀ (S : List AnnTri3) (Φ : R3 → R3),
      S ≠ [] → IsOrientedTriSurf2 S → annBdryEdges S ≠ [] →
      IsPreconnected (annSurfCarrier S) → 4 ≤ annNegTwoChi S →
      ContinuousOn Φ (annSurfCarrier S) →
      Set.MapsTo Φ (annSurfCarrier S) (plTorusShell (1 / 4) (1 / 2)) →
      ∃ γ₀ : ℝ → R3,
        ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) ∧ γ₀ 0 = γ₀ 1 ∧
        Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (annSurfCarrier S) ∧
        ¬ IsNullhomotopicLoopIn (annSurfCarrier S) γ₀ ∧
        IsNullhomotopicLoopIn (plTorusShell (1 / 4) (1 / 2)) (Φ ∘ γ₀))
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv Φ_step : R3 → R3)
    (Y_m : Set R3) (p : ℝ × ℝ) (r₀ δ_r δ_col μ_r : ℝ)
    (K : List AnnTri3)
    (hCont_ht : Continuous h_tilde)
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_ht : ∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde)
    (hSub_Y : Y_m ⊆ h_tilde '' Set.univ)
    (hK_in_Y : annSurfCarrier K ⊆ Y_m)
    (hδ_pos : 0 < δ_r)
    (hr₀_ge : 4 * δ_r ≤ r₀)
    (hμ_pos : 0 < μ_r)
    (hμ_le : 2 * μ_r ≤ δ_r)
    (hGPA_Φ : ∀ i : Fin 3, IsGlobalPA (fun z => Φ_step z i))
    (hΦ_col :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      ∀ x : R3, c₁ - 3 * δ_x ≤ |x 0| → |x 0| ≤ c₁ + 2 * δ_x →
        r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) →
        max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r →
        Φ_step (h_tilde x) = x)
    (hΦ_err : ∀ z ∈ Y_m, ∀ i : Fin 3,
      |Φ_step z i - h_tilde_inv z i| < min (δ_col / 16) (μ_r / 8))
    (hK :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let c_a : ℝ := c₁ - (7 / 4 : ℝ) * (η / 16)
      IsCollarSquareTubeSurf h_tilde h_tilde_inv c₁ c_a p r₀ δ_r K ∧
      0 < δ_col ∧ δ_col ≤ (c₁ - c_a) / 7 ∧
      {z : R3 | z ∈ annSurfCarrier K ∧ c_a - δ_col ≤ |h_tilde_inv z 0|} =
        h_tilde '' {x : R3 | c_a - δ_col ≤ |x 0| ∧ |x 0| ≤ c₁ ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} ∧
      (∀ z ∈ annSurfCarrier K,
        |max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|) - r₀| ≤ δ_r - 2 * μ_r) ∧
      4 ≤ annNegTwoChi K) :
    let c_a : ℝ := 1 - (3 / 4 : ℝ) * η - (7 / 4 : ℝ) * (η / 16)
    let ℓ_trim : ℝ := c_a - (14 / 16 : ℝ) * δ_col
    let ℓ₁' : ℝ := c_a - (8 / 16 : ℝ) * δ_col
    let F_open : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| < ℓ₁'}
    let U_tube : Set R3 :=
      h_tilde '' {x : R3 | |x 0| < ℓ₁' ∧
        |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| < δ_r - (3 / 2 : ℝ) * μ_r}
    ∃ γ₀ : ℝ → R3,
      ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) ∧
      γ₀ 0 = γ₀ 1 ∧
      Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1)
        {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ_trim} ∧
      ¬ IsNullhomotopicLoopIn F_open γ₀ ∧
      IsNullhomotopicLoopIn U_tube γ₀ :=
by
  classical
  intro c_a ℓ_trim ℓ₁' F_open U_tube
  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  let δ_x : ℝ := η / 16
  let ℓ_buf : ℝ := c_a - (15 / 16 : ℝ) * δ_col
  let c_cut : ℝ := c_a - (13 / 16 : ℝ) * δ_col
  let r_band : ℝ := δ_r - (7 / 4 : ℝ) * μ_r
  rcases hK with ⟨hColSurf, hδ_col_pos, hδ_col_le, hK_col, hK_rad, hK_chi⟩
  rcases hColSurf with ⟨_, hK_ori, hK_conn, _, hK_bdry, _⟩
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  have hr₀_pos : 0 < r₀ := by linarith
  have hℓ_buf_pos : 0 < ℓ_buf := by
    dsimp [ℓ_buf, c_a, c₁, δ_x] at hδ_col_le ⊢; linarith
  have h_lt_buf_trim : ℓ_buf < ℓ_trim := by dsimp [ℓ_buf, ℓ_trim]; linarith
  have h_lt_trim_cut : ℓ_trim < c_cut := by dsimp [ℓ_trim, c_cut]; linarith
  have h_lt_cut_ℓ1 : c_cut < ℓ₁' := by dsimp [c_cut, ℓ₁']; linarith
  have h_lt_ℓ1_c1 : ℓ₁' < c₁ := by
    dsimp [ℓ₁', c_a, c₁, δ_x] at hδ_col_le ⊢; linarith
  have h_lt_trim_c1 : ℓ_trim < c₁ :=
    lt_trans h_lt_trim_cut (lt_trans h_lt_cut_ℓ1 h_lt_ℓ1_c1)
  have hℓ_trim_pos : 0 < ℓ_trim := lt_trans hℓ_buf_pos h_lt_buf_trim
  have hc_cut_pos : 0 < c_cut := lt_trans hℓ_trim_pos h_lt_trim_cut
  have hc₁_pos : 0 < c₁ := lt_trans hℓ_trim_pos h_lt_trim_c1
  have hr_band_pos : 0 < r_band := by dsimp [r_band]; linarith
  have hr_band_ge : δ_r - 2 * μ_r ≤ r_band := by dsimp [r_band]; linarith
  have hr_band_lt : r_band < δ_r - (3 / 2 : ℝ) * μ_r := by dsimp [r_band]; linarith
  have hr₀_ge_band : 2 * r_band ≤ r₀ := by dsimp [r_band]; linarith

  have hCol_fwd : ∀ x : R3, c_a - δ_col ≤ |x 0| → |x 0| ≤ c₁ →
      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ →
      h_tilde x ∈ annSurfCarrier K ∧ Φ_step (h_tilde x) = x := by
    intro x hx_lo hx_hi hxm
    have hmem : h_tilde x ∈ h_tilde '' {u : R3 | c_a - δ_col ≤ |u 0| ∧ |u 0| ≤ c₁ ∧
        max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} := ⟨x, ⟨hx_lo, hx_hi, hxm⟩, rfl⟩
    rw [← hK_col] at hmem
    refine ⟨hmem.1, hΦ_col x ?_ ?_ ?_ ?_⟩
    · dsimp [c_a, c₁, δ_x] at hδ_col_le hx_lo ⊢; linarith
    · dsimp [c₁, δ_x] at hx_hi ⊢; linarith
    · rw [hxm]; linarith
    · rw [hxm]; linarith

  have hDeep_col : ∀ z ∈ annSurfCarrier K, ℓ_buf ≤ |Φ_step z 0| →
      ∃ x : R3, ℓ_buf ≤ |x 0| ∧ |x 0| ≤ c₁ ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ ∧ z = h_tilde x ∧ Φ_step z = x := by
    intro z hzK hz_ge
    have hd0 : |Φ_step z 0 - h_tilde_inv z 0| < δ_col / 16 :=
      lt_of_lt_of_le (hΦ_err z (hK_in_Y hzK) 0) (min_le_left _ _)
    have hinv_ge : c_a - δ_col ≤ |h_tilde_inv z 0| := by
      have htri : |Φ_step z 0| ≤ |h_tilde_inv z 0| + |Φ_step z 0 - h_tilde_inv z 0| := by
        calc |Φ_step z 0| = |h_tilde_inv z 0 + (Φ_step z 0 - h_tilde_inv z 0)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      dsimp [ℓ_buf] at hz_ge; linarith
    have hmem : z ∈ {w : R3 | w ∈ annSurfCarrier K ∧ c_a - δ_col ≤ |h_tilde_inv w 0|} :=
      ⟨hzK, hinv_ge⟩
    rw [hK_col] at hmem
    rcases hmem with ⟨x, ⟨hx_lo, hx_hi, hxm⟩, rfl⟩
    have hΦx : Φ_step (h_tilde x) = x := (hCol_fwd x hx_lo hx_hi hxm).2
    exact ⟨x, hΦx ▸ hz_ge, hx_hi, hxm, rfl, hΦx⟩

  have hIn_col : ∀ x : R3, ℓ_buf ≤ |x 0| → |x 0| ≤ c₁ →
      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ →
      h_tilde x ∈ annSurfCarrier K ∧ Φ_step (h_tilde x) = x := by
    intro x hx_lo hx_hi hxm
    exact hCol_fwd x (le_trans (by dsimp [ℓ_buf]; linarith) hx_lo) hx_hi hxm

  let ι₀ : R3 →ᵃ[ℝ] R3 :=
    ({ toFun := fun x => BraidClosure.mkR3 (-x 0) (x 1) (x 2)
       map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, add_comm]
       map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] } :
      R3 →ₗ[ℝ] R3).toAffineMap
  have hι₀_apply : ∀ x : R3, ι₀ x = BraidClosure.mkR3 (-x 0) (x 1) (x 2) := fun _ => rfl
  have hι₀_0 : ∀ x : R3, (ι₀ x) 0 = -x 0 := fun _ => rfl
  have hι₀_1 : ∀ x : R3, (ι₀ x) 1 = x 1 := fun _ => rfl
  have hι₀_2 : ∀ x : R3, (ι₀ x) 2 = x 2 := fun _ => rfl
  have hι₀_inv : ∀ x : R3, ι₀ (ι₀ x) = x := by
    intro x; ext i; fin_cases i <;> simp [hι₀_apply, BraidClosure.mkR3]
  have hCont_ι₀ : Continuous ι₀ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [hι₀_apply, BraidClosure.mkR3]
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).neg
    · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
    · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  have hInner_mkR3 : ∀ (a₀ a₁ a₂ : ℝ) (v : R3),
      inner ℝ (BraidClosure.mkR3 a₀ a₁ a₂) v = a₀ * v 0 + a₁ * v 1 + a₂ * v 2 := by
    intro a₀ a₁ a₂ v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change v 0 * a₀ + v 1 * a₁ + v 2 * a₂ = a₀ * v 0 + a₁ * v 1 + a₂ * v 2
    ring
  have hInner_ι₀ : ∀ u v : R3, inner ℝ (ι₀ u) v = inner ℝ u (ι₀ v) := by
    intro u v
    rw [hι₀_apply, hInner_mkR3, PiLp.inner_apply, Fin.sum_univ_three]
    change -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = (ι₀ v) 0 * u 0 + (ι₀ v) 1 * u 1 + (ι₀ v) 2 * u 2
    rw [hι₀_0, hι₀_1, hι₀_2]
    ring

  let q_buf_p : R3 × ℝ := (BraidClosure.mkR3 1 0 0, ℓ_buf)
  let q_buf_m : R3 × ℝ := (BraidClosure.mkR3 1 0 0, -ℓ_buf)
  let q_trim_p : R3 × ℝ := (BraidClosure.mkR3 1 0 0, ℓ_trim)
  let q_trim_m : R3 × ℝ := (BraidClosure.mkR3 1 0 0, -ℓ_trim)
  let q_mit_1 : R3 × ℝ := (BraidClosure.mkR3 0 1 (-1), p.1 - p.2)
  let q_mit_2 : R3 × ℝ := (BraidClosure.mkR3 0 1 1, p.1 + p.2)
  let topCrease : List (R3 × ℝ) := sqFlareCreasePlanes ℓ_trim c₁ p r₀
  let botCrease : List (R3 × ℝ) := topCrease.map (fun q => (ι₀ q.1, q.2))
  let modelPlanes : List (R3 × ℝ) :=
    [q_buf_p, q_buf_m, q_trim_p, q_trim_m, q_mit_1, q_mit_2] ++ topCrease ++ botCrease

  obtain ⟨hCont_Φ0, cells₀, hPart₀, hAff₀⟩ := hGPA_Φ 0
  obtain ⟨hCont_Φ1, cells₁, hPart₁, hAff₁⟩ := hGPA_Φ 1
  obtain ⟨hCont_Φ2, cells₂, hPart₂, hAff₂⟩ := hGPA_Φ 2
  let w₀ : PolyCell3 → R3 := fun H => if h : H ∈ cells₀ then (hAff₀ H h).choose else 0
  let d₀ : PolyCell3 → ℝ := fun H => if h : H ∈ cells₀ then (hAff₀ H h).choose_spec.choose else 0
  have hw₀ : ∀ H (hH : H ∈ cells₀), ∀ z ∈ polyCellSet H,
      Φ_step z 0 = inner ℝ (w₀ H) z + d₀ H := by
    intro H hH z hz; dsimp only [w₀, d₀]; simp only [hH, ↓reduceDIte]
    exact (hAff₀ H hH).choose_spec.choose_spec z hz
  let w₁ : PolyCell3 → R3 := fun H => if h : H ∈ cells₁ then (hAff₁ H h).choose else 0
  let d₁ : PolyCell3 → ℝ := fun H => if h : H ∈ cells₁ then (hAff₁ H h).choose_spec.choose else 0
  have hw₁ : ∀ H (hH : H ∈ cells₁), ∀ z ∈ polyCellSet H,
      Φ_step z 1 = inner ℝ (w₁ H) z + d₁ H := by
    intro H hH z hz; dsimp only [w₁, d₁]; simp only [hH, ↓reduceDIte]
    exact (hAff₁ H hH).choose_spec.choose_spec z hz
  let w₂ : PolyCell3 → R3 := fun H => if h : H ∈ cells₂ then (hAff₂ H h).choose else 0
  let d₂ : PolyCell3 → ℝ := fun H => if h : H ∈ cells₂ then (hAff₂ H h).choose_spec.choose else 0
  have hw₂ : ∀ H (hH : H ∈ cells₂), ∀ z ∈ polyCellSet H,
      Φ_step z 2 = inner ℝ (w₂ H) z + d₂ H := by
    intro H hH z hz; dsimp only [w₂, d₂]; simp only [hH, ↓reduceDIte]
    exact (hAff₂ H hH).choose_spec.choose_spec z hz

  let mkAff3 : R3 → ℝ → R3 → ℝ → R3 → ℝ → (R3 →ᵃ[ℝ] R3) := fun u₀ c₀ u₁ c₁ u₂ c₂ =>
    ({ toFun := fun z => BraidClosure.mkR3 (inner ℝ u₀ z) (inner ℝ u₁ z) (inner ℝ u₂ z)
       map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right]
       map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_smul_right] } :
      R3 →ₗ[ℝ] R3).toAffineMap +
      AffineMap.const ℝ R3 (BraidClosure.mkR3 c₀ c₁ c₂)
  let pbPlane : R3 → ℝ → R3 → ℝ → R3 → ℝ → (R3 × ℝ) → (R3 × ℝ) :=
    fun u₀ c₀ u₁ c₁ u₂ c₂ q =>
      (q.1 0 • u₀ + q.1 1 • u₁ + q.1 2 • u₂,
       q.2 - (q.1 0 * c₀ + q.1 1 * c₁ + q.1 2 * c₂))
  let cellPlanes : List (R3 × ℝ) := (cells₀ ++ cells₁ ++ cells₂).flatMap id
  let pbPlanes : List (R3 × ℝ) :=
    cells₀.flatMap fun H₀ =>
      cells₁.flatMap fun H₁ =>
        cells₂.flatMap fun H₂ =>
          modelPlanes.map (pbPlane (w₀ H₀) (d₀ H₀) (w₁ H₁) (d₁ H₁) (w₂ H₂) (d₂ H₂))
  let planes_all : List (R3 × ℝ) := cellPlanes ++ pbPlanes
  let K₂ : List AnnTri3 := cutSurfByPlanes planes_all K
  obtain ⟨_, hOri_K₂, hCar_K₂, hBdry_K₂, hChi_K₂, _, hCut_K₂⟩ := hCutPlanes planes_all K hK_ori

  have hPA_K₂ : ∀ t ∈ K₂,
      (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step A (annTriSet t)) ∧
      (∀ q ∈ modelPlanes,
        (∀ y ∈ annTriSet t, inner ℝ q.1 (Φ_step y) ≤ q.2) ∨
        (∀ y ∈ annTriSet t, q.2 ≤ inner ℝ q.1 (Φ_step y))) := by
    intro t ht
    have hCentroid_le : ∀ (w : R3) (b : ℝ),
        ((∀ y ∈ annTriSet t, inner ℝ w y ≤ b) ∨ (∀ y ∈ annTriSet t, b ≤ inner ℝ w y)) →
        inner ℝ w (triCentroid t) ≤ b →
        ∀ y ∈ annTriSet t, inner ℝ w y ≤ b := by
      intro w b hDisj hc_le
      rcases hDisj with hle | hge
      · exact hle
      · have hv1 : b ≤ inner ℝ w t.1 := hge t.1 (subset_convexHull ℝ _ (by simp))
        have hv2 : b ≤ inner ℝ w t.2.1 := hge t.2.1 (subset_convexHull ℝ _ (by simp))
        have hv3 : b ≤ inner ℝ w t.2.2 := hge t.2.2 (subset_convexHull ℝ _ (by simp))
        have hc_eq : inner ℝ w (triCentroid t) =
            (1 / 3 : ℝ) * (inner ℝ w t.1 + inner ℝ w t.2.1 + inner ℝ w t.2.2) := by
          simp only [triCentroid, inner_smul_right, inner_add_right]
        have hHalfConv : Convex ℝ {y : R3 | inner ℝ w y ≤ b} := by
          intro x hx y hy a c ha hc hac
          change inner ℝ w (a • x + c • y) ≤ b
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          have hx' : inner ℝ w x ≤ b := hx
          have hy' : inner ℝ w y ≤ b := hy
          calc a * inner ℝ w x + c * inner ℝ w y
              ≤ a * b + c * b := add_le_add (mul_le_mul_of_nonneg_left hx' ha)
                  (mul_le_mul_of_nonneg_left hy' hc)
            _ = (a + c) * b := by ring
            _ = b := by rw [hac, one_mul]
        have hSubVerts : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ {y : R3 | inner ℝ w y ≤ b} := by
          rintro z (rfl | rfl | rfl) <;> change inner ℝ w _ ≤ b <;> linarith
        exact convexHull_min hSubVerts hHalfConv
    have hz0 : triCentroid t ∈ {x : R3 | ∃ H ∈ cells₀, x ∈ polyCellSet H} := by
      rw [← hPart₀.2.2]; trivial
    rcases hz0 with ⟨H₀, hH₀, hzH₀⟩
    have hSub₀ : ∀ y ∈ annTriSet t, y ∈ polyCellSet H₀ := by
      intro y hy q hq
      have hq_mem : q ∈ planes_all :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨H₀,
          List.mem_append_left _ (List.mem_append_left _ hH₀), hq⟩)
      exact hCentroid_le q.1 q.2 (hCut_K₂ t ht q hq_mem) (hzH₀ q hq) y hy
    have hz1 : triCentroid t ∈ {x : R3 | ∃ H ∈ cells₁, x ∈ polyCellSet H} := by
      rw [← hPart₁.2.2]; trivial
    rcases hz1 with ⟨H₁, hH₁, hzH₁⟩
    have hSub₁ : ∀ y ∈ annTriSet t, y ∈ polyCellSet H₁ := by
      intro y hy q hq
      have hq_mem : q ∈ planes_all :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨H₁,
          List.mem_append_left _ (List.mem_append_right _ hH₁), hq⟩)
      exact hCentroid_le q.1 q.2 (hCut_K₂ t ht q hq_mem) (hzH₁ q hq) y hy
    have hz2 : triCentroid t ∈ {x : R3 | ∃ H ∈ cells₂, x ∈ polyCellSet H} := by
      rw [← hPart₂.2.2]; trivial
    rcases hz2 with ⟨H₂, hH₂, hzH₂⟩
    have hSub₂ : ∀ y ∈ annTriSet t, y ∈ polyCellSet H₂ := by
      intro y hy q hq
      have hq_mem : q ∈ planes_all :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨H₂,
          List.mem_append_right _ hH₂, hq⟩)
      exact hCentroid_le q.1 q.2 (hCut_K₂ t ht q hq_mem) (hzH₂ q hq) y hy
    let A_t := mkAff3 (w₀ H₀) (d₀ H₀) (w₁ H₁) (d₁ H₁) (w₂ H₂) (d₂ H₂)
    have hEqOn : Set.EqOn Φ_step A_t (annTriSet t) := by
      intro y hy; ext i; fin_cases i
      · exact hw₀ H₀ hH₀ y (hSub₀ y hy)
      · exact hw₁ H₁ hH₁ y (hSub₁ y hy)
      · exact hw₂ H₂ hH₂ y (hSub₂ y hy)
    refine ⟨⟨A_t, hEqOn⟩, ?_⟩
    intro q hq
    let pb := pbPlane (w₀ H₀) (d₀ H₀) (w₁ H₁) (d₁ H₁) (w₂ H₂) (d₂ H₂) q
    have hpb_mem : pb ∈ planes_all :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨H₀, hH₀,
        List.mem_flatMap.mpr ⟨H₁, hH₁,
          List.mem_flatMap.mpr ⟨H₂, hH₂, List.mem_map.mpr ⟨q, hq, rfl⟩⟩⟩⟩)
    have hpb_id : ∀ y ∈ annTriSet t,
        inner ℝ pb.1 y + (q.1 0 * d₀ H₀ + q.1 1 * d₁ H₁ + q.1 2 * d₂ H₂) =
          inner ℝ q.1 (Φ_step y) := by
      intro y hy
      have hL : inner ℝ pb.1 y =
          q.1 0 * inner ℝ (w₀ H₀) y + q.1 1 * inner ℝ (w₁ H₁) y + q.1 2 * inner ℝ (w₂ H₂) y := by
        dsimp only [pb, pbPlane]
        rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
        simp
      have hR : inner ℝ q.1 (Φ_step y) =
          (inner ℝ (w₀ H₀) y + d₀ H₀) * q.1 0 + (inner ℝ (w₁ H₁) y + d₁ H₁) * q.1 1 +
            (inner ℝ (w₂ H₂) y + d₂ H₂) * q.1 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        change (Φ_step y) 0 * q.1 0 + (Φ_step y) 1 * q.1 1 + (Φ_step y) 2 * q.1 2 = _
        rw [hw₀ H₀ hH₀ y (hSub₀ y hy), hw₁ H₁ hH₁ y (hSub₁ y hy), hw₂ H₂ hH₂ y (hSub₂ y hy)]
      rw [hL, hR]; ring
    have hpb2 : pb.2 = q.2 - (q.1 0 * d₀ H₀ + q.1 1 * d₁ H₁ + q.1 2 * d₂ H₂) := rfl
    rcases hCut_K₂ t ht pb hpb_mem with hle | hge
    · left; intro y hy
      have h1 := hle y hy; have h2 := hpb_id y hy; rw [hpb2] at h1; linarith
    · right; intro y hy
      have h1 := hge y hy; have h2 := hpb_id y hy; rw [hpb2] at h1; linarith

  have hMiter_K₂ : ∀ t ∈ K₂,
      ((∀ y ∈ annTriSet t, Φ_step y 1 - p.1 ≤ Φ_step y 2 - p.2) ∨
        (∀ y ∈ annTriSet t, Φ_step y 2 - p.2 ≤ Φ_step y 1 - p.1)) ∧
      ((∀ y ∈ annTriSet t, Φ_step y 1 - p.1 ≤ -(Φ_step y 2 - p.2)) ∨
        (∀ y ∈ annTriSet t, -(Φ_step y 2 - p.2) ≤ Φ_step y 1 - p.1)) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rcases (hPA_K₂ t ht).2 q_mit_1 (by simp [modelPlanes]) with hle | hge
      · left; intro y hy; have h := hle y hy; dsimp only [q_mit_1] at h
        rw [hInner_mkR3] at h; linarith
      · right; intro y hy; have h := hge y hy; dsimp only [q_mit_1] at h
        rw [hInner_mkR3] at h; linarith
    · rcases (hPA_K₂ t ht).2 q_mit_2 (by simp [modelPlanes]) with hle | hge
      · left; intro y hy; have h := hle y hy; dsimp only [q_mit_2] at h
        rw [hInner_mkR3] at h; linarith
      · right; intro y hy; have h := hge y hy; dsimp only [q_mit_2] at h
        rw [hInner_mkR3] at h; linarith

  have hLeft_p1 : ∀ x : R3, ℓ_buf ≤ x 0 → x 0 ≤ c₁ →
      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ → Φ_step (h_tilde x) = x := by
    intro x hx_lo hx_hi hxm
    have hx_abs : |x 0| = x 0 := abs_of_pos (lt_of_lt_of_le hℓ_buf_pos hx_lo)
    exact (hIn_col x (hx_abs.symm ▸ hx_lo) (hx_abs.symm ▸ hx_hi) hxm).2

  have hCol_p1 : {z : R3 | z ∈ annSurfCarrier K₂ ∧ ℓ_buf ≤ Φ_step z 0} =
      h_tilde '' {x : R3 | ℓ_buf ≤ x 0 ∧ x 0 ≤ c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
    rw [hCar_K₂]
    ext z; constructor
    · rintro ⟨hzK, hz_lo⟩
      obtain ⟨x, _, hx_hi, hxm, rfl, hΦx⟩ :=
        hDeep_col z hzK (le_trans hz_lo (le_abs_self _))
      exact ⟨x, ⟨hΦx ▸ hz_lo, (abs_le.mp hx_hi).2, hxm⟩, rfl⟩
    · rintro ⟨x, ⟨hx_lo, hx_hi, hxm⟩, rfl⟩
      have hx_abs : |x 0| = x 0 := abs_of_pos (lt_of_lt_of_le hℓ_buf_pos hx_lo)
      obtain ⟨hxK, hΦx⟩ := hIn_col x (hx_abs.symm ▸ hx_lo) (hx_abs.symm ▸ hx_hi) hxm
      exact ⟨hxK, hΦx.symm ▸ hx_lo⟩

  have hBdry_p1 : {z : R3 | z ∈ annBdryCarrier K₂ ∧ ℓ_buf ≤ Φ_step z 0} =
      h_tilde '' {x : R3 | x 0 = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
    rw [hBdry_K₂, hK_bdry]
    ext z; constructor
    · rintro ⟨⟨x, ⟨hx0_abs, hxm⟩, rfl⟩, hz_lo⟩
      have hΦx : Φ_step (h_tilde x) = x :=
        (hCol_fwd x (by rw [hx0_abs]; dsimp [c_a, c₁, δ_x]; linarith) (le_of_eq hx0_abs) hxm).2
      have hx_lo : ℓ_buf ≤ x 0 := hΦx ▸ hz_lo
      have hx_pos : 0 < x 0 := lt_of_lt_of_le hℓ_buf_pos hx_lo
      rw [abs_of_pos hx_pos] at hx0_abs
      exact ⟨x, ⟨hx0_abs, hxm⟩, rfl⟩
    · rintro ⟨x, ⟨hx0_eq, hxm⟩, rfl⟩
      have hx0_abs : |x 0| = c₁ := by rw [hx0_eq, abs_of_pos hc₁_pos]
      have hΦx : Φ_step (h_tilde x) = x :=
        hLeft_p1 x (by rw [hx0_eq]; linarith) (le_of_eq hx0_eq) hxm
      exact ⟨⟨x, ⟨hx0_abs, hxm⟩, rfl⟩, by rw [hΦx, hx0_eq]; linarith⟩

  have hCut_buf_p1 : ∀ t ∈ K₂,
      (∀ y ∈ annTriSet t, Φ_step y 0 ≤ ℓ_buf) ∨ (∀ y ∈ annTriSet t, ℓ_buf ≤ Φ_step y 0) := by
    intro t ht
    rcases (hPA_K₂ t ht).2 q_buf_p (by simp [modelPlanes]) with hle | hge
    · left; intro y hy; have h := hle y hy; dsimp only [q_buf_p] at h
      rw [hInner_mkR3] at h; linarith
    · right; intro y hy; have h := hge y hy; dsimp only [q_buf_p] at h
      rw [hInner_mkR3] at h; linarith

  have hCut_trim_p1 : ∀ t ∈ K₂,
      (∀ y ∈ annTriSet t, Φ_step y 0 ≤ ℓ_trim) ∨ (∀ y ∈ annTriSet t, ℓ_trim ≤ Φ_step y 0) := by
    intro t ht
    rcases (hPA_K₂ t ht).2 q_trim_p (by simp [modelPlanes]) with hle | hge
    · left; intro y hy; have h := hle y hy; dsimp only [q_trim_p] at h
      rw [hInner_mkR3] at h; linarith
    · right; intro y hy; have h := hge y hy; dsimp only [q_trim_p] at h
      rw [hInner_mkR3] at h; linarith

  obtain ⟨K_le, K_top, hOri_Kle, hOri_Ktop, hSub_Kle, hSub_Ktop,
      hCar_Kle, hCar_Ktop, hBdry_Kle, hBdry_Ktop, hChi_p1⟩ :=
    one_sided_collar_plane_slice_split ℓ_buf ℓ_trim c₁ p r₀ h_tilde Φ_step K₂
      h_lt_buf_trim h_lt_trim_c1 hr₀_pos hOri_K₂ hCont_ht
      hCol_p1 hLeft_p1 hBdry_p1 (fun t ht => (hPA_K₂ t ht).1)
      hCut_buf_p1 hCut_trim_p1 hMiter_K₂

  have hLeft_p2 : ∀ x : R3, ℓ_buf ≤ x 0 → x 0 ≤ c₁ →
      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ → (ι₀ ∘ Φ_step) ((h_tilde ∘ ι₀) x) = x := by
    intro x hx_lo hx_hi hxm
    have hy_abs : |(ι₀ x) 0| = x 0 := by
      rw [hι₀_0, abs_neg, abs_of_pos (lt_of_lt_of_le hℓ_buf_pos hx_lo)]
    have hym : max (|(ι₀ x) 1 - p.1|) (|(ι₀ x) 2 - p.2|) = r₀ := by
      rw [hι₀_1, hι₀_2]; exact hxm
    have hΦy : Φ_step (h_tilde (ι₀ x)) = ι₀ x :=
      (hIn_col (ι₀ x) (hy_abs.symm ▸ hx_lo) (hy_abs.symm ▸ hx_hi) hym).2
    dsimp only [Function.comp_apply]
    rw [hΦy, hι₀_inv]

  have hCol_p2 : {z : R3 | z ∈ annSurfCarrier K_le ∧ ℓ_buf ≤ (ι₀ ∘ Φ_step) z 0} =
      (h_tilde ∘ ι₀) '' {x : R3 | ℓ_buf ≤ x 0 ∧ x 0 ≤ c₁ ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
    rw [hCar_Kle, hCar_K₂]
    ext z; constructor
    · rintro ⟨⟨hzK, _⟩, hz_lo⟩
      have hz_lo' : ℓ_buf ≤ -Φ_step z 0 := hz_lo
      obtain ⟨y, _, hy_hi, hym, rfl, hΦy⟩ :=
        hDeep_col z hzK (le_trans hz_lo' (neg_le_abs _))
      refine ⟨ι₀ y, ⟨by rw [hι₀_0]; linarith [hΦy ▸ hz_lo'],
        by rw [hι₀_0]; exact le_trans (neg_le_abs _) hy_hi,
        by rw [hι₀_1, hι₀_2]; exact hym⟩, ?_⟩
      dsimp only [Function.comp_apply]; rw [hι₀_inv]
    · rintro ⟨x, ⟨hx_lo, hx_hi, hxm⟩, rfl⟩
      have hy_abs : |(ι₀ x) 0| = x 0 := by
        rw [hι₀_0, abs_neg, abs_of_pos (lt_of_lt_of_le hℓ_buf_pos hx_lo)]
      have hym : max (|(ι₀ x) 1 - p.1|) (|(ι₀ x) 2 - p.2|) = r₀ := by
        rw [hι₀_1, hι₀_2]; exact hxm
      obtain ⟨hyK, hΦy⟩ := hIn_col (ι₀ x) (hy_abs.symm ▸ hx_lo) (hy_abs.symm ▸ hx_hi) hym
      dsimp only [Function.comp_apply]
      refine ⟨⟨hyK, ?_⟩, ?_⟩
      · rw [hΦy, hι₀_0]; linarith
      · rw [hΦy, hι₀_inv]; exact hx_lo

  have hBdry_p2 : {z : R3 | z ∈ annBdryCarrier K_le ∧ ℓ_buf ≤ (ι₀ ∘ Φ_step) z 0} =
      (h_tilde ∘ ι₀) '' {x : R3 | x 0 = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
    rw [hBdry_Kle, hBdry_K₂, hK_bdry]
    ext z; constructor
    · rintro ⟨h_or, hz_lo⟩
      have hz_lo' : ℓ_buf ≤ -Φ_step z 0 := hz_lo
      rcases h_or with ⟨⟨y, ⟨hy0_abs, hym⟩, rfl⟩, _⟩ | ⟨y, ⟨hy0_eq, hym⟩, rfl⟩
      · have hΦy : Φ_step (h_tilde y) = y :=
          (hCol_fwd y (by rw [hy0_abs]; dsimp [c_a, c₁, δ_x]; linarith) (le_of_eq hy0_abs) hym).2
        have hy_neg : y 0 < 0 := by rw [hΦy] at hz_lo'; linarith
        rw [abs_of_neg hy_neg] at hy0_abs
        refine ⟨ι₀ y, ⟨by rw [hι₀_0]; exact hy0_abs, by rw [hι₀_1, hι₀_2]; exact hym⟩, ?_⟩
        dsimp only [Function.comp_apply]; rw [hι₀_inv]
      · exfalso
        have hy0_abs : |y 0| = ℓ_trim := by rw [hy0_eq, abs_of_pos hℓ_trim_pos]
        have hΦy : Φ_step (h_tilde y) = y :=
          (hIn_col y (by rw [hy0_abs]; linarith) (by rw [hy0_abs]; linarith) hym).2
        rw [hΦy, hy0_eq] at hz_lo'
        linarith
    · rintro ⟨x, ⟨hx0_eq, hxm⟩, rfl⟩
      have hy0_abs : |(ι₀ x) 0| = c₁ := by rw [hι₀_0, hx0_eq, abs_neg, abs_of_pos hc₁_pos]
      have hym : max (|(ι₀ x) 1 - p.1|) (|(ι₀ x) 2 - p.2|) = r₀ := by
        rw [hι₀_1, hι₀_2]; exact hxm
      have hΦy : Φ_step (h_tilde (ι₀ x)) = ι₀ x :=
        (hCol_fwd (ι₀ x) (by rw [hy0_abs]; dsimp [c_a, c₁, δ_x]; linarith) (le_of_eq hy0_abs) hym).2
      dsimp only [Function.comp_apply]
      refine ⟨Or.inl ⟨⟨ι₀ x, ⟨hy0_abs, hym⟩, rfl⟩, ?_⟩, ?_⟩
      · rw [hΦy, hι₀_0, hx0_eq]; linarith
      · rw [hΦy, hι₀_inv, hx0_eq]; linarith

  have hAff_p2 : ∀ t ∈ K_le, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn (ι₀ ∘ Φ_step) A (annTriSet t) := by
    intro t ht
    obtain ⟨A_t, hA_t⟩ := (hPA_K₂ t (hSub_Kle t ht)).1
    exact ⟨ι₀.comp A_t, fun y hy => by dsimp [Function.comp_apply]; rw [hA_t hy]⟩

  have hCut_buf_p2 : ∀ t ∈ K_le,
      (∀ y ∈ annTriSet t, (ι₀ ∘ Φ_step) y 0 ≤ ℓ_buf) ∨
      (∀ y ∈ annTriSet t, ℓ_buf ≤ (ι₀ ∘ Φ_step) y 0) := by
    intro t ht
    rcases (hPA_K₂ t (hSub_Kle t ht)).2 q_buf_m (by simp [modelPlanes]) with hle | hge
    · right; intro y hy; have h := hle y hy; dsimp only [q_buf_m] at h
      rw [hInner_mkR3] at h; change ℓ_buf ≤ -Φ_step y 0; linarith
    · left; intro y hy; have h := hge y hy; dsimp only [q_buf_m] at h
      rw [hInner_mkR3] at h; change -Φ_step y 0 ≤ ℓ_buf; linarith

  have hCut_trim_p2 : ∀ t ∈ K_le,
      (∀ y ∈ annTriSet t, (ι₀ ∘ Φ_step) y 0 ≤ ℓ_trim) ∨
      (∀ y ∈ annTriSet t, ℓ_trim ≤ (ι₀ ∘ Φ_step) y 0) := by
    intro t ht
    rcases (hPA_K₂ t (hSub_Kle t ht)).2 q_trim_m (by simp [modelPlanes]) with hle | hge
    · right; intro y hy; have h := hle y hy; dsimp only [q_trim_m] at h
      rw [hInner_mkR3] at h; change ℓ_trim ≤ -Φ_step y 0; linarith
    · left; intro y hy; have h := hge y hy; dsimp only [q_trim_m] at h
      rw [hInner_mkR3] at h; change -Φ_step y 0 ≤ ℓ_trim; linarith

  have hMiter_p2 : ∀ t ∈ K_le,
      ((∀ y ∈ annTriSet t, (ι₀ ∘ Φ_step) y 1 - p.1 ≤ (ι₀ ∘ Φ_step) y 2 - p.2) ∨
        (∀ y ∈ annTriSet t, (ι₀ ∘ Φ_step) y 2 - p.2 ≤ (ι₀ ∘ Φ_step) y 1 - p.1)) ∧
      ((∀ y ∈ annTriSet t, (ι₀ ∘ Φ_step) y 1 - p.1 ≤ -((ι₀ ∘ Φ_step) y 2 - p.2)) ∨
        (∀ y ∈ annTriSet t, -((ι₀ ∘ Φ_step) y 2 - p.2) ≤ (ι₀ ∘ Φ_step) y 1 - p.1)) :=
    fun t ht => hMiter_K₂ t (hSub_Kle t ht)

  obtain ⟨K_trim, K_bot, hOri_Ktrim, hOri_Kbot, _, hSub_Kbot,
      hCar_Ktrim_raw, hCar_Kbot, hBdry_Ktrim, hBdry_Kbot, hChi_p2⟩ :=
    one_sided_collar_plane_slice_split ℓ_buf ℓ_trim c₁ p r₀ (h_tilde ∘ ι₀) (ι₀ ∘ Φ_step) K_le
      h_lt_buf_trim h_lt_trim_c1 hr₀_pos hOri_Kle (hCont_ht.comp hCont_ι₀)
      hCol_p2 hLeft_p2 hBdry_p2 hAff_p2 hCut_buf_p2 hCut_trim_p2 hMiter_p2

  obtain ⟨hInj_fr, hImg_cyl, hImg_bdry, hAff_fr⟩ :=
    collar_cylinder_to_planar_frame_bijection ℓ_trim c₁ p r₀ h_lt_trim_c1 hr₀_pos

  have hCapZero : ∀ (h_emb Ψ : R3 → R3) (K_cap : List AnnTri3),
      IsOrientedTriSurf2 K_cap →
      (∀ x : R3, ℓ_trim ≤ x 0 → x 0 ≤ c₁ → max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ →
        Ψ (h_emb x) = x) →
      annSurfCarrier K_cap =
        h_emb '' {x : R3 | ℓ_trim ≤ x 0 ∧ x 0 ≤ c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} →
      annBdryCarrier K_cap =
        h_emb '' {x : R3 | (x 0 = ℓ_trim ∨ x 0 = c₁) ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} →
      (∀ t ∈ K_cap, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ A (annTriSet t)) →
      (∀ t ∈ K_cap, ∀ q ∈ sqFlareCreasePlanes ℓ_trim c₁ p r₀,
        (∀ y ∈ annTriSet t, inner ℝ q.1 (Ψ y) ≤ q.2) ∨
        (∀ y ∈ annTriSet t, q.2 ≤ inner ℝ q.1 (Ψ y))) →
      annNegTwoChi K_cap = 0 := by
    intro h_emb Ψ K_cap hOri_cap hLeft_cyl hCar_cap hBdry_cap hAff_cap hCrease_cap
    let C_cyl : Set R3 :=
      {x : R3 | ℓ_trim ≤ x 0 ∧ x 0 ≤ c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀}
    let C_bdry : Set R3 :=
      {x : R3 | (x 0 = ℓ_trim ∨ x 0 = c₁) ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀}
    let Ψ_fr : R3 → R3 := sqCylToPlanarFrame ℓ_trim c₁ p r₀
    let f_cap : R3 → R3 := Ψ_fr ∘ Ψ
    have hMaps_Ψ : Set.MapsTo Ψ (annSurfCarrier K_cap) C_cyl := by
      intro z hz; rw [hCar_cap] at hz
      rcases hz with ⟨x, hx, rfl⟩
      rwa [hLeft_cyl x hx.1 hx.2.1 hx.2.2]
    have hInj_Ψ : Set.InjOn Ψ (annSurfCarrier K_cap) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      rw [hCar_cap] at hz₁ hz₂
      rcases hz₁ with ⟨x₁, hx₁, rfl⟩
      rcases hz₂ with ⟨x₂, hx₂, rfl⟩
      have h1 := hLeft_cyl x₁ hx₁.1 hx₁.2.1 hx₁.2.2
      have h2 := hLeft_cyl x₂ hx₂.1 hx₂.2.1 hx₂.2.2
      rw [h1, h2] at hEq; rw [hEq]
    have hInj_f : Set.InjOn f_cap (annSurfCarrier K_cap) := hInj_fr.comp hInj_Ψ hMaps_Ψ
    have hAff_f : ∀ t ∈ K_cap, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn f_cap B (annTriSet t) := by
      intro t ht
      obtain ⟨A_t, hA_t⟩ := hAff_cap t ht
      have hT_lo : ∀ x ∈ Ψ '' annTriSet t, ℓ_trim ≤ x 0 := by
        rintro _ ⟨y, hy, rfl⟩; exact (hMaps_Ψ ⟨t, ht, hy⟩).1
      have hT_cr : ∀ q ∈ sqFlareCreasePlanes ℓ_trim c₁ p r₀,
          (∀ x ∈ Ψ '' annTriSet t, inner ℝ q.1 x ≤ q.2) ∨
          (∀ x ∈ Ψ '' annTriSet t, q.2 ≤ inner ℝ q.1 x) := by
        intro q hq
        rcases hCrease_cap t ht q hq with hle | hge
        · left; rintro _ ⟨y, hy, rfl⟩; exact hle y hy
        · right; rintro _ ⟨y, hy, rfl⟩; exact hge y hy
      obtain ⟨B_t, hB_t⟩ := hAff_fr (Ψ '' annTriSet t) hT_lo hT_cr
      refine ⟨B_t.comp A_t, fun y hy => ?_⟩
      dsimp only [f_cap, Ψ_fr, Function.comp_apply, AffineMap.comp_apply]
      rw [hB_t (Set.mem_image_of_mem Ψ hy), hA_t hy]
    have hΨ_img_cyl : Ψ '' annSurfCarrier K_cap = C_cyl := by
      apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩; exact hMaps_Ψ hz
      · intro x hx
        refine ⟨h_emb x, ?_, hLeft_cyl x hx.1 hx.2.1 hx.2.2⟩
        rw [hCar_cap]; exact ⟨x, hx, rfl⟩
    have hΨ_img_bdry : Ψ '' annBdryCarrier K_cap = C_bdry := by
      rw [hBdry_cap]
      apply Set.Subset.antisymm
      · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hx_cyl : x ∈ C_cyl := by
          rcases hx.1 with h0 | h0
          · exact ⟨le_of_eq h0.symm, by linarith, hx.2⟩
          · exact ⟨by linarith, le_of_eq h0, hx.2⟩
        rw [hLeft_cyl x hx_cyl.1 hx_cyl.2.1 hx_cyl.2.2]; exact hx
      · intro x hx
        have hx_cyl : x ∈ C_cyl := by
          rcases hx.1 with h0 | h0
          · exact ⟨le_of_eq h0.symm, by linarith, hx.2⟩
          · exact ⟨by linarith, le_of_eq h0, hx.2⟩
        exact ⟨h_emb x, ⟨x, hx, rfl⟩, hLeft_cyl x hx_cyl.1 hx_cyl.2.1 hx_cyl.2.2⟩
    obtain ⟨hOri_map, hCar_map, hBdry_map, hChi_map⟩ :=
      tri_surf_inj_piecewise_affine_pushforward K_cap (annSurfCarrier K_cap) f_cap
        hOri_cap Set.Subset.rfl hInj_f hAff_f
    have hCar_eq : annSurfCarrier (K_cap.map (fun t => (f_cap t.1, f_cap t.2.1, f_cap t.2.2))) =
        planarFrame 0 1 2 := by
      rw [hCar_map, Set.image_comp, hΨ_img_cyl, hImg_cyl]
    have hBdry_eq : annBdryCarrier (K_cap.map (fun t => (f_cap t.1, f_cap t.2.1, f_cap t.2.2))) =
        planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 := by
      rw [hBdry_map, Set.image_comp, hΨ_img_bdry, hImg_bdry]
    have hChi0 : annNegTwoChi (K_cap.map (fun t => (f_cap t.1, f_cap t.2.1, f_cap t.2.2))) = 0 :=
      hFrameZero 0 1 2 _ zero_lt_one one_lt_two hOri_map hCar_eq hBdry_eq
    linarith [hChi_map, hChi0]

  have hChi_top : annNegTwoChi K_top = 0 := by
    refine hCapZero h_tilde Φ_step K_top hOri_Ktop
      (fun x hx_lo hx_hi hxm => hLeft_p1 x (le_trans (le_of_lt h_lt_buf_trim) hx_lo) hx_hi hxm)
      hCar_Ktop hBdry_Ktop (fun t ht => (hPA_K₂ t (hSub_Ktop t ht)).1) ?_
    intro t ht q hq
    have hq_mem : q ∈ modelPlanes :=
      List.mem_append_left _ (List.mem_append_right _ hq)
    exact (hPA_K₂ t (hSub_Ktop t ht)).2 q hq_mem

  have hChi_bot : annNegTwoChi K_bot = 0 := by
    refine hCapZero (h_tilde ∘ ι₀) (ι₀ ∘ Φ_step) K_bot hOri_Kbot
      (fun x hx_lo hx_hi hxm => hLeft_p2 x (le_trans (le_of_lt h_lt_buf_trim) hx_lo) hx_hi hxm)
      hCar_Kbot hBdry_Kbot (fun t ht => hAff_p2 t (hSub_Kbot t ht)) ?_
    intro t ht q hq
    have hq_mem : (ι₀ q.1, q.2) ∈ modelPlanes :=
      List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    rcases (hPA_K₂ t (hSub_Kle t (hSub_Kbot t ht))).2 (ι₀ q.1, q.2) hq_mem with hle | hge
    · left; intro y hy; have h := hle y hy; dsimp only [Function.comp_apply]
      rwa [← hInner_ι₀]
    · right; intro y hy; have h := hge y hy; dsimp only [Function.comp_apply]
      rwa [← hInner_ι₀]

  have hChi_Ktrim : 4 ≤ annNegTwoChi K_trim := by
    linarith [hK_chi, hChi_K₂, hChi_p1, hChi_p2, hChi_top, hChi_bot]

  have hCar_Ktrim : annSurfCarrier K_trim =
      {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ_trim} := by
    rw [hCar_Ktrim_raw, hCar_Kle, hCar_K₂]
    ext z; constructor
    · rintro ⟨⟨hzK, h_hi⟩, h_lo⟩
      have h_lo' : -Φ_step z 0 ≤ ℓ_trim := h_lo
      exact ⟨hzK, abs_le.mpr ⟨by linarith, h_hi⟩⟩
    · rintro ⟨hzK, habs⟩
      rcases abs_le.mp habs with ⟨h_lo, h_hi⟩
      exact ⟨⟨hzK, h_hi⟩, show -Φ_step z 0 ≤ ℓ_trim by linarith⟩

  have hBdryNe_Ktrim : annBdryEdges K_trim ≠ [] := by
    let x_wit : R3 := BraidClosure.mkR3 ℓ_trim (p.1 + r₀) p.2
    have hmem_bdry : (h_tilde ∘ ι₀) x_wit ∈ annBdryCarrier K_trim := by
      rw [hBdry_Ktrim]
      refine Or.inr ⟨x_wit, ⟨rfl, ?_⟩, rfl⟩
      change max (|p.1 + r₀ - p.1|) (|p.2 - p.2|) = r₀
      rw [add_sub_cancel_left, sub_self, abs_of_pos hr₀_pos, abs_zero,
        max_eq_left (le_of_lt hr₀_pos)]
    rcases hmem_bdry with ⟨e, he, _⟩
    intro hEmpty
    rw [hEmpty] at he
    exact List.not_mem_nil he

  have hNe_Ktrim : K_trim ≠ [] := by
    intro hEmpty
    apply hBdryNe_Ktrim
    simp [hEmpty, annBdryEdges, annDirEdges]

  have hComp_surf : ∀ S : List AnnTri3, IsCompact (annSurfCarrier S) := by
    intro S
    induction S with
    | nil =>
      have hEmpty : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
      rw [hEmpty]; exact isCompact_empty
    | cons t ts ih =>
      have hUnion : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext y; simp [annSurfCarrier]
      rw [hUnion]
      have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite := by simp
      exact (hFin.isCompact_convexHull (𝕜 := ℝ)).union ih
  have hClosed_K : IsClosed (annSurfCarrier K) := (hComp_surf K).isClosed

  let clamp_trim : ℝ → ℝ := fun s => max (-ℓ_trim) (min ℓ_trim s)
  let g_out : R3 → R3 := fun z =>
    h_tilde (BraidClosure.mkR3 (clamp_trim (Φ_step z 0)) (Φ_step z 1) (Φ_step z 2))
  let ρ_trim : R3 → R3 := fun z =>
    if |Φ_step z 0| ≤ ℓ_trim then z else g_out z

  have hCont_gout : Continuous g_out := by
    refine hCont_ht.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))
    fin_cases i <;> dsimp [BraidClosure.mkR3, clamp_trim]
    · exact continuous_const.max (continuous_const.min hCont_Φ0)
    · exact hCont_Φ1
    · exact hCont_Φ2

  let X_mid : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ_trim}
  let X_out : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ ℓ_trim ≤ |Φ_step z 0|}
  have hClosed_mid : IsClosed X_mid :=
    hClosed_K.inter (isClosed_le hCont_Φ0.abs continuous_const)
  have hClosed_out : IsClosed X_out :=
    hClosed_K.inter (isClosed_le continuous_const hCont_Φ0.abs)
  have hUnion_K : annSurfCarrier K = X_mid ∪ X_out := by
    ext z; constructor
    · intro hz
      rcases le_total (|Φ_step z 0|) ℓ_trim with hle | hge
      · exact Or.inl ⟨hz, hle⟩
      · exact Or.inr ⟨hz, hge⟩
    · rintro (h | h) <;> exact h.1

  have hEqOn_mid : Set.EqOn ρ_trim id X_mid := by
    rintro z ⟨_, hle⟩; dsimp only [ρ_trim]; simp only [hle, ↓reduceIte, id_eq]

  have hEqOn_out : Set.EqOn ρ_trim g_out X_out := by
    rintro z ⟨hzK, hge⟩
    by_cases hle : |Φ_step z 0| ≤ ℓ_trim
    · dsimp only [ρ_trim]; simp only [hle, ↓reduceIte]
      obtain ⟨x, _, _, _, rfl, hΦx⟩ := hDeep_col z hzK (le_trans (le_of_lt h_lt_buf_trim) hge)
      have hx_abs : |x 0| = ℓ_trim := le_antisymm (hΦx ▸ hle) (hΦx ▸ hge)
      rcases abs_le.mp (le_of_eq hx_abs) with ⟨hx_lo, hx_hi⟩
      have hcl : clamp_trim (x 0) = x 0 := by
        dsimp only [clamp_trim]; rw [min_eq_right hx_hi, max_eq_right hx_lo]
      have hmk : BraidClosure.mkR3 (clamp_trim (Φ_step (h_tilde x) 0))
          (Φ_step (h_tilde x) 1) (Φ_step (h_tilde x) 2) = x := by
        rw [hΦx, hcl]; ext i; fin_cases i <;> rfl
      dsimp only [g_out]; rw [hmk]
    · dsimp only [ρ_trim]; simp only [hle, ↓reduceIte]

  have hCont_ρ : ContinuousOn ρ_trim (annSurfCarrier K) := by
    rw [hUnion_K]
    exact (continuousOn_id.congr hEqOn_mid).union_of_isClosed
      (hCont_gout.continuousOn.congr hEqOn_out) hClosed_mid hClosed_out

  have hMaps_ρ : Set.MapsTo ρ_trim (annSurfCarrier K) X_mid := by
    intro z hz; rw [hUnion_K] at hz
    rcases hz with hmid | hout
    · rw [hEqOn_mid hmid]; exact hmid
    · rw [hEqOn_out hout]
      obtain ⟨x, _, _, hxm, rfl, hΦx⟩ :=
        hDeep_col z hout.1 (le_trans (le_of_lt h_lt_buf_trim) hout.2)
      have hx0_ge : ℓ_trim ≤ |x 0| := hΦx ▸ hout.2
      have hcl_abs : |clamp_trim (x 0)| = ℓ_trim := by
        dsimp only [clamp_trim]
        rcases le_abs.mp hx0_ge with hpos | hneg
        · rw [min_eq_left hpos, max_eq_right (by linarith), abs_of_pos hℓ_trim_pos]
        · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_neg, abs_of_pos hℓ_trim_pos]
      let x' : R3 := BraidClosure.mkR3 (clamp_trim (x 0)) (x 1) (x 2)
      have hg_eq : g_out (h_tilde x) = h_tilde x' := by dsimp [g_out, x']; rw [hΦx]
      rw [hg_eq]
      have hx'0 : x' 0 = clamp_trim (x 0) := rfl
      have hx'1 : x' 1 = x 1 := rfl
      have hx'2 : x' 2 = x 2 := rfl
      obtain ⟨hx'K, hΦx'⟩ := hIn_col x'
        (by rw [hx'0, hcl_abs]; exact le_of_lt h_lt_buf_trim)
        (by rw [hx'0, hcl_abs]; exact le_of_lt h_lt_trim_c1)
        (by rw [hx'1, hx'2]; exact hxm)
      exact ⟨hx'K, by rw [hΦx', hx'0, hcl_abs]⟩

  have hImg_ρ : ρ_trim '' annSurfCarrier K = annSurfCarrier K_trim := by
    rw [hCar_Ktrim]
    apply Set.Subset.antisymm
    · rintro y ⟨z, hz, rfl⟩; exact hMaps_ρ hz
    · intro z hz; exact ⟨z, hz.1, hEqOn_mid hz⟩

  have hConn_trim : IsPreconnected (annSurfCarrier K_trim) := by
    rw [← hImg_ρ]; exact hK_conn.image ρ_trim hCont_ρ

  obtain ⟨Θ_fwd, Θ_back, hΘ_fwd_cont, hΘ_fwd_maps, hΘ_back_cont, hΘ_back_maps, hΘ_left⟩ :=
    square_tube_box_torus_shell_retract c_cut p r₀ r_band hc_cut_pos hr_band_pos hr₀_ge_band

  let D_box : Set R3 :=
    {x : R3 | |x 0| ≤ c_cut ∧ |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤ r_band}
  have hSub_trim_K : annSurfCarrier K_trim ⊆ annSurfCarrier K := by
    rw [hCar_Ktrim]; exact fun _ hz => hz.1
  have hSub_trim_univ : annSurfCarrier K_trim ⊆ h_tilde '' Set.univ :=
    hSub_trim_K.trans (hK_in_Y.trans hSub_Y)
  have hMaps_inv_Dbox : Set.MapsTo h_tilde_inv (annSurfCarrier K_trim) D_box := by
    intro z hz
    have hz' : z ∈ X_mid := by dsimp only [X_mid]; rwa [← hCar_Ktrim]
    have herr : |Φ_step z 0 - h_tilde_inv z 0| < δ_col / 16 :=
      lt_of_lt_of_le (hΦ_err z (hK_in_Y hz'.1) 0) (min_le_left _ _)
    have hrad := hK_rad z hz'.1
    have htri : |h_tilde_inv z 0| ≤ |Φ_step z 0| + |Φ_step z 0 - h_tilde_inv z 0| := by
      calc |h_tilde_inv z 0| = |Φ_step z 0 - (Φ_step z 0 - h_tilde_inv z 0)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have hz0_le : |Φ_step z 0| ≤ c_a - (14 / 16 : ℝ) * δ_col := hz'.2
    exact ⟨by dsimp [D_box, c_cut]; linarith, le_trans hrad hr_band_ge⟩

  have hCont_comp : ContinuousOn (Θ_fwd ∘ h_tilde_inv) (annSurfCarrier K_trim) :=
    hΘ_fwd_cont.comp (hCont_inv.mono hSub_trim_univ) hMaps_inv_Dbox
  have hMaps_comp : Set.MapsTo (Θ_fwd ∘ h_tilde_inv) (annSurfCarrier K_trim)
      (plTorusShell (1 / 4) (1 / 2)) :=
    hΘ_fwd_maps.comp hMaps_inv_Dbox

  obtain ⟨γ₀, hCont_γ₀, hLoop_γ₀, hMaps_γ₀, hEss_trim, hNull_tor⟩ :=
    hKernelLoop K_trim (Θ_fwd ∘ h_tilde_inv)
      hNe_Ktrim hOri_Ktrim hBdryNe_Ktrim hConn_trim hChi_Ktrim hCont_comp hMaps_comp

  refine ⟨γ₀, hCont_γ₀, hLoop_γ₀, hCar_Ktrim ▸ hMaps_γ₀, ?_, ?_⟩
  · intro hNull_Fopen
    rcases hNull_Fopen with ⟨H, hContH, hMapsH, hEndH, hPerH⟩
    apply hEss_trim
    refine ⟨ρ_trim ∘ H,
      hCont_ρ.comp hContH (fun q hq => (hMapsH q.1 hq.1 q.2 hq.2).1),
      fun s hs t ht => hCar_Ktrim.symm ▸ hMaps_ρ (hMapsH s hs t ht).1, ?_,
      fun s hs => by simp only [Function.comp_apply, hPerH s hs]⟩
    intro t ht
    have hγt : γ₀ t ∈ X_mid := by dsimp only [X_mid]; rw [← hCar_Ktrim]; exact hMaps_γ₀ ht
    have hγ0 : γ₀ 0 ∈ X_mid := by
      dsimp only [X_mid]; rw [← hCar_Ktrim]; exact hMaps_γ₀ ⟨le_rfl, zero_le_one⟩
    simp only [Function.comp_apply, (hEndH t ht).1, (hEndH t ht).2]
    exact ⟨hEqOn_mid hγt, hEqOn_mid hγ0⟩
  · rcases hNull_tor with ⟨H_tor, hContH, hMapsH, hEndH, hPerH⟩
    let H_tube : ℝ × ℝ → R3 := h_tilde ∘ Θ_back ∘ H_tor
    refine ⟨H_tube,
      hCont_ht.comp_continuousOn
        (hΘ_back_cont.comp hContH (fun q hq => hMapsH q.1 hq.1 q.2 hq.2)),
      ?_, ?_, fun s hs => by simp only [H_tube, Function.comp_apply, hPerH s hs]⟩
    · intro s hs t ht
      have hbox : Θ_back (H_tor (s, t)) ∈ D_box := hΘ_back_maps (hMapsH s hs t ht)
      exact ⟨Θ_back (H_tor (s, t)),
        ⟨lt_of_le_of_lt hbox.1 h_lt_cut_ℓ1, lt_of_le_of_lt hbox.2 hr_band_lt⟩, rfl⟩
    · intro t ht
      have hRight_γ : ∀ r ∈ Set.Icc (0 : ℝ) 1, h_tilde (h_tilde_inv (γ₀ r)) = γ₀ r := by
        intro r hr
        rcases hSub_trim_univ (hMaps_γ₀ hr) with ⟨u, _, hEq⟩
        rw [← hEq, hLeft_ht]
      have hInD_t : h_tilde_inv (γ₀ t) ∈ D_box := hMaps_inv_Dbox (hMaps_γ₀ ht)
      have hInD_0 : h_tilde_inv (γ₀ 0) ∈ D_box := hMaps_inv_Dbox (hMaps_γ₀ ⟨le_rfl, zero_le_one⟩)
      dsimp only [H_tube, Function.comp_apply]
      rw [(hEndH t ht).1, (hEndH t ht).2]
      dsimp only [Function.comp_apply]
      rw [hΘ_left _ hInD_t, hΘ_left _ hInD_0, hRight_γ t ht, hRight_γ 0 ⟨le_rfl, zero_le_one⟩]
      exact ⟨rfl, rfl⟩

