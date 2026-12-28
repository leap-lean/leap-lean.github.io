import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part041
import Submission.ConwayDiagram.ZeroHandle.Part042

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pbtc_std_tet_inv_cone_pa : ∀ (S : PBTCCombSurf2) (f₀ : Fin S.n × Fin S.n × Fin S.n)
      (sqTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ : ℝ × ℝ → (Fin S.n → ℝ))
      (ts : Fin 4 → List ℝ)
      (β_inv : (Fin S.n → ℝ) → R3),
      f₀ ∈ S.tris →
      (S.tris.map pbtcTriFinset).Nodup →
      (∀ f ∈ S.tris, (pbtcTriFinset f).card = 3) →
      let tris_rem := (S.tris.erase f₀).map pbtcTriFinset
      (∀ f ∈ S.tris, f ≠ f₀ → pbtcTriFinset f ∈ tris_rem ∧ ¬ (pbtcTriFinset f₀ ⊆ pbtcTriFinset f)) →
      S.carrier = surf2Carrier S.n tris_rem ∪ zhSimplexCarrier S.n (pbtcTriFinset f₀) →
      surf2Carrier S.n tris_rem ∩ zhSimplexCarrier S.n (pbtcTriFinset f₀) =
        surf2BdryCarrier S.n tris_rem →
      surf2BdryCarrier S.n tris_rem =
        zhSimplexCarrier S.n {f₀.1, f₀.2.1} ∪
        zhSimplexCarrier S.n {f₀.2.1, f₀.2.2} ∪
        zhSimplexCarrier S.n {f₀.2.2, f₀.1} →
      IsSquareTri2 sqTris →
      ContinuousOn Φ (closedSquare2 1) →
      Set.InjOn Φ (closedSquare2 1) →
      Φ '' (closedSquare2 1) = surf2Carrier S.n tris_rem →
      (∀ T ∈ sqTris,
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin S.n → ℝ), Set.EqOn Φ A (triHull2D T)) ∧
        (∃ g ∈ tris_rem, Φ '' (triHull2D T) ⊆ simplexCarrier S.n g)) →
      (∀ p ∈ closedSquare2 1, Φ p ∈ surf2BdryCarrier S.n tris_rem ↔ max (|p.1|) (|p.2|) = 1) →
      IsPBTCValidPerimCuts S.n f₀ Φ ts →
      ContinuousOn β_inv S.carrier →
      Set.MapsTo β_inv S.carrier (closedCube3 1 \ openCube3 1) →
      (∀ x ∈ closedCube3 1 \ openCube3 1, β_inv (pbtcCupMap Φ f₀ ts x) = x) →
      (∀ w ∈ S.carrier, pbtcCupMap Φ f₀ ts (β_inv w) = w) →
      ∀ f ∈ S.tris, IsPiecewiseAffineMapOn stdTetSet3 (fun u =>
        if u 0 + u 1 + u 2 = 0 then (0 : R3)
        else (u 0 + u 1 + u 2) • β_inv (
          ((u 0 + u 1 + u 2)⁻¹ * u 0) • Pi.single f.1 1 +
          ((u 0 + u 1 + u 2)⁻¹ * u 1) • Pi.single f.2.1 1 +
          ((u 0 + u 1 + u 2)⁻¹ * u 2) • Pi.single f.2.2 1)) :=
by
  have hEngine : ∀ (N : ℕ) (f : Fin N × Fin N × Fin N)
      (β : R3 → (Fin N → ℝ)) (β_inv : (Fin N → ℝ) → R3)
      (P_list : List (R3 × R3 × R3))
      (_hCard : (pbtcTriFinset f).card = 3)
      (_hCont_βinv : ContinuousOn β_inv (zhSimplexCarrier N (pbtcTriFinset f)))
      (_hMaps_βinv : Set.MapsTo β_inv (zhSimplexCarrier N (pbtcTriFinset f)) (closedCube3 1 \ openCube3 1))
      (_hLeft_β : ∀ x ∈ closedCube3 1 \ openCube3 1, β_inv (β x) = x)
      (_hValid :
        let Q := fun w : Fin N → ℝ => BraidClosure.mkR3 (w f.1) (w f.2.1) (w f.2.2)
        (∀ P ∈ P_list,
          β P.1 ∈ zhSimplexCarrier N (pbtcTriFinset f) ∧
          β P.2.1 ∈ zhSimplexCarrier N (pbtcTriFinset f) ∧
          β P.2.2 ∈ zhSimplexCarrier N (pbtcTriFinset f) ∧
          det3Vec (Q (β P.1)) (Q (β P.2.1)) (Q (β P.2.2)) ≠ 0 ∧
          ∀ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 →
            μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2 ∈ closedCube3 1 \ openCube3 1 ∧
            β (μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2) = μ₀ • β P.1 + μ₁ • β P.2.1 + μ₂ • β P.2.2) ∧
        (∀ i j : Fin P_list.length, i ≠ j →
          let P_i := P_list[i.val]'i.isLt
          let P_j := P_list[j.val]'j.isLt
          ∀ μ₀ μ₁ μ₂ ν₀ ν₁ ν₂ : ℝ,
            0 < μ₀ → 0 < μ₁ → 0 < μ₂ → μ₀ + μ₁ + μ₂ = 1 →
            0 < ν₀ → 0 < ν₁ → 0 < ν₂ → ν₀ + ν₁ + ν₂ = 1 →
            μ₀ • P_i.1 + μ₁ • P_i.2.1 + μ₂ • P_i.2.2 ≠
              ν₀ • P_j.1 + ν₁ • P_j.2.1 + ν₂ • P_j.2.2) ∧
        (∀ w ∈ zhSimplexCarrier N (pbtcTriFinset f),
          ∃ P ∈ P_list, ∃ μ₀ μ₁ μ₂ : ℝ,
            0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
            w = μ₀ • β P.1 + μ₁ • β P.2.1 + μ₂ • β P.2.2)),
      IsPiecewiseAffineMapOn stdTetSet3 (fun u =>
        if u 0 + u 1 + u 2 = 0 then (0 : R3)
        else (u 0 + u 1 + u 2) • β_inv (
          ((u 0 + u 1 + u 2)⁻¹ * u 0) • Pi.single f.1 1 +
          ((u 0 + u 1 + u 2)⁻¹ * u 1) • Pi.single f.2.1 1 +
          ((u 0 + u 1 + u 2)⁻¹ * u 2) • Pi.single f.2.2 1)) := by
    intro N f β β_inv P_list hCard hCont_βinv hMaps_βinv hLeft_β hValid
    classical
    let Q : (Fin N → ℝ) → R3 := fun w => BraidClosure.mkR3 (w f.1) (w f.2.1) (w f.2.2)
    rcases hValid with ⟨hC1, hC2, hC3⟩
    have hab : f.1 ≠ f.2.1 := by
      intro h
      have hsub : pbtcTriFinset f = {f.2.1, f.2.2} := by ext x; simp [pbtcTriFinset, h]
      have hle : (pbtcTriFinset f).card ≤ 2 := hsub ▸ Finset.card_le_two
      omega
    have hac : f.1 ≠ f.2.2 := by
      intro h
      have hsub : pbtcTriFinset f = {f.2.1, f.2.2} := by ext x; simp [pbtcTriFinset, h]
      have hle : (pbtcTriFinset f).card ≤ 2 := hsub ▸ Finset.card_le_two
      omega
    have hbc : f.2.1 ≠ f.2.2 := by
      intro h
      have hsub : pbtcTriFinset f = {f.1, f.2.2} := by ext x; simp [pbtcTriFinset, h]
      have hle : (pbtcTriFinset f).card ≤ 2 := hsub ▸ Finset.card_le_two
      omega
    have hSingleNe : ∀ {c i : Fin N}, i ≠ c → (Pi.single c (1 : ℝ) : Fin N → ℝ) i = 0 :=
      fun h => Pi.single_eq_of_ne (M := fun _ => ℝ) h (1 : ℝ)
    have hSumSingle : ∀ (c : Fin N), ∑ i : Fin N, (Pi.single c (1 : ℝ) : Fin N → ℝ) i = 1 := by
      intro c
      rw [Finset.sum_eq_single c]
      · exact Pi.single_eq_same (M := fun _ => ℝ) c (1 : ℝ)
      · intro b _ hbc'; exact hSingleNe hbc'
      · intro hc; exact False.elim (hc (Finset.mem_univ c))
    let E_f : ℝ → ℝ → ℝ → (Fin N → ℝ) := fun v₀ v₁ v₂ =>
      v₀ • Pi.single f.1 1 + v₁ • Pi.single f.2.1 1 + v₂ • Pi.single f.2.2 1
    have hEf_eval : ∀ v₀ v₁ v₂ : ℝ,
        E_f v₀ v₁ v₂ f.1 = v₀ ∧ E_f v₀ v₁ v₂ f.2.1 = v₁ ∧ E_f v₀ v₁ v₂ f.2.2 = v₂ := by
      intro v₀ v₁ v₂
      dsimp only [E_f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same,
        hSingleNe hab, hSingleNe hac, hSingleNe hab.symm, hSingleNe hbc,
        hSingleNe hac.symm, hSingleNe hbc.symm]
      exact ⟨by ring, by ring, by ring⟩
    have hMk : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x ∧
        (BraidClosure.mkR3 x y z) 1 = y ∧ (BraidClosure.mkR3 x y z) 2 = z := by
      intro x y z; simp [BraidClosure.mkR3]
    have hQ_Ef : ∀ v₀ v₁ v₂ : ℝ, Q (E_f v₀ v₁ v₂) = BraidClosure.mkR3 v₀ v₁ v₂ := by
      intro v₀ v₁ v₂
      dsimp only [Q]
      rw [(hEf_eval v₀ v₁ v₂).1, (hEf_eval v₀ v₁ v₂).2.1, (hEf_eval v₀ v₁ v₂).2.2]
    have hEf_mem : ∀ {v₀ v₁ v₂ : ℝ}, 0 ≤ v₀ → 0 ≤ v₁ → 0 ≤ v₂ → v₀ + v₁ + v₂ = 1 →
        E_f v₀ v₁ v₂ ∈ zhSimplexCarrier N (pbtcTriFinset f) := by
      intro v₀ v₁ v₂ hv0 hv1 hv2 hsum
      have hSingleNonneg : ∀ (c i : Fin N), (0 : ℝ) ≤ (Pi.single c (1 : ℝ) : Fin N → ℝ) i := by
        intro c i
        by_cases h : i = c
        · rw [h, Pi.single_eq_same]; norm_num
        · rw [hSingleNe h]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [E_f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [mul_nonneg hv0 (hSingleNonneg f.1 i),
          mul_nonneg hv1 (hSingleNonneg f.2.1 i),
          mul_nonneg hv2 (hSingleNonneg f.2.2 i)]
      · dsimp only [E_f]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSumSingle, mul_one]
        exact hsum
      · intro i hi
        simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rcases hi with ⟨hi1, hi2, hi3⟩
        dsimp only [E_f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hSingleNe hi1, hSingleNe hi2, hSingleNe hi3]
        ring
    have hw_decomp : ∀ {w : Fin N → ℝ}, w ∈ zhSimplexCarrier N (pbtcTriFinset f) →
        w = E_f (w f.1) (w f.2.1) (w f.2.2) ∧
        0 ≤ w f.1 ∧ 0 ≤ w f.2.1 ∧ 0 ≤ w f.2.2 ∧ w f.1 + w f.2.1 + w f.2.2 = 1 := by
      intro w hw
      have hw_eq : w = E_f (w f.1) (w f.2.1) (w f.2.2) := by
        ext i
        by_cases h1 : i = f.1
        · subst h1; exact (hEf_eval _ _ _).1.symm
        · by_cases h2 : i = f.2.1
          · subst h2; exact (hEf_eval _ _ _).2.1.symm
          · by_cases h3 : i = f.2.2
            · subst h3; exact (hEf_eval _ _ _).2.2.symm
            · have hi : i ∉ pbtcTriFinset f := by simp [pbtcTriFinset, h1, h2, h3]
              rw [hw.2.2 i hi]
              dsimp only [E_f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rw [hSingleNe h1, hSingleNe h2, hSingleNe h3]
              ring
      have hsum : w f.1 + w f.2.1 + w f.2.2 = 1 := by
        have h1 := hw.2.1
        conv_lhs at h1 => rw [hw_eq]
        dsimp only [E_f] at h1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSumSingle, mul_one] at h1
        exact h1
      exact ⟨hw_eq, hw.1 f.1, hw.1 f.2.1, hw.1 f.2.2, hsum⟩
    have hQ_inj : ∀ {w₁ w₂ : Fin N → ℝ},
        w₁ ∈ zhSimplexCarrier N (pbtcTriFinset f) →
        w₂ ∈ zhSimplexCarrier N (pbtcTriFinset f) →
        Q w₁ = Q w₂ → w₁ = w₂ := by
      intro w₁ w₂ hw₁ hw₂ hEq
      have h0 : w₁ f.1 = w₂ f.1 := by
        have := congrArg (fun u : R3 => u 0) hEq
        simpa [Q, BraidClosure.mkR3] using this
      have h1 : w₁ f.2.1 = w₂ f.2.1 := by
        have := congrArg (fun u : R3 => u 1) hEq
        simpa [Q, BraidClosure.mkR3] using this
      have h2 : w₁ f.2.2 = w₂ f.2.2 := by
        have := congrArg (fun u : R3 => u 2) hEq
        simpa [Q, BraidClosure.mkR3] using this
      rw [(hw_decomp hw₁).1, (hw_decomp hw₂).1, h0, h1, h2]
    have hDelta_conv : ∀ {w₀ w₁ w₂ : Fin N → ℝ} {μ₀ μ₁ μ₂ : ℝ},
        w₀ ∈ zhSimplexCarrier N (pbtcTriFinset f) →
        w₁ ∈ zhSimplexCarrier N (pbtcTriFinset f) →
        w₂ ∈ zhSimplexCarrier N (pbtcTriFinset f) →
        0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 →
        μ₀ • w₀ + μ₁ • w₁ + μ₂ • w₂ ∈ zhSimplexCarrier N (pbtcTriFinset f) := by
      intro w₀ w₁ w₂ μ₀ μ₁ μ₂ hw0 hw1 hw2 h0 h1 h2 hsum
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [mul_nonneg h0 (hw0.1 i), mul_nonneg h1 (hw1.1 i), mul_nonneg h2 (hw2.1 i)]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hw0.2.1, hw1.2.1, hw2.2.1, mul_one]
        exact hsum
      · intro i hi
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hw0.2.2 i hi, hw1.2.2 i hi, hw2.2.2 i hi]
        ring
    have hQ_comb3 : ∀ (w₀ w₁ w₂ : Fin N → ℝ) (c₀ c₁ c₂ : ℝ),
        Q (c₀ • w₀ + c₁ • w₁ + c₂ • w₂) = c₀ • Q w₀ + c₁ • Q w₁ + c₂ • Q w₂ := by
      intro w₀ w₁ w₂ c₀ c₁ c₂
      ext i
      fin_cases i <;> simp [Q, BraidClosure.mkR3]
    let H_f : R3 → R3 := fun u =>
      if u 0 + u 1 + u 2 = 0 then (0 : R3)
      else (u 0 + u 1 + u 2) • β_inv (
        ((u 0 + u 1 + u 2)⁻¹ * u 0) • Pi.single f.1 1 +
        ((u 0 + u 1 + u 2)⁻¹ * u 1) • Pi.single f.2.1 1 +
        ((u 0 + u 1 + u 2)⁻¹ * u 2) • Pi.single f.2.2 1)
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_Hf : ContinuousOn H_f stdTetSet3 := by
      rw [Metric.continuousOn_iff]
      intro u₀ hu₀ ε hε
      by_cases hs₀ : u₀ 0 + u₀ 1 + u₀ 2 = 0
      · have hu₀0 : u₀ 0 = 0 := by linarith [hu₀.1, hu₀.2.1, hu₀.2.2.1]
        have hu₀1 : u₀ 1 = 0 := by linarith [hu₀.1, hu₀.2.1, hu₀.2.2.1]
        have hu₀2 : u₀ 2 = 0 := by linarith [hu₀.1, hu₀.2.1, hu₀.2.2.1]
        have hHf0 : H_f u₀ = 0 := by dsimp only [H_f]; rw [if_pos hs₀]
        refine ⟨ε / 7, by linarith, fun u hu hd => ?_⟩
        rw [hHf0, dist_zero_right]
        by_cases hs : u 0 + u 1 + u 2 = 0
        · dsimp only [H_f]; rw [if_pos hs, norm_zero]; exact hε
        · have hs_nonneg : 0 ≤ u 0 + u 1 + u 2 := by linarith [hu.1, hu.2.1, hu.2.2.1]
          have hs_pos : 0 < u 0 + u 1 + u 2 := lt_of_le_of_ne hs_nonneg (Ne.symm hs)
          let s := u 0 + u 1 + u 2
          have hsum_v : s⁻¹ * u 0 + s⁻¹ * u 1 + s⁻¹ * u 2 = 1 := by
            dsimp only [s]; field_simp [hs]
          have hw_u : E_f (s⁻¹ * u 0) (s⁻¹ * u 1) (s⁻¹ * u 2) ∈
              zhSimplexCarrier N (pbtcTriFinset f) :=
            hEf_mem (mul_nonneg (inv_nonneg.mpr hs_nonneg) hu.1)
              (mul_nonneg (inv_nonneg.mpr hs_nonneg) hu.2.1)
              (mul_nonneg (inv_nonneg.mpr hs_nonneg) hu.2.2.1) hsum_v
          let y := β_inv (E_f (s⁻¹ * u 0) (s⁻¹ * u 1) (s⁻¹ * u 2))
          have hy_cube : y ∈ closedCube3 1 := (hMaps_βinv hw_u).1
          have hy_norm : ‖y‖ ≤ 2 := by
            have hsq : ∀ i : Fin 3, |y i| ^ 2 ≤ 1 := by
              intro i; have hi := hy_cube i; have := abs_nonneg (y i); nlinarith
            have hnorm_sq : ‖y‖ ^ 2 = ∑ i : Fin 3, ‖y.ofLp i‖ ^ 2 :=
              PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) y
            rw [Fin.sum_univ_three] at hnorm_sq
            have h0' : ‖y.ofLp 0‖ ^ 2 = |y 0| ^ 2 := by simp [Real.norm_eq_abs]
            have h1' : ‖y.ofLp 1‖ ^ 2 = |y 1| ^ 2 := by simp [Real.norm_eq_abs]
            have h2' : ‖y.ofLp 2‖ ^ 2 = |y 2| ^ 2 := by simp [Real.norm_eq_abs]
            have := hsq 0; have := hsq 1; have := hsq 2; have := norm_nonneg y
            nlinarith
          rw [dist_eq_norm] at hd
          have hc0 : u 0 ≤ ‖u - u₀‖ := by
            have hle : |u 0 - u₀ 0| ≤ ‖u - u₀‖ := by
              simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - u₀) 0
            rw [hu₀0, sub_zero, abs_of_nonneg hu.1] at hle; exact hle
          have hc1 : u 1 ≤ ‖u - u₀‖ := by
            have hle : |u 1 - u₀ 1| ≤ ‖u - u₀‖ := by
              simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - u₀) 1
            rw [hu₀1, sub_zero, abs_of_nonneg hu.2.1] at hle; exact hle
          have hc2 : u 2 ≤ ‖u - u₀‖ := by
            have hle : |u 2 - u₀ 2| ≤ ‖u - u₀‖ := by
              simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - u₀) 2
            rw [hu₀2, sub_zero, abs_of_nonneg hu.2.2.1] at hle; exact hle
          have hs_le : s ≤ 3 * ‖u - u₀‖ := by dsimp only [s]; linarith
          have hHf_u : H_f u = s • y := by dsimp only [H_f, s, y, E_f]; rw [if_neg hs]
          rw [hHf_u, norm_smul, Real.norm_of_nonneg hs_nonneg]
          nlinarith [norm_nonneg y]
      · have hs₀_pos : 0 < u₀ 0 + u₀ 1 + u₀ 2 :=
          lt_of_le_of_ne (by linarith [hu₀.1, hu₀.2.1, hu₀.2.2.1]) (Ne.symm hs₀)
        let s_fn : R3 → ℝ := fun u => u 0 + u 1 + u 2
        have hCont_s : Continuous s_fn :=
          ((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2)
        let U_pos : Set R3 := {u : R3 | 0 < s_fn u}
        have hOpen_U : IsOpen U_pos := isOpen_lt continuous_const hCont_s
        obtain ⟨r₀, hr₀, hBall_U⟩ := Metric.isOpen_iff.mp hOpen_U u₀ hs₀_pos
        let W : Set R3 := stdTetSet3 ∩ U_pos
        let g : R3 → (Fin N → ℝ) := fun u =>
          ((s_fn u)⁻¹ * u 0) • Pi.single f.1 (1 : ℝ) +
          ((s_fn u)⁻¹ * u 1) • Pi.single f.2.1 (1 : ℝ) +
          ((s_fn u)⁻¹ * u 2) • Pi.single f.2.2 (1 : ℝ)
        have hCont_sinv : ContinuousOn (fun u : R3 => (s_fn u)⁻¹) W :=
          hCont_s.continuousOn.inv₀ (fun _ hu => ne_of_gt hu.2)
        have hCont_g : ContinuousOn g W :=
          (((hCont_sinv.mul (hCont_coord 0).continuousOn).smul continuousOn_const).add
            ((hCont_sinv.mul (hCont_coord 1).continuousOn).smul continuousOn_const)).add
            ((hCont_sinv.mul (hCont_coord 2).continuousOn).smul continuousOn_const)
        have hMaps_g : Set.MapsTo g W (zhSimplexCarrier N (pbtcTriFinset f)) := by
          intro u hu
          have hs_pos : 0 < s_fn u := hu.2
          have hs_ne : s_fn u ≠ 0 := ne_of_gt hs_pos
          have hsum_v : (s_fn u)⁻¹ * u 0 + (s_fn u)⁻¹ * u 1 + (s_fn u)⁻¹ * u 2 = 1 := by
            dsimp only [s_fn] at hs_ne ⊢; field_simp [hs_ne]
          exact hEf_mem
            (mul_nonneg (inv_nonneg.mpr (le_of_lt hs_pos)) hu.1.1)
            (mul_nonneg (inv_nonneg.mpr (le_of_lt hs_pos)) hu.1.2.1)
            (mul_nonneg (inv_nonneg.mpr (le_of_lt hs_pos)) hu.1.2.2.1) hsum_v
        have hCont_G : ContinuousOn (fun u : R3 => s_fn u • β_inv (g u)) W :=
          hCont_s.continuousOn.smul (hCont_βinv.comp hCont_g hMaps_g)
        have hCont_HW : ContinuousOn H_f W := by
          refine hCont_G.congr ?_
          intro u hu
          dsimp only [H_f, s_fn, g]
          exact if_neg (ne_of_gt hu.2)
        obtain ⟨δ₁, hδ₁, hClose₁⟩ :=
          Metric.continuousOn_iff.mp hCont_HW u₀ ⟨hu₀, hs₀_pos⟩ ε hε
        refine ⟨min δ₁ r₀, lt_min hδ₁ hr₀, fun u hu hd => ?_⟩
        have hu_U : u ∈ U_pos := hBall_U (lt_of_lt_of_le hd (min_le_right _ _))
        exact hClose₁ u ⟨hu, hu_U⟩ (lt_of_lt_of_le hd (min_le_left _ _))
    have hExtR3 : ∀ {a b : R3}, a 0 = b 0 → a 1 = b 1 → a 2 = b 2 → a = b := by
      intro a b h0 h1 h2
      ext k; fin_cases k
      · exact h0
      · exact h1
      · exact h2
    have hInner : ∀ a b : R3, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
      intro a b
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [mul_comm]
    have hCone_reconstruct : ∀ {R₀ R₁ R₂ : R3}, 0 < det3Vec R₀ R₁ R₂ →
        ∀ u : R3,
          tetBary1 (0, R₀, R₁, R₂) u • R₀ +
          tetBary2 (0, R₀, R₁, R₂) u • R₁ +
          tetBary3 (0, R₀, R₁, R₂) u • R₂ = u := by
      intro R₀ R₁ R₂ hD u
      have hD_ne : det3Vec R₀ R₁ R₂ ≠ 0 := ne_of_gt hD
      refine hExtR3 ?_ ?_ ?_ <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          tetBary1, tetBary2, tetBary3, tetNormal1, tetNormal2, tetNormal3,
          tetDet, sub_zero, hInner, crossR3, (hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2,
          div_mul_eq_mul_div, ← add_div]
        rw [div_eq_iff hD_ne]
        dsimp only [det3Vec]
        ring
    have hCone_bary : ∀ {R₀ R₁ R₂ : R3}, 0 < det3Vec R₀ R₁ R₂ →
        ∀ c₁ c₂ c₃ : ℝ,
          tetBary1 (0, R₀, R₁, R₂) (c₁ • R₀ + c₂ • R₁ + c₃ • R₂) = c₁ ∧
          tetBary2 (0, R₀, R₁, R₂) (c₁ • R₀ + c₂ • R₁ + c₃ • R₂) = c₂ ∧
          tetBary3 (0, R₀, R₁, R₂) (c₁ • R₀ + c₂ • R₁ + c₃ • R₂) = c₃ ∧
          tetBary0 (0, R₀, R₁, R₂) (c₁ • R₀ + c₂ • R₁ + c₃ • R₂) = 1 - c₁ - c₂ - c₃ := by
      intro R₀ R₁ R₂ hD c₁ c₂ c₃
      have hD_ne : det3Vec R₀ R₁ R₂ ≠ 0 := ne_of_gt hD
      let u : R3 := c₁ • R₀ + c₂ • R₁ + c₃ • R₂
      have hu0 : u 0 = c₁ * R₀ 0 + c₂ * R₁ 0 + c₃ * R₂ 0 := rfl
      have hu1 : u 1 = c₁ * R₀ 1 + c₂ * R₁ 1 + c₃ * R₂ 1 := rfl
      have hu2 : u 2 = c₁ * R₀ 2 + c₂ * R₁ 2 + c₃ * R₂ 2 := rfl
      have hb1 : tetBary1 (0, R₀, R₁, R₂) u = c₁ := by
        simp only [tetBary1, tetNormal1, tetDet, sub_zero, hInner, crossR3,
          (hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2, hu0, hu1, hu2]
        rw [div_eq_iff hD_ne]; dsimp only [det3Vec]; ring
      have hb2 : tetBary2 (0, R₀, R₁, R₂) u = c₂ := by
        simp only [tetBary2, tetNormal2, tetDet, sub_zero, hInner, crossR3,
          (hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2, hu0, hu1, hu2]
        rw [div_eq_iff hD_ne]; dsimp only [det3Vec]; ring
      have hb3 : tetBary3 (0, R₀, R₁, R₂) u = c₃ := by
        simp only [tetBary3, tetNormal3, tetDet, sub_zero, hInner, crossR3,
          (hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2, hu0, hu1, hu2]
        rw [div_eq_iff hD_ne]; dsimp only [det3Vec]; ring
      exact ⟨hb1, hb2, hb3, by unfold tetBary0; rw [hb1, hb2, hb3]⟩
    have hCone_cell : ∀ {R₀ R₁ R₂ : R3}, 0 < det3Vec R₀ R₁ R₂ →
        ∀ u : R3,
          u ∈ polyCellSet (tetCell (0, R₀, R₁, R₂)) ↔
            (0 ≤ tetBary0 (0, R₀, R₁, R₂) u ∧
             0 ≤ tetBary1 (0, R₀, R₁, R₂) u ∧
             0 ≤ tetBary2 (0, R₀, R₁, R₂) u ∧
             0 ≤ tetBary3 (0, R₀, R₁, R₂) u) := by
      intro R₀ R₁ R₂ hD u
      let T : Tet3 := (0, R₀, R₁, R₂)
      change u ∈ polyCellSet (tetCell T) ↔
        (0 ≤ tetBary0 T u ∧ 0 ≤ tetBary1 T u ∧ 0 ≤ tetBary2 T u ∧ 0 ≤ tetBary3 T u)
      have hDet : tetDet T = det3Vec R₀ R₁ R₂ := by simp [tetDet, T]
      have hD_pos : 0 < tetDet T := by rwa [hDet]
      simp only [polyCellSet, tetCell, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq]
      have hT1 : T.1 = 0 := rfl
      rw [hT1]
      simp only [inner_zero_right, inner_neg_left, zero_add, tetBary0, tetBary1, tetBary2, tetBary3,
        hT1, sub_zero, tetNormal0, inner_add_left]
      constructor
      · rintro ⟨h1, h2, h3, h0⟩
        have hb1 : 0 ≤ inner ℝ (tetNormal1 T) u / tetDet T :=
          div_nonneg (by linarith) (le_of_lt hD_pos)
        have hb2 : 0 ≤ inner ℝ (tetNormal2 T) u / tetDet T :=
          div_nonneg (by linarith) (le_of_lt hD_pos)
        have hb3 : 0 ≤ inner ℝ (tetNormal3 T) u / tetDet T :=
          div_nonneg (by linarith) (le_of_lt hD_pos)
        have hb0 : 0 ≤ 1 - inner ℝ (tetNormal1 T) u / tetDet T -
            inner ℝ (tetNormal2 T) u / tetDet T - inner ℝ (tetNormal3 T) u / tetDet T := by
          have hsum_le : (inner ℝ (tetNormal1 T) u + inner ℝ (tetNormal2 T) u +
              inner ℝ (tetNormal3 T) u) / tetDet T ≤ 1 := (div_le_one hD_pos).mpr h0
          rw [add_div, add_div] at hsum_le
          linarith
        exact ⟨hb0, hb1, hb2, hb3⟩
      · rintro ⟨hb0, hb1, hb2, hb3⟩
        have hi1 : 0 ≤ inner ℝ (tetNormal1 T) u := ((div_nonneg_iff.mp hb1).resolve_right
          (not_and_of_not_right _ (not_le_of_gt hD_pos))).1
        have hi2 : 0 ≤ inner ℝ (tetNormal2 T) u := ((div_nonneg_iff.mp hb2).resolve_right
          (not_and_of_not_right _ (not_le_of_gt hD_pos))).1
        have hi3 : 0 ≤ inner ℝ (tetNormal3 T) u := ((div_nonneg_iff.mp hb3).resolve_right
          (not_and_of_not_right _ (not_le_of_gt hD_pos))).1
        have hi0 : inner ℝ (tetNormal1 T) u + inner ℝ (tetNormal2 T) u +
            inner ℝ (tetNormal3 T) u ≤ tetDet T := by
          have hle1 : (inner ℝ (tetNormal1 T) u + inner ℝ (tetNormal2 T) u +
              inner ℝ (tetNormal3 T) u) / tetDet T ≤ 1 := by
            rw [add_div, add_div]; linarith
          exact (div_le_one hD_pos).mp hle1
        exact ⟨by linarith, by linarith, by linarith, hi0⟩
    have hCont_bary : ∀ (T : Tet3),
        Continuous (tetBary1 T) ∧ Continuous (tetBary2 T) ∧
        Continuous (tetBary3 T) ∧ Continuous (tetBary0 T) := by
      intro T
      have hc_inner : ∀ n : R3, Continuous (fun x : R3 => inner ℝ n (x - T.1) / tetDet T) := by
        intro n
        have hc : Continuous (fun x : R3 => n 0 * (x 0 - T.1 0) + n 1 * (x 1 - T.1 1) +
            n 2 * (x 2 - T.1 2)) :=
          (((continuous_const.mul ((hCont_coord 0).sub continuous_const)).add
            (continuous_const.mul ((hCont_coord 1).sub continuous_const))).add
            (continuous_const.mul ((hCont_coord 2).sub continuous_const)))
        have heq : (fun x : R3 => inner ℝ n (x - T.1) / tetDet T) =
            (fun x : R3 => (n 0 * (x 0 - T.1 0) + n 1 * (x 1 - T.1 1) +
              n 2 * (x 2 - T.1 2)) / tetDet T) := by
          funext x; rw [hInner]; rfl
        rw [heq]
        exact hc.div_const _
      have h1 : Continuous (tetBary1 T) := hc_inner (tetNormal1 T)
      have h2 : Continuous (tetBary2 T) := hc_inner (tetNormal2 T)
      have h3 : Continuous (tetBary3 T) := hc_inner (tetNormal3 T)
      have h0 : Continuous (tetBary0 T) :=
        (((continuous_const.sub h1).sub h2).sub h3)
      exact ⟨h1, h2, h3, h0⟩
    have hCone_int : ∀ {R₀ R₁ R₂ : R3}, 0 < det3Vec R₀ R₁ R₂ →
        interior (polyCellSet (tetCell (0, R₀, R₁, R₂))) =
          {u : R3 | 0 < tetBary0 (0, R₀, R₁, R₂) u ∧
                    0 < tetBary1 (0, R₀, R₁, R₂) u ∧
                    0 < tetBary2 (0, R₀, R₁, R₂) u ∧
                    0 < tetBary3 (0, R₀, R₁, R₂) u} := by
      intro R₀ R₁ R₂ hD
      let T : Tet3 := (0, R₀, R₁, R₂)
      let U_T : Set R3 :=
        {u : R3 | 0 < tetBary0 T u ∧ 0 < tetBary1 T u ∧ 0 < tetBary2 T u ∧ 0 < tetBary3 T u}
      change interior (polyCellSet (tetCell T)) = U_T
      have hOpen_UT : IsOpen U_T :=
        (isOpen_lt continuous_const (hCont_bary T).2.2.2).inter
          ((isOpen_lt continuous_const (hCont_bary T).1).inter
            ((isOpen_lt continuous_const (hCont_bary T).2.1).inter
              (isOpen_lt continuous_const (hCont_bary T).2.2.1)))
      have hSub_UT : U_T ⊆ interior (polyCellSet (tetCell T)) := by
        refine interior_maximal (fun u hu => ?_) hOpen_UT
        exact (hCone_cell hD u).mpr ⟨le_of_lt hu.1, le_of_lt hu.2.1, le_of_lt hu.2.2.1, le_of_lt hu.2.2.2⟩
      ext u
      constructor
      · intro hu_int
        have hu_cell : u ∈ polyCellSet (tetCell T) := interior_subset hu_int
        rcases (hCone_cell hD u).mp hu_cell with ⟨hc0, hc1, hc2, hc3⟩
        obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu_int)
        have hu_rec := (hCone_reconstruct hD u).symm
        let c₁ := tetBary1 T u
        let c₂ := tetBary2 T u
        let c₃ := tetBary3 T u
        have hPert : ∀ (V : R3) (δ : ℝ), 0 < δ → δ * ‖V‖ < ε →
            u + δ • V ∈ polyCellSet (tetCell T) ∧ u - δ • V ∈ polyCellSet (tetCell T) := by
          intro V δ hδ hlt
          constructor
          · refine hBall ?_
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt hδ)]
            exact hlt
          · refine hBall ?_
            rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
              Real.norm_of_nonneg (le_of_lt hδ)]
            exact hlt
        have hb1_pos : 0 < c₁ := by
          rcases lt_or_eq_of_le hc1 with hpos | hzero
          · exact hpos
          · exfalso
            let δ := ε / (2 * (‖R₀‖ + 1))
            have hden : 0 < 2 * (‖R₀‖ + 1) := by linarith [norm_nonneg R₀]
            have hδ : 0 < δ := div_pos hε hden
            have hlt : δ * ‖R₀‖ < ε := by
              have hle : ‖R₀‖ < 2 * (‖R₀‖ + 1) := by linarith [norm_nonneg R₀]
              calc δ * ‖R₀‖ = ε * (‖R₀‖ / (2 * (‖R₀‖ + 1))) := by dsimp [δ]; ring
                _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr hle) hε
                _ = ε := mul_one ε
            have hmem := (hPert R₀ δ hδ hlt).2
            have heq : u - δ • R₀ = (c₁ - δ) • R₀ + c₂ • R₁ + c₃ • R₂ := by
              conv_lhs => rw [hu_rec]
              dsimp only [c₁, c₂, c₃, T]; module
            have hb' := (hCone_bary hD (c₁ - δ) c₂ c₃).1
            rw [← heq] at hb'
            have hnonneg := ((hCone_cell hD (u - δ • R₀)).mp hmem).2.1
            rw [hb'] at hnonneg
            dsimp only [c₁, T] at hnonneg
            linarith
        have hb2_pos : 0 < c₂ := by
          rcases lt_or_eq_of_le hc2 with hpos | hzero
          · exact hpos
          · exfalso
            let δ := ε / (2 * (‖R₁‖ + 1))
            have hden : 0 < 2 * (‖R₁‖ + 1) := by linarith [norm_nonneg R₁]
            have hδ : 0 < δ := div_pos hε hden
            have hlt : δ * ‖R₁‖ < ε := by
              have hle : ‖R₁‖ < 2 * (‖R₁‖ + 1) := by linarith [norm_nonneg R₁]
              calc δ * ‖R₁‖ = ε * (‖R₁‖ / (2 * (‖R₁‖ + 1))) := by dsimp [δ]; ring
                _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr hle) hε
                _ = ε := mul_one ε
            have hmem := (hPert R₁ δ hδ hlt).2
            have heq : u - δ • R₁ = c₁ • R₀ + (c₂ - δ) • R₁ + c₃ • R₂ := by
              conv_lhs => rw [hu_rec]
              dsimp only [c₁, c₂, c₃, T]; module
            have hb' := (hCone_bary hD c₁ (c₂ - δ) c₃).2.1
            rw [← heq] at hb'
            have hnonneg := ((hCone_cell hD (u - δ • R₁)).mp hmem).2.2.1
            rw [hb'] at hnonneg
            dsimp only [c₂, T] at hnonneg
            linarith
        have hb3_pos : 0 < c₃ := by
          rcases lt_or_eq_of_le hc3 with hpos | hzero
          · exact hpos
          · exfalso
            let δ := ε / (2 * (‖R₂‖ + 1))
            have hden : 0 < 2 * (‖R₂‖ + 1) := by linarith [norm_nonneg R₂]
            have hδ : 0 < δ := div_pos hε hden
            have hlt : δ * ‖R₂‖ < ε := by
              have hle : ‖R₂‖ < 2 * (‖R₂‖ + 1) := by linarith [norm_nonneg R₂]
              calc δ * ‖R₂‖ = ε * (‖R₂‖ / (2 * (‖R₂‖ + 1))) := by dsimp [δ]; ring
                _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr hle) hε
                _ = ε := mul_one ε
            have hmem := (hPert R₂ δ hδ hlt).2
            have heq : u - δ • R₂ = c₁ • R₀ + c₂ • R₁ + (c₃ - δ) • R₂ := by
              conv_lhs => rw [hu_rec]
              dsimp only [c₁, c₂, c₃, T]; module
            have hb' := (hCone_bary hD c₁ c₂ (c₃ - δ)).2.2.1
            rw [← heq] at hb'
            have hnonneg := ((hCone_cell hD (u - δ • R₂)).mp hmem).2.2.2
            rw [hb'] at hnonneg
            dsimp only [c₃, T] at hnonneg
            linarith
        have hb0_pos : 0 < tetBary0 T u := by
          rcases lt_or_eq_of_le hc0 with hpos | hzero
          · exact hpos
          · exfalso
            let δ := ε / (2 * (‖R₀‖ + 1))
            have hden : 0 < 2 * (‖R₀‖ + 1) := by linarith [norm_nonneg R₀]
            have hδ : 0 < δ := div_pos hε hden
            have hlt : δ * ‖R₀‖ < ε := by
              have hle : ‖R₀‖ < 2 * (‖R₀‖ + 1) := by linarith [norm_nonneg R₀]
              calc δ * ‖R₀‖ = ε * (‖R₀‖ / (2 * (‖R₀‖ + 1))) := by dsimp [δ]; ring
                _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr hle) hε
                _ = ε := mul_one ε
            have hmem := (hPert R₀ δ hδ hlt).1
            have heq : u + δ • R₀ = (c₁ + δ) • R₀ + c₂ • R₁ + c₃ • R₂ := by
              conv_lhs => rw [hu_rec]
              dsimp only [c₁, c₂, c₃, T]; module
            have hb' := (hCone_bary hD (c₁ + δ) c₂ c₃).2.2.2
            rw [← heq] at hb'
            have hnonneg := ((hCone_cell hD (u + δ • R₀)).mp hmem).1
            rw [hb'] at hnonneg
            unfold tetBary0 at hzero
            dsimp only [c₁, c₂, c₃, T] at hnonneg
            linarith
        exact ⟨hb0_pos, hb1_pos, hb2_pos, hb3_pos⟩
      · exact fun hu => hSub_UT hu
    let τ_of : R3 × R3 × R3 → Tet3 := fun P =>
      pbtcCupOrientCone (Q (β P.1)) (Q (β P.2.1)) (Q (β P.2.2))
    let S_of : R3 × R3 × R3 → Tet3 := fun P =>
      if 0 < det3Vec (Q (β P.1)) (Q (β P.2.1)) (Q (β P.2.2)) then
        (0, P.1, P.2.1, P.2.2)
      else
        (0, P.1, P.2.2, P.2.1)
    have hOrientProps : ∀ P ∈ P_list,
        let P'₀ := (S_of P).2.1
        let P'₁ := (S_of P).2.2.1
        let P'₂ := (S_of P).2.2.2
        (S_of P).1 = 0 ∧
        τ_of P = (0, Q (β P'₀), Q (β P'₁), Q (β P'₂)) ∧
        0 < det3Vec (Q (β P'₀)) (Q (β P'₁)) (Q (β P'₂)) ∧
        β P'₀ ∈ zhSimplexCarrier N (pbtcTriFinset f) ∧
        β P'₁ ∈ zhSimplexCarrier N (pbtcTriFinset f) ∧
        β P'₂ ∈ zhSimplexCarrier N (pbtcTriFinset f) ∧
        (∀ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 →
          μ₀ • P'₀ + μ₁ • P'₁ + μ₂ • P'₂ ∈ closedCube3 1 \ openCube3 1 ∧
          β (μ₀ • P'₀ + μ₁ • P'₁ + μ₂ • P'₂) = μ₀ • β P'₀ + μ₁ • β P'₁ + μ₂ • β P'₂) := by
      intro P hP
      rcases hC1 P hP with ⟨hβ0, hβ1, hβ2, hdet_ne, hAff⟩
      by_cases hpos : 0 < det3Vec (Q (β P.1)) (Q (β P.2.1)) (Q (β P.2.2))
      · have hS_eq : S_of P = (0, P.1, P.2.1, P.2.2) := by dsimp [S_of]; rw [if_pos hpos]
        have hτ_eq : τ_of P = (0, Q (β P.1), Q (β P.2.1), Q (β P.2.2)) := by
          dsimp [τ_of, pbtcCupOrientCone]; rw [if_pos hpos]
        dsimp only
        rw [hS_eq, hτ_eq]
        exact ⟨rfl, rfl, hpos, hβ0, hβ1, hβ2, hAff⟩
      · have hS_eq : S_of P = (0, P.1, P.2.2, P.2.1) := by dsimp [S_of]; rw [if_neg hpos]
        have hτ_eq : τ_of P = (0, Q (β P.1), Q (β P.2.2), Q (β P.2.1)) := by
          dsimp [τ_of, pbtcCupOrientCone]; rw [if_neg hpos]
        dsimp only
        rw [hS_eq, hτ_eq]
        have hneg : det3Vec (Q (β P.1)) (Q (β P.2.1)) (Q (β P.2.2)) < 0 :=
          lt_of_le_of_ne (le_of_not_gt hpos) hdet_ne
        have hswap : det3Vec (Q (β P.1)) (Q (β P.2.2)) (Q (β P.2.1)) =
            -det3Vec (Q (β P.1)) (Q (β P.2.1)) (Q (β P.2.2)) := by
          dsimp only [det3Vec]; ring
        refine ⟨rfl, rfl, by linarith, hβ0, hβ2, hβ1, ?_⟩
        intro μ₀ μ₁ μ₂ h0 h1 h2 hsum
        have hsum' : μ₀ + μ₂ + μ₁ = 1 := by linarith
        obtain ⟨hbdry, heq⟩ := hAff μ₀ μ₂ μ₁ h0 h2 h1 hsum'
        have hvec : μ₀ • P.1 + μ₁ • P.2.2 + μ₂ • P.2.1 = μ₀ • P.1 + μ₂ • P.2.1 + μ₁ • P.2.2 := by
          module
        have hβvec : μ₀ • β P.1 + μ₁ • β P.2.2 + μ₂ • β P.2.1 =
            μ₀ • β P.1 + μ₂ • β P.2.1 + μ₁ • β P.2.2 := by
          module
        rw [hvec, hβvec]
        exact ⟨hbdry, heq⟩
    let cells : List PolyCell3 := P_list.map (fun P => tetCell (τ_of P))
    refine ⟨hCont_Hf, cells, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨P, hP, rfl⟩
      obtain ⟨_, hτ_eq, hD, _, _, _, _⟩ := hOrientProps P hP
      rw [hτ_eq, hCone_int hD]
      let R₀ := Q (β (S_of P).2.1)
      let R₁ := Q (β (S_of P).2.2.1)
      let R₂ := Q (β (S_of P).2.2.2)
      refine ⟨(1 / 4 : ℝ) • R₀ + (1 / 4 : ℝ) • R₁ + (1 / 4 : ℝ) • R₂, ?_⟩
      obtain ⟨hb1, hb2, hb3, hb0⟩ := hCone_bary hD (1 / 4) (1 / 4) (1 / 4)
      exact ⟨by rw [hb0]; norm_num, by rw [hb1]; norm_num, by rw [hb2]; norm_num, by rw [hb3]; norm_num⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro u hui huj
      have hi_lt : i.val < P_list.length := by simpa [cells] using i.isLt
      have hj_lt : j.val < P_list.length := by simpa [cells] using j.isLt
      let P_i := P_list[i.val]'hi_lt
      let P_j := P_list[j.val]'hj_lt
      have hP_i : P_i ∈ P_list := List.getElem_mem hi_lt
      have hP_j : P_j ∈ P_list := List.getElem_mem hj_lt
      have hcell_i : cells[i] = tetCell (τ_of P_i) := by simp [cells, P_i]
      have hcell_j : cells[j] = tetCell (τ_of P_j) := by simp [cells, P_j]
      rw [hcell_i] at hui
      rw [hcell_j] at huj
      have hUnpack : ∀ (P : R3 × R3 × R3) (hP : P ∈ P_list),
          u ∈ interior (polyCellSet (tetCell (τ_of P))) →
          0 < u 0 + u 1 + u 2 ∧
          ∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
            Q (μ₀ • β P.1 + μ₁ • β P.2.1 + μ₂ • β P.2.2) = (u 0 + u 1 + u 2)⁻¹ • u := by
        intro P hP hu_in
        obtain ⟨_, hτ_eq, hD, hβ0, hβ1, hβ2, _⟩ := hOrientProps P hP
        rw [hτ_eq, hCone_int hD] at hu_in
        rcases hu_in with ⟨_, hc1, hc2, hc3⟩
        let T := ((0 : R3), Q (β (S_of P).2.1), Q (β (S_of P).2.2.1), Q (β (S_of P).2.2.2))
        let c₁ := tetBary1 T u
        let c₂ := tetBary2 T u
        let c₃ := tetBary3 T u
        have hu_rec : c₁ • Q (β (S_of P).2.1) + c₂ • Q (β (S_of P).2.2.1) +
            c₃ • Q (β (S_of P).2.2.2) = u := hCone_reconstruct hD u
        have hsum_R : ∀ {w : Fin N → ℝ}, w ∈ zhSimplexCarrier N (pbtcTriFinset f) →
            (Q w) 0 + (Q w) 1 + (Q w) 2 = 1 := by
          intro w hw
          dsimp only [Q]
          rw [(hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2]
          exact (hw_decomp hw).2.2.2.2
        have hus : u 0 + u 1 + u 2 = c₁ + c₂ + c₃ := by
          have hu0 : u 0 = c₁ * (Q (β (S_of P).2.1)) 0 + c₂ * (Q (β (S_of P).2.2.1)) 0 +
              c₃ * (Q (β (S_of P).2.2.2)) 0 := by rw [← hu_rec]; rfl
          have hu1 : u 1 = c₁ * (Q (β (S_of P).2.1)) 1 + c₂ * (Q (β (S_of P).2.2.1)) 1 +
              c₃ * (Q (β (S_of P).2.2.2)) 1 := by rw [← hu_rec]; rfl
          have hu2 : u 2 = c₁ * (Q (β (S_of P).2.1)) 2 + c₂ * (Q (β (S_of P).2.2.1)) 2 +
              c₃ * (Q (β (S_of P).2.2.2)) 2 := by rw [← hu_rec]; rfl
          have hr0 := hsum_R hβ0; have hr1 := hsum_R hβ1; have hr2 := hsum_R hβ2
          linarith [show u 0 + u 1 + u 2 =
              c₁ * ((Q (β (S_of P).2.1)) 0 + (Q (β (S_of P).2.1)) 1 + (Q (β (S_of P).2.1)) 2) +
              c₂ * ((Q (β (S_of P).2.2.1)) 0 + (Q (β (S_of P).2.2.1)) 1 + (Q (β (S_of P).2.2.1)) 2) +
              c₃ * ((Q (β (S_of P).2.2.2)) 0 + (Q (β (S_of P).2.2.2)) 1 + (Q (β (S_of P).2.2.2)) 2) by
            rw [hu0, hu1, hu2]; ring,
            congrArg (c₁ * ·) hr0, congrArg (c₂ * ·) hr1, congrArg (c₃ * ·) hr2]
        have hs_pos : 0 < u 0 + u 1 + u 2 := by dsimp [c₁, c₂, c₃, T] at hus; linarith
        let s := u 0 + u 1 + u 2
        have hQ_s : Q ((s⁻¹ * c₁) • β (S_of P).2.1 + (s⁻¹ * c₂) • β (S_of P).2.2.1 +
            (s⁻¹ * c₃) • β (S_of P).2.2.2) = s⁻¹ • u := by
          rw [hQ_comb3, ← smul_smul, ← smul_smul, ← smul_smul, ← smul_add, ← smul_add, hu_rec]
        have hsum_mu : s⁻¹ * c₁ + s⁻¹ * c₂ + s⁻¹ * c₃ = 1 := by
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          calc s⁻¹ * c₁ + s⁻¹ * c₂ + s⁻¹ * c₃ = s⁻¹ * (c₁ + c₂ + c₃) := by ring
            _ = s⁻¹ * s := by rw [← hus]
            _ = 1 := inv_mul_cancel₀ hs_ne
        refine ⟨hs_pos, ?_⟩
        dsimp only [S_of] at hQ_s
        by_cases hpos : 0 < det3Vec (Q (β P.1)) (Q (β P.2.1)) (Q (β P.2.2))
        · simp only [hpos, ↓reduceIte] at hQ_s
          exact ⟨s⁻¹ * c₁, s⁻¹ * c₂, s⁻¹ * c₃,
            mul_pos (inv_pos.mpr hs_pos) hc1, mul_pos (inv_pos.mpr hs_pos) hc2,
            mul_pos (inv_pos.mpr hs_pos) hc3, hsum_mu, hQ_s⟩
        · simp only [hpos, ↓reduceIte] at hQ_s
          refine ⟨s⁻¹ * c₁, s⁻¹ * c₃, s⁻¹ * c₂,
            mul_pos (inv_pos.mpr hs_pos) hc1, mul_pos (inv_pos.mpr hs_pos) hc3,
            mul_pos (inv_pos.mpr hs_pos) hc2, by linarith, ?_⟩
          have hcomm : (s⁻¹ * c₁) • β P.1 + (s⁻¹ * c₃) • β P.2.1 + (s⁻¹ * c₂) • β P.2.2 =
              (s⁻¹ * c₁) • β P.1 + (s⁻¹ * c₂) • β P.2.2 + (s⁻¹ * c₃) • β P.2.1 := by module
          rw [hcomm]; exact hQ_s
      obtain ⟨_, μ₀, μ₁, μ₂, hμ0, hμ1, hμ2, hμsum, hQi⟩ := hUnpack P_i hP_i hui
      obtain ⟨_, ν₀, ν₁, ν₂, hν0, hν1, hν2, hνsum, hQj⟩ := hUnpack P_j hP_j huj
      rcases hC1 P_i hP_i with ⟨hβi0, hβi1, hβi2, _, hAff_i⟩
      rcases hC1 P_j hP_j with ⟨hβj0, hβj1, hβj2, _, hAff_j⟩
      obtain ⟨hx_i_mem, hβ_xi⟩ := hAff_i μ₀ μ₁ μ₂ (le_of_lt hμ0) (le_of_lt hμ1) (le_of_lt hμ2) hμsum
      obtain ⟨hx_j_mem, hβ_xj⟩ := hAff_j ν₀ ν₁ ν₂ (le_of_lt hν0) (le_of_lt hν1) (le_of_lt hν2) hνsum
      have hw_eq : μ₀ • β P_i.1 + μ₁ • β P_i.2.1 + μ₂ • β P_i.2.2 =
          ν₀ • β P_j.1 + ν₁ • β P_j.2.1 + ν₂ • β P_j.2.2 :=
        hQ_inj
          (hDelta_conv hβi0 hβi1 hβi2 (le_of_lt hμ0) (le_of_lt hμ1) (le_of_lt hμ2) hμsum)
          (hDelta_conv hβj0 hβj1 hβj2 (le_of_lt hν0) (le_of_lt hν1) (le_of_lt hν2) hνsum)
          (hQi.trans hQj.symm)
      have hβ_eq : β (μ₀ • P_i.1 + μ₁ • P_i.2.1 + μ₂ • P_i.2.2) =
          β (ν₀ • P_j.1 + ν₁ • P_j.2.1 + ν₂ • P_j.2.2) := by
        rw [hβ_xi, hβ_xj, hw_eq]
      have hx_eq : μ₀ • P_i.1 + μ₁ • P_i.2.1 + μ₂ • P_i.2.2 =
          ν₀ • P_j.1 + ν₁ • P_j.2.1 + ν₂ • P_j.2.2 := by
        calc μ₀ • P_i.1 + μ₁ • P_i.2.1 + μ₂ • P_i.2.2
            = β_inv (β (μ₀ • P_i.1 + μ₁ • P_i.2.1 + μ₂ • P_i.2.2)) := (hLeft_β _ hx_i_mem).symm
          _ = β_inv (β (ν₀ • P_j.1 + ν₁ • P_j.2.1 + ν₂ • P_j.2.2)) := by rw [hβ_eq]
          _ = ν₀ • P_j.1 + ν₁ • P_j.2.1 + ν₂ • P_j.2.2 := hLeft_β _ hx_j_mem
      have hij' : (⟨i.val, hi_lt⟩ : Fin P_list.length) ≠ ⟨j.val, hj_lt⟩ := by
        intro h
        exact hij (Fin.ext (Fin.mk.inj h))
      exact hC2 ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ hij' μ₀ μ₁ μ₂ ν₀ ν₁ ν₂
        hμ0 hμ1 hμ2 hμsum hν0 hν1 hν2 hνsum hx_eq
    · ext u
      simp only [Set.mem_setOf_eq]
      constructor
      · intro hu
        rcases hu with ⟨hu0, hu1, hu2, husum⟩
        by_cases hs : u 0 + u 1 + u 2 = 0
        · have hu_zero : u = 0 :=
            hExtR3 (by simp; linarith) (by simp; linarith) (by simp; linarith)
          obtain ⟨P, hP, _, _, _, _, _, _, _, _⟩ :=
            hC3 (E_f 1 0 0) (hEf_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num))
          obtain ⟨_, hτ_eq, hD, _, _, _, _⟩ := hOrientProps P hP
          refine ⟨tetCell (τ_of P), List.mem_map_of_mem hP, ?_⟩
          rw [hu_zero, hτ_eq, hCone_cell hD]
          have hz : (0 : R3) = (0 : ℝ) • Q (β (S_of P).2.1) + (0 : ℝ) • Q (β (S_of P).2.2.1) +
              (0 : ℝ) • Q (β (S_of P).2.2.2) := by simp
          obtain ⟨hb1, hb2, hb3, hb0⟩ := hCone_bary hD 0 0 0
          rw [← hz] at hb1 hb2 hb3 hb0
          exact ⟨by rw [hb0]; norm_num, by rw [hb1], by rw [hb2], by rw [hb3]⟩
        · have hs_nonneg : 0 ≤ u 0 + u 1 + u 2 := by linarith
          have hs_pos : 0 < u 0 + u 1 + u 2 := lt_of_le_of_ne hs_nonneg (Ne.symm hs)
          let s := u 0 + u 1 + u 2
          have hsum_v : s⁻¹ * u 0 + s⁻¹ * u 1 + s⁻¹ * u 2 = 1 := by
            dsimp only [s]; field_simp [hs]
          let w_u := E_f (s⁻¹ * u 0) (s⁻¹ * u 1) (s⁻¹ * u 2)
          have hw_u : w_u ∈ zhSimplexCarrier N (pbtcTriFinset f) :=
            hEf_mem (mul_nonneg (inv_nonneg.mpr hs_nonneg) hu0)
              (mul_nonneg (inv_nonneg.mpr hs_nonneg) hu1)
              (mul_nonneg (inv_nonneg.mpr hs_nonneg) hu2) hsum_v
          obtain ⟨P, hP, μ₀, μ₁, μ₂, hμ0, hμ1, hμ2, hμsum, hw_eq⟩ := hC3 w_u hw_u
          obtain ⟨_, hτ_eq, hD, _, _, _, _⟩ := hOrientProps P hP
          refine ⟨tetCell (τ_of P), List.mem_map_of_mem hP, ?_⟩
          rw [hτ_eq, hCone_cell hD]
          have hQ_wu : Q w_u = s⁻¹ • u := by
            dsimp only [w_u]; rw [hQ_Ef]
            ext k; fin_cases k <;> simp [BraidClosure.mkR3]
          have hu_comb_raw : u = (s * μ₀) • Q (β P.1) + (s * μ₁) • Q (β P.2.1) +
              (s * μ₂) • Q (β P.2.2) := by
            have h1 : s • Q w_u = u := by rw [hQ_wu, smul_smul, mul_inv_cancel₀ hs, one_smul]
            rw [← h1, hw_eq, hQ_comb3]
            module
          have hOrientMu : ∃ c₁ c₂ c₃ : ℝ,
              0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ c₁ + c₂ + c₃ ≤ 1 ∧
              u = c₁ • Q (β (S_of P).2.1) + c₂ • Q (β (S_of P).2.2.1) +
                c₃ • Q (β (S_of P).2.2.2) := by
            dsimp only [S_of]
            by_cases hpos : 0 < det3Vec (Q (β P.1)) (Q (β P.2.1)) (Q (β P.2.2))
            · simp only [hpos, ↓reduceIte]
              refine ⟨s * μ₀, s * μ₁, s * μ₂,
                mul_nonneg hs_nonneg hμ0, mul_nonneg hs_nonneg hμ1, mul_nonneg hs_nonneg hμ2, ?_,
                hu_comb_raw⟩
              calc s * μ₀ + s * μ₁ + s * μ₂ = s * (μ₀ + μ₁ + μ₂) := by ring
                _ = s := by rw [hμsum, mul_one]
                _ ≤ 1 := husum
            · simp only [hpos, ↓reduceIte]
              refine ⟨s * μ₀, s * μ₂, s * μ₁,
                mul_nonneg hs_nonneg hμ0, mul_nonneg hs_nonneg hμ2, mul_nonneg hs_nonneg hμ1, ?_, ?_⟩
              · calc s * μ₀ + s * μ₂ + s * μ₁ = s * (μ₀ + μ₁ + μ₂) := by ring
                  _ = s := by rw [hμsum, mul_one]
                  _ ≤ 1 := husum
              · rw [hu_comb_raw]; module
          obtain ⟨c₁, c₂, c₃, hc1, hc2, hc3, hcsum, hu_eq⟩ := hOrientMu
          obtain ⟨hb1, hb2, hb3, hb0⟩ := hCone_bary hD c₁ c₂ c₃
          rw [← hu_eq] at hb1 hb2 hb3 hb0
          exact ⟨by rw [hb0]; linarith, by rw [hb1]; exact hc1,
            by rw [hb2]; exact hc2, by rw [hb3]; exact hc3⟩
      · rintro ⟨H, hH, huH⟩
        rcases List.mem_map.mp hH with ⟨P, hP, rfl⟩
        obtain ⟨_, hτ_eq, hD, hβ0, hβ1, hβ2, _⟩ := hOrientProps P hP
        rw [hτ_eq, hCone_cell hD] at huH
        rcases huH with ⟨hc0, hc1, hc2, hc3⟩
        let T := ((0 : R3), Q (β (S_of P).2.1), Q (β (S_of P).2.2.1), Q (β (S_of P).2.2.2))
        have hu_rec : tetBary1 T u • Q (β (S_of P).2.1) + tetBary2 T u • Q (β (S_of P).2.2.1) +
            tetBary3 T u • Q (β (S_of P).2.2.2) = u := hCone_reconstruct hD u
        rcases hw_decomp hβ0 with ⟨_, h00, h01, h02, h0s⟩
        rcases hw_decomp hβ1 with ⟨_, h10, h11, h12, h1s⟩
        rcases hw_decomp hβ2 with ⟨_, h20, h21, h22, h2s⟩
        have hQ0 : ∀ {w : Fin N → ℝ}, 0 ≤ w f.1 → 0 ≤ (Q w) 0 := by
          intro w hw; dsimp [Q]; rwa [(hMk _ _ _).1]
        have hQ1 : ∀ {w : Fin N → ℝ}, 0 ≤ w f.2.1 → 0 ≤ (Q w) 1 := by
          intro w hw; dsimp [Q]; rwa [(hMk _ _ _).2.1]
        have hQ2 : ∀ {w : Fin N → ℝ}, 0 ≤ w f.2.2 → 0 ≤ (Q w) 2 := by
          intro w hw; dsimp [Q]; rwa [(hMk _ _ _).2.2]
        have hu0_eq : u 0 = tetBary1 T u * (Q (β (S_of P).2.1)) 0 +
            tetBary2 T u * (Q (β (S_of P).2.2.1)) 0 + tetBary3 T u * (Q (β (S_of P).2.2.2)) 0 :=
          congrArg (fun v : R3 => v 0) hu_rec.symm
        have hu1_eq : u 1 = tetBary1 T u * (Q (β (S_of P).2.1)) 1 +
            tetBary2 T u * (Q (β (S_of P).2.2.1)) 1 + tetBary3 T u * (Q (β (S_of P).2.2.2)) 1 :=
          congrArg (fun v : R3 => v 1) hu_rec.symm
        have hu2_eq : u 2 = tetBary1 T u * (Q (β (S_of P).2.1)) 2 +
            tetBary2 T u * (Q (β (S_of P).2.2.1)) 2 + tetBary3 T u * (Q (β (S_of P).2.2.2)) 2 :=
          congrArg (fun v : R3 => v 2) hu_rec.symm
        have hsum_R0 : (Q (β (S_of P).2.1)) 0 + (Q (β (S_of P).2.1)) 1 +
            (Q (β (S_of P).2.1)) 2 = 1 := by
          dsimp [Q]; rw [(hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2]; exact h0s
        have hsum_R1 : (Q (β (S_of P).2.2.1)) 0 + (Q (β (S_of P).2.2.1)) 1 +
            (Q (β (S_of P).2.2.1)) 2 = 1 := by
          dsimp [Q]; rw [(hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2]; exact h1s
        have hsum_R2 : (Q (β (S_of P).2.2.2)) 0 + (Q (β (S_of P).2.2.2)) 1 +
            (Q (β (S_of P).2.2.2)) 2 = 1 := by
          dsimp [Q]; rw [(hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2]; exact h2s
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hu0_eq]
          linarith [mul_nonneg hc1 (hQ0 h00), mul_nonneg hc2 (hQ0 h10), mul_nonneg hc3 (hQ0 h20)]
        · rw [hu1_eq]
          linarith [mul_nonneg hc1 (hQ1 h01), mul_nonneg hc2 (hQ1 h11), mul_nonneg hc3 (hQ1 h21)]
        · rw [hu2_eq]
          linarith [mul_nonneg hc1 (hQ2 h02), mul_nonneg hc2 (hQ2 h12), mul_nonneg hc3 (hQ2 h22)]
        · unfold tetBary0 at hc0
          have hus : u 0 + u 1 + u 2 = tetBary1 T u + tetBary2 T u + tetBary3 T u := by
            calc u 0 + u 1 + u 2
                = tetBary1 T u * ((Q (β (S_of P).2.1)) 0 + (Q (β (S_of P).2.1)) 1 + (Q (β (S_of P).2.1)) 2) +
                  tetBary2 T u * ((Q (β (S_of P).2.2.1)) 0 + (Q (β (S_of P).2.2.1)) 1 + (Q (β (S_of P).2.2.1)) 2) +
                  tetBary3 T u * ((Q (β (S_of P).2.2.2)) 0 + (Q (β (S_of P).2.2.2)) 1 + (Q (β (S_of P).2.2.2)) 2) := by
                  rw [hu0_eq, hu1_eq, hu2_eq]; ring
              _ = tetBary1 T u + tetBary2 T u + tetBary3 T u := by
                  rw [hsum_R0, hsum_R1, hsum_R2]; ring
          linarith
    · intro H hH
      rcases List.mem_map.mp hH with ⟨P, hP, rfl⟩
      obtain ⟨hS1, hτ_eq, hD, hβ0, hβ1, hβ2, hAff'⟩ := hOrientProps P hP
      refine ⟨tetAffineMap (τ_of P) (S_of P), ?_⟩
      intro u hu
      rw [hτ_eq, hCone_cell hD] at hu
      rcases hu with ⟨_, hc1, hc2, hc3⟩
      let T : Tet3 := (0, Q (β (S_of P).2.1), Q (β (S_of P).2.2.1), Q (β (S_of P).2.2.2))
      let P'₀ := (S_of P).2.1
      let P'₁ := (S_of P).2.2.1
      let P'₂ := (S_of P).2.2.2
      have hAff_eval : tetAffineMap (τ_of P) (S_of P) u =
          tetBary1 T u • P'₀ + tetBary2 T u • P'₁ + tetBary3 T u • P'₂ := by
        rw [hτ_eq]
        change tetLinearPart T (S_of P) u + ((S_of P).1 - tetLinearPart T (S_of P) 0) = _
        rw [map_zero, hS1, sub_zero, add_zero]
        dsimp only [tetLinearPart, LinearMap.coe_mk, AddHom.coe_mk, tetBary1, tetBary2, tetBary3]
        have hT1 : T.1 = 0 := rfl
        rw [hT1, hS1, sub_zero, sub_zero, sub_zero, sub_zero]
      rw [hAff_eval]
      have hu_rec : tetBary1 T u • Q (β P'₀) + tetBary2 T u • Q (β P'₁) +
          tetBary3 T u • Q (β P'₂) = u := hCone_reconstruct hD u
      have hsum_R0 : (Q (β P'₀)) 0 + (Q (β P'₀)) 1 + (Q (β P'₀)) 2 = 1 := by
        dsimp [Q]; rw [(hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2]
        exact (hw_decomp hβ0).2.2.2.2
      have hsum_R1 : (Q (β P'₁)) 0 + (Q (β P'₁)) 1 + (Q (β P'₁)) 2 = 1 := by
        dsimp [Q]; rw [(hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2]
        exact (hw_decomp hβ1).2.2.2.2
      have hsum_R2 : (Q (β P'₂)) 0 + (Q (β P'₂)) 1 + (Q (β P'₂)) 2 = 1 := by
        dsimp [Q]; rw [(hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2]
        exact (hw_decomp hβ2).2.2.2.2
      have hus : u 0 + u 1 + u 2 = tetBary1 T u + tetBary2 T u + tetBary3 T u := by
        have hu0 : u 0 = tetBary1 T u * (Q (β P'₀)) 0 + tetBary2 T u * (Q (β P'₁)) 0 +
            tetBary3 T u * (Q (β P'₂)) 0 := congrArg (fun v : R3 => v 0) hu_rec.symm
        have hu1 : u 1 = tetBary1 T u * (Q (β P'₀)) 1 + tetBary2 T u * (Q (β P'₁)) 1 +
            tetBary3 T u * (Q (β P'₂)) 1 := congrArg (fun v : R3 => v 1) hu_rec.symm
        have hu2 : u 2 = tetBary1 T u * (Q (β P'₀)) 2 + tetBary2 T u * (Q (β P'₁)) 2 +
            tetBary3 T u * (Q (β P'₂)) 2 := congrArg (fun v : R3 => v 2) hu_rec.symm
        calc u 0 + u 1 + u 2
            = tetBary1 T u * ((Q (β P'₀)) 0 + (Q (β P'₀)) 1 + (Q (β P'₀)) 2) +
              tetBary2 T u * ((Q (β P'₁)) 0 + (Q (β P'₁)) 1 + (Q (β P'₁)) 2) +
              tetBary3 T u * ((Q (β P'₂)) 0 + (Q (β P'₂)) 1 + (Q (β P'₂)) 2) := by
              rw [hu0, hu1, hu2]; ring
          _ = tetBary1 T u + tetBary2 T u + tetBary3 T u := by
              rw [hsum_R0, hsum_R1, hsum_R2]; ring
      by_cases hs : u 0 + u 1 + u 2 = 0
      · have hb1_0 : tetBary1 T u = 0 := by linarith
        have hb2_0 : tetBary2 T u = 0 := by linarith
        have hb3_0 : tetBary3 T u = 0 := by linarith
        dsimp only [H_f]
        rw [if_pos hs, hb1_0, hb2_0, hb3_0]
        simp
      · have hs_nonneg : 0 ≤ u 0 + u 1 + u 2 := by linarith
        have hs_pos : 0 < u 0 + u 1 + u 2 := lt_of_le_of_ne hs_nonneg (Ne.symm hs)
        let s := u 0 + u 1 + u 2
        let μ₀ := s⁻¹ * tetBary1 T u
        let μ₁ := s⁻¹ * tetBary2 T u
        let μ₂ := s⁻¹ * tetBary3 T u
        have hμ0 : 0 ≤ μ₀ := mul_nonneg (inv_nonneg.mpr hs_nonneg) hc1
        have hμ1 : 0 ≤ μ₁ := mul_nonneg (inv_nonneg.mpr hs_nonneg) hc2
        have hμ2 : 0 ≤ μ₂ := mul_nonneg (inv_nonneg.mpr hs_nonneg) hc3
        have hμsum : μ₀ + μ₁ + μ₂ = 1 := by
          dsimp only [μ₀, μ₁, μ₂, s]
          rw [← mul_add, ← mul_add, ← hus]
          exact inv_mul_cancel₀ hs
        obtain ⟨hx_mem, hβ_eq⟩ := hAff' μ₀ μ₁ μ₂ hμ0 hμ1 hμ2 hμsum
        have hsum_v : s⁻¹ * u 0 + s⁻¹ * u 1 + s⁻¹ * u 2 = 1 := by
          dsimp only [s]; field_simp [hs]
        have hu_nonneg : 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 := by
          rcases hw_decomp hβ0 with ⟨_, h00, h01, h02, _⟩
          rcases hw_decomp hβ1 with ⟨_, h10, h11, h12, _⟩
          rcases hw_decomp hβ2 with ⟨_, h20, h21, h22, _⟩
          have hQ0 : ∀ {w : Fin N → ℝ}, 0 ≤ w f.1 → 0 ≤ (Q w) 0 := by
            intro w hw; dsimp [Q]; rwa [(hMk _ _ _).1]
          have hQ1 : ∀ {w : Fin N → ℝ}, 0 ≤ w f.2.1 → 0 ≤ (Q w) 1 := by
            intro w hw; dsimp [Q]; rwa [(hMk _ _ _).2.1]
          have hQ2 : ∀ {w : Fin N → ℝ}, 0 ≤ w f.2.2 → 0 ≤ (Q w) 2 := by
            intro w hw; dsimp [Q]; rwa [(hMk _ _ _).2.2]
          refine ⟨?_, ?_, ?_⟩
          · have : u 0 = tetBary1 T u * (Q (β P'₀)) 0 + tetBary2 T u * (Q (β P'₁)) 0 +
                tetBary3 T u * (Q (β P'₂)) 0 := congrArg (fun v : R3 => v 0) hu_rec.symm
            rw [this]; linarith [mul_nonneg hc1 (hQ0 h00), mul_nonneg hc2 (hQ0 h10), mul_nonneg hc3 (hQ0 h20)]
          · have : u 1 = tetBary1 T u * (Q (β P'₀)) 1 + tetBary2 T u * (Q (β P'₁)) 1 +
                tetBary3 T u * (Q (β P'₂)) 1 := congrArg (fun v : R3 => v 1) hu_rec.symm
            rw [this]; linarith [mul_nonneg hc1 (hQ1 h01), mul_nonneg hc2 (hQ1 h11), mul_nonneg hc3 (hQ1 h21)]
          · have : u 2 = tetBary1 T u * (Q (β P'₀)) 2 + tetBary2 T u * (Q (β P'₁)) 2 +
                tetBary3 T u * (Q (β P'₂)) 2 := congrArg (fun v : R3 => v 2) hu_rec.symm
            rw [this]; linarith [mul_nonneg hc1 (hQ2 h02), mul_nonneg hc2 (hQ2 h12), mul_nonneg hc3 (hQ2 h22)]
        have hw_eq : E_f (s⁻¹ * u 0) (s⁻¹ * u 1) (s⁻¹ * u 2) =
            μ₀ • β P'₀ + μ₁ • β P'₁ + μ₂ • β P'₂ := by
          refine hQ_inj
            (hEf_mem (mul_nonneg (inv_nonneg.mpr hs_nonneg) hu_nonneg.1)
              (mul_nonneg (inv_nonneg.mpr hs_nonneg) hu_nonneg.2.1)
              (mul_nonneg (inv_nonneg.mpr hs_nonneg) hu_nonneg.2.2) hsum_v)
            (hDelta_conv hβ0 hβ1 hβ2 hμ0 hμ1 hμ2 hμsum) ?_
          have h1 : Q (E_f (s⁻¹ * u 0) (s⁻¹ * u 1) (s⁻¹ * u 2)) = s⁻¹ • u := by
            rw [hQ_Ef]
            exact hExtR3 ((hMk _ _ _).1) ((hMk _ _ _).2.1) ((hMk _ _ _).2.2)
          have h2 : Q (μ₀ • β P'₀ + μ₁ • β P'₁ + μ₂ • β P'₂) = s⁻¹ • u := by
            rw [hQ_comb3]
            dsimp only [μ₀, μ₁, μ₂]
            rw [← smul_smul, ← smul_smul, ← smul_smul, ← smul_add, ← smul_add, hu_rec]
          exact h1.trans h2.symm
        dsimp only [H_f]
        rw [if_neg hs]
        change s • β_inv (E_f (s⁻¹ * u 0) (s⁻¹ * u 1) (s⁻¹ * u 2)) = _
        rw [hw_eq, ← hβ_eq, hLeft_β _ hx_mem]
        dsimp only [μ₀, μ₁, μ₂, P'₀, P'₁, P'₂]
        simp only [smul_add, smul_smul]
        rw [mul_inv_cancel_left₀ hs, mul_inv_cancel_left₀ hs, mul_inv_cancel_left₀ hs]
  have hSpec_f0 : ∀ (N : ℕ) (f₀ : Fin N × Fin N × Fin N)
      (Φ : ℝ × ℝ → (Fin N → ℝ))
      (ts : Fin 4 → List ℝ)
      (_hCard : (pbtcTriFinset f₀).card = 3)
      (_hts : IsPBTCValidPerimCuts N f₀ Φ ts)
      (_hPre : ∀ w ∈ zhSimplexCarrier N (pbtcTriFinset f₀),
        ∃ x ∈ closedCube3 1 \ openCube3 1,
          pbtcCupMap Φ f₀ ts x = w ∧ (x 2 = 1 → max (|x 0|) (|x 1|) = 1)),
      let β := pbtcCupMap Φ f₀ ts
      let Q := fun w : Fin N → ℝ => BraidClosure.mkR3 (w f₀.1) (w f₀.2.1) (w f₀.2.2)
      ∃ P_list : List (R3 × R3 × R3),
        (∀ P ∈ P_list,
          β P.1 ∈ zhSimplexCarrier N (pbtcTriFinset f₀) ∧
          β P.2.1 ∈ zhSimplexCarrier N (pbtcTriFinset f₀) ∧
          β P.2.2 ∈ zhSimplexCarrier N (pbtcTriFinset f₀) ∧
          det3Vec (Q (β P.1)) (Q (β P.2.1)) (Q (β P.2.2)) ≠ 0 ∧
          ∀ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 →
            μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2 ∈ closedCube3 1 \ openCube3 1 ∧
            β (μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2) = μ₀ • β P.1 + μ₁ • β P.2.1 + μ₂ • β P.2.2) ∧
        (∀ i j : Fin P_list.length, i ≠ j →
          let P_i := P_list[i.val]'i.isLt
          let P_j := P_list[j.val]'j.isLt
          ∀ μ₀ μ₁ μ₂ ν₀ ν₁ ν₂ : ℝ,
            0 < μ₀ → 0 < μ₁ → 0 < μ₂ → μ₀ + μ₁ + μ₂ = 1 →
            0 < ν₀ → 0 < ν₁ → 0 < ν₂ → ν₀ + ν₁ + ν₂ = 1 →
            μ₀ • P_i.1 + μ₁ • P_i.2.1 + μ₂ • P_i.2.2 ≠
              ν₀ • P_j.1 + ν₁ • P_j.2.1 + ν₂ • P_j.2.2) ∧
        (∀ w ∈ zhSimplexCarrier N (pbtcTriFinset f₀),
          ∃ P ∈ P_list, ∃ μ₀ μ₁ μ₂ : ℝ,
            0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
            w = μ₀ • β P.1 + μ₁ • β P.2.1 + μ₂ • β P.2.2) := by
    intro N f₀ Φ ts hCard hts hPre
    classical
    intro β Q
    let g₀ := pbtcTriFinset f₀
    let b₀ := pbtcCupBary3 f₀
    have hab : f₀.1 ≠ f₀.2.1 := by
      intro h
      have hsub : pbtcTriFinset f₀ = {f₀.2.1, f₀.2.2} := by ext x; simp [pbtcTriFinset, h]
      have hle : (pbtcTriFinset f₀).card ≤ 2 := hsub ▸ Finset.card_le_two
      omega
    have hac : f₀.1 ≠ f₀.2.2 := by
      intro h
      have hsub : pbtcTriFinset f₀ = {f₀.2.1, f₀.2.2} := by ext x; simp [pbtcTriFinset, h]
      have hle : (pbtcTriFinset f₀).card ≤ 2 := hsub ▸ Finset.card_le_two
      omega
    have hbc : f₀.2.1 ≠ f₀.2.2 := by
      intro h
      have hsub : pbtcTriFinset f₀ = {f₀.1, f₀.2.2} := by ext x; simp [pbtcTriFinset, h]
      have hle : (pbtcTriFinset f₀).card ≤ 2 := hsub ▸ Finset.card_le_two
      omega
    have hSingleNe : ∀ {c i : Fin N}, i ≠ c → (Pi.single c (1 : ℝ) : Fin N → ℝ) i = 0 :=
      fun h => Pi.single_eq_of_ne (M := fun _ => ℝ) h (1 : ℝ)
    have hSumSingle : ∀ (c : Fin N), ∑ i : Fin N, (Pi.single c (1 : ℝ) : Fin N → ℝ) i = 1 := by
      intro c
      rw [Finset.sum_eq_single c]
      · exact Pi.single_eq_same (M := fun _ => ℝ) c (1 : ℝ)
      · intro b _ hbc'; exact hSingleNe hbc'
      · intro hc; exact False.elim (hc (Finset.mem_univ c))
    have hMk : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x ∧
        (BraidClosure.mkR3 x y z) 1 = y ∧ (BraidClosure.mkR3 x y z) 2 = z := by
      intro x y z; simp [BraidClosure.mkR3]
    have hb₀_eval : b₀ f₀.1 = 1 / 3 ∧ b₀ f₀.2.1 = 1 / 3 ∧ b₀ f₀.2.2 = 1 / 3 := by
      dsimp only [b₀, pbtcCupBary3, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same,
        hSingleNe hab, hSingleNe hac, hSingleNe hab.symm, hSingleNe hbc,
        hSingleNe hac.symm, hSingleNe hbc.symm]
      exact ⟨by ring, by ring, by ring⟩
    have hb₀_mem : b₀ ∈ zhSimplexCarrier N g₀ := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [b₀, pbtcCupBary3, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        have hSingleNonneg : ∀ (c : Fin N), (0 : ℝ) ≤ (Pi.single c (1 : ℝ) : Fin N → ℝ) i := by
          intro c; by_cases h : i = c
          · rw [h, Pi.single_eq_same]; norm_num
          · rw [hSingleNe h]
        linarith [hSingleNonneg f₀.1, hSingleNonneg f₀.2.1, hSingleNonneg f₀.2.2]
      · dsimp only [b₀, pbtcCupBary3]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum,
          Finset.sum_add_distrib, hSumSingle]
        ring
      · intro i hi
        simp only [g₀, pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rcases hi with ⟨hi1, hi2, hi3⟩
        dsimp only [b₀, pbtcCupBary3, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        rw [hSingleNe hi1, hSingleNe hi2, hSingleNe hi3]; ring
    have hConv2 : ∀ {w₁ w₂ : Fin N → ℝ} {a b : ℝ},
        w₁ ∈ zhSimplexCarrier N g₀ → w₂ ∈ zhSimplexCarrier N g₀ →
        0 ≤ a → 0 ≤ b → a + b = 1 →
        a • w₁ + b • w₂ ∈ zhSimplexCarrier N g₀ := by
      intro w₁ w₂ a b hw1 hw2 ha hb hab_s
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [mul_nonneg ha (hw1.1 i), mul_nonneg hb (hw2.1 i)]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hw1.2.1, hw2.2.1, mul_one]
        exact hab_s
      · intro i hi
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hw1.2.2 i hi, hw2.2.2 i hi]; ring
    have hw_sum3 : ∀ {w : Fin N → ℝ}, w ∈ zhSimplexCarrier N g₀ →
        w f₀.1 + w f₀.2.1 + w f₀.2.2 = 1 ∧
        ∀ i : Fin N, w i =
          w f₀.1 * (Pi.single f₀.1 (1 : ℝ) : Fin N → ℝ) i +
            w f₀.2.1 * (Pi.single f₀.2.1 (1 : ℝ) : Fin N → ℝ) i +
            w f₀.2.2 * (Pi.single f₀.2.2 (1 : ℝ) : Fin N → ℝ) i := by
      intro w hw
      have hw_eq : ∀ i : Fin N, w i =
          w f₀.1 * (Pi.single f₀.1 (1 : ℝ) : Fin N → ℝ) i +
            w f₀.2.1 * (Pi.single f₀.2.1 (1 : ℝ) : Fin N → ℝ) i +
            w f₀.2.2 * (Pi.single f₀.2.2 (1 : ℝ) : Fin N → ℝ) i := by
        intro i
        by_cases h1 : i = f₀.1
        · subst h1; rw [Pi.single_eq_same, hSingleNe hab, hSingleNe hac]; ring
        · by_cases h2 : i = f₀.2.1
          · subst h2; rw [hSingleNe hab.symm, Pi.single_eq_same, hSingleNe hbc]; ring
          · by_cases h3 : i = f₀.2.2
            · subst h3; rw [hSingleNe hac.symm, hSingleNe hbc.symm, Pi.single_eq_same]; ring
            · have hi : i ∉ g₀ := by simp [g₀, pbtcTriFinset, h1, h2, h3]
              rw [hw.2.2 i hi, hSingleNe h1, hSingleNe h2, hSingleNe h3]; ring
      have hsum : w f₀.1 + w f₀.2.1 + w f₀.2.2 = 1 := by
        have h1 := hw.2.1
        have hfn : w = fun i => w f₀.1 * (Pi.single f₀.1 (1 : ℝ) : Fin N → ℝ) i +
            w f₀.2.1 * (Pi.single f₀.2.1 (1 : ℝ) : Fin N → ℝ) i +
            w f₀.2.2 * (Pi.single f₀.2.2 (1 : ℝ) : Fin N → ℝ) i :=
          funext hw_eq
        conv_lhs at h1 => rw [hfn]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSumSingle, mul_one] at h1
        exact h1
      exact ⟨hsum, hw_eq⟩
    have hExtR3 : ∀ {a b : R3}, a 0 = b 0 → a 1 = b 1 → a 2 = b 2 → a = b := by
      intro a b h0 h1 h2; ext k; fin_cases k; exact h0; exact h1; exact h2
    have hForall3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ k : Fin 3, P k := by
      intro P h0 h1 h2 k; fin_cases k; exact h0; exact h1; exact h2
    have hFin4_cases : ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
      intro s; fin_cases s <;> simp
    have hFin3_cases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by
      intro k; fin_cases k <;> simp
    have hList_lt : ∀ {L : List ℝ},
        (∀ k : ℕ, ∀ hk : k + 1 < L.length, L[k]'(Nat.lt_of_succ_lt hk) < L[k + 1]'hk) →
        ∀ {i j : ℕ} (hi : i < j) (hj : j < L.length), L[i]'(Nat.lt_trans hi hj) < L[j]'hj := by
      intro L hAdj i j
      induction j with
      | zero => intro hi; omega
      | succ m ih =>
        intro hi hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | rfl
        · exact lt_trans (ih him (Nat.lt_of_succ_lt hj)) (hAdj m hj)
        · exact hAdj i hj
    have hList_le : ∀ {L : List ℝ},
        (∀ k : ℕ, ∀ hk : k + 1 < L.length, L[k]'(Nat.lt_of_succ_lt hk) < L[k + 1]'hk) →
        ∀ {i j : ℕ} (hij : i ≤ j) (hj : j < L.length), L[i]'(Nat.lt_of_le_of_lt hij hj) ≤ L[j]'hj := by
      intro L hAdj i j hij hj
      rcases Nat.lt_or_eq_of_le hij with hlt | rfl
      · exact le_of_lt (hList_lt hAdj hlt hj)
      · exact le_rfl
    have hList_disj : ∀ {L : List ℝ},
        (∀ k : ℕ, ∀ hk : k + 1 < L.length, L[k]'(Nat.lt_of_succ_lt hk) < L[k + 1]'hk) →
        ∀ {k₁ k₂ : ℕ} (hk1 : k₁ + 1 < L.length) (hk2 : k₂ + 1 < L.length) {t : ℝ},
          L[k₁]'(Nat.lt_of_succ_lt hk1) < t → t < L[k₁ + 1]'hk1 →
          L[k₂]'(Nat.lt_of_succ_lt hk2) < t → t < L[k₂ + 1]'hk2 → k₁ = k₂ := by
      intro L hAdj k₁ k₂ hk1 hk2 t h1a h1b h2a h2b
      rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
      · have hle := hList_le hAdj (Nat.succ_le_of_lt hlt) (Nat.lt_of_succ_lt hk2)
        linarith
      · exact heq
      · have hle := hList_le hAdj (Nat.succ_le_of_lt hgt) (Nat.lt_of_succ_lt hk1)
        linarith
    have hList_cover : ∀ (L : List ℝ) (hLen : 2 ≤ L.length),
        (∀ k : ℕ, ∀ hk : k + 1 < L.length, L[k]'(Nat.lt_of_succ_lt hk) < L[k + 1]'hk) →
        ∀ {t : ℝ}, L[0]'(by omega) ≤ t → t ≤ L[L.length - 1]'(by omega) →
          ∃ (k : ℕ) (hk : k + 1 < L.length), L[k]'(Nat.lt_of_succ_lt hk) ≤ t ∧ t ≤ L[k + 1]'hk := by
      intro L
      induction L with
      | nil => intro hLen; simp at hLen
      | cons a tail ih =>
        cases tail with
        | nil => intro hLen; simp at hLen
        | cons b rest =>
          intro hLen hAdj t ht_lo ht_hi
          cases rest with
          | nil =>
            refine ⟨0, by simp, ht_lo, ?_⟩
            simpa using ht_hi
          | cons c rest' =>
            by_cases htb : t ≤ b
            · exact ⟨0, by simp, ht_lo, htb⟩
            · have hAdj' : ∀ k : ℕ, ∀ hk : k + 1 < (b :: c :: rest').length,
                  (b :: c :: rest')[k]'(Nat.lt_of_succ_lt hk) < (b :: c :: rest')[k + 1]'hk := by
                intro k hk
                exact hAdj (k + 1) (Nat.succ_lt_succ hk)
              obtain ⟨k', hk', hlo', hhi'⟩ :=
                ih (by simp) hAdj' (le_of_not_ge htb) (by simpa using ht_hi)
              exact ⟨k' + 1, Nat.succ_lt_succ hk', hlo', hhi'⟩
    have hSegEval : ∀ (s : Fin 4) (L : List ℝ) (hLen : 2 ≤ L.length)
        (hAdj : ∀ k : ℕ, ∀ hk : k + 1 < L.length, L[k]'(Nat.lt_of_succ_lt hk) < L[k + 1]'hk)
        (k : ℕ) (hk : k + 1 < L.length) (t z : ℝ),
        L[k]'(Nat.lt_of_succ_lt hk) ≤ t → t ≤ L[k + 1]'hk → z ∈ Set.Icc (-1 : ℝ) 1 →
        pbtcCupSegEval Φ f₀ s L t z =
          pbtcCupWallInterp b₀
            (Φ (pbtcCupPerimPt s (L[k]'(Nat.lt_of_succ_lt hk))))
            (Φ (pbtcCupPerimPt s (L[k + 1]'hk)))
            ((t - L[k]'(Nat.lt_of_succ_lt hk)) / (L[k + 1]'hk - L[k]'(Nat.lt_of_succ_lt hk)))
            ((1 + z) / 2) := by
      intro s L
      induction L with
      | nil => intro hLen; simp at hLen
      | cons u0 tail ih =>
        cases tail with
        | nil => intro hLen; simp at hLen
        | cons u1 rest =>
          intro hLen hAdj k hk t z ht1 ht2 hz
          cases k with
          | zero =>
            have htb : t ≤ u1 := by simpa using ht2
            dsimp only [pbtcCupSegEval]
            rw [if_pos (Or.inr htb)]
            rfl
          | succ k' =>
            have hrest_ne : rest ≠ [] := by
              intro hr; subst hr; simp at hk
            have hLen' : 2 ≤ (u1 :: rest).length := by
              cases rest with
              | nil => contradiction
              | cons _ _ => simp
            have hAdj' : ∀ j : ℕ, ∀ hj : j + 1 < (u1 :: rest).length,
                (u1 :: rest)[j]'(Nat.lt_of_succ_lt hj) < (u1 :: rest)[j + 1]'hj := by
              intro j hj
              exact hAdj (j + 1) (Nat.succ_lt_succ hj)
            dsimp only [pbtcCupSegEval]
            by_cases htb : t ≤ u1
            · rw [if_pos (Or.inr htb)]
              have hk'_zero : k' = 0 := by
                by_contra hne
                have hk'_pos : 0 < k' := Nat.pos_of_ne_zero hne
                have hlt : (u0 :: u1 :: rest)[1]'(by simp) <
                    (u0 :: u1 :: rest)[k' + 1]'(Nat.lt_of_succ_lt hk) :=
                  hList_lt hAdj (Nat.succ_lt_succ hk'_pos) (Nat.lt_of_succ_lt hk)
                have hb_eq : (u0 :: u1 :: rest)[1]'(by simp) = u1 := rfl
                rw [hb_eq] at hlt
                linarith
              subst hk'_zero
              have hb_le_t : u1 ≤ t := by simpa using ht1
              have ht_eq_b : t = u1 := le_antisymm htb hb_le_t
              rw [ht_eq_b]
              have hab_lt : u0 < u1 := hAdj 0 (by simp)
              have hdiv1 : (u1 - u0) / (u1 - u0) = 1 := div_self (sub_ne_zero.mpr (ne_of_gt hab_lt))
              have hdiv0 : (u1 - (u0 :: u1 :: rest)[1]'(by simp)) /
                  ((u0 :: u1 :: rest)[2]'hk - (u0 :: u1 :: rest)[1]'(by simp)) = 0 := by
                change (u1 - u1) / _ = 0
                rw [sub_self, zero_div]
              rw [hdiv1, hdiv0]
              let τ := (1 + z) / 2
              have hτ0 : 0 ≤ τ := by dsimp [τ]; linarith [hz.1]
              have hτ1 : τ ≤ 1 := by dsimp [τ]; linarith [hz.2]
              change pbtcCupWallInterp b₀ (Φ (pbtcCupPerimPt s u0)) (Φ (pbtcCupPerimPt s u1)) 1 τ =
                pbtcCupWallInterp b₀ (Φ (pbtcCupPerimPt s u1))
                  (Φ (pbtcCupPerimPt s ((u0 :: u1 :: rest)[2]'hk))) 0 τ
              dsimp only [pbtcCupWallInterp]
              rw [min_eq_right (by linarith : (1 + τ) / 2 ≤ 1),
                min_eq_left (by linarith : (0 : ℝ) ≤ (0 + τ) / 2)]
              module
            · rw [if_neg (by rintro (hr | hle); exact hrest_ne hr; exact htb hle)]
              have hk' : k' + 1 < (u1 :: rest).length := by
                simp only [List.length_cons] at hk ⊢; omega
              exact ih hLen' hAdj' k' hk' t z ht1 ht2 hz
    have hSeg_neg1 : ∀ (s : Fin 4) {z : ℝ}, z ∈ Set.Icc (-1 : ℝ) 1 →
        pbtcCupSegEval Φ f₀ s (ts s) (-1) z =
          ((1 - (1 + z) / 2) / 2) • b₀ +
          ((1 + (1 + z) / 2) / 2) • Φ (pbtcCupPerimPt s (-1)) := by
      intro s z hz
      have hLen := (hts s).1
      have h0_lt : 0 < (ts s).length := by omega
      have h1_lt : 1 < (ts s).length := by omega
      have h0_eq : (ts s)[0]'h0_lt = -1 := (hts s).2.1 h0_lt
      have h01_lt : (ts s)[0]'h0_lt < (ts s)[1]'h1_lt := (hts s).2.2.2.1 0 h1_lt
      have hlo : (ts s)[0]'h0_lt ≤ -1 := by linarith
      have hhi : (-1 : ℝ) ≤ (ts s)[1]'h1_lt := by linarith
      rw [hSegEval s (ts s) hLen (hts s).2.2.2.1 0 h1_lt (-1) z hlo hhi hz]
      simp only [Nat.zero_add, h0_eq, sub_self, zero_div]
      let τ := (1 + z) / 2
      have hτ0 : 0 ≤ τ := by dsimp [τ]; linarith [hz.1]
      dsimp only [pbtcCupWallInterp]
      rw [min_eq_left (by change (0 : ℝ) ≤ (0 + τ) / 2; linarith)]
      module
    have hSeg_pos1 : ∀ (s : Fin 4) {z : ℝ}, z ∈ Set.Icc (-1 : ℝ) 1 →
        pbtcCupSegEval Φ f₀ s (ts s) 1 z =
          ((1 - (1 + z) / 2) / 2) • b₀ +
          ((1 + (1 + z) / 2) / 2) • Φ (pbtcCupPerimPt s 1) := by
      intro s z hz
      have hLen := (hts s).1
      let kL := (ts s).length - 2
      have hkL1 : kL + 1 = (ts s).length - 1 := by omega
      have hkL_lt : kL + 1 < (ts s).length := by omega
      have hL_lt : (ts s).length - 1 < (ts s).length := by omega
      have hlast_eq : (ts s)[kL + 1]'hkL_lt = 1 := by
        have := (hts s).2.2.1 hL_lt
        simpa [hkL1] using this
      have hkL_adj : (ts s)[kL]'(Nat.lt_of_succ_lt hkL_lt) < (ts s)[kL + 1]'hkL_lt :=
        (hts s).2.2.2.1 kL hkL_lt
      have hlo : (ts s)[kL]'(Nat.lt_of_succ_lt hkL_lt) ≤ 1 := by linarith
      have hhi : (1 : ℝ) ≤ (ts s)[kL + 1]'hkL_lt := by linarith
      rw [hSegEval s (ts s) hLen (hts s).2.2.2.1 kL hkL_lt 1 z hlo hhi hz]
      rw [hlast_eq, div_self (sub_ne_zero.mpr (ne_of_gt (by linarith : (ts s)[kL]'(Nat.lt_of_succ_lt hkL_lt) < 1)))]
      let τ := (1 + z) / 2
      have hτ1 : τ ≤ 1 := by dsimp [τ]; linarith [hz.2]
      dsimp only [pbtcCupWallInterp]
      rw [min_eq_right (by change (1 + τ) / 2 ≤ 1; linarith)]
      module
    have hPerim_cases : ∀ r : ℝ,
        pbtcCupPerimPt 0 r = (1, r) ∧
        pbtcCupPerimPt 1 r = (-r, 1) ∧
        pbtcCupPerimPt 2 r = (-1, -r) ∧
        pbtcCupPerimPt 3 r = (r, -1) := fun _ => ⟨rfl, rfl, rfl, rfl⟩
    have hPerim_aff : ∀ (s : Fin 4) (t₀ t₁ α : ℝ),
        (1 - α) • pbtcCupPerimPt s t₀ + α • pbtcCupPerimPt s t₁ =
          pbtcCupPerimPt s ((1 - α) * t₀ + α * t₁) := by
      intro s t₀ t₁ α
      fin_cases s <;> (ext <;> simp [pbtcCupPerimPt] <;> ring)
    have hPerim_norm : ∀ (s : Fin 4) {t : ℝ}, t ∈ Set.Icc (-1 : ℝ) 1 →
        pbtcCupPerimPt s t ∈ closedSquare2 1 ∧
        max (|(pbtcCupPerimPt s t).1|) (|(pbtcCupPerimPt s t).2|) = 1 := by
      intro s t ht
      have htabs : |t| ≤ 1 := abs_le.mpr ht
      fin_cases s <;>
      · dsimp [pbtcCupPerimPt, closedSquare2]
        simp only [abs_one, abs_neg]
        exact ⟨⟨by linarith, by linarith⟩, by simp [htabs]⟩
    have hWall_eval : ∀ (s : Fin 4) (k : ℕ) (hk : k + 1 < (ts s).length)
        {α τ : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 → τ ∈ Set.Icc (0 : ℝ) 1 →
        let t₀ := (ts s)[k]'(Nat.lt_of_succ_lt hk)
        let t₁ := (ts s)[k + 1]'hk
        let p₀ := pbtcCupPerimPt s t₀
        let p₁ := pbtcCupPerimPt s t₁
        let p := (1 - α) • p₀ + α • p₁
        let z := 2 * τ - 1
        let x := BraidClosure.mkR3 p.1 p.2 z
        x ∈ closedCube3 1 \ openCube3 1 ∧
        β x = pbtcCupWallInterp b₀ (Φ p₀) (Φ p₁) α τ := by
      intro s k hk α τ hα hτ t₀ t₁ p₀ p₁ p z x
      have hLen := (hts s).1
      have h0_lt : 0 < (ts s).length := by omega
      have hL_lt : (ts s).length - 1 < (ts s).length := by omega
      have ht0_ge : -1 ≤ t₀ := by
        have h0 := (hts s).2.1 h0_lt
        have hle := hList_le (hts s).2.2.2.1 (Nat.zero_le k) (Nat.lt_of_succ_lt hk)
        linarith
      have ht1_le : t₁ ≤ 1 := by
        have hL := (hts s).2.2.1 hL_lt
        have hle := hList_le (hts s).2.2.2.1 (by omega : k + 1 ≤ (ts s).length - 1) hL_lt
        linarith
      have ht01 : t₀ < t₁ := (hts s).2.2.2.1 k hk
      let t := (1 - α) * t₀ + α * t₁
      have ht_lo : t₀ ≤ t := by dsimp [t]; nlinarith [hα.1, hα.2]
      have ht_hi : t ≤ t₁ := by dsimp [t]; nlinarith [hα.1, hα.2]
      have ht_icc : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hp_eq : p = pbtcCupPerimPt s t := hPerim_aff s t₀ t₁ α
      obtain ⟨hp_sq, hp_max⟩ := hPerim_norm s ht_icc
      rw [← hp_eq] at hp_sq hp_max
      have hz_icc : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [z]; linarith [hτ.1], by dsimp [z]; linarith [hτ.2]⟩
      have hx_bdry : x ∈ closedCube3 1 \ openCube3 1 := by
        refine ⟨?_, ?_⟩
        · exact hForall3
            (by change |x 0| ≤ 1; dsimp [x]; rw [(hMk _ _ _).1]; exact hp_sq.1)
            (by change |x 1| ≤ 1; dsimp [x]; rw [(hMk _ _ _).2.1]; exact hp_sq.2)
            (by change |x 2| ≤ 1; dsimp [x]; rw [(hMk _ _ _).2.2]; exact abs_le.mpr hz_icc)
        · intro hopen
          have h0 := hopen 0; have h1 := hopen 1
          dsimp [x] at h0 h1
          rw [(hMk _ _ _).1] at h0; rw [(hMk _ _ _).2.1] at h1
          have hlt : max (|p.1|) (|p.2|) < 1 := max_lt h0 h1
          linarith
      refine ⟨hx_bdry, ?_⟩
      have hPhi_seg := ((hts s).2.2.2.2 k hk).1 α hα
      by_cases hz1 : z = 1
      · have hτ1 : τ = 1 := by dsimp [z] at hz1; linarith
        dsimp only [β, pbtcCupMap]
        have hx2 : x 2 = 1 := by dsimp [x]; rw [(hMk _ _ _).2.2]; exact hz1
        rw [if_pos hx2]
        have hxy : (x 0, x 1) = p := by
          ext <;> dsimp [x]
          · exact (hMk _ _ _).1
          · exact (hMk _ _ _).2.1
        rw [hxy, hPhi_seg, hτ1]
        dsimp only [pbtcCupWallInterp]
        rw [min_eq_left (by linarith [hα.2] : α ≤ (α + 1) / 2)]
        module
      · by_cases hzm1 : z = -1
        · have hτ0 : τ = 0 := by dsimp [z] at hzm1; linarith
          have hx2_ne1 : x 2 ≠ 1 := by dsimp [x]; rw [(hMk _ _ _).2.2, hzm1]; norm_num
          have hx2_m1 : x 2 = -1 := by dsimp [x]; rw [(hMk _ _ _).2.2]; exact hzm1
          dsimp only [β, pbtcCupMap]
          rw [if_neg hx2_ne1, if_pos hx2_m1]
          have hρ1 : max (|x 0|) (|x 1|) = 1 := by
            dsimp [x]; rw [(hMk _ _ _).1, (hMk _ _ _).2.1]; exact hp_max
          simp only [hρ1, one_ne_zero, ↓reduceIte, inv_one, one_mul]
          have hxy : (x 0, x 1) = p := by
            ext <;> dsimp [x]
            · exact (hMk _ _ _).1
            · exact (hMk _ _ _).2.1
          rw [hxy, hPhi_seg, hτ0]
          dsimp only [pbtcCupWallInterp, b₀]
          have hadd0 : (α + 0) / 2 = α / 2 := by ring
          rw [hadd0, min_eq_right (by linarith [hα.1] : α / 2 ≤ α)]
          module
        · have hx2_ne1 : x 2 ≠ 1 := by dsimp [x]; rw [(hMk _ _ _).2.2]; exact hz1
          have hx2_nem1 : x 2 ≠ -1 := by dsimp [x]; rw [(hMk _ _ _).2.2]; exact hzm1
          have hx2_eq : x 2 = z := by dsimp [x]; exact (hMk _ _ _).2.2
          have htau_eq : (1 + z) / 2 = τ := by dsimp [z]; ring
          have halpha_eq : (t - t₀) / (t₁ - t₀) = α := by
            have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht01)
            dsimp [t]; field_simp [hne]; ring
          have hAtNeg1 : t = -1 →
              pbtcCupWallInterp b₀ (Φ p₀) (Φ p₁) α τ =
                ((1 - τ) / 2) • b₀ + ((1 + τ) / 2) • Φ (pbtcCupPerimPt s (-1)) := by
            intro htm1
            have ht0_eq : t₀ = -1 := by dsimp [t] at htm1; nlinarith [hα.1, hα.2]
            have hα0 : α = 0 := by dsimp [t] at htm1; nlinarith [hα.1, hα.2]
            dsimp only [p₀]; rw [ht0_eq, hα0]
            dsimp only [pbtcCupWallInterp]
            rw [min_eq_left (by linarith [hτ.1] : (0 : ℝ) ≤ (0 + τ) / 2)]
            module
          have hAtPos1 : t = 1 →
              pbtcCupWallInterp b₀ (Φ p₀) (Φ p₁) α τ =
                ((1 - τ) / 2) • b₀ + ((1 + τ) / 2) • Φ (pbtcCupPerimPt s 1) := by
            intro htp1
            have ht1_eq : t₁ = 1 := by dsimp [t] at htp1; nlinarith [hα.1, hα.2]
            have hα1 : α = 1 := by dsimp [t] at htp1; nlinarith [hα.1, hα.2]
            dsimp only [p₁]; rw [ht1_eq, hα1]
            dsimp only [pbtcCupWallInterp]
            rw [min_eq_right (by linarith [hτ.2] : (1 + τ) / 2 ≤ 1)]
            module
          have hDirectSeg : pbtcCupSegEval Φ f₀ s (ts s) t z =
              pbtcCupWallInterp b₀ (Φ p₀) (Φ p₁) α τ := by
            rw [hSegEval s (ts s) hLen (hts s).2.2.2.1 k hk t z ht_lo ht_hi hz_icc,
              halpha_eq, htau_eq]
          dsimp only [β, pbtcCupMap]
          rw [if_neg hx2_ne1, if_neg hx2_nem1, hx2_eq]
          have hx0 : x 0 = (pbtcCupPerimPt s t).1 := by
            dsimp [x]; rw [hp_eq, (hMk _ _ _).1]
          have hx1 : x 1 = (pbtcCupPerimPt s t).2 := by
            dsimp [x]; rw [hp_eq, (hMk _ _ _).2.1]
          rcases hFin4_cases s with rfl | rfl | rfl | rfl
          · rw [(hPerim_cases t).1] at hx0 hx1
            dsimp only at hx0 hx1
            rw [if_pos hx0, hx1]
            exact hDirectSeg
          · rw [(hPerim_cases t).2.1] at hx0 hx1
            dsimp only at hx0 hx1
            by_cases htm1 : t = -1
            · have hx0_1 : x 0 = 1 := by linarith
              rw [if_pos hx0_1, hx1, hSeg_pos1 0 hz_icc, htau_eq, hAtNeg1 htm1,
                (hPerim_cases 1).1, (hPerim_cases (-1)).2.1]
              norm_num
            · have hx0_ne1 : x 0 ≠ 1 := by intro h; apply htm1; linarith
              rw [if_neg hx0_ne1, if_pos hx1, show -x 0 = t by linarith]
              exact hDirectSeg
          · rw [(hPerim_cases t).2.2.1] at hx0 hx1
            dsimp only at hx0 hx1
            have hx0_ne1 : x 0 ≠ 1 := by linarith
            by_cases htm1 : t = -1
            · have hx1_1 : x 1 = 1 := by linarith
              rw [if_neg hx0_ne1, if_pos hx1_1, show -x 0 = 1 by linarith,
                hSeg_pos1 1 hz_icc, htau_eq, hAtNeg1 htm1,
                (hPerim_cases 1).2.1, (hPerim_cases (-1)).2.2.1]
              norm_num
            · have hx1_ne1 : x 1 ≠ 1 := by intro h; apply htm1; linarith
              rw [if_neg hx0_ne1, if_neg hx1_ne1, if_pos hx0, show -x 1 = t by linarith]
              exact hDirectSeg
          · rw [(hPerim_cases t).2.2.2] at hx0 hx1
            dsimp only at hx0 hx1
            have hx1_ne1 : x 1 ≠ 1 := by linarith
            by_cases htp1 : t = 1
            · have hx0_1 : x 0 = 1 := by linarith
              rw [if_pos hx0_1, hx1, hSeg_neg1 0 hz_icc, htau_eq, hAtPos1 htp1,
                (hPerim_cases (-1)).1, (hPerim_cases 1).2.2.2]
            · have hx0_ne1 : x 0 ≠ 1 := by intro h; apply htp1; linarith
              by_cases htm1 : t = -1
              · have hx0_m1 : x 0 = -1 := by linarith
                rw [if_neg hx0_ne1, if_neg hx1_ne1, if_pos hx0_m1,
                  show -x 1 = 1 by linarith, hSeg_pos1 2 hz_icc, htau_eq, hAtNeg1 htm1,
                  (hPerim_cases 1).2.2.1, (hPerim_cases (-1)).2.2.2]
              · have hx0_nem1 : x 0 ≠ -1 := by intro h; apply htm1; linarith
                rw [if_neg hx0_ne1, if_neg hx1_ne1, if_neg hx0_nem1, hx0]
                exact hDirectSeg
    let F0Idx := Σ s : Fin 4, Fin ((ts s).length - 1) × Fin 3
    let idx_f0 : List F0Idx := (Finset.univ : Finset F0Idx).toList
    have hNodup_idx : idx_f0.Nodup := Finset.nodup_toList _
    have hMem_idx : ∀ q : F0Idx, q ∈ idx_f0 := fun q => Finset.mem_toList.mpr (Finset.mem_univ q)
    let O_bot : R3 := BraidClosure.mkR3 0 0 (-1)
    have hβ_Obot : β O_bot = b₀ := by
      dsimp only [β, pbtcCupMap, O_bot]
      rw [(hMk 0 0 (-1)).1, (hMk 0 0 (-1)).2.1, (hMk 0 0 (-1)).2.2]
      norm_num
      rfl
    let evalF0 : F0Idx → R3 × R3 × R3 := fun ⟨s, (k, kind)⟩ =>
      have hk_lt : k.val + 1 < (ts s).length := by
        have := (hts s).1; have := k.isLt; omega
      let p₀ := pbtcCupPerimPt s ((ts s)[k.val]'(Nat.lt_of_succ_lt hk_lt))
      let p₁ := pbtcCupPerimPt s ((ts s)[k.val + 1]'hk_lt)
      let S_lo := BraidClosure.mkR3 p₀.1 p₀.2 (-1)
      let E_lo := BraidClosure.mkR3 p₁.1 p₁.2 (-1)
      let E_hi := BraidClosure.mkR3 p₁.1 p₁.2 1
      let S_hi := BraidClosure.mkR3 p₀.1 p₀.2 1
      match kind.val with
      | 0 => (O_bot, E_lo, S_lo)
      | 1 => (S_lo, E_lo, E_hi)
      | _ => (S_lo, E_hi, S_hi)
    have hEval_cases : ∀ (s : Fin 4) (k : Fin ((ts s).length - 1)),
        have hk_lt : k.val + 1 < (ts s).length := by have := (hts s).1; have := k.isLt; omega
        let p₀ := pbtcCupPerimPt s ((ts s)[k.val]'(Nat.lt_of_succ_lt hk_lt))
        let p₁ := pbtcCupPerimPt s ((ts s)[k.val + 1]'hk_lt)
        let S_lo := BraidClosure.mkR3 p₀.1 p₀.2 (-1)
        let E_lo := BraidClosure.mkR3 p₁.1 p₁.2 (-1)
        let E_hi := BraidClosure.mkR3 p₁.1 p₁.2 1
        let S_hi := BraidClosure.mkR3 p₀.1 p₀.2 1
        evalF0 ⟨s, (k, 0)⟩ = (O_bot, E_lo, S_lo) ∧
        evalF0 ⟨s, (k, 1)⟩ = (S_lo, E_lo, E_hi) ∧
        evalF0 ⟨s, (k, 2)⟩ = (S_lo, E_hi, S_hi) := fun _ _ => ⟨rfl, rfl, rfl⟩
    let P_list : List (R3 × R3 × R3) := idx_f0.map evalF0
    have hClause1_q : ∀ q : F0Idx,
        let P := evalF0 q
        β P.1 ∈ zhSimplexCarrier N g₀ ∧
        β P.2.1 ∈ zhSimplexCarrier N g₀ ∧
        β P.2.2 ∈ zhSimplexCarrier N g₀ ∧
        det3Vec (Q (β P.1)) (Q (β P.2.1)) (Q (β P.2.2)) ≠ 0 ∧
        ∀ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 →
          μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2 ∈ closedCube3 1 \ openCube3 1 ∧
          β (μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2) = μ₀ • β P.1 + μ₁ • β P.2.1 + μ₂ • β P.2.2 := by
      rintro ⟨s, ⟨k, kind⟩⟩
      have hk_lt : k.val + 1 < (ts s).length := by have := (hts s).1; have := k.isLt; omega
      let t₀ := (ts s)[k.val]'(Nat.lt_of_succ_lt hk_lt)
      let t₁ := (ts s)[k.val + 1]'hk_lt
      let p₀ := pbtcCupPerimPt s t₀
      let p₁ := pbtcCupPerimPt s t₁
      let w₀ := Φ p₀
      let w₁ := Φ p₁
      let w0_hat := (1 / 2 : ℝ) • b₀ + (1 / 2 : ℝ) • w₀
      let w1_hat := (1 / 2 : ℝ) • b₀ + (1 / 2 : ℝ) • w₁
      rcases (hts s).2.2.2.2 k.val hk_lt with ⟨hPhi_seg, hw_ne, hw0_mem, hw1_mem, hv_zero⟩
      have hw0hat_mem : w0_hat ∈ zhSimplexCarrier N g₀ :=
        hConv2 hb₀_mem hw0_mem (by norm_num) (by norm_num) (by norm_num)
      have hw1hat_mem : w1_hat ∈ zhSimplexCarrier N g₀ :=
        hConv2 hb₀_mem hw1_mem (by norm_num) (by norm_num) (by norm_num)
      let S_lo := BraidClosure.mkR3 p₀.1 p₀.2 (-1)
      let E_lo := BraidClosure.mkR3 p₁.1 p₁.2 (-1)
      let E_hi := BraidClosure.mkR3 p₁.1 p₁.2 1
      let S_hi := BraidClosure.mkR3 p₀.1 p₀.2 1
      have hβ_Slo : β S_lo = w0_hat := by
        have h := (hWall_eval s k.val hk_lt (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
          (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)).2
        simp only [sub_zero, one_smul, zero_smul, add_zero, mul_zero, zero_sub] at h
        dsimp only [S_lo, p₀, t₀]
        rw [h]
        dsimp only [pbtcCupWallInterp, w0_hat, w₀, p₀, t₀]
        rw [min_eq_left (by norm_num : (0 : ℝ) ≤ (0 + 0) / 2)]
        module
      have hβ_Elo : β E_lo = w1_hat := by
        have h := (hWall_eval s k.val hk_lt (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
          (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)).2
        simp only [sub_self, zero_smul, one_smul, zero_add, mul_zero, zero_sub] at h
        dsimp only [E_lo, p₁, t₁]
        rw [h]
        dsimp only [pbtcCupWallInterp, w1_hat, w₁, p₁, t₁]
        rw [min_eq_right (by norm_num : (1 + (0 : ℝ)) / 2 ≤ 1)]
        module
      have hβ_Shi : β S_hi = w₀ := by
        have h := (hWall_eval s k.val hk_lt (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
          (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)).2
        have hz1 : 2 * (1 : ℝ) - 1 = 1 := by norm_num
        simp only [sub_zero, one_smul, zero_smul, add_zero, hz1] at h
        dsimp only [S_hi, p₀, t₀]
        rw [h]
        dsimp only [pbtcCupWallInterp, w₀, p₀, t₀]
        rw [min_eq_left (by norm_num : (0 : ℝ) ≤ (0 + 1) / 2)]
        module
      have hβ_Ehi : β E_hi = w₁ := by
        have h := (hWall_eval s k.val hk_lt (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
          (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)).2
        have hz1 : 2 * (1 : ℝ) - 1 = 1 := by norm_num
        simp only [sub_self, zero_smul, one_smul, zero_add, hz1] at h
        dsimp only [E_hi, p₁, t₁]
        rw [h]
        dsimp only [pbtcCupWallInterp, w₁, p₁, t₁]
        rw [min_eq_left (by norm_num : (1 : ℝ) ≤ (1 + 1) / 2)]
        module
      have hBaseDet_ne : det3Vec (Q b₀) (Q w₀) (Q w₁) ≠ 0 := by
        intro hdet0
        rcases hw_sum3 hw0_mem with ⟨hs0, hfn0⟩
        rcases hw_sum3 hw1_mem with ⟨hs1, hfn1⟩
        change w₀ f₀.1 + w₀ f₀.2.1 + w₀ f₀.2.2 = 1 at hs0
        change w₁ f₀.1 + w₁ f₀.2.1 + w₁ f₀.2.2 = 1 at hs1
        have hQb : (Q b₀) 0 = 1 / 3 ∧ (Q b₀) 1 = 1 / 3 ∧ (Q b₀) 2 = 1 / 3 := by
          dsimp [Q]
          rw [(hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2]
          exact hb₀_eval
        have hQw0 : (Q w₀) 0 = w₀ f₀.1 ∧ (Q w₀) 1 = w₀ f₀.2.1 ∧ (Q w₀) 2 = w₀ f₀.2.2 := by
          dsimp [Q]; exact ⟨(hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2⟩
        have hQw1 : (Q w₁) 0 = w₁ f₀.1 ∧ (Q w₁) 1 = w₁ f₀.2.1 ∧ (Q w₁) 2 = w₁ f₀.2.2 := by
          dsimp [Q]; exact ⟨(hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2⟩
        dsimp only [det3Vec] at hdet0
        rw [hQb.1, hQb.2.1, hQb.2.2, hQw0.1, hQw0.2.1, hQw0.2.2,
          hQw1.1, hQw1.2.1, hQw1.2.2] at hdet0
        rcases hv_zero with ⟨v, hv_mem, hv0, hv1⟩
        change w₀ v = 0 at hv0
        change w₁ v = 0 at hv1
        simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv_mem
        have hw_eq : w₀ = w₁ := by
          rcases hv_mem with rfl | rfl | rfl
          · have hw02 : w₀ f₀.2.2 = 1 - w₀ f₀.2.1 := by linarith
            have hw12 : w₁ f₀.2.2 = 1 - w₁ f₀.2.1 := by linarith
            rw [hv0, hv1, hw02, hw12] at hdet0
            have hlin : (1 / 3 : ℝ) * (w₀ f₀.2.1 - w₁ f₀.2.1) = 0 := by
              linarith [show (1 / 3 : ℝ) * (w₀ f₀.2.1 * (1 - w₁ f₀.2.1) - (1 - w₀ f₀.2.1) * w₁ f₀.2.1) -
                1 / 3 * (0 * (1 - w₁ f₀.2.1) - (1 - w₀ f₀.2.1) * 0) +
                1 / 3 * (0 * w₁ f₀.2.1 - w₀ f₀.2.1 * 0) = (1 / 3 : ℝ) * (w₀ f₀.2.1 - w₁ f₀.2.1) by ring]
            have heq1 : w₀ f₀.2.1 = w₁ f₀.2.1 := by linarith
            have heq2 : w₀ f₀.2.2 = w₁ f₀.2.2 := by linarith
            ext i; dsimp only [w₀, w₁, p₀, p₁, t₀, t₁] at hv0 hv1 heq1 heq2 ⊢
            rw [hfn0 i, hfn1 i, hv0, hv1, heq1, heq2]
          · have hw02 : w₀ f₀.2.2 = 1 - w₀ f₀.1 := by linarith
            have hw12 : w₁ f₀.2.2 = 1 - w₁ f₀.1 := by linarith
            rw [hv0, hv1, hw02, hw12] at hdet0
            have hlin : -(1 / 3 : ℝ) * (w₀ f₀.1 - w₁ f₀.1) = 0 := by
              linarith [show (1 / 3 : ℝ) * (0 * (1 - w₁ f₀.1) - (1 - w₀ f₀.1) * 0) -
                1 / 3 * (w₀ f₀.1 * (1 - w₁ f₀.1) - (1 - w₀ f₀.1) * w₁ f₀.1) +
                1 / 3 * (w₀ f₀.1 * 0 - 0 * w₁ f₀.1) = -(1 / 3 : ℝ) * (w₀ f₀.1 - w₁ f₀.1) by ring]
            have heq0 : w₀ f₀.1 = w₁ f₀.1 := by linarith
            have heq2 : w₀ f₀.2.2 = w₁ f₀.2.2 := by linarith
            ext i; dsimp only [w₀, w₁, p₀, p₁, t₀, t₁] at hv0 hv1 heq0 heq2 ⊢
            rw [hfn0 i, hfn1 i, hv0, hv1, heq0, heq2]
          · have hw01 : w₀ f₀.2.1 = 1 - w₀ f₀.1 := by linarith
            have hw11 : w₁ f₀.2.1 = 1 - w₁ f₀.1 := by linarith
            rw [hv0, hv1, hw01, hw11] at hdet0
            have hlin : (1 / 3 : ℝ) * (w₀ f₀.1 - w₁ f₀.1) = 0 := by
              linarith [show (1 / 3 : ℝ) * ((1 - w₀ f₀.1) * 0 - 0 * (1 - w₁ f₀.1)) -
                1 / 3 * (w₀ f₀.1 * 0 - 0 * w₁ f₀.1) +
                1 / 3 * (w₀ f₀.1 * (1 - w₁ f₀.1) - (1 - w₀ f₀.1) * w₁ f₀.1) =
                (1 / 3 : ℝ) * (w₀ f₀.1 - w₁ f₀.1) by ring]
            have heq0 : w₀ f₀.1 = w₁ f₀.1 := by linarith
            have heq1 : w₀ f₀.2.1 = w₁ f₀.2.1 := by linarith
            ext i; dsimp only [w₀, w₁, p₀, p₁, t₀, t₁] at hv0 hv1 heq0 heq1 ⊢
            rw [hfn0 i, hfn1 i, hv0, hv1, heq0, heq1]
        exact hw_ne hw_eq
      have hQ_hat0 : Q w0_hat = (1 / 2 : ℝ) • Q b₀ + (1 / 2 : ℝ) • Q w₀ := by
        ext i; fin_cases i <;> simp [Q, w0_hat, BraidClosure.mkR3]
      have hQ_hat1 : Q w1_hat = (1 / 2 : ℝ) • Q b₀ + (1 / 2 : ℝ) • Q w₁ := by
        ext i; fin_cases i <;> simp [Q, w1_hat, BraidClosure.mkR3]
      have ht0_icc : t₀ ∈ Set.Icc (-1 : ℝ) 1 := by
        have h0_lt : 0 < (ts s).length := by omega
        have hL_lt : (ts s).length - 1 < (ts s).length := by omega
        exact ⟨by linarith [(hts s).2.1 h0_lt, hList_le (hts s).2.2.2.1 (Nat.zero_le k.val) (Nat.lt_of_succ_lt hk_lt)],
          by linarith [(hts s).2.2.1 hL_lt, hList_le (hts s).2.2.2.1 (by omega : k.val ≤ (ts s).length - 1) hL_lt]⟩
      have ht1_icc : t₁ ∈ Set.Icc (-1 : ℝ) 1 := by
        have h0_lt : 0 < (ts s).length := by omega
        have hL_lt : (ts s).length - 1 < (ts s).length := by omega
        exact ⟨by linarith [(hts s).2.1 h0_lt, hList_le (hts s).2.2.2.1 (Nat.zero_le (k.val + 1)) hk_lt],
          by linarith [(hts s).2.2.1 hL_lt, hList_le (hts s).2.2.2.1 (by omega : k.val + 1 ≤ (ts s).length - 1) hL_lt]⟩
      rcases hFin3_cases kind with rfl | rfl | rfl
      · have hEval0 : evalF0 ⟨s, (k, 0)⟩ = (O_bot, E_lo, S_lo) := rfl
        dsimp only
        rw [hEval0]
        dsimp only
        rw [hβ_Obot, hβ_Elo, hβ_Slo]
        refine ⟨hb₀_mem, hw1hat_mem, hw0hat_mem, ?_, ?_⟩
        · rw [hQ_hat1, hQ_hat0]
          have hrel : det3Vec (Q b₀) ((1 / 2 : ℝ) • Q b₀ + (1 / 2 : ℝ) • Q w₁)
              ((1 / 2 : ℝ) • Q b₀ + (1 / 2 : ℝ) • Q w₀) =
              -(1 / 4 : ℝ) * det3Vec (Q b₀) (Q w₀) (Q w₁) := by
            dsimp only [det3Vec]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hrel]
          exact mul_ne_zero (by norm_num) hBaseDet_ne
        · intro μ₀ μ₁ μ₂ h0 h1 h2 hsum
          let x_mu := μ₀ • O_bot + μ₁ • E_lo + μ₂ • S_lo
          have hx2 : x_mu 2 = -1 := by
            dsimp only [x_mu, O_bot, E_lo, S_lo]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.2]
            linarith
          obtain ⟨hp0_sq, _⟩ := hPerim_norm s ht0_icc
          obtain ⟨hp1_sq, _⟩ := hPerim_norm s ht1_icc
          have hx0_abs : |x_mu 0| ≤ 1 := by
            have hx0 : x_mu 0 = μ₁ * p₁.1 + μ₂ * p₀.1 := by
              dsimp only [x_mu, O_bot, E_lo, S_lo]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).1]; ring
            rw [hx0]
            calc |μ₁ * p₁.1 + μ₂ * p₀.1|
                ≤ |μ₁ * p₁.1| + |μ₂ * p₀.1| := abs_add_le _ _
              _ = μ₁ * |p₁.1| + μ₂ * |p₀.1| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
              _ ≤ μ₁ * 1 + μ₂ * 1 := add_le_add (mul_le_mul_of_nonneg_left hp1_sq.1 h1)
                  (mul_le_mul_of_nonneg_left hp0_sq.1 h2)
              _ ≤ 1 := by linarith
          have hx1_abs : |x_mu 1| ≤ 1 := by
            have hx1 : x_mu 1 = μ₁ * p₁.2 + μ₂ * p₀.2 := by
              dsimp only [x_mu, O_bot, E_lo, S_lo]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.1]; ring
            rw [hx1]
            calc |μ₁ * p₁.2 + μ₂ * p₀.2|
                ≤ |μ₁ * p₁.2| + |μ₂ * p₀.2| := abs_add_le _ _
              _ = μ₁ * |p₁.2| + μ₂ * |p₀.2| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
              _ ≤ μ₁ * 1 + μ₂ * 1 := add_le_add (mul_le_mul_of_nonneg_left hp1_sq.2 h1)
                  (mul_le_mul_of_nonneg_left hp0_sq.2 h2)
              _ ≤ 1 := by linarith
          have hx_bdry : x_mu ∈ closedCube3 1 \ openCube3 1 := by
            refine ⟨?_, fun hopen => ?_⟩
            · exact hForall3 hx0_abs hx1_abs (by change |x_mu 2| ≤ 1; rw [hx2]; norm_num)
            · have hlt := hopen 2; rw [hx2] at hlt; norm_num at hlt
          refine ⟨hx_bdry, ?_⟩
          change β x_mu = μ₀ • b₀ + μ₁ • w1_hat + μ₂ • w0_hat
          dsimp only [β, pbtcCupMap]
          rw [if_neg (by rw [hx2]; norm_num), if_pos hx2]
          by_cases hr : μ₁ + μ₂ = 0
          · have hm1 : μ₁ = 0 := by linarith
            have hm2 : μ₂ = 0 := by linarith
            have hm0 : μ₀ = 1 := by linarith
            have hx_O : x_mu = O_bot := by
              dsimp only [x_mu]; rw [hm0, hm1, hm2]; simp
            rw [hx_O, (hMk 0 0 (-1)).1, (hMk 0 0 (-1)).2.1, hm0, hm1, hm2]
            norm_num
            rfl
          · have hr_pos : 0 < μ₁ + μ₂ := lt_of_le_of_ne (by linarith) (Ne.symm hr)
            let r := μ₁ + μ₂
            let α := r⁻¹ * μ₁
            have h1mα : 1 - α = r⁻¹ * μ₂ := by dsimp [α, r]; field_simp [hr]; ring
            have hα_icc : α ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg (inv_nonneg.mpr (le_of_lt hr_pos)) h1,
               by dsimp [α, r]; rw [inv_mul_le_iff₀ hr_pos]; linarith⟩
            let q := (1 - α) • p₀ + α • p₁
            have hq_perim : q = pbtcCupPerimPt s ((1 - α) * t₀ + α * t₁) :=
              hPerim_aff s t₀ t₁ α
            have ht_avg_icc : (1 - α) * t₀ + α * t₁ ∈ Set.Icc (-1 : ℝ) 1 :=
              ⟨by nlinarith [ht0_icc.1, ht1_icc.1, hα_icc.1, hα_icc.2],
               by nlinarith [ht0_icc.2, ht1_icc.2, hα_icc.1, hα_icc.2]⟩
            have hq_max : max (|q.1|) (|q.2|) = 1 := by
              rw [hq_perim]; exact (hPerim_norm s ht_avg_icc).2
            have hr1 : r * (r⁻¹ * μ₁) = μ₁ := mul_inv_cancel_left₀ hr μ₁
            have hr2 : r * (r⁻¹ * μ₂) = μ₂ := mul_inv_cancel_left₀ hr μ₂
            have hx0_eq : x_mu 0 = r * q.1 := by
              dsimp only [x_mu, O_bot, E_lo, S_lo, q]
              rw [h1mα]; dsimp only [α]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).1,
                Prod.fst_add, Prod.smul_fst]
              rw [show r * (r⁻¹ * μ₂ * p₀.1 + r⁻¹ * μ₁ * p₁.1) =
                (r * (r⁻¹ * μ₂)) * p₀.1 + (r * (r⁻¹ * μ₁)) * p₁.1 by ring, hr1, hr2]
              ring
            have hx1_eq : x_mu 1 = r * q.2 := by
              dsimp only [x_mu, O_bot, E_lo, S_lo, q]
              rw [h1mα]; dsimp only [α]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.1,
                Prod.snd_add, Prod.smul_snd]
              rw [show r * (r⁻¹ * μ₂ * p₀.2 + r⁻¹ * μ₁ * p₁.2) =
                (r * (r⁻¹ * μ₂)) * p₀.2 + (r * (r⁻¹ * μ₁)) * p₁.2 by ring, hr1, hr2]
              ring
            have hρ_eq : max (|x_mu 0|) (|x_mu 1|) = r := by
              rw [hx0_eq, hx1_eq, abs_mul, abs_mul, abs_of_pos hr_pos,
                ← mul_max_of_nonneg _ _ (le_of_lt hr_pos), hq_max, mul_one]
            rw [hρ_eq, if_neg hr]
            have hsc : (r⁻¹ * x_mu 0, r⁻¹ * x_mu 1) = q := by
              rw [hx0_eq, hx1_eq, inv_mul_cancel_left₀ hr, inv_mul_cancel_left₀ hr]
            rw [hsc]
            dsimp only [q]
            rw [hPhi_seg α hα_icc, h1mα]
            dsimp only [α, w1_hat, w0_hat, b₀, w₁, w₀]
            have hμ0 : μ₀ = 1 - r := by dsimp [r]; linarith
            rw [hμ0]
            ext i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            calc (1 - r / 2) * b₀ i + r / 2 * (r⁻¹ * μ₂ * w₀ i + r⁻¹ * μ₁ * w₁ i)
                = (1 - r / 2) * b₀ i + (1 / 2) * (r * (r⁻¹ * μ₂)) * w₀ i +
                  (1 / 2) * (r * (r⁻¹ * μ₁)) * w₁ i := by ring
              _ = (1 - r) * b₀ i + μ₁ * (1 / 2 * b₀ i + 1 / 2 * w₁ i) +
                  μ₂ * (1 / 2 * b₀ i + 1 / 2 * w₀ i) := by
                  rw [hr1, hr2]; dsimp [r]; ring
      · have hEval1 : evalF0 ⟨s, (k, 1)⟩ = (S_lo, E_lo, E_hi) := rfl
        dsimp only
        rw [hEval1]
        dsimp only
        rw [hβ_Slo, hβ_Elo, hβ_Ehi]
        refine ⟨hw0hat_mem, hw1hat_mem, hw1_mem, ?_, ?_⟩
        · rw [hQ_hat0, hQ_hat1]
          have hrel : det3Vec ((1 / 2 : ℝ) • Q b₀ + (1 / 2 : ℝ) • Q w₀)
              ((1 / 2 : ℝ) • Q b₀ + (1 / 2 : ℝ) • Q w₁) (Q w₁) =
              -(1 / 4 : ℝ) * det3Vec (Q b₀) (Q w₀) (Q w₁) := by
            dsimp only [det3Vec]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hrel]
          exact mul_ne_zero (by norm_num) hBaseDet_ne
        · intro μ₀ μ₁ μ₂ h0 h1 h2 hsum
          let α := μ₁ + μ₂
          let τ := μ₂
          have hα_icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
          have hτ_icc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨h2, by dsimp [τ]; linarith⟩
          let p := (1 - α) • p₀ + α • p₁
          have hx_eq : μ₀ • S_lo + μ₁ • E_lo + μ₂ • E_hi = BraidClosure.mkR3 p.1 p.2 (2 * τ - 1) := by
            have h1mα : 1 - α = μ₀ := by dsimp [α]; linarith
            refine hExtR3 ?_ ?_ ?_
            · dsimp only [S_lo, E_lo, E_hi, p]; rw [h1mα]; dsimp only [α]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).1,
                Prod.fst_add, Prod.smul_fst]; ring
            · dsimp only [S_lo, E_lo, E_hi, p]; rw [h1mα]; dsimp only [α]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.1,
                Prod.snd_add, Prod.smul_snd]; ring
            · dsimp only [S_lo, E_lo, E_hi, τ]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.2]
              linarith
          rw [hx_eq]
          obtain ⟨hbdry, hβ_eq⟩ := hWall_eval s k.val hk_lt hα_icc hτ_icc
          refine ⟨hbdry, ?_⟩
          rw [hβ_eq]
          dsimp only [pbtcCupWallInterp, α, τ, w0_hat, w1_hat, w₀, w₁]
          rw [min_eq_right (by linarith : (μ₁ + μ₂ + μ₂) / 2 ≤ μ₁ + μ₂)]
          have hμ0 : μ₀ = 1 - μ₁ - μ₂ := by linarith
          rw [hμ0]
          module
      · have hEval2 : evalF0 ⟨s, (k, 2)⟩ = (S_lo, E_hi, S_hi) := rfl
        dsimp only
        rw [hEval2]
        dsimp only
        rw [hβ_Slo, hβ_Ehi, hβ_Shi]
        refine ⟨hw0hat_mem, hw1_mem, hw0_mem, ?_, ?_⟩
        · rw [hQ_hat0]
          have hrel : det3Vec ((1 / 2 : ℝ) • Q b₀ + (1 / 2 : ℝ) • Q w₀) (Q w₁) (Q w₀) =
              -(1 / 2 : ℝ) * det3Vec (Q b₀) (Q w₀) (Q w₁) := by
            dsimp only [det3Vec]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hrel]
          exact mul_ne_zero (by norm_num) hBaseDet_ne
        · intro μ₀ μ₁ μ₂ h0 h1 h2 hsum
          let α := μ₁
          let τ := μ₁ + μ₂
          have hα_icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨h1, by dsimp [α]; linarith⟩
          have hτ_icc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
          let p := (1 - α) • p₀ + α • p₁
          have hx_eq : μ₀ • S_lo + μ₁ • E_hi + μ₂ • S_hi = BraidClosure.mkR3 p.1 p.2 (2 * τ - 1) := by
            have h1mα : 1 - α = μ₀ + μ₂ := by dsimp [α]; linarith
            refine hExtR3 ?_ ?_ ?_
            · dsimp only [S_lo, E_hi, S_hi, p]; rw [h1mα]; dsimp only [α]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).1,
                Prod.fst_add, Prod.smul_fst]; ring
            · dsimp only [S_lo, E_hi, S_hi, p]; rw [h1mα]; dsimp only [α]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.1,
                Prod.snd_add, Prod.smul_snd]; ring
            · dsimp only [S_lo, E_hi, S_hi, τ]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.2]
              linarith
          rw [hx_eq]
          obtain ⟨hbdry, hβ_eq⟩ := hWall_eval s k.val hk_lt hα_icc hτ_icc
          refine ⟨hbdry, ?_⟩
          rw [hβ_eq]
          dsimp only [pbtcCupWallInterp, α, τ, w0_hat, w₀, w₁]
          rw [min_eq_left (by linarith : μ₁ ≤ (μ₁ + (μ₁ + μ₂)) / 2)]
          have hμ0 : μ₀ = 1 - μ₁ - μ₂ := by linarith
          rw [hμ0]
          module
    refine ⟨P_list, ?_, ?_, ?_⟩
    · intro P hP
      rcases List.mem_map.mp hP with ⟨q, _, rfl⟩
      exact hClause1_q q
    · intro i j hij P_i P_j μ₀ μ₁ μ₂ ν₀ ν₁ ν₂ hμ0 hμ1 hμ2 hμsum hν0 hν1 hν2 hνsum hx_eq
      have hi_lt : i.val < idx_f0.length := by simpa [P_list] using i.isLt
      have hj_lt : j.val < idx_f0.length := by simpa [P_list] using j.isLt
      let q₁ := idx_f0[i.val]'hi_lt
      let q₂ := idx_f0[j.val]'hj_lt
      have hq_ne : q₁ ≠ q₂ := by
        intro hEq
        exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hNodup_idx).mp hEq))
      have hPi : P_i = evalF0 q₁ := by dsimp [P_i]; simp [P_list, q₁]
      have hPj : P_j = evalF0 q₂ := by dsimp [P_j]; simp [P_list, q₂]
      rw [hPi, hPj] at hx_eq
      rcases q₁ with ⟨s₁, ⟨k₁, kind₁⟩⟩
      rcases q₂ with ⟨s₂, ⟨k₂, kind₂⟩⟩
      have hZ_kind : ∀ (s : Fin 4) (k : Fin ((ts s).length - 1)) (kind : Fin 3)
          {a₀ a₁ a₂ : ℝ}, 0 < a₀ → 0 < a₁ → 0 < a₂ → a₀ + a₁ + a₂ = 1 →
          (kind.val = 0 ↔
            (a₀ • (evalF0 ⟨s, (k, kind)⟩).1 + a₁ • (evalF0 ⟨s, (k, kind)⟩).2.1 +
              a₂ • (evalF0 ⟨s, (k, kind)⟩).2.2) 2 = -1) := by
        intro s k kind a₀ a₁ a₂ ha0 ha1 ha2 hasum
        rcases hFin3_cases kind with rfl | rfl | rfl
        · rw [(hEval_cases s k).1]
          dsimp only [O_bot]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.2]
          exact ⟨fun _ => by linarith, fun _ => rfl⟩
        · rw [(hEval_cases s k).2.1]
          dsimp only
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.2]
          exact ⟨fun h => by norm_num at h, fun h => by exfalso; linarith⟩
        · rw [(hEval_cases s k).2.2]
          dsimp only
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.2]
          exact ⟨fun h => by norm_num at h, fun h => by exfalso; linarith⟩
      have hk0_iff : kind₁.val = 0 ↔ kind₂.val = 0 := by
        rw [hZ_kind s₁ k₁ kind₁ hμ0 hμ1 hμ2 hμsum,
            hZ_kind s₂ k₂ kind₂ hν0 hν1 hν2 hνsum, hx_eq]
      have hCutOpen : ∀ (s : Fin 4) (k : Fin ((ts s).length - 1)) {α : ℝ},
          0 < α → α < 1 →
          have hk_lt : k.val + 1 < (ts s).length := by have := (hts s).1; have := k.isLt; omega
          let t₀ := (ts s)[k.val]'(Nat.lt_of_succ_lt hk_lt)
          let t₁ := (ts s)[k.val + 1]'hk_lt
          let t := (1 - α) * t₀ + α * t₁
          t₀ < t ∧ t < t₁ ∧ |t| < 1 := by
        intro s k α hα0 hα1 hk_lt t₀ t₁ t
        have ht01 : t₀ < t₁ := (hts s).2.2.2.1 k.val hk_lt
        have h0_lt : 0 < (ts s).length := by omega
        have hL_lt : (ts s).length - 1 < (ts s).length := by omega
        have ht0_ge : -1 ≤ t₀ := by
          linarith [(hts s).2.1 h0_lt, hList_le (hts s).2.2.2.1 (Nat.zero_le k.val) (Nat.lt_of_succ_lt hk_lt)]
        have ht1_le : t₁ ≤ 1 := by
          linarith [(hts s).2.2.1 hL_lt, hList_le (hts s).2.2.2.1 (by omega : k.val + 1 ≤ (ts s).length - 1) hL_lt]
        have hlo : t₀ < t := by dsimp [t]; nlinarith
        have hhi : t < t₁ := by dsimp [t]; nlinarith
        exact ⟨hlo, hhi, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      have hPerim_inj : ∀ {s_a s_b : Fin 4} {r_a r_b t_a t_b : ℝ},
          0 < r_a → 0 < r_b → |t_a| < 1 → |t_b| < 1 →
          r_a • pbtcCupPerimPt s_a t_a = r_b • pbtcCupPerimPt s_b t_b →
          s_a = s_b ∧ r_a = r_b ∧ t_a = t_b := by
        intro s_a s_b r_a r_b t_a t_b hra hrb hta htb hEq
        have h1 := congrArg Prod.fst hEq
        have h2 := congrArg Prod.snd hEq
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
        rcases abs_lt.mp hta with ⟨hta_lo, hta_hi⟩
        rcases abs_lt.mp htb with ⟨htb_lo, htb_hi⟩
        have hsa_eq : s_a = s_b := by
          rcases hFin4_cases s_a with rfl | rfl | rfl | rfl <;>
          rcases hFin4_cases s_b with rfl | rfl | rfl | rfl <;>
          first
          | rfl
          | (exfalso
             simp only [(hPerim_cases _).1, (hPerim_cases _).2.1,
               (hPerim_cases _).2.2.1, (hPerim_cases _).2.2.2] at h1 h2
             nlinarith)
        subst hsa_eq
        refine ⟨rfl, ?_⟩
        rcases hFin4_cases s_a with rfl | rfl | rfl | rfl <;>
        · simp only [(hPerim_cases _).1, (hPerim_cases _).2.1,
            (hPerim_cases _).2.2.1, (hPerim_cases _).2.2.2] at h1 h2
          have hr_eq : r_a = r_b := by linarith
          subst hr_eq
          exact ⟨rfl, mul_left_cancel₀ (ne_of_gt hra) (by linarith)⟩
      by_cases hk1_0 : kind₁.val = 0
      · have hk2_0 : kind₂.val = 0 := hk0_iff.mp hk1_0
        have hkind_eq : kind₁ = kind₂ := Fin.ext (hk1_0.trans hk2_0.symm)
        have hk1_fin : kind₁ = 0 := Fin.ext hk1_0
        subst hkind_eq; subst hk1_fin
        have hk1_lt : k₁.val + 1 < (ts s₁).length := by have := (hts s₁).1; have := k₁.isLt; omega
        have hk2_lt : k₂.val + 1 < (ts s₂).length := by have := (hts s₂).1; have := k₂.isLt; omega
        let r₁ := μ₁ + μ₂
        let r₂ := ν₁ + ν₂
        have hr1_pos : 0 < r₁ := by dsimp [r₁]; linarith
        have hr2_pos : 0 < r₂ := by dsimp [r₂]; linarith
        let α₁ := r₁⁻¹ * μ₁
        let α₂ := r₂⁻¹ * ν₁
        have hα1_0 : 0 < α₁ := mul_pos (inv_pos.mpr hr1_pos) hμ1
        have hα1_1 : α₁ < 1 := by dsimp [α₁, r₁]; rw [inv_mul_lt_iff₀ hr1_pos]; linarith
        have hα2_0 : 0 < α₂ := mul_pos (inv_pos.mpr hr2_pos) hν1
        have hα2_1 : α₂ < 1 := by dsimp [α₂, r₂]; rw [inv_mul_lt_iff₀ hr2_pos]; linarith
        let t_a := (1 - α₁) * ((ts s₁)[k₁.val]'(Nat.lt_of_succ_lt hk1_lt)) + α₁ * ((ts s₁)[k₁.val + 1]'hk1_lt)
        let t_b := (1 - α₂) * ((ts s₂)[k₂.val]'(Nat.lt_of_succ_lt hk2_lt)) + α₂ * ((ts s₂)[k₂.val + 1]'hk2_lt)
        obtain ⟨hta_lo, hta_hi, hta_abs⟩ := hCutOpen s₁ k₁ hα1_0 hα1_1
        obtain ⟨htb_lo, htb_hi, htb_abs⟩ := hCutOpen s₂ k₂ hα2_0 hα2_1
        have h2d_eq : r₁ • pbtcCupPerimPt s₁ t_a = r₂ • pbtcCupPerimPt s₂ t_b := by
          rw [← hPerim_aff s₁ _ _ α₁, ← hPerim_aff s₂ _ _ α₂]
          have h1m1 : 1 - α₁ = r₁⁻¹ * μ₂ := by dsimp [α₁, r₁]; field_simp [ne_of_gt hr1_pos]; ring
          have h1m2 : 1 - α₂ = r₂⁻¹ * ν₂ := by dsimp [α₂, r₂]; field_simp [ne_of_gt hr2_pos]; ring
          have hr1_1 : r₁ * (r₁⁻¹ * μ₁) = μ₁ := mul_inv_cancel_left₀ (ne_of_gt hr1_pos) μ₁
          have hr1_2 : r₁ * (r₁⁻¹ * μ₂) = μ₂ := mul_inv_cancel_left₀ (ne_of_gt hr1_pos) μ₂
          have hr2_1 : r₂ * (r₂⁻¹ * ν₁) = ν₁ := mul_inv_cancel_left₀ (ne_of_gt hr2_pos) ν₁
          have hr2_2 : r₂ * (r₂⁻¹ * ν₂) = ν₂ := mul_inv_cancel_left₀ (ne_of_gt hr2_pos) ν₂
          rw [h1m1, h1m2]
          rw [(hEval_cases s₁ k₁).1, (hEval_cases s₂ k₂).1] at hx_eq
          have hx0 := congrArg (fun u : R3 => u 0) hx_eq
          have hx1 := congrArg (fun u : R3 => u 1) hx_eq
          dsimp only [O_bot, α₁, α₂] at hx0 hx1 ⊢
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            (hMk _ _ _).1, (hMk _ _ _).2.1] at hx0 hx1
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          · calc r₁ * (r₁⁻¹ * μ₂ * (pbtcCupPerimPt s₁ ((ts s₁)[k₁.val]'(Nat.lt_of_succ_lt hk1_lt))).1 +
                  r₁⁻¹ * μ₁ * (pbtcCupPerimPt s₁ ((ts s₁)[k₁.val + 1]'hk1_lt)).1)
                = (r₁ * (r₁⁻¹ * μ₂)) * (pbtcCupPerimPt s₁ ((ts s₁)[k₁.val]'(Nat.lt_of_succ_lt hk1_lt))).1 +
                  (r₁ * (r₁⁻¹ * μ₁)) * (pbtcCupPerimPt s₁ ((ts s₁)[k₁.val + 1]'hk1_lt)).1 := by ring
              _ = (r₂ * (r₂⁻¹ * ν₂)) * (pbtcCupPerimPt s₂ ((ts s₂)[k₂.val]'(Nat.lt_of_succ_lt hk2_lt))).1 +
                  (r₂ * (r₂⁻¹ * ν₁)) * (pbtcCupPerimPt s₂ ((ts s₂)[k₂.val + 1]'hk2_lt)).1 := by
                  rw [hr1_1, hr1_2, hr2_1, hr2_2]; linarith
              _ = r₂ * (r₂⁻¹ * ν₂ * (pbtcCupPerimPt s₂ ((ts s₂)[k₂.val]'(Nat.lt_of_succ_lt hk2_lt))).1 +
                  r₂⁻¹ * ν₁ * (pbtcCupPerimPt s₂ ((ts s₂)[k₂.val + 1]'hk2_lt)).1) := by ring
          · calc r₁ * (r₁⁻¹ * μ₂ * (pbtcCupPerimPt s₁ ((ts s₁)[k₁.val]'(Nat.lt_of_succ_lt hk1_lt))).2 +
                  r₁⁻¹ * μ₁ * (pbtcCupPerimPt s₁ ((ts s₁)[k₁.val + 1]'hk1_lt)).2)
                = (r₁ * (r₁⁻¹ * μ₂)) * (pbtcCupPerimPt s₁ ((ts s₁)[k₁.val]'(Nat.lt_of_succ_lt hk1_lt))).2 +
                  (r₁ * (r₁⁻¹ * μ₁)) * (pbtcCupPerimPt s₁ ((ts s₁)[k₁.val + 1]'hk1_lt)).2 := by ring
              _ = (r₂ * (r₂⁻¹ * ν₂)) * (pbtcCupPerimPt s₂ ((ts s₂)[k₂.val]'(Nat.lt_of_succ_lt hk2_lt))).2 +
                  (r₂ * (r₂⁻¹ * ν₁)) * (pbtcCupPerimPt s₂ ((ts s₂)[k₂.val + 1]'hk2_lt)).2 := by
                  rw [hr1_1, hr1_2, hr2_1, hr2_2]; linarith
              _ = r₂ * (r₂⁻¹ * ν₂ * (pbtcCupPerimPt s₂ ((ts s₂)[k₂.val]'(Nat.lt_of_succ_lt hk2_lt))).2 +
                  r₂⁻¹ * ν₁ * (pbtcCupPerimPt s₂ ((ts s₂)[k₂.val + 1]'hk2_lt)).2) := by ring
        obtain ⟨hs_eq, _, ht_eq⟩ := hPerim_inj hr1_pos hr2_pos hta_abs htb_abs h2d_eq
        subst hs_eq
        have hk_val_eq : k₁.val = k₂.val :=
          hList_disj (hts s₁).2.2.2.1 hk1_lt hk2_lt hta_lo hta_hi
            (by linarith) (by linarith)
        exact hq_ne (by congr 1; congr 1; exact Fin.ext hk_val_eq)
      · have hk2_ne0 : kind₂.val ≠ 0 := fun h => hk1_0 (hk0_iff.mpr h)
        have hWallParams : ∀ (s : Fin 4) (k : Fin ((ts s).length - 1)) (kind : Fin 3)
            {a₀ a₁ a₂ : ℝ}, kind.val ≠ 0 → 0 < a₀ → 0 < a₁ → 0 < a₂ → a₀ + a₁ + a₂ = 1 →
            have hk_lt : k.val + 1 < (ts s).length := by have := (hts s).1; have := k.isLt; omega
            let P := evalF0 ⟨s, (k, kind)⟩
            let x := a₀ • P.1 + a₁ • P.2.1 + a₂ • P.2.2
            ∃ α τ : ℝ, 0 < α ∧ α < 1 ∧
              ((kind.val = 1 ∧ τ < α) ∨ (kind.val = 2 ∧ α < τ)) ∧
              (x 0, x 1) = (1 : ℝ) • pbtcCupPerimPt s
                ((1 - α) * ((ts s)[k.val]'(Nat.lt_of_succ_lt hk_lt)) +
                  α * ((ts s)[k.val + 1]'hk_lt)) ∧
              x 2 = 2 * τ - 1 := by
          intro s k kind a₀ a₁ a₂ hkne ha0 ha1 ha2 hasum hk_lt
          rcases hFin3_cases kind with rfl | rfl | rfl
          · exact False.elim (hkne rfl)
          · dsimp only
            rw [(hEval_cases s k).2.1]
            dsimp only
            refine ⟨a₁ + a₂, a₂, by linarith, by linarith, Or.inl ⟨rfl, by linarith⟩, ?_, ?_⟩
            · rw [one_smul, ← hPerim_aff]
              have h1m : 1 - (a₁ + a₂) = a₀ := by linarith
              rw [h1m]
              ext
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).1,
                  Prod.fst_add, Prod.smul_fst]; ring
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.1,
                  Prod.snd_add, Prod.smul_snd]; ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.2]
              linarith
          · dsimp only
            rw [(hEval_cases s k).2.2]
            dsimp only
            refine ⟨a₁, a₁ + a₂, ha1, by linarith, Or.inr ⟨rfl, by linarith⟩, ?_, ?_⟩
            · rw [one_smul, ← hPerim_aff]
              have h1m : 1 - a₁ = a₀ + a₂ := by linarith
              rw [h1m]
              ext
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).1,
                  Prod.fst_add, Prod.smul_fst]; ring
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.1,
                  Prod.snd_add, Prod.smul_snd]; ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.2]
              linarith
        obtain ⟨α₁, τ₁, hα1_0, hα1_1, hord₁, hxy₁, hz₁⟩ :=
          hWallParams s₁ k₁ kind₁ hk1_0 hμ0 hμ1 hμ2 hμsum
        obtain ⟨α₂, τ₂, hα2_0, hα2_1, hord₂, hxy₂, hz₂⟩ :=
          hWallParams s₂ k₂ kind₂ hk2_ne0 hν0 hν1 hν2 hνsum
        have hk1_lt : k₁.val + 1 < (ts s₁).length := by have := (hts s₁).1; have := k₁.isLt; omega
        have hk2_lt : k₂.val + 1 < (ts s₂).length := by have := (hts s₂).1; have := k₂.isLt; omega
        obtain ⟨hta_lo, hta_hi, hta_abs⟩ := hCutOpen s₁ k₁ hα1_0 hα1_1
        obtain ⟨htb_lo, htb_hi, htb_abs⟩ := hCutOpen s₂ k₂ hα2_0 hα2_1
        have hxy_eq : (1 : ℝ) • pbtcCupPerimPt s₁
            ((1 - α₁) * ((ts s₁)[k₁.val]'(Nat.lt_of_succ_lt hk1_lt)) + α₁ * ((ts s₁)[k₁.val + 1]'hk1_lt)) =
            (1 : ℝ) • pbtcCupPerimPt s₂
            ((1 - α₂) * ((ts s₂)[k₂.val]'(Nat.lt_of_succ_lt hk2_lt)) + α₂ * ((ts s₂)[k₂.val + 1]'hk2_lt)) := by
          rw [← hxy₁, ← hxy₂, hx_eq]
        obtain ⟨hs_eq, _, ht_eq⟩ :=
          hPerim_inj zero_lt_one zero_lt_one hta_abs htb_abs hxy_eq
        subst hs_eq
        have hk_val_eq : k₁.val = k₂.val :=
          hList_disj (hts s₁).2.2.2.1 hk1_lt hk2_lt hta_lo hta_hi
            (by linarith) (by linarith)
        have hk_eq : k₁ = k₂ := Fin.ext hk_val_eq
        subst hk_eq
        have hα_eq : α₁ = α₂ := by
          have ht01 : (ts s₁)[k₁.val]'(Nat.lt_of_succ_lt hk1_lt) < (ts s₁)[k₁.val + 1]'hk1_lt :=
            (hts s₁).2.2.2.1 k₁.val hk1_lt
          nlinarith
        have hτ_eq : τ₁ = τ₂ := by
          have := congrArg (fun u : R3 => u 2) hx_eq
          linarith
        have hkind_val_eq : kind₁.val = kind₂.val := by
          rcases hord₁ with ⟨hk1_v, hlt1⟩ | ⟨hk1_v, hlt1⟩ <;>
          rcases hord₂ with ⟨hk2_v, hlt2⟩ | ⟨hk2_v, hlt2⟩
          · exact hk1_v.trans hk2_v.symm
          · linarith
          · linarith
          · exact hk1_v.trans hk2_v.symm
        exact hq_ne (by congr 1; congr 1; exact Fin.ext hkind_val_eq)
    · have hPerim_decomp : ∀ {q : ℝ × ℝ}, q ∈ closedSquare2 1 → max (|q.1|) (|q.2|) = 1 →
          ∃ (s : Fin 4) (k : Fin ((ts s).length - 1)) (α : ℝ),
            have hk_lt : k.val + 1 < (ts s).length := by have := (hts s).1; have := k.isLt; omega
            α ∈ Set.Icc (0 : ℝ) 1 ∧
            q = (1 - α) • pbtcCupPerimPt s ((ts s)[k.val]'(Nat.lt_of_succ_lt hk_lt)) +
                α • pbtcCupPerimPt s ((ts s)[k.val + 1]'hk_lt) := by
        intro q hq_sq hq_max
        have hex_st : ∃ (s : Fin 4) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 ∧ q = pbtcCupPerimPt s t := by
          rcases max_choice (|q.1|) (|q.2|) with hm1 | hm2
          · rw [hm1] at hq_max
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hq_max with hq1 | hq1
            · exact ⟨⟨0, by decide⟩, q.2, abs_le.mp hq_sq.2, by ext <;> simp [pbtcCupPerimPt, hq1]⟩
            · exact ⟨⟨2, by decide⟩, -q.2,
                ⟨by linarith [(abs_le.mp hq_sq.2).2], by linarith [(abs_le.mp hq_sq.2).1]⟩,
                by ext <;> simp [pbtcCupPerimPt, hq1]⟩
          · rw [hm2] at hq_max
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hq_max with hq2 | hq2
            · exact ⟨⟨1, by decide⟩, -q.1,
                ⟨by linarith [(abs_le.mp hq_sq.1).2], by linarith [(abs_le.mp hq_sq.1).1]⟩,
                by ext <;> simp [pbtcCupPerimPt, hq2]⟩
            · exact ⟨⟨3, by decide⟩, q.1, abs_le.mp hq_sq.1, by ext <;> simp [pbtcCupPerimPt, hq2]⟩
        obtain ⟨s, t, ht_icc, rfl⟩ := hex_st
        have hLen := (hts s).1
        have h0_lt : 0 < (ts s).length := by omega
        have hL_lt : (ts s).length - 1 < (ts s).length := by omega
        have hlo : (ts s)[0]'h0_lt ≤ t := by rw [(hts s).2.1 h0_lt]; exact ht_icc.1
        have hhi : t ≤ (ts s)[(ts s).length - 1]'hL_lt := by rw [(hts s).2.2.1 hL_lt]; exact ht_icc.2
        obtain ⟨k_val, hk_lt, hk_lo, hk_hi⟩ := hList_cover (ts s) hLen (hts s).2.2.2.1 hlo hhi
        let k_fin : Fin ((ts s).length - 1) := ⟨k_val, by omega⟩
        let t₀ := (ts s)[k_val]'(Nat.lt_of_succ_lt hk_lt)
        let t₁ := (ts s)[k_val + 1]'hk_lt
        have ht01 : t₀ < t₁ := (hts s).2.2.2.1 k_val hk_lt
        let α := (t - t₀) / (t₁ - t₀)
        have hα_icc : α ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        have ht_comb : (1 - α) * t₀ + α * t₁ = t := by
          dsimp [α]; field_simp [sub_ne_zero.mpr (ne_of_gt ht01)]; ring
        refine ⟨s, k_fin, α, hα_icc, ?_⟩
        rw [hPerim_aff, ht_comb]
      intro w hw
      obtain ⟨x, hx_bdry, hβx, htop_x⟩ := hPre w hw
      by_cases hx2_m1 : x 2 = -1
      · let ρ := max (|x 0|) (|x 1|)
        have hρ_nonneg : 0 ≤ ρ := le_trans (abs_nonneg _) (le_max_left _ _)
        have hρ_le1 : ρ ≤ 1 := max_le (hx_bdry.1 0) (hx_bdry.1 1)
        by_cases hρ0 : ρ = 0
        · have hx0_0 : x 0 = 0 := abs_eq_zero.mp (le_antisymm (by dsimp [ρ] at hρ0; linarith [le_max_left (|x 0|) (|x 1|)]) (abs_nonneg _))
          have hx1_0 : x 1 = 0 := abs_eq_zero.mp (le_antisymm (by dsimp [ρ] at hρ0; linarith [le_max_right (|x 0|) (|x 1|)]) (abs_nonneg _))
          have hx_O : x = O_bot := hExtR3
            (by rw [hx0_0]; exact ((hMk 0 0 (-1)).1).symm)
            (by rw [hx1_0]; exact ((hMk 0 0 (-1)).2.1).symm)
            (by rw [hx2_m1]; exact ((hMk 0 0 (-1)).2.2).symm)
          let k0 : Fin ((ts 0).length - 1) := ⟨0, by have := (hts 0).1; omega⟩
          let q0 : F0Idx := ⟨0, (k0, 0)⟩
          refine ⟨evalF0 q0, List.mem_map_of_mem (hMem_idx q0), 1, 0, 0,
            by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
          rw [← hβx, hx_O]
          dsimp only [q0]
          rw [(hEval_cases 0 k0).1]
          dsimp only
          simp only [one_smul, zero_smul, add_zero]
          rfl
        · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nonneg (Ne.symm hρ0)
          let q : ℝ × ℝ := (ρ⁻¹ * x 0, ρ⁻¹ * x 1)
          have hq_max : max (|q.1|) (|q.2|) = 1 := by
            dsimp [q]
            rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hρ_pos),
              ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hρ_nonneg)]
            exact inv_mul_cancel₀ hρ0
          have hq_sq : q ∈ closedSquare2 1 :=
            ⟨le_trans (le_max_left _ _) (le_of_eq hq_max),
             le_trans (le_max_right _ _) (le_of_eq hq_max)⟩
          obtain ⟨s, k_fin, α, hα_icc, hq_eq⟩ := hPerim_decomp hq_sq hq_max
          let q_idx : F0Idx := ⟨s, (k_fin, 0)⟩
          let P := evalF0 q_idx
          obtain ⟨_, _, _, _, hAff_P⟩ := hClause1_q q_idx
          let μ₀ := 1 - ρ
          let μ₁ := ρ * α
          let μ₂ := ρ * (1 - α)
          have hμ0 : 0 ≤ μ₀ := by dsimp [μ₀]; linarith
          have hμ1 : 0 ≤ μ₁ := mul_nonneg hρ_nonneg hα_icc.1
          have hμ2 : 0 ≤ μ₂ := mul_nonneg hρ_nonneg (by linarith [hα_icc.2])
          have hμsum : μ₀ + μ₁ + μ₂ = 1 := by dsimp [μ₀, μ₁, μ₂]; ring
          have hx_comb : x = μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2 := by
            have hx0 : x 0 = ρ * q.1 := by dsimp [q]; rw [mul_inv_cancel_left₀ hρ0]
            have hx1 : x 1 = ρ * q.2 := by dsimp [q]; rw [mul_inv_cancel_left₀ hρ0]
            have hq1 := congrArg Prod.fst hq_eq
            have hq2 := congrArg Prod.snd hq_eq
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hq1 hq2
            dsimp only [P, q_idx]
            rw [(hEval_cases s k_fin).1]
            dsimp only [O_bot, μ₀, μ₁, μ₂]
            refine hExtR3 ?_ ?_ ?_
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).1]
              rw [hx0, hq1]; ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.1]
              rw [hx1, hq2]; ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.2]
              rw [hx2_m1]; linarith
          refine ⟨P, List.mem_map_of_mem (hMem_idx q_idx), μ₀, μ₁, μ₂, hμ0, hμ1, hμ2, hμsum, ?_⟩
          rw [← hβx, hx_comb]
          exact (hAff_P μ₀ μ₁ μ₂ hμ0 hμ1 hμ2 hμsum).2
      · have hmax_xy : max (|x 0|) (|x 1|) = 1 := by
          by_cases hx2_1 : x 2 = 1
          · exact htop_x hx2_1
          · have hx2_abs_lt : |x 2| < 1 := by
              rcases abs_le.mp (hx_bdry.1 2) with ⟨hlo, hhi⟩
              exact abs_lt.mpr ⟨lt_of_le_of_ne hlo (Ne.symm hx2_m1), lt_of_le_of_ne hhi hx2_1⟩
            have hle1 : max (|x 0|) (|x 1|) ≤ 1 := max_le (hx_bdry.1 0) (hx_bdry.1 1)
            by_contra hne1
            have hlt1 : max (|x 0|) (|x 1|) < 1 := lt_of_le_of_ne hle1 hne1
            exact hx_bdry.2 (hForall3
              (lt_of_le_of_lt (le_max_left _ _) hlt1)
              (lt_of_le_of_lt (le_max_right _ _) hlt1)
              hx2_abs_lt)
        have hxy_sq : (x 0, x 1) ∈ closedSquare2 1 := ⟨hx_bdry.1 0, hx_bdry.1 1⟩
        obtain ⟨s, k_fin, α, hα_icc, hxy_eq⟩ := hPerim_decomp hxy_sq hmax_xy
        let τ := (1 + x 2) / 2
        have hτ_icc : τ ∈ Set.Icc (0 : ℝ) 1 := by
          rcases abs_le.mp (hx_bdry.1 2) with ⟨hlo, hhi⟩
          exact ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
        have hx2_tau : x 2 = 2 * τ - 1 := by dsimp [τ]; ring
        have hxy1 := congrArg Prod.fst hxy_eq
        have hxy2 := congrArg Prod.snd hxy_eq
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hxy1 hxy2
        by_cases hτα : τ ≤ α
        · let q_idx : F0Idx := ⟨s, (k_fin, 1)⟩
          let P := evalF0 q_idx
          obtain ⟨_, _, _, _, hAff_P⟩ := hClause1_q q_idx
          let μ₀ := 1 - α
          let μ₁ := α - τ
          let μ₂ := τ
          have hμ0 : 0 ≤ μ₀ := by dsimp [μ₀]; linarith [hα_icc.2]
          have hμ1 : 0 ≤ μ₁ := by dsimp [μ₁]; linarith
          have hμ2 : 0 ≤ μ₂ := hτ_icc.1
          have hμsum : μ₀ + μ₁ + μ₂ = 1 := by dsimp [μ₀, μ₁, μ₂]; ring
          have hx_comb : x = μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2 := by
            dsimp only [P, q_idx]
            rw [(hEval_cases s k_fin).2.1]
            dsimp only [μ₀, μ₁, μ₂]
            refine hExtR3 ?_ ?_ ?_
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).1]
              rw [hxy1]; ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.1]
              rw [hxy2]; ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.2]
              rw [hx2_tau]; ring
          refine ⟨P, List.mem_map_of_mem (hMem_idx q_idx), μ₀, μ₁, μ₂, hμ0, hμ1, hμ2, hμsum, ?_⟩
          rw [← hβx, hx_comb]
          exact (hAff_P μ₀ μ₁ μ₂ hμ0 hμ1 hμ2 hμsum).2
        · let q_idx : F0Idx := ⟨s, (k_fin, 2)⟩
          let P := evalF0 q_idx
          obtain ⟨_, _, _, _, hAff_P⟩ := hClause1_q q_idx
          let μ₀ := 1 - τ
          let μ₁ := α
          let μ₂ := τ - α
          have hμ0 : 0 ≤ μ₀ := by dsimp [μ₀]; linarith [hτ_icc.2]
          have hμ1 : 0 ≤ μ₁ := hα_icc.1
          have hμ2 : 0 ≤ μ₂ := by dsimp [μ₂]; linarith
          have hμsum : μ₀ + μ₁ + μ₂ = 1 := by dsimp [μ₀, μ₁, μ₂]; ring
          have hx_comb : x = μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2 := by
            dsimp only [P, q_idx]
            rw [(hEval_cases s k_fin).2.2]
            dsimp only [μ₀, μ₁, μ₂]
            refine hExtR3 ?_ ?_ ?_
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).1]
              rw [hxy1]; ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.1]
              rw [hxy2]; ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.2]
              rw [hx2_tau]; ring
          refine ⟨P, List.mem_map_of_mem (hMem_idx q_idx), μ₀, μ₁, μ₂, hμ0, hμ1, hμ2, hμsum, ?_⟩
          rw [← hβx, hx_comb]
          exact (hAff_P μ₀ μ₁ μ₂ hμ0 hμ1 hμ2 hμsum).2
  have hSpec_rem : ∀ (N : ℕ) (f₀ f : Fin N × Fin N × Fin N)
      (tris_rem : List (Finset (Fin N)))
      (sqTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ : ℝ × ℝ → (Fin N → ℝ))
      (ts : Fin 4 → List ℝ)
      (_hCard_f : (pbtcTriFinset f).card = 3)
      (_hf_rem : pbtcTriFinset f ∈ tris_rem)
      (_hCard_rem : ∀ g ∈ tris_rem, g.card = 3)
      (_hSq : IsSquareTri2 sqTris)
      (_hCont_Φ : ContinuousOn Φ (closedSquare2 1))
      (_hInj_Φ : Set.InjOn Φ (closedSquare2 1))
      (_hImg_Φ : Φ '' (closedSquare2 1) = surf2Carrier N tris_rem)
      (_hAff_Φ : ∀ T ∈ sqTris,
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn Φ A (triHull2D T)) ∧
        (∃ g ∈ tris_rem, Φ '' (triHull2D T) ⊆ simplexCarrier N g)),
      let β := pbtcCupMap Φ f₀ ts
      let Q := fun w : Fin N → ℝ => BraidClosure.mkR3 (w f.1) (w f.2.1) (w f.2.2)
      ∃ P_list : List (R3 × R3 × R3),
        (∀ P ∈ P_list,
          β P.1 ∈ zhSimplexCarrier N (pbtcTriFinset f) ∧
          β P.2.1 ∈ zhSimplexCarrier N (pbtcTriFinset f) ∧
          β P.2.2 ∈ zhSimplexCarrier N (pbtcTriFinset f) ∧
          det3Vec (Q (β P.1)) (Q (β P.2.1)) (Q (β P.2.2)) ≠ 0 ∧
          ∀ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 →
            μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2 ∈ closedCube3 1 \ openCube3 1 ∧
            β (μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2) = μ₀ • β P.1 + μ₁ • β P.2.1 + μ₂ • β P.2.2) ∧
        (∀ i j : Fin P_list.length, i ≠ j →
          let P_i := P_list[i.val]'i.isLt
          let P_j := P_list[j.val]'j.isLt
          ∀ μ₀ μ₁ μ₂ ν₀ ν₁ ν₂ : ℝ,
            0 < μ₀ → 0 < μ₁ → 0 < μ₂ → μ₀ + μ₁ + μ₂ = 1 →
            0 < ν₀ → 0 < ν₁ → 0 < ν₂ → ν₀ + ν₁ + ν₂ = 1 →
            μ₀ • P_i.1 + μ₁ • P_i.2.1 + μ₂ • P_i.2.2 ≠
              ν₀ • P_j.1 + ν₁ • P_j.2.1 + ν₂ • P_j.2.2) ∧
        (∀ w ∈ zhSimplexCarrier N (pbtcTriFinset f),
          ∃ P ∈ P_list, ∃ μ₀ μ₁ μ₂ : ℝ,
            0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
            w = μ₀ • β P.1 + μ₁ • β P.2.1 + μ₂ • β P.2.2) := by
    intro N f₀ f tris_rem sqTris Φ ts hCard_f hf_rem hCard_rem hSq hCont_Φ hInj_Φ hImg_Φ hAff_Φ
    classical
    intro β Q
    let g_f := pbtcTriFinset f
    have hab : f.1 ≠ f.2.1 := by
      intro h
      have hsub : pbtcTriFinset f = {f.2.1, f.2.2} := by ext x; simp [pbtcTriFinset, h]
      have hle : (pbtcTriFinset f).card ≤ 2 := hsub ▸ Finset.card_le_two
      omega
    have hac : f.1 ≠ f.2.2 := by
      intro h
      have hsub : pbtcTriFinset f = {f.2.1, f.2.2} := by ext x; simp [pbtcTriFinset, h]
      have hle : (pbtcTriFinset f).card ≤ 2 := hsub ▸ Finset.card_le_two
      omega
    have hbc : f.2.1 ≠ f.2.2 := by
      intro h
      have hsub : pbtcTriFinset f = {f.1, f.2.2} := by ext x; simp [pbtcTriFinset, h]
      have hle : (pbtcTriFinset f).card ≤ 2 := hsub ▸ Finset.card_le_two
      omega
    have hSingleNe : ∀ {c i : Fin N}, i ≠ c → (Pi.single c (1 : ℝ) : Fin N → ℝ) i = 0 :=
      fun h => Pi.single_eq_of_ne (M := fun _ => ℝ) h (1 : ℝ)
    have hSumSingle : ∀ (c : Fin N), ∑ i : Fin N, (Pi.single c (1 : ℝ) : Fin N → ℝ) i = 1 := by
      intro c
      rw [Finset.sum_eq_single c]
      · exact Pi.single_eq_same (M := fun _ => ℝ) c (1 : ℝ)
      · intro b _ hbc'; exact hSingleNe hbc'
      · intro hc; exact False.elim (hc (Finset.mem_univ c))
    have hMk : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x ∧
        (BraidClosure.mkR3 x y z) 1 = y ∧ (BraidClosure.mkR3 x y z) 2 = z := by
      intro x y z; simp [BraidClosure.mkR3]
    have hw_sum3 : ∀ {w : Fin N → ℝ}, w ∈ simplexCarrier N g_f →
        w f.1 + w f.2.1 + w f.2.2 = 1 ∧
        ∀ i : Fin N, w i =
          (w f.1 * (Pi.single f.1 (1 : ℝ) : Fin N → ℝ) i +
            w f.2.1 * (Pi.single f.2.1 (1 : ℝ) : Fin N → ℝ) i +
            w f.2.2 * (Pi.single f.2.2 (1 : ℝ) : Fin N → ℝ) i) := by
      intro w hw
      have hw_eq : ∀ i : Fin N, w i =
          w f.1 * (Pi.single f.1 (1 : ℝ) : Fin N → ℝ) i +
            w f.2.1 * (Pi.single f.2.1 (1 : ℝ) : Fin N → ℝ) i +
            w f.2.2 * (Pi.single f.2.2 (1 : ℝ) : Fin N → ℝ) i := by
        intro i
        by_cases h1 : i = f.1
        · subst h1; rw [Pi.single_eq_same, hSingleNe hab, hSingleNe hac]; ring
        · by_cases h2 : i = f.2.1
          · subst h2; rw [hSingleNe hab.symm, Pi.single_eq_same, hSingleNe hbc]; ring
          · by_cases h3 : i = f.2.2
            · subst h3; rw [hSingleNe hac.symm, hSingleNe hbc.symm, Pi.single_eq_same]; ring
            · have hi : i ∉ g_f := by simp [g_f, pbtcTriFinset, h1, h2, h3]
              rw [hw.2.2 i hi, hSingleNe h1, hSingleNe h2, hSingleNe h3]; ring
      have hsum : w f.1 + w f.2.1 + w f.2.2 = 1 := by
        have h1 := hw.2.1
        have hfn : w = fun i => w f.1 * (Pi.single f.1 (1 : ℝ) : Fin N → ℝ) i +
            w f.2.1 * (Pi.single f.2.1 (1 : ℝ) : Fin N → ℝ) i +
            w f.2.2 * (Pi.single f.2.2 (1 : ℝ) : Fin N → ℝ) i :=
          funext hw_eq
        conv_lhs at h1 => rw [hfn]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSumSingle, mul_one] at h1
        exact h1
      exact ⟨hsum, hw_eq⟩
    have hExtR3 : ∀ {a b : R3}, a 0 = b 0 → a 1 = b 1 → a 2 = b 2 → a = b := by
      intro a b h0 h1 h2; ext k; fin_cases k; exact h0; exact h1; exact h2
    have hForall3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ k : Fin 3, P k := by
      intro P h0 h1 h2 k; fin_cases k; exact h0; exact h1; exact h2
    have hTri2D_comb : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) {μ₀ μ₁ μ₂ : ℝ},
        0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 →
        μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2 ∈ triHull2D T := by
      intro T μ₀ μ₁ μ₂ h0 h1 h2 hsum
      have hA : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have hB : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have hC : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have hconv : Convex ℝ (triHull2D T) := convex_convexHull ℝ _
      by_cases h12 : μ₁ + μ₂ = 0
      · have hm1 : μ₁ = 0 := by linarith
        have hm2 : μ₂ = 0 := by linarith
        have hm0 : μ₀ = 1 := by linarith
        rw [hm0, hm1, hm2, one_smul, zero_smul, zero_smul, add_zero, add_zero]
        exact hA
      · have h12_pos : 0 < μ₁ + μ₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        let pBC := (μ₁ / (μ₁ + μ₂)) • T.2.1 + (μ₂ / (μ₁ + μ₂)) • T.2.2
        have hpBC : pBC ∈ triHull2D T :=
          hconv hB hC (div_nonneg h1 (le_of_lt h12_pos)) (div_nonneg h2 (le_of_lt h12_pos))
            (by field_simp [h12])
        have heq : μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2 = μ₀ • T.1 + (μ₁ + μ₂) • pBC := by
          dsimp only [pBC]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            (field_simp [h12]; ring)
        rw [heq]
        exact hconv hA hpBC h0 (le_of_lt h12_pos) (by linarith)
    have hHull_sub_sq : ∀ T ∈ sqTris, triHull2D T ⊆ closedSquare2 1 := by
      intro T hT p hp
      rw [hSq.2.2]
      exact ⟨T, hT, hp⟩
    let b1_2d : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ := fun T q =>
      det2D (q - T.1) (T.2.2 - T.1) / det2D (T.2.1 - T.1) (T.2.2 - T.1)
    let b2_2d : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ := fun T q =>
      det2D (T.2.1 - T.1) (q - T.1) / det2D (T.2.1 - T.1) (T.2.2 - T.1)
    let b0_2d : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ := fun T q =>
      1 - b1_2d T q - b2_2d T q
    have hCramer2D_rec : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        ∀ q : ℝ × ℝ, b0_2d T q • T.1 + b1_2d T q • T.2.1 + b2_2d T q • T.2.2 = q := by
      intro T hD q
      have hD_ne : det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 := ne_of_gt hD
      have h0_eq : b0_2d T q =
          (det2D (T.2.1 - T.1) (T.2.2 - T.1) - det2D (q - T.1) (T.2.2 - T.1) -
            det2D (T.2.1 - T.1) (q - T.1)) / det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
        dsimp only [b0_2d, b1_2d, b2_2d]
        rw [sub_div, sub_div, div_self hD_ne]
      ext <;>
      · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          h0_eq, b1_2d, b2_2d, div_mul_eq_mul_div, ← add_div]
        rw [div_eq_iff hD_ne]
        dsimp only [det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
    have hCramer2D_eval : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        ∀ {μ₀ μ₁ μ₂ : ℝ}, μ₀ + μ₁ + μ₂ = 1 →
          b0_2d T (μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2) = μ₀ ∧
          b1_2d T (μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2) = μ₁ ∧
          b2_2d T (μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2) = μ₂ := by
      intro T hD μ₀ μ₁ μ₂ hsum
      have hD_ne : det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 := ne_of_gt hD
      let q := μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2
      have hμ0 : μ₀ = 1 - μ₁ - μ₂ := by linarith
      have hb1 : b1_2d T q = μ₁ := by
        dsimp only [b1_2d]
        rw [div_eq_iff hD_ne]
        dsimp only [q, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul, hμ0]
        ring
      have hb2 : b2_2d T q = μ₂ := by
        dsimp only [b2_2d]
        rw [div_eq_iff hD_ne]
        dsimp only [q, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul, hμ0]
        ring
      exact ⟨by dsimp [b0_2d]; rw [hb1, hb2, hμ0], hb1, hb2⟩
    have hHull2D_bary : ∀ T ∈ sqTris, ∀ q ∈ triHull2D T,
        0 ≤ b0_2d T q ∧ 0 ≤ b1_2d T q ∧ 0 ≤ b2_2d T q := by
      intro T hT
      have hD : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hSq.1 T hT
      have hD_ne : det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 := ne_of_gt hD
      let S_T : Set (ℝ × ℝ) := {q | 0 ≤ b0_2d T q ∧ 0 ≤ b1_2d T q ∧ 0 ≤ b2_2d T q}
      have hSubVerts : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆ S_T := by
        intro q hq
        rcases hq with rfl | rfl | rfl
        · have hq_eq : T.1 = (1 : ℝ) • T.1 + (0 : ℝ) • T.2.1 + (0 : ℝ) • T.2.2 := by simp
          obtain ⟨e0, e1, e2⟩ := hCramer2D_eval T hD (show (1 : ℝ) + 0 + 0 = 1 by norm_num)
          rw [← hq_eq] at e0 e1 e2
          exact ⟨by rw [e0]; norm_num, by rw [e1], by rw [e2]⟩
        · have hq_eq : T.2.1 = (0 : ℝ) • T.1 + (1 : ℝ) • T.2.1 + (0 : ℝ) • T.2.2 := by simp
          obtain ⟨e0, e1, e2⟩ := hCramer2D_eval T hD (show (0 : ℝ) + 1 + 0 = 1 by norm_num)
          rw [← hq_eq] at e0 e1 e2
          exact ⟨by rw [e0], by rw [e1]; norm_num, by rw [e2]⟩
        · have hq_eq : T.2.2 = (0 : ℝ) • T.1 + (0 : ℝ) • T.2.1 + (1 : ℝ) • T.2.2 := by simp
          obtain ⟨e0, e1, e2⟩ := hCramer2D_eval T hD (show (0 : ℝ) + 0 + 1 = 1 by norm_num)
          rw [← hq_eq] at e0 e1 e2
          exact ⟨by rw [e0], by rw [e1], by rw [e2]; norm_num⟩
      have hConv_ST : Convex ℝ S_T := by
        intro x hx y hy a b ha hb hab
        have hb1_aff : b1_2d T (a • x + b • y) = a * b1_2d T x + b * b1_2d T y := by
          have hb' : b = 1 - a := by linarith
          dsimp only [b1_2d]
          rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_div_iff hD_ne hD_ne]
          dsimp only [det2D]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul, hb']
          ring
        have hb2_aff : b2_2d T (a • x + b • y) = a * b2_2d T x + b * b2_2d T y := by
          have hb' : b = 1 - a := by linarith
          dsimp only [b2_2d]
          rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_div_iff hD_ne hD_ne]
          dsimp only [det2D]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul, hb']
          ring
        have hb0_aff : b0_2d T (a • x + b • y) = a * b0_2d T x + b * b0_2d T y := by
          dsimp only [b0_2d]; rw [hb1_aff, hb2_aff]
          calc 1 - (a * b1_2d T x + b * b1_2d T y) - (a * b2_2d T x + b * b2_2d T y)
              = (a + b) - (a * b1_2d T x + b * b1_2d T y) - (a * b2_2d T x + b * b2_2d T y) := by
                rw [hab]
            _ = a * (1 - b1_2d T x - b2_2d T x) + b * (1 - b1_2d T y - b2_2d T y) := by ring
        exact ⟨by rw [hb0_aff]; linarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1],
          by rw [hb1_aff]; linarith [mul_nonneg ha hx.2.1, mul_nonneg hb hy.2.1],
          by rw [hb2_aff]; linarith [mul_nonneg ha hx.2.2, mul_nonneg hb hy.2.2]⟩
      exact convexHull_min hSubVerts hConv_ST
    have hInt2D_pos : ∀ T ∈ sqTris, ∀ {μ₀ μ₁ μ₂ : ℝ},
        0 < μ₀ → 0 < μ₁ → 0 < μ₂ → μ₀ + μ₁ + μ₂ = 1 →
        μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2 ∈ interior (triHull2D T) := by
      intro T hT μ₀ μ₁ μ₂ h0 h1 h2 hsum
      have hD : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hSq.1 T hT
      let V_T : Set (ℝ × ℝ) := {q | 0 < b0_2d T q ∧ 0 < b1_2d T q ∧ 0 < b2_2d T q}
      have hCont_b1 : Continuous (b1_2d T) := by
        dsimp only [b1_2d, det2D]
        exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
          ((continuous_snd.sub continuous_const).mul continuous_const)).div_const _
      have hCont_b2 : Continuous (b2_2d T) := by
        dsimp only [b2_2d, det2D]
        exact ((continuous_const.mul (continuous_snd.sub continuous_const)).sub
          (continuous_const.mul (continuous_fst.sub continuous_const))).div_const _
      have hCont_b0 : Continuous (b0_2d T) :=
        (continuous_const.sub hCont_b1).sub hCont_b2
      have hOpen_VT : IsOpen V_T :=
        (isOpen_lt continuous_const hCont_b0).inter
          ((isOpen_lt continuous_const hCont_b1).inter (isOpen_lt continuous_const hCont_b2))
      have hSub_VT : V_T ⊆ triHull2D T := by
        intro q hq
        rw [← hCramer2D_rec T hD q]
        exact hTri2D_comb T (le_of_lt hq.1) (le_of_lt hq.2.1) (le_of_lt hq.2.2) (by dsimp [b0_2d]; ring)
      refine interior_maximal hSub_VT hOpen_VT ?_
      obtain ⟨e0, e1, e2⟩ := hCramer2D_eval T hD hsum
      exact ⟨by rwa [e0], by rwa [e1], by rwa [e2]⟩
    let idx_f : List (Fin sqTris.length) :=
      (List.finRange sqTris.length).filter (fun idx =>
        decide (Φ '' (triHull2D (sqTris[idx.val]'idx.isLt)) ⊆ simplexCarrier N g_f))
    let liftTri : Fin sqTris.length → R3 × R3 × R3 := fun idx =>
      let T := sqTris[idx.val]'idx.isLt
      (BraidClosure.mkR3 T.1.1 T.1.2 1,
       BraidClosure.mkR3 T.2.1.1 T.2.1.2 1,
       BraidClosure.mkR3 T.2.2.1 T.2.2.2 1)
    let P_list : List (R3 × R3 × R3) := idx_f.map liftTri
    have hPhi_aff3 : ∀ T ∈ sqTris, ∀ {μ₀ μ₁ μ₂ : ℝ},
        0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 →
        Φ (μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2) =
          μ₀ • Φ T.1 + μ₁ • Φ T.2.1 + μ₂ • Φ T.2.2 := by
      intro T hT μ₀ μ₁ μ₂ h0 h1 h2 hsum
      obtain ⟨A, hEqA⟩ := (hAff_Φ T hT).1
      have hpA : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have hpB : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have hpC : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have hp_mu : μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2 ∈ triHull2D T :=
        hTri2D_comb T h0 h1 h2 hsum
      rw [hEqA hp_mu, hEqA hpA, hEqA hpB, hEqA hpC]
      have hvadd : μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2 =
          (μ₁ • (T.2.1 - T.1) + μ₂ • (T.2.2 - T.1)) +ᵥ T.1 := by
        have hμ0 : μ₀ = 1 - μ₁ - μ₂ := by linarith
        rw [hμ0, vadd_eq_add]; module
      have hvB : T.2.1 = (T.2.1 - T.1) +ᵥ T.1 := by rw [vadd_eq_add]; abel
      have hvC : T.2.2 = (T.2.2 - T.1) +ᵥ T.1 := by rw [vadd_eq_add]; abel
      rw [hvadd, AffineMap.map_vadd, map_add, map_smul, map_smul]
      conv_rhs => rw [hvB, hvC, AffineMap.map_vadd, AffineMap.map_vadd]
      have hμ0 : μ₀ = 1 - μ₁ - μ₂ := by linarith
      simp only [vadd_eq_add, hμ0]
      module
    have hTop_clause1 : ∀ idx ∈ idx_f,
        let P := liftTri idx
        β P.1 ∈ zhSimplexCarrier N g_f ∧
        β P.2.1 ∈ zhSimplexCarrier N g_f ∧
        β P.2.2 ∈ zhSimplexCarrier N g_f ∧
        det3Vec (Q (β P.1)) (Q (β P.2.1)) (Q (β P.2.2)) ≠ 0 ∧
        ∀ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 →
          μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2 ∈ closedCube3 1 \ openCube3 1 ∧
          β (μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2) = μ₀ • β P.1 + μ₁ • β P.2.1 + μ₂ • β P.2.2 := by
      intro idx hidx P
      have hsub_gf : Φ '' (triHull2D (sqTris[idx.val]'idx.isLt)) ⊆ simplexCarrier N g_f := by
        simpa [idx_f] using (List.mem_filter.mp hidx).2
      let T := sqTris[idx.val]'idx.isLt
      have hT : T ∈ sqTris := List.getElem_mem idx.isLt
      have hD : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hSq.1 T hT
      have hβ_vert : ∀ (q : ℝ × ℝ),
          β (BraidClosure.mkR3 q.1 q.2 1) = Φ q := by
        intro q
        dsimp only [β, pbtcCupMap]
        rw [if_pos (hMk q.1 q.2 1).2.2]
        rw [(hMk q.1 q.2 1).1, (hMk q.1 q.2 1).2.1]
      have hβ0_eq : β P.1 = Φ T.1 := hβ_vert T.1
      have hβ1_eq : β P.2.1 = Φ T.2.1 := hβ_vert T.2.1
      have hβ2_eq : β P.2.2 = Φ T.2.2 := hβ_vert T.2.2
      have hmem0 : Φ T.1 ∈ simplexCarrier N g_f :=
        hsub_gf (Set.mem_image_of_mem Φ (subset_convexHull ℝ _ (by simp [T])))
      have hmem1 : Φ T.2.1 ∈ simplexCarrier N g_f :=
        hsub_gf (Set.mem_image_of_mem Φ (subset_convexHull ℝ _ (by simp [T])))
      have hmem2 : Φ T.2.2 ∈ simplexCarrier N g_f :=
        hsub_gf (Set.mem_image_of_mem Φ (subset_convexHull ℝ _ (by simp [T])))
      refine ⟨by rwa [hβ0_eq], by rwa [hβ1_eq], by rwa [hβ2_eq], ?_, ?_⟩
      · rw [hβ0_eq, hβ1_eq, hβ2_eq]
        intro hdet0
        rcases hw_sum3 hmem0 with ⟨hs0, hfn0⟩
        rcases hw_sum3 hmem1 with ⟨hs1, hfn1⟩
        rcases hw_sum3 hmem2 with ⟨hs2, hfn2⟩
        let d₁ : ℝ × ℝ := (Φ T.2.1 f.1 - Φ T.1 f.1, Φ T.2.1 f.2.1 - Φ T.1 f.2.1)
        let d₂ : ℝ × ℝ := (Φ T.2.2 f.1 - Φ T.1 f.1, Φ T.2.2 f.2.1 - Φ T.1 f.2.1)
        have hdet2_zero : det2D d₁ d₂ = 0 := by
          dsimp only [det3Vec, Q] at hdet0
          rw [(hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2,
            (hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2,
            (hMk _ _ _).1, (hMk _ _ _).2.1, (hMk _ _ _).2.2] at hdet0
          have hz0 : Φ T.1 f.2.2 = 1 - Φ T.1 f.1 - Φ T.1 f.2.1 := by linarith
          have hz1 : Φ T.2.1 f.2.2 = 1 - Φ T.2.1 f.1 - Φ T.2.1 f.2.1 := by linarith
          have hz2 : Φ T.2.2 f.2.2 = 1 - Φ T.2.2 f.1 - Φ T.2.2 f.2.1 := by linarith
          rw [hz0, hz1, hz2] at hdet0
          dsimp only [det2D, d₁, d₂]
          linarith
        have hex_c : ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
            c₁ * d₁.1 + c₂ * d₂.1 = 0 ∧ c₁ * d₁.2 + c₂ * d₂.2 = 0 := by
          by_cases hd11 : d₁.1 = 0
          · by_cases hd12 : d₁.2 = 0
            · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hd11], by simp [hd12]⟩
            · refine ⟨-d₂.2, d₁.2, Or.inr hd12, ?_, by ring⟩
              dsimp only [det2D] at hdet2_zero; rw [hd11] at hdet2_zero ⊢; linarith
          · refine ⟨-d₂.1, d₁.1, Or.inr hd11, by ring, ?_⟩
            dsimp only [det2D] at hdet2_zero; linarith
        obtain ⟨c₁, c₂, hc_ne, hc_eq1, hc_eq2⟩ := hex_c
        let c₀ := -c₁ - c₂
        have hPhi_comb_zero : c₀ • Φ T.1 + c₁ • Φ T.2.1 + c₂ • Φ T.2.2 = 0 := by
          dsimp only [d₁, d₂] at hc_eq1 hc_eq2
          have h_f1 : c₀ * Φ T.1 f.1 + c₁ * Φ T.2.1 f.1 + c₂ * Φ T.2.2 f.1 = 0 := by
            dsimp only [c₀]; linarith
          have h_f21 : c₀ * Φ T.1 f.2.1 + c₁ * Φ T.2.1 f.2.1 + c₂ * Φ T.2.2 f.2.1 = 0 := by
            dsimp only [c₀]; linarith
          have h_f22 : c₀ * Φ T.1 f.2.2 + c₁ * Φ T.2.1 f.2.2 + c₂ * Φ T.2.2 f.2.2 = 0 := by
            have hz0 : Φ T.1 f.2.2 = 1 - Φ T.1 f.1 - Φ T.1 f.2.1 := by linarith
            have hz1 : Φ T.2.1 f.2.2 = 1 - Φ T.2.1 f.1 - Φ T.2.1 f.2.1 := by linarith
            have hz2 : Φ T.2.2 f.2.2 = 1 - Φ T.2.2 f.1 - Φ T.2.2 f.2.1 := by linarith
            rw [hz0, hz1, hz2]; dsimp only [c₀]; linarith
          ext i
          dsimp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
          rw [hfn0 i, hfn1 i, hfn2 i]
          let s1 := (Pi.single f.1 (1 : ℝ) : Fin N → ℝ) i
          let s2 := (Pi.single f.2.1 (1 : ℝ) : Fin N → ℝ) i
          let s3 := (Pi.single f.2.2 (1 : ℝ) : Fin N → ℝ) i
          change c₀ * (Φ T.1 f.1 * s1 + Φ T.1 f.2.1 * s2 + Φ T.1 f.2.2 * s3) +
              c₁ * (Φ T.2.1 f.1 * s1 + Φ T.2.1 f.2.1 * s2 + Φ T.2.1 f.2.2 * s3) +
              c₂ * (Φ T.2.2 f.1 * s1 + Φ T.2.2 f.2.1 * s2 + Φ T.2.2 f.2.2 * s3) = 0
          calc c₀ * (Φ T.1 f.1 * s1 + Φ T.1 f.2.1 * s2 + Φ T.1 f.2.2 * s3) +
                c₁ * (Φ T.2.1 f.1 * s1 + Φ T.2.1 f.2.1 * s2 + Φ T.2.1 f.2.2 * s3) +
                c₂ * (Φ T.2.2 f.1 * s1 + Φ T.2.2 f.2.1 * s2 + Φ T.2.2 f.2.2 * s3)
              = (c₀ * Φ T.1 f.1 + c₁ * Φ T.2.1 f.1 + c₂ * Φ T.2.2 f.1) * s1 +
                (c₀ * Φ T.1 f.2.1 + c₁ * Φ T.2.1 f.2.1 + c₂ * Φ T.2.2 f.2.1) * s2 +
                (c₀ * Φ T.1 f.2.2 + c₁ * Φ T.2.1 f.2.2 + c₂ * Φ T.2.2 f.2.2) * s3 := by ring
            _ = 0 := by rw [h_f1, h_f21, h_f22]; ring
        let M := |c₀| + |c₁| + |c₂|
        have hM_pos : 0 < M := by
          rcases hc_ne with hc1 | hc2
          · have := abs_pos.mpr hc1; linarith [abs_nonneg c₀, abs_nonneg c₂]
          · have := abs_pos.mpr hc2; linarith [abs_nonneg c₀, abs_nonneg c₁]
        let η := (6 * M)⁻¹
        have hη_pos : 0 < η := inv_pos.mpr (by linarith)
        have hη_ne : η ≠ 0 := ne_of_gt hη_pos
        have hbnd0 : 0 ≤ (1 / 3 : ℝ) + η * c₀ := by
          have hle : η * |c₀| ≤ 1 / 6 := by
            have : |c₀| ≤ M := by dsimp [M]; linarith [abs_nonneg c₁, abs_nonneg c₂]
            calc η * |c₀| ≤ (6 * M)⁻¹ * M := mul_le_mul_of_nonneg_left this (le_of_lt hη_pos)
              _ = 1 / 6 := by field_simp [ne_of_gt hM_pos]
          linarith [neg_abs_le c₀, mul_le_mul_of_nonneg_left (neg_abs_le c₀) (le_of_lt hη_pos)]
        have hbnd1 : 0 ≤ (1 / 3 : ℝ) + η * c₁ := by
          have hle : η * |c₁| ≤ 1 / 6 := by
            have : |c₁| ≤ M := by dsimp [M]; linarith [abs_nonneg c₀, abs_nonneg c₂]
            calc η * |c₁| ≤ (6 * M)⁻¹ * M := mul_le_mul_of_nonneg_left this (le_of_lt hη_pos)
              _ = 1 / 6 := by field_simp [ne_of_gt hM_pos]
          linarith [neg_abs_le c₁, mul_le_mul_of_nonneg_left (neg_abs_le c₁) (le_of_lt hη_pos)]
        have hbnd2 : 0 ≤ (1 / 3 : ℝ) + η * c₂ := by
          have hle : η * |c₂| ≤ 1 / 6 := by
            have : |c₂| ≤ M := by dsimp [M]; linarith [abs_nonneg c₀, abs_nonneg c₁]
            calc η * |c₂| ≤ (6 * M)⁻¹ * M := mul_le_mul_of_nonneg_left this (le_of_lt hη_pos)
              _ = 1 / 6 := by field_simp [ne_of_gt hM_pos]
          linarith [neg_abs_le c₂, mul_le_mul_of_nonneg_left (neg_abs_le c₂) (le_of_lt hη_pos)]
        have hsum_q2 : (1 / 3 + η * c₀) + (1 / 3 + η * c₁) + (1 / 3 + η * c₂) = 1 := by
          dsimp only [c₀]; ring
        let q₁ := (1 / 3 : ℝ) • T.1 + (1 / 3 : ℝ) • T.2.1 + (1 / 3 : ℝ) • T.2.2
        let q₂ := (1 / 3 + η * c₀) • T.1 + (1 / 3 + η * c₁) • T.2.1 + (1 / 3 + η * c₂) • T.2.2
        have hq1_sq : q₁ ∈ closedSquare2 1 :=
          hHull_sub_sq T hT (hTri2D_comb T (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        have hq2_sq : q₂ ∈ closedSquare2 1 :=
          hHull_sub_sq T hT (hTri2D_comb T hbnd0 hbnd1 hbnd2 hsum_q2)
        have hPhi_eq : Φ q₂ = Φ q₁ := by
          dsimp only [q₁, q₂]
          rw [hPhi_aff3 T hT hbnd0 hbnd1 hbnd2 hsum_q2,
            hPhi_aff3 T hT (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
          have hdiff : ((1 / 3 + η * c₀) • Φ T.1 + (1 / 3 + η * c₁) • Φ T.2.1 +
              (1 / 3 + η * c₂) • Φ T.2.2) =
              ((1 / 3 : ℝ) • Φ T.1 + (1 / 3 : ℝ) • Φ T.2.1 + (1 / 3 : ℝ) • Φ T.2.2) +
              η • (c₀ • Φ T.1 + c₁ • Φ T.2.1 + c₂ • Φ T.2.2) := by module
          rw [hdiff, hPhi_comb_zero, smul_zero, add_zero]
        have hq_eq : q₂ = q₁ := hInj_Φ hq2_sq hq1_sq hPhi_eq
        obtain ⟨_, eb1_2, eb2_2⟩ := hCramer2D_eval T hD hsum_q2
        obtain ⟨_, eb1_1, eb2_1⟩ := hCramer2D_eval T hD (show (1 / 3 : ℝ) + 1 / 3 + 1 / 3 = 1 by norm_num)
        dsimp only [q₁, q₂] at hq_eq
        rw [hq_eq, eb1_1] at eb1_2
        rw [hq_eq, eb2_1] at eb2_2
        have hc1_0 : c₁ = 0 := mul_eq_zero.mp (by linarith : η * c₁ = 0) |>.resolve_left hη_ne
        have hc2_0 : c₂ = 0 := mul_eq_zero.mp (by linarith : η * c₂ = 0) |>.resolve_left hη_ne
        exact hc_ne.elim (fun h => h hc1_0) (fun h => h hc2_0)
      · intro μ₀ μ₁ μ₂ h0 h1 h2 hsum
        let p_mu := μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2
        have hp_hull : p_mu ∈ triHull2D T := hTri2D_comb T h0 h1 h2 hsum
        have hp_sq : p_mu ∈ closedSquare2 1 := hHull_sub_sq T hT hp_hull
        have hx_eq : μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2 = BraidClosure.mkR3 p_mu.1 p_mu.2 1 := by
          refine hExtR3 ?_ ?_ ?_
          · dsimp only [P, liftTri, T, p_mu]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).1,
              Prod.fst_add, Prod.smul_fst]
          · dsimp only [P, liftTri, T, p_mu]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.1,
              Prod.snd_add, Prod.smul_snd]
          · dsimp only [P, liftTri]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.2]
            linarith
        rw [hx_eq]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact hForall3
            (by change |(BraidClosure.mkR3 p_mu.1 p_mu.2 1) 0| ≤ 1; rw [(hMk _ _ _).1]; exact hp_sq.1)
            (by change |(BraidClosure.mkR3 p_mu.1 p_mu.2 1) 1| ≤ 1; rw [(hMk _ _ _).2.1]; exact hp_sq.2)
            (by change |(BraidClosure.mkR3 p_mu.1 p_mu.2 1) 2| ≤ 1; rw [(hMk _ _ _).2.2]; norm_num)
        · intro hopen
          have hlt1 := hopen 2
          rw [(hMk _ _ _).2.2, abs_one] at hlt1
          linarith
        · rw [hβ_vert p_mu, hβ0_eq, hβ1_eq, hβ2_eq]
          exact hPhi_aff3 T hT h0 h1 h2 hsum
    refine ⟨P_list, ?_, ?_, ?_⟩
    · intro P hP
      rcases List.mem_map.mp hP with ⟨idx, hidx, rfl⟩
      exact hTop_clause1 idx hidx
    · intro i j hij P_i P_j μ₀ μ₁ μ₂ ν₀ ν₁ ν₂ hμ0 hμ1 hμ2 hμsum hν0 hν1 hν2 hνsum hx_eq
      have hi_lt : i.val < idx_f.length := by simpa [P_list] using i.isLt
      have hj_lt : j.val < idx_f.length := by simpa [P_list] using j.isLt
      have hNodup_idxf : idx_f.Nodup := List.Nodup.filter _ (List.nodup_finRange _)
      let idx_i := idx_f[i.val]'hi_lt
      let idx_j := idx_f[j.val]'hj_lt
      have hidx_ne : idx_i ≠ idx_j := by
        intro hEq
        have hij_val : i.val = j.val := (List.Nodup.getElem_inj_iff hNodup_idxf).mp hEq
        exact hij (Fin.ext hij_val)
      have hPi : P_i = liftTri idx_i := by dsimp [P_i]; simp [P_list, idx_i]
      have hPj : P_j = liftTri idx_j := by dsimp [P_j]; simp [P_list, idx_j]
      rw [hPi, hPj] at hx_eq
      let T_i := sqTris[idx_i.val]'idx_i.isLt
      let T_j := sqTris[idx_j.val]'idx_j.isLt
      have hx0 := congrArg (fun u : R3 => u 0) hx_eq
      have hx1 := congrArg (fun u : R3 => u 1) hx_eq
      simp only [liftTri, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        (hMk _ _ _).1, (hMk _ _ _).2.1] at hx0 hx1
      have h2d_eq : μ₀ • T_i.1 + μ₁ • T_i.2.1 + μ₂ • T_i.2.2 =
          ν₀ • T_j.1 + ν₁ • T_j.2.1 + ν₂ • T_j.2.2 := by
        ext
        · exact hx0
        · exact hx1
      have hmem_i : μ₀ • T_i.1 + μ₁ • T_i.2.1 + μ₂ • T_i.2.2 ∈ interior (triHull2D T_i) :=
        hInt2D_pos T_i (List.getElem_mem idx_i.isLt) hμ0 hμ1 hμ2 hμsum
      have hmem_j : ν₀ • T_j.1 + ν₁ • T_j.2.1 + ν₂ • T_j.2.2 ∈ interior (triHull2D T_j) :=
        hInt2D_pos T_j (List.getElem_mem idx_j.isLt) hν0 hν1 hν2 hνsum
      rw [← h2d_eq] at hmem_j
      exact Set.disjoint_left.mp (hSq.2.1 idx_i idx_j hidx_ne) hmem_i hmem_j
    · intro w hw
      let K_f : Set (Fin N → ℝ) :=
        {z | ∃ idx ∈ idx_f, z ∈ Φ '' (triHull2D (sqTris[idx.val]'idx.isLt))}
      have hClosed_list : ∀ L : List (Fin sqTris.length),
          IsClosed {z | ∃ idx ∈ L, z ∈ Φ '' (triHull2D (sqTris[idx.val]'idx.isLt))} := by
        intro L
        induction L with
        | nil =>
          have : {z : Fin N → ℝ | ∃ idx ∈ ([] : List (Fin sqTris.length)),
              z ∈ Φ '' (triHull2D (sqTris[idx.val]'idx.isLt))} = ∅ := by ext; simp
          rw [this]; exact isClosed_empty
        | cons idx rest ih =>
          have hEq : {z : Fin N → ℝ | ∃ j ∈ idx :: rest,
              z ∈ Φ '' (triHull2D (sqTris[j.val]'j.isLt))} =
              (Φ '' (triHull2D (sqTris[idx.val]'idx.isLt))) ∪
              {z | ∃ j ∈ rest, z ∈ Φ '' (triHull2D (sqTris[j.val]'j.isLt))} := by
            ext z; simp [List.mem_cons, exists_eq_or_imp]
          rw [hEq]
          let T := sqTris[idx.val]'idx.isLt
          have hT : T ∈ sqTris := List.getElem_mem idx.isLt
          have hD : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hSq.1 T hT
          have hComp_sq : IsCompact (closedSquare2 1) := by
            have hEqSq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
              ext p; simp only [closedSquare2, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, abs_le]
            rw [hEqSq]
            exact isCompact_Icc.prod isCompact_Icc
          have hCont_b1 : Continuous (b1_2d T) := by
            dsimp only [b1_2d, det2D]
            exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
              ((continuous_snd.sub continuous_const).mul continuous_const)).div_const _
          have hCont_b2 : Continuous (b2_2d T) := by
            dsimp only [b2_2d, det2D]
            exact ((continuous_const.mul (continuous_snd.sub continuous_const)).sub
              (continuous_const.mul (continuous_fst.sub continuous_const))).div_const _
          have hCont_b0 : Continuous (b0_2d T) :=
            (continuous_const.sub hCont_b1).sub hCont_b2
          have hClosed_hull : IsClosed (triHull2D T) := by
            have hEqHull : triHull2D T = {q | 0 ≤ b0_2d T q ∧ 0 ≤ b1_2d T q ∧ 0 ≤ b2_2d T q} := by
              ext q
              constructor
              · exact fun hq => hHull2D_bary T hT q hq
              · intro hq
                rw [← hCramer2D_rec T hD q]
                exact hTri2D_comb T hq.1 hq.2.1 hq.2.2 (by dsimp [b0_2d]; ring)
            rw [hEqHull]
            exact (isClosed_le continuous_const hCont_b0).inter
              ((isClosed_le continuous_const hCont_b1).inter (isClosed_le continuous_const hCont_b2))
          have hComp_hull : IsCompact (triHull2D T) :=
            IsCompact.of_isClosed_subset hComp_sq hClosed_hull (hHull_sub_sq T hT)
          have hComp_img : IsCompact (Φ '' (triHull2D T)) :=
            hComp_hull.image_of_continuousOn (hCont_Φ.mono (hHull_sub_sq T hT))
          exact hComp_img.isClosed.union ih
      have hClosed_Kf : IsClosed K_f := hClosed_list idx_f
      let b_f := pbtcCupBary3 f
      have hbf_eval : b_f f.1 = 1 / 3 ∧ b_f f.2.1 = 1 / 3 ∧ b_f f.2.2 = 1 / 3 := by
        dsimp only [b_f, pbtcCupBary3, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same,
          hSingleNe hab, hSingleNe hac, hSingleNe hab.symm, hSingleNe hbc,
          hSingleNe hac.symm, hSingleNe hbc.symm]
        exact ⟨by ring, by ring, by ring⟩
      have hbf_mem : b_f ∈ simplexCarrier N g_f := by
        refine ⟨?_, ?_, ?_⟩
        · intro i
          dsimp only [b_f, pbtcCupBary3, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          have hSingleNonneg : ∀ (c : Fin N), (0 : ℝ) ≤ (Pi.single c (1 : ℝ) : Fin N → ℝ) i := by
            intro c; by_cases h : i = c
            · rw [h, Pi.single_eq_same]; norm_num
            · rw [hSingleNe h]
          linarith [hSingleNonneg f.1, hSingleNonneg f.2.1, hSingleNonneg f.2.2]
        · dsimp only [b_f, pbtcCupBary3]
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum,
            Finset.sum_add_distrib, hSumSingle]
          ring
        · intro i hi
          simp only [g_f, pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rcases hi with ⟨hi1, hi2, hi3⟩
          dsimp only [b_f, pbtcCupBary3, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          rw [hSingleNe hi1, hSingleNe hi2, hSingleNe hi3]
          ring
      have hw_seq_mem : ∀ n : ℕ,
          let θ := ((n : ℝ) + 2)⁻¹
          θ • b_f + (1 - θ) • w ∈ K_f := by
        intro n θ
        have hden_pos : 0 < (n : ℝ) + 2 := by positivity
        have hθ_pos : 0 < θ := inv_pos.mpr hden_pos
        have hθ_le : θ ≤ 1 / 2 := by
          dsimp only [θ]
          rw [inv_le_comm₀ hden_pos (by norm_num)]
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        let w_n := θ • b_f + (1 - θ) • w
        have hwn_gf : w_n ∈ simplexCarrier N g_f := by
          refine ⟨?_, ?_, ?_⟩
          · intro i
            dsimp only [w_n, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            linarith [mul_nonneg (le_of_lt hθ_pos) (hbf_mem.1 i),
              mul_nonneg (by linarith : 0 ≤ 1 - θ) (hw.1 i)]
          · dsimp only [w_n]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hbf_mem.2.1, hw.2.1, mul_one]
            ring
          · intro i hi
            dsimp only [w_n, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [hbf_mem.2.2 i hi, hw.2.2 i hi]; ring
        have hwn_surf : w_n ∈ surf2Carrier N tris_rem := ⟨g_f, hf_rem, hwn_gf⟩
        rw [← hImg_Φ] at hwn_surf
        rcases hwn_surf with ⟨p_n, hp_n_sq, hp_n_eq⟩
        have hp_n_ex : ∃ T ∈ sqTris, p_n ∈ triHull2D T := by
          have hp' := hp_n_sq; rwa [hSq.2.2] at hp'
        rcases hp_n_ex with ⟨T_n, hTn_mem, hp_n_hull⟩
        rcases List.mem_iff_getElem.mp hTn_mem with ⟨k_n, hk_n, rfl⟩
        let idx_n : Fin sqTris.length := ⟨k_n, hk_n⟩
        obtain ⟨g', hg'_rem, hg'_sub⟩ := (hAff_Φ (sqTris[k_n]'hk_n) (List.getElem_mem hk_n)).2
        have hwn_g' : w_n ∈ simplexCarrier N g' := by
          rw [← hp_n_eq]
          exact hg'_sub (Set.mem_image_of_mem Φ hp_n_hull)
        have hgf_sub_g' : g_f ⊆ g' := by
          intro v hv
          by_contra hnv
          have hzero : w_n v = 0 := hwn_g'.2.2 v hnv
          have hpos_v : 0 < w_n v := by
            dsimp only [w_n, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hwv : 0 ≤ (1 - θ) * w v := mul_nonneg (by linarith) (hw.1 v)
            simp only [g_f, pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl
            · rw [hbf_eval.1]; linarith
            · rw [hbf_eval.2.1]; linarith
            · rw [hbf_eval.2.2]; linarith
          linarith
        have hgf_eq : g_f = g' :=
          Finset.eq_of_subset_of_card_le hgf_sub_g' (by rw [hCard_rem g' hg'_rem, hCard_f])
        rw [← hgf_eq] at hg'_sub
        have hidx_in : idx_n ∈ idx_f := by
          simp only [idx_f, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          exact hg'_sub
        exact ⟨idx_n, hidx_in, p_n, hp_n_hull, hp_n_eq⟩
      have hw_in_cl : w ∈ closure K_f := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_gt (‖b_f - w‖ / ε)
        let θ := ((n : ℝ) + 2)⁻¹
        have hden_pos : 0 < (n : ℝ) + 2 := by positivity
        have hθ_nonneg : 0 ≤ θ := inv_nonneg.mpr (le_of_lt hden_pos)
        refine ⟨θ • b_f + (1 - θ) • w, hw_seq_mem n, ?_⟩
        rw [dist_eq_norm]
        have hdiff : w - (θ • b_f + (1 - θ) • w) = θ • (w - b_f) := by module
        rw [hdiff, norm_smul, Real.norm_of_nonneg hθ_nonneg, norm_sub_rev]
        dsimp only [θ]
        have hlt_prod : ‖b_f - w‖ < ε * ((n : ℝ) + 2) := by
          have h1 : ‖b_f - w‖ < ε * (n : ℝ) := (div_lt_iff₀' hε).mp hn
          linarith
        calc ((n : ℝ) + 2)⁻¹ * ‖b_f - w‖
            = ‖b_f - w‖ / ((n : ℝ) + 2) := inv_mul_eq_div _ _
          _ < ε := (div_lt_iff₀ hden_pos).mpr hlt_prod
      rw [hClosed_Kf.closure_eq] at hw_in_cl
      rcases hw_in_cl with ⟨idx, hidx, p, hp_hull, hp_eq⟩
      let T := sqTris[idx.val]'idx.isLt
      have hT : T ∈ sqTris := List.getElem_mem idx.isLt
      have hD : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hSq.1 T hT
      obtain ⟨hb0, hb1, hb2⟩ := hHull2D_bary T hT p hp_hull
      have hp_rec := hCramer2D_rec T hD p
      have hbsum : b0_2d T p + b1_2d T p + b2_2d T p = 1 := by dsimp [b0_2d]; ring
      obtain ⟨_, _, _, _, hAff_top⟩ := hTop_clause1 idx hidx
      let P := liftTri idx
      refine ⟨P, List.mem_map_of_mem hidx, b0_2d T p, b1_2d T p, b2_2d T p,
        hb0, hb1, hb2, hbsum, ?_⟩
      rw [← hp_eq]
      conv_lhs => rw [← hp_rec]
      have hx_eq : b0_2d T p • P.1 + b1_2d T p • P.2.1 + b2_2d T p • P.2.2 =
          BraidClosure.mkR3 (b0_2d T p • T.1 + b1_2d T p • T.2.1 + b2_2d T p • T.2.2).1
               (b0_2d T p • T.1 + b1_2d T p • T.2.1 + b2_2d T p • T.2.2).2 1 := by
        refine hExtR3 ?_ ?_ ?_
        · dsimp only [P, liftTri, T]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).1,
            Prod.fst_add, Prod.smul_fst]
        · dsimp only [P, liftTri, T]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.1,
            Prod.snd_add, Prod.smul_snd]
        · dsimp only [P, liftTri]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hMk _ _ _).2.2]
          linarith
      have hβ_lhs : β (b0_2d T p • P.1 + b1_2d T p • P.2.1 + b2_2d T p • P.2.2) =
          Φ (b0_2d T p • T.1 + b1_2d T p • T.2.1 + b2_2d T p • T.2.2) := by
        rw [hx_eq]
        dsimp only [β, pbtcCupMap]
        rw [if_pos (hMk _ _ 1).2.2, (hMk _ _ 1).1, (hMk _ _ 1).2.1]
      rw [← hβ_lhs]
      exact (hAff_top _ _ _ hb0 hb1 hb2 hbsum).2
  intro S f₀ sqTris Φ ts β_inv
    hf₀_mem _hNodup hCard tris_rem hRem hCarr_S hInter_rem _hBdry_rem
    hSq hCont_Φ hInj_Φ hImg_Φ hAff_Φ hBdry_Φ hts
    hCont_βinv hMaps_βinv hLeft_β hRight_β
    f hf_mem
  have hSub_f : zhSimplexCarrier S.n (pbtcTriFinset f) ⊆ S.carrier := by
    intro w hw
    rw [hCarr_S]
    by_cases hf0 : f = f₀
    · subst hf0; exact Or.inr hw
    · exact Or.inl ⟨pbtcTriFinset f, (hRem f hf_mem hf0).1, hw⟩
  by_cases hf : f = f₀
  · have hSub_f0 : zhSimplexCarrier S.n (pbtcTriFinset f₀) ⊆ S.carrier := by
      rwa [hf] at hSub_f
    have hPre : ∀ w ∈ zhSimplexCarrier S.n (pbtcTriFinset f₀),
        ∃ x ∈ closedCube3 1 \ openCube3 1,
          pbtcCupMap Φ f₀ ts x = w ∧ (x 2 = 1 → max (|x 0|) (|x 1|) = 1) := by
      intro w hw
      have hw_S : w ∈ S.carrier := hSub_f0 hw
      let x := β_inv w
      have hx_bdry : x ∈ closedCube3 1 \ openCube3 1 := hMaps_βinv hw_S
      have hβx : pbtcCupMap Φ f₀ ts x = w := hRight_β w hw_S
      refine ⟨x, hx_bdry, hβx, ?_⟩
      intro hx2
      have hxy_sq : (x 0, x 1) ∈ closedSquare2 1 := ⟨hx_bdry.1 0, hx_bdry.1 1⟩
      have hΦxy_eq : Φ (x 0, x 1) = w := by
        have hcup : pbtcCupMap Φ f₀ ts x = Φ (x 0, x 1) := by
          dsimp only [pbtcCupMap]; rw [if_pos hx2]
        exact hcup.symm.trans hβx
      have hw_rem : w ∈ surf2Carrier S.n tris_rem := by
        rw [← hImg_Φ]
        exact ⟨(x 0, x 1), hxy_sq, hΦxy_eq⟩
      have hw_bdry : w ∈ surf2BdryCarrier S.n tris_rem := by
        rw [← hInter_rem]
        exact ⟨hw_rem, hw⟩
      rw [← hΦxy_eq] at hw_bdry
      exact (hBdry_Φ (x 0, x 1) hxy_sq).mp hw_bdry
    obtain ⟨P_list, hValid⟩ := hSpec_f0 S.n f₀ Φ ts (hCard f₀ hf₀_mem) hts hPre
    rw [hf]
    exact hEngine S.n f₀ (pbtcCupMap Φ f₀ ts) β_inv P_list (hCard f₀ hf₀_mem)
      (hCont_βinv.mono hSub_f0) (fun _ hw => hMaps_βinv (hSub_f0 hw)) hLeft_β hValid
  · have hCard_rem : ∀ g ∈ tris_rem, g.card = 3 := by
      intro g hg
      rcases List.mem_map.mp hg with ⟨f', hf'_er, rfl⟩
      exact hCard f' (List.mem_of_mem_erase hf'_er)
    obtain ⟨P_list, hValid⟩ :=
      hSpec_rem S.n f₀ f tris_rem sqTris Φ ts (hCard f hf_mem) (hRem f hf_mem hf).1
        hCard_rem hSq hCont_Φ hInj_Φ hImg_Φ hAff_Φ
    exact hEngine S.n f (pbtcCupMap Φ f₀ ts) β_inv P_list (hCard f hf_mem)
      (hCont_βinv.mono hSub_f) (fun _ hw => hMaps_βinv (hSub_f hw)) hLeft_β hValid


theorem pbtc_square_disk_and_cup_cone_sphere_param : ∀ (S : PBTCCombSurf2) (f₀ : Fin S.n × Fin S.n × Fin S.n),
      f₀ ∈ S.tris →
      (S.tris.map pbtcTriFinset).Nodup →
      (∀ f ∈ S.tris, (pbtcTriFinset f).card = 3) →
      let tris_rem := (S.tris.erase f₀).map pbtcTriFinset
      (∀ f ∈ S.tris, f ≠ f₀ → pbtcTriFinset f ∈ tris_rem ∧ ¬ (pbtcTriFinset f₀ ⊆ pbtcTriFinset f)) →
      S.carrier = surf2Carrier S.n tris_rem ∪ zhSimplexCarrier S.n (pbtcTriFinset f₀) →
      surf2Carrier S.n tris_rem ∩ zhSimplexCarrier S.n (pbtcTriFinset f₀) =
        surf2BdryCarrier S.n tris_rem →
      surf2BdryCarrier S.n tris_rem =
        zhSimplexCarrier S.n {f₀.1, f₀.2.1} ∪
        zhSimplexCarrier S.n {f₀.2.1, f₀.2.2} ∪
        zhSimplexCarrier S.n {f₀.2.2, f₀.1} →
      ∀ (sqTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → (Fin S.n → ℝ)),
        IsSquareTri2 sqTris →
        ContinuousOn Φ (closedSquare2 1) →
        Set.InjOn Φ (closedSquare2 1) →
        Φ '' (closedSquare2 1) = surf2Carrier S.n tris_rem →
        (∀ T ∈ sqTris,
          (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin S.n → ℝ), Set.EqOn Φ A (triHull2D T)) ∧
          (∃ g ∈ tris_rem, Φ '' (triHull2D T) ⊆ simplexCarrier S.n g)) →
        (∀ p ∈ closedSquare2 1, Φ p ∈ surf2BdryCarrier S.n tris_rem ↔ max (|p.1|) (|p.2|) = 1) →
        ∃ (β : R3 → (Fin S.n → ℝ)) (β_inv : (Fin S.n → ℝ) → R3),
          ContinuousOn β (closedCube3 1 \ openCube3 1) ∧
          ContinuousOn β_inv S.carrier ∧
          Set.MapsTo β (closedCube3 1 \ openCube3 1) S.carrier ∧
          Set.MapsTo β_inv S.carrier (closedCube3 1 \ openCube3 1) ∧
          (∀ x ∈ closedCube3 1 \ openCube3 1, β_inv (β x) = x) ∧
          (∀ w ∈ S.carrier, β (β_inv w) = w) ∧
          IsZHChartPAOn (closedCube3 1) (pbtcConeMap β) ∧
          (∀ f ∈ S.tris, IsPiecewiseAffineMapOn stdTetSet3 (fun u =>
            if u 0 + u 1 + u 2 = 0 then (0 : R3)
            else (u 0 + u 1 + u 2) • β_inv (
              ((u 0 + u 1 + u 2)⁻¹ * u 0) • Pi.single f.1 1 +
              ((u 0 + u 1 + u 2)⁻¹ * u 1) • Pi.single f.2.1 1 +
              ((u 0 + u 1 + u 2)⁻¹ * u 2) • Pi.single f.2.2 1))) :=
by
  intro S f₀ hf₀_mem hNodup hCard tris_rem hRem hCarr_S hInter_rem hBdry_rem
    sqTris Φ hSq hCont_Φ hInj_Φ hImg_Φ hAff_Φ hBdry_Φ
  obtain ⟨ts, hts⟩ :=
    pbtc_sq_perim_cut_subdiv S f₀ hf₀_mem hNodup hCard hRem hInter_rem
      sqTris Φ hSq hInj_Φ hAff_Φ hBdry_Φ
  obtain ⟨β_inv, hCont_β, hCont_βinv, hMaps_β, hMaps_βinv, hLeft_β, hRight_β⟩ :=
    pbtc_cup_bijection_and_inverses S f₀ ts Φ (hCard f₀ hf₀_mem)
      hCarr_S hInter_rem hBdry_rem hCont_Φ hInj_Φ hImg_Φ hBdry_Φ hts
  have hConePA : IsZHChartPAOn (closedCube3 1) (pbtcConeMap (pbtcCupMap Φ f₀ ts)) :=
    pbtc_cube_cone_pa_of_cup_map S.n f₀ sqTris Φ ts hSq hts hCont_β
      (fun T hT => (hAff_Φ T hT).1)
  have hTetPA :=
    pbtc_std_tet_inv_cone_pa S f₀ sqTris Φ ts β_inv
      hf₀_mem hNodup hCard hRem hCarr_S hInter_rem hBdry_rem
      hSq hCont_Φ hInj_Φ hImg_Φ hAff_Φ hBdry_Φ hts
      hCont_βinv hMaps_βinv hLeft_β hRight_β
  exact ⟨pbtcCupMap Φ f₀ ts, β_inv, hCont_β, hCont_βinv, hMaps_β, hMaps_βinv,
    hLeft_β, hRight_β, hConePA, hTetPA⟩


theorem fc1_pl_man3_link_topology_and_no_chords : ∀ (K : ZHCombMan3), IsZHOrientablePLMan3 K →
    ∀ (v : Fin K.n),
      let lkTris := (K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {v})
      ((∀ f : Finset (Fin K.n), K.isBdryFace f → v ∉ f) →
        IsClosedCombSurf2 K.n lkTris ∧
        IsSimpleGraphConn (surf2Verts K.n lkTris) lkTris ∧
        surf2BdryEdges K.n lkTris = ∅ ∧
        ∃ (φ : (Fin K.n → ℝ) → R3) (ψ : R3 → (Fin K.n → ℝ)),
          ContinuousOn φ (surf2Carrier K.n lkTris) ∧
          ContinuousOn ψ (closedCube3 1 \ openCube3 1) ∧
          Set.MapsTo φ (surf2Carrier K.n lkTris) (closedCube3 1 \ openCube3 1) ∧
          Set.MapsTo ψ (closedCube3 1 \ openCube3 1) (surf2Carrier K.n lkTris) ∧
          (∀ w ∈ surf2Carrier K.n lkTris, ψ (φ w) = w) ∧
          (∀ x ∈ closedCube3 1 \ openCube3 1, φ (ψ x) = x)) ∧
      ((∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
        let Cap_plus := {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}
        lkTris ≠ [] ∧
        lkTris.Nodup ∧
        (∀ f ∈ lkTris, f.card = 3) ∧
        (∀ e ∈ surf2Edges K.n lkTris,
          (lkTris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (lkTris.filter (fun f => decide (e ⊆ f))).length = 2) ∧
        (∀ u ∈ surf2Verts K.n lkTris,
          let lkEdges := (lkTris.filter (fun f => decide (u ∈ f))).map (fun f => f \ {u})
          let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ e ∈ surf2BdryEdges K.n lkTris, u ∈ e) →
            (lkVerts.filter (fun w => (lkEdges.filter (fun s => decide (w ∈ s))).length = 1)).card = 2 ∧
            ∀ w ∈ lkVerts,
              (lkEdges.filter (fun s => decide (w ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (w ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges K.n lkTris, u ∈ e) →
            ∀ w ∈ lkVerts, (lkEdges.filter (fun s => decide (w ∈ s))).length = 2)) ∧
        IsSimpleGraphConn (surf2Verts K.n lkTris) lkTris ∧
        (surf2BdryEdges K.n lkTris).Nonempty ∧
        (∀ u : Fin K.n, (∃ e ∈ surf2BdryEdges K.n lkTris, u ∈ e) →
          ∀ w : Fin K.n, (∃ e ∈ surf2BdryEdges K.n lkTris, w ∈ e) →
            Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges K.n lkTris, a ∈ e ∧ b ∈ e) u w) ∧
        (∀ e : Finset (Fin K.n),
          e ∈ surf2BdryEdges K.n lkTris ↔ (e.card = 2 ∧ v ∉ e ∧ K.isBdryFace (insert v e))) ∧
        K.closedStar v ∩ K.bdryCarrier =
          {w : Fin K.n → ℝ | ∃ f : Finset (Fin K.n),
            K.isBdryFace f ∧ v ∈ f ∧ w ∈ zhSimplexCarrier K.n f} ∧
        ∃ (φ : (Fin K.n → ℝ) → R3) (ψ : R3 → (Fin K.n → ℝ)),
          ContinuousOn φ (surf2Carrier K.n lkTris) ∧
          ContinuousOn ψ Cap_plus ∧
          Set.MapsTo φ (surf2Carrier K.n lkTris) Cap_plus ∧
          Set.MapsTo ψ Cap_plus (surf2Carrier K.n lkTris) ∧
          (∀ w ∈ surf2Carrier K.n lkTris, ψ (φ w) = w) ∧
          (∀ x ∈ Cap_plus, φ (ψ x) = x)) :=
by
  have hPart2 :
      ∀ (N : ℕ) (tris : List (Finset (Fin N))),
        tris ≠ [] →
        tris.Nodup →
        (∀ f ∈ tris, f.card = 3) →
        (∀ e ∈ surf2Edges N tris,
          (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
        ((∃ (φ : (Fin N → ℝ) → R3) (ψ : R3 → (Fin N → ℝ)),
            ContinuousOn φ (surf2Carrier N tris) ∧
            ContinuousOn ψ (closedCube3 1 \ openCube3 1) ∧
            Set.MapsTo φ (surf2Carrier N tris) (closedCube3 1 \ openCube3 1) ∧
            Set.MapsTo ψ (closedCube3 1 \ openCube3 1) (surf2Carrier N tris) ∧
            (∀ w ∈ surf2Carrier N tris, ψ (φ w) = w) ∧
            (∀ x ∈ closedCube3 1 \ openCube3 1, φ (ψ x) = x)) ∨
         (∃ (φ : (Fin N → ℝ) → R3) (ψ : R3 → (Fin N → ℝ)),
            let Cap_plus := {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}
            ContinuousOn φ (surf2Carrier N tris) ∧
            ContinuousOn ψ Cap_plus ∧
            Set.MapsTo φ (surf2Carrier N tris) Cap_plus ∧
            Set.MapsTo ψ Cap_plus (surf2Carrier N tris) ∧
            (∀ w ∈ surf2Carrier N tris, ψ (φ w) = w) ∧
            (∀ x ∈ Cap_plus, φ (ψ x) = x))) →
        IsSimpleGraphConn (surf2Verts N tris) tris ∧
        (∀ u ∈ surf2Verts N tris,
          let lkEdges := (tris.filter (fun f => decide (u ∈ f))).map (fun f => f \ {u})
          let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ e ∈ surf2BdryEdges N tris, u ∈ e) →
            (lkVerts.filter (fun w => (lkEdges.filter (fun s => decide (w ∈ s))).length = 1)).card = 2 ∧
            ∀ w ∈ lkVerts,
              (lkEdges.filter (fun s => decide (w ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (w ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges N tris, u ∈ e) →
            ∀ w ∈ lkVerts, (lkEdges.filter (fun s => decide (w ∈ s))).length = 2)) ∧
        (∀ u : Fin N, (∃ e ∈ surf2BdryEdges N tris, u ∈ e) →
          ((surf2BdryEdges N tris).filter (fun e => u ∈ e)).card = 2) := by
    intro N tris hNe hNodup hCard3 hEdgeMult hHomeoOr
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    let e_std : Fin N → (Fin N → ℝ) := fun a => Pi.single a (1 : ℝ)
    have he_std_nn : ∀ (a i : Fin N), 0 ≤ e_std a i := by
      intro a i; dsimp [e_std]; by_cases h : i = a <;> simp [h]
    have he_std_sum : ∀ a : Fin N, ∑ i : Fin N, e_std a i = 1 := by
      intro a; dsimp [e_std]; simp
    have he_std_eq : ∀ a : Fin N, e_std a a = 1 := by intro a; simp [e_std]
    have he_std_ne : ∀ {a i : Fin N}, i ≠ a → e_std a i = 0 := by intro a i h; simp [e_std, h]
    let Cap_plus : Set R3 := {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}
    let Y_cube : Set R3 := closedCube3 1 \ openCube3 1
    
    let piCap : R3 → ℝ × ℝ := fun x => ((1 - x 2 / 2) * x 0, (1 - x 2 / 2) * x 1)
    let m_sq : ℝ × ℝ → ℝ := fun p => max (max (|p.1|) (|p.2|)) (1 / 2)
    let piCap_inv : ℝ × ℝ → R3 := fun p =>
      BraidClosure.mkR3 ((m_sq p)⁻¹ * p.1) ((m_sq p)⁻¹ * p.2) (2 - 2 * m_sq p)
    have hCont_piCap : Continuous piCap :=
      ((continuous_const.sub ((hCont_coord 2).div_const 2)).mul (hCont_coord 0)).prodMk
        ((continuous_const.sub ((hCont_coord 2).div_const 2)).mul (hCont_coord 1))
    have hCont_msq : Continuous m_sq :=
      (continuous_fst.abs.max continuous_snd.abs).max continuous_const
    have hmsq_half : ∀ p : ℝ × ℝ, 1 / 2 ≤ m_sq p := fun _ => le_max_right _ _
    have hmsq_pos : ∀ p : ℝ × ℝ, 0 < m_sq p :=
      fun p => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hmsq_half p)
    have hmsq_ne : ∀ p : ℝ × ℝ, m_sq p ≠ 0 := fun p => ne_of_gt (hmsq_pos p)
    have hCont_piCapinv : Continuous piCap_inv := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact (hCont_msq.inv₀ hmsq_ne).mul continuous_fst
      · exact (hCont_msq.inv₀ hmsq_ne).mul continuous_snd
      · exact continuous_const.sub (continuous_const.mul hCont_msq)
    have hpiCap_right : ∀ p : ℝ × ℝ, piCap (piCap_inv p) = p := by
      intro p
      have hne : m_sq p ≠ 0 := hmsq_ne p
      dsimp [piCap, piCap_inv, BraidClosure.mkR3]
      ext <;> dsimp <;> field_simp [hne] <;> ring
    have hpiCapinv_maps : ∀ p ∈ closedSquare2 1, piCap_inv p ∈ Cap_plus := by
      intro p ⟨hp1, hp2⟩
      have hm_le1 : m_sq p ≤ 1 := max_le (max_le hp1 hp2) (by norm_num)
      have hm_ge : 1 / 2 ≤ m_sq p := hmsq_half p
      have hm_pos : 0 < m_sq p := hmsq_pos p
      have hm_ne : m_sq p ≠ 0 := hmsq_ne p
      have hp1_le : |p.1| ≤ m_sq p := le_trans (le_max_left _ _) (le_max_left _ _)
      have hp2_le : |p.2| ≤ m_sq p := le_trans (le_max_right _ _) (le_max_left _ _)
      refine ⟨⟨fun i => ?_, fun hOpen => ?_⟩, ?_⟩
      · fin_cases i <;> simp only [piCap_inv, BraidClosure.mkR3] <;> dsimp
        · rw [abs_mul, abs_inv, abs_of_pos hm_pos]
          exact (inv_mul_le_iff₀ hm_pos).mpr (by linarith)
        · rw [abs_mul, abs_inv, abs_of_pos hm_pos]
          exact (inv_mul_le_iff₀ hm_pos).mpr (by linarith)
        · rw [abs_le]; constructor <;> linarith
      · rcases le_or_gt (max (|p.1|) (|p.2|)) (1 / 2) with hle | hgt
        · have hm_eq : m_sq p = 1 / 2 := max_eq_right hle
          have h2 := hOpen 2
          simp only [piCap_inv, BraidClosure.mkR3, hm_eq] at h2
          norm_num at h2
        · have hm_eq : m_sq p = max (|p.1|) (|p.2|) := max_eq_left (le_of_lt hgt)
          rcases le_total (|p.1|) (|p.2|) with h12 | h21
          · have hm2 : m_sq p = |p.2| := hm_eq.trans (max_eq_right h12)
            have h1 := hOpen 1
            simp only [piCap_inv, BraidClosure.mkR3] at h1
            dsimp at h1
            rw [abs_mul, abs_inv, abs_of_pos hm_pos, ← hm2, inv_mul_cancel₀ hm_ne] at h1
            linarith
          · have hm1 : m_sq p = |p.1| := hm_eq.trans (max_eq_left h21)
            have h0 := hOpen 0
            simp only [piCap_inv, BraidClosure.mkR3] at h0
            dsimp at h0
            rw [abs_mul, abs_inv, abs_of_pos hm_pos, ← hm1, inv_mul_cancel₀ hm_ne] at h0
            linarith
      · simp only [piCap_inv, BraidClosure.mkR3]; dsimp; linarith
    have hpiCap_maps : ∀ x ∈ Cap_plus, piCap x ∈ closedSquare2 1 := by
      intro x ⟨⟨hx_cl, _⟩, _⟩
      have hx0 := hx_cl 0; have hx1 := hx_cl 1; have hx2 := (abs_le.mp (hx_cl 2)).2
      have hs_nn : 0 ≤ 1 - x 2 / 2 := by linarith
      have hs_le1 : 1 - x 2 / 2 ≤ 1 := by linarith [(abs_le.mp (hx_cl 2)).1]
      refine ⟨?_, ?_⟩ <;> dsimp [piCap] <;> rw [abs_mul, abs_of_nonneg hs_nn]
      · nlinarith [abs_nonneg (x 0)]
      · nlinarith [abs_nonneg (x 1)]
    have hpiCap_left : ∀ x ∈ Cap_plus, piCap_inv (piCap x) = x := by
      intro x ⟨⟨hx_cl, hx_not_op⟩, hx2_nn⟩
      have hx0 := hx_cl 0; have hx1 := hx_cl 1; have hx2 := (abs_le.mp (hx_cl 2)).2
      set s : ℝ := 1 - x 2 / 2
      have hs_ge : 1 / 2 ≤ s := by dsimp [s]; linarith
      have hs_pos : 0 < s := by linarith
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hmax_piCap : max (|(piCap x).1|) (|(piCap x).2|) = s * max (|x 0|) (|x 1|) := by
        dsimp [piCap]
        rw [abs_mul, abs_mul, abs_of_pos hs_pos, ← mul_max_of_nonneg _ _ (le_of_lt hs_pos)]
      have hm_eq_s : m_sq (piCap x) = s := by
        dsimp [m_sq]
        rw [hmax_piCap]
        by_cases hx2_eq1 : x 2 = 1
        · have hs_half : s = 1 / 2 := by dsimp [s]; linarith
          rw [hs_half]
          exact max_eq_right (by nlinarith [max_le hx0 hx1])
        · have hx2_lt1 : |x 2| < 1 := by
            rw [abs_of_nonneg hx2_nn]
            exact lt_of_le_of_ne hx2 hx2_eq1
          have hmax_eq1 : max (|x 0|) (|x 1|) = 1 := by
            refine le_antisymm (max_le hx0 hx1) ?_
            by_contra hlt
            have hlt' : max (|x 0|) (|x 1|) < 1 := not_le.mp hlt
            apply hx_not_op
            intro i; fin_cases i
            · exact lt_of_le_of_lt (le_max_left _ _) hlt'
            · exact lt_of_le_of_lt (le_max_right _ _) hlt'
            · exact hx2_lt1
          rw [hmax_eq1, mul_one]
          exact max_eq_left hs_ge
      ext i
      fin_cases i <;> simp only [piCap_inv, BraidClosure.mkR3, hm_eq_s] <;> dsimp [piCap]
      · change s⁻¹ * (s * x 0) = x 0; field_simp [hs_ne]
      · change s⁻¹ * (s * x 1) = x 1; field_simp [hs_ne]
      · dsimp [s]; ring
    
    have hConv_sq : Convex ℝ (closedSquare2 1) := by
      intro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ a b ha hb hab
      refine ⟨?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · calc |a * p.1 + b * q.1| ≤ |a * p.1| + |b * q.1| := abs_add_le _ _
          _ = a * |p.1| + b * |q.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hp1 ha) (mul_le_mul_of_nonneg_left hq1 hb)
          _ = 1 := by linarith
      · calc |a * p.2 + b * q.2| ≤ |a * p.2| + |b * q.2| := abs_add_le _ _
          _ = a * |p.2| + b * |q.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hp2 ha) (mul_le_mul_of_nonneg_left hq2 hb)
          _ = 1 := by linarith
    have hCap_img : piCap_inv '' closedSquare2 1 = Cap_plus := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩; exact hpiCapinv_maps p hp
      · intro hx; exact ⟨piCap x, hpiCap_maps x hx, hpiCap_left x hx⟩
    have hPre_Cap : IsPreconnected Cap_plus := by
      rw [← hCap_img]
      exact hConv_sq.isPreconnected.image piCap_inv hCont_piCapinv.continuousOn
    have hCont_reflZ : Continuous reflectZ := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [reflectZ]
      · exact hCont_coord 0
      · exact hCont_coord 1
      · exact (hCont_coord 2).neg
    have hReflZ_inv : ∀ x : R3, reflectZ (reflectZ x) = x := by
      intro x; ext i; fin_cases i <;> simp [reflectZ]
    have hReflZ_Y : ∀ x : R3, x ∈ Y_cube → reflectZ x ∈ Y_cube := by
      intro x ⟨hcl, hnop⟩
      refine ⟨fun i => ?_, fun hop => hnop fun i => ?_⟩
      · fin_cases i
        · simpa [reflectZ] using hcl 0
        · simpa [reflectZ] using hcl 1
        · simpa [reflectZ] using hcl 2
      · fin_cases i
        · simpa [reflectZ] using hop 0
        · simpa [reflectZ] using hop 1
        · simpa [reflectZ] using hop 2
    have hPre_Ycube : IsPreconnected Y_cube := by
      have hUnion : Y_cube = Cap_plus ∪ (reflectZ '' Cap_plus) := by
        ext x; constructor
        · intro hx
          rcases le_total 0 (x 2) with hpos | hneg
          · exact Or.inl ⟨hx, hpos⟩
          · right
            refine ⟨reflectZ x, ⟨hReflZ_Y x hx, ?_⟩, hReflZ_inv x⟩
            simp [reflectZ]; linarith
        · rintro (hx | ⟨y, hy, rfl⟩)
          · exact hx.1
          · exact hReflZ_Y y hy.1
      rw [hUnion]
      let x_eq : R3 := BraidClosure.mkR3 1 0 0
      have hx_Y : x_eq ∈ Y_cube := by
        refine ⟨fun i => ?_, fun hop => ?_⟩
        · fin_cases i <;> simp [x_eq, BraidClosure.mkR3]
        · have h0 := hop 0; simp [x_eq, BraidClosure.mkR3] at h0
      have hx_cap : x_eq ∈ Cap_plus := ⟨hx_Y, by simp [x_eq, BraidClosure.mkR3]⟩
      refine hPre_Cap.union x_eq hx_cap ⟨x_eq, hx_cap, ?_⟩
        (hPre_Cap.image reflectZ hCont_reflZ.continuousOn)
      ext i; fin_cases i <;> simp [x_eq, reflectZ, BraidClosure.mkR3]
    
    have hPuncSq : ∀ q₀ ∈ closedSquare2 1, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        IsPreconnected ((closedSquare2 1 ∩ Metric.ball q₀ δ) \ {q₀}) := by
      intro q₀ ⟨hq₀1, hq₀2⟩ δ hδ_pos hδ_le1
      let B := closedSquare2 1 ∩ Metric.ball q₀ δ
      let Q := B \ {q₀}
      have hConvB : Convex ℝ B := hConv_sq.inter (convex_ball q₀ δ)
      have hMemB : ∀ p : ℝ × ℝ, p ∈ B ↔
          (|p.1| ≤ 1 ∧ |p.1 - q₀.1| < δ) ∧ (|p.2| ≤ 1 ∧ |p.2 - q₀.2| < δ) := by
        intro p
        simp only [B, closedSquare2, Set.mem_inter_iff, Set.mem_ofPred, Metric.mem_ball,
          Prod.dist_eq, Real.dist_eq, max_lt_iff]
        tauto
      let a₁ : ℝ := if q₀.1 ≤ 0 then q₀.1 + δ / 2 else q₀.1 - δ / 2
      let a₂ : ℝ := if q₀.2 ≤ 0 then q₀.2 + δ / 2 else q₀.2 - δ / 2
      have ha₁ : (|a₁| ≤ 1 ∧ |a₁ - q₀.1| < δ) ∧ a₁ ≠ q₀.1 := by
        dsimp [a₁]; rw [abs_le] at hq₀1; split_ifs with h
        · refine ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩, by linarith⟩
          rw [abs_lt]; constructor <;> linarith
        · refine ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩, by linarith⟩
          rw [abs_lt]; constructor <;> linarith
      have ha₂ : (|a₂| ≤ 1 ∧ |a₂ - q₀.2| < δ) ∧ a₂ ≠ q₀.2 := by
        dsimp [a₂]; rw [abs_le] at hq₀2; split_ifs with h
        · refine ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩, by linarith⟩
          rw [abs_lt]; constructor <;> linarith
        · refine ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩, by linarith⟩
          rw [abs_lt]; constructor <;> linarith
      let q_anc : ℝ × ℝ := (a₁, a₂)
      have hanc_B : q_anc ∈ B := (hMemB q_anc).mpr ⟨ha₁.1, ha₂.1⟩
      have hanc_Q : q_anc ∈ Q := ⟨hanc_B, fun h => ha₁.2 (congrArg Prod.fst h)⟩
      have hConnToAnc : ∀ q ∈ Q, ∃ L : Set (ℝ × ℝ),
          IsPreconnected L ∧ L ⊆ Q ∧ q ∈ L ∧ q_anc ∈ L := by
        intro q ⟨hqB, hq_ne⟩
        obtain ⟨hq1, hq2⟩ := (hMemB q).mp hqB
        by_cases h1 : q.1 ≠ q₀.1
        · let m : ℝ × ℝ := (q.1, a₂)
          have hmB : m ∈ B := (hMemB m).mpr ⟨hq1, ha₂.1⟩
          refine ⟨segment ℝ q m ∪ segment ℝ m q_anc,
            (convex_segment q m).isPreconnected.union m
              (right_mem_segment ℝ q m) (left_mem_segment ℝ m q_anc)
              (convex_segment m q_anc).isPreconnected,
            ?_, Or.inl (left_mem_segment ℝ q m), Or.inr (right_mem_segment ℝ m q_anc)⟩
          rintro z (hz1 | hz2)
          · refine ⟨hConvB.segment_subset hqB hmB hz1, ?_⟩
            rcases hz1 with ⟨u, v, _, _, huv, rfl⟩
            intro hEq
            have hfst : u * q.1 + v * q.1 = q₀.1 := congrArg Prod.fst hEq
            have hsum : u * q.1 + v * q.1 = (u + v) * q.1 := by ring
            rw [hsum, huv, one_mul] at hfst
            exact h1 hfst
          · refine ⟨hConvB.segment_subset hmB hanc_B hz2, ?_⟩
            rcases hz2 with ⟨u, v, _, _, huv, rfl⟩
            intro hEq
            have hsnd : u * a₂ + v * a₂ = q₀.2 := congrArg Prod.snd hEq
            have hsum : u * a₂ + v * a₂ = (u + v) * a₂ := by ring
            rw [hsum, huv, one_mul] at hsnd
            exact ha₂.2 hsnd
        · have h1_eq : q.1 = q₀.1 := not_ne_iff.mp h1
          have h2 : q.2 ≠ q₀.2 := fun h2eq => hq_ne (Prod.ext h1_eq h2eq)
          let m : ℝ × ℝ := (a₁, q.2)
          have hmB : m ∈ B := (hMemB m).mpr ⟨ha₁.1, hq2⟩
          refine ⟨segment ℝ q m ∪ segment ℝ m q_anc,
            (convex_segment q m).isPreconnected.union m
              (right_mem_segment ℝ q m) (left_mem_segment ℝ m q_anc)
              (convex_segment m q_anc).isPreconnected,
            ?_, Or.inl (left_mem_segment ℝ q m), Or.inr (right_mem_segment ℝ m q_anc)⟩
          rintro z (hz1 | hz2)
          · refine ⟨hConvB.segment_subset hqB hmB hz1, ?_⟩
            rcases hz1 with ⟨u, v, _, _, huv, rfl⟩
            intro hEq
            have hsnd : u * q.2 + v * q.2 = q₀.2 := congrArg Prod.snd hEq
            have hsum : u * q.2 + v * q.2 = (u + v) * q.2 := by ring
            rw [hsum, huv, one_mul] at hsnd
            exact h2 hsnd
          · refine ⟨hConvB.segment_subset hmB hanc_B hz2, ?_⟩
            rcases hz2 with ⟨u, v, _, _, huv, rfl⟩
            intro hEq
            have hfst : u * a₁ + v * a₁ = q₀.1 := congrArg Prod.fst hEq
            have hsum : u * a₁ + v * a₁ = (u + v) * a₁ := by ring
            rw [hsum, huv, one_mul] at hfst
            exact ha₁.2 hfst
      intro U V hU hV hUV ⟨x, hxQ, hxU⟩ ⟨y, hyQ, hyV⟩
      rcases hUV hanc_Q with hancU | hancV
      · obtain ⟨L, hPreL, hLQ, hyL, hancL⟩ := hConnToAnc y hyQ
        obtain ⟨z, hzL, hzUV⟩ := hPreL U V hU hV (hLQ.trans hUV) ⟨q_anc, hancL, hancU⟩ ⟨y, hyL, hyV⟩
        exact ⟨z, hLQ hzL, hzUV⟩
      · obtain ⟨L, hPreL, hLQ, hxL, hancL⟩ := hConnToAnc x hxQ
        obtain ⟨z, hzL, hzUV⟩ := hPreL U V hU hV (hLQ.trans hUV) ⟨x, hxL, hxU⟩ ⟨q_anc, hancL, hancV⟩
        exact ⟨z, hLQ hzL, hzUV⟩
    
    let HasPuncNhds : Set R3 → Prop := fun Y =>
      ∀ p₀ ∈ Y, ∀ U_amb : Set R3, IsOpen U_amb → p₀ ∈ U_amb →
        ∃ (B_star V_amb : Set R3),
          IsPreconnected B_star ∧ IsOpen V_amb ∧ p₀ ∈ V_amb ∧
          B_star ⊆ (Y ∩ U_amb) \ {p₀} ∧ (Y ∩ V_amb) \ {p₀} ⊆ B_star
    have hPunc_Cap : HasPuncNhds Cap_plus := by
      intro p₀ hp₀ U_amb hOpen_U hp₀_U
      let q₀ := piCap p₀
      have hq₀_sq : q₀ ∈ closedSquare2 1 := hpiCap_maps p₀ hp₀
      have hq₀_pre : q₀ ∈ piCap_inv ⁻¹' U_amb := by
        change piCap_inv (piCap p₀) ∈ U_amb
        rwa [hpiCap_left p₀ hp₀]
      obtain ⟨ε, hε_pos, hBall_sub⟩ :=
        Metric.isOpen_iff.mp (hOpen_U.preimage hCont_piCapinv) q₀ hq₀_pre
      let δ := min (ε / 2) 1
      have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
      have hδ_le1 : δ ≤ 1 := min_le_right _ _
      have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      let Q := (closedSquare2 1 ∩ Metric.ball q₀ δ) \ {q₀}
      refine ⟨piCap_inv '' Q, piCap ⁻¹' Metric.ball q₀ δ,
        (hPuncSq q₀ hq₀_sq δ hδ_pos hδ_le1).image piCap_inv hCont_piCapinv.continuousOn,
        Metric.isOpen_ball.preimage hCont_piCap,
        Metric.mem_ball_self hδ_pos, ?_, ?_⟩
      · rintro y ⟨q, ⟨⟨hq_sq, hq_ball⟩, hq_ne⟩, rfl⟩
        refine ⟨⟨hpiCapinv_maps q hq_sq, hBall_sub (Metric.ball_subset_ball (le_of_lt hδ_lt_ε) hq_ball)⟩, ?_⟩
        intro hEq
        have hEq_p : piCap_inv q = p₀ := hEq
        apply hq_ne
        calc q = piCap (piCap_inv q) := (hpiCap_right q).symm
          _ = piCap p₀ := by rw [hEq_p]
      · rintro y ⟨⟨hy_cap, hy_V⟩, hy_ne⟩
        refine ⟨piCap y, ⟨⟨hpiCap_maps y hy_cap, hy_V⟩, ?_⟩, hpiCap_left y hy_cap⟩
        intro hEq
        have hEq_q : piCap y = q₀ := hEq
        apply hy_ne
        calc y = piCap_inv (piCap y) := (hpiCap_left y hy_cap).symm
          _ = piCap_inv (piCap p₀) := by rw [hEq_q]
          _ = p₀ := hpiCap_left p₀ hp₀
    let swapCoord2 : Fin 3 → R3 → R3 := fun i x =>
      WithLp.toLp 2 (fun j : Fin 3 => x.ofLp (Equiv.swap i 2 j))
    have hCont_swap : ∀ i : Fin 3, Continuous (swapCoord2 i) := fun i =>
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_pi fun j => hCont_coord (Equiv.swap i 2 j))
    have hSwap_inv : ∀ (i : Fin 3) (x : R3), swapCoord2 i (swapCoord2 i x) = x := by
      intro i x; ext j; simp [swapCoord2, Equiv.swap_apply_self]
    have hSwap_Y : ∀ (i : Fin 3) (x : R3), x ∈ Y_cube → swapCoord2 i x ∈ Y_cube := by
      intro i x ⟨hcl, hnop⟩
      refine ⟨fun j => hcl (Equiv.swap i 2 j), fun hop => hnop fun j => ?_⟩
      simpa [swapCoord2, Equiv.swap_apply_self] using hop (Equiv.swap i 2 j)
    have hPunc_Ycube : HasPuncNhds Y_cube := by
      intro p₀ hp₀ U_amb hOpen_U hp₀_U
      have hExists_i : ∃ i : Fin 3, |p₀ i| = 1 := by
        by_contra hAll
        exact hp₀.2 fun i => lt_of_le_of_ne (hp₀.1 i) (fun h => hAll ⟨i, h⟩)
      obtain ⟨i, hi_abs⟩ := hExists_i
      let T : R3 → R3 := if 0 ≤ p₀ i then swapCoord2 i else fun x => reflectZ (swapCoord2 i x)
      let T_inv : R3 → R3 := if 0 ≤ p₀ i then swapCoord2 i else fun x => swapCoord2 i (reflectZ x)
      have hCont_T : Continuous T := by
        dsimp [T]; split_ifs
        · exact hCont_swap i
        · exact hCont_reflZ.comp (hCont_swap i)
      have hCont_Tinv : Continuous T_inv := by
        dsimp [T_inv]; split_ifs
        · exact hCont_swap i
        · exact (hCont_swap i).comp hCont_reflZ
      have hT_left : ∀ x : R3, T_inv (T x) = x := by
        intro x; dsimp only [T, T_inv]; split_ifs
        · exact hSwap_inv i x
        · dsimp; rw [hReflZ_inv, hSwap_inv]
      have hT_right : ∀ y : R3, T (T_inv y) = y := by
        intro y; dsimp only [T, T_inv]; split_ifs
        · exact hSwap_inv i y
        · dsimp; rw [hSwap_inv, hReflZ_inv]
      have hT_Y : ∀ x : R3, x ∈ Y_cube → T x ∈ Y_cube := by
        intro x hx; dsimp [T]; split_ifs
        · exact hSwap_Y i x hx
        · exact hReflZ_Y _ (hSwap_Y i x hx)
      have hTinv_Y : ∀ y : R3, y ∈ Y_cube → T_inv y ∈ Y_cube := by
        intro y hy; dsimp [T_inv]; split_ifs
        · exact hSwap_Y i y hy
        · exact hSwap_Y i _ (hReflZ_Y y hy)
      have hTp₀_2 : (T p₀) 2 = 1 := by
        dsimp [T]; split_ifs with hpos
        · have hval : (swapCoord2 i p₀) 2 = p₀ i := by
            change p₀ (Equiv.swap i 2 2) = p₀ i
            rw [Equiv.swap_apply_right]
          rw [hval]
          rwa [abs_of_nonneg hpos] at hi_abs
        · have hneg : p₀ i < 0 := not_le.mp hpos
          have hval : (reflectZ (swapCoord2 i p₀)) 2 = -p₀ i := by
            change -(p₀ (Equiv.swap i 2 2)) = -p₀ i
            rw [Equiv.swap_apply_right]
          rw [hval]
          rw [abs_of_neg hneg] at hi_abs
          exact hi_abs
      have hTp₀_cap : T p₀ ∈ Cap_plus := ⟨hT_Y p₀ hp₀, by rw [hTp₀_2]; norm_num⟩
      let U'_amb : Set R3 := (T_inv ⁻¹' U_amb) ∩ {y : R3 | 0 < y 2}
      have hOpen_U' : IsOpen U'_amb :=
        (hOpen_U.preimage hCont_Tinv).inter (isOpen_lt continuous_const (hCont_coord 2))
      have hTp₀_U' : T p₀ ∈ U'_amb := by
        refine ⟨?_, by change 0 < (T p₀) 2; rw [hTp₀_2]; norm_num⟩
        change T_inv (T p₀) ∈ U_amb
        rwa [hT_left]
      obtain ⟨B', V', hPre_B', hOpen_V', hTp₀_V', hB'_sub, hV'_sub⟩ :=
        hPunc_Cap (T p₀) hTp₀_cap U'_amb hOpen_U' hTp₀_U'
      refine ⟨T_inv '' B', T ⁻¹' (V' ∩ {y : R3 | 0 < y 2}),
        hPre_B'.image T_inv hCont_Tinv.continuousOn,
        (hOpen_V'.inter (isOpen_lt continuous_const (hCont_coord 2))).preimage hCont_T,
        ⟨hTp₀_V', by change 0 < (T p₀) 2; rw [hTp₀_2]; norm_num⟩, ?_, ?_⟩
      · rintro x ⟨y, hy, rfl⟩
        obtain ⟨⟨hy_cap, hy_U', _⟩, hy_ne⟩ := hB'_sub hy
        refine ⟨⟨hTinv_Y y hy_cap.1, hy_U'⟩, ?_⟩
        intro hEq
        have hEq_p : T_inv y = p₀ := hEq
        apply hy_ne
        calc y = T (T_inv y) := (hT_right y).symm
          _ = T p₀ := by rw [hEq_p]
      · rintro x ⟨⟨hx_Y, hx_V', hx_pos⟩, hx_ne⟩
        refine ⟨T x, hV'_sub ⟨⟨⟨hT_Y x hx_Y, le_of_lt hx_pos⟩, hx_V'⟩, ?_⟩, hT_left x⟩
        intro hEq
        have hEq_T : T x = T p₀ := hEq
        apply hx_ne
        calc x = T_inv (T x) := (hT_left x).symm
          _ = T_inv (T p₀) := by rw [hEq_T]
          _ = p₀ := hT_left p₀
    
    have hUnified : ∃ (Y : Set R3) (φ : (Fin N → ℝ) → R3) (ψ : R3 → (Fin N → ℝ)),
        IsPreconnected Y ∧ HasPuncNhds Y ∧
        ContinuousOn φ (surf2Carrier N tris) ∧ ContinuousOn ψ Y ∧
        Set.MapsTo φ (surf2Carrier N tris) Y ∧ Set.MapsTo ψ Y (surf2Carrier N tris) ∧
        (∀ w ∈ surf2Carrier N tris, ψ (φ w) = w) ∧ (∀ x ∈ Y, φ (ψ x) = x) := by
      rcases hHomeoOr with ⟨φ, ψ, h1, h2, h3, h4, h5, h6⟩ | ⟨φ, ψ, h1, h2, h3, h4, h5, h6⟩
      · exact ⟨Y_cube, φ, ψ, hPre_Ycube, hPunc_Ycube, h1, h2, h3, h4, h5, h6⟩
      · exact ⟨Cap_plus, φ, ψ, hPre_Cap, hPunc_Cap, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨Y, φ, ψ, hPre_Y, hPunc_Y, hCont_φ, hCont_ψ, hMaps_φ, hMaps_ψ, hLeft_φ, hRight_φ⟩ := hUnified
    have hSingle_mem : ∀ (f : Finset (Fin N)) (v : Fin N), v ∈ f →
        e_std v ∈ simplexCarrier N f := by
      intro f v hv
      exact ⟨he_std_nn v, he_std_sum v, fun i hi => he_std_ne (fun h => hi (h ▸ hv))⟩
    
    have hSkelConn : IsSimpleGraphConn (surf2Verts N tris) tris := by
      obtain ⟨f₀, hf₀_mem⟩ := List.exists_mem_of_ne_nil tris hNe
      obtain ⟨u₀, hu₀_f₀⟩ : f₀.Nonempty := Finset.card_pos.mp (by rw [hCard3 f₀ hf₀_mem]; omega)
      have hu₀_V : u₀ ∈ surf2Verts N tris :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, f₀, hf₀_mem, hu₀_f₀⟩
      refine ⟨⟨u₀, hu₀_V⟩, ?_⟩
      let R_skel := fun a b : Fin N => ∃ c ∈ tris, a ∈ c ∧ b ∈ c
      have hSymm_skel : ∀ a b, Relation.ReflTransGen R_skel a b → Relation.ReflTransGen R_skel b a := by
        intro a b hab
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨c, hc, h1, h2⟩
          exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨c, hc, h2, h1⟩) ih
      have hReach_u₀ : ∀ w ∈ surf2Verts N tris, Relation.ReflTransGen R_skel u₀ w := by
        intro u₁ hu₁_V
        by_contra hNotReach
        let C : Finset (Fin N) :=
          @Finset.filter _ (Relation.ReflTransGen R_skel u₀) (Classical.decPred _) (surf2Verts N tris)
        have hMemC : ∀ x : Fin N, x ∈ C ↔ x ∈ surf2Verts N tris ∧ Relation.ReflTransGen R_skel u₀ x := by
          intro x; exact @Finset.mem_filter _ _ (Classical.decPred _) _ x
        have hu₀_C : u₀ ∈ C := (hMemC u₀).mpr ⟨hu₀_V, Relation.ReflTransGen.refl⟩
        have hu₁_notC : u₁ ∉ C := fun h => hNotReach ((hMemC u₁).mp h).2
        have hPre_car : IsPreconnected (surf2Carrier N tris) := by
          have hCar_eq : ψ '' Y = surf2Carrier N tris := by
            ext w; constructor
            · rintro ⟨y, hy, rfl⟩; exact hMaps_ψ hy
            · intro hw; exact ⟨φ w, hMaps_φ hw, hLeft_φ w hw⟩
          rw [← hCar_eq]
          exact hPre_Y.image ψ hCont_ψ
        let sumC : (Fin N → ℝ) → ℝ := fun w => ∑ i ∈ C, w i
        have hCont_sumC : Continuous sumC :=
          continuous_finsetSum C fun i _ => continuous_apply i
        let U₁ : Set (Fin N → ℝ) := {w | 1 / 2 < sumC w}
        let U₂ : Set (Fin N → ℝ) := {w | sumC w < 1 / 2}
        have hOpen1 : IsOpen U₁ := isOpen_lt continuous_const hCont_sumC
        have hOpen2 : IsOpen U₂ := isOpen_lt hCont_sumC continuous_const
        have hDisj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun w hw1 hw2 => by
          change 1 / 2 < sumC w at hw1; change sumC w < 1 / 2 at hw2; linarith
        have hCover : surf2Carrier N tris ⊆ U₁ ∪ U₂ := by
          rintro w ⟨f, hf_mem, _, hw_sum, hw_supp⟩
          by_cases hfC : ∃ a ∈ f, a ∈ C
          · left
            rcases hfC with ⟨a, ha_f, ha_C⟩
            have hf_sub_C : f ⊆ C := by
              intro b hb_f
              have hb_V : b ∈ surf2Verts N tris :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ b, f, hf_mem, hb_f⟩
              exact (hMemC b).mpr ⟨hb_V,
                Relation.ReflTransGen.tail ((hMemC a).mp ha_C).2 ⟨f, hf_mem, ha_f, hb_f⟩⟩
            have h1 : sumC w = 1 := by
              dsimp [sumC]
              rw [← hw_sum]
              exact Finset.sum_subset (Finset.subset_univ C) fun i _ hiC =>
                hw_supp i (fun hif => hiC (hf_sub_C hif))
            change 1 / 2 < sumC w; linarith
          · right
            have h0 : sumC w = 0 := Finset.sum_eq_zero fun i hiC =>
              hw_supp i (fun hif => hfC ⟨i, hif, hiC⟩)
            change sumC w < 1 / 2; linarith
        have hw₀_car : e_std u₀ ∈ surf2Carrier N tris := ⟨f₀, hf₀_mem, hSingle_mem f₀ u₀ hu₀_f₀⟩
        have hw₀_U1 : e_std u₀ ∈ U₁ := by
          change 1 / 2 < ∑ i ∈ C, e_std u₀ i
          rw [Finset.sum_eq_single u₀ (fun b _ hbu => he_std_ne hbu) (fun h => absurd hu₀_C h),
              he_std_eq]
          norm_num
        have hSub1 := hPre_car.subset_left_of_subset_union hOpen1 hOpen2 hDisj hCover
          ⟨e_std u₀, hw₀_car, hw₀_U1⟩
        obtain ⟨_, f₁, hf₁_mem, hu₁_f₁⟩ := Finset.mem_filter.mp hu₁_V
        have hw₁_car : e_std u₁ ∈ surf2Carrier N tris := ⟨f₁, hf₁_mem, hSingle_mem f₁ u₁ hu₁_f₁⟩
        have hw₁_U2 : e_std u₁ ∈ U₂ := by
          change (∑ i ∈ C, e_std u₁ i) < 1 / 2
          rw [Finset.sum_eq_zero fun i hiC => he_std_ne (by rintro rfl; exact hu₁_notC hiC)]
          norm_num
        exact Set.disjoint_left.mp hDisj (hSub1 hw₁_car) hw₁_U2
      intro u hu v hv
      exact Relation.ReflTransGen.trans (hSymm_skel u₀ u (hReach_u₀ u hu)) (hReach_u₀ v hv)
    
    have hVertLinks : ∀ u ∈ surf2Verts N tris,
        let lkEdges := (tris.filter (fun f => decide (u ∈ f))).map (fun f => f \ {u})
        let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges N tris, u ∈ e) →
          (lkVerts.filter (fun w => (lkEdges.filter (fun s => decide (w ∈ s))).length = 1)).card = 2 ∧
          ∀ w ∈ lkVerts,
            (lkEdges.filter (fun s => decide (w ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (w ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges N tris, u ∈ e) →
          ∀ w ∈ lkVerts, (lkEdges.filter (fun s => decide (w ∈ s))).length = 2) := by
      intro u hu_V lkEdges lkVerts
      obtain ⟨_, f₀, hf₀_mem, hu_f₀⟩ := Finset.mem_filter.mp hu_V
      have hs_props : ∀ s ∈ lkEdges, s.card = 2 ∧ u ∉ s ∧ s ⊆ lkVerts := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
        obtain ⟨hf_mem, hu_dec⟩ := List.mem_filter.mp hf_filt
        have hu_f : u ∈ f := of_decide_eq_true hu_dec
        refine ⟨?_, by simp, ?_⟩
        · rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu_f, hCard3 f hf_mem]
        · intro w hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, f \ {u}, hs, hw⟩
      have hu_not_lk : u ∉ lkVerts := by
        intro hu_lk
        obtain ⟨_, s, hs, hu_s⟩ := Finset.mem_filter.mp hu_lk
        exact (hs_props s hs).2.1 hu_s
      have hs₀_mem : f₀ \ {u} ∈ lkEdges :=
        List.mem_map.mpr ⟨f₀, List.mem_filter.mpr ⟨hf₀_mem, decide_eq_true hu_f₀⟩, rfl⟩
      obtain ⟨w₀, hw₀_s₀⟩ : (f₀ \ {u}).Nonempty :=
        Finset.card_pos.mp (by rw [(hs_props _ hs₀_mem).1]; omega)
      have hw₀_lk : w₀ ∈ lkVerts := (hs_props _ hs₀_mem).2.2 hw₀_s₀
      
      have hLkConn : IsSimpleGraphConn lkVerts lkEdges := by
        refine ⟨⟨w₀, hw₀_lk⟩, ?_⟩
        let R_lk := fun a b : Fin N => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s
        have hSymm_lk : ∀ a b, Relation.ReflTransGen R_lk a b → Relation.ReflTransGen R_lk b a := by
          intro a b hab
          induction hab with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            rcases hstep with ⟨s, hs, h1, h2⟩
            exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨s, hs, h2, h1⟩) ih
        have hReach_w₀ : ∀ w ∈ lkVerts, Relation.ReflTransGen R_lk w₀ w := by
          intro w₁ hw₁_lk
          by_contra hNotReach
          let C : Finset (Fin N) :=
            @Finset.filter _ (Relation.ReflTransGen R_lk w₀) (Classical.decPred _) lkVerts
          let D : Finset (Fin N) := lkVerts \ C
          have hMemC : ∀ x : Fin N, x ∈ C ↔ x ∈ lkVerts ∧ Relation.ReflTransGen R_lk w₀ x := by
            intro x; exact @Finset.mem_filter _ _ (Classical.decPred _) _ x
          have hw₀_C : w₀ ∈ C := (hMemC w₀).mpr ⟨hw₀_lk, Relation.ReflTransGen.refl⟩
          have hw₁_notC : w₁ ∉ C := fun h => hNotReach ((hMemC w₁).mp h).2
          have hw₁_D : w₁ ∈ D := Finset.mem_sdiff.mpr ⟨hw₁_lk, hw₁_notC⟩
          let e_u : Fin N → ℝ := e_std u
          have he_u_car : e_u ∈ surf2Carrier N tris := ⟨f₀, hf₀_mem, hSingle_mem f₀ u hu_f₀⟩
          let p₀ : R3 := φ e_u
          have hp₀_Y : p₀ ∈ Y := hMaps_φ he_u_car
          have hψ_p₀ : ψ p₀ = e_u := hLeft_φ e_u he_u_car
          obtain ⟨U_amb, hOpen_Uamb, hp₀_Uamb, hUamb_pos⟩ :=
            continuousOn_iff.mp hCont_ψ p₀ hp₀_Y {w : Fin N → ℝ | 0 < w u}
              (isOpen_lt continuous_const (continuous_apply u))
              (by change 0 < (ψ p₀) u; rw [hψ_p₀]; dsimp [e_u]; rw [he_std_eq]; norm_num)
          obtain ⟨B_star, V_amb, hPre_Bstar, hOpen_Vamb, hp₀_Vamb, hBstar_sub, hVamb_sub⟩ :=
            hPunc_Y p₀ hp₀_Y U_amb hOpen_Uamb hp₀_Uamb
          let sumC : (Fin N → ℝ) → ℝ := fun w => ∑ i ∈ C, w i
          let sumD : (Fin N → ℝ) → ℝ := fun w => ∑ i ∈ D, w i
          let O_C : Set (Fin N → ℝ) := {w | sumD w < sumC w}
          let O_D : Set (Fin N → ℝ) := {w | sumC w < sumD w}
          have hOpen_OC : IsOpen O_C :=
            isOpen_lt (continuous_finsetSum D fun i _ => continuous_apply i)
                      (continuous_finsetSum C fun i _ => continuous_apply i)
          have hOpen_OD : IsOpen O_D :=
            isOpen_lt (continuous_finsetSum C fun i _ => continuous_apply i)
                      (continuous_finsetSum D fun i _ => continuous_apply i)
          have hDisj_OCD : Disjoint O_C O_D := Set.disjoint_left.mpr fun w h1 h2 => by
            change sumD w < sumC w at h1; change sumC w < sumD w at h2; linarith
          have hBstar_Y : B_star ⊆ Y := fun y hy => (hBstar_sub hy).1.1
          have hCover_B : ψ '' B_star ⊆ O_C ∪ O_D := by
            rintro _ ⟨y, hy_B, rfl⟩
            obtain ⟨⟨hy_Y, hy_U⟩, hy_ne⟩ := hBstar_sub hy_B
            have hw_u_pos : 0 < (ψ y) u := hUamb_pos ⟨hy_U, hy_Y⟩
            obtain ⟨f, hf_mem, hw_nn, hw_sum, hw_supp⟩ := hMaps_ψ hy_Y
            have hu_f : u ∈ f := by
              by_contra hnu; have := hw_supp u hnu; linarith
            let s := f \ {u}
            have hs_lk : s ∈ lkEdges :=
              List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_mem, decide_eq_true hu_f⟩, rfl⟩
            have hf_ins : insert u s = f := by
              dsimp [s]; rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hu_f]
            have hw_ne_eu : ψ y ≠ e_u := by
              intro hEq
              apply hy_ne
              calc y = φ (ψ y) := (hRight_φ y hy_Y).symm
                _ = φ e_u := by rw [hEq]
            have hSum_s_pos : 0 < ∑ i ∈ s, ψ y i := by
              have h1 : (ψ y) u + ∑ i ∈ s, ψ y i = 1 := by
                rw [← Finset.sum_insert (hs_props s hs_lk).2.1, hf_ins, ← hw_sum]
                exact Finset.sum_subset (Finset.subset_univ f) fun i _ hif => hw_supp i hif
              have hnn : 0 ≤ ∑ i ∈ s, ψ y i := Finset.sum_nonneg fun i _ => hw_nn i
              rcases lt_or_eq_of_le hnn with hpos | hzero
              · exact hpos
              · exfalso
                have hs0 : ∀ i ∈ s, ψ y i = 0 :=
                  (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw_nn i).mp hzero.symm
                have hwu1 : ψ y u = 1 := by linarith
                apply hw_ne_eu
                ext i
                by_cases hiu : i = u
                · subst hiu; dsimp [e_u]; rw [hwu1, he_std_eq]
                · rw [show e_u i = 0 from he_std_ne hiu]
                  by_cases his : i ∈ s
                  · exact hs0 i his
                  · exact hw_supp i (by rw [← hf_ins]; simp [hiu, his])
            by_cases hsC : ∃ a ∈ s, a ∈ C
            · left
              rcases hsC with ⟨a, ha_s, ha_C⟩
              have hs_sub_C : s ⊆ C := fun b hb_s =>
                (hMemC b).mpr ⟨(hs_props s hs_lk).2.2 hb_s,
                  Relation.ReflTransGen.tail ((hMemC a).mp ha_C).2 ⟨s, hs_lk, ha_s, hb_s⟩⟩
              have hD0 : sumD (ψ y) = 0 := Finset.sum_eq_zero fun i hiD => by
                have hi_lk : i ∈ lkVerts := (Finset.mem_sdiff.mp hiD).1
                have hi_notC : i ∉ C := (Finset.mem_sdiff.mp hiD).2
                have hiu : i ≠ u := fun h => hu_not_lk (h ▸ hi_lk)
                have his : i ∉ s := fun h => hi_notC (hs_sub_C h)
                exact hw_supp i (by rw [← hf_ins]; simp [hiu, his])
              have hCle : ∑ i ∈ s, ψ y i ≤ sumC (ψ y) :=
                Finset.sum_le_sum_of_subset_of_nonneg hs_sub_C fun i _ _ => hw_nn i
              change sumD (ψ y) < sumC (ψ y); linarith
            · right
              have hs_sub_D : s ⊆ D := fun b hb_s =>
                Finset.mem_sdiff.mpr ⟨(hs_props s hs_lk).2.2 hb_s, fun hbC => hsC ⟨b, hb_s, hbC⟩⟩
              have hC0 : sumC (ψ y) = 0 := Finset.sum_eq_zero fun i hiC => by
                have hi_lk : i ∈ lkVerts := ((hMemC i).mp hiC).1
                have hiu : i ≠ u := fun h => hu_not_lk (h ▸ hi_lk)
                have his : i ∉ s := fun h => hsC ⟨i, h, hiC⟩
                exact hw_supp i (by rw [← hf_ins]; simp [hiu, his])
              have hDle : ∑ i ∈ s, ψ y i ≤ sumD (ψ y) :=
                Finset.sum_le_sum_of_subset_of_nonneg hs_sub_D fun i _ _ => hw_nn i
              change sumC (ψ y) < sumD (ψ y); linarith
          have hRayHit : ∀ z ∈ lkVerts, ∃ w ∈ ψ '' B_star,
              ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ w = (1 - t₀) • e_u + t₀ • e_std z := by
            intro z hz_lk
            have hzu : z ≠ u := fun h => hu_not_lk (h ▸ hz_lk)
            obtain ⟨_, s_z, hs_z, hz_s⟩ := Finset.mem_filter.mp hz_lk
            rcases List.mem_map.mp hs_z with ⟨f_z, hfz_filt, hs_eq⟩
            obtain ⟨hfz_mem, huz_dec⟩ := List.mem_filter.mp hfz_filt
            have hu_fz : u ∈ f_z := of_decide_eq_true huz_dec
            have hz_fz : z ∈ f_z := by rw [← hs_eq] at hz_s; exact (Finset.mem_sdiff.mp hz_s).1
            let γ_z : ℝ → (Fin N → ℝ) := fun t => (1 - t) • e_u + t • e_std z
            have hCont_γz : Continuous γ_z :=
              ((continuous_const.sub continuous_id).smul continuous_const).add
                (continuous_id.smul continuous_const)
            have hγz_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ_z t ∈ surf2Carrier N tris := by
              intro t ⟨ht0, ht1⟩
              refine ⟨f_z, hfz_mem, fun i => ?_, ?_, fun i hi => ?_⟩
              · change 0 ≤ (1 - t) * e_std u i + t * e_std z i
                exact add_nonneg (mul_nonneg (by linarith) (he_std_nn u i))
                                 (mul_nonneg ht0 (he_std_nn z i))
              · simp only [γ_z, e_u, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                  Finset.sum_add_distrib, ← Finset.mul_sum, he_std_sum]
                ring
              · change (1 - t) * e_std u i + t * e_std z i = 0
                have hiu : i ≠ u := fun h => hi (h ▸ hu_fz)
                have hiz : i ≠ z := fun h => hi (h ▸ hz_fz)
                rw [he_std_ne hiu, he_std_ne hiz]; ring
            have hCont_comp : ContinuousOn (φ ∘ γ_z) (Set.Icc (0 : ℝ) 1) :=
              hCont_φ.comp hCont_γz.continuousOn hγz_mem
            have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
            have hγz0 : γ_z 0 = e_u := by dsimp [γ_z]; simp
            obtain ⟨U_t, hOpen_Ut, h0_Ut, hUt_sub⟩ :=
              continuousOn_iff.mp hCont_comp 0 h0_mem V_amb hOpen_Vamb
                (by change φ (γ_z 0) ∈ V_amb; rw [hγz0]; exact hp₀_Vamb)
            obtain ⟨δ_t, hδt_pos, hBall_t⟩ := Metric.isOpen_iff.mp hOpen_Ut 0 h0_Ut
            let t₀ := min (δ_t / 2) (1 / 2)
            have ht₀_pos : 0 < t₀ := lt_min (by linarith) (by norm_num)
            have ht₀_lt1 : t₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
            have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht₀_pos, le_of_lt ht₀_lt1⟩
            have ht₀_Ut : t₀ ∈ U_t := hBall_t (by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
              exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
            have hy_V : φ (γ_z t₀) ∈ V_amb := hUt_sub ⟨ht₀_Ut, ht₀_Icc⟩
            have hy_Y : φ (γ_z t₀) ∈ Y := hMaps_φ (hγz_mem t₀ ht₀_Icc)
            have hy_ne : φ (γ_z t₀) ≠ p₀ := by
              intro hEq
              have hw_eq : γ_z t₀ = e_u := by
                calc γ_z t₀ = ψ (φ (γ_z t₀)) := (hLeft_φ _ (hγz_mem t₀ ht₀_Icc)).symm
                  _ = ψ p₀ := by rw [hEq]
                  _ = e_u := hψ_p₀
              have hval := congrFun hw_eq z
              simp only [γ_z, e_u, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                he_std_ne hzu, he_std_eq] at hval
              linarith
            have hy_B : φ (γ_z t₀) ∈ B_star := hVamb_sub ⟨⟨hy_Y, hy_V⟩, hy_ne⟩
            exact ⟨γ_z t₀, ⟨φ (γ_z t₀), hy_B, hLeft_φ _ (hγz_mem t₀ ht₀_Icc)⟩,
              t₀, ht₀_pos, ht₀_lt1, rfl⟩
          obtain ⟨w_hit0, hw_hit0_B, t₀, ht₀_pos, _, hw_hit0_eq⟩ := hRayHit w₀ hw₀_lk
          have hw_hit0_OC : w_hit0 ∈ O_C := by
            change sumD w_hit0 < sumC w_hit0
            rw [hw_hit0_eq]
            have hD0 : sumD ((1 - t₀) • e_u + t₀ • e_std w₀) = 0 :=
              Finset.sum_eq_zero fun i hiD => by
                have hiu : i ≠ u := fun h => hu_not_lk (h ▸ (Finset.mem_sdiff.mp hiD).1)
                have hiw₀ : i ≠ w₀ := fun h => (Finset.mem_sdiff.mp hiD).2 (h ▸ hw₀_C)
                simp [e_u, he_std_ne hiu, he_std_ne hiw₀]
            have hCt : sumC ((1 - t₀) • e_u + t₀ • e_std w₀) = t₀ := by
              dsimp [sumC]
              rw [Finset.sum_eq_single w₀]
              · have hwu : w₀ ≠ u := fun h => hu_not_lk (h ▸ hw₀_lk)
                simp [e_u, he_std_ne hwu, he_std_eq]
              · intro b hbC hbw₀
                have hbu : b ≠ u := fun h => hu_not_lk (h ▸ ((hMemC b).mp hbC).1)
                simp [e_u, he_std_ne hbu, he_std_ne hbw₀]
              · intro h; exact absurd hw₀_C h
            linarith
          obtain ⟨w_hit1, hw_hit1_B, t₁, ht₁_pos, _, hw_hit1_eq⟩ := hRayHit w₁ hw₁_lk
          have hw_hit1_OD : w_hit1 ∈ O_D := by
            change sumC w_hit1 < sumD w_hit1
            rw [hw_hit1_eq]
            have hC0 : sumC ((1 - t₁) • e_u + t₁ • e_std w₁) = 0 :=
              Finset.sum_eq_zero fun i hiC => by
                have hiu : i ≠ u := fun h => hu_not_lk (h ▸ ((hMemC i).mp hiC).1)
                have hiw₁ : i ≠ w₁ := fun h => hw₁_notC (h ▸ hiC)
                simp [e_u, he_std_ne hiu, he_std_ne hiw₁]
            have hDt : sumD ((1 - t₁) • e_u + t₁ • e_std w₁) = t₁ := by
              dsimp [sumD]
              rw [Finset.sum_eq_single w₁]
              · have hwu : w₁ ≠ u := fun h => hu_not_lk (h ▸ hw₁_lk)
                simp [e_u, he_std_ne hwu, he_std_eq]
              · intro b hbD hbw₁
                have hbu : b ≠ u := fun h => hu_not_lk (h ▸ (Finset.mem_sdiff.mp hbD).1)
                simp [e_u, he_std_ne hbu, he_std_ne hbw₁]
              · intro h; exact absurd hw₁_D h
            linarith
          have hPre_img : IsPreconnected (ψ '' B_star) :=
            hPre_Bstar.image ψ (hCont_ψ.mono hBstar_Y)
          have hSub_OC := hPre_img.subset_left_of_subset_union hOpen_OC hOpen_OD hDisj_OCD
            hCover_B ⟨w_hit0, hw_hit0_B, hw_hit0_OC⟩
          exact Set.disjoint_left.mp hDisj_OCD (hSub_OC hw_hit1_B) hw_hit1_OD
        intro a ha b hb
        exact Relation.ReflTransGen.trans (hSymm_lk w₀ a (hReach_w₀ a ha)) (hReach_w₀ b hb)
      
      have hLkEdges_nodup : lkEdges.Nodup := by
        let L_u := tris.filter (fun f => decide (u ∈ f))
        have hLu_nodup : L_u.Nodup := hNodup.sublist List.filter_sublist
        dsimp [lkEdges]
        rw [List.nodup_map_iff_inj_on hLu_nodup]
        intro f₁ hf₁ f₂ hf₂ hEq
        have hu₁ : u ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
        have hu₂ : u ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
        calc f₁ = insert u (f₁ \ {u}) := by
              rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hu₁]
          _ = insert u (f₂ \ {u}) := by rw [hEq]
          _ = f₂ := by
              rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hu₂]
      have hPairSubIff : ∀ (w : Fin N) (f : Finset (Fin N)), w ≠ u →
          ((w ∈ f \ {u} ∧ u ∈ f) ↔ ({u, w} : Finset (Fin N)) ⊆ f) := by
        intro w f hwu
        constructor
        · rintro ⟨hw_in, hu_in⟩ x hx
          rcases Finset.mem_insert.mp hx with rfl | hxw
          · exact hu_in
          · rw [Finset.mem_singleton.mp hxw]; exact (Finset.mem_sdiff.mp hw_in).1
        · intro hsub
          exact ⟨Finset.mem_sdiff.mpr ⟨hsub (by simp), by simp [hwu]⟩, hsub (by simp)⟩
      have hDegEq : ∀ w ∈ lkVerts,
          ({u, w} : Finset (Fin N)) ∈ surf2Edges N tris ∧
          (lkEdges.filter (fun s => decide (w ∈ s))).length =
            (tris.filter (fun f => decide (({u, w} : Finset (Fin N)) ⊆ f))).length := by
        intro w hw_lk
        have hwu : w ≠ u := fun h => hu_not_lk (h ▸ hw_lk)
        obtain ⟨_, s_w, hs_w, hw_sw⟩ := Finset.mem_filter.mp hw_lk
        rcases List.mem_map.mp hs_w with ⟨f_w, hfw_filt, rfl⟩
        obtain ⟨hfw_mem, hufw_dec⟩ := List.mem_filter.mp hfw_filt
        have hu_fw : u ∈ f_w := of_decide_eq_true hufw_dec
        have huw_sub_fw : ({u, w} : Finset (Fin N)) ⊆ f_w :=
          (hPairSubIff w f_w hwu).mp ⟨hw_sw, hu_fw⟩
        have huw_edge : ({u, w} : Finset (Fin N)) ∈ surf2Edges N tris :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hwu.symm, f_w, hfw_mem, huw_sub_fw⟩
        refine ⟨huw_edge, ?_⟩
        dsimp [lkEdges]
        rw [List.filter_map, List.length_map, List.filter_filter]
        congr 1
        refine List.filter_congr fun f _ => ?_
        rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
        exact hPairSubIff w f hwu
      have hDeg12 : ∀ w ∈ lkVerts,
          (lkEdges.filter (fun s => decide (w ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (w ∈ s))).length = 2 := by
        intro w hw_lk
        obtain ⟨huw_e, hlen⟩ := hDegEq w hw_lk
        rw [hlen]
        exact hEdgeMult _ huw_e
      have hDeg1_iff : ∀ w ∈ lkVerts,
          (lkEdges.filter (fun s => decide (w ∈ s))).length = 1 ↔
            ({u, w} : Finset (Fin N)) ∈ surf2BdryEdges N tris := by
        intro w hw_lk
        obtain ⟨huw_e, hlen⟩ := hDegEq w hw_lk
        rw [hlen]
        exact ⟨fun h1 => Finset.mem_filter.mpr ⟨huw_e, h1⟩, fun hb => (Finset.mem_filter.mp hb).2⟩
      refine ⟨hLkConn, ?_, ?_⟩
      · rintro ⟨e₀, he₀_bdry, hu_e₀⟩
        refine ⟨?_, hDeg12⟩
        have he₀_edge : e₀ ∈ surf2Edges N tris := (Finset.mem_filter.mp he₀_bdry).1
        obtain ⟨_, he₀_card2, f_e, hfe_mem, he₀_sub⟩ := Finset.mem_filter.mp he₀_edge
        have hcard_er : (e₀.erase u).card = 1 := by
          rw [Finset.card_erase_of_mem hu_e₀, he₀_card2]
        obtain ⟨w_b, hw_b_eq⟩ := Finset.card_eq_one.mp hcard_er
        have hw_b_mem_er : w_b ∈ e₀.erase u := by rw [hw_b_eq]; exact Finset.mem_singleton_self w_b
        have hw_bu : w_b ≠ u := Finset.ne_of_mem_erase hw_b_mem_er
        have he₀_pair : ({u, w_b} : Finset (Fin N)) = e₀ := by
          rw [← hw_b_eq, Finset.insert_erase hu_e₀]
        have hw_b_lk : w_b ∈ lkVerts := by
          have hs_fe : f_e \ {u} ∈ lkEdges :=
            List.mem_map.mpr ⟨f_e, List.mem_filter.mpr ⟨hfe_mem, decide_eq_true (he₀_sub hu_e₀)⟩, rfl⟩
          exact (hs_props _ hs_fe).2.2
            (Finset.mem_sdiff.mpr ⟨he₀_sub (Finset.mem_of_mem_erase hw_b_mem_er), by simp [hw_bu]⟩)
        let D₁ := lkVerts.filter (fun w => (lkEdges.filter (fun s => decide (w ∈ s))).length = 1)
        let D₂ := lkVerts.filter (fun w => ¬ ((lkEdges.filter (fun s => decide (w ∈ s))).length = 1))
        have hw_b_D1 : w_b ∈ D₁ := Finset.mem_filter.mpr
          ⟨hw_b_lk, (hDeg1_iff w_b hw_b_lk).mpr (by rwa [he₀_pair])⟩
        have hD1_pos : 1 ≤ D₁.card := Finset.card_pos.mpr ⟨w_b, hw_b_D1⟩
        let E_u : Finset (Finset (Fin N)) := lkEdges.toFinset
        have hDeg_eq_card : ∀ w : Fin N,
            (lkEdges.filter (fun s => decide (w ∈ s))).length = (E_u.filter (fun s => w ∈ s)).card := by
          intro w
          have hnd : (lkEdges.filter (fun s => decide (w ∈ s))).Nodup := hLkEdges_nodup.filter _
          rw [← List.toFinset_card_of_nodup hnd]
          congr 1
          ext s; simp [E_u]
        have hSum_inc : ∑ w ∈ lkVerts, (E_u.filter (fun s => w ∈ s)).card = 2 * E_u.card := by
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
          have hInner : ∀ s ∈ E_u, (∑ w ∈ lkVerts, if w ∈ s then 1 else 0) = 2 := by
            intro s hs_Eu
            have hs_lk : s ∈ lkEdges := List.mem_toFinset.mp hs_Eu
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (hs_props s hs_lk).2.2, (hs_props s hs_lk).1]
          rw [Finset.sum_congr rfl hInner, Finset.sum_const, smul_eq_mul, mul_comm]
        have hSum_split : D₁.card + 2 * D₂.card = 2 * E_u.card := by
          rw [← hSum_inc]
          simp_rw [← hDeg_eq_card]
          rw [← Finset.sum_filter_add_sum_filter_not lkVerts
            (fun w => (lkEdges.filter (fun s => decide (w ∈ s))).length = 1)]
          have hS1 : (∑ w ∈ D₁, (lkEdges.filter (fun s => decide (w ∈ s))).length) = D₁.card := by
            have h1 : ∀ w ∈ D₁, (lkEdges.filter (fun s => decide (w ∈ s))).length = 1 :=
              fun w hw => (Finset.mem_filter.mp hw).2
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
          have hS2 : (∑ w ∈ D₂, (lkEdges.filter (fun s => decide (w ∈ s))).length) = 2 * D₂.card := by
            have h2 : ∀ w ∈ D₂, (lkEdges.filter (fun s => decide (w ∈ s))).length = 2 := by
              intro w hw
              obtain ⟨hw_lk, hw_n1⟩ := Finset.mem_filter.mp hw
              rcases hDeg12 w hw_lk with h1 | h2
              · exact absurd h1 hw_n1
              · exact h2
            rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
          dsimp [D₁, D₂] at hS1 hS2
          rw [hS1, hS2]
        have hCard_part : D₁.card + D₂.card = lkVerts.card := by
          have h := Finset.sum_filter_add_sum_filter_not lkVerts
            (fun w => (lkEdges.filter (fun s => decide (w ∈ s))).length = 1) (fun _ => (1 : ℕ))
          simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
          exact h
        have hStepEdge : ∀ (S : Finset (Fin N)) (x : Fin N),
            w_b ∈ S → Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) w_b x →
            x ∉ S → ∃ a b : Fin N, (∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) ∧ a ∈ S ∧ b ∉ S := by
          intro S x hwb_S hPath
          induction hPath with
          | refl => intro hx; exact absurd hwb_S hx
          | @tail b c _ hbc ih =>
            intro hc_notS
            by_cases hbS : b ∈ S
            · exact ⟨b, c, hbc, hbS, hc_notS⟩
            · exact ih hbS
        have hGrowth : ∀ (k : ℕ) (S : Finset (Fin N)),
            w_b ∈ S → S ⊆ lkVerts → (lkVerts \ S).card = k →
            S.card ≤ (E_u.filter (fun s => s ⊆ S)).card + 1 →
            lkVerts.card ≤ E_u.card + 1 := by
          intro k
          induction k with
          | zero =>
            intro S _ hS_sub hrem hS_le
            have hEmpty : lkVerts \ S = ∅ := Finset.card_eq_zero.mp hrem
            have hEqS : S = lkVerts :=
              Finset.Subset.antisymm hS_sub (Finset.sdiff_eq_empty_iff_subset.mp hEmpty)
            rw [← hEqS]
            exact le_trans hS_le (Nat.add_le_add_right (Finset.card_filter_le _ _) 1)
          | succ m ih =>
            intro S hwb_S hS_sub hrem hS_le
            obtain ⟨z, hz_diff⟩ : (lkVerts \ S).Nonempty :=
              Finset.card_pos.mp (by rw [hrem]; omega)
            obtain ⟨hz_lk, hz_notS⟩ := Finset.mem_sdiff.mp hz_diff
            obtain ⟨a, b, ⟨s₀, hs₀_lk, ha_s₀, hb_s₀⟩, ha_S, hb_notS⟩ :=
              hStepEdge S z hwb_S (hLkConn.2 w_b hw_b_lk z hz_lk) hz_notS
            have hb_lk : b ∈ lkVerts := (hs_props s₀ hs₀_lk).2.2 hb_s₀
            have hab_ne : a ≠ b := fun h => hb_notS (h ▸ ha_S)
            have hs₀_eq : s₀ = ({a, b} : Finset (Fin N)) := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · intro y hy; rcases Finset.mem_insert.mp hy with rfl | hyb
                · exact ha_s₀
                · rw [Finset.mem_singleton.mp hyb]; exact hb_s₀
              · rw [(hs_props s₀ hs₀_lk).1, Finset.card_pair hab_ne]
            let S' := insert b S
            have hs₀_Eu : s₀ ∈ E_u := List.mem_toFinset.mpr hs₀_lk
            have hs₀_sub_S' : s₀ ⊆ S' := by
              rw [hs₀_eq]
              intro y hy; rcases Finset.mem_insert.mp hy with rfl | hyb
              · exact Finset.mem_insert_of_mem ha_S
              · rw [Finset.mem_singleton.mp hyb]; exact Finset.mem_insert_self b S
            have hs₀_not_sub_S : ¬ (s₀ ⊆ S) := fun hsub => hb_notS (hsub hb_s₀)
            have hs₀_not_filt : s₀ ∉ E_u.filter (fun s => s ⊆ S) := by simp [hs₀_not_sub_S]
            have hcard_ins_filt : (insert s₀ (E_u.filter (fun s => s ⊆ S))).card =
                (E_u.filter (fun s => s ⊆ S)).card + 1 := by simp [hs₀_not_filt]
            have hFilt_lt : (E_u.filter (fun s => s ⊆ S)).card + 1 ≤
                (E_u.filter (fun s => s ⊆ S')).card := by
              rw [← hcard_ins_filt]
              refine Finset.card_le_card fun s hs => ?_
              rcases Finset.mem_insert.mp hs with rfl | hs_old
              · exact Finset.mem_filter.mpr ⟨hs₀_Eu, hs₀_sub_S'⟩
              · obtain ⟨hs_in, hs_sub⟩ := Finset.mem_filter.mp hs_old
                exact Finset.mem_filter.mpr ⟨hs_in, hs_sub.trans (Finset.subset_insert b S)⟩
            have hDiff_eq : lkVerts \ S' = (lkVerts \ S).erase b := by
              ext y; simp [S']; tauto
            have hrem' : (lkVerts \ S').card = m := by
              rw [hDiff_eq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hb_lk, hb_notS⟩), hrem]
              omega
            have hcard_S' : S'.card = S.card + 1 := by dsimp [S']; simp [hb_notS]
            exact ih S' (Finset.mem_insert_of_mem hwb_S) (Finset.insert_subset hb_lk hS_sub) hrem'
              (by omega)
        have hV_le_E : lkVerts.card ≤ E_u.card + 1 :=
          hGrowth (lkVerts \ {w_b}).card {w_b} (Finset.mem_singleton_self w_b)
            (Finset.singleton_subset_iff.mpr hw_b_lk) rfl (by simp)
        change D₁.card = 2
        omega
      · intro hNoBdry w hw_lk
        rcases hDeg12 w hw_lk with h1 | h2
        · exfalso
          exact hNoBdry ⟨{u, w}, (hDeg1_iff w hw_lk).mp h1, Finset.mem_insert_self u {w}⟩
        · exact h2
    
    have hBdryDeg2 : ∀ u : Fin N, (∃ e ∈ surf2BdryEdges N tris, u ∈ e) →
        ((surf2BdryEdges N tris).filter (fun e => u ∈ e)).card = 2 := by
      intro u ⟨e₀, he₀_bdry, hu_e₀⟩
      obtain ⟨_, _, f₀, hf₀_mem, he₀_sub⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp he₀_bdry).1
      have hu_V : u ∈ surf2Verts N tris :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, f₀, hf₀_mem, he₀_sub hu_e₀⟩
      let lkEdges := (tris.filter (fun f => decide (u ∈ f))).map (fun f => f \ {u})
      let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
      let D₁ := lkVerts.filter (fun w => (lkEdges.filter (fun s => decide (w ∈ s))).length = 1)
      have hD1_card : D₁.card = 2 := ((hVertLinks u hu_V).2.1 ⟨e₀, he₀_bdry, hu_e₀⟩).1
      have hu_not_lk : u ∉ lkVerts := by
        intro hu_lk
        obtain ⟨_, s, hs, hu_s⟩ := Finset.mem_filter.mp hu_lk
        rcases List.mem_map.mp hs with ⟨f, _, rfl⟩
        exact (Finset.mem_sdiff.mp hu_s).2 (Finset.mem_singleton_self u)
      have hPairSubIff : ∀ (w : Fin N) (f : Finset (Fin N)), w ≠ u →
          ((w ∈ f \ {u} ∧ u ∈ f) ↔ ({u, w} : Finset (Fin N)) ⊆ f) := by
        intro w f hwu
        constructor
        · rintro ⟨hw_in, hu_in⟩ x hx
          rcases Finset.mem_insert.mp hx with rfl | hxw
          · exact hu_in
          · rw [Finset.mem_singleton.mp hxw]; exact (Finset.mem_sdiff.mp hw_in).1
        · intro hsub
          exact ⟨Finset.mem_sdiff.mpr ⟨hsub (by simp), by simp [hwu]⟩, hsub (by simp)⟩
      have hImgEq : D₁.image (fun w => ({u, w} : Finset (Fin N))) =
          (surf2BdryEdges N tris).filter (fun e => u ∈ e) := by
        ext e; constructor
        · intro he_img
          rcases Finset.mem_image.mp he_img with ⟨w, hw_D1, rfl⟩
          obtain ⟨hw_lk, hw_deg1⟩ := Finset.mem_filter.mp hw_D1
          have hwu : w ≠ u := fun h => hu_not_lk (h ▸ hw_lk)
          obtain ⟨_, s_w, hs_w, hw_sw⟩ := Finset.mem_filter.mp hw_lk
          rcases List.mem_map.mp hs_w with ⟨f_w, hfw_filt, rfl⟩
          obtain ⟨hfw_mem, hufw_dec⟩ := List.mem_filter.mp hfw_filt
          have hu_fw : u ∈ f_w := of_decide_eq_true hufw_dec
          have huw_edge : ({u, w} : Finset (Fin N)) ∈ surf2Edges N tris :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hwu.symm, f_w, hfw_mem,
              (hPairSubIff w f_w hwu).mp ⟨hw_sw, hu_fw⟩⟩
          have hlen_eq : (tris.filter (fun f => decide (({u, w} : Finset (Fin N)) ⊆ f))).length = 1 := by
            rw [← hw_deg1]
            dsimp [lkEdges]
            rw [List.filter_map, List.length_map, List.filter_filter]
            congr 1
            refine List.filter_congr fun f _ => ?_
            rw [Bool.eq_iff_iff]
            simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
            exact (hPairSubIff w f hwu).symm
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huw_edge, hlen_eq⟩,
            Finset.mem_insert_self u {w}⟩
        · intro he_filt
          obtain ⟨he_bdry, hu_e⟩ := Finset.mem_filter.mp he_filt
          obtain ⟨he_edge, he_len1⟩ := Finset.mem_filter.mp he_bdry
          obtain ⟨_, he_card2, f_e, hfe_mem, he_sub⟩ := Finset.mem_filter.mp he_edge
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp
            (by rw [Finset.card_erase_of_mem hu_e, he_card2] : (e.erase u).card = 1)
          have hw_er : w ∈ e.erase u := by rw [hw_eq]; exact Finset.mem_singleton_self w
          have hwu : w ≠ u := Finset.ne_of_mem_erase hw_er
          have he_pair : ({u, w} : Finset (Fin N)) = e := by
            rw [← hw_eq, Finset.insert_erase hu_e]
          have hw_lk : w ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ w, f_e \ {u},
            List.mem_map.mpr ⟨f_e, List.mem_filter.mpr ⟨hfe_mem, decide_eq_true (he_sub hu_e)⟩, rfl⟩,
            Finset.mem_sdiff.mpr ⟨he_sub (Finset.mem_of_mem_erase hw_er), by simp [hwu]⟩⟩
          have hw_deg1 : (lkEdges.filter (fun s => decide (w ∈ s))).length = 1 := by
            rw [← he_len1, ← he_pair]
            dsimp [lkEdges]
            rw [List.filter_map, List.length_map, List.filter_filter]
            congr 1
            refine List.filter_congr fun f _ => ?_
            rw [Bool.eq_iff_iff]
            simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
            exact hPairSubIff w f hwu
          exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw_lk, hw_deg1⟩, he_pair⟩
      rw [← hImgEq, Finset.card_image_of_injOn, hD1_card]
      intro w₁ hw₁ w₂ _ hEq
      dsimp at hEq
      have hw₁u : w₁ ≠ u := fun h => hu_not_lk (h ▸ (Finset.mem_filter.mp hw₁).1)
      have hw₁_in : w₁ ∈ ({u, w₂} : Finset (Fin N)) := by rw [← hEq]; simp
      rcases Finset.mem_insert.mp hw₁_in with rfl | hw₁₂
      · exact absurd rfl hw₁u
      · exact Finset.mem_singleton.mp hw₁₂
    exact ⟨hSkelConn, hVertLinks, hBdryDeg2⟩
  have hPart3 :
      ∀ (N : ℕ) (B : Finset (Finset (Fin N))) (X : Set (Fin N → ℝ)) (φ : (Fin N → ℝ) → R3),
        let B_car := {w : Fin N → ℝ | ∃ e ∈ B, w ∈ simplexCarrier N e}
        let Rim_0 := {x : R3 | max (|x 0|) (|x 1|) = 1 ∧ x 2 = 0}
        B.Nonempty →
        (∀ e ∈ B, e.card = 2) →
        (∀ u : Fin N, (∃ e ∈ B, u ∈ e) → (B.filter (fun e => u ∈ e)).card = 2) →
        B_car ⊆ X →
        ContinuousOn φ X →
        Set.InjOn φ X →
        φ '' X = Rim_0 →
        B_car = X ∧
        (∀ u : Fin N, (∃ e ∈ B, u ∈ e) →
          ∀ w : Fin N, (∃ e ∈ B, w ∈ e) →
            Relation.ReflTransGen (fun a b => ∃ e ∈ B, a ∈ e ∧ b ∈ e) u w) := by
    intro N B X φ B_car Rim_0 hB_ne hB_card2 hB_deg2 hSub hCont_φ hInj_φ hImg_φ
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    let e_std : Fin N → (Fin N → ℝ) := fun a => Pi.single a (1 : ℝ)
    have he_std_nn : ∀ (a i : Fin N), 0 ≤ e_std a i := by
      intro a i; dsimp [e_std]; by_cases h : i = a <;> simp [h]
    have he_std_sum : ∀ a : Fin N, ∑ i : Fin N, e_std a i = 1 := by
      intro a; dsimp [e_std]; simp
    have he_std_eq : ∀ a : Fin N, e_std a a = 1 := by intro a; simp [e_std]
    have he_std_ne : ∀ {a i : Fin N}, i ≠ a → e_std a i = 0 := by intro a i h; simp [e_std, h]
    
    obtain ⟨e₀, he₀_B⟩ := hB_ne
    obtain ⟨u₀, u₁, hu01, he₀_eq⟩ := Finset.card_eq_two.mp (hB_card2 e₀ he₀_B)
    have hStep : ∀ (p : List (Fin N)) (hp_len : 2 ≤ p.length),
        p.Nodup →
        (∀ (i : ℕ) (hi : i + 1 < p.length),
          ({p[i]'(Nat.lt_of_succ_lt hi), p[i + 1]'hi} : Finset (Fin N)) ∈ B) →
        (∃ C₁ : List (Fin N), 3 ≤ C₁.length ∧ C₁.Nodup ∧
          ∀ k : Fin C₁.length,
            ({C₁[k.val]'k.isLt,
              C₁[(k.val + 1) % C₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
                Finset (Fin N)) ∈ B) ∨
        (∃ w_next : Fin N, w_next ∉ p ∧
          ({p[p.length - 1]'(by omega), w_next} : Finset (Fin N)) ∈ B) := by
      intro p hp_len hp_nodup hp_edges
      let L := p.length
      let z : Fin N := p[L - 1]'(by omega)
      let prev : Fin N := p[L - 2]'(by omega)
      have h_last_edge : ({prev, z} : Finset (Fin N)) ∈ B := by
        have h1 : L - 2 + 1 < L := by omega
        have h2 := hp_edges (L - 2) h1
        have hidx : L - 2 + 1 = L - 1 := by omega
        simpa only [prev, z, hidx] using h2
      have hz_deg2 : (B.filter (fun e => z ∈ e)).card = 2 :=
        hB_deg2 z ⟨{prev, z}, h_last_edge, by simp⟩
      have h_last_filt : ({prev, z} : Finset (Fin N)) ∈ B.filter (fun e => z ∈ e) :=
        Finset.mem_filter.mpr ⟨h_last_edge, by simp⟩
      have h_rem_pos : 0 < ((B.filter (fun e => z ∈ e)).erase {prev, z}).card := by
        rw [Finset.card_erase_of_mem h_last_filt, hz_deg2]; omega
      obtain ⟨e_next, he_next_er⟩ := Finset.card_pos.mp h_rem_pos
      have he_next_ne : e_next ≠ {prev, z} := Finset.ne_of_mem_erase he_next_er
      obtain ⟨he_next_B, hz_enext⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase he_next_er)
      obtain ⟨w_next, hw_eq⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_erase_of_mem hz_enext, hB_card2 e_next he_next_B] : (e_next.erase z).card = 1)
      have hw_er : w_next ∈ e_next.erase z := by rw [hw_eq]; exact Finset.mem_singleton_self w_next
      have hw_ne_z : w_next ≠ z := Finset.ne_of_mem_erase hw_er
      have he_next_eq : ({z, w_next} : Finset (Fin N)) = e_next := by
        rw [← hw_eq, Finset.insert_erase hz_enext]
      have hw_ne_prev : w_next ≠ prev := by
        intro h; subst h
        exact he_next_ne (by rw [← he_next_eq, Finset.pair_comm])
      by_cases hw_p : w_next ∈ p
      · left
        obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hw_p
        have hj_ne1 : j ≠ L - 1 := fun h => hw_ne_z (by rw [← hj_eq]; dsimp [z]; congr 1)
        have hj_ne2 : j ≠ L - 2 := fun h => hw_ne_prev (by rw [← hj_eq]; dsimp [prev]; congr 1)
        have hj3 : j + 3 ≤ L := by omega
        have hlen_drop : (p.drop j).length = L - j := List.length_drop
        refine ⟨p.drop j, by omega, (List.drop_sublist j p).nodup hp_nodup, fun k => ?_⟩
        by_cases hk1 : k.val + 1 < (p.drop j).length
        · have hmod : (k.val + 1) % (p.drop j).length = k.val + 1 := Nat.mod_eq_of_lt hk1
          simp only [hmod, List.getElem_drop]
          have hi_lt : j + k.val + 1 < L := by omega
          simpa only [Nat.add_assoc] using hp_edges (j + k.val) hi_lt
        · have hk_last : k.val = (p.drop j).length - 1 := by omega
          have hmod : (k.val + 1) % (p.drop j).length = 0 := by
            rw [show k.val + 1 = (p.drop j).length by omega, Nat.mod_self]
          simp only [hmod, List.getElem_drop, Nat.add_zero]
          have hidx : j + k.val = L - 1 := by omega
          simp only [hidx, hj_eq]
          change ({z, w_next} : Finset (Fin N)) ∈ B
          rwa [he_next_eq]
      · right
        exact ⟨w_next, hw_p, by rwa [he_next_eq]⟩
    have hWalkCycle : ∀ (fuel : ℕ) (p : List (Fin N)),
        N - p.length ≤ fuel → 2 ≤ p.length → p.Nodup →
        (∀ (i : ℕ) (hi : i + 1 < p.length),
          ({p[i]'(Nat.lt_of_succ_lt hi), p[i + 1]'hi} : Finset (Fin N)) ∈ B) →
        ∃ C₁ : List (Fin N), 3 ≤ C₁.length ∧ C₁.Nodup ∧
          ∀ k : Fin C₁.length,
            ({C₁[k.val]'k.isLt,
              C₁[(k.val + 1) % C₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
                Finset (Fin N)) ∈ B := by
      intro fuel
      induction fuel with
      | zero =>
        intro p hfuel hp_len hp_nodup hp_edges
        rcases hStep p hp_len hp_nodup hp_edges with hCyc | ⟨w_next, hw_not, _⟩
        · exact hCyc
        · exfalso
          have hnd' : (p ++ [w_next]).Nodup :=
            List.nodup_append.mpr ⟨hp_nodup, List.nodup_singleton w_next,
              fun x hx y hy hxy => hw_not (by rw [List.mem_singleton.mp hy] at hxy; exact hxy ▸ hx)⟩
          have hle : (p ++ [w_next]).length ≤ N := by
            simpa [Fintype.card_fin] using hnd'.length_le_card
          rw [List.length_append, List.length_singleton] at hle
          omega
      | succ fuel' ih =>
        intro p hfuel hp_len hp_nodup hp_edges
        rcases hStep p hp_len hp_nodup hp_edges with hCyc | ⟨w_next, hw_not, hw_edge⟩
        · exact hCyc
        · let p' := p ++ [w_next]
          have hnd' : p'.Nodup :=
            List.nodup_append.mpr ⟨hp_nodup, List.nodup_singleton w_next,
              fun x hx y hy hxy => hw_not (by rw [List.mem_singleton.mp hy] at hxy; exact hxy ▸ hx)⟩
          have hle : p'.length ≤ N := by
            simpa [Fintype.card_fin] using hnd'.length_le_card
          have hlen' : p'.length = p.length + 1 := by simp [p']
          refine ih p' (by omega) (by omega) hnd' (fun i hi => ?_)
          by_cases hi_old : i + 1 < p.length
          · rw [List.getElem_append_left (Nat.lt_of_succ_lt hi_old),
                List.getElem_append_left hi_old]
            exact hp_edges i hi_old
          · have hi_eq : i = p.length - 1 := by omega
            have hi1_eq : i + 1 = p.length := by omega
            have hget0 : p'[i]'(Nat.lt_of_succ_lt hi) = p[p.length - 1]'(by omega) := by
              simp only [p', hi_eq, List.getElem_append_left (show p.length - 1 < p.length by omega)]
            have hget1 : p'[i + 1]'hi = w_next := by
              simp only [p', hi1_eq, List.getElem_append_right (le_rfl), Nat.sub_self, List.getElem_cons_zero]
            rw [hget0, hget1]
            exact hw_edge
    obtain ⟨C₁, hm_ge3, hC₁_nodup, hC₁_edges⟩ := hWalkCycle N [u₀, u₁] (by simp) (by simp)
      (by simp [hu01]) (fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simpa [he₀_eq] using he₀_B)
    set m : ℕ := C₁.length
    have hm_pos : 0 < m := by omega
    have hm_zpos : (0 : ℤ) < (m : ℤ) := by omega
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    let e_cyc : Fin m → Finset (Fin N) := fun k =>
      {C₁[k.val]'k.isLt, C₁[(k.val + 1) % m]'(Nat.mod_lt _ hm_pos)}
    have he_cyc_neq : ∀ k : Fin m, C₁[k.val]'k.isLt ≠ C₁[(k.val + 1) % m]'(Nat.mod_lt _ hm_pos) := by
      intro k hEq
      have hidx : k.val = (k.val + 1) % m := (List.Nodup.getElem_inj_iff hC₁_nodup).mp hEq
      by_cases hk : k.val + 1 < m
      · rw [Nat.mod_eq_of_lt hk] at hidx; omega
      · have : k.val + 1 = m := by omega
        rw [this, Nat.mod_self] at hidx; omega
    have he_cyc_inj : Function.Injective e_cyc := by
      intro j k hEq
      apply Fin.ext
      by_contra hjk
      have hj_in : C₁[j.val]'j.isLt ∈ e_cyc k := by
        rw [← hEq]; exact Finset.mem_insert_self _ _
      have hjk1 : j.val = (k.val + 1) % m := by
        rcases Finset.mem_insert.mp hj_in with h1 | h2
        · exact absurd ((List.Nodup.getElem_inj_iff hC₁_nodup).mp h1) hjk
        · exact (List.Nodup.getElem_inj_iff hC₁_nodup).mp (Finset.mem_singleton.mp h2)
      have hj1_in : C₁[(j.val + 1) % m]'(Nat.mod_lt _ hm_pos) ∈ e_cyc k := by
        rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hj1k : (j.val + 1) % m = k.val := by
        rcases Finset.mem_insert.mp hj1_in with h1 | h2
        · exact (List.Nodup.getElem_inj_iff hC₁_nodup).mp h1
        · exfalso
          have hself : (j.val + 1) % m = (k.val + 1) % m :=
            (List.Nodup.getElem_inj_iff hC₁_nodup).mp (Finset.mem_singleton.mp h2)
          rw [← hjk1] at hself
          exact he_cyc_neq j ((List.Nodup.getElem_inj_iff hC₁_nodup).mpr hself.symm)
      rw [hjk1, Nat.mod_add_mod] at hj1k
      by_cases hk2 : k.val + 2 < m
      · rw [Nat.mod_eq_of_lt hk2] at hj1k; omega
      · have hk2_sub : k.val + 2 - m < m := by omega
        have hk2_mod : (k.val + 2) % m = k.val + 2 - m := by
          rw [Nat.mod_eq_sub_mod (by omega : m ≤ k.val + 2), Nat.mod_eq_of_lt hk2_sub]
        rw [hk2_mod] at hj1k; omega
    
    let C₁_car : Set (Fin N → ℝ) := {w : Fin N → ℝ | ∃ k : Fin m, w ∈ simplexCarrier N (e_cyc k)}
    have hC₁_sub_Bcar : C₁_car ⊆ B_car := fun w ⟨k, hwk⟩ => ⟨e_cyc k, hC₁_edges k, hwk⟩
    have hModLt : ∀ r : ℤ, (r % (m : ℤ)).toNat < m := by
      intro r
      have h0 := Int.emod_nonneg r (ne_of_gt hm_zpos)
      have h1 := Int.emod_lt_of_pos r hm_zpos
      omega
    let v_Z : ℤ → (Fin N → ℝ) := fun r => e_std (C₁[(r % (m : ℤ)).toNat]'(hModLt r))
    have hv_Z_per : ∀ r : ℤ, v_Z (r + (m : ℤ)) = v_Z r := by
      intro r; dsimp [v_Z]; simp only [Int.add_emod_right]
    let γ : ℝ → (Fin N → ℝ) := fun t =>
      (1 - Int.fract t) • v_Z (Int.floor t) + (Int.fract t) • v_Z (Int.floor t + 1)
    have hγ_per : ∀ t : ℝ, γ (t + (m : ℝ)) = γ t := by
      intro t
      dsimp [γ]
      have hfr : Int.fract (t + (m : ℝ)) = Int.fract t := by
        unfold Int.fract
        rw [Int.floor_add_natCast, Int.cast_add, Int.cast_natCast]
        ring
      have hr1 : Int.floor t + (m : ℤ) + 1 = (Int.floor t + 1) + (m : ℤ) := by ring
      rw [hfr, Int.floor_add_natCast, hv_Z_per (Int.floor t), hr1, hv_Z_per (Int.floor t + 1)]
    have hCont_γ : Continuous γ := by
      rw [continuous_iff_continuousAt]
      intro t₀
      set r₀ : ℤ := Int.floor t₀
      by_cases ht₀_int : t₀ = (r₀ : ℝ)
      · let g_lo : ℝ → (Fin N → ℝ) := fun t =>
          (1 - (t - ((r₀ : ℝ) - 1))) • v_Z (r₀ - 1) + (t - ((r₀ : ℝ) - 1)) • v_Z r₀
        let g_hi : ℝ → (Fin N → ℝ) := fun t =>
          (1 - (t - (r₀ : ℝ))) • v_Z r₀ + (t - (r₀ : ℝ)) • v_Z (r₀ + 1)
        let g_pw : ℝ → (Fin N → ℝ) := fun t => if t ≤ (r₀ : ℝ) then g_lo t else g_hi t
        have hCont_lo : Continuous g_lo :=
          ((continuous_const.sub (continuous_id.sub continuous_const)).smul continuous_const).add
            ((continuous_id.sub continuous_const).smul continuous_const)
        have hCont_hi : Continuous g_hi :=
          ((continuous_const.sub (continuous_id.sub continuous_const)).smul continuous_const).add
            ((continuous_id.sub continuous_const).smul continuous_const)
        have hCont_pw : Continuous g_pw :=
          Continuous.if_le hCont_lo hCont_hi continuous_id continuous_const (fun t ht => by
            subst ht; dsimp [g_lo, g_hi]; norm_num)
        refine hCont_pw.continuousAt.congr ?_
        have hMem : Set.Ioo ((r₀ : ℝ) - 1) ((r₀ : ℝ) + 1) ∈ nhds t₀ :=
          isOpen_Ioo.mem_nhds (by rw [ht₀_int]; constructor <;> linarith)
        filter_upwards [hMem] with t ⟨ht_lo, ht_hi⟩
        dsimp [g_pw]
        split_ifs with hle
        · rcases lt_or_eq_of_le hle with hlt | rfl
          · have hfl : Int.floor t = r₀ - 1 :=
              Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
            dsimp [γ, g_lo]; unfold Int.fract
            rw [hfl, Int.cast_sub, Int.cast_one, sub_add_cancel]
          · have hfl : Int.floor (r₀ : ℝ) = r₀ := Int.floor_intCast r₀
            dsimp [γ, g_lo]; unfold Int.fract
            rw [hfl]; norm_num
        · have hgt : (r₀ : ℝ) < t := not_le.mp hle
          have hfl : Int.floor t = r₀ := Int.floor_eq_iff.mpr ⟨le_of_lt hgt, ht_hi⟩
          dsimp [γ, g_hi]; unfold Int.fract; rw [hfl]
      · have hgt : (r₀ : ℝ) < t₀ := lt_of_le_of_ne (Int.floor_le t₀) (Ne.symm ht₀_int)
        have hlt : t₀ < (r₀ : ℝ) + 1 := Int.lt_floor_add_one t₀
        let g_hi : ℝ → (Fin N → ℝ) := fun t =>
          (1 - (t - (r₀ : ℝ))) • v_Z r₀ + (t - (r₀ : ℝ)) • v_Z (r₀ + 1)
        have hCont_hi : Continuous g_hi :=
          ((continuous_const.sub (continuous_id.sub continuous_const)).smul continuous_const).add
            ((continuous_id.sub continuous_const).smul continuous_const)
        refine hCont_hi.continuousAt.congr ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, hlt⟩] with t ⟨ht1, ht2⟩
        have hfl : Int.floor t = r₀ := Int.floor_eq_iff.mpr ⟨le_of_lt ht1, ht2⟩
        dsimp [γ, g_hi]; unfold Int.fract; rw [hfl]
    have hModSucc : ∀ r : ℤ, ((r + 1) % (m : ℤ)).toNat = ((r % (m : ℤ)).toNat + 1) % m := by
      intro r
      have h0 := Int.emod_nonneg r (ne_of_gt hm_zpos)
      have hlt := hModLt r
      set k : ℕ := (r % (m : ℤ)).toNat
      have hk_eq : (k : ℤ) = r % (m : ℤ) := Int.toNat_of_nonneg h0
      have h1mod : (1 : ℤ) % (m : ℤ) = 1 :=
        Int.emod_eq_of_lt zero_le_one (by exact_mod_cast (show 1 < m by omega))
      rw [Int.add_emod r 1 (m : ℤ), ← hk_eq, h1mod]
      by_cases hk1 : k + 1 < m
      · have hcast : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
        rw [hcast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hk1),
            Int.toNat_natCast, Nat.mod_eq_of_lt hk1]
      · have hk_m : k + 1 = m := by omega
        have hcast : (k : ℤ) + 1 = (m : ℤ) := by exact_mod_cast hk_m
        rw [hcast, Int.emod_self, hk_m, Nat.mod_self]; rfl
    have hγ_mem_C1 : ∀ t : ℝ, γ t ∈ C₁_car := by
      intro t
      have hα0 : 0 ≤ Int.fract t := Int.fract_nonneg t
      have hα1 : Int.fract t < 1 := Int.fract_lt_one t
      let k : Fin m := ⟨(Int.floor t % (m : ℤ)).toNat, hModLt (Int.floor t)⟩
      refine ⟨k, fun i => ?_, ?_, fun i hi => ?_⟩
      · change 0 ≤ (1 - Int.fract t) * v_Z (Int.floor t) i + Int.fract t * v_Z (Int.floor t + 1) i
        exact add_nonneg (mul_nonneg (by linarith) (he_std_nn _ i))
                         (mul_nonneg hα0 (he_std_nn _ i))
      · simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, v_Z, he_std_sum]
        ring
      · change (1 - Int.fract t) * v_Z (Int.floor t) i + Int.fract t * v_Z (Int.floor t + 1) i = 0
        have hi1 : i ≠ C₁[k.val]'k.isLt := fun h => hi (h ▸ Finset.mem_insert_self _ _)
        have hi2 : i ≠ C₁[((Int.floor t + 1) % (m : ℤ)).toNat]'(hModLt (Int.floor t + 1)) := by
          intro h; apply hi; subst h
          simp only [e_cyc, hModSucc (Int.floor t)]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        dsimp [v_Z]
        rw [he_std_ne hi1, he_std_ne hi2]; ring
    have hC1_sub_img : C₁_car ⊆ γ '' Set.Ico (0 : ℝ) (m : ℝ) := by
      rintro w ⟨k, hw_nn, hw_sum, hw_supp⟩
      let a := C₁[k.val]'k.isLt
      let b := C₁[(k.val + 1) % m]'(Nat.mod_lt _ hm_pos)
      have hab : a ≠ b := he_cyc_neq k
      have hwa_wb : w a + w b = 1 := by
        have hpair : ∑ x ∈ e_cyc k, w x = w a + w b := Finset.sum_pair hab
        rw [← hpair, ← hw_sum]
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hw_supp i hi
      have hw_eq : w = (1 - w b) • e_std a + (w b) • e_std b := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hia : i = a
        · subst hia; rw [he_std_eq, he_std_ne hab]; linarith
        · by_cases hib : i = b
          · subst hib; rw [he_std_ne (Ne.symm hab), he_std_eq]; ring
          · have hi_not : i ∉ e_cyc k := by simp [e_cyc, a, b, hia, hib]
            rw [hw_supp i hi_not, he_std_ne hia, he_std_ne hib]; ring
      have hwb_le1 : w b ≤ 1 := by linarith [hw_nn a]
      rcases lt_or_eq_of_le hwb_le1 with hwb_lt1 | hwb_eq1
      · let t : ℝ := (k.val : ℝ) + w b
        have ht_mem : t ∈ Set.Ico (0 : ℝ) (m : ℝ) := by
          refine ⟨add_nonneg (Nat.cast_nonneg k.val) (hw_nn b), ?_⟩
          have hk_le : (k.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.isLt
          dsimp [t]; linarith
        refine ⟨t, ht_mem, ?_⟩
        have hfl : Int.floor t = (k.val : ℤ) := Int.floor_eq_iff.mpr
          ⟨by dsimp [t]; push_cast; linarith [hw_nn b], by dsimp [t]; push_cast; linarith⟩
        have hfr : Int.fract t = w b := by
          unfold Int.fract; rw [hfl]; dsimp [t]; push_cast; ring
        have hmod0 : ((k.val : ℤ) % (m : ℤ)).toNat = k.val := by
          rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast k.isLt), Int.toNat_natCast]
        have hmod1 : (((k.val : ℤ) + 1) % (m : ℤ)).toNat = (k.val + 1) % m := by
          rw [hModSucc (k.val : ℤ), hmod0]
        have hv0 : v_Z (k.val : ℤ) = e_std a := by dsimp [v_Z, a]; congr 2
        have hv1 : v_Z ((k.val : ℤ) + 1) = e_std b := by dsimp [v_Z, b]; congr 2
        dsimp [γ]; rw [hfl, hfr, hv0, hv1]; exact hw_eq.symm
      · let k1 : ℕ := (k.val + 1) % m
        have hk1_lt : k1 < m := Nat.mod_lt _ hm_pos
        let t : ℝ := (k1 : ℝ)
        have ht_mem : t ∈ Set.Ico (0 : ℝ) (m : ℝ) :=
          ⟨Nat.cast_nonneg k1, Nat.cast_lt.mpr hk1_lt⟩
        refine ⟨t, ht_mem, ?_⟩
        have hfl : Int.floor t = (k1 : ℤ) := Int.floor_natCast k1
        have hfr : Int.fract t = 0 := by
          unfold Int.fract; rw [hfl]; dsimp [t]; push_cast; ring
        have hmod0 : ((k1 : ℤ) % (m : ℤ)).toNat = k1 := by
          rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hk1_lt), Int.toNat_natCast]
        dsimp [γ]; rw [hfl, hfr, hw_eq, hwb_eq1]
        simp only [sub_self, sub_zero, zero_smul, one_smul, zero_add, add_zero]
        dsimp [v_Z, b]; congr 2
    have hInj_γ : Set.InjOn γ (Set.Ico (0 : ℝ) (m : ℝ)) := by
      intro t₁ ⟨ht₁0, ht₁m⟩ t₂ ⟨ht₂0, ht₂m⟩ hEq
      have hDecomp : ∀ t : ℝ, 0 ≤ t → t < (m : ℝ) →
          ∃ (k : Fin m) (α : ℝ), 0 ≤ α ∧ α < 1 ∧ t = (k.val : ℝ) + α ∧
            γ t = (1 - α) • e_std (C₁[k.val]'k.isLt) +
                  α • e_std (C₁[(k.val + 1) % m]'(Nat.mod_lt _ hm_pos)) := by
        intro t ht0 htm
        have hfl0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
        have hflm : Int.floor t < (m : ℤ) := by
          by_contra hge
          have hge' : (m : ℤ) ≤ Int.floor t := not_lt.mp hge
          have : (m : ℝ) ≤ (Int.floor t : ℝ) := by exact_mod_cast hge'
          linarith [Int.floor_le t]
        let k_nat := (Int.floor t).toNat
        have hk_lt : k_nat < m := by omega
        have hk_z : (k_nat : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl0
        let k : Fin m := ⟨k_nat, hk_lt⟩
        let α := Int.fract t
        have hmod0 : (Int.floor t % (m : ℤ)).toNat = k.val := by
          rw [← hk_z, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hk_lt), Int.toNat_natCast]
        have hmod1 : ((Int.floor t + 1) % (m : ℤ)).toNat = (k.val + 1) % m := by
          rw [hModSucc, hmod0]
        refine ⟨k, α, Int.fract_nonneg t, Int.fract_lt_one t,
          by dsimp [α, k]; unfold Int.fract; rw [← hk_z]; push_cast; ring, ?_⟩
        dsimp [γ, v_Z, α]
        congr 2 <;> [congr 2; congr 2]
      obtain ⟨k₁, α₁, hα₁0, hα₁1, ht₁_eq, hγ₁⟩ := hDecomp t₁ ht₁0 ht₁m
      obtain ⟨k₂, α₂, hα₂0, hα₂1, ht₂_eq, hγ₂⟩ := hDecomp t₂ ht₂0 ht₂m
      rw [hγ₁, hγ₂] at hEq
      have hValOne : ∀ (k : Fin m) (α : ℝ) (v : Fin N),
          0 ≤ α → α < 1 →
          ((1 - α) • e_std (C₁[k.val]'k.isLt) +
            α • e_std (C₁[(k.val + 1) % m]'(Nat.mod_lt _ hm_pos))) v = 1 →
          α = 0 ∧ v = C₁[k.val]'k.isLt := by
        intro k α v hα0 hα1 hval
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hval
        by_cases hv1 : v = C₁[k.val]'k.isLt
        · subst hv1
          rw [he_std_eq, he_std_ne (he_cyc_neq k)] at hval
          exact ⟨by linarith, rfl⟩
        · by_cases hv2 : v = C₁[(k.val + 1) % m]'(Nat.mod_lt _ hm_pos)
          · subst hv2
            rw [he_std_ne hv1, he_std_eq] at hval
            linarith
          · rw [he_std_ne hv1, he_std_ne hv2] at hval
            linarith
      rcases eq_or_lt_of_le hα₁0 with rfl | hα₁_pos
      · have h1 : ((1 - (0 : ℝ)) • e_std (C₁[k₁.val]'k₁.isLt) +
            (0 : ℝ) • e_std (C₁[(k₁.val + 1) % m]'(Nat.mod_lt _ hm_pos)))
            (C₁[k₁.val]'k₁.isLt) = 1 := by simp [he_std_eq]
        rw [hEq] at h1
        obtain ⟨rfl, hv_eq⟩ := hValOne k₂ α₂ (C₁[k₁.val]'k₁.isLt) hα₂0 hα₂1 h1
        have hk12 : k₁.val = k₂.val := (List.Nodup.getElem_inj_iff hC₁_nodup).mp hv_eq
        rw [ht₁_eq, ht₂_eq, hk12]
      · rcases eq_or_lt_of_le hα₂0 with rfl | hα₂_pos
        · have h2 : ((1 - (0 : ℝ)) • e_std (C₁[k₂.val]'k₂.isLt) +
              (0 : ℝ) • e_std (C₁[(k₂.val + 1) % m]'(Nat.mod_lt _ hm_pos)))
              (C₁[k₂.val]'k₂.isLt) = 1 := by simp [he_std_eq]
          rw [← hEq] at h2
          obtain ⟨hα₁_z, _⟩ := hValOne k₁ α₁ (C₁[k₂.val]'k₂.isLt) (le_of_lt hα₁_pos) hα₁1 h2
          linarith
        · have hPosSupp : ∀ (k : Fin m) (α : ℝ) (i : Fin N),
              0 < α → α < 1 →
              (0 < ((1 - α) • e_std (C₁[k.val]'k.isLt) +
                    α • e_std (C₁[(k.val + 1) % m]'(Nat.mod_lt _ hm_pos))) i ↔
                i ∈ e_cyc k) := by
            intro k α i h0 h1
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_cyc, Finset.mem_insert,
              Finset.mem_singleton]
            by_cases ha : i = C₁[k.val]'k.isLt
            · subst ha
              rw [he_std_eq, he_std_ne (he_cyc_neq k)]
              simp only [true_or, iff_true]; linarith
            · by_cases hb : i = C₁[(k.val + 1) % m]'(Nat.mod_lt _ hm_pos)
              · subst hb
                rw [he_std_ne ha, he_std_eq]
                simp only [or_true, iff_true]; linarith
              · rw [he_std_ne ha, he_std_ne hb]
                simp [ha, hb]
          have he_eq : e_cyc k₁ = e_cyc k₂ := by
            ext i
            rw [← hPosSupp k₁ α₁ i hα₁_pos hα₁1, ← hPosSupp k₂ α₂ i hα₂_pos hα₂1, hEq]
          have hk_eq : k₁ = k₂ := he_cyc_inj he_eq
          subst hk_eq
          have hb_val := congrFun hEq (C₁[(k₁.val + 1) % m]'(Nat.mod_lt _ hm_pos))
          have hne_ba := (he_cyc_neq k₁).symm
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he_std_ne hne_ba,
            he_std_eq, mul_zero, mul_one, zero_add] at hb_val
          rw [ht₁_eq, ht₂_eq, hb_val]
    
    have hSurj_Rim : φ '' C₁_car = Rim_0 := by
      have hSub_Rim : φ '' C₁_car ⊆ Rim_0 := by
        rw [← hImg_φ]
        exact Set.image_mono (hC₁_sub_Bcar.trans hSub)
      refine Set.Subset.antisymm hSub_Rim ?_
      intro q₀ hq₀_Rim
      by_contra hq₀_miss
      let p_SE : R3 := BraidClosure.mkR3 1 (-1) 0
      have hpSE_0 : p_SE 0 = 1 := by simp [p_SE, BraidClosure.mkR3]
      have hpSE_1 : p_SE 1 = -1 := by simp [p_SE, BraidClosure.mkR3]
      have hpSE_2 : p_SE 2 = 0 := by simp [p_SE, BraidClosure.mkR3]
      let s_rim : R3 → ℝ := fun x =>
        if x 0 = 1 ∧ x 1 < 1 then 1 + x 1
        else if x 1 = 1 ∧ -1 < x 0 then 3 - x 0
        else if x 0 = -1 ∧ -1 < x 1 then 5 - x 1
        else 7 + x 0
      have hRim_bounds : ∀ x ∈ Rim_0, |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ x 2 = 0 ∧
          (x 0 = 1 ∨ x 1 = 1 ∨ x 0 = -1 ∨ x 1 = -1) := by
        intro x ⟨hmax, hx2⟩
        have h0 : |x 0| ≤ 1 := by rw [← hmax]; exact le_max_left _ _
        have h1 : |x 1| ≤ 1 := by rw [← hmax]; exact le_max_right _ _
        refine ⟨h0, h1, hx2, ?_⟩
        rcases max_choice (|x 0|) (|x 1|) with hm0 | hm1
        · rw [hm0] at hmax
          rcases eq_or_eq_neg_of_abs_eq hmax with h | h <;> [exact Or.inl h; exact Or.inr (Or.inr (Or.inl h))]
        · rw [hm1] at hmax
          rcases eq_or_eq_neg_of_abs_eq hmax with h | h <;> [exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))]
      have hs_E : ∀ x ∈ Rim_0, x 0 = 1 → s_rim x = 1 + x 1 := by
        intro x hx hx0
        obtain ⟨_, h1, _, _⟩ := hRim_bounds x hx
        rcases abs_le.mp h1 with ⟨h1a, h1b⟩
        dsimp [s_rim]
        split_ifs with c1 c2 c3
        · rfl
        · linarith [c2.1]
        · linarith [c3.1]
        · exfalso
          have hx1_eq1 : x 1 = 1 := le_antisymm h1b (not_lt.mp fun hlt => c1 ⟨hx0, hlt⟩)
          exact c2 ⟨hx1_eq1, by linarith⟩
      have hs_N : ∀ x ∈ Rim_0, x 1 = 1 → s_rim x = 3 - x 0 := by
        intro x hx hx1
        obtain ⟨h0, _, _, _⟩ := hRim_bounds x hx
        rcases abs_le.mp h0 with ⟨h0a, h0b⟩
        dsimp [s_rim]
        split_ifs with c1 c2 c3
        · linarith [c1.2]
        · rfl
        · linarith [c3.1]
        · exfalso
          have hx0_eq : x 0 = -1 := le_antisymm (not_lt.mp fun hgt => c2 ⟨hx1, hgt⟩) h0a
          exact c3 ⟨hx0_eq, by linarith⟩
      have hs_W : ∀ x ∈ Rim_0, x 0 = -1 → s_rim x = 5 - x 1 := by
        intro x hx hx0
        obtain ⟨_, h1, _, _⟩ := hRim_bounds x hx
        rcases abs_le.mp h1 with ⟨h1a, h1b⟩
        dsimp [s_rim]
        split_ifs with c1 c2 c3
        · linarith [c1.1]
        · linarith [c2.2]
        · rfl
        · have hx1_eq : x 1 = -1 := le_antisymm (not_lt.mp fun hgt => c3 ⟨hx0, hgt⟩) h1a
          linarith
      have hs_S : ∀ x ∈ Rim_0, x 1 = -1 → x ≠ p_SE → s_rim x = 7 + x 0 := by
        intro x hx hx1 hne
        obtain ⟨_, _, hx2, _⟩ := hRim_bounds x hx
        have hx0_ne1 : x 0 ≠ 1 := by
          intro hx0
          apply hne; ext i; fin_cases i <;> simp [p_SE, BraidClosure.mkR3, hx0, hx1, hx2]
        dsimp [s_rim]
        split_ifs with c1 c2 c3
        · exact absurd c1.1 hx0_ne1
        · linarith [c2.1]
        · linarith [c3.2]
        · rfl
      have hs_pSE : s_rim p_SE = 0 := by
        have hp_Rim : p_SE ∈ Rim_0 := by
          refine ⟨?_, hpSE_2⟩; rw [hpSE_0, hpSE_1]; norm_num
        rw [hs_E p_SE hp_Rim hpSE_0, hpSE_1]; ring
      have hs_range : ∀ x ∈ Rim_0, 0 ≤ s_rim x ∧ s_rim x < 8 ∧ (s_rim x = 0 ↔ x = p_SE) := by
        intro x hx
        obtain ⟨h0, h1, hx2, hside⟩ := hRim_bounds x hx
        rcases abs_le.mp h0 with ⟨h0a, h0b⟩
        rcases abs_le.mp h1 with ⟨h1a, h1b⟩
        have hpSE_eq : ∀ z : R3, z 0 = 1 → z 1 = -1 → z 2 = 0 → z = p_SE := by
          intro z hz0 hz1 hz2; ext i; fin_cases i <;> simp [p_SE, BraidClosure.mkR3, hz0, hz1, hz2]
        rcases hside with hx0 | hx1 | hx0 | hx1
        · rw [hs_E x hx hx0]
          refine ⟨by linarith, by linarith, ⟨fun h => hpSE_eq x hx0 (by linarith) hx2, ?_⟩⟩
          rintro rfl; linarith [hpSE_1]
        · rw [hs_N x hx hx1]
          refine ⟨by linarith, by linarith, ⟨fun h => by linarith, ?_⟩⟩
          rintro rfl; linarith [hpSE_1]
        · rw [hs_W x hx hx0]
          refine ⟨by linarith, by linarith, ⟨fun h => by linarith, ?_⟩⟩
          rintro rfl; linarith [hpSE_0]
        · by_cases hne : x = p_SE
          · subst hne; rw [hs_pSE]; exact ⟨le_rfl, by norm_num, ⟨fun _ => rfl, fun _ => rfl⟩⟩
          · have hx0_lt1 : x 0 < 1 := lt_of_le_of_ne h0b (fun h => hne (hpSE_eq x h hx1 hx2))
            rw [hs_S x hx hx1 hne]
            exact ⟨by linarith, by linarith, ⟨fun h => by linarith, fun h => absurd h hne⟩⟩
      have hs_inj : Set.InjOn s_rim Rim_0 := by
        have hCoordFromS : ∀ x ∈ Rim_0,
            (s_rim x < 2 → x 0 = 1 ∧ x 1 = s_rim x - 1) ∧
            (2 ≤ s_rim x ∧ s_rim x < 4 → x 0 = 3 - s_rim x ∧ x 1 = 1) ∧
            (4 ≤ s_rim x ∧ s_rim x < 6 → x 0 = -1 ∧ x 1 = 5 - s_rim x) ∧
            (6 ≤ s_rim x → x 0 = s_rim x - 7 ∧ x 1 = -1) := by
          intro x hx
          obtain ⟨h0, h1, _, hside⟩ := hRim_bounds x hx
          rcases abs_le.mp h0 with ⟨h0a, h0b⟩
          rcases abs_le.mp h1 with ⟨h1a, h1b⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro hslt2
            rcases hside with hx0 | hx1 | hx0 | hx1
            · rw [hs_E x hx hx0]; exact ⟨hx0, by ring⟩
            · rw [hs_N x hx hx1] at hslt2; linarith
            · rw [hs_W x hx hx0] at hslt2; linarith
            · by_cases hne : x = p_SE
              · subst hne; rw [hs_pSE]; exact ⟨hpSE_0, by linarith [hpSE_1]⟩
              · rw [hs_S x hx hx1 hne] at hslt2; linarith
          · rintro ⟨hs2, hs4⟩
            rcases hside with hx0 | hx1 | hx0 | hx1
            · rw [hs_E x hx hx0] at hs2 ⊢; have : x 1 = 1 := by linarith
              exact ⟨hx0.trans (by linarith), this⟩
            · rw [hs_N x hx hx1]; exact ⟨by ring, hx1⟩
            · rw [hs_W x hx hx0] at hs4; linarith
            · by_cases hne : x = p_SE
              · subst hne; linarith [hs_pSE]
              · rw [hs_S x hx hx1 hne] at hs4; linarith
          · rintro ⟨hs4, hs6⟩
            rcases hside with hx0 | hx1 | hx0 | hx1
            · rw [hs_E x hx hx0] at hs4; linarith
            · rw [hs_N x hx hx1] at hs4 ⊢; have : x 0 = -1 := by linarith
              exact ⟨this, hx1.trans (by linarith)⟩
            · rw [hs_W x hx hx0]; exact ⟨hx0, by ring⟩
            · by_cases hne : x = p_SE
              · subst hne; linarith [hs_pSE]
              · rw [hs_S x hx hx1 hne] at hs6; linarith
          · intro hs6
            rcases hside with hx0 | hx1 | hx0 | hx1
            · rw [hs_E x hx hx0] at hs6; linarith
            · rw [hs_N x hx hx1] at hs6; linarith
            · rw [hs_W x hx hx0] at hs6 ⊢; have : x 1 = -1 := by linarith
              exact ⟨hx0.trans (by linarith), this⟩
            · by_cases hne : x = p_SE
              · subst hne; linarith [hs_pSE]
              · rw [hs_S x hx hx1 hne]; exact ⟨by ring, hx1⟩
        intro x₁ hx₁ x₂ hx₂ hEq
        have hc1 := hCoordFromS x₁ hx₁
        have hc2 := hCoordFromS x₂ hx₂
        have hx2_eq : x₁ 2 = x₂ 2 := by rw [hx₁.2, hx₂.2]
        have h01 : x₁ 0 = x₂ 0 ∧ x₁ 1 = x₂ 1 := by
          rcases lt_or_ge (s_rim x₁) 2 with hlt2 | hge2
          · obtain ⟨a1, b1⟩ := hc1.1 hlt2
            obtain ⟨a2, b2⟩ := hc2.1 (hEq ▸ hlt2)
            exact ⟨a1.trans a2.symm, by linarith⟩
          · rcases lt_or_ge (s_rim x₁) 4 with hlt4 | hge4
            · obtain ⟨a1, b1⟩ := hc1.2.1 ⟨hge2, hlt4⟩
              obtain ⟨a2, b2⟩ := hc2.2.1 ⟨hEq ▸ hge2, hEq ▸ hlt4⟩
              exact ⟨by linarith, b1.trans b2.symm⟩
            · rcases lt_or_ge (s_rim x₁) 6 with hlt6 | hge6
              · obtain ⟨a1, b1⟩ := hc1.2.2.1 ⟨hge4, hlt6⟩
                obtain ⟨a2, b2⟩ := hc2.2.2.1 ⟨hEq ▸ hge4, hEq ▸ hlt6⟩
                exact ⟨a1.trans a2.symm, by linarith⟩
              · obtain ⟨a1, b1⟩ := hc1.2.2.2 hge6
                obtain ⟨a2, b2⟩ := hc2.2.2.2 (hEq ▸ hge6)
                exact ⟨by linarith, b1.trans b2.symm⟩
        ext i; fin_cases i
        · exact h01.1
        · exact h01.2
        · exact hx2_eq
      
      have hClosed_Rim : IsClosed Rim_0 :=
        (isClosed_eq ((hCont_coord 0).abs.max (hCont_coord 1).abs) continuous_const).inter
          (isClosed_eq (hCont_coord 2) continuous_const)
      let E_side : Set R3 := {x ∈ Rim_0 | x 0 = 1}
      let N_side : Set R3 := {x ∈ Rim_0 | x 1 = 1}
      let W_side : Set R3 := {x ∈ Rim_0 | x 0 = -1}
      let S_full : Set R3 := {x ∈ Rim_0 | x 1 = -1}
      have hCl_E : IsClosed E_side := hClosed_Rim.inter (isClosed_eq (hCont_coord 0) continuous_const)
      have hCl_N : IsClosed N_side := hClosed_Rim.inter (isClosed_eq (hCont_coord 1) continuous_const)
      have hCl_W : IsClosed W_side := hClosed_Rim.inter (isClosed_eq (hCont_coord 0) continuous_const)
      have hCl_S : IsClosed S_full := hClosed_Rim.inter (isClosed_eq (hCont_coord 1) continuous_const)
      have hCont_ENW : ContinuousOn s_rim (E_side ∪ N_side ∪ W_side) := by
        refine ContinuousOn.union_of_isClosed
          (ContinuousOn.union_of_isClosed ?_ ?_ hCl_E hCl_N) ?_ (hCl_E.union hCl_N) hCl_W
        · exact (continuous_const.add (hCont_coord 1)).continuousOn.congr fun x hx => hs_E x hx.1 hx.2
        · exact (continuous_const.sub (hCont_coord 0)).continuousOn.congr fun x hx => hs_N x hx.1 hx.2
        · exact (continuous_const.sub (hCont_coord 1)).continuousOn.congr fun x hx => hs_W x hx.1 hx.2
      let s_noE : R3 → ℝ := fun x =>
        if x 1 = 1 ∧ -1 < x 0 then 3 - x 0
        else if x 0 = -1 ∧ -1 < x 1 then 5 - x 1
        else 7 + x 0
      have hCont_NWS : ContinuousOn s_noE (N_side ∪ W_side ∪ S_full) := by
        refine ContinuousOn.union_of_isClosed
          (ContinuousOn.union_of_isClosed ?_ ?_ hCl_N hCl_W) ?_ (hCl_N.union hCl_W) hCl_S
        · refine (show ContinuousOn (fun x : R3 => 3 - x 0) N_side from
            (continuous_const.sub (hCont_coord 0)).continuousOn).congr fun x ⟨hx_Rim, hx1⟩ => ?_
          obtain ⟨h0, _, _, _⟩ := hRim_bounds x hx_Rim
          rcases abs_le.mp h0 with ⟨h0a, _⟩
          dsimp [s_noE]
          split_ifs with c1 c2
          · rfl
          · linarith [c2.1]
          · have hx0_eq : x 0 = -1 := le_antisymm (not_lt.mp fun hgt => c1 ⟨hx1, hgt⟩) h0a
            exact absurd ⟨hx0_eq, by linarith⟩ c2
        · refine (show ContinuousOn (fun x : R3 => 5 - x 1) W_side from
            (continuous_const.sub (hCont_coord 1)).continuousOn).congr fun x ⟨hx_Rim, hx0⟩ => ?_
          obtain ⟨_, h1, _, _⟩ := hRim_bounds x hx_Rim
          rcases abs_le.mp h1 with ⟨h1a, _⟩
          dsimp [s_noE]
          split_ifs with c1 c2
          · linarith [c1.2]
          · rfl
          · have hx1_eq : x 1 = -1 := le_antisymm (not_lt.mp fun hgt => c2 ⟨hx0, hgt⟩) h1a
            linarith
        · refine (show ContinuousOn (fun x : R3 => 7 + x 0) S_full from
            (continuous_const.add (hCont_coord 0)).continuousOn).congr fun x ⟨_, hx1⟩ => ?_
          dsimp [s_noE]
          split_ifs with c1 c2
          · linarith [c1.1]
          · linarith [c2.2]
          · rfl
      have hEq_s_noE : ∀ x : R3, x 0 < 1 → s_rim x = s_noE x := by
        intro x hx0_lt1
        have hc1 : ¬ (x 0 = 1 ∧ x 1 < 1) := fun h => ne_of_lt hx0_lt1 h.1
        simp only [s_rim, s_noE, hc1, ↓reduceIte]
      have hContOn_srim : ContinuousOn s_rim (Rim_0 \ {p_SE}) := by
        intro x₀ ⟨hx₀_Rim, hx₀_ne⟩
        obtain ⟨h0, h1, hx₀2, _⟩ := hRim_bounds x₀ hx₀_Rim
        by_cases hx₀_lt1 : x₀ 0 < 1
        · let O_A : Set R3 := {x | x 0 < 1}
          have hOA_nhds : O_A ∈ nhds x₀ := (isOpen_lt (hCont_coord 0) continuous_const).mem_nhds hx₀_lt1
          rw [← continuousWithinAt_inter hOA_nhds]
          have hSub_NWS : (Rim_0 \ {p_SE}) ∩ O_A ⊆ N_side ∪ W_side ∪ S_full := by
            rintro x ⟨⟨hx_Rim, _⟩, hx_lt1⟩
            rcases (hRim_bounds x hx_Rim).2.2.2 with hx0 | hx1 | hx0 | hx1
            · change x 0 < 1 at hx_lt1; linarith
            · exact Or.inl (Or.inl ⟨hx_Rim, hx1⟩)
            · exact Or.inl (Or.inr ⟨hx_Rim, hx0⟩)
            · exact Or.inr ⟨hx_Rim, hx1⟩
          have hx₀_in : x₀ ∈ (Rim_0 \ {p_SE}) ∩ O_A := ⟨⟨hx₀_Rim, hx₀_ne⟩, hx₀_lt1⟩
          exact ((hCont_NWS x₀ (hSub_NWS hx₀_in)).mono hSub_NWS).congr
            (fun x hx => hEq_s_noE x hx.2) (hEq_s_noE x₀ hx₀_lt1)
        · have hx₀_0_eq1 : x₀ 0 = 1 := le_antisymm (abs_le.mp h0).2 (not_lt.mp hx₀_lt1)
          have hx₀_gt : -1 < x₀ 1 := lt_of_le_of_ne (abs_le.mp h1).1 (fun h => hx₀_ne (by
            ext i; fin_cases i <;> simp [p_SE, BraidClosure.mkR3, hx₀_0_eq1, ← h, hx₀2]))
          let O_B : Set R3 := {x | -1 < x 1}
          have hOB_nhds : O_B ∈ nhds x₀ := (isOpen_lt continuous_const (hCont_coord 1)).mem_nhds hx₀_gt
          rw [← continuousWithinAt_inter hOB_nhds]
          have hSub_ENW : (Rim_0 \ {p_SE}) ∩ O_B ⊆ E_side ∪ N_side ∪ W_side := by
            rintro x ⟨⟨hx_Rim, _⟩, hx_gt⟩
            rcases (hRim_bounds x hx_Rim).2.2.2 with hx0 | hx1 | hx0 | hx1
            · exact Or.inl (Or.inl ⟨hx_Rim, hx0⟩)
            · exact Or.inl (Or.inr ⟨hx_Rim, hx1⟩)
            · exact Or.inr ⟨hx_Rim, hx0⟩
            · change -1 < x 1 at hx_gt; linarith
          have hx₀_in : x₀ ∈ (Rim_0 \ {p_SE}) ∩ O_B := ⟨⟨hx₀_Rim, hx₀_ne⟩, hx₀_gt⟩
          exact (hCont_ENW x₀ (hSub_ENW hx₀_in)).mono hSub_ENW
      
      let Y₀ : Set R3 := Rim_0 \ {q₀}
      let c₀ : ℝ := s_rim q₀
      let g : R3 → ℝ := fun x => s_rim x - c₀ + (if s_rim x < c₀ then 8 else 0)
      have hc₀_range := hs_range q₀ hq₀_Rim
      have hInj_g : Set.InjOn g Y₀ := by
        intro x₁ ⟨hx₁_Rim, _⟩ x₂ ⟨hx₂_Rim, _⟩ hEq
        have hs₁ := hs_range x₁ hx₁_Rim
        have hs₂ := hs_range x₂ hx₂_Rim
        have hs_eq : s_rim x₁ = s_rim x₂ := by
          dsimp [g] at hEq
          split_ifs at hEq <;> linarith
        exact hs_inj hx₁_Rim hx₂_Rim hs_eq
      have hContOn_g : ContinuousOn g Y₀ := by
        by_cases hq₀_SE : q₀ = p_SE
        · subst hq₀_SE
          have hc₀_0 : c₀ = 0 := hs_pSE
          refine hContOn_srim.congr fun x ⟨hx_Rim, hx_ne⟩ => ?_
          have hs_pos : 0 < s_rim x := lt_of_le_of_ne (hs_range x hx_Rim).1
            (fun h => hx_ne ((hs_range x hx_Rim).2.2.mp h.symm))
          dsimp [g]; rw [hc₀_0]; split_ifs <;> linarith
        · have hc₀_pos : 0 < c₀ := lt_of_le_of_ne hc₀_range.1
            (fun h => hq₀_SE (hc₀_range.2.2.mp h.symm))
          have hc₀_lt8 : c₀ < 8 := hc₀_range.2.1
          intro x₀ ⟨hx₀_Rim, hx₀_ne_q0⟩
          by_cases hx₀_SE : x₀ = p_SE
          · subst hx₀_SE
            let ε : ℝ := min c₀ (min (8 - c₀) 1)
            have hε_pos : 0 < ε := lt_min hc₀_pos (lt_min (by linarith) zero_lt_one)
            have hε_c0 : ε ≤ c₀ := min_le_left _ _
            have hε_8c0 : ε ≤ 8 - c₀ := le_trans (min_le_right _ _) (min_le_left _ _)
            have hε_1 : ε ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
            let O_SE : Set R3 := {x | 1 - ε < x 0 ∧ x 1 < -1 + ε}
            have hOSE_open : IsOpen O_SE :=
              (isOpen_lt continuous_const (hCont_coord 0)).inter
                (isOpen_lt (hCont_coord 1) continuous_const)
            have hpSE_O : p_SE ∈ O_SE := by
              change 1 - ε < p_SE 0 ∧ p_SE 1 < -1 + ε
              rw [hpSE_0, hpSE_1]; exact ⟨by linarith, by linarith⟩
            rw [← continuousWithinAt_inter (hOSE_open.mem_nhds hpSE_O)]
            let g_lin : R3 → ℝ := fun x => 8 - c₀ + x 0 + x 1
            have hCont_lin : Continuous g_lin :=
              ((continuous_const.add (hCont_coord 0)).add (hCont_coord 1))
            have hEqOn_SE : ∀ x ∈ Y₀ ∩ O_SE, g x = g_lin x := by
              rintro x ⟨⟨hx_Rim, _⟩, hx0_gt, hx1_lt⟩
              rcases (hRim_bounds x hx_Rim).2.2.2 with hx0 | hx1 | hx0 | hx1
              · have hs := hs_E x hx_Rim hx0
                dsimp [g, g_lin]; rw [hs, hx0]; split_ifs <;> linarith
              · linarith
              · linarith
              · by_cases hne : x = p_SE
                · subst hne
                  dsimp [g, g_lin]; rw [hs_pSE, hpSE_0, hpSE_1]; simp only [hc₀_pos, ↓reduceIte]; linarith
                · have hs := hs_S x hx_Rim hx1 hne
                  dsimp [g, g_lin]; rw [hs, hx1]; split_ifs <;> linarith
            exact hCont_lin.continuousWithinAt.congr hEqOn_SE
              (hEqOn_SE p_SE ⟨⟨hx₀_Rim, hx₀_ne_q0⟩, hpSE_O⟩)
          · have hs_ne_c0 : s_rim x₀ ≠ c₀ := fun h => hx₀_ne_q0 (hs_inj hx₀_Rim hq₀_Rim h)
            have hContAt_s : ContinuousWithinAt s_rim Y₀ x₀ := by
              have hOpen_ne : ({p_SE}ᶜ : Set R3) ∈ nhds x₀ := isOpen_ne.mem_nhds hx₀_SE
              rw [← continuousWithinAt_inter hOpen_ne]
              exact (hContOn_srim x₀ ⟨hx₀_Rim, hx₀_SE⟩).mono fun x hx => ⟨hx.1.1, hx.2⟩
            rcases lt_or_gt_of_ne hs_ne_c0 with hslt | hsgt
            · have hEv : s_rim ⁻¹' Set.Iio c₀ ∈ nhdsWithin x₀ Y₀ :=
                hContAt_s.preimage_mem_nhdsWithin (Iio_mem_nhds hslt)
              have hC_branch : ContinuousWithinAt (fun x => s_rim x - c₀ + 8) Y₀ x₀ :=
                (hContAt_s.sub continuousWithinAt_const).add continuousWithinAt_const
              refine hC_branch.congr_of_eventuallyEq_of_mem ?_ ⟨hx₀_Rim, hx₀_ne_q0⟩
              filter_upwards [hEv] with x hx
              have hlt : s_rim x < c₀ := hx
              dsimp [g]; simp only [hlt, ↓reduceIte]
            · have hEv : s_rim ⁻¹' Set.Ioi c₀ ∈ nhdsWithin x₀ Y₀ :=
                hContAt_s.preimage_mem_nhdsWithin (Ioi_mem_nhds hsgt)
              have hC_branch : ContinuousWithinAt (fun x => s_rim x - c₀) Y₀ x₀ :=
                hContAt_s.sub continuousWithinAt_const
              refine hC_branch.congr_of_eventuallyEq_of_mem ?_ ⟨hx₀_Rim, hx₀_ne_q0⟩
              filter_upwards [hEv] with x hx
              have hgt : c₀ < s_rim x := hx
              dsimp [g]; split_ifs <;> linarith
      
      let f_loop : ℝ → ℝ := fun t => g (φ (γ t))
      have hγ_in_X : ∀ t : ℝ, γ t ∈ X := fun t => hSub (hC₁_sub_Bcar (hγ_mem_C1 t))
      have hφγ_in_Y0 : ∀ t : ℝ, φ (γ t) ∈ Y₀ := by
        intro t
        refine ⟨hSub_Rim ⟨γ t, hγ_mem_C1 t, rfl⟩, ?_⟩
        intro hEq
        exact hq₀_miss ⟨γ t, hγ_mem_C1 t, hEq⟩
      have hCont_f : Continuous f_loop :=
        hContOn_g.comp_continuous (hCont_φ.comp_continuous hCont_γ hγ_in_X) hφγ_in_Y0
      have hf_per1 : ∀ t : ℝ, f_loop (t + (m : ℝ)) = f_loop t := by
        intro t; dsimp [f_loop]; rw [hγ_per]
      have hf_perZ : ∀ (k : ℤ) (t : ℝ), f_loop (t + (k : ℝ) * (m : ℝ)) = f_loop t := by
        have hNat : ∀ (n : ℕ) (t : ℝ), f_loop (t + (n : ℝ) * (m : ℝ)) = f_loop t := by
          intro n; induction n with
          | zero => intro t; simp
          | succ n ih =>
            intro t; push_cast
            rw [show t + ((n : ℝ) + 1) * (m : ℝ) = (t + (n : ℝ) * (m : ℝ)) + (m : ℝ) by ring,
                hf_per1, ih]
        intro k t
        rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
        · exact_mod_cast hNat n t
        · push_cast
          symm
          calc f_loop t = f_loop ((t + -(n : ℝ) * (m : ℝ)) + (n : ℝ) * (m : ℝ)) := by ring_nf
            _ = f_loop (t + -(n : ℝ) * (m : ℝ)) := hNat n _
      have hInj_f : Set.InjOn f_loop (Set.Ico (0 : ℝ) (m : ℝ)) := by
        intro t₁ ht₁ t₂ ht₂ hEq
        exact hInj_γ ht₁ ht₂ (hInj_φ (hγ_in_X t₁) (hγ_in_X t₂)
          (hInj_g (hφγ_in_Y0 t₁) (hφγ_in_Y0 t₂) hEq))
      have hModIco : ∀ t : ℝ,
          (t - (Int.floor (t / (m : ℝ)) : ℝ) * (m : ℝ)) ∈ Set.Ico (0 : ℝ) (m : ℝ) ∧
          f_loop (t - (Int.floor (t / (m : ℝ)) : ℝ) * (m : ℝ)) = f_loop t := by
        intro t
        set k := Int.floor (t / (m : ℝ))
        have h1 : (k : ℝ) * (m : ℝ) ≤ t :=
          (le_div_iff₀ hm_rpos).mp (Int.floor_le (t / (m : ℝ)))
        have h2 : t < ((k : ℝ) + 1) * (m : ℝ) :=
          (div_lt_iff₀ hm_rpos).mp (Int.lt_floor_add_one (t / (m : ℝ)))
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        have hu_eq : t - (k : ℝ) * (m : ℝ) = t + ((-k : ℤ) : ℝ) * (m : ℝ) := by push_cast; ring
        rw [hu_eq, hf_perZ]
      have hIcc_ne : (Set.Icc (0 : ℝ) (m : ℝ)).Nonempty := ⟨0, le_rfl, le_of_lt hm_rpos⟩
      obtain ⟨t_min0, ht_min0_mem, ht_min0⟩ :=
        isCompact_Icc.exists_isMinOn hIcc_ne hCont_f.continuousOn
      obtain ⟨t_max0, ht_max0_mem, ht_max0⟩ :=
        isCompact_Icc.exists_isMaxOn hIcc_ne hCont_f.continuousOn
      let t_min : ℝ := if t_min0 < (m : ℝ) then t_min0 else 0
      let t_max : ℝ := if t_max0 < (m : ℝ) then t_max0 else 0
      have ht_min_Ico : t_min ∈ Set.Ico (0 : ℝ) (m : ℝ) := by
        dsimp [t_min]; split_ifs with h
        · exact ⟨ht_min0_mem.1, h⟩
        · exact ⟨le_rfl, hm_rpos⟩
      have ht_max_Ico : t_max ∈ Set.Ico (0 : ℝ) (m : ℝ) := by
        dsimp [t_max]; split_ifs with h
        · exact ⟨ht_max0_mem.1, h⟩
        · exact ⟨le_rfl, hm_rpos⟩
      have hf_min_eq : f_loop t_min = f_loop t_min0 := by
        dsimp [t_min]; split_ifs with h
        · rfl
        · have heq : t_min0 = (m : ℝ) := le_antisymm ht_min0_mem.2 (not_lt.mp h)
          rw [heq, ← hf_per1 0, zero_add]
      have hf_max_eq : f_loop t_max = f_loop t_max0 := by
        dsimp [t_max]; split_ifs with h
        · rfl
        · have heq : t_max0 = (m : ℝ) := le_antisymm ht_max0_mem.2 (not_lt.mp h)
          rw [heq, ← hf_per1 0, zero_add]
      have hf_le_all : ∀ t : ℝ, f_loop t_min ≤ f_loop t ∧ f_loop t ≤ f_loop t_max := by
        intro t
        obtain ⟨hu_Ico, hfu⟩ := hModIco t
        have hu_Icc : t - (Int.floor (t / (m : ℝ)) : ℝ) * (m : ℝ) ∈ Set.Icc (0 : ℝ) (m : ℝ) :=
          ⟨hu_Ico.1, le_of_lt hu_Ico.2⟩
        rw [← hfu, hf_min_eq, hf_max_eq]
        exact ⟨isMinOn_iff.mp ht_min0 _ hu_Icc, isMaxOn_iff.mp ht_max0 _ hu_Icc⟩
      have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
      have hf0_ne_f1 : f_loop 0 ≠ f_loop 1 :=
        fun h => zero_ne_one (hInj_f ⟨le_rfl, hm_rpos⟩ ⟨zero_le_one, hm_gt1⟩ h)
      have hf_strict : f_loop t_min < f_loop t_max := by
        refine lt_of_le_of_ne (hf_le_all t_min).2 ?_
        intro hEq
        have h0 : f_loop 0 = f_loop t_min := le_antisymm ((hf_le_all 0).2.trans hEq.symm.le) (hf_le_all 0).1
        have h1 : f_loop 1 = f_loop t_min := le_antisymm ((hf_le_all 1).2.trans hEq.symm.le) (hf_le_all 1).1
        exact hf0_ne_f1 (h0.trans h1.symm)
      have ht_ne : t_min ≠ t_max := fun h => ne_of_lt hf_strict (congrArg f_loop h)
      let t'_max : ℝ := if t_min < t_max then t_max else t_max + (m : ℝ)
      have ht'_bounds : t_min < t'_max ∧ t'_max < t_min + (m : ℝ) := by
        dsimp [t'_max]; split_ifs with hlt
        · exact ⟨hlt, by linarith [ht_max_Ico.2, ht_min_Ico.1]⟩
        · have hgt : t_max < t_min := lt_of_le_of_ne (not_lt.mp hlt) ht_ne.symm
          exact ⟨by linarith [ht_min_Ico.2, ht_max_Ico.1], by linarith⟩
      have hf_t'max : f_loop t'_max = f_loop t_max := by
        dsimp [t'_max]; split_ifs
        · rfl
        · exact hf_per1 t_max
      let y_mid : ℝ := (f_loop t_min + f_loop t_max) / 2
      obtain ⟨s₁, hs₁_Icc, hfs₁⟩ :=
        intermediate_value_Icc (le_of_lt ht'_bounds.1) hCont_f.continuousOn
          (show y_mid ∈ Set.Icc (f_loop t_min) (f_loop t'_max) by
            rw [hf_t'max]; dsimp [y_mid]; constructor <;> linarith)
      obtain ⟨s₂, hs₂_Icc, hfs₂⟩ :=
        intermediate_value_Icc' (le_of_lt ht'_bounds.2) hCont_f.continuousOn
          (show y_mid ∈ Set.Icc (f_loop (t_min + (m : ℝ))) (f_loop t'_max) by
            rw [hf_per1, hf_t'max]; dsimp [y_mid]; constructor <;> linarith)
      have hs₁_lt : s₁ < t'_max := lt_of_le_of_ne hs₁_Icc.2 fun h => by
        rw [h, hf_t'max] at hfs₁; dsimp [y_mid] at hfs₁; linarith
      have hs₁_gt : t_min < s₁ := lt_of_le_of_ne hs₁_Icc.1 fun h => by
        rw [← h] at hfs₁; dsimp [y_mid] at hfs₁; linarith
      have hs₂_gt : t'_max < s₂ := lt_of_le_of_ne hs₂_Icc.1 fun h => by
        rw [← h, hf_t'max] at hfs₂; dsimp [y_mid] at hfs₂; linarith
      have hs₂_lt : s₂ < t_min + (m : ℝ) := lt_of_le_of_ne hs₂_Icc.2 fun h => by
        rw [h, hf_per1] at hfs₂; dsimp [y_mid] at hfs₂; linarith
      obtain ⟨hu₁_Ico, hfu₁⟩ := hModIco s₁
      obtain ⟨hu₂_Ico, hfu₂⟩ := hModIco s₂
      have hu_eq : s₁ - (Int.floor (s₁ / (m : ℝ)) : ℝ) * (m : ℝ) =
          s₂ - (Int.floor (s₂ / (m : ℝ)) : ℝ) * (m : ℝ) :=
        hInj_f hu₁_Ico hu₂_Ico (by rw [hfu₁, hfs₁, ← hfs₂, ← hfu₂])
      let d : ℤ := Int.floor (s₂ / (m : ℝ)) - Int.floor (s₁ / (m : ℝ))
      have hd_eq : (d : ℝ) * (m : ℝ) = s₂ - s₁ := by
        dsimp [d]; push_cast; linarith
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        have hprod : 0 < (d : ℝ) * (m : ℝ) := by linarith
        exact (mul_pos_iff_of_pos_right hm_rpos).mp hprod
      have hd_lt1 : (d : ℝ) < (1 : ℤ) := by
        have hprod : (d : ℝ) * (m : ℝ) < 1 * (m : ℝ) := by linarith
        simpa using (mul_lt_mul_iff_left₀ hm_rpos).mp hprod
      have hd_zpos : 0 < d := by exact_mod_cast hd_pos
      have hd_zlt1 : d < 1 := by exact_mod_cast hd_lt1
      omega
    
    have hX_sub_C1 : X ⊆ C₁_car := by
      intro w hw_X
      have hφw : φ w ∈ φ '' C₁_car := by
        rw [hSurj_Rim, ← hImg_φ]
        exact Set.mem_image_of_mem φ hw_X
      rcases hφw with ⟨w', hw'_C1, hφ_eq⟩
      have hw_eq : w' = w := hInj_φ (hSub (hC₁_sub_Bcar hw'_C1)) hw_X hφ_eq
      rwa [← hw_eq]
    have hBcar_eq_X : B_car = X :=
      Set.Subset.antisymm hSub (hX_sub_C1.trans hC₁_sub_Bcar)
    have hC1_eq_Bcar : C₁_car = B_car :=
      Set.Subset.antisymm hC₁_sub_Bcar (hSub.trans hX_sub_C1)
    refine ⟨hBcar_eq_X, ?_⟩
    have hVertInC1 : ∀ u : Fin N, (∃ e ∈ B, u ∈ e) → ∃ j : Fin m, u = C₁[j.val]'j.isLt := by
      intro u ⟨e, he_B, hu_e⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hB_card2 e he_B)
      let w_mid : Fin N → ℝ := (1 / 2 : ℝ) • e_std a + (1 / 2 : ℝ) • e_std b
      have hw_mid_B : w_mid ∈ B_car := by
        refine ⟨{a, b}, he_B, fun i => ?_, ?_, fun i hi => ?_⟩
        · change 0 ≤ (1 / 2 : ℝ) * e_std a i + (1 / 2 : ℝ) * e_std b i
          have h1 := he_std_nn a i; have h2 := he_std_nn b i; linarith
        · simp only [w_mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, he_std_sum]
          norm_num
        · change (1 / 2 : ℝ) * e_std a i + (1 / 2 : ℝ) * e_std b i = 0
          have hia : i ≠ a := fun h => hi (by subst h; simp)
          have hib : i ≠ b := fun h => hi (by subst h; simp)
          rw [he_std_ne hia, he_std_ne hib]; ring
      rw [← hC1_eq_Bcar] at hw_mid_B
      obtain ⟨k, _, _, hw_supp⟩ := hw_mid_B
      have hu_pos : 0 < w_mid u := by
        change 0 < (1 / 2 : ℝ) * e_std a u + (1 / 2 : ℝ) * e_std b u
        rcases Finset.mem_insert.mp hu_e with rfl | hub
        · rw [he_std_eq, he_std_ne hab]; norm_num
        · rw [Finset.mem_singleton.mp hub, he_std_ne hab.symm, he_std_eq]; norm_num
      have hu_ecyc : u ∈ e_cyc k := by
        by_contra hnot; have := hw_supp u hnot; linarith
      rcases Finset.mem_insert.mp hu_ecyc with h1 | h2
      · exact ⟨k, h1⟩
      · exact ⟨⟨(k.val + 1) % m, Nat.mod_lt _ hm_pos⟩, Finset.mem_singleton.mp h2⟩
    let R_B := fun a b : Fin N => ∃ e ∈ B, a ∈ e ∧ b ∈ e
    have hSymm_B : ∀ a b, Relation.ReflTransGen R_B a b → Relation.ReflTransGen R_B b a := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨e, he, h1, h2⟩
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨e, he, h2, h1⟩) ih
    have hReach0 : ∀ (r : ℕ) (hr : r < m),
        Relation.ReflTransGen R_B (C₁[0]'hm_pos) (C₁[r]'hr) := by
      intro r
      induction r with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ r ih =>
        intro hr1
        have hr : r < m := Nat.lt_of_succ_lt hr1
        have hmod : (r + 1) % m = r + 1 := Nat.mod_eq_of_lt hr1
        have hedge : ({C₁[r]'hr, C₁[(r + 1) % m]'(Nat.mod_lt _ hm_pos)} : Finset (Fin N)) ∈ B :=
          hC₁_edges ⟨r, hr⟩
        have h1 : C₁[r]'hr ∈ ({C₁[r]'hr, C₁[(r + 1) % m]'(Nat.mod_lt _ hm_pos)} : Finset (Fin N)) :=
          Finset.mem_insert_self _ _
        have h2 : C₁[r + 1]'hr1 ∈ ({C₁[r]'hr, C₁[(r + 1) % m]'(Nat.mod_lt _ hm_pos)} : Finset (Fin N)) := by
          have hget : C₁[r + 1]'hr1 = C₁[(r + 1) % m]'(Nat.mod_lt _ hm_pos) := by simp [hmod]
          rw [hget]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact Relation.ReflTransGen.tail (ih hr) ⟨_, hedge, h1, h2⟩
    intro u hu w hw
    obtain ⟨ju, rfl⟩ := hVertInC1 u hu
    obtain ⟨jw, rfl⟩ := hVertInC1 w hw
    exact Relation.ReflTransGen.trans
      (hSymm_B _ _ (hReach0 ju.val ju.isLt)) (hReach0 jw.val jw.isLt)
  intro K hMan v lkTris
  obtain ⟨_, hTetNodup, hCard4, hCover, hFaceMult, _, hCharts⟩ := hMan
  
  have hLkNe : lkTris ≠ [] := by
    obtain ⟨t₀, ht₀, hv₀⟩ := hCover v
    intro hNil
    have hmem : zhTetFinset t₀ \ {v} ∈ lkTris :=
      List.mem_map.mpr ⟨t₀, List.mem_filter.mpr ⟨ht₀, decide_eq_true hv₀⟩, rfl⟩
    rw [hNil] at hmem
    exact List.not_mem_nil hmem
  have hLkCard3 : ∀ f ∈ lkTris, f.card = 3 ∧ v ∉ f := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨t, ht_filt, rfl⟩
    obtain ⟨ht, hv_dec⟩ := List.mem_filter.mp ht_filt
    have hv_t : v ∈ zhTetFinset t := of_decide_eq_true hv_dec
    refine ⟨?_, by simp⟩
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv_t, hCard4 t ht]
  have hLkNodup : lkTris.Nodup := by
    let L_v := K.tets.filter (fun t => decide (v ∈ zhTetFinset t))
    have hLv_nodup : (L_v.map zhTetFinset).Nodup :=
      hTetNodup.sublist (List.Sublist.map zhTetFinset List.filter_sublist)
    have hEqMap : lkTris = (L_v.map zhTetFinset).map (fun s => s \ {v}) := by
      dsimp [lkTris, L_v]; rw [List.map_map]; rfl
    rw [hEqMap, List.nodup_map_iff_inj_on hLv_nodup]
    intro s₁ hs₁ s₂ hs₂ hEq
    rcases List.mem_map.mp hs₁ with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.mp hs₂ with ⟨t₂, ht₂, rfl⟩
    have hv₁ : v ∈ zhTetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
    have hv₂ : v ∈ zhTetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
    calc zhTetFinset t₁ = insert v (zhTetFinset t₁ \ {v}) := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv₁]
      _ = insert v (zhTetFinset t₂ \ {v}) := by rw [hEq]
      _ = zhTetFinset t₂ := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv₂]
  have hLenInsert : ∀ e : Finset (Fin K.n), v ∉ e →
      (lkTris.filter (fun f => decide (e ⊆ f))).length =
        (K.tets.filter (fun t => decide (insert v e ⊆ zhTetFinset t))).length := by
    intro e hve
    dsimp [lkTris]
    rw [List.filter_map, List.length_map, List.filter_filter]
    congr 1
    refine List.filter_congr fun t _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨he_sub, hv_in⟩
      exact Finset.insert_subset_iff.mpr ⟨hv_in, he_sub.trans Finset.sdiff_subset⟩
    · intro hins
      obtain ⟨hv_in, he_in⟩ := Finset.insert_subset_iff.mp hins
      refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨he_in hx, ?_⟩, hv_in⟩
      rw [Finset.mem_singleton]
      rintro rfl
      exact hve hx
  have hLkEdgeMult : ∀ e ∈ surf2Edges K.n lkTris,
      (lkTris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (lkTris.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he_edge
    obtain ⟨_, he_card2, f, hf_lk, he_sub⟩ := Finset.mem_filter.mp he_edge
    have hve : v ∉ e := fun hv_e => (hLkCard3 f hf_lk).2 (he_sub hv_e)
    rw [hLenInsert e hve]
    rcases List.mem_map.mp hf_lk with ⟨t, ht_filt, rfl⟩
    obtain ⟨ht_mem, hv_dec⟩ := List.mem_filter.mp ht_filt
    have hv_t : v ∈ zhTetFinset t := of_decide_eq_true hv_dec
    have hins_card : (insert v e).card = 3 := by simp [hve, he_card2]
    exact hFaceMult (insert v e) hins_card
      ⟨t, ht_mem, Finset.insert_subset_iff.mpr ⟨hv_t, he_sub.trans Finset.sdiff_subset⟩⟩
  have hBdryEdgesIff : ∀ e : Finset (Fin K.n),
      e ∈ surf2BdryEdges K.n lkTris ↔ (e.card = 2 ∧ v ∉ e ∧ K.isBdryFace (insert v e)) := by
    intro e
    constructor
    · intro he_bdry
      obtain ⟨he_edge, he_len1⟩ := Finset.mem_filter.mp he_bdry
      obtain ⟨_, he_card2, f, hf_lk, he_sub⟩ := Finset.mem_filter.mp he_edge
      have hve : v ∉ e := fun hv_e => (hLkCard3 f hf_lk).2 (he_sub hv_e)
      have hins_card : (insert v e).card = 3 := by simp [hve, he_card2]
      rw [hLenInsert e hve] at he_len1
      exact ⟨he_card2, hve, hins_card, he_len1⟩
    · rintro ⟨he_card2, hve, _, he_len1⟩
      rw [← hLenInsert e hve] at he_len1
      have hne_filt : lkTris.filter (fun f => decide (e ⊆ f)) ≠ [] := by
        intro hnil; rw [hnil] at he_len1; simp at he_len1
      obtain ⟨f, hf_filt⟩ := List.exists_mem_of_ne_nil _ hne_filt
      obtain ⟨hf_lk, he_dec⟩ := List.mem_filter.mp hf_filt
      have he_edge : e ∈ surf2Edges K.n lkTris :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card2, f, hf_lk, of_decide_eq_true he_dec⟩
      exact Finset.mem_filter.mpr ⟨he_edge, he_len1⟩
  have hStarZeroEq : {w ∈ K.closedStar v | w v = 0} = surf2Carrier K.n lkTris := by
    ext w
    constructor
    · rintro ⟨⟨t, ht_mem, hv_t, hw_nn, hw_sum, hw_supp⟩, hw_v0⟩
      refine ⟨zhTetFinset t \ {v},
        List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht_mem, decide_eq_true hv_t⟩, rfl⟩,
        hw_nn, hw_sum, fun i hi => ?_⟩
      by_cases hiv : i = v
      · subst hiv; exact hw_v0
      · exact hw_supp i (fun hit => hi (Finset.mem_sdiff.mpr ⟨hit, by simp [hiv]⟩))
    · rintro ⟨f, hf_lk, hw_nn, hw_sum, hw_supp⟩
      rcases List.mem_map.mp hf_lk with ⟨t, ht_filt, rfl⟩
      obtain ⟨ht_mem, hv_dec⟩ := List.mem_filter.mp ht_filt
      have hv_t : v ∈ zhTetFinset t := of_decide_eq_true hv_dec
      refine ⟨⟨t, ht_mem, hv_t, hw_nn, hw_sum, fun i hi =>
        hw_supp i (fun hif => hi (Finset.sdiff_subset hif))⟩,
        hw_supp v (by simp)⟩
  have hCarSubStar : surf2Carrier K.n lkTris ⊆ K.closedStar v := by
    rw [← hStarZeroEq]; exact fun _ hw => hw.1
  
  constructor
  · 
    intro hv_int
    have hBdryEmpty : surf2BdryEdges K.n lkTris = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he_bdry
      obtain ⟨_, _, hBdry_ins⟩ := (hBdryEdgesIff e).mp he_bdry
      exact hv_int (insert v e) hBdry_ins (Finset.mem_insert_self v e)
    have hAllMult2 : ∀ e ∈ surf2Edges K.n lkTris,
        (lkTris.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he_edge
      rcases hLkEdgeMult e he_edge with h1 | h2
      · exfalso
        have he_b : e ∈ surf2BdryEdges K.n lkTris := Finset.mem_filter.mpr ⟨he_edge, h1⟩
        rw [hBdryEmpty] at he_b
        exact Finset.notMem_empty e he_b
      · exact h2
    obtain ⟨φ_v, ψ_v, hCont_φv, hPA_ψv, _, _, _, hLeft_v, hRight_v, _, hImg_zero⟩ :=
      (hCharts v).1 hv_int
    rw [hStarZeroEq] at hImg_zero
    let Y_cube := closedCube3 1 \ openCube3 1
    have hCont_φ : ContinuousOn φ_v (surf2Carrier K.n lkTris) := hCont_φv.mono hCarSubStar
    have hCont_ψ : ContinuousOn ψ_v Y_cube := hPA_ψv.1.mono Set.sdiff_subset
    have hMaps_φ : Set.MapsTo φ_v (surf2Carrier K.n lkTris) Y_cube := by
      intro w hw; change φ_v w ∈ closedCube3 1 \ openCube3 1
      rw [← hImg_zero]; exact Set.mem_image_of_mem φ_v hw
    have hMaps_ψ : Set.MapsTo ψ_v Y_cube (surf2Carrier K.n lkTris) := by
      intro x hx
      have hx' : x ∈ φ_v '' surf2Carrier K.n lkTris := by rw [hImg_zero]; exact hx
      rcases hx' with ⟨w, hw, rfl⟩
      rwa [hLeft_v w (hCarSubStar hw)]
    have hLeft_φ : ∀ w ∈ surf2Carrier K.n lkTris, ψ_v (φ_v w) = w :=
      fun w hw => hLeft_v w (hCarSubStar hw)
    have hRight_φ : ∀ x ∈ Y_cube, φ_v (ψ_v x) = x :=
      fun x hx => hRight_v x hx.1
    obtain ⟨hSkelConn, hVertLinks, _⟩ :=
      hPart2 K.n lkTris hLkNe hLkNodup (fun f hf => (hLkCard3 f hf).1) hLkEdgeMult
        (Or.inl ⟨φ_v, ψ_v, hCont_φ, hCont_ψ, hMaps_φ, hMaps_ψ, hLeft_φ, hRight_φ⟩)
    have hClosedSurf : IsClosedCombSurf2 K.n lkTris := by
      refine ⟨hLkNe, hLkNodup, fun f hf => (hLkCard3 f hf).1, hAllMult2, fun u hu => ?_⟩
      obtain ⟨hConn_u, _, hInt_u⟩ := hVertLinks u hu
      refine ⟨hConn_u, hInt_u ?_⟩
      rw [hBdryEmpty]; simp
    exact ⟨hClosedSurf, hSkelConn, hBdryEmpty, φ_v, ψ_v,
      hCont_φ, hCont_ψ, hMaps_φ, hMaps_ψ, hLeft_φ, hRight_φ⟩
  · 
    intro hv_bdry Cap_plus
    obtain ⟨f₀, hf₀_bdry, hv_f₀⟩ := hv_bdry
    have hBdryNe : (surf2BdryEdges K.n lkTris).Nonempty := by
      refine ⟨f₀ \ {v}, (hBdryEdgesIff (f₀ \ {v})).mpr ⟨?_, by simp, ?_⟩⟩
      · rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv_f₀, hf₀_bdry.1]
      · rwa [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv_f₀]
    let X : Set (Fin K.n → ℝ) := surf2Carrier K.n lkTris ∩ K.bdryCarrier
    have hBdryCarSub : surf2BdryCarrier K.n lkTris ⊆ X := by
      rintro w ⟨e, he_bdry, hw_nn, hw_sum, hw_supp⟩
      obtain ⟨_, _, f_e, hfe_lk, he_sub⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1
      obtain ⟨_, _, hBdry_ins⟩ := (hBdryEdgesIff e).mp he_bdry
      refine ⟨⟨f_e, hfe_lk, hw_nn, hw_sum, fun i hi => hw_supp i (fun hie => hi (he_sub hie))⟩,
        ⟨insert v e, hBdry_ins, hw_nn, hw_sum,
          fun i hi => hw_supp i (fun hie => hi (Finset.mem_insert_of_mem hie))⟩⟩
    obtain ⟨φ_v, ψ_v, hCont_φv, hPA_ψv, _, _, _, hLeft_v, hRight_v, _, hImg_bdry, hImg_zero⟩ :=
      (hCharts v).2 ⟨f₀, hf₀_bdry, hv_f₀⟩
    rw [hStarZeroEq] at hImg_zero
    have hCapSubH : Cap_plus ⊆ {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} :=
      fun x hx => ⟨hx.1.1, hx.2⟩
    have hCont_φ : ContinuousOn φ_v (surf2Carrier K.n lkTris) := hCont_φv.mono hCarSubStar
    have hCont_ψ : ContinuousOn ψ_v Cap_plus := hPA_ψv.1.mono hCapSubH
    have hMaps_φ : Set.MapsTo φ_v (surf2Carrier K.n lkTris) Cap_plus := by
      intro w hw
      change φ_v w ∈ {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}
      rw [← hImg_zero]; exact Set.mem_image_of_mem φ_v hw
    have hMaps_ψ : Set.MapsTo ψ_v Cap_plus (surf2Carrier K.n lkTris) := by
      intro x hx
      have hx' : x ∈ φ_v '' surf2Carrier K.n lkTris := by rw [hImg_zero]; exact hx
      rcases hx' with ⟨w, hw, rfl⟩
      rwa [hLeft_v w (hCarSubStar hw)]
    have hLeft_φ : ∀ w ∈ surf2Carrier K.n lkTris, ψ_v (φ_v w) = w :=
      fun w hw => hLeft_v w (hCarSubStar hw)
    have hRight_φ : ∀ x ∈ Cap_plus, φ_v (ψ_v x) = x :=
      fun x hx => hRight_v x (hCapSubH hx)
    obtain ⟨hSkelConn, hVertLinks, hBdryDeg2⟩ :=
      hPart2 K.n lkTris hLkNe hLkNodup (fun f hf => (hLkCard3 f hf).1) hLkEdgeMult
        (Or.inr ⟨φ_v, ψ_v, hCont_φ, hCont_ψ, hMaps_φ, hMaps_ψ, hLeft_φ, hRight_φ⟩)
    
    have hInj_star : Set.InjOn φ_v (K.closedStar v) := by
      intro w₁ hw₁ w₂ hw₂ hEq
      calc w₁ = ψ_v (φ_v w₁) := (hLeft_v w₁ hw₁).symm
        _ = ψ_v (φ_v w₂) := by rw [hEq]
        _ = w₂ := hLeft_v w₂ hw₂
    let Rim_0 : Set R3 := {x : R3 | max (|x 0|) (|x 1|) = 1 ∧ x 2 = 0}
    have hImgRim : φ_v '' X = Rim_0 := by
      have hX_eq : X = surf2Carrier K.n lkTris ∩ (K.closedStar v ∩ K.bdryCarrier) := by
        ext w; simp only [X, Set.mem_inter_iff]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hCarSubStar h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
      rw [hX_eq, hInj_star.image_inter hCarSubStar Set.inter_subset_left, hImg_zero, hImg_bdry]
      ext x; constructor
      · rintro ⟨⟨⟨hx_cl, hx_nop⟩, _⟩, _, hx2_0⟩
        refine ⟨le_antisymm (max_le (hx_cl 0) (hx_cl 1)) ?_, hx2_0⟩
        by_contra hlt
        have hlt' : max (|x 0|) (|x 1|) < 1 := not_le.mp hlt
        apply hx_nop
        intro i; fin_cases i
        · exact lt_of_le_of_lt (le_max_left _ _) hlt'
        · exact lt_of_le_of_lt (le_max_right _ _) hlt'
        · change |x 2| < 1; rw [hx2_0]; norm_num
      · rintro ⟨hmax, hx2_0⟩
        have hx0 : |x 0| ≤ 1 := by rw [← hmax]; exact le_max_left _ _
        have hx1 : |x 1| ≤ 1 := by rw [← hmax]; exact le_max_right _ _
        have hx_cl : x ∈ closedCube3 1 := by
          intro i; fin_cases i
          · exact hx0
          · exact hx1
          · change |x 2| ≤ 1; rw [hx2_0]; norm_num
        refine ⟨⟨⟨hx_cl, fun hop => ?_⟩, by rw [hx2_0]⟩, hx_cl, hx2_0⟩
        have : max (|x 0|) (|x 1|) < 1 := max_lt (hop 0) (hop 1)
        linarith
    obtain ⟨hBdryCarEqX, hBdryConn⟩ :=
      hPart3 K.n (surf2BdryEdges K.n lkTris) X φ_v hBdryNe
        (fun e he => ((hBdryEdgesIff e).mp he).1) hBdryDeg2 hBdryCarSub
        (hCont_φ.mono Set.inter_subset_left)
        (hInj_star.mono (Set.inter_subset_left.trans hCarSubStar)) hImgRim
    
    have hNoChords : K.closedStar v ∩ K.bdryCarrier =
        {w : Fin K.n → ℝ | ∃ f : Finset (Fin K.n),
          K.isBdryFace f ∧ v ∈ f ∧ w ∈ zhSimplexCarrier K.n f} := by
      ext w; constructor
      · rintro ⟨hw_star, f_b, hf_b, hw_fb⟩
        rcases lt_or_eq_of_le (hw_fb.1 v) with hpos | hzero
        · have hv_fb : v ∈ f_b := by
            by_contra hnv; have := hw_fb.2.2 v hnv; linarith
          exact ⟨f_b, hf_b, hv_fb, hw_fb⟩
        · have hw_lk : w ∈ surf2Carrier K.n lkTris := by
            rw [← hStarZeroEq]; exact ⟨hw_star, hzero.symm⟩
          have hw_X : w ∈ X := ⟨hw_lk, f_b, hf_b, hw_fb⟩
          change surf2BdryCarrier K.n lkTris = X at hBdryCarEqX
          rw [← hBdryCarEqX] at hw_X
          rcases hw_X with ⟨e, he_bdry, hw_nn, hw_sum, hw_supp⟩
          obtain ⟨_, _, hBdry_ins⟩ := (hBdryEdgesIff e).mp he_bdry
          exact ⟨insert v e, hBdry_ins, Finset.mem_insert_self v e,
            hw_nn, hw_sum, fun i hi => hw_supp i (fun hie => hi (Finset.mem_insert_of_mem hie))⟩
      · rintro ⟨f, hf_bdry, hv_f, hw_f⟩
        have hne_t : K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) ≠ [] := by
          intro hnil; have hlen := hf_bdry.2; rw [hnil] at hlen; simp at hlen
        obtain ⟨t, ht_filt⟩ := List.exists_mem_of_ne_nil _ hne_t
        obtain ⟨ht_mem, hf_dec⟩ := List.mem_filter.mp ht_filt
        have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true hf_dec
        exact ⟨⟨t, ht_mem, hf_sub hv_f, hw_f.1, hw_f.2.1,
          fun i hi => hw_f.2.2 i (fun hif => hi (hf_sub hif))⟩, ⟨f, hf_bdry, hw_f⟩⟩
    exact ⟨hLkNe, hLkNodup, fun f hf => (hLkCard3 f hf).1, hLkEdgeMult, hVertLinks,
      hSkelConn, hBdryNe, hBdryConn, hBdryEdgesIff, hNoChords,
      φ_v, ψ_v, hCont_φ, hCont_ψ, hMaps_φ, hMaps_ψ, hLeft_φ, hRight_φ⟩

