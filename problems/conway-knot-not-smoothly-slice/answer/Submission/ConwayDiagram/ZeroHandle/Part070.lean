import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1sc_polycell_minmax_and_prefix_shell_push : ∀ (α₁ α₂ : ℝ),
      3 / 8 < α₁ →
      α₁ < α₂ →
      α₂ < 1 / 2 →
      FC1SCPushShellGeomSpec α₁ α₂ :=
by
  classical
  intro α₁ α₂ hα₁ hα₁₂ hα₂
  let ψ := fc1scPrefixShellPush α₁ α₂
  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl

  
  
  
  have hPillar1 :
      (∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ u : R3,
        (u ∈ wtClosedHomTet α ↔ (u ∈ stdTetSet3 ∧ wtTetGauge u ≤ α)) ∧
        (u ∈ wtOpenHomTet α ↔ (u ∈ stdTetSet3 ∧ wtTetGauge u < α)) ∧
        (u ∈ wtBdryHomTet α ↔ (u ∈ stdTetSet3 ∧ wtTetGauge u = α))) ∧
      (∀ u : R3,
        wtTetGauge u = 1 - 4 * min (min (1 - u 0 - u 1 - u 2) (u 0)) (min (u 1) (u 2))) ∧
      Continuous ψ ∧
      Set.MapsTo ψ (stdTetSet3 \ wtOpenHomTet (1 / 4)) (stdTetSet3 \ wtOpenHomTet α₁) ∧
      Set.InjOn ψ (stdTetSet3 \ wtOpenHomTet (1 / 4)) ∧
      (∀ u ∈ stdTetSet3 \ wtOpenHomTet (1 / 4),
        u ∉ wtBdryHomTet (1 / 4) → ψ u ∉ wtClosedHomTet α₁) ∧
      (∀ u : R3, α₂ ≤ wtTetGauge u → ψ u = u) ∧
      (∀ u ∈ stdTetSet3 \ wtOpenHomTet (1 / 4),
        wtTetGauge u ≤ α₂ → wtTetGauge (ψ u) ≤ α₂) := by
    let muFn : R3 → ℝ := fun u => min (min (1 - u 0 - u 1 - u 2) (u 0)) (min (u 1) (u 2))
    have hMu_le0 : ∀ u : R3, muFn u ≤ 1 - u 0 - u 1 - u 2 :=
      fun _ => le_trans (min_le_left _ _) (min_le_left _ _)
    have hMu_le1 : ∀ u : R3, muFn u ≤ u 0 :=
      fun _ => le_trans (min_le_left _ _) (min_le_right _ _)
    have hMu_le2 : ∀ u : R3, muFn u ≤ u 1 :=
      fun _ => le_trans (min_le_right _ _) (min_le_left _ _)
    have hMu_le3 : ∀ u : R3, muFn u ≤ u 2 :=
      fun _ => le_trans (min_le_right _ _) (min_le_right _ _)
    have hStdTet_iff_mu : ∀ u : R3, u ∈ stdTetSet3 ↔ 0 ≤ muFn u := by
      intro u
      simp only [stdTetSet3, Set.mem_ofPred_eq, muFn, le_min_iff]
      exact ⟨fun ⟨h0, h1, h2, hsum⟩ => ⟨⟨by linarith, h0⟩, ⟨h1, h2⟩⟩,
             fun ⟨⟨hl0, h0⟩, ⟨h1, h2⟩⟩ => ⟨h0, h1, h2, by linarith⟩⟩
    have hC2 : ∀ u : R3, wtTetGauge u = 1 - 4 * muFn u := by
      intro u
      unfold wtTetGauge
      set M := max (u 0 + u 1 + u 2 - 3 / 4) (max (1 / 4 - u 0) (max (1 / 4 - u 1) (1 / 4 - u 2)))
      have h0 := hMu_le0 u; have h1 := hMu_le1 u; have h2 := hMu_le2 u; have h3 := hMu_le3 u
      have hM_le : M ≤ 1 / 4 - muFn u :=
        max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
      have hM0 : u 0 + u 1 + u 2 - 3 / 4 ≤ M := le_max_left _ _
      have hM1 : 1 / 4 - u 0 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      have hM2 : 1 / 4 - u 1 ≤ M :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
      have hM3 : 1 / 4 - u 2 ≤ M :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
      have hMu_ge : 1 / 4 - M ≤ muFn u :=
        le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
      linarith
    have hBary0 : wtBary3 0 = 1 / 4 := rfl
    have hBary1 : wtBary3 1 = 1 / 4 := rfl
    have hBary2 : wtBary3 2 = 1 / 4 := rfl
    have hC1 : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ u : R3,
        (u ∈ wtClosedHomTet α ↔ (u ∈ stdTetSet3 ∧ wtTetGauge u ≤ α)) ∧
        (u ∈ wtOpenHomTet α ↔ (u ∈ stdTetSet3 ∧ wtTetGauge u < α)) ∧
        (u ∈ wtBdryHomTet α ↔ (u ∈ stdTetSet3 ∧ wtTetGauge u = α)) := by
      intro α ⟨hα_pos, hα_lt1⟩ u
      have hα_ne : α ≠ 0 := ne_of_gt hα_pos
      have hα_inv_pos : 0 < α⁻¹ := inv_pos.mpr hα_pos
      have hClosed : u ∈ wtClosedHomTet α ↔ (u ∈ stdTetSet3 ∧ wtTetGauge u ≤ α) := by
        constructor
        · rintro ⟨v, ⟨hv0, hv1, hv2, hvsum⟩, rfl⟩
          have hmu_ge : (1 - α) / 4 ≤ muFn ((1 - α) • wtBary3 + α • v) := by
            dsimp [muFn]
            rw [hBary0, hBary1, hBary2]
            refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
            · nlinarith
            · nlinarith
            · nlinarith
            · nlinarith
          refine ⟨(hStdTet_iff_mu _).mpr (by linarith), ?_⟩
          rw [hC2]
          linarith
        · rintro ⟨hu_tet, hu_gauge⟩
          rw [hC2] at hu_gauge
          have hmu_ge : (1 - α) / 4 ≤ muFn u := by linarith
          have hl0 : (1 - α) / 4 ≤ 1 - u 0 - u 1 - u 2 := le_trans hmu_ge (hMu_le0 u)
          have hl1 : (1 - α) / 4 ≤ u 0 := le_trans hmu_ge (hMu_le1 u)
          have hl2 : (1 - α) / 4 ≤ u 1 := le_trans hmu_ge (hMu_le2 u)
          have hl3 : (1 - α) / 4 ≤ u 2 := le_trans hmu_ge (hMu_le3 u)
          let v : R3 := wtBary3 + α⁻¹ • (u - wtBary3)
          have hv0 : v 0 = α⁻¹ * (u 0 - (1 - α) / 4) := by
            simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hBary0]
            field_simp [hα_ne]; ring
          have hv1 : v 1 = α⁻¹ * (u 1 - (1 - α) / 4) := by
            simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hBary1]
            field_simp [hα_ne]; ring
          have hv2 : v 2 = α⁻¹ * (u 2 - (1 - α) / 4) := by
            simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hBary2]
            field_simp [hα_ne]; ring
          have hv_sum : 1 - v 0 - v 1 - v 2 = α⁻¹ * ((1 - u 0 - u 1 - u 2) - (1 - α) / 4) := by
            rw [hv0, hv1, hv2]; field_simp [hα_ne]; ring
          refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
          · rw [hv0]; exact mul_nonneg (le_of_lt hα_inv_pos) (by linarith)
          · rw [hv1]; exact mul_nonneg (le_of_lt hα_inv_pos) (by linarith)
          · rw [hv2]; exact mul_nonneg (le_of_lt hα_inv_pos) (by linarith)
          · have hnn : 0 ≤ 1 - v 0 - v 1 - v 2 := by
              rw [hv_sum]; exact mul_nonneg (le_of_lt hα_inv_pos) (by linarith)
            linarith
          · refine hR3_ext ?_ ?_ ?_
            · simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hBary0]
              field_simp [hα_ne]; ring
            · simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hBary1]
              field_simp [hα_ne]; ring
            · simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hBary2]
              field_simp [hα_ne]; ring
      have hOpen : u ∈ wtOpenHomTet α ↔ (u ∈ stdTetSet3 ∧ wtTetGauge u < α) := by
        constructor
        · rintro ⟨v, ⟨hv0, hv1, hv2, hvsum⟩, rfl⟩
          have hmu_gt : (1 - α) / 4 < muFn ((1 - α) • wtBary3 + α • v) := by
            dsimp [muFn]
            rw [hBary0, hBary1, hBary2]
            refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)
            · nlinarith
            · nlinarith
            · nlinarith
            · nlinarith
          refine ⟨(hStdTet_iff_mu _).mpr (by linarith), ?_⟩
          rw [hC2]
          linarith
        · rintro ⟨_, hu_gauge⟩
          rw [hC2] at hu_gauge
          have hmu_gt : (1 - α) / 4 < muFn u := by linarith
          have hl0 : (1 - α) / 4 < 1 - u 0 - u 1 - u 2 := lt_of_lt_of_le hmu_gt (hMu_le0 u)
          have hl1 : (1 - α) / 4 < u 0 := lt_of_lt_of_le hmu_gt (hMu_le1 u)
          have hl2 : (1 - α) / 4 < u 1 := lt_of_lt_of_le hmu_gt (hMu_le2 u)
          have hl3 : (1 - α) / 4 < u 2 := lt_of_lt_of_le hmu_gt (hMu_le3 u)
          let v : R3 := wtBary3 + α⁻¹ • (u - wtBary3)
          have hv0 : v 0 = α⁻¹ * (u 0 - (1 - α) / 4) := by
            simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hBary0]
            field_simp [hα_ne]; ring
          have hv1 : v 1 = α⁻¹ * (u 1 - (1 - α) / 4) := by
            simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hBary1]
            field_simp [hα_ne]; ring
          have hv2 : v 2 = α⁻¹ * (u 2 - (1 - α) / 4) := by
            simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hBary2]
            field_simp [hα_ne]; ring
          have hv_sum : 1 - v 0 - v 1 - v 2 = α⁻¹ * ((1 - u 0 - u 1 - u 2) - (1 - α) / 4) := by
            rw [hv0, hv1, hv2]; field_simp [hα_ne]; ring
          refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
          · rw [hv0]; exact mul_pos hα_inv_pos (by linarith)
          · rw [hv1]; exact mul_pos hα_inv_pos (by linarith)
          · rw [hv2]; exact mul_pos hα_inv_pos (by linarith)
          · have hpos : 0 < 1 - v 0 - v 1 - v 2 := by
              rw [hv_sum]; exact mul_pos hα_inv_pos (by linarith)
            linarith
          · refine hR3_ext ?_ ?_ ?_
            · simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hBary0]
              field_simp [hα_ne]; ring
            · simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hBary1]
              field_simp [hα_ne]; ring
            · simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hBary2]
              field_simp [hα_ne]; ring
      have hBdry : u ∈ wtBdryHomTet α ↔ (u ∈ stdTetSet3 ∧ wtTetGauge u = α) := by
        simp only [wtBdryHomTet, Set.mem_sdiff, hClosed, hOpen]
        exact ⟨fun ⟨⟨hu, hle⟩, hnot⟩ => ⟨hu, le_antisymm hle (not_lt.mp fun hlt => hnot ⟨hu, hlt⟩)⟩,
               fun ⟨hu, heq⟩ => ⟨⟨hu, le_of_eq heq⟩, fun ⟨_, hlt⟩ => by linarith⟩⟩
      exact ⟨hClosed, hOpen, hBdry⟩

    
    have hCont_ψ : Continuous ψ := by
      let s₀_c : ℝ := (α₁ - 1 / 4) / (α₂ - 1 / 4)
      let l₀_c : R3 → ℝ := fun u => 1 - u 0 - u 1 - u 2
      let d₀_c : R3 → ℝ := fun u => l₀_c u - muFn u
      let d₁_c : R3 → ℝ := fun u => u 0 - muFn u
      let d₂_c : R3 → ℝ := fun u => u 1 - muFn u
      let d₃_c : R3 → ℝ := fun u => u 2 - muFn u
      let P₁_c : R3 → ℝ := d₀_c
      let P₂_c : R3 → ℝ := fun u => d₀_c u + d₁_c u
      let P₃_c : R3 → ℝ := fun u => d₀_c u + d₁_c u + d₂_c u
      let r_c : R3 → ℝ := fun u => d₀_c u + d₁_c u + d₂_c u + d₃_c u
      let ell_c : R3 → ℝ := fun u => max 0 (s₀_c * (α₂ - r_c u))
      let P'₁_c : R3 → ℝ := fun u => P₁_c u + min (P₁_c u) (ell_c u)
      let P'₂_c : R3 → ℝ := fun u => P₂_c u + min (P₂_c u) (ell_c u)
      let P'₃_c : R3 → ℝ := fun u => P₃_c u + min (P₃_c u) (ell_c u)
      let r'_c : R3 → ℝ := fun u => r_c u + min (r_c u) (ell_c u)
      let μ'_c : R3 → ℝ := fun u => (1 - r'_c u) / 4
      have hc0 : Continuous (fun u : R3 => u 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
      have hc1 : Continuous (fun u : R3 => u 1) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
      have hc2 : Continuous (fun u : R3 => u 2) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
      have hcl0 : Continuous l₀_c := ((continuous_const.sub hc0).sub hc1).sub hc2
      have hcμ : Continuous muFn := (hcl0.min hc0).min (hc1.min hc2)
      have hcd0 : Continuous d₀_c := hcl0.sub hcμ
      have hcd1 : Continuous d₁_c := hc0.sub hcμ
      have hcd2 : Continuous d₂_c := hc1.sub hcμ
      have hcd3 : Continuous d₃_c := hc2.sub hcμ
      have hcP1 : Continuous P₁_c := hcd0
      have hcP2 : Continuous P₂_c := hcd0.add hcd1
      have hcP3 : Continuous P₃_c := (hcd0.add hcd1).add hcd2
      have hcr : Continuous r_c := ((hcd0.add hcd1).add hcd2).add hcd3
      have hcell : Continuous ell_c :=
        continuous_const.max (continuous_const.mul (continuous_const.sub hcr))
      have hcP1' : Continuous P'₁_c := hcP1.add (hcP1.min hcell)
      have hcP2' : Continuous P'₂_c := hcP2.add (hcP2.min hcell)
      have hcP3' : Continuous P'₃_c := hcP3.add (hcP3.min hcell)
      have hcr' : Continuous r'_c := hcr.add (hcr.min hcell)
      have hcμ' : Continuous μ'_c := (continuous_const.sub hcr').div_const 4
      have hf0 : Continuous (fun u : R3 => μ'_c u + (P'₂_c u - P'₁_c u)) :=
        hcμ'.add (hcP2'.sub hcP1')
      have hf1 : Continuous (fun u : R3 => μ'_c u + (P'₃_c u - P'₂_c u)) :=
        hcμ'.add (hcP3'.sub hcP2')
      have hf2 : Continuous (fun u : R3 => μ'_c u + (r'_c u - P'₃_c u)) :=
        hcμ'.add (hcr'.sub hcP3')
      change Continuous (fun u : R3 => WithLp.toLp 2 (fun i : Fin 3 =>
        if i.val = 0 then μ'_c u + (P'₂_c u - P'₁_c u)
        else if i.val = 1 then μ'_c u + (P'₃_c u - P'₂_c u)
        else μ'_c u + (r'_c u - P'₃_c u)))
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact hf0
      · exact hf1
      · exact hf2

    
    let s₀ : ℝ := (α₁ - 1 / 4) / (α₂ - 1 / 4)
    have hα₂_sub_pos : 0 < α₂ - 1 / 4 := by linarith
    have hs₀_pos : 0 < s₀ := div_pos (by linarith) hα₂_sub_pos
    have hs₀_lt1 : s₀ < 1 := (div_lt_one hα₂_sub_pos).mpr (by linarith)
    have hs₀_mul : s₀ * (α₂ - 1 / 4) = α₁ - 1 / 4 := div_mul_cancel₀ _ (ne_of_gt hα₂_sub_pos)

    let phiFn : ℝ → ℝ → ℝ := fun t p => p + min p t
    have hPhi_strictMono : ∀ t : ℝ, StrictMono (phiFn t) := by
      intro t p q hpq
      dsimp [phiFn]
      rcases le_total p t with hpt | htp <;> rcases le_total q t with hqt | htq
      · rw [min_eq_left hpt, min_eq_left hqt]; linarith
      · rw [min_eq_left hpt, min_eq_right htq]; linarith
      · linarith
      · rw [min_eq_right htp, min_eq_right htq]; linarith
    have hPhi_zero : ∀ {t : ℝ}, 0 ≤ t → phiFn t 0 = 0 := by
      intro t ht; dsimp [phiFn]; rw [min_eq_left ht]; ring

    let tauFn : ℝ → ℝ := fun r => r + min r (max 0 (s₀ * (α₂ - r)))
    have hTau_mid : ∀ {r : ℝ}, 1 / 4 ≤ r → r ≤ α₂ → tauFn r = (1 - s₀) * r + s₀ * α₂ := by
      intro r hr_lo hr_hi
      dsimp [tauFn]
      have h_nonneg : 0 ≤ s₀ * (α₂ - r) := mul_nonneg (le_of_lt hs₀_pos) (by linarith)
      have h_le_top : s₀ * (α₂ - r) ≤ α₁ - 1 / 4 := by
        calc s₀ * (α₂ - r) ≤ s₀ * (α₂ - 1 / 4) :=
              mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hs₀_pos)
          _ = α₁ - 1 / 4 := hs₀_mul
      have h_le_r : s₀ * (α₂ - r) ≤ r := by linarith
      rw [max_eq_right h_nonneg, min_eq_right h_le_r]
      ring
    have hTau_hi : ∀ {r : ℝ}, α₂ ≤ r → tauFn r = r := by
      intro r hr
      dsimp [tauFn]
      have h_nonpos : s₀ * (α₂ - r) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs₀_pos) (by linarith)
      have hr_nonneg : 0 ≤ r := by linarith
      rw [max_eq_left h_nonpos, min_eq_right hr_nonneg, add_zero]
    have hTau_14 : tauFn (1 / 4) = α₁ := by
      rw [hTau_mid le_rfl (by linarith)]
      nlinarith
    have hTau_α2 : tauFn α₂ = α₂ := hTau_hi le_rfl
    have hTau_1 : tauFn 1 = 1 := hTau_hi (by linarith)
    have hTau_strict : ∀ {r₁ r₂ : ℝ}, 1 / 4 ≤ r₁ → r₁ < r₂ → tauFn r₁ < tauFn r₂ := by
      intro r₁ r₂ hr₁ hlt
      rcases le_or_gt r₂ α₂ with hr₂_le | hr₂_gt
      · rw [hTau_mid hr₁ (le_of_lt (lt_of_lt_of_le hlt hr₂_le)),
            hTau_mid (le_trans hr₁ (le_of_lt hlt)) hr₂_le]
        nlinarith
      · rcases le_or_gt r₁ α₂ with hr₁_le | hr₁_gt
        · rw [hTau_mid hr₁ hr₁_le, hTau_hi (le_of_lt hr₂_gt)]
          have h1 : (1 - s₀) * r₁ + s₀ * α₂ ≤ α₂ := by nlinarith
          linarith
        · rw [hTau_hi (le_of_lt hr₁_gt), hTau_hi (le_of_lt hr₂_gt)]
          exact hlt
    have hTau_mono : ∀ {r₁ r₂ : ℝ}, 1 / 4 ≤ r₁ → r₁ ≤ r₂ → tauFn r₁ ≤ tauFn r₂ := by
      intro r₁ r₂ hr₁ hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact le_of_lt (hTau_strict hr₁ hlt)
      · exact le_rfl
    have hTau_inj : ∀ {r₁ r₂ : ℝ}, 1 / 4 ≤ r₁ → 1 / 4 ≤ r₂ → tauFn r₁ = tauFn r₂ → r₁ = r₂ := by
      intro r₁ r₂ hr₁ hr₂ heq
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · exfalso; have := hTau_strict hr₁ hlt; linarith
      · rfl
      · exfalso; have := hTau_strict hr₂ hgt; linarith

    have hPsi_univ : ∀ u : R3,
        muFn (ψ u) = (1 - tauFn (wtTetGauge u)) / 4 ∧
        wtTetGauge (ψ u) = tauFn (wtTetGauge u) := by
      intro u
      let l₀ := 1 - u 0 - u 1 - u 2
      let l₁ := u 0
      let l₂ := u 1
      let l₃ := u 2
      let μ := muFn u
      let d₀ := l₀ - μ
      let d₁ := l₁ - μ
      let d₂ := l₂ - μ
      let d₃ := l₃ - μ
      let P₁ := d₀
      let P₂ := d₀ + d₁
      let P₃ := d₀ + d₁ + d₂
      let r := d₀ + d₁ + d₂ + d₃
      let ell := max 0 (s₀ * (α₂ - r))
      let P'₁ := phiFn ell P₁
      let P'₂ := phiFn ell P₂
      let P'₃ := phiFn ell P₃
      let r' := phiFn ell r
      let μ' := (1 - r') / 4
      have hr_eq : r = wtTetGauge u := by
        rw [hC2 u]; dsimp [r, d₀, d₁, d₂, d₃, l₀, l₁, l₂, l₃, μ]; ring
      have hr'_eq : r' = tauFn (wtTetGauge u) := by
        dsimp [r', phiFn, ell, tauFn]; rw [hr_eq]
      have hd0_nn : 0 ≤ d₀ := by linarith [hMu_le0 u]
      have hd1_nn : 0 ≤ d₁ := by linarith [hMu_le1 u]
      have hd2_nn : 0 ≤ d₂ := by linarith [hMu_le2 u]
      have hd3_nn : 0 ≤ d₃ := by linarith [hMu_le3 u]
      have hell_nn : 0 ≤ ell := le_max_left 0 _
      have hMono_ell : Monotone (phiFn ell) := (hPhi_strictMono ell).monotone
      have hP'1_nn : 0 ≤ P'₁ := by
        have := hMono_ell hd0_nn; rwa [hPhi_zero hell_nn] at this
      have hP'12 : P'₁ ≤ P'₂ := hMono_ell (by dsimp [P₁, P₂]; linarith)
      have hP'23 : P'₂ ≤ P'₃ := hMono_ell (by dsimp [P₂, P₃]; linarith)
      have hP'3r : P'₃ ≤ r' := hMono_ell (by dsimp [P₃, r]; linarith)
      have hψ0 : (ψ u) 0 = μ' + (P'₂ - P'₁) := rfl
      have hψ1 : (ψ u) 1 = μ' + (P'₃ - P'₂) := rfl
      have hψ2 : (ψ u) 2 = μ' + (r' - P'₃) := rfl
      have hψl0 : 1 - (ψ u) 0 - (ψ u) 1 - (ψ u) 2 = μ' + P'₁ := by
        rw [hψ0, hψ1, hψ2]; dsimp [μ']; ring
      have hMu_ge_μ' : μ' ≤ muFn (ψ u) := by
        dsimp [muFn]
        rw [hψl0, hψ0, hψ1, hψ2]
        exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
      have hChoice : μ = l₀ ∨ μ = l₁ ∨ μ = l₂ ∨ μ = l₃ := by
        dsimp [μ, muFn]
        rcases min_choice (min l₀ l₁) (min l₂ l₃) with h01 | h23
        · rw [h01]
          rcases min_choice l₀ l₁ with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        · rw [h23]
          rcases min_choice l₂ l₃ with h2 | h3
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3))
      have hMu_le_μ' : muFn (ψ u) ≤ μ' := by
        rcases hChoice with h0 | h1 | h2 | h3
        · have hP1_0 : P₁ = 0 := by dsimp [P₁, d₀]; linarith
          have hP'1_0 : P'₁ = 0 := by dsimp [P'₁]; rw [hP1_0, hPhi_zero hell_nn]
          calc muFn (ψ u) ≤ 1 - (ψ u) 0 - (ψ u) 1 - (ψ u) 2 := hMu_le0 (ψ u)
            _ = μ' + P'₁ := hψl0
            _ = μ' := by rw [hP'1_0, add_zero]
        · have hP12_eq : P₂ = P₁ := by dsimp [P₁, P₂, d₁]; linarith
          have hP'12_eq : P'₂ = P'₁ := by dsimp [P'₁, P'₂]; rw [hP12_eq]
          calc muFn (ψ u) ≤ (ψ u) 0 := hMu_le1 (ψ u)
            _ = μ' + (P'₂ - P'₁) := hψ0
            _ = μ' := by rw [hP'12_eq]; ring
        · have hP23_eq : P₃ = P₂ := by dsimp [P₂, P₃, d₂]; linarith
          have hP'23_eq : P'₃ = P'₂ := by dsimp [P'₂, P'₃]; rw [hP23_eq]
          calc muFn (ψ u) ≤ (ψ u) 1 := hMu_le2 (ψ u)
            _ = μ' + (P'₃ - P'₂) := hψ1
            _ = μ' := by rw [hP'23_eq]; ring
        · have hP3r_eq : r = P₃ := by dsimp [P₃, r, d₃]; linarith
          have hP'3r_eq : r' = P'₃ := by dsimp [P'₃, r']; rw [hP3r_eq]
          calc muFn (ψ u) ≤ (ψ u) 2 := hMu_le3 (ψ u)
            _ = μ' + (r' - P'₃) := hψ2
            _ = μ' := by rw [hP'3r_eq]; ring
      have hMu_eq : muFn (ψ u) = (1 - tauFn (wtTetGauge u)) / 4 := by
        have := le_antisymm hMu_le_μ' hMu_ge_μ'
        dsimp [μ'] at this
        rwa [hr'_eq] at this
      refine ⟨hMu_eq, ?_⟩
      rw [hC2 (ψ u), hMu_eq]
      ring

    
    have hC7 : ∀ u : R3, α₂ ≤ wtTetGauge u → ψ u = u := by
      intro u hr_ge
      let l₀ := 1 - u 0 - u 1 - u 2
      let μ := muFn u
      let d₀ := l₀ - μ
      let d₁ := u 0 - μ
      let d₂ := u 1 - μ
      let d₃ := u 2 - μ
      let P₁ := d₀
      let P₂ := d₀ + d₁
      let P₃ := d₀ + d₁ + d₂
      let r := d₀ + d₁ + d₂ + d₃
      have hr_eq : r = wtTetGauge u := by rw [hC2 u]; dsimp [r, d₀, d₁, d₂, d₃, l₀, μ]; ring
      have hell_zero : max 0 (s₀ * (α₂ - r)) = 0 := by
        refine max_eq_left ?_
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs₀_pos) (by linarith)
      have hd0 : 0 ≤ d₀ := by linarith [hMu_le0 u]
      have hd1 : 0 ≤ d₁ := by linarith [hMu_le1 u]
      have hd2 : 0 ≤ d₂ := by linarith [hMu_le2 u]
      have hd3 : 0 ≤ d₃ := by linarith [hMu_le3 u]
      have hmP1 : min P₁ (max 0 (s₀ * (α₂ - r))) = 0 := by
        rw [hell_zero]; exact min_eq_right hd0
      have hmP2 : min P₂ (max 0 (s₀ * (α₂ - r))) = 0 := by
        rw [hell_zero]; exact min_eq_right (by dsimp [P₂]; linarith)
      have hmP3 : min P₃ (max 0 (s₀ * (α₂ - r))) = 0 := by
        rw [hell_zero]; exact min_eq_right (by dsimp [P₃]; linarith)
      have hmr : min r (max 0 (s₀ * (α₂ - r))) = 0 := by
        rw [hell_zero]; exact min_eq_right (by dsimp [r]; linarith)
      have hμ_eq : (1 - (r + min r (max 0 (s₀ * (α₂ - r))))) / 4 = μ := by
        rw [hmr, add_zero, hr_eq, hC2 u]; ring
      refine hR3_ext ?_ ?_ ?_
      · change (1 - (r + min r (max 0 (s₀ * (α₂ - r))))) / 4 +
            ((P₂ + min P₂ (max 0 (s₀ * (α₂ - r)))) - (P₁ + min P₁ (max 0 (s₀ * (α₂ - r))))) = u 0
        rw [hμ_eq, hmP1, hmP2]; dsimp [P₁, P₂, d₁]; ring
      · change (1 - (r + min r (max 0 (s₀ * (α₂ - r))))) / 4 +
            ((P₃ + min P₃ (max 0 (s₀ * (α₂ - r)))) - (P₂ + min P₂ (max 0 (s₀ * (α₂ - r))))) = u 1
        rw [hμ_eq, hmP2, hmP3]; dsimp [P₂, P₃, d₂]; ring
      · change (1 - (r + min r (max 0 (s₀ * (α₂ - r))))) / 4 +
            ((r + min r (max 0 (s₀ * (α₂ - r)))) - (P₃ + min P₃ (max 0 (s₀ * (α₂ - r))))) = u 2
        rw [hμ_eq, hmP3, hmr]; dsimp [P₃, r, d₃]; ring

    have h14_mem : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hα₁_mem : α₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hShell_iff : ∀ u : R3,
        u ∈ stdTetSet3 \ wtOpenHomTet (1 / 4) ↔
          (1 / 4 ≤ wtTetGauge u ∧ wtTetGauge u ≤ 1) := by
      intro u
      rw [Set.mem_sdiff, (hC1 (1 / 4) h14_mem u).2.1, hStdTet_iff_mu]
      constructor
      · rintro ⟨hmu, hnot⟩
        have hle1 : wtTetGauge u ≤ 1 := by rw [hC2 u]; linarith
        have hge14 : 1 / 4 ≤ wtTetGauge u :=
          not_lt.mp fun hlt => hnot ⟨hmu, hlt⟩
        exact ⟨hge14, hle1⟩
      · rintro ⟨hge14, hle1⟩
        have hmu : 0 ≤ muFn u := by rw [hC2 u] at hle1; linarith
        exact ⟨hmu, fun ⟨_, hlt⟩ => by linarith⟩

    
    have hC4 : Set.MapsTo ψ (stdTetSet3 \ wtOpenHomTet (1 / 4))
        (stdTetSet3 \ wtOpenHomTet α₁) := by
      intro u hu
      obtain ⟨hr_lo, hr_hi⟩ := (hShell_iff u).mp hu
      obtain ⟨hMu_ψ, hGauge_ψ⟩ := hPsi_univ u
      have hτ_lo : α₁ ≤ tauFn (wtTetGauge u) := by
        rw [← hTau_14]; exact hTau_mono le_rfl hr_lo
      have hτ_hi : tauFn (wtTetGauge u) ≤ 1 := by
        rw [← hTau_1]; exact hTau_mono hr_lo hr_hi
      refine ⟨(hStdTet_iff_mu (ψ u)).mpr ?_, ?_⟩
      · rw [hMu_ψ]; linarith
      · rw [(hC1 α₁ hα₁_mem (ψ u)).2.1]
        rintro ⟨_, hlt⟩
        linarith

    
    have hC5 : Set.InjOn ψ (stdTetSet3 \ wtOpenHomTet (1 / 4)) := by
      let P₁_of : R3 → ℝ := fun u => (1 - u 0 - u 1 - u 2) - muFn u
      let P₂_of : R3 → ℝ := fun u => P₁_of u + (u 0 - muFn u)
      let P₃_of : R3 → ℝ := fun u => P₂_of u + (u 1 - muFn u)
      let r_of : R3 → ℝ := fun u => P₃_of u + (u 2 - muFn u)
      let ell_of : R3 → ℝ := fun u => max 0 (s₀ * (α₂ - r_of u))
      let μ'_of : R3 → ℝ := fun u => (1 - phiFn (ell_of u) (r_of u)) / 4
      have hPsi_c0 : ∀ u : R3,
          (ψ u) 0 = μ'_of u + (phiFn (ell_of u) (P₂_of u) - phiFn (ell_of u) (P₁_of u)) :=
        fun _ => rfl
      have hPsi_c1 : ∀ u : R3,
          (ψ u) 1 = μ'_of u + (phiFn (ell_of u) (P₃_of u) - phiFn (ell_of u) (P₂_of u)) :=
        fun _ => rfl
      have hPsi_c2 : ∀ u : R3,
          (ψ u) 2 = μ'_of u + (phiFn (ell_of u) (r_of u) - phiFn (ell_of u) (P₃_of u)) :=
        fun _ => rfl
      intro u₁ hu₁ u₂ hu₂ hEq
      obtain ⟨hr1_lo, _⟩ := (hShell_iff u₁).mp hu₁
      obtain ⟨hr2_lo, _⟩ := (hShell_iff u₂).mp hu₂
      have hGauge_eq : tauFn (wtTetGauge u₁) = tauFn (wtTetGauge u₂) := by
        rw [← (hPsi_univ u₁).2, ← (hPsi_univ u₂).2, hEq]
      have hr_eq : wtTetGauge u₁ = wtTetGauge u₂ := hTau_inj hr1_lo hr2_lo hGauge_eq
      have hμ_eq : muFn u₁ = muFn u₂ := by
        have h1 := hC2 u₁; have h2 := hC2 u₂; linarith
      have hr_of_eq : r_of u₁ = r_of u₂ := by
        dsimp [r_of, P₃_of, P₂_of, P₁_of]; rw [hμ_eq]; ring
      have hell_of_eq : ell_of u₁ = ell_of u₂ := by
        dsimp [ell_of]; rw [hr_of_eq]
      have hμ'_of_eq : μ'_of u₁ = μ'_of u₂ := by
        dsimp [μ'_of]; rw [hell_of_eq, hr_of_eq]
      have hc0_eq : (ψ u₁) 0 = (ψ u₂) 0 := congrArg (fun x : R3 => x 0) hEq
      have hc1_eq : (ψ u₁) 1 = (ψ u₂) 1 := congrArg (fun x : R3 => x 1) hEq
      have hc2_eq : (ψ u₁) 2 = (ψ u₂) 2 := congrArg (fun x : R3 => x 2) hEq
      rw [hPsi_c0 u₁, hPsi_c0 u₂, hμ'_of_eq, hell_of_eq] at hc0_eq
      rw [hPsi_c1 u₁, hPsi_c1 u₂, hμ'_of_eq, hell_of_eq] at hc1_eq
      rw [hPsi_c2 u₁, hPsi_c2 u₂, hμ'_of_eq, hell_of_eq, hr_of_eq] at hc2_eq
      have hP'3_eq : phiFn (ell_of u₂) (P₃_of u₁) = phiFn (ell_of u₂) (P₃_of u₂) := by linarith
      have hP'2_eq : phiFn (ell_of u₂) (P₂_of u₁) = phiFn (ell_of u₂) (P₂_of u₂) := by linarith
      have hP'1_eq : phiFn (ell_of u₂) (P₁_of u₁) = phiFn (ell_of u₂) (P₁_of u₂) := by linarith
      have hP3_eq : P₃_of u₁ = P₃_of u₂ := (hPhi_strictMono (ell_of u₂)).injective hP'3_eq
      have hP2_eq : P₂_of u₁ = P₂_of u₂ := (hPhi_strictMono (ell_of u₂)).injective hP'2_eq
      have hP1_eq : P₁_of u₁ = P₁_of u₂ := (hPhi_strictMono (ell_of u₂)).injective hP'1_eq
      dsimp [P₁_of, P₂_of, P₃_of] at hP1_eq hP2_eq hP3_eq
      rw [hμ_eq] at hP1_eq hP2_eq hP3_eq
      exact hR3_ext (by linarith) (by linarith) (by linarith)

    
    have hC6 : ∀ u ∈ stdTetSet3 \ wtOpenHomTet (1 / 4),
        u ∉ wtBdryHomTet (1 / 4) → ψ u ∉ wtClosedHomTet α₁ := by
      intro u hu hnot_bdry h_in_cl
      obtain ⟨hr_lo, _⟩ := (hShell_iff u).mp hu
      rw [(hC1 (1 / 4) h14_mem u).2.2] at hnot_bdry
      have hr_ne : wtTetGauge u ≠ 1 / 4 := fun heq => hnot_bdry ⟨hu.1, heq⟩
      have hr_gt : 1 / 4 < wtTetGauge u := lt_of_le_of_ne hr_lo hr_ne.symm
      have hτ_gt : α₁ < wtTetGauge (ψ u) := by
        rw [(hPsi_univ u).2, ← hTau_14]
        exact hTau_strict le_rfl hr_gt
      have h_le : wtTetGauge (ψ u) ≤ α₁ := ((hC1 α₁ hα₁_mem (ψ u)).1.mp h_in_cl).2
      linarith

    
    have hC8 : ∀ u ∈ stdTetSet3 \ wtOpenHomTet (1 / 4),
        wtTetGauge u ≤ α₂ → wtTetGauge (ψ u) ≤ α₂ := by
      intro u hu hr_le
      obtain ⟨hr_lo, _⟩ := (hShell_iff u).mp hu
      rw [(hPsi_univ u).2, ← hTau_α2]
      exact hTau_mono hr_lo hr_le

    exact ⟨hC1, hC2, hCont_ψ, hC4, hC5, hC6, hC7, hC8⟩

  
  
  
  have hPillar2 :
      (∀ (X : Set R3) (cells : List PolyCell3) (planes : List (R3 × ℝ)),
        IsPolyCellPartition X cells →
        let cells' := ocSplitPolyCellsMany planes cells
        IsPolyCellPartition X cells' ∧
        (∀ H' ∈ cells', ∃ H ∈ cells, polyCellSet H' ⊆ polyCellSet H) ∧
        (∀ H' ∈ cells', ∀ p ∈ planes,
          (∀ q ∈ polyCellSet H', inner ℝ p.1 q ≤ p.2) ∨
          (∀ q ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 q))) ∧
      (∀ (X : Set R3) (cells : List PolyCell3) (F : R3 → R3),
        IsPolyCellPartition X cells →
        (∀ H ∈ cells, ∃ U_H : R3 →ᵃ[ℝ] R3, Set.EqOn F U_H (polyCellSet H)) →
        ∃ cells' : List PolyCell3,
          IsPolyCellPartition X cells' ∧
          (∀ H' ∈ cells', ∃ H ∈ cells, polyCellSet H' ⊆ polyCellSet H) ∧
          (∀ H' ∈ cells', ∃ V_H' : R3 →ᵃ[ℝ] R3, Set.EqOn (ψ ∘ F) V_H' (polyCellSet H'))) := by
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
        exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

    have hConvex_cell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
      intro H x hx y hy a b ha hb hab p hp
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
          ≤ a * p.2 + b * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
              (mul_le_mul_of_nonneg_left (hy p hp) hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]

    have hCell_append : ∀ H₁ H₂ : PolyCell3,
        polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
      intro H₁ H₂
      ext x
      simp only [polyCellSet, Set.mem_ofPred_eq, Set.mem_inter_iff, List.mem_append]
      exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
             fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩

    have hClosed_unionList : ∀ L : List PolyCell3,
        IsClosed {x : R3 | ∃ H' ∈ L, x ∈ polyCellSet H'} := by
      intro L
      induction L with
      | nil =>
        have hEq : {x : R3 | ∃ H' ∈ ([] : List PolyCell3), x ∈ polyCellSet H'} = ∅ := by
          ext x; simp
        rw [hEq]; exact isClosed_empty
      | cons H rest ih =>
        have hEq : {x : R3 | ∃ H' ∈ H :: rest, x ∈ polyCellSet H'} =
            polyCellSet H ∪ {x : R3 | ∃ H' ∈ rest, x ∈ polyCellSet H'} := by
          ext x; simp
        rw [hEq]; exact (hClosed_cell H).union ih

    
    have hSplitOne : ∀ (p : R3 × ℝ) (H : PolyCell3),
        (interior (polyCellSet H)).Nonempty →
        let L := ocSplitPolyCellByPlane p H
        (∀ H' ∈ L, (interior (polyCellSet H')).Nonempty) ∧
        (∀ i j : Fin L.length, i ≠ j →
          Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j]))) ∧
        polyCellSet H = {x : R3 | ∃ H' ∈ L, x ∈ polyCellSet H'} ∧
        (∀ H' ∈ L, polyCellSet H' ⊆ polyCellSet H) ∧
        (∀ H' ∈ L,
          (∀ q ∈ polyCellSet H', inner ℝ p.1 q ≤ p.2) ∨
          (∀ q ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 q)) := by
      intro p H hNe
      by_cases hp0 : p.1 = 0
      · have hdec : @decide (p.1 = 0) (Classical.propDecidable _) = true :=
          @decide_eq_true _ (Classical.propDecidable _) hp0
        have hL : ocSplitPolyCellByPlane p H = [H] := by
          simp [ocSplitPolyCellByPlane, hdec]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro H' hH'; rw [hL] at hH'; rw [List.mem_singleton.mp hH']; exact hNe
        · intro i j hij
          exfalso
          have hi : i.val < 1 := by simpa [hL] using i.isLt
          have hj : j.val < 1 := by simpa [hL] using j.isLt
          exact hij (Fin.ext (by omega))
        · ext x; simp [hL]
        · intro H' hH'; rw [hL] at hH'; rw [List.mem_singleton.mp hH']
        · intro H' _
          rcases le_total (0 : ℝ) p.2 with h0le | hle0
          · left; intro q _; rw [hp0, inner_zero_left]; exact h0le
          · right; intro q _; rw [hp0, inner_zero_left]; exact hle0
      · have hdec : @decide (p.1 = 0) (Classical.propDecidable _) = false :=
          @decide_eq_false _ (Classical.propDecidable _) hp0
        let v := p.1
        let c := p.2
        let H_neg := H ++ [p]
        let H_pos := H ++ [(-v, -c)]
        let pred : PolyCell3 → Bool := fun H' =>
          @decide (interior (polyCellSet H')).Nonempty (Classical.propDecidable _)
        have hL : ocSplitPolyCellByPlane p H = ([H_neg, H_pos]).filter pred := by
          simp [ocSplitPolyCellByPlane, hdec, H_neg, H_pos, v, c, pred]
        have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hp0
        have hv_sq_pos : 0 < inner ℝ v v := by
          rw [real_inner_self_eq_norm_sq]; exact pow_pos hv_norm_pos 2
        have hSet_neg : polyCellSet H_neg = {x ∈ polyCellSet H | inner ℝ v x ≤ c} := by
          rw [hCell_append]; ext x; simp [polyCellSet, v, c]
        have hSet_pos : polyCellSet H_pos = {x ∈ polyCellSet H | c ≤ inner ℝ v x} := by
          rw [hCell_append]; ext x
          simp only [polyCellSet, Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_singleton,
            forall_eq, inner_neg_left]
          exact ⟨fun ⟨hx, hn⟩ => ⟨hx, by linarith⟩, fun ⟨hx, hc⟩ => ⟨hx, by linarith⟩⟩
        have hPerturb : ∀ {S : Set R3} {y : R3}, IsOpen S → y ∈ S →
            ∃ δ : ℝ, 0 < δ ∧ y + δ • v ∈ S ∧ y - δ • v ∈ S := by
          intro S y hOpen hy
          obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen y hy
          let δ : ℝ := ε / (2 * ‖v‖)
          have hδ : 0 < δ := div_pos hε (by linarith)
          have hnorm_δv : ‖δ • v‖ < ε := by
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt hδ)]
            dsimp [δ]
            have hv_ne : ‖v‖ ≠ 0 := ne_of_gt hv_norm_pos
            have hEq : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp [hv_ne]
            linarith
          refine ⟨δ, hδ, hBall ?_, hBall ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hnorm_δv
          · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hnorm_δv
        have hDisjNP : Disjoint (interior (polyCellSet H_neg)) (interior (polyCellSet H_pos)) := by
          rw [Set.disjoint_left]
          intro y hy_neg hy_pos
          obtain ⟨δ, hδ, hy_plus, _⟩ := hPerturb isOpen_interior hy_neg
          have h_in_neg : y + δ • v ∈ polyCellSet H_neg := interior_subset hy_plus
          rw [hSet_neg] at h_in_neg
          have h_in_pos : y ∈ polyCellSet H_pos := interior_subset hy_pos
          rw [hSet_pos] at h_in_pos
          have h_eval : inner ℝ v (y + δ • v) = inner ℝ v y + δ * inner ℝ v v := by
            rw [inner_add_right, real_inner_smul_right]
          have h_step_pos : 0 < δ * inner ℝ v v := mul_pos hδ hv_sq_pos
          linarith [h_in_neg.2, h_in_pos.2]
        have hSub : ∀ H' ∈ ocSplitPolyCellByPlane p H, polyCellSet H' ⊆ polyCellSet H := by
          intro H' hH'
          rw [hL, List.mem_filter] at hH'
          rcases List.mem_cons.mp hH'.1 with rfl | hrest
          · rw [hSet_neg]; exact fun _ hx => hx.1
          · rw [List.mem_singleton.mp hrest, hSet_pos]; exact fun _ hx => hx.1
        have hDisjM : ∀ M : List PolyCell3, M = ([H_neg, H_pos]).filter pred →
            ∀ i j : Fin M.length, i ≠ j →
              Disjoint (interior (polyCellSet M[i])) (interior (polyCellSet M[j])) := by
          intro M hM
          cases hb1 : pred H_neg <;> cases hb2 : pred H_pos <;>
            simp only [List.filter, hb1, hb2] at hM <;> subst hM
          · intro i; exact Fin.elim0 i
          · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
          · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
          · intro i j hij
            fin_cases i <;> fin_cases j
            · exact absurd rfl hij
            · exact hDisjNP
            · exact hDisjNP.symm
            · exact absurd rfl hij
        refine ⟨?_, hDisjM _ hL, ?_, hSub, ?_⟩
        · intro H' hH'
          rw [hL, List.mem_filter] at hH'
          exact @of_decide_eq_true _ (Classical.propDecidable _) hH'.2
        · refine Set.Subset.antisymm ?_ (fun x ⟨H', hH', hx⟩ => hSub H' hH' hx)
          have hClEq : closure (interior (polyCellSet H)) = polyCellSet H := by
            rw [(hConvex_cell H).closure_interior_eq_closure_of_nonempty_interior hNe,
                (hClosed_cell H).closure_eq]
          rw [← hClEq]
          refine closure_minimal ?_ (hClosed_unionList _)
          intro y hy
          let O_neg : Set R3 := interior (polyCellSet H) ∩ {z : R3 | inner ℝ v z < c}
          let O_pos : Set R3 := interior (polyCellSet H) ∩ {z : R3 | c < inner ℝ v z}
          have hO_neg_sub : O_neg ⊆ interior (polyCellSet H_neg) := by
            refine interior_maximal ?_
              (isOpen_interior.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const))
            intro z ⟨hzH, hzlt⟩
            rw [hSet_neg]
            exact ⟨interior_subset hzH, le_of_lt hzlt⟩
          have hO_pos_sub : O_pos ⊆ interior (polyCellSet H_pos) := by
            refine interior_maximal ?_
              (isOpen_interior.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id)))
            intro z ⟨hzH, hzgt⟩
            rw [hSet_pos]
            exact ⟨interior_subset hzH, le_of_lt hzgt⟩
          rcases lt_trichotomy (inner ℝ v y) c with hlt | heq | hgt
          · have hne_neg : (interior (polyCellSet H_neg)).Nonempty :=
              ⟨y, hO_neg_sub ⟨hy, hlt⟩⟩
            refine ⟨H_neg, ?_, ?_⟩
            · rw [hL, List.mem_filter]
              exact ⟨List.mem_cons_self, @decide_eq_true _ (Classical.propDecidable _) hne_neg⟩
            · rw [hSet_neg]; exact ⟨interior_subset hy, le_of_lt hlt⟩
          · obtain ⟨δ, hδ, _, hy_minus⟩ := hPerturb isOpen_interior hy
            have h_eval : inner ℝ v (y - δ • v) < c := by
              rw [inner_sub_right, real_inner_smul_right, heq]
              linarith [mul_pos hδ hv_sq_pos]
            have hne_neg : (interior (polyCellSet H_neg)).Nonempty :=
              ⟨y - δ • v, hO_neg_sub ⟨hy_minus, h_eval⟩⟩
            refine ⟨H_neg, ?_, ?_⟩
            · rw [hL, List.mem_filter]
              exact ⟨List.mem_cons_self, @decide_eq_true _ (Classical.propDecidable _) hne_neg⟩
            · rw [hSet_neg]; exact ⟨interior_subset hy, le_of_eq heq⟩
          · have hne_pos : (interior (polyCellSet H_pos)).Nonempty :=
              ⟨y, hO_pos_sub ⟨hy, hgt⟩⟩
            refine ⟨H_pos, ?_, ?_⟩
            · rw [hL, List.mem_filter]
              exact ⟨by simp, @decide_eq_true _ (Classical.propDecidable _) hne_pos⟩
            · rw [hSet_pos]; exact ⟨interior_subset hy, le_of_lt hgt⟩
        · intro H' hH'
          rw [hL, List.mem_filter] at hH'
          rcases List.mem_cons.mp hH'.1 with rfl | hrest
          · left; intro q hq; rw [hSet_neg] at hq; exact hq.2
          · right; rw [List.mem_singleton.mp hrest]; intro q hq; rw [hSet_pos] at hq; exact hq.2

    
    have hFlatSplitAux : ∀ (p_of : PolyCell3 → R3 × ℝ) (cs : List PolyCell3),
        (∀ H ∈ cs, (interior (polyCellSet H)).Nonempty) →
        (∀ i j : Fin cs.length, i ≠ j →
          Disjoint (interior (polyCellSet cs[i])) (interior (polyCellSet cs[j]))) →
        let cs' := cs.flatMap (fun H => ocSplitPolyCellByPlane (p_of H) H)
        (∀ k' : Fin cs'.length, ∃ k : Fin cs.length,
          polyCellSet cs'[k'] ⊆ polyCellSet cs[k]) ∧
        (∀ i' j' : Fin cs'.length, i' ≠ j' →
          Disjoint (interior (polyCellSet cs'[i'])) (interior (polyCellSet cs'[j']))) := by
      intro p_of cs
      induction cs with
      | nil =>
        intro _ _
        exact ⟨fun k' => Fin.elim0 k', fun i' => Fin.elim0 i'⟩
      | cons H rest ih =>
        intro hInt hDisj
        let L₀ := ocSplitPolyCellByPlane (p_of H) H
        let L_rest := rest.flatMap (fun K => ocSplitPolyCellByPlane (p_of K) K)
        have hH_ne : (interior (polyCellSet H)).Nonempty := hInt H List.mem_cons_self
        obtain ⟨_, hDisj_L0, _, hSub_L0, _⟩ := hSplitOne (p_of H) H hH_ne
        have hInt_rest : ∀ K ∈ rest, (interior (polyCellSet K)).Nonempty :=
          fun K hK => hInt K (List.mem_cons_of_mem H hK)
        have hDisj_rest : ∀ a b : Fin rest.length, a ≠ b →
            Disjoint (interior (polyCellSet rest[a])) (interior (polyCellSet rest[b])) := by
          intro a b hab
          have hne : (⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩ : Fin (H :: rest).length) ≠
              ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩ := by
            intro heq; apply hab; exact Fin.ext (Nat.succ.inj (Fin.ext_iff.mp heq))
          exact hDisj ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩
            ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩ hne
        obtain ⟨ih_idx, ih_disj⟩ := ih hInt_rest hDisj_rest
        change (∀ k' : Fin (L₀ ++ L_rest).length, _) ∧
               (∀ i' j' : Fin (L₀ ++ L_rest).length, _)
        have hlen_app : (L₀ ++ L_rest).length = L₀.length + L_rest.length := List.length_append
        have hIdx : ∀ k' : Fin (L₀ ++ L_rest).length, ∃ k : Fin (H :: rest).length,
            polyCellSet (L₀ ++ L_rest)[k'] ⊆ polyCellSet (H :: rest)[k] := by
          intro k'
          by_cases hk : k'.val < L₀.length
          · refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_⟩
            have hget : (L₀ ++ L_rest)[k'] = L₀[k'.val] := List.getElem_append_left hk
            rw [hget]
            exact hSub_L0 L₀[k'.val] (List.getElem_mem hk)
          · have hk_ge : L₀.length ≤ k'.val := not_lt.mp hk
            have hk_lt : k'.val - L₀.length < L_rest.length := by
              have := k'.isLt; omega
            obtain ⟨m, hm⟩ := ih_idx ⟨k'.val - L₀.length, hk_lt⟩
            refine ⟨⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩, ?_⟩
            have hget : (L₀ ++ L_rest)[k'] = L_rest[k'.val - L₀.length] :=
              List.getElem_append_right hk_ge
            rw [hget]
            exact hm
        refine ⟨hIdx, ?_⟩
        intro i' j' hij'
        change Disjoint (interior (polyCellSet (L₀ ++ L_rest)[i']))
                        (interior (polyCellSet (L₀ ++ L_rest)[j']))
        by_cases hi : i'.val < L₀.length <;> by_cases hj : j'.val < L₀.length
        · have hi_eq : (L₀ ++ L_rest)[i'] = L₀[i'.val] := List.getElem_append_left hi
          have hj_eq : (L₀ ++ L_rest)[j'] = L₀[j'.val] := List.getElem_append_left hj
          rw [hi_eq, hj_eq]
          refine hDisj_L0 ⟨i'.val, hi⟩ ⟨j'.val, hj⟩ ?_
          intro heq
          injection heq with hval
          exact hij' (Fin.ext hval)
        · have hi_eq : (L₀ ++ L_rest)[i'] = L₀[i'.val] := List.getElem_append_left hi
          have hj_ge : L₀.length ≤ j'.val := not_lt.mp hj
          have hj_lt : j'.val - L₀.length < L_rest.length := by
            have := j'.isLt; omega
          have hj_eq : (L₀ ++ L_rest)[j'] = L_rest[j'.val - L₀.length] :=
            List.getElem_append_right hj_ge
          obtain ⟨m, hm⟩ := ih_idx ⟨j'.val - L₀.length, hj_lt⟩
          rw [hi_eq, hj_eq]
          have hSub_i : polyCellSet L₀[i'.val] ⊆ polyCellSet (H :: rest)[0] :=
            hSub_L0 L₀[i'.val] (List.getElem_mem hi)
          have hSub_j : polyCellSet L_rest[j'.val - L₀.length] ⊆
              polyCellSet (H :: rest)[m.val + 1] := hm
          have h0m : (⟨0, Nat.zero_lt_succ _⟩ : Fin (H :: rest).length) ≠
              ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ := by
            intro heq
            have hval : 0 = m.val + 1 := congrArg Fin.val heq
            omega
          exact Disjoint.mono (interior_mono hSub_i) (interior_mono hSub_j)
            (hDisj ⟨0, Nat.zero_lt_succ _⟩ ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ h0m)
        · have hi_ge : L₀.length ≤ i'.val := not_lt.mp hi
          have hi_lt : i'.val - L₀.length < L_rest.length := by
            have := i'.isLt; omega
          have hi_eq : (L₀ ++ L_rest)[i'] = L_rest[i'.val - L₀.length] :=
            List.getElem_append_right hi_ge
          have hj_eq : (L₀ ++ L_rest)[j'] = L₀[j'.val] := List.getElem_append_left hj
          obtain ⟨m, hm⟩ := ih_idx ⟨i'.val - L₀.length, hi_lt⟩
          rw [hi_eq, hj_eq]
          have hSub_i : polyCellSet L_rest[i'.val - L₀.length] ⊆
              polyCellSet (H :: rest)[m.val + 1] := hm
          have hSub_j : polyCellSet L₀[j'.val] ⊆ polyCellSet (H :: rest)[0] :=
            hSub_L0 L₀[j'.val] (List.getElem_mem hj)
          have hm0 : (⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ : Fin (H :: rest).length) ≠
              ⟨0, Nat.zero_lt_succ _⟩ := by
            intro heq
            have hval : m.val + 1 = 0 := congrArg Fin.val heq
            omega
          exact Disjoint.mono (interior_mono hSub_i) (interior_mono hSub_j)
            (hDisj ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ ⟨0, Nat.zero_lt_succ _⟩ hm0)
        · have hi_ge : L₀.length ≤ i'.val := not_lt.mp hi
          have hj_ge : L₀.length ≤ j'.val := not_lt.mp hj
          have hi_lt : i'.val - L₀.length < L_rest.length := by
            have := i'.isLt; omega
          have hj_lt : j'.val - L₀.length < L_rest.length := by
            have := j'.isLt; omega
          have hi_eq : (L₀ ++ L_rest)[i'] = L_rest[i'.val - L₀.length] :=
            List.getElem_append_right hi_ge
          have hj_eq : (L₀ ++ L_rest)[j'] = L_rest[j'.val - L₀.length] :=
            List.getElem_append_right hj_ge
          rw [hi_eq, hj_eq]
          refine ih_disj ⟨i'.val - L₀.length, hi_lt⟩ ⟨j'.val - L₀.length, hj_lt⟩ ?_
          intro heq
          have hval : i'.val - L₀.length = j'.val - L₀.length := Fin.ext_iff.mp heq
          exact hij' (Fin.ext (by omega))

    have hFlatSplit : ∀ {X : Set R3} (p_of : PolyCell3 → R3 × ℝ) (cs : List PolyCell3),
        IsPolyCellPartition X cs →
        let cs' := cs.flatMap (fun H => ocSplitPolyCellByPlane (p_of H) H)
        IsPolyCellPartition X cs' ∧
        (∀ H' ∈ cs', ∃ H ∈ cs,
          polyCellSet H' ⊆ polyCellSet H ∧
          ((∀ q ∈ polyCellSet H', inner ℝ (p_of H).1 q ≤ (p_of H).2) ∨
           (∀ q ∈ polyCellSet H', (p_of H).2 ≤ inner ℝ (p_of H).1 q))) := by
      intro X p_of cs ⟨hInt, hDisj, hX⟩
      let cs' := cs.flatMap (fun H => ocSplitPolyCellByPlane (p_of H) H)
      obtain ⟨_, hDisj'⟩ := hFlatSplitAux p_of cs hInt hDisj
      refine ⟨⟨?_, hDisj', ?_⟩, ?_⟩
      · intro H' hH'
        obtain ⟨H, hH_mem, hH'_in⟩ := List.mem_flatMap.mp hH'
        exact (hSplitOne (p_of H) H (hInt H hH_mem)).1 H' hH'_in
      · rw [hX]
        ext x
        simp only [Set.mem_ofPred_eq, List.mem_flatMap]
        constructor
        · rintro ⟨H, hH_mem, hx⟩
          have hUnion := (hSplitOne (p_of H) H (hInt H hH_mem)).2.2.1
          rw [hUnion] at hx
          obtain ⟨H', hH'_in, hx'⟩ := hx
          exact ⟨H', ⟨H, hH_mem, hH'_in⟩, hx'⟩
        · rintro ⟨H', ⟨H, hH_mem, hH'_in⟩, hx'⟩
          exact ⟨H, hH_mem, (hSplitOne (p_of H) H (hInt H hH_mem)).2.2.2.1 H' hH'_in hx'⟩
      · intro H' hH'
        obtain ⟨H, hH_mem, hH'_in⟩ := List.mem_flatMap.mp hH'
        have hSp := hSplitOne (p_of H) H (hInt H hH_mem)
        exact ⟨H, hH_mem, hSp.2.2.2.1 H' hH'_in, hSp.2.2.2.2 H' hH'_in⟩

    have hSplitListEq : ∀ (p : R3 × ℝ) (cs : List PolyCell3),
        ocSplitPolyCellsList p cs = cs.flatMap (fun H => ocSplitPolyCellByPlane p H) := by
      intro p cs
      induction cs with
      | nil => rfl
      | cons H rest ih => simp [ocSplitPolyCellsList, ih]

    
    have hC9 : ∀ (X : Set R3) (cells : List PolyCell3) (planes : List (R3 × ℝ)),
        IsPolyCellPartition X cells →
        let cells' := ocSplitPolyCellsMany planes cells
        IsPolyCellPartition X cells' ∧
        (∀ H' ∈ cells', ∃ H ∈ cells, polyCellSet H' ⊆ polyCellSet H) ∧
        (∀ H' ∈ cells', ∀ p ∈ planes,
          (∀ q ∈ polyCellSet H', inner ℝ p.1 q ≤ p.2) ∨
          (∀ q ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 q)) := by
      intro X cells planes
      revert cells
      induction planes with
      | nil =>
        intro cells hPart
        exact ⟨hPart, fun H' hH' => ⟨H', hH', Set.Subset.rfl⟩, fun _ _ _ hp => nomatch hp⟩
      | cons p ps ih =>
        intro cells hPart
        let cells₁ := ocSplitPolyCellsList p cells
        have hEq1 : cells₁ = cells.flatMap (fun H => ocSplitPolyCellByPlane p H) :=
          hSplitListEq p cells
        obtain ⟨hPart₁, hRel₁⟩ := hFlatSplit (fun _ => p) cells hPart
        rw [← hEq1] at hPart₁ hRel₁
        obtain ⟨hPart', hRel_ps, hSide_ps⟩ := ih cells₁ hPart₁
        refine ⟨hPart', ?_, ?_⟩
        · intro H' hH'
          obtain ⟨H₁, hH₁, hSub₁⟩ := hRel_ps H' hH'
          obtain ⟨H, hH, hSub₀, _⟩ := hRel₁ H₁ hH₁
          exact ⟨H, hH, Set.Subset.trans hSub₁ hSub₀⟩
        · intro H' hH' q_pl hq_pl
          rcases List.mem_cons.mp hq_pl with rfl | hmem_ps
          · obtain ⟨H₁, hH₁, hSub₁⟩ := hRel_ps H' hH'
            obtain ⟨_, _, _, hSide₀⟩ := hRel₁ H₁ hH₁
            rcases hSide₀ with hle | hge
            · exact Or.inl (fun x hx => hle x (hSub₁ hx))
            · exact Or.inr (fun x hx => hge x (hSub₁ hx))
          · exact hSide_ps H' hH' q_pl hmem_ps

    
    have hC10 : ∀ (X : Set R3) (cells : List PolyCell3) (F : R3 → R3),
        IsPolyCellPartition X cells →
        (∀ H ∈ cells, ∃ U_H : R3 →ᵃ[ℝ] R3, Set.EqOn F U_H (polyCellSet H)) →
        ∃ cells' : List PolyCell3,
          IsPolyCellPartition X cells' ∧
          (∀ H' ∈ cells', ∃ H ∈ cells, polyCellSet H' ⊆ polyCellSet H) ∧
          (∀ H' ∈ cells', ∃ V_H' : R3 →ᵃ[ℝ] R3, Set.EqOn (ψ ∘ F) V_H' (polyCellSet H')) := by
      intro X cells F hPart₀ hF_aff
      let hasAff1 : List PolyCell3 → (R3 → ℝ) → Prop := fun cs f =>
        ∀ H ∈ cs, ∃ a : R3 × ℝ, ∀ q ∈ polyCellSet H, f q = inner ℝ a.1 q + a.2
      let isRef : List PolyCell3 → List PolyCell3 → Prop := fun cs₁ cs₂ =>
        ∀ H₂ ∈ cs₂, ∃ H₁ ∈ cs₁, polyCellSet H₂ ⊆ polyCellSet H₁
      have hRef_trans : ∀ {c₁ c₂ c₃}, isRef c₁ c₂ → isRef c₂ c₃ → isRef c₁ c₃ := by
        intro c₁ c₂ c₃ h12 h23 H₃ hH₃
        obtain ⟨H₂, hH₂, hs₂⟩ := h23 H₃ hH₃
        obtain ⟨H₁, hH₁, hs₁⟩ := h12 H₂ hH₂
        exact ⟨H₁, hH₁, Set.Subset.trans hs₂ hs₁⟩
      have hAff_mono : ∀ {c₁ c₂ f}, isRef c₁ c₂ → hasAff1 c₁ f → hasAff1 c₂ f := by
        intro c₁ c₂ f hR hf H₂ hH₂
        obtain ⟨H₁, hH₁, hSub⟩ := hR H₂ hH₂
        obtain ⟨a, ha⟩ := hf H₁ hH₁
        exact ⟨a, fun q hq => ha q (hSub hq)⟩
      have hAff_const : ∀ cs (c : ℝ), hasAff1 cs (fun _ => c) := by
        intro cs c _ _
        refine ⟨(0, c), fun q _ => ?_⟩
        rw [inner_zero_left, zero_add]
      have hAff_add : ∀ {cs f g}, hasAff1 cs f → hasAff1 cs g →
          hasAff1 cs (fun q => f q + g q) := by
        intro cs f g hf hg H hH
        obtain ⟨a, ha⟩ := hf H hH
        obtain ⟨b, hb⟩ := hg H hH
        refine ⟨(a.1 + b.1, a.2 + b.2), fun q hq => ?_⟩
        dsimp only
        rw [ha q hq, hb q hq, inner_add_left]; ring
      have hAff_sub : ∀ {cs f g}, hasAff1 cs f → hasAff1 cs g →
          hasAff1 cs (fun q => f q - g q) := by
        intro cs f g hf hg H hH
        obtain ⟨a, ha⟩ := hf H hH
        obtain ⟨b, hb⟩ := hg H hH
        refine ⟨(a.1 - b.1, a.2 - b.2), fun q hq => ?_⟩
        dsimp only
        rw [ha q hq, hb q hq, inner_sub_left]; ring
      have hAff_smul : ∀ {cs f} (s : ℝ), hasAff1 cs f →
          hasAff1 cs (fun q => s * f q) := by
        intro cs f s hf H hH
        obtain ⟨a, ha⟩ := hf H hH
        refine ⟨(s • a.1, s * a.2), fun q hq => ?_⟩
        dsimp only
        rw [ha q hq, real_inner_smul_left]; ring
      have hSplitPair : ∀ (cs : List PolyCell3) (f₁ f₂ : R3 → ℝ),
          IsPolyCellPartition X cs →
          hasAff1 cs f₁ → hasAff1 cs f₂ →
          ∃ cs' : List PolyCell3,
            IsPolyCellPartition X cs' ∧
            isRef cs cs' ∧
            hasAff1 cs' (fun q => min (f₁ q) (f₂ q)) ∧
            hasAff1 cs' (fun q => max (f₁ q) (f₂ q)) := by
        intro cs f₁ f₂ hP hf₁ hf₂
        let a₁ : PolyCell3 → R3 × ℝ := fun H =>
          if h : H ∈ cs then Classical.choose (hf₁ H h) else (0, 0)
        let a₂ : PolyCell3 → R3 × ℝ := fun H =>
          if h : H ∈ cs then Classical.choose (hf₂ H h) else (0, 0)
        let p_of : PolyCell3 → R3 × ℝ := fun H =>
          ((a₁ H).1 - (a₂ H).1, (a₂ H).2 - (a₁ H).2)
        obtain ⟨hP', hRel'⟩ := hFlatSplit p_of cs hP
        refine ⟨cs.flatMap (fun H => ocSplitPolyCellByPlane (p_of H) H), hP', ?_, ?_, ?_⟩
        · intro H' hH'
          obtain ⟨H, hH, hSub, _⟩ := hRel' H' hH'
          exact ⟨H, hH, hSub⟩
        · intro H' hH'
          obtain ⟨H, hH, hSub, hSide⟩ := hRel' H' hH'
          have ha₁_spec : ∀ q ∈ polyCellSet H, f₁ q = inner ℝ (a₁ H).1 q + (a₁ H).2 := by
            dsimp [a₁]; simp only [hH, ↓reduceDIte]; exact Classical.choose_spec (hf₁ H hH)
          have ha₂_spec : ∀ q ∈ polyCellSet H, f₂ q = inner ℝ (a₂ H).1 q + (a₂ H).2 := by
            dsimp [a₂]; simp only [hH, ↓reduceDIte]; exact Classical.choose_spec (hf₂ H hH)
          rcases hSide with hle | hge
          · refine ⟨a₁ H, fun q hq => ?_⟩
            dsimp only
            have hqH := hSub hq
            have h12 : f₁ q ≤ f₂ q := by
              have h_in := hle q hq
              dsimp [p_of] at h_in
              rw [inner_sub_left] at h_in
              rw [ha₁_spec q hqH, ha₂_spec q hqH]
              linarith
            rw [min_eq_left h12, ha₁_spec q hqH]
          · refine ⟨a₂ H, fun q hq => ?_⟩
            dsimp only
            have hqH := hSub hq
            have h21 : f₂ q ≤ f₁ q := by
              have h_in := hge q hq
              dsimp [p_of] at h_in
              rw [inner_sub_left] at h_in
              rw [ha₁_spec q hqH, ha₂_spec q hqH]
              linarith
            rw [min_eq_right h21, ha₂_spec q hqH]
        · intro H' hH'
          obtain ⟨H, hH, hSub, hSide⟩ := hRel' H' hH'
          have ha₁_spec : ∀ q ∈ polyCellSet H, f₁ q = inner ℝ (a₁ H).1 q + (a₁ H).2 := by
            dsimp [a₁]; simp only [hH, ↓reduceDIte]; exact Classical.choose_spec (hf₁ H hH)
          have ha₂_spec : ∀ q ∈ polyCellSet H, f₂ q = inner ℝ (a₂ H).1 q + (a₂ H).2 := by
            dsimp [a₂]; simp only [hH, ↓reduceDIte]; exact Classical.choose_spec (hf₂ H hH)
          rcases hSide with hle | hge
          · refine ⟨a₂ H, fun q hq => ?_⟩
            dsimp only
            have hqH := hSub hq
            have h12 : f₁ q ≤ f₂ q := by
              have h_in := hle q hq
              dsimp [p_of] at h_in
              rw [inner_sub_left] at h_in
              rw [ha₁_spec q hqH, ha₂_spec q hqH]
              linarith
            rw [max_eq_right h12, ha₂_spec q hqH]
          · refine ⟨a₁ H, fun q hq => ?_⟩
            dsimp only
            have hqH := hSub hq
            have h21 : f₂ q ≤ f₁ q := by
              have h_in := hge q hq
              dsimp [p_of] at h_in
              rw [inner_sub_left] at h_in
              rw [ha₁_spec q hqH, ha₂_spec q hqH]
              linarith
            rw [max_eq_left h21, ha₁_spec q hqH]

      
      let e₀ : R3 := BraidClosure.mkR3 1 0 0
      let e₁ : R3 := BraidClosure.mkR3 0 1 0
      let e₂ : R3 := BraidClosure.mkR3 0 0 1
      have hq_decomp : ∀ q : R3, q = q 0 • e₀ + q 1 • e₁ + q 2 • e₂ := by
        intro q
        refine hR3_ext ?_ ?_ ?_
        · simp [e₀, e₁, e₂, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        · simp [e₀, e₁, e₂, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        · simp [e₀, e₁, e₂, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hF_coord : ∀ i : Fin 3, hasAff1 cells (fun q => (F q) i) := by
        intro i H hH
        obtain ⟨U_H, hU_H⟩ := hF_aff H hH
        let w : R3 := BraidClosure.mkR3 ((U_H.linear e₀) i) ((U_H.linear e₁) i) ((U_H.linear e₂) i)
        refine ⟨(w, (U_H 0) i), fun q hq => ?_⟩
        dsimp only
        rw [hU_H hq]
        have hAffEq : U_H q = U_H.linear q + U_H 0 := by
          have hv : U_H (q +ᵥ (0 : R3)) = U_H.linear q +ᵥ U_H 0 := U_H.map_vadd 0 q
          simpa only [vadd_eq_add, add_zero] using hv
        rw [hAffEq, PiLp.add_apply]
        have hLinEq : U_H.linear q =
            q 0 • U_H.linear e₀ + q 1 • U_H.linear e₁ + q 2 • U_H.linear e₂ := by
          conv_lhs => rw [hq_decomp q]
          rw [map_add, map_add, map_smul, map_smul, map_smul]
        rw [hLinEq]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        change q 0 * (U_H.linear e₀) i + q 1 * (U_H.linear e₁) i +
            q 2 * (U_H.linear e₂) i + (U_H 0) i =
            (q 0 * w 0 + q 1 * w 1 + q 2 * w 2) + (U_H 0) i
        rw [show w 0 = (U_H.linear e₀) i from rfl,
            show w 1 = (U_H.linear e₁) i from rfl,
            show w 2 = (U_H.linear e₂) i from rfl]

      
      let s₀ : ℝ := (α₁ - 1 / 4) / (α₂ - 1 / 4)
      let l₀_f : R3 → ℝ := fun q => 1 - (F q) 0 - (F q) 1 - (F q) 2
      let l₁_f : R3 → ℝ := fun q => (F q) 0
      let l₂_f : R3 → ℝ := fun q => (F q) 1
      let l₃_f : R3 → ℝ := fun q => (F q) 2
      let m₀₁_f : R3 → ℝ := fun q => min (l₀_f q) (l₁_f q)
      let m₂₃_f : R3 → ℝ := fun q => min (l₂_f q) (l₃_f q)
      let μ_f : R3 → ℝ := fun q => min (m₀₁_f q) (m₂₃_f q)
      let d₀_f : R3 → ℝ := fun q => l₀_f q - μ_f q
      let d₁_f : R3 → ℝ := fun q => l₁_f q - μ_f q
      let d₂_f : R3 → ℝ := fun q => l₂_f q - μ_f q
      let d₃_f : R3 → ℝ := fun q => l₃_f q - μ_f q
      let P₁_f : R3 → ℝ := d₀_f
      let P₂_f : R3 → ℝ := fun q => d₀_f q + d₁_f q
      let P₃_f : R3 → ℝ := fun q => d₀_f q + d₁_f q + d₂_f q
      let r_f : R3 → ℝ := fun q => d₀_f q + d₁_f q + d₂_f q + d₃_f q
      let s_arg_f : R3 → ℝ := fun q => s₀ * (α₂ - r_f q)
      let ell_f : R3 → ℝ := fun q => max 0 (s_arg_f q)
      let P'₁_f : R3 → ℝ := fun q => P₁_f q + min (P₁_f q) (ell_f q)
      let P'₂_f : R3 → ℝ := fun q => P₂_f q + min (P₂_f q) (ell_f q)
      let P'₃_f : R3 → ℝ := fun q => P₃_f q + min (P₃_f q) (ell_f q)
      let r'_f : R3 → ℝ := fun q => r_f q + min (r_f q) (ell_f q)
      let μ'_f : R3 → ℝ := fun q => (1 / 4 : ℝ) * (1 - r'_f q)

      have hl₁_0 : hasAff1 cells l₁_f := hF_coord 0
      have hl₂_0 : hasAff1 cells l₂_f := hF_coord 1
      have hl₃_0 : hasAff1 cells l₃_f := hF_coord 2
      have hl₀_0 : hasAff1 cells l₀_f :=
        hAff_sub (hAff_sub (hAff_sub (hAff_const cells 1) hl₁_0) hl₂_0) hl₃_0

      obtain ⟨cs₁, hPart₁, hR01, hm01_1, _⟩ := hSplitPair cells l₀_f l₁_f hPart₀ hl₀_0 hl₁_0
      obtain ⟨cs₂, hPart₂, hR12, hm23_2, _⟩ :=
        hSplitPair cs₁ l₂_f l₃_f hPart₁ (hAff_mono hR01 hl₂_0) (hAff_mono hR01 hl₃_0)
      obtain ⟨cs₃, hPart₃, hR23, hμ_3, _⟩ :=
        hSplitPair cs₂ m₀₁_f m₂₃_f hPart₂ (hAff_mono hR12 hm01_1) hm23_2
      have hR03 : isRef cells cs₃ := hRef_trans hR01 (hRef_trans hR12 hR23)
      have hd₀_3 : hasAff1 cs₃ d₀_f := hAff_sub (hAff_mono hR03 hl₀_0) hμ_3
      have hd₁_3 : hasAff1 cs₃ d₁_f := hAff_sub (hAff_mono hR03 hl₁_0) hμ_3
      have hd₂_3 : hasAff1 cs₃ d₂_f := hAff_sub (hAff_mono hR03 hl₂_0) hμ_3
      have hd₃_3 : hasAff1 cs₃ d₃_f := hAff_sub (hAff_mono hR03 hl₃_0) hμ_3
      have hP₁_3 : hasAff1 cs₃ P₁_f := hd₀_3
      have hP₂_3 : hasAff1 cs₃ P₂_f := hAff_add hd₀_3 hd₁_3
      have hP₃_3 : hasAff1 cs₃ P₃_f := hAff_add hP₂_3 hd₂_3
      have hr_3 : hasAff1 cs₃ r_f := hAff_add hP₃_3 hd₃_3
      have hs_arg_3 : hasAff1 cs₃ s_arg_f := hAff_smul s₀ (hAff_sub (hAff_const cs₃ α₂) hr_3)

      obtain ⟨cs₄, hPart₄, hR34, _, hell_4⟩ :=
        hSplitPair cs₃ (fun _ => 0) s_arg_f hPart₃ (hAff_const cs₃ 0) hs_arg_3
      obtain ⟨cs₅, hPart₅, hR45, hmP₁_5, _⟩ :=
        hSplitPair cs₄ P₁_f ell_f hPart₄ (hAff_mono hR34 hP₁_3) hell_4
      have hR35 : isRef cs₃ cs₅ := hRef_trans hR34 hR45
      obtain ⟨cs₆, hPart₆, hR56, hmP₂_6, _⟩ :=
        hSplitPair cs₅ P₂_f ell_f hPart₅ (hAff_mono hR35 hP₂_3) (hAff_mono hR45 hell_4)
      have hR36 : isRef cs₃ cs₆ := hRef_trans hR35 hR56
      have hR46 : isRef cs₄ cs₆ := hRef_trans hR45 hR56
      obtain ⟨cs₇, hPart₇, hR67, hmP₃_7, _⟩ :=
        hSplitPair cs₆ P₃_f ell_f hPart₆ (hAff_mono hR36 hP₃_3) (hAff_mono hR46 hell_4)
      have hR37 : isRef cs₃ cs₇ := hRef_trans hR36 hR67
      have hR47 : isRef cs₄ cs₇ := hRef_trans hR46 hR67
      obtain ⟨cs₈, hPart₈, hR78, hmr_8, _⟩ :=
        hSplitPair cs₇ r_f ell_f hPart₇ (hAff_mono hR37 hr_3) (hAff_mono hR47 hell_4)

      have hR58 : isRef cs₅ cs₈ := hRef_trans hR56 (hRef_trans hR67 hR78)
      have hR68 : isRef cs₆ cs₈ := hRef_trans hR67 hR78
      have hR38 : isRef cs₃ cs₈ := hRef_trans hR37 hR78
      have hR08 : isRef cells cs₈ := hRef_trans hR03 hR38

      have hP'₁_8 : hasAff1 cs₈ P'₁_f := hAff_add (hAff_mono hR38 hP₁_3) (hAff_mono hR58 hmP₁_5)
      have hP'₂_8 : hasAff1 cs₈ P'₂_f := hAff_add (hAff_mono hR38 hP₂_3) (hAff_mono hR68 hmP₂_6)
      have hP'₃_8 : hasAff1 cs₈ P'₃_f := hAff_add (hAff_mono hR38 hP₃_3) (hAff_mono hR78 hmP₃_7)
      have hr'_8 : hasAff1 cs₈ r'_f := hAff_add (hAff_mono hR38 hr_3) hmr_8
      have hμ'_8 : hasAff1 cs₈ μ'_f := hAff_smul (1 / 4 : ℝ) (hAff_sub (hAff_const cs₈ 1) hr'_8)

      have hout₀ : hasAff1 cs₈ (fun q => μ'_f q + (P'₂_f q - P'₁_f q)) :=
        hAff_add hμ'_8 (hAff_sub hP'₂_8 hP'₁_8)
      have hout₁ : hasAff1 cs₈ (fun q => μ'_f q + (P'₃_f q - P'₂_f q)) :=
        hAff_add hμ'_8 (hAff_sub hP'₃_8 hP'₂_8)
      have hout₂ : hasAff1 cs₈ (fun q => μ'_f q + (r'_f q - P'₃_f q)) :=
        hAff_add hμ'_8 (hAff_sub hr'_8 hP'₃_8)

      refine ⟨cs₈, hPart₈, hR08, ?_⟩
      intro H' hH'
      obtain ⟨⟨w₀, c₀⟩, hw₀⟩ := hout₀ H' hH'
      obtain ⟨⟨w₁, c₁⟩, hw₁⟩ := hout₁ H' hH'
      obtain ⟨⟨w₂, c₂⟩, hw₂⟩ := hout₂ H' hH'
      let L_lin : R3 →ₗ[ℝ] R3 := {
        toFun := fun q => BraidClosure.mkR3 (inner ℝ w₀ q) (inner ℝ w₁ q) (inner ℝ w₂ q)
        map_add' := fun x y => by
          refine hR3_ext ?_ ?_ ?_ <;> simp [BraidClosure.mkR3, PiLp.add_apply, inner_add_right]
        map_smul' := fun s x => by
          refine hR3_ext ?_ ?_ ?_ <;>
            simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right]
      }
      let V_H' : R3 →ᵃ[ℝ] R3 :=
        L_lin.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 c₀ c₁ c₂)
      refine ⟨V_H', fun q hq => ?_⟩
      have hV_eval : V_H' q =
          BraidClosure.mkR3 (inner ℝ w₀ q + c₀) (inner ℝ w₁ q + c₁) (inner ℝ w₂ q + c₂) := by
        change L_lin q + BraidClosure.mkR3 c₀ c₁ c₂ = _
        refine hR3_ext ?_ ?_ ?_ <;> simp [L_lin, BraidClosure.mkR3, PiLp.add_apply]
      rw [hV_eval]
      refine hR3_ext ?_ ?_ ?_
      · rw [hmk0, ← hw₀ q hq]
        change (1 - r'_f q) / 4 + (P'₂_f q - P'₁_f q) = μ'_f q + (P'₂_f q - P'₁_f q)
        dsimp [μ'_f]; ring
      · rw [hmk1, ← hw₁ q hq]
        change (1 - r'_f q) / 4 + (P'₃_f q - P'₂_f q) = μ'_f q + (P'₃_f q - P'₂_f q)
        dsimp [μ'_f]; ring
      · rw [hmk2, ← hw₂ q hq]
        change (1 - r'_f q) / 4 + (r'_f q - P'₃_f q) = μ'_f q + (r'_f q - P'₃_f q)
        dsimp [μ'_f]; ring

    exact ⟨hC9, hC10⟩

  
  
  
  have hPillar3 : ∀ T : Tet3,
      Set.InjOn (fun b : Fin 4 → ℝ => b 0 • T.1 + b 1 • T.2.1 + b 2 • T.2.2.1 + b 3 • T.2.2.2)
        {b : Fin 4 → ℝ | (∀ j : Fin 4, 0 ≤ b j) ∧ ∑ j : Fin 4, b j = 1} →
      tetDet T ≠ 0 ∧
      let T_pos : Tet3 := if 0 < tetDet T then T else (T.1, T.2.1, T.2.2.2, T.2.2.1)
      0 < tetDet T_pos ∧
      (∀ b : Fin 4 → ℝ, (∀ j : Fin 4, 0 ≤ b j) → ∑ j : Fin 4, b j = 1 →
        b 0 • T.1 + b 1 • T.2.1 + b 2 • T.2.2.1 + b 3 • T.2.2.2 ∈ polyCellSet (tetCell T_pos)) ∧
      (∀ x ∈ polyCellSet (tetCell T_pos),
        0 ≤ tetBary0 T_pos x ∧ 0 ≤ tetBary1 T_pos x ∧
        0 ≤ tetBary2 T_pos x ∧ 0 ≤ tetBary3 T_pos x ∧
        tetBary0 T_pos x + tetBary1 T_pos x + tetBary2 T_pos x + tetBary3 T_pos x = 1 ∧
        x = tetBary0 T_pos x • T_pos.1 + tetBary1 T_pos x • T_pos.2.1 +
            tetBary2 T_pos x • T_pos.2.2.1 + tetBary3 T_pos x • T_pos.2.2.2) := by
    have hCramer : ∀ u v w d : R3,
        inner ℝ (crossR3 v w) d • u + inner ℝ (crossR3 w u) d • v +
          inner ℝ (crossR3 u v) d • w = det3Vec u v w • d := by
      intro u v w d
      refine hR3_ext ?_ ?_ ?_ <;>
        simp only [det3Vec, crossR3, BraidClosure.mkR3, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        dsimp <;> ring
    have hDoubleCross : ∀ u v : R3,
        crossR3 u (crossR3 u v) = inner ℝ u v • u - inner ℝ u u • v := by
      intro u v
      refine hR3_ext ?_ ?_ ?_ <;>
        simp only [crossR3, BraidClosure.mkR3, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
        dsimp <;> ring
    have hCrossDet : ∀ a b c : R3, inner ℝ (crossR3 a b) c = det3Vec a b c := by
      intro a b c
      simp only [det3Vec, crossR3, BraidClosure.mkR3, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_three]
      dsimp; ring
    have hCrossZeroR : ∀ u : R3, crossR3 u 0 = 0 := by
      intro u
      refine hR3_ext ?_ ?_ ?_ <;> simp [crossR3, BraidClosure.mkR3]
    have hDetCyc1 : ∀ u v w : R3, det3Vec v w u = det3Vec u v w := by
      intro u v w; unfold det3Vec; ring
    have hDetCyc2 : ∀ u v w : R3, det3Vec w u v = det3Vec u v w := by
      intro u v w; unfold det3Vec; ring
    have hDetSwap23 : ∀ u v w : R3, det3Vec u w v = - det3Vec u v w := by
      intro u v w; unfold det3Vec; ring
    have hCrossOrthL : ∀ a b : R3, inner ℝ (crossR3 a b) a = 0 := by
      intro a b; rw [hCrossDet]; unfold det3Vec; ring
    have hCrossOrthR : ∀ a b : R3, inner ℝ (crossR3 a b) b = 0 := by
      intro a b; rw [hCrossDet]; unfold det3Vec; ring

    intro T hInj
    let u := T.2.1 - T.1
    let v := T.2.2.1 - T.1
    let w := T.2.2.2 - T.1

    
    have hDet_ne : tetDet T ≠ 0 := by
      intro hDet0
      have hNull : ∃ c₁ c₂ c₃ : ℝ,
          c₁ • u + c₂ • v + c₃ • w = 0 ∧ 0 < |c₁| + |c₂| + |c₃| := by
        by_cases hu0 : u = 0
        · refine ⟨1, 0, 0, ?_, by norm_num⟩
          rw [hu0, smul_zero, zero_smul, zero_smul, add_zero, add_zero]
        · by_cases hcross0 : crossR3 u v = 0
          · have h_iuu : 0 < inner ℝ u u := by
              rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr hu0) 2
            refine ⟨inner ℝ u v, - inner ℝ u u, 0, ?_, ?_⟩
            · have h1 := hDoubleCross u v
              rw [hcross0, hCrossZeroR] at h1
              rw [zero_smul, add_zero, neg_smul, ← sub_eq_add_neg, ← h1]
            · have h_abs : 0 < |- inner ℝ u u| := by rw [abs_neg, abs_of_pos h_iuu]; exact h_iuu
              linarith [abs_nonneg (inner ℝ u v), abs_nonneg (0 : ℝ)]
          · set n := crossR3 u v
            have h_inn : 0 < inner ℝ n n := by
              rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr hcross0) 2
            have hCr := hCramer u v n w
            have hnw0 : inner ℝ (crossR3 u v) w = 0 := by
              rw [hCrossDet]; exact hDet0
            have hdet_n : det3Vec u v n = inner ℝ n n := by
              rw [← hCrossDet u v n]
            rw [hnw0, zero_smul, add_zero, hdet_n] at hCr
            refine ⟨inner ℝ (crossR3 v n) w, inner ℝ (crossR3 n u) w, - inner ℝ n n, ?_, ?_⟩
            · rw [neg_smul, ← sub_eq_add_neg, hCr, sub_self]
            · have h_abs : 0 < |- inner ℝ n n| := by rw [abs_neg, abs_of_pos h_inn]; exact h_inn
              linarith [abs_nonneg (inner ℝ (crossR3 v n) w),
                        abs_nonneg (inner ℝ (crossR3 n u) w)]
      obtain ⟨c₁, c₂, c₃, hComb0, hNormPos⟩ := hNull
      let c₀ := -(c₁ + c₂ + c₃)
      let M := |c₀| + |c₁| + |c₂| + |c₃|
      have hM_pos : 0 < M := by dsimp [M]; linarith [abs_nonneg c₀]
      let δ := 1 / (8 * M)
      have hδ_pos : 0 < δ := div_pos zero_lt_one (by linarith)
      have hBound : ∀ x : ℝ, |x| ≤ M → 0 ≤ 1 / 4 + δ * x := by
        intro x hx
        have h1 : |δ * x| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_pos hδ_pos]
          dsimp [δ]
          calc 1 / (8 * M) * |x| ≤ 1 / (8 * M) * M :=
                mul_le_mul_of_nonneg_left hx (le_of_lt hδ_pos)
            _ = 1 / 8 := by field_simp [ne_of_gt hM_pos]
        linarith [(abs_le.mp h1).1]
      let b₁ : Fin 4 → ℝ := fun _ => 1 / 4
      let b₂ : Fin 4 → ℝ := ![1 / 4 + δ * c₀, 1 / 4 + δ * c₁, 1 / 4 + δ * c₂, 1 / 4 + δ * c₃]
      have hb₁_mem : b₁ ∈ {b : Fin 4 → ℝ | (∀ j : Fin 4, 0 ≤ b j) ∧ ∑ j : Fin 4, b j = 1} := by
        refine ⟨fun _ => by norm_num [b₁], ?_⟩
        rw [Fin.sum_univ_four]; norm_num [b₁]
      have hb₂_mem : b₂ ∈ {b : Fin 4 → ℝ | (∀ j : Fin 4, 0 ≤ b j) ∧ ∑ j : Fin 4, b j = 1} := by
        refine ⟨?_, ?_⟩
        · intro j
          fin_cases j
          · exact hBound c₀ (by dsimp [M]; linarith [abs_nonneg c₁, abs_nonneg c₂, abs_nonneg c₃])
          · exact hBound c₁ (by dsimp [M]; linarith [abs_nonneg c₀, abs_nonneg c₂, abs_nonneg c₃])
          · exact hBound c₂ (by dsimp [M]; linarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₃])
          · exact hBound c₃ (by dsimp [M]; linarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₂])
        · rw [Fin.sum_univ_four]
          change (1 / 4 + δ * c₀) + (1 / 4 + δ * c₁) + (1 / 4 + δ * c₂) + (1 / 4 + δ * c₃) = 1
          dsimp [c₀]; ring
      have hEvalEq :
          b₁ 0 • T.1 + b₁ 1 • T.2.1 + b₁ 2 • T.2.2.1 + b₁ 3 • T.2.2.2 =
          b₂ 0 • T.1 + b₂ 1 • T.2.1 + b₂ 2 • T.2.2.1 + b₂ 3 • T.2.2.2 := by
        have hDiff :
            (b₂ 0 • T.1 + b₂ 1 • T.2.1 + b₂ 2 • T.2.2.1 + b₂ 3 • T.2.2.2) -
            (b₁ 0 • T.1 + b₁ 1 • T.2.1 + b₁ 2 • T.2.2.1 + b₁ 3 • T.2.2.2) =
            δ • (c₁ • u + c₂ • v + c₃ • w) := by
          refine hR3_ext ?_ ?_ ?_ <;>
            simp only [b₁, b₂, c₀, u, v, w, PiLp.add_apply, PiLp.sub_apply,
              PiLp.smul_apply, smul_eq_mul] <;>
            dsimp <;> ring
        rw [hComb0, smul_zero, sub_eq_zero] at hDiff
        exact hDiff.symm
      have hb_eq : b₁ = b₂ := hInj hb₁_mem hb₂_mem hEvalEq
      have hc1_0 : c₁ = 0 := by
        have h := congrFun hb_eq 1
        change (1 / 4 : ℝ) = 1 / 4 + δ * c₁ at h
        exact (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hδ_pos)
      have hc2_0 : c₂ = 0 := by
        have h := congrFun hb_eq 2
        change (1 / 4 : ℝ) = 1 / 4 + δ * c₂ at h
        exact (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hδ_pos)
      have hc3_0 : c₃ = 0 := by
        have h := congrFun hb_eq 3
        change (1 / 4 : ℝ) = 1 / 4 + δ * c₃ at h
        exact (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hδ_pos)
      rw [hc1_0, hc2_0, hc3_0] at hNormPos
      norm_num at hNormPos

    
    let T_pos : Tet3 := if 0 < tetDet T then T else (T.1, T.2.1, T.2.2.2, T.2.2.1)
    have hDet_pos : 0 < tetDet T_pos := by
      dsimp [T_pos]
      split_ifs with hpos
      · exact hpos
      · have hneg : tetDet T < 0 := lt_of_le_of_ne (not_lt.mp hpos) hDet_ne
        change 0 < det3Vec (T.2.1 - T.1) (T.2.2.2 - T.1) (T.2.2.1 - T.1)
        rw [hDetSwap23]
        exact neg_pos.mpr hneg

    
    have hCell_iff : ∀ x : R3,
        x ∈ polyCellSet (tetCell T_pos) ↔
          (0 ≤ tetBary0 T_pos x ∧ 0 ≤ tetBary1 T_pos x ∧
           0 ≤ tetBary2 T_pos x ∧ 0 ≤ tetBary3 T_pos x) := by
      intro x
      simp only [polyCellSet, tetCell, Set.mem_ofPred_eq, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      have hD_pos : 0 < tetDet T_pos := hDet_pos
      have hD_ne : tetDet T_pos ≠ 0 := ne_of_gt hD_pos
      have hn1 : inner ℝ (-tetNormal1 T_pos) x ≤ inner ℝ (-tetNormal1 T_pos) T_pos.1 ↔
          0 ≤ tetBary1 T_pos x := by
        rw [inner_neg_left, inner_neg_left]
        have hsub : inner ℝ (tetNormal1 T_pos) (x - T_pos.1) =
            inner ℝ (tetNormal1 T_pos) x - inner ℝ (tetNormal1 T_pos) T_pos.1 :=
          inner_sub_right _ _ _
        unfold tetBary1
        constructor
        · intro h; exact div_nonneg (by linarith) (le_of_lt hD_pos)
        · intro h
          have hm : 0 ≤ inner ℝ (tetNormal1 T_pos) (x - T_pos.1) := by
            have := mul_nonneg h (le_of_lt hD_pos)
            rwa [div_mul_cancel₀ _ hD_ne] at this
          linarith
      have hn2 : inner ℝ (-tetNormal2 T_pos) x ≤ inner ℝ (-tetNormal2 T_pos) T_pos.1 ↔
          0 ≤ tetBary2 T_pos x := by
        rw [inner_neg_left, inner_neg_left]
        have hsub : inner ℝ (tetNormal2 T_pos) (x - T_pos.1) =
            inner ℝ (tetNormal2 T_pos) x - inner ℝ (tetNormal2 T_pos) T_pos.1 :=
          inner_sub_right _ _ _
        unfold tetBary2
        constructor
        · intro h; exact div_nonneg (by linarith) (le_of_lt hD_pos)
        · intro h
          have hm : 0 ≤ inner ℝ (tetNormal2 T_pos) (x - T_pos.1) := by
            have := mul_nonneg h (le_of_lt hD_pos)
            rwa [div_mul_cancel₀ _ hD_ne] at this
          linarith
      have hn3 : inner ℝ (-tetNormal3 T_pos) x ≤ inner ℝ (-tetNormal3 T_pos) T_pos.1 ↔
          0 ≤ tetBary3 T_pos x := by
        rw [inner_neg_left, inner_neg_left]
        have hsub : inner ℝ (tetNormal3 T_pos) (x - T_pos.1) =
            inner ℝ (tetNormal3 T_pos) x - inner ℝ (tetNormal3 T_pos) T_pos.1 :=
          inner_sub_right _ _ _
        unfold tetBary3
        constructor
        · intro h; exact div_nonneg (by linarith) (le_of_lt hD_pos)
        · intro h
          have hm : 0 ≤ inner ℝ (tetNormal3 T_pos) (x - T_pos.1) := by
            have := mul_nonneg h (le_of_lt hD_pos)
            rwa [div_mul_cancel₀ _ hD_ne] at this
          linarith
      have hn0 : inner ℝ (tetNormal0 T_pos) x ≤ inner ℝ (tetNormal0 T_pos) T_pos.1 + tetDet T_pos ↔
          0 ≤ tetBary0 T_pos x := by
        have hsum_in : inner ℝ (tetNormal0 T_pos) x - inner ℝ (tetNormal0 T_pos) T_pos.1 =
            inner ℝ (tetNormal1 T_pos) (x - T_pos.1) +
            inner ℝ (tetNormal2 T_pos) (x - T_pos.1) +
            inner ℝ (tetNormal3 T_pos) (x - T_pos.1) := by
          rw [← inner_sub_right]
          unfold tetNormal0
          rw [inner_add_left, inner_add_left]
        have hsum_bary : tetBary1 T_pos x + tetBary2 T_pos x + tetBary3 T_pos x =
            (inner ℝ (tetNormal1 T_pos) (x - T_pos.1) +
             inner ℝ (tetNormal2 T_pos) (x - T_pos.1) +
             inner ℝ (tetNormal3 T_pos) (x - T_pos.1)) / tetDet T_pos := by
          unfold tetBary1 tetBary2 tetBary3; ring
        unfold tetBary0
        constructor
        · intro h
          have hle_D : inner ℝ (tetNormal1 T_pos) (x - T_pos.1) +
              inner ℝ (tetNormal2 T_pos) (x - T_pos.1) +
              inner ℝ (tetNormal3 T_pos) (x - T_pos.1) ≤ tetDet T_pos := by linarith
          have hdiv_le1 : tetBary1 T_pos x + tetBary2 T_pos x + tetBary3 T_pos x ≤ 1 := by
            rw [hsum_bary, div_le_one hD_pos]
            exact hle_D
          linarith
        · intro h
          have hdiv_le1 : (inner ℝ (tetNormal1 T_pos) (x - T_pos.1) +
              inner ℝ (tetNormal2 T_pos) (x - T_pos.1) +
              inner ℝ (tetNormal3 T_pos) (x - T_pos.1)) / tetDet T_pos ≤ 1 := by
            linarith [hsum_bary]
          have hle_D := (div_le_one hD_pos).mp hdiv_le1
          linarith
      rw [hn1, hn2, hn3, hn0]
      tauto

    refine ⟨hDet_ne, hDet_pos, ?_, ?_⟩
    · 
      intro b hb_nn hb_sum
      rw [Fin.sum_univ_four] at hb_sum
      have hb0_val : b 0 = 1 - b 1 - b 2 - b 3 := by linarith
      let x := b 0 • T.1 + b 1 • T.2.1 + b 2 • T.2.2.1 + b 3 • T.2.2.2
      have hRewrite : ∃ w₀ w₁ w₂ w₃ : ℝ,
          0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧
          w₀ + w₁ + w₂ + w₃ = 1 ∧
          x - T_pos.1 = w₁ • (T_pos.2.1 - T_pos.1) +
                        w₂ • (T_pos.2.2.1 - T_pos.1) +
                        w₃ • (T_pos.2.2.2 - T_pos.1) := by
        dsimp [T_pos]
        split_ifs with hpos
        · refine ⟨b 0, b 1, b 2, b 3, hb_nn 0, hb_nn 1, hb_nn 2, hb_nn 3, hb_sum, ?_⟩
          refine hR3_ext ?_ ?_ ?_ <;>
            simp only [x, hb0_val, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
            ring
        · refine ⟨b 0, b 1, b 3, b 2, hb_nn 0, hb_nn 1, hb_nn 3, hb_nn 2, by linarith, ?_⟩
          refine hR3_ext ?_ ?_ ?_ <;>
            simp only [x, hb0_val, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
            ring
      obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hw_sum, hx_diff⟩ := hRewrite
      let uS := T_pos.2.1 - T_pos.1
      let vS := T_pos.2.2.1 - T_pos.1
      let wS := T_pos.2.2.2 - T_pos.1
      have hD_ne : tetDet T_pos ≠ 0 := ne_of_gt hDet_pos
      have hb1_eq : tetBary1 T_pos x = w₁ := by
        unfold tetBary1 tetNormal1
        rw [hx_diff, inner_add_right, inner_add_right,
            real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
            hCrossDet vS wS uS, hDetCyc1 uS vS wS, hCrossOrthL vS wS, hCrossOrthR vS wS]
        change (w₁ * tetDet T_pos + w₂ * 0 + w₃ * 0) / tetDet T_pos = w₁
        field_simp [hD_ne]; ring
      have hb2_eq : tetBary2 T_pos x = w₂ := by
        unfold tetBary2 tetNormal2
        rw [hx_diff, inner_add_right, inner_add_right,
            real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
            hCrossOrthR wS uS, hCrossDet wS uS vS, hDetCyc2 uS vS wS, hCrossOrthL wS uS]
        change (w₁ * 0 + w₂ * tetDet T_pos + w₃ * 0) / tetDet T_pos = w₂
        field_simp [hD_ne]; ring
      have hb3_eq : tetBary3 T_pos x = w₃ := by
        unfold tetBary3 tetNormal3
        rw [hx_diff, inner_add_right, inner_add_right,
            real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
            hCrossOrthL uS vS, hCrossOrthR uS vS, hCrossDet uS vS wS]
        change (w₁ * 0 + w₂ * 0 + w₃ * tetDet T_pos) / tetDet T_pos = w₃
        field_simp [hD_ne]; ring
      have hb0_eq : tetBary0 T_pos x = w₀ := by
        unfold tetBary0; rw [hb1_eq, hb2_eq, hb3_eq]; linarith
      rw [hCell_iff]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · 
      intro x hx
      obtain ⟨hb0, hb1, hb2, hb3⟩ := (hCell_iff x).mp hx
      have hSum1 : tetBary0 T_pos x + tetBary1 T_pos x + tetBary2 T_pos x + tetBary3 T_pos x = 1 := by
        unfold tetBary0; ring
      have hCr := hCramer (T_pos.2.1 - T_pos.1) (T_pos.2.2.1 - T_pos.1)
        (T_pos.2.2.2 - T_pos.1) (x - T_pos.1)
      have hD_ne : tetDet T_pos ≠ 0 := ne_of_gt hDet_pos
      have hDiff_rec :
          tetBary1 T_pos x • (T_pos.2.1 - T_pos.1) +
          tetBary2 T_pos x • (T_pos.2.2.1 - T_pos.1) +
          tetBary3 T_pos x • (T_pos.2.2.2 - T_pos.1) = x - T_pos.1 := by
        have hSmul := congrArg (fun z : R3 => (tetDet T_pos)⁻¹ • z) hCr
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul] at hSmul
        change ((tetDet T_pos)⁻¹ * inner ℝ (tetNormal1 T_pos) (x - T_pos.1)) • (T_pos.2.1 - T_pos.1) +
               ((tetDet T_pos)⁻¹ * inner ℝ (tetNormal2 T_pos) (x - T_pos.1)) • (T_pos.2.2.1 - T_pos.1) +
               ((tetDet T_pos)⁻¹ * inner ℝ (tetNormal3 T_pos) (x - T_pos.1)) • (T_pos.2.2.2 - T_pos.1) =
               ((tetDet T_pos)⁻¹ * tetDet T_pos) • (x - T_pos.1) at hSmul
        rw [inv_mul_cancel₀ hD_ne, one_smul] at hSmul
        unfold tetBary1 tetBary2 tetBary3
        simpa only [div_eq_inv_mul] using hSmul
      refine ⟨hb0, hb1, hb2, hb3, hSum1, ?_⟩
      have hx_add : x = T_pos.1 + (x - T_pos.1) := by abel
      conv_lhs => rw [hx_add, ← hDiff_rec]
      refine hR3_ext ?_ ?_ ?_ <;>
        simp only [tetBary0, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
        ring

  exact ⟨hPillar1.1, hPillar1.2.1, hPillar1.2.2.1, hPillar1.2.2.2.1,
    hPillar1.2.2.2.2.1, hPillar1.2.2.2.2.2.1, hPillar1.2.2.2.2.2.2.1,
    hPillar1.2.2.2.2.2.2.2, hPillar2.1, hPillar2.2, hPillar3⟩


theorem fc1sc_split_loop_disk_and_collar_push_top : ZHCombLoopDiskProp →
    (∀ (α₁ α₂ : ℝ), 3 / 8 < α₁ → α₁ < α₂ → α₂ < 1 / 2 → FC1SCPushShellGeomSpec α₁ α₂) →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (M_split : ZHCombMan3)
      (π_split : (Fin M_split.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (emb_neg emb_pos : Fin K₁.n → Fin M_split.n)
      (C_star : Finset (Fin K₁.n))
      (ε_star : ℤ)
      (γ₀ : ℝ → (Fin M_split.n → ℝ)),
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      FC1SDirectSplitSpec K₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos →
      IsZHOrientablePLMan3 M_split →
      C_star ∈ fc1SurfComps K₁ X₀₁ →
      (ε_star = -1 ∨ ε_star = 1) →
      ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
      γ₀ 0 = γ₀ 1 →
      Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1)
        (surf2Carrier M_split.n
          (((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star))).map
            (fun f => f.image (if ε_star = 1 then emb_pos else emb_neg)))) →
      IsZHNullhomotopicLoopIn M_split.carrier γ₀ →
      ¬ IsZHNullhomotopicLoopIn
        (surf2Carrier M_split.n
          (((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star))).map
            (fun f => f.image (if ε_star = 1 then emb_pos else emb_neg))))
        γ₀ →
      ∃ (α₁ α₂ η_col : ℝ)
        (E_Δ E_plus : R3 → (Fin M_split.n → ℝ))
        (E_safe : R3 → (Fin K₁.n → ℝ)),
        FC1SCPushedMapsTopSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos
          C_star ε_star α₁ α₂ η_col E_Δ E_plus E_safe :=
by
  intro hLoop hGeomSpec W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ M_split π_split emb_neg emb_pos
    C_star ε_star γ₀
    hMan_W11 ht0 hState₁ hSplit hMan_split
    hCstar hEps hγ0_cont hγ0_closed hγ0_maps hγ0_null hγ0_ess

  let S_all : Set (Fin K₁.n → ℝ) := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let tris_Cstar : List (Finset (Fin K₁.n)) :=
    (fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star))
  let S_Cstar : Set (Fin K₁.n → ℝ) := surf2Carrier K₁.n tris_Cstar
  let emb_side : Fin K₁.n → Fin M_split.n := if ε_star = 1 then emb_pos else emb_neg
  let emb_opp : Fin K₁.n → Fin M_split.n := if ε_star = 1 then emb_neg else emb_pos
  let tris_side : List (Finset (Fin M_split.n)) :=
    (fc1SurfTris K₁ X₀₁).map (fun f => f.image emb_side)
  let S_side_all : Set (Fin M_split.n → ℝ) := surf2Carrier M_split.n tris_side
  let tris_Cstar_side : List (Finset (Fin M_split.n)) :=
    tris_Cstar.map (fun f => f.image emb_side)
  let S_Cstar_side : Set (Fin M_split.n → ℝ) := surf2Carrier M_split.n tris_Cstar_side
  let X_neg : Finset (Fin M_split.n) := X₀₁.image emb_neg
  let X_pos : Finset (Fin M_split.n) := X₀₁.image emb_pos
  let tris_neg : List (Finset (Fin M_split.n)) :=
    (fc1SurfTris K₁ X₀₁).map (fun f => f.image emb_neg)
  let tris_pos : List (Finset (Fin M_split.n)) :=
    (fc1SurfTris K₁ X₀₁).map (fun f => f.image emb_pos)
  let S_neg_all : Set (Fin M_split.n → ℝ) := surf2Carrier M_split.n tris_neg
  let S_pos_all : Set (Fin M_split.n → ℝ) := surf2Carrier M_split.n tris_pos

  rcases hState₁ with ⟨hFC1_K1, _, hInj_ι1, hImg_K1, hBdry_K1, _, _, _, _,
    _, hSurfVerts, hNoSubTet, hSurfEdgesFull, hTouchIso, _⟩
  rcases hSplit with ⟨_, hInj_emb_neg, hInj_emb_pos, hDisj_Xneg_Xpos, hPi_emb,
    hMu_split, hPi_carr, hPi_bdry, hPi_Sneg, hPi_Spos,
    hInj_Sneg, hInj_Spos, hInj_int, hPi_int, _, hBdryFace_split, hCollarSign⟩

  
  
  
  have hSimpEq : ∀ (n : ℕ) (s : Finset (Fin n)), simplexCarrier n s = zhSimplexCarrier n s :=
    fun _ _ => rfl

  have hSimpMono : ∀ {n : ℕ} {s₁ s₂ : Finset (Fin n)},
      s₁ ⊆ s₂ → zhSimplexCarrier n s₁ ⊆ zhSimplexCarrier n s₂ := by
    intro n s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hs₁ => hi (hsub hs₁))⟩

  have hBdrySubCarr : ∀ (M : ZHCombMan3), M.bdryCarrier ⊆ M.carrier := by
    intro M w ⟨f, ⟨_, hlen⟩, hw_f⟩
    cases hfl : M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil =>
      rw [hfl] at hlen
      contradiction
    | cons t rest =>
      have ht_mem : t ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hfl]
        exact List.mem_cons_self
      obtain ⟨ht_tets, hf_sub_dec⟩ := List.mem_filter.mp ht_mem
      exact ⟨t, ht_tets, hSimpMono (of_decide_eq_true hf_sub_dec) hw_f⟩

  have hCompactSimp : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    let box : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1)
    have hCompBox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hCl : IsClosed (zhSimplexCarrier n s) := by
      have hEq : zhSimplexCarrier n s =
          (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
          {w : Fin n → ℝ | (∑ i : Fin n, w i) = 1} ∩
          (⋂ i : Fin n, ⋂ (_ : i ∉ s), {w : Fin n → ℝ | w i = 0}) := by
        ext w
        simp [zhSimplexCarrier, and_assoc]
      rw [hEq]
      exact ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter
        (isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const)
    refine IsCompact.of_isClosed_subset hCompBox hCl (fun w hw i _ => ⟨hw.1 i, ?_⟩)
    rw [← hw.2.1]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

  have hCompactMan : ∀ (M : ZHCombMan3), IsCompact M.carrier := by
    intro M
    have hEq : M.carrier = ⋃ t ∈ M.tets.toFinset, zhSimplexCarrier M.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq]
    exact M.tets.toFinset.isCompact_biUnion (fun t _ => hCompactSimp M.n (zhTetFinset t))

  have hCompactSurf : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsCompact (surf2Carrier N tris) := by
    intro N tris
    have hEq : surf2Carrier N tris = ⋃ f ∈ tris.toFinset, zhSimplexCarrier N f := by
      ext w
      simp [surf2Carrier, hSimpEq]
    rw [hEq]
    exact tris.toFinset.isCompact_biUnion (fun f _ => hCompactSimp N f)

  have hCompactBijInv : ∀ {E₁ E₂ : Type} [TopologicalSpace E₁] [TopologicalSpace E₂]
      [T2Space E₂] [Zero E₁] (X : Set E₁) (Y : Set E₂) (f : E₁ → E₂),
      IsCompact X → Continuous f → Set.InjOn f X → f '' X = Y →
      ∃ g : E₂ → E₁, ContinuousOn g Y ∧ Set.MapsTo g Y X ∧
        (∀ x ∈ X, g (f x) = x) ∧ (∀ y ∈ Y, f (g y) = y) := by
    intro E₁ E₂ _ _ _ _ X Y f hCompX hContF hInjF hImg
    letI := Classical.propDecidable
    haveI : CompactSpace ↥X := isCompact_iff_compactSpace.mp hCompX
    let e : ↥X ≃ ↥Y := Equiv.ofBijective
      (fun x => ⟨f x.1, by rw [← hImg]; exact ⟨x.1, x.2, rfl⟩⟩)
      ⟨fun x₁ x₂ h => Subtype.ext (hInjF x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨y, hy⟩ => by
         have hy' : y ∈ f '' X := by rwa [hImg]
         rcases hy' with ⟨x, hx, hfx⟩
         exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩
    have hCont_e : Continuous ⇑e := (hContF.comp continuous_subtype_val).subtype_mk _
    have hCont_symm : Continuous ⇑e.symm := hCont_e.continuous_symm_of_equiv_compact_to_t2
    let g : E₂ → E₁ := fun y => if hy : y ∈ Y then (e.symm ⟨y, hy⟩).1 else 0
    have hContOn_g : ContinuousOn g Y := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : Y.domRestrict g = fun y : ↥Y => (e.symm y).1 := by
        funext ⟨y, hy⟩
        change (if hy' : y ∈ Y then (e.symm ⟨y, hy'⟩).1 else 0) = (e.symm ⟨y, hy⟩).1
        exact dif_pos hy
      rw [hEq]
      exact continuous_subtype_val.comp hCont_symm
    refine ⟨g, hContOn_g, fun y hy => ?_, fun x hx => ?_, fun y hy => ?_⟩
    · dsimp only [g]; rw [dif_pos hy]; exact (e.symm ⟨y, hy⟩).2
    · have hy : f x ∈ Y := by rw [← hImg]; exact ⟨x, hx, rfl⟩
      dsimp only [g]; rw [dif_pos hy]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
    · dsimp only [g]; rw [dif_pos hy]
      exact Subtype.ext_iff.mp (e.apply_symm_apply ⟨y, hy⟩)

  have hCont_coord3 : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCompactCube1 : IsCompact (closedCube3 1) := by
    have hCl : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord3 i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hCl ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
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

  have hCont_π : Continuous π_split := π_split.continuous_of_finiteDimensional
  have hCont_ι1 : Continuous ι₁ := ι₁.continuous_of_finiteDimensional
  have hCont_readout : Continuous (fc1scTetReadout t₀) :=
    (fc1scTetReadout t₀).continuous_of_finiteDimensional
  have hCont_mu : Continuous (fc1sMu K₁ X₀₁) :=
    continuous_finsetSum X₀₁ (fun x _ => continuous_apply x)

  
  
  
  have hInj_emb_side : Set.InjOn emb_side (X₀₁ : Set (Fin K₁.n)) := by
    rcases hEps with rfl | rfl <;> dsimp [emb_side]
    · exact hInj_emb_neg
    · exact hInj_emb_pos

  have hPi_emb_side : ∀ x ∈ X₀₁, π_split (Pi.single (emb_side x) 1) = Pi.single x 1 := by
    intro x hx
    rcases hEps with rfl | rfl <;> dsimp [emb_side]
    · exact (hPi_emb x hx).1
    · exact (hPi_emb x hx).2

  have hTris_side_bdry : ∀ f ∈ fc1SurfTris K₁ X₀₁, M_split.isBdryFace (f.image emb_side) := by
    intro f hf
    apply (hBdryFace_split (f.image emb_side)).mpr
    rcases hEps with rfl | rfl <;> dsimp [emb_side]
    · exact Or.inl (List.mem_map_of_mem hf)
    · exact Or.inr (Or.inl (List.mem_map_of_mem hf))

  have hInj_Sside : Set.InjOn π_split S_side_all := by
    rcases hEps with rfl | rfl
    · change Set.InjOn π_split S_neg_all; exact hInj_Sneg
    · change Set.InjOn π_split S_pos_all; exact hInj_Spos

  have hDisj_side_opp : Disjoint (X₀₁.image emb_side) (X₀₁.image emb_opp) := by
    rcases hEps with rfl | rfl
    · change Disjoint X_neg X_pos; exact hDisj_Xneg_Xpos
    · change Disjoint X_pos X_neg; exact hDisj_Xneg_Xpos.symm

  have hSide_sub_union : X₀₁.image emb_side ⊆ X_neg ∪ X_pos := by
    intro v hv
    rcases hEps with rfl | rfl
    · exact Finset.mem_union_left _ hv
    · exact Finset.mem_union_right _ hv

  have hBdryFace_side_trich : ∀ f' : Finset (Fin M_split.n), M_split.isBdryFace f' →
      (∃ f ∈ fc1SurfTris K₁ X₀₁, f' = f.image emb_side) ∨
      (∃ f ∈ fc1SurfTris K₁ X₀₁, f' = f.image emb_opp) ∨
      Disjoint f' (X_neg ∪ X_pos) := by
    intro f' hf'
    rcases (hBdryFace_split f').mp hf' with hneg | hpos | ⟨hdisj, _⟩
    · rcases List.mem_map.mp hneg with ⟨f, hf, hEq⟩
      rcases hEps with rfl | rfl
      · exact Or.inl ⟨f, hf, hEq.symm⟩
      · exact Or.inr (Or.inl ⟨f, hf, hEq.symm⟩)
    · rcases List.mem_map.mp hpos with ⟨f, hf, hEq⟩
      rcases hEps with rfl | rfl
      · exact Or.inr (Or.inl ⟨f, hf, hEq.symm⟩)
      · exact Or.inl ⟨f, hf, hEq.symm⟩
    · exact Or.inr (Or.inr hdisj)

  have hMu_opp_side : ∀ z : Fin M_split.n → ℝ,
      fc1sMu K₁ X₀₁ (π_split z) = (∑ x ∈ X₀₁, z (emb_opp x)) + (∑ x ∈ X₀₁, z (emb_side x)) := by
    intro z
    rw [hMu_split z]
    rcases hEps with rfl | rfl <;> dsimp [emb_opp, emb_side] <;> ring

  have hSign_side : ∀ z ∈ M_split.carrier, π_split z ∉ S_all → ∀ x ∈ X₀₁,
      0 < z (emb_side x) → ∀ t ∈ K₁.tets,
      π_split z ∈ zhSimplexCarrier K₁.n (zhTetFinset t) →
      ∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = ε_star := by
    intro z hz hnS x hx hpos_z t ht hw_t v hv
    rcases hEps with rfl | rfl <;> dsimp [emb_side] at hpos_z
    · exact (hCollarSign z hz hnS x hx).1 hpos_z t ht hw_t v hv
    · exact (hCollarSign z hz hnS x hx).2 hpos_z t ht hw_t v hv

  have hSurfTriSub : ∀ f ∈ fc1SurfTris K₁ X₀₁, f ⊆ X₀₁ ∧ f.card = 3 := by
    intro f hf
    unfold fc1SurfTris at hf
    rcases List.mem_filter.mp hf with ⟨hmem, _⟩
    exact Finset.mem_powersetCard.mp (Finset.mem_toList.mp hmem)

  have hCstar_props : C_star ⊆ X₀₁ ∧
      ∀ f ∈ fc1SurfTris K₁ X₀₁, ∀ u₀ ∈ f, u₀ ∈ C_star → f ⊆ C_star := by
    unfold fc1SurfComps at hCstar
    rcases Finset.mem_image.mp hCstar with ⟨w_star, _, hCstar_eq⟩
    have hMemC : ∀ u : Fin K₁.n, u ∈ C_star ↔
        u ∈ X₀₁ ∧ Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K₁ X₀₁)) w_star u := by
      intro u
      rw [← hCstar_eq]
      exact @Finset.mem_filter _ _ (Classical.decPred _) X₀₁ u
    refine ⟨fun u hu => ((hMemC u).mp hu).1, fun f hf u₀ hu₀_f hu₀_C u hu_f => ?_⟩
    exact (hMemC u).mpr
      ⟨(hSurfTriSub f hf).1 hu_f,
       Relation.ReflTransGen.tail ((hMemC u₀).mp hu₀_C).2 ⟨f, hf, hu₀_f, hu_f⟩⟩
  obtain ⟨hCstar_sub, hCstar_closed⟩ := hCstar_props

  have hSall_iff : ∀ w ∈ K₁.carrier, w ∈ S_all ↔ fc1sMu K₁ X₀₁ w = 1 := by
    intro w hw_carr
    constructor
    · rintro ⟨f, hf, hw_f⟩
      unfold fc1sMu
      have hf_sub : f ⊆ X₀₁ := (hSurfTriSub f hf).1
      rw [Finset.sum_subset (Finset.subset_univ X₀₁)
        (fun i _ hi => hw_f.2.2 i (fun hif => hi (hf_sub hif)))]
      exact hw_f.2.1
    · intro hmu
      rcases hw_carr with ⟨t, ht, hw_t⟩
      have hDiffSum : (∑ i ∈ Finset.univ \ X₀₁, w i) + (∑ i ∈ X₀₁, w i) = ∑ i : Fin K₁.n, w i :=
        Finset.sum_sdiff (Finset.subset_univ X₀₁)
      have hZeroOutSum : ∑ i ∈ Finset.univ \ X₀₁, w i = 0 := by
        change ∑ i ∈ X₀₁, w i = 1 at hmu
        linarith [hw_t.2.1]
      have hZeroOut : ∀ i : Fin K₁.n, i ∉ X₀₁ → w i = 0 := by
        intro i hi
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw_t.1 j)).mp hZeroOutSum i
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
      let J : Finset (Fin K₁.n) := zhTetFinset t ∩ X₀₁
      have hw_J : w ∈ zhSimplexCarrier K₁.n J := by
        refine ⟨hw_t.1, hw_t.2.1, fun i hi => ?_⟩
        by_cases hit : i ∈ zhTetFinset t
        · exact hZeroOut i (fun hix => hi (Finset.mem_inter.mpr ⟨hit, hix⟩))
        · exact hw_t.2.2 i hit
      have hSumJ : ∑ i ∈ J, w i = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ J) (fun i _ hi => hw_J.2.2 i hi)]
        exact hw_t.2.1
      have hJ_ne : J.Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        rw [hEmp, Finset.sum_empty] at hSumJ
        norm_num at hSumJ
      have hJ_ge1 : 1 ≤ J.card := Finset.one_le_card.mpr hJ_ne
      have ht_card4 : (zhTetFinset t).card = 4 := hFC1_K1.2.2.1 t ht
      have hJ_le4 : J.card ≤ 4 :=
        ht_card4 ▸ Finset.card_le_card Finset.inter_subset_left
      have hJ_ne4 : J.card ≠ 4 := by
        intro h4
        have hEq : J = zhTetFinset t :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        exact hNoSubTet t ht (hEq ▸ Finset.inter_subset_right)
      have hJ_cases : J.card = 1 ∨ J.card = 2 ∨ J.card = 3 := by omega
      rcases hJ_cases with h1 | h2 | h3
      · obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp h1
        have hx₀_X : x₀ ∈ X₀₁ :=
          Finset.inter_subset_right (hx₀_eq ▸ Finset.mem_singleton_self x₀)
        rw [← hSurfVerts] at hx₀_X
        rcases Finset.mem_filter.mp hx₀_X with ⟨_, f, hf, hx₀_f⟩
        have hJ_sub : J ⊆ f := by rw [hx₀_eq]; exact Finset.singleton_subset_iff.mpr hx₀_f
        exact ⟨f, hf, hSimpMono hJ_sub hw_J⟩
      · have hJ_edge : J ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁) :=
          hSurfEdgesFull J h2 Finset.inter_subset_right ⟨t, ht, Finset.inter_subset_left⟩
        rcases Finset.mem_filter.mp hJ_edge with ⟨_, _, f, hf, hJf⟩
        exact ⟨f, hf, hSimpMono hJf hw_J⟩
      · have hJ_tri : J ∈ fc1SurfTris K₁ X₀₁ := by
          unfold fc1SurfTris
          exact List.mem_filter.mpr
            ⟨Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, h3⟩),
             decide_eq_true ⟨t, ht, Finset.inter_subset_left⟩⟩
        exact ⟨J, hJ_tri, hw_J⟩

  have hSall_disj_bdry : ∀ w ∈ K₁.carrier, w ∈ S_all → w ∉ K₁.bdryCarrier := by
    intro w hw_carr hw_S ⟨f_b, hf_b, hw_fb⟩
    have hmu1 : ∑ x ∈ X₀₁, w x = 1 := (hSall_iff w hw_carr).mp hw_S
    have hex_pos : ∃ x₀ ∈ X₀₁, w x₀ ≠ 0 := by
      by_contra hAll0
      push_neg at hAll0
      have h0 : ∑ x ∈ X₀₁, w x = 0 := Finset.sum_eq_zero hAll0
      linarith
    obtain ⟨x₀, hx₀_X, hx₀_ne⟩ := hex_pos
    have hx₀_fb : x₀ ∈ f_b := by
      by_contra hnf
      exact hx₀_ne (hw_fb.2.2 x₀ hnf)
    rcases hf_b with ⟨hf_card, hlen1⟩
    cases hfl : K₁.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t)) with
    | nil =>
      rw [hfl] at hlen1
      contradiction
    | cons t rest =>
      have ht_mem : t ∈ K₁.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t)) := by
        rw [hfl]; exact List.mem_cons_self
      obtain ⟨ht_tets, hfb_sub_dec⟩ := List.mem_filter.mp ht_mem
      have hfb_sub : f_b ⊆ zhTetFinset t := of_decide_eq_true hfb_sub_dec
      have hx₀_t : x₀ ∈ zhTetFinset t := hfb_sub hx₀_fb
      exact (hTouchIso t ht_tets ⟨x₀, Finset.mem_inter.mpr ⟨hx₀_t, hx₀_X⟩⟩).2
        x₀ hx₀_t f_b ⟨hf_card, hlen1⟩ hx₀_fb

  let V_side : Finset (Fin M_split.n) := C_star.image emb_side
  let O_B : Set (Fin M_split.n → ℝ) := {z | (1 / 2 : ℝ) < ∑ v ∈ V_side, z v}
  have hOpen_OB : IsOpen O_B :=
    isOpen_lt continuous_const (continuous_finsetSum V_side fun v _ => continuous_apply v)

  have hOB_inter : O_B ∩ M_split.bdryCarrier = S_Cstar_side := by
    apply Set.Subset.antisymm
    · rintro z ⟨hz_OB, f', hf'_bdry, hz_f'⟩
      change (1 / 2 : ℝ) < ∑ v ∈ V_side, z v at hz_OB
      have hex_v : ∃ v₀ ∈ V_side, z v₀ ≠ 0 := by
        by_contra hAll0
        push_neg at hAll0
        have h0 : ∑ v ∈ V_side, z v = 0 := Finset.sum_eq_zero hAll0
        linarith
      obtain ⟨v₀, hv₀_V, hv₀_ne⟩ := hex_v
      have hv₀_f' : v₀ ∈ f' := by
        by_contra hnf
        exact hv₀_ne (hz_f'.2.2 v₀ hnf)
      rcases Finset.mem_image.mp hv₀_V with ⟨u₀, hu₀_C, rfl⟩
      have hu₀_X : u₀ ∈ X₀₁ := hCstar_sub hu₀_C
      have hv₀_Xside : emb_side u₀ ∈ X₀₁.image emb_side := Finset.mem_image_of_mem _ hu₀_X
      rcases hBdryFace_side_trich f' hf'_bdry with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩ | hDisj_f'
      · rcases Finset.mem_image.mp hv₀_f' with ⟨u₁, hu₁_f, heq_emb⟩
        have hu₁_X : u₁ ∈ X₀₁ := (hSurfTriSub f hf).1 hu₁_f
        have hu₁_eq : u₁ = u₀ := hInj_emb_side hu₁_X hu₀_X heq_emb
        have hf_sub_C : f ⊆ C_star := hCstar_closed f hf u₀ (hu₁_eq ▸ hu₁_f) hu₀_C
        have hf_Cstar : f ∈ tris_Cstar :=
          List.mem_filter.mpr ⟨hf, decide_eq_true hf_sub_C⟩
        exact ⟨f.image emb_side, List.mem_map_of_mem hf_Cstar, hz_f'⟩
      · exfalso
        have hv₀_Xopp : emb_side u₀ ∈ X₀₁.image emb_opp :=
          Finset.image_subset_image (hSurfTriSub f hf).1 hv₀_f'
        exact Finset.disjoint_left.mp hDisj_side_opp hv₀_Xside hv₀_Xopp
      · exfalso
        exact Finset.disjoint_left.mp hDisj_f' hv₀_f' (hSide_sub_union hv₀_Xside)
    · rintro z ⟨f', hf'_mem, hz_f'⟩
      rcases List.mem_map.mp hf'_mem with ⟨f, hf_Cstar, rfl⟩
      obtain ⟨hf_tris, hf_dec⟩ := List.mem_filter.mp hf_Cstar
      have hf_sub_C : f ⊆ C_star := of_decide_eq_true hf_dec
      have hf'_sub_V : f.image emb_side ⊆ V_side := Finset.image_subset_image hf_sub_C
      refine ⟨?_, f.image emb_side, hTris_side_bdry f hf_tris, hz_f'⟩
      change (1 / 2 : ℝ) < ∑ v ∈ V_side, z v
      have hSum1 : ∑ v ∈ V_side, z v = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ V_side)
          (fun v _ hv => hz_f'.2.2 v (fun hvf => hv (hf'_sub_V hvf)))]
        exact hz_f'.2.1
      linarith

  have hγ0_maps_OB : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (O_B ∩ M_split.bdryCarrier) := by
    rw [hOB_inter]
    exact hγ0_maps
  have hγ0_ess_OB : ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_split.bdryCarrier) γ₀ := by
    rw [hOB_inter]
    exact hγ0_ess

  obtain ⟨E_Δ, hPA_EΔ, hInj_EΔ, hSub_EΔ, hBdry_EΔ, hRim_EΔ_OB, hEss_EΔ_OB⟩ :=
    hLoop M_split O_B γ₀ hMan_split hOpen_OB hγ0_cont hγ0_closed hγ0_maps_OB hγ0_null hγ0_ess_OB
  have hRim_EΔ : ∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 1 → E_Δ q ∈ S_Cstar_side := by
    intro q hq hmax
    rw [← hOB_inter]
    exact hRim_EΔ_OB q hq hmax
  have hEss_EΔ : ¬ IsZHNullhomotopicLoopIn S_Cstar_side (fun s => E_Δ (zhSqRim s)) := by
    rw [← hOB_inter]
    exact hEss_EΔ_OB

  have hSCstar_side_sub : S_Cstar_side ⊆ S_side_all := by
    rintro z ⟨f', hf', hz⟩
    rcases List.mem_map.mp hf' with ⟨f, hf_C, rfl⟩
    exact ⟨f.image emb_side, List.mem_map_of_mem (List.mem_of_mem_filter hf_C), hz⟩

  have hSCstar_sub : S_Cstar ⊆ S_all := by
    rintro w ⟨f, hf_C, hw⟩
    exact ⟨f, List.mem_of_mem_filter hf_C, hw⟩

  have hPi_face : ∀ f : Finset (Fin K₁.n), f ⊆ X₀₁ →
      π_split '' simplexCarrier M_split.n (f.image emb_side) = simplexCarrier K₁.n f := by
    intro f hf_sub
    have hInj_f : Set.InjOn emb_side (f : Set (Fin K₁.n)) := hInj_emb_side.mono hf_sub
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      have hz_decomp : z = ∑ x ∈ f, z (emb_side x) • Pi.single (emb_side x) (1 : ℝ) := by
        ext j
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_image (f := fun y => if j = y then z y else 0) hInj_f]
        by_cases hj : j ∈ f.image emb_side
        · simp [hj]
        · simp [hj, hz.2.2 j hj]
      have hπz : π_split z = ∑ x ∈ f, z (emb_side x) • Pi.single x (1 : ℝ) := by
        conv_lhs => rw [hz_decomp]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [map_smul, hPi_emb_side x (hf_sub hx)]
      have hπz_apply : ∀ i : Fin K₁.n,
          (π_split z) i = if i ∈ f then z (emb_side i) else 0 := by
        intro i
        rw [hπz, Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq]
      refine ⟨fun i => ?_, ?_, fun i hi => by rw [hπz_apply i, if_neg hi]⟩
      · rw [hπz_apply i]
        split_ifs
        · exact hz.1 _
        · exact le_rfl
      · simp_rw [hπz_apply]
        rw [← Finset.sum_subset (Finset.subset_univ f) (fun i _ hi => if_neg hi)]
        rw [Finset.sum_congr rfl (fun x hx => if_pos hx)]
        rw [← Finset.sum_image hInj_f]
        rw [Finset.sum_subset (Finset.subset_univ (f.image emb_side))
          (fun j _ hj => hz.2.2 j hj)]
        exact hz.2.1
    · intro w hw
      let z : Fin M_split.n → ℝ := ∑ x ∈ f, w x • Pi.single (emb_side x) (1 : ℝ)
      refine ⟨z, ⟨fun j => ?_, ?_, fun j hj => ?_⟩, ?_⟩
      · dsimp only [z]
        rw [Finset.sum_apply]
        refine Finset.sum_nonneg (fun x _ => ?_)
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> linarith [hw.1 x]
      · have hSumEach : ∀ x : Fin K₁.n,
            (∑ j : Fin M_split.n, (w x • Pi.single (emb_side x) (1 : ℝ) : Fin M_split.n → ℝ) j) =
              w x := by
          intro x
          simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        calc (∑ j : Fin M_split.n, z j)
            = ∑ j : Fin M_split.n, ∑ x ∈ f,
                (w x • Pi.single (emb_side x) (1 : ℝ) : Fin M_split.n → ℝ) j := by
                refine Finset.sum_congr rfl (fun j _ => Finset.sum_apply j f _)
          _ = ∑ x ∈ f, ∑ j : Fin M_split.n,
                (w x • Pi.single (emb_side x) (1 : ℝ) : Fin M_split.n → ℝ) j := Finset.sum_comm
          _ = ∑ x ∈ f, w x := Finset.sum_congr rfl (fun x _ => hSumEach x)
          _ = ∑ i : Fin K₁.n, w i :=
                Finset.sum_subset (Finset.subset_univ f) (fun i _ hi => hw.2.2 i hi)
          _ = 1 := hw.2.1
      · dsimp only [z]
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero (fun x hx => ?_)
        have hne : j ≠ emb_side x := fun heq => hj (heq ▸ Finset.mem_image_of_mem _ hx)
        simp [Pi.smul_apply, Pi.single_apply, hne]
      · dsimp only [z]
        rw [map_sum]
        have hEqSum : (∑ x ∈ f, π_split (w x • Pi.single (emb_side x) (1 : ℝ))) =
            ∑ x ∈ f, w x • Pi.single x (1 : ℝ) := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          rw [map_smul, hPi_emb_side x (hf_sub hx)]
        rw [hEqSum]
        ext i
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq]
        by_cases hi : i ∈ f
        · exact if_pos hi
        · rw [if_neg hi, hw.2.2 i hi]

  have hPi_SCstar : π_split '' S_Cstar_side = S_Cstar := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, ⟨f', hf', hz⟩, rfl⟩
      rcases List.mem_map.mp hf' with ⟨f, hf_C, rfl⟩
      have hf_sub : f ⊆ X₀₁ := (hSurfTriSub f (List.mem_of_mem_filter hf_C)).1
      refine ⟨f, hf_C, ?_⟩
      rw [← hPi_face f hf_sub]
      exact ⟨z, hz, rfl⟩
    · rintro w ⟨f, hf_C, hw⟩
      have hf_sub : f ⊆ X₀₁ := (hSurfTriSub f (List.mem_of_mem_filter hf_C)).1
      have hw_img : w ∈ π_split '' simplexCarrier M_split.n (f.image emb_side) := by
        rwa [hPi_face f hf_sub]
      rcases hw_img with ⟨z, hz, rfl⟩
      exact ⟨z, ⟨f.image emb_side, List.mem_map_of_mem hf_C, hz⟩, rfl⟩

  obtain ⟨π_Cstar_inv, hCont_πCinv, hMaps_πCinv, hLeft_πCinv, _⟩ :=
    hCompactBijInv S_Cstar_side S_Cstar π_split (hCompactSurf _ _) hCont_π
      (hInj_Sside.mono hSCstar_side_sub) hPi_SCstar

  have hSneg_pos_sub_bdry : S_neg_all ∪ S_pos_all ⊆ M_split.bdryCarrier := by
    rintro z (⟨f', hf', hz⟩ | ⟨f', hf', hz⟩)
    · exact ⟨f', (hBdryFace_split f').mpr (Or.inl hf'), hz⟩
    · exact ⟨f', (hBdryFace_split f').mpr (Or.inr (Or.inl hf')), hz⟩

  have hPi_int_no_bdry : ∀ z₀ ∈ M_split.carrier, z₀ ∉ M_split.bdryCarrier →
      π_split z₀ ∈ K₁.carrier \ K₁.bdryCarrier ∧ π_split z₀ ∉ S_all := by
    intro z₀ hz₀ hnb₀
    have hz₀_int : z₀ ∈ M_split.carrier \ (S_neg_all ∪ S_pos_all) :=
      ⟨hz₀, fun h => hnb₀ (hSneg_pos_sub_bdry h)⟩
    have hπ_mem : π_split z₀ ∈ K₁.carrier \ S_all := by
      rw [← hPi_int]; exact Set.mem_image_of_mem π_split hz₀_int
    refine ⟨⟨hπ_mem.1, ?_⟩, hπ_mem.2⟩
    intro hK_bdry
    have hIn_union : π_split z₀ ∈ π_split '' M_split.bdryCarrier := by
      rw [hPi_bdry]; exact Or.inl hK_bdry
    rcases hIn_union with ⟨z_b, hz_b, hEq_π⟩
    have hzb_carr : z_b ∈ M_split.carrier := hBdrySubCarr M_split hz_b
    have hzb_not_sheets : z_b ∉ S_neg_all ∪ S_pos_all := by
      rintro (hneg | hpos)
      · apply hπ_mem.2
        change π_split z₀ ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
        rw [← hEq_π, ← hPi_Sneg]
        exact Set.mem_image_of_mem π_split hneg
      · apply hπ_mem.2
        change π_split z₀ ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
        rw [← hEq_π, ← hPi_Spos]
        exact Set.mem_image_of_mem π_split hpos
    have hEq_z : z_b = z₀ := hInj_int ⟨hzb_carr, hzb_not_sheets⟩ hz₀_int hEq_π
    exact hnb₀ (hEq_z ▸ hz_b)

  have hCubeMaxLe1 : ∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) ≤ 1 :=
    fun q hq => max_le (hq 0) (hq 1)

  have hEΔ_proj_props : ∀ q ∈ closedCube3 1,
      π_split (E_Δ q) ∈ K₁.carrier \ K₁.bdryCarrier ∧
      (max (|q 0|) (|q 1|) < 1 → π_split (E_Δ q) ∉ S_all) ∧
      (max (|q 0|) (|q 1|) = 1 → E_Δ q ∈ S_Cstar_side ∧ π_split (E_Δ q) ∈ S_Cstar) := by
    intro q hq
    have hz_carr : E_Δ q ∈ M_split.carrier := hSub_EΔ ⟨q, hq, rfl⟩
    have hRimCase : max (|q 0|) (|q 1|) = 1 →
        E_Δ q ∈ S_Cstar_side ∧ π_split (E_Δ q) ∈ S_Cstar := by
      intro hmax
      have hz_rim : E_Δ q ∈ S_Cstar_side := hRim_EΔ q hq hmax
      refine ⟨hz_rim, ?_⟩
      rw [← hPi_SCstar]
      exact Set.mem_image_of_mem π_split hz_rim
    have hIntCase : max (|q 0|) (|q 1|) < 1 →
        π_split (E_Δ q) ∈ K₁.carrier \ K₁.bdryCarrier ∧ π_split (E_Δ q) ∉ S_all := by
      intro hlt
      have hnb : E_Δ q ∉ M_split.bdryCarrier :=
        fun hb => (ne_of_lt hlt) ((hBdry_EΔ q hq).mp hb)
      exact hPi_int_no_bdry (E_Δ q) hz_carr hnb
    refine ⟨?_, fun hlt => (hIntCase hlt).2, hRimCase⟩
    rcases lt_or_eq_of_le (hCubeMaxLe1 q hq) with hlt | heq
    · exact (hIntCase hlt).1
    · have hw_C : π_split (E_Δ q) ∈ S_Cstar := (hRimCase heq).2
      have hw_carr : π_split (E_Δ q) ∈ K₁.carrier := by
        rw [← hPi_carr]; exact Set.mem_image_of_mem π_split hz_carr
      exact ⟨hw_carr, hSall_disj_bdry _ hw_carr (hSCstar_sub hw_C)⟩

  have hSqRim_props : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      zhSqRim s ∈ closedCube3 1 ∧ max (|(zhSqRim s) 0|) (|(zhSqRim s) 1|) = 1 := by
    rintro s ⟨hs0, hs1⟩
    unfold zhSqRim
    by_cases h1 : s ≤ 1 / 4
    · simp only [h1, ↓reduceIte]
      have habs : |-1 + 8 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> simp [BraidClosure.mkR3, habs]
      · simp [BraidClosure.mkR3, max_eq_left habs]
    · by_cases h2 : s ≤ 1 / 2
      · simp only [h1, h2, ↓reduceIte]
        have habs : |3 - 8 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        refine ⟨fun i => ?_, ?_⟩
        · fin_cases i <;> simp [BraidClosure.mkR3, habs]
        · simp [BraidClosure.mkR3, max_eq_right habs]
      · by_cases h3 : s ≤ 3 / 4
        · simp only [h1, h2, h3, ↓reduceIte]
          have habs : |5 - 8 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          refine ⟨fun i => ?_, ?_⟩
          · fin_cases i <;> simp [BraidClosure.mkR3, habs]
          · simp [BraidClosure.mkR3, max_eq_left habs]
        · simp only [h1, h2, h3, ↓reduceIte]
          have habs : |-7 + 8 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          refine ⟨fun i => ?_, ?_⟩
          · fin_cases i <;> simp [BraidClosure.mkR3, habs]
          · simp [BraidClosure.mkR3, max_eq_right habs]

  
  
  
  have hGeom0 := hGeomSpec (13 / 32) (7 / 16) (by norm_num) (by norm_num) (by norm_num)
  have ht0_card4 : (zhTetFinset t₀).card = 4 := hMan_W11.2.2.1 t₀ ht0
  have hCardTripleLe3 : ∀ (a b c : Fin W₁₁.n), ({a, b, c} : Finset (Fin W₁₁.n)).card ≤ 3 := by
    intro a b c
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))

  have ht0_ne01 : t₀.1 ≠ t₀.2.1 := by
    intro h
    have hEq : zhTetFinset t₀ = {t₀.2.1, t₀.2.2.1, t₀.2.2.2} := by
      unfold zhTetFinset; rw [h]; ext x; simp
    have hle := hCardTripleLe3 t₀.2.1 t₀.2.2.1 t₀.2.2.2
    rw [← hEq, ht0_card4] at hle; omega
  have ht0_ne02 : t₀.1 ≠ t₀.2.2.1 := by
    intro h
    have hEq : zhTetFinset t₀ = {t₀.2.1, t₀.2.2.1, t₀.2.2.2} := by
      unfold zhTetFinset; rw [h]; ext x; simp
    have hle := hCardTripleLe3 t₀.2.1 t₀.2.2.1 t₀.2.2.2
    rw [← hEq, ht0_card4] at hle; omega
  have ht0_ne03 : t₀.1 ≠ t₀.2.2.2 := by
    intro h
    have hEq : zhTetFinset t₀ = {t₀.2.1, t₀.2.2.1, t₀.2.2.2} := by
      unfold zhTetFinset; rw [h]; ext x; simp
    have hle := hCardTripleLe3 t₀.2.1 t₀.2.2.1 t₀.2.2.2
    rw [← hEq, ht0_card4] at hle; omega
  have ht0_ne12 : t₀.2.1 ≠ t₀.2.2.1 := by
    intro h
    have hEq : zhTetFinset t₀ = {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
      unfold zhTetFinset; rw [h]; ext x; simp
    have hle := hCardTripleLe3 t₀.1 t₀.2.2.1 t₀.2.2.2
    rw [← hEq, ht0_card4] at hle; omega
  have ht0_ne13 : t₀.2.1 ≠ t₀.2.2.2 := by
    intro h
    have hEq : zhTetFinset t₀ = {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
      unfold zhTetFinset; rw [h]; ext x; simp
    have hle := hCardTripleLe3 t₀.1 t₀.2.2.1 t₀.2.2.2
    rw [← hEq, ht0_card4] at hle; omega
  have ht0_ne23 : t₀.2.2.1 ≠ t₀.2.2.2 := by
    intro h
    have hEq : zhTetFinset t₀ = {t₀.1, t₀.2.1, t₀.2.2.2} := by
      unfold zhTetFinset; rw [h]; ext x; simp
    have hle := hCardTripleLe3 t₀.1 t₀.2.1 t₀.2.2.2
    rw [← hEq, ht0_card4] at hle; omega

  have hStdEmbed_def : ∀ u : R3,
      zhStdTetEmbed W₁₁.n t₀ u =
        (1 - u 0 - u 1 - u 2) • Pi.single t₀.1 (1 : ℝ) +
        u 0 • Pi.single t₀.2.1 (1 : ℝ) +
        u 1 • Pi.single t₀.2.2.1 (1 : ℝ) +
        u 2 • Pi.single t₀.2.2.2 (1 : ℝ) := fun _ => rfl

  have hCont_stdEmbed : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
    rw [show zhStdTetEmbed W₁₁.n t₀ = fun u : R3 =>
      (1 - u 0 - u 1 - u 2) • Pi.single t₀.1 (1 : ℝ) +
      u 0 • Pi.single t₀.2.1 (1 : ℝ) +
      u 1 • Pi.single t₀.2.2.1 (1 : ℝ) +
      u 2 • Pi.single t₀.2.2.2 (1 : ℝ) from rfl]
    exact ((((((continuous_const.sub (hCont_coord3 0)).sub (hCont_coord3 1)).sub
      (hCont_coord3 2)).smul continuous_const).add
      ((hCont_coord3 0).smul continuous_const)).add
      ((hCont_coord3 1).smul continuous_const)).add
      ((hCont_coord3 2).smul continuous_const)

  have hStdEmbed_v0 : ∀ u : R3, zhStdTetEmbed W₁₁.n t₀ u t₀.1 = 1 - u 0 - u 1 - u 2 := by
    intro u
    rw [hStdEmbed_def u]
    simp [Pi.single_apply, ht0_ne01, ht0_ne02, ht0_ne03]
  have hStdEmbed_v1 : ∀ u : R3, zhStdTetEmbed W₁₁.n t₀ u t₀.2.1 = u 0 := by
    intro u
    rw [hStdEmbed_def u]
    simp [Pi.single_apply, ht0_ne01.symm, ht0_ne12, ht0_ne13]
  have hStdEmbed_v2 : ∀ u : R3, zhStdTetEmbed W₁₁.n t₀ u t₀.2.2.1 = u 1 := by
    intro u
    rw [hStdEmbed_def u]
    simp [Pi.single_apply, ht0_ne02.symm, ht0_ne12.symm, ht0_ne23]
  have hStdEmbed_v3 : ∀ u : R3, zhStdTetEmbed W₁₁.n t₀ u t₀.2.2.2 = u 2 := by
    intro u
    rw [hStdEmbed_def u]
    simp [Pi.single_apply, ht0_ne03.symm, ht0_ne13.symm, ht0_ne23.symm]

  have hReadout_left : ∀ u : R3, fc1scTetReadout t₀ (zhStdTetEmbed W₁₁.n t₀ u) = u := by
    intro u
    ext k
    fin_cases k
    · change zhStdTetEmbed W₁₁.n t₀ u t₀.2.1 = u 0; exact hStdEmbed_v1 u
    · change zhStdTetEmbed W₁₁.n t₀ u t₀.2.2.1 = u 1; exact hStdEmbed_v2 u
    · change zhStdTetEmbed W₁₁.n t₀ u t₀.2.2.2 = u 2; exact hStdEmbed_v3 u

  have hInj_stdEmbed : Function.Injective (zhStdTetEmbed W₁₁.n t₀) :=
    Function.LeftInverse.injective hReadout_left

  have hGauge_embed : ∀ u : R3,
      wtTetGauge u = 1 - 4 * fc1scTetMinCoord t₀ (zhStdTetEmbed W₁₁.n t₀ u) := by
    intro u
    rw [hGeom0.2.1 u]
    unfold fc1scTetMinCoord
    rw [hStdEmbed_v0, hStdEmbed_v1, hStdEmbed_v2, hStdEmbed_v3]

  have hStdEmbed_in_t0 : ∀ u ∈ stdTetSet3,
      zhStdTetEmbed W₁₁.n t₀ u ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
    rintro u ⟨hu0, hu1, hu2, husum⟩
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · rw [hStdEmbed_def u]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      have h0 : 0 ≤ (1 - u 0 - u 1 - u 2) * (if i = t₀.1 then (1 : ℝ) else 0) := by
        split_ifs <;> linarith
      have h1 : 0 ≤ u 0 * (if i = t₀.2.1 then (1 : ℝ) else 0) := by split_ifs <;> linarith
      have h2 : 0 ≤ u 1 * (if i = t₀.2.2.1 then (1 : ℝ) else 0) := by split_ifs <;> linarith
      have h3 : 0 ≤ u 2 * (if i = t₀.2.2.2 then (1 : ℝ) else 0) := by split_ifs <;> linarith
      linarith
    · rw [hStdEmbed_def u]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      have hs0 : (∑ i : Fin W₁₁.n, (Pi.single t₀.1 (1 : ℝ) : Fin W₁₁.n → ℝ) i) = 1 := by simp
      have hs1 : (∑ i : Fin W₁₁.n, (Pi.single t₀.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) i) = 1 := by simp
      have hs2 : (∑ i : Fin W₁₁.n, (Pi.single t₀.2.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) i) = 1 := by simp
      have hs3 : (∑ i : Fin W₁₁.n, (Pi.single t₀.2.2.2 (1 : ℝ) : Fin W₁₁.n → ℝ) i) = 1 := by simp
      rw [hs0, hs1, hs2, hs3]
      ring
    · unfold zhTetFinset at hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hStdEmbed_def u]
      simp [Pi.single_apply, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]

  have hReadout_right : ∀ y ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀),
      fc1scTetReadout t₀ y ∈ stdTetSet3 ∧
      zhStdTetEmbed W₁₁.n t₀ (fc1scTetReadout t₀ y) = y := by
    intro y hy
    have hSum4 : y t₀.1 + y t₀.2.1 + y t₀.2.2.1 + y t₀.2.2.2 = 1 := by
      have hSub : ∑ i ∈ zhTetFinset t₀, y i = ∑ i : Fin W₁₁.n, y i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hy.2.2 i hi)
      unfold zhTetFinset at hSub
      rw [Finset.sum_insert (by simp [ht0_ne01, ht0_ne02, ht0_ne03]),
          Finset.sum_insert (by simp [ht0_ne12, ht0_ne13]),
          Finset.sum_insert (by simp [ht0_ne23]),
          Finset.sum_singleton, hy.2.1] at hSub
      linarith
    have hr0 : (fc1scTetReadout t₀ y) 0 = y t₀.2.1 := rfl
    have hr1 : (fc1scTetReadout t₀ y) 1 = y t₀.2.2.1 := rfl
    have hr2 : (fc1scTetReadout t₀ y) 2 = y t₀.2.2.2 := rfl
    refine ⟨⟨by rw [hr0]; exact hy.1 _, by rw [hr1]; exact hy.1 _,
      by rw [hr2]; exact hy.1 _, by rw [hr0, hr1, hr2]; linarith [hy.1 t₀.1]⟩, ?_⟩
    ext i
    by_cases hi0 : i = t₀.1
    · rw [hi0, hStdEmbed_v0, hr0, hr1, hr2]; linarith
    · by_cases hi1 : i = t₀.2.1
      · rw [hi1, hStdEmbed_v1, hr0]
      · by_cases hi2 : i = t₀.2.2.1
        · rw [hi2, hStdEmbed_v2, hr1]
        · by_cases hi3 : i = t₀.2.2.2
          · rw [hi3, hStdEmbed_v3, hr2]
          · have hnot : i ∉ zhTetFinset t₀ := by
              unfold zhTetFinset; simp [hi0, hi1, hi2, hi3]
            rw [hStdEmbed_def, hy.2.2 i hnot]
            simp [Pi.single_apply, hi0, hi1, hi2, hi3]

  have hPosMinInT0 : ∀ y ∈ W₁₁.carrier, 0 < fc1scTetMinCoord t₀ y →
      y ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
    rintro y ⟨t, ht, hy_t⟩ hpos
    unfold fc1scTetMinCoord at hpos
    have h01 : 0 < min (y t₀.1) (y t₀.2.1) := lt_of_lt_of_le hpos (min_le_left _ _)
    have h23 : 0 < min (y t₀.2.2.1) (y t₀.2.2.2) := lt_of_lt_of_le hpos (min_le_right _ _)
    have hy0 : y t₀.1 ≠ 0 := ne_of_gt (lt_of_lt_of_le h01 (min_le_left _ _))
    have hy1 : y t₀.2.1 ≠ 0 := ne_of_gt (lt_of_lt_of_le h01 (min_le_right _ _))
    have hy2 : y t₀.2.2.1 ≠ 0 := ne_of_gt (lt_of_lt_of_le h23 (min_le_left _ _))
    have hy3 : y t₀.2.2.2 ≠ 0 := ne_of_gt (lt_of_lt_of_le h23 (min_le_right _ _))
    have hSub : zhTetFinset t₀ ⊆ zhTetFinset t := by
      intro v hv
      unfold zhTetFinset at hv
      rcases Finset.mem_insert.mp hv with rfl | hv1
      · by_contra hn; exact hy0 (hy_t.2.2 _ hn)
      · rcases Finset.mem_insert.mp hv1 with rfl | hv2
        · by_contra hn; exact hy1 (hy_t.2.2 _ hn)
        · rcases Finset.mem_insert.mp hv2 with rfl | hv3
          · by_contra hn; exact hy2 (hy_t.2.2 _ hn)
          · rw [Finset.mem_singleton.mp hv3]
            by_contra hn; exact hy3 (hy_t.2.2 _ hn)
    have hCard_t : (zhTetFinset t).card = 4 := hMan_W11.2.2.1 t ht
    have hEqTet : zhTetFinset t₀ = zhTetFinset t :=
      Finset.eq_of_subset_of_card_le hSub (by omega)
    rwa [hEqTet]

  have hShellIff : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ W₁₁.carrier,
      (y ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α ↔
        (1 - α) / 4 ≤ fc1scTetMinCoord t₀ y) ∧
      (y ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet α ↔
        (1 - α) / 4 < fc1scTetMinCoord t₀ y) ∧
      (y ∈ zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet α ↔
        fc1scTetMinCoord t₀ y = (1 - α) / 4) := by
    intro α hα y hy_carr
    have hpos_thr : 0 < (1 - α) / 4 := by linarith [hα.2]
    have hSpec := hGeom0.1 α hα
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩
      have hle : wtTetGauge u ≤ α := ((hSpec u).1.mp hu).2
      have hG := hGauge_embed u
      linarith
    · intro hle
      have hy_t0 : y ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) :=
        hPosMinInT0 y hy_carr (lt_of_lt_of_le hpos_thr hle)
      obtain ⟨hu_std, hu_eq⟩ := hReadout_right y hy_t0
      refine ⟨fc1scTetReadout t₀ y, (hSpec _).1.mpr ⟨hu_std, ?_⟩, hu_eq⟩
      have hG := hGauge_embed (fc1scTetReadout t₀ y)
      rw [hu_eq] at hG
      linarith
    · rintro ⟨u, hu, rfl⟩
      have hlt : wtTetGauge u < α := ((hSpec u).2.1.mp hu).2
      have hG := hGauge_embed u
      linarith
    · intro hlt
      have hy_t0 : y ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) :=
        hPosMinInT0 y hy_carr (lt_trans hpos_thr hlt)
      obtain ⟨hu_std, hu_eq⟩ := hReadout_right y hy_t0
      refine ⟨fc1scTetReadout t₀ y, (hSpec _).2.1.mpr ⟨hu_std, ?_⟩, hu_eq⟩
      have hG := hGauge_embed (fc1scTetReadout t₀ y)
      rw [hu_eq] at hG
      linarith
    · rintro ⟨u, hu, rfl⟩
      have heq : wtTetGauge u = α := ((hSpec u).2.2.mp hu).2
      have hG := hGauge_embed u
      linarith
    · intro heq
      have hy_t0 : y ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) :=
        hPosMinInT0 y hy_carr (heq ▸ hpos_thr)
      obtain ⟨hu_std, hu_eq⟩ := hReadout_right y hy_t0
      refine ⟨fc1scTetReadout t₀ y, (hSpec _).2.2.mpr ⟨hu_std, ?_⟩, hu_eq⟩
      have hG := hGauge_embed (fc1scTetReadout t₀ y)
      rw [hu_eq] at hG
      linarith

  have hCont_minCoord : Continuous (fc1scTetMinCoord t₀) :=
    ((continuous_apply t₀.1).min (continuous_apply t₀.2.1)).min
      ((continuous_apply t₀.2.2.1).min (continuous_apply t₀.2.2.2))

  have hMaps_ι1_W : ∀ w ∈ K₁.carrier, ι₁ w ∈ W₁₁.carrier := by
    intro w hw
    have hmem : ι₁ w ∈ ι₁ '' K₁.carrier := Set.mem_image_of_mem ι₁ hw
    rw [hImg_K1] at hmem
    exact hmem.1

  let T_touch : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :=
    K₁.tets.filter (fun t => decide ((zhTetFinset t ∩ X₀₁).Nonempty))
  let K_star : Set (Fin K₁.n → ℝ) :=
    ⋃ t ∈ T_touch.toFinset, zhSimplexCarrier K₁.n (zhTetFinset t)
  have hComp_Kstar : IsCompact K_star :=
    T_touch.toFinset.isCompact_biUnion (fun t _ => hCompactSimp K₁.n (zhTetFinset t))

  have hKstar_lt532 : ∀ w ∈ K_star, fc1scTetMinCoord t₀ (ι₁ w) < 5 / 32 := by
    intro w hw
    rcases Set.mem_iUnion₂.mp hw with ⟨t, ht_fin, hw_t⟩
    obtain ⟨ht_tets, hne_dec⟩ := List.mem_filter.mp (List.mem_toFinset.mp ht_fin)
    have hne : (zhTetFinset t ∩ X₀₁).Nonempty := of_decide_eq_true hne_dec
    have hDisj38 := (hTouchIso t ht_tets hne).1
    have hNotIn38 : ι₁ w ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8) :=
      Set.disjoint_left.mp hDisj38 (Set.mem_image_of_mem ι₁ hw_t)
    have hy_W : ι₁ w ∈ W₁₁.carrier := hMaps_ι1_W w ⟨t, ht_tets, hw_t⟩
    have hNotLe : ¬ ((1 - (3 / 8 : ℝ)) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ w)) :=
      fun hle => hNotIn38 ((hShellIff (3 / 8) ⟨by norm_num, by norm_num⟩ (ι₁ w) hy_W).1.mpr hle)
    linarith

  have hExists_α : ∃ α₁ α₂ : ℝ, 3 / 8 < α₁ ∧ α₁ < α₂ ∧ α₂ < 1 / 2 ∧
      ∀ w ∈ K_star, fc1scTetMinCoord t₀ (ι₁ w) < (1 - α₂) / 4 := by
    by_cases hKne : K_star.Nonempty
    · obtain ⟨w_max, hw_max_mem, hMax⟩ :=
        hComp_Kstar.exists_isMaxOn hKne (hCont_minCoord.comp hCont_ι1).continuousOn
      have hMax' : ∀ w ∈ K_star,
          fc1scTetMinCoord t₀ (ι₁ w) ≤ fc1scTetMinCoord t₀ (ι₁ w_max) :=
        isMaxOn_iff.mp hMax
      let M_K : ℝ := fc1scTetMinCoord t₀ (ι₁ w_max)
      have hMK_lt : M_K < 5 / 32 := hKstar_lt532 w_max hw_max_mem
      let η₀ : ℝ := min (1 / 64) ((5 / 32 - M_K) / 3)
      have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (by linarith)
      have hη₀_le1 : η₀ ≤ 1 / 64 := min_le_left _ _
      have hη₀_le2 : η₀ ≤ (5 / 32 - M_K) / 3 := min_le_right _ _
      refine ⟨3 / 8 + 2 * η₀, 3 / 8 + 4 * η₀, by linarith, by linarith, by linarith, ?_⟩
      intro w hw
      have hw_le : fc1scTetMinCoord t₀ (ι₁ w) ≤ M_K := hMax' w hw
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      refine ⟨13 / 32, 7 / 16, by norm_num, by norm_num, by norm_num, fun w hw => ?_⟩
      rw [hKne] at hw; exact False.elim hw
  obtain ⟨α₁, α₂, hα₁_gt, hα₁₂, hα₂_lt, hKstar_lt_α₂⟩ := hExists_α

  have hTouch_lt_α₂ : ∀ t ∈ K₁.tets, (zhTetFinset t ∩ X₀₁).Nonempty →
      ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
        fc1scTetMinCoord t₀ (ι₁ w) < (1 - α₂) / 4 := by
    intro t ht hne w hw_t
    refine hKstar_lt_α₂ w (Set.mem_iUnion₂.mpr ⟨t, List.mem_toFinset.mpr ?_, hw_t⟩)
    exact List.mem_filter.mpr ⟨ht, decide_eq_true hne⟩

  have hMuZeroOfGe : ∀ w ∈ K₁.carrier, (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ w) →
      fc1sMu K₁ X₀₁ w = 0 := by
    rintro w ⟨t, ht, hw_t⟩ hge
    have hDisj_t : zhTetFinset t ∩ X₀₁ = ∅ := by
      by_contra hne_emp
      have hne : (zhTetFinset t ∩ X₀₁).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_emp
      have hlt := hTouch_lt_α₂ t ht hne w hw_t
      linarith
    unfold fc1sMu
    refine Finset.sum_eq_zero (fun x hx => hw_t.2.2 x (fun hxt => ?_))
    have hmem : x ∈ zhTetFinset t ∩ X₀₁ := Finset.mem_inter.mpr ⟨hxt, hx⟩
    rw [hDisj_t] at hmem
    exact Finset.notMem_empty x hmem

  have hGeom := hGeomSpec α₁ α₂ hα₁_gt hα₁₂ hα₂_lt
  let ψ : R3 → R3 := fc1scPrefixShellPush α₁ α₂
  let Y₁ : Set (Fin W₁₁.n → ℝ) :=
    W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4))
  let G_W : (Fin W₁₁.n → ℝ) → (Fin W₁₁.n → ℝ) := fun y =>
    if (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y then
      zhStdTetEmbed W₁₁.n t₀ (ψ (fc1scTetReadout t₀ y))
    else y

  have hGW_le_id : ∀ y ∈ W₁₁.carrier, fc1scTetMinCoord t₀ y ≤ (1 - α₂) / 4 → G_W y = y := by
    intro y hy hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · dsimp [G_W]; exact if_neg (not_le.mpr hlt)
    · dsimp [G_W]; rw [if_pos (le_of_eq heq.symm)]
      have hy_t0 : y ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) :=
        hPosMinInT0 y hy (by linarith)
      obtain ⟨_, hu_eq⟩ := hReadout_right y hy_t0
      have hGauge_eq : α₂ ≤ wtTetGauge (fc1scTetReadout t₀ y) := by
        have hG := hGauge_embed (fc1scTetReadout t₀ y)
        rw [hu_eq, heq] at hG
        linarith
      dsimp only [ψ]
      rw [hGeom.2.2.2.2.2.2.1 _ hGauge_eq, hu_eq]

  have hContOn_GW : ContinuousOn G_W W₁₁.carrier := by
    let W_lo : Set (Fin W₁₁.n → ℝ) :=
      {y ∈ W₁₁.carrier | fc1scTetMinCoord t₀ y ≤ (1 - α₂) / 4}
    let W_hi : Set (Fin W₁₁.n → ℝ) :=
      {y ∈ W₁₁.carrier | (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y}
    have hCl_W : IsClosed W₁₁.carrier := (hCompactMan W₁₁).isClosed
    have hCl_lo : IsClosed W_lo :=
      hCl_W.inter (isClosed_le hCont_minCoord continuous_const)
    have hCl_hi : IsClosed W_hi :=
      hCl_W.inter (isClosed_le continuous_const hCont_minCoord)
    have hUnion : W₁₁.carrier = W_lo ∪ W_hi := by
      ext y
      simp only [W_lo, W_hi, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · intro hy
        rcases le_total (fc1scTetMinCoord t₀ y) ((1 - α₂) / 4) with h1 | h2
        · exact Or.inl ⟨hy, h1⟩
        · exact Or.inr ⟨hy, h2⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    rw [hUnion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hCl_lo hCl_hi
    · exact continuousOn_id.congr (fun y hy => hGW_le_id y hy.1 hy.2)
    · have hCont_br : Continuous (fun y => zhStdTetEmbed W₁₁.n t₀ (ψ (fc1scTetReadout t₀ y))) :=
        hCont_stdEmbed.comp (hGeom.2.2.1.comp hCont_readout)
      exact hCont_br.continuousOn.congr (fun y hy => by dsimp [G_W]; exact if_pos hy.2)

  have hGW_ge_props : ∀ y ∈ Y₁, (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y →
      y ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) ∧
      G_W y = zhStdTetEmbed W₁₁.n t₀ (ψ (fc1scTetReadout t₀ y)) ∧
      G_W y ∈ Y₁ ∧
      (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (G_W y) := by
    intro y hy hge
    have hy_t0 : y ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) :=
      hPosMinInT0 y hy.1 (by linarith)
    obtain ⟨hu_std, hu_eq⟩ := hReadout_right y hy_t0
    let u : R3 := fc1scTetReadout t₀ y
    have hu_not_open14 : u ∉ wtOpenHomTet (1 / 4) :=
      fun ho => hy.2 (hu_eq ▸ Set.mem_image_of_mem _ ho)
    have hu_dom : u ∈ stdTetSet3 \ wtOpenHomTet (1 / 4) := ⟨hu_std, hu_not_open14⟩
    have hGauge_u_le : wtTetGauge u ≤ α₂ := by
      have hG := hGauge_embed u
      dsimp only [u] at hG
      rw [hu_eq] at hG
      linarith
    have hψu_mem : ψ u ∈ stdTetSet3 \ wtOpenHomTet α₁ := hGeom.2.2.2.1 hu_dom
    have hGauge_ψ_le : wtTetGauge (ψ u) ≤ α₂ := hGeom.2.2.2.2.2.2.2.1 u hu_dom hGauge_u_le
    have hGauge_ψ_ge : α₁ ≤ wtTetGauge (ψ u) := by
      by_contra hlt
      exact hψu_mem.2
        ((hGeom.1 α₁ ⟨by linarith, by linarith⟩ (ψ u)).2.1.mpr ⟨hψu_mem.1, not_le.mp hlt⟩)
    have hGW_eq : G_W y = zhStdTetEmbed W₁₁.n t₀ (ψ u) := by
      dsimp [G_W, u]; exact if_pos hge
    have hGW_W : G_W y ∈ W₁₁.carrier :=
      ⟨t₀, ht0, hGW_eq ▸ hStdEmbed_in_t0 (ψ u) hψu_mem.1⟩
    have hGW_mc_ge : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (G_W y) := by
      rw [hGW_eq]
      have hG := hGauge_embed (ψ u)
      linarith
    have hGW_mc_lt316 : fc1scTetMinCoord t₀ (G_W y) < (1 - (1 / 4 : ℝ)) / 4 := by
      rw [hGW_eq]
      have hG := hGauge_embed (ψ u)
      linarith
    have hGW_not_open14 : G_W y ∉ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4) := by
      intro ho
      have hgt := (hShellIff (1 / 4) ⟨by norm_num, by norm_num⟩ (G_W y) hGW_W).2.1.mp ho
      linarith
    exact ⟨hy_t0, hGW_eq, ⟨hGW_W, hGW_not_open14⟩, hGW_mc_ge⟩

  have hMaps_GW : Set.MapsTo G_W Y₁ Y₁ := by
    intro y hy
    by_cases hge : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y
    · exact (hGW_ge_props y hy hge).2.2.1
    · rw [hGW_le_id y hy.1 (le_of_lt (not_le.mp hge))]; exact hy

  have hInj_GW : Set.InjOn G_W Y₁ := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have hIff : ∀ y ∈ Y₁,
        (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y ↔ (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (G_W y) := by
      intro y hy
      constructor
      · intro hge; exact (hGW_ge_props y hy hge).2.2.2
      · intro hge_out
        by_contra hlt
        have heq_y : G_W y = y := hGW_le_id y hy.1 (le_of_lt (not_le.mp hlt))
        rw [heq_y] at hge_out
        exact hlt hge_out
    by_cases hge₁ : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y₁
    · have hge₂ : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y₂ :=
        (hIff y₂ hy₂).mpr (hEq ▸ (hIff y₁ hy₁).mp hge₁)
      obtain ⟨hy₁_t0, hGW₁, _, _⟩ := hGW_ge_props y₁ hy₁ hge₁
      obtain ⟨hy₂_t0, hGW₂, _, _⟩ := hGW_ge_props y₂ hy₂ hge₂
      obtain ⟨hu₁_std, hu₁_eq⟩ := hReadout_right y₁ hy₁_t0
      obtain ⟨hu₂_std, hu₂_eq⟩ := hReadout_right y₂ hy₂_t0
      have hψ_eq : ψ (fc1scTetReadout t₀ y₁) = ψ (fc1scTetReadout t₀ y₂) :=
        hInj_stdEmbed (by rw [← hGW₁, hEq, hGW₂])
      have hu₁_dom : fc1scTetReadout t₀ y₁ ∈ stdTetSet3 \ wtOpenHomTet (1 / 4) :=
        ⟨hu₁_std, fun ho => hy₁.2 (hu₁_eq ▸ Set.mem_image_of_mem _ ho)⟩
      have hu₂_dom : fc1scTetReadout t₀ y₂ ∈ stdTetSet3 \ wtOpenHomTet (1 / 4) :=
        ⟨hu₂_std, fun ho => hy₂.2 (hu₂_eq ▸ Set.mem_image_of_mem _ ho)⟩
      have hu_eq : fc1scTetReadout t₀ y₁ = fc1scTetReadout t₀ y₂ :=
        hGeom.2.2.2.2.1 hu₁_dom hu₂_dom hψ_eq
      rw [← hu₁_eq, hu_eq, hu₂_eq]
    · have hn₂ : ¬ ((1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y₂) :=
        fun hge₂ => hge₁ ((hIff y₁ hy₁).mpr (hEq.symm ▸ (hIff y₂ hy₂).mp hge₂))
      rw [← hGW_le_id y₁ hy₁.1 (le_of_lt (not_le.mp hge₁)), hEq,
          hGW_le_id y₂ hy₂.1 (le_of_lt (not_le.mp hn₂))]

  have hGW_ext_α₁ : ∀ y ∈ Y₁, y ∉ zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) →
      G_W y ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α₁ ∧
      G_W y ∉ zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) := by
    intro y hy hy_nb
    have hNotInα₁ : G_W y ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α₁ := by
      by_cases hge : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y
      · obtain ⟨hy_t0, hGW_eq, _, _⟩ := hGW_ge_props y hy hge
        obtain ⟨hu_std, hu_eq⟩ := hReadout_right y hy_t0
        have hu_dom : fc1scTetReadout t₀ y ∈ stdTetSet3 \ wtOpenHomTet (1 / 4) :=
          ⟨hu_std, fun ho => hy.2 (hu_eq ▸ Set.mem_image_of_mem _ ho)⟩
        have hu_nb : fc1scTetReadout t₀ y ∉ wtBdryHomTet (1 / 4) :=
          fun hb => hy_nb (hu_eq ▸ Set.mem_image_of_mem _ hb)
        have hψ_not : ψ (fc1scTetReadout t₀ y) ∉ wtClosedHomTet α₁ :=
          hGeom.2.2.2.2.2.1 _ hu_dom hu_nb
        rw [hGW_eq]
        rintro ⟨v, hv, hv_eq⟩
        exact hψ_not (hInj_stdEmbed hv_eq ▸ hv)
      · rw [hGW_le_id y hy.1 (le_of_lt (not_le.mp hge))]
        intro hIn
        have hge_α₁ :=
          (hShellIff α₁ ⟨by linarith, by linarith⟩ y hy.1).1.mp hIn
        linarith
    refine ⟨hNotInα₁, fun hInBdry14 => ?_⟩
    have hGW_W : G_W y ∈ W₁₁.carrier := (hMaps_GW hy).1
    have hmc_eq : fc1scTetMinCoord t₀ (G_W y) = (1 - (1 / 4 : ℝ)) / 4 :=
      (hShellIff (1 / 4) ⟨by norm_num, by norm_num⟩ (G_W y) hGW_W).2.2.mp hInBdry14
    exact hNotInα₁ ((hShellIff α₁ ⟨by linarith, by linarith⟩ (G_W y) hGW_W).1.mpr (by linarith))

  obtain ⟨ι₁_inv, hCont_ι1inv, hMaps_ι1inv, hLeft_ι1inv, hRight_ι1inv⟩ :=
    hCompactBijInv K₁.carrier Y₁ ι₁ (hCompactMan K₁) hCont_ι1 hInj_ι1 hImg_K1

  let Ψ_push : (Fin K₁.n → ℝ) → (Fin K₁.n → ℝ) := fun w => ι₁_inv (G_W (ι₁ w))

  have hMaps_ι1_Y1 : Set.MapsTo ι₁ K₁.carrier Y₁ := by
    intro w hw
    change ι₁ w ∈ W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4))
    rw [← hImg_K1]
    exact Set.mem_image_of_mem ι₁ hw

  have hCont_Ψpush : ContinuousOn Ψ_push K₁.carrier :=
    hCont_ι1inv.comp ((hContOn_GW.mono Set.diff_subset).comp hCont_ι1.continuousOn hMaps_ι1_Y1)
      (fun w hw => hMaps_GW (hMaps_ι1_Y1 hw))

  have hMaps_Ψpush : Set.MapsTo Ψ_push K₁.carrier K₁.carrier :=
    fun w hw => hMaps_ι1inv (hMaps_GW (hMaps_ι1_Y1 hw))

  have hIota_Ψpush : ∀ w ∈ K₁.carrier, ι₁ (Ψ_push w) = G_W (ι₁ w) :=
    fun w hw => hRight_ι1inv (G_W (ι₁ w)) (hMaps_GW (hMaps_ι1_Y1 hw))

  have hInj_Ψpush : Set.InjOn Ψ_push K₁.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hG_eq : G_W (ι₁ w₁) = G_W (ι₁ w₂) := by
      rw [← hIota_Ψpush w₁ hw₁, hEq, hIota_Ψpush w₂ hw₂]
    exact hInj_ι1 hw₁ hw₂ (hInj_GW (hMaps_ι1_Y1 hw₁) (hMaps_ι1_Y1 hw₂) hG_eq)

  have hΨpush_le_id : ∀ w ∈ K₁.carrier, fc1scTetMinCoord t₀ (ι₁ w) ≤ (1 - α₂) / 4 →
      Ψ_push w = w := by
    intro w hw hle
    dsimp [Ψ_push]
    rw [hGW_le_id (ι₁ w) (hMaps_ι1_W w hw) hle, hLeft_ι1inv w hw]

  have hΨpush_ge_props : ∀ w ∈ K₁.carrier, (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ w) →
      ι₁ w ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) ∧
      ι₁ (Ψ_push w) = zhStdTetEmbed W₁₁.n t₀ (ψ (fc1scTetReadout t₀ (ι₁ w))) ∧
      (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ (Ψ_push w)) ∧
      fc1sMu K₁ X₀₁ w = 0 ∧
      fc1sMu K₁ X₀₁ (Ψ_push w) = 0 := by
    intro w hw hge
    obtain ⟨hy_t0, hGW_eq, _, hGW_mc⟩ := hGW_ge_props (ι₁ w) (hMaps_ι1_Y1 hw) hge
    have hIotaEq : ι₁ (Ψ_push w) = G_W (ι₁ w) := hIota_Ψpush w hw
    have hmc_out : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ (Ψ_push w)) := hIotaEq ▸ hGW_mc
    exact ⟨hy_t0, hIotaEq.trans hGW_eq, hmc_out,
      hMuZeroOfGe w hw hge, hMuZeroOfGe (Ψ_push w) (hMaps_Ψpush hw) hmc_out⟩

  have hΨpush_int : ∀ w ∈ K₁.carrier, w ∉ K₁.bdryCarrier →
      Ψ_push w ∉ K₁.bdryCarrier ∧
      ι₁ (Ψ_push w) ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α₁ := by
    intro w hw hwnb
    have hy_nb : ι₁ w ∉ zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) := by
      rw [← hBdry_K1]
      rintro ⟨w_b, hwb, hEq⟩
      exact hwnb (hInj_ι1 hw (hBdrySubCarr K₁ hwb) hEq.symm ▸ hwb)
    obtain ⟨hNotα₁, hNotBdry14⟩ := hGW_ext_α₁ (ι₁ w) (hMaps_ι1_Y1 hw) hy_nb
    rw [← hIota_Ψpush w hw] at hNotα₁ hNotBdry14
    refine ⟨fun hpb => hNotBdry14 ?_, hNotα₁⟩
    rw [← hBdry_K1]
    exact Set.mem_image_of_mem ι₁ hpb

  
  
  
  let Z_low : Set (Fin M_split.n → ℝ) :=
    {z ∈ M_split.carrier | fc1sMu K₁ X₀₁ (π_split z) ≤ 1 / 2}
  let K_low : Set (Fin K₁.n → ℝ) :=
    {w ∈ K₁.carrier | fc1sMu K₁ X₀₁ w ≤ 1 / 2}

  have hComp_Zlow : IsCompact Z_low :=
    IsCompact.of_isClosed_subset (hCompactMan M_split)
      ((hCompactMan M_split).isClosed.inter
        (isClosed_le (hCont_mu.comp hCont_π) continuous_const))
      Set.inter_subset_left

  have hZlow_sub_int : Z_low ⊆ M_split.carrier \ (S_neg_all ∪ S_pos_all) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    rintro (hneg | hpos)
    · have hw_S : π_split z ∈ S_all := by
        change π_split z ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
        rw [← hPi_Sneg]
        exact Set.mem_image_of_mem π_split hneg
      have hw_K : π_split z ∈ K₁.carrier := by
        rw [← hPi_carr]; exact Set.mem_image_of_mem π_split hz.1
      have h1 : fc1sMu K₁ X₀₁ (π_split z) = 1 := (hSall_iff _ hw_K).mp hw_S
      linarith [hz.2]
    · have hw_S : π_split z ∈ S_all := by
        change π_split z ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
        rw [← hPi_Spos]
        exact Set.mem_image_of_mem π_split hpos
      have hw_K : π_split z ∈ K₁.carrier := by
        rw [← hPi_carr]; exact Set.mem_image_of_mem π_split hz.1
      have h1 : fc1sMu K₁ X₀₁ (π_split z) = 1 := (hSall_iff _ hw_K).mp hw_S
      linarith [hz.2]

  have hInj_Zlow : Set.InjOn π_split Z_low := hInj_int.mono hZlow_sub_int

  have hPi_Zlow : π_split '' Z_low = K_low := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨?_, hz.2⟩
      rw [← hPi_carr]; exact Set.mem_image_of_mem π_split hz.1
    · rintro w ⟨hw_K, hw_le⟩
      rw [← hPi_carr] at hw_K
      rcases hw_K with ⟨z, hz_M, rfl⟩
      exact ⟨z, ⟨hz_M, hw_le⟩, rfl⟩

  obtain ⟨π_low_inv, hCont_πlow_inv, hMaps_πlow_inv, hLeft_πlow_inv, hRight_πlow_inv⟩ :=
    hCompactBijInv Z_low K_low π_split hComp_Zlow hCont_π hInj_Zlow hPi_Zlow

  let Ψ_split : (Fin M_split.n → ℝ) → (Fin M_split.n → ℝ) := fun z =>
    if (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ (π_split z)) then
      π_low_inv (Ψ_push (π_split z))
    else z

  have hMaps_π_M : ∀ z ∈ M_split.carrier, π_split z ∈ K₁.carrier := by
    intro z hz
    rw [← hPi_carr]
    exact Set.mem_image_of_mem π_split hz

  have hΨsplit_ge_mem : ∀ z ∈ M_split.carrier,
      (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ (π_split z)) →
      z ∈ Z_low ∧ Ψ_push (π_split z) ∈ K_low := by
    intro z hz hge
    have hw_K : π_split z ∈ K₁.carrier := hMaps_π_M z hz
    obtain ⟨_, _, _, hmu_w, hmu_pw⟩ := hΨpush_ge_props (π_split z) hw_K hge
    exact ⟨⟨hz, by linarith⟩, ⟨hMaps_Ψpush hw_K, by linarith⟩⟩

  have hΨsplit_le_id : ∀ z ∈ M_split.carrier,
      fc1scTetMinCoord t₀ (ι₁ (π_split z)) ≤ (1 - α₂) / 4 → Ψ_split z = z := by
    intro z hz hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · dsimp [Ψ_split]; exact if_neg (not_le.mpr hlt)
    · dsimp [Ψ_split]; rw [if_pos (le_of_eq heq.symm)]
      have hw_K : π_split z ∈ K₁.carrier := hMaps_π_M z hz
      have hge : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ (π_split z)) := le_of_eq heq.symm
      rw [hΨpush_le_id (π_split z) hw_K hle,
          hLeft_πlow_inv z (hΨsplit_ge_mem z hz hge).1]

  have hCont_Ψsplit : ContinuousOn Ψ_split M_split.carrier := by
    let M_lo : Set (Fin M_split.n → ℝ) :=
      {z ∈ M_split.carrier | fc1scTetMinCoord t₀ (ι₁ (π_split z)) ≤ (1 - α₂) / 4}
    let M_hi : Set (Fin M_split.n → ℝ) :=
      {z ∈ M_split.carrier | (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ (π_split z))}
    have hCont_f : Continuous (fun z => fc1scTetMinCoord t₀ (ι₁ (π_split z))) :=
      hCont_minCoord.comp (hCont_ι1.comp hCont_π)
    have hCl_M : IsClosed M_split.carrier := (hCompactMan M_split).isClosed
    have hCl_lo : IsClosed M_lo := hCl_M.inter (isClosed_le hCont_f continuous_const)
    have hCl_hi : IsClosed M_hi := hCl_M.inter (isClosed_le continuous_const hCont_f)
    have hUnion : M_split.carrier = M_lo ∪ M_hi := by
      ext z
      simp only [M_lo, M_hi, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · intro hz
        rcases le_total (fc1scTetMinCoord t₀ (ι₁ (π_split z))) ((1 - α₂) / 4) with h1 | h2
        · exact Or.inl ⟨hz, h1⟩
        · exact Or.inr ⟨hz, h2⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    rw [hUnion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hCl_lo hCl_hi
    · exact continuousOn_id.congr (fun z hz => hΨsplit_le_id z hz.1 hz.2)
    · have hCont_hi : ContinuousOn (fun z => π_low_inv (Ψ_push (π_split z))) M_hi :=
        hCont_πlow_inv.comp
          (hCont_Ψpush.comp hCont_π.continuousOn (fun z hz => hMaps_π_M z hz.1))
          (fun z hz => (hΨsplit_ge_mem z hz.1 hz.2).2)
      exact hCont_hi.congr (fun z hz => by dsimp [Ψ_split]; exact if_pos hz.2)

  have hMaps_Ψsplit : Set.MapsTo Ψ_split M_split.carrier M_split.carrier := by
    intro z hz
    by_cases hge : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ (π_split z))
    · dsimp [Ψ_split]; rw [if_pos hge]
      exact (hMaps_πlow_inv (hΨsplit_ge_mem z hz hge).2).1
    · rw [hΨsplit_le_id z hz (le_of_lt (not_le.mp hge))]; exact hz

  have hEquiv_Ψsplit : ∀ z ∈ M_split.carrier, π_split (Ψ_split z) = Ψ_push (π_split z) := by
    intro z hz
    by_cases hge : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ (π_split z))
    · dsimp [Ψ_split]; rw [if_pos hge]
      exact hRight_πlow_inv _ (hΨsplit_ge_mem z hz hge).2
    · have hle : fc1scTetMinCoord t₀ (ι₁ (π_split z)) ≤ (1 - α₂) / 4 := le_of_lt (not_le.mp hge)
      rw [hΨsplit_le_id z hz hle, hΨpush_le_id (π_split z) (hMaps_π_M z hz) hle]

  have hInj_Ψsplit : Set.InjOn Ψ_split M_split.carrier := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hπ_eq : π_split z₁ = π_split z₂ := by
      apply hInj_Ψpush (hMaps_π_M z₁ hz₁) (hMaps_π_M z₂ hz₂)
      rw [← hEquiv_Ψsplit z₁ hz₁, hEq, hEquiv_Ψsplit z₂ hz₂]
    by_cases hge₁ : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ (π_split z₁))
    · have hge₂ : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ (π_split z₂)) := hπ_eq ▸ hge₁
      exact hInj_Zlow (hΨsplit_ge_mem z₁ hz₁ hge₁).1 (hΨsplit_ge_mem z₂ hz₂ hge₂).1 hπ_eq
    · have hle₁ : fc1scTetMinCoord t₀ (ι₁ (π_split z₁)) ≤ (1 - α₂) / 4 := le_of_lt (not_le.mp hge₁)
      have hle₂ : fc1scTetMinCoord t₀ (ι₁ (π_split z₂)) ≤ (1 - α₂) / 4 := hπ_eq ▸ hle₁
      rw [← hΨsplit_le_id z₁ hz₁ hle₁, hEq, hΨsplit_le_id z₂ hz₂ hle₂]

  let E_plus : R3 → (Fin M_split.n → ℝ) := fun q => Ψ_split (E_Δ q)
  let E_safe : R3 → (Fin K₁.n → ℝ) := fun q => π_split (E_plus q)

  have hMaps_EΔ_M : Set.MapsTo E_Δ (closedCube3 1) M_split.carrier :=
    fun q hq => hSub_EΔ ⟨q, hq, rfl⟩

  have hEsafe_eq_push : ∀ q ∈ closedCube3 1, E_safe q = Ψ_push (π_split (E_Δ q)) :=
    fun q hq => hEquiv_Ψsplit (E_Δ q) (hMaps_EΔ_M hq)

  have hCont_Eplus : ContinuousOn E_plus (closedCube3 1) :=
    hCont_Ψsplit.comp hPA_EΔ.1 hMaps_EΔ_M

  have hInj_Eplus : Set.InjOn E_plus (closedCube3 1) :=
    Set.InjOn.comp hInj_Ψsplit hInj_EΔ hMaps_EΔ_M

  have hSub_Eplus : E_plus '' closedCube3 1 ⊆ M_split.carrier := by
    rintro _ ⟨q, hq, rfl⟩
    exact hMaps_Ψsplit (hMaps_EΔ_M hq)

  have hCont_Esafe : ContinuousOn E_safe (closedCube3 1) :=
    hCont_π.comp_continuousOn hCont_Eplus

  have hThresh_q : ∀ q ∈ closedCube3 1,
      let y := ι₁ (π_split (E_Δ q))
      (fc1scTetMinCoord t₀ y ≤ (1 - α₂) / 4 →
        E_plus q = E_Δ q ∧ E_safe q = π_split (E_Δ q)) ∧
      ((1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y →
        y ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) ∧
        ι₁ (E_safe q) =
          zhStdTetEmbed W₁₁.n t₀ (fc1scPrefixShellPush α₁ α₂ (fc1scTetReadout t₀ y)) ∧
        (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ (E_safe q))) := by
    intro q hq
    have hz_M : E_Δ q ∈ M_split.carrier := hMaps_EΔ_M hq
    have hw_K : π_split (E_Δ q) ∈ K₁.carrier := hMaps_π_M (E_Δ q) hz_M
    refine ⟨fun hle => ?_, fun hge => ?_⟩
    · have hEp : E_plus q = E_Δ q := hΨsplit_le_id (E_Δ q) hz_M hle
      exact ⟨hEp, congrArg π_split hEp⟩
    · obtain ⟨hy_t0, hIotaEq, hmc_out, _, _⟩ := hΨpush_ge_props (π_split (E_Δ q)) hw_K hge
      rw [← hEsafe_eq_push q hq] at hIotaEq hmc_out
      exact ⟨hy_t0, hIotaEq, hmc_out⟩

  have hSub_Esafe : E_safe '' closedCube3 1 ⊆ K₁.carrier \ K₁.bdryCarrier := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨⟨hw_K, hwnb⟩, _, _⟩ := hEΔ_proj_props q hq
    rw [hEsafe_eq_push q hq]
    exact ⟨hMaps_Ψpush hw_K, (hΨpush_int _ hw_K hwnb).1⟩

  have hDisj_Esafe : Disjoint (ι₁ '' (E_safe '' closedCube3 1))
      (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α₁) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ hInHom
    obtain ⟨⟨hw_K, hwnb⟩, _, _⟩ := hEΔ_proj_props q hq
    rw [hEsafe_eq_push q hq] at hInHom
    exact (hΨpush_int _ hw_K hwnb).2 hInHom

  have hRim_agree : ∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 1 →
      E_plus q = E_Δ q ∧ E_safe q = π_split (E_Δ q) ∧
      E_plus q ∈ S_Cstar_side ∧ E_safe q ∈ S_Cstar := by
    intro q hq hmax
    obtain ⟨⟨hw_K, _⟩, _, hRim⟩ := hEΔ_proj_props q hq
    obtain ⟨hz_Cside, hw_C⟩ := hRim hmax
    have hmu1 : fc1sMu K₁ X₀₁ (π_split (E_Δ q)) = 1 :=
      (hSall_iff _ hw_K).mp (hSCstar_sub hw_C)
    have hlt_mc : fc1scTetMinCoord t₀ (ι₁ (π_split (E_Δ q))) < (1 - α₂) / 4 := by
      by_contra hge
      have h0 := hMuZeroOfGe _ hw_K (not_lt.mp hge)
      linarith
    obtain ⟨hEp, hEs⟩ := (hThresh_q q hq).1 (le_of_lt hlt_mc)
    exact ⟨hEp, hEs, hEp ▸ hz_Cside, hEs ▸ hw_C⟩

  have hRim_Eplus : ∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 1 → E_plus q ∈ S_side_all :=
    fun q hq hmax => hSCstar_side_sub (hRim_agree q hq hmax).2.2.1

  have hRim_Esafe : ∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 1 → E_safe q ∈ S_Cstar :=
    fun q hq hmax => (hRim_agree q hq hmax).2.2.2

  have hInt_not_Sall : ∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) < 1 → E_safe q ∉ S_all := by
    intro q hq hlt
    obtain ⟨⟨hw_K, _⟩, hInt_nS, _⟩ := hEΔ_proj_props q hq
    have hw_nS : π_split (E_Δ q) ∉ S_all := hInt_nS hlt
    by_cases hge : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ (π_split (E_Δ q)))
    · obtain ⟨_, _, _, _, hmu0⟩ := hΨpush_ge_props (π_split (E_Δ q)) hw_K hge
      rw [← hEsafe_eq_push q hq] at hmu0
      intro hInS
      have hw'_K : E_safe q ∈ K₁.carrier := (hSub_Esafe ⟨q, hq, rfl⟩).1
      have hmu1 := (hSall_iff _ hw'_K).mp hInS
      linarith
    · rw [((hThresh_q q hq).1 (le_of_lt (not_le.mp hge))).2]
      exact hw_nS

  have hSall_Esafe : ∀ q ∈ closedCube3 1, E_safe q ∈ S_all ↔ max (|q 0|) (|q 1|) = 1 := by
    intro q hq
    constructor
    · intro hInS
      rcases lt_or_eq_of_le (hCubeMaxLe1 q hq) with hlt | heq
      · exact False.elim (hInt_not_Sall q hq hlt hInS)
      · exact heq
    · intro hmax
      exact hSCstar_sub (hRim_Esafe q hq hmax)

  have hBdry_Eplus : ∀ q ∈ closedCube3 1,
      E_plus q ∈ M_split.bdryCarrier ↔ max (|q 0|) (|q 1|) = 1 := by
    intro q hq
    constructor
    · intro hb
      rcases lt_or_eq_of_le (hCubeMaxLe1 q hq) with hlt | heq
      · exfalso
        have hIn_union : E_safe q ∈ K₁.bdryCarrier ∪ S_all := by
          rw [← hPi_bdry]; exact Set.mem_image_of_mem π_split hb
        rcases hIn_union with hKb | hSa
        · exact (hSub_Esafe ⟨q, hq, rfl⟩).2 hKb
        · exact hInt_not_Sall q hq hlt hSa
      · exact heq
    · intro hmax
      rw [(hRim_agree q hq hmax).1]
      exact (hBdry_EΔ q hq).mpr hmax

  have hInj_Esafe : Set.InjOn E_safe (closedCube3 1) := by
    intro q₁ hq₁ q₂ hq₂ hEq
    by_cases hInS : E_safe q₁ ∈ S_all
    · have hmax₁ : max (|q₁ 0|) (|q₁ 1|) = 1 := (hSall_Esafe q₁ hq₁).mp hInS
      have hInS₂ : E_safe q₂ ∈ S_all := by rwa [← hEq]
      have hmax₂ : max (|q₂ 0|) (|q₂ 1|) = 1 := (hSall_Esafe q₂ hq₂).mp hInS₂
      have hEp_eq : E_plus q₁ = E_plus q₂ :=
        hInj_Sside (hRim_Eplus q₁ hq₁ hmax₁) (hRim_Eplus q₂ hq₂ hmax₂) hEq
      exact hInj_Eplus hq₁ hq₂ hEp_eq
    · have hNotSheets : ∀ q ∈ closedCube3 1, E_safe q ∉ S_all →
          E_plus q ∈ M_split.carrier \ (S_neg_all ∪ S_pos_all) := by
        intro q hq hnS
        refine ⟨hSub_Eplus ⟨q, hq, rfl⟩, ?_⟩
        rintro (hneg | hpos)
        · apply hnS
          change π_split (E_plus q) ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
          rw [← hPi_Sneg]
          exact Set.mem_image_of_mem π_split hneg
        · apply hnS
          change π_split (E_plus q) ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
          rw [← hPi_Spos]
          exact Set.mem_image_of_mem π_split hpos
      have hnS₂ : E_safe q₂ ∉ S_all := by rwa [← hEq]
      have hEp_eq : E_plus q₁ = E_plus q₂ :=
        hInj_int (hNotSheets q₁ hq₁ hInS) (hNotSheets q₂ hq₂ hnS₂) hEq
      exact hInj_Eplus hq₁ hq₂ hEp_eq

  have hEss_Esafe : ¬ IsZHNullhomotopicLoopIn S_Cstar (fun s => E_safe (zhSqRim s)) := by
    rintro ⟨H, p₀, hp₀, hContH, hMapsH, hClosedH, hEndsH⟩
    apply hEss_EΔ
    refine ⟨π_Cstar_inv ∘ H, π_Cstar_inv p₀, hMaps_πCinv hp₀,
      hCont_πCinv.comp hContH (fun p hp => hMapsH p.1 hp.1 p.2 hp.2),
      fun s hs t ht => hMaps_πCinv (hMapsH s hs t ht),
      fun s hs => congrArg π_Cstar_inv (hClosedH s hs),
      fun t ht => ⟨?_, ?_⟩⟩
    · dsimp only [Function.comp_apply]
      rw [(hEndsH t ht).1]
      dsimp only
      obtain ⟨hq_rim, hmax_rim⟩ := hSqRim_props t ht
      obtain ⟨hEp_eq, hEs_eq, hz_Cside, _⟩ := hRim_agree (zhSqRim t) hq_rim hmax_rim
      rw [hEp_eq] at hz_Cside
      rw [hEs_eq]
      exact hLeft_πCinv (E_Δ (zhSqRim t)) hz_Cside
    · dsimp only [Function.comp_apply]
      rw [(hEndsH t ht).2]

  let g_opp : R3 → ℝ := fun q => ∑ x ∈ X₀₁, E_plus q (emb_opp x)
  have hCont_gopp : ContinuousOn g_opp (closedCube3 1) :=
    continuousOn_finsetSum X₀₁ (fun x _ => (continuous_apply (emb_opp x)).comp_continuousOn hCont_Eplus)

  have hZ_carr_nonneg_sum1 : ∀ z ∈ M_split.carrier,
      (∀ j : Fin M_split.n, 0 ≤ z j) ∧ ∑ j : Fin M_split.n, z j = 1 := by
    rintro z ⟨t', _, hz_t'⟩
    exact ⟨hz_t'.1, hz_t'.2.1⟩

  have hW_carr_nonneg_sum1 : ∀ w ∈ K₁.carrier,
      (∀ i : Fin K₁.n, 0 ≤ w i) ∧ ∑ i : Fin K₁.n, w i = 1 := by
    rintro w ⟨t, _, hw_t⟩
    exact ⟨hw_t.1, hw_t.2.1⟩

  have hgopp_lt1 : ∀ q ∈ closedCube3 1, g_opp q < 1 := by
    intro q hq
    have hz_M : E_plus q ∈ M_split.carrier := hSub_Eplus ⟨q, hq, rfl⟩
    have hw_K : E_safe q ∈ K₁.carrier := (hSub_Esafe ⟨q, hq, rfl⟩).1
    obtain ⟨hz_nn, _⟩ := hZ_carr_nonneg_sum1 (E_plus q) hz_M
    obtain ⟨hw_nn, hw_sum1⟩ := hW_carr_nonneg_sum1 (E_safe q) hw_K
    have hmu_le1 : fc1sMu K₁ X₀₁ (E_safe q) ≤ 1 := by
      unfold fc1sMu
      rw [← hw_sum1]
      exact Finset.sum_le_univ_sum_of_nonneg hw_nn
    have hside_nn : 0 ≤ ∑ x ∈ X₀₁, E_plus q (emb_side x) :=
      Finset.sum_nonneg (fun x _ => hz_nn _)
    have hmu_decomp : fc1sMu K₁ X₀₁ (E_safe q) =
        g_opp q + ∑ x ∈ X₀₁, E_plus q (emb_side x) := hMu_opp_side (E_plus q)
    have hg_le1 : g_opp q ≤ 1 := by linarith
    rcases lt_or_eq_of_le hg_le1 with hlt | heq1
    · exact hlt
    · exfalso
      have hmu_eq1 : fc1sMu K₁ X₀₁ (E_safe q) = 1 := by linarith
      have hInS : E_safe q ∈ S_all := (hSall_iff _ hw_K).mpr hmu_eq1
      have hmax1 : max (|q 0|) (|q 1|) = 1 := (hSall_Esafe q hq).mp hInS
      rcases hRim_Eplus q hq hmax1 with ⟨f', hf'_side, hz_f'⟩
      rcases List.mem_map.mp hf'_side with ⟨f, hf_tris, rfl⟩
      have hf_sub : f ⊆ X₀₁ := (hSurfTriSub f hf_tris).1
      have hg_zero : g_opp q = 0 := by
        refine Finset.sum_eq_zero (fun x hx => hz_f'.2.2 (emb_opp x) (fun hmem => ?_))
        exact Finset.disjoint_left.mp hDisj_side_opp
          (Finset.image_subset_image hf_sub hmem) (Finset.mem_image_of_mem _ hx)
      linarith

  have hCube1_ne : (closedCube3 1).Nonempty := ⟨0, fun i => by simp⟩
  obtain ⟨q_max, hq_max_mem, hMax_opp⟩ :=
    hCompactCube1.exists_isMaxOn hCube1_ne hCont_gopp
  have hMax_opp' : ∀ q ∈ closedCube3 1, g_opp q ≤ g_opp q_max := isMaxOn_iff.mp hMax_opp
  let M_opp : ℝ := g_opp q_max
  have hMopp_lt1 : M_opp < 1 := hgopp_lt1 q_max hq_max_mem
  let η_col : ℝ := min (1 / 8) ((1 - M_opp) / 4)
  have hη_col_pos : 0 < η_col := lt_min (by norm_num) (by linarith)
  have hη_col_le18 : η_col ≤ 1 / 8 := min_le_left _ _
  have hη_col_le_gap : η_col ≤ (1 - M_opp) / 4 := min_le_right _ _
  have hη_col_mem : η_col ∈ Set.Ioo (0 : ℝ) (1 / 4) := ⟨hη_col_pos, by linarith⟩

  have hOpp_bound : ∀ q ∈ closedCube3 1, (∑ x ∈ X₀₁, E_plus q (emb_opp x)) ≤ 1 - 4 * η_col := by
    intro q hq
    have hle : g_opp q ≤ M_opp := hMax_opp' q hq
    change g_opp q ≤ 1 - 4 * η_col
    linarith

  have hGuard_Esafe : ∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) < 1 →
      1 - 2 * η_col ≤ fc1sMu K₁ X₀₁ (E_safe q) →
      ∀ t ∈ K₁.tets, (zhTetFinset t ∩ X₀₁).Nonempty →
        E_safe q ∈ zhSimplexCarrier K₁.n (zhTetFinset t) →
        ∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = ε_star := by
    intro q hq hlt hmu_ge t ht _ hw_t v hv
    have hnS : E_safe q ∉ S_all := hInt_not_Sall q hq hlt
    have hopp_le : ∑ x ∈ X₀₁, E_plus q (emb_opp x) ≤ 1 - 4 * η_col := hOpp_bound q hq
    have hmu_decomp : fc1sMu K₁ X₀₁ (E_safe q) =
        (∑ x ∈ X₀₁, E_plus q (emb_opp x)) + (∑ x ∈ X₀₁, E_plus q (emb_side x)) :=
      hMu_opp_side (E_plus q)
    have hside_pos : 0 < ∑ x ∈ X₀₁, E_plus q (emb_side x) := by linarith
    have hex_pos : ∃ x₀ ∈ X₀₁, 0 < E_plus q (emb_side x₀) := by
      by_contra hAllLe
      push_neg at hAllLe
      have hle0 : ∑ x ∈ X₀₁, E_plus q (emb_side x) ≤ 0 := Finset.sum_nonpos hAllLe
      linarith
    obtain ⟨x₀, hx₀_X, hx₀_pos⟩ := hex_pos
    exact hSign_side (E_plus q) (hSub_Eplus ⟨q, hq, rfl⟩) hnS x₀ hx₀_X hx₀_pos t ht hw_t v hv

  exact ⟨α₁, α₂, η_col, E_Δ, E_plus, E_safe,
    hCstar, hEps, hα₁_gt, hα₁₂, hα₂_lt, hη_col_mem,
    hPA_EΔ, hSub_EΔ, hTouch_lt_α₂, hThresh_q,
    fun _ _ => rfl,
    hCont_Eplus, hInj_Eplus, hSub_Eplus, hBdry_Eplus, hRim_Eplus, hOpp_bound,
    hCont_Esafe, hInj_Esafe, hSub_Esafe, hDisj_Esafe,
    hSall_Esafe, hRim_Esafe, hEss_Esafe, hGuard_Esafe⟩


theorem fc1sc_pushed_cells_subdiv_and_tet_lifts : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (M_split : ZHCombMan3)
      (π_split : (Fin M_split.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (emb_neg emb_pos : Fin K₁.n → Fin M_split.n)
      (C_star : Finset (Fin K₁.n))
      (ε_star : ℤ)
      (α₁ α₂ η_col : ℝ)
      (E_Δ E_plus : R3 → (Fin M_split.n → ℝ))
      (E_safe : R3 → (Fin K₁.n → ℝ)),
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      FC1SBdryStarIsolated W₁₁ t₀ K₁ ι₁ →
      FC1SDirectSplitSpec K₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos →
      FC1SCPushShellGeomSpec α₁ α₂ →
      FC1SCPushedMapsTopSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos
        C_star ε_star α₁ α₂ η_col E_Δ E_plus E_safe →
      ∃ (cells_E : List PolyCell3)
        (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)),
        FC1SCSafePlusChartSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos
          C_star ε_star α₁ η_col E_plus E_safe cells_E t_of_cell :=
by
  intro W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ M_split π_split emb_neg emb_pos
    C_star ε_star α₁ α₂ η_col E_Δ E_plus E_safe
    hMan_W11 ht0 hState₁ hIso₁ hSplit hGeom hTop
  rcases hTop with ⟨hCstar, hEps, hα₁_gt, hα₁₂, hα₂_lt, hη,
    hPA_Δ, _hSub_Δ, hSurfMin, hBranches, hSafe_eq,
    hCont_plus, hInj_plus, hSub_plus, hBdry_plus, hSide_plus, hOpp_plus,
    hCont_safe, hInj_safe, hSub_safe, hDisj_safe,
    hSurf_iff, hSurf_Cstar, hRim_ess, hSign_col⟩
  have hα₁_lt : α₁ < 1 / 2 := lt_trans hα₁₂ hα₂_lt
  have hCard_W11 : ∀ t ∈ W₁₁.tets, (zhTetFinset t).card = 4 := hMan_W11.2.2.1
  have hK1_ne : K₁.tets ≠ [] := hState₁.1.1
  have hInj_ι1 : Set.InjOn ι₁ K₁.carrier := hState₁.2.2.1
  have hImg_ι1 : ∀ w ∈ K₁.carrier, ι₁ w ∈ W₁₁.carrier := by
    intro w hw
    have hmem : ι₁ w ∈ ι₁ '' K₁.carrier := Set.mem_image_of_mem ι₁ hw
    rw [hState₁.2.2.2.1] at hmem
    exact hmem.1
  let X_neg : Finset (Fin M_split.n) := X₀₁.image emb_neg
  let X_pos : Finset (Fin M_split.n) := X₀₁.image emb_pos
  let tris_neg : List (Finset (Fin M_split.n)) :=
    (fc1SurfTris K₁ X₀₁).map (fun f => f.image emb_neg)
  let tris_pos : List (Finset (Fin M_split.n)) :=
    (fc1SurfTris K₁ X₀₁).map (fun f => f.image emb_pos)
  let S_neg_all : Set (Fin M_split.n → ℝ) := surf2Carrier M_split.n tris_neg
  let S_pos_all : Set (Fin M_split.n → ℝ) := surf2Carrier M_split.n tris_pos
  rcases hSplit with ⟨hSplit_man, _, _, _, _, _, hSplit_img_carr, _, _, _, _, _,
    hSplit_inj_out, _, hSplit_tets, _, _⟩
  have hCard_split : ∀ t' ∈ M_split.tets, (zhTetFinset t').card = 4 := hSplit_man.2.2.1
  have hMap_π : ∀ z ∈ M_split.carrier, π_split z ∈ K₁.carrier := by
    intro z hz
    rw [← hSplit_img_carr]
    exact Set.mem_image_of_mem π_split hz
  rcases hGeom with ⟨hGeom_hom, _, _, _, _, _, _, _, hGeom_split, hGeom_shell, hGeom_tet⟩

  
  have hTetCard4 : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 →
      (t.1 ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)) ∧
       t.2.1 ∉ ({t.2.2.1, t.2.2.2} : Finset (Fin n)) ∧
       t.2.2.1 ∉ ({t.2.2.2} : Finset (Fin n))) ∧
      (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
       t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2) := by
    intro n t hcard
    change (insert t.1 ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n))).card = 4 at hcard
    have hc1 : ({t.2.2.2} : Finset (Fin n)).card = 1 := Finset.card_singleton _
    have hc2_le : ({t.2.2.1, t.2.2.2} : Finset (Fin n)).card ≤ 2 := by
      have := Finset.card_insert_le t.2.2.1 ({t.2.2.2} : Finset (Fin n))
      omega
    have hc3_le : ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)).card ≤ 3 := by
      have := Finset.card_insert_le t.2.1 ({t.2.2.1, t.2.2.2} : Finset (Fin n))
      omega
    have hn0 : t.1 ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)) := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at hcard
      omega
    rw [Finset.card_insert_of_notMem hn0] at hcard
    have hc3 : ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)).card = 3 := by omega
    have hn1 : t.2.1 ∉ ({t.2.2.1, t.2.2.2} : Finset (Fin n)) := by
      intro hm
      change (insert t.2.1 ({t.2.2.1, t.2.2.2} : Finset (Fin n))).card = 3 at hc3
      rw [Finset.insert_eq_of_mem hm] at hc3
      omega
    change (insert t.2.1 ({t.2.2.1, t.2.2.2} : Finset (Fin n))).card = 3 at hc3
    rw [Finset.card_insert_of_notMem hn1] at hc3
    have hc2 : ({t.2.2.1, t.2.2.2} : Finset (Fin n)).card = 2 := by omega
    have hn2 : t.2.2.1 ∉ ({t.2.2.2} : Finset (Fin n)) := by
      intro hm
      change (insert t.2.2.1 ({t.2.2.2} : Finset (Fin n))).card = 2 at hc2
      rw [Finset.insert_eq_of_mem hm] at hc2
      omega
    refine ⟨⟨hn0, hn1, hn2⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn0 hn1 hn2
    exact ⟨hn0.1, hn0.2.1, hn0.2.2, hn1.1, hn1.2, hn2⟩

  have hSumTet4 : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 →
      ∀ (f : Fin n → ℝ),
        ∑ i ∈ zhTetFinset t, f i = f t.1 + f t.2.1 + f t.2.2.1 + f t.2.2.2 := by
    intro n t hcard f
    rcases (hTetCard4 t hcard).1 with ⟨hn0, hn1, hn2⟩
    change ∑ i ∈ insert t.1 (insert t.2.1 (insert t.2.2.1 {t.2.2.2})), f i = _
    rw [Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton]
    ring

  have hEvalTetBary : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 →
      ∀ (b : Fin 4 → ℝ),
        zhTetBaryComb n t b t.1 = b 0 ∧
        zhTetBaryComb n t b t.2.1 = b 1 ∧
        zhTetBaryComb n t b t.2.2.1 = b 2 ∧
        zhTetBaryComb n t b t.2.2.2 = b 3 ∧
        (∀ j : Fin n, j ∉ zhTetFinset t → zhTetBaryComb n t b j = 0) := by
    intro n t hcard b
    rcases (hTetCard4 t hcard).2 with ⟨h01, h02, h03, h12, h13, h23⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [zhTetBaryComb, Pi.single_eq_same, Pi.single_eq_of_ne h01,
        Pi.single_eq_of_ne h02, Pi.single_eq_of_ne h03]
    · simp [zhTetBaryComb, Pi.single_eq_of_ne h01.symm, Pi.single_eq_same,
        Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h13]
    · simp [zhTetBaryComb, Pi.single_eq_of_ne h02.symm, Pi.single_eq_of_ne h12.symm,
        Pi.single_eq_same, Pi.single_eq_of_ne h23]
    · simp [zhTetBaryComb, Pi.single_eq_of_ne h03.symm, Pi.single_eq_of_ne h13.symm,
        Pi.single_eq_of_ne h23.symm, Pi.single_eq_same]
    · intro j hj
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [zhTetBaryComb, Pi.single_eq_of_ne hj.1, Pi.single_eq_of_ne hj.2.1,
        Pi.single_eq_of_ne hj.2.2.1, Pi.single_eq_of_ne hj.2.2.2]

  have hSingleMemSimplex : ∀ {n : ℕ} {s : Finset (Fin n)} {u : Fin n},
      u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s u hu
    refine ⟨fun i => ?_, Fintype.sum_pi_single' u (1 : ℝ), fun i hi => ?_⟩
    · by_cases h : i = u <;> simp [h]
    · have hne : i ≠ u := fun h => hi (h ▸ hu)
      simp [hne]

  have hConv2Simplex : ∀ {n : ℕ} {s : Finset (Fin n)} {w₁ w₂ : Fin n → ℝ} {a b : ℝ},
      w₁ ∈ zhSimplexCarrier n s → w₂ ∈ zhSimplexCarrier n s →
      0 ≤ a → 0 ≤ b → a + b = 1 →
      a • w₁ + b • w₂ ∈ zhSimplexCarrier n s := by
    intro n s w₁ w₂ a b hw₁ hw₂ ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw₁.2.1, hw₂.2.1, mul_one, hab]
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁.2.2 i hi, hw₂.2.2 i hi,
        mul_zero, add_zero]

  have hConv4Simplex : ∀ {n : ℕ} {s : Finset (Fin n)} {y₀ y₁ y₂ y₃ : Fin n → ℝ}
      {b₀ b₁ b₂ b₃ : ℝ},
      y₀ ∈ zhSimplexCarrier n s → y₁ ∈ zhSimplexCarrier n s →
      y₂ ∈ zhSimplexCarrier n s → y₃ ∈ zhSimplexCarrier n s →
      0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
      b₀ • y₀ + b₁ • y₁ + b₂ • y₂ + b₃ • y₃ ∈ zhSimplexCarrier n s := by
    intro n s y₀ y₁ y₂ y₃ b₀ b₁ b₂ b₃ hy₀ hy₁ hy₂ hy₃ hb₀ hb₁ hb₂ hb₃ hsum
    refine ⟨fun i => add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg hb₀ (hy₀.1 i)) (mul_nonneg hb₁ (hy₁.1 i)))
        (mul_nonneg hb₂ (hy₂.1 i))) (mul_nonneg hb₃ (hy₃.1 i)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hy₀.2.1, hy₁.2.1, hy₂.2.1, hy₃.2.1, mul_one, hsum]
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hy₀.2.2 i hi, hy₁.2.2 i hi, hy₂.2.2 i hi, hy₃.2.2 i hi, mul_zero, add_zero]

  have hTetBaryMem : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (b : Fin 4 → ℝ),
      (∀ j : Fin 4, 0 ≤ b j) → b 0 + b 1 + b 2 + b 3 = 1 →
      zhTetBaryComb n t b ∈ zhSimplexCarrier n (zhTetFinset t) := by
    intro n t b hb hsum
    exact hConv4Simplex
      (hSingleMemSimplex (by simp [zhTetFinset]))
      (hSingleMemSimplex (by simp [zhTetFinset]))
      (hSingleMemSimplex (by simp [zhTetFinset]))
      (hSingleMemSimplex (by simp [zhTetFinset]))
      (hb 0) (hb 1) (hb 2) (hb 3) hsum

  have hTetBarySelf : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 →
      ∀ w ∈ zhSimplexCarrier n (zhTetFinset t),
        zhTetBaryComb n t ![w t.1, w t.2.1, w t.2.2.1, w t.2.2.2] = w := by
    intro n t hcard w hw
    have hE := hEvalTetBary t hcard ![w t.1, w t.2.1, w t.2.2.1, w t.2.2.2]
    ext j
    by_cases hj : j ∈ zhTetFinset t
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact hE.1
      · exact hE.2.1
      · exact hE.2.2.1
      · exact hE.2.2.2.1
    · rw [hE.2.2.2.2 j hj, hw.2.2 j hj]

  
  have hCard_t0 : (zhTetFinset t₀).card = 4 := hCard_W11 t₀ ht0
  have hReadEmbed : ∀ u : R3, fc1scTetReadout t₀ (zhStdTetEmbed W₁₁.n t₀ u) = u := by
    intro u
    have hE := hEvalTetBary t₀ hCard_t0 ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2]
    change BraidClosure.mkR3 (zhTetBaryComb W₁₁.n t₀ _ t₀.2.1)
      (zhTetBaryComb W₁₁.n t₀ _ t₀.2.2.1) (zhTetBaryComb W₁₁.n t₀ _ t₀.2.2.2) = u
    rw [hE.2.1, hE.2.2.1, hE.2.2.2.1]
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3]

  have hEmbedRead : ∀ y ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀),
      zhStdTetEmbed W₁₁.n t₀ (fc1scTetReadout t₀ y) = y := by
    intro y hy
    have hsum4 : y t₀.1 + y t₀.2.1 + y t₀.2.2.1 + y t₀.2.2.2 = 1 := by
      rw [← hSumTet4 t₀ hCard_t0 y,
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hy.2.2 i hi), hy.2.1]
    have h0_eq : 1 - (fc1scTetReadout t₀ y) 0 - (fc1scTetReadout t₀ y) 1 -
        (fc1scTetReadout t₀ y) 2 = y t₀.1 := by
      change 1 - (BraidClosure.mkR3 (y t₀.2.1) (y t₀.2.2.1) (y t₀.2.2.2)) 0 -
        (BraidClosure.mkR3 (y t₀.2.1) (y t₀.2.2.1) (y t₀.2.2.2)) 1 -
        (BraidClosure.mkR3 (y t₀.2.1) (y t₀.2.2.1) (y t₀.2.2.2)) 2 = y t₀.1
      simp only [BraidClosure.mkR3]
      change 1 - y t₀.2.1 - y t₀.2.2.1 - y t₀.2.2.2 = y t₀.1
      linarith
    have h1_eq : (fc1scTetReadout t₀ y) 0 = y t₀.2.1 := rfl
    have h2_eq : (fc1scTetReadout t₀ y) 1 = y t₀.2.2.1 := rfl
    have h3_eq : (fc1scTetReadout t₀ y) 2 = y t₀.2.2.2 := rfl
    unfold zhStdTetEmbed
    rw [h0_eq, h1_eq, h2_eq, h3_eq]
    exact hTetBarySelf t₀ hCard_t0 y hy

  have hMinPosInT0 : ∀ y ∈ W₁₁.carrier,
      0 < fc1scTetMinCoord t₀ y → y ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
    rintro y ⟨t_y, ht_y, hy_ty⟩ hpos
    unfold fc1scTetMinCoord at hpos
    have hsub : zhTetFinset t₀ ⊆ zhTetFinset t_y := by
      intro v hv
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
      have hv_pos : 0 < y v := by
        rcases hv with rfl | rfl | rfl | rfl
        · exact lt_of_lt_of_le hpos (le_trans (min_le_left _ _) (min_le_left _ _))
        · exact lt_of_lt_of_le hpos (le_trans (min_le_left _ _) (min_le_right _ _))
        · exact lt_of_lt_of_le hpos (le_trans (min_le_right _ _) (min_le_left _ _))
        · exact lt_of_lt_of_le hpos (le_trans (min_le_right _ _) (min_le_right _ _))
      by_contra hnot
      have hzero := hy_ty.2.2 v hnot
      linarith
    have heq : zhTetFinset t₀ = zhTetFinset t_y :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hCard_t0, hCard_W11 t_y ht_y])
    rwa [heq]

  
  have hDisjNotSurf : ∀ (s : Finset (Fin M_split.n)) (z : Fin M_split.n → ℝ),
      Disjoint s (X_neg ∪ X_pos) →
      z ∈ zhSimplexCarrier M_split.n s →
      z ∉ S_neg_all ∪ S_pos_all := by
    intro s z hdisj hz hsurf
    have hex_f : ∃ f' : Finset (Fin M_split.n),
        f' ⊆ X_neg ∪ X_pos ∧ z ∈ simplexCarrier M_split.n f' := by
      rcases hsurf with ⟨f', hf', hzf'⟩ | ⟨f', hf', hzf'⟩
      · rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
        have hf_sub : f ⊆ X₀₁ :=
          (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_of_mem_filter hf))).1
        exact ⟨f.image emb_neg,
           subset_trans (Finset.image_subset_image hf_sub) Finset.subset_union_left, hzf'⟩
      · rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
        have hf_sub : f ⊆ X₀₁ :=
          (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_of_mem_filter hf))).1
        exact ⟨f.image emb_pos,
          subset_trans (Finset.image_subset_image hf_sub) Finset.subset_union_right, hzf'⟩
    rcases hex_f with ⟨f', hf'_sub, hzf'⟩
    have hex_u : ∃ u : Fin M_split.n, z u ≠ 0 := by
      by_contra hall
      have hall' : ∀ u : Fin M_split.n, z u = 0 :=
        fun u => Classical.not_not.mp (fun hzu => hall ⟨u, hzu⟩)
      have hsum0 : ∑ u : Fin M_split.n, z u = 0 := Finset.sum_eq_zero (fun u _ => hall' u)
      linarith [hz.2.1]
    rcases hex_u with ⟨u, hzu⟩
    have hu_s : u ∈ s := by
      by_contra hnot
      exact hzu (hz.2.2 u hnot)
    have hu_f : u ∈ f' := by
      by_contra hnot
      exact hzu (hzf'.2.2 u hnot)
    exact Finset.disjoint_left.mp hdisj hu_s (hf'_sub hu_f)

  let Elig : (Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n) → Prop :=
    fun t' =>
      Disjoint (zhTetFinset t') (X_neg ∪ X_pos) ∧
      ∀ u ∈ zhTetFinset t',
        ι₁ (π_split (Pi.single u 1)) ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀)

  have hMinGeElig : ∀ t' ∈ M_split.tets, ∀ z ∈ zhSimplexCarrier M_split.n (zhTetFinset t'),
      (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ (π_split z)) → Elig t' := by
    intro t' ht' z hz hge
    obtain ⟨t, ht_mem, hπ_img, hXneg_case, hXpos_case⟩ := hSplit_tets t' ht'
    have hπz_t : π_split z ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
      rw [← hπ_img]
      exact Set.mem_image_of_mem π_split hz
    have hInterEmpty : zhTetFinset t ∩ X₀₁ = ∅ := by
      by_contra hne
      have hne' : (zhTetFinset t ∩ X₀₁).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hlt := hSurfMin t ht_mem hne' (π_split z) hπz_t
      linarith
    have hDisj_neg : Disjoint (zhTetFinset t') X_neg := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      rcases hXneg_case with h0 | h1
      · exact h0
      · rw [h1, hInterEmpty, Finset.image_empty]
    have hDisj_pos : Disjoint (zhTetFinset t') X_pos := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      rcases hXpos_case with h0 | h1
      · exact h0
      · rw [h1, hInterEmpty, Finset.image_empty]
    refine ⟨Finset.disjoint_union_right.mpr ⟨hDisj_neg, hDisj_pos⟩, ?_⟩
    intro u hu
    have hw_u_t : π_split (Pi.single u 1) ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
      rw [← hπ_img]
      exact Set.mem_image_of_mem π_split (hSingleMemSimplex hu)
    let w_u : Fin K₁.n → ℝ := π_split (Pi.single u 1)
    let m : Fin K₁.n → ℝ := (1 / 2 : ℝ) • (π_split z) + (1 / 2 : ℝ) • w_u
    have hm_t : m ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
      hConv2Simplex hπz_t hw_u_t (by norm_num) (by norm_num) (by norm_num)
    have hι_z_W : ι₁ (π_split z) ∈ W₁₁.carrier := hImg_ι1 _ ⟨t, ht_mem, hπz_t⟩
    have hι_wu_W : ι₁ w_u ∈ W₁₁.carrier := hImg_ι1 _ ⟨t, ht_mem, hw_u_t⟩
    have hι_m_W : ι₁ m ∈ W₁₁.carrier := hImg_ι1 _ ⟨t, ht_mem, hm_t⟩
    rcases hι_z_W with ⟨_, _, hι_z_simp⟩
    rcases hι_wu_W with ⟨_, _, hι_wu_simp⟩
    have hι_m_eq : ι₁ m = (1 / 2 : ℝ) • ι₁ (π_split z) + (1 / 2 : ℝ) • ι₁ w_u := by
      simp only [m, map_add, map_smul]
    have hMin_m_pos : 0 < fc1scTetMinCoord t₀ (ι₁ m) := by
      have hpos_thr : 0 < (1 - α₂) / 4 := by linarith
      have hpos_z : 0 < fc1scTetMinCoord t₀ (ι₁ (π_split z)) := lt_of_lt_of_le hpos_thr hge
      unfold fc1scTetMinCoord at hpos_z ⊢
      have h_coord : ∀ v : Fin W₁₁.n, 0 < ι₁ (π_split z) v → 0 < ι₁ m v := by
        intro v hv
        have h0 := hι_wu_simp.1 v
        rw [hι_m_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      exact lt_min
        (lt_min
          (h_coord _ (lt_of_lt_of_le hpos_z (le_trans (min_le_left _ _) (min_le_left _ _))))
          (h_coord _ (lt_of_lt_of_le hpos_z (le_trans (min_le_left _ _) (min_le_right _ _)))))
        (lt_min
          (h_coord _ (lt_of_lt_of_le hpos_z (le_trans (min_le_right _ _) (min_le_left _ _))))
          (h_coord _ (lt_of_lt_of_le hpos_z (le_trans (min_le_right _ _) (min_le_right _ _)))))
    have hι_m_t0 : ι₁ m ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) :=
      hMinPosInT0 (ι₁ m) hι_m_W hMin_m_pos
    refine ⟨hι_wu_simp.1, hι_wu_simp.2.1, ?_⟩
    intro i hi
    have hm0 : ι₁ m i = 0 := hι_m_t0.2.2 i hi
    rw [hι_m_eq] at hm0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm0
    linarith [hι_z_simp.1 i, hι_wu_simp.1 i]

  let P_read : Fin M_split.n → R3 := fun u => fc1scTetReadout t₀ (ι₁ (π_split (Pi.single u 1)))
  let rawTetOf : (Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n) → Tet3 :=
    fun t' => (P_read t'.1, P_read t'.2.1, P_read t'.2.2.1, P_read t'.2.2.2)
  let posTetOf : (Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n) → Tet3 :=
    fun t' =>
      let T := rawTetOf t'
      if 0 < tetDet T then T else (T.1, T.2.1, T.2.2.2, T.2.2.1)
  let posSplitTetOf : (Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n) →
      (Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n) :=
    fun t' =>
      if 0 < tetDet (rawTetOf t') then t' else (t'.1, t'.2.1, t'.2.2.2, t'.2.2.1)
  let liftLinOf : (Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n) →
      (R3 →ₗ[ℝ] (Fin M_split.n → ℝ)) :=
    fun t' =>
      let T_pos := posTetOf t'
      let tp := posSplitTetOf t'
      let e0 : Fin M_split.n → ℝ := Pi.single tp.1 1
      let e1 : Fin M_split.n → ℝ := Pi.single tp.2.1 1
      let e2 : Fin M_split.n → ℝ := Pi.single tp.2.2.1 1
      let e3 : Fin M_split.n → ℝ := Pi.single tp.2.2.2 1
      { toFun := fun x =>
          (inner ℝ (tetNormal1 T_pos) x / tetDet T_pos) • (e1 - e0) +
          (inner ℝ (tetNormal2 T_pos) x / tetDet T_pos) • (e2 - e0) +
          (inner ℝ (tetNormal3 T_pos) x / tetDet T_pos) • (e3 - e0)
        map_add' := fun x y => by
          simp only [inner_add_right, add_div, add_smul]
          abel
        map_smul' := fun r x => by
          simp only [inner_smul_right, RingHom.id_apply, mul_div_assoc, mul_smul, smul_add] }
  let liftAffOf : (Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n) →
      (R3 →ᵃ[ℝ] (Fin M_split.n → ℝ)) :=
    fun t' =>
      let L_lin := liftLinOf t'
      let tp := posSplitTetOf t'
      L_lin.toAffineMap + AffineMap.const ℝ R3 (Pi.single tp.1 1 - L_lin (posTetOf t').1)

  let targets : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin M_split.n → ℝ))) :=
    M_split.tets.filterMap (fun t' =>
      @dite _ (Elig t') (Classical.propDecidable _)
        (fun _ => some (tetCell (posTetOf t'), liftAffOf t'))
        (fun _ => none))

  have hEligSpec : ∀ t' ∈ M_split.tets, Elig t' →
      (∀ z ∈ zhSimplexCarrier M_split.n (zhTetFinset t'),
        fc1scTetReadout t₀ (ι₁ (π_split z)) ∈ polyCellSet (tetCell (posTetOf t'))) ∧
      (∀ x ∈ polyCellSet (tetCell (posTetOf t')),
        liftAffOf t' x ∈ M_split.carrier \ (S_neg_all ∪ S_pos_all) ∧
        ι₁ (π_split (liftAffOf t' x)) = zhStdTetEmbed W₁₁.n t₀ x) := by
    intro t' ht' hElig
    have hcard_t' : (zhTetFinset t').card = 4 := hCard_split t' ht'
    have hBaryMap : ∀ (q : Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n)
        (b : Fin 4 → ℝ),
        zhTetFinset q = zhTetFinset t' →
        (∀ j : Fin 4, 0 ≤ b j) → b 0 + b 1 + b 2 + b 3 = 1 →
        ι₁ (π_split (zhTetBaryComb M_split.n q b)) ∈
            zhSimplexCarrier W₁₁.n (zhTetFinset t₀) ∧
          fc1scTetReadout t₀ (ι₁ (π_split (zhTetBaryComb M_split.n q b))) =
            b 0 • P_read q.1 + b 1 • P_read q.2.1 + b 2 • P_read q.2.2.1 + b 3 • P_read q.2.2.2 := by
      intro q b hq_set hb hsum
      have hq0 : q.1 ∈ zhTetFinset t' := hq_set ▸ (by simp [zhTetFinset])
      have hq1 : q.2.1 ∈ zhTetFinset t' := hq_set ▸ (by simp [zhTetFinset])
      have hq2 : q.2.2.1 ∈ zhTetFinset t' := hq_set ▸ (by simp [zhTetFinset])
      have hq3 : q.2.2.2 ∈ zhTetFinset t' := hq_set ▸ (by simp [zhTetFinset])
      have hexp : ι₁ (π_split (zhTetBaryComb M_split.n q b)) =
          b 0 • ι₁ (π_split (Pi.single q.1 1)) +
          b 1 • ι₁ (π_split (Pi.single q.2.1 1)) +
          b 2 • ι₁ (π_split (Pi.single q.2.2.1 1)) +
          b 3 • ι₁ (π_split (Pi.single q.2.2.2 1)) := by
        simp only [zhTetBaryComb, map_add, map_smul]
      rw [hexp]
      refine ⟨hConv4Simplex (hElig.2 q.1 hq0) (hElig.2 q.2.1 hq1)
          (hElig.2 q.2.2.1 hq2) (hElig.2 q.2.2.2 hq3) (hb 0) (hb 1) (hb 2) (hb 3) hsum, ?_⟩
      simp only [map_add, map_smul, P_read]
    have hInjSimp : Set.InjOn
        (fun b : Fin 4 → ℝ =>
          b 0 • (rawTetOf t').1 + b 1 • (rawTetOf t').2.1 +
          b 2 • (rawTetOf t').2.2.1 + b 3 • (rawTetOf t').2.2.2)
        {b : Fin 4 → ℝ | (∀ j : Fin 4, 0 ≤ b j) ∧ ∑ j : Fin 4, b j = 1} := by
      intro b₁ hb₁ b₂ hb₂ heq_P
      have hsum₁ : b₁ 0 + b₁ 1 + b₁ 2 + b₁ 3 = 1 := by
        simpa only [Fin.sum_univ_four] using hb₁.2
      have hsum₂ : b₂ 0 + b₂ 1 + b₂ 2 + b₂ 3 = 1 := by
        simpa only [Fin.sum_univ_four] using hb₂.2
      let z₁ := zhTetBaryComb M_split.n t' b₁
      let z₂ := zhTetBaryComb M_split.n t' b₂
      have hz₁_mem : z₁ ∈ zhSimplexCarrier M_split.n (zhTetFinset t') :=
        hTetBaryMem t' b₁ hb₁.1 hsum₁
      have hz₂_mem : z₂ ∈ zhSimplexCarrier M_split.n (zhTetFinset t') :=
        hTetBaryMem t' b₂ hb₂.1 hsum₂
      have hM₁ := hBaryMap t' b₁ rfl hb₁.1 hsum₁
      have hM₂ := hBaryMap t' b₂ rfl hb₂.1 hsum₂
      have hReadEq : fc1scTetReadout t₀ (ι₁ (π_split z₁)) =
          fc1scTetReadout t₀ (ι₁ (π_split z₂)) := by
        dsimp only [z₁, z₂]
        rw [hM₁.2, hM₂.2]
        exact heq_P
      have hιEq : ι₁ (π_split z₁) = ι₁ (π_split z₂) := by
        rw [← hEmbedRead _ hM₁.1, ← hEmbedRead _ hM₂.1, hReadEq]
      have hπEq : π_split z₁ = π_split z₂ :=
        hInj_ι1 (hMap_π z₁ ⟨t', ht', hz₁_mem⟩) (hMap_π z₂ ⟨t', ht', hz₂_mem⟩) hιEq
      have hzEq : z₁ = z₂ :=
        hSplit_inj_out
          ⟨⟨t', ht', hz₁_mem⟩, hDisjNotSurf _ z₁ hElig.1 hz₁_mem⟩
          ⟨⟨t', ht', hz₂_mem⟩, hDisjNotSurf _ z₂ hElig.1 hz₂_mem⟩
          hπEq
      have hE₁ := hEvalTetBary t' hcard_t' b₁
      have hE₂ := hEvalTetBary t' hcard_t' b₂
      ext j
      fin_cases j
      · calc b₁ 0 = z₁ t'.1 := hE₁.1.symm
          _ = z₂ t'.1 := congrFun hzEq t'.1
          _ = b₂ 0 := hE₂.1
      · calc b₁ 1 = z₁ t'.2.1 := hE₁.2.1.symm
          _ = z₂ t'.2.1 := congrFun hzEq t'.2.1
          _ = b₂ 1 := hE₂.2.1
      · calc b₁ 2 = z₁ t'.2.2.1 := hE₁.2.2.1.symm
          _ = z₂ t'.2.2.1 := congrFun hzEq t'.2.2.1
          _ = b₂ 2 := hE₂.2.2.1
      · calc b₁ 3 = z₁ t'.2.2.2 := hE₁.2.2.2.1.symm
          _ = z₂ t'.2.2.2 := congrFun hzEq t'.2.2.2
          _ = b₂ 3 := hE₂.2.2.2.1
    obtain ⟨_, _, hTetFwd, hTetInv⟩ := hGeom_tet (rawTetOf t') hInjSimp
    constructor
    · intro z hz
      let b : Fin 4 → ℝ := ![z t'.1, z t'.2.1, z t'.2.2.1, z t'.2.2.2]
      have hb_nonneg : ∀ j : Fin 4, 0 ≤ b j := by
        intro j; fin_cases j <;> exact hz.1 _
      have hb_sum4 : b 0 + b 1 + b 2 + b 3 = 1 := by
        change z t'.1 + z t'.2.1 + z t'.2.2.1 + z t'.2.2.2 = 1
        rw [← hSumTet4 t' hcard_t' z,
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz.2.2 i hi), hz.2.1]
      have hb_sum : ∑ j : Fin 4, b j = 1 := by
        simpa only [Fin.sum_univ_four] using hb_sum4
      have hz_eq : zhTetBaryComb M_split.n t' b = z := hTetBarySelf t' hcard_t' z hz
      rw [← hz_eq, (hBaryMap t' b rfl hb_nonneg hb_sum4).2]
      exact hTetFwd b hb_nonneg hb_sum
    · intro x hx
      obtain ⟨hb0, hb1, hb2, hb3, hbsum, hx_rec⟩ := hTetInv x hx
      let T_pos := posTetOf t'
      let tp := posSplitTetOf t'
      let b_x : Fin 4 → ℝ := ![tetBary0 T_pos x, tetBary1 T_pos x, tetBary2 T_pos x, tetBary3 T_pos x]
      have htp_set : zhTetFinset tp = zhTetFinset t' := by
        dsimp only [tp, posSplitTetOf]
        split_ifs with hdet
        · rfl
        · ext u; simp [zhTetFinset]; tauto
      have htp_P : (P_read tp.1, P_read tp.2.1, P_read tp.2.2.1, P_read tp.2.2.2) = T_pos := by
        dsimp only [tp, posSplitTetOf, T_pos, posTetOf, rawTetOf]
        split_ifs <;> rfl
      have hLiftEq : liftAffOf t' x = zhTetBaryComb M_split.n tp b_x := by
        ext j
        let e0_tp : Fin M_split.n → ℝ := Pi.single tp.1 1
        let e1_tp : Fin M_split.n → ℝ := Pi.single tp.2.1 1
        let e2_tp : Fin M_split.n → ℝ := Pi.single tp.2.2.1 1
        let e3_tp : Fin M_split.n → ℝ := Pi.single tp.2.2.2 1
        change (liftLinOf t') x j + (e0_tp j - (liftLinOf t') T_pos.1 j) =
          zhTetBaryComb M_split.n tp b_x j
        have hsub : (liftLinOf t') x j - (liftLinOf t') T_pos.1 j =
            (liftLinOf t') (x - T_pos.1) j := by
          rw [map_sub, Pi.sub_apply]
        have hlin_sub : (liftLinOf t') x j + (e0_tp j - (liftLinOf t') T_pos.1 j) =
            (liftLinOf t') (x - T_pos.1) j + e0_tp j := by linarith
        have hlin_eval : (liftLinOf t') (x - T_pos.1) j =
            tetBary1 T_pos x * (e1_tp j - e0_tp j) +
            tetBary2 T_pos x * (e2_tp j - e0_tp j) +
            tetBary3 T_pos x * (e3_tp j - e0_tp j) := rfl
        have hrhs_eval : zhTetBaryComb M_split.n tp b_x j =
            (1 - tetBary1 T_pos x - tetBary2 T_pos x - tetBary3 T_pos x) * e0_tp j +
            tetBary1 T_pos x * e1_tp j +
            tetBary2 T_pos x * e2_tp j +
            tetBary3 T_pos x * e3_tp j := rfl
        rw [hlin_sub, hlin_eval, hrhs_eval]
        ring
      have hbx_nonneg : ∀ j : Fin 4, 0 ≤ b_x j := by
        intro j; fin_cases j
        · exact hb0
        · exact hb1
        · exact hb2
        · exact hb3
      have hMem_tp : liftAffOf t' x ∈ zhSimplexCarrier M_split.n (zhTetFinset t') := by
        rw [hLiftEq, ← htp_set]
        exact hTetBaryMem tp b_x hbx_nonneg hbsum
      refine ⟨⟨⟨t', ht', hMem_tp⟩, hDisjNotSurf _ _ hElig.1 hMem_tp⟩, ?_⟩
      have hM_tp := hBaryMap tp b_x htp_set hbx_nonneg hbsum
      rw [hLiftEq]
      have hRead_x : fc1scTetReadout t₀ (ι₁ (π_split (zhTetBaryComb M_split.n tp b_x))) = x := by
        rw [hM_tp.2]
        have hP0 : P_read tp.1 = T_pos.1 := congrArg Prod.fst htp_P
        have hP1 : P_read tp.2.1 = T_pos.2.1 := congrArg (fun p => p.2.1) htp_P
        have hP2 : P_read tp.2.2.1 = T_pos.2.2.1 := congrArg (fun p => p.2.2.1) htp_P
        have hP3 : P_read tp.2.2.2 = T_pos.2.2.2 := congrArg (fun p => p.2.2.2) htp_P
        rw [hP0, hP1, hP2, hP3]
        exact hx_rec.symm
      rw [← hEmbedRead _ hM_tp.1, hRead_x]

  have hPointwisePlus : ∀ q ∈ closedCube3 1,
      let y := ι₁ (π_split (E_Δ q))
      (fc1scTetMinCoord t₀ y ≤ (1 - α₂) / 4 → E_plus q = E_Δ q) ∧
      ((1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y →
        (∃ CL ∈ targets,
          fc1scPrefixShellPush α₁ α₂ (fc1scTetReadout t₀ y) ∈ polyCellSet CL.1) ∧
        (∀ CL ∈ targets,
          fc1scPrefixShellPush α₁ α₂ (fc1scTetReadout t₀ y) ∈ polyCellSet CL.1 →
          E_plus q = CL.2 (fc1scPrefixShellPush α₁ α₂ (fc1scTetReadout t₀ y)))) := by
    intro q hq
    refine ⟨fun hle => ((hBranches q hq).1 hle).1, fun hge => ?_⟩
    obtain ⟨_, hEmb_safe, hMin_safe⟩ := (hBranches q hq).2 hge
    let u' : R3 := fc1scPrefixShellPush α₁ α₂ (fc1scTetReadout t₀ (ι₁ (π_split (E_Δ q))))
    have hSafe_q : E_safe q = π_split (E_plus q) := hSafe_eq q hq
    have hPlus_carr : E_plus q ∈ M_split.carrier :=
      hSub_plus (Set.mem_image_of_mem E_plus hq)
    rcases hPlus_carr with ⟨t'_q, ht'_q, hPlus_tq⟩
    have hMin_plus : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ (π_split (E_plus q))) := by
      rwa [← hSafe_q]
    have hElig_q : Elig t'_q := hMinGeElig t'_q ht'_q (E_plus q) hPlus_tq hMin_plus
    have hCL_mem : (tetCell (posTetOf t'_q), liftAffOf t'_q) ∈ targets := by
      refine List.mem_filterMap.mpr ⟨t'_q, ht'_q, ?_⟩
      simp only [hElig_q, ↓reduceDIte]
    have hu'_eq : fc1scTetReadout t₀ (ι₁ (π_split (E_plus q))) = u' := by
      rw [← hSafe_q, hEmb_safe, hReadEmbed u']
    have hu'_in : u' ∈ polyCellSet (tetCell (posTetOf t'_q)) := by
      rw [← hu'_eq]
      exact (hEligSpec t'_q ht'_q hElig_q).1 (E_plus q) hPlus_tq
    refine ⟨⟨(tetCell (posTetOf t'_q), liftAffOf t'_q), hCL_mem, hu'_in⟩, ?_⟩
    intro CL hCL hu'_CL
    rcases List.mem_filterMap.mp hCL with ⟨t', ht', hopt⟩
    split_ifs at hopt with hElig
    injection hopt with hCL_eq
    subst hCL_eq
    obtain ⟨hLift_out, hLift_emb⟩ := (hEligSpec t' ht' hElig).2 u' hu'_CL
    have hPlus_out : E_plus q ∈ M_split.carrier \ (S_neg_all ∪ S_pos_all) :=
      ⟨⟨t'_q, ht'_q, hPlus_tq⟩, hDisjNotSurf _ _ hElig_q.1 hPlus_tq⟩
    have hι_eq : ι₁ (π_split (E_plus q)) = ι₁ (π_split (liftAffOf t' u')) := by
      rw [← hSafe_q, hEmb_safe, hLift_emb]
    have hπ_eq : π_split (E_plus q) = π_split (liftAffOf t' u') :=
      hInj_ι1 (hMap_π _ hPlus_out.1) (hMap_π _ hLift_out.1) hι_eq
    exact hSplit_inj_out hPlus_out hLift_out hπ_eq

  
  have hSinglePart : ∀ H : PolyCell3,
      (interior (polyCellSet H)).Nonempty → IsPolyCellPartition (polyCellSet H) [H] := by
    intro H hne
    refine ⟨?_, ?_, ?_⟩
    · intro H' hH'
      rcases List.mem_singleton.mp hH' with rfl
      exact hne
    · intro i j hij
      exfalso
      apply hij
      ext
      have hi := i.isLt
      have hj := j.isLt
      simp only [List.length_singleton] at hi hj
      omega
    · ext x
      simp

  have hRefinePart : ∀ {X : Set R3} {cells : List PolyCell3} {P : PolyCell3 → Prop},
      IsPolyCellPartition X cells →
      (∀ H ∈ cells, ∃ sub : List PolyCell3,
        IsPolyCellPartition (polyCellSet H) sub ∧ ∀ H' ∈ sub, P H') →
      ∃ cells' : List PolyCell3,
        IsPolyCellPartition X cells' ∧
        (∀ H' ∈ cells', ∃ H ∈ cells, polyCellSet H' ⊆ polyCellSet H) ∧
        (∀ H' ∈ cells', P H') := by
    intro X cells P
    induction cells generalizing X with
    | nil =>
      intro hP _
      exact ⟨[], hP, by simp, by simp⟩
    | cons H₀ rest ih =>
      intro hP hSub
      obtain ⟨L₁, hP₁, hLP₁⟩ := hSub H₀ (by simp)
      let X_rest : Set R3 := {x : R3 | ∃ H ∈ rest, x ∈ polyCellSet H}
      have hP_rest : IsPolyCellPartition X_rest rest := by
        refine ⟨fun H hH => hP.1 H (List.mem_cons_of_mem H₀ hH), ?_, rfl⟩
        intro i j hij
        let i' : Fin (H₀ :: rest).length := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        let j' : Fin (H₀ :: rest).length := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        have hij' : i' ≠ j' := by
          intro heq
          apply hij
          ext
          have := Fin.ext_iff.mp heq
          dsimp only [i', j'] at this
          omega
        have hd := hP.2.1 i' j' hij'
        dsimp only [i', j'] at hd
        simpa only [Fin.getElem_fin, List.getElem_cons_succ] using hd
      have hDisj₀ : ∀ H ∈ rest,
          Disjoint (interior (polyCellSet H₀)) (interior (polyCellSet H)) := by
        intro H hH
        rcases List.mem_iff_getElem.mp hH with ⟨k, hk, rfl⟩
        let i0 : Fin (H₀ :: rest).length := ⟨0, Nat.zero_lt_succ _⟩
        let ik : Fin (H₀ :: rest).length := ⟨k + 1, Nat.succ_lt_succ hk⟩
        have hne0 : i0 ≠ ik := by
          intro heq
          have := Fin.ext_iff.mp heq
          dsimp only [i0, ik] at this
          omega
        have hd := hP.2.1 i0 ik hne0
        dsimp only [i0, ik] at hd
        simpa only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] using hd
      obtain ⟨L₂, hP₂, hSub₂, hLP₂⟩ :=
        ih hP_rest (fun H hH => hSub H (List.mem_cons_of_mem H₀ hH))
      have hSub₁ : ∀ H' ∈ L₁, polyCellSet H' ⊆ polyCellSet H₀ := by
        intro H' hH' x hx
        rw [hP₁.2.2]
        exact ⟨H', hH', hx⟩
      refine ⟨L₁ ++ L₂, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro H' hH'
        rcases List.mem_append.mp hH' with h1 | h2
        · exact hP₁.1 H' h1
        · exact hP₂.1 H' h2
      · intro a b hab
        have ha_tot : a.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using a.isLt
        have hb_tot : b.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using b.isLt
        change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[a.val]'a.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[b.val]'b.isLt)))
        by_cases ha : a.val < L₁.length <;> by_cases hb : b.val < L₁.length
        · rw [List.getElem_append_left ha, List.getElem_append_left hb]
          have hab' : (⟨a.val, ha⟩ : Fin L₁.length) ≠ ⟨b.val, hb⟩ := by
            intro h
            apply hab
            ext
            exact congrArg (@Fin.val L₁.length) h
          exact hP₁.2.1 ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab'
        · have hb_ge : L₁.length ≤ b.val := Nat.le_of_not_lt hb
          have hb_lt : b.val - L₁.length < L₂.length := by omega
          rw [List.getElem_append_left ha, List.getElem_append_right hb_ge]
          have hmem1 : L₁[a.val]'ha ∈ L₁ := List.getElem_mem ha
          have hmem2 : L₂[b.val - L₁.length]'hb_lt ∈ L₂ := List.getElem_mem hb_lt
          obtain ⟨H, hH_rest, hsubH⟩ := hSub₂ _ hmem2
          exact (hDisj₀ H hH_rest).mono (interior_mono (hSub₁ _ hmem1)) (interior_mono hsubH)
        · have ha_ge : L₁.length ≤ a.val := Nat.le_of_not_lt ha
          have ha_lt : a.val - L₁.length < L₂.length := by omega
          rw [List.getElem_append_right ha_ge, List.getElem_append_left hb]
          have hmem1 : L₁[b.val]'hb ∈ L₁ := List.getElem_mem hb
          have hmem2 : L₂[a.val - L₁.length]'ha_lt ∈ L₂ := List.getElem_mem ha_lt
          obtain ⟨H, hH_rest, hsubH⟩ := hSub₂ _ hmem2
          exact ((hDisj₀ H hH_rest).mono
            (interior_mono (hSub₁ _ hmem1)) (interior_mono hsubH)).symm
        · have ha_ge : L₁.length ≤ a.val := Nat.le_of_not_lt ha
          have hb_ge : L₁.length ≤ b.val := Nat.le_of_not_lt hb
          have ha_lt : a.val - L₁.length < L₂.length := by omega
          have hb_lt : b.val - L₁.length < L₂.length := by omega
          rw [List.getElem_append_right ha_ge, List.getElem_append_right hb_ge]
          have hab' : (⟨a.val - L₁.length, ha_lt⟩ : Fin L₂.length) ≠ ⟨b.val - L₁.length, hb_lt⟩ := by
            intro h
            apply hab
            ext
            have hv := congrArg Fin.val h
            dsimp only at hv
            omega
          exact hP₂.2.1 ⟨a.val - L₁.length, ha_lt⟩ ⟨b.val - L₁.length, hb_lt⟩ hab'
      · ext x
        rw [hP.2.2]
        simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_append, exists_eq_or_imp]
        constructor
        · rintro (hx0 | hx_rest)
          · rw [hP₁.2.2] at hx0
            rcases hx0 with ⟨H', hH', hxH'⟩
            exact ⟨H', Or.inl hH', hxH'⟩
          · change x ∈ X_rest at hx_rest
            rw [hP₂.2.2] at hx_rest
            rcases hx_rest with ⟨H', hH', hxH'⟩
            exact ⟨H', Or.inr hH', hxH'⟩
        · rintro ⟨H', hH' | hH', hxH'⟩
          · left
            rw [hP₁.2.2]
            exact ⟨H', hH', hxH'⟩
          · right
            change x ∈ X_rest
            rw [hP₂.2.2]
            exact ⟨H', hH', hxH'⟩
      · intro H' hH'
        rcases List.mem_append.mp hH' with h1 | h2
        · exact ⟨H₀, by simp, hSub₁ H' h1⟩
        · obtain ⟨H, hH_rest, hsubH⟩ := hSub₂ H' h2
          exact ⟨H, List.mem_cons_of_mem H₀ hH_rest, hsubH⟩
      · intro H' hH'
        rcases List.mem_append.mp hH' with h1 | h2
        · exact hLP₁ H' h1
        · exact hLP₂ H' h2

  have hBallLineMap : ∀ {H : PolyCell3} {q₀ : R3} (q : R3),
      q₀ ∈ interior (polyCellSet H) →
      ∃ (q_minus : R3) (β : ℝ),
        q_minus ∈ polyCellSet H ∧
        0 < β ∧ β < 1 ∧
        AffineMap.lineMap q_minus q β = q₀ := by
    intro H q₀ q hq₀
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior q₀ hq₀
    let d : ℝ := ‖q - q₀‖
    have hd_nonneg : 0 ≤ d := norm_nonneg _
    have hden_pos : 0 < 2 * (d + 1) := by linarith
    let δ : ℝ := r / (2 * (d + 1))
    have hδ_pos : 0 < δ := div_pos hr_pos hden_pos
    let q_minus : R3 := q₀ - δ • (q - q₀)
    have hqm_ball : q_minus ∈ Metric.ball q₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : q_minus - q₀ = -(δ • (q - q₀)) := by
        dsimp only [q_minus]; abel
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
      have hmul : δ * (2 * (d + 1)) = r := div_mul_cancel₀ r (ne_of_gt hden_pos)
      have hlt_d : d < 2 * (d + 1) := by linarith
      calc δ * ‖q - q₀‖ = δ * d := rfl
        _ < δ * (2 * (d + 1)) := mul_lt_mul_of_pos_left hlt_d hδ_pos
        _ = r := hmul
    have hqm_mem : q_minus ∈ polyCellSet H := interior_subset (hr_ball hqm_ball)
    let β : ℝ := δ / (1 + δ)
    have h1δ_pos : 0 < 1 + δ := by linarith
    have hβ_pos : 0 < β := div_pos hδ_pos h1δ_pos
    have hβ_lt1 : β < 1 := (div_lt_one h1δ_pos).mpr (by linarith)
    have hβδ : (1 - β) * δ = β := by
      dsimp only [β]
      field_simp
      ring
    refine ⟨q_minus, β, hqm_mem, hβ_pos, hβ_lt1, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    dsimp only [q_minus]
    rw [smul_sub, ← mul_smul, hβδ, smul_sub]
    calc (1 - β) • q₀ - (β • q - β • q₀) + β • q
        = (1 - β) • q₀ + β • q₀ := by abel
      _ = ((1 - β) + β) • q₀ := (add_smul _ _ _).symm
      _ = q₀ := by simp

  let e_x : R3 := BraidClosure.mkR3 1 0 0
  let e_y : R3 := BraidClosure.mkR3 0 1 0
  let e_z : R3 := BraidClosure.mkR3 0 0 1
  have hR3Basis : ∀ q : R3, q = q 0 • e_x + q 1 • e_y + q 2 • e_z := by
    intro q
    ext i
    fin_cases i <;> simp [e_x, e_y, e_z, BraidClosure.mkR3]

  obtain ⟨_, cells_Δ, hPart_Δ, hAff_Δ⟩ := hPA_Δ
  have hSubdivAll : ∃ cells_E : List PolyCell3,
      IsPolyCellPartition (closedCube3 1) cells_E ∧
      (∀ H ∈ cells_E, ∃ H₀ ∈ cells_Δ, polyCellSet H ⊆ polyCellSet H₀) ∧
      (∀ H ∈ cells_E, ∃ A'_H : R3 →ᵃ[ℝ] (Fin M_split.n → ℝ),
        Set.EqOn E_plus A'_H (polyCellSet H)) := by
    refine hRefinePart hPart_Δ ?_
    intro H₀ hH₀
    have hH₀_cube : polyCellSet H₀ ⊆ closedCube3 1 := by
      intro q hq
      rw [hPart_Δ.2.2]
      exact ⟨H₀, hH₀, hq⟩
    obtain ⟨A₀, hEq_A₀⟩ := hAff_Δ H₀ hH₀
    let Y₀ : R3 →ᵃ[ℝ] (Fin W₁₁.n → ℝ) := (ι₁.comp π_split).toAffineMap.comp A₀
    have hY₀_eq : ∀ q ∈ polyCellSet H₀, Y₀ q = ι₁ (π_split (E_Δ q)) := by
      intro q hq
      change ι₁ (π_split (A₀ q)) = ι₁ (π_split (E_Δ q))
      rw [hEq_A₀ hq]
    let planeOfV : Fin W₁₁.n → R3 × ℝ := fun v =>
      (BraidClosure.mkR3 (Y₀.linear e_x v) (Y₀.linear e_y v) (Y₀.linear e_z v),
       (1 - α₂) / 4 - Y₀ 0 v)
    have hPlaneEval : ∀ (v : Fin W₁₁.n) (q : R3),
        inner ℝ (planeOfV v).1 q = Y₀ q v - Y₀ 0 v := by
      intro v q
      have hYq : Y₀ q = Y₀.linear q + Y₀ 0 := by
        have h := AffineMap.map_vadd Y₀ (0 : R3) q
        simpa only [vadd_eq_add, add_zero] using h
      have hLin_q : Y₀.linear q v =
          q 0 * Y₀.linear e_x v + q 1 * Y₀.linear e_y v + q 2 * Y₀.linear e_z v := by
        conv_lhs => rw [hR3Basis q]
        simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp only [planeOfV]
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [BraidClosure.mkR3]
      change q 0 * Y₀.linear e_x v + q 1 * Y₀.linear e_y v + q 2 * Y₀.linear e_z v = _
      rw [← hLin_q, hYq, Pi.add_apply]
      ring
    let stageAPlanes : List (R3 × ℝ) := [t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2].map planeOfV
    obtain ⟨hPart_A, hSub_A, hSide_A⟩ :=
      hGeom_split (polyCellSet H₀) [H₀] stageAPlanes (hSinglePart H₀ (hPart_Δ.1 H₀ hH₀))
    have hStep_A : ∀ H₂ ∈ ocSplitPolyCellsMany stageAPlanes [H₀],
        ∃ sub : List PolyCell3,
          IsPolyCellPartition (polyCellSet H₂) sub ∧
          ∀ H' ∈ sub, ∃ A'_H : R3 →ᵃ[ℝ] (Fin M_split.n → ℝ),
            Set.EqOn E_plus A'_H (polyCellSet H') := by
      intro H₂ hH₂
      have hH₂_sub₀ : polyCellSet H₂ ⊆ polyCellSet H₀ := by
        obtain ⟨H_in, hH_in, hsub⟩ := hSub_A H₂ hH₂
        rcases List.mem_singleton.mp hH_in with rfl
        exact hsub
      by_cases hOut : ∃ v ∈ ([t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2] : List (Fin W₁₁.n)),
          ∀ q ∈ polyCellSet H₂, Y₀ q v ≤ (1 - α₂) / 4
      · refine ⟨[H₂], hSinglePart H₂ (hPart_A.1 H₂ hH₂), ?_⟩
        intro H' hH'
        rcases List.mem_singleton.mp hH' with rfl
        rcases hOut with ⟨v, hv_list, hv_le⟩
        refine ⟨A₀, fun q hq => ?_⟩
        have hq₀ : q ∈ polyCellSet H₀ := hH₂_sub₀ hq
        have hq_cube : q ∈ closedCube3 1 := hH₀_cube hq₀
        have hMin_le : fc1scTetMinCoord t₀ (ι₁ (π_split (E_Δ q))) ≤ (1 - α₂) / 4 := by
          rw [← hY₀_eq q hq₀]
          unfold fc1scTetMinCoord
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv_list
          rcases hv_list with rfl | rfl | rfl | rfl
          · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (hv_le q hq)
          · exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (hv_le q hq)
          · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (hv_le q hq)
          · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (hv_le q hq)
        rw [(hPointwisePlus q hq_cube).1 hMin_le, hEq_A₀ hq₀]
      · have hAllGe : ∀ v ∈ ([t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2] : List (Fin W₁₁.n)),
            ∀ q ∈ polyCellSet H₂, (1 - α₂) / 4 ≤ Y₀ q v := by
          intro v hv
          have hp_mem : planeOfV v ∈ stageAPlanes := List.mem_map.mpr ⟨v, hv, rfl⟩
          rcases hSide_A H₂ hH₂ (planeOfV v) hp_mem with hle_p | hge_p
          · exfalso
            apply hOut
            refine ⟨v, hv, fun q hq => ?_⟩
            have h1 := hle_p q hq
            rw [hPlaneEval v q] at h1
            dsimp only [planeOfV] at h1
            linarith
          · intro q hq
            have h1 := hge_p q hq
            rw [hPlaneEval v q] at h1
            dsimp only [planeOfV] at h1
            linarith
        have hMinGe_H₂ : ∀ q ∈ polyCellSet H₂,
            (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ (π_split (E_Δ q))) := by
          intro q hq
          rw [← hY₀_eq q (hH₂_sub₀ hq)]
          unfold fc1scTetMinCoord
          exact le_min
            (le_min (hAllGe t₀.1 (by simp) q hq) (hAllGe t₀.2.1 (by simp) q hq))
            (le_min (hAllGe t₀.2.2.1 (by simp) q hq) (hAllGe t₀.2.2.2 (by simp) q hq))
        obtain ⟨cells_sh, hPart_sh, hSub_sh, hAff_sh⟩ :=
          hGeom_shell (polyCellSet H₂) [H₂] (fun q => fc1scTetReadout t₀ (Y₀ q))
            (hSinglePart H₂ (hPart_A.1 H₂ hH₂))
            (fun H hH => ⟨(fc1scTetReadout t₀).toAffineMap.comp Y₀, fun _ _ => rfl⟩)
        have hStep_sh : ∀ H₃ ∈ cells_sh,
            ∃ sub : List PolyCell3,
              IsPolyCellPartition (polyCellSet H₃) sub ∧
              ∀ H' ∈ sub, ∃ A'_H : R3 →ᵃ[ℝ] (Fin M_split.n → ℝ),
                Set.EqOn E_plus A'_H (polyCellSet H') := by
          intro H₃ hH₃
          have hH₃_sub₂ : polyCellSet H₃ ⊆ polyCellSet H₂ := by
            obtain ⟨H_in, hH_in, hsub⟩ := hSub_sh H₃ hH₃
            rcases List.mem_singleton.mp hH_in with rfl
            exact hsub
          obtain ⟨V, hEq_V⟩ := hAff_sh H₃ hH₃
          let pbPlaneOf : R3 × ℝ → R3 × ℝ :=
            fun p => (LinearMap.adjoint V.linear p.1, p.2 - inner ℝ p.1 (V 0))
          have hPbEval : ∀ (p : R3 × ℝ) (q : R3),
              inner ℝ (pbPlaneOf p).1 q = inner ℝ p.1 (V q) - inner ℝ p.1 (V 0) := by
            intro p q
            have hVq : V q = V.linear q + V 0 := by
              have h := AffineMap.map_vadd V (0 : R3) q
              simpa only [vadd_eq_add, add_zero] using h
            dsimp only [pbPlaneOf]
            rw [LinearMap.adjoint_inner_left, hVq, inner_add_right]
            ring
          let stageBPlanes : List (R3 × ℝ) := (targets.flatMap Prod.fst).map pbPlaneOf
          obtain ⟨hPart_B, hSub_B, hSide_B⟩ :=
            hGeom_split (polyCellSet H₃) [H₃] stageBPlanes (hSinglePart H₃ (hPart_sh.1 H₃ hH₃))
          refine ⟨ocSplitPolyCellsMany stageBPlanes [H₃], hPart_B, ?_⟩
          intro H hH
          have hH_sub₃ : polyCellSet H ⊆ polyCellSet H₃ := by
            obtain ⟨H_in, hH_in, hsub⟩ := hSub_B H hH
            rcases List.mem_singleton.mp hH_in with rfl
            exact hsub
          obtain ⟨q₀, hq₀_int⟩ := hPart_B.1 H hH
          have hq₀_H : q₀ ∈ polyCellSet H := interior_subset hq₀_int
          have hq₀_H₃ : q₀ ∈ polyCellSet H₃ := hH_sub₃ hq₀_H
          have hq₀_H₂ : q₀ ∈ polyCellSet H₂ := hH₃_sub₂ hq₀_H₃
          have hq₀_H₀ : q₀ ∈ polyCellSet H₀ := hH₂_sub₀ hq₀_H₂
          have hq₀_cube : q₀ ∈ closedCube3 1 := hH₀_cube hq₀_H₀
          have hVq_push : ∀ q ∈ polyCellSet H₃,
              fc1scPrefixShellPush α₁ α₂ (fc1scTetReadout t₀ (ι₁ (π_split (E_Δ q)))) = V q := by
            intro q hq₃
            rw [← hY₀_eq q (hH₂_sub₀ (hH₃_sub₂ hq₃))]
            exact hEq_V hq₃
          obtain ⟨⟨CL_star, hCL_mem, hVq₀_in⟩, _⟩ :=
            (hPointwisePlus q₀ hq₀_cube).2 (hMinGe_H₂ q₀ hq₀_H₂)
          rw [hVq_push q₀ hq₀_H₃] at hVq₀_in
          have hVq_all_in : ∀ q ∈ polyCellSet H, V q ∈ polyCellSet CL_star.1 := by
            intro q hq p hp
            have hp_flat : p ∈ targets.flatMap Prod.fst :=
              List.mem_flatMap.mpr ⟨CL_star, hCL_mem, hp⟩
            have hpb_mem : pbPlaneOf p ∈ stageBPlanes := List.mem_map.mpr ⟨p, hp_flat, rfl⟩
            rcases hSide_B H hH (pbPlaneOf p) hpb_mem with hle_p | hge_p
            · have h1 := hle_p q hq
              rw [hPbEval p q] at h1
              dsimp only [pbPlaneOf] at h1
              linarith
            · obtain ⟨q_minus, β, hqm, hβ0, hβ1, hline⟩ := hBallLineMap q hq₀_int
              have hge_qm : p.2 ≤ inner ℝ p.1 (V q_minus) := by
                have h1 := hge_p q_minus hqm
                rw [hPbEval p q_minus] at h1
                dsimp only [pbPlaneOf] at h1
                linarith
              have hle_q₀ : inner ℝ p.1 (V q₀) ≤ p.2 := hVq₀_in p hp
              have hVq₀_line : V q₀ = (1 - β) • V q_minus + β • V q := by
                rw [← hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
              have hInn_line : inner ℝ p.1 (V q₀) =
                  (1 - β) * inner ℝ p.1 (V q_minus) + β * inner ℝ p.1 (V q) := by
                rw [hVq₀_line, inner_add_right, inner_smul_right, inner_smul_right]
              have h1β_pos : 0 < 1 - β := by linarith
              nlinarith
          refine ⟨CL_star.2.comp V, fun q hq => ?_⟩
          have hq_H₃ : q ∈ polyCellSet H₃ := hH_sub₃ hq
          have hq_H₂ : q ∈ polyCellSet H₂ := hH₃_sub₂ hq_H₃
          have hq_cube : q ∈ closedCube3 1 := hH₀_cube (hH₂_sub₀ hq_H₂)
          have hPush_in :
              fc1scPrefixShellPush α₁ α₂ (fc1scTetReadout t₀ (ι₁ (π_split (E_Δ q)))) ∈
                polyCellSet CL_star.1 := by
            rw [hVq_push q hq_H₃]
            exact hVq_all_in q hq
          have hEq_pt := ((hPointwisePlus q hq_cube).2 (hMinGe_H₂ q hq_H₂)).2 CL_star hCL_mem hPush_in
          rw [hEq_pt, hVq_push q hq_H₃]
          rfl
        obtain ⟨cells_sub₂, hPart_sub₂, _, hAff_sub₂⟩ := hRefinePart hPart_sh hStep_sh
        exact ⟨cells_sub₂, hPart_sub₂, hAff_sub₂⟩
    obtain ⟨cells_sub₀, hPart_sub₀, _, hAff_sub₀⟩ := hRefinePart hPart_A hStep_A
    exact ⟨cells_sub₀, hPart_sub₀, hAff_sub₀⟩

  obtain ⟨cells_E, hPart_E, _, hAff_plus⟩ := hSubdivAll

  
  have ht_def_ex : ∃ t_def : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n, t_def ∈ K₁.tets := by
    cases hK_eq : K₁.tets with
    | nil => exact False.elim (hK1_ne hK_eq)
    | cons t_head _ => exact ⟨t_head, by simp⟩
  obtain ⟨t_def, _⟩ := ht_def_ex
  have hCellEx : ∀ H : PolyCell3,
      ∃ t_H : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
        H ∈ cells_E →
          t_H ∈ K₁.tets ∧
          (∀ v ∈ zhTetFinset t_H, ∀ f : Finset (Fin K₁.n), K₁.isBdryFace f → v ∉ f) ∧
          E_safe '' polyCellSet H ⊆ zhSimplexCarrier K₁.n (zhTetFinset t_H) ∧
          (∃ A_H : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn E_safe A_H (polyCellSet H)) ∧
          (∃ t'_H ∈ M_split.tets,
            E_plus '' polyCellSet H ⊆ zhSimplexCarrier M_split.n (zhTetFinset t'_H) ∧
            ∃ A'_H : R3 →ᵃ[ℝ] (Fin M_split.n → ℝ), Set.EqOn E_plus A'_H (polyCellSet H)) := by
    intro H
    by_cases hH : H ∈ cells_E
    · have hH_cube : polyCellSet H ⊆ closedCube3 1 := by
        intro q hq
        rw [hPart_E.2.2]
        exact ⟨H, hH, hq⟩
      obtain ⟨q₀, hq₀_int⟩ := hPart_E.1 H hH
      have hq₀_H : q₀ ∈ polyCellSet H := interior_subset hq₀_int
      obtain ⟨A'_H, hEq_plus⟩ := hAff_plus H hH
      have hA'_carr : ∀ x ∈ polyCellSet H, A'_H x ∈ M_split.carrier := by
        intro x hx
        rw [← hEq_plus hx]
        exact hSub_plus (Set.mem_image_of_mem E_plus (hH_cube hx))
      obtain ⟨t'_H, ht'_H, hq₀_t'⟩ := hA'_carr q₀ hq₀_H
      have hPlus_sub_t' : E_plus '' polyCellSet H ⊆
          zhSimplexCarrier M_split.n (zhTetFinset t'_H) := by
        rintro _ ⟨q, hq, rfl⟩
        rw [hEq_plus hq]
        obtain ⟨_, _, hq_simp⟩ := hA'_carr q hq
        refine ⟨hq_simp.1, hq_simp.2.1, ?_⟩
        intro i hi
        obtain ⟨q_minus, β, hqm, hβ0, hβ1, hline⟩ := hBallLineMap q hq₀_int
        obtain ⟨_, _, hqm_simp⟩ := hA'_carr q_minus hqm
        have hqm_nonneg : 0 ≤ A'_H q_minus i := hqm_simp.1 i
        have hq_nonneg : 0 ≤ A'_H q i := hq_simp.1 i
        have hq₀_zero : A'_H q₀ i = 0 := hq₀_t'.2.2 i hi
        have hLine_i : A'_H q₀ i = (1 - β) * A'_H q_minus i + β * A'_H q i := by
          have hvec : A'_H q₀ = (1 - β) • A'_H q_minus + β • A'_H q := by
            rw [← hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
          simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hvec i
        have h1β_pos : 0 < 1 - β := by linarith
        nlinarith
      obtain ⟨t_H, ht_H, hπ_tH, _, _⟩ := hSplit_tets t'_H ht'_H
      let A_H : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ) := π_split.toAffineMap.comp A'_H
      have hEq_safe : Set.EqOn E_safe A_H (polyCellSet H) := by
        intro q hq
        rw [hSafe_eq q (hH_cube hq), hEq_plus hq]
        rfl
      have hSafe_sub_tH : E_safe '' polyCellSet H ⊆
          zhSimplexCarrier K₁.n (zhTetFinset t_H) := by
        rintro _ ⟨q, hq, rfl⟩
        rw [hSafe_eq q (hH_cube hq), ← hπ_tH]
        exact Set.mem_image_of_mem π_split (hPlus_sub_t' (Set.mem_image_of_mem E_plus hq))
      have hNoBdry : ∀ v ∈ zhTetFinset t_H, ∀ f : Finset (Fin K₁.n),
          K₁.isBdryFace f → v ∉ f := by
        intro v hv f hf hv_f
        have hIsoSub := hIso₁ t_H ht_H ⟨v, hv, f, hf, hv_f⟩
        have hq₀_safe_tH : E_safe q₀ ∈ zhSimplexCarrier K₁.n (zhTetFinset t_H) :=
          hSafe_sub_tH (Set.mem_image_of_mem E_safe hq₀_H)
        have hι_1132 : ι₁ (E_safe q₀) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (11 / 32) :=
          hIsoSub (Set.mem_image_of_mem ι₁ hq₀_safe_tH)
        rcases hι_1132 with ⟨u, hu_1132, hu_eq⟩
        have h1132_Ioo : (11 / 32 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
        have hα₁_Ioo : α₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        obtain ⟨hu_std, hu_gauge⟩ := (hGeom_hom (11 / 32) h1132_Ioo u).1.mp hu_1132
        have hu_α₁ : u ∈ wtClosedHomTet α₁ :=
          (hGeom_hom α₁ hα₁_Ioo u).1.mpr ⟨hu_std, by linarith⟩
        have hmem_left : ι₁ (E_safe q₀) ∈ ι₁ '' (E_safe '' closedCube3 1) :=
          Set.mem_image_of_mem ι₁ (Set.mem_image_of_mem E_safe (hH_cube hq₀_H))
        have hmem_right : ι₁ (E_safe q₀) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α₁ :=
          ⟨u, hu_α₁, hu_eq⟩
        exact Set.disjoint_left.mp hDisj_safe hmem_left hmem_right
      exact ⟨t_H, fun _ =>
        ⟨ht_H, hNoBdry, hSafe_sub_tH, ⟨A_H, hEq_safe⟩, ⟨t'_H, ht'_H, hPlus_sub_t', ⟨A'_H, hEq_plus⟩⟩⟩⟩
    · exact ⟨t_def, fun h => False.elim (hH h)⟩

  choose t_of_cell ht_of_cell using hCellEx
  exact ⟨cells_E, t_of_cell,
    hCstar, hEps, hα₁_gt, hα₁_lt, hη, hSafe_eq,
    hCont_plus, hInj_plus, hSub_plus, hBdry_plus, hSide_plus, hOpp_plus,
    hCont_safe, hInj_safe, hSub_safe, hDisj_safe,
    hPart_E, ht_of_cell,
    hSurf_iff, hSurf_Cstar, hRim_ess, hSign_col⟩


theorem fc1sc_shell12_push_and_safe_cells : ZHCombLoopDiskProp →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (M_split : ZHCombMan3)
      (π_split : (Fin M_split.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (emb_neg emb_pos : Fin K₁.n → Fin M_split.n)
      (C_star : Finset (Fin K₁.n))
      (ε_star : ℤ)
      (γ₀ : ℝ → (Fin M_split.n → ℝ)),
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      FC1SBdryStarIsolated W₁₁ t₀ K₁ ι₁ →
      FC1SDirectSplitSpec K₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos →
      IsZHOrientablePLMan3 M_split →
      C_star ∈ fc1SurfComps K₁ X₀₁ →
      (ε_star = -1 ∨ ε_star = 1) →
      ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
      γ₀ 0 = γ₀ 1 →
      Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1)
        (surf2Carrier M_split.n
          (((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star))).map
            (fun f => f.image (if ε_star = 1 then emb_pos else emb_neg)))) →
      IsZHNullhomotopicLoopIn M_split.carrier γ₀ →
      ¬ IsZHNullhomotopicLoopIn
        (surf2Carrier M_split.n
          (((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star))).map
            (fun f => f.image (if ε_star = 1 then emb_pos else emb_neg))))
        γ₀ →
      ∃ (α₁ η_col : ℝ)
        (E_plus : R3 → (Fin M_split.n → ℝ))
        (E_safe : R3 → (Fin K₁.n → ℝ))
        (cells_E : List PolyCell3)
        (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)),
        FC1SCSafePlusChartSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos
          C_star ε_star α₁ η_col E_plus E_safe cells_E t_of_cell :=
by
  intro hLoop W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ M_split π_split emb_neg emb_pos
    C_star ε_star γ₀
    hMan_W11 ht0 hState₁ hIso₁ hSplit hMan_split
    hCstar hEps hγ0_cont hγ0_closed hγ0_maps hγ0_null hγ0_ess
  obtain ⟨α₁, α₂, η_col, E_Δ, E_plus, E_safe, hTop⟩ :=
    fc1sc_split_loop_disk_and_collar_push_top hLoop fc1sc_polycell_minmax_and_prefix_shell_push
      W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ M_split π_split emb_neg emb_pos
      C_star ε_star γ₀
      hMan_W11 ht0 hState₁ hSplit hMan_split
      hCstar hEps hγ0_cont hγ0_closed hγ0_maps hγ0_null hγ0_ess
  have hGeom : FC1SCPushShellGeomSpec α₁ α₂ :=
    fc1sc_polycell_minmax_and_prefix_shell_push α₁ α₂
      hTop.2.2.1 hTop.2.2.2.1 hTop.2.2.2.2.1
  obtain ⟨cells_E, t_of_cell, hSafePlus⟩ :=
    fc1sc_pushed_cells_subdiv_and_tet_lifts W₁₁ t₀
      K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ M_split π_split emb_neg emb_pos
      C_star ε_star α₁ α₂ η_col E_Δ E_plus E_safe
      hMan_W11 ht0 hState₁ hIso₁ hSplit hGeom hTop
  exact ⟨α₁, η_col, E_plus, E_safe, cells_E, t_of_cell, hSafePlus⟩

