import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.Bridge.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem planar_conway_projects_directly (hPlanarQ4 : planarConwayKnot.vertices = planarConwayQ4.map q4ToR3)
    (hClear2D : ValidPlanar2DClearance planarConwayKnot.vertices (1 / 16 : ℝ))
    (Ctilde : Knot)
    (hModel : IsSmoothRoundedPlanarModel Ctilde) :
    ProjectsDirectlyTo Ctilde conwayDiagram :=
by
  let passEdges : List ℕ :=
    [0, 2, 5, 7, 11, 15, 17, 28, 30, 32, 34, 36, 42, 44, 47, 49, 51, 59, 61, 63, 66, 68]
  let tau : ℤ → ℝ := fun k =>
    let q : ℤ := (k - 1) / 22
    let m : ℕ := ((k - 1) % 22).toNat
    (2 * Real.pi / 78) * ((passEdges.getD m 0 : ℝ) + 1 / 2 + 78 * (q : ℝ))
  have hPiPos : 0 < Real.pi := Real.pi_pos
  have h2PiNe : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hScale : ∀ X : ℝ, 78 * ((2 * Real.pi / 78) * X) / (2 * Real.pi) = X := by
    intro X
    calc 78 * ((2 * Real.pi / 78) * X) / (2 * Real.pi)
        = (2 * Real.pi) * (X / (2 * Real.pi)) := by ring
      _ = X := mul_div_cancel₀ X h2PiNe
  have hS_shift : ∀ (t : ℝ) (a : ℤ),
      78 * (t + (a : ℝ) * (2 * Real.pi)) / (2 * Real.pi) =
        78 * t / (2 * Real.pi) + 78 * (a : ℝ) := by
    intro t a
    calc 78 * (t + (a : ℝ) * (2 * Real.pi)) / (2 * Real.pi)
        = 78 * t / (2 * Real.pi) + (2 * Real.pi) * ((78 * (a : ℝ)) / (2 * Real.pi)) := by ring
      _ = 78 * t / (2 * Real.pi) + 78 * (a : ℝ) := by
          rw [mul_div_cancel₀ _ h2PiNe]
  
  have hTauShift : ∀ (k p : ℤ), tau (k + 22 * p) = tau k + (p : ℝ) * (2 * Real.pi) := by
    intro k p
    dsimp only [tau]
    have hEq : k + 22 * p - 1 = (k - 1) + p * 22 := by ring
    have hq : (k + 22 * p - 1) / 22 = (k - 1) / 22 + p := by
      rw [hEq]
      exact Int.add_mul_ediv_right (k - 1) p (by norm_num)
    have hr : (k + 22 * p - 1) % 22 = (k - 1) % 22 := by
      rw [hEq]
      exact Int.add_mul_emod_self_right (k - 1) p 22
    rw [hq, hr]
    push_cast
    ring
  have hTauPer : ∀ k : ℤ, tau (k + (2 * conwayDiagram.length : ℕ)) = tau k + 2 * Real.pi := by
    intro k
    have h22 : ((2 * conwayDiagram.length : ℕ) : ℤ) = 22 * 1 := rfl
    rw [h22, hTauShift k 1]
    push_cast
    ring
  have hEdgesMono : ∀ i : Fin 21, passEdges.getD i.val 0 < passEdges.getD (i.val + 1) 0 := by
    decide
  have hTauMono : StrictMono tau := by
    apply strictMono_int_of_lt_succ
    intro k
    dsimp only [tau]
    have hFacPos : (0 : ℝ) < 2 * Real.pi / 78 := by positivity
    apply mul_lt_mul_of_pos_left _ hFacPos
    have hNext : k + 1 - 1 = k := by omega
    rw [hNext]
    have hr0 : 0 ≤ (k - 1) % 22 := Int.emod_nonneg (k - 1) (by norm_num)
    have hr22 : (k - 1) % 22 < 22 := Int.emod_lt_of_pos (k - 1) (by norm_num)
    by_cases hr21 : (k - 1) % 22 < 21
    · have hq' : k / 22 = (k - 1) / 22 := by omega
      have hr' : (k % 22).toNat = ((k - 1) % 22).toNat + 1 := by omega
      rw [hq', hr']
      have hlt_nat : passEdges.getD ((k - 1) % 22).toNat 0 <
          passEdges.getD (((k - 1) % 22).toNat + 1) 0 :=
        hEdgesMono ⟨((k - 1) % 22).toNat, by omega⟩
      have hlt_real : (passEdges.getD ((k - 1) % 22).toNat 0 : ℝ) <
          (passEdges.getD (((k - 1) % 22).toNat + 1) 0 : ℝ) := by
        exact_mod_cast hlt_nat
      linarith
    · have hq' : k / 22 = (k - 1) / 22 + 1 := by omega
      have hr_eq : ((k - 1) % 22).toNat = 21 := by omega
      have hr' : (k % 22).toNat = 0 := by omega
      rw [hq', hr_eq, hr']
      have he21 : passEdges.getD 21 0 = 68 := rfl
      have he0 : passEdges.getD 0 0 = 0 := rfl
      rw [he21, he0]
      push_cast
      linarith
  have hTauSurj : ∀ (t : ℝ) (e : ℕ) (m_per : ℤ),
      e ∈ passEdges →
      78 * t / (2 * Real.pi) = (e : ℝ) + 1 / 2 + 78 * (m_per : ℝ) →
      ∃ a : ℤ, t = tau a := by
    intro t e m_per he ht
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    have hlen22 : passEdges.length = 22 := rfl
    have hidx22 : idx < 22 := by omega
    refine ⟨22 * m_per + (idx : ℤ) + 1, ?_⟩
    dsimp only [tau]
    have hq : (22 * m_per + (idx : ℤ) + 1 - 1) / 22 = m_per := by omega
    have hr : ((22 * m_per + (idx : ℤ) + 1 - 1) % 22).toNat = idx := by omega
    rw [hq, hr, List.getD_eq_getElem passEdges 0 hidx, ← ht]
    calc t = (2 * Real.pi) * (t / (2 * Real.pi)) := (mul_div_cancel₀ t h2PiNe).symm
      _ = (2 * Real.pi / 78) * (78 * t / (2 * Real.pi)) := by ring

  
  have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hlinR3 : ∀ (a b : ℝ) (u v : R3) (i : Fin 3), (a • u + b • v) i = a * u i + b * v i :=
    fun _ _ _ _ _ => rfl
  have hLenQ4 : planarConwayQ4.length = 78 := rfl
  have hLen : planarConwayKnot.vertices.length = 78 := by
    rw [hPlanarQ4, List.length_map, hLenQ4]
  have hLenNe : planarConwayKnot.vertices.length ≠ 0 := by omega
  have hPlCurveGetD : ∀ (e : ℕ), e < 78 → ∀ (α : ℝ), 0 ≤ α → α < 1 →
      plCurve planarConwayKnot.vertices ((e : ℝ) + α) =
        (1 - α) • planarConwayKnot.vertices.getD e 0 +
        α • planarConwayKnot.vertices.getD ((e + 1) % 78) 0 := by
    intro e he α hα0 hα1
    unfold plCurve
    rw [dif_neg hLenNe]
    dsimp only []
    rw [← List.getD_eq_getElem planarConwayKnot.vertices 0,
        ← List.getD_eq_getElem planarConwayKnot.vertices 0,
        hLen]
    have he_real : (e : ℝ) ≤ 77 := by exact_mod_cast (by omega : e ≤ 77)
    have he_nonneg : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
    have hfl1 : Int.floor (((e : ℝ) + α) / (78 : ℕ)) = 0 := by
      push_cast
      refine Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [hfl1]
    simp only [Int.cast_zero, mul_zero, sub_zero]
    have hfl2 : Int.floor ((e : ℝ) + α) = (e : ℤ) := by
      refine Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hfl2, Int.toNat_natCast e, Nat.mod_eq_of_lt he]
    have hsub : (e : ℝ) + α - (e : ℝ) = α := by ring
    rw [hsub]
  have hTruncMem : ∀ (e : ℕ) (he : e < 78) (α : ℝ), 1 / 16 ≤ α → α ≤ 15 / 16 →
      plCurve planarConwayKnot.vertices ((e : ℝ) + α) ∈
        truncSeg planarConwayKnot.vertices (1 / 16 : ℝ) ⟨e, by omega⟩ := by
    intro e he α hα1 hα2
    dsimp only [truncSeg]
    have h15 : (e : ℝ) + 1 - (1 / 16 : ℝ) = (e : ℝ) + (15 / 16 : ℝ) := by ring
    rw [h15,
        hPlCurveGetD e he (1 / 16) (by norm_num) (by norm_num),
        hPlCurveGetD e he (15 / 16) (by norm_num) (by norm_num),
        hPlCurveGetD e he α (by linarith) (by linarith)]
    refine ⟨(15 - 16 * α) / 14, (16 * α - 1) / 14, by linarith, by linarith, by ring, ?_⟩
    set p₀ := planarConwayKnot.vertices.getD e 0
    set p₁ := planarConwayKnot.vertices.getD ((e + 1) % 78) 0
    calc ((15 - 16 * α) / 14) • ((1 - (1 / 16 : ℝ)) • p₀ + (1 / 16 : ℝ) • p₁) +
          ((16 * α - 1) / 14) • ((1 - (15 / 16 : ℝ)) • p₀ + (15 / 16 : ℝ) • p₁)
        = (((15 - 16 * α) / 14) * (1 - 1 / 16) + ((16 * α - 1) / 14) * (1 - 15 / 16)) • p₀ +
          (((15 - 16 * α) / 14) * (1 / 16) + ((16 * α - 1) / 14) * (15 / 16)) • p₁ := by
          simp only [smul_add, smul_smul, add_smul]
          abel
      _ = (1 - α) • p₀ + α • p₁ := by
          congr 1 <;> congr 1 <;> ring
  have hVertQ4 : ∀ (i : ℕ), i < 78 →
      planarConwayKnot.vertices.getD i 0 = q4ToR3 (planarConwayQ4.getD i (0, 0, 0)) := by
    intro i hi
    have hiV : i < planarConwayKnot.vertices.length := by omega
    have hiQ : i < planarConwayQ4.length := by omega
    rw [List.getD_eq_getElem planarConwayKnot.vertices 0 hiV,
        List.getD_eq_getElem planarConwayQ4 (0, 0, 0) hiQ]
    simp only [hPlanarQ4, List.getElem_map]
  have hPlCurveQ4 : ∀ (e : ℕ), e < 78 → ∀ (α : ℝ), 0 ≤ α → α < 1 →
      let q₀ := planarConwayQ4.getD e (0, 0, 0)
      let q₁ := planarConwayQ4.getD ((e + 1) % 78) (0, 0, 0)
      plCurve planarConwayKnot.vertices ((e : ℝ) + α) =
        (1 - α) • q4ToR3 q₀ + α • q4ToR3 q₁ := by
    intro e he α hα0 hα1
    rw [hPlCurveGetD e he α hα0 hα1,
        hVertQ4 e he,
        hVertQ4 ((e + 1) % 78) (Nat.mod_lt _ (by omega))]

  
  have hPerNat : ∀ (n : ℕ) (t : ℝ), Ctilde.curve (t + (n : ℝ) * (2 * Real.pi)) = Ctilde.curve t := by
    intro n
    induction n with
    | zero =>
      intro t
      simp
    | succ n ih =>
      intro t
      have hsplit : t + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (t + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [hsplit, Ctilde.periodic, ih]
  have hPerInt : ∀ (m : ℤ) (t : ℝ), Ctilde.curve (t + (m : ℝ) * (2 * Real.pi)) = Ctilde.curve t := by
    intro m t
    cases m with
    | ofNat n =>
      simpa using hPerNat n t
    | negSucc n =>
      have hrev := hPerNat (n + 1) (t + (Int.negSucc n : ℝ) * (2 * Real.pi))
      have hcancel : (t + (Int.negSucc n : ℝ) * (2 * Real.pi)) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = t := by
        have hcast : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]
        ring
      rw [hcancel] at hrev
      exact hrev.symm
  have hClassify : ∀ (t' : ℝ),
      0 ≤ 78 * t' / (2 * Real.pi) →
      78 * t' / (2 * Real.pi) < 78 →
      (∃ (e : ℕ) (α : ℝ),
        e < 78 ∧ 1 / 16 ≤ α ∧ α ≤ 15 / 16 ∧
        78 * t' / (2 * Real.pi) = (e : ℝ) + α ∧
        Ctilde.curve t' = plCurve planarConwayKnot.vertices ((e : ℝ) + α)) ∨
      (∃ (idx : Fin planarConwayKnot.vertices.length) (a : ℤ),
        Ctilde.curve t' ∈ cornerTri planarConwayKnot.vertices (1 / 16 : ℝ) idx ∧
        (idx.val : ℝ) - 1 / 16 ≤ 78 * (t' + (a : ℝ) * (2 * Real.pi)) / (2 * Real.pi) ∧
        78 * (t' + (a : ℝ) * (2 * Real.pi)) / (2 * Real.pi) ≤ (idx.val : ℝ) + 1 / 16) := by
    intro t' hs0 hs78
    let s' : ℝ := 78 * t' / (2 * Real.pi)
    let k₀ : ℤ := Int.floor s'
    have hk0_nonneg : 0 ≤ k₀ := Int.floor_nonneg.mpr hs0
    have hk0_lt : k₀ < 78 := Int.floor_lt.mpr (by norm_num; exact hs78)
    let e : ℕ := k₀.toNat
    have he78 : e < 78 := by omega
    have he_int : (e : ℤ) = k₀ := Int.toNat_of_nonneg hk0_nonneg
    have he_real : (e : ℝ) = (k₀ : ℝ) := by exact_mod_cast he_int
    let α : ℝ := s' - (e : ℝ)
    have hfl_le : (k₀ : ℝ) ≤ s' := Int.floor_le s'
    have hfl_lt : s' < (k₀ : ℝ) + 1 := Int.lt_floor_add_one s'
    have hα0 : 0 ≤ α := by dsimp [α]; linarith
    have hα1 : α < 1 := by dsimp [α]; linarith
    have hs'_eq : 78 * t' / (2 * Real.pi) = (e : ℝ) + α := by dsimp [s', α]; ring
    by_cases hMid : 1 / 16 ≤ α ∧ α ≤ 15 / 16
    · left
      refine ⟨e, α, he78, hMid.1, hMid.2, hs'_eq, ?_⟩
      have hCurve := hModel.2.2.1 (e : ℤ) t'
        (by rw [hs'_eq]; push_cast; linarith [hMid.1])
        (by rw [hs'_eq]; push_cast; linarith [hMid.2])
      rwa [hs'_eq] at hCurve
    · right
      by_cases hLow : α < 1 / 16
      · obtain ⟨idx, hidx_val, hmem⟩ := hModel.2.2.2.1 (e : ℤ) t'
          (by rw [hs'_eq]; push_cast; linarith)
          (by rw [hs'_eq]; push_cast; linarith)
        have hidx_e : idx.val = e := by omega
        have hidx_r : (idx.val : ℝ) = (e : ℝ) := by exact_mod_cast hidx_e
        refine ⟨idx, 0, hmem, ?_, ?_⟩
        · simp only [Int.cast_zero, zero_mul, add_zero, hs'_eq, hidx_r]; linarith
        · simp only [Int.cast_zero, zero_mul, add_zero, hs'_eq, hidx_r]; linarith
      · have hHigh : 15 / 16 < α := by
          by_contra hle
          exact hMid ⟨by linarith, by linarith⟩
        by_cases he77 : e < 77
        · obtain ⟨idx, hidx_val, hmem⟩ := hModel.2.2.2.1 ((e + 1 : ℕ) : ℤ) t'
            (by rw [hs'_eq]; push_cast; linarith)
            (by rw [hs'_eq]; push_cast; linarith)
          have hidx_e1 : idx.val = e + 1 := by omega
          have hidx_r : (idx.val : ℝ) = (e : ℝ) + 1 := by
            rw [hidx_e1]; push_cast; ring
          refine ⟨idx, 0, hmem, ?_, ?_⟩
          · simp only [Int.cast_zero, zero_mul, add_zero, hs'_eq, hidx_r]; linarith
          · simp only [Int.cast_zero, zero_mul, add_zero, hs'_eq, hidx_r]; linarith
        · have he_eq : e = 77 := by omega
          let t'' : ℝ := t' + ((-1 : ℤ) : ℝ) * (2 * Real.pi)
          have hs'' : 78 * t'' / (2 * Real.pi) = α - 1 := by
            dsimp only [t'']
            rw [hS_shift t' (-1), hs'_eq, he_eq]
            push_cast
            ring
          obtain ⟨idx, hidx_val, hmem⟩ := hModel.2.2.2.1 0 t''
            (by rw [hs'']; push_cast; linarith)
            (by rw [hs'']; push_cast; linarith)
          have hidx0 : idx.val = 0 := by omega
          have hCurveEq : Ctilde.curve t'' = Ctilde.curve t' := hPerInt (-1) t'
          rw [hCurveEq] at hmem
          refine ⟨idx, -1, hmem, ?_, ?_⟩
          · change (idx.val : ℝ) - 1 / 16 ≤ 78 * t'' / (2 * Real.pi)
            rw [hidx0, hs'']; push_cast; linarith
          · change 78 * t'' / (2 * Real.pi) ≤ (idx.val : ℝ) + 1 / 16
            rw [hidx0, hs'']; push_cast; linarith
  have hNoCornerSeg : ∀ (t_c t_s : ℝ)
      (idx : Fin planarConwayKnot.vertices.length) (a_c : ℤ) (e : ℕ) (α : ℝ),
      projXY (Ctilde.curve t_c) = projXY (Ctilde.curve t_s) →
      (∀ b₁ b₂ : ℤ, t_c + (b₁ : ℝ) * (2 * Real.pi) ≠ t_s + (b₂ : ℝ) * (2 * Real.pi)) →
      Ctilde.curve t_c ∈ cornerTri planarConwayKnot.vertices (1 / 16 : ℝ) idx →
      (idx.val : ℝ) - 1 / 16 ≤ 78 * (t_c + (a_c : ℝ) * (2 * Real.pi)) / (2 * Real.pi) →
      78 * (t_c + (a_c : ℝ) * (2 * Real.pi)) / (2 * Real.pi) ≤ (idx.val : ℝ) + 1 / 16 →
      e < 78 → 1 / 16 ≤ α → α ≤ 15 / 16 →
      78 * t_s / (2 * Real.pi) = (e : ℝ) + α →
      Ctilde.curve t_s = plCurve planarConwayKnot.vertices ((e : ℝ) + α) →
      False := by
    intro t_c t_s idx a_c e α hEqXY hNonCong hMemCorner hc_lo hc_hi he78 hα_lo hα_hi hs_eq hCurveSeg
    let t''_c : ℝ := t_c + (a_c : ℝ) * (2 * Real.pi)
    have hPer_c : Ctilde.curve t''_c = Ctilde.curve t_c := hPerInt a_c t_c
    by_cases hInc1 : e = idx.val
    · have hidx_r : (idx.val : ℝ) = (e : ℝ) := by exact_mod_cast hInc1.symm
      have hInj := hModel.2.2.2.2 (e : ℤ)
        (show t''_c ∈ _ by
          simp only [Set.mem_setOf_eq]
          exact ⟨by push_cast; linarith, by push_cast; linarith⟩)
        (show t_s ∈ _ by
          simp only [Set.mem_setOf_eq, hs_eq]
          exact ⟨by push_cast; linarith, by push_cast; linarith⟩)
        (by simp only [Function.comp_apply, hPer_c, hEqXY])
      exact hNonCong a_c 0 (by simpa [t''_c] using hInj)
    · by_cases hInc2 : (e + 1) % planarConwayKnot.vertices.length = idx.val
      · have hInc2' : (e + 1) % 78 = idx.val := by rw [← hLen]; exact hInc2
        by_cases he77 : e < 77
        · have hidx_e1 : idx.val = e + 1 := by omega
          have hidx_r : (idx.val : ℝ) = (e : ℝ) + 1 := by rw [hidx_e1]; push_cast; ring
          have hInj := hModel.2.2.2.2 ((e + 1 : ℕ) : ℤ)
            (show t''_c ∈ _ by
              simp only [Set.mem_setOf_eq]
              exact ⟨by push_cast; linarith, by push_cast; linarith⟩)
            (show t_s ∈ _ by
              simp only [Set.mem_setOf_eq, hs_eq]
              exact ⟨by push_cast; linarith, by push_cast; linarith⟩)
            (by simp only [Function.comp_apply, hPer_c, hEqXY])
          exact hNonCong a_c 0 (by simpa [t''_c] using hInj)
        · have he_eq : e = 77 := by omega
          have hidx0 : idx.val = 0 := by omega
          let t_shift : ℝ := t_c + ((a_c + 1 : ℤ) : ℝ) * (2 * Real.pi)
          have hPer_sh : Ctilde.curve t_shift = Ctilde.curve t_c := hPerInt (a_c + 1) t_c
          have hs_sh : 78 * t_shift / (2 * Real.pi) =
              78 * t''_c / (2 * Real.pi) + 78 := by
            have hadd : t_shift = t''_c + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
              dsimp only [t_shift, t''_c]; push_cast; ring
            rw [hadd, hS_shift t''_c 1]
            norm_num
          have hInj := hModel.2.2.2.2 78
            (show t_shift ∈ _ by
              simp only [Set.mem_setOf_eq, hs_sh]
              rw [hidx0] at hc_lo hc_hi
              exact ⟨by push_cast at hc_lo ⊢; linarith, by push_cast at hc_hi ⊢; linarith⟩)
            (show t_s ∈ _ by
              simp only [Set.mem_setOf_eq, hs_eq, he_eq]
              exact ⟨by push_cast; linarith, by push_cast; linarith⟩)
            (by simp only [Function.comp_apply, hPer_sh, hEqXY])
          exact hNonCong (a_c + 1) 0 (by simpa [t_shift] using hInj)
      · let j : Fin planarConwayKnot.vertices.length := ⟨e, by omega⟩
        have hDisj := hClear2D.2 idx j hInc1 hInc2
        have hMemSeg : Ctilde.curve t_s ∈ truncSeg planarConwayKnot.vertices (1 / 16 : ℝ) j := by
          rw [hCurveSeg]
          exact hTruncMem e he78 α hα_lo hα_hi
        exact Set.disjoint_left.mp hDisj ⟨Ctilde.curve t_c, hMemCorner, rfl⟩
          ⟨Ctilde.curve t_s, hMemSeg, hEqXY.symm⟩
  have hDoublePt : ∀ (t₁ t₂ : ℝ),
      projXY (Ctilde.curve t₁) = projXY (Ctilde.curve t₂) →
      (¬ ∃ m : ℤ, t₁ - t₂ = (m : ℝ) * (2 * Real.pi)) →
      ∃ (e₁ e₂ : ℕ) (α₁ α₂ : ℝ) (m₁ m₂ : ℤ),
        e₁ < 78 ∧ e₂ < 78 ∧ e₁ ≠ e₂ ∧
        1 / 16 ≤ α₁ ∧ α₁ ≤ 15 / 16 ∧
        1 / 16 ≤ α₂ ∧ α₂ ≤ 15 / 16 ∧
        78 * t₁ / (2 * Real.pi) = (e₁ : ℝ) + α₁ + 78 * (m₁ : ℝ) ∧
        78 * t₂ / (2 * Real.pi) = (e₂ : ℝ) + α₂ + 78 * (m₂ : ℝ) ∧
        projXY (plCurve planarConwayKnot.vertices ((e₁ : ℝ) + α₁)) =
          projXY (plCurve planarConwayKnot.vertices ((e₂ : ℝ) + α₂)) := by
    intro t₁ t₂ hEq hNotPer
    let m₁ : ℤ := Int.floor ((78 * t₁ / (2 * Real.pi)) / 78)
    let m₂ : ℤ := Int.floor ((78 * t₂ / (2 * Real.pi)) / 78)
    let t'₁ : ℝ := t₁ + ((-m₁ : ℤ) : ℝ) * (2 * Real.pi)
    let t'₂ : ℝ := t₂ + ((-m₂ : ℤ) : ℝ) * (2 * Real.pi)
    have hs'₁ : 78 * t'₁ / (2 * Real.pi) = 78 * t₁ / (2 * Real.pi) - 78 * (m₁ : ℝ) := by
      dsimp only [t'₁]; rw [hS_shift t₁ (-m₁)]; push_cast; ring
    have hs'₂ : 78 * t'₂ / (2 * Real.pi) = 78 * t₂ / (2 * Real.pi) - 78 * (m₂ : ℝ) := by
      dsimp only [t'₂]; rw [hS_shift t₂ (-m₂)]; push_cast; ring
    have hfl₁_le : (m₁ : ℝ) ≤ (78 * t₁ / (2 * Real.pi)) / 78 := Int.floor_le _
    have hfl₁_lt : (78 * t₁ / (2 * Real.pi)) / 78 < (m₁ : ℝ) + 1 := Int.lt_floor_add_one _
    have hfl₂_le : (m₂ : ℝ) ≤ (78 * t₂ / (2 * Real.pi)) / 78 := Int.floor_le _
    have hfl₂_lt : (78 * t₂ / (2 * Real.pi)) / 78 < (m₂ : ℝ) + 1 := Int.lt_floor_add_one _
    have hc₁ : Ctilde.curve t'₁ = Ctilde.curve t₁ := hPerInt (-m₁) t₁
    have hc₂ : Ctilde.curve t'₂ = Ctilde.curve t₂ := hPerInt (-m₂) t₂
    have hEq' : projXY (Ctilde.curve t'₁) = projXY (Ctilde.curve t'₂) := by
      rw [hc₁, hc₂, hEq]
    have hNonCong : ∀ b₁ b₂ : ℤ,
        t'₁ + (b₁ : ℝ) * (2 * Real.pi) ≠ t'₂ + (b₂ : ℝ) * (2 * Real.pi) := by
      intro b₁ b₂ hCong
      apply hNotPer
      refine ⟨m₁ - m₂ + b₂ - b₁, ?_⟩
      dsimp only [t'₁, t'₂] at hCong
      push_cast at hCong ⊢
      linarith
    rcases hClassify t'₁ (by rw [hs'₁]; linarith) (by rw [hs'₁]; linarith) with
      ⟨e₁, α₁, he₁, hα₁_lo, hα₁_hi, hs₁_eq, hCurve₁⟩ | ⟨idx₁, a₁, hMem₁, hc₁_lo, hc₁_hi⟩
    · rcases hClassify t'₂ (by rw [hs'₂]; linarith) (by rw [hs'₂]; linarith) with
        ⟨e₂, α₂, he₂, hα₂_lo, hα₂_hi, hs₂_eq, hCurve₂⟩ | ⟨idx₂, a₂, hMem₂, hc₂_lo, hc₂_hi⟩
      · have he_ne : e₁ ≠ e₂ := by
          intro hSame
          subst hSame
          have hInj := hModel.2.2.2.2 (e₁ : ℤ)
            (show t'₁ ∈ _ by
              simp only [Set.mem_setOf_eq, hs₁_eq]
              exact ⟨by push_cast; linarith, by push_cast; linarith⟩)
            (show t'₂ ∈ _ by
              simp only [Set.mem_setOf_eq, hs₂_eq]
              exact ⟨by push_cast; linarith, by push_cast; linarith⟩)
            hEq'
          exact hNonCong 0 0 (by simpa using hInj)
        refine ⟨e₁, e₂, α₁, α₂, m₁, m₂, he₁, he₂, he_ne, hα₁_lo, hα₁_hi, hα₂_lo, hα₂_hi,
          by linarith [hs'₁, hs₁_eq], by linarith [hs'₂, hs₂_eq], ?_⟩
        rw [← hCurve₁, ← hCurve₂]
        exact hEq'
      · exfalso
        exact hNoCornerSeg t'₂ t'₁ idx₂ a₂ e₁ α₁ hEq'.symm
          (fun b₁ b₂ h => hNonCong b₂ b₁ h.symm)
          hMem₂ hc₂_lo hc₂_hi he₁ hα₁_lo hα₁_hi hs₁_eq hCurve₁
    · rcases hClassify t'₂ (by rw [hs'₂]; linarith) (by rw [hs'₂]; linarith) with
        ⟨e₂, α₂, he₂, hα₂_lo, hα₂_hi, hs₂_eq, hCurve₂⟩ | ⟨idx₂, a₂, hMem₂, hc₂_lo, hc₂_hi⟩
      · exfalso
        exact hNoCornerSeg t'₁ t'₂ idx₁ a₁ e₂ α₂ hEq' hNonCong
          hMem₁ hc₁_lo hc₁_hi he₂ hα₂_lo hα₂_hi hs₂_eq hCurve₂
      · exfalso
        by_cases hIdx : idx₁ = idx₂
        · subst hIdx
          let t''₁ : ℝ := t'₁ + (a₁ : ℝ) * (2 * Real.pi)
          let t''₂ : ℝ := t'₂ + (a₂ : ℝ) * (2 * Real.pi)
          have hInj := hModel.2.2.2.2 (idx₁.val : ℤ)
            (show t''₁ ∈ _ by
              simp only [Set.mem_setOf_eq]
              exact ⟨by push_cast; linarith, by push_cast; linarith⟩)
            (show t''₂ ∈ _ by
              simp only [Set.mem_setOf_eq]
              exact ⟨by push_cast; linarith, by push_cast; linarith⟩)
            (by simp only [Function.comp_apply, t''₁, t''₂, hPerInt, hEq'])
          exact hNonCong a₁ a₂ hInj
        · exact Set.disjoint_left.mp (hClear2D.1 idx₁ idx₂ hIdx)
            ⟨Ctilde.curve t'₁, hMem₁, rfl⟩ ⟨Ctilde.curve t'₂, hMem₂, hEq'.symm⟩

  
  let sepDir : ℤ → ℤ → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ → Bool :=
    fun Lx Ly a₁ b₁ a₂ b₂ =>
      let u₁ := Lx * a₁.1 + Ly * a₁.2
      let v₁ := Lx * b₁.1 + Ly * b₁.2
      let u₂ := Lx * a₂.1 + Ly * a₂.2
      let v₂ := Lx * b₂.1 + Ly * b₂.2
      decide (max u₁ v₁ < min u₂ v₂) || decide (max u₂ v₂ < min u₁ v₁)
  let sepSeg2D : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ → Bool :=
    fun a₁ b₁ a₂ b₂ =>
      sepDir 1 0 a₁ b₁ a₂ b₂ ||
      sepDir 0 1 a₁ b₁ a₂ b₂ ||
      sepDir (-(b₁.2 - a₁.2)) (b₁.1 - a₁.1) a₁ b₁ a₂ b₂ ||
      sepDir (-(b₂.2 - a₂.2)) (b₂.1 - a₂.1) a₁ b₁ a₂ b₂
  have hSepDirSound : ∀ (Lx Ly : ℤ) (a₁ b₁ a₂ b₂ : ℤ × ℤ) (θ₁ θ₂ : ℝ),
      sepDir Lx Ly a₁ b₁ a₂ b₂ = true →
      0 ≤ θ₁ → θ₁ ≤ 1 → 0 ≤ θ₂ → θ₂ ≤ 1 →
      (1 - θ₁) * (a₁.1 : ℝ) + θ₁ * (b₁.1 : ℝ) = (1 - θ₂) * (a₂.1 : ℝ) + θ₂ * (b₂.1 : ℝ) →
      (1 - θ₁) * (a₁.2 : ℝ) + θ₁ * (b₁.2 : ℝ) = (1 - θ₂) * (a₂.2 : ℝ) + θ₂ * (b₂.2 : ℝ) →
      False := by
    intro Lx Ly a₁ b₁ a₂ b₂ θ₁ θ₂ hSep hθ₁0 hθ₁1 hθ₂0 hθ₂1 hx hy
    dsimp only [sepDir] at hSep
    set u₁ : ℤ := Lx * a₁.1 + Ly * a₁.2
    set v₁ : ℤ := Lx * b₁.1 + Ly * b₁.2
    set u₂ : ℤ := Lx * a₂.1 + Ly * a₂.2
    set v₂ : ℤ := Lx * b₂.1 + Ly * b₂.2
    have hProjEq : (1 - θ₁) * (u₁ : ℝ) + θ₁ * (v₁ : ℝ) =
        (1 - θ₂) * (u₂ : ℝ) + θ₂ * (v₂ : ℝ) := by
      have hu₁ : (u₁ : ℝ) = (Lx : ℝ) * (a₁.1 : ℝ) + (Ly : ℝ) * (a₁.2 : ℝ) := by
        dsimp only [u₁]; push_cast; rfl
      have hv₁ : (v₁ : ℝ) = (Lx : ℝ) * (b₁.1 : ℝ) + (Ly : ℝ) * (b₁.2 : ℝ) := by
        dsimp only [v₁]; push_cast; rfl
      have hu₂ : (u₂ : ℝ) = (Lx : ℝ) * (a₂.1 : ℝ) + (Ly : ℝ) * (a₂.2 : ℝ) := by
        dsimp only [u₂]; push_cast; rfl
      have hv₂ : (v₂ : ℝ) = (Lx : ℝ) * (b₂.1 : ℝ) + (Ly : ℝ) * (b₂.2 : ℝ) := by
        dsimp only [v₂]; push_cast; rfl
      rw [hu₁, hv₁, hu₂, hv₂]
      calc (1 - θ₁) * ((Lx : ℝ) * (a₁.1 : ℝ) + (Ly : ℝ) * (a₁.2 : ℝ)) +
            θ₁ * ((Lx : ℝ) * (b₁.1 : ℝ) + (Ly : ℝ) * (b₁.2 : ℝ))
          = (Lx : ℝ) * ((1 - θ₁) * (a₁.1 : ℝ) + θ₁ * (b₁.1 : ℝ)) +
            (Ly : ℝ) * ((1 - θ₁) * (a₁.2 : ℝ) + θ₁ * (b₁.2 : ℝ)) := by ring
        _ = (Lx : ℝ) * ((1 - θ₂) * (a₂.1 : ℝ) + θ₂ * (b₂.1 : ℝ)) +
            (Ly : ℝ) * ((1 - θ₂) * (a₂.2 : ℝ) + θ₂ * (b₂.2 : ℝ)) := by rw [hx, hy]
        _ = (1 - θ₂) * ((Lx : ℝ) * (a₂.1 : ℝ) + (Ly : ℝ) * (a₂.2 : ℝ)) +
            θ₂ * ((Lx : ℝ) * (b₂.1 : ℝ) + (Ly : ℝ) * (b₂.2 : ℝ)) := by ring
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hSep
    rcases hSep with hlt | hlt
    · have h1 : (u₁ : ℝ) ≤ (max u₁ v₁ : ℤ) := by exact_mod_cast le_max_left u₁ v₁
      have h2 : (v₁ : ℝ) ≤ (max u₁ v₁ : ℤ) := by exact_mod_cast le_max_right u₁ v₁
      have h3 : ((max u₁ v₁ : ℤ) : ℝ) < ((min u₂ v₂ : ℤ) : ℝ) := by exact_mod_cast hlt
      have h4 : ((min u₂ v₂ : ℤ) : ℝ) ≤ (u₂ : ℝ) := by exact_mod_cast min_le_left u₂ v₂
      have h5 : ((min u₂ v₂ : ℤ) : ℝ) ≤ (v₂ : ℝ) := by exact_mod_cast min_le_right u₂ v₂
      nlinarith
    · have h1 : (u₂ : ℝ) ≤ (max u₂ v₂ : ℤ) := by exact_mod_cast le_max_left u₂ v₂
      have h2 : (v₂ : ℝ) ≤ (max u₂ v₂ : ℤ) := by exact_mod_cast le_max_right u₂ v₂
      have h3 : ((max u₂ v₂ : ℤ) : ℝ) < ((min u₁ v₁ : ℤ) : ℝ) := by exact_mod_cast hlt
      have h4 : ((min u₁ v₁ : ℤ) : ℝ) ≤ (u₁ : ℝ) := by exact_mod_cast min_le_left u₁ v₁
      have h5 : ((min u₁ v₁ : ℤ) : ℝ) ≤ (v₁ : ℝ) := by exact_mod_cast min_le_right u₁ v₁
      nlinarith
  let mkSeg64 : ℕ → ℕ × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
    fun e =>
      let q₀ := planarConwayQ4.getD e (0, 0, 0)
      let q₁ := planarConwayQ4.getD ((e + 1) % 78) (0, 0, 0)
      (e,
       (15 * q₀.1 + q₁.1, 15 * q₀.2.1 + q₁.2.1),
       (q₀.1 + 15 * q₁.1, q₀.2.1 + 15 * q₁.2.1),
       (q₀.1, q₀.2.1),
       (q₁.1, q₁.2.1))
  let pairOk : (ℕ × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) →
               (ℕ × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) → Bool :=
    fun s₁ s₂ =>
      decide (s₁.1 = s₂.1) ||
      sepSeg2D s₁.2.1 s₁.2.2.1 s₂.2.1 s₂.2.2.1 ||
      (decide (s₁.1 ∈ passEdges) &&
       decide (s₂.1 ∈ passEdges) &&
       decide (s₁.2.2.2.1.1 + s₁.2.2.2.2.1 = s₂.2.2.2.1.1 + s₂.2.2.2.2.1) &&
       decide (s₁.2.2.2.1.2 + s₁.2.2.2.2.2 = s₂.2.2.2.1.2 + s₂.2.2.2.2.2) &&
       decide ((s₁.2.2.2.2.1 - s₁.2.2.2.1.1) * (s₂.2.2.2.2.2 - s₂.2.2.2.1.2) -
               (s₁.2.2.2.2.2 - s₁.2.2.2.1.2) * (s₂.2.2.2.2.1 - s₂.2.2.2.1.1) ≠ 0))
  let segs64 := (List.range 78).map mkSeg64
  have hSegsCert : segs64.all (fun s₁ => segs64.all (fun s₂ => pairOk s₁ s₂)) = true := by
    decide
  have hTruncInter : ∀ (e₁ e₂ : ℕ) (α₁ α₂ : ℝ),
      e₁ < 78 → e₂ < 78 → e₁ ≠ e₂ →
      1 / 16 ≤ α₁ → α₁ ≤ 15 / 16 →
      1 / 16 ≤ α₂ → α₂ ≤ 15 / 16 →
      projXY (plCurve planarConwayKnot.vertices ((e₁ : ℝ) + α₁)) =
        projXY (plCurve planarConwayKnot.vertices ((e₂ : ℝ) + α₂)) →
      α₁ = 1 / 2 ∧ e₁ ∈ passEdges := by
    intro e₁ e₂ α₁ α₂ he₁ he₂ hne hα₁_lo hα₁_hi hα₂_lo hα₂_hi hEqXY
    have hMem₁ : mkSeg64 e₁ ∈ segs64 :=
      List.mem_map_of_mem (List.mem_range.mpr he₁)
    have hMem₂ : mkSeg64 e₂ ∈ segs64 :=
      List.mem_map_of_mem (List.mem_range.mpr he₂)
    have hPair : pairOk (mkSeg64 e₁) (mkSeg64 e₂) = true :=
      (List.all_eq_true.mp ((List.all_eq_true.mp hSegsCert) _ hMem₁)) _ hMem₂
    rw [hPlCurveQ4 e₁ he₁ α₁ (by linarith) (by linarith),
        hPlCurveQ4 e₂ he₂ α₂ (by linarith) (by linarith)] at hEqXY
    set q₁₀ := planarConwayQ4.getD e₁ (0, 0, 0)
    set q₁₁ := planarConwayQ4.getD ((e₁ + 1) % 78) (0, 0, 0)
    set q₂₀ := planarConwayQ4.getD e₂ (0, 0, 0)
    set q₂₁ := planarConwayQ4.getD ((e₂ + 1) % 78) (0, 0, 0)
    have hX : (1 - α₁) * ((q₁₀.1 : ℝ) / 4) + α₁ * ((q₁₁.1 : ℝ) / 4) =
        (1 - α₂) * ((q₂₀.1 : ℝ) / 4) + α₂ * ((q₂₁.1 : ℝ) / 4) := by
      have h0 := congrArg Prod.fst hEqXY
      simpa only [projXY, q4ToR3, hlinR3, hmk0] using h0
    have hY : (1 - α₁) * ((q₁₀.2.1 : ℝ) / 4) + α₁ * ((q₁₁.2.1 : ℝ) / 4) =
        (1 - α₂) * ((q₂₀.2.1 : ℝ) / 4) + α₂ * ((q₂₁.2.1 : ℝ) / 4) := by
      have h1 := congrArg Prod.snd hEqXY
      simpa only [projXY, q4ToR3, hlinR3, hmk1] using h1
    let θ₁ : ℝ := (16 * α₁ - 1) / 14
    let θ₂ : ℝ := (16 * α₂ - 1) / 14
    let a₁ : ℤ × ℤ := (15 * q₁₀.1 + q₁₁.1, 15 * q₁₀.2.1 + q₁₁.2.1)
    let b₁ : ℤ × ℤ := (q₁₀.1 + 15 * q₁₁.1, q₁₀.2.1 + 15 * q₁₁.2.1)
    let a₂ : ℤ × ℤ := (15 * q₂₀.1 + q₂₁.1, 15 * q₂₀.2.1 + q₂₁.2.1)
    let b₂ : ℤ × ℤ := (q₂₀.1 + 15 * q₂₁.1, q₂₀.2.1 + 15 * q₂₁.2.1)
    have h64X : (1 - θ₁) * (a₁.1 : ℝ) + θ₁ * (b₁.1 : ℝ) =
        (1 - θ₂) * (a₂.1 : ℝ) + θ₂ * (b₂.1 : ℝ) := by
      dsimp only [θ₁, θ₂, a₁, b₁, a₂, b₂]
      push_cast
      linarith [hX]
    have h64Y : (1 - θ₁) * (a₁.2 : ℝ) + θ₁ * (b₁.2 : ℝ) =
        (1 - θ₂) * (a₂.2 : ℝ) + θ₂ * (b₂.2 : ℝ) := by
      dsimp only [θ₁, θ₂, a₁, b₁, a₂, b₂]
      push_cast
      linarith [hY]
    have hNoSep : sepSeg2D a₁ b₁ a₂ b₂ = false := by
      by_contra hSepTrue
      have hSep : sepSeg2D a₁ b₁ a₂ b₂ = true := by
        cases hval : sepSeg2D a₁ b₁ a₂ b₂ <;> simp_all
      dsimp only [sepSeg2D] at hSep
      simp only [Bool.or_eq_true] at hSep
      rcases hSep with ((hS | hS) | hS) | hS <;>
        exact hSepDirSound _ _ a₁ b₁ a₂ b₂ θ₁ θ₂ hS
          (by dsimp [θ₁]; linarith) (by dsimp [θ₁]; linarith)
          (by dsimp [θ₂]; linarith) (by dsimp [θ₂]; linarith) h64X h64Y
    dsimp only [pairOk, mkSeg64] at hPair
    change (decide (e₁ = e₂) || sepSeg2D a₁ b₁ a₂ b₂ || _) = true at hPair
    have hDecNe : decide (e₁ = e₂) = false := decide_eq_false hne
    rw [hDecNe, hNoSep] at hPair
    simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hPair
    rcases hPair with ⟨⟨⟨⟨he₁_mem, _he₂_mem⟩, hMidX_int⟩, hMidY_int⟩, hDet_int⟩
    have hMidX : (q₁₀.1 : ℝ) + (q₁₁.1 : ℝ) = (q₂₀.1 : ℝ) + (q₂₁.1 : ℝ) := by
      exact_mod_cast hMidX_int
    have hMidY : (q₁₀.2.1 : ℝ) + (q₁₁.2.1 : ℝ) = (q₂₀.2.1 : ℝ) + (q₂₁.2.1 : ℝ) := by
      exact_mod_cast hMidY_int
    let dx₁ : ℝ := (q₁₁.1 : ℝ) - (q₁₀.1 : ℝ)
    let dy₁ : ℝ := (q₁₁.2.1 : ℝ) - (q₁₀.2.1 : ℝ)
    let dx₂ : ℝ := (q₂₁.1 : ℝ) - (q₂₀.1 : ℝ)
    let dy₂ : ℝ := (q₂₁.2.1 : ℝ) - (q₂₀.2.1 : ℝ)
    have hLinX : (2 * α₁ - 1) * dx₁ = (2 * α₂ - 1) * dx₂ := by
      dsimp only [dx₁, dx₂]; linarith [hX, hMidX]
    have hLinY : (2 * α₁ - 1) * dy₁ = (2 * α₂ - 1) * dy₂ := by
      dsimp only [dy₁, dy₂]; linarith [hY, hMidY]
    have hCramer : (2 * α₁ - 1) * (dx₁ * dy₂ - dy₁ * dx₂) = 0 := by
      calc (2 * α₁ - 1) * (dx₁ * dy₂ - dy₁ * dx₂)
          = ((2 * α₁ - 1) * dx₁) * dy₂ - ((2 * α₁ - 1) * dy₁) * dx₂ := by ring
        _ = ((2 * α₂ - 1) * dx₂) * dy₂ - ((2 * α₂ - 1) * dy₂) * dx₂ := by rw [hLinX, hLinY]
        _ = 0 := by ring
    have hDetNe : dx₁ * dy₂ - dy₁ * dx₂ ≠ 0 := by
      dsimp only [dx₁, dy₁, dx₂, dy₂]
      exact_mod_cast hDet_int
    have h2α₁ : 2 * α₁ - 1 = 0 := (mul_eq_zero.mp hCramer).resolve_right hDetNe
    exact ⟨by linarith, he₁_mem⟩

  
  have hTauArc : ∀ (a : ℕ), 1 ≤ a → a ≤ 22 →
      tau (a : ℤ) = (2 * Real.pi / 78) * ((passEdges.getD (a - 1) 0 : ℝ) + 1 / 2) := by
    intro a ha1 ha22
    dsimp only [tau]
    have hq : ((a : ℤ) - 1) / 22 = 0 := by omega
    have hr : (((a : ℤ) - 1) % 22).toNat = a - 1 := by omega
    rw [hq, hr]
    push_cast
    ring
  have hMidEval : ∀ (e : ℕ), e < 78 →
      let t₀ := (2 * Real.pi / 78) * ((e : ℝ) + 1 / 2)
      let q₀ := planarConwayQ4.getD e (0, 0, 0)
      let q₁ := planarConwayQ4.getD ((e + 1) % 78) (0, 0, 0)
      projXY (Ctilde.curve t₀) =
        (((q₀.1 + q₁.1 : ℤ) : ℝ) / 8, ((q₀.2.1 + q₁.2.1 : ℤ) : ℝ) / 8) ∧
      projZ (Ctilde.curve t₀) = ((q₀.2.2 + q₁.2.2 : ℤ) : ℝ) / 8 ∧
      deriv (projXY ∘ Ctilde.curve) t₀ =
        ((78 / (2 * Real.pi)) * (((q₁.1 - q₀.1 : ℤ) : ℝ) / 4),
         (78 / (2 * Real.pi)) * (((q₁.2.1 - q₀.2.1 : ℤ) : ℝ) / 4)) := by
    intro e he
    dsimp only []
    set t₀ : ℝ := (2 * Real.pi / 78) * ((e : ℝ) + 1 / 2)
    set q₀ := planarConwayQ4.getD e (0, 0, 0)
    set q₁ := planarConwayQ4.getD ((e + 1) % 78) (0, 0, 0)
    have ht₀_s : 78 * t₀ / (2 * Real.pi) = (e : ℝ) + 1 / 2 := hScale ((e : ℝ) + 1 / 2)
    have hCurve₀ : Ctilde.curve t₀ =
        (1 - (1 / 2 : ℝ)) • q4ToR3 q₀ + (1 / 2 : ℝ) • q4ToR3 q₁ := by
      have hm := hModel.2.2.1 (e : ℤ) t₀
        (by rw [ht₀_s]; push_cast; linarith)
        (by rw [ht₀_s]; push_cast; linarith)
      rw [hm, ht₀_s, hPlCurveQ4 e he (1 / 2) (by norm_num) (by norm_num)]
    refine ⟨?_, ?_, ?_⟩
    · apply Prod.ext
      · simp only [projXY, hCurve₀, q4ToR3, hlinR3, hmk0]; push_cast; ring
      · simp only [projXY, hCurve₀, q4ToR3, hlinR3, hmk1]; push_cast; ring
    · simp only [projZ, hCurve₀, q4ToR3, hlinR3, hmk2]; push_cast; ring
    · let mx : ℝ := (78 / (2 * Real.pi)) * (((q₁.1 - q₀.1 : ℤ) : ℝ) / 4)
      let my : ℝ := (78 / (2 * Real.pi)) * (((q₁.2.1 - q₀.2.1 : ℤ) : ℝ) / 4)
      let cx : ℝ := (q₀.1 : ℝ) / 4 - (e : ℝ) * (((q₁.1 - q₀.1 : ℤ) : ℝ) / 4)
      let cy : ℝ := (q₀.2.1 : ℝ) / 4 - (e : ℝ) * (((q₁.2.1 - q₀.2.1 : ℤ) : ℝ) / 4)
      let f_aff : ℝ → ℝ × ℝ := fun t => (t * mx + cx, t * my + cy)
      let U : Set ℝ := {t : ℝ |
        (e : ℝ) + 1 / 16 < 78 * t / (2 * Real.pi) ∧
        78 * t / (2 * Real.pi) < (e : ℝ) + 15 / 16}
      have hContS : Continuous (fun t : ℝ => 78 * t / (2 * Real.pi)) :=
        (continuous_const.mul continuous_id).div_const _
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const hContS).inter (isOpen_lt hContS continuous_const)
      have ht₀_U : t₀ ∈ U := by
        simp only [U, Set.mem_setOf_eq, ht₀_s]
        constructor <;> linarith
      have hEqU : ∀ t ∈ U, (projXY ∘ Ctilde.curve) t = f_aff t := by
        intro t ht
        simp only [U, Set.mem_setOf_eq] at ht
        let α : ℝ := 78 * t / (2 * Real.pi) - (e : ℝ)
        have hs_eq : 78 * t / (2 * Real.pi) = (e : ℝ) + α := by dsimp [α]; ring
        have hm := hModel.2.2.1 (e : ℤ) t
          (by push_cast; linarith [ht.1])
          (by push_cast; linarith [ht.2])
        rw [Function.comp_apply, hm, hs_eq,
            hPlCurveQ4 e he α (by dsimp [α]; linarith [ht.1]) (by dsimp [α]; linarith [ht.2])]
        apply Prod.ext
        · simp only [projXY, q4ToR3, hlinR3, hmk0, f_aff, mx, cx, α]
          push_cast
          ring
        · simp only [projXY, q4ToR3, hlinR3, hmk1, f_aff, my, cy, α]
          push_cast
          ring
      have hEvEq : (projXY ∘ Ctilde.curve) =ᶠ[nhds t₀] f_aff :=
        Filter.eventuallyEq_of_mem (hU_open.mem_nhds ht₀_U) hEqU
      have hDx : HasDerivAt (fun t : ℝ => t * mx + cx) mx t₀ := by
        simpa only [one_mul, id_eq] using ((hasDerivAt_id t₀).mul_const mx).add_const cx
      have hDy : HasDerivAt (fun t : ℝ => t * my + cy) my t₀ := by
        simpa only [one_mul, id_eq] using ((hasDerivAt_id t₀).mul_const my).add_const cy
      rw [hEvEq.deriv_eq, (hDx.prodMk hDy).deriv]
  let checkCrossing : ℕ → Bool := fun r =>
    let c := conwayDiagram.getD r (0, 0, 0, 0, false)
    let au := c.1
    let ao := crossingOverIn c
    let eu := passEdges.getD (au - 1) 0
    let eo := passEdges.getD (ao - 1) 0
    let qu₀ := planarConwayQ4.getD eu (0, 0, 0)
    let qu₁ := planarConwayQ4.getD ((eu + 1) % 78) (0, 0, 0)
    let qo₀ := planarConwayQ4.getD eo (0, 0, 0)
    let qo₁ := planarConwayQ4.getD ((eo + 1) % 78) (0, 0, 0)
    let det16 : ℤ :=
      (qo₁.1 - qo₀.1) * (qu₁.2.1 - qu₀.2.1) - (qo₁.2.1 - qo₀.2.1) * (qu₁.1 - qu₀.1)
    decide (1 ≤ au) && decide (au ≤ 22) &&
    decide (1 ≤ ao) && decide (ao ≤ 22) &&
    decide (eu < 78) && decide (eo < 78) &&
    decide (qu₀.1 + qu₁.1 = qo₀.1 + qo₁.1) &&
    decide (qu₀.2.1 + qu₁.2.1 = 8 * (r : ℤ) + 4) &&
    decide (qo₀.2.1 + qo₁.2.1 = 8 * (r : ℤ) + 4) &&
    decide (qu₀.2.2 + qu₁.2.2 < qo₀.2.2 + qo₁.2.2) &&
    (if crossingIsPos c then decide (0 < det16) else decide (det16 < 0))
  have hCrossCert : (List.range 11).all checkCrossing = true := by
    decide
  have hUnderY : ∀ (r : Fin conwayDiagram.length),
      (projXY (Ctilde.curve (tau ((conwayDiagram[r.val]'r.isLt).1 : ℤ)))).2 =
        ((8 * (r.val : ℤ) + 4 : ℤ) : ℝ) / 8 := by
    intro r
    have hr11 : r.val < 11 := r.isLt
    have hOk : checkCrossing r.val = true :=
      (List.all_eq_true.mp hCrossCert) r.val (List.mem_range.mpr hr11)
    dsimp only [checkCrossing] at hOk
    rw [List.getD_eq_getElem conwayDiagram (0, 0, 0, 0, false) r.isLt] at hOk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
    rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hau1, hau22⟩, _hao1⟩, _hao22⟩, heu78⟩, _heo78⟩, _hX⟩, hYu⟩, _hYo⟩, _hZ⟩, _hDet⟩
    rw [hTauArc _ hau1 hau22, (hMidEval _ heu78).1, hYu]

  
  refine ⟨by decide, hModel.2.1, tau, hTauMono, hTauPer, ?_, ?_, ?_⟩
  · intro j k s hs t ht hEqXY
    by_contra hNotPer
    obtain ⟨e₁, e₂, α₁, α₂, m₁, m₂, he₁, he₂, hne, hα₁_lo, hα₁_hi, hα₂_lo, hα₂_hi,
      hs_eq, _ht_eq, hPlEq⟩ := hDoublePt s t hEqXY hNotPer
    obtain ⟨hα₁_half, he₁_pass⟩ :=
      hTruncInter e₁ e₂ α₁ α₂ he₁ he₂ hne hα₁_lo hα₁_hi hα₂_lo hα₂_hi hPlEq
    rw [hα₁_half] at hs_eq
    obtain ⟨a, rfl⟩ := hTauSurj s e₁ m₁ he₁_pass hs_eq
    have hja : j < a := hTauMono.lt_iff_lt.mp hs.1
    have haj1 : a < j + 1 := hTauMono.lt_iff_lt.mp hs.2
    omega
  · intro j k s hs hEqXY
    by_cases hPer : ∃ m : ℤ, s - tau k = (m : ℝ) * (2 * Real.pi)
    · obtain ⟨m, hm⟩ := hPer
      have hs_tau : s = tau (k + 22 * m) := by
        rw [hTauShift k m]
        linarith
      rw [hs_tau] at hs
      have hjk : j < k + 22 * m := hTauMono.lt_iff_lt.mp hs.1
      have hkj1 : k + 22 * m < j + 1 := hTauMono.lt_iff_lt.mp hs.2
      omega
    · obtain ⟨e₁, e₂, α₁, α₂, m₁, _m₂, he₁, he₂, hne, hα₁_lo, hα₁_hi, hα₂_lo, hα₂_hi,
        hs_eq, _ht_eq, hPlEq⟩ := hDoublePt s (tau k) hEqXY hPer
      obtain ⟨hα₁_half, he₁_pass⟩ :=
        hTruncInter e₁ e₂ α₁ α₂ he₁ he₂ hne hα₁_lo hα₁_hi hα₂_lo hα₂_hi hPlEq
      rw [hα₁_half] at hs_eq
      obtain ⟨a, rfl⟩ := hTauSurj s e₁ m₁ he₁_pass hs_eq
      have hja : j < a := hTauMono.lt_iff_lt.mp hs.1
      have haj1 : a < j + 1 := hTauMono.lt_iff_lt.mp hs.2
      omega
  · intro r
    dsimp only []
    have hr11 : r.val < 11 := r.isLt
    have hOk : checkCrossing r.val = true :=
      (List.all_eq_true.mp hCrossCert) r.val (List.mem_range.mpr hr11)
    dsimp only [checkCrossing] at hOk
    rw [List.getD_eq_getElem conwayDiagram (0, 0, 0, 0, false) r.isLt] at hOk
    set c := conwayDiagram[r.val]'r.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
    rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hau1, hau22⟩, hao1⟩, hao22⟩, heu78⟩, heo78⟩, hX⟩, hYu⟩, hYo⟩, hZ⟩, hDet⟩
    have hu_eq : tau (c.1 : ℤ) =
        (2 * Real.pi / 78) * ((passEdges.getD (c.1 - 1) 0 : ℝ) + 1 / 2) :=
      hTauArc c.1 hau1 hau22
    have ho_eq : tau (crossingOverIn c : ℤ) =
        (2 * Real.pi / 78) * ((passEdges.getD (crossingOverIn c - 1) 0 : ℝ) + 1 / 2) :=
      hTauArc (crossingOverIn c) hao1 hao22
    obtain ⟨hXY_u, hZ_u, hV_u⟩ := hMidEval (passEdges.getD (c.1 - 1) 0) heu78
    obtain ⟨hXY_o, hZ_o, hV_o⟩ := hMidEval (passEdges.getD (crossingOverIn c - 1) 0) heo78
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hu_eq, ho_eq, hXY_u, hXY_o, hX, hYu, hYo]
    · rw [hu_eq, ho_eq, hZ_u, hZ_o]
      have hZ_real : (( (planarConwayQ4.getD (passEdges.getD (c.1 - 1) 0) (0, 0, 0)).2.2 +
          (planarConwayQ4.getD ((passEdges.getD (c.1 - 1) 0 + 1) % 78) (0, 0, 0)).2.2 : ℤ) : ℝ) <
          (((planarConwayQ4.getD (passEdges.getD (crossingOverIn c - 1) 0) (0, 0, 0)).2.2 +
            (planarConwayQ4.getD ((passEdges.getD (crossingOverIn c - 1) 0 + 1) % 78) (0, 0, 0)).2.2 : ℤ) : ℝ) := by
        exact_mod_cast hZ
      linarith
    · intro r' hne_r hEqCross
      have hY_eq := congrArg Prod.snd hEqCross
      rw [hUnderY r, hUnderY r'] at hY_eq
      have hr_real : (r.val : ℝ) = (r'.val : ℝ) := by
        push_cast at hY_eq
        linarith
      have hr_nat : r.val = r'.val := Nat.cast_inj.mp hr_real
      exact hne_r (Fin.ext hr_nat.symm)
    · rw [hu_eq, ho_eq, hV_u, hV_o]
      set qu₀ := planarConwayQ4.getD (passEdges.getD (c.1 - 1) 0) (0, 0, 0)
      set qu₁ := planarConwayQ4.getD ((passEdges.getD (c.1 - 1) 0 + 1) % 78) (0, 0, 0)
      set qo₀ := planarConwayQ4.getD (passEdges.getD (crossingOverIn c - 1) 0) (0, 0, 0)
      set qo₁ := planarConwayQ4.getD ((passEdges.getD (crossingOverIn c - 1) 0 + 1) % 78) (0, 0, 0)
      set det16 : ℤ :=
        (qo₁.1 - qo₀.1) * (qu₁.2.1 - qu₀.2.1) - (qo₁.2.1 - qo₀.2.1) * (qu₁.1 - qu₀.1)
      have hDetEq :
          ((78 / (2 * Real.pi)) * (((qo₁.1 - qo₀.1 : ℤ) : ℝ) / 4)) *
            ((78 / (2 * Real.pi)) * (((qu₁.2.1 - qu₀.2.1 : ℤ) : ℝ) / 4)) -
          ((78 / (2 * Real.pi)) * (((qo₁.2.1 - qo₀.2.1 : ℤ) : ℝ) / 4)) *
            ((78 / (2 * Real.pi)) * (((qu₁.1 - qu₀.1 : ℤ) : ℝ) / 4)) =
          ((78 / (2 * Real.pi)) ^ 2 / 16) * (det16 : ℝ) := by
        dsimp only [det16]
        push_cast
        ring
      rw [hDetEq]
      have hFacPos : (0 : ℝ) < (78 / (2 * Real.pi)) ^ 2 / 16 := by positivity
      by_cases hPos : crossingIsPos c = true
      · rw [if_pos hPos] at hDet ⊢
        exact mul_pos hFacPos (by exact_mod_cast decide_eq_true_eq.mp hDet)
      · rw [if_neg hPos] at hDet ⊢
        exact mul_neg_of_pos_of_neg hFacPos (by exact_mod_cast decide_eq_true_eq.mp hDet)


theorem planar_conway_model_and_projection : planarConwayKnot.IsSimple ∧
    ValidRoundingRadius planarConwayKnot.vertices (1 / 16 : ℝ) ∧
    Set.UnorientedTopAmbIsotopic planarConwayKnot.image conwayKnot.image ∧
    ∃ Ctilde : Knot,
      Ctilde.curve = smoothCornerRound planarConwayKnot.vertices (1 / 16 : ℝ) ∧
      ProjectsDirectlyTo Ctilde conwayDiagram :=
by
  have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hmk_eq : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ,
      x₁ = x₂ → y₁ = y₂ → z₁ = z₂ →
      BraidClosure.mkR3 x₁ y₁ z₁ = BraidClosure.mkR3 x₂ y₂ z₂ := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  let mapState : StateQ4 → BraidClosure.State := fun s =>
    { pos := s.pos, vertices := s.vertices.map q4ToR3 }
  have hCross : ∀ (s : StateQ4) (w : ℤ) (k : ℕ),
      BraidClosure.applyCrossing (mapState s) w (-(k : ℝ)) (-((k : ℝ) + 1)) =
        mapState (applyCrossingQ4 s w k) := by
    intro s w k
    dsimp only [BraidClosure.applyCrossing, applyCrossingQ4, mapState]
    generalize w.natAbs = i
    split_ifs <;>
      simp only [List.map_append, List.map_cons, List.map_nil, BraidClosure.State.mk.injEq,
        List.append_cancel_left_eq, List.cons.injEq, and_true, true_and, q4ToR3]
    · refine ⟨?_, ?_, ?_⟩ <;> (apply hmk_eq <;> (push_cast; ring))
    · apply hmk_eq <;> (push_cast; ring)
    · apply hmk_eq <;> (push_cast; ring)
    · refine ⟨?_, ?_, ?_⟩ <;> (apply hmk_eq <;> (push_cast; ring))
    · apply hmk_eq <;> (push_cast; ring)
  have hWord : ∀ (ws : List ℤ) (s : StateQ4) (k : ℕ),
      BraidClosure.applyWord (mapState s) ws k = mapState (applyWordQ4 s ws k) := by
    intro ws
    induction ws with
    | nil =>
      intro s k
      rfl
    | cons w ws ih =>
      intro s k
      simp only [BraidClosure.applyWord, applyWordQ4, hCross]
      exact ih (applyCrossingQ4 s w k) (k + 1)
  have hPass : ∀ (word : List ℤ) (s : StateQ4),
      BraidClosure.onePass word (mapState s) = mapState (onePassQ4 word s) := by
    intro word s
    dsimp only [BraidClosure.onePass, onePassQ4]
    rw [hWord]
    dsimp only [mapState]
    split_ifs <;>
      simp only [List.map_append, List.map_cons, List.map_nil, BraidClosure.State.mk.injEq,
        List.append_cancel_left_eq, List.cons.injEq, and_true, true_and, q4ToR3]
    · refine ⟨?_, ?_⟩ <;> (apply hmk_eq <;> (push_cast; ring))
    · refine ⟨?_, ?_, ?_⟩ <;> (apply hmk_eq <;> (push_cast; ring))
  have hIter : ∀ (word : List ℤ) (fuel : ℕ) (s : StateQ4),
      BraidClosure.iterate word fuel (mapState s) = mapState (iterateQ4 word fuel s) := by
    intro word fuel
    induction fuel with
    | zero =>
      intro s
      rfl
    | succ f ih =>
      intro s
      simp only [BraidClosure.iterate, iterateQ4, hPass]
      dsimp only [mapState]
      split_ifs
      · rfl
      · exact ih (onePassQ4 word s)
  have hConwayQ4 : conwayKnot.vertices = conwayQ4.map q4ToR3 := by
    dsimp only [conwayKnot, braidClosure, conwayQ4, braidClosureQ4]
    have hlen : conwayBraidWord.length ≠ 0 := by decide
    simp only [hlen, ↓reduceIte]
    have hinit : ({ pos := 1, vertices := [BraidClosure.mkR3 1 0 0] } : BraidClosure.State) =
        mapState { pos := 1, vertices := [(4, 0, 0)] } := by
      dsimp only [mapState, q4ToR3, List.map_cons, List.map_nil]
      congr 2
      apply hmk_eq <;> norm_num
    rw [hinit, hIter]
  have hPlanarPt : ∀ q : ℤ × ℤ × ℤ,
      planarizeConwayVertex (q4ToR3 q) = q4ToR3 (planarizeQ4 q) := by
    rintro ⟨x4, y4, z4⟩
    dsimp only [planarizeConwayVertex, planarizeQ4, q4ToR3]
    rw [hmk0, hmk1, hmk2]
    by_cases hy : y4 = 400
    · subst hy
      have hZ : ((400 : ℤ) : ℝ) / 4 = 100 := by norm_num
      have hZb : ((400 : ℤ) == 400) = true := rfl
      simp only [hZ, hZb, ↓reduceIte]
      by_cases hz : -z4 = 44
      · have hz' : z4 = -44 := by omega
        subst hz'
        have hY : -(((-44 : ℤ) : ℝ) / 4) = 11 := by norm_num
        have hYb : (-(-44 : ℤ) == 44) = true := rfl
        simp only [hY, hYb, ↓reduceIte]
        apply hmk_eq <;> (push_cast; ring)
      · have hY : -((z4 : ℝ) / 4) ≠ 11 := by
          intro hEq
          have h1 : (z4 : ℝ) = ((-44 : ℤ) : ℝ) := by push_cast; linarith
          exact hz (by linarith [Int.cast_inj.mp h1])
        have hYb : (-z4 == 44) = false := beq_false_of_ne hz
        simp only [hY, hYb, ↓reduceIte, Bool.false_eq_true]
        apply hmk_eq <;> (push_cast; ring)
    · have hZ : ((y4 : ℝ) / 4) ≠ 100 := by
        intro hEq
        have h1 : (y4 : ℝ) = ((400 : ℤ) : ℝ) := by push_cast; linarith
        exact hy (Int.cast_inj.mp h1)
      have hZb : (y4 == 400) = false := beq_false_of_ne hy
      simp only [hZ, hZb, ↓reduceIte, Bool.false_eq_true]
      apply hmk_eq <;> (push_cast; ring)
  have hPlanarQ4 : planarConwayKnot.vertices = planarConwayQ4.map q4ToR3 := by
    dsimp only [planarConwayKnot, planarConwayQ4]
    rw [hConwayQ4, List.map_map, List.map_map]
    congr 1
    funext q
    exact hPlanarPt q
  obtain ⟨hSimple, hClear2D⟩ := planar_conway_simple_and_2d_clearance hPlanarQ4
  have hValid : ValidRoundingRadius planarConwayKnot.vertices (1 / 16 : ℝ) := by
    refine ⟨planarConwayKnot.three_le, by norm_num, by norm_num, ?_, ?_⟩
    · intro i j hij
      exact (hClear2D.1 i j hij).of_image
    · intro k j hjk hj1k
      exact (hClear2D.2 k j hjk hj1k).of_image
  have hTop : Set.UnorientedTopAmbIsotopic planarConwayKnot.image conwayKnot.image :=
    planar_conway_top_isotopic_to_conway hConwayQ4 hPlanarQ4
  obtain ⟨Ctilde, hModel⟩ := planar_conway_smooth_rounding_model hPlanarQ4 hSimple hValid
  have hProj : ProjectsDirectlyTo Ctilde conwayDiagram :=
    planar_conway_projects_directly hPlanarQ4 hClear2D Ctilde hModel
  exact ⟨hSimple, hValid, hTop, ⟨Ctilde, hModel.1, hProj⟩⟩


theorem domain_solid_torus_12tet_complex (M : ℕ) (hM : 10 ≤ M) :
    (∀ idx ∈ allPrismIndices M, 0 < tetDet (domTet M idx.1 idx.2.1 idx.2.2)) ∧
    IsPolyCellPartition (plSolidTorus (3 / 2))
      ((allPrismIndices M).map (fun idx => tetCell (domTet M idx.1 idx.2.1 idx.2.2))) ∧
    IsPolyCellPartition (plSolidTorus 1)
      ((allPrismIndices M).map (fun idx => truncTetCell (domTet M idx.1 idx.2.1 idx.2.2) idx.2.2 (2 / 3))) ∧
    IsPolyCellPartition (plSolidTorus (1 / 2))
      ((allPrismIndices M).map (fun idx => truncTetCell (domTet M idx.1 idx.2.1 idx.2.2) idx.2.2 (1 / 3))) ∧
    (∀ u : R3, u ∈ plCoreSquare ↔ ∃ k < M, u ∈ segment ℝ (domCorePt M k) (domCoreNextPt M k)) ∧
    (∀ k < M, ∀ u ∈ segment ℝ (domCorePt M k) (domCoreNextPt M k),
      u ∈ polyCellSet (tetCell (domTet M k ⟨0, by decide⟩ ⟨2, by decide⟩))) ∧
    (∀ (P_tgt : ℕ → R3) (Pc_tgt : ℕ → Fin 4 → R3),
      ∀ idx₁ ∈ allPrismIndices M, ∀ idx₂ ∈ allPrismIndices M, ∀ u : R3,
        u ∈ polyCellSet (tetCell (domTet M idx₁.1 idx₁.2.1 idx₁.2.2)) →
        u ∈ polyCellSet (tetCell (domTet M idx₂.1 idx₂.2.1 idx₂.2.2)) →
        tetAffineMap (domTet M idx₁.1 idx₁.2.1 idx₁.2.2)
          (prism12Tet (P_tgt (idx₁.1 % M)) (Pc_tgt (idx₁.1 % M))
            (P_tgt ((idx₁.1 + 1) % M)) (Pc_tgt ((idx₁.1 + 1) % M)) idx₁.2.1 idx₁.2.2) u =
        tetAffineMap (domTet M idx₂.1 idx₂.2.1 idx₂.2.2)
          (prism12Tet (P_tgt (idx₂.1 % M)) (Pc_tgt (idx₂.1 % M))
            (P_tgt ((idx₂.1 + 1) % M)) (Pc_tgt ((idx₂.1 + 1) % M)) idx₂.2.1 idx₂.2.2) u) :=
by
  have hS3_S4 :
      (∀ (T : Tet3), 0 < tetDet T →
        (∀ x : R3, tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 ∧
          x = tetBary0 T x • T.1 + tetBary1 T x • T.2.1 + tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2) ∧
        (∀ (b₀ b₁ b₂ b₃ : ℝ), b₀ + b₁ + b₂ + b₃ = 1 →
          let x := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
          tetBary0 T x = b₀ ∧ tetBary1 T x = b₁ ∧ tetBary2 T x = b₂ ∧ tetBary3 T x = b₃) ∧
        (∀ x : R3, x ∈ polyCellSet (tetCell T) ↔
          0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x) ∧
        (∀ x : R3, x ∈ interior (polyCellSet (tetCell T)) →
          0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x) ∧
        (interior (polyCellSet (tetCell T))).Nonempty ∧
        (∀ (m : Fin 3) (ratio : ℝ), 0 < ratio → ratio ≤ 1 →
          (interior (polyCellSet (truncTetCell T m ratio))).Nonempty) ∧
        (∀ (m : Fin 3) (ratio : ℝ) (x : R3),
          x ∈ polyCellSet (truncTetCell T m ratio) ↔
            x ∈ polyCellSet (tetCell T) ∧
            (if m.val = 2 then tetBary2 T x + tetBary3 T x else 1 - tetBary0 T x) ≤ ratio) ∧
        (∀ (P₀ : R3) (Pc : Fin 4 → R3) (Q₀ : R3) (Qc : Fin 4 → R3) (j : Fin 4) (m : Fin 3) (x : R3),
          tetAffineMap T (prism12Tet P₀ Pc Q₀ Qc j m) x =
            dom12_evalPrismWeights
              (dom12_baryPrismWeight j m (tetBary0 T x) (tetBary1 T x) (tetBary2 T x) (tetBary3 T x))
              P₀ Pc Q₀ Qc)) ∧
      (∀ (n : ℕ),
        (∀ u : R3, ((rotZ90)^[n]) (((dom12_rotZ90Inv)^[n]) u) = u ∧
          ((dom12_rotZ90Inv)^[n]) (((rotZ90)^[n]) u) = u) ∧
        (∀ u y : R3, ∀ α β : ℝ, ((rotZ90)^[n]) (α • u + β • y) = α • ((rotZ90)^[n]) u + β • ((rotZ90)^[n]) y) ∧
        (∀ u : R3, plTorusDist (((rotZ90)^[n]) u) = plTorusDist u ∧
          (((rotZ90)^[n]) u ∈ plCoreSquare ↔ u ∈ plCoreSquare) ∧
          dom12_crossR (((rotZ90)^[n]) u) = dom12_crossR u ∧
          (∀ r : Fin 4, dom12_crossMu (((rotZ90)^[n]) u) r = dom12_crossMu u r)) ∧
        (∀ T : Tet3, tetDet (dom12_rotTet n T) = tetDet T) ∧
        (∀ (T : Tet3) (x : R3),
          tetBary0 (dom12_rotTet n T) (((rotZ90)^[n]) x) = tetBary0 T x ∧
          tetBary1 (dom12_rotTet n T) (((rotZ90)^[n]) x) = tetBary1 T x ∧
          tetBary2 (dom12_rotTet n T) (((rotZ90)^[n]) x) = tetBary2 T x ∧
          tetBary3 (dom12_rotTet n T) (((rotZ90)^[n]) x) = tetBary3 T x) ∧
        (∀ (T : Tet3) (x : R3),
          (((rotZ90)^[n]) x ∈ polyCellSet (tetCell (dom12_rotTet n T)) ↔ x ∈ polyCellSet (tetCell T)) ∧
          (((rotZ90)^[n]) x ∈ interior (polyCellSet (tetCell (dom12_rotTet n T))) ↔
            x ∈ interior (polyCellSet (tetCell T))) ∧
          ∀ (m : Fin 3) (ratio : ℝ),
            (((rotZ90)^[n]) x ∈ polyCellSet (truncTetCell (dom12_rotTet n T) m ratio) ↔
              x ∈ polyCellSet (truncTetCell T m ratio)))) := by
    have hFin3Cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    have hFin4Cases : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    have hInnerEq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
      intro u v
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
      ring
    have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
    have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
    have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
    have hAddApp : ∀ (a b : R3) (i : Fin 3), (a + b) i = a i + b i := fun _ _ _ => rfl
    have hSubApp : ∀ (a b : R3) (i : Fin 3), (a - b) i = a i - b i := fun _ _ _ => rfl
    have hNegApp : ∀ (a : R3) (i : Fin 3), (-a) i = -a i := fun _ _ => rfl
    have hSmulApp : ∀ (c : ℝ) (a : R3) (i : Fin 3), (c • a) i = c * a i := fun _ _ _ => rfl
    have hStrictOpen : ∀ H : PolyCell3,
        IsOpen {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} := by
      intro H
      induction H with
      | nil =>
        have hEq : {x : R3 | ∀ p ∈ ([] : PolyCell3), inner ℝ p.1 x < p.2} = Set.univ := by
          ext x; simp
        rw [hEq]; exact isOpen_univ
      | cons p rest ih =>
        have hEq : {x : R3 | ∀ q ∈ p :: rest, inner ℝ q.1 x < q.2} =
            {x : R3 | inner ℝ p.1 x < p.2} ∩ {x : R3 | ∀ q ∈ rest, inner ℝ q.1 x < q.2} := by
          ext x; simp
        rw [hEq]
        exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih
    constructor
    · intro T hD
      have hD_ne : tetDet T ≠ 0 := ne_of_gt hD
      have hCramer :
          inner ℝ (tetNormal1 T) (T.2.1 - T.1) = tetDet T ∧
          inner ℝ (tetNormal2 T) (T.2.1 - T.1) = 0 ∧
          inner ℝ (tetNormal3 T) (T.2.1 - T.1) = 0 ∧
          inner ℝ (tetNormal1 T) (T.2.2.1 - T.1) = 0 ∧
          inner ℝ (tetNormal2 T) (T.2.2.1 - T.1) = tetDet T ∧
          inner ℝ (tetNormal3 T) (T.2.2.1 - T.1) = 0 ∧
          inner ℝ (tetNormal1 T) (T.2.2.2 - T.1) = 0 ∧
          inner ℝ (tetNormal2 T) (T.2.2.2 - T.1) = 0 ∧
          inner ℝ (tetNormal3 T) (T.2.2.2 - T.1) = tetDet T := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
          simp only [hInnerEq, tetNormal1, tetNormal2, tetNormal3, crossR3, tetDet, det3Vec,
            hMk0, hMk1, hMk2, hSubApp]
          ring
        }
      obtain ⟨h11, h21, h31, h12, h22, h32, h13, h23, h33⟩ := hCramer
      have hCramerCoord : ∀ (w : R3) (i : Fin 3),
          tetDet T * w i =
            inner ℝ (tetNormal1 T) w * (T.2.1 - T.1) i +
            inner ℝ (tetNormal2 T) w * (T.2.2.1 - T.1) i +
            inner ℝ (tetNormal3 T) w * (T.2.2.2 - T.1) i := by
        intro w i
        rcases hFin3Cases i with rfl | rfl | rfl <;> {
          simp only [hInnerEq, tetNormal1, tetNormal2, tetNormal3, crossR3, tetDet, det3Vec,
            hMk0, hMk1, hMk2, hSubApp]
          ring
        }
      have hBaryRecon : ∀ x : R3,
          tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 ∧
          x = tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
              tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 := by
        intro x
        constructor
        · dsimp only [tetBary0]; ring
        · ext i
          have hc := hCramerCoord (x - T.1) i
          simp only [hAddApp, hSmulApp, tetBary0, tetBary1, tetBary2, tetBary3]
          simp only [hSubApp] at hc
          field_simp [hD_ne]
          linarith
      have hBaryEval : ∀ (b₀ b₁ b₂ b₃ : ℝ), b₀ + b₁ + b₂ + b₃ = 1 →
          let x := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
          tetBary0 T x = b₀ ∧ tetBary1 T x = b₁ ∧ tetBary2 T x = b₂ ∧ tetBary3 T x = b₃ := by
        intro b₀ b₁ b₂ b₃ hsum
        dsimp only
        set x := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
        have hx_diff : x - T.1 = b₁ • (T.2.1 - T.1) + b₂ • (T.2.2.1 - T.1) + b₃ • (T.2.2.2 - T.1) := by
          have hb₀ : b₀ = 1 - b₁ - b₂ - b₃ := by linarith
          dsimp only [x]; rw [hb₀]; module
        have hb1 : tetBary1 T x = b₁ := by
          dsimp only [tetBary1]
          rw [hx_diff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
            inner_smul_right, h11, h12, h13]
          field_simp [hD_ne]; ring
        have hb2 : tetBary2 T x = b₂ := by
          dsimp only [tetBary2]
          rw [hx_diff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
            inner_smul_right, h21, h22, h23]
          field_simp [hD_ne]; ring
        have hb3 : tetBary3 T x = b₃ := by
          dsimp only [tetBary3]
          rw [hx_diff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
            inner_smul_right, h31, h32, h33]
          field_simp [hD_ne]; ring
        refine ⟨?_, hb1, hb2, hb3⟩
        dsimp only [tetBary0]; rw [hb1, hb2, hb3]; linarith
      have hInPair1 : ∀ x : R3, inner ℝ (-tetNormal1 T) x ≤ inner ℝ (-tetNormal1 T) T.1 ↔ 0 ≤ tetBary1 T x := by
        intro x
        rw [inner_neg_left, inner_neg_left, tetBary1, div_nonneg_iff]
        have hsub : inner ℝ (tetNormal1 T) (x - T.1) = inner ℝ (tetNormal1 T) x - inner ℝ (tetNormal1 T) T.1 :=
          inner_sub_right _ _ _
        constructor
        · intro h; left; exact ⟨by linarith, le_of_lt hD⟩
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
      have hInPair2 : ∀ x : R3, inner ℝ (-tetNormal2 T) x ≤ inner ℝ (-tetNormal2 T) T.1 ↔ 0 ≤ tetBary2 T x := by
        intro x
        rw [inner_neg_left, inner_neg_left, tetBary2, div_nonneg_iff]
        have hsub : inner ℝ (tetNormal2 T) (x - T.1) = inner ℝ (tetNormal2 T) x - inner ℝ (tetNormal2 T) T.1 :=
          inner_sub_right _ _ _
        constructor
        · intro h; left; exact ⟨by linarith, le_of_lt hD⟩
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
      have hInPair3 : ∀ x : R3, inner ℝ (-tetNormal3 T) x ≤ inner ℝ (-tetNormal3 T) T.1 ↔ 0 ≤ tetBary3 T x := by
        intro x
        rw [inner_neg_left, inner_neg_left, tetBary3, div_nonneg_iff]
        have hsub : inner ℝ (tetNormal3 T) (x - T.1) = inner ℝ (tetNormal3 T) x - inner ℝ (tetNormal3 T) T.1 :=
          inner_sub_right _ _ _
        constructor
        · intro h; left; exact ⟨by linarith, le_of_lt hD⟩
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
      have hNorm0Id : ∀ x : R3,
          inner ℝ (tetNormal0 T) x - inner ℝ (tetNormal0 T) T.1 =
            (1 - tetBary0 T x) * tetDet T := by
        intro x
        have hsub : inner ℝ (tetNormal0 T) x - inner ℝ (tetNormal0 T) T.1 =
            inner ℝ (tetNormal0 T) (x - T.1) := (inner_sub_right _ _ _).symm
        rw [hsub]
        dsimp only [tetNormal0, tetBary0, tetBary1, tetBary2, tetBary3]
        rw [inner_add_left, inner_add_left]
        field_simp [hD_ne]; ring
      have hTetCellIff : ∀ x : R3, x ∈ polyCellSet (tetCell T) ↔
          0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x := by
        intro x
        simp only [polyCellSet, tetCell, Set.mem_ofPred_eq, List.forall_mem_cons,
          hInPair1, hInPair2, hInPair3]
        have h0 : inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T ↔ 0 ≤ tetBary0 T x := by
          have hid := hNorm0Id x
          constructor
          · intro h
            have hmul : (0 : ℝ) ≤ tetBary0 T x * tetDet T := by linarith
            nlinarith
          · intro h
            have hmul : 0 ≤ tetBary0 T x * tetDet T := mul_nonneg h (le_of_lt hD)
            linarith
        rw [h0]
        tauto
      have hTruncIff : ∀ (m : Fin 3) (ratio : ℝ) (x : R3),
          x ∈ polyCellSet (truncTetCell T m ratio) ↔
            x ∈ polyCellSet (tetCell T) ∧
            (if m.val = 2 then tetBary2 T x + tetBary3 T x else 1 - tetBary0 T x) ≤ ratio := by
        intro m ratio x
        simp only [truncTetCell, polyCellSet, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
        constructor
        · intro h
          refine ⟨fun p hp => h p (Or.inl hp), ?_⟩
          have hcut := h _ (Or.inr rfl)
          dsimp only at hcut
          split_ifs at hcut ⊢ with hm2
          · have hid : inner ℝ (tetNormal2 T + tetNormal3 T) x - inner ℝ (tetNormal2 T + tetNormal3 T) T.1 =
                (tetBary2 T x + tetBary3 T x) * tetDet T := by
              rw [← inner_sub_right, inner_add_left]
              dsimp only [tetBary2, tetBary3]
              field_simp [hD_ne]
            have hle : (tetBary2 T x + tetBary3 T x) * tetDet T ≤ ratio * tetDet T := by linarith
            exact le_of_mul_le_mul_right hle hD
          · have hid := hNorm0Id x
            have hle : (1 - tetBary0 T x) * tetDet T ≤ ratio * tetDet T := by linarith
            exact le_of_mul_le_mul_right hle hD
        · rintro ⟨htet, hcut⟩ p (hp | rfl)
          · exact htet p hp
          · dsimp only
            split_ifs at hcut ⊢ with hm2
            · have hid : inner ℝ (tetNormal2 T + tetNormal3 T) x - inner ℝ (tetNormal2 T + tetNormal3 T) T.1 =
                  (tetBary2 T x + tetBary3 T x) * tetDet T := by
                rw [← inner_sub_right, inner_add_left]
                dsimp only [tetBary2, tetBary3]
                field_simp [hD_ne]
              have hmul : (tetBary2 T x + tetBary3 T x) * tetDet T ≤ ratio * tetDet T :=
                mul_le_mul_of_nonneg_right hcut (le_of_lt hD)
              linarith
            · have hid := hNorm0Id x
              have hmul : (1 - tetBary0 T x) * tetDet T ≤ ratio * tetDet T :=
                mul_le_mul_of_nonneg_right hcut (le_of_lt hD)
              linarith
      have hIntPos : ∀ x : R3, x ∈ interior (polyCellSet (tetCell T)) →
          0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x := by
        intro x hx
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        have hPerturb : ∀ v : R3, ∃ η : ℝ, 0 < η ∧ x + η • v ∈ polyCellSet (tetCell T) := by
          intro v
          have hden : 0 < 2 * (‖v‖ + 1) := by positivity
          let η : ℝ := ε / (2 * (‖v‖ + 1))
          have hη : 0 < η := div_pos hε hden
          refine ⟨η, hη, interior_subset (hBall ?_)⟩
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hη)]
          dsimp only [η]
          rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
          have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
          nlinarith
        obtain ⟨η₁, hη₁, hx₁⟩ := hPerturb (-(T.2.1 - T.1))
        obtain ⟨η₂, hη₂, hx₂⟩ := hPerturb (-(T.2.2.1 - T.1))
        obtain ⟨η₃, hη₃, hx₃⟩ := hPerturb (-(T.2.2.2 - T.1))
        obtain ⟨η₀, hη₀, hx₀⟩ := hPerturb (T.2.1 - T.1)
        have hb₁ := (hTetCellIff _).mp hx₁
        have hb₂ := (hTetCellIff _).mp hx₂
        have hb₃ := (hTetCellIff _).mp hx₃
        have hb₀ := (hTetCellIff _).mp hx₀
        have heq1 : tetBary1 T (x + η₁ • -(T.2.1 - T.1)) = tetBary1 T x - η₁ := by
          dsimp only [tetBary1]
          have hd : x + η₁ • -(T.2.1 - T.1) - T.1 = (x - T.1) - η₁ • (T.2.1 - T.1) := by module
          rw [hd, inner_sub_right, inner_smul_right, h11]; field_simp [hD_ne]
        have heq2 : tetBary2 T (x + η₂ • -(T.2.2.1 - T.1)) = tetBary2 T x - η₂ := by
          dsimp only [tetBary2]
          have hd : x + η₂ • -(T.2.2.1 - T.1) - T.1 = (x - T.1) - η₂ • (T.2.2.1 - T.1) := by module
          rw [hd, inner_sub_right, inner_smul_right, h22]; field_simp [hD_ne]
        have heq3 : tetBary3 T (x + η₃ • -(T.2.2.2 - T.1)) = tetBary3 T x - η₃ := by
          dsimp only [tetBary3]
          have hd : x + η₃ • -(T.2.2.2 - T.1) - T.1 = (x - T.1) - η₃ • (T.2.2.2 - T.1) := by module
          rw [hd, inner_sub_right, inner_smul_right, h33]; field_simp [hD_ne]
        have heq0 : tetBary0 T (x + η₀ • (T.2.1 - T.1)) = tetBary0 T x - η₀ := by
          dsimp only [tetBary0, tetBary1, tetBary2, tetBary3]
          have hd : x + η₀ • (T.2.1 - T.1) - T.1 = (x - T.1) + η₀ • (T.2.1 - T.1) := by module
          rw [hd, inner_add_right, inner_add_right, inner_add_right,
            inner_smul_right, inner_smul_right, inner_smul_right, h11, h21, h31]
          field_simp [hD_ne]; ring
        refine ⟨by linarith [hb₀.1], by linarith [hb₁.2.1], by linarith [hb₂.2.2.1], by linarith [hb₃.2.2.2]⟩
      have hTruncNonempty : ∀ (m : Fin 3) (ratio : ℝ), 0 < ratio → ratio ≤ 1 →
          (interior (polyCellSet (truncTetCell T m ratio))).Nonempty := by
        intro m ratio hr0 hr1
        let θ : ℝ := ratio / 2
        have hθ0 : 0 < θ := by dsimp only [θ]; linarith
        have hθ1 : θ ≤ 1 / 2 := by dsimp only [θ]; linarith
        let b₀ : ℝ := if m.val = 2 then (1 - θ) / 2 else 1 - θ
        let b₁ : ℝ := if m.val = 2 then (1 - θ) / 2 else θ / 3
        let b₂ : ℝ := if m.val = 2 then θ / 2 else θ / 3
        let b₃ : ℝ := if m.val = 2 then θ / 2 else θ / 3
        have hb_sum : b₀ + b₁ + b₂ + b₃ = 1 := by
          dsimp only [b₀, b₁, b₂, b₃]; split_ifs <;> ring
        have hb_pos : 0 < b₀ ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧
            (if m.val = 2 then b₂ + b₃ else 1 - b₀) < ratio := by
          dsimp only [b₀, b₁, b₂, b₃, θ]; split_ifs <;> refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
        let c := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
        obtain ⟨hc0, hc1, hc2, hc3⟩ := hBaryEval b₀ b₁ b₂ b₃ hb_sum
        have hc_strict : c ∈ {x : R3 | ∀ p ∈ truncTetCell T m ratio, inner ℝ p.1 x < p.2} := by
          intro p hp
          simp only [truncTetCell, tetCell, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hp
          rcases hp with (rfl | rfl | rfl | rfl) | rfl
          · rw [inner_neg_left, inner_neg_left]
            have hsub : inner ℝ (tetNormal1 T) c - inner ℝ (tetNormal1 T) T.1 = b₁ * tetDet T := by
              rw [← inner_sub_right]; have : inner ℝ (tetNormal1 T) (c - T.1) / tetDet T = b₁ := hc1
              field_simp [hD_ne] at this; linarith
            nlinarith [hb_pos.2.1]
          · rw [inner_neg_left, inner_neg_left]
            have hsub : inner ℝ (tetNormal2 T) c - inner ℝ (tetNormal2 T) T.1 = b₂ * tetDet T := by
              rw [← inner_sub_right]; have : inner ℝ (tetNormal2 T) (c - T.1) / tetDet T = b₂ := hc2
              field_simp [hD_ne] at this; linarith
            nlinarith [hb_pos.2.2.1]
          · rw [inner_neg_left, inner_neg_left]
            have hsub : inner ℝ (tetNormal3 T) c - inner ℝ (tetNormal3 T) T.1 = b₃ * tetDet T := by
              rw [← inner_sub_right]; have : inner ℝ (tetNormal3 T) (c - T.1) / tetDet T = b₃ := hc3
              field_simp [hD_ne] at this; linarith
            nlinarith [hb_pos.2.2.2.1]
          · have hid := hNorm0Id c
            rw [hc0] at hid
            nlinarith [hb_pos.1]
          · dsimp only
            split_ifs with hm2
            · have hcut_lt : b₂ + b₃ < ratio := by simpa [hm2] using hb_pos.2.2.2.2
              have hid : inner ℝ (tetNormal2 T + tetNormal3 T) c - inner ℝ (tetNormal2 T + tetNormal3 T) T.1 =
                  (tetBary2 T c + tetBary3 T c) * tetDet T := by
                rw [← inner_sub_right, inner_add_left]
                dsimp only [tetBary2, tetBary3]; field_simp [hD_ne]
              have hc2' : tetBary2 T c = b₂ := hc2
              have hc3' : tetBary3 T c = b₃ := hc3
              rw [hc2', hc3'] at hid
              nlinarith
            · have hcut_lt : 1 - b₀ < ratio := by simpa [hm2] using hb_pos.2.2.2.2
              have hid := hNorm0Id c
              rw [hc0] at hid
              nlinarith
        have hSub : {x : R3 | ∀ p ∈ truncTetCell T m ratio, inner ℝ p.1 x < p.2} ⊆
            polyCellSet (truncTetCell T m ratio) := fun x hx p hp => le_of_lt (hx p hp)
        exact ⟨c, interior_maximal hSub (hStrictOpen _) hc_strict⟩
      have hTetNonempty : (interior (polyCellSet (tetCell T))).Nonempty := by
        obtain ⟨c, hc⟩ := hTruncNonempty 0 1 (by norm_num) (by norm_num)
        have hSub : polyCellSet (truncTetCell T 0 1) ⊆ polyCellSet (tetCell T) :=
          fun x hx p hp => hx p (List.mem_append_left _ hp)
        exact ⟨c, interior_mono hSub hc⟩
      have hAffFormula : ∀ (P₀ : R3) (Pc : Fin 4 → R3) (Q₀ : R3) (Qc : Fin 4 → R3)
          (j : Fin 4) (m : Fin 3) (x : R3),
          tetAffineMap T (prism12Tet P₀ Pc Q₀ Qc j m) x =
            dom12_evalPrismWeights
              (dom12_baryPrismWeight j m (tetBary0 T x) (tetBary1 T x) (tetBary2 T x) (tetBary3 T x))
              P₀ Pc Q₀ Qc := by
        intro P₀ Pc Q₀ Qc j m x
        have hTetAff : ∀ S : Tet3, tetAffineMap T S x =
            tetBary0 T x • S.1 + tetBary1 T x • S.2.1 +
            tetBary2 T x • S.2.2.1 + tetBary3 T x • S.2.2.2 := by
          intro S
          change tetLinearPart T S x + (S.1 - tetLinearPart T S T.1) = _
          have hdiff : tetLinearPart T S x - tetLinearPart T S T.1 = tetLinearPart T S (x - T.1) :=
            (LinearMap.map_sub (tetLinearPart T S) x T.1).symm
          have hexp : tetLinearPart T S (x - T.1) =
              tetBary1 T x • (S.2.1 - S.1) + tetBary2 T x • (S.2.2.1 - S.1) +
              tetBary3 T x • (S.2.2.2 - S.1) := rfl
          have hrearr : tetLinearPart T S x + (S.1 - tetLinearPart T S T.1) =
              S.1 + (tetLinearPart T S x - tetLinearPart T S T.1) := by abel
          rw [hrearr, hdiff, hexp]
          dsimp only [tetBary0]; module
        rw [hTetAff]
        let evalVtx : Bool × Option (Fin 4) → R3 := fun v =>
          match v with
          | (false, none) => P₀
          | (false, some r) => Pc r
          | (true, none) => Q₀
          | (true, some r) => Qc r
        have hDelta : ∀ (v₀ : Bool × Option (Fin 4)) (c : ℝ),
            dom12_evalPrismWeights (fun v => if v = v₀ then c else 0) P₀ Pc Q₀ Qc = c • evalVtx v₀ := by
          intro v₀ c
          rcases v₀ with ⟨_ | _, _ | r⟩
          · simp [dom12_evalPrismWeights, evalVtx]
          · rcases hFin4Cases r with rfl | rfl | rfl | rfl <;>
            simp [dom12_evalPrismWeights, evalVtx]
          · simp [dom12_evalPrismWeights, evalVtx]
          · rcases hFin4Cases r with rfl | rfl | rfl | rfl <;>
            simp [dom12_evalPrismWeights, evalVtx]
        have hAddW : ∀ w₁ w₂ : Bool × Option (Fin 4) → ℝ,
            dom12_evalPrismWeights (fun v => w₁ v + w₂ v) P₀ Pc Q₀ Qc =
            dom12_evalPrismWeights w₁ P₀ Pc Q₀ Qc + dom12_evalPrismWeights w₂ P₀ Pc Q₀ Qc := by
          intro w₁ w₂
          dsimp only [dom12_evalPrismWeights]
          simp only [add_smul]; abel
        change tetBary0 T x • (prism12Tet P₀ Pc Q₀ Qc j m).1 +
            tetBary1 T x • (prism12Tet P₀ Pc Q₀ Qc j m).2.1 +
            tetBary2 T x • (prism12Tet P₀ Pc Q₀ Qc j m).2.2.1 +
            tetBary3 T x • (prism12Tet P₀ Pc Q₀ Qc j m).2.2.2 =
          dom12_evalPrismWeights (fun v =>
            (if v = (dom12_prismVtx j m).1 then tetBary0 T x else 0) +
            (if v = (dom12_prismVtx j m).2.1 then tetBary1 T x else 0) +
            (if v = (dom12_prismVtx j m).2.2.1 then tetBary2 T x else 0) +
            (if v = (dom12_prismVtx j m).2.2.2 then tetBary3 T x else 0)) P₀ Pc Q₀ Qc
        rw [hAddW, hAddW, hAddW, hDelta, hDelta, hDelta, hDelta]
        have hFin3Mk : ∀ m : Fin 3, m = ⟨0, by decide⟩ ∨ m = ⟨1, by decide⟩ ∨ m = ⟨2, by decide⟩ := by decide
        rcases hFin3Mk m with rfl | rfl | rfl <;> rfl
      exact ⟨hBaryRecon, hBaryEval, hTetCellIff, hIntPos, hTetNonempty, hTruncNonempty, hTruncIff, hAffFormula⟩
    · have hRotInv1 : ∀ u : R3, rotZ90 (dom12_rotZ90Inv u) = u ∧ dom12_rotZ90Inv (rotZ90 u) = u := by
        intro u; constructor <;> {
          ext i; rcases hFin3Cases i with rfl | rfl | rfl <;>
          simp [rotZ90, dom12_rotZ90Inv, BraidClosure.mkR3]
        }
      have hRotLin1 : ∀ u y : R3, ∀ α β : ℝ, rotZ90 (α • u + β • y) = α • rotZ90 u + β • rotZ90 y := by
        intro u y α β
        ext i
        rcases hFin3Cases i with rfl | rfl | rfl
        · simp [rotZ90, BraidClosure.mkR3, hAddApp, hSmulApp]; ring
        · simp [rotZ90, BraidClosure.mkR3, hAddApp, hSmulApp]
        · simp [rotZ90, BraidClosure.mkR3, hAddApp, hSmulApp]
      have hRotSub1 : ∀ u y : R3, rotZ90 (u - y) = rotZ90 u - rotZ90 y := by
        intro u y
        ext i
        rcases hFin3Cases i with rfl | rfl | rfl
        · simp [rotZ90, BraidClosure.mkR3, hSubApp]; ring
        · simp [rotZ90, BraidClosure.mkR3, hSubApp]
        · simp [rotZ90, BraidClosure.mkR3, hSubApp]
      have hRotNeg1 : ∀ u : R3, rotZ90 (-u) = -rotZ90 u := by
        intro u
        ext i; rcases hFin3Cases i with rfl | rfl | rfl <;>
        simp [rotZ90, BraidClosure.mkR3, hNegApp]
      have hRotInner1 : ∀ u v : R3, inner ℝ (rotZ90 u) (rotZ90 v) = inner ℝ u v := by
        intro u v
        simp only [hInnerEq, rotZ90, hMk0, hMk1, hMk2]; ring
      have hRotCross1 : ∀ u v : R3, crossR3 (rotZ90 u) (rotZ90 v) = rotZ90 (crossR3 u v) := by
        intro u v
        ext i; rcases hFin3Cases i with rfl | rfl | rfl <;>
        simp [rotZ90, crossR3, BraidClosure.mkR3] <;> ring
      have hRotDet1 : ∀ u v w : R3, det3Vec (rotZ90 u) (rotZ90 v) (rotZ90 w) = det3Vec u v w := by
        intro u v w
        simp only [det3Vec, rotZ90, hMk0, hMk1, hMk2]; ring
      have hRotMax1 : ∀ u : R3, max (|(rotZ90 u) 0|) (|(rotZ90 u) 1|) = max (|u 0|) (|u 1|) := by
        intro u
        simp only [rotZ90, hMk0, hMk1, abs_neg]
        exact max_comm _ _
      have hRotZ1 : ∀ u : R3, (rotZ90 u) 2 = u 2 := fun _ => rfl
      have hRotCrossProps1 : ∀ u : R3,
          plTorusDist (rotZ90 u) = plTorusDist u ∧
          (rotZ90 u ∈ plCoreSquare ↔ u ∈ plCoreSquare) ∧
          dom12_crossR (rotZ90 u) = dom12_crossR u ∧
          (∀ r : Fin 4, dom12_crossMu (rotZ90 u) r = dom12_crossMu u r) := by
        intro u
        have hw1 : dom12_crossW1 (rotZ90 u) = dom12_crossW1 u := by
          simp only [dom12_crossW1, hRotMax1]
        have hw2 : dom12_crossW2 (rotZ90 u) = dom12_crossW2 u := by
          simp only [dom12_crossW2, hRotZ1]
        have hR : dom12_crossR (rotZ90 u) = dom12_crossR u := by
          simp only [dom12_crossR, hw1, hw2]
        refine ⟨?_, ?_, hR, ?_⟩
        · simp only [plTorusDist, hRotMax1, hRotZ1]
        · simp only [plCoreSquare, Set.mem_ofPred_eq, hRotMax1, hRotZ1]
        · intro r; simp only [dom12_crossMu, hw1, hw2, hR]
      have hRotTet1 : ∀ T : Tet3,
          let T' := dom12_rotTet 1 T
          tetDet T' = tetDet T ∧
          tetNormal1 T' = rotZ90 (tetNormal1 T) ∧
          tetNormal2 T' = rotZ90 (tetNormal2 T) ∧
          tetNormal3 T' = rotZ90 (tetNormal3 T) ∧
          tetNormal0 T' = rotZ90 (tetNormal0 T) := by
        intro T
        dsimp only [dom12_rotTet]
        simp only [Function.iterate_one]
        have hn1 : tetNormal1 (rotZ90 T.1, rotZ90 T.2.1, rotZ90 T.2.2.1, rotZ90 T.2.2.2) = rotZ90 (tetNormal1 T) := by
          dsimp only [tetNormal1]; rw [← hRotSub1, ← hRotSub1, hRotCross1]
        have hn2 : tetNormal2 (rotZ90 T.1, rotZ90 T.2.1, rotZ90 T.2.2.1, rotZ90 T.2.2.2) = rotZ90 (tetNormal2 T) := by
          dsimp only [tetNormal2]; rw [← hRotSub1, ← hRotSub1, hRotCross1]
        have hn3 : tetNormal3 (rotZ90 T.1, rotZ90 T.2.1, rotZ90 T.2.2.1, rotZ90 T.2.2.2) = rotZ90 (tetNormal3 T) := by
          dsimp only [tetNormal3]; rw [← hRotSub1, ← hRotSub1, hRotCross1]
        refine ⟨?_, hn1, hn2, hn3, ?_⟩
        · dsimp only [tetDet]; rw [← hRotSub1, ← hRotSub1, ← hRotSub1, hRotDet1]
        · dsimp only [tetNormal0]; rw [hn1, hn2, hn3]
          have h1 := hRotLin1 (tetNormal1 T) (tetNormal2 T) 1 1
          have h2 := hRotLin1 (tetNormal1 T + tetNormal2 T) (tetNormal3 T) 1 1
          simp only [one_smul] at h1 h2
          rw [← h1, ← h2]
      have hContCoord : ∀ i : Fin 3, Continuous (fun u : R3 => u i) :=
        fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
      have hContRot : Continuous rotZ90 := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        rcases hFin3Cases i with rfl | rfl | rfl <;> dsimp [BraidClosure.mkR3]
        · exact (hContCoord 1).neg
        · exact hContCoord 0
        · exact hContCoord 2
      have hContRotInv : Continuous dom12_rotZ90Inv := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        rcases hFin3Cases i with rfl | rfl | rfl <;> dsimp [BraidClosure.mkR3]
        · exact hContCoord 1
        · exact (hContCoord 0).neg
        · exact hContCoord 2
      have hInvN : ∀ (n : ℕ) (u : R3), ((rotZ90)^[n]) (((dom12_rotZ90Inv)^[n]) u) = u ∧
          ((dom12_rotZ90Inv)^[n]) (((rotZ90)^[n]) u) = u := by
        intro n
        induction n with
        | zero => intro u; exact ⟨rfl, rfl⟩
        | succ k ih =>
          intro u
          constructor
          · rw [Function.iterate_succ_apply', Function.iterate_succ_apply, (ih _).1, (hRotInv1 u).1]
          · rw [Function.iterate_succ_apply', Function.iterate_succ_apply, (ih _).2, (hRotInv1 u).2]
      have hRotTetSucc : ∀ (k : ℕ) (T : Tet3),
          dom12_rotTet (k + 1) T = dom12_rotTet 1 (dom12_rotTet k T) := by
        intro k T
        dsimp only [dom12_rotTet]
        simp only [Function.iterate_succ_apply']
        rfl
      have hLinN : ∀ (n : ℕ) (u y : R3) (α β : ℝ),
          ((rotZ90)^[n]) (α • u + β • y) = α • ((rotZ90)^[n]) u + β • ((rotZ90)^[n]) y := by
        intro n
        induction n with
        | zero => intro u y α β; rfl
        | succ k ih =>
          intro u y α β
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
            ih, hRotLin1]
      have hPropsN : ∀ (n : ℕ) (u : R3),
          plTorusDist (((rotZ90)^[n]) u) = plTorusDist u ∧
          (((rotZ90)^[n]) u ∈ plCoreSquare ↔ u ∈ plCoreSquare) ∧
          dom12_crossR (((rotZ90)^[n]) u) = dom12_crossR u ∧
          (∀ r : Fin 4, dom12_crossMu (((rotZ90)^[n]) u) r = dom12_crossMu u r) := by
        intro n
        induction n with
        | zero => intro u; exact ⟨rfl, Iff.rfl, rfl, fun _ => rfl⟩
        | succ k ih =>
          intro u
          simp only [Function.iterate_succ_apply']
          obtain ⟨h1, h2, h3, h4⟩ := hRotCrossProps1 (((rotZ90)^[k]) u)
          obtain ⟨ih1, ih2, ih3, ih4⟩ := ih u
          exact ⟨h1.trans ih1, h2.trans ih2, h3.trans ih3, fun r => (h4 r).trans (ih4 r)⟩
      have hDetBaryCellN : ∀ (n : ℕ) (T : Tet3),
          tetDet (dom12_rotTet n T) = tetDet T ∧
          (∀ x : R3,
            tetBary0 (dom12_rotTet n T) (((rotZ90)^[n]) x) = tetBary0 T x ∧
            tetBary1 (dom12_rotTet n T) (((rotZ90)^[n]) x) = tetBary1 T x ∧
            tetBary2 (dom12_rotTet n T) (((rotZ90)^[n]) x) = tetBary2 T x ∧
            tetBary3 (dom12_rotTet n T) (((rotZ90)^[n]) x) = tetBary3 T x ∧
            (((rotZ90)^[n]) x ∈ polyCellSet (tetCell (dom12_rotTet n T)) ↔ x ∈ polyCellSet (tetCell T)) ∧
            (∀ (m : Fin 3) (ratio : ℝ),
              ((rotZ90)^[n]) x ∈ polyCellSet (truncTetCell (dom12_rotTet n T) m ratio) ↔
                x ∈ polyCellSet (truncTetCell T m ratio))) := by
        intro n
        induction n with
        | zero =>
          intro T
          exact ⟨rfl, fun x => ⟨rfl, rfl, rfl, rfl, Iff.rfl, fun _ _ => Iff.rfl⟩⟩
        | succ k ih =>
          intro T
          obtain ⟨ihDet, ihX⟩ := ih T
          rw [hRotTetSucc k T]
          set T_k := dom12_rotTet k T
          obtain ⟨hd1, hn1, hn2, hn3, hn0⟩ := hRotTet1 T_k
          refine ⟨hd1.trans ihDet, fun x => ?_⟩
          rw [Function.iterate_succ_apply']
          set y := ((rotZ90)^[k]) x
          obtain ⟨ihb0, ihb1, ihb2, ihb3, ihCell, ihTrunc⟩ := ihX x
          have hd_v0 : (dom12_rotTet 1 T_k).1 = rotZ90 T_k.1 := rfl
          have hb1 : tetBary1 (dom12_rotTet 1 T_k) (rotZ90 y) = tetBary1 T_k y := by
            dsimp only [tetBary1]; rw [hn1, hd1, hd_v0, ← hRotSub1, hRotInner1]
          have hb2 : tetBary2 (dom12_rotTet 1 T_k) (rotZ90 y) = tetBary2 T_k y := by
            dsimp only [tetBary2]; rw [hn2, hd1, hd_v0, ← hRotSub1, hRotInner1]
          have hb3 : tetBary3 (dom12_rotTet 1 T_k) (rotZ90 y) = tetBary3 T_k y := by
            dsimp only [tetBary3]; rw [hn3, hd1, hd_v0, ← hRotSub1, hRotInner1]
          have hb0 : tetBary0 (dom12_rotTet 1 T_k) (rotZ90 y) = tetBary0 T_k y := by
            dsimp only [tetBary0]; rw [hb1, hb2, hb3]
          have hCell1 : rotZ90 y ∈ polyCellSet (tetCell (dom12_rotTet 1 T_k)) ↔
              y ∈ polyCellSet (tetCell T_k) := by
            simp [polyCellSet, tetCell, Set.mem_ofPred_eq, hn1, hn2, hn3, hn0, hd1, hd_v0,
              ← hRotNeg1, hRotInner1]
          have hTrunc1 : ∀ (m : Fin 3) (ratio : ℝ),
              rotZ90 y ∈ polyCellSet (truncTetCell (dom12_rotTet 1 T_k) m ratio) ↔
                y ∈ polyCellSet (truncTetCell T_k m ratio) := by
            intro m ratio
            simp only [truncTetCell, polyCellSet, Set.mem_ofPred_eq, List.mem_append,
              List.mem_singleton]
            constructor
            · intro h p hp
              rcases hp with hp | rfl
              · exact (hCell1.mp (fun q hq => h q (Or.inl hq))) p hp
              · have hcut := h _ (Or.inr rfl)
                dsimp only at hcut ⊢
                split_ifs at hcut ⊢ with hm2
                · have hsum : tetNormal2 (dom12_rotTet 1 T_k) + tetNormal3 (dom12_rotTet 1 T_k) =
                      rotZ90 (tetNormal2 T_k + tetNormal3 T_k) := by
                    rw [hn2, hn3]; simpa [one_smul] using (hRotLin1 (tetNormal2 T_k) (tetNormal3 T_k) 1 1).symm
                  rw [hsum, hd_v0, hd1, hRotInner1, hRotInner1] at hcut
                  exact hcut
                · rw [hn0, hd_v0, hd1, hRotInner1, hRotInner1] at hcut
                  exact hcut
            · intro h p hp
              rcases hp with hp | rfl
              · exact (hCell1.mpr (fun q hq => h q (Or.inl hq))) p hp
              · have hcut := h _ (Or.inr rfl)
                dsimp only at hcut ⊢
                split_ifs at hcut ⊢ with hm2
                · have hsum : tetNormal2 (dom12_rotTet 1 T_k) + tetNormal3 (dom12_rotTet 1 T_k) =
                      rotZ90 (tetNormal2 T_k + tetNormal3 T_k) := by
                    rw [hn2, hn3]; simpa [one_smul] using (hRotLin1 (tetNormal2 T_k) (tetNormal3 T_k) 1 1).symm
                  rw [hsum, hd_v0, hd1, hRotInner1, hRotInner1]
                  exact hcut
                · rw [hn0, hd_v0, hd1, hRotInner1, hRotInner1]
                  exact hcut
          exact ⟨hb0.trans ihb0, hb1.trans ihb1, hb2.trans ihb2, hb3.trans ihb3,
            hCell1.trans ihCell, fun m ratio => (hTrunc1 m ratio).trans (ihTrunc m ratio)⟩
      intro n
      let rotHomeo : R3 ≃ₜ R3 := {
        toFun := (rotZ90)^[n]
        invFun := (dom12_rotZ90Inv)^[n]
        left_inv := fun u => (hInvN n u).2
        right_inv := fun u => (hInvN n u).1
        continuous_toFun := hContRot.iterate n
        continuous_invFun := hContRotInv.iterate n
      }
      refine ⟨hInvN n, hLinN n, hPropsN n, fun T => (hDetBaryCellN n T).1,
        fun T x => ⟨((hDetBaryCellN n T).2 x).1, ((hDetBaryCellN n T).2 x).2.1,
          ((hDetBaryCellN n T).2 x).2.2.1, ((hDetBaryCellN n T).2 x).2.2.2.1⟩,
        fun T x => ?_⟩
      have hPreEq : rotHomeo ⁻¹' polyCellSet (tetCell (dom12_rotTet n T)) = polyCellSet (tetCell T) := by
        ext z; exact ((hDetBaryCellN n T).2 z).2.2.2.2.1
      have hIntIff : ((rotZ90)^[n]) x ∈ interior (polyCellSet (tetCell (dom12_rotTet n T))) ↔
          x ∈ interior (polyCellSet (tetCell T)) := by
        change x ∈ rotHomeo ⁻¹' interior (polyCellSet (tetCell (dom12_rotTet n T))) ↔ _
        rw [rotHomeo.preimage_interior, hPreEq]
      exact ⟨((hDetBaryCellN n T).2 x).2.2.2.2.1, hIntIff, ((hDetBaryCellN n T).2 x).2.2.2.2.2⟩
  have hS5 : ∀ (a b : ℝ), -1 ≤ a → a < b → b ≤ 1 →
      (∀ (j : Fin 4) (m : Fin 3), 0 < tetDet (dom12_eastTet a b j m)) ∧
      (∀ (j : Fin 4) (m : Fin 3) (b₀ b₁ b₂ b₃ : ℝ),
        0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
        let T := dom12_eastTet a b j m
        let q := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
        q ∈ dom12_eastFrustum a b ∧
        ((0 < b₀ ∧ 0 < b₁) → (a * q 0 < q 1 ∧ q 1 < b * q 0)) ∧
        plTorusDist q = (3 / 2 : ℝ) * (if m.val = 2 then b₂ + b₃ else 1 - b₀) ∧
        (∀ v : Bool × Option (Fin 4),
          dom12_eastSliceWeight a b q v = dom12_baryPrismWeight j m b₀ b₁ b₂ b₃ v)) ∧
      (∀ q ∈ dom12_eastFrustum a b,
        ∃ (j : Fin 4) (m : Fin 3) (b₀ b₁ b₂ b₃ : ℝ),
          0 ≤ b₀ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ 0 ≤ b₃ ∧ b₀ + b₁ + b₂ + b₃ = 1 ∧
          q = (let T := dom12_eastTet a b j m; b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2)) ∧
      (∀ q ∈ dom12_eastFrustum a b,
        (q 1 = a * q 0 →
          dom12_eastSliceWeight a b q (false, none) = 1 - dom12_crossR q ∧
          (∀ r : Fin 4, dom12_eastSliceWeight a b q (false, some r) = dom12_crossMu q r) ∧
          dom12_eastSliceWeight a b q (true, none) = 0 ∧
          (∀ r : Fin 4, dom12_eastSliceWeight a b q (true, some r) = 0)) ∧
        (q 1 = b * q 0 →
          dom12_eastSliceWeight a b q (true, none) = 1 - dom12_crossR q ∧
          (∀ r : Fin 4, dom12_eastSliceWeight a b q (true, some r) = dom12_crossMu q r) ∧
          dom12_eastSliceWeight a b q (false, none) = 0 ∧
          (∀ r : Fin 4, dom12_eastSliceWeight a b q (false, some r) = 0))) ∧
      (∀ (j₁ j₂ : Fin 4) (m₁ m₂ : Fin 3) (b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : ℝ),
        (j₁, m₁) ≠ (j₂, m₂) →
        0 < b₀ → 0 < b₁ → 0 < b₂ → 0 < b₃ →
        0 < c₀ → 0 < c₁ → 0 < c₂ → 0 < c₃ →
        (∀ v : Bool × Option (Fin 4),
          dom12_baryPrismWeight j₁ m₁ b₀ b₁ b₂ b₃ v = dom12_baryPrismWeight j₂ m₂ c₀ c₁ c₂ c₃ v) →
        False) := by
    intro a b ha hab hb
    have hFin3Cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    have hFin3Mk : ∀ m : Fin 3, m = ⟨0, by decide⟩ ∨ m = ⟨1, by decide⟩ ∨ m = ⟨2, by decide⟩ := by decide
    let i0 : Fin 4 := ⟨0, by decide⟩
    let i1 : Fin 4 := ⟨1, by decide⟩
    let i2 : Fin 4 := ⟨2, by decide⟩
    let i3 : Fin 4 := ⟨3, by decide⟩
    have hFin4Cases : ∀ j : Fin 4, j = i0 ∨ j = i1 ∨ j = i2 ∨ j = i3 := by decide
    have hC0 : stdCorner2 i0 = (1, -1) ∧ nextCornerIdx i0 = i1 := ⟨rfl, by decide⟩
    have hC1 : stdCorner2 i1 = (1, 1) ∧ nextCornerIdx i1 = i2 := ⟨rfl, by decide⟩
    have hC2 : stdCorner2 i2 = (-1, 1) ∧ nextCornerIdx i2 = i3 := ⟨rfl, by decide⟩
    have hC3 : stdCorner2 i3 = (-1, -1) ∧ nextCornerIdx i3 = i0 := ⟨rfl, by decide⟩
    have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
    have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
    have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
    have hAddApp : ∀ (x y : R3) (i : Fin 3), (x + y) i = x i + y i := fun _ _ _ => rfl
    have hSubApp : ∀ (x y : R3) (i : Fin 3), (x - y) i = x i - y i := fun _ _ _ => rfl
    have hSmulApp : ∀ (c : ℝ) (x : R3) (i : Fin 3), (c • x) i = c * x i := fun _ _ _ => rfl
    have hba_pos : 0 < b - a := by linarith
    have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
    have hClampLo : ∀ x lo hi : ℝ, x ≤ lo → dom12_clamp x lo hi = lo := by
      intro x lo hi h1
      dsimp only [dom12_clamp]
      exact max_eq_left (le_trans (min_le_right hi x) h1)
    have hClampHi : ∀ x lo hi : ℝ, lo ≤ hi → hi ≤ x → dom12_clamp x lo hi = hi := by
      intro x lo hi h1 h2
      dsimp only [dom12_clamp]
      rw [min_eq_left h2, max_eq_right h1]
    have hClampMid : ∀ x lo hi : ℝ, lo ≤ x → x ≤ hi → dom12_clamp x lo hi = x := by
      intro x lo hi h1 h2
      dsimp only [dom12_clamp]
      rw [min_eq_right h2, max_eq_right h1]
    have hClampZero : ∀ x : ℝ, dom12_clamp x 0 0 = 0 := fun x =>
      le_antisymm (max_le le_rfl (min_le_left 0 x)) (le_max_left 0 _)
    have hXCorBounds : ∀ r : Fin 4, (1 / 2 : ℝ) ≤ dom12_xCor r ∧ dom12_xCor r ≤ 7 / 2 := by
      intro r
      rcases hFin4Cases r with rfl | rfl | rfl | rfl <;> (dsimp [dom12_xCor, stdCorner2, i0, i1, i2, i3]; norm_num)
    have hXCorPos : ∀ r : Fin 4, 0 < dom12_xCor r := fun r => by linarith [(hXCorBounds r).1]
    have hXCorNe : ∀ r : Fin 4, dom12_xCor r ≠ 0 := fun r => ne_of_gt (hXCorPos r)
    have hNextNe : ∀ j : Fin 4,
        nextCornerIdx j ≠ j ∧
        nextCornerIdx (nextCornerIdx j) ≠ j ∧
        nextCornerIdx (nextCornerIdx j) ≠ nextCornerIdx j := by decide
    have hPrism0 : ∀ (P₀ : R3) (Pc : Fin 4 → R3) (Q₀ : R3) (Qc : Fin 4 → R3) (j : Fin 4),
        prism12Tet P₀ Pc Q₀ Qc j ⟨0, by decide⟩ = (P₀, Qc (nextCornerIdx j), Pc j, Pc (nextCornerIdx j)) :=
      fun _ _ _ _ _ => rfl
    have hPrism1 : ∀ (P₀ : R3) (Pc : Fin 4 → R3) (Q₀ : R3) (Qc : Fin 4 → R3) (j : Fin 4),
        prism12Tet P₀ Pc Q₀ Qc j ⟨1, by decide⟩ = (P₀, Qc j, Pc j, Qc (nextCornerIdx j)) :=
      fun _ _ _ _ _ => rfl
    have hPrism2 : ∀ (P₀ : R3) (Pc : Fin 4 → R3) (Q₀ : R3) (Qc : Fin 4 → R3) (j : Fin 4),
        prism12Tet P₀ Pc Q₀ Qc j ⟨2, by decide⟩ = (P₀, Q₀, Qc j, Qc (nextCornerIdx j)) :=
      fun _ _ _ _ _ => rfl
    have hEastDet : ∀ (j : Fin 4) (m : Fin 3), 0 < tetDet (dom12_eastTet a b j m) := by
      intro j m
      rcases hFin4Cases j with rfl | rfl | rfl | rfl <;>
      rcases hFin3Mk m with rfl | rfl | rfl <;> {
        dsimp only [dom12_eastTet]
        simp only [hPrism0, hPrism1, hPrism2, dom12_eastCore, dom12_eastCorner,
          stdCorner2, nextCornerIdx, tetDet, det3Vec, i0, i1, i2, i3, hSubApp, hMk0, hMk1, hMk2]
        linarith
      }
    have hCrossQuad : ∀ (j : Fin 4) (μc μ₁ μ₂ : ℝ) (q : R3),
        0 ≤ μc → 0 ≤ μ₁ → 0 ≤ μ₂ → μc + μ₁ + μ₂ = 1 →
        q 0 = 2 * μc + dom12_xCor j * μ₁ + dom12_xCor (nextCornerIdx j) * μ₂ →
        |q 1| ≤ q 0 →
        q 2 = -(3 / 2 : ℝ) * ((stdCorner2 j).2 * μ₁ + (stdCorner2 (nextCornerIdx j)).2 * μ₂) →
        (1 / 2 : ℝ) ≤ q 0 ∧ q 0 ≤ 7 / 2 ∧ |q 2| ≤ 3 / 2 ∧
        dom12_crossR q = μ₁ + μ₂ ∧
        plTorusDist q = (3 / 2 : ℝ) * (μ₁ + μ₂) ∧
        (∀ r : Fin 4, dom12_crossMu q r =
          if r = j then μ₁ else if r = nextCornerIdx j then μ₂ else 0) ∧
        dom12_xCor i0 * dom12_crossMu q i0 + dom12_xCor i1 * dom12_crossMu q i1 +
        dom12_xCor i2 * dom12_crossMu q i2 + dom12_xCor i3 * dom12_crossMu q i3 =
          dom12_xCor j * μ₁ + dom12_xCor (nextCornerIdx j) * μ₂ := by
      intro j μc μ₁ μ₂ q hμc hμ1 hμ2 hsum hq0 hq1 hq2
      have hx1 := hXCorBounds j
      have hx2 := hXCorBounds (nextCornerIdx j)
      have hq0_lo : (1 / 2 : ℝ) ≤ q 0 := by nlinarith
      have hq0_hi : q 0 ≤ 7 / 2 := by nlinarith
      have hmax : max (|q 0|) (|q 1|) = q 0 := by
        rw [abs_of_nonneg (by linarith)]
        exact max_eq_left hq1
      have hw1 : dom12_crossW1 q = (stdCorner2 j).1 * μ₁ + (stdCorner2 (nextCornerIdx j)).1 * μ₂ := by
        dsimp only [dom12_crossW1]
        rw [hmax, hq0]
        dsimp only [dom12_xCor]
        linarith
      have hw2 : dom12_crossW2 q = (stdCorner2 j).2 * μ₁ + (stdCorner2 (nextCornerIdx j)).2 * μ₂ := by
        dsimp only [dom12_crossW2]
        rw [hq2]; ring
      have hDistEq : plTorusDist q = (3 / 2 : ℝ) * dom12_crossR q := by
        dsimp only [plTorusDist, dom12_crossR]
        rw [hmax]
        have ha1 : |q 0 - 2| = (3 / 2 : ℝ) * |dom12_crossW1 q| := by
          have : q 0 - 2 = (3 / 2 : ℝ) * dom12_crossW1 q := by
            dsimp only [dom12_crossW1]; rw [hmax]; ring
          rw [this, abs_mul, abs_of_nonneg (by norm_num)]
        have ha2 : |q 2| = (3 / 2 : ℝ) * |dom12_crossW2 q| := by
          have : q 2 = -(3 / 2 : ℝ) * dom12_crossW2 q := by
            dsimp only [dom12_crossW2]; ring
          rw [this, abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
        rw [ha1, ha2, ← mul_max_of_nonneg _ _ (by norm_num)]
      have hQuadR : |q 2| ≤ 3 / 2 ∧ dom12_crossR q = μ₁ + μ₂ ∧
          (∀ r : Fin 4, dom12_crossMu q r =
            if r = j then μ₁ else if r = nextCornerIdx j then μ₂ else 0) := by
        rcases hFin4Cases j with rfl | rfl | rfl | rfl
        · have hw1' : dom12_crossW1 q = μ₁ + μ₂ := by
            rw [hw1, hC0.2, hC0.1, hC1.1]; ring
          have hw2' : dom12_crossW2 q = -μ₁ + μ₂ := by
            rw [hw2, hC0.2, hC0.1, hC1.1]; ring
          have hR : dom12_crossR q = μ₁ + μ₂ := by
            dsimp only [dom12_crossR]
            rw [hw1', hw2', abs_of_nonneg (by linarith : 0 ≤ μ₁ + μ₂)]
            exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
          refine ⟨?_, hR, ?_⟩
          · rw [hq2, hC0.2, hC0.1, hC1.1]; dsimp; rw [abs_le]; constructor <;> linarith
          · intro r
            rw [hC0.2]
            rcases hFin4Cases r with rfl | rfl | rfl | rfl
            · dsimp only [dom12_crossMu]; rw [hR, hw1', hw2', hC0.1]; dsimp
              rw [min_eq_right (by linarith)]; simp; ring
            · dsimp only [dom12_crossMu]; rw [hR, hw1', hw2', hC1.1]; dsimp
              rw [min_eq_right (by linarith)]; simp [show i1 ≠ i0 by decide]; ring
            · dsimp only [dom12_crossMu]; rw [hR, hw1', hw2', hC2.1]; dsimp
              rw [min_eq_left (by linarith)]; simp [show i2 ≠ i0 by decide, show i2 ≠ i1 by decide]
            · dsimp only [dom12_crossMu]; rw [hR, hw1', hw2', hC3.1]; dsimp
              rw [min_eq_left (by linarith)]; simp [show i3 ≠ i0 by decide, show i3 ≠ i1 by decide]
        · have hw1' : dom12_crossW1 q = μ₁ - μ₂ := by
            rw [hw1, hC1.2, hC1.1, hC2.1]; ring
          have hw2' : dom12_crossW2 q = μ₁ + μ₂ := by
            rw [hw2, hC1.2, hC1.1, hC2.1]; ring
          have hR : dom12_crossR q = μ₁ + μ₂ := by
            dsimp only [dom12_crossR]
            rw [hw1', hw2', abs_of_nonneg (by linarith : 0 ≤ μ₁ + μ₂)]
            exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
          refine ⟨?_, hR, ?_⟩
          · rw [hq2, hC1.2, hC1.1, hC2.1]; dsimp; rw [abs_le]; constructor <;> linarith
          · intro r
            rw [hC1.2]
            rcases hFin4Cases r with rfl | rfl | rfl | rfl
            · dsimp only [dom12_crossMu]; rw [hR, hw1', hw2', hC0.1]; dsimp
              rw [min_eq_right (by linarith)]; simp [show i0 ≠ i1 by decide, show i0 ≠ i2 by decide]
            · dsimp only [dom12_crossMu]; rw [hR, hw1', hw2', hC1.1]; dsimp
              rw [min_eq_left (by linarith)]; simp; ring
            · dsimp only [dom12_crossMu]; rw [hR, hw1', hw2', hC2.1]; dsimp
              rw [min_eq_left (by linarith)]; simp [show i2 ≠ i1 by decide]; ring
            · dsimp only [dom12_crossMu]; rw [hR, hw1', hw2', hC3.1]; dsimp
              rw [min_eq_right (by linarith)]; simp [show i3 ≠ i1 by decide, show i3 ≠ i2 by decide]
        · have hw1' : dom12_crossW1 q = -(μ₁ + μ₂) := by
            rw [hw1, hC2.2, hC2.1, hC3.1]; ring
          have hw2' : dom12_crossW2 q = μ₁ - μ₂ := by
            rw [hw2, hC2.2, hC2.1, hC3.1]; ring
          have hR : dom12_crossR q = μ₁ + μ₂ := by
            dsimp only [dom12_crossR]
            rw [hw1', hw2', abs_neg, abs_of_nonneg (by linarith : 0 ≤ μ₁ + μ₂)]
            exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
          refine ⟨?_, hR, ?_⟩
          · rw [hq2, hC2.2, hC2.1, hC3.1]; dsimp; rw [abs_le]; constructor <;> linarith
          · intro r
            rw [hC2.2]
            rcases hFin4Cases r with rfl | rfl | rfl | rfl
            · dsimp only [dom12_crossMu]; rw [hR, hw1', hw2', hC0.1]; dsimp
              rw [min_eq_left (by linarith)]; simp [show i0 ≠ i2 by decide, show i0 ≠ i3 by decide]
            · dsimp only [dom12_crossMu]; rw [hR, hw1', hw2', hC1.1]; dsimp
              rw [min_eq_left (by linarith)]; simp [show i1 ≠ i2 by decide, show i1 ≠ i3 by decide]
            · dsimp only [dom12_crossMu]; rw [hR, hw1', hw2', hC2.1]; dsimp
              rw [min_eq_right (by linarith)]; simp; ring
            · dsimp only [dom12_crossMu]; rw [hR, hw1', hw2', hC3.1]; dsimp
              rw [min_eq_right (by linarith)]; simp [show i3 ≠ i2 by decide]; ring
        · have hw1' : dom12_crossW1 q = -μ₁ + μ₂ := by
            rw [hw1, hC3.2, hC3.1, hC0.1]; ring
          have hw2' : dom12_crossW2 q = -(μ₁ + μ₂) := by
            rw [hw2, hC3.2, hC3.1, hC0.1]; ring
          have hR : dom12_crossR q = μ₁ + μ₂ := by
            dsimp only [dom12_crossR]
            rw [hw1', hw2', abs_neg, abs_of_nonneg (by linarith : 0 ≤ μ₁ + μ₂)]
            exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
          refine ⟨?_, hR, ?_⟩
          · rw [hq2, hC3.2, hC3.1, hC0.1]; dsimp; rw [abs_le]; constructor <;> linarith
          · intro r
            rw [hC3.2]
            rcases hFin4Cases r with rfl | rfl | rfl | rfl
            · dsimp only [dom12_crossMu]; rw [hR, hw1', hw2', hC0.1]; dsimp
              rw [min_eq_left (by linarith)]; simp [show i0 ≠ i3 by decide]; ring
            · dsimp only [dom12_crossMu]; rw [hR, hw1', hw2', hC1.1]; dsimp
              rw [min_eq_right (by linarith)]; simp [show i1 ≠ i3 by decide, show i1 ≠ i0 by decide]
            · dsimp only [dom12_crossMu]; rw [hR, hw1', hw2', hC2.1]; dsimp
              rw [min_eq_right (by linarith)]; simp [show i2 ≠ i3 by decide, show i2 ≠ i0 by decide]
            · dsimp only [dom12_crossMu]; rw [hR, hw1', hw2', hC3.1]; dsimp
              rw [min_eq_left (by linarith)]; simp; ring
      obtain ⟨hq2_bd, hR, hMu⟩ := hQuadR
      refine ⟨hq0_lo, hq0_hi, hq2_bd, hR, by rw [hDistEq, hR], hMu, ?_⟩
      rw [hMu i0, hMu i1, hMu i2, hMu i3]
      rcases hFin4Cases j with rfl | rfl | rfl | rfl
      · rw [hC0.2]; simp [show i1 ≠ i0 by decide, show i2 ≠ i0 by decide, show i2 ≠ i1 by decide,
          show i3 ≠ i0 by decide, show i3 ≠ i1 by decide]
      · rw [hC1.2]; simp [show i0 ≠ i1 by decide, show i0 ≠ i2 by decide, show i2 ≠ i1 by decide,
          show i3 ≠ i1 by decide, show i3 ≠ i2 by decide]
      · rw [hC2.2]; simp [show i0 ≠ i2 by decide, show i0 ≠ i3 by decide, show i1 ≠ i2 by decide,
          show i1 ≠ i3 by decide, show i3 ≠ i2 by decide]
      · rw [hC3.2]; simp [show i0 ≠ i3 by decide, show i1 ≠ i3 by decide, show i1 ≠ i0 by decide,
          show i2 ≠ i3 by decide, show i2 ≠ i0 by decide]; ring
    have hBaryFwd : ∀ (j : Fin 4) (m : Fin 3) (b₀ b₁ b₂ b₃ : ℝ),
        0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
        let T := dom12_eastTet a b j m
        let q := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
        q ∈ dom12_eastFrustum a b ∧
        ((0 < b₀ ∧ 0 < b₁) → (a * q 0 < q 1 ∧ q 1 < b * q 0)) ∧
        plTorusDist q = (3 / 2 : ℝ) * (if m.val = 2 then b₂ + b₃ else 1 - b₀) ∧
        (∀ v : Bool × Option (Fin 4),
          dom12_eastSliceWeight a b q v = dom12_baryPrismWeight j m b₀ b₁ b₂ b₃ v) := by
      intro j m b₀ b₁ b₂ b₃ hb0 hb1 hb2 hb3 hsum
      dsimp only
      obtain ⟨hj1_ne, hj2_ne_j, hj2_ne_j1⟩ := hNextNe j
      have hx_j_pos := hXCorPos j
      have hx_j1_pos := hXCorPos (nextCornerIdx j)
      have hx_j_ne := hXCorNe j
      have hx_j1_ne := hXCorNe (nextCornerIdx j)
      rcases hFin3Mk m with rfl | rfl | rfl
      · set T := dom12_eastTet a b j ⟨0, by decide⟩
        set q := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
        have hT_eq : T = (dom12_eastCore a, dom12_eastCorner b (nextCornerIdx j),
            dom12_eastCorner a j, dom12_eastCorner a (nextCornerIdx j)) := rfl
        have hq0 : q 0 = 2 * b₀ + dom12_xCor j * b₂ + dom12_xCor (nextCornerIdx j) * (b₁ + b₃) := by
          dsimp only [q]; rw [hT_eq]
          dsimp only [dom12_eastCore, dom12_eastCorner, dom12_xCor]
          simp only [hAddApp, hSmulApp, hMk0]; ring
        have hq1_lo_eq : q 1 - a * q 0 = (b - a) * (dom12_xCor (nextCornerIdx j) * b₁) := by
          dsimp only [q]; rw [hT_eq]
          dsimp only [dom12_eastCore, dom12_eastCorner, dom12_xCor]
          simp only [hAddApp, hSmulApp, hMk0, hMk1]; ring
        have hq1_hi_eq : b * q 0 - q 1 =
            (b - a) * (2 * b₀ + dom12_xCor j * b₂ + dom12_xCor (nextCornerIdx j) * b₃) := by
          dsimp only [q]; rw [hT_eq]
          dsimp only [dom12_eastCore, dom12_eastCorner, dom12_xCor]
          simp only [hAddApp, hSmulApp, hMk0, hMk1]; ring
        have hq2 : q 2 = -(3 / 2 : ℝ) *
            ((stdCorner2 j).2 * b₂ + (stdCorner2 (nextCornerIdx j)).2 * (b₁ + b₃)) := by
          dsimp only [q]; rw [hT_eq]
          dsimp only [dom12_eastCore, dom12_eastCorner]
          simp only [hAddApp, hSmulApp, hMk2]; ring
        have hp_b2 : 0 ≤ dom12_xCor j * b₂ := mul_nonneg (le_of_lt hx_j_pos) hb2
        have hp_b1 : 0 ≤ dom12_xCor (nextCornerIdx j) * b₁ := mul_nonneg (le_of_lt hx_j1_pos) hb1
        have hp_b3 : 0 ≤ dom12_xCor (nextCornerIdx j) * b₃ := mul_nonneg (le_of_lt hx_j1_pos) hb3
        have hq0_pos : 0 ≤ q 0 := by linarith
        have haq : a * q 0 ≤ q 1 := by
          have : 0 ≤ (b - a) * (dom12_xCor (nextCornerIdx j) * b₁) := mul_nonneg (le_of_lt hba_pos) hp_b1
          linarith
        have hbq : q 1 ≤ b * q 0 := by
          have : 0 ≤ (b - a) * (2 * b₀ + dom12_xCor j * b₂ + dom12_xCor (nextCornerIdx j) * b₃) :=
            mul_nonneg (le_of_lt hba_pos) (by linarith)
          linarith
        have hq1_abs : |q 1| ≤ q 0 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        obtain ⟨hq0_1, hq0_2, hq2_bd, hR, hDist, hMu, hTot⟩ :=
          hCrossQuad j b₀ b₂ (b₁ + b₃) q hb0 hb2 (by linarith) (by linarith) hq0 hq1_abs hq2
        have hsig : (q 1 - a * q 0) / (b - a) = dom12_xCor (nextCornerIdx j) * b₁ := by
          rw [hq1_lo_eq]; field_simp [hba_ne]
        refine ⟨⟨hq0_1, hq0_2, hq2_bd, haq, hbq⟩, ?_, ?_, ?_⟩
        · rintro ⟨hb0_p, hb1_p⟩
          have h1 : 0 < (b - a) * (dom12_xCor (nextCornerIdx j) * b₁) :=
            mul_pos hba_pos (mul_pos hx_j1_pos hb1_p)
          have h2 : 0 < (b - a) * (2 * b₀ + dom12_xCor j * b₂ + dom12_xCor (nextCornerIdx j) * b₃) :=
            mul_pos hba_pos (by linarith)
          exact ⟨by linarith, by linarith⟩
        · rw [hDist]; dsimp; linarith
        · intro v
          have hBetaCore : dom12_clamp ((q 1 - a * q 0) / (b - a) -
              (dom12_xCor i0 * dom12_crossMu q i0 + dom12_xCor i1 * dom12_crossMu q i1 +
               dom12_xCor i2 * dom12_crossMu q i2 + dom12_xCor i3 * dom12_crossMu q i3))
              0 (2 * (1 - dom12_crossR q)) / 2 = 0 := by
            rw [hsig, hTot, hR, hClampLo _ _ _ (by linarith)]; norm_num
          have hBetaCorner : ∀ r : Fin 4,
              dom12_clamp ((q 1 - a * q 0) / (b - a) -
                dom12_xCor (nextCornerIdx r) * dom12_crossMu q (nextCornerIdx r))
                0 (dom12_xCor r * dom12_crossMu q r) / dom12_xCor r =
                if r = nextCornerIdx j then b₁ else 0 := by
            intro r
            rw [hsig]
            rcases eq_or_ne r j with rfl | hrj
            · have h1 : dom12_crossMu q r = b₂ := by simp [hMu]
              have h2 : dom12_crossMu q (nextCornerIdx r) = b₁ + b₃ := by simp [hMu, hj1_ne]
              rw [h1, h2]
              have hne : r ≠ nextCornerIdx r := hj1_ne.symm
              simp only [hne, ↓reduceIte]
              have hle : dom12_xCor (nextCornerIdx r) * b₁ - dom12_xCor (nextCornerIdx r) * (b₁ + b₃) ≤ 0 := by
                have : dom12_xCor (nextCornerIdx r) * b₁ - dom12_xCor (nextCornerIdx r) * (b₁ + b₃) =
                    -(dom12_xCor (nextCornerIdx r) * b₃) := by ring
                linarith
              rw [hClampLo _ _ _ hle, zero_div]
            · rcases eq_or_ne r (nextCornerIdx j) with rfl | hrj1
              · have h1 : dom12_crossMu q (nextCornerIdx j) = b₁ + b₃ := by simp [hMu, hj1_ne]
                have h2 : dom12_crossMu q (nextCornerIdx (nextCornerIdx j)) = 0 := by
                  simp [hMu, hj2_ne_j, hj2_ne_j1]
                rw [h1, h2, mul_zero, sub_zero]
                simp only [↓reduceIte]
                have hhi : dom12_xCor (nextCornerIdx j) * b₁ ≤ dom12_xCor (nextCornerIdx j) * (b₁ + b₃) := by
                  have : dom12_xCor (nextCornerIdx j) * (b₁ + b₃) - dom12_xCor (nextCornerIdx j) * b₁ =
                      dom12_xCor (nextCornerIdx j) * b₃ := by ring
                  linarith
                rw [hClampMid _ _ _ hp_b1 hhi, mul_div_cancel_left₀ _ hx_j1_ne]
              · have h1 : dom12_crossMu q r = 0 := by simp [hMu, hrj, hrj1]
                simp only [hrj1, ↓reduceIte, h1, mul_zero, hClampZero, zero_div]
          rcases v with ⟨_ | _, _ | r⟩
          · dsimp only [dom12_eastSliceWeight, dom12_baryPrismWeight, dom12_prismVtx]
            change (1 - dom12_crossR q) - _ = _
            rw [hBetaCore, hR]; simp; linarith
          · dsimp only [dom12_eastSliceWeight, dom12_baryPrismWeight, dom12_prismVtx]
            change dom12_crossMu q r - _ = _
            rw [hBetaCorner r, hMu r]
            rcases eq_or_ne r j with rfl | hrj
            · simp [hj1_ne.symm]
            · rcases eq_or_ne r (nextCornerIdx j) with rfl | hrj1
              · simp [hj1_ne]
              · simp [hrj, hrj1]
          · dsimp only [dom12_eastSliceWeight, dom12_baryPrismWeight, dom12_prismVtx]
            change _ = _
            rw [hBetaCore]; simp
          · dsimp only [dom12_eastSliceWeight, dom12_baryPrismWeight, dom12_prismVtx]
            change _ = _
            rw [hBetaCorner r]
            rcases eq_or_ne r (nextCornerIdx j) with rfl | hrj1
            · simp
            · simp [hrj1]
      · set T := dom12_eastTet a b j ⟨1, by decide⟩
        set q := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
        have hT_eq : T = (dom12_eastCore a, dom12_eastCorner b j,
            dom12_eastCorner a j, dom12_eastCorner b (nextCornerIdx j)) := rfl
        have hq0 : q 0 = 2 * b₀ + dom12_xCor j * (b₁ + b₂) + dom12_xCor (nextCornerIdx j) * b₃ := by
          dsimp only [q]; rw [hT_eq]
          dsimp only [dom12_eastCore, dom12_eastCorner, dom12_xCor]
          simp only [hAddApp, hSmulApp, hMk0]; ring
        have hq1_lo_eq : q 1 - a * q 0 = (b - a) * (dom12_xCor j * b₁ + dom12_xCor (nextCornerIdx j) * b₃) := by
          dsimp only [q]; rw [hT_eq]
          dsimp only [dom12_eastCore, dom12_eastCorner, dom12_xCor]
          simp only [hAddApp, hSmulApp, hMk0, hMk1]; ring
        have hq1_hi_eq : b * q 0 - q 1 = (b - a) * (2 * b₀ + dom12_xCor j * b₂) := by
          dsimp only [q]; rw [hT_eq]
          dsimp only [dom12_eastCore, dom12_eastCorner, dom12_xCor]
          simp only [hAddApp, hSmulApp, hMk0, hMk1]; ring
        have hq2 : q 2 = -(3 / 2 : ℝ) *
            ((stdCorner2 j).2 * (b₁ + b₂) + (stdCorner2 (nextCornerIdx j)).2 * b₃) := by
          dsimp only [q]; rw [hT_eq]
          dsimp only [dom12_eastCore, dom12_eastCorner]
          simp only [hAddApp, hSmulApp, hMk2]; ring
        have hp_b1 : 0 ≤ dom12_xCor j * b₁ := mul_nonneg (le_of_lt hx_j_pos) hb1
        have hp_b2 : 0 ≤ dom12_xCor j * b₂ := mul_nonneg (le_of_lt hx_j_pos) hb2
        have hp_b3 : 0 ≤ dom12_xCor (nextCornerIdx j) * b₃ := mul_nonneg (le_of_lt hx_j1_pos) hb3
        have hq0_pos : 0 ≤ q 0 := by
          have : dom12_xCor j * (b₁ + b₂) = dom12_xCor j * b₁ + dom12_xCor j * b₂ := by ring
          linarith
        have haq : a * q 0 ≤ q 1 := by
          have : 0 ≤ (b - a) * (dom12_xCor j * b₁ + dom12_xCor (nextCornerIdx j) * b₃) :=
            mul_nonneg (le_of_lt hba_pos) (by linarith)
          linarith
        have hbq : q 1 ≤ b * q 0 := by
          have : 0 ≤ (b - a) * (2 * b₀ + dom12_xCor j * b₂) :=
            mul_nonneg (le_of_lt hba_pos) (by linarith)
          linarith
        have hq1_abs : |q 1| ≤ q 0 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        obtain ⟨hq0_1, hq0_2, hq2_bd, hR, hDist, hMu, hTot⟩ :=
          hCrossQuad j b₀ (b₁ + b₂) b₃ q hb0 (by linarith) hb3 (by linarith) hq0 hq1_abs hq2
        have hsig : (q 1 - a * q 0) / (b - a) = dom12_xCor j * b₁ + dom12_xCor (nextCornerIdx j) * b₃ := by
          rw [hq1_lo_eq]; field_simp [hba_ne]
        refine ⟨⟨hq0_1, hq0_2, hq2_bd, haq, hbq⟩, ?_, ?_, ?_⟩
        · rintro ⟨hb0_p, hb1_p⟩
          have h1 : 0 < (b - a) * (dom12_xCor j * b₁ + dom12_xCor (nextCornerIdx j) * b₃) :=
            mul_pos hba_pos (by linarith [mul_pos hx_j_pos hb1_p])
          have h2 : 0 < (b - a) * (2 * b₀ + dom12_xCor j * b₂) :=
            mul_pos hba_pos (by linarith)
          exact ⟨by linarith, by linarith⟩
        · rw [hDist]; dsimp; linarith
        · intro v
          have hBetaCore : dom12_clamp ((q 1 - a * q 0) / (b - a) -
              (dom12_xCor i0 * dom12_crossMu q i0 + dom12_xCor i1 * dom12_crossMu q i1 +
               dom12_xCor i2 * dom12_crossMu q i2 + dom12_xCor i3 * dom12_crossMu q i3))
              0 (2 * (1 - dom12_crossR q)) / 2 = 0 := by
            have hexp : dom12_xCor j * (b₁ + b₂) = dom12_xCor j * b₁ + dom12_xCor j * b₂ := by ring
            rw [hsig, hTot, hR, hClampLo _ _ _ (by linarith)]; norm_num
          have hBetaCorner : ∀ r : Fin 4,
              dom12_clamp ((q 1 - a * q 0) / (b - a) -
                dom12_xCor (nextCornerIdx r) * dom12_crossMu q (nextCornerIdx r))
                0 (dom12_xCor r * dom12_crossMu q r) / dom12_xCor r =
                if r = j then b₁ else if r = nextCornerIdx j then b₃ else 0 := by
            intro r
            rw [hsig]
            rcases eq_or_ne r j with rfl | hrj
            · have h1 : dom12_crossMu q r = b₁ + b₂ := by simp [hMu]
              have h2 : dom12_crossMu q (nextCornerIdx r) = b₃ := by simp [hMu, hj1_ne]
              rw [h1, h2]
              simp only [↓reduceIte]
              have hsub : dom12_xCor r * b₁ + dom12_xCor (nextCornerIdx r) * b₃ -
                  dom12_xCor (nextCornerIdx r) * b₃ = dom12_xCor r * b₁ := by ring
              have hhi : dom12_xCor r * b₁ ≤ dom12_xCor r * (b₁ + b₂) := by
                have : dom12_xCor r * (b₁ + b₂) - dom12_xCor r * b₁ = dom12_xCor r * b₂ := by ring
                linarith
              rw [hsub, hClampMid _ _ _ hp_b1 hhi, mul_div_cancel_left₀ _ hx_j_ne]
            · rcases eq_or_ne r (nextCornerIdx j) with rfl | hrj1
              · have h1 : dom12_crossMu q (nextCornerIdx j) = b₃ := by simp [hMu, hj1_ne]
                have h2 : dom12_crossMu q (nextCornerIdx (nextCornerIdx j)) = 0 := by
                  simp [hMu, hj2_ne_j, hj2_ne_j1]
                rw [h1, h2, mul_zero, sub_zero]
                simp only [hj1_ne, ↓reduceIte]
                rw [hClampHi _ _ _ hp_b3 (by linarith), mul_div_cancel_left₀ _ hx_j1_ne]
              · have h1 : dom12_crossMu q r = 0 := by simp [hMu, hrj, hrj1]
                simp only [hrj, hrj1, ↓reduceIte, h1, mul_zero, hClampZero, zero_div]
          rcases v with ⟨_ | _, _ | r⟩
          · dsimp only [dom12_eastSliceWeight, dom12_baryPrismWeight, dom12_prismVtx]
            change (1 - dom12_crossR q) - _ = _
            rw [hBetaCore, hR]; simp; linarith
          · dsimp only [dom12_eastSliceWeight, dom12_baryPrismWeight, dom12_prismVtx]
            change dom12_crossMu q r - _ = _
            rw [hBetaCorner r, hMu r]
            rcases eq_or_ne r j with rfl | hrj
            · simp
            · rcases eq_or_ne r (nextCornerIdx j) with rfl | hrj1
              · simp [hj1_ne]
              · simp [hrj, hrj1]
          · dsimp only [dom12_eastSliceWeight, dom12_baryPrismWeight, dom12_prismVtx]
            change _ = _
            rw [hBetaCore]; simp
          · dsimp only [dom12_eastSliceWeight, dom12_baryPrismWeight, dom12_prismVtx]
            change _ = _
            rw [hBetaCorner r]
            rcases eq_or_ne r j with rfl | hrj
            · simp [hj1_ne.symm]
            · rcases eq_or_ne r (nextCornerIdx j) with rfl | hrj1
              · simp [hj1_ne]
              · simp [hrj, hrj1]
      · set T := dom12_eastTet a b j ⟨2, by decide⟩
        set q := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
        have hT_eq : T = (dom12_eastCore a, dom12_eastCore b,
            dom12_eastCorner b j, dom12_eastCorner b (nextCornerIdx j)) := rfl
        have hq0 : q 0 = 2 * (b₀ + b₁) + dom12_xCor j * b₂ + dom12_xCor (nextCornerIdx j) * b₃ := by
          dsimp only [q]; rw [hT_eq]
          dsimp only [dom12_eastCore, dom12_eastCorner, dom12_xCor]
          simp only [hAddApp, hSmulApp, hMk0]; ring
        have hq1_lo_eq : q 1 - a * q 0 =
            (b - a) * (2 * b₁ + dom12_xCor j * b₂ + dom12_xCor (nextCornerIdx j) * b₃) := by
          dsimp only [q]; rw [hT_eq]
          dsimp only [dom12_eastCore, dom12_eastCorner, dom12_xCor]
          simp only [hAddApp, hSmulApp, hMk0, hMk1]; ring
        have hq1_hi_eq : b * q 0 - q 1 = (b - a) * (2 * b₀) := by
          dsimp only [q]; rw [hT_eq]
          dsimp only [dom12_eastCore, dom12_eastCorner, dom12_xCor]
          simp only [hAddApp, hSmulApp, hMk0, hMk1]; ring
        have hq2 : q 2 = -(3 / 2 : ℝ) *
            ((stdCorner2 j).2 * b₂ + (stdCorner2 (nextCornerIdx j)).2 * b₃) := by
          dsimp only [q]; rw [hT_eq]
          dsimp only [dom12_eastCore, dom12_eastCorner]
          simp only [hAddApp, hSmulApp, hMk2]; ring
        have hp_b2 : 0 ≤ dom12_xCor j * b₂ := mul_nonneg (le_of_lt hx_j_pos) hb2
        have hp_b3 : 0 ≤ dom12_xCor (nextCornerIdx j) * b₃ := mul_nonneg (le_of_lt hx_j1_pos) hb3
        have hq0_pos : 0 ≤ q 0 := by linarith
        have haq : a * q 0 ≤ q 1 := by
          have : 0 ≤ (b - a) * (2 * b₁ + dom12_xCor j * b₂ + dom12_xCor (nextCornerIdx j) * b₃) :=
            mul_nonneg (le_of_lt hba_pos) (by linarith)
          linarith
        have hbq : q 1 ≤ b * q 0 := by
          have : 0 ≤ (b - a) * (2 * b₀) := mul_nonneg (le_of_lt hba_pos) (by linarith)
          linarith
        have hq1_abs : |q 1| ≤ q 0 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        obtain ⟨hq0_1, hq0_2, hq2_bd, hR, hDist, hMu, hTot⟩ :=
          hCrossQuad j (b₀ + b₁) b₂ b₃ q (by linarith) hb2 hb3 (by linarith) hq0 hq1_abs hq2
        have hsig : (q 1 - a * q 0) / (b - a) =
            2 * b₁ + dom12_xCor j * b₂ + dom12_xCor (nextCornerIdx j) * b₃ := by
          rw [hq1_lo_eq]; field_simp [hba_ne]
        refine ⟨⟨hq0_1, hq0_2, hq2_bd, haq, hbq⟩, ?_, ?_, ?_⟩
        · rintro ⟨hb0_p, hb1_p⟩
          have h1 : 0 < (b - a) * (2 * b₁ + dom12_xCor j * b₂ + dom12_xCor (nextCornerIdx j) * b₃) :=
            mul_pos hba_pos (by linarith)
          have h2 : 0 < (b - a) * (2 * b₀) := mul_pos hba_pos (by linarith)
          exact ⟨by linarith, by linarith⟩
        · rw [hDist]; dsimp
        · intro v
          have hBetaCore : dom12_clamp ((q 1 - a * q 0) / (b - a) -
              (dom12_xCor i0 * dom12_crossMu q i0 + dom12_xCor i1 * dom12_crossMu q i1 +
               dom12_xCor i2 * dom12_crossMu q i2 + dom12_xCor i3 * dom12_crossMu q i3))
              0 (2 * (1 - dom12_crossR q)) / 2 = b₁ := by
            rw [hsig, hTot, hR]
            have hsub : 2 * b₁ + dom12_xCor j * b₂ + dom12_xCor (nextCornerIdx j) * b₃ -
                (dom12_xCor j * b₂ + dom12_xCor (nextCornerIdx j) * b₃) = 2 * b₁ := by ring
            have hhi : 2 * (1 - (b₂ + b₃)) = 2 * (b₀ + b₁) := by linarith
            rw [hsub, hhi, hClampMid _ _ _ (by linarith) (by linarith)]; ring
          have hBetaCorner : ∀ r : Fin 4,
              dom12_clamp ((q 1 - a * q 0) / (b - a) -
                dom12_xCor (nextCornerIdx r) * dom12_crossMu q (nextCornerIdx r))
                0 (dom12_xCor r * dom12_crossMu q r) / dom12_xCor r =
                if r = j then b₂ else if r = nextCornerIdx j then b₃ else 0 := by
            intro r
            rw [hsig]
            rcases eq_or_ne r j with rfl | hrj
            · have h1 : dom12_crossMu q r = b₂ := by simp [hMu]
              have h2 : dom12_crossMu q (nextCornerIdx r) = b₃ := by simp [hMu, hj1_ne]
              rw [h1, h2]
              simp only [↓reduceIte]
              rw [hClampHi _ _ _ hp_b2 (by linarith), mul_div_cancel_left₀ _ hx_j_ne]
            · rcases eq_or_ne r (nextCornerIdx j) with rfl | hrj1
              · have h1 : dom12_crossMu q (nextCornerIdx j) = b₃ := by simp [hMu, hj1_ne]
                have h2 : dom12_crossMu q (nextCornerIdx (nextCornerIdx j)) = 0 := by
                  simp [hMu, hj2_ne_j, hj2_ne_j1]
                rw [h1, h2, mul_zero, sub_zero]
                simp only [hj1_ne, ↓reduceIte]
                rw [hClampHi _ _ _ hp_b3 (by linarith), mul_div_cancel_left₀ _ hx_j1_ne]
              · have h1 : dom12_crossMu q r = 0 := by simp [hMu, hrj, hrj1]
                simp only [hrj, hrj1, ↓reduceIte, h1, mul_zero, hClampZero, zero_div]
          rcases v with ⟨_ | _, _ | r⟩
          · dsimp only [dom12_eastSliceWeight, dom12_baryPrismWeight, dom12_prismVtx]
            change (1 - dom12_crossR q) - _ = _
            rw [hBetaCore, hR]; simp; linarith
          · dsimp only [dom12_eastSliceWeight, dom12_baryPrismWeight, dom12_prismVtx]
            change dom12_crossMu q r - _ = _
            rw [hBetaCorner r, hMu r]
            rcases eq_or_ne r j with rfl | hrj
            · simp
            · rcases eq_or_ne r (nextCornerIdx j) with rfl | hrj1
              · simp [hj1_ne]
              · simp [hrj, hrj1]
          · dsimp only [dom12_eastSliceWeight, dom12_baryPrismWeight, dom12_prismVtx]
            change _ = _
            rw [hBetaCore]; simp
          · dsimp only [dom12_eastSliceWeight, dom12_baryPrismWeight, dom12_prismVtx]
            change _ = _
            rw [hBetaCorner r]
            rcases eq_or_ne r j with rfl | hrj
            · simp [hj1_ne.symm]
            · rcases eq_or_ne r (nextCornerIdx j) with rfl | hrj1
              · simp [hj1_ne]
              · simp [hrj, hrj1]
    have hCoverEast : ∀ q ∈ dom12_eastFrustum a b,
        ∃ (j : Fin 4) (m : Fin 3) (b₀ b₁ b₂ b₃ : ℝ),
          0 ≤ b₀ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ 0 ≤ b₃ ∧ b₀ + b₁ + b₂ + b₃ = 1 ∧
          q = (let T := dom12_eastTet a b j m; b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2) := by
      intro q ⟨hq0_lo, hq0_hi, hq2_bd, haq, hbq⟩
      let w₁ : ℝ := (2 / 3 : ℝ) * (q 0 - 2)
      let w₂ : ℝ := -(2 / 3 : ℝ) * q 2
      have hw1_bd : -1 ≤ w₁ ∧ w₁ ≤ 1 := ⟨by dsimp [w₁]; linarith, by dsimp [w₁]; linarith⟩
      have hw2_bd : -1 ≤ w₂ ∧ w₂ ≤ 1 := by
        rcases abs_le.mp hq2_bd with ⟨h1, h2⟩
        exact ⟨by dsimp [w₂]; linarith, by dsimp [w₂]; linarith⟩
      have hQuadExist : ∃ (j : Fin 4) (μc μ₁ μ₂ : ℝ),
          0 ≤ μc ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μc + μ₁ + μ₂ = 1 ∧
          q 0 = 2 * μc + dom12_xCor j * μ₁ + dom12_xCor (nextCornerIdx j) * μ₂ ∧
          q 2 = -(3 / 2 : ℝ) * ((stdCorner2 j).2 * μ₁ + (stdCorner2 (nextCornerIdx j)).2 * μ₂) := by
        rcases le_total |w₂| |w₁| with h21 | h12
        · rcases le_total 0 w₁ with hw1p | hw1n
          · have habs1 : |w₁| = w₁ := abs_of_nonneg hw1p
            rw [habs1] at h21
            rcases abs_le.mp h21 with ⟨h2lo, h2hi⟩
            refine ⟨i0, 1 - w₁, (w₁ - w₂) / 2, (w₁ + w₂) / 2,
              by linarith, by linarith, by linarith, by ring, ?_, ?_⟩
            · rw [hC0.2]; dsimp [dom12_xCor, w₁]; rw [hC0.1, hC1.1]; dsimp; ring
            · rw [hC0.2, hC0.1, hC1.1]; dsimp [w₂]; ring
          · have habs1 : |w₁| = -w₁ := abs_of_nonpos hw1n
            rw [habs1] at h21
            rcases abs_le.mp h21 with ⟨h2lo, h2hi⟩
            refine ⟨i2, 1 + w₁, (-w₁ + w₂) / 2, (-w₁ - w₂) / 2,
              by linarith, by linarith, by linarith, by ring, ?_, ?_⟩
            · rw [hC2.2]; dsimp [dom12_xCor, w₁]; rw [hC2.1, hC3.1]; dsimp; ring
            · rw [hC2.2, hC2.1, hC3.1]; dsimp [w₂]; ring
        · rcases le_total 0 w₂ with hw2p | hw2n
          · have habs2 : |w₂| = w₂ := abs_of_nonneg hw2p
            rw [habs2] at h12
            rcases abs_le.mp h12 with ⟨h1lo, h1hi⟩
            refine ⟨i1, 1 - w₂, (w₂ + w₁) / 2, (w₂ - w₁) / 2,
              by linarith, by linarith, by linarith, by ring, ?_, ?_⟩
            · rw [hC1.2]; dsimp [dom12_xCor, w₁]; rw [hC1.1, hC2.1]; dsimp; ring
            · rw [hC1.2, hC1.1, hC2.1]; dsimp [w₂]; ring
          · have habs2 : |w₂| = -w₂ := abs_of_nonpos hw2n
            rw [habs2] at h12
            rcases abs_le.mp h12 with ⟨h1lo, h1hi⟩
            refine ⟨i3, 1 + w₂, (-w₂ - w₁) / 2, (-w₂ + w₁) / 2,
              by linarith, by linarith, by linarith, by ring, ?_, ?_⟩
            · rw [hC3.2]; dsimp [dom12_xCor, w₁]; rw [hC3.1, hC0.1]; dsimp; ring
            · rw [hC3.2, hC3.1, hC0.1]; dsimp [w₂]; ring
      obtain ⟨j, μc, μ₁, μ₂, hμc, hμ1, hμ2, hμsum, hq0_eq, hq2_eq⟩ := hQuadExist
      have hxj_pos := hXCorPos j
      have hxj1_pos := hXCorPos (nextCornerIdx j)
      have hxj_ne := hXCorNe j
      have hxj1_ne := hXCorNe (nextCornerIdx j)
      have hCorner0Eq : ∀ (s : ℝ) (r : Fin 4), (dom12_eastCorner s r) 0 = dom12_xCor r := fun _ _ => rfl
      have hCorner1Eq : ∀ (s : ℝ) (r : Fin 4), (dom12_eastCorner s r) 1 = s * dom12_xCor r := fun _ _ => rfl
      have hCorner2Eq : ∀ (s : ℝ) (r : Fin 4), (dom12_eastCorner s r) 2 = -(3 / 2 : ℝ) * (stdCorner2 r).2 := fun _ _ => rfl
      let sig : ℝ := (q 1 - a * q 0) / (b - a)
      have hsig_lo : 0 ≤ sig := div_nonneg (by linarith) (le_of_lt hba_pos)
      have hsig_hi : sig ≤ q 0 := by
        dsimp only [sig]
        rw [div_le_iff₀ hba_pos]
        linarith
      have hq1_eq : q 1 = a * q 0 + (b - a) * sig := by
        dsimp only [sig]; field_simp [hba_ne]; ring
      let t₁ : ℝ := dom12_xCor (nextCornerIdx j) * μ₂
      let t₂ : ℝ := t₁ + dom12_xCor j * μ₁
      by_cases hs1 : sig ≤ t₁
      · refine ⟨j, ⟨0, by decide⟩, μc, sig / dom12_xCor (nextCornerIdx j), μ₁,
          μ₂ - sig / dom12_xCor (nextCornerIdx j),
          hμc, div_nonneg hsig_lo (le_of_lt hxj1_pos), hμ1, ?_, by ring_nf; linarith, ?_⟩
        · rw [sub_nonneg, div_le_iff₀ hxj1_pos]; linarith
        · dsimp only [dom12_eastTet]; rw [hPrism0]
          ext i
          rcases hFin3Cases i with rfl | rfl | rfl
          · simp only [hAddApp, hSmulApp, hCorner0Eq, dom12_eastCore, hMk0]
            rw [hq0_eq]; field_simp [hxj1_ne]; ring
          · rw [hq1_eq, hq0_eq]
            simp only [hAddApp, hSmulApp, hCorner1Eq, dom12_eastCore, hMk1]
            field_simp [hxj1_ne]; ring
          · rw [hq2_eq]
            simp only [hAddApp, hSmulApp, hCorner2Eq, dom12_eastCore, hMk2]
            field_simp [hxj1_ne]; ring
      · by_cases hs2 : sig ≤ t₂
        · have hs1' : t₁ < sig := lt_of_not_ge hs1
          refine ⟨j, ⟨1, by decide⟩, μc, (sig - t₁) / dom12_xCor j, μ₁ - (sig - t₁) / dom12_xCor j, μ₂,
            hμc, div_nonneg (by linarith) (le_of_lt hxj_pos), ?_, hμ2, by ring_nf; linarith, ?_⟩
          · rw [sub_nonneg, div_le_iff₀ hxj_pos]; dsimp only [t₂] at hs2; linarith
          · dsimp only [dom12_eastTet]; rw [hPrism1]
            ext i
            rcases hFin3Cases i with rfl | rfl | rfl
            · simp only [hAddApp, hSmulApp, hCorner0Eq, dom12_eastCore, hMk0]
              rw [hq0_eq]; field_simp [hxj_ne]; ring
            · rw [hq1_eq, hq0_eq]
              dsimp only [t₁]
              simp only [hAddApp, hSmulApp, hCorner1Eq, dom12_eastCore, hMk1]
              field_simp [hxj_ne]; ring
            · rw [hq2_eq]
              simp only [hAddApp, hSmulApp, hCorner2Eq, dom12_eastCore, hMk2]
              field_simp [hxj_ne]; ring
        · have hs2' : t₂ < sig := lt_of_not_ge hs2
          refine ⟨j, ⟨2, by decide⟩, μc - (sig - t₂) / 2, (sig - t₂) / 2, μ₁, μ₂,
            ?_, by linarith, hμ1, hμ2, by ring_nf; linarith, ?_⟩
          · dsimp only [t₂, t₁] at *; linarith
          · dsimp only [dom12_eastTet]; rw [hPrism2]
            ext i
            rcases hFin3Cases i with rfl | rfl | rfl
            · simp only [hAddApp, hSmulApp, hCorner0Eq, dom12_eastCore, hMk0]
              rw [hq0_eq]; ring
            · rw [hq1_eq, hq0_eq]
              dsimp only [t₂, t₁]
              simp only [hAddApp, hSmulApp, hCorner1Eq, dom12_eastCore, hMk1]
              ring
            · rw [hq2_eq]
              simp only [hAddApp, hSmulApp, hCorner2Eq, dom12_eastCore, hMk2]
              ring
    have hBdry : ∀ q ∈ dom12_eastFrustum a b,
        (q 1 = a * q 0 →
          dom12_eastSliceWeight a b q (false, none) = 1 - dom12_crossR q ∧
          (∀ r : Fin 4, dom12_eastSliceWeight a b q (false, some r) = dom12_crossMu q r) ∧
          dom12_eastSliceWeight a b q (true, none) = 0 ∧
          (∀ r : Fin 4, dom12_eastSliceWeight a b q (true, some r) = 0)) ∧
        (q 1 = b * q 0 →
          dom12_eastSliceWeight a b q (true, none) = 1 - dom12_crossR q ∧
          (∀ r : Fin 4, dom12_eastSliceWeight a b q (true, some r) = dom12_crossMu q r) ∧
          dom12_eastSliceWeight a b q (false, none) = 0 ∧
          (∀ r : Fin 4, dom12_eastSliceWeight a b q (false, some r) = 0)) := by
      intro q hq
      have ⟨hq0_lo, hq0_hi, hq2_bd, haq, hbq⟩ := hq
      have hq1_abs : |q 1| ≤ q 0 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hCrossProps : 0 ≤ 1 - dom12_crossR q ∧
          (∀ r : Fin 4, 0 ≤ dom12_crossMu q r) ∧
          dom12_xCor i0 * dom12_crossMu q i0 + dom12_xCor i1 * dom12_crossMu q i1 +
          dom12_xCor i2 * dom12_crossMu q i2 + dom12_xCor i3 * dom12_crossMu q i3 +
          2 * (1 - dom12_crossR q) = q 0 := by
        obtain ⟨j, m, b₀, b₁, b₂, b₃, hb0, hb1, hb2, hb3, hsum, hq_eq⟩ := hCoverEast q hq
        let μc := if m.val = 2 then b₀ + b₁ else b₀
        let μ₁ := if m.val = 1 then b₁ + b₂ else b₂
        let μ₂ := if m.val = 0 then b₁ + b₃ else b₃
        have hμ : 0 ≤ μc ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μc + μ₁ + μ₂ = 1 ∧
            q 0 = 2 * μc + dom12_xCor j * μ₁ + dom12_xCor (nextCornerIdx j) * μ₂ ∧
            q 2 = -(3 / 2 : ℝ) * ((stdCorner2 j).2 * μ₁ + (stdCorner2 (nextCornerIdx j)).2 * μ₂) := by
          rcases hFin3Mk m with rfl | rfl | rfl <;> {
            simp [μc, μ₁, μ₂]
            refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
            · rw [hq_eq]
              dsimp only [dom12_eastTet]
              simp only [hPrism0, hPrism1, hPrism2, dom12_eastCore, dom12_eastCorner, dom12_xCor,
                hAddApp, hSmulApp, hMk0]
              ring
            · rw [hq_eq]
              dsimp only [dom12_eastTet]
              simp only [hPrism0, hPrism1, hPrism2, dom12_eastCore, dom12_eastCorner,
                hAddApp, hSmulApp, hMk2]
              ring
          }
        obtain ⟨hμc, hμ1, hμ2, hμsum, hq0_e, hq2_e⟩ := hμ
        obtain ⟨_, _, _, hR, _, hMu, hTot⟩ := hCrossQuad j μc μ₁ μ₂ q hμc hμ1 hμ2 hμsum hq0_e hq1_abs hq2_e
        refine ⟨by linarith, fun r => ?_, by linarith⟩
        rw [hMu r]; split_ifs <;> linarith
      obtain ⟨h1R, hMu0, hTotEq⟩ := hCrossProps
      have hTermNonneg : ∀ r : Fin 4, 0 ≤ dom12_xCor r * dom12_crossMu q r :=
        fun r => mul_nonneg (by linarith [(hXCorBounds r).1]) (hMu0 r)
      have hTotNonneg : 0 ≤ dom12_xCor i0 * dom12_crossMu q i0 + dom12_xCor i1 * dom12_crossMu q i1 +
          dom12_xCor i2 * dom12_crossMu q i2 + dom12_xCor i3 * dom12_crossMu q i3 := by
        linarith [hTermNonneg i0, hTermNonneg i1, hTermNonneg i2, hTermNonneg i3]
      constructor
      · intro hqa
        have hsig0 : (q 1 - a * q 0) / (b - a) = 0 := by rw [hqa, sub_self, zero_div]
        have hBC : dom12_clamp ((q 1 - a * q 0) / (b - a) -
            (dom12_xCor i0 * dom12_crossMu q i0 + dom12_xCor i1 * dom12_crossMu q i1 +
             dom12_xCor i2 * dom12_crossMu q i2 + dom12_xCor i3 * dom12_crossMu q i3))
            0 (2 * (1 - dom12_crossR q)) / 2 = 0 := by
          rw [hsig0, hClampLo _ _ _ (by linarith)]; norm_num
        have hBR : ∀ r : Fin 4, dom12_clamp ((q 1 - a * q 0) / (b - a) -
            dom12_xCor (nextCornerIdx r) * dom12_crossMu q (nextCornerIdx r))
            0 (dom12_xCor r * dom12_crossMu q r) / dom12_xCor r = 0 := by
          intro r
          rw [hsig0, hClampLo _ _ _ (by linarith [hTermNonneg (nextCornerIdx r)]), zero_div]
        refine ⟨?_, ?_, hBC, hBR⟩
        · dsimp only [dom12_eastSliceWeight]; rw [hBC, sub_zero]
        · intro r; dsimp only [dom12_eastSliceWeight]; rw [hBR r, sub_zero]
      · intro hqb
        have hsigb : (q 1 - a * q 0) / (b - a) = q 0 := by
          rw [hqb, show b * q 0 - a * q 0 = (b - a) * q 0 by ring, mul_div_cancel_left₀ _ hba_ne]
        have hBC : dom12_clamp ((q 1 - a * q 0) / (b - a) -
            (dom12_xCor i0 * dom12_crossMu q i0 + dom12_xCor i1 * dom12_crossMu q i1 +
             dom12_xCor i2 * dom12_crossMu q i2 + dom12_xCor i3 * dom12_crossMu q i3))
            0 (2 * (1 - dom12_crossR q)) / 2 = 1 - dom12_crossR q := by
          rw [hsigb]
          have hsub : q 0 - (dom12_xCor i0 * dom12_crossMu q i0 + dom12_xCor i1 * dom12_crossMu q i1 +
              dom12_xCor i2 * dom12_crossMu q i2 + dom12_xCor i3 * dom12_crossMu q i3) =
              2 * (1 - dom12_crossR q) := by linarith
          rw [hsub, hClampMid _ _ _ (by linarith) le_rfl]; ring
        have hBR : ∀ r : Fin 4, dom12_clamp ((q 1 - a * q 0) / (b - a) -
            dom12_xCor (nextCornerIdx r) * dom12_crossMu q (nextCornerIdx r))
            0 (dom12_xCor r * dom12_crossMu q r) / dom12_xCor r = dom12_crossMu q r := by
          intro r
          rw [hsigb]
          have hPairLe : dom12_xCor r * dom12_crossMu q r +
              dom12_xCor (nextCornerIdx r) * dom12_crossMu q (nextCornerIdx r) ≤ q 0 := by
            have h0 := hTermNonneg i0
            have h1 := hTermNonneg i1
            have h2 := hTermNonneg i2
            have h3 := hTermNonneg i3
            rcases hFin4Cases r with rfl | rfl | rfl | rfl <;>
            (dsimp only [nextCornerIdx, i0, i1, i2, i3] at *; linarith)
          rw [hClampHi _ _ _ (hTermNonneg r) (by linarith), mul_div_cancel_left₀ _ (hXCorNe r)]
        refine ⟨hBC, hBR, ?_, ?_⟩
        · dsimp only [dom12_eastSliceWeight]; rw [hBC, sub_self]
        · intro r; dsimp only [dom12_eastSliceWeight]; rw [hBR r, sub_self]
    have hDisjSupp : ∀ (j₁ j₂ : Fin 4) (m₁ m₂ : Fin 3) (b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : ℝ),
        (j₁, m₁) ≠ (j₂, m₂) →
        0 < b₀ → 0 < b₁ → 0 < b₂ → 0 < b₃ →
        0 < c₀ → 0 < c₁ → 0 < c₂ → 0 < c₃ →
        (∀ v : Bool × Option (Fin 4),
          dom12_baryPrismWeight j₁ m₁ b₀ b₁ b₂ b₃ v = dom12_baryPrismWeight j₂ m₂ c₀ c₁ c₂ c₃ v) →
        False := by
      let inSupp : Fin 4 → Fin 3 → (Bool × Option (Fin 4)) → Bool := fun j m v =>
        let vs := dom12_prismVtx j m
        decide (v = vs.1 ∨ v = vs.2.1 ∨ v = vs.2.2.1 ∨ v = vs.2.2.2)
      have hDiff : ∀ (j₁ j₂ : Fin 4) (m₁ m₂ : Fin 3),
          (j₁, m₁) ≠ (j₂, m₂) →
          ∃ v : Bool × Option (Fin 4), inSupp j₁ m₁ v ≠ inSupp j₂ m₂ v := by decide
      have hPosIff : ∀ (j : Fin 4) (m : Fin 3) (d₀ d₁ d₂ d₃ : ℝ) (v : Bool × Option (Fin 4)),
          0 < d₀ → 0 < d₁ → 0 < d₂ → 0 < d₃ →
          (inSupp j m v = true → 0 < dom12_baryPrismWeight j m d₀ d₁ d₂ d₃ v) ∧
          (inSupp j m v = false → dom12_baryPrismWeight j m d₀ d₁ d₂ d₃ v = 0) := by
        intro j m d₀ d₁ d₂ d₃ v hd0 hd1 hd2 hd3
        dsimp only [inSupp, dom12_baryPrismWeight]
        set vs := dom12_prismVtx j m
        have ht0 : 0 ≤ if v = vs.1 then d₀ else 0 := by split_ifs <;> linarith
        have ht1 : 0 ≤ if v = vs.2.1 then d₁ else 0 := by split_ifs <;> linarith
        have ht2 : 0 ≤ if v = vs.2.2.1 then d₂ else 0 := by split_ifs <;> linarith
        have ht3 : 0 ≤ if v = vs.2.2.2 then d₃ else 0 := by split_ifs <;> linarith
        constructor
        · intro htrue
          rcases of_decide_eq_true htrue with rfl | rfl | rfl | rfl
          · simp only [↓reduceIte] at ht0 ⊢; linarith
          · simp only [↓reduceIte] at ht1 ⊢; linarith
          · simp only [↓reduceIte] at ht2 ⊢; linarith
          · simp only [↓reduceIte] at ht3 ⊢; linarith
        · intro hfalse
          have hnot : ¬ (v = vs.1 ∨ v = vs.2.1 ∨ v = vs.2.2.1 ∨ v = vs.2.2.2) := of_decide_eq_false hfalse
          have hn1 : v ≠ vs.1 := fun h => hnot (Or.inl h)
          have hn2 : v ≠ vs.2.1 := fun h => hnot (Or.inr (Or.inl h))
          have hn3 : v ≠ vs.2.2.1 := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
          have hn4 : v ≠ vs.2.2.2 := fun h => hnot (Or.inr (Or.inr (Or.inr h)))
          simp [hn1, hn2, hn3, hn4]
      intro j₁ j₂ m₁ m₂ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ hne hb0 hb1 hb2 hb3 hc0 hc1 hc2 hc3 heq
      obtain ⟨v, hv⟩ := hDiff j₁ j₂ m₁ m₂ hne
      have hp1 := hPosIff j₁ m₁ b₀ b₁ b₂ b₃ v hb0 hb1 hb2 hb3
      have hp2 := hPosIff j₂ m₂ c₀ c₁ c₂ c₃ v hc0 hc1 hc2 hc3
      have heqv := heq v
      cases h1 : inSupp j₁ m₁ v <;> cases h2 : inSupp j₂ m₂ v
      · rw [h1, h2] at hv; exact hv rfl
      · linarith [hp1.2 h1, hp2.1 h2]
      · linarith [hp1.1 h1, hp2.2 h2]
      · rw [h1, h2] at hv; exact hv rfl
    exact ⟨hEastDet, hBaryFwd, hCoverEast, hBdry, hDisjSupp⟩
  have hS6 :
      (∀ idx : ℕ × Fin 4 × Fin 3, idx ∈ allPrismIndices M ↔ idx.1 < M) ∧
      (allPrismIndices M).Nodup ∧
      (∀ k < M, let p := domSliceParams M k; -1 ≤ p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 ≤ 1) ∧
      (∀ u ∈ plSolidTorus (3 / 2), ∃ k < M,
        let p := domSliceParams M k
        ((dom12_rotZ90Inv)^[p.1]) u ∈ dom12_eastFrustum p.2.1 p.2.2) ∧
      (∀ u : R3, u ∈ plCoreSquare ↔ ∃ k < M, u ∈ segment ℝ (domCorePt M k) (domCoreNextPt M k)) ∧
      (∀ k₁ < M, ∀ k₂ < M, k₁ ≠ k₂ → ∀ u : R3,
        (let p₁ := domSliceParams M k₁
         let q₁ := ((dom12_rotZ90Inv)^[p₁.1]) u
         (1 / 2 : ℝ) ≤ q₁ 0 ∧ p₁.2.1 * q₁ 0 < q₁ 1 ∧ q₁ 1 < p₁.2.2 * q₁ 0) →
        (let p₂ := domSliceParams M k₂
         let q₂ := ((dom12_rotZ90Inv)^[p₂.1]) u
         (1 / 2 : ℝ) ≤ q₂ 0 ∧ p₂.2.1 * q₂ 0 < q₂ 1 ∧ q₂ 1 < p₂.2.2 * q₂ 0) →
        False) ∧
      (∀ k₁ < M, ∀ k₂ < M, k₁ < k₂ → ∀ u : R3,
        (let p₁ := domSliceParams M k₁
         ((dom12_rotZ90Inv)^[p₁.1]) u ∈ dom12_eastFrustum p₁.2.1 p₁.2.2) →
        (let p₂ := domSliceParams M k₂
         ((dom12_rotZ90Inv)^[p₂.1]) u ∈ dom12_eastFrustum p₂.2.1 p₂.2.2) →
        ((k₂ = k₁ + 1 ∧
          (let p₁ := domSliceParams M k₁; let q₁ := ((dom12_rotZ90Inv)^[p₁.1]) u; q₁ 1 = p₁.2.2 * q₁ 0) ∧
          (let p₂ := domSliceParams M k₂; let q₂ := ((dom12_rotZ90Inv)^[p₂.1]) u; q₂ 1 = p₂.2.1 * q₂ 0)) ∨
         (k₁ = 0 ∧ k₂ = M - 1 ∧
          (let p₁ := domSliceParams M k₁; let q₁ := ((dom12_rotZ90Inv)^[p₁.1]) u; q₁ 1 = p₁.2.1 * q₁ 0) ∧
          (let p₂ := domSliceParams M k₂; let q₂ := ((dom12_rotZ90Inv)^[p₂.1]) u; q₂ 1 = p₂.2.2 * q₂ 0)))) := by
    have hFin3Cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
    have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
    have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
    have hAddApp : ∀ (x y : R3) (i : Fin 3), (x + y) i = x i + y i := fun _ _ _ => rfl
    have hSmulApp : ∀ (c : ℝ) (x : R3) (i : Fin 3), (c • x) i = c * x i := fun _ _ _ => rfl
    let N : ℕ := M - 3
    have hN7 : 7 ≤ N := by dsimp only [N]; omega
    have hM_eq : M = N + 3 := by dsimp only [N]; omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hMemIdx : ∀ idx : ℕ × Fin 4 × Fin 3, idx ∈ allPrismIndices M ↔ idx.1 < M := by
      rintro ⟨k, j, m⟩
      simp [allPrismIndices, List.mem_flatMap, List.mem_range, List.mem_finRange]
    have hNodupIdx : (allPrismIndices M).Nodup := by
      dsimp only [allPrismIndices]
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro k _
        rw [List.nodup_flatMap]
        refine ⟨fun j _ => List.Nodup.map (fun m₁ m₂ h => by injection h with _ hjm; injection hjm)
          (List.nodup_finRange 3), ?_⟩
        refine (List.nodup_finRange 4).imp (fun {j₁ j₂} hne x hx1 hx2 => ?_)
        simp only [List.mem_map] at hx1 hx2
        rcases hx1 with ⟨_, _, rfl⟩
        rcases hx2 with ⟨_, _, heq⟩
        injection heq with _ hjm
        injection hjm with hj _
        exact hne hj.symm
      · refine List.nodup_range.imp (fun {k₁ k₂} hne x hx1 hx2 => ?_)
        simp only [List.mem_flatMap, List.mem_map] at hx1 hx2
        rcases hx1 with ⟨_, _, _, _, rfl⟩
        rcases hx2 with ⟨_, _, _, _, heq⟩
        injection heq with hk _
        exact hne hk.symm
    have hSliceEast : ∀ {k : ℕ}, k < N →
        domSliceParams M k = (0, -1 + 2 * (k : ℝ) / (N : ℝ), -1 + 2 * ((k + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      intro k hk
      dsimp only [domSliceParams, N] at hk ⊢
      simp [hk]
    have hSliceNorth : domSliceParams M N = (1, -1, 1) := by
      have hnot : ¬ (N < M - 3) := by dsimp only [N]; omega
      have hsub : N - (M - 3) + 1 = 1 := by dsimp only [N]; omega
      simp [domSliceParams, hnot, hsub]
    have hSliceWest : domSliceParams M (N + 1) = (2, -1, 1) := by
      have hnot : ¬ (N + 1 < M - 3) := by dsimp only [N]; omega
      have hsub : (N + 1) - (M - 3) + 1 = 2 := by dsimp only [N]; omega
      simp [domSliceParams, hnot, hsub]
    have hSliceSouth : domSliceParams M (N + 2) = (3, -1, 1) := by
      have hnot : ¬ (N + 2 < M - 3) := by dsimp only [N]; omega
      have hsub : (N + 2) - (M - 3) + 1 = 3 := by dsimp only [N]; omega
      simp [domSliceParams, hnot, hsub]
    have hInvCoords : ∀ u : R3,
        ((dom12_rotZ90Inv)^[0]) u = u ∧
        (((dom12_rotZ90Inv)^[1]) u) 0 = u 1 ∧
        (((dom12_rotZ90Inv)^[1]) u) 1 = -u 0 ∧
        (((dom12_rotZ90Inv)^[1]) u) 2 = u 2 ∧
        (((dom12_rotZ90Inv)^[2]) u) 0 = -u 0 ∧
        (((dom12_rotZ90Inv)^[2]) u) 1 = -u 1 ∧
        (((dom12_rotZ90Inv)^[2]) u) 2 = u 2 ∧
        (((dom12_rotZ90Inv)^[3]) u) 0 = -u 1 ∧
        (((dom12_rotZ90Inv)^[3]) u) 1 = u 0 ∧
        (((dom12_rotZ90Inv)^[3]) u) 2 = u 2 := by
      intro u
      refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Function.iterate_succ_apply', dom12_rotZ90Inv, hMk0, hMk1, hMk2]
    have hSliceBounds : ∀ k < M, let p := domSliceParams M k; -1 ≤ p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 ≤ 1 := by
      intro k hk
      have hk_cases : k < N ∨ k = N ∨ k = N + 1 ∨ k = N + 2 := by omega
      rcases hk_cases with hkN | rfl | rfl | rfl
      · dsimp only; rw [hSliceEast hkN]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_add_one k
        have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ N)
        refine ⟨?_, ?_, ?_⟩
        · have : 0 ≤ 2 * (k : ℝ) / (N : ℝ) := div_nonneg (by linarith) (le_of_lt hN_pos)
          linarith
        · dsimp only
          rw [hk1]
          have : 2 * (k : ℝ) / (N : ℝ) < 2 * ((k : ℝ) + 1) / (N : ℝ) :=
            div_lt_div_of_pos_right (by linarith) hN_pos
          linarith
        · dsimp only
          have : 2 * ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 2 := by
            rw [div_le_iff₀ hN_pos]; linarith
          linarith
      · dsimp only; rw [hSliceNorth]; norm_num
      · dsimp only; rw [hSliceWest]; norm_num
      · dsimp only; rw [hSliceSouth]; norm_num
    have hSubdiv : ∀ y : ℝ, -1 ≤ y → y ≤ 1 →
        ∃ k < N, -1 + 2 * (k : ℝ) / (N : ℝ) ≤ y ∧ y ≤ -1 + 2 * ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
      intro y hy_lo hy_hi
      rcases lt_or_eq_of_le hy_hi with hy_lt | rfl
      · let s : ℝ := (y + 1) * (N : ℝ) / 2
        have hs0 : 0 ≤ s := by dsimp only [s]; nlinarith
        have hsN : s < (N : ℝ) := by dsimp only [s]; nlinarith
        let k : ℕ := (Int.floor s).toNat
        have hf0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
        have hk_int : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hf0
        have hk_real : (k : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hk_int
        have hk_le_s : (k : ℝ) ≤ s := by rw [hk_real]; exact Int.floor_le s
        have hs_lt_k1 : s < (k : ℝ) + 1 := by rw [hk_real]; exact Int.lt_floor_add_one s
        have hk_lt_N : k < N := by
          have : (k : ℝ) < (N : ℝ) := lt_of_le_of_lt hk_le_s hsN
          exact_mod_cast this
        refine ⟨k, hk_lt_N, ?_, ?_⟩
        · have hy_eq : y = -1 + 2 * s / (N : ℝ) := by dsimp only [s]; field_simp [hN_ne]; ring
          rw [hy_eq]
          have : 2 * (k : ℝ) / (N : ℝ) ≤ 2 * s / (N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hN_pos)
          linarith
        · have hy_eq : y = -1 + 2 * s / (N : ℝ) := by dsimp only [s]; field_simp [hN_ne]; ring
          rw [hy_eq, Nat.cast_add_one]
          have : 2 * s / (N : ℝ) ≤ 2 * ((k : ℝ) + 1) / (N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hN_pos)
          linarith
      · refine ⟨N - 1, by omega, ?_, ?_⟩
        · have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N - 1 ≤ N)
          have : 2 * ((N - 1 : ℕ) : ℝ) / (N : ℝ) ≤ 2 := by rw [div_le_iff₀ hN_pos]; linarith
          linarith
        · have hsub : N - 1 + 1 = N := by omega
          rw [hsub]; field_simp [hN_ne]; linarith
    have hTorusCov : ∀ u ∈ plSolidTorus (3 / 2), ∃ k < M,
        let p := domSliceParams M k
        ((dom12_rotZ90Inv)^[p.1]) u ∈ dom12_eastFrustum p.2.1 p.2.2 := by
      intro u hu
      have hdist : max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) ≤ 3 / 2 := hu
      have hm1 : |max (|u 0|) (|u 1|) - 2| ≤ 3 / 2 := le_trans (le_max_left _ _) hdist
      have hu2 : |u 2| ≤ 3 / 2 := le_trans (le_max_right _ _) hdist
      have hm_lo : (1 / 2 : ℝ) ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp hm1).1]
      have hm_hi : max (|u 0|) (|u 1|) ≤ 7 / 2 := by linarith [(abs_le.mp hm1).2]
      obtain ⟨hI0, hI1_0, hI1_1, hI1_2, hI2_0, hI2_1, hI2_2, hI3_0, hI3_1, hI3_2⟩ := hInvCoords u
      rcases le_total |u 1| |u 0| with h10 | h01
      · have hm_eq : max (|u 0|) (|u 1|) = |u 0| := max_eq_left h10
        rw [hm_eq] at hm_lo hm_hi
        rcases le_total 0 (u 0) with hu0p | hu0n
        · rw [abs_of_nonneg hu0p] at hm_lo hm_hi h10
          rcases abs_le.mp h10 with ⟨hu1_lo, hu1_hi⟩
          have hu0_pos : 0 < u 0 := by linarith
          have hy_lo : -1 ≤ u 1 / u 0 := by rw [le_div_iff₀ hu0_pos]; linarith
          have hy_hi : u 1 / u 0 ≤ 1 := by rw [div_le_iff₀ hu0_pos]; linarith
          obtain ⟨k, hkN, hak, hbk⟩ := hSubdiv (u 1 / u 0) hy_lo hy_hi
          refine ⟨k, by omega, ?_⟩
          dsimp only; rw [hSliceEast hkN]
          dsimp only [dom12_eastFrustum, Set.mem_ofPred_eq]
          rw [hI0]
          rw [le_div_iff₀ hu0_pos] at hak
          rw [div_le_iff₀ hu0_pos] at hbk
          exact ⟨hm_lo, hm_hi, hu2, hak, hbk⟩
        · rw [abs_of_nonpos hu0n] at hm_lo hm_hi h10
          rcases abs_le.mp h10 with ⟨hu1_lo, hu1_hi⟩
          refine ⟨N + 1, by omega, ?_⟩
          dsimp only; rw [hSliceWest]
          dsimp only [dom12_eastFrustum, Set.mem_ofPred_eq]
          rw [hI2_0, hI2_1, hI2_2]
          exact ⟨hm_lo, hm_hi, hu2, by linarith, by linarith⟩
      · have hm_eq : max (|u 0|) (|u 1|) = |u 1| := max_eq_right h01
        rw [hm_eq] at hm_lo hm_hi
        rcases le_total 0 (u 1) with hu1p | hu1n
        · rw [abs_of_nonneg hu1p] at hm_lo hm_hi h01
          rcases abs_le.mp h01 with ⟨hu0_lo, hu0_hi⟩
          refine ⟨N, by omega, ?_⟩
          dsimp only; rw [hSliceNorth]
          dsimp only [dom12_eastFrustum, Set.mem_ofPred_eq]
          rw [hI1_0, hI1_1, hI1_2]
          exact ⟨hm_lo, hm_hi, hu2, by linarith, by linarith⟩
        · rw [abs_of_nonpos hu1n] at hm_lo hm_hi h01
          rcases abs_le.mp h01 with ⟨hu0_lo, hu0_hi⟩
          refine ⟨N + 2, by omega, ?_⟩
          dsimp only; rw [hSliceSouth]
          dsimp only [dom12_eastFrustum, Set.mem_ofPred_eq]
          rw [hI3_0, hI3_1, hI3_2]
          exact ⟨hm_lo, hm_hi, hu2, by linarith, by linarith⟩
    have hCoreIff : ∀ u : R3, u ∈ plCoreSquare ↔
        ∃ k < M, u ∈ segment ℝ (domCorePt M k) (domCoreNextPt M k) := by
      have hRotCoreCoords : ∀ (s : ℝ),
          ((rotZ90)^[0]) (BraidClosure.mkR3 2 (2 * s) 0) = BraidClosure.mkR3 2 (2 * s) 0 ∧
          ((rotZ90)^[1]) (BraidClosure.mkR3 2 (2 * s) 0) = BraidClosure.mkR3 (-(2 * s)) 2 0 ∧
          ((rotZ90)^[2]) (BraidClosure.mkR3 2 (2 * s) 0) = BraidClosure.mkR3 (-2) (-(2 * s)) 0 ∧
          ((rotZ90)^[3]) (BraidClosure.mkR3 2 (2 * s) 0) = BraidClosure.mkR3 (2 * s) (-2) 0 := by
        intro s
        refine ⟨rfl, ?_, ?_, ?_⟩ <;> {
          ext i; rcases hFin3Cases i with rfl | rfl | rfl <;>
          simp [Function.iterate_succ_apply', rotZ90, BraidClosure.mkR3]
        }
      intro u
      constructor
      · rintro ⟨hm2, hu2⟩
        rcases le_total |u 1| |u 0| with h10 | h01
        · have hu0_abs : |u 0| = 2 := by linarith [max_eq_left h10]
          rw [hu0_abs] at h10
          rcases abs_le.mp h10 with ⟨hu1_lo, hu1_hi⟩
          rcases eq_or_eq_neg_of_abs_eq hu0_abs with hu0 | hu0
          · obtain ⟨k, hkN, hak, hbk⟩ := hSubdiv (u 1 / 2) (by linarith) (by linarith)
            let p := domSliceParams M k
            have hp : p = (0, -1 + 2 * (k : ℝ) / (N : ℝ), -1 + 2 * ((k + 1 : ℕ) : ℝ) / (N : ℝ)) := hSliceEast hkN
            obtain ⟨ha_bd, hab, hb_bd⟩ := hSliceBounds k (by omega)
            have hba : p.2.2 - p.2.1 ≠ 0 := ne_of_gt (by linarith)
            let θ : ℝ := (u 1 / 2 - p.2.1) / (p.2.2 - p.2.1)
            have hp21 : p.2.1 = -1 + 2 * (k : ℝ) / (N : ℝ) := by dsimp [p]; rw [hSliceEast hkN]
            have hp22 : p.2.2 = -1 + 2 * ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by dsimp [p]; rw [hSliceEast hkN]
            have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
            have hθ1 : θ ≤ 1 := by
              dsimp only [θ]; rw [div_le_iff₀ (by linarith)]; linarith
            refine ⟨k, by omega, 1 - θ, θ, by linarith, hθ0, by ring, ?_⟩
            dsimp only [domCorePt, domCoreNextPt]
            change (1 - θ) • ((rotZ90)^[p.1]) (BraidClosure.mkR3 2 (2 * p.2.1) 0) +
                θ • ((rotZ90)^[p.1]) (BraidClosure.mkR3 2 (2 * p.2.2) 0) = u
            have hp1 : p.1 = 0 := by rw [hp]
            rw [hp1]; dsimp only [Function.iterate_zero, id_eq]
            ext i; rcases hFin3Cases i with rfl | rfl | rfl
            · simp [hAddApp, hSmulApp, hMk0, hu0]; ring
            · simp only [hAddApp, hSmulApp, hMk1]
              dsimp only [θ]; field_simp [hba]; ring
            · simp [hAddApp, hSmulApp, hMk2, hu2]
          · let θ : ℝ := (2 - u 1) / 4
            refine ⟨N + 1, by omega, 1 - θ, θ, by dsimp [θ]; linarith, by dsimp [θ]; linarith, by ring, ?_⟩
            dsimp only [domCorePt, domCoreNextPt]
            rw [hSliceWest]
            rw [(hRotCoreCoords (-1)).2.2.1, (hRotCoreCoords 1).2.2.1]
            ext i; rcases hFin3Cases i with rfl | rfl | rfl
            · simp [hAddApp, hSmulApp, hMk0, hu0]; ring
            · simp [hAddApp, hSmulApp, hMk1, θ]; ring
            · simp [hAddApp, hSmulApp, hMk2, hu2]
        · have hu1_abs : |u 1| = 2 := by linarith [max_eq_right h01]
          rw [hu1_abs] at h01
          rcases abs_le.mp h01 with ⟨hu0_lo, hu0_hi⟩
          rcases eq_or_eq_neg_of_abs_eq hu1_abs with hu1 | hu1
          · let θ : ℝ := (2 - u 0) / 4
            refine ⟨N, by omega, 1 - θ, θ, by dsimp [θ]; linarith, by dsimp [θ]; linarith, by ring, ?_⟩
            dsimp only [domCorePt, domCoreNextPt]
            rw [hSliceNorth]
            rw [(hRotCoreCoords (-1)).2.1, (hRotCoreCoords 1).2.1]
            ext i; rcases hFin3Cases i with rfl | rfl | rfl
            · simp [hAddApp, hSmulApp, hMk0, θ]; ring
            · simp [hAddApp, hSmulApp, hMk1, hu1]; ring
            · simp [hAddApp, hSmulApp, hMk2, hu2]
          · let θ : ℝ := (u 0 + 2) / 4
            refine ⟨N + 2, by omega, 1 - θ, θ, by dsimp [θ]; linarith, by dsimp [θ]; linarith, by ring, ?_⟩
            dsimp only [domCorePt, domCoreNextPt]
            rw [hSliceSouth]
            rw [(hRotCoreCoords (-1)).2.2.2, (hRotCoreCoords 1).2.2.2]
            ext i; rcases hFin3Cases i with rfl | rfl | rfl
            · simp [hAddApp, hSmulApp, hMk0, θ]; ring
            · simp [hAddApp, hSmulApp, hMk1, hu1]; ring
            · simp [hAddApp, hSmulApp, hMk2, hu2]
      · rintro ⟨k, hkM, α, β, hα, hβ, hαβ, rfl⟩
        obtain ⟨ha_bd, hab, hb_bd⟩ := hSliceBounds k hkM
        set p := domSliceParams M k
        let s : ℝ := α * p.2.1 + β * p.2.2
        have hs_lo : -1 ≤ s := by
          calc -1 = (α + β) * (-1) := by rw [hαβ]; ring
            _ = α * (-1) + β * (-1) := by ring
            _ ≤ α * p.2.1 + β * p.2.2 := add_le_add (mul_le_mul_of_nonneg_left ha_bd hα)
                (mul_le_mul_of_nonneg_left (by linarith) hβ)
        have hs_hi : s ≤ 1 := by
          calc α * p.2.1 + β * p.2.2
              ≤ α * 1 + β * 1 := add_le_add (mul_le_mul_of_nonneg_left (by linarith) hα)
                (mul_le_mul_of_nonneg_left hb_bd hβ)
            _ = 1 := by linarith
        have hs_abs : |2 * s| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hk_cases : k < N ∨ k = N ∨ k = N + 1 ∨ k = N + 2 := by omega
        have hp1_cases : p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3 := by
          dsimp only [p]
          rcases hk_cases with hkN | rfl | rfl | rfl
          · rw [hSliceEast hkN]; exact Or.inl rfl
          · rw [hSliceNorth]; exact Or.inr (Or.inl rfl)
          · rw [hSliceWest]; exact Or.inr (Or.inr (Or.inl rfl))
          · rw [hSliceSouth]; exact Or.inr (Or.inr (Or.inr rfl))
        change max (|(α • ((rotZ90)^[p.1]) (BraidClosure.mkR3 2 (2 * p.2.1) 0) +
                      β • ((rotZ90)^[p.1]) (BraidClosure.mkR3 2 (2 * p.2.2) 0)) 0|)
                   (|(α • ((rotZ90)^[p.1]) (BraidClosure.mkR3 2 (2 * p.2.1) 0) +
                      β • ((rotZ90)^[p.1]) (BraidClosure.mkR3 2 (2 * p.2.2) 0)) 1|) = 2 ∧
               (α • ((rotZ90)^[p.1]) (BraidClosure.mkR3 2 (2 * p.2.1) 0) +
                β • ((rotZ90)^[p.1]) (BraidClosure.mkR3 2 (2 * p.2.2) 0)) 2 = 0
        rcases hp1_cases with hp0 | hp1 | hp2 | hp3
        · rw [hp0, (hRotCoreCoords p.2.1).1, (hRotCoreCoords p.2.2).1]
          simp only [hAddApp, hSmulApp, hMk0, hMk1, hMk2]
          have h0 : α * 2 + β * 2 = 2 := by linarith
          have h1 : α * (2 * p.2.1) + β * (2 * p.2.2) = 2 * s := by dsimp [s]; ring
          rw [h0, h1, show |(2 : ℝ)| = 2 by norm_num, max_eq_left hs_abs]
          exact ⟨rfl, by ring⟩
        · rw [hp1, (hRotCoreCoords p.2.1).2.1, (hRotCoreCoords p.2.2).2.1]
          simp only [hAddApp, hSmulApp, hMk0, hMk1, hMk2]
          have h0 : α * -(2 * p.2.1) + β * -(2 * p.2.2) = -(2 * s) := by dsimp [s]; ring
          have h1 : α * 2 + β * 2 = 2 := by linarith
          rw [h0, h1, abs_neg, show |(2 : ℝ)| = 2 by norm_num, max_eq_right hs_abs]
          exact ⟨rfl, by ring⟩
        · rw [hp2, (hRotCoreCoords p.2.1).2.2.1, (hRotCoreCoords p.2.2).2.2.1]
          simp only [hAddApp, hSmulApp, hMk0, hMk1, hMk2]
          have h0 : α * (-2) + β * (-2) = -2 := by linarith
          have h1 : α * -(2 * p.2.1) + β * -(2 * p.2.2) = -(2 * s) := by dsimp [s]; ring
          rw [h0, h1, show |(-2 : ℝ)| = 2 by norm_num, abs_neg, max_eq_left hs_abs]
          exact ⟨rfl, by ring⟩
        · rw [hp3, (hRotCoreCoords p.2.1).2.2.2, (hRotCoreCoords p.2.2).2.2.2]
          simp only [hAddApp, hSmulApp, hMk0, hMk1, hMk2]
          have h0 : α * (2 * p.2.1) + β * (2 * p.2.2) = 2 * s := by dsimp [s]; ring
          have h1 : α * (-2) + β * (-2) = -2 := by linarith
          rw [h0, h1, show |(-2 : ℝ)| = 2 by norm_num, max_eq_right hs_abs]
          exact ⟨rfl, by ring⟩
    have hSectorInter : ∀ k₁ < M, ∀ k₂ < M, k₁ < k₂ → ∀ u : R3,
        (let p₁ := domSliceParams M k₁
         let q₁ := ((dom12_rotZ90Inv)^[p₁.1]) u
         (1 / 2 : ℝ) ≤ q₁ 0 ∧ p₁.2.1 * q₁ 0 ≤ q₁ 1 ∧ q₁ 1 ≤ p₁.2.2 * q₁ 0) →
        (let p₂ := domSliceParams M k₂
         let q₂ := ((dom12_rotZ90Inv)^[p₂.1]) u
         (1 / 2 : ℝ) ≤ q₂ 0 ∧ p₂.2.1 * q₂ 0 ≤ q₂ 1 ∧ q₂ 1 ≤ p₂.2.2 * q₂ 0) →
        ((k₂ = k₁ + 1 ∧
          (let p₁ := domSliceParams M k₁; let q₁ := ((dom12_rotZ90Inv)^[p₁.1]) u; q₁ 1 = p₁.2.2 * q₁ 0) ∧
          (let p₂ := domSliceParams M k₂; let q₂ := ((dom12_rotZ90Inv)^[p₂.1]) u; q₂ 1 = p₂.2.1 * q₂ 0)) ∨
         (k₁ = 0 ∧ k₂ = M - 1 ∧
          (let p₁ := domSliceParams M k₁; let q₁ := ((dom12_rotZ90Inv)^[p₁.1]) u; q₁ 1 = p₁.2.1 * q₁ 0) ∧
          (let p₂ := domSliceParams M k₂; let q₂ := ((dom12_rotZ90Inv)^[p₂.1]) u; q₂ 1 = p₂.2.2 * q₂ 0))) := by
      intro k₁ hk₁ k₂ hk₂ hlt u hs₁ hs₂
      dsimp only at hs₁ hs₂ ⊢
      obtain ⟨hI0, hI1_0, hI1_1, _, hI2_0, hI2_1, _, hI3_0, hI3_1, _⟩ := hInvCoords u
      have hk1_cases : k₁ < N ∨ k₁ = N ∨ k₁ = N + 1 := by omega
      have hk2_cases : k₂ < N ∨ k₂ = N ∨ k₂ = N + 1 ∨ k₂ = N + 2 := by omega
      rcases hk1_cases with hk1N | rfl | rfl
      · rw [hSliceEast hk1N] at hs₁ ⊢
        dsimp only at hs₁ ⊢
        rw [hI0] at hs₁ ⊢
        rcases hs₁ with ⟨hu0_lo, ha1_le, hb1_ge⟩
        have hu0_pos : 0 < u 0 := by linarith
        rcases hk2_cases with hk2N | rfl | rfl | rfl
        · rw [hSliceEast hk2N] at hs₂ ⊢
          dsimp only at hs₂ ⊢
          rw [hI0] at hs₂ ⊢
          rcases hs₂ with ⟨_, ha2_le, _⟩
          by_cases hk_adj : k₂ = k₁ + 1
          · subst hk_adj
            left; refine ⟨rfl, by linarith, by linarith⟩
          · exfalso
            have hk_gap : k₁ + 2 ≤ k₂ := by omega
            have hk_real : ((k₁ + 1 : ℕ) : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hk_gap
            have hslope_lt : -1 + 2 * ((k₁ + 1 : ℕ) : ℝ) / (N : ℝ) < -1 + 2 * (k₂ : ℝ) / (N : ℝ) := by
              have : 2 * ((k₁ + 1 : ℕ) : ℝ) / (N : ℝ) < 2 * (k₂ : ℝ) / (N : ℝ) :=
                div_lt_div_of_pos_right (by linarith) hN_pos
              linarith
            have hmul_lt : (-1 + 2 * ((k₁ + 1 : ℕ) : ℝ) / (N : ℝ)) * u 0 <
                (-1 + 2 * (k₂ : ℝ) / (N : ℝ)) * u 0 :=
              mul_lt_mul_of_pos_right hslope_lt hu0_pos
            linarith
        · rw [hSliceNorth] at hs₂ ⊢
          dsimp only at hs₂ ⊢
          rw [hI1_0, hI1_1] at hs₂ ⊢
          rcases hs₂ with ⟨hu1_lo, hnu_lo, hnu_hi⟩
          by_cases hk_last : k₁ + 1 = N
          · have hb1_eq : -1 + 2 * ((k₁ + 1 : ℕ) : ℝ) / (N : ℝ) = 1 := by
              rw [hk_last]; field_simp [hN_ne]; ring
            rw [hb1_eq] at hb1_ge ⊢
            left; exact ⟨hk_last.symm, by linarith, by linarith⟩
          · exfalso
            have hk_lt : k₁ + 1 < N := by omega
            have hk_real : ((k₁ + 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hk_lt
            have hb1_lt : -1 + 2 * ((k₁ + 1 : ℕ) : ℝ) / (N : ℝ) < 1 := by
              have : 2 * ((k₁ + 1 : ℕ) : ℝ) / (N : ℝ) < 2 := by rw [div_lt_iff₀ hN_pos]; linarith
              linarith
            have hmul_lt : (-1 + 2 * ((k₁ + 1 : ℕ) : ℝ) / (N : ℝ)) * u 0 < 1 * u 0 :=
              mul_lt_mul_of_pos_right hb1_lt hu0_pos
            linarith
        · exfalso
          rw [hSliceWest] at hs₂; dsimp only at hs₂; rw [hI2_0] at hs₂
          linarith [hs₂.1]
        · rw [hSliceSouth] at hs₂ ⊢
          dsimp only at hs₂ ⊢
          rw [hI3_0, hI3_1] at hs₂ ⊢
          rcases hs₂ with ⟨hu1_lo, hsu_lo, hsu_hi⟩
          by_cases hk0 : k₁ = 0
          · subst hk0
            have ha0_eq : -1 + 2 * ((0 : ℕ) : ℝ) / (N : ℝ) = -1 := by norm_num
            rw [ha0_eq] at ha1_le ⊢
            right; exact ⟨rfl, by omega, by linarith, by linarith⟩
          · exfalso
            have hk_pos : 1 ≤ k₁ := by omega
            have hk_real : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk_pos
            have ha1_gt : -1 < -1 + 2 * (k₁ : ℝ) / (N : ℝ) := by
              have : 0 < 2 * (k₁ : ℝ) / (N : ℝ) := div_pos (by linarith) hN_pos
              linarith
            have hmul_lt : (-1 : ℝ) * u 0 < (-1 + 2 * (k₁ : ℝ) / (N : ℝ)) * u 0 :=
              mul_lt_mul_of_pos_right ha1_gt hu0_pos
            linarith
      · rw [hSliceNorth] at hs₁ ⊢
        dsimp only at hs₁ ⊢
        rw [hI1_0, hI1_1] at hs₁ ⊢
        rcases hs₁ with ⟨hu1_lo, hnu_lo, hnu_hi⟩
        rcases hk2_cases with hk2N | rfl | rfl | rfl
        · omega
        · omega
        · rw [hSliceWest] at hs₂ ⊢
          dsimp only at hs₂ ⊢
          rw [hI2_0, hI2_1] at hs₂ ⊢
          rcases hs₂ with ⟨_, hwu_lo, _⟩
          left; exact ⟨rfl, by linarith, by linarith⟩
        · exfalso
          rw [hSliceSouth] at hs₂; dsimp only at hs₂; rw [hI3_0] at hs₂
          linarith [hs₂.1]
      · rw [hSliceWest] at hs₁ ⊢
        dsimp only at hs₁ ⊢
        rw [hI2_0, hI2_1] at hs₁ ⊢
        rcases hs₁ with ⟨hu0_lo, hwu_lo, hwu_hi⟩
        rcases hk2_cases with hk2N | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · rw [hSliceSouth] at hs₂ ⊢
          dsimp only at hs₂ ⊢
          rw [hI3_0, hI3_1] at hs₂ ⊢
          rcases hs₂ with ⟨_, _, hsu_hi⟩
          left; exact ⟨rfl, by linarith, by linarith⟩
    have hOpenDisj : ∀ k₁ < M, ∀ k₂ < M, k₁ ≠ k₂ → ∀ u : R3,
        (let p₁ := domSliceParams M k₁
         let q₁ := ((dom12_rotZ90Inv)^[p₁.1]) u
         (1 / 2 : ℝ) ≤ q₁ 0 ∧ p₁.2.1 * q₁ 0 < q₁ 1 ∧ q₁ 1 < p₁.2.2 * q₁ 0) →
        (let p₂ := domSliceParams M k₂
         let q₂ := ((dom12_rotZ90Inv)^[p₂.1]) u
         (1 / 2 : ℝ) ≤ q₂ 0 ∧ p₂.2.1 * q₂ 0 < q₂ 1 ∧ q₂ 1 < p₂.2.2 * q₂ 0) →
        False := by
      intro k₁ hk₁ k₂ hk₂ hne u ho₁ ho₂
      dsimp only at ho₁ ho₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases hSectorInter k₁ hk₁ k₂ hk₂ hlt u
          ⟨ho₁.1, le_of_lt ho₁.2.1, le_of_lt ho₁.2.2⟩
          ⟨ho₂.1, le_of_lt ho₂.2.1, le_of_lt ho₂.2.2⟩ with ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩
        · dsimp only at h1; linarith [ho₁.2.2]
        · dsimp only at h1; linarith [ho₁.2.1]
      · rcases hSectorInter k₂ hk₂ k₁ hk₁ hgt u
          ⟨ho₂.1, le_of_lt ho₂.2.1, le_of_lt ho₂.2.2⟩
          ⟨ho₁.1, le_of_lt ho₁.2.1, le_of_lt ho₁.2.2⟩ with ⟨_, h2, _⟩ | ⟨_, _, h2, _⟩
        · dsimp only at h2; linarith [ho₂.2.2]
        · dsimp only at h2; linarith [ho₂.2.1]
    have hClosedInter : ∀ k₁ < M, ∀ k₂ < M, k₁ < k₂ → ∀ u : R3,
        (let p₁ := domSliceParams M k₁
         ((dom12_rotZ90Inv)^[p₁.1]) u ∈ dom12_eastFrustum p₁.2.1 p₁.2.2) →
        (let p₂ := domSliceParams M k₂
         ((dom12_rotZ90Inv)^[p₂.1]) u ∈ dom12_eastFrustum p₂.2.1 p₂.2.2) →
        ((k₂ = k₁ + 1 ∧
          (let p₁ := domSliceParams M k₁; let q₁ := ((dom12_rotZ90Inv)^[p₁.1]) u; q₁ 1 = p₁.2.2 * q₁ 0) ∧
          (let p₂ := domSliceParams M k₂; let q₂ := ((dom12_rotZ90Inv)^[p₂.1]) u; q₂ 1 = p₂.2.1 * q₂ 0)) ∨
         (k₁ = 0 ∧ k₂ = M - 1 ∧
          (let p₁ := domSliceParams M k₁; let q₁ := ((dom12_rotZ90Inv)^[p₁.1]) u; q₁ 1 = p₁.2.1 * q₁ 0) ∧
          (let p₂ := domSliceParams M k₂; let q₂ := ((dom12_rotZ90Inv)^[p₂.1]) u; q₂ 1 = p₂.2.2 * q₂ 0))) := by
      intro k₁ hk₁ k₂ hk₂ hlt u hf₁ hf₂
      exact hSectorInter k₁ hk₁ k₂ hk₂ hlt u
        ⟨hf₁.1, hf₁.2.2.2.1, hf₁.2.2.2.2⟩
        ⟨hf₂.1, hf₂.2.2.2.1, hf₂.2.2.2.2⟩
    exact ⟨hMemIdx, hNodupIdx, hSliceBounds, hTorusCov, hCoreIff, hOpenDisj, hClosedInter⟩
  have hS3 := hS3_S4.1
  have hS4 := hS3_S4.2
  obtain ⟨hMemIdx, hNodupIdx, hSliceBounds, hTorusCov, hCoreIff, hOpenDisj, hClosedInter⟩ := hS6
  have hFin3Mk : ∀ m : Fin 3, m = ⟨0, by decide⟩ ∨ m = ⟨1, by decide⟩ ∨ m = ⟨2, by decide⟩ := by decide
  have hDomEqRot : ∀ (k : ℕ) (j : Fin 4) (m : Fin 3),
      domTet M k j m =
        dom12_rotTet (domSliceParams M k).1
          (dom12_eastTet (domSliceParams M k).2.1 (domSliceParams M k).2.2 j m) := by
    intro k j m
    rcases h : domSliceParams M k with ⟨rot_m, a, b⟩
    have hCore1 : domCorePt M k = ((rotZ90)^[rot_m]) (dom12_eastCore a) := by
      dsimp only [domCorePt, dom12_eastCore]; rw [h]
    have hCore2 : domCoreNextPt M k = ((rotZ90)^[rot_m]) (dom12_eastCore b) := by
      dsimp only [domCoreNextPt, dom12_eastCore]; rw [h]
    have hCor1 : domCornerPt M k (3 / 2) = fun r => ((rotZ90)^[rot_m]) (dom12_eastCorner a r) := by
      funext r; dsimp only [domCornerPt, dom12_eastCorner]; rw [h]
    have hCor2 : domCornerNextPt M k (3 / 2) = fun r => ((rotZ90)^[rot_m]) (dom12_eastCorner b r) := by
      funext r; dsimp only [domCornerNextPt, dom12_eastCorner]; rw [h]
    dsimp only [domTet, dom12_eastTet, dom12_rotTet]
    rw [hCore1, hCore2, hCor1, hCor2]
    rcases hFin3Mk m with rfl | rfl | rfl <;> rfl
  have hDomDetPos : ∀ (k : ℕ), k < M → ∀ (j : Fin 4) (m : Fin 3), 0 < tetDet (domTet M k j m) := by
    intro k hk j m
    obtain ⟨ha, hab, hb⟩ := hSliceBounds k hk
    rw [hDomEqRot, (hS4 (domSliceParams M k).1).2.2.2.1]
    exact (hS5 _ _ ha hab hb).1 j m
  have hConj1 : ∀ idx ∈ allPrismIndices M, 0 < tetDet (domTet M idx.1 idx.2.1 idx.2.2) :=
    fun idx hidx => hDomDetPos idx.1 ((hMemIdx idx).mp hidx) idx.2.1 idx.2.2
  have hLocalBridge : ∀ (k : ℕ), k < M → ∀ (j : Fin 4) (m : Fin 3) (u : R3),
      let p := domSliceParams M k
      let q := ((dom12_rotZ90Inv)^[p.1]) u
      let T := domTet M k j m
      (u ∈ polyCellSet (tetCell T) →
        q ∈ dom12_eastFrustum p.2.1 p.2.2 ∧
        plTorusDist u = (3 / 2 : ℝ) * (if m.val = 2 then tetBary2 T u + tetBary3 T u else 1 - tetBary0 T u) ∧
        plTorusDist u ≤ 3 / 2 ∧
        (∀ v : Bool × Option (Fin 4),
          dom12_eastSliceWeight p.2.1 p.2.2 q v =
            dom12_baryPrismWeight j m (tetBary0 T u) (tetBary1 T u) (tetBary2 T u) (tetBary3 T u) v)) ∧
      (u ∈ interior (polyCellSet (tetCell T)) →
        0 < tetBary0 T u ∧ 0 < tetBary1 T u ∧ 0 < tetBary2 T u ∧ 0 < tetBary3 T u ∧
        (1 / 2 : ℝ) ≤ q 0 ∧ p.2.1 * q 0 < q 1 ∧ q 1 < p.2.2 * q 0) ∧
      (∀ ratio : ℝ, u ∈ polyCellSet (truncTetCell T m ratio) ↔
        u ∈ polyCellSet (tetCell T) ∧ plTorusDist u ≤ (3 / 2 : ℝ) * ratio) := by
    intro k hk j m u
    dsimp only
    set p := domSliceParams M k
    set q := ((dom12_rotZ90Inv)^[p.1]) u
    set T_E := dom12_eastTet p.2.1 p.2.2 j m
    set T := domTet M k j m
    have hT_rot : T = dom12_rotTet p.1 T_E := hDomEqRot k j m
    obtain ⟨ha, hab, hb⟩ := hSliceBounds k hk
    have hDetTE : 0 < tetDet T_E := (hS5 p.2.1 p.2.2 ha hab hb).1 j m
    have hDetT : 0 < tetDet T := hDomDetPos k hk j m
    have hu_eq : ((rotZ90)^[p.1]) q = u := ((hS4 p.1).1 u).1
    have hDist_eq : plTorusDist u = plTorusDist q := by
      rw [← hu_eq]; exact ((hS4 p.1).2.2.1 q).1
    obtain ⟨hb0_eq, hb1_eq, hb2_eq, hb3_eq⟩ := (hS4 p.1).2.2.2.2.1 T_E q
    rw [← hT_rot, hu_eq] at hb0_eq hb1_eq hb2_eq hb3_eq
    have hCell_iff : u ∈ polyCellSet (tetCell T) ↔ q ∈ polyCellSet (tetCell T_E) := by
      have h := ((hS4 p.1).2.2.2.2.2 T_E q).1
      rwa [← hT_rot, hu_eq] at h
    have hInt_iff : u ∈ interior (polyCellSet (tetCell T)) ↔ q ∈ interior (polyCellSet (tetCell T_E)) := by
      have h := ((hS4 p.1).2.2.2.2.2 T_E q).2.1
      rwa [← hT_rot, hu_eq] at h
    have hPartA : u ∈ polyCellSet (tetCell T) →
        q ∈ dom12_eastFrustum p.2.1 p.2.2 ∧
        plTorusDist u = (3 / 2 : ℝ) * (if m.val = 2 then tetBary2 T u + tetBary3 T u else 1 - tetBary0 T u) ∧
        plTorusDist u ≤ 3 / 2 ∧
        (∀ v : Bool × Option (Fin 4),
          dom12_eastSliceWeight p.2.1 p.2.2 q v =
            dom12_baryPrismWeight j m (tetBary0 T u) (tetBary1 T u) (tetBary2 T u) (tetBary3 T u) v) := by
      intro hu
      have hq_cell : q ∈ polyCellSet (tetCell T_E) := hCell_iff.mp hu
      obtain ⟨hb0, hb1, hb2, hb3⟩ := ((hS3 T_E hDetTE).2.2.1 q).mp hq_cell
      obtain ⟨hsum, hq_recon⟩ := (hS3 T_E hDetTE).1 q
      obtain ⟨hfrust, _, hdist_q, hweight⟩ :=
        (hS5 p.2.1 p.2.2 ha hab hb).2.1 j m
          (tetBary0 T_E q) (tetBary1 T_E q) (tetBary2 T_E q) (tetBary3 T_E q)
          hb0 hb1 hb2 hb3 hsum
      rw [← hq_recon] at hfrust hdist_q hweight
      have hdist_u : plTorusDist u = (3 / 2 : ℝ) *
          (if m.val = 2 then tetBary2 T u + tetBary3 T u else 1 - tetBary0 T u) := by
        rw [hDist_eq, hdist_q, hb0_eq, hb2_eq, hb3_eq]
      have hdist_le : plTorusDist u ≤ 3 / 2 := by
        rw [hdist_u]
        split_ifs <;> linarith [hb0_eq, hb2_eq, hb3_eq]
      refine ⟨hfrust, hdist_u, hdist_le, fun v => ?_⟩
      rw [hweight v, hb0_eq, hb1_eq, hb2_eq, hb3_eq]
    have hPartB : u ∈ interior (polyCellSet (tetCell T)) →
        0 < tetBary0 T u ∧ 0 < tetBary1 T u ∧ 0 < tetBary2 T u ∧ 0 < tetBary3 T u ∧
        (1 / 2 : ℝ) ≤ q 0 ∧ p.2.1 * q 0 < q 1 ∧ q 1 < p.2.2 * q 0 := by
      intro hu_int
      have hq_int : q ∈ interior (polyCellSet (tetCell T_E)) := hInt_iff.mp hu_int
      obtain ⟨hp0, hp1, hp2, hp3⟩ := (hS3 T_E hDetTE).2.2.2.1 q hq_int
      obtain ⟨hsum, hq_recon⟩ := (hS3 T_E hDetTE).1 q
      obtain ⟨hfrust, hstrict, _, _⟩ :=
        (hS5 p.2.1 p.2.2 ha hab hb).2.1 j m
          (tetBary0 T_E q) (tetBary1 T_E q) (tetBary2 T_E q) (tetBary3 T_E q)
          (le_of_lt hp0) (le_of_lt hp1) (le_of_lt hp2) (le_of_lt hp3) hsum
      rw [← hq_recon] at hfrust hstrict
      obtain ⟨hs1, hs2⟩ := hstrict ⟨hp0, hp1⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, hfrust.1, hs1, hs2⟩
    refine ⟨hPartA, hPartB, fun ratio => ?_⟩
    rw [(hS3 T hDetT).2.2.2.2.2.2.1 m ratio u]
    constructor
    · rintro ⟨hu_cell, hcut⟩
      have hd := (hPartA hu_cell).2.1
      exact ⟨hu_cell, by linarith⟩
    · rintro ⟨hu_cell, hd_le⟩
      have hd := (hPartA hu_cell).2.1
      exact ⟨hu_cell, by linarith⟩
  let L := allPrismIndices M
  have hConj2 : IsPolyCellPartition (plSolidTorus (3 / 2))
      (L.map (fun idx => tetCell (domTet M idx.1 idx.2.1 idx.2.2))) := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨idx, hidx, rfl⟩
      exact (hS3 _ (hConj1 idx hidx)).2.2.2.2.1
    · intro i₁ i₂ hne
      have hi1 : i₁.val < L.length := by simpa only [List.length_map] using i₁.isLt
      have hi2 : i₂.val < L.length := by simpa only [List.length_map] using i₂.isLt
      rw [Set.disjoint_left]
      intro u hu1 hu2
      simp only [Fin.getElem_fin, List.getElem_map] at hu1 hu2
      set idx₁ := L[i₁.val]'hi1
      set idx₂ := L[i₂.val]'hi2
      have hidx_ne : idx₁ ≠ idx₂ := by
        intro heq
        have hiv : i₁.val = i₂.val := (hNodupIdx.getElem_inj_iff).mp heq
        exact hne (Fin.ext hiv)
      have hk1 : idx₁.1 < M := (hMemIdx idx₁).mp (List.getElem_mem _)
      have hk2 : idx₂.1 < M := (hMemIdx idx₂).mp (List.getElem_mem _)
      have hb1 := hLocalBridge idx₁.1 hk1 idx₁.2.1 idx₁.2.2 u
      have hb2 := hLocalBridge idx₂.1 hk2 idx₂.2.1 idx₂.2.2 u
      obtain ⟨hp1_0, hp1_1, hp1_2, hp1_3, ho1⟩ := hb1.2.1 hu1
      obtain ⟨hp2_0, hp2_1, hp2_2, hp2_3, ho2⟩ := hb2.2.1 hu2
      by_cases hk_eq : idx₁.1 = idx₂.1
      · have hjm_ne : (idx₁.2.1, idx₁.2.2) ≠ (idx₂.2.1, idx₂.2.2) := by
          intro hjm
          apply hidx_ne
          rcases idx₁ with ⟨k₁, j₁, m₁⟩
          rcases idx₂ with ⟨k₂, j₂, m₂⟩
          dsimp only at hk_eq hjm
          injection hjm with hj hm
          subst hk_eq hj hm; rfl
        have hw1 := (hb1.1 (interior_subset hu1)).2.2.2
        have hw2 := (hb2.1 (interior_subset hu2)).2.2.2
        obtain ⟨ha, hab, hb⟩ := hSliceBounds idx₁.1 hk1
        refine (hS5 _ _ ha hab hb).2.2.2.2 idx₁.2.1 idx₂.2.1 idx₁.2.2 idx₂.2.2
          (tetBary0 (domTet M idx₁.1 idx₁.2.1 idx₁.2.2) u)
          (tetBary1 (domTet M idx₁.1 idx₁.2.1 idx₁.2.2) u)
          (tetBary2 (domTet M idx₁.1 idx₁.2.1 idx₁.2.2) u)
          (tetBary3 (domTet M idx₁.1 idx₁.2.1 idx₁.2.2) u)
          (tetBary0 (domTet M idx₂.1 idx₂.2.1 idx₂.2.2) u)
          (tetBary1 (domTet M idx₂.1 idx₂.2.1 idx₂.2.2) u)
          (tetBary2 (domTet M idx₂.1 idx₂.2.1 idx₂.2.2) u)
          (tetBary3 (domTet M idx₂.1 idx₂.2.1 idx₂.2.2) u)
          hjm_ne hp1_0 hp1_1 hp1_2 hp1_3 hp2_0 hp2_1 hp2_2 hp2_3 (fun v => ?_)
        have hw2' : dom12_eastSliceWeight (domSliceParams M idx₁.1).2.1 (domSliceParams M idx₁.1).2.2
            (((dom12_rotZ90Inv)^[(domSliceParams M idx₁.1).1]) u) v =
            dom12_baryPrismWeight idx₂.2.1 idx₂.2.2
              (tetBary0 (domTet M idx₂.1 idx₂.2.1 idx₂.2.2) u)
              (tetBary1 (domTet M idx₂.1 idx₂.2.1 idx₂.2.2) u)
              (tetBary2 (domTet M idx₂.1 idx₂.2.1 idx₂.2.2) u)
              (tetBary3 (domTet M idx₂.1 idx₂.2.1 idx₂.2.2) u) v := by
          simpa only [hk_eq] using hw2 v
        exact (hw1 v).symm.trans hw2'
      · exact hOpenDisj idx₁.1 hk1 idx₂.1 hk2 hk_eq u ho1 ho2
    · ext u
      simp only [Set.mem_ofPred_eq, List.mem_map]
      constructor
      · intro hu
        obtain ⟨k, hk, hq_frust⟩ := hTorusCov u hu
        obtain ⟨ha, hab, hb⟩ := hSliceBounds k hk
        set p := domSliceParams M k
        obtain ⟨j, m, b₀, b₁, b₂, b₃, hb0, hb1, hb2, hb3, hsum, hq_eq⟩ :=
          (hS5 p.2.1 p.2.2 ha hab hb).2.2.1 (((dom12_rotZ90Inv)^[p.1]) u) hq_frust
        let T_E := dom12_eastTet p.2.1 p.2.2 j m
        have hDetTE : 0 < tetDet T_E := (hS5 p.2.1 p.2.2 ha hab hb).1 j m
        obtain ⟨hc0, hc1, hc2, hc3⟩ := (hS3 T_E hDetTE).2.1 b₀ b₁ b₂ b₃ hsum
        have hq_cell : ((dom12_rotZ90Inv)^[p.1]) u ∈ polyCellSet (tetCell T_E) := by
          rw [hq_eq, (hS3 T_E hDetTE).2.2.1]
          exact ⟨by rw [hc0]; exact hb0, by rw [hc1]; exact hb1,
            by rw [hc2]; exact hb2, by rw [hc3]; exact hb3⟩
        have hu_cell : u ∈ polyCellSet (tetCell (domTet M k j m)) := by
          have h := ((hS4 p.1).2.2.2.2.2 T_E (((dom12_rotZ90Inv)^[p.1]) u)).1.mpr hq_cell
          rwa [((hS4 p.1).1 u).1, ← hDomEqRot k j m] at h
        exact ⟨tetCell (domTet M k j m), ⟨(k, j, m), (hMemIdx (k, j, m)).mpr hk, rfl⟩, hu_cell⟩
      · rintro ⟨_, ⟨idx, hidx, rfl⟩, hu_cell⟩
        have hk : idx.1 < M := (hMemIdx idx).mp hidx
        exact (hLocalBridge idx.1 hk idx.2.1 idx.2.2 u).1 hu_cell |>.2.2.1
  have hTruncPart : ∀ (r ratio : ℝ), r = (3 / 2 : ℝ) * ratio → 0 < ratio → ratio ≤ 1 →
      IsPolyCellPartition (plSolidTorus r)
        (L.map (fun idx => truncTetCell (domTet M idx.1 idx.2.1 idx.2.2) idx.2.2 ratio)) := by
    intro r ratio hr hr0 hr1
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨idx, hidx, rfl⟩
      exact (hS3 _ (hConj1 idx hidx)).2.2.2.2.2.1 idx.2.2 ratio hr0 hr1
    · intro i₁ i₂ hne
      have hi1 : i₁.val < L.length := by simpa only [List.length_map] using i₁.isLt
      have hi2 : i₂.val < L.length := by simpa only [List.length_map] using i₂.isLt
      have hi1' : i₁.val < (L.map (fun idx => tetCell (domTet M idx.1 idx.2.1 idx.2.2))).length := by
        simpa only [List.length_map] using hi1
      have hi2' : i₂.val < (L.map (fun idx => tetCell (domTet M idx.1 idx.2.1 idx.2.2))).length := by
        simpa only [List.length_map] using hi2
      have hne' : (⟨i₁.val, hi1'⟩ : Fin _) ≠ ⟨i₂.val, hi2'⟩ := by
        intro h; exact hne (Fin.ext (Fin.mk.inj h))
      have hDisjTet := hConj2.2.1 ⟨i₁.val, hi1'⟩ ⟨i₂.val, hi2'⟩ hne'
      simp only [Fin.getElem_fin, List.getElem_map] at hDisjTet ⊢
      have hSub : ∀ (T : Tet3) (m : Fin 3), polyCellSet (truncTetCell T m ratio) ⊆ polyCellSet (tetCell T) :=
        fun T m x hx p hp => hx p (List.mem_append_left _ hp)
      exact hDisjTet.mono (interior_mono (hSub _ _)) (interior_mono (hSub _ _))
    · ext u
      simp only [Set.mem_ofPred_eq, List.mem_map]
      constructor
      · intro hu
        have hu32 : u ∈ plSolidTorus (3 / 2) := by
          change plTorusDist u ≤ 3 / 2
          have hu_r : plTorusDist u ≤ r := hu
          nlinarith
        rw [hConj2.2.2] at hu32
        rcases hu32 with ⟨_, hH, hu_tet⟩
        rcases List.mem_map.mp hH with ⟨idx, hidx, rfl⟩
        have hk : idx.1 < M := (hMemIdx idx).mp hidx
        have hu_trunc : u ∈ polyCellSet (truncTetCell (domTet M idx.1 idx.2.1 idx.2.2) idx.2.2 ratio) := by
          rw [(hLocalBridge idx.1 hk idx.2.1 idx.2.2 u).2.2 ratio]
          have hu_r : plTorusDist u ≤ r := hu
          exact ⟨hu_tet, by linarith⟩
        exact ⟨_, ⟨idx, hidx, rfl⟩, hu_trunc⟩
      · rintro ⟨_, ⟨idx, hidx, rfl⟩, hu_trunc⟩
        have hk : idx.1 < M := (hMemIdx idx).mp hidx
        rw [(hLocalBridge idx.1 hk idx.2.1 idx.2.2 u).2.2 ratio] at hu_trunc
        change plTorusDist u ≤ r
        linarith [hu_trunc.2]
  have hConj3 := hTruncPart 1 (2 / 3) (by norm_num) (by norm_num) (by norm_num)
  have hConj4 := hTruncPart (1 / 2) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have hConj6 : ∀ k < M, ∀ u ∈ segment ℝ (domCorePt M k) (domCoreNextPt M k),
      u ∈ polyCellSet (tetCell (domTet M k ⟨0, by decide⟩ ⟨2, by decide⟩)) := by
    have hPolyConv : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
      intro H x hx y hy α β hα hβ hαβ p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hx_p := hx p hp
      have hy_p := hy p hp
      calc α * inner ℝ p.1 x + β * inner ℝ p.1 y
          ≤ α * p.2 + β * p.2 := add_le_add (mul_le_mul_of_nonneg_left hx_p hα)
              (mul_le_mul_of_nonneg_left hy_p hβ)
        _ = (α + β) * p.2 := by ring
        _ = p.2 := by rw [hαβ, one_mul]
    intro k hk u hu
    let T := domTet M k ⟨0, by decide⟩ ⟨2, by decide⟩
    have hDet : 0 < tetDet T := hDomDetPos k hk ⟨0, by decide⟩ ⟨2, by decide⟩
    have hv0 : T.1 = domCorePt M k := rfl
    have hv1 : T.2.1 = domCoreNextPt M k := rfl
    have hIn0 : T.1 ∈ polyCellSet (tetCell T) := by
      obtain ⟨hb0, hb1, hb2, hb3⟩ := (hS3 T hDet).2.1 1 0 0 0 (by norm_num)
      have hsimp : (1 : ℝ) • T.1 + (0 : ℝ) • T.2.1 + (0 : ℝ) • T.2.2.1 + (0 : ℝ) • T.2.2.2 = T.1 := by simp
      rw [hsimp] at hb0 hb1 hb2 hb3
      rw [(hS3 T hDet).2.2.1]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hIn1 : T.2.1 ∈ polyCellSet (tetCell T) := by
      obtain ⟨hb0, hb1, hb2, hb3⟩ := (hS3 T hDet).2.1 0 1 0 0 (by norm_num)
      have hsimp : (0 : ℝ) • T.1 + (1 : ℝ) • T.2.1 + (0 : ℝ) • T.2.2.1 + (0 : ℝ) • T.2.2.2 = T.2.1 := by simp
      rw [hsimp] at hb0 hb1 hb2 hb3
      rw [(hS3 T hDet).2.2.1]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    rw [← hv0, ← hv1] at hu
    exact (hPolyConv (tetCell T)).segment_subset hIn0 hIn1 hu
  have hConj7 : ∀ (P_tgt : ℕ → R3) (Pc_tgt : ℕ → Fin 4 → R3),
      ∀ idx₁ ∈ allPrismIndices M, ∀ idx₂ ∈ allPrismIndices M, ∀ u : R3,
        u ∈ polyCellSet (tetCell (domTet M idx₁.1 idx₁.2.1 idx₁.2.2)) →
        u ∈ polyCellSet (tetCell (domTet M idx₂.1 idx₂.2.1 idx₂.2.2)) →
        tetAffineMap (domTet M idx₁.1 idx₁.2.1 idx₁.2.2)
          (prism12Tet (P_tgt (idx₁.1 % M)) (Pc_tgt (idx₁.1 % M))
            (P_tgt ((idx₁.1 + 1) % M)) (Pc_tgt ((idx₁.1 + 1) % M)) idx₁.2.1 idx₁.2.2) u =
        tetAffineMap (domTet M idx₂.1 idx₂.2.1 idx₂.2.2)
          (prism12Tet (P_tgt (idx₂.1 % M)) (Pc_tgt (idx₂.1 % M))
            (P_tgt ((idx₂.1 + 1) % M)) (Pc_tgt ((idx₂.1 + 1) % M)) idx₂.2.1 idx₂.2.2) u := by
    intro P_tgt Pc_tgt
    have hEvalRewrite : ∀ idx ∈ allPrismIndices M, ∀ u : R3,
        u ∈ polyCellSet (tetCell (domTet M idx.1 idx.2.1 idx.2.2)) →
        tetAffineMap (domTet M idx.1 idx.2.1 idx.2.2)
          (prism12Tet (P_tgt (idx.1 % M)) (Pc_tgt (idx.1 % M))
            (P_tgt ((idx.1 + 1) % M)) (Pc_tgt ((idx.1 + 1) % M)) idx.2.1 idx.2.2) u =
        dom12_evalPrismWeights
          (dom12_eastSliceWeight (domSliceParams M idx.1).2.1 (domSliceParams M idx.1).2.2
            (((dom12_rotZ90Inv)^[(domSliceParams M idx.1).1]) u))
          (P_tgt (idx.1 % M)) (Pc_tgt (idx.1 % M))
          (P_tgt ((idx.1 + 1) % M)) (Pc_tgt ((idx.1 + 1) % M)) := by
      intro idx hidx u hu
      have hk : idx.1 < M := (hMemIdx idx).mp hidx
      have hDet := hConj1 idx hidx
      rw [(hS3 _ hDet).2.2.2.2.2.2.2]
      have hw := (hLocalBridge idx.1 hk idx.2.1 idx.2.2 u).1 hu |>.2.2.2
      have hfun : dom12_baryPrismWeight idx.2.1 idx.2.2
          (tetBary0 (domTet M idx.1 idx.2.1 idx.2.2) u)
          (tetBary1 (domTet M idx.1 idx.2.1 idx.2.2) u)
          (tetBary2 (domTet M idx.1 idx.2.1 idx.2.2) u)
          (tetBary3 (domTet M idx.1 idx.2.1 idx.2.2) u) =
          dom12_eastSliceWeight (domSliceParams M idx.1).2.1 (domSliceParams M idx.1).2.2
            (((dom12_rotZ90Inv)^[(domSliceParams M idx.1).1]) u) :=
        funext fun v => (hw v).symm
      rw [hfun]
    have hOverlapLe : ∀ idx₁ ∈ allPrismIndices M, ∀ idx₂ ∈ allPrismIndices M,
        idx₁.1 ≤ idx₂.1 → ∀ u : R3,
        u ∈ polyCellSet (tetCell (domTet M idx₁.1 idx₁.2.1 idx₁.2.2)) →
        u ∈ polyCellSet (tetCell (domTet M idx₂.1 idx₂.2.1 idx₂.2.2)) →
        tetAffineMap (domTet M idx₁.1 idx₁.2.1 idx₁.2.2)
          (prism12Tet (P_tgt (idx₁.1 % M)) (Pc_tgt (idx₁.1 % M))
            (P_tgt ((idx₁.1 + 1) % M)) (Pc_tgt ((idx₁.1 + 1) % M)) idx₁.2.1 idx₁.2.2) u =
        tetAffineMap (domTet M idx₂.1 idx₂.2.1 idx₂.2.2)
          (prism12Tet (P_tgt (idx₂.1 % M)) (Pc_tgt (idx₂.1 % M))
            (P_tgt ((idx₂.1 + 1) % M)) (Pc_tgt ((idx₂.1 + 1) % M)) idx₂.2.1 idx₂.2.2) u := by
      intro idx₁ hidx₁ idx₂ hidx₂ hle u hu₁ hu₂
      rw [hEvalRewrite idx₁ hidx₁ u hu₁, hEvalRewrite idx₂ hidx₂ u hu₂]
      rcases eq_or_lt_of_le hle with hk_eq | hk_lt
      · rw [hk_eq]
      · have hk₁ : idx₁.1 < M := (hMemIdx idx₁).mp hidx₁
        have hk₂ : idx₂.1 < M := (hMemIdx idx₂).mp hidx₂
        have hf₁ := (hLocalBridge idx₁.1 hk₁ idx₁.2.1 idx₁.2.2 u).1 hu₁ |>.1
        have hf₂ := (hLocalBridge idx₂.1 hk₂ idx₂.2.1 idx₂.2.2 u).1 hu₂ |>.1
        obtain ⟨ha₁, hab₁, hb₁⟩ := hSliceBounds idx₁.1 hk₁
        obtain ⟨ha₂, hab₂, hb₂⟩ := hSliceBounds idx₂.1 hk₂
        have hCrossInv : ∀ k : ℕ,
            dom12_crossR (((dom12_rotZ90Inv)^[(domSliceParams M k).1]) u) = dom12_crossR u ∧
            ∀ r : Fin 4,
              dom12_crossMu (((dom12_rotZ90Inv)^[(domSliceParams M k).1]) u) r = dom12_crossMu u r := by
          intro k
          set n := (domSliceParams M k).1
          set q := ((dom12_rotZ90Inv)^[n]) u
          have hrot : ((rotZ90)^[n]) q = u := ((hS4 n).1 u).1
          have h := (hS4 n).2.2.1 q
          exact ⟨by rw [← hrot]; exact h.2.2.1.symm, fun r => by rw [← hrot]; exact (h.2.2.2 r).symm⟩
        obtain ⟨hR1, hMu1⟩ := hCrossInv idx₁.1
        obtain ⟨hR2, hMu2⟩ := hCrossInv idx₂.1
        rcases hClosedInter idx₁.1 hk₁ idx₂.1 hk₂ hk_lt u hf₁ hf₂ with
          ⟨hk2_eq, hq1_b, hq2_a⟩ | ⟨hk1_0, hk2_M1, hq1_a, hq2_b⟩
        · dsimp only at hq1_b hq2_a
          obtain ⟨hw1_tn, hw1_ts, hw1_fn, hw1_fs⟩ :=
            ((hS5 _ _ ha₁ hab₁ hb₁).2.2.2.1 _ hf₁).2 hq1_b
          obtain ⟨hw2_fn, hw2_fs, hw2_tn, hw2_ts⟩ :=
            ((hS5 _ _ ha₂ hab₂ hb₂).2.2.2.1 _ hf₂).1 hq2_a
          dsimp only [dom12_evalPrismWeights]
          rw [hw1_fn, hw1_fs, hw1_fs, hw1_fs, hw1_fs, hw1_tn, hw1_ts, hw1_ts, hw1_ts, hw1_ts,
              hw2_fn, hw2_fs, hw2_fs, hw2_fs, hw2_fs, hw2_tn, hw2_ts, hw2_ts, hw2_ts, hw2_ts,
              hR1, hR2, hMu1, hMu1, hMu1, hMu1, hMu2, hMu2, hMu2, hMu2, hk2_eq]
          simp only [zero_smul, zero_add, add_zero]
        · dsimp only at hq1_a hq2_b
          obtain ⟨hw1_fn, hw1_fs, hw1_tn, hw1_ts⟩ :=
            ((hS5 _ _ ha₁ hab₁ hb₁).2.2.2.1 _ hf₁).1 hq1_a
          obtain ⟨hw2_tn, hw2_ts, hw2_fn, hw2_fs⟩ :=
            ((hS5 _ _ ha₂ hab₂ hb₂).2.2.2.1 _ hf₂).2 hq2_b
          have hmod1 : idx₁.1 % M = 0 := by rw [hk1_0, Nat.zero_mod]
          have hmod2 : (idx₂.1 + 1) % M = 0 := by
            rw [hk2_M1, show M - 1 + 1 = M by omega, Nat.mod_self]
          dsimp only [dom12_evalPrismWeights]
          rw [hw1_fn, hw1_fs, hw1_fs, hw1_fs, hw1_fs, hw1_tn, hw1_ts, hw1_ts, hw1_ts, hw1_ts,
              hw2_fn, hw2_fs, hw2_fs, hw2_fs, hw2_fs, hw2_tn, hw2_ts, hw2_ts, hw2_ts, hw2_ts,
              hR1, hR2, hMu1, hMu1, hMu1, hMu1, hMu2, hMu2, hMu2, hMu2, hmod1, hmod2]
          simp only [zero_smul, zero_add, add_zero]
    intro idx₁ hidx₁ idx₂ hidx₂ u hu₁ hu₂
    rcases le_total idx₁.1 idx₂.1 with hle | hge
    · exact hOverlapLe idx₁ hidx₁ idx₂ hidx₂ hle u hu₁ hu₂
    · exact (hOverlapLe idx₂ hidx₂ idx₁ hidx₁ hge u hu₂ hu₁).symm
  exact ⟨hConj1, hConj2, hConj3, hConj4, hCoreIff, hConj6, hConj7⟩


theorem subdiv_edge0_polygon_clearance_and_miter_bounds : ∀ (P : PLKnot), P.IsSimple →
    ∀ (U : Set R3), IsOpen U → P.image ⊆ U →
    ∀ (R_box : ℝ), 0 < R_box → U ⊆ openCube3 R_box →
    let W := subdivEdge0Vertices P.vertices
    let M := W.length
    let P_pt : ℕ → R3 := fun k => W.getD (k % M) 0
    let L_len : ℕ → ℝ := fun k => ‖P_pt (k + 1) - P_pt k‖
    let u_tan : ℕ → R3 := fun k => (L_len k)⁻¹ • (P_pt (k + 1) - P_pt k)
    let b_mit : ℕ → R3 := fun k => u_tan ((k + M - 1) % M) + u_tan (k % M)
    10 ≤ M ∧
    (⋃ k : Fin M, segment ℝ (W[k.val]'k.isLt)
      (W[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) = P.image ∧
    ∃ (L_min β_min δ_sep δ_U : ℝ),
      0 < L_min ∧ 0 < β_min ∧ 0 < δ_sep ∧ 0 < δ_U ∧
      (∀ k < M, L_min ≤ L_len k ∧ ‖u_tan k‖ = 1 ∧ P_pt (k + 1) - P_pt k = (L_len k) • u_tan k) ∧
      (∀ k : ℕ, k ≤ 7 → L_len k = L_len 0 ∧ u_tan k = u_tan 0) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 7 → b_mit k = (2 : ℝ) • u_tan 0) ∧
      (∀ k < M,
        inner ℝ (u_tan k) (b_mit k) = inner ℝ (u_tan ((k + M - 1) % M)) (b_mit k) ∧
        inner ℝ (u_tan k) (b_mit k) = (1 / 2 : ℝ) * ‖b_mit k‖ ^ 2 ∧
        β_min ≤ inner ℝ (u_tan k) (b_mit k) ∧
        ‖b_mit k‖ ≤ 2) ∧
      (∀ i j : ℕ, i < M → j < M →
        i ≠ j → (i + 1) % M ≠ j → (j + 1) % M ≠ i →
        ∀ x ∈ segment ℝ (P_pt i) (P_pt (i + 1)),
        ∀ y ∈ segment ℝ (P_pt j) (P_pt (j + 1)),
          δ_sep ≤ ‖x - y‖) ∧
      (∀ k < M, ∀ x ∈ segment ℝ (P_pt k) (P_pt (k + 1)),
        ∀ y : R3, ‖y - x‖ < δ_U → y ∈ U) :=
by
  classical
  intro P hSimple U hOpenU hInU R_box _hR_box _hU_sub W M P_pt L_len u_tan b_mit
  have hGetEq : ∀ (L : List R3) {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a _ ha hb rfl
    rfl
  have hListGetEq : ∀ {L₁ L₂ : List R3} (hL : L₁ = L₂) {i : ℕ}
      (h₁ : i < L₁.length) (h₂ : i < L₂.length), L₁[i]'h₁ = L₂[i]'h₂ := by
    rintro L₁ _ rfl i h₁ h₂
    rfl
  
  let V : List R3 := P.vertices
  let n : ℕ := V.length
  have hn3 : 3 ≤ n := P.three_le
  have hn_pos : 0 < n := by omega
  have hn_ne : n ≠ 0 := by omega
  have hDecompV : ∃ v₀ v₁ : R3, ∃ rest : List R3, V = v₀ :: v₁ :: rest := by
    rcases hEq : V with _ | ⟨v₀, _ | ⟨v₁, rest⟩⟩
    · have : n = 0 := by simp [n, hEq]
      omega
    · have : n = 1 := by simp [n, hEq]
      omega
    · exact ⟨v₀, v₁, rest, rfl⟩
  obtain ⟨v₀, v₁, rest, hV⟩ := hDecompV
  let pre : List R3 := (List.range 8).map (fun j : ℕ => v₀ + ((j : ℝ) / 8) • (v₁ - v₀))
  have hpre_len : pre.length = 8 := by simp [pre]
  have hW_eq : W = pre ++ (v₁ :: rest) := by
    change subdivEdge0Vertices V = pre ++ (v₁ :: rest)
    rw [hV]
    rfl
  have hn_rest : n = rest.length + 2 := by
    change V.length = rest.length + 2
    rw [hV]
    simp
  have hM_eq : M = n + 7 := by
    change W.length = n + 7
    rw [hW_eq, List.length_append, hpre_len, List.length_cons, hn_rest]
    omega
  have hM10 : 10 ≤ M := by omega
  have hM3 : 3 ≤ M := by omega
  have hM_pos : 0 < M := by omega
  have hM_ne : M ≠ 0 := by omega
  have h1_lt_n : 1 < n := by omega
  have hV0 : V[0]'hn_pos = v₀ :=
    hListGetEq hV hn_pos (by simp)
  have hV1 : V[1]'h1_lt_n = v₁ :=
    hListGetEq hV h1_lt_n (by simp)
  have hW_le8 : ∀ (j : ℕ), j ≤ 8 → ∀ hjM : j < M,
      W[j]'hjM = v₀ + ((j : ℝ) / 8) • (v₁ - v₀) := by
    intro j hj8 hjM
    have hj_app : j < (pre ++ (v₁ :: rest)).length := by rw [← hW_eq]; exact hjM
    rw [hListGetEq hW_eq hjM hj_app]
    rcases lt_or_eq_of_le hj8 with hj_lt | rfl
    · have hj_pre : j < pre.length := by rw [hpre_len]; exact hj_lt
      rw [List.getElem_append_left hj_pre]
      dsimp only [pre]
      rw [List.getElem_map, List.getElem_range]
    · have hge : pre.length ≤ 8 := by rw [hpre_len]
      rw [List.getElem_append_right hge]
      have h0_bound : 8 - pre.length < (v₁ :: rest).length := by simp [hpre_len]
      have h0 : (v₁ :: rest)[8 - pre.length]'h0_bound = (v₁ :: rest)[0]'(by simp) :=
        hGetEq (v₁ :: rest) h0_bound (by simp) (by rw [hpre_len])
      rw [h0]
      change v₁ = v₀ + (((8 : ℕ) : ℝ) / 8) • (v₁ - v₀)
      have h8div : (((8 : ℕ) : ℝ) / 8) = 1 := by norm_num
      rw [h8div, one_smul]
      abel
  have hW_ge8 : ∀ (k : ℕ), 8 ≤ k → ∀ hkM : k < M, ∀ hkV : k - 7 < n,
      W[k]'hkM = V[k - 7]'hkV := by
    intro k hk8 hkM hkV
    have hk_app : k < (pre ++ (v₁ :: rest)).length := by rw [← hW_eq]; exact hkM
    have hk_cons : k - 7 < (v₀ :: v₁ :: rest).length := by rw [← hV]; exact hkV
    rw [hListGetEq hW_eq hkM hk_app, hListGetEq hV hkV hk_cons]
    have hge : pre.length ≤ k := by rw [hpre_len]; exact hk8
    rw [List.getElem_append_right hge]
    have hk_sub8 : k - 8 < (v₁ :: rest).length := by
      simp only [List.length_cons]
      omega
    have hge_sub : k - pre.length < (v₁ :: rest).length := by
      rw [hpre_len]
      exact hk_sub8
    have hL : (v₁ :: rest)[k - pre.length]'hge_sub = (v₁ :: rest)[k - 8]'hk_sub8 :=
      hGetEq (v₁ :: rest) hge_sub hk_sub8 (by rw [hpre_len])
    have hk_succ : (k - 8) + 1 < (v₀ :: v₁ :: rest).length := by
      simp only [List.length_cons] at hk_sub8 ⊢
      omega
    have hR : (v₀ :: v₁ :: rest)[k - 7]'hk_cons = (v₀ :: v₁ :: rest)[(k - 8) + 1]'hk_succ :=
      hGetEq (v₀ :: v₁ :: rest) hk_cons hk_succ (by omega)
    rw [hL, hR, List.getElem_cons_succ]
  have hP_pt_mod : ∀ r : ℕ, P_pt r = W[r % M]'(Nat.mod_lt r hM_pos) :=
    fun r => List.getD_eq_getElem W 0 (Nat.mod_lt r hM_pos)
  have hP_pt_lt : ∀ {k : ℕ} (hk : k < M), P_pt k = W[k]'hk := by
    intro k hk
    rw [hP_pt_mod k]
    exact hGetEq W _ hk (Nat.mod_eq_of_lt hk)
  
  have hPlCurveUnit : ∀ (L : List R3) (hL : L.length ≠ 0) (k : ℕ) (hk : k < L.length)
      (t : ℝ), (k : ℝ) ≤ t → t < (k : ℝ) + 1 →
      plCurve L t =
        (1 - (t - (k : ℝ))) • (L[k]'hk) +
        (t - (k : ℝ)) • (L[(k + 1) % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hL))) := by
    intro L hL k hk t hlo hhi
    have hL_pos : 0 < L.length := Nat.pos_of_ne_zero hL
    have hL_rpos : (0 : ℝ) < (L.length : ℝ) := Nat.cast_pos.mpr hL_pos
    have hk_succ_le : (k : ℝ) + 1 ≤ (L.length : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg k) hlo
    have htn : t < (L.length : ℝ) := lt_of_lt_of_le hhi hk_succ_le
    have hfloor_div : Int.floor (t / (L.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨div_nonneg ht0 (le_of_lt hL_rpos), (div_lt_one hL_rpos).mpr htn⟩
    have hs_eq : t - (L.length : ℝ) * (Int.floor (t / (L.length : ℝ)) : ℝ) = t := by
      rw [hfloor_div]
      ring
    have hfloor_t : Int.floor t = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨hlo, hhi⟩
    have htoNat_t : (Int.floor t).toNat = k := by
      rw [hfloor_t, Int.toNat_natCast]
    have hmod_k : k % L.length = k := Nat.mod_eq_of_lt hk
    simp only [plCurve, hL, ↓reduceDIte, hs_eq, htoNat_t, hmod_k]
  let I_M : Set ℝ := Set.Ico (0 : ℝ) (M : ℝ)
  let I_n : Set ℝ := Set.Ico (0 : ℝ) (n : ℝ)
  let φ : ℝ → ℝ := fun u => if u < 8 then u / 8 else u - 7
  let ψ : ℝ → ℝ := fun s => if s < 1 then 8 * s else s + 7
  have hM_cast : (M : ℝ) = (n : ℝ) + 7 := by exact_mod_cast hM_eq
  have hn3_cast : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hMaps_φ : Set.MapsTo φ I_M I_n := by
    rintro u ⟨hu0, huM⟩
    rw [hM_cast] at huM
    dsimp only [φ, I_n]
    split_ifs with hu8
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hMaps_ψ : Set.MapsTo ψ I_n I_M := by
    rintro s ⟨hs0, hsn⟩
    dsimp only [ψ, I_M]
    rw [hM_cast]
    split_ifs with hs1
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hLeftInv : ∀ u ∈ I_M, ψ (φ u) = u := by
    rintro u ⟨_, _⟩
    dsimp only [φ, ψ]
    by_cases hu8 : u < 8
    · have hdiv : u / 8 < 1 := by linarith
      simp only [hu8, hdiv, ↓reduceIte]
      ring
    · have hsub : ¬ (u - 7 < 1) := by linarith
      simp only [hu8, hsub, ↓reduceIte]
      ring
  have hRightInv : ∀ s ∈ I_n, φ (ψ s) = s := by
    rintro s ⟨_, _⟩
    dsimp only [φ, ψ]
    by_cases hs1 : s < 1
    · have hmul : 8 * s < 8 := by linarith
      simp only [hs1, hmul, ↓reduceIte]
      ring
    · have hadd : ¬ (s + 7 < 8) := by linarith
      simp only [hs1, hadd, ↓reduceIte]
      ring
  have hBij_φ : Set.BijOn φ I_M I_n := by
    refine Set.BijOn.mk hMaps_φ ?_ ?_
    · intro u₁ hu₁ u₂ hu₂ hEq
      calc u₁ = ψ (φ u₁) := (hLeftInv u₁ hu₁).symm
        _ = ψ (φ u₂) := by rw [hEq]
        _ = u₂ := hLeftInv u₂ hu₂
    · intro s hs
      exact ⟨ψ s, hMaps_ψ hs, hRightInv s hs⟩
  have hComm : ∀ u ∈ I_M, plCurve W u = plCurve V (φ u) := by
    rintro u ⟨hu0, huM⟩
    let k : ℕ := (Int.floor u).toNat
    have hfloor_nonneg : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu0
    have hk_int : (k : ℤ) = Int.floor u := Int.toNat_of_nonneg hfloor_nonneg
    have hk_real : (k : ℝ) = (Int.floor u : ℝ) := by exact_mod_cast hk_int
    have hfloor_lt_M : Int.floor u < (M : ℤ) := Int.floor_lt.mpr huM
    have hkM : k < M := by omega
    have hku_lo : (k : ℝ) ≤ u := by rw [hk_real]; exact Int.floor_le u
    have hku_hi : u < (k : ℝ) + 1 := by rw [hk_real]; exact Int.lt_floor_add_one u
    rw [hPlCurveUnit W hM_ne k hkM u hku_lo hku_hi]
    dsimp only [φ]
    split_ifs with hu8
    · have hfloor_lt8 : Int.floor u < (8 : ℤ) := by
        rw [Int.floor_lt]
        norm_num
        exact hu8
      have hk_lt8 : k < 8 := by omega
      have hk1_lt_M : k + 1 < M := by omega
      have hk1_mod : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt hk1_lt_M
      have hWk : W[k]'hkM = v₀ + ((k : ℝ) / 8) • (v₁ - v₀) := hW_le8 k (by omega) hkM
      have hWk1 : W[(k + 1) % M]'(Nat.mod_lt _ hM_pos) =
          v₀ + (((k + 1 : ℕ) : ℝ) / 8) • (v₁ - v₀) := by
        rw [hGetEq W _ hk1_lt_M hk1_mod]
        exact hW_le8 (k + 1) (by omega) hk1_lt_M
      rw [hPlCurveUnit V hn_ne 0 hn_pos (u / 8)
          (by norm_num; linarith) (by norm_num; linarith)]
      have h01_mod : (0 + 1) % n = 1 := Nat.mod_eq_of_lt h1_lt_n
      have hV01 : V[(0 + 1) % n]'(Nat.mod_lt _ hn_pos) = v₁ := by
        rw [hGetEq V _ h1_lt_n h01_mod, hV1]
      rw [hWk, hWk1, hV0, hV01]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        Nat.cast_zero, Nat.cast_add, Nat.cast_one, smul_eq_mul]
      ring
    · have hu_ge8 : 8 ≤ u := le_of_not_gt hu8
      have h8_le_floor : (8 : ℤ) ≤ Int.floor u := by
        rw [Int.le_floor]
        norm_num
        exact hu_ge8
      have hk_ge8 : 8 ≤ k := by omega
      let kv : ℕ := k - 7
      have hkv_lt_n : kv < n := by omega
      have hkv_real : (kv : ℝ) = (k : ℝ) - 7 := by
        dsimp only [kv]
        rw [Nat.cast_sub (by omega : 7 ≤ k)]
        norm_num
      have hkv_lo : (kv : ℝ) ≤ u - 7 := by linarith
      have hkv_hi : u - 7 < (kv : ℝ) + 1 := by linarith
      rw [hPlCurveUnit V hn_ne kv hkv_lt_n (u - 7) hkv_lo hkv_hi]
      have hα_eq : u - 7 - (kv : ℝ) = u - (k : ℝ) := by linarith
      have hEnd1 : W[k]'hkM = V[kv]'hkv_lt_n := hW_ge8 k hk_ge8 hkM hkv_lt_n
      have hEnd2 : W[(k + 1) % M]'(Nat.mod_lt _ hM_pos) =
          V[(kv + 1) % n]'(Nat.mod_lt _ hn_pos) := by
        by_cases hk1 : k + 1 < M
        · have hk1_mod : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt hk1
          have hkv1_lt : kv + 1 < n := by omega
          have hkv1_mod : (kv + 1) % n = (k + 1) - 7 := by
            rw [Nat.mod_eq_of_lt hkv1_lt]
            omega
          have hk1_sub7_lt : (k + 1) - 7 < n := by omega
          rw [hGetEq W _ hk1 hk1_mod, hGetEq V _ hk1_sub7_lt hkv1_mod]
          exact hW_ge8 (k + 1) (by omega) hk1 hk1_sub7_lt
        · have hk1_eq : k + 1 = M := by omega
          have hkv1_eq : kv + 1 = n := by omega
          have hk1_mod : (k + 1) % M = 0 := by rw [hk1_eq, Nat.mod_self]
          have hkv1_mod : (kv + 1) % n = 0 := by rw [hkv1_eq, Nat.mod_self]
          rw [hGetEq W _ hM_pos hk1_mod, hGetEq V _ hn_pos hkv1_mod,
              hW_le8 0 (by omega) hM_pos, hV0]
          simp
      rw [hα_eq, hEnd1, hEnd2]
  have hImgW : plPolyImage W = P.image := by
    change plCurve W '' I_M = plCurve V '' I_n
    calc plCurve W '' I_M
        = (plCurve V ∘ φ) '' I_M := Set.image_congr hComm
      _ = plCurve V '' (φ '' I_M) := Set.image_comp (plCurve V) φ I_M
      _ = plCurve V '' I_n := by rw [hBij_φ.image_eq]
  have hSimpleW : IsSimplePoly W := by
    refine ⟨hM3, ?_⟩
    intro u₁ hu₁ u₂ hu₂ hEq
    rw [hComm u₁ hu₁, hComm u₂ hu₂] at hEq
    exact hBij_φ.injOn hu₁ hu₂
      (hSimple (φ u₁) (φ u₂) (hBij_φ.mapsTo hu₁) (hBij_φ.mapsTo hu₂) hEq)
  
  let paramOf : ℕ → ℝ → ℝ := fun k α =>
    if α < 1 then (k : ℝ) + α else (((k + 1) % M : ℕ) : ℝ)
  have hParamOf : ∀ (k : ℕ) (hk : k < M) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      paramOf k α ∈ I_M ∧
      plCurve W (paramOf k α) =
        (1 - α) • (W[k]'hk) + α • (W[(k + 1) % M]'(Nat.mod_lt _ hM_pos)) ∧
      (Int.floor (paramOf k α)).toNat = (if α < 1 then k else (k + 1) % M) := by
    intro k hk α ⟨hα0, hα1⟩
    dsimp only [paramOf]
    split_ifs with hlt
    · have hk_succ : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hlo : (k : ℝ) ≤ (k : ℝ) + α := by linarith
      have hhi : (k : ℝ) + α < (k : ℝ) + 1 := by linarith
      have hfl : Int.floor ((k : ℝ) + α) = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨hlo, hhi⟩
      refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [hPlCurveUnit W hM_ne k hk ((k : ℝ) + α) hlo hhi, add_sub_cancel_left]
      · rw [hfl, Int.toNat_natCast]
    · have hα_eq : α = 1 := by linarith
      let kn : ℕ := (k + 1) % M
      have hkn : kn < M := Nat.mod_lt _ hM_pos
      have hkn0 : (0 : ℝ) ≤ (kn : ℝ) := Nat.cast_nonneg kn
      have hknM : (kn : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hkn
      have hfl : Int.floor (kn : ℝ) = (kn : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨le_refl _, by linarith⟩
      refine ⟨⟨hkn0, hknM⟩, ?_, ?_⟩
      · rw [hPlCurveUnit W hM_ne kn hkn (kn : ℝ) (le_refl _) (by linarith), hα_eq]
        simp [kn]
      · rw [hfl, Int.toNat_natCast]
  have hEdgeUnionW : (⋃ k : Fin M, segment ℝ (W[k.val]'k.isLt)
      (W[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) = plPolyImage W := by
    ext x
    simp only [Set.mem_iUnion, plPolyImage, Set.mem_image]
    constructor
    · rintro ⟨k, hx_seg⟩
      rw [segment_eq_image ℝ] at hx_seg
      rcases hx_seg with ⟨α, hα, rfl⟩
      obtain ⟨hu_mem, hu_eq, _⟩ := hParamOf k.val k.isLt α hα
      exact ⟨paramOf k.val α, hu_mem, hu_eq⟩
    · rintro ⟨u, ⟨hu0, huM⟩, rfl⟩
      let k : ℕ := (Int.floor u).toNat
      have hfl0 : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu0
      have hk_int : (k : ℤ) = Int.floor u := Int.toNat_of_nonneg hfl0
      have hk_real : (k : ℝ) = (Int.floor u : ℝ) := by exact_mod_cast hk_int
      have hflM : Int.floor u < (M : ℤ) := Int.floor_lt.mpr huM
      have hkM : k < M := by omega
      have hlo : (k : ℝ) ≤ u := by rw [hk_real]; exact Int.floor_le u
      have hhi : u < (k : ℝ) + 1 := by rw [hk_real]; exact Int.lt_floor_add_one u
      refine ⟨⟨k, hkM⟩, ?_⟩
      rw [hPlCurveUnit W hM_ne k hkM u hlo hhi, segment_eq_image ℝ]
      exact ⟨u - (k : ℝ), ⟨by linarith, by linarith⟩, rfl⟩
  have hEdgeImg : (⋃ k : Fin M, segment ℝ (W[k.val]'k.isLt)
      (W[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) = P.image :=
    hEdgeUnionW.trans hImgW
  
  have hEdgeBasic : ∀ k < M,
      0 < L_len k ∧ ‖u_tan k‖ = 1 ∧ P_pt (k + 1) - P_pt k = (L_len k) • u_tan k := by
    intro k hk
    have hNeVert : W[k]'hk ≠ W[(k + 1) % M]'(Nat.mod_lt _ hM_pos) := by
      intro hEq
      obtain ⟨hm0, hc0, _⟩ := hParamOf k hk 0 ⟨by norm_num, by norm_num⟩
      obtain ⟨hmh, hch, _⟩ := hParamOf k hk (1 / 2) ⟨by norm_num, by norm_num⟩
      have hc0' : plCurve W (paramOf k 0) = W[k]'hk := by
        rw [hc0]; simp
      have hch' : plCurve W (paramOf k (1 / 2)) = W[k]'hk := by
        rw [hch, ← hEq]
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hEqParam : paramOf k 0 = paramOf k (1 / 2) :=
        hSimpleW.2 _ hm0 _ hmh (hc0'.trans hch'.symm)
      have h0_lt1 : (0 : ℝ) < 1 := by norm_num
      have hh_lt1 : (1 / 2 : ℝ) < 1 := by norm_num
      simp only [paramOf, h0_lt1, hh_lt1, ↓reduceIte] at hEqParam
      linarith
    have hDiffNe : P_pt (k + 1) - P_pt k ≠ 0 := by
      rw [hP_pt_mod (k + 1), hP_pt_lt hk]
      exact sub_ne_zero.mpr hNeVert.symm
    have hLk_pos : 0 < L_len k := norm_pos_iff.mpr hDiffNe
    have hLk_ne : L_len k ≠ 0 := ne_of_gt hLk_pos
    refine ⟨hLk_pos, ?_, ?_⟩
    · dsimp only [u_tan]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hLk_pos))]
      exact inv_mul_cancel₀ hLk_ne
    · dsimp only [u_tan]
      rw [smul_smul, mul_inv_cancel₀ hLk_ne, one_smul]
  have hFinM_ne : (Finset.univ : Finset (Fin M)).Nonempty :=
    ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
  obtain ⟨r_L, _, hr_L_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin M)) (fun r : Fin M => L_len r.val) hFinM_ne
  let L_min : ℝ := L_len r_L.val
  have hL_min_pos : 0 < L_min := (hEdgeBasic r_L.val r_L.isLt).1
  have hEdge_k : ∀ k < M,
      L_min ≤ L_len k ∧ ‖u_tan k‖ = 1 ∧ P_pt (k + 1) - P_pt k = (L_len k) • u_tan k := by
    intro k hk
    exact ⟨hr_L_min ⟨k, hk⟩ (Finset.mem_univ _), (hEdgeBasic k hk).2.1, (hEdgeBasic k hk).2.2⟩
  have hDiff_le7 : ∀ k : ℕ, k ≤ 7 → P_pt (k + 1) - P_pt k = (1 / 8 : ℝ) • (v₁ - v₀) := by
    intro k hk7
    have hkM : k < M := by omega
    have hk1M : k + 1 < M := by omega
    rw [hP_pt_lt hk1M, hP_pt_lt hkM, hW_le8 (k + 1) (by omega) hk1M, hW_le8 k (by omega) hkM]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      Nat.cast_add, Nat.cast_one, smul_eq_mul]
    ring
  have hEdge0 : ∀ k : ℕ, k ≤ 7 → L_len k = L_len 0 ∧ u_tan k = u_tan 0 := by
    intro k hk7
    have hEqDiff : P_pt (k + 1) - P_pt k = P_pt 1 - P_pt 0 :=
      (hDiff_le7 k hk7).trans (hDiff_le7 0 (by omega)).symm
    have hL : L_len k = L_len 0 := by dsimp only [L_len]; rw [hEqDiff]
    refine ⟨hL, ?_⟩
    dsimp only [u_tan]
    rw [hL, hEqDiff]
  have hMit0 : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → b_mit k = (2 : ℝ) • u_tan 0 := by
    intro k hk1 hk7
    have hkM : k < M := by omega
    have hk_mod : k % M = k := Nat.mod_eq_of_lt hkM
    have hkp_mod : (k + M - 1) % M = k - 1 := by
      rw [show k + M - 1 = (k - 1) + M by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    dsimp only [b_mit]
    rw [hkp_mod, hk_mod, (hEdge0 (k - 1) (by omega)).2, (hEdge0 k hk7).2, two_smul]
  
  have hMitRaw : ∀ k < M,
      inner ℝ (u_tan k) (b_mit k) = inner ℝ (u_tan ((k + M - 1) % M)) (b_mit k) ∧
      inner ℝ (u_tan k) (b_mit k) = (1 / 2 : ℝ) * ‖b_mit k‖ ^ 2 ∧
      0 < inner ℝ (u_tan k) (b_mit k) ∧
      ‖b_mit k‖ ≤ 2 := by
    intro k hk
    let kp : ℕ := (k + M - 1) % M
    let kn : ℕ := (k + 1) % M
    have hkp : kp < M := Nat.mod_lt _ hM_pos
    have hkn : kn < M := Nat.mod_lt _ hM_pos
    have hk_mod : k % M = k := Nat.mod_eq_of_lt hk
    have hb_eq : b_mit k = u_tan kp + u_tan k := by
      dsimp only [b_mit, kp]
      rw [hk_mod]
    have hu_c_norm : ‖u_tan k‖ = 1 := (hEdgeBasic k hk).2.1
    have hu_p_norm : ‖u_tan kp‖ = 1 := (hEdgeBasic kp hkp).2.1
    have hu_c_self : inner ℝ (u_tan k) (u_tan k) = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_c_norm]; norm_num
    have hu_p_self : inner ℝ (u_tan kp) (u_tan kp) = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_p_norm]; norm_num
    have hInEq : inner ℝ (u_tan k) (b_mit k) = inner ℝ (u_tan kp) (b_mit k) := by
      rw [hb_eq, inner_add_right, inner_add_right, hu_c_self, hu_p_self,
          real_inner_comm (u_tan k) (u_tan kp)]
      ring
    have hInHalf : inner ℝ (u_tan k) (b_mit k) = (1 / 2 : ℝ) * ‖b_mit k‖ ^ 2 := by
      have hnsq := norm_add_sq_real (u_tan kp) (u_tan k)
      rw [hu_p_norm, hu_c_norm, real_inner_comm (u_tan k) (u_tan kp)] at hnsq
      rw [hb_eq, inner_add_right, hu_c_self]
      linarith
    have hNormLe : ‖b_mit k‖ ≤ 2 := by
      rw [hb_eq]
      calc ‖u_tan kp + u_tan k‖
          ≤ ‖u_tan kp‖ + ‖u_tan k‖ := norm_add_le _ _
        _ = 2 := by rw [hu_p_norm, hu_c_norm]; norm_num
    have hb_ne : b_mit k ≠ 0 := by
      intro hb0
      rw [hb_eq] at hb0
      have hup_neg : u_tan kp = -u_tan k := eq_neg_of_add_eq_zero_left hb0
      have hkp1_mod : (kp + 1) % M = k := by
        dsimp only [kp]
        rw [show k + M - 1 = k + (M - 1) by omega, Nat.mod_add_mod,
            show k + (M - 1) + 1 = k + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      have hVec_kp : W[kp]'hkp - W[k]'hk = (L_len kp) • u_tan k := by
        have h1 : P_pt (kp + 1) - P_pt kp = (L_len kp) • u_tan kp := (hEdgeBasic kp hkp).2.2
        have hPkp1 : P_pt (kp + 1) = W[k]'hk := by
          rw [hP_pt_mod (kp + 1)]
          exact hGetEq W _ hk hkp1_mod
        rw [hPkp1, hP_pt_lt hkp, hup_neg, smul_neg] at h1
        calc W[kp]'hkp - W[k]'hk = -(W[k]'hk - W[kp]'hkp) := by abel
          _ = -(-((L_len kp) • u_tan k)) := by rw [h1]
          _ = (L_len kp) • u_tan k := neg_neg _
      have hVec_k : W[kn]'hkn - W[k]'hk = (L_len k) • u_tan k := by
        have h1 : P_pt (k + 1) - P_pt k = (L_len k) • u_tan k := (hEdgeBasic k hk).2.2
        rwa [hP_pt_mod (k + 1), hP_pt_lt hk] at h1
      let τ : ℝ := (1 / 2 : ℝ) * min (L_len kp) (L_len k)
      have hLkp_pos : 0 < L_len kp := (hEdgeBasic kp hkp).1
      have hLk_pos : 0 < L_len k := (hEdgeBasic k hk).1
      have hmin_pos : 0 < min (L_len kp) (L_len k) := lt_min hLkp_pos hLk_pos
      have hτ_pos : 0 < τ := mul_pos (by norm_num) hmin_pos
      have hτ_le_kp : τ ≤ (1 / 2 : ℝ) * L_len kp :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      have hτ_le_k : τ ≤ (1 / 2 : ℝ) * L_len k :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      let θ₁ : ℝ := τ / L_len kp
      let θ₂ : ℝ := τ / L_len k
      have hθ₁_pos : 0 < θ₁ := div_pos hτ_pos hLkp_pos
      have hθ₂_pos : 0 < θ₂ := div_pos hτ_pos hLk_pos
      have hθ₁_le : θ₁ ≤ 1 / 2 := (div_le_iff₀ hLkp_pos).mpr (by linarith)
      have hθ₂_le : θ₂ ≤ 1 / 2 := (div_le_iff₀ hLk_pos).mpr (by linarith)
      let α₁ : ℝ := 1 - θ₁
      let α₂ : ℝ := θ₂
      have hα₁_Icc : α₁ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by dsimp only [α₁]; linarith, by dsimp only [α₁]; linarith⟩
      have hα₂_Icc : α₂ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by dsimp only [α₂]; linarith, by dsimp only [α₂]; linarith⟩
      have hα₁_lt1 : α₁ < 1 := by dsimp only [α₁]; linarith
      have hα₂_lt1 : α₂ < 1 := by dsimp only [α₂]; linarith
      obtain ⟨hm₁, hc₁, hfl₁⟩ := hParamOf kp hkp α₁ hα₁_Icc
      obtain ⟨hm₂, hc₂, hfl₂⟩ := hParamOf k hk α₂ hα₂_Icc
      have hc₁_eq : plCurve W (paramOf kp α₁) = W[k]'hk + τ • u_tan k := by
        rw [hc₁, hGetEq W _ hk hkp1_mod]
        have h1α₁ : 1 - α₁ = θ₁ := by dsimp only [α₁]; ring
        rw [h1α₁]
        calc θ₁ • (W[kp]'hkp) + (1 - θ₁) • (W[k]'hk)
            = W[k]'hk + θ₁ • (W[kp]'hkp - W[k]'hk) := by
                rw [sub_smul, one_smul, smul_sub]; abel
          _ = W[k]'hk + (θ₁ * L_len kp) • u_tan k := by rw [hVec_kp, smul_smul]
          _ = W[k]'hk + τ • u_tan k := by
                dsimp only [θ₁]
                rw [div_mul_cancel₀ _ (ne_of_gt hLkp_pos)]
      have hc₂_eq : plCurve W (paramOf k α₂) = W[k]'hk + τ • u_tan k := by
        rw [hc₂]
        dsimp only [α₂]
        calc (1 - θ₂) • (W[k]'hk) + θ₂ • (W[kn]'hkn)
            = W[k]'hk + θ₂ • (W[kn]'hkn - W[k]'hk) := by
                rw [sub_smul, one_smul, smul_sub]; abel
          _ = W[k]'hk + (θ₂ * L_len k) • u_tan k := by rw [hVec_k, smul_smul]
          _ = W[k]'hk + τ • u_tan k := by
                dsimp only [θ₂]
                rw [div_mul_cancel₀ _ (ne_of_gt hLk_pos)]
      have hEqP : paramOf kp α₁ = paramOf k α₂ :=
        hSimpleW.2 _ hm₁ _ hm₂ (hc₁_eq.trans hc₂_eq.symm)
      have hIdxEq : kp = k := by
        have h := congrArg (fun t : ℝ => (Int.floor t).toNat) hEqP
        rw [hfl₁, hfl₂] at h
        simp only [hα₁_lt1, hα₂_lt1, ↓reduceIte] at h
        exact h
      rw [hIdxEq] at hkp1_mod
      by_cases hk1 : k + 1 < M
      · rw [Nat.mod_eq_of_lt hk1] at hkp1_mod
        omega
      · have hk1_eq : k + 1 = M := by omega
        rw [hk1_eq, Nat.mod_self] at hkp1_mod
        omega
    have hb_norm_pos : 0 < ‖b_mit k‖ := norm_pos_iff.mpr hb_ne
    have hInPos : 0 < inner ℝ (u_tan k) (b_mit k) := by
      rw [hInHalf]
      positivity
    exact ⟨hInEq, hInHalf, hInPos, hNormLe⟩
  obtain ⟨r_β, _, hr_β_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin M))
      (fun r : Fin M => inner ℝ (u_tan r.val) (b_mit r.val)) hFinM_ne
  let β_min : ℝ := inner ℝ (u_tan r_β.val) (b_mit r_β.val)
  have hβ_min_pos : 0 < β_min := (hMitRaw r_β.val r_β.isLt).2.2.1
  have hMit_k : ∀ k < M,
      inner ℝ (u_tan k) (b_mit k) = inner ℝ (u_tan ((k + M - 1) % M)) (b_mit k) ∧
      inner ℝ (u_tan k) (b_mit k) = (1 / 2 : ℝ) * ‖b_mit k‖ ^ 2 ∧
      β_min ≤ inner ℝ (u_tan k) (b_mit k) ∧
      ‖b_mit k‖ ≤ 2 := by
    intro k hk
    exact ⟨(hMitRaw k hk).1, (hMitRaw k hk).2.1,
      hr_β_min ⟨k, hk⟩ (Finset.mem_univ _), (hMitRaw k hk).2.2.2⟩
  
  have hCompactSeg : ∀ a b : R3, IsCompact (segment ℝ a b) := by
    intro a b
    rw [segment_eq_image ℝ a b]
    exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  have hModSuccInj : ∀ {a b : ℕ}, a < M → b < M → (a + 1) % M = (b + 1) % M → a = b := by
    intro a b ha hb hEq
    have hInv : ∀ {r : ℕ}, r < M → ((r + 1) % M + (M - 1)) % M = r := by
      intro r hr
      rw [Nat.mod_add_mod, show r + 1 + (M - 1) = r + M by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    calc a = ((a + 1) % M + (M - 1)) % M := (hInv ha).symm
      _ = ((b + 1) % M + (M - 1)) % M := by rw [hEq]
      _ = b := hInv hb
  have hNonAdjNe : ∀ {i j : ℕ} (hi : i < M) (hj : j < M),
      i ≠ j → (i + 1) % M ≠ j → (j + 1) % M ≠ i →
      ∀ x ∈ segment ℝ (W[i]'hi) (W[(i + 1) % M]'(Nat.mod_lt _ hM_pos)),
      ∀ y ∈ segment ℝ (W[j]'hj) (W[(j + 1) % M]'(Nat.mod_lt _ hM_pos)),
        x ≠ y := by
    intro i j hi hj hij hi1j hj1i x hx y hy hxy
    rw [segment_eq_image ℝ] at hx hy
    rcases hx with ⟨α, hα, rfl⟩
    rcases hy with ⟨β, hβ, hy_eq⟩
    obtain ⟨hm₁, hc₁, hfl₁⟩ := hParamOf i hi α hα
    obtain ⟨hm₂, hc₂, hfl₂⟩ := hParamOf j hj β hβ
    have hEqP : paramOf i α = paramOf j β :=
      hSimpleW.2 _ hm₁ _ hm₂ (hc₁.trans (hxy.trans (hy_eq.symm.trans hc₂.symm)))
    have hIdxEq : (if α < 1 then i else (i + 1) % M) = (if β < 1 then j else (j + 1) % M) := by
      have h := congrArg (fun t : ℝ => (Int.floor t).toNat) hEqP
      rwa [hfl₁, hfl₂] at h
    split_ifs at hIdxEq
    · exact hij hIdxEq
    · exact hj1i hIdxEq.symm
    · exact hi1j hIdxEq
    · exact hij (hModSuccInj hi hj hIdxEq)
  have hPairClear : ∀ (p : Fin M × Fin M),
      ∃ δ : ℝ, 0 < δ ∧
        (p.1.val ≠ p.2.val → (p.1.val + 1) % M ≠ p.2.val → (p.2.val + 1) % M ≠ p.1.val →
          ∀ x ∈ segment ℝ (W[p.1.val]'p.1.isLt) (W[(p.1.val + 1) % M]'(Nat.mod_lt _ hM_pos)),
          ∀ y ∈ segment ℝ (W[p.2.val]'p.2.isLt) (W[(p.2.val + 1) % M]'(Nat.mod_lt _ hM_pos)),
            δ ≤ ‖x - y‖) := by
    intro p
    by_cases hCond : p.1.val ≠ p.2.val ∧ (p.1.val + 1) % M ≠ p.2.val ∧ (p.2.val + 1) % M ≠ p.1.val
    · rcases hCond with ⟨hij, hi1j, hj1i⟩
      let S₁ : Set R3 := segment ℝ (W[p.1.val]'p.1.isLt) (W[(p.1.val + 1) % M]'(Nat.mod_lt _ hM_pos))
      let S₂ : Set R3 := segment ℝ (W[p.2.val]'p.2.isLt) (W[(p.2.val + 1) % M]'(Nat.mod_lt _ hM_pos))
      have hK₁ : IsCompact S₁ := hCompactSeg _ _
      have hK₂ : IsCompact S₂ := hCompactSeg _ _
      have hNe₁ : S₁.Nonempty := ⟨_, left_mem_segment ℝ _ _⟩
      have hNe₂ : S₂.Nonempty := ⟨_, left_mem_segment ℝ _ _⟩
      obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hMin⟩ :=
        (hK₁.prod hK₂).exists_isMinOn (hNe₁.prod hNe₂) continuous_dist.continuousOn
      have hMin' : ∀ q ∈ S₁ ×ˢ S₂, dist x₀ y₀ ≤ dist q.1 q.2 := isMinOn_iff.mp hMin
      have hxy_ne : x₀ ≠ y₀ := hNonAdjNe p.1.isLt p.2.isLt hij hi1j hj1i x₀ hx₀ y₀ hy₀
      refine ⟨dist x₀ y₀, dist_pos.mpr hxy_ne, ?_⟩
      intro _ _ _ x hx y hy
      rw [← dist_eq_norm]
      exact hMin' (x, y) ⟨hx, hy⟩
    · refine ⟨1, one_pos, ?_⟩
      intro h1 h2 h3
      exact False.elim (hCond ⟨h1, h2, h3⟩)
  choose δOf hδOf using hPairClear
  have hFinPair_ne : (Finset.univ : Finset (Fin M × Fin M)).Nonempty :=
    ⟨(⟨0, hM_pos⟩, ⟨0, hM_pos⟩), Finset.mem_univ _⟩
  obtain ⟨p_sep, _, hp_sep_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin M × Fin M)) δOf hFinPair_ne
  let δ_sep : ℝ := δOf p_sep
  have hδ_sep_pos : 0 < δ_sep := (hδOf p_sep).1
  have hSep : ∀ i j : ℕ, i < M → j < M →
      i ≠ j → (i + 1) % M ≠ j → (j + 1) % M ≠ i →
      ∀ x ∈ segment ℝ (P_pt i) (P_pt (i + 1)),
      ∀ y ∈ segment ℝ (P_pt j) (P_pt (j + 1)),
        δ_sep ≤ ‖x - y‖ := by
    intro i j hi hj hij hi1j hj1i x hx y hy
    let p : Fin M × Fin M := (⟨i, hi⟩, ⟨j, hj⟩)
    rw [hP_pt_lt hi, hP_pt_mod (i + 1)] at hx
    rw [hP_pt_lt hj, hP_pt_mod (j + 1)] at hy
    exact le_trans (hp_sep_min p (Finset.mem_univ _))
      ((hδOf p).2 hij hi1j hj1i x hx y hy)
  have hCompactP : IsCompact P.image := by
    rw [← hEdgeImg]
    exact isCompact_iUnion (fun k : Fin M => hCompactSeg _ _)
  obtain ⟨δ_U, hδ_U_pos, hThick⟩ :=
    hCompactP.exists_thickening_subset_open hOpenU hInU
  have hTubU : ∀ k < M, ∀ x ∈ segment ℝ (P_pt k) (P_pt (k + 1)),
      ∀ y : R3, ‖y - x‖ < δ_U → y ∈ U := by
    intro k hk x hx y hyx
    have hx_edge : x ∈ ⋃ r : Fin M, segment ℝ (W[r.val]'r.isLt)
        (W[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) := by
      rw [Set.mem_iUnion]
      refine ⟨⟨k, hk⟩, ?_⟩
      rwa [← hP_pt_lt hk, ← hP_pt_mod (k + 1)]
    have hxP : x ∈ P.image := hEdgeImg ▸ hx_edge
    apply hThick
    rw [Metric.mem_thickening_iff]
    exact ⟨x, hxP, by rwa [dist_eq_norm]⟩
  exact ⟨hM10, hEdgeImg, L_min, β_min, δ_sep, δ_U,
    hL_min_pos, hβ_min_pos, hδ_sep_pos, hδ_U_pos,
    hEdge_k, hEdge0, hMit0, hMit_k, hSep, hTubU⟩


theorem polygon_so3_frames_and_rational_holonomy : ∀ (M : ℕ), 10 ≤ M →
    ∀ (u_tan : ℕ → R3),
    (∀ k : ℕ, u_tan (k % M) = u_tan k) →
    (∀ k < M, ‖u_tan k‖ = 1) →
    (∀ k : ℕ, k ≤ 7 → u_tan k = u_tan 0) →
    (∀ k < M, 0 < inner ℝ (u_tan k) (u_tan ((k + M - 1) % M) + u_tan k)) →
    let b_mit : ℕ → R3 := fun k => u_tan ((k + M - 1) % M) + u_tan (k % M)
    ∃ (F₁ F₂ : ℕ → R3) (cd sd : ℕ → ℝ),
      (∀ k : ℕ, F₁ (k % M) = F₁ k ∧ F₂ (k % M) = F₂ k) ∧
      (∀ k < M, IsRightHandedONFrame (u_tan k) (F₁ k) (F₂ k)) ∧
      (∀ k < M, (k = 0 ∨ 7 ≤ k) →
        ∀ (P_next : R3) (scale w₁ w₂ : ℝ),
          miterPoint P_next (u_tan k) (b_mit ((k + 1) % M)) (F₁ k) (F₂ k) scale w₁ w₂ =
          miterPoint P_next (u_tan ((k + 1) % M)) (b_mit ((k + 1) % M))
            (F₁ ((k + 1) % M)) (F₂ ((k + 1) % M)) scale w₁ w₂) ∧
      F₁ 1 = F₁ 0 ∧ F₂ 1 = F₂ 0 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 6 →
        (cd k) ^ 2 + (sd k) ^ 2 = 1 ∧
        (4 / 5 : ℝ) ≤ cd k ∧
        |sd k| ≤ 3 / 5 ∧
        F₁ (k + 1) = (cd k) • F₁ k + (sd k) • F₂ k ∧
        F₂ (k + 1) = (-sd k) • F₁ k + (cd k) • F₂ k) :=
by
  
  have hInnerEq : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    change y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = x 0 * y 0 + x 1 * y 1 + x 2 * y 2
    ring
  have hNormSqEq : ∀ x : R3, ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    intro x
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hNormEqOneIff : ∀ x : R3, ‖x‖ = 1 ↔ ‖x‖ ^ 2 = 1 := by
    intro x
    constructor
    · intro hx; rw [hx]; norm_num
    · intro hx
      have h0 : 0 ≤ ‖x‖ := norm_nonneg x
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ ‖x‖ + 1 by linarith) with hsum0 | hsum_pos
      · linarith
      · have hprod : (‖x‖ - 1) * (‖x‖ + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hprod with h1 | h2 <;> linarith
  have hR3Ext : ∀ x y : R3, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hAddApp : ∀ (a b : R3) (i : Fin 3), (a + b) i = a i + b i := fun _ _ _ => rfl
  have hSubApp : ∀ (a b : R3) (i : Fin 3), (a - b) i = a i - b i := fun _ _ _ => rfl
  have hSmulApp : ∀ (c : ℝ) (a : R3) (i : Fin 3), (c • a) i = c * a i := fun _ _ _ => rfl
  have hNegApp : ∀ (a : R3) (i : Fin 3), (-a) i = -a i := fun _ _ => rfl
  have hInnerCross : ∀ a b w : R3, inner ℝ (crossR3 a b) w = det3Vec a b w := by
    intro a b w
    simp only [hInnerEq, crossR3, det3Vec, hMk0, hMk1, hMk2]
    ring
  have hCrossNormSq : ∀ a b : R3,
      ‖crossR3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 := by
    intro a b
    simp only [hNormSqEq, hInnerEq, crossR3, hMk0, hMk1, hMk2]
    ring
  have hDetCyc : ∀ a b w : R3, det3Vec b w a = det3Vec a b w := by
    intro a b w
    simp only [det3Vec]
    ring
  have hCramer3D : ∀ u v w x : R3,
      (det3Vec u v w) • x =
        (inner ℝ (crossR3 v w) x) • u +
        (inner ℝ (crossR3 w u) x) • v +
        (inner ℝ (crossR3 u v) x) • w := by
    intro u v w x
    refine hR3Ext _ _ ?_ ?_ ?_ <;> {
      simp only [hInnerEq, crossR3, det3Vec, hMk0, hMk1, hMk2, hAddApp, hSmulApp]
      ring
    }

  
  have hUnitFrameSO2 : ∀ (u₀ : R3), ‖u₀‖ = 1 →
      ∃ (e₁ e₂ : R3),
        IsRightHandedONFrame u₀ e₁ e₂ ∧
        (∀ (c s : ℝ), c ^ 2 + s ^ 2 = 1 →
          IsRightHandedONFrame u₀ (c • e₁ + s • e₂) ((-s) • e₁ + c • e₂)) ∧
        (∀ (c s c' s' : ℝ), c ^ 2 + s ^ 2 = 1 →
          let f₁ := c • e₁ + s • e₂
          let f₂ := (-s) • e₁ + c • e₂
          let cd := c * c' + s * s'
          let sd := c * s' - s * c'
          c' • e₁ + s' • e₂ = cd • f₁ + sd • f₂ ∧
          (-s') • e₁ + c' • e₂ = (-sd) • f₁ + cd • f₂) ∧
        (∀ (f₁ f₂ : R3), IsRightHandedONFrame u₀ f₁ f₂ →
          let c₀ := inner ℝ f₁ e₁
          let s₀ := inner ℝ f₁ e₂
          c₀ ^ 2 + s₀ ^ 2 = 1 ∧
          f₁ = c₀ • e₁ + s₀ • e₂ ∧
          f₂ = (-s₀) • e₁ + c₀ • e₂) := by
    have hFrameCrossEq : ∀ u a b : R3, IsRightHandedONFrame u a b → crossR3 u a = b := by
      rintro u a b ⟨hu, ha, hb, hua, _, _, hdet⟩
      have hcr_sq : ‖crossR3 u a‖ ^ 2 = 1 := by
        rw [hCrossNormSq, hu, ha, hua]
        norm_num
      have hcr_in : inner ℝ (crossR3 u a) b = 1 := by
        rw [hInnerCross, hdet]
      have hsub_id : ‖crossR3 u a - b‖ ^ 2 =
          ‖crossR3 u a‖ ^ 2 - 2 * inner ℝ (crossR3 u a) b + ‖b‖ ^ 2 := by
        simp only [hNormSqEq, hInnerEq, hSubApp]
        ring
      have hdiff_sq : ‖crossR3 u a - b‖ ^ 2 = 0 := by
        rw [hsub_id, hcr_sq, hcr_in, hb]
        norm_num
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    intro u₀ hu₀
    have hu₀_coords : (u₀ 0) ^ 2 + (u₀ 1) ^ 2 + (u₀ 2) ^ 2 = 1 := by
      rw [← hNormSqEq, hu₀, one_pow]
    let cand : R3 :=
      if |u₀ 0| ≤ 1 / 2 then BraidClosure.mkR3 1 0 0 else BraidClosure.mkR3 0 1 0
    let v_raw : R3 := cand - (inner ℝ cand u₀) • u₀
    have hcand_sq : ‖cand‖ ^ 2 = 1 := by
      dsimp only [cand]
      split_ifs <;> { simp only [hNormSqEq, hMk0, hMk1, hMk2]; norm_num }
    have hv_sq_eq : ‖v_raw‖ ^ 2 = 1 - (inner ℝ cand u₀) ^ 2 := by
      have hexp : ‖cand - (inner ℝ cand u₀) • u₀‖ ^ 2 =
          ‖cand‖ ^ 2 - 2 * (inner ℝ cand u₀) ^ 2 + (inner ℝ cand u₀) ^ 2 * ‖u₀‖ ^ 2 := by
        simp only [hNormSqEq, hInnerEq, hSubApp, hSmulApp]
        ring
      dsimp only [v_raw]
      rw [hexp, hcand_sq, hu₀]
      ring
    have hv_sq_pos : 0 < ‖v_raw‖ ^ 2 := by
      rw [hv_sq_eq]
      dsimp only [cand]
      by_cases h0 : |u₀ 0| ≤ 1 / 2
      · simp only [h0, ↓reduceIte, hInnerEq, hMk0, hMk1, hMk2]
        rcases abs_le.mp h0 with ⟨hlo, hhi⟩
        nlinarith
      · simp only [h0, ↓reduceIte, hInnerEq, hMk0, hMk1, hMk2]
        have hgt : 1 / 2 < |u₀ 0| := lt_of_not_ge h0
        have hsq0 : (1 / 4 : ℝ) < (u₀ 0) ^ 2 := by
          rcases lt_abs.mp hgt with hp | hn <;> nlinarith
        nlinarith [hu₀_coords, sq_nonneg (u₀ 2)]
    have hv_pos : 0 < ‖v_raw‖ := by
      rcases eq_or_lt_of_le (norm_nonneg v_raw) with hzero | hpos
      · rw [← hzero] at hv_sq_pos; norm_num at hv_sq_pos
      · exact hpos
    have hv_ne : ‖v_raw‖ ≠ 0 := ne_of_gt hv_pos
    let e₁ : R3 := (‖v_raw‖⁻¹) • v_raw
    let e₂ : R3 := crossR3 u₀ e₁
    have he₁_norm : ‖e₁‖ = 1 := by
      dsimp only [e₁]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_ne]
    have hu₀e₁ : inner ℝ u₀ e₁ = 0 := by
      have hexp : inner ℝ u₀ ((‖v_raw‖⁻¹) • (cand - (inner ℝ cand u₀) • u₀)) =
          ‖v_raw‖⁻¹ * (inner ℝ cand u₀ * (1 - ‖u₀‖ ^ 2)) := by
        simp only [hInnerEq, hNormSqEq, hSubApp, hSmulApp]
        ring
      dsimp only [e₁, v_raw]
      rw [hexp, hu₀]
      ring
    have hu₀e₂ : inner ℝ u₀ e₂ = 0 := by
      dsimp only [e₂]
      rw [real_inner_comm, hInnerCross]
      simp only [det3Vec]
      ring
    have he₁e₂ : inner ℝ e₁ e₂ = 0 := by
      dsimp only [e₂]
      rw [real_inner_comm, hInnerCross]
      simp only [det3Vec]
      ring
    have he₂_sq : ‖e₂‖ ^ 2 = 1 := by
      dsimp only [e₂]
      rw [hCrossNormSq, hu₀, he₁_norm, hu₀e₁]
      norm_num
    have he₂_norm : ‖e₂‖ = 1 := (hNormEqOneIff e₂).mpr he₂_sq
    have hdet_e : det3Vec u₀ e₁ e₂ = 1 := by
      calc det3Vec u₀ e₁ e₂
          = inner ℝ (crossR3 u₀ e₁) e₂ := (hInnerCross u₀ e₁ e₂).symm
        _ = inner ℝ e₂ e₂ := rfl
        _ = ‖e₂‖ ^ 2 := real_inner_self_eq_norm_sq e₂
        _ = 1 := he₂_sq
    have he_frame : IsRightHandedONFrame u₀ e₁ e₂ :=
      ⟨hu₀, he₁_norm, he₂_norm, hu₀e₁, hu₀e₂, he₁e₂, hdet_e⟩
    have he₁_sq : ‖e₁‖ ^ 2 = 1 := by rw [he₁_norm, one_pow]
    have hCombNormSq : ∀ a b : ℝ, ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
      intro a b
      have hexp : ‖a • e₁ + b • e₂‖ ^ 2 =
          a ^ 2 * ‖e₁‖ ^ 2 + 2 * a * b * inner ℝ e₁ e₂ + b ^ 2 * ‖e₂‖ ^ 2 := by
        simp only [hNormSqEq, hInnerEq, hAddApp, hSmulApp]
        ring
      rw [hexp, he₁_sq, he₂_sq, he₁e₂]
      ring
    refine ⟨e₁, e₂, he_frame, ?_, ?_, ?_⟩
    · intro c s hcs
      have hg₁_norm : ‖c • e₁ + s • e₂‖ = 1 :=
        (hNormEqOneIff _).mpr (by rw [hCombNormSq, hcs])
      have hg₂_norm : ‖(-s) • e₁ + c • e₂‖ = 1 :=
        (hNormEqOneIff _).mpr (by rw [hCombNormSq]; linarith)
      have hug₁ : inner ℝ u₀ (c • e₁ + s • e₂) = 0 := by
        have hexp : inner ℝ u₀ (c • e₁ + s • e₂) = c * inner ℝ u₀ e₁ + s * inner ℝ u₀ e₂ := by
          simp only [hInnerEq, hAddApp, hSmulApp]; ring
        rw [hexp, hu₀e₁, hu₀e₂]; ring
      have hug₂ : inner ℝ u₀ ((-s) • e₁ + c • e₂) = 0 := by
        have hexp : inner ℝ u₀ ((-s) • e₁ + c • e₂) =
            (-s) * inner ℝ u₀ e₁ + c * inner ℝ u₀ e₂ := by
          simp only [hInnerEq, hAddApp, hSmulApp]; ring
        rw [hexp, hu₀e₁, hu₀e₂]; ring
      have hg₁g₂ : inner ℝ (c • e₁ + s • e₂) ((-s) • e₁ + c • e₂) = 0 := by
        have hexp : inner ℝ (c • e₁ + s • e₂) ((-s) • e₁ + c • e₂) =
            (-c * s) * ‖e₁‖ ^ 2 + (c ^ 2 - s ^ 2) * inner ℝ e₁ e₂ + (s * c) * ‖e₂‖ ^ 2 := by
          simp only [hInnerEq, hNormSqEq, hAddApp, hSmulApp]; ring
        rw [hexp, he₁_sq, he₂_sq, he₁e₂]; ring
      have hdet_g : det3Vec u₀ (c • e₁ + s • e₂) ((-s) • e₁ + c • e₂) = 1 := by
        have hexp : det3Vec u₀ (c • e₁ + s • e₂) ((-s) • e₁ + c • e₂) =
            (c ^ 2 + s ^ 2) * det3Vec u₀ e₁ e₂ := by
          simp only [det3Vec, hAddApp, hSmulApp]; ring
        rw [hexp, hcs, hdet_e, one_mul]
      exact ⟨hu₀, hg₁_norm, hg₂_norm, hug₁, hug₂, hg₁g₂, hdet_g⟩
    · intro c s c' s' hcs
      dsimp only
      constructor
      · refine hR3Ext _ _ ?_ ?_ ?_ <;> {
          simp only [hAddApp, hSmulApp]
          calc c' * _ + s' * _
              = (c ^ 2 + s ^ 2) * (c' * _ + s' * _) := by rw [hcs, one_mul]
            _ = _ := by ring
        }
      · refine hR3Ext _ _ ?_ ?_ ?_ <;> {
          simp only [hAddApp, hSmulApp]
          calc (-s') * _ + c' * _
              = (c ^ 2 + s ^ 2) * ((-s') * _ + c' * _) := by rw [hcs, one_mul]
            _ = _ := by ring
        }
    · intro f₁ f₂ hf
      dsimp only
      let c₀ := inner ℝ f₁ e₁
      let s₀ := inner ℝ f₁ e₂
      have he_frame_120 : IsRightHandedONFrame e₁ e₂ u₀ :=
        ⟨he₁_norm, he₂_norm, hu₀, he₁e₂, by rw [real_inner_comm, hu₀e₁],
         by rw [real_inner_comm, hu₀e₂], by rw [hDetCyc u₀ e₁ e₂, hdet_e]⟩
      have he_frame_201 : IsRightHandedONFrame e₂ u₀ e₁ :=
        ⟨he₂_norm, hu₀, he₁_norm, by rw [real_inner_comm, hu₀e₂],
         by rw [real_inner_comm, he₁e₂], hu₀e₁, by rw [hDetCyc e₁ e₂ u₀, hDetCyc u₀ e₁ e₂, hdet_e]⟩
      have he12 : crossR3 e₁ e₂ = u₀ := hFrameCrossEq e₁ e₂ u₀ he_frame_120
      have he20 : crossR3 e₂ u₀ = e₁ := hFrameCrossEq e₂ u₀ e₁ he_frame_201
      have he01 : crossR3 u₀ e₁ = e₂ := rfl
      have hf₁_eq : f₁ = c₀ • e₁ + s₀ • e₂ := by
        have hcr := hCramer3D u₀ e₁ e₂ f₁
        rw [hdet_e, one_smul, he12, he20, he01, hf.2.2.2.1, zero_smul, zero_add,
          real_inner_comm f₁ e₁, real_inner_comm f₁ e₂] at hcr
        exact hcr
      have hc₀s₀ : c₀ ^ 2 + s₀ ^ 2 = 1 := by
        have hf₁_sq : ‖f₁‖ ^ 2 = 1 := by rw [hf.2.1, one_pow]
        rw [hf₁_eq, hCombNormSq] at hf₁_sq
        exact hf₁_sq
      have hf₂_cr : crossR3 u₀ f₁ = f₂ := hFrameCrossEq u₀ f₁ f₂ hf
      have hcr_u0e2 : crossR3 u₀ e₂ = -e₁ := by
        rw [← he20]
        refine hR3Ext _ _ ?_ ?_ ?_ <;> { simp only [crossR3, hMk0, hMk1, hMk2, hNegApp]; ring }
      have hf₂_eq : f₂ = (-s₀) • e₁ + c₀ • e₂ := by
        rw [← hf₂_cr, hf₁_eq]
        have hlin : crossR3 u₀ (c₀ • e₁ + s₀ • e₂) =
            c₀ • crossR3 u₀ e₁ + s₀ • crossR3 u₀ e₂ := by
          refine hR3Ext _ _ ?_ ?_ ?_ <;> {
            simp only [crossR3, hMk0, hMk1, hMk2, hAddApp, hSmulApp]; ring
          }
        rw [hlin, he01, hcr_u0e2]
        refine hR3Ext _ _ ?_ ?_ ?_ <;> { simp only [hAddApp, hSmulApp, hNegApp]; ring }
      exact ⟨hc₀s₀, hf₁_eq, hf₂_eq⟩

  
  have hCornerTransport : ∀ (u u_next f₁ f₂ : R3),
      IsRightHandedONFrame u f₁ f₂ →
      ‖u_next‖ = 1 →
      0 < inner ℝ u_next (u + u_next) →
      let g₁ := so3CornerTransport u u_next f₁
      let g₂ := so3CornerTransport u u_next f₂
      IsRightHandedONFrame u_next g₁ g₂ ∧
      ∀ (P_next : R3) (scale w₁ w₂ : ℝ),
        miterPoint P_next u (u + u_next) f₁ f₂ scale w₁ w₂ =
        miterPoint P_next u_next (u + u_next) g₁ g₂ scale w₁ w₂ := by
    have hHH_inner : ∀ w : R3, 0 < inner ℝ w w → ∀ x y : R3,
        inner ℝ (householderReflR3 w x) (householderReflR3 w y) = inner ℝ x y := by
      intro w hγ x y
      have hγ_ne : inner ℝ w w ≠ 0 := ne_of_gt hγ
      have hexp : ∀ cx cy : ℝ,
          inner ℝ (x - cx • w) (y - cy • w) =
            inner ℝ x y - cx * inner ℝ y w - cy * inner ℝ x w + cx * cy * inner ℝ w w := by
        intro cx cy
        simp only [hInnerEq, hSubApp, hSmulApp]
        ring
      unfold householderReflR3
      rw [hexp]
      field_simp [hγ_ne]
      ring
    have hHH_norm : ∀ w : R3, 0 < inner ℝ w w → ∀ x : R3, ‖householderReflR3 w x‖ = ‖x‖ := by
      intro w hγ x
      have hsq : ‖householderReflR3 w x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        exact hHH_inner w hγ x x
      have ha : 0 ≤ ‖householderReflR3 w x‖ := norm_nonneg _
      have hb : 0 ≤ ‖x‖ := norm_nonneg _
      rcases eq_or_lt_of_le (add_nonneg ha hb) with hsum0 | hsum_pos
      · linarith
      · have hprod : (‖householderReflR3 w x‖ - ‖x‖) * (‖householderReflR3 w x‖ + ‖x‖) = 0 := by
          linarith [show (‖householderReflR3 w x‖ - ‖x‖) * (‖householderReflR3 w x‖ + ‖x‖) =
            ‖householderReflR3 w x‖ ^ 2 - ‖x‖ ^ 2 by ring]
        rcases mul_eq_zero.mp hprod with h1 | h2 <;> linarith
    have hHH_lin : ∀ (w : R3) (a c : ℝ) (x y : R3),
        householderReflR3 w (a • x + c • y) =
          a • householderReflR3 w x + c • householderReflR3 w y := by
      intro w a c x y
      have hin : inner ℝ (a • x + c • y) w = a * inner ℝ x w + c * inner ℝ y w := by
        simp only [hInnerEq, hAddApp, hSmulApp]; ring
      unfold householderReflR3
      rw [hin]
      refine hR3Ext _ _ ?_ ?_ ?_ <;> {
        simp only [hAddApp, hSubApp, hSmulApp]
        ring
      }
    have hHH_det : ∀ w : R3, 0 < inner ℝ w w → ∀ x y z : R3,
        det3Vec (householderReflR3 w x) (householderReflR3 w y) (householderReflR3 w z) =
          -det3Vec x y z := by
      intro w hγ x y z
      have hγ_ne : inner ℝ w w ≠ 0 := ne_of_gt hγ
      have hDetSub : ∀ cx cy cz : ℝ,
          det3Vec (x - cx • w) (y - cy • w) (z - cz • w) =
            det3Vec x y z - cx * det3Vec w y z - cy * det3Vec x w z - cz * det3Vec x y w := by
        intro cx cy cz
        simp only [det3Vec, hSubApp, hSmulApp]
        ring
      have hDetCramer :
          inner ℝ x w * det3Vec w y z + inner ℝ y w * det3Vec x w z +
            inner ℝ z w * det3Vec x y w = inner ℝ w w * det3Vec x y z := by
        simp only [hInnerEq, det3Vec]
        ring
      unfold householderReflR3
      rw [hDetSub]
      calc det3Vec x y z -
            (2 * inner ℝ x w / inner ℝ w w) * det3Vec w y z -
            (2 * inner ℝ y w / inner ℝ w w) * det3Vec x w z -
            (2 * inner ℝ z w / inner ℝ w w) * det3Vec x y w
          = (inner ℝ w w * det3Vec x y z -
              2 * (inner ℝ x w * det3Vec w y z + inner ℝ y w * det3Vec x w z +
                   inner ℝ z w * det3Vec x y w)) / inner ℝ w w := by
              field_simp [hγ_ne]; ring
        _ = (inner ℝ w w * det3Vec x y z - 2 * (inner ℝ w w * det3Vec x y z)) / inner ℝ w w := by
              rw [hDetCramer]
        _ = -det3Vec x y z := by field_simp [hγ_ne]; ring
    intro u u_next f₁ f₂ hf hu_next hβ
    dsimp only
    let b : R3 := u + u_next
    let β : ℝ := inner ℝ u_next b
    have hβ_pos : 0 < β := hβ
    have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
    have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hf.1, one_pow]
    have hunu : inner ℝ u_next u_next = 1 := by rw [real_inner_self_eq_norm_sq, hu_next, one_pow]
    have hub : inner ℝ u b = β := by
      dsimp only [b, β]
      simp only [hInnerEq, hAddApp] at huu hunu ⊢
      linarith
    have hbb : inner ℝ b b = 2 * β := by
      dsimp only [b, β]
      simp only [hInnerEq, hAddApp] at huu hunu ⊢
      linarith
    have hbb_pos : 0 < inner ℝ b b := by linarith
    have hunu_pos : 0 < inner ℝ u_next u_next := by linarith
    have hRu : so3CornerTransport u u_next u = u_next := by
      have h1 : householderReflR3 b u = -u_next := by
        unfold householderReflR3
        rw [hub, hbb, div_self (by linarith : 2 * β ≠ 0), one_smul]
        dsimp only [b]
        abel
      have hin_neg : inner ℝ (-u_next) u_next = -1 := by
        simp only [hInnerEq, hNegApp] at hunu ⊢
        linarith
      unfold so3CornerTransport
      change householderReflR3 u_next (householderReflR3 b u) = u_next
      rw [h1]
      unfold householderReflR3
      rw [hin_neg, hunu]
      refine hR3Ext _ _ ?_ ?_ ?_ <;> { simp only [hSubApp, hNegApp, hSmulApp]; ring }
    have hR_inner : ∀ x y : R3,
        inner ℝ (so3CornerTransport u u_next x) (so3CornerTransport u u_next y) = inner ℝ x y := by
      intro x y
      unfold so3CornerTransport
      change inner ℝ (householderReflR3 u_next (householderReflR3 b x))
                     (householderReflR3 u_next (householderReflR3 b y)) = inner ℝ x y
      rw [hHH_inner u_next hunu_pos, hHH_inner b hbb_pos]
    have hR_norm : ∀ x : R3, ‖so3CornerTransport u u_next x‖ = ‖x‖ := by
      intro x
      unfold so3CornerTransport
      change ‖householderReflR3 u_next (householderReflR3 b x)‖ = ‖x‖
      rw [hHH_norm u_next hunu_pos, hHH_norm b hbb_pos]
    have hR_det : ∀ x y z : R3,
        det3Vec (so3CornerTransport u u_next x) (so3CornerTransport u u_next y)
                (so3CornerTransport u u_next z) = det3Vec x y z := by
      intro x y z
      unfold so3CornerTransport
      change det3Vec (householderReflR3 u_next (householderReflR3 b x))
                     (householderReflR3 u_next (householderReflR3 b y))
                     (householderReflR3 u_next (householderReflR3 b z)) = det3Vec x y z
      rw [hHH_det u_next hunu_pos, hHH_det b hbb_pos, neg_neg]
    constructor
    · refine ⟨hu_next, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hR_norm, hf.2.1]
      · rw [hR_norm, hf.2.2.1]
      · calc inner ℝ u_next (so3CornerTransport u u_next f₁)
            = inner ℝ (so3CornerTransport u u_next u) (so3CornerTransport u u_next f₁) := by
                rw [hRu]
          _ = inner ℝ u f₁ := hR_inner u f₁
          _ = 0 := hf.2.2.2.1
      · calc inner ℝ u_next (so3CornerTransport u u_next f₂)
            = inner ℝ (so3CornerTransport u u_next u) (so3CornerTransport u u_next f₂) := by
                rw [hRu]
          _ = inner ℝ u f₂ := hR_inner u f₂
          _ = 0 := hf.2.2.2.2.1
      · rw [hR_inner, hf.2.2.2.2.2.1]
      · calc det3Vec u_next (so3CornerTransport u u_next f₁) (so3CornerTransport u u_next f₂)
            = det3Vec (so3CornerTransport u u_next u) (so3CornerTransport u u_next f₁)
                      (so3CornerTransport u u_next f₂) := by rw [hRu]
          _ = det3Vec u f₁ f₂ := hR_det u f₁ f₂
          _ = 1 := hf.2.2.2.2.2.2
    · intro P_next scale w₁ w₂
      let v : R3 := (scale * w₁) • f₁ + (scale * w₂) • f₂
      let v' : R3 := (scale * w₁) • so3CornerTransport u u_next f₁ +
                     (scale * w₂) • so3CornerTransport u u_next f₂
      have hv'_R : v' = householderReflR3 u_next (householderReflR3 b v) := by
        dsimp only [v', v, so3CornerTransport, b]
        rw [hHH_lin (u + u_next), hHH_lin u_next]
      have hvu : inner ℝ v u = 0 := by
        have hexp : inner ℝ ((scale * w₁) • f₁ + (scale * w₂) • f₂) u =
            (scale * w₁) * inner ℝ u f₁ + (scale * w₂) * inner ℝ u f₂ := by
          simp only [hInnerEq, hAddApp, hSmulApp]; ring
        dsimp only [v]
        rw [hexp, hf.2.2.2.1, hf.2.2.2.2.1]
        ring
      have hvb_un : inner ℝ v b = inner ℝ v u_next := by
        dsimp only [b]
        rw [inner_add_right, hvu, zero_add]
      have hHb_v : householderReflR3 b v = v - (inner ℝ v b / β) • b := by
        unfold householderReflR3
        rw [hbb]
        have hsc : 2 * inner ℝ v b / (2 * β) = inner ℝ v b / β := by field_simp [hβ_ne]
        rw [hsc]
      have hHb_orth : inner ℝ (householderReflR3 b v) u_next = 0 := by
        have hbn : inner ℝ b u_next = β := real_inner_comm u_next b
        have hexp : inner ℝ (v - (inner ℝ v b / β) • b) u_next =
            inner ℝ v u_next - (inner ℝ v b / β) * inner ℝ b u_next := by
          simp only [hInnerEq, hSubApp, hSmulApp]; ring
        rw [hHb_v, hexp, hbn, ← hvb_un, div_mul_cancel₀ _ hβ_ne, sub_self]
      have hv'_eq : v' = v - (inner ℝ v b / β) • (u + u_next) := by
        rw [hv'_R]
        change householderReflR3 b v -
            ((2 * inner ℝ (householderReflR3 b v) u_next) / inner ℝ u_next u_next) • u_next =
          v - (inner ℝ v b / β) • (u + u_next)
        rw [hHb_orth, mul_zero, zero_div, zero_smul, sub_zero, hHb_v]
      have hv'b : inner ℝ v' b = -inner ℝ v b := by
        have hexp : inner ℝ (v - (inner ℝ v b / β) • b) b =
            inner ℝ v b - (inner ℝ v b / β) * inner ℝ b b := by
          simp only [hInnerEq, hSubApp, hSmulApp]; ring
        change inner ℝ v' b = -inner ℝ v b
        rw [show v' = v - (inner ℝ v b / β) • b from hv'_eq, hexp, hbb]
        field_simp [hβ_ne]
        ring
      unfold miterPoint
      change P_next + v - (inner ℝ v b / inner ℝ u b) • u =
             P_next + v' - (inner ℝ v' b / β) • u_next
      rw [hub, hv'b, hv'_eq]
      refine hR3Ext _ _ ?_ ?_ ?_ <;> {
        simp only [hAddApp, hSubApp, hSmulApp]
        ring
      }

  
  have hHolonomyConv : ∀ (p₀ : ℝ × ℝ), p₀.1 ^ 2 + p₀.2 ^ 2 = 1 →
      let q : ℕ → ℝ × ℝ := fun r => ((rationalHolonomyStep)^[r]) p₀
      (∀ r : ℕ, (q r).1 ^ 2 + (q r).2 ^ 2 = 1) ∧
      (∀ r : ℕ,
        let cd := (q r).1 * (q (r + 1)).1 + (q r).2 * (q (r + 1)).2
        let sd := (q r).1 * (q (r + 1)).2 - (q r).2 * (q (r + 1)).1
        cd ^ 2 + sd ^ 2 = 1 ∧ (4 / 5 : ℝ) ≤ cd ∧ |sd| ≤ 3 / 5) ∧
      q 6 = (1, 0) := by
    have hStepOne : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 1 →
        let p' := rationalHolonomyStep p
        let cd := p.1 * p'.1 + p.2 * p'.2
        let sd := p.1 * p'.2 - p.2 * p'.1
        p'.1 ^ 2 + p'.2 ^ 2 = 1 ∧
        cd ^ 2 + sd ^ 2 = 1 ∧
        (4 / 5 : ℝ) ≤ cd ∧
        |sd| ≤ 3 / 5 ∧
        (if (4 / 5 : ℝ) ≤ p.1 then p' = (1, 0)
         else p'.1 = (4 / 5) * p.1 + (3 / 5) * |p.2|) := by
      intro p hp
      dsimp only
      by_cases hc : (4 / 5 : ℝ) ≤ p.1
      · have hp' : rationalHolonomyStep p = (1, 0) := if_pos hc
        rw [hp', if_pos hc]
        refine ⟨by norm_num, ?_, by linarith, ?_, rfl⟩
        · calc (p.1 * 1 + p.2 * 0) ^ 2 + (p.1 * 0 - p.2 * 1) ^ 2
              = p.1 ^ 2 + p.2 ^ 2 := by ring
            _ = 1 := hp
        · rw [abs_le]
          constructor <;> nlinarith [hp]
      · by_cases hs : 0 ≤ p.2
        · have hp' : rationalHolonomyStep p =
              ((4 / 5) * p.1 + (3 / 5) * p.2, -(3 / 5) * p.1 + (4 / 5) * p.2) := by
            simp only [rationalHolonomyStep, hc, hs, ↓reduceIte]
          rw [hp', if_neg hc, abs_of_nonneg hs]
          have hcd : p.1 * ((4 / 5) * p.1 + (3 / 5) * p.2) +
              p.2 * (-(3 / 5) * p.1 + (4 / 5) * p.2) = 4 / 5 := by
            calc p.1 * ((4 / 5) * p.1 + (3 / 5) * p.2) +
                   p.2 * (-(3 / 5) * p.1 + (4 / 5) * p.2)
                = (4 / 5) * (p.1 ^ 2 + p.2 ^ 2) := by ring
              _ = 4 / 5 := by rw [hp, mul_one]
          have hsd : p.1 * (-(3 / 5) * p.1 + (4 / 5) * p.2) -
              p.2 * ((4 / 5) * p.1 + (3 / 5) * p.2) = -(3 / 5) := by
            calc p.1 * (-(3 / 5) * p.1 + (4 / 5) * p.2) -
                   p.2 * ((4 / 5) * p.1 + (3 / 5) * p.2)
                = -(3 / 5) * (p.1 ^ 2 + p.2 ^ 2) := by ring
              _ = -(3 / 5) := by rw [hp, mul_one]
          refine ⟨?_, ?_, ?_, ?_, rfl⟩
          · calc ((4 / 5) * p.1 + (3 / 5) * p.2) ^ 2 + (-(3 / 5) * p.1 + (4 / 5) * p.2) ^ 2
                = p.1 ^ 2 + p.2 ^ 2 := by ring
              _ = 1 := hp
          · rw [hcd, hsd]; norm_num
          · rw [hcd]
          · rw [hsd]; norm_num
        · have hs_neg : p.2 < 0 := lt_of_not_ge hs
          have hp' : rationalHolonomyStep p =
              ((4 / 5) * p.1 - (3 / 5) * p.2, (3 / 5) * p.1 + (4 / 5) * p.2) := by
            simp only [rationalHolonomyStep, hc, hs, ↓reduceIte]
          rw [hp', if_neg hc, abs_of_neg hs_neg]
          have hcd : p.1 * ((4 / 5) * p.1 - (3 / 5) * p.2) +
              p.2 * ((3 / 5) * p.1 + (4 / 5) * p.2) = 4 / 5 := by
            calc p.1 * ((4 / 5) * p.1 - (3 / 5) * p.2) +
                   p.2 * ((3 / 5) * p.1 + (4 / 5) * p.2)
                = (4 / 5) * (p.1 ^ 2 + p.2 ^ 2) := by ring
              _ = 4 / 5 := by rw [hp, mul_one]
          have hsd : p.1 * ((3 / 5) * p.1 + (4 / 5) * p.2) -
              p.2 * ((4 / 5) * p.1 - (3 / 5) * p.2) = 3 / 5 := by
            calc p.1 * ((3 / 5) * p.1 + (4 / 5) * p.2) -
                   p.2 * ((4 / 5) * p.1 - (3 / 5) * p.2)
                = (3 / 5) * (p.1 ^ 2 + p.2 ^ 2) := by ring
              _ = 3 / 5 := by rw [hp, mul_one]
          refine ⟨?_, ?_, ?_, ?_, by ring⟩
          · calc ((4 / 5) * p.1 - (3 / 5) * p.2) ^ 2 + ((3 / 5) * p.1 + (4 / 5) * p.2) ^ 2
                = p.1 ^ 2 + p.2 ^ 2 := by ring
              _ = 1 := hp
          · rw [hcd, hsd]; norm_num
          · rw [hcd]
          · rw [hsd]; norm_num
    have hNonnegGeOfSq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ a ^ 2 - b ^ 2 → b ≤ a := by
      intro a b ha hsq
      by_contra hlt
      have hba : 0 < b - a := by linarith
      have hsum : 0 < b + a := by linarith
      have hprod : 0 < (b - a) * (b + a) := mul_pos hba hsum
      linarith [show (b - a) * (b + a) = b ^ 2 - a ^ 2 by ring]
    intro p₀ hp₀
    dsimp only
    let q : ℕ → ℝ × ℝ := fun r => ((rationalHolonomyStep)^[r]) p₀
    have hq_succ : ∀ r : ℕ, q (r + 1) = rationalHolonomyStep (q r) :=
      fun r => Function.iterate_succ_apply' rationalHolonomyStep r p₀
    have hq_unit : ∀ r : ℕ, (q r).1 ^ 2 + (q r).2 ^ 2 = 1 := by
      intro r
      induction r with
      | zero => exact hp₀
      | succ r ih =>
          rw [hq_succ r]
          exact (hStepOne (q r) ih).1
    have hq_step : ∀ r : ℕ,
        let cd := (q r).1 * (q (r + 1)).1 + (q r).2 * (q (r + 1)).2
        let sd := (q r).1 * (q (r + 1)).2 - (q r).2 * (q (r + 1)).1
        cd ^ 2 + sd ^ 2 = 1 ∧ (4 / 5 : ℝ) ≤ cd ∧ |sd| ≤ 3 / 5 := by
      intro r
      dsimp only
      rw [hq_succ r]
      obtain ⟨_, h1, h2, h3, _⟩ := hStepOne (q r) (hq_unit r)
      exact ⟨h1, h2, h3⟩
    have hNextCos : ∀ r : ℕ,
        (4 / 5 : ℝ) ≤ (q r).1 ∧ q (r + 1) = (1, 0) ∨
        (q r).1 < 4 / 5 ∧ (q (r + 1)).1 = (4 / 5) * (q r).1 + (3 / 5) * |(q r).2| := by
      intro r
      have h := (hStepOne (q r) (hq_unit r)).2.2.2.2
      rw [← hq_succ r] at h
      by_cases hc : (4 / 5 : ℝ) ≤ (q r).1
      · rw [if_pos hc] at h
        exact Or.inl ⟨hc, h⟩
      · rw [if_neg hc] at h
        exact Or.inr ⟨lt_of_not_ge hc, h⟩
    
    have hc0_lo : -1 ≤ (q 0).1 := by
      nlinarith [hq_unit 0, sq_nonneg ((q 0).1 + 1)]
    have hc1_lo : -(4 / 5 : ℝ) ≤ (q 1).1 := by
      rcases hNextCos 0 with ⟨_, hq1⟩ | ⟨_, hq1⟩
      · rw [hq1]; norm_num
      · linarith [abs_nonneg (q 0).2]
    have hc2_lo : -(7 / 25 : ℝ) ≤ (q 2).1 := by
      rcases hNextCos 1 with ⟨_, hq2⟩ | ⟨_, hq2⟩
      · rw [hq2]; norm_num
      · by_cases hpos1 : 0 ≤ (q 1).1
        · linarith [abs_nonneg (q 1).2]
        · have ha1_sq : |(q 1).2| ^ 2 = 1 - (q 1).1 ^ 2 := by
            rw [sq_abs]; linarith [hq_unit 1]
          have hdiff : 0 ≤ (3 * |(q 1).2|) ^ 2 - (-(7 / 5) - 4 * (q 1).1) ^ 2 := by
            have hid : (3 * |(q 1).2|) ^ 2 - (-(7 / 5) - 4 * (q 1).1) ^ 2 =
                (1 / 25) * (5 * (q 1).1 + 4) * (44 - 125 * (q 1).1) := by
              calc (3 * |(q 1).2|) ^ 2 - (-(7 / 5) - 4 * (q 1).1) ^ 2
                  = 9 * |(q 1).2| ^ 2 - (-(7 / 5) - 4 * (q 1).1) ^ 2 := by ring
                _ = 9 * (1 - (q 1).1 ^ 2) - (-(7 / 5) - 4 * (q 1).1) ^ 2 := by rw [ha1_sq]
                _ = (1 / 25) * (5 * (q 1).1 + 4) * (44 - 125 * (q 1).1) := by ring
            rw [hid]
            exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
          have h3a : -(7 / 5) - 4 * (q 1).1 ≤ 3 * |(q 1).2| :=
            hNonnegGeOfSq _ _ (mul_nonneg (by norm_num) (abs_nonneg _)) hdiff
          linarith
    have hc3_lo : (7 / 25 : ℝ) ≤ (q 3).1 := by
      rcases hNextCos 2 with ⟨_, hq3⟩ | ⟨hc2_hi, hq3⟩
      · rw [hq3]; norm_num
      · have ha2_sq : |(q 2).2| ^ 2 = 1 - (q 2).1 ^ 2 := by
          rw [sq_abs]; linarith [hq_unit 2]
        have hdiff : 0 ≤ (3 * |(q 2).2|) ^ 2 - (7 / 5 - 4 * (q 2).1) ^ 2 := by
          have hid : (3 * |(q 2).2|) ^ 2 - (7 / 5 - 4 * (q 2).1) ^ 2 =
              (1 / 25) * (125 * (q 2).1 + 44) * (4 - 5 * (q 2).1) := by
            calc (3 * |(q 2).2|) ^ 2 - (7 / 5 - 4 * (q 2).1) ^ 2
                = 9 * |(q 2).2| ^ 2 - (7 / 5 - 4 * (q 2).1) ^ 2 := by ring
              _ = 9 * (1 - (q 2).1 ^ 2) - (7 / 5 - 4 * (q 2).1) ^ 2 := by rw [ha2_sq]
              _ = (1 / 25) * (125 * (q 2).1 + 44) * (4 - 5 * (q 2).1) := by ring
          rw [hid]
          exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
        have h3a : 7 / 5 - 4 * (q 2).1 ≤ 3 * |(q 2).2| :=
          hNonnegGeOfSq _ _ (mul_nonneg (by norm_num) (abs_nonneg _)) hdiff
        linarith
    have hc4_lo : (4 / 5 : ℝ) ≤ (q 4).1 := by
      rcases hNextCos 3 with ⟨_, hq4⟩ | ⟨hc3_hi, hq4⟩
      · rw [hq4]; norm_num
      · have ha3_sq : |(q 3).2| ^ 2 = 1 - (q 3).1 ^ 2 := by
          rw [sq_abs]; linarith [hq_unit 3]
        have hdiff : 0 ≤ (3 * |(q 3).2|) ^ 2 - (4 - 4 * (q 3).1) ^ 2 := by
          have hid : (3 * |(q 3).2|) ^ 2 - (4 - 4 * (q 3).1) ^ 2 =
              (1 - (q 3).1) * (25 * (q 3).1 - 7) := by
            calc (3 * |(q 3).2|) ^ 2 - (4 - 4 * (q 3).1) ^ 2
                = 9 * |(q 3).2| ^ 2 - (4 - 4 * (q 3).1) ^ 2 := by ring
              _ = 9 * (1 - (q 3).1 ^ 2) - (4 - 4 * (q 3).1) ^ 2 := by rw [ha3_sq]
              _ = (1 - (q 3).1) * (25 * (q 3).1 - 7) := by ring
          rw [hid]
          exact mul_nonneg (by linarith) (by linarith)
        have h3a : 4 - 4 * (q 3).1 ≤ 3 * |(q 3).2| :=
          hNonnegGeOfSq _ _ (mul_nonneg (by norm_num) (abs_nonneg _)) hdiff
        linarith
    have hq5 : q 5 = (1, 0) := by
      rw [hq_succ 4, rationalHolonomyStep, if_pos hc4_lo]
    have hq6 : q 6 = (1, 0) := by
      rw [hq_succ 5, hq5, rationalHolonomyStep, if_pos (by norm_num : (4 / 5 : ℝ) ≤ 1)]
    exact ⟨hq_unit, hq_step, hq6⟩

  
  intro M hM u_tan hu_mod hu_norm hu_07 hu_pos b_mit
  have hM_pos : 0 < M := by omega
  have hu_unit_all : ∀ r : ℕ, ‖u_tan r‖ = 1 := by
    intro r
    rw [← hu_mod r]
    exact hu_norm (r % M) (Nat.mod_lt r hM_pos)
  have hPrevNextMod : ∀ k < M, (((k + 1) % M) + M - 1) % M = k := by
    intro k hk
    by_cases hk1 : k + 1 < M
    · rw [Nat.mod_eq_of_lt hk1]
      have h1 : k + 1 + M - 1 = k + M := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · have hk_eq : k + 1 = M := by omega
      rw [hk_eq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
      omega
  have hb_mit_next : ∀ k < M, b_mit ((k + 1) % M) = u_tan k + u_tan (k + 1) := by
    intro k hk
    dsimp only [b_mit]
    rw [hPrevNextMod k hk, Nat.mod_mod, hu_mod (k + 1)]
  have hStepPos : ∀ k < M, 0 < inner ℝ (u_tan (k + 1)) (u_tan k + u_tan (k + 1)) := by
    intro k hk
    have h := hu_pos ((k + 1) % M) (Nat.mod_lt _ hM_pos)
    rwa [hPrevNextMod k hk, hu_mod (k + 1)] at h

  obtain ⟨e₁₀, e₂₀, he_frame, hSO2_frame, hSO2_step, hSO2_extract⟩ :=
    hUnitFrameSO2 (u_tan 0) (hu_unit_all 0)
  have hChainFrame : ∀ n ≤ M - 7,
      IsRightHandedONFrame (u_tan (7 + n))
        (so3TransportChain u_tan e₁₀ e₂₀ n).1
        (so3TransportChain u_tan e₁₀ e₂₀ n).2 := by
    intro n
    induction n with
    | zero =>
        intro _
        simp only [Nat.add_zero, so3TransportChain, hu_07 7 (by omega)]
        exact he_frame
    | succ n ih =>
        intro hn1
        have hk : 7 + n < M := by omega
        have h7succ : 7 + (n + 1) = 7 + n + 1 := by omega
        rw [h7succ]
        simp only [so3TransportChain]
        exact (hCornerTransport (u_tan (7 + n)) (u_tan (7 + n + 1)) _ _
          (ih (by omega)) (hu_unit_all _) (hStepPos (7 + n) hk)).1

  let E₀ : R3 × R3 := so3TransportChain u_tan e₁₀ e₂₀ (M - 7)
  have hE₀_frame : IsRightHandedONFrame (u_tan 0) E₀.1 E₀.2 := by
    have h := hChainFrame (M - 7) le_rfl
    have h7M : 7 + (M - 7) = M := by omega
    have huM : u_tan M = u_tan 0 := by rw [← hu_mod M, Nat.mod_self]
    rwa [h7M, huM] at h

  obtain ⟨hc₀s₀, hE₀_1, hE₀_2⟩ := hSO2_extract E₀.1 E₀.2 hE₀_frame
  let c₀ : ℝ := inner ℝ E₀.1 e₁₀
  let s₀ : ℝ := inner ℝ E₀.1 e₂₀
  obtain ⟨hq_unit, hq_step, hq6⟩ := hHolonomyConv (c₀, s₀) hc₀s₀
  let q : ℕ → ℝ × ℝ := fun r => ((rationalHolonomyStep)^[r]) (c₀, s₀)

  let rawF : ℕ → R3 × R3 := fun r =>
    if r = 0 then E₀
    else if r ≤ 6 then
      ((q (r - 1)).1 • e₁₀ + (q (r - 1)).2 • e₂₀,
       (-(q (r - 1)).2) • e₁₀ + (q (r - 1)).1 • e₂₀)
    else so3TransportChain u_tan e₁₀ e₂₀ (r - 7)
  let F₁ : ℕ → R3 := fun k => (rawF (k % M)).1
  let F₂ : ℕ → R3 := fun k => (rawF (k % M)).2
  let cd : ℕ → ℝ := fun k => (q (k - 1)).1 * (q k).1 + (q (k - 1)).2 * (q k).2
  let sd : ℕ → ℝ := fun k => (q (k - 1)).1 * (q k).2 - (q (k - 1)).2 * (q k).1

  have hF10 : F₁ 1 = F₁ 0 ∧ F₂ 1 = F₂ 0 := by
    dsimp only [F₁, F₂, rawF]
    rw [Nat.mod_eq_of_lt (by omega : 1 < M), Nat.zero_mod]
    simp only [show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≤ 6 by omega, ↓reduceIte]
    change ((q 0).1 • e₁₀ + (q 0).2 • e₂₀ = E₀.1) ∧
           ((-(q 0).2) • e₁₀ + (q 0).1 • e₂₀ = E₀.2)
    exact ⟨hE₀_1.symm, hE₀_2.symm⟩

  refine ⟨F₁, F₂, cd, sd, ?_, ?_, ?_, hF10.1, hF10.2, ?_⟩
  · 
    intro k
    dsimp only [F₁, F₂]
    rw [Nat.mod_mod]
    exact ⟨rfl, rfl⟩
  · 
    intro k hk
    dsimp only [F₁, F₂]
    rw [Nat.mod_eq_of_lt hk]
    dsimp only [rawF]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte]
      exact hE₀_frame
    · by_cases hk6 : k ≤ 6
      · simp only [hk0, hk6, ↓reduceIte]
        rw [hu_07 k (by omega)]
        exact hSO2_frame (q (k - 1)).1 (q (k - 1)).2 (hq_unit (k - 1))
      · simp only [hk0, hk6, ↓reduceIte]
        have h := hChainFrame (k - 7) (by omega)
        rwa [show 7 + (k - 7) = k by omega] at h
  · 
    intro k hk hreg P_next scale w₁ w₂
    rcases hreg with hk0 | hk7
    · subst hk0
      have h1mod : (0 + 1) % M = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1mod, hu_07 1 (by omega), hF10.1, hF10.2]
    · let n : ℕ := k - 7
      have hkn : 7 + n = k := by omega
      have hFk : F₁ k = (so3TransportChain u_tan e₁₀ e₂₀ n).1 ∧
                 F₂ k = (so3TransportChain u_tan e₁₀ e₂₀ n).2 := by
        dsimp only [F₁, F₂, rawF, n]
        rw [Nat.mod_eq_of_lt hk, if_neg (by omega : k ≠ 0), if_neg (by omega : ¬ k ≤ 6)]
        exact ⟨rfl, rfl⟩
      have hFnext : F₁ ((k + 1) % M) = (so3TransportChain u_tan e₁₀ e₂₀ (n + 1)).1 ∧
                    F₂ ((k + 1) % M) = (so3TransportChain u_tan e₁₀ e₂₀ (n + 1)).2 := by
        dsimp only [F₁, F₂, rawF]
        rw [Nat.mod_mod]
        by_cases hk1 : k + 1 < M
        · rw [Nat.mod_eq_of_lt hk1, if_neg (by omega : k + 1 ≠ 0),
            if_neg (by omega : ¬ k + 1 ≤ 6), show k + 1 - 7 = n + 1 by omega]
          exact ⟨rfl, rfl⟩
        · have hk1_eq : k + 1 = M := by omega
          rw [hk1_eq, Nat.mod_self, if_pos rfl]
          dsimp only [E₀]
          rw [show M - 7 = n + 1 by omega]
          exact ⟨rfl, rfl⟩
      rw [hb_mit_next k hk, hu_mod (k + 1), hFk.1, hFk.2, hFnext.1, hFnext.2]
      simp only [so3TransportChain]
      rw [← hkn]
      exact (hCornerTransport (u_tan (7 + n)) (u_tan (7 + n + 1)) _ _
        (hChainFrame n (by omega)) (hu_unit_all _) (hStepPos (7 + n) (by omega))).2
        P_next scale w₁ w₂
  · 
    intro k hk1 hk6
    let r : ℕ := k - 1
    have hrk : r + 1 = k := by omega
    have hstep_r := hq_step r
    dsimp only at hstep_r
    rw [hrk] at hstep_r
    have hFk : F₁ k = (q r).1 • e₁₀ + (q r).2 • e₂₀ ∧
               F₂ k = (-(q r).2) • e₁₀ + (q r).1 • e₂₀ := by
      dsimp only [F₁, F₂, rawF, r]
      rw [Nat.mod_eq_of_lt (by omega : k < M), if_neg (by omega : k ≠ 0), if_pos hk6]
      exact ⟨rfl, rfl⟩
    have hFk1 : F₁ (k + 1) = (q k).1 • e₁₀ + (q k).2 • e₂₀ ∧
                F₂ (k + 1) = (-(q k).2) • e₁₀ + (q k).1 • e₂₀ := by
      dsimp only [F₁, F₂, rawF]
      rw [Nat.mod_eq_of_lt (by omega : k + 1 < M)]
      by_cases hk5 : k ≤ 5
      · rw [if_neg (by omega : k + 1 ≠ 0), if_pos (by omega : k + 1 ≤ 6), Nat.add_sub_cancel]
        exact ⟨rfl, rfl⟩
      · have hk_eq6 : k = 6 := by omega
        subst hk_eq6
        rw [if_neg (by omega : 6 + 1 ≠ 0), if_neg (by omega : ¬ 6 + 1 ≤ 6),
          show 6 + 1 - 7 = 0 by omega]
        have hq6' : q 6 = (1, 0) := hq6
        dsimp only [so3TransportChain]
        rw [hq6']
        dsimp only
        rw [one_smul, zero_smul, neg_zero, zero_smul, one_smul, add_zero, zero_add]
        exact ⟨rfl, rfl⟩
    have hrot := hSO2_step (q r).1 (q r).2 (q k).1 (q k).2 (hq_unit r)
    dsimp only at hrot
    rw [hFk.1, hFk.2, hFk1.1, hFk1.2]
    exact ⟨hstep_r.1, hstep_r.2.1, hstep_r.2.2, hrot.1, hrot.2⟩

