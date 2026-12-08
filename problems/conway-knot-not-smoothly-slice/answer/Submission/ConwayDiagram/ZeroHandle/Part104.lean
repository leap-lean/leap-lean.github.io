import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part102
import Submission.ConwayDiagram.ZeroHandle.Part103

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem frustum_sectors_gauge_and_trapezoid_bijection : ∀ (r₂ r₃ r_mid : ℝ) (N_out : ℕ)
      (V_mid : Finset (Fin N_out))
      (pos_V : Fin N_out → R3)
      (topTris : Fin 4 → List (Fin N_out × Fin N_out × Fin N_out))
      (ridgeChain : Fin 4 → Fin 4 → List (Fin N_out)),
      0 < r₂ →
      r₂ < r₃ →
      r₃ < r_mid →
      r_mid < 1 →
      IsOMFGRmidSeamSpec r_mid N_out V_mid pos_V topTris ridgeChain →
      let pos_G := omfgGraftPos r₂ r₃ r_mid pos_V
      let graftMap := Fintype.linearCombination ℝ pos_G
      let frustAll := egbFrustAllTets r₂ r₃ r_mid pos_V topTris ridgeChain
      let frustCarrier := {w : Fin (N_out + 12) → ℝ |
        ∃ t ∈ frustAll, w ∈ zhSimplexCarrier (N_out + 12) (zhTetFinset t)}
      Set.InjOn graftMap frustCarrier ∧
      graftMap '' frustCarrier = wtClosedHomTet r_mid \ wtOpenHomTet r₃ :=
by
  intro r₂ r₃ r_mid N_out V_mid pos_V topTris ridgeChain
    hr₂_pos hr₂_lt_r₃ hr₃_lt_mid hmid_lt_one hSeam
  dsimp only

  
  let minOther : Fin 4 → Fin 4 → Fin 4 := fun lo hi =>
    if lo ≠ 0 ∧ hi ≠ 0 then 0 else if lo ≠ 1 ∧ hi ≠ 1 then 1 else 2
  let maxOther : Fin 4 → Fin 4 → Fin 4 := fun lo hi =>
    if lo ≠ 3 ∧ hi ≠ 3 then 3 else if lo ≠ 2 ∧ hi ≠ 2 then 2 else 1
  let compRidge : Fin 4 → Fin 4 → Fin 4 × Fin 4 := fun i m => (minOther i m, maxOther i m)

  have hOther3_props : ∀ i : Fin 4,
      let o := egbOther3 i
      o.1 ≠ i ∧ o.2.1 ≠ i ∧ o.2.2 ≠ i ∧
      o.1 ≠ o.2.1 ∧ o.2.1 ≠ o.2.2 ∧ o.1 ≠ o.2.2 ∧
      ∀ m : Fin 4, m = i ∨ m = o.1 ∨ m = o.2.1 ∨ m = o.2.2 := by
    intro i; fin_cases i <;> decide

  have hRidgePairs_iff : ∀ i lo hi : Fin 4,
      (lo, hi) ∈ egbRidgePairs i ↔ lo < hi ∧ lo ≠ i ∧ hi ≠ i := by
    intro i lo hi; fin_cases i <;> fin_cases lo <;> fin_cases hi <;> decide

  have hCompRidge_props : ∀ i m : Fin 4, i ≠ m →
      let lo := (compRidge i m).1
      let hi := (compRidge i m).2
      lo < hi ∧ compRidge m i = (lo, hi) ∧
      lo ≠ i ∧ hi ≠ i ∧ lo ≠ m ∧ hi ≠ m ∧
      ∀ k : Fin 4, k = i ∨ k = m ∨ k = lo ∨ k = hi := by
    intro i m
    fin_cases i <;> fin_cases m <;> decide

  have hLatActiveIdx : ∀ i lo hi : Fin 4,
      (lo, hi) ∈ egbRidgePairs i →
      let o := egbOther3 i
      ∃ m_star : Fin 4,
        (m_star = o.1 ∨ m_star = o.2.1 ∨ m_star = o.2.2) ∧
        m_star ≠ i ∧ m_star ≠ lo ∧ m_star ≠ hi := by
    intro i lo hi
    fin_cases i <;> fin_cases lo <;> fin_cases hi <;> decide

  have hCornerSplit4 : ∀ i m_star lo' hi' : Fin 4,
      i ≠ m_star →
      (lo', hi') ∈ egbRidgePairs i →
      (lo', hi') ≠ compRidge i m_star →
      ∃ m' k_star : Fin 4,
        m' ≠ i ∧ m' ≠ lo' ∧ m' ≠ hi' ∧
        k_star ≠ i ∧ k_star ≠ m_star ∧ k_star ≠ m' ∧
        (k_star = (compRidge i m_star).1 ∨ k_star = (compRidge i m_star).2) ∧
        (∀ m : Fin 4, m = i ∨ m = m_star ∨ m = m' ∨ m = k_star) := by
    intro i m_star lo' hi'
    fin_cases i <;> fin_cases m_star <;> fin_cases lo' <;> fin_cases hi' <;> decide

  classical

  
  have hr₃_pos : 0 < r₃ := lt_trans hr₂_pos hr₂_lt_r₃
  have hmid_pos : 0 < r_mid := lt_trans hr₃_pos hr₃_lt_mid
  have hr₃_lt_one : r₃ < 1 := lt_trans hr₃_lt_mid hmid_lt_one
  have hdiff_pos : 0 < r_mid - r₃ := sub_pos.mpr hr₃_lt_mid
  have hsum_pos : 0 < r₃ + r_mid := add_pos hr₃_pos hmid_pos

  rcases hSeam with ⟨hInj_V, _hV_bdry, _hV_corners, hTop_spec, hTop_inj, hRidge_spec⟩

  let pos_G := omfgGraftPos r₂ r₃ r_mid pos_V
  let graftMap := Fintype.linearCombination ℝ pos_G
  let frustAll := egbFrustAllTets r₂ r₃ r_mid pos_V topTris ridgeChain
  let frustCarrier : Set (Fin (N_out + 12) → ℝ) := {w |
    ∃ t ∈ frustAll, w ∈ zhSimplexCarrier (N_out + 12) (zhTetFinset t)}

  
  have hBary_sum4 : ∀ u : R3, ∑ m : Fin 4, fc1sbStdBary u m = 1 := by
    intro u
    simp [Fin.sum_univ_four, fc1sbStdBary]
    ring

  have hBary_ext : ∀ {u₁ u₂ : R3}, (∀ m : Fin 4, fc1sbStdBary u₁ m = fc1sbStdBary u₂ m) → u₁ = u₂ := by
    intro u₁ u₂ h
    ext c
    fin_cases c
    · exact h 1
    · exact h 2
    · exact h 3

  have hBary_add_smul : ∀ (a b : ℝ) (u v : R3) (m : Fin 4),
      a + b = 1 →
      fc1sbStdBary (a • u + b • v) m = a * fc1sbStdBary u m + b * fc1sbStdBary v m := by
    intro a b u v m hab
    fin_cases m <;> simp [fc1sbStdBary, PiLp.add_apply, PiLp.smul_apply]
    linear_combination -1 * hab

  have hBary_comb3 : ∀ (a₀ a₁ a₂ : ℝ) (u₀ u₁ u₂ : R3) (m : Fin 4),
      a₀ + a₁ + a₂ = 1 →
      fc1sbStdBary (a₀ • u₀ + a₁ • u₁ + a₂ • u₂) m =
        a₀ * fc1sbStdBary u₀ m + a₁ * fc1sbStdBary u₁ m + a₂ * fc1sbStdBary u₂ m := by
    intro a₀ a₁ a₂ u₀ u₁ u₂ m hsum
    fin_cases m <;> simp [fc1sbStdBary, PiLp.add_apply, PiLp.smul_apply]
    linear_combination -1 * hsum

  have hGraftBarySum : ∀ (w : Fin (N_out + 12) → ℝ) (m : Fin 4),
      (∑ v : Fin (N_out + 12), w v = 1) →
      fc1sbStdBary (graftMap w) m = ∑ v : Fin (N_out + 12), w v * fc1sbStdBary (pos_G v) m := by
    intro w m hw1
    have hLinBary : ∀ u : R3,
        fc1sbStdBary u m =
          (if m = 0 then (1 : ℝ) else 0) +
          (if m = 0 then -1 else if m = 1 then 1 else 0) * u 0 +
          (if m = 0 then -1 else if m = 2 then 1 else 0) * u 1 +
          (if m = 0 then -1 else if m = 3 then 1 else 0) * u 2 := by
      intro u; fin_cases m <;> simp [fc1sbStdBary] <;> ring
    have hCoord : ∀ c : Fin 3, (graftMap w) c = ∑ v : Fin (N_out + 12), w v * (pos_G v c) := by
      intro c; simp [graftMap, Fintype.linearCombination_apply]
    rw [hLinBary (graftMap w), hCoord 0, hCoord 1, hCoord 2]
    have hTerm : ∀ v : Fin (N_out + 12),
        w v * fc1sbStdBary (pos_G v) m =
          w v * (if m = 0 then (1 : ℝ) else 0) +
          (if m = 0 then -1 else if m = 1 then 1 else 0) * (w v * pos_G v 0) +
          (if m = 0 then -1 else if m = 2 then 1 else 0) * (w v * pos_G v 1) +
          (if m = 0 then -1 else if m = 3 then 1 else 0) * (w v * pos_G v 2) := by
      intro v; rw [hLinBary (pos_G v)]; ring
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hw1]
    ring

  have hPosG_cast : ∀ u : Fin N_out, pos_G (Fin.castAdd 12 u) = pos_V u := by
    intro u
    have h0 : (Fin.castAdd 12 u).val < N_out := u.isLt
    dsimp only [pos_G, omfgGraftPos]
    simp only [h0, ↓reduceDIte]
    rfl

  have hPosG_cent : ∀ i : Fin 4, pos_G (omfgCentVert N_out i) = omfgFrustCent r₃ r_mid i := by
    intro i
    have hn0 : ¬ (omfgCentVert N_out i).val < N_out := by dsimp [omfgCentVert]; omega
    have hh4 : (omfgCentVert N_out i).val < N_out + 4 := by dsimp [omfgCentVert]; omega
    have hidx : (⟨(omfgCentVert N_out i).val - N_out, by omega⟩ : Fin 4) = i := by
      ext; dsimp [omfgCentVert]; omega
    dsimp only [pos_G, omfgGraftPos]
    simp only [hn0, hh4, ↓reduceDIte, hidx]

  have hPosG_vr3 : ∀ k : Fin 4, pos_G (omfgVr3Vert N_out k) = wtHomTetVert r₃ k := by
    intro k
    have hn0 : ¬ (omfgVr3Vert N_out k).val < N_out := by dsimp [omfgVr3Vert]; omega
    have hn4 : ¬ (omfgVr3Vert N_out k).val < N_out + 4 := by dsimp [omfgVr3Vert]; omega
    have hh8 : (omfgVr3Vert N_out k).val < N_out + 8 := by dsimp [omfgVr3Vert]; omega
    have hidx : (⟨(omfgVr3Vert N_out k).val - (N_out + 4), by omega⟩ : Fin 4) = k := by
      ext; dsimp [omfgVr3Vert]; omega
    dsimp only [pos_G, omfgGraftPos]
    simp only [hn0, hn4, hh8, ↓reduceDIte, hidx]

  have hHomVert_bary : ∀ (α : ℝ) (k m : Fin 4),
      fc1sbStdBary (wtHomTetVert α k) m = (1 - α) / 4 + (if m = k then α else 0) := by
    intro α k m
    fin_cases k <;> fin_cases m <;>
      simp [wtHomTetVert, wtBary3, fc1sbStdBary, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;> ring

  have hCent_bary : ∀ (i m : Fin 4),
      fc1sbStdBary (omfgFrustCent r₃ r_mid i) m =
        if m = i then (2 - r₃ - r_mid) / 8 else (6 + r₃ + r_mid) / 24 := by
    intro i m
    fin_cases i <;> fin_cases m <;>
      simp [omfgFrustCent, stpUnlam, fc1sbStdBary, BraidClosure.mkR3] <;> ring

  have hClosedHom_bary : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ u : R3,
      u ∈ wtClosedHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 ≤ fc1sbStdBary u m := by
    intro α hα0 _ u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ m
      have hu0 : ((1 - α) • wtBary3 + α • v) 0 = (1 - α) * (1 / 4) + α * v 0 := by
        simp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
      have hu1 : ((1 - α) • wtBary3 + α • v) 1 = (1 - α) * (1 / 4) + α * v 1 := by
        simp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
      have hu2 : ((1 - α) • wtBary3 + α • v) 2 = (1 - α) * (1 / 4) + α * v 2 := by
        simp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
      fin_cases m <;> (simp [fc1sbStdBary, hu0, hu1, hu2]; nlinarith)
    · intro hle
      have h0 : (1 - α) / 4 ≤ 1 - u 0 - u 1 - u 2 := by simpa [fc1sbStdBary] using hle 0
      have h1 : (1 - α) / 4 ≤ u 0 := by simpa [fc1sbStdBary] using hle 1
      have h2 : (1 - α) / 4 ≤ u 1 := by simpa [fc1sbStdBary] using hle 2
      have h3 : (1 - α) / 4 ≤ u 2 := by simpa [fc1sbStdBary] using hle 3
      have hα_ne : α ≠ 0 := ne_of_gt hα0
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α) ((u 1 - (1 - α) / 4) / α) ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ?_, ?_⟩
      · refine ⟨div_nonneg (by linarith) (le_of_lt hα0),
          div_nonneg (by linarith) (le_of_lt hα0),
          div_nonneg (by linarith) (le_of_lt hα0), ?_⟩
        have hmk : v 0 + v 1 + v 2 =
            (u 0 - (1 - α) / 4) / α + (u 1 - (1 - α) / 4) / α + (u 2 - (1 - α) / 4) / α := by
          simp [v, BraidClosure.mkR3]
        change v 0 + v 1 + v 2 ≤ 1
        rw [hmk, ← add_div, ← add_div, div_le_one hα0]
        linarith
      · ext c
        fin_cases c <;>
          simp [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;>
          (field_simp [hα_ne]; ring)

  have hOpenHom_bary : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ u : R3,
      u ∈ wtOpenHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 < fc1sbStdBary u m := by
    intro α hα0 _ u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ m
      have hu0 : ((1 - α) • wtBary3 + α • v) 0 = (1 - α) * (1 / 4) + α * v 0 := by
        simp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
      have hu1 : ((1 - α) • wtBary3 + α • v) 1 = (1 - α) * (1 / 4) + α * v 1 := by
        simp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
      have hu2 : ((1 - α) • wtBary3 + α • v) 2 = (1 - α) * (1 / 4) + α * v 2 := by
        simp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
      fin_cases m <;> (simp [fc1sbStdBary, hu0, hu1, hu2]; nlinarith)
    · intro hlt
      have h0 : (1 - α) / 4 < 1 - u 0 - u 1 - u 2 := by simpa [fc1sbStdBary] using hlt 0
      have h1 : (1 - α) / 4 < u 0 := by simpa [fc1sbStdBary] using hlt 1
      have h2 : (1 - α) / 4 < u 1 := by simpa [fc1sbStdBary] using hlt 2
      have h3 : (1 - α) / 4 < u 2 := by simpa [fc1sbStdBary] using hlt 3
      have hα_ne : α ≠ 0 := ne_of_gt hα0
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α) ((u 1 - (1 - α) / 4) / α) ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ?_, ?_⟩
      · refine ⟨div_pos (by linarith) hα0, div_pos (by linarith) hα0,
          div_pos (by linarith) hα0, ?_⟩
        have hmk : v 0 + v 1 + v 2 =
            (u 0 - (1 - α) / 4) / α + (u 1 - (1 - α) / 4) / α + (u 2 - (1 - α) / 4) / α := by
          simp [v, BraidClosure.mkR3]
        change v 0 + v 1 + v 2 < 1
        rw [hmk, ← add_div, ← add_div, div_lt_one hα0]
        linarith
      · ext c
        fin_cases c <;>
          simp [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;>
          (field_simp [hα_ne]; ring)

  
  have hCast_ne_vr3 : ∀ (u : Fin N_out) (k : Fin 4),
      Fin.castAdd 12 u ≠ omfgVr3Vert N_out k := by
    intro u k h
    have hv := congrArg Fin.val h
    dsimp [Fin.castAdd, omfgVr3Vert] at hv
    have := u.isLt; omega

  have hInj_vr3 : Function.Injective (omfgVr3Vert N_out) := by
    intro k₁ k₂ h
    have hv := congrArg Fin.val h
    dsimp [omfgVr3Vert] at hv
    exact Fin.ext (by omega)

  have hSingle_sum : ∀ v : Fin (N_out + 12),
      ∑ x : Fin (N_out + 12), (Pi.single v (1 : ℝ) : Fin (N_out + 12) → ℝ) x = 1 :=
    fun v => Fintype.sum_pi_single' v (1 : ℝ)

  have hGraft_single : ∀ v : Fin (N_out + 12), graftMap (Pi.single v (1 : ℝ)) = pos_G v := by
    intro v
    simp [graftMap, Fintype.linearCombination_apply_single]

  have hTri3_build : ∀ (v₀ v₁ v₂ : Fin (N_out + 12)) (a₀ a₁ a₂ : ℝ),
      0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a₂ → a₀ + a₁ + a₂ = 1 →
      (a₀ • Pi.single v₀ (1 : ℝ) + a₁ • Pi.single v₁ 1 + a₂ • Pi.single v₂ 1) ∈
        zhSimplexCarrier (N_out + 12) {v₀, v₁, v₂} ∧
      graftMap (a₀ • Pi.single v₀ (1 : ℝ) + a₁ • Pi.single v₁ 1 + a₂ • Pi.single v₂ 1) =
        a₀ • pos_G v₀ + a₁ • pos_G v₁ + a₂ • pos_G v₂ := by
    intro v₀ v₁ v₂ a₀ a₁ a₂ ha₀ ha₁ ha₂ hsum
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h0 : 0 ≤ (Pi.single v₀ (1 : ℝ) : Fin (N_out + 12) → ℝ) x := by
        by_cases hx : x = v₀ <;> simp [hx]
      have h1 : 0 ≤ (Pi.single v₁ (1 : ℝ) : Fin (N_out + 12) → ℝ) x := by
        by_cases hx : x = v₁ <;> simp [hx]
      have h2 : 0 ≤ (Pi.single v₂ (1 : ℝ) : Fin (N_out + 12) → ℝ) x := by
        by_cases hx : x = v₂ <;> simp [hx]
      exact add_nonneg (add_nonneg (mul_nonneg ha₀ h0) (mul_nonneg ha₁ h1)) (mul_nonneg ha₂ h2)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSingle_sum, mul_one, hsum]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rcases hx with ⟨hne0, hne1, hne2⟩
      simp [Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    · simp only [map_add, map_smul, hGraft_single]

  have hTri3_decomp : ∀ {v₀ v₁ v₂ : Fin (N_out + 12)} {w : Fin (N_out + 12) → ℝ},
      v₀ ≠ v₁ → v₁ ≠ v₂ → v₀ ≠ v₂ →
      w ∈ zhSimplexCarrier (N_out + 12) {v₀, v₁, v₂} →
      0 ≤ w v₀ ∧ 0 ≤ w v₁ ∧ 0 ≤ w v₂ ∧
      w v₀ + w v₁ + w v₂ = 1 ∧
      w = w v₀ • Pi.single v₀ (1 : ℝ) + w v₁ • Pi.single v₁ 1 + w v₂ • Pi.single v₂ 1 ∧
      graftMap w = w v₀ • pos_G v₀ + w v₁ • pos_G v₁ + w v₂ • pos_G v₂ := by
    intro v₀ v₁ v₂ w h01 h12 h02 ⟨hw_nn, hw_sum, hw_supp⟩
    have hw_eq : w = w v₀ • Pi.single v₀ (1 : ℝ) + w v₁ • Pi.single v₁ 1 + w v₂ • Pi.single v₂ 1 := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hx0 : x = v₀
      · subst hx0
        simp [Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02]
      · by_cases hx1 : x = v₁
        · subst hx1
          simp [Pi.single_eq_of_ne hx0, Pi.single_eq_same, Pi.single_eq_of_ne h12]
        · by_cases hx2 : x = v₂
          · subst hx2
            simp [Pi.single_eq_of_ne hx0, Pi.single_eq_of_ne hx1, Pi.single_eq_same]
          · have hnot : x ∉ ({v₀, v₁, v₂} : Finset (Fin (N_out + 12))) := by
              simp [hx0, hx1, hx2]
            rw [hw_supp x hnot]
            simp [Pi.single_eq_of_ne hx0, Pi.single_eq_of_ne hx1, Pi.single_eq_of_ne hx2]
    have hw_s3 : w v₀ + w v₁ + w v₂ = 1 := by
      have h1 := hw_sum
      conv_lhs at h1 => rw [hw_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSingle_sum, mul_one] at h1
      exact h1
    have hgm : graftMap w = w v₀ • pos_G v₀ + w v₁ • pos_G v₁ + w v₂ • pos_G v₂ := by
      conv_lhs => rw [hw_eq]
      simp only [map_add, map_smul, hGraft_single]
    exact ⟨hw_nn v₀, hw_nn v₁, hw_nn v₂, hw_s3, hw_eq, hgm⟩

  
  have hRidge_vert_bary : ∀ {lo hi : Fin 4}, lo < hi → ∀ {u : Fin N_out},
      u ∈ ridgeChain lo hi →
      u ∈ V_mid ∧
      ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        (∀ m : Fin 4, m ≠ lo → m ≠ hi → fc1sbStdBary (pos_V u) m = (1 - r_mid) / 4) ∧
        fc1sbStdBary (pos_V u) hi = (1 - r_mid) / 4 + θ * r_mid ∧
        fc1sbStdBary (pos_V u) lo = (1 - r_mid) / 4 + (1 - θ) * r_mid := by
    intro lo hi hlt u hu
    have hspec := hRidge_spec lo hi hlt
    rcases (hspec.2.2.1 u).mp hu with ⟨hu_V, hu_seg⟩
    rw [segment_eq_image] at hu_seg
    rcases hu_seg with ⟨θ, hθ, hpos_eq⟩
    have hne : lo ≠ hi := ne_of_lt hlt
    refine ⟨hu_V, θ, hθ, ?_, ?_, ?_⟩
    · intro m hmlo hmhi
      rw [← hpos_eq, hBary_add_smul (1 - θ) θ _ _ m (by ring),
        hHomVert_bary r_mid lo m, hHomVert_bary r_mid hi m,
        if_neg hmlo, if_neg hmhi]
      ring
    · rw [← hpos_eq, hBary_add_smul (1 - θ) θ _ _ hi (by ring),
        hHomVert_bary r_mid lo hi, hHomVert_bary r_mid hi hi,
        if_neg hne.symm, if_pos rfl]
      ring
    · rw [← hpos_eq, hBary_add_smul (1 - θ) θ _ _ lo (by ring),
        hHomVert_bary r_mid lo lo, hHomVert_bary r_mid hi lo,
        if_pos rfl, if_neg hne]
      ring

  
  let sectorFrust : Fin 4 → Set R3 := fun i =>
    {u : R3 | (1 - r_mid) / 4 ≤ fc1sbStdBary u i ∧
      fc1sbStdBary u i ≤ (1 - r₃) / 4 ∧
      ∀ m : Fin 4, fc1sbStdBary u i ≤ fc1sbStdBary u m}

  let trapSet : Fin 4 → Fin 4 → Set R3 := fun lo hi =>
    {q : R3 | ∃ lam : ℝ, (1 - r_mid) / 4 ≤ lam ∧ lam ≤ (1 - r₃) / 4 ∧
      lam ≤ fc1sbStdBary q lo ∧ lam ≤ fc1sbStdBary q hi ∧
      ∀ m : Fin 4, m ≠ lo → m ≠ hi → fc1sbStdBary q m = lam}

  let gBot : Fin 4 → R3 → ℝ := fun i u =>
    8 * (fc1sbStdBary u i - (2 - r₃ - r_mid) / 8) / (r_mid - r₃)
  let gTop : Fin 4 → R3 → ℝ := fun i u =>
    8 * ((2 - r₃ - r_mid) / 8 - fc1sbStdBary u i) / (r_mid - r₃)
  let gLat : Fin 4 → Fin 4 → R3 → ℝ := fun i m u =>
    1 - 6 * (fc1sbStdBary u m - fc1sbStdBary u i) / (r₃ + r_mid)
  let frustGauge : Fin 4 → R3 → ℝ := fun i u =>
    let o := egbOther3 i
    max (max (gBot i u) (gTop i u))
        (max (gLat i o.1 u) (max (gLat i o.2.1 u) (gLat i o.2.2 u)))

  let trapFanFinsets : Fin 4 → Fin 4 → List (Finset (Fin (N_out + 12))) := fun lo hi =>
    let ch := ridgeChain lo hi
    if hch : 2 ≤ ch.length then
      ((List.finRange (ch.length - 1)).map (fun s =>
        ({omfgVr3Vert N_out lo,
          Fin.castAdd 12 (ch[s.val]'(Nat.lt_of_lt_of_le s.isLt (Nat.sub_le _ _))),
          Fin.castAdd 12 (ch[s.val + 1]'(Nat.add_lt_of_lt_sub s.isLt))} : Finset (Fin (N_out + 12))))) ++
      [({omfgVr3Vert N_out lo,
         Fin.castAdd 12 (ch[ch.length - 1]'(Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hch)
           Nat.zero_lt_one)),
         omfgVr3Vert N_out hi} : Finset (Fin (N_out + 12)))]
    else
      []

  let trapCarrier : Fin 4 → Fin 4 → Set (Fin (N_out + 12) → ℝ) := fun lo hi =>
    {w | ∃ f ∈ trapFanFinsets lo hi, w ∈ zhSimplexCarrier (N_out + 12) f}

  let botFinset : Fin 4 → Finset (Fin (N_out + 12)) := fun i =>
    let o := egbOther3 i
    {omfgVr3Vert N_out o.1, omfgVr3Vert N_out o.2.1, omfgVr3Vert N_out o.2.2}

  let topTriFinset3 : (Fin N_out × Fin N_out × Fin N_out) → Finset (Fin (N_out + 12)) := fun τ =>
    {Fin.castAdd 12 τ.1, Fin.castAdd 12 τ.2.1, Fin.castAdd 12 τ.2.2}

  let sectorBdryFinsets : Fin 4 → List (Finset (Fin (N_out + 12))) := fun i =>
    [botFinset i] ++ (topTris i).map topTriFinset3 ++
      (egbRidgePairs i).flatMap (fun p => trapFanFinsets p.1 p.2)

  let sectorBdryCarrier : Fin 4 → Set (Fin (N_out + 12) → ℝ) := fun i =>
    {w | ∃ f ∈ sectorBdryFinsets i, w ∈ zhSimplexCarrier (N_out + 12) f}

  let sectorCarrier : Fin 4 → Set (Fin (N_out + 12) → ℝ) := fun i =>
    {w | ∃ t ∈ egbFrustTets r₂ r₃ r_mid pos_V topTris ridgeChain i,
      w ∈ zhSimplexCarrier (N_out + 12) (zhTetFinset t)}

  have hFrustCarrier_iff : ∀ w : Fin (N_out + 12) → ℝ,
      w ∈ frustCarrier ↔ ∃ i : Fin 4, w ∈ sectorCarrier i := by
    intro w
    simp only [frustCarrier, sectorCarrier, frustAll, egbFrustAllTets, Set.mem_setOf_eq,
      List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨fun ⟨t, ⟨i, ht⟩, hw⟩ => ⟨i, t, ht, hw⟩, fun ⟨i, t, ht, hw⟩ => ⟨t, ⟨i, ht⟩, hw⟩⟩

  have hOrientFinset : ∀ (a b c d : Fin (N_out + 12)),
      zhTetFinset (egbOrientPos pos_G a b c d) = insert a ({b, c, d} : Finset (Fin (N_out + 12))) := by
    intro a b c d
    unfold egbOrientPos
    split_ifs
    · ext x; simp [zhTetFinset]
    · ext x; simp [zhTetFinset]; tauto

  have hSectorTetFinset_iff : ∀ (i : Fin 4) (S : Finset (Fin (N_out + 12))),
      (∃ t ∈ egbFrustTets r₂ r₃ r_mid pos_V topTris ridgeChain i, zhTetFinset t = S) ↔
      (∃ f ∈ sectorBdryFinsets i, insert (omfgCentVert N_out i) f = S) := by
    intro i S
    dsimp only [egbFrustTets, sectorBdryFinsets, egbBotTet, egbTopTets, botFinset, topTriFinset3]
    simp only [List.append_assoc, List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap]
    constructor
    · rintro ⟨t, rfl | ⟨τ, hτ, rfl⟩ | ⟨⟨lo, hi⟩, hp, ht_lat⟩, rfl⟩
      · exact ⟨_, Or.inl rfl, (hOrientFinset _ _ _ _).symm⟩
      · exact ⟨_, Or.inr (Or.inl ⟨τ, hτ, rfl⟩), (hOrientFinset _ _ _ _).symm⟩
      · dsimp only [egbLatPairTets] at ht_lat
        split_ifs at ht_lat with hch
        · simp only [List.mem_append, List.mem_map, List.mem_singleton] at ht_lat
          rcases ht_lat with ⟨s, hs, rfl⟩ | rfl
          · refine ⟨_, Or.inr (Or.inr ⟨(lo, hi), hp, ?_⟩), (hOrientFinset _ _ _ _).symm⟩
            dsimp only [trapFanFinsets]; rw [dif_pos hch]
            exact List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
          · refine ⟨_, Or.inr (Or.inr ⟨(lo, hi), hp, ?_⟩), (hOrientFinset _ _ _ _).symm⟩
            dsimp only [trapFanFinsets]; rw [dif_pos hch]
            exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        · cases ht_lat
    · rintro ⟨f, rfl | ⟨τ, hτ, rfl⟩ | ⟨⟨lo, hi⟩, hp, hf_lat⟩, rfl⟩
      · exact ⟨_, Or.inl rfl, hOrientFinset _ _ _ _⟩
      · exact ⟨_, Or.inr (Or.inl ⟨τ, hτ, rfl⟩), hOrientFinset _ _ _ _⟩
      · dsimp only [trapFanFinsets] at hf_lat
        split_ifs at hf_lat with hch
        · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hf_lat
          rcases hf_lat with ⟨s, hs, rfl⟩ | rfl
          · refine ⟨_, Or.inr (Or.inr ⟨(lo, hi), hp, ?_⟩), hOrientFinset _ _ _ _⟩
            dsimp only [egbLatPairTets]; rw [dif_pos hch]
            exact List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
          · refine ⟨_, Or.inr (Or.inr ⟨(lo, hi), hp, ?_⟩), hOrientFinset _ _ _ _⟩
            dsimp only [egbLatPairTets]; rw [dif_pos hch]
            exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        · cases hf_lat

  have hBdryVert_class : ∀ (i : Fin 4) {f : Finset (Fin (N_out + 12))},
      f ∈ sectorBdryFinsets i → ∀ {v : Fin (N_out + 12)}, v ∈ f →
      (∃ k : Fin 4, k ≠ i ∧ v = omfgVr3Vert N_out k) ∨
      (∃ u ∈ V_mid, v = Fin.castAdd 12 u ∧ pos_V u ∈ omfgHomFace r_mid i) := by
    intro i f hf v hv
    dsimp only [sectorBdryFinsets] at hf
    simp only [List.append_assoc, List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap] at hf
    rcases hf with rfl | ⟨τ, hτ, rfl⟩ | ⟨⟨lo, hi⟩, hp, hf_lat⟩
    · have ho := hOther3_props i
      dsimp only [botFinset] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl ⟨(egbOther3 i).1, ho.1, rfl⟩
      · exact Or.inl ⟨(egbOther3 i).2.1, ho.2.1, rfl⟩
      · exact Or.inl ⟨(egbOther3 i).2.2, ho.2.2.1, rfl⟩
    · have hτ_spec := (hTop_spec i).2.2.1 τ hτ
      dsimp only [topTriFinset3] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · have hm : τ.1 ∈ pbtcTriFinset τ := by simp [pbtcTriFinset]
        exact Or.inr ⟨τ.1, hτ_spec.2.1 hm, rfl, hτ_spec.2.2 τ.1 hm⟩
      · have hm : τ.2.1 ∈ pbtcTriFinset τ := by simp [pbtcTriFinset]
        exact Or.inr ⟨τ.2.1, hτ_spec.2.1 hm, rfl, hτ_spec.2.2 τ.2.1 hm⟩
      · have hm : τ.2.2 ∈ pbtcTriFinset τ := by simp [pbtcTriFinset]
        exact Or.inr ⟨τ.2.2, hτ_spec.2.1 hm, rfl, hτ_spec.2.2 τ.2.2 hm⟩
    · rcases (hRidgePairs_iff i lo hi).mp hp with ⟨hlt, hlo_ne, hhi_ne⟩
      dsimp only [trapFanFinsets] at hf_lat
      split_ifs at hf_lat with hch
      · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hf_lat
        have hChainHom : ∀ u ∈ ridgeChain lo hi, u ∈ V_mid ∧ pos_V u ∈ omfgHomFace r_mid i := by
          intro u hu
          obtain ⟨hu_V, θ, hθ, h_other, h_hi, h_lo⟩ := hRidge_vert_bary hlt hu
          refine ⟨hu_V, ⟨?_, h_other i hlo_ne.symm hhi_ne.symm⟩⟩
          intro m
          by_cases hmlo : m = lo
          · subst hmlo; rw [h_lo]; nlinarith [hθ.2]
          · by_cases hmhi : m = hi
            · subst hmhi; rw [h_hi]; nlinarith [hθ.1]
            · rw [h_other m hmlo hmhi]
        rcases hf_lat with ⟨s, _, rfl⟩ | rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inl ⟨lo, hlo_ne, rfl⟩
          · obtain ⟨hV, hF⟩ := hChainHom _ (List.getElem_mem _)
            exact Or.inr ⟨_, hV, rfl, hF⟩
          · obtain ⟨hV, hF⟩ := hChainHom _ (List.getElem_mem _)
            exact Or.inr ⟨_, hV, rfl, hF⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inl ⟨lo, hlo_ne, rfl⟩
          · obtain ⟨hV, hF⟩ := hChainHom _ (List.getElem_mem _)
            exact Or.inr ⟨_, hV, rfl, hF⟩
          · exact Or.inl ⟨hi, hhi_ne, rfl⟩
      · cases hf_lat

  have hCent_not_in_bdry : ∀ (i j : Fin 4) {f : Finset (Fin (N_out + 12))},
      f ∈ sectorBdryFinsets i → omfgCentVert N_out j ∉ f := by
    intro i j f hf hmem
    rcases hBdryVert_class i hf hmem with ⟨k, _, heq⟩ | ⟨u, _, heq, _⟩
    · have hv := congrArg Fin.val heq
      dsimp [omfgCentVert, omfgVr3Vert] at hv
      have := j.isLt; omega
    · have hv := congrArg Fin.val heq
      dsimp [omfgCentVert, Fin.castAdd] at hv
      omega

  
  
  
  have hTrapBij : ∀ lo hi : Fin 4, lo < hi →
      Set.InjOn graftMap (trapCarrier lo hi) ∧
      graftMap '' (trapCarrier lo hi) = trapSet lo hi := by
    intro lo hi hlt
    have hne : lo ≠ hi := ne_of_lt hlt
    obtain ⟨hi12_lt, _, hi1_ne_lo, hi2_ne_lo, hi1_ne_hi, hi2_ne_hi, hFour⟩ :=
      hCompRidge_props lo hi hne
    let i₁ : Fin 4 := (compRidge lo hi).1
    let i₂ : Fin 4 := (compRidge lo hi).2
    have hi12_ne : i₁ ≠ i₂ := ne_of_lt hi12_lt
    let Δ : ℝ := (r_mid - r₃) / 4
    have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
    let xCoord : R3 → ℝ := fun q => fc1sbStdBary q i₁ - (1 - r_mid) / 4
    let yCoord : R3 → ℝ := fun q => fc1sbStdBary q hi - fc1sbStdBary q i₁
    let σCoord : R3 → ℝ := fun q => xCoord q / Δ

    have hSum4_perm : ∀ q : R3,
        fc1sbStdBary q lo + fc1sbStdBary q hi + fc1sbStdBary q i₁ + fc1sbStdBary q i₂ = 1 := by
      intro q
      have hs := hBary_sum4 q
      have hset : ({lo, hi, i₁, i₂} : Finset (Fin 4)) = Finset.univ := by
        ext m; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
        exact hFour m
      rw [← hset] at hs
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne, hi1_ne_lo.symm, hi2_ne_lo.symm⟩),
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hi1_ne_hi.symm, hi2_ne_hi.symm⟩),
          Finset.sum_insert (by simp only [Finset.mem_singleton]; exact hi12_ne),
          Finset.sum_singleton] at hs
      linarith

    have hTrapChar : ∀ q : R3,
        q ∈ trapSet lo hi ↔
          fc1sbStdBary q i₂ = fc1sbStdBary q i₁ ∧
          0 ≤ xCoord q ∧ xCoord q ≤ Δ ∧
          0 ≤ yCoord q ∧ 4 * xCoord q + yCoord q ≤ r_mid := by
      intro q
      constructor
      · rintro ⟨lam, hlam_lo, hlam_hi, hq_lo, hq_hi, h_other⟩
        have h1 : fc1sbStdBary q i₁ = lam := h_other i₁ hi1_ne_lo hi1_ne_hi
        have h2 : fc1sbStdBary q i₂ = lam := h_other i₂ hi2_ne_lo hi2_ne_hi
        have hs := hSum4_perm q
        refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
        · dsimp [xCoord]; linarith
        · dsimp [xCoord, Δ]; linarith
        · dsimp [yCoord]; linarith
        · dsimp [xCoord, yCoord]; linarith
      · rintro ⟨h12, hx0, hxΔ, hy0, h4xy⟩
        refine ⟨fc1sbStdBary q i₁, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp [xCoord] at hx0; linarith
        · dsimp [xCoord, Δ] at hxΔ; linarith
        · have hs := hSum4_perm q
          dsimp [xCoord, yCoord] at h4xy
          linarith
        · dsimp [yCoord] at hy0; linarith
        · intro m hmlo hmhi
          rcases hFour m with rfl | rfl | rfl | rfl
          · exact False.elim (hmlo rfl)
          · exact False.elim (hmhi rfl)
          · rfl
          · exact h12

    have hPlaneExt : ∀ {q₁ q₂ : R3},
        fc1sbStdBary q₁ i₂ = fc1sbStdBary q₁ i₁ →
        fc1sbStdBary q₂ i₂ = fc1sbStdBary q₂ i₁ →
        xCoord q₁ = xCoord q₂ →
        yCoord q₁ = yCoord q₂ →
        q₁ = q₂ := by
      intro q₁ q₂ h1 h2 hx hy
      apply hBary_ext
      intro m
      have hs1 := hSum4_perm q₁
      have hs2 := hSum4_perm q₂
      dsimp [xCoord, yCoord] at hx hy
      rcases hFour m with rfl | rfl | rfl | rfl <;> linarith

    let ch := ridgeChain lo hi
    obtain ⟨hch_len, hch_nodup, hch_mem, hch_first, hch_last, hch_mono, _⟩ := hRidge_spec lo hi hlt
    have hch_len' : 2 ≤ ch.length := hch_len
    let m_len : ℕ := ch.length - 1
    have hm_pos : 1 ≤ m_len := by dsimp [m_len, ch]; omega
    have hch_pos : 0 < ch.length := by dsimp [ch]; omega
    have hm_lt_ch : m_len < ch.length := by dsimp [m_len, ch]; omega

    let ys : ℕ → ℝ := fun k =>
      if hk : k < ch.length then fc1sbStdBary (pos_V (ch[k]'hk)) hi - (1 - r_mid) / 4 else r_mid

    have hys_step : ∀ s : ℕ, s + 1 < ch.length → ys s < ys (s + 1) := by
      intro s hs1
      have hs0 : s < ch.length := Nat.lt_of_succ_lt hs1
      dsimp [ys]
      rw [dif_pos hs0, dif_pos hs1]
      linarith [hch_mono s hs1]

    have hys_strictMono : ∀ {a b : ℕ}, a < b → b < ch.length → ys a < ys b := by
      intro a b hab hb
      induction b with
      | zero => omega
      | succ b ih =>
        have hstep := hys_step b hb
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt_ab | rfl
        · exact lt_trans (ih hlt_ab (Nat.lt_of_succ_lt hb)) hstep
        · exact hstep

    have hys_mono : ∀ {a b : ℕ}, a ≤ b → b < ch.length → ys a ≤ ys b := by
      intro a b hab hb
      rcases lt_or_eq_of_le hab with hlt_ab | rfl
      · exact le_of_lt (hys_strictMono hlt_ab hb)
      · exact le_rfl

    have hys_zero : ys 0 = 0 := by
      dsimp [ys]
      rw [dif_pos hch_pos, hch_first hch_pos, hHomVert_bary r_mid lo hi, if_neg hne.symm]
      ring

    have hys_last : ys m_len = r_mid := by
      dsimp [ys, m_len]
      rw [dif_pos hm_lt_ch, hch_last hm_lt_ch, hHomVert_bary r_mid hi hi, if_pos rfl]
      ring

    have hVert_ch_coords : ∀ (k : ℕ) (hk : k < ch.length),
        let p := pos_G (Fin.castAdd 12 (ch[k]'hk))
        fc1sbStdBary p i₁ = (1 - r_mid) / 4 ∧
        fc1sbStdBary p i₂ = (1 - r_mid) / 4 ∧
        xCoord p = 0 ∧ yCoord p = ys k := by
      intro k hk
      obtain ⟨_, θ, _, h_other, _, _⟩ := hRidge_vert_bary hlt (List.getElem_mem hk)
      have hp : pos_G (Fin.castAdd 12 (ch[k]'hk)) = pos_V (ch[k]'hk) := hPosG_cast _
      have hb1 : fc1sbStdBary (pos_V (ch[k]'hk)) i₁ = (1 - r_mid) / 4 :=
        h_other i₁ hi1_ne_lo hi1_ne_hi
      have hb2 : fc1sbStdBary (pos_V (ch[k]'hk)) i₂ = (1 - r_mid) / 4 :=
        h_other i₂ hi2_ne_lo hi2_ne_hi
      refine ⟨by rw [hp, hb1], by rw [hp, hb2], ?_, ?_⟩
      · dsimp [xCoord]; rw [hp, hb1]; ring
      · dsimp [yCoord, ys]; rw [dif_pos hk, hp, hb1]

    have hVert_lo_coords :
        let p := pos_G (omfgVr3Vert N_out lo)
        fc1sbStdBary p i₁ = (1 - r₃) / 4 ∧
        fc1sbStdBary p i₂ = (1 - r₃) / 4 ∧
        xCoord p = Δ ∧ yCoord p = 0 := by
      have hp := hPosG_vr3 lo
      have hb1 : fc1sbStdBary (wtHomTetVert r₃ lo) i₁ = (1 - r₃) / 4 := by
        rw [hHomVert_bary, if_neg hi1_ne_lo]; ring
      have hb2 : fc1sbStdBary (wtHomTetVert r₃ lo) i₂ = (1 - r₃) / 4 := by
        rw [hHomVert_bary, if_neg hi2_ne_lo]; ring
      have hbhi : fc1sbStdBary (wtHomTetVert r₃ lo) hi = (1 - r₃) / 4 := by
        rw [hHomVert_bary, if_neg hne.symm]; ring
      refine ⟨by rw [hp, hb1], by rw [hp, hb2], ?_, ?_⟩
      · dsimp [xCoord, Δ]; rw [hp, hb1]; ring
      · dsimp [yCoord]; rw [hp, hbhi, hb1]; ring

    have hVert_hi_coords :
        let p := pos_G (omfgVr3Vert N_out hi)
        fc1sbStdBary p i₁ = (1 - r₃) / 4 ∧
        fc1sbStdBary p i₂ = (1 - r₃) / 4 ∧
        xCoord p = Δ ∧ yCoord p = r₃ := by
      have hp := hPosG_vr3 hi
      have hb1 : fc1sbStdBary (wtHomTetVert r₃ hi) i₁ = (1 - r₃) / 4 := by
        rw [hHomVert_bary, if_neg hi1_ne_hi]; ring
      have hb2 : fc1sbStdBary (wtHomTetVert r₃ hi) i₂ = (1 - r₃) / 4 := by
        rw [hHomVert_bary, if_neg hi2_ne_hi]; ring
      have hbhi : fc1sbStdBary (wtHomTetVert r₃ hi) hi = (1 - r₃) / 4 + r₃ := by
        rw [hHomVert_bary, if_pos rfl]
      refine ⟨by rw [hp, hb1], by rw [hp, hb2], ?_, ?_⟩
      · dsimp [xCoord, Δ]; rw [hp, hb1]; ring
      · dsimp [yCoord]; rw [hp, hbhi, hb1]; ring

    have hComb3_xy : ∀ (a₀ a₁ a₂ : ℝ) (v₀ v₁ v₂ : Fin (N_out + 12)),
        a₀ + a₁ + a₂ = 1 →
        fc1sbStdBary (pos_G v₀) i₂ = fc1sbStdBary (pos_G v₀) i₁ →
        fc1sbStdBary (pos_G v₁) i₂ = fc1sbStdBary (pos_G v₁) i₁ →
        fc1sbStdBary (pos_G v₂) i₂ = fc1sbStdBary (pos_G v₂) i₁ →
        let q := a₀ • pos_G v₀ + a₁ • pos_G v₁ + a₂ • pos_G v₂
        fc1sbStdBary q i₂ = fc1sbStdBary q i₁ ∧
        xCoord q = a₀ * xCoord (pos_G v₀) + a₁ * xCoord (pos_G v₁) + a₂ * xCoord (pos_G v₂) ∧
        yCoord q = a₀ * yCoord (pos_G v₀) + a₁ * yCoord (pos_G v₁) + a₂ * yCoord (pos_G v₂) := by
      intro a₀ a₁ a₂ v₀ v₁ v₂ hsum h0 h1 h2
      have hb_i1 := hBary_comb3 a₀ a₁ a₂ (pos_G v₀) (pos_G v₁) (pos_G v₂) i₁ hsum
      have hb_i2 := hBary_comb3 a₀ a₁ a₂ (pos_G v₀) (pos_G v₁) (pos_G v₂) i₂ hsum
      have hb_hi := hBary_comb3 a₀ a₁ a₂ (pos_G v₀) (pos_G v₁) (pos_G v₂) hi hsum
      refine ⟨by rw [hb_i2, hb_i1, h0, h1, h2], ?_, ?_⟩
      · dsimp [xCoord]; rw [hb_i1]; linear_combination ((1 - r_mid) / 4) * hsum
      · dsimp [yCoord]; rw [hb_hi, hb_i1]; ring

    
    let psi_trap : R3 → (Fin (N_out + 12) → ℝ) := fun q =>
      if hbr : yCoord q < (1 - σCoord q) * r_mid then
        if hex : ∃ s : ℕ, s < m_len ∧ yCoord q / (1 - σCoord q) ≤ ys (s + 1) then
          let s := Nat.find hex
          let hs_lt : s < m_len := (Nat.find_spec hex).1
          let α := (yCoord q - (1 - σCoord q) * ys s) / (ys (s + 1) - ys s)
          let β := 1 - σCoord q - α
          σCoord q • (Pi.single (omfgVr3Vert N_out lo) (1 : ℝ) : Fin (N_out + 12) → ℝ) +
            β • (Pi.single (Fin.castAdd 12 (ch[s]'(Nat.lt_of_lt_of_le hs_lt (Nat.sub_le _ _)))) (1 : ℝ) :
              Fin (N_out + 12) → ℝ) +
            α • (Pi.single (Fin.castAdd 12 (ch[s + 1]'(Nat.add_lt_of_lt_sub hs_lt))) (1 : ℝ) :
              Fin (N_out + 12) → ℝ)
        else (0 : Fin (N_out + 12) → ℝ)
      else
        let lam_P := 1 - σCoord q
        let lam_B := (yCoord q - (1 - σCoord q) * r_mid) / r₃
        let lam_A := (r_mid - 4 * xCoord q - yCoord q) / r₃
        lam_A • (Pi.single (omfgVr3Vert N_out lo) (1 : ℝ) : Fin (N_out + 12) → ℝ) +
          lam_P • (Pi.single (Fin.castAdd 12 (ch[m_len]'hm_lt_ch)) (1 : ℝ) : Fin (N_out + 12) → ℝ) +
          lam_B • (Pi.single (omfgVr3Vert N_out hi) (1 : ℝ) : Fin (N_out + 12) → ℝ)

    
    have hPsi_right : ∀ q ∈ trapSet lo hi,
        psi_trap q ∈ trapCarrier lo hi ∧ graftMap (psi_trap q) = q := by
      intro q hq
      rcases (hTrapChar q).mp hq with ⟨hq_12, hx0, hxΔ, hy0, h4xy⟩
      have hσ0 : 0 ≤ σCoord q := div_nonneg hx0 (le_of_lt hΔ_pos)
      have hσ1 : σCoord q ≤ 1 := (div_le_one hΔ_pos).mpr hxΔ
      dsimp only [psi_trap]
      by_cases hbr : yCoord q < (1 - σCoord q) * r_mid
      · rw [dif_pos hbr]
        have h1s_pos : 0 < 1 - σCoord q := by nlinarith
        let yt := yCoord q / (1 - σCoord q)
        have hyt0 : 0 ≤ yt := div_nonneg hy0 (le_of_lt h1s_pos)
        have hyt_lt : yt < r_mid := (div_lt_iff₀ h1s_pos).mpr (by linarith)
        have hex : ∃ s : ℕ, s < m_len ∧ yCoord q / (1 - σCoord q) ≤ ys (s + 1) := by
          refine ⟨m_len - 1, by omega, ?_⟩
          have heq_m : m_len - 1 + 1 = m_len := by omega
          rw [heq_m, hys_last]
          exact le_of_lt hyt_lt
        rw [dif_pos hex]
        let s := Nat.find hex
        have hs_spec : s < m_len ∧ yt ≤ ys (s + 1) := Nat.find_spec hex
        have hs_lt : s < m_len := hs_spec.1
        have hs1_lt_ch : s + 1 < ch.length := Nat.add_lt_of_lt_sub hs_lt
        have hs0_lt_ch : s < ch.length := Nat.lt_of_succ_lt hs1_lt_ch
        have hys_lo : ys s ≤ yt := by
          by_cases hs0 : s = 0
          · rw [hs0, hys_zero]; exact hyt0
          · have hmin := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hs0) Nat.zero_lt_one)
            have hpred_lt : s - 1 < m_len := by omega
            have hpred_succ : s - 1 + 1 = s := by omega
            rw [hpred_succ] at hmin
            have hnot_le : ¬ yt ≤ ys s := fun hle => hmin ⟨hpred_lt, hle⟩
            exact le_of_lt (lt_of_not_ge hnot_le)
        have hy_ge_lo : (1 - σCoord q) * ys s ≤ yCoord q := by
          have h := (le_div_iff₀ h1s_pos).mp hys_lo
          linarith
        have hy_le_hi : yCoord q ≤ (1 - σCoord q) * ys (s + 1) := by
          have h := (div_le_iff₀ h1s_pos).mp hs_spec.2
          linarith
        have hdy_pos : 0 < ys (s + 1) - ys s := sub_pos.mpr (hys_step s hs1_lt_ch)
        have hdy_ne : ys (s + 1) - ys s ≠ 0 := ne_of_gt hdy_pos
        let α := (yCoord q - (1 - σCoord q) * ys s) / (ys (s + 1) - ys s)
        let β := 1 - σCoord q - α
        have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hdy_pos)
        have hβ_eq : β = ((1 - σCoord q) * ys (s + 1) - yCoord q) / (ys (s + 1) - ys s) := by
          dsimp [β, α]; field_simp [hdy_ne]; ring
        have hβ0 : 0 ≤ β := by rw [hβ_eq]; exact div_nonneg (by linarith) (le_of_lt hdy_pos)
        have hsum1 : σCoord q + β + α = 1 := by dsimp [β]; ring
        obtain ⟨hmem_simp, hgm_eq⟩ := hTri3_build
          (omfgVr3Vert N_out lo) (Fin.castAdd 12 (ch[s]'hs0_lt_ch)) (Fin.castAdd 12 (ch[s + 1]'hs1_lt_ch))
          (σCoord q) β α hσ0 hβ0 hα0 hsum1
        refine ⟨⟨_, ?_, hmem_simp⟩, ?_⟩
        · dsimp only [trapFanFinsets, ch]; rw [dif_pos hch_len]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨s, hs_lt⟩, List.mem_finRange _, rfl⟩)
        · change graftMap (σCoord q • Pi.single (omfgVr3Vert N_out lo) (1 : ℝ) +
            β • Pi.single (Fin.castAdd 12 (ch[s]'hs0_lt_ch)) 1 +
            α • Pi.single (Fin.castAdd 12 (ch[s + 1]'hs1_lt_ch)) 1) = q
          rw [hgm_eq]
          obtain ⟨hc0_12, hc0_x, hc0_y⟩ :
              fc1sbStdBary (pos_G (omfgVr3Vert N_out lo)) i₂ = fc1sbStdBary (pos_G (omfgVr3Vert N_out lo)) i₁ ∧
              xCoord (pos_G (omfgVr3Vert N_out lo)) = Δ ∧ yCoord (pos_G (omfgVr3Vert N_out lo)) = 0 :=
            ⟨hVert_lo_coords.2.1.trans hVert_lo_coords.1.symm, hVert_lo_coords.2.2.1, hVert_lo_coords.2.2.2⟩
          have hc1 := hVert_ch_coords s hs0_lt_ch
          have hc2 := hVert_ch_coords (s + 1) hs1_lt_ch
          obtain ⟨hq'_12, hq'_x, hq'_y⟩ := hComb3_xy (σCoord q) β α
            (omfgVr3Vert N_out lo) (Fin.castAdd 12 (ch[s]'hs0_lt_ch)) (Fin.castAdd 12 (ch[s + 1]'hs1_lt_ch))
            hsum1 hc0_12 (hc1.2.1.trans hc1.1.symm) (hc2.2.1.trans hc2.1.symm)
          apply hPlaneExt hq'_12 hq_12
          · rw [hq'_x, hc0_x, hc1.2.2.1, hc2.2.2.1]
            dsimp [σCoord]; field_simp [hΔ_ne]; ring
          · rw [hq'_y, hc0_y, hc1.2.2.2, hc2.2.2.2]
            dsimp [β, α]; field_simp [hdy_ne]; ring
      · rw [dif_neg hbr]
        have hy_ge : (1 - σCoord q) * r_mid ≤ yCoord q := not_lt.mp hbr
        have hr₃_ne : r₃ ≠ 0 := ne_of_gt hr₃_pos
        have hdiff_ne : r_mid - r₃ ≠ 0 := ne_of_gt hdiff_pos
        let lam_P := 1 - σCoord q
        let lam_B := (yCoord q - (1 - σCoord q) * r_mid) / r₃
        let lam_A := (r_mid - 4 * xCoord q - yCoord q) / r₃
        have hP0 : 0 ≤ lam_P := by dsimp [lam_P]; linarith
        have hB0 : 0 ≤ lam_B := div_nonneg (by linarith) (le_of_lt hr₃_pos)
        have hA0 : 0 ≤ lam_A := div_nonneg (by linarith) (le_of_lt hr₃_pos)
        have hsum1 : lam_A + lam_P + lam_B = 1 := by
          dsimp [lam_A, lam_P, lam_B, σCoord, Δ]
          field_simp [hr₃_ne, hdiff_ne]; ring
        obtain ⟨hmem_simp, hgm_eq⟩ := hTri3_build
          (omfgVr3Vert N_out lo) (Fin.castAdd 12 (ch[m_len]'hm_lt_ch)) (omfgVr3Vert N_out hi)
          lam_A lam_P lam_B hA0 hP0 hB0 hsum1
        refine ⟨⟨_, ?_, hmem_simp⟩, ?_⟩
        · dsimp only [trapFanFinsets, ch]; rw [dif_pos hch_len]
          exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        · change graftMap (lam_A • Pi.single (omfgVr3Vert N_out lo) (1 : ℝ) +
            lam_P • Pi.single (Fin.castAdd 12 (ch[m_len]'hm_lt_ch)) 1 +
            lam_B • Pi.single (omfgVr3Vert N_out hi) 1) = q
          rw [hgm_eq]
          have hcP := hVert_ch_coords m_len hm_lt_ch
          obtain ⟨hq'_12, hq'_x, hq'_y⟩ := hComb3_xy lam_A lam_P lam_B
            (omfgVr3Vert N_out lo) (Fin.castAdd 12 (ch[m_len]'hm_lt_ch)) (omfgVr3Vert N_out hi)
            hsum1 (hVert_lo_coords.2.1.trans hVert_lo_coords.1.symm)
            (hcP.2.1.trans hcP.1.symm)
            (hVert_hi_coords.2.1.trans hVert_hi_coords.1.symm)
          apply hPlaneExt hq'_12 hq_12
          · rw [hq'_x, hVert_lo_coords.2.2.1, hcP.2.2.1, hVert_hi_coords.2.2.1]
            have hAB : lam_A + lam_B = σCoord q := by dsimp [lam_P] at hsum1; linarith
            calc lam_A * Δ + lam_P * 0 + lam_B * Δ = (lam_A + lam_B) * Δ := by ring
              _ = σCoord q * Δ := by rw [hAB]
              _ = xCoord q := by dsimp [σCoord]; field_simp [hΔ_ne]
          · rw [hq'_y, hVert_lo_coords.2.2.2, hcP.2.2.2, hys_last, hVert_hi_coords.2.2.2]
            dsimp [lam_P, lam_B]; field_simp [hr₃_ne]; ring

    
    have hPsi_left : ∀ w ∈ trapCarrier lo hi,
        graftMap w ∈ trapSet lo hi ∧ psi_trap (graftMap w) = w := by
      rintro w ⟨f, hf, hw⟩
      dsimp only [trapFanFinsets, ch] at hf
      rw [dif_pos hch_len] at hf
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hf
      rcases hf with ⟨⟨s₀, hs₀_lt⟩, _, rfl⟩ | rfl
      · 
        have hs1_lt_ch : s₀ + 1 < ch.length := Nat.add_lt_of_lt_sub hs₀_lt
        have hs0_lt_ch : s₀ < ch.length := Nat.lt_of_succ_lt hs1_lt_ch
        let v₀ := omfgVr3Vert N_out lo
        let v₁ := Fin.castAdd 12 (ch[s₀]'hs0_lt_ch)
        let v₂ := Fin.castAdd 12 (ch[s₀ + 1]'hs1_lt_ch)
        have hv01 : v₀ ≠ v₁ := (hCast_ne_vr3 _ _).symm
        have hv02 : v₀ ≠ v₂ := (hCast_ne_vr3 _ _).symm
        have hv12 : v₁ ≠ v₂ := by
          intro h
          have heq := Fin.castAdd_injective N_out 12 h
          have hidx := (hch_nodup.getElem_inj_iff (hi := hs0_lt_ch) (hj := hs1_lt_ch)).mp heq
          omega
        obtain ⟨hw0, hw1, hw2, hws, hw_eq, hgm⟩ := hTri3_decomp hv01 hv12 hv02 hw
        have hc1 := hVert_ch_coords s₀ hs0_lt_ch
        have hc2 := hVert_ch_coords (s₀ + 1) hs1_lt_ch
        obtain ⟨hq_12, hq_x, hq_y⟩ := hComb3_xy (w v₀) (w v₁) (w v₂) v₀ v₁ v₂ hws
          (hVert_lo_coords.2.1.trans hVert_lo_coords.1.symm)
          (hc1.2.1.trans hc1.1.symm) (hc2.2.1.trans hc2.1.symm)
        rw [← hgm] at hq_12 hq_x hq_y
        rw [hVert_lo_coords.2.2.1, hc1.2.2.1, hc2.2.2.1] at hq_x
        rw [hVert_lo_coords.2.2.2, hc1.2.2.2, hc2.2.2.2] at hq_y
        have hq_x' : xCoord (graftMap w) = w v₀ * Δ := by linarith
        have hq_σ : σCoord (graftMap w) = w v₀ := by
          dsimp [σCoord]; rw [hq_x']; field_simp [hΔ_ne]
        have h1_σ : 1 - σCoord (graftMap w) = w v₁ + w v₂ := by linarith
        have hq_y' : yCoord (graftMap w) = w v₁ * ys s₀ + w v₂ * ys (s₀ + 1) := by linarith
        have hys0_ge : 0 ≤ ys s₀ := by
          rw [← hys_zero]; exact hys_mono (Nat.zero_le _) hs0_lt_ch
        have hys01_lt : ys s₀ < ys (s₀ + 1) := hys_step s₀ hs1_lt_ch
        have hys1_le : ys (s₀ + 1) ≤ r_mid := by
          rw [← hys_last]; exact hys_mono (by dsimp [m_len]; omega) hm_lt_ch
        have hy_le_diag : yCoord (graftMap w) ≤ (1 - σCoord (graftMap w)) * r_mid := by
          rw [hq_y', h1_σ]
          nlinarith
        have hq_in_trap : graftMap w ∈ trapSet lo hi := by
          rw [hTrapChar]
          refine ⟨hq_12, ?_, ?_, ?_, ?_⟩
          · rw [hq_x']; exact mul_nonneg hw0 (le_of_lt hΔ_pos)
          · rw [hq_x']; nlinarith
          · rw [hq_y']; nlinarith
          · rw [hq_x']
            have h4Δ : 4 * (w v₀ * Δ) = w v₀ * (r_mid - r₃) := by dsimp [Δ]; ring
            nlinarith [hy_le_diag, h1_σ]
        refine ⟨hq_in_trap, ?_⟩
        dsimp only [psi_trap]
        by_cases hbr : yCoord (graftMap w) < (1 - σCoord (graftMap w)) * r_mid
        · 
          rw [dif_pos hbr]
          have h1s_pos : 0 < w v₁ + w v₂ := by rw [← h1_σ]; nlinarith
          have h1s_ne : 1 - σCoord (graftMap w) ≠ 0 := by rw [h1_σ]; linarith
          let yt := yCoord (graftMap w) / (1 - σCoord (graftMap w))
          have hyt_lt : yt < r_mid := (div_lt_iff₀ (by linarith)).mpr (by linarith)
          have hex : ∃ s : ℕ, s < m_len ∧ yCoord (graftMap w) / (1 - σCoord (graftMap w)) ≤ ys (s + 1) := by
            refine ⟨m_len - 1, by omega, ?_⟩
            have heq_m : m_len - 1 + 1 = m_len := by omega
            rw [heq_m, hys_last]; exact le_of_lt hyt_lt
          rw [dif_pos hex]
          let s := Nat.find hex
          have hs_spec : s < m_len ∧ yt ≤ ys (s + 1) := Nat.find_spec hex
          change σCoord (graftMap w) • (Pi.single (omfgVr3Vert N_out lo) (1 : ℝ) : Fin (N_out + 12) → ℝ) +
            (1 - σCoord (graftMap w) - (yCoord (graftMap w) - (1 - σCoord (graftMap w)) * ys s) / (ys (s + 1) - ys s)) •
              Pi.single (Fin.castAdd 12 (ch[s]'(Nat.lt_of_lt_of_le hs_spec.1 (Nat.sub_le _ _)))) (1 : ℝ) +
            ((yCoord (graftMap w) - (1 - σCoord (graftMap w)) * ys s) / (ys (s + 1) - ys s)) •
              Pi.single (Fin.castAdd 12 (ch[s + 1]'(Nat.add_lt_of_lt_sub hs_spec.1))) (1 : ℝ) = w
          rcases lt_or_eq_of_le hw2 with hw2_pos | hw2_zero
          · 
            have hyt_le_s01 : yt ≤ ys (s₀ + 1) := by
              dsimp [yt]
              rw [div_le_iff₀ (by linarith), hq_y', h1_σ]
              nlinarith
            have hyt_gt_s0 : ys s₀ < yt := by
              dsimp [yt]
              rw [lt_div_iff₀ (by linarith), hq_y', h1_σ]
              nlinarith
            have hs_le_s0 : s ≤ s₀ := Nat.find_min' hex ⟨hs₀_lt, hyt_le_s01⟩
            have hs_eq_s0 : s = s₀ := by
              by_contra hne_s
              have hslt : s < s₀ := lt_of_le_of_ne hs_le_s0 hne_s
              have hle : ys (s + 1) ≤ ys s₀ := hys_mono (Nat.succ_le_of_lt hslt) hs0_lt_ch
              linarith [hs_spec.2]
            have hdy_ne : ys (s + 1) - ys s ≠ 0 := by
              rw [hs_eq_s0]; linarith
            have hα_eq : (yCoord (graftMap w) - (1 - σCoord (graftMap w)) * ys s) /
                (ys (s + 1) - ys s) = w v₂ := by
              rw [hs_eq_s0, hq_y', h1_σ]
              have hdy' : ys (s₀ + 1) - ys s₀ ≠ 0 := by linarith
              field_simp [hdy']; ring
            have hβ_eq : 1 - σCoord (graftMap w) -
                (yCoord (graftMap w) - (1 - σCoord (graftMap w)) * ys s) /
                (ys (s + 1) - ys s) = w v₁ := by
              rw [hα_eq, h1_σ]; ring
            have hv1_eq : Fin.castAdd 12 (ch[s]'(Nat.lt_of_lt_of_le hs_spec.1 (Nat.sub_le _ _))) = v₁ := by
              dsimp [v₁]; congr 1; simp [hs_eq_s0]
            have hv2_eq : Fin.castAdd 12 (ch[s + 1]'(Nat.add_lt_of_lt_sub hs_spec.1)) = v₂ := by
              dsimp [v₂]; congr 1; simp [hs_eq_s0]
            rw [hβ_eq, hα_eq, hq_σ, hv1_eq, hv2_eq]
            exact hw_eq.symm
          · 
            have hw2_0 : w v₂ = 0 := hw2_zero.symm
            have hw1_eq : w v₁ = 1 - σCoord (graftMap w) := by linarith
            have hyt_eq : yt = ys s₀ := by
              dsimp [yt]; rw [hq_y', hw2_0, zero_mul, add_zero, hw1_eq]
              field_simp [h1s_ne]
            by_cases hs0_zero : s₀ = 0
            · 
              have hs_le_0 : s ≤ 0 := by
                refine Nat.find_min' hex ⟨by omega, ?_⟩
                change yt ≤ ys (0 + 1)
                rw [hyt_eq, hs0_zero]
                exact hys_mono (Nat.zero_le 1) (by omega)
              have hs_eq_0 : s = 0 := Nat.eq_zero_of_le_zero hs_le_0
              have hα_0 : (yCoord (graftMap w) - (1 - σCoord (graftMap w)) * ys s) /
                  (ys (s + 1) - ys s) = 0 := by
                rw [hs_eq_0, hq_y', hw2_0, zero_mul, add_zero, hs0_zero, hw1_eq, sub_self, zero_div]
              have hv1_eq : Fin.castAdd 12 (ch[s]'(Nat.lt_of_lt_of_le hs_spec.1 (Nat.sub_le _ _))) = v₁ := by
                dsimp [v₁]; congr 1; simp [hs_eq_0, hs0_zero]
              rw [hα_0, sub_zero, ← hw1_eq, hq_σ, hv1_eq, zero_smul, add_zero]
              conv_rhs => rw [hw_eq]
              rw [hw2_0, zero_smul, add_zero]
            · 
              have hs0_pos : 0 < s₀ := Nat.pos_of_ne_zero hs0_zero
              have hs_le_pred : s ≤ s₀ - 1 := by
                refine Nat.find_min' hex ⟨by omega, ?_⟩
                change yt ≤ ys (s₀ - 1 + 1)
                have hsucc : s₀ - 1 + 1 = s₀ := by omega
                rw [hsucc, hyt_eq]
              have hs_eq_pred : s = s₀ - 1 := by
                by_contra hne_s
                have hslt : s < s₀ - 1 := lt_of_le_of_ne hs_le_pred hne_s
                have hlt_y : ys (s + 1) < ys s₀ :=
                  hys_strictMono (by omega) hs0_lt_ch
                linarith [hs_spec.2, hyt_eq]
              have hs1_eq_s0 : s + 1 = s₀ := by omega
              have hdy_ne : ys s₀ - ys (s₀ - 1) ≠ 0 := by
                have hlt_y := hys_strictMono (by omega : s₀ - 1 < s₀) hs0_lt_ch
                linarith
              have hα_eq : (yCoord (graftMap w) - (1 - σCoord (graftMap w)) * ys s) /
                  (ys (s + 1) - ys s) = w v₁ := by
                rw [hs1_eq_s0, hs_eq_pred, hq_y', hw2_0, zero_mul, add_zero, ← hw1_eq]
                field_simp [hdy_ne]
              have hβ_0 : 1 - σCoord (graftMap w) -
                  (yCoord (graftMap w) - (1 - σCoord (graftMap w)) * ys s) /
                  (ys (s + 1) - ys s) = 0 := by
                rw [hα_eq, hw1_eq, sub_self]
              have hv_eq : Fin.castAdd 12 (ch[s + 1]'(Nat.add_lt_of_lt_sub hs_spec.1)) = v₁ := by
                dsimp [v₁]; congr 1; simp [hs1_eq_s0]
              rw [hβ_0, hα_eq, zero_smul, add_zero, hq_σ, hv_eq]
              conv_rhs => rw [hw_eq]
              rw [hw2_0, zero_smul, add_zero]
        · 
          rw [dif_neg hbr]
          have hy_ge : (1 - σCoord (graftMap w)) * r_mid ≤ yCoord (graftMap w) := not_lt.mp hbr
          have hy_eq : yCoord (graftMap w) = (1 - σCoord (graftMap w)) * r_mid :=
            le_antisymm hy_le_diag hy_ge
          have hzero_comb : w v₁ * (r_mid - ys s₀) + w v₂ * (r_mid - ys (s₀ + 1)) = 0 := by
            have hy_eq' := hy_eq
            rw [hq_y', h1_σ] at hy_eq'
            linear_combination -1 * hy_eq'
          have hrm_gt_s0 : 0 < r_mid - ys s₀ := by linarith
          have hrm_ge_s1 : 0 ≤ r_mid - ys (s₀ + 1) := by linarith
          have hw1_0 : w v₁ = 0 := by
            have hnn2 : 0 ≤ w v₂ * (r_mid - ys (s₀ + 1)) := mul_nonneg hw2 hrm_ge_s1
            nlinarith
          have hw2_prod : w v₂ * (r_mid - ys (s₀ + 1)) = 0 := by
            rw [hw1_0, zero_mul, zero_add] at hzero_comb; exact hzero_comb
          have hlamB_0 : (yCoord (graftMap w) - (1 - σCoord (graftMap w)) * r_mid) / r₃ = 0 := by
            rw [hy_eq, sub_self, zero_div]
          have hlamP_eq : 1 - σCoord (graftMap w) = w v₂ := by linarith
          have hlamA_eq : (r_mid - 4 * xCoord (graftMap w) - yCoord (graftMap w)) / r₃ = w v₀ := by
            have hr₃_ne : r₃ ≠ 0 := ne_of_gt hr₃_pos
            rw [hy_eq, h1_σ, hw1_0, zero_add, hq_x']
            have hw2_sub : w v₂ = 1 - w v₀ := by linarith
            dsimp [Δ]
            field_simp [hr₃_ne]
            rw [hw2_sub]; ring
          rw [hlamB_0, zero_smul, add_zero, hlamP_eq, hlamA_eq]
          conv_rhs => rw [hw_eq]
          rw [hw1_0, zero_smul, add_zero]
          by_cases hw2_0 : w v₂ = 0
          · simp [hw2_0, v₀]
          · rcases mul_eq_zero.mp hw2_prod with h | hrm_eq
            · exact False.elim (hw2_0 h)
            · have hys1_eq : ys (s₀ + 1) = ys m_len := by rw [hys_last]; linarith
              have hs1_eq_mlen : s₀ + 1 = m_len := by
                by_contra hne_m
                have hlt_m : s₀ + 1 < m_len := by omega
                have hlt_y := hys_strictMono hlt_m hm_lt_ch
                linarith
              have hv_eq : Fin.castAdd 12 (ch[m_len]'hm_lt_ch) = v₂ := by
                dsimp [v₂]; congr 1; simp [hs1_eq_mlen]
              rw [hv_eq]
      · 
        let vA := omfgVr3Vert N_out lo
        let vP := Fin.castAdd 12 (ch[m_len]'hm_lt_ch)
        let vB := omfgVr3Vert N_out hi
        have hvAP : vA ≠ vP := (hCast_ne_vr3 _ _).symm
        have hvPB : vP ≠ vB := hCast_ne_vr3 _ _
        have hvAB : vA ≠ vB := fun h => hne (hInj_vr3 h)
        obtain ⟨hwA, hwP, hwB, hws, hw_eq, hgm⟩ := hTri3_decomp hvAP hvPB hvAB hw
        have hcP := hVert_ch_coords m_len hm_lt_ch
        obtain ⟨hq_12, hq_x, hq_y⟩ := hComb3_xy (w vA) (w vP) (w vB) vA vP vB hws
          (hVert_lo_coords.2.1.trans hVert_lo_coords.1.symm)
          (hcP.2.1.trans hcP.1.symm) (hVert_hi_coords.2.1.trans hVert_hi_coords.1.symm)
        rw [← hgm] at hq_12 hq_x hq_y
        rw [hVert_lo_coords.2.2.1, hcP.2.2.1, hVert_hi_coords.2.2.1] at hq_x
        rw [hVert_lo_coords.2.2.2, hcP.2.2.2, hys_last, hVert_hi_coords.2.2.2] at hq_y
        have hq_x' : xCoord (graftMap w) = (w vA + w vB) * Δ := by linarith
        have hq_σ : σCoord (graftMap w) = w vA + w vB := by
          dsimp [σCoord]; rw [hq_x']; field_simp [hΔ_ne]
        have h1_σ : 1 - σCoord (graftMap w) = w vP := by linarith
        have hq_y' : yCoord (graftMap w) = w vP * r_mid + w vB * r₃ := by linarith
        have hy_ge_diag : (1 - σCoord (graftMap w)) * r_mid ≤ yCoord (graftMap w) := by
          rw [h1_σ, hq_y']; nlinarith
        have hq_in_trap : graftMap w ∈ trapSet lo hi := by
          rw [hTrapChar]
          refine ⟨hq_12, ?_, ?_, ?_, ?_⟩
          · rw [hq_x']; exact mul_nonneg (by linarith) (le_of_lt hΔ_pos)
          · rw [hq_x']; nlinarith
          · rw [hq_y']; nlinarith
          · rw [hq_x', hq_y']; dsimp [Δ]; nlinarith
        refine ⟨hq_in_trap, ?_⟩
        dsimp only [psi_trap]
        rw [dif_neg (not_lt.mpr hy_ge_diag)]
        have hr₃_ne : r₃ ≠ 0 := ne_of_gt hr₃_pos
        have hlamB_eq : (yCoord (graftMap w) - (1 - σCoord (graftMap w)) * r_mid) / r₃ = w vB := by
          rw [hq_y', h1_σ]; field_simp [hr₃_ne]; ring
        have hlamA_eq : (r_mid - 4 * xCoord (graftMap w) - yCoord (graftMap w)) / r₃ = w vA := by
          rw [hq_x', hq_y']; dsimp [Δ]
          field_simp [hr₃_ne]
          linear_combination r_mid * (hws.symm)
        rw [hlamB_eq, h1_σ, hlamA_eq]
        exact hw_eq.symm

    refine ⟨?_, ?_⟩
    · intro w₁ hw₁ w₂ hw₂ hEq
      calc w₁ = psi_trap (graftMap w₁) := (hPsi_left w₁ hw₁).2.symm
        _ = psi_trap (graftMap w₂) := by rw [hEq]
        _ = w₂ := (hPsi_left w₂ hw₂).2
    · ext q
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (hPsi_left w hw).1
      · intro hq
        exact ⟨psi_trap q, (hPsi_right q hq).1, (hPsi_right q hq).2⟩

  
  
  
  have hSectorUnion : (⋃ i : Fin 4, sectorFrust i) = wtClosedHomTet r_mid \ wtOpenHomTet r₃ := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_sdiff]
    constructor
    · rintro ⟨i, hi_lo, hi_hi, hi_min⟩
      refine ⟨(hClosedHom_bary hmid_pos hmid_lt_one u).mpr (fun m => le_trans hi_lo (hi_min m)), ?_⟩
      intro hu_op
      have hlt := (hOpenHom_bary hr₃_pos hr₃_lt_one u).mp hu_op i
      linarith
    · rintro ⟨hu_cl, hu_not_op⟩
      obtain ⟨i, _, hi_min⟩ := Finset.exists_min_image Finset.univ (fc1sbStdBary u) Finset.univ_nonempty
      refine ⟨i, (hClosedHom_bary hmid_pos hmid_lt_one u).mp hu_cl i, ?_,
        fun m => hi_min m (Finset.mem_univ m)⟩
      by_contra hgt
      have hlt : (1 - r₃) / 4 < fc1sbStdBary u i := not_le.mp hgt
      exact hu_not_op ((hOpenHom_bary hr₃_pos hr₃_lt_one u).mpr
        (fun m => lt_of_lt_of_le hlt (hi_min m (Finset.mem_univ m))))

  have hGaugeLaws : ∀ (i : Fin 4) (u : R3),
      let c_i := omfgFrustCent r₃ r_mid i
      0 ≤ frustGauge i u ∧
      (frustGauge i u = 0 ↔ u = c_i) ∧
      (∀ t : ℝ, 0 ≤ t → frustGauge i (c_i + t • (u - c_i)) = t * frustGauge i u) ∧
      (u ∈ sectorFrust i ↔ frustGauge i u ≤ 1) ∧
      ((frustGauge i u = 1 ∧ u ∈ sectorFrust i) →
        (fc1sbStdBary u i = (1 - r₃) / 4 ∨
         u ∈ omfgHomFace r_mid i ∨
         ∃ m_star : Fin 4, m_star ≠ i ∧ fc1sbStdBary u m_star = fc1sbStdBary u i)) := by
    intro i u c_i
    have ho := hOther3_props i
    let o := egbOther3 i
    have hdiff_ne : r_mid - r₃ ≠ 0 := ne_of_gt hdiff_pos
    have hsum_ne : r₃ + r_mid ≠ 0 := ne_of_gt hsum_pos
    have hTop_neg_Bot : gTop i u = - gBot i u := by dsimp [gTop, gBot]; ring
    have hBot_le_g : gBot i u ≤ frustGauge i u :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hTop_le_g : gTop i u ≤ frustGauge i u :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hnn : 0 ≤ frustGauge i u := by linarith

    have hci_i : fc1sbStdBary c_i i = (2 - r₃ - r_mid) / 8 := by
      dsimp [c_i]; rw [hCent_bary, if_pos rfl]
    have hci_m : ∀ {m : Fin 4}, m ≠ i → fc1sbStdBary c_i m = (6 + r₃ + r_mid) / 24 := by
      intro m hm; dsimp [c_i]; rw [hCent_bary, if_neg hm]

    have hZero_iff : frustGauge i u = 0 ↔ u = c_i := by
      constructor
      · intro hg0
        have hbot0 : gBot i u = 0 := by linarith
        have hui : fc1sbStdBary u i = (2 - r₃ - r_mid) / 8 := by
          dsimp [gBot] at hbot0
          have hnum := (div_eq_zero_iff.mp hbot0).resolve_right hdiff_ne
          linarith
        have hlat_le : ∀ {m : Fin 4}, gLat i m u ≤ 0 → (6 + r₃ + r_mid) / 24 ≤ fc1sbStdBary u m := by
          intro m hm
          dsimp [gLat] at hm
          have h1 : 1 ≤ 6 * (fc1sbStdBary u m - fc1sbStdBary u i) / (r₃ + r_mid) := by linarith
          have h2 := (le_div_iff₀ hsum_pos).mp h1
          linarith
        have hlat_o1 : gLat i o.1 u ≤ 0 := by
          have : gLat i o.1 u ≤ frustGauge i u := le_trans (le_max_left _ _) (le_max_right _ _)
          linarith
        have hlat_o2 : gLat i o.2.1 u ≤ 0 := by
          have : gLat i o.2.1 u ≤ frustGauge i u :=
            le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
          linarith
        have hlat_o3 : gLat i o.2.2 u ≤ 0 := by
          have : gLat i o.2.2 u ≤ frustGauge i u :=
            le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
          linarith
        have hge_all : ∀ m : Fin 4, fc1sbStdBary c_i m ≤ fc1sbStdBary u m := by
          intro m
          rcases ho.2.2.2.2.2.2 m with rfl | rfl | rfl | rfl
          · linarith
          · linarith [hci_m ho.1, hlat_le hlat_o1]
          · linarith [hci_m ho.2.1, hlat_le hlat_o2]
          · linarith [hci_m ho.2.2.1, hlat_le hlat_o3]
        apply hBary_ext
        intro m
        have hsu := hBary_sum4 u
        have hsc := hBary_sum4 c_i
        rw [Fin.sum_univ_four] at hsu hsc
        have h0 := hge_all 0; have h1 := hge_all 1; have h2 := hge_all 2; have h3 := hge_all 3
        fin_cases m
        · change fc1sbStdBary u 0 = fc1sbStdBary c_i 0; linarith
        · change fc1sbStdBary u 1 = fc1sbStdBary c_i 1; linarith
        · change fc1sbStdBary u 2 = fc1sbStdBary c_i 2; linarith
        · change fc1sbStdBary u 3 = fc1sbStdBary c_i 3; linarith
      · rintro rfl
        have hb : gBot i c_i = 0 := by dsimp [gBot]; rw [hci_i]; ring
        have ht : gTop i c_i = 0 := by dsimp [gTop]; rw [hci_i]; ring
        have hl : ∀ {m : Fin 4}, m ≠ i → gLat i m c_i = 0 := by
          intro m hm; dsimp [gLat]; rw [hci_m hm, hci_i]; field_simp [hsum_ne]; ring
        dsimp [frustGauge]
        rw [hb, ht, hl ho.1, hl ho.2.1, hl ho.2.2.1]
        simp

    have hHomog : ∀ t : ℝ, 0 ≤ t → frustGauge i (c_i + t • (u - c_i)) = t * frustGauge i u := by
      intro t ht
      have hvec : c_i + t • (u - c_i) = (1 - t) • c_i + t • u := by
        ext c; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
      have hbary_t : ∀ m : Fin 4,
          fc1sbStdBary (c_i + t • (u - c_i)) m = (1 - t) * fc1sbStdBary c_i m + t * fc1sbStdBary u m := by
        intro m; rw [hvec]; exact hBary_add_smul (1 - t) t c_i u m (by ring)
      have hBot_t : gBot i (c_i + t • (u - c_i)) = t * gBot i u := by
        dsimp [gBot]; rw [hbary_t i, hci_i]; field_simp [hdiff_ne]; ring
      have hTop_t : gTop i (c_i + t • (u - c_i)) = t * gTop i u := by
        dsimp [gTop]; rw [hbary_t i, hci_i]; field_simp [hdiff_ne]; ring
      have hLat_t : ∀ {m : Fin 4}, m ≠ i → gLat i m (c_i + t • (u - c_i)) = t * gLat i m u := by
        intro m hm; dsimp [gLat]; rw [hbary_t m, hbary_t i, hci_m hm, hci_i]
        field_simp [hsum_ne]; ring
      have hmax_t : ∀ a b : ℝ, max (t * a) (t * b) = t * max a b := by
        intro a b
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab, max_eq_right (mul_le_mul_of_nonneg_left hab ht)]
        · rw [max_eq_left hba, max_eq_left (mul_le_mul_of_nonneg_left hba ht)]
      dsimp only [frustGauge]
      rw [hBot_t, hTop_t, hLat_t ho.1, hLat_t ho.2.1, hLat_t ho.2.2.1,
        hmax_t, hmax_t, hmax_t, hmax_t]

    have hBot_le1 : gBot i u ≤ 1 ↔ fc1sbStdBary u i ≤ (1 - r₃) / 4 := by
      dsimp [gBot]; rw [div_le_one hdiff_pos]; constructor <;> intro h <;> linarith
    have hTop_le1 : gTop i u ≤ 1 ↔ (1 - r_mid) / 4 ≤ fc1sbStdBary u i := by
      dsimp [gTop]; rw [div_le_one hdiff_pos]; constructor <;> intro h <;> linarith
    have hLat_le1 : ∀ m : Fin 4, gLat i m u ≤ 1 ↔ fc1sbStdBary u i ≤ fc1sbStdBary u m := by
      intro m; dsimp [gLat]
      constructor
      · intro h
        have hnn_div : 0 ≤ 6 * (fc1sbStdBary u m - fc1sbStdBary u i) / (r₃ + r_mid) := by linarith
        have hnn_num : 0 ≤ 6 * (fc1sbStdBary u m - fc1sbStdBary u i) :=
          ((div_nonneg_iff.mp hnn_div).resolve_right (fun ⟨_, hneg⟩ => by linarith)).1
        linarith
      · intro h
        have hnn_div : 0 ≤ 6 * (fc1sbStdBary u m - fc1sbStdBary u i) / (r₃ + r_mid) :=
          div_nonneg (by linarith) (le_of_lt hsum_pos)
        linarith

    have hSublevel : u ∈ sectorFrust i ↔ frustGauge i u ≤ 1 := by
      dsimp only [sectorFrust, frustGauge, Set.mem_setOf_eq]
      simp only [max_le_iff, hBot_le1, hTop_le1, hLat_le1]
      constructor
      · rintro ⟨h1, h2, hmin⟩
        exact ⟨⟨h2, h1⟩, hmin o.1, hmin o.2.1, hmin o.2.2⟩
      · rintro ⟨⟨h2, h1⟩, ho1, ho2, ho3⟩
        refine ⟨h1, h2, fun m => ?_⟩
        rcases ho.2.2.2.2.2.2 m with rfl | rfl | rfl | rfl
        · exact le_rfl
        · exact ho1
        · exact ho2
        · exact ho3

    have hActive1 : (frustGauge i u = 1 ∧ u ∈ sectorFrust i) →
        (fc1sbStdBary u i = (1 - r₃) / 4 ∨
         u ∈ omfgHomFace r_mid i ∨
         ∃ m_star : Fin 4, m_star ≠ i ∧ fc1sbStdBary u m_star = fc1sbStdBary u i) := by
      rintro ⟨hg1, hu_fr⟩
      dsimp only [frustGauge] at hg1
      have hLat_eq1 : ∀ {m : Fin 4}, gLat i m u = 1 → fc1sbStdBary u m = fc1sbStdBary u i := by
        intro m hm
        dsimp [gLat] at hm
        have hdiv0 : 6 * (fc1sbStdBary u m - fc1sbStdBary u i) / (r₃ + r_mid) = 0 := by linarith
        have hnum0 := (div_eq_zero_iff.mp hdiv0).resolve_right hsum_ne
        linarith
      rcases max_choice (max (gBot i u) (gTop i u))
          (max (gLat i o.1 u) (max (gLat i o.2.1 u) (gLat i o.2.2 u))) with hbt | hlat
      · rw [hbt] at hg1
        rcases max_choice (gBot i u) (gTop i u) with hb | ht
        · rw [hb] at hg1
          left
          dsimp [gBot] at hg1
          have heq := (div_eq_iff hdiff_ne).mp hg1
          linarith
        · rw [ht] at hg1
          right; left
          have hui : fc1sbStdBary u i = (1 - r_mid) / 4 := by
            dsimp [gTop] at hg1
            have heq := (div_eq_iff hdiff_ne).mp hg1
            linarith
          exact ⟨fun m => by linarith [hu_fr.2.2 m], hui⟩
      · rw [hlat] at hg1
        right; right
        rcases max_choice (gLat i o.1 u) (max (gLat i o.2.1 u) (gLat i o.2.2 u)) with hl1 | hl23
        · rw [hl1] at hg1
          exact ⟨o.1, ho.1, hLat_eq1 hg1⟩
        · rw [hl23] at hg1
          rcases max_choice (gLat i o.2.1 u) (gLat i o.2.2 u) with hl2 | hl3
          · rw [hl2] at hg1
            exact ⟨o.2.1, ho.2.1, hLat_eq1 hg1⟩
          · rw [hl3] at hg1
            exact ⟨o.2.2, ho.2.2.1, hLat_eq1 hg1⟩

    exact ⟨hnn, hZero_iff, hHomog, hSublevel, hActive1⟩

  
  have hConeReadout : ∀ (i : Fin 4),
      let c_v := omfgCentVert N_out i
      (∀ w_b ∈ sectorBdryCarrier i,
        w_b c_v = 0 ∧ graftMap w_b ∈ sectorFrust i ∧ frustGauge i (graftMap w_b) = 1) ∧
      (∀ w ∈ sectorCarrier i,
        graftMap w ∈ sectorFrust i ∧
        frustGauge i (graftMap w) = 1 - w c_v ∧
        (0 < w c_v → ∀ m : Fin 4, m ≠ i →
          fc1sbStdBary (graftMap w) i < fc1sbStdBary (graftMap w) m) ∧
        (w c_v = 1 → w = Pi.single c_v (1 : ℝ)) ∧
        (w c_v < 1 → ∃ w_b ∈ sectorBdryCarrier i,
          w = w c_v • Pi.single c_v (1 : ℝ) + (1 - w c_v) • w_b)) ∧
      Pi.single c_v (1 : ℝ) ∈ sectorCarrier i ∧
      (∀ w_b ∈ sectorBdryCarrier i, ∀ μ₀ ∈ Set.Icc (0 : ℝ) 1,
        (1 - μ₀) • Pi.single c_v (1 : ℝ) + μ₀ • w_b ∈ sectorCarrier i) := by
    intro i c_v
    have ho := hOther3_props i
    let o := egbOther3 i
    let c_i := omfgFrustCent r₃ r_mid i
    have hdiff_ne : r_mid - r₃ ≠ 0 := ne_of_gt hdiff_pos
    have hsum_ne : r₃ + r_mid ≠ 0 := ne_of_gt hsum_pos

    
    let fiveFuncs : List (R3 → ℝ) :=
      [gBot i, gTop i, gLat i o.1, gLat i o.2.1, gLat i o.2.2]

    have hFunc_cent_zero : ∀ g ∈ fiveFuncs, g c_i = 0 := by
      intro g hg
      have h0 := (hGaugeLaws i c_i).2.1.mpr rfl
      dsimp only [frustGauge] at h0
      simp only [fiveFuncs, List.mem_cons, List.not_mem_nil, or_false] at hg
      have hci_i : fc1sbStdBary c_i i = (2 - r₃ - r_mid) / 8 := by
        dsimp [c_i]; rw [hCent_bary, if_pos rfl]
      have hci_m : ∀ {m : Fin 4}, m ≠ i → fc1sbStdBary c_i m = (6 + r₃ + r_mid) / 24 := by
        intro m hm; dsimp [c_i]; rw [hCent_bary, if_neg hm]
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · dsimp [gBot]; rw [hci_i]; ring
      · dsimp [gTop]; rw [hci_i]; ring
      · dsimp [gLat]; rw [hci_m ho.1, hci_i]; field_simp [hsum_ne]; ring
      · dsimp [gLat]; rw [hci_m ho.2.1, hci_i]; field_simp [hsum_ne]; ring
      · dsimp [gLat]; rw [hci_m ho.2.2.1, hci_i]; field_simp [hsum_ne]; ring

    have hFunc_graft_sum : ∀ g ∈ fiveFuncs, ∀ (w : Fin (N_out + 12) → ℝ),
        (∑ v : Fin (N_out + 12), w v = 1) →
        g (graftMap w) = ∑ v : Fin (N_out + 12), w v * g (pos_G v) := by
      intro g hg w hw1
      simp only [fiveFuncs, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · dsimp [gBot]
        rw [hGraftBarySum w i hw1]
        have ht : ∀ v : Fin (N_out + 12),
            w v * (8 * (fc1sbStdBary (pos_G v) i - (2 - r₃ - r_mid) / 8) / (r_mid - r₃)) =
              (8 / (r_mid - r₃)) * (w v * fc1sbStdBary (pos_G v) i) -
              w v * ((2 - r₃ - r_mid) / (r_mid - r₃)) := fun v => by ring
        simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw1]
        ring
      · dsimp [gTop]
        rw [hGraftBarySum w i hw1]
        have ht : ∀ v : Fin (N_out + 12),
            w v * (8 * ((2 - r₃ - r_mid) / 8 - fc1sbStdBary (pos_G v) i) / (r_mid - r₃)) =
              w v * ((2 - r₃ - r_mid) / (r_mid - r₃)) -
              (8 / (r_mid - r₃)) * (w v * fc1sbStdBary (pos_G v) i) := fun v => by ring
        simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw1]
        ring
      · dsimp [gLat]
        rw [hGraftBarySum w o.1 hw1, hGraftBarySum w i hw1]
        have ht : ∀ v : Fin (N_out + 12),
            w v * (1 - 6 * (fc1sbStdBary (pos_G v) o.1 - fc1sbStdBary (pos_G v) i) / (r₃ + r_mid)) =
              w v - (6 / (r₃ + r_mid)) * (w v * fc1sbStdBary (pos_G v) o.1) +
              (6 / (r₃ + r_mid)) * (w v * fc1sbStdBary (pos_G v) i) := fun v => by ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1]
        ring
      · dsimp [gLat]
        rw [hGraftBarySum w o.2.1 hw1, hGraftBarySum w i hw1]
        have ht : ∀ v : Fin (N_out + 12),
            w v * (1 - 6 * (fc1sbStdBary (pos_G v) o.2.1 - fc1sbStdBary (pos_G v) i) / (r₃ + r_mid)) =
              w v - (6 / (r₃ + r_mid)) * (w v * fc1sbStdBary (pos_G v) o.2.1) +
              (6 / (r₃ + r_mid)) * (w v * fc1sbStdBary (pos_G v) i) := fun v => by ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1]
        ring
      · dsimp [gLat]
        rw [hGraftBarySum w o.2.2 hw1, hGraftBarySum w i hw1]
        have ht : ∀ v : Fin (N_out + 12),
            w v * (1 - 6 * (fc1sbStdBary (pos_G v) o.2.2 - fc1sbStdBary (pos_G v) i) / (r₃ + r_mid)) =
              w v - (6 / (r₃ + r_mid)) * (w v * fc1sbStdBary (pos_G v) o.2.2) +
              (6 / (r₃ + r_mid)) * (w v * fc1sbStdBary (pos_G v) i) := fun v => by ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1]
        ring

    
    have hBdryFinset_active : ∀ f ∈ sectorBdryFinsets i,
        (∀ v ∈ f, pos_G v ∈ sectorFrust i) ∧
        ∃ g_act ∈ fiveFuncs, ∀ v ∈ f, g_act (pos_G v) = 1 := by
      intro f hf
      have hInFrust : ∀ v ∈ f, pos_G v ∈ sectorFrust i := by
        intro v hv
        rcases hBdryVert_class i hf hv with ⟨k, hki, rfl⟩ | ⟨u, _, rfl, hu_face⟩
        · rw [hPosG_vr3 k]
          refine ⟨?_, ?_, ?_⟩
          · rw [hHomVert_bary, if_neg hki.symm]; linarith
          · rw [hHomVert_bary, if_neg hki.symm]; linarith
          · intro m; rw [hHomVert_bary, hHomVert_bary, if_neg hki.symm]
            split_ifs <;> linarith
        · rw [hPosG_cast u]
          refine ⟨by linarith [hu_face.2], by linarith [hu_face.2], ?_⟩
          intro m; linarith [hu_face.1 m, hu_face.2]
      refine ⟨hInFrust, ?_⟩
      dsimp only [sectorBdryFinsets] at hf
      simp only [List.append_assoc, List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap] at hf
      rcases hf with rfl | ⟨τ, hτ, rfl⟩ | ⟨⟨lo, hi⟩, hp, hf_lat⟩
      · refine ⟨gBot i, by simp [fiveFuncs], ?_⟩
        intro v hv
        dsimp only [botFinset] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        have hki : ∃ k : Fin 4, k ≠ i ∧ v = omfgVr3Vert N_out k := by
          rcases hv with rfl | rfl | rfl
          · exact ⟨o.1, ho.1, rfl⟩
          · exact ⟨o.2.1, ho.2.1, rfl⟩
          · exact ⟨o.2.2, ho.2.2.1, rfl⟩
        rcases hki with ⟨k, hne_k, rfl⟩
        dsimp [gBot]; rw [hPosG_vr3 k, hHomVert_bary r₃ k i, if_neg hne_k.symm]
        field_simp [hdiff_ne]; ring
      · refine ⟨gTop i, by simp [fiveFuncs], ?_⟩
        intro v hv
        have hτ_spec := (hTop_spec i).2.2.1 τ hτ
        dsimp only [topTriFinset3] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        have hu_face : ∃ u : Fin N_out, v = Fin.castAdd 12 u ∧ pos_V u ∈ omfgHomFace r_mid i := by
          rcases hv with rfl | rfl | rfl
          · exact ⟨τ.1, rfl, hτ_spec.2.2 τ.1 (by simp [pbtcTriFinset])⟩
          · exact ⟨τ.2.1, rfl, hτ_spec.2.2 τ.2.1 (by simp [pbtcTriFinset])⟩
          · exact ⟨τ.2.2, rfl, hτ_spec.2.2 τ.2.2 (by simp [pbtcTriFinset])⟩
        rcases hu_face with ⟨u, rfl, hface⟩
        dsimp [gTop]; rw [hPosG_cast u, hface.2]
        field_simp [hdiff_ne]; ring
      · obtain ⟨m_star, hm_in, hm_nei, hm_nelo, hm_nehi⟩ := hLatActiveIdx i lo hi hp
        rcases (hRidgePairs_iff i lo hi).mp hp with ⟨hlt, hlo_nei, hhi_nei⟩
        have hg_mem : gLat i m_star ∈ fiveFuncs := by
          rcases hm_in with h1 | h2 | h3
          · rw [h1]; simp [fiveFuncs, o]
          · rw [h2]; simp [fiveFuncs, o]
          · rw [h3]; simp [fiveFuncs, o]
        refine ⟨gLat i m_star, hg_mem, ?_⟩
        intro v hv
        have hEq_bary : fc1sbStdBary (pos_G v) m_star = fc1sbStdBary (pos_G v) i := by
          dsimp only [trapFanFinsets] at hf_lat
          split_ifs at hf_lat with hch
          · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hf_lat
            have hVr3_lo : fc1sbStdBary (pos_G (omfgVr3Vert N_out lo)) m_star =
                fc1sbStdBary (pos_G (omfgVr3Vert N_out lo)) i := by
              rw [hPosG_vr3 lo, hHomVert_bary, hHomVert_bary, if_neg hm_nelo, if_neg hlo_nei.symm]
            have hVr3_hi : fc1sbStdBary (pos_G (omfgVr3Vert N_out hi)) m_star =
                fc1sbStdBary (pos_G (omfgVr3Vert N_out hi)) i := by
              rw [hPosG_vr3 hi, hHomVert_bary, hHomVert_bary, if_neg hm_nehi, if_neg hhi_nei.symm]
            have hCh_eq : ∀ u ∈ ridgeChain lo hi,
                fc1sbStdBary (pos_G (Fin.castAdd 12 u)) m_star =
                fc1sbStdBary (pos_G (Fin.castAdd 12 u)) i := by
              intro u hu
              obtain ⟨_, _, _, h_other, _, _⟩ := hRidge_vert_bary hlt hu
              rw [hPosG_cast u, h_other m_star hm_nelo hm_nehi,
                h_other i hlo_nei.symm hhi_nei.symm]
            rcases hf_lat with ⟨s, _, rfl⟩ | rfl
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl
              · exact hVr3_lo
              · exact hCh_eq _ (List.getElem_mem _)
              · exact hCh_eq _ (List.getElem_mem _)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl
              · exact hVr3_lo
              · exact hCh_eq _ (List.getElem_mem _)
              · exact hVr3_hi
          · cases hf_lat
        dsimp [gLat]; rw [hEq_bary]; ring

    
    have hInsert_gauge : ∀ {f : Finset (Fin (N_out + 12))}, f ∈ sectorBdryFinsets i →
        ∀ {w : Fin (N_out + 12) → ℝ}, w ∈ zhSimplexCarrier (N_out + 12) (insert c_v f) →
        frustGauge i (graftMap w) = 1 - w c_v ∧ graftMap w ∈ sectorFrust i := by
      intro f hf w ⟨hw_nn, hw_sum, hw_supp⟩
      obtain ⟨hInFrust, g_act, hg_act_mem, hg_act_one⟩ := hBdryFinset_active f hf
      have herase_sum : ∑ v ∈ Finset.univ.erase c_v, w v = 1 - w c_v := by
        have h := Finset.add_sum_erase Finset.univ w (Finset.mem_univ c_v)
        linarith
      have hFunc_le : ∀ g ∈ fiveFuncs, g (graftMap w) ≤ 1 - w c_v := by
        intro g hg
        rw [hFunc_graft_sum g hg w hw_sum,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c_v),
          hPosG_cent i, hFunc_cent_zero g hg, mul_zero, zero_add, ← herase_sum]
        refine Finset.sum_le_sum (fun v hv => ?_)
        have hv_ne : v ≠ c_v := (Finset.mem_erase.mp hv).1
        by_cases hvf : v ∈ f
        · have hv_g_le1 : frustGauge i (pos_G v) ≤ 1 :=
            (hGaugeLaws i (pos_G v)).2.2.2.1.mp (hInFrust v hvf)
          have hg_le1 : g (pos_G v) ≤ 1 := by
            dsimp only [frustGauge] at hv_g_le1
            simp only [max_le_iff] at hv_g_le1
            simp only [fiveFuncs, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl
            · exact hv_g_le1.1.1
            · exact hv_g_le1.1.2
            · exact hv_g_le1.2.1
            · exact hv_g_le1.2.2.1
            · exact hv_g_le1.2.2.2
          exact le_trans (mul_le_mul_of_nonneg_left hg_le1 (hw_nn v)) (le_of_eq (mul_one _))
        · have hnot : v ∉ insert c_v f := by simp [hv_ne, hvf]
          rw [hw_supp v hnot, zero_mul]
      have hAct_eq : g_act (graftMap w) = 1 - w c_v := by
        rw [hFunc_graft_sum g_act hg_act_mem w hw_sum,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c_v),
          hPosG_cent i, hFunc_cent_zero g_act hg_act_mem, mul_zero, zero_add, ← herase_sum]
        refine Finset.sum_congr rfl (fun v hv => ?_)
        have hv_ne : v ≠ c_v := (Finset.mem_erase.mp hv).1
        by_cases hvf : v ∈ f
        · rw [hg_act_one v hvf, mul_one]
        · have hnot : v ∉ insert c_v f := by simp [hv_ne, hvf]
          rw [hw_supp v hnot, zero_mul]
      have hGauge_le : frustGauge i (graftMap w) ≤ 1 - w c_v := by
        dsimp only [frustGauge]
        simp only [max_le_iff]
        exact ⟨⟨hFunc_le (gBot i) (by simp [fiveFuncs]),
                hFunc_le (gTop i) (by simp [fiveFuncs])⟩,
               hFunc_le (gLat i o.1) (by simp [fiveFuncs]),
               hFunc_le (gLat i o.2.1) (by simp [fiveFuncs]),
               hFunc_le (gLat i o.2.2) (by simp [fiveFuncs])⟩
      have hAct_le_gauge : g_act (graftMap w) ≤ frustGauge i (graftMap w) := by
        dsimp only [frustGauge]
        simp only [fiveFuncs, List.mem_cons, List.not_mem_nil, or_false] at hg_act_mem
        rcases hg_act_mem with rfl | rfl | rfl | rfl | rfl
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
        · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
      have hGauge_eq : frustGauge i (graftMap w) = 1 - w c_v := by linarith
      have hIn_fr : graftMap w ∈ sectorFrust i :=
        (hGaugeLaws i (graftMap w)).2.2.2.1.mpr (by linarith [hw_nn c_v])
      exact ⟨hGauge_eq, hIn_fr⟩

    refine ⟨?_, ?_, ?_, ?_⟩
    · 
      rintro w_b ⟨f, hf, hw_b⟩
      have hcv_zero : w_b c_v = 0 := hw_b.2.2 c_v (hCent_not_in_bdry i i hf)
      have hw_ins : w_b ∈ zhSimplexCarrier (N_out + 12) (insert c_v f) :=
        ⟨hw_b.1, hw_b.2.1, fun v hv => hw_b.2.2 v (fun hvf => hv (Finset.mem_insert_of_mem hvf))⟩
      obtain ⟨hg_eq, hfr⟩ := hInsert_gauge hf hw_ins
      rw [hcv_zero, sub_zero] at hg_eq
      exact ⟨hcv_zero, hfr, hg_eq⟩
    · 
      rintro w ⟨t, ht, hw⟩
      obtain ⟨f, hf, hf_eq⟩ := (hSectorTetFinset_iff i (zhTetFinset t)).mp ⟨t, ht, rfl⟩
      have hw_ins : w ∈ zhSimplexCarrier (N_out + 12) (insert c_v f) := hf_eq.symm ▸ hw
      obtain ⟨hg_eq, hfr⟩ := hInsert_gauge hf hw_ins
      refine ⟨hfr, hg_eq, ?_, ?_, ?_⟩
      · intro hw_pos m hm
        have hg_lt1 : frustGauge i (graftMap w) < 1 := by linarith
        have hlat_lt1 : gLat i m (graftMap w) < 1 := by
          have hlat_le : gLat i m (graftMap w) ≤ frustGauge i (graftMap w) := by
            dsimp only [frustGauge]
            rcases ho.2.2.2.2.2.2 m with rfl | rfl | rfl | rfl
            · exact False.elim (hm rfl)
            · exact le_trans (le_max_left _ _) (le_max_right _ _)
            · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
            · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
          linarith
        dsimp [gLat] at hlat_lt1
        have hpos_div : 0 < 6 * (fc1sbStdBary (graftMap w) m - fc1sbStdBary (graftMap w) i) /
            (r₃ + r_mid) := by linarith
        have hpos_num : 0 < 6 * (fc1sbStdBary (graftMap w) m - fc1sbStdBary (graftMap w) i) :=
          ((div_pos_iff.mp hpos_div).resolve_right (fun ⟨_, hneg⟩ => by linarith)).1
        linarith
      · intro hw_eq1
        have herase_zero : ∑ v ∈ Finset.univ.erase c_v, w v = 0 := by
          have h := Finset.add_sum_erase Finset.univ w (Finset.mem_univ c_v)
          linarith [hw.2.1]
        have hzero_other : ∀ v ∈ Finset.univ.erase c_v, w v = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hw.1 v)).mp herase_zero
        funext v
        by_cases hv : v = c_v
        · subst hv; simp [hw_eq1]
        · rw [hzero_other v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩), Pi.single_eq_of_ne hv]
      · intro hw_lt1
        let μ₀ : ℝ := 1 - w c_v
        have hμ_pos : 0 < μ₀ := by dsimp [μ₀]; linarith
        have hμ_ne : μ₀ ≠ 0 := ne_of_gt hμ_pos
        let w_b : Fin (N_out + 12) → ℝ := fun v => if v = c_v then 0 else w v / μ₀
        have hwb_in_f : w_b ∈ zhSimplexCarrier (N_out + 12) f := by
          refine ⟨?_, ?_, ?_⟩
          · intro v; dsimp [w_b]; split_ifs
            · exact le_rfl
            · exact div_nonneg (hw.1 v) (le_of_lt hμ_pos)
          · rw [← Finset.add_sum_erase Finset.univ w_b (Finset.mem_univ c_v)]
            have h0 : w_b c_v = 0 := by simp [w_b]
            rw [h0, zero_add]
            have hcongr : ∑ v ∈ Finset.univ.erase c_v, w_b v =
                (∑ v ∈ Finset.univ.erase c_v, w v) / μ₀ := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl (fun v hv => ?_)
              have hne : v ≠ c_v := (Finset.mem_erase.mp hv).1
              simp [w_b, hne]
            have herase_w : ∑ v ∈ Finset.univ.erase c_v, w v = μ₀ := by
              have h := Finset.add_sum_erase Finset.univ w (Finset.mem_univ c_v)
              dsimp [μ₀]; linarith [hw.2.1]
            rw [hcongr, herase_w, div_self hμ_ne]
          · intro v hvf
            dsimp [w_b]
            split_ifs with hvc
            · rfl
            · have hnot : v ∉ insert c_v f := by simp [hvc, hvf]
              rw [hw_ins.2.2 v hnot, zero_div]
        refine ⟨w_b, ⟨f, hf, hwb_in_f⟩, ?_⟩
        funext v
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hvc : v = c_v
        · subst hvc; simp [w_b]
        · simp only [Pi.single_eq_of_ne hvc, mul_zero, zero_add, w_b, if_neg hvc]
          dsimp [μ₀]; field_simp [hμ_ne]
    · 
      refine ⟨egbBotTet r₂ r₃ r_mid pos_V i, ?_, ?_⟩
      · dsimp [egbFrustTets]; simp
      · refine ⟨?_, hSingle_sum c_v, ?_⟩
        · intro v; by_cases hv : v = c_v <;> simp [hv]
        · intro v hv
          have hne : v ≠ c_v := by
            intro heq; subst heq
            apply hv
            dsimp [egbBotTet]
            rw [hOrientFinset]
            exact Finset.mem_insert_self _ _
          exact Pi.single_eq_of_ne hne _
    · 
      rintro w_b ⟨f, hf, hw_b⟩ μ₀ ⟨hμ0, hμ1⟩
      obtain ⟨t, ht, ht_eq⟩ := (hSectorTetFinset_iff i (insert c_v f)).mpr ⟨f, hf, rfl⟩
      refine ⟨t, ht, ?_⟩
      rw [ht_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro v
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hs_nn : 0 ≤ (Pi.single c_v (1 : ℝ) : Fin (N_out + 12) → ℝ) v := by
          by_cases hv : v = c_v <;> simp [hv]
        exact add_nonneg (mul_nonneg (by linarith) hs_nn) (mul_nonneg hμ0 (hw_b.1 v))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSingle_sum, hw_b.2.1, mul_one]
        ring
      · intro v hv
        simp only [Finset.mem_insert, not_or] at hv
        simp [Pi.single_eq_of_ne hv.1, hw_b.2.2 v hv.2]

  
  
  

  
  have hBotFacet :
      (∀ i : Fin 4, ∀ q ∈ sectorFrust i, fc1sbStdBary q i = (1 - r₃) / 4 →
        ∃ w_b ∈ sectorBdryCarrier i, graftMap w_b = q) ∧
      (∀ i₁ i₂ : Fin 4, ∀ w₁ ∈ sectorBdryCarrier i₁, ∀ w₂ ∈ sectorBdryCarrier i₂,
        fc1sbStdBary (graftMap w₁) i₁ = (1 - r₃) / 4 →
        fc1sbStdBary (graftMap w₂) i₂ = (1 - r₃) / 4 →
        graftMap w₁ = graftMap w₂ → w₁ = w₂) := by
    have hr₃_ne : r₃ ≠ 0 := ne_of_gt hr₃_pos
    have hVr3_recov : ∀ (w : Fin (N_out + 12) → ℝ),
        (∑ v : Fin (N_out + 12), w v = 1) →
        (∀ v : Fin (N_out + 12), w v ≠ 0 → ∃ k : Fin 4, v = omfgVr3Vert N_out k) →
        ∀ k : Fin 4, fc1sbStdBary (graftMap w) k = (1 - r₃) / 4 + r₃ * w (omfgVr3Vert N_out k) := by
      intro w hw1 hsupp k
      have hZeroOut : ∀ v : Fin (N_out + 12), v ∉ Finset.univ.image (omfgVr3Vert N_out) → w v = 0 := by
        intro v hv_not
        by_contra hne
        obtain ⟨j, rfl⟩ := hsupp v hne
        exact hv_not (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hSum4 : ∑ j : Fin 4, w (omfgVr3Vert N_out j) = 1 := by
        rw [← Finset.sum_image (fun x _ y _ hxy => hInj_vr3 hxy),
          Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hZeroOut v hv), hw1]
      rw [hGraftBarySum w k hw1,
        ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (omfgVr3Vert N_out)))
          (fun v _ hv => by rw [hZeroOut v hv, zero_mul]),
        Finset.sum_image (fun x _ y _ hxy => hInj_vr3 hxy)]
      have hTerm : ∀ j : Fin 4,
          w (omfgVr3Vert N_out j) * fc1sbStdBary (pos_G (omfgVr3Vert N_out j)) k =
            w (omfgVr3Vert N_out j) * ((1 - r₃) / 4) +
            (if k = j then r₃ * w (omfgVr3Vert N_out j) else 0) := by
        intro j; rw [hPosG_vr3 j, hHomVert_bary r₃ j k]; split_ifs <;> ring
      simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.sum_mul, hSum4, one_mul]
      simp

    have hBot_supp : ∀ (i : Fin 4) {w : Fin (N_out + 12) → ℝ},
        w ∈ sectorBdryCarrier i →
        fc1sbStdBary (graftMap w) i = (1 - r₃) / 4 →
        ∀ v : Fin (N_out + 12), w v ≠ 0 → ∃ k : Fin 4, v = omfgVr3Vert N_out k := by
      intro i w ⟨f, hf, hw⟩ hbi v hv_ne
      have hTerm_nn : ∀ x : Fin (N_out + 12),
          0 ≤ w x * ((1 - r₃) / 4 - fc1sbStdBary (pos_G x) i) := by
        intro x
        by_cases hxf : x ∈ f
        · rcases hBdryVert_class i hf hxf with ⟨k, hki, rfl⟩ | ⟨u, _, rfl, hu_f⟩
          · rw [hPosG_vr3 k, hHomVert_bary r₃ k i, if_neg hki.symm, add_zero, sub_self, mul_zero]
          · rw [hPosG_cast u, hu_f.2]
            exact mul_nonneg (hw.1 _) (by linarith)
        · rw [hw.2.2 x hxf, zero_mul]
      have hSum_zero : ∑ x : Fin (N_out + 12),
          w x * ((1 - r₃) / 4 - fc1sbStdBary (pos_G x) i) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2.1, one_mul,
          ← hGraftBarySum w i hw.2.1, hbi, sub_self]
      have hv_in : v ∈ f := by by_contra hni; exact hv_ne (hw.2.2 v hni)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hTerm_nn x)).mp
        hSum_zero v (Finset.mem_univ v)
      have hb_eq : fc1sbStdBary (pos_G v) i = (1 - r₃) / 4 := by
        rcases mul_eq_zero.mp h0 with hw0 | hd0
        · exact False.elim (hv_ne hw0)
        · linarith
      rcases hBdryVert_class i hf hv_in with ⟨k, _, hk⟩ | ⟨u, _, rfl, hu_f⟩
      · exact ⟨k, hk⟩
      · exfalso; rw [hPosG_cast u, hu_f.2] at hb_eq; linarith

    refine ⟨?_, ?_⟩
    · intro i q hq hqi
      have ho := hOther3_props i
      let o := egbOther3 i
      let a₁ := (fc1sbStdBary q o.1 - (1 - r₃) / 4) / r₃
      let a₂ := (fc1sbStdBary q o.2.1 - (1 - r₃) / 4) / r₃
      let a₃ := (fc1sbStdBary q o.2.2 - (1 - r₃) / 4) / r₃
      have ha1 : 0 ≤ a₁ := div_nonneg (by linarith [hq.2.2 o.1]) (le_of_lt hr₃_pos)
      have ha2 : 0 ≤ a₂ := div_nonneg (by linarith [hq.2.2 o.2.1]) (le_of_lt hr₃_pos)
      have ha3 : 0 ≤ a₃ := div_nonneg (by linarith [hq.2.2 o.2.2]) (le_of_lt hr₃_pos)
      have hsum_q : fc1sbStdBary q i + fc1sbStdBary q o.1 +
          fc1sbStdBary q o.2.1 + fc1sbStdBary q o.2.2 = 1 := by
        have hs := hBary_sum4 q
        have hset : ({i, o.1, o.2.1, o.2.2} : Finset (Fin 4)) = Finset.univ := by
          ext m; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
          exact ho.2.2.2.2.2.2 m
        rw [← hset] at hs
        rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ho.1.symm, ho.2.1.symm, ho.2.2.1.symm⟩),
            Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ho.2.2.2.1, ho.2.2.2.2.2.1⟩),
            Finset.sum_insert (by simp only [Finset.mem_singleton]; exact ho.2.2.2.2.1),
            Finset.sum_singleton] at hs
        linarith
      have hasum : a₁ + a₂ + a₃ = 1 := by
        dsimp [a₁, a₂, a₃]
        field_simp [hr₃_ne]
        linarith
      obtain ⟨hmem_simp, hgm_eq⟩ := hTri3_build
        (omfgVr3Vert N_out o.1) (omfgVr3Vert N_out o.2.1) (omfgVr3Vert N_out o.2.2)
        a₁ a₂ a₃ ha1 ha2 ha3 hasum
      refine ⟨_, ⟨botFinset i, by dsimp [sectorBdryFinsets]; simp, hmem_simp⟩, ?_⟩
      rw [hgm_eq]
      apply hBary_ext
      intro m
      rw [hBary_comb3 a₁ a₂ a₃ _ _ _ m hasum,
        hPosG_vr3 o.1, hPosG_vr3 o.2.1, hPosG_vr3 o.2.2,
        hHomVert_bary, hHomVert_bary, hHomVert_bary]
      rcases ho.2.2.2.2.2.2 m with hm | hm | hm | hm
      · rw [hm, if_neg ho.1.symm, if_neg ho.2.1.symm, if_neg ho.2.2.1.symm, hqi]
        linear_combination ((1 - r₃) / 4) * hasum
      · rw [hm, if_pos rfl, if_neg ho.2.2.2.1, if_neg ho.2.2.2.2.2.1]
        have hlin : a₁ * ((1 - r₃) / 4 + r₃) + a₂ * ((1 - r₃) / 4 + 0) + a₃ * ((1 - r₃) / 4 + 0) =
            (a₁ + a₂ + a₃) * ((1 - r₃) / 4) + a₁ * r₃ := by ring
        rw [hlin, hasum]
        dsimp [a₁]; field_simp [hr₃_ne]; ring
      · rw [hm, if_neg ho.2.2.2.1.symm, if_pos rfl, if_neg ho.2.2.2.2.1]
        have hlin : a₁ * ((1 - r₃) / 4 + 0) + a₂ * ((1 - r₃) / 4 + r₃) + a₃ * ((1 - r₃) / 4 + 0) =
            (a₁ + a₂ + a₃) * ((1 - r₃) / 4) + a₂ * r₃ := by ring
        rw [hlin, hasum]
        dsimp [a₂]; field_simp [hr₃_ne]; ring
      · rw [hm, if_neg ho.2.2.2.2.2.1.symm, if_neg ho.2.2.2.2.1.symm, if_pos rfl]
        have hlin : a₁ * ((1 - r₃) / 4 + 0) + a₂ * ((1 - r₃) / 4 + 0) + a₃ * ((1 - r₃) / 4 + r₃) =
            (a₁ + a₂ + a₃) * ((1 - r₃) / 4) + a₃ * r₃ := by ring
        rw [hlin, hasum]
        dsimp [a₃]; field_simp [hr₃_ne]; ring
    · intro i₁ i₂ w₁ hw₁ w₂ hw₂ hb1 hb2 hEq
      have hs1 := hBot_supp i₁ hw₁ hb1
      have hs2 := hBot_supp i₂ hw₂ hb2
      rcases hw₁ with ⟨_, _, hw1_c⟩
      rcases hw₂ with ⟨_, _, hw2_c⟩
      funext v
      by_cases hvr3 : ∃ k : Fin 4, v = omfgVr3Vert N_out k
      · rcases hvr3 with ⟨k, rfl⟩
        have hr1 := hVr3_recov w₁ hw1_c.2.1 hs1 k
        have hr2 := hVr3_recov w₂ hw2_c.2.1 hs2 k
        rw [hEq] at hr1
        exact mul_left_cancel₀ hr₃_ne (by linarith)
      · have h1 : w₁ v = 0 := by by_contra hne; exact hvr3 (hs1 v hne)
        have h2 : w₂ v = 0 := by by_contra hne; exact hvr3 (hs2 v hne)
        rw [h1, h2]

  
  have hTopFacet :
      (∀ i : Fin 4, ∀ q ∈ omfgHomFace r_mid i,
        ∃ w_b ∈ sectorBdryCarrier i, graftMap w_b = q) ∧
      (∀ i₁ i₂ : Fin 4, ∀ w₁ ∈ sectorBdryCarrier i₁, ∀ w₂ ∈ sectorBdryCarrier i₂,
        fc1sbStdBary (graftMap w₁) i₁ = (1 - r_mid) / 4 →
        fc1sbStdBary (graftMap w₂) i₂ = (1 - r_mid) / 4 →
        graftMap w₁ = graftMap w₂ → w₁ = w₂) := by
    let liftW : (Fin N_out → ℝ) → (Fin (N_out + 12) → ℝ) := fun w₀ v =>
      if hv : v.val < N_out then w₀ ⟨v.val, hv⟩ else 0
    let pullW : (Fin (N_out + 12) → ℝ) → (Fin N_out → ℝ) := fun w u =>
      w (Fin.castAdd 12 u)

    have hLift_cast : ∀ (w₀ : Fin N_out → ℝ) (u : Fin N_out),
        liftW w₀ (Fin.castAdd 12 u) = w₀ u := by
      intro w₀ u
      have hu : (Fin.castAdd 12 u).val < N_out := u.isLt
      dsimp only [liftW]
      rw [dif_pos hu]
      rfl

    have hLift_natAdd : ∀ (w₀ : Fin N_out → ℝ) (j : Fin 12),
        liftW w₀ (Fin.natAdd N_out j) = 0 := by
      intro w₀ j
      have hn : ¬ (Fin.natAdd N_out j).val < N_out := by dsimp [Fin.natAdd]; omega
      dsimp only [liftW]
      rw [dif_neg hn]

    have hLift_graft : ∀ w₀ : Fin N_out → ℝ,
        graftMap (liftW w₀) = Fintype.linearCombination ℝ pos_V w₀ := by
      intro w₀
      simp only [graftMap, Fintype.linearCombination_apply]
      rw [Fin.sum_univ_add]
      have h1 : ∑ u : Fin N_out, liftW w₀ (Fin.castAdd 12 u) • pos_G (Fin.castAdd 12 u) =
          ∑ u : Fin N_out, w₀ u • pos_V u := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [hLift_cast, hPosG_cast]
      have h2 : ∑ j : Fin 12, liftW w₀ (Fin.natAdd N_out j) • pos_G (Fin.natAdd N_out j) = 0 := by
        simp [hLift_natAdd]
      rw [h1, h2, add_zero]

    have hPull_collapse : ∀ (i : Fin 4) {w : Fin (N_out + 12) → ℝ},
        w ∈ sectorBdryCarrier i →
        fc1sbStdBary (graftMap w) i = (1 - r_mid) / 4 →
        liftW (pullW w) = w ∧
        (∃ τ ∈ topTris i, pullW w ∈ zhSimplexCarrier N_out (pbtcTriFinset τ)) ∧
        Fintype.linearCombination ℝ pos_V (pullW w) = graftMap w := by
      intro i w ⟨f, hf, hw⟩ hbi
      have hTerm_nn : ∀ x : Fin (N_out + 12),
          0 ≤ w x * (fc1sbStdBary (pos_G x) i - (1 - r_mid) / 4) := by
        intro x
        by_cases hxf : x ∈ f
        · rcases hBdryVert_class i hf hxf with ⟨k, hki, rfl⟩ | ⟨u, _, rfl, hu_f⟩
          · rw [hPosG_vr3 k, hHomVert_bary r₃ k i, if_neg hki.symm]
            exact mul_nonneg (hw.1 _) (by linarith)
          · rw [hPosG_cast u, hu_f.2, sub_self, mul_zero]
        · rw [hw.2.2 x hxf, zero_mul]
      have hSum_zero : ∑ x : Fin (N_out + 12),
          w x * (fc1sbStdBary (pos_G x) i - (1 - r_mid) / 4) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2.1, one_mul,
          ← hGraftBarySum w i hw.2.1, hbi, sub_self]
      have hZero_ge_N : ∀ v : Fin (N_out + 12), ¬ v.val < N_out → w v = 0 := by
        intro v hv_ge
        by_contra hne
        have hv_in : v ∈ f := by by_contra hni; exact hne (hw.2.2 v hni)
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hTerm_nn x)).mp
          hSum_zero v (Finset.mem_univ v)
        have hb_eq : fc1sbStdBary (pos_G v) i = (1 - r_mid) / 4 := by
          rcases mul_eq_zero.mp h0 with hw0 | hd0
          · exact False.elim (hne hw0)
          · linarith
        rcases hBdryVert_class i hf hv_in with ⟨k, hki, rfl⟩ | ⟨u, _, rfl, _⟩
        · rw [hPosG_vr3 k, hHomVert_bary r₃ k i, if_neg hki.symm] at hb_eq
          linarith
        · exact hv_ge u.isLt
      have hLiftPull : liftW (pullW w) = w := by
        funext v
        dsimp [liftW, pullW]
        split_ifs with hv
        · congr 1
        · exact (hZero_ge_N v hv).symm
      have hPull_sum : ∑ u : Fin N_out, pullW w u = 1 := by
        have hs := hw.2.1
        rw [Fin.sum_univ_add] at hs
        have htail : ∑ j : Fin 12, w (Fin.natAdd N_out j) = 0 := by
          refine Finset.sum_eq_zero (fun j _ => hZero_ge_N _ ?_)
          dsimp [Fin.natAdd]; omega
        rw [htail, add_zero] at hs
        exact hs
      have hEx_tau : ∃ τ ∈ topTris i, pullW w ∈ zhSimplexCarrier N_out (pbtcTriFinset τ) := by
        dsimp only [sectorBdryFinsets] at hf
        simp only [List.append_assoc, List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap] at hf
        rcases hf with rfl | ⟨τ, hτ, rfl⟩ | ⟨⟨lo, hi⟩, hp, hf_lat⟩
        · exfalso
          have hall0 : ∀ v : Fin (N_out + 12), w v = 0 := by
            intro v
            by_cases hv : v.val < N_out
            · refine hw.2.2 v ?_
              dsimp [botFinset]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨?_, ?_, ?_⟩ <;> { intro heq; rw [heq] at hv; dsimp [omfgVr3Vert] at hv; omega }
            · exact hZero_ge_N v hv
          have hs := hw.2.1
          simp [hall0] at hs
        · refine ⟨τ, hτ, fun u => hw.1 _, hPull_sum, ?_⟩
          intro u hu
          refine hw.2.2 (Fin.castAdd 12 u) ?_
          dsimp [topTriFinset3]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          exact ⟨fun h => hu.1 (Fin.castAdd_injective N_out 12 h),
                 fun h => hu.2.1 (Fin.castAdd_injective N_out 12 h),
                 fun h => hu.2.2 (Fin.castAdd_injective N_out 12 h)⟩
        · rcases (hRidgePairs_iff i lo hi).mp hp with ⟨hlt, hlo_ne, hhi_ne⟩
          have hr_spec := hRidge_spec lo hi hlt
          have hch_len : 2 ≤ (ridgeChain lo hi).length := hr_spec.1
          dsimp only [trapFanFinsets] at hf_lat
          rw [dif_pos hch_len] at hf_lat
          simp only [List.mem_append, List.mem_map, List.mem_singleton] at hf_lat
          rcases hf_lat with ⟨s, _, rfl⟩ | rfl
          · have hs1 : s.val + 1 < (ridgeChain lo hi).length := Nat.add_lt_of_lt_sub s.isLt
            obtain ⟨τ, hτ, hsub⟩ := hr_spec.2.2.2.2.2.2 i hlo_ne.symm hhi_ne.symm s.val hs1
            refine ⟨τ, hτ, fun u => hw.1 _, hPull_sum, ?_⟩
            intro u hu_not
            refine hw.2.2 (Fin.castAdd 12 u) ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨hCast_ne_vr3 u lo, ?_, ?_⟩
            · intro h
              have heq := Fin.castAdd_injective N_out 12 h
              exact hu_not (hsub (by simp [heq]))
            · intro h
              have heq := Fin.castAdd_injective N_out 12 h
              exact hu_not (hsub (by simp [heq]))
          · let s_last := (ridgeChain lo hi).length - 2
            have hs_last1 : s_last + 1 < (ridgeChain lo hi).length := by dsimp [s_last]; omega
            obtain ⟨τ, hτ, hsub⟩ := hr_spec.2.2.2.2.2.2 i hlo_ne.symm hhi_ne.symm s_last hs_last1
            refine ⟨τ, hτ, fun u => hw.1 _, hPull_sum, ?_⟩
            intro u hu_not
            refine hw.2.2 (Fin.castAdd 12 u) ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨hCast_ne_vr3 u lo, ?_, hCast_ne_vr3 u hi⟩
            intro h
            have heq := Fin.castAdd_injective N_out 12 h
            have hidx_eq : s_last + 1 = (ridgeChain lo hi).length - 1 := by dsimp [s_last]; omega
            have hmem_pair : u ∈ ({(ridgeChain lo hi)[s_last]'(Nat.lt_of_succ_lt hs_last1),
                (ridgeChain lo hi)[s_last + 1]'hs_last1} : Finset (Fin N_out)) := by
              rw [heq]; simp [hidx_eq]
            exact hu_not (hsub hmem_pair)
      refine ⟨hLiftPull, hEx_tau, ?_⟩
      rw [← hLift_graft (pullW w), hLiftPull]

    refine ⟨?_, ?_⟩
    · intro i q hq
      have hcov := (hTop_spec i).2.2.2
      have hq_mem : q ∈ ⋃ τ ∈ topTris i,
          Fintype.linearCombination ℝ pos_V '' zhSimplexCarrier N_out (pbtcTriFinset τ) := by
        rwa [hcov]
      simp only [Set.mem_iUnion, Set.mem_image] at hq_mem
      rcases hq_mem with ⟨τ, hτ, w₀, hw₀, rfl⟩
      refine ⟨liftW w₀, ⟨topTriFinset3 τ, ?_, ?_⟩, hLift_graft w₀⟩
      · simp only [sectorBdryFinsets, List.singleton_append, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨τ, hτ, rfl⟩)
      · refine ⟨?_, ?_, ?_⟩
        · intro v; dsimp [liftW]; split_ifs with hv
          · exact hw₀.1 ⟨v.val, hv⟩
          · exact le_rfl
        · rw [Fin.sum_univ_add]
          simp only [hLift_cast, hLift_natAdd, Finset.sum_const_zero, add_zero, hw₀.2.1]
        · intro v hv_not
          dsimp [liftW]
          split_ifs with hv
          · refine hw₀.2.2 ⟨v.val, hv⟩ ?_
            intro hm
            apply hv_not
            dsimp [topTriFinset3]
            simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with h | h | h
            · left; ext; simpa using congrArg Fin.val h
            · right; left; ext; simpa using congrArg Fin.val h
            · right; right; ext; simpa using congrArg Fin.val h
          · rfl
    · intro i₁ i₂ w₁ hw₁ w₂ hw₂ hb1 hb2 hEq
      obtain ⟨hLP1, ⟨τ₁, hτ₁, hp1⟩, hgm1⟩ := hPull_collapse i₁ hw₁ hb1
      obtain ⟨hLP2, ⟨τ₂, hτ₂, hp2⟩, hgm2⟩ := hPull_collapse i₂ hw₂ hb2
      have hPullEq : pullW w₁ = pullW w₂ :=
        hTop_inj ⟨i₁, τ₁, hτ₁, hp1⟩ ⟨i₂, τ₂, hτ₂, hp2⟩ (by rw [hgm1, hgm2, hEq])
      rw [← hLP1, ← hLP2, hPullEq]

  
  have hLatCollapse : ∀ (i m_star : Fin 4), i ≠ m_star →
      let lo := (compRidge i m_star).1
      let hi := (compRidge i m_star).2
      lo < hi ∧
      compRidge m_star i = (lo, hi) ∧
      trapCarrier lo hi ⊆ sectorBdryCarrier i ∧
      (∀ q ∈ sectorFrust i, fc1sbStdBary q m_star = fc1sbStdBary q i → q ∈ trapSet lo hi) ∧
      (∀ w_b ∈ sectorBdryCarrier i,
        (1 - r_mid) / 4 < fc1sbStdBary (graftMap w_b) i →
        fc1sbStdBary (graftMap w_b) i < (1 - r₃) / 4 →
        fc1sbStdBary (graftMap w_b) m_star = fc1sbStdBary (graftMap w_b) i →
        w_b ∈ trapCarrier lo hi) := by
    intro i m_star hne_im
    obtain ⟨hlt, hsymm, hlo_i, hhi_i, hlo_m, hhi_m, hFour⟩ := hCompRidge_props i m_star hne_im
    let lo := (compRidge i m_star).1
    let hi := (compRidge i m_star).2
    have hp_mem : (lo, hi) ∈ egbRidgePairs i :=
      (hRidgePairs_iff i lo hi).mpr ⟨hlt, hlo_i, hhi_i⟩
    have hSub_bdry : trapCarrier lo hi ⊆ sectorBdryCarrier i := by
      rintro w ⟨f, hf, hw⟩
      refine ⟨f, ?_, hw⟩
      simp only [sectorBdryFinsets, List.singleton_append, List.mem_cons, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨(lo, hi), hp_mem, hf⟩
    have hIn_trap : ∀ q ∈ sectorFrust i,
        fc1sbStdBary q m_star = fc1sbStdBary q i → q ∈ trapSet lo hi := by
      intro q hq hqm
      refine ⟨fc1sbStdBary q i, hq.1, hq.2.1, hq.2.2 lo, hq.2.2 hi, ?_⟩
      intro m hmlo hmhi
      rcases hFour m with rfl | rfl | rfl | rfl
      · rfl
      · exact hqm
      · exact False.elim (hmlo rfl)
      · exact False.elim (hmhi rfl)
    refine ⟨hlt, hsymm, hSub_bdry, hIn_trap, ?_⟩
    rintro w_b ⟨f, hf, hw_b⟩ hgt_mid hlt_r3 hqm_eq
    dsimp only [sectorBdryFinsets] at hf
    simp only [List.append_assoc, List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap] at hf
    rcases hf with rfl | ⟨τ, hτ, rfl⟩ | ⟨⟨lo', hi'⟩, hp', hf_lat⟩
    · 
      exfalso
      have hbi : fc1sbStdBary (graftMap w_b) i = (1 - r₃) / 4 := by
        rw [hGraftBarySum w_b i hw_b.2.1]
        have ht : ∀ v : Fin (N_out + 12),
            w_b v * fc1sbStdBary (pos_G v) i = w_b v * ((1 - r₃) / 4) := by
          intro v
          by_cases hvf : v ∈ botFinset i
          · have ho := hOther3_props i
            dsimp [botFinset] at hvf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
            rcases hvf with rfl | rfl | rfl
            · rw [hPosG_vr3, hHomVert_bary, if_neg ho.1.symm, add_zero]
            · rw [hPosG_vr3, hHomVert_bary, if_neg ho.2.1.symm, add_zero]
            · rw [hPosG_vr3, hHomVert_bary, if_neg ho.2.2.1.symm, add_zero]
          · rw [hw_b.2.2 v hvf, zero_mul, zero_mul]
        simp_rw [ht, ← Finset.sum_mul, hw_b.2.1, one_mul]
      linarith
    · 
      exfalso
      have hτ_spec := (hTop_spec i).2.2.1 τ hτ
      have hbi : fc1sbStdBary (graftMap w_b) i = (1 - r_mid) / 4 := by
        rw [hGraftBarySum w_b i hw_b.2.1]
        have ht : ∀ v : Fin (N_out + 12),
            w_b v * fc1sbStdBary (pos_G v) i = w_b v * ((1 - r_mid) / 4) := by
          intro v
          by_cases hvf : v ∈ topTriFinset3 τ
          · dsimp [topTriFinset3] at hvf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
            rcases hvf with rfl | rfl | rfl
            · rw [hPosG_cast, (hτ_spec.2.2 τ.1 (by simp [pbtcTriFinset])).2]
            · rw [hPosG_cast, (hτ_spec.2.2 τ.2.1 (by simp [pbtcTriFinset])).2]
            · rw [hPosG_cast, (hτ_spec.2.2 τ.2.2 (by simp [pbtcTriFinset])).2]
          · rw [hw_b.2.2 v hvf, zero_mul, zero_mul]
        simp_rw [ht, ← Finset.sum_mul, hw_b.2.1, one_mul]
      linarith
    · 
      by_cases hp_eq : (lo', hi') = (lo, hi)
      · rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
        exact ⟨f, hf_lat, hw_b⟩
      · 
        obtain ⟨m', k_star, hm'_i, hm'_lo', hm'_hi', hk_i, hk_m, hk_m', hk_lohi, hFour_k⟩ :=
          hCornerSplit4 i m_star lo' hi' hne_im hp' hp_eq
        rcases (hRidgePairs_iff i lo' hi').mp hp' with ⟨hlt', hlo'_i, hhi'_i⟩
        have hf_in_bdry : f ∈ sectorBdryFinsets i := by
          simp only [sectorBdryFinsets, List.singleton_append, List.mem_cons, List.mem_append, List.mem_flatMap]
          exact Or.inr ⟨(lo', hi'), hp', hf_lat⟩
        
        have hf_bary_props : ∀ v ∈ f,
            fc1sbStdBary (pos_G v) i ≤ fc1sbStdBary (pos_G v) m_star ∧
            fc1sbStdBary (pos_G v) m' = fc1sbStdBary (pos_G v) i := by
          intro v hv
          dsimp only [trapFanFinsets] at hf_lat
          split_ifs at hf_lat with hch'
          · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hf_lat
            have hVr3_p : ∀ {k : Fin 4}, k ≠ i → k ≠ m' →
                fc1sbStdBary (pos_G (omfgVr3Vert N_out k)) i ≤
                  fc1sbStdBary (pos_G (omfgVr3Vert N_out k)) m_star ∧
                fc1sbStdBary (pos_G (omfgVr3Vert N_out k)) m' =
                  fc1sbStdBary (pos_G (omfgVr3Vert N_out k)) i := by
              intro k hki hkm'
              rw [hPosG_vr3 k, hHomVert_bary, hHomVert_bary, hHomVert_bary,
                if_neg hki.symm, if_neg hkm'.symm]
              refine ⟨?_, rfl⟩
              split_ifs <;> linarith
            have hCh_p : ∀ u ∈ ridgeChain lo' hi',
                fc1sbStdBary (pos_G (Fin.castAdd 12 u)) i ≤
                  fc1sbStdBary (pos_G (Fin.castAdd 12 u)) m_star ∧
                fc1sbStdBary (pos_G (Fin.castAdd 12 u)) m' =
                  fc1sbStdBary (pos_G (Fin.castAdd 12 u)) i := by
              intro u hu
              obtain ⟨_, θ, hθ, h_other, h_hi', h_lo'⟩ := hRidge_vert_bary hlt' hu
              rw [hPosG_cast u]
              have hi_val := h_other i hlo'_i.symm hhi'_i.symm
              have hm'_val := h_other m' hm'_lo' hm'_hi'
              refine ⟨?_, hm'_val.trans hi_val.symm⟩
              rw [hi_val]
              by_cases hml : m_star = lo'
              · subst hml; rw [h_lo']; nlinarith [hθ.2]
              · by_cases hmh : m_star = hi'
                · subst hmh; rw [h_hi']; nlinarith [hθ.1]
                · rw [h_other m_star hml hmh]
            rcases hf_lat with ⟨s, _, rfl⟩ | rfl
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl
              · exact hVr3_p hlo'_i hm'_lo'.symm
              · exact hCh_p _ (List.getElem_mem _)
              · exact hCh_p _ (List.getElem_mem _)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl
              · exact hVr3_p hlo'_i hm'_lo'.symm
              · exact hCh_p _ (List.getElem_mem _)
              · exact hVr3_p hhi'_i hm'_hi'.symm
          · cases hf_lat
        
        have hTerm_nn : ∀ x : Fin (N_out + 12),
            0 ≤ w_b x * (fc1sbStdBary (pos_G x) m_star - fc1sbStdBary (pos_G x) i) := by
          intro x
          by_cases hxf : x ∈ f
          · exact mul_nonneg (hw_b.1 x) (sub_nonneg.mpr (hf_bary_props x hxf).1)
          · rw [hw_b.2.2 x hxf, zero_mul]
        have hSum_zero : ∑ x : Fin (N_out + 12),
            w_b x * (fc1sbStdBary (pos_G x) m_star - fc1sbStdBary (pos_G x) i) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib,
            ← hGraftBarySum w_b m_star hw_b.2.1, ← hGraftBarySum w_b i hw_b.2.1, hqm_eq, sub_self]
        have hActive_vert : ∀ v : Fin (N_out + 12), w_b v ≠ 0 →
            v = omfgVr3Vert N_out k_star ∨
            ∃ u ∈ V_mid, v = Fin.castAdd 12 u ∧ pos_V u = wtHomTetVert r_mid k_star := by
          intro v hv_ne
          have hv_in : v ∈ f := by by_contra hni; exact hv_ne (hw_b.2.2 v hni)
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hTerm_nn x)).mp
            hSum_zero v (Finset.mem_univ v)
          have h_mstar_eq : fc1sbStdBary (pos_G v) m_star = fc1sbStdBary (pos_G v) i := by
            rcases mul_eq_zero.mp h0 with hw0 | hd0
            · exact False.elim (hv_ne hw0)
            · linarith
          have h_m'_eq : fc1sbStdBary (pos_G v) m' = fc1sbStdBary (pos_G v) i :=
            (hf_bary_props v hv_in).2
          rcases hBdryVert_class i hf_in_bdry hv_in with ⟨k, hki, rfl⟩ | ⟨u, hu_V, rfl, hu_f⟩
          · left
            rw [hPosG_vr3 k, hHomVert_bary, hHomVert_bary, if_neg hki.symm] at h_mstar_eq h_m'_eq
            have hkm_star : k ≠ m_star := by
              intro h; subst h; rw [if_pos rfl] at h_mstar_eq; linarith
            have hkm' : k ≠ m' := by
              intro h; subst h; rw [if_pos rfl] at h_m'_eq; linarith
            rcases hFour_k k with rfl | rfl | rfl | rfl
            · exact False.elim (hki rfl)
            · exact False.elim (hkm_star rfl)
            · exact False.elim (hkm' rfl)
            · rfl
          · right
            refine ⟨u, hu_V, rfl, ?_⟩
            rw [hPosG_cast u] at h_mstar_eq h_m'_eq
            have hi_eq := hu_f.2
            have hsum_u := hBary_sum4 (pos_V u)
            have hset : ({i, m_star, m', k_star} : Finset (Fin 4)) = Finset.univ := by
              ext m; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
              exact hFour_k m
            rw [← hset] at hsum_u
            rw [Finset.sum_insert (by simp [hne_im, hm'_i.symm, hk_i.symm]),
                Finset.sum_insert (by
                  have hm_ne_m' : m_star ≠ m' := by
                    intro h; subst h
                    exact hp_eq (by
                      have h1 := (hCompRidge_props i m_star hne_im).2.2.2.2.2.2
                      ext <;> {
                        rcases (hRidgePairs_iff i lo' hi').mp hp' with ⟨_, _, _⟩
                        revert hne_im hp' hp_eq hm'_lo' hm'_hi'
                        fin_cases i <;> fin_cases m_star <;> fin_cases lo' <;> fin_cases hi' <;> decide })
                  simp [hm_ne_m', hk_m.symm]),
                Finset.sum_insert (by simp [hk_m'.symm]),
                Finset.sum_singleton] at hsum_u
            apply hBary_ext
            intro m
            rw [hHomVert_bary r_mid k_star m]
            rcases hFour_k m with rfl | rfl | rfl | rfl
            · rw [if_neg hk_i.symm]; linarith
            · rw [if_neg hk_m.symm]; linarith
            · rw [if_neg hk_m'.symm]; linarith
            · rw [if_pos rfl]; linarith
        
        let ch := ridgeChain lo hi
        obtain ⟨hch_len, _, hch_mem, hch_first, hch_last, _, _⟩ := hRidge_spec lo hi hlt
        have hch_len' : 2 ≤ ch.length := hch_len
        have hch_pos : 0 < ch.length := by omega
        have hm_lt_ch : ch.length - 1 < ch.length := by omega
        rcases hk_lohi with hk_lo | hk_hi
        · 
          have hch0_V : ch[0]'hch_pos ∈ V_mid := ((hch_mem _).mp (List.getElem_mem hch_pos)).1
          have hch0_pos : pos_V (ch[0]'hch_pos) = wtHomTetVert r_mid lo := hch_first hch_pos
          let f_seg0 : Finset (Fin (N_out + 12)) :=
            {omfgVr3Vert N_out lo,
             Fin.castAdd 12 (ch[0]'hch_pos),
             Fin.castAdd 12 (ch[1]'(by omega))}
          refine ⟨f_seg0, ?_, hw_b.1, hw_b.2.1, ?_⟩
          · dsimp only [trapFanFinsets, ch]; rw [dif_pos hch_len]
            exact List.mem_append_left _
              (List.mem_map.mpr ⟨⟨0, Nat.sub_pos_of_lt hch_len⟩, List.mem_finRange _, rfl⟩)
          · intro v hv_not
            by_contra hne
            rcases hActive_vert v hne with rfl | ⟨u, hu_V, rfl, hu_pos⟩
            · have hlo_eq : k_star = lo := hk_lo
              rw [hlo_eq] at hv_not
              exact hv_not (by simp [f_seg0])
            · have hlo_eq : k_star = lo := hk_lo
              rw [hlo_eq, ← hch0_pos] at hu_pos
              have hu_eq : u = ch[0]'hch_pos := hInj_V hu_V hch0_V hu_pos
              subst hu_eq
              exact hv_not (by simp [f_seg0])
        · 
          have hchL_V : ch[ch.length - 1]'hm_lt_ch ∈ V_mid :=
            ((hch_mem _).mp (List.getElem_mem hm_lt_ch)).1
          have hchL_pos : pos_V (ch[ch.length - 1]'hm_lt_ch) = wtHomTetVert r_mid hi :=
            hch_last hm_lt_ch
          let f_cap : Finset (Fin (N_out + 12)) :=
            {omfgVr3Vert N_out lo,
             Fin.castAdd 12 (ch[ch.length - 1]'hm_lt_ch),
             omfgVr3Vert N_out hi}
          refine ⟨f_cap, ?_, hw_b.1, hw_b.2.1, ?_⟩
          · dsimp only [trapFanFinsets, ch]; rw [dif_pos hch_len]
            exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
          · intro v hv_not
            by_contra hne
            rcases hActive_vert v hne with rfl | ⟨u, hu_V, rfl, hu_pos⟩
            · have hhi_eq : k_star = hi := hk_hi
              rw [hhi_eq] at hv_not
              exact hv_not (by simp [f_cap])
            · have hhi_eq : k_star = hi := hk_hi
              rw [hhi_eq, ← hchL_pos] at hu_pos
              have hu_eq : u = ch[ch.length - 1]'hm_lt_ch := hInj_V hu_V hchL_V hu_pos
              subst hu_eq
              exact hv_not (by simp [f_cap])

  
  
  

  
  have hBdryInjGlobal : ∀ (i₁ i₂ : Fin 4) {w₁ w₂ : Fin (N_out + 12) → ℝ},
      w₁ ∈ sectorBdryCarrier i₁ →
      w₂ ∈ sectorBdryCarrier i₂ →
      graftMap w₁ = graftMap w₂ →
      w₁ = w₂ := by
    intro i₁ i₂ w₁ w₂ hw₁ hw₂ hEq
    obtain ⟨_, hfr₁, hg₁⟩ := (hConeReadout i₁).1 w₁ hw₁
    obtain ⟨_, hfr₂, _⟩ := (hConeReadout i₂).1 w₂ hw₂
    let q := graftMap w₁
    have hq2 : graftMap w₂ = q := hEq.symm
    have hle12 : fc1sbStdBary q i₁ ≤ fc1sbStdBary q i₂ := hfr₁.2.2 i₂
    have hle21 : fc1sbStdBary q i₂ ≤ fc1sbStdBary q i₁ := by
      have h := hfr₂.2.2 i₁; rwa [hq2] at h
    have hbi_eq : fc1sbStdBary q i₁ = fc1sbStdBary q i₂ := le_antisymm hle12 hle21
    rcases lt_or_eq_of_le hfr₁.1 with hgt_mid | heq_mid
    · rcases lt_or_eq_of_le hfr₁.2.1 with hlt_r3 | heq_r3
      · 
        by_cases hi12 : i₁ = i₂
        · subst hi12
          have hact := (hGaugeLaws i₁ q).2.2.2.2 ⟨hg₁, hfr₁⟩
          rcases hact with hbot | htop | ⟨m_star, hm_ne, hm_eq⟩
          · linarith
          · linarith [htop.2]
          · obtain ⟨hlt_lh, _, _, _, hcoll⟩ := hLatCollapse i₁ m_star hm_ne.symm
            have hw1_tr : w₁ ∈ trapCarrier (compRidge i₁ m_star).1 (compRidge i₁ m_star).2 :=
              hcoll w₁ hw₁ hgt_mid hlt_r3 hm_eq
            have hw2_tr : w₂ ∈ trapCarrier (compRidge i₁ m_star).1 (compRidge i₁ m_star).2 :=
              hcoll w₂ hw₂ (by rwa [hq2]) (by rwa [hq2]) (by rwa [hq2])
            exact (hTrapBij _ _ hlt_lh).1 hw1_tr hw2_tr hEq
        · obtain ⟨hlt_lh, hsymm_lh, _, _, hcoll1⟩ := hLatCollapse i₁ i₂ hi12
          obtain ⟨_, _, _, _, hcoll2⟩ := hLatCollapse i₂ i₁ (Ne.symm hi12)
          have hw1_tr : w₁ ∈ trapCarrier (compRidge i₁ i₂).1 (compRidge i₁ i₂).2 :=
            hcoll1 w₁ hw₁ hgt_mid hlt_r3 hbi_eq.symm
          have hw2_tr : w₂ ∈ trapCarrier (compRidge i₁ i₂).1 (compRidge i₁ i₂).2 := by
            have h := hcoll2 w₂ hw₂ (by rw [hq2, ← hbi_eq]; exact hgt_mid)
              (by rw [hq2, ← hbi_eq]; exact hlt_r3) (by rw [hq2]; exact hbi_eq)
            rwa [hsymm_lh] at h
          exact (hTrapBij _ _ hlt_lh).1 hw1_tr hw2_tr hEq
      · 
        exact hBotFacet.2 i₁ i₂ w₁ hw₁ w₂ hw₂ heq_r3 (by rw [hq2, ← hbi_eq, heq_r3]) hEq
    · 
      exact hTopFacet.2 i₁ i₂ w₁ hw₁ w₂ hw₂ heq_mid.symm
        (by rw [hq2, ← hbi_eq, heq_mid.symm]) hEq

  
  have hGlobalInj : Set.InjOn graftMap frustCarrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    obtain ⟨i₁, hsc₁⟩ := (hFrustCarrier_iff w₁).mp hw₁
    obtain ⟨i₂, hsc₂⟩ := (hFrustCarrier_iff w₂).mp hw₂
    obtain ⟨hfr₁, hg₁, hstrict₁, hapex₁, hnorm₁⟩ := (hConeReadout i₁).2.1 w₁ hsc₁
    obtain ⟨hfr₂, hg₂, hstrict₂, hapex₂, hnorm₂⟩ := (hConeReadout i₂).2.1 w₂ hsc₂
    by_cases hi12 : i₁ = i₂
    · subst hi12
      let c_v := omfgCentVert N_out i₁
      have hcv_eq : w₁ c_v = w₂ c_v := by
        rw [hEq] at hg₁
        linarith
      have hcv_le1 : w₁ c_v ≤ 1 := by
        have hnn := (hGaugeLaws i₁ (graftMap w₁)).1
        linarith
      rcases lt_or_eq_of_le hcv_le1 with hcv_lt1 | hcv_eq1
      · obtain ⟨wb₁, hwb₁, hw1_decomp⟩ := hnorm₁ hcv_lt1
        obtain ⟨wb₂, hwb₂, hw2_decomp⟩ := hnorm₂ (hcv_eq ▸ hcv_lt1)
        have hμ_ne : (1 - w₁ c_v : ℝ) ≠ 0 := by linarith
        have hgm_eq : graftMap wb₁ = graftMap wb₂ := by
          have h1 : graftMap w₁ =
              w₁ c_v • graftMap (Pi.single c_v 1) + (1 - w₁ c_v) • graftMap wb₁ := by
            conv_lhs => rw [hw1_decomp]
            simp only [map_add, map_smul]; rfl
          have h2 : graftMap w₂ =
              w₁ c_v • graftMap (Pi.single c_v 1) + (1 - w₁ c_v) • graftMap wb₂ := by
            conv_lhs => rw [hw2_decomp]
            rw [← hcv_eq]
            simp only [map_add, map_smul]; rfl
          rw [h1, h2, add_right_inj] at hEq
          exact (smul_right_inj hμ_ne).mp hEq
        have hwb_eq : wb₁ = wb₂ := hBdryInjGlobal i₁ i₁ hwb₁ hwb₂ hgm_eq
        rw [hw1_decomp, hw2_decomp, ← hcv_eq, hwb_eq]
      · rw [hapex₁ hcv_eq1, hapex₂ (hcv_eq.symm.trans hcv_eq1)]
    · 
      have hle12 : fc1sbStdBary (graftMap w₁) i₁ ≤ fc1sbStdBary (graftMap w₁) i₂ := hfr₁.2.2 i₂
      have hle21 : fc1sbStdBary (graftMap w₁) i₂ ≤ fc1sbStdBary (graftMap w₁) i₁ := by
        have h := hfr₂.2.2 i₁; rwa [← hEq] at h
      have hw1_nn : 0 ≤ w₁ (omfgCentVert N_out i₁) := by
        rcases hsc₁ with ⟨_, _, hw⟩; exact hw.1 _
      have hw2_nn : 0 ≤ w₂ (omfgCentVert N_out i₂) := by
        rcases hsc₂ with ⟨_, _, hw⟩; exact hw.1 _
      have hw1_zero : w₁ (omfgCentVert N_out i₁) = 0 := by
        rcases lt_or_eq_of_le hw1_nn with hpos | h0
        · exfalso; linarith [hstrict₁ hpos i₂ (Ne.symm hi12)]
        · exact h0.symm
      have hw2_zero : w₂ (omfgCentVert N_out i₂) = 0 := by
        rcases lt_or_eq_of_le hw2_nn with hpos | h0
        · exfalso
          have hlt_b := hstrict₂ hpos i₁ hi12
          rw [← hEq] at hlt_b
          linarith
        · exact h0.symm
      obtain ⟨wb₁, hwb₁, hw1_eq⟩ := hnorm₁ (by linarith : w₁ (omfgCentVert N_out i₁) < 1)
      obtain ⟨wb₂, hwb₂, hw2_eq⟩ := hnorm₂ (by linarith : w₂ (omfgCentVert N_out i₂) < 1)
      rw [hw1_zero, zero_smul, sub_zero, one_smul, zero_add] at hw1_eq
      rw [hw2_zero, zero_smul, sub_zero, one_smul, zero_add] at hw2_eq
      rw [hw1_eq, hw2_eq]
      exact hBdryInjGlobal i₁ i₂ hwb₁ hwb₂ (by rwa [← hw1_eq, ← hw2_eq])

  
  have hGlobalImg : graftMap '' frustCarrier = wtClosedHomTet r_mid \ wtOpenHomTet r₃ := by
    rw [← hSectorUnion]
    ext u
    simp only [Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨i, hsc⟩ := (hFrustCarrier_iff w).mp hw
      exact ⟨i, ((hConeReadout i).2.1 w hsc).1⟩
    · rintro ⟨i, hu_fr⟩
      let c_i := omfgFrustCent r₃ r_mid i
      let c_v := omfgCentVert N_out i
      let μ₀ := frustGauge i u
      obtain ⟨hμ_nn, hμ_zero_iff, hμ_homog, hμ_sub, _⟩ := hGaugeLaws i u
      have hμ_le1 : μ₀ ≤ 1 := hμ_sub.mp hu_fr
      rcases lt_or_eq_of_le hμ_nn with hμ_pos | hμ_zero
      · have hμ_ne : μ₀ ≠ 0 := ne_of_gt hμ_pos
        let q : R3 := c_i + μ₀⁻¹ • (u - c_i)
        have hq_gauge : frustGauge i q = 1 := by
          dsimp [q]
          rw [hμ_homog μ₀⁻¹ (inv_nonneg.mpr (le_of_lt hμ_pos))]
          exact inv_mul_cancel₀ hμ_ne
        have hq_fr : q ∈ sectorFrust i := (hGaugeLaws i q).2.2.2.1.mpr (le_of_eq hq_gauge)
        have hex_wb : ∃ w_b ∈ sectorBdryCarrier i, graftMap w_b = q := by
          rcases (hGaugeLaws i q).2.2.2.2 ⟨hq_gauge, hq_fr⟩ with hbot | htop | ⟨m_star, hm_ne, hm_eq⟩
          · exact hBotFacet.1 i q hq_fr hbot
          · exact hTopFacet.1 i q htop
          · obtain ⟨hlt_lh, _, hSub_b, hIn_tr, _⟩ := hLatCollapse i m_star hm_ne.symm
            have hq_tr : q ∈ trapSet (compRidge i m_star).1 (compRidge i m_star).2 :=
              hIn_tr q hq_fr hm_eq
            rw [← (hTrapBij _ _ hlt_lh).2] at hq_tr
            rcases hq_tr with ⟨w_b, hw_b, hwb_eq⟩
            exact ⟨w_b, hSub_b hw_b, hwb_eq⟩
        rcases hex_wb with ⟨w_b, hw_b, hgm_wb⟩
        let w := (1 - μ₀) • Pi.single c_v (1 : ℝ) + μ₀ • w_b
        have hw_sc : w ∈ sectorCarrier i :=
          (hConeReadout i).2.2.2 w_b hw_b μ₀ ⟨le_of_lt hμ_pos, hμ_le1⟩
        refine ⟨w, (hFrustCarrier_iff w).mpr ⟨i, hw_sc⟩, ?_⟩
        dsimp [w]
        rw [map_add, map_smul, map_smul, hGraft_single c_v, hPosG_cent i, hgm_wb]
        dsimp [q, c_i]
        ext c
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hμ_ne]; ring
      · have hu_eq_ci : u = c_i := hμ_zero_iff.mp hμ_zero.symm
        refine ⟨Pi.single c_v (1 : ℝ), (hFrustCarrier_iff _).mpr ⟨i, (hConeReadout i).2.2.1⟩, ?_⟩
        rw [hGraft_single c_v, hPosG_cent i, hu_eq_ci]

  exact ⟨hGlobalInj, hGlobalImg⟩


theorem euclid_frustum_and_shell12_graft_bijection : ∀ (r₂ r₃ r_mid : ℝ)
      (N_out : ℕ)
      (V_mid : Finset (Fin N_out))
      (pos_V : Fin N_out → R3)
      (topTris : Fin 4 → List (Fin N_out × Fin N_out × Fin N_out))
      (ridgeChain : Fin 4 → Fin 4 → List (Fin N_out)),
      0 < r₂ →
      r₂ < r₃ →
      r₃ < r_mid →
      r_mid < 1 →
      IsOMFGRmidSeamSpec r_mid N_out V_mid pos_V topTris ridgeChain →
      ∃ (graftTets : List (Fin (N_out + 12) × Fin (N_out + 12) ×
          Fin (N_out + 12) × Fin (N_out + 12))),
        let pos_G := omfgGraftPos r₂ r₃ r_mid pos_V
        let graftMap := Fintype.linearCombination ℝ pos_G
        let graftCarrier := {w : Fin (N_out + 12) → ℝ |
          ∃ t ∈ graftTets, w ∈ zhSimplexCarrier (N_out + 12) (zhTetFinset t)}
        graftTets ≠ [] ∧
        (graftTets.map zhTetFinset).Nodup ∧
        (∀ t ∈ graftTets, (zhTetFinset t).card = 4) ∧
        (∀ j : Fin 12, ∃ t ∈ graftTets, Fin.natAdd N_out j ∈ zhTetFinset t) ∧
        (∀ t ∈ graftTets, ∃ j : Fin 12, Fin.natAdd N_out j ∈ zhTetFinset t) ∧
        (∀ t ∈ graftTets,
          0 < det3Vec (pos_G t.2.1 - pos_G t.1) (pos_G t.2.2.1 - pos_G t.1)
                (pos_G t.2.2.2 - pos_G t.1)) ∧
        (∀ t ∈ graftTets,
          (∀ u : Fin N_out, Fin.castAdd 12 u ∉ zhTetFinset t) ∨
          (∃ i : Fin 4, ∃ τ ∈ topTris i,
            ∀ u : Fin N_out, Fin.castAdd 12 u ∈ zhTetFinset t → u ∈ pbtcTriFinset τ)) ∧
        (∀ pat ∈ wtShell12Pattern,
          omfgShellPatTet (omfgVr2Vert N_out) (omfgVr3Vert N_out) pat ∈ graftTets) ∧
        (∀ t ∈ graftTets, (∃ j : Fin 4, omfgVr2Vert N_out j ∈ zhTetFinset t) →
          ∃ pat ∈ wtShell12Pattern,
            t = omfgShellPatTet (omfgVr2Vert N_out) (omfgVr3Vert N_out) pat) ∧
        Set.InjOn graftMap graftCarrier ∧
        graftMap '' graftCarrier = wtClosedHomTet r_mid \ wtOpenHomTet r₂ :=
by
  intro r₂ r₃ r_mid N_out V_mid pos_V topTris ridgeChain
    hr₂_pos hr₂_lt_r₃ hr₃_lt_mid hmid_lt_one hSeam
  have hr₃_pos : 0 < r₃ := lt_trans hr₂_pos hr₂_lt_r₃
  have hmid_pos : 0 < r_mid := lt_trans hr₃_pos hr₃_lt_mid
  have hr₃_lt_one : r₃ < 1 := lt_trans hr₃_lt_mid hmid_lt_one
  have hr₂_lt_one : r₂ < 1 := lt_trans hr₂_lt_r₃ hr₃_lt_one

  let pos_G := omfgGraftPos r₂ r₃ r_mid pos_V
  let graftMap := Fintype.linearCombination ℝ pos_G
  let frustAll := egbFrustAllTets r₂ r₃ r_mid pos_V topTris ridgeChain
  let shell12Tets := egbShell12Tets N_out
  let graftTets := frustAll ++ shell12Tets
  let frustCarrier : Set (Fin (N_out + 12) → ℝ) := {w |
    ∃ t ∈ frustAll, w ∈ zhSimplexCarrier (N_out + 12) (zhTetFinset t)}
  let shell12Carrier : Set (Fin (N_out + 12) → ℝ) := {w |
    ∃ t ∈ shell12Tets, w ∈ zhSimplexCarrier (N_out + 12) (zhTetFinset t)}
  let graftCarrier : Set (Fin (N_out + 12) → ℝ) := {w |
    ∃ t ∈ graftTets, w ∈ zhSimplexCarrier (N_out + 12) (zhTetFinset t)}

  obtain ⟨hSh_nodup, hSh_vr3_cov, hSh_vr2_cov, hSh_verts, hSh_det, hSh_inj, hSh_img⟩ :=
    shell12_pattern_dets_and_freudenthal_bijection r₂ r₃ r_mid N_out pos_V
      hr₂_pos hr₂_lt_r₃ hr₃_lt_mid hmid_lt_one
  obtain ⟨hFr_nodup, hFr_cent_cov, hFr_cent_no_vr2, hFr_cast, hFr_det, hFr_bary⟩ :=
    frustum_cone_nodup_compat_and_pos_det r₂ r₃ r_mid N_out V_mid pos_V topTris ridgeChain
      hr₂_pos hr₂_lt_r₃ hr₃_lt_mid hmid_lt_one hSeam
  obtain ⟨hFr_inj, hFr_img⟩ :=
    frustum_sectors_gauge_and_trapezoid_bijection r₂ r₃ r_mid N_out V_mid pos_V topTris ridgeChain
      hr₂_pos hr₂_lt_r₃ hr₃_lt_mid hmid_lt_one hSeam

  
  have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun x y z => by
    simp [BraidClosure.mkR3]
  have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun x y z => by
    simp [BraidClosure.mkR3]
  have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun x y z => by
    simp [BraidClosure.mkR3]

  have hClosedHom_bary : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ u : R3,
      u ∈ wtClosedHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 ≤ fc1sbStdBary u m := by
    intro α hα0 _ u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ m
      have hu0 : ((1 - α) • wtBary3 + α • v) 0 = (1 - α) * (1 / 4) + α * v 0 := by
        simp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
      have hu1 : ((1 - α) • wtBary3 + α • v) 1 = (1 - α) * (1 / 4) + α * v 1 := by
        simp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
      have hu2 : ((1 - α) • wtBary3 + α • v) 2 = (1 - α) * (1 / 4) + α * v 2 := by
        simp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
      fin_cases m <;> (simp [fc1sbStdBary, hu0, hu1, hu2]; nlinarith)
    · intro hle
      have h0 : (1 - α) / 4 ≤ 1 - u 0 - u 1 - u 2 := by simpa [fc1sbStdBary] using hle 0
      have h1 : (1 - α) / 4 ≤ u 0 := by simpa [fc1sbStdBary] using hle 1
      have h2 : (1 - α) / 4 ≤ u 1 := by simpa [fc1sbStdBary] using hle 2
      have h3 : (1 - α) / 4 ≤ u 2 := by simpa [fc1sbStdBary] using hle 3
      have hα_ne : α ≠ 0 := ne_of_gt hα0
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α) ((u 1 - (1 - α) / 4) / α) ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ?_, ?_⟩
      · refine ⟨div_nonneg (by linarith) (le_of_lt hα0),
          div_nonneg (by linarith) (le_of_lt hα0),
          div_nonneg (by linarith) (le_of_lt hα0), ?_⟩
        dsimp [v]
        rw [hmk0, hmk1, hmk2, ← add_div, ← add_div, div_le_one hα0]
        linarith
      · ext i
        fin_cases i <;>
          simp [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;>
          (field_simp [hα_ne]; ring)

  have hOpenHom_bary : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ u : R3,
      u ∈ wtOpenHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 < fc1sbStdBary u m := by
    intro α hα0 _ u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ m
      have hu0 : ((1 - α) • wtBary3 + α • v) 0 = (1 - α) * (1 / 4) + α * v 0 := by
        simp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
      have hu1 : ((1 - α) • wtBary3 + α • v) 1 = (1 - α) * (1 / 4) + α * v 1 := by
        simp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
      have hu2 : ((1 - α) • wtBary3 + α • v) 2 = (1 - α) * (1 / 4) + α * v 2 := by
        simp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
      fin_cases m <;> (simp [fc1sbStdBary, hu0, hu1, hu2]; nlinarith)
    · intro hlt
      have h0 : (1 - α) / 4 < 1 - u 0 - u 1 - u 2 := by simpa [fc1sbStdBary] using hlt 0
      have h1 : (1 - α) / 4 < u 0 := by simpa [fc1sbStdBary] using hlt 1
      have h2 : (1 - α) / 4 < u 1 := by simpa [fc1sbStdBary] using hlt 2
      have h3 : (1 - α) / 4 < u 2 := by simpa [fc1sbStdBary] using hlt 3
      have hα_ne : α ≠ 0 := ne_of_gt hα0
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α) ((u 1 - (1 - α) / 4) / α) ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ?_, ?_⟩
      · refine ⟨div_pos (by linarith) hα0, div_pos (by linarith) hα0,
          div_pos (by linarith) hα0, ?_⟩
        dsimp [v]
        rw [hmk0, hmk1, hmk2, ← add_div, ← add_div, div_lt_one hα0]
        linarith
      · ext i
        fin_cases i <;>
          simp [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;>
          (field_simp [hα_ne]; ring)

  have hHomVert_bary : ∀ (α : ℝ) (k m : Fin 4),
      fc1sbStdBary (wtHomTetVert α k) m = (1 - α) / 4 + (if m = k then α else 0) := by
    intro α k m
    fin_cases k <;> fin_cases m <;>
      simp [wtHomTetVert, wtBary3, fc1sbStdBary, BraidClosure.mkR3,
        PiLp.add_apply, PiLp.smul_apply] <;> ring

  have hPosG_vr3 : ∀ k : Fin 4, pos_G (omfgVr3Vert N_out k) = wtHomTetVert r₃ k := by
    intro k
    have hn0 : ¬ (omfgVr3Vert N_out k).val < N_out := by dsimp [omfgVr3Vert]; omega
    have hn4 : ¬ (omfgVr3Vert N_out k).val < N_out + 4 := by dsimp [omfgVr3Vert]; omega
    have hh8 : (omfgVr3Vert N_out k).val < N_out + 8 := by dsimp [omfgVr3Vert]; omega
    have hidx : (⟨(omfgVr3Vert N_out k).val - (N_out + 4), by omega⟩ : Fin 4) = k := by
      ext; dsimp [omfgVr3Vert]; omega
    dsimp only [pos_G, omfgGraftPos]
    simp only [hn0, hn4, hh8, ↓reduceDIte, hidx]

  have hPosG_vr2 : ∀ k : Fin 4, pos_G (omfgVr2Vert N_out k) = wtHomTetVert r₂ k := by
    intro k
    have hn0 : ¬ (omfgVr2Vert N_out k).val < N_out := by dsimp [omfgVr2Vert]; omega
    have hn4 : ¬ (omfgVr2Vert N_out k).val < N_out + 4 := by dsimp [omfgVr2Vert]; omega
    have hn8 : ¬ (omfgVr2Vert N_out k).val < N_out + 8 := by dsimp [omfgVr2Vert]; omega
    have hidx : (⟨(omfgVr2Vert N_out k).val - (N_out + 8), by omega⟩ : Fin 4) = k := by
      ext; dsimp [omfgVr2Vert]; omega
    dsimp only [pos_G, omfgGraftPos]
    simp only [hn0, hn4, hn8, ↓reduceDIte, hidx]

  have hGraftBarySum : ∀ (w : Fin (N_out + 12) → ℝ) (m : Fin 4),
      (∑ v : Fin (N_out + 12), w v = 1) →
      fc1sbStdBary (graftMap w) m = ∑ v : Fin (N_out + 12), w v * fc1sbStdBary (pos_G v) m := by
    intro w m hw1
    have hLinBary : ∀ u : R3,
        fc1sbStdBary u m =
          (if m = 0 then (1 : ℝ) else 0) +
          (if m = 0 then -1 else if m = 1 then 1 else 0) * u 0 +
          (if m = 0 then -1 else if m = 2 then 1 else 0) * u 1 +
          (if m = 0 then -1 else if m = 3 then 1 else 0) * u 2 := by
      intro u; fin_cases m <;> simp [fc1sbStdBary]; ring
    have hCoord : ∀ c : Fin 3, (graftMap w) c = ∑ v : Fin (N_out + 12), w v * (pos_G v c) := by
      intro c; simp [graftMap, Fintype.linearCombination_apply]
    rw [hLinBary (graftMap w), hCoord 0, hCoord 1, hCoord 2]
    have hTerm : ∀ v : Fin (N_out + 12),
        w v * fc1sbStdBary (pos_G v) m =
          w v * (if m = 0 then (1 : ℝ) else 0) +
          (if m = 0 then -1 else if m = 1 then 1 else 0) * (w v * pos_G v 0) +
          (if m = 0 then -1 else if m = 2 then 1 else 0) * (w v * pos_G v 1) +
          (if m = 0 then -1 else if m = 3 then 1 else 0) * (w v * pos_G v 2) := by
      intro v; rw [hLinBary (pos_G v)]; ring
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hw1]
    ring

  
  refine ⟨graftTets, ?_⟩
  dsimp only

  
  have hGraft_ne : graftTets ≠ [] := by
    have hSh_ne : shell12Tets ≠ [] := by
      dsimp [shell12Tets, egbShell12Tets]
      simp [wtShell12Pattern]
    exact List.append_ne_nil_of_right_ne_nil _ hSh_ne

  
  have hGraft_nodup : (graftTets.map zhTetFinset).Nodup := by
    dsimp [graftTets]
    rw [List.map_append]
    refine List.Nodup.append hFr_nodup hSh_nodup ?_
    intro s hs₁ hs₂
    rcases List.mem_map.mp hs₁ with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.mp hs₂ with ⟨t₂, ht₂, hs_eq⟩
    obtain ⟨i, hi⟩ := (hFr_cent_no_vr2 t₁ ht₁).1
    have hi_t₂ : omfgCentVert N_out i ∈ zhTetFinset t₂ := hs_eq ▸ hi
    rcases hSh_verts t₂ ht₂ _ hi_t₂ with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hv := congrArg Fin.val hj
      dsimp [omfgCentVert, omfgVr3Vert] at hv
      have := i.isLt
      omega
    · have hv := congrArg Fin.val hj
      dsimp [omfgCentVert, omfgVr2Vert] at hv
      have := i.isLt
      omega

  
  have hGraft_det : ∀ t ∈ graftTets,
      0 < det3Vec (pos_G t.2.1 - pos_G t.1) (pos_G t.2.2.1 - pos_G t.1)
            (pos_G t.2.2.2 - pos_G t.1) := by
    intro t ht
    rcases List.mem_append.mp ht with hFr | hSh
    · exact hFr_det t hFr
    · exact hSh_det t hSh

  
  have hGraft_card : ∀ t ∈ graftTets, (zhTetFinset t).card = 4 := by
    intro t ht
    have hdet := hGraft_det t ht
    rcases t with ⟨a, b, c, d⟩
    dsimp only at hdet
    have hab : a ≠ b := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have hac : a ≠ c := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have had : a ≠ d := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have hbc : b ≠ c := by
      intro h; rw [h] at hdet
      have h0 : det3Vec (pos_G c - pos_G a) (pos_G c - pos_G a) (pos_G d - pos_G a) = 0 := by
        simp [det3Vec]; ring
      linarith
    have hbd : b ≠ d := by
      intro h; rw [h] at hdet
      have h0 : det3Vec (pos_G d - pos_G a) (pos_G c - pos_G a) (pos_G d - pos_G a) = 0 := by
        simp [det3Vec]; ring
      linarith
    have hcd : c ≠ d := by
      intro h; rw [h] at hdet
      have h0 : det3Vec (pos_G b - pos_G a) (pos_G d - pos_G a) (pos_G d - pos_G a) = 0 := by
        simp [det3Vec]; ring
      linarith
    simp [zhTetFinset, hab, hac, had, hbc, hbd, hcd]

  
  have hGraft_cov12 : ∀ j : Fin 12, ∃ t ∈ graftTets, Fin.natAdd N_out j ∈ zhTetFinset t := by
    intro j
    by_cases hj4 : j.val < 4
    · obtain ⟨t, ht, hmem⟩ := hFr_cent_cov ⟨j.val, hj4⟩
      have heq : Fin.natAdd N_out j = omfgCentVert N_out ⟨j.val, hj4⟩ := by
        ext; simp [Fin.natAdd, omfgCentVert]
      exact ⟨t, List.mem_append_left _ ht, heq ▸ hmem⟩
    · by_cases hj8 : j.val < 8
      · obtain ⟨t, ht, hmem⟩ := hSh_vr3_cov ⟨j.val - 4, by omega⟩
        have heq : Fin.natAdd N_out j = omfgVr3Vert N_out ⟨j.val - 4, by omega⟩ := by
          ext; simp [Fin.natAdd, omfgVr3Vert]; omega
        exact ⟨t, List.mem_append_right _ ht, heq ▸ hmem⟩
      · obtain ⟨t, ht, hmem⟩ := hSh_vr2_cov ⟨j.val - 8, by have := j.isLt; omega⟩
        have heq : Fin.natAdd N_out j = omfgVr2Vert N_out ⟨j.val - 8, by have := j.isLt; omega⟩ := by
          ext; simp [Fin.natAdd, omfgVr2Vert]; omega
        exact ⟨t, List.mem_append_right _ ht, heq ▸ hmem⟩

  
  have hGraft_has12 : ∀ t ∈ graftTets, ∃ j : Fin 12, Fin.natAdd N_out j ∈ zhTetFinset t := by
    intro t ht
    rcases List.mem_append.mp ht with hFr | hSh
    · obtain ⟨i, hi⟩ := (hFr_cent_no_vr2 t hFr).1
      refine ⟨⟨i.val, by have := i.isLt; omega⟩, ?_⟩
      have heq : Fin.natAdd N_out ⟨i.val, by have := i.isLt; omega⟩ = omfgCentVert N_out i := by
        ext; simp [Fin.natAdd, omfgCentVert]
      rwa [heq]
    · have ht1 : t.1 ∈ zhTetFinset t := by simp [zhTetFinset]
      rcases hSh_verts t hSh t.1 ht1 with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨⟨4 + k.val, by have := k.isLt; omega⟩, ?_⟩
        have heq : Fin.natAdd N_out ⟨4 + k.val, by have := k.isLt; omega⟩ = omfgVr3Vert N_out k := by
          ext; simp [Fin.natAdd, omfgVr3Vert]; omega
        rwa [heq, ← hk]
      · refine ⟨⟨8 + k.val, by have := k.isLt; omega⟩, ?_⟩
        have heq : Fin.natAdd N_out ⟨8 + k.val, by have := k.isLt; omega⟩ = omfgVr2Vert N_out k := by
          ext; simp [Fin.natAdd, omfgVr2Vert]; omega
        rwa [heq, ← hk]

  
  have hGraft_cast : ∀ t ∈ graftTets,
      (∀ u : Fin N_out, Fin.castAdd 12 u ∉ zhTetFinset t) ∨
      (∃ i : Fin 4, ∃ τ ∈ topTris i,
        ∀ u : Fin N_out, Fin.castAdd 12 u ∈ zhTetFinset t → u ∈ pbtcTriFinset τ) := by
    intro t ht
    rcases List.mem_append.mp ht with hFr | hSh
    · exact hFr_cast t hFr
    · left
      intro u hu
      rcases hSh_verts t hSh _ hu with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hv := congrArg Fin.val hk
        dsimp [Fin.castAdd, omfgVr3Vert] at hv
        have := u.isLt
        omega
      · have hv := congrArg Fin.val hk
        dsimp [Fin.castAdd, omfgVr2Vert] at hv
        have := u.isLt
        omega

  
  have hGraft_shell_in : ∀ pat ∈ wtShell12Pattern,
      omfgShellPatTet (omfgVr2Vert N_out) (omfgVr3Vert N_out) pat ∈ graftTets := by
    intro pat hpat
    exact List.mem_append_right _ (List.mem_map_of_mem hpat)

  
  have hGraft_shell_iso : ∀ t ∈ graftTets, (∃ j : Fin 4, omfgVr2Vert N_out j ∈ zhTetFinset t) →
      ∃ pat ∈ wtShell12Pattern,
        t = omfgShellPatTet (omfgVr2Vert N_out) (omfgVr3Vert N_out) pat := by
    intro t ht ⟨j, hj⟩
    rcases List.mem_append.mp ht with hFr | hSh
    · exact False.elim ((hFr_cent_no_vr2 t hFr).2 j hj)
    · rcases List.mem_map.mp hSh with ⟨pat, hpat, rfl⟩
      exact ⟨pat, hpat, rfl⟩

  
  have hCarr_union : graftCarrier = frustCarrier ∪ shell12Carrier := by
    ext w
    simp only [graftCarrier, frustCarrier, shell12Carrier, graftTets, Set.mem_ofPred_eq,
      Set.mem_union, List.mem_append]
    constructor
    · rintro ⟨t, hFr | hSh, hwt⟩
      · exact Or.inl ⟨t, hFr, hwt⟩
      · exact Or.inr ⟨t, hSh, hwt⟩
    · rintro (⟨t, hFr, hwt⟩ | ⟨t, hSh, hwt⟩)
      · exact ⟨t, Or.inl hFr, hwt⟩
      · exact ⟨t, Or.inr hSh, hwt⟩

  
  have hGraft_img : graftMap '' graftCarrier = wtClosedHomTet r_mid \ wtOpenHomTet r₂ := by
    rw [hCarr_union, Set.image_union, hFr_img, hSh_img]
    ext u
    simp only [Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro (⟨hu_mid, hnot_r3⟩ | ⟨hu_r3, hnot_r2⟩)
      · refine ⟨hu_mid, ?_⟩
        intro hu_r2
        apply hnot_r3
        rw [hOpenHom_bary hr₃_pos hr₃_lt_one]
        intro m
        have hm := (hOpenHom_bary hr₂_pos hr₂_lt_one u).mp hu_r2 m
        linarith
      · refine ⟨?_, hnot_r2⟩
        rw [hClosedHom_bary hmid_pos hmid_lt_one]
        intro m
        have hm := (hClosedHom_bary hr₃_pos hr₃_lt_one u).mp hu_r3 m
        linarith
    · rintro ⟨hu_mid, hnot_r2⟩
      by_cases hu_op3 : u ∈ wtOpenHomTet r₃
      · right
        refine ⟨?_, hnot_r2⟩
        rw [hClosedHom_bary hr₃_pos hr₃_lt_one]
        intro m
        exact le_of_lt ((hOpenHom_bary hr₃_pos hr₃_lt_one u).mp hu_op3 m)
      · exact Or.inl ⟨hu_mid, hu_op3⟩

  
  have hInj_vr3 : Function.Injective (omfgVr3Vert N_out) := by
    intro k₁ k₂ h
    have hv := congrArg Fin.val h
    dsimp [omfgVr3Vert] at hv
    exact Fin.ext (by omega)

  have hVr3_bary_recov : ∀ (w : Fin (N_out + 12) → ℝ),
      (∑ v : Fin (N_out + 12), w v = 1) →
      (∀ v : Fin (N_out + 12), w v ≠ 0 → ∃ k : Fin 4, v = omfgVr3Vert N_out k) →
      ∀ k : Fin 4, fc1sbStdBary (graftMap w) k = (1 - r₃) / 4 + r₃ * w (omfgVr3Vert N_out k) := by
    intro w hw1 hsupp k
    have hZeroOut : ∀ v : Fin (N_out + 12), v ∉ Finset.univ.image (omfgVr3Vert N_out) → w v = 0 := by
      intro v hv_not
      by_contra hne
      obtain ⟨j, rfl⟩ := hsupp v hne
      exact hv_not (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hSum4 : ∑ j : Fin 4, w (omfgVr3Vert N_out j) = 1 := by
      rw [← Finset.sum_image (fun x _ y _ hxy => hInj_vr3 hxy),
        Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hZeroOut v hv), hw1]
    rw [hGraftBarySum w k hw1,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (omfgVr3Vert N_out)))
        (fun v _ hv => by rw [hZeroOut v hv, zero_mul]),
      Finset.sum_image (fun x _ y _ hxy => hInj_vr3 hxy)]
    have hTerm : ∀ j : Fin 4,
        w (omfgVr3Vert N_out j) * fc1sbStdBary (pos_G (omfgVr3Vert N_out j)) k =
          w (omfgVr3Vert N_out j) * ((1 - r₃) / 4) +
          (if k = j then r₃ * w (omfgVr3Vert N_out j) else 0) := by
      intro j
      rw [hPosG_vr3 j, hHomVert_bary r₃ j k]
      split_ifs <;> ring
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.sum_mul, hSum4, one_mul]
    simp

  have hCross_inj : ∀ {w₁ w₂ : Fin (N_out + 12) → ℝ},
      w₁ ∈ frustCarrier → w₂ ∈ shell12Carrier → graftMap w₁ = graftMap w₂ → w₁ = w₂ := by
    intro w₁ w₂ hw₁ hw₂ hEq
    rcases hw₁ with ⟨t₁, ht₁, hw₁_t⟩
    rcases hw₂ with ⟨t₂, ht₂, hw₂_t⟩
    have hu_in_sh : graftMap w₂ ∈ graftMap '' shell12Carrier := ⟨w₂, ⟨t₂, ht₂, hw₂_t⟩, rfl⟩
    rw [hSh_img] at hu_in_sh
    have hu_r3 : ∀ m : Fin 4, (1 - r₃) / 4 ≤ fc1sbStdBary (graftMap w₁) m := by
      rw [hEq]
      exact (hClosedHom_bary hr₃_pos hr₃_lt_one _).mp hu_in_sh.1
    obtain ⟨i₁, hi₁_bary⟩ := hFr_bary t₁ ht₁
    
    have hTerm1_nn : ∀ v : Fin (N_out + 12),
        0 ≤ w₁ v * ((1 - r₃) / 4 - fc1sbStdBary (pos_G v) i₁) := by
      intro v
      by_cases hv : v ∈ zhTetFinset t₁
      · exact mul_nonneg (hw₁_t.1 v) (sub_nonneg.mpr (hi₁_bary v hv).1)
      · rw [hw₁_t.2.2 v hv, zero_mul]
    have hSum1_eval :
        ∑ v : Fin (N_out + 12), w₁ v * ((1 - r₃) / 4 - fc1sbStdBary (pos_G v) i₁) =
          (1 - r₃) / 4 - fc1sbStdBary (graftMap w₁) i₁ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁_t.2.1, one_mul,
        ← hGraftBarySum w₁ i₁ hw₁_t.2.1]
    have hSum1_le : ∑ v : Fin (N_out + 12), w₁ v * ((1 - r₃) / 4 - fc1sbStdBary (pos_G v) i₁) ≤ 0 := by
      rw [hSum1_eval]; linarith [hu_r3 i₁]
    have hSum1_nn : 0 ≤ ∑ v : Fin (N_out + 12), w₁ v * ((1 - r₃) / 4 - fc1sbStdBary (pos_G v) i₁) :=
      Finset.sum_nonneg (fun v _ => hTerm1_nn v)
    have hSum1_zero : ∑ v : Fin (N_out + 12), w₁ v * ((1 - r₃) / 4 - fc1sbStdBary (pos_G v) i₁) = 0 :=
      le_antisymm hSum1_le hSum1_nn
    have hBary_eq_r3 : fc1sbStdBary (graftMap w₂) i₁ = (1 - r₃) / 4 := by
      rw [← hEq]; linarith [hSum1_eval, hSum1_zero]
    have hSupp1 : ∀ v : Fin (N_out + 12), w₁ v ≠ 0 → ∃ k : Fin 4, v = omfgVr3Vert N_out k := by
      intro v hv_ne
      have hv_in : v ∈ zhTetFinset t₁ := by
        by_contra hni; exact hv_ne (hw₁_t.2.2 v hni)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hTerm1_nn x)).mp
        hSum1_zero v (Finset.mem_univ v)
      rcases mul_eq_zero.mp h0 with hw0 | hd0
      · exact False.elim (hv_ne hw0)
      · exact (hi₁_bary v hv_in).2 (by linarith)
    
    have hSh_ge_r3 : ∀ v ∈ zhTetFinset t₂, (1 - r₃) / 4 ≤ fc1sbStdBary (pos_G v) i₁ := by
      intro v hv
      rcases hSh_verts t₂ ht₂ v hv with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [hPosG_vr3 k, hHomVert_bary r₃ k i₁]
        split_ifs <;> linarith
      · rw [hPosG_vr2 k, hHomVert_bary r₂ k i₁]
        split_ifs <;> linarith
    have hTerm2_nn : ∀ v : Fin (N_out + 12),
        0 ≤ w₂ v * (fc1sbStdBary (pos_G v) i₁ - (1 - r₃) / 4) := by
      intro v
      by_cases hv : v ∈ zhTetFinset t₂
      · exact mul_nonneg (hw₂_t.1 v) (sub_nonneg.mpr (hSh_ge_r3 v hv))
      · rw [hw₂_t.2.2 v hv, zero_mul]
    have hSum2_zero :
        ∑ v : Fin (N_out + 12), w₂ v * (fc1sbStdBary (pos_G v) i₁ - (1 - r₃) / 4) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₂_t.2.1, one_mul,
        ← hGraftBarySum w₂ i₁ hw₂_t.2.1, hBary_eq_r3, sub_self]
    have hSupp2 : ∀ v : Fin (N_out + 12), w₂ v ≠ 0 → ∃ k : Fin 4, v = omfgVr3Vert N_out k := by
      intro v hv_ne
      have hv_in : v ∈ zhTetFinset t₂ := by
        by_contra hni; exact hv_ne (hw₂_t.2.2 v hni)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hTerm2_nn x)).mp
        hSum2_zero v (Finset.mem_univ v)
      have hv_eq_bary : fc1sbStdBary (pos_G v) i₁ = (1 - r₃) / 4 := by
        rcases mul_eq_zero.mp h0 with hw0 | hd0
        · exact False.elim (hv_ne hw0)
        · linarith
      rcases hSh_verts t₂ ht₂ v hv_in with ⟨k, hk⟩ | ⟨k, rfl⟩
      · exact ⟨k, hk⟩
      · exfalso
        rw [hPosG_vr2 k, hHomVert_bary r₂ k i₁] at hv_eq_bary
        split_ifs at hv_eq_bary <;> linarith
    
    funext v
    by_cases hv_r3 : ∃ k : Fin 4, v = omfgVr3Vert N_out k
    · rcases hv_r3 with ⟨k, rfl⟩
      have h1 := hVr3_bary_recov w₁ hw₁_t.2.1 hSupp1 k
      have h2 := hVr3_bary_recov w₂ hw₂_t.2.1 hSupp2 k
      rw [hEq] at h1
      have hmul : r₃ * w₁ (omfgVr3Vert N_out k) = r₃ * w₂ (omfgVr3Vert N_out k) := by linarith
      exact mul_left_cancel₀ (ne_of_gt hr₃_pos) hmul
    · have hw1_0 : w₁ v = 0 := by
        by_contra hne; exact hv_r3 (hSupp1 v hne)
      have hw2_0 : w₂ v = 0 := by
        by_contra hne; exact hv_r3 (hSupp2 v hne)
      rw [hw1_0, hw2_0]

  have hGraft_inj : Set.InjOn graftMap graftCarrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    rw [hCarr_union] at hw₁ hw₂
    rcases hw₁ with hw₁_fr | hw₁_sh
    · rcases hw₂ with hw₂_fr | hw₂_sh
      · exact hFr_inj hw₁_fr hw₂_fr hEq
      · exact hCross_inj hw₁_fr hw₂_sh hEq
    · rcases hw₂ with hw₂_fr | hw₂_sh
      · exact (hCross_inj hw₂_fr hw₁_sh hEq.symm).symm
      · exact hSh_inj hw₁_sh hw₂_sh hEq

  exact ⟨hGraft_ne, hGraft_nodup, hGraft_card, hGraft_cov12, hGraft_has12,
    hGraft_det, hGraft_cast, hGraft_shell_in, hGraft_shell_iso, hGraft_inj, hGraft_img⟩


theorem shell12_inner_bdry_stellar_pyramid_stars : ∀ (K : ZHCombMan3) (v_r2 v_r3 : Fin 4 → Fin K.n),
      Function.Injective v_r2 →
      Function.Injective v_r3 →
      (∀ i j : Fin 4, v_r2 i ≠ v_r3 j) →
      (∀ pat ∈ wtShell12Pattern, omfgShellPatTet v_r2 v_r3 pat ∈ K.tets) →
      (∀ t ∈ K.tets, (∃ j : Fin 4, v_r2 j ∈ zhTetFinset t) →
        ∃ pat ∈ wtShell12Pattern, t = omfgShellPatTet v_r2 v_r3 pat) →
      let S_mid : Set (Fin K.n → ℝ) :=
        ⋃ i : Fin 4, zhSimplexCarrier K.n ((Finset.univ.erase i).image v_r2)
      ∀ k : Fin 4,
        ∃ L_k : (Fin K.n → ℝ) →ₗ[ℝ] R3,
          L_k (Pi.single (v_r2 k) 1) = 0 ∧
          Set.InjOn L_k (K.closedStar (v_r2 k)) ∧
          (∀ w ∈ K.closedStar (v_r2 k), 0 ≤ (L_k w) 2 ∧ ((L_k w) 2 = 0 ↔ w ∈ S_mid)) ∧
          {x : R3 | x ∈ Metric.ball (0 : R3) (1 / 4) ∧ 0 ≤ x 2} ⊆
            L_k '' K.closedStar (v_r2 k) :=
by
  let vr2_8 : Fin 4 → Fin 8 := fun i => ⟨i.val, by omega⟩
  let vr3_8 : Fin 4 → Fin 8 := fun j => ⟨4 + j.val, by omega⟩
  let others4 : Fin 4 → Fin 8 × Fin 8 × Fin 8 := fun k =>
    match k.val with
    | 0 => (1, 2, 3)
    | 1 => (0, 2, 3)
    | 2 => (0, 1, 3)
    | _ => (0, 1, 2)
  let stellarSubdivList :
      Fin 8 → Fin 8 → Fin 8 → Fin 8 → List (Finset (Fin 8)) → List (Finset (Fin 8)) :=
    fun a b c m S =>
      S.flatMap (fun s =>
        if ({a, b, c} : Finset (Fin 8)) ⊆ s then
          [insert m (s.erase c), insert m (s.erase a), insert m (s.erase b)]
        else
          [s])
  let S_init : Fin 4 → List (Finset (Fin 8)) := fun k =>
    [({(others4 k).1, (others4 k).2.1, (others4 k).2.2, 4} : Finset (Fin 8))]
  let S_0 : Fin 4 → List (Finset (Fin 8)) := fun k =>
    stellarSubdivList (others4 k).1 (others4 k).2.1 (others4 k).2.2 (vr2_8 k) (S_init k)
  let S_1 : Fin 4 → List (Finset (Fin 8)) := fun k =>
    stellarSubdivList 4 (others4 k).2.1 (others4 k).2.2 5 (S_0 k)
  let S_2 : Fin 4 → List (Finset (Fin 8)) := fun k =>
    stellarSubdivList 4 5 (others4 k).2.2 6 (S_1 k)
  let S_3 : Fin 4 → List (Finset (Fin 8)) := fun k =>
    stellarSubdivList 4 5 6 7 (S_2 k)
  let stellarList8 : Fin 4 → List (Finset (Fin 8)) := fun k =>
    match k.val with
    | 0 => S_0 k
    | 1 => S_1 k
    | 2 => S_2 k
    | _ => S_3 k

  have hFresh0_b : ∀ k : Fin 4, (S_init k).all (fun s => decide (vr2_8 k ∉ s)) = true := by decide
  have hFresh0 : ∀ k : Fin 4, ∀ s ∈ S_init k, vr2_8 k ∉ s :=
    fun k s hs => of_decide_eq_true (List.all_eq_true.mp (hFresh0_b k) s hs)
  have hFresh1_b : ∀ k : Fin 4, (S_0 k).all (fun s => decide ((5 : Fin 8) ∉ s)) = true := by decide
  have hFresh1 : ∀ k : Fin 4, ∀ s ∈ S_0 k, (5 : Fin 8) ∉ s :=
    fun k s hs => of_decide_eq_true (List.all_eq_true.mp (hFresh1_b k) s hs)
  have hFresh2_b : ∀ k : Fin 4, (S_1 k).all (fun s => decide ((6 : Fin 8) ∉ s)) = true := by decide
  have hFresh2 : ∀ k : Fin 4, ∀ s ∈ S_1 k, (6 : Fin 8) ∉ s :=
    fun k s hs => of_decide_eq_true (List.all_eq_true.mp (hFresh2_b k) s hs)
  have hFresh3_b : ∀ k : Fin 4, (S_2 k).all (fun s => decide ((7 : Fin 8) ∉ s)) = true := by decide
  have hFresh3 : ∀ k : Fin 4, ∀ s ∈ S_2 k, (7 : Fin 8) ∉ s :=
    fun k s hs => of_decide_eq_true (List.all_eq_true.mp (hFresh3_b k) s hs)

  have hDistInit : ∀ k : Fin 4,
      (others4 k).1 ≠ (others4 k).2.1 ∧ (others4 k).1 ≠ (others4 k).2.2 ∧
      (others4 k).1 ≠ 4 ∧ (others4 k).2.1 ≠ (others4 k).2.2 ∧
      (others4 k).2.1 ≠ 4 ∧ (others4 k).2.2 ≠ 4 := by decide
  have hDist0 : ∀ k : Fin 4,
      (others4 k).1 ≠ (others4 k).2.1 ∧ (others4 k).1 ≠ (others4 k).2.2 ∧
      (others4 k).1 ≠ vr2_8 k ∧ (others4 k).2.1 ≠ (others4 k).2.2 ∧
      (others4 k).2.1 ≠ vr2_8 k ∧ (others4 k).2.2 ≠ vr2_8 k := by decide
  have hDist1 : ∀ k : Fin 4,
      (4 : Fin 8) ≠ (others4 k).2.1 ∧ (4 : Fin 8) ≠ (others4 k).2.2 ∧
      (4 : Fin 8) ≠ 5 ∧ (others4 k).2.1 ≠ (others4 k).2.2 ∧
      (others4 k).2.1 ≠ 5 ∧ (others4 k).2.2 ≠ 5 := by decide
  have hDist2 : ∀ k : Fin 4,
      (4 : Fin 8) ≠ 5 ∧ (4 : Fin 8) ≠ (others4 k).2.2 ∧
      (4 : Fin 8) ≠ 6 ∧ (5 : Fin 8) ≠ (others4 k).2.2 ∧
      (5 : Fin 8) ≠ 6 ∧ (others4 k).2.2 ≠ 6 := by decide
  have hDist3 :
      (4 : Fin 8) ≠ 5 ∧ (4 : Fin 8) ≠ 6 ∧ (4 : Fin 8) ≠ 7 ∧
      (5 : Fin 8) ≠ 6 ∧ (5 : Fin 8) ≠ 7 ∧ (6 : Fin 8) ≠ 7 := by decide

  have hStellar_to_pat_b : ∀ k : Fin 4,
      (stellarList8 k).all (fun s =>
        wtShell12Pattern.any (fun pat =>
          decide (vr2_8 k ∈ zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat) ∧
            s = zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat)))) = true := by decide
  have hStellar_to_pat : ∀ k : Fin 4, ∀ s ∈ stellarList8 k,
      ∃ pat ∈ wtShell12Pattern,
        vr2_8 k ∈ zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat) ∧
        s = zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat) := by
    intro k s hs
    obtain ⟨pat, hpat, hdec⟩ :=
      List.any_eq_true.mp (List.all_eq_true.mp (hStellar_to_pat_b k) s hs)
    exact ⟨pat, hpat, of_decide_eq_true hdec⟩
  have hPat_to_stellar : ∀ k : Fin 4, ∀ pat ∈ wtShell12Pattern,
      vr2_8 k ∈ zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat) →
      zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat) ∈ stellarList8 k := by decide
  have hPat_omit_vr2 : ∀ pat ∈ wtShell12Pattern,
      ∃ i : Fin 4, vr2_8 i ∉ zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat) := by decide
  have hMid8_no_vr3 : ∀ i : Fin 4,
      (4 : Fin 8) ∉ (Finset.univ.erase i).image vr2_8 ∧
      (5 : Fin 8) ∉ (Finset.univ.erase i).image vr2_8 ∧
      (6 : Fin 8) ∉ (Finset.univ.erase i).image vr2_8 ∧
      (7 : Fin 8) ∉ (Finset.univ.erase i).image vr2_8 := by decide

  have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hSumSingle8 : ∀ j : Fin 8, (∑ m : Fin 8, (Pi.single j (1 : ℝ) : Fin 8 → ℝ) m) = 1 := by
    intro j; simp [Pi.single_apply]

  let q₀ : R3 := BraidClosure.mkR3 2 (-1) 0
  let q₁ : R3 := BraidClosure.mkR3 (-1) 2 0
  let q₂ : R3 := BraidClosure.mkR3 (-1) (-1) 0
  let p₀ : R3 := BraidClosure.mkR3 0 0 1
  let p₁ : R3 := BraidClosure.mkR3 (-2 / 3) (1 / 3) (1 / 3)
  let p₂ : R3 := BraidClosure.mkR3 (-5 / 9) (-2 / 9) (4 / 9)
  let p₃ : R3 := BraidClosure.mkR3 (-11 / 27) (1 / 27) (16 / 27)

  let starPos8 : Fin 4 → Fin 8 → R3 := fun k m =>
    if m = vr2_8 k then (0 : R3)
    else if m = (others4 k).1 then q₀
    else if m = (others4 k).2.1 then q₁
    else if m = (others4 k).2.2 then q₂
    else if m = 4 then p₀
    else if m = 5 then p₁
    else if m = 6 then p₂
    else p₃
  let L₈ : Fin 4 → ((Fin 8 → ℝ) →ₗ[ℝ] R3) := fun k =>
    Fintype.linearCombination ℝ (starPos8 k)

  have hPos_k : ∀ k : Fin 4, starPos8 k (vr2_8 k) = 0 := by
    intro k; fin_cases k <;> simp [starPos8, others4, vr2_8]
  have hPos_B0 : ∀ k : Fin 4, starPos8 k (others4 k).1 = q₀ := by
    intro k; fin_cases k <;> simp [starPos8, others4, vr2_8]
  have hPos_B1 : ∀ k : Fin 4, starPos8 k (others4 k).2.1 = q₁ := by
    intro k; fin_cases k <;> simp [starPos8, others4, vr2_8]
  have hPos_B2 : ∀ k : Fin 4, starPos8 k (others4 k).2.2 = q₂ := by
    intro k; fin_cases k <;> simp [starPos8, others4, vr2_8]
  have hPos_4 : ∀ k : Fin 4, starPos8 k 4 = p₀ := by
    intro k; fin_cases k <;> simp [starPos8, others4, vr2_8]
  have hPos_5 : ∀ k : Fin 4, starPos8 k 5 = p₁ := by
    intro k; fin_cases k <;> simp [starPos8, others4, vr2_8]
  have hPos_6 : ∀ k : Fin 4, starPos8 k 6 = p₂ := by
    intro k; fin_cases k <;> simp [starPos8, others4, vr2_8]
  have hPos_7 : ∀ k : Fin 4, starPos8 k 7 = p₃ := by
    intro k; fin_cases k <;> simp [starPos8, others4, vr2_8]

  have hCent0 : ∀ k : Fin 4,
      (3 : ℝ) • starPos8 k (vr2_8 k) =
        starPos8 k (others4 k).1 + starPos8 k (others4 k).2.1 + starPos8 k (others4 k).2.2 := by
    intro k
    rw [hPos_k k, hPos_B0 k, hPos_B1 k, hPos_B2 k]
    ext c; fin_cases c <;> simp [q₀, q₁, q₂, BraidClosure.mkR3] <;> norm_num
  have hCent1 : ∀ k : Fin 4,
      (3 : ℝ) • starPos8 k 5 =
        starPos8 k 4 + starPos8 k (others4 k).2.1 + starPos8 k (others4 k).2.2 := by
    intro k
    rw [hPos_5 k, hPos_4 k, hPos_B1 k, hPos_B2 k]
    ext c; fin_cases c <;> simp [p₁, p₀, q₁, q₂, BraidClosure.mkR3] <;> norm_num
  have hCent2 : ∀ k : Fin 4,
      (3 : ℝ) • starPos8 k 6 =
        starPos8 k 4 + starPos8 k 5 + starPos8 k (others4 k).2.2 := by
    intro k
    rw [hPos_6 k, hPos_4 k, hPos_5 k, hPos_B2 k]
    ext c; fin_cases c <;> simp [p₂, p₀, p₁, q₂, BraidClosure.mkR3] <;> norm_num
  have hCent3 : ∀ k : Fin 4,
      (3 : ℝ) • starPos8 k 7 =
        starPos8 k 4 + starPos8 k 5 + starPos8 k 6 := by
    intro k
    rw [hPos_7 k, hPos_4 k, hPos_5 k, hPos_6 k]
    ext c; fin_cases c <;> simp [p₃, p₀, p₁, p₂, BraidClosure.mkR3] <;> norm_num

  let carrierList : List (Finset (Fin 8)) → Set (Fin 8 → ℝ) := fun S =>
    {u | ∃ s ∈ S, u ∈ zhSimplexCarrier 8 s}
  let P_std : Set R3 :=
    {x : R3 | 0 ≤ x 2 ∧ 0 ≤ 1 + x 0 - x 2 ∧ 0 ≤ 1 + x 1 - x 2 ∧ 0 ≤ 1 - x 0 - x 1 - x 2}

  have hHalfBall_sub_Pstd :
      {x : R3 | x ∈ Metric.ball (0 : R3) (1 / 4) ∧ 0 ≤ x 2} ⊆ P_std := by
    rintro x ⟨hx_ball, hx2_nn⟩
    rw [Metric.mem_ball, dist_zero_right] at hx_ball
    have hbound : ∀ c : Fin 3, -(1 / 4 : ℝ) < x c ∧ x c < 1 / 4 := by
      intro c
      have hc_le : |x c| ≤ ‖x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x c
      exact abs_lt.mp (lt_of_le_of_lt hc_le hx_ball)
    have h0 := hbound 0
    have h1 := hbound 1
    have h2 := hbound 2
    exact ⟨hx2_nn, by linarith, by linarith, by linarith⟩

  have hInit_decomp : ∀ (k : Fin 4) (u : Fin 8 → ℝ),
      u ∈ zhSimplexCarrier 8 {(others4 k).1, (others4 k).2.1, (others4 k).2.2, 4} →
      let B₀ := (others4 k).1
      let B₁ := (others4 k).2.1
      let B₂ := (others4 k).2.2
      u = u B₀ • Pi.single B₀ (1 : ℝ) + u B₁ • Pi.single B₁ (1 : ℝ) +
          u B₂ • Pi.single B₂ (1 : ℝ) + u 4 • Pi.single 4 (1 : ℝ) ∧
      u B₀ + u B₁ + u B₂ + u 4 = 1 ∧
      L₈ k u = u B₀ • q₀ + u B₁ • q₁ + u B₂ • q₂ + u 4 • p₀ := by
    intro k u ⟨_, hu_sum, hu_supp⟩
    let B₀ := (others4 k).1
    let B₁ := (others4 k).2.1
    let B₂ := (others4 k).2.2
    have hDistB : B₀ ≠ B₁ ∧ B₀ ≠ B₂ ∧ B₀ ≠ 4 ∧ B₁ ≠ B₂ ∧ B₁ ≠ 4 ∧ B₂ ≠ 4 := hDistInit k
    obtain ⟨hd01, hd02, hd04, hd12, hd14, hd24⟩ := hDistB
    have hu_eq : u =
        u B₀ • Pi.single B₀ (1 : ℝ) + u B₁ • Pi.single B₁ (1 : ℝ) +
        u B₂ • Pi.single B₂ (1 : ℝ) + u 4 • Pi.single 4 (1 : ℝ) := by
      ext m
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hm0 : m = B₀
      · subst m; simp [hd01, hd02, hd04]
      by_cases hm1 : m = B₁
      · subst m; simp [hm0, hd12, hd14]
      by_cases hm2 : m = B₂
      · subst m; simp [hm0, hm1, hd24]
      by_cases hm4 : m = 4
      · subst m; simp [hm0, hm1, hm2]
      have hnot : m ∉ ({B₀, B₁, B₂, 4} : Finset (Fin 8)) := by
        simp [hm0, hm1, hm2, hm4]
      rw [hu_supp m hnot]
      simp [hm0, hm1, hm2, hm4]
    have hsum4 : u B₀ + u B₁ + u B₂ + u 4 = 1 := by
      have hs := hu_sum
      conv_lhs at hs => rw [hu_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSumSingle8, mul_one] at hs
      exact hs
    have hL_eq : L₈ k u = u B₀ • q₀ + u B₁ • q₁ + u B₂ • q₂ + u 4 • p₀ := by
      conv_lhs => rw [hu_eq]
      simp only [L₈, map_add, map_smul, Fintype.linearCombination_apply_single, one_smul]
      rw [hPos_B0 k, hPos_B1 k, hPos_B2 k, hPos_4 k]
    exact ⟨hu_eq, hsum4, hL_eq⟩

  have hBase_inj : ∀ k : Fin 4, Set.InjOn (L₈ k) (carrierList (S_init k)) := by
    intro k u₁ hu₁ u₂ hu₂ hEq
    rcases hu₁ with ⟨s₁, hs₁, hu₁_mem⟩
    rcases hu₂ with ⟨s₂, hs₂, hu₂_mem⟩
    simp only [S_init, List.mem_singleton] at hs₁ hs₂
    subst hs₁; subst hs₂
    obtain ⟨hu₁_eq, hsum₁, hL₁⟩ := hInit_decomp k u₁ hu₁_mem
    obtain ⟨hu₂_eq, hsum₂, hL₂⟩ := hInit_decomp k u₂ hu₂_mem
    let B₀ := (others4 k).1
    let B₁ := (others4 k).2.1
    let B₂ := (others4 k).2.2
    have hEqVec :
        u₁ B₀ • q₀ + u₁ B₁ • q₁ + u₁ B₂ • q₂ + u₁ 4 • p₀ =
        u₂ B₀ • q₀ + u₂ B₁ • q₁ + u₂ B₂ • q₂ + u₂ 4 • p₀ := by
      rw [← hL₁, ← hL₂, hEq]
    have hc0 : 2 * u₁ B₀ - u₁ B₁ - u₁ B₂ = 2 * u₂ B₀ - u₂ B₁ - u₂ B₂ := by
      have h := congrArg (fun v : R3 => v 0) hEqVec
      simp only [q₀, q₁, q₂, p₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk0] at h
      linarith
    have hc1 : -u₁ B₀ + 2 * u₁ B₁ - u₁ B₂ = -u₂ B₀ + 2 * u₂ B₁ - u₂ B₂ := by
      have h := congrArg (fun v : R3 => v 1) hEqVec
      simp only [q₀, q₁, q₂, p₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk1] at h
      linarith
    have hc2 : u₁ 4 = u₂ 4 := by
      have h := congrArg (fun v : R3 => v 2) hEqVec
      simp only [q₀, q₁, q₂, p₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmk2] at h
      linarith
    have heB0 : u₁ B₀ = u₂ B₀ := by linarith
    have heB1 : u₁ B₁ = u₂ B₁ := by linarith
    have heB2 : u₁ B₂ = u₂ B₂ := by linarith
    rw [hu₁_eq, hu₂_eq, heB0, heB1, heB2, hc2]

  have hBase_surj : ∀ k : Fin 4, P_std ⊆ L₈ k '' carrierList (S_init k) := by
    intro k x ⟨hx2, hx0, hx1, hxs⟩
    let B₀ := (others4 k).1
    let B₁ := (others4 k).2.1
    let B₂ := (others4 k).2.2
    let b₀ : ℝ := (1 + x 0 - x 2) / 3
    let b₁ : ℝ := (1 + x 1 - x 2) / 3
    let b₂ : ℝ := (1 - x 0 - x 1 - x 2) / 3
    let b₃ : ℝ := x 2
    have hb0 : 0 ≤ b₀ := by dsimp [b₀]; linarith
    have hb1 : 0 ≤ b₁ := by dsimp [b₁]; linarith
    have hb2 : 0 ≤ b₂ := by dsimp [b₂]; linarith
    have hb3 : 0 ≤ b₃ := hx2
    let u_x : Fin 8 → ℝ :=
      b₀ • Pi.single B₀ (1 : ℝ) + b₁ • Pi.single B₁ (1 : ℝ) +
      b₂ • Pi.single B₂ (1 : ℝ) + b₃ • Pi.single 4 (1 : ℝ)
    have hSingle_nn : ∀ (j m : Fin 8), 0 ≤ (Pi.single j (1 : ℝ) : Fin 8 → ℝ) m := by
      intro j m; simp only [Pi.single_apply]; split_ifs <;> norm_num
    refine ⟨u_x, ⟨{B₀, B₁, B₂, 4}, by simp [S_init, B₀, B₁, B₂], ?_, ?_, ?_⟩, ?_⟩
    · intro m
      simp only [u_x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg
        (add_nonneg
          (add_nonneg (mul_nonneg hb0 (hSingle_nn B₀ m)) (mul_nonneg hb1 (hSingle_nn B₁ m)))
          (mul_nonneg hb2 (hSingle_nn B₂ m)))
        (mul_nonneg hb3 (hSingle_nn 4 m))
    · simp only [u_x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSumSingle8, mul_one]
      dsimp [b₀, b₁, b₂, b₃]
      ring
    · intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      rcases hm with ⟨hm0, hm1, hm2, hm4⟩
      simp [u_x, hm0, hm1, hm2, hm4]
    · simp only [L₈, u_x, map_add, map_smul, Fintype.linearCombination_apply_single, one_smul]
      rw [hPos_B0 k, hPos_B1 k, hPos_B2 k, hPos_4 k]
      ext c
      fin_cases c <;>
        simp [b₀, b₁, b₂, b₃, q₀, q₁, q₂, p₀, BraidClosure.mkR3,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        ring

  have hStellarStep :
      ∀ (P : Fin 8 → R3) (a b c m : Fin 8),
        a ≠ b → a ≠ c → a ≠ m → b ≠ c → b ≠ m → c ≠ m →
        ∀ (S : List (Finset (Fin 8))),
          (∀ s ∈ S, m ∉ s) →
          (3 : ℝ) • P m = P a + P b + P c →
          let L_P : (Fin 8 → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ P
          let S' := stellarSubdivList a b c m S
          L_P '' carrierList S' = L_P '' carrierList S ∧
          (Set.InjOn L_P (carrierList S) → Set.InjOn L_P (carrierList S')) := by
    intro P a b c m hab hac ham hbc hbm hcm S hFresh hCent
    let L_P : (Fin 8 → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ P
    let S' := stellarSubdivList a b c m S
    let Δ_vec : Fin 8 → ℝ :=
      -Pi.single a (1 : ℝ) - Pi.single b (1 : ℝ) - Pi.single c (1 : ℝ) +
        (3 : ℝ) • Pi.single m (1 : ℝ)
    let μ : (Fin 8 → ℝ) → ℝ := fun u => min (u a) (min (u b) (u c))
    let Φ : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun u => u + μ u • Δ_vec
    let Ψ : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun w => w - (w m / 3) • Δ_vec

    have hΔ_a : Δ_vec a = -1 := by simp [Δ_vec, hab, hac, ham]
    have hΔ_b : Δ_vec b = -1 := by simp [Δ_vec, Ne.symm hab, hbc, hbm]
    have hΔ_c : Δ_vec c = -1 := by simp [Δ_vec, Ne.symm hac, Ne.symm hbc, hcm]
    have hΔ_m : Δ_vec m = 3 := by simp [Δ_vec, Ne.symm ham, Ne.symm hbm, Ne.symm hcm]
    have hΔ_other : ∀ x : Fin 8, x ≠ a → x ≠ b → x ≠ c → x ≠ m → Δ_vec x = 0 := by
      intro x hxa hxb hxc hxm
      simp [Δ_vec, hxa, hxb, hxc, hxm]
    have hΔ_sum : (∑ x : Fin 8, Δ_vec x) = 0 := by
      simp only [Δ_vec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
        hSumSingle8]
      norm_num
    have hLP_Δ : L_P Δ_vec = 0 := by
      simp only [L_P, Δ_vec, map_add, map_sub, map_neg, map_smul,
        Fintype.linearCombination_apply_single, one_smul]
      rw [hCent]
      abel
    have hLP_Φ : ∀ u : Fin 8 → ℝ, L_P (Φ u) = L_P u := by
      intro u; simp [Φ, map_add, map_smul, hLP_Δ]
    have hLP_Ψ : ∀ w : Fin 8 → ℝ, L_P (Ψ w) = L_P w := by
      intro w; simp [Ψ, map_sub, map_smul, hLP_Δ]
    have hLeftInv_of_mu0 : ∀ w : Fin 8 → ℝ, μ w = 0 → Φ (Ψ w) = w := by
      intro w hμ0
      let d : ℝ := w m / 3
      have hΨa : (Ψ w) a = w a + d := by simp [Ψ, d, hΔ_a]
      have hΨb : (Ψ w) b = w b + d := by simp [Ψ, d, hΔ_b]
      have hΨc : (Ψ w) c = w c + d := by simp [Ψ, d, hΔ_c]
      have hμΨ : μ (Ψ w) = d := by
        dsimp only [μ]
        rw [hΨa, hΨb, hΨc, min_add_add_right, min_add_add_right]
        change μ w + d = d
        rw [hμ0, zero_add]
      dsimp only [Φ]
      rw [hμΨ]
      dsimp only [Ψ, d]
      abel

    have hΦ_maps : ∀ u ∈ carrierList S, Φ u ∈ carrierList S' := by
      rintro u ⟨s, hs, hu_nn, hu_sum, hu_supp⟩
      have hμ_nn : 0 ≤ μ u := le_min (hu_nn a) (le_min (hu_nn b) (hu_nn c))
      have hμ_le_a : μ u ≤ u a := min_le_left _ _
      have hμ_le_b : μ u ≤ u b := le_trans (min_le_right _ _) (min_le_left _ _)
      have hμ_le_c : μ u ≤ u c := le_trans (min_le_right _ _) (min_le_right _ _)
      have hΦ_nn : ∀ x : Fin 8, 0 ≤ (Φ u) x := by
        intro x
        by_cases hxa : x = a
        · subst x; simp [Φ, hΔ_a]; linarith
        by_cases hxb : x = b
        · subst x; simp [Φ, hΔ_b]; linarith
        by_cases hxc : x = c
        · subst x; simp [Φ, hΔ_c]; linarith
        by_cases hxm : x = m
        · subst x; simp [Φ, hΔ_m]; linarith [hu_nn m]
        simp [Φ, hΔ_other x hxa hxb hxc hxm, hu_nn x]
      have hΦ_sum : (∑ x : Fin 8, (Φ u) x) = 1 := by
        simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hΔ_sum, mul_zero, add_zero, hu_sum]
      by_cases habc : ({a, b, c} : Finset (Fin 8)) ⊆ s
      · have hSubCase : ∀ z : Fin 8,
            (z = c ∨ z = a ∨ z = b) → μ u = u z →
            insert m (s.erase z) ∈ S' →
            Φ u ∈ carrierList S' := by
          intro z hz_mem hμ_eq hz_in
          refine ⟨insert m (s.erase z), hz_in, hΦ_nn, hΦ_sum, ?_⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and] at hx
          rcases hx with ⟨hxm, hx_er⟩
          by_cases hxz : x = z
          · subst x
            rcases hz_mem with rfl | rfl | rfl
            · simp [Φ, hΔ_c, hμ_eq]
            · simp [Φ, hΔ_a, hμ_eq]
            · simp [Φ, hΔ_b, hμ_eq]
          · have hxs : x ∉ s := hx_er hxz
            have hxa : x ≠ a := fun h => hxs (h ▸ habc (by simp))
            have hxb : x ≠ b := fun h => hxs (h ▸ habc (by simp))
            have hxc : x ≠ c := fun h => hxs (h ▸ habc (by simp))
            simp [Φ, hΔ_other x hxa hxb hxc hxm, hu_supp x hxs]
        rcases min_choice (u a) (min (u b) (u c)) with h1 | h1
        · refine hSubCase a (Or.inr (Or.inl rfl)) h1 ?_
          dsimp only [S', stellarSubdivList]
          exact List.mem_flatMap.mpr ⟨s, hs, by simp [habc]⟩
        · rcases min_choice (u b) (u c) with h2 | h2
          · refine hSubCase b (Or.inr (Or.inr rfl)) (h1.trans h2) ?_
            dsimp only [S', stellarSubdivList]
            exact List.mem_flatMap.mpr ⟨s, hs, by simp [habc]⟩
          · refine hSubCase c (Or.inl rfl) (h1.trans h2) ?_
            dsimp only [S', stellarSubdivList]
            exact List.mem_flatMap.mpr ⟨s, hs, by simp [habc]⟩
      · have h_not_all : a ∉ s ∨ b ∉ s ∨ c ∉ s := by
          by_contra h_all
          apply habc
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> tauto
        have hμ0 : μ u = 0 := by
          rcases h_not_all with ha | hb | hc
          · linarith [hu_supp a ha]
          · linarith [hu_supp b hb]
          · linarith [hu_supp c hc]
        have hΦ_eq : Φ u = u := by simp [Φ, hμ0]
        rw [hΦ_eq]
        refine ⟨s, ?_, hu_nn, hu_sum, hu_supp⟩
        dsimp only [S', stellarSubdivList]
        exact List.mem_flatMap.mpr ⟨s, hs, by simp [habc]⟩

    have hΨ_maps : ∀ w ∈ carrierList S', Ψ w ∈ carrierList S ∧ Φ (Ψ w) = w := by
      rintro w ⟨s', hs', hw_nn, hw_sum, hw_supp⟩
      dsimp only [S', stellarSubdivList] at hs'
      rcases List.mem_flatMap.mp hs' with ⟨s, hs, hs'_in⟩
      have hm_not_s : m ∉ s := hFresh s hs
      have hμw_nn : 0 ≤ μ w := le_min (hw_nn a) (le_min (hw_nn b) (hw_nn c))
      by_cases habc : ({a, b, c} : Finset (Fin 8)) ⊆ s
      · simp only [habc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs'_in
        have h_mu0_sub : μ w = 0 ∧ s' ⊆ insert m s := by
          rcases hs'_in with rfl | rfl | rfl
          · have hc_out : c ∉ insert m (s.erase c) := by
              simp [Finset.mem_insert, Finset.mem_erase, hcm]
            have hwc0 : w c = 0 := hw_supp c hc_out
            have hle : μ w ≤ w c := le_trans (min_le_right _ _) (min_le_right _ _)
            exact ⟨by linarith, fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_erase] at hx ⊢; tauto⟩
          · have ha_out : a ∉ insert m (s.erase a) := by
              simp [Finset.mem_insert, Finset.mem_erase, ham]
            have hwa0 : w a = 0 := hw_supp a ha_out
            have hle : μ w ≤ w a := min_le_left _ _
            exact ⟨by linarith, fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_erase] at hx ⊢; tauto⟩
          · have hb_out : b ∉ insert m (s.erase b) := by
              simp [Finset.mem_insert, Finset.mem_erase, hbm]
            have hwb0 : w b = 0 := hw_supp b hb_out
            have hle : μ w ≤ w b := le_trans (min_le_right _ _) (min_le_left _ _)
            exact ⟨by linarith, fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_erase] at hx ⊢; tauto⟩
        have hd_nn : 0 ≤ w m / 3 := by linarith [hw_nn m]
        have hΨ_nn : ∀ x : Fin 8, 0 ≤ (Ψ w) x := by
          intro x
          by_cases hxa : x = a
          · subst x; simp [Ψ, hΔ_a]; linarith [hw_nn a]
          by_cases hxb : x = b
          · subst x; simp [Ψ, hΔ_b]; linarith [hw_nn b]
          by_cases hxc : x = c
          · subst x; simp [Ψ, hΔ_c]; linarith [hw_nn c]
          by_cases hxm : x = m
          · subst x; simp [Ψ, hΔ_m]
          simp [Ψ, hΔ_other x hxa hxb hxc hxm, hw_nn x]
        have hΨ_sum : (∑ x : Fin 8, (Ψ w) x) = 1 := by
          simp only [Ψ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
            ← Finset.mul_sum, hΔ_sum, mul_zero, sub_zero, hw_sum]
        have hΨ_supp : ∀ x : Fin 8, x ∉ s → (Ψ w) x = 0 := by
          intro x hxs
          by_cases hxm : x = m
          · subst x; simp [Ψ, hΔ_m]
          · have hx_not_ins : x ∉ insert m s := by simp [hxm, hxs]
            have hx_not_s' : x ∉ s' := fun h => hx_not_ins (h_mu0_sub.2 h)
            have hxa : x ≠ a := fun h => hxs (h ▸ habc (by simp))
            have hxb : x ≠ b := fun h => hxs (h ▸ habc (by simp))
            have hxc : x ≠ c := fun h => hxs (h ▸ habc (by simp))
            simp [Ψ, hΔ_other x hxa hxb hxc hxm, hw_supp x hx_not_s']
        exact ⟨⟨s, hs, hΨ_nn, hΨ_sum, hΨ_supp⟩, hLeftInv_of_mu0 w h_mu0_sub.1⟩
      · simp only [habc, ↓reduceIte, List.mem_singleton] at hs'_in
        subst s'
        have hwm0 : w m = 0 := hw_supp m hm_not_s
        have hΨ_eq : Ψ w = w := by simp [Ψ, hwm0]
        have h_not_all : a ∉ s ∨ b ∉ s ∨ c ∉ s := by
          by_contra h_all
          apply habc
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> tauto
        have hμw0 : μ w = 0 := by
          have hle_a : μ w ≤ w a := min_le_left _ _
          have hle_b : μ w ≤ w b := le_trans (min_le_right _ _) (min_le_left _ _)
          have hle_c : μ w ≤ w c := le_trans (min_le_right _ _) (min_le_right _ _)
          rcases h_not_all with ha | hb | hc
          · linarith [hw_supp a ha]
          · linarith [hw_supp b hb]
          · linarith [hw_supp c hc]
        refine ⟨?_, hLeftInv_of_mu0 w hμw0⟩
        rw [hΨ_eq]
        exact ⟨s, hs, hw_nn, hw_sum, hw_supp⟩

    refine ⟨Set.Subset.antisymm ?_ ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨Ψ w, (hΨ_maps w hw).1, hLP_Ψ w⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨Φ u, hΦ_maps u hu, hLP_Φ u⟩
    · intro hInj w₁ hw₁ w₂ hw₂ hEq
      have hΨ1 := hΨ_maps w₁ hw₁
      have hΨ2 := hΨ_maps w₂ hw₂
      have hEqΨ : Ψ w₁ = Ψ w₂ := hInj hΨ1.1 hΨ2.1 (by rw [hLP_Ψ, hLP_Ψ, hEq])
      rw [← hΨ1.2, ← hΨ2.2, hEqΨ]

  let K₈ : ZHCombMan3 :=
    { n := 8
      tets := wtShell12Pattern.map (omfgShellPatTet vr2_8 vr3_8) }
  let S_mid_8 : Set (Fin 8 → ℝ) :=
    ⋃ i : Fin 4, zhSimplexCarrier 8 ((Finset.univ.erase i).image vr2_8)

  have hStar8_eq : ∀ k : Fin 4, K₈.closedStar (vr2_8 k) = carrierList (stellarList8 k) := by
    intro k
    ext u
    constructor
    · rintro ⟨t, ht, hvk, hut⟩
      simp only [K₈, List.mem_map] at ht
      rcases ht with ⟨pat, hpat, rfl⟩
      exact ⟨zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat),
        hPat_to_stellar k pat hpat hvk, hut⟩
    · rintro ⟨s, hs, hus⟩
      obtain ⟨pat, hpat, hvk, rfl⟩ := hStellar_to_pat k s hs
      exact ⟨omfgShellPatTet vr2_8 vr3_8 pat,
        List.mem_map.mpr ⟨pat, hpat, rfl⟩, hvk, hus⟩

  have hStep0 : ∀ k : Fin 4,
      L₈ k '' carrierList (S_0 k) = L₈ k '' carrierList (S_init k) ∧
      (Set.InjOn (L₈ k) (carrierList (S_init k)) → Set.InjOn (L₈ k) (carrierList (S_0 k))) := by
    intro k
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hDist0 k
    exact hStellarStep (starPos8 k) (others4 k).1 (others4 k).2.1 (others4 k).2.2 (vr2_8 k)
      h1 h2 h3 h4 h5 h6 (S_init k) (hFresh0 k) (hCent0 k)
  have hStep1 : ∀ k : Fin 4,
      L₈ k '' carrierList (S_1 k) = L₈ k '' carrierList (S_0 k) ∧
      (Set.InjOn (L₈ k) (carrierList (S_0 k)) → Set.InjOn (L₈ k) (carrierList (S_1 k))) := by
    intro k
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hDist1 k
    exact hStellarStep (starPos8 k) 4 (others4 k).2.1 (others4 k).2.2 5
      h1 h2 h3 h4 h5 h6 (S_0 k) (hFresh1 k) (hCent1 k)
  have hStep2 : ∀ k : Fin 4,
      L₈ k '' carrierList (S_2 k) = L₈ k '' carrierList (S_1 k) ∧
      (Set.InjOn (L₈ k) (carrierList (S_1 k)) → Set.InjOn (L₈ k) (carrierList (S_2 k))) := by
    intro k
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hDist2 k
    exact hStellarStep (starPos8 k) 4 5 (others4 k).2.2 6
      h1 h2 h3 h4 h5 h6 (S_1 k) (hFresh2 k) (hCent2 k)
  have hStep3 : ∀ k : Fin 4,
      L₈ k '' carrierList (S_3 k) = L₈ k '' carrierList (S_2 k) ∧
      (Set.InjOn (L₈ k) (carrierList (S_2 k)) → Set.InjOn (L₈ k) (carrierList (S_3 k))) := by
    intro k
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hDist3
    exact hStellarStep (starPos8 k) 4 5 6 7
      h1 h2 h3 h4 h5 h6 (S_2 k) (hFresh3 k) (hCent3 k)

  have hStar8_img_inj : ∀ k : Fin 4,
      L₈ k '' K₈.closedStar (vr2_8 k) = L₈ k '' carrierList (S_init k) ∧
      Set.InjOn (L₈ k) (K₈.closedStar (vr2_8 k)) := by
    intro k
    rw [hStar8_eq k]
    fin_cases k
    · dsimp only [stellarList8]
      exact ⟨(hStep0 0).1, (hStep0 0).2 (hBase_inj 0)⟩
    · dsimp only [stellarList8]
      exact ⟨(hStep1 1).1.trans (hStep0 1).1,
        (hStep1 1).2 ((hStep0 1).2 (hBase_inj 1))⟩
    · dsimp only [stellarList8]
      exact ⟨(hStep2 2).1.trans ((hStep1 2).1.trans (hStep0 2).1),
        (hStep2 2).2 ((hStep1 2).2 ((hStep0 2).2 (hBase_inj 2)))⟩
    · dsimp only [stellarList8]
      exact ⟨(hStep3 3).1.trans ((hStep2 3).1.trans ((hStep1 3).1.trans (hStep0 3).1)),
        (hStep3 3).2 ((hStep2 3).2 ((hStep1 3).2 ((hStep0 3).2 (hBase_inj 3))))⟩

  have hStar8_ball : ∀ k : Fin 4,
      {x : R3 | x ∈ Metric.ball (0 : R3) (1 / 4) ∧ 0 ≤ x 2} ⊆
        L₈ k '' K₈.closedStar (vr2_8 k) := by
    intro k
    rw [(hStar8_img_inj k).1]
    exact hHalfBall_sub_Pstd.trans (hBase_surj k)

  have hL8_z : ∀ (k : Fin 4) (u : Fin 8 → ℝ),
      (L₈ k u) 2 = u 4 + (1 / 3 : ℝ) * u 5 + (4 / 9 : ℝ) * u 6 + (16 / 27 : ℝ) * u 7 := by
    intro k u
    fin_cases k <;>
    · simp [L₈, Fintype.linearCombination_apply, Fin.sum_univ_eight,
        starPos8, others4, vr2_8, q₀, q₁, q₂, p₀, p₁, p₂, p₃, BraidClosure.mkR3]
      ring

  have hStar8_z : ∀ (k : Fin 4), ∀ u ∈ K₈.closedStar (vr2_8 k),
      0 ≤ (L₈ k u) 2 ∧ ((L₈ k u) 2 = 0 ↔ u ∈ S_mid_8) := by
    intro k u ⟨t, ht, _, hu_nn, hu_sum, hu_supp⟩
    simp only [K₈, List.mem_map] at ht
    rcases ht with ⟨pat, hpat, rfl⟩
    refine ⟨by rw [hL8_z]; linarith [hu_nn 4, hu_nn 5, hu_nn 6, hu_nn 7], ?_⟩
    constructor
    · intro hz0
      rw [hL8_z] at hz0
      have hu4 : u 4 = 0 := by linarith [hu_nn 4, hu_nn 5, hu_nn 6, hu_nn 7]
      have hu5 : u 5 = 0 := by linarith [hu_nn 4, hu_nn 5, hu_nn 6, hu_nn 7]
      have hu6 : u 6 = 0 := by linarith [hu_nn 4, hu_nn 5, hu_nn 6, hu_nn 7]
      have hu7 : u 7 = 0 := by linarith [hu_nn 4, hu_nn 5, hu_nn 6, hu_nn 7]
      obtain ⟨i, hi_omit⟩ := hPat_omit_vr2 pat hpat
      have hui : u (vr2_8 i) = 0 := hu_supp (vr2_8 i) hi_omit
      refine Set.mem_iUnion.mpr ⟨i, hu_nn, hu_sum, ?_⟩
      intro m hm
      by_cases hm4 : m.val < 4
      · let j : Fin 4 := ⟨m.val, hm4⟩
        have hmj : vr2_8 j = m := by ext; rfl
        by_cases hji : j = i
        · rw [← hmj, hji, hui]
        · exfalso
          apply hm
          rw [← hmj]
          exact Finset.mem_image_of_mem vr2_8 (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      · have hval : m.val = 4 ∨ m.val = 5 ∨ m.val = 6 ∨ m.val = 7 := by omega
        rcases hval with h4 | h5 | h6 | h7
        · exact (show m = 4 by ext; exact h4) ▸ hu4
        · exact (show m = 5 by ext; exact h5) ▸ hu5
        · exact (show m = 6 by ext; exact h6) ▸ hu6
        · exact (show m = 7 by ext; exact h7) ▸ hu7
    · intro hu_mid
      rcases Set.mem_iUnion.mp hu_mid with ⟨i, _, _, hu_mid_supp⟩
      obtain ⟨h4_out, h5_out, h6_out, h7_out⟩ := hMid8_no_vr3 i
      rw [hL8_z, hu_mid_supp 4 h4_out, hu_mid_supp 5 h5_out,
        hu_mid_supp 6 h6_out, hu_mid_supp 7 h7_out]
      norm_num

  intro K v_r2 v_r3 hInj2 hInj3 hDisj hPatIn hIso
  dsimp only
  let S_mid : Set (Fin K.n → ℝ) :=
    ⋃ i : Fin 4, zhSimplexCarrier K.n ((Finset.univ.erase i).image v_r2)
  let emb8 : Fin 8 → Fin K.n := fun m =>
    if h : m.val < 4 then v_r2 ⟨m.val, h⟩ else v_r3 ⟨m.val - 4, by omega⟩
  let pull8 : (Fin K.n → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) :=
    { toFun := fun w m => w (emb8 m)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let push8 : (Fin 8 → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := pbtcPushLinear emb8

  have hEmb_vr2 : ∀ i : Fin 4, emb8 (vr2_8 i) = v_r2 i := by
    intro i
    simp [emb8, vr2_8, i.isLt]
  have hEmb_vr3 : ∀ j : Fin 4, emb8 (vr3_8 j) = v_r3 j := by
    intro j
    have hnot : ¬ (4 + j.val < 4) := by omega
    dsimp only [emb8, vr3_8]
    simp only [hnot, ↓reduceDIte]
    congr 1
    ext
    dsimp only
    omega
  have hEmb_inj : Function.Injective emb8 := by
    intro m₁ m₂ hEq
    dsimp only [emb8] at hEq
    by_cases h1 : m₁.val < 4 <;> by_cases h2 : m₂.val < 4
    · simp only [h1, h2, ↓reduceDIte] at hEq
      have h := congrArg Fin.val (hInj2 hEq)
      dsimp only at h
      exact Fin.ext h
    · simp only [h1, h2, ↓reduceDIte] at hEq
      exact (hDisj _ _ hEq).elim
    · simp only [h1, h2, ↓reduceDIte] at hEq
      exact (hDisj _ _ hEq.symm).elim
    · simp only [h1, h2, ↓reduceDIte] at hEq
      have h := congrArg Fin.val (hInj3 hEq)
      dsimp only at h
      ext
      omega

  have hPull_single : ∀ m : Fin 8, pull8 (Pi.single (emb8 m) (1 : ℝ)) = Pi.single m (1 : ℝ) := by
    intro m
    ext m'
    simp [pull8, Pi.single_apply, hEmb_inj.eq_iff]
  have hPush_apply : ∀ (u : Fin 8 → ℝ) (v : Fin K.n),
      push8 u v = ∑ m : Fin 8, if v = emb8 m then u m else 0 := by
    intro u v
    simp only [push8, pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    split_ifs <;> ring
  have hPull_push : ∀ u : Fin 8 → ℝ, pull8 (push8 u) = u := by
    intro u
    ext m₀
    change push8 u (emb8 m₀) = u m₀
    rw [hPush_apply]
    simp [hEmb_inj.eq_iff]
  have hSum_push : ∀ u : Fin 8 → ℝ, (∑ v : Fin K.n, push8 u v) = ∑ m : Fin 8, u m := by
    intro u
    simp_rw [hPush_apply]
    rw [Finset.sum_comm]
    simp

  have hSimp_bridge : ∀ s : Finset (Fin 8),
      (∀ u ∈ zhSimplexCarrier 8 s, push8 u ∈ zhSimplexCarrier K.n (s.image emb8)) ∧
      (∀ w ∈ zhSimplexCarrier K.n (s.image emb8),
        pull8 w ∈ zhSimplexCarrier 8 s ∧ push8 (pull8 w) = w) := by
    intro s
    constructor
    · rintro u ⟨hu_nn, hu_sum, hu_supp⟩
      refine ⟨?_, ?_, ?_⟩
      · intro v
        rw [hPush_apply]
        exact Finset.sum_nonneg (fun m _ => by
          split_ifs
          · exact hu_nn m
          · exact le_rfl)
      · rw [hSum_push, hu_sum]
      · intro v hv
        rw [hPush_apply]
        refine Finset.sum_eq_zero (fun m _ => ?_)
        split_ifs with hveq
        · exact hu_supp m (fun hms => hv (hveq ▸ Finset.mem_image_of_mem emb8 hms))
        · rfl
    · rintro w ⟨hw_nn, hw_sum, hw_supp⟩
      have hPP : push8 (pull8 w) = w := by
        ext v
        by_cases hv_im : ∃ m : Fin 8, emb8 m = v
        · rcases hv_im with ⟨m₀, rfl⟩
          change (pull8 (push8 (pull8 w))) m₀ = w (emb8 m₀)
          rw [hPull_push]
          rfl
        · simp only [not_exists] at hv_im
          have hv_not_s : v ∉ s.image emb8 := by
            intro h
            rcases Finset.mem_image.mp h with ⟨m, _, hm⟩
            exact hv_im m hm
          rw [hw_supp v hv_not_s, hPush_apply]
          exact Finset.sum_eq_zero (fun m _ => by simp [Ne.symm (hv_im m)])
      refine ⟨⟨fun m => hw_nn (emb8 m), ?_, ?_⟩, hPP⟩
      · rw [← hSum_push, hPP, hw_sum]
      · intro m hm
        change w (emb8 m) = 0
        apply hw_supp
        intro him
        rcases Finset.mem_image.mp him with ⟨m', hm', hEq⟩
        exact hm (hEmb_inj hEq ▸ hm')

  have hSlot_emb : ∀ (b : Bool) (i : Fin 4),
      emb8 (if b then vr2_8 i else vr3_8 i) = if b then v_r2 i else v_r3 i := by
    intro b i; cases b <;> simp [hEmb_vr2, hEmb_vr3]
  have hPat_finset : ∀ pat,
      zhTetFinset (omfgShellPatTet v_r2 v_r3 pat) =
        (zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat)).image emb8 := by
    intro pat
    simp only [omfgShellPatTet, zhTetFinset, Finset.image_insert, Finset.image_singleton,
      hSlot_emb]
  have hErase_finset : ∀ i : Fin 4,
      ((Finset.univ.erase i).image vr2_8).image emb8 = (Finset.univ.erase i).image v_r2 := by
    intro i
    rw [Finset.image_image]
    ext x
    simp [Function.comp, hEmb_vr2]

  intro k
  have hStar_fwd : ∀ w ∈ K.closedStar (v_r2 k),
      pull8 w ∈ K₈.closedStar (vr2_8 k) ∧ push8 (pull8 w) = w := by
    rintro w ⟨t, ht, hvk, hwt⟩
    obtain ⟨pat, hpat, rfl⟩ := hIso t ht ⟨k, hvk⟩
    rw [hPat_finset pat] at hvk hwt
    have hvk8 : vr2_8 k ∈ zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat) := by
      rw [← hEmb_vr2 k] at hvk
      rcases Finset.mem_image.mp hvk with ⟨m, hm, hEq⟩
      exact hEmb_inj hEq ▸ hm
    have hBr := (hSimp_bridge (zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat))).2 w hwt
    exact ⟨⟨omfgShellPatTet vr2_8 vr3_8 pat, List.mem_map.mpr ⟨pat, hpat, rfl⟩, hvk8, hBr.1⟩,
      hBr.2⟩

  have hStar_bwd : ∀ u ∈ K₈.closedStar (vr2_8 k), push8 u ∈ K.closedStar (v_r2 k) := by
    rintro u ⟨t₈, ht₈, hvk8, hut₈⟩
    simp only [K₈, List.mem_map] at ht₈
    rcases ht₈ with ⟨pat, hpat, rfl⟩
    have ht_in : omfgShellPatTet v_r2 v_r3 pat ∈ K.tets := hPatIn pat hpat
    have hvk : v_r2 k ∈ zhTetFinset (omfgShellPatTet v_r2 v_r3 pat) := by
      rw [hPat_finset pat, ← hEmb_vr2 k]
      exact Finset.mem_image_of_mem emb8 hvk8
    have hpush_mem : push8 u ∈ zhSimplexCarrier K.n (zhTetFinset (omfgShellPatTet v_r2 v_r3 pat)) := by
      rw [hPat_finset pat]
      exact (hSimp_bridge _).1 u hut₈
    exact ⟨omfgShellPatTet v_r2 v_r3 pat, ht_in, hvk, hpush_mem⟩

  let L_k : (Fin K.n → ℝ) →ₗ[ℝ] R3 := (L₈ k).comp pull8
  refine ⟨L_k, ?_, ?_, ?_, ?_⟩
  · dsimp only [L_k, LinearMap.coe_comp, Function.comp_apply]
    rw [← hEmb_vr2 k, hPull_single (vr2_8 k)]
    simp [L₈, Fintype.linearCombination_apply_single, hPos_k k]
  · intro w₁ hw₁ w₂ hw₂ hEq
    dsimp only [L_k, LinearMap.coe_comp, Function.comp_apply] at hEq
    have h1 := hStar_fwd w₁ hw₁
    have h2 := hStar_fwd w₂ hw₂
    have hPullEq : pull8 w₁ = pull8 w₂ := (hStar8_img_inj k).2 h1.1 h2.1 hEq
    rw [← h1.2, ← h2.2, hPullEq]
  · intro w hw
    have h1 := hStar_fwd w hw
    have hz8 := hStar8_z k (pull8 w) h1.1
    dsimp only [L_k, LinearMap.coe_comp, Function.comp_apply]
    refine ⟨hz8.1, hz8.2.trans ?_⟩
    constructor
    · intro hp_mid
      rcases Set.mem_iUnion.mp hp_mid with ⟨i, hi_mem⟩
      have hpush_mem := (hSimp_bridge ((Finset.univ.erase i).image vr2_8)).1 (pull8 w) hi_mem
      rw [h1.2, hErase_finset i] at hpush_mem
      exact Set.mem_iUnion.mpr ⟨i, hpush_mem⟩
    · intro hw_mid
      rcases Set.mem_iUnion.mp hw_mid with ⟨i, hi_mem⟩
      rw [← hErase_finset i] at hi_mem
      have hpull_mem := ((hSimp_bridge ((Finset.univ.erase i).image vr2_8)).2 w hi_mem).1
      exact Set.mem_iUnion.mpr ⟨i, hpull_mem⟩
  · intro x hx
    obtain ⟨u, hu_mem, rfl⟩ := hStar8_ball k hx
    refine ⟨push8 u, hStar_bwd u hu_mem, ?_⟩
    dsimp only [L_k, LinearMap.coe_comp, Function.comp_apply]
    rw [hPull_push u]


theorem outer_manifold_frustum_graft_and_orientable_pl : (∀ (M : ZHCombMan3) (γ₀ : ℝ → (Fin M.n → ℝ)),
      IsZHOrientablePLMan3 M →
      ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
      Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) M.bdryCarrier →
      IsZHNullhomotopicLoopIn M.carrier γ₀ →
      ∃ (T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
        (C₀ : Set (Fin M.n → ℝ))
        (φ_star : Fin M.n → (Fin M.n → ℝ) → R3)
        (cells_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3),
        ZHClopenStarChartSpec M T₀ C₀ φ_star cells_vt ∧
        Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (C₀ ∩ M.bdryCarrier) ∧
        IsZHNullhomotopicLoopIn C₀ γ₀) →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    (∀ (M : ZHCombMan3)
      (T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
      (C₀ : Set (Fin M.n → ℝ))
      (φ_star : Fin M.n → (Fin M.n → ℝ) → R3)
      (cells_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3)
      (δ_mesh : ℝ),
      ZHClopenStarChartSpec M T₀ C₀ φ_star cells_vt →
      0 < δ_mesh →
      ZHRefLocalGlueSpec M T₀ φ_star cells_vt δ_mesh ∧
      ZHRawStarRefinementSpec M C₀ δ_mesh (zhRefBuildRaw M T₀ φ_star cells_vt δ_mesh)) →
    (∀ (K : ZHCombMan3) (v : Fin K.n) (L_v : (Fin K.n → ℝ) →ₗ[ℝ] R3) (δ : ℝ),
      (K.tets.map zhTetFinset).Nodup →
      (∀ t ∈ K.tets, (zhTetFinset t).card = 4) →
      (∃ t ∈ K.tets, v ∈ zhTetFinset t) →
      0 < δ →
      L_v (Pi.single v 1) = 0 →
      Set.InjOn L_v (K.closedStar v) →
      (∀ t ∈ K.tets, v ∈ zhTetFinset t → pkstTetDetL L_v t ≠ 0) →
      ((closedCube3 δ ⊆ L_v '' K.closedStar v →
        ∃ (φ_v : (Fin K.n → ℝ) → R3) (ψ_v : R3 → (Fin K.n → ℝ)),
          ContinuousOn φ_v (K.closedStar v) ∧
          IsZHChartPAOn (closedCube3 1) ψ_v ∧
          (∀ t ∈ K.tets, v ∈ zhTetFinset t →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t)) ∧
          Set.MapsTo φ_v (K.closedStar v) (closedCube3 1) ∧
          Set.MapsTo ψ_v (closedCube3 1) (K.closedStar v) ∧
          (∀ w ∈ K.closedStar v, ψ_v (φ_v w) = w) ∧
          (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
          φ_v (Pi.single v 1) = 0 ∧
          φ_v '' {w ∈ K.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1) ∧
       ((L_v '' K.closedStar v ⊆ {x : R3 | 0 ≤ x 2} ∧
         {x : R3 | x ∈ closedCube3 δ ∧ 0 ≤ x 2} ⊆ L_v '' K.closedStar v ∧
         K.closedStar v ∩ K.bdryCarrier = {w ∈ K.closedStar v | (L_v w) 2 = 0}) →
        ∃ (φ_v : (Fin K.n → ℝ) → R3) (ψ_v : R3 → (Fin K.n → ℝ)),
          let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
          ContinuousOn φ_v (K.closedStar v) ∧
          IsZHChartPAOn H_plus ψ_v ∧
          (∀ t ∈ K.tets, v ∈ zhTetFinset t →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t)) ∧
          Set.MapsTo φ_v (K.closedStar v) H_plus ∧
          Set.MapsTo ψ_v H_plus (K.closedStar v) ∧
          (∀ w ∈ K.closedStar v, ψ_v (φ_v w) = w) ∧
          (∀ x ∈ H_plus, φ_v (ψ_v x) = x) ∧
          φ_v (Pi.single v 1) = 0 ∧
          φ_v '' (K.closedStar v ∩ K.bdryCarrier) = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
          φ_v '' {w ∈ K.closedStar v | w v = 0} =
            {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}))) →
    ∀ (W₁₁ M₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁ : (Fin M₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_minus T_plus B_in₁ : Set (Fin M₁.n → ℝ))
      (r₂ r₃ r_mid α_gap δ_target : ℝ)
      (bdryCellPlanes : (Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) → List (R3 × ℝ)),
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₁ →
      IsPreconnected M₁.carrier →
      Set.InjOn ι₁ M₁.carrier →
      ι₁ '' M₁.carrier ⊆ W₁₁.carrier →
      Disjoint (ι₁ '' M₁.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) →
      IsClosed T_minus →
      IsClosed T_plus →
      IsClosed B_in₁ →
      Disjoint T_minus T_plus →
      Disjoint T_minus B_in₁ →
      Disjoint T_plus B_in₁ →
      M₁.bdryCarrier = T_minus ∪ T_plus ∪ B_in₁ →
      ι₁ '' B_in₁ = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) →
      3 / 8 < r₂ →
      r₂ < r₃ →
      r₃ < r_mid →
      r_mid < α_gap →
      α_gap < 1 / 2 →
      zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet α_gap \ wtOpenHomTet (1 / 4)) ⊆ ι₁ '' M₁.carrier →
      Disjoint (ι₁ '' (T_minus ∪ T_plus)) (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_gap) →
      0 < δ_target →
      ∃ (M₁_ext : ZHCombMan3)
        (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T'_minus T'_plus S_mid₁ : Set (Fin M₁_ext.n → ℝ))
        (v_r2₁ v_r3₁ : Fin 4 → Fin M₁_ext.n),
        IsZHOrientablePLMan3 M₁_ext ∧
        wtHasOuterShell12 W₁₁ M₁_ext t₀ ι₁_ext S_mid₁ r₂ r₃ v_r2₁ v_r3₁ ∧
        IsSBGOuterMeshSpec W₁₁ M₁ M₁_ext t₀ ι₁ ι₁_ext T_minus T_plus T'_minus T'_plus S_mid₁
          r₂ r_mid δ_target bdryCellPlanes :=
by
  classical
  intro hClopenStar hArrPoset hBuildRef hStarCharts
    W₁₁ M₁ t₀ ι₁ T_minus T_plus B_in₁ r₂ r₃ r_mid α_gap δ_target bdryCellPlanes
    hMan_W ht₀ hMan_M1 hPre_M1 hInj_ι1 hM1_sub_W hDisj_M1
    hCl_Tm hCl_Tp hCl_Bin1 hDisj_TmTp hDisj_TmBin hDisj_TpBin hBdry_M1 hImg_Bin1
    hr₂_gt hr₂_lt_r₃ hr₃_lt_mid hmid_lt_gap hα_gap_lt
    hCollar_in_M1 hDisj_Tpm_gap hδ_pos

  have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun x y z => by
    simp [BraidClosure.mkR3]
  have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun x y z => by
    simp [BraidClosure.mkR3]
  have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun x y z => by
    simp [BraidClosure.mkR3]
  have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i, P i := by
    intro P h0 h1 h2 i; fin_cases i <;> assumption
  have hFin4 : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := by
    intro P h0 h1 h2 h3 i; fin_cases i <;> assumption
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCard3Le : ∀ {α : Type} [DecidableEq α] (x y z : α), ({x, y, z} : Finset α).card ≤ 3 := by
    intro α _ x y z
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_of_eq (Finset.card_singleton z)))))

  have hDistinct4 : ∀ {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset q).card = 4 →
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
    intro m q hcard
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have hs : zhTetFinset q ⊆ {q.2.1, q.2.2.1, q.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have hle := le_trans (Finset.card_le_card hs) (hCard3Le _ _ _); omega
    · intro h
      have hs : zhTetFinset q ⊆ {q.2.1, q.2.2.1, q.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have hle := le_trans (Finset.card_le_card hs) (hCard3Le _ _ _); omega
    · intro h
      have hs : zhTetFinset q ⊆ {q.2.1, q.2.2.1, q.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have hle := le_trans (Finset.card_le_card hs) (hCard3Le _ _ _); omega
    · intro h
      have hs : zhTetFinset q ⊆ {q.1, q.2.2.1, q.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have hle := le_trans (Finset.card_le_card hs) (hCard3Le _ _ _); omega
    · intro h
      have hs : zhTetFinset q ⊆ {q.1, q.2.2.1, q.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have hle := le_trans (Finset.card_le_card hs) (hCard3Le _ _ _); omega
    · intro h
      have hs : zhTetFinset q ⊆ {q.1, q.2.1, q.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have hle := le_trans (Finset.card_le_card hs) (hCard3Le _ _ _); omega

  have hEmb_eval : ∀ {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset q).card = 4 → ∀ u : R3,
      zhStdTetEmbed m q u q.1 = 1 - u 0 - u 1 - u 2 ∧
      zhStdTetEmbed m q u q.2.1 = u 0 ∧
      zhStdTetEmbed m q u q.2.2.1 = u 1 ∧
      zhStdTetEmbed m q u q.2.2.2 = u 2 ∧
      (∀ i : Fin m, i ∉ zhTetFinset q → zhStdTetEmbed m q u i = 0) := by
    intro m q hcard u
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDistinct4 q hcard
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [zhStdTetEmbed, zhTetBaryComb, h01, h02, h03]
    · simp [zhStdTetEmbed, zhTetBaryComb, Ne.symm h01, h12, h13]
    · simp [zhStdTetEmbed, zhTetBaryComb, Ne.symm h02, Ne.symm h12, h23]
    · simp [zhStdTetEmbed, zhTetBaryComb, Ne.symm h03, Ne.symm h13, Ne.symm h23]
    · intro i hi
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨hn0, hn1, hn2, hn3⟩
      simp [zhStdTetEmbed, zhTetBaryComb, hn0, hn1, hn2, hn3]

  have hReadout_emb : ∀ {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset q).card = 4 → ∀ u : R3,
      fc1scTetReadout q (zhStdTetEmbed m q u) = u := by
    intro m q hcard u
    obtain ⟨_, h1, h2, h3, _⟩ := hEmb_eval q hcard u
    ext i; fin_cases i
    · change (BraidClosure.mkR3 (zhStdTetEmbed m q u q.2.1) _ _) 0 = u 0; rw [hmk0, h1]
    · change (BraidClosure.mkR3 _ (zhStdTetEmbed m q u q.2.2.1) _) 1 = u 1; rw [hmk1, h2]
    · change (BraidClosure.mkR3 _ _ (zhStdTetEmbed m q u q.2.2.2)) 2 = u 2; rw [hmk2, h3]

  have hEmb_mem_simp : ∀ {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset q).card = 4 → ∀ u ∈ stdTetSet3,
      zhStdTetEmbed m q u ∈ zhSimplexCarrier m (zhTetFinset q) := by
    rintro m q hcard u ⟨hu0, hu1, hu2, hus⟩
    obtain ⟨h0, h1, h2, h3, hout⟩ := hEmb_eval q hcard u
    refine ⟨?_, ?_, hout⟩
    · intro i
      by_cases hi : i ∈ zhTetFinset q
      · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · rw [h0]; linarith
        · rw [h1]; exact hu0
        · rw [h2]; exact hu1
        · rw [h3]; exact hu2
      · rw [hout i hi]
    · have hSingleSum : ∀ j : Fin m,
          ∑ x : Fin m, (Pi.single j (1 : ℝ) : Fin m → ℝ) x = 1 := fun j => by simp
      have hEq : zhStdTetEmbed m q u =
          (1 - u 0 - u 1 - u 2) • (Pi.single q.1 (1 : ℝ) : Fin m → ℝ) +
          u 0 • (Pi.single q.2.1 (1 : ℝ) : Fin m → ℝ) +
          u 1 • (Pi.single q.2.2.1 (1 : ℝ) : Fin m → ℝ) +
          u 2 • (Pi.single q.2.2.2 (1 : ℝ) : Fin m → ℝ) := by
        funext x; simp [zhStdTetEmbed, zhTetBaryComb]
      rw [hEq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSingleSum]
      ring

  have hSimp_eq_emb : ∀ {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset q).card = 4 → ∀ z ∈ zhSimplexCarrier m (zhTetFinset q),
      z = zhStdTetEmbed m q (fc1scTetReadout q z) ∧ fc1scTetReadout q z ∈ stdTetSet3 := by
    intro m q hcard z hz
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDistinct4 q hcard
    obtain ⟨h0, h1, h2, h3, hout⟩ := hEmb_eval q hcard (fc1scTetReadout q z)
    have hsum_q : ∑ i ∈ zhTetFinset q, z i = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ (zhTetFinset q)) (fun i _ hi => hz.2.2 i hi),
        hz.2.1]
    have hm0 : q.1 ∉ ({q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin m)) := by simp [h01, h02, h03]
    have hm1 : q.2.1 ∉ ({q.2.2.1, q.2.2.2} : Finset (Fin m)) := by simp [h12, h13]
    have hm2 : q.2.2.1 ∉ ({q.2.2.2} : Finset (Fin m)) := by simp [h23]
    have hsum4 : z q.1 + z q.2.1 + z q.2.2.1 + z q.2.2.2 = 1 := by
      change ∑ i ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin m)), z i = 1 at hsum_q
      rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
        Finset.sum_singleton] at hsum_q
      linarith
    have hπ0 : (fc1scTetReadout q z) 0 = z q.2.1 := by simp [fc1scTetReadout, BraidClosure.mkR3]
    have hπ1 : (fc1scTetReadout q z) 1 = z q.2.2.1 := by simp [fc1scTetReadout, BraidClosure.mkR3]
    have hπ2 : (fc1scTetReadout q z) 2 = z q.2.2.2 := by simp [fc1scTetReadout, BraidClosure.mkR3]
    refine ⟨?_, ?_⟩
    · ext i
      by_cases hi : i ∈ zhTetFinset q
      · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · rw [h0, hπ0, hπ1, hπ2]; linarith
        · rw [h1, hπ0]
        · rw [h2, hπ1]
        · rw [h3, hπ2]
      · rw [hz.2.2 i hi, hout i hi]
    · exact ⟨by rw [hπ0]; exact hz.1 q.2.1, by rw [hπ1]; exact hz.1 q.2.2.1,
        by rw [hπ2]; exact hz.1 q.2.2.2, by rw [hπ0, hπ1, hπ2]; linarith [hz.1 q.1]⟩

  have hEmb_aff_sum : ∀ {m N : ℕ} (q : Fin m × Fin m × Fin m × Fin m)
      (P : Fin N → R3) (w : Fin N → ℝ),
      (∑ v : Fin N, w v = 1) →
      zhStdTetEmbed m q (∑ v : Fin N, w v • P v) =
        ∑ v : Fin N, w v • zhStdTetEmbed m q (P v) := by
    intro m N q P w hw
    have hCoordSum : ∀ c : Fin 3, (∑ v : Fin N, w v • P v) c = ∑ v : Fin N, w v * (P v c) := by
      intro c; simp
    ext i
    simp only [zhStdTetEmbed, zhTetBaryComb, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      hCoordSum 0, hCoordSum 1, hCoordSum 2]
    have hExpand : ∀ v : Fin N,
        w v * ((1 - P v 0 - P v 1 - P v 2) * (Pi.single q.1 (1 : ℝ) : Fin m → ℝ) i +
          P v 0 * (Pi.single q.2.1 (1 : ℝ) : Fin m → ℝ) i +
          P v 1 * (Pi.single q.2.2.1 (1 : ℝ) : Fin m → ℝ) i +
          P v 2 * (Pi.single q.2.2.2 (1 : ℝ) : Fin m → ℝ) i) =
        w v * (Pi.single q.1 (1 : ℝ) : Fin m → ℝ) i +
        (w v * P v 0) * ((Pi.single q.2.1 (1 : ℝ) : Fin m → ℝ) i -
          (Pi.single q.1 (1 : ℝ) : Fin m → ℝ) i) +
        (w v * P v 1) * ((Pi.single q.2.2.1 (1 : ℝ) : Fin m → ℝ) i -
          (Pi.single q.1 (1 : ℝ) : Fin m → ℝ) i) +
        (w v * P v 2) * ((Pi.single q.2.2.2 (1 : ℝ) : Fin m → ℝ) i -
          (Pi.single q.1 (1 : ℝ) : Fin m → ℝ) i) := fun _ => by ring
    simp_rw [hExpand, Finset.sum_add_distrib, ← Finset.sum_mul, hw]
    ring

  have hComp_simp : ∀ (m : ℕ) (s : Finset (Fin m)), IsCompact (zhSimplexCarrier m s) := by
    intro m s
    let f_i : Fin m → (Fin m → ℝ) → ℝ := fun i w => w i
    have hf_cont : ∀ i : Fin m, Continuous (f_i i) := continuous_apply
    have hK : IsCompact (Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hEqS : zhSimplexCarrier m s =
        (⋂ i : Fin m, {w : Fin m → ℝ | 0 ≤ f_i i w}) ∩
        ({w : Fin m → ℝ | ∑ i : Fin m, f_i i w = 1} ∩
          (⋂ i : Fin m, {w : Fin m → ℝ | i ∉ s → f_i i w = 0})) := by
      ext w; simp [zhSimplexCarrier, f_i]
    refine IsCompact.of_isClosed_subset hK ?_ ?_
    · rw [hEqS]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (hf_cont i)).inter ?_
      refine (isClosed_eq (continuous_finset_sum _ fun i _ => hf_cont i) continuous_const).inter ?_
      exact isClosed_iInter fun i =>
        isClosed_imp isOpen_const (isClosed_eq (hf_cont i) continuous_const)
    · rintro w ⟨hw0, hw1, _⟩ i _
      refine ⟨hw0 i, ?_⟩
      have hle : w i ≤ ∑ j : Fin m, w j :=
        Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
      linarith

  have hConv_simp : ∀ (m : ℕ) (s : Finset (Fin m)), Convex ℝ (zhSimplexCarrier m s) := by
    rintro m s x ⟨hx0, hx1, hxs⟩ y ⟨hy0, hy1, hys⟩ a b ha hb hab
    refine ⟨fun i => by dsimp; nlinarith [hx0 i, hy0 i], ?_, fun i hi => by
      dsimp; rw [hxs i hi, hys i hi]; ring⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx1, hy1]
    linarith

  have hComp_carr : ∀ (K : ZHCombMan3), IsCompact K.carrier := by
    intro K
    have hEq : K.carrier = ⋃ t ∈ K.tets.toFinset, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K.tets.toFinset.isCompact_biUnion (fun t _ => hComp_simp K.n (zhTetFinset t))

  have hCard_t0 : (zhTetFinset t₀).card = 4 := hMan_W.2.2.1 t₀ ht₀
  let π_t0 : (Fin W₁₁.n → ℝ) →ₗ[ℝ] R3 := fc1scTetReadout t₀
  let σ_t0 : (Fin W₁₁.n → ℝ) → ℝ := fc1scTetMinCoord t₀

  have hCont_tetEmb : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
    have hEq : zhStdTetEmbed W₁₁.n t₀ = fun u : R3 =>
        (1 - u 0 - u 1 - u 2) • Pi.single t₀.1 (1 : ℝ) +
        u 0 • Pi.single t₀.2.1 (1 : ℝ) +
        u 1 • Pi.single t₀.2.2.1 (1 : ℝ) +
        u 2 • Pi.single t₀.2.2.2 (1 : ℝ) := by
      funext u; simp [zhStdTetEmbed, zhTetBaryComb]
    rw [hEq]
    exact (((((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).sub
      (hCont_coord 2)).smul continuous_const).add
      ((hCont_coord 0).smul continuous_const)).add
      ((hCont_coord 1).smul continuous_const) |>.add
      ((hCont_coord 2).smul continuous_const)

  have hInj_tetEmb : Function.Injective (zhStdTetEmbed W₁₁.n t₀) := by
    intro u₁ u₂ h
    rw [← hReadout_emb t₀ hCard_t0 u₁, ← hReadout_emb t₀ hCard_t0 u₂, h]

  have hUnique_t0 : ∀ z ∈ W₁₁.carrier, 0 < σ_t0 z →
      z ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
    rintro z ⟨t', ht', hzt'⟩ hpos
    have hp01 : 0 < min (z t₀.1) (z t₀.2.1) := lt_of_lt_of_le hpos (min_le_left _ _)
    have hp23 : 0 < min (z t₀.2.2.1) (z t₀.2.2.2) := lt_of_lt_of_le hpos (min_le_right _ _)
    have hz0 : 0 < z t₀.1 := lt_of_lt_of_le hp01 (min_le_left _ _)
    have hz1 : 0 < z t₀.2.1 := lt_of_lt_of_le hp01 (min_le_right _ _)
    have hz2 : 0 < z t₀.2.2.1 := lt_of_lt_of_le hp23 (min_le_left _ _)
    have hz3 : 0 < z t₀.2.2.2 := lt_of_lt_of_le hp23 (min_le_right _ _)
    have hsub : zhTetFinset t₀ ⊆ zhTetFinset t' := by
      intro x hx
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      by_contra hni
      have hzero := hzt'.2.2 x hni
      rcases hx with rfl | rfl | rfl | rfl <;> linarith
    have hCard_t' : (zhTetFinset t').card = 4 := hMan_W.2.2.1 t' ht'
    rwa [Finset.eq_of_subset_of_card_le hsub (by omega)]

  have hσ_emb : ∀ u : R3,
      σ_t0 (zhStdTetEmbed W₁₁.n t₀ u) =
        min (min (fc1sbStdBary u 0) (fc1sbStdBary u 1))
            (min (fc1sbStdBary u 2) (fc1sbStdBary u 3)) := by
    intro u
    obtain ⟨h0, h1, h2, h3, _⟩ := hEmb_eval t₀ hCard_t0 u
    change min (min (zhStdTetEmbed W₁₁.n t₀ u t₀.1) (zhStdTetEmbed W₁₁.n t₀ u t₀.2.1))
      (min (zhStdTetEmbed W₁₁.n t₀ u t₀.2.2.1) (zhStdTetEmbed W₁₁.n t₀ u t₀.2.2.2)) = _
    rw [h0, h1, h2, h3]
    rfl

  have hClosedHom_bary : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ u : R3,
      u ∈ wtClosedHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 ≤ fc1sbStdBary u m := by
    intro α hα0 hα1 u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩
      intro m; fin_cases m <;>
        (simp [fc1sbStdBary, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]; nlinarith)
    · intro hle
      have h0 : (1 - α) / 4 ≤ 1 - u 0 - u 1 - u 2 := hle 0
      have h1 : (1 - α) / 4 ≤ u 0 := hle 1
      have h2 : (1 - α) / 4 ≤ u 1 := hle 2
      have h3 : (1 - α) / 4 ≤ u 2 := hle 3
      have hα_ne : α ≠ 0 := ne_of_gt hα0
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α) ((u 1 - (1 - α) / 4) / α) ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ⟨div_nonneg (by linarith) (le_of_lt hα0),
        div_nonneg (by linarith) (le_of_lt hα0),
        div_nonneg (by linarith) (le_of_lt hα0), ?_⟩, ?_⟩
      · dsimp [v]; rw [hmk0, hmk1, hmk2, ← add_div, ← add_div, div_le_one hα0]; linarith
      · ext i; fin_cases i <;>
          simp [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;>
          (field_simp [hα_ne]; ring)

  have hOpenHom_bary : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ u : R3,
      u ∈ wtOpenHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 < fc1sbStdBary u m := by
    intro α hα0 hα1 u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩
      intro m; fin_cases m <;>
        (simp [fc1sbStdBary, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]; nlinarith)
    · intro hlt
      have h0 : (1 - α) / 4 < 1 - u 0 - u 1 - u 2 := hlt 0
      have h1 : (1 - α) / 4 < u 0 := hlt 1
      have h2 : (1 - α) / 4 < u 1 := hlt 2
      have h3 : (1 - α) / 4 < u 2 := hlt 3
      have hα_ne : α ≠ 0 := ne_of_gt hα0
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α) ((u 1 - (1 - α) / 4) / α) ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ⟨div_pos (by linarith) hα0, div_pos (by linarith) hα0,
        div_pos (by linarith) hα0, ?_⟩, ?_⟩
      · dsimp [v]; rw [hmk0, hmk1, hmk2, ← add_div, ← add_div, div_lt_one hα0]; linarith
      · ext i; fin_cases i <;>
          simp [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;>
          (field_simp [hα_ne]; ring)

  have hHomSubStd : ∀ {α : ℝ}, 0 < α → α < 1 → wtClosedHomTet α ⊆ stdTetSet3 := by
    intro α hα0 hα1 u hu
    have h := (hClosedHom_bary hα0 hα1 u).mp hu
    have h0 : (1 - α) / 4 ≤ 1 - u 0 - u 1 - u 2 := h 0
    have h1 : (1 - α) / 4 ≤ u 0 := h 1
    have h2 : (1 - α) / 4 ≤ u 1 := h 2
    have h3 : (1 - α) / 4 ≤ u 2 := h 3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

  have hOpenSubClosedHom : ∀ {α β : ℝ}, 0 < α → α ≤ β → β < 1 →
      wtOpenHomTet α ⊆ wtClosedHomTet β := by
    intro α β hα hαβ hβ u hu
    rw [hClosedHom_bary (lt_of_lt_of_le hα hαβ) hβ]
    intro m
    have hm := (hOpenHom_bary hα (lt_of_le_of_lt hαβ hβ) u).mp hu m
    linarith

  have hClosedSubOpenHom : ∀ {α β : ℝ}, 0 < α → α < β → β < 1 →
      wtClosedHomTet α ⊆ wtOpenHomTet β := by
    intro α β hα hαβ hβ u hu
    rw [hOpenHom_bary (lt_trans hα hαβ) hβ]
    intro m
    have hm := (hClosedHom_bary hα (lt_trans hαβ hβ) u).mp hu m
    linarith

  have hHomMono : ∀ {α β : ℝ}, 0 < α → α ≤ β → β < 1 →
      wtClosedHomTet α ⊆ wtClosedHomTet β := by
    intro α β hα hαβ hβ u hu
    rw [hClosedHom_bary (lt_of_lt_of_le hα hαβ) hβ]
    intro m
    have hm := (hClosedHom_bary hα (lt_of_le_of_lt hαβ hβ) u).mp hu m
    linarith

  have hCont_stdBary : ∀ m : Fin 4, Continuous (fun u : R3 => fc1sbStdBary u m) := by
    refine hFin4 ?_ ?_ ?_ ?_
    · exact ((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).sub (hCont_coord 2)
    · exact hCont_coord 0
    · exact hCont_coord 1
    · exact hCont_coord 2

  have hOpen_wtOpenHom : ∀ {α : ℝ}, 0 < α → α < 1 → IsOpen (wtOpenHomTet α) := by
    intro α hα0 hα1
    have hEq : wtOpenHomTet α = ⋂ m : Fin 4, {u : R3 | (1 - α) / 4 < fc1sbStdBary u m} := by
      ext u; simp [hOpenHom_bary hα0 hα1]
    rw [hEq]
    exact isOpen_iInter_of_finite fun m => isOpen_lt continuous_const (hCont_stdBary m)

  have hClosed_wtClosedHom : ∀ {α : ℝ}, 0 < α → α < 1 → IsClosed (wtClosedHomTet α) := by
    intro α hα0 hα1
    have hEq : wtClosedHomTet α = ⋂ m : Fin 4, {u : R3 | (1 - α) / 4 ≤ fc1sbStdBary u m} := by
      ext u; simp [hClosedHom_bary hα0 hα1]
    rw [hEq]
    exact isClosed_iInter fun m => isClosed_le continuous_const (hCont_stdBary m)

  have hM1_bdry_ne : M₁.bdryCarrier.Nonempty := by
    have hw0_bdry : wtInnerTetVert 0 ∈ wtBdryHomTet (1 / 4) := by
      refine ⟨⟨BraidClosure.mkR3 0 0 0, ?_, ?_⟩, ?_⟩
      · simp [stdTetSet3, BraidClosure.mkR3]
      · change (3 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) • BraidClosure.mkR3 0 0 0 =
            (1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • BraidClosure.mkR3 0 0 0
        norm_num
      · rw [hOpenHom_bary (by norm_num) (by norm_num)]
        intro hlt
        have h1 := hlt 1
        have hv1 : fc1sbStdBary (wtInnerTetVert 0) 1 = 3 / 16 := by
          simp [fc1sbStdBary, wtInnerTetVert, wtBary3, BraidClosure.mkR3,
            PiLp.add_apply, PiLp.smul_apply]
          norm_num
        linarith
    have hz_mem : zhStdTetEmbed W₁₁.n t₀ (wtInnerTetVert 0) ∈ ι₁ '' B_in₁ := by
      rw [hImg_Bin1]; exact ⟨wtInnerTetVert 0, hw0_bdry, rfl⟩
    rcases hz_mem with ⟨b₀, hb₀, _⟩
    exact ⟨b₀, hBdry_M1 ▸ Or.inr hb₀⟩

  
  let rMidPlaneOf : (Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) → Fin 4 → (R3 × ℝ) :=
    fun t_M m =>
      let vm := fc1sbTetSlot t₀ m
      let c0 := ι₁ (Pi.single t_M.1 1) vm
      let c1 := ι₁ (Pi.single t_M.2.1 1) vm
      let c2 := ι₁ (Pi.single t_M.2.2.1 1) vm
      let c3 := ι₁ (Pi.single t_M.2.2.2 1) vm
      (BraidClosure.mkR3 (c1 - c0) (c2 - c0) (c3 - c0), (1 - r_mid) / 4 - c0)
  let extraPlanes : (Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) → List (R3 × ℝ) :=
    fun t_M => bdryCellPlanes t_M ++ List.ofFn (rMidPlaneOf t_M)

  have hrMidPlane_eval : ∀ (t_M : Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n)
      (m : Fin 4) (u : R3),
      inner ℝ (rMidPlaneOf t_M m).1 u - (rMidPlaneOf t_M m).2 =
        ι₁ (zhStdTetEmbed M₁.n t_M u) (fc1sbTetSlot t₀ m) - (1 - r_mid) / 4 := by
    intro t_M m u
    have hEqEmb : zhStdTetEmbed M₁.n t_M u =
        (1 - u 0 - u 1 - u 2) • Pi.single t_M.1 (1 : ℝ) +
        u 0 • Pi.single t_M.2.1 (1 : ℝ) +
        u 1 • Pi.single t_M.2.2.1 (1 : ℝ) +
        u 2 • Pi.single t_M.2.2.2 (1 : ℝ) := by
      funext j; simp [zhStdTetEmbed, zhTetBaryComb]
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    dsimp only [rMidPlaneOf]
    rw [hmk0, hmk1, hmk2, hEqEmb]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, real_inner_self_eq_norm_mul_norm]
    change u 0 * (ι₁ (Pi.single t_M.2.1 1) (fc1sbTetSlot t₀ m) -
          ι₁ (Pi.single t_M.1 1) (fc1sbTetSlot t₀ m)) +
        u 1 * (ι₁ (Pi.single t_M.2.2.1 1) (fc1sbTetSlot t₀ m) -
          ι₁ (Pi.single t_M.1 1) (fc1sbTetSlot t₀ m)) +
        u 2 * (ι₁ (Pi.single t_M.2.2.2 1) (fc1sbTetSlot t₀ m) -
          ι₁ (Pi.single t_M.1 1) (fc1sbTetSlot t₀ m)) -
        ((1 - r_mid) / 4 - ι₁ (Pi.single t_M.1 1) (fc1sbTetSlot t₀ m)) = _
    ring

  let C_ι : ℝ := 1 + ∑ i : Fin M₁.n, ‖ι₁ (Pi.single i 1)‖
  have hSum_ι_nn : 0 ≤ ∑ i : Fin M₁.n, ‖ι₁ (Pi.single i 1)‖ :=
    Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hC_ι_pos : 0 < C_ι := by dsimp [C_ι]; linarith
  have hNorm_ι1_le : ∀ y : Fin M₁.n → ℝ, ‖ι₁ y‖ ≤ C_ι * ‖y‖ := by
    intro y
    have hy_sum : y = ∑ i : Fin M₁.n, y i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc ‖ι₁ y‖
        = ‖∑ i : Fin M₁.n, y i • ι₁ (Pi.single i 1)‖ := by
            conv_lhs => rw [hy_sum, map_sum]
            simp [map_smul]
      _ ≤ ∑ i : Fin M₁.n, ‖y i • ι₁ (Pi.single i 1)‖ := norm_sum_le _ _
      _ = ∑ i : Fin M₁.n, |y i| * ‖ι₁ (Pi.single i 1)‖ := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin M₁.n, ‖y‖ * ‖ι₁ (Pi.single i 1)‖ := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            exact mul_le_mul_of_nonneg_right (norm_le_pi_norm y i) (norm_nonneg _)
      _ = ‖y‖ * ∑ i : Fin M₁.n, ‖ι₁ (Pi.single i 1)‖ := by rw [← Finset.mul_sum]
      _ ≤ C_ι * ‖y‖ := by dsimp [C_ι]; nlinarith [norm_nonneg y]

  let δ_req : ℝ := min δ_target ((α_gap - r_mid) / 16)
  have hδ_req_pos : 0 < δ_req := lt_min hδ_pos (by linarith)
  let δ_mesh : ℝ := δ_req / (2 * C_ι)
  have hδ_mesh_pos : 0 < δ_mesh := div_pos hδ_req_pos (by linarith)

  obtain ⟨K_raw, ι_raw, L_raw, hCore_raw, hInj_raw, hImg_raw, hMesh_raw, hStar_raw, hSub_raw⟩ :=
    zh_ref_split_cells_and_subtet_mesh hClopenStar hArrPoset hBuildRef M₁ extraPlanes δ_mesh
      hMan_M1 hPre_M1 hM1_bdry_ne hδ_mesh_pos

  have hAmb_vert_lt : ∀ q ∈ K_raw.tets, ∀ u ∈ zhTetFinset q, ∀ v ∈ zhTetFinset q,
      ‖ι₁ (ι_raw (Pi.single u 1)) - ι₁ (ι_raw (Pi.single v 1))‖ ≤ δ_req / 2 := by
    intro q hq u hu v hv
    rw [← map_sub ι₁]
    have hle1 := hNorm_ι1_le (ι_raw (Pi.single u 1) - ι_raw (Pi.single v 1))
    have hlt2 := hMesh_raw q hq u hu v hv
    have hprod : C_ι * δ_mesh = δ_req / 2 := by
      dsimp [δ_mesh]; field_simp [ne_of_gt hC_ι_pos]
    nlinarith

  have hAmb_vert_gap : ∀ q ∈ K_raw.tets, ∀ u ∈ zhTetFinset q, ∀ v ∈ zhTetFinset q,
      ‖ι₁ (ι_raw (Pi.single u 1)) - ι₁ (ι_raw (Pi.single v 1))‖ < (α_gap - r_mid) / 16 := by
    intro q hq u hu v hv
    have h1 := hAmb_vert_lt q hq u hu v hv
    have h2 : δ_req ≤ (α_gap - r_mid) / 16 := min_le_right _ _
    linarith

  have hAmb_tet_diam : ∀ q ∈ K_raw.tets, ∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3,
      ‖ι₁ (ι_raw (zhStdTetEmbed K_raw.n q u)) - ι₁ (ι_raw (zhStdTetEmbed K_raw.n q v))‖ <
        δ_target := by
    intro q hq u hu v hv
    let zSlot : Fin 4 → (Fin W₁₁.n → ℝ) :=
      fun m => ι₁ (ι_raw (Pi.single (fc1sbTetSlot q m) 1))
    have hzSlot_mem : ∀ m : Fin 4, fc1sbTetSlot q m ∈ zhTetFinset q := by
      refine hFin4 ?_ ?_ ?_ ?_ <;> simp [fc1sbTetSlot, zhTetFinset]
    have hBary_nn : ∀ {x : R3}, x ∈ stdTetSet3 → ∀ m : Fin 4, 0 ≤ fc1sbStdBary x m := by
      rintro x ⟨hx0, hx1, hx2, hxs⟩ m
      fin_cases m <;> (simp [fc1sbStdBary]; linarith)
    have hBary_sum : ∀ x : R3, ∑ m : Fin 4, fc1sbStdBary x m = 1 := by
      intro x; rw [Fin.sum_univ_four]; simp [fc1sbStdBary]; ring
    have hEmb_z : ∀ x : R3,
        ι₁ (ι_raw (zhStdTetEmbed K_raw.n q x)) = ∑ m : Fin 4, fc1sbStdBary x m • zSlot m := by
      intro x
      have hEq : zhStdTetEmbed K_raw.n q x =
          ∑ m : Fin 4, fc1sbStdBary x m • Pi.single (fc1sbTetSlot q m) (1 : ℝ) := by
        ext i; rw [Fin.sum_univ_four]; simp [zhStdTetEmbed, zhTetBaryComb, fc1sbStdBary, fc1sbTetSlot]
      rw [hEq, map_sum, map_sum]
      simp [map_smul, zSlot]
    have hDiff_eq : ι₁ (ι_raw (zhStdTetEmbed K_raw.n q u)) -
          ι₁ (ι_raw (zhStdTetEmbed K_raw.n q v)) =
        ∑ m : Fin 4, fc1sbStdBary u m •
          (∑ r : Fin 4, fc1sbStdBary v r • (zSlot m - zSlot r)) := by
      rw [hEmb_z u, hEmb_z v]
      ext k
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : ∀ m : Fin 4,
          ∑ r : Fin 4, fc1sbStdBary v r * (zSlot m k - zSlot r k) =
            (∑ r : Fin 4, fc1sbStdBary v r) * zSlot m k -
              ∑ r : Fin 4, fc1sbStdBary v r * zSlot r k := by
        intro m
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      simp_rw [h1, hBary_sum v, one_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hBary_sum u, one_mul]
    rw [hDiff_eq]
    have hInner_le : ∀ m : Fin 4,
        ‖∑ r : Fin 4, fc1sbStdBary v r • (zSlot m - zSlot r)‖ ≤ δ_req / 2 := by
      intro m
      calc ‖∑ r : Fin 4, fc1sbStdBary v r • (zSlot m - zSlot r)‖
          ≤ ∑ r : Fin 4, ‖fc1sbStdBary v r • (zSlot m - zSlot r)‖ := norm_sum_le _ _
        _ = ∑ r : Fin 4, fc1sbStdBary v r * ‖zSlot m - zSlot r‖ := by
              refine Finset.sum_congr rfl (fun r _ => ?_)
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hBary_nn hv r)]
        _ ≤ ∑ r : Fin 4, fc1sbStdBary v r * (δ_req / 2) := by
              refine Finset.sum_le_sum (fun r _ => ?_)
              exact mul_le_mul_of_nonneg_left
                (hAmb_vert_lt q hq _ (hzSlot_mem m) _ (hzSlot_mem r)) (hBary_nn hv r)
        _ = δ_req / 2 := by rw [← Finset.sum_mul, hBary_sum v, one_mul]
    have hTot_le :
        ‖∑ m : Fin 4, fc1sbStdBary u m •
          (∑ r : Fin 4, fc1sbStdBary v r • (zSlot m - zSlot r))‖ ≤ δ_req / 2 := by
      calc ‖∑ m : Fin 4, fc1sbStdBary u m •
              (∑ r : Fin 4, fc1sbStdBary v r • (zSlot m - zSlot r))‖
          ≤ ∑ m : Fin 4, ‖fc1sbStdBary u m •
              (∑ r : Fin 4, fc1sbStdBary v r • (zSlot m - zSlot r))‖ := norm_sum_le _ _
        _ = ∑ m : Fin 4, fc1sbStdBary u m *
              ‖∑ r : Fin 4, fc1sbStdBary v r • (zSlot m - zSlot r)‖ := by
              refine Finset.sum_congr rfl (fun m _ => ?_)
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hBary_nn hu m)]
        _ ≤ ∑ m : Fin 4, fc1sbStdBary u m * (δ_req / 2) := by
              refine Finset.sum_le_sum (fun m _ => ?_)
              exact mul_le_mul_of_nonneg_left (hInner_le m) (hBary_nn hu m)
        _ = δ_req / 2 := by rw [← Finset.sum_mul, hBary_sum u, one_mul]
    have hδ_le_t : δ_req ≤ δ_target := min_le_left _ _
    linarith

  have hRaw_rmid_sign : ∀ q ∈ K_raw.tets, ∀ m : Fin 4,
      (∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset q),
        ι₁ (ι_raw w) (fc1sbTetSlot t₀ m) ≤ (1 - r_mid) / 4) ∨
      (∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset q),
        (1 - r_mid) / 4 ≤ ι₁ (ι_raw w) (fc1sbTetSlot t₀ m)) := by
    intro q hq m
    obtain ⟨t_M, A_sub, _, _, _, hEq_sub, hSign_sub⟩ := hSub_raw q hq
    have hp_mem : rMidPlaneOf t_M m ∈ extraPlanes t_M :=
      List.mem_append_right _ (List.mem_ofFn.mpr ⟨m, rfl⟩)
    have hCard_q : (zhTetFinset q).card = 4 := hCore_raw.2.2.1 q hq
    rcases hSign_sub (rMidPlaneOf t_M m) hp_mem with hLe | hGe
    · left
      intro w hw
      obtain ⟨hw_eq, hu_std⟩ := hSimp_eq_emb q hCard_q w hw
      have h1 := hLe (fc1scTetReadout q w) hu_std
      have h2 := hrMidPlane_eval t_M m (A_sub (fc1scTetReadout q w))
      have h3 := hEq_sub (fc1scTetReadout q w) hu_std
      rw [hw_eq, h3]
      linarith
    · right
      intro w hw
      obtain ⟨hw_eq, hu_std⟩ := hSimp_eq_emb q hCard_q w hw
      have h1 := hGe (fc1scTetReadout q w) hu_std
      have h2 := hrMidPlane_eval t_M m (A_sub (fc1scTetReadout q w))
      have h3 := hEq_sub (fc1scTetReadout q w) hu_std
      rw [hw_eq, h3]
      linarith

  obtain ⟨M_out, emb_out, V_mid, topTris, ridgeChain,
      hCore_out, hInj_emb_out, hInj_ιout, hImg_out, hOut_from_raw,
      hVmid_iff, hOut_star_pres, hOut_near_det, hTop_in_out, hSeamSpec⟩ :=
    collar_outer_filter_parity_and_rmid_tris W₁₁ M₁ K_raw t₀ ι₁ ι_raw r_mid α_gap
      hMan_W ht₀ hInj_ι1 hM1_sub_W hDisj_M1 (by linarith)
      hmid_lt_gap hα_gap_lt hCollar_in_M1 hCore_raw hInj_raw hImg_raw
      hAmb_vert_gap hRaw_rmid_sign

  let ι_out : (Fin M_out.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) :=
    ι₁.comp (ι_raw.comp (pbtcPushLinear emb_out))
  let pos_V : Fin M_out.n → R3 := fun u => π_t0 (ι_out (Pi.single u 1))

  obtain ⟨graftTets, hGraft_ne, hGraft_nodup, hGraft_card, hGraft_cov12, hGraft_has12,
      hGraft_det, hGraft_cast, hGraft_shell_in, hGraft_shell_iso, hInj_graft, hImg_graft⟩ :=
    euclid_frustum_and_shell12_graft_bijection r₂ r₃ r_mid M_out.n V_mid pos_V topTris ridgeChain
      (by linarith) hr₂_lt_r₃ hr₃_lt_mid (by linarith) hSeamSpec

  
  let liftOutTet := pbtcMapTet (Fin.castAdd 12 : Fin M_out.n → Fin (M_out.n + 12))
  let M₁_ext : ZHCombMan3 := {
    n := M_out.n + 12
    tets := M_out.tets.map liftOutTet ++ graftTets
  }
  have hExt_n : ∀ v : Fin M₁_ext.n, v.val < M_out.n + 12 := fun v => v.isLt
  let pos_G : Fin (M_out.n + 12) → R3 := omfgGraftPos r₂ r₃ r_mid pos_V
  let graftMap : (Fin (M_out.n + 12) → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ pos_G
  let graftCarrier : Set (Fin (M_out.n + 12) → ℝ) :=
    {w | ∃ t ∈ graftTets, w ∈ zhSimplexCarrier (M_out.n + 12) (zhTetFinset t)}
  let extVertImg : Fin M₁_ext.n → (Fin W₁₁.n → ℝ) := fun v =>
    if h0 : v.val < M_out.n then
      ι_out (Pi.single ⟨v.val, h0⟩ 1)
    else
      zhStdTetEmbed W₁₁.n t₀ (pos_G v)
  let ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) :=
    Fintype.linearCombination ℝ extVertImg
  let v_r3₁ : Fin 4 → Fin M₁_ext.n := omfgVr3Vert M_out.n
  let v_r2₁ : Fin 4 → Fin M₁_ext.n := omfgVr2Vert M_out.n
  let S_mid₁ : Set (Fin M₁_ext.n → ℝ) :=
    ⋃ i : Fin 4, zhSimplexCarrier M₁_ext.n ((Finset.univ.erase i).image v_r2₁)
  let T'_minus : Set (Fin M₁_ext.n → ℝ) := {w ∈ M₁_ext.carrier | ι₁_ext w ∈ ι₁ '' T_minus}
  let T'_plus : Set (Fin M₁_ext.n → ℝ) := {w ∈ M₁_ext.carrier | ι₁_ext w ∈ ι₁ '' T_plus}

  have hι1ext_single : ∀ v : Fin M₁_ext.n, ι₁_ext (Pi.single v 1) = extVertImg v := by
    intro v; simp [ι₁_ext, Fintype.linearCombination_apply]

  have hExtVert_cast : ∀ u : Fin M_out.n,
      extVertImg (Fin.castAdd 12 u) = ι_out (Pi.single u 1) := by
    intro u
    have hu : (Fin.castAdd 12 u).val < M_out.n := u.isLt
    simp [extVertImg, hu]

  have hPosG_cast : ∀ u : Fin M_out.n, pos_G (Fin.castAdd 12 u) = pos_V u := by
    intro u
    have hu : (Fin.castAdd 12 u).val < M_out.n := u.isLt
    simp [pos_G, omfgGraftPos, hu]

  have hExtVert_Vmid : ∀ u ∈ V_mid,
      extVertImg (Fin.castAdd 12 u) = zhStdTetEmbed W₁₁.n t₀ (pos_V u) := by
    intro u hu
    rw [hExtVert_cast u]
    rcases (hVmid_iff u).mp hu with ⟨y, hy_bdry, hy_eq⟩
    have hy_π : pos_V u = y := by
      dsimp [pos_V]; rw [← hy_eq, hReadout_emb t₀ hCard_t0 y]
    rw [hy_π, hy_eq]

  have hExtVert_on_graft : ∀ t ∈ graftTets, ∀ v ∈ zhTetFinset t,
      extVertImg v = zhStdTetEmbed W₁₁.n t₀ (pos_G v) := by
    intro t ht v hv
    by_cases h0 : v.val < M_out.n
    · let u : Fin M_out.n := ⟨v.val, h0⟩
      have hv_eq : v = Fin.castAdd 12 u := Fin.ext rfl
      rw [hv_eq, hPosG_cast u]
      rcases hGraft_cast t ht with hNo | ⟨i, τ, hτ, hSub⟩
      · exact False.elim (hNo u (hv_eq ▸ hv))
      · have hu_Vmid : u ∈ V_mid :=
          (hSeamSpec.2.2.2.1 i).2.2.1 τ hτ |>.2.1 (hSub u (hv_eq ▸ hv))
        exact hExtVert_Vmid u hu_Vmid
    · simp [extVertImg, h0]

  have hι1ext_graft_eq : ∀ w ∈ graftCarrier,
      ι₁_ext w = zhStdTetEmbed W₁₁.n t₀ (graftMap w) := by
    rintro w ⟨t, ht, hwt⟩
    have h1 : ι₁_ext w = ∑ v : Fin M₁_ext.n, w v • zhStdTetEmbed W₁₁.n t₀ (pos_G v) := by
      change ∑ v : Fin M₁_ext.n, w v • extVertImg v = _
      refine Finset.sum_congr rfl (fun v _ => ?_)
      by_cases hv : v ∈ zhTetFinset t
      · rw [hExtVert_on_graft t ht v hv]
      · rw [hwt.2.2 v hv, zero_smul, zero_smul]
    rw [h1, ← hEmb_aff_sum t₀ pos_G w hwt.2.1]
    rfl

  have hι1ext_push_out : ∀ w : Fin M_out.n → ℝ,
      ι₁_ext (pbtcPushLinear (Fin.castAdd 12) w) = ι_out w := by
    intro w
    change ι₁_ext (∑ u : Fin M_out.n, w u • Pi.single (Fin.castAdd 12 u) 1) = _
    rw [map_sum]
    have hιout_eq : ι_out w = ∑ u : Fin M_out.n, w u • ι_out (Pi.single u 1) := by
      conv_lhs => rw [show w = ∑ u : Fin M_out.n, w u • Pi.single u (1 : ℝ) by
        ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      simp [map_smul]
    rw [hιout_eq]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [map_smul, hι1ext_single, hExtVert_cast]

  have hPush_inj : ∀ {a b : ℕ} (f : Fin a → Fin b),
      Function.Injective f → Function.Injective (pbtcPushLinear f) := by
    intro a b f hf w₁ w₂ hEq
    ext i
    have hEval : ∀ w : Fin a → ℝ, pbtcPushLinear f w (f i) = w i := by
      intro w
      simp [pbtcPushLinear, Finset.sum_apply, Pi.single_apply, hf.eq_iff]
    rw [← hEval w₁, ← hEval w₂, hEq]

  have hPush_single : ∀ {a b : ℕ} (f : Fin a → Fin b) (u : Fin a),
      pbtcPushLinear f (Pi.single u 1) = Pi.single (f u) 1 := by
    intro a b f u
    change ∑ c : Fin a, (Pi.single u (1 : ℝ) : Fin a → ℝ) c •
      (Pi.single (f c) (1 : ℝ) : Fin b → ℝ) = _
    rw [Finset.sum_eq_single u]
    · simp
    · intro c _ hne; simp [Pi.single_apply, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))

  have hPush_simp_img : ∀ {a b : ℕ} (f : Fin a → Fin b),
      Function.Injective f → ∀ s : Finset (Fin a),
      pbtcPushLinear f '' zhSimplexCarrier a s = zhSimplexCarrier b (s.image f) := by
    intro a b f hf s
    ext w
    constructor
    · rintro ⟨w₀, ⟨hw0, hw1, hws⟩, rfl⟩
      have hVal : ∀ j : Fin b,
          pbtcPushLinear f w₀ j = ∑ i : Fin a, if f i = j then w₀ i else 0 := by
        intro j
        simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hij : f i = j
        · subst hij; simp
        · have hne : j ≠ f i := Ne.symm hij
          simp [Pi.single_apply, hij, hne]
      refine ⟨fun j => by
        rw [hVal j]; exact Finset.sum_nonneg (fun i _ => by split_ifs <;> [exact hw0 i; linarith]),
        ?_, ?_⟩
      · have hSingleSum : ∀ i : Fin a,
            ∑ j : Fin b, (Pi.single (f i) (1 : ℝ) : Fin b → ℝ) j = 1 := fun _ => by simp
        change ∑ j : Fin b, (∑ i : Fin a, w₀ i • Pi.single (f i) (1 : ℝ)) j = 1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hSingleSum, mul_one]
        exact hw1
      · intro j hj
        rw [hVal j]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        split_ifs with hij
        · exact hws i (fun his => hj (hij ▸ Finset.mem_image_of_mem f his))
        · rfl
    · rintro ⟨hw0, hw1, hws⟩
      let w₀ : Fin a → ℝ := fun i => w (f i)
      have hw₀_supp : ∀ i : Fin a, i ∉ s → w₀ i = 0 := by
        intro i hi
        dsimp [w₀]
        refine hws (f i) ?_
        rw [Finset.mem_image]
        rintro ⟨i', hi', hfi⟩
        exact hi (hf hfi ▸ hi')
      have hw₀_sum : ∑ i : Fin a, w₀ i = 1 := by
        have h1 : ∑ i : Fin a, w₀ i = ∑ i ∈ s, w (f i) :=
          (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hw₀_supp i hi)).symm
        have h2 : ∑ j ∈ s.image f, w j = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ (s.image f)) (fun j _ hj => hws j hj), hw1]
        rw [h1, ← Finset.sum_image (fun x _ y _ hxy => hf hxy), h2]
      refine ⟨w₀, ⟨fun i => hw0 (f i), hw₀_sum, hw₀_supp⟩, ?_⟩
      ext j
      simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      by_cases hj : ∃ i : Fin a, f i = j
      · rcases hj with ⟨i₀, rfl⟩
        have hTerm : ∀ i : Fin a,
            w₀ i * (Pi.single (f i) (1 : ℝ) : Fin b → ℝ) (f i₀) =
              if i = i₀ then w (f i₀) else 0 := by
          intro i
          by_cases hii : i = i₀
          · subst hii; simp [w₀]
          · have hne : f i₀ ≠ f i := fun h => hii (hf h.symm)
            simp [Pi.single_apply, hne, hii]
        simp_rw [hTerm]
        simp
      · push_neg at hj
        have hnot_img : j ∉ s.image f := by
          rw [Finset.mem_image]; rintro ⟨i, _, hfi⟩; exact hj i hfi
        rw [hws j hnot_img]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have hne : j ≠ f i := fun h => hj i h.symm
        simp [Pi.single_apply, hne]

  have hLiftTet_finset : ∀ q : Fin M_out.n × Fin M_out.n × Fin M_out.n × Fin M_out.n,
      zhTetFinset (liftOutTet q) = (zhTetFinset q).image (Fin.castAdd 12) := by
    intro q; ext v; simp [liftOutTet, pbtcMapTet, zhTetFinset]

  have hCastAdd_inj : Function.Injective (Fin.castAdd 12 : Fin M_out.n → Fin (M_out.n + 12)) :=
    Fin.castAdd_injective M_out.n 12

  have hHomVert_bary : ∀ (α : ℝ) (k m : Fin 4),
      fc1sbStdBary (wtHomTetVert α k) m = (1 - α) / 4 + (if m = k then α else 0) := by
    intro α k m
    fin_cases k <;> fin_cases m <;>
      simp [wtHomTetVert, wtBary3, fc1sbStdBary, BraidClosure.mkR3,
        PiLp.add_apply, PiLp.smul_apply] <;> ring

  have hCent_bary : ∀ (i m : Fin 4),
      fc1sbStdBary (omfgFrustCent r₃ r_mid i) m =
        if m = i then (2 - r₃ - r_mid) / 8 else (6 + r₃ + r_mid) / 24 := by
    intro i m
    fin_cases i <;> fin_cases m <;>
      simp [omfgFrustCent, stpUnlam, fc1sbStdBary, BraidClosure.mkR3] <;> ring

  have hPosG_natAdd_open_rmid : ∀ j : Fin 12,
      pos_G (Fin.natAdd M_out.n j) ∈ wtOpenHomTet r_mid := by
    intro j
    rw [hOpenHom_bary (by linarith) (by linarith)]
    intro m
    have hj_not0 : ¬ (Fin.natAdd M_out.n j).val < M_out.n := by simp [Fin.natAdd]
    by_cases hj4 : (Fin.natAdd M_out.n j).val < M_out.n + 4
    · have hEq : pos_G (Fin.natAdd M_out.n j) =
          omfgFrustCent r₃ r_mid ⟨(Fin.natAdd M_out.n j).val - M_out.n, by omega⟩ := by
        dsimp only [pos_G, omfgGraftPos]; rw [dif_neg hj_not0, dif_pos hj4]
      rw [hEq, hCent_bary]
      split_ifs <;> linarith
    · by_cases hj8 : (Fin.natAdd M_out.n j).val < M_out.n + 8
      · have hEq : pos_G (Fin.natAdd M_out.n j) =
            wtHomTetVert r₃ ⟨(Fin.natAdd M_out.n j).val - (M_out.n + 4), by omega⟩ := by
          dsimp only [pos_G, omfgGraftPos]; rw [dif_neg hj_not0, dif_neg hj4, dif_pos hj8]
        rw [hEq, hHomVert_bary]
        split_ifs <;> linarith
      · have hEq : pos_G (Fin.natAdd M_out.n j) =
            wtHomTetVert r₂ ⟨(Fin.natAdd M_out.n j).val - (M_out.n + 8), by omega⟩ := by
          dsimp only [pos_G, omfgGraftPos]; rw [dif_neg hj_not0, dif_neg hj4, dif_neg hj8]
        rw [hEq, hHomVert_bary]
        split_ifs <;> linarith

  have hPosG_graft_closed_rmid : ∀ t ∈ graftTets, ∀ v ∈ zhTetFinset t,
      pos_G v ∈ wtClosedHomTet r_mid := by
    intro t ht v hv
    by_cases h0 : v.val < M_out.n
    · let u : Fin M_out.n := ⟨v.val, h0⟩
      have hv_eq : v = Fin.castAdd 12 u := Fin.ext rfl
      rw [hv_eq, hPosG_cast u]
      rcases hGraft_cast t ht with hNo | ⟨i, τ, hτ, hSub⟩
      · exact False.elim (hNo u (hv_eq ▸ hv))
      · have hu_Vmid : u ∈ V_mid :=
          (hSeamSpec.2.2.2.1 i).2.2.1 τ hτ |>.2.1 (hSub u (hv_eq ▸ hv))
        exact (hSeamSpec.2.1 u hu_Vmid).1
    · have hv_eq : v = Fin.natAdd M_out.n ⟨v.val - M_out.n, by omega⟩ := by
        ext; simp [Fin.natAdd]; omega
      rw [hv_eq]
      exact hOpenSubClosedHom (by linarith) le_rfl (by linarith) (hPosG_natAdd_open_rmid _)

  have hOutCarr_eq : {w : Fin M₁_ext.n → ℝ |
      ∃ t ∈ M_out.tets.map liftOutTet, w ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t)} =
      pbtcPushLinear (Fin.castAdd 12) '' M_out.carrier := by
    ext w
    constructor
    · rintro ⟨t, ht, hw⟩
      rcases List.mem_map.mp ht with ⟨q, hq, rfl⟩
      rw [hLiftTet_finset q, ← hPush_simp_img (Fin.castAdd 12) hCastAdd_inj] at hw
      rcases hw with ⟨w₀, hw₀, rfl⟩
      exact ⟨w₀, ⟨q, hq, hw₀⟩, rfl⟩
    · rintro ⟨w₀, ⟨q, hq, hw₀⟩, rfl⟩
      refine ⟨liftOutTet q, List.mem_map_of_mem hq, ?_⟩
      rw [hLiftTet_finset q, ← hPush_simp_img (Fin.castAdd 12) hCastAdd_inj]
      exact ⟨w₀, hw₀, rfl⟩

  have hExtCarr_union : M₁_ext.carrier =
      (pbtcPushLinear (Fin.castAdd 12) '' M_out.carrier) ∪ graftCarrier := by
    rw [← hOutCarr_eq]
    ext w
    constructor
    · rintro ⟨t, ht, hwt⟩
      rcases List.mem_append.mp ht with hL | hR
      · exact Or.inl ⟨t, hL, hwt⟩
      · exact Or.inr ⟨t, hR, hwt⟩
    · rintro (⟨t, hL, hwt⟩ | ⟨t, hR, hwt⟩)
      · exact ⟨t, List.mem_append_left _ hL, hwt⟩
      · exact ⟨t, List.mem_append_right _ hR, hwt⟩

  have hImg_M1ext : ι₁_ext '' M₁_ext.carrier =
      (ι₁ '' M₁.carrier) \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) := by
    rw [hExtCarr_union, Set.image_union]
    have hLeft : ι₁_ext '' (pbtcPushLinear (Fin.castAdd 12) '' M_out.carrier) =
        (ι₁ '' M₁.carrier) \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid) := by
      rw [← Set.image_comp]
      have hCompEq : ι₁_ext ∘ pbtcPushLinear (Fin.castAdd 12) = ι_out := by
        funext w; exact hι1ext_push_out w
      rw [hCompEq, hImg_out]
    have hRight : ι₁_ext '' graftCarrier =
        zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet r_mid \ wtOpenHomTet r₂) := by
      rw [← hImg_graft, ← Set.image_comp]
      refine Set.image_congr (fun w hw => hι1ext_graft_eq w hw)
    rw [hLeft, hRight, Set.image_diff hInj_tetEmb]
    have hGraft_in_M1 : zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid \
        zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂ ⊆ ι₁ '' M₁.carrier := by
      rw [← Set.image_diff hInj_tetEmb]
      refine Set.Subset.trans (Set.image_mono ?_) hCollar_in_M1
      rintro u ⟨hu_cl, hu_nop⟩
      refine ⟨hHomMono (by linarith) (le_of_lt hmid_lt_gap) (by linarith) hu_cl, ?_⟩
      intro hu14
      apply hu_nop
      rw [hOpenHom_bary (by linarith) (by linarith)]
      intro m
      have hm := (hOpenHom_bary (by norm_num) (by norm_num) u).mp hu14 m
      linarith
    have hSubOpen : zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂ ⊆
        zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid := by
      refine Set.image_mono (fun u hu => ?_)
      rw [hOpenHom_bary (by linarith) (by linarith)]
      intro m
      have hm := (hOpenHom_bary (by linarith) (by linarith) u).mp hu m
      linarith
    have hOpenInClosed : zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid ⊆
        zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid :=
      Set.image_mono (hOpenSubClosedHom (by linarith) le_rfl (by linarith))
    ext z
    simp only [Set.mem_union, Set.mem_diff]
    constructor
    · rintro (⟨hzM, hznMid⟩ | ⟨hzCl, hznR2⟩)
      · exact ⟨hzM, fun hzR2 => hznMid (hSubOpen hzR2)⟩
      · exact ⟨hGraft_in_M1 ⟨hzCl, hznR2⟩, hznR2⟩
    · rintro ⟨hzM, hznR2⟩
      by_cases hzMid : z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid
      · exact Or.inr ⟨hOpenInClosed hzMid, hznR2⟩
      · exact Or.inl ⟨hzM, hzMid⟩

  have hInj_out_lifted :
      Set.InjOn ι₁_ext (pbtcPushLinear (Fin.castAdd 12) '' M_out.carrier) := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hEq
    rw [hι1ext_push_out w₁, hι1ext_push_out w₂] at hEq
    rw [hInj_ιout hw₁ hw₂ hEq]

  have hInj_graft_W : Set.InjOn ι₁_ext graftCarrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    rw [hι1ext_graft_eq w₁ hw₁, hι1ext_graft_eq w₂ hw₂] at hEq
    exact hInj_graft hw₁ hw₂ (hInj_tetEmb hEq)

  have hGraftBarySum : ∀ (w : Fin M₁_ext.n → ℝ) (m : Fin 4),
      (∑ v : Fin M₁_ext.n, w v = 1) →
      fc1sbStdBary (graftMap w) m = ∑ v : Fin M₁_ext.n, w v * fc1sbStdBary (pos_G v) m := by
    intro w m hw1
    have hLinBary : ∀ u : R3,
        fc1sbStdBary u m =
          (if m = 0 then (1 : ℝ) else 0) +
          (if m = 0 then -1 else if m = 1 then 1 else 0) * u 0 +
          (if m = 0 then -1 else if m = 2 then 1 else 0) * u 1 +
          (if m = 0 then -1 else if m = 3 then 1 else 0) * u 2 := by
      intro u; fin_cases m <;> simp [fc1sbStdBary] <;> ring
    have hCoord : ∀ c : Fin 3, (graftMap w) c = ∑ v : Fin M₁_ext.n, w v * (pos_G v c) := by
      intro c; simp [graftMap, Fintype.linearCombination_apply]; rfl
    rw [hLinBary (graftMap w), hCoord 0, hCoord 1, hCoord 2]
    have hTerm : ∀ v : Fin M₁_ext.n,
        w v * fc1sbStdBary (pos_G v) m =
          w v * (if m = 0 then (1 : ℝ) else 0) +
          (if m = 0 then -1 else if m = 1 then 1 else 0) * (w v * pos_G v 0) +
          (if m = 0 then -1 else if m = 2 then 1 else 0) * (w v * pos_G v 1) +
          (if m = 0 then -1 else if m = 3 then 1 else 0) * (w v * pos_G v 2) := by
      intro v; rw [hLinBary (pos_G v)]; ring
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hw1]
    ring

  have hCross_graft_to_out : ∀ w ∈ graftCarrier,
      ι₁_ext w ∉ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid →
      w ∈ pbtcPushLinear (Fin.castAdd 12) '' M_out.carrier := by
    intro w hw hnot_open
    rcases hw with ⟨t, ht, hwt⟩
    have hw_sum_ext : ∑ v : Fin M₁_ext.n, w v = 1 := hwt.2.1
    have hu_not_open : graftMap w ∉ wtOpenHomTet r_mid := by
      intro hu_op
      apply hnot_open
      rw [hι1ext_graft_eq w ⟨t, ht, hwt⟩]
      exact ⟨graftMap w, hu_op, rfl⟩
    have hw_nat_zero : ∀ j : Fin 12, w (Fin.natAdd M_out.n j) = 0 := by
      intro j
      by_contra hne
      have hpos : 0 < w (Fin.natAdd M_out.n j) :=
        lt_of_le_of_ne (hwt.1 _) (Ne.symm hne)
      apply hu_not_open
      rw [hOpenHom_bary (by linarith) (by linarith)]
      intro m
      have hEachGe : ∀ v : Fin M₁_ext.n,
          w v * ((1 - r_mid) / 4) ≤ w v * fc1sbStdBary (pos_G v) m := by
        intro v
        by_cases hv : v ∈ zhTetFinset t
        · exact mul_le_mul_of_nonneg_left
            ((hClosedHom_bary (by linarith) (by linarith) (pos_G v)).mp
              (hPosG_graft_closed_rmid t ht v hv) m) (hwt.1 v)
        · rw [hwt.2.2 v hv, zero_mul, zero_mul]
      have hStrictAt : w (Fin.natAdd M_out.n j) * ((1 - r_mid) / 4) <
          w (Fin.natAdd M_out.n j) * fc1sbStdBary (pos_G (Fin.natAdd M_out.n j)) m :=
        mul_lt_mul_of_pos_left
          ((hOpenHom_bary (by linarith) (by linarith) _).mp (hPosG_natAdd_open_rmid j) m) hpos
      have hSumLt : ∑ v : Fin M₁_ext.n, w v * ((1 - r_mid) / 4) <
          ∑ v : Fin M₁_ext.n, w v * fc1sbStdBary (pos_G v) m :=
        Finset.sum_lt_sum (fun v _ => hEachGe v)
          ⟨Fin.natAdd M_out.n j, Finset.mem_univ _, hStrictAt⟩
      rw [← Finset.sum_mul, hw_sum_ext, one_mul, ← hGraftBarySum w m hw_sum_ext] at hSumLt
      exact hSumLt
    have hHasCast : ∃ u₀ : Fin M_out.n, Fin.castAdd 12 u₀ ∈ zhTetFinset t := by
      by_contra hNone
      push_neg at hNone
      have hAllZero : ∀ v : Fin M₁_ext.n, w v = 0 := by
        intro v
        by_cases h0 : v.val < M_out.n
        · have hv_eq : v = Fin.castAdd 12 ⟨v.val, h0⟩ := Fin.ext rfl
          rw [hv_eq]
          exact hwt.2.2 _ (hNone _)
        · have hv_eq : v = Fin.natAdd M_out.n ⟨v.val - M_out.n, by have := hExt_n v; omega⟩ := by
            ext; simp [Fin.natAdd]; omega
          rw [hv_eq, hw_nat_zero]
      have hSum0 : ∑ v : Fin M₁_ext.n, w v = 0 :=
        Finset.sum_eq_zero (fun v _ => hAllZero v)
      linarith [hw_sum_ext]
    rcases hGraft_cast t ht with hNo | ⟨i, τ, hτ, hSub⟩
    · rcases hHasCast with ⟨u₀, hu₀⟩
      exact False.elim (hNo u₀ hu₀)
    · obtain ⟨q, hq, hτ_sub⟩ := hTop_in_out i τ hτ
      rw [← hOutCarr_eq]
      refine ⟨liftOutTet q, List.mem_map_of_mem hq, hwt.1, hw_sum_ext, ?_⟩
      intro v hv_not
      by_cases h0 : v.val < M_out.n
      · let u : Fin M_out.n := ⟨v.val, h0⟩
        have hv_eq : v = Fin.castAdd 12 u := Fin.ext rfl
        by_cases hvt : v ∈ zhTetFinset t
        · exfalso
          apply hv_not
          rw [hLiftTet_finset q, hv_eq]
          exact Finset.mem_image_of_mem _ (hτ_sub (hSub u (hv_eq ▸ hvt)))
        · exact hwt.2.2 v hvt
      · have hv_eq : v = Fin.natAdd M_out.n ⟨v.val - M_out.n, by have := hExt_n v; omega⟩ := by
          ext; simp [Fin.natAdd]; omega
        rw [hv_eq, hw_nat_zero]

  have hInj_ι1ext : Set.InjOn ι₁_ext M₁_ext.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    rw [hExtCarr_union] at hw₁ hw₂
    rcases hw₁ with hw₁_out | hw₁_gr
    · rcases hw₂ with hw₂_out | hw₂_gr
      · exact hInj_out_lifted hw₁_out hw₂_out hEq
      · have hnot_op : ι₁_ext w₂ ∉ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid := by
          rw [← hEq]
          rcases hw₁_out with ⟨u₁, hu₁, rfl⟩
          rw [hι1ext_push_out u₁]
          have hmem : ι_out u₁ ∈ ι_out '' M_out.carrier := ⟨u₁, hu₁, rfl⟩
          rw [hImg_out] at hmem
          exact hmem.2
        exact hInj_out_lifted hw₁_out (hCross_graft_to_out w₂ hw₂_gr hnot_op) hEq
    · rcases hw₂ with hw₂_out | hw₂_gr
      · have hnot_op : ι₁_ext w₁ ∉ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid := by
          rw [hEq]
          rcases hw₂_out with ⟨u₂, hu₂, rfl⟩
          rw [hι1ext_push_out u₂]
          have hmem : ι_out u₂ ∈ ι_out '' M_out.carrier := ⟨u₂, hu₂, rfl⟩
          rw [hImg_out] at hmem
          exact hmem.2
        exact hInj_out_lifted (hCross_graft_to_out w₁ hw₁_gr hnot_op) hw₂_out hEq
      · exact hInj_graft_W hw₁_gr hw₂_gr hEq

  have hExt_tets_ne : M₁_ext.tets ≠ [] := by
    dsimp [M₁_ext]
    exact List.append_ne_nil_of_right_ne_nil _ hGraft_ne

  have hExt_card4 : ∀ t ∈ M₁_ext.tets, (zhTetFinset t).card = 4 := by
    intro t ht
    simp only [M₁_ext, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨q, hq, rfl⟩ | htg
    · rw [hLiftTet_finset q, Finset.card_image_of_injective _ hCastAdd_inj]
      exact hCore_out.2.2.1 q hq
    · exact hGraft_card t htg

  have hExt_nodup : (M₁_ext.tets.map zhTetFinset).Nodup := by
    dsimp [M₁_ext]
    rw [List.map_append]
    refine List.Nodup.append ?_ hGraft_nodup ?_
    · rw [List.map_map]
      have hFn : (zhTetFinset ∘ liftOutTet) =
          (fun s : Finset (Fin M_out.n) => s.image (Fin.castAdd 12)) ∘ zhTetFinset := by
        funext q; exact hLiftTet_finset q
      rw [hFn, ← List.map_map]
      exact hCore_out.2.1.map (Finset.image_injective hCastAdd_inj)
    · intro s hs₁ hs₂
      rcases List.mem_map.mp hs₁ with ⟨_, ht₁, rfl⟩
      rcases List.mem_map.mp ht₁ with ⟨q, _, rfl⟩
      rcases List.mem_map.mp hs₂ with ⟨t₂, ht₂, hs_eq⟩
      obtain ⟨j, hj⟩ := hGraft_has12 t₂ ht₂
      rw [hs_eq, hLiftTet_finset q, Finset.mem_image] at hj
      rcases hj with ⟨u, _, hu_eq⟩
      have h1 : (Fin.castAdd 12 u).val < M_out.n := u.isLt
      have h2 : M_out.n ≤ (Fin.natAdd M_out.n j).val := by simp [Fin.natAdd]
      rw [hu_eq] at h1
      omega

  have hExt_vert_cov : ∀ v : Fin M₁_ext.n, ∃ t ∈ M₁_ext.tets, v ∈ zhTetFinset t := by
    intro v
    by_cases h0 : v.val < M_out.n
    · let u : Fin M_out.n := ⟨v.val, h0⟩
      obtain ⟨q, hq, huq⟩ := hCore_out.2.2.2.1 u
      refine ⟨liftOutTet q, List.mem_append_left _ (List.mem_map_of_mem hq), ?_⟩
      rw [hLiftTet_finset q]
      have hv_eq : v = Fin.castAdd 12 u := Fin.ext rfl
      rw [hv_eq]
      exact Finset.mem_image_of_mem _ huq
    · let j : Fin 12 := ⟨v.val - M_out.n, by have := hExt_n v; omega⟩
      obtain ⟨t, ht, hjt⟩ := hGraft_cov12 j
      refine ⟨t, List.mem_append_right _ ht, ?_⟩
      have hv_eq : v = Fin.natAdd M_out.n j := by ext; simp [Fin.natAdd, j]; omega
      rwa [hv_eq]

  have hExt_ori : ∀ t₁ ∈ M₁_ext.tets, ∀ t₂ ∈ M₁_ext.tets, t₁ ≠ t₂ →
      ∀ a b c : Fin M₁_ext.n,
      ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) := by
    have hDetCyc : ∀ X Y Z D : R3,
        det3Vec (Z - Y) (X - Y) (D - Y) = det3Vec (Y - X) (Z - X) (D - X) := by
      intro X Y Z D; simp only [det3Vec, PiLp.sub_apply]; ring
    have hFaceDetNeg : ∀ (P : Fin M₁_ext.n → R3) (t : Fin M₁_ext.n × Fin M₁_ext.n ×
        Fin M₁_ext.n × Fin M₁_ext.n) (a b c : Fin M₁_ext.n),
        (zhTetFinset t).card = 4 →
        0 < det3Vec (P t.2.1 - P t.1) (P t.2.2.1 - P t.1) (P t.2.2.2 - P t.1) →
        zhTetHasOrientedFace t a b c = true →
        ∃ d : Fin M₁_ext.n,
          zhTetFinset t = {a, b, c, d} ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
          det3Vec (P b - P a) (P c - P a) (P d - P a) < 0 := by
      intro P t a b c hcard hdet hface
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDistinct4 t hcard
      have hs0 : det3Vec (P t.2.2.1 - P t.2.1) (P t.2.2.2 - P t.2.1) (P t.1 - P t.2.1) =
          -det3Vec (P t.2.1 - P t.1) (P t.2.2.1 - P t.1) (P t.2.2.2 - P t.1) := by
        simp only [det3Vec, PiLp.sub_apply]; ring
      have hs1 : det3Vec (P t.2.2.2 - P t.1) (P t.2.2.1 - P t.1) (P t.2.1 - P t.1) =
          -det3Vec (P t.2.1 - P t.1) (P t.2.2.1 - P t.1) (P t.2.2.2 - P t.1) := by
        simp only [det3Vec, PiLp.sub_apply]; ring
      have hs2 : det3Vec (P t.2.1 - P t.1) (P t.2.2.2 - P t.1) (P t.2.2.1 - P t.1) =
          -det3Vec (P t.2.1 - P t.1) (P t.2.2.1 - P t.1) (P t.2.2.2 - P t.1) := by
        simp only [det3Vec, PiLp.sub_apply]; ring
      have hs3 : det3Vec (P t.2.2.1 - P t.1) (P t.2.1 - P t.1) (P t.2.2.2 - P t.1) =
          -det3Vec (P t.2.1 - P t.1) (P t.2.2.1 - P t.1) (P t.2.2.2 - P t.1) := by
        simp only [det3Vec, PiLp.sub_apply]; ring
      simp only [zhTetHasOrientedFace, zhEvenCycle3, Bool.or_eq_true, decide_eq_true_eq] at hface
      rcases hface with ((h | h) | h) | h
      · refine ⟨t.1, ?_, ?_⟩
        · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            (ext x; simp [zhTetFinset]; tauto)
        · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact ⟨h01, h02, h03, by linarith⟩
          · rw [hDetCyc]; exact ⟨h02, h03, h01, by linarith⟩
          · rw [hDetCyc, hDetCyc]; exact ⟨h03, h01, h02, by linarith⟩
      · refine ⟨t.2.1, ?_, ?_⟩
        · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            (ext x; simp [zhTetFinset]; tauto)
        · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact ⟨Ne.symm h01, h13, h12, by linarith⟩
          · rw [hDetCyc]; exact ⟨h13, h12, Ne.symm h01, by linarith⟩
          · rw [hDetCyc, hDetCyc]; exact ⟨h12, Ne.symm h01, h13, by linarith⟩
      · refine ⟨t.2.2.1, ?_, ?_⟩
        · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            (ext x; simp [zhTetFinset]; tauto)
        · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact ⟨Ne.symm h02, Ne.symm h12, h23, by linarith⟩
          · rw [hDetCyc]; exact ⟨Ne.symm h12, h23, Ne.symm h02, by linarith⟩
          · rw [hDetCyc, hDetCyc]; exact ⟨h23, Ne.symm h02, Ne.symm h12, by linarith⟩
      · refine ⟨t.2.2.2, ?_, ?_⟩
        · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            (ext x; simp [zhTetFinset]; tauto)
        · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact ⟨Ne.symm h03, Ne.symm h23, Ne.symm h13, by linarith⟩
          · rw [hDetCyc]; exact ⟨Ne.symm h23, Ne.symm h13, Ne.symm h03, by linarith⟩
          · rw [hDetCyc, hDetCyc]; exact ⟨Ne.symm h13, Ne.symm h03, Ne.symm h23, by linarith⟩
    intro t₁ ht₁ t₂ ht₂ hne a b c ⟨hf₁, hf₂⟩
    have hMemOfFace : ∀ (t : Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n),
        zhTetHasOrientedFace t a b c = true → a ∈ zhTetFinset t := by
      intro t hf
      simp only [zhTetHasOrientedFace, zhEvenCycle3, Bool.or_eq_true, decide_eq_true_eq] at hf
      rcases hf with ((h | h) | h) | h <;>
        (rcases h with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp [zhTetFinset])
    have ha1 := hMemOfFace t₁ hf₁
    have ha2 := hMemOfFace t₂ hf₂
    have ht₁' := ht₁; have ht₂' := ht₂
    simp only [M₁_ext, List.mem_append, List.mem_map] at ht₁' ht₂'
    by_cases hBothOut :
        (∃ q₁ ∈ M_out.tets, liftOutTet q₁ = t₁) ∧ (∃ q₂ ∈ M_out.tets, liftOutTet q₂ = t₂)
    · rcases hBothOut with ⟨⟨q₁, hq₁, rfl⟩, ⟨q₂, hq₂, rfl⟩⟩
      have hq_ne : q₁ ≠ q₂ := fun h => hne (congrArg liftOutTet h)
      have hLiftFace : ∀ (q : Fin M_out.n × Fin M_out.n × Fin M_out.n × Fin M_out.n),
          zhTetHasOrientedFace (liftOutTet q) a b c = true →
          ∃ a₀ b₀ c₀ : Fin M_out.n,
            a = Fin.castAdd 12 a₀ ∧ b = Fin.castAdd 12 b₀ ∧ c = Fin.castAdd 12 c₀ ∧
            zhTetHasOrientedFace q a₀ b₀ c₀ = true := by
        intro q hfq
        simp only [zhTetHasOrientedFace, zhEvenCycle3, liftOutTet, pbtcMapTet,
          Bool.or_eq_true, decide_eq_true_eq] at hfq
        rcases hfq with ((h | h) | h) | h <;>
          rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨q.2.1, q.2.2.1, q.2.2.2, rfl, rfl, rfl, by simp [zhTetHasOrientedFace, zhEvenCycle3]⟩
        · exact ⟨q.2.2.1, q.2.2.2, q.2.1, rfl, rfl, rfl, by simp [zhTetHasOrientedFace, zhEvenCycle3]⟩
        · exact ⟨q.2.2.2, q.2.1, q.2.2.1, rfl, rfl, rfl, by simp [zhTetHasOrientedFace, zhEvenCycle3]⟩
        · exact ⟨q.1, q.2.2.2, q.2.2.1, rfl, rfl, rfl, by simp [zhTetHasOrientedFace, zhEvenCycle3]⟩
        · exact ⟨q.2.2.2, q.2.2.1, q.1, rfl, rfl, rfl, by simp [zhTetHasOrientedFace, zhEvenCycle3]⟩
        · exact ⟨q.2.2.1, q.1, q.2.2.2, rfl, rfl, rfl, by simp [zhTetHasOrientedFace, zhEvenCycle3]⟩
        · exact ⟨q.1, q.2.1, q.2.2.2, rfl, rfl, rfl, by simp [zhTetHasOrientedFace, zhEvenCycle3]⟩
        · exact ⟨q.2.1, q.2.2.2, q.1, rfl, rfl, rfl, by simp [zhTetHasOrientedFace, zhEvenCycle3]⟩
        · exact ⟨q.2.2.2, q.1, q.2.1, rfl, rfl, rfl, by simp [zhTetHasOrientedFace, zhEvenCycle3]⟩
        · exact ⟨q.1, q.2.2.1, q.2.1, rfl, rfl, rfl, by simp [zhTetHasOrientedFace, zhEvenCycle3]⟩
        · exact ⟨q.2.2.1, q.2.1, q.1, rfl, rfl, rfl, by simp [zhTetHasOrientedFace, zhEvenCycle3]⟩
        · exact ⟨q.2.1, q.1, q.2.2.1, rfl, rfl, rfl, by simp [zhTetHasOrientedFace, zhEvenCycle3]⟩
      obtain ⟨a₀, b₀, c₀, rfl, rfl, rfl, hfq₁⟩ := hLiftFace q₁ hf₁
      have hfq₂ : zhTetHasOrientedFace q₂ a₀ b₀ c₀ = true := by
        simp only [zhTetHasOrientedFace, zhEvenCycle3, liftOutTet, pbtcMapTet,
          hCastAdd_inj.eq_iff] at hf₂ ⊢
        exact hf₂
      exact hCore_out.2.2.2.2 q₁ hq₁ q₂ hq₂ hq_ne a₀ b₀ c₀ ⟨hfq₁, hfq₂⟩
    · have ha_rmid : extVertImg a ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid := by
        rcases ht₁' with hOut₁ | htg₁
        · rcases ht₂' with hOut₂ | htg₂
          · exact False.elim (hBothOut ⟨hOut₁, hOut₂⟩)
          · rw [hExtVert_on_graft t₂ htg₂ a ha2]
            exact ⟨pos_G a, hPosG_graft_closed_rmid t₂ htg₂ a ha2, rfl⟩
        · rw [hExtVert_on_graft t₁ htg₁ a ha1]
          exact ⟨pos_G a, hPosG_graft_closed_rmid t₁ htg₁ a ha1, rfl⟩
      let P : Fin M₁_ext.n → R3 := fun v => π_t0 (extVertImg v)
      have hBoth : ∀ t ∈ M₁_ext.tets,
          a ∈ zhTetFinset t →
          (∀ v ∈ zhTetFinset t, extVertImg v = zhStdTetEmbed W₁₁.n t₀ (P v)) ∧
          0 < det3Vec (P t.2.1 - P t.1) (P t.2.2.1 - P t.1) (P t.2.2.2 - P t.1) := by
        intro t ht_in ha_in
        simp only [M₁_ext, List.mem_append, List.mem_map] at ht_in
        rcases ht_in with ⟨q, hq, rfl⟩ | htg
        · rw [hLiftTet_finset q, Finset.mem_image] at ha_in
          rcases ha_in with ⟨u_a, hu_a, rfl⟩
          rw [hExtVert_cast u_a] at ha_rmid
          obtain ⟨hAllGap, hDetQ⟩ := hOut_near_det q hq ⟨u_a, hu_a, ha_rmid⟩
          refine ⟨?_, ?_⟩
          · intro v hv
            rw [hLiftTet_finset q, Finset.mem_image] at hv
            rcases hv with ⟨u, hu, rfl⟩
            rcases hAllGap u hu with ⟨y, _, hy_eq⟩
            dsimp [P]; rw [hExtVert_cast u, ← hy_eq, hReadout_emb t₀ hCard_t0 y]
          · have hPV : ∀ u : Fin M_out.n, P (Fin.castAdd 12 u) = pos_V u := by
              intro u; dsimp [P, pos_V]; rw [hExtVert_cast u]
            dsimp only [liftOutTet, pbtcMapTet]
            rw [hPV, hPV, hPV, hPV]
            exact hDetQ
        · refine ⟨?_, ?_⟩
          · intro v hv
            dsimp [P]
            rw [hExtVert_on_graft t htg v hv, hReadout_emb t₀ hCard_t0]
          · have hPG : ∀ v ∈ zhTetFinset t, P v = pos_G v := by
              intro v hv; dsimp [P]
              rw [hExtVert_on_graft t htg v hv, hReadout_emb t₀ hCard_t0]
            rw [hPG t.1 (by simp [zhTetFinset]), hPG t.2.1 (by simp [zhTetFinset]),
              hPG t.2.2.1 (by simp [zhTetFinset]), hPG t.2.2.2 (by simp [zhTetFinset])]
            exact hGraft_det t htg
      obtain ⟨hEmb₁, hDet₁⟩ := hBoth t₁ ht₁ ha1
      obtain ⟨hEmb₂, hDet₂⟩ := hBoth t₂ ht₂ ha2
      obtain ⟨d₁, hSet₁, hd₁a, hd₁b, hd₁c, hNeg₁⟩ :=
        hFaceDetNeg P t₁ a b c (hExt_card4 _ ht₁) hDet₁ hf₁
      obtain ⟨d₂, hSet₂, hd₂a, hd₂b, hd₂c, hNeg₂⟩ :=
        hFaceDetNeg P t₂ a b c (hExt_card4 _ ht₂) hDet₂ hf₂
      have hd_ne : d₁ ≠ d₂ := by
        intro hd_eq
        have hFinEq : zhTetFinset t₁ = zhTetFinset t₂ := by
          rw [hSet₁, hSet₂, hd_eq]
        obtain ⟨idx₁, hidx₁, hget₁⟩ := List.mem_iff_getElem.mp ht₁
        obtain ⟨idx₂, hidx₂, hget₂⟩ := List.mem_iff_getElem.mp ht₂
        let L_map := M₁_ext.tets.map zhTetFinset
        let f₁ : Fin L_map.length := ⟨idx₁, by simpa [L_map] using hidx₁⟩
        let f₂ : Fin L_map.length := ⟨idx₂, by simpa [L_map] using hidx₂⟩
        have hMapEq : (fun i : Fin L_map.length => L_map[i.val]) f₁ =
            (fun i : Fin L_map.length => L_map[i.val]) f₂ := by
          dsimp [L_map, f₁, f₂]
          simp [hget₁, hget₂, hFinEq]
        have hIdxEq : idx₁ = idx₂ :=
          congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hExt_nodup) hMapEq)
        apply hne
        rw [← hget₁, ← hget₂]
        congr 1
      let U := P b - P a; let V := P c - P a
      let R₁ := P d₁ - P a; let R₂ := P d₂ - P a
      let N := crossR3 U V
      let S : ℝ := N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2
      have hDot₁ : det3Vec U V R₁ = R₁ 0 * N 0 + R₁ 1 * N 1 + R₁ 2 * N 2 := by
        dsimp [N]; simp [crossR3, det3Vec, BraidClosure.mkR3]; ring
      have hS_pos : 0 < S := by
        have hnn : 0 ≤ S := by dsimp [S]; positivity
        rcases lt_or_eq_of_le hnn with hlt | heq
        · exact hlt
        · have hN0 : N 0 = 0 := by dsimp [S] at heq; nlinarith
          have hN1 : N 1 = 0 := by dsimp [S] at heq; nlinarith
          have hN2 : N 2 = 0 := by dsimp [S] at heq; nlinarith
          rw [hN0, hN1, hN2] at hDot₁; linarith
      have hDecomp : ∀ R : R3,
          S • R = det3Vec U V R • N + det3Vec R V N • U + det3Vec U R N • V := by
        intro R; ext i; fin_cases i <;>
          simp [S, N, crossR3, det3Vec, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;>
          ring
      let D₁ := -det3Vec U V R₁; let D₂ := -det3Vec U V R₂
      have hD₁_pos : 0 < D₁ := by dsimp [D₁]; linarith
      have hD₂_pos : 0 < D₂ := by dsimp [D₂]; linarith
      let α₁ := det3Vec R₁ V N; let β₁ := det3Vec U R₁ N
      let α₂ := det3Vec R₂ V N; let β₂ := det3Vec U R₂ N
      let B_bound : ℝ := 1 + |α₁| + |β₁| + |α₂| + |β₂| + S
      have hB_pos : 0 < B_bound := by
        dsimp [B_bound]
        linarith [abs_nonneg α₁, abs_nonneg β₁, abs_nonneg α₂, abs_nonneg β₂]
      let ε : ℝ := min (D₁ / (12 * B_bound)) (D₂ / (12 * B_bound))
      have hε_pos : 0 < ε :=
        lt_min (div_pos hD₁_pos (by linarith)) (div_pos hD₂_pos (by linarith))
      have hε_B1 : ε * B_bound ≤ D₁ / 12 := by
        have hle : ε ≤ D₁ / (12 * B_bound) := min_le_left _ _
        calc ε * B_bound ≤ (D₁ / (12 * B_bound)) * B_bound :=
              mul_le_mul_of_nonneg_right hle (le_of_lt hB_pos)
          _ = D₁ / 12 := by field_simp [ne_of_gt hB_pos]
      have hε_B2 : ε * B_bound ≤ D₂ / 12 := by
        have hle : ε ≤ D₂ / (12 * B_bound) := min_le_right _ _
        calc ε * B_bound ≤ (D₂ / (12 * B_bound)) * B_bound :=
              mul_le_mul_of_nonneg_right hle (le_of_lt hB_pos)
          _ = D₂ / 12 := by field_simp [ne_of_gt hB_pos]
      let mkWeights : ℝ → ℝ → ℝ → Fin M₁_ext.n → (Fin M₁_ext.n → ℝ) :=
        fun D α β d =>
          let l1 := 1 / 3 - ε * α / D
          let l2 := 1 / 3 - ε * β / D
          let l3 := ε * S / D
          let l0 := 1 - l1 - l2 - l3
          l0 • Pi.single a 1 + l1 • Pi.single b 1 + l2 • Pi.single c 1 + l3 • Pi.single d 1
      have hMkSimp : ∀ (t : Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n)
          (D α β : ℝ) (d : Fin M₁_ext.n),
          t ∈ M₁_ext.tets →
          zhTetFinset t = {a, b, c, d} →
          0 < D → D = -det3Vec U V (P d - P a) →
          α = det3Vec (P d - P a) V N → β = det3Vec U (P d - P a) N →
          |α| + |β| + S ≤ B_bound → ε * B_bound ≤ D / 12 →
          (∀ v ∈ zhTetFinset t, extVertImg v = zhStdTetEmbed W₁₁.n t₀ (P v)) →
          mkWeights D α β d ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t) ∧
          ι₁_ext (mkWeights D α β d) =
            zhStdTetEmbed W₁₁.n t₀ (P a + (1 / 3 : ℝ) • U + (1 / 3 : ℝ) • V - ε • N) := by
        intro t D α β d _ hSet hDp hDeq hαeq hβeq hBsum hεD hEmbT
        have hD_ne : D ≠ 0 := ne_of_gt hDp
        let l1 := 1 / 3 - ε * α / D
        let l2 := 1 / 3 - ε * β / D
        let l3 := ε * S / D
        let l0 := 1 - l1 - l2 - l3
        have hAbs1 : |ε * α / D| ≤ 1 / 12 := by
          rw [abs_div, abs_mul, abs_of_pos hε_pos, abs_of_pos hDp, div_le_iff₀ hDp]
          have : ε * |α| ≤ ε * B_bound :=
            mul_le_mul_of_nonneg_left (by linarith [abs_nonneg β]) (le_of_lt hε_pos)
          linarith
        have hAbs2 : |ε * β / D| ≤ 1 / 12 := by
          rw [abs_div, abs_mul, abs_of_pos hε_pos, abs_of_pos hDp, div_le_iff₀ hDp]
          have : ε * |β| ≤ ε * B_bound :=
            mul_le_mul_of_nonneg_left (by linarith [abs_nonneg α]) (le_of_lt hε_pos)
          linarith
        have h3_le : l3 ≤ 1 / 12 := by
          dsimp [l3]; rw [div_le_iff₀ hDp]
          have : ε * S ≤ ε * B_bound :=
            mul_le_mul_of_nonneg_left (by linarith [abs_nonneg α, abs_nonneg β]) (le_of_lt hε_pos)
          linarith
        have hl3_pos : 0 < l3 := div_pos (mul_pos hε_pos hS_pos) hDp
        have hl1_nn : 0 ≤ l1 := by dsimp [l1]; linarith [(abs_le.mp hAbs1).2]
        have hl2_nn : 0 ≤ l2 := by dsimp [l2]; linarith [(abs_le.mp hAbs2).2]
        have hl0_nn : 0 ≤ l0 := by
          dsimp [l0, l1, l2]; linarith [(abs_le.mp hAbs1).1, (abs_le.mp hAbs2).1, h3_le]
        have hSimpMem : mkWeights D α β d ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t) := by
          refine ⟨?_, ?_, ?_⟩
          · intro i
            change 0 ≤ l0 * (Pi.single a (1 : ℝ) : Fin M₁_ext.n → ℝ) i +
              l1 * (Pi.single b (1 : ℝ) : Fin M₁_ext.n → ℝ) i +
              l2 * (Pi.single c (1 : ℝ) : Fin M₁_ext.n → ℝ) i +
              l3 * (Pi.single d (1 : ℝ) : Fin M₁_ext.n → ℝ) i
            have hps : ∀ x : Fin M₁_ext.n, 0 ≤ (Pi.single x (1 : ℝ) : Fin M₁_ext.n → ℝ) i := by
              intro x; by_cases hxi : i = x <;> simp [hxi]
            nlinarith [hps a, hps b, hps c, hps d]
          · have hSingle : ∀ x : Fin M₁_ext.n,
                ∑ i : Fin M₁_ext.n, (Pi.single x (1 : ℝ) : Fin M₁_ext.n → ℝ) i = 1 :=
              fun _ => by simp
            dsimp [mkWeights]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hSingle]
            ring
          · intro i hi
            rw [hSet] at hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            rcases hi with ⟨hia, hib, hic, hid⟩
            dsimp [mkWeights]
            simp [Pi.single_apply, hia, hib, hic, hid]
        refine ⟨hSimpMem, ?_⟩
        have hw_img : ι₁_ext (mkWeights D α β d) =
            l0 • zhStdTetEmbed W₁₁.n t₀ (P a) + l1 • zhStdTetEmbed W₁₁.n t₀ (P b) +
            l2 • zhStdTetEmbed W₁₁.n t₀ (P c) + l3 • zhStdTetEmbed W₁₁.n t₀ (P d) := by
          dsimp [mkWeights]
          simp only [map_add, map_smul, hι1ext_single]
          rw [hEmbT a (hSet ▸ by simp), hEmbT b (hSet ▸ by simp),
            hEmbT c (hSet ▸ by simp), hEmbT d (hSet ▸ by simp)]
        let coeff4 : Fin 4 → ℝ := ![l0, l1, l2, l3]
        let pt4 : Fin 4 → R3 := ![P a, P b, P c, P d]
        have hSum4 : ∑ k : Fin 4, coeff4 k = 1 := by
          rw [Fin.sum_univ_four]; dsimp [coeff4, l0]; ring
        have hAff := hEmb_aff_sum t₀ pt4 coeff4 hSum4
        rw [Fin.sum_univ_four, Fin.sum_univ_four] at hAff
        dsimp [coeff4, pt4] at hAff
        rw [hw_img, ← hAff]
        congr 1
        have hDec := hDecomp (P d - P a)
        ext i
        have hDec_i := congrArg (fun x : R3 => x i) hDec
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hDec_i ⊢
        rw [← hαeq, ← hβeq, show det3Vec U V (P d - P a) = -D by linarith] at hDec_i
        dsimp [l0, l1, l2, l3, U, V] at hDec_i ⊢
        have hSd : S * (P d) i =
            S * (P a) i - D * N i + α * ((P b) i - (P a) i) + β * ((P c) i - (P a) i) := by
          linarith [hDec_i]
        field_simp [hD_ne]
        rw [mul_assoc (3 * ε) S ((P d) i), hSd]
        ring
      obtain ⟨hMem₁, hImg₁⟩ := hMkSimp t₁ D₁ α₁ β₁ d₁ ht₁ hSet₁ hD₁_pos rfl rfl rfl
        (by dsimp [B_bound]; linarith [abs_nonneg α₂, abs_nonneg β₂]) hε_B1 hEmb₁
      obtain ⟨hMem₂, hImg₂⟩ := hMkSimp t₂ D₂ α₂ β₂ d₂ ht₂ hSet₂ hD₂_pos rfl rfl rfl
        (by dsimp [B_bound]; linarith [abs_nonneg α₁, abs_nonneg β₁]) hε_B2 hEmb₂
      have hEqW : mkWeights D₁ α₁ β₁ d₁ = mkWeights D₂ α₂ β₂ d₂ :=
        hInj_ι1ext ⟨t₁, ht₁, hMem₁⟩ ⟨t₂, ht₂, hMem₂⟩ (hImg₁.trans hImg₂.symm)
      have hEvalD1_1 : mkWeights D₁ α₁ β₁ d₁ d₁ = ε * S / D₁ := by
        dsimp [mkWeights]
        simp [Pi.single_apply, hd₁a, hd₁b, hd₁c]
      have hEvalD1_2 : mkWeights D₂ α₂ β₂ d₂ d₁ = 0 := by
        dsimp [mkWeights]
        simp [Pi.single_apply, hd₁a, hd₁b, hd₁c, hd_ne]
      rw [hEqW, hEvalD1_2] at hEvalD1_1
      have : 0 < ε * S / D₁ := div_pos (mul_pos hε_pos hS_pos) hD₁_pos
      linarith

  have hCore_M1ext : IsOMFGMan3Core M₁_ext :=
    ⟨hExt_tets_ne, hExt_nodup, hExt_card4, hExt_vert_cov, hExt_ori⟩

  
  have hInj_vr2 : Function.Injective v_r2₁ := by
    intro i j h
    have hv := congrArg Fin.val h
    dsimp [v_r2₁, omfgVr2Vert] at hv
    exact Fin.ext (by omega)

  have hInj_vr3 : Function.Injective v_r3₁ := by
    intro i j h
    have hv := congrArg Fin.val h
    dsimp [v_r3₁, omfgVr3Vert] at hv
    exact Fin.ext (by omega)

  have hDisj_vr2_vr3 : ∀ i j : Fin 4, v_r2₁ i ≠ v_r3₁ j := by
    intro i j h
    have hv := congrArg Fin.val h
    dsimp [v_r2₁, v_r3₁, omfgVr2Vert, omfgVr3Vert] at hv
    have hi := i.isLt; have hj := j.isLt
    omega

  have hImg_vr2 : ∀ j : Fin 4,
      ι₁_ext (Pi.single (v_r2₁ j) 1) = zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₂ j) := by
    intro j
    rw [hι1ext_single]
    have hn0 : ¬ (v_r2₁ j).val < M_out.n := by dsimp [v_r2₁, omfgVr2Vert]; omega
    have hn4 : ¬ (v_r2₁ j).val < M_out.n + 4 := by dsimp [v_r2₁, omfgVr2Vert]; omega
    have hn8 : ¬ (v_r2₁ j).val < M_out.n + 8 := by dsimp [v_r2₁, omfgVr2Vert]; omega
    have hidx : (⟨(v_r2₁ j).val - (M_out.n + 8), by dsimp [v_r2₁, omfgVr2Vert]; omega⟩ : Fin 4) = j := by
      ext; dsimp [v_r2₁, omfgVr2Vert]; omega
    dsimp only [extVertImg, pos_G, omfgGraftPos]
    rw [dif_neg hn0, dif_neg hn0, dif_neg hn4, dif_neg hn8, hidx]

  have hImg_vr3 : ∀ j : Fin 4,
      ι₁_ext (Pi.single (v_r3₁ j) 1) = zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₃ j) := by
    intro j
    rw [hι1ext_single]
    have hn0 : ¬ (v_r3₁ j).val < M_out.n := by dsimp [v_r3₁, omfgVr3Vert]; omega
    have hn4 : ¬ (v_r3₁ j).val < M_out.n + 4 := by dsimp [v_r3₁, omfgVr3Vert]; omega
    have hh8 : (v_r3₁ j).val < M_out.n + 8 := by dsimp [v_r3₁, omfgVr3Vert]; omega
    have hidx : (⟨(v_r3₁ j).val - (M_out.n + 4), by dsimp [v_r3₁, omfgVr3Vert]; omega⟩ : Fin 4) = j := by
      ext; dsimp [v_r3₁, omfgVr3Vert]; omega
    dsimp only [extVertImg, pos_G, omfgGraftPos]
    rw [dif_neg hn0, dif_neg hn0, dif_neg hn4, dif_pos hh8, hidx]

  have hShell_in_ext : ∀ pat ∈ wtShell12Pattern,
      omfgShellPatTet v_r2₁ v_r3₁ pat ∈ M₁_ext.tets := by
    intro pat hpat
    exact List.mem_append_right _ (hGraft_shell_in pat hpat)

  have hShell_iso_ext : ∀ t ∈ M₁_ext.tets, (∃ j : Fin 4, v_r2₁ j ∈ zhTetFinset t) →
      ∃ pat ∈ wtShell12Pattern, t = omfgShellPatTet v_r2₁ v_r3₁ pat := by
    intro t ht ⟨j, hj⟩
    simp only [M₁_ext, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨q, _, rfl⟩ | htg
    · rw [hLiftTet_finset q, Finset.mem_image] at hj
      rcases hj with ⟨u, _, hu_eq⟩
      have h1 : (Fin.castAdd 12 u).val < M_out.n := u.isLt
      have h2 : M_out.n + 8 ≤ (v_r2₁ j).val := by dsimp [v_r2₁, omfgVr2Vert]; omega
      rw [hu_eq] at h1
      omega
    · exact hGraft_shell_iso t htg ⟨j, hj⟩

  have hOuterShell : wtHasOuterShell12 W₁₁ M₁_ext t₀ ι₁_ext S_mid₁ r₂ r₃ v_r2₁ v_r3₁ :=
    ⟨hInj_vr2, hInj_vr3, hDisj_vr2_vr3, hImg_vr2, hImg_vr3, rfl, hShell_in_ext, hShell_iso_ext⟩

  have hVr2_star : ∀ k : Fin 4,
      ∃ L_k : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] R3,
        L_k (Pi.single (v_r2₁ k) 1) = 0 ∧
        Set.InjOn L_k (M₁_ext.closedStar (v_r2₁ k)) ∧
        (∀ w ∈ M₁_ext.closedStar (v_r2₁ k), 0 ≤ (L_k w) 2 ∧ ((L_k w) 2 = 0 ↔ w ∈ S_mid₁)) ∧
        {x : R3 | x ∈ Metric.ball (0 : R3) (1 / 4) ∧ 0 ≤ x 2} ⊆
          L_k '' M₁_ext.closedStar (v_r2₁ k) :=
    shell12_inner_bdry_stellar_pyramid_stars M₁_ext v_r2₁ v_r3₁
      hInj_vr2 hInj_vr3 hDisj_vr2_vr3 hShell_in_ext hShell_iso_ext

  let L_vr2 : Fin 4 → ((Fin M₁_ext.n → ℝ) →ₗ[ℝ] R3) := fun k => Classical.choose (hVr2_star k)
  have hL_vr2_spec : ∀ k : Fin 4,
      L_vr2 k (Pi.single (v_r2₁ k) 1) = 0 ∧
      Set.InjOn (L_vr2 k) (M₁_ext.closedStar (v_r2₁ k)) ∧
      (∀ w ∈ M₁_ext.closedStar (v_r2₁ k), 0 ≤ (L_vr2 k w) 2 ∧ ((L_vr2 k w) 2 = 0 ↔ w ∈ S_mid₁)) ∧
      {x : R3 | x ∈ Metric.ball (0 : R3) (1 / 4) ∧ 0 ≤ x 2} ⊆
        L_vr2 k '' M₁_ext.closedStar (v_r2₁ k) :=
    fun k => Classical.choose_spec (hVr2_star k)

  let B_set : Set (Fin M₁_ext.n → ℝ) := T'_minus ∪ T'_plus ∪ S_mid₁
  let isBdryV : Fin M₁_ext.n → Prop := fun v =>
    (∃ u : Fin M_out.n, v = Fin.castAdd 12 u ∧ extVertImg v ∈ ι₁ '' (T_minus ∪ T_plus)) ∨
    (∃ k : Fin 4, v = v_r2₁ k)

  have hPat_cover : ∀ i : Fin 4,
      ∃ pat ∈ wtShell12Pattern,
        (Finset.univ.erase i).image v_r2₁ ⊆ zhTetFinset (omfgShellPatTet v_r2₁ v_r3₁ pat) := by
    intro i
    fin_cases i
    · refine ⟨(1, 1, 3, 2, false, true, true, true), by decide, ?_⟩
      intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨j, hj, rfl⟩
      fin_cases j
      · exact False.elim ((Finset.mem_erase.mp hj).1 rfl)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · refine ⟨(0, 0, 2, 3, false, true, true, true), by decide, ?_⟩
      intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨j, hj, rfl⟩
      fin_cases j
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact False.elim ((Finset.mem_erase.mp hj).1 rfl)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · refine ⟨(0, 0, 3, 1, false, true, true, true), by decide, ?_⟩
      intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨j, hj, rfl⟩
      fin_cases j
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      · exact False.elim ((Finset.mem_erase.mp hj).1 rfl)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · refine ⟨(0, 0, 1, 2, false, true, true, true), by decide, ?_⟩
      intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨j, hj, rfl⟩
      fin_cases j
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      · exact False.elim ((Finset.mem_erase.mp hj).1 rfl)

  have hSmid_sub_carr : S_mid₁ ⊆ M₁_ext.carrier := by
    intro w hw
    simp only [S_mid₁, Set.mem_iUnion] at hw
    rcases hw with ⟨i, hwi⟩
    obtain ⟨pat_i, hpat_mem, hsub_pat⟩ := hPat_cover i
    exact ⟨omfgShellPatTet v_r2₁ v_r3₁ pat_i, hShell_in_ext pat_i hpat_mem,
      hwi.1, hwi.2.1, fun x hx => hwi.2.2 x (fun hxe => hx (hsub_pat hxe))⟩

  have hSmid_img_r2 : ι₁_ext '' S_mid₁ ⊆ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂ := by
    rintro _ ⟨w, hw, rfl⟩
    simp only [S_mid₁, Set.mem_iUnion] at hw
    rcases hw with ⟨i, hwi⟩
    obtain ⟨pat_i, hpat_mem, hsub_pat⟩ := hPat_cover i
    have hw_gr : w ∈ graftCarrier :=
      ⟨omfgShellPatTet v_r2₁ v_r3₁ pat_i, hGraft_shell_in pat_i hpat_mem,
        hwi.1, hwi.2.1, fun x hx => hwi.2.2 x (fun hxe => hx (hsub_pat hxe))⟩
    rw [hι1ext_graft_eq w hw_gr]
    refine ⟨graftMap w, ?_, rfl⟩
    rw [hClosedHom_bary (by linarith) (by linarith)]
    intro m
    rw [hGraftBarySum w m hwi.2.1]
    have hEach : ∀ v : Fin M₁_ext.n,
        w v * ((1 - r₂) / 4) ≤ w v * fc1sbStdBary (pos_G v) m := by
      intro v
      by_cases hv : v ∈ (Finset.univ.erase i).image v_r2₁
      · rw [Finset.mem_image] at hv
        rcases hv with ⟨j, _, rfl⟩
        have hpos_r2 : pos_G (v_r2₁ j) = wtHomTetVert r₂ j := by
          have hn0 : ¬ (v_r2₁ j).val < M_out.n := by dsimp [v_r2₁, omfgVr2Vert]; omega
          have hn4 : ¬ (v_r2₁ j).val < M_out.n + 4 := by dsimp [v_r2₁, omfgVr2Vert]; omega
          have hn8 : ¬ (v_r2₁ j).val < M_out.n + 8 := by dsimp [v_r2₁, omfgVr2Vert]; omega
          have hidx : (⟨(v_r2₁ j).val - (M_out.n + 8), by dsimp [v_r2₁, omfgVr2Vert]; omega⟩ : Fin 4) = j := by
            ext; dsimp [v_r2₁, omfgVr2Vert]; omega
          dsimp only [pos_G, omfgGraftPos]
          rw [dif_neg hn0, dif_neg hn4, dif_neg hn8, hidx]
        rw [hpos_r2, hHomVert_bary]
        refine mul_le_mul_of_nonneg_left ?_ (hwi.1 _)
        split_ifs <;> linarith
      · rw [hwi.2.2 v hv, zero_mul, zero_mul]
    calc (1 - r₂) / 4 = (∑ v : Fin M₁_ext.n, w v) * ((1 - r₂) / 4) := by rw [hwi.2.1, one_mul]
      _ = ∑ v : Fin M₁_ext.n, w v * ((1 - r₂) / 4) := Finset.sum_mul _ _ _
      _ ≤ ∑ v : Fin M₁_ext.n, w v * fc1sbStdBary (pos_G v) m :=
          Finset.sum_le_sum (fun v _ => hEach v)

  have hBdrySub_M1 : M₁.bdryCarrier ⊆ M₁.carrier := by
    rintro w ⟨f, hf, hwf⟩
    have hlen_pos : 0 < (M₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      rw [hf.2]; decide
    obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos hlen_pos
    rcases List.mem_filter.mp ht with ⟨ht_mem, hf_sub⟩
    have hf_sub' : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub
    exact ⟨t, ht_mem, hwf.1, hwf.2.1, fun i hi => hwf.2.2 i (fun hif => hi (hf_sub' hif))⟩

  have hTm_sub_M1 : T_minus ⊆ M₁.carrier :=
    fun _ hx => hBdrySub_M1 (hBdry_M1 ▸ Or.inl (Or.inl hx))
  have hTp_sub_M1 : T_plus ⊆ M₁.carrier :=
    fun _ hx => hBdrySub_M1 (hBdry_M1 ▸ Or.inl (Or.inr hx))
  have hBin_sub_M1 : B_in₁ ⊆ M₁.carrier :=
    fun _ hx => hBdrySub_M1 (hBdry_M1 ▸ Or.inr hx)

  have hBset_sub_carr : B_set ⊆ M₁_ext.carrier := by
    rintro w ((hw | hw) | hw)
    · exact hw.1
    · exact hw.1
    · exact hSmid_sub_carr hw

  have hBset_supp_isBdryV : ∀ w ∈ B_set, ∀ v : Fin M₁_ext.n, 0 < w v → isBdryV v := by
    intro w hw v hwv
    rcases hw with hw_mp | hw_s
    · have hw_c_pm : w ∈ M₁_ext.carrier ∧ ι₁_ext w ∈ ι₁ '' (T_minus ∪ T_plus) := by
        rcases hw_mp with hw_m | hw_p
        · exact ⟨hw_m.1, by rw [Set.image_union]; exact Or.inl hw_m.2⟩
        · exact ⟨hw_p.1, by rw [Set.image_union]; exact Or.inr hw_p.2⟩
      obtain ⟨hw_c, hw_pm⟩ := hw_c_pm
      have hw_not_gr : w ∉ graftCarrier := by
        intro hgr
        have hz_gr : ι₁_ext w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_gap := by
          rw [hι1ext_graft_eq w hgr]
          have hmem : graftMap w ∈ graftMap '' graftCarrier := ⟨w, hgr, rfl⟩
          rw [hImg_graft] at hmem
          exact ⟨graftMap w, hHomMono (by linarith) (le_of_lt hmid_lt_gap) (by linarith) hmem.1, rfl⟩
        exact Set.disjoint_left.mp hDisj_Tpm_gap hw_pm hz_gr
      have hw_out : w ∈ pbtcPushLinear (Fin.castAdd 12) '' M_out.carrier := by
        rw [hExtCarr_union] at hw_c
        exact hw_c.resolve_right hw_not_gr
      rcases hw_out with ⟨w_out, hw_out_mem, rfl⟩
      have hv_lt : v.val < M_out.n := by
        by_contra hge
        have hzero : pbtcPushLinear (Fin.castAdd 12) w_out v = 0 := by
          simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero (fun u _ => ?_)
          have hne : v ≠ Fin.castAdd 12 u := by
            intro heq; have := congrArg Fin.val heq; dsimp [Fin.castAdd] at this; omega
          simp [Pi.single_apply, hne]
        linarith
      let u : Fin M_out.n := ⟨v.val, hv_lt⟩
      have hv_eq : v = Fin.castAdd 12 u := Fin.ext rfl
      have hwu_pos : 0 < w_out u := by
        have hEval : pbtcPushLinear (Fin.castAdd 12) w_out (Fin.castAdd 12 u) = w_out u := by
          simp [pbtcPushLinear, Finset.sum_apply, Pi.single_apply, hCastAdd_inj.eq_iff]
        rwa [hv_eq, hEval] at hwv
      let y : Fin M₁.n → ℝ := ι_raw (pbtcPushLinear emb_out w_out)
      have hy_carr : y ∈ M₁.carrier := by
        rw [← hImg_raw]
        rcases hw_out_mem with ⟨q, hq, hwq⟩
        obtain ⟨q_raw, hq_raw, hMap⟩ := hOut_from_raw q hq
        refine ⟨pbtcPushLinear emb_out w_out, ⟨q_raw, hq_raw, ?_⟩, rfl⟩
        have hImgSimp := hPush_simp_img emb_out hInj_emb_out (zhTetFinset q)
        have hMemImg : pbtcPushLinear emb_out w_out ∈
            zhSimplexCarrier K_raw.n ((zhTetFinset q).image emb_out) := by
          rw [← hImgSimp]; exact ⟨w_out, hwq, rfl⟩
        have hSetEq : (zhTetFinset q).image emb_out = zhTetFinset q_raw := by
          rcases hMap with h1 | h2
          · rw [← h1]; ext x; simp [pbtcMapTet, zhTetFinset]
          · have h2' : zhTetFinset (pbtcMapTet emb_out q) =
                zhTetFinset (q_raw.1, q_raw.2.1, q_raw.2.2.2, q_raw.2.2.1) :=
              congrArg zhTetFinset h2
            have h3 : (zhTetFinset q).image emb_out = zhTetFinset (pbtcMapTet emb_out q) := by
              ext x; simp [pbtcMapTet, zhTetFinset]
            rw [h3, h2']; ext x; simp [zhTetFinset]; tauto
        rwa [← hSetEq]
      have hy_pm : y ∈ T_minus ∪ T_plus := by
        have hιy : ι₁ y ∈ ι₁ '' (T_minus ∪ T_plus) := by
          have : ι₁ y = ι₁_ext (pbtcPushLinear (Fin.castAdd 12) w_out) := by
            rw [hι1ext_push_out]; rfl
          rwa [this]
        rcases hιy with ⟨y', hy', hEq⟩
        have hy'_carr : y' ∈ M₁.carrier := by
          rcases hy' with hm | hp
          · exact hTm_sub_M1 hm
          · exact hTp_sub_M1 hp
        rwa [hInj_ι1 hy_carr hy'_carr hEq.symm]
      have hy_bdry : y ∈ M₁.bdryCarrier := hBdry_M1 ▸ Or.inl hy_pm
      rcases hy_bdry with ⟨f, hf_bdry, hy_f⟩
      have hf_sub_bdry : zhSimplexCarrier M₁.n f ⊆ (T_minus ∪ T_plus) ∪ B_in₁ := by
        rw [← hBdry_M1]; exact fun x hx => ⟨f, hf_bdry, hx⟩
      have hDisj_pm_Bin : Disjoint (T_minus ∪ T_plus) B_in₁ :=
        Disjoint.union_left hDisj_TmBin hDisj_TpBin
      have hf_pre : IsPreconnected (zhSimplexCarrier M₁.n f) :=
        (hConv_simp M₁.n f).isPreconnected
      have hf_or := (isPreconnected_iff_subset_of_disjoint_closed.mp hf_pre)
        (T_minus ∪ T_plus) B_in₁ (hCl_Tm.union hCl_Tp) hCl_Bin1 hf_sub_bdry
        (by rw [Disjoint.inter_eq hDisj_pm_Bin, Set.inter_empty])
      have hf_in_pm : zhSimplexCarrier M₁.n f ⊆ T_minus ∪ T_plus := by
        rcases hf_or with hL | hR
        · exact hL
        · exact False.elim (Set.disjoint_left.mp hDisj_pm_Bin hy_pm (hR hy_f))
      let z_u : Fin M₁.n → ℝ := ι_raw (Pi.single (emb_out u) 1)
      have hzu_carr : z_u ∈ M₁.carrier := by
        rw [← hImg_raw]
        obtain ⟨q_r, hq_r, hu_qr⟩ := hCore_raw.2.2.2.1 (emb_out u)
        exact ⟨Pi.single (emb_out u) 1, ⟨q_r, hq_r,
          fun i => by by_cases hi : i = emb_out u <;> simp [hi],
          by simp,
          fun i hi => by
            have hne : i ≠ emb_out u := fun h => hi (h ▸ hu_qr)
            simp [Pi.single_apply, hne]⟩, rfl⟩
      rcases hzu_carr with ⟨t_M1, _, hzu_t⟩
      rcases hw_out_mem with ⟨q_o, _, hw_qo⟩
      have hy_expand : y = ∑ u' : Fin M_out.n, w_out u' • ι_raw (Pi.single (emb_out u') 1) := by
        dsimp [y, pbtcPushLinear]
        rw [map_sum]; simp [map_smul]
      have hz_all_nn : ∀ u' : Fin M_out.n, ∀ j : Fin M₁.n,
          0 ≤ ι_raw (Pi.single (emb_out u') 1) j := by
        intro u' j
        have hc : ι_raw (Pi.single (emb_out u') 1) ∈ M₁.carrier := by
          rw [← hImg_raw]
          obtain ⟨q_r, hq_r, hu_qr⟩ := hCore_raw.2.2.2.1 (emb_out u')
          exact ⟨Pi.single (emb_out u') 1, ⟨q_r, hq_r,
            fun i => by by_cases hi : i = emb_out u' <;> simp [hi],
            by simp,
            fun i hi => by
              have hne : i ≠ emb_out u' := fun h => hi (h ▸ hu_qr)
              simp [Pi.single_apply, hne]⟩, rfl⟩
        rcases hc with ⟨_, _, hct⟩; exact hct.1 j
      have hzu_in_f : z_u ∈ zhSimplexCarrier M₁.n f := by
        refine ⟨hzu_t.1, hzu_t.2.1, ?_⟩
        intro j hj
        have hyj : y j = 0 := hy_f.2.2 j hj
        rw [hy_expand] at hyj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hyj
        have hTerm0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun u' _ => mul_nonneg (hw_qo.1 u') (hz_all_nn u' j))).mp hyj u (Finset.mem_univ u)
        rcases mul_eq_zero.mp hTerm0 with hw0 | hz0
        · linarith
        · exact hz0
      left
      refine ⟨u, hv_eq, ?_⟩
      rw [hv_eq, hExtVert_cast u]
      exact ⟨z_u, hf_in_pm hzu_in_f, by dsimp [ι_out, z_u]; rw [hPush_single]⟩
    · simp only [S_mid₁, Set.mem_iUnion] at hw_s
      rcases hw_s with ⟨i, hwi⟩
      have hmem : v ∈ (Finset.univ.erase i).image v_r2₁ := by
        by_contra hni
        have := hwi.2.2 v hni
        linarith
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨k, _, rfl⟩
      exact Or.inr ⟨k, rfl⟩

  
  let proj_raw : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin K_raw.n → ℝ) :=
    Fintype.linearCombination ℝ (fun v =>
      if h0 : v.val < M_out.n then Pi.single (emb_out ⟨v.val, h0⟩) (1 : ℝ) else 0)
  let sumLin : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∑ j : Fin M₁_ext.n, w j
      map_add' := fun x y => by simp [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] }
  let L_collar : Fin M₁_ext.n → ((Fin M₁_ext.n → ℝ) →ₗ[ℝ] R3) := fun v =>
    (π_t0.comp ι₁_ext) - sumLin.smulRight (π_t0 (extVertImg v))
  let L_star : Fin M₁_ext.n → ((Fin M₁_ext.n → ℝ) →ₗ[ℝ] R3) := fun v =>
    if h0 : v.val < M_out.n then
      if (⟨v.val, h0⟩ : Fin M_out.n) ∉ V_mid then
        (L_raw (emb_out ⟨v.val, h0⟩)).comp proj_raw
      else
        L_collar v
    else if v.val < M_out.n + 8 then
      L_collar v
    else
      L_vr2 ⟨v.val - (M_out.n + 8), by have := hExt_n v; omega⟩

  have hProjRaw_single : ∀ u : Fin M_out.n,
      proj_raw (Pi.single (Fin.castAdd 12 u) 1) = Pi.single (emb_out u) 1 := by
    intro u
    change ∑ x : Fin M₁_ext.n, (Pi.single (Fin.castAdd 12 u) (1 : ℝ) : Fin M₁_ext.n → ℝ) x •
      (if h0 : x.val < M_out.n then
        (Pi.single (emb_out ⟨x.val, h0⟩) (1 : ℝ) : Fin K_raw.n → ℝ) else 0) = _
    rw [Finset.sum_eq_single (Fin.castAdd 12 u)]
    · simp [u.isLt]
    · intro x _ hne; simp [Pi.single_apply, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))

  have hProjRaw_push : ∀ w₀ : Fin M_out.n → ℝ,
      proj_raw (pbtcPushLinear (Fin.castAdd 12) w₀) = pbtcPushLinear emb_out w₀ := by
    intro w₀
    change proj_raw (∑ u : Fin M_out.n, w₀ u • Pi.single (Fin.castAdd 12 u) 1) = _
    rw [map_sum]
    change _ = ∑ u : Fin M_out.n, w₀ u • Pi.single (emb_out u) 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [map_smul, hProjRaw_single u]

  have hL_star_sys : IsOMFGLinearStarSys M₁_ext isBdryV B_set L_star := by
    refine ⟨hBset_sub_carr, hBset_supp_isBdryV, ?_⟩
    intro v
    by_cases h0 : v.val < M_out.n
    · let u : Fin M_out.n := ⟨v.val, h0⟩
      have hv_eq : v = Fin.castAdd 12 u := Fin.ext rfl
      by_cases hu_mid : u ∉ V_mid
      · 
        have hL_eq : L_star v = (L_raw (emb_out u)).comp proj_raw := by
          dsimp only [L_star]; rw [dif_pos h0, if_pos hu_mid]
        rw [hL_eq]
        have hStar_eq_out : M₁_ext.closedStar v =
            pbtcPushLinear (Fin.castAdd 12) '' M_out.closedStar u := by
          ext w
          constructor
          · rintro ⟨t, ht, hvt, hwt⟩
            simp only [M₁_ext, List.mem_append, List.mem_map] at ht
            rcases ht with ⟨q, hq, rfl⟩ | htg
            · rw [hLiftTet_finset q, hv_eq, Finset.mem_image] at hvt
              rcases hvt with ⟨u', hu', hu'_eq⟩
              have hu_in_q : u ∈ zhTetFinset q := hCastAdd_inj hu'_eq ▸ hu'
              rw [hLiftTet_finset q, ← hPush_simp_img (Fin.castAdd 12) hCastAdd_inj] at hwt
              rcases hwt with ⟨w₀, hw₀, rfl⟩
              exact ⟨w₀, ⟨q, hq, hu_in_q, hw₀⟩, rfl⟩
            · exfalso
              rcases hGraft_cast t htg with hNo | ⟨i, τ, hτ, hSub⟩
              · exact hNo u (hv_eq ▸ hvt)
              · exact hu_mid ((hSeamSpec.2.2.2.1 i).2.2.1 τ hτ |>.2.1 (hSub u (hv_eq ▸ hvt)))
          · rintro ⟨w₀, ⟨q, hq, huq, hw₀⟩, rfl⟩
            refine ⟨liftOutTet q, List.mem_append_left _ (List.mem_map_of_mem hq), ?_, ?_⟩
            · rw [hLiftTet_finset q, hv_eq]
              exact Finset.mem_image_of_mem _ huq
            · rw [hLiftTet_finset q, ← hPush_simp_img (Fin.castAdd 12) hCastAdd_inj]
              exact ⟨w₀, hw₀, rfl⟩
        have hProj_star_img : proj_raw '' M₁_ext.closedStar v = K_raw.closedStar (emb_out u) := by
          rw [hStar_eq_out, ← Set.image_comp]
          have hComp : proj_raw ∘ pbtcPushLinear (Fin.castAdd 12) = pbtcPushLinear emb_out := by
            funext w₀; exact hProjRaw_push w₀
          rw [hComp, hOut_star_pres u hu_mid]
        have hProj_star_inj : Set.InjOn proj_raw (M₁_ext.closedStar v) := by
          rw [hStar_eq_out]
          rintro _ ⟨w₁, _, rfl⟩ _ ⟨w₂, _, rfl⟩ hEq
          rw [hProjRaw_push w₁, hProjRaw_push w₂] at hEq
          rw [hPush_inj emb_out hInj_emb_out hEq]
        obtain ⟨hLraw_0, hLraw_inj, hLraw_int, hLraw_bdry⟩ := hStar_raw (emb_out u)
        let z_u : Fin M₁.n → ℝ := ι_raw (Pi.single (emb_out u) 1)
        have hzu_carr : z_u ∈ M₁.carrier := by
          rw [← hImg_raw]
          obtain ⟨q_r, hq_r, hu_qr⟩ := hCore_raw.2.2.2.1 (emb_out u)
          exact ⟨Pi.single (emb_out u) 1, ⟨q_r, hq_r,
            fun i => by by_cases hi : i = emb_out u <;> simp [hi],
            by simp,
            fun i hi => by
              have hne : i ≠ emb_out u := fun h => hi (h ▸ hu_qr)
              simp [Pi.single_apply, hne]⟩, rfl⟩
        have hOut_not_Bin : ∀ w₀ ∈ M_out.carrier,
            ι_raw (pbtcPushLinear emb_out w₀) ∉ B_in₁ := by
          intro w₀ hw₀ hBin
          have hι_mem : ι_out w₀ ∈ ι_out '' M_out.carrier := ⟨w₀, hw₀, rfl⟩
          rw [hImg_out] at hι_mem
          apply hι_mem.2
          have h1 : ι_out w₀ ∈ ι₁ '' B_in₁ := ⟨_, hBin, rfl⟩
          rw [hImg_Bin1] at h1
          rcases h1 with ⟨x, hx, hEqX⟩
          refine ⟨x, ?_, hEqX⟩
          exact hClosedSubOpenHom (by norm_num) (by linarith) (by linarith) hx.1
        have hu_mem_out : Pi.single u (1 : ℝ) ∈ M_out.carrier := by
          obtain ⟨q, hq, huq⟩ := hCore_out.2.2.2.1 u
          exact ⟨q, hq,
            fun i => by by_cases hi : i = u <;> simp [hi],
            by simp,
            fun i hi => by
              have hne : i ≠ u := fun h => hi (h ▸ huq)
              simp [Pi.single_apply, hne]⟩
        have hPushEmb_single : pbtcPushLinear emb_out (Pi.single u 1) = Pi.single (emb_out u) 1 :=
          hPush_single emb_out u
        have hzu_not_Bin : z_u ∉ B_in₁ := by
          have := hOut_not_Bin (Pi.single u 1) hu_mem_out
          rwa [hPushEmb_single] at this
        have hisBdry_iff : isBdryV v ↔ z_u ∈ M₁.bdryCarrier := by
          constructor
          · rintro (⟨u', hu'_eq, hImg⟩ | ⟨k, hk_eq⟩)
            · have hu'_u : u' = u := hCastAdd_inj (hu'_eq.symm.trans hv_eq)
              subst hu'_u
              rw [hv_eq, hExtVert_cast u] at hImg
              have hι_eq : ι_out (Pi.single u 1) = ι₁ z_u := by
                dsimp [ι_out, z_u]; rw [hPushEmb_single]
              rw [hι_eq] at hImg
              rcases hImg with ⟨y', hy', hEqY⟩
              have hy'_carr : y' ∈ M₁.carrier := by
                rcases hy' with hm | hp
                · exact hTm_sub_M1 hm
                · exact hTp_sub_M1 hp
              rw [← hInj_ι1 hy'_carr hzu_carr hEqY, hBdry_M1]
              exact Or.inl hy'
            · have h1 : v.val < M_out.n := h0
              have h2 : M_out.n + 8 ≤ (v_r2₁ k).val := by dsimp [v_r2₁, omfgVr2Vert]; omega
              rw [hk_eq] at h1; omega
          · intro hz_bdry
            rw [hBdry_M1] at hz_bdry
            have hz_pm : z_u ∈ T_minus ∪ T_plus := hz_bdry.resolve_right hzu_not_Bin
            left
            refine ⟨u, hv_eq, ?_⟩
            rw [hv_eq, hExtVert_cast u]
            have hι_eq : ι_out (Pi.single u 1) = ι₁ z_u := by
              dsimp [ι_out, z_u]; rw [hPushEmb_single]
            rw [hι_eq]
            exact ⟨z_u, hz_pm, rfl⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [LinearMap.comp_apply, hv_eq, hProjRaw_single u, hLraw_0]
        · intro w₁ hw₁ w₂ hw₂ hEq
          exact hProj_star_inj hw₁ hw₂
            (hLraw_inj (hProj_star_img ▸ Set.mem_image_of_mem _ hw₁)
              (hProj_star_img ▸ Set.mem_image_of_mem _ hw₂) hEq)
        · intro hnotB
          have hzn : z_u ∉ M₁.bdryCarrier := fun h => hnotB (hisBdry_iff.mpr h)
          obtain ⟨r, hr, hBall⟩ := hLraw_int hzn
          refine ⟨r, hr, ?_⟩
          rw [LinearMap.coe_comp, Set.image_comp, hProj_star_img]
          exact hBall
        · intro hisB
          have hzb : z_u ∈ M₁.bdryCarrier := hisBdry_iff.mp hisB
          obtain ⟨hW_iff, r, hr, hHalfBall⟩ := hLraw_bdry hzb
          refine ⟨?_, r, hr, ?_⟩
          · intro w hw
            have hw_raw : proj_raw w ∈ K_raw.closedStar (emb_out u) :=
              hProj_star_img ▸ Set.mem_image_of_mem _ hw
            obtain ⟨hnn, hZero_iff⟩ := hW_iff (proj_raw w) hw_raw
            refine ⟨hnn, ?_⟩
            rw [LinearMap.comp_apply, hZero_iff]
            have hw' := hw
            rw [hStar_eq_out] at hw'
            rcases hw' with ⟨w₀, hw₀_star, rfl⟩
            have hw₀_carr : w₀ ∈ M_out.carrier := by
              rcases hw₀_star with ⟨q, hq, _, hwq⟩; exact ⟨q, hq, hwq⟩
            rw [hProjRaw_push w₀]
            have hNotBin := hOut_not_Bin w₀ hw₀_carr
            have hNotSmid : pbtcPushLinear (Fin.castAdd 12) w₀ ∉ S_mid₁ := by
              intro hs
              have hz_r2 := hSmid_img_r2 ⟨_, hs, rfl⟩
              rw [hι1ext_push_out w₀] at hz_r2
              have hz_out : ι_out w₀ ∈ ι_out '' M_out.carrier := ⟨w₀, hw₀_carr, rfl⟩
              rw [hImg_out] at hz_out
              apply hz_out.2
              rcases hz_r2 with ⟨x, hx, hEqX⟩
              exact ⟨x, hClosedSubOpenHom (by linarith) (hr₂_lt_r₃.trans hr₃_lt_mid) (by linarith) hx, hEqX⟩
            have hy_carr : ι_raw (pbtcPushLinear emb_out w₀) ∈ M₁.carrier := by
              rw [← hImg_raw]
              have hmr : pbtcPushLinear emb_out w₀ ∈ K_raw.closedStar (emb_out u) := by
                rw [← hOut_star_pres u hu_mid]; exact ⟨w₀, hw₀_star, rfl⟩
              rcases hmr with ⟨q_r, hq_r, _, hw_qr⟩
              exact ⟨pbtcPushLinear emb_out w₀, ⟨q_r, hq_r, hw_qr⟩, rfl⟩
            constructor
            · intro hInBdry
              rw [hBdry_M1] at hInBdry
              rcases hInBdry.resolve_right hNotBin with hm | hp
              · left; left
                refine ⟨hExtCarr_union ▸ Or.inl ⟨w₀, hw₀_carr, rfl⟩, ?_⟩
                rw [hι1ext_push_out w₀]; exact ⟨_, hm, rfl⟩
              · left; right
                refine ⟨hExtCarr_union ▸ Or.inl ⟨w₀, hw₀_carr, rfl⟩, ?_⟩
                rw [hι1ext_push_out w₀]; exact ⟨_, hp, rfl⟩
            · intro hInBset
              rw [hBdry_M1]; left
              rcases hInBset.resolve_right hNotSmid with hm | hp
              · left
                have hι_m := hm.2
                rw [hι1ext_push_out w₀] at hι_m
                rcases hι_m with ⟨y', hy', hEqY⟩
                rwa [← hInj_ι1 (hTm_sub_M1 hy') hy_carr hEqY]
              · right
                have hι_p := hp.2
                rw [hι1ext_push_out w₀] at hι_p
                rcases hι_p with ⟨y', hy', hEqY⟩
                rwa [← hInj_ι1 (hTp_sub_M1 hy') hy_carr hEqY]
          · rw [LinearMap.coe_comp, Set.image_comp, hProj_star_img]
            exact hHalfBall
      · 
        push_neg at hu_mid
        have hL_eq : L_star v = L_collar v := by
          dsimp only [L_star]; rw [dif_pos h0, if_neg (not_not.mpr hu_mid)]
        rw [hL_eq]
        let pos_v : R3 := π_t0 (extVertImg v)
        have hExtV_eq : extVertImg v = zhStdTetEmbed W₁₁.n t₀ pos_v := by
          dsimp [pos_v]
          rw [hv_eq, hExtVert_Vmid u hu_mid, hReadout_emb t₀ hCard_t0]
        have hPos_in_collar : pos_v ∈ wtOpenHomTet α_gap \ wtClosedHomTet r₂ := by
          have hpos_eq : pos_v = pos_V u := by
            dsimp [pos_v, pos_V]; rw [hv_eq, hExtVert_cast u]
          rw [hpos_eq]
          have hbdry := hSeamSpec.2.1 u hu_mid
          refine ⟨hClosedSubOpenHom (by linarith) hmid_lt_gap (by linarith) hbdry.1, ?_⟩
          intro hr2
          exact hbdry.2 (hClosedSubOpenHom (by linarith) (hr₂_lt_r₃.trans hr₃_lt_mid) (by linarith) hr2)
        have hNotBdry : ¬ isBdryV v := by
          rintro (⟨_, _, hImg⟩ | ⟨k, hk_eq⟩)
          · apply Set.disjoint_left.mp hDisj_Tpm_gap hImg
            rw [hExtV_eq]
            exact ⟨pos_v, hOpenSubClosedHom (by linarith) le_rfl (by linarith) hPos_in_collar.1, rfl⟩
          · have h1 : v.val < M_out.n := h0
            have h2 : M_out.n + 8 ≤ (v_r2₁ k).val := by dsimp [v_r2₁, omfgVr2Vert]; omega
            rw [hk_eq] at h1; omega
        have hStar_emb : ∀ w ∈ M₁_ext.closedStar v,
            ι₁_ext w = zhStdTetEmbed W₁₁.n t₀ (π_t0 (ι₁_ext w)) ∧
            ∑ j : Fin M₁_ext.n, w j = 1 := by
          rintro w ⟨t, ht, hvt, hwt⟩
          refine ⟨?_, hwt.2.1⟩
          simp only [M₁_ext, List.mem_append, List.mem_map] at ht
          rcases ht with ⟨q, hq, rfl⟩ | htg
          · rw [hLiftTet_finset q, hv_eq, Finset.mem_image] at hvt
            rcases hvt with ⟨u', hu', hu'_eq⟩
            have hu_in_q : u ∈ zhTetFinset q := hCastAdd_inj hu'_eq ▸ hu'
            have hu_cl_rmid : ι_out (Pi.single u 1) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid := by
              rcases (hVmid_iff u).mp hu_mid with ⟨y, hy, hy_eq⟩
              exact ⟨y, hy.1, hy_eq⟩
            obtain ⟨hAllGap, _⟩ := hOut_near_det q hq ⟨u, hu_in_q, hu_cl_rmid⟩
            have hVertT0 : ∀ x ∈ zhTetFinset (liftOutTet q),
                extVertImg x ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
              intro x hx
              rw [hLiftTet_finset q, Finset.mem_image] at hx
              rcases hx with ⟨u', hu', rfl⟩
              rw [hExtVert_cast u']
              rcases hAllGap u' hu' with ⟨y, hy_op, hy_eq⟩
              rw [← hy_eq]
              exact hEmb_mem_simp t₀ hCard_t0 y
                (hHomSubStd (by linarith) (by linarith)
                  (hOpenSubClosedHom (by linarith) le_rfl (by linarith) hy_op))
            have hw_t0 : ι₁_ext w ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
              have hExpand : ι₁_ext w = ∑ x : Fin M₁_ext.n, w x • extVertImg x := by
                simp [ι₁_ext, Fintype.linearCombination_apply]
              rw [hExpand]
              refine ⟨fun k => ?_, ?_, fun k hk => ?_⟩
              · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                refine Finset.sum_nonneg (fun x _ => ?_)
                by_cases hx : x ∈ zhTetFinset (liftOutTet q)
                · exact mul_nonneg (hwt.1 x) ((hVertT0 x hx).1 k)
                · rw [hwt.2.2 x hx, zero_mul]
              · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                rw [Finset.sum_comm]
                have hTerm : ∀ x : Fin M₁_ext.n,
                    w x * ∑ k : Fin W₁₁.n, extVertImg x k = w x := by
                  intro x
                  by_cases hx : x ∈ zhTetFinset (liftOutTet q)
                  · rw [(hVertT0 x hx).2.1, mul_one]
                  · rw [hwt.2.2 x hx, zero_mul]
                simp_rw [← Finset.mul_sum, hTerm]
                exact hwt.2.1
              · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                refine Finset.sum_eq_zero (fun x _ => ?_)
                by_cases hx : x ∈ zhTetFinset (liftOutTet q)
                · rw [(hVertT0 x hx).2.2 k hk, mul_zero]
                · rw [hwt.2.2 x hx, zero_mul]
            exact (hSimp_eq_emb t₀ hCard_t0 _ hw_t0).1
          · have hw_gr : w ∈ graftCarrier := ⟨t, htg, hwt⟩
            rw [hι1ext_graft_eq w hw_gr, hReadout_emb t₀ hCard_t0]
        refine ⟨?_, ?_, ?_, fun hb => False.elim (hNotBdry hb)⟩
        · dsimp [L_collar, sumLin, pos_v]
          simp [hι1ext_single]
        · intro w₁ hw₁ w₂ hw₂ hEq
          obtain ⟨hemb₁, hsum₁⟩ := hStar_emb w₁ hw₁
          obtain ⟨hemb₂, hsum₂⟩ := hStar_emb w₂ hw₂
          have hπ_eq : π_t0 (ι₁_ext w₁) = π_t0 (ι₁_ext w₂) := by
            have h1 : L_collar v w₁ = π_t0 (ι₁_ext w₁) - pos_v := by
              dsimp [L_collar, sumLin]; rw [hsum₁, one_smul]
            have h2 : L_collar v w₂ = π_t0 (ι₁_ext w₂) - pos_v := by
              dsimp [L_collar, sumLin]; rw [hsum₂, one_smul]
            rw [h1, h2] at hEq
            exact sub_left_inj.mp hEq
          have hι_eq : ι₁_ext w₁ = ι₁_ext w₂ := by rw [hemb₁, hemb₂, hπ_eq]
          exact hInj_ι1ext (by rcases hw₁ with ⟨t, ht, _, hwt⟩; exact ⟨t, ht, hwt⟩)
            (by rcases hw₂ with ⟨t, ht, _, hwt⟩; exact ⟨t, ht, hwt⟩) hι_eq
        · intro _
          let nonTets := (M₁_ext.tets.filter (fun t => decide (v ∉ zhTetFinset t))).toFinset
          let K_non_W : Set (Fin W₁₁.n → ℝ) :=
            ⋃ t ∈ nonTets, ι₁_ext '' zhSimplexCarrier M₁_ext.n (zhTetFinset t)
          have hComp_Knon : IsCompact K_non_W := by
            refine nonTets.isCompact_biUnion (fun t _ => ?_)
            exact (hComp_simp M₁_ext.n (zhTetFinset t)).image ι₁_ext.continuous_of_finiteDimensional
          let U_v : Set R3 :=
            (wtOpenHomTet α_gap \ wtClosedHomTet r₂) \ ((zhStdTetEmbed W₁₁.n t₀) ⁻¹' K_non_W)
          have hOpen_Uv : IsOpen U_v :=
            ((hOpen_wtOpenHom (by linarith) (by linarith)).sdiff
              (hClosed_wtClosedHom (by linarith) (by linarith))).sdiff
              (hComp_Knon.isClosed.preimage hCont_tetEmb)
          have hPos_in_Uv : pos_v ∈ U_v := by
            refine ⟨hPos_in_collar, ?_⟩
            intro hmem
            change zhStdTetEmbed W₁₁.n t₀ pos_v ∈ K_non_W at hmem
            rw [← hExtV_eq, ← hι1ext_single v] at hmem
            simp only [K_non_W, Set.mem_iUnion] at hmem
            rcases hmem with ⟨t, ht_non, w', hw'_t, hEqW⟩
            have ht_in : t ∈ M₁_ext.tets :=
              (List.mem_filter.mp (List.mem_toFinset.mp ht_non)).1
            have hv_not_t : v ∉ zhTetFinset t :=
              of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp ht_non)).2
            obtain ⟨t_v, ht_v, hvt_v⟩ := hExt_vert_cov v
            have hv_carr : Pi.single v (1 : ℝ) ∈ M₁_ext.carrier :=
              ⟨t_v, ht_v, fun i => by by_cases hi : i = v <;> simp [hi], by simp,
                fun i hi => by
                  have hne : i ≠ v := fun h => hi (h ▸ hvt_v)
                  simp [Pi.single_apply, hne]⟩
            have hEqFn : w' = Pi.single v (1 : ℝ) :=
              hInj_ι1ext ⟨t, ht_in, hw'_t⟩ hv_carr hEqW
            have h1 : w' v = 1 := by rw [hEqFn]; simp
            have h0' : w' v = 0 := hw'_t.2.2 v hv_not_t
            linarith
          obtain ⟨r, hr, hBall_Uv⟩ := Metric.isOpen_iff.mp hOpen_Uv pos_v hPos_in_Uv
          refine ⟨r, hr, ?_⟩
          intro d hd
          let y : R3 := d + pos_v
          have hy_ball : y ∈ Metric.ball pos_v r := by
            rw [Metric.mem_ball, dist_eq_norm] at hd ⊢
            simpa [y] using hd
          have hy_Uv : y ∈ U_v := hBall_Uv hy_ball
          have hy_in_ext : zhStdTetEmbed W₁₁.n t₀ y ∈ ι₁_ext '' M₁_ext.carrier := by
            rw [hImg_M1ext]
            refine ⟨hCollar_in_M1 ⟨y, ⟨hOpenSubClosedHom (by linarith) le_rfl (by linarith) hy_Uv.1.1,
              fun hy14 => hy_Uv.1.2 (hOpenSubClosedHom (by norm_num) (by linarith) (by linarith) hy14)⟩,
              rfl⟩, ?_⟩
            rintro ⟨y', hy'_r2, hEqEmb⟩
            exact hy_Uv.1.2 (hInj_tetEmb hEqEmb ▸
              hOpenSubClosedHom (by linarith) le_rfl (by linarith) hy'_r2)
          rcases hy_in_ext with ⟨w, ⟨t, ht, hwt⟩, hw_eq_y⟩
          have hv_in_t : v ∈ zhTetFinset t := by
            by_contra hv_not
            apply hy_Uv.2
            change zhStdTetEmbed W₁₁.n t₀ y ∈ K_non_W
            rw [← hw_eq_y]
            refine Set.mem_iUnion₂.mpr ⟨t, List.mem_toFinset.mpr
              (List.mem_filter.mpr ⟨ht, decide_eq_true hv_not⟩), ⟨w, hwt, rfl⟩⟩
          refine ⟨w, ⟨t, ht, hv_in_t, hwt⟩, ?_⟩
          dsimp [L_collar, sumLin, pos_v]
          rw [hw_eq_y, hReadout_emb t₀ hCard_t0 y, hwt.2.1, one_smul]
          dsimp [y]; abel
    · by_cases h8 : v.val < M_out.n + 8
      · 
        have hL_eq : L_star v = L_collar v := by
          dsimp only [L_star]; rw [dif_neg h0, if_pos h8]
        rw [hL_eq]
        let pos_v : R3 := π_t0 (extVertImg v)
        have hExt_v_raw : extVertImg v = zhStdTetEmbed W₁₁.n t₀ (pos_G v) := by
          dsimp only [extVertImg]; rw [dif_neg h0]
        have hPos_eq_G : pos_v = pos_G v := by
          dsimp [pos_v, π_t0]; rw [hExt_v_raw, hReadout_emb t₀ hCard_t0]
        have hExtV_eq : extVertImg v = zhStdTetEmbed W₁₁.n t₀ pos_v := by
          rw [hPos_eq_G, hExt_v_raw]
        have hPos_in_collar : pos_v ∈ wtOpenHomTet α_gap \ wtClosedHomTet r₂ := by
          rw [hPos_eq_G]
          have hv_nat : v = Fin.natAdd M_out.n ⟨v.val - M_out.n, by have := hExt_n v; omega⟩ := by
            ext; simp [Fin.natAdd]; omega
          refine ⟨?_, ?_⟩
          · rw [hv_nat]
            exact (hOpenSubClosedHom (by linarith) le_rfl (by linarith) (hPosG_natAdd_open_rmid _) |>
              hClosedSubOpenHom (by linarith) hmid_lt_gap (by linarith))
          · intro hr2
            have hr2_bary := (hClosedHom_bary (by linarith) (by linarith) (pos_G v)).mp hr2
            by_cases h4 : v.val < M_out.n + 4
            · let i : Fin 4 := ⟨v.val - M_out.n, by omega⟩
              have hEq : pos_G v = omfgFrustCent r₃ r_mid i := by
                dsimp only [pos_G, omfgGraftPos]; rw [dif_neg h0, dif_pos h4]
              have hi_le := hr2_bary i
              rw [hEq, hCent_bary, if_pos rfl] at hi_le
              linarith
            · let k : Fin 4 := ⟨v.val - (M_out.n + 4), by omega⟩
              have hEq : pos_G v = wtHomTetVert r₃ k := by
                dsimp only [pos_G, omfgGraftPos]; rw [dif_neg h0, dif_neg h4, dif_pos h8]
              let m_oth : Fin 4 := if k = 0 then 1 else 0
              have hm_ne : m_oth ≠ k := by
                by_cases hk0 : k = 0
                · dsimp [m_oth]; rw [hk0]; decide
                · dsimp [m_oth]; rw [if_neg hk0]; exact Ne.symm hk0
              have hm_le := hr2_bary m_oth
              rw [hEq, hHomVert_bary, if_neg hm_ne, add_zero] at hm_le
              linarith
        have hNotBdry : ¬ isBdryV v := by
          rintro (⟨u', hu'_eq, _⟩ | ⟨k, hk_eq⟩)
          · have : v.val < M_out.n := by rw [hu'_eq]; exact u'.isLt
            exact h0 this
          · have : M_out.n + 8 ≤ v.val := by rw [hk_eq]; dsimp [v_r2₁, omfgVr2Vert]; omega
            omega
        have hStar_emb : ∀ w ∈ M₁_ext.closedStar v,
            ι₁_ext w = zhStdTetEmbed W₁₁.n t₀ (π_t0 (ι₁_ext w)) ∧
            ∑ j : Fin M₁_ext.n, w j = 1 := by
          rintro w ⟨t, ht, hvt, hwt⟩
          refine ⟨?_, hwt.2.1⟩
          simp only [M₁_ext, List.mem_append, List.mem_map] at ht
          rcases ht with ⟨q, _, rfl⟩ | htg
          · rw [hLiftTet_finset q, Finset.mem_image] at hvt
            rcases hvt with ⟨u', _, hu'_eq⟩
            have : v.val < M_out.n := by rw [← hu'_eq]; exact u'.isLt
            exact False.elim (h0 this)
          · have hw_gr : w ∈ graftCarrier := ⟨t, htg, hwt⟩
            rw [hι1ext_graft_eq w hw_gr, hReadout_emb t₀ hCard_t0]
        refine ⟨?_, ?_, ?_, fun hb => False.elim (hNotBdry hb)⟩
        · dsimp [L_collar, sumLin, pos_v]
          simp [hι1ext_single]
        · intro w₁ hw₁ w₂ hw₂ hEq
          obtain ⟨hemb₁, hsum₁⟩ := hStar_emb w₁ hw₁
          obtain ⟨hemb₂, hsum₂⟩ := hStar_emb w₂ hw₂
          have hπ_eq : π_t0 (ι₁_ext w₁) = π_t0 (ι₁_ext w₂) := by
            have h1 : L_collar v w₁ = π_t0 (ι₁_ext w₁) - pos_v := by
              dsimp [L_collar, sumLin]; rw [hsum₁, one_smul]
            have h2 : L_collar v w₂ = π_t0 (ι₁_ext w₂) - pos_v := by
              dsimp [L_collar, sumLin]; rw [hsum₂, one_smul]
            rw [h1, h2] at hEq
            exact sub_left_inj.mp hEq
          have hι_eq : ι₁_ext w₁ = ι₁_ext w₂ := by rw [hemb₁, hemb₂, hπ_eq]
          exact hInj_ι1ext (by rcases hw₁ with ⟨t, ht, _, hwt⟩; exact ⟨t, ht, hwt⟩)
            (by rcases hw₂ with ⟨t, ht, _, hwt⟩; exact ⟨t, ht, hwt⟩) hι_eq
        · intro _
          let nonTets := (M₁_ext.tets.filter (fun t => decide (v ∉ zhTetFinset t))).toFinset
          let K_non_W : Set (Fin W₁₁.n → ℝ) :=
            ⋃ t ∈ nonTets, ι₁_ext '' zhSimplexCarrier M₁_ext.n (zhTetFinset t)
          have hComp_Knon : IsCompact K_non_W := by
            refine nonTets.isCompact_biUnion (fun t _ => ?_)
            exact (hComp_simp M₁_ext.n (zhTetFinset t)).image ι₁_ext.continuous_of_finiteDimensional
          let U_v : Set R3 :=
            (wtOpenHomTet α_gap \ wtClosedHomTet r₂) \ ((zhStdTetEmbed W₁₁.n t₀) ⁻¹' K_non_W)
          have hOpen_Uv : IsOpen U_v :=
            ((hOpen_wtOpenHom (by linarith) (by linarith)).sdiff
              (hClosed_wtClosedHom (by linarith) (by linarith))).sdiff
              (hComp_Knon.isClosed.preimage hCont_tetEmb)
          have hPos_in_Uv : pos_v ∈ U_v := by
            refine ⟨hPos_in_collar, ?_⟩
            intro hmem
            change zhStdTetEmbed W₁₁.n t₀ pos_v ∈ K_non_W at hmem
            rw [← hExtV_eq, ← hι1ext_single v] at hmem
            simp only [K_non_W, Set.mem_iUnion] at hmem
            rcases hmem with ⟨t, ht_non, w', hw'_t, hEqW⟩
            have ht_in : t ∈ M₁_ext.tets :=
              (List.mem_filter.mp (List.mem_toFinset.mp ht_non)).1
            have hv_not_t : v ∉ zhTetFinset t :=
              of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp ht_non)).2
            obtain ⟨t_v, ht_v, hvt_v⟩ := hExt_vert_cov v
            have hv_carr : Pi.single v (1 : ℝ) ∈ M₁_ext.carrier :=
              ⟨t_v, ht_v, fun i => by by_cases hi : i = v <;> simp [hi], by simp,
                fun i hi => by
                  have hne : i ≠ v := fun h => hi (h ▸ hvt_v)
                  simp [Pi.single_apply, hne]⟩
            have hEqFn : w' = Pi.single v (1 : ℝ) :=
              hInj_ι1ext ⟨t, ht_in, hw'_t⟩ hv_carr hEqW
            have h1 : w' v = 1 := by rw [hEqFn]; simp
            have h0' : w' v = 0 := hw'_t.2.2 v hv_not_t
            linarith
          obtain ⟨r, hr, hBall_Uv⟩ := Metric.isOpen_iff.mp hOpen_Uv pos_v hPos_in_Uv
          refine ⟨r, hr, ?_⟩
          intro d hd
          let y : R3 := d + pos_v
          have hy_ball : y ∈ Metric.ball pos_v r := by
            rw [Metric.mem_ball, dist_eq_norm] at hd ⊢
            simpa [y] using hd
          have hy_Uv : y ∈ U_v := hBall_Uv hy_ball
          have hy_in_ext : zhStdTetEmbed W₁₁.n t₀ y ∈ ι₁_ext '' M₁_ext.carrier := by
            rw [hImg_M1ext]
            refine ⟨hCollar_in_M1 ⟨y, ⟨hOpenSubClosedHom (by linarith) le_rfl (by linarith) hy_Uv.1.1,
              fun hy14 => hy_Uv.1.2 (hOpenSubClosedHom (by norm_num) (by linarith) (by linarith) hy14)⟩,
              rfl⟩, ?_⟩
            rintro ⟨y', hy'_r2, hEqEmb⟩
            exact hy_Uv.1.2 (hInj_tetEmb hEqEmb ▸
              hOpenSubClosedHom (by linarith) le_rfl (by linarith) hy'_r2)
          rcases hy_in_ext with ⟨w, ⟨t, ht, hwt⟩, hw_eq_y⟩
          have hv_in_t : v ∈ zhTetFinset t := by
            by_contra hv_not
            apply hy_Uv.2
            change zhStdTetEmbed W₁₁.n t₀ y ∈ K_non_W
            rw [← hw_eq_y]
            refine Set.mem_iUnion₂.mpr ⟨t, List.mem_toFinset.mpr
              (List.mem_filter.mpr ⟨ht, decide_eq_true hv_not⟩), ⟨w, hwt, rfl⟩⟩
          refine ⟨w, ⟨t, ht, hv_in_t, hwt⟩, ?_⟩
          dsimp [L_collar, sumLin, pos_v]
          rw [hw_eq_y, hReadout_emb t₀ hCard_t0 y, hwt.2.1, one_smul]
          dsimp [y]; abel
      · 
        let k : Fin 4 := ⟨v.val - (M_out.n + 8), by have := hExt_n v; omega⟩
        have hv_eq : v = v_r2₁ k := by ext; dsimp [v_r2₁, omfgVr2Vert, k]; omega
        have hL_eq : L_star v = L_vr2 k := by
          dsimp only [L_star]; rw [dif_neg h0, if_neg h8]
        rw [hL_eq, hv_eq]
        obtain ⟨hLk_0, hLk_inj, hLk_z, hLk_ball⟩ := hL_vr2_spec k
        have hisB : isBdryV (v_r2₁ k) := Or.inr ⟨k, rfl⟩
        refine ⟨hLk_0, hLk_inj, fun hnot => False.elim (hnot hisB), fun _ => ⟨?_, 1 / 4, by norm_num, hLk_ball⟩⟩
        intro w hw
        obtain ⟨hnn, hZero_iff⟩ := hLk_z w hw
        refine ⟨hnn, hZero_iff.trans ?_⟩
        constructor
        · exact Or.inr
        · intro hB
          rcases hB with hw_mp | hw_s
          · exfalso
            have hw_pm : ι₁_ext w ∈ ι₁ '' (T_minus ∪ T_plus) := by
              rcases hw_mp with hm | hp
              · rw [Set.image_union]; exact Or.inl hm.2
              · rw [Set.image_union]; exact Or.inr hp.2
            rcases hw with ⟨t, ht, hvt, hwt⟩
            obtain ⟨pat, hpat, rfl⟩ := hShell_iso_ext t ht ⟨k, hvt⟩
            have hw_gr : w ∈ graftCarrier :=
              ⟨omfgShellPatTet v_r2₁ v_r3₁ pat, hGraft_shell_in pat hpat, hwt⟩
            have hz_gap : ι₁_ext w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_gap := by
              rw [hι1ext_graft_eq w hw_gr]
              have hm : graftMap w ∈ graftMap '' graftCarrier := ⟨w, hw_gr, rfl⟩
              rw [hImg_graft] at hm
              exact ⟨graftMap w, hHomMono (by linarith) (le_of_lt hmid_lt_gap) (by linarith) hm.1, rfl⟩
            exact Set.disjoint_left.mp hDisj_Tpm_gap hw_pm hz_gap
          · exact hw_s

  obtain ⟨hMan_M1ext, hBdry_M1ext⟩ :=
    zh_linear_star_man3_to_orientable_pl hStarCharts M₁_ext isBdryV B_set L_star
      hCore_M1ext hL_star_sys

  
  have hCl_img_Tm : IsClosed (ι₁ '' T_minus) := by
    have hComp_Tm : IsCompact T_minus :=
      IsCompact.of_isClosed_subset (hComp_carr M₁) hCl_Tm hTm_sub_M1
    exact (hComp_Tm.image ι₁.continuous_of_finiteDimensional).isClosed

  have hCl_img_Tp : IsClosed (ι₁ '' T_plus) := by
    have hComp_Tp : IsCompact T_plus :=
      IsCompact.of_isClosed_subset (hComp_carr M₁) hCl_Tp hTp_sub_M1
    exact (hComp_Tp.image ι₁.continuous_of_finiteDimensional).isClosed

  have hCl_T'm : IsClosed T'_minus :=
    (hComp_carr M₁_ext).isClosed.inter
      (hCl_img_Tm.preimage ι₁_ext.continuous_of_finiteDimensional)

  have hCl_T'p : IsClosed T'_plus :=
    (hComp_carr M₁_ext).isClosed.inter
      (hCl_img_Tp.preimage ι₁_ext.continuous_of_finiteDimensional)

  have hCl_Smid1 : IsClosed S_mid₁ := by
    have hEq : S_mid₁ = ⋃ i ∈ (Finset.univ : Finset (Fin 4)),
        zhSimplexCarrier M₁_ext.n ((Finset.univ.erase i).image v_r2₁) := by
      ext w; simp [S_mid₁]
    rw [hEq]
    exact (Finset.univ.isCompact_biUnion
      (fun i _ => hComp_simp M₁_ext.n ((Finset.univ.erase i).image v_r2₁))).isClosed

  have hDisj_T'mT'p : Disjoint T'_minus T'_plus := by
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨_, ⟨x₁, hx₁, hx₁_eq⟩⟩ ⟨_, ⟨x₂, hx₂, hx₂_eq⟩⟩
    have hEqX : x₁ = x₂ := hInj_ι1 (hTm_sub_M1 hx₁) (hTp_sub_M1 hx₂) (hx₁_eq.trans hx₂_eq.symm)
    exact Set.disjoint_left.mp hDisj_TmTp hx₁ (hEqX ▸ hx₂)

  have hDisj_T'mS1 : Disjoint T'_minus S_mid₁ := by
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨_, hwm⟩ hws
    apply Set.disjoint_left.mp hDisj_Tpm_gap (by rw [Set.image_union]; exact Or.inl hwm)
    have hz_r2 := hSmid_img_r2 ⟨w, hws, rfl⟩
    exact Set.image_mono
      (hHomMono (by linarith) (le_of_lt (hr₂_lt_r₃.trans (hr₃_lt_mid.trans hmid_lt_gap)))
        (by linarith)) hz_r2

  have hDisj_T'pS1 : Disjoint T'_plus S_mid₁ := by
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨_, hwp⟩ hws
    apply Set.disjoint_left.mp hDisj_Tpm_gap (by rw [Set.image_union]; exact Or.inr hwp)
    have hz_r2 := hSmid_img_r2 ⟨w, hws, rfl⟩
    exact Set.image_mono
      (hHomMono (by linarith) (le_of_lt (hr₂_lt_r₃.trans (hr₃_lt_mid.trans hmid_lt_gap)))
        (by linarith)) hz_r2

  have hImg_T'm : ι₁_ext '' T'_minus = ι₁ '' T_minus := by
    ext z
    constructor
    · rintro ⟨w, ⟨_, hw⟩, rfl⟩; exact hw
    · intro hz
      have hz_ext : z ∈ ι₁_ext '' M₁_ext.carrier := by
        rw [hImg_M1ext]
        refine ⟨Set.image_mono hTm_sub_M1 hz, ?_⟩
        intro hz_r2
        apply Set.disjoint_left.mp hDisj_Tpm_gap (by rw [Set.image_union]; exact Or.inl hz)
        exact Set.image_mono
          (Set.Subset.trans (hOpenSubClosedHom (by linarith) le_rfl (by linarith))
            (hHomMono (by linarith) (le_of_lt (hr₂_lt_r₃.trans (hr₃_lt_mid.trans hmid_lt_gap)))
              (by linarith))) hz_r2
      rcases hz_ext with ⟨w, hw_carr, rfl⟩
      exact ⟨w, ⟨hw_carr, hz⟩, rfl⟩

  have hImg_T'p : ι₁_ext '' T'_plus = ι₁ '' T_plus := by
    ext z
    constructor
    · rintro ⟨w, ⟨_, hw⟩, rfl⟩; exact hw
    · intro hz
      have hz_ext : z ∈ ι₁_ext '' M₁_ext.carrier := by
        rw [hImg_M1ext]
        refine ⟨Set.image_mono hTp_sub_M1 hz, ?_⟩
        intro hz_r2
        apply Set.disjoint_left.mp hDisj_Tpm_gap (by rw [Set.image_union]; exact Or.inr hz)
        exact Set.image_mono
          (Set.Subset.trans (hOpenSubClosedHom (by linarith) le_rfl (by linarith))
            (hHomMono (by linarith) (le_of_lt (hr₂_lt_r₃.trans (hr₃_lt_mid.trans hmid_lt_gap)))
              (by linarith))) hz_r2
      rcases hz_ext with ⟨w, hw_carr, rfl⟩
      exact ⟨w, ⟨hw_carr, hz⟩, rfl⟩

  let swapR3 : R3 →ₗ[ℝ] R3 :=
    { toFun := fun u => BraidClosure.mkR3 (u 0) (u 2) (u 1)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] }

  have hSwap_inv : ∀ u : R3, swapR3 (swapR3 u) = u := by
    intro u; ext i; fin_cases i <;> simp [swapR3, BraidClosure.mkR3]

  have hSwap_inj : Function.Injective swapR3 := by
    intro u v h; rw [← hSwap_inv u, ← hSwap_inv v, h]

  have hSwap_std : ∀ u ∈ stdTetSet3, swapR3 u ∈ stdTetSet3 := by
    rintro u ⟨hu0, hu1, hu2, hus⟩
    dsimp [swapR3, stdTetSet3]
    rw [hmk0, hmk1, hmk2]
    exact ⟨hu0, hu2, hu1, by linarith⟩

  have hTet_dichot : ∀ t ∈ M₁_ext.tets,
      (ι₁_ext '' zhSimplexCarrier M₁_ext.n (zhTetFinset t) ⊆
        zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid) ∨
      ((∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3,
          ‖ι₁_ext (zhStdTetEmbed M₁_ext.n t u) - ι₁_ext (zhStdTetEmbed M₁_ext.n t v)‖ < δ_target) ∧
       ∃ (t_M : Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) (A_sub : R3 →ᵃ[ℝ] R3),
         t_M ∈ M₁.tets ∧
         Function.Injective A_sub ∧
         A_sub '' stdTetSet3 ⊆ stdTetSet3 ∧
         (∀ u ∈ stdTetSet3,
           ι₁_ext (zhStdTetEmbed M₁_ext.n t u) = ι₁ (zhStdTetEmbed M₁.n t_M (A_sub u))) ∧
         (∀ p ∈ bdryCellPlanes t_M,
           (∀ u ∈ stdTetSet3, inner ℝ p.1 (A_sub u) ≤ p.2) ∨
           (∀ u ∈ stdTetSet3, p.2 ≤ inner ℝ p.1 (A_sub u)))) := by
    intro t ht
    simp only [M₁_ext, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨q, hq, rfl⟩ | htg
    · right
      obtain ⟨q_raw, hq_raw, hMapQ⟩ := hOut_from_raw q hq
      obtain ⟨t_M, A_sub, ht_M, hInj_A, hStd_A, hEq_A, hSign_A⟩ := hSub_raw q_raw hq_raw
      have hLiftEmbed : ∀ x : R3,
          ι₁_ext (zhStdTetEmbed M₁_ext.n (liftOutTet q) x) =
            ι₁ (ι_raw (zhStdTetEmbed K_raw.n (pbtcMapTet emb_out q) x)) := by
        intro x
        have h1 : zhStdTetEmbed M₁_ext.n (liftOutTet q) x =
            pbtcPushLinear (Fin.castAdd 12) (zhStdTetEmbed M_out.n q x) := by
          dsimp [liftOutTet, pbtcMapTet, zhStdTetEmbed, zhTetBaryComb]
          simp [map_add, map_smul, hPush_single]
        have h2 : pbtcPushLinear emb_out (zhStdTetEmbed M_out.n q x) =
            zhStdTetEmbed K_raw.n (pbtcMapTet emb_out q) x := by
          dsimp [pbtcMapTet, zhStdTetEmbed, zhTetBaryComb]
          simp [map_add, map_smul, hPush_single]
        rw [h1, hι1ext_push_out]
        dsimp [ι_out]
        rw [h2]
      rcases hMapQ with hId | hSw
      · refine ⟨?_, t_M, A_sub, ht_M, hInj_A, hStd_A, ?_, ?_⟩
        · intro u hu v hv
          rw [hLiftEmbed u, hLiftEmbed v, hId]
          exact hAmb_tet_diam q_raw hq_raw u hu v hv
        · intro u hu
          rw [hLiftEmbed u, hId, hEq_A u hu]
        · intro p hp
          exact hSign_A p (List.mem_append_left _ hp)
      · have hSwEmbed : ∀ x : R3,
            zhStdTetEmbed K_raw.n (q_raw.1, q_raw.2.1, q_raw.2.2.2, q_raw.2.2.1) x =
              zhStdTetEmbed K_raw.n q_raw (swapR3 x) := by
          intro x
          ext j
          dsimp [zhStdTetEmbed, zhTetBaryComb, swapR3]
          rw [hmk0, hmk1, hmk2]
          ring
        refine ⟨?_, t_M, A_sub.comp swapR3.toAffineMap, ht_M, hInj_A.comp hSwap_inj, ?_, ?_, ?_⟩
        · intro u hu v hv
          rw [hLiftEmbed u, hLiftEmbed v, hSw, hSwEmbed u, hSwEmbed v]
          exact hAmb_tet_diam q_raw hq_raw (swapR3 u) (hSwap_std u hu) (swapR3 v) (hSwap_std v hv)
        · rintro _ ⟨u, hu, rfl⟩
          exact hStd_A ⟨swapR3 u, hSwap_std u hu, rfl⟩
        · intro u hu
          rw [hLiftEmbed u, hSw, hSwEmbed u]
          exact congrArg ι₁ (hEq_A (swapR3 u) (hSwap_std u hu))
        · intro p hp
          rcases hSign_A p (List.mem_append_left _ hp) with hLe | hGe
          · left; intro u hu; exact hLe (swapR3 u) (hSwap_std u hu)
          · right; intro u hu; exact hGe (swapR3 u) (hSwap_std u hu)
    · left
      rintro _ ⟨w, hwt, rfl⟩
      have hw_gr : w ∈ graftCarrier := ⟨t, htg, hwt⟩
      rw [hι1ext_graft_eq w hw_gr]
      have hm : graftMap w ∈ graftMap '' graftCarrier := ⟨w, hw_gr, rfl⟩
      rw [hImg_graft] at hm
      exact ⟨graftMap w, hm.1, rfl⟩

  have hOuterMesh : IsSBGOuterMeshSpec W₁₁ M₁ M₁_ext t₀ ι₁ ι₁_ext
      T_minus T_plus T'_minus T'_plus S_mid₁ r₂ r_mid δ_target bdryCellPlanes :=
    ⟨hExt_tets_ne, hExt_nodup, hExt_card4, hInj_ι1ext, hImg_M1ext,
      hCl_T'm, hCl_T'p, hCl_Smid1, hDisj_T'mT'p, hDisj_T'mS1, hDisj_T'pS1,
      hBdry_M1ext, hImg_T'm, hImg_T'p, hTet_dichot⟩

  exact ⟨M₁_ext, ι₁_ext, T'_minus, T'_plus, S_mid₁, v_r2₁, v_r3₁,
    hMan_M1ext, hOuterShell, hOuterMesh⟩

