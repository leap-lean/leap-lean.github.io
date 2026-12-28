import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part06
import Submission.ConwayDiagram.ZeroHandle.Part065
import Submission.ConwayDiagram.ZeroHandle.Part159

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pa_periodic_waist_band_primitive_slope : WindingEngineSpec →
    ∀ (f_band : ℝ × ℝ → ℝ × ℝ) (m₁ m₂ : ℤ)
      (bTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      Continuous f_band →
      (m₁, m₂) ≠ (0, 0) →
      (∀ θ s : ℝ,
        f_band (θ + 1, s) =
          ((f_band (θ, s)).1 + (m₁ : ℝ), (f_band (θ, s)).2 + (m₂ : ℝ))) →
      Set.InjOn
        (fun p : ℝ × ℝ =>
          ((QuotientAddGroup.mk (f_band p).1,
            QuotientAddGroup.mk (f_band p).2) : wtTorus2))
        (Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) →
      (∀ T ∈ bTris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) =
        {p : ℝ × ℝ | ∃ T ∈ bTris, p ∈ triHull2D T} →
      (∀ T ∈ bTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn f_band A (triHull2D T)) →
      Int.gcd m₁ m₂ = 1 :=
by
  classical
  intro hWind f_band m₁ m₂ bTris hCont hNe0 hPer hInj hDet hCover hAff
  by_contra h_ne1
  
  
  
  let g_nat : ℕ := Int.gcd m₁ m₂
  let d : ℤ := (g_nat : ℤ)
  have hg_ne0 : g_nat ≠ 0 := by
    intro hg0
    have hm0 : m₁ = 0 ∧ m₂ = 0 := Int.gcd_eq_zero_iff.mp hg0
    exact hNe0 (Prod.ext hm0.1 hm0.2)
  have hg_ge2 : 2 ≤ g_nat := by
    change g_nat ≠ 1 at h_ne1
    omega
  have hd2 : (2 : ℤ) ≤ d := by dsimp [d]; omega
  have hd_real2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hd_ne0 : d ≠ 0 := by omega
  obtain ⟨p₁, hp₁⟩ := Int.gcd_dvd_left m₁ m₂
  obtain ⟨p₂, hp₂⟩ := Int.gcd_dvd_right m₁ m₂
  have hp₁' : m₁ = d * p₁ := hp₁
  have hp₂' : m₂ = d * p₂ := hp₂
  let q₂ : ℤ := m₁.gcdA m₂
  let q₁ : ℤ := -m₁.gcdB m₂
  have hBez_Z : p₁ * q₂ - p₂ * q₁ = 1 := by
    have hgcd_ab : d = m₁ * m₁.gcdA m₂ + m₂ * m₁.gcdB m₂ := Int.gcd_eq_gcd_ab m₁ m₂
    have hmul : d * (p₁ * q₂ - p₂ * q₁) = d * 1 := by
      dsimp [q₂, q₁]
      calc d * (p₁ * m₁.gcdA m₂ - p₂ * (-m₁.gcdB m₂))
          = (d * p₁) * m₁.gcdA m₂ + (d * p₂) * m₁.gcdB m₂ := by ring
        _ = m₁ * m₁.gcdA m₂ + m₂ * m₁.gcdB m₂ := by rw [← hp₁', ← hp₂']
        _ = d := hgcd_ab.symm
        _ = d * 1 := (mul_one d).symm
    exact mul_left_cancel₀ hd_ne0 hmul
  have hBez_R : (p₁ : ℝ) * (q₂ : ℝ) - (p₂ : ℝ) * (q₁ : ℝ) = 1 := by
    exact_mod_cast hBez_Z
  let L_rot : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := {
    toFun := fun z => ((q₂ : ℝ) * z.1 - (q₁ : ℝ) * z.2, -(p₂ : ℝ) * z.1 + (p₁ : ℝ) * z.2)
    map_add' := fun x y => by ext <;> dsimp <;> ring
    map_smul' := fun c x => by ext <;> dsimp <;> ring
  }
  let L_inv : ℝ × ℝ → ℝ × ℝ :=
    fun w => ((p₁ : ℝ) * w.1 + (q₁ : ℝ) * w.2, (p₂ : ℝ) * w.1 + (q₂ : ℝ) * w.2)
  have hLinv : ∀ z : ℝ × ℝ, L_inv (L_rot z) = z := by
    intro z
    ext <;> dsimp [L_inv, L_rot]
    · calc (p₁ : ℝ) * ((q₂ : ℝ) * z.1 - (q₁ : ℝ) * z.2) +
            (q₁ : ℝ) * (-(p₂ : ℝ) * z.1 + (p₁ : ℝ) * z.2)
          = ((p₁ : ℝ) * (q₂ : ℝ) - (p₂ : ℝ) * (q₁ : ℝ)) * z.1 := by ring
        _ = 1 * z.1 := by rw [hBez_R]
        _ = z.1 := one_mul z.1
    · calc (p₂ : ℝ) * ((q₂ : ℝ) * z.1 - (q₁ : ℝ) * z.2) +
            (q₂ : ℝ) * (-(p₂ : ℝ) * z.1 + (p₁ : ℝ) * z.2)
          = ((p₁ : ℝ) * (q₂ : ℝ) - (p₂ : ℝ) * (q₁ : ℝ)) * z.2 := by ring
        _ = 1 * z.2 := by rw [hBez_R]
        _ = z.2 := one_mul z.2
  have hm₁_R : (m₁ : ℝ) = (d : ℝ) * (p₁ : ℝ) := by exact_mod_cast hp₁'
  have hm₂_R : (m₂ : ℝ) = (d : ℝ) * (p₂ : ℝ) := by exact_mod_cast hp₂'
  have hLrot_m : L_rot ((m₁ : ℝ), (m₂ : ℝ)) = ((d : ℝ), 0) := by
    ext <;> dsimp [L_rot] <;> rw [hm₁_R, hm₂_R]
    · calc (q₂ : ℝ) * ((d : ℝ) * (p₁ : ℝ)) - (q₁ : ℝ) * ((d : ℝ) * (p₂ : ℝ))
          = (d : ℝ) * ((p₁ : ℝ) * (q₂ : ℝ) - (p₂ : ℝ) * (q₁ : ℝ)) := by ring
        _ = (d : ℝ) * 1 := by rw [hBez_R]
        _ = (d : ℝ) := mul_one _
    · ring
  let g : ℝ × ℝ → ℝ × ℝ := fun p => L_rot (f_band p)
  let Γ : ℝ → ℝ × ℝ := fun θ => g (θ, 0)
  have hPer1 : ∀ θ : ℝ, g (θ + 1, 0) = ((g (θ, 0)).1 + (d : ℝ), (g (θ, 0)).2) := by
    intro θ
    have hf_step : f_band (θ + 1, 0) = f_band (θ, 0) + ((m₁ : ℝ), (m₂ : ℝ)) := by
      ext <;> simp [hPer θ 0]
    change L_rot (f_band (θ + 1, 0)) = ((g (θ, 0)).1 + (d : ℝ), (g (θ, 0)).2)
    rw [hf_step, L_rot.map_add, hLrot_m]
    ext <;> simp [g]
  have hPerNat : ∀ (n : ℕ) (θ : ℝ), Γ (θ + (n : ℝ)) = ((Γ θ).1 + (n : ℝ) * (d : ℝ), (Γ θ).2) := by
    intro n
    induction n with
    | zero =>
        intro θ
        ext <;> simp
    | succ n ih =>
        intro θ
        have h_add : θ + ((n + 1 : ℕ) : ℝ) = (θ + (n : ℝ)) + 1 := by push_cast; ring
        rw [h_add]
        change g ((θ + (n : ℝ)) + 1, 0) = ((Γ θ).1 + ((n + 1 : ℕ) : ℝ) * (d : ℝ), (Γ θ).2)
        rw [hPer1 (θ + (n : ℝ))]
        change ((Γ (θ + (n : ℝ))).1 + (d : ℝ), (Γ (θ + (n : ℝ))).2) =
          ((Γ θ).1 + ((n + 1 : ℕ) : ℝ) * (d : ℝ), (Γ θ).2)
        rw [ih θ]
        ext
        · dsimp; push_cast; ring
        · rfl
  have hPerZ : ∀ (θ : ℝ) (k : ℤ), Γ (θ + (k : ℝ)) = ((Γ θ).1 + (k : ℝ) * (d : ℝ), (Γ θ).2) := by
    intro θ k
    cases k with
    | ofNat n =>
        simpa using hPerNat n θ
    | negSucc n =>
        let θ' : ℝ := θ + ((Int.negSucc n : ℤ) : ℝ)
        have hθ' : θ' + ((n + 1 : ℕ) : ℝ) = θ := by
          dsimp [θ']
          push_cast
          ring
        have hstep := hPerNat (n + 1) θ'
        rw [hθ'] at hstep
        have h1 := congrArg Prod.fst hstep
        have h2 := congrArg Prod.snd hstep
        dsimp at h1 h2
        ext
        · change (Γ θ').1 = (Γ θ).1 + ((Int.negSucc n : ℤ) : ℝ) * (d : ℝ)
          push_cast at h1 ⊢
          linarith
        · change (Γ θ').2 = (Γ θ).2
          linarith
  have hMkEq : ∀ (a b : ℝ) (m : ℤ), a - b = (m : ℝ) →
      (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = QuotientAddGroup.mk b := by
    intro a b m hsub
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-m, ?_⟩
    simp only [zsmul_eq_mul, Int.cast_neg, mul_one]
    linarith
  let S_inf : Set (ℝ × ℝ) := Set.range (fun t : ℝ => ((Γ t).1 + 1, (Γ t).2))
  have hDisj : Disjoint S_inf (Set.range Γ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨θ₁, rfl⟩ ⟨θ₂, hEq⟩
    let k₁ : ℤ := Int.floor θ₁
    let r₁ : ℝ := θ₁ - (k₁ : ℝ)
    let k₂ : ℤ := Int.floor θ₂
    let r₂ : ℝ := θ₂ - (k₂ : ℝ)
    have hr₁_mem : (r₁, (0 : ℝ)) ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      refine ⟨⟨sub_nonneg.mpr (Int.floor_le θ₁),
        sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one θ₁)⟩, ⟨by norm_num, by norm_num⟩⟩
    have hr₂_mem : (r₂, (0 : ℝ)) ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      refine ⟨⟨sub_nonneg.mpr (Int.floor_le θ₂),
        sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one θ₂)⟩, ⟨by norm_num, by norm_num⟩⟩
    have hθ₁_decomp : θ₁ = r₁ + (k₁ : ℝ) := by dsimp [r₁]; ring
    have hθ₂_decomp : θ₂ = r₂ + (k₂ : ℝ) := by dsimp [r₂]; ring
    dsimp only at hEq
    rw [hθ₁_decomp, hPerZ r₁ k₁] at hEq
    rw [hθ₂_decomp, hPerZ r₂ k₂] at hEq
    have hEq1 : (Γ r₂).1 + (k₂ : ℝ) * (d : ℝ) = (Γ r₁).1 + (k₁ : ℝ) * (d : ℝ) + 1 := by
      simpa using congrArg Prod.fst hEq
    have hEq2 : (Γ r₂).2 = (Γ r₁).2 := by
      simpa using congrArg Prod.snd hEq
    let n_x : ℤ := (k₂ - k₁) * d - 1
    have hDiff_Γ : L_rot (f_band (r₁, 0) - f_band (r₂, 0)) = ((n_x : ℝ), 0) := by
      rw [L_rot.map_sub]
      change Γ r₁ - Γ r₂ = ((n_x : ℝ), 0)
      ext
      · dsimp [n_x]; push_cast; linarith
      · dsimp; linarith
    have hDiff_f : f_band (r₁, 0) - f_band (r₂, 0) =
        (((p₁ * n_x : ℤ) : ℝ), ((p₂ * n_x : ℤ) : ℝ)) := by
      calc f_band (r₁, 0) - f_band (r₂, 0)
          = L_inv (L_rot (f_band (r₁, 0) - f_band (r₂, 0))) := (hLinv _).symm
        _ = L_inv ((n_x : ℝ), 0) := by rw [hDiff_Γ]
        _ = (((p₁ * n_x : ℤ) : ℝ), ((p₂ * n_x : ℤ) : ℝ)) := by
            ext <;> dsimp [L_inv] <;> push_cast <;> ring
    have hTorusEq :
        ((QuotientAddGroup.mk (f_band (r₁, 0)).1,
          QuotientAddGroup.mk (f_band (r₁, 0)).2) : wtTorus2) =
        ((QuotientAddGroup.mk (f_band (r₂, 0)).1,
          QuotientAddGroup.mk (f_band (r₂, 0)).2) : wtTorus2) := by
      refine Prod.ext ?_ ?_
      · exact hMkEq _ _ (p₁ * n_x) (congrArg Prod.fst hDiff_f)
      · exact hMkEq _ _ (p₂ * n_x) (congrArg Prod.snd hDiff_f)
    have hr_eq : (r₁, (0 : ℝ)) = (r₂, (0 : ℝ)) := hInj hr₁_mem hr₂_mem hTorusEq
    have hr12 : r₁ = r₂ := congrArg Prod.fst hr_eq
    have hnx0_R : (n_x : ℝ) = 0 := by
      have h0 : L_rot (f_band (r₁, 0) - f_band (r₂, 0)) = 0 := by rw [hr12, sub_self, map_zero]
      rw [hDiff_Γ] at h0
      exact congrArg Prod.fst h0
    have hnx0 : n_x = 0 := by exact_mod_cast hnx0_R
    have hkd1 : (k₂ - k₁) * d = 1 := by
      dsimp [n_x] at hnx0
      omega
    rcases le_or_gt (k₂ - k₁) 0 with hle | hgt
    · have hnp : (k₂ - k₁) * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by omega)
      omega
    · have hge2 : 1 * 2 ≤ (k₂ - k₁) * d :=
        mul_le_mul (by omega) hd2 (by omega) (by omega)
      omega

  
  
  
  have hCont_L : Continuous L_rot := L_rot.continuous_of_finiteDimensional
  have hCont_Γ : Continuous Γ :=
    hCont_L.comp (hCont.comp (continuous_id.prodMk continuous_const))
  obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn ⟨(0 : ℝ), by norm_num, by norm_num⟩
      (continuous_snd.comp hCont_Γ).continuousOn
  have hθ₀_le : ∀ θ ∈ Set.Icc (0 : ℝ) 1, (Γ θ₀).2 ≤ (Γ θ).2 := isMinOn_iff.mp hθ₀_min
  let r₀ : ℝ := if θ₀ = 1 then 0 else θ₀
  have hr₀_bounds : 0 ≤ r₀ ∧ r₀ < 1 := by
    dsimp [r₀]
    split_ifs with h1
    · norm_num
    · exact ⟨hθ₀_mem.1, lt_of_le_of_ne hθ₀_mem.2 h1⟩
  have hr₀_val : (Γ r₀).2 = (Γ θ₀).2 := by
    dsimp [r₀]
    split_ifs with h1
    · subst h1
      have hp0 := congrArg Prod.snd (hPer1 0)
      rw [zero_add] at hp0
      exact hp0.symm
    · rfl
  have hMin_all : ∀ t : ℝ, (Γ r₀).2 ≤ (Γ t).2 := by
    intro t
    let k : ℤ := Int.floor t
    let r : ℝ := t - (k : ℝ)
    have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t),
       le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t))⟩
    have ht_eq : t = r + (k : ℝ) := by dsimp [r]; ring
    rw [ht_eq, hPerZ r k, hr₀_val]
    exact hθ₀_le r hr_mem

  
  
  
  have hTriChar : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      ∀ p : ℝ × ℝ, p ∈ triHull2D T ↔
        (0 ≤ det2D (T.2.1 - T.1) (p - T.1) ∧
         0 ≤ det2D (T.2.2 - T.2.1) (p - T.2.1) ∧
         0 ≤ det2D (T.1 - T.2.2) (p - T.2.2)) := by
    rintro ⟨A, B, C⟩ hD p
    let H_T : Set (ℝ × ℝ) :=
      {q | 0 ≤ det2D (B - A) (q - A) ∧
           0 ≤ det2D (C - B) (q - B) ∧
           0 ≤ det2D (A - C) (q - C)}
    change p ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) ↔ p ∈ H_T
    constructor
    · have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ H_T := by
        rintro q (rfl | rfl | rfl)
        · refine ⟨?_, ?_, ?_⟩ <;> dsimp [det2D] at hD ⊢ <;> linarith
        · refine ⟨?_, ?_, ?_⟩ <;> dsimp [det2D] at hD ⊢ <;> linarith
        · refine ⟨?_, ?_, ?_⟩ <;> dsimp [det2D] at hD ⊢ <;> linarith
      have hConvH : Convex ℝ H_T := by
        intro q₁ hq₁ q₂ hq₂ a b ha hb hab
        have hLin : ∀ u v : ℝ × ℝ,
            det2D v ((a • q₁ + b • q₂) - u) =
              a * det2D v (q₁ - u) + b * det2D v (q₂ - u) := by
          intro u v
          have hb' : b = 1 - a := by linarith
          subst hb'
          dsimp [det2D]
          ring
        refine ⟨?_, ?_, ?_⟩
        · rw [hLin]; exact add_nonneg (mul_nonneg ha hq₁.1) (mul_nonneg hb hq₂.1)
        · rw [hLin]; exact add_nonneg (mul_nonneg ha hq₁.2.1) (mul_nonneg hb hq₂.2.1)
        · rw [hLin]; exact add_nonneg (mul_nonneg ha hq₁.2.2) (mul_nonneg hb hq₂.2.2)
      exact fun hp => convexHull_min hSub hConvH hp
    · rintro ⟨hAB, hBC, hCA⟩
      let D : ℝ := det2D (B - A) (C - A)
      have hD_pos : 0 < D := hD
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      let α : ℝ := det2D (C - B) (p - B) / D
      let β : ℝ := det2D (A - C) (p - C) / D
      let γ : ℝ := det2D (B - A) (p - A) / D
      have hα0 : 0 ≤ α := div_nonneg hBC (le_of_lt hD_pos)
      have hβ0 : 0 ≤ β := div_nonneg hCA (le_of_lt hD_pos)
      have hγ0 : 0 ≤ γ := div_nonneg hAB (le_of_lt hD_pos)
      have hSum1 : α + β + γ = 1 := by
        dsimp only [α, β, γ]
        rw [← add_div, ← add_div, div_eq_iff hD_ne]
        dsimp [D, det2D]
        ring
      have hBary : α • A + β • B + γ • C = p := by
        ext
        · dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, α, β, γ]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
              ← add_div, ← add_div, div_eq_iff hD_ne]
          dsimp [D, det2D]
          ring
        · dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, α, β, γ]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
              ← add_div, ← add_div, div_eq_iff hD_ne]
          dsimp [D, det2D]
          ring
      have hA_in : A ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) (by simp)
      have hB_in : B ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) (by simp)
      have hC_in : C ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) (by simp)
      by_cases hβγ0 : β + γ = 0
      · have hβ_eq : β = 0 := by linarith
        have hγ_eq : γ = 0 := by linarith
        have hα_eq : α = 1 := by linarith
        rw [← hBary, hα_eq, hβ_eq, hγ_eq]
        simpa using hA_in
      · have hβγ_pos : 0 < β + γ := lt_of_le_of_ne (add_nonneg hβ0 hγ0) (Ne.symm hβγ0)
        let q : ℝ × ℝ := (β / (β + γ)) • B + (γ / (β + γ)) • C
        have hq_in : q ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
          (convex_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))) hB_in hC_in
            (div_nonneg hβ0 (le_of_lt hβγ_pos))
            (div_nonneg hγ0 (le_of_lt hβγ_pos))
            (by field_simp [hβγ0])
        have hp_eq : α • A + (β + γ) • q = p := by
          rw [← hBary]
          dsimp [q]
          ext <;> simp <;> field_simp [hβγ0] <;> ring
        rw [← hp_eq]
        exact (convex_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))) hA_in hq_in
          hα0 (le_of_lt hβγ_pos) (by linarith)

  have hEdgePersist : ∀ (u v : ℝ × ℝ) (a θ_m b : ℝ),
      a < θ_m → θ_m < b →
      0 ≤ det2D (v - u) ((θ_m, 0) - u) →
      ¬ (0 ≤ det2D (v - u) ((a, 0) - u) ∧ 0 ≤ det2D (v - u) ((b, 0) - u)) →
      v.2 ≠ u.2 ∧
        let rt := u.1 - (v.1 - u.1) * u.2 / (v.2 - u.2)
        a < rt ∧ rt < b := by
    intro u v a θ_m b ha hb hm hnot
    have hv_ne : v.2 ≠ u.2 := by
      intro hv_eq
      have hConst : ∀ θ : ℝ, det2D (v - u) ((θ, 0) - u) = -(v.1 - u.1) * u.2 := by
        intro θ; dsimp [det2D]; rw [hv_eq]; ring
      rw [hConst] at hm
      exact hnot ⟨by rw [hConst]; exact hm, by rw [hConst]; exact hm⟩
    refine ⟨hv_ne, ?_⟩
    dsimp only
    let rt : ℝ := u.1 - (v.1 - u.1) * u.2 / (v.2 - u.2)
    have hSub_ne : v.2 - u.2 ≠ 0 := sub_ne_zero.mpr hv_ne
    have hFact : ∀ θ : ℝ, det2D (v - u) ((θ, 0) - u) = -(v.2 - u.2) * (θ - rt) := by
      intro θ
      dsimp [det2D, rt]
      field_simp [hSub_ne]
      ring
    rw [hFact] at hm
    rw [hFact a, hFact b, not_and_or, not_le, not_le] at hnot
    rcases lt_or_gt_of_ne hSub_ne with hneg | hpos
    · rcases hnot with hlt_a | hlt_b
      · constructor <;> nlinarith
      · exfalso; nlinarith
    · rcases hnot with hlt_a | hlt_b
      · exfalso; nlinarith
      · constructor <;> nlinarith

  let edgeCuts : (ℝ × ℝ) × (ℝ × ℝ) → List ℝ := fun e =>
    if e.2.2 = e.1.2 then []
    else
      let rt := e.1.1 - (e.2.1 - e.1.1) * e.1.2 / (e.2.2 - e.1.2)
      [rt, rt + 1]
  let rawCuts : List ℝ :=
    [r₀, 1, r₀ + 1] ++
      bTris.flatMap (fun T =>
        edgeCuts (T.1, T.2.1) ++ edgeCuts (T.2.1, T.2.2) ++ edgeCuts (T.2.2, T.1))
  let S_cuts : Finset ℝ :=
    (rawCuts.filter (fun c => decide (r₀ ≤ c ∧ c ≤ r₀ + 1))).toFinset
  have hMem_Scuts : ∀ c : ℝ, c ∈ S_cuts ↔ c ∈ rawCuts ∧ r₀ ≤ c ∧ c ≤ r₀ + 1 := by
    intro c
    simp [S_cuts]
  have hr₀_in_S : r₀ ∈ S_cuts := (hMem_Scuts r₀).mpr ⟨by simp [rawCuts], le_rfl, by linarith⟩
  have h1_in_S : (1 : ℝ) ∈ S_cuts :=
    (hMem_Scuts 1).mpr ⟨by simp [rawCuts], le_of_lt hr₀_bounds.2, by linarith [hr₀_bounds.1]⟩
  have hr₀1_in_S : r₀ + 1 ∈ S_cuts :=
    (hMem_Scuts (r₀ + 1)).mpr ⟨by simp [rawCuts], by linarith, le_rfl⟩

  let pts : List ℝ := S_cuts.sort (· ≤ ·)
  have hPts_nodup : pts.Nodup := S_cuts.sort_nodup (· ≤ ·)
  have hPts_pair : pts.Pairwise (· ≤ ·) := S_cuts.pairwise_sort (· ≤ ·)
  have hPts_mem : ∀ c : ℝ, c ∈ pts ↔ c ∈ S_cuts := fun c => S_cuts.mem_sort (· ≤ ·)
  have hPts_mono_lt : ∀ i j : ℕ, ∀ hi : i < pts.length, ∀ hj : j < pts.length,
      i < j → pts[i]'hi < pts[j]'hj := by
    intro i j hi hj hij
    have hle : pts[i]'hi ≤ pts[j]'hj := (List.pairwise_iff_getElem.mp hPts_pair) i j hi hj hij
    have hne : pts[i]'hi ≠ pts[j]'hj := by
      intro heq
      have hij_eq : i = j := hPts_nodup.getElem_inj_iff.mp heq
      omega
    exact lt_of_le_of_ne hle hne
  have hPts_mono_le : ∀ i j : ℕ, ∀ hi : i < pts.length, ∀ hj : j < pts.length,
      i ≤ j → pts[i]'hi ≤ pts[j]'hj := by
    intro i j hi hj hij
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact le_of_lt (hPts_mono_lt i j hi hj hlt)
    · exact le_rfl

  obtain ⟨k₀_idx, hk₀_lt, hk₀_eq⟩ := List.mem_iff_getElem.mp ((hPts_mem r₀).mpr hr₀_in_S)
  obtain ⟨k₁_idx, hk₁_lt, hk₁_eq⟩ := List.mem_iff_getElem.mp ((hPts_mem (r₀ + 1)).mpr hr₀1_in_S)
  have hk01_ne : k₀_idx ≠ k₁_idx := by
    intro heq
    subst heq
    linarith [hk₀_eq, hk₁_eq]
  have hPts_len2 : 2 ≤ pts.length := by omega
  have hPts_first : ∀ h0 : 0 < pts.length, pts[0]'h0 = r₀ := by
    intro h0
    have hmem0 : pts[0]'h0 ∈ S_cuts := (hPts_mem _).mp (List.getElem_mem h0)
    have hlo : r₀ ≤ pts[0]'h0 := ((hMem_Scuts _).mp hmem0).2.1
    have hhi : pts[0]'h0 ≤ r₀ := by
      rw [← hk₀_eq]
      exact hPts_mono_le 0 k₀_idx h0 hk₀_lt (Nat.zero_le _)
    linarith
  have hPts_last : ∀ hL : pts.length - 1 < pts.length, pts[pts.length - 1]'hL = r₀ + 1 := by
    intro hL
    have hmemL : pts[pts.length - 1]'hL ∈ S_cuts := (hPts_mem _).mp (List.getElem_mem hL)
    have hhi : pts[pts.length - 1]'hL ≤ r₀ + 1 := ((hMem_Scuts _).mp hmemL).2.2
    have hlo : r₀ + 1 ≤ pts[pts.length - 1]'hL := by
      rw [← hk₁_eq]
      exact hPts_mono_le k₁_idx (pts.length - 1) hk₁_lt hL (by omega)
    linarith
  have hNoCutBetween : ∀ j : ℕ, ∀ hj : j + 1 < pts.length, ∀ c ∈ S_cuts,
      ¬ (pts[j]'(Nat.lt_of_succ_lt hj) < c ∧ c < pts[j + 1]'hj) := by
    intro j hj c hc ⟨h1, h2⟩
    obtain ⟨m, hm_lt, rfl⟩ := List.mem_iff_getElem.mp ((hPts_mem c).mpr hc)
    rcases le_or_gt m j with hm_le | hm_gt
    · have := hPts_mono_le m j hm_lt (Nat.lt_of_succ_lt hj) hm_le
      linarith
    · have hm_ge : j + 1 ≤ m := hm_gt
      have := hPts_mono_le (j + 1) m hj hm_lt hm_ge
      linarith

  let C_top : List (ℝ × ℝ) := pts.map Γ
  let L : ℕ := C_top.length
  have hL_eq : L = pts.length := List.length_map _
  have hL2 : 2 ≤ L := by omega
  have hCtop_first : ∀ h0 : 0 < L, C_top[0]'h0 = Γ r₀ := by
    intro h0
    have hp0 : 0 < pts.length := by omega
    simp only [C_top, List.getElem_map, hPts_first hp0]
  have hCtop_last : ∀ hL : L - 1 < L, C_top[L - 1]'hL = Γ (r₀ + 1) := by
    intro hL
    have hpL : pts.length - 1 < pts.length := by omega
    have hsub : L - 1 = pts.length - 1 := by omega
    simp only [C_top, List.getElem_map, hsub, hPts_last hpL]

  have hEdgeInRaw : ∀ T ∈ bTris, ∀ e ∈ ([(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] :
      List ((ℝ × ℝ) × (ℝ × ℝ))), ∀ c ∈ edgeCuts e, c ∈ rawCuts := by
    intro T hT e he c hc
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨T, hT, ?_⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact List.mem_append_left _ (List.mem_append_left _ hc)
    · exact List.mem_append_left _ (List.mem_append_right _ hc)
    · exact List.mem_append_right _ hc

  have hSeg_in_range : ∀ j : ℕ, ∀ hj : j + 1 < L,
      segment ℝ (C_top[j]'(Nat.lt_of_succ_lt hj)) (C_top[j + 1]'hj) ⊆ Set.range Γ := by
    intro j hj
    have hj_pts : j + 1 < pts.length := by omega
    have hj0_pts : j < pts.length := Nat.lt_of_succ_lt hj_pts
    let t₀ : ℝ := pts[j]'hj0_pts
    let t₁ : ℝ := pts[j + 1]'hj_pts
    simp only [C_top, List.getElem_map]
    change segment ℝ (Γ t₀) (Γ t₁) ⊆ Set.range Γ
    have ht_lt : t₀ < t₁ := hPts_mono_lt j (j + 1) hj0_pts hj_pts (Nat.lt_succ_self j)
    have ht₀_S : t₀ ∈ S_cuts := (hPts_mem t₀).mp (List.getElem_mem hj0_pts)
    have ht₁_S : t₁ ∈ S_cuts := (hPts_mem t₁).mp (List.getElem_mem hj_pts)
    have ht₀_lo : r₀ ≤ t₀ := ((hMem_Scuts t₀).mp ht₀_S).2.1
    have ht₁_hi : t₁ ≤ r₀ + 1 := ((hMem_Scuts t₁).mp ht₁_S).2.2
    have hNo1 : ¬ (t₀ < 1 ∧ (1 : ℝ) < t₁) := hNoCutBetween j hj_pts 1 h1_in_S
    have hSplit1 : t₁ ≤ 1 ∨ 1 ≤ t₀ := by
      rcases le_or_gt t₁ 1 with hle | hgt1
      · exact Or.inl hle
      · rcases le_or_gt 1 t₀ with hge | hlt0
        · exact Or.inr hge
        · exact False.elim (hNo1 ⟨hlt0, hgt1⟩)
    rcases hSplit1 with ht₁_le1 | h1_let₀
    · let θ_m : ℝ := (t₀ + t₁) / 2
      have hθm_mem : (θ_m, (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        refine ⟨⟨by dsimp [θ_m]; linarith [hr₀_bounds.1], by dsimp [θ_m]; linarith⟩,
          ⟨by norm_num, by norm_num⟩⟩
      rw [hCover] at hθm_mem
      obtain ⟨T, hT_mem, hθm_T⟩ := hθm_mem
      have hD_T : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hDet T hT_mem
      have hm_char := (hTriChar T hD_T (θ_m, 0)).mp hθm_T
      have hEnds_T : (t₀, (0 : ℝ)) ∈ triHull2D T ∧ (t₁, (0 : ℝ)) ∈ triHull2D T := by
        by_contra hNotBoth
        rw [hTriChar T hD_T (t₀, 0), hTriChar T hD_T (t₁, 0)] at hNotBoth
        have hFailEdge :
            ∃ e ∈ ([(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] : List ((ℝ × ℝ) × (ℝ × ℝ))),
              0 ≤ det2D (e.2 - e.1) ((θ_m, 0) - e.1) ∧
              ¬ (0 ≤ det2D (e.2 - e.1) ((t₀, 0) - e.1) ∧
                 0 ≤ det2D (e.2 - e.1) ((t₁, 0) - e.1)) := by
          by_contra hAllOk
          push Not at hAllOk
          have h1 := hAllOk (T.1, T.2.1) (by simp) hm_char.1
          have h2 := hAllOk (T.2.1, T.2.2) (by simp) hm_char.2.1
          have h3 := hAllOk (T.2.2, T.1) (by simp) hm_char.2.2
          exact hNotBoth ⟨⟨h1.1, h2.1, h3.1⟩, ⟨h1.2, h2.2, h3.2⟩⟩
        obtain ⟨e, he_in, he_m, he_fail⟩ := hFailEdge
        obtain ⟨hne_e, hrt_lo, hrt_hi⟩ :=
          hEdgePersist e.1 e.2 t₀ θ_m t₁ (by dsimp [θ_m]; linarith) (by dsimp [θ_m]; linarith)
            he_m he_fail
        let rt : ℝ := e.1.1 - (e.2.1 - e.1.1) * e.1.2 / (e.2.2 - e.1.2)
        have hrt_ec : rt ∈ edgeCuts e := by
          dsimp [edgeCuts, rt]
          rw [ite_eq_right hne_e]
          simp
        have hrt_S : rt ∈ S_cuts :=
          (hMem_Scuts rt).mpr ⟨hEdgeInRaw T hT_mem e he_in rt hrt_ec,
            by linarith, by linarith⟩
        exact hNoCutBetween j hj_pts rt hrt_S ⟨hrt_lo, hrt_hi⟩
      obtain ⟨A_T, hEq_T⟩ := hAff T hT_mem
      let B_T : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := L_rot.toAffineMap.comp A_T
      have hEq_g : Set.EqOn g B_T (triHull2D T) := fun p hp => congrArg L_rot (hEq_T hp)
      intro z hz
      rw [segment_eq_image] at hz
      rcases hz with ⟨α, hα, rfl⟩
      let θ_α : ℝ := (1 - α) * t₀ + α * t₁
      have hp_eq : ((θ_α, (0 : ℝ)) : ℝ × ℝ) = (1 - α) • (t₀, (0 : ℝ)) + α • (t₁, (0 : ℝ)) := by
        ext <;> simp [θ_α]
      have hp_T : (θ_α, (0 : ℝ)) ∈ triHull2D T := by
        rw [hp_eq]
        exact (convex_convexHull ℝ _) hEnds_T.1 hEnds_T.2
          (by linarith [hα.2]) hα.1 (by ring)
      refine ⟨θ_α, ?_⟩
      change g (θ_α, 0) = (1 - α) • g (t₀, 0) + α • g (t₁, 0)
      rw [hEq_g hp_T, hEq_g hEnds_T.1, hEq_g hEnds_T.2, hp_eq,
          ← AffineMap.lineMap_apply_module, B_T.apply_lineMap, AffineMap.lineMap_apply_module]
    · let a : ℝ := t₀ - 1
      let b : ℝ := t₁ - 1
      let θ_m : ℝ := (a + b) / 2
      have hab_lt : a < b := by dsimp [a, b]; linarith
      have hθm_mem : (θ_m, (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        refine ⟨⟨by dsimp [θ_m, a, b]; linarith, by dsimp [θ_m, a, b]; linarith [hr₀_bounds.2]⟩,
          ⟨by norm_num, by norm_num⟩⟩
      rw [hCover] at hθm_mem
      obtain ⟨T, hT_mem, hθm_T⟩ := hθm_mem
      have hD_T : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hDet T hT_mem
      have hm_char := (hTriChar T hD_T (θ_m, 0)).mp hθm_T
      have hEnds_T : (a, (0 : ℝ)) ∈ triHull2D T ∧ (b, (0 : ℝ)) ∈ triHull2D T := by
        by_contra hNotBoth
        rw [hTriChar T hD_T (a, 0), hTriChar T hD_T (b, 0)] at hNotBoth
        have hFailEdge :
            ∃ e ∈ ([(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] : List ((ℝ × ℝ) × (ℝ × ℝ))),
              0 ≤ det2D (e.2 - e.1) ((θ_m, 0) - e.1) ∧
              ¬ (0 ≤ det2D (e.2 - e.1) ((a, 0) - e.1) ∧
                 0 ≤ det2D (e.2 - e.1) ((b, 0) - e.1)) := by
          by_contra hAllOk
          push Not at hAllOk
          have h1 := hAllOk (T.1, T.2.1) (by simp) hm_char.1
          have h2 := hAllOk (T.2.1, T.2.2) (by simp) hm_char.2.1
          have h3 := hAllOk (T.2.2, T.1) (by simp) hm_char.2.2
          exact hNotBoth ⟨⟨h1.1, h2.1, h3.1⟩, ⟨h1.2, h2.2, h3.2⟩⟩
        obtain ⟨e, he_in, he_m, he_fail⟩ := hFailEdge
        obtain ⟨hne_e, hrt_lo, hrt_hi⟩ :=
          hEdgePersist e.1 e.2 a θ_m b (by dsimp [θ_m]; linarith) (by dsimp [θ_m]; linarith)
            he_m he_fail
        let rt : ℝ := e.1.1 - (e.2.1 - e.1.1) * e.1.2 / (e.2.2 - e.1.2)
        have hrt1_ec : rt + 1 ∈ edgeCuts e := by
          dsimp [edgeCuts, rt]
          rw [ite_eq_right hne_e]
          simp
        have hrt1_lo : t₀ < rt + 1 := by dsimp [a] at hrt_lo; linarith
        have hrt1_hi : rt + 1 < t₁ := by dsimp [b] at hrt_hi; linarith
        have hrt1_S : rt + 1 ∈ S_cuts :=
          (hMem_Scuts (rt + 1)).mpr ⟨hEdgeInRaw T hT_mem e he_in (rt + 1) hrt1_ec,
            by linarith, by linarith⟩
        exact hNoCutBetween j hj_pts (rt + 1) hrt1_S ⟨hrt1_lo, hrt1_hi⟩
      obtain ⟨A_T, hEq_T⟩ := hAff T hT_mem
      let B_T : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := L_rot.toAffineMap.comp A_T
      have hEq_g : Set.EqOn g B_T (triHull2D T) := fun p hp => congrArg L_rot (hEq_T hp)
      intro z hz
      rw [segment_eq_image] at hz
      rcases hz with ⟨α, hα, rfl⟩
      let u_α : ℝ := (1 - α) * a + α * b
      let θ_α : ℝ := u_α + 1
      have hu_eq : ((u_α, (0 : ℝ)) : ℝ × ℝ) = (1 - α) • (a, (0 : ℝ)) + α • (b, (0 : ℝ)) := by
        ext <;> simp [u_α]
      have hu_T : (u_α, (0 : ℝ)) ∈ triHull2D T := by
        rw [hu_eq]
        exact (convex_convexHull ℝ _) hEnds_T.1 hEnds_T.2
          (by linarith [hα.2]) hα.1 (by ring)
      have hg_u : g (u_α, 0) = (1 - α) • g (a, 0) + α • g (b, 0) := by
        rw [hEq_g hu_T, hEq_g hEnds_T.1, hEq_g hEnds_T.2, hu_eq,
            ← AffineMap.lineMap_apply_module, B_T.apply_lineMap, AffineMap.lineMap_apply_module]
      have ht₀_a : t₀ = a + 1 := by dsimp [a]; ring
      have ht₁_b : t₁ = b + 1 := by dsimp [b]; ring
      refine ⟨θ_α, ?_⟩
      change g (u_α + 1, 0) = (1 - α) • g (t₀, 0) + α • g (t₁, 0)
      rw [ht₀_a, ht₁_b, hPer1 u_α, hPer1 a, hPer1 b, hg_u]
      exact Prod.ext (by dsimp; ring) rfl

  
  
  
  let x_star : ℝ := (Γ r₀).1
  let y_min : ℝ := (Γ r₀).2
  have hΓ_r0 : Γ r₀ = (x_star, y_min) := Prod.ext rfl rfl
  have hΓ_r01 : Γ (r₀ + 1) = (x_star + (d : ℝ), y_min) := by
    simpa [x_star, y_min] using hPerZ r₀ 1
  let v_BR : ℝ × ℝ := (x_star + (d : ℝ), y_min - 1)
  let v_BL : ℝ × ℝ := (x_star, y_min - 1)
  let Q : List (ℝ × ℝ) := C_top ++ [v_BR, v_BL]
  have hQ_len : Q.length = L + 2 := by simp [Q, L]
  have hQ_len3 : 3 ≤ Q.length := by omega

  
  have hEdgeQ : ∀ i : Fin Q.length,
      let a := Q[i.val]'i.isLt
      let b := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega))
      (i.val + 1 < L ∧ segment ℝ a b ⊆ Set.range Γ ∧ y_min ≤ a.2 ∧ y_min ≤ b.2) ∨
      (i.val = L - 1 ∧ a = (x_star + (d : ℝ), y_min) ∧ b = v_BR) ∨
      (i.val = L ∧ a = v_BR ∧ b = v_BL) ∨
      (i.val = L + 1 ∧ a = v_BL ∧ b = (x_star, y_min)) := by
    intro i
    dsimp only
    have hi_lt : i.val < L + 2 := by omega
    have h_cases : i.val + 1 < L ∨ i.val = L - 1 ∨ i.val = L ∨ i.val = L + 1 := by omega
    rcases h_cases with h1 | h2 | h3 | h4
    · left
      have hi_L : i.val < L := by omega
      have hmod : (i.val + 1) % Q.length = i.val + 1 :=
        Nat.mod_eq_of_lt (by omega)
      have ha_eq : Q[i.val]'i.isLt = C_top[i.val]'hi_L :=
        List.getElem_append_left hi_L
      have hb_eq : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega)) = C_top[i.val + 1]'h1 := by
        simp only [hmod]
        exact List.getElem_append_left h1
      rw [ha_eq, hb_eq]
      have hseg := hSeg_in_range i.val h1
      obtain ⟨ta, hta⟩ := hseg (left_mem_segment ℝ _ _)
      obtain ⟨tb, htb⟩ := hseg (right_mem_segment ℝ _ _)
      refine ⟨h1, hseg, ?_, ?_⟩
      · rw [← hta]; exact hMin_all ta
      · rw [← htb]; exact hMin_all tb
    · right; left
      have hi_L : i.val < L := by omega
      have hmod : (i.val + 1) % Q.length = L := by
        rw [h2, Nat.sub_add_cancel (by omega : 1 ≤ L)]
        exact Nat.mod_eq_of_lt (by omega)
      have ha_eq : Q[i.val]'i.isLt = (x_star + (d : ℝ), y_min) := by
        rw [List.getElem_append_left hi_L]
        simp only [h2, hCtop_last (by omega : L - 1 < L), hΓ_r01]
      have hb_eq : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega)) = v_BR := by
        simp only [hmod, Q]
        rw [List.getElem_append_right (le_refl L)]
        simp [L]
      exact ⟨h2, ha_eq, hb_eq⟩
    · right; right; left
      have hmod : (i.val + 1) % Q.length = L + 1 := by
        rw [h3]
        exact Nat.mod_eq_of_lt (by omega)
      have ha_eq : Q[i.val]'i.isLt = v_BR := by
        simp only [h3, Q]
        rw [List.getElem_append_right (le_refl L)]
        simp [L]
      have hb_eq : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega)) = v_BL := by
        simp only [hmod, Q]
        rw [List.getElem_append_right (by omega : C_top.length ≤ L + 1)]
        have hsub : L + 1 - C_top.length = 1 := by omega
        simp [hsub]
      exact ⟨h3, ha_eq, hb_eq⟩
    · right; right; right
      have hmod : (i.val + 1) % Q.length = 0 := by
        have hsum : i.val + 1 = Q.length := by omega
        rw [hsum, Nat.mod_self]
      have ha_eq : Q[i.val]'i.isLt = v_BL := by
        simp only [h4, Q]
        rw [List.getElem_append_right (by omega : C_top.length ≤ L + 1)]
        have hsub : L + 1 - C_top.length = 1 := by omega
        simp [hsub]
      have hb_eq : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega)) = (x_star, y_min) := by
        simp only [hmod]
        rw [List.getElem_append_left (by omega : 0 < C_top.length)]
        rw [hCtop_first (by omega), hΓ_r0]
      exact ⟨h4, ha_eq, hb_eq⟩

  let S_vert : Set (ℝ × ℝ) := (fun y : ℝ => (x_star + 1, y)) '' Set.Icc (y_min - 1 / 2) y_min
  have hPre_vert : IsPreconnected S_vert :=
    isPreconnected_Icc.image _ (continuous_const.prodMk continuous_id).continuousOn
  have hPre_inf : IsPreconnected S_inf := by
    have hRangeEq : S_inf = (fun t : ℝ => ((Γ t).1 + 1, (Γ t).2)) '' Set.univ :=
      Set.image_univ.symm
    rw [hRangeEq]
    exact isPreconnected_univ.image _
      (((continuous_fst.comp hCont_Γ).add continuous_const).prodMk
        (continuous_snd.comp hCont_Γ)).continuousOn

  have hDisj_vert : Disjoint S_vert (polyEdgeSet2D Q) := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, ⟨hy_lo, hy_hi⟩, rfl⟩ hz_edge
    rcases Set.mem_iUnion.mp hz_edge with ⟨i, hz_seg⟩
    rcases hEdgeQ i with ⟨_, hseg, _, _⟩ | ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩
    · obtain ⟨t, ht⟩ := hseg hz_seg
      have hy_ge : y_min ≤ y := by
        have h2 := congrArg Prod.snd ht
        dsimp at h2
        linarith [hMin_all t]
      have hy_eq : y = y_min := le_antisymm hy_hi hy_ge
      subst hy_eq
      have hmem_inf : (x_star + 1, y_min) ∈ S_inf := ⟨r₀, rfl⟩
      have hmem_rng : (x_star + 1, y_min) ∈ Set.range Γ := ⟨t, ht⟩
      exact Set.disjoint_left.mp hDisj hmem_inf hmem_rng
    · rw [ha, hb, segment_eq_image] at hz_seg
      rcases hz_seg with ⟨θ, _, hθ_eq⟩
      have h1 := congrArg Prod.fst hθ_eq
      dsimp [v_BR] at h1
      nlinarith [hd_real2]
    · rw [ha, hb, segment_eq_image] at hz_seg
      rcases hz_seg with ⟨θ, _, hθ_eq⟩
      have h2 := congrArg Prod.snd hθ_eq
      dsimp [v_BR, v_BL] at h2
      nlinarith
    · rw [ha, hb, segment_eq_image] at hz_seg
      rcases hz_seg with ⟨θ, _, hθ_eq⟩
      have h1 := congrArg Prod.fst hθ_eq
      dsimp [v_BL] at h1
      nlinarith

  have hDisj_inf : Disjoint S_inf (polyEdgeSet2D Q) := by
    rw [Set.disjoint_left]
    rintro z hz_inf hz_edge
    rcases hz_inf with ⟨t, ht_z⟩
    have hz_ge : y_min ≤ z.2 := by
      rw [← ht_z]
      exact hMin_all t
    rcases Set.mem_iUnion.mp hz_edge with ⟨i, hz_seg⟩
    rcases hEdgeQ i with ⟨_, hseg, _, _⟩ | ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩
    · exact Set.disjoint_left.mp hDisj ⟨t, ht_z⟩ (hseg hz_seg)
    · rw [ha, hb, segment_eq_image] at hz_seg
      rcases hz_seg with ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩
      have h1 := congrArg Prod.fst hθ_eq
      have h2 := congrArg Prod.snd hθ_eq
      dsimp [v_BR] at h1 h2
      have hz2_le : z.2 ≤ y_min := by nlinarith
      have hz2_eq : z.2 = y_min := le_antisymm hz2_le hz_ge
      have hz1_eq : z.1 = x_star + (d : ℝ) := by nlinarith
      have hz_eq : z = Γ (r₀ + 1) := by
        rw [hΓ_r01]
        exact Prod.ext hz1_eq hz2_eq
      exact Set.disjoint_left.mp hDisj ⟨t, ht_z⟩ ⟨r₀ + 1, hz_eq.symm⟩
    · rw [ha, hb, segment_eq_image] at hz_seg
      rcases hz_seg with ⟨θ, _, hθ_eq⟩
      have h2 := congrArg Prod.snd hθ_eq
      dsimp [v_BR, v_BL] at h2
      nlinarith
    · rw [ha, hb, segment_eq_image] at hz_seg
      rcases hz_seg with ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩
      have h1 := congrArg Prod.fst hθ_eq
      have h2 := congrArg Prod.snd hθ_eq
      dsimp [v_BL] at h1 h2
      have hz2_le : z.2 ≤ y_min := by nlinarith
      have hz2_eq : z.2 = y_min := le_antisymm hz2_le hz_ge
      have hz1_eq : z.1 = x_star := by nlinarith
      have hz_eq : z = Γ r₀ := by
        rw [hΓ_r0]
        exact Prod.ext hz1_eq hz2_eq
      exact Set.disjoint_left.mp hDisj ⟨t, ht_z⟩ ⟨r₀, hz_eq.symm⟩

  
  let pt_bot : ℝ × ℝ := (x_star + 1, y_min - 1 / 2)
  have hwRay_bot : wRay Q pt_bot = -1 := by
    unfold wRay
    rw [← Fin.sum_univ_def]
    let i_R : Fin Q.length := ⟨L - 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i_R)]
    have hTerm_R :
        edgeCrossInt (Q[i_R.val]'i_R.isLt)
          (Q[(i_R.val + 1) % Q.length]'(Nat.mod_lt _ (by omega))) pt_bot = -1 := by
      rcases hEdgeQ i_R with ⟨hi, _, _, _⟩ | ⟨_, ha, hb⟩ | ⟨hi, _, _⟩ | ⟨hi, _, _⟩
      · dsimp [i_R] at hi; omega
      · rw [ha, hb]
        unfold edgeCrossInt
        rw [ite_eq_right (by rintro ⟨h_lo, _⟩; dsimp [pt_bot] at h_lo; linarith)]
        rw [ite_eq_left (by dsimp [v_BR, pt_bot]; constructor <;> linarith)]
        rw [ite_eq_left (by dsimp [v_BR, pt_bot]; nlinarith [hd_real2])]
      · dsimp [i_R] at hi; omega
      · dsimp [i_R] at hi; omega
    have hRest0 :
        ∑ i ∈ Finset.univ.erase i_R,
          edgeCrossInt (Q[i.val]'i.isLt)
            (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega))) pt_bot = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne_R : i ≠ i_R := (Finset.mem_erase.mp hi).1
      have hval_ne : i.val ≠ L - 1 := fun h => hne_R (Fin.ext h)
      rcases hEdgeQ i with ⟨_, _, ha_ge, hb_ge⟩ | ⟨hEqR, _, _⟩ | ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩
      · unfold edgeCrossInt
        rw [ite_eq_right (by rintro ⟨h_lo, _⟩; dsimp [pt_bot] at h_lo; linarith),
            ite_eq_right (by rintro ⟨h_lo, _⟩; dsimp [pt_bot] at h_lo; linarith)]
      · exact False.elim (hval_ne hEqR)
      · rw [ha, hb]
        unfold edgeCrossInt
        rw [ite_eq_right (by rintro ⟨_, h_hi⟩; dsimp [v_BR, v_BL, pt_bot] at h_hi; linarith),
            ite_eq_right (by rintro ⟨_, h_hi⟩; dsimp [v_BR, v_BL, pt_bot] at h_hi; linarith)]
      · rw [ha, hb]
        unfold edgeCrossInt
        rw [ite_eq_left (by dsimp [v_BL, pt_bot]; constructor <;> linarith)]
        rw [ite_eq_right (by dsimp [v_BL, pt_bot]; linarith)]
    rw [hTerm_R, hRest0, add_zero]

  
  have hFoldMax : ∀ (l : List ℝ) (init : ℝ),
      init ≤ l.foldr max init ∧ ∀ r ∈ l, r ≤ l.foldr max init := by
    intro l init
    induction l with
    | nil =>
        exact ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons hd tl ih =>
        refine ⟨le_trans ih.1 (le_max_right hd _), ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | htl
        · exact le_max_left _ _
        · exact le_trans (ih.2 r htl) (le_max_right hd _)
  let X_max : ℝ := (Q.map Prod.fst).foldr max x_star
  have hXmax_bound : ∀ q ∈ Q, q.1 ≤ X_max := by
    intro q hq
    exact (hFoldMax (Q.map Prod.fst) x_star).2 q.1 (List.mem_map_of_mem hq)
  let K : ℕ := Nat.floor (X_max - x_star) + 1
  have hK_gt : X_max - x_star < (K : ℝ) := by
    dsimp [K]
    push_cast
    exact Nat.lt_floor_add_one (X_max - x_star)
  have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  let pt_far : ℝ × ℝ := ((Γ (r₀ + ((K : ℤ) : ℝ))).1 + 1, (Γ (r₀ + ((K : ℤ) : ℝ))).2)
  have hpt_far_x : pt_far.1 = x_star + (K : ℝ) * (d : ℝ) + 1 := by
    dsimp [pt_far]
    rw [hPerZ r₀ (K : ℤ)]
    dsimp [x_star]
    push_cast
    ring
  have hFar_gt_all : ∀ q ∈ Q, q.1 < pt_far.1 := by
    intro q hq
    have hq_le : q.1 ≤ X_max := hXmax_bound q hq
    rw [hpt_far_x]
    nlinarith [hd_real2, hK_nonneg, hK_gt]
  have hCrossFar0 : ∀ a b x : ℝ × ℝ, a.1 < x.1 → b.1 < x.1 → edgeCrossInt a b x = 0 := by
    intro a b x ha hb
    unfold edgeCrossInt
    split_ifs with h1 h1c h2 h2c
    · exfalso
      have hId : (x.1 - a.1) * (b.2 - a.2) - (b.1 - a.1) * (x.2 - a.2) =
          (x.1 - b.1) * (x.2 - a.2) + (x.1 - a.1) * (b.2 - x.2) := by ring
      nlinarith [h1.1, h1.2]
    · rfl
    · exfalso
      have hId : (x.1 - b.1) * (a.2 - b.2) - (a.1 - b.1) * (x.2 - b.2) =
          (x.1 - a.1) * (x.2 - b.2) + (x.1 - b.1) * (a.2 - x.2) := by ring
      nlinarith [h2.1, h2.2]
    · rfl
    · rfl
  have hwRay_far : wRay Q pt_far = 0 := by
    unfold wRay
    rw [← Fin.sum_univ_def]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact hCrossFar0 _ _ _
      (hFar_gt_all _ (List.getElem_mem i.isLt))
      (hFar_gt_all _ (List.getElem_mem (Nat.mod_lt _ (by omega))))

  
  let pt_join : ℝ × ℝ := (x_star + 1, y_min)
  have hConst := hWind.2.2.1 Q hQ_len3
  have hMem_bot : pt_bot ∈ S_vert := ⟨y_min - 1 / 2, ⟨le_rfl, by linarith⟩, rfl⟩
  have hMem_join_v : pt_join ∈ S_vert := ⟨y_min, ⟨by linarith, le_rfl⟩, rfl⟩
  have hMem_join_i : pt_join ∈ S_inf := ⟨r₀, rfl⟩
  have hMem_far : pt_far ∈ S_inf := ⟨r₀ + ((K : ℤ) : ℝ), rfl⟩
  have hEq_vj : wRay Q pt_bot = wRay Q pt_join :=
    hConst S_vert hPre_vert hDisj_vert pt_bot hMem_bot pt_join hMem_join_v
  have hEq_jf : wRay Q pt_join = wRay Q pt_far :=
    hConst S_inf hPre_inf hDisj_inf pt_join hMem_join_i pt_far hMem_far
  have hContr : (-1 : ℤ) = 0 := by
    calc (-1 : ℤ) = wRay Q pt_bot := hwRay_bot.symm
      _ = wRay Q pt_join := hEq_vj
      _ = wRay Q pt_far := hEq_jf
      _ = 0 := hwRay_far
  omega


theorem waist_band_raw_pa_and_primitive_slope : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    WindingEngineSpec →
    ∀ (W₁₁ M₂_ext : ZHCombMan3)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₂ : Set (Fin W₁₁.n → ℝ))
      (T_mer : Set (Fin M₂_ext.n → ℝ))
      (g₂_skel : (Fin W₁₁.n → ℝ) → Torus3)
      (g₂_skel_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (E_Δ : R3 → (Fin M₂_ext.n → ℝ)),
      Set.InjOn ι₂_ext M₂_ext.carrier →
      X₂ ∩ (ι₂_ext '' M₂_ext.carrier) = ι₂_ext '' T_mer →
      T_mer ⊆ M₂_ext.carrier →
      IsCompact T_mer →
      ContinuousOn g₂_skel X₂ →
      ContinuousOn g₂_skel_inv wtCutP12 →
      Set.MapsTo g₂_skel X₂ wtCutP12 →
      Set.MapsTo g₂_skel_inv wtCutP12 X₂ →
      (∀ w ∈ X₂, g₂_skel_inv (g₂_skel w) = w) →
      (∀ q ∈ wtCutP12, g₂_skel (g₂_skel_inv q) = q) →
      g₂_skel '' (ι₂_ext '' T_mer) = wtCutTmerModel →
      (∀ k : Fin 4, IsZHChartPAOn (wtColBox k) (g₂_skel_inv ∘ torus3Proj)) →
      IsZHChartPAOn (closedCube3 1) E_Δ →
      Set.InjOn E_Δ (closedCube3 1) →
      E_Δ '' closedCube3 1 ⊆ M₂_ext.carrier →
      (∀ u ∈ closedCube3 1, max (|u 0|) (|u 1|) = 1 → E_Δ u ∈ T_mer) →
      ¬ IsZHNullhomotopicLoopIn T_mer (fun t => E_Δ (zhSqRim t)) →
      ∃ (f_band_raw : ℝ × ℝ → ℝ × ℝ) (m₁ m₂ : ℤ),
        wtIsRawPAWaistBand2D (fun u => g₂_skel (ι₂_ext (E_Δ u))) f_band_raw m₁ m₂ :=
by
  intro hArr hWind W₁₁ M₂_ext ι₂_ext X₂ T_mer g₂_skel g₂_skel_inv E_Δ
    hInj_ι hInter hTmer_sub hComp_Tmer hCont_g hCont_ginv hMaps_g hMaps_ginv
    hLeft_g hRight_g hImg_Tmer hPA_col hPA_E hInj_E hSub_E hRim_E hEss_E
  have hInj_ginv : Set.InjOn g₂_skel_inv wtCutP12 := by
    intro q₁ hq₁ q₂ hq₂ hEq
    calc q₁ = g₂_skel (g₂_skel_inv q₁) := (hRight_g q₁ hq₁).symm
      _ = g₂_skel (g₂_skel_inv q₂) := by rw [hEq]
      _ = q₂ := hRight_g q₂ hq₂
  have hPA_Frim : IsZHChartPAOn (closedCube3 1) (fun u => ι₂_ext (E_Δ u)) := by
    rcases hPA_E with ⟨hCont_E, cells_E, hPart_E, hAff_E⟩
    refine ⟨ι₂_ext.continuous_of_finiteDimensional.comp_continuousOn hCont_E,
      cells_E, hPart_E, fun H hH => ?_⟩
    obtain ⟨A_H, hEq_H⟩ := hAff_E H hH
    refine ⟨ι₂_ext.toAffineMap.comp A_H, fun x hx => ?_⟩
    change ι₂_ext (E_Δ x) = ι₂_ext (A_H x)
    rw [hEq_H hx]
  obtain ⟨f_band_raw, m₁, m₂, hCont_f, hNe0, hPer, hInj_modZ2, hProj_eq, hProj_iff⟩ :=
    meridian_torus2_lift_and_nonzero_slope W₁₁ M₂_ext ι₂_ext X₂ T_mer g₂_skel g₂_skel_inv E_Δ
      hInj_ι hInter hTmer_sub hComp_Tmer hCont_g hCont_ginv hMaps_g hMaps_ginv
      hLeft_g hRight_g hImg_Tmer hPA_E.1 hInj_E hSub_E hRim_E hEss_E
  have hSqMax1 : ∀ s : ℝ,
      max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1 := by
    intro s
    unfold sqPerimParam
    rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
    dsimp only
    rw [show (8 : ℝ) * 1 = 8 by ring,
        show (2 : ℝ) * 1 = 2 by ring,
        show (3 : ℝ) * 1 = 3 by ring,
        show (4 : ℝ) * 1 = 4 by ring,
        show (5 : ℝ) * 1 = 5 by ring,
        show (6 : ℝ) * 1 = 6 by ring,
        show (-7 : ℝ) * 1 = -7 by ring]
    set u : ℝ := s - 8 * (Int.floor (s / 8) : ℝ)
    have hu_lo : 0 ≤ u := by
      have hf : (Int.floor (s / 8) : ℝ) ≤ s / 8 := Int.floor_le (s / 8)
      linarith
    have hu_hi : u < 8 := by
      have hf : s / 8 < (Int.floor (s / 8) : ℝ) + 1 := Int.lt_floor_add_one (s / 8)
      linarith
    by_cases h2 : u < 2
    · rw [if_pos h2]
      dsimp only
      rw [abs_one]
      exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · rw [if_neg h2]
      by_cases h4 : u < 4
      · rw [if_pos h4]
        dsimp only
        rw [abs_one]
        exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rw [if_neg h4]
        by_cases h6 : u < 6
        · rw [if_pos h6]
          dsimp only
          rw [abs_neg, abs_one]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        · rw [if_neg h6]
          dsimp only
          rw [abs_neg, abs_one]
          exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hInvProj_eq : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      let xy := sqPerimParam 1 (8 * θ)
      g₂_skel_inv (wtMerTorusProj (f_band_raw (θ, s))) =
        ι₂_ext (E_Δ (BraidClosure.mkR3 xy.1 xy.2 s)) := by
    intro θ hθ s hs
    dsimp only
    let xy := sqPerimParam 1 (8 * θ)
    let u_pt : R3 := BraidClosure.mkR3 xy.1 xy.2 s
    have hmax : max (|xy.1|) (|xy.2|) = 1 := hSqMax1 (8 * θ)
    have hu_0 : u_pt 0 = xy.1 := by simp [u_pt, BraidClosure.mkR3]
    have hu_1 : u_pt 1 = xy.2 := by simp [u_pt, BraidClosure.mkR3]
    have hu_2 : u_pt 2 = s := by simp [u_pt, BraidClosure.mkR3]
    have hu_cube : u_pt ∈ closedCube3 1 := by
      intro i
      fin_cases i
      · change |u_pt 0| ≤ 1
        rw [hu_0]
        exact le_trans (le_max_left _ _) (le_of_eq hmax)
      · change |u_pt 1| ≤ 1
        rw [hu_1]
        exact le_trans (le_max_right _ _) (le_of_eq hmax)
      · change |u_pt 2| ≤ 1
        rw [hu_2]
        exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hu_rim : max (|u_pt 0|) (|u_pt 1|) = 1 := by
      rw [hu_0, hu_1]
      exact hmax
    have hEu_T : E_Δ u_pt ∈ T_mer := hRim_E u_pt hu_cube hu_rim
    have hw_img : ι₂_ext (E_Δ u_pt) ∈ ι₂_ext '' T_mer := ⟨E_Δ u_pt, hEu_T, rfl⟩
    rw [← hInter] at hw_img
    have hw_X2 : ι₂_ext (E_Δ u_pt) ∈ X₂ := hw_img.1
    calc g₂_skel_inv (wtMerTorusProj (f_band_raw (θ, s)))
        = g₂_skel_inv (g₂_skel (ι₂_ext (E_Δ u_pt))) := by
            rw [hProj_eq θ hθ s hs]
      _ = ι₂_ext (E_Δ u_pt) := hLeft_g (ι₂_ext (E_Δ u_pt)) hw_X2
  obtain ⟨bTris, hDet, hDisj, hCover, hAff⟩ :=
    waist_band_2d_arrangement_flag_triangulation hArr W₁₁.n g₂_skel_inv
      (fun u => ι₂_ext (E_Δ u)) f_band_raw hInj_ginv hPA_col hPA_Frim hCont_f hInvProj_eq
      (fun p₁ p₂ h => (hProj_iff p₁ p₂).mp h)
  have hgcd : Int.gcd m₁ m₂ = 1 :=
    pa_periodic_waist_band_primitive_slope hWind f_band_raw m₁ m₂ bTris
      hCont_f hNe0 hPer hInj_modZ2 hDet hCover hAff
  exact ⟨f_band_raw, m₁, m₂, hCont_f, hgcd, hPer, hInj_modZ2, hProj_eq,
    ⟨bTris, hDet, hDisj, hCover, hAff⟩⟩


theorem meridional_slope_commutator_and_collar_bridge : (∀ (e_rim : R3 → Torus3) (f_band : ℝ × ℝ → ℝ × ℝ),
      Set.MapsTo e_rim {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| ≤ 1 / 2} wtCutTmerModel →
      Set.InjOn e_rim {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| ≤ 1 / 2} →
      wtIsValidPAWaistBand2D e_rim f_band →
      ∃ (σ₀ σ₂ : ℝ) (Ψ_col Ψ_col_inv : Torus3 → Torus3),
        (σ₀ = 1 ∨ σ₀ = -1) ∧
        (σ₂ = 1 ∨ σ₂ = -1) ∧
        ContinuousOn Ψ_col wtCutRcol ∧
        ContinuousOn Ψ_col_inv wtCutRcol ∧
        Set.MapsTo Ψ_col wtCutRcol wtCutRcol ∧
        Set.MapsTo Ψ_col_inv wtCutRcol wtCutRcol ∧
        Set.MapsTo Ψ_col wtCutTmerModel wtCutTmerModel ∧
        Set.MapsTo Ψ_col_inv wtCutTmerModel wtCutTmerModel ∧
        (∀ q ∈ wtCutRcol, Ψ_col_inv (Ψ_col q) = q) ∧
        (∀ q ∈ wtCutRcol, Ψ_col (Ψ_col_inv q) = q) ∧
        (∀ x : R3, x ∈ closedCube3 (1 / 2) → max (|x 0|) (|x 1|) = 1 / 4 →
          Ψ_col (torus3Proj x) = torus3Proj x ∧ Ψ_col_inv (torus3Proj x) = torus3Proj x) ∧
        (∀ x : R3, x ∈ closedCube3 (1 / 2) → max (|x 0|) (|x 1|) = 1 / 8 → 1 / 8 ≤ |x 2| →
          Ψ_col_inv (torus3Proj x) = e_rim (wtP3MapU σ₀ σ₂ x))) →
    ∀ (W₁₁ M₂_ext : ZHCombMan3)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₂ : Set (Fin W₁₁.n → ℝ))
      (T_mer : Set (Fin M₂_ext.n → ℝ))
      (g₂_skel : (Fin W₁₁.n → ℝ) → Torus3)
      (g₂_skel_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (Φ₁₁' : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ_hat₂ : (Fin M₂_ext.n → ℝ) → ℝ × ℝ × AddCircle (1 : ℝ))
      (E_Δ : R3 → (Fin M₂_ext.n → ℝ))
      (f_band_raw : ℝ × ℝ → ℝ × ℝ)
      (m₁ m₂ : ℤ),
      Set.InjOn ι₂_ext M₂_ext.carrier →
      X₂ ⊆ W₁₁.carrier →
      ι₂_ext '' M₂_ext.carrier ⊆ W₁₁.carrier →
      X₂ ∩ (ι₂_ext '' M₂_ext.carrier) = ι₂_ext '' T_mer →
      T_mer ⊆ M₂_ext.carrier →
      T_mer ⊆ M₂_ext.bdryCarrier →
      IsCompact T_mer →
      ContinuousOn g₂_skel X₂ →
      ContinuousOn g₂_skel_inv wtCutP12 →
      Set.MapsTo g₂_skel X₂ wtCutP12 →
      Set.MapsTo g₂_skel_inv wtCutP12 X₂ →
      (∀ w ∈ X₂, g₂_skel_inv (g₂_skel w) = w) →
      (∀ q ∈ wtCutP12, g₂_skel (g₂_skel_inv q) = q) →
      g₂_skel '' (ι₂_ext '' T_mer) = wtCutTmerModel →
      ContinuousOn Φ₁₁' W₁₁.carrier →
      ContinuousOn Φ_hat₂ M₂_ext.carrier →
      (∀ w ∈ M₂_ext.carrier,
        (QuotientAddGroup.mk (Φ_hat₂ w).1,
          QuotientAddGroup.mk (Φ_hat₂ w).2.1, (Φ_hat₂ w).2.2) = Φ₁₁' (ι₂_ext w)) →
      (∀ γ : ℝ → (Fin M₂_ext.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₂_ext.carrier →
        IsZHNullhomotopicLoopIn Set.univ (fun t => (Φ_hat₂ (γ t)).2.2) →
        IsZHNullhomotopicLoopIn M₂_ext.carrier γ) →
      ContinuousOn E_Δ (closedCube3 1) →
      Set.InjOn E_Δ (closedCube3 1) →
      E_Δ '' closedCube3 1 ⊆ M₂_ext.carrier →
      (∀ u ∈ closedCube3 1, E_Δ u ∈ M₂_ext.bdryCarrier ↔ max (|u 0|) (|u 1|) = 1) →
      (∀ u ∈ closedCube3 1, max (|u 0|) (|u 1|) = 1 → E_Δ u ∈ T_mer) →
      IsClosed (M₂_ext.carrier \ (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 1 / 2})) →
      wtIsRawPAWaistBand2D (fun u => g₂_skel (ι₂_ext (E_Δ u))) f_band_raw m₁ m₂ →
      wtIsValidPAWaistBand2D (fun u => g₂_skel (ι₂_ext (E_Δ u))) f_band_raw ∧
      IsPreconnected (T_mer \ (E_Δ '' {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| < 1 / 2})) :=
by
  classical
  intro hUntangle W₁₁ M₂_ext ι₂_ext X₂ T_mer g₂_skel g₂_skel_inv Φ₁₁' Φ_hat₂ E_Δ f_band_raw m₁ m₂
    hInj_ι2ext hX2_sub_W hM2_sub_W hInter_X2_M2ext hTmer_sub_carr hTmer_sub_bdry hComp_Tmer
    hCont_g2 hCont_g2inv hMaps_g2 hMaps_g2inv hLeft_g2 hRight_g2 hImg_Tmer
    hCont_Φ11' hCont_Φhat2 hΦhat2_eq hLoopRefl
    hEΔ_cont hEΔ_inj hEΔ_sub hEΔ_bdry hEΔ_rim hCl_Rcomp hRawBand

  
  
  
  have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
    intro P h0 h1 h2 i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hmk0 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]
  have hmk1 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]
  have hmk2 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]
  have hmk_self : ∀ u : R3, BraidClosure.mkR3 (u 0) (u 1) (u 2) = u := by
    intro u; ext i; fin_cases i <;> simp [BraidClosure.mkR3]

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_mkR3 : ∀ {Y : Type} [TopologicalSpace Y] {f₀ f₁ f₂ : Y → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun y => BraidClosure.mkR3 (f₀ y) (f₁ y) (f₂ y)) := by
    intro Y _ f₀ f₁ f₂ h₀ h₁ h₂
    unfold BraidClosure.mkR3
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp <;> assumption

  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  letI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hCont_q1 : Continuous q1 := continuous_quot_mk
  have hc1 : IsCoveringMap q1 := AddCircle.isCoveringMap_coe (1 : ℝ)

  have hCont_torus3Proj : Continuous torus3Proj := by
    unfold torus3Proj
    exact (hCont_q1.comp (hCont_coord 0)).prodMk
      ((hCont_q1.comp (hCont_coord 1)).prodMk (hCont_q1.comp (hCont_coord 2)))

  have hq1_zero_iff : ∀ x : ℝ, q1 x = 0 ↔ ∃ k : ℤ, x = (k : ℝ) := by
    intro x
    change (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) = 0 ↔ ∃ k : ℤ, x = (k : ℝ)
    rw [show (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) from rfl]
    rw [AddCircle.coe_eq_zero_iff (1 : ℝ)]
    simp [zsmul_eq_mul, eq_comm]

  have hq1_int : ∀ k : ℤ, q1 (k : ℝ) = 0 := fun k => (hq1_zero_iff (k : ℝ)).mpr ⟨k, rfl⟩
  let q1_hom : ℝ →+ AddCircle (1 : ℝ) := QuotientAddGroup.mk' _
  have hq1_add : ∀ x y : ℝ, q1 (x + y) = q1 x + q1 y := fun x y => q1_hom.map_add x y
  have hq1_sub : ∀ x y : ℝ, q1 (x - y) = q1 x - q1 y := fun x y => q1_hom.map_sub x y
  have hq1_zsmul : ∀ (k : ℤ) (x : ℝ), q1 ((k : ℝ) * x) = k • q1 x := by
    intro k x
    change q1_hom ((k : ℝ) * x) = k • q1_hom x
    rw [← zsmul_eq_mul, map_zsmul]
  have hq1_add_int : ∀ (x : ℝ) (k : ℤ), q1 (x + (k : ℝ)) = q1 x := by
    intro x k; rw [hq1_add, hq1_int, add_zero]
  have hq1_sub_int : ∀ (x : ℝ) (k : ℤ), q1 (x - (k : ℝ)) = q1 x := by
    intro x k; rw [hq1_sub, hq1_int, sub_zero]

  have hq1_inj_small : ∀ x y : ℝ, |x - y| < 1 → q1 x = q1 y → x = y := by
    intro x y hlt hEq
    have hz : q1 (x - y) = 0 := by rw [hq1_sub, hEq, sub_self]
    obtain ⟨k, hk⟩ := (hq1_zero_iff (x - y)).mp hz
    rw [hk] at hlt
    rcases abs_lt.mp hlt with ⟨hlo, hhi⟩
    have hk_lo : (-1 : ℤ) < k := by exact_mod_cast hlo
    have hk_hi : k < (1 : ℤ) := by exact_mod_cast hhi
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero] at hk
    linarith

  have hAbsEq : ∀ {x y : R3},
      x ∈ closedCube3 (1 / 2) → y ∈ closedCube3 (1 / 2) →
      torus3Proj x = torus3Proj y → ∀ i : Fin 3, |x i| = |y i| := by
    intro x y hx hy hEq i
    have hqi : q1 (x i) = q1 (y i) := by
      fin_cases i
      · exact congrArg Prod.fst hEq
      · exact congrArg (fun p => p.2.1) hEq
      · exact congrArg (fun p => p.2.2) hEq
    have hz : q1 (x i - y i) = 0 := by rw [hq1_sub, hqi, sub_self]
    obtain ⟨k, hk⟩ := (hq1_zero_iff (x i - y i)).mp hz
    rcases abs_le.mp (hx i) with ⟨hx_lo, hx_hi⟩
    rcases abs_le.mp (hy i) with ⟨hy_lo, hy_hi⟩
    have hk_lo : (-1 : ℝ) ≤ (k : ℝ) := by linarith
    have hk_hi : (k : ℝ) ≤ 1 := by linarith
    have hk_lo' : (-1 : ℤ) ≤ k := by exact_mod_cast hk_lo
    have hk_hi' : k ≤ (1 : ℤ) := by exact_mod_cast hk_hi
    have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · simp only [Int.cast_zero] at hk
      have hxy : x i = y i := by linarith
      rw [hxy]
    · simp only [Int.cast_one] at hk
      have hxi : x i = 1 / 2 := by linarith
      have hyi : y i = -(1 / 2) := by linarith
      rw [hxi, hyi]; norm_num
    · simp only [Int.cast_neg, Int.cast_one] at hk
      have hxi : x i = -(1 / 2) := by linarith
      have hyi : y i = 1 / 2 := by linarith
      rw [hxi, hyi]; norm_num

  have hNull_lift_eq : ∀ (γ : ℝ → AddCircle (1 : ℝ)) (L : ℝ → ℝ),
      ContinuousOn L (Set.Icc (0 : ℝ) 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, q1 (L t) = γ t) →
      IsZHNullhomotopicLoopIn Set.univ γ →
      L 1 = L 0 := by
    intro γ L hCont_L hLift_L ⟨H, p₀, _, hCont_H, _, hLoop_H, hEnd_H⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hγ01 : γ 0 = γ 1 := by
      rw [← (hEnd_H 0 h0_mem).1, hLoop_H 0 h0_mem, (hEnd_H 1 h1_mem).1]
    have hq1_diff : q1 (L 1 - L 0) = 0 := by
      rw [hq1_sub, hLift_L 1 h1_mem, hLift_L 0 h0_mem, hγ01, sub_self]
    let emb2 : ↑unitInterval × ↑unitInterval → ℝ × ℝ := fun st => (st.1.1, st.2.1)
    have hCont_emb2 : Continuous emb2 :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    let H_map : C(↑unitInterval × ↑unitInterval, AddCircle (1 : ℝ)) :=
      ⟨fun st => H (emb2 st), hCont_H.comp_continuous hCont_emb2 (fun st => ⟨st.1.2, st.2.2⟩)⟩
    let f₀ : C(↑unitInterval, ℝ) :=
      ⟨fun t => L t.1, hCont_L.comp_continuous continuous_subtype_val (fun t => t.2)⟩
    have hH0 : ∀ t : ↑unitInterval, H_map (0, t) = q1 (f₀ t) := by
      intro t
      change H (0, t.1) = q1 (L t.1)
      rw [(hEnd_H t.1 t.2).1, hLift_L t.1 t.2]
    let H_til := hc1.liftHomotopy H_map f₀ hH0
    have hHtil_zero : ∀ t : ↑unitInterval, H_til (0, t) = L t.1 :=
      hc1.liftHomotopy_zero H_map f₀ hH0
    have hHtil_lifts : ∀ st : ↑unitInterval × ↑unitInterval, q1 (H_til st) = H (st.1.1, st.2.1) :=
      fun st => congrFun (hc1.liftHomotopy_lifts H_map f₀ hH0) st
    have hSide : ∀ s : ↑unitInterval, H_til (s, 1) = H_til (s, 0) + (L 1 - L 0) := by
      let g_s1 : ↑unitInterval → ℝ := fun s => H_til (s, 1)
      let g_s0 : ↑unitInterval → ℝ := fun s => H_til (s, 0) + (L 1 - L 0)
      have hCont_gs1 : Continuous g_s1 :=
        H_til.continuous.comp (continuous_id.prodMk continuous_const)
      have hCont_gs0 : Continuous g_s0 :=
        (H_til.continuous.comp (continuous_id.prodMk continuous_const)).add continuous_const
      have hfn := hc1.eq_of_comp_eq hCont_gs1 hCont_gs0
        (funext fun s => by
          change q1 (H_til (s, 1)) = q1 (H_til (s, 0) + (L 1 - L 0))
          rw [hHtil_lifts (s, 1), hq1_add, hHtil_lifts (s, 0), hq1_diff, add_zero]
          exact (hLoop_H s.1 s.2).symm)
        (0 : ↑unitInterval)
        (by
          change H_til (0, 1) = H_til (0, 0) + (L 1 - L 0)
          rw [hHtil_zero 1, hHtil_zero 0]
          change L 1 = L 0 + (L 1 - L 0)
          ring)
      exact fun s => congrFun hfn s
    have hTop : ∀ t : ↑unitInterval, H_til (1, t) = H_til (1, 0) := by
      let g_1t : ↑unitInterval → ℝ := fun t => H_til (1, t)
      let g_10 : ↑unitInterval → ℝ := fun _ => H_til (1, 0)
      have hCont_g1t : Continuous g_1t :=
        H_til.continuous.comp (continuous_const.prodMk continuous_id)
      have hCont_g10 : Continuous g_10 := continuous_const
      have hfn := hc1.eq_of_comp_eq hCont_g1t hCont_g10
        (funext fun t => by
          change q1 (H_til (1, t)) = q1 (H_til (1, 0))
          rw [hHtil_lifts (1, t), hHtil_lifts (1, 0)]
          change H (1, t.1) = H (1, 0)
          rw [(hEnd_H t.1 t.2).2, (hEnd_H 0 h0_mem).2])
        (0 : ↑unitInterval)
        rfl
      exact fun t => congrFun hfn t
    have h1 := hSide 1
    have h2 := hTop 1
    linarith

  
  
  
  let g₃ : ℝ → ℝ × ℝ := fun u =>
    if u ≤ 3 / 4 then (-(1 / 8 : ℝ), 5 / 8 - u) else (-7 / 8 + u, -(1 / 8 : ℝ))
  let g₂ : ℝ → ℝ × ℝ := fun u =>
    if u ≤ 1 / 2 then (3 / 8 - u, (1 / 8 : ℝ)) else g₃ u
  let g₀ : ℝ → ℝ × ℝ := fun u =>
    if u ≤ 1 / 4 then ((1 / 8 : ℝ), -1 / 8 + u) else g₂ u

  have hCont_g3 : Continuous g₃ := by
    refine Continuous.if_le (continuous_const.prodMk (continuous_const.sub continuous_id))
      ((continuous_const.add continuous_id).prodMk continuous_const)
      continuous_id continuous_const ?_
    intro u hu; rw [hu]; ext <;> norm_num
  have hCont_g2_fn : Continuous g₂ := by
    refine Continuous.if_le ((continuous_const.sub continuous_id).prodMk continuous_const)
      hCont_g3 continuous_id continuous_const ?_
    intro u hu; rw [hu]; dsimp [g₃]; rw [if_pos (by norm_num)]; ext <;> norm_num
  have hCont_g0 : Continuous g₀ := by
    refine Continuous.if_le (continuous_const.prodMk (continuous_const.add continuous_id))
      hCont_g2_fn continuous_id continuous_const ?_
    intro u hu; rw [hu]; dsimp [g₂]; rw [if_pos (by norm_num)]; ext <;> norm_num

  have hg0_ends : g₀ 0 = g₀ (0 + 1) := by
    dsimp [g₀, g₂, g₃]
    norm_num

  let γ_perim : AddCircle (1 : ℝ) → ℝ × ℝ := AddCircle.liftIco (1 : ℝ) (0 : ℝ) g₀
  have hCont_γperim : Continuous γ_perim :=
    AddCircle.liftIco_continuous hg0_ends hCont_g0.continuousOn

  have hγ_on_Ico : ∀ u ∈ Set.Ico (0 : ℝ) 1, γ_perim (q1 u) = g₀ u := by
    intro u hu
    have hu' : u ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using hu
    exact AddCircle.liftIco_coe_apply hu'

  have hγ_on_Icc : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ_perim (q1 u) = g₀ u := by
    intro u ⟨hu0, hu1⟩
    rcases lt_or_eq_of_le hu1 with hlt | rfl
    · exact hγ_on_Ico u ⟨hu0, hlt⟩
    · have hq1_10 : q1 1 = q1 0 := by
        simpa using hq1_add_int 0 1
      rw [hq1_10, hγ_on_Ico 0 ⟨le_rfl, zero_lt_one⟩]
      dsimp [g₀, g₂, g₃]; norm_num

  have hγ_eq_sq18 : ∀ a : ℝ, γ_perim (q1 a) = sqPerimParam (1 / 8) a := by
    intro a
    let k : ℤ := Int.floor a
    let u : ℝ := a - (k : ℝ)
    have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le a)
    have hu1 : u < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one a)
    have hqa : q1 a = q1 u := by
      have ha : a = u + (k : ℝ) := (sub_add_cancel a (k : ℝ)).symm
      rw [ha, hq1_add_int]
    rw [hqa, hγ_on_Ico u ⟨hu0, hu1⟩]
    unfold sqPerimParam
    rw [if_neg (by norm_num : ¬ ((1 / 8 : ℝ) ≤ 0))]
    have hp1 : (8 : ℝ) * (1 / 8) = 1 := by norm_num
    have ha1 : a / ((8 : ℝ) * (1 / 8)) = a := by rw [hp1, div_one]
    have hred : a - 8 * (1 / 8) * (Int.floor (a / (8 * (1 / 8))) : ℝ) = u := by
      rw [ha1, hp1, one_mul]
    simp only [hred]
    have h2 : (2 : ℝ) * (1 / 8) = 1 / 4 := by norm_num
    have h4 : (4 : ℝ) * (1 / 8) = 1 / 2 := by norm_num
    have h6 : (6 : ℝ) * (1 / 8) = 3 / 4 := by norm_num
    simp only [h2, h4, h6]
    dsimp [g₀, g₂, g₃]
    by_cases hle1 : u ≤ 1 / 4
    · rw [if_pos hle1]
      rcases lt_or_eq_of_le hle1 with hlt1 | heq1
      · rw [if_pos hlt1]; ring_nf
      · rw [heq1]; norm_num
    · rw [if_neg hle1, if_neg (fun hlt => hle1 (le_of_lt hlt))]
      by_cases hle2 : u ≤ 1 / 2
      · rw [if_pos hle2]
        rcases lt_or_eq_of_le hle2 with hlt2 | heq2
        · rw [if_pos hlt2]; ring_nf
        · rw [heq2]; norm_num
      · rw [if_neg hle2, if_neg (fun hlt => hle2 (le_of_lt hlt))]
        by_cases hle3 : u ≤ 3 / 4
        · rw [if_pos hle3]
          rcases lt_or_eq_of_le hle3 with hlt3 | heq3
          · rw [if_pos hlt3]; ring_nf
          · rw [heq3]; norm_num
        · rw [if_neg hle3, if_neg (fun hlt => hle3 (le_of_lt hlt))]
          ring_nf

  have hsq1_eq_8 : ∀ a : ℝ,
      sqPerimParam 1 (8 * a) = (8 * (γ_perim (q1 a)).1, 8 * (γ_perim (q1 a)).2) := by
    intro a
    rw [hγ_eq_sq18 a]
    unfold sqPerimParam
    rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0)), if_neg (by norm_num : ¬ ((1 / 8 : ℝ) ≤ 0))]
    let u : ℝ := a - (Int.floor a : ℝ)
    have hdiv8 : (8 * a) / ((8 : ℝ) * 1) = a := by ring
    have hp1 : (8 : ℝ) * (1 / 8) = 1 := by norm_num
    have ha1 : a / ((8 : ℝ) * (1 / 8)) = a := by rw [hp1, div_one]
    have hred8 : 8 * a - 8 * 1 * (Int.floor ((8 * a) / (8 * 1)) : ℝ) = 8 * u := by
      rw [hdiv8]
      change 8 * a - 8 * 1 * (Int.floor a : ℝ) = 8 * (a - (Int.floor a : ℝ))
      ring
    have hred1 : a - 8 * (1 / 8) * (Int.floor (a / (8 * (1 / 8))) : ℝ) = u := by
      rw [ha1, hp1, one_mul]
    simp only [hred8, hred1]
    have h2_1 : (2 : ℝ) * 1 = 2 := by norm_num
    have h4_1 : (4 : ℝ) * 1 = 4 := by norm_num
    have h6_1 : (6 : ℝ) * 1 = 6 := by norm_num
    simp only [h2_1, h4_1, h6_1]
    by_cases h1 : u < 2 * (1 / 8)
    · have h1' : 8 * u < 2 := by linarith
      rw [if_pos h1', if_pos h1]; ext <;> dsimp only <;> ring
    · have h1' : ¬ (8 * u < 2) := by linarith
      rw [if_neg h1', if_neg h1]
      by_cases h2 : u < 4 * (1 / 8)
      · have h2' : 8 * u < 4 := by linarith
        rw [if_pos h2', if_pos h2]; ext <;> dsimp only <;> ring
      · have h2' : ¬ (8 * u < 4) := by linarith
        rw [if_neg h2', if_neg h2]
        by_cases h3 : u < 6 * (1 / 8)
        · have h3' : 8 * u < 6 := by linarith
          rw [if_pos h3', if_pos h3]; ext <;> dsimp only <;> ring
        · have h3' : ¬ (8 * u < 6) := by linarith
          rw [if_neg h3', if_neg h3]; ext <;> dsimp only <;> ring

  have hg0_max : ∀ u ∈ Set.Ico (0 : ℝ) 1, max (|(g₀ u).1|) (|(g₀ u).2|) = 1 / 8 := by
    intro u ⟨hu0, hu1⟩
    dsimp [g₀, g₂, g₃]
    split_ifs with h1 h2 h3 <;> dsimp only
    · have habs : |-1 / 8 + u| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [show |(1 / 8 : ℝ)| = 1 / 8 by norm_num]
      exact max_eq_left habs
    · have habs : |3 / 8 - u| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [show |(1 / 8 : ℝ)| = 1 / 8 by norm_num]
      exact max_eq_right habs
    · have habs : |5 / 8 - u| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [show |-(1 / 8 : ℝ)| = 1 / 8 by norm_num]
      exact max_eq_left habs
    · have habs : |-7 / 8 + u| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [show |-(1 / 8 : ℝ)| = 1 / 8 by norm_num]
      exact max_eq_right habs

  have hγ_max : ∀ p : AddCircle (1 : ℝ), max (|(γ_perim p).1|) (|(γ_perim p).2|) = 1 / 8 := by
    intro p
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective p
    let k : ℤ := Int.floor a
    let u : ℝ := a - (k : ℝ)
    have hu : u ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le a), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one a)⟩
    have hqa : q1 a = q1 u := by
      have ha : a = u + (k : ℝ) := (sub_add_cancel a (k : ℝ)).symm
      rw [ha, hq1_add_int]
    change max (|(γ_perim (q1 a)).1|) (|(γ_perim (q1 a)).2|) = 1 / 8
    rw [hqa, hγ_on_Ico u hu]
    exact hg0_max u hu

  let π_mer : wtTorus2 → Torus3 := fun z =>
    (q1 (γ_perim z.1).1, q1 (γ_perim z.1).2, z.2)

  have hCont_πmer : Continuous π_mer :=
    (hCont_q1.comp (continuous_fst.comp (hCont_γperim.comp continuous_fst))).prodMk
      ((hCont_q1.comp (continuous_snd.comp (hCont_γperim.comp continuous_fst))).prodMk
        continuous_snd)

  have hπmer_proj : ∀ a b : ℝ, π_mer (q1 a, q1 b) = wtMerTorusProj (a, b) := by
    intro a b
    dsimp [π_mer, wtMerTorusProj, torus3Proj]
    rw [hγ_eq_sq18 a, hmk0, hmk1, hmk2]

  have hMaps_πmer : Set.MapsTo π_mer Set.univ wtCutTmerModel := by
    intro z _
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective z.1
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective z.2
    let k : ℤ := Int.floor (b + 1 / 2)
    let b_rep : ℝ := b - (k : ℝ)
    have hb_rep_abs : |b_rep| ≤ 1 / 2 := by
      change |b - (Int.floor (b + 1 / 2) : ℝ)| ≤ 1 / 2
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [Int.floor_le (b + 1 / 2)]
      · linarith [Int.lt_floor_add_one (b + 1 / 2)]
    have hqb : q1 b_rep = z.2 := by
      have hbeq : b = b_rep + (k : ℝ) := (sub_add_cancel b (k : ℝ)).symm
      rw [← hb]; change q1 b_rep = q1 b; rw [hbeq, hq1_add_int]
    let xy := γ_perim z.1
    have hmax_xy : max (|xy.1|) (|xy.2|) = 1 / 8 := hγ_max z.1
    have hxy1 : |xy.1| ≤ 1 / 2 := le_trans (le_trans (le_max_left _ _) (le_of_eq hmax_xy)) (by norm_num)
    have hxy2 : |xy.2| ≤ 1 / 2 := le_trans (le_trans (le_max_right _ _) (le_of_eq hmax_xy)) (by norm_num)
    let x : R3 := BraidClosure.mkR3 xy.1 xy.2 b_rep
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · refine hFin3 ?_ ?_ ?_
      · rw [hmk0]; exact hxy1
      · rw [hmk1]; exact hxy2
      · rw [hmk2]; exact hb_rep_abs
    · rw [hmk0, hmk1]; exact hmax_xy
    · dsimp [torus3Proj, π_mer, x, xy]
      rw [hmk0, hmk1, hmk2]
      exact Prod.ext rfl (Prod.ext rfl hqb)

  have hInj_g0 : Set.InjOn g₀ (Set.Ico (0 : ℝ) 1) := by
    intro u₁ ⟨hu₁0, hu₁1⟩ u₂ ⟨hu₂0, hu₂1⟩ hEq
    dsimp [g₀, g₂, g₃] at hEq
    split_ifs at hEq <;> rcases Prod.ext_iff.mp hEq with ⟨hA, hB⟩ <;> dsimp only at hA hB <;> linarith

  have hInj_πmer : Function.Injective π_mer := by
    rintro ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩ hEq
    have hp2 : p₂ = p₂' := congrArg (fun q : Torus3 => q.2.2) hEq
    have hq_fst : q1 (γ_perim p₁).1 = q1 (γ_perim p₁').1 := congrArg Prod.fst hEq
    have hq_snd : q1 (γ_perim p₁).2 = q1 (γ_perim p₁').2 := congrArg (fun q : Torus3 => q.2.1) hEq
    have hb1 : |(γ_perim p₁).1| ≤ 1 / 8 := le_trans (le_max_left _ _) (le_of_eq (hγ_max p₁))
    have hb1' : |(γ_perim p₁').1| ≤ 1 / 8 := le_trans (le_max_left _ _) (le_of_eq (hγ_max p₁'))
    have hb2 : |(γ_perim p₁).2| ≤ 1 / 8 := le_trans (le_max_right _ _) (le_of_eq (hγ_max p₁))
    have hb2' : |(γ_perim p₁').2| ≤ 1 / 8 := le_trans (le_max_right _ _) (le_of_eq (hγ_max p₁'))
    have hd1 : |(γ_perim p₁).1 - (γ_perim p₁').1| < 1 :=
      lt_of_le_of_lt (abs_sub (γ_perim p₁).1 (γ_perim p₁').1) (by linarith)
    have hd2 : |(γ_perim p₁).2 - (γ_perim p₁').2| < 1 :=
      lt_of_le_of_lt (abs_sub (γ_perim p₁).2 (γ_perim p₁').2) (by linarith)
    have hγ_eq : γ_perim p₁ = γ_perim p₁' :=
      Prod.ext (hq1_inj_small _ _ hd1 hq_fst) (hq1_inj_small _ _ hd2 hq_snd)
    obtain ⟨a₁, rfl⟩ := QuotientAddGroup.mk_surjective p₁
    obtain ⟨a₂, rfl⟩ := QuotientAddGroup.mk_surjective p₁'
    let u₁ : ℝ := a₁ - (Int.floor a₁ : ℝ)
    let u₂ : ℝ := a₂ - (Int.floor a₂ : ℝ)
    have hu₁ : u₁ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le a₁), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one a₁)⟩
    have hu₂ : u₂ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le a₂), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one a₂)⟩
    have hqa₁ : q1 a₁ = q1 u₁ := by
      have h : a₁ = u₁ + (Int.floor a₁ : ℝ) := (sub_add_cancel a₁ (Int.floor a₁ : ℝ)).symm
      rw [h, hq1_add_int]
    have hqa₂ : q1 a₂ = q1 u₂ := by
      have h : a₂ = u₂ + (Int.floor a₂ : ℝ) := (sub_add_cancel a₂ (Int.floor a₂ : ℝ)).symm
      rw [h, hq1_add_int]
    change γ_perim (q1 a₁) = γ_perim (q1 a₂) at hγ_eq
    rw [hqa₁, hqa₂, hγ_on_Ico u₁ hu₁, hγ_on_Ico u₂ hu₂] at hγ_eq
    have hu_eq : u₁ = u₂ := hInj_g0 hu₁ hu₂ hγ_eq
    have hp1 : q1 a₁ = q1 a₂ := by rw [hqa₁, hqa₂, hu_eq]
    exact Prod.ext hp1 hp2

  have hSurj_πmer : ∀ q ∈ wtCutTmerModel, ∃ z : wtTorus2, π_mer z = q := by
    rintro q ⟨x, ⟨hx_cube, hx_max⟩, rfl⟩
    have hx0_le : |x 0| ≤ 1 / 8 := le_trans (le_max_left _ _) (le_of_eq hx_max)
    have hx1_le : |x 1| ≤ 1 / 8 := le_trans (le_max_right _ _) (le_of_eq hx_max)
    rcases abs_le.mp hx0_le with ⟨hx0_lo, hx0_hi⟩
    rcases abs_le.mp hx1_le with ⟨hx1_lo, hx1_hi⟩
    have hex_a : ∃ a ∈ Set.Icc (0 : ℝ) 1, g₀ a = (x 0, x 1) := by
      rcases max_choice (|x 0|) (|x 1|) with hmax0 | hmax1
      · rw [hmax0] at hx_max
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 8)).mp hx_max with hx0_pos | hx0_neg
        · refine ⟨1 / 8 + x 1, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp [g₀]; rw [if_pos (by linarith), hx0_pos]; ext <;> dsimp <;> ring
        · refine ⟨5 / 8 - x 1, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp [g₀, g₂, g₃]
          by_cases h1 : x 1 = 1 / 8
          · rw [h1, hx0_neg]; norm_num
          · have hlt : x 1 < 1 / 8 := lt_of_le_of_ne hx1_hi h1
            rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith), hx0_neg]
            ext <;> dsimp <;> ring
      · rw [hmax1] at hx_max
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 8)).mp hx_max with hx1_pos | hx1_neg
        · refine ⟨3 / 8 - x 0, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp [g₀, g₂]
          by_cases h0 : x 0 = 1 / 8
          · rw [h0, hx1_pos]; norm_num
          · have hlt : x 0 < 1 / 8 := lt_of_le_of_ne hx0_hi h0
            rw [if_neg (by linarith), if_pos (by linarith), hx1_pos]
            ext <;> dsimp <;> ring
        · refine ⟨7 / 8 + x 0, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp [g₀, g₂, g₃]
          by_cases h0 : x 0 = -(1 / 8)
          · rw [h0, hx1_neg]; norm_num
          · have hgt : -(1 / 8) < x 0 := lt_of_le_of_ne hx0_lo (Ne.symm h0)
            rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), hx1_neg]
            ext <;> dsimp <;> ring
    obtain ⟨a, ha_mem, ha_eq⟩ := hex_a
    refine ⟨(q1 a, q1 (x 2)), ?_⟩
    dsimp [π_mer, torus3Proj]
    rw [hγ_on_Icc a ha_mem, ha_eq]

  let e_mer : wtTorus2 ≃ ↥wtCutTmerModel :=
    Equiv.ofBijective
      (fun z => ⟨π_mer z, hMaps_πmer (Set.mem_univ z)⟩)
      ⟨fun z₁ z₂ h => hInj_πmer (Subtype.ext_iff.mp h),
       fun ⟨q, hq⟩ => by
         obtain ⟨z, hz⟩ := hSurj_πmer q hq
         exact ⟨z, Subtype.ext hz⟩⟩

  have hCont_emer : Continuous ⇑e_mer := hCont_πmer.subtype_mk _
  have hCont_emer_symm : Continuous ⇑e_mer.symm :=
    hCont_emer.continuous_symm_of_equiv_compact_to_t2

  let π_mer_inv : Torus3 → wtTorus2 := fun q =>
    if hq : q ∈ wtCutTmerModel then e_mer.symm ⟨q, hq⟩ else 0

  have hContOn_πmer_inv : ContinuousOn π_mer_inv wtCutTmerModel := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : wtCutTmerModel.domRestrict π_mer_inv = fun q : ↥wtCutTmerModel => e_mer.symm q := by
      funext ⟨q, hq⟩; dsimp [π_mer_inv]; exact dif_pos hq
    rw [hEqDom]
    exact hCont_emer_symm

  have hπmer_left : ∀ z : wtTorus2, π_mer_inv (π_mer z) = z := by
    intro z
    have hq : π_mer z ∈ wtCutTmerModel := hMaps_πmer (Set.mem_univ z)
    dsimp [π_mer_inv]; rw [dif_pos hq]
    exact e_mer.symm_apply_apply z

  have hπmer_right : ∀ q ∈ wtCutTmerModel, π_mer (π_mer_inv q) = q := by
    intro q hq
    dsimp [π_mer_inv]; rw [dif_pos hq]
    exact congrArg Subtype.val (e_mer.apply_symm_apply ⟨q, hq⟩)

  
  
  
  let e_rim : R3 → Torus3 := fun u => g₂_skel (ι₂_ext (E_Δ u))
  obtain ⟨hf_cont, hgcd, hf_per, hf_inj, hf_proj, hf_pa⟩ := hRawBand

  let n₂ : ℤ := Int.gcdA m₁ m₂
  let n₁ : ℤ := -Int.gcdB m₁ m₂
  have hBezout_Z : m₁ * n₂ - m₂ * n₁ = 1 := by
    have hab : (Int.gcd m₁ m₂ : ℤ) = m₁ * Int.gcdA m₁ m₂ + m₂ * Int.gcdB m₁ m₂ :=
      Int.gcd_eq_gcd_ab m₁ m₂
    rw [hgcd, Nat.cast_one] at hab
    dsimp [n₂, n₁]; linarith
  have hBezout_R : (m₁ : ℝ) * (n₂ : ℝ) - (m₂ : ℝ) * (n₁ : ℝ) = 1 := by
    exact_mod_cast hBezout_Z

  let A_lin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => ((n₂ : ℝ) * p.1 - (n₁ : ℝ) * p.2, -(m₂ : ℝ) * p.1 + (m₁ : ℝ) * p.2)
      map_add' := fun p q => by ext <;> dsimp <;> ring
      map_smul' := fun r p => by ext <;> dsimp <;> ring }
  let A_inv_lin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun q => ((m₁ : ℝ) * q.1 + (n₁ : ℝ) * q.2, (m₂ : ℝ) * q.1 + (n₂ : ℝ) * q.2)
      map_add' := fun p q => by ext <;> dsimp <;> ring
      map_smul' := fun r p => by ext <;> dsimp <;> ring }

  have hA_m : A_lin ((m₁ : ℝ), (m₂ : ℝ)) = (1, 0) := by
    ext
    · dsimp [A_lin]; linarith [hBezout_R]
    · dsimp [A_lin]; ring

  have hA_left : ∀ p : ℝ × ℝ, A_inv_lin (A_lin p) = p := by
    intro p
    ext
    · dsimp [A_lin, A_inv_lin]
      calc (m₁ : ℝ) * ((n₂ : ℝ) * p.1 - (n₁ : ℝ) * p.2) +
             (n₁ : ℝ) * (-(m₂ : ℝ) * p.1 + (m₁ : ℝ) * p.2)
          = ((m₁ : ℝ) * (n₂ : ℝ) - (m₂ : ℝ) * (n₁ : ℝ)) * p.1 := by ring
        _ = 1 * p.1 := by rw [hBezout_R]
        _ = p.1 := one_mul p.1
    · dsimp [A_lin, A_inv_lin]
      calc (m₂ : ℝ) * ((n₂ : ℝ) * p.1 - (n₁ : ℝ) * p.2) +
             (n₂ : ℝ) * (-(m₂ : ℝ) * p.1 + (m₁ : ℝ) * p.2)
          = ((m₁ : ℝ) * (n₂ : ℝ) - (m₂ : ℝ) * (n₁ : ℝ)) * p.2 := by ring
        _ = 1 * p.2 := by rw [hBezout_R]
        _ = p.2 := one_mul p.2

  let τ_A : wtTorus2 → wtTorus2 := fun z =>
    (n₂ • z.1 - n₁ • z.2, (-m₂) • z.1 + m₁ • z.2)
  let τ_A_inv : wtTorus2 → wtTorus2 := fun w =>
    (m₁ • w.1 + n₁ • w.2, m₂ • w.1 + n₂ • w.2)

  have hCont_τA : Continuous τ_A :=
    ((continuous_zsmul n₂).comp continuous_fst |>.sub ((continuous_zsmul n₁).comp continuous_snd)).prodMk
      (((continuous_zsmul (-m₂)).comp continuous_fst).add ((continuous_zsmul m₁).comp continuous_snd))
  have hCont_τA_inv : Continuous τ_A_inv :=
    ((continuous_zsmul m₁).comp continuous_fst |>.add ((continuous_zsmul n₁).comp continuous_snd)).prodMk
      (((continuous_zsmul m₂).comp continuous_fst).add ((continuous_zsmul n₂).comp continuous_snd))

  have hτA_mk : ∀ p : ℝ × ℝ, τ_A (q1 p.1, q1 p.2) = (q1 (A_lin p).1, q1 (A_lin p).2) := by
    intro p
    ext
    · dsimp [τ_A, A_lin]
      rw [hq1_sub, hq1_zsmul, hq1_zsmul]
    · dsimp [τ_A, A_lin]
      rw [hq1_add, show -(m₂ : ℝ) * p.1 = ((-m₂ : ℤ) : ℝ) * p.1 by push_cast; ring,
        hq1_zsmul, hq1_zsmul]

  have hτA_inv_mk : ∀ q : ℝ × ℝ,
      τ_A_inv (q1 q.1, q1 q.2) = (q1 (A_inv_lin q).1, q1 (A_inv_lin q).2) := by
    intro q
    ext
    · dsimp [τ_A_inv, A_inv_lin]
      rw [hq1_add, hq1_zsmul, hq1_zsmul]
    · dsimp [τ_A_inv, A_inv_lin]
      rw [hq1_add, hq1_zsmul, hq1_zsmul]

  have hτA_left : ∀ z : wtTorus2, τ_A_inv (τ_A z) = z := by
    rintro ⟨p₁, p₂⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective p₁
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective p₂
    change τ_A_inv (τ_A (q1 a, q1 b)) = (q1 a, q1 b)
    rw [hτA_mk (a, b), hτA_inv_mk (A_lin (a, b)), hA_left (a, b)]

  have hτA_right : ∀ w : wtTorus2, τ_A (τ_A_inv w) = w := by
    rintro ⟨p₁, p₂⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective p₁
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective p₂
    change τ_A (τ_A_inv (q1 u, q1 v)) = (q1 u, q1 v)
    rw [hτA_inv_mk (u, v), hτA_mk (A_inv_lin (u, v))]
    have hA_right : A_lin (A_inv_lin (u, v)) = (u, v) := by
      ext
      · dsimp [A_lin, A_inv_lin]
        calc (n₂ : ℝ) * ((m₁ : ℝ) * u + (n₁ : ℝ) * v) -
               (n₁ : ℝ) * ((m₂ : ℝ) * u + (n₂ : ℝ) * v)
            = ((m₁ : ℝ) * (n₂ : ℝ) - (m₂ : ℝ) * (n₁ : ℝ)) * u := by ring
          _ = 1 * u := by rw [hBezout_R]
          _ = u := one_mul u
      · dsimp [A_lin, A_inv_lin]
        calc -(m₂ : ℝ) * ((m₁ : ℝ) * u + (n₁ : ℝ) * v) +
               (m₁ : ℝ) * ((m₂ : ℝ) * u + (n₂ : ℝ) * v)
            = ((m₁ : ℝ) * (n₂ : ℝ) - (m₂ : ℝ) * (n₁ : ℝ)) * v := by ring
          _ = 1 * v := by rw [hBezout_R]
          _ = v := one_mul v
    rw [hA_right]

  let α_A : Torus3 → Torus3 := fun q => π_mer (τ_A (π_mer_inv q))
  let α_A_inv : Torus3 → Torus3 := fun q => π_mer (τ_A_inv (π_mer_inv q))

  have hContOn_αA_inv : ContinuousOn α_A_inv wtCutTmerModel :=
    (hCont_πmer.comp hCont_τA_inv).comp_continuousOn hContOn_πmer_inv
  have hMaps_αA : Set.MapsTo α_A wtCutTmerModel wtCutTmerModel :=
    fun q _ => hMaps_πmer (Set.mem_univ _)
  have hMaps_αA_inv : Set.MapsTo α_A_inv wtCutTmerModel wtCutTmerModel :=
    fun q _ => hMaps_πmer (Set.mem_univ _)
  have hαA_left : ∀ q ∈ wtCutTmerModel, α_A_inv (α_A q) = q := by
    intro q hq
    dsimp [α_A, α_A_inv]
    rw [hπmer_left, hτA_left, hπmer_right q hq]
  have hαA_right : ∀ q ∈ wtCutTmerModel, α_A (α_A_inv q) = q := by
    intro q hq
    dsimp [α_A, α_A_inv]
    rw [hπmer_left, hτA_right, hπmer_right q hq]

  have hαA_proj : ∀ p : ℝ × ℝ, α_A (wtMerTorusProj p) = wtMerTorusProj (A_lin p) := by
    intro p
    rw [← hπmer_proj p.1 p.2]
    dsimp [α_A]
    rw [hπmer_left, hτA_mk p, hπmer_proj]

  let Rim : Set R3 := {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| ≤ 1 / 2}
  have hRim_sub_cube1 : Rim ⊆ closedCube3 1 := by
    intro u ⟨hm, h2⟩
    refine hFin3 ?_ ?_ ?_
    · exact le_trans (le_max_left _ _) (le_of_eq hm)
    · exact le_trans (le_max_right _ _) (le_of_eq hm)
    · linarith

  have hImg_Tmer_sub_X2 : ι₂_ext '' T_mer ⊆ X₂ := by
    rw [← hInter_X2_M2ext]
    exact Set.inter_subset_left

  have hMaps_erim : Set.MapsTo e_rim Rim wtCutTmerModel := by
    intro u hu
    have hEu : E_Δ u ∈ T_mer := hEΔ_rim u (hRim_sub_cube1 hu) hu.1
    rw [← hImg_Tmer]
    exact Set.mem_image_of_mem g₂_skel (Set.mem_image_of_mem ι₂_ext hEu)

  have hInj_erim : Set.InjOn e_rim Rim := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hEu₁ : E_Δ u₁ ∈ T_mer := hEΔ_rim u₁ (hRim_sub_cube1 hu₁) hu₁.1
    have hEu₂ : E_Δ u₂ ∈ T_mer := hEΔ_rim u₂ (hRim_sub_cube1 hu₂) hu₂.1
    have hw₁ : ι₂_ext (E_Δ u₁) ∈ X₂ := hImg_Tmer_sub_X2 (Set.mem_image_of_mem ι₂_ext hEu₁)
    have hw₂ : ι₂_ext (E_Δ u₂) ∈ X₂ := hImg_Tmer_sub_X2 (Set.mem_image_of_mem ι₂_ext hEu₂)
    have hι_eq : ι₂_ext (E_Δ u₁) = ι₂_ext (E_Δ u₂) := by
      rw [← hLeft_g2 _ hw₁, ← hLeft_g2 _ hw₂]
      exact congrArg g₂_skel_inv hEq
    have hE_eq : E_Δ u₁ = E_Δ u₂ :=
      hInj_ι2ext (hTmer_sub_carr hEu₁) (hTmer_sub_carr hEu₂) hι_eq
    exact hEΔ_inj (hRim_sub_cube1 hu₁) (hRim_sub_cube1 hu₂) hE_eq

  let e_adap : R3 → Torus3 := fun u => α_A (e_rim u)
  let f_adap : ℝ × ℝ → ℝ × ℝ := fun p => A_lin (f_band_raw p)

  have hMaps_eadap : Set.MapsTo e_adap Rim wtCutTmerModel :=
    hMaps_αA.comp hMaps_erim

  have hInj_eadap : Set.InjOn e_adap Rim := by
    intro u₁ hu₁ u₂ hu₂ hEq
    apply hInj_erim hu₁ hu₂
    rw [← hαA_left (e_rim u₁) (hMaps_erim hu₁), ← hαA_left (e_rim u₂) (hMaps_erim hu₂)]
    exact congrArg α_A_inv hEq

  have hValid_adap : wtIsValidPAWaistBand2D e_adap f_adap := by
    refine ⟨A_lin.continuous_of_finiteDimensional.comp hf_cont, ?_, ?_, ?_, ?_⟩
    · refine ⟨1, Or.inl rfl, fun θ s => ?_⟩
      change A_lin (f_band_raw (θ + 1, s)) =
        ((A_lin (f_band_raw (θ, s))).1 + ((1 : ℤ) : ℝ), (A_lin (f_band_raw (θ, s))).2)
      rw [hf_per θ s]
      have hsplit : ((f_band_raw (θ, s)).1 + (m₁ : ℝ), (f_band_raw (θ, s)).2 + (m₂ : ℝ)) =
          f_band_raw (θ, s) + ((m₁ : ℝ), (m₂ : ℝ)) := rfl
      rw [hsplit, map_add, hA_m]
      ext <;> simp
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hEq' : τ_A (q1 (f_band_raw p₁).1, q1 (f_band_raw p₁).2) =
          τ_A (q1 (f_band_raw p₂).1, q1 (f_band_raw p₂).2) := by
        rw [hτA_mk, hτA_mk]; exact hEq
      have hRawEq : ((q1 (f_band_raw p₁).1, q1 (f_band_raw p₁).2) : wtTorus2) =
          (q1 (f_band_raw p₂).1, q1 (f_band_raw p₂).2) := by
        rw [← hτA_left (q1 (f_band_raw p₁).1, q1 (f_band_raw p₁).2),
          ← hτA_left (q1 (f_band_raw p₂).1, q1 (f_band_raw p₂).2), hEq']
      exact hf_inj hp₁ hp₂ hRawEq
    · intro θ hθ s hs
      dsimp only [f_adap, e_adap]
      rw [← hαA_proj (f_band_raw (θ, s)), hf_proj θ hθ s hs]
    · obtain ⟨bTris, hDet, hDisj, hCover, hAff⟩ := hf_pa
      refine ⟨bTris, hDet, hDisj, hCover, fun T hT => ?_⟩
      obtain ⟨A, hA⟩ := hAff T hT
      refine ⟨A_lin.toAffineMap.comp A, fun p hp => ?_⟩
      change A_lin (f_band_raw p) = A_lin (A p)
      rw [hA hp]

  obtain ⟨σ₀, σ₂, Ψ_col, Ψ_col_inv,
      hσ₀_cases, hσ₂_cases, _, hContOn_Ψinv, _, _,
      hMaps_Ψ_Tmer, hMaps_Ψinv_Tmer, hΨ_left, hΨ_right, _, hΨinv_collar⟩ :=
    hUntangle e_adap f_adap hMaps_eadap hInj_eadap hValid_adap

  have hσ₀_sq : σ₀ * σ₀ = 1 := by rcases hσ₀_cases with rfl | rfl <;> norm_num
  have hσ₀_abs : |σ₀| = 1 := by rcases hσ₀_cases with rfl | rfl <;> norm_num
  have hσ₂_sq : σ₂ * σ₂ = 1 := by rcases hσ₂_cases with rfl | rfl <;> norm_num
  have hσ₂_abs : |σ₂| = 1 := by rcases hσ₂_cases with rfl | rfl <;> norm_num

  have hTmer_sub_Rcol : wtCutTmerModel ⊆ wtCutRcol := by
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨x, ⟨hx1, by linarith, by linarith⟩, rfl⟩

  have hRcol_sub_P12 : wtCutRcol ⊆ wtCutP12 := by
    rintro _ ⟨x, ⟨hx1, hx2, _⟩, rfl⟩
    exact ⟨x, ⟨hx1, hx2⟩, rfl⟩

  have hTmer_sub_P12 : wtCutTmerModel ⊆ wtCutP12 :=
    Set.Subset.trans hTmer_sub_Rcol hRcol_sub_P12

  let K_lat : Set R3 := {x : R3 | max (|x 0|) (|x 1|) = 1 / 8 ∧ |x 2| ≤ 1 / 8}
  have hKlat_sub_cube12 : K_lat ⊆ closedCube3 (1 / 2) := by
    intro x ⟨hm, h2⟩
    refine hFin3 ?_ ?_ ?_
    · exact le_trans (le_trans (le_max_left _ _) (le_of_eq hm)) (by norm_num)
    · exact le_trans (le_trans (le_max_right _ _) (le_of_eq hm)) (by norm_num)
    · linarith

  have hKlat_proj_Tmer : torus3Proj '' K_lat ⊆ wtCutTmerModel := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hKlat_sub_cube12 hx, hx.1⟩, rfl⟩

  have hPre_Klat : IsPreconnected K_lat := by
    let P_E : Set R3 := {x : R3 | x 0 = 1 / 8 ∧ |x 1| ≤ 1 / 8 ∧ |x 2| ≤ 1 / 8}
    let P_N : Set R3 := {x : R3 | |x 0| ≤ 1 / 8 ∧ x 1 = 1 / 8 ∧ |x 2| ≤ 1 / 8}
    let P_W : Set R3 := {x : R3 | x 0 = -(1 / 8 : ℝ) ∧ |x 1| ≤ 1 / 8 ∧ |x 2| ≤ 1 / 8}
    let P_S : Set R3 := {x : R3 | |x 0| ≤ 1 / 8 ∧ x 1 = -(1 / 8 : ℝ) ∧ |x 2| ≤ 1 / 8}
    have hAbsConv : ∀ {a b x y : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
        |x| ≤ 1 / 8 → |y| ≤ 1 / 8 → |a * x + b * y| ≤ 1 / 8 := by
      intro a b x y ha hb hab hx hy
      calc |a * x + b * y|
          ≤ |a * x| + |b * y| := abs_add_le _ _
        _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (1 / 8) + b * (1 / 8) :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = 1 / 8 := by linarith
    have hEqConv : ∀ {a b c x y : ℝ}, a + b = 1 → x = c → y = c → a * x + b * y = c := by
      intro a b c x y hab hx hy
      rw [hx, hy]
      calc a * c + b * c = (a + b) * c := by ring
        _ = 1 * c := by rw [hab]
        _ = c := one_mul c
    have hConvE : Convex ℝ P_E := by
      intro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ a b ha hb hab
      simp only [P_E, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨hEqConv hab hx0 hy0, hAbsConv ha hb hab hx1 hy1, hAbsConv ha hb hab hx2 hy2⟩
    have hConvN : Convex ℝ P_N := by
      intro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ a b ha hb hab
      simp only [P_N, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨hAbsConv ha hb hab hx0 hy0, hEqConv hab hx1 hy1, hAbsConv ha hb hab hx2 hy2⟩
    have hConvW : Convex ℝ P_W := by
      intro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ a b ha hb hab
      simp only [P_W, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨hEqConv hab hx0 hy0, hAbsConv ha hb hab hx1 hy1, hAbsConv ha hb hab hx2 hy2⟩
    have hConvS : Convex ℝ P_S := by
      intro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ a b ha hb hab
      simp only [P_S, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨hAbsConv ha hb hab hx0 hy0, hEqConv hab hx1 hy1, hAbsConv ha hb hab hx2 hy2⟩
    have hEN : IsPreconnected (P_E ∪ P_N) := by
      refine hConvE.isPreconnected.union (BraidClosure.mkR3 (1 / 8) (1 / 8) 0) ?_ ?_ hConvN.isPreconnected
      · simp [P_E, BraidClosure.mkR3]
      · simp [P_N, BraidClosure.mkR3]
    have hENW : IsPreconnected ((P_E ∪ P_N) ∪ P_W) := by
      refine hEN.union (BraidClosure.mkR3 (-(1 / 8)) (1 / 8) 0) ?_ ?_ hConvW.isPreconnected
      · right; simp [P_N, BraidClosure.mkR3]
      · simp [P_W, BraidClosure.mkR3]
    have hENWS : IsPreconnected (((P_E ∪ P_N) ∪ P_W) ∪ P_S) := by
      refine hENW.union (BraidClosure.mkR3 (-(1 / 8)) (-(1 / 8)) 0) ?_ ?_ hConvS.isPreconnected
      · right; simp [P_W, BraidClosure.mkR3]
      · simp [P_S, BraidClosure.mkR3]
    have hEqPanels : K_lat = (((P_E ∪ P_N) ∪ P_W) ∪ P_S) := by
      ext x
      simp only [K_lat, P_E, P_N, P_W, P_S, Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro ⟨hm, h2⟩
        have hx0 : |x 0| ≤ 1 / 8 := le_trans (le_max_left _ _) (le_of_eq hm)
        have hx1 : |x 1| ≤ 1 / 8 := le_trans (le_max_right _ _) (le_of_eq hm)
        rcases max_choice (|x 0|) (|x 1|) with hm0 | hm1
        · rw [hm0] at hm
          rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 8)).mp hm with hp | hn
          · left; left; left; exact ⟨hp, hx1, h2⟩
          · left; right; exact ⟨hn, hx1, h2⟩
        · rw [hm1] at hm
          rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 8)).mp hm with hp | hn
          · left; left; right; exact ⟨hx0, hp, h2⟩
          · right; exact ⟨hx0, hn, h2⟩
      · rintro (((⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩) | ⟨h0, h1, h2⟩) | ⟨h0, h1, h2⟩)
        · refine ⟨?_, h2⟩; rw [h0, show |(1 / 8 : ℝ)| = 1 / 8 by norm_num]; exact max_eq_left h1
        · refine ⟨?_, h2⟩; rw [h1, show |(1 / 8 : ℝ)| = 1 / 8 by norm_num]; exact max_eq_right h0
        · refine ⟨?_, h2⟩; rw [h0, show |-(1 / 8 : ℝ)| = 1 / 8 by norm_num]; exact max_eq_left h1
        · refine ⟨?_, h2⟩; rw [h1, show |-(1 / 8 : ℝ)| = 1 / 8 by norm_num]; exact max_eq_right h0
    rw [hEqPanels]
    exact hENWS

  let Band_dom_open : Set R3 := {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| < 1 / 2}
  have hBand_sub_Rim : Band_dom_open ⊆ Rim := fun _ ⟨hm, h2⟩ => ⟨hm, le_of_lt h2⟩

  let Col_open : Set R3 :=
    {x : R3 | x ∈ closedCube3 (1 / 2) ∧ max (|x 0|) (|x 1|) = 1 / 8 ∧ 1 / 8 < |x 2|}

  have hBand_img :
      Ψ_col_inv '' (torus3Proj '' Col_open) = e_adap '' Band_dom_open := by
    ext q
    constructor
    · rintro ⟨_, ⟨x, ⟨hx_cube, hx_max, hx2_gt⟩, rfl⟩, rfl⟩
      rw [hΨinv_collar x hx_cube hx_max (le_of_lt hx2_gt)]
      refine ⟨wtP3MapU σ₀ σ₂ x, ⟨?_, ?_⟩, rfl⟩
      · dsimp [wtP3MapU]
        rw [hmk0, hmk1, abs_mul, hσ₀_abs, one_mul,
          abs_mul, abs_mul, show |(8 : ℝ)| = 8 by norm_num, ← mul_max_of_nonneg _ _ (by norm_num)]
        linarith
      · dsimp [wtP3MapU]
        rw [hmk2, abs_mul, hσ₂_abs, one_mul]
        rcases abs_le.mp (hx_cube 2) with ⟨hx2_lo, hx2_hi⟩
        split_ifs with hx2_le0
        · have hx2_neg : x 2 < -(1 / 8) := by
            rw [abs_of_nonpos hx2_le0] at hx2_gt; linarith
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        · push_neg at hx2_le0
          have hx2_pos : 1 / 8 < x 2 := by
            rw [abs_of_pos hx2_le0] at hx2_gt; exact hx2_gt
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · rintro ⟨u, ⟨hu_max, hu2_lt⟩, rfl⟩
      let s : ℝ := σ₂ * u 2
      have hs_abs : |s| < 1 / 2 := by
        dsimp [s]; rw [abs_mul, hσ₂_abs, one_mul]; exact hu2_lt
      rcases abs_lt.mp hs_abs with ⟨hs_lo, hs_hi⟩
      let x₂ : ℝ := if s ≤ 0 then -(1 / 2 : ℝ) - (3 / 4 : ℝ) * s else (1 / 2 : ℝ) - (3 / 4 : ℝ) * s
      have hx₂_bounds : |x₂| ≤ 1 / 2 ∧ 1 / 8 < |x₂| ∧
          (if x₂ ≤ 0 then -(4 / 3 : ℝ) * (x₂ + 1 / 2) else (4 / 3 : ℝ) * (1 / 2 - x₂)) = s := by
        by_cases hs0 : s ≤ 0
        · have hx₂_eq : x₂ = -(1 / 2 : ℝ) - (3 / 4 : ℝ) * s := if_pos hs0
          rw [hx₂_eq]
          have hx₂_le0 : -(1 / 2 : ℝ) - (3 / 4 : ℝ) * s ≤ 0 := by linarith
          refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩
          · rw [abs_of_nonpos hx₂_le0]; linarith
          · rw [if_pos hx₂_le0]; ring
        · have hs_pos : 0 < s := lt_of_not_ge hs0
          have hx₂_eq : x₂ = (1 / 2 : ℝ) - (3 / 4 : ℝ) * s := if_neg hs0
          rw [hx₂_eq]
          have hx₂_gt0 : 0 < (1 / 2 : ℝ) - (3 / 4 : ℝ) * s := by linarith
          refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩
          · rw [abs_of_pos hx₂_gt0]; linarith
          · rw [if_neg (not_le_of_gt hx₂_gt0)]; ring
      let x : R3 := BraidClosure.mkR3 (σ₀ * u 0 / 8) (u 1 / 8) x₂
      have hu0_le : |u 0| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hu_max)
      have hu1_le : |u 1| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hu_max)
      have hx0_abs : |x 0| = |u 0| / 8 := by
        dsimp [x]; rw [hmk0, abs_div, abs_mul, hσ₀_abs, one_mul, show |(8 : ℝ)| = 8 by norm_num]
      have hx1_abs : |x 1| = |u 1| / 8 := by
        dsimp [x]; rw [hmk1, abs_div, show |(8 : ℝ)| = 8 by norm_num]
      have hx_cube : x ∈ closedCube3 (1 / 2) := by
        refine hFin3 ?_ ?_ ?_
        · rw [hx0_abs]; linarith
        · rw [hx1_abs]; linarith
        · dsimp [x]; rw [hmk2]; exact hx₂_bounds.1
      have hx_max : max (|x 0|) (|x 1|) = 1 / 8 := by
        rw [hx0_abs, hx1_abs]
        have hdiv : max (|u 0| / 8) (|u 1| / 8) = max (|u 0|) (|u 1|) / 8 := by
          simp_rw [div_eq_inv_mul]
          exact (mul_max_of_nonneg (|u 0|) (|u 1|) (by norm_num)).symm
        rw [hdiv, hu_max]
      have hx2_gt : 1 / 8 < |x 2| := by dsimp [x]; rw [hmk2]; exact hx₂_bounds.2.1
      have hwt_eq : wtP3MapU σ₀ σ₂ x = u := by
        unfold wtP3MapU
        dsimp only
        have hx2_val : x 2 = x₂ := by dsimp [x]; exact hmk2 _ _ _
        have hx0_val : σ₀ * (8 * x 0) = u 0 := by
          dsimp [x]; rw [hmk0]
          calc σ₀ * (8 * (σ₀ * u 0 / 8)) = (σ₀ * σ₀) * u 0 := by ring
            _ = 1 * u 0 := by rw [hσ₀_sq]
            _ = u 0 := one_mul _
        have hx1_val : 8 * x 1 = u 1 := by
          dsimp [x]; rw [hmk1]; ring
        have hx2_u : σ₂ * (if x 2 ≤ 0 then -(4 / 3 : ℝ) * (x 2 + 1 / 2)
            else (4 / 3 : ℝ) * (1 / 2 - x 2)) = u 2 := by
          rw [hx2_val, hx₂_bounds.2.2]
          dsimp [s]
          calc σ₂ * (σ₂ * u 2) = (σ₂ * σ₂) * u 2 := by ring
            _ = 1 * u 2 := by rw [hσ₂_sq]
            _ = u 2 := one_mul _
        rw [hx0_val, hx1_val, hx2_u, hmk_self]
      refine ⟨torus3Proj x, ⟨x, ⟨hx_cube, hx_max, hx2_gt⟩, rfl⟩, ?_⟩
      rw [hΨinv_collar x hx_cube hx_max (le_of_lt hx2_gt), hwt_eq]

  have hKlat_img :
      Ψ_col_inv '' (torus3Proj '' K_lat) = wtCutTmerModel \ (e_adap '' Band_dom_open) := by
    rw [← hBand_img]
    ext q
    constructor
    · rintro ⟨_, ⟨x, hx_lat, rfl⟩, rfl⟩
      have hqx_Tmer : torus3Proj x ∈ wtCutTmerModel := hKlat_proj_Tmer ⟨x, hx_lat, rfl⟩
      refine ⟨hMaps_Ψinv_Tmer hqx_Tmer, ?_⟩
      rintro ⟨_, ⟨y, ⟨hy_cube, hy_max, hy2_gt⟩, rfl⟩, hΨ_eq⟩
      have hqy_Rcol : torus3Proj y ∈ wtCutRcol :=
        hTmer_sub_Rcol ⟨y, ⟨hy_cube, hy_max⟩, rfl⟩
      have hqx_Rcol : torus3Proj x ∈ wtCutRcol := hTmer_sub_Rcol hqx_Tmer
      have hproj_eq : torus3Proj y = torus3Proj x := by
        rw [← hΨ_right (torus3Proj y) hqy_Rcol, ← hΨ_right (torus3Proj x) hqx_Rcol, hΨ_eq]
      have habs2 := hAbsEq hy_cube (hKlat_sub_cube12 hx_lat) hproj_eq 2
      linarith [hx_lat.2]
    · rintro ⟨hq_Tmer, hq_not⟩
      obtain ⟨x, ⟨hx_cube, hx_max⟩, hΨq_eq⟩ := hMaps_Ψ_Tmer hq_Tmer
      have hΨinv_x : Ψ_col_inv (torus3Proj x) = q := by
        rw [hΨq_eq, hΨ_left q (hTmer_sub_Rcol hq_Tmer)]
      by_cases hx2_gt : 1 / 8 < |x 2|
      · exact False.elim (hq_not ⟨torus3Proj x, ⟨x, ⟨hx_cube, hx_max, hx2_gt⟩, rfl⟩, hΨinv_x⟩)
      · push_neg at hx2_gt
        exact ⟨torus3Proj x, ⟨x, ⟨hx_max, hx2_gt⟩, rfl⟩, hΨinv_x⟩

  have hCont_ι2 : Continuous ι₂_ext := ι₂_ext.continuous_of_finiteDimensional
  have hInj_ι2_Tmer : Set.InjOn ι₂_ext T_mer := hInj_ι2ext.mono hTmer_sub_carr
  letI : CompactSpace ↥T_mer := isCompact_iff_compactSpace.mp hComp_Tmer
  let e_Tmer : ↥T_mer ≃ ↥(ι₂_ext '' T_mer) :=
    Equiv.ofBijective
      (fun z => ⟨ι₂_ext z.1, ⟨z.1, z.2, rfl⟩⟩)
      ⟨fun z₁ z₂ h => Subtype.ext (hInj_ι2_Tmer z₁.2 z₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨_, z, hz, hzq⟩ => ⟨⟨z, hz⟩, Subtype.ext hzq⟩⟩
  have hCont_eTmer_symm : Continuous ⇑e_Tmer.symm :=
    ((hCont_ι2.comp continuous_subtype_val).subtype_mk _ :
      Continuous ⇑e_Tmer).continuous_symm_of_equiv_compact_to_t2

  let ι_inv : (Fin W₁₁.n → ℝ) → (Fin M₂_ext.n → ℝ) := fun w =>
    if hw : w ∈ ι₂_ext '' T_mer then (e_Tmer.symm ⟨w, hw⟩).1 else 0

  have hContOn_ιinv : ContinuousOn ι_inv (ι₂_ext '' T_mer) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : (ι₂_ext '' T_mer).domRestrict ι_inv =
        fun w : ↥(ι₂_ext '' T_mer) => (e_Tmer.symm w).1 := by
      funext ⟨w, hw⟩; dsimp [ι_inv]; exact dif_pos hw
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_eTmer_symm

  have hι_left : ∀ z ∈ T_mer, ι_inv (ι₂_ext z) = z := by
    intro z hz
    have hw : ι₂_ext z ∈ ι₂_ext '' T_mer := ⟨z, hz, rfl⟩
    dsimp [ι_inv]; rw [dif_pos hw]
    exact congrArg Subtype.val (e_Tmer.symm_apply_apply ⟨z, hz⟩)

  have hι_right : ∀ w ∈ ι₂_ext '' T_mer, ι_inv w ∈ T_mer ∧ ι₂_ext (ι_inv w) = w := by
    intro w hw
    dsimp [ι_inv]; rw [dif_pos hw]
    exact ⟨(e_Tmer.symm ⟨w, hw⟩).2, congrArg Subtype.val (e_Tmer.apply_symm_apply ⟨w, hw⟩)⟩

  have hMaps_g2inv_Tmer : Set.MapsTo g₂_skel_inv wtCutTmerModel (ι₂_ext '' T_mer) := by
    intro q hq
    rw [← hImg_Tmer] at hq
    rcases hq with ⟨w, hw, rfl⟩
    rw [hLeft_g2 w (hImg_Tmer_sub_X2 hw)]
    exact hw

  let θ_back : Torus3 → (Fin M₂_ext.n → ℝ) := fun r => ι_inv (g₂_skel_inv (α_A_inv r))
  let θ_fwd : (Fin M₂_ext.n → ℝ) → Torus3 := fun z => α_A (g₂_skel (ι₂_ext z))
  let φ_back : Torus3 → (Fin M₂_ext.n → ℝ) := fun q => θ_back (Ψ_col_inv q)

  have hMaps_θfwd : Set.MapsTo θ_fwd T_mer wtCutTmerModel := by
    intro z hz
    apply hMaps_αA
    rw [← hImg_Tmer]
    exact Set.mem_image_of_mem g₂_skel (Set.mem_image_of_mem ι₂_ext hz)

  have hθ_left : ∀ z ∈ T_mer, θ_back (θ_fwd z) = z := by
    intro z hz
    have hw : ι₂_ext z ∈ ι₂_ext '' T_mer := ⟨z, hz, rfl⟩
    have hgw : g₂_skel (ι₂_ext z) ∈ wtCutTmerModel := by
      rw [← hImg_Tmer]; exact Set.mem_image_of_mem g₂_skel hw
    dsimp [θ_back, θ_fwd]
    rw [hαA_left _ hgw, hLeft_g2 _ (hImg_Tmer_sub_X2 hw), hι_left z hz]

  have hθ_right : ∀ r ∈ wtCutTmerModel, θ_back r ∈ T_mer ∧ θ_fwd (θ_back r) = r := by
    intro r hr
    have hr' : α_A_inv r ∈ wtCutTmerModel := hMaps_αA_inv hr
    have hw : g₂_skel_inv (α_A_inv r) ∈ ι₂_ext '' T_mer := hMaps_g2inv_Tmer hr'
    obtain ⟨hz, hι_eq⟩ := hι_right _ hw
    refine ⟨hz, ?_⟩
    dsimp [θ_fwd, θ_back]
    rw [hι_eq, hRight_g2 _ (hTmer_sub_P12 hr'), hαA_right r hr]

  have hContOn_θback : ContinuousOn θ_back wtCutTmerModel := by
    refine hContOn_ιinv.comp ((hCont_g2inv.mono hTmer_sub_P12).comp hContOn_αA_inv hMaps_αA_inv) ?_
    exact hMaps_g2inv_Tmer.comp hMaps_αA_inv

  have hContOn_φback : ContinuousOn φ_back wtCutTmerModel :=
    hContOn_θback.comp (hContOn_Ψinv.mono hTmer_sub_Rcol) hMaps_Ψinv_Tmer

  have hφback_img :
      φ_back '' (torus3Proj '' K_lat) = T_mer \ (E_Δ '' Band_dom_open) := by
    have hComp : φ_back '' (torus3Proj '' K_lat) = θ_back '' (Ψ_col_inv '' (torus3Proj '' K_lat)) :=
      (Set.image_image θ_back Ψ_col_inv _).symm
    rw [hComp, hKlat_img]
    ext z
    constructor
    · rintro ⟨r, ⟨hr_Tmer, hr_not⟩, rfl⟩
      refine ⟨(hθ_right r hr_Tmer).1, ?_⟩
      rintro ⟨u, hu_band, hEq⟩
      apply hr_not
      refine ⟨u, hu_band, ?_⟩
      have hEu_Tmer : E_Δ u ∈ T_mer :=
        hEΔ_rim u (hRim_sub_cube1 (hBand_sub_Rim hu_band)) hu_band.1
      calc e_adap u = θ_fwd (E_Δ u) := rfl
        _ = θ_fwd (θ_back r) := by rw [hEq]
        _ = r := (hθ_right r hr_Tmer).2
    · rintro ⟨hz_Tmer, hz_not⟩
      refine ⟨θ_fwd z, ⟨hMaps_θfwd hz_Tmer, ?_⟩, hθ_left z hz_Tmer⟩
      rintro ⟨u, hu_band, hEq⟩
      apply hz_not
      refine ⟨u, hu_band, ?_⟩
      have hEu_Tmer : E_Δ u ∈ T_mer :=
        hEΔ_rim u (hRim_sub_cube1 (hBand_sub_Rim hu_band)) hu_band.1
      calc E_Δ u = θ_back (θ_fwd (E_Δ u)) := (hθ_left _ hEu_Tmer).symm
        _ = θ_back (e_adap u) := rfl
        _ = θ_back (θ_fwd z) := by rw [hEq]
        _ = z := hθ_left z hz_Tmer

  have hPre_Trem : IsPreconnected (T_mer \ (E_Δ '' Band_dom_open)) := by
    rw [← hφback_img]
    exact (hPre_Klat.image torus3Proj hCont_torus3Proj.continuousOn).image φ_back
      (hContOn_φback.mono hKlat_proj_Tmer)

  let x_ret : ℝ → R3 := fun s => BraidClosure.mkR3 (σ₀ / 8) 0 (1 / 8 - s / 4)
  let γ_ret : ℝ → (Fin M₂_ext.n → ℝ) := fun s => φ_back (torus3Proj (x_ret s))

  have hCont_xret : Continuous x_ret :=
    @hCont_mkR3 ℝ _ (fun _ => σ₀ / 8) (fun _ => 0) (fun s => 1 / 8 - s / 4)
      continuous_const continuous_const
      (continuous_const.sub (continuous_id.div_const (4 : ℝ)))

  have hxret_Klat : ∀ s ∈ Set.Icc (0 : ℝ) 1, x_ret s ∈ K_lat := by
    intro s ⟨hs0, hs1⟩
    refine ⟨?_, ?_⟩
    · dsimp [x_ret]; rw [hmk0, hmk1, abs_div, hσ₀_abs]; norm_num
    · dsimp [x_ret]; rw [hmk2]; exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hContOn_γret : ContinuousOn γ_ret (Set.Icc (0 : ℝ) 1) := by
    refine hContOn_φback.comp (hCont_torus3Proj.comp hCont_xret).continuousOn ?_
    intro s hs
    exact hKlat_proj_Tmer ⟨x_ret s, hxret_Klat s hs, rfl⟩

  have hMaps_γret : Set.MapsTo γ_ret (Set.Icc (0 : ℝ) 1) (T_mer \ (E_Δ '' Band_dom_open)) := by
    intro s hs
    rw [← hφback_img]
    exact Set.mem_image_of_mem φ_back (Set.mem_image_of_mem torus3Proj (hxret_Klat s hs))

  have hγret_0 : γ_ret 0 = E_Δ (BraidClosure.mkR3 1 0 (σ₂ / 2)) := by
    have hx0_lat : x_ret 0 ∈ K_lat := hxret_Klat 0 ⟨le_rfl, zero_le_one⟩
    have hx0_cube : x_ret 0 ∈ closedCube3 (1 / 2) := hKlat_sub_cube12 hx0_lat
    have hx0_z : 1 / 8 ≤ |x_ret 0 2| := by
      dsimp [x_ret]; rw [hmk2]; norm_num
    have hwt0 : wtP3MapU σ₀ σ₂ (x_ret 0) = BraidClosure.mkR3 1 0 (σ₂ / 2) := by
      unfold wtP3MapU
      dsimp only
      have h0 : x_ret 0 0 = σ₀ / 8 := by dsimp [x_ret]; exact hmk0 _ _ _
      have h1 : x_ret 0 1 = 0 := by dsimp [x_ret]; exact hmk1 _ _ _
      have h2 : x_ret 0 2 = 1 / 8 := by dsimp [x_ret]; rw [hmk2]; norm_num
      rw [h0, h1, h2, if_neg (by norm_num : ¬ ((1 / 8 : ℝ) ≤ 0))]
      have hc0 : σ₀ * (8 * (σ₀ / 8)) = 1 := by
        calc σ₀ * (8 * (σ₀ / 8)) = σ₀ * σ₀ := by ring
          _ = 1 := hσ₀_sq
      have hc1 : (8 : ℝ) * 0 = 0 := by norm_num
      have hc2 : σ₂ * ((4 / 3 : ℝ) * (1 / 2 - 1 / 8)) = σ₂ / 2 := by ring
      rw [hc0, hc1, hc2]
    have hu0_Rim : BraidClosure.mkR3 1 0 (σ₂ / 2) ∈ Rim := by
      refine ⟨?_, ?_⟩
      · rw [hmk0, hmk1]; norm_num
      · rw [hmk2, abs_div, hσ₂_abs]; norm_num
    have hEu0_Tmer : E_Δ (BraidClosure.mkR3 1 0 (σ₂ / 2)) ∈ T_mer :=
      hEΔ_rim _ (hRim_sub_cube1 hu0_Rim) hu0_Rim.1
    dsimp [γ_ret, φ_back]
    rw [hΨinv_collar (x_ret 0) hx0_cube hx0_lat.1 hx0_z, hwt0]
    exact hθ_left _ hEu0_Tmer

  have hγret_1 : γ_ret 1 = E_Δ (BraidClosure.mkR3 1 0 (-σ₂ / 2)) := by
    have hx1_lat : x_ret 1 ∈ K_lat := hxret_Klat 1 ⟨zero_le_one, le_rfl⟩
    have hx1_cube : x_ret 1 ∈ closedCube3 (1 / 2) := hKlat_sub_cube12 hx1_lat
    have hx1_z : 1 / 8 ≤ |x_ret 1 2| := by
      dsimp [x_ret]; rw [hmk2]; norm_num
    have hwt1 : wtP3MapU σ₀ σ₂ (x_ret 1) = BraidClosure.mkR3 1 0 (-σ₂ / 2) := by
      unfold wtP3MapU
      dsimp only
      have h0 : x_ret 1 0 = σ₀ / 8 := by dsimp [x_ret]; exact hmk0 _ _ _
      have h1 : x_ret 1 1 = 0 := by dsimp [x_ret]; exact hmk1 _ _ _
      have h2 : x_ret 1 2 = -(1 / 8) := by dsimp [x_ret]; rw [hmk2]; norm_num
      rw [h0, h1, h2, if_pos (by norm_num : (-(1 / 8 : ℝ)) ≤ 0)]
      have hc0 : σ₀ * (8 * (σ₀ / 8)) = 1 := by
        calc σ₀ * (8 * (σ₀ / 8)) = σ₀ * σ₀ := by ring
          _ = 1 := hσ₀_sq
      have hc1 : (8 : ℝ) * 0 = 0 := by norm_num
      have hc2 : σ₂ * (-(4 / 3 : ℝ) * (-(1 / 8) + 1 / 2)) = -σ₂ / 2 := by ring
      rw [hc0, hc1, hc2]
    have hu1_Rim : BraidClosure.mkR3 1 0 (-σ₂ / 2) ∈ Rim := by
      refine ⟨?_, ?_⟩
      · rw [hmk0, hmk1]; norm_num
      · rw [hmk2, abs_div, abs_neg, hσ₂_abs]; norm_num
    have hEu1_Tmer : E_Δ (BraidClosure.mkR3 1 0 (-σ₂ / 2)) ∈ T_mer :=
      hEΔ_rim _ (hRim_sub_cube1 hu1_Rim) hu1_Rim.1
    dsimp [γ_ret, φ_back]
    rw [hΨinv_collar (x_ret 1) hx1_cube hx1_lat.1 hx1_z, hwt1]
    exact hθ_left _ hEu1_Tmer

  
  
  
  let cl_half : ℝ → ℝ := fun t => max 0 (min (1 / 2) t)
  let cl_unit : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hCont_cl_half : Continuous cl_half :=
    continuous_const.max (continuous_const.min continuous_id)
  have hCont_cl_unit : Continuous cl_unit :=
    continuous_const.max (continuous_const.min continuous_id)
  have hMem_cl_half : ∀ t : ℝ, cl_half t ∈ Set.Icc (0 : ℝ) (1 / 2) := fun t =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hMem_cl_unit : ∀ s : ℝ, cl_unit s ∈ Set.Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

  let u_seg : ℝ → R3 := fun t => BraidClosure.mkR3 1 0 (-σ₂ / 2 + 2 * σ₂ * t)
  have hCont_useg : Continuous u_seg :=
    @hCont_mkR3 ℝ _ (fun _ => 1) (fun _ => 0) (fun t => -σ₂ / 2 + 2 * σ₂ * t)
      continuous_const continuous_const
      (continuous_const.add (continuous_const.mul continuous_id))

  let D_cut : Set R3 := {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 1 / 2}
  have huseg_Dcut : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      u_seg t ∈ D_cut ∧ max (|(u_seg t) 0|) (|(u_seg t) 1|) = 1 := by
    intro t ⟨ht0, ht1⟩
    have hz_abs : |-σ₂ / 2 + 2 * σ₂ * t| ≤ 1 / 2 := by
      have hfac : -σ₂ / 2 + 2 * σ₂ * t = σ₂ * (2 * t - 1 / 2) := by ring
      rw [hfac, abs_mul, hσ₂_abs, one_mul]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hm : max (|(u_seg t) 0|) (|(u_seg t) 1|) = 1 := by
      dsimp [u_seg]; rw [hmk0, hmk1]; norm_num
    have h2 : |(u_seg t) 2| ≤ 1 / 2 := by
      dsimp [u_seg]; rw [hmk2]; exact hz_abs
    exact ⟨⟨hRim_sub_cube1 ⟨hm, h2⟩, h2⟩, hm⟩

  let β : ℝ → (Fin M₂_ext.n → ℝ) := fun t =>
    if t ≤ 1 / 2 then E_Δ (u_seg (cl_half t)) else γ_ret (cl_unit (2 * t - 1))

  have hCont_β : Continuous β := by
    refine Continuous.if_le
      (hEΔ_cont.comp_continuous (hCont_useg.comp hCont_cl_half)
        (fun t => (huseg_Dcut (cl_half t) (hMem_cl_half t)).1.1))
      (hContOn_γret.comp_continuous
        (hCont_cl_unit.comp ((continuous_const.mul continuous_id).sub continuous_const))
        (fun t => hMem_cl_unit _))
      continuous_id continuous_const ?_
    intro t ht
    rw [ht]
    have hcl1 : cl_half (1 / 2) = 1 / 2 := by dsimp [cl_half]; norm_num
    have hcl2 : cl_unit (2 * (1 / 2 : ℝ) - 1) = 0 := by dsimp [cl_unit]; norm_num
    rw [hcl1, hcl2, hγret_0]
    congr 1; dsimp [u_seg]; congr 1; ring

  have hβ_left : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), β t = E_Δ (u_seg t) := by
    intro t ⟨ht0, ht1⟩
    dsimp [β]; rw [if_pos ht1]
    have hcl : cl_half t = t := by
      dsimp [cl_half]; rw [min_eq_right ht1, max_eq_right ht0]
    rw [hcl]

  have hβ_right : ∀ t : ℝ, 1 / 2 < t → t ≤ 1 → β t = γ_ret (2 * t - 1) := by
    intro t ht1 ht2
    dsimp [β]; rw [if_neg (not_le_of_gt ht1)]
    have hcl : cl_unit (2 * t - 1) = 2 * t - 1 := by
      dsimp [cl_unit]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    rw [hcl]

  have hβ_closed : β 0 = β 1 := by
    rw [hβ_left 0 ⟨le_rfl, by norm_num⟩, hβ_right 1 (by norm_num) le_rfl,
      show (2 : ℝ) * 1 - 1 = 1 by norm_num, hγret_1]
    congr 1; dsimp [u_seg]; congr 1; ring

  have hMaps_β_Tmer : Set.MapsTo β (Set.Icc (0 : ℝ) 1) T_mer := by
    intro t ⟨ht0, ht1⟩
    by_cases hle : t ≤ 1 / 2
    · rw [hβ_left t ⟨ht0, hle⟩]
      obtain ⟨hD, hm⟩ := huseg_Dcut t ⟨ht0, hle⟩
      exact hEΔ_rim _ hD.1 hm
    · push_neg at hle
      rw [hβ_right t hle ht1]
      exact (hMaps_γret ⟨by linarith, by linarith⟩).1

  have hCl_cube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hComp_cube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hCl_cube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ (1 : ℝ) ^ 2 := by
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

  have hComp_Dcut : IsCompact D_cut :=
    IsCompact.of_isClosed_subset hComp_cube1
      (hCl_cube1.inter (isClosed_le (hCont_coord 2).abs continuous_const))
      (fun _ hu => hu.1)

  let K_band3 : Set (Fin M₂_ext.n → ℝ) := E_Δ '' D_cut
  let O_band3 : Set (Fin M₂_ext.n → ℝ) := E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 1 / 2}
  let R_comp : Set (Fin M₂_ext.n → ℝ) := M₂_ext.carrier \ O_band3

  have hComp_Kband3 : IsCompact K_band3 :=
    hComp_Dcut.image_of_continuousOn (hEΔ_cont.mono (fun _ hu => hu.1))
  have hCl_Kband3 : IsClosed K_band3 := hComp_Kband3.isClosed

  letI : CompactSpace ↥D_cut := isCompact_iff_compactSpace.mp hComp_Dcut
  let e_Dcut : ↥D_cut ≃ ↥K_band3 :=
    Equiv.ofBijective
      (fun u => ⟨E_Δ u.1, ⟨u.1, u.2, rfl⟩⟩)
      ⟨fun u₁ u₂ h => Subtype.ext (hEΔ_inj u₁.2.1 u₂.2.1 (Subtype.ext_iff.mp h)),
       fun ⟨_, u, hu, huw⟩ => ⟨⟨u, hu⟩, Subtype.ext huw⟩⟩
  have hCont_eDcut : Continuous ⇑e_Dcut :=
    ((continuousOn_iff_continuous_domRestrict.mp (hEΔ_cont.mono (fun _ hu => hu.1))) :
      Continuous _).subtype_mk _
  have hCont_eDcut_symm : Continuous ⇑e_Dcut.symm :=
    hCont_eDcut.continuous_symm_of_equiv_compact_to_t2

  let E_inv : (Fin M₂_ext.n → ℝ) → R3 := fun w =>
    if hw : w ∈ K_band3 then (e_Dcut.symm ⟨w, hw⟩).1 else 0

  have hContOn_Einv : ContinuousOn E_inv K_band3 := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : K_band3.domRestrict E_inv = fun w : ↥K_band3 => (e_Dcut.symm w).1 := by
      funext ⟨w, hw⟩; dsimp [E_inv]; exact dif_pos hw
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_eDcut_symm

  have hEinv_left : ∀ u ∈ D_cut, E_inv (E_Δ u) = u := by
    intro u hu
    have hw : E_Δ u ∈ K_band3 := ⟨u, hu, rfl⟩
    dsimp [E_inv]; rw [dif_pos hw]
    exact congrArg Subtype.val (e_Dcut.symm_apply_apply ⟨u, hu⟩)

  have hEinv_right : ∀ w ∈ K_band3, E_inv w ∈ D_cut ∧ E_Δ (E_inv w) = w := by
    intro w hw
    dsimp [E_inv]; rw [dif_pos hw]
    exact ⟨(e_Dcut.symm ⟨w, hw⟩).2, congrArg Subtype.val (e_Dcut.apply_symm_apply ⟨w, hw⟩)⟩

  let ψ_D : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ) := fun w =>
    if w ∈ K_band3 then q1 ((E_inv w) 2 + 1 / 2) else 0

  have hψD_on_Kband3 : ContinuousOn ψ_D K_band3 := by
    have hCont_f : ContinuousOn (fun w => q1 ((E_inv w) 2 + 1 / 2)) K_band3 :=
      (hCont_q1.comp ((hCont_coord 2).add continuous_const)).comp_continuousOn hContOn_Einv
    exact hCont_f.congr (fun w hw => if_pos hw)

  have hψD_zero_Rcomp : ∀ w ∈ R_comp, ψ_D w = 0 := by
    intro w ⟨_, hwn⟩
    by_cases hwK : w ∈ K_band3
    · dsimp [ψ_D]; rw [if_pos hwK]
      obtain ⟨⟨hu_cube, hu2_le⟩, hEu_eq⟩ := hEinv_right w hwK
      have hnot_lt : ¬ (|(E_inv w) 2| < 1 / 2) := fun hlt =>
        hwn ⟨E_inv w, ⟨hu_cube, hlt⟩, hEu_eq⟩
      have heq_abs : |(E_inv w) 2| = 1 / 2 := le_antisymm hu2_le (not_lt.mp hnot_lt)
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp heq_abs with hp | hn
      · rw [hp, show (1 / 2 : ℝ) + 1 / 2 = ((1 : ℤ) : ℝ) by norm_num]
        exact hq1_int 1
      · rw [hn, show -(1 / 2 : ℝ) + 1 / 2 = ((0 : ℤ) : ℝ) by norm_num]
        exact hq1_int 0
    · dsimp [ψ_D]; exact if_neg hwK

  have hψD_on_Rcomp : ContinuousOn ψ_D R_comp :=
    continuousOn_const.congr (fun w hw => hψD_zero_Rcomp w hw)

  have hMcarr_union : M₂_ext.carrier = K_band3 ∪ R_comp := by
    ext w
    constructor
    · intro hw
      by_cases hwo : w ∈ O_band3
      · rcases hwo with ⟨u, ⟨hu1, hu2⟩, rfl⟩
        exact Or.inl ⟨u, ⟨hu1, le_of_lt hu2⟩, rfl⟩
      · exact Or.inr ⟨hw, hwo⟩
    · rintro (⟨u, ⟨hu1, _⟩, rfl⟩ | hwR)
      · exact hEΔ_sub ⟨u, hu1, rfl⟩
      · exact hwR.1

  have hContOn_ψD : ContinuousOn ψ_D M₂_ext.carrier := by
    rw [hMcarr_union]
    intro w _
    rw [continuousWithinAt_union]
    refine ⟨?_, ?_⟩
    · by_cases hwK : w ∈ K_band3
      · exact hψD_on_Kband3 w hwK
      · refine continuousWithinAt_of_notMem_closure ?_
        rwa [hCl_Kband3.closure_eq]
    · by_cases hwR : w ∈ R_comp
      · exact hψD_on_Rcomp w hwR
      · refine continuousWithinAt_of_notMem_closure ?_
        rwa [hCl_Rcomp.closure_eq]

  have hγret_in_Rcomp : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ_ret s ∈ R_comp := by
    intro s hs
    obtain ⟨hs_Tmer, hs_not_band⟩ := hMaps_γret hs
    refine ⟨hTmer_sub_carr hs_Tmer, ?_⟩
    rintro ⟨u, ⟨hu_cube, hu2_lt⟩, hEq⟩
    have hm : max (|u 0|) (|u 1|) = 1 :=
      (hEΔ_bdry u hu_cube).mp (hEq ▸ hTmer_sub_bdry hs_Tmer)
    exact hs_not_band ⟨u, ⟨hm, hu2_lt⟩, hEq⟩

  let L_ψ : ℝ → ℝ := fun t =>
    if t ≤ 1 / 2 then -σ₂ / 2 + 2 * σ₂ * t + 1 / 2 else σ₂ / 2 + 1 / 2

  have hCont_Lψ : Continuous L_ψ := by
    refine Continuous.if_le
      ((continuous_const.add (continuous_const.mul continuous_id)).add continuous_const)
      continuous_const continuous_id continuous_const ?_
    intro t ht; rw [ht]; ring

  have hLψ_lifts : ∀ t ∈ Set.Icc (0 : ℝ) 1, q1 (L_ψ t) = ψ_D (β t) := by
    intro t ⟨ht0, ht1⟩
    by_cases hle : t ≤ 1 / 2
    · dsimp [L_ψ]; rw [if_pos hle, hβ_left t ⟨ht0, hle⟩]
      have hD : u_seg t ∈ D_cut := (huseg_Dcut t ⟨ht0, hle⟩).1
      have hwK : E_Δ (u_seg t) ∈ K_band3 := ⟨u_seg t, hD, rfl⟩
      dsimp [ψ_D]; rw [if_pos hwK, hEinv_left _ hD]
      dsimp [u_seg]; rw [hmk2]
    · push_neg at hle
      dsimp [L_ψ]; rw [if_neg (not_le_of_gt hle), hβ_right t hle ht1]
      rw [hψD_zero_Rcomp _ (hγret_in_Rcomp _ ⟨by linarith, by linarith⟩)]
      rcases hσ₂_cases with rfl | rfl
      · rw [show (1 : ℝ) / 2 + 1 / 2 = ((1 : ℤ) : ℝ) by norm_num]; exact hq1_int 1
      · rw [show (-1 : ℝ) / 2 + 1 / 2 = ((0 : ℤ) : ℝ) by norm_num]; exact hq1_int 0

  have hNotNull_β : ¬ IsZHNullhomotopicLoopIn M₂_ext.carrier β := by
    rintro ⟨H, p₀, hp₀, hCont_H, hMaps_H, hLoop_H, hEnd_H⟩
    have hNull_ψ : IsZHNullhomotopicLoopIn Set.univ (fun t => ψ_D (β t)) := by
      refine ⟨fun st => ψ_D (H st), ψ_D p₀, Set.mem_univ _,
        hContOn_ψD.comp hCont_H (fun st hst => hMaps_H st.1 hst.1 st.2 hst.2),
        fun _ _ _ _ => Set.mem_univ _,
        fun s hs => congrArg ψ_D (hLoop_H s hs),
        fun t ht => ⟨congrArg ψ_D (hEnd_H t ht).1, congrArg ψ_D (hEnd_H t ht).2⟩⟩
    have hEq01 : L_ψ 1 = L_ψ 0 := hNull_lift_eq _ L_ψ hCont_Lψ.continuousOn hLψ_lifts hNull_ψ
    have hDiff : L_ψ 1 - L_ψ 0 = σ₂ := by
      dsimp [L_ψ]
      rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2)), if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    have hσ₂_zero : σ₂ = 0 := by linarith
    rcases hσ₂_cases with h | h <;> linarith

  
  
  
  let F_z : Torus3 → AddCircle (1 : ℝ) := fun q => (Φ₁₁' (g₂_skel_inv q)).2.2
  have hContOn_Fz : ContinuousOn F_z wtCutP12 :=
    ((continuous_snd.comp continuous_snd).comp_continuousOn hCont_Φ11').comp hCont_g2inv
      (fun q hq => hX2_sub_W (hMaps_g2inv hq))

  have hFz_on_Tmer : ∀ w ∈ T_mer, F_z (g₂_skel (ι₂_ext w)) = (Φ_hat₂ w).2.2 := by
    intro w hw
    have hw_X2 : ι₂_ext w ∈ X₂ := hImg_Tmer_sub_X2 (Set.mem_image_of_mem ι₂_ext hw)
    dsimp [F_z]
    rw [hLeft_g2 _ hw_X2]
    exact (congrArg (fun q : Torus3 => q.2.2) (hΦhat2_eq w (hTmer_sub_carr hw))).symm

  have hCont_wtMer : Continuous wtMerTorusProj := by
    have hEq : wtMerTorusProj = fun p : ℝ × ℝ => π_mer (q1 p.1, q1 p.2) := by
      funext p; exact (hπmer_proj p.1 p.2).symm
    rw [hEq]
    exact hCont_πmer.comp ((hCont_q1.comp continuous_fst).prodMk (hCont_q1.comp continuous_snd))

  have hMaps_wtMer_P12 : Set.MapsTo wtMerTorusProj Set.univ wtCutP12 := by
    intro p _
    rw [← hπmer_proj p.1 p.2]
    exact hTmer_sub_P12 (hMaps_πmer (Set.mem_univ _))

  let G : ℝ × ℝ → AddCircle (1 : ℝ) := fun p => F_z (wtMerTorusProj p)
  have hCont_G : Continuous G :=
    hContOn_Fz.comp_continuous hCont_wtMer (fun p => hMaps_wtMer_P12 (Set.mem_univ p))

  have hG_per : ∀ (p : ℝ × ℝ) (k₁ k₂ : ℤ), G (p.1 + (k₁ : ℝ), p.2 + (k₂ : ℝ)) = G p := by
    intro p k₁ k₂
    dsimp [G]
    rw [← hπmer_proj (p.1 + (k₁ : ℝ)) (p.2 + (k₂ : ℝ)), ← hπmer_proj p.1 p.2,
      hq1_add_int, hq1_add_int]

  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (G (0, 0))
  let H_plane : C(↑unitInterval × (ℝ × ℝ), AddCircle (1 : ℝ)) :=
    ⟨fun sp => G ((sp.1 : ℝ) • sp.2),
     hCont_G.comp ((continuous_subtype_val.comp continuous_fst).smul continuous_snd)⟩
  have hHplane_0 : ∀ p : ℝ × ℝ, H_plane (0, p) = q1 e₀ := by
    intro p
    change G ((0 : ℝ) • p) = q1 e₀
    rw [zero_smul]
    exact he₀.symm
  let H_plane_til := hc1.liftHomotopy H_plane (ContinuousMap.const (ℝ × ℝ) e₀) hHplane_0
  let G_til : ℝ × ℝ → ℝ := fun p => H_plane_til (1, p)

  have hCont_Gtil : Continuous G_til :=
    H_plane_til.continuous.comp (continuous_const.prodMk continuous_id)

  have hGtil_lifts : ∀ p : ℝ × ℝ, q1 (G_til p) = G p := by
    intro p
    have h := congrFun (hc1.liftHomotopy_lifts H_plane (ContinuousMap.const (ℝ × ℝ) e₀) hHplane_0) (1, p)
    simpa [G_til, H_plane] using h

  let Δ : ℤ → ℤ → ℝ := fun k₁ k₂ => G_til ((k₁ : ℝ), (k₂ : ℝ)) - G_til (0, 0)

  have hq1_Δ : ∀ k₁ k₂ : ℤ, q1 (Δ k₁ k₂) = 0 := by
    intro k₁ k₂
    dsimp [Δ]
    rw [hq1_sub, hGtil_lifts, hGtil_lifts]
    have h0 : ((k₁ : ℝ), (k₂ : ℝ)) = ((0 : ℝ) + (k₁ : ℝ), (0 : ℝ) + (k₂ : ℝ)) := by ext <;> simp
    rw [h0, hG_per (0, 0) k₁ k₂, sub_self]

  have hGtil_shift_Δ : ∀ (p : ℝ × ℝ) (k₁ k₂ : ℤ),
      G_til (p.1 + (k₁ : ℝ), p.2 + (k₂ : ℝ)) = G_til p + Δ k₁ k₂ := by
    intro p k₁ k₂
    let g_sh : ℝ × ℝ → ℝ := fun x => G_til (x.1 + (k₁ : ℝ), x.2 + (k₂ : ℝ))
    let g_ad : ℝ × ℝ → ℝ := fun x => G_til x + Δ k₁ k₂
    have hCont_gsh : Continuous g_sh :=
      hCont_Gtil.comp ((continuous_fst.add continuous_const).prodMk
        (continuous_snd.add continuous_const))
    have hCont_gad : Continuous g_ad := hCont_Gtil.add continuous_const
    have hfn := hc1.eq_of_comp_eq hCont_gsh hCont_gad
      (funext fun x => by
        change q1 (G_til (x.1 + (k₁ : ℝ), x.2 + (k₂ : ℝ))) = q1 (G_til x + Δ k₁ k₂)
        rw [hGtil_lifts, hG_per x k₁ k₂, hq1_add, hGtil_lifts, hq1_Δ, add_zero])
      ((0 : ℝ), (0 : ℝ))
      (by
        change G_til ((0 : ℝ) + (k₁ : ℝ), (0 : ℝ) + (k₂ : ℝ)) = G_til (0, 0) + Δ k₁ k₂
        dsimp [Δ]; simp)
    exact congrFun hfn p

  have hΔ_add : ∀ a₁ a₂ b₁ b₂ : ℤ, Δ (a₁ + b₁) (a₂ + b₂) = Δ a₁ a₂ + Δ b₁ b₂ := by
    intro a₁ a₂ b₁ b₂
    have h1 : G_til (((a₁ + b₁ : ℤ) : ℝ), ((a₂ + b₂ : ℤ) : ℝ)) =
        G_til ((a₁ : ℝ) + (b₁ : ℝ), (a₂ : ℝ) + (b₂ : ℝ)) := by push_cast; rfl
    have h2 := hGtil_shift_Δ ((a₁ : ℝ), (a₂ : ℝ)) b₁ b₂
    dsimp [Δ] at h2 ⊢
    rw [h1, h2]; ring

  let φ_Δ1 : ℤ →+ ℝ :=
    { toFun := fun k => Δ k 0
      map_zero' := by dsimp [Δ]; simp
      map_add' := fun a b => by simpa using hΔ_add a 0 b 0 }
  let φ_Δ2 : ℤ →+ ℝ :=
    { toFun := fun k => Δ 0 k
      map_zero' := by dsimp [Δ]; simp
      map_add' := fun a b => by simpa using hΔ_add 0 a 0 b }

  let d_μ : ℝ := Δ 1 0
  let d_z : ℝ := Δ 0 1

  have hΔ_lin : ∀ a b : ℤ, Δ a b = (a : ℝ) * d_μ + (b : ℝ) * d_z := by
    intro a b
    have hsplit : Δ a b = Δ a 0 + Δ 0 b := by simpa using hΔ_add a 0 0 b
    have ha : Δ a 0 = (a : ℝ) * d_μ := by
      calc φ_Δ1 a = φ_Δ1 (a • (1 : ℤ)) := by simp
        _ = a • φ_Δ1 1 := map_zsmul φ_Δ1 a 1
        _ = (a : ℝ) * d_μ := by rw [zsmul_eq_mul]; rfl
    have hb : Δ 0 b = (b : ℝ) * d_z := by
      calc φ_Δ2 b = φ_Δ2 (b • (1 : ℤ)) := by simp
        _ = b • φ_Δ2 1 := map_zsmul φ_Δ2 b 1
        _ = (b : ℝ) * d_z := by rw [zsmul_eq_mul]; rfl
    rw [hsplit, ha, hb]

  have hGtil_shift : ∀ (p : ℝ × ℝ) (a b : ℤ),
      G_til (p.1 + (a : ℝ), p.2 + (b : ℝ)) = G_til p + (a : ℝ) * d_μ + (b : ℝ) * d_z := by
    intro p a b
    rw [hGtil_shift_Δ p a b, hΔ_lin a b, add_assoc]

  let H_rad : ℝ × ℝ → Torus3 := fun st =>
    let r : ℝ := (1 - st.1) * (1 / 8) + st.1 * (1 / 2)
    let xy := γ_perim (q1 st.2)
    torus3Proj (BraidClosure.mkR3 (r * (8 * xy.1)) (r * (8 * xy.2)) 0)

  have hCont_Hrad : Continuous H_rad := by
    have hCont_r : Continuous (fun st : ℝ × ℝ => (1 - st.1) * (1 / 8 : ℝ) + st.1 * (1 / 2 : ℝ)) :=
      ((continuous_const.sub continuous_fst).mul continuous_const).add
        (continuous_fst.mul continuous_const)
    have hCont_xy : Continuous (fun st : ℝ × ℝ => γ_perim (q1 st.2)) :=
      hCont_γperim.comp (hCont_q1.comp continuous_snd)
    exact hCont_torus3Proj.comp (hCont_mkR3
      (hCont_r.mul (continuous_const.mul (continuous_fst.comp hCont_xy)))
      (hCont_r.mul (continuous_const.mul (continuous_snd.comp hCont_xy)))
      continuous_const)

  have hMaps_Hrad_P12 : Set.MapsTo H_rad (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) wtCutP12 := by
    rintro ⟨s, θ⟩ ⟨⟨hs0, hs1⟩, _⟩
    let r : ℝ := (1 - s) * (1 / 8) + s * (1 / 2)
    have hr_lo : 1 / 8 ≤ r := by dsimp [r]; linarith
    have hr_hi : r ≤ 1 / 2 := by dsimp [r]; linarith
    have hr_nn : 0 ≤ r := by linarith
    let xy := γ_perim (q1 θ)
    have hxy_max : max (|xy.1|) (|xy.2|) = 1 / 8 := hγ_max (q1 θ)
    let x : R3 := BraidClosure.mkR3 (r * (8 * xy.1)) (r * (8 * xy.2)) 0
    have hx_max : max (|x 0|) (|x 1|) = r := by
      dsimp [x]
      rw [hmk0, hmk1, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg hr_nn, show |(8 : ℝ)| = 8 by norm_num,
        ← mul_max_of_nonneg _ _ hr_nn, ← mul_max_of_nonneg _ _ (by norm_num), hxy_max]
      ring
    refine ⟨x, ⟨?_, ?_⟩, rfl⟩
    · refine hFin3 ?_ ?_ ?_
      · exact le_trans (le_trans (le_max_left _ _) (le_of_eq hx_max)) hr_hi
      · exact le_trans (le_trans (le_max_right _ _) (le_of_eq hx_max)) hr_hi
      · dsimp [x]; rw [hmk2]; norm_num
    · linarith

  have hHrad_loop : ∀ s : ℝ, H_rad (s, 0) = H_rad (s, 1) := by
    intro s
    dsimp [H_rad]
    have hq10 : q1 0 = q1 1 := by symm; simpa using hq1_add_int 0 1
    rw [hq10]

  have hHrad_0 : ∀ θ : ℝ, H_rad (0, θ) = wtMerTorusProj (θ, 0) := by
    intro θ
    dsimp [H_rad, wtMerTorusProj]
    rw [hγ_eq_sq18 θ]
    congr 1; ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring

  let H_rad_map : C(↑unitInterval × ↑unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun st => F_z (H_rad (st.1.1, st.2.1)),
     hContOn_Fz.comp_continuous
       (hCont_Hrad.comp ((continuous_subtype_val.comp continuous_fst).prodMk
         (continuous_subtype_val.comp continuous_snd)))
       (fun st => hMaps_Hrad_P12 ⟨st.1.2, st.2.2⟩)⟩
  let f_rad0 : C(↑unitInterval, ℝ) :=
    ⟨fun θ => G_til (θ.1, 0),
     hCont_Gtil.comp (continuous_subtype_val.prodMk continuous_const)⟩
  have hHrad_lift0 : ∀ θ : ↑unitInterval, H_rad_map (0, θ) = q1 (f_rad0 θ) := by
    intro θ
    change F_z (H_rad (0, θ.1)) = q1 (G_til (θ.1, 0))
    rw [hHrad_0 θ.1, hGtil_lifts]
  let H_rad_til := hc1.liftHomotopy H_rad_map f_rad0 hHrad_lift0
  have hHrad_til_zero : ∀ θ : ↑unitInterval, H_rad_til (0, θ) = G_til (θ.1, 0) :=
    hc1.liftHomotopy_zero H_rad_map f_rad0 hHrad_lift0
  have hHrad_til_lifts : ∀ st : ↑unitInterval × ↑unitInterval,
      q1 (H_rad_til st) = F_z (H_rad (st.1.1, st.2.1)) :=
    fun st => congrFun (hc1.liftHomotopy_lifts H_rad_map f_rad0 hHrad_lift0) st

  let L_out : ↑unitInterval → ℝ := fun θ => H_rad_til (1, θ)
  have hCont_Lout : Continuous L_out :=
    H_rad_til.continuous.comp (continuous_const.prodMk continuous_id)
  have hLout_lifts : ∀ θ : ↑unitInterval, q1 (L_out θ) = F_z (H_rad (1, θ.1)) :=
    fun θ => hHrad_til_lifts (1, θ)

  have hLout_diff : L_out 1 - L_out 0 = d_μ := by
    let g_s1 : ↑unitInterval → ℝ := fun s => H_rad_til (s, 1)
    let g_s0 : ↑unitInterval → ℝ := fun s => H_rad_til (s, 0) + d_μ
    have hCont_gs1 : Continuous g_s1 :=
      H_rad_til.continuous.comp (continuous_id.prodMk continuous_const)
    have hCont_gs0 : Continuous g_s0 :=
      (H_rad_til.continuous.comp (continuous_id.prodMk continuous_const)).add continuous_const
    have hfn := hc1.eq_of_comp_eq hCont_gs1 hCont_gs0
      (funext fun s => by
        change q1 (H_rad_til (s, 1)) = q1 (H_rad_til (s, 0) + d_μ)
        rw [hHrad_til_lifts (s, 1), hq1_add, hHrad_til_lifts (s, 0)]
        have hq_dμ : q1 d_μ = 0 := hq1_Δ 1 0
        rw [hq_dμ, add_zero]
        exact congrArg F_z (hHrad_loop s.1).symm)
      (0 : ↑unitInterval)
      (by
        change H_rad_til (0, 1) = H_rad_til (0, 0) + d_μ
        rw [hHrad_til_zero 1, hHrad_til_zero 0]
        change G_til (1, 0) = G_til (0, 0) + d_μ
        have h := hGtil_shift_Δ (0, 0) 1 0
        simpa [d_μ] using h)
    have h1 : H_rad_til (1, 1) = H_rad_til (1, 0) + d_μ := congrFun hfn 1
    dsimp only [L_out]
    linarith

  have hHrad_EW : ∀ τ ∈ Set.Icc (0 : ℝ) (1 / 4), H_rad (1, 3 / 4 - τ) = H_rad (1, τ) := by
    intro τ ⟨hτ0, hτ1⟩
    dsimp [H_rad]
    rw [hγ_on_Icc (3 / 4 - τ) ⟨by linarith, by linarith⟩,
      hγ_on_Icc τ ⟨hτ0, by linarith⟩]
    have hg_r : g₀ τ = (1 / 8, -1 / 8 + τ) := by
      dsimp [g₀]; rw [if_pos hτ1]
    have hg_l : g₀ (3 / 4 - τ) = (-(1 / 8 : ℝ), -1 / 8 + τ) := by
      dsimp [g₀, g₂, g₃]
      rw [if_neg (by linarith)]
      rcases lt_or_eq_of_le hτ1 with hlt | rfl
      · rw [if_neg (by linarith), if_pos (by linarith)]
        ext <;> dsimp <;> ring
      · rw [if_pos (by norm_num)]
        ext <;> dsimp <;> norm_num
    rw [hg_l, hg_r]
    dsimp [torus3Proj]
    simp only [hmk0, hmk1, hmk2]
    ext
    · dsimp
      have hsub : ((1 - (1 : ℝ)) * (1 / 8) + 1 * (1 / 2)) * (8 * -(1 / 8 : ℝ)) =
          ((1 - (1 : ℝ)) * (1 / 8) + 1 * (1 / 2)) * (8 * (1 / 8 : ℝ)) - ((1 : ℤ) : ℝ) := by norm_num
      rw [hsub]
      exact hq1_sub_int _ 1
    · dsimp
    · dsimp

  have hHrad_NS : ∀ τ ∈ Set.Icc (0 : ℝ) (1 / 4), H_rad (1, 1 - τ) = H_rad (1, 1 / 4 + τ) := by
    intro τ ⟨hτ0, hτ1⟩
    dsimp [H_rad]
    rw [hγ_on_Icc (1 - τ) ⟨by linarith, by linarith⟩,
      hγ_on_Icc (1 / 4 + τ) ⟨by linarith, by linarith⟩]
    have hg_n : g₀ (1 / 4 + τ) = (1 / 8 - τ, 1 / 8) := by
      dsimp [g₀, g₂]
      rcases eq_or_lt_of_le hτ0 with rfl | hgt
      · rw [if_pos (by norm_num)]; ext <;> dsimp <;> norm_num
      · rw [if_neg (by linarith), if_pos (by linarith)]; ext <;> dsimp <;> ring
    have hg_s : g₀ (1 - τ) = (1 / 8 - τ, -(1 / 8 : ℝ)) := by
      dsimp [g₀, g₂, g₃]
      rw [if_neg (by linarith), if_neg (by linarith)]
      rcases lt_or_eq_of_le hτ1 with hlt | rfl
      · rw [if_neg (by linarith)]; ext <;> dsimp <;> ring
      · rw [if_pos (by norm_num)]; ext <;> dsimp <;> norm_num
    rw [hg_s, hg_n]
    dsimp [torus3Proj]
    simp only [hmk0, hmk1, hmk2]
    ext
    · dsimp
    · dsimp
      have hsub : ((1 - (1 : ℝ)) * (1 / 8) + 1 * (1 / 2)) * (8 * -(1 / 8 : ℝ)) =
          ((1 - (1 : ℝ)) * (1 / 8) + 1 * (1 / 2)) * (8 * (1 / 8 : ℝ)) - ((1 : ℤ) : ℝ) := by norm_num
      rw [hsub]
      exact hq1_sub_int _ 1
    · dsimp

  let pt_qtr : ↑unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let pt_half : ↑unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let pt_3qtr : ↑unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩

  have hEW_tel : L_out pt_half = L_out pt_qtr + (L_out pt_3qtr - L_out 0) := by
    let e_l : ↑unitInterval → ↑unitInterval := fun u =>
      ⟨3 / 4 - (1 / 4) * u.1, by linarith [u.2.1, u.2.2], by linarith [u.2.1, u.2.2]⟩
    let e_r : ↑unitInterval → ↑unitInterval := fun u =>
      ⟨(1 / 4) * u.1, by linarith [u.2.1], by linarith [u.2.2]⟩
    have hCont_el : Continuous e_l :=
      (continuous_const.sub (continuous_const.mul continuous_subtype_val)).subtype_mk _
    have hCont_er : Continuous e_r :=
      (continuous_const.mul continuous_subtype_val).subtype_mk _
    have hq_c : q1 (L_out pt_3qtr - L_out 0) = 0 := by
      rw [hq1_sub, hLout_lifts pt_3qtr, hLout_lifts 0]
      have h0 := hHrad_EW 0 ⟨le_rfl, by norm_num⟩
      change F_z (H_rad (1, 3 / 4)) - F_z (H_rad (1, 0)) = 0
      rw [show (3 / 4 : ℝ) = 3 / 4 - 0 by ring, h0, sub_self]
    let g_el : ↑unitInterval → ℝ := fun u => L_out (e_l u)
    let g_er : ↑unitInterval → ℝ := fun u => L_out (e_r u) + (L_out pt_3qtr - L_out 0)
    have hCont_gel : Continuous g_el := hCont_Lout.comp hCont_el
    have hCont_ger : Continuous g_er := (hCont_Lout.comp hCont_er).add continuous_const
    have hfn := hc1.eq_of_comp_eq hCont_gel hCont_ger
      (funext fun u => by
        change q1 (L_out (e_l u)) = q1 (L_out (e_r u) + (L_out pt_3qtr - L_out 0))
        rw [hLout_lifts (e_l u), hq1_add, hLout_lifts (e_r u), hq_c, add_zero]
        exact congrArg F_z (hHrad_EW ((1 / 4) * u.1) ⟨by linarith [u.2.1], by linarith [u.2.2]⟩))
      (0 : ↑unitInterval)
      (by
        have hl0 : e_l 0 = pt_3qtr := by ext; dsimp [e_l, pt_3qtr]; norm_num
        have hr0 : e_r 0 = 0 := by ext; dsimp [e_r]; norm_num
        change L_out (e_l 0) = L_out (e_r 0) + (L_out pt_3qtr - L_out 0)
        rw [hl0, hr0]; ring)
    have h1 : L_out (e_l 1) = L_out (e_r 1) + (L_out pt_3qtr - L_out 0) := congrFun hfn 1
    have hl1 : e_l 1 = pt_half := by ext; dsimp [e_l, pt_half]; norm_num
    have hr1 : e_r 1 = pt_qtr := by ext; dsimp [e_r, pt_qtr]; norm_num
    rwa [hl1, hr1] at h1

  have hNS_tel : L_out pt_3qtr = L_out pt_half + (L_out 1 - L_out pt_qtr) := by
    let n_s : ↑unitInterval → ↑unitInterval := fun u =>
      ⟨1 - (1 / 4) * u.1, by linarith [u.2.1, u.2.2], by linarith [u.2.1, u.2.2]⟩
    let n_n : ↑unitInterval → ↑unitInterval := fun u =>
      ⟨1 / 4 + (1 / 4) * u.1, by linarith [u.2.1], by linarith [u.2.2]⟩
    have hCont_ns : Continuous n_s :=
      (continuous_const.sub (continuous_const.mul continuous_subtype_val)).subtype_mk _
    have hCont_nn : Continuous n_n :=
      (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
    have hq_c : q1 (L_out 1 - L_out pt_qtr) = 0 := by
      rw [hq1_sub, hLout_lifts 1, hLout_lifts pt_qtr]
      have h0 := hHrad_NS 0 ⟨le_rfl, by norm_num⟩
      change F_z (H_rad (1, 1)) - F_z (H_rad (1, 1 / 4)) = 0
      simpa using sub_eq_zero.mpr (congrArg F_z h0)
    let g_ns : ↑unitInterval → ℝ := fun u => L_out (n_s u)
    let g_nn : ↑unitInterval → ℝ := fun u => L_out (n_n u) + (L_out 1 - L_out pt_qtr)
    have hCont_gns : Continuous g_ns := hCont_Lout.comp hCont_ns
    have hCont_gnn : Continuous g_nn := (hCont_Lout.comp hCont_nn).add continuous_const
    have hfn := hc1.eq_of_comp_eq hCont_gns hCont_gnn
      (funext fun u => by
        change q1 (L_out (n_s u)) = q1 (L_out (n_n u) + (L_out 1 - L_out pt_qtr))
        rw [hLout_lifts (n_s u), hq1_add, hLout_lifts (n_n u), hq_c, add_zero]
        exact congrArg F_z (hHrad_NS ((1 / 4) * u.1) ⟨by linarith [u.2.1], by linarith [u.2.2]⟩))
      (0 : ↑unitInterval)
      (by
        have hs0 : n_s 0 = 1 := by ext; dsimp [n_s]; norm_num
        have hn0 : n_n 0 = pt_qtr := by ext; dsimp [n_n, pt_qtr]; norm_num
        change L_out (n_s 0) = L_out (n_n 0) + (L_out 1 - L_out pt_qtr)
        rw [hs0, hn0]; ring)
    have h1 : L_out (n_s 1) = L_out (n_n 1) + (L_out 1 - L_out pt_qtr) := congrFun hfn 1
    have hs1 : n_s 1 = pt_3qtr := by ext; dsimp [n_s, pt_3qtr]; norm_num
    have hn1 : n_n 1 = pt_half := by ext; dsimp [n_n, pt_half]; norm_num
    rwa [hs1, hn1] at h1

  have hd_μ_zero : d_μ = 0 := by linarith [hLout_diff, hEW_tel, hNS_tel]

  
  let rim3 : ℝ → R3 := fun θ =>
    BraidClosure.mkR3 (8 * (γ_perim (q1 θ)).1) (8 * (γ_perim (q1 θ)).2) 0
  have hCont_rim3 : Continuous rim3 :=
    hCont_mkR3 (continuous_const.mul (continuous_fst.comp (hCont_γperim.comp hCont_q1)))
      (continuous_const.mul (continuous_snd.comp (hCont_γperim.comp hCont_q1)))
      continuous_const

  have hrim3_01 : rim3 0 = rim3 1 := by
    dsimp [rim3]
    have hq10 : q1 0 = q1 1 := by symm; simpa using hq1_add_int 0 1
    rw [hq10]

  have hrim3_max : ∀ θ : ℝ, max (|(rim3 θ) 0|) (|(rim3 θ) 1|) = 1 := by
    intro θ
    dsimp [rim3]
    rw [hmk0, hmk1, abs_mul, abs_mul, show |(8 : ℝ)| = 8 by norm_num,
      ← mul_max_of_nonneg _ _ (by norm_num), hγ_max (q1 θ)]
    norm_num

  have hrim3_scale_cube1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ,
      (1 - s) • rim3 θ ∈ closedCube3 1 := by
    intro s ⟨hs0, hs1⟩ θ
    have hs_abs : |1 - s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hm := hrim3_max θ
    have hr0 : |(rim3 θ) 0| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hm)
    have hr1 : |(rim3 θ) 1| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hm)
    refine hFin3 ?_ ?_ ?_
    · simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
      nlinarith [abs_nonneg (1 - s), abs_nonneg ((rim3 θ) 0)]
    · simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
      nlinarith [abs_nonneg (1 - s), abs_nonneg ((rim3 θ) 1)]
    · simp only [PiLp.smul_apply, smul_eq_mul]
      dsimp [rim3]; rw [hmk2, mul_zero]; norm_num

  have hNull_fmer : IsZHNullhomotopicLoopIn Set.univ (fun θ => G (f_band_raw (θ, 0))) := by
    let H_rim : ℝ × ℝ → AddCircle (1 : ℝ) := fun st =>
      (Φ_hat₂ (E_Δ ((1 - st.1) • rim3 st.2))).2.2
    have h0_cube : (0 : R3) ∈ closedCube3 1 := fun i => by simp
    refine ⟨H_rim, (Φ_hat₂ (E_Δ 0)).2.2, Set.mem_univ _, ?_,
      fun _ _ _ _ => Set.mem_univ _, ?_, ?_⟩
    · have hCont_smul : Continuous (fun st : ℝ × ℝ => (1 - st.1) • rim3 st.2) :=
        (continuous_const.sub continuous_fst).smul (hCont_rim3.comp continuous_snd)
      refine ((continuous_snd.comp continuous_snd).comp_continuousOn hCont_Φhat2).comp
        (hEΔ_cont.comp hCont_smul.continuousOn (fun st hst => hrim3_scale_cube1 st.1 hst.1 st.2)) ?_
      intro st hst
      exact hEΔ_sub ⟨(1 - st.1) • rim3 st.2, hrim3_scale_cube1 st.1 hst.1 st.2, rfl⟩
    · intro s _
      dsimp [H_rim]; rw [hrim3_01]
    · intro θ hθ
      refine ⟨?_, ?_⟩
      · dsimp [H_rim]
        rw [sub_zero, one_smul]
        have hrim_cube : rim3 θ ∈ closedCube3 1 := by
          simpa using hrim3_scale_cube1 0 ⟨le_rfl, zero_le_one⟩ θ
        have hErim_Tmer : E_Δ (rim3 θ) ∈ T_mer := hEΔ_rim (rim3 θ) hrim_cube (hrim3_max θ)
        rw [← hFz_on_Tmer _ hErim_Tmer]
        have hrim_eq : BraidClosure.mkR3 (sqPerimParam 1 (8 * θ)).1 (sqPerimParam 1 (8 * θ)).2 0 =
            rim3 θ := by
          rw [hsq1_eq_8 θ]
        have hproj := hf_proj θ hθ 0 ⟨by norm_num, by norm_num⟩
        dsimp only at hproj
        rw [hrim_eq] at hproj
        dsimp [G, e_rim] at hproj ⊢
        rw [hproj]
      · dsimp [H_rim]; rw [sub_self, zero_smul]

  have hm₂_dz_zero : (m₂ : ℝ) * d_z = 0 := by
    let L_f : ℝ → ℝ := fun θ => G_til (f_band_raw (θ, 0))
    have hCont_Lf : Continuous L_f :=
      hCont_Gtil.comp (hf_cont.comp (continuous_id.prodMk continuous_const))
    have hEq01 : L_f 1 = L_f 0 :=
      hNull_lift_eq _ L_f hCont_Lf.continuousOn (fun θ _ => hGtil_lifts _) hNull_fmer
    dsimp [L_f] at hEq01
    rw [show (1 : ℝ) = 0 + 1 by norm_num, hf_per 0 0,
      hGtil_shift (f_band_raw (0, 0)) m₁ m₂, hd_μ_zero, mul_zero, add_zero] at hEq01
    linarith

  have hm₂_eq_zero : m₂ = 0 := by
    by_contra hm₂_ne
    have hm₂_R_ne : (m₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm₂_ne
    have hdz_zero : d_z = 0 := (mul_eq_zero.mp hm₂_dz_zero).resolve_left hm₂_R_ne
    have hGtil_per : ∀ (p : ℝ × ℝ) (k₁ k₂ : ℤ),
        G_til (p.1 + (k₁ : ℝ), p.2 + (k₂ : ℝ)) = G_til p := by
      intro p k₁ k₂
      rw [hGtil_shift p k₁ k₂, hd_μ_zero, hdz_zero]
      ring
    let β_mer : ℝ → Torus3 := fun t => g₂_skel (ι₂_ext (β t))
    let β_tor : ℝ → wtTorus2 := fun t => π_mer_inv (β_mer t)
    have hMaps_β_X2 : Set.MapsTo (fun t => ι₂_ext (β t)) (Set.Icc (0 : ℝ) 1) X₂ :=
      fun t ht => hImg_Tmer_sub_X2 (Set.mem_image_of_mem ι₂_ext (hMaps_β_Tmer ht))
    have hMaps_βmer_Tmer : Set.MapsTo β_mer (Set.Icc (0 : ℝ) 1) wtCutTmerModel := by
      intro t ht
      rw [← hImg_Tmer]
      exact Set.mem_image_of_mem g₂_skel (Set.mem_image_of_mem ι₂_ext (hMaps_β_Tmer ht))
    have hContOn_βmer : ContinuousOn β_mer (Set.Icc (0 : ℝ) 1) :=
      hCont_g2.comp (hCont_ι2.comp hCont_β).continuousOn hMaps_β_X2
    have hContOn_βtor : ContinuousOn β_tor (Set.Icc (0 : ℝ) 1) :=
      hContOn_πmer_inv.comp hContOn_βmer hMaps_βmer_Tmer
    have hβtor_01 : β_tor 0 = β_tor 1 := by
      dsimp [β_tor, β_mer]; rw [hβ_closed]
    obtain ⟨a₀, ha₀⟩ := QuotientAddGroup.mk_surjective (β_tor 0).1
    obtain ⟨b₀, hb₀⟩ := QuotientAddGroup.mk_surjective (β_tor 0).2
    let γ_tor1 : C(↑unitInterval, AddCircle (1 : ℝ)) :=
      ⟨fun t => (β_tor t.1).1,
       (continuous_fst.comp_continuousOn hContOn_βtor).comp_continuous
         continuous_subtype_val (fun t => t.2)⟩
    let γ_tor2 : C(↑unitInterval, AddCircle (1 : ℝ)) :=
      ⟨fun t => (β_tor t.1).2,
       (continuous_snd.comp_continuousOn hContOn_βtor).comp_continuous
         continuous_subtype_val (fun t => t.2)⟩
    have hγ1_0 : γ_tor1 0 = q1 a₀ := ha₀.symm
    have hγ2_0 : γ_tor2 0 = q1 b₀ := hb₀.symm
    let b₁ := hc1.liftPath γ_tor1 a₀ hγ1_0
    let b₂ := hc1.liftPath γ_tor2 b₀ hγ2_0
    have hb₁_lifts : ∀ t : ↑unitInterval, q1 (b₁ t) = (β_tor t.1).1 :=
      fun t => congrFun (hc1.liftPath_lifts γ_tor1 a₀ hγ1_0) t
    have hb₂_lifts : ∀ t : ↑unitInterval, q1 (b₂ t) = (β_tor t.1).2 :=
      fun t => congrFun (hc1.liftPath_lifts γ_tor2 b₀ hγ2_0) t
    have hq_b1 : q1 (b₁ 1 - b₁ 0) = 0 := by
      rw [hq1_sub, hb₁_lifts 1, hb₁_lifts 0]
      change (β_tor 1).1 - (β_tor 0).1 = 0
      rw [hβtor_01, sub_self]
    have hq_b2 : q1 (b₂ 1 - b₂ 0) = 0 := by
      rw [hq1_sub, hb₂_lifts 1, hb₂_lifts 0]
      change (β_tor 1).2 - (β_tor 0).2 = 0
      rw [hβtor_01, sub_self]
    obtain ⟨k₁, hk₁⟩ := (hq1_zero_iff (b₁ 1 - b₁ 0)).mp hq_b1
    obtain ⟨k₂, hk₂⟩ := (hq1_zero_iff (b₂ 1 - b₂ 0)).mp hq_b2
    let cl_I : ℝ → ↑unitInterval := fun t =>
      ⟨cl_unit t, (hMem_cl_unit t).1, (hMem_cl_unit t).2⟩
    have hCont_clI : Continuous cl_I := hCont_cl_unit.subtype_mk _
    let L_β : ℝ → ℝ := fun t => G_til (b₁ (cl_I t), b₂ (cl_I t))
    have hCont_Lβ : Continuous L_β :=
      hCont_Gtil.comp ((b₁.continuous.comp hCont_clI).prodMk (b₂.continuous.comp hCont_clI))
    have hLβ_01 : L_β 0 = L_β 1 := by
      have hcl0 : cl_I 0 = 0 := by ext; dsimp [cl_I, cl_unit]; norm_num
      have hcl1 : cl_I 1 = 1 := by ext; dsimp [cl_I, cl_unit]; norm_num
      dsimp [L_β]; rw [hcl0, hcl1]
      have hb1_eq : b₁ 1 = b₁ 0 + (k₁ : ℝ) := by linarith
      have hb2_eq : b₂ 1 = b₂ 0 + (k₂ : ℝ) := by linarith
      rw [hb1_eq, hb2_eq]
      exact (hGtil_per (b₁ 0, b₂ 0) k₁ k₂).symm
    have hLβ_lifts : ∀ t ∈ Set.Icc (0 : ℝ) 1, q1 (L_β t) = (Φ_hat₂ (β t)).2.2 := by
      intro t ⟨ht0, ht1⟩
      have hcl_t : cl_I t = ⟨t, ht0, ht1⟩ := by
        ext; dsimp [cl_I, cl_unit]
        rw [min_eq_right ht1, max_eq_right ht0]
      dsimp [L_β]
      rw [hcl_t, hGtil_lifts]
      dsimp [G]
      have htor_eq : (q1 (b₁ ⟨t, ht0, ht1⟩), q1 (b₂ ⟨t, ht0, ht1⟩)) = β_tor t :=
        Prod.ext (hb₁_lifts ⟨t, ht0, ht1⟩) (hb₂_lifts ⟨t, ht0, ht1⟩)
      rw [← hπmer_proj, htor_eq]
      dsimp [β_tor]
      rw [hπmer_right _ (hMaps_βmer_Tmer ⟨ht0, ht1⟩)]
      exact hFz_on_Tmer (β t) (hMaps_β_Tmer ⟨ht0, ht1⟩)
    have hNull_Φβ : IsZHNullhomotopicLoopIn Set.univ (fun t => (Φ_hat₂ (β t)).2.2) := by
      refine ⟨fun st => q1 ((1 - st.1) * L_β st.2), 0, Set.mem_univ _,
        (hCont_q1.comp ((continuous_const.sub continuous_fst).mul
          (hCont_Lβ.comp continuous_snd))).continuousOn,
        fun _ _ _ _ => Set.mem_univ _,
        fun s _ => by dsimp; rw [hLβ_01],
        fun t ht => ?_⟩
      refine ⟨?_, ?_⟩
      · dsimp; rw [sub_zero, one_mul]; exact hLβ_lifts t ht
      · dsimp; rw [sub_self, zero_mul, show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num]; exact hq1_int 0
    have hMaps_β_carr : Set.MapsTo β (Set.Icc (0 : ℝ) 1) M₂_ext.carrier :=
      fun t ht => hTmer_sub_carr (hMaps_β_Tmer ht)
    exact hNotNull_β (hLoopRefl β hCont_β.continuousOn hβ_closed hMaps_β_carr hNull_Φβ)

  
  have hm₁_cases : m₁ = 1 ∨ m₁ = -1 := by
    have hgcd0 : Int.gcd m₁ 0 = 1 := hm₂_eq_zero ▸ hgcd
    rw [Int.gcd_zero_right] at hgcd0
    simpa using Int.natAbs_eq_iff.mp hgcd0

  have hValid_raw : wtIsValidPAWaistBand2D e_rim f_band_raw := by
    refine ⟨hf_cont, ⟨m₁, hm₁_cases, fun θ s => ?_⟩, hf_inj, hf_proj, hf_pa⟩
    rw [hf_per θ s, hm₂_eq_zero, Int.cast_zero, add_zero]

  exact ⟨hValid_raw, hPre_Trem⟩


theorem mhe_shell12_collar_and_alpha_gap : ∀ (W₁₁ M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
      (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
      (E_Δ : R3 → (Fin M₂_ext.n → ℝ))
      (r₂ r₃ : ℝ),
      3 / 8 < r₂ →
      r₂ < r₃ →
      r₃ < 1 / 2 →
      (∀ t ∈ W₁₁.tets, (zhTetFinset t).card = 4) →
      t₀ ∈ W₁₁.tets →
      Set.InjOn ι₂_ext M₂_ext.carrier →
      ι₂_ext '' M₂_ext.carrier ⊆ W₁₁.carrier →
      Disjoint (ι₂_ext '' M₂_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      Disjoint T_mer S_mid₂ →
      M₂_ext.bdryCarrier = T_mer ∪ S_mid₂ →
      wtHasOuterShell12 W₁₁ M₂_ext t₀ ι₂_ext S_mid₂ r₂ r₃ v_r2₂ v_r3₂ →
      ContinuousOn E_Δ (closedCube3 1) →
      E_Δ '' closedCube3 1 ⊆ M₂_ext.carrier →
      (∀ u ∈ closedCube3 1, E_Δ u ∈ M₂_ext.bdryCarrier ↔ max (|u 0|) (|u 1|) = 1) →
      (∀ u ∈ closedCube3 1, max (|u 0|) (|u 1|) = 1 → E_Δ u ∈ T_mer) →
      ∃ α_gap : ℝ,
        r₂ < α_gap ∧
        α_gap < r₃ ∧
        Disjoint (ι₂_ext '' (E_Δ '' closedCube3 1)) (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_gap) ∧
        zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet α_gap \ wtOpenHomTet r₂) ⊆
          ι₂_ext '' M₂_ext.carrier :=
by
  classical
  intro W₁₁ M₂_ext t₀ ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ E_Δ r₂ r₃
    hr₂_gt hr₂_lt_r₃ hr₃_lt hCard4 ht₀ hInj_ι2ext hM2_sub_W hDisj_M2_r2
    hDisj_TmerS2 hBdry_M2 hOuterShell2 hCont_EΔ hEΔ_sub hEΔ_bdry hEΔ_rim

  have hr₂_pos : 0 < r₂ := by linarith
  have hr₃_pos : 0 < r₃ := by linarith
  have hdiff_pos : 0 < r₃ - r₂ := by linarith

  have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
    intro P h0 h1 h2 i; fin_cases i <;> assumption

  have hClosedHom_iff : ∀ {α : ℝ}, 0 < α → ∀ u : R3,
      u ∈ wtClosedHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 ≤ mheTetFaceCoord m u := by
    intro α hα u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ m
      fin_cases m <;>
        simp [mheTetFaceCoord, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> nlinarith
    · intro hm
      have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
      dsimp [mheTetFaceCoord] at h0 h1 h2 h3
      have hα_ne : α ≠ 0 := ne_of_gt hα
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α)
        ((u 1 - (1 - α) / 4) / α)
        ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp only [v, BraidClosure.mkR3]
        change (u 0 - (1 - α) / 4) / α + (u 1 - (1 - α) / 4) / α + (u 2 - (1 - α) / 4) / α ≤ 1
        rw [← add_div, ← add_div, div_le_one hα]
        linarith
      · ext i
        refine @hFin3 (fun j => u j = ((1 - α) • wtBary3 + α • v) j) ?_ ?_ ?_ i <;>
        · simp only [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp
          field_simp [hα_ne]
          ring

  have hOpenHom_iff : ∀ {α : ℝ}, 0 < α → ∀ u : R3,
      u ∈ wtOpenHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 < mheTetFaceCoord m u := by
    intro α hα u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ m
      fin_cases m <;>
        simp [mheTetFaceCoord, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> nlinarith
    · intro hm
      have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
      dsimp [mheTetFaceCoord] at h0 h1 h2 h3
      have hα_ne : α ≠ 0 := ne_of_gt hα
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α)
        ((u 1 - (1 - α) / 4) / α)
        ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp only [v, BraidClosure.mkR3]
        change (u 0 - (1 - α) / 4) / α + (u 1 - (1 - α) / 4) / α + (u 2 - (1 - α) / 4) / α < 1
        rw [← add_div, ← add_div, div_lt_one hα]
        linarith
      · ext i
        refine @hFin3 (fun j => u j = ((1 - α) • wtBary3 + α • v) j) ?_ ?_ ?_ i <;>
        · simp only [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp
          field_simp [hα_ne]
          ring

  have hClosedMonoHom : ∀ {α β : ℝ}, 0 < α → α ≤ β →
      wtClosedHomTet α ⊆ wtClosedHomTet β := by
    intro α β hα hle u hu
    rw [hClosedHom_iff (by linarith)]
    intro m
    have hm := (hClosedHom_iff hα u).mp hu m
    linarith

  have hEmb_comb : ∀ {m : ℕ} (w : Fin m → ℝ) (p : Fin m → R3),
      (∑ i : Fin m, w i) = 1 →
      (∑ i : Fin m, w i • zhStdTetEmbed W₁₁.n t₀ (p i)) =
        zhStdTetEmbed W₁₁.n t₀ (∑ i : Fin m, w i • p i) := by
    intro m w p hw
    ext j
    simp only [zhStdTetEmbed, zhTetBaryComb, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have h0 : (∑ i : Fin m, w i • p i) 0 = ∑ i : Fin m, w i * (p i 0) := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
    have h1 : (∑ i : Fin m, w i • p i) 1 = ∑ i : Fin m, w i * (p i 1) := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
    have h2 : (∑ i : Fin m, w i • p i) 2 = ∑ i : Fin m, w i * (p i 2) := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, h0, h1, h2]
    have hrew : (1 - (∑ i : Fin m, w i * p i 0) - (∑ i : Fin m, w i * p i 1) -
        (∑ i : Fin m, w i * p i 2)) =
        ∑ i : Fin m, w i * (1 - p i 0 - p i 1 - p i 2) := by
      calc 1 - (∑ i, w i * p i 0) - (∑ i, w i * p i 1) - (∑ i, w i * p i 2)
          = (∑ i, w i) - (∑ i, w i * p i 0) - (∑ i, w i * p i 1) - (∑ i, w i * p i 2) := by
              rw [hw]
        _ = ∑ i, (w i - w i * p i 0 - w i * p i 1 - w i * p i 2) := by
              simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        _ = ∑ i, w i * (1 - p i 0 - p i 1 - p i 2) := by
              refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring

  have ht₀_card : (zhTetFinset t₀).card = 4 := hCard4 t₀ ht₀
  have hCard3 : ∀ (a b c : Fin W₁₁.n), ({a, b, c} : Finset (Fin W₁₁.n)).card ≤ 3 := by
    intro a b c
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  have hne01 : t₀.1 ≠ t₀.2.1 := by
    intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.2.1, t₀.2.2.1, t₀.2.2.2} := by
      intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
  have hne02 : t₀.1 ≠ t₀.2.2.1 := by
    intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.2.1, t₀.2.2.1, t₀.2.2.2} := by
      intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
  have hne03 : t₀.1 ≠ t₀.2.2.2 := by
    intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.2.1, t₀.2.2.1, t₀.2.2.2} := by
      intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
  have hne12 : t₀.2.1 ≠ t₀.2.2.1 := by
    intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
      intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
  have hne13 : t₀.2.1 ≠ t₀.2.2.2 := by
    intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
      intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
  have hne23 : t₀.2.2.1 ≠ t₀.2.2.2 := by
    intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.2} := by
      intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega

  have hEmb_t0 : ∀ u : R3,
      (zhStdTetEmbed W₁₁.n t₀ u) t₀.1 = 1 - u 0 - u 1 - u 2 ∧
      (zhStdTetEmbed W₁₁.n t₀ u) t₀.2.1 = u 0 ∧
      (zhStdTetEmbed W₁₁.n t₀ u) t₀.2.2.1 = u 1 ∧
      (zhStdTetEmbed W₁₁.n t₀ u) t₀.2.2.2 = u 2 := by
    intro u
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [zhStdTetEmbed, zhTetBaryComb, hne01, hne02, hne03]
    · simp [zhStdTetEmbed, zhTetBaryComb, Ne.symm hne01, hne12, hne13]
    · simp [zhStdTetEmbed, zhTetBaryComb, Ne.symm hne02, Ne.symm hne12, hne23]
    · simp [zhStdTetEmbed, zhTetBaryComb, Ne.symm hne03, Ne.symm hne13, Ne.symm hne23]

  have hEmb_out : ∀ (u : R3) (i : Fin W₁₁.n), i ∉ zhTetFinset t₀ →
      (zhStdTetEmbed W₁₁.n t₀ u) i = 0 := by
    intro u i hi
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rcases hi with ⟨hi0, hi1, hi2, hi3⟩
    simp [zhStdTetEmbed, zhTetBaryComb, hi0, hi1, hi2, hi3]

  let σ : (Fin W₁₁.n → ℝ) → ℝ :=
    fun z => min (min (z t₀.1) (z t₀.2.1)) (min (z t₀.2.2.1) (z t₀.2.2.2))

  have hσ_emb_ge : ∀ {α : ℝ}, 0 < α → ∀ u ∈ wtClosedHomTet α,
      (1 - α) / 4 ≤ σ (zhStdTetEmbed W₁₁.n t₀ u) := by
    intro α hα u hu
    have hm := (hClosedHom_iff hα u).mp hu
    have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
    dsimp [mheTetFaceCoord] at h0 h1 h2 h3
    obtain ⟨e0, e1, e2, e3⟩ := hEmb_t0 u
    dsimp [σ]
    rw [e0, e1, e2, e3]
    exact le_min (le_min h0 h1) (le_min h2 h3)

  have hMem_of_σ : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ z ∈ W₁₁.carrier,
      (1 - α) / 4 ≤ σ z → z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α := by
    intro α hα hα1 z hzW hσ
    have h01 : (1 - α) / 4 ≤ min (z t₀.1) (z t₀.2.1) := le_trans hσ (min_le_left _ _)
    have h23 : (1 - α) / 4 ≤ min (z t₀.2.2.1) (z t₀.2.2.2) := le_trans hσ (min_le_right _ _)
    have hz0 : (1 - α) / 4 ≤ z t₀.1 := le_trans h01 (min_le_left _ _)
    have hz1 : (1 - α) / 4 ≤ z t₀.2.1 := le_trans h01 (min_le_right _ _)
    have hz2 : (1 - α) / 4 ≤ z t₀.2.2.1 := le_trans h23 (min_le_left _ _)
    have hz3 : (1 - α) / 4 ≤ z t₀.2.2.2 := le_trans h23 (min_le_right _ _)
    rcases hzW with ⟨t', ht', _hz_nn, hz_sum, hz_supp⟩
    have hSub_t0 : zhTetFinset t₀ ⊆ zhTetFinset t' := by
      intro v hv
      by_contra hnv
      have hzv := hz_supp v hnv
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> linarith
    have hEq_set : zhTetFinset t₀ = zhTetFinset t' :=
      Finset.eq_of_subset_of_card_le hSub_t0 (by rw [hCard4 t' ht', ht₀_card])
    have hz_out : ∀ i : Fin W₁₁.n, i ∉ zhTetFinset t₀ → z i = 0 :=
      fun i hi => hz_supp i (hEq_set ▸ hi)
    have hz_sum4 : z t₀.1 + z t₀.2.1 + z t₀.2.2.1 + z t₀.2.2.2 = 1 := by
      have hsub_univ : ∑ i ∈ zhTetFinset t₀, z i = ∑ i : Fin W₁₁.n, z i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz_out i hi)
      rw [hz_sum] at hsub_univ
      dsimp only [zhTetFinset] at hsub_univ
      rw [Finset.sum_insert (by simp [hne01, hne02, hne03]),
          Finset.sum_insert (by simp [hne12, hne13]),
          Finset.sum_insert (by simp [hne23]),
          Finset.sum_singleton] at hsub_univ
      linarith
    let u : R3 := BraidClosure.mkR3 (z t₀.2.1) (z t₀.2.2.1) (z t₀.2.2.2)
    have hu_mem : u ∈ wtClosedHomTet α := by
      rw [hClosedHom_iff hα]
      intro m
      fin_cases m <;> simp [mheTetFaceCoord, u, BraidClosure.mkR3] <;> linarith
    refine ⟨u, hu_mem, ?_⟩
    ext i
    by_cases hi : i ∈ zhTetFinset t₀
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
      obtain ⟨e0, e1, e2, e3⟩ := hEmb_t0 u
      rcases hi with rfl | rfl | rfl | rfl
      · rw [e0]; simp [u, BraidClosure.mkR3]; linarith
      · rw [e1]; simp [u, BraidClosure.mkR3]
      · rw [e2]; simp [u, BraidClosure.mkR3]
      · rw [e3]; simp [u, BraidClosure.mkR3]
    · exact (hEmb_out u i hi).trans (hz_out i hi).symm

  let patPairs : (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool) →
      Finset (Fin 4 × Bool) :=
    fun pat => {(pat.1, pat.2.2.2.2.1), (pat.2.1, pat.2.2.2.2.2.1),
                (pat.2.2.1, pat.2.2.2.2.2.2.1), (pat.2.2.2.1, pat.2.2.2.2.2.2.2)}

  have hPat_lookup : ∀ (i₀ : Fin 4),
      let o := egbOther3 i₀
      (∃ pat ∈ wtShell12Pattern,
        (o.1, false) ∈ patPairs pat ∧ (o.1, true) ∈ patPairs pat ∧
        (o.2.1, true) ∈ patPairs pat ∧ (o.2.2, true) ∈ patPairs pat) ∧
      (∃ pat ∈ wtShell12Pattern,
        (o.1, false) ∈ patPairs pat ∧ (o.2.1, false) ∈ patPairs pat ∧
        (o.2.1, true) ∈ patPairs pat ∧ (o.2.2, true) ∈ patPairs pat) ∧
      (∃ pat ∈ wtShell12Pattern,
        (o.1, false) ∈ patPairs pat ∧ (o.2.1, false) ∈ patPairs pat ∧
        (o.2.2, false) ∈ patPairs pat ∧ (o.2.2, true) ∈ patPairs pat) := by
    decide

  have hOther3_exhaust : ∀ (i₀ j : Fin 4),
      let o := egbOther3 i₀
      j = i₀ ∨ j = o.1 ∨ j = o.2.1 ∨ j = o.2.2 := by
    decide

  have hPatPairs_mem_tet : ∀ (pat : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool)
      (j : Fin 4) (b : Bool),
      (j, b) ∈ patPairs pat →
      (if b then v_r2₂ j else v_r3₂ j) ∈ zhTetFinset (omfgShellPatTet v_r2₂ v_r3₂ pat) := by
    intro pat j b hmem
    dsimp only [patPairs] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    dsimp only [omfgShellPatTet, zhTetFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

  have hImg_v2 := hOuterShell2.2.2.2.1
  have hImg_v3 := hOuterShell2.2.2.2.2.1
  have hSmid_eq := hOuterShell2.2.2.2.2.2.1
  have hHasPat : ∀ pat ∈ wtShell12Pattern, omfgShellPatTet v_r2₂ v_r3₂ pat ∈ M₂_ext.tets :=
    hOuterShell2.2.2.2.2.2.2.1

  have hCollarGen : ∀ u : R3,
      let f : Fin 4 → ℝ := fun j => mheTetFaceCoord j u
      let m : ℝ := min (min (f 0) (f 1)) (min (f 2) (f 3))
      (1 - r₃) / 4 ≤ m →
      m ≤ (1 - r₂) / 4 →
      zhStdTetEmbed W₁₁.n t₀ u ∈ ι₂_ext '' M₂_ext.carrier ∧
      (m = (1 - r₂) / 4 → zhStdTetEmbed W₁₁.n t₀ u ∈ ι₂_ext '' S_mid₂) := by
    intro u f m hm_lo hm_hi
    let r : ℝ := 1 - 4 * m
    have hr_lo : r₂ ≤ r := by dsimp [r]; linarith
    have hr_hi : r ≤ r₃ := by dsimp [r]; linarith
    let L : Fin 4 → ℝ := fun j => f j - m
    have hm_le_f : ∀ j : Fin 4, m ≤ f j := by
      intro j
      fin_cases j
      · exact le_trans (min_le_left _ _) (min_le_left _ _)
      · exact le_trans (min_le_left _ _) (min_le_right _ _)
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hL_nonneg : ∀ j : Fin 4, 0 ≤ L j := fun j => sub_nonneg.mpr (hm_le_f j)
    have hf_sum : f 0 + f 1 + f 2 + f 3 = 1 := by
      dsimp [f, mheTetFaceCoord]; ring
    have hL_sum : L 0 + L 1 + L 2 + L 3 = r := by
      dsimp [L, r]; linarith
    let P : Fin 5 → ℝ := ![0, L 0, L 0 + L 1, L 0 + L 1 + L 2, L 0 + L 1 + L 2 + L 3]
    have hP_diff : ∀ j : Fin 4, P j.succ - P j.castSucc = L j := by
      intro j; fin_cases j <;> simp [P]
    have hP_mono : ∀ j : Fin 4, P j.castSucc ≤ P j.succ := by
      intro j; linarith [hP_diff j, hL_nonneg j]
    have hP_nonneg : ∀ k : Fin 5, 0 ≤ P k := by
      intro k; fin_cases k <;> simp [P] <;> linarith [hL_nonneg 0, hL_nonneg 1, hL_nonneg 2, hL_nonneg 3]
    let C : ℝ := r₃ * (r - r₂) / (r₃ - r₂)
    have hC_nonneg : 0 ≤ C :=
      div_nonneg (mul_nonneg (le_of_lt hr₃_pos) (by linarith)) (le_of_lt hdiff_pos)
    have hr_sub_C : r - C = r₂ * (r₃ - r) / (r₃ - r₂) := by
      dsimp [C]; field_simp [ne_of_gt hdiff_pos]; ring
    have hC_le_r : C ≤ r := by
      have : 0 ≤ r - C := by
        rw [hr_sub_C]
        exact div_nonneg (mul_nonneg (le_of_lt hr₂_pos) (by linarith)) (le_of_lt hdiff_pos)
      linarith
    let w₃ : Fin 4 → ℝ := fun j => (min C (P j.succ) - min C (P j.castSucc)) / r₃
    let w₂ : Fin 4 → ℝ := fun j => (max C (P j.succ) - max C (P j.castSucc)) / r₂
    have hw₃_nn : ∀ j : Fin 4, 0 ≤ w₃ j := fun j =>
      div_nonneg (sub_nonneg.mpr (min_le_min_left C (hP_mono j))) (le_of_lt hr₃_pos)
    have hw₂_nn : ∀ j : Fin 4, 0 ≤ w₂ j := fun j =>
      div_nonneg (sub_nonneg.mpr (max_le_max_left C (hP_mono j))) (le_of_lt hr₂_pos)
    have hP0 : P 0 = 0 := rfl
    have hP4 : P 4 = r := hL_sum
    have hsum_w₃ : (∑ j : Fin 4, w₃ j) = C / r₃ := by
      rw [Fin.sum_univ_four]
      dsimp only [w₃]
      change ((min C (P 1) - min C (P 0)) / r₃ + (min C (P 2) - min C (P 1)) / r₃ +
        (min C (P 3) - min C (P 2)) / r₃ + (min C (P 4) - min C (P 3)) / r₃) = C / r₃
      rw [← add_div, ← add_div, ← add_div]
      have htel : (min C (P 1) - min C (P 0)) + (min C (P 2) - min C (P 1)) +
          (min C (P 3) - min C (P 2)) + (min C (P 4) - min C (P 3)) =
          min C (P 4) - min C (P 0) := by ring
      rw [htel, hP4, hP0, min_eq_left hC_le_r, min_eq_right hC_nonneg, sub_zero]
    have hsum_w₂ : (∑ j : Fin 4, w₂ j) = (r - C) / r₂ := by
      rw [Fin.sum_univ_four]
      dsimp only [w₂]
      change ((max C (P 1) - max C (P 0)) / r₂ + (max C (P 2) - max C (P 1)) / r₂ +
        (max C (P 3) - max C (P 2)) / r₂ + (max C (P 4) - max C (P 3)) / r₂) = (r - C) / r₂
      rw [← add_div, ← add_div, ← add_div]
      have htel : (max C (P 1) - max C (P 0)) + (max C (P 2) - max C (P 1)) +
          (max C (P 3) - max C (P 2)) + (max C (P 4) - max C (P 3)) =
          max C (P 4) - max C (P 0) := by ring
      rw [htel, hP4, hP0, max_eq_right hC_le_r, max_eq_left hC_nonneg]
    have hsum_unit : (∑ j : Fin 4, w₂ j) + (∑ j : Fin 4, w₃ j) = 1 := by
      rw [hsum_w₂, hsum_w₃, hr_sub_C]
      dsimp only [C]
      field_simp [ne_of_gt hr₂_pos, ne_of_gt hr₃_pos, ne_of_gt hdiff_pos]
      ring
    have hrw_L : ∀ j : Fin 4, r₂ * w₂ j + r₃ * w₃ j = L j := by
      intro j
      have h2_mul : r₂ * w₂ j = max C (P j.succ) - max C (P j.castSucc) :=
        mul_div_cancel₀ _ (ne_of_gt hr₂_pos)
      have h3_mul : r₃ * w₃ j = min C (P j.succ) - min C (P j.castSucc) :=
        mul_div_cancel₀ _ (ne_of_gt hr₃_pos)
      have hm1 := min_add_max C (P j.succ)
      have hm2 := min_add_max C (P j.castSucc)
      linarith [hP_diff j]
    have hu_rec : (∑ j : Fin 4, w₂ j • wtHomTetVert r₂ j) +
        (∑ j : Fin 4, w₃ j • wtHomTetVert r₃ j) = u := by
      have h1 : w₂ 0 + w₂ 1 + w₂ 2 + w₂ 3 + (w₃ 0 + w₃ 1 + w₃ 2 + w₃ 3) = 1 := by
        simpa only [Fin.sum_univ_four] using hsum_unit
      have hL0 := hrw_L 0; have hL1 := hrw_L 1; have hL2 := hrw_L 2; have hL3 := hrw_L 3
      dsimp only [L, f, mheTetFaceCoord] at hL0 hL1 hL2 hL3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hL0 hL1 hL2 hL3
      ext d
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      refine @hFin3 (fun k =>
        ((w₂ 0 • wtHomTetVert r₂ 0 + w₂ 1 • wtHomTetVert r₂ 1 +
          w₂ 2 • wtHomTetVert r₂ 2 + w₂ 3 • wtHomTetVert r₂ 3) +
         (w₃ 0 • wtHomTetVert r₃ 0 + w₃ 1 • wtHomTetVert r₃ 1 +
          w₃ 2 • wtHomTetVert r₃ 2 + w₃ 3 • wtHomTetVert r₃ 3)) k = u k) ?_ ?_ ?_ d <;>
      · simp only [wtHomTetVert, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        dsimp
        linarith [h1, hL0, hL1, hL2, hL3]
    let w : Fin M₂_ext.n → ℝ :=
      (∑ j : Fin 4, w₂ j • Pi.single (v_r2₂ j) (1 : ℝ)) +
      (∑ j : Fin 4, w₃ j • Pi.single (v_r3₂ j) (1 : ℝ))
    have hw_nn : ∀ k : Fin M₂_ext.n, 0 ≤ w k := by
      intro k
      simp only [w, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hw₂_nn j) ?_)
        (Finset.sum_nonneg fun j _ => mul_nonneg (hw₃_nn j) ?_)
      · by_cases h : k = v_r2₂ j <;> simp [h]
      · by_cases h : k = v_r3₂ j <;> simp [h]
    have hw_sum : (∑ k : Fin M₂_ext.n, w k) = 1 := by
      have h1 : w₂ 0 + w₂ 1 + w₂ 2 + w₂ 3 + (w₃ 0 + w₃ 1 + w₃ 2 + w₃ 3) = 1 := by
        simpa only [Fin.sum_univ_four] using hsum_unit
      simp only [w, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
      linarith
    have hw_img : ι₂_ext w = zhStdTetEmbed W₁₁.n t₀ u := by
      dsimp only [w]
      rw [map_add, map_sum, map_sum]
      simp only [map_smul, hImg_v2, hImg_v3]
      let w8 : Fin (4 + 4) → ℝ := Fin.addCases w₂ w₃
      let p8 : Fin (4 + 4) → R3 := Fin.addCases (wtHomTetVert r₂) (wtHomTetVert r₃)
      have hw8_sum : (∑ i : Fin (4 + 4), w8 i) = 1 := by
        rw [Fin.sum_univ_add]
        simp only [w8, Fin.addCases_left, Fin.addCases_right]
        exact hsum_unit
      have hcomb8 := hEmb_comb w8 p8 hw8_sum
      rw [Fin.sum_univ_add, Fin.sum_univ_add] at hcomb8
      simp only [w8, p8, Fin.addCases_left, Fin.addCases_right] at hcomb8
      rw [hcomb8, hu_rec]
    have hex_i₀ : ∃ i₀ : Fin 4, f i₀ = m := by
      dsimp only [m]
      rcases min_choice (min (f 0) (f 1)) (min (f 2) (f 3)) with h01 | h23
      · rcases min_choice (f 0) (f 1) with h0 | h1
        · exact ⟨0, by rw [h01, h0]⟩
        · exact ⟨1, by rw [h01, h1]⟩
      · rcases min_choice (f 2) (f 3) with h2 | h3
        · exact ⟨2, by rw [h23, h2]⟩
        · exact ⟨3, by rw [h23, h3]⟩
    obtain ⟨i₀, hi₀⟩ := hex_i₀
    have hL_i₀ : L i₀ = 0 := by dsimp [L]; rw [hi₀, sub_self]
    have hP_i₀ : P i₀.succ = P i₀.castSucc := by linarith [hP_diff i₀, hL_i₀]
    have hw₂_i₀ : w₂ i₀ = 0 := by dsimp [w₂]; rw [hP_i₀, sub_self, zero_div]
    have hw₃_i₀ : w₃ i₀ = 0 := by dsimp [w₃]; rw [hP_i₀, sub_self, zero_div]
    refine ⟨?_, ?_⟩
    · have hFin4_cases : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
      let o := egbOther3 i₀
      have hP_ties : P o.1.succ = P o.2.1.castSucc ∧ P o.2.1.succ = P o.2.2.castSucc := by
        rcases hFin4_cases i₀ with rfl | rfl | rfl | rfl <;> simp [o, egbOther3, P, hL_i₀]
      obtain ⟨hP_ab, hP_bc⟩ := hP_ties
      have hex_pat : ∃ pat ∈ wtShell12Pattern,
          (∀ j : Fin 4, w₂ j ≠ 0 → (j, true) ∈ patPairs pat) ∧
          (∀ j : Fin 4, w₃ j ≠ 0 → (j, false) ∈ patPairs pat) := by
        obtain ⟨hPat2, hPat1, hPat0⟩ := hPat_lookup i₀
        rcases le_total C (P o.2.1.castSucc) with hC_le_b | hb_le_C
        · obtain ⟨pat, hpat_in, hp1, hp2, hp3, hp4⟩ := hPat2
          have hw₃_b : w₃ o.2.1 = 0 := by
            have hle1 : C ≤ P o.2.1.succ := le_trans hC_le_b (hP_mono o.2.1)
            dsimp [w₃]; rw [min_eq_left hle1, min_eq_left hC_le_b, sub_self, zero_div]
          have hw₃_c : w₃ o.2.2 = 0 := by
            have hle0 : C ≤ P o.2.2.castSucc := hP_bc ▸ le_trans hC_le_b (hP_mono o.2.1)
            have hle1 : C ≤ P o.2.2.succ := le_trans hle0 (hP_mono o.2.2)
            dsimp [w₃]; rw [min_eq_left hle1, min_eq_left hle0, sub_self, zero_div]
          refine ⟨pat, hpat_in, fun j hj => ?_, fun j hj => ?_⟩
          · rcases hOther3_exhaust i₀ j with rfl | rfl | rfl | rfl
            · exact False.elim (hj hw₂_i₀)
            · exact hp2
            · exact hp3
            · exact hp4
          · rcases hOther3_exhaust i₀ j with rfl | rfl | rfl | rfl
            · exact False.elim (hj hw₃_i₀)
            · exact hp1
            · exact False.elim (hj hw₃_b)
            · exact False.elim (hj hw₃_c)
        · rcases le_total C (P o.2.2.castSucc) with hC_le_c | hc_le_C
          · obtain ⟨pat, hpat_in, hp1, hp2, hp3, hp4⟩ := hPat1
            have hw₂_a : w₂ o.1 = 0 := by
              have hle1 : P o.1.succ ≤ C := hP_ab.trans_le hb_le_C
              have hle0 : P o.1.castSucc ≤ C := le_trans (hP_mono o.1) hle1
              dsimp [w₂]; rw [max_eq_left hle1, max_eq_left hle0, sub_self, zero_div]
            have hw₃_c : w₃ o.2.2 = 0 := by
              have hle1 : C ≤ P o.2.2.succ := le_trans hC_le_c (hP_mono o.2.2)
              dsimp [w₃]; rw [min_eq_left hle1, min_eq_left hC_le_c, sub_self, zero_div]
            refine ⟨pat, hpat_in, fun j hj => ?_, fun j hj => ?_⟩
            · rcases hOther3_exhaust i₀ j with rfl | rfl | rfl | rfl
              · exact False.elim (hj hw₂_i₀)
              · exact False.elim (hj hw₂_a)
              · exact hp3
              · exact hp4
            · rcases hOther3_exhaust i₀ j with rfl | rfl | rfl | rfl
              · exact False.elim (hj hw₃_i₀)
              · exact hp1
              · exact hp2
              · exact False.elim (hj hw₃_c)
          · obtain ⟨pat, hpat_in, hp1, hp2, hp3, hp4⟩ := hPat0
            have hw₂_b : w₂ o.2.1 = 0 := by
              have hle1 : P o.2.1.succ ≤ C := hP_bc.trans_le hc_le_C
              have hle0 : P o.2.1.castSucc ≤ C := le_trans (hP_mono o.2.1) hle1
              dsimp [w₂]; rw [max_eq_left hle1, max_eq_left hle0, sub_self, zero_div]
            have hw₂_a : w₂ o.1 = 0 := by
              have hle1 : P o.1.succ ≤ C :=
                hP_ab.trans_le (le_trans (hP_mono o.2.1) (hP_bc.trans_le hc_le_C))
              have hle0 : P o.1.castSucc ≤ C := le_trans (hP_mono o.1) hle1
              dsimp [w₂]; rw [max_eq_left hle1, max_eq_left hle0, sub_self, zero_div]
            refine ⟨pat, hpat_in, fun j hj => ?_, fun j hj => ?_⟩
            · rcases hOther3_exhaust i₀ j with rfl | rfl | rfl | rfl
              · exact False.elim (hj hw₂_i₀)
              · exact False.elim (hj hw₂_a)
              · exact False.elim (hj hw₂_b)
              · exact hp4
            · rcases hOther3_exhaust i₀ j with rfl | rfl | rfl | rfl
              · exact False.elim (hj hw₃_i₀)
              · exact hp1
              · exact hp2
              · exact hp3
      obtain ⟨pat, hpat_in, hsupp₂, hsupp₃⟩ := hex_pat
      refine ⟨w, ⟨omfgShellPatTet v_r2₂ v_r3₂ pat, hHasPat pat hpat_in, hw_nn, hw_sum, ?_⟩, hw_img⟩
      intro k hk_not
      simp only [w, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro j _
        by_cases hj : w₃ j = 0
        · simp [hj]
        · have hv_mem : v_r3₂ j ∈ zhTetFinset (omfgShellPatTet v_r2₂ v_r3₂ pat) :=
            hPatPairs_mem_tet pat j false (hsupp₃ j hj)
          have hne : k ≠ v_r3₂ j := fun h => hk_not (h ▸ hv_mem)
          simp [hne]
      · intro j _
        by_cases hj : w₂ j = 0
        · simp [hj]
        · have hv_mem : v_r2₂ j ∈ zhTetFinset (omfgShellPatTet v_r2₂ v_r3₂ pat) :=
            hPatPairs_mem_tet pat j true (hsupp₂ j hj)
          have hne : k ≠ v_r2₂ j := fun h => hk_not (h ▸ hv_mem)
          simp [hne]
    · intro hm_eq
      have hr_eq : r = r₂ := by dsimp [r]; linarith
      have hC_zero : C = 0 := by dsimp [C]; rw [hr_eq, sub_self, mul_zero, zero_div]
      have hw₃_zero : ∀ j : Fin 4, w₃ j = 0 := by
        intro j
        dsimp [w₃]
        rw [hC_zero, min_eq_left (hP_nonneg j.succ), min_eq_left (hP_nonneg j.castSucc),
          sub_self, zero_div]
      refine ⟨w, ?_, hw_img⟩
      rw [hSmid_eq]
      refine Set.mem_iUnion.mpr ⟨i₀, hw_nn, hw_sum, ?_⟩
      intro k hk_not
      simp only [w, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro j _; simp [hw₃_zero j]
      · intro j _
        by_cases hji : j = i₀
        · subst hji; simp [hw₂_i₀]
        · have hv_mem : v_r2₂ j ∈ (Finset.univ.erase i₀).image v_r2₂ :=
            Finset.mem_image_of_mem v_r2₂ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          have hne : k ≠ v_r2₂ j := fun h => hk_not (h ▸ hv_mem)
          simp [hne]

  have hMin_le_of_not_open : ∀ u : R3, u ∉ wtOpenHomTet r₂ →
      min (min (mheTetFaceCoord 0 u) (mheTetFaceCoord 1 u))
        (min (mheTetFaceCoord 2 u) (mheTetFaceCoord 3 u)) ≤ (1 - r₂) / 4 := by
    intro u hnot
    by_contra hlt_neg
    have hlt : (1 - r₂) / 4 < min (min (mheTetFaceCoord 0 u) (mheTetFaceCoord 1 u))
        (min (mheTetFaceCoord 2 u) (mheTetFaceCoord 3 u)) := lt_of_not_ge hlt_neg
    refine hnot ((hOpenHom_iff hr₂_pos u).mpr fun m => lt_of_lt_of_le hlt ?_)
    fin_cases m
    · exact le_trans (min_le_left _ _) (min_le_left _ _)
    · exact le_trans (min_le_left _ _) (min_le_right _ _)
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)

  have hShellCov : zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet r₃ \ wtOpenHomTet r₂) ⊆
      ι₂_ext '' M₂_ext.carrier := by
    rintro _ ⟨u, ⟨hu_cl, hu_nop⟩, rfl⟩
    have hc := (hClosedHom_iff hr₃_pos u).mp hu_cl
    exact (hCollarGen u (le_min (le_min (hc 0) (hc 1)) (le_min (hc 2) (hc 3)))
      (hMin_le_of_not_open u hu_nop)).1

  have hBdryCov : zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet r₂ ⊆ ι₂_ext '' S_mid₂ := by
    rintro _ ⟨u, ⟨hu_cl, hu_nop⟩, rfl⟩
    have hc := (hClosedHom_iff hr₂_pos u).mp hu_cl
    have hm_ge : (1 - r₂) / 4 ≤ min (min (mheTetFaceCoord 0 u) (mheTetFaceCoord 1 u))
        (min (mheTetFaceCoord 2 u) (mheTetFaceCoord 3 u)) :=
      le_min (le_min (hc 0) (hc 1)) (le_min (hc 2) (hc 3))
    have hm_le := hMin_le_of_not_open u hu_nop
    exact (hCollarGen u (by linarith) hm_le).2 (le_antisymm hm_le hm_ge)

  have hBdry_sub_carr : M₂_ext.bdryCarrier ⊆ M₂_ext.carrier := by
    intro w ⟨f, hf_bdry, hwf⟩
    have hlen_pos : 0 < (M₂_ext.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      rw [hf_bdry.2]; decide
    obtain ⟨t, ht_filt⟩ := List.exists_mem_of_length_pos hlen_pos
    rcases List.mem_filter.mp ht_filt with ⟨ht_mem, hf_sub⟩
    have hf_sub' : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub
    exact ⟨t, ht_mem, hwf.1, hwf.2.1, fun i hi => hwf.2.2 i (fun hif => hi (hf_sub' hif))⟩

  have hSmid_sub_carr : S_mid₂ ⊆ M₂_ext.carrier :=
    fun _ hw => hBdry_sub_carr (hBdry_M2 ▸ Or.inr hw)

  let K_E : Set (Fin W₁₁.n → ℝ) := ι₂_ext '' (E_Δ '' closedCube3 1)

  have hDisj_KE_r2 : Disjoint K_E (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨u_e, hu_e, rfl⟩, rfl⟩ ⟨y, hy_cl, hy_eq⟩
    have hEu_carr : E_Δ u_e ∈ M₂_ext.carrier := hEΔ_sub ⟨u_e, hu_e, rfl⟩
    by_cases hy_op : y ∈ wtOpenHomTet r₂
    · exact Set.disjoint_left.mp hDisj_M2_r2 ⟨E_Δ u_e, hEu_carr, rfl⟩ ⟨y, hy_op, hy_eq⟩
    · have hmem_bdry : zhStdTetEmbed W₁₁.n t₀ y ∈ zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet r₂ :=
        ⟨y, ⟨hy_cl, hy_op⟩, rfl⟩
      rcases hBdryCov hmem_bdry with ⟨w_mid, hw_mid, hw_eq⟩
      have hEq_w : w_mid = E_Δ u_e :=
        hInj_ι2ext (hSmid_sub_carr hw_mid) hEu_carr (hw_eq.trans hy_eq)
      have hEu_mid : E_Δ u_e ∈ S_mid₂ := hEq_w ▸ hw_mid
      have hEu_bdry : E_Δ u_e ∈ M₂_ext.bdryCarrier := hBdry_M2 ▸ Or.inr hEu_mid
      have hrim : max (|u_e 0|) (|u_e 1|) = 1 := (hEΔ_bdry u_e hu_e).mp hEu_bdry
      have hEu_Tmer : E_Δ u_e ∈ T_mer := hEΔ_rim u_e hu_e hrim
      exact Set.disjoint_left.mp hDisj_TmerS2 hEu_Tmer hEu_mid

  have hComp_cube1 : IsCompact (closedCube3 1) := by
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCl_c1 : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hCl_c1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0 : ‖x.ofLp 0‖ ^ 2 ≤ 1 := by
      have := hx 0; simp [Real.norm_eq_abs]; nlinarith [abs_nonneg (x 0)]
    have h1 : ‖x.ofLp 1‖ ^ 2 ≤ 1 := by
      have := hx 1; simp [Real.norm_eq_abs]; nlinarith [abs_nonneg (x 1)]
    have h2 : ‖x.ofLp 2‖ ^ 2 ≤ 1 := by
      have := hx 2; simp [Real.norm_eq_abs]; nlinarith [abs_nonneg (x 2)]
    nlinarith [norm_nonneg x]

  have hComp_KE : IsCompact K_E :=
    (hComp_cube1.image_of_continuousOn hCont_EΔ).image ι₂_ext.continuous_of_finiteDimensional

  have h0_cube : (0 : R3) ∈ closedCube3 1 := fun i => by simp
  have hNe_KE : K_E.Nonempty :=
    ⟨ι₂_ext (E_Δ 0), Set.mem_image_of_mem ι₂_ext (Set.mem_image_of_mem E_Δ h0_cube)⟩

  have hCont_σ : Continuous σ :=
    ((continuous_apply t₀.1).min (continuous_apply t₀.2.1)).min
      ((continuous_apply t₀.2.2.1).min (continuous_apply t₀.2.2.2))

  obtain ⟨z_max, hz_max_KE, hMax⟩ :=
    hComp_KE.exists_isMaxOn hNe_KE hCont_σ.continuousOn
  have hMax' : ∀ z ∈ K_E, σ z ≤ σ z_max := isMaxOn_iff.mp hMax
  let m_max : ℝ := σ z_max

  have hz_max_W : z_max ∈ W₁₁.carrier :=
    hM2_sub_W (Set.image_mono hEΔ_sub hz_max_KE)

  have hm_max_lt : m_max < (1 - r₂) / 4 := by
    by_contra h_ge_neg
    have h_ge : (1 - r₂) / 4 ≤ m_max := not_lt.mp h_ge_neg
    have hz_in_r2 : z_max ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂ :=
      hMem_of_σ hr₂_pos (by linarith) z_max hz_max_W h_ge
    exact Set.disjoint_left.mp hDisj_KE_r2 hz_max_KE hz_in_r2

  let α_gap : ℝ := min ((r₂ + r₃) / 2) (r₂ + 2 * ((1 - r₂) / 4 - m_max))
  have hr₂_lt_α : r₂ < α_gap := lt_min (by linarith) (by linarith)
  have hα_lt_r₃ : α_gap < r₃ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hα_pos : 0 < α_gap := by linarith
  have hα_le_right : α_gap ≤ r₂ + 2 * ((1 - r₂) / 4 - m_max) := min_le_right _ _
  have hm_lt_α : m_max < (1 - α_gap) / 4 := by linarith

  refine ⟨α_gap, hr₂_lt_α, hα_lt_r₃, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro z hz_KE ⟨u, hu_α, rfl⟩
    have h1 : σ (zhStdTetEmbed W₁₁.n t₀ u) ≤ m_max := hMax' _ hz_KE
    have h2 : (1 - α_gap) / 4 ≤ σ (zhStdTetEmbed W₁₁.n t₀ u) := hσ_emb_ge hα_pos u hu_α
    linarith
  · refine Set.Subset.trans (Set.image_mono ?_) hShellCov
    intro u ⟨hu_cl, hu_nop⟩
    exact ⟨hClosedMonoHom hα_pos (le_of_lt hα_lt_r₃) hu_cl, hu_nop⟩


theorem mhe_cap_unfold_bijection_margin_and_affinity : (∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      Set.MapsTo (mheCapUnfold σ) {u : R3 | u ∈ closedCube3 1 ∧ 1 / 2 ≤ σ * u 2} mheCapPyrSet ∧
      Set.MapsTo (mheCapUnfoldInv σ) mheCapPyrSet {u : R3 | u ∈ closedCube3 1 ∧ 1 / 2 ≤ σ * u 2} ∧
      (∀ u : R3, u ∈ closedCube3 1 → 1 / 2 ≤ σ * u 2 →
        mheCapUnfoldInv σ (mheCapUnfold σ u) = u ∧
        ((mheCapUnfold σ u) 2 = 0 ↔ max (|u 0|) (|u 1|) = 1 ∨ σ * u 2 = 1 / 2)) ∧
      (∀ z ∈ mheCapPyrSet, mheCapUnfold σ (mheCapUnfoldInv σ z) = z) ∧
      (∀ u₀ : R3, u₀ ∈ closedCube3 1 → 1 / 2 ≤ σ * u₀ 2 → σ * u₀ 2 ≤ 5 / 8 →
        ∀ z : R3, ‖z - mheCapUnfold σ u₀‖ < 1 / 16 → 0 ≤ z 2 →
          z ∈ mheCapPyrSet ∧ σ * (mheCapUnfoldInv σ z) 2 ≤ 3 / 4)) ∧
    (∀ (σ : ℝ) (S : Set R3),
      (σ = 1 ∨ σ = -1) →
      S ⊆ closedCube3 1 →
      (∀ u ∈ S, 1 / 2 ≤ σ * u 2) →
      (∀ p ∈ mheCapSeamPlanes σ,
        (∀ u ∈ S, inner ℝ p.1 u ≤ p.2) ∨ (∀ u ∈ S, p.2 ≤ inner ℝ p.1 u)) →
      ∃ B_S : R3 →ᵃ[ℝ] R3, Set.EqOn (mheCapUnfold σ) B_S S) :=
by
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hR3_ext : ∀ u v : R3, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hCube_iff : ∀ u : R3, u ∈ closedCube3 1 ↔ |u 0| ≤ 1 ∧ |u 1| ≤ 1 ∧ |u 2| ≤ 1 := by
    intro u
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
  have hCoord_le_norm : ∀ (v : R3) (i : Fin 3), |v i| ≤ ‖v‖ := by
    intro v i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hSub_apply : ∀ (u v : R3) (i : Fin 3), (u - v) i = u i - v i := by
    intro u v i; simp [PiLp.sub_apply]
  have hInner : ∀ (a b c : ℝ) (u : R3),
      inner ℝ (BraidClosure.mkR3 a b c) u = a * u 0 + b * u 1 + c * u 2 := by
    intro a b c u
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  have hσ_sq : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) → σ * σ = 1 := by
    rintro σ (rfl | rfl) <;> norm_num
  have hσ_abs : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) → ∀ r : ℝ, |σ * r| = |r| := by
    rintro σ (rfl | rfl) r <;> simp
  have hσ_t_bounds : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) →
      ∀ u ∈ closedCube3 1, 1 / 2 ≤ σ * u 2 → 0 ≤ 2 * (1 - σ * u 2) ∧ 2 * (1 - σ * u 2) ≤ 1 := by
    intro σ hσ u hu hhalf
    have hu2 : |σ * u 2| ≤ 1 := by
      rw [hσ_abs hσ]
      exact hu 2
    have hhi : σ * u 2 ≤ 1 := (abs_le.mp hu2).2
    exact ⟨by linarith, by linarith⟩

  
  have hTheta_neg : ∀ {u t : ℝ}, 0 ≤ t → u ≤ -t → pbtcHCP_Theta u t = u + t / 2 := by
    intro u t ht hu
    dsimp [pbtcHCP_Theta]
    rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  have hTheta_mid : ∀ {u t : ℝ}, -t ≤ u → u ≤ t → pbtcHCP_Theta u t = u / 2 := by
    intro u t hu1 hu2
    dsimp [pbtcHCP_Theta]
    rw [max_eq_left (by linarith), min_eq_right (by linarith)]
  have hTheta_pos : ∀ {u t : ℝ}, 0 ≤ t → t ≤ u → pbtcHCP_Theta u t = u - t / 2 := by
    intro u t ht hu
    dsimp [pbtcHCP_Theta]
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  have hThetaInv_neg : ∀ {v t : ℝ}, 0 ≤ t → v ≤ -t / 2 → pbtcHCP_ThetaInv v t = v - t / 2 := by
    intro v t ht hv
    dsimp [pbtcHCP_ThetaInv]
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  have hThetaInv_mid : ∀ {v t : ℝ}, -t / 2 ≤ v → v ≤ t / 2 → pbtcHCP_ThetaInv v t = 2 * v := by
    intro v t hv1 hv2
    dsimp [pbtcHCP_ThetaInv]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have hThetaInv_pos : ∀ {v t : ℝ}, 0 ≤ t → t / 2 ≤ v → pbtcHCP_ThetaInv v t = v + t / 2 := by
    intro v t ht hv
    dsimp [pbtcHCP_ThetaInv]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

  have hTheta_left_inv : ∀ {u t : ℝ}, 0 ≤ t → pbtcHCP_ThetaInv (pbtcHCP_Theta u t) t = u := by
    intro u t ht
    rcases le_total u (-t) with h1 | h1
    · rw [hTheta_neg ht h1, hThetaInv_neg ht (by linarith)]
      ring
    · rcases le_total u t with h2 | h2
      · rw [hTheta_mid h1 h2, hThetaInv_mid (by linarith) (by linarith)]
        ring
      · rw [hTheta_pos ht h2, hThetaInv_pos ht (by linarith)]
        ring

  have hTheta_right_inv : ∀ {v t : ℝ}, 0 ≤ t → pbtcHCP_Theta (pbtcHCP_ThetaInv v t) t = v := by
    intro v t ht
    rcases le_total v (-t / 2) with h1 | h1
    · rw [hThetaInv_neg ht h1, hTheta_neg ht (by linarith)]
      ring
    · rcases le_total v (t / 2) with h2 | h2
      · rw [hThetaInv_mid h1 h2, hTheta_mid (by linarith) (by linarith)]
        ring
      · rw [hThetaInv_pos ht h2, hTheta_pos ht (by linarith)]
        ring

  have hTheta_abs : ∀ {u t : ℝ}, 0 ≤ t → |pbtcHCP_Theta u t| = max (|u| / 2) (|u| - t / 2) := by
    intro u t ht
    rcases le_total u (-t) with h1 | h1
    · rw [hTheta_neg ht h1, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
        max_eq_right (by linarith)]
      ring
    · rcases le_total u t with h2 | h2
      · have hu_abs : |u| ≤ t := abs_le.mpr ⟨by linarith, h2⟩
        rw [hTheta_mid h1 h2, max_eq_left (by linarith)]
        rcases le_total u 0 with hu0 | hu0
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos hu0]; ring
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg hu0]
      · rw [hTheta_pos ht h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
          max_eq_right (by linarith)]

  have hThetaInv_abs : ∀ {v t : ℝ}, 0 ≤ t → |pbtcHCP_ThetaInv v t| = min (2 * |v|) (|v| + t / 2) := by
    intro v t ht
    rcases le_total v (-t / 2) with h1 | h1
    · rw [hThetaInv_neg ht h1, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
        min_eq_right (by linarith)]
      ring
    · rcases le_total v (t / 2) with h2 | h2
      · have hv_abs : |v| ≤ t / 2 := abs_le.mpr ⟨by linarith, h2⟩
        rw [hThetaInv_mid h1 h2, min_eq_left (by linarith)]
        rcases le_total v 0 with hv0 | hv0
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos hv0]; ring
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg hv0]
      · rw [hThetaInv_pos ht h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
          min_eq_right (by linarith)]

  
  have hHCP_fwd : ∀ x ∈ fc1HalfCubePlusSet,
      let y := fc1HalfCubeToPyr x
      y ∈ fc1FlatPyrPlusSet ∧
      min (y 2) (2 * (y 2 - max (|y 0|) (|y 1|))) = x 2 ∧
      fc1PyrToHalfCube y = x := by
    intro x ⟨hx_cube, hx2_nn⟩
    dsimp only
    let t := x 2
    let m := max (|x 0|) (|x 1|)
    let y := fc1HalfCubeToPyr x
    have ht0 : 0 ≤ t := hx2_nn
    have ht1 : t ≤ 1 := (abs_le.mp (hx_cube 2)).2
    have hm0 : 0 ≤ m := le_trans (abs_nonneg _) (le_max_left _ _)
    have hm1 : m ≤ 1 := max_le (hx_cube 0) (hx_cube 1)
    have hy0 : y 0 = pbtcHCP_Theta (x 0) t := hMk0 _ _ _
    have hy1 : y 1 = pbtcHCP_Theta (x 1) t := hMk1 _ _ _
    have hy2 : y 2 = max m t := hMk2 _ _ _
    have hmp_eq : max (|y 0|) (|y 1|) = max (m / 2) (m - t / 2) := by
      rw [hy0, hy1, hTheta_abs ht0, hTheta_abs ht0]
      dsimp only [m]
      rcases le_total (|x 0|) (|x 1|) with h01 | h10
      · rw [max_eq_right h01]
        exact max_eq_right (max_le (le_trans (by linarith) (le_max_left _ _))
          (le_trans (by linarith) (le_max_right _ _)))
      · rw [max_eq_left h10]
        exact max_eq_left (max_le (le_trans (by linarith) (le_max_left _ _))
          (le_trans (by linarith) (le_max_right _ _)))
    have hPyr_and_rec : y ∈ fc1FlatPyrPlusSet ∧
        min (y 2) (2 * (y 2 - max (|y 0|) (|y 1|))) = t := by
      change (0 ≤ y 2 ∧ y 2 ≤ 1 ∧ max (|y 0|) (|y 1|) ≤ y 2) ∧
        min (y 2) (2 * (y 2 - max (|y 0|) (|y 1|))) = t
      rw [hy2, hmp_eq]
      rcases le_total m t with hmt | htm
      · rw [max_eq_right hmt, max_eq_left (by linarith)]
        refine ⟨⟨ht0, ht1, by linarith⟩, min_eq_left (by linarith)⟩
      · rw [max_eq_left htm, max_eq_right (by linarith)]
        refine ⟨⟨hm0, hm1, by linarith⟩, ?_⟩
        rw [min_eq_right (by linarith)]
        ring
    refine ⟨hPyr_and_rec.1, hPyr_and_rec.2, ?_⟩
    apply hR3_ext
    · change pbtcHCP_ThetaInv (y 0) (min (y 2) (2 * (y 2 - max (|y 0|) (|y 1|)))) = x 0
      rw [hPyr_and_rec.2, hy0]
      exact hTheta_left_inv ht0
    · change pbtcHCP_ThetaInv (y 1) (min (y 2) (2 * (y 2 - max (|y 0|) (|y 1|)))) = x 1
      rw [hPyr_and_rec.2, hy1]
      exact hTheta_left_inv ht0
    · change min (y 2) (2 * (y 2 - max (|y 0|) (|y 1|))) = x 2
      exact hPyr_and_rec.2

  have hHCP_bwd : ∀ y ∈ fc1FlatPyrPlusSet,
      fc1PyrToHalfCube y ∈ fc1HalfCubePlusSet ∧
      fc1HalfCubeToPyr (fc1PyrToHalfCube y) = y := by
    intro y ⟨hy2_nn, hy2_le1, hmp_le⟩
    let mp := max (|y 0|) (|y 1|)
    let t := min (y 2) (2 * (y 2 - mp))
    let x := fc1PyrToHalfCube y
    have hmp_nn : 0 ≤ mp := le_trans (abs_nonneg _) (le_max_left _ _)
    have ht0 : 0 ≤ t := le_min hy2_nn (by linarith)
    have ht_le_y2 : t ≤ y 2 := min_le_left _ _
    have ht1 : t ≤ 1 := le_trans ht_le_y2 hy2_le1
    have hx0 : x 0 = pbtcHCP_ThetaInv (y 0) t := hMk0 _ _ _
    have hx1 : x 1 = pbtcHCP_ThetaInv (y 1) t := hMk1 _ _ _
    have hx2 : x 2 = t := hMk2 _ _ _
    have hm_eq : max (|x 0|) (|x 1|) = min (2 * mp) (mp + t / 2) := by
      rw [hx0, hx1, hThetaInv_abs ht0, hThetaInv_abs ht0]
      dsimp only [mp]
      rcases le_total (|y 0|) (|y 1|) with h01 | h10
      · rw [max_eq_right h01]
        exact max_eq_right (le_min (le_trans (min_le_left _ _) (by linarith))
          (le_trans (min_le_right _ _) (by linarith)))
      · rw [max_eq_left h10]
        exact max_eq_left (le_min (le_trans (min_le_left _ _) (by linarith))
          (le_trans (min_le_right _ _) (by linarith)))
    have hm_and_max : max (|x 0|) (|x 1|) ≤ 1 ∧ max (max (|x 0|) (|x 1|)) t = y 2 := by
      rw [hm_eq]
      rcases le_total (2 * mp) (y 2) with h2mp | h2mp
      · have ht_eq : t = y 2 := min_eq_left (by linarith)
        rw [ht_eq, min_eq_left (by linarith)]
        exact ⟨by linarith, max_eq_right h2mp⟩
      · have ht_eq : t = 2 * (y 2 - mp) := min_eq_right (by linarith)
        rw [ht_eq]
        have hsum : mp + 2 * (y 2 - mp) / 2 = y 2 := by ring
        rw [hsum, min_eq_right h2mp]
        exact ⟨hy2_le1, max_eq_left (by linarith)⟩
    refine ⟨⟨(hCube_iff x).mpr ⟨le_trans (le_max_left _ _) hm_and_max.1,
      le_trans (le_max_right _ _) hm_and_max.1,
      by rw [hx2, abs_of_nonneg ht0]; exact ht1⟩, by rw [hx2]; exact ht0⟩, ?_⟩
    change fc1HalfCubeToPyr x = y
    apply hR3_ext
    · dsimp only [fc1HalfCubeToPyr]; rw [hMk0, hx2, hx0]; exact hTheta_right_inv ht0
    · dsimp only [fc1HalfCubeToPyr]; rw [hMk1, hx2, hx1]; exact hTheta_right_inv ht0
    · dsimp only [fc1HalfCubeToPyr]; rw [hMk2, hx2]; exact hm_and_max.2

  
  let evalRow : (ℝ × ℝ × ℝ × ℝ) → R3 → ℝ :=
    fun c u => c.1 * u 0 + c.2.1 * u 1 + c.2.2.1 * u 2 + c.2.2.2
  let evalRowLin : (ℝ × ℝ × ℝ × ℝ) → R3 → ℝ :=
    fun c v => c.1 * v 0 + c.2.1 * v 1 + c.2.2.1 * v 2
  let mkAffR3 : (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ) → (R3 →ᵃ[ℝ] R3) :=
    fun c₀ c₁ c₂ =>
      { toFun := fun u => BraidClosure.mkR3 (evalRow c₀ u) (evalRow c₁ u) (evalRow c₂ u)
        linear :=
          { toFun := fun v => BraidClosure.mkR3 (evalRowLin c₀ v) (evalRowLin c₁ v) (evalRowLin c₂ v)
            map_add' := fun x y => by
              ext i; fin_cases i <;>
                simp [BraidClosure.mkR3, evalRowLin, PiLp.add_apply] <;> ring
            map_smul' := fun r x => by
              ext i; fin_cases i <;>
                simp [BraidClosure.mkR3, evalRowLin, PiLp.smul_apply, smul_eq_mul] <;> ring }
        map_vadd' := fun p v => by
          ext i; fin_cases i <;>
            simp [BraidClosure.mkR3, evalRow, evalRowLin, vadd_eq_add, PiLp.add_apply] <;> ring }

  constructor
  · 
    intro σ hσ
    have hFwd_all : ∀ u : R3, u ∈ closedCube3 1 → 1 / 2 ≤ σ * u 2 →
        mheCapUnfold σ u ∈ mheCapPyrSet ∧
        mheCapUnfoldInv σ (mheCapUnfold σ u) = u ∧
        ((mheCapUnfold σ u) 2 = 0 ↔ max (|u 0|) (|u 1|) = 1 ∨ σ * u 2 = 1 / 2) := by
      intro u hu_cube hu_half
      obtain ⟨ht0, ht1⟩ := hσ_t_bounds hσ u hu_cube hu_half
      let x := BraidClosure.mkR3 (u 0) (u 1) (2 * (1 - σ * u 2))
      have hx_mem : x ∈ fc1HalfCubePlusSet := by
        refine ⟨(hCube_iff x).mpr ⟨?_, ?_, ?_⟩, ?_⟩
        · rw [hMk0]; exact hu_cube 0
        · rw [hMk1]; exact hu_cube 1
        · rw [hMk2, abs_of_nonneg ht0]; exact ht1
        · rw [hMk2]; exact ht0
      obtain ⟨⟨hy2_nn, hy2_le1, hmp_le⟩, _, hy_inv⟩ := hHCP_fwd x hx_mem
      let y := fc1HalfCubeToPyr x
      let z := mheCapUnfold σ u
      have hz0 : z 0 = y 0 := hMk0 _ _ _
      have hz1 : z 1 = y 1 := hMk1 _ _ _
      have hz2 : z 2 = 1 - y 2 := hMk2 _ _ _
      have hz_pyr : z ∈ mheCapPyrSet := by
        change 0 ≤ z 2 ∧ z 2 ≤ 1 ∧ max (|z 0|) (|z 1|) ≤ 1 - z 2
        rw [hz0, hz1, hz2]
        exact ⟨by linarith, by linarith, by linarith⟩
      have hmk_zy : BraidClosure.mkR3 (z 0) (z 1) (1 - z 2) = y := by
        apply hR3_ext
        · rw [hMk0, hz0]
        · rw [hMk1, hz1]
        · rw [hMk2, hz2]; ring
      have hLeftInv : mheCapUnfoldInv σ z = u := by
        dsimp only [mheCapUnfoldInv]
        rw [hmk_zy, hy_inv]
        apply hR3_ext
        · rw [hMk0, hMk0]
        · rw [hMk1, hMk1]
        · rw [hMk2, hMk2]
          calc σ * (1 - 2 * (1 - σ * u 2) / 2)
              = (σ * σ) * u 2 := by ring
            _ = u 2 := by rw [hσ_sq hσ, one_mul]
      have hBdry_iff : z 2 = 0 ↔ max (|u 0|) (|u 1|) = 1 ∨ σ * u 2 = 1 / 2 := by
        have hy2_val : y 2 = max (max (|u 0|) (|u 1|)) (2 * (1 - σ * u 2)) := by
          dsimp only [y, fc1HalfCubeToPyr]
          rw [hMk2, hMk0, hMk1, hMk2]
        rw [hz2, hy2_val]
        have hA_le : max (|u 0|) (|u 1|) ≤ 1 := max_le (hu_cube 0) (hu_cube 1)
        constructor
        · intro h0
          have hmax1 : max (max (|u 0|) (|u 1|)) (2 * (1 - σ * u 2)) = 1 := by linarith
          rcases le_total (max (|u 0|) (|u 1|)) (2 * (1 - σ * u 2)) with hle | hge
          · rw [max_eq_right hle] at hmax1
            exact Or.inr (by linarith)
          · rw [max_eq_left hge] at hmax1
            exact Or.inl hmax1
        · rintro (hA1 | hB1)
          · have hmax1 : max (max (|u 0|) (|u 1|)) (2 * (1 - σ * u 2)) = 1 := by
              rw [hA1, max_eq_left ht1]
            linarith
          · have hB_eq : 2 * (1 - σ * u 2) = 1 := by linarith
            have hmax1 : max (max (|u 0|) (|u 1|)) (2 * (1 - σ * u 2)) = 1 := by
              rw [hB_eq, max_eq_right hA_le]
            linarith
      exact ⟨hz_pyr, hLeftInv, hBdry_iff⟩

    have hBwd_all : ∀ z ∈ mheCapPyrSet,
        (mheCapUnfoldInv σ z ∈ closedCube3 1 ∧ 1 / 2 ≤ σ * (mheCapUnfoldInv σ z) 2) ∧
        mheCapUnfold σ (mheCapUnfoldInv σ z) = z := by
      intro z ⟨hz2_nn, hz2_le1, hz_mp⟩
      let y := BraidClosure.mkR3 (z 0) (z 1) (1 - z 2)
      have hy_mem : y ∈ fc1FlatPyrPlusSet := by
        change 0 ≤ y 2 ∧ y 2 ≤ 1 ∧ max (|y 0|) (|y 1|) ≤ y 2
        rw [hMk0, hMk1, hMk2]
        exact ⟨by linarith, by linarith, hz_mp⟩
      obtain ⟨⟨hx_cube, hx2_nn⟩, hx_inv⟩ := hHCP_bwd y hy_mem
      let x := fc1PyrToHalfCube y
      have hx2_le1 : x 2 ≤ 1 := (abs_le.mp (hx_cube 2)).2
      let u := mheCapUnfoldInv σ z
      have hu0 : u 0 = x 0 := hMk0 _ _ _
      have hu1 : u 1 = x 1 := hMk1 _ _ _
      have hu2 : u 2 = σ * (1 - x 2 / 2) := hMk2 _ _ _
      have hσu2 : σ * u 2 = 1 - x 2 / 2 := by
        rw [hu2]
        calc σ * (σ * (1 - x 2 / 2))
            = (σ * σ) * (1 - x 2 / 2) := by ring
          _ = 1 - x 2 / 2 := by rw [hσ_sq hσ, one_mul]
      have hu_cube : u ∈ closedCube3 1 := by
        refine (hCube_iff u).mpr ⟨?_, ?_, ?_⟩
        · rw [hu0]; exact hx_cube 0
        · rw [hu1]; exact hx_cube 1
        · rw [← hσ_abs hσ (u 2), hσu2]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hmk_ux : BraidClosure.mkR3 (u 0) (u 1) (2 * (1 - σ * u 2)) = x := by
        apply hR3_ext
        · rw [hMk0, hu0]
        · rw [hMk1, hu1]
        · rw [hMk2, hσu2]; ring
      have hRightInv : mheCapUnfold σ u = z := by
        dsimp only [mheCapUnfold]
        rw [hmk_ux, hx_inv]
        apply hR3_ext
        · rw [hMk0, hMk0]
        · rw [hMk1, hMk1]
        · rw [hMk2, hMk2]; ring
      exact ⟨⟨hu_cube, by linarith⟩, hRightInv⟩

    refine ⟨fun u hu => (hFwd_all u hu.1 hu.2).1,
      fun z hz => (hBwd_all z hz).1,
      fun u hu1 hu2 => ⟨(hFwd_all u hu1 hu2).2.1, (hFwd_all u hu1 hu2).2.2⟩,
      fun z hz => (hBwd_all z hz).2,
      ?_⟩
    
    intro u₀ hu₀_cube hu₀_lo hu₀_hi z hz_norm hz2_nn
    obtain ⟨ht0, ht1⟩ := hσ_t_bounds hσ u₀ hu₀_cube hu₀_lo
    let x₀ := BraidClosure.mkR3 (u₀ 0) (u₀ 1) (2 * (1 - σ * u₀ 2))
    have hx₀_mem : x₀ ∈ fc1HalfCubePlusSet := by
      refine ⟨(hCube_iff x₀).mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [hMk0]; exact hu₀_cube 0
      · rw [hMk1]; exact hu₀_cube 1
      · rw [hMk2, abs_of_nonneg ht0]; exact ht1
      · rw [hMk2]; exact ht0
    obtain ⟨_, hrec₀, _⟩ := hHCP_fwd x₀ hx₀_mem
    let y₀ := fc1HalfCubeToPyr x₀
    let z₀ := mheCapUnfold σ u₀
    have hx₀2_ge : 3 / 4 ≤ x₀ 2 := by
      rw [hMk2]; linarith
    have hmin_ge : 3 / 4 ≤ min (y₀ 2) (2 * (y₀ 2 - max (|y₀ 0|) (|y₀ 1|))) := by
      rwa [hrec₀]
    have hy₀2_ge : 3 / 4 ≤ y₀ 2 := le_trans hmin_ge (min_le_left _ _)
    have hy₀_gap : 3 / 8 ≤ y₀ 2 - max (|y₀ 0|) (|y₀ 1|) := by
      have h2 := le_trans hmin_ge (min_le_right _ _)
      linarith
    have hd0 : |z 0 - y₀ 0| < 1 / 16 := by
      have hc := lt_of_le_of_lt (hCoord_le_norm (z - z₀) 0) hz_norm
      rw [hSub_apply] at hc
      simpa only [z₀, mheCapUnfold, hMk0] using hc
    have hd1 : |z 1 - y₀ 1| < 1 / 16 := by
      have hc := lt_of_le_of_lt (hCoord_le_norm (z - z₀) 1) hz_norm
      rw [hSub_apply] at hc
      simpa only [z₀, mheCapUnfold, hMk1] using hc
    have hd2 : |z 2 - (1 - y₀ 2)| < 1 / 16 := by
      have hc := lt_of_le_of_lt (hCoord_le_norm (z - z₀) 2) hz_norm
      rw [hSub_apply] at hc
      simpa only [z₀, mheCapUnfold, hMk2] using hc
    have hz0_le : |z 0| ≤ max (|y₀ 0|) (|y₀ 1|) + 1 / 16 := by
      have h1 := abs_sub_abs_le_abs_sub (z 0) (y₀ 0)
      have h2 : |y₀ 0| ≤ max (|y₀ 0|) (|y₀ 1|) := le_max_left _ _
      linarith
    have hz1_le : |z 1| ≤ max (|y₀ 0|) (|y₀ 1|) + 1 / 16 := by
      have h1 := abs_sub_abs_le_abs_sub (z 1) (y₀ 1)
      have h2 : |y₀ 1| ≤ max (|y₀ 0|) (|y₀ 1|) := le_max_right _ _
      linarith
    have hz_mp_le : max (|z 0|) (|z 1|) ≤ max (|y₀ 0|) (|y₀ 1|) + 1 / 16 :=
      max_le hz0_le hz1_le
    have hz2_hi : z 2 - (1 - y₀ 2) < 1 / 16 :=
      lt_of_le_of_lt (le_abs_self _) hd2
    have h1mz2_gt : 11 / 16 < 1 - z 2 := by linarith
    have hgap_z : 1 / 4 < (1 - z 2) - max (|z 0|) (|z 1|) := by linarith
    have hz_pyr : z ∈ mheCapPyrSet :=
      ⟨hz2_nn, by linarith, by linarith⟩
    refine ⟨hz_pyr, ?_⟩
    let y := BraidClosure.mkR3 (z 0) (z 1) (1 - z 2)
    let x₂ := min (y 2) (2 * (y 2 - max (|y 0|) (|y 1|)))
    have hx₂_ge : 1 / 2 ≤ x₂ := by
      dsimp only [x₂, y]
      rw [hMk0, hMk1, hMk2]
      exact le_min (by linarith) (by linarith)
    change σ * (mheCapUnfoldInv σ z) 2 ≤ 3 / 4
    dsimp only [mheCapUnfoldInv]
    rw [hMk2]
    have hσ_inv2 : σ * (σ * (1 - (fc1PyrToHalfCube y) 2 / 2)) = 1 - x₂ / 2 := by
      have hx2_eq : (fc1PyrToHalfCube y) 2 = x₂ := hMk2 _ _ _
      rw [hx2_eq]
      calc σ * (σ * (1 - x₂ / 2))
          = (σ * σ) * (1 - x₂ / 2) := by ring
        _ = 1 - x₂ / 2 := by rw [hσ_sq hσ, one_mul]
    linarith [hσ_inv2]

  · 
    intro σ S hσ hS_cube hS_half hPlanes
    simp only [mheCapSeamPlanes, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, hInner] at hPlanes
    rcases hPlanes with ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩
    let t_fn : R3 → ℝ := fun u => 2 * (1 - σ * u 2)
    have ht_S : ∀ u ∈ S, 0 ≤ t_fn u :=
      fun u hu => (hσ_t_bounds hσ u (hS_cube hu) (hS_half u hu)).1

    have hc₀_ex : ∃ c₀ : ℝ × ℝ × ℝ × ℝ,
        ∀ u ∈ S, pbtcHCP_Theta (u 0) (t_fn u) = evalRow c₀ u := by
      rcases hp5 with h5_le | h5_ge
      · refine ⟨(1, 0, -σ, 1), fun u hu => ?_⟩
        rw [hTheta_neg (ht_S u hu) (by dsimp [t_fn]; linarith [h5_le u hu])]
        dsimp [evalRow, t_fn]; ring
      · rcases hp4 with h4_le | h4_ge
        · refine ⟨(1 / 2, 0, 0, 0), fun u hu => ?_⟩
          rw [hTheta_mid (by dsimp [t_fn]; linarith [h5_ge u hu])
            (by dsimp [t_fn]; linarith [h4_le u hu])]
          dsimp [evalRow]; ring
        · refine ⟨(1, 0, σ, -1), fun u hu => ?_⟩
          rw [hTheta_pos (ht_S u hu) (by dsimp [t_fn]; linarith [h4_ge u hu])]
          dsimp [evalRow, t_fn]; ring

    have hc₁_ex : ∃ c₁ : ℝ × ℝ × ℝ × ℝ,
        ∀ u ∈ S, pbtcHCP_Theta (u 1) (t_fn u) = evalRow c₁ u := by
      rcases hp7 with h7_le | h7_ge
      · refine ⟨(0, 1, -σ, 1), fun u hu => ?_⟩
        rw [hTheta_neg (ht_S u hu) (by dsimp [t_fn]; linarith [h7_le u hu])]
        dsimp [evalRow, t_fn]; ring
      · rcases hp6 with h6_le | h6_ge
        · refine ⟨(0, 1 / 2, 0, 0), fun u hu => ?_⟩
          rw [hTheta_mid (by dsimp [t_fn]; linarith [h7_ge u hu])
            (by dsimp [t_fn]; linarith [h6_le u hu])]
          dsimp [evalRow]; ring
        · refine ⟨(0, 1, σ, -1), fun u hu => ?_⟩
          rw [hTheta_pos (ht_S u hu) (by dsimp [t_fn]; linarith [h6_ge u hu])]
          dsimp [evalRow, t_fn]; ring

    have hAbs0_ex : ∃ ε₀ : ℝ, (ε₀ = 1 ∨ ε₀ = -1) ∧
        (∀ u ∈ S, |u 0| = ε₀ * u 0) ∧
        ((∀ u ∈ S, ε₀ * u 0 ≤ t_fn u) ∨ (∀ u ∈ S, t_fn u ≤ ε₀ * u 0)) := by
      rcases hp0 with h0_le | h0_ge
      · refine ⟨-1, Or.inr rfl, fun u hu => ?_, ?_⟩
        · rw [abs_of_nonpos (by linarith [h0_le u hu])]; ring
        · rcases hp5 with h5_le | h5_ge
          · exact Or.inr (fun u hu => by dsimp [t_fn]; linarith [h5_le u hu])
          · exact Or.inl (fun u hu => by dsimp [t_fn]; linarith [h5_ge u hu])
      · refine ⟨1, Or.inl rfl, fun u hu => ?_, ?_⟩
        · rw [abs_of_nonneg (by linarith [h0_ge u hu])]; ring
        · rcases hp4 with h4_le | h4_ge
          · exact Or.inl (fun u hu => by dsimp [t_fn]; linarith [h4_le u hu])
          · exact Or.inr (fun u hu => by dsimp [t_fn]; linarith [h4_ge u hu])

    have hAbs1_ex : ∃ ε₁ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) ∧
        (∀ u ∈ S, |u 1| = ε₁ * u 1) ∧
        ((∀ u ∈ S, ε₁ * u 1 ≤ t_fn u) ∨ (∀ u ∈ S, t_fn u ≤ ε₁ * u 1)) := by
      rcases hp1 with h1_le | h1_ge
      · refine ⟨-1, Or.inr rfl, fun u hu => ?_, ?_⟩
        · rw [abs_of_nonpos (by linarith [h1_le u hu])]; ring
        · rcases hp7 with h7_le | h7_ge
          · exact Or.inr (fun u hu => by dsimp [t_fn]; linarith [h7_le u hu])
          · exact Or.inl (fun u hu => by dsimp [t_fn]; linarith [h7_ge u hu])
      · refine ⟨1, Or.inl rfl, fun u hu => ?_, ?_⟩
        · rw [abs_of_nonneg (by linarith [h1_ge u hu])]; ring
        · rcases hp6 with h6_le | h6_ge
          · exact Or.inl (fun u hu => by dsimp [t_fn]; linarith [h6_le u hu])
          · exact Or.inr (fun u hu => by dsimp [t_fn]; linarith [h6_ge u hu])

    obtain ⟨c₀, hc₀⟩ := hc₀_ex
    obtain ⟨c₁, hc₁⟩ := hc₁_ex
    obtain ⟨ε₀, hε₀, hAbs0, hCmp0⟩ := hAbs0_ex
    obtain ⟨ε₁, hε₁, hAbs1, hCmp1⟩ := hAbs1_ex

    have hMax01 : (∀ u ∈ S, ε₀ * u 0 ≤ ε₁ * u 1) ∨ (∀ u ∈ S, ε₁ * u 1 ≤ ε₀ * u 0) := by
      rcases hε₀ with rfl | rfl <;> rcases hε₁ with rfl | rfl
      · rcases hp2 with h2_le | h2_ge
        · exact Or.inl (fun u hu => by linarith [h2_le u hu])
        · exact Or.inr (fun u hu => by linarith [h2_ge u hu])
      · rcases hp3 with h3_le | h3_ge
        · exact Or.inl (fun u hu => by linarith [h3_le u hu])
        · exact Or.inr (fun u hu => by linarith [h3_ge u hu])
      · rcases hp3 with h3_le | h3_ge
        · exact Or.inr (fun u hu => by linarith [h3_le u hu])
        · exact Or.inl (fun u hu => by linarith [h3_ge u hu])
      · rcases hp2 with h2_le | h2_ge
        · exact Or.inr (fun u hu => by linarith [h2_le u hu])
        · exact Or.inl (fun u hu => by linarith [h2_ge u hu])

    have hc₂_ex : ∃ c₂ : ℝ × ℝ × ℝ × ℝ,
        ∀ u ∈ S, 1 - max (max (|u 0|) (|u 1|)) (t_fn u) = evalRow c₂ u := by
      rcases hMax01 with h01 | h10
      · rcases hCmp1 with h1t | ht1
        · refine ⟨(0, 0, 2 * σ, -1), fun u hu => ?_⟩
          rw [hAbs0 u hu, hAbs1 u hu, max_eq_right (h01 u hu), max_eq_right (h1t u hu)]
          dsimp [evalRow, t_fn]; ring
        · refine ⟨(0, -ε₁, 0, 1), fun u hu => ?_⟩
          rw [hAbs0 u hu, hAbs1 u hu, max_eq_right (h01 u hu), max_eq_left (ht1 u hu)]
          dsimp [evalRow]; ring
      · rcases hCmp0 with h0t | ht0
        · refine ⟨(0, 0, 2 * σ, -1), fun u hu => ?_⟩
          rw [hAbs0 u hu, hAbs1 u hu, max_eq_left (h10 u hu), max_eq_right (h0t u hu)]
          dsimp [evalRow, t_fn]; ring
        · refine ⟨(-ε₀, 0, 0, 1), fun u hu => ?_⟩
          rw [hAbs0 u hu, hAbs1 u hu, max_eq_left (h10 u hu), max_eq_left (ht0 u hu)]
          dsimp [evalRow]; ring

    obtain ⟨c₂, hc₂⟩ := hc₂_ex
    refine ⟨mkAffR3 c₀ c₁ c₂, fun u hu => ?_⟩
    apply hR3_ext
    · dsimp only [mheCapUnfold, fc1HalfCubeToPyr, mkAffR3, AffineMap.coe_mk]
      rw [hMk0, hMk0, hMk0, hMk2, hMk0]
      exact hc₀ u hu
    · dsimp only [mheCapUnfold, fc1HalfCubeToPyr, mkAffR3, AffineMap.coe_mk]
      rw [hMk1, hMk1, hMk1, hMk2, hMk1]
      exact hc₁ u hu
    · dsimp only [mheCapUnfold, fc1HalfCubeToPyr, mkAffR3, AffineMap.coe_mk]
      rw [hMk2, hMk2, hMk0, hMk1, hMk2, hMk2]
      exact hc₂ u hu


theorem mhe_handle_single_tet_and_aligned_cells : (∀ (X : Set R3) (cells : List PolyCell3) (planes : List (R3 × ℝ)),
      IsPolyCellPartition X cells →
      ∃ cells' : List PolyCell3,
        IsPolyCellPartition X cells' ∧
        (∀ Q ∈ cells', ∃ H ∈ cells, polyCellSet Q ⊆ polyCellSet H) ∧
        (∀ Q ∈ cells', ∀ p ∈ planes,
          (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x))) →
    (∀ (σ : ℝ) (S : Set R3),
      (σ = 1 ∨ σ = -1) →
      S ⊆ closedCube3 1 →
      (∀ u ∈ S, 1 / 2 ≤ σ * u 2) →
      (∀ p ∈ mheCapSeamPlanes σ,
        (∀ u ∈ S, inner ℝ p.1 u ≤ p.2) ∨ (∀ u ∈ S, p.2 ≤ inner ℝ p.1 u)) →
      ∃ B_S : R3 →ᵃ[ℝ] R3, Set.EqOn (mheCapUnfold σ) B_S S) →
    ∀ (M₂_ext : ZHCombMan3)
      (E_Δ : R3 → (Fin M₂_ext.n → ℝ)),
      (∀ t ∈ M₂_ext.tets, (zhTetFinset t).card = 4) →
      IsZHChartPAOn (closedCube3 1) E_Δ →
      Set.InjOn E_Δ (closedCube3 1) →
      E_Δ '' closedCube3 1 ⊆ M₂_ext.carrier →
      ∃ cells_E' : List PolyCell3,
        IsPolyCellPartition (closedCube3 1) cells_E' ∧
        (∀ H ∈ cells_E',
          (∀ c ∈ ([-(1 / 2 : ℝ), 1 / 2] : List ℝ), ∀ j : Fin 2,
            (∀ u ∈ polyCellSet H, u j.castSucc ≤ c) ∨ (∀ u ∈ polyCellSet H, c ≤ u j.castSucc)) ∧
          (∀ c ∈ ([-(3 / 4 : ℝ), -(5 / 8), -(1 / 2), 1 / 2, 5 / 8, 3 / 4] : List ℝ),
            (∀ u ∈ polyCellSet H, u 2 ≤ c) ∨ (∀ u ∈ polyCellSet H, c ≤ u 2)) ∧
          (∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (∀ u ∈ polyCellSet H, 1 / 2 ≤ σ * u 2) →
            ∃ B_H : R3 →ᵃ[ℝ] R3, Set.EqOn (mheCapUnfold σ) B_H (polyCellSet H)) ∧
          ∃ (t_H : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n)
            (M_H M_H_inv : R3 →ᵃ[ℝ] R3),
            t_H ∈ M₂_ext.tets ∧
            (∀ x : R3, M_H_inv (M_H x) = x) ∧
            (∀ y : R3, M_H (M_H_inv y) = y) ∧
            M_H '' polyCellSet H ⊆ stdTetSet3 ∧
            (∀ u ∈ polyCellSet H, E_Δ u = zhStdTetEmbed M₂_ext.n t_H (M_H u))) :=
by
  intro hRefiner hConeAff M₂_ext E_Δ hCard4 hPA hInj hSub
  obtain ⟨_hCont_E, cells_E, hPart_E, hAff_E⟩ := hPA
  have hInner_mkR3 : ∀ (c₀ c₁ c₂ : ℝ) (u : R3),
      inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) u = c₀ * u 0 + c₁ * u 1 + c₂ * u 2 := by
    intro c₀ c₁ c₂ u
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  have hCoord_mkR3 : ∀ (c₀ c₁ c₂ : ℝ),
      (BraidClosure.mkR3 c₀ c₁ c₂) 0 = c₀ ∧
      (BraidClosure.mkR3 c₀ c₁ c₂) 1 = c₁ ∧
      (BraidClosure.mkR3 c₀ c₁ c₂) 2 = c₂ := by
    intro c₀ c₁ c₂
    simp [BraidClosure.mkR3]
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  let horizCuts : List ℝ := [-(1 / 2 : ℝ), 1 / 2]
  let vertCuts : List ℝ := [-(3 / 4 : ℝ), -(5 / 8), -(1 / 2), 1 / 2, 5 / 8, 3 / 4]
  let horizPlanes : List (R3 × ℝ) :=
    horizCuts.map (fun c => (e₀, c)) ++ horizCuts.map (fun c => (e₁, c))
  let vertPlanes : List (R3 × ℝ) :=
    vertCuts.map (fun c => (e₂, c))
  let planes_all : List (R3 × ℝ) :=
    horizPlanes ++ vertPlanes ++ mheCapSeamPlanes 1 ++ mheCapSeamPlanes (-1)
  obtain ⟨cells_E', hPart_E', hSub_orig, hSign_all⟩ :=
    hRefiner (closedCube3 1) cells_E planes_all hPart_E
  refine ⟨cells_E', hPart_E', fun H hH => ?_⟩
  have hSub_cube : polyCellSet H ⊆ closedCube3 1 := by
    intro u hu
    rw [hPart_E'.2.2]
    exact ⟨H, hH, hu⟩
  have hHoriz : ∀ c ∈ horizCuts, ∀ j : Fin 2,
      (∀ u ∈ polyCellSet H, u j.castSucc ≤ c) ∨ (∀ u ∈ polyCellSet H, c ≤ u j.castSucc) := by
    intro c hc j
    fin_cases j
    · have hp : (e₀, c) ∈ planes_all :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_map_of_mem hc))))
      rcases hSign_all H hH (e₀, c) hp with hle | hge
      · left
        intro u hu
        have h1 := hle u hu
        rw [hInner_mkR3] at h1
        change u 0 ≤ c
        linarith
      · right
        intro u hu
        have h1 := hge u hu
        rw [hInner_mkR3] at h1
        change c ≤ u 0
        linarith
    · have hp : (e₁, c) ∈ planes_all :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map_of_mem hc))))
      rcases hSign_all H hH (e₁, c) hp with hle | hge
      · left
        intro u hu
        have h1 := hle u hu
        rw [hInner_mkR3] at h1
        change u 1 ≤ c
        linarith
      · right
        intro u hu
        have h1 := hge u hu
        rw [hInner_mkR3] at h1
        change c ≤ u 1
        linarith
  have hVert : ∀ c ∈ vertCuts,
      (∀ u ∈ polyCellSet H, u 2 ≤ c) ∨ (∀ u ∈ polyCellSet H, c ≤ u 2) := by
    intro c hc
    have hp : (e₂, c) ∈ planes_all :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem hc)))
    rcases hSign_all H hH (e₂, c) hp with hle | hge
    · left
      intro u hu
      have h1 := hle u hu
      rw [hInner_mkR3] at h1
      linarith
    · right
      intro u hu
      have h1 := hge u hu
      rw [hInner_mkR3] at h1
      linarith
  have hCap : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (∀ u ∈ polyCellSet H, 1 / 2 ≤ σ * u 2) →
      ∃ B_H : R3 →ᵃ[ℝ] R3, Set.EqOn (mheCapUnfold σ) B_H (polyCellSet H) := by
    intro σ hσ hHalf
    refine hConeAff σ (polyCellSet H) hσ hSub_cube hHalf ?_
    intro p hp
    have hp_all : p ∈ planes_all := by
      rcases hσ with rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_right _ hp)
      · exact List.mem_append_right _ hp
    exact hSign_all H hH p hp_all
  obtain ⟨H₀, hH₀_mem, hSub_H₀⟩ := hSub_orig H hH
  obtain ⟨A_H, hEq_H₀⟩ := hAff_E H₀ hH₀_mem
  have hEq_A : ∀ u ∈ polyCellSet H, E_Δ u = A_H u :=
    fun u hu => hEq_H₀ (hSub_H₀ hu)
  have hA_decomp : ∀ x : R3, A_H x = A_H.linear x + A_H 0 :=
    congrFun (AffineMap.decomp A_H)
  have hAH_carrier : ∀ u ∈ polyCellSet H, A_H u ∈ M₂_ext.carrier := by
    intro u hu
    rw [← hEq_A u hu]
    exact hSub (Set.mem_image_of_mem E_Δ (hSub_cube hu))
  obtain ⟨u_star, hu_star_int⟩ := hPart_E'.1 H hH
  have hu_star_H : u_star ∈ polyCellSet H := interior_subset hu_star_int
  obtain ⟨ρ, hρ_pos, hBall_int⟩ := Metric.isOpen_iff.mp isOpen_interior u_star hu_star_int
  have hBall_H : Metric.ball u_star ρ ⊆ polyCellSet H :=
    Set.Subset.trans hBall_int interior_subset
  obtain ⟨t_H, ht_H, hu_star_tet⟩ := hAH_carrier u_star hu_star_H
  have hAH_tet : ∀ u ∈ polyCellSet H, A_H u ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t_H) := by
    intro u hu
    obtain ⟨_t_u, _, hu_nonneg, hu_sum, _⟩ := hAH_carrier u hu
    refine ⟨hu_nonneg, hu_sum, fun i hi => ?_⟩
    have h_zero_star : A_H u_star i = 0 := hu_star_tet.2.2 i hi
    have h_nonneg_u : 0 ≤ A_H u i := hu_nonneg i
    let d : ℝ := ‖u - u_star‖
    have hd_nonneg : 0 ≤ d := norm_nonneg _
    have hden_pos : 0 < 2 * (d + 1) := by linarith
    let ε : ℝ := ρ / (2 * (d + 1))
    have hε_pos : 0 < ε := div_pos hρ_pos hden_pos
    let u' : R3 := u_star - ε • (u - u_star)
    have hu'_ball : u' ∈ Metric.ball u_star ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : u' - u_star = -(ε • (u - u_star)) := sub_sub_cancel_left u_star _
      rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      change ε * d < ρ
      dsimp only [ε]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      nlinarith
    have hu'_H : u' ∈ polyCellSet H := hBall_H hu'_ball
    obtain ⟨_, _, hu'_nonneg, _, _⟩ := hAH_carrier u' hu'_H
    have hu'_i_nonneg : 0 ≤ A_H u' i := hu'_nonneg i
    have hA_u' : A_H u' i = (1 + ε) * A_H u_star i - ε * A_H u i := by
      dsimp only [u']
      rw [hA_decomp (u_star - ε • (u - u_star)), hA_decomp u_star, hA_decomp u]
      simp only [map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h_zero_star] at hA_u'
    nlinarith
  let v₀ : Fin M₂_ext.n := t_H.1
  let v₁ : Fin M₂_ext.n := t_H.2.1
  let v₂ : Fin M₂_ext.n := t_H.2.2.1
  let v₃ : Fin M₂_ext.n := t_H.2.2.2
  have h4 : ({v₀, v₁, v₂, v₃} : Finset (Fin M₂_ext.n)).card = 4 := hCard4 t_H ht_H
  have h_card_le_3 : ∀ a b c : Fin M₂_ext.n, ({a, b, c} : Finset (Fin M₂_ext.n)).card ≤ 3 := by
    intro a b c
    calc ({a, b, c} : Finset (Fin M₂_ext.n)).card
        ≤ ({b, c} : Finset (Fin M₂_ext.n)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin M₂_ext.n)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by rw [Finset.card_singleton]
  have hv01 : v₀ ≠ v₁ := by
    intro heq
    have hle : ({v₀, v₁, v₂, v₃} : Finset (Fin M₂_ext.n)).card ≤
        ({v₁, v₂, v₃} : Finset (Fin M₂_ext.n)).card :=
      Finset.card_le_card (by intro x; simp [heq])
    linarith [h_card_le_3 v₁ v₂ v₃]
  have hv02 : v₀ ≠ v₂ := by
    intro heq
    have hle : ({v₀, v₁, v₂, v₃} : Finset (Fin M₂_ext.n)).card ≤
        ({v₂, v₁, v₃} : Finset (Fin M₂_ext.n)).card :=
      Finset.card_le_card (by intro x; simp [heq]; tauto)
    linarith [h_card_le_3 v₂ v₁ v₃]
  have hv03 : v₀ ≠ v₃ := by
    intro heq
    have hle : ({v₀, v₁, v₂, v₃} : Finset (Fin M₂_ext.n)).card ≤
        ({v₃, v₁, v₂} : Finset (Fin M₂_ext.n)).card :=
      Finset.card_le_card (by intro x; simp [heq]; tauto)
    linarith [h_card_le_3 v₃ v₁ v₂]
  have hv12 : v₁ ≠ v₂ := by
    intro heq
    have hle : ({v₀, v₁, v₂, v₃} : Finset (Fin M₂_ext.n)).card ≤
        ({v₀, v₂, v₃} : Finset (Fin M₂_ext.n)).card :=
      Finset.card_le_card (by intro x; simp [heq])
    linarith [h_card_le_3 v₀ v₂ v₃]
  have hv13 : v₁ ≠ v₃ := by
    intro heq
    have hle : ({v₀, v₁, v₂, v₃} : Finset (Fin M₂_ext.n)).card ≤
        ({v₀, v₃, v₂} : Finset (Fin M₂_ext.n)).card :=
      Finset.card_le_card (by intro x; simp [heq]; tauto)
    linarith [h_card_le_3 v₀ v₃ v₂]
  have hv23 : v₂ ≠ v₃ := by
    intro heq
    have hle : ({v₀, v₁, v₂, v₃} : Finset (Fin M₂_ext.n)).card ≤
        ({v₀, v₁, v₃} : Finset (Fin M₂_ext.n)).card :=
      Finset.card_le_card (by intro x; simp [heq])
    linarith [h_card_le_3 v₀ v₁ v₃]
  have hv0_not : v₀ ∉ ({v₁, v₂, v₃} : Finset (Fin M₂_ext.n)) := by
    simp [hv01, hv02, hv03]
  have hv1_not : v₁ ∉ ({v₂, v₃} : Finset (Fin M₂_ext.n)) := by
    simp [hv12, hv13]
  have hv2_not : v₂ ∉ ({v₃} : Finset (Fin M₂_ext.n)) := by
    simp [hv23]
  have hTetSum : ∀ w ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t_H),
      w v₀ + w v₁ + w v₂ + w v₃ = 1 := by
    intro w hw
    have hsub : ∑ i ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin M₂_ext.n)), w i = ∑ i : Fin M₂_ext.n, w i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
    rw [Finset.sum_insert hv0_not, Finset.sum_insert hv1_not, Finset.sum_insert hv2_not,
      Finset.sum_singleton, hw.2.1] at hsub
    linarith
  let M_H : R3 →ᵃ[ℝ] R3 := (mheTetReadout t_H).toAffineMap.comp A_H
  have hMH_coords : ∀ x : R3,
      (M_H x) 0 = A_H x v₁ ∧ (M_H x) 1 = A_H x v₂ ∧ (M_H x) 2 = A_H x v₃ := by
    intro x
    exact hCoord_mkR3 (A_H x v₁) (A_H x v₂) (A_H x v₃)
  have hStdSub : M_H '' polyCellSet H ⊆ stdTetSet3 := by
    rintro y ⟨u, hu, rfl⟩
    have hw := hAH_tet u hu
    have hsum := hTetSum (A_H u) hw
    rcases hMH_coords u with ⟨hc0, hc1, hc2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hc0]; exact hw.1 v₁
    · rw [hc1]; exact hw.1 v₂
    · rw [hc2]; exact hw.1 v₃
    · rw [hc0, hc1, hc2]; linarith [hw.1 v₀]
  have hEmbEq : ∀ u ∈ polyCellSet H, E_Δ u = zhStdTetEmbed M₂_ext.n t_H (M_H u) := by
    intro u hu
    rw [hEq_A u hu]
    have hw := hAH_tet u hu
    have hsum := hTetSum (A_H u) hw
    rcases hMH_coords u with ⟨hc0, hc1, hc2⟩
    have hb0 : 1 - (M_H u) 0 - (M_H u) 1 - (M_H u) 2 = A_H u v₀ := by
      rw [hc0, hc1, hc2]; linarith
    funext k
    change A_H u k =
      (1 - (M_H u) 0 - (M_H u) 1 - (M_H u) 2) *
        (Pi.single v₀ (1 : ℝ) : Fin M₂_ext.n → ℝ) k +
      (M_H u) 0 * (Pi.single v₁ (1 : ℝ) : Fin M₂_ext.n → ℝ) k +
      (M_H u) 1 * (Pi.single v₂ (1 : ℝ) : Fin M₂_ext.n → ℝ) k +
      (M_H u) 2 * (Pi.single v₃ (1 : ℝ) : Fin M₂_ext.n → ℝ) k
    rw [hb0, hc0, hc1, hc2]
    by_cases hk0 : k = v₀
    · subst hk0
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hv01, Pi.single_eq_of_ne hv02,
        Pi.single_eq_of_ne hv03]
    · by_cases hk1 : k = v₁
      · subst hk1
        simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hv01), Pi.single_eq_of_ne hv12,
          Pi.single_eq_of_ne hv13]
      · by_cases hk2 : k = v₂
        · subst hk2
          simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hv02),
            Pi.single_eq_of_ne (Ne.symm hv12), Pi.single_eq_of_ne hv23]
        · by_cases hk3 : k = v₃
          · subst hk3
            simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hv03),
              Pi.single_eq_of_ne (Ne.symm hv13), Pi.single_eq_of_ne (Ne.symm hv23)]
          · have hk_not : k ∉ zhTetFinset t_H := by
              simp [zhTetFinset, v₀, v₁, v₂, v₃, hk0, hk1, hk2, hk3]
            rw [hw.2.2 k hk_not]
            simp [Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1,
              Pi.single_eq_of_ne hk2, Pi.single_eq_of_ne hk3]
  have hMH_decomp : ∀ x : R3, M_H x = M_H.linear x + M_H 0 :=
    congrFun (AffineMap.decomp M_H)
  have hInj_lin : Function.Injective M_H.linear := by
    intro x₁ x₂ hx
    let v : R3 := x₁ - x₂
    have hv_ker : M_H.linear v = 0 := by
      dsimp only [v]
      rw [map_sub, hx, sub_self]
    have hden_v : 0 < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
    let τ : ℝ := ρ / (2 * (‖v‖ + 1))
    have hτ_pos : 0 < τ := div_pos hρ_pos hden_v
    let u₁ : R3 := τ • v + u_star
    have hu₁_ball : u₁ ∈ Metric.ball u_star ρ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos hτ_pos]
      dsimp only [τ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_v]
      nlinarith [norm_nonneg v]
    have hu₁_H : u₁ ∈ polyCellSet H := hBall_H hu₁_ball
    have hMH_eq : M_H u₁ = M_H u_star := by
      rw [hMH_decomp u₁, hMH_decomp u_star]
      dsimp only [u₁]
      rw [map_add, map_smul, hv_ker, smul_zero, zero_add]
    have hE_eq : E_Δ u₁ = E_Δ u_star := by
      rw [hEmbEq u₁ hu₁_H, hEmbEq u_star hu_star_H, hMH_eq]
    have hu₁_eq : u₁ = u_star := hInj (hSub_cube hu₁_H) (hSub_cube hu_star_H) hE_eq
    have hsmul_zero : τ • v = 0 := by
      have hsub : u₁ - u_star = 0 := sub_eq_zero.mpr hu₁_eq
      dsimp only [u₁] at hsub
      rwa [add_sub_cancel_right] at hsub
    have hv_zero : v = 0 := (smul_eq_zero.mp hsmul_zero).resolve_left (ne_of_gt hτ_pos)
    exact sub_eq_zero.mp hv_zero
  let L_eq : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo M_H.linear hInj_lin
  have hL_coe : ∀ x : R3, L_eq x = M_H.linear x :=
    fun x => congrFun (LinearEquiv.coe_ofInjectiveEndo M_H.linear hInj_lin) x
  let M_H_inv : R3 →ᵃ[ℝ] R3 :=
    L_eq.symm.toLinearMap.toAffineMap + AffineMap.const ℝ R3 (-L_eq.symm (M_H 0))
  have hMH_inv_eval : ∀ y : R3, M_H_inv y = L_eq.symm (y - M_H 0) := by
    intro y
    change L_eq.symm y + (-L_eq.symm (M_H 0)) = L_eq.symm (y - M_H 0)
    rw [map_sub, sub_eq_add_neg]
  have hLeft : ∀ x : R3, M_H_inv (M_H x) = x := by
    intro x
    rw [hMH_inv_eval, hMH_decomp x, ← hL_coe x, add_sub_cancel_right,
      LinearEquiv.symm_apply_apply]
  have hRight : ∀ y : R3, M_H (M_H_inv y) = y := by
    intro y
    rw [hMH_decomp, ← hL_coe, hMH_inv_eval, LinearEquiv.apply_symm_apply, sub_add_cancel]
  exact ⟨hHoriz, hVert, hCap, t_H, M_H, M_H_inv, ht_H, hLeft, hRight, hStdSub, hEmbEq⟩


theorem mhe_proper_handle_rel_open_and_dbuf : PAOpenAndSubPartitionProp →
    (∀ (X : Set R3) (cells : List PolyCell3) (planes : List (R3 × ℝ)),
      IsPolyCellPartition X cells →
      ∃ cells' : List PolyCell3,
        IsPolyCellPartition X cells' ∧
        (∀ Q ∈ cells', ∃ H ∈ cells, polyCellSet Q ⊆ polyCellSet H) ∧
        (∀ Q ∈ cells', ∀ p ∈ planes,
          (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x))) →
    ∀ (M₂_ext : ZHCombMan3)
      (E_Δ : R3 → (Fin M₂_ext.n → ℝ))
      (cells_E' : List PolyCell3),
      IsZHOrientablePLMan3 M₂_ext →
      IsZHChartPAOn (closedCube3 1) E_Δ →
      Set.InjOn E_Δ (closedCube3 1) →
      E_Δ '' closedCube3 1 ⊆ M₂_ext.carrier →
      (∀ u ∈ closedCube3 1, E_Δ u ∈ M₂_ext.bdryCarrier ↔ max (|u 0|) (|u 1|) = 1) →
      IsPolyCellPartition (closedCube3 1) cells_E' →
      (∀ H ∈ cells_E',
        ∃ (t_H : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n)
          (M_H : R3 →ᵃ[ℝ] R3),
          t_H ∈ M₂_ext.tets ∧
          M_H '' polyCellSet H ⊆ stdTetSet3 ∧
          (∀ u ∈ polyCellSet H, E_Δ u = zhStdTetEmbed M₂_ext.n t_H (M_H u))) →
      ∃ d_buf : ℝ,
        IsClosed (M₂_ext.carrier \ (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 1 / 2})) ∧
        0 < d_buf ∧
        (∀ w₁ ∈ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 5 / 8},
         ∀ w₂ ∈ M₂_ext.carrier \ (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 3 / 4}),
           d_buf ≤ ‖w₁ - w₂‖) ∧
        (∀ w₁ ∈ M₂_ext.carrier \ (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 5 / 8}),
         ∀ w₂ ∈ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 1 / 2},
           d_buf ≤ ‖w₁ - w₂‖) :=
by
  classical
  intro hPA hRefiner M₂_ext E_Δ cells_E' hMan hEΔ_pa hEΔ_inj hEΔ_sub hEΔ_bdry hPart_E' hLift_E'

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hFin3_all : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
    intro P h0 h1 h2 i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => by
    simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => by
    simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => by
    simp [BraidClosure.mkR3]

  have hInner_mkR3 : ∀ (x y z : ℝ) (u : R3),
      inner ℝ (BraidClosure.mkR3 x y z) u = x * u 0 + y * u 1 + z * u 2 := by
    intro x y z u
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring

  have hNormSq_R3 : ∀ u : R3, ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
    intro u
    have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hsq
    have h0 : ‖u.ofLp 0‖ ^ 2 = (u 0) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have h1 : ‖u.ofLp 1‖ ^ 2 = (u 1) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have h2 : ‖u.ofLp 2‖ ^ 2 = (u 2) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    linarith

  have hClosedCube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hCompactCube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 : |x 0| ≤ 1 := hx 0
    have h1 : |x 1| ≤ 1 := hx 1
    have h2 : |x 2| ≤ 1 := hx 2
    have hsq0 : (x 0) ^ 2 ≤ 1 := by nlinarith [abs_le.mp h0]
    have hsq1 : (x 1) ^ 2 ≤ 1 := by nlinarith [abs_le.mp h1]
    have hsq2 : (x 2) ^ 2 ≤ 1 := by nlinarith [abs_le.mp h2]
    have hnsq := hNormSq_R3 x
    have hnn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  have hClosed_polyCell : ∀ P : PolyCell3, IsClosed (polyCellSet P) := by
    intro P
    induction P with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x; simp [polyCellSet, forall_eq_or_imp]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hCompact_stdTet : IsCompact stdTetSet3 := by
    have hCl : IsClosed stdTetSet3 := by
      have hEq : stdTetSet3 =
          ({u : R3 | 0 ≤ u 0} ∩ {u : R3 | 0 ≤ u 1}) ∩
          ({u : R3 | 0 ≤ u 2} ∩ {u : R3 | u 0 + u 1 + u 2 ≤ 1}) := by
        ext u
        simp only [stdTetSet3, Set.mem_ofPred_eq, Set.mem_inter_iff]
        tauto
      rw [hEq]
      exact ((isClosed_le continuous_const (hCont_coord 0)).inter
        (isClosed_le continuous_const (hCont_coord 1))).inter
        ((isClosed_le continuous_const (hCont_coord 2)).inter
          (isClosed_le (((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2))
            continuous_const))
    refine IsCompact.of_isClosed_subset hCompactCube1 hCl ?_
    intro u ⟨h0, h1, h2, hsum⟩
    refine hFin3_all ?_ ?_ ?_
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hOpenHitCell : ∀ (L : List PolyCell3) {U : Set R3},
      IsOpen U → U.Nonempty → (∀ x ∈ U, ∃ H ∈ L, x ∈ polyCellSet H) →
      ∃ H ∈ L, (U ∩ interior (polyCellSet H)).Nonempty := by
    intro L
    induction L with
    | nil =>
      intro U _ ⟨x, hx⟩ hCov
      rcases hCov x hx with ⟨_, hmem, _⟩
      cases hmem
    | cons H₀ rest ih =>
      intro U hOpenU hNeU hCov
      by_cases hSubRest : ∀ x ∈ U, ∃ H ∈ rest, x ∈ polyCellSet H
      · obtain ⟨H, hH, hHit⟩ := ih hOpenU hNeU hSubRest
        exact ⟨H, List.mem_cons_of_mem H₀ hH, hHit⟩
      · obtain ⟨x₀, hx₀_not_imp⟩ := Classical.not_forall.mp hSubRest
        have hx₀U : x₀ ∈ U := Classical.not_imp.mp hx₀_not_imp |>.1
        have hx₀_not : ¬ ∃ H ∈ rest, x₀ ∈ polyCellSet H := Classical.not_imp.mp hx₀_not_imp |>.2
        have hClosed_rest : IsClosed {x : R3 | ∃ H ∈ rest, x ∈ polyCellSet H} := by
          clear ih hCov hx₀_not hx₀_not_imp hSubRest
          induction rest with
          | nil =>
            have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
              ext x; simp
            rw [hEq]; exact isClosed_empty
          | cons H₁ rs ihrs =>
            have hEq : {x : R3 | ∃ H ∈ H₁ :: rs, x ∈ polyCellSet H} =
                polyCellSet H₁ ∪ {x : R3 | ∃ H ∈ rs, x ∈ polyCellSet H} := by
              ext x; simp [List.mem_cons, exists_eq_or_imp]
            rw [hEq]
            exact (hClosed_polyCell H₁).union ihrs
        let V : Set R3 := U \ {x : R3 | ∃ H ∈ rest, x ∈ polyCellSet H}
        have hOpenV : IsOpen V := hOpenU.sdiff hClosed_rest
        have hx₀V : x₀ ∈ V := ⟨hx₀U, hx₀_not⟩
        have hV_sub_H₀ : V ⊆ polyCellSet H₀ := by
          intro x ⟨hxU, hxNot⟩
          rcases hCov x hxU with ⟨H, hH, hxH⟩
          rcases List.mem_cons.mp hH with rfl | hH_rest
          · exact hxH
          · exfalso; exact hxNot ⟨H, hH_rest, hxH⟩
        have hx₀_int : x₀ ∈ interior (polyCellSet H₀) :=
          interior_maximal hV_sub_H₀ hOpenV hx₀V
        exact ⟨H₀, List.mem_cons.mpr (Or.inl rfl), x₀, hx₀U, hx₀_int⟩

  have hCarrier_pos_star : ∀ {w : Fin M₂_ext.n → ℝ} {v₀ : Fin M₂_ext.n},
      w ∈ M₂_ext.carrier → 0 < w v₀ → w ∈ M₂_ext.closedStar v₀ := by
    intro w v₀ ⟨t, ht, hwt⟩ hw_pos
    refine ⟨t, ht, ?_, hwt⟩
    by_contra hv
    linarith [hwt.2.2 v₀ hv]

  
  have hStarPA : ∀ (v₀ : Fin M₂_ext.n) (φ : (Fin M₂_ext.n → ℝ) → R3)
      (X_loc : Set R3) (cells_loc : List PolyCell3),
      ContinuousOn φ (M₂_ext.closedStar v₀) →
      (∀ t ∈ M₂_ext.tets, v₀ ∈ zhTetFinset t →
        IsPiecewiseAffineMapOn stdTetSet3 (φ ∘ zhStdTetEmbed M₂_ext.n t)) →
      IsCompact X_loc →
      IsPolyCellPartition X_loc cells_loc →
      X_loc ⊆ closedCube3 1 →
      (∀ u ∈ X_loc, 0 < (E_Δ u) v₀) →
      Set.MapsTo E_Δ X_loc (M₂_ext.closedStar v₀) ∧
      IsPiecewiseAffineMapOn X_loc (φ ∘ E_Δ) := by
    intro v₀ φ X_loc cells_loc hCont_φ hPA_star hComp_loc hPart_loc hSub_loc hPos_loc
    have hMaps_star : Set.MapsTo E_Δ X_loc (M₂_ext.closedStar v₀) := by
      intro u hu
      exact hCarrier_pos_star (hEΔ_sub ⟨u, hSub_loc hu, rfl⟩) (hPos_loc u hu)
    refine ⟨hMaps_star, ?_⟩
    have hCont_comp : ContinuousOn (φ ∘ E_Δ) X_loc :=
      hCont_φ.comp (hEΔ_pa.1.mono hSub_loc) hMaps_star
    obtain ⟨cells_ref, hPart_ref, _hSub_ref, hSign_ref⟩ :=
      hRefiner X_loc cells_loc cells_E'.flatten hPart_loc
    have hCell_sub : ∀ i : Fin cells_ref.length,
        let C := cells_ref[i.val]'i.isLt
        ∃ subCells : List PolyCell3,
          IsPolyCellPartition (polyCellSet C) subCells ∧
          ∀ Q ∈ subCells, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn (φ ∘ E_Δ) A (polyCellSet Q) := by
      intro i
      let C := cells_ref[i.val]'i.isLt
      have hC_mem : C ∈ cells_ref := List.getElem_mem _
      have hC_sub_loc : polyCellSet C ⊆ X_loc := by
        intro x hx; rw [hPart_ref.2.2]; exact ⟨C, hC_mem, hx⟩
      have hC_sub_cube : polyCellSet C ⊆ closedCube3 1 := hC_sub_loc.trans hSub_loc
      have hIntC_cov : ∀ x ∈ interior (polyCellSet C), ∃ H ∈ cells_E', x ∈ polyCellSet H := by
        intro x hx
        have hxc : x ∈ closedCube3 1 := hC_sub_cube (interior_subset hx)
        rwa [hPart_E'.2.2] at hxc
      obtain ⟨H, hH, u_star, hu_star_C, hu_star_H⟩ :=
        hOpenHitCell cells_E' isOpen_interior (hPart_ref.1 C hC_mem) hIntC_cov
      have hu_star_inH : u_star ∈ polyCellSet H := interior_subset hu_star_H
      have hC_sub_H : polyCellSet C ⊆ polyCellSet H := by
        intro u hu p hp
        by_contra h_not_le
        have h_gt : p.2 < inner ℝ p.1 u := lt_of_not_ge h_not_le
        have hp_flat : p ∈ cells_E'.flatten := List.mem_flatten.mpr ⟨H, hH, hp⟩
        have hSign_ge : ∀ x ∈ polyCellSet C, p.2 ≤ inner ℝ p.1 x := by
          rcases hSign_ref C hC_mem p hp_flat with hAll_le | hAll_ge
          · exfalso; linarith [hAll_le u hu]
          · exact hAll_ge
        have hu_star_le : inner ℝ p.1 u_star ≤ p.2 := hu_star_inH p hp
        have hp1_ne : p.1 ≠ 0 := by
          intro hp0
          rw [hp0, inner_zero_left] at hu_star_le h_gt
          linarith
        have hp1_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp1_ne
        obtain ⟨ρ, hρ_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior u_star hu_star_C
        let α : ℝ := ρ / (2 * ‖p.1‖)
        have hα_pos : 0 < α := div_pos hρ_pos (by linarith)
        let u' : R3 := u_star - α • p.1
        have hu'_ball : u' ∈ Metric.ball u_star ρ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : u' - u_star = -(α • p.1) := by dsimp [u']; abel
          rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hα_pos)]
          have hmul : α * ‖p.1‖ = ρ / 2 := by
            dsimp [α]
            field_simp [ne_of_gt hp1_pos]
          linarith
        have hu'_inC : u' ∈ polyCellSet C := interior_subset (hBall hu'_ball)
        have hge' : p.2 ≤ inner ℝ p.1 u' := hSign_ge u' hu'_inC
        have hinner' : inner ℝ p.1 u' = inner ℝ p.1 u_star - α * ‖p.1‖ ^ 2 := by
          dsimp [u']
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have hpos_term : 0 < α * ‖p.1‖ ^ 2 := mul_pos hα_pos (sq_pos_of_pos hp1_pos)
        linarith
      obtain ⟨t_H, M_H, ht_H, hMH_sub, hMH_eq⟩ := hLift_E' H hH
      have hv₀_in_tH : v₀ ∈ zhTetFinset t_H := by
        have hu_star_loc : u_star ∈ X_loc := hC_sub_loc (interior_subset hu_star_C)
        have hpos : 0 < (E_Δ u_star) v₀ := hPos_loc u_star hu_star_loc
        rw [hMH_eq u_star hu_star_inH] at hpos
        by_contra hv_not
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
        rcases hv_not with ⟨hn0, hn1, hn2, hn3⟩
        have hzero : zhStdTetEmbed M₂_ext.n t_H (M_H u_star) v₀ = 0 := by
          simp [zhStdTetEmbed, zhTetBaryComb, hn0, hn1, hn2, hn3]
        linarith
      have hComp_C : IsCompact (polyCellSet C) :=
        IsCompact.of_isClosed_subset hComp_loc (hClosed_polyCell C) hC_sub_loc
      have hMaps_MH : Set.MapsTo M_H (polyCellSet C) stdTetSet3 := by
        intro x hx
        exact hMH_sub ⟨x, hC_sub_H hx, rfl⟩
      have hPart_single : IsPolyCellPartition (polyCellSet C) [C] := by
        refine ⟨?_, ?_, ?_⟩
        · intro D hD
          rcases List.mem_singleton.mp hD with rfl
          exact hPart_ref.1 C hC_mem
        · intro a b hab
          exfalso
          have ha : a.val < 1 := a.isLt
          have hb : b.val < 1 := b.isLt
          exact hab (Fin.ext (by omega))
        · ext x; simp
      have hPA_MH : IsPiecewiseAffineMapOn (polyCellSet C) M_H :=
        ⟨M_H.continuous_of_finiteDimensional.continuousOn, [C], hPart_single,
          fun _ _ => ⟨M_H, fun _ _ => rfl⟩⟩
      have hPA_comp := hPA.2.1 (polyCellSet C) stdTetSet3 M_H
        (φ ∘ zhStdTetEmbed M₂_ext.n t_H) hComp_C hCompact_stdTet hMaps_MH hPA_MH
        (hPA_star t_H ht_H hv₀_in_tH)
      rcases hPA_comp.2 with ⟨subCells, hPart_sub, hAff_sub⟩
      refine ⟨subCells, hPart_sub, fun Q hQ => ?_⟩
      obtain ⟨A, hEqA⟩ := hAff_sub Q hQ
      refine ⟨A, fun x hxQ => ?_⟩
      have hxC : x ∈ polyCellSet C := by
        rw [hPart_sub.2.2]; exact ⟨Q, hQ, hxQ⟩
      have hxH : x ∈ polyCellSet H := hC_sub_H hxC
      change φ (E_Δ x) = A x
      rw [hMH_eq x hxH]
      exact hEqA hxQ
    let subCells_of : Fin cells_ref.length → List PolyCell3 :=
      fun i => Classical.choose (hCell_sub i)
    have hSub_spec : ∀ i : Fin cells_ref.length,
        IsPolyCellPartition (polyCellSet (cells_ref[i.val]'i.isLt)) (subCells_of i) ∧
        ∀ Q ∈ subCells_of i, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn (φ ∘ E_Δ) A (polyCellSet Q) :=
      fun i => Classical.choose_spec (hCell_sub i)
    let cells_final : List PolyCell3 := (List.finRange cells_ref.length).flatMap subCells_of
    have hPairwise_final : List.Pairwise
        (fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂)))
        cells_final := by
      have hAux : ∀ L : List (Fin cells_ref.length), L.Nodup →
          List.Pairwise
            (fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂)))
            (L.flatMap subCells_of) := by
        intro L hNodup
        induction L with
        | nil => exact List.Pairwise.nil
        | cons i rest ih =>
          rw [List.nodup_cons] at hNodup
          rcases hNodup with ⟨hi_not, hNodup_rest⟩
          simp only [List.flatMap_cons]
          rw [List.pairwise_append]
          refine ⟨?_, ih hNodup_rest, ?_⟩
          · rw [List.pairwise_iff_getElem]
            intro a b ha hb hab
            exact (hSub_spec i).1.2.1 ⟨a, ha⟩ ⟨b, hb⟩ (fun hEq => by
              have : a = b := congrArg Fin.val hEq
              omega)
          · intro Q₁ hQ₁ Q₂ hQ₂
            rcases List.mem_flatMap.mp hQ₂ with ⟨j, hj_rest, hQ₂_j⟩
            have hij : i ≠ j := fun hEq => hi_not (hEq ▸ hj_rest)
            have hSub₁ : polyCellSet Q₁ ⊆ polyCellSet (cells_ref[i.val]'i.isLt) := by
              intro x hx; rw [(hSub_spec i).1.2.2]; exact ⟨Q₁, hQ₁, hx⟩
            have hSub₂ : polyCellSet Q₂ ⊆ polyCellSet (cells_ref[j.val]'j.isLt) := by
              intro x hx; rw [(hSub_spec j).1.2.2]; exact ⟨Q₂, hQ₂_j, hx⟩
            exact (hPart_ref.2.1 i j hij).mono (interior_mono hSub₁) (interior_mono hSub₂)
      exact hAux (List.finRange cells_ref.length) (List.nodup_finRange _)
    refine ⟨hCont_comp, cells_final, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro Q hQ
      rcases List.mem_flatMap.mp hQ with ⟨i, _, hQi⟩
      exact (hSub_spec i).1.1 Q hQi
    · intro a b hab
      have hPw := List.pairwise_iff_getElem.mp hPairwise_final
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact hPw a.val b.val a.isLt b.isLt hlt
      · exact (hPw b.val a.val b.isLt a.isLt hgt).symm
    · ext x
      constructor
      · intro hx
        rw [hPart_ref.2.2] at hx
        rcases hx with ⟨C, hC, hxC⟩
        rcases List.mem_iff_getElem.mp hC with ⟨k, hk, rfl⟩
        let idx : Fin cells_ref.length := ⟨k, hk⟩
        have hx_idx : x ∈ polyCellSet (cells_ref[idx.val]'idx.isLt) := hxC
        rw [(hSub_spec idx).1.2.2] at hx_idx
        rcases hx_idx with ⟨Q, hQ, hxQ⟩
        exact ⟨Q, List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, hQ⟩, hxQ⟩
      · rintro ⟨Q, hQ, hxQ⟩
        rcases List.mem_flatMap.mp hQ with ⟨i, _, hQi⟩
        have hx_i : x ∈ polyCellSet (cells_ref[i.val]'i.isLt) := by
          rw [(hSub_spec i).1.2.2]; exact ⟨Q, hQi, hxQ⟩
        rw [hPart_ref.2.2]
        exact ⟨cells_ref[i.val]'i.isLt, List.getElem_mem _, hx_i⟩
    · intro Q hQ
      rcases List.mem_flatMap.mp hQ with ⟨i, _, hQi⟩
      exact (hSub_spec i).2 Q hQi

  
  have hClampedBox : ∀ (u₀ : R3) (c δ : ℝ),
      u₀ ∈ closedCube3 1 → |u₀ 2| < c → c < 1 → 0 < δ → δ ≤ (c - |u₀ 2|) / 2 →
      let a := BraidClosure.mkR3 (max (-1) (u₀ 0 - δ)) (max (-1) (u₀ 1 - δ)) (u₀ 2 - δ)
      let b := BraidClosure.mkR3 (min 1 (u₀ 0 + δ)) (min 1 (u₀ 1 + δ)) (u₀ 2 + δ)
      let X_loc := closedBox3 a b
      IsCompact X_loc ∧
      IsPolyCellPartition X_loc [boxPolyCell a b] ∧
      u₀ ∈ X_loc ∧
      (∀ u ∈ X_loc, u ∈ closedCube3 1 ∧ |u 2| < c ∧ ‖u - u₀‖ ≤ 2 * δ) ∧
      (∀ G : R3 → R3,
        IsPiecewiseAffineMapOn X_loc G →
        Set.InjOn G X_loc →
        ((max (|u₀ 0|) (|u₀ 1|) < 1 →
          ∃ V : Set R3, IsOpen V ∧ G u₀ ∈ V ∧ V ⊆ G '' X_loc) ∧
         (max (|u₀ 0|) (|u₀ 1|) = 1 →
          (∀ u ∈ X_loc, 0 ≤ (G u) 2 ∧ ((G u) 2 = 0 ↔ max (|u 0|) (|u 1|) = 1)) →
          ∃ V : Set R3, IsOpen V ∧ G u₀ ∈ V ∧ {x ∈ V | 0 ≤ x 2} ⊆ G '' X_loc))) := by
    intro u₀ c δ hu₀ hu₀2_lt hc_lt hδ_pos hδ_le a b X_loc
    have ha0 : a 0 = max (-1) (u₀ 0 - δ) := hMk0 _ _ _
    have ha1 : a 1 = max (-1) (u₀ 1 - δ) := hMk1 _ _ _
    have ha2 : a 2 = u₀ 2 - δ := hMk2 _ _ _
    have hb0 : b 0 = min 1 (u₀ 0 + δ) := hMk0 _ _ _
    have hb1 : b 1 = min 1 (u₀ 1 + δ) := hMk1 _ _ _
    have hb2 : b 2 = u₀ 2 + δ := hMk2 _ _ _
    have hu₀0 : -1 ≤ u₀ 0 ∧ u₀ 0 ≤ 1 := abs_le.mp (hu₀ 0)
    have hu₀1 : -1 ≤ u₀ 1 ∧ u₀ 1 ≤ 1 := abs_le.mp (hu₀ 1)
    have hz_bounds : -c < u₀ 2 - δ ∧ u₀ 2 + δ < c :=
      ⟨by linarith [neg_le_abs (u₀ 2)], by linarith [le_abs_self (u₀ 2)]⟩
    have hab_lt : ∀ i : Fin 3, a i < b i := by
      refine hFin3_all ?_ ?_ ?_
      · rw [ha0, hb0]
        exact max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
      · rw [ha1, hb1]
        exact max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
      · rw [ha2, hb2]; linarith
    have hXloc_iff : ∀ u : R3,
        u ∈ X_loc ↔ (u ∈ closedCube3 1 ∧ ∀ i : Fin 3, |u i - u₀ i| ≤ δ) := by
      intro u
      constructor
      · intro hu
        have h0 := hu 0; rw [ha0, hb0] at h0
        have h1 := hu 1; rw [ha1, hb1] at h1
        have h2 := hu 2; rw [ha2, hb2] at h2
        refine ⟨hFin3_all ?_ ?_ ?_, hFin3_all ?_ ?_ ?_⟩
        · exact abs_le.mpr ⟨le_trans (le_max_left _ _) h0.1, le_trans h0.2 (min_le_left _ _)⟩
        · exact abs_le.mpr ⟨le_trans (le_max_left _ _) h1.1, le_trans h1.2 (min_le_left _ _)⟩
        · exact abs_le.mpr ⟨by linarith, by linarith⟩
        · exact abs_le.mpr ⟨by linarith [le_trans (le_max_right _ _) h0.1],
            by linarith [le_trans h0.2 (min_le_right _ _)]⟩
        · exact abs_le.mpr ⟨by linarith [le_trans (le_max_right _ _) h1.1],
            by linarith [le_trans h1.2 (min_le_right _ _)]⟩
        · exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rintro ⟨hu_cube, hu_dist⟩
        have hc0 := abs_le.mp (hu_cube 0)
        have hc1 := abs_le.mp (hu_cube 1)
        have hd0 := abs_le.mp (hu_dist 0)
        have hd1 := abs_le.mp (hu_dist 1)
        have hd2 := abs_le.mp (hu_dist 2)
        refine hFin3_all ?_ ?_ ?_
        · rw [ha0, hb0]; exact ⟨max_le hc0.1 (by linarith), le_min hc0.2 (by linarith)⟩
        · rw [ha1, hb1]; exact ⟨max_le hc1.1 (by linarith), le_min hc1.2 (by linarith)⟩
        · rw [ha2, hb2]; exact ⟨by linarith, by linarith⟩
    have hu₀_in_loc : u₀ ∈ X_loc := by
      rw [hXloc_iff]
      exact ⟨hu₀, fun i => by simp [le_of_lt hδ_pos]⟩
    have hXloc_props : ∀ u ∈ X_loc, u ∈ closedCube3 1 ∧ |u 2| < c ∧ ‖u - u₀‖ ≤ 2 * δ := by
      intro u hu
      obtain ⟨hu_cube, hu_d⟩ := (hXloc_iff u).mp hu
      have hd0 := hu_d 0
      have hd1 := hu_d 1
      have hd2 := hu_d 2
      have hu2_lt : |u 2| < c := by
        rcases abs_le.mp hd2 with ⟨hlo, hhi⟩
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hsq0 : ((u - u₀) 0) ^ 2 ≤ δ ^ 2 := by
        change (u 0 - u₀ 0) ^ 2 ≤ δ ^ 2
        nlinarith [abs_le.mp hd0]
      have hsq1 : ((u - u₀) 1) ^ 2 ≤ δ ^ 2 := by
        change (u 1 - u₀ 1) ^ 2 ≤ δ ^ 2
        nlinarith [abs_le.mp hd1]
      have hsq2 : ((u - u₀) 2) ^ 2 ≤ δ ^ 2 := by
        change (u 2 - u₀ 2) ^ 2 ≤ δ ^ 2
        nlinarith [abs_le.mp hd2]
      have hnsq := hNormSq_R3 (u - u₀)
      have hnn : 0 ≤ ‖u - u₀‖ := norm_nonneg _
      have hnorm_le : ‖u - u₀‖ ≤ 2 * δ := by nlinarith
      exact ⟨hu_cube, hu2_lt, hnorm_le⟩
    have hClosed_loc : IsClosed X_loc := by
      have hEq : X_loc = ⋂ i : Fin 3, ({u : R3 | a i ≤ u i} ∩ {u : R3 | u i ≤ b i}) := by
        ext u; simp [X_loc, closedBox3]
      rw [hEq]
      exact isClosed_iInter fun i =>
        (isClosed_le continuous_const (hCont_coord i)).inter
          (isClosed_le (hCont_coord i) continuous_const)
    have hComp_loc : IsCompact X_loc :=
      IsCompact.of_isClosed_subset hCompactCube1 hClosed_loc (fun u hu => (hXloc_props u hu).1)
    have hCell_eq : polyCellSet (boxPolyCell a b) = X_loc := by
      ext u
      simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, hInner_mkR3, X_loc, closedBox3, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩
        refine hFin3_all ?_ ?_ ?_
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith⟩
      · intro h
        have h0 := h 0; have h1 := h 1; have h2 := h 2
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hOpen_box : IsOpen (openBox3 a b) := by
      have hEq : openBox3 a b = ⋂ i : Fin 3, ({u : R3 | a i < u i} ∩ {u : R3 | u i < b i}) := by
        ext u; simp [openBox3]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt continuous_const (hCont_coord i)).inter
          (isOpen_lt (hCont_coord i) continuous_const)
    have hInt_eq : interior X_loc = openBox3 a b := by
      apply Set.Subset.antisymm
      · intro u hu
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
        have hPert : ∀ (e : R3), ‖e‖ ^ 2 = 1 →
            u + (ε / 2) • e ∈ X_loc ∧ u - (ε / 2) • e ∈ X_loc := by
          intro e he
          have he_norm : ‖e‖ = 1 := by
            have hnn := norm_nonneg e
            nlinarith
          have h1 : u + (ε / 2) • e ∈ Metric.ball u ε := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (by linarith), he_norm]
            linarith
          have h2 : u - (ε / 2) • e ∈ Metric.ball u ε := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : u - (ε / 2) • e - u = -((ε / 2) • e) := by abel
            rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), he_norm]
            linarith
          exact ⟨interior_subset (hBall h1), interior_subset (hBall h2)⟩
        have hp0 := hPert (BraidClosure.mkR3 1 0 0) (by rw [hNormSq_R3, hMk0, hMk1, hMk2]; norm_num)
        have hp1 := hPert (BraidClosure.mkR3 0 1 0) (by rw [hNormSq_R3, hMk0, hMk1, hMk2]; norm_num)
        have hp2 := hPert (BraidClosure.mkR3 0 0 1) (by rw [hNormSq_R3, hMk0, hMk1, hMk2]; norm_num)
        refine hFin3_all ?_ ?_ ?_
        · have h_hi := (hp0.1 0).2; have h_lo := (hp0.2 0).1
          change u 0 + (ε / 2) * (BraidClosure.mkR3 1 0 0) 0 ≤ b 0 at h_hi
          change a 0 ≤ u 0 - (ε / 2) * (BraidClosure.mkR3 1 0 0) 0 at h_lo
          rw [hMk0 1 0 0] at h_hi h_lo
          exact ⟨by linarith, by linarith⟩
        · have h_hi := (hp1.1 1).2; have h_lo := (hp1.2 1).1
          change u 1 + (ε / 2) * (BraidClosure.mkR3 0 1 0) 1 ≤ b 1 at h_hi
          change a 1 ≤ u 1 - (ε / 2) * (BraidClosure.mkR3 0 1 0) 1 at h_lo
          rw [hMk1 0 1 0] at h_hi h_lo
          exact ⟨by linarith, by linarith⟩
        · have h_hi := (hp2.1 2).2; have h_lo := (hp2.2 2).1
          change u 2 + (ε / 2) * (BraidClosure.mkR3 0 0 1) 2 ≤ b 2 at h_hi
          change a 2 ≤ u 2 - (ε / 2) * (BraidClosure.mkR3 0 0 1) 2 at h_lo
          rw [hMk2 0 0 1] at h_hi h_lo
          exact ⟨by linarith, by linarith⟩
      · exact interior_maximal (fun u hu i => ⟨le_of_lt (hu i).1, le_of_lt (hu i).2⟩) hOpen_box
    have hPart_box : IsPolyCellPartition X_loc [boxPolyCell a b] := by
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_singleton.mp hH with rfl
        rw [hCell_eq, hInt_eq]
        refine ⟨(1 / 2 : ℝ) • (a + b), fun i => ?_⟩
        have hi := hab_lt i
        change a i < (1 / 2 : ℝ) * (a i + b i) ∧ (1 / 2 : ℝ) * (a i + b i) < b i
        exact ⟨by linarith, by linarith⟩
      · intro i j hij
        exfalso
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        exact hij (Fin.ext (by omega))
      · ext u; simp [hCell_eq]
    refine ⟨hComp_loc, hPart_box, hu₀_in_loc, hXloc_props, ?_⟩
    intro G hPA_G hInj_G
    have hOpen_O1 : IsOpen (G '' interior X_loc) :=
      (hPA.1 X_loc G hComp_loc hPA_G hInj_G).1
    constructor
    · intro h_int
      have hu₀_open : u₀ ∈ openBox3 a b := by
        have h0_lt : |u₀ 0| < 1 := lt_of_le_of_lt (le_max_left _ _) h_int
        have h1_lt : |u₀ 1| < 1 := lt_of_le_of_lt (le_max_right _ _) h_int
        rcases abs_lt.mp h0_lt with ⟨h0a, h0b⟩
        rcases abs_lt.mp h1_lt with ⟨h1a, h1b⟩
        refine hFin3_all ?_ ?_ ?_
        · rw [ha0, hb0]; exact ⟨max_lt h0a (by linarith), lt_min h0b (by linarith)⟩
        · rw [ha1, hb1]; exact ⟨max_lt h1a (by linarith), lt_min h1b (by linarith)⟩
        · rw [ha2, hb2]; exact ⟨by linarith, by linarith⟩
      rw [← hInt_eq] at hu₀_open
      exact ⟨G '' interior X_loc, hOpen_O1, ⟨u₀, hu₀_open, rfl⟩, Set.image_mono interior_subset⟩
    · intro _h_rim hBdry_G
      let x₀ : R3 := G u₀
      let B_rad : Set R3 := X_loc ∩ ⋃ i : Fin 3, {u : R3 | |u i - u₀ i| = δ}
      have hClosed_Brad : IsClosed B_rad :=
        hClosed_loc.inter (isClosed_iUnion_of_finite fun i =>
          isClosed_eq ((hCont_coord i).sub continuous_const).abs continuous_const)
      have hComp_Brad : IsCompact B_rad :=
        IsCompact.of_isClosed_subset hComp_loc hClosed_Brad Set.inter_subset_left
      let u_rad : R3 := BraidClosure.mkR3 (u₀ 0) (u₀ 1) (u₀ 2 + δ)
      have hu_rad_mem : u_rad ∈ B_rad := by
        refine ⟨(hXloc_iff u_rad).mpr ⟨hFin3_all ?_ ?_ ?_, hFin3_all ?_ ?_ ?_⟩,
          Set.mem_iUnion.mpr ⟨2, ?_⟩⟩
        · dsimp [u_rad]; rw [hMk0]; exact hu₀ 0
        · dsimp [u_rad]; rw [hMk1]; exact hu₀ 1
        · dsimp [u_rad]; rw [hMk2]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · dsimp [u_rad]; rw [hMk0, sub_self, abs_zero]; exact le_of_lt hδ_pos
        · dsimp [u_rad]; rw [hMk1, sub_self, abs_zero]; exact le_of_lt hδ_pos
        · dsimp [u_rad]; rw [hMk2, add_sub_cancel_left, abs_of_pos hδ_pos]
        · show |u_rad 2 - u₀ 2| = δ
          dsimp [u_rad]; rw [hMk2, add_sub_cancel_left, abs_of_pos hδ_pos]
      have hCont_distG : ContinuousOn (fun u : R3 => ‖G u - x₀‖) B_rad :=
        ((hPA_G.1.mono Set.inter_subset_left).sub continuousOn_const).norm
      obtain ⟨u_min, hu_min_mem, hMin⟩ :=
        hComp_Brad.exists_isMinOn ⟨u_rad, hu_rad_mem⟩ hCont_distG
      have hMin' : ∀ u ∈ B_rad, ‖G u_min - x₀‖ ≤ ‖G u - x₀‖ := isMinOn_iff.mp hMin
      let m₀ : ℝ := ‖G u_min - x₀‖
      have hm₀_pos : 0 < m₀ := by
        rcases lt_or_eq_of_le (norm_nonneg (G u_min - x₀)) with hpos | hzero
        · exact hpos
        · exfalso
          have hGeq : G u_min = G u₀ := sub_eq_zero.mp (norm_eq_zero.mp hzero.symm)
          have hueq : u_min = u₀ := hInj_G hu_min_mem.1 hu₀_in_loc hGeq
          rcases Set.mem_iUnion.mp hu_min_mem.2 with ⟨i, hi_eq⟩
          change |u_min i - u₀ i| = δ at hi_eq
          rw [hueq, sub_self, abs_zero] at hi_eq
          linarith
      let V : Set R3 := Metric.ball x₀ m₀
      let U_plus : Set R3 := V ∩ {x : R3 | 0 < x 2}
      have hConv_half : Convex ℝ {x : R3 | 0 < x 2} := by
        intro x hx y hy α β hα hβ hαβ
        change 0 < α * x 2 + β * y 2
        change 0 < x 2 at hx
        change 0 < y 2 at hy
        rcases eq_or_lt_of_le hα with rfl | hα_pos
        · have hβ1 : β = 1 := by linarith
          rw [hβ1]; linarith
        · have h1 : 0 < α * x 2 := mul_pos hα_pos hx
          have h2 : 0 ≤ β * y 2 := mul_nonneg hβ (le_of_lt hy)
          linarith
      have hPreconn_Uplus : IsPreconnected U_plus :=
        ((convex_ball x₀ m₀).inter hConv_half).isPreconnected
      let O₁ : Set R3 := G '' interior X_loc
      let O₂ : Set R3 := (G '' X_loc)ᶜ
      have hClosed_Gimg : IsClosed (G '' X_loc) :=
        (hComp_loc.image_of_continuousOn hPA_G.1).isClosed
      have hOpen_O2 : IsOpen O₂ := isOpen_compl_iff.mpr hClosed_Gimg
      have hDisj_O12 : Disjoint O₁ O₂ := by
        rw [Set.disjoint_left]
        intro x hx hx_out
        exact hx_out (Set.image_mono interior_subset hx)
      have hCover : U_plus ⊆ O₁ ∪ O₂ := by
        intro x ⟨hxV, hx2_pos⟩
        by_cases hx_in : x ∈ G '' X_loc
        · left
          rcases hx_in with ⟨u, hu_loc, rfl⟩
          have hnorm_lt : ‖G u - x₀‖ < m₀ := by
            simpa only [V, Metric.mem_ball, dist_eq_norm] using hxV
          have hu_not_Brad : u ∉ B_rad := fun hb => not_lt_of_ge (hMin' u hb) hnorm_lt
          obtain ⟨hu_cube, _, _⟩ := hXloc_props u hu_loc
          obtain ⟨_, hu_dist_le⟩ := (hXloc_iff u).mp hu_loc
          have hu_dist_lt : ∀ i : Fin 3, |u i - u₀ i| < δ := by
            intro i
            refine lt_of_le_of_ne (hu_dist_le i) ?_
            intro hEq
            exact hu_not_Brad ⟨hu_loc, Set.mem_iUnion.mpr ⟨i, hEq⟩⟩
          have hGu2_ne : (G u) 2 ≠ 0 := ne_of_gt hx2_pos
          have hmax_ne : max (|u 0|) (|u 1|) ≠ 1 :=
            fun hm => hGu2_ne ((hBdry_G u hu_loc).2.mpr hm)
          have hmax_le : max (|u 0|) (|u 1|) ≤ 1 := max_le (hu_cube 0) (hu_cube 1)
          have hmax_lt : max (|u 0|) (|u 1|) < 1 := lt_of_le_of_ne hmax_le hmax_ne
          rcases abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hmax_lt) with ⟨hu0a, hu0b⟩
          rcases abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hmax_lt) with ⟨hu1a, hu1b⟩
          rcases abs_lt.mp (hu_dist_lt 0) with ⟨hd0a, hd0b⟩
          rcases abs_lt.mp (hu_dist_lt 1) with ⟨hd1a, hd1b⟩
          rcases abs_lt.mp (hu_dist_lt 2) with ⟨hd2a, hd2b⟩
          have hu_open : u ∈ openBox3 a b := by
            refine hFin3_all ?_ ?_ ?_
            · rw [ha0, hb0]; exact ⟨max_lt hu0a (by linarith), lt_min hu0b (by linarith)⟩
            · rw [ha1, hb1]; exact ⟨max_lt hu1a (by linarith), lt_min hu1b (by linarith)⟩
            · rw [ha2, hb2]; exact ⟨by linarith, by linarith⟩
          rw [← hInt_eq] at hu_open
          exact ⟨u, hu_open, rfl⟩
        · exact Or.inr hx_in
      obtain ⟨η, hη_pos, hη_ball⟩ :=
        Metric.continuousOn_iff.mp hPA_G.1 u₀ hu₀_in_loc m₀ hm₀_pos
      let t : ℝ := min (1 / 2) (min (δ / 2) (η / 4))
      have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
      have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_le_δ : t ≤ δ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have ht_le_η : t ≤ η / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
      let u_in : R3 := BraidClosure.mkR3 ((1 - t) * u₀ 0) ((1 - t) * u₀ 1) (u₀ 2)
      have hu_in_0 : u_in 0 = (1 - t) * u₀ 0 := hMk0 _ _ _
      have hu_in_1 : u_in 1 = (1 - t) * u₀ 1 := hMk1 _ _ _
      have hu_in_2 : u_in 2 = u₀ 2 := hMk2 _ _ _
      have hu_in_abs0 : |u_in 0| ≤ 1 - t := by
        rw [hu_in_0, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
        exact mul_le_of_le_one_right (by linarith) (hu₀ 0)
      have hu_in_abs1 : |u_in 1| ≤ 1 - t := by
        rw [hu_in_1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
        exact mul_le_of_le_one_right (by linarith) (hu₀ 1)
      have hu_in_diff0 : |u_in 0 - u₀ 0| ≤ t := by
        have hEq : u_in 0 - u₀ 0 = -(t * u₀ 0) := by rw [hu_in_0]; ring
        rw [hEq, abs_neg, abs_mul, abs_of_pos ht_pos]
        exact mul_le_of_le_one_right (le_of_lt ht_pos) (hu₀ 0)
      have hu_in_diff1 : |u_in 1 - u₀ 1| ≤ t := by
        have hEq : u_in 1 - u₀ 1 = -(t * u₀ 1) := by rw [hu_in_1]; ring
        rw [hEq, abs_neg, abs_mul, abs_of_pos ht_pos]
        exact mul_le_of_le_one_right (le_of_lt ht_pos) (hu₀ 1)
      have hu_in_open : u_in ∈ openBox3 a b := by
        rcases abs_le.mp hu_in_abs0 with ⟨hc0a, hc0b⟩
        rcases abs_le.mp hu_in_abs1 with ⟨hc1a, hc1b⟩
        rcases abs_le.mp hu_in_diff0 with ⟨hd0a, hd0b⟩
        rcases abs_le.mp hu_in_diff1 with ⟨hd1a, hd1b⟩
        refine hFin3_all ?_ ?_ ?_
        · rw [ha0, hb0]; exact ⟨max_lt (by linarith) (by linarith), lt_min (by linarith) (by linarith)⟩
        · rw [ha1, hb1]; exact ⟨max_lt (by linarith) (by linarith), lt_min (by linarith) (by linarith)⟩
        · rw [ha2, hb2, hu_in_2]; exact ⟨by linarith, by linarith⟩
      rw [← hInt_eq] at hu_in_open
      have hu_in_loc : u_in ∈ X_loc := interior_subset hu_in_open
      have hu_in_dist : dist u_in u₀ < η := by
        rw [dist_eq_norm]
        have hsq0 : ((u_in - u₀) 0) ^ 2 ≤ t ^ 2 := by
          change (u_in 0 - u₀ 0) ^ 2 ≤ t ^ 2
          nlinarith [abs_le.mp hu_in_diff0]
        have hsq1 : ((u_in - u₀) 1) ^ 2 ≤ t ^ 2 := by
          change (u_in 1 - u₀ 1) ^ 2 ≤ t ^ 2
          nlinarith [abs_le.mp hu_in_diff1]
        have hsq2 : ((u_in - u₀) 2) ^ 2 = 0 := by
          change (u_in 2 - u₀ 2) ^ 2 = 0
          rw [hu_in_2]; ring
        have hnsq := hNormSq_R3 (u_in - u₀)
        have hnn : 0 ≤ ‖u_in - u₀‖ := norm_nonneg _
        have hle : ‖u_in - u₀‖ ≤ 2 * t := by nlinarith
        linarith
      have hGu_in_V : G u_in ∈ V := hη_ball u_in hu_in_loc hu_in_dist
      have hGu_in_pos : 0 < (G u_in) 2 := by
        have h0le : 0 ≤ (G u_in) 2 := (hBdry_G u_in hu_in_loc).1
        rcases lt_or_eq_of_le h0le with hpos | hzero
        · exact hpos
        · exfalso
          have hm1 : max (|u_in 0|) (|u_in 1|) = 1 := (hBdry_G u_in hu_in_loc).2.mp hzero.symm
          have hm_le : max (|u_in 0|) (|u_in 1|) ≤ 1 - t := max_le hu_in_abs0 hu_in_abs1
          linarith
      have hInter : (U_plus ∩ O₁).Nonempty :=
        ⟨G u_in, ⟨hGu_in_V, hGu_in_pos⟩, ⟨u_in, hu_in_open, rfl⟩⟩
      have hUplus_sub : U_plus ⊆ G '' X_loc :=
        (hPreconn_Uplus.subset_left_of_subset_union hOpen_O1 hOpen_O2 hDisj_O12 hCover hInter).trans
          (Set.image_mono interior_subset)
      have hClos_sub : closure U_plus ⊆ G '' X_loc :=
        (IsClosed.closure_subset_iff hClosed_Gimg).mpr hUplus_sub
      refine ⟨V, Metric.isOpen_ball, Metric.mem_ball_self hm₀_pos, ?_⟩
      intro x ⟨hxV, hx2_nonneg⟩
      apply hClos_sub
      rw [Metric.mem_closure_iff]
      intro ε hε_pos
      have hd_lt : dist x x₀ < m₀ := Metric.mem_ball.mp hxV
      let s : ℝ := min (ε / 2) ((m₀ - dist x x₀) / 2)
      have hs_pos : 0 < s := lt_min (by linarith) (by linarith)
      have hs_lt_ε : s < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hs_lt_rem : s < m₀ - dist x x₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      let y : R3 := x + BraidClosure.mkR3 0 0 s
      have hdist_xy : dist x y = s := by
        rw [dist_eq_norm]
        have hsub : x - y = -(BraidClosure.mkR3 0 0 s) := by dsimp [y]; abel
        rw [hsub, norm_neg]
        have hnsq := hNormSq_R3 (BraidClosure.mkR3 0 0 s)
        rw [hMk0, hMk1, hMk2] at hnsq
        have hnn : 0 ≤ ‖BraidClosure.mkR3 0 0 s‖ := norm_nonneg _
        nlinarith
      have hy_V : y ∈ V := by
        rw [Metric.mem_ball]
        have htri : dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
        rw [dist_comm y x, hdist_xy] at htri
        linarith
      have hy_pos : 0 < y 2 := by
        change 0 < x 2 + (BraidClosure.mkR3 0 0 s) 2
        rw [hMk2]
        linarith
      exact ⟨y, ⟨hy_V, hy_pos⟩, by linarith⟩

  
  have hRelOpen : ∀ c : ℝ, 0 < c → c < 1 →
      ∀ u₀ ∈ closedCube3 1, |u₀ 2| < c →
      ∃ W : Set (Fin M₂_ext.n → ℝ),
        IsOpen W ∧ E_Δ u₀ ∈ W ∧
        M₂_ext.carrier ∩ W ⊆ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < c} := by
    intro c _hc0 hc1 u₀ hu₀ hu₀2_lt
    let w₀ : Fin M₂_ext.n → ℝ := E_Δ u₀
    have hw₀_car : w₀ ∈ M₂_ext.carrier := hEΔ_sub ⟨u₀, hu₀, rfl⟩
    have hex_v₀ : ∃ v₀ : Fin M₂_ext.n, 0 < w₀ v₀ := by
      rcases hw₀_car with ⟨t₀, _, hwt₀⟩
      by_contra h_none
      have h_all : ∀ i : Fin M₂_ext.n, w₀ i ≤ 0 :=
        fun i => le_of_not_gt (fun hi => h_none ⟨i, hi⟩)
      have hsum_le : ∑ i : Fin M₂_ext.n, w₀ i ≤ 0 :=
        Finset.sum_nonpos (fun i _ => h_all i)
      linarith [hwt₀.2.1]
    obtain ⟨v₀, hw₀_pos⟩ := hex_v₀
    have hCont_ev : ContinuousOn (fun u : R3 => (E_Δ u) v₀) (closedCube3 1) :=
      (continuous_apply v₀).comp_continuousOn hEΔ_pa.1
    obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ :=
      Metric.continuousOn_iff.mp hCont_ev u₀ hu₀ (w₀ v₀) hw₀_pos
    let δ : ℝ := min (δ₀ / 4) ((c - |u₀ 2|) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_le_δ₀ : δ ≤ δ₀ / 4 := min_le_left _ _
    have hδ_le_c : δ ≤ (c - |u₀ 2|) / 2 := min_le_right _ _
    obtain ⟨hComp_loc, hPart_loc, hu₀_loc, hProps_loc, hCases_loc⟩ :=
      hClampedBox u₀ c δ hu₀ hu₀2_lt hc1 hδ_pos hδ_le_c
    let a := BraidClosure.mkR3 (max (-1) (u₀ 0 - δ)) (max (-1) (u₀ 1 - δ)) (u₀ 2 - δ)
    let b := BraidClosure.mkR3 (min 1 (u₀ 0 + δ)) (min 1 (u₀ 1 + δ)) (u₀ 2 + δ)
    let X_loc := closedBox3 a b
    have hSub_loc : X_loc ⊆ closedCube3 1 := fun u hu => (hProps_loc u hu).1
    have hPos_loc : ∀ u ∈ X_loc, 0 < (E_Δ u) v₀ := by
      intro u hu
      obtain ⟨hu_cube, _, hu_norm⟩ := hProps_loc u hu
      have hdist : dist u u₀ < δ₀ := by
        rw [dist_eq_norm]
        linarith
      have hval := hδ₀_ball u hu_cube hdist
      rw [Real.dist_eq] at hval
      linarith [(abs_lt.mp hval).1]
    have hMax_le1 : max (|u₀ 0|) (|u₀ 1|) ≤ 1 := max_le (hu₀ 0) (hu₀ 1)
    rcases lt_or_eq_of_le hMax_le1 with hMax_lt | hMax_eq
    · have hex_chart : ∃ (φ : (Fin M₂_ext.n → ℝ) → R3) (ψ : R3 → (Fin M₂_ext.n → ℝ)),
          ContinuousOn φ (M₂_ext.closedStar v₀) ∧
          (∀ t ∈ M₂_ext.tets, v₀ ∈ zhTetFinset t →
            IsPiecewiseAffineMapOn stdTetSet3 (φ ∘ zhStdTetEmbed M₂_ext.n t)) ∧
          (∀ w ∈ M₂_ext.closedStar v₀, ψ (φ w) = w) := by
        by_cases hb : ∃ f : Finset (Fin M₂_ext.n), M₂_ext.isBdryFace f ∧ v₀ ∈ f
        · obtain ⟨φ, ψ, hCφ, _, hPAt, _, _, hLeft, _⟩ := (hMan.2.2.2.2.2.2 v₀).2 hb
          exact ⟨φ, ψ, hCφ, hPAt, hLeft⟩
        · have hnb : ∀ f : Finset (Fin M₂_ext.n), M₂_ext.isBdryFace f → v₀ ∉ f :=
            fun f hf hv => hb ⟨f, hf, hv⟩
          obtain ⟨φ, ψ, hCφ, _, hPAt, _, _, hLeft, _⟩ := (hMan.2.2.2.2.2.2 v₀).1 hnb
          exact ⟨φ, ψ, hCφ, hPAt, hLeft⟩
      obtain ⟨φ, ψ, hCont_φ, hPA_star, hLeft_φ⟩ := hex_chart
      obtain ⟨hMaps_star, hPA_G⟩ :=
        hStarPA v₀ φ X_loc [boxPolyCell a b] hCont_φ hPA_star hComp_loc hPart_loc hSub_loc hPos_loc
      have hInj_G : Set.InjOn (φ ∘ E_Δ) X_loc := by
        intro u₁ hu₁ u₂ hu₂ hEq
        have hEeq : E_Δ u₁ = E_Δ u₂ := by
          calc E_Δ u₁ = ψ (φ (E_Δ u₁)) := (hLeft_φ _ (hMaps_star hu₁)).symm
            _ = ψ (φ (E_Δ u₂)) := congrArg ψ hEq
            _ = E_Δ u₂ := hLeft_φ _ (hMaps_star hu₂)
        exact hEΔ_inj (hSub_loc hu₁) (hSub_loc hu₂) hEeq
      obtain ⟨V, hOpenV, hφw₀_V, hV_sub⟩ := (hCases_loc (φ ∘ E_Δ) hPA_G hInj_G).1 hMax_lt
      obtain ⟨W_amb, hOpen_Wamb, hw₀_Wamb, hWamb_sub⟩ :=
        continuousOn_iff.mp hCont_φ w₀ (hMaps_star hu₀_loc) V hOpenV hφw₀_V
      let W : Set (Fin M₂_ext.n → ℝ) := {w | 0 < w v₀} ∩ W_amb
      have hOpen_W : IsOpen W :=
        (isOpen_lt continuous_const (continuous_apply v₀)).inter hOpen_Wamb
      refine ⟨W, hOpen_W, ⟨hw₀_pos, hw₀_Wamb⟩, ?_⟩
      rintro w ⟨hw_car, hw_pos, hw_Wamb⟩
      have hw_star : w ∈ M₂_ext.closedStar v₀ := hCarrier_pos_star hw_car hw_pos
      have hφw_V : φ w ∈ V := hWamb_sub ⟨hw_Wamb, hw_star⟩
      rcases hV_sub hφw_V with ⟨u, hu_loc, hφEq⟩
      have hw_eq : E_Δ u = w := by
        calc E_Δ u = ψ (φ (E_Δ u)) := (hLeft_φ _ (hMaps_star hu_loc)).symm
          _ = ψ (φ w) := congrArg ψ hφEq
          _ = w := hLeft_φ _ hw_star
      exact ⟨u, ⟨(hProps_loc u hu_loc).1, (hProps_loc u hu_loc).2.1⟩, hw_eq⟩
    · have hw₀_bdry : w₀ ∈ M₂_ext.bdryCarrier := (hEΔ_bdry u₀ hu₀).mpr hMax_eq
      have hb : ∃ f : Finset (Fin M₂_ext.n), M₂_ext.isBdryFace f ∧ v₀ ∈ f := by
        rcases hw₀_bdry with ⟨f, hf_bdry, hwf⟩
        refine ⟨f, hf_bdry, ?_⟩
        by_contra hv_not
        linarith [hwf.2.2 v₀ hv_not]
      obtain ⟨φ, ψ, hCont_φ, _, hPA_star, hMaps_Hplus, _, hLeft_φ, _, _, hImg_bdry, _⟩ :=
        (hMan.2.2.2.2.2.2 v₀).2 hb
      obtain ⟨hMaps_star, hPA_G⟩ :=
        hStarPA v₀ φ X_loc [boxPolyCell a b] hCont_φ hPA_star hComp_loc hPart_loc hSub_loc hPos_loc
      have hInj_G : Set.InjOn (φ ∘ E_Δ) X_loc := by
        intro u₁ hu₁ u₂ hu₂ hEq
        have hEeq : E_Δ u₁ = E_Δ u₂ := by
          calc E_Δ u₁ = ψ (φ (E_Δ u₁)) := (hLeft_φ _ (hMaps_star hu₁)).symm
            _ = ψ (φ (E_Δ u₂)) := congrArg ψ hEq
            _ = E_Δ u₂ := hLeft_φ _ (hMaps_star hu₂)
        exact hEΔ_inj (hSub_loc hu₁) (hSub_loc hu₂) hEeq
      have hBdry_star : ∀ w ∈ M₂_ext.closedStar v₀,
          0 ≤ (φ w) 2 ∧ ((φ w) 2 = 0 ↔ w ∈ M₂_ext.bdryCarrier) := by
        intro w hw_star
        have hw_Hp := hMaps_Hplus hw_star
        refine ⟨hw_Hp.2, ?_⟩
        constructor
        · intro hφ2_zero
          have hmem_rhs : φ w ∈ {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} := ⟨hw_Hp.1, hφ2_zero⟩
          rw [← hImg_bdry] at hmem_rhs
          rcases hmem_rhs with ⟨w', ⟨hw'_star, hw'_bdry⟩, hφ_eq⟩
          have hw_eq : w' = w := by
            calc w' = ψ (φ w') := (hLeft_φ _ hw'_star).symm
              _ = ψ (φ w) := congrArg ψ hφ_eq
              _ = w := hLeft_φ _ hw_star
          exact hw_eq ▸ hw'_bdry
        · intro hw_bd
          have hmem : φ w ∈ φ '' (M₂_ext.closedStar v₀ ∩ M₂_ext.bdryCarrier) :=
            ⟨w, ⟨hw_star, hw_bd⟩, rfl⟩
          rw [hImg_bdry] at hmem
          exact hmem.2
      have hBdry_G : ∀ u ∈ X_loc,
          0 ≤ ((φ ∘ E_Δ) u) 2 ∧ (((φ ∘ E_Δ) u) 2 = 0 ↔ max (|u 0|) (|u 1|) = 1) := by
        intro u hu
        have h1 := hBdry_star (E_Δ u) (hMaps_star hu)
        exact ⟨h1.1, h1.2.trans (hEΔ_bdry u (hSub_loc hu))⟩
      obtain ⟨V, hOpenV, hφw₀_V, hV_sub⟩ :=
        (hCases_loc (φ ∘ E_Δ) hPA_G hInj_G).2 hMax_eq hBdry_G
      obtain ⟨W_amb, hOpen_Wamb, hw₀_Wamb, hWamb_sub⟩ :=
        continuousOn_iff.mp hCont_φ w₀ (hMaps_star hu₀_loc) V hOpenV hφw₀_V
      let W : Set (Fin M₂_ext.n → ℝ) := {w | 0 < w v₀} ∩ W_amb
      have hOpen_W : IsOpen W :=
        (isOpen_lt continuous_const (continuous_apply v₀)).inter hOpen_Wamb
      refine ⟨W, hOpen_W, ⟨hw₀_pos, hw₀_Wamb⟩, ?_⟩
      rintro w ⟨hw_car, hw_pos, hw_Wamb⟩
      have hw_star : w ∈ M₂_ext.closedStar v₀ := hCarrier_pos_star hw_car hw_pos
      have hφw_V : φ w ∈ V := hWamb_sub ⟨hw_Wamb, hw_star⟩
      have hφw_nonneg : 0 ≤ (φ w) 2 := (hMaps_Hplus hw_star).2
      rcases hV_sub ⟨hφw_V, hφw_nonneg⟩ with ⟨u, hu_loc, hφEq⟩
      have hw_eq : E_Δ u = w := by
        calc E_Δ u = ψ (φ (E_Δ u)) := (hLeft_φ _ (hMaps_star hu_loc)).symm
          _ = ψ (φ w) := congrArg ψ hφEq
          _ = w := hLeft_φ _ hw_star
      exact ⟨u, ⟨(hProps_loc u hu_loc).1, (hProps_loc u hu_loc).2.1⟩, hw_eq⟩

  
  have hCompact_carrier : IsCompact M₂_ext.carrier := by
    have hComp_simp : ∀ s : Finset (Fin M₂_ext.n), IsCompact (zhSimplexCarrier M₂_ext.n s) := by
      intro s
      have hComp_box : IsCompact (Set.univ.pi (fun _ : Fin M₂_ext.n => Set.Icc (0 : ℝ) 1)) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have hCl_simp : IsClosed (zhSimplexCarrier M₂_ext.n s) := by
        have hEq : zhSimplexCarrier M₂_ext.n s =
            (⋂ i : Fin M₂_ext.n, {w : Fin M₂_ext.n → ℝ | 0 ≤ w i}) ∩
            ({w : Fin M₂_ext.n → ℝ | ∑ i : Fin M₂_ext.n, w i = 1} ∩
             ⋂ i : Fin M₂_ext.n, ⋂ (_ : i ∉ s), {w : Fin M₂_ext.n → ℝ | w i = 0}) := by
          ext w
          simp [zhSimplexCarrier]
        rw [hEq]
        exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          ((isClosed_eq (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i))
              continuous_const).inter
            (isClosed_iInter fun i => isClosed_iInter fun _ =>
              isClosed_eq (continuous_apply i) continuous_const))
      refine IsCompact.of_isClosed_subset hComp_box hCl_simp ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      have hle : w i ≤ ∑ j : Fin M₂_ext.n, w j :=
        Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      linarith [hw.2.1]
    have hEq_car : M₂_ext.carrier =
        ⋃ t ∈ M₂_ext.tets.toFinset, zhSimplexCarrier M₂_ext.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq_car]
    exact M₂_ext.tets.toFinset.isCompact_biUnion (fun t _ => hComp_simp (zhTetFinset t))

  have hCompl_props : ∀ c : ℝ, 0 < c → c < 1 →
      let C_c := M₂_ext.carrier \ (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < c})
      IsClosed C_c ∧ IsCompact C_c ∧ C_c.Nonempty := by
    intro c hc0 hc1 C_c
    let D_c : Set R3 := {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < c}
    let W_of : ∀ u₀ : R3, u₀ ∈ D_c → Set (Fin M₂_ext.n → ℝ) :=
      fun u₀ hu₀ => Classical.choose (hRelOpen c hc0 hc1 u₀ hu₀.1 hu₀.2)
    have hW_spec : ∀ (u₀ : R3) (hu₀ : u₀ ∈ D_c),
        IsOpen (W_of u₀ hu₀) ∧ E_Δ u₀ ∈ W_of u₀ hu₀ ∧
        M₂_ext.carrier ∩ W_of u₀ hu₀ ⊆ E_Δ '' D_c :=
      fun u₀ hu₀ => Classical.choose_spec (hRelOpen c hc0 hc1 u₀ hu₀.1 hu₀.2)
    let U_c : Set (Fin M₂_ext.n → ℝ) := ⋃ (u₀ : R3) (hu₀ : u₀ ∈ D_c), W_of u₀ hu₀
    have hOpen_Uc : IsOpen U_c :=
      isOpen_iUnion fun u₀ => isOpen_iUnion fun hu₀ => (hW_spec u₀ hu₀).1
    have hEq_diff : C_c = M₂_ext.carrier \ U_c := by
      ext w
      constructor
      · rintro ⟨hw_car, hw_not_O⟩
        refine ⟨hw_car, ?_⟩
        intro hw_U
        rcases Set.mem_iUnion.mp hw_U with ⟨u₀, hw_U'⟩
        rcases Set.mem_iUnion.mp hw_U' with ⟨hu₀, hw_W⟩
        exact hw_not_O ((hW_spec u₀ hu₀).2.2 ⟨hw_car, hw_W⟩)
      · rintro ⟨hw_car, hw_not_U⟩
        refine ⟨hw_car, ?_⟩
        rintro ⟨u₀, hu₀, rfl⟩
        exact hw_not_U (Set.mem_iUnion.mpr ⟨u₀, Set.mem_iUnion.mpr ⟨hu₀, (hW_spec u₀ hu₀).2.1⟩⟩)
    have hCl_Cc : IsClosed C_c := by
      rw [hEq_diff]
      exact hCompact_carrier.isClosed.sdiff hOpen_Uc
    have hComp_Cc : IsCompact C_c :=
      IsCompact.of_isClosed_subset hCompact_carrier hCl_Cc Set.sdiff_subset
    let u_top : R3 := BraidClosure.mkR3 0 0 1
    have hu_top : u_top ∈ closedCube3 1 := by
      refine hFin3_all ?_ ?_ ?_ <;> simp [u_top, BraidClosure.mkR3]
    have hNe_Cc : C_c.Nonempty := by
      refine ⟨E_Δ u_top, hEΔ_sub ⟨u_top, hu_top, rfl⟩, ?_⟩
      rintro ⟨u', ⟨hu'_cube, hu'2_lt⟩, hEq⟩
      have hu'_eq : u' = u_top := hEΔ_inj hu'_cube hu_top hEq
      have hu_top2 : u_top 2 = 1 := hMk2 0 0 1
      rw [hu'_eq, hu_top2, abs_one] at hu'2_lt
      linarith
    exact ⟨hCl_Cc, hComp_Cc, hNe_Cc⟩

  have hBandSep : ∀ b c : ℝ, 0 ≤ b → b < c → c < 1 →
      ∃ d : ℝ, 0 < d ∧
        ∀ w₁ ∈ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ b},
        ∀ w₂ ∈ M₂_ext.carrier \ (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < c}),
          d ≤ ‖w₁ - w₂‖ := by
    intro b c hb0 hbc hc1
    have hc0 : 0 < c := lt_of_le_of_lt hb0 hbc
    let S_b : Set R3 := {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ b}
    let K_b : Set (Fin M₂_ext.n → ℝ) := E_Δ '' S_b
    let C_c : Set (Fin M₂_ext.n → ℝ) :=
      M₂_ext.carrier \ (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < c})
    have hCl_Sb : IsClosed S_b :=
      hClosedCube1.inter (isClosed_le (hCont_coord 2).abs continuous_const)
    have hComp_Sb : IsCompact S_b :=
      IsCompact.of_isClosed_subset hCompactCube1 hCl_Sb (fun _ h => h.1)
    have hComp_Kb : IsCompact K_b :=
      hComp_Sb.image_of_continuousOn (hEΔ_pa.1.mono (fun _ h => h.1))
    have h0_Sb : (0 : R3) ∈ S_b := by
      refine ⟨fun i => ?_, ?_⟩
      · change |(0 : ℝ)| ≤ 1; norm_num
      · change |(0 : ℝ)| ≤ b; simpa using hb0
    have hNe_Kb : K_b.Nonempty := ⟨E_Δ 0, 0, h0_Sb, rfl⟩
    obtain ⟨_, hComp_Cc, hNe_Cc⟩ := hCompl_props c hc0 hc1
    obtain ⟨⟨w₁₀, w₂₀⟩, ⟨hw₁₀, hw₂₀⟩, hMin⟩ :=
      (hComp_Kb.prod hComp_Cc).exists_isMinOn (hNe_Kb.prod hNe_Cc)
        (continuous_fst.sub continuous_snd).norm.continuousOn
    have hMin' := isMinOn_iff.mp hMin
    have hne : w₁₀ ≠ w₂₀ := by
      intro hEq
      rcases hw₁₀ with ⟨u, ⟨hu_cube, hu_le⟩, rfl⟩
      rw [← hEq] at hw₂₀
      exact hw₂₀.2 ⟨u, ⟨hu_cube, lt_of_le_of_lt hu_le hbc⟩, rfl⟩
    refine ⟨‖w₁₀ - w₂₀‖, norm_sub_pos_iff.mpr hne, ?_⟩
    intro w₁ hw₁ w₂ hw₂
    exact hMin' (w₁, w₂) ⟨hw₁, hw₂⟩

  have hCl_half : IsClosed (M₂_ext.carrier \ (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 1 / 2})) :=
    (hCompl_props (1 / 2) (by norm_num) (by norm_num)).1
  obtain ⟨d₁, hd₁_pos, hd₁_sep⟩ := hBandSep (5 / 8) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨d₂, hd₂_pos, hd₂_sep⟩ := hBandSep (1 / 2) (5 / 8) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨min d₁ d₂, hCl_half, lt_min hd₁_pos hd₂_pos, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂
    exact le_trans (min_le_left d₁ d₂) (hd₁_sep w₁ hw₁ w₂ hw₂)
  · intro w₁ hw₁ w₂ hw₂
    rw [norm_sub_rev w₁ w₂]
    exact le_trans (min_le_right d₁ d₂) (hd₂_sep w₂ hw₂ w₁ hw₁)


theorem mhe_handle_rel_open_and_cap_pyramid_cells : PAOpenAndSubPartitionProp →
    ∀ (W₁₁ M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
      (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
      (E_Δ : R3 → (Fin M₂_ext.n → ℝ))
      (r₂ r₃ : ℝ),
      3 / 8 < r₂ →
      r₂ < r₃ →
      r₃ < 1 / 2 →
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₂_ext →
      Set.InjOn ι₂_ext M₂_ext.carrier →
      ι₂_ext '' M₂_ext.carrier ⊆ W₁₁.carrier →
      Disjoint (ι₂_ext '' M₂_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      IsClosed T_mer →
      IsClosed S_mid₂ →
      Disjoint T_mer S_mid₂ →
      M₂_ext.bdryCarrier = T_mer ∪ S_mid₂ →
      wtHasOuterShell12 W₁₁ M₂_ext t₀ ι₂_ext S_mid₂ r₂ r₃ v_r2₂ v_r3₂ →
      IsZHChartPAOn (closedCube3 1) E_Δ →
      Set.InjOn E_Δ (closedCube3 1) →
      E_Δ '' closedCube3 1 ⊆ M₂_ext.carrier →
      (∀ u ∈ closedCube3 1, E_Δ u ∈ M₂_ext.bdryCarrier ↔ max (|u 0|) (|u 1|) = 1) →
      (∀ u ∈ closedCube3 1, max (|u 0|) (|u 1|) = 1 → E_Δ u ∈ T_mer) →
      ∃ (α_gap d_buf : ℝ) (cells_E' : List PolyCell3),
        IsMHEPreparedHandleData W₁₁ M₂_ext t₀ ι₂_ext E_Δ r₂ r₃ α_gap d_buf cells_E' :=
by
  intro hPA W₁₁ M₂_ext t₀ ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ E_Δ r₂ r₃
    hr₂_gt hr₂_lt_r₃ hr₃_lt hMan_W ht₀ hMan_M2ext hInj_ι2ext hM2_sub_W
    hDisj_M2ext_r2 _hCl_Tmer _hCl_Smid2 hDisj_TmerS2 hBdry_M2ext hOuterShell2
    hEΔ_pa hEΔ_inj hEΔ_sub hEΔ_bdry hEΔ_rim
  have hRefiner := static_tet_and_pyramid_cone_star_charts.2.2
  obtain ⟨α_gap, hα1, hα2, hα3, hα4⟩ :=
    mhe_shell12_collar_and_alpha_gap W₁₁ M₂_ext t₀ ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ E_Δ r₂ r₃
      hr₂_gt hr₂_lt_r₃ hr₃_lt hMan_W.2.2.1 ht₀ hInj_ι2ext hM2_sub_W hDisj_M2ext_r2
      hDisj_TmerS2 hBdry_M2ext hOuterShell2 hEΔ_pa.1 hEΔ_sub hEΔ_bdry hEΔ_rim
  obtain ⟨hCap9, hConeAff⟩ := mhe_cap_unfold_bijection_margin_and_affinity
  obtain ⟨cells_E', hPart_E', hCells_E'⟩ :=
    mhe_handle_single_tet_and_aligned_cells hRefiner hConeAff M₂_ext E_Δ
      hMan_M2ext.2.2.1 hEΔ_pa hEΔ_inj hEΔ_sub
  have hLift_E' : ∀ H ∈ cells_E',
      ∃ (t_H : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n)
        (M_H : R3 →ᵃ[ℝ] R3),
        t_H ∈ M₂_ext.tets ∧
        M_H '' polyCellSet H ⊆ stdTetSet3 ∧
        (∀ u ∈ polyCellSet H, E_Δ u = zhStdTetEmbed M₂_ext.n t_H (M_H u)) := by
    intro H hH
    obtain ⟨t_H, M_H, _M_H_inv, ht_H, _hL, _hR, hSub, hEq⟩ := (hCells_E' H hH).2.2.2
    exact ⟨t_H, M_H, ht_H, hSub, hEq⟩
  obtain ⟨d_buf, hCl_half, hd_pos, hd_sep1, hd_sep2⟩ :=
    mhe_proper_handle_rel_open_and_dbuf hPA hRefiner M₂_ext E_Δ cells_E'
      hMan_M2ext hEΔ_pa hEΔ_inj hEΔ_sub hEΔ_bdry hPart_E' hLift_E'
  exact ⟨α_gap, d_buf, cells_E', hα1, hα2, hα3, hα4,
    hCl_half, hd_pos, hd_sep1, hd_sep2, hCap9, hPart_E', hCells_E'⟩


theorem mhe_poly_cell_split_many_and_clopen_full : ∀ (M : ZHCombMan3)
      (extraPlanes : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List (R3 × ℝ)),
      (∀ (γ₀ : ℝ → (Fin M.n → ℝ)),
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
      IsZHOrientablePLMan3 M →
      IsPreconnected M.carrier →
      M.bdryCarrier.Nonempty →
      ∃ (T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
        (φ_star : Fin M.n → (Fin M.n → ℝ) → R3)
        (cells'_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3),
        ZHClopenStarChartSpec M T₀ M.carrier φ_star cells'_vt ∧
        (∀ t ∈ M.tets, t ∈ T₀) ∧
        (∀ t ∈ T₀, ∀ v ∈ zhTetFinset t, ∀ H' ∈ cells'_vt v t, ∀ p ∈ extraPlanes t,
          (∀ q ∈ polyCellSet H', inner ℝ p.1 q ≤ p.2) ∨
          (∀ q ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 q)) :=
by
  classical
  intro M extraPlanes hLoopClopen _hMan_M hPre_M hBdry_ne

  
  let R_disj : PolyCell3 → PolyCell3 → Prop :=
    fun A B => Disjoint (interior (polyCellSet A)) (interior (polyCellSet B))

  have hPairwise_iff : ∀ L : List PolyCell3,
      (∀ i j : Fin L.length, i ≠ j → R_disj L[i] L[j]) ↔ List.Pairwise R_disj L := by
    intro L
    rw [List.pairwise_iff_getElem]
    constructor
    · intro h a b ha hb hab
      have hne : (⟨a, ha⟩ : Fin L.length) ≠ ⟨b, hb⟩ := by
        intro heq
        exact Nat.ne_of_lt hab (congrArg Fin.val heq)
      simpa [Fin.getElem_fin] using h ⟨a, ha⟩ ⟨b, hb⟩ hne
    · intro h i j hij
      have hval : i.val ≠ j.val := Fin.val_ne_of_ne hij
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · simpa [Fin.getElem_fin] using h i.val j.val i.isLt j.isLt hlt
      · exact (by simpa [Fin.getElem_fin] using h j.val i.val j.isLt i.isLt hgt :
          R_disj L[j] L[i]).symm

  have hCellAppend_iff : ∀ (H : PolyCell3) (q : R3 × ℝ) (z : R3),
      z ∈ polyCellSet (H ++ [q]) ↔ z ∈ polyCellSet H ∧ inner ℝ q.1 z ≤ q.2 := by
    intro H q z
    simp only [polyCellSet, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
    constructor
    · intro hz
      exact ⟨fun r hr => hz r (Or.inl hr), hz q (Or.inr rfl)⟩
    · rintro ⟨hzH, hzq⟩ r (hr | rfl)
      · exact hzH r hr
      · exact hzq

  have hStrictInt : ∀ (H : PolyCell3) (q : R3 × ℝ),
      q.1 ≠ 0 →
      ∀ x₀ ∈ interior (polyCellSet H),
      ∀ x ∈ polyCellSet H,
        inner ℝ q.1 x < q.2 →
        (interior (polyCellSet (H ++ [q]))).Nonempty := by
    intro H q hq_ne x₀ hx₀ x hx hlt_q
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    have hr_sub : Metric.ball x₀ r ⊆ polyCellSet H := hr_ball.trans interior_subset
    have hq_norm_pos : 0 < ‖q.1‖ := norm_pos_iff.mpr hq_ne
    have hq_norm_ne : ‖q.1‖ ≠ 0 := ne_of_gt hq_norm_pos
    let Δ : ℝ := q.2 - inner ℝ q.1 x
    have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith
    let M_bd : ℝ := |inner ℝ q.1 (x₀ - x)| + 1
    have hM_pos : 0 < M_bd := by
      dsimp [M_bd]
      linarith [abs_nonneg (inner ℝ q.1 (x₀ - x))]
    have h2M_pos : 0 < 2 * M_bd := by linarith
    let t : ℝ := min (1 / 2) (Δ / (2 * M_bd))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hΔ_pos h2M_pos)
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_div : t ≤ Δ / (2 * M_bd) := min_le_right _ _
    have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
    have h1t_nonneg : 0 ≤ 1 - t := by linarith
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    let z_t : R3 := (1 - t) • x + t • x₀
    have hz_eq : z_t = x + t • (x₀ - x) := by
      dsimp [z_t]
      rw [sub_smul, smul_sub, one_smul]
      abel
    have hz_inner : inner ℝ q.1 z_t < q.2 - Δ / 2 := by
      rw [hz_eq, inner_add_right, inner_smul_right]
      have h_abs : inner ℝ q.1 (x₀ - x) < M_bd := by
        dsimp [M_bd]
        linarith [le_abs_self (inner ℝ q.1 (x₀ - x))]
      have ht_mul_lt : t * inner ℝ q.1 (x₀ - x) < t * M_bd :=
        mul_lt_mul_of_pos_left h_abs ht_pos
      have ht_mul_le : t * (2 * M_bd) ≤ Δ := (le_div_iff₀ h2M_pos).mp ht_le_div
      dsimp [Δ] at ht_mul_le ⊢
      linarith
    let ρ : ℝ := min (t * r) (Δ / (4 * ‖q.1‖))
    have hρ_pos : 0 < ρ :=
      lt_min (mul_pos ht_pos hr_pos) (div_pos hΔ_pos (by linarith))
    have hρ_le_tr : ρ ≤ t * r := min_le_left _ _
    have hρ_le_q : ρ ≤ Δ / (4 * ‖q.1‖) := min_le_right _ _
    have hBall_sub : Metric.ball z_t ρ ⊆ polyCellSet (H ++ [q]) := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      let w : R3 := x₀ + t⁻¹ • (y - z_t)
      have hw_ball : w ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hw_sub : w - x₀ = t⁻¹ • (y - z_t) := add_sub_cancel_left x₀ _
        rw [hw_sub, norm_smul, Real.norm_of_nonneg (le_of_lt (inv_pos.mpr ht_pos))]
        have hlt1 : t⁻¹ * ‖y - z_t‖ < t⁻¹ * (t * r) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le hy hρ_le_tr) (inv_pos.mpr ht_pos)
        rwa [inv_mul_cancel_left₀ ht_ne r] at hlt1
      have hw_H : w ∈ polyCellSet H := hr_sub hw_ball
      have hy_comb : y = (1 - t) • x + t • w := by
        dsimp [w, z_t]
        rw [smul_add, smul_smul, mul_inv_cancel₀ ht_ne, one_smul, ← add_assoc, add_sub_cancel]
      rw [hCellAppend_iff]
      refine ⟨?_, ?_⟩
      · intro p' hp'_H
        rw [hy_comb, inner_add_right, inner_smul_right, inner_smul_right]
        have hx_p := hx p' hp'_H
        have hw_p := hw_H p' hp'_H
        calc (1 - t) * inner ℝ p'.1 x + t * inner ℝ p'.1 w
            ≤ (1 - t) * p'.2 + t * p'.2 :=
              add_le_add (mul_le_mul_of_nonneg_left hx_p h1t_nonneg)
                (mul_le_mul_of_nonneg_left hw_p ht_nonneg)
          _ = p'.2 := by ring
      · have hy_split : y = z_t + (y - z_t) := (add_sub_cancel z_t y).symm
        have h_diff_le : inner ℝ q.1 (y - z_t) ≤ ‖q.1‖ * ‖y - z_t‖ :=
          real_inner_le_norm q.1 (y - z_t)
        have h_norm_lt : ‖q.1‖ * ‖y - z_t‖ < ‖q.1‖ * (Δ / (4 * ‖q.1‖)) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le hy hρ_le_q) hq_norm_pos
        have h_simp : ‖q.1‖ * (Δ / (4 * ‖q.1‖)) = Δ / 4 := by
          field_simp [hq_norm_ne]
        have hy_inner : inner ℝ q.1 y < q.2 := by
          calc inner ℝ q.1 y
              = inner ℝ q.1 z_t + inner ℝ q.1 (y - z_t) := by
                conv_lhs => rw [hy_split]
                exact inner_add_right q.1 z_t (y - z_t)
            _ < (q.2 - Δ / 2) + Δ / 4 := by linarith
            _ < q.2 := by linarith
        exact le_of_lt hy_inner
    exact ⟨z_t, interior_maximal hBall_sub Metric.isOpen_ball (Metric.mem_ball_self hρ_pos)⟩

  have hSplitSingle : ∀ (p : R3 × ℝ) (H : PolyCell3),
      (interior (polyCellSet H)).Nonempty →
      let L_H := ocSplitPolyCellByPlane p H
      (∀ H' ∈ L_H, polyCellSet H' ⊆ polyCellSet H) ∧
      (∀ H' ∈ L_H, (interior (polyCellSet H')).Nonempty) ∧
      (∀ H' ∈ L_H,
        (∀ q ∈ polyCellSet H', inner ℝ p.1 q ≤ p.2) ∨
        (∀ q ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 q)) ∧
      List.Pairwise R_disj L_H ∧
      polyCellSet H = {x : R3 | ∃ H' ∈ L_H, x ∈ polyCellSet H'} := by
    intro p H hInt_H
    by_cases hp0 : p.1 = 0
    · have hSplitEq : ocSplitPolyCellByPlane p H = [H] := by
        simp [ocSplitPolyCellByPlane, hp0]
      dsimp only
      rw [hSplitEq]
      refine ⟨?_, ?_, ?_, List.pairwise_singleton R_disj H, ?_⟩
      · intro H' hH'
        rw [List.mem_singleton] at hH'
        subst hH'
        exact Set.Subset.rfl
      · intro H' hH'
        rw [List.mem_singleton] at hH'
        subst hH'
        exact hInt_H
      · intro H' hH'
        rw [List.mem_singleton] at hH'
        subst hH'
        rcases le_total (0 : ℝ) p.2 with h0le | hle0
        · left
          intro q _
          rw [hp0, inner_zero_left]
          exact h0le
        · right
          intro q _
          rw [hp0, inner_zero_left]
          exact hle0
      · ext x
        simp
    · have hSplitEq : ocSplitPolyCellByPlane p H =
          ([H ++ [p], H ++ [(-p.1, -p.2)]]).filter (fun H' =>
            @decide (interior (polyCellSet H')).Nonempty (Classical.propDecidable _)) := by
        simp [ocSplitPolyCellByPlane, hp0]
      dsimp only
      rw [hSplitEq]
      have hSub_parent : ∀ H' ∈ ([H ++ [p], H ++ [(-p.1, -p.2)]]).filter (fun H' =>
            @decide (interior (polyCellSet H')).Nonempty (Classical.propDecidable _)),
          polyCellSet H' ⊆ polyCellSet H := by
        intro H' hH' x hx
        rcases List.mem_filter.mp hH' with ⟨hMem2, _⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem2
        rcases hMem2 with rfl | rfl
        · exact ((hCellAppend_iff H p x).mp hx).1
        · exact ((hCellAppend_iff H (-p.1, -p.2) x).mp hx).1
      refine ⟨hSub_parent, ?_, ?_, ?_, ?_⟩
      · intro H' hH'
        rcases List.mem_filter.mp hH' with ⟨_, hDec⟩
        exact of_decide_eq_true hDec
      · intro H' hH'
        rcases List.mem_filter.mp hH' with ⟨hMem2, _⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem2
        rcases hMem2 with rfl | rfl
        · left
          intro q hq
          exact ((hCellAppend_iff H p q).mp hq).2
        · right
          intro q hq
          have hneg := ((hCellAppend_iff H (-p.1, -p.2) q).mp hq).2
          dsimp at hneg
          rw [inner_neg_left] at hneg
          linarith
      · refine List.Pairwise.filter _ ?_
        refine List.Pairwise.cons ?_ (List.pairwise_singleton R_disj _)
        intro B hB
        rw [List.mem_singleton] at hB
        subst B
        dsimp only [R_disj]
        rw [Set.disjoint_left]
        intro x hx_le hx_ge
        have hx_ge_set : x ∈ polyCellSet (H ++ [(-p.1, -p.2)]) := interior_subset hx_ge
        have hx_p_ge : p.2 ≤ inner ℝ p.1 x := by
          have hneg := ((hCellAppend_iff H (-p.1, -p.2) x).mp hx_ge_set).2
          dsimp at hneg
          rw [inner_neg_left] at hneg
          linarith
        obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_le
        have hp_norm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
        have hp_norm_ne : ‖p.1‖ ≠ 0 := ne_of_gt hp_norm_pos
        let δ : ℝ := ε / (2 * ‖p.1‖)
        have hδ_pos : 0 < δ := div_pos hε_pos (by linarith)
        let y : R3 := x + δ • p.1
        have hy_ball : y ∈ Metric.ball x ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hy_sub : y - x = δ • p.1 := add_sub_cancel_left x _
          rw [hy_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
          have hEq : δ * ‖p.1‖ = ε / 2 := by
            dsimp [δ]
            field_simp [hp_norm_ne]
          linarith
        have hy_le_set : y ∈ polyCellSet (H ++ [p]) := interior_subset (hε_ball hy_ball)
        have hy_p_le : inner ℝ p.1 y ≤ p.2 := ((hCellAppend_iff H p y).mp hy_le_set).2
        have hy_eval : inner ℝ p.1 y = inner ℝ p.1 x + δ * (‖p.1‖ * ‖p.1‖) := by
          dsimp [y]
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_mul_norm]
        have hpos_step : 0 < δ * (‖p.1‖ * ‖p.1‖) :=
          mul_pos hδ_pos (mul_pos hp_norm_pos hp_norm_pos)
        linarith
      · ext x
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hx
          obtain ⟨x₀, hx₀⟩ := hInt_H
          have hx₀_H : x₀ ∈ polyCellSet H := interior_subset hx₀
          have hneg_ne : (-p.1) ≠ 0 := neg_ne_zero.mpr hp0
          rcases lt_trichotomy (inner ℝ p.1 x) p.2 with hlt | heq | hgt
          · have hInt_le : (interior (polyCellSet (H ++ [p]))).Nonempty :=
              hStrictInt H p hp0 x₀ hx₀ x hx hlt
            refine ⟨H ++ [p], List.mem_filter.mpr ⟨by simp, decide_eq_true hInt_le⟩, ?_⟩
            exact (hCellAppend_iff H p x).mpr ⟨hx, le_of_lt hlt⟩
          · have hx_both_le : x ∈ polyCellSet (H ++ [p]) :=
              (hCellAppend_iff H p x).mpr ⟨hx, le_of_eq heq⟩
            have hx_both_ge : x ∈ polyCellSet (H ++ [(-p.1, -p.2)]) := by
              refine (hCellAppend_iff H (-p.1, -p.2) x).mpr ⟨hx, ?_⟩
              dsimp
              rw [inner_neg_left, heq]
            rcases lt_or_ge p.2 (inner ℝ p.1 x₀) with hx₀_gt | hx₀_le
            · have hx₀_neg : inner ℝ (-p.1) x₀ < -p.2 := by
                rw [inner_neg_left]; linarith
              have hInt_ge : (interior (polyCellSet (H ++ [(-p.1, -p.2)]))).Nonempty :=
                hStrictInt H (-p.1, -p.2) hneg_ne x₀ hx₀ x₀ hx₀_H hx₀_neg
              exact ⟨H ++ [(-p.1, -p.2)],
                List.mem_filter.mpr ⟨by simp, decide_eq_true hInt_ge⟩, hx_both_ge⟩
            · obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
              have hp_norm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
              have hp_norm_ne : ‖p.1‖ ≠ 0 := ne_of_gt hp_norm_pos
              let δ₀ : ℝ := r₀ / (2 * ‖p.1‖)
              have hδ₀_pos : 0 < δ₀ := div_pos hr₀_pos (by linarith)
              let x₁ : R3 := x₀ - δ₀ • p.1
              have hx₁_ball : x₁ ∈ Metric.ball x₀ r₀ := by
                rw [Metric.mem_ball, dist_eq_norm]
                have hx₁_sub : x₁ - x₀ = -(δ₀ • p.1) := sub_sub_cancel_left x₀ _
                rw [hx₁_sub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hδ₀_pos)]
                have hEq : δ₀ * ‖p.1‖ = r₀ / 2 := by
                  dsimp [δ₀]
                  field_simp [hp_norm_ne]
                linarith
              have hx₁_H : x₁ ∈ polyCellSet H := interior_subset (hr₀_ball hx₁_ball)
              have hx₁_lt : inner ℝ p.1 x₁ < p.2 := by
                have hEval : inner ℝ p.1 x₁ = inner ℝ p.1 x₀ - δ₀ * (‖p.1‖ * ‖p.1‖) := by
                  dsimp [x₁]
                  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_mul_norm]
                have hpos_step : 0 < δ₀ * (‖p.1‖ * ‖p.1‖) :=
                  mul_pos hδ₀_pos (mul_pos hp_norm_pos hp_norm_pos)
                linarith
              have hInt_le : (interior (polyCellSet (H ++ [p]))).Nonempty :=
                hStrictInt H p hp0 x₀ hx₀ x₁ hx₁_H hx₁_lt
              exact ⟨H ++ [p],
                List.mem_filter.mpr ⟨by simp, decide_eq_true hInt_le⟩, hx_both_le⟩
          · have hx_neg : inner ℝ (-p.1) x < -p.2 := by
              rw [inner_neg_left]; linarith
            have hInt_ge : (interior (polyCellSet (H ++ [(-p.1, -p.2)]))).Nonempty :=
              hStrictInt H (-p.1, -p.2) hneg_ne x₀ hx₀ x hx hx_neg
            refine ⟨H ++ [(-p.1, -p.2)],
              List.mem_filter.mpr ⟨by simp, decide_eq_true hInt_ge⟩, ?_⟩
            exact (hCellAppend_iff H (-p.1, -p.2) x).mpr ⟨hx, le_of_lt hx_neg⟩
        · rintro ⟨H', hH', hxH'⟩
          exact hSub_parent H' hH' hxH'

  have hSplitListAux : ∀ (p : R3 × ℝ) (L : List PolyCell3),
      (∀ H ∈ L, (interior (polyCellSet H)).Nonempty) →
      List.Pairwise R_disj L →
      let L₁ := ocSplitPolyCellsList p L
      (∀ Q ∈ L₁, (interior (polyCellSet Q)).Nonempty) ∧
      (∀ Q ∈ L₁, ∃ H ∈ L, polyCellSet Q ⊆ polyCellSet H) ∧
      (∀ Q ∈ L₁,
        (∀ q ∈ polyCellSet Q, inner ℝ p.1 q ≤ p.2) ∨
        (∀ q ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 q)) ∧
      List.Pairwise R_disj L₁ ∧
      {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = {x : R3 | ∃ Q ∈ L₁, x ∈ polyCellSet Q} := by
    intro p L
    induction L with
    | nil =>
      intro _ _
      simp [ocSplitPolyCellsList]
    | cons H rest ih =>
      intro hInt_all hPw
      rcases List.pairwise_cons.mp hPw with ⟨hRel_H_rest, hPw_rest⟩
      have hInt_H : (interior (polyCellSet H)).Nonempty :=
        hInt_all H List.mem_cons_self
      have hInt_rest : ∀ K ∈ rest, (interior (polyCellSet K)).Nonempty :=
        fun K hK => hInt_all K (List.mem_cons_of_mem _ hK)
      obtain ⟨hA_sub, hA_int, hA_sign, hA_pw, hA_cov⟩ := hSplitSingle p H hInt_H
      obtain ⟨hB_int, hB_ref, hB_sign, hB_pw, hB_cov⟩ := ih hInt_rest hPw_rest
      dsimp only [ocSplitPolyCellsList]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_append.mp hQ with hQA | hQB
        · exact hA_int Q hQA
        · exact hB_int Q hQB
      · intro Q hQ
        rcases List.mem_append.mp hQ with hQA | hQB
        · exact ⟨H, List.mem_cons_self, hA_sub Q hQA⟩
        · obtain ⟨K, hK, hSubK⟩ := hB_ref Q hQB
          exact ⟨K, List.mem_cons_of_mem _ hK, hSubK⟩
      · intro Q hQ
        rcases List.mem_append.mp hQ with hQA | hQB
        · exact hA_sign Q hQA
        · exact hB_sign Q hQB
      · refine List.pairwise_append.mpr ⟨hA_pw, hB_pw, ?_⟩
        intro H' hH' K' hK'
        obtain ⟨K, hK, hSubK⟩ := hB_ref K' hK'
        exact Disjoint.mono (interior_mono (hA_sub H' hH'))
          (interior_mono hSubK) (hRel_H_rest K hK)
      · ext x
        simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_append]
        constructor
        · rintro ⟨K, rfl | hK_rest, hxK⟩
          · have hxA : x ∈ {z : R3 | ∃ H' ∈ ocSplitPolyCellByPlane p K, z ∈ polyCellSet H'} := by
              rwa [← hA_cov]
            rcases hxA with ⟨H', hH', hxH'⟩
            exact ⟨H', Or.inl hH', hxH'⟩
          · have hxB : x ∈ {z : R3 | ∃ Q ∈ ocSplitPolyCellsList p rest, z ∈ polyCellSet Q} := by
              rw [← hB_cov]
              exact ⟨K, hK_rest, hxK⟩
            rcases hxB with ⟨Q, hQ, hxQ⟩
            exact ⟨Q, Or.inr hQ, hxQ⟩
        · rintro ⟨Q, hQA | hQB, hxQ⟩
          · exact ⟨H, Or.inl rfl, hA_sub Q hQA hxQ⟩
          · obtain ⟨K, hK, hSubK⟩ := hB_ref Q hQB
            exact ⟨K, Or.inr hK, hSubK hxQ⟩

  have hSplitList : ∀ (X : Set R3) (p : R3 × ℝ) (L : List PolyCell3),
      IsPolyCellPartition X L →
      let L₁ := ocSplitPolyCellsList p L
      IsPolyCellPartition X L₁ ∧
      (∀ Q ∈ L₁, ∃ H ∈ L, polyCellSet Q ⊆ polyCellSet H) ∧
      (∀ Q ∈ L₁,
        (∀ q ∈ polyCellSet Q, inner ℝ p.1 q ≤ p.2) ∨
        (∀ q ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 q)) := by
    intro X p L ⟨hInt, hDisj, hX_eq⟩
    have hPw : List.Pairwise R_disj L := (hPairwise_iff L).mp hDisj
    obtain ⟨hInt₁, hRef₁, hSign₁, hPw₁, hCov₁⟩ := hSplitListAux p L hInt hPw
    refine ⟨⟨hInt₁, (hPairwise_iff _).mpr hPw₁, hX_eq.trans hCov₁⟩, hRef₁, hSign₁⟩

  have hSplitMany : ∀ (X : Set R3) (planes : List (R3 × ℝ)) (L : List PolyCell3),
      IsPolyCellPartition X L →
      let L' := ocSplitPolyCellsMany planes L
      IsPolyCellPartition X L' ∧
      (∀ Q ∈ L', ∃ H ∈ L, polyCellSet Q ⊆ polyCellSet H) ∧
      (∀ Q ∈ L', ∀ r ∈ planes,
        (∀ q ∈ polyCellSet Q, inner ℝ r.1 q ≤ r.2) ∨
        (∀ q ∈ polyCellSet Q, r.2 ≤ inner ℝ r.1 q)) := by
    intro X planes
    induction planes with
    | nil =>
      intro L hPart
      dsimp only [ocSplitPolyCellsMany]
      refine ⟨hPart, fun Q hQ => ⟨Q, hQ, Set.Subset.rfl⟩, ?_⟩
      intro _ _ r hr
      cases hr
    | cons p ps ih =>
      intro L hPart
      dsimp only [ocSplitPolyCellsMany]
      obtain ⟨hPart₁, hRef₁, hSign₁⟩ := hSplitList X p L hPart
      obtain ⟨hPart', hRef', hSign'⟩ := ih (ocSplitPolyCellsList p L) hPart₁
      refine ⟨hPart', ?_, ?_⟩
      · intro Q hQ
        obtain ⟨Q₁, hQ₁, hSub₁⟩ := hRef' Q hQ
        obtain ⟨H, hH, hSubH⟩ := hRef₁ Q₁ hQ₁
        exact ⟨H, hH, hSub₁.trans hSubH⟩
      · intro Q hQ r hr
        rcases List.mem_cons.mp hr with rfl | hr_ps
        · obtain ⟨Q₁, hQ₁, hSub₁⟩ := hRef' Q hQ
          rcases hSign₁ Q₁ hQ₁ with hle | hge
          · exact Or.inl fun q hq => hle q (hSub₁ hq)
          · exact Or.inr fun q hq => hge q (hSub₁ hq)
        · exact hSign' Q hQ r hr_ps

  
  have hClosedSimp : ∀ s : Finset (Fin M.n), IsClosed (zhSimplexCarrier M.n s) := by
    intro s
    have hEq : zhSimplexCarrier M.n s =
        (⋂ i : Fin M.n, {w : Fin M.n → ℝ | 0 ≤ w i}) ∩
        {w : Fin M.n → ℝ | ∑ i : Fin M.n, w i = 1} ∩
        (⋂ i : Fin M.n, if i ∈ s then Set.univ else {w : Fin M.n → ℝ | w i = 0}) := by
      ext w
      simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h2⟩, fun i => ?_⟩
        by_cases hi : i ∈ s
        · simp [hi]
        · simp [hi, h3 i hi]
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, h2, fun i hi => ?_⟩
        have h3i := h3 i
        simpa [hi] using h3i
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
        continuous_const)).inter
      (isClosed_iInter fun i => ?_)
    by_cases hi : i ∈ s
    · simp [hi, isClosed_univ]
    · simp [hi, isClosed_eq (continuous_apply i) continuous_const]

  have hClosedListUnion : ∀ L : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      IsClosed {w : Fin M.n → ℝ | ∃ t ∈ L, w ∈ zhSimplexCarrier M.n (zhTetFinset t)} := by
    intro L
    induction L with
    | nil =>
      have hEmpty : {w : Fin M.n → ℝ | ∃ t ∈ ([] : List _),
          w ∈ zhSimplexCarrier M.n (zhTetFinset t)} = ∅ := by
        ext w; simp
      rw [hEmpty]
      exact isClosed_empty
    | cons a as ih =>
      have hUnion : {w : Fin M.n → ℝ | ∃ t ∈ a :: as,
          w ∈ zhSimplexCarrier M.n (zhTetFinset t)} =
          zhSimplexCarrier M.n (zhTetFinset a) ∪
          {w : Fin M.n → ℝ | ∃ t ∈ as, w ∈ zhSimplexCarrier M.n (zhTetFinset t)} := by
        ext w
        simp [List.mem_cons, exists_eq_or_imp]
      rw [hUnion]
      exact (hClosedSimp (zhTetFinset a)).union ih

  have hSingleMemTet : ∀ t : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
      Pi.single t.1 (1 : ℝ) ∈ zhSimplexCarrier M.n (zhTetFinset t) := by
    intro t
    refine ⟨fun i => ?_, Fintype.sum_pi_single' t.1 (1 : ℝ), fun i hi => ?_⟩
    · by_cases h : i = t.1 <;> simp [h]
    · have hne : i ≠ t.1 := by
        rintro rfl
        exact hi (by simp [zhTetFinset])
      simp [hne]

  obtain ⟨b₀, hb₀_bdry⟩ := hBdry_ne
  have hb₀_carr : b₀ ∈ M.carrier := by
    rcases hb₀_bdry with ⟨f, ⟨_, hLen1⟩, hb₀_f⟩
    have hPosLen : 0 < (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      rw [hLen1]
      exact Nat.zero_lt_one
    obtain ⟨t_f, ht_f_filt⟩ := List.length_pos_iff_exists_mem.mp hPosLen
    rcases List.mem_filter.mp ht_f_filt with ⟨ht_f_mem, hf_sub_dec⟩
    have hf_sub : f ⊆ zhTetFinset t_f := of_decide_eq_true hf_sub_dec
    exact ⟨t_f, ht_f_mem, hb₀_f.1, hb₀_f.2.1,
      fun i hi => hb₀_f.2.2 i (fun hif => hi (hf_sub hif))⟩

  let γ₀ : ℝ → (Fin M.n → ℝ) := fun _ => b₀
  have hγ₀_cont : ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) := continuousOn_const
  have hγ₀_maps : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) M.bdryCarrier := fun _ _ => hb₀_bdry
  have hγ₀_null : IsZHNullhomotopicLoopIn M.carrier γ₀ :=
    ⟨fun _ => b₀, b₀, hb₀_carr, continuousOn_const,
      fun _ _ _ _ => hb₀_carr, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

  obtain ⟨T₀, C₀, φ_star, cells_vt, hSpec, _, _⟩ :=
    hLoopClopen γ₀ hγ₀_cont hγ₀_maps hγ₀_null

  let T₁ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n) :=
    M.tets.filter (fun t => decide (t ∉ T₀))
  let C₁ : Set (Fin M.n → ℝ) :=
    {w : Fin M.n → ℝ | ∃ t ∈ T₁, w ∈ zhSimplexCarrier M.n (zhTetFinset t)}

  have hT₀_ne : T₀ ≠ [] := hSpec.1
  have hSat_T₀ : ∀ t ∈ M.tets, ∀ v ∈ zhTetFinset t,
      (∃ t₀ ∈ T₀, v ∈ zhTetFinset t₀) → t ∈ T₀ := hSpec.2.2.2.1
  have hC₀_def : C₀ = {w : Fin M.n → ℝ | ∃ t ∈ T₀, w ∈ zhSimplexCarrier M.n (zhTetFinset t)} :=
    hSpec.2.2.2.2.2.1
  have hC₀_sub : C₀ ⊆ M.carrier := hSpec.2.2.2.2.2.2.1
  have hClosed_C₀ : IsClosed C₀ := hSpec.2.2.2.2.2.2.2.1.isClosed
  have hClosed_C₁ : IsClosed C₁ := hClosedListUnion T₁

  have hDisj_C01 : C₀ ∩ C₁ = ∅ := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hw₀ hw₁
    rw [hC₀_def] at hw₀
    rcases hw₀ with ⟨t₀, ht₀_T₀, hw_t₀⟩
    rcases hw₁ with ⟨t₁, ht₁_T₁, hw_t₁⟩
    rcases List.mem_filter.mp ht₁_T₁ with ⟨ht₁_M, ht₁_not_dec⟩
    have ht₁_not_T₀ : t₁ ∉ T₀ := of_decide_eq_true ht₁_not_dec
    have hsum_ne : ∑ i : Fin M.n, w i ≠ 0 := by
      rw [hw_t₀.2.1]
      exact one_ne_zero
    obtain ⟨v, _, hwv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hv_t₀ : v ∈ zhTetFinset t₀ := by
      by_contra hnot
      exact hwv_ne (hw_t₀.2.2 v hnot)
    have hv_t₁ : v ∈ zhTetFinset t₁ := by
      by_contra hnot
      exact hwv_ne (hw_t₁.2.2 v hnot)
    exact ht₁_not_T₀ (hSat_T₀ t₁ ht₁_M v hv_t₁ ⟨t₀, ht₀_T₀, hv_t₀⟩)

  have hCarr_cov : M.carrier ⊆ C₀ ∪ C₁ := by
    rintro w ⟨t, ht_M, hw_t⟩
    by_cases ht_T₀ : t ∈ T₀
    · left
      rw [hC₀_def]
      exact ⟨t, ht_T₀, hw_t⟩
    · right
      exact ⟨t, List.mem_filter.mpr ⟨ht_M, decide_eq_true ht_T₀⟩, hw_t⟩

  have hCarr_inter : M.carrier ∩ (C₀ ∩ C₁) = ∅ := by
    rw [hDisj_C01, Set.inter_empty]

  have hCarr_sub_C₀ : M.carrier ⊆ C₀ := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPre_M C₀ C₁
        hClosed_C₀ hClosed_C₁ hCarr_cov hCarr_inter with hSub₀ | hSub₁
    · exact hSub₀
    · exfalso
      cases hT₀_cases : T₀ with
      | nil => exact hT₀_ne hT₀_cases
      | cons t₀ rest =>
        have ht₀_mem : t₀ ∈ T₀ := by simp [hT₀_cases]
        have hw₀_C₀ : Pi.single t₀.1 (1 : ℝ) ∈ C₀ := by
          rw [hC₀_def]
          exact ⟨t₀, ht₀_mem, hSingleMemTet t₀⟩
        have hw₀_C₁ : Pi.single t₀.1 (1 : ℝ) ∈ C₁ := hSub₁ (hC₀_sub hw₀_C₀)
        have hw₀_inter : Pi.single t₀.1 (1 : ℝ) ∈ C₀ ∩ C₁ := ⟨hw₀_C₀, hw₀_C₁⟩
        rw [hDisj_C01] at hw₀_inter
        exact hw₀_inter

  have hC₀_eq : C₀ = M.carrier := Set.Subset.antisymm hC₀_sub hCarr_sub_C₀

  have hAllTets : ∀ t ∈ M.tets, t ∈ T₀ := by
    intro t ht_M
    by_contra ht_not
    have hw_carr : Pi.single t.1 (1 : ℝ) ∈ M.carrier := ⟨t, ht_M, hSingleMemTet t⟩
    have hw_C₀ : Pi.single t.1 (1 : ℝ) ∈ C₀ := hCarr_sub_C₀ hw_carr
    have hw_C₁ : Pi.single t.1 (1 : ℝ) ∈ C₁ :=
      ⟨t, List.mem_filter.mpr ⟨ht_M, decide_eq_true ht_not⟩, hSingleMemTet t⟩
    have hw_inter : Pi.single t.1 (1 : ℝ) ∈ C₀ ∩ C₁ := ⟨hw_C₀, hw_C₁⟩
    rw [hDisj_C01] at hw_inter
    exact hw_inter

  
  let cells'_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3 :=
    fun v t => ocSplitPolyCellsMany (extraPlanes t) (cells_vt v t)

  rw [hC₀_eq] at hSpec
  rcases hSpec with ⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hS10, hS11, hS12⟩

  refine ⟨T₀, φ_star, cells'_vt, ?_, hAllTets, ?_⟩
  · refine ⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, ?_, hS11, hS12⟩
    intro t ht v hv
    obtain ⟨hPart_vt, hAff_vt⟩ := hS10 t ht v hv
    obtain ⟨hPart'_vt, hRef'_vt, _⟩ := hSplitMany stdTetSet3 (extraPlanes t) (cells_vt v t) hPart_vt
    refine ⟨hPart'_vt, fun H' hH' => ?_⟩
    obtain ⟨H, hH, hSubH⟩ := hRef'_vt H' hH'
    obtain ⟨A, hEqOn⟩ := hAff_vt H hH
    exact ⟨A, hEqOn.mono hSubH⟩
  · intro t ht v hv H' hH' p hp
    have hPart_vt : IsPolyCellPartition stdTetSet3 (cells_vt v t) := (hS10 t ht v hv).1
    exact (hSplitMany stdTetSet3 (extraPlanes t) (cells_vt v t) hPart_vt).2.2 H' hH' p hp

