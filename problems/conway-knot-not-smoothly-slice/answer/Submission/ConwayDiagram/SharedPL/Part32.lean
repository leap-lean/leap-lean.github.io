import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem tet_cell_hull_and_bary_cone_affine : ∀ (T : Tet3), 0 < tetDet T →
      (∀ x : R3,
        tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
          tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 = x) ∧
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      IsClosed (polyCellSet (tetCell T)) ∧
      (interior (polyCellSet (tetCell T))).Nonempty ∧
      ∀ (n : ℕ) (u : Fin n) (F : R3 × R3 × R3) (Ψ : R3 → (Fin n → ℝ)),
        T = (T.1, F.1, F.2.1, F.2.2) →
        coneTetEval n u T.1 F Ψ T.1 = simpBarycenter n {u} ∧
        (∃ A₁ : R3 →ᵃ[ℝ] (Fin n → ℝ), ∀ x : R3, coneTetEval n u T.1 F Ψ x = A₁ x) ∧
        coneTetEval n u T.1 F Ψ '' (polyCellSet (tetCell T)) ⊆
          convexHull ℝ ({simpBarycenter n {u}, Ψ F.1, Ψ F.2.1, Ψ F.2.2} : Set (Fin n → ℝ)) ∧
        ((∃ A_cup : R3 →ᵃ[ℝ] (Fin n → ℝ), Set.EqOn Ψ A_cup (surfTriHull F)) →
          ∀ x ∈ polyCellSet (tetCell T), x ≠ T.1 →
            ∃ s ∈ Set.Ioc (0 : ℝ) 1, ∃ y ∈ surfTriHull F,
              x = (1 - s) • T.1 + s • y ∧
              coneTetEval n u T.1 F Ψ x = (1 - s) • simpBarycenter n {u} + s • Ψ y) :=
by
  intro T hDet
  have hDet_ne : tetDet T ≠ 0 := ne_of_gt hDet
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hInner3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three,
      Real.inner_apply, Real.inner_apply, Real.inner_apply]
  have hCrossInner : ∀ u v w : R3,
      inner ℝ (crossR3 u v) w =
        (u 1 * v 2 - u 2 * v 1) * w 0 +
        (u 2 * v 0 - u 0 * v 2) * w 1 +
        (u 0 * v 1 - u 1 * v 0) * w 2 := by
    intro u v w
    unfold crossR3
    rw [hInner3, hMk0, hMk1, hMk2]
  let d₁ : R3 := T.2.1 - T.1
  let d₂ : R3 := T.2.2.1 - T.1
  let d₃ : R3 := T.2.2.2 - T.1
  have hDot11 : inner ℝ (tetNormal1 T) d₁ = tetDet T := by
    dsimp only [d₁]; unfold tetNormal1 tetDet det3Vec; rw [hCrossInner]; ring
  have hDot12 : inner ℝ (tetNormal1 T) d₂ = 0 := by
    dsimp only [d₂]; unfold tetNormal1; rw [hCrossInner]; ring
  have hDot13 : inner ℝ (tetNormal1 T) d₃ = 0 := by
    dsimp only [d₃]; unfold tetNormal1; rw [hCrossInner]; ring
  have hDot21 : inner ℝ (tetNormal2 T) d₁ = 0 := by
    dsimp only [d₁]; unfold tetNormal2; rw [hCrossInner]; ring
  have hDot22 : inner ℝ (tetNormal2 T) d₂ = tetDet T := by
    dsimp only [d₂]; unfold tetNormal2 tetDet det3Vec; rw [hCrossInner]; ring
  have hDot23 : inner ℝ (tetNormal2 T) d₃ = 0 := by
    dsimp only [d₃]; unfold tetNormal2; rw [hCrossInner]; ring
  have hDot31 : inner ℝ (tetNormal3 T) d₁ = 0 := by
    dsimp only [d₁]; unfold tetNormal3; rw [hCrossInner]; ring
  have hDot32 : inner ℝ (tetNormal3 T) d₂ = 0 := by
    dsimp only [d₂]; unfold tetNormal3; rw [hCrossInner]; ring
  have hDot33 : inner ℝ (tetNormal3 T) d₃ = tetDet T := by
    dsimp only [d₃]; unfold tetNormal3 tetDet det3Vec; rw [hCrossInner]; ring
  have hLagrange : ∀ (w : R3) (i : Fin 3),
      inner ℝ (tetNormal1 T) w * ((T.2.1 - T.1) i) +
      inner ℝ (tetNormal2 T) w * ((T.2.2.1 - T.1) i) +
      inner ℝ (tetNormal3 T) w * ((T.2.2.2 - T.1) i) =
      tetDet T * (w i) := by
    intro w i
    fin_cases i
    · change inner ℝ (tetNormal1 T) w * ((T.2.1 - T.1) 0) +
        inner ℝ (tetNormal2 T) w * ((T.2.2.1 - T.1) 0) +
        inner ℝ (tetNormal3 T) w * ((T.2.2.2 - T.1) 0) = tetDet T * (w 0)
      unfold tetNormal1 tetNormal2 tetNormal3 tetDet det3Vec
      rw [hCrossInner, hCrossInner, hCrossInner]; ring
    · change inner ℝ (tetNormal1 T) w * ((T.2.1 - T.1) 1) +
        inner ℝ (tetNormal2 T) w * ((T.2.2.1 - T.1) 1) +
        inner ℝ (tetNormal3 T) w * ((T.2.2.2 - T.1) 1) = tetDet T * (w 1)
      unfold tetNormal1 tetNormal2 tetNormal3 tetDet det3Vec
      rw [hCrossInner, hCrossInner, hCrossInner]; ring
    · change inner ℝ (tetNormal1 T) w * ((T.2.1 - T.1) 2) +
        inner ℝ (tetNormal2 T) w * ((T.2.2.1 - T.1) 2) +
        inner ℝ (tetNormal3 T) w * ((T.2.2.2 - T.1) 2) = tetDet T * (w 2)
      unfold tetNormal1 tetNormal2 tetNormal3 tetDet det3Vec
      rw [hCrossInner, hCrossInner, hCrossInner]; ring
  have hCramer : ∀ x : R3,
      tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
        tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 = x := by
    intro x
    ext i
    have hLag := hLagrange (x - T.1) i
    change tetBary0 T x * T.1 i + tetBary1 T x * T.2.1 i +
      tetBary2 T x * T.2.2.1 i + tetBary3 T x * T.2.2.2 i = x i
    calc tetBary0 T x * T.1 i + tetBary1 T x * T.2.1 i +
          tetBary2 T x * T.2.2.1 i + tetBary3 T x * T.2.2.2 i
        = T.1 i + (inner ℝ (tetNormal1 T) (x - T.1) * ((T.2.1 - T.1) i) +
            inner ℝ (tetNormal2 T) (x - T.1) * ((T.2.2.1 - T.1) i) +
            inner ℝ (tetNormal3 T) (x - T.1) * ((T.2.2.2 - T.1) i)) / tetDet T := by
            unfold tetBary0 tetBary1 tetBary2 tetBary3
            change _ = T.1 i + (inner ℝ (tetNormal1 T) (x - T.1) * (T.2.1 i - T.1 i) +
              inner ℝ (tetNormal2 T) (x - T.1) * (T.2.2.1 i - T.1 i) +
              inner ℝ (tetNormal3 T) (x - T.1) * (T.2.2.2 i - T.1 i)) / tetDet T
            ring
      _ = T.1 i + (tetDet T * ((x - T.1) i)) / tetDet T := by rw [hLag]
      _ = T.1 i + ((x - T.1) i) := by rw [mul_div_cancel_left₀ _ hDet_ne]
      _ = x i := by change T.1 i + (x i - T.1 i) = x i; ring
  have hBaryOfComb : ∀ c₀ c₁ c₂ c₃ : ℝ, c₀ + c₁ + c₂ + c₃ = 1 →
      let x : R3 := c₀ • T.1 + c₁ • T.2.1 + c₂ • T.2.2.1 + c₃ • T.2.2.2
      tetBary0 T x = c₀ ∧ tetBary1 T x = c₁ ∧ tetBary2 T x = c₂ ∧ tetBary3 T x = c₃ := by
    intro c₀ c₁ c₂ c₃ hc x
    have hx_sub : x - T.1 = c₁ • d₁ + c₂ • d₂ + c₃ • d₃ := by
      ext i
      have hc0 : c₀ = 1 - c₁ - c₂ - c₃ := by linarith
      change (c₀ * T.1 i + c₁ * T.2.1 i + c₂ * T.2.2.1 i + c₃ * T.2.2.2 i) - T.1 i =
        c₁ * (T.2.1 i - T.1 i) + c₂ * (T.2.2.1 i - T.1 i) + c₃ * (T.2.2.2 i - T.1 i)
      rw [hc0]; ring
    have hb1 : tetBary1 T x = c₁ := by
      unfold tetBary1
      rw [hx_sub, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right,
        hDot11, hDot12, hDot13]
      simp only [mul_zero, add_zero]
      exact mul_div_cancel_right₀ c₁ hDet_ne
    have hb2 : tetBary2 T x = c₂ := by
      unfold tetBary2
      rw [hx_sub, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right,
        hDot21, hDot22, hDot23]
      simp only [mul_zero, add_zero, zero_add]
      exact mul_div_cancel_right₀ c₂ hDet_ne
    have hb3 : tetBary3 T x = c₃ := by
      unfold tetBary3
      rw [hx_sub, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right,
        hDot31, hDot32, hDot33]
      simp only [mul_zero, zero_add]
      exact mul_div_cancel_right₀ c₃ hDet_ne
    have hb0 : tetBary0 T x = c₀ := by
      unfold tetBary0
      rw [hb1, hb2, hb3]
      linarith
    exact ⟨hb0, hb1, hb2, hb3⟩
  have hMemCell : ∀ x : R3,
      x ∈ polyCellSet (tetCell T) ↔
        0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x := by
    intro x
    unfold polyCellSet tetCell
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, inner_neg_left]
    have hIneq1 : (-inner ℝ (tetNormal1 T) x ≤ -inner ℝ (tetNormal1 T) T.1) ↔
        0 ≤ tetBary1 T x := by
      have hsub : inner ℝ (tetNormal1 T) (x - T.1) =
          inner ℝ (tetNormal1 T) x - inner ℝ (tetNormal1 T) T.1 := inner_sub_right _ _ _
      unfold tetBary1
      rw [le_div_iff₀ hDet, zero_mul, hsub]
      constructor <;> intro h <;> linarith
    have hIneq2 : (-inner ℝ (tetNormal2 T) x ≤ -inner ℝ (tetNormal2 T) T.1) ↔
        0 ≤ tetBary2 T x := by
      have hsub : inner ℝ (tetNormal2 T) (x - T.1) =
          inner ℝ (tetNormal2 T) x - inner ℝ (tetNormal2 T) T.1 := inner_sub_right _ _ _
      unfold tetBary2
      rw [le_div_iff₀ hDet, zero_mul, hsub]
      constructor <;> intro h <;> linarith
    have hIneq3 : (-inner ℝ (tetNormal3 T) x ≤ -inner ℝ (tetNormal3 T) T.1) ↔
        0 ≤ tetBary3 T x := by
      have hsub : inner ℝ (tetNormal3 T) (x - T.1) =
          inner ℝ (tetNormal3 T) x - inner ℝ (tetNormal3 T) T.1 := inner_sub_right _ _ _
      unfold tetBary3
      rw [le_div_iff₀ hDet, zero_mul, hsub]
      constructor <;> intro h <;> linarith
    have hIneq0 : (inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T) ↔
        0 ≤ tetBary0 T x := by
      have hsub : inner ℝ (tetNormal0 T) (x - T.1) =
          inner ℝ (tetNormal0 T) x - inner ℝ (tetNormal0 T) T.1 := inner_sub_right _ _ _
      have hsum : inner ℝ (tetNormal0 T) (x - T.1) =
          inner ℝ (tetNormal1 T) (x - T.1) +
          inner ℝ (tetNormal2 T) (x - T.1) +
          inner ℝ (tetNormal3 T) (x - T.1) := by
        unfold tetNormal0
        rw [inner_add_left, inner_add_left]
      have hdiv : (inner ℝ (tetNormal0 T) (x - T.1) ≤ tetDet T) ↔
          tetBary1 T x + tetBary2 T x + tetBary3 T x ≤ 1 := by
        unfold tetBary1 tetBary2 tetBary3
        rw [← add_div, ← add_div, div_le_iff₀ hDet, one_mul, hsum]
      unfold tetBary0
      constructor
      · intro h
        have hle : inner ℝ (tetNormal0 T) (x - T.1) ≤ tetDet T := by linarith
        have hsum_le := hdiv.mp hle
        linarith
      · intro h
        have hsum_le : tetBary1 T x + tetBary2 T x + tetBary3 T x ≤ 1 := by linarith
        have hle := hdiv.mpr hsum_le
        linarith
    rw [hIneq1, hIneq2, hIneq3, hIneq0]
    tauto
  have hThreeMemHull : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
      (w₁ w₂ w₃ : E) (c₁ c₂ c₃ : ℝ),
      0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₁ + c₂ + c₃ = 1 →
      c₁ • w₁ + c₂ • w₂ + c₃ • w₃ ∈ convexHull ℝ ({w₁, w₂, w₃} : Set E) := by
    intro E _ _ w₁ w₂ w₃ c₁ c₂ c₃ hc₁ hc₂ hc₃ hsum
    let S₃ : Set E := {w₁, w₂, w₃}
    have hw₁ : w₁ ∈ convexHull ℝ S₃ := subset_convexHull ℝ S₃ (by simp [S₃])
    have hw₂ : w₂ ∈ convexHull ℝ S₃ := subset_convexHull ℝ S₃ (by simp [S₃])
    have hw₃ : w₃ ∈ convexHull ℝ S₃ := subset_convexHull ℝ S₃ (by simp [S₃])
    have hConv₃ : Convex ℝ (convexHull ℝ S₃) := convex_convexHull ℝ S₃
    by_cases h23 : c₂ + c₃ = 0
    · have hc₂0 : c₂ = 0 := by linarith
      have hc₃0 : c₃ = 0 := by linarith
      have hc₁1 : c₁ = 1 := by linarith
      rw [hc₁1, hc₂0, hc₃0]
      simpa using hw₁
    · have hs_nonneg : 0 ≤ c₂ + c₃ := by linarith
      let q : E := (c₂ / (c₂ + c₃)) • w₂ + (c₃ / (c₂ + c₃)) • w₃
      have hq_mem : q ∈ convexHull ℝ S₃ := by
        refine hConv₃ hw₂ hw₃ (div_nonneg hc₂ hs_nonneg) (div_nonneg hc₃ hs_nonneg) ?_
        rw [← add_div, div_self h23]
      have hcomb_mem : c₁ • w₁ + (c₂ + c₃) • q ∈ convexHull ℝ S₃ :=
        hConv₃ hw₁ hq_mem hc₁ hs_nonneg (by linarith)
      have hcomb_eq : c₁ • w₁ + (c₂ + c₃) • q = c₁ • w₁ + c₂ • w₂ + c₃ • w₃ := by
        dsimp only [q]
        rw [smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ h23, mul_div_cancel₀ _ h23, ← add_assoc]
      rwa [← hcomb_eq]
  have hFourMemHull : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
      (w₀ w₁ w₂ w₃ : E) (b₀ b₁ b₂ b₃ : ℝ),
      0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
      b₀ • w₀ + b₁ • w₁ + b₂ • w₂ + b₃ • w₃ ∈ convexHull ℝ ({w₀, w₁, w₂, w₃} : Set E) := by
    intro E _ _ w₀ w₁ w₂ w₃ b₀ b₁ b₂ b₃ hb₀ hb₁ hb₂ hb₃ hsum
    let S₄ : Set E := {w₀, w₁, w₂, w₃}
    have hw₀ : w₀ ∈ convexHull ℝ S₄ := subset_convexHull ℝ S₄ (by simp [S₄])
    have hConv₄ : Convex ℝ (convexHull ℝ S₄) := convex_convexHull ℝ S₄
    let s : ℝ := b₁ + b₂ + b₃
    by_cases hs : s = 0
    · have hb₁0 : b₁ = 0 := by dsimp [s] at hs; linarith
      have hb₂0 : b₂ = 0 := by dsimp [s] at hs; linarith
      have hb₃0 : b₃ = 0 := by dsimp [s] at hs; linarith
      have hb₀1 : b₀ = 1 := by linarith
      rw [hb₀1, hb₁0, hb₂0, hb₃0]
      simpa using hw₀
    · have hs_nonneg : 0 ≤ s := by dsimp [s]; linarith
      let q : E := (b₁ / s) • w₁ + (b₂ / s) • w₂ + (b₃ / s) • w₃
      have hq_mem₃ : q ∈ convexHull ℝ ({w₁, w₂, w₃} : Set E) := by
        refine hThreeMemHull w₁ w₂ w₃ (b₁ / s) (b₂ / s) (b₃ / s)
          (div_nonneg hb₁ hs_nonneg) (div_nonneg hb₂ hs_nonneg) (div_nonneg hb₃ hs_nonneg) ?_
        rw [← add_div, ← add_div]
        exact div_self hs
      have hq_mem₄ : q ∈ convexHull ℝ S₄ := by
        refine convexHull_mono ?_ hq_mem₃
        intro z hz
        simp only [S₄, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        exact Or.inr hz
      have hcomb_mem : b₀ • w₀ + s • q ∈ convexHull ℝ S₄ :=
        hConv₄ hw₀ hq_mem₄ hb₀ hs_nonneg (by dsimp [s]; linarith)
      have hcomb_eq : b₀ • w₀ + s • q = b₀ • w₀ + b₁ • w₁ + b₂ • w₂ + b₃ • w₃ := by
        dsimp only [q]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
          mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hs,
          ← add_assoc, ← add_assoc]
      rwa [← hcomb_eq]
  have hContB1 : Continuous (tetBary1 T) := by
    unfold tetBary1
    exact (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
  have hContB2 : Continuous (tetBary2 T) := by
    unfold tetBary2
    exact (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
  have hContB3 : Continuous (tetBary3 T) := by
    unfold tetBary3
    exact (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
  have hContB0 : Continuous (tetBary0 T) := by
    unfold tetBary0
    exact ((continuous_const.sub hContB1).sub hContB2).sub hContB3
  have hHullEq : polyCellSet (tetCell T) =
      convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨hb₀, hb₁, hb₂, hb₃⟩ := (hMemCell x).mp hx
      have hsum : tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 := by
        unfold tetBary0; ring
      rw [← hCramer x]
      exact hFourMemHull T.1 T.2.1 T.2.2.1 T.2.2.2
        (tetBary0 T x) (tetBary1 T x) (tetBary2 T x) (tetBary3 T x) hb₀ hb₁ hb₂ hb₃ hsum
    · have hConvCell : Convex ℝ (polyCellSet (tetCell T)) := by
        intro x hx y hy a b ha hb hab p hp
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
            ≤ a * p.2 + b * p.2 :=
              add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
                (mul_le_mul_of_nonneg_left (hy p hp) hb)
          _ = (a + b) * p.2 := by ring
          _ = p.2 := by rw [hab, one_mul]
      refine convexHull_min ?_ hConvCell
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · have h := hBaryOfComb 1 0 0 0 (by norm_num)
        simp only [one_smul, zero_smul, add_zero] at h
        rw [hMemCell, h.1, h.2.1, h.2.2.1, h.2.2.2]
        exact ⟨zero_le_one, le_rfl, le_rfl, le_rfl⟩
      · have h := hBaryOfComb 0 1 0 0 (by norm_num)
        simp only [one_smul, zero_smul, zero_add, add_zero] at h
        rw [hMemCell, h.1, h.2.1, h.2.2.1, h.2.2.2]
        exact ⟨le_rfl, zero_le_one, le_rfl, le_rfl⟩
      · have h := hBaryOfComb 0 0 1 0 (by norm_num)
        simp only [one_smul, zero_smul, zero_add, add_zero] at h
        rw [hMemCell, h.1, h.2.1, h.2.2.1, h.2.2.2]
        exact ⟨le_rfl, le_rfl, zero_le_one, le_rfl⟩
      · have h := hBaryOfComb 0 0 0 1 (by norm_num)
        simp only [one_smul, zero_smul, zero_add] at h
        rw [hMemCell, h.1, h.2.1, h.2.2.1, h.2.2.2]
        exact ⟨le_rfl, le_rfl, le_rfl, zero_le_one⟩
  have hClosedCell : IsClosed (polyCellSet (tetCell T)) := by
    have hSetEq : polyCellSet (tetCell T) =
        {x : R3 | 0 ≤ tetBary0 T x} ∩
        ({x : R3 | 0 ≤ tetBary1 T x} ∩
          ({x : R3 | 0 ≤ tetBary2 T x} ∩ {x : R3 | 0 ≤ tetBary3 T x})) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact hMemCell x
    rw [hSetEq]
    exact (isClosed_le continuous_const hContB0).inter
      ((isClosed_le continuous_const hContB1).inter
        ((isClosed_le continuous_const hContB2).inter (isClosed_le continuous_const hContB3)))
  have hIntNonempty : (interior (polyCellSet (tetCell T))).Nonempty := by
    let U_T : Set R3 :=
      {x : R3 | 0 < tetBary0 T x} ∩
      ({x : R3 | 0 < tetBary1 T x} ∩
        ({x : R3 | 0 < tetBary2 T x} ∩ {x : R3 | 0 < tetBary3 T x}))
    have hOpenU : IsOpen U_T :=
      (isOpen_lt continuous_const hContB0).inter
        ((isOpen_lt continuous_const hContB1).inter
          ((isOpen_lt continuous_const hContB2).inter (isOpen_lt continuous_const hContB3)))
    have hSubU : U_T ⊆ polyCellSet (tetCell T) := by
      intro x hx
      rcases hx with ⟨h0, h1, h2, h3⟩
      exact (hMemCell x).mpr ⟨le_of_lt h0, le_of_lt h1, le_of_lt h2, le_of_lt h3⟩
    let c_T : R3 := (1 / 4 : ℝ) • T.1 + (1 / 4 : ℝ) • T.2.1 +
      (1 / 4 : ℝ) • T.2.2.1 + (1 / 4 : ℝ) • T.2.2.2
    obtain ⟨hc0, hc1, hc2, hc3⟩ := hBaryOfComb (1 / 4) (1 / 4) (1 / 4) (1 / 4) (by norm_num)
    have hcU : c_T ∈ U_T := by
      dsimp only [U_T]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [hc0, hc1, hc2, hc3]
      norm_num
    exact ⟨c_T, interior_maximal hSubU hOpenU hcU⟩
  refine ⟨hCramer, hHullEq, hClosedCell, hIntNonempty, ?_⟩
  intro n u F Ψ hT
  let w₀ : Fin n → ℝ := simpBarycenter n {u}
  let w₁ : Fin n → ℝ := Ψ F.1
  let w₂ : Fin n → ℝ := Ψ F.2.1
  let w₃ : Fin n → ℝ := Ψ F.2.2
  have hConeEq : ∀ x : R3,
      coneTetEval n u T.1 F Ψ x =
        tetBary0 T x • w₀ + tetBary1 T x • w₁ + tetBary2 T x • w₂ + tetBary3 T x • w₃ := by
    intro x
    unfold coneTetEval
    dsimp only
    rw [← hT]
  have hF1 : T.2.1 = F.1 := congrArg (fun q : Tet3 => q.2.1) hT
  have hF2 : T.2.2.1 = F.2.1 := congrArg (fun q : Tet3 => q.2.2.1) hT
  have hF3 : T.2.2.2 = F.2.2 := congrArg (fun q : Tet3 => q.2.2.2) hT
  have hApexVal : coneTetEval n u T.1 F Ψ T.1 = w₀ := by
    have h := hBaryOfComb 1 0 0 0 (by norm_num)
    simp only [one_smul, zero_smul, add_zero] at h
    rw [hConeEq T.1, h.1, h.2.1, h.2.2.1, h.2.2.2]
    simp
  have hAffGlobal : ∃ A₁ : R3 →ᵃ[ℝ] (Fin n → ℝ),
      ∀ x : R3, coneTetEval n u T.1 F Ψ x = A₁ x := by
    let L : R3 →ₗ[ℝ] (Fin n → ℝ) := {
      toFun := fun x =>
        (inner ℝ (tetNormal1 T) x / tetDet T) • (w₁ - w₀) +
        (inner ℝ (tetNormal2 T) x / tetDet T) • (w₂ - w₀) +
        (inner ℝ (tetNormal3 T) x / tetDet T) • (w₃ - w₀)
      map_add' := fun x y => by
        simp only [inner_add_right, add_div, add_smul]
        abel
      map_smul' := fun r x => by
        simp only [inner_smul_right, RingHom.id_apply, mul_div_assoc, mul_smul, smul_add]
    }
    let A₁ : R3 →ᵃ[ℝ] (Fin n → ℝ) :=
      L.toAffineMap + AffineMap.const ℝ R3 (w₀ - L T.1)
    refine ⟨A₁, ?_⟩
    intro x
    have hA₁_eval : A₁ x = w₀ + L (x - T.1) := by
      change L x + (w₀ - L T.1) = w₀ + L (x - T.1)
      rw [map_sub]
      abel
    rw [hA₁_eval, hConeEq x]
    ext j
    change tetBary0 T x * w₀ j + tetBary1 T x * w₁ j +
        tetBary2 T x * w₂ j + tetBary3 T x * w₃ j =
      w₀ j + ((inner ℝ (tetNormal1 T) (x - T.1) / tetDet T) * (w₁ j - w₀ j) +
        (inner ℝ (tetNormal2 T) (x - T.1) / tetDet T) * (w₂ j - w₀ j) +
        (inner ℝ (tetNormal3 T) (x - T.1) / tetDet T) * (w₃ j - w₀ j))
    unfold tetBary0 tetBary1 tetBary2 tetBary3
    ring
  have hImgHull : coneTetEval n u T.1 F Ψ '' (polyCellSet (tetCell T)) ⊆
      convexHull ℝ ({w₀, w₁, w₂, w₃} : Set (Fin n → ℝ)) := by
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨hb₀, hb₁, hb₂, hb₃⟩ := (hMemCell x).mp hx
    have hsum : tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 := by
      unfold tetBary0; ring
    rw [hConeEq x]
    exact hFourMemHull w₀ w₁ w₂ w₃
      (tetBary0 T x) (tetBary1 T x) (tetBary2 T x) (tetBary3 T x) hb₀ hb₁ hb₂ hb₃ hsum
  refine ⟨hApexVal, hAffGlobal, hImgHull, ?_⟩
  rintro ⟨A_cup, hEqCup⟩ x hx hx_ne
  obtain ⟨hb₀, hb₁, hb₂, hb₃⟩ := (hMemCell x).mp hx
  let b₀ : ℝ := tetBary0 T x
  let b₁ : ℝ := tetBary1 T x
  let b₂ : ℝ := tetBary2 T x
  let b₃ : ℝ := tetBary3 T x
  have hb_sum : b₀ + b₁ + b₂ + b₃ = 1 := by
    dsimp only [b₀, b₁, b₂, b₃]; unfold tetBary0; ring
  let s : ℝ := b₁ + b₂ + b₃
  have hs_le1 : s ≤ 1 := by dsimp [s]; linarith
  have hs_pos : 0 < s := by
    by_contra hnot
    have hs_le0 : s ≤ 0 := not_lt.mp hnot
    have hb₁0 : b₁ = 0 := by dsimp [s] at hs_le0; linarith
    have hb₂0 : b₂ = 0 := by dsimp [s] at hs_le0; linarith
    have hb₃0 : b₃ = 0 := by dsimp [s] at hs_le0; linarith
    have hb₀1 : b₀ = 1 := by linarith
    have hx_eq : x = T.1 := by
      calc x = b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2 := (hCramer x).symm
        _ = (1 : ℝ) • T.1 + (0 : ℝ) • T.2.1 + (0 : ℝ) • T.2.2.1 + (0 : ℝ) • T.2.2.2 := by
            rw [hb₀1, hb₁0, hb₂0, hb₃0]
        _ = T.1 := by simp
    exact hx_ne hx_eq
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_nonneg : 0 ≤ s := le_of_lt hs_pos
  have h1s : 1 - s = b₀ := by dsimp [s]; linarith
  let c₁ : ℝ := b₁ / s
  let c₂ : ℝ := b₂ / s
  let c₃ : ℝ := b₃ / s
  have hc₁ : 0 ≤ c₁ := div_nonneg hb₁ hs_nonneg
  have hc₂ : 0 ≤ c₂ := div_nonneg hb₂ hs_nonneg
  have hc₃ : 0 ≤ c₃ := div_nonneg hb₃ hs_nonneg
  have hc_sum : c₁ + c₂ + c₃ = 1 := by
    dsimp only [c₁, c₂, c₃]
    rw [← add_div, ← add_div]
    exact div_self hs_ne
  let y : R3 := c₁ • F.1 + c₂ • F.2.1 + c₃ • F.2.2
  have hy_mem : y ∈ surfTriHull F :=
    hThreeMemHull F.1 F.2.1 F.2.2 c₁ c₂ c₃ hc₁ hc₂ hc₃ hc_sum
  have hsc₁ : s * c₁ = b₁ := mul_div_cancel₀ b₁ hs_ne
  have hsc₂ : s * c₂ = b₂ := mul_div_cancel₀ b₂ hs_ne
  have hsc₃ : s * c₃ = b₃ := mul_div_cancel₀ b₃ hs_ne
  have hx_ray : x = (1 - s) • T.1 + s • y := by
    dsimp only [y]
    rw [h1s, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      hsc₁, hsc₂, hsc₃, ← hF1, ← hF2, ← hF3, ← add_assoc, ← add_assoc]
    exact (hCramer x).symm
  have hF1_mem : F.1 ∈ surfTriHull F :=
    subset_convexHull ℝ (surfTriVerts F) (by simp [surfTriVerts])
  have hF2_mem : F.2.1 ∈ surfTriHull F :=
    subset_convexHull ℝ (surfTriVerts F) (by simp [surfTriVerts])
  have hF3_mem : F.2.2 ∈ surfTriHull F :=
    subset_convexHull ℝ (surfTriVerts F) (by simp [surfTriVerts])
  have hDecomp : ∀ z : R3, A_cup z = A_cup.linear z + A_cup 0 :=
    fun z => congrFun (AffineMap.decomp A_cup) z
  have hAcup_y : A_cup y = c₁ • A_cup F.1 + c₂ • A_cup F.2.1 + c₃ • A_cup F.2.2 := by
    rw [hDecomp y, hDecomp F.1, hDecomp F.2.1, hDecomp F.2.2]
    dsimp only [y]
    rw [map_add, map_add, map_smul, map_smul, map_smul,
      smul_add, smul_add, smul_add]
    have h0_sum : A_cup 0 = c₁ • A_cup 0 + c₂ • A_cup 0 + c₃ • A_cup 0 := by
      rw [← add_smul, ← add_smul, hc_sum, one_smul]
    conv_lhs => rw [h0_sum]
    abel
  have hΨ_y : Ψ y = c₁ • w₁ + c₂ • w₂ + c₃ • w₃ := by
    dsimp only [w₁, w₂, w₃]
    rw [hEqCup hy_mem, hEqCup hF1_mem, hEqCup hF2_mem, hEqCup hF3_mem, hAcup_y]
  have hCone_ray : coneTetEval n u T.1 F Ψ x = (1 - s) • w₀ + s • Ψ y := by
    rw [hConeEq x, hΨ_y, h1s, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      hsc₁, hsc₂, hsc₃, ← add_assoc, ← add_assoc]
  exact ⟨s, ⟨hs_pos, hs_le1⟩, y, hy_mem, hx_ray, hCone_ray⟩


theorem dual_star_ray_cup_and_half_prism_cover : ∀ (n : ℕ) (DVerts : Finset (Fin n)) (qPos : Fin n → ℝ × ℝ)
      (dTris : List (Fin n × Fin n × Fin n)) (g₁ : ℝ × ℝ → (Fin n → ℝ)),
      IsSquareTri2 (dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2))) →
      Set.InjOn qPos DVerts →
      (∀ u : Fin n, u ∈ DVerts ↔ ∃ τ ∈ dTris, u ∈ dTriFinset τ) →
      (∀ τ ∈ dTris, ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        g₁ (α • qPos τ.1 + β • qPos τ.2.1 + γ • qPos τ.2.2) =
          α • simpBarycenter n {τ.1} + β • simpBarycenter n {τ.2.1} +
            γ • simpBarycenter n {τ.2.2}) →
      (closedSquare2 1 = ⋃ u ∈ DVerts, dualStar2D qPos dTris u) ∧
      (∀ u ∈ DVerts,
        qPos u ∈ dualStar2D qPos dTris u ∧
        qPos u ∉ dualGammaInt2D qPos dTris u ∧
        dualGammaInt2D qPos dTris u ⊆ dualStar2D qPos dTris u ∧
        dualStar2D qPos dTris u ⊆ closedSquare2 1 ∧
        g₁ (qPos u) = simpBarycenter n {u}) ∧
      (∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
        dualStar2D qPos dTris u ∩ dualStar2D qPos dTris v =
          dualGammaInt2D qPos dTris u ∩ dualGammaInt2D qPos dTris v) ∧
      (∀ u ∈ DVerts, ∀ p ∈ dualStar2D qPos dTris u,
        (max (|p.1|) (|p.2|) = 1 → max (|(qPos u).1|) (|(qPos u).2|) = 1) ∧
        (∀ s ∈ Set.Ioc (0 : ℝ) 1,
          max (|(1 - s) * (qPos u).1 + s * p.1|) (|(1 - s) * (qPos u).2 + s * p.2|) = 1 ↔
            max (|p.1|) (|p.2|) = 1)) ∧
      (closedCube3 1 = ⋃ u ∈ DVerts,
        (dualHalfPrism3D qPos dTris u true ∪ dualHalfPrism3D qPos dTris u false)) ∧
      (∀ u₁ ∈ DVerts, ∀ u₂ ∈ DVerts, ∀ b₁ b₂ : Bool, (u₁, b₁) ≠ (u₂, b₂) →
        Disjoint (interior (dualHalfPrism3D qPos dTris u₁ b₁))
                 (interior (dualHalfPrism3D qPos dTris u₂ b₂))) ∧
      (∀ u ∈ DVerts, ∀ b : Bool,
        let O_u : R3 := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
        (∀ tris : List (R3 × R3 × R3),
          dualCup3D qPos dTris u b = (⋃ F ∈ tris, surfTriHull F) →
          dualHalfPrism3D qPos dTris u b =
            (⋃ F ∈ tris, convexHull ℝ ({O_u, F.1, F.2.1, F.2.2} : Set R3))) ∧
        (∀ s₁ ∈ Set.Ioc (0 : ℝ) 1, ∀ s₂ ∈ Set.Ioc (0 : ℝ) 1,
          ∀ y₁ ∈ dualCup3D qPos dTris u b, ∀ y₂ ∈ dualCup3D qPos dTris u b,
          (1 - s₁) • O_u + s₁ • y₁ = (1 - s₂) • O_u + s₂ • y₂ →
          s₁ = s₂ ∧ y₁ = y₂) ∧
        (∀ p ∈ dualStar2D qPos dTris u, p ≠ qPos u →
          ∃ r ∈ Set.Ioc (0 : ℝ) 1, ∃ q ∈ dualGammaInt2D qPos dTris u,
            BraidClosure.mkR3 p.1 p.2 0 = (1 - r) • O_u + r • BraidClosure.mkR3 q.1 q.2 0 ∧
            BraidClosure.mkR3 q.1 q.2 0 ∈ dualCup3D qPos dTris u b ∧
            (1 - r) • simpBarycenter n {u} + r • g₁ q = g₁ p)) :=
by
  intro n DVerts qPos dTris g₁ hSq _hInjQ hDVerts hTriG₁

  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl

  have hBarySingle : ∀ (a i : Fin n), simpBarycenter n {a} i = if i = a then 1 else 0 := by
    intro a i
    simp [simpBarycenter]

  have hHull3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (v₁ v₂ v₃ p : E),
      p ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          p = α • v₁ + β • v₂ + γ • v₃ := by
    intro E _ _ v₁ v₂ v₃ p
    constructor
    · intro hp
      let S : Set E := {q : E | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        q = α • v₁ + β • v₂ + γ • v₃}
      have hSub : ({v₁, v₂, v₃} : Set E) ⊆ S := by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ S := by
        rintro q₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
               q₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ a b ha hb hab
        refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        module
      exact convexHull_min hSub hConv hp
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      let H : Set E := convexHull ℝ ({v₁, v₂, v₃} : Set E)
      have hv₁ : v₁ ∈ H := subset_convexHull ℝ _ (by simp)
      have hv₂ : v₂ ∈ H := subset_convexHull ℝ _ (by simp)
      have hv₃ : v₃ ∈ H := subset_convexHull ℝ _ (by simp)
      have hConvH : Convex ℝ H := convex_convexHull ℝ _
      by_cases hbg : β + γ = 0
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        subst hβ0 hγ0 hα1
        simpa using hv₁
      · have hbg_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hbg)
        have hbg_ne : β + γ ≠ 0 := ne_of_gt hbg_pos
        let m : E := (β / (β + γ)) • v₂ + (γ / (β + γ)) • v₃
        have hm : m ∈ H := hConvH hv₂ hv₃ (div_nonneg hβ (le_of_lt hbg_pos))
          (div_nonneg hγ (le_of_lt hbg_pos)) (by rw [← add_div, div_self hbg_ne])
        have hp_eq : α • v₁ + β • v₂ + γ • v₃ = α • v₁ + (β + γ) • m := by
          dsimp only [m]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbg_ne, mul_div_cancel₀ _ hbg_ne,
            ← add_assoc]
        rw [hp_eq]
        exact hConvH hv₁ hm hα (le_of_lt hbg_pos) (by linarith)

  have hTetCone4 : ∀ (v₀ : R3) (F : R3 × R3 × R3) (x : R3),
      x ∈ convexHull ℝ ({v₀, F.1, F.2.1, F.2.2} : Set R3) ↔
        (x = v₀ ∨ ∃ s ∈ Set.Ioc (0 : ℝ) 1, ∃ y ∈ surfTriHull F,
          x = (1 - s) • v₀ + s • y) := by
    intro v₀ F x
    constructor
    · intro hx
      let S₄ : Set R3 := {z : R3 | ∃ b₀ b₁ b₂ b₃ : ℝ,
        0 ≤ b₀ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ 0 ≤ b₃ ∧ b₀ + b₁ + b₂ + b₃ = 1 ∧
        z = b₀ • v₀ + b₁ • F.1 + b₂ • F.2.1 + b₃ • F.2.2}
      have hSub₄ : ({v₀, F.1, F.2.1, F.2.2} : Set R3) ⊆ S₄ := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv₄ : Convex ℝ S₄ := by
        rintro z₁ ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsuma, rfl⟩
               z₂ ⟨c₀, c₁, c₂, c₃, hc₀, hc₁, hc₂, hc₃, hsumc, rfl⟩ r₁ r₂ hr₁ hr₂ hr12
        refine ⟨r₁ * a₀ + r₂ * c₀, r₁ * a₁ + r₂ * c₁, r₁ * a₂ + r₂ * c₂, r₁ * a₃ + r₂ * c₃,
          by positivity, by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        module
      obtain ⟨b₀, b₁, b₂, b₃, hb₀, hb₁, hb₂, hb₃, hsum, rfl⟩ := convexHull_min hSub₄ hConv₄ hx
      let s : ℝ := b₁ + b₂ + b₃
      by_cases hs0 : s = 0
      · left
        have hb₁0 : b₁ = 0 := by dsimp [s] at hs0; linarith
        have hb₂0 : b₂ = 0 := by dsimp [s] at hs0; linarith
        have hb₃0 : b₃ = 0 := by dsimp [s] at hs0; linarith
        have hb₀1 : b₀ = 1 := by linarith
        subst hb₁0 hb₂0 hb₃0 hb₀1
        simp
      · right
        have hs_pos : 0 < s := lt_of_le_of_ne (by dsimp [s]; linarith) (Ne.symm hs0)
        have hs_le : s ≤ 1 := by dsimp [s]; linarith
        let y : R3 := (b₁ / s) • F.1 + (b₂ / s) • F.2.1 + (b₃ / s) • F.2.2
        have hy : y ∈ surfTriHull F := by
          unfold surfTriHull surfTriVerts
          rw [hHull3]
          exact ⟨b₁ / s, b₂ / s, b₃ / s,
            div_nonneg hb₁ (le_of_lt hs_pos), div_nonneg hb₂ (le_of_lt hs_pos),
            div_nonneg hb₃ (le_of_lt hs_pos),
            by dsimp [s]; rw [← add_div, ← add_div, div_self hs0], rfl⟩
        refine ⟨s, ⟨hs_pos, hs_le⟩, y, hy, ?_⟩
        have hb₀_eq : b₀ = 1 - s := by dsimp [s]; linarith
        dsimp only [y]
        rw [hb₀_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
          mul_div_cancel₀ _ hs0, mul_div_cancel₀ _ hs0, mul_div_cancel₀ _ hs0]
        abel
    · rintro (rfl | ⟨s, hs, y, hy, rfl⟩)
      · exact subset_convexHull ℝ _ (by simp)
      · have hv₀ : v₀ ∈ convexHull ℝ ({v₀, F.1, F.2.1, F.2.2} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        have hy₄ : y ∈ convexHull ℝ ({v₀, F.1, F.2.1, F.2.2} : Set R3) := by
          refine convexHull_mono ?_ hy
          intro w hw
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
          exact Or.inr hw
        exact (convex_convexHull ℝ _) hv₀ hy₄ (by linarith [hs.2]) (le_of_lt hs.1) (by ring)

  have hConvSq : Convex ℝ (closedSquare2 1) := by
    rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ a b ha hb hab
    constructor
    · change |a * p.1 + b * q.1| ≤ 1
      calc |a * p.1 + b * q.1|
          ≤ |a * p.1| + |b * q.1| := abs_add_le _ _
        _ = a * |p.1| + b * |q.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hp1 ha)
            (mul_le_mul_of_nonneg_left hq1 hb)
        _ = 1 := by linarith
    · change |a * p.2 + b * q.2| ≤ 1
      calc |a * p.2 + b * q.2|
          ≤ |a * p.2| + |b * q.2| := abs_add_le _ _
        _ = a * |p.2| + b * |q.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hp2 ha)
            (mul_le_mul_of_nonneg_left hq2 hb)
        _ = 1 := by linarith

  have hTriProps : ∀ τ ∈ dTris,
      τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2 ∧
      qPos τ.1 ∈ closedSquare2 1 ∧ qPos τ.2.1 ∈ closedSquare2 1 ∧ qPos τ.2.2 ∈ closedSquare2 1 := by
    intro τ hτ
    let T := (qPos τ.1, qPos τ.2.1, qPos τ.2.2)
    have hT_mem : T ∈ dTris.map (fun σ => (qPos σ.1, qPos σ.2.1, qPos σ.2.2)) :=
      List.mem_map_of_mem hτ
    have hDet : 0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) :=
      hSq.1 T hT_mem
    have h12 : τ.1 ≠ τ.2.1 := by
      intro heq
      rw [heq] at hDet
      simp [det2D] at hDet
    have h13 : τ.1 ≠ τ.2.2 := by
      intro heq
      rw [heq] at hDet
      simp [det2D] at hDet
    have h23 : τ.2.1 ≠ τ.2.2 := by
      intro heq
      rw [heq] at hDet
      unfold det2D at hDet
      linarith
    have hSubSq : triHull2D T ⊆ closedSquare2 1 := by
      intro p hp
      rw [hSq.2.2]
      exact ⟨T, hT_mem, hp⟩
    exact ⟨h12, h13, h23,
      hSubSq (subset_convexHull ℝ _ (by simp [T])),
      hSubSq (subset_convexHull ℝ _ (by simp [T])),
      hSubSq (subset_convexHull ℝ _ (by simp [T]))⟩

  have hVertProps : ∀ u ∈ DVerts,
      g₁ (qPos u) = simpBarycenter n {u} ∧
      (Finset.univ.erase u).Nonempty ∧
      ∃ τ ∈ dTris, u ∈ dTriFinset τ ∧ ∃ v₀ ∈ dTriFinset τ \ {u}, True := by
    intro u hu
    obtain ⟨τ, hτ, huτ⟩ := (hDVerts u).mp hu
    obtain ⟨h12, h13, h23, _⟩ := hTriProps τ hτ
    have hg1 : g₁ (qPos u) = simpBarycenter n {u} := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at huτ
      rcases huτ with rfl | rfl | rfl
      · simpa using hTriG₁ τ hτ 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · simpa using hTriG₁ τ hτ 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · simpa using hTriG₁ τ hτ 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let v₀ : Fin n := if u = τ.1 then τ.2.1 else τ.1
    have hv₀_mem : v₀ ∈ dTriFinset τ \ {u} := by
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      by_cases hu1 : u = τ.1
      · dsimp only [v₀]
        simp only [hu1, ↓reduceIte]
        exact ⟨by simp [dTriFinset], Ne.symm h12⟩
      · dsimp only [v₀]
        simp only [hu1, ↓reduceIte]
        exact ⟨by simp [dTriFinset], Ne.symm hu1⟩
    have hv₀_ne : v₀ ≠ u := (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hv₀_mem).2)
    exact ⟨hg1, ⟨v₀, Finset.mem_erase.mpr ⟨hv₀_ne, Finset.mem_univ v₀⟩⟩,
      τ, hτ, huτ, v₀, hv₀_mem, trivial⟩

  have hTriPerm : ∀ τ ∈ dTris, ∀ u ∈ dTriFinset τ, ∀ v ∈ dTriFinset τ \ {u},
      ∃ z ∈ dTriFinset τ,
        z ≠ u ∧ z ≠ v ∧
        dTriCentroid2D qPos τ = (1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos v + (1 / 3 : ℝ) • qPos z ∧
        qPos u ∈ closedSquare2 1 ∧ qPos v ∈ closedSquare2 1 ∧ qPos z ∈ closedSquare2 1 ∧
        (∀ μ₁ μ₂ μ₃ : ℝ, 0 ≤ μ₁ → 0 ≤ μ₂ → 0 ≤ μ₃ → μ₁ + μ₂ + μ₃ = 1 →
          g₁ (μ₁ • qPos u + μ₂ • qPos v + μ₃ • qPos z) =
            μ₁ • simpBarycenter n {u} + μ₂ • simpBarycenter n {v} + μ₃ • simpBarycenter n {z}) := by
    intro τ hτ u huτ v hv_sdiff
    obtain ⟨h12, h13, h23, hsq1, hsq2, hsq3⟩ := hTriProps τ hτ
    rcases Finset.mem_sdiff.mp hv_sdiff with ⟨hvτ, hv_ne_u⟩
    rw [Finset.mem_singleton] at hv_ne_u
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at huτ hvτ
    rcases huτ with rfl | rfl | rfl <;> rcases hvτ with rfl | rfl | rfl
    · exact absurd rfl hv_ne_u
    · refine ⟨τ.2.2, by simp [dTriFinset], Ne.symm h13, Ne.symm h23, rfl, hsq1, hsq2, hsq3, ?_⟩
      intro μ₁ μ₂ μ₃ h₁ h₂ h₃ hsum
      exact hTriG₁ τ hτ μ₁ μ₂ μ₃ h₁ h₂ h₃ hsum
    · refine ⟨τ.2.1, by simp [dTriFinset], Ne.symm h12, h23,
        by unfold dTriCentroid2D; abel, hsq1, hsq3, hsq2, ?_⟩
      intro μ₁ μ₂ μ₃ h₁ h₂ h₃ hsum
      have hL : μ₁ • qPos τ.1 + μ₂ • qPos τ.2.2 + μ₃ • qPos τ.2.1 =
          μ₁ • qPos τ.1 + μ₃ • qPos τ.2.1 + μ₂ • qPos τ.2.2 := by abel
      rw [hL, hTriG₁ τ hτ μ₁ μ₃ μ₂ h₁ h₃ h₂ (by linarith)]
      abel
    · refine ⟨τ.2.2, by simp [dTriFinset], Ne.symm h23, Ne.symm h13,
        by unfold dTriCentroid2D; abel, hsq2, hsq1, hsq3, ?_⟩
      intro μ₁ μ₂ μ₃ h₁ h₂ h₃ hsum
      have hL : μ₁ • qPos τ.2.1 + μ₂ • qPos τ.1 + μ₃ • qPos τ.2.2 =
          μ₂ • qPos τ.1 + μ₁ • qPos τ.2.1 + μ₃ • qPos τ.2.2 := by abel
      rw [hL, hTriG₁ τ hτ μ₂ μ₁ μ₃ h₂ h₁ h₃ (by linarith)]
      abel
    · exact absurd rfl hv_ne_u
    · refine ⟨τ.1, by simp [dTriFinset], h12, h13,
        by unfold dTriCentroid2D; abel, hsq2, hsq3, hsq1, ?_⟩
      intro μ₁ μ₂ μ₃ h₁ h₂ h₃ hsum
      have hL : μ₁ • qPos τ.2.1 + μ₂ • qPos τ.2.2 + μ₃ • qPos τ.1 =
          μ₃ • qPos τ.1 + μ₁ • qPos τ.2.1 + μ₂ • qPos τ.2.2 := by abel
      rw [hL, hTriG₁ τ hτ μ₃ μ₁ μ₂ h₃ h₁ h₂ (by linarith)]
      abel
    · refine ⟨τ.2.1, by simp [dTriFinset], h23, Ne.symm h12,
        by unfold dTriCentroid2D; abel, hsq3, hsq1, hsq2, ?_⟩
      intro μ₁ μ₂ μ₃ h₁ h₂ h₃ hsum
      have hL : μ₁ • qPos τ.2.2 + μ₂ • qPos τ.1 + μ₃ • qPos τ.2.1 =
          μ₂ • qPos τ.1 + μ₃ • qPos τ.2.1 + μ₁ • qPos τ.2.2 := by abel
      rw [hL, hTriG₁ τ hτ μ₂ μ₃ μ₁ h₂ h₃ h₁ (by linarith)]
      abel
    · refine ⟨τ.1, by simp [dTriFinset], h13, h12,
        by unfold dTriCentroid2D; abel, hsq3, hsq2, hsq1, ?_⟩
      intro μ₁ μ₂ μ₃ h₁ h₂ h₃ hsum
      have hL : μ₁ • qPos τ.2.2 + μ₂ • qPos τ.2.1 + μ₃ • qPos τ.1 =
          μ₃ • qPos τ.1 + μ₂ • qPos τ.2.1 + μ₁ • qPos τ.2.2 := by abel
      rw [hL, hTriG₁ τ hτ μ₃ μ₂ μ₁ h₃ h₂ h₁ (by linarith)]
      abel
    · exact absurd rfl hv_ne_u

  let rhoU : ∀ (u : Fin n), (Finset.univ.erase u).Nonempty → (Fin n → ℝ) → ℝ :=
    fun u h_ne w => (1 - w u) + (Finset.univ.erase u).sup' h_ne w

  have hRhoRay : ∀ (u : Fin n) (h_ne : (Finset.univ.erase u).Nonempty) (w : Fin n → ℝ) (s : ℝ),
      0 ≤ s → rhoU u h_ne ((1 - s) • simpBarycenter n {u} + s • w) = s * rhoU u h_ne w := by
    intro u h_ne w s hs
    let w_s : Fin n → ℝ := (1 - s) • simpBarycenter n {u} + s • w
    have hw_s_u : w_s u = (1 - s) + s * w u := by
      simp [w_s, hBarySingle]
    have hw_s_other : ∀ i ∈ Finset.univ.erase u, w_s i = s * w i := by
      intro i hi
      have hne : i ≠ u := (Finset.mem_erase.mp hi).1
      simp [w_s, hBarySingle, hne]
    have hsup_le : (Finset.univ.erase u).sup' h_ne w_s ≤ s * (Finset.univ.erase u).sup' h_ne w := by
      refine Finset.sup'_le h_ne w_s ?_
      intro i hi
      rw [hw_s_other i hi]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' w hi) hs
    obtain ⟨i₀, hi₀, hsup_eq⟩ := Finset.exists_mem_eq_sup' h_ne w
    have hle_sup : s * (Finset.univ.erase u).sup' h_ne w ≤ (Finset.univ.erase u).sup' h_ne w_s := by
      rw [hsup_eq, ← hw_s_other i₀ hi₀]
      exact Finset.le_sup' w_s hi₀
    have hsup_s : (Finset.univ.erase u).sup' h_ne w_s = s * (Finset.univ.erase u).sup' h_ne w :=
      le_antisymm hsup_le hle_sup
    dsimp only [rhoU]
    change (1 - w_s u) + (Finset.univ.erase u).sup' h_ne w_s =
      s * ((1 - w u) + (Finset.univ.erase u).sup' h_ne w)
    rw [hw_s_u, hsup_s]
    ring

  have hSubTriBary : ∀ τ ∈ dTris, ∀ u ∈ dTriFinset τ, ∀ v ∈ dTriFinset τ \ {u},
      ∀ c₀ c₁ c₂ : ℝ, 0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
        let m_uv := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
        let c_τ := dTriCentroid2D qPos τ
        let p := c₀ • qPos u + c₁ • m_uv + c₂ • c_τ
        (∃ z : Fin n,
          qPos u ∈ closedSquare2 1 ∧ qPos v ∈ closedSquare2 1 ∧ qPos z ∈ closedSquare2 1 ∧
          ∃ μ_u μ_v μ_z : ℝ, 1 / 3 ≤ μ_u ∧ 0 ≤ μ_v ∧ 0 ≤ μ_z ∧ μ_u + μ_v + μ_z = 1 ∧
            p = μ_u • qPos u + μ_v • qPos v + μ_z • qPos z) ∧
        (∀ i : Fin n, g₁ p i ≤ g₁ p u) ∧
        (0 < c₀ → ∀ i : Fin n, i ≠ u → g₁ p i < g₁ p u) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          g₁ ((1 - s) • qPos u + s • p) = (1 - s) • simpBarycenter n {u} + s • g₁ p) ∧
        (∀ h_ne : (Finset.univ.erase u).Nonempty, rhoU u h_ne (g₁ p) = 1 - c₀) := by
    intro τ hτ u huτ v hv_sdiff c₀ c₁ c₂ hc₀ hc₁ hc₂ hcsum m_uv c_τ p
    obtain ⟨z, _, hzu, hzv, hcent, hsqu, hsqv, hsqz, hg1_perm⟩ := hTriPerm τ hτ u huτ v hv_sdiff
    have hvu : v ≠ u := Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hv_sdiff).2
    let μ_u : ℝ := c₀ + c₁ / 2 + c₂ / 3
    let μ_v : ℝ := c₁ / 2 + c₂ / 3
    let μ_z : ℝ := c₂ / 3
    have hμu_third : 1 / 3 ≤ μ_u := by dsimp [μ_u]; linarith
    have hμu_nonneg : 0 ≤ μ_u := by linarith
    have hμv_nonneg : 0 ≤ μ_v := by dsimp [μ_v]; linarith
    have hμz_nonneg : 0 ≤ μ_z := by dsimp [μ_z]; linarith
    have hμsum : μ_u + μ_v + μ_z = 1 := by dsimp [μ_u, μ_v, μ_z]; linarith
    have hp_eq : p = μ_u • qPos u + μ_v • qPos v + μ_z • qPos z := by
      dsimp only [p, m_uv, c_τ, μ_u, μ_v, μ_z]
      rw [hcent]
      module
    have hg1_p : g₁ p =
        μ_u • simpBarycenter n {u} + μ_v • simpBarycenter n {v} + μ_z • simpBarycenter n {z} := by
      rw [hp_eq]
      exact hg1_perm μ_u μ_v μ_z hμu_nonneg hμv_nonneg hμz_nonneg hμsum
    have hg1_u : g₁ p u = μ_u := by
      rw [hg1_p]
      simp [hBarySingle, Ne.symm hvu, Ne.symm hzu]
    have hg1_v : g₁ p v = μ_v := by
      rw [hg1_p]
      simp [hBarySingle, hvu, Ne.symm hzv]
    have hg1_other_le : ∀ i : Fin n, i ≠ u → g₁ p i ≤ μ_v := by
      intro i hiu
      rw [hg1_p]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hBarySingle, hiu, ↓reduceIte, mul_zero,
        zero_add]
      by_cases hiv : i = v
      · subst hiv
        simp [Ne.symm hzv]
      · by_cases hiz : i = z
        · subst hiz
          simp only [hiv, ↓reduceIte, mul_zero, mul_one, zero_add]
          dsimp [μ_v, μ_z]
          linarith
        · simp only [hiv, hiz, ↓reduceIte, mul_zero, add_zero]
          exact hμv_nonneg
    refine ⟨⟨z, hsqu, hsqv, hsqz, μ_u, μ_v, μ_z, hμu_third, hμv_nonneg, hμz_nonneg, hμsum, hp_eq⟩,
      ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hiu : i = u
      · subst hiu; exact le_rfl
      · calc g₁ p i ≤ μ_v := hg1_other_le i hiu
          _ ≤ μ_u := by dsimp [μ_u, μ_v]; linarith
          _ = g₁ p u := hg1_u.symm
    · intro hc₀_pos i hiu
      calc g₁ p i ≤ μ_v := hg1_other_le i hiu
        _ < μ_u := by dsimp [μ_u, μ_v]; linarith
        _ = g₁ p u := hg1_u.symm
    · intro s hs
      have hray_eq : (1 - s) • qPos u + s • p =
          ((1 - s) + s * μ_u) • qPos u + (s * μ_v) • qPos v + (s * μ_z) • qPos z := by
        rw [hp_eq]
        module
      have hs1_nonneg : 0 ≤ 1 - s := by linarith [hs.2]
      rw [hray_eq,
        hg1_perm ((1 - s) + s * μ_u) (s * μ_v) (s * μ_z)
          (add_nonneg hs1_nonneg (mul_nonneg hs.1 hμu_nonneg))
          (mul_nonneg hs.1 hμv_nonneg)
          (mul_nonneg hs.1 hμz_nonneg)
          (by nlinarith),
        hg1_p]
      module
    · intro h_ne
      have hv_erase : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
      have hsup_le : (Finset.univ.erase u).sup' h_ne (g₁ p) ≤ μ_v := by
        refine Finset.sup'_le h_ne (g₁ p) ?_
        intro i hi
        exact hg1_other_le i (Finset.mem_erase.mp hi).1
      have hle_sup : μ_v ≤ (Finset.univ.erase u).sup' h_ne (g₁ p) := by
        rw [← hg1_v]
        exact Finset.le_sup' (g₁ p) hv_erase
      have hsup_eq : (Finset.univ.erase u).sup' h_ne (g₁ p) = μ_v :=
        le_antisymm hsup_le hle_sup
      dsimp only [rhoU]
      rw [hg1_u, hsup_eq]
      dsimp [μ_u, μ_v]
      ring

  have hGammaSubStar : ∀ u : Fin n, dualGammaInt2D qPos dTris u ⊆ dualStar2D qPos dTris u := by
    rintro u p ⟨τ, hτ, huτ, v, hv, hp_seg⟩
    refine ⟨τ, hτ, huτ, v, hv, ?_⟩
    exact segment_subset_convexHull (by simp) (by simp) hp_seg

  have hStarCore : ∀ u ∈ DVerts, ∀ p ∈ dualStar2D qPos dTris u,
      (∀ i : Fin n, g₁ p i ≤ g₁ p u) ∧
      ((∀ i : Fin n, i ≠ u → g₁ p i < g₁ p u) ∨ p ∈ dualGammaInt2D qPos dTris u) ∧
      (∀ h_ne : (Finset.univ.erase u).Nonempty,
        0 ≤ rhoU u h_ne (g₁ p) ∧ rhoU u h_ne (g₁ p) ≤ 1 ∧
        (p ∈ dualGammaInt2D qPos dTris u → rhoU u h_ne (g₁ p) = 1)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) • qPos u + s • p ∈ dualStar2D qPos dTris u ∧
        g₁ ((1 - s) • qPos u + s • p) = (1 - s) • simpBarycenter n {u} + s • g₁ p ∧
        ∀ h_ne : (Finset.univ.erase u).Nonempty,
          rhoU u h_ne (g₁ ((1 - s) • qPos u + s • p)) = s * rhoU u h_ne (g₁ p)) := by
    rintro u _ p ⟨τ, hτ, huτ, v, hv, hp_hull⟩
    have hp_hull' := hp_hull
    dsimp only [triHull2D] at hp_hull'
    rw [hHull3] at hp_hull'
    obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hcsum, hp_eq⟩ := hp_hull'
    obtain ⟨_, hDom, hStrict, hRayG₁, hRhoVal⟩ :=
      hSubTriBary τ hτ u huτ v hv c₀ c₁ c₂ hc₀ hc₁ hc₂ hcsum
    refine ⟨hp_eq ▸ hDom, ?_, ?_, ?_⟩
    · by_cases hc₀_zero : c₀ = 0
      · right
        refine ⟨τ, hτ, huτ, v, hv, ?_⟩
        rw [segment_eq_image]
        refine ⟨c₂, ⟨hc₂, by linarith⟩, ?_⟩
        have hc₁_eq : c₁ = 1 - c₂ := by linarith
        rw [hp_eq, hc₀_zero, hc₁_eq, zero_smul, zero_add]
      · left
        have hc₀_pos : 0 < c₀ := lt_of_le_of_ne hc₀ (Ne.symm hc₀_zero)
        exact hp_eq ▸ hStrict hc₀_pos
    · intro h_ne
      have hrho_p : rhoU u h_ne (g₁ p) = 1 - c₀ := hp_eq ▸ hRhoVal h_ne
      refine ⟨by linarith, by linarith, ?_⟩
      rintro ⟨τ', hτ', huτ', v', hv', hp_seg'⟩
      rw [segment_eq_image] at hp_seg'
      rcases hp_seg' with ⟨θ, ⟨hθ0, hθ1⟩, hp_seg_eq⟩
      have hp_eq' : p =
          (0 : ℝ) • qPos u + (1 - θ) • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v') +
            θ • dTriCentroid2D qPos τ' := by
        rw [zero_smul, zero_add]
        exact hp_seg_eq.symm
      have hrho' := (hSubTriBary τ' hτ' u huτ' v' hv' 0 (1 - θ) θ
        le_rfl (by linarith) hθ0 (by ring)).2.2.2.2 h_ne
      rw [hp_eq']
      linarith
    · intro s hs
      have hRayStar : (1 - s) • qPos u + s • p ∈ dualStar2D qPos dTris u := by
        refine ⟨τ, hτ, huτ, v, hv, ?_⟩
        have hqu : qPos u ∈
            triHull2D (qPos u, (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v, dTriCentroid2D qPos τ) :=
          subset_convexHull ℝ _ (by simp)
        exact (convex_convexHull ℝ _) hqu hp_hull (by linarith [hs.2]) hs.1 (by ring)
      have hRayG : g₁ ((1 - s) • qPos u + s • p) = (1 - s) • simpBarycenter n {u} + s • g₁ p := by
        rw [hp_eq]
        exact hRayG₁ s hs
      refine ⟨hRayStar, hRayG, ?_⟩
      intro h_ne
      rw [hRayG]
      exact hRhoRay u h_ne (g₁ p) s hs.1

  have hConj2 : ∀ u ∈ DVerts,
      qPos u ∈ dualStar2D qPos dTris u ∧
      qPos u ∉ dualGammaInt2D qPos dTris u ∧
      dualGammaInt2D qPos dTris u ⊆ dualStar2D qPos dTris u ∧
      dualStar2D qPos dTris u ⊆ closedSquare2 1 ∧
      g₁ (qPos u) = simpBarycenter n {u} := by
    intro u hu
    obtain ⟨hg1_u, h_ne, τ₀, hτ₀, huτ₀, v₀, hv₀, _⟩ := hVertProps u hu
    have hq_in_star : qPos u ∈ dualStar2D qPos dTris u :=
      ⟨τ₀, hτ₀, huτ₀, v₀, hv₀, subset_convexHull ℝ _ (by simp)⟩
    have hq_not_gam : qPos u ∉ dualGammaInt2D qPos dTris u := by
      intro hgam
      have hrho1 : rhoU u h_ne (g₁ (qPos u)) = 1 :=
        ((hStarCore u hu (qPos u) hq_in_star).2.2.1 h_ne).2.2 hgam
      have hrho0 : rhoU u h_ne (simpBarycenter n {u}) = 0 := by
        simpa using hRhoRay u h_ne 0 0 le_rfl
      rw [hg1_u, hrho0] at hrho1
      norm_num at hrho1
    have hstar_sub_sq : dualStar2D qPos dTris u ⊆ closedSquare2 1 := by
      rintro p ⟨τ, hτ, huτ, v, hv, hp_hull⟩
      obtain ⟨z, hsqu, hsqv, hsqz, _⟩ :=
        (hSubTriBary τ hτ u huτ v hv 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
      have hm_sq : (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v ∈ closedSquare2 1 :=
        hConvSq hsqu hsqv (by norm_num) (by norm_num) (by norm_num)
      have hc_sq : dTriCentroid2D qPos τ ∈ closedSquare2 1 := by
        obtain ⟨_, _, _, h1, h2, h3⟩ := hTriProps τ hτ
        have hm23 : (1 / 2 : ℝ) • qPos τ.2.1 + (1 / 2 : ℝ) • qPos τ.2.2 ∈ closedSquare2 1 :=
          hConvSq h2 h3 (by norm_num) (by norm_num) (by norm_num)
        have hc_eq : dTriCentroid2D qPos τ =
            (1 / 3 : ℝ) • qPos τ.1 + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • qPos τ.2.1 + (1 / 2 : ℝ) • qPos τ.2.2) := by
          unfold dTriCentroid2D
          module
        rw [hc_eq]
        exact hConvSq h1 hm23 (by norm_num) (by norm_num) (by norm_num)
      refine convexHull_min ?_ hConvSq hp_hull
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact hsqu
      · exact hm_sq
      · exact hc_sq
    exact ⟨hq_in_star, hq_not_gam, hGammaSubStar u, hstar_sub_sq, hg1_u⟩

  have hConj1 : closedSquare2 1 = ⋃ u ∈ DVerts, dualStar2D qPos dTris u := by
    apply Set.Subset.antisymm
    · intro p hp
      rw [hSq.2.2] at hp
      rcases hp with ⟨T, hT_map, hp_T⟩
      rcases List.mem_map.mp hT_map with ⟨τ, hτ, rfl⟩
      obtain ⟨h12, h13, h23, _⟩ := hTriProps τ hτ
      dsimp only [triHull2D] at hp_T
      rw [hHull3] at hp_T
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hp_eq⟩ := hp_T
      have hOrderToStar : ∀ (u v w : Fin n),
          u ∈ dTriFinset τ → v ∈ dTriFinset τ \ {u} →
          dTriCentroid2D qPos τ = (1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos v + (1 / 3 : ℝ) • qPos w →
          ∀ μ_u μ_v μ_w : ℝ, 0 ≤ μ_w → μ_w ≤ μ_v → μ_v ≤ μ_u → μ_u + μ_v + μ_w = 1 →
            p = μ_u • qPos u + μ_v • qPos v + μ_w • qPos w →
            p ∈ ⋃ u' ∈ DVerts, dualStar2D qPos dTris u' := by
        intro u v w huτ hv_sdiff hcent μ_u μ_v μ_w h0w hwv hvu hμsum hp_comb
        have huD : u ∈ DVerts := (hDVerts u).mpr ⟨τ, hτ, huτ⟩
        refine Set.mem_iUnion₂.mpr ⟨u, huD, τ, hτ, huτ, v, hv_sdiff, ?_⟩
        dsimp only [triHull2D]
        rw [hHull3]
        refine ⟨μ_u - μ_v, 2 * (μ_v - μ_w), 3 * μ_w,
          by linarith, by linarith, by linarith, by linarith, ?_⟩
        rw [hcent, hp_comb]
        module
      have hmem1 : τ.1 ∈ dTriFinset τ := by simp [dTriFinset]
      have hmem2 : τ.2.1 ∈ dTriFinset τ := by simp [dTriFinset]
      have hmem3 : τ.2.2 ∈ dTriFinset τ := by simp [dTriFinset]
      rcases le_total α β with hαβ | hβα
      · rcases le_total β γ with hβγ | hγβ
        · exact hOrderToStar τ.2.2 τ.2.1 τ.1 hmem3
            (Finset.mem_sdiff.mpr ⟨hmem2, Finset.mem_singleton.not.mpr h23⟩)
            (by unfold dTriCentroid2D; abel) γ β α hα hαβ hβγ (by linarith)
            (by rw [hp_eq]; abel)
        · rcases le_total α γ with hαγ | hγα
          · exact hOrderToStar τ.2.1 τ.2.2 τ.1 hmem2
              (Finset.mem_sdiff.mpr ⟨hmem3, Finset.mem_singleton.not.mpr (Ne.symm h23)⟩)
              (by unfold dTriCentroid2D; abel) β γ α hα hαγ hγβ (by linarith)
              (by rw [hp_eq]; abel)
          · exact hOrderToStar τ.2.1 τ.1 τ.2.2 hmem2
              (Finset.mem_sdiff.mpr ⟨hmem1, Finset.mem_singleton.not.mpr h12⟩)
              (by unfold dTriCentroid2D; abel) β α γ hγ hγα hαβ (by linarith)
              (by rw [hp_eq]; abel)
      · rcases le_total β γ with hβγ | hγβ
        · rcases le_total α γ with hαγ | hγα
          · exact hOrderToStar τ.2.2 τ.1 τ.2.1 hmem3
              (Finset.mem_sdiff.mpr ⟨hmem1, Finset.mem_singleton.not.mpr h13⟩)
              (by unfold dTriCentroid2D; abel) γ α β hβ hβα hαγ (by linarith)
              (by rw [hp_eq]; abel)
          · exact hOrderToStar τ.1 τ.2.2 τ.2.1 hmem1
              (Finset.mem_sdiff.mpr ⟨hmem3, Finset.mem_singleton.not.mpr (Ne.symm h13)⟩)
              (by unfold dTriCentroid2D; abel) α γ β hβ hβγ hγα (by linarith)
              (by rw [hp_eq]; abel)
        · exact hOrderToStar τ.1 τ.2.1 τ.2.2 hmem1
            (Finset.mem_sdiff.mpr ⟨hmem2, Finset.mem_singleton.not.mpr (Ne.symm h12)⟩)
            rfl α β γ hγ hγβ hβα (by linarith) hp_eq
    · intro p hp
      rcases Set.mem_iUnion₂.mp hp with ⟨u, hu, hp_u⟩
      exact (hConj2 u hu).2.2.2.1 hp_u

  have hConj3 : ∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
      dualStar2D qPos dTris u ∩ dualStar2D qPos dTris v =
        dualGammaInt2D qPos dTris u ∩ dualGammaInt2D qPos dTris v := by
    intro u hu v hv huv
    apply Set.Subset.antisymm
    · rintro p ⟨hpu, hpv⟩
      obtain ⟨hDomU, hOrU, _⟩ := hStarCore u hu p hpu
      obtain ⟨hDomV, hOrV, _⟩ := hStarCore v hv p hpv
      have hpu_gam : p ∈ dualGammaInt2D qPos dTris u := by
        rcases hOrU with hStrictU | hgam
        · exact absurd (hStrictU v (Ne.symm huv)) (not_lt_of_ge (hDomV u))
        · exact hgam
      have hpv_gam : p ∈ dualGammaInt2D qPos dTris v := by
        rcases hOrV with hStrictV | hgam
        · exact absurd (hStrictV u huv) (not_lt_of_ge (hDomU v))
        · exact hgam
      exact ⟨hpu_gam, hpv_gam⟩
    · exact Set.inter_subset_inter (hGammaSubStar u) (hGammaSubStar v)

  have hExtreme3 : ∀ a b c μ₁ μ₂ μ₃ : ℝ,
      |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 →
      0 < μ₁ → 0 ≤ μ₂ → 0 ≤ μ₃ → μ₁ + μ₂ + μ₃ = 1 →
      |μ₁ * a + μ₂ * b + μ₃ * c| = 1 →
      a = μ₁ * a + μ₂ * b + μ₃ * c := by
    intro a b c μ₁ μ₂ μ₃ ha hb hc hμ₁ hμ₂ hμ₃ hsum habs
    rcases abs_le.mp ha with ⟨ha_lo, ha_hi⟩
    rcases abs_le.mp hb with ⟨hb_lo, hb_hi⟩
    rcases abs_le.mp hc with ⟨hc_lo, hc_hi⟩
    let x : ℝ := μ₁ * a + μ₂ * b + μ₃ * c
    rcases le_total 0 x with hx_nonneg | hx_nonpos
    · have hx1 : x = 1 := by
        have h := habs
        rw [show μ₁ * a + μ₂ * b + μ₃ * c = x from rfl, abs_of_nonneg hx_nonneg] at h
        exact h
      dsimp [x] at hx1 ⊢
      nlinarith
    · have hx_neg1 : x = -1 := by
        have h := habs
        rw [show μ₁ * a + μ₂ * b + μ₃ * c = x from rfl, abs_of_nonpos hx_nonpos] at h
        linarith
      dsimp [x] at hx_neg1 ⊢
      nlinarith

  have hConj4 : ∀ u ∈ DVerts, ∀ p ∈ dualStar2D qPos dTris u,
      (max (|p.1|) (|p.2|) = 1 → max (|(qPos u).1|) (|(qPos u).2|) = 1) ∧
      (∀ s ∈ Set.Ioc (0 : ℝ) 1,
        max (|(1 - s) * (qPos u).1 + s * p.1|) (|(1 - s) * (qPos u).2 + s * p.2|) = 1 ↔
          max (|p.1|) (|p.2|) = 1) := by
    intro u hu p hp
    have hp_sq : p ∈ closedSquare2 1 := (hConj2 u hu).2.2.2.1 hp
    have hqu_sq : qPos u ∈ closedSquare2 1 :=
      (hConj2 u hu).2.2.2.1 (hConj2 u hu).1
    rcases hp with ⟨τ, hτ, huτ, v, hv, hp_hull⟩
    dsimp only [triHull2D] at hp_hull
    rw [hHull3] at hp_hull
    obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hcsum, hp_eq⟩ := hp_hull
    obtain ⟨⟨z, hsqu, hsqv, hsqz, μ_u, μ_v, μ_z, hμu_third, hμv, hμz, hμsum, hp_bary⟩, _⟩ :=
      hSubTriBary τ hτ u huτ v hv c₀ c₁ c₂ hc₀ hc₁ hc₂ hcsum
    have hp_comb : p = μ_u • qPos u + μ_v • qPos v + μ_z • qPos z := hp_eq.trans hp_bary
    have hp1_comb : p.1 = μ_u * (qPos u).1 + μ_v * (qPos v).1 + μ_z * (qPos z).1 := by
      simpa using congrArg Prod.fst hp_comb
    have hp2_comb : p.2 = μ_u * (qPos u).2 + μ_v * (qPos v).2 + μ_z * (qPos z).2 := by
      simpa using congrArg Prod.snd hp_comb
    have hμu_pos : 0 < μ_u := by linarith
    have hImpVertAndRay : max (|p.1|) (|p.2|) = 1 →
        max (|(qPos u).1|) (|(qPos u).2|) = 1 ∧
        ∀ s ∈ Set.Ioc (0 : ℝ) 1,
          max (|(1 - s) * (qPos u).1 + s * p.1|) (|(1 - s) * (qPos u).2 + s * p.2|) = 1 := by
      intro hmax
      rcases max_choice (|p.1|) (|p.2|) with hm1 | hm2
      · have hp1_abs : |p.1| = 1 := hm1.symm.trans hmax
        have hqu1_eq : (qPos u).1 = p.1 := by
          have h := hExtreme3 (qPos u).1 (qPos v).1 (qPos z).1 μ_u μ_v μ_z
            hsqu.1 hsqv.1 hsqz.1 hμu_pos hμv hμz hμsum (hp1_comb ▸ hp1_abs)
          exact h.trans hp1_comb.symm
        have hqu_max : max (|(qPos u).1|) (|(qPos u).2|) = 1 := by
          rw [hqu1_eq, hp1_abs, max_eq_left hqu_sq.2]
        refine ⟨hqu_max, ?_⟩
        intro s hs
        have hray_sq : (1 - s) • qPos u + s • p ∈ closedSquare2 1 :=
          hConvSq hqu_sq hp_sq (by linarith [hs.2]) (le_of_lt hs.1) (by ring)
        have hray1 : (1 - s) * (qPos u).1 + s * p.1 = p.1 := by
          rw [hqu1_eq]; ring
        rw [hray1, hp1_abs]
        exact max_eq_left hray_sq.2
      · have hp2_abs : |p.2| = 1 := hm2.symm.trans hmax
        have hqu2_eq : (qPos u).2 = p.2 := by
          have h := hExtreme3 (qPos u).2 (qPos v).2 (qPos z).2 μ_u μ_v μ_z
            hsqu.2 hsqv.2 hsqz.2 hμu_pos hμv hμz hμsum (hp2_comb ▸ hp2_abs)
          exact h.trans hp2_comb.symm
        have hqu_max : max (|(qPos u).1|) (|(qPos u).2|) = 1 := by
          rw [hqu2_eq, hp2_abs, max_eq_right hqu_sq.1]
        refine ⟨hqu_max, ?_⟩
        intro s hs
        have hray_sq : (1 - s) • qPos u + s • p ∈ closedSquare2 1 :=
          hConvSq hqu_sq hp_sq (by linarith [hs.2]) (le_of_lt hs.1) (by ring)
        have hray2 : (1 - s) * (qPos u).2 + s * p.2 = p.2 := by
          rw [hqu2_eq]; ring
        rw [hray2, hp2_abs]
        exact max_eq_right hray_sq.1
    refine ⟨fun hmax => (hImpVertAndRay hmax).1, ?_⟩
    intro s hs
    constructor
    · intro hray_max
      rcases max_choice (|(1 - s) * (qPos u).1 + s * p.1|)
          (|(1 - s) * (qPos u).2 + s * p.2|) with hr1 | hr2
      · have hr1_abs : |s * p.1 + (1 - s) * (qPos u).1 + 0 * 0| = 1 := by
          have h := hr1.symm.trans hray_max
          ring_nf at h ⊢
          exact h
        have hp1_eq := hExtreme3 p.1 (qPos u).1 0 s (1 - s) 0
          hp_sq.1 hqu_sq.1 (by norm_num) hs.1 (by linarith [hs.2]) (le_rfl) (by ring) hr1_abs
        have hp1_abs : |p.1| = 1 := by rw [hp1_eq]; exact hr1_abs
        rw [hp1_abs]
        exact max_eq_left hp_sq.2
      · have hr2_abs : |s * p.2 + (1 - s) * (qPos u).2 + 0 * 0| = 1 := by
          have h := hr2.symm.trans hray_max
          ring_nf at h ⊢
          exact h
        have hp2_eq := hExtreme3 p.2 (qPos u).2 0 s (1 - s) 0
          hp_sq.2 hqu_sq.2 (by norm_num) hs.1 (by linarith [hs.2]) (le_rfl) (by ring) hr2_abs
        have hp2_abs : |p.2| = 1 := by rw [hp2_eq]; exact hr2_abs
        rw [hp2_abs]
        exact max_eq_right hp_sq.1
    · intro hmax
      exact (hImpVertAndRay hmax).2 s hs

  have hConj5 : closedCube3 1 = ⋃ u ∈ DVerts,
      (dualHalfPrism3D qPos dTris u true ∪ dualHalfPrism3D qPos dTris u false) := by
    apply Set.Subset.antisymm
    · intro x hx
      have hxy : (x 0, x 1) ∈ closedSquare2 1 := ⟨hx 0, hx 1⟩
      rw [hConj1] at hxy
      rcases Set.mem_iUnion₂.mp hxy with ⟨u, hu, hx_star⟩
      rcases abs_le.mp (hx 2) with ⟨hz_lo, hz_hi⟩
      refine Set.mem_iUnion₂.mpr ⟨u, hu, ?_⟩
      rcases le_total 0 (x 2) with hz_nonneg | hz_nonpos
      · exact Or.inl ⟨hx_star, ⟨hz_nonneg, hz_hi⟩⟩
      · exact Or.inr ⟨hx_star, ⟨hz_lo, hz_nonpos⟩⟩
    · intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨u, hu, hx_prism⟩
      have hstar_sub := (hConj2 u hu).2.2.2.1
      rcases hx_prism with ⟨hx_star, hz⟩ | ⟨hx_star, hz⟩
      · simp only [↓reduceIte] at hz
        have hxy := hstar_sub hx_star
        intro i
        fin_cases i
        · exact hxy.1
        · exact hxy.2
        · change |x 2| ≤ 1
          exact abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
      · simp only [Bool.false_eq_true, ↓reduceIte] at hz
        have hxy := hstar_sub hx_star
        intro i
        fin_cases i
        · exact hxy.1
        · exact hxy.2
        · change |x 2| ≤ 1
          exact abs_le.mpr ⟨hz.1, by linarith [hz.2]⟩

  have hConj6 : ∀ u₁ ∈ DVerts, ∀ u₂ ∈ DVerts, ∀ b₁ b₂ : Bool, (u₁, b₁) ≠ (u₂, b₂) →
      Disjoint (interior (dualHalfPrism3D qPos dTris u₁ b₁))
               (interior (dualHalfPrism3D qPos dTris u₂ b₂)) := by
    intro u₁ hu₁ u₂ hu₂ b₁ b₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hx₁_mem := interior_subset hx₁
    have hx₂_mem := interior_subset hx₂
    by_cases hb : b₁ = b₂
    · subst hb
      have hu_ne : u₁ ≠ u₂ := fun hu_eq => hne (congrArg (fun w => (w, b₁)) hu_eq)
      let p₀ : ℝ × ℝ := (x 0, x 1)
      have hp₀_1 : p₀ ∈ dualStar2D qPos dTris u₁ := hx₁_mem.1
      have hp₀_2 : p₀ ∈ dualStar2D qPos dTris u₂ := hx₂_mem.1
      have hg1_eq : g₁ p₀ u₁ = g₁ p₀ u₂ :=
        le_antisymm ((hStarCore u₂ hu₂ p₀ hp₀_2).1 u₁) ((hStarCore u₁ hu₁ p₀ hp₀_1).1 u₂)
      obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₂
      let d : R3 := BraidClosure.mkR3 ((qPos u₁).1 - x 0) ((qPos u₁).2 - x 1) 0
      have hd_denom_pos : 0 < ‖d‖ + 1 := by linarith [norm_nonneg d]
      let t₀ : ℝ := min ((ε / 2) / (‖d‖ + 1)) (1 / 2)
      have ht₀_pos : 0 < t₀ := lt_min (div_pos (by linarith) hd_denom_pos) (by norm_num)
      have ht₀_le_half : t₀ ≤ 1 / 2 := min_le_right _ _
      have ht₀_le_eps : t₀ ≤ (ε / 2) / (‖d‖ + 1) := min_le_left _ _
      let x' : R3 := x + t₀ • d
      have hx'_ball : x' ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : x' - x = t₀ • d := by dsimp [x']; abel
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht₀_pos]
        have h1 : t₀ * ‖d‖ ≤ t₀ * (‖d‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht₀_pos)
        have h2 : t₀ * (‖d‖ + 1) ≤ ε / 2 := by
          have := mul_le_mul_of_nonneg_right ht₀_le_eps (le_of_lt hd_denom_pos)
          rwa [div_mul_cancel₀ _ (ne_of_gt hd_denom_pos)] at this
        linarith
      have hx'_mem2 : x' ∈ dualHalfPrism3D qPos dTris u₂ b₁ :=
        interior_subset (hball hx'_ball)
      let p' : ℝ × ℝ := (x' 0, x' 1)
      have hp'_2 : p' ∈ dualStar2D qPos dTris u₂ := hx'_mem2.1
      have hp'_eq : p' = (1 - (1 - t₀)) • qPos u₁ + (1 - t₀) • p₀ := by
        ext
        · change x 0 + t₀ * (d 0) = (1 - (1 - t₀)) * (qPos u₁).1 + (1 - t₀) * (x 0)
          rw [hMk0]; ring
        · change x 1 + t₀ * (d 1) = (1 - (1 - t₀)) * (qPos u₁).2 + (1 - t₀) * (x 1)
          rw [hMk1]; ring
      have hg1_p' : g₁ p' =
          (1 - (1 - t₀)) • simpBarycenter n {u₁} + (1 - t₀) • g₁ p₀ := by
        rw [hp'_eq]
        exact ((hStarCore u₁ hu₁ p₀ hp₀_1).2.2.2 (1 - t₀) ⟨by linarith, by linarith⟩).2.1
      have hg1_p'_u1 : g₁ p' u₁ = t₀ + (1 - t₀) * g₁ p₀ u₂ := by
        rw [hg1_p', ← hg1_eq]
        simp [hBarySingle]
      have hg1_p'_u2 : g₁ p' u₂ = (1 - t₀) * g₁ p₀ u₂ := by
        rw [hg1_p']
        simp [hBarySingle, Ne.symm hu_ne]
      have hle_u2 : g₁ p' u₁ ≤ g₁ p' u₂ := (hStarCore u₂ hu₂ p' hp'_2).1 u₁
      linarith
    · let dz : R3 := BraidClosure.mkR3 0 0 1
      have hdz_pos : 0 < ‖dz‖ + 1 := by linarith [norm_nonneg dz]
      cases b₁ <;> cases b₂
      · exact absurd rfl hb
      · obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₁
        have hx2_zero : x 2 = 0 := le_antisymm hx₁_mem.2.2 hx₂_mem.2.1
        let δ : ℝ := (ε / 2) / (‖dz‖ + 1)
        have hδ_pos : 0 < δ := div_pos (by linarith) hdz_pos
        let x' : R3 := x + δ • dz
        have hx'_ball : x' ∈ Metric.ball x ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : x' - x = δ • dz := by dsimp [x']; abel
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
          have h1 : δ * ‖dz‖ ≤ δ * (‖dz‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ_pos)
          have h2 : δ * (‖dz‖ + 1) = ε / 2 :=
            div_mul_cancel₀ _ (ne_of_gt hdz_pos)
          linarith
        have hx'_mem1 : x' ∈ dualHalfPrism3D qPos dTris u₁ false :=
          interior_subset (hball hx'_ball)
        have hx'2_le : x' 2 ≤ 0 := hx'_mem1.2.2
        have hx'2_val : x' 2 = δ := by
          change x 2 + δ * (dz 2) = δ
          rw [hx2_zero, hMk2]; ring
        linarith
      · obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₁
        have hx2_zero : x 2 = 0 := le_antisymm hx₂_mem.2.2 hx₁_mem.2.1
        let δ : ℝ := (ε / 2) / (‖dz‖ + 1)
        have hδ_pos : 0 < δ := div_pos (by linarith) hdz_pos
        let x' : R3 := x + (-δ) • dz
        have hx'_ball : x' ∈ Metric.ball x ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : x' - x = (-δ) • dz := by dsimp [x']; abel
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
          have h1 : δ * ‖dz‖ ≤ δ * (‖dz‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ_pos)
          have h2 : δ * (‖dz‖ + 1) = ε / 2 :=
            div_mul_cancel₀ _ (ne_of_gt hdz_pos)
          linarith
        have hx'_mem1 : x' ∈ dualHalfPrism3D qPos dTris u₁ true :=
          interior_subset (hball hx'_ball)
        have hx'2_ge : 0 ≤ x' 2 := hx'_mem1.2.1
        have hx'2_val : x' 2 = -δ := by
          change x 2 + (-δ) * (dz 2) = -δ
          rw [hx2_zero, hMk2]; ring
        linarith
      · exact absurd rfl hb

  have hConj7 : ∀ u ∈ DVerts, ∀ b : Bool,
      let O_u : R3 := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
      (∀ tris : List (R3 × R3 × R3),
        dualCup3D qPos dTris u b = (⋃ F ∈ tris, surfTriHull F) →
        dualHalfPrism3D qPos dTris u b =
          (⋃ F ∈ tris, convexHull ℝ ({O_u, F.1, F.2.1, F.2.2} : Set R3))) ∧
      (∀ s₁ ∈ Set.Ioc (0 : ℝ) 1, ∀ s₂ ∈ Set.Ioc (0 : ℝ) 1,
        ∀ y₁ ∈ dualCup3D qPos dTris u b, ∀ y₂ ∈ dualCup3D qPos dTris u b,
        (1 - s₁) • O_u + s₁ • y₁ = (1 - s₂) • O_u + s₂ • y₂ →
        s₁ = s₂ ∧ y₁ = y₂) ∧
      (∀ p ∈ dualStar2D qPos dTris u, p ≠ qPos u →
        ∃ r ∈ Set.Ioc (0 : ℝ) 1, ∃ q ∈ dualGammaInt2D qPos dTris u,
          BraidClosure.mkR3 p.1 p.2 0 = (1 - r) • O_u + r • BraidClosure.mkR3 q.1 q.2 0 ∧
          BraidClosure.mkR3 q.1 q.2 0 ∈ dualCup3D qPos dTris u b ∧
          (1 - r) • simpBarycenter n {u} + r • g₁ q = g₁ p) := by
    intro u hu b O_u
    obtain ⟨_, h_ne, _⟩ := hVertProps u hu
    have h7c : ∀ p ∈ dualStar2D qPos dTris u, p ≠ qPos u →
        ∃ r ∈ Set.Ioc (0 : ℝ) 1, ∃ q ∈ dualGammaInt2D qPos dTris u,
          BraidClosure.mkR3 p.1 p.2 0 = (1 - r) • O_u + r • BraidClosure.mkR3 q.1 q.2 0 ∧
          BraidClosure.mkR3 q.1 q.2 0 ∈ dualCup3D qPos dTris u b ∧
          (1 - r) • simpBarycenter n {u} + r • g₁ q = g₁ p := by
      rintro p ⟨τ, hτ, huτ, v, hv, hp_hull⟩ hp_ne
      dsimp only [triHull2D] at hp_hull
      rw [hHull3] at hp_hull
      obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hcsum, hp_eq⟩ := hp_hull
      let m_uv := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
      let c_τ := dTriCentroid2D qPos τ
      let r : ℝ := c₁ + c₂
      have hr_le : r ≤ 1 := by dsimp [r]; linarith
      have hr_pos : 0 < r := by
        by_contra hnot
        have hle0 : r ≤ 0 := le_of_not_gt hnot
        have hc₁0 : c₁ = 0 := by dsimp [r] at hle0; linarith
        have hc₂0 : c₂ = 0 := by dsimp [r] at hle0; linarith
        have hc₀1 : c₀ = 1 := by linarith
        apply hp_ne
        rw [hp_eq, hc₀1, hc₁0, hc₂0]
        simp
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      let q : ℝ × ℝ := (c₁ / r) • m_uv + (c₂ / r) • c_τ
      have hq_gam : q ∈ dualGammaInt2D qPos dTris u := by
        refine ⟨τ, hτ, huτ, v, hv, ?_⟩
        rw [segment_eq_image]
        refine ⟨c₂ / r, ⟨div_nonneg hc₂ (le_of_lt hr_pos),
          (div_le_one hr_pos).mpr (by dsimp [r]; linarith)⟩, ?_⟩
        have hc₁r : 1 - c₂ / r = c₁ / r := by
          rw [one_sub_div hr_ne]
          dsimp [r]
          ring
        dsimp only [q, m_uv, c_τ]
        rw [hc₁r]
      have hp_ray2D : p = (1 - r) • qPos u + r • q := by
        have h1r : 1 - r = c₀ := by dsimp [r]; linarith
        dsimp only [q]
        rw [h1r, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hr_ne, mul_div_cancel₀ _ hr_ne,
          ← add_assoc]
        exact hp_eq
      refine ⟨r, ⟨hr_pos, hr_le⟩, q, hq_gam, ?_, ?_, ?_⟩
      · ext i
        fin_cases i
        · change p.1 = (1 - r) * (O_u 0) + r * ((BraidClosure.mkR3 q.1 q.2 0) 0)
          rw [hMk0, hMk0]
          simpa using congrArg Prod.fst hp_ray2D
        · change p.2 = (1 - r) * (O_u 1) + r * ((BraidClosure.mkR3 q.1 q.2 0) 1)
          rw [hMk1, hMk1]
          simpa using congrArg Prod.snd hp_ray2D
        · change (0 : ℝ) = (1 - r) * (O_u 2) + r * ((BraidClosure.mkR3 q.1 q.2 0) 2)
          rw [hMk2, hMk2]; ring
      · refine Or.inr ⟨hq_gam, ?_⟩
        rw [hMk2]
        cases b <;> norm_num
      · have hq_star : q ∈ dualStar2D qPos dTris u := hGammaSubStar u hq_gam
        have hray_g1 := ((hStarCore u hu q hq_star).2.2.2 r ⟨le_of_lt hr_pos, hr_le⟩).2.1
        rw [← hp_ray2D] at hray_g1
        exact hray_g1.symm

    have h7a : ∀ tris : List (R3 × R3 × R3),
        dualCup3D qPos dTris u b = (⋃ F ∈ tris, surfTriHull F) →
        dualHalfPrism3D qPos dTris u b =
          (⋃ F ∈ tris, convexHull ℝ ({O_u, F.1, F.2.1, F.2.2} : Set R3)) := by
      intro tris hCup
      apply Set.Subset.antisymm
      · rintro x ⟨hx_star, hxz⟩
        by_cases hp : (x 0, x 1) = qPos u
        · let z_b : ℝ := if b then 1 else -1
          let y_top : R3 := BraidClosure.mkR3 (qPos u).1 (qPos u).2 z_b
          have hy_top_cup : y_top ∈ dualCup3D qPos dTris u b :=
            Or.inl ⟨(hConj2 u hu).1, rfl⟩
          rw [hCup] at hy_top_cup
          rcases Set.mem_iUnion₂.mp hy_top_cup with ⟨F, hF, hy_top_F⟩
          refine Set.mem_iUnion₂.mpr ⟨F, hF, ?_⟩
          rw [hTetCone4]
          let s : ℝ := |x 2|
          have hs_props : 0 ≤ s ∧ s ≤ 1 ∧ s * z_b = x 2 := by
            dsimp [s, z_b]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hxz ⊢
              rw [abs_of_nonpos hxz.2]
              exact ⟨by linarith, by linarith, by ring⟩
            · simp only [↓reduceIte] at hxz ⊢
              rw [abs_of_nonneg hxz.1]
              exact ⟨hxz.1, hxz.2, by ring⟩
          have hx0 : x 0 = (qPos u).1 := congrArg Prod.fst hp
          have hx1 : x 1 = (qPos u).2 := congrArg Prod.snd hp
          by_cases hs0 : s = 0
          · left
            have hx2_0 : x 2 = 0 := by rw [← hs_props.2.2, hs0, zero_mul]
            ext i
            fin_cases i
            · exact hx0
            · exact hx1
            · exact hx2_0
          · right
            have hs_pos : 0 < s := lt_of_le_of_ne hs_props.1 (Ne.symm hs0)
            refine ⟨s, ⟨hs_pos, hs_props.2.1⟩, y_top, hy_top_F, ?_⟩
            ext i
            fin_cases i
            · change x 0 = (1 - s) * (O_u 0) + s * (y_top 0)
              rw [hx0, hMk0, hMk0]; ring
            · change x 1 = (1 - s) * (O_u 1) + s * (y_top 1)
              rw [hx1, hMk1, hMk1]; ring
            · change x 2 = (1 - s) * (O_u 2) + s * (y_top 2)
              rw [hMk2, hMk2, ← hs_props.2.2]; ring
        · obtain ⟨r, ⟨hr_pos, hr_le⟩, q, hq_gam, hray_eq, _, _⟩ := h7c (x 0, x 1) hx_star hp
          have hx0_eq : x 0 = (1 - r) * (qPos u).1 + r * q.1 := by
            have := congrArg (fun v : R3 => v 0) hray_eq
            simpa [O_u, hMk0] using this
          have hx1_eq : x 1 = (1 - r) * (qPos u).2 + r * q.2 := by
            have := congrArg (fun v : R3 => v 1) hray_eq
            simpa [O_u, hMk1] using this
          have hxz_abs : |x 2| ≤ 1 := by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hxz
              exact abs_le.mpr ⟨hxz.1, by linarith [hxz.2]⟩
            · simp only [↓reduceIte] at hxz
              exact abs_le.mpr ⟨by linarith [hxz.1], hxz.2⟩
          let s : ℝ := max r (|x 2|)
          have hs_pos : 0 < s := lt_of_lt_of_le hr_pos (le_max_left _ _)
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          have hs_le : s ≤ 1 := max_le hr_le hxz_abs
          let p_y : ℝ × ℝ := (1 - r / s) • qPos u + (r / s) • q
          let y : R3 := BraidClosure.mkR3 p_y.1 p_y.2 (x 2 / s)
          have hx_cone : x = (1 - s) • O_u + s • y := by
            ext i
            fin_cases i
            · change x 0 = (1 - s) * (O_u 0) + s * (y 0)
              dsimp only [O_u, y, p_y]
              rw [hMk0, hMk0, hx0_eq]
              simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
              field_simp [hs_ne]
              ring
            · change x 1 = (1 - s) * (O_u 1) + s * (y 1)
              dsimp only [O_u, y, p_y]
              rw [hMk1, hMk1, hx1_eq]
              simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
              field_simp [hs_ne]
              ring
            · change x 2 = (1 - s) * (O_u 2) + s * (y 2)
              dsimp only [O_u, y]
              rw [hMk2, hMk2]
              field_simp [hs_ne]
              ring
          have hy_cup : y ∈ dualCup3D qPos dTris u b := by
            rcases le_total r (|x 2|) with hrz | hzr
            · left
              have hs_eq_z : s = |x 2| := max_eq_right hrz
              have hpy_star : p_y ∈ dualStar2D qPos dTris u :=
                ((hStarCore u hu q (hGammaSubStar u hq_gam)).2.2.2 (r / s)
                  ⟨div_nonneg (le_of_lt hr_pos) (le_of_lt hs_pos),
                    (div_le_one hs_pos).mpr (le_max_left _ _)⟩).1
              refine ⟨hpy_star, ?_⟩
              change x 2 / s = if b then 1 else -1
              rw [hs_eq_z]
              cases b
              · simp only [Bool.false_eq_true, ↓reduceIte] at hxz ⊢
                have hx2_neg : x 2 < 0 := by
                  have habs_pos : 0 < |x 2| := lt_of_lt_of_le hr_pos hrz
                  rw [abs_of_nonpos hxz.2] at habs_pos
                  linarith
                rw [abs_of_neg hx2_neg, div_neg_eq_neg_div, div_self (ne_of_lt hx2_neg)]
              · simp only [↓reduceIte] at hxz ⊢
                have hx2_pos : 0 < x 2 := by
                  have habs_pos : 0 < |x 2| := lt_of_lt_of_le hr_pos hrz
                  rw [abs_of_nonneg hxz.1] at habs_pos
                  exact habs_pos
                rw [abs_of_pos hx2_pos, div_self (ne_of_gt hx2_pos)]
            · right
              have hs_eq_r : s = r := max_eq_left hzr
              have hpy_eq_q : p_y = q := by
                dsimp only [p_y]
                rw [hs_eq_r, div_self (ne_of_gt hr_pos)]
                simp
              refine ⟨?_, ?_⟩
              · change p_y ∈ dualGammaInt2D qPos dTris u
                rw [hpy_eq_q]
                exact hq_gam
              change if b then 0 ≤ x 2 / s ∧ x 2 / s ≤ 1 else -1 ≤ x 2 / s ∧ x 2 / s ≤ 0
              rw [hs_eq_r]
              cases b
              · simp only [Bool.false_eq_true, ↓reduceIte] at hxz ⊢
                have hx2_ge : -r ≤ x 2 := (abs_le.mp hzr).1
                exact ⟨(le_div_iff₀ hr_pos).mpr (by linarith),
                  div_nonpos_of_nonpos_of_nonneg hxz.2 (le_of_lt hr_pos)⟩
              · simp only [↓reduceIte] at hxz ⊢
                have hx2_le : x 2 ≤ r := (abs_le.mp hzr).2
                exact ⟨div_nonneg hxz.1 (le_of_lt hr_pos), (div_le_one hr_pos).mpr hx2_le⟩
          rw [hCup] at hy_cup
          rcases Set.mem_iUnion₂.mp hy_cup with ⟨F, hF, hyF⟩
          refine Set.mem_iUnion₂.mpr ⟨F, hF, ?_⟩
          rw [hTetCone4]
          exact Or.inr ⟨s, ⟨hs_pos, hs_le⟩, y, hyF, hx_cone⟩
      · intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨F, hF, hx_tet⟩
        rw [hTetCone4] at hx_tet
        rcases hx_tet with rfl | ⟨s, ⟨hs_pos, hs_le⟩, y, hyF, rfl⟩
        · refine ⟨(hConj2 u hu).1, ?_⟩
          rw [hMk2]
          cases b <;> norm_num
        · have hy_cup : y ∈ dualCup3D qPos dTris u b := by
            rw [hCup]
            exact Set.mem_iUnion₂.mpr ⟨F, hF, hyF⟩
          have hy_star : (y 0, y 1) ∈ dualStar2D qPos dTris u := by
            rcases hy_cup with ⟨hs_y, _⟩ | ⟨hg_y, _⟩
            · exact hs_y
            · exact hGammaSubStar u hg_y
          have hx_xy : (((1 - s) • O_u + s • y) 0, ((1 - s) • O_u + s • y) 1) =
              (1 - s) • qPos u + s • (y 0, y 1) := by
            ext
            · change (1 - s) * (O_u 0) + s * (y 0) = (1 - s) * (qPos u).1 + s * (y 0)
              rw [hMk0]
            · change (1 - s) * (O_u 1) + s * (y 1) = (1 - s) * (qPos u).2 + s * (y 1)
              rw [hMk1]
          have hx_star : (((1 - s) • O_u + s • y) 0, ((1 - s) • O_u + s • y) 1) ∈
              dualStar2D qPos dTris u := by
            rw [hx_xy]
            exact ((hStarCore u hu (y 0, y 1) hy_star).2.2.2 s ⟨le_of_lt hs_pos, hs_le⟩).1
          refine ⟨hx_star, ?_⟩
          have hx2_eq : ((1 - s) • O_u + s • y) 2 = s * y 2 := by
            change (1 - s) * (O_u 2) + s * (y 2) = s * y 2
            rw [hMk2]; ring
          rw [hx2_eq]
          rcases hy_cup with ⟨_, hy2⟩ | ⟨_, hy2⟩
          · cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hy2 ⊢
              rw [hy2]
              exact ⟨by linarith, by linarith⟩
            · simp only [↓reduceIte] at hy2 ⊢
              rw [hy2]
              exact ⟨by linarith, by linarith⟩
          · cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hy2 ⊢
              exact ⟨by nlinarith [hy2.1], mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs_pos) hy2.2⟩
            · simp only [↓reduceIte] at hy2 ⊢
              exact ⟨mul_nonneg (le_of_lt hs_pos) hy2.1, by nlinarith [hy2.2]⟩

    have hCupGauge : ∀ y ∈ dualCup3D qPos dTris u b, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        let x := (1 - s) • O_u + s • y
        max (rhoU u h_ne (g₁ (x 0, x 1))) (|x 2|) = s := by
      intro y hy s hs x
      have hy_star_and_max : (y 0, y 1) ∈ dualStar2D qPos dTris u ∧
          max (rhoU u h_ne (g₁ (y 0, y 1))) (|y 2|) = 1 := by
        rcases hy with ⟨hy_star, hy2⟩ | ⟨hy_gam, hy2⟩
        · have hrho_le : rhoU u h_ne (g₁ (y 0, y 1)) ≤ 1 :=
            ((hStarCore u hu (y 0, y 1) hy_star).2.2.1 h_ne).2.1
          have hy2_abs : |y 2| = 1 := by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hy2
              rw [hy2]; norm_num
            · simp only [↓reduceIte] at hy2
              rw [hy2]; norm_num
          exact ⟨hy_star, by rw [hy2_abs, max_eq_right hrho_le]⟩
        · have hy_star : (y 0, y 1) ∈ dualStar2D qPos dTris u := hGammaSubStar u hy_gam
          have hrho_eq : rhoU u h_ne (g₁ (y 0, y 1)) = 1 :=
            ((hStarCore u hu (y 0, y 1) hy_star).2.2.1 h_ne).2.2 hy_gam
          have hy2_abs : |y 2| ≤ 1 := by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hy2
              exact abs_le.mpr ⟨hy2.1, by linarith [hy2.2]⟩
            · simp only [↓reduceIte] at hy2
              exact abs_le.mpr ⟨by linarith [hy2.1], hy2.2⟩
          exact ⟨hy_star, by rw [hrho_eq, max_eq_left hy2_abs]⟩
      have hx_xy : (x 0, x 1) = (1 - s) • qPos u + s • (y 0, y 1) := by
        ext
        · change (1 - s) * (O_u 0) + s * (y 0) = (1 - s) * (qPos u).1 + s * (y 0)
          rw [hMk0]
        · change (1 - s) * (O_u 1) + s * (y 1) = (1 - s) * (qPos u).2 + s * (y 1)
          rw [hMk1]
      have hx_z : x 2 = s * y 2 := by
        change (1 - s) * (O_u 2) + s * (y 2) = s * y 2
        rw [hMk2]; ring
      have hrho_x : rhoU u h_ne (g₁ (x 0, x 1)) = s * rhoU u h_ne (g₁ (y 0, y 1)) := by
        rw [hx_xy]
        exact ((hStarCore u hu (y 0, y 1) hy_star_and_max.1).2.2.2 s
          ⟨le_of_lt hs.1, hs.2⟩).2.2 h_ne
      have habs_x : |x 2| = s * |y 2| := by
        rw [hx_z, abs_mul, abs_of_pos hs.1]
      rw [hrho_x, habs_x, ← mul_max_of_nonneg _ _ (le_of_lt hs.1), hy_star_and_max.2, mul_one]

    have h7b : ∀ s₁ ∈ Set.Ioc (0 : ℝ) 1, ∀ s₂ ∈ Set.Ioc (0 : ℝ) 1,
        ∀ y₁ ∈ dualCup3D qPos dTris u b, ∀ y₂ ∈ dualCup3D qPos dTris u b,
        (1 - s₁) • O_u + s₁ • y₁ = (1 - s₂) • O_u + s₂ • y₂ →
        s₁ = s₂ ∧ y₁ = y₂ := by
      intro s₁ hs₁ s₂ hs₂ y₁ hy₁ y₂ hy₂ heq
      have hs_eq : s₁ = s₂ := by
        have h1 := hCupGauge y₁ hy₁ s₁ hs₁
        have h2 := hCupGauge y₂ hy₂ s₂ hs₂
        dsimp only at h1 h2
        rw [heq] at h1
        exact h1.symm.trans h2
      subst hs_eq
      have hsmul_eq : s₁ • y₁ = s₁ • y₂ := add_left_cancel heq
      have hs₁_ne : s₁ ≠ 0 := ne_of_gt hs₁.1
      refine ⟨rfl, ?_⟩
      calc y₁ = s₁⁻¹ • (s₁ • y₁) := (inv_smul_smul₀ hs₁_ne y₁).symm
        _ = s₁⁻¹ • (s₁ • y₂) := by rw [hsmul_eq]
        _ = y₂ := inv_smul_smul₀ hs₁_ne y₂

    exact ⟨h7a, h7b, h7c⟩

  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5, hConj6, hConj7⟩


theorem link_flag_cone_inversion_and_bdry_equiv : ∀ (K₁ : CombMan3),
      (∀ u : Fin K₁.n,
        simpBarycenter K₁.n {u} ∈ K₁.bdryCarrier ↔
          ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ u ∈ f) ∧
      (∀ (u v : Fin K₁.n) (s : ℝ) (z : Fin K₁.n → ℝ),
        v ≠ u → s ∈ Set.Icc (0 : ℝ) 1 →
        z ∈ dualStarCarrier3D K₁ u →
        (1 - s) • simpBarycenter K₁.n {u} + s • z ∈ dualStarCarrier3D K₁ v →
        s = 1 ∧ z ∈ dualStarCarrier3D K₁ v) ∧
      (∀ (u : Fin K₁.n) (s₁ s₂ : Finset (Fin K₁.n))
          (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        t₁ ∈ K₁.tets →
        ({u} : Finset (Fin K₁.n)) ⊂ s₁ →
        s₁ ⊂ s₂ →
        s₂ ⊂ tetFinset t₁ →
        u ∈ tetFinset t₁ ∧
        convexHull ℝ ({simpBarycenter K₁.n {u}, simpBarycenter K₁.n s₁,
          simpBarycenter K₁.n s₂, simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) ⊆
            simplexCarrier K₁.n (tetFinset t₁) ∩ dualStarCarrier3D K₁ u ∧
        (Finset.univ.erase u).Nonempty ∧
        ∀ z ∈ convexHull ℝ ({simpBarycenter K₁.n s₁, simpBarycenter K₁.n s₂,
            simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)),
          ∀ s ∈ Set.Icc (0 : ℝ) 1,
            let w := (1 - s) • simpBarycenter K₁.n {u} + s • z
            (∀ h_ne : (Finset.univ.erase u).Nonempty,
              (1 - w u) + (Finset.univ.erase u).sup' h_ne w = s) ∧
            (0 < s → (w ∈ K₁.bdryCarrier ↔ z ∈ K₁.bdryCarrier))) :=
by
  intro K₁
  have hSingleDiag : ∀ (n : ℕ) (u : Fin n), simpBarycenter n {u} u = 1 := by
    intro n u
    simp [simpBarycenter]
  have hSingleOff : ∀ (n : ℕ) (u i : Fin n), i ≠ u → simpBarycenter n {u} i = 0 := by
    intro n u i hne
    simp [simpBarycenter, hne]
  have hConvSimplex : ∀ (n : ℕ) (S : Finset (Fin n)), Convex ℝ (simplexCarrier n S) := by
    intro n S x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2.1, hy.2.1,
        mul_one, mul_one, hab]
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi,
        mul_zero, add_zero]
  have hBaryMemSimplex : ∀ (n : ℕ) (s' S : Finset (Fin n)),
      s'.Nonempty → s' ⊆ S → simpBarycenter n s' ∈ simplexCarrier n S := by
    intro n s' S hs'_ne hsub
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp only [simpBarycenter]
      split_ifs
      · exact div_nonneg zero_le_one (Nat.cast_nonneg s'.card)
      · exact le_rfl
    · have hc_pos : 0 < s'.card := Finset.card_pos.mpr hs'_ne
      have hc_ne : (s'.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc_pos)
      dsimp only [simpBarycenter]
      rw [Fintype.sum_ite_mem s' (fun _ : Fin n => (1 : ℝ) / (s'.card : ℝ)),
        Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hc_ne]
    · intro i hi_not_S
      have hi_not_s' : i ∉ s' := fun h => hi_not_S (hsub h)
      simp [simpBarycenter, hi_not_s']
  refine ⟨?_, ?_, ?_⟩
  · intro u
    constructor
    · rintro ⟨f, hf_bdry, _, _, h_supp⟩
      refine ⟨f, hf_bdry, ?_⟩
      by_contra hu_not_f
      have h0 : simpBarycenter K₁.n {u} u = 0 := h_supp u hu_not_f
      have h1 : simpBarycenter K₁.n {u} u = 1 := hSingleDiag K₁.n u
      linarith
    · rintro ⟨f, hf_bdry, hu_f⟩
      exact ⟨f, hf_bdry,
        hBaryMemSimplex K₁.n {u} f ⟨u, Finset.mem_singleton_self u⟩
          (Finset.singleton_subset_iff.mpr hu_f)⟩
  · intro u v s z hvu hs hz hw
    rcases hs with ⟨hs0, hs1⟩
    have hw_u : ((1 - s) • simpBarycenter K₁.n {u} + s • z) u = (1 - s) + s * z u := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSingleDiag K₁.n u, mul_one]
    have hw_v : ((1 - s) • simpBarycenter K₁.n {u} + s • z) v = s * z v := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSingleOff K₁.n u v hvu,
        mul_zero, zero_add]
    have hw_dom : (1 - s) + s * z u ≤ s * z v := by
      have h := hw.2 u
      rwa [hw_u, hw_v] at h
    have hz_dom : s * z v ≤ s * z u := mul_le_mul_of_nonneg_left (hz.2 v) hs0
    have hs_eq : s = 1 := by linarith
    refine ⟨hs_eq, ?_⟩
    simpa [hs_eq] using hw
  · intro u s₁ s₂ t₁ ht₁ hs₁ hs₂ hs₃
    let s₃ : Finset (Fin K₁.n) := tetFinset t₁
    have hu_s₁ : u ∈ s₁ := hs₁.1 (Finset.mem_singleton_self u)
    have hu_s₂ : u ∈ s₂ := hs₂.1 hu_s₁
    have hu_s₃ : u ∈ s₃ := hs₃.1 hu_s₂
    obtain ⟨v₁, hv₁_s₁, hv₁_not_u⟩ := Finset.exists_of_ssubset hs₁
    have hv₁_ne : v₁ ≠ u := by
      simpa only [Finset.mem_singleton] using hv₁_not_u
    have hv₁_erase : v₁ ∈ Finset.univ.erase u :=
      Finset.mem_erase.mpr ⟨hv₁_ne, Finset.mem_univ v₁⟩
    have hEraseNe : (Finset.univ.erase u).Nonempty := ⟨v₁, hv₁_erase⟩
    have hv₁_s₂ : v₁ ∈ s₂ := hs₂.1 hv₁_s₁
    have hv₁_s₃ : v₁ ∈ s₃ := hs₃.1 hv₁_s₂
    have hs₃_card : s₃.card ≤ 4 := by
      dsimp only [s₃, tetFinset]
      have h1 := Finset.card_insert_le t₁.1 ({t₁.2.1, t₁.2.2.1, t₁.2.2.2} : Finset (Fin K₁.n))
      have h2 := Finset.card_insert_le t₁.2.1 ({t₁.2.2.1, t₁.2.2.2} : Finset (Fin K₁.n))
      have h3 := Finset.card_insert_le t₁.2.2.1 ({t₁.2.2.2} : Finset (Fin K₁.n))
      have h4 : ({t₁.2.2.2} : Finset (Fin K₁.n)).card = 1 := Finset.card_singleton t₁.2.2.2
      omega
    let T_star : Set (Fin K₁.n → ℝ) :=
      {x | x ∈ simplexCarrier K₁.n s₃ ∧ ∀ i : Fin K₁.n, x i ≤ x u}
    have hConvT : Convex ℝ T_star := by
      intro x hx y hy a b ha hb hab
      refine ⟨hConvSimplex K₁.n s₃ hx.1 hy.1 ha hb hab, ?_⟩
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) ha)
        (mul_le_mul_of_nonneg_left (hy.2 i) hb)
    have hVertInT : ∀ s' : Finset (Fin K₁.n), u ∈ s' → s' ⊆ s₃ →
        simpBarycenter K₁.n s' ∈ T_star := by
      intro s' hu' hsub'
      refine ⟨hBaryMemSimplex K₁.n s' s₃ ⟨u, hu'⟩ hsub', ?_⟩
      intro i
      dsimp only [simpBarycenter]
      simp only [hu', ↓reduceIte]
      split_ifs
      · exact le_rfl
      · exact div_nonneg zero_le_one (Nat.cast_nonneg s'.card)
    have hHull4_T :
        convexHull ℝ ({simpBarycenter K₁.n {u}, simpBarycenter K₁.n s₁,
          simpBarycenter K₁.n s₂, simpBarycenter K₁.n s₃} : Set (Fin K₁.n → ℝ)) ⊆ T_star := by
      refine convexHull_min ?_ hConvT
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hVertInT {u} (Finset.mem_singleton_self u) (Finset.singleton_subset_iff.mpr hu_s₃)
      · exact hVertInT s₁ hu_s₁ (hs₂.1.trans hs₃.1)
      · exact hVertInT s₂ hu_s₂ hs₃.1
      · exact hVertInT s₃ hu_s₃ Finset.Subset.rfl
    have hHull4_sub :
        convexHull ℝ ({simpBarycenter K₁.n {u}, simpBarycenter K₁.n s₁,
          simpBarycenter K₁.n s₂, simpBarycenter K₁.n s₃} : Set (Fin K₁.n → ℝ)) ⊆
          simplexCarrier K₁.n s₃ ∩ dualStarCarrier3D K₁ u := by
      intro x hx
      rcases hHull4_T hx with ⟨hx_simp, hx_dom⟩
      exact ⟨hx_simp, ⟨⟨t₁, ht₁, hx_simp⟩, hx_dom⟩⟩
    let C_z : Set (Fin K₁.n → ℝ) :=
      {z | z ∈ simplexCarrier K₁.n s₃ ∧ z v₁ = z u ∧
        (∀ i : Fin K₁.n, z i ≤ z u) ∧ (1 / 4 : ℝ) ≤ z u}
    have hConvCz : Convex ℝ C_z := by
      intro x hx y hy a b ha hb hab
      refine ⟨hConvSimplex K₁.n s₃ hx.1 hy.1 ha hb hab, ?_, ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.1, hy.2.1]
      · intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hx.2.2.1 i) ha)
          (mul_le_mul_of_nonneg_left (hy.2.2.1 i) hb)
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hxu : (1 / 4 : ℝ) ≤ x u := hx.2.2.2
        have hyu : (1 / 4 : ℝ) ≤ y u := hy.2.2.2
        nlinarith
    have hVertInCz : ∀ s' : Finset (Fin K₁.n), u ∈ s' → v₁ ∈ s' → s' ⊆ s₃ →
        simpBarycenter K₁.n s' ∈ C_z := by
      intro s' hu' hv₁' hsub'
      rcases hVertInT s' hu' hsub' with ⟨hs'_simp, hs'_dom⟩
      refine ⟨hs'_simp, ?_, hs'_dom, ?_⟩
      · simp only [simpBarycenter, hv₁', hu', ↓reduceIte]
      · have hc_pos_nat : 0 < s'.card := Finset.card_pos.mpr ⟨u, hu'⟩
        have hc_pos : (0 : ℝ) < (s'.card : ℝ) := Nat.cast_pos.mpr hc_pos_nat
        have hc_le4_nat : s'.card ≤ 4 := (Finset.card_le_card hsub').trans hs₃_card
        have hc_le4 : (s'.card : ℝ) ≤ 4 := by exact_mod_cast hc_le4_nat
        simp only [simpBarycenter, hu', ↓reduceIte]
        exact one_div_le_one_div_of_le hc_pos hc_le4
    have hHull3_Cz :
        convexHull ℝ ({simpBarycenter K₁.n s₁, simpBarycenter K₁.n s₂,
          simpBarycenter K₁.n s₃} : Set (Fin K₁.n → ℝ)) ⊆ C_z := by
      refine convexHull_min ?_ hConvCz
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact hVertInCz s₁ hu_s₁ hv₁_s₁ (hs₂.1.trans hs₃.1)
      · exact hVertInCz s₂ hu_s₂ hv₁_s₂ hs₃.1
      · exact hVertInCz s₃ hu_s₃ hv₁_s₃ Finset.Subset.rfl
    refine ⟨hu_s₃, hHull4_sub, hEraseNe, ?_⟩
    intro z hz_hull s hs
    rcases hs with ⟨hs0, hs1⟩
    rcases hHull3_Cz hz_hull with ⟨hz_simp, hz_tie, hz_dom, hz_ge⟩
    dsimp only
    let w : Fin K₁.n → ℝ := (1 - s) • simpBarycenter K₁.n {u} + s • z
    have hw_u : w u = (1 - s) + s * z u := by
      simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSingleDiag K₁.n u, mul_one]
    have hw_off : ∀ i : Fin K₁.n, i ≠ u → w i = s * z i := by
      intro i hi
      simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSingleOff K₁.n u i hi,
        mul_zero, zero_add]
    refine ⟨?_, ?_⟩
    · intro h_ne
      have hSup : (Finset.univ.erase u).sup' h_ne w = s * z u := by
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le h_ne w ?_
          intro i hi
          have hi_ne : i ≠ u := (Finset.mem_erase.mp hi).1
          rw [hw_off i hi_ne]
          exact mul_le_mul_of_nonneg_left (hz_dom i) hs0
        · refine (Finset.le_sup'_iff h_ne).mpr ⟨v₁, hv₁_erase, ?_⟩
          rw [hw_off v₁ hv₁_ne, hz_tie]
      change (1 - w u) + (Finset.univ.erase u).sup' h_ne w = s
      rw [hw_u, hSup]
      ring
    · intro hs_pos
      have hw_simp : w ∈ simplexCarrier K₁.n s₃ :=
        hConvSimplex K₁.n s₃
          (hBaryMemSimplex K₁.n {u} s₃ ⟨u, Finset.mem_singleton_self u⟩
            (Finset.singleton_subset_iff.mpr hu_s₃))
          hz_simp (by linarith) hs0 (by ring)
      have hZeroIff : ∀ i : Fin K₁.n, w i = 0 ↔ z i = 0 := by
        intro i
        by_cases hi : i = u
        · rw [hi]
          have hzu_pos : 0 < z u := by linarith
          have hsz_pos : 0 < s * z u := mul_pos hs_pos hzu_pos
          have hwu_pos : 0 < w u := by linarith [hw_u]
          exact ⟨fun h => absurd h (ne_of_gt hwu_pos), fun h => absurd h (ne_of_gt hzu_pos)⟩
        · rw [hw_off i hi, mul_eq_zero]
          exact ⟨fun h => h.resolve_left (ne_of_gt hs_pos), fun h => Or.inr h⟩
      have hSimpIff : ∀ f : Finset (Fin K₁.n),
          w ∈ simplexCarrier K₁.n f ↔ z ∈ simplexCarrier K₁.n f := by
        intro f
        constructor
        · intro hw_f
          exact ⟨hz_simp.1, hz_simp.2.1, fun i hi_not => (hZeroIff i).mp (hw_f.2.2 i hi_not)⟩
        · intro hz_f
          exact ⟨hw_simp.1, hw_simp.2.1, fun i hi_not => (hZeroIff i).mpr (hz_f.2.2 i hi_not)⟩
      change w ∈ K₁.bdryCarrier ↔ z ∈ K₁.bdryCarrier
      constructor
      · rintro ⟨f, hf_bdry, hw_f⟩
        exact ⟨f, hf_bdry, (hSimpIff f).mp hw_f⟩
      · rintro ⟨f, hf_bdry, hz_f⟩
        exact ⟨f, hf_bdry, (hSimpIff f).mpr hz_f⟩


theorem cube_bdry_sign_definite_conforming_triangulation : ∀ (planes : List (R3 × ℝ)),
      ∃ tris : List (R3 × R3 × R3),
        IsConformingTriList tris ∧
        surfCarrier tris = plCubeBdry 1 ∧
        (∀ d ∈ tris, ∃ k : Fin 3, ∃ σ : ℝ,
          (σ = 1 ∨ σ = -1) ∧ ∀ v ∈ surfTriVerts d, v ∈ closedCube3 1 ∧ v k = σ) ∧
        (∀ d ∈ tris, ∀ p ∈ planes,
          (∀ x ∈ surfTriHull d, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ surfTriHull d, p.2 ≤ inner ℝ p.1 x)) :=
by
  classical
  
  have hCramerExpand : ∀ (t : R3 × R3 × R3) (x : R3), cbdt_det t ≠ 0 →
      x = cbdt_bary1 t x • t.1 + cbdt_bary2 t x • t.2.1 + cbdt_bary3 t x • t.2.2 := by
    intro t x hD
    ext i
    have hId : cbdt_det t * x i =
        det3Vec x t.2.1 t.2.2 * t.1 i +
        det3Vec t.1 x t.2.2 * t.2.1 i +
        det3Vec t.1 t.2.1 x * t.2.2 i := by
      fin_cases i <;> dsimp [cbdt_det, det3Vec] <;> ring
    change x i = cbdt_bary1 t x * t.1 i + cbdt_bary2 t x * t.2.1 i + cbdt_bary3 t x * t.2.2 i
    dsimp [cbdt_bary1, cbdt_bary2, cbdt_bary3]
    field_simp [hD]
    linarith [hId]

  have hBaryOfComb : ∀ (t : R3 × R3 × R3) (c₁ c₂ c₃ : ℝ), cbdt_det t ≠ 0 →
      let z := c₁ • t.1 + c₂ • t.2.1 + c₃ • t.2.2
      cbdt_bary1 t z = c₁ ∧ cbdt_bary2 t z = c₂ ∧ cbdt_bary3 t z = c₃ := by
    intro t c₁ c₂ c₃ hD
    dsimp only [cbdt_bary1, cbdt_bary2, cbdt_bary3]
    have h1 : det3Vec (c₁ • t.1 + c₂ • t.2.1 + c₃ • t.2.2) t.2.1 t.2.2 = c₁ * cbdt_det t := by
      dsimp [cbdt_det, det3Vec]; ring
    have h2 : det3Vec t.1 (c₁ • t.1 + c₂ • t.2.1 + c₃ • t.2.2) t.2.2 = c₂ * cbdt_det t := by
      dsimp [cbdt_det, det3Vec]; ring
    have h3 : det3Vec t.1 t.2.1 (c₁ • t.1 + c₂ • t.2.1 + c₃ • t.2.2) = c₃ * cbdt_det t := by
      dsimp [cbdt_det, det3Vec]; ring
    exact ⟨by rw [h1, mul_div_cancel_right₀ _ hD],
           by rw [h2, mul_div_cancel_right₀ _ hD],
           by rw [h3, mul_div_cancel_right₀ _ hD]⟩

  have hBaryLin : ∀ (t : R3 × R3 × R3) (a b : ℝ) (x y : R3),
      cbdt_bary1 t (a • x + b • y) = a * cbdt_bary1 t x + b * cbdt_bary1 t y ∧
      cbdt_bary2 t (a • x + b • y) = a * cbdt_bary2 t x + b * cbdt_bary2 t y ∧
      cbdt_bary3 t (a • x + b • y) = a * cbdt_bary3 t x + b * cbdt_bary3 t y := by
    intro t a b x y
    dsimp [cbdt_bary1, cbdt_bary2, cbdt_bary3, det3Vec]
    exact ⟨by ring, by ring, by ring⟩

  have hNotCol : ∀ (t : R3 × R3 × R3), cbdt_det t ≠ 0 → ¬ Collinear ℝ (surfTriVerts t) := by
    intro t hD hCol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hCol
    rcases hCol with ⟨p₀, w, hLine⟩
    obtain ⟨r₁, hr₁⟩ := hLine t.1 (by simp [surfTriVerts])
    obtain ⟨r₂, hr₂⟩ := hLine t.2.1 (by simp [surfTriVerts])
    obtain ⟨r₃, hr₃⟩ := hLine t.2.2 (by simp [surfTriVerts])
    rw [vadd_eq_add] at hr₁ hr₂ hr₃
    apply hD
    dsimp [cbdt_det]
    rw [hr₁, hr₂, hr₃]
    dsimp [det3Vec]
    ring

  have hMemHullOfBary : ∀ (t : R3 × R3 × R3) (c₁ c₂ c₃ : ℝ),
      0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₁ + c₂ + c₃ = 1 →
      c₁ • t.1 + c₂ • t.2.1 + c₃ • t.2.2 ∈ surfTriHull t := by
    intro t c₁ c₂ c₃ hc₁ hc₂ hc₃ hsum
    have hv1 : t.1 ∈ surfTriHull t := subset_convexHull ℝ (surfTriVerts t) (by simp [surfTriVerts])
    have hv2 : t.2.1 ∈ surfTriHull t := subset_convexHull ℝ (surfTriVerts t) (by simp [surfTriVerts])
    have hv3 : t.2.2 ∈ surfTriHull t := subset_convexHull ℝ (surfTriVerts t) (by simp [surfTriVerts])
    have hConv : Convex ℝ (surfTriHull t) := convex_convexHull ℝ (surfTriVerts t)
    rcases lt_or_eq_of_le (add_nonneg hc₁ hc₂) with hpos | hzero
    · have hpos_ne : c₁ + c₂ ≠ 0 := ne_of_gt hpos
      let m : R3 := (c₁ / (c₁ + c₂)) • t.1 + (c₂ / (c₁ + c₂)) • t.2.1
      have hm : m ∈ surfTriHull t :=
        hConv hv1 hv2 (div_nonneg hc₁ (le_of_lt hpos)) (div_nonneg hc₂ (le_of_lt hpos))
          (by field_simp [hpos_ne])
      have hcomb : (c₁ + c₂) • m + c₃ • t.2.2 = c₁ • t.1 + c₂ • t.2.1 + c₃ • t.2.2 := by
        ext i
        dsimp only [m]
        change (c₁ + c₂) * ((c₁ / (c₁ + c₂)) * t.1 i + (c₂ / (c₁ + c₂)) * t.2.1 i) + c₃ * t.2.2 i =
          c₁ * t.1 i + c₂ * t.2.1 i + c₃ * t.2.2 i
        field_simp [hpos_ne]
      rw [← hcomb]
      exact hConv hm hv3 (le_of_lt hpos) hc₃ hsum
    · have hc₁0 : c₁ = 0 := by linarith
      have hc₂0 : c₂ = 0 := by linarith
      have hc₃1 : c₃ = 1 := by linarith
      rw [hc₁0, hc₂0, hc₃1]
      simpa using hv3

  have hHullIff : ∀ (t : R3 × R3 × R3) (x : R3), cbdt_det t ≠ 0 →
      (x ∈ surfTriHull t ↔
        0 ≤ cbdt_bary1 t x ∧ 0 ≤ cbdt_bary2 t x ∧ 0 ≤ cbdt_bary3 t x ∧
        cbdt_bary1 t x + cbdt_bary2 t x + cbdt_bary3 t x = 1) := by
    intro t x hD
    constructor
    · intro hx
      let S : Set R3 := {z | 0 ≤ cbdt_bary1 t z ∧ 0 ≤ cbdt_bary2 t z ∧ 0 ≤ cbdt_bary3 t z ∧
        cbdt_bary1 t z + cbdt_bary2 t z + cbdt_bary3 t z = 1}
      have hConvS : Convex ℝ S := by
        intro z₁ hz₁ z₂ hz₂ a b ha hb hab
        obtain ⟨l1, l2, l3⟩ := hBaryLin t a b z₁ z₂
        rcases hz₁ with ⟨h1a, h1b, h1c, h1s⟩
        rcases hz₂ with ⟨h2a, h2b, h2c, h2s⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [l1]; exact add_nonneg (mul_nonneg ha h1a) (mul_nonneg hb h2a)
        · rw [l2]; exact add_nonneg (mul_nonneg ha h1b) (mul_nonneg hb h2b)
        · rw [l3]; exact add_nonneg (mul_nonneg ha h1c) (mul_nonneg hb h2c)
        · rw [l1, l2, l3]
          calc a * cbdt_bary1 t z₁ + b * cbdt_bary1 t z₂ +
                (a * cbdt_bary2 t z₁ + b * cbdt_bary2 t z₂) +
                (a * cbdt_bary3 t z₁ + b * cbdt_bary3 t z₂)
              = a * (cbdt_bary1 t z₁ + cbdt_bary2 t z₁ + cbdt_bary3 t z₁) +
                b * (cbdt_bary1 t z₂ + cbdt_bary2 t z₂ + cbdt_bary3 t z₂) := by ring
            _ = a * 1 + b * 1 := by rw [h1s, h2s]
            _ = 1 := by linarith
      have hSubS : surfTriVerts t ⊆ S := by
        intro v hv
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl
        · have hb := hBaryOfComb t 1 0 0 hD
          simp only [one_smul, zero_smul, add_zero] at hb
          exact ⟨by linarith [hb.1], by linarith [hb.2.1], by linarith [hb.2.2],
            by linarith [hb.1, hb.2.1, hb.2.2]⟩
        · have hb := hBaryOfComb t 0 1 0 hD
          simp only [one_smul, zero_smul, zero_add, add_zero] at hb
          exact ⟨by linarith [hb.1], by linarith [hb.2.1], by linarith [hb.2.2],
            by linarith [hb.1, hb.2.1, hb.2.2]⟩
        · have hb := hBaryOfComb t 0 0 1 hD
          simp only [one_smul, zero_smul, zero_add] at hb
          exact ⟨by linarith [hb.1], by linarith [hb.2.1], by linarith [hb.2.2],
            by linarith [hb.1, hb.2.1, hb.2.2]⟩
      exact convexHull_min hSubS hConvS hx
    · rintro ⟨hb₁, hb₂, hb₃, hsum⟩
      rw [hCramerExpand t x hD]
      exact hMemHullOfBary t _ _ _ hb₁ hb₂ hb₃ hsum

  have hSegBary : ∀ (t : R3 × R3 × R3) (x : R3), cbdt_det t ≠ 0 →
      (x ∈ segment ℝ t.1 t.2.1 ↔
        0 ≤ cbdt_bary1 t x ∧ 0 ≤ cbdt_bary2 t x ∧ cbdt_bary3 t x = 0 ∧
        cbdt_bary1 t x + cbdt_bary2 t x = 1) ∧
      (x ∈ segment ℝ t.2.1 t.2.2 ↔
        0 ≤ cbdt_bary2 t x ∧ 0 ≤ cbdt_bary3 t x ∧ cbdt_bary1 t x = 0 ∧
        cbdt_bary2 t x + cbdt_bary3 t x = 1) ∧
      (x ∈ segment ℝ t.2.2 t.1 ↔
        0 ≤ cbdt_bary3 t x ∧ 0 ≤ cbdt_bary1 t x ∧ cbdt_bary2 t x = 0 ∧
        cbdt_bary3 t x + cbdt_bary1 t x = 1) := by
    intro t x hD
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        have hc := hBaryOfComb t a b 0 hD
        simp only [zero_smul, add_zero] at hc
        exact ⟨by linarith [hc.1], by linarith [hc.2.1], hc.2.2, by linarith [hc.1, hc.2.1]⟩
      · rintro ⟨h1, h2, h3, h12⟩
        refine ⟨cbdt_bary1 t x, cbdt_bary2 t x, h1, h2, h12, ?_⟩
        conv_rhs => rw [hCramerExpand t x hD]
        rw [h3, zero_smul, add_zero]
    · constructor
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        have hEq : a • t.2.1 + b • t.2.2 = (0 : ℝ) • t.1 + a • t.2.1 + b • t.2.2 := by simp
        rw [hEq]
        have hc := hBaryOfComb t 0 a b hD
        exact ⟨by linarith [hc.2.1], by linarith [hc.2.2], hc.1, by linarith [hc.2.1, hc.2.2]⟩
      · rintro ⟨h2, h3, h1, h23⟩
        refine ⟨cbdt_bary2 t x, cbdt_bary3 t x, h2, h3, h23, ?_⟩
        conv_rhs => rw [hCramerExpand t x hD]
        rw [h1, zero_smul, zero_add]
    · constructor
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        have hEq : a • t.2.2 + b • t.1 = b • t.1 + (0 : ℝ) • t.2.1 + a • t.2.2 := by
          simp [add_comm]
        rw [hEq]
        have hc := hBaryOfComb t b 0 a hD
        exact ⟨by linarith [hc.2.2], by linarith [hc.1], hc.2.1, by linarith [hc.2.2, hc.1]⟩
      · rintro ⟨h3, h1, h2, h31⟩
        refine ⟨cbdt_bary3 t x, cbdt_bary1 t x, h3, h1, h31, ?_⟩
        conv_rhs => rw [hCramerExpand t x hD]
        rw [h2, zero_smul, add_zero, add_comm]

  have hOpenIff : ∀ (t : R3 × R3 × R3) (x : R3), cbdt_det t ≠ 0 →
      (x ∈ surfTriOpen t ↔
        0 < cbdt_bary1 t x ∧ 0 < cbdt_bary2 t x ∧ 0 < cbdt_bary3 t x ∧
        cbdt_bary1 t x + cbdt_bary2 t x + cbdt_bary3 t x = 1) := by
    intro t x hD
    obtain ⟨hS12, hS23, hS31⟩ := hSegBary t x hD
    simp only [surfTriOpen, surfTriEdges, Set.mem_sdiff, Set.mem_union,
      hHullIff t x hD, hS12, hS23, hS31]
    constructor
    · rintro ⟨⟨h1, h2, h3, hs⟩, hNotEdge⟩
      have h1p : 0 < cbdt_bary1 t x := by
        rcases lt_or_eq_of_le h1 with hlt | heq
        · exact hlt
        · exfalso; exact hNotEdge (Or.inl (Or.inr ⟨h2, h3, heq.symm, by linarith⟩))
      have h2p : 0 < cbdt_bary2 t x := by
        rcases lt_or_eq_of_le h2 with hlt | heq
        · exact hlt
        · exfalso; exact hNotEdge (Or.inr ⟨h3, h1, heq.symm, by linarith⟩)
      have h3p : 0 < cbdt_bary3 t x := by
        rcases lt_or_eq_of_le h3 with hlt | heq
        · exact hlt
        · exfalso; exact hNotEdge (Or.inl (Or.inl ⟨h1, h2, heq.symm, by linarith⟩))
      exact ⟨h1p, h2p, h3p, hs⟩
    · rintro ⟨h1, h2, h3, hs⟩
      refine ⟨⟨le_of_lt h1, le_of_lt h2, le_of_lt h3, hs⟩, ?_⟩
      rintro ((⟨_, _, h30, _⟩ | ⟨_, _, h10, _⟩) | ⟨_, _, h20, _⟩) <;> linarith

  have hFilteredCombInHull : ∀ (S : Set R3) (v₁ v₂ v₃ : R3) (c₁ c₂ c₃ : ℝ),
      0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₁ + c₂ + c₃ = 1 →
      (0 < c₁ → v₁ ∈ S) → (0 < c₂ → v₂ ∈ S) → (0 < c₃ → v₃ ∈ S) →
      c₁ • v₁ + c₂ • v₂ + c₃ • v₃ ∈ convexHull ℝ S := by
    intro S v₁ v₂ v₃ c₁ c₂ c₃ hc₁ hc₂ hc₃ hsum hv₁ hv₂ hv₃
    have hex : ∃ w₀ ∈ S, True := by
      by_cases h1 : 0 < c₁
      · exact ⟨v₁, hv₁ h1, trivial⟩
      · by_cases h2 : 0 < c₂
        · exact ⟨v₂, hv₂ h2, trivial⟩
        · have h3 : 0 < c₃ := by linarith
          exact ⟨v₃, hv₃ h3, trivial⟩
    rcases hex with ⟨w₀, hw₀, _⟩
    let u₁ : R3 := if 0 < c₁ then v₁ else w₀
    let u₂ : R3 := if 0 < c₂ then v₂ else w₀
    let u₃ : R3 := if 0 < c₃ then v₃ else w₀
    have hu₁_eq : c₁ • v₁ = c₁ • u₁ := by
      dsimp only [u₁]
      split_ifs with h1
      · rfl
      · have hc₁0 : c₁ = 0 := le_antisymm (not_lt.mp h1) hc₁
        simp [hc₁0]
    have hu₂_eq : c₂ • v₂ = c₂ • u₂ := by
      dsimp only [u₂]
      split_ifs with h2
      · rfl
      · have hc₂0 : c₂ = 0 := le_antisymm (not_lt.mp h2) hc₂
        simp [hc₂0]
    have hu₃_eq : c₃ • v₃ = c₃ • u₃ := by
      dsimp only [u₃]
      split_ifs with h3
      · rfl
      · have hc₃0 : c₃ = 0 := le_antisymm (not_lt.mp h3) hc₃
        simp [hc₃0]
    have hSub : surfTriVerts (u₁, u₂, u₃) ⊆ S := by
      intro w hw
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · dsimp only [u₁]; split_ifs with h1; exact hv₁ h1; exact hw₀
      · dsimp only [u₂]; split_ifs with h2; exact hv₂ h2; exact hw₀
      · dsimp only [u₃]; split_ifs with h3; exact hv₃ h3; exact hw₀
    rw [hu₁_eq, hu₂_eq, hu₃_eq]
    exact convexHull_mono hSub (hMemHullOfBary (u₁, u₂, u₃) c₁ c₂ c₃ hc₁ hc₂ hc₃ hsum)

  have hTwoPtHullInter : ∀ (w₁ w₂ : R3) (S₁ S₂ : Set R3),
      w₁ ≠ w₂ → S₁ ⊆ ({w₁, w₂} : Set R3) → S₂ ⊆ ({w₁, w₂} : Set R3) →
      convexHull ℝ S₁ ∩ convexHull ℝ S₂ = convexHull ℝ (S₁ ∩ S₂) := by
    intro w₁ w₂ S₁ S₂ hne hS₁ hS₂
    apply Set.Subset.antisymm
    · intro x ⟨hx₁, hx₂⟩
      have hClass : ∀ (S : Set R3), S ⊆ ({w₁, w₂} : Set R3) →
          S = ∅ ∨ S = {w₁} ∨ S = {w₂} ∨ S = {w₁, w₂} := by
        intro S hS
        by_cases h1 : w₁ ∈ S <;> by_cases h2 : w₂ ∈ S
        · right; right; right
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun hz => hS hz, fun hz => by rcases hz with rfl | rfl <;> assumption⟩
        · right; left
          ext z; simp only [Set.mem_singleton_iff]
          exact ⟨fun hz => (hS hz).resolve_right (fun h => h2 (h ▸ hz)),
                 fun hz => hz ▸ h1⟩
        · right; right; left
          ext z; simp only [Set.mem_singleton_iff]
          exact ⟨fun hz => (hS hz).resolve_left (fun h => h1 (h ▸ hz)),
                 fun hz => hz ▸ h2⟩
        · left
          ext z; simp only [Set.mem_empty_iff_false, iff_false]
          intro hz
          rcases hS hz with rfl | rfl
          · exact h1 hz
          · exact h2 hz
      rcases hClass S₁ hS₁ with rfl | rfl | rfl | rfl
      · rw [convexHull_empty] at hx₁; exact False.elim hx₁
      · rcases hClass S₂ hS₂ with rfl | rfl | rfl | rfl
        · rw [convexHull_empty] at hx₂; exact False.elim hx₂
        · rw [Set.inter_self]; exact hx₁
        · rw [convexHull_singleton] at hx₁ hx₂
          exact absurd (hx₁.symm.trans hx₂) hne
        · rw [Set.inter_eq_left.mpr hS₁]; exact hx₁
      · rcases hClass S₂ hS₂ with rfl | rfl | rfl | rfl
        · rw [convexHull_empty] at hx₂; exact False.elim hx₂
        · rw [convexHull_singleton] at hx₁ hx₂
          exact absurd (hx₂.symm.trans hx₁) hne
        · rw [Set.inter_self]; exact hx₁
        · rw [Set.inter_eq_left.mpr hS₁]; exact hx₁
      · rw [Set.inter_eq_right.mpr hS₂]; exact hx₂
    · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right)

  
  have hBase :
      IsConformingTriList cbdt_baseTris ∧
      surfCarrier cbdt_baseTris = plCubeBdry 1 ∧
      (∀ d ∈ cbdt_baseTris, cbdt_det d ≠ 0) ∧
      (∀ d ∈ cbdt_baseTris, ∃ k : Fin 3, ∃ σ : ℝ,
        (σ = 1 ∨ σ = -1) ∧ ∀ v ∈ surfTriVerts d, v ∈ closedCube3 1 ∧ v k = σ) := by
    have hBaseIdxsNodup : cbdt_baseIdxs.Nodup := by decide
    have hMemBaseIdxs : ∀ idx : Fin 3 × Bool × Bool, idx ∈ cbdt_baseIdxs := by
      rintro ⟨k, s, b⟩
      fin_cases k <;> cases s <;> cases b <;> decide
    have hFaceTriDet : ∀ idx : Fin 3 × Bool × Bool, cbdt_det (cbdt_faceTri idx) ≠ 0 := by
      rintro ⟨k, s, b⟩
      fin_cases k <;> cases s <;> cases b <;>
        norm_num [cbdt_det, cbdt_faceTri, cbdt_facePt, det3Vec, BraidClosure.mkR3]
    have hFacePtComb : ∀ (k : Fin 3) (σ c₁ c₂ c₃ u₁ v₁ u₂ v₂ u₃ v₃ : ℝ),
        c₁ + c₂ + c₃ = 1 →
        c₁ • cbdt_facePt k σ u₁ v₁ + c₂ • cbdt_facePt k σ u₂ v₂ + c₃ • cbdt_facePt k σ u₃ v₃ =
          cbdt_facePt k σ (c₁ * u₁ + c₂ * u₂ + c₃ * u₃) (c₁ * v₁ + c₂ * v₂ + c₃ * v₃) := by
      intro k σ c₁ c₂ c₃ u₁ v₁ u₂ v₂ u₃ v₃ hsum
      have hσ_comb : c₁ * σ + c₂ * σ + c₃ * σ = σ := by
        calc c₁ * σ + c₂ * σ + c₃ * σ = (c₁ + c₂ + c₃) * σ := by ring
          _ = 1 * σ := by rw [hsum]
          _ = σ := one_mul σ
      ext i
      fin_cases k <;> fin_cases i <;>
        dsimp [cbdt_facePt, BraidClosure.mkR3] <;>
        try exact hσ_comb
    have hFacePtCorner : ∀ (k : Fin 3) (s : Bool) (u v : ℝ),
        (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) →
        let σ : ℝ := if s then 1 else -1
        let w := cbdt_facePt k σ u v
        (∀ i : Fin 3, w i = 1 ∨ w i = -1) ∧ w ∈ closedCube3 1 ∧ w k = σ := by
      intro k s u v hu hv
      dsimp only
      have hpm : ∀ i : Fin 3,
          (cbdt_facePt k (if s then 1 else -1) u v) i = 1 ∨
          (cbdt_facePt k (if s then 1 else -1) u v) i = -1 := by
        intro i
        cases s <;> fin_cases k <;> fin_cases i <;>
          simp [cbdt_facePt, BraidClosure.mkR3] <;> assumption
      refine ⟨hpm, ?_, ?_⟩
      · intro i
        rcases hpm i with hi | hi <;> rw [hi] <;> norm_num
      · fin_cases k <;> simp [cbdt_facePt, BraidClosure.mkR3]
    have hFaceTriVerts : ∀ idx : Fin 3 × Bool × Bool,
        let k := idx.1
        let σ : ℝ := if idx.2.1 then 1 else -1
        (σ = 1 ∨ σ = -1) ∧
        ∀ v ∈ surfTriVerts (cbdt_faceTri idx),
          (∀ i : Fin 3, v i = 1 ∨ v i = -1) ∧ v ∈ closedCube3 1 ∧ v k = σ := by
      rintro ⟨k, s, b⟩
      refine ⟨by cases s <;> simp, ?_⟩
      intro v hv
      cases b <;>
        simp only [cbdt_faceTri, ↓reduceIte, Bool.false_eq_true, surfTriVerts,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hv <;>
        (rcases hv with rfl | rfl | rfl <;>
          exact hFacePtCorner k s _ _ (by norm_num) (by norm_num))
    have hFaceHullSub : ∀ idx : Fin 3 × Bool × Bool,
        let k := idx.1
        let σ : ℝ := if idx.2.1 then 1 else -1
        ∀ x ∈ surfTriHull (cbdt_faceTri idx), x ∈ closedCube3 1 ∧ x k = σ := by
      intro idx
      let k := idx.1
      let σ : ℝ := if idx.2.1 then 1 else -1
      have hConvF : Convex ℝ {z : R3 | z ∈ closedCube3 1 ∧ z k = σ} := by
        intro z₁ ⟨hz₁c, hz₁k⟩ z₂ ⟨hz₂c, hz₂k⟩ a b ha hb hab
        refine ⟨?_, ?_⟩
        · intro i
          change |a * z₁ i + b * z₂ i| ≤ 1
          calc |a * z₁ i + b * z₂ i|
              ≤ |a * z₁ i| + |b * z₂ i| := abs_add_le _ _
            _ = a * |z₁ i| + b * |z₂ i| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
            _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hz₁c i) ha)
                (mul_le_mul_of_nonneg_left (hz₂c i) hb)
            _ = 1 := by linarith
        · change a * z₁ k + b * z₂ k = σ
          rw [hz₁k, hz₂k]
          calc a * σ + b * σ = (a + b) * σ := by ring
            _ = 1 * σ := by rw [hab]
            _ = σ := one_mul σ
      have hSubF : surfTriVerts (cbdt_faceTri idx) ⊆ {z : R3 | z ∈ closedCube3 1 ∧ z k = σ} :=
        fun v hv => (hFaceTriVerts idx).2 v hv |>.2
      exact fun x hx => convexHull_min hSubF hConvF hx
    have hBaseCarrier : surfCarrier cbdt_baseTris = plCubeBdry 1 := by
      apply Set.Subset.antisymm
      · intro x hx
        simp only [surfCarrier, cbdt_baseTris, Set.mem_iUnion, List.mem_map] at hx
        rcases hx with ⟨_, ⟨⟨k, s, b⟩, _, rfl⟩, hx_hull⟩
        obtain ⟨hx_cl, hx_k⟩ := hFaceHullSub (k, s, b) x hx_hull
        refine ⟨hx_cl, ?_⟩
        intro hx_op
        have hlt : |x k| < 1 := hx_op k
        dsimp only at hx_k
        rw [hx_k] at hlt
        cases s <;> norm_num at hlt
      · rintro x ⟨hx_cl, hx_nop⟩
        simp only [openCube3, Set.mem_ofPred_eq, not_forall, not_lt] at hx_nop
        rcases hx_nop with ⟨k, hxk_ge⟩
        have hxk_abs : |x k| = 1 := le_antisymm (hx_cl k) hxk_ge
        let s : Bool := if 0 ≤ x k then true else false
        let σ : ℝ := if s then 1 else -1
        have hxk_eq : x k = σ := by
          dsimp only [σ, s]
          rcases eq_or_eq_neg_of_abs_eq hxk_abs with h1 | hm1
          · simp [h1]
          · simp [hm1]
        let uv := cbdt_otherCoords k x
        have huv_bounds : |uv.1| ≤ 1 ∧ |uv.2| ≤ 1 := by
          fin_cases k <;> simp only [uv, cbdt_otherCoords, ↓reduceIte, Fin.zero_eta,
            Fin.mk_one, Fin.reduceEq] <;> exact ⟨hx_cl _, hx_cl _⟩
        have hx_pt : x = cbdt_facePt k σ uv.1 uv.2 := by
          ext i
          fin_cases k <;> fin_cases i <;>
            simp [uv, cbdt_otherCoords, cbdt_facePt, BraidClosure.mkR3, ← hxk_eq]
        rcases abs_le.mp huv_bounds.1 with ⟨hu_lo, hu_hi⟩
        rcases abs_le.mp huv_bounds.2 with ⟨hv_lo, hv_hi⟩
        simp only [surfCarrier, cbdt_baseTris, Set.mem_iUnion, List.mem_map]
        rcases le_total uv.2 uv.1 with hvu | huv
        · refine ⟨cbdt_faceTri (k, s, false), ⟨(k, s, false), hMemBaseIdxs _, rfl⟩, ?_⟩
          have hEq : ((1 - uv.1) / 2) • cbdt_facePt k σ (-1) (-1) +
              ((uv.1 - uv.2) / 2) • cbdt_facePt k σ 1 (-1) +
              ((1 + uv.2) / 2) • cbdt_facePt k σ 1 1 = x := by
            rw [hFacePtComb k σ _ _ _ _ _ _ _ _ _ (by ring), hx_pt]
            congr 1 <;> ring
          rw [← hEq]
          exact hMemHullOfBary (cbdt_faceTri (k, s, false))
            ((1 - uv.1) / 2) ((uv.1 - uv.2) / 2) ((1 + uv.2) / 2)
            (by linarith) (by linarith) (by linarith) (by ring)
        · refine ⟨cbdt_faceTri (k, s, true), ⟨(k, s, true), hMemBaseIdxs _, rfl⟩, ?_⟩
          have hEq : ((1 - uv.2) / 2) • cbdt_facePt k σ (-1) (-1) +
              ((1 + uv.1) / 2) • cbdt_facePt k σ 1 1 +
              ((uv.2 - uv.1) / 2) • cbdt_facePt k σ (-1) 1 = x := by
            rw [hFacePtComb k σ _ _ _ _ _ _ _ _ _ (by ring), hx_pt]
            congr 1 <;> ring
          rw [← hEq]
          exact hMemHullOfBary (cbdt_faceTri (k, s, true))
            ((1 - uv.2) / 2) ((1 + uv.1) / 2) ((uv.2 - uv.1) / 2)
            (by linarith) (by linarith) (by linarith) (by ring)
    have hOtherOfFacePt : ∀ (k : Fin 3) (σ u v : ℝ),
        cbdt_otherCoords k (cbdt_facePt k σ u v) = (u, v) := by
      intro k σ u v
      fin_cases k <;> simp [cbdt_otherCoords, cbdt_facePt, BraidClosure.mkR3]
    have hFaceOpenProps : ∀ (idx : Fin 3 × Bool × Bool) (x : R3),
        x ∈ surfTriOpen (cbdt_faceTri idx) →
        let k := idx.1
        let σ : ℝ := if idx.2.1 then 1 else -1
        let uv := cbdt_otherCoords k x
        x k = σ ∧ |x k| = 1 ∧ (∀ j : Fin 3, j ≠ k → |x j| < 1) ∧
        (if idx.2.2 then uv.1 < uv.2 else uv.2 < uv.1) := by
      rintro ⟨k, s, b⟩ x hx
      have hD := hFaceTriDet (k, s, b)
      obtain ⟨h1, h2, h3, hsum⟩ := (hOpenIff (cbdt_faceTri (k, s, b)) x hD).mp hx
      have hx_exp := hCramerExpand (cbdt_faceTri (k, s, b)) x hD
      let σ : ℝ := if s then 1 else -1
      have hσ_abs : |σ| = 1 := by dsimp only [σ]; cases s <;> norm_num
      cases b
      · have hx_comb : x = cbdt_facePt k σ
            (cbdt_bary1 (cbdt_faceTri (k, s, false)) x * (-1) +
             cbdt_bary2 (cbdt_faceTri (k, s, false)) x * 1 +
             cbdt_bary3 (cbdt_faceTri (k, s, false)) x * 1)
            (cbdt_bary1 (cbdt_faceTri (k, s, false)) x * (-1) +
             cbdt_bary2 (cbdt_faceTri (k, s, false)) x * (-1) +
             cbdt_bary3 (cbdt_faceTri (k, s, false)) x * 1) :=
          hx_exp.trans (hFacePtComb k σ _ _ _ (-1) (-1) 1 (-1) 1 1 hsum)
        set u := cbdt_bary1 (cbdt_faceTri (k, s, false)) x * (-1) +
          cbdt_bary2 (cbdt_faceTri (k, s, false)) x * 1 +
          cbdt_bary3 (cbdt_faceTri (k, s, false)) x * 1
        set v := cbdt_bary1 (cbdt_faceTri (k, s, false)) x * (-1) +
          cbdt_bary2 (cbdt_faceTri (k, s, false)) x * (-1) +
          cbdt_bary3 (cbdt_faceTri (k, s, false)) x * 1
        have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hv_abs : |v| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hvu : v < u := by linarith
        have hxk : x k = σ := by
          rw [hx_comb]; fin_cases k <;> simp [cbdt_facePt, BraidClosure.mkR3]
        have huv_eq : cbdt_otherCoords k x = (u, v) := by
          rw [hx_comb, hOtherOfFacePt]
        refine ⟨hxk, hxk.symm ▸ hσ_abs, ?_, ?_⟩
        · intro j hj
          rw [hx_comb]
          fin_cases k <;> fin_cases j <;>
            simp [cbdt_facePt, BraidClosure.mkR3] at hj ⊢ <;> assumption
        · simp [huv_eq, hvu]
      · have hx_comb : x = cbdt_facePt k σ
            (cbdt_bary1 (cbdt_faceTri (k, s, true)) x * (-1) +
             cbdt_bary2 (cbdt_faceTri (k, s, true)) x * 1 +
             cbdt_bary3 (cbdt_faceTri (k, s, true)) x * (-1))
            (cbdt_bary1 (cbdt_faceTri (k, s, true)) x * (-1) +
             cbdt_bary2 (cbdt_faceTri (k, s, true)) x * 1 +
             cbdt_bary3 (cbdt_faceTri (k, s, true)) x * 1) :=
          hx_exp.trans (hFacePtComb k σ _ _ _ (-1) (-1) 1 1 (-1) 1 hsum)
        set u := cbdt_bary1 (cbdt_faceTri (k, s, true)) x * (-1) +
          cbdt_bary2 (cbdt_faceTri (k, s, true)) x * 1 +
          cbdt_bary3 (cbdt_faceTri (k, s, true)) x * (-1)
        set v := cbdt_bary1 (cbdt_faceTri (k, s, true)) x * (-1) +
          cbdt_bary2 (cbdt_faceTri (k, s, true)) x * 1 +
          cbdt_bary3 (cbdt_faceTri (k, s, true)) x * 1
        have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hv_abs : |v| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have huv : u < v := by linarith
        have hxk : x k = σ := by
          rw [hx_comb]; fin_cases k <;> simp [cbdt_facePt, BraidClosure.mkR3]
        have huv_eq : cbdt_otherCoords k x = (u, v) := by
          rw [hx_comb, hOtherOfFacePt]
        refine ⟨hxk, hxk.symm ▸ hσ_abs, ?_, ?_⟩
        · intro j hj
          rw [hx_comb]
          fin_cases k <;> fin_cases j <;>
            simp [cbdt_facePt, BraidClosure.mkR3] at hj ⊢ <;> assumption
        · simp [huv_eq, huv]
    have hBasePairwise :
        List.Pairwise (fun t₁ t₂ => Disjoint (surfTriOpen t₁) (surfTriOpen t₂)) cbdt_baseTris := by
      rw [cbdt_baseTris, List.pairwise_map]
      refine hBaseIdxsNodup.pairwise_of_forall_ne ?_
      rintro ⟨k₁, s₁, b₁⟩ _ ⟨k₂, s₂, b₂⟩ _ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨hxk₁, _, hlt₁, hord₁⟩ := hFaceOpenProps (k₁, s₁, b₁) x hx₁
      obtain ⟨hxk₂, habs₂, _, hord₂⟩ := hFaceOpenProps (k₂, s₂, b₂) x hx₂
      have hk_eq : k₁ = k₂ := by
        by_contra hkne
        have hlt : |x k₂| < 1 := hlt₁ k₂ (Ne.symm hkne)
        linarith
      subst hk_eq
      have hs_eq : s₁ = s₂ := by
        cases s₁ <;> cases s₂ <;> simp at hxk₁ hxk₂ <;> first | rfl | linarith
      subst hs_eq
      have hb_ne : b₁ ≠ b₂ := fun hb => hne (by rw [hb])
      cases b₁ <;> cases b₂ <;> simp at hb_ne hord₁ hord₂ <;> linarith
    have hBaseHullInter : ∀ t₁ ∈ cbdt_baseTris, ∀ t₂ ∈ cbdt_baseTris,
        surfTriHull t₁ ∩ surfTriHull t₂ = convexHull ℝ (surfTriVerts t₁ ∩ surfTriVerts t₂) := by
      intro t₁ ht₁ t₂ ht₂
      rcases List.mem_map.mp ht₁ with ⟨⟨k₁, s₁, b₁⟩, _, rfl⟩
      rcases List.mem_map.mp ht₂ with ⟨⟨k₂, s₂, b₂⟩, _, rfl⟩
      apply Set.Subset.antisymm
      · intro x ⟨hx₁, hx₂⟩
        by_cases hk : k₁ = k₂
        · subst hk
          obtain ⟨_, hxk₁⟩ := hFaceHullSub (k₁, s₁, b₁) x hx₁
          obtain ⟨_, hxk₂⟩ := hFaceHullSub (k₁, s₂, b₂) x hx₂
          have hs : s₁ = s₂ := by
            cases s₁ <;> cases s₂ <;> simp at hxk₁ hxk₂ <;> first | rfl | linarith
          subst hs
          by_cases hb : b₁ = b₂
          · subst hb
            rw [Set.inter_self]
            exact hx₁
          · have hSameFaceDiag : ∀ (k : Fin 3) (s : Bool) (z : R3),
                z ∈ surfTriHull (cbdt_faceTri (k, s, false)) →
                z ∈ surfTriHull (cbdt_faceTri (k, s, true)) →
                z ∈ convexHull ℝ
                  (surfTriVerts (cbdt_faceTri (k, s, false)) ∩
                   surfTriVerts (cbdt_faceTri (k, s, true))) := by
              intro k s z hzF hzT
              let tf := cbdt_faceTri (k, s, false)
              let tt := cbdt_faceTri (k, s, true)
              let σ : ℝ := if s then 1 else -1
              obtain ⟨hf1, hf2, hf3, hfs⟩ := (hHullIff tf z (hFaceTriDet (k, s, false))).mp hzF
              obtain ⟨ht1, ht2, ht3, hts⟩ := (hHullIff tt z (hFaceTriDet (k, s, true))).mp hzT
              have hzf := (hCramerExpand tf z (hFaceTriDet (k, s, false))).trans
                (hFacePtComb k σ _ _ _ (-1) (-1) 1 (-1) 1 1 hfs)
              have hzt := (hCramerExpand tt z (hFaceTriDet (k, s, true))).trans
                (hFacePtComb k σ _ _ _ (-1) (-1) 1 1 (-1) 1 hts)
              have huv_f : cbdt_otherCoords k z =
                  (cbdt_bary1 tf z * (-1) + cbdt_bary2 tf z * 1 + cbdt_bary3 tf z * 1,
                   cbdt_bary1 tf z * (-1) + cbdt_bary2 tf z * (-1) + cbdt_bary3 tf z * 1) := by
                conv_lhs => rw [hzf]
                exact hOtherOfFacePt _ _ _ _
              have huv_t : cbdt_otherCoords k z =
                  (cbdt_bary1 tt z * (-1) + cbdt_bary2 tt z * 1 + cbdt_bary3 tt z * (-1),
                   cbdt_bary1 tt z * (-1) + cbdt_bary2 tt z * 1 + cbdt_bary3 tt z * 1) := by
                conv_lhs => rw [hzt]
                exact hOtherOfFacePt _ _ _ _
              have hEqUV := huv_f.symm.trans huv_t
              have hEqU := congr_arg Prod.fst hEqUV
              have hEqV := congr_arg Prod.snd hEqUV
              dsimp only at hEqU hEqV
              have hf2_zero : cbdt_bary2 tf z = 0 := by linarith
              have hz_seg : z ∈ segment ℝ (cbdt_facePt k σ (-1) (-1)) (cbdt_facePt k σ 1 1) := by
                refine ⟨cbdt_bary1 tf z, cbdt_bary3 tf z, hf1, hf3, by linarith, ?_⟩
                conv_rhs => rw [hCramerExpand tf z (hFaceTriDet (k, s, false))]
                rw [hf2_zero, zero_smul, add_zero]
                rfl
              rw [← convexHull_pair] at hz_seg
              refine convexHull_mono ?_ hz_seg
              intro v hv
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
              rcases hv with rfl | rfl <;>
                simp [cbdt_faceTri, surfTriVerts, σ]
            cases b₁ <;> cases b₂
            · exact absurd rfl hb
            · exact hSameFaceDiag k₁ s₁ x hx₁ hx₂
            · rw [Set.inter_comm (surfTriVerts _)]
              exact hSameFaceDiag k₁ s₁ x hx₂ hx₁
            · exact absurd rfl hb
        · let σ₁ : ℝ := if s₁ then 1 else -1
          let σ₂ : ℝ := if s₂ then 1 else -1
          have hσ₁ : σ₁ = 1 ∨ σ₁ = -1 := by dsimp only [σ₁]; cases s₁ <;> simp
          have hσ₂ : σ₂ = 1 ∨ σ₂ = -1 := by dsimp only [σ₂]; cases s₂ <;> simp
          obtain ⟨_, hxk₁⟩ := hFaceHullSub (k₁, s₁, b₁) x hx₁
          obtain ⟨_, hxk₂⟩ := hFaceHullSub (k₂, s₂, b₂) x hx₂
          have hCubeTrace : ∀ (idx : Fin 3 × Bool × Bool) (j : Fin 3) (τ : ℝ),
              (τ = 1 ∨ τ = -1) →
              x ∈ surfTriHull (cbdt_faceTri idx) →
              x j = τ →
              x ∈ convexHull ℝ {v ∈ surfTriVerts (cbdt_faceTri idx) | v j = τ} := by
            intro idx j τ hτ hx_h hxj
            let t := cbdt_faceTri idx
            have hD := hFaceTriDet idx
            obtain ⟨hb1, hb2, hb3, hbs⟩ := (hHullIff t x hD).mp hx_h
            have hx_exp := hCramerExpand t x hD
            have hxj_exp : x j = cbdt_bary1 t x * t.1 j + cbdt_bary2 t x * t.2.1 j +
                cbdt_bary3 t x * t.2.2 j := by
              conv_lhs => rw [hx_exp]
              rfl
            have hv1c : |t.1 j| ≤ 1 := ((hFaceTriVerts idx).2 t.1 (by simp [t, surfTriVerts])).2.1 j
            have hv2c : |t.2.1 j| ≤ 1 := ((hFaceTriVerts idx).2 t.2.1 (by simp [t, surfTriVerts])).2.1 j
            have hv3c : |t.2.2 j| ≤ 1 := ((hFaceTriVerts idx).2 t.2.2 (by simp [t, surfTriVerts])).2.1 j
            have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
            have hd1 : 0 ≤ 1 - τ * t.1 j := by
              rcases abs_le.mp hv1c with ⟨_, _⟩; rcases hτ with rfl | rfl <;> linarith
            have hd2 : 0 ≤ 1 - τ * t.2.1 j := by
              rcases abs_le.mp hv2c with ⟨_, _⟩; rcases hτ with rfl | rfl <;> linarith
            have hd3 : 0 ≤ 1 - τ * t.2.2 j := by
              rcases abs_le.mp hv3c with ⟨_, _⟩; rcases hτ with rfl | rfl <;> linarith
            have hsum0 : cbdt_bary1 t x * (1 - τ * t.1 j) +
                cbdt_bary2 t x * (1 - τ * t.2.1 j) +
                cbdt_bary3 t x * (1 - τ * t.2.2 j) = 0 := by
              calc cbdt_bary1 t x * (1 - τ * t.1 j) +
                    cbdt_bary2 t x * (1 - τ * t.2.1 j) +
                    cbdt_bary3 t x * (1 - τ * t.2.2 j)
                  = (cbdt_bary1 t x + cbdt_bary2 t x + cbdt_bary3 t x) -
                    τ * (cbdt_bary1 t x * t.1 j + cbdt_bary2 t x * t.2.1 j +
                      cbdt_bary3 t x * t.2.2 j) := by ring
                _ = 1 - τ * τ := by rw [hbs, ← hxj_exp, hxj]
                _ = 0 := by linarith
            have hm1 : 0 ≤ cbdt_bary1 t x * (1 - τ * t.1 j) := mul_nonneg hb1 hd1
            have hm2 : 0 ≤ cbdt_bary2 t x * (1 - τ * t.2.1 j) := mul_nonneg hb2 hd2
            have hm3 : 0 ≤ cbdt_bary3 t x * (1 - τ * t.2.2 j) := mul_nonneg hb3 hd3
            rw [hx_exp]
            refine hFilteredCombInHull _ t.1 t.2.1 t.2.2 _ _ _ hb1 hb2 hb3 hbs ?_ ?_ ?_
            · intro hp1
              have hz : 1 - τ * t.1 j = 0 := by nlinarith
              exact ⟨by simp [t, surfTriVerts], by rcases hτ with rfl | rfl <;> linarith⟩
            · intro hp2
              have hz : 1 - τ * t.2.1 j = 0 := by nlinarith
              exact ⟨by simp [t, surfTriVerts], by rcases hτ with rfl | rfl <;> linarith⟩
            · intro hp3
              have hz : 1 - τ * t.2.2 j = 0 := by nlinarith
              exact ⟨by simp [t, surfTriVerts], by rcases hτ with rfl | rfl <;> linarith⟩
          let S₁ := {v ∈ surfTriVerts (cbdt_faceTri (k₁, s₁, b₁)) | v k₂ = σ₂}
          let S₂ := {v ∈ surfTriVerts (cbdt_faceTri (k₂, s₂, b₂)) | v k₁ = σ₁}
          have hxS₁ : x ∈ convexHull ℝ S₁ := hCubeTrace (k₁, s₁, b₁) k₂ σ₂ hσ₂ hx₁ hxk₂
          have hxS₂ : x ∈ convexHull ℝ S₂ := hCubeTrace (k₂, s₂, b₂) k₁ σ₁ hσ₁ hx₂ hxk₁
          let w_neg : R3 := WithLp.toLp 2 (fun i : Fin 3 =>
            if i = k₁ then σ₁ else if i = k₂ then σ₂ else -1)
          let w_pos : R3 := WithLp.toLp 2 (fun i : Fin 3 =>
            if i = k₁ then σ₁ else if i = k₂ then σ₂ else 1)
          have hk3_exists : ∃ k₃ : Fin 3, k₃ ≠ k₁ ∧ k₃ ≠ k₂ ∧
              ∀ i : Fin 3, i = k₁ ∨ i = k₂ ∨ i = k₃ := by
            fin_cases k₁ <;> fin_cases k₂
            · exact absurd rfl hk
            · exact ⟨2, by decide, by decide, fun i => by fin_cases i <;> decide⟩
            · exact ⟨1, by decide, by decide, fun i => by fin_cases i <;> decide⟩
            · exact ⟨2, by decide, by decide, fun i => by fin_cases i <;> decide⟩
            · exact absurd rfl hk
            · exact ⟨0, by decide, by decide, fun i => by fin_cases i <;> decide⟩
            · exact ⟨1, by decide, by decide, fun i => by fin_cases i <;> decide⟩
            · exact ⟨0, by decide, by decide, fun i => by fin_cases i <;> decide⟩
            · exact absurd rfl hk
          rcases hk3_exists with ⟨k₃, hk₃1, hk₃2, hk_all⟩
          have hw_ne : w_neg ≠ w_pos := by
            intro hEq
            have h3 : w_neg k₃ = w_pos k₃ := congr_arg (fun z : R3 => z k₃) hEq
            simp [w_neg, w_pos, hk₃1, hk₃2] at h3
            norm_num at h3
          have hSubPair : ∀ v : R3,
              (∀ i : Fin 3, v i = 1 ∨ v i = -1) → v k₁ = σ₁ → v k₂ = σ₂ →
              v ∈ ({w_neg, w_pos} : Set R3) := by
            intro v hvpm hvk1 hvk2
            rcases hvpm k₃ with hpos | hneg
            · right
              ext i
              rcases hk_all i with rfl | rfl | rfl
              · simp [w_pos, hvk1]
              · simp [w_pos, Ne.symm hk, hvk2]
              · simp [w_pos, hk₃1, hk₃2, hpos]
            · left
              ext i
              rcases hk_all i with rfl | rfl | rfl
              · simp [w_neg, hvk1]
              · simp [w_neg, Ne.symm hk, hvk2]
              · simp [w_neg, hk₃1, hk₃2, hneg]
          have hS₁_sub : S₁ ⊆ {w_neg, w_pos} := by
            rintro v ⟨hv, hvk2⟩
            obtain ⟨hvpm, _, hvk1⟩ := (hFaceTriVerts (k₁, s₁, b₁)).2 v hv
            exact hSubPair v hvpm hvk1 hvk2
          have hS₂_sub : S₂ ⊆ {w_neg, w_pos} := by
            rintro v ⟨hv, hvk1⟩
            obtain ⟨hvpm, _, hvk2⟩ := (hFaceTriVerts (k₂, s₂, b₂)).2 v hv
            exact hSubPair v hvpm hvk1 hvk2
          have hxInter : x ∈ convexHull ℝ (S₁ ∩ S₂) := by
            rw [← hTwoPtHullInter w_neg w_pos S₁ S₂ hw_ne hS₁_sub hS₂_sub]
            exact ⟨hxS₁, hxS₂⟩
          refine convexHull_mono ?_ hxInter
          intro v hv
          exact ⟨hv.1.1, hv.2.1⟩
      · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right)
    have hBaseNe : cbdt_baseTris ≠ [] := by
      intro hNil
      have hMem : cbdt_faceTri (0, false, false) ∈ cbdt_baseTris :=
        List.mem_map.mpr ⟨(0, false, false), hMemBaseIdxs _, rfl⟩
      rw [hNil] at hMem
      exact List.not_mem_nil hMem
    refine ⟨⟨hBaseNe, ?_, hBasePairwise, hBaseHullInter⟩, hBaseCarrier, ?_, ?_⟩
    · intro d hd
      rcases List.mem_map.mp hd with ⟨idx, _, rfl⟩
      exact hNotCol _ (hFaceTriDet idx)
    · intro d hd
      rcases List.mem_map.mp hd with ⟨idx, _, rfl⟩
      exact hFaceTriDet idx
    · intro d hd
      rcases List.mem_map.mp hd with ⟨idx, _, rfl⟩
      exact ⟨idx.1, if idx.2.1 then 1 else -1, (hFaceTriVerts idx).1,
        fun v hv => ((hFaceTriVerts idx).2 v hv).2⟩

  
  have hHullPlaneLe : ∀ (n : R3) (c : ℝ) (s : R3 × R3 × R3),
      cbdt_planeEval n c s.1 ≤ 0 → cbdt_planeEval n c s.2.1 ≤ 0 → cbdt_planeEval n c s.2.2 ≤ 0 →
      ∀ x ∈ surfTriHull s, inner ℝ n x ≤ c := by
    intro n c s h1 h2 h3
    have hConv : Convex ℝ {z : R3 | inner ℝ n z ≤ c} := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      change inner ℝ n (a • z₁ + b • z₂) ≤ c
      have hz₁' : inner ℝ n z₁ ≤ c := hz₁
      have hz₂' : inner ℝ n z₂ ≤ c := hz₂
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      calc a * inner ℝ n z₁ + b * inner ℝ n z₂
          ≤ a * c + b * c :=
            add_le_add (mul_le_mul_of_nonneg_left hz₁' ha) (mul_le_mul_of_nonneg_left hz₂' hb)
        _ = (a + b) * c := by ring
        _ = c := by rw [hab, one_mul]
    have hSub : surfTriVerts s ⊆ {z : R3 | inner ℝ n z ≤ c} := by
      intro v hv
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl <;>
        (change inner ℝ n _ ≤ c; dsimp [cbdt_planeEval] at h1 h2 h3; linarith)
    exact fun x hx => convexHull_min hSub hConv hx

  have hHullPlaneGe : ∀ (n : R3) (c : ℝ) (s : R3 × R3 × R3),
      0 ≤ cbdt_planeEval n c s.1 → 0 ≤ cbdt_planeEval n c s.2.1 → 0 ≤ cbdt_planeEval n c s.2.2 →
      ∀ x ∈ surfTriHull s, c ≤ inner ℝ n x := by
    intro n c s h1 h2 h3
    have hConv : Convex ℝ {z : R3 | c ≤ inner ℝ n z} := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      change c ≤ inner ℝ n (a • z₁ + b • z₂)
      have hz₁' : c ≤ inner ℝ n z₁ := hz₁
      have hz₂' : c ≤ inner ℝ n z₂ := hz₂
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      calc c = (a + b) * c := by rw [hab, one_mul]
        _ = a * c + b * c := by ring
        _ ≤ a * inner ℝ n z₁ + b * inner ℝ n z₂ :=
            add_le_add (mul_le_mul_of_nonneg_left hz₁' ha) (mul_le_mul_of_nonneg_left hz₂' hb)
    have hSub : surfTriVerts s ⊆ {z : R3 | c ≤ inner ℝ n z} := by
      intro v hv
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl <;>
        (change c ≤ inner ℝ n _; dsimp [cbdt_planeEval] at h1 h2 h3; linarith)
    exact fun x hx => convexHull_min hSub hConv hx

  have hEdgeCutSymm : ∀ (n : R3) (c : ℝ) (X Y : R3),
      cbdt_edgeCutPt n c X Y = cbdt_edgeCutPt n c Y X := by
    intro n c X Y
    dsimp only [cbdt_edgeCutPt]
    set lX := cbdt_planeEval n c X
    set lY := cbdt_planeEval n c Y
    by_cases h : lY - lX = 0
    · have h' : lX - lY = 0 := by linarith
      rw [h, h']
      simp
    · have h' : lX - lY ≠ 0 := by intro h0; apply h; linarith
      ext i
      change (lY / (lY - lX)) * X i + (-lX / (lY - lX)) * Y i =
        (lX / (lX - lY)) * Y i + (-lY / (lX - lY)) * X i
      field_simp [h, h']
      ring

  have hEdgeCutProps : ∀ (n : R3) (c : ℝ) (X Y : R3),
      ((cbdt_planeEval n c X < 0 ∧ 0 < cbdt_planeEval n c Y) ∨
       (cbdt_planeEval n c Y < 0 ∧ 0 < cbdt_planeEval n c X)) →
      ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
        cbdt_edgeCutPt n c X Y = (1 - θ) • X + θ • Y ∧
        cbdt_planeEval n c (cbdt_edgeCutPt n c X Y) = 0 := by
    intro n c X Y hOpp
    let lX := cbdt_planeEval n c X
    let lY := cbdt_planeEval n c Y
    have hne : lY - lX ≠ 0 := by
      rcases hOpp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> change _ at h1 h2 <;> linarith
    let θ : ℝ := (-lX) / (lY - lX)
    have h1θ_eq : 1 - θ = lY / (lY - lX) := by
      dsimp only [θ]
      field_simp [hne]
      ring
    have hθ_bounds : 0 < θ ∧ 0 < 1 - θ := by
      rcases hOpp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hd : 0 < lY - lX := by dsimp [lX, lY]; linarith
        refine ⟨div_pos (by dsimp [lX]; linarith) hd, ?_⟩
        rw [h1θ_eq]
        exact div_pos h2 hd
      · have hd : 0 < lX - lY := by dsimp [lX, lY]; linarith
        have hd_ne : lX - lY ≠ 0 := ne_of_gt hd
        have hθ_alt : θ = lX / (lX - lY) := by
          dsimp only [θ]; field_simp [hne, hd_ne]; ring
        have h1θ_alt : 1 - θ = (-lY) / (lX - lY) := by
          rw [h1θ_eq]; field_simp [hne, hd_ne]; ring
        exact ⟨hθ_alt ▸ div_pos h2 hd, h1θ_alt ▸ div_pos (by dsimp [lY]; linarith) hd⟩
    have hCutEq : cbdt_edgeCutPt n c X Y = (1 - θ) • X + θ • Y := by
      rw [h1θ_eq]
      rfl
    refine ⟨θ, hθ_bounds.1, by linarith [hθ_bounds.2], hCutEq, ?_⟩
    rw [hCutEq]
    dsimp only [cbdt_planeEval]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hexp : (1 - θ) * inner ℝ n X + θ * inner ℝ n Y - c =
        (1 - θ) * lX + θ * lY := by
      dsimp only [lX, lY, cbdt_planeEval]; ring
    rw [hexp, h1θ_eq]
    dsimp only [θ]
    field_simp [hne]
    ring

  have hRotProps : ∀ t : R3 × R3 × R3,
      cbdt_det (cbdt_rotTri3 t) = cbdt_det t ∧
      surfTriVerts (cbdt_rotTri3 t) = surfTriVerts t ∧
      surfTriHull (cbdt_rotTri3 t) = surfTriHull t ∧
      surfTriEdges (cbdt_rotTri3 t) = surfTriEdges t ∧
      surfTriOpen (cbdt_rotTri3 t) = surfTriOpen t := by
    intro t
    have hD : cbdt_det (cbdt_rotTri3 t) = cbdt_det t := by
      dsimp [cbdt_det, cbdt_rotTri3, det3Vec]; ring
    have hV : surfTriVerts (cbdt_rotTri3 t) = surfTriVerts t := by
      ext x; simp [cbdt_rotTri3, surfTriVerts]; tauto
    have hH : surfTriHull (cbdt_rotTri3 t) = surfTriHull t := by
      rw [surfTriHull, surfTriHull, hV]
    have hE : surfTriEdges (cbdt_rotTri3 t) = surfTriEdges t := by
      ext x; simp [cbdt_rotTri3, surfTriEdges]; tauto
    have hO : surfTriOpen (cbdt_rotTri3 t) = surfTriOpen t := by
      rw [surfTriOpen, surfTriOpen, hH, hE]
    exact ⟨hD, hV, hH, hE, hO⟩

  let LocalCutSpec (n : R3) (c : ℝ) (t : R3 × R3 × R3) (L : List (R3 × R3 × R3)) : Prop :=
    L ≠ [] ∧
    (∀ s ∈ L, cbdt_det s ≠ 0 ∧ ¬ Collinear ℝ (surfTriVerts s)) ∧
    surfCarrier L = surfTriHull t ∧
    (∀ s ∈ L, surfTriOpen s ⊆ surfTriOpen t) ∧
    List.Pairwise (fun s₁ s₂ => Disjoint (surfTriOpen s₁) (surfTriOpen s₂)) L ∧
    (∀ s₁ ∈ L, ∀ s₂ ∈ L,
      surfTriHull s₁ ∩ surfTriHull s₂ = convexHull ℝ (surfTriVerts s₁ ∩ surfTriVerts s₂)) ∧
    (∀ s ∈ L,
      (∀ x ∈ surfTriHull s, inner ℝ n x ≤ c) ∨ (∀ x ∈ surfTriHull s, c ≤ inner ℝ n x)) ∧
    (∀ s ∈ L, ∀ w ∈ surfTriVerts s,
      w ∈ surfTriVerts t ∨
      ∃ X ∈ surfTriVerts t, ∃ Y ∈ surfTriVerts t,
        ((cbdt_planeEval n c X < 0 ∧ 0 < cbdt_planeEval n c Y) ∨
         (cbdt_planeEval n c Y < 0 ∧ 0 < cbdt_planeEval n c X)) ∧
        w = cbdt_edgeCutPt n c X Y)

  have hLocalRot : ∀ (n : R3) (c : ℝ) (t : R3 × R3 × R3) (L : List (R3 × R3 × R3)),
      LocalCutSpec n c (cbdt_rotTri3 t) L → LocalCutSpec n c t L := by
    intro n c t L hSpec
    obtain ⟨_, hV, hH, _, hO⟩ := hRotProps t
    dsimp only [LocalCutSpec] at hSpec ⊢
    rwa [hV, hH, hO] at hSpec

  have hHullInterSymm : ∀ a b : R3 × R3 × R3,
      surfTriHull a ∩ surfTriHull b = convexHull ℝ (surfTriVerts a ∩ surfTriVerts b) →
      surfTriHull b ∩ surfTriHull a = convexHull ℝ (surfTriVerts b ∩ surfTriVerts a) := by
    intro a b h
    rw [Set.inter_comm, Set.inter_comm (surfTriVerts b)]
    exact h

  have hCutCase1Spec : ∀ (n : R3) (c : ℝ) (q : R3 × R3 × R3),
      cbdt_det q ≠ 0 →
      cbdt_planeEval n c q.1 = 0 →
      ((cbdt_planeEval n c q.2.1 < 0 ∧ 0 < cbdt_planeEval n c q.2.2) ∨
       (cbdt_planeEval n c q.2.2 < 0 ∧ 0 < cbdt_planeEval n c q.2.1)) →
      LocalCutSpec n c q (cbdt_cutCase1 n c q) := by
    intro n c q hD hlA hOppBC
    obtain ⟨θ, hθ0, hθ1, hP_eq, hlP⟩ := hEdgeCutProps n c q.2.1 q.2.2 hOppBC
    have h1θ0 : 0 < 1 - θ := by linarith
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ0
    have h1θ_ne : 1 - θ ≠ 0 := ne_of_gt h1θ0
    let P := cbdt_edgeCutPt n c q.2.1 q.2.2
    let s₁ : R3 × R3 × R3 := (q.1, q.2.1, P)
    let s₂ : R3 × R3 × R3 := (q.1, P, q.2.2)
    have hL_eq : cbdt_cutCase1 n c q = [s₁, s₂] := rfl
    have hDet1 : cbdt_det s₁ ≠ 0 := by
      have h : cbdt_det s₁ = θ * cbdt_det q := by
        dsimp [s₁, P, cbdt_det]; rw [hP_eq]; dsimp [det3Vec]; ring
      rw [h]; exact mul_ne_zero hθ_ne hD
    have hDet2 : cbdt_det s₂ ≠ 0 := by
      have h : cbdt_det s₂ = (1 - θ) * cbdt_det q := by
        dsimp [s₂, P, cbdt_det]; rw [hP_eq]; dsimp [det3Vec]; ring
      rw [h]; exact mul_ne_zero h1θ_ne hD
    have hBaryS1 : ∀ x : R3,
        cbdt_bary1 s₁ x = cbdt_bary1 q x ∧
        cbdt_bary2 s₁ x = cbdt_bary2 q x - ((1 - θ) / θ) * cbdt_bary3 q x ∧
        cbdt_bary3 s₁ x = cbdt_bary3 q x / θ := by
      intro x
      have hx_eq : x = cbdt_bary1 q x • s₁.1 +
          (cbdt_bary2 q x - ((1 - θ) / θ) * cbdt_bary3 q x) • s₁.2.1 +
          (cbdt_bary3 q x / θ) • s₁.2.2 := by
        conv_lhs => rw [hCramerExpand q x hD]
        ext i
        dsimp only [s₁, P]
        rw [hP_eq]
        change cbdt_bary1 q x * q.1 i + cbdt_bary2 q x * q.2.1 i + cbdt_bary3 q x * q.2.2 i =
          cbdt_bary1 q x * q.1 i +
          (cbdt_bary2 q x - (1 - θ) / θ * cbdt_bary3 q x) * q.2.1 i +
          (cbdt_bary3 q x / θ) * ((1 - θ) * q.2.1 i + θ * q.2.2 i)
        field_simp [hθ_ne]
        ring
      have hb := hBaryOfComb s₁ (cbdt_bary1 q x)
        (cbdt_bary2 q x - ((1 - θ) / θ) * cbdt_bary3 q x) (cbdt_bary3 q x / θ) hDet1
      dsimp only at hb
      rwa [← hx_eq] at hb
    have hBaryS2 : ∀ x : R3,
        cbdt_bary1 s₂ x = cbdt_bary1 q x ∧
        cbdt_bary2 s₂ x = cbdt_bary2 q x / (1 - θ) ∧
        cbdt_bary3 s₂ x = cbdt_bary3 q x - (θ / (1 - θ)) * cbdt_bary2 q x := by
      intro x
      have hx_eq : x = cbdt_bary1 q x • s₂.1 +
          (cbdt_bary2 q x / (1 - θ)) • s₂.2.1 +
          (cbdt_bary3 q x - (θ / (1 - θ)) * cbdt_bary2 q x) • s₂.2.2 := by
        conv_lhs => rw [hCramerExpand q x hD]
        ext i
        dsimp only [s₂, P]
        rw [hP_eq]
        change cbdt_bary1 q x * q.1 i + cbdt_bary2 q x * q.2.1 i + cbdt_bary3 q x * q.2.2 i =
          cbdt_bary1 q x * q.1 i +
          (cbdt_bary2 q x / (1 - θ)) * ((1 - θ) * q.2.1 i + θ * q.2.2 i) +
          (cbdt_bary3 q x - θ / (1 - θ) * cbdt_bary2 q x) * q.2.2 i
        field_simp [h1θ_ne]
        ring
      have hb := hBaryOfComb s₂ (cbdt_bary1 q x) (cbdt_bary2 q x / (1 - θ))
        (cbdt_bary3 q x - (θ / (1 - θ)) * cbdt_bary2 q x) hDet2
      dsimp only at hb
      rwa [← hx_eq] at hb
    have hHullS1 : ∀ x : R3,
        x ∈ surfTriHull s₁ ↔
          x ∈ surfTriHull q ∧ (1 - θ) * cbdt_bary3 q x ≤ θ * cbdt_bary2 q x := by
      intro x
      obtain ⟨b1, b2, b3⟩ := hBaryS1 x
      rw [hHullIff s₁ x hDet1, hHullIff q x hD, b1, b2, b3]
      have hsum_eq : cbdt_bary1 q x + (cbdt_bary2 q x - (1 - θ) / θ * cbdt_bary3 q x) +
          cbdt_bary3 q x / θ = cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x := by
        field_simp [hθ_ne]; ring
      rw [hsum_eq]
      constructor
      · rintro ⟨h1, h2, h3, hs⟩
        have hq3 : 0 ≤ cbdt_bary3 q x := by
          have := mul_nonneg h3 (le_of_lt hθ0)
          rwa [div_mul_cancel₀ _ hθ_ne] at this
        have hineq : (1 - θ) * cbdt_bary3 q x ≤ θ * cbdt_bary2 q x := by
          have := mul_nonneg h2 (le_of_lt hθ0)
          have hexp : (cbdt_bary2 q x - (1 - θ) / θ * cbdt_bary3 q x) * θ =
              θ * cbdt_bary2 q x - (1 - θ) * cbdt_bary3 q x := by
            field_simp [hθ_ne]
          linarith
        have hq2 : 0 ≤ cbdt_bary2 q x := by nlinarith
        exact ⟨⟨h1, hq2, hq3, hs⟩, hineq⟩
      · rintro ⟨⟨h1, hq2, hq3, hs⟩, hineq⟩
        refine ⟨h1, ?_, div_nonneg hq3 (le_of_lt hθ0), hs⟩
        have hdiv : (1 - θ) / θ * cbdt_bary3 q x ≤ cbdt_bary2 q x := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hθ0]
          linarith
        linarith
    have hOpenS1 : ∀ x : R3,
        x ∈ surfTriOpen s₁ ↔
          x ∈ surfTriOpen q ∧ (1 - θ) * cbdt_bary3 q x < θ * cbdt_bary2 q x := by
      intro x
      obtain ⟨b1, b2, b3⟩ := hBaryS1 x
      rw [hOpenIff s₁ x hDet1, hOpenIff q x hD, b1, b2, b3]
      have hsum_eq : cbdt_bary1 q x + (cbdt_bary2 q x - (1 - θ) / θ * cbdt_bary3 q x) +
          cbdt_bary3 q x / θ = cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x := by
        field_simp [hθ_ne]; ring
      rw [hsum_eq]
      constructor
      · rintro ⟨h1, h2, h3, hs⟩
        have hq3 : 0 < cbdt_bary3 q x := by
          have := mul_pos h3 hθ0
          rwa [div_mul_cancel₀ _ hθ_ne] at this
        have hineq : (1 - θ) * cbdt_bary3 q x < θ * cbdt_bary2 q x := by
          have := mul_pos h2 hθ0
          have hexp : (cbdt_bary2 q x - (1 - θ) / θ * cbdt_bary3 q x) * θ =
              θ * cbdt_bary2 q x - (1 - θ) * cbdt_bary3 q x := by
            field_simp [hθ_ne]
          linarith
        have hq2 : 0 < cbdt_bary2 q x := by nlinarith
        exact ⟨⟨h1, hq2, hq3, hs⟩, hineq⟩
      · rintro ⟨⟨h1, hq2, hq3, hs⟩, hineq⟩
        refine ⟨h1, ?_, div_pos hq3 hθ0, hs⟩
        have hdiv : (1 - θ) / θ * cbdt_bary3 q x < cbdt_bary2 q x := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hθ0]
          linarith
        linarith
    have hHullS2 : ∀ x : R3,
        x ∈ surfTriHull s₂ ↔
          x ∈ surfTriHull q ∧ θ * cbdt_bary2 q x ≤ (1 - θ) * cbdt_bary3 q x := by
      intro x
      obtain ⟨b1, b2, b3⟩ := hBaryS2 x
      rw [hHullIff s₂ x hDet2, hHullIff q x hD, b1, b2, b3]
      have hsum_eq : cbdt_bary1 q x + cbdt_bary2 q x / (1 - θ) +
          (cbdt_bary3 q x - θ / (1 - θ) * cbdt_bary2 q x) =
          cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x := by
        field_simp [h1θ_ne]; ring
      rw [hsum_eq]
      constructor
      · rintro ⟨h1, h2, h3, hs⟩
        have hq2 : 0 ≤ cbdt_bary2 q x := by
          have := mul_nonneg h2 (le_of_lt h1θ0)
          rwa [div_mul_cancel₀ _ h1θ_ne] at this
        have hineq : θ * cbdt_bary2 q x ≤ (1 - θ) * cbdt_bary3 q x := by
          have := mul_nonneg h3 (le_of_lt h1θ0)
          have hexp : (cbdt_bary3 q x - θ / (1 - θ) * cbdt_bary2 q x) * (1 - θ) =
              (1 - θ) * cbdt_bary3 q x - θ * cbdt_bary2 q x := by
            field_simp [h1θ_ne]
          linarith
        have hq3 : 0 ≤ cbdt_bary3 q x := by nlinarith
        exact ⟨⟨h1, hq2, hq3, hs⟩, hineq⟩
      · rintro ⟨⟨h1, hq2, hq3, hs⟩, hineq⟩
        refine ⟨h1, div_nonneg hq2 (le_of_lt h1θ0), ?_, hs⟩
        have hdiv : θ / (1 - θ) * cbdt_bary2 q x ≤ cbdt_bary3 q x := by
          rw [div_mul_eq_mul_div, div_le_iff₀ h1θ0]
          linarith
        linarith
    have hOpenS2 : ∀ x : R3,
        x ∈ surfTriOpen s₂ ↔
          x ∈ surfTriOpen q ∧ θ * cbdt_bary2 q x < (1 - θ) * cbdt_bary3 q x := by
      intro x
      obtain ⟨b1, b2, b3⟩ := hBaryS2 x
      rw [hOpenIff s₂ x hDet2, hOpenIff q x hD, b1, b2, b3]
      have hsum_eq : cbdt_bary1 q x + cbdt_bary2 q x / (1 - θ) +
          (cbdt_bary3 q x - θ / (1 - θ) * cbdt_bary2 q x) =
          cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x := by
        field_simp [h1θ_ne]; ring
      rw [hsum_eq]
      constructor
      · rintro ⟨h1, h2, h3, hs⟩
        have hq2 : 0 < cbdt_bary2 q x := by
          have := mul_pos h2 h1θ0
          rwa [div_mul_cancel₀ _ h1θ_ne] at this
        have hineq : θ * cbdt_bary2 q x < (1 - θ) * cbdt_bary3 q x := by
          have := mul_pos h3 h1θ0
          have hexp : (cbdt_bary3 q x - θ / (1 - θ) * cbdt_bary2 q x) * (1 - θ) =
              (1 - θ) * cbdt_bary3 q x - θ * cbdt_bary2 q x := by
            field_simp [h1θ_ne]
          linarith
        have hq3 : 0 < cbdt_bary3 q x := by nlinarith
        exact ⟨⟨h1, hq2, hq3, hs⟩, hineq⟩
      · rintro ⟨⟨h1, hq2, hq3, hs⟩, hineq⟩
        refine ⟨h1, div_pos hq2 h1θ0, ?_, hs⟩
        have hdiv : θ / (1 - θ) * cbdt_bary2 q x < cbdt_bary3 q x := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ h1θ0]
          linarith
        linarith
    have hInter12 : surfTriHull s₁ ∩ surfTriHull s₂ =
        convexHull ℝ (surfTriVerts s₁ ∩ surfTriVerts s₂) := by
      apply Set.Subset.antisymm
      · intro x ⟨hx₁, hx₂⟩
        obtain ⟨hb1, hb2, hb3, hbs⟩ := (hHullIff s₁ x hDet1).mp hx₁
        have hi1 := ((hHullS1 x).mp hx₁).2
        have hi2 := ((hHullS2 x).mp hx₂).2
        have hb2_zero : cbdt_bary2 s₁ x = 0 := by
          rw [(hBaryS1 x).2.1]
          have heq : θ * cbdt_bary2 q x = (1 - θ) * cbdt_bary3 q x := le_antisymm hi2 hi1
          field_simp [hθ_ne]
          linarith
        have hx_seg : x ∈ segment ℝ q.1 P := by
          refine ⟨cbdt_bary1 s₁ x, cbdt_bary3 s₁ x, hb1, hb3, by linarith, ?_⟩
          conv_rhs => rw [hCramerExpand s₁ x hDet1]
          dsimp only [s₁]
          rw [hb2_zero, zero_smul, add_zero]
        rw [← convexHull_pair] at hx_seg
        refine convexHull_mono ?_ hx_seg
        intro v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl <;> simp [s₁, s₂, surfTriVerts]
      · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right)
    rw [hL_eq]
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨hDet1, hNotCol s₁ hDet1⟩
      · exact ⟨hDet2, hNotCol s₂ hDet2⟩
    · ext x
      simp only [surfCarrier, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨s, rfl | rfl, hx⟩
        · exact ((hHullS1 x).mp hx).1
        · exact ((hHullS2 x).mp hx).1
      · intro hx
        rcases le_total ((1 - θ) * cbdt_bary3 q x) (θ * cbdt_bary2 q x) with hle | hge
        · exact ⟨s₁, Or.inl rfl, (hHullS1 x).mpr ⟨hx, hle⟩⟩
        · exact ⟨s₂, Or.inr rfl, (hHullS2 x).mpr ⟨hx, hge⟩⟩
    · intro s hs x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ((hOpenS1 x).mp hx).1
      · exact ((hOpenS2 x).mp hx).1
    · rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_singleton _ _⟩
      intro s hs
      rw [List.mem_singleton.mp hs, Set.disjoint_left]
      intro x hx₁ hx₂
      linarith [((hOpenS1 x).mp hx₁).2, ((hOpenS2 x).mp hx₂).2]
    · intro a ha b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · simp [surfTriHull]
      · exact hInter12
      · exact hHullInterSymm s₁ s₂ hInter12
      · simp [surfTriHull]
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · rcases hOppBC with ⟨hlB, _⟩ | ⟨_, hlB⟩
        · exact Or.inl (hHullPlaneLe n c s₁ (by linarith) (le_of_lt hlB) (by linarith [hlP]))
        · exact Or.inr (hHullPlaneGe n c s₁ (by linarith) (le_of_lt hlB) (by linarith [hlP]))
      · rcases hOppBC with ⟨_, hlC⟩ | ⟨hlC, _⟩
        · exact Or.inr (hHullPlaneGe n c s₂ (by linarith) (by linarith [hlP]) (le_of_lt hlC))
        · exact Or.inl (hHullPlaneLe n c s₂ (by linarith) (by linarith [hlP]) (le_of_lt hlC))
    · intro s hs w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;>
        (simp only [s₁, s₂, surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw;
         rcases hw with rfl | rfl | rfl)
      · exact Or.inl (by simp [surfTriVerts])
      · exact Or.inl (by simp [surfTriVerts])
      · exact Or.inr ⟨q.2.1, by simp [surfTriVerts], q.2.2, by simp [surfTriVerts], hOppBC, rfl⟩
      · exact Or.inl (by simp [surfTriVerts])
      · exact Or.inr ⟨q.2.1, by simp [surfTriVerts], q.2.2, by simp [surfTriVerts], hOppBC, rfl⟩
      · exact Or.inl (by simp [surfTriVerts])

  have hCutCase2Spec : ∀ (n : R3) (c : ℝ) (q : R3 × R3 × R3),
      cbdt_det q ≠ 0 →
      ((cbdt_planeEval n c q.1 < 0 ∧ 0 < cbdt_planeEval n c q.2.1 ∧ 0 < cbdt_planeEval n c q.2.2) ∨
       (0 < cbdt_planeEval n c q.1 ∧ cbdt_planeEval n c q.2.1 < 0 ∧ cbdt_planeEval n c q.2.2 < 0)) →
      LocalCutSpec n c q (cbdt_cutCase2 n c q) := by
    intro n c q hD hSigns
    have hOppAB : (cbdt_planeEval n c q.1 < 0 ∧ 0 < cbdt_planeEval n c q.2.1) ∨
        (cbdt_planeEval n c q.2.1 < 0 ∧ 0 < cbdt_planeEval n c q.1) := by
      rcases hSigns with ⟨hA, hB, _⟩ | ⟨hA, hB, _⟩
      · exact Or.inl ⟨hA, hB⟩
      · exact Or.inr ⟨hB, hA⟩
    have hOppAC : (cbdt_planeEval n c q.1 < 0 ∧ 0 < cbdt_planeEval n c q.2.2) ∨
        (cbdt_planeEval n c q.2.2 < 0 ∧ 0 < cbdt_planeEval n c q.1) := by
      rcases hSigns with ⟨hA, _, hC⟩ | ⟨hA, _, hC⟩
      · exact Or.inl ⟨hA, hC⟩
      · exact Or.inr ⟨hC, hA⟩
    obtain ⟨α, hα0, hα1, hPAB_eq, hlPAB⟩ := hEdgeCutProps n c q.1 q.2.1 hOppAB
    obtain ⟨β, hβ0, hβ1, hPAC_eq, hlPAC⟩ := hEdgeCutProps n c q.1 q.2.2 hOppAC
    have h1α0 : 0 < 1 - α := by linarith
    have h1β0 : 0 < 1 - β := by linarith
    have hα_ne : α ≠ 0 := ne_of_gt hα0
    have hβ_ne : β ≠ 0 := ne_of_gt hβ0
    have h1α_ne : 1 - α ≠ 0 := ne_of_gt h1α0
    have h1β_ne : 1 - β ≠ 0 := ne_of_gt h1β0
    let PAB := cbdt_edgeCutPt n c q.1 q.2.1
    let PAC := cbdt_edgeCutPt n c q.1 q.2.2
    let s₁ : R3 × R3 × R3 := (q.1, PAB, PAC)
    let s₂ : R3 × R3 × R3 := (PAB, q.2.1, PAC)
    let s₃ : R3 × R3 × R3 := (q.2.1, q.2.2, PAC)
    have hL_eq : cbdt_cutCase2 n c q = [s₁, s₂, s₃] := rfl
    have hDet1 : cbdt_det s₁ ≠ 0 := by
      have h : cbdt_det s₁ = α * β * cbdt_det q := by
        dsimp [s₁, PAB, PAC, cbdt_det]; rw [hPAB_eq, hPAC_eq]; dsimp [det3Vec]; ring
      rw [h]; exact mul_ne_zero (mul_ne_zero hα_ne hβ_ne) hD
    have hDet2 : cbdt_det s₂ ≠ 0 := by
      have h : cbdt_det s₂ = (1 - α) * β * cbdt_det q := by
        dsimp [s₂, PAB, PAC, cbdt_det]; rw [hPAB_eq, hPAC_eq]; dsimp [det3Vec]; ring
      rw [h]; exact mul_ne_zero (mul_ne_zero h1α_ne hβ_ne) hD
    have hDet3 : cbdt_det s₃ ≠ 0 := by
      have h : cbdt_det s₃ = (1 - β) * cbdt_det q := by
        dsimp [s₃, PAC, cbdt_det]; rw [hPAC_eq]; dsimp [det3Vec]; ring
      rw [h]; exact mul_ne_zero h1β_ne hD
    let Sfn (x : R3) : ℝ := cbdt_bary2 q x / α + cbdt_bary3 q x / β
    let Ufn (x : R3) : ℝ := cbdt_bary1 q x / (1 - β) - cbdt_bary3 q x / β
    have hBaryS1 : ∀ x : R3,
        cbdt_bary1 s₁ x =
          cbdt_bary1 q x - ((1 - α) / α) * cbdt_bary2 q x - ((1 - β) / β) * cbdt_bary3 q x ∧
        cbdt_bary2 s₁ x = cbdt_bary2 q x / α ∧
        cbdt_bary3 s₁ x = cbdt_bary3 q x / β := by
      intro x
      have hx_eq : x =
          (cbdt_bary1 q x - ((1 - α) / α) * cbdt_bary2 q x - ((1 - β) / β) * cbdt_bary3 q x) • s₁.1 +
          (cbdt_bary2 q x / α) • s₁.2.1 + (cbdt_bary3 q x / β) • s₁.2.2 := by
        conv_lhs => rw [hCramerExpand q x hD]
        ext i
        dsimp only [s₁, PAB, PAC]
        rw [hPAB_eq, hPAC_eq]
        change cbdt_bary1 q x * q.1 i + cbdt_bary2 q x * q.2.1 i + cbdt_bary3 q x * q.2.2 i =
          (cbdt_bary1 q x - (1 - α) / α * cbdt_bary2 q x - (1 - β) / β * cbdt_bary3 q x) * q.1 i +
          (cbdt_bary2 q x / α) * ((1 - α) * q.1 i + α * q.2.1 i) +
          (cbdt_bary3 q x / β) * ((1 - β) * q.1 i + β * q.2.2 i)
        field_simp [hα_ne, hβ_ne]
        ring
      have hb := hBaryOfComb s₁
        (cbdt_bary1 q x - ((1 - α) / α) * cbdt_bary2 q x - ((1 - β) / β) * cbdt_bary3 q x)
        (cbdt_bary2 q x / α) (cbdt_bary3 q x / β) hDet1
      dsimp only at hb
      rwa [← hx_eq] at hb
    have hBaryS2 : ∀ x : R3,
        cbdt_bary1 s₂ x = ((1 - β) / (1 - α)) * Ufn x ∧
        cbdt_bary2 s₂ x = cbdt_bary2 q x - (α * (1 - β) / (1 - α)) * Ufn x ∧
        cbdt_bary3 s₂ x = cbdt_bary3 q x / β := by
      intro x
      have hx_eq : x =
          (((1 - β) / (1 - α)) * Ufn x) • s₂.1 +
          (cbdt_bary2 q x - (α * (1 - β) / (1 - α)) * Ufn x) • s₂.2.1 +
          (cbdt_bary3 q x / β) • s₂.2.2 := by
        conv_lhs => rw [hCramerExpand q x hD]
        ext i
        dsimp only [s₂, PAB, PAC, Ufn]
        rw [hPAB_eq, hPAC_eq]
        change cbdt_bary1 q x * q.1 i + cbdt_bary2 q x * q.2.1 i + cbdt_bary3 q x * q.2.2 i =
          ((1 - β) / (1 - α) * (cbdt_bary1 q x / (1 - β) - cbdt_bary3 q x / β)) *
            ((1 - α) * q.1 i + α * q.2.1 i) +
          (cbdt_bary2 q x - α * (1 - β) / (1 - α) *
            (cbdt_bary1 q x / (1 - β) - cbdt_bary3 q x / β)) * q.2.1 i +
          (cbdt_bary3 q x / β) * ((1 - β) * q.1 i + β * q.2.2 i)
        field_simp [h1α_ne, h1β_ne, hβ_ne]
        ring
      have hb := hBaryOfComb s₂ (((1 - β) / (1 - α)) * Ufn x)
        (cbdt_bary2 q x - (α * (1 - β) / (1 - α)) * Ufn x) (cbdt_bary3 q x / β) hDet2
      dsimp only at hb
      rwa [← hx_eq] at hb
    have hBaryS3 : ∀ x : R3,
        cbdt_bary1 s₃ x = cbdt_bary2 q x ∧
        cbdt_bary2 s₃ x = -β * Ufn x ∧
        cbdt_bary3 s₃ x = cbdt_bary1 q x / (1 - β) := by
      intro x
      have hx_eq : x = cbdt_bary2 q x • s₃.1 + (-β * Ufn x) • s₃.2.1 +
          (cbdt_bary1 q x / (1 - β)) • s₃.2.2 := by
        conv_lhs => rw [hCramerExpand q x hD]
        ext i
        dsimp only [s₃, PAC, Ufn]
        rw [hPAC_eq]
        change cbdt_bary1 q x * q.1 i + cbdt_bary2 q x * q.2.1 i + cbdt_bary3 q x * q.2.2 i =
          cbdt_bary2 q x * q.2.1 i +
          (-β * (cbdt_bary1 q x / (1 - β) - cbdt_bary3 q x / β)) * q.2.2 i +
          (cbdt_bary1 q x / (1 - β)) * ((1 - β) * q.1 i + β * q.2.2 i)
        field_simp [h1β_ne, hβ_ne]
        ring
      have hb := hBaryOfComb s₃ (cbdt_bary2 q x) (-β * Ufn x) (cbdt_bary1 q x / (1 - β)) hDet3
      dsimp only at hb
      rwa [← hx_eq] at hb
    have hHullS1 : ∀ x : R3, x ∈ surfTriHull s₁ ↔ x ∈ surfTriHull q ∧ Sfn x ≤ 1 := by
      intro x
      obtain ⟨b1, b2, b3⟩ := hBaryS1 x
      rw [hHullIff s₁ x hDet1, hHullIff q x hD, b1, b2, b3]
      have hsum_eq : (cbdt_bary1 q x - (1 - α) / α * cbdt_bary2 q x -
          (1 - β) / β * cbdt_bary3 q x) + cbdt_bary2 q x / α + cbdt_bary3 q x / β =
          cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x := by
        field_simp [hα_ne, hβ_ne]; ring
      rw [hsum_eq]
      constructor
      · rintro ⟨hw1, hw2, hw3, hs⟩
        have hq2 : 0 ≤ cbdt_bary2 q x := by
          have := mul_nonneg hw2 (le_of_lt hα0); rwa [div_mul_cancel₀ _ hα_ne] at this
        have hq3 : 0 ≤ cbdt_bary3 q x := by
          have := mul_nonneg hw3 (le_of_lt hβ0); rwa [div_mul_cancel₀ _ hβ_ne] at this
        have hc2 : 0 ≤ (1 - α) / α * cbdt_bary2 q x :=
          mul_nonneg (div_nonneg (le_of_lt h1α0) (le_of_lt hα0)) hq2
        have hc3 : 0 ≤ (1 - β) / β * cbdt_bary3 q x :=
          mul_nonneg (div_nonneg (le_of_lt h1β0) (le_of_lt hβ0)) hq3
        have hw1_S : cbdt_bary1 q x - (1 - α) / α * cbdt_bary2 q x -
            (1 - β) / β * cbdt_bary3 q x = 1 - Sfn x := by
          dsimp only [Sfn]
          calc cbdt_bary1 q x - (1 - α) / α * cbdt_bary2 q x - (1 - β) / β * cbdt_bary3 q x
              = (cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x) -
                (cbdt_bary2 q x / α + cbdt_bary3 q x / β) := by field_simp [hα_ne, hβ_ne]; ring
            _ = 1 - (cbdt_bary2 q x / α + cbdt_bary3 q x / β) := by rw [hs]
        exact ⟨⟨by linarith, hq2, hq3, hs⟩, by linarith⟩
      · rintro ⟨⟨hq1, hq2, hq3, hs⟩, hSle⟩
        have hw1_S : cbdt_bary1 q x - (1 - α) / α * cbdt_bary2 q x -
            (1 - β) / β * cbdt_bary3 q x = 1 - Sfn x := by
          dsimp only [Sfn]
          calc cbdt_bary1 q x - (1 - α) / α * cbdt_bary2 q x - (1 - β) / β * cbdt_bary3 q x
              = (cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x) -
                (cbdt_bary2 q x / α + cbdt_bary3 q x / β) := by field_simp [hα_ne, hβ_ne]; ring
            _ = 1 - (cbdt_bary2 q x / α + cbdt_bary3 q x / β) := by rw [hs]
        exact ⟨by linarith, div_nonneg hq2 (le_of_lt hα0), div_nonneg hq3 (le_of_lt hβ0), hs⟩
    have hOpenS1 : ∀ x : R3, x ∈ surfTriOpen s₁ ↔ x ∈ surfTriOpen q ∧ Sfn x < 1 := by
      intro x
      obtain ⟨b1, b2, b3⟩ := hBaryS1 x
      rw [hOpenIff s₁ x hDet1, hOpenIff q x hD, b1, b2, b3]
      have hsum_eq : (cbdt_bary1 q x - (1 - α) / α * cbdt_bary2 q x -
          (1 - β) / β * cbdt_bary3 q x) + cbdt_bary2 q x / α + cbdt_bary3 q x / β =
          cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x := by
        field_simp [hα_ne, hβ_ne]; ring
      rw [hsum_eq]
      constructor
      · rintro ⟨hw1, hw2, hw3, hs⟩
        have hq2 : 0 < cbdt_bary2 q x := by
          have := mul_pos hw2 hα0; rwa [div_mul_cancel₀ _ hα_ne] at this
        have hq3 : 0 < cbdt_bary3 q x := by
          have := mul_pos hw3 hβ0; rwa [div_mul_cancel₀ _ hβ_ne] at this
        have hc2 : 0 < (1 - α) / α * cbdt_bary2 q x := mul_pos (div_pos h1α0 hα0) hq2
        have hc3 : 0 < (1 - β) / β * cbdt_bary3 q x := mul_pos (div_pos h1β0 hβ0) hq3
        have hw1_S : cbdt_bary1 q x - (1 - α) / α * cbdt_bary2 q x -
            (1 - β) / β * cbdt_bary3 q x = 1 - Sfn x := by
          dsimp only [Sfn]
          calc cbdt_bary1 q x - (1 - α) / α * cbdt_bary2 q x - (1 - β) / β * cbdt_bary3 q x
              = (cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x) -
                (cbdt_bary2 q x / α + cbdt_bary3 q x / β) := by field_simp [hα_ne, hβ_ne]; ring
            _ = 1 - (cbdt_bary2 q x / α + cbdt_bary3 q x / β) := by rw [hs]
        exact ⟨⟨by linarith, hq2, hq3, hs⟩, by linarith⟩
      · rintro ⟨⟨hq1, hq2, hq3, hs⟩, hSlt⟩
        have hw1_S : cbdt_bary1 q x - (1 - α) / α * cbdt_bary2 q x -
            (1 - β) / β * cbdt_bary3 q x = 1 - Sfn x := by
          dsimp only [Sfn]
          calc cbdt_bary1 q x - (1 - α) / α * cbdt_bary2 q x - (1 - β) / β * cbdt_bary3 q x
              = (cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x) -
                (cbdt_bary2 q x / α + cbdt_bary3 q x / β) := by field_simp [hα_ne, hβ_ne]; ring
            _ = 1 - (cbdt_bary2 q x / α + cbdt_bary3 q x / β) := by rw [hs]
        exact ⟨by linarith, div_pos hq2 hα0, div_pos hq3 hβ0, hs⟩
    have hHullS2 : ∀ x : R3,
        x ∈ surfTriHull s₂ ↔ x ∈ surfTriHull q ∧ 1 ≤ Sfn x ∧ 0 ≤ Ufn x := by
      intro x
      obtain ⟨b1, b2, b3⟩ := hBaryS2 x
      rw [hHullIff s₂ x hDet2, hHullIff q x hD, b1, b2, b3]
      have hsum_eq : (1 - β) / (1 - α) * Ufn x +
          (cbdt_bary2 q x - α * (1 - β) / (1 - α) * Ufn x) + cbdt_bary3 q x / β =
          cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x := by
        dsimp only [Ufn]; field_simp [h1α_ne, h1β_ne, hβ_ne]; ring
      rw [hsum_eq]
      have hpos_k1 : 0 < (1 - β) / (1 - α) := div_pos h1β0 h1α0
      have hpos_k2 : 0 < α / (1 - α) := div_pos hα0 h1α0
      constructor
      · rintro ⟨hw1, hw2, hw3, hs⟩
        have hU0 : 0 ≤ Ufn x := nonneg_of_mul_nonneg_right hw1 hpos_k1
        have hq3 : 0 ≤ cbdt_bary3 q x := by
          have := mul_nonneg hw3 (le_of_lt hβ0); rwa [div_mul_cancel₀ _ hβ_ne] at this
        have hq1 : 0 ≤ cbdt_bary1 q x := by
          have h1 : cbdt_bary3 q x / β ≤ cbdt_bary1 q x / (1 - β) := by
            dsimp only [Ufn] at hU0; linarith
          have h2 : 0 ≤ cbdt_bary1 q x / (1 - β) := le_trans hw3 h1
          have := mul_nonneg h2 (le_of_lt h1β0); rwa [div_mul_cancel₀ _ h1β_ne] at this
        have hq2 : 0 ≤ cbdt_bary2 q x := by
          have hpos_c : 0 ≤ α * (1 - β) / (1 - α) * Ufn x :=
            mul_nonneg (div_nonneg (mul_nonneg (le_of_lt hα0) (le_of_lt h1β0)) (le_of_lt h1α0)) hU0
          linarith
        have hw2_S : cbdt_bary2 q x - α * (1 - β) / (1 - α) * Ufn x =
            (α / (1 - α)) * (Sfn x - 1) := by
          dsimp only [Sfn, Ufn]
          calc cbdt_bary2 q x - α * (1 - β) / (1 - α) *
                (cbdt_bary1 q x / (1 - β) - cbdt_bary3 q x / β)
              = (α / (1 - α)) * (cbdt_bary2 q x / α + cbdt_bary3 q x / β -
                  (cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x)) := by
                field_simp [hα_ne, h1α_ne, h1β_ne, hβ_ne]; ring
            _ = (α / (1 - α)) * (cbdt_bary2 q x / α + cbdt_bary3 q x / β - 1) := by rw [hs]
        have hS1 : 1 ≤ Sfn x := by
          rw [hw2_S] at hw2
          have := nonneg_of_mul_nonneg_right hw2 hpos_k2
          linarith
        exact ⟨⟨hq1, hq2, hq3, hs⟩, hS1, hU0⟩
      · rintro ⟨⟨hq1, hq2, hq3, hs⟩, hS1, hU0⟩
        have hw2_S : cbdt_bary2 q x - α * (1 - β) / (1 - α) * Ufn x =
            (α / (1 - α)) * (Sfn x - 1) := by
          dsimp only [Sfn, Ufn]
          calc cbdt_bary2 q x - α * (1 - β) / (1 - α) *
                (cbdt_bary1 q x / (1 - β) - cbdt_bary3 q x / β)
              = (α / (1 - α)) * (cbdt_bary2 q x / α + cbdt_bary3 q x / β -
                  (cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x)) := by
                field_simp [hα_ne, h1α_ne, h1β_ne, hβ_ne]; ring
            _ = (α / (1 - α)) * (cbdt_bary2 q x / α + cbdt_bary3 q x / β - 1) := by rw [hs]
        refine ⟨mul_nonneg (le_of_lt hpos_k1) hU0, ?_, div_nonneg hq3 (le_of_lt hβ0), hs⟩
        rw [hw2_S]
        exact mul_nonneg (le_of_lt hpos_k2) (by linarith)
    have hOpenS2 : ∀ x : R3,
        x ∈ surfTriOpen s₂ ↔ x ∈ surfTriOpen q ∧ 1 < Sfn x ∧ 0 < Ufn x := by
      intro x
      obtain ⟨b1, b2, b3⟩ := hBaryS2 x
      rw [hOpenIff s₂ x hDet2, hOpenIff q x hD, b1, b2, b3]
      have hsum_eq : (1 - β) / (1 - α) * Ufn x +
          (cbdt_bary2 q x - α * (1 - β) / (1 - α) * Ufn x) + cbdt_bary3 q x / β =
          cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x := by
        dsimp only [Ufn]; field_simp [h1α_ne, h1β_ne, hβ_ne]; ring
      rw [hsum_eq]
      have hpos_k1 : 0 < (1 - β) / (1 - α) := div_pos h1β0 h1α0
      have hpos_k2 : 0 < α / (1 - α) := div_pos hα0 h1α0
      constructor
      · rintro ⟨hw1, hw2, hw3, hs⟩
        have hU0 : 0 < Ufn x := pos_of_mul_pos_right hw1 (le_of_lt hpos_k1)
        have hq3 : 0 < cbdt_bary3 q x := by
          have := mul_pos hw3 hβ0; rwa [div_mul_cancel₀ _ hβ_ne] at this
        have hq1 : 0 < cbdt_bary1 q x := by
          have h1 : cbdt_bary3 q x / β < cbdt_bary1 q x / (1 - β) := by
            dsimp only [Ufn] at hU0; linarith
          have h2 : 0 < cbdt_bary1 q x / (1 - β) := lt_trans hw3 h1
          have := mul_pos h2 h1β0; rwa [div_mul_cancel₀ _ h1β_ne] at this
        have hq2 : 0 < cbdt_bary2 q x := by
          have hpos_c : 0 < α * (1 - β) / (1 - α) * Ufn x :=
            mul_pos (div_pos (mul_pos hα0 h1β0) h1α0) hU0
          linarith
        have hw2_S : cbdt_bary2 q x - α * (1 - β) / (1 - α) * Ufn x =
            (α / (1 - α)) * (Sfn x - 1) := by
          dsimp only [Sfn, Ufn]
          calc cbdt_bary2 q x - α * (1 - β) / (1 - α) *
                (cbdt_bary1 q x / (1 - β) - cbdt_bary3 q x / β)
              = (α / (1 - α)) * (cbdt_bary2 q x / α + cbdt_bary3 q x / β -
                  (cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x)) := by
                field_simp [hα_ne, h1α_ne, h1β_ne, hβ_ne]; ring
            _ = (α / (1 - α)) * (cbdt_bary2 q x / α + cbdt_bary3 q x / β - 1) := by rw [hs]
        have hS1 : 1 < Sfn x := by
          rw [hw2_S] at hw2
          have := pos_of_mul_pos_right hw2 (le_of_lt hpos_k2)
          linarith
        exact ⟨⟨hq1, hq2, hq3, hs⟩, hS1, hU0⟩
      · rintro ⟨⟨hq1, hq2, hq3, hs⟩, hS1, hU0⟩
        have hw2_S : cbdt_bary2 q x - α * (1 - β) / (1 - α) * Ufn x =
            (α / (1 - α)) * (Sfn x - 1) := by
          dsimp only [Sfn, Ufn]
          calc cbdt_bary2 q x - α * (1 - β) / (1 - α) *
                (cbdt_bary1 q x / (1 - β) - cbdt_bary3 q x / β)
              = (α / (1 - α)) * (cbdt_bary2 q x / α + cbdt_bary3 q x / β -
                  (cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x)) := by
                field_simp [hα_ne, h1α_ne, h1β_ne, hβ_ne]; ring
            _ = (α / (1 - α)) * (cbdt_bary2 q x / α + cbdt_bary3 q x / β - 1) := by rw [hs]
        refine ⟨mul_pos hpos_k1 hU0, ?_, div_pos hq3 hβ0, hs⟩
        rw [hw2_S]
        exact mul_pos hpos_k2 (by linarith)
    have hHullS3 : ∀ x : R3, x ∈ surfTriHull s₃ ↔ x ∈ surfTriHull q ∧ Ufn x ≤ 0 := by
      intro x
      obtain ⟨b1, b2, b3⟩ := hBaryS3 x
      rw [hHullIff s₃ x hDet3, hHullIff q x hD, b1, b2, b3]
      have hsum_eq : cbdt_bary2 q x + -β * Ufn x + cbdt_bary1 q x / (1 - β) =
          cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x := by
        dsimp only [Ufn]; field_simp [h1β_ne, hβ_ne]; ring
      rw [hsum_eq]
      constructor
      · rintro ⟨hw1, hw2, hw3, hs⟩
        have hq1 : 0 ≤ cbdt_bary1 q x := by
          have := mul_nonneg hw3 (le_of_lt h1β0); rwa [div_mul_cancel₀ _ h1β_ne] at this
        have hUle : Ufn x ≤ 0 := by nlinarith
        have hq3 : 0 ≤ cbdt_bary3 q x := by
          have hdiv : cbdt_bary1 q x / (1 - β) ≤ cbdt_bary3 q x / β := by
            dsimp only [Ufn] at hUle; linarith
          have := mul_nonneg (le_trans hw3 hdiv) (le_of_lt hβ0)
          rwa [div_mul_cancel₀ _ hβ_ne] at this
        exact ⟨⟨hq1, hw1, hq3, hs⟩, hUle⟩
      · rintro ⟨⟨hq1, hq2, _, hs⟩, hUle⟩
        exact ⟨hq2, by nlinarith, div_nonneg hq1 (le_of_lt h1β0), hs⟩
    have hOpenS3 : ∀ x : R3, x ∈ surfTriOpen s₃ ↔ x ∈ surfTriOpen q ∧ Ufn x < 0 := by
      intro x
      obtain ⟨b1, b2, b3⟩ := hBaryS3 x
      rw [hOpenIff s₃ x hDet3, hOpenIff q x hD, b1, b2, b3]
      have hsum_eq : cbdt_bary2 q x + -β * Ufn x + cbdt_bary1 q x / (1 - β) =
          cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x := by
        dsimp only [Ufn]; field_simp [h1β_ne, hβ_ne]; ring
      rw [hsum_eq]
      constructor
      · rintro ⟨hw1, hw2, hw3, hs⟩
        have hq1 : 0 < cbdt_bary1 q x := by
          have := mul_pos hw3 h1β0; rwa [div_mul_cancel₀ _ h1β_ne] at this
        have hUlt : Ufn x < 0 := by nlinarith
        have hq3 : 0 < cbdt_bary3 q x := by
          have hdiv : cbdt_bary1 q x / (1 - β) < cbdt_bary3 q x / β := by
            dsimp only [Ufn] at hUlt; linarith
          have := mul_pos (lt_trans hw3 hdiv) hβ0
          rwa [div_mul_cancel₀ _ hβ_ne] at this
        exact ⟨⟨hq1, hw1, hq3, hs⟩, hUlt⟩
      · rintro ⟨⟨hq1, hq2, _, hs⟩, hUlt⟩
        exact ⟨hq2, by nlinarith, div_pos hq1 h1β0, hs⟩
    have hUle_imp_Sge : ∀ x : R3, x ∈ surfTriHull q → Ufn x ≤ 0 →
        1 ≤ cbdt_bary2 q x + cbdt_bary3 q x / β ∧
        cbdt_bary2 q x + cbdt_bary3 q x / β ≤ Sfn x := by
      intro x hxq hUle
      obtain ⟨_, hq2, _, hs⟩ := (hHullIff q x hD).mp hxq
      have h1_le : cbdt_bary1 q x ≤ (1 - β) * (cbdt_bary3 q x / β) := by
        have hdiv : cbdt_bary1 q x / (1 - β) ≤ cbdt_bary3 q x / β := by
          dsimp only [Ufn] at hUle; linarith
        have := mul_le_mul_of_nonneg_left hdiv (le_of_lt h1β0)
        rwa [mul_div_cancel₀ _ h1β_ne] at this
      have hlo : 1 ≤ cbdt_bary2 q x + cbdt_bary3 q x / β := by
        calc (1 : ℝ) = cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x := hs.symm
          _ ≤ (1 - β) * (cbdt_bary3 q x / β) + cbdt_bary2 q x + cbdt_bary3 q x := by linarith
          _ = cbdt_bary2 q x + cbdt_bary3 q x / β := by field_simp [hβ_ne]; ring
      have hhi : cbdt_bary2 q x + cbdt_bary3 q x / β ≤ Sfn x := by
        dsimp only [Sfn]
        have hdiff : cbdt_bary2 q x / α - cbdt_bary2 q x = ((1 - α) / α) * cbdt_bary2 q x := by
          field_simp [hα_ne]
        have hnn : 0 ≤ ((1 - α) / α) * cbdt_bary2 q x :=
          mul_nonneg (div_nonneg (le_of_lt h1α0) (le_of_lt hα0)) hq2
        linarith
      exact ⟨hlo, hhi⟩
    have hInter12 : surfTriHull s₁ ∩ surfTriHull s₂ =
        convexHull ℝ (surfTriVerts s₁ ∩ surfTriVerts s₂) := by
      apply Set.Subset.antisymm
      · intro x ⟨hx₁, hx₂⟩
        obtain ⟨hb1, hb2, hb3, hbs⟩ := (hHullIff s₁ x hDet1).mp hx₁
        obtain ⟨hqx, hSle⟩ := (hHullS1 x).mp hx₁
        have hSge := ((hHullS2 x).mp hx₂).2.1
        have hSeq : Sfn x = 1 := le_antisymm hSle hSge
        have hqs := ((hHullIff q x hD).mp hqx).2.2.2
        have hb1_zero : cbdt_bary1 s₁ x = 0 := by
          rw [(hBaryS1 x).1]
          have : cbdt_bary1 q x - (1 - α) / α * cbdt_bary2 q x -
              (1 - β) / β * cbdt_bary3 q x =
              (cbdt_bary1 q x + cbdt_bary2 q x + cbdt_bary3 q x) - Sfn x := by
            dsimp only [Sfn]; field_simp [hα_ne, hβ_ne]; ring
          linarith
        have hx_seg : x ∈ segment ℝ PAB PAC := by
          refine ⟨cbdt_bary2 s₁ x, cbdt_bary3 s₁ x, hb2, hb3, by linarith, ?_⟩
          conv_rhs => rw [hCramerExpand s₁ x hDet1]
          dsimp only [s₁]
          rw [hb1_zero, zero_smul, zero_add]
        rw [← convexHull_pair] at hx_seg
        refine convexHull_mono ?_ hx_seg
        intro v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl <;> simp [s₁, s₂, surfTriVerts]
      · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right)
    have hInter23 : surfTriHull s₂ ∩ surfTriHull s₃ =
        convexHull ℝ (surfTriVerts s₂ ∩ surfTriVerts s₃) := by
      apply Set.Subset.antisymm
      · intro x ⟨hx₂, hx₃⟩
        obtain ⟨hb1, hb2, hb3, hbs⟩ := (hHullIff s₃ x hDet3).mp hx₃
        have hUge := ((hHullS2 x).mp hx₂).2.2
        have hUle := ((hHullS3 x).mp hx₃).2
        have hUeq : Ufn x = 0 := le_antisymm hUle hUge
        have hb2_zero : cbdt_bary2 s₃ x = 0 := by rw [(hBaryS3 x).2.1, hUeq, mul_zero]
        have hx_seg : x ∈ segment ℝ q.2.1 PAC := by
          refine ⟨cbdt_bary1 s₃ x, cbdt_bary3 s₃ x, hb1, hb3, by linarith, ?_⟩
          conv_rhs => rw [hCramerExpand s₃ x hDet3]
          dsimp only [s₃]
          rw [hb2_zero, zero_smul, add_zero]
        rw [← convexHull_pair] at hx_seg
        refine convexHull_mono ?_ hx_seg
        intro v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl <;> simp [s₂, s₃, surfTriVerts]
      · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right)
    have hInter13 : surfTriHull s₁ ∩ surfTriHull s₃ =
        convexHull ℝ (surfTriVerts s₁ ∩ surfTriVerts s₃) := by
      apply Set.Subset.antisymm
      · intro x ⟨hx₁, hx₃⟩
        obtain ⟨hqx, hSle⟩ := (hHullS1 x).mp hx₁
        have hUle := ((hHullS3 x).mp hx₃).2
        obtain ⟨hlo, hhi⟩ := hUle_imp_Sge x hqx hUle
        obtain ⟨hq1, hq2, hq3, hqs⟩ := (hHullIff q x hD).mp hqx
        have hEqMid : cbdt_bary2 q x + cbdt_bary3 q x / β = 1 := le_antisymm (le_trans hhi hSle) hlo
        have hSeq : Sfn x = 1 := le_antisymm hSle (le_trans hlo hhi)
        have hq2_zero : cbdt_bary2 q x = 0 := by
          have hdiff : Sfn x - (cbdt_bary2 q x + cbdt_bary3 q x / β) =
              ((1 - α) / α) * cbdt_bary2 q x := by
            dsimp only [Sfn]; field_simp [hα_ne]; ring
          have hpos_c : 0 < (1 - α) / α := div_pos h1α0 hα0
          nlinarith
        have hq3_eq : cbdt_bary3 q x = β := by
          rw [hq2_zero, zero_add] at hEqMid
          have := congr_arg (· * β) hEqMid
          rwa [div_mul_cancel₀ _ hβ_ne, one_mul] at this
        have hq1_eq : cbdt_bary1 q x = 1 - β := by linarith
        have hx_PAC : x = PAC := by
          conv_lhs => rw [hCramerExpand q x hD]
          rw [hq1_eq, hq2_zero, hq3_eq, zero_smul, add_zero]
          exact hPAC_eq.symm
        rw [hx_PAC]
        exact subset_convexHull ℝ _ ⟨by simp [s₁, surfTriVerts], by simp [s₃, surfTriVerts]⟩
      · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right)
    rw [hL_eq]
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact ⟨hDet1, hNotCol s₁ hDet1⟩
      · exact ⟨hDet2, hNotCol s₂ hDet2⟩
      · exact ⟨hDet3, hNotCol s₃ hDet3⟩
    · ext x
      simp only [surfCarrier, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨s, rfl | rfl | rfl, hx⟩
        · exact ((hHullS1 x).mp hx).1
        · exact ((hHullS2 x).mp hx).1
        · exact ((hHullS3 x).mp hx).1
      · intro hx
        rcases le_total (Sfn x) 1 with hSle | hSge
        · exact ⟨s₁, Or.inl rfl, (hHullS1 x).mpr ⟨hx, hSle⟩⟩
        · rcases le_total 0 (Ufn x) with hUge | hUle
          · exact ⟨s₂, Or.inr (Or.inl rfl), (hHullS2 x).mpr ⟨hx, hSge, hUge⟩⟩
          · exact ⟨s₃, Or.inr (Or.inr rfl), (hHullS3 x).mpr ⟨hx, hUle⟩⟩
    · intro s hs x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact ((hOpenS1 x).mp hx).1
      · exact ((hOpenS2 x).mp hx).1
      · exact ((hOpenS3 x).mp hx).1
    · rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
      · intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · rw [Set.disjoint_left]; intro x hx₁ hx₂
          linarith [((hOpenS1 x).mp hx₁).2, ((hOpenS2 x).mp hx₂).2.1]
        · rw [Set.disjoint_left]; intro x hx₁ hx₃
          obtain ⟨hxq_op, hSlt⟩ := (hOpenS1 x).mp hx₁
          have hUlt := ((hOpenS3 x).mp hx₃).2
          obtain ⟨hlo, hhi⟩ := hUle_imp_Sge x hxq_op.1 (le_of_lt hUlt)
          linarith
      · intro s hs
        rw [List.mem_singleton.mp hs, Set.disjoint_left]
        intro x hx₂ hx₃
        linarith [((hOpenS2 x).mp hx₂).2.2, ((hOpenS3 x).mp hx₃).2]
    · intro a ha b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · simp [surfTriHull]
      · exact hInter12
      · exact hInter13
      · exact hHullInterSymm s₁ s₂ hInter12
      · simp [surfTriHull]
      · exact hInter23
      · exact hHullInterSymm s₁ s₃ hInter13
      · exact hHullInterSymm s₂ s₃ hInter23
      · simp [surfTriHull]
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · rcases hSigns with ⟨hA, _, _⟩ | ⟨hA, _, _⟩
        · exact Or.inl (hHullPlaneLe n c s₁ (le_of_lt hA) (by linarith [hlPAB]) (by linarith [hlPAC]))
        · exact Or.inr (hHullPlaneGe n c s₁ (le_of_lt hA) (by linarith [hlPAB]) (by linarith [hlPAC]))
      · rcases hSigns with ⟨_, hB, _⟩ | ⟨_, hB, _⟩
        · exact Or.inr (hHullPlaneGe n c s₂ (by linarith [hlPAB]) (le_of_lt hB) (by linarith [hlPAC]))
        · exact Or.inl (hHullPlaneLe n c s₂ (by linarith [hlPAB]) (le_of_lt hB) (by linarith [hlPAC]))
      · rcases hSigns with ⟨_, hB, hC⟩ | ⟨_, hB, hC⟩
        · exact Or.inr (hHullPlaneGe n c s₃ (le_of_lt hB) (le_of_lt hC) (by linarith [hlPAC]))
        · exact Or.inl (hHullPlaneLe n c s₃ (le_of_lt hB) (le_of_lt hC) (by linarith [hlPAC]))
    · intro s hs w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;>
        (simp only [s₁, s₂, s₃, surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw;
         rcases hw with rfl | rfl | rfl)
      · exact Or.inl (by simp [surfTriVerts])
      · exact Or.inr ⟨q.1, by simp [surfTriVerts], q.2.1, by simp [surfTriVerts], hOppAB, rfl⟩
      · exact Or.inr ⟨q.1, by simp [surfTriVerts], q.2.2, by simp [surfTriVerts], hOppAC, rfl⟩
      · exact Or.inr ⟨q.1, by simp [surfTriVerts], q.2.1, by simp [surfTriVerts], hOppAB, rfl⟩
      · exact Or.inl (by simp [surfTriVerts])
      · exact Or.inr ⟨q.1, by simp [surfTriVerts], q.2.2, by simp [surfTriVerts], hOppAC, rfl⟩
      · exact Or.inl (by simp [surfTriVerts])
      · exact Or.inl (by simp [surfTriVerts])
      · exact Or.inr ⟨q.1, by simp [surfTriVerts], q.2.2, by simp [surfTriVerts], hOppAC, rfl⟩

  have hCutSingle : ∀ (n : R3) (c : ℝ) (t : R3 × R3 × R3), cbdt_det t ≠ 0 →
      LocalCutSpec n c t (cbdt_cutSingleTri n c t) := by
    intro n c t hD
    unfold cbdt_cutSingleTri
    dsimp only
    set lA := cbdt_planeEval n c t.1
    set lB := cbdt_planeEval n c t.2.1
    set lC := cbdt_planeEval n c t.2.2
    have hD1 : cbdt_det (cbdt_rotTri3 t) ≠ 0 := by rw [(hRotProps t).1]; exact hD
    have hD2 : cbdt_det (cbdt_rotTri3 (cbdt_rotTri3 t)) ≠ 0 := by
      rw [(hRotProps (cbdt_rotTri3 t)).1]; exact hD1
    split_ifs with h0 hA0 hB0 hC0 hBC hCA
    · refine ⟨by simp, ?_, ?_, ?_, List.pairwise_singleton _ _, ?_, ?_, ?_⟩
      · intro s hs; rw [List.mem_singleton.mp hs]; exact ⟨hD, hNotCol t hD⟩
      · ext x; simp [surfCarrier]
      · intro s hs; rw [List.mem_singleton.mp hs]
      · intro s₁ hs₁ s₂ hs₂
        rw [List.mem_singleton.mp hs₁, List.mem_singleton.mp hs₂]
        simp [surfTriHull]
      · intro s hs; rw [List.mem_singleton.mp hs]
        rcases h0 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl (hHullPlaneLe n c t h1 h2 h3)
        · exact Or.inr (hHullPlaneGe n c t h1 h2 h3)
      · intro s hs w hw; rw [List.mem_singleton.mp hs] at hw; exact Or.inl hw
    · apply hCutCase1Spec n c t hD hA0
      rcases lt_trichotomy lB 0 with hb_lt | hb_eq | hb_gt <;>
        rcases lt_trichotomy lC 0 with hc_lt | hc_eq | hc_gt
      · exfalso; exact h0 (Or.inl ⟨le_of_eq hA0, le_of_lt hb_lt, le_of_lt hc_lt⟩)
      · exfalso; exact h0 (Or.inl ⟨le_of_eq hA0, le_of_lt hb_lt, le_of_eq hc_eq⟩)
      · exact Or.inl ⟨hb_lt, hc_gt⟩
      · exfalso; exact h0 (Or.inl ⟨le_of_eq hA0, le_of_eq hb_eq, le_of_lt hc_lt⟩)
      · exfalso; exact h0 (Or.inl ⟨le_of_eq hA0, le_of_eq hb_eq, le_of_eq hc_eq⟩)
      · exfalso; exact h0 (Or.inr ⟨le_of_eq hA0.symm, le_of_eq hb_eq.symm, le_of_lt hc_gt⟩)
      · exact Or.inr ⟨hc_lt, hb_gt⟩
      · exfalso; exact h0 (Or.inr ⟨le_of_eq hA0.symm, le_of_lt hb_gt, le_of_eq hc_eq.symm⟩)
      · exfalso; exact h0 (Or.inr ⟨le_of_eq hA0.symm, le_of_lt hb_gt, le_of_lt hc_gt⟩)
    · apply hLocalRot
      apply hCutCase1Spec n c (cbdt_rotTri3 t) hD1 hB0
      dsimp only [cbdt_rotTri3]
      rcases lt_trichotomy lA 0 with ha_lt | ha_eq | ha_gt <;>
        rcases lt_trichotomy lC 0 with hc_lt | hc_eq | hc_gt
      · exfalso; exact h0 (Or.inl ⟨le_of_lt ha_lt, le_of_eq hB0, le_of_lt hc_lt⟩)
      · exfalso; exact h0 (Or.inl ⟨le_of_lt ha_lt, le_of_eq hB0, le_of_eq hc_eq⟩)
      · exact Or.inr ⟨ha_lt, hc_gt⟩
      · exact absurd ha_eq hA0
      · exact absurd ha_eq hA0
      · exact absurd ha_eq hA0
      · exact Or.inl ⟨hc_lt, ha_gt⟩
      · exfalso; exact h0 (Or.inr ⟨le_of_lt ha_gt, le_of_eq hB0.symm, le_of_eq hc_eq.symm⟩)
      · exfalso; exact h0 (Or.inr ⟨le_of_lt ha_gt, le_of_eq hB0.symm, le_of_lt hc_gt⟩)
    · apply hLocalRot; apply hLocalRot
      apply hCutCase1Spec n c (cbdt_rotTri3 (cbdt_rotTri3 t)) hD2 hC0
      dsimp only [cbdt_rotTri3]
      rcases lt_trichotomy lA 0 with ha_lt | ha_eq | ha_gt <;>
        rcases lt_trichotomy lB 0 with hb_lt | hb_eq | hb_gt
      · exfalso; exact h0 (Or.inl ⟨le_of_lt ha_lt, le_of_lt hb_lt, le_of_eq hC0⟩)
      · exact absurd hb_eq hB0
      · exact Or.inl ⟨ha_lt, hb_gt⟩
      · exact absurd ha_eq hA0
      · exact absurd ha_eq hA0
      · exact absurd ha_eq hA0
      · exact Or.inr ⟨hb_lt, ha_gt⟩
      · exact absurd hb_eq hB0
      · exfalso; exact h0 (Or.inr ⟨le_of_lt ha_gt, le_of_lt hb_gt, le_of_eq hC0.symm⟩)
    · apply hCutCase2Spec n c t hD
      rcases hBC with ⟨hb, hc⟩ | ⟨hb, hc⟩
      · rcases lt_trichotomy lA 0 with ha_lt | ha_eq | ha_gt
        · exact Or.inl ⟨ha_lt, hb, hc⟩
        · exact absurd ha_eq hA0
        · exfalso; exact h0 (Or.inr ⟨le_of_lt ha_gt, le_of_lt hb, le_of_lt hc⟩)
      · rcases lt_trichotomy lA 0 with ha_lt | ha_eq | ha_gt
        · exfalso; exact h0 (Or.inl ⟨le_of_lt ha_lt, le_of_lt hb, le_of_lt hc⟩)
        · exact absurd ha_eq hA0
        · exact Or.inr ⟨ha_gt, hb, hc⟩
    · apply hLocalRot
      apply hCutCase2Spec n c (cbdt_rotTri3 t) hD1
      dsimp only [cbdt_rotTri3]
      rcases hCA with ⟨hc, ha⟩ | ⟨hc, ha⟩
      · rcases lt_trichotomy lB 0 with hb_lt | hb_eq | hb_gt
        · exact Or.inl ⟨hb_lt, hc, ha⟩
        · exact absurd hb_eq hB0
        · exfalso; exact h0 (Or.inr ⟨le_of_lt ha, le_of_lt hb_gt, le_of_lt hc⟩)
      · rcases lt_trichotomy lB 0 with hb_lt | hb_eq | hb_gt
        · exfalso; exact h0 (Or.inl ⟨le_of_lt ha, le_of_lt hb_lt, le_of_lt hc⟩)
        · exact absurd hb_eq hB0
        · exact Or.inr ⟨hb_gt, hc, ha⟩
    · apply hLocalRot; apply hLocalRot
      apply hCutCase2Spec n c (cbdt_rotTri3 (cbdt_rotTri3 t)) hD2
      dsimp only [cbdt_rotTri3]
      rcases lt_trichotomy lC 0 with hc_lt | hc_eq | hc_gt
      · have hb_gt : 0 < lB := by
          rcases lt_trichotomy lB 0 with hb_lt | hb_eq | hb_gt
          · exfalso; exact hBC (Or.inr ⟨hb_lt, hc_lt⟩)
          · exact absurd hb_eq hB0
          · exact hb_gt
        have ha_gt : 0 < lA := by
          rcases lt_trichotomy lA 0 with ha_lt | ha_eq | ha_gt
          · exfalso; exact hCA (Or.inr ⟨hc_lt, ha_lt⟩)
          · exact absurd ha_eq hA0
          · exact ha_gt
        exact Or.inl ⟨hc_lt, ha_gt, hb_gt⟩
      · exact absurd hc_eq hC0
      · have hb_lt : lB < 0 := by
          rcases lt_trichotomy lB 0 with hb_lt | hb_eq | hb_gt
          · exact hb_lt
          · exact absurd hb_eq hB0
          · exfalso; exact hBC (Or.inl ⟨hb_gt, hc_gt⟩)
        have ha_lt : lA < 0 := by
          rcases lt_trichotomy lA 0 with ha_lt | ha_eq | ha_gt
          · exact ha_lt
          · exact absurd ha_eq hA0
          · exfalso; exact hCA (Or.inl ⟨hc_gt, ha_gt⟩)
        exact Or.inr ⟨hc_gt, ha_lt, hb_lt⟩

  have hInterConform : ∀ (n : R3) (c : ℝ) (t₁ t₂ s₁ s₂ : R3 × R3 × R3),
      cbdt_det t₁ ≠ 0 → cbdt_det t₂ ≠ 0 → cbdt_det s₁ ≠ 0 → cbdt_det s₂ ≠ 0 →
      Disjoint (surfTriOpen t₁) (surfTriOpen t₂) →
      surfTriHull t₁ ∩ surfTriHull t₂ = convexHull ℝ (surfTriVerts t₁ ∩ surfTriVerts t₂) →
      surfTriHull s₁ ⊆ surfTriHull t₁ → surfTriHull s₂ ⊆ surfTriHull t₂ →
      ((∀ x ∈ surfTriHull s₁, inner ℝ n x ≤ c) ∨ (∀ x ∈ surfTriHull s₁, c ≤ inner ℝ n x)) →
      ((∀ x ∈ surfTriHull s₂, inner ℝ n x ≤ c) ∨ (∀ x ∈ surfTriHull s₂, c ≤ inner ℝ n x)) →
      (∀ w ∈ surfTriVerts s₁,
        w ∈ surfTriVerts t₁ ∨
        ∃ X ∈ surfTriVerts t₁, ∃ Y ∈ surfTriVerts t₁,
          ((cbdt_planeEval n c X < 0 ∧ 0 < cbdt_planeEval n c Y) ∨
           (cbdt_planeEval n c Y < 0 ∧ 0 < cbdt_planeEval n c X)) ∧
          w = cbdt_edgeCutPt n c X Y) →
      (∀ w ∈ surfTriVerts s₂,
        w ∈ surfTriVerts t₂ ∨
        ∃ X ∈ surfTriVerts t₂, ∃ Y ∈ surfTriVerts t₂,
          ((cbdt_planeEval n c X < 0 ∧ 0 < cbdt_planeEval n c Y) ∨
           (cbdt_planeEval n c Y < 0 ∧ 0 < cbdt_planeEval n c X)) ∧
          w = cbdt_edgeCutPt n c X Y) →
      surfTriHull s₁ ∩ surfTriHull s₂ = convexHull ℝ (surfTriVerts s₁ ∩ surfTriVerts s₂) := by
    intro n c t₁ t₂ s₁ s₂ hD₁ hD₂ hDs₁ hDs₂ hDisjOpen hConfParent hSub₁ hSub₂
      hSign₁ hSign₂ hOrig₁ hOrig₂
    apply Set.Subset.antisymm
    · intro x ⟨hxs₁, hxs₂⟩
      have hxt₁ : x ∈ surfTriHull t₁ := hSub₁ hxs₁
      have hxt₂ : x ∈ surfTriHull t₂ := hSub₂ hxs₂
      let W := surfTriVerts t₁ ∩ surfTriVerts t₂
      have hxW : x ∈ convexHull ℝ W := by
        have hxI : x ∈ surfTriHull t₁ ∩ surfTriHull t₂ := ⟨hxt₁, hxt₂⟩
        rwa [hConfParent] at hxI
      have hDistVerts : ∀ q : R3 × R3 × R3, cbdt_det q ≠ 0 →
          q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2 := by
        intro q hDq
        refine ⟨?_, ?_, ?_⟩
        · intro h; apply hDq; dsimp [cbdt_det]; rw [h]; dsimp [det3Vec]; ring
        · intro h; apply hDq; dsimp [cbdt_det]; rw [h]; dsimp [det3Vec]; ring
        · intro h; apply hDq; dsimp [cbdt_det]; rw [h]; dsimp [det3Vec]; ring
      have hNotAllVerts : ¬ (surfTriVerts t₁ ⊆ W) := by
        intro hSubAll
        obtain ⟨hne12, hne23, hne13⟩ := hDistVerts t₁ hD₁
        have hm1 : t₁.1 ∈ surfTriVerts t₂ := (hSubAll (by simp [surfTriVerts])).2
        have hm2 : t₁.2.1 ∈ surfTriVerts t₂ := (hSubAll (by simp [surfTriVerts])).2
        have hm3 : t₁.2.2 ∈ surfTriVerts t₂ := (hSubAll (by simp [surfTriVerts])).2
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2 hm3
        have hSumEq : t₁.1 + t₁.2.1 + t₁.2.2 = t₂.1 + t₂.2.1 + t₂.2.2 := by
          rcases hm1 with h1 | h1 | h1 <;>
            rcases hm2 with h2 | h2 | h2 <;>
            rcases hm3 with h3 | h3 | h3
          all_goals
            try (exfalso; exact hne12 (h1.trans h2.symm))
            try (exfalso; exact hne23 (h2.trans h3.symm))
            try (exfalso; exact hne13 (h1.trans h3.symm))
            try rw [h1, h2, h3]
            try abel
        let x₀ : R3 := (1 / 3 : ℝ) • t₁.1 + (1 / 3 : ℝ) • t₁.2.1 + (1 / 3 : ℝ) • t₁.2.2
        have hx₀_eq₂ : x₀ = (1 / 3 : ℝ) • t₂.1 + (1 / 3 : ℝ) • t₂.2.1 + (1 / 3 : ℝ) • t₂.2.2 := by
          dsimp only [x₀]
          have hsmul1 : (1 / 3 : ℝ) • t₁.1 + (1 / 3 : ℝ) • t₁.2.1 + (1 / 3 : ℝ) • t₁.2.2 =
              (1 / 3 : ℝ) • (t₁.1 + t₁.2.1 + t₁.2.2) := by simp [smul_add]
          have hsmul2 : (1 / 3 : ℝ) • t₂.1 + (1 / 3 : ℝ) • t₂.2.1 + (1 / 3 : ℝ) • t₂.2.2 =
              (1 / 3 : ℝ) • (t₂.1 + t₂.2.1 + t₂.2.2) := by simp [smul_add]
          rw [hsmul1, hSumEq, hsmul2]
        have hx₀_op₁ : x₀ ∈ surfTriOpen t₁ := by
          rw [hOpenIff t₁ x₀ hD₁]
          have hb := hBaryOfComb t₁ (1 / 3) (1 / 3) (1 / 3) hD₁
          dsimp only at hb
          rw [hb.1, hb.2.1, hb.2.2]
          norm_num
        have hx₀_op₂ : x₀ ∈ surfTriOpen t₂ := by
          rw [hOpenIff t₂ x₀ hD₂, hx₀_eq₂]
          have hb := hBaryOfComb t₂ (1 / 3) (1 / 3) (1 / 3) hD₂
          dsimp only at hb
          rw [hb.1, hb.2.1, hb.2.2]
          norm_num
        exact Set.disjoint_left.mp hDisjOpen hx₀_op₁ hx₀_op₂
      have hExtremeVert : ∀ (t s : R3 × R3 × R3) (U : R3),
          cbdt_det t ≠ 0 → cbdt_det s ≠ 0 → surfTriHull s ⊆ surfTriHull t →
          U ∈ surfTriVerts t → U ∈ surfTriHull s → U ∈ surfTriVerts s := by
        intro t s U hDt hDs hSub hUt hUs
        have hexRot : ∃ q : R3 × R3 × R3,
            cbdt_det q ≠ 0 ∧ surfTriHull q = surfTriHull t ∧ q.1 = U := by
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hUt
          rcases hUt with rfl | rfl | rfl
          · exact ⟨t, hDt, rfl, rfl⟩
          · exact ⟨cbdt_rotTri3 t, (hRotProps t).1.symm ▸ hDt, (hRotProps t).2.2.1, rfl⟩
          · refine ⟨cbdt_rotTri3 (cbdt_rotTri3 t), ?_, ?_, rfl⟩
            · rw [(hRotProps _).1, (hRotProps _).1]; exact hDt
            · rw [(hRotProps _).2.2.1, (hRotProps _).2.2.1]
        rcases hexRot with ⟨q, hDq, hHq, rfl⟩
        have hSubQ : surfTriHull s ⊆ surfTriHull q := hHq.symm ▸ hSub
        have hVertQ : ∀ v ∈ surfTriHull q,
            0 ≤ 1 - cbdt_bary1 q v ∧ (1 - cbdt_bary1 q v = 0 → v = q.1) := by
          intro v hv
          obtain ⟨hb1, hb2, hb3, hbs⟩ := (hHullIff q v hDq).mp hv
          refine ⟨by linarith, fun hz => ?_⟩
          have hb1_1 : cbdt_bary1 q v = 1 := by linarith
          have hb2_0 : cbdt_bary2 q v = 0 := by linarith
          have hb3_0 : cbdt_bary3 q v = 0 := by linarith
          conv_lhs => rw [hCramerExpand q v hDq]
          rw [hb1_1, hb2_0, hb3_0]; simp
        obtain ⟨μ₁, μ₂, μ₃, hμs⟩ := (hHullIff s q.1 hDs).mp hUs
        have hExpU := hCramerExpand s q.1 hDs
        have hs1q : s.1 ∈ surfTriHull q := hSubQ (subset_convexHull ℝ _ (by simp [surfTriVerts]))
        have hs2q : s.2.1 ∈ surfTriHull q := hSubQ (subset_convexHull ℝ _ (by simp [surfTriVerts]))
        have hs3q : s.2.2 ∈ surfTriHull q := hSubQ (subset_convexHull ℝ _ (by simp [surfTriVerts]))
        obtain ⟨hd1, he1⟩ := hVertQ s.1 hs1q
        obtain ⟨hd2, he2⟩ := hVertQ s.2.1 hs2q
        obtain ⟨hd3, he3⟩ := hVertQ s.2.2 hs3q
        have hbU : cbdt_bary1 q q.1 = 1 := by
          have hb := hBaryOfComb q 1 0 0 hDq
          simpa using hb.1
        have hLin3 : cbdt_bary1 q q.1 =
            cbdt_bary1 s q.1 * cbdt_bary1 q s.1 +
            cbdt_bary2 s q.1 * cbdt_bary1 q s.2.1 +
            cbdt_bary3 s q.1 * cbdt_bary1 q s.2.2 := by
          conv_lhs => rw [hExpU]
          have l1 := (hBaryLin q (cbdt_bary1 s q.1) (cbdt_bary2 s q.1) s.1 s.2.1).1
          have l2 := (hBaryLin q 1 (cbdt_bary3 s q.1)
            (cbdt_bary1 s q.1 • s.1 + cbdt_bary2 s q.1 • s.2.1) s.2.2).1
          simp only [one_smul, one_mul] at l2
          rw [l2, l1]
        have hm1 : 0 ≤ cbdt_bary1 s q.1 * (1 - cbdt_bary1 q s.1) := mul_nonneg μ₁ hd1
        have hm2 : 0 ≤ cbdt_bary2 s q.1 * (1 - cbdt_bary1 q s.2.1) := mul_nonneg μ₂ hd2
        have hm3 : 0 ≤ cbdt_bary3 s q.1 * (1 - cbdt_bary1 q s.2.2) := mul_nonneg μ₃ hd3
        have hSumZero : cbdt_bary1 s q.1 * (1 - cbdt_bary1 q s.1) +
            cbdt_bary2 s q.1 * (1 - cbdt_bary1 q s.2.1) +
            cbdt_bary3 s q.1 * (1 - cbdt_bary1 q s.2.2) = 0 := by linarith
        by_cases hp1 : 0 < cbdt_bary1 s q.1
        · have : s.1 = q.1 := he1 (by nlinarith)
          rw [← this]; simp [surfTriVerts]
        · by_cases hp2 : 0 < cbdt_bary2 s q.1
          · have : s.2.1 = q.1 := he2 (by nlinarith)
            rw [← this]; simp [surfTriVerts]
          · have hp3 : 0 < cbdt_bary3 s q.1 := by linarith
            have : s.2.2 = q.1 := he3 (by nlinarith)
            rw [← this]; simp [surfTriVerts]
      have hExtremeEdge : ∀ (t s : R3 × R3 × R3) (U V : R3),
          cbdt_det t ≠ 0 → cbdt_det s ≠ 0 → surfTriHull s ⊆ surfTriHull t →
          U ≠ V → U ∈ surfTriVerts t → V ∈ surfTriVerts t →
          (∀ w ∈ surfTriVerts s,
            w ∈ surfTriVerts t ∨
            ∃ X ∈ surfTriVerts t, ∃ Y ∈ surfTriVerts t,
              ((cbdt_planeEval n c X < 0 ∧ 0 < cbdt_planeEval n c Y) ∨
               (cbdt_planeEval n c Y < 0 ∧ 0 < cbdt_planeEval n c X)) ∧
              w = cbdt_edgeCutPt n c X Y) →
          (∀ z ∈ surfTriHull s ∩ segment ℝ U V,
            z ∈ convexHull ℝ (surfTriVerts s ∩ segment ℝ U V)) ∧
          (∀ w ∈ surfTriVerts s ∩ segment ℝ U V,
            w ∈ ({U, V} : Set R3) ∨
            (((cbdt_planeEval n c U < 0 ∧ 0 < cbdt_planeEval n c V) ∨
              (cbdt_planeEval n c V < 0 ∧ 0 < cbdt_planeEval n c U)) ∧
             w = cbdt_edgeCutPt n c U V)) := by
        intro t s U V hDt hDs hSub hUV hUt hVt hOrig
        have hexRot : ∃ q : R3 × R3 × R3,
            cbdt_det q ≠ 0 ∧ surfTriVerts q = surfTriVerts t ∧ surfTriHull q = surfTriHull t ∧
            ({q.1, q.2.1} : Set R3) = ({U, V} : Set R3) ∧
            segment ℝ q.1 q.2.1 = segment ℝ U V := by
          obtain ⟨hne12, hne23, hne13⟩ := hDistVerts t hDt
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hUt hVt
          rcases hUt with rfl | rfl | rfl <;> rcases hVt with rfl | rfl | rfl
          · exact absurd rfl hUV
          · exact ⟨t, hDt, rfl, rfl, rfl, rfl⟩
          · refine ⟨cbdt_rotTri3 (cbdt_rotTri3 t), ?_, ?_, ?_, ?_, ?_⟩
            · rw [(hRotProps _).1, (hRotProps _).1]; exact hDt
            · rw [(hRotProps _).2.1, (hRotProps _).2.1]
            · rw [(hRotProps _).2.2.1, (hRotProps _).2.2.1]
            · ext z; simp [cbdt_rotTri3]; tauto
            · dsimp [cbdt_rotTri3]; exact segment_symm ℝ _ _
          · exact ⟨t, hDt, rfl, rfl, by ext z; simp; tauto, segment_symm ℝ _ _⟩
          · exact absurd rfl hUV
          · exact ⟨cbdt_rotTri3 t, (hRotProps t).1.symm ▸ hDt, (hRotProps t).2.1,
              (hRotProps t).2.2.1, rfl, rfl⟩
          · refine ⟨cbdt_rotTri3 (cbdt_rotTri3 t), ?_, ?_, ?_, rfl, rfl⟩
            · rw [(hRotProps _).1, (hRotProps _).1]; exact hDt
            · rw [(hRotProps _).2.1, (hRotProps _).2.1]
            · rw [(hRotProps _).2.2.1, (hRotProps _).2.2.1]
          · exact ⟨cbdt_rotTri3 t, (hRotProps t).1.symm ▸ hDt, (hRotProps t).2.1,
              (hRotProps t).2.2.1, by ext z; simp [cbdt_rotTri3]; tauto, segment_symm ℝ _ _⟩
          · exact absurd rfl hUV
        rcases hexRot with ⟨q, hDq, hVq, hHq, hPairEq, hSegEq⟩
        have hSubQ : surfTriHull s ⊆ surfTriHull q := hHq.symm ▸ hSub
        have hPhiSeg : ∀ z ∈ surfTriHull q, z ∈ segment ℝ U V ↔ cbdt_bary3 q z = 0 := by
          intro z hzq
          obtain ⟨hb1, hb2, _, hbs⟩ := (hHullIff q z hDq).mp hzq
          rw [← hSegEq, (hSegBary q z hDq).1]
          exact ⟨fun h => h.2.2.1, fun h0 => ⟨hb1, hb2, h0, by linarith⟩⟩
        have hPhiVert : ∀ v ∈ surfTriVerts t, cbdt_bary3 q v = 0 → v ∈ ({U, V} : Set R3) := by
          intro v hv h0
          rw [← hVq] at hv
          rw [← hPairEq]
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl
          · simp
          · simp
          · exfalso
            have hb3 : cbdt_bary3 q q.2.2 = 1 := by
              have hb := hBaryOfComb q 0 0 1 hDq
              simpa using hb.2.2
            linarith
        refine ⟨?_, ?_⟩
        · rintro z ⟨hzs, hzseg⟩
          obtain ⟨μ₁, μ₂, μ₃, hμs⟩ := (hHullIff s z hDs).mp hzs
          have hExpZ := hCramerExpand s z hDs
          have hs1q : s.1 ∈ surfTriHull q := hSubQ (subset_convexHull ℝ _ (by simp [surfTriVerts]))
          have hs2q : s.2.1 ∈ surfTriHull q := hSubQ (subset_convexHull ℝ _ (by simp [surfTriVerts]))
          have hs3q : s.2.2 ∈ surfTriHull q := hSubQ (subset_convexHull ℝ _ (by simp [surfTriVerts]))
          have hp1_nn : 0 ≤ cbdt_bary3 q s.1 := ((hHullIff q s.1 hDq).mp hs1q).2.2.1
          have hp2_nn : 0 ≤ cbdt_bary3 q s.2.1 := ((hHullIff q s.2.1 hDq).mp hs2q).2.2.1
          have hp3_nn : 0 ≤ cbdt_bary3 q s.2.2 := ((hHullIff q s.2.2 hDq).mp hs3q).2.2.1
          have hpz_0 : cbdt_bary3 q z = 0 := (hPhiSeg z (hSubQ hzs)).mp hzseg
          have hLinZ : cbdt_bary3 q z =
              cbdt_bary1 s z * cbdt_bary3 q s.1 +
              cbdt_bary2 s z * cbdt_bary3 q s.2.1 +
              cbdt_bary3 s z * cbdt_bary3 q s.2.2 := by
            conv_lhs => rw [hExpZ]
            have l1 := (hBaryLin q (cbdt_bary1 s z) (cbdt_bary2 s z) s.1 s.2.1).2.2
            have l2 := (hBaryLin q 1 (cbdt_bary3 s z)
              (cbdt_bary1 s z • s.1 + cbdt_bary2 s z • s.2.1) s.2.2).2.2
            simp only [one_smul, one_mul] at l2
            rw [l2, l1]
          have hm1 : 0 ≤ cbdt_bary1 s z * cbdt_bary3 q s.1 := mul_nonneg μ₁ hp1_nn
          have hm2 : 0 ≤ cbdt_bary2 s z * cbdt_bary3 q s.2.1 := mul_nonneg μ₂ hp2_nn
          have hm3 : 0 ≤ cbdt_bary3 s z * cbdt_bary3 q s.2.2 := mul_nonneg μ₃ hp3_nn
          rw [hExpZ]
          refine hFilteredCombInHull _ s.1 s.2.1 s.2.2 _ _ _ μ₁ μ₂ μ₃ hμs ?_ ?_ ?_
          · intro hp1
            exact ⟨by simp [surfTriVerts], (hPhiSeg s.1 hs1q).mpr (by nlinarith)⟩
          · intro hp2
            exact ⟨by simp [surfTriVerts], (hPhiSeg s.2.1 hs2q).mpr (by nlinarith)⟩
          · intro hp3
            exact ⟨by simp [surfTriVerts], (hPhiSeg s.2.2 hs3q).mpr (by nlinarith)⟩
        · rintro w ⟨hws, hwseg⟩
          have hwq : w ∈ surfTriHull q := hSubQ (subset_convexHull ℝ _ hws)
          have hpw0 : cbdt_bary3 q w = 0 := (hPhiSeg w hwq).mp hwseg
          rcases hOrig w hws with hwt | ⟨X, hXt, Y, hYt, hOppXY, rfl⟩
          · exact Or.inl (hPhiVert w hwt hpw0)
          · right
            obtain ⟨η, hη0, hη1, hCutXY, _⟩ := hEdgeCutProps n c X Y hOppXY
            have h1η0 : 0 < 1 - η := by linarith
            have hXq : X ∈ surfTriHull q :=
              hHq.symm ▸ subset_convexHull ℝ _ hXt
            have hYq : Y ∈ surfTriHull q :=
              hHq.symm ▸ subset_convexHull ℝ _ hYt
            have hpX_nn : 0 ≤ cbdt_bary3 q X := ((hHullIff q X hDq).mp hXq).2.2.1
            have hpY_nn : 0 ≤ cbdt_bary3 q Y := ((hHullIff q Y hDq).mp hYq).2.2.1
            have hLinXY : cbdt_bary3 q (cbdt_edgeCutPt n c X Y) =
                (1 - η) * cbdt_bary3 q X + η * cbdt_bary3 q Y := by
              rw [hCutXY, (hBaryLin q (1 - η) η X Y).2.2]
            rw [hLinXY] at hpw0
            have hpX0 : cbdt_bary3 q X = 0 := by nlinarith
            have hpY0 : cbdt_bary3 q Y = 0 := by nlinarith
            have hXUV := hPhiVert X hXt hpX0
            have hYUV := hPhiVert Y hYt hpY0
            have hXY_ne : X ≠ Y := by
              intro hEq; rw [hEq] at hOppXY
              rcases hOppXY with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hXUV hYUV
            rcases hXUV with hXU | hXV <;> rcases hYUV with hYU | hYV
            · exact absurd (hXU.trans hYU.symm) hXY_ne
            · rw [hXU, hYV] at hOppXY ⊢
              exact ⟨hOppXY, rfl⟩
            · rw [hXV, hYU] at hOppXY ⊢
              refine ⟨?_, hEdgeCutSymm n c V U⟩
              rcases hOppXY with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr ⟨h1, h2⟩
              · exact Or.inl ⟨h1, h2⟩
            · exact absurd (hXV.trans hYV.symm) hXY_ne
      have hW_sub : W ⊆ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) := Set.inter_subset_left
      obtain ⟨hne12, hne23, hne13⟩ := hDistVerts t₁ hD₁
      have hW_cases : W = ∅ ∨ (∃ U ∈ W, W = {U}) ∨
          (∃ U ∈ W, ∃ V ∈ W, U ≠ V ∧ W = {U, V}) := by
        by_cases h1 : t₁.1 ∈ W <;> by_cases h2 : t₁.2.1 ∈ W <;> by_cases h3 : t₁.2.2 ∈ W
        · exfalso
          apply hNotAllVerts
          intro v hv
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl <;> assumption
        · refine Or.inr (Or.inr ⟨t₁.1, h1, t₁.2.1, h2, hne12, ?_⟩)
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨fun hz => ?_, fun hz => by rcases hz with rfl | rfl <;> assumption⟩
          rcases hW_sub hz with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hz h3
        · refine Or.inr (Or.inr ⟨t₁.1, h1, t₁.2.2, h3, hne13, ?_⟩)
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨fun hz => ?_, fun hz => by rcases hz with rfl | rfl <;> assumption⟩
          rcases hW_sub hz with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hz h2
          · exact Or.inr rfl
        · refine Or.inr (Or.inl ⟨t₁.1, h1, ?_⟩)
          ext z; simp only [Set.mem_singleton_iff]
          refine ⟨fun hz => ?_, fun hz => hz ▸ h1⟩
          rcases hW_sub hz with rfl | rfl | rfl
          · rfl
          · exact absurd hz h2
          · exact absurd hz h3
        · refine Or.inr (Or.inr ⟨t₁.2.1, h2, t₁.2.2, h3, hne23, ?_⟩)
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨fun hz => ?_, fun hz => by rcases hz with rfl | rfl <;> assumption⟩
          rcases hW_sub hz with rfl | rfl | rfl
          · exact absurd hz h1
          · exact Or.inl rfl
          · exact Or.inr rfl
        · refine Or.inr (Or.inl ⟨t₁.2.1, h2, ?_⟩)
          ext z; simp only [Set.mem_singleton_iff]
          refine ⟨fun hz => ?_, fun hz => hz ▸ h2⟩
          rcases hW_sub hz with rfl | rfl | rfl
          · exact absurd hz h1
          · rfl
          · exact absurd hz h3
        · refine Or.inr (Or.inl ⟨t₁.2.2, h3, ?_⟩)
          ext z; simp only [Set.mem_singleton_iff]
          refine ⟨fun hz => ?_, fun hz => hz ▸ h3⟩
          rcases hW_sub hz with rfl | rfl | rfl
          · exact absurd hz h1
          · exact absurd hz h2
          · rfl
        · left
          ext z; simp only [Set.mem_empty_iff_false, iff_false]
          intro hz
          rcases hW_sub hz with rfl | rfl | rfl
          · exact h1 hz
          · exact h2 hz
          · exact h3 hz
      rcases hW_cases with hW_empty | ⟨U, hUW, hW_one⟩ | ⟨U, hUW, V, hVW, hUV, hW_two⟩
      · rw [hW_empty, convexHull_empty] at hxW
        exact False.elim hxW
      · rw [hW_one, convexHull_singleton] at hxW
        subst hxW
        have hxV1 : x ∈ surfTriVerts s₁ := hExtremeVert t₁ s₁ x hD₁ hDs₁ hSub₁ hUW.1 hxs₁
        have hxV2 : x ∈ surfTriVerts s₂ := hExtremeVert t₂ s₂ x hD₂ hDs₂ hSub₂ hUW.2 hxs₂
        exact subset_convexHull ℝ _ ⟨hxV1, hxV2⟩
      · rw [hW_two, convexHull_pair] at hxW
        obtain ⟨hTr₁, hCl₁⟩ := hExtremeEdge t₁ s₁ U V hD₁ hDs₁ hSub₁ hUV hUW.1 hVW.1 hOrig₁
        obtain ⟨hTr₂, hCl₂⟩ := hExtremeEdge t₂ s₂ U V hD₂ hDs₂ hSub₂ hUV hUW.2 hVW.2 hOrig₂
        let S₁ := surfTriVerts s₁ ∩ segment ℝ U V
        let S₂ := surfTriVerts s₂ ∩ segment ℝ U V
        have hxS₁ : x ∈ convexHull ℝ S₁ := hTr₁ x ⟨hxs₁, hxW⟩
        have hxS₂ : x ∈ convexHull ℝ S₂ := hTr₂ x ⟨hxs₂, hxW⟩
        by_cases hOppUV : (cbdt_planeEval n c U < 0 ∧ 0 < cbdt_planeEval n c V) ∨
            (cbdt_planeEval n c V < 0 ∧ 0 < cbdt_planeEval n c U)
        · obtain ⟨θ, hθ0, hθ1, hP_eq, _⟩ := hEdgeCutProps n c U V hOppUV
          have h1θ0 : 0 < 1 - θ := by linarith
          let P := cbdt_edgeCutPt n c U V
          have hVU_ne : V - U ≠ 0 := sub_ne_zero.mpr (Ne.symm hUV)
          have hUP_ne : U ≠ P := by
            intro hEq
            have h0 : θ • (V - U) = 0 := by
              ext i
              have hi := congr_arg (fun z : R3 => z i) hP_eq
              change P i = (1 - θ) * U i + θ * V i at hi
              have hiU := congr_arg (fun z : R3 => z i) hEq
              change θ * (V i - U i) = 0
              linarith
            rcases smul_eq_zero.mp h0 with hθz | hvz
            · linarith
            · exact hVU_ne hvz
          have hPV_ne : P ≠ V := by
            intro hEq
            have h0 : (1 - θ) • (V - U) = 0 := by
              ext i
              have hi := congr_arg (fun z : R3 => z i) hP_eq
              change P i = (1 - θ) * U i + θ * V i at hi
              have hiV := congr_arg (fun z : R3 => z i) hEq
              change (1 - θ) * (V i - U i) = 0
              linarith
            rcases smul_eq_zero.mp h0 with h1θz | hvz
            · linarith
            · exact hVU_ne hvz
          have hHalfSubset : ∀ (s : R3 × R3 × R3) (S : Set R3),
              ((∀ z ∈ surfTriHull s, inner ℝ n z ≤ c) ∨
               (∀ z ∈ surfTriHull s, c ≤ inner ℝ n z)) →
              S ⊆ surfTriVerts s →
              (∀ w ∈ S, w ∈ ({U, V} : Set R3) ∨
                (((cbdt_planeEval n c U < 0 ∧ 0 < cbdt_planeEval n c V) ∨
                  (cbdt_planeEval n c V < 0 ∧ 0 < cbdt_planeEval n c U)) ∧ w = P)) →
              S ⊆ ({U, P} : Set R3) ∨ S ⊆ ({P, V} : Set R3) := by
            intro s S hSign hS_verts hS_cl
            have hNotBoth : ¬ (U ∈ S ∧ V ∈ S) := by
              rintro ⟨hUS, hVS⟩
              have hUh : U ∈ surfTriHull s := subset_convexHull ℝ _ (hS_verts hUS)
              have hVh : V ∈ surfTriHull s := subset_convexHull ℝ _ (hS_verts hVS)
              rcases hSign with hLe | hGe
              · have hu := hLe U hUh
                have hv := hLe V hVh
                rcases hOppUV with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
                  (dsimp [cbdt_planeEval] at h2; linarith)
              · have hu := hGe U hUh
                have hv := hGe V hVh
                rcases hOppUV with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                  (dsimp [cbdt_planeEval] at h1; linarith)
            by_cases hUS : U ∈ S
            · left
              intro w hw
              rcases hS_cl w hw with (rfl | rfl) | ⟨_, rfl⟩
              · simp
              · exfalso; exact hNotBoth ⟨hUS, hw⟩
              · simp
            · right
              intro w hw
              rcases hS_cl w hw with (rfl | rfl) | ⟨_, rfl⟩
              · exact absurd hw hUS
              · simp
              · simp
          have hSplitCross : ∀ (A B : Set R3) (z : R3),
              A ⊆ ({U, P} : Set R3) → B ⊆ ({P, V} : Set R3) →
              z ∈ convexHull ℝ A → z ∈ convexHull ℝ B →
              z ∈ convexHull ℝ (A ∩ B) := by
            intro A B z hA hB hzA hzB
            have hzUP : z ∈ segment ℝ U P := by
              rw [← convexHull_pair]; exact convexHull_mono hA hzA
            have hzPV : z ∈ segment ℝ P V := by
              rw [← convexHull_pair]; exact convexHull_mono hB hzB
            rcases hzUP with ⟨a₁, b₁, ha₁, hb₁, hab₁, hEq₁⟩
            rcases hzPV with ⟨a₂, b₂, ha₂, hb₂, hab₂, hEq₂⟩
            have hDiff0 : (θ * a₁ + b₂ * (1 - θ)) • (V - U) = 0 := by
              ext i
              have hi₁ := congr_arg (fun w : R3 => w i) hEq₁
              have hi₂ := congr_arg (fun w : R3 => w i) hEq₂
              have hiP := congr_arg (fun w : R3 => w i) hP_eq
              change a₁ * U i + b₁ * P i = z i at hi₁
              change a₂ * P i + b₂ * V i = z i at hi₂
              change P i = (1 - θ) * U i + θ * V i at hiP
              change (θ * a₁ + b₂ * (1 - θ)) * (V i - U i) = 0
              have ha1_eq : b₁ = 1 - a₁ := by linarith
              have ha2_eq : a₂ = 1 - b₂ := by linarith
              rw [hiP, ha1_eq] at hi₁
              rw [hiP, ha2_eq] at hi₂
              linarith
            have hScalar0 : θ * a₁ + b₂ * (1 - θ) = 0 :=
              (smul_eq_zero.mp hDiff0).resolve_right hVU_ne
            have ha₁0 : a₁ = 0 := by nlinarith
            have hb₁1 : b₁ = 1 := by linarith
            have hzP : z = P := by
              rw [← hEq₁, ha₁0, hb₁1, zero_smul, one_smul, zero_add]
            subst hzP
            have hPA : P ∈ A := by
              by_contra hnotP
              have hA_U : A ⊆ ({U} : Set R3) := fun w hw =>
                (hA hw).resolve_right (fun h => hnotP (h ▸ hw))
              have hPU : P ∈ convexHull ℝ ({U} : Set R3) := convexHull_mono hA_U hzA
              rw [convexHull_singleton] at hPU
              exact hUP_ne hPU.symm
            have hPB : P ∈ B := by
              by_contra hnotP
              have hB_V : B ⊆ ({V} : Set R3) := fun w hw =>
                (hB hw).resolve_left (fun h => hnotP (h ▸ hw))
              have hPV : P ∈ convexHull ℝ ({V} : Set R3) := convexHull_mono hB_V hzB
              rw [convexHull_singleton] at hPV
              exact hPV_ne hPV
            exact subset_convexHull ℝ _ ⟨hPA, hPB⟩
          have hSubS₁ := hHalfSubset s₁ S₁ hSign₁ Set.inter_subset_left hCl₁
          have hSubS₂ := hHalfSubset s₂ S₂ hSign₂ Set.inter_subset_left hCl₂
          have hxInterS : x ∈ convexHull ℝ (S₁ ∩ S₂) := by
            rcases hSubS₁ with h1L | h1R <;> rcases hSubS₂ with h2L | h2R
            · rw [← hTwoPtHullInter U P S₁ S₂ hUP_ne h1L h2L]
              exact ⟨hxS₁, hxS₂⟩
            · exact hSplitCross S₁ S₂ x h1L h2R hxS₁ hxS₂
            · rw [Set.inter_comm]
              exact hSplitCross S₂ S₁ x h2L h1R hxS₂ hxS₁
            · rw [← hTwoPtHullInter P V S₁ S₂ hPV_ne h1R h2R]
              exact ⟨hxS₁, hxS₂⟩
          refine convexHull_mono ?_ hxInterS
          intro v hv
          exact ⟨hv.1.1, hv.2.1⟩
        · have hS₁_UV : S₁ ⊆ ({U, V} : Set R3) := fun w hw =>
            (hCl₁ w hw).resolve_right (fun h => hOppUV h.1)
          have hS₂_UV : S₂ ⊆ ({U, V} : Set R3) := fun w hw =>
            (hCl₂ w hw).resolve_right (fun h => hOppUV h.1)
          have hxInterS : x ∈ convexHull ℝ (S₁ ∩ S₂) := by
            rw [← hTwoPtHullInter U V S₁ S₂ hUV hS₁_UV hS₂_UV]
            exact ⟨hxS₁, hxS₂⟩
          refine convexHull_mono ?_ hxInterS
          intro v hv
          exact ⟨hv.1.1, hv.2.1⟩
    · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right)

  
  have hInd : ∀ (planes : List (R3 × ℝ)),
      ∃ tris : List (R3 × R3 × R3),
        IsConformingTriList tris ∧
        surfCarrier tris = plCubeBdry 1 ∧
        (∀ d ∈ tris, cbdt_det d ≠ 0) ∧
        (∀ d ∈ tris, ∃ k : Fin 3, ∃ σ : ℝ,
          (σ = 1 ∨ σ = -1) ∧ ∀ v ∈ surfTriVerts d, v ∈ closedCube3 1 ∧ v k = σ) ∧
        (∀ d ∈ tris, ∀ p ∈ planes,
          (∀ x ∈ surfTriHull d, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ surfTriHull d, p.2 ≤ inner ℝ p.1 x)) := by
    intro planes
    induction planes with
    | nil =>
      refine ⟨cbdt_baseTris, hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2, ?_⟩
      intro _ _ p hp
      exact False.elim (List.not_mem_nil hp)
    | cons p₀ rest ih =>
      rcases ih with ⟨K, hConfK, hCarrierK, hDetK, hFacesK, hSignK⟩
      let K' : List (R3 × R3 × R3) := K.flatMap (cbdt_cutSingleTri p₀.1 p₀.2)
      have hSubHull : ∀ t ∈ K, ∀ s ∈ cbdt_cutSingleTri p₀.1 p₀.2 t,
          surfTriHull s ⊆ surfTriHull t := by
        intro t ht s hs x hx
        rw [← (hCutSingle p₀.1 p₀.2 t (hDetK t ht)).2.2.1]
        exact Set.mem_biUnion hs hx
      have hK'_ne : K' ≠ [] := by
        cases hK : K with
        | nil => exact absurd hK hConfK.1
        | cons t₀ restK =>
          have ht₀ : t₀ ∈ K := hK ▸ List.mem_cons_self
          have hL_ne := (hCutSingle p₀.1 p₀.2 t₀ (hDetK t₀ ht₀)).1
          cases hL : cbdt_cutSingleTri p₀.1 p₀.2 t₀ with
          | nil => exact absurd hL hL_ne
          | cons s₀ _ =>
            intro hNil
            have hs₀ : s₀ ∈ K' := List.mem_flatMap.mpr ⟨t₀, ht₀, hL ▸ List.mem_cons_self⟩
            rw [hNil] at hs₀
            exact List.not_mem_nil hs₀
      have hK'_det_col : ∀ s ∈ K', cbdt_det s ≠ 0 ∧ ¬ Collinear ℝ (surfTriVerts s) := by
        intro s hs
        rcases List.mem_flatMap.mp hs with ⟨t, ht, hst⟩
        exact (hCutSingle p₀.1 p₀.2 t (hDetK t ht)).2.1 s hst
      have hK'_pw : List.Pairwise (fun s₁ s₂ => Disjoint (surfTriOpen s₁) (surfTriOpen s₂)) K' := by
        rw [List.pairwise_flatMap]
        refine ⟨?_, ?_⟩
        · intro t ht
          exact (hCutSingle p₀.1 p₀.2 t (hDetK t ht)).2.2.2.2.1
        · rw [List.pairwise_iff_getElem]
          intro i j hi hj hij s₁ hs₁ s₂ hs₂
          have hDisjT : Disjoint (surfTriOpen K[i]) (surfTriOpen K[j]) :=
            (List.pairwise_iff_getElem.mp hConfK.2.2.1) i j hi hj hij
          have hti : K[i] ∈ K := List.getElem_mem hi
          have htj : K[j] ∈ K := List.getElem_mem hj
          exact hDisjT.mono
            ((hCutSingle p₀.1 p₀.2 K[i] (hDetK K[i] hti)).2.2.2.1 s₁ hs₁)
            ((hCutSingle p₀.1 p₀.2 K[j] (hDetK K[j] htj)).2.2.2.1 s₂ hs₂)
      have hK'_inter : ∀ s₁ ∈ K', ∀ s₂ ∈ K',
          surfTriHull s₁ ∩ surfTriHull s₂ = convexHull ℝ (surfTriVerts s₁ ∩ surfTriVerts s₂) := by
        intro s₁ hs₁' s₂ hs₂'
        rcases List.mem_flatMap.mp hs₁' with ⟨t₁, ht₁, hs₁⟩
        rcases List.mem_flatMap.mp hs₂' with ⟨t₂, ht₂, hs₂⟩
        by_cases hEq : t₁ = t₂
        · subst hEq
          exact (hCutSingle p₀.1 p₀.2 t₁ (hDetK t₁ ht₁)).2.2.2.2.2.1 s₁ hs₁ s₂ hs₂
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht₁
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht₂
          have hij : i ≠ j := fun h => hEq (by subst h; rfl)
          have hDisjT : Disjoint (surfTriOpen K[i]) (surfTriOpen K[j]) := by
            rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
            · exact (List.pairwise_iff_getElem.mp hConfK.2.2.1) i j hi hj hlt
            · exact ((List.pairwise_iff_getElem.mp hConfK.2.2.1) j i hj hi hgt).symm
          have hC1 := hCutSingle p₀.1 p₀.2 K[i] (hDetK K[i] ht₁)
          have hC2 := hCutSingle p₀.1 p₀.2 K[j] (hDetK K[j] ht₂)
          exact hInterConform p₀.1 p₀.2 K[i] K[j] s₁ s₂
            (hDetK K[i] ht₁) (hDetK K[j] ht₂)
            (hC1.2.1 s₁ hs₁).1 (hC2.2.1 s₂ hs₂).1
            hDisjT (hConfK.2.2.2 K[i] ht₁ K[j] ht₂)
            (hSubHull K[i] ht₁ s₁ hs₁) (hSubHull K[j] ht₂ s₂ hs₂)
            (hC1.2.2.2.2.2.2.1 s₁ hs₁) (hC2.2.2.2.2.2.2.1 s₂ hs₂)
            (hC1.2.2.2.2.2.2.2 s₁ hs₁) (hC2.2.2.2.2.2.2.2 s₂ hs₂)
      have hK'_carrier : surfCarrier K' = plCubeBdry 1 := by
        rw [← hCarrierK]
        ext x
        simp only [surfCarrier, K', Set.mem_iUnion, List.mem_flatMap]
        constructor
        · rintro ⟨s, ⟨t, ht, hst⟩, hxs⟩
          exact ⟨t, ht, hSubHull t ht s hst hxs⟩
        · rintro ⟨t, ht, hxt⟩
          rw [← (hCutSingle p₀.1 p₀.2 t (hDetK t ht)).2.2.1] at hxt
          simp only [surfCarrier, Set.mem_iUnion] at hxt
          rcases hxt with ⟨s, hst, hxs⟩
          exact ⟨s, ⟨t, ht, hst⟩, hxs⟩
      have hK'_faces : ∀ s ∈ K', ∃ k : Fin 3, ∃ σ : ℝ,
          (σ = 1 ∨ σ = -1) ∧ ∀ v ∈ surfTriVerts s, v ∈ closedCube3 1 ∧ v k = σ := by
        intro s hs'
        rcases List.mem_flatMap.mp hs' with ⟨t, ht, hst⟩
        obtain ⟨k, σ, hσ, hVt⟩ := hFacesK t ht
        refine ⟨k, σ, hσ, ?_⟩
        have hConvF : Convex ℝ {z : R3 | z ∈ closedCube3 1 ∧ z k = σ} := by
          intro z₁ ⟨hz₁c, hz₁k⟩ z₂ ⟨hz₂c, hz₂k⟩ a b ha hb hab
          refine ⟨?_, ?_⟩
          · intro idx
            change |a * z₁ idx + b * z₂ idx| ≤ 1
            calc |a * z₁ idx + b * z₂ idx|
                ≤ |a * z₁ idx| + |b * z₂ idx| := abs_add_le _ _
              _ = a * |z₁ idx| + b * |z₂ idx| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
              _ ≤ a * 1 + b * 1 :=
                  add_le_add (mul_le_mul_of_nonneg_left (hz₁c idx) ha)
                    (mul_le_mul_of_nonneg_left (hz₂c idx) hb)
              _ = 1 := by linarith
          · change a * z₁ k + b * z₂ k = σ
            rw [hz₁k, hz₂k]
            calc a * σ + b * σ = (a + b) * σ := by ring
              _ = 1 * σ := by rw [hab]
              _ = σ := one_mul σ
        have hSubT : surfTriHull t ⊆ {z : R3 | z ∈ closedCube3 1 ∧ z k = σ} :=
          convexHull_min hVt hConvF
        intro v hv
        exact hSubT (hSubHull t ht s hst (subset_convexHull ℝ _ hv))
      have hK'_sign : ∀ s ∈ K', ∀ p ∈ p₀ :: rest,
          (∀ x ∈ surfTriHull s, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ surfTriHull s, p.2 ≤ inner ℝ p.1 x) := by
        intro s hs' p hp
        rcases List.mem_flatMap.mp hs' with ⟨t, ht, hst⟩
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact (hCutSingle p.1 p.2 t (hDetK t ht)).2.2.2.2.2.2.1 s hst
        · rcases hSignK t ht p hrest with hLe | hGe
          · exact Or.inl (fun x hx => hLe x (hSubHull t ht s hst hx))
          · exact Or.inr (fun x hx => hGe x (hSubHull t ht s hst hx))
      exact ⟨K', ⟨hK'_ne, fun s hs => (hK'_det_col s hs).2, hK'_pw, hK'_inter⟩,
        hK'_carrier, fun s hs => (hK'_det_col s hs).1, hK'_faces, hK'_sign⟩
  intro planes
  obtain ⟨tris, hConf, hCarrier, _, hFaces, hSign⟩ := hInd planes
  exact ⟨tris, hConf, hCarrier, hFaces, hSign⟩


theorem pecs_two_regular_graph_cycle_walk : ∀ (N : ℕ) (E_c : Finset (Finset (Fin N))),
      let V_c : Finset (Fin N) := Finset.univ.filter (fun v => ∃ e ∈ E_c, v ∈ e)
      E_c.Nonempty →
      (∀ e ∈ E_c, e.card = 2) →
      (∀ u ∈ V_c, ∀ v ∈ V_c,
        Relation.ReflTransGen (fun a b => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) u v) →
      (∀ v ∈ V_c, (E_c.filter (fun e => v ∈ e)).card = 2) →
      ∃ cyc : List (Fin N),
        3 ≤ cyc.length ∧
        cyc.Nodup ∧
        (∀ v : Fin N, v ∈ cyc ↔ v ∈ V_c) ∧
        (∀ k : Fin cyc.length,
          ({cyc[k.val]'k.isLt,
            cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin N)) ∈ E_c) :=
by
  intro N E_c V_c hNonempty hCard2 hConn hDeg
  have hMemVc : ∀ {v : Fin N}, v ∈ V_c ↔ ∃ e ∈ E_c, v ∈ e := by
    intro v
    simp only [V_c, Finset.mem_filter, Finset.mem_univ, true_and]
  let Nhd : Fin N → Finset (Fin N) :=
    fun y => Finset.univ.filter (fun z : Fin N => z ≠ y ∧ ({y, z} : Finset (Fin N)) ∈ E_c)
  have hMemNhd : ∀ {y z : Fin N}, z ∈ Nhd y ↔ z ≠ y ∧ ({y, z} : Finset (Fin N)) ∈ E_c := by
    intro y z
    simp only [Nhd, Finset.mem_filter, Finset.mem_univ, true_and]
  have hPairInj : ∀ y : Fin N, Function.Injective (fun z : Fin N => ({y, z} : Finset (Fin N))) := by
    intro y z₁ z₂ hEq
    dsimp only at hEq
    by_cases hz₁ : z₁ = y
    · subst hz₁
      have hz₂_mem : z₂ ∈ ({z₁, z₂} : Finset (Fin N)) := by simp
      rw [← hEq] at hz₂_mem
      simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hz₂_mem
      exact hz₂_mem.symm
    · have hz₁_mem : z₁ ∈ ({y, z₁} : Finset (Fin N)) := by simp
      rw [hEq] at hz₁_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁_mem
      rcases hz₁_mem with rfl | rfl
      · exact absurd rfl hz₁
      · rfl
  have hNhdImage : ∀ y : Fin N,
      (Nhd y).image (fun z : Fin N => ({y, z} : Finset (Fin N))) = E_c.filter (fun e => y ∈ e) := by
    intro y
    ext e
    simp only [Finset.mem_image, hMemNhd, Finset.mem_filter]
    constructor
    · rintro ⟨z, ⟨_, hyz⟩, rfl⟩
      exact ⟨hyz, by simp⟩
    · rintro ⟨he, hye⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hCard2 e he)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hye
      rcases hye with rfl | rfl
      · exact ⟨b, ⟨hab.symm, he⟩, rfl⟩
      · refine ⟨a, ⟨hab, ?_⟩, Finset.pair_comm y a⟩
        rwa [Finset.pair_comm]
  have hNhdCard : ∀ y ∈ V_c, (Nhd y).card = 2 := by
    intro y hy
    calc (Nhd y).card
        = ((Nhd y).image (fun z : Fin N => ({y, z} : Finset (Fin N)))).card :=
          (Finset.card_image_of_injective (Nhd y) (hPairInj y)).symm
      _ = (E_c.filter (fun e => y ∈ e)).card := by rw [hNhdImage y]
      _ = 2 := hDeg y hy

  let DirE : Set (Fin N × Fin N) :=
    {p | p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin N)) ∈ E_c}
  let S : Fin N → Fin N → Finset (Fin N) := fun x y => (Nhd y).erase x
  let nextVert : Fin N → Fin N → Fin N :=
    fun x y => if h : (S x y).Nonempty then (S x y).min' h else y
  let step : Fin N × Fin N → Fin N × Fin N := fun p => (p.2, nextVert p.1 p.2)
  let rev : Fin N × Fin N → Fin N × Fin N := fun p => (p.2, p.1)

  have hRevRev : ∀ p : Fin N × Fin N, rev (rev p) = p := fun _ => Prod.ext rfl rfl
  have hStepProps : ∀ p ∈ DirE,
      step p ∈ DirE ∧
      (step p).2 ≠ p.1 ∧
      Nhd p.2 = {p.1, (step p).2} ∧
      step (rev (step p)) = rev p := by
    rintro ⟨x, y⟩ ⟨hxy_ne, hxy_mem⟩
    have hyx_mem : ({y, x} : Finset (Fin N)) ∈ E_c := by rwa [Finset.pair_comm]
    have hx_nhd : x ∈ Nhd y := hMemNhd.mpr ⟨hxy_ne, hyx_mem⟩
    have hy_Vc : y ∈ V_c := hMemVc.mpr ⟨{x, y}, hxy_mem, by simp⟩
    have hCard_y : (Nhd y).card = 2 := hNhdCard y hy_Vc
    have hCard_S : (S x y).card = 1 := by
      dsimp only [S]
      rw [Finset.card_erase_of_mem hx_nhd, hCard_y]
    have hS_ne : (S x y).Nonempty := Finset.card_pos.mp (by omega)
    let z : Fin N := nextVert x y
    have hz_eq : z = (S x y).min' hS_ne := by
      simp only [z, nextVert, hS_ne, ↓reduceDIte]
    have hz_mem_S : z ∈ S x y := by
      rw [hz_eq]
      exact Finset.min'_mem (S x y) hS_ne
    obtain ⟨hz_ne_x, hz_nhd⟩ := Finset.mem_erase.mp hz_mem_S
    obtain ⟨hz_ne_y, hyz_mem⟩ := hMemNhd.mp hz_nhd
    have hstep_mem : step (x, y) ∈ DirE := ⟨hz_ne_y.symm, hyz_mem⟩
    have hNhd_eq : Nhd y = {x, z} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hx_nhd
        · exact hz_nhd
      · rw [hCard_y, Finset.card_pair hz_ne_x.symm]
    have hSz_eq : S z y = {x} := by
      dsimp only [S]
      rw [hNhd_eq, Finset.pair_comm x z, Finset.erase_insert (by simp [hz_ne_x])]
    have hSz_ne : (S z y).Nonempty := by
      rw [hSz_eq]
      exact Finset.singleton_nonempty x
    have hnext_zy : nextVert z y = x := by
      have hm : nextVert z y ∈ S z y := by
        simp only [nextVert, hSz_ne, ↓reduceDIte]
        exact Finset.min'_mem _ hSz_ne
      rw [hSz_eq] at hm
      exact Finset.mem_singleton.mp hm
    have hConj : step (rev (step (x, y))) = rev (x, y) := by
      change (y, nextVert z y) = (y, x)
      rw [hnext_zy]
    exact ⟨hstep_mem, hz_ne_x, hNhd_eq, hConj⟩

  have hStepInv : ∀ p ∈ DirE, rev (step (rev (step p))) = p := by
    intro p hp
    rw [(hStepProps p hp).2.2.2, hRevRev]
  have hStepInj : ∀ {p₁ p₂ : Fin N × Fin N}, p₁ ∈ DirE → p₂ ∈ DirE → step p₁ = step p₂ → p₁ = p₂ := by
    intro p₁ p₂ hp₁ hp₂ hEq
    calc p₁ = rev (step (rev (step p₁))) := (hStepInv p₁ hp₁).symm
      _ = rev (step (rev (step p₂))) := by rw [hEq]
      _ = p₂ := hStepInv p₂ hp₂

  obtain ⟨e₀, he₀⟩ := hNonempty
  obtain ⟨v₀, v₁, hv₀₁, rfl⟩ := Finset.card_eq_two.mp (hCard2 e₀ he₀)
  let p₀ : Fin N × Fin N := (v₀, v₁)
  have hp₀_mem : p₀ ∈ DirE := ⟨hv₀₁, he₀⟩
  let P : ℕ → Fin N × Fin N := fun n => (step^[n]) p₀
  have hP_succ : ∀ n : ℕ, P (n + 1) = step (P n) := fun n =>
    Function.iterate_succ_apply' step n p₀
  have hP_mem : ∀ n : ℕ, P n ∈ DirE := by
    intro n
    induction n with
    | zero => exact hp₀_mem
    | succ n ih =>
        rw [hP_succ n]
        exact (hStepProps (P n) ih).1
  have hIterInj : ∀ (a : ℕ) {q₁ q₂ : Fin N × Fin N},
      q₁ ∈ DirE → q₂ ∈ DirE → (step^[a]) q₁ = (step^[a]) q₂ → q₁ = q₂ := by
    intro a
    induction a with
    | zero =>
        intro q₁ q₂ _ _ hEq
        exact hEq
    | succ a ih =>
        intro q₁ q₂ hq₁ hq₂ hEq
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at hEq
        have hstep_eq : step q₁ = step q₂ :=
          ih (hStepProps q₁ hq₁).1 (hStepProps q₂ hq₂).1 hEq
        exact hStepInj hq₁ hq₂ hstep_eq
  have hCancelOrbit : ∀ {a b : ℕ}, a ≤ b → P a = P b → P (b - a) = P 0 := by
    intro a b hab hEq
    have hb : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
    have hEq' : (step^[a]) (P 0) = (step^[a]) (P (b - a)) := by
      change P a = (step^[a]) ((step^[b - a]) p₀)
      rw [← Function.iterate_add_apply step a (b - a) p₀, ← hb]
      exact hEq
    exact (hIterInj a (hP_mem 0) (hP_mem (b - a)) hEq').symm

  have hNoRevDiff : ∀ (d : ℕ) (a : ℕ), P a ≠ rev (P (a + d)) := by
    intro d
    refine Nat.strongRecOn d fun d ih a hEq => ?_
    match d with
    | 0 =>
        have h1 : (P a).1 = (P a).2 := congrArg Prod.fst hEq
        exact (hP_mem a).1 h1
    | 1 =>
        rw [hP_succ a] at hEq
        have h1 : (P a).1 = (step (P a)).2 := congrArg Prod.fst hEq
        exact (hStepProps (P a) (hP_mem a)).2.1 h1.symm
    | d' + 2 =>
        have hIdx : a + (d' + 2) = (a + 1 + d') + 1 := by omega
        rw [hIdx, hP_succ (a + 1 + d')] at hEq
        have hStepEq : step (P a) = step (rev (step (P (a + 1 + d')))) := congrArg step hEq
        rw [← hP_succ a, (hStepProps (P (a + 1 + d')) (hP_mem (a + 1 + d'))).2.2.2] at hStepEq
        exact ih d' (by omega) (a + 1) hStepEq
  have hNoRev : ∀ a b : ℕ, P a ≠ rev (P b) := by
    intro a b hEq
    rcases le_or_gt a b with hab | hba
    · rw [← Nat.add_sub_of_le hab] at hEq
      exact hNoRevDiff (b - a) a hEq
    · have hEq' : P b = rev (P a) := by
        have h := congrArg rev hEq
        rw [hRevRev] at h
        exact h.symm
      rw [← Nat.add_sub_of_le (le_of_lt hba)] at hEq'
      exact hNoRevDiff (a - b) b hEq'

  have hex_pos : ∃ m : ℕ, 0 < m ∧ P m = P 0 := by
    obtain ⟨a, b, hab, hPab⟩ := Finite.exists_ne_map_eq_of_infinite P
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨b - a, by omega, hCancelOrbit (le_of_lt hlt) hPab⟩
    · exact ⟨a - b, by omega, hCancelOrbit (le_of_lt hgt) hPab.symm⟩
  let M : ℕ := Nat.find hex_pos
  have hM_spec : 0 < M ∧ P M = P 0 := Nat.find_spec hex_pos
  have hM_pos : 0 < M := hM_spec.1
  have hPM : P M = P 0 := hM_spec.2
  have hM_min : ∀ {m : ℕ}, m < M → 0 < m → P m ≠ P 0 := by
    intro m hm hm_pos hPm
    exact Nat.find_min hex_pos hm ⟨hm_pos, hPm⟩
  have hM_ne1 : M ≠ 1 := by
    intro h1
    have hP1 : P 1 = P 0 := h1 ▸ hPM
    rw [hP_succ 0] at hP1
    have hEq : p₀.2 = p₀.1 := congrArg Prod.fst hP1
    exact hp₀_mem.1 hEq.symm
  have hM_ne2 : M ≠ 2 := by
    intro h2
    have hP2 : P 2 = P 0 := h2 ▸ hPM
    rw [hP_succ 1, hP_succ 0] at hP2
    have hEq : (step p₀).2 = p₀.1 := congrArg Prod.fst hP2
    exact (hStepProps p₀ hp₀_mem).2.1 hEq
  have hM_ge3 : 3 ≤ M := by omega

  have hP_addM : ∀ n : ℕ, P (n + M) = P n := by
    intro n
    change (step^[n + M]) p₀ = (step^[n]) p₀
    rw [Function.iterate_add_apply, show (step^[M]) p₀ = p₀ from hPM]
  have hP_mulM : ∀ (q r : ℕ), P (r + M * q) = P r := by
    intro q
    induction q with
    | zero =>
        intro r
        simp
    | succ q ih =>
        intro r
        rw [Nat.mul_succ, ← Nat.add_assoc, hP_addM, ih]
  have hP_mod : ∀ n : ℕ, P (n % M) = P n := by
    intro n
    calc P (n % M) = P (n % M + M * (n / M)) := (hP_mulM (n / M) (n % M)).symm
      _ = P n := by rw [Nat.mod_add_div]

  let x : ℕ → Fin N := fun n => (P n).1
  have hP_pair : ∀ n : ℕ, P n = (x n, x (n + 1)) := by
    intro n
    refine Prod.ext rfl ?_
    change (P n).2 = (P (n + 1)).1
    rw [hP_succ n]
  have hx_addM : ∀ n : ℕ, x (n + M) = x n := fun n => congrArg Prod.fst (hP_addM n)
  have hx_mod : ∀ n : ℕ, x (n % M) = x n := fun n => congrArg Prod.fst (hP_mod n)
  have hNhd_x : ∀ i : ℕ, Nhd (x i) = {x (i + M - 1), x (i + 1)} := by
    intro i
    let i_prev : ℕ := i + M - 1
    have hi_succ : i_prev + 1 = i + M := by omega
    have hNhd_prev := (hStepProps (P i_prev) (hP_mem i_prev)).2.2.1
    have hp2 : (P i_prev).2 = x i := by
      rw [hP_pair i_prev, hi_succ]
      exact hx_addM i
    have hsp2 : (step (P i_prev)).2 = x (i + 1) := by
      rw [← hP_succ i_prev, hi_succ, hP_addM i, hP_pair i]
    rw [hp2, hsp2] at hNhd_prev
    exact hNhd_prev

  let cyc : List (Fin N) := (List.range M).map x
  have hLen : cyc.length = M := by
    dsimp only [cyc]
    rw [List.length_map, List.length_range]
  have hGet : ∀ (k : ℕ) (hk : k < cyc.length), cyc[k]'hk = x k := by
    intro k hk
    dsimp only [cyc]
    rw [List.getElem_map, List.getElem_range]

  have hx_inj_lt : ∀ {i j : ℕ}, i < j → j < M → x i ≠ x j := by
    intro i j hij hjM hEq
    obtain ⟨hxj_ne, hxj_mem⟩ := hP_mem j
    rw [hP_pair j] at hxj_ne hxj_mem
    dsimp only at hxj_ne hxj_mem
    rw [← hEq] at hxj_ne hxj_mem
    have hxj1_nhd : x (j + 1) ∈ Nhd (x i) := hMemNhd.mpr ⟨hxj_ne.symm, hxj_mem⟩
    rw [hNhd_x i, Finset.mem_insert, Finset.mem_singleton] at hxj1_nhd
    rcases hxj1_nhd with hprev | hnext
    · have hPj : P j = rev (P (i + M - 1)) := by
        rw [hP_pair j, hP_pair (i + M - 1), show i + M - 1 + 1 = i + M by omega,
          hx_addM i, ← hEq, hprev]
      exact hNoRev j (i + M - 1) hPj
    · have hPj : P i = P j := by
        rw [hP_pair i, hP_pair j, ← hEq, hnext]
      exact hM_min (show j - i < M by omega) (by omega) (hCancelOrbit (le_of_lt hij) hPj)

  have hNodup : cyc.Nodup := by
    dsimp only [cyc]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj hEq
    rw [List.mem_range] at hi hj
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd hEq (hx_inj_lt hij hj)
    · rfl
    · exact absurd hEq.symm (hx_inj_lt hji hi)

  have hMemCyc_of_x : ∀ n : ℕ, x n ∈ cyc := by
    intro n
    rw [← hx_mod n]
    dsimp only [cyc]
    exact List.mem_map.mpr ⟨n % M, List.mem_range.mpr (Nat.mod_lt n hM_pos), rfl⟩

  have hMemIff : ∀ v : Fin N, v ∈ cyc ↔ v ∈ V_c := by
    intro v
    constructor
    · intro hv
      dsimp only [cyc] at hv
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
      have hk_mem := (hP_mem k).2
      rw [hP_pair k] at hk_mem
      exact hMemVc.mpr ⟨{x k, x (k + 1)}, hk_mem, by simp⟩
    · intro hv
      have hx0_cyc : x 0 ∈ cyc := hMemCyc_of_x 0
      have hx0_Vc : x 0 ∈ V_c := by
        have h0_mem := (hP_mem 0).2
        rw [hP_pair 0] at h0_mem
        exact hMemVc.mpr ⟨{x 0, x 1}, h0_mem, by simp⟩
      have hStepCyc : ∀ {a b : Fin N}, a ∈ cyc → (∃ e ∈ E_c, a ∈ e ∧ b ∈ e) → b ∈ cyc := by
        rintro a b ha ⟨e, he, hae, hbe⟩
        by_cases hba : b = a
        · rwa [hba]
        · dsimp only [cyc] at ha
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
          have he_eq : ({x i, b} : Finset (Fin N)) = e := by
            apply Finset.eq_of_subset_of_card_le
            · intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact hae
              · exact hbe
            · rw [hCard2 e he, Finset.card_pair (Ne.symm hba)]
          have hb_nhd : b ∈ Nhd (x i) := hMemNhd.mpr ⟨hba, he_eq ▸ he⟩
          rw [hNhd_x i, Finset.mem_insert, Finset.mem_singleton] at hb_nhd
          rcases hb_nhd with rfl | rfl
          · exact hMemCyc_of_x (i + M - 1)
          · exact hMemCyc_of_x (i + 1)
      have hRTG := hConn (x 0) hx0_Vc v hv
      clear hv
      induction hRTG with
      | refl => exact hx0_cyc
      | tail _ hAdj ih => exact hStepCyc ih hAdj

  have hEdges : ∀ k : Fin cyc.length,
      ({cyc[k.val]'k.isLt,
        cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
          Finset (Fin N)) ∈ E_c := by
    intro k
    have hk1 : cyc[k.val]'k.isLt = x k.val := hGet k.val k.isLt
    have hmod : (k.val + 1) % cyc.length = (k.val + 1) % M := by
      let kv : ℕ := k.val
      change (kv + 1) % cyc.length = (kv + 1) % M
      rw [hLen]
    have hk2 : cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
        x (k.val + 1) := by
      rw [hGet ((k.val + 1) % cyc.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)),
        hmod, hx_mod (k.val + 1)]
    rw [hk1, hk2]
    have hPk := (hP_mem k.val).2
    rw [hP_pair k.val] at hPk
    exact hPk

  exact ⟨cyc, by rw [hLen]; exact hM_ge3, hNodup, hMemIff, hEdges⟩


theorem global_pl_comp_arrangement_and_hull_push : (∀ Φ₁ Φ₁_inv Φ₂ Φ₂_inv : R3 → R3,
      IsGlobalPLHomeoR3 Φ₁ Φ₁_inv →
      IsGlobalPLHomeoR3 Φ₂ Φ₂_inv →
      IsGlobalPLHomeoR3 (Φ₂ ∘ Φ₁) (Φ₁_inv ∘ Φ₂_inv)) ∧
    (∀ (R : ℝ), 0 < R → ∀ (planes : List (R3 × ℝ)),
      ∃ cells : List PolyCell3,
        IsPolyCellPartition (closedCube3 R) cells ∧
        ∀ H ∈ cells, ∀ p ∈ planes,
          (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x)) ∧
    (∀ (K : List (R3 × R3 × R3)) (Ψ Ψ_inv : R3 → R3),
      IsGlobalPLHomeoR3 Ψ Ψ_inv →
      ∃ polys : List (List R3),
        Ψ '' surfCarrier K = ⋃ P ∈ polys, convexHull ℝ {v : R3 | v ∈ P}) :=
by
  classical
  have hContInner : ∀ n : R3, Continuous (fun x : R3 => inner ℝ n x) :=
    fun n => (continuous_const (y := n)).inner continuous_id
  have hCellClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons q qs ih =>
      have hEq : polyCellSet (q :: qs) = {x : R3 | inner ℝ q.1 x ≤ q.2} ∩ polyCellSet qs := by
        ext x
        change (∀ r ∈ q :: qs, inner ℝ r.1 x ≤ r.2) ↔
          inner ℝ q.1 x ≤ q.2 ∧ (∀ r ∈ qs, inner ℝ r.1 x ≤ r.2)
        simp
      rw [hEq]
      exact (isClosed_le (hContInner q.1) continuous_const).inter ih
  have hCellConvex : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab q hq
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hqx : inner ℝ q.1 x ≤ q.2 := hx q hq
    have hqy : inner ℝ q.1 y ≤ q.2 := hy q hq
    calc a * inner ℝ q.1 x + b * inner ℝ q.1 y
        ≤ a * q.2 + b * q.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hqx ha) (mul_le_mul_of_nonneg_left hqy hb)
      _ = (a + b) * q.2 := by ring
      _ = q.2 := by rw [hab, one_mul]
  have hCellAppend : ∀ H₁ H₂ : PolyCell3,
      polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
    intro H₁ H₂
    ext x
    change (∀ q ∈ H₁ ++ H₂, inner ℝ q.1 x ≤ q.2) ↔
      (∀ q ∈ H₁, inner ℝ q.1 x ≤ q.2) ∧ (∀ q ∈ H₂, inner ℝ q.1 x ≤ q.2)
    simp only [List.mem_append]
    exact ⟨fun h => ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩,
      fun ⟨h1, h2⟩ q hq => hq.elim (h1 q) (h2 q)⟩
  have hHalfSpaceInt : ∀ (n : R3) (c : ℝ), n ≠ 0 →
      interior {x : R3 | inner ℝ n x ≤ c} = {x : R3 | inner ℝ n x < c} := by
    intro n c hn
    apply Set.Subset.antisymm
    · intro x hx
      have hx_mem : x ∈ {z : R3 | inner ℝ n z ≤ c} := interior_subset hx
      have hx_le : inner ℝ n x ≤ c := hx_mem
      change inner ℝ n x < c
      by_contra hnot_lt
      have hge : c ≤ inner ℝ n x := not_lt.mp hnot_lt
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
      have hn_ne : ‖n‖ ≠ 0 := ne_of_gt hn_pos
      let t : ℝ := (ε / 2) * ‖n‖⁻¹
      have ht_pos : 0 < t := mul_pos (by linarith) (inv_pos.mpr hn_pos)
      have ht_mul : t * ‖n‖ = ε / 2 := by
        dsimp only [t]
        rw [mul_assoc, inv_mul_cancel₀ hn_ne, mul_one]
      let y : R3 := x + t • n
      have hy_ball : y ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y - x = t • n := add_sub_cancel_left x (t • n)
        rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos), ht_mul]
        linarith
      have hy_mem : y ∈ {z : R3 | inner ℝ n z ≤ c} := interior_subset (hBall hy_ball)
      have hy_le : inner ℝ n y ≤ c := hy_mem
      have hy_inner : inner ℝ n y = inner ℝ n x + (ε / 2) * ‖n‖ := by
        dsimp only [y]
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have ht_sq : t * ‖n‖ ^ 2 = (ε / 2) * ‖n‖ := by
          calc t * ‖n‖ ^ 2 = (t * ‖n‖) * ‖n‖ := by ring
            _ = (ε / 2) * ‖n‖ := by rw [ht_mul]
        rw [ht_sq]
      have hpos_term : 0 < (ε / 2) * ‖n‖ := mul_pos (by linarith) hn_pos
      linarith
    · exact interior_maximal
        (fun z (hz : inner ℝ n z < c) => show z ∈ {x : R3 | inner ℝ n x ≤ c} from le_of_lt hz)
        (isOpen_lt (hContInner n) continuous_const)
  have hInnerMkR3 : ∀ (a b c : ℝ) (d : R3),
      inner ℝ (BraidClosure.mkR3 a b c) d = a * d 0 + b * d 1 + c * d 2 := by
    intro a b c d
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  have hOpenCubeR : ∀ R : ℝ, IsOpen (openCube3 R) := by
    intro R
    have hEq : openCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| < R} := by
      ext x
      simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).abs continuous_const
  have hClosedCubeR : ∀ R : ℝ, IsClosed (closedCube3 R) := by
    intro R
    have hEq : closedCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| ≤ R} := by
      ext x
      simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i =>
      isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).abs continuous_const
  have hConvCubeR : ∀ R : ℝ, Convex ℝ (closedCube3 R) := by
    intro R x hx y hy a b ha hb hab i
    have hcoord : (a • x + b • y) i = a * x i + b * y i := rfl
    rw [hcoord]
    calc |a * x i + b * y i|
        ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * R + b * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
      _ = (a + b) * R := by ring
      _ = R := by rw [hab, one_mul]
  have hZeroOpenCube : ∀ R : ℝ, 0 < R → (0 : R3) ∈ openCube3 R := by
    intro R hR i
    simpa using hR
  have hOpenSubClosedCube : ∀ R : ℝ, openCube3 R ⊆ closedCube3 R :=
    fun _ _ hx i => le_of_lt (hx i)
  have hCompactCubeR : ∀ R : ℝ, 0 < R → IsCompact (closedCube3 R) := by
    intro R hR
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * R))
      (hClosedCubeR R) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ R ^ 2 := by
      intro i
      have hi : |x i| ≤ R := hx i
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hnorm_nn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hUnionClosed : ∀ L : List PolyCell3,
      IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x
        simp
      rw [hEq]
      exact isClosed_empty
    | cons H Hs ih =>
      have hEq : {x : R3 | ∃ H' ∈ H :: Hs, x ∈ polyCellSet H'} =
          polyCellSet H ∪ {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'} := by
        ext x
        simp only [List.mem_cons]
        change (∃ H', (H' = H ∨ H' ∈ Hs) ∧ x ∈ polyCellSet H') ↔
          x ∈ polyCellSet H ∨ ∃ H' ∈ Hs, x ∈ polyCellSet H'
        constructor
        · rintro ⟨H', rfl | hHs, hx⟩
          · exact Or.inl hx
          · exact Or.inr ⟨H', hHs, hx⟩
        · rintro (hx | ⟨H', hHs, hx⟩)
          · exact ⟨H, Or.inl rfl, hx⟩
          · exact ⟨H', Or.inr hHs, hx⟩
      rw [hEq]
      exact (hCellClosed H).union ih
  have hZeroUnionInt : ∀ L : List PolyCell3,
      (∀ H ∈ L, ¬ (interior (polyCellSet H)).Nonempty) →
      interior {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = ∅ := by
    intro L
    induction L with
    | nil =>
      intro _
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x
        simp
      rw [hEq]
      exact interior_empty
    | cons H Hs ih =>
      intro hEmpty
      have hH_empty : ¬ (interior (polyCellSet H)).Nonempty :=
        hEmpty H List.mem_cons_self
      have hHs_int : interior {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'} = ∅ :=
        ih (fun H' hH' => hEmpty H' (List.mem_cons_of_mem _ hH'))
      have hEq : {x : R3 | ∃ H' ∈ H :: Hs, x ∈ polyCellSet H'} =
          polyCellSet H ∪ {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'} := by
        ext x
        simp only [List.mem_cons]
        change (∃ H', (H' = H ∨ H' ∈ Hs) ∧ x ∈ polyCellSet H') ↔
          x ∈ polyCellSet H ∨ ∃ H' ∈ Hs, x ∈ polyCellSet H'
        constructor
        · rintro ⟨H', rfl | hHs, hx⟩
          · exact Or.inl hx
          · exact Or.inr ⟨H', hHs, hx⟩
        · rintro (hx | ⟨H', hHs, hx⟩)
          · exact ⟨H, Or.inl rfl, hx⟩
          · exact ⟨H', Or.inr hHs, hx⟩
      rw [hEq]
      let A : Set R3 := polyCellSet H
      let B : Set R3 := {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'}
      change interior (A ∪ B) = ∅
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hxV
      let V : Set R3 := interior (A ∪ B)
      by_cases hVA : V ⊆ A
      · exact hH_empty ⟨x, interior_maximal hVA isOpen_interior hxV⟩
      · obtain ⟨z, hzV, hz_notA⟩ := Set.not_subset.mp hVA
        let W : Set R3 := V \ A
        have hOpenW : IsOpen W := isOpen_interior.sdiff (hCellClosed H)
        have hWB : W ⊆ B := by
          intro w ⟨hwV, hw_notA⟩
          have hwAB : w ∈ A ∪ B := interior_subset hwV
          rcases hwAB with hwA | hwB
          · exact False.elim (hw_notA hwA)
          · exact hwB
        have hzIntB : z ∈ interior B := interior_maximal hWB hOpenW ⟨hzV, hz_notA⟩
        change z ∈ interior {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'} at hzIntB
        rw [hHs_int] at hzIntB
        exact hzIntB
  have hFilterCubePartition : ∀ (R : ℝ) (rawCells : List PolyCell3),
      0 < R →
      rawCells.Pairwise
        (fun A B => Disjoint (interior (polyCellSet A)) (interior (polyCellSet B))) →
      closedCube3 R = {x : R3 | ∃ H ∈ rawCells, x ∈ polyCellSet H} →
      IsPolyCellPartition (closedCube3 R)
        (rawCells.filter (fun H => decide (interior (polyCellSet H)).Nonempty)) := by
    intro R rawCells hR hRawPW hRawUnion
    let keep : PolyCell3 → Bool := fun H => decide (interior (polyCellSet H)).Nonempty
    let cells : List PolyCell3 := rawCells.filter keep
    have hCellsPW : cells.Pairwise
        (fun A B => Disjoint (interior (polyCellSet A)) (interior (polyCellSet B))) :=
      hRawPW.filter keep
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      have hdec := (List.mem_filter.mp hH).2
      simpa using hdec
    · intro i j hij
      change Disjoint (interior (polyCellSet (cells[i.val]'i.isLt)))
        (interior (polyCellSet (cells[j.val]'j.isLt)))
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hCellsPW i.val j.val i.isLt j.isLt hlt
      · exact (List.pairwise_iff_getElem.mp hCellsPW j.val i.val j.isLt i.isLt hgt).symm
    · let zeroCells : List PolyCell3 := rawCells.filter (fun H => !keep H)
      let U_pos : Set R3 := {x : R3 | ∃ H ∈ cells, x ∈ polyCellSet H}
      let U_zero : Set R3 := {x : R3 | ∃ H ∈ zeroCells, x ∈ polyCellSet H}
      have hPosSub : U_pos ⊆ closedCube3 R := by
        rintro x ⟨H, hH, hx⟩
        rw [hRawUnion]
        exact ⟨H, (List.mem_filter.mp hH).1, hx⟩
      have hSplitCubeSet : closedCube3 R ⊆ U_pos ∪ U_zero := by
        intro x hx
        rw [hRawUnion] at hx
        rcases hx with ⟨H, hH, hxH⟩
        cases hk : keep H
        · exact Or.inr ⟨H, List.mem_filter.mpr ⟨hH, by simp [hk]⟩, hxH⟩
        · exact Or.inl ⟨H, List.mem_filter.mpr ⟨hH, hk⟩, hxH⟩
      have hZeroInt : interior U_zero = ∅ := by
        apply hZeroUnionInt
        intro H hH hne
        have hk := (List.mem_filter.mp hH).2
        have htrue : keep H = true := by dsimp only [keep]; simp [hne]
        rw [htrue] at hk
        contradiction
      have hIntCubeSub : interior (closedCube3 R) ⊆ U_pos := by
        intro z hz
        by_contra hz_not_pos
        let W : Set R3 := interior (closedCube3 R) \ U_pos
        have hOpenW : IsOpen W := isOpen_interior.sdiff (hUnionClosed cells)
        have hWSub : W ⊆ U_zero := by
          intro w ⟨hw_int, hw_not_pos⟩
          rcases hSplitCubeSet (interior_subset hw_int) with hw_pos | hw_zero
          · exact False.elim (hw_not_pos hw_pos)
          · exact hw_zero
        have hz_zero : z ∈ interior U_zero :=
          interior_maximal hWSub hOpenW ⟨hz, hz_not_pos⟩
        rw [hZeroInt] at hz_zero
        exact hz_zero
      have hIntCubeNe : (interior (closedCube3 R)).Nonempty :=
        ⟨0, interior_maximal (hOpenSubClosedCube R) (hOpenCubeR R) (hZeroOpenCube R hR)⟩
      have hClosCube : closure (interior (closedCube3 R)) = closedCube3 R := by
        rw [(hConvCubeR R).closure_interior_eq_closure_of_nonempty_interior hIntCubeNe,
          (hClosedCubeR R).closure_eq]
      have hCubeSubPos : closedCube3 R ⊆ U_pos := by
        rw [← hClosCube]
        exact closure_minimal hIntCubeSub (hUnionClosed cells)
      exact Set.Subset.antisymm hCubeSubPos hPosSub
  have hPairListPW : ∀ {α β : Type} (L : List α) (M : List β),
      L.Pairwise (· ≠ ·) →
      M.Pairwise (· ≠ ·) →
      (L.flatMap (fun i => M.map (fun j => (i, j)))).Pairwise (· ≠ ·) := by
    intro α β L M hL hM
    induction L with
    | nil => exact List.Pairwise.nil
    | cons a as ih =>
      rcases List.pairwise_cons.mp hL with ⟨ha, has⟩
      change (M.map (fun j => (a, j)) ++ as.flatMap (fun i => M.map (fun j => (i, j)))).Pairwise
        (· ≠ ·)
      rw [List.pairwise_append]
      refine ⟨?_, ih has, ?_⟩
      · rw [List.pairwise_map]
        exact hM.imp (fun hne heq => hne (Prod.mk.inj heq).2)
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases List.mem_map.mp hp₁ with ⟨j₁, _, rfl⟩
        rcases List.mem_flatMap.mp hp₂ with ⟨a', ha', hp₂'⟩
        rcases List.mem_map.mp hp₂' with ⟨j₂, _, rfl⟩
        exact ha a' ha' (Prod.mk.inj heq).1
  have hCubeComp : ∀ (Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv : R3 → R3) (R : ℝ),
      0 < R →
      IsGlobalPLHomeoR3 Ψ₁ Ψ₁_inv →
      IsGlobalPLHomeoR3 Ψ₂ Ψ₂_inv →
      IsPiecewiseAffineMapOn (closedCube3 R) (Ψ₂ ∘ Ψ₁) := by
    intro Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv R hR hPL₁ hPL₂
    have hZeroInCube : (0 : R3) ∈ closedCube3 R :=
      hOpenSubClosedCube R (hZeroOpenCube R hR)
    have hCompImg : IsCompact (Ψ₁ '' closedCube3 R) :=
      (hCompactCubeR R hR).image hPL₁.1
    have hNeImg : (Ψ₁ '' closedCube3 R).Nonempty :=
      ⟨Ψ₁ 0, Set.mem_image_of_mem Ψ₁ hZeroInCube⟩
    obtain ⟨y_max, _, hy_max⟩ := hCompImg.exists_isMaxOn hNeImg continuous_norm.continuousOn
    have hy_max' : ∀ y ∈ Ψ₁ '' closedCube3 R, ‖y‖ ≤ ‖y_max‖ := isMaxOn_iff.mp hy_max
    let R' : ℝ := ‖y_max‖ + 1
    have hR' : 0 < R' := by
      dsimp only [R']
      linarith [norm_nonneg y_max]
    have hMaps : Set.MapsTo Ψ₁ (closedCube3 R) (closedCube3 R') := by
      intro x hx i
      have hnorm : ‖Ψ₁ x‖ ≤ ‖y_max‖ := hy_max' (Ψ₁ x) (Set.mem_image_of_mem Ψ₁ hx)
      have hcoord : |(Ψ₁ x) i| ≤ ‖Ψ₁ x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (Ψ₁ x) i
      dsimp only [R']
      linarith
    obtain ⟨_, cells₁, hPart₁, hAff₁⟩ := (hPL₁.2.2.2.2 R hR).1
    obtain ⟨_, cells₂, hPart₂, hAff₂⟩ := (hPL₂.2.2.2.2 R' hR').1
    let e₁ : R3 ≃ₜ R3 := {
      toFun := Ψ₁
      invFun := Ψ₁_inv
      left_inv := hPL₁.2.2.1
      right_inv := hPL₁.2.2.2.1
      continuous_toFun := hPL₁.1
      continuous_invFun := hPL₁.2.1
    }
    let A₁ : Fin cells₁.length → (R3 →ᵃ[ℝ] R3) :=
      fun i => Classical.choose (hAff₁ (cells₁[i.val]'i.isLt) (List.getElem_mem _))
    have hEq₁ : ∀ i : Fin cells₁.length,
        Set.EqOn Ψ₁ (A₁ i) (polyCellSet (cells₁[i.val]'i.isLt)) :=
      fun i => Classical.choose_spec (hAff₁ (cells₁[i.val]'i.isLt) (List.getElem_mem _))
    let A₂ : Fin cells₂.length → (R3 →ᵃ[ℝ] R3) :=
      fun j => Classical.choose (hAff₂ (cells₂[j.val]'j.isLt) (List.getElem_mem _))
    have hEq₂ : ∀ j : Fin cells₂.length,
        Set.EqOn Ψ₂ (A₂ j) (polyCellSet (cells₂[j.val]'j.isLt)) :=
      fun j => Classical.choose_spec (hAff₂ (cells₂[j.val]'j.isLt) (List.getElem_mem _))
    let pullbackCell : (R3 →ᵃ[ℝ] R3) → PolyCell3 → PolyCell3 :=
      fun B K => K.map (fun p => (LinearMap.adjoint B.linear p.1, p.2 - inner ℝ p.1 (B 0)))
    have hPullbackSet : ∀ (B : R3 →ᵃ[ℝ] R3) (K : PolyCell3),
        polyCellSet (pullbackCell B K) = B ⁻¹' polyCellSet K := by
      intro B K
      ext x
      have hBx : B x = B.linear x + B 0 := by simpa using B.map_vadd 0 x
      simp only [polyCellSet, pullbackCell, List.mem_map, Set.mem_preimage]
      change (∀ q, (∃ p ∈ K, (LinearMap.adjoint B.linear p.1, p.2 - inner ℝ p.1 (B 0)) = q) →
          inner ℝ q.1 x ≤ q.2) ↔
        (∀ p ∈ K, inner ℝ p.1 (B x) ≤ p.2)
      constructor
      · intro h p hp
        have h1 : inner ℝ (LinearMap.adjoint B.linear p.1) x ≤ p.2 - inner ℝ p.1 (B 0) :=
          h _ ⟨p, hp, rfl⟩
        rw [LinearMap.adjoint_inner_left] at h1
        rw [hBx, inner_add_right]
        linarith
      · rintro h _ ⟨p, hp, rfl⟩
        have h1 : inner ℝ p.1 (B x) ≤ p.2 := h p hp
        rw [hBx, inner_add_right] at h1
        rw [LinearMap.adjoint_inner_left]
        linarith
    let pairs : List (Fin cells₁.length × Fin cells₂.length) :=
      (List.finRange cells₁.length).flatMap (fun i =>
        (List.finRange cells₂.length).map (fun j => (i, j)))
    let rawCell : Fin cells₁.length × Fin cells₂.length → PolyCell3 :=
      fun p => (cells₁[p.1.val]'p.1.isLt) ++ pullbackCell (A₁ p.1) (cells₂[p.2.val]'p.2.isLt)
    have hRawSet : ∀ p : Fin cells₁.length × Fin cells₂.length,
        polyCellSet (rawCell p) =
          polyCellSet (cells₁[p.1.val]'p.1.isLt) ∩
            e₁ ⁻¹' polyCellSet (cells₂[p.2.val]'p.2.isLt) := by
      intro p
      dsimp only [rawCell]
      rw [hCellAppend, hPullbackSet]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hx₁, hxA⟩
        refine ⟨hx₁, ?_⟩
        change Ψ₁ x ∈ polyCellSet (cells₂[p.2.val]'p.2.isLt)
        rwa [hEq₁ p.1 hx₁]
      · rintro ⟨hx₁, hxe⟩
        refine ⟨hx₁, ?_⟩
        have hΨ : Ψ₁ x ∈ polyCellSet (cells₂[p.2.val]'p.2.isLt) := hxe
        rwa [hEq₁ p.1 hx₁] at hΨ
    have hPairsPW : pairs.Pairwise (· ≠ ·) :=
      hPairListPW (List.finRange cells₁.length) (List.finRange cells₂.length)
        (List.nodup_finRange cells₁.length) (List.nodup_finRange cells₂.length)
    have hRawPW : (pairs.map rawCell).Pairwise
        (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) := by
      rw [List.pairwise_map]
      refine hPairsPW.imp ?_
      intro p₁ p₂ hp_ne
      by_cases hi : p₁.1 = p₂.1
      · have hj : p₁.2 ≠ p₂.2 := fun hj_eq => hp_ne (Prod.ext hi hj_eq)
        have hSub1 : interior (polyCellSet (rawCell p₁)) ⊆
            e₁ ⁻¹' interior (polyCellSet (cells₂[p₁.2.val]'p₁.2.isLt)) := by
          rw [e₁.preimage_interior, hRawSet p₁]
          exact interior_mono Set.inter_subset_right
        have hSub2 : interior (polyCellSet (rawCell p₂)) ⊆
            e₁ ⁻¹' interior (polyCellSet (cells₂[p₂.2.val]'p₂.2.isLt)) := by
          rw [e₁.preimage_interior, hRawSet p₂]
          exact interior_mono Set.inter_subset_right
        have hDisj₂ : Disjoint
            (interior (polyCellSet (cells₂[p₁.2.val]'p₁.2.isLt)))
            (interior (polyCellSet (cells₂[p₂.2.val]'p₂.2.isLt))) :=
          hPart₂.2.1 p₁.2 p₂.2 hj
        exact (hDisj₂.preimage e₁).mono hSub1 hSub2
      · have hSub1 : interior (polyCellSet (rawCell p₁)) ⊆
            interior (polyCellSet (cells₁[p₁.1.val]'p₁.1.isLt)) := by
          rw [hRawSet p₁]
          exact interior_mono Set.inter_subset_left
        have hSub2 : interior (polyCellSet (rawCell p₂)) ⊆
            interior (polyCellSet (cells₁[p₂.1.val]'p₂.1.isLt)) := by
          rw [hRawSet p₂]
          exact interior_mono Set.inter_subset_left
        have hDisj₁ : Disjoint
            (interior (polyCellSet (cells₁[p₁.1.val]'p₁.1.isLt)))
            (interior (polyCellSet (cells₁[p₂.1.val]'p₂.1.isLt))) :=
          hPart₁.2.1 p₁.1 p₂.1 hi
        exact hDisj₁.mono hSub1 hSub2
    have hRawUnion : closedCube3 R =
        {x : R3 | ∃ H ∈ pairs.map rawCell, x ∈ polyCellSet H} := by
      ext x
      simp only [List.mem_map]
      change x ∈ closedCube3 R ↔ ∃ H, (∃ p ∈ pairs, rawCell p = H) ∧ x ∈ polyCellSet H
      constructor
      · intro hx
        have hx₁_ex : x ∈ {z : R3 | ∃ H ∈ cells₁, z ∈ polyCellSet H} := by
          rwa [← hPart₁.2.2]
        rcases hx₁_ex with ⟨H₁, hH₁_mem, hxH₁⟩
        rcases List.mem_iff_getElem.mp hH₁_mem with ⟨i_nat, hi_lt, hH₁_eq⟩
        subst hH₁_eq
        let i : Fin cells₁.length := ⟨i_nat, hi_lt⟩
        have hy₂_ex : Ψ₁ x ∈ {y : R3 | ∃ K ∈ cells₂, y ∈ polyCellSet K} := by
          rw [← hPart₂.2.2]
          exact hMaps hx
        rcases hy₂_ex with ⟨H₂, hH₂_mem, hyH₂⟩
        rcases List.mem_iff_getElem.mp hH₂_mem with ⟨j_nat, hj_lt, hH₂_eq⟩
        subst hH₂_eq
        let j : Fin cells₂.length := ⟨j_nat, hj_lt⟩
        have hp_mem : (i, j) ∈ pairs :=
          List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
            List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
        refine ⟨rawCell (i, j), ⟨(i, j), hp_mem, rfl⟩, ?_⟩
        rw [hRawSet (i, j)]
        exact ⟨hxH₁, hyH₂⟩
      · rintro ⟨_, ⟨p, _, rfl⟩, hx_raw⟩
        rw [hRawSet p] at hx_raw
        rw [hPart₁.2.2]
        exact ⟨cells₁[p.1.val]'p.1.isLt, List.getElem_mem _, hx_raw.1⟩
    let cells := (pairs.map rawCell).filter
      (fun H => decide (interior (polyCellSet H)).Nonempty)
    refine ⟨(hPL₂.1.comp hPL₁.1).continuousOn, cells,
      hFilterCubePartition R (pairs.map rawCell) hR hRawPW hRawUnion, ?_⟩
    intro H hH
    have hH_map : H ∈ pairs.map rawCell := (List.mem_filter.mp hH).1
    rcases List.mem_map.mp hH_map with ⟨p, _, rfl⟩
    refine ⟨(A₂ p.2).comp (A₁ p.1), ?_⟩
    intro x hx
    rw [hRawSet p] at hx
    have hx₁ : x ∈ polyCellSet (cells₁[p.1.val]'p.1.isLt) := hx.1
    have hx₂ : Ψ₁ x ∈ polyCellSet (cells₂[p.2.val]'p.2.isLt) := hx.2
    change Ψ₂ (Ψ₁ x) = A₂ p.2 (A₁ p.1 x)
    rw [hEq₂ p.2 hx₂, hEq₁ p.1 hx₁]
  have hPLSymm : ∀ {Φ Φ_inv : R3 → R3},
      IsGlobalPLHomeoR3 Φ Φ_inv → IsGlobalPLHomeoR3 Φ_inv Φ := by
    rintro Φ Φ_inv ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h2, h1, h4, h3, fun R hR => ⟨(h5 R hR).2, (h5 R hR).1⟩⟩
  have hPLComp : ∀ Φ₁ Φ₁_inv Φ₂ Φ₂_inv : R3 → R3,
      IsGlobalPLHomeoR3 Φ₁ Φ₁_inv →
      IsGlobalPLHomeoR3 Φ₂ Φ₂_inv →
      IsGlobalPLHomeoR3 (Φ₂ ∘ Φ₁) (Φ₁_inv ∘ Φ₂_inv) := by
    intro Φ₁ Φ₁_inv Φ₂ Φ₂_inv hPL₁ hPL₂
    refine ⟨hPL₂.1.comp hPL₁.1, hPL₁.2.1.comp hPL₂.2.1, ?_, ?_, ?_⟩
    · intro x
      change Φ₁_inv (Φ₂_inv (Φ₂ (Φ₁ x))) = x
      rw [hPL₂.2.2.1 (Φ₁ x), hPL₁.2.2.1 x]
    · intro y
      change Φ₂ (Φ₁ (Φ₁_inv (Φ₂_inv y))) = y
      rw [hPL₁.2.2.2.1 (Φ₂_inv y), hPL₂.2.2.2.1 y]
    · intro R hR
      exact ⟨hCubeComp Φ₁ Φ₁_inv Φ₂ Φ₂_inv R hR hPL₁ hPL₂,
        hCubeComp Φ₂_inv Φ₂ Φ₁_inv Φ₁ R hR (hPLSymm hPL₂) (hPLSymm hPL₁)⟩
  have hSplitCube : ∀ (R : ℝ), 0 < R → ∀ (planes : List (R3 × ℝ)),
      ∃ cells : List PolyCell3,
        IsPolyCellPartition (closedCube3 R) cells ∧
        ∀ H ∈ cells, ∀ p ∈ planes,
          (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x) := by
    intro R hR planes
    induction planes with
    | nil =>
      let cubeCell : PolyCell3 :=
        [(BraidClosure.mkR3 1 0 0, R), (BraidClosure.mkR3 (-1) 0 0, R),
         (BraidClosure.mkR3 0 1 0, R), (BraidClosure.mkR3 0 (-1) 0, R),
         (BraidClosure.mkR3 0 0 1, R), (BraidClosure.mkR3 0 0 (-1), R)]
      have hCubeCellEq : polyCellSet cubeCell = closedCube3 R := by
        ext x
        constructor
        · intro hx i
          have h0p : inner ℝ (BraidClosure.mkR3 1 0 0) x ≤ R :=
            hx (BraidClosure.mkR3 1 0 0, R) (by simp [cubeCell])
          have h0m : inner ℝ (BraidClosure.mkR3 (-1) 0 0) x ≤ R :=
            hx (BraidClosure.mkR3 (-1) 0 0, R) (by simp [cubeCell])
          have h1p : inner ℝ (BraidClosure.mkR3 0 1 0) x ≤ R :=
            hx (BraidClosure.mkR3 0 1 0, R) (by simp [cubeCell])
          have h1m : inner ℝ (BraidClosure.mkR3 0 (-1) 0) x ≤ R :=
            hx (BraidClosure.mkR3 0 (-1) 0, R) (by simp [cubeCell])
          have h2p : inner ℝ (BraidClosure.mkR3 0 0 1) x ≤ R :=
            hx (BraidClosure.mkR3 0 0 1, R) (by simp [cubeCell])
          have h2m : inner ℝ (BraidClosure.mkR3 0 0 (-1)) x ≤ R :=
            hx (BraidClosure.mkR3 0 0 (-1), R) (by simp [cubeCell])
          rw [hInnerMkR3] at h0p h0m h1p h1m h2p h2m
          fin_cases i
          · change |x 0| ≤ R; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · change |x 1| ≤ R; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · change |x 2| ≤ R; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · intro hx q hq
          have hx0 := abs_le.mp (hx 0)
          have hx1 := abs_le.mp (hx 1)
          have hx2 := abs_le.mp (hx 2)
          simp only [cubeCell, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
            · dsimp; rw [hInnerMkR3]; linarith
      have hSubOpen : openCube3 R ⊆ polyCellSet cubeCell := by
        rw [hCubeCellEq]
        exact hOpenSubClosedCube R
      refine ⟨[cubeCell], ⟨?_, ?_, ?_⟩, ?_⟩
      · intro H hH
        simp only [List.mem_singleton] at hH
        subst hH
        exact ⟨0, interior_maximal hSubOpen (hOpenCubeR R) (hZeroOpenCube R hR)⟩
      · intro i j hij
        exfalso
        have hi0 : i.val < 1 := i.isLt
        have hj0 : j.val < 1 := j.isLt
        exact hij (Fin.ext (by omega))
      · ext x
        simp [hCubeCellEq]
      · intro _ _ p hp
        exact False.elim (List.not_mem_nil hp)
    | cons p ps ih =>
      obtain ⟨cells₀, hPart₀, hSigns₀⟩ := ih
      by_cases hp0 : p.1 = 0
      · refine ⟨cells₀, hPart₀, ?_⟩
        intro H hH q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq_ps
        · rcases le_total (0 : ℝ) q.2 with hc | hc
          · exact Or.inl fun x _ => by rw [hp0, inner_zero_left]; exact hc
          · exact Or.inr fun x _ => by rw [hp0, inner_zero_left]; exact hc
        · exact hSigns₀ H hH q hq_ps
      · let n : R3 := p.1
        let c : ℝ := p.2
        have hn : n ≠ 0 := hp0
        have hneg_n : -n ≠ 0 := neg_ne_zero.mpr hn
        let K_le : PolyCell3 → PolyCell3 := fun K => K ++ [(n, c)]
        let K_ge : PolyCell3 → PolyCell3 := fun K => K ++ [(-n, -c)]
        let splitOne : PolyCell3 → List PolyCell3 := fun K =>
          [K_le K, K_ge K].filter (fun H => decide (interior (polyCellSet H)).Nonempty)
        have hSet_le : ∀ K : PolyCell3,
            polyCellSet (K_le K) = polyCellSet K ∩ {x : R3 | inner ℝ n x ≤ c} := by
          intro K
          rw [hCellAppend]
          congr 1
          ext x
          simp [polyCellSet]
        have hSet_ge_raw : ∀ K : PolyCell3,
            polyCellSet (K_ge K) = polyCellSet K ∩ {x : R3 | inner ℝ (-n) x ≤ -c} := by
          intro K
          rw [hCellAppend]
          congr 1
          ext x
          simp [polyCellSet]
        have hSet_ge : ∀ K : PolyCell3,
            polyCellSet (K_ge K) = polyCellSet K ∩ {x : R3 | c ≤ inner ℝ n x} := by
          intro K
          rw [hSet_ge_raw]
          congr 1
          ext x
          change inner ℝ (-n) x ≤ -c ↔ c ≤ inner ℝ n x
          rw [inner_neg_left, neg_le_neg_iff]
        have hInt_le : ∀ K : PolyCell3,
            interior (polyCellSet (K_le K)) =
              interior (polyCellSet K) ∩ {x : R3 | inner ℝ n x < c} := by
          intro K
          rw [hSet_le, interior_inter, hHalfSpaceInt n c hn]
        have hInt_ge : ∀ K : PolyCell3,
            interior (polyCellSet (K_ge K)) =
              interior (polyCellSet K) ∩ {x : R3 | c < inner ℝ n x} := by
          intro K
          rw [hSet_ge_raw, interior_inter, hHalfSpaceInt (-n) (-c) hneg_n]
          congr 1
          ext x
          change inner ℝ (-n) x < -c ↔ c < inner ℝ n x
          rw [inner_neg_left, neg_lt_neg_iff]
        have hSubSplit : ∀ (K H : PolyCell3), H ∈ splitOne K → polyCellSet H ⊆ polyCellSet K := by
          intro K H hH
          have hmem : H ∈ [K_le K, K_ge K] := (List.mem_filter.mp hH).1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · rw [hSet_le]; exact Set.inter_subset_left
          · rw [hSet_ge]; exact Set.inter_subset_left
        have hSplitUnion : ∀ K ∈ cells₀,
            polyCellSet K = {x : R3 | ∃ H ∈ splitOne K, x ∈ polyCellSet H} := by
          intro K hK
          apply Set.Subset.antisymm
          · have hKne : (interior (polyCellSet K)).Nonempty := hPart₀.1 K hK
            have hClosK : closure (interior (polyCellSet K)) = polyCellSet K := by
              rw [(hCellConvex K).closure_interior_eq_closure_of_nonempty_interior hKne,
                (hCellClosed K).closure_eq]
            by_cases hNe_le : (interior (polyCellSet (K_le K))).Nonempty
            · by_cases hNe_ge : (interior (polyCellSet (K_ge K))).Nonempty
              · intro x hx
                rcases le_total (inner ℝ n x) c with hle | hge
                · refine ⟨K_le K, List.mem_filter.mpr ⟨by simp, by simp [hNe_le]⟩, ?_⟩
                  rw [hSet_le]
                  exact ⟨hx, hle⟩
                · refine ⟨K_ge K, List.mem_filter.mpr ⟨by simp, by simp [hNe_ge]⟩, ?_⟩
                  rw [hSet_ge]
                  exact ⟨hx, hge⟩
              · have hIntSub : interior (polyCellSet K) ⊆ polyCellSet (K_le K) := by
                  intro z hz
                  rw [hSet_le]
                  refine ⟨interior_subset hz, ?_⟩
                  by_contra hnot_le
                  have hgt : c < inner ℝ n z := not_le.mp hnot_le
                  apply hNe_ge
                  refine ⟨z, ?_⟩
                  rw [hInt_ge]
                  exact ⟨hz, hgt⟩
                have hSub_le : polyCellSet K ⊆ polyCellSet (K_le K) := by
                  rw [← hClosK]
                  exact closure_minimal hIntSub (hCellClosed (K_le K))
                intro x hx
                exact ⟨K_le K, List.mem_filter.mpr ⟨by simp, by simp [hNe_le]⟩, hSub_le hx⟩
            · have hIntSub : interior (polyCellSet K) ⊆ polyCellSet (K_ge K) := by
                intro z hz
                rw [hSet_ge]
                refine ⟨interior_subset hz, ?_⟩
                by_contra hnot_ge
                have hlt : inner ℝ n z < c := not_le.mp hnot_ge
                apply hNe_le
                refine ⟨z, ?_⟩
                rw [hInt_le]
                exact ⟨hz, hlt⟩
              have hSub_ge : polyCellSet K ⊆ polyCellSet (K_ge K) := by
                rw [← hClosK]
                exact closure_minimal hIntSub (hCellClosed (K_ge K))
              have hEq_ge : polyCellSet (K_ge K) = polyCellSet K :=
                Set.Subset.antisymm (by rw [hSet_ge]; exact Set.inter_subset_left) hSub_ge
              have hNe_ge : (interior (polyCellSet (K_ge K))).Nonempty := by
                rwa [hEq_ge]
              intro x hx
              exact ⟨K_ge K, List.mem_filter.mpr ⟨by simp, by simp [hNe_ge]⟩, hSub_ge hx⟩
          · rintro x ⟨H, hH, hx⟩
            exact hSubSplit K H hH hx
        let DisjInt : PolyCell3 → PolyCell3 → Prop :=
          fun A B => Disjoint (interior (polyCellSet A)) (interior (polyCellSet B))
        have hPair₀ : cells₀.Pairwise DisjInt := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          refine hPart₀.2.1 ⟨i, hi⟩ ⟨j, hj⟩ ?_
          intro heq
          have hval : i = j := Fin.mk.inj heq
          omega
        have hPairSplit : ∀ K : PolyCell3, (splitOne K).Pairwise DisjInt := by
          intro K
          apply List.Pairwise.filter
          refine List.Pairwise.cons ?_
            (List.Pairwise.cons (fun _ h => False.elim (List.not_mem_nil h)) List.Pairwise.nil)
          intro H hH
          simp only [List.mem_singleton] at hH
          subst hH
          dsimp only [DisjInt]
          rw [hInt_le, hInt_ge, Set.disjoint_left]
          intro x hx1 hx2
          have h1 : inner ℝ n x < c := hx1.2
          have h2 : c < inner ℝ n x := hx2.2
          linarith
        have hPairFlat : ∀ L : List PolyCell3, L.Pairwise DisjInt →
            (L.flatMap splitOne).Pairwise DisjInt := by
          intro L hPL
          induction L with
          | nil => exact List.Pairwise.nil
          | cons K Ks ihL =>
            rcases List.pairwise_cons.mp hPL with ⟨hK_Ks, hPKs⟩
            change (splitOne K ++ Ks.flatMap splitOne).Pairwise DisjInt
            rw [List.pairwise_append]
            refine ⟨hPairSplit K, ihL hPKs, ?_⟩
            intro H₁ hH₁ H₂ hH₂
            rcases List.mem_flatMap.mp hH₂ with ⟨K₂, hK₂, hH₂_in⟩
            exact (hK_Ks K₂ hK₂).mono (interior_mono (hSubSplit K H₁ hH₁))
              (interior_mono (hSubSplit K₂ H₂ hH₂_in))
        let cells : List PolyCell3 := cells₀.flatMap splitOne
        have hPairCells : cells.Pairwise DisjInt := hPairFlat cells₀ hPair₀
        refine ⟨cells, ⟨?_, ?_, ?_⟩, ?_⟩
        · intro H hH
          rcases List.mem_flatMap.mp hH with ⟨K, _, hH_in⟩
          have hdec := (List.mem_filter.mp hH_in).2
          simpa using hdec
        · intro i j hij
          change Disjoint (interior (polyCellSet (cells[i.val]'i.isLt)))
            (interior (polyCellSet (cells[j.val]'j.isLt)))
          have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact List.pairwise_iff_getElem.mp hPairCells i.val j.val i.isLt j.isLt hlt
          · exact (List.pairwise_iff_getElem.mp hPairCells j.val i.val j.isLt i.isLt hgt).symm
        · ext x
          rw [hPart₀.2.2]
          simp only [cells, List.mem_flatMap]
          change (∃ K ∈ cells₀, x ∈ polyCellSet K) ↔
            ∃ H, (∃ K ∈ cells₀, H ∈ splitOne K) ∧ x ∈ polyCellSet H
          constructor
          · rintro ⟨K, hK, hxK⟩
            rw [hSplitUnion K hK] at hxK
            rcases hxK with ⟨H, hH, hxH⟩
            exact ⟨H, ⟨K, hK, hH⟩, hxH⟩
          · rintro ⟨H, ⟨K, hK, hH⟩, hxH⟩
            exact ⟨K, hK, hSubSplit K H hH hxH⟩
        · intro H hH q hq
          rcases List.mem_flatMap.mp hH with ⟨K, hK, hH_in⟩
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq_ps
          · have hmem : H ∈ [K_le K, K_ge K] := (List.mem_filter.mp hH_in).1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl
            · left
              intro x hx
              rw [hSet_le] at hx
              exact hx.2
            · right
              intro x hx
              rw [hSet_ge] at hx
              exact hx.2
          · rcases hSigns₀ K hK q hq_ps with hle | hge
            · exact Or.inl fun x hx => hle x (hSubSplit K H hH_in hx)
            · exact Or.inr fun x hx => hge x (hSubSplit K H hH_in hx)
  have hCutHalfSpace : ∀ (p : R3 × ℝ) (P : List R3),
      ∃ Q : List R3,
        convexHull ℝ {v : R3 | v ∈ P} ∩ {x : R3 | inner ℝ p.1 x ≤ p.2} =
          convexHull ℝ {v : R3 | v ∈ Q} := by
    intro p P
    let n : R3 := p.1
    let c : ℝ := p.2
    let P_le : List R3 := P.filter (fun u => decide (inner ℝ n u ≤ c))
    let P_lt : List R3 := P.filter (fun u => decide (inner ℝ n u < c))
    let P_gt : List R3 := P.filter (fun v => decide (c < inner ℝ n v))
    let crossPt : R3 → R3 → R3 := fun u v =>
      ((inner ℝ n v - c) / (inner ℝ n v - inner ℝ n u)) • u +
      ((c - inner ℝ n u) / (inner ℝ n v - inner ℝ n u)) • v
    let cutList : List R3 :=
      P_le ++ P_lt.flatMap (fun u => P_gt.map (fun v => crossPt u v))
    refine ⟨cutList, Set.Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hx_hull, hx_le⟩
      have hx_le' : inner ℝ n x ≤ c := hx_le
      let C_cut : Set R3 := convexHull ℝ {z : R3 | z ∈ cutList}
      have hConvCut : Convex ℝ C_cut := convex_convexHull ℝ {z : R3 | z ∈ cutList}
      let S : Finset R3 := P.toFinset
      have hSetS : {v : R3 | v ∈ P} = (↑S : Set R3) := by
        ext v
        simp [S]
      rw [hSetS, Finset.mem_convexHull] at hx_hull
      obtain ⟨w, hw0, hw1, hcm⟩ := hx_hull
      have hwx : ∑ s ∈ S, w s • s = x := by
        rw [Finset.centerMass_eq_of_sum_1 S id hw1] at hcm
        simpa only [id_eq] using hcm
      let S_eq : Finset R3 := S.filter (fun u => inner ℝ n u = c)
      let S_lt : Finset R3 := S.filter (fun u => inner ℝ n u < c)
      let S_gt : Finset R3 := S.filter (fun v => c < inner ℝ n v)
      have hDisj_eq_lt : Disjoint S_eq S_lt := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have h1 : inner ℝ n u = c := (Finset.mem_filter.mp hu1).2
        have h2 : inner ℝ n u < c := (Finset.mem_filter.mp hu2).2
        linarith
      have hDisj_le_gt : Disjoint (S_eq ∪ S_lt) S_gt := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have h2 : c < inner ℝ n u := (Finset.mem_filter.mp hu2).2
        rcases Finset.mem_union.mp hu1 with heq | hlt
        · have h1 : inner ℝ n u = c := (Finset.mem_filter.mp heq).2
          linarith
        · have h1 : inner ℝ n u < c := (Finset.mem_filter.mp hlt).2
          linarith
      have hUnionS : (S_eq ∪ S_lt) ∪ S_gt = S := by
        ext s
        simp only [Finset.mem_union, Finset.mem_filter, S_eq, S_lt, S_gt]
        constructor
        · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) <;> exact hs
        · intro hs
          rcases lt_trichotomy (inner ℝ n s) c with hlt | heq | hgt
          · exact Or.inl (Or.inr ⟨hs, hlt⟩)
          · exact Or.inl (Or.inl ⟨hs, heq⟩)
          · exact Or.inr ⟨hs, hgt⟩
      have hSumSplitR : ∀ f : R3 → ℝ,
          ∑ s ∈ S, f s = (∑ u ∈ S_eq, f u + ∑ u ∈ S_lt, f u) + ∑ v ∈ S_gt, f v := by
        intro f
        rw [← hUnionS, Finset.sum_union hDisj_le_gt, Finset.sum_union hDisj_eq_lt]
      have hSumSplitV : ∀ f : R3 → R3,
          ∑ s ∈ S, f s = (∑ u ∈ S_eq, f u + ∑ u ∈ S_lt, f u) + ∑ v ∈ S_gt, f v := by
        intro f
        rw [← hUnionS, Finset.sum_union hDisj_le_gt, Finset.sum_union hDisj_eq_lt]
      have hMemCut_le : ∀ u ∈ S_eq ∪ S_lt, u ∈ C_cut := by
        intro u hu
        apply subset_convexHull ℝ {z : R3 | z ∈ cutList}
        change u ∈ cutList
        apply List.mem_append_left
        rw [List.mem_filter]
        rcases Finset.mem_union.mp hu with heq | hlt
        · obtain ⟨huS, huc⟩ := Finset.mem_filter.mp heq
          have huP : u ∈ P := List.mem_toFinset.mp huS
          exact ⟨huP, by simp [le_of_eq huc]⟩
        · obtain ⟨huS, huc⟩ := Finset.mem_filter.mp hlt
          have huP : u ∈ P := List.mem_toFinset.mp huS
          exact ⟨huP, by simp [le_of_lt huc]⟩
      have hMemCut_cross : ∀ u ∈ S_lt, ∀ v ∈ S_gt, crossPt u v ∈ C_cut := by
        intro u hu v hv
        obtain ⟨huS, huc⟩ := Finset.mem_filter.mp hu
        obtain ⟨hvS, hvc⟩ := Finset.mem_filter.mp hv
        have huP : u ∈ P := List.mem_toFinset.mp huS
        have hvP : v ∈ P := List.mem_toFinset.mp hvS
        apply subset_convexHull ℝ {z : R3 | z ∈ cutList}
        change crossPt u v ∈ cutList
        apply List.mem_append_right
        rw [List.mem_flatMap]
        refine ⟨u, List.mem_filter.mpr ⟨huP, by simp [huc]⟩, ?_⟩
        rw [List.mem_map]
        exact ⟨v, List.mem_filter.mpr ⟨hvP, by simp [hvc]⟩, rfl⟩
      let α : R3 → ℝ := fun u => c - inner ℝ n u
      let β : R3 → ℝ := fun v => inner ℝ n v - c
      let E_minus : ℝ := ∑ u ∈ S_lt, w u * α u
      let E_plus : ℝ := ∑ v ∈ S_gt, w v * β v
      have hInnerDiff : inner ℝ n x - c = E_plus - E_minus := by
        have h1 : inner ℝ n x = ∑ s ∈ S, w s * inner ℝ n s := by
          rw [← hwx, inner_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          exact real_inner_smul_right n s (w s)
        have h2 : c = ∑ s ∈ S, w s * c := by
          rw [← Finset.sum_mul, hw1, one_mul]
        have h3 : inner ℝ n x - c = ∑ s ∈ S, w s * (inner ℝ n s - c) := by
          calc inner ℝ n x - c
              = (∑ s ∈ S, w s * inner ℝ n s) - (∑ s ∈ S, w s * c) := by rw [← h1, ← h2]
            _ = ∑ s ∈ S, (w s * inner ℝ n s - w s * c) := (Finset.sum_sub_distrib _ _).symm
            _ = ∑ s ∈ S, w s * (inner ℝ n s - c) :=
                Finset.sum_congr rfl fun s _ => by ring
        rw [h3, hSumSplitR (fun s => w s * (inner ℝ n s - c))]
        have hEq0 : ∑ u ∈ S_eq, w u * (inner ℝ n u - c) = 0 := by
          refine Finset.sum_eq_zero fun u hu => ?_
          have huc : inner ℝ n u = c := (Finset.mem_filter.mp hu).2
          rw [huc, sub_self, mul_zero]
        have hLtNeg : ∑ u ∈ S_lt, w u * (inner ℝ n u - c) = -E_minus := by
          dsimp only [E_minus, α]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          ring
        rw [hEq0, hLtNeg]
        dsimp only [E_plus, β]
        ring
      have hE_le : E_plus ≤ E_minus := by linarith
      have hTerm_gt_nn : ∀ v ∈ S_gt, 0 ≤ w v * β v := by
        intro v hv
        obtain ⟨hvS, hvc⟩ := Finset.mem_filter.mp hv
        exact mul_nonneg (hw0 v hvS) (by dsimp only [β]; linarith)
      have hE_plus_nn : 0 ≤ E_plus := Finset.sum_nonneg hTerm_gt_nn
      rcases eq_or_lt_of_le hE_plus_nn with hE0 | hE_pos
      · have hw_gt_zero : ∀ v ∈ S_gt, w v = 0 := by
          intro v hv
          have hmul0 : w v * β v = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg hTerm_gt_nn).mp hE0.symm v hv
          have hvc : c < inner ℝ n v := (Finset.mem_filter.mp hv).2
          have hβ_ne : β v ≠ 0 := ne_of_gt (by dsimp only [β]; linarith)
          exact (mul_eq_zero.mp hmul0).resolve_right hβ_ne
        have hSumW_gt : ∑ v ∈ S_gt, w v = 0 :=
          Finset.sum_eq_zero fun v hv => hw_gt_zero v hv
        have hSumV_gt : ∑ v ∈ S_gt, w v • v = 0 :=
          Finset.sum_eq_zero fun v hv => by rw [hw_gt_zero v hv, zero_smul]
        have hSumW_le : ∑ u ∈ S_eq ∪ S_lt, w u = 1 := by
          have hsp := hSumSplitR w
          rw [hw1, hSumW_gt, add_zero] at hsp
          rw [Finset.sum_union hDisj_eq_lt]
          exact hsp.symm
        have hSumV_le : ∑ u ∈ S_eq ∪ S_lt, w u • u = x := by
          have hsp := hSumSplitV (fun s => w s • s)
          rw [hwx, hSumV_gt, add_zero] at hsp
          rw [Finset.sum_union hDisj_eq_lt]
          exact hsp.symm
        rw [← hSumV_le]
        refine hConvCut.sum_mem ?_ hSumW_le hMemCut_le
        intro u hu
        rcases Finset.mem_union.mp hu with heq | hlt
        · exact hw0 u (Finset.mem_filter.mp heq).1
        · exact hw0 u (Finset.mem_filter.mp hlt).1
      · have hE_minus_pos : 0 < E_minus := lt_of_lt_of_le hE_pos hE_le
        have hE_plus_ne : E_plus ≠ 0 := ne_of_gt hE_pos
        have hE_minus_ne : E_minus ≠ 0 := ne_of_gt hE_minus_pos
        let θ : ℝ := E_plus / E_minus
        have hθ_pos : 0 < θ := div_pos hE_pos hE_minus_pos
        have hθ_nn : 0 ≤ θ := le_of_lt hθ_pos
        have hθ_le1 : θ ≤ 1 := (div_le_one hE_minus_pos).mpr hE_le
        have h1θ_nn : 0 ≤ 1 - θ := by linarith
        have hθ_mul : θ * E_minus = E_plus := div_mul_cancel₀ E_plus hE_minus_ne
        let T : Finset (R3 ⊕ (R3 ⊕ (R3 × R3))) :=
          S_eq.disjSum (S_lt.disjSum (S_lt ×ˢ S_gt))
        let γ : R3 ⊕ (R3 ⊕ (R3 × R3)) → ℝ :=
          Sum.elim w (Sum.elim (fun u => (1 - θ) * w u)
            (fun uv => θ * w uv.1 * w uv.2 * (α uv.1 + β uv.2) / E_plus))
        let q : R3 ⊕ (R3 ⊕ (R3 × R3)) → R3 :=
          Sum.elim id (Sum.elim id (fun uv => crossPt uv.1 uv.2))
        have hγ_nn : ∀ k ∈ T, 0 ≤ γ k := by
          intro k hk
          rcases Finset.mem_disjSum.mp hk with ⟨u, hu, rfl⟩ | ⟨k', hk', rfl⟩
          · exact hw0 u (Finset.mem_filter.mp hu).1
          · rcases Finset.mem_disjSum.mp hk' with ⟨u, hu, rfl⟩ | ⟨⟨u, v⟩, huv, rfl⟩
            · exact mul_nonneg h1θ_nn (hw0 u (Finset.mem_filter.mp hu).1)
            · rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
              obtain ⟨huS, huc⟩ := Finset.mem_filter.mp hu
              obtain ⟨hvS, hvc⟩ := Finset.mem_filter.mp hv
              have hwu : 0 ≤ w u := hw0 u huS
              have hwv : 0 ≤ w v := hw0 v hvS
              have hαβ : 0 ≤ α u + β v := by dsimp only [α, β]; linarith
              dsimp only [γ, Sum.elim_inr]
              exact div_nonneg
                (mul_nonneg (mul_nonneg (mul_nonneg hθ_nn hwu) hwv) hαβ)
                (le_of_lt hE_pos)
        have hq_mem : ∀ k ∈ T, q k ∈ C_cut := by
          intro k hk
          rcases Finset.mem_disjSum.mp hk with ⟨u, hu, rfl⟩ | ⟨k', hk', rfl⟩
          · exact hMemCut_le u (Finset.mem_union_left S_lt hu)
          · rcases Finset.mem_disjSum.mp hk' with ⟨u, hu, rfl⟩ | ⟨⟨u, v⟩, huv, rfl⟩
            · exact hMemCut_le u (Finset.mem_union_right S_eq hu)
            · rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
              exact hMemCut_cross u hu v hv
        have hProdW : ∑ uv ∈ S_lt ×ˢ S_gt,
            θ * w uv.1 * w uv.2 * (α uv.1 + β uv.2) / E_plus =
            ∑ v ∈ S_gt, w v + θ * (∑ u ∈ S_lt, w u) := by
          rw [Finset.sum_product]
          have hSplitTerm : ∀ u v : R3,
              θ * w u * w v * (α u + β v) / E_plus =
                (θ / E_plus) * (w u * α u) * w v + (θ * w u / E_plus) * (w v * β v) := by
            intro u v
            ring
          simp_rw [hSplitTerm, Finset.sum_add_distrib]
          have h1 : ∑ u ∈ S_lt, ∑ v ∈ S_gt, (θ / E_plus) * (w u * α u) * w v =
              ∑ v ∈ S_gt, w v := by
            have h1a : ∑ u ∈ S_lt, ∑ v ∈ S_gt, (θ / E_plus) * (w u * α u) * w v =
                ∑ u ∈ S_lt, ((θ / E_plus) * (∑ v ∈ S_gt, w v)) * (w u * α u) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.mul_sum]
              ring
            rw [h1a, ← Finset.mul_sum]
            change ((θ / E_plus) * (∑ v ∈ S_gt, w v)) * E_minus = ∑ v ∈ S_gt, w v
            calc ((θ / E_plus) * (∑ v ∈ S_gt, w v)) * E_minus
                = ((θ * E_minus) / E_plus) * (∑ v ∈ S_gt, w v) := by ring
              _ = 1 * (∑ v ∈ S_gt, w v) := by rw [hθ_mul, div_self hE_plus_ne]
              _ = ∑ v ∈ S_gt, w v := one_mul _
          have h2 : ∑ u ∈ S_lt, ∑ v ∈ S_gt, (θ * w u / E_plus) * (w v * β v) =
              θ * (∑ u ∈ S_lt, w u) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.mul_sum]
            change (θ * w u / E_plus) * E_plus = θ * w u
            exact div_mul_cancel₀ (θ * w u) hE_plus_ne
          rw [h1, h2]
        have hγ_sum : ∑ k ∈ T, γ k = 1 := by
          dsimp only [T]
          rw [Finset.sum_disjSum, Finset.sum_disjSum]
          dsimp only [γ, Sum.elim_inl, Sum.elim_inr]
          rw [← Finset.mul_sum, hProdW]
          have hsp := hSumSplitR w
          linarith
        have hProdV : ∑ uv ∈ S_lt ×ˢ S_gt, γ (Sum.inr (Sum.inr uv)) • q (Sum.inr (Sum.inr uv)) =
            ∑ u ∈ S_lt, (θ * w u) • u + ∑ v ∈ S_gt, w v • v := by
          rw [Finset.sum_product]
          have hTermEq : ∀ u ∈ S_lt, ∀ v ∈ S_gt,
              γ (Sum.inr (Sum.inr (u, v))) • q (Sum.inr (Sum.inr (u, v))) =
                ((θ * w u / E_plus) * (w v * β v)) • u +
                ((θ * w v / E_plus) * (w u * α u)) • v := by
            intro u hu v hv
            have huc : inner ℝ n u < c := (Finset.mem_filter.mp hu).2
            have hvc : c < inner ℝ n v := (Finset.mem_filter.mp hv).2
            have hd_pos : 0 < inner ℝ n v - inner ℝ n u := by linarith
            have hd_ne : inner ℝ n v - inner ℝ n u ≠ 0 := ne_of_gt hd_pos
            dsimp only [γ, q, Sum.elim_inr, crossPt]
            rw [smul_add, smul_smul, smul_smul]
            have hc1 : (θ * w u * w v * (α u + β v) / E_plus) *
                ((inner ℝ n v - c) / (inner ℝ n v - inner ℝ n u)) =
                (θ * w u / E_plus) * (w v * β v) := by
              have hαβ_eq : α u + β v = inner ℝ n v - inner ℝ n u := by
                dsimp only [α, β]; ring
              rw [hαβ_eq]
              dsimp only [β]
              calc (θ * w u * w v * (inner ℝ n v - inner ℝ n u) / E_plus) *
                    ((inner ℝ n v - c) / (inner ℝ n v - inner ℝ n u))
                  = ((θ * w u / E_plus) * (w v * (inner ℝ n v - c))) *
                    ((inner ℝ n v - inner ℝ n u) / (inner ℝ n v - inner ℝ n u)) := by ring
                _ = ((θ * w u / E_plus) * (w v * (inner ℝ n v - c))) * 1 := by
                    rw [div_self hd_ne]
                _ = (θ * w u / E_plus) * (w v * (inner ℝ n v - c)) := mul_one _
            have hc2 : (θ * w u * w v * (α u + β v) / E_plus) *
                ((c - inner ℝ n u) / (inner ℝ n v - inner ℝ n u)) =
                (θ * w v / E_plus) * (w u * α u) := by
              have hαβ_eq : α u + β v = inner ℝ n v - inner ℝ n u := by
                dsimp only [α, β]; ring
              rw [hαβ_eq]
              dsimp only [α]
              calc (θ * w u * w v * (inner ℝ n v - inner ℝ n u) / E_plus) *
                    ((c - inner ℝ n u) / (inner ℝ n v - inner ℝ n u))
                  = ((θ * w v / E_plus) * (w u * (c - inner ℝ n u))) *
                    ((inner ℝ n v - inner ℝ n u) / (inner ℝ n v - inner ℝ n u)) := by ring
                _ = ((θ * w v / E_plus) * (w u * (c - inner ℝ n u))) * 1 := by
                    rw [div_self hd_ne]
                _ = (θ * w v / E_plus) * (w u * (c - inner ℝ n u)) := mul_one _
            rw [hc1, hc2]
          have hCongr : ∑ u ∈ S_lt, ∑ v ∈ S_gt,
                γ (Sum.inr (Sum.inr (u, v))) • q (Sum.inr (Sum.inr (u, v))) =
              ∑ u ∈ S_lt, ∑ v ∈ S_gt,
                (((θ * w u / E_plus) * (w v * β v)) • u +
                 ((θ * w v / E_plus) * (w u * α u)) • v) :=
            Finset.sum_congr rfl fun u hu =>
              Finset.sum_congr rfl fun v hv => hTermEq u hu v hv
          rw [hCongr]
          simp_rw [Finset.sum_add_distrib]
          have hVec1 : ∑ u ∈ S_lt, ∑ v ∈ S_gt, ((θ * w u / E_plus) * (w v * β v)) • u =
              ∑ u ∈ S_lt, (θ * w u) • u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_smul, ← Finset.mul_sum]
            have hsc : (θ * w u / E_plus) * E_plus = θ * w u :=
              div_mul_cancel₀ (θ * w u) hE_plus_ne
            change ((θ * w u / E_plus) * E_plus) • u = (θ * w u) • u
            rw [hsc]
          have hVec2 : ∑ u ∈ S_lt, ∑ v ∈ S_gt, ((θ * w v / E_plus) * (w u * α u)) • v =
              ∑ v ∈ S_gt, w v • v := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_smul, ← Finset.mul_sum]
            have hsc : (θ * w v / E_plus) * E_minus = w v := by
              calc (θ * w v / E_plus) * E_minus
                  = ((θ * E_minus) / E_plus) * w v := by ring
                _ = 1 * w v := by rw [hθ_mul, div_self hE_plus_ne]
                _ = w v := one_mul _
            change ((θ * w v / E_plus) * E_minus) • v = w v • v
            rw [hsc]
          rw [hVec1, hVec2]
        have hγq_sum : ∑ k ∈ T, γ k • q k = x := by
          dsimp only [T]
          rw [Finset.sum_disjSum, Finset.sum_disjSum, hProdV]
          dsimp only [γ, q, Sum.elim_inl, Sum.elim_inr, id]
          have hCombineLt : ∑ u ∈ S_lt, ((1 - θ) * w u) • u + ∑ u ∈ S_lt, (θ * w u) • u =
              ∑ u ∈ S_lt, w u • u := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← add_smul]
            have hsc : (1 - θ) * w u + θ * w u = w u := by ring
            rw [hsc]
          calc ∑ u ∈ S_eq, w u • u +
                (∑ u ∈ S_lt, ((1 - θ) * w u) • u +
                 (∑ u ∈ S_lt, (θ * w u) • u + ∑ v ∈ S_gt, w v • v))
              = (∑ u ∈ S_eq, w u • u +
                 (∑ u ∈ S_lt, ((1 - θ) * w u) • u + ∑ u ∈ S_lt, (θ * w u) • u)) +
                ∑ v ∈ S_gt, w v • v := by abel
            _ = (∑ u ∈ S_eq, w u • u + ∑ u ∈ S_lt, w u • u) + ∑ v ∈ S_gt, w v • v := by
                rw [hCombineLt]
            _ = ∑ s ∈ S, w s • s := (hSumSplitV (fun s => w s • s)).symm
            _ = x := hwx
        rw [← hγq_sum]
        exact hConvCut.sum_mem hγ_nn hγ_sum hq_mem
    · have hConvHalf : Convex ℝ {x : R3 | inner ℝ n x ≤ c} := by
        intro x hx y hy a b ha hb hab
        change inner ℝ n (a • x + b • y) ≤ c
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have hx' : inner ℝ n x ≤ c := hx
        have hy' : inner ℝ n y ≤ c := hy
        calc a * inner ℝ n x + b * inner ℝ n y
            ≤ a * c + b * c :=
              add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
          _ = (a + b) * c := by ring
          _ = c := by rw [hab, one_mul]
      refine convexHull_min ?_ ((convex_convexHull ℝ {v : R3 | v ∈ P}).inter hConvHalf)
      intro z hz
      change z ∈ cutList at hz
      simp only [cutList, List.mem_append, List.mem_flatMap, List.mem_map] at hz
      rcases hz with hz_le | ⟨u, hu_lt, v, hv_gt, rfl⟩
      · have hflt := List.mem_filter.mp hz_le
        have hzP : z ∈ P := hflt.1
        have hzc : inner ℝ n z ≤ c := by simpa using hflt.2
        exact ⟨subset_convexHull ℝ {v : R3 | v ∈ P} hzP, hzc⟩
      · have hu_flt := List.mem_filter.mp hu_lt
        have hv_flt := List.mem_filter.mp hv_gt
        have huP : u ∈ P := hu_flt.1
        have hvP : v ∈ P := hv_flt.1
        have huc : inner ℝ n u < c := by simpa using hu_flt.2
        have hvc : c < inner ℝ n v := by simpa using hv_flt.2
        have hd_pos : 0 < inner ℝ n v - inner ℝ n u := by linarith
        have hd_ne : inner ℝ n v - inner ℝ n u ≠ 0 := ne_of_gt hd_pos
        let a : ℝ := (inner ℝ n v - c) / (inner ℝ n v - inner ℝ n u)
        let b : ℝ := (c - inner ℝ n u) / (inner ℝ n v - inner ℝ n u)
        have ha : 0 ≤ a := div_nonneg (by linarith) (le_of_lt hd_pos)
        have hb : 0 ≤ b := div_nonneg (by linarith) (le_of_lt hd_pos)
        have hab : a + b = 1 := by
          dsimp only [a, b]
          rw [← add_div]
          have hnum : (inner ℝ n v - c) + (c - inner ℝ n u) = inner ℝ n v - inner ℝ n u := by ring
          rw [hnum, div_self hd_ne]
        refine ⟨(convex_convexHull ℝ {w : R3 | w ∈ P})
          (subset_convexHull ℝ {w : R3 | w ∈ P} huP)
          (subset_convexHull ℝ {w : R3 | w ∈ P} hvP) ha hb hab, ?_⟩
        change inner ℝ n (a • u + b • v) ≤ c
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have hcalc : a * inner ℝ n u + b * inner ℝ n v = c := by
          dsimp only [a, b]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
          have hnum : (inner ℝ n v - c) * inner ℝ n u + (c - inner ℝ n u) * inner ℝ n v =
              c * (inner ℝ n v - inner ℝ n u) := by ring
          rw [hnum, mul_div_cancel_right₀ c hd_ne]
        linarith
  have hCutPolyCell : ∀ (H : PolyCell3) (P : List R3),
      ∃ Q : List R3,
        convexHull ℝ {v : R3 | v ∈ P} ∩ polyCellSet H = convexHull ℝ {v : R3 | v ∈ Q} := by
    intro H P
    induction H with
    | nil =>
      refine ⟨P, ?_⟩
      have hUniv : polyCellSet [] = Set.univ := by
        ext x
        simp [polyCellSet]
      rw [hUniv, Set.inter_univ]
    | cons p rest ih =>
      obtain ⟨Q₀, hQ₀⟩ := ih
      obtain ⟨Q, hQ⟩ := hCutHalfSpace p Q₀
      refine ⟨Q, ?_⟩
      have hCons : polyCellSet (p :: rest) =
          polyCellSet rest ∩ {x : R3 | inner ℝ p.1 x ≤ p.2} := by
        ext x
        change (∀ q ∈ p :: rest, inner ℝ q.1 x ≤ q.2) ↔
          (∀ q ∈ rest, inner ℝ q.1 x ≤ q.2) ∧ inner ℝ p.1 x ≤ p.2
        simp [and_comm]
      rw [hCons, ← Set.inter_assoc, hQ₀, hQ]
  have hPushSurf : ∀ (K : List (R3 × R3 × R3)) (Ψ Ψ_inv : R3 → R3),
      IsGlobalPLHomeoR3 Ψ Ψ_inv →
      ∃ polys : List (List R3),
        Ψ '' surfCarrier K = ⋃ P ∈ polys, convexHull ℝ {v : R3 | v ∈ P} := by
    intro K Ψ Ψ_inv hPL
    let verts_K : List R3 := K.flatMap surfTriVertList
    let S_K : ℝ := (verts_K.map (fun v : R3 => ‖v‖)).sum
    let R_K : ℝ := S_K + 1
    have hListNonneg : ∀ x ∈ verts_K.map (fun v : R3 => ‖v‖), (0 : ℝ) ≤ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
      exact norm_nonneg v
    have hSK_nn : 0 ≤ S_K := List.sum_nonneg hListNonneg
    have hRK_pos : 0 < R_K := by dsimp only [R_K]; linarith
    have hConvCube : Convex ℝ (closedCube3 R_K) := by
      intro x hx y hy a b ha hb hab i
      have hcoord : (a • x + b • y) i = a * x i + b * y i := rfl
      rw [hcoord]
      calc |a * x i + b * y i|
          ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * R_K + b * R_K :=
            add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
        _ = (a + b) * R_K := by ring
        _ = R_K := by rw [hab, one_mul]
    have hVertSetEq : ∀ t : R3 × R3 × R3,
        surfTriVerts t = {v : R3 | v ∈ surfTriVertList t} := by
      intro t
      ext v
      simp [surfTriVerts, surfTriVertList]
    have hTriSubCube : ∀ t ∈ K, surfTriHull t ⊆ closedCube3 R_K := by
      intro t ht
      change convexHull ℝ (surfTriVerts t) ⊆ closedCube3 R_K
      refine convexHull_min ?_ hConvCube
      rw [hVertSetEq t]
      intro v hv i
      have hv_verts : v ∈ verts_K := List.mem_flatMap.mpr ⟨t, ht, hv⟩
      have hv_le_SK : ‖v‖ ≤ S_K :=
        List.single_le_sum hListNonneg ‖v‖ (List.mem_map.mpr ⟨v, hv_verts, rfl⟩)
      have hcoord : |v i| ≤ ‖v‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      dsimp only [R_K]
      linarith
    obtain ⟨_, cells_K, hPart_K, hAff_K⟩ := (hPL.2.2.2.2 R_K hRK_pos).1
    let Q_cut : PolyCell3 → (R3 × R3 × R3) → List R3 :=
      fun H t => Classical.choose (hCutPolyCell H (surfTriVertList t))
    have hQ_cut : ∀ (H : PolyCell3) (t : R3 × R3 × R3),
        surfTriHull t ∩ polyCellSet H = convexHull ℝ {v : R3 | v ∈ Q_cut H t} := by
      intro H t
      change convexHull ℝ (surfTriVerts t) ∩ polyCellSet H =
        convexHull ℝ {v : R3 | v ∈ Q_cut H t}
      rw [hVertSetEq t]
      exact Classical.choose_spec (hCutPolyCell H (surfTriVertList t))
    let A_cell : Fin cells_K.length → (R3 →ᵃ[ℝ] R3) :=
      fun i => Classical.choose (hAff_K (cells_K[i.val]'i.isLt) (List.getElem_mem _))
    have hEq_cell : ∀ i : Fin cells_K.length,
        Set.EqOn Ψ (A_cell i) (polyCellSet (cells_K[i.val]'i.isLt)) :=
      fun i => Classical.choose_spec (hAff_K (cells_K[i.val]'i.isLt) (List.getElem_mem _))
    let polys : List (List R3) :=
      K.flatMap (fun t =>
        (List.finRange cells_K.length).map (fun i =>
          (Q_cut (cells_K[i.val]'i.isLt) t).map (A_cell i)))
    have hPieceEq : ∀ (t : R3 × R3 × R3) (i : Fin cells_K.length),
        Ψ '' (surfTriHull t ∩ polyCellSet (cells_K[i.val]'i.isLt)) =
          convexHull ℝ {v : R3 | v ∈ (Q_cut (cells_K[i.val]'i.isLt) t).map (A_cell i)} := by
      intro t i
      have hImgEq : Ψ '' (surfTriHull t ∩ polyCellSet (cells_K[i.val]'i.isLt)) =
          (A_cell i) '' (surfTriHull t ∩ polyCellSet (cells_K[i.val]'i.isLt)) :=
        ((hEq_cell i).mono Set.inter_subset_right).image_eq
      have hMapSet : (A_cell i) '' {v : R3 | v ∈ Q_cut (cells_K[i.val]'i.isLt) t} =
          {v : R3 | v ∈ (Q_cut (cells_K[i.val]'i.isLt) t).map (A_cell i)} := by
        ext y
        simp
      rw [hImgEq, hQ_cut, (A_cell i).image_convexHull, hMapSet]
    refine ⟨polys, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx_surf, rfl⟩
      simp only [surfCarrier, Set.mem_iUnion] at hx_surf
      rcases hx_surf with ⟨t, htK, hxt⟩
      have hx_cube : x ∈ closedCube3 R_K := hTriSubCube t htK hxt
      rw [hPart_K.2.2] at hx_cube
      rcases hx_cube with ⟨H, hH_mem, hxH⟩
      rcases List.mem_iff_getElem.mp hH_mem with ⟨idx, hidx, hEqH⟩
      subst hEqH
      let i : Fin cells_K.length := ⟨idx, hidx⟩
      have hy_piece : Ψ x ∈ convexHull ℝ
          {v : R3 | v ∈ (Q_cut (cells_K[i.val]'i.isLt) t).map (A_cell i)} := by
        rw [← hPieceEq t i]
        exact ⟨x, ⟨hxt, hxH⟩, rfl⟩
      have hP_mem : (Q_cut (cells_K[i.val]'i.isLt) t).map (A_cell i) ∈ polys := by
        dsimp only [polys]
        rw [List.mem_flatMap]
        refine ⟨t, htK, ?_⟩
        rw [List.mem_map]
        exact ⟨i, List.mem_finRange i, rfl⟩
      exact Set.mem_biUnion hP_mem hy_piece
    · intro hy
      rcases Set.mem_iUnion₂.mp hy with ⟨P, hP_mem, hyP⟩
      dsimp only [polys] at hP_mem
      rw [List.mem_flatMap] at hP_mem
      rcases hP_mem with ⟨t, htK, hP_map⟩
      rw [List.mem_map] at hP_map
      rcases hP_map with ⟨i, _, rfl⟩
      rw [← hPieceEq t i] at hyP
      rcases hyP with ⟨x, ⟨hxt, _⟩, rfl⟩
      refine ⟨x, ?_, rfl⟩
      simp only [surfCarrier, Set.mem_iUnion]
      exact ⟨t, htK, hxt⟩
  exact ⟨hPLComp, hSplitCube, hPushSurf⟩


theorem piecewise_affine_and_global_pl_homeo_comp : (∀ (X Y : Set R3) (F G : R3 → R3),
      IsPiecewiseAffineMapOn X F →
      Set.InjOn F X →
      Set.MapsTo F X Y →
      IsPiecewiseAffineMapOn Y G →
      IsPiecewiseAffineMapOn X (G ∘ F)) ∧
    (∀ Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv : R3 → R3,
      IsGlobalPLHomeoR3 Ψ₁ Ψ₁_inv →
      IsGlobalPLHomeoR3 Ψ₂ Ψ₂_inv →
      IsGlobalPLHomeoR3 (Ψ₂ ∘ Ψ₁) (Ψ₁_inv ∘ Ψ₂_inv)) :=
by
  classical
  have hCellClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hCellConvex : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hCellAppend : ∀ H₁ H₂ : PolyCell3,
      polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
    intro H₁ H₂
    ext x
    simp only [polyCellSet, List.mem_append, Set.mem_inter_iff]
    change (∀ p, p ∈ H₁ ∨ p ∈ H₂ → inner ℝ p.1 x ≤ p.2) ↔
      (∀ p ∈ H₁, inner ℝ p.1 x ≤ p.2) ∧ (∀ p ∈ H₂, inner ℝ p.1 x ≤ p.2)
    constructor
    · intro h
      exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
    · rintro ⟨h₁, h₂⟩ p (hp₁ | hp₂)
      · exact h₁ p hp₁
      · exact h₂ p hp₂

  have hUnionClosed : ∀ L : List PolyCell3,
      IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x
        simp
      rw [hEq]
      exact isClosed_empty
    | cons H Ls ih =>
      have hEq : {x : R3 | ∃ K ∈ H :: Ls, x ∈ polyCellSet K} =
          polyCellSet H ∪ {x : R3 | ∃ K ∈ Ls, x ∈ polyCellSet K} := by
        ext x
        simp [List.mem_cons]
      rw [hEq]
      exact (hCellClosed H).union ih

  have hEmptyIntUnion : ∀ {A B : Set R3},
      IsClosed A → interior A = ∅ → interior B = ∅ → interior (A ∪ B) = ∅ := by
    intro A B hCA hIA hIB
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    by_cases hSub : interior (A ∪ B) ⊆ A
    · have hzA : z ∈ interior A := interior_maximal hSub isOpen_interior hz
      rw [hIA] at hzA
      exact hzA
    · obtain ⟨w, hw_int, hw_notA⟩ := Set.not_subset.mp hSub
      have hOpenDiff : IsOpen (interior (A ∪ B) \ A) := isOpen_interior.sdiff hCA
      have hSubB : interior (A ∪ B) \ A ⊆ B := by
        intro u hu
        rcases interior_subset hu.1 with huA | huB
        · exact absurd huA hu.2
        · exact huB
      have hwB : w ∈ interior B := interior_maximal hSubB hOpenDiff ⟨hw_int, hw_notA⟩
      rw [hIB] at hwB
      exact hwB

  have hEmptyCellsUnion : ∀ L : List PolyCell3,
      (∀ H ∈ L, interior (polyCellSet H) = ∅) →
      interior {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = ∅ := by
    intro L
    induction L with
    | nil =>
      intro _
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x
        simp
      rw [hEq, interior_empty]
    | cons H Ls ih =>
      intro hEmp
      have hEq : {x : R3 | ∃ K ∈ H :: Ls, x ∈ polyCellSet K} =
          polyCellSet H ∪ {x : R3 | ∃ K ∈ Ls, x ∈ polyCellSet K} := by
        ext x
        simp [List.mem_cons]
      rw [hEq]
      exact hEmptyIntUnion (hCellClosed H) (hEmp H List.mem_cons_self)
        (ih (fun K hK => hEmp K (List.mem_cons_of_mem H hK)))

  have hPartRegClosed : ∀ {X : Set R3} {cells : List PolyCell3},
      IsPolyCellPartition X cells → X ⊆ closure (interior X) := by
    intro X cells hPart x hx
    have hx_ex : x ∈ {z : R3 | ∃ H ∈ cells, z ∈ polyCellSet H} := by
      rwa [← hPart.2.2]
    rcases hx_ex with ⟨H, hH_mem, hxH⟩
    have hSubH : polyCellSet H ⊆ X := by
      intro z hz
      rw [hPart.2.2]
      exact ⟨H, hH_mem, hz⟩
    have hClosEq : closure (interior (polyCellSet H)) = polyCellSet H := by
      rw [(hCellConvex H).closure_interior_eq_closure_of_nonempty_interior (hPart.1 H hH_mem),
        (hCellClosed H).closure_eq]
    have hx_clos : x ∈ closure (interior (polyCellSet H)) := by
      rwa [hClosEq]
    exact closure_mono (interior_mono hSubH) hx_clos

  let keepPred : PolyCell3 → Bool := fun H => decide (interior (polyCellSet H)).Nonempty

  have hFilterNonemptyEq : ∀ {X : Set R3} (L : List PolyCell3),
      X ⊆ closure (interior X) →
      X = {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} →
      X = {x : R3 | ∃ H ∈ L.filter keepPred, x ∈ polyCellSet H} := by
    intro X L hReg hXEq
    let L_pos : List PolyCell3 := L.filter keepPred
    let L_zero : List PolyCell3 := L.filter (fun H => !keepPred H)
    let U_pos : Set R3 := {x : R3 | ∃ H ∈ L_pos, x ∈ polyCellSet H}
    let U_zero : Set R3 := {x : R3 | ∃ H ∈ L_zero, x ∈ polyCellSet H}
    have hClosedPos : IsClosed U_pos := hUnionClosed L_pos
    have hIntZero : interior U_zero = ∅ := by
      apply hEmptyCellsUnion L_zero
      intro H hH
      have hk : (!keepPred H) = true := (List.mem_filter.mp hH).2
      have hk_false : keepPred H = false := by simpa using hk
      have hNotNe : ¬ (interior (polyCellSet H)).Nonempty := by
        dsimp only [keepPred] at hk_false
        exact of_decide_eq_false hk_false
      exact Set.not_nonempty_iff_eq_empty.mp hNotNe
    have hPosSubX : U_pos ⊆ X := by
      intro x hx
      rcases hx with ⟨H, hH_pos, hxH⟩
      rw [hXEq]
      exact ⟨H, List.mem_of_mem_filter hH_pos, hxH⟩
    have hIntXSubPos : interior X ⊆ U_pos := by
      intro z hz
      by_contra hzNotPos
      have hOpenW : IsOpen (interior X \ U_pos) := isOpen_interior.sdiff hClosedPos
      have hWSubZero : interior X \ U_pos ⊆ U_zero := by
        intro u hu
        have huX : u ∈ {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
          rw [← hXEq]
          exact interior_subset hu.1
        rcases huX with ⟨H, hHL, huH⟩
        have hk_false : keepPred H = false := by
          cases hk : keepPred H
          · rfl
          · exfalso
            exact hu.2 ⟨H, List.mem_filter.mpr ⟨hHL, hk⟩, huH⟩
        exact ⟨H, List.mem_filter.mpr ⟨hHL, by simp [hk_false]⟩, huH⟩
      have hzZero : z ∈ interior U_zero :=
        interior_maximal hWSubZero hOpenW ⟨hz, hzNotPos⟩
      rw [hIntZero] at hzZero
      exact hzZero
    have hXSubPos : X ⊆ U_pos := hReg.trans (closure_minimal hIntXSubPos hClosedPos)
    exact Set.Subset.antisymm hXSubPos hPosSubX

  have hPairwiseToFin : ∀ {L : List PolyCell3},
      L.Pairwise (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) →
      ∀ i j : Fin L.length, i ≠ j →
        Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j])) := by
    intro L hPW i j hij
    have hPW_idx := List.pairwise_iff_getElem.mp hPW
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hPW_idx i.val j.val i.isLt j.isLt hlt
    · exact (hPW_idx j.val i.val j.isLt i.isLt hgt).symm

  have hAffineUpgrade : ∀ (A : R3 →ᵃ[ℝ] R3) (S : Set R3),
      (interior S).Nonempty →
      Set.InjOn A S →
      ∃ h_hom : R3 ≃ₜ R3, ∀ x : R3, h_hom x = A x := by
    intro A S ⟨x₀, hx₀⟩ hInjA
    obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    have hInjLin : Function.Injective A.linear := by
      intro v₁ v₂ hLv
      by_contra hne
      let v : R3 := v₁ - v₂
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have hv_norm_ne : ‖v‖ ≠ 0 := ne_of_gt hv_pos
      let t : ℝ := δ / (2 * ‖v‖)
      have ht_pos : 0 < t := div_pos hδ (by linarith)
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have hx₀S : x₀ ∈ S := interior_subset hx₀
      have hx₁S : t • v + x₀ ∈ S := by
        apply interior_subset
        apply hBall
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hcalc : t * ‖v‖ = δ / 2 := by
          dsimp only [t]
          field_simp
        rw [hcalc]
        linarith
      have hAx₁ : A (t • v + x₀) = A x₀ := by
        have hmap : A (t • v + x₀) = A.linear (t • v) + A x₀ := by
          simpa using A.map_vadd x₀ (t • v)
        have hlin0 : A.linear (t • v) = 0 := by
          dsimp only [v]
          rw [map_smul, map_sub, hLv, sub_self, smul_zero]
        rw [hmap, hlin0, zero_add]
      have heq_pts : t • v + x₀ = x₀ := hInjA hx₁S hx₀S hAx₁
      have hsmul0 : t • v = 0 := by simpa using congrArg (· - x₀) heq_pts
      rcases smul_eq_zero.mp hsmul0 with ht0 | hv0
      · exact ht_ne ht0
      · exact hv_ne hv0
    let e_lin : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo A.linear hInjLin
    have hA_eq : ∀ x : R3, A x = e_lin x + A 0 := by
      intro x
      have hmap : A x = A.linear x + A 0 := by simpa using A.map_vadd 0 x
      exact hmap
    let A_inv : R3 → R3 := fun y => e_lin.symm (y - A 0)
    have hContA : Continuous A := A.continuous_of_finiteDimensional
    have hContAinv : Continuous A_inv :=
      (e_lin.symm.toLinearMap.continuous_of_finiteDimensional).comp
        (continuous_id.sub continuous_const)
    refine ⟨{
      toFun := A
      invFun := A_inv
      left_inv := fun x => by
        dsimp only [A_inv]
        rw [hA_eq x, add_sub_cancel_right, e_lin.symm_apply_apply]
      right_inv := fun y => by
        dsimp only [A_inv]
        rw [hA_eq, e_lin.apply_symm_apply, sub_add_cancel]
      continuous_toFun := hContA
      continuous_invFun := hContAinv
    }, fun _ => rfl⟩

  let pullbackCell : (R3 →ᵃ[ℝ] R3) → PolyCell3 → PolyCell3 :=
    fun B K => K.map (fun p => (LinearMap.adjoint B.linear p.1, p.2 - inner ℝ p.1 (B 0)))

  have hPullbackCellSet : ∀ (B : R3 →ᵃ[ℝ] R3) (K : PolyCell3),
      polyCellSet (pullbackCell B K) = B ⁻¹' polyCellSet K := by
    intro B K
    ext x
    have hBx : B x = B.linear x + B 0 := by simpa using B.map_vadd 0 x
    simp only [polyCellSet, pullbackCell, List.mem_map, Set.mem_preimage]
    change (∀ q, (∃ p ∈ K, (LinearMap.adjoint B.linear p.1, p.2 - inner ℝ p.1 (B 0)) = q) →
        inner ℝ q.1 x ≤ q.2) ↔
      (∀ p ∈ K, inner ℝ p.1 (B x) ≤ p.2)
    constructor
    · intro h p hp
      have h1 : inner ℝ (LinearMap.adjoint B.linear p.1) x ≤ p.2 - inner ℝ p.1 (B 0) :=
        h _ ⟨p, hp, rfl⟩
      rw [LinearMap.adjoint_inner_left] at h1
      rw [hBx, inner_add_right]
      linarith
    · rintro h _ ⟨p, hp, rfl⟩
      have h1 : inner ℝ p.1 (B x) ≤ p.2 := h p hp
      rw [hBx, inner_add_right] at h1
      rw [LinearMap.adjoint_inner_left]
      linarith

  have hPairListPW : ∀ {α β : Type} (L : List α) (M : List β),
      L.Pairwise (· ≠ ·) →
      M.Pairwise (· ≠ ·) →
      (L.flatMap (fun i => M.map (fun j => (i, j)))).Pairwise (· ≠ ·) := by
    intro α β L M hL hM
    induction L with
    | nil => simp
    | cons a as ih =>
      rcases List.pairwise_cons.mp hL with ⟨ha, has⟩
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨?_, ih has, ?_⟩
      · rw [List.pairwise_map]
        exact hM.imp (fun hne heq => hne (Prod.mk.inj heq).2)
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases List.mem_map.mp hp₁ with ⟨j₁, _, rfl⟩
        rcases List.mem_flatMap.mp hp₂ with ⟨a', ha', hp₂'⟩
        rcases List.mem_map.mp hp₂' with ⟨j₂, _, rfl⟩
        exact ha a' ha' (Prod.mk.inj heq).1

  have hPAComp : ∀ (X Y : Set R3) (F G : R3 → R3),
      IsPiecewiseAffineMapOn X F →
      Set.InjOn F X →
      Set.MapsTo F X Y →
      IsPiecewiseAffineMapOn Y G →
      IsPiecewiseAffineMapOn X (G ∘ F) := by
    intro X Y F G ⟨hContF, cells_X, hPart_X, hAff_X⟩ hInjF hMaps
      ⟨hContG, cells_Y, hPart_Y, hAff_Y⟩
    have hSubX : ∀ i : Fin cells_X.length, polyCellSet cells_X[i] ⊆ X := by
      intro i x hx
      rw [hPart_X.2.2]
      exact ⟨cells_X[i], List.getElem_mem i.isLt, hx⟩
    let A : Fin cells_X.length → (R3 →ᵃ[ℝ] R3) :=
      fun i => Classical.choose (hAff_X cells_X[i] (List.getElem_mem i.isLt))
    have hEqA : ∀ i : Fin cells_X.length, Set.EqOn F (A i) (polyCellSet cells_X[i]) :=
      fun i => Classical.choose_spec (hAff_X cells_X[i] (List.getElem_mem i.isLt))
    let B : Fin cells_Y.length → (R3 →ᵃ[ℝ] R3) :=
      fun j => Classical.choose (hAff_Y cells_Y[j] (List.getElem_mem j.isLt))
    have hEqB : ∀ j : Fin cells_Y.length, Set.EqOn G (B j) (polyCellSet cells_Y[j]) :=
      fun j => Classical.choose_spec (hAff_Y cells_Y[j] (List.getElem_mem j.isLt))
    have hHomEx : ∀ i : Fin cells_X.length,
        ∃ h_hom : R3 ≃ₜ R3, ∀ x : R3, h_hom x = A i x := by
      intro i
      have hInjAi : Set.InjOn (A i) (polyCellSet cells_X[i]) := by
        intro x₁ hx₁ x₂ hx₂ hAeq
        apply hInjF (hSubX i hx₁) (hSubX i hx₂)
        rw [hEqA i hx₁, hEqA i hx₂]
        exact hAeq
      exact hAffineUpgrade (A i) (polyCellSet cells_X[i])
        (hPart_X.1 cells_X[i] (List.getElem_mem i.isLt)) hInjAi
    let h_hom : Fin cells_X.length → (R3 ≃ₜ R3) :=
      fun i => Classical.choose (hHomEx i)
    have hh_eq : ∀ (i : Fin cells_X.length) (x : R3), h_hom i x = A i x :=
      fun i => Classical.choose_spec (hHomEx i)

    let pairs : List (Fin cells_X.length × Fin cells_Y.length) :=
      (List.finRange cells_X.length).flatMap (fun i =>
        (List.finRange cells_Y.length).map (fun j => (i, j)))
    let rawCell : Fin cells_X.length × Fin cells_Y.length → PolyCell3 :=
      fun p => cells_X[p.1] ++ pullbackCell (A p.1) cells_Y[p.2]

    have hRawSet : ∀ p : Fin cells_X.length × Fin cells_Y.length,
        polyCellSet (rawCell p) =
          polyCellSet cells_X[p.1] ∩ (h_hom p.1) ⁻¹' polyCellSet cells_Y[p.2] := by
      intro p
      dsimp only [rawCell]
      rw [hCellAppend, hPullbackCellSet]
      have hFunEq : (A p.1 : R3 → R3) = h_hom p.1 := by
        funext x
        exact (hh_eq p.1 x).symm
      rw [hFunEq]

    have hPairsPW : pairs.Pairwise (· ≠ ·) :=
      hPairListPW (List.finRange cells_X.length) (List.finRange cells_Y.length)
        (List.nodup_finRange cells_X.length) (List.nodup_finRange cells_Y.length)

    have hRawPW : (pairs.map rawCell).Pairwise (fun H₁ H₂ =>
        Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) := by
      rw [List.pairwise_map]
      refine hPairsPW.imp ?_
      intro p₁ p₂ hp_ne
      by_cases hi : p₁.1 = p₂.1
      · have hj : p₁.2 ≠ p₂.2 := by
          intro hj_eq
          exact hp_ne (Prod.ext hi hj_eq)
        have hSub1 : interior (polyCellSet (rawCell p₁)) ⊆
            (h_hom p₁.1) ⁻¹' interior (polyCellSet cells_Y[p₁.2]) := by
          rw [(h_hom p₁.1).preimage_interior, hRawSet p₁]
          exact interior_mono Set.inter_subset_right
        have hSub2 : interior (polyCellSet (rawCell p₂)) ⊆
            (h_hom p₁.1) ⁻¹' interior (polyCellSet cells_Y[p₂.2]) := by
          rw [hi, (h_hom p₂.1).preimage_interior, hRawSet p₂]
          exact interior_mono Set.inter_subset_right
        exact ((hPart_Y.2.1 p₁.2 p₂.2 hj).preimage (h_hom p₁.1)).mono hSub1 hSub2
      · have hSub1 : interior (polyCellSet (rawCell p₁)) ⊆
            interior (polyCellSet cells_X[p₁.1]) := by
          rw [hRawSet p₁]
          exact interior_mono Set.inter_subset_left
        have hSub2 : interior (polyCellSet (rawCell p₂)) ⊆
            interior (polyCellSet cells_X[p₂.1]) := by
          rw [hRawSet p₂]
          exact interior_mono Set.inter_subset_left
        exact (hPart_X.2.1 p₁.1 p₂.1 hi).mono hSub1 hSub2

    have hUnfiltUnion : X = {x : R3 | ∃ H ∈ pairs.map rawCell, x ∈ polyCellSet H} := by
      ext x
      simp only [List.mem_map]
      change x ∈ X ↔ ∃ H, (∃ p ∈ pairs, rawCell p = H) ∧ x ∈ polyCellSet H
      constructor
      · intro hx
        have hx_ex : x ∈ {z : R3 | ∃ H ∈ cells_X, z ∈ polyCellSet H} := by
          rwa [← hPart_X.2.2]
        rcases hx_ex with ⟨H, hH_mem, hxH⟩
        obtain ⟨i_nat, hi_lt, hH_eq⟩ := List.mem_iff_getElem.mp hH_mem
        let i : Fin cells_X.length := ⟨i_nat, hi_lt⟩
        have hx_i : x ∈ polyCellSet cells_X[i] := by
          change x ∈ polyCellSet cells_X[i_nat]
          rwa [hH_eq]
        have hFx_Y : F x ∈ {y : R3 | ∃ K ∈ cells_Y, y ∈ polyCellSet K} := by
          rw [← hPart_Y.2.2]
          exact hMaps hx
        rcases hFx_Y with ⟨K, hK_mem, hFxK⟩
        obtain ⟨j_nat, hj_lt, hK_eq⟩ := List.mem_iff_getElem.mp hK_mem
        let j : Fin cells_Y.length := ⟨j_nat, hj_lt⟩
        have hFx_j : F x ∈ polyCellSet cells_Y[j] := by
          change F x ∈ polyCellSet cells_Y[j_nat]
          rwa [hK_eq]
        have hp_mem : (i, j) ∈ pairs :=
          List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
            List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
        refine ⟨rawCell (i, j), ⟨(i, j), hp_mem, rfl⟩, ?_⟩
        rw [hRawSet (i, j)]
        refine ⟨hx_i, ?_⟩
        change h_hom i x ∈ polyCellSet cells_Y[j]
        rw [hh_eq i x, ← hEqA i hx_i]
        exact hFx_j
      · rintro ⟨_, ⟨p, _, rfl⟩, hx_raw⟩
        rw [hRawSet p] at hx_raw
        exact hSubX p.1 hx_raw.1

    let good_pairs := pairs.filter (keepPred ∘ rawCell)
    let cells_comp := good_pairs.map rawCell
    have hCompEqFilter : cells_comp = (pairs.map rawCell).filter keepPred :=
      List.filter_map.symm

    refine ⟨hContG.comp hContF hMaps, cells_comp, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      rw [hCompEqFilter] at hH
      exact of_decide_eq_true (List.mem_filter.mp hH).2
    · rw [hCompEqFilter]
      exact hPairwiseToFin (hRawPW.filter keepPred)
    · rw [hCompEqFilter]
      exact hFilterNonemptyEq (pairs.map rawCell) (hPartRegClosed hPart_X) hUnfiltUnion
    · intro H hH
      rcases List.mem_map.mp hH with ⟨p, _, rfl⟩
      refine ⟨(B p.2).comp (A p.1), ?_⟩
      intro x hx
      rw [hRawSet p] at hx
      have hx_A : A p.1 x ∈ polyCellSet cells_Y[p.2] := by
        have h1 : h_hom p.1 x ∈ polyCellSet cells_Y[p.2] := hx.2
        rwa [hh_eq p.1 x] at h1
      change G (F x) = B p.2 (A p.1 x)
      rw [hEqA p.1 hx.1, hEqB p.2 hx_A]

  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    have hClosed : IsClosed (closedCube3 B) := by
      have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
        ext x
        simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i =>
        isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).abs) continuous_const
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) hClosed ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M := le_max_right B 0
    have hBM : B ≤ M := le_max_left B 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := by
      intro i
      have hi : |x i| ≤ M := le_trans (hx i) hBM
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  have hCubeComp : ∀ (Φ₁ Φ₁_inv Φ₂ : R3 → R3) (R : ℝ),
      0 < R →
      Continuous Φ₁ →
      (∀ x : R3, Φ₁_inv (Φ₁ x) = x) →
      IsPiecewiseAffineMapOn (closedCube3 R) Φ₁ →
      (∀ R' : ℝ, 0 < R' → IsPiecewiseAffineMapOn (closedCube3 R') Φ₂) →
      IsPiecewiseAffineMapOn (closedCube3 R) (Φ₂ ∘ Φ₁) := by
    intro Φ₁ Φ₁_inv Φ₂ R hR hC₁ hL₁ hPA₁ hPA₂
    obtain ⟨M, hM⟩ := ((hCompactCube R).image hC₁).isBounded.exists_norm_le
    let R' : ℝ := max M 0 + 1
    have hR' : 0 < R' := by
      dsimp only [R']
      linarith [le_max_right M 0]
    have hMaps : Set.MapsTo Φ₁ (closedCube3 R) (closedCube3 R') := by
      intro x hx i
      have hnorm : ‖Φ₁ x‖ ≤ M := hM (Φ₁ x) (Set.mem_image_of_mem Φ₁ hx)
      have hcoord : |(Φ₁ x) i| ≤ ‖Φ₁ x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (Φ₁ x) i
      have hM_le : M ≤ max M 0 := le_max_left M 0
      dsimp only [R']
      linarith
    have hInj : Set.InjOn Φ₁ (closedCube3 R) :=
      (Function.LeftInverse.injective hL₁).injOn
    exact hPAComp (closedCube3 R) (closedCube3 R') Φ₁ Φ₂ hPA₁ hInj hMaps (hPA₂ R' hR')

  refine ⟨hPAComp, ?_⟩
  intro Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv ⟨hC₁, hC₁_inv, hL₁, hR₁, hPA₁⟩ ⟨hC₂, hC₂_inv, hL₂, hR₂, hPA₂⟩
  refine ⟨hC₂.comp hC₁, hC₁_inv.comp hC₂_inv, ?_, ?_, ?_⟩
  · intro x
    dsimp only [Function.comp_apply]
    rw [hL₂ (Ψ₁ x), hL₁ x]
  · intro y
    dsimp only [Function.comp_apply]
    rw [hR₁ (Ψ₂_inv y), hR₂ y]
  · intro R hR
    exact ⟨hCubeComp Ψ₁ Ψ₁_inv Ψ₂ R hR hC₁ hL₁ (hPA₁ R hR).1 (fun R' hR' => (hPA₂ R' hR').1),
      hCubeComp Ψ₂_inv Ψ₂ Ψ₁_inv R hR hC₂_inv hR₂ (hPA₂ R hR).2 (fun R' hR' => (hPA₁ R' hR').2)⟩

