import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part145

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2c_psd_slanted_prism_tiling_and_wall_inter {N₂ : ℕ}
    (tris₂ : List (CombTri N₂))
    (cyc₂_m cyc₂_p : List (Fin N₂))
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
    (usOf : Fin N₂ → List (Fin N₂))
    (shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ)
    (mBotZ : Fin N₂ → Fin N₂ → Bool → ℝ)
    (hStrip : IsCut2EPeriodicStripGeom tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂)
    (hBase : IsCut2CPSDBaseFan tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ usOf shOf)
    (hmBot :
      let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap
      ∀ u : Fin N₂, ∀ i : Fin (usOf u).length, ∀ b : Bool,
        let v := (usOf u)[i.val]'i.isLt
        let B := cut2eAddZ1 (pFund v) (shOf u i)
        (((u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir) →
          |mBotZ u v b - ((pFund u).2 + B.2) / 2| < (1 / 64) * |B.2 - (pFund u).2| ∧
          mBotZ v u b = mBotZ u v b - (shOf u i : ℝ)) ∧
        (((u, v) ∉ bdryDir ∧ (v, u) ∉ bdryDir) → mBotZ u v b = ((pFund u).2 + B.2) / 2)) :
    (∀ b : Bool, ∀ x : R3, x 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) → x 1 ∈ Set.Icc (0 : ℝ) 1 →
      ∃ u : Fin N₂, ∃ k : ℤ,
        let Q_u := List.ofFn (fun i : Fin (usOf u).length =>
          cut2eAddZ1 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i))
        let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
        cut2cShiftZ (-k) x ∈
          cut2cSlantedCupModelSet (pFund u) (usOf u) Q_u (fun v => mBotZ u v b) isInt) ∧
    (∀ b : Bool, ∀ (u₁ u₂ : Fin N₂) (k₁ k₂ : ℤ), (u₁, k₁) ≠ (u₂, k₂) →
      let Q₁ := List.ofFn (fun i : Fin (usOf u₁).length =>
        cut2eAddZ1 (pFund ((usOf u₁)[i.val]'i.isLt)) (shOf u₁ i))
      let Q₂ := List.ofFn (fun i : Fin (usOf u₂).length =>
        cut2eAddZ1 (pFund ((usOf u₂)[i.val]'i.isLt)) (shOf u₂ i))
      let M₁ := cut2cSlantedCupModelSet (pFund u₁) (usOf u₁) Q₁
        (fun v => mBotZ u₁ v b) (decide (u₁ ∉ cyc₂_m ∧ u₁ ∉ cyc₂_p))
      let M₂ := cut2cSlantedCupModelSet (pFund u₂) (usOf u₂) Q₂
        (fun v => mBotZ u₂ v b) (decide (u₂ ∉ cyc₂_m ∧ u₂ ∉ cyc₂_p))
      Disjoint (interior (cut2cShiftZ k₁ '' M₁)) (interior (cut2cShiftZ k₂ '' M₂)) ∧
      ∀ x : R3, cut2cShiftZ (-k₁) x ∈ M₁ → cut2cShiftZ (-k₂) x ∈ M₂ →
        ∀ hlen₁ : Q₁.length = (usOf u₁).length,
        ∃ i : Fin (usOf u₁).length,
          (usOf u₁)[i.val]'i.isLt = u₂ ∧
          k₂ = k₁ + shOf u₁ i ∧
          cut2cShiftZ (-k₁) x ∈ cut2cDualWallSet (pFund u₁) (usOf u₁) Q₁
            (fun v => mBotZ u₁ v b) (decide (u₁ ∉ cyc₂_m ∧ u₁ ∉ cyc₂_p)) i hlen₁) :=
by
  obtain ⟨hAnn, hpFundInj, hpFundBds, hpFundM, hpFundP, hTriEdges, hTriInter, hTriCover⟩ := hStrip
  obtain ⟨_, _, _, hTriDist, _⟩ := hAnn
  obtain ⟨hLiftInj, hFanLink, hFanSymm, hFanTri⟩ := hBase
  
  have hR3Ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2; ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hConv3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (V₀ V₁ V₂ z : E),
      z ∈ convexHull ℝ ({V₀, V₁, V₂} : Set E) ↔
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          z = w₀ • V₀ + w₁ • V₁ + w₂ • V₂ := by
    intro E _ _ V₀ V₁ V₂ z
    constructor
    · intro hz
      let S : Set E := {u | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
        w₀ + w₁ + w₂ = 1 ∧ u = w₀ • V₀ + w₁ • V₁ + w₂ • V₂}
      have hsub : ({V₀, V₁, V₂} : Set E) ⊆ S := by
        intro u hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hconv : Convex ℝ S := by
        rintro x ⟨x0, x1, x2, hx0, hx1, hx2, hxs, rfl⟩ y ⟨y0, y1, y2, hy0, hy1, hy2, hys, rfl⟩
          a b ha hb hab
        refine ⟨a * x0 + b * y0, a * x1 + b * y1, a * x2 + b * y2,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        simp only [smul_add, add_smul, smul_smul]
        abel
      exact convexHull_min hsub hconv hz
    · rintro ⟨w₀, w₁, w₂, hw0, hw1, hw2, hws, rfl⟩
      let C := convexHull ℝ ({V₀, V₁, V₂} : Set E)
      have hC : Convex ℝ C := convex_convexHull ℝ _
      have hV0 : V₀ ∈ C := subset_convexHull ℝ _ (by simp)
      have hV1 : V₁ ∈ C := subset_convexHull ℝ _ (by simp)
      have hV2 : V₂ ∈ C := subset_convexHull ℝ _ (by simp)
      rcases le_or_gt (w₁ + w₂) 0 with hle | hgt
      · have hw1' : w₁ = 0 := by linarith
        have hw2' : w₂ = 0 := by linarith
        have hw0' : w₀ = 1 := by linarith
        rw [hw0', hw1', hw2']; simp; exact hV0
      · let s := w₁ + w₂
        have hy : (w₁ / s) • V₁ + (w₂ / s) • V₂ ∈ C :=
          hC hV1 hV2 (div_nonneg hw1 hgt.le) (div_nonneg hw2 hgt.le)
            (by rw [← add_div, div_self hgt.ne'])
        have heq : w₀ • V₀ + w₁ • V₁ + w₂ • V₂ =
            w₀ • V₀ + s • ((w₁ / s) • V₁ + (w₂ / s) • V₂) := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hgt.ne',
            mul_div_cancel₀ _ hgt.ne', add_assoc]
        rw [heq]
        exact hC hV0 hy hw0 hgt.le (by dsimp [s]; linarith)
  have hConv4 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (V₀ V₁ V₂ V₃ z : E),
      z ∈ convexHull ℝ ({V₀, V₁, V₂, V₃} : Set E) ↔
        ∃ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧
          w₀ + w₁ + w₂ + w₃ = 1 ∧ z = w₀ • V₀ + w₁ • V₁ + w₂ • V₂ + w₃ • V₃ := by
    intro E _ _ V₀ V₁ V₂ V₃ z
    constructor
    · intro hz
      let S : Set E := {u | ∃ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧
        w₀ + w₁ + w₂ + w₃ = 1 ∧ u = w₀ • V₀ + w₁ • V₁ + w₂ • V₂ + w₃ • V₃}
      have hsub : ({V₀, V₁, V₂, V₃} : Set E) ⊆ S := by
        intro u hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hconv : Convex ℝ S := by
        rintro x ⟨x0, x1, x2, x3, hx0, hx1, hx2, hx3, hxs, rfl⟩
          y ⟨y0, y1, y2, y3, hy0, hy1, hy2, hy3, hys, rfl⟩ a b ha hb hab
        refine ⟨a * x0 + b * y0, a * x1 + b * y1, a * x2 + b * y2, a * x3 + b * y3,
          by positivity, by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        simp only [smul_add, add_smul, smul_smul]
        abel
      exact convexHull_min hsub hconv hz
    · rintro ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hws, rfl⟩
      let C := convexHull ℝ ({V₀, V₁, V₂, V₃} : Set E)
      have hC : Convex ℝ C := convex_convexHull ℝ _
      have hV0 : V₀ ∈ C := subset_convexHull ℝ _ (by simp)
      rcases le_or_gt (w₁ + w₂ + w₃) 0 with hle | hgt
      · have hw1' : w₁ = 0 := by linarith
        have hw2' : w₂ = 0 := by linarith
        have hw3' : w₃ = 0 := by linarith
        have hw0' : w₀ = 1 := by linarith
        rw [hw0', hw1', hw2', hw3']; simp; exact hV0
      · let s := w₁ + w₂ + w₃
        have hy3 : (w₁ / s) • V₁ + (w₂ / s) • V₂ + (w₃ / s) • V₃ ∈
            convexHull ℝ ({V₁, V₂, V₃} : Set E) :=
          (hConv3 V₁ V₂ V₃ _).mpr ⟨w₁ / s, w₂ / s, w₃ / s,
            div_nonneg hw1 hgt.le, div_nonneg hw2 hgt.le, div_nonneg hw3 hgt.le,
            by rw [← add_div, ← add_div, div_self hgt.ne'], rfl⟩
        have hy : (w₁ / s) • V₁ + (w₂ / s) • V₂ + (w₃ / s) • V₃ ∈ C :=
          convexHull_mono (by intro u hu; simp at hu ⊢; tauto) hy3
        have heq' : w₀ • V₀ + w₁ • V₁ + w₂ • V₂ + w₃ • V₃ =
            w₀ • V₀ + s • ((w₁ / s) • V₁ + (w₂ / s) • V₂ + (w₃ / s) • V₃) := by
          rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
            mul_div_cancel₀ _ hgt.ne', mul_div_cancel₀ _ hgt.ne', mul_div_cancel₀ _ hgt.ne']
          abel
        rw [heq']
        exact hC hV0 hy hw0 hgt.le (by dsimp [s]; linarith)
  
  let cramer₁ (P₀ P₁ P₂ q : ℝ × ℝ) : ℝ :=
    det2D (q - P₀) (P₂ - P₀) / det2D (P₁ - P₀) (P₂ - P₀)
  let cramer₂ (P₀ P₁ P₂ q : ℝ × ℝ) : ℝ :=
    det2D (P₁ - P₀) (q - P₀) / det2D (P₁ - P₀) (P₂ - P₀)
  let cramer₀ (P₀ P₁ P₂ q : ℝ × ℝ) : ℝ :=
    1 - cramer₁ P₀ P₁ P₂ q - cramer₂ P₀ P₁ P₂ q
  have hCramerRec : ∀ (P₀ P₁ P₂ q : ℝ × ℝ), det2D (P₁ - P₀) (P₂ - P₀) ≠ 0 →
      cramer₀ P₀ P₁ P₂ q • P₀ + cramer₁ P₀ P₁ P₂ q • P₁ + cramer₂ P₀ P₁ P₂ q • P₂ = q := by
    intro P₀ P₁ P₂ q hD
    ext <;> {
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      dsimp only [cramer₀, cramer₁, cramer₂]
      field_simp [hD]
      simp only [det2D, Prod.fst_sub, Prod.snd_sub]
      ring
    }
  have hCramerUniq : ∀ (P₀ P₁ P₂ q : ℝ × ℝ) (c₀ c₁ c₂ : ℝ),
      det2D (P₁ - P₀) (P₂ - P₀) ≠ 0 →
      c₀ + c₁ + c₂ = 1 →
      c₀ • P₀ + c₁ • P₁ + c₂ • P₂ = q →
      cramer₀ P₀ P₁ P₂ q = c₀ ∧ cramer₁ P₀ P₁ P₂ q = c₁ ∧ cramer₂ P₀ P₁ P₂ q = c₂ := by
    intro P₀ P₁ P₂ q c₀ c₁ c₂ hD hcs hceq
    have hc0_eq : c₀ = 1 - c₁ - c₂ := by linarith
    have hq1 : q.1 = (1 - c₁ - c₂) * P₀.1 + c₁ * P₁.1 + c₂ * P₂.1 := by
      have h1 := congrArg Prod.fst hceq
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
      rw [← h1, hc0_eq]
    have hq2 : q.2 = (1 - c₁ - c₂) * P₀.2 + c₁ * P₁.2 + c₂ * P₂.2 := by
      have h2 := congrArg Prod.snd hceq
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
      rw [← h2, hc0_eq]
    have hc1 : cramer₁ P₀ P₁ P₂ q = c₁ := by
      dsimp only [cramer₁]
      have hd1 : det2D (q - P₀) (P₂ - P₀) = c₁ * det2D (P₁ - P₀) (P₂ - P₀) := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub, hq1, hq2]; ring
      rw [hd1, mul_div_cancel_right₀ _ hD]
    have hc2 : cramer₂ P₀ P₁ P₂ q = c₂ := by
      dsimp only [cramer₂]
      have hd2 : det2D (P₁ - P₀) (q - P₀) = c₂ * det2D (P₁ - P₀) (P₂ - P₀) := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub, hq1, hq2]; ring
      rw [hd2, mul_div_cancel_right₀ _ hD]
    refine ⟨?_, hc1, hc2⟩
    dsimp only [cramer₀]; linarith
  
  let halfWedgeSet (P₀ P₁ P₂ : ℝ × ℝ) (α : ℝ) : Set R3 :=
    let O_0 := cut2cMkColPt 0 P₀
    let O_1 := cut2cMkColPt 1 P₀
    let c_T := (1 / 3 : ℝ) • P₀ + (1 / 3 : ℝ) • P₁ + (1 / 3 : ℝ) • P₂
    let m_0 := cut2cMkColPt 0 ((1 / 2 : ℝ) • P₀ + (1 / 2 : ℝ) • P₁)
    let m_1 := cut2cMkColPt 1 ((1 - α) • P₀ + α • P₁)
    let C_0 := cut2cMkColPt 0 c_T
    let C_1 := cut2cMkColPt 1 c_T
    convexHull ℝ ({O_0, O_1, m_1, C_1} : Set R3) ∪
    convexHull ℝ ({O_0, m_0, C_1, m_1} : Set R3) ∪
    convexHull ℝ ({O_0, m_0, C_0, C_1} : Set R3)
  have hHalfWedgeFwd : ∀ (P₀ P₁ P₂ : ℝ × ℝ) (α : ℝ) (x : R3),
      det2D (P₁ - P₀) (P₂ - P₀) ≠ 0 → 1 / 3 < α → α < 2 / 3 →
      x ∈ halfWedgeSet P₀ P₁ P₂ α →
      let q := (x 0, x 2)
      let τ := x 1
      let lam0 := cramer₀ P₀ P₁ P₂ q
      let lam1 := cramer₁ P₀ P₁ P₂ q
      let lam2 := cramer₂ P₀ P₁ P₂ q
      let c_T := (1 / 3 : ℝ) • P₀ + (1 / 3 : ℝ) • P₁ + (1 / 3 : ℝ) • P₂
      (0 ≤ τ ∧ τ ≤ 1) ∧
      (1 / 3 ≤ lam0 ∧ 0 ≤ lam1 ∧ 0 ≤ lam2 ∧ lam2 ≤ lam0 ∧ lam2 ≤ lam1) ∧
      (1 / 3 ≤ lam2 → x = (1 - τ) • cut2cMkColPt 0 c_T + τ • cut2cMkColPt 1 c_T) ∧
      (3 * lam2 ≤ τ → lam1 - lam2 ≤ α * (τ - 3 * lam2) + (1 - τ) / 2) ∧
      (τ ≤ 3 * lam2 → lam1 - lam2 ≤ (1 - 3 * lam2) / 2) := by
    intro P₀ P₁ P₂ α x hD hα_lo hα_hi hx
    dsimp only
    rcases hx with (hx1 | hx2) | hx3
    · obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hws, hxeq⟩ := (hConv4 _ _ _ _ x).mp hx1
      have hτ : x 1 = w₁ + w₂ + w₃ := by
        rw [hxeq]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk1]
        ring
      have hq : (w₀ + w₁ + (1 - α) * w₂ + (1 / 3 : ℝ) * w₃) • P₀ +
          (α * w₂ + (1 / 3 : ℝ) * w₃) • P₁ + ((1 / 3 : ℝ) * w₃) • P₂ = (x 0, x 2) := by
        have hx0 := congrArg (fun z : R3 => z 0) hxeq
        have hx2 := congrArg (fun z : R3 => z 2) hxeq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk0, hMk2,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hx0 hx2
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; rw [hx0]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rw [hx2]; ring
      obtain ⟨hlam0, hlam1, hlam2⟩ := hCramerUniq P₀ P₁ P₂ (x 0, x 2) _ _ _ hD (by linarith) hq
      refine ⟨⟨by linarith, by linarith⟩,
        ⟨by nlinarith, by nlinarith, by linarith, by nlinarith, by nlinarith⟩,
        ?_, fun hle => by nlinarith, fun hle => by nlinarith⟩
      intro hlam2_ge
      have hw3_eq : w₃ = 1 := by linarith
      have hw0_eq : w₀ = 0 := by linarith
      have hw1_eq : w₁ = 0 := by linarith
      have hw2_eq : w₂ = 0 := by linarith
      rw [hτ, hxeq, hw0_eq, hw1_eq, hw2_eq, hw3_eq]
      apply hR3Ext <;> {
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk0, hMk1, hMk2]
        ring
      }
    · obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hws, hxeq⟩ := (hConv4 _ _ _ _ x).mp hx2
      have hτ : x 1 = w₂ + w₃ := by
        rw [hxeq]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk1]
        ring
      have hq : (w₀ + (1 / 2 : ℝ) * w₁ + (1 / 3 : ℝ) * w₂ + (1 - α) * w₃) • P₀ +
          ((1 / 2 : ℝ) * w₁ + (1 / 3 : ℝ) * w₂ + α * w₃) • P₁ +
          ((1 / 3 : ℝ) * w₂) • P₂ = (x 0, x 2) := by
        have hx0 := congrArg (fun z : R3 => z 0) hxeq
        have hx2 := congrArg (fun z : R3 => z 2) hxeq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk0, hMk2,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hx0 hx2
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; rw [hx0]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rw [hx2]; ring
      obtain ⟨hlam0, hlam1, hlam2⟩ := hCramerUniq P₀ P₁ P₂ (x 0, x 2) _ _ _ hD (by linarith) hq
      refine ⟨⟨by linarith, by linarith⟩,
        ⟨by nlinarith, by nlinarith, by linarith, by nlinarith, by nlinarith⟩,
        ?_, fun hle => by nlinarith, fun hle => by nlinarith⟩
      intro hlam2_ge
      have hw2_eq : w₂ = 1 := by linarith
      have hw0_eq : w₀ = 0 := by linarith
      have hw1_eq : w₁ = 0 := by linarith
      have hw3_eq : w₃ = 0 := by linarith
      rw [hτ, hxeq, hw0_eq, hw1_eq, hw2_eq, hw3_eq]
      apply hR3Ext <;> {
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk0, hMk1, hMk2]
        ring
      }
    · obtain ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hws, hxeq⟩ := (hConv4 _ _ _ _ x).mp hx3
      have hτ : x 1 = w₃ := by
        rw [hxeq]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk1]
        ring
      have hq : (w₀ + (1 / 2 : ℝ) * w₁ + (1 / 3 : ℝ) * (w₂ + w₃)) • P₀ +
          ((1 / 2 : ℝ) * w₁ + (1 / 3 : ℝ) * (w₂ + w₃)) • P₁ +
          ((1 / 3 : ℝ) * (w₂ + w₃)) • P₂ = (x 0, x 2) := by
        have hx0 := congrArg (fun z : R3 => z 0) hxeq
        have hx2 := congrArg (fun z : R3 => z 2) hxeq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk0, hMk2,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hx0 hx2
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; rw [hx0]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rw [hx2]; ring
      obtain ⟨hlam0, hlam1, hlam2⟩ := hCramerUniq P₀ P₁ P₂ (x 0, x 2) _ _ _ hD (by linarith) hq
      refine ⟨⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
        ?_, fun hle => by nlinarith, fun hle => by linarith⟩
      intro hlam2_ge
      have hw0_eq : w₀ = 0 := by linarith
      have hw1_eq : w₁ = 0 := by linarith
      have hw2_eq : w₂ = 1 - w₃ := by linarith
      rw [hτ, hxeq, hw0_eq, hw1_eq, hw2_eq]
      apply hR3Ext <;> {
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk0, hMk1, hMk2]
        ring
      }
  have hHalfWedgeConv : ∀ (P₀ P₁ P₂ : ℝ × ℝ) (α : ℝ) (x : R3) (μ₀ μ₁ μ_c : ℝ),
      0 < α → 0 ≤ x 1 → x 1 ≤ 1 →
      0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ_c → μ₀ + μ₁ + μ_c = 1 →
      (x 0, x 2) = μ₀ • P₀ + μ₁ • P₁ + μ_c • ((1 / 3 : ℝ) • P₀ + (1 / 3 : ℝ) • P₁ + (1 / 3 : ℝ) • P₂) →
      ((μ_c ≤ x 1 ∧ μ₁ ≤ α * (x 1 - μ_c) + (1 - x 1) / 2) ∨
       (x 1 ≤ μ_c ∧ μ₁ ≤ (1 - μ_c) / 2)) →
      x ∈ halfWedgeSet P₀ P₁ P₂ α := by
    intro P₀ P₁ P₂ α x μ₀ μ₁ μ_c hα hx1_lo hx1_hi hμ0 hμ1 hμc hμs hq hbd
    have hμ0_eq : μ₀ = 1 - μ₁ - μ_c := by linarith
    have hx0 : x 0 = (1 - μ₁ - μ_c) * P₀.1 + μ₁ * P₁.1 + μ_c * ((1 / 3 : ℝ) * P₀.1 + (1 / 3 : ℝ) * P₁.1 + (1 / 3 : ℝ) * P₂.1) := by
      have h := congrArg Prod.fst hq
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h; rw [h, hμ0_eq]
    have hx2 : x 2 = (1 - μ₁ - μ_c) * P₀.2 + μ₁ * P₁.2 + μ_c * ((1 / 3 : ℝ) * P₀.2 + (1 / 3 : ℝ) * P₁.2 + (1 / 3 : ℝ) * P₂.2) := by
      have h := congrArg Prod.snd hq
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h; rw [h, hμ0_eq]
    rcases hbd with ⟨hμc_le, hμ1_le⟩ | ⟨hx1_le, hμ1_le⟩
    · rcases le_or_gt μ₁ (α * (x 1 - μ_c)) with hsub | hsup
      · left; left
        refine (hConv4 _ _ _ _ x).mpr ⟨1 - x 1, x 1 - μ_c - μ₁ / α, μ₁ / α, μ_c,
          by linarith, ?_, div_nonneg hμ1 hα.le, hμc, by linarith, ?_⟩
        · have : μ₁ / α ≤ x 1 - μ_c := (div_le_iff₀ hα).mpr (by linarith)
          linarith
        · apply hR3Ext
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk0,
              Prod.fst_add, Prod.smul_fst, hx0]
            field_simp [hα.ne']; ring
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk1]; ring
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk2,
              Prod.snd_add, Prod.smul_snd, hx2]
            field_simp [hα.ne']; ring
      · left; right
        refine (hConv4 _ _ _ _ x).mpr ⟨1 - x 1 - 2 * (μ₁ - α * (x 1 - μ_c)),
          2 * (μ₁ - α * (x 1 - μ_c)), μ_c, x 1 - μ_c,
          by linarith, by linarith, hμc, by linarith, by ring, ?_⟩
        apply hR3Ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk0,
            Prod.fst_add, Prod.smul_fst, hx0]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk1]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk2,
            Prod.snd_add, Prod.smul_snd, hx2]; ring
    · right
      refine (hConv4 _ _ _ _ x).mpr ⟨1 - μ_c - 2 * μ₁, 2 * μ₁, μ_c - x 1, x 1,
        by linarith, by linarith, by linarith, hx1_lo, by ring, ?_⟩
      apply hR3Ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk0,
          Prod.fst_add, Prod.smul_fst, hx0]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk1]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk2,
          Prod.snd_add, Prod.smul_snd, hx2]; ring
  have hHalfWedgeWall : ∀ (P₀ P₁ P₂ : ℝ × ℝ) (α : ℝ) (x : R3) (μ₀ μ₁ μ_c : ℝ),
      0 ≤ x 1 → x 1 ≤ 1 →
      0 ≤ μ₀ → 0 ≤ μ_c → μ₀ + μ₁ + μ_c = 1 →
      (x 0, x 2) = μ₀ • P₀ + μ₁ • P₁ + μ_c • ((1 / 3 : ℝ) • P₀ + (1 / 3 : ℝ) • P₁ + (1 / 3 : ℝ) • P₂) →
      ((μ_c ≤ x 1 ∧ μ₁ = α * (x 1 - μ_c) + (1 - x 1) / 2) ∨
       (x 1 ≤ μ_c ∧ μ₁ = (1 - μ_c) / 2)) →
      let c_T := (1 / 3 : ℝ) • P₀ + (1 / 3 : ℝ) • P₁ + (1 / 3 : ℝ) • P₂
      let m_0 := cut2cMkColPt 0 ((1 / 2 : ℝ) • P₀ + (1 / 2 : ℝ) • P₁)
      let m_1 := cut2cMkColPt 1 ((1 - α) • P₀ + α • P₁)
      let C_0 := cut2cMkColPt 0 c_T
      let C_1 := cut2cMkColPt 1 c_T
      x ∈ convexHull ℝ ({m_0, C_0, C_1} : Set R3) ∪ convexHull ℝ ({m_0, C_1, m_1} : Set R3) := by
    intro P₀ P₁ P₂ α x μ₀ μ₁ μ_c hx1_lo hx1_hi hμ0 hμc hμs hq hwall
    have hμ0_eq : μ₀ = 1 - μ₁ - μ_c := by linarith
    have hx0 : x 0 = (1 - μ₁ - μ_c) * P₀.1 + μ₁ * P₁.1 + μ_c * ((1 / 3 : ℝ) * P₀.1 + (1 / 3 : ℝ) * P₁.1 + (1 / 3 : ℝ) * P₂.1) := by
      have h := congrArg Prod.fst hq
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h; rw [h, hμ0_eq]
    have hx2 : x 2 = (1 - μ₁ - μ_c) * P₀.2 + μ₁ * P₁.2 + μ_c * ((1 / 3 : ℝ) * P₀.2 + (1 / 3 : ℝ) * P₁.2 + (1 / 3 : ℝ) * P₂.2) := by
      have h := congrArg Prod.snd hq
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h; rw [h, hμ0_eq]
    rcases hwall with ⟨hμc_le, hμ1_eq⟩ | ⟨hx1_le, hμ1_eq⟩
    · right
      refine (hConv3 _ _ _ x).mpr ⟨1 - x 1, μ_c, x 1 - μ_c, by linarith, hμc, by linarith, by ring, ?_⟩
      apply hR3Ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk0,
          Prod.fst_add, Prod.smul_fst, hx0, hμ1_eq]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk1]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk2,
          Prod.snd_add, Prod.smul_snd, hx2, hμ1_eq]; ring
    · left
      refine (hConv3 _ _ _ x).mpr ⟨1 - μ_c, μ_c - x 1, x 1, by linarith, by linarith, hx1_lo, by ring, ?_⟩
      apply hR3Ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk0,
          Prod.fst_add, Prod.smul_fst, hx0, hμ1_eq]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk1]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cut2cMkColPt, hMk2,
          Prod.snd_add, Prod.smul_snd, hx2, hμ1_eq]; ring
  
  have hTriClosed : ∀ A B C : R3, IsClosed (convexHull ℝ ({A, B, C} : Set R3)) := by
    intro A B C
    let φ : ℝ × ℝ → R3 := fun p => (1 - p.1) • A + p.1 • ((1 - p.2) • B + p.2 • C)
    have hφ_cont : Continuous φ := by
      dsimp [φ]
      exact ((continuous_const.sub continuous_fst).smul continuous_const).add
        (continuous_fst.smul (((continuous_const.sub continuous_snd).smul continuous_const).add
          (continuous_snd.smul continuous_const)))
    let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have himg : φ '' K = convexHull ℝ ({A, B, C} : Set R3) := by
      ext z; constructor
      · rintro ⟨⟨t, s⟩, ⟨⟨ht0, ht1⟩, ⟨hs0, hs1⟩⟩, rfl⟩
        refine (hConv3 A B C _).mpr ⟨1 - t, t * (1 - s), t * s,
          by linarith, by nlinarith, by nlinarith, by ring, ?_⟩
        simp only [φ, smul_add, smul_smul]; abel
      · intro hz
        obtain ⟨w₀, w₁, w₂, hw0, hw1, hw2, hws, rfl⟩ := (hConv3 A B C z).mp hz
        rcases le_or_gt (w₁ + w₂) 0 with hle | hgt
        · have hw1' : w₁ = 0 := by linarith
          have hw2' : w₂ = 0 := by linarith
          have hw0' : w₀ = 1 := by linarith
          exact ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
            by simp [φ, hw0', hw1', hw2']⟩
        · let t := w₁ + w₂
          let s := w₂ / t
          have hw0_eq : w₀ = 1 - w₁ - w₂ := by linarith
          refine ⟨(t, s), ⟨⟨hgt.le, by linarith⟩,
            ⟨div_nonneg hw2 hgt.le, (div_le_one hgt).mpr (by linarith)⟩⟩, ?_⟩
          apply hR3Ext <;> {
            simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw0_eq]
            dsimp only [s, t]
            field_simp [hgt.ne']
            ring
          }
    rw [← himg]
    exact (hK.image hφ_cont).isClosed
  have hNoBall1 : ∀ (A B C y : R3) (r : ℝ), 0 < r →
      ¬ (Metric.ball y r ⊆ convexHull ℝ ({A, B, C} : Set R3)) := by
    intro A B C y r hr hsub
    let u := B - A
    let v := C - A
    let wx := u 1 * v 2 - u 2 * v 1
    let wy := u 2 * v 0 - u 0 * v 2
    let wz := u 0 * v 1 - u 1 * v 0
    have hexN : ∃ nx ny nz : ℝ, 0 < nx ^ 2 + ny ^ 2 + nz ^ 2 ∧
        nx * u 0 + ny * u 1 + nz * u 2 = 0 ∧ nx * v 0 + ny * v 1 + nz * v 2 = 0 := by
      by_cases hw : wx ^ 2 + wy ^ 2 + wz ^ 2 ≠ 0
      · exact ⟨wx, wy, wz, lt_of_le_of_ne (by positivity) hw.symm,
          by dsimp [wx, wy, wz]; ring, by dsimp [wx, wy, wz]; ring⟩
      · rw [not_not] at hw
        have hwy : wy = 0 := by nlinarith
        have hwz : wz = 0 := by nlinarith
        by_cases hu01 : u 0 ^ 2 + u 1 ^ 2 ≠ 0
        · refine ⟨-(u 1), u 0, 0, ?_, by ring, ?_⟩
          · have hpos : 0 < u 0 ^ 2 + u 1 ^ 2 := lt_of_le_of_ne (by positivity) hu01.symm
            linarith [neg_sq (u 1)]
          · dsimp [wz] at hwz; linarith
        · rw [not_not] at hu01
          have hu0 : u 0 = 0 := by nlinarith
          have hu1 : u 1 = 0 := by nlinarith
          by_cases hu2 : u 2 ≠ 0
          · have hv0 : v 0 = 0 := by
              dsimp [wy] at hwy
              rw [hu0, zero_mul, sub_zero] at hwy
              exact (mul_eq_zero.mp hwy).resolve_left hu2
            exact ⟨1, 0, 0, by norm_num, by simp [hu0], by simp [hv0]⟩
          · rw [not_not] at hu2
            by_cases hv01 : v 0 ^ 2 + v 1 ^ 2 ≠ 0
            · refine ⟨-(v 1), v 0, 0, ?_, by simp [hu0, hu1], by ring⟩
              have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 := lt_of_le_of_ne (by positivity) hv01.symm
              linarith [neg_sq (v 1)]
            · rw [not_not] at hv01
              have hv0 : v 0 = 0 := by nlinarith
              have hv1 : v 1 = 0 := by nlinarith
              exact ⟨1, 0, 0, by norm_num, by simp [hu0, hu1], by simp [hv0, hv1]⟩
    obtain ⟨nx, ny, nz, hn_sq, hnu, hnv⟩ := hexN
    let n : R3 := BraidClosure.mkR3 nx ny nz
    have hn_ne : n ≠ 0 := by
      intro h0
      have hnx : nx = 0 := by simpa [n, hMk0] using congrArg (fun z : R3 => z 0) h0
      have hny : ny = 0 := by simpa [n, hMk1] using congrArg (fun z : R3 => z 1) h0
      have hnz : nz = 0 := by simpa [n, hMk2] using congrArg (fun z : R3 => z 2) h0
      nlinarith
    have hn_norm : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
    let t := r / (2 * ‖n‖)
    have ht : 0 < t := by positivity
    let y' : R3 := y + t • n
    have hy_mem : y ∈ convexHull ℝ ({A, B, C} : Set R3) := hsub (Metric.mem_ball_self hr)
    have hy'_mem : y' ∈ convexHull ℝ ({A, B, C} : Set R3) := by
      apply hsub
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      have htn : t * ‖n‖ = r / 2 := by dsimp [t]; field_simp [hn_norm.ne']
      linarith
    have hL_const : ∀ z ∈ convexHull ℝ ({A, B, C} : Set R3),
        nx * z 0 + ny * z 1 + nz * z 2 = nx * A 0 + ny * A 1 + nz * A 2 := by
      intro z hz
      obtain ⟨w₀, w₁, w₂, _, _, _, hws, rfl⟩ := (hConv3 A B C z).mp hz
      have hw0_eq : w₀ = 1 - w₁ - w₂ := by linarith
      have hu0 : B 0 = A 0 + u 0 := by simp [u]
      have hu1 : B 1 = A 1 + u 1 := by simp [u]
      have hu2 : B 2 = A 2 + u 2 := by simp [u]
      have hv0 : C 0 = A 0 + v 0 := by simp [v]
      have hv1 : C 1 = A 1 + v 1 := by simp [v]
      have hv2 : C 2 = A 2 + v 2 := by simp [v]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu0, hu1, hu2, hv0, hv1, hv2, hw0_eq]
      linear_combination w₁ * hnu + w₂ * hnv
    have hLy := hL_const y hy_mem
    have hLy' := hL_const y' hy'_mem
    have hdiff : (nx * y' 0 + ny * y' 1 + nz * y' 2) - (nx * y 0 + ny * y 1 + nz * y 2) =
        t * (nx ^ 2 + ny ^ 2 + nz ^ 2) := by
      simp only [y', n, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]
      ring
    have hpos_diff : 0 < t * (nx ^ 2 + ny ^ 2 + nz ^ 2) := mul_pos ht hn_sq
    linarith
  have hPeelClosed : ∀ (K Rest : Set R3) (y : R3) (r : ℝ),
      0 < r → IsClosed K → (∀ z s, 0 < s → ¬ Metric.ball z s ⊆ K) →
      Metric.ball y r ⊆ K ∪ Rest →
      ∃ y₁ : R3, ∃ r₁ : ℝ, 0 < r₁ ∧ Metric.ball y₁ r₁ ⊆ Rest := by
    intro K Rest y r hr hK hno hsub
    have hnot : ¬ Metric.ball y r ⊆ K := hno y r hr
    rw [Set.not_subset] at hnot
    obtain ⟨y₁, hy₁_ball, hy₁_notK⟩ := hnot
    have hopen : IsOpen (Metric.ball y r ∩ Kᶜ) := Metric.isOpen_ball.inter hK.isOpen_compl
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen y₁ ⟨hy₁_ball, hy₁_notK⟩
    refine ⟨y₁, r₁, hr₁_pos, fun z hz => ?_⟩
    obtain ⟨hz_ball, hz_notK⟩ := hr₁_sub hz
    rcases hsub hz_ball with hzK | hzRest
    · exact absurd hzK hz_notK
    · exact hzRest
  have hNoBall4 : ∀ (T₁ T₂ T₃ T₄ : R3 × R3 × R3) (y : R3) (r : ℝ),
      0 < r →
      ¬ (Metric.ball y r ⊆
        convexHull ℝ ({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∪
        convexHull ℝ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) ∪
        convexHull ℝ ({T₃.1, T₃.2.1, T₃.2.2} : Set R3) ∪
        convexHull ℝ ({T₄.1, T₄.2.1, T₄.2.2} : Set R3)) := by
    intro T₁ T₂ T₃ T₄ y r hr hsub
    have hsub' : Metric.ball y r ⊆
        convexHull ℝ ({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∪
        (convexHull ℝ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) ∪
         (convexHull ℝ ({T₃.1, T₃.2.1, T₃.2.2} : Set R3) ∪
          convexHull ℝ ({T₄.1, T₄.2.1, T₄.2.2} : Set R3))) := by
      intro z hz
      rcases hsub hz with ((h1 | h2) | h3) | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
    obtain ⟨y₁, r₁, hr₁, hsub₁⟩ := hPeelClosed _ _ y r hr
      (hTriClosed T₁.1 T₁.2.1 T₁.2.2) (fun z s hs => hNoBall1 T₁.1 T₁.2.1 T₁.2.2 z s hs) hsub'
    obtain ⟨y₂, r₂, hr₂, hsub₂⟩ := hPeelClosed _ _ y₁ r₁ hr₁
      (hTriClosed T₂.1 T₂.2.1 T₂.2.2) (fun z s hs => hNoBall1 T₂.1 T₂.2.1 T₂.2.2 z s hs) hsub₁
    obtain ⟨y₃, r₃, hr₃, hsub₃⟩ := hPeelClosed _ _ y₂ r₂ hr₂
      (hTriClosed T₃.1 T₃.2.1 T₃.2.2) (fun z s hs => hNoBall1 T₃.1 T₃.2.1 T₃.2.2 z s hs) hsub₂
    exact hNoBall1 T₄.1 T₄.2.1 T₄.2.2 y₃ r₃ hr₃ hsub₃
  
  let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap
  have hCycMem : ∀ (cyc : List (Fin N₂)) (a b_v : Fin N₂),
      (a, b_v) ∈ cut2eCycleDirEdges cyc → a ∈ cyc ∧ b_v ∈ cyc := by
    intro cyc a b_v hmem
    simp only [cut2eCycleDirEdges, List.mem_map] at hmem
    obtain ⟨idx, _, hpair⟩ := hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨List.getElem_mem _, List.getElem_mem _⟩
  have hBdrySameX : ∀ u v : Fin N₂,
      ((u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir) → (pFund u).1 = (pFund v).1 := by
    have hdir : ∀ a b_v : Fin N₂, (a, b_v) ∈ bdryDir → (pFund a).1 = (pFund b_v).1 := by
      intro a b_v hab
      simp only [bdryDir, List.mem_append, List.mem_map] at hab
      rcases hab with hp | ⟨⟨x, y⟩, hxy, hswap⟩
      · obtain ⟨ha, hb⟩ := hCycMem cyc₂_p a b_v hp
        rw [(hpFundP a).mpr ha, (hpFundP b_v).mpr hb]
      · simp only [Prod.swap] at hswap
        obtain ⟨hx_eq, hy_eq⟩ := Prod.mk.inj hswap
        obtain ⟨hx_m, hy_m⟩ := hCycMem cyc₂_m x y hxy
        rw [← hx_eq, ← hy_eq, (hpFundM y).mpr hy_m, (hpFundM x).mpr hx_m]
    intro u v hor
    rcases hor with huv | hvu
    · exact hdir u v huv
    · exact (hdir v u hvu).symm
  have hMidRatio : ∀ (u : Fin N₂) (i : Fin (usOf u).length) (b : Bool),
      let v := (usOf u)[i.val]'i.isLt
      let B := cut2eAddZ1 (pFund v) (shOf u i)
      ∃ α : ℝ, 1 / 3 < α ∧ α < 2 / 3 ∧
        (((pFund u).1 + B.1) / 2, mBotZ u v b) = (1 - α) • pFund u + α • B ∧
        ∀ (j : Fin (usOf v).length), (usOf v)[j.val]'j.isLt = u →
          let B' := cut2eAddZ1 (pFund u) (shOf v j)
          (((pFund v).1 + B'.1) / 2, mBotZ v u b) = α • pFund v + (1 - α) • B' := by
    intro u i b
    dsimp only
    set v := (usOf u)[i.val]'i.isLt
    set B := cut2eAddZ1 (pFund v) (shOf u i)
    have hsh_opp : ∀ j : Fin (usOf v).length, (usOf v)[j.val]'j.isLt = u → shOf v j = -(shOf u i) := by
      intro j hj
      obtain ⟨_, _, j₀, hj₀_u, hj₀_sh⟩ := hFanSymm u i
      have hnodup : (usOf v).Nodup := (hFanLink v).2.1
      have hj_eq : j = j₀ := by
        ext
        exact hnodup.getElem_inj_iff.mp (hj.trans hj₀_u.symm)
      rw [hj_eq, hj₀_sh]
    by_cases hbdry : (u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir
    · have hx_eq : (pFund u).1 = (pFund v).1 := hBdrySameX u v hbdry
      have hB2_ne : B.2 - (pFund u).2 ≠ 0 := by
        intro hzero
        have hlift_eq : cut2eAddZ1 (pFund v) (shOf u i) = cut2eAddZ1 (pFund u) 0 := by
          ext
          · exact hx_eq.symm
          · simp only [B, cut2eAddZ1, Int.cast_zero, add_zero] at hzero ⊢; linarith
        have hv_eq : v = u := (hLiftInj v u (shOf u i) 0 hlift_eq).1
        have hv_mem : v ∈ usOf u := List.getElem_mem _
        rw [hv_eq] at hv_mem
        exact (hFanLink u).2.2.1 hv_mem
      obtain ⟨habs, hshift⟩ := (hmBot u i b).1 hbdry
      let α := (mBotZ u v b - (pFund u).2) / (B.2 - (pFund u).2)
      have hd_pos : 0 < |B.2 - (pFund u).2| := abs_pos.mpr hB2_ne
      have hα_diff : α - 1 / 2 = (mBotZ u v b - ((pFund u).2 + B.2) / 2) / (B.2 - (pFund u).2) := by
        dsimp [α]; field_simp [hB2_ne]; ring
      have hα_abs : |α - 1 / 2| < 1 / 64 := by
        rw [hα_diff, abs_div]
        exact (div_lt_iff₀ hd_pos).mpr (by linarith)
      rw [abs_lt] at hα_abs
      refine ⟨α, by linarith, by linarith, ?_, ?_⟩
      · ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, B, cut2eAddZ1, hx_eq]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          dsimp [α]; field_simp [hB2_ne]; ring
      · intro j hj
        have hsh_j := hsh_opp j hj
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, cut2eAddZ1, hx_eq]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, cut2eAddZ1]
          rw [hsh_j, Int.cast_neg, hshift]
          have hB2_def : B.2 = (pFund v).2 + (shOf u i : ℝ) := rfl
          dsimp [α]
          field_simp [hB2_ne]
          rw [hB2_def]; ring
    · rw [not_or] at hbdry
      have hm1 : mBotZ u v b = ((pFund u).2 + B.2) / 2 := (hmBot u i b).2 hbdry
      refine ⟨1 / 2, by norm_num, by norm_num, ?_, ?_⟩
      · ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hm1]; ring
      · intro j hj
        have hm2 := (hmBot v j b).2
        simp only [hj] at hm2
        have hm2_eq := hm2 ⟨hbdry.2, hbdry.1⟩
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hm2_eq]; ring
  have hIntLt1 : ∀ z : ℤ, |(z : ℝ)| < 1 → z = 0 := by
    intro z hz
    rw [abs_lt] at hz
    have hlo : (-1 : ℤ) < z := by exact_mod_cast hz.1
    have hhi : z < (1 : ℤ) := by exact_mod_cast hz.2
    omega
  have hTriToWedge : ∀ (τ : CombTri N₂), τ ∈ tris₂ → ∀ (k_τ : ℤ)
      (a b_v c : Fin N₂) (ka kb kc : ℤ),
      ((a, b_v, c, ka, kb, kc) = (τ.1, τ.2.1, τ.2.2, k_τ, sh₁ τ + k_τ, sh₂ τ + k_τ) ∨
       (a, b_v, c, ka, kb, kc) = (τ.2.1, τ.2.2, τ.1, sh₁ τ + k_τ, sh₂ τ + k_τ, k_τ) ∨
       (a, b_v, c, ka, kb, kc) = (τ.2.2, τ.1, τ.2.1, sh₂ τ + k_τ, k_τ, sh₁ τ + k_τ)) →
      ∃ i : Fin (usOf a).length,
        ((a ∉ cyc₂_m ∧ a ∉ cyc₂_p) ∨ i.val + 1 < (usOf a).length) ∧
        (usOf a)[i.val]'i.isLt = b_v ∧
        let j : Fin (usOf a).length :=
          ⟨(i.val + 1) % (usOf a).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        (usOf a)[j.val]'j.isLt = c ∧
        kb = ka + shOf a i ∧
        kc = ka + shOf a j := by
    intro τ hτ k_τ a b_v c ka kb kc hslot
    obtain ⟨hd12, hd23, hd31⟩ := hTriDist τ hτ
    obtain ⟨_, he12, _, he13, _, he23, _⟩ := hTriEdges τ hτ
    simp only [cut2eLiftTri2D, cut2eAddZ1, Prod.snd_sub, Int.cast_zero, add_zero] at he12 he13 he23
    have hslot_props : (b_v, c) ∈ combLinkArrows tris₂ a ∧
        |(pFund b_v).2 + ((kb - ka : ℤ) : ℝ) - (pFund a).2| < 1 / 3 ∧
        |(pFund c).2 + ((kc - ka : ℤ) : ℝ) - (pFund a).2| < 1 / 3 := by
      rcases hslot with h1 | h2 | h3
      · injection h1 with ha hrest; injection hrest with hb hrest; injection hrest with hc hrest
        injection hrest with hka hrest; injection hrest with hkb hkc
        subst ha hb hc; rw [hka, hkb, hkc]
        refine ⟨?_, ?_, ?_⟩
        · simp only [combLinkArrows, List.mem_filterMap]; exact ⟨τ, hτ, by simp⟩
        · have : (sh₁ τ + k_τ - k_τ : ℤ) = sh₁ τ := by omega
          rw [this]; exact he12
        · have : (sh₂ τ + k_τ - k_τ : ℤ) = sh₂ τ := by omega
          rw [this]; exact he13
      · injection h2 with ha hrest; injection hrest with hb hrest; injection hrest with hc hrest
        injection hrest with hka hrest; injection hrest with hkb hkc
        subst ha hb hc; rw [hka, hkb, hkc]
        refine ⟨?_, ?_, ?_⟩
        · simp only [combLinkArrows, List.mem_filterMap]
          exact ⟨τ, hτ, by simp [hd12.symm]⟩
        · have : ((sh₂ τ + k_τ - (sh₁ τ + k_τ) : ℤ) : ℝ) = (sh₂ τ : ℝ) - (sh₁ τ : ℝ) := by push_cast; ring
          rw [this]
          convert he23 using 2; ring
        · have : ((k_τ - (sh₁ τ + k_τ) : ℤ) : ℝ) = -(sh₁ τ : ℝ) := by push_cast; ring
          rw [this, ← abs_neg]
          convert he12 using 2; ring
      · injection h3 with ha hrest; injection hrest with hb hrest; injection hrest with hc hrest
        injection hrest with hka hrest; injection hrest with hkb hkc
        subst ha hb hc; rw [hka, hkb, hkc]
        refine ⟨?_, ?_, ?_⟩
        · simp only [combLinkArrows, List.mem_filterMap]
          exact ⟨τ, hτ, by simp [hd31, hd23.symm]⟩
        · have : ((k_τ - (sh₂ τ + k_τ) : ℤ) : ℝ) = -(sh₂ τ : ℝ) := by push_cast; ring
          rw [this, ← abs_neg]
          convert he13 using 2; ring
        · have : ((sh₁ τ + k_τ - (sh₂ τ + k_τ) : ℤ) : ℝ) = (sh₁ τ : ℝ) - (sh₂ τ : ℝ) := by push_cast; ring
          rw [this, ← abs_neg]
          convert he23 using 2; ring
    obtain ⟨harrow, hkb_bd, hkc_bd⟩ := hslot_props
    have hex_idx : ∃ i : Fin (usOf a).length,
        ((a ∉ cyc₂_m ∧ a ∉ cyc₂_p) ∨ i.val + 1 < (usOf a).length) ∧
        (usOf a)[i.val]'i.isLt = b_v ∧
        (usOf a)[(i.val + 1) % (usOf a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = c := by
      rcases (hFanLink a).2.2.2 with ⟨ha_m, ha_p, hperm⟩ | ⟨_, _, _, _, hperm⟩
      · have hmem := hperm.mem_iff.mp harrow
        simp only [List.mem_map, List.mem_finRange, true_and] at hmem
        obtain ⟨i, hpair⟩ := hmem
        obtain ⟨hb_eq, hc_eq⟩ := Prod.mk.inj hpair
        exact ⟨i, Or.inl ⟨ha_m, ha_p⟩, hb_eq, hc_eq⟩
      · have hmem := hperm.mem_iff.mp harrow
        simp only [List.mem_map, List.mem_finRange, true_and] at hmem
        obtain ⟨i', hpair⟩ := hmem
        obtain ⟨hb_eq, hc_eq⟩ := Prod.mk.inj hpair
        let i : Fin (usOf a).length := ⟨i'.val, Nat.lt_of_lt_of_le i'.isLt (Nat.sub_le _ _)⟩
        have hlt : i.val + 1 < (usOf a).length := Nat.add_lt_of_lt_sub i'.isLt
        refine ⟨i, Or.inr hlt, hb_eq, ?_⟩
        have hmod : (i.val + 1) % (usOf a).length = i'.val + 1 := Nat.mod_eq_of_lt hlt
        simp only [hmod, hc_eq]
    obtain ⟨i, hvalid, hi_b, hj_c⟩ := hex_idx
    let j : Fin (usOf a).length := ⟨(i.val + 1) % (usOf a).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    have hfan_i := (hFanSymm a i).2.1
    simp only [hi_b, cut2eAddZ1, Prod.snd_sub] at hfan_i
    have hfan_j := (hFanSymm a j).2.1
    simp only [j, hj_c, cut2eAddZ1, Prod.snd_sub] at hfan_j
    have hkb_eq : kb = ka + shOf a i := by
      have hdiff_lt : |(((kb - ka) - shOf a i : ℤ) : ℝ)| < 1 := by
        rw [Int.cast_sub]
        rw [abs_lt] at hkb_bd hfan_i ⊢
        constructor <;> linarith
      have hz0 := hIntLt1 _ hdiff_lt
      omega
    have hkc_eq : kc = ka + shOf a j := by
      have hdiff_lt : |(((kc - ka) - shOf a j : ℤ) : ℝ)| < 1 := by
        rw [Int.cast_sub]
        rw [abs_lt] at hkc_bd hfan_j ⊢
        constructor <;> linarith
      have hz0 := hIntLt1 _ hdiff_lt
      omega
    exact ⟨i, hvalid, hi_b, hj_c, hkb_eq, hkc_eq⟩
  
  have hShiftInvL : ∀ (k : ℤ) (x : R3), cut2cShiftZ (-k) (cut2cShiftZ k x) = x := by
    intro k x; apply hR3Ext <;> simp [cut2cShiftZ, hMk0, hMk1, hMk2]
  have hShiftInvR : ∀ (k : ℤ) (x : R3), cut2cShiftZ k (cut2cShiftZ (-k) x) = x := by
    intro k x; apply hR3Ext <;> simp [cut2cShiftZ, hMk0, hMk1, hMk2]
  have hShiftConv3 : ∀ (k : ℤ) (V₀ V₁ V₂ x : R3),
      cut2cShiftZ (-k) x ∈ convexHull ℝ ({V₀, V₁, V₂} : Set R3) ↔
      x ∈ convexHull ℝ ({cut2cShiftZ k V₀, cut2cShiftZ k V₁, cut2cShiftZ k V₂} : Set R3) := by
    intro k V₀ V₁ V₂ x
    rw [hConv3, hConv3]
    constructor
    · rintro ⟨w₀, w₁, w₂, hw0, hw1, hw2, hws, heq⟩
      have hw0_eq : w₀ = 1 - w₁ - w₂ := by linarith
      refine ⟨w₀, w₁, w₂, hw0, hw1, hw2, hws, ?_⟩
      have hx := congrArg (cut2cShiftZ k) heq
      rw [hShiftInvR] at hx
      rw [hx]
      apply hR3Ext
      · simp [cut2cShiftZ, hMk0]
      · simp [cut2cShiftZ, hMk1]
      · simp only [cut2cShiftZ, hMk2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw0_eq]
        ring
    · rintro ⟨w₀, w₁, w₂, hw0, hw1, hw2, hws, rfl⟩
      have hw0_eq : w₀ = 1 - w₁ - w₂ := by linarith
      refine ⟨w₀, w₁, w₂, hw0, hw1, hw2, hws, ?_⟩
      apply hR3Ext
      · simp [cut2cShiftZ, hMk0]
      · simp [cut2cShiftZ, hMk1]
      · simp only [cut2cShiftZ, hMk2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Int.cast_neg, hw0_eq]
        ring
  have hShiftConv4 : ∀ (k : ℤ) (V₀ V₁ V₂ V₃ x : R3),
      cut2cShiftZ (-k) x ∈ convexHull ℝ ({V₀, V₁, V₂, V₃} : Set R3) ↔
      x ∈ convexHull ℝ ({cut2cShiftZ k V₀, cut2cShiftZ k V₁, cut2cShiftZ k V₂, cut2cShiftZ k V₃} : Set R3) := by
    intro k V₀ V₁ V₂ V₃ x
    rw [hConv4, hConv4]
    constructor
    · rintro ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hws, heq⟩
      have hw0_eq : w₀ = 1 - w₁ - w₂ - w₃ := by linarith
      refine ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hws, ?_⟩
      have hx := congrArg (cut2cShiftZ k) heq
      rw [hShiftInvR] at hx
      rw [hx]
      apply hR3Ext
      · simp [cut2cShiftZ, hMk0]
      · simp [cut2cShiftZ, hMk1]
      · simp only [cut2cShiftZ, hMk2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw0_eq]
        ring
    · rintro ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hws, rfl⟩
      have hw0_eq : w₀ = 1 - w₁ - w₂ - w₃ := by linarith
      refine ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, hws, ?_⟩
      apply hR3Ext
      · simp [cut2cShiftZ, hMk0]
      · simp [cut2cShiftZ, hMk1]
      · simp only [cut2cShiftZ, hMk2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Int.cast_neg, hw0_eq]
        ring
  have hShiftColAff2 : ∀ (k : ℤ) (τ c₀ c₁ : ℝ) (p₀ p₁ : ℝ × ℝ),
      c₀ + c₁ = 1 →
      cut2cShiftZ k (cut2cMkColPt τ (c₀ • p₀ + c₁ • p₁)) =
        cut2cMkColPt τ (c₀ • cut2eAddZ1 p₀ k + c₁ • cut2eAddZ1 p₁ k) := by
    intro k τ c₀ c₁ p₀ p₁ hcs
    have hc0_eq : c₀ = 1 - c₁ := by linarith
    apply hR3Ext
    · simp [cut2cShiftZ, cut2cMkColPt, cut2eAddZ1, hMk0]
    · simp [cut2cShiftZ, cut2cMkColPt, cut2eAddZ1, hMk1]
    · simp only [cut2cShiftZ, cut2cMkColPt, cut2eAddZ1, hMk2, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hc0_eq]
      ring
  have hShiftColAff3 : ∀ (k : ℤ) (τ : ℝ) (p₀ p₁ p₂ : ℝ × ℝ),
      cut2cShiftZ k (cut2cMkColPt τ ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂)) =
        cut2cMkColPt τ ((1 / 3 : ℝ) • cut2eAddZ1 p₀ k + (1 / 3 : ℝ) • cut2eAddZ1 p₁ k + (1 / 3 : ℝ) • cut2eAddZ1 p₂ k) := by
    intro k τ p₀ p₁ p₂
    apply hR3Ext
    · simp [cut2cShiftZ, cut2cMkColPt, cut2eAddZ1, hMk0]
    · simp [cut2cShiftZ, cut2cMkColPt, cut2eAddZ1, hMk1]
    · simp only [cut2cShiftZ, cut2cMkColPt, cut2eAddZ1, hMk2, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
  have hAddZ1Add : ∀ (p : ℝ × ℝ) (s k : ℤ),
      cut2eAddZ1 (cut2eAddZ1 p s) k = cut2eAddZ1 p (s + k) := by
    intro p s k; ext <;> simp [cut2eAddZ1, Int.cast_add, add_assoc]
  
  have hCupIntro : ∀ (u : Fin N₂) (k : ℤ) (b : Bool) (i : Fin (usOf u).length),
      ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ i.val + 1 < (usOf u).length) →
      let Q_u := List.ofFn (fun r : Fin (usOf u).length =>
        cut2eAddZ1 (pFund ((usOf u)[r.val]'r.isLt)) (shOf u r))
      let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
      let j : Fin (usOf u).length := ⟨(i.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      let v_B := (usOf u)[i.val]'i.isLt
      let v_C := (usOf u)[j.val]'j.isLt
      let B₀ := cut2eAddZ1 (pFund v_B) (shOf u i)
      let C₀ := cut2eAddZ1 (pFund v_C) (shOf u j)
      let P_A := cut2eAddZ1 (pFund u) k
      let P_B := cut2eAddZ1 (pFund v_B) (shOf u i + k)
      let P_C := cut2eAddZ1 (pFund v_C) (shOf u j + k)
      ∀ (x : R3),
        ((∃ α_B : ℝ, (((pFund u).1 + B₀.1) / 2, mBotZ u v_B b) = (1 - α_B) • pFund u + α_B • B₀ ∧
            x ∈ halfWedgeSet P_A P_B P_C α_B) ∨
         (∃ α_C : ℝ, (((pFund u).1 + C₀.1) / 2, mBotZ u v_C b) = (1 - α_C) • pFund u + α_C • C₀ ∧
            x ∈ halfWedgeSet P_A P_C P_B α_C)) →
        cut2cShiftZ (-k) x ∈ cut2cSlantedCupModelSet (pFund u) (usOf u) Q_u (fun v => mBotZ u v b) isInt := by
    intro u k b i hvalid Q_u isInt j v_B v_C B₀ C₀ P_A P_B P_C x hor
    simp only [cut2cSlantedCupModelSet, Set.mem_iUnion]
    refine ⟨i, ?_⟩
    have hcond : Q_u.length = (usOf u).length ∧ (isInt = true ∨ i.val + 1 < (usOf u).length) := by
      refine ⟨List.length_ofFn, ?_⟩
      rcases hvalid with hint | hlt
      · exact Or.inl (decide_eq_true hint)
      · exact Or.inr hlt
    rw [dif_pos hcond]
    have hQi : Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hcond.1.symm) = B₀ := by simp [Q_u, B₀, v_B]
    have hQj : Q_u[(i.val + 1) % (usOf u).length]'(Nat.lt_of_lt_of_eq j.isLt hcond.1.symm) = C₀ := by
      simp [Q_u, C₀, v_C, j]
    have hvB_eq : (usOf u)[i.val]'i.isLt = v_B := rfl
    have hvC_eq : (usOf u)[(i.val + 1) % (usOf u).length]'j.isLt = v_C := rfl
    simp only [hQi, hQj, hvB_eq, hvC_eq]
    have hPB : cut2eAddZ1 B₀ k = P_B := hAddZ1Add _ _ _
    have hPC : cut2eAddZ1 C₀ k = P_C := hAddZ1Add _ _ _
    have hO0 : cut2cShiftZ k (cut2cMkColPt 0 (pFund u)) = cut2cMkColPt 0 P_A := rfl
    have hO1 : cut2cShiftZ k (cut2cMkColPt 1 (pFund u)) = cut2cMkColPt 1 P_A := rfl
    have hC0 : cut2cShiftZ k (cut2cMkColPt 0 ((1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B₀ + (1 / 3 : ℝ) • C₀)) =
        cut2cMkColPt 0 ((1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_B + (1 / 3 : ℝ) • P_C) := by
      rw [hShiftColAff3, hPB, hPC]
    have hC1 : cut2cShiftZ k (cut2cMkColPt 1 ((1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B₀ + (1 / 3 : ℝ) • C₀)) =
        cut2cMkColPt 1 ((1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_B + (1 / 3 : ℝ) • P_C) := by
      rw [hShiftColAff3, hPB, hPC]
    rcases hor with ⟨α_B, hmB, hxB⟩ | ⟨α_C, hmC, hxC⟩
    · have hmB0 : cut2cShiftZ k (cut2cMkColPt 0 ((1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B₀)) =
          cut2cMkColPt 0 ((1 / 2 : ℝ) • P_A + (1 / 2 : ℝ) • P_B) := by
        rw [hShiftColAff2 _ _ _ _ _ _ (by norm_num), hPB]
      have hmB1 : cut2cShiftZ k (cut2cMkColPt 1 (((pFund u).1 + B₀.1) / 2, mBotZ u v_B b)) =
          cut2cMkColPt 1 ((1 - α_B) • P_A + α_B • P_B) := by
        rw [hmB, hShiftColAff2 _ _ _ _ _ _ (by ring), hPB]
      rcases hxB with (hx1 | hx2) | hx3
      · left; left; left; left; left
        rw [hShiftConv4, hO0, hO1, hmB1, hC1]; exact hx1
      · left; left; left; left; right
        rw [hShiftConv4, hO0, hmB0, hC1, hmB1]; exact hx2
      · left; left; left; right
        rw [hShiftConv4, hO0, hmB0, hC0, hC1]; exact hx3
    · have hmC0 : cut2cShiftZ k (cut2cMkColPt 0 ((1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • C₀)) =
          cut2cMkColPt 0 ((1 / 2 : ℝ) • P_A + (1 / 2 : ℝ) • P_C) := by
        rw [hShiftColAff2 _ _ _ _ _ _ (by norm_num), hPC]
      have hmC1 : cut2cShiftZ k (cut2cMkColPt 1 (((pFund u).1 + C₀.1) / 2, mBotZ u v_C b)) =
          cut2cMkColPt 1 ((1 - α_C) • P_A + α_C • P_C) := by
        rw [hmC, hShiftColAff2 _ _ _ _ _ _ (by ring), hPC]
      have hc_swap : (1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_B + (1 / 3 : ℝ) • P_C =
          (1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_C + (1 / 3 : ℝ) • P_B := add_right_comm _ _ _
      rcases hxC with (hx1 | hx2) | hx3
      · left; left; right
        rw [hShiftConv4, hO0, hO1, hC1, hmC1, hc_swap]
        have hset : ({cut2cMkColPt 0 P_A, cut2cMkColPt 1 P_A,
            cut2cMkColPt 1 ((1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_C + (1 / 3 : ℝ) • P_B),
            cut2cMkColPt 1 ((1 - α_C) • P_A + α_C • P_C)} : Set R3) =
            {cut2cMkColPt 0 P_A, cut2cMkColPt 1 P_A,
             cut2cMkColPt 1 ((1 - α_C) • P_A + α_C • P_C),
             cut2cMkColPt 1 ((1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_C + (1 / 3 : ℝ) • P_B)} := by
          ext z; simp [or_comm]
        rw [hset]; exact hx1
      · left; right
        rw [hShiftConv4, hO0, hmC0, hC1, hmC1, hc_swap]; exact hx2
      · right
        rw [hShiftConv4, hO0, hmC0, hC0, hC1, hc_swap]; exact hx3
  have hCupElim : ∀ (u : Fin N₂) (k : ℤ) (b : Bool) (x : R3),
      let Q_u := List.ofFn (fun r : Fin (usOf u).length =>
        cut2eAddZ1 (pFund ((usOf u)[r.val]'r.isLt)) (shOf u r))
      let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
      cut2cShiftZ (-k) x ∈ cut2cSlantedCupModelSet (pFund u) (usOf u) Q_u (fun v => mBotZ u v b) isInt →
      ∃ i : Fin (usOf u).length,
        ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ i.val + 1 < (usOf u).length) ∧
        let j : Fin (usOf u).length := ⟨(i.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        let v_B := (usOf u)[i.val]'i.isLt
        let v_C := (usOf u)[j.val]'j.isLt
        let B₀ := cut2eAddZ1 (pFund v_B) (shOf u i)
        let C₀ := cut2eAddZ1 (pFund v_C) (shOf u j)
        let P_A := cut2eAddZ1 (pFund u) k
        let P_B := cut2eAddZ1 (pFund v_B) (shOf u i + k)
        let P_C := cut2eAddZ1 (pFund v_C) (shOf u j + k)
        ∀ (α_B α_C : ℝ),
          (((pFund u).1 + B₀.1) / 2, mBotZ u v_B b) = (1 - α_B) • pFund u + α_B • B₀ →
          (((pFund u).1 + C₀.1) / 2, mBotZ u v_C b) = (1 - α_C) • pFund u + α_C • C₀ →
          x ∈ halfWedgeSet P_A P_B P_C α_B ∪ halfWedgeSet P_A P_C P_B α_C := by
    intro u k b x Q_u isInt hmem
    simp only [cut2cSlantedCupModelSet, Set.mem_iUnion] at hmem
    obtain ⟨i, hi_mem⟩ := hmem
    by_cases hcond : Q_u.length = (usOf u).length ∧ (isInt = true ∨ i.val + 1 < (usOf u).length)
    · rw [dif_pos hcond] at hi_mem
      have hvalid : (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ i.val + 1 < (usOf u).length := by
        rcases hcond.2 with hint | hlt
        · exact Or.inl (of_decide_eq_true hint)
        · exact Or.inr hlt
      refine ⟨i, hvalid, ?_⟩
      dsimp only
      intro α_B α_C hmB hmC
      let j : Fin (usOf u).length := ⟨(i.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      let v_B := (usOf u)[i.val]'i.isLt
      let v_C := (usOf u)[j.val]'j.isLt
      let B₀ := cut2eAddZ1 (pFund v_B) (shOf u i)
      let C₀ := cut2eAddZ1 (pFund v_C) (shOf u j)
      let P_A := cut2eAddZ1 (pFund u) k
      let P_B := cut2eAddZ1 (pFund v_B) (shOf u i + k)
      let P_C := cut2eAddZ1 (pFund v_C) (shOf u j + k)
      have hQi : Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hcond.1.symm) = B₀ := by simp [Q_u, B₀, v_B]
      have hQj : Q_u[(i.val + 1) % (usOf u).length]'(Nat.lt_of_lt_of_eq j.isLt hcond.1.symm) = C₀ := by
        simp [Q_u, C₀, v_C, j]
      have hvB_eq : (usOf u)[i.val]'i.isLt = v_B := rfl
      have hvC_eq : (usOf u)[(i.val + 1) % (usOf u).length]'j.isLt = v_C := rfl
      simp only [hQi, hQj, hvB_eq, hvC_eq] at hi_mem
      have hPB : cut2eAddZ1 B₀ k = P_B := hAddZ1Add _ _ _
      have hPC : cut2eAddZ1 C₀ k = P_C := hAddZ1Add _ _ _
      have hO0 : cut2cShiftZ k (cut2cMkColPt 0 (pFund u)) = cut2cMkColPt 0 P_A := rfl
      have hO1 : cut2cShiftZ k (cut2cMkColPt 1 (pFund u)) = cut2cMkColPt 1 P_A := rfl
      have hC0 : cut2cShiftZ k (cut2cMkColPt 0 ((1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B₀ + (1 / 3 : ℝ) • C₀)) =
          cut2cMkColPt 0 ((1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_B + (1 / 3 : ℝ) • P_C) := by
        rw [hShiftColAff3, hPB, hPC]
      have hC1 : cut2cShiftZ k (cut2cMkColPt 1 ((1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B₀ + (1 / 3 : ℝ) • C₀)) =
          cut2cMkColPt 1 ((1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_B + (1 / 3 : ℝ) • P_C) := by
        rw [hShiftColAff3, hPB, hPC]
      have hmB0 : cut2cShiftZ k (cut2cMkColPt 0 ((1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B₀)) =
          cut2cMkColPt 0 ((1 / 2 : ℝ) • P_A + (1 / 2 : ℝ) • P_B) := by
        rw [hShiftColAff2 _ _ _ _ _ _ (by norm_num), hPB]
      have hmB1 : cut2cShiftZ k (cut2cMkColPt 1 (((pFund u).1 + B₀.1) / 2, mBotZ u v_B b)) =
          cut2cMkColPt 1 ((1 - α_B) • P_A + α_B • P_B) := by
        rw [hmB, hShiftColAff2 _ _ _ _ _ _ (by ring), hPB]
      have hmC0 : cut2cShiftZ k (cut2cMkColPt 0 ((1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • C₀)) =
          cut2cMkColPt 0 ((1 / 2 : ℝ) • P_A + (1 / 2 : ℝ) • P_C) := by
        rw [hShiftColAff2 _ _ _ _ _ _ (by norm_num), hPC]
      have hmC1 : cut2cShiftZ k (cut2cMkColPt 1 (((pFund u).1 + C₀.1) / 2, mBotZ u v_C b)) =
          cut2cMkColPt 1 ((1 - α_C) • P_A + α_C • P_C) := by
        rw [hmC, hShiftColAff2 _ _ _ _ _ _ (by ring), hPC]
      have hc_swap : (1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_B + (1 / 3 : ℝ) • P_C =
          (1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_C + (1 / 3 : ℝ) • P_B := add_right_comm _ _ _
      change x ∈ halfWedgeSet P_A P_B P_C α_B ∪ halfWedgeSet P_A P_C P_B α_C
      rcases hi_mem with ((((h1 | h2) | h3) | h4) | h5) | h6
      · left; left; left; rw [hShiftConv4, hO0, hO1, hmB1, hC1] at h1; exact h1
      · left; left; right; rw [hShiftConv4, hO0, hmB0, hC1, hmB1] at h2; exact h2
      · left; right; rw [hShiftConv4, hO0, hmB0, hC0, hC1] at h3; exact h3
      · right; left; left; rw [hShiftConv4, hO0, hO1, hC1, hmC1, hc_swap] at h4
        have hset : ({cut2cMkColPt 0 P_A, cut2cMkColPt 1 P_A,
            cut2cMkColPt 1 ((1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_C + (1 / 3 : ℝ) • P_B),
            cut2cMkColPt 1 ((1 - α_C) • P_A + α_C • P_C)} : Set R3) =
            {cut2cMkColPt 0 P_A, cut2cMkColPt 1 P_A,
             cut2cMkColPt 1 ((1 - α_C) • P_A + α_C • P_C),
             cut2cMkColPt 1 ((1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_C + (1 / 3 : ℝ) • P_B)} := by
          ext z; simp [or_comm]
        rw [hset] at h4; exact h4
      · right; left; right; rw [hShiftConv4, hO0, hmC0, hC1, hmC1, hc_swap] at h5; exact h5
      · right; right; rw [hShiftConv4, hO0, hmC0, hC0, hC1, hc_swap] at h6; exact h6
    · rw [dif_neg hcond] at hi_mem; exact False.elim hi_mem
  have hWallIntro : ∀ (u : Fin N₂) (k : ℤ) (b : Bool) (idx : Fin (usOf u).length),
      ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ idx.val + 1 < (usOf u).length) →
      let Q_u := List.ofFn (fun r : Fin (usOf u).length =>
        cut2eAddZ1 (pFund ((usOf u)[r.val]'r.isLt)) (shOf u r))
      ∀ (hlen : Q_u.length = (usOf u).length),
      let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
      let next : Fin (usOf u).length := ⟨(idx.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)⟩
      let v_B := (usOf u)[idx.val]'idx.isLt
      let v_C := (usOf u)[next.val]'next.isLt
      let B₀ := cut2eAddZ1 (pFund v_B) (shOf u idx)
      let C₀ := cut2eAddZ1 (pFund v_C) (shOf u next)
      let P_A := cut2eAddZ1 (pFund u) k
      let P_B := cut2eAddZ1 (pFund v_B) (shOf u idx + k)
      let P_C := cut2eAddZ1 (pFund v_C) (shOf u next + k)
      (∀ (α_B : ℝ) (x : R3),
        (((pFund u).1 + B₀.1) / 2, mBotZ u v_B b) = (1 - α_B) • pFund u + α_B • B₀ →
        (let c_T := (1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_B + (1 / 3 : ℝ) • P_C
         let m_0 := cut2cMkColPt 0 ((1 / 2 : ℝ) • P_A + (1 / 2 : ℝ) • P_B)
         let m_1 := cut2cMkColPt 1 ((1 - α_B) • P_A + α_B • P_B)
         x ∈ convexHull ℝ ({m_0, cut2cMkColPt 0 c_T, cut2cMkColPt 1 c_T} : Set R3) ∪
             convexHull ℝ ({m_0, cut2cMkColPt 1 c_T, m_1} : Set R3)) →
        cut2cShiftZ (-k) x ∈ cut2cDualWallSet (pFund u) (usOf u) Q_u (fun v => mBotZ u v b) isInt idx hlen) ∧
      (∀ (α_C : ℝ) (x : R3),
        (((pFund u).1 + C₀.1) / 2, mBotZ u v_C b) = (1 - α_C) • pFund u + α_C • C₀ →
        (let c_T := (1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_C + (1 / 3 : ℝ) • P_B
         let m_0 := cut2cMkColPt 0 ((1 / 2 : ℝ) • P_A + (1 / 2 : ℝ) • P_C)
         let m_1 := cut2cMkColPt 1 ((1 - α_C) • P_A + α_C • P_C)
         x ∈ convexHull ℝ ({m_0, cut2cMkColPt 0 c_T, cut2cMkColPt 1 c_T} : Set R3) ∪
             convexHull ℝ ({m_0, cut2cMkColPt 1 c_T, m_1} : Set R3)) →
        cut2cShiftZ (-k) x ∈ cut2cDualWallSet (pFund u) (usOf u) Q_u (fun v => mBotZ u v b) isInt next hlen) := by
    intro u k b idx hvalid Q_u hlen isInt next v_B v_C B₀ C₀ P_A P_B P_C
    have hPB : cut2eAddZ1 B₀ k = P_B := hAddZ1Add _ _ _
    have hPC : cut2eAddZ1 C₀ k = P_C := hAddZ1Add _ _ _
    constructor
    · intro α_B x hmB hx
      simp only [cut2cDualWallSet]
      right
      have hcond : isInt = true ∨ idx.val + 1 < (usOf u).length := by
        rcases hvalid with hint | hlt
        · exact Or.inl (decide_eq_true hint)
        · exact Or.inr hlt
      rw [if_pos hcond]
      have hQi : Q_u[idx.val]'(Nat.lt_of_lt_of_eq idx.isLt hlen.symm) = B₀ := by simp [Q_u, B₀, v_B]
      have hQnext : Q_u[(idx.val + 1) % (usOf u).length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) hlen.symm) = C₀ := by
        simp [Q_u, C₀, v_C, next]
      simp only [hQi, hQnext]
      have hm0 : cut2cShiftZ k (cut2cMkColPt 0 ((1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B₀)) =
          cut2cMkColPt 0 ((1 / 2 : ℝ) • P_A + (1 / 2 : ℝ) • P_B) := by
        rw [hShiftColAff2 _ _ _ _ _ _ (by norm_num), hPB]
      have hm1 : cut2cShiftZ k (cut2cMkColPt 1 (((pFund u).1 + B₀.1) / 2, mBotZ u v_B b)) =
          cut2cMkColPt 1 ((1 - α_B) • P_A + α_B • P_B) := by
        rw [hmB, hShiftColAff2 _ _ _ _ _ _ (by ring), hPB]
      have hC0 : cut2cShiftZ k (cut2cMkColPt 0 ((1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B₀ + (1 / 3 : ℝ) • C₀)) =
          cut2cMkColPt 0 ((1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_B + (1 / 3 : ℝ) • P_C) := by
        rw [hShiftColAff3, hPB, hPC]
      have hC1 : cut2cShiftZ k (cut2cMkColPt 1 ((1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B₀ + (1 / 3 : ℝ) • C₀)) =
          cut2cMkColPt 1 ((1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_B + (1 / 3 : ℝ) • P_C) := by
        rw [hShiftColAff3, hPB, hPC]
      rcases hx with hx1 | hx2
      · left; rw [hShiftConv3, hm0, hC0, hC1]; exact hx1
      · right; rw [hShiftConv3, hm0, hC1, hm1]; exact hx2
    · intro α_C x hmC hx
      simp only [cut2cDualWallSet]
      left
      have hlen3 : 3 ≤ (usOf u).length := (hFanLink u).1
      have hcond_next : isInt = true ∨ 0 < next.val := by
        rcases hvalid with hint | hlt
        · exact Or.inl (decide_eq_true hint)
        · right
          dsimp [next]
          rw [Nat.mod_eq_of_lt hlt]
          omega
      rw [if_pos hcond_next]
      have hprev : (next.val + (usOf u).length - 1) % (usOf u).length = idx.val := by
        dsimp [next]
        by_cases hlt : idx.val + 1 < (usOf u).length
        · rw [Nat.mod_eq_of_lt hlt]
          have : idx.val + 1 + (usOf u).length - 1 = idx.val + (usOf u).length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]
        · have heq : idx.val + 1 = (usOf u).length := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      have hQnext : Q_u[next.val]'(Nat.lt_of_lt_of_eq next.isLt hlen.symm) = C₀ := by
        simp [Q_u, C₀, v_C]
      have hQprev : Q_u[(next.val + (usOf u).length - 1) % (usOf u).length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt next.isLt)) hlen.symm) = B₀ := by
        simp only [hprev, Q_u, B₀, v_B, List.getElem_ofFn]
      simp only [hQnext, hQprev]
      have hm0 : cut2cShiftZ k (cut2cMkColPt 0 ((1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • C₀)) =
          cut2cMkColPt 0 ((1 / 2 : ℝ) • P_A + (1 / 2 : ℝ) • P_C) := by
        rw [hShiftColAff2 _ _ _ _ _ _ (by norm_num), hPC]
      have hm1 : cut2cShiftZ k (cut2cMkColPt 1 (((pFund u).1 + C₀.1) / 2, mBotZ u v_C b)) =
          cut2cMkColPt 1 ((1 - α_C) • P_A + α_C • P_C) := by
        rw [hmC, hShiftColAff2 _ _ _ _ _ _ (by ring), hPC]
      have hc_swap : (1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_B + (1 / 3 : ℝ) • P_C =
          (1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_C + (1 / 3 : ℝ) • P_B := add_right_comm _ _ _
      have hC0 : cut2cShiftZ k (cut2cMkColPt 0 ((1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B₀ + (1 / 3 : ℝ) • C₀)) =
          cut2cMkColPt 0 ((1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_C + (1 / 3 : ℝ) • P_B) := by
        rw [hShiftColAff3, hPB, hPC, hc_swap]
      have hC1 : cut2cShiftZ k (cut2cMkColPt 1 ((1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B₀ + (1 / 3 : ℝ) • C₀)) =
          cut2cMkColPt 1 ((1 / 3 : ℝ) • P_A + (1 / 3 : ℝ) • P_C + (1 / 3 : ℝ) • P_B) := by
        rw [hShiftColAff3, hPB, hPC, hc_swap]
      rcases hx with hx1 | hx2
      · left; rw [hShiftConv3, hm0, hC0, hC1]; exact hx1
      · right; rw [hShiftConv3, hm0, hC1, hm1]; exact hx2
  
  refine ⟨?_, ?_⟩
  
  · intro b x hx0 hx1
    obtain ⟨τ_tri, hτ_tri, k_tri, hq_mem⟩ := hTriCover (x 0, x 2) ⟨hx0.1, hx0.2⟩
    obtain ⟨w₀, w₁, w₂, hw0, hw1, hw2, hws, hq_eq⟩ := (hConv3 _ _ _ (x 0, x 2)).mp hq_mem
    have hex_cyc : ∃ (a b_v c : Fin N₂) (ka kb kc : ℤ) (la lb lc : ℝ),
        ((a, b_v, c, ka, kb, kc) = (τ_tri.1, τ_tri.2.1, τ_tri.2.2, k_tri, sh₁ τ_tri + k_tri, sh₂ τ_tri + k_tri) ∨
         (a, b_v, c, ka, kb, kc) = (τ_tri.2.1, τ_tri.2.2, τ_tri.1, sh₁ τ_tri + k_tri, sh₂ τ_tri + k_tri, k_tri) ∨
         (a, b_v, c, ka, kb, kc) = (τ_tri.2.2, τ_tri.1, τ_tri.2.1, sh₂ τ_tri + k_tri, k_tri, sh₁ τ_tri + k_tri)) ∧
        0 ≤ lc ∧ lc ≤ la ∧ lc ≤ lb ∧ la + lb + lc = 1 ∧
        (x 0, x 2) = la • cut2eAddZ1 (pFund a) ka + lb • cut2eAddZ1 (pFund b_v) kb + lc • cut2eAddZ1 (pFund c) kc := by
      rcases le_total w₂ w₀ with h20 | h02
      · rcases le_total w₂ w₁ with h21 | h12
        · exact ⟨τ_tri.1, τ_tri.2.1, τ_tri.2.2, k_tri, sh₁ τ_tri + k_tri, sh₂ τ_tri + k_tri,
            w₀, w₁, w₂, Or.inl rfl, hw2, h20, h21, hws, hq_eq⟩
        · refine ⟨τ_tri.2.2, τ_tri.1, τ_tri.2.1, sh₂ τ_tri + k_tri, k_tri, sh₁ τ_tri + k_tri,
            w₂, w₀, w₁, Or.inr (Or.inr rfl), hw1, h12, h12.trans h20, by linarith, ?_⟩
          rw [hq_eq]; dsimp [cut2eLiftTri2D]; abel
      · rcases le_total w₀ w₁ with h01 | h10
        · refine ⟨τ_tri.2.1, τ_tri.2.2, τ_tri.1, sh₁ τ_tri + k_tri, sh₂ τ_tri + k_tri, k_tri,
            w₁, w₂, w₀, Or.inr (Or.inl rfl), hw0, h01, h02, by linarith, ?_⟩
          rw [hq_eq]; dsimp [cut2eLiftTri2D]; abel
        · refine ⟨τ_tri.2.2, τ_tri.1, τ_tri.2.1, sh₂ τ_tri + k_tri, k_tri, sh₁ τ_tri + k_tri,
            w₂, w₀, w₁, Or.inr (Or.inr rfl), hw1, h10.trans h02, h10, by linarith, ?_⟩
          rw [hq_eq]; dsimp [cut2eLiftTri2D]; abel
    obtain ⟨a, b_v, c, ka, kb, kc, la, lb, lc, hslot, hlc_nn, hlc_a, hlc_b, hl_sum, hq_cyc⟩ := hex_cyc
    have hslot_b :
        (b_v, c, a, kb, kc, ka) = (τ_tri.1, τ_tri.2.1, τ_tri.2.2, k_tri, sh₁ τ_tri + k_tri, sh₂ τ_tri + k_tri) ∨
        (b_v, c, a, kb, kc, ka) = (τ_tri.2.1, τ_tri.2.2, τ_tri.1, sh₁ τ_tri + k_tri, sh₂ τ_tri + k_tri, k_tri) ∨
        (b_v, c, a, kb, kc, ka) = (τ_tri.2.2, τ_tri.1, τ_tri.2.1, sh₂ τ_tri + k_tri, k_tri, sh₁ τ_tri + k_tri) := by
      rcases hslot with h1 | h2 | h3
      · injection h1 with ha hr; injection hr with hb hr; injection hr with hc hr
        injection hr with hka hr; injection hr with hkb hkc
        subst ha hb hc hka hkb hkc; exact Or.inr (Or.inl rfl)
      · injection h2 with ha hr; injection hr with hb hr; injection hr with hc hr
        injection hr with hka hr; injection hr with hkb hkc
        subst ha hb hc hka hkb hkc; exact Or.inr (Or.inr rfl)
      · injection h3 with ha hr; injection hr with hb hr; injection hr with hc hr
        injection hr with hka hr; injection hr with hkb hkc
        subst ha hb hc hka hkb hkc; exact Or.inl rfl
    obtain ⟨i_a, hvalid_a, hi_ab, hj_ac, hkb_eq, hkc_eq⟩ :=
      hTriToWedge τ_tri hτ_tri k_tri a b_v c ka kb kc hslot
    obtain ⟨i_b, hvalid_b, hi_bc, hj_ba, hkc_eq_b, hka_eq_b⟩ :=
      hTriToWedge τ_tri hτ_tri k_tri b_v c a kb kc ka hslot_b
    let j_a : Fin (usOf a).length := ⟨(i_a.val + 1) % (usOf a).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i_a.isLt)⟩
    let j_b : Fin (usOf b_v).length := ⟨(i_b.val + 1) % (usOf b_v).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i_b.isLt)⟩
    obtain ⟨α, hα_lo, hα_hi, hm_a, hm_opp⟩ := hMidRatio a i_a b
    have hm_b : (((pFund b_v).1 + (cut2eAddZ1 (pFund ((usOf b_v)[j_b.val]'j_b.isLt)) (shOf b_v j_b)).1) / 2,
        mBotZ b_v ((usOf b_v)[j_b.val]'j_b.isLt) b) =
        (1 - (1 - α)) • pFund b_v + (1 - α) • cut2eAddZ1 (pFund ((usOf b_v)[j_b.val]'j_b.isLt)) (shOf b_v j_b) := by
      have hopp := hm_opp (hi_ab ▸ j_b) (by cases hi_ab; exact hj_ba)
      cases hi_ab
      dsimp only [j_b] at hopp ⊢
      rw [hj_ba, sub_sub_cancel]
      exact hopp
    let P_a := cut2eAddZ1 (pFund a) ka
    let P_b := cut2eAddZ1 (pFund b_v) kb
    let P_c := cut2eAddZ1 (pFund c) kc
    have hP_b_a : cut2eAddZ1 (pFund ((usOf a)[i_a.val]'i_a.isLt)) (shOf a i_a + ka) = P_b := by
      simp only [hi_ab, P_b, hkb_eq, add_comm]
    have hP_c_a : cut2eAddZ1 (pFund ((usOf a)[j_a.val]'j_a.isLt)) (shOf a j_a + ka) = P_c := by
      simp only [j_a, hj_ac, P_c, hkc_eq, add_comm]
    have hP_c_b : cut2eAddZ1 (pFund ((usOf b_v)[i_b.val]'i_b.isLt)) (shOf b_v i_b + kb) = P_c := by
      simp only [hi_bc, P_c, hkc_eq_b, add_comm]
    have hP_a_b : cut2eAddZ1 (pFund ((usOf b_v)[j_b.val]'j_b.isLt)) (shOf b_v j_b + kb) = P_a := by
      simp only [j_b, hj_ba, P_a, hka_eq_b, add_comm]
    let μ₀ := la - lc
    let μ₁ := lb - lc
    let μ_c := 3 * lc
    have hq_a : (x 0, x 2) = μ₀ • P_a + μ₁ • P_b + μ_c • ((1 / 3 : ℝ) • P_a + (1 / 3 : ℝ) • P_b + (1 / 3 : ℝ) • P_c) := by
      rw [hq_cyc]
      ext <;> {
        simp only [P_a, P_b, P_c, μ₀, μ₁, μ_c, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      }
    have hq_b : (x 0, x 2) = μ₁ • P_b + μ₀ • P_a + μ_c • ((1 / 3 : ℝ) • P_b + (1 / 3 : ℝ) • P_a + (1 / 3 : ℝ) • P_c) := by
      rw [hq_cyc]
      ext <;> {
        simp only [P_a, P_b, P_c, μ₀, μ₁, μ_c, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      }
    rcases le_total μ_c (x 1) with hμc_le | hx1_le
    · rcases le_total μ₁ (α * (x 1 - μ_c) + (1 - x 1) / 2) with hμ1_le | hμ1_ge
      · refine ⟨a, ka, hCupIntro a ka b i_a hvalid_a x (Or.inl ⟨α, hm_a, ?_⟩)⟩
        rw [hP_b_a, hP_c_a]
        exact hHalfWedgeConv P_a P_b P_c α x μ₀ μ₁ μ_c (by linarith) hx1.1 hx1.2
          (by dsimp [μ₀]; linarith) (by dsimp [μ₁]; linarith) (by dsimp [μ_c]; linarith)
          (by dsimp [μ₀, μ₁, μ_c]; linarith) hq_a (Or.inl ⟨hμc_le, hμ1_le⟩)
      · refine ⟨b_v, kb, hCupIntro b_v kb b i_b hvalid_b x (Or.inr ⟨1 - α, hm_b, ?_⟩)⟩
        rw [hP_c_b, hP_a_b]
        exact hHalfWedgeConv P_b P_a P_c (1 - α) x μ₁ μ₀ μ_c (by linarith) hx1.1 hx1.2
          (by dsimp [μ₁]; linarith) (by dsimp [μ₀]; linarith) (by dsimp [μ_c]; linarith)
          (by dsimp [μ₀, μ₁, μ_c]; linarith) hq_b (Or.inl ⟨hμc_le, by dsimp [μ₀, μ₁, μ_c] at hμ1_ge ⊢; linarith⟩)
    · rcases le_total μ₁ ((1 - μ_c) / 2) with hμ1_le | hμ1_ge
      · refine ⟨a, ka, hCupIntro a ka b i_a hvalid_a x (Or.inl ⟨α, hm_a, ?_⟩)⟩
        rw [hP_b_a, hP_c_a]
        exact hHalfWedgeConv P_a P_b P_c α x μ₀ μ₁ μ_c (by linarith) hx1.1 hx1.2
          (by dsimp [μ₀]; linarith) (by dsimp [μ₁]; linarith) (by dsimp [μ_c]; linarith)
          (by dsimp [μ₀, μ₁, μ_c]; linarith) hq_a (Or.inr ⟨hx1_le, hμ1_le⟩)
      · refine ⟨b_v, kb, hCupIntro b_v kb b i_b hvalid_b x (Or.inr ⟨1 - α, hm_b, ?_⟩)⟩
        rw [hP_c_b, hP_a_b]
        exact hHalfWedgeConv P_b P_a P_c (1 - α) x μ₁ μ₀ μ_c (by linarith) hx1.1 hx1.2
          (by dsimp [μ₁]; linarith) (by dsimp [μ₀]; linarith) (by dsimp [μ_c]; linarith)
          (by dsimp [μ₀, μ₁, μ_c]; linarith) hq_b (Or.inr ⟨hx1_le, by dsimp [μ₀, μ₁, μ_c] at hμ1_ge ⊢; linarith⟩)
  
  · intro b u₁ u₂ k₁ k₂ hne
    dsimp only
    set Q₁ := List.ofFn (fun i : Fin (usOf u₁).length =>
      cut2eAddZ1 (pFund ((usOf u₁)[i.val]'i.isLt)) (shOf u₁ i))
    set Q₂ := List.ofFn (fun i : Fin (usOf u₂).length =>
      cut2eAddZ1 (pFund ((usOf u₂)[i.val]'i.isLt)) (shOf u₂ i))
    set M₁ := cut2cSlantedCupModelSet (pFund u₁) (usOf u₁) Q₁
      (fun v => mBotZ u₁ v b) (decide (u₁ ∉ cyc₂_m ∧ u₁ ∉ cyc₂_p))
    set M₂ := cut2cSlantedCupModelSet (pFund u₂) (usOf u₂) Q₂
      (fun v => mBotZ u₂ v b) (decide (u₂ ∉ cyc₂_m ∧ u₂ ∉ cyc₂_p))
    have hWallInter : ∀ x : R3, cut2cShiftZ (-k₁) x ∈ M₁ → cut2cShiftZ (-k₂) x ∈ M₂ →
        ∀ hlen₁ : Q₁.length = (usOf u₁).length,
        ∃ i : Fin (usOf u₁).length,
          (usOf u₁)[i.val]'i.isLt = u₂ ∧
          k₂ = k₁ + shOf u₁ i ∧
          cut2cShiftZ (-k₁) x ∈ cut2cDualWallSet (pFund u₁) (usOf u₁) Q₁
            (fun v => mBotZ u₁ v b) (decide (u₁ ∉ cyc₂_m ∧ u₁ ∉ cyc₂_p)) i hlen₁ := by
      intro x hx1 hx2 hlen₁
      obtain ⟨idx₁, hvalid₁, helim₁⟩ := hCupElim u₁ k₁ b x hx1
      obtain ⟨idx₂, hvalid₂, helim₂⟩ := hCupElim u₂ k₂ b x hx2
      let next₁ : Fin (usOf u₁).length := ⟨(idx₁.val + 1) % (usOf u₁).length, Nat.mod_lt _ (Nat.zero_lt_of_lt idx₁.isLt)⟩
      let next₂ : Fin (usOf u₂).length := ⟨(idx₂.val + 1) % (usOf u₂).length, Nat.mod_lt _ (Nat.zero_lt_of_lt idx₂.isLt)⟩
      obtain ⟨α_B₁, hαB1_lo, hαB1_hi, hm_B₁, hm_B₁_opp⟩ := hMidRatio u₁ idx₁ b
      obtain ⟨α_C₁, hαC1_lo, hαC1_hi, hm_C₁, hm_C₁_opp⟩ := hMidRatio u₁ next₁ b
      obtain ⟨α_B₂₀, hαB2_lo, hαB2_hi, hm_B₂₀, _⟩ := hMidRatio u₂ idx₂ b
      obtain ⟨α_C₂₀, hαC2_lo, hαC2_hi, hm_C₂₀, _⟩ := hMidRatio u₂ next₂ b
      have hx_hw₁ := helim₁ α_B₁ α_C₁ hm_B₁ hm_C₁
      have hx_hw₂₀ := helim₂ α_B₂₀ α_C₂₀ hm_B₂₀ hm_C₂₀
      let P_A₁ := cut2eAddZ1 (pFund u₁) k₁
      let P_B₁ := cut2eAddZ1 (pFund ((usOf u₁)[idx₁.val]'idx₁.isLt)) (shOf u₁ idx₁ + k₁)
      let P_C₁ := cut2eAddZ1 (pFund ((usOf u₁)[next₁.val]'next₁.isLt)) (shOf u₁ next₁ + k₁)
      let P_A₂ := cut2eAddZ1 (pFund u₂) k₂
      let P_B₂ := cut2eAddZ1 (pFund ((usOf u₂)[idx₂.val]'idx₂.isLt)) (shOf u₂ idx₂ + k₂)
      let P_C₂ := cut2eAddZ1 (pFund ((usOf u₂)[next₂.val]'next₂.isLt)) (shOf u₂ next₂ + k₂)
      obtain ⟨hdet₁_0, τ₁, hτ₁, k_t₁₀, _, hverts₁_0⟩ := hFanTri u₁ idx₁ hvalid₁
      obtain ⟨hdet₂_0, τ₂, hτ₂, k_t₂₀, _, hverts₂_0⟩ := hFanTri u₂ idx₂ hvalid₂
      have hdet₁ : 0 < det2D (P_B₁ - P_A₁) (P_C₁ - P_A₁) := by
        convert hdet₁_0 using 2 <;> {
          ext
          · simp only [P_A₁, P_B₁, P_C₁, next₁, cut2eAddZ1, Prod.fst_sub]
          · simp only [P_A₁, P_B₁, P_C₁, next₁, cut2eAddZ1, Prod.snd_sub, Int.cast_add]; ring
        }
      have hdet₁_swap : det2D (P_C₁ - P_A₁) (P_B₁ - P_A₁) ≠ 0 := by
        have : det2D (P_C₁ - P_A₁) (P_B₁ - P_A₁) = - det2D (P_B₁ - P_A₁) (P_C₁ - P_A₁) := by
          simp [det2D]; ring
        linarith
      have hdet₂ : 0 < det2D (P_B₂ - P_A₂) (P_C₂ - P_A₂) := by
        convert hdet₂_0 using 2 <;> {
          ext
          · simp only [P_A₂, P_B₂, P_C₂, next₂, cut2eAddZ1, Prod.fst_sub]
          · simp only [P_A₂, P_B₂, P_C₂, next₂, cut2eAddZ1, Prod.snd_sub, Int.cast_add]; ring
        }
      have hdet₂_swap : det2D (P_C₂ - P_A₂) (P_B₂ - P_A₂) ≠ 0 := by
        have : det2D (P_C₂ - P_A₂) (P_B₂ - P_A₂) = - det2D (P_B₂ - P_A₂) (P_C₂ - P_A₂) := by
          simp [det2D]; ring
        linarith
      have hTriDist2D : ∀ X₀ X₁ X₂ : ℝ × ℝ, det2D (X₁ - X₀) (X₂ - X₀) ≠ 0 →
          X₀ ≠ X₁ ∧ X₁ ≠ X₂ ∧ X₀ ≠ X₂ := by
        intro X₀ X₁ X₂ hd
        refine ⟨?_, ?_, ?_⟩
        · intro h; subst h; apply hd; simp [det2D]
        · intro h; subst h; apply hd; simp [det2D]; ring
        · intro h; subst h; apply hd; simp [det2D]
      obtain ⟨h1_AB, h1_BC, h1_AC⟩ := hTriDist2D P_A₁ P_B₁ P_C₁ hdet₁.ne'
      obtain ⟨h2_AB, h2_BC, h2_AC⟩ := hTriDist2D P_A₂ P_B₂ P_C₂ hdet₂.ne'
      have hLiftSet : ∀ (τ : CombTri N₂) (kt k : ℤ) (p₀ b₀ c₀ : ℝ × ℝ),
          tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ kt) = {p₀, b₀, c₀} →
          tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ (kt + k)) =
            {cut2eAddZ1 p₀ k, cut2eAddZ1 b₀ k, cut2eAddZ1 c₀ k} := by
        intro τ kt k p₀ b₀ c₀ hv
        have himg := congrArg (Set.image (fun p => cut2eAddZ1 p k)) hv
        simp only [tri2Verts, cut2eLiftTri2D, Set.image_insert_eq, Set.image_singleton,
          hAddZ1Add, add_assoc] at himg
        exact himg
      have hverts₁ : tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ₁ (k_t₁₀ + k₁)) = {P_A₁, P_B₁, P_C₁} := by
        have h := hLiftSet τ₁ k_t₁₀ k₁ _ _ _ hverts₁_0
        simpa only [P_A₁, P_B₁, P_C₁, hAddZ1Add] using h
      have hverts₂ : tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ₂ (k_t₂₀ + k₂)) = {P_A₂, P_B₂, P_C₂} := by
        have h := hLiftSet τ₂ k_t₂₀ k₂ _ _ _ hverts₂_0
        simpa only [P_A₂, P_B₂, P_C₂, hAddZ1Add] using h
      let q := (x 0, x 2)
      have hq_in₁ : q ∈ triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ₁ (k_t₁₀ + k₁)) := by
        change q ∈ convexHull ℝ (tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ₁ (k_t₁₀ + k₁)))
        rw [hverts₁, hConv3]
        rcases hx_hw₁ with hB1 | hC1
        · obtain ⟨_, ⟨h0, h1, h2, _, _⟩, _, _, _⟩ := hHalfWedgeFwd P_A₁ P_B₁ P_C₁ α_B₁ x hdet₁.ne' hαB1_lo hαB1_hi hB1
          exact ⟨_, _, _, by linarith, h1, h2, by dsimp [cramer₀]; ring, (hCramerRec P_A₁ P_B₁ P_C₁ q hdet₁.ne').symm⟩
        · obtain ⟨_, ⟨h0, h1, h2, _, _⟩, _, _, _⟩ := hHalfWedgeFwd P_A₁ P_C₁ P_B₁ α_C₁ x hdet₁_swap hαC1_lo hαC1_hi hC1
          refine ⟨cramer₀ P_A₁ P_C₁ P_B₁ q, cramer₂ P_A₁ P_C₁ P_B₁ q, cramer₁ P_A₁ P_C₁ P_B₁ q,
            by linarith, h2, h1, by dsimp [cramer₀]; ring, ?_⟩
          have hr := hCramerRec P_A₁ P_C₁ P_B₁ q hdet₁_swap
          exact ((by abel : cramer₀ P_A₁ P_C₁ P_B₁ q • P_A₁ + cramer₂ P_A₁ P_C₁ P_B₁ q • P_B₁ + cramer₁ P_A₁ P_C₁ P_B₁ q • P_C₁ =
            cramer₀ P_A₁ P_C₁ P_B₁ q • P_A₁ + cramer₁ P_A₁ P_C₁ P_B₁ q • P_C₁ + cramer₂ P_A₁ P_C₁ P_B₁ q • P_B₁).trans hr).symm
      have hq_in₂ : q ∈ triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ₂ (k_t₂₀ + k₂)) := by
        change q ∈ convexHull ℝ (tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ₂ (k_t₂₀ + k₂)))
        rw [hverts₂, hConv3]
        rcases hx_hw₂₀ with hB2 | hC2
        · obtain ⟨_, ⟨h0, h1, h2, _, _⟩, _, _, _⟩ := hHalfWedgeFwd P_A₂ P_B₂ P_C₂ α_B₂₀ x hdet₂.ne' hαB2_lo hαB2_hi hB2
          exact ⟨_, _, _, by linarith, h1, h2, by dsimp [cramer₀]; ring, (hCramerRec P_A₂ P_B₂ P_C₂ q hdet₂.ne').symm⟩
        · obtain ⟨_, ⟨h0, h1, h2, _, _⟩, _, _, _⟩ := hHalfWedgeFwd P_A₂ P_C₂ P_B₂ α_C₂₀ x hdet₂_swap hαC2_lo hαC2_hi hC2
          refine ⟨cramer₀ P_A₂ P_C₂ P_B₂ q, cramer₂ P_A₂ P_C₂ P_B₂ q, cramer₁ P_A₂ P_C₂ P_B₂ q,
            by linarith, h2, h1, by dsimp [cramer₀]; ring, ?_⟩
          have hr := hCramerRec P_A₂ P_C₂ P_B₂ q hdet₂_swap
          exact ((by abel : cramer₀ P_A₂ P_C₂ P_B₂ q • P_A₂ + cramer₂ P_A₂ P_C₂ P_B₂ q • P_B₂ + cramer₁ P_A₂ P_C₂ P_B₂ q • P_C₂ =
            cramer₀ P_A₂ P_C₂ P_B₂ q • P_A₂ + cramer₁ P_A₂ P_C₂ P_B₂ q • P_C₂ + cramer₂ P_A₂ P_C₂ P_B₂ q • P_B₂).trans hr).symm
      have hq_inter : q ∈ convexHull ℝ (({P_A₁, P_B₁, P_C₁} : Set (ℝ × ℝ)) ∩ {P_A₂, P_B₂, P_C₂}) := by
        have hinter_eq := (hTriInter τ₁ hτ₁ (k_t₁₀ + k₁) τ₂ hτ₂ (k_t₂₀ + k₂)).2
        rw [hverts₁, hverts₂] at hinter_eq
        rw [← hinter_eq]
        exact ⟨hq_in₁, hq_in₂⟩
      
      have hex_γ : ∃ γ : (ℝ × ℝ) → ℝ,
          (∀ p, 0 ≤ γ p) ∧
          (∀ p, p ∉ (({P_A₁, P_B₁, P_C₁} : Set (ℝ × ℝ)) ∩ {P_A₂, P_B₂, P_C₂}) → γ p = 0) ∧
          γ P_A₁ + γ P_B₁ + γ P_C₁ = 1 ∧
          γ P_A₁ • P_A₁ + γ P_B₁ • P_B₁ + γ P_C₁ • P_C₁ = q ∧
          γ P_A₂ + γ P_B₂ + γ P_C₂ = 1 ∧
          γ P_A₂ • P_A₂ + γ P_B₂ • P_B₂ + γ P_C₂ • P_C₂ = q := by
        classical
        let T₁_fin : Finset (ℝ × ℝ) := {P_A₁, P_B₁, P_C₁}
        let T₂_fin : Finset (ℝ × ℝ) := {P_A₂, P_B₂, P_C₂}
        let S_inter : Finset (ℝ × ℝ) := T₁_fin ∩ T₂_fin
        have hcoe : (↑S_inter : Set (ℝ × ℝ)) = ({P_A₁, P_B₁, P_C₁} : Set (ℝ × ℝ)) ∩ {P_A₂, P_B₂, P_C₂} := by
          simp [S_inter, T₁_fin, T₂_fin]
        rw [← hcoe] at hq_inter
        obtain ⟨w, hw_nn, hw_sum, hw_cm⟩ := Finset.mem_convexHull.mp hq_inter
        rw [Finset.centerMass_eq_of_sum_1 _ id hw_sum] at hw_cm
        simp only [id_eq] at hw_cm
        let γ : (ℝ × ℝ) → ℝ := fun p => if p ∈ S_inter then w p else 0
        have hγ_nn : ∀ p, 0 ≤ γ p := fun p => by
          dsimp [γ]; split_ifs with hp
          · exact hw_nn p hp
          · norm_num
        have hγ_out_fin : ∀ p, p ∉ S_inter → γ p = 0 := fun p hp => by simp [γ, hp]
        have hγ_out : ∀ p, p ∉ (({P_A₁, P_B₁, P_C₁} : Set (ℝ × ℝ)) ∩ {P_A₂, P_B₂, P_C₂}) → γ p = 0 := by
          intro p hp; rw [← hcoe] at hp; exact hγ_out_fin p (by simpa using hp)
        have hexpand : ∀ (X₀ X₁ X₂ : ℝ × ℝ), X₀ ≠ X₁ → X₁ ≠ X₂ → X₀ ≠ X₂ →
            S_inter ⊆ ({X₀, X₁, X₂} : Finset (ℝ × ℝ)) →
            γ X₀ + γ X₁ + γ X₂ = 1 ∧ γ X₀ • X₀ + γ X₁ • X₁ + γ X₂ • X₂ = q := by
          intro X₀ X₁ X₂ h01 h12 h02 hsub_fin
          have hs1 : ∑ p ∈ ({X₀, X₁, X₂} : Finset (ℝ × ℝ)), γ p = 1 := by
            rw [← Finset.sum_subset hsub_fin (fun p _ hp => hγ_out_fin p hp)]
            have heq : ∑ p ∈ S_inter, γ p = ∑ p ∈ S_inter, w p :=
              Finset.sum_congr rfl (fun p hp => by simp [γ, hp])
            rw [heq, hw_sum]
          have hs2 : ∑ p ∈ ({X₀, X₁, X₂} : Finset (ℝ × ℝ)), γ p • p = q := by
            rw [← Finset.sum_subset hsub_fin (fun p _ hp => by simp [hγ_out_fin p hp])]
            have heq : ∑ p ∈ S_inter, γ p • p = ∑ p ∈ S_inter, w p • p :=
              Finset.sum_congr rfl (fun p hp => by simp [γ, hp])
            rw [heq, hw_cm]
          have hn0 : X₀ ∉ ({X₁, X₂} : Finset (ℝ × ℝ)) := by simp [h01, h02]
          have hn1 : X₁ ∉ ({X₂} : Finset (ℝ × ℝ)) := by simp [h12]
          rw [Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_singleton, ← add_assoc] at hs1 hs2
          exact ⟨hs1, hs2⟩
        obtain ⟨h1_s, h1_q⟩ := hexpand P_A₁ P_B₁ P_C₁ h1_AB h1_BC h1_AC Finset.inter_subset_left
        obtain ⟨h2_s, h2_q⟩ := hexpand P_A₂ P_B₂ P_C₂ h2_AB h2_BC h2_AC Finset.inter_subset_right
        exact ⟨γ, hγ_nn, hγ_out, h1_s, h1_q, h2_s, h2_q⟩
      obtain ⟨γ, hγ_nn, hγ_out, hγ_s1, hγ_q1, hγ_s2, hγ_q2⟩ := hex_γ
      have hPA_ne : P_A₁ ≠ P_A₂ := by
        intro heq
        obtain ⟨hu, hk⟩ := hLiftInj u₁ u₂ k₁ k₂ heq
        exact hne (Prod.ext hu hk)
      have hγ_PA1 : 1 / 3 ≤ γ P_A₁ := by
        rcases hx_hw₁ with hB1 | hC1
        · obtain ⟨_, ⟨h0, _⟩, _⟩ := hHalfWedgeFwd P_A₁ P_B₁ P_C₁ α_B₁ x hdet₁.ne' hαB1_lo hαB1_hi hB1
          obtain ⟨hc0, _, _⟩ := hCramerUniq P_A₁ P_B₁ P_C₁ q (γ P_A₁) (γ P_B₁) (γ P_C₁) hdet₁.ne' hγ_s1 hγ_q1
          linarith
        · obtain ⟨_, ⟨h0, _⟩, _⟩ := hHalfWedgeFwd P_A₁ P_C₁ P_B₁ α_C₁ x hdet₁_swap hαC1_lo hαC1_hi hC1
          obtain ⟨hc0, _, _⟩ := hCramerUniq P_A₁ P_C₁ P_B₁ q (γ P_A₁) (γ P_C₁) (γ P_B₁) hdet₁_swap
            (by linarith) (by rw [← hγ_q1]; abel)
          linarith
      have hγ_PA2 : 1 / 3 ≤ γ P_A₂ := by
        rcases hx_hw₂₀ with hB2 | hC2
        · obtain ⟨_, ⟨h0, _⟩, _⟩ := hHalfWedgeFwd P_A₂ P_B₂ P_C₂ α_B₂₀ x hdet₂.ne' hαB2_lo hαB2_hi hB2
          obtain ⟨hc0, _, _⟩ := hCramerUniq P_A₂ P_B₂ P_C₂ q (γ P_A₂) (γ P_B₂) (γ P_C₂) hdet₂.ne' hγ_s2 hγ_q2
          linarith
        · obtain ⟨_, ⟨h0, _⟩, _⟩ := hHalfWedgeFwd P_A₂ P_C₂ P_B₂ α_C₂₀ x hdet₂_swap hαC2_lo hαC2_hi hC2
          obtain ⟨hc0, _, _⟩ := hCramerUniq P_A₂ P_C₂ P_B₂ q (γ P_A₂) (γ P_C₂) (γ P_B₂) hdet₂_swap
            (by linarith) (by rw [← hγ_q2]; abel)
          linarith
      have hPA2_in1 : P_A₂ = P_B₁ ∨ P_A₂ = P_C₁ := by
        by_contra hnot
        rw [not_or] at hnot
        have hout : P_A₂ ∉ (({P_A₁, P_B₁, P_C₁} : Set (ℝ × ℝ)) ∩ {P_A₂, P_B₂, P_C₂}) := by
          simp [hPA_ne.symm, hnot.1, hnot.2]
        linarith [hγ_out P_A₂ hout]
      have hPA1_in2 : P_A₁ = P_B₂ ∨ P_A₁ = P_C₂ := by
        by_contra hnot
        rw [not_or] at hnot
        have hout : P_A₁ ∉ (({P_A₁, P_B₁, P_C₁} : Set (ℝ × ℝ)) ∩ {P_A₂, P_B₂, P_C₂}) := by
          simp [hPA_ne, hnot.1, hnot.2]
        linarith [hγ_out P_A₁ hout]
      
      have hSpineMem : ∀ (X₀ X₁ X₂ : ℝ × ℝ) (α τ : ℝ),
          0 ≤ τ → τ ≤ 1 →
          let c_T := (1 / 3 : ℝ) • X₀ + (1 / 3 : ℝ) • X₁ + (1 / 3 : ℝ) • X₂
          (1 - τ) • cut2cMkColPt 0 c_T + τ • cut2cMkColPt 1 c_T ∈ halfWedgeSet X₀ X₁ X₂ α := by
        intro X₀ X₁ X₂ α τ hτ0 hτ1
        dsimp only
        right
        refine (hConv4 _ _ _ _ _).mpr ⟨0, 0, 1 - τ, τ, by norm_num, by norm_num, by linarith, hτ0, by ring, ?_⟩
        simp
      
      have hSide1 : ∃ (i₁ : Fin (usOf u₁).length) (α₁ : ℝ) (P_W₁ : ℝ × ℝ),
          (usOf u₁)[i₁.val]'i₁.isLt = u₂ ∧
          k₂ = k₁ + shOf u₁ i₁ ∧
          1 / 3 < α₁ ∧ α₁ < 2 / 3 ∧
          (∀ j : Fin (usOf u₂).length, (usOf u₂)[j.val]'j.isLt = u₁ →
            (((pFund u₂).1 + (cut2eAddZ1 (pFund u₁) (shOf u₂ j)).1) / 2, mBotZ u₂ u₁ b) =
              α₁ • pFund u₂ + (1 - α₁) • cut2eAddZ1 (pFund u₁) (shOf u₂ j)) ∧
          det2D (P_A₂ - P_A₁) (P_W₁ - P_A₁) ≠ 0 ∧
          x ∈ halfWedgeSet P_A₁ P_A₂ P_W₁ α₁ ∧
          γ P_A₁ + γ P_A₂ + γ P_W₁ = 1 ∧
          γ P_A₁ • P_A₁ + γ P_A₂ • P_A₂ + γ P_W₁ • P_W₁ = q ∧
          ((let c_T := (1 / 3 : ℝ) • P_A₁ + (1 / 3 : ℝ) • P_A₂ + (1 / 3 : ℝ) • P_W₁
            let m_0 := cut2cMkColPt 0 ((1 / 2 : ℝ) • P_A₁ + (1 / 2 : ℝ) • P_A₂)
            let m_1 := cut2cMkColPt 1 ((1 - α₁) • P_A₁ + α₁ • P_A₂)
            x ∈ convexHull ℝ ({m_0, cut2cMkColPt 0 c_T, cut2cMkColPt 1 c_T} : Set R3) ∪
                convexHull ℝ ({m_0, cut2cMkColPt 1 c_T, m_1} : Set R3)) →
           cut2cShiftZ (-k₁) x ∈ cut2cDualWallSet (pFund u₁) (usOf u₁) Q₁
             (fun v => mBotZ u₁ v b) (decide (u₁ ∉ cyc₂_m ∧ u₁ ∉ cyc₂_p)) i₁ hlen₁) := by
        obtain ⟨hwall_B, hwall_C⟩ := hWallIntro u₁ k₁ b idx₁ hvalid₁ hlen₁
        rcases hPA2_in1 with hB_eq | hC_eq
        · obtain ⟨hu_eq, hk_eq⟩ := hLiftInj _ _ _ _ hB_eq.symm
          refine ⟨idx₁, α_B₁, P_C₁, hu_eq, by linarith, hαB1_lo, hαB1_hi, ?_,
            by rw [hB_eq]; exact hdet₁.ne', ?_, by rw [hB_eq]; exact hγ_s1,
            by rw [hB_eq]; exact hγ_q1, ?_⟩
          · intro j hj
            have hopp := hm_B₁_opp (hu_eq ▸ j) (by cases hu_eq; exact hj)
            cases hu_eq; exact hopp
          · rw [hB_eq]
            rcases hx_hw₁ with hB1 | hC1
            · exact hB1
            · obtain ⟨⟨hτ0, hτ1⟩, _, hspine, _, _⟩ := hHalfWedgeFwd P_A₁ P_C₁ P_B₁ α_C₁ x hdet₁_swap hαC1_lo hαC1_hi hC1
              obtain ⟨_, _, hc2⟩ := hCramerUniq P_A₁ P_C₁ P_B₁ q (γ P_A₁) (γ P_C₁) (γ P_B₁) hdet₁_swap
                (by linarith) (by rw [← hγ_q1]; abel)
              have hsp := hspine (by rw [hc2, ← hB_eq]; exact hγ_PA2)
              have hc_eq : (1 / 3 : ℝ) • P_A₁ + (1 / 3 : ℝ) • P_C₁ + (1 / 3 : ℝ) • P_B₁ =
                  (1 / 3 : ℝ) • P_A₁ + (1 / 3 : ℝ) • P_B₁ + (1 / 3 : ℝ) • P_C₁ := add_right_comm _ _ _
              rw [hc_eq] at hsp; rw [hsp]
              exact hSpineMem P_A₁ P_B₁ P_C₁ α_B₁ (x 1) hτ0 hτ1
          · rw [hB_eq]; exact hwall_B α_B₁ x hm_B₁
        · obtain ⟨hu_eq, hk_eq⟩ := hLiftInj _ _ _ _ hC_eq.symm
          refine ⟨next₁, α_C₁, P_B₁, hu_eq, by linarith, hαC1_lo, hαC1_hi, ?_,
            by rw [hC_eq]; exact hdet₁_swap, ?_, by rw [hC_eq]; linarith,
            by rw [hC_eq, ← hγ_q1]; abel, ?_⟩
          · intro j hj
            have hopp := hm_C₁_opp (hu_eq ▸ j) (by cases hu_eq; exact hj)
            cases hu_eq; exact hopp
          · rw [hC_eq]
            rcases hx_hw₁ with hB1 | hC1
            · obtain ⟨⟨hτ0, hτ1⟩, _, hspine, _, _⟩ := hHalfWedgeFwd P_A₁ P_B₁ P_C₁ α_B₁ x hdet₁.ne' hαB1_lo hαB1_hi hB1
              obtain ⟨_, _, hc2⟩ := hCramerUniq P_A₁ P_B₁ P_C₁ q (γ P_A₁) (γ P_B₁) (γ P_C₁) hdet₁.ne' hγ_s1 hγ_q1
              have hsp := hspine (by rw [hc2, ← hC_eq]; exact hγ_PA2)
              have hc_eq : (1 / 3 : ℝ) • P_A₁ + (1 / 3 : ℝ) • P_B₁ + (1 / 3 : ℝ) • P_C₁ =
                  (1 / 3 : ℝ) • P_A₁ + (1 / 3 : ℝ) • P_C₁ + (1 / 3 : ℝ) • P_B₁ := add_right_comm _ _ _
              rw [hc_eq] at hsp; rw [hsp]
              exact hSpineMem P_A₁ P_C₁ P_B₁ α_C₁ (x 1) hτ0 hτ1
            · exact hC1
          · rw [hC_eq]; exact hwall_C α_C₁ x hm_C₁
      obtain ⟨i₁, α₁, P_W₁, hi₁_u, hk₂_eq, hα₁_lo, hα₁_hi, hopp_u₂, hdet_W₁, hx_W₁, hs_W₁, hq_W₁, hwall_W₁⟩ := hSide1
      
      have hSide2 : ∃ P_W₂ : ℝ × ℝ,
          det2D (P_A₁ - P_A₂) (P_W₂ - P_A₂) ≠ 0 ∧
          x ∈ halfWedgeSet P_A₂ P_A₁ P_W₂ (1 - α₁) ∧
          γ P_A₂ + γ P_A₁ + γ P_W₂ = 1 ∧
          γ P_A₂ • P_A₂ + γ P_A₁ • P_A₁ + γ P_W₂ • P_W₂ = q := by
        rcases hPA1_in2 with hB2_eq | hC2_eq
        · obtain ⟨hu2_eq, _⟩ := hLiftInj _ _ _ _ hB2_eq.symm
          have hm_B₂' : (((pFund u₂).1 + (cut2eAddZ1 (pFund ((usOf u₂)[idx₂.val]'idx₂.isLt)) (shOf u₂ idx₂)).1) / 2,
              mBotZ u₂ ((usOf u₂)[idx₂.val]'idx₂.isLt) b) =
              (1 - (1 - α₁)) • pFund u₂ + (1 - α₁) • cut2eAddZ1 (pFund ((usOf u₂)[idx₂.val]'idx₂.isLt)) (shOf u₂ idx₂) := by
            have hopp := hopp_u₂ idx₂ hu2_eq
            simpa [hu2_eq, sub_sub_cancel] using hopp
          have hx_hw₂ := helim₂ (1 - α₁) α_C₂₀ hm_B₂' hm_C₂₀
          refine ⟨P_C₂, by rw [hB2_eq]; exact hdet₂.ne', ?_, by rw [hB2_eq]; exact hγ_s2, by rw [hB2_eq]; exact hγ_q2⟩
          rw [hB2_eq]
          rcases hx_hw₂ with hB2 | hC2
          · exact hB2
          · obtain ⟨⟨hτ0, hτ1⟩, _, hspine, _, _⟩ := hHalfWedgeFwd P_A₂ P_C₂ P_B₂ α_C₂₀ x hdet₂_swap hαC2_lo hαC2_hi hC2
            obtain ⟨_, _, hc2⟩ := hCramerUniq P_A₂ P_C₂ P_B₂ q (γ P_A₂) (γ P_C₂) (γ P_B₂) hdet₂_swap
              (by linarith) (by rw [← hγ_q2]; abel)
            have hsp := hspine (by rw [hc2, ← hB2_eq]; exact hγ_PA1)
            have hc_eq : (1 / 3 : ℝ) • P_A₂ + (1 / 3 : ℝ) • P_C₂ + (1 / 3 : ℝ) • P_B₂ =
                (1 / 3 : ℝ) • P_A₂ + (1 / 3 : ℝ) • P_B₂ + (1 / 3 : ℝ) • P_C₂ := add_right_comm _ _ _
            rw [hc_eq] at hsp; rw [hsp]
            exact hSpineMem P_A₂ P_B₂ P_C₂ (1 - α₁) (x 1) hτ0 hτ1
        · obtain ⟨hu2_eq, _⟩ := hLiftInj _ _ _ _ hC2_eq.symm
          have hm_C₂' : (((pFund u₂).1 + (cut2eAddZ1 (pFund ((usOf u₂)[next₂.val]'next₂.isLt)) (shOf u₂ next₂)).1) / 2,
              mBotZ u₂ ((usOf u₂)[next₂.val]'next₂.isLt) b) =
              (1 - (1 - α₁)) • pFund u₂ + (1 - α₁) • cut2eAddZ1 (pFund ((usOf u₂)[next₂.val]'next₂.isLt)) (shOf u₂ next₂) := by
            have hopp := hopp_u₂ next₂ hu2_eq
            simpa [hu2_eq, sub_sub_cancel] using hopp
          have hx_hw₂ := helim₂ α_B₂₀ (1 - α₁) hm_B₂₀ hm_C₂'
          refine ⟨P_B₂, by rw [hC2_eq]; exact hdet₂_swap, ?_, by rw [hC2_eq]; linarith, by rw [hC2_eq, ← hγ_q2]; abel⟩
          rw [hC2_eq]
          rcases hx_hw₂ with hB2 | hC2
          · obtain ⟨⟨hτ0, hτ1⟩, _, hspine, _, _⟩ := hHalfWedgeFwd P_A₂ P_B₂ P_C₂ α_B₂₀ x hdet₂.ne' hαB2_lo hαB2_hi hB2
            obtain ⟨_, _, hc2⟩ := hCramerUniq P_A₂ P_B₂ P_C₂ q (γ P_A₂) (γ P_B₂) (γ P_C₂) hdet₂.ne' hγ_s2 hγ_q2
            have hsp := hspine (by rw [hc2, ← hC2_eq]; exact hγ_PA1)
            have hc_eq : (1 / 3 : ℝ) • P_A₂ + (1 / 3 : ℝ) • P_B₂ + (1 / 3 : ℝ) • P_C₂ =
                (1 / 3 : ℝ) • P_A₂ + (1 / 3 : ℝ) • P_C₂ + (1 / 3 : ℝ) • P_B₂ := add_right_comm _ _ _
            rw [hc_eq] at hsp; rw [hsp]
            exact hSpineMem P_A₂ P_C₂ P_B₂ (1 - α₁) (x 1) hτ0 hτ1
          · exact hC2
      obtain ⟨P_W₂, hdet_W₂, hx_W₂, hs_W₂, hq_W₂⟩ := hSide2
      have hlamW_eq : γ P_W₁ = γ P_W₂ := by linarith
      obtain ⟨⟨hτ0, hτ1⟩, ⟨_, _, hW1_nn, hW1_le_A1, _⟩, _, hbd1_hi, hbd1_lo⟩ :=
        hHalfWedgeFwd P_A₁ P_A₂ P_W₁ α₁ x hdet_W₁ hα₁_lo hα₁_hi hx_W₁
      obtain ⟨_, _, _, hbd2_hi, hbd2_lo⟩ :=
        hHalfWedgeFwd P_A₂ P_A₁ P_W₂ (1 - α₁) x hdet_W₂ (by linarith) (by linarith) hx_W₂
      obtain ⟨hc1_0, hc1_1, hc1_2⟩ := hCramerUniq P_A₁ P_A₂ P_W₁ q (γ P_A₁) (γ P_A₂) (γ P_W₁) hdet_W₁ hs_W₁ hq_W₁
      obtain ⟨hc2_0, hc2_1, hc2_2⟩ := hCramerUniq P_A₂ P_A₁ P_W₂ q (γ P_A₂) (γ P_A₁) (γ P_W₂) hdet_W₂ hs_W₂ hq_W₂
      rw [hc1_1, hc1_2] at hbd1_hi hbd1_lo
      rw [hc1_0, hc1_2] at hW1_le_A1
      rw [hc2_1, hc2_2, ← hlamW_eq] at hbd2_hi hbd2_lo
      let μ₀ := γ P_A₁ - γ P_W₁
      let μ₁ := γ P_A₂ - γ P_W₁
      let μ_c := 3 * γ P_W₁
      have hq_wall : (x 0, x 2) = μ₀ • P_A₁ + μ₁ • P_A₂ +
          μ_c • ((1 / 3 : ℝ) • P_A₁ + (1 / 3 : ℝ) • P_A₂ + (1 / 3 : ℝ) • P_W₁) := by
        dsimp [q] at hq_W₁
        rw [← hq_W₁]
        ext <;> {
          simp only [μ₀, μ₁, μ_c, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        }
      have hwall_eq : (μ_c ≤ x 1 ∧ μ₁ = α₁ * (x 1 - μ_c) + (1 - x 1) / 2) ∨
          (x 1 ≤ μ_c ∧ μ₁ = (1 - μ_c) / 2) := by
        rcases le_total (3 * γ P_W₁) (x 1) with hle | hge
        · left; refine ⟨hle, ?_⟩
          have hb1 := hbd1_hi hle
          have hb2 := hbd2_hi hle
          dsimp [μ₁, μ_c]; nlinarith
        · right; refine ⟨hge, ?_⟩
          have hb1 := hbd1_lo hge
          have hb2 := hbd2_lo hge
          dsimp [μ₁, μ_c]; linarith
      refine ⟨i₁, hi₁_u, hk₂_eq, hwall_W₁ ?_⟩
      exact hHalfWedgeWall P_A₁ P_A₂ P_W₁ α₁ x μ₀ μ₁ μ_c hτ0 hτ1
        (by dsimp [μ₀]; linarith) (by dsimp [μ_c]; linarith [hγ_nn P_W₁])
        (by dsimp [μ₀, μ₁, μ_c]; linarith) hq_wall hwall_eq
    refine ⟨?_, hWallInter⟩
    
    rw [Set.disjoint_left]
    intro x₀ hx₀₁ hx₀₂
    have hopen : IsOpen (interior (cut2cShiftZ k₁ '' M₁) ∩ interior (cut2cShiftZ k₂ '' M₂)) :=
      isOpen_interior.inter isOpen_interior
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen x₀ ⟨hx₀₁, hx₀₂⟩
    let y₀ := cut2cShiftZ (-k₁) x₀
    have hlen₁ : Q₁.length = (usOf u₁).length := List.length_ofFn
    have hball_mem : ∀ y ∈ Metric.ball y₀ ε,
        y ∈ M₁ ∧ cut2cShiftZ (-k₂) (cut2cShiftZ k₁ y) ∈ M₂ := by
      intro y hy
      have hdist_eq : dist (cut2cShiftZ k₁ y) x₀ = dist y y₀ := by
        have hx₀_eq : x₀ = cut2cShiftZ k₁ y₀ := (hShiftInvR k₁ x₀).symm
        rw [hx₀_eq, dist_eq_norm, dist_eq_norm]
        congr 1
        apply hR3Ext <;> simp [cut2cShiftZ, hMk0, hMk1, hMk2]
      have hx_in : cut2cShiftZ k₁ y ∈ interior (cut2cShiftZ k₁ '' M₁) ∩ interior (cut2cShiftZ k₂ '' M₂) :=
        hε_sub (by rw [Metric.mem_ball, hdist_eq]; exact hy)
      obtain ⟨z₁, hz₁, hxz₁⟩ := interior_subset hx_in.1
      obtain ⟨z₂, hz₂, hxz₂⟩ := interior_subset hx_in.2
      have hy_eq : y = z₁ := by
        have h := congrArg (cut2cShiftZ (-k₁)) hxz₁
        rw [hShiftInvL, hShiftInvL] at h; exact h.symm
      have hz₂_eq : cut2cShiftZ (-k₂) (cut2cShiftZ k₁ y) = z₂ := by
        have h := congrArg (cut2cShiftZ (-k₂)) hxz₂
        rw [hShiftInvL] at h; exact h.symm
      exact ⟨hy_eq ▸ hz₁, hz₂_eq ▸ hz₂⟩
    obtain ⟨hy₀_1, hy₀_2⟩ := hball_mem y₀ (Metric.mem_ball_self hε_pos)
    obtain ⟨i₀, hi₀_u, _, _⟩ := hWallInter (cut2cShiftZ k₁ y₀) (by rw [hShiftInvL]; exact hy₀_1) hy₀_2 hlen₁
    have hball_wall : Metric.ball y₀ ε ⊆ cut2cDualWallSet (pFund u₁) (usOf u₁) Q₁
        (fun v => mBotZ u₁ v b) (decide (u₁ ∉ cyc₂_m ∧ u₁ ∉ cyc₂_p)) i₀ hlen₁ := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := hball_mem y hy
      obtain ⟨i, hi_u, _, hy_wall⟩ := hWallInter (cut2cShiftZ k₁ y) (by rw [hShiftInvL]; exact hy1) hy2 hlen₁
      rw [hShiftInvL] at hy_wall
      have hnodup₁ : (usOf u₁).Nodup := (hFanLink u₁).2.1
      have hi_eq : i = i₀ := by
        ext
        exact hnodup₁.getElem_inj_iff.mp (hi_u.trans hi₀_u.symm)
      rw [← hi_eq]; exact hy_wall
    have hex4 : ∃ T₁ T₂ T₃ T₄ : R3 × R3 × R3,
        cut2cDualWallSet (pFund u₁) (usOf u₁) Q₁
          (fun v => mBotZ u₁ v b) (decide (u₁ ∉ cyc₂_m ∧ u₁ ∉ cyc₂_p)) i₀ hlen₁ ⊆
        convexHull ℝ ({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∪
        convexHull ℝ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) ∪
        convexHull ℝ ({T₃.1, T₃.2.1, T₃.2.2} : Set R3) ∪
        convexHull ℝ ({T₄.1, T₄.2.1, T₄.2.2} : Set R3) := by
      dsimp only [cut2cDualWallSet]
      have hUnion4 : ∀ {R L : Set R3},
          (∃ T₁ T₂ : R3 × R3 × R3,
            R ⊆ convexHull ℝ ({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∪ convexHull ℝ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3)) →
          (∃ T₃ T₄ : R3 × R3 × R3,
            L ⊆ convexHull ℝ ({T₃.1, T₃.2.1, T₃.2.2} : Set R3) ∪ convexHull ℝ ({T₄.1, T₄.2.1, T₄.2.2} : Set R3)) →
          ∃ T₁ T₂ T₃ T₄ : R3 × R3 × R3,
            R ∪ L ⊆
              convexHull ℝ ({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∪
              convexHull ℝ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) ∪
              convexHull ℝ ({T₃.1, T₃.2.1, T₃.2.2} : Set R3) ∪
              convexHull ℝ ({T₄.1, T₄.2.1, T₄.2.2} : Set R3) := by
        rintro R L ⟨T₁, T₂, hR⟩ ⟨T₃, T₄, hL⟩
        refine ⟨T₁, T₂, T₃, T₄, fun z hz => ?_⟩
        rcases hz with hzR | hzL
        · rcases hR hzR with h1 | h2
          · exact Or.inl (Or.inl (Or.inl h1))
          · exact Or.inl (Or.inl (Or.inr h2))
        · rcases hL hzL with h3 | h4
          · exact Or.inl (Or.inr h3)
          · exact Or.inr h4
      refine hUnion4 ?_ ?_
      · split_ifs
        · exact ⟨(_, _, _), (_, _, _), Set.Subset.rfl⟩
        · exact ⟨(y₀, y₀, y₀), (y₀, y₀, y₀), Set.empty_subset _⟩
      · split_ifs
        · exact ⟨(_, _, _), (_, _, _), Set.Subset.rfl⟩
        · exact ⟨(y₀, y₀, y₀), (y₀, y₀, y₀), Set.empty_subset _⟩
    obtain ⟨T₁, T₂, T₃, T₄, hsub4⟩ := hex4
    exact hNoBall4 T₁ T₂ T₃ T₄ y₀ ε hε_pos (hball_wall.trans hsub4)


theorem cut2c_periodic_slanted_dual_stars_and_rim_mono : ∀ (W₁₁ M₁_ext K' M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K'_m T_K'_p : Set (Fin K'.n → ℝ))
      (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g'₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ δ s₂ : ℝ)
      (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
      (h' : Fin K'.n → ℝ)
      (ψ' y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ))
      (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
      (vMap : Fin N₂ → Fin K'.n),
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      (∀ w ∈ X₁, g'₁_slab_inv (g'₁_slab w) = w) →
      IsCut2ETwoSidedAnnulusExcision W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁
        r₂ r₃ c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂
        K' ι_K' T_K'_m T_K'_p h' ψ' y₂' vMap
        M₂_ext ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ ψ_ext →
      ∃ (usOf : Fin N₂ → List (Fin N₂))
        (shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ)
        (mBotZ : Fin N₂ → Fin N₂ → Bool → ℝ)
        (pVertZ : Fin N₂ → Fin K'.n → ℝ)
        (qCtrOf : Fin N₂ → Bool → ℝ × ℝ),
        IsCut2CSlantedStarSys K' T_K'_m T_K'_p h' ψ' y₂' c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p
          pFund sh₁ sh₂ vMap usOf shOf mBotZ pVertZ qCtrOf :=
by
  classical
  intro W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext
    X₁ T'_minus T'_plus T_K'_m T_K'_p T_mer S_mid₂ g'₁_slab g'₁_slab_inv φ₁
    r₂ r₃ c₁ δ s₂ v_r2₂ v_r3₂ h' ψ' y₂' ψ_ext N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap
    hX1_inter hg1_left hExc

  let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap

  obtain ⟨_hr2_lo, _hr2_r3, _hr3_hi, _hc1_lo, _hc1_hi, _hδ_pos, _hδ_hi, _hs2_pm,
    hStripGeom, _hManK', _hPreconnK', hInj_ιK', _hImg_K'_M1,
    _hCl_TKm, _hCl_TKp, _hDisj_TK, hTKm_sub, hTKp_sub,
    _hSmidK', _hBdryCycM, _hBdryCycP,
    hImg_TKm_Tm, hImg_TKp_Tp, _hCont_ψ', _hCont_y2', _hy2_compat, _hG',
    hg1_on_TKm, hg1_on_TKp, _hExcRest⟩ := id hExc

  obtain ⟨_hOriAnn, _hpFundInj, hpFundBounds, hpFund_m, hpFund_p, _hStripRest⟩ := id hStripGeom

  
  have hBdrySubCarrier : K'.bdryCarrier ⊆ K'.carrier := by
    rintro w ⟨f, ⟨_, hlen1⟩, hw_f⟩
    have hpos : 0 < (K'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by omega
    have hex : ∃ t, t ∈ K'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
      cases hL : K'.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
      | nil => simp [hL] at hpos
      | cons hd _tl => exact ⟨hd, List.mem_cons_self⟩
    obtain ⟨t, ht_mem⟩ := hex
    obtain ⟨ht_in, hf_sub⟩ := List.mem_filter.mp ht_mem
    have hf_sub' : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub
    exact ⟨t, ht_in, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (hf_sub' hif))⟩

  have hInj_TKm : Set.InjOn (fun w => (ψ' w, y₂' w)) T_K'_m := by
    intro w₁ hw₁ w₂ hw₂ hpair
    have hz₁ : ι_K' w₁ ∈ X₁ := by
      have hm : ι_K' w₁ ∈ ι_K' '' T_K'_m := ⟨w₁, hw₁, rfl⟩
      rw [hImg_TKm_Tm] at hm
      have hu : ι_K' w₁ ∈ ι₁_ext '' (T'_minus ∪ T'_plus) := Set.image_mono Set.subset_union_left hm
      rw [← hX1_inter] at hu
      exact hu.1
    have hz₂ : ι_K' w₂ ∈ X₁ := by
      have hm : ι_K' w₂ ∈ ι_K' '' T_K'_m := ⟨w₂, hw₂, rfl⟩
      rw [hImg_TKm_Tm] at hm
      have hu : ι_K' w₂ ∈ ι₁_ext '' (T'_minus ∪ T'_plus) := Set.image_mono Set.subset_union_left hm
      rw [← hX1_inter] at hu
      exact hu.1
    have hg_eq : g'₁_slab (ι_K' w₁) = g'₁_slab (ι_K' w₂) := by
      rw [← hg1_on_TKm w₁ hw₁, ← hg1_on_TKm w₂ hw₂]
      exact congrArg (Prod.mk (QuotientAddGroup.mk (-(1 / 8 : ℝ)))) hpair
    have hι_eq : ι_K' w₁ = ι_K' w₂ := by
      calc ι_K' w₁ = g'₁_slab_inv (g'₁_slab (ι_K' w₁)) := (hg1_left _ hz₁).symm
        _ = g'₁_slab_inv (g'₁_slab (ι_K' w₂)) := congrArg g'₁_slab_inv hg_eq
        _ = ι_K' w₂ := hg1_left _ hz₂
    exact hInj_ιK' (hBdrySubCarrier (hTKm_sub hw₁)) (hBdrySubCarrier (hTKm_sub hw₂)) hι_eq

  have hInj_TKp : Set.InjOn (fun w => (ψ' w, y₂' w)) T_K'_p := by
    intro w₁ hw₁ w₂ hw₂ hpair
    have hz₁ : ι_K' w₁ ∈ X₁ := by
      have hm : ι_K' w₁ ∈ ι_K' '' T_K'_p := ⟨w₁, hw₁, rfl⟩
      rw [hImg_TKp_Tp] at hm
      have hu : ι_K' w₁ ∈ ι₁_ext '' (T'_minus ∪ T'_plus) := Set.image_mono Set.subset_union_right hm
      rw [← hX1_inter] at hu
      exact hu.1
    have hz₂ : ι_K' w₂ ∈ X₁ := by
      have hm : ι_K' w₂ ∈ ι_K' '' T_K'_p := ⟨w₂, hw₂, rfl⟩
      rw [hImg_TKp_Tp] at hm
      have hu : ι_K' w₂ ∈ ι₁_ext '' (T'_minus ∪ T'_plus) := Set.image_mono Set.subset_union_right hm
      rw [← hX1_inter] at hu
      exact hu.1
    have hg_eq : g'₁_slab (ι_K' w₁) = g'₁_slab (ι_K' w₂) := by
      rw [← hg1_on_TKp w₁ hw₁, ← hg1_on_TKp w₂ hw₂]
      exact congrArg (Prod.mk (QuotientAddGroup.mk (1 / 8 : ℝ))) hpair
    have hι_eq : ι_K' w₁ = ι_K' w₂ := by
      calc ι_K' w₁ = g'₁_slab_inv (g'₁_slab (ι_K' w₁)) := (hg1_left _ hz₁).symm
        _ = g'₁_slab_inv (g'₁_slab (ι_K' w₂)) := congrArg g'₁_slab_inv hg_eq
        _ = ι_K' w₂ := hg1_left _ hz₂
    exact hInj_ιK' (hBdrySubCarrier (hTKp_sub hw₁)) (hBdrySubCarrier (hTKp_sub hw₂)) hι_eq

  
  obtain ⟨usOf, shOf, hBase⟩ :=
    cut2c_psd_strip_fans_and_bdry_no_chord tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ hStripGeom

  obtain ⟨hLiftInj, hFanLink, hFanDistSymm, hFanTriLift⟩ := hBase

  obtain ⟨mBotZ, pVertZ, hmBotZ, hRim1D⟩ :=
    cut2c_psd_bdry_lifts_and_rim_mono W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext
      X₁ T'_minus T'_plus T_K'_m T_K'_p T_mer S_mid₂ g'₁_slab φ₁
      r₂ r₃ c₁ δ s₂ v_r2₂ v_r3₂ h' ψ' y₂' ψ_ext N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap
      usOf shOf hInj_TKm hInj_TKp hExc ⟨hLiftInj, hFanLink, hFanDistSymm, hFanTriLift⟩

  
  let wedgeDet : (u : Fin N₂) → Fin ((usOf u).length - 1) → ℝ := fun u i =>
    let h_i : i.val < (usOf u).length := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
    let h_i1 : i.val + 1 < (usOf u).length := Nat.add_lt_of_lt_sub i.isLt
    let B := cut2eAddZ1 (pFund ((usOf u)[i.val]'h_i)) (shOf u ⟨i.val, h_i⟩)
    let C := cut2eAddZ1 (pFund ((usOf u)[i.val + 1]'h_i1)) (shOf u ⟨i.val + 1, h_i1⟩)
    det2D (B - pFund u) (C - pFund u)

  have hWedgeDetPos : ∀ (u : Fin N₂) (i : Fin ((usOf u).length - 1)), 0 < wedgeDet u i := by
    intro u i
    let h_i : i.val < (usOf u).length := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
    let h_i1 : i.val + 1 < (usOf u).length := Nat.add_lt_of_lt_sub i.isLt
    have hdet := (hFanTriLift u ⟨i.val, h_i⟩ (Or.inr h_i1)).1
    have hmod : (i.val + 1) % (usOf u).length = i.val + 1 := Nat.mod_eq_of_lt h_i1
    have hj_eq : (⟨(i.val + 1) % (usOf u).length,
        Nat.mod_lt _ (Nat.zero_lt_of_lt h_i)⟩ : Fin (usOf u).length) = ⟨i.val + 1, h_i1⟩ :=
      Fin.ext hmod
    dsimp only [wedgeDet]
    simpa only [hj_eq, hmod] using hdet

  have hExistsMinWedge : ∀ u : Fin N₂,
      ∃ i_m ∈ (Finset.univ : Finset (Fin ((usOf u).length - 1))),
        ∀ i' ∈ (Finset.univ : Finset (Fin ((usOf u).length - 1))),
          wedgeDet u i_m ≤ wedgeDet u i' := by
    intro u
    have h3 : 3 ≤ (usOf u).length := (hFanLink u).1
    exact Finset.exists_min_image Finset.univ (wedgeDet u)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

  let D_min : Fin N₂ → ℝ := fun u => wedgeDet u (Classical.choose (hExistsMinWedge u))
  let ε_u : Fin N₂ → ℝ := fun u => min (1 / 16 : ℝ) ((1 / 14 : ℝ) * D_min u)

  have hDminPos : ∀ u : Fin N₂, 0 < D_min u :=
    fun u => hWedgeDetPos u (Classical.choose (hExistsMinWedge u))

  have hDminLe : ∀ (u : Fin N₂) (i : Fin ((usOf u).length - 1)), D_min u ≤ wedgeDet u i :=
    fun u i => (Classical.choose_spec (hExistsMinWedge u)).2 i (Finset.mem_univ i)

  have hEpsBounds : ∀ u : Fin N₂,
      0 < ε_u u ∧ ε_u u ≤ 1 / 16 ∧ ε_u u ≤ (1 / 14 : ℝ) * D_min u := by
    intro u
    have hd := hDminPos u
    exact ⟨lt_min (by norm_num) (by linarith), min_le_left _ _, min_le_right _ _⟩

  let qCtrOf : Fin N₂ → Bool → ℝ × ℝ := fun u _b =>
    if u ∈ cyc₂_m ∨ u ∈ cyc₂_p then
      let sgn_x : ℝ := if u ∈ cyc₂_m then 1 else -1
      ((pFund u).1 + sgn_x * ε_u u, (pFund u).2)
    else
      pFund u

  have hqCtr : ∀ u : Fin N₂, ∀ b : Bool,
      (u ∉ cyc₂_m ∧ u ∉ cyc₂_p → qCtrOf u b = pFund u) ∧
      (u ∈ cyc₂_m ∨ u ∈ cyc₂_p → |(qCtrOf u b).1| < 1 / 8 ∧ (qCtrOf u b).2 = (pFund u).2) := by
    intro u b
    refine ⟨fun hint => ?_, fun hbdry => ?_⟩
    · have hnot : ¬ (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) := fun h => h.elim hint.1 hint.2
      simp [qCtrOf, hnot]
    · obtain ⟨heps_pos, heps_16, _⟩ := hEpsBounds u
      refine ⟨?_, by simp [qCtrOf, hbdry]⟩
      dsimp only [qCtrOf]
      simp only [hbdry, ↓reduceIte]
      by_cases hum : u ∈ cyc₂_m
      · have hp1 : (pFund u).1 = -(1 / 8 : ℝ) := (hpFund_m u).mpr hum
        simp only [hum, ↓reduceIte, hp1]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · have hup : u ∈ cyc₂_p := hbdry.resolve_left hum
        have hp1 : (pFund u).1 = (1 / 8 : ℝ) := (hpFund_p u).mpr hup
        simp only [hum, ↓reduceIte, hp1]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩

  have hBdryDirEqX : ∀ a c : Fin N₂,
      ((a, c) ∈ bdryDir ∨ (c, a) ∈ bdryDir) → (pFund a).1 = (pFund c).1 := by
    have hOneDir : ∀ x y : Fin N₂, (x, y) ∈ bdryDir → (pFund x).1 = (pFund y).1 := by
      intro x y hxy
      simp only [bdryDir, cut2eCycleDirEdges, List.mem_append, List.mem_map,
        List.mem_finRange, true_and, Prod.swap] at hxy
      rcases hxy with ⟨idx, heq⟩ | ⟨p, ⟨idx, hp⟩, heq⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq.symm
        rw [(hpFund_p _).mpr (List.getElem_mem _), (hpFund_p _).mpr (List.getElem_mem _)]
      · subst hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq.symm
        rw [(hpFund_m _).mpr (List.getElem_mem _), (hpFund_m _).mpr (List.getElem_mem _)]
    intro a c hac
    rcases hac with h1 | h2
    · exact hOneDir a c h1
    · exact (hOneDir c a h2).symm

  have hDetShiftX : ∀ (p₀ P Q : ℝ × ℝ) (δ_x : ℝ),
      det2D (P - (p₀.1 + δ_x, p₀.2)) (Q - (p₀.1 + δ_x, p₀.2)) =
        det2D (P - p₀) (Q - p₀) - δ_x * (Q.2 - P.2) := by
    intro p₀ P Q δ_x
    dsimp [det2D]
    ring

  have hRimFull : ∀ u : Fin N₂, (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) → ∀ b : Bool,
      ∀ h0 : 0 < (usOf u).length, ∀ hL : (usOf u).length - 1 < (usOf u).length,
      ∀ bChain : List (Fin K'.n),
        IsCut2CBdryArcChain K' h' c₁ vMap u ((usOf u)[0]'h0) ((usOf u)[(usOf u).length - 1]'hL) b bChain →
        let sgn_x : ℝ := if u ∈ cyc₂_m then 1 else -1
        let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
        (∀ r : Fin bChain.length, |pVertZ u (bChain[r.val]'r.isLt) - (pFund u).2| < 1 / 8) ∧
        (∀ hw0 : 0 < bChain.length,
          0 < sgn_x * (pVertZ u (bChain[0]'hw0) - mBotZ u ((usOf u)[0]'h0) b)) ∧
        (∀ r : ℕ, ∀ hr : r + 1 < bChain.length,
          0 < sgn_x * (pVertZ u (bChain[r + 1]'hr) - pVertZ u (bChain[r]'(Nat.lt_of_succ_lt hr))) ∧
          ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
            let w := α₀ • Pi.single (vMap u) 1 +
                     α₁ • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[r]'(Nat.lt_of_succ_lt hr)) +
                     α₂ • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[r + 1]'hr)
            (u ∈ cyc₂_m → w ∈ T_K'_m) ∧ (u ∈ cyc₂_p → w ∈ T_K'_p) ∧
            ψ' w = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * (α₁ + α₂)) ∧
            y₂' w = QuotientAddGroup.mk (s₂ * (α₀ * (pFund u).2 +
              α₁ * pVertZ u (bChain[r]'(Nat.lt_of_succ_lt hr)) +
              α₂ * pVertZ u (bChain[r + 1]'hr)))) ∧
        (∀ hwL : bChain.length - 1 < bChain.length,
          0 < sgn_x * (mBotZ u ((usOf u)[(usOf u).length - 1]'hL) b -
            pVertZ u (bChain[bChain.length - 1]'hwL))) ∧
        (∀ w₀ : Fin K'.n, ∀ u_end ∈ ({(usOf u)[0]'h0, (usOf u)[(usOf u).length - 1]'hL} : Set (Fin N₂)),
          w₀ ∈ bChain → K'.isBdryFace {vMap u, vMap u_end, w₀} →
          ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
            let w := α₀ • Pi.single (vMap u) 1 + α₁ • cut2cCrossPt K'.n h' c₁ δ (vMap u) w₀ +
                     α₂ • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap u_end, w₀}
            (u ∈ cyc₂_m → w ∈ T_K'_m) ∧ (u ∈ cyc₂_p → w ∈ T_K'_p) ∧
            ψ' w = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * (α₁ + α₂)) ∧
            y₂' w = QuotientAddGroup.mk
              (s₂ * (α₀ * (pFund u).2 + α₁ * pVertZ u w₀ + α₂ * mBotZ u u_end b))) ∧
        (∀ i : Fin ((usOf u).length - 1),
          let h_i : i.val < (usOf u).length := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
          let h_i1 : i.val + 1 < (usOf u).length := Nat.add_lt_of_lt_sub i.isLt
          let B := cut2eAddZ1 (pFund ((usOf u)[i.val]'h_i)) (shOf u ⟨i.val, h_i⟩)
          let C := cut2eAddZ1 (pFund ((usOf u)[i.val + 1]'h_i1)) (shOf u ⟨i.val + 1, h_i1⟩)
          let c_T := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
          let m_B := if i.val = 0 then ((pFund u).1, mBotZ u ((usOf u)[0]'h0) b)
            else (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B
          let m_C := if i.val + 1 = (usOf u).length - 1 then
            ((pFund u).1, mBotZ u ((usOf u)[(usOf u).length - 1]'hL) b)
            else (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • C
          0 < det2D (m_B - qCtrOf u b) (c_T - qCtrOf u b) ∧
          0 < det2D (c_T - qCtrOf u b) (m_C - qCtrOf u b)) := by
    intro u hu_bdry b h0 hL bChain hbChain
    obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := hRim1D u hu_bdry b h0 hL bChain hbChain
    refine ⟨hr1, hr2, hr3, hr4, hr5, fun i => ?_⟩
    let h_i : i.val < (usOf u).length := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
    let h_i1 : i.val + 1 < (usOf u).length := Nat.add_lt_of_lt_sub i.isLt
    let p₀ := pFund u
    let B := cut2eAddZ1 (pFund ((usOf u)[i.val]'h_i)) (shOf u ⟨i.val, h_i⟩)
    let C := cut2eAddZ1 (pFund ((usOf u)[i.val + 1]'h_i1)) (shOf u ⟨i.val + 1, h_i1⟩)
    let c_T := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
    let m_B : ℝ × ℝ := if i.val = 0 then (p₀.1, mBotZ u ((usOf u)[0]'h0) b)
      else (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
    let m_C : ℝ × ℝ := if i.val + 1 = (usOf u).length - 1 then
      (p₀.1, mBotZ u ((usOf u)[(usOf u).length - 1]'hL) b)
      else (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C
    let D_i : ℝ := det2D (B - p₀) (C - p₀)
    have hDi_eq : D_i = wedgeDet u i := rfl
    have hDi_pos : 0 < D_i := hWedgeDetPos u i
    have hDmin_le_i : D_min u ≤ D_i := hDminLe u i
    obtain ⟨heps_pos, _, heps_14⟩ := hEpsBounds u
    have hBz_lt : |B.2 - p₀.2| < 1 / 3 := (hFanDistSymm u ⟨i.val, h_i⟩).2.1
    have hCz_lt : |C.2 - p₀.2| < 1 / 3 := (hFanDistSymm u ⟨i.val + 1, h_i1⟩).2.1
    rcases (hFanLink u).2.2.2 with ⟨hm_not, hp_not, _⟩ | ⟨_, _, hend0, hendL, _⟩
    · exfalso
      rcases hu_bdry with hm | hp
      · exact hm_not hm
      · exact hp_not hp
    
    have hmB_props : (1 / 7 : ℝ) * D_i < det2D (m_B - p₀) (c_T - p₀) ∧ |m_B.2 - p₀.2| < 1 / 5 := by
      dsimp only [m_B]
      split_ifs with hi0
      · have hbdry0 := hend0 h0
        have hidx0 : (⟨i.val, h_i⟩ : Fin (usOf u).length) = ⟨0, h0⟩ := Fin.ext hi0
        have hB_eq0 : B = cut2eAddZ1 (pFund ((usOf u)[0]'h0)) (shOf u ⟨0, h0⟩) := by
          dsimp only [B]; rw [hidx0]; congr 2; simp [hi0]
        have hB1_eq : B.1 = p₀.1 := by
          rw [hB_eq0]
          simpa [cut2eAddZ1, p₀] using (hBdryDirEqX u ((usOf u)[0]'h0) hbdry0).symm
        have hDi_form : D_i = -(B.2 - p₀.2) * (C.1 - p₀.1) := by
          dsimp [D_i, det2D]; rw [hB1_eq]; ring
        have hΔz_ne : B.2 - p₀.2 ≠ 0 := by
          intro hz; rw [hz] at hDi_form; norm_num at hDi_form; linarith
        have hΔz_pos : 0 < |B.2 - p₀.2| := abs_pos.mpr hΔz_ne
        have hShear0 : |mBotZ u ((usOf u)[0]'h0) b - (p₀.2 + B.2) / 2| <
            (1 / 64) * |B.2 - p₀.2| := by
          have hm0 := ((hmBotZ u ⟨0, h0⟩ b).1 hbdry0).1
          rwa [← hB_eq0] at hm0
        let α₀ : ℝ := (mBotZ u ((usOf u)[0]'h0) b - p₀.2) / (B.2 - p₀.2)
        have hα_mul : α₀ * (B.2 - p₀.2) = mBotZ u ((usOf u)[0]'h0) b - p₀.2 :=
          div_mul_cancel₀ _ hΔz_ne
        have hα_mid : (α₀ - (1 / 2 : ℝ)) * (B.2 - p₀.2) =
            mBotZ u ((usOf u)[0]'h0) b - (p₀.2 + B.2) / 2 := by
          calc (α₀ - (1 / 2 : ℝ)) * (B.2 - p₀.2)
              = α₀ * (B.2 - p₀.2) - (1 / 2 : ℝ) * (B.2 - p₀.2) := by ring
            _ = (mBotZ u ((usOf u)[0]'h0) b - p₀.2) - (1 / 2 : ℝ) * (B.2 - p₀.2) := by rw [hα_mul]
            _ = mBotZ u ((usOf u)[0]'h0) b - (p₀.2 + B.2) / 2 := by ring
        have hα_abs_mul : |α₀ - (1 / 2 : ℝ)| * |B.2 - p₀.2| < (1 / 64) * |B.2 - p₀.2| := by
          rw [← abs_mul, hα_mid]; exact hShear0
        have hα_abs : |α₀ - (1 / 2 : ℝ)| < 1 / 64 := by nlinarith
        obtain ⟨hα_lo, hα_hi⟩ := abs_lt.mp hα_abs
        have hdet_eq : det2D ((p₀.1, mBotZ u ((usOf u)[0]'h0) b) - p₀) (c_T - p₀) =
            (α₀ / 3) * D_i := by
          have hm_z : mBotZ u ((usOf u)[0]'h0) b = p₀.2 + α₀ * (B.2 - p₀.2) := by linarith [hα_mul]
          simp only [c_T, D_i, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hm_z, hB1_eq]
          ring
        refine ⟨by rw [hdet_eq]; nlinarith, ?_⟩
        simp only
        rw [← hα_mul, abs_mul, abs_of_pos (by linarith : 0 < α₀)]
        nlinarith
      · have hdet_eq : det2D (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B) - p₀) (c_T - p₀) =
            (1 / 6 : ℝ) * D_i := by
          dsimp [c_T, D_i, det2D]; ring
        have hz_eq : ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B).2 - p₀.2 = (1 / 2 : ℝ) * (B.2 - p₀.2) := by
          simp; ring
        refine ⟨by rw [hdet_eq]; linarith, ?_⟩
        rw [hz_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
    
    have hmC_props : (1 / 7 : ℝ) * D_i < det2D (c_T - p₀) (m_C - p₀) ∧ |m_C.2 - p₀.2| < 1 / 5 := by
      dsimp only [m_C]
      split_ifs with hiL
      · have hbdryL := hendL hL
        have hidxL : (⟨i.val + 1, h_i1⟩ : Fin (usOf u).length) = ⟨(usOf u).length - 1, hL⟩ :=
          Fin.ext hiL
        have hC_eqL : C = cut2eAddZ1 (pFund ((usOf u)[(usOf u).length - 1]'hL))
            (shOf u ⟨(usOf u).length - 1, hL⟩) := by
          dsimp only [C]; rw [hidxL]; congr 2; simp [hiL]
        have hC1_eq : C.1 = p₀.1 := by
          rw [hC_eqL]
          simpa [cut2eAddZ1, p₀] using (hBdryDirEqX u ((usOf u)[(usOf u).length - 1]'hL) hbdryL).symm
        have hDi_form : D_i = (B.1 - p₀.1) * (C.2 - p₀.2) := by
          dsimp [D_i, det2D]; rw [hC1_eq]; ring
        have hΔz_ne : C.2 - p₀.2 ≠ 0 := by
          intro hz; rw [hz] at hDi_form; norm_num at hDi_form; linarith
        have hΔz_pos : 0 < |C.2 - p₀.2| := abs_pos.mpr hΔz_ne
        have hShearL : |mBotZ u ((usOf u)[(usOf u).length - 1]'hL) b - (p₀.2 + C.2) / 2| <
            (1 / 64) * |C.2 - p₀.2| := by
          have hmL := ((hmBotZ u ⟨(usOf u).length - 1, hL⟩ b).1 hbdryL).1
          rwa [← hC_eqL] at hmL
        let αL : ℝ := (mBotZ u ((usOf u)[(usOf u).length - 1]'hL) b - p₀.2) / (C.2 - p₀.2)
        have hα_mul : αL * (C.2 - p₀.2) =
            mBotZ u ((usOf u)[(usOf u).length - 1]'hL) b - p₀.2 :=
          div_mul_cancel₀ _ hΔz_ne
        have hα_mid : (αL - (1 / 2 : ℝ)) * (C.2 - p₀.2) =
            mBotZ u ((usOf u)[(usOf u).length - 1]'hL) b - (p₀.2 + C.2) / 2 := by
          calc (αL - (1 / 2 : ℝ)) * (C.2 - p₀.2)
              = αL * (C.2 - p₀.2) - (1 / 2 : ℝ) * (C.2 - p₀.2) := by ring
            _ = (mBotZ u ((usOf u)[(usOf u).length - 1]'hL) b - p₀.2) -
                  (1 / 2 : ℝ) * (C.2 - p₀.2) := by rw [hα_mul]
            _ = mBotZ u ((usOf u)[(usOf u).length - 1]'hL) b - (p₀.2 + C.2) / 2 := by ring
        have hα_abs_mul : |αL - (1 / 2 : ℝ)| * |C.2 - p₀.2| < (1 / 64) * |C.2 - p₀.2| := by
          rw [← abs_mul, hα_mid]; exact hShearL
        have hα_abs : |αL - (1 / 2 : ℝ)| < 1 / 64 := by nlinarith
        obtain ⟨hα_lo, hα_hi⟩ := abs_lt.mp hα_abs
        have hdet_eq : det2D (c_T - p₀)
            ((p₀.1, mBotZ u ((usOf u)[(usOf u).length - 1]'hL) b) - p₀) = (αL / 3) * D_i := by
          have hm_z : mBotZ u ((usOf u)[(usOf u).length - 1]'hL) b =
              p₀.2 + αL * (C.2 - p₀.2) := by linarith [hα_mul]
          simp only [c_T, D_i, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hm_z, hC1_eq]
          ring
        refine ⟨by rw [hdet_eq]; nlinarith, ?_⟩
        simp only
        rw [← hα_mul, abs_mul, abs_of_pos (by linarith : 0 < αL)]
        nlinarith
      · have hdet_eq : det2D (c_T - p₀) (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C) - p₀) =
            (1 / 6 : ℝ) * D_i := by
          dsimp [c_T, D_i, det2D]; ring
        have hz_eq : ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C).2 - p₀.2 = (1 / 2 : ℝ) * (C.2 - p₀.2) := by
          simp; ring
        refine ⟨by rw [hdet_eq]; linarith, ?_⟩
        rw [hz_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
    
    let sgn_x : ℝ := if u ∈ cyc₂_m then 1 else -1
    have hq_eq : qCtrOf u b = (p₀.1 + (sgn_x * ε_u u), p₀.2) := by
      dsimp [qCtrOf, sgn_x, p₀]; simp [hu_bdry]
    have hsgn_abs : |sgn_x| = 1 := by
      dsimp [sgn_x]; split_ifs <;> norm_num
    have hcTz : |c_T.2 - p₀.2| < 2 / 9 := by
      have heq : c_T.2 - p₀.2 = (1 / 3 : ℝ) * (B.2 - p₀.2) + (1 / 3 : ℝ) * (C.2 - p₀.2) := by
        dsimp [c_T]; ring
      rw [heq]
      rcases abs_lt.mp hBz_lt with ⟨hb1, hb2⟩
      rcases abs_lt.mp hCz_lt with ⟨hc1, hc2⟩
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdiff_BC : |c_T.2 - m_B.2| < 1 := by
      rcases abs_lt.mp hcTz with ⟨hc1, hc2⟩
      rcases abs_lt.mp hmB_props.2 with ⟨hm1, hm2⟩
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdiff_CC : |m_C.2 - c_T.2| < 1 := by
      rcases abs_lt.mp hcTz with ⟨hc1, hc2⟩
      rcases abs_lt.mp hmC_props.2 with ⟨hm1, hm2⟩
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hpert1 : |(sgn_x * ε_u u) * (c_T.2 - m_B.2)| < (1 / 14 : ℝ) * D_i := by
      rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos heps_pos]
      nlinarith
    have hpert2 : |(sgn_x * ε_u u) * (m_C.2 - c_T.2)| < (1 / 14 : ℝ) * D_i := by
      rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos heps_pos]
      nlinarith
    change 0 < det2D (m_B - qCtrOf u b) (c_T - qCtrOf u b) ∧
      0 < det2D (c_T - qCtrOf u b) (m_C - qCtrOf u b)
    rw [hq_eq, hDetShiftX p₀ m_B c_T (sgn_x * ε_u u), hDetShiftX p₀ c_T m_C (sgn_x * ε_u u)]
    rcases abs_lt.mp hpert1 with ⟨_, hp1_hi⟩
    rcases abs_lt.mp hpert2 with ⟨_, hp2_hi⟩
    exact ⟨by linarith [hmB_props.1], by linarith [hmC_props.1]⟩

  
  have hmBotShort : ∀ u : Fin N₂, ∀ i : Fin (usOf u).length, ∀ b : Bool,
      let v := (usOf u)[i.val]'i.isLt
      let B := cut2eAddZ1 (pFund v) (shOf u i)
      (((u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir) →
        |mBotZ u v b - ((pFund u).2 + B.2) / 2| < (1 / 64) * |B.2 - (pFund u).2| ∧
        mBotZ v u b = mBotZ u v b - (shOf u i : ℝ)) ∧
      (((u, v) ∉ bdryDir ∧ (v, u) ∉ bdryDir) → mBotZ u v b = ((pFund u).2 + B.2) / 2) :=
    fun u i b => ⟨fun hb => ⟨((hmBotZ u i b).1 hb).1, ((hmBotZ u i b).1 hb).2.1⟩, (hmBotZ u i b).2⟩

  obtain ⟨hCoverStrip, hWallInter⟩ :=
    cut2c_psd_slanted_prism_tiling_and_wall_inter tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂
      usOf shOf mBotZ hStripGeom ⟨hLiftInj, hFanLink, hFanDistSymm, hFanTriLift⟩ hmBotShort

  have hCupZBound : ∀ (b : Bool) (u : Fin N₂) (y : R3),
      let Q_u := List.ofFn (fun i : Fin (usOf u).length =>
        cut2eAddZ1 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i))
      let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
      y ∈ cut2cSlantedCupModelSet (pFund u) (usOf u) Q_u (fun v => mBotZ u v b) isInt →
        |y 2 - (pFund u).2| < 2 / 9 := by
    intro b u y Q_u isInt hy
    let p₀ := pFund u
    obtain ⟨i, hi_mem⟩ := Set.mem_iUnion.mp hy
    dsimp only [cut2cSlantedCupModelSet] at hi_mem
    split_ifs at hi_mem with hlen_i
    swap; · cases hi_mem
    let j_idx : Fin (usOf u).length :=
      ⟨(i.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    have hB_eq : Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen_i.1.symm) =
        cut2eAddZ1 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i) := by simp [Q_u]
    have hC_eq : Q_u[j_idx.val]'(Nat.lt_of_lt_of_eq j_idx.isLt hlen_i.1.symm) =
        cut2eAddZ1 (pFund ((usOf u)[j_idx.val]'j_idx.isLt)) (shOf u j_idx) := by simp [Q_u]
    have hmBotDist : ∀ idx : Fin (usOf u).length,
        |mBotZ u ((usOf u)[idx.val]'idx.isLt) b - p₀.2| < 2 / 9 := by
      intro idx
      let v_x := (usOf u)[idx.val]'idx.isLt
      let B_x := cut2eAddZ1 (pFund v_x) (shOf u idx)
      have hBx : |B_x.2 - p₀.2| < 1 / 3 := (hFanDistSymm u idx).2.1
      by_cases hbd : (u, v_x) ∈ bdryDir ∨ (v_x, u) ∈ bdryDir
      · have hsh := ((hmBotShort u idx b).1 hbd).1
        rcases abs_lt.mp hsh with ⟨hs1, hs2⟩
        rcases abs_lt.mp hBx with ⟨hb1, hb2⟩
        have hnn : 0 ≤ |B_x.2 - p₀.2| := abs_nonneg _
        have hlt13 : |B_x.2 - p₀.2| < 1 / 3 := hBx
        exact abs_lt.mpr ⟨by dsimp [p₀] at *; linarith, by dsimp [p₀] at *; linarith⟩
      · have hnbd : (u, v_x) ∉ bdryDir ∧ (v_x, u) ∉ bdryDir :=
          ⟨fun h => hbd (Or.inl h), fun h => hbd (Or.inr h)⟩
        have hmid := (hmBotShort u idx b).2 hnbd
        rcases abs_lt.mp hBx with ⟨hb1, hb2⟩
        rw [hmid]
        exact abs_lt.mpr ⟨by dsimp [p₀] at *; linarith, by dsimp [p₀] at *; linarith⟩
    have hConvZ : Convex ℝ {z : R3 | |z 2 - p₀.2| < 2 / 9} := by
      intro z₁ hz₁ z₂ hz₂ a c ha hc hac
      change |(a • z₁ + c • z₂) 2 - p₀.2| < 2 / 9
      have hlin : (a • z₁ + c • z₂) 2 - p₀.2 = a * (z₁ 2 - p₀.2) + c * (z₂ 2 - p₀.2) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc a * z₁ 2 + c * z₂ 2 - p₀.2
            = a * z₁ 2 + c * z₂ 2 - (a + c) * p₀.2 := by rw [hac, one_mul]
          _ = a * (z₁ 2 - p₀.2) + c * (z₂ 2 - p₀.2) := by ring
      rw [hlin]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hac; subst hac; simpa using hz₂
      · have hz₁' : |z₁ 2 - p₀.2| < 2 / 9 := hz₁
        have hz₂' : |z₂ 2 - p₀.2| < 2 / 9 := hz₂
        rcases abs_lt.mp hz₁' with ⟨h1a, h1b⟩
        rcases abs_lt.mp hz₂' with ⟨h2a, h2b⟩
        exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    have hSub4 : ∀ P₀ P₁ P₂ P₃ : R3,
        |P₀ 2 - p₀.2| < 2 / 9 → |P₁ 2 - p₀.2| < 2 / 9 →
        |P₂ 2 - p₀.2| < 2 / 9 → |P₃ 2 - p₀.2| < 2 / 9 →
        convexHull ℝ ({P₀, P₁, P₂, P₃} : Set R3) ⊆ {z : R3 | |z 2 - p₀.2| < 2 / 9} := by
      intro P₀ P₁ P₂ P₃ h0 h1 h2 h3
      refine convexHull_min ?_ hConvZ
      rintro z (rfl | rfl | rfl | rfl) <;> assumption
    have hBz := (hFanDistSymm u i).2.1
    have hCz := (hFanDistSymm u j_idx).2.1
    rcases abs_lt.mp hBz with ⟨hB_lo, hB_hi⟩
    rcases abs_lt.mp hCz with ⟨hC_lo, hC_hi⟩
    have hmBi := hmBotDist i
    have hmCj := hmBotDist j_idx
    have hCol2 : ∀ (τ : ℝ) (q : ℝ × ℝ), (cut2cMkColPt τ q) 2 = q.2 :=
      fun _ _ => by simp [cut2cMkColPt, BraidClosure.mkR3]
    have hO_z : |p₀.2 - p₀.2| < 2 / 9 := by norm_num
    have hmB0_z : |(((1 / 2 : ℝ) • p₀ +
        (1 / 2 : ℝ) • (Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen_i.1.symm))).2) - p₀.2| < 2 / 9 := by
      rw [hB_eq]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      exact abs_lt.mpr ⟨by dsimp [p₀] at *; linarith, by dsimp [p₀] at *; linarith⟩
    have hmC0_z : |(((1 / 2 : ℝ) • p₀ +
        (1 / 2 : ℝ) • (Q_u[j_idx.val]'(Nat.lt_of_lt_of_eq j_idx.isLt hlen_i.1.symm))).2) - p₀.2| <
          2 / 9 := by
      rw [hC_eq]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      exact abs_lt.mpr ⟨by dsimp [p₀] at *; linarith, by dsimp [p₀] at *; linarith⟩
    have hcT_z : |(((1 / 3 : ℝ) • p₀ +
        (1 / 3 : ℝ) • (Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen_i.1.symm)) +
        (1 / 3 : ℝ) • (Q_u[j_idx.val]'(Nat.lt_of_lt_of_eq j_idx.isLt hlen_i.1.symm))).2) - p₀.2| <
          2 / 9 := by
      rw [hB_eq, hC_eq]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      exact abs_lt.mpr ⟨by dsimp [p₀] at *; linarith, by dsimp [p₀] at *; linarith⟩
    rcases hi_mem with ((((h1 | h2) | h3) | h4) | h5) | h6
    · exact hSub4 _ _ _ _ (by rw [hCol2]; exact hO_z) (by rw [hCol2]; exact hO_z)
        (by rw [hCol2]; exact hmBi) (by rw [hCol2]; exact hcT_z) h1
    · exact hSub4 _ _ _ _ (by rw [hCol2]; exact hO_z) (by rw [hCol2]; exact hmB0_z)
        (by rw [hCol2]; exact hcT_z) (by rw [hCol2]; exact hmBi) h2
    · exact hSub4 _ _ _ _ (by rw [hCol2]; exact hO_z) (by rw [hCol2]; exact hmB0_z)
        (by rw [hCol2]; exact hcT_z) (by rw [hCol2]; exact hcT_z) h3
    · exact hSub4 _ _ _ _ (by rw [hCol2]; exact hO_z) (by rw [hCol2]; exact hO_z)
        (by rw [hCol2]; exact hcT_z) (by rw [hCol2]; exact hmCj) h4
    · exact hSub4 _ _ _ _ (by rw [hCol2]; exact hO_z) (by rw [hCol2]; exact hmC0_z)
        (by rw [hCol2]; exact hcT_z) (by rw [hCol2]; exact hmCj) h5
    · exact hSub4 _ _ _ _ (by rw [hCol2]; exact hO_z) (by rw [hCol2]; exact hmC0_z)
        (by rw [hCol2]; exact hcT_z) (by rw [hCol2]; exact hcT_z) h6

  have hCoverBox : ∀ b : Bool, ∀ x ∈ cut2cBStd,
      ∃ u : Fin N₂, ∃ k ∈ ([(-1 : ℤ), 0, 1] : List ℤ),
        let Q_u := List.ofFn (fun i : Fin (usOf u).length =>
          cut2eAddZ1 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i))
        let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
        cut2cShiftZ (-k) x ∈
          cut2cSlantedCupModelSet (pFund u) (usOf u) Q_u (fun v => mBotZ u v b) isInt := by
    intro b x hx
    have hx0 : x 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) := by
      have h0 := hx 0
      simp only [BraidClosure.mkR3, Fin.val_zero, ↓reduceIte] at h0
      exact ⟨by linarith [h0.1], h0.2⟩
    have hx1 : x 1 ∈ Set.Icc (0 : ℝ) 1 := by
      have h1 := hx 1
      simp only [BraidClosure.mkR3, Fin.val_one, one_ne_zero, ↓reduceIte] at h1
      exact ⟨h1.1, h1.2⟩
    have hx2 : -(1 / 2 : ℝ) ≤ x 2 ∧ x 2 ≤ 1 / 2 := by
      have h2 := hx 2
      simp only [BraidClosure.mkR3, Fin.val_two, (by decide : (2 : ℕ) ≠ 0),
        (by decide : (2 : ℕ) ≠ 1), ↓reduceIte] at h2
      exact ⟨by linarith [h2.1], h2.2⟩
    obtain ⟨u, k, hy_mem⟩ := hCoverStrip b x hx0 hx1
    have hy_z : |(cut2cShiftZ (-k) x) 2 - (pFund u).2| < 2 / 9 := hCupZBound b u _ hy_mem
    have hy2_eq : (cut2cShiftZ (-k) x) 2 = x 2 - (k : ℝ) := by
      simp [cut2cShiftZ, BraidClosure.mkR3]; ring
    rw [hy2_eq] at hy_z
    rcases abs_lt.mp hy_z with ⟨hy_lo, hy_hi⟩
    obtain ⟨_, _, hp_lo, hp_hi⟩ := hpFundBounds u
    have hk_lo_r : (-2 : ℝ) < (k : ℝ) := by linarith [hx2.1]
    have hk_hi_r : (k : ℝ) < (2 : ℝ) := by linarith [hx2.2]
    have hk_lo : (-2 : ℤ) < k := by exact_mod_cast hk_lo_r
    have hk_hi : k < (2 : ℤ) := by exact_mod_cast hk_hi_r
    have hk_mem : k ∈ ([(-1 : ℤ), 0, 1] : List ℤ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    exact ⟨u, k, hk_mem, hy_mem⟩

  exact ⟨usOf, shOf, mBotZ, pVertZ, qCtrOf,
    hLiftInj, hFanLink, hFanDistSymm, hFanTriLift,
    hqCtr, hmBotZ, hRimFull, hCoverStrip, hCoverBox, hWallInter⟩


theorem cut2cw_int_coarse_dual_sectors_spec {n N₂ : ℕ}
    (tris₂ : List (CombTri N₂))
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
    (u : Fin N₂) (us : List (Fin N₂)) (Q : List (ℝ × ℝ))
    (mBotZOf : Fin N₂ → ℝ) (pVertZOf : Fin n → ℝ)
    (wChainInt wChainBdry : Fin N₂ → List (Fin n))
    (bChain : List (Fin n)) :
    3 ≤ us.length →
    us.Nodup →
    u ∉ us →
    ∀ (hQlen : Q.length = us.length),
    (∀ u₁ u₂ : Fin N₂, ∀ k₁ k₂ : ℤ,
      cut2eAddZ1 (pFund u₁) k₁ = cut2eAddZ1 (pFund u₂) k₂ → u₁ = u₂ ∧ k₁ = k₂) →
    (∀ τ₁ ∈ tris₂, ∀ k₁ : ℤ, ∀ τ₂ ∈ tris₂, ∀ k₂ : ℤ,
      triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ₁ k₁) ∩
        triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ₂ k₂) =
      convexHull ℝ (tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ₁ k₁) ∩
        tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ₂ k₂))) →
    (∀ i : Fin us.length, ∃ sh_i : ℤ,
      Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm) =
        cut2eAddZ1 (pFund (us[i.val]'i.isLt)) sh_i) →
    (∀ i : Fin us.length,
      let B := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)
      let C := Q[(i.val + 1) % us.length]'(Nat.lt_of_lt_of_eq
        (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQlen.symm)
      0 < det2D (B - pFund u) (C - pFund u) ∧
      ∃ τ ∈ tris₂, ∃ k : ℤ,
        tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ k) = {pFund u, B, C}) →
    (∀ i : Fin us.length,
      mBotZOf (us[i.val]'i.isLt) =
        ((pFund u).2 + (Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)).2) / 2) →
    let p₀ := pFund u
    let mOf : Fin Q.length → ℕ := fun i =>
      (wChainInt (us[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen))).length
    cut2cwRimVerts2D p₀ us Q mBotZOf pVertZOf wChainInt wChainBdry bChain true =
      fc1cwRimVerts2D p₀ Q mOf ∧
    cut2cwLidSetP0 p₀ us Q mBotZOf true = fc1cDualStarSet p₀ Q ∧
    (∀ S ∈ fc1cDualSectors p₀ Q, 0 < det2D (S.2.1 - p₀) (S.2.2 - p₀)) ∧
    (∀ a b : Fin (fc1cDualSectors p₀ Q).length, a ≠ b →
      Disjoint (interior (triHull2D ((fc1cDualSectors p₀ Q)[a.val]'a.isLt)))
               (interior (triHull2D ((fc1cDualSectors p₀ Q)[b.val]'b.isLt)))) ∧
    (∀ a b : Fin (fc1cDualSectors p₀ Q).length, a ≠ b →
      ∀ q ∈ triHull2D ((fc1cDualSectors p₀ Q)[a.val]'a.isLt) ∩
            triHull2D ((fc1cDualSectors p₀ Q)[b.val]'b.isLt),
        q = p₀ ∨
        ((a.val + 1) % (fc1cDualSectors p₀ Q).length = b.val ∧
          q ∈ segment ℝ p₀ ((fc1cDualSectors p₀ Q)[a.val]'a.isLt).2.2) ∨
        ((b.val + 1) % (fc1cDualSectors p₀ Q).length = a.val ∧
          q ∈ segment ℝ p₀ ((fc1cDualSectors p₀ Q)[b.val]'b.isLt).2.2)) ∧
    (∀ S ∈ fc1cDualSectors p₀ Q, ∀ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      fc1cDualGauge p₀ Q (α₀ • p₀ + α₁ • S.2.1 + α₂ • S.2.2) = α₁ + α₂) :=
by
  intro hus3 hus_nd hu_not hQlen hLiftInj hTriInter hQLift hSecLift hmBotMid p₀ mOf
  let K := us.length
  have hK3 : 3 ≤ K := hus3
  have hK_pos : 0 < K := by omega
  have hQ3 : 3 ≤ Q.length := by omega
  have hQ_pos : 0 < Q.length := by omega

  have hGetD : ∀ (idx : ℕ) (h : idx < Q.length), Q.getD idx p₀ = Q[idx]'h := by
    intro idx h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

  have hGetEq : ∀ {α : Type} (L : List α) {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    rintro α L i j hi hj rfl
    rfl

  have hFlatMapCongr : ∀ {α β : Type} (l : List α) (f g : α → List β),
      (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
    intro α β l f g hfg
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, hfg x (by simp),
        ih (fun y hy => hfg y (by simp [hy]))]

  have hFinRangeMapVal : ∀ (m : ℕ), (List.finRange m).map Fin.val = List.range m := by
    intro m
    exact List.ext_getElem (by simp) (fun i h1 h2 => by simp)

  have hFinRangeFlatMap : ∀ {γ : Type} (L : ℕ) (g : Fin L → List γ) (G : ℕ → List γ),
      (∀ i : Fin L, g i = G i.val) →
      (List.finRange L).flatMap g = (List.range L).flatMap G := by
    intro γ L g G hg
    calc (List.finRange L).flatMap g
        = (List.finRange L).flatMap (fun a => G a.val) := hFlatMapCongr _ _ _ (fun i _ => hg i)
      _ = ((List.finRange L).map Fin.val).flatMap G := by rw [List.flatMap_map]
      _ = (List.range L).flatMap G := by rw [hFinRangeMapVal]

  have hRangePairMap : ∀ {β : Type} (m : ℕ) (f : ℕ → β),
      (List.range m).flatMap (fun i => [f (2 * i), f (2 * i + 1)]) =
        (List.range (2 * m)).map f := by
    intro β m f
    induction m with
    | zero => simp
    | succ m ih =>
      have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [List.range_succ, List.flatMap_append, ih, h2, List.range_succ, List.range_succ]
      simp [List.map_append]

  have hmBotPt : ∀ (i : Fin us.length),
      let B := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)
      (((p₀.1 + B.1) / 2, mBotZOf (us[i.val]'i.isLt)) : ℝ × ℝ) =
        (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B := by
    intro i B
    have hm := hmBotMid i
    dsimp only [p₀, B] at hm ⊢
    rw [hm]
    ext <;> dsimp <;> ring

  let F_rim : ℕ → List (ℝ × ℝ) := fun idx =>
    if hidx : idx < K then
      let prev := (idx + K - 1) % K
      let next := (idx + 1) % K
      let A := Q[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)
      let B := Q[idx]'(Nat.lt_of_lt_of_eq hidx hQlen.symm)
      let C := Q[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)
      let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
      let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let m := (wChainInt (us[idx]'hidx)).length
      cut2cwSubSegPts c_R m_B m ++ cut2cwSubSegPts m_B c_L m
    else []

  have hRimEq :
      cut2cwRimVerts2D p₀ us Q mBotZOf pVertZOf wChainInt wChainBdry bChain true =
        fc1cwRimVerts2D p₀ Q mOf := by
    have hLHS : cut2cwRimVerts2D p₀ us Q mBotZOf pVertZOf wChainInt wChainBdry bChain true =
        (List.range K).flatMap F_rim := by
      unfold cut2cwRimVerts2D
      dsimp only
      rw [if_pos rfl]
      refine hFinRangeFlatMap us.length _ F_rim (fun i => ?_)
      dsimp only [F_rim]
      rw [dif_pos i.isLt]
      have hA := hGetD ((i.val + K - 1) % K) (Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)
      have hB := hGetD i.val (Nat.lt_of_lt_of_eq i.isLt hQlen.symm)
      have hC := hGetD ((i.val + 1) % K) (Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)
      have hm := hmBotPt i
      dsimp only [K] at hA hB hC hm ⊢
      rw [hA, hB, hC, hm]
    have hRHS : fc1cwRimVerts2D p₀ Q mOf = (List.range K).flatMap F_rim := by
      calc fc1cwRimVerts2D p₀ Q mOf
          = (List.range Q.length).flatMap F_rim := by
              unfold fc1cwRimVerts2D
              refine hFinRangeFlatMap Q.length _ F_rim (fun j => ?_)
              let jv : ℕ := j.val
              have hjK : jv < K := Nat.lt_of_lt_of_eq j.isLt hQlen
              dsimp only [F_rim]
              rw [dif_pos hjK]
              have hprev_eq : (jv + Q.length - 1) % Q.length = (jv + K - 1) % K := by
                rw [hQlen]
              have hnext_eq : (jv + 1) % Q.length = (jv + 1) % K := by
                rw [hQlen]
              have hA : Q[(j.val + Q.length - 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
                  Q[(j.val + K - 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm) :=
                hGetEq Q _ _ hprev_eq
              have hB : Q[j.val]'j.isLt = Q[j.val]'(Nat.lt_of_lt_of_eq hjK hQlen.symm) :=
                hGetEq Q _ _ rfl
              have hC : Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
                  Q[(j.val + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm) :=
                hGetEq Q _ _ hnext_eq
              dsimp only [mOf, cut2cwSubSegPts]
              rw [hA, hB, hC]
        _ = (List.range K).flatMap F_rim := by rw [hQlen]
    rw [hLHS, hRHS]

  let F_sec : ℕ → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := fun idx =>
    if hidx : idx < K then
      let next := (idx + 1) % K
      let B := Q[idx]'(Nat.lt_of_lt_of_eq hidx hQlen.symm)
      let C := Q[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)
      let m₁ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
      let c  := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let m₂ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C
      [(p₀, m₁, c), (p₀, c, m₂)]
    else []

  have hDualSectorsRange : fc1cDualSectors p₀ Q = (List.range K).flatMap F_sec := by
    calc fc1cDualSectors p₀ Q
        = (List.range Q.length).flatMap F_sec := by
            unfold fc1cDualSectors
            refine hFinRangeFlatMap Q.length _ F_sec (fun j => ?_)
            let jv : ℕ := j.val
            have hjK : jv < K := Nat.lt_of_lt_of_eq j.isLt hQlen
            dsimp only [F_sec]
            rw [dif_pos hjK]
            have hnext_eq : (jv + 1) % Q.length = (jv + 1) % K := by rw [hQlen]
            have hB : Q[j.val]'j.isLt = Q[j.val]'(Nat.lt_of_lt_of_eq hjK hQlen.symm) :=
              hGetEq Q _ _ rfl
            have hC : Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
                Q[(j.val + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm) :=
              hGetEq Q _ _ hnext_eq
            rw [hB, hC]
      _ = (List.range K).flatMap F_sec := by rw [hQlen]

  have hSectorsEq : cut2cwLidSectorsP0 p₀ us Q mBotZOf true = fc1cDualSectors p₀ Q := by
    rw [hDualSectorsRange]
    unfold cut2cwLidSectorsP0
    dsimp only
    refine hFinRangeFlatMap us.length _ F_sec (fun i => ?_)
    rw [if_pos (Or.inl rfl)]
    dsimp only [F_sec]
    rw [dif_pos i.isLt]
    have hB := hGetD i.val (Nat.lt_of_lt_of_eq i.isLt hQlen.symm)
    have hC := hGetD ((i.val + 1) % K) (Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)
    have hmB := hmBotPt i
    let i_next : Fin us.length := ⟨(i.val + 1) % us.length, Nat.mod_lt _ hK_pos⟩
    have hmC := hmBotPt i_next
    dsimp only [K, i_next] at hB hC hmB hmC ⊢
    rw [hB, hC, hmB, hmC]

  have hLidSetEq : cut2cwLidSetP0 p₀ us Q mBotZOf true = fc1cDualStarSet p₀ Q := by
    ext q
    simp [cut2cwLidSetP0, fc1cDualStarSet, hSectorsEq]

  let S_list := fc1cDualSectors p₀ Q
  let secFn : ℕ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun a =>
    if ha : a / 2 < K then
      let i := a / 2
      let B := Q[i]'(Nat.lt_of_lt_of_eq ha hQlen.symm)
      let C := Q[(i + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)
      let m₁ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
      let c  := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let m₂ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C
      if a % 2 = 0 then (p₀, m₁, c) else (p₀, c, m₂)
    else (p₀, p₀, p₀)

  have hS_map : S_list = (List.range (2 * K)).map secFn := by
    dsimp only [S_list]
    rw [hDualSectorsRange, ← hRangePairMap K secFn]
    refine hFlatMapCongr (List.range K) _ _ (fun idx hmem => ?_)
    have hidx : idx < K := List.mem_range.mp hmem
    dsimp only [F_sec, secFn]
    have hd0 : (2 * idx) / 2 = idx := by omega
    have hd1 : (2 * idx + 1) / 2 = idx := by omega
    have hm0 : (2 * idx) % 2 = 0 := by omega
    have hm1 : ¬ ((2 * idx + 1) % 2 = 0) := by omega
    rw [dif_pos hidx, dif_pos (by omega : (2 * idx) / 2 < K),
        dif_pos (by omega : (2 * idx + 1) / 2 < K), if_pos hm0, if_neg hm1]
    have hB0 : Q[(2 * idx) / 2]'(by omega) = Q[idx]'(Nat.lt_of_lt_of_eq hidx hQlen.symm) :=
      hGetEq Q _ _ hd0
    have hC0 : Q[((2 * idx) / 2 + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm) =
        Q[(idx + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm) :=
      hGetEq Q _ _ (congrArg (fun x => (x + 1) % K) hd0)
    have hB1 : Q[(2 * idx + 1) / 2]'(by omega) = Q[idx]'(Nat.lt_of_lt_of_eq hidx hQlen.symm) :=
      hGetEq Q _ _ hd1
    have hC1 : Q[((2 * idx + 1) / 2 + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm) =
        Q[(idx + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm) :=
      hGetEq Q _ _ (congrArg (fun x => (x + 1) % K) hd1)
    rw [hB0, hC0, hB1, hC1]

  have hS_len : S_list.length = 2 * K := by
    rw [hS_map, List.length_map, List.length_range]

  have hS_get_eq : ∀ (a : ℕ) (ha : a < S_list.length), S_list[a]'ha = secFn a := by
    intro a ha
    have hopt : S_list[a]? = ((List.range (2 * K)).map secFn)[a]? :=
      congrArg (fun L => L[a]?) hS_map
    have ha2 : a < ((List.range (2 * K)).map secFn).length := by
      rw [List.length_map, List.length_range, ← hS_len]
      exact ha
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem ha2] at hopt
    have heq := Option.some.inj hopt
    simpa using heq

  have hS_even : ∀ (i : ℕ) (hi : i < K) (h2i : 2 * i < S_list.length),
      let B := Q[i]'(Nat.lt_of_lt_of_eq hi hQlen.symm)
      let C := Q[(i + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)
      S_list[2 * i]'h2i =
        (p₀, (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B,
             (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C) := by
    intro i hi h2i B C
    rw [hS_get_eq (2 * i) h2i]
    dsimp only [secFn]
    have hd : (2 * i) / 2 = i := by omega
    have hm : (2 * i) % 2 = 0 := by omega
    rw [dif_pos (by omega : (2 * i) / 2 < K), if_pos hm]
    have hB : Q[(2 * i) / 2]'(by omega) = B := hGetEq Q _ _ hd
    have hC : Q[((2 * i) / 2 + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm) = C :=
      hGetEq Q _ _ (congrArg (fun x => (x + 1) % K) hd)
    rw [hB, hC]

  have hS_odd : ∀ (i : ℕ) (hi : i < K) (h2i1 : 2 * i + 1 < S_list.length),
      let B := Q[i]'(Nat.lt_of_lt_of_eq hi hQlen.symm)
      let C := Q[(i + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)
      S_list[2 * i + 1]'h2i1 =
        (p₀, (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C,
             (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C) := by
    intro i hi h2i1 B C
    rw [hS_get_eq (2 * i + 1) h2i1]
    dsimp only [secFn]
    have hd : (2 * i + 1) / 2 = i := by omega
    have hm : ¬ ((2 * i + 1) % 2 = 0) := by omega
    rw [dif_pos (by omega : (2 * i + 1) / 2 < K), if_neg hm]
    have hB : Q[(2 * i + 1) / 2]'(by omega) = B := hGetEq Q _ _ hd
    have hC : Q[((2 * i + 1) / 2 + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm) = C :=
      hGetEq Q _ _ (congrArg (fun x => (x + 1) % K) hd)
    rw [hB, hC]

  have hS_fst : ∀ a : Fin S_list.length, (S_list[a.val]'a.isLt).1 = p₀ := by
    intro a
    rw [hS_get_eq a.val a.isLt]
    dsimp only [secFn]
    split_ifs <;> rfl

  have hS_adj : ∀ a : Fin S_list.length,
      (S_list[a.val]'a.isLt).2.2 =
        (S_list[(a.val + 1) % S_list.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt))).2.1 := by
    intro a
    have ha_len : a.val < 2 * K := by rw [← hS_len]; exact a.isLt
    let i := a.val / 2
    have hi : i < K := by dsimp only [i]; omega
    by_cases hev : a.val % 2 = 0
    · have ha_eq : a.val = 2 * i := by dsimp only [i]; omega
      have hmod : (a.val + 1) % S_list.length = 2 * i + 1 := by
        rw [ha_eq, hS_len]
        exact Nat.mod_eq_of_lt (by omega)
      have hL := hGetEq S_list a.isLt (by omega : 2 * i < S_list.length) ha_eq
      have hR := hGetEq S_list (Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt))
        (by omega : 2 * i + 1 < S_list.length) hmod
      rw [hL, hR, hS_even i hi _, hS_odd i hi _]
    · have ha_eq : a.val = 2 * i + 1 := by dsimp only [i]; omega
      have hL := hGetEq S_list a.isLt (by omega : 2 * i + 1 < S_list.length) ha_eq
      rw [hL, hS_odd i hi _]
      by_cases hi1 : i + 1 < K
      · have hmodS : (a.val + 1) % S_list.length = 2 * (i + 1) := by
          rw [ha_eq, hS_len]
          have hstep : 2 * i + 1 + 1 = 2 * (i + 1) := by omega
          rw [hstep]
          exact Nat.mod_eq_of_lt (by omega)
        have hmodK : (i + 1) % K = i + 1 := Nat.mod_eq_of_lt hi1
        have hR := hGetEq S_list (Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt))
          (by omega : 2 * (i + 1) < S_list.length) hmodS
        rw [hR, hS_even (i + 1) hi1 _]
        dsimp only
        have hQeq := hGetEq Q
          (Nat.lt_of_lt_of_eq (Nat.mod_lt (i + 1) hK_pos) hQlen.symm)
          (Nat.lt_of_lt_of_eq hi1 hQlen.symm) hmodK
        rw [hQeq]
      · have hiK : i + 1 = K := by omega
        have hmodS : (a.val + 1) % S_list.length = 2 * 0 := by
          rw [ha_eq, hS_len]
          have hstep : 2 * i + 1 + 1 = 2 * K := by omega
          rw [hstep, Nat.mod_self]
        have hmodK : (i + 1) % K = 0 := by rw [hiK, Nat.mod_self]
        have hR := hGetEq S_list (Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt))
          (by omega : 2 * 0 < S_list.length) hmodS
        rw [hR, hS_even 0 hK_pos _]
        dsimp only
        have hQeq := hGetEq Q
          (Nat.lt_of_lt_of_eq (Nat.mod_lt (i + 1) hK_pos) hQlen.symm)
          (Nat.lt_of_lt_of_eq hK_pos hQlen.symm) hmodK
        rw [hQeq]

  have hSecDet : ∀ S ∈ fc1cDualSectors p₀ Q, 0 < det2D (S.2.1 - p₀) (S.2.2 - p₀) := by
    intro S hS
    change S ∈ S_list at hS
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hS
    have ha2K : a < 2 * K := by rw [← hS_len]; exact ha
    let i : Fin us.length := ⟨a / 2, by omega⟩
    obtain ⟨hdet_i, _⟩ := hSecLift i
    by_cases hev : a % 2 = 0
    · have ha_eq : a = 2 * i.val := by dsimp only [i]; omega
      rw [hGetEq S_list ha (by omega : 2 * i.val < S_list.length) ha_eq,
          hS_even i.val i.isLt _]
      have hEq : det2D (((1 / 2 : ℝ) • p₀ +
            (1 / 2 : ℝ) • (Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm))) - p₀)
          (((1 / 3 : ℝ) • p₀ +
            (1 / 3 : ℝ) • (Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)) +
            (1 / 3 : ℝ) • (Q[(i.val + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm))) - p₀) =
          (1 / 6 : ℝ) * det2D ((Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)) - p₀)
            ((Q[(i.val + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)) - p₀) := by
        dsimp [det2D]; ring
      dsimp only
      rw [hEq]
      dsimp only [p₀, K] at hdet_i ⊢
      linarith
    · have ha_eq : a = 2 * i.val + 1 := by dsimp only [i]; omega
      rw [hGetEq S_list ha (by omega : 2 * i.val + 1 < S_list.length) ha_eq,
          hS_odd i.val i.isLt _]
      have hEq : det2D (((1 / 3 : ℝ) • p₀ +
            (1 / 3 : ℝ) • (Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)) +
            (1 / 3 : ℝ) • (Q[(i.val + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm))) - p₀)
          (((1 / 2 : ℝ) • p₀ +
            (1 / 2 : ℝ) • (Q[(i.val + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm))) - p₀) =
          (1 / 6 : ℝ) * det2D ((Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)) - p₀)
            ((Q[(i.val + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)) - p₀) := by
        dsimp [det2D]; ring
      dsimp only
      rw [hEq]
      dsimp only [p₀, K] at hdet_i ⊢
      linarith

  have hTriHullBary : ∀ (A B C q : ℝ × ℝ),
      q ∈ triHull2D (A, B, C) ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          q = α₀ • A + α₁ • B + α₂ • C := by
    intro A B C q
    unfold triHull2D
    dsimp only
    let M : Set (ℝ × ℝ) := {p | ∃ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧ p = α₀ • A + α₁ • B + α₂ • C}
    constructor
    · intro hq
      have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ M := by
        intro p hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ M := by
        rintro x ⟨a₀, a₁, a₂, ha0, ha1, ha2, hasum, rfl⟩
               y ⟨b₀, b₁, b₂, hb0, hb1, hb2, hbsum, rfl⟩ u v hu hv huv
        refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
          by nlinarith, by nlinarith, by nlinarith,
          by linear_combination u * hasum + v * hbsum + huv, ?_⟩
        ext <;> simp <;> ring
      exact convexHull_min hSub hConv hq
    · rintro ⟨α₀, α₁, α₂, h0, h1, h2, hsum, rfl⟩
      have hA : A ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hB : B ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hC : C ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hConv := convex_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))
      by_cases h12 : α₁ + α₂ = 0
      · have hα1 : α₁ = 0 := by linarith
        have hα2 : α₂ = 0 := by linarith
        have hα0 : α₀ = 1 := by linarith
        rw [hα0, hα1, hα2]
        simpa using hA
      · have h12_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        let w := (α₁ / (α₁ + α₂)) • B + (α₂ / (α₁ + α₂)) • C
        have hw : w ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) := by
          refine hConv hB hC (div_nonneg h1 (le_of_lt h12_pos))
            (div_nonneg h2 (le_of_lt h12_pos)) ?_
          rw [← add_div, div_self h12]
        have hEq : α₀ • A + α₁ • B + α₂ • C = α₀ • A + (α₁ + α₂) • w := by
          dsimp only [w]
          ext <;> simp <;> field_simp [h12] <;> ring
        rw [hEq]
        exact hConv hA hw h0 (le_of_lt h12_pos) (by linarith)

  have hBaryUniq2D : ∀ {A B C : ℝ × ℝ} (hD : det2D (B - A) (C - A) ≠ 0)
      {α₀ α₁ α₂ β₀ β₁ β₂ : ℝ},
      α₀ + α₁ + α₂ = 1 →
      β₀ + β₁ + β₂ = 1 →
      α₀ • A + α₁ • B + α₂ • C = β₀ • A + β₁ • B + β₂ • C →
      α₀ = β₀ ∧ α₁ = β₁ ∧ α₂ = β₂ := by
    intro A B C hD α₀ α₁ α₂ β₀ β₁ β₂ hα hβ hEq
    have h1 : α₀ * A.1 + α₁ * B.1 + α₂ * C.1 = β₀ * A.1 + β₁ * B.1 + β₂ * C.1 := by
      simpa using congrArg Prod.fst hEq
    have h2 : α₀ * A.2 + α₁ * B.2 + α₂ * C.2 = β₀ * A.2 + β₁ * B.2 + β₂ * C.2 := by
      simpa using congrArg Prod.snd hEq
    have hm1 : (α₁ - β₁) * det2D (B - A) (C - A) = 0 := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
      linear_combination (C.2 - A.2) * h1 - (C.1 - A.1) * h2 -
        ((C.2 - A.2) * A.1 - (C.1 - A.1) * A.2) * hα +
        ((C.2 - A.2) * A.1 - (C.1 - A.1) * A.2) * hβ
    have hm2 : (α₂ - β₂) * det2D (B - A) (C - A) = 0 := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
      linear_combination -(B.2 - A.2) * h1 + (B.1 - A.1) * h2 +
        ((B.2 - A.2) * A.1 - (B.1 - A.1) * A.2) * hα -
        ((B.2 - A.2) * A.1 - (B.1 - A.1) * A.2) * hβ
    have hα1 : α₁ = β₁ := sub_eq_zero.mp ((mul_eq_zero.mp hm1).resolve_right hD)
    have hα2 : α₂ = β₂ := sub_eq_zero.mp ((mul_eq_zero.mp hm2).resolve_right hD)
    exact ⟨by linarith, hα1, hα2⟩

  have hSegIff : ∀ (A B q : ℝ × ℝ),
      q ∈ segment ℝ A B ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ q = (1 - s) • A + s • B := by
    intro A B q
    unfold segment
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨b, hb, by linarith, ?_⟩
      have ha' : a = 1 - b := by linarith
      rw [ha']
    · rintro ⟨s, hs0, hs1, rfl⟩
      exact ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩

  have hSectorBaryEven : ∀ (i : ℕ) (hi : i < K) (h2i : 2 * i < S_list.length) {q : ℝ × ℝ},
      q ∈ triHull2D (S_list[2 * i]'h2i) →
      let B := Q[i]'(Nat.lt_of_lt_of_eq hi hQlen.symm)
      let C := Q[(i + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)
      ∃ β₀ β₁ β₂ : ℝ, 0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ β₀ + β₁ + β₂ = 1 ∧
        q = β₀ • p₀ + β₁ • B + β₂ • C ∧
        β₂ ≤ β₁ ∧ β₁ ≤ β₀ ∧
        (β₁ = β₂ → q ∈ segment ℝ p₀ (S_list[2 * i]'h2i).2.2) := by
    intro i hi h2i q hq B C
    have hSev := hS_even i hi h2i
    dsimp only at hSev
    rw [hSev] at hq ⊢
    obtain ⟨μ₀, μ₁, μ₂, hμ0, hμ1, hμ2, hμsum, hq_eq⟩ := (hTriHullBary _ _ _ q).mp hq
    refine ⟨μ₀ + μ₁ / 2 + μ₂ / 3, μ₁ / 2 + μ₂ / 3, μ₂ / 3,
      by linarith, by linarith, by linarith, by linarith, ?_,
      by linarith, by linarith, ?_⟩
    · rw [hq_eq]
      dsimp only [B, C]
      ext <;> simp <;> ring
    · intro hEq12
      have hμ1_zero : μ₁ = 0 := by linarith
      have hμ0_eq : μ₀ = 1 - μ₂ := by linarith
      rw [hSegIff]
      refine ⟨μ₂, hμ2, by linarith, ?_⟩
      rw [hq_eq, hμ1_zero, hμ0_eq]
      dsimp only
      ext <;> simp <;> ring

  have hSectorBaryOdd : ∀ (i : ℕ) (hi : i < K) (h2i : 2 * i < S_list.length)
      (h2i1 : 2 * i + 1 < S_list.length) {q : ℝ × ℝ},
      q ∈ triHull2D (S_list[2 * i + 1]'h2i1) →
      let B := Q[i]'(Nat.lt_of_lt_of_eq hi hQlen.symm)
      let C := Q[(i + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)
      ∃ β₀ β₁ β₂ : ℝ, 0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ β₀ + β₁ + β₂ = 1 ∧
        q = β₀ • p₀ + β₁ • B + β₂ • C ∧
        β₁ ≤ β₂ ∧ β₂ ≤ β₀ ∧
        (β₁ = β₂ → q ∈ segment ℝ p₀ (S_list[2 * i]'h2i).2.2) ∧
        (β₁ = 0 → q ∈ segment ℝ p₀ (S_list[2 * i + 1]'h2i1).2.2) := by
    intro i hi h2i h2i1 q hq B C
    have hSev := hS_even i hi h2i
    have hSod := hS_odd i hi h2i1
    dsimp only at hSev hSod
    rw [hSod] at hq ⊢
    rw [hSev]
    obtain ⟨μ₀, μ₁, μ₂, hμ0, hμ1, hμ2, hμsum, hq_eq⟩ := (hTriHullBary _ _ _ q).mp hq
    refine ⟨μ₀ + μ₁ / 3 + μ₂ / 2, μ₁ / 3, μ₁ / 3 + μ₂ / 2,
      by linarith, by linarith, by linarith, by linarith, ?_,
      by linarith, by linarith, ?_, ?_⟩
    · rw [hq_eq]
      dsimp only [B, C]
      ext <;> simp <;> ring
    · intro hEq12
      have hμ2_zero : μ₂ = 0 := by linarith
      have hμ0_eq : μ₀ = 1 - μ₁ := by linarith
      rw [hSegIff]
      refine ⟨μ₁, hμ1, by linarith, ?_⟩
      rw [hq_eq, hμ2_zero, hμ0_eq]
      dsimp only
      ext <;> simp <;> ring
    · intro hβ1_zero
      have hμ1_zero : μ₁ = 0 := by linarith
      have hμ0_eq : μ₀ = 1 - μ₂ := by linarith
      rw [hSegIff]
      refine ⟨μ₂, hμ2, by linarith, ?_⟩
      rw [hq_eq, hμ1_zero, hμ0_eq]
      dsimp only
      ext <;> simp <;> ring

  have hSectorInPrimal : ∀ (a : Fin S_list.length) {q : ℝ × ℝ},
      q ∈ triHull2D (S_list[a.val]'a.isLt) →
      have hi : a.val / 2 < K := by have := a.isLt; omega
      q ∈ triHull2D (p₀,
        Q[a.val / 2]'(Nat.lt_of_lt_of_eq hi hQlen.symm),
        Q[(a.val / 2 + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)) := by
    intro a q hq hi
    by_cases hev : a.val % 2 = 0
    · have ha_eq : a.val = 2 * (a.val / 2) := by omega
      have h2i : 2 * (a.val / 2) < S_list.length := by omega
      rw [hGetEq S_list a.isLt h2i ha_eq] at hq
      obtain ⟨β₀, β₁, β₂, h0, h1, h2, hsum, hq_eq, _, _, _⟩ :=
        hSectorBaryEven (a.val / 2) hi h2i hq
      exact (hTriHullBary _ _ _ q).mpr ⟨β₀, β₁, β₂, h0, h1, h2, hsum, hq_eq⟩
    · have ha_eq : a.val = 2 * (a.val / 2) + 1 := by omega
      have h2i : 2 * (a.val / 2) < S_list.length := by omega
      have h2i1 : 2 * (a.val / 2) + 1 < S_list.length := by omega
      rw [hGetEq S_list a.isLt h2i1 ha_eq] at hq
      obtain ⟨β₀, β₁, β₂, h0, h1, h2, hsum, hq_eq, _, _, _, _⟩ :=
        hSectorBaryOdd (a.val / 2) hi h2i h2i1 hq
      exact (hTriHullBary _ _ _ q).mpr ⟨β₀, β₁, β₂, h0, h1, h2, hsum, hq_eq⟩

  have hAddZ1_zero : ∀ p : ℝ × ℝ, cut2eAddZ1 p 0 = p := by
    intro p
    ext <;> simp [cut2eAddZ1]

  have hQ_ne_p0 : ∀ (idx : ℕ) (hQ : idx < Q.length), Q[idx]'hQ ≠ p₀ := by
    intro idx hQ hEq
    let i : Fin us.length := ⟨idx, Nat.lt_of_lt_of_eq hQ hQlen⟩
    obtain ⟨sh_i, hQi⟩ := hQLift i
    have hQi' : Q[idx]'hQ = cut2eAddZ1 (pFund (us[i.val]'i.isLt)) sh_i := hQi
    rw [hQi'] at hEq
    have hp0_eq : p₀ = cut2eAddZ1 (pFund u) 0 := (hAddZ1_zero (pFund u)).symm
    rw [hp0_eq] at hEq
    have hu_eq : us[i.val]'i.isLt = u := (hLiftInj _ _ _ _ hEq).1
    exact hu_not (hu_eq ▸ List.getElem_mem i.isLt)

  have hQ_inj : ∀ {idx₁ idx₂ : ℕ} (h₁ : idx₁ < Q.length) (h₂ : idx₂ < Q.length),
      Q[idx₁]'h₁ = Q[idx₂]'h₂ → idx₁ = idx₂ := by
    intro idx₁ idx₂ h₁ h₂ hEq
    let i₁ : Fin us.length := ⟨idx₁, Nat.lt_of_lt_of_eq h₁ hQlen⟩
    let i₂ : Fin us.length := ⟨idx₂, Nat.lt_of_lt_of_eq h₂ hQlen⟩
    obtain ⟨sh₁', hQ₁⟩ := hQLift i₁
    obtain ⟨sh₂', hQ₂⟩ := hQLift i₂
    have hEq' : cut2eAddZ1 (pFund (us[i₁.val]'i₁.isLt)) sh₁' =
        cut2eAddZ1 (pFund (us[i₂.val]'i₂.isLt)) sh₂' := by
      calc cut2eAddZ1 (pFund (us[i₁.val]'i₁.isLt)) sh₁'
          = Q[idx₁]'h₁ := hQ₁.symm
        _ = Q[idx₂]'h₂ := hEq
        _ = cut2eAddZ1 (pFund (us[i₂.val]'i₂.isLt)) sh₂' := hQ₂
    have hus_eq : us[i₁.val]'i₁.isLt = us[i₂.val]'i₂.isLt := (hLiftInj _ _ _ _ hEq').1
    exact (List.Nodup.getElem_inj_iff hus_nd).mp hus_eq

  have hNeSelfNext : ∀ (x : ℕ), x < K → x ≠ (x + 1) % K := by
    intro x hx
    by_cases hx1 : x + 1 < K
    · rw [Nat.mod_eq_of_lt hx1]; omega
    · have hxK : x + 1 = K := by omega
      rw [hxK, Nat.mod_self]; omega

  have hNotBothAdj : ∀ (L : ℕ), 3 ≤ L → ∀ (x y : ℕ), x < L → y < L →
      ¬ ((x + 1) % L = y ∧ (y + 1) % L = x) := by
    intro L hL3 x y hx hy ⟨hxy, hyx⟩
    by_cases hx1 : x + 1 < L
    · rw [Nat.mod_eq_of_lt hx1] at hxy
      by_cases hy1 : y + 1 < L
      · rw [Nat.mod_eq_of_lt hy1] at hyx; omega
      · have hyL : y + 1 = L := by omega
        rw [hyL, Nat.mod_self] at hyx; omega
    · have hxL : x + 1 = L := by omega
      rw [hxL, Nat.mod_self] at hxy
      have hy1 : y + 1 < L := by omega
      rw [Nat.mod_eq_of_lt hy1] at hyx
      omega

  have hNextInj : ∀ {x y : ℕ}, x < K → y < K → (x + 1) % K = (y + 1) % K → x = y := by
    intro x y hx hy hmod
    by_cases hx1 : x + 1 < K
    · rw [Nat.mod_eq_of_lt hx1] at hmod
      by_cases hy1 : y + 1 < K
      · rw [Nat.mod_eq_of_lt hy1] at hmod; omega
      · have hyK : y + 1 = K := by omega
        rw [hyK, Nat.mod_self] at hmod; omega
    · have hxK : x + 1 = K := by omega
      rw [hxK, Nat.mod_self] at hmod
      by_cases hy1 : y + 1 < K
      · rw [Nat.mod_eq_of_lt hy1] at hmod; omega
      · omega

  have hTriHullEqVerts : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      triHull2D t = convexHull ℝ (tri2Verts t) := fun _ => rfl

  have hPrimalInter : ∀ (i j : Fin us.length), i ≠ j →
      let Bi := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)
      let Ci := Q[(i.val + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)
      let Bj := Q[j.val]'(Nat.lt_of_lt_of_eq j.isLt hQlen.symm)
      let Cj := Q[(j.val + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)
      ∀ q ∈ triHull2D (p₀, Bi, Ci) ∩ triHull2D (p₀, Bj, Cj),
        q = p₀ ∨
        ((i.val + 1) % K = j.val ∧ q ∈ segment ℝ p₀ Bj) ∨
        ((j.val + 1) % K = i.val ∧ q ∈ segment ℝ p₀ Bi) := by
    intro i j hij Bi Ci Bj Cj q ⟨hqi, hqj⟩
    have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
    obtain ⟨_, τ_i, hτ_i, k_i, hverts_i⟩ := hSecLift i
    obtain ⟨_, τ_j, hτ_j, k_j, hverts_j⟩ := hSecLift j
    have hHi : triHull2D (p₀, Bi, Ci) =
        triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ_i k_i) := by
      rw [hTriHullEqVerts, hTriHullEqVerts, hverts_i]
      rfl
    have hHj : triHull2D (p₀, Bj, Cj) =
        triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ_j k_j) := by
      rw [hTriHullEqVerts, hTriHullEqVerts, hverts_j]
      rfl
    have hq_inter : q ∈ convexHull ℝ (({p₀, Bi, Ci} : Set (ℝ × ℝ)) ∩ {p₀, Bj, Cj}) := by
      have hmem : q ∈ triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ_i k_i) ∩
          triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ_j k_j) := by
        rw [← hHi, ← hHj]; exact ⟨hqi, hqj⟩
      rw [hTriInter τ_i hτ_i k_i τ_j hτ_j k_j, hverts_i, hverts_j] at hmem
      exact hmem
    have hBi_p0 : Bi ≠ p₀ := hQ_ne_p0 i.val _
    have hCi_p0 : Ci ≠ p₀ := hQ_ne_p0 ((i.val + 1) % K) _
    have hBi_Bj : Bi ≠ Bj := fun h => hij_val (hQ_inj _ _ h)
    have hCi_Cj : Ci ≠ Cj := fun h =>
      hij_val (hNextInj i.isLt j.isLt (hQ_inj _ _ h))
    by_cases hadj_ij : (i.val + 1) % K = j.val
    · have hnot_ji : (j.val + 1) % K ≠ i.val := fun hji =>
        hNotBothAdj K hK3 i.val j.val i.isLt j.isLt ⟨hadj_ij, hji⟩
      have hCi_eq_Bj : Ci = Bj := hGetEq Q _ _ hadj_ij
      have hBi_Cj : Bi ≠ Cj := fun h => hnot_ji (hQ_inj _ _ h).symm
      have hSetEq : ({p₀, Bi, Ci} : Set (ℝ × ℝ)) ∩ {p₀, Bj, Cj} = {p₀, Bj} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, h2⟩
          · exact Or.inl rfl
          · rcases h2 with h | h | h
            · exact absurd h hBi_p0
            · exact absurd h hBi_Bj
            · exact absurd h hBi_Cj
          · rw [hCi_eq_Bj]; exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, Or.inl rfl⟩
          · exact ⟨Or.inr (Or.inr hCi_eq_Bj.symm), Or.inr (Or.inl rfl)⟩
      rw [hSetEq, convexHull_pair] at hq_inter
      exact Or.inr (Or.inl ⟨hadj_ij, hq_inter⟩)
    · by_cases hadj_ji : (j.val + 1) % K = i.val
      · have hCj_eq_Bi : Cj = Bi := hGetEq Q _ _ hadj_ji
        have hCi_Bj : Ci ≠ Bj := fun h => hadj_ij (hQ_inj _ _ h)
        have hSetEq : ({p₀, Bi, Ci} : Set (ℝ × ℝ)) ∩ {p₀, Bj, Cj} = {p₀, Bi} := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, h2⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · rcases h2 with h | h | h
              · exact absurd h hCi_p0
              · exact absurd h hCi_Bj
              · exact absurd h hCi_Cj
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, Or.inl rfl⟩
            · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr hCj_eq_Bi.symm)⟩
        rw [hSetEq, convexHull_pair] at hq_inter
        exact Or.inr (Or.inr ⟨hadj_ji, hq_inter⟩)
      · have hCi_Bj : Ci ≠ Bj := fun h => hadj_ij (hQ_inj _ _ h)
        have hBi_Cj : Bi ≠ Cj := fun h => hadj_ji (hQ_inj _ _ h).symm
        have hSetEq : ({p₀, Bi, Ci} : Set (ℝ × ℝ)) ∩ {p₀, Bj, Cj} = {p₀} := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, h2⟩
            · rfl
            · rcases h2 with h | h | h
              · exact absurd h hBi_p0
              · exact absurd h hBi_Bj
              · exact absurd h hBi_Cj
            · rcases h2 with h | h | h
              · exact absurd h hCi_p0
              · exact absurd h hCi_Bj
              · exact absurd h hCi_Cj
          · rintro rfl
            exact ⟨Or.inl rfl, Or.inl rfl⟩
        rw [hSetEq, convexHull_singleton, Set.mem_singleton_iff] at hq_inter
        exact Or.inl hq_inter

  have hAdjSecHelper : ∀ (a b : Fin S_list.length) {q : ℝ × ℝ},
      q ≠ p₀ →
      q ∈ triHull2D (S_list[a.val]'a.isLt) →
      q ∈ triHull2D (S_list[b.val]'b.isLt) →
      (a.val / 2 + 1) % K = b.val / 2 →
      q ∈ segment ℝ p₀ (Q[b.val / 2]'(Nat.lt_of_lt_of_eq (by have := b.isLt; omega : b.val / 2 < K) hQlen.symm)) →
      (a.val + 1) % S_list.length = b.val ∧
        q ∈ segment ℝ p₀ (S_list[a.val]'a.isLt).2.2 := by
    intro a b q hq_ne hqa hqb hadj_ab hq_seg
    let i : Fin us.length := ⟨a.val / 2, by have := a.isLt; omega⟩
    let j : Fin us.length := ⟨b.val / 2, by have := b.isLt; omega⟩
    have hDi : det2D ((Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)) - p₀)
        ((Q[(i.val + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)) - p₀) ≠ 0 :=
      ne_of_gt (hSecLift i).1
    have hDj : det2D ((Q[j.val]'(Nat.lt_of_lt_of_eq j.isLt hQlen.symm)) - p₀)
        ((Q[(j.val + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)) - p₀) ≠ 0 :=
      ne_of_gt (hSecLift j).1
    obtain ⟨s, hs0, hs1, hq_s⟩ := (hSegIff _ _ q).mp hq_seg
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le hs0 with rfl | hlt
      · exfalso
        apply hq_ne
        rw [hq_s]
        simp
      · exact hlt
    have hCi_eq_Bj : Q[(i.val + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm) =
        Q[j.val]'(Nat.lt_of_lt_of_eq j.isLt hQlen.symm) :=
      hGetEq Q _ _ hadj_ab
    have ha_odd : a.val % 2 ≠ 0 := by
      intro hev
      have ha_eq : a.val = 2 * i.val := by dsimp only [i]; omega
      have h2i : 2 * i.val < S_list.length := by omega
      rw [hGetEq S_list a.isLt h2i ha_eq] at hqa
      obtain ⟨α₀, α₁, α₂, _, _, _, hαsum, hq_α, hα21, _, _⟩ :=
        hSectorBaryEven i.val i.isLt h2i hqa
      have hq_s_i : q = (1 - s) • p₀ + (0 : ℝ) • (Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)) +
          s • (Q[(i.val + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)) := by
        rw [hCi_eq_Bj, zero_smul, add_zero]
        exact hq_s
      have huniq := hBaryUniq2D hDi hαsum (by ring : (1 - s) + 0 + s = 1) (hq_α.symm.trans hq_s_i)
      linarith [huniq.2.1, huniq.2.2]
    have hb_even : b.val % 2 = 0 := by
      by_contra hodd
      have hb_eq : b.val = 2 * j.val + 1 := by dsimp only [j]; omega
      have h2j : 2 * j.val < S_list.length := by omega
      have h2j1 : 2 * j.val + 1 < S_list.length := by omega
      rw [hGetEq S_list b.isLt h2j1 hb_eq] at hqb
      obtain ⟨β₀, β₁, β₂, _, _, _, hβsum, hq_β, hβ12, _, _, _⟩ :=
        hSectorBaryOdd j.val j.isLt h2j h2j1 hqb
      have hq_s_j : q = (1 - s) • p₀ + s • (Q[j.val]'(Nat.lt_of_lt_of_eq j.isLt hQlen.symm)) +
          (0 : ℝ) • (Q[(j.val + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)) := by
        rw [zero_smul, add_zero]
        exact hq_s
      have huniq := hBaryUniq2D hDj hβsum (by ring : (1 - s) + s + 0 = 1) (hq_β.symm.trans hq_s_j)
      linarith [huniq.2.1, huniq.2.2]
    have ha_eq : a.val = 2 * i.val + 1 := by dsimp only [i]; omega
    have hb_eq : b.val = 2 * j.val := by dsimp only [j]; omega
    have h2i : 2 * i.val < S_list.length := by omega
    have h2i1 : 2 * i.val + 1 < S_list.length := by omega
    have hqa' : q ∈ triHull2D (S_list[2 * i.val + 1]'h2i1) := by
      rwa [← hGetEq S_list a.isLt h2i1 ha_eq]
    obtain ⟨α₀, α₁, α₂, _, _, _, hαsum, hq_α, _, _, _, hseg_odd⟩ :=
      hSectorBaryOdd i.val i.isLt h2i h2i1 hqa'
    have hq_s_i : q = (1 - s) • p₀ + (0 : ℝ) • (Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)) +
        s • (Q[(i.val + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)) := by
      rw [hCi_eq_Bj, zero_smul, add_zero]
      exact hq_s
    have huniq := hBaryUniq2D hDi hαsum (by ring : (1 - s) + 0 + s = 1) (hq_α.symm.trans hq_s_i)
    have hq_on_ray : q ∈ segment ℝ p₀ (S_list[a.val]'a.isLt).2.2 := by
      rw [hGetEq S_list a.isLt h2i1 ha_eq]
      exact hseg_odd huniq.2.1
    have hmod_ab : (a.val + 1) % S_list.length = b.val := by
      rw [ha_eq, hb_eq, hS_len]
      have hstep : 2 * i.val + 1 + 1 = 2 * (i.val + 1) := by omega
      rw [hstep]
      by_cases hi1 : i.val + 1 < K
      · have hj_eq : j.val = i.val + 1 := by
          dsimp only [i, j] at hadj_ab ⊢
          rw [Nat.mod_eq_of_lt hi1] at hadj_ab
          exact hadj_ab.symm
        rw [hj_eq]
        exact Nat.mod_eq_of_lt (by omega)
      · have hiK : i.val + 1 = K := by have := i.isLt; omega
        have hj0 : j.val = 0 := by
          dsimp only [i, j] at hadj_ab ⊢
          rw [hiK, Nat.mod_self] at hadj_ab
          exact hadj_ab.symm
        rw [hiK, hj0, Nat.mod_self]
    exact ⟨hmod_ab, hq_on_ray⟩

  have hSecInter : ∀ a b : Fin (fc1cDualSectors p₀ Q).length, a ≠ b →
      ∀ q ∈ triHull2D ((fc1cDualSectors p₀ Q)[a.val]'a.isLt) ∩
            triHull2D ((fc1cDualSectors p₀ Q)[b.val]'b.isLt),
        q = p₀ ∨
        ((a.val + 1) % (fc1cDualSectors p₀ Q).length = b.val ∧
          q ∈ segment ℝ p₀ ((fc1cDualSectors p₀ Q)[a.val]'a.isLt).2.2) ∨
        ((b.val + 1) % (fc1cDualSectors p₀ Q).length = a.val ∧
          q ∈ segment ℝ p₀ ((fc1cDualSectors p₀ Q)[b.val]'b.isLt).2.2) := by
    intro a b hab q ⟨hqa, hqb⟩
    change a ≠ b at hab
    have hab_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have ha_lt : a.val < 2 * us.length := Nat.lt_of_lt_of_eq a.isLt hS_len
    have hb_lt : b.val < 2 * us.length := Nat.lt_of_lt_of_eq b.isLt hS_len
    let i : Fin us.length := ⟨a.val / 2, by omega⟩
    let j : Fin us.length := ⟨b.val / 2, by omega⟩
    by_cases hij : i = j
    · have hij_div : a.val / 2 = b.val / 2 := congrArg Fin.val hij
      have hDi : det2D ((Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)) - p₀)
          ((Q[(i.val + 1) % K]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hK_pos) hQlen.symm)) - p₀) ≠ 0 :=
        ne_of_gt (hSecLift i).1
      have h2i : 2 * i.val < S_list.length := by omega
      have h2i1 : 2 * i.val + 1 < S_list.length := by omega
      by_cases hev : a.val % 2 = 0
      · have ha_eq : a.val = 2 * i.val := by dsimp only [i]; omega
        have hb_eq : b.val = 2 * i.val + 1 := by dsimp only [i]; omega
        have hqa' : q ∈ triHull2D (S_list[2 * i.val]'h2i) := by
          rwa [← hGetEq S_list a.isLt h2i ha_eq]
        have hqb' : q ∈ triHull2D (S_list[2 * i.val + 1]'h2i1) := by
          rwa [← hGetEq S_list b.isLt h2i1 hb_eq]
        obtain ⟨α₀, α₁, α₂, _, _, _, hαsum, hq_α, hα21, _, hseg_ev⟩ :=
          hSectorBaryEven i.val i.isLt h2i hqa'
        obtain ⟨β₀, β₁, β₂, _, _, _, hβsum, hq_β, hβ12, _, _, _⟩ :=
          hSectorBaryOdd i.val i.isLt h2i h2i1 hqb'
        have huniq := hBaryUniq2D hDi hαsum hβsum (hq_α.symm.trans hq_β)
        have hα12 : α₁ = α₂ := by linarith [huniq.2.1, huniq.2.2]
        have hmod : (a.val + 1) % S_list.length = b.val := by
          rw [ha_eq, hb_eq, hS_len]
          exact Nat.mod_eq_of_lt (by omega)
        have hseg : q ∈ segment ℝ p₀ (S_list[a.val]'a.isLt).2.2 := by
          rw [hGetEq S_list a.isLt h2i ha_eq]
          exact hseg_ev hα12
        exact Or.inr (Or.inl ⟨hmod, hseg⟩)
      · have ha_eq : a.val = 2 * i.val + 1 := by dsimp only [i]; omega
        have hb_eq : b.val = 2 * i.val := by dsimp only [i]; omega
        have hqa' : q ∈ triHull2D (S_list[2 * i.val + 1]'h2i1) := by
          rwa [← hGetEq S_list a.isLt h2i1 ha_eq]
        have hqb' : q ∈ triHull2D (S_list[2 * i.val]'h2i) := by
          rwa [← hGetEq S_list b.isLt h2i hb_eq]
        obtain ⟨α₀, α₁, α₂, _, _, _, hαsum, hq_α, hα12, _, _, _⟩ :=
          hSectorBaryOdd i.val i.isLt h2i h2i1 hqa'
        obtain ⟨β₀, β₁, β₂, _, _, _, hβsum, hq_β, hβ21, _, hseg_ev⟩ :=
          hSectorBaryEven i.val i.isLt h2i hqb'
        have huniq := hBaryUniq2D hDi hαsum hβsum (hq_α.symm.trans hq_β)
        have hβ12 : β₁ = β₂ := by linarith [huniq.2.1, huniq.2.2]
        have hmod : (b.val + 1) % S_list.length = a.val := by
          rw [ha_eq, hb_eq, hS_len]
          exact Nat.mod_eq_of_lt (by omega)
        have hseg : q ∈ segment ℝ p₀ (S_list[b.val]'b.isLt).2.2 := by
          rw [hGetEq S_list b.isLt h2i hb_eq]
          exact hseg_ev hβ12
        exact Or.inr (Or.inr ⟨hmod, hseg⟩)
    · by_cases hqp0 : q = p₀
      · exact Or.inl hqp0
      · have hqi := hSectorInPrimal a hqa
        have hqj := hSectorInPrimal b hqb
        rcases hPrimalInter i j hij q ⟨hqi, hqj⟩ with hq0 | ⟨hadj_ij, hseg_j⟩ | ⟨hadj_ji, hseg_i⟩
        · exact Or.inl hq0
        · exact Or.inr (Or.inl (hAdjSecHelper a b hqp0 hqa hqb hadj_ij hseg_j))
        · exact Or.inr (Or.inr (hAdjSecHelper b a hqp0 hqb hqa hadj_ji hseg_i))

  have hSegIntEmpty : ∀ (w q : ℝ × ℝ), q ∉ interior (segment ℝ p₀ w) := by
    intro w q hq_int
    have hq_seg : q ∈ segment ℝ p₀ w := interior_subset hq_int
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq_int)
    have hSegDetZero : ∀ z ∈ segment ℝ p₀ w, det2D (w - p₀) (z - p₀) = 0 := by
      intro z hz
      obtain ⟨s, _, _, rfl⟩ := (hSegIff p₀ w z).mp hz
      dsimp [det2D]
      ring
    let z₁ : ℝ × ℝ := (q.1 + ε / 2, q.2)
    let z₂ : ℝ × ℝ := (q.1, q.2 + ε / 2)
    have hz₁_ball : z₁ ∈ Metric.ball q ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      dsimp only [z₁]
      rw [dist_self, Real.dist_eq]
      have hdiff : q.1 + ε / 2 - q.1 = ε / 2 := by ring
      rw [hdiff, abs_of_pos (by linarith), max_eq_left (by linarith)]
      linarith
    have hz₂_ball : z₂ ∈ Metric.ball q ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      dsimp only [z₂]
      rw [dist_self, Real.dist_eq]
      have hdiff : q.2 + ε / 2 - q.2 = ε / 2 := by ring
      rw [hdiff, abs_of_pos (by linarith), max_eq_right (by linarith)]
      linarith
    have hz₁_seg : z₁ ∈ segment ℝ p₀ w := hball hz₁_ball
    have hz₂_seg : z₂ ∈ segment ℝ p₀ w := hball hz₂_ball
    have hdq := hSegDetZero q hq_seg
    have hd1 := hSegDetZero z₁ hz₁_seg
    have hd2 := hSegDetZero z₂ hz₂_seg
    have hw2_mul : (w.2 - p₀.2) * (ε / 2) = 0 := by
      dsimp only [z₁, det2D, Prod.fst_sub, Prod.snd_sub] at hdq hd1
      linear_combination hdq - hd1
    have hw1_mul : (w.1 - p₀.1) * (ε / 2) = 0 := by
      dsimp only [z₂, det2D, Prod.fst_sub, Prod.snd_sub] at hdq hd2
      linear_combination hd2 - hdq
    have hε2_ne : ε / 2 ≠ 0 := by linarith
    have hw1 : w.1 = p₀.1 := sub_eq_zero.mp ((mul_eq_zero.mp hw1_mul).resolve_right hε2_ne)
    have hw2 : w.2 = p₀.2 := sub_eq_zero.mp ((mul_eq_zero.mp hw2_mul).resolve_right hε2_ne)
    have hw_eq : w = p₀ := Prod.ext hw1 hw2
    rw [hw_eq, segment_same ℝ p₀, Set.mem_singleton_iff] at hq_seg hz₁_seg
    have hq1 : q.1 = p₀.1 := congrArg Prod.fst hq_seg
    have hz1_1 : q.1 + ε / 2 = p₀.1 := congrArg Prod.fst hz₁_seg
    linarith

  have hSecDisj : ∀ a b : Fin (fc1cDualSectors p₀ Q).length, a ≠ b →
      Disjoint (interior (triHull2D ((fc1cDualSectors p₀ Q)[a.val]'a.isLt)))
               (interior (triHull2D ((fc1cDualSectors p₀ Q)[b.val]'b.isLt))) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro q hqa hqb
    have hq_int : q ∈ interior (triHull2D (S_list[a.val]'a.isLt) ∩
        triHull2D (S_list[b.val]'b.isLt)) := by
      rw [interior_inter]
      exact ⟨hqa, hqb⟩
    have hS3 : 3 ≤ S_list.length := by omega
    have hnot_both := hNotBothAdj S_list.length hS3 a.val b.val a.isLt b.isLt
    let w : ℝ × ℝ :=
      if (a.val + 1) % S_list.length = b.val then (S_list[a.val]'a.isLt).2.2
      else if (b.val + 1) % S_list.length = a.val then (S_list[b.val]'b.isLt).2.2
      else p₀
    have hSubSeg : triHull2D (S_list[a.val]'a.isLt) ∩ triHull2D (S_list[b.val]'b.isLt) ⊆
        segment ℝ p₀ w := by
      intro z hz
      rcases hSecInter a b hab z hz with rfl | ⟨hadj_ab, hz_seg⟩ | ⟨hadj_ba, hz_seg⟩
      · exact left_mem_segment ℝ p₀ w
      · dsimp only [w]
        rw [if_pos hadj_ab]
        exact hz_seg
      · have hnot_ab : (a.val + 1) % S_list.length ≠ b.val := fun hab' =>
          hnot_both ⟨hab', hadj_ba⟩
        dsimp only [w]
        rw [if_neg hnot_ab, if_pos hadj_ba]
        exact hz_seg
    exact hSegIntEmpty w q (interior_mono hSubSeg hq_int)

  have hSecGauge : ∀ S ∈ fc1cDualSectors p₀ Q, ∀ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      fc1cDualGauge p₀ Q (α₀ • p₀ + α₁ • S.2.1 + α₂ • S.2.2) = α₁ + α₂ := by
    intro S hS α₀ α₁ α₂ hα0 hα1 hα2 hαsum
    let q := α₀ • p₀ + α₁ • S.2.1 + α₂ • S.2.2
    change S ∈ S_list at hS
    obtain ⟨r_val, hr_lt, hSr_eq⟩ := List.mem_iff_getElem.mp hS
    let r : Fin S_list.length := ⟨r_val, hr_lt⟩
    have hS_eq : S_list[r.val]'r.isLt = S := hSr_eq
    have hS_1 : S.1 = p₀ := by rw [← hS_eq]; exact hS_fst r
    have hS_tuple : S = (p₀, S.2.1, S.2.2) := Prod.ext hS_1 rfl
    let Dr := det2D (S.2.1 - p₀) (S.2.2 - p₀)
    have hDr_pos : 0 < Dr := hSecDet S hS
    have hDr_ne : Dr ≠ 0 := ne_of_gt hDr_pos
    have hq_sub : q - p₀ = α₁ • (S.2.1 - p₀) + α₂ • (S.2.2 - p₀) := by
      dsimp only [q]
      ext
      · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination p₀.1 * hαsum
      · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination p₀.2 * hαsum
    have hNumEq : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        det2D (T.2.1 - T.2.2) (q - p₀) =
          det2D (q - p₀) (T.2.2 - p₀) + det2D (T.2.1 - p₀) (q - p₀) := by
      intro T
      dsimp [det2D]
      ring
    have hAtR : 0 ≤ det2D (q - p₀) (S.2.2 - p₀) ∧ 0 ≤ det2D (S.2.1 - p₀) (q - p₀) := by
      have hd1 : det2D (q - p₀) (S.2.2 - p₀) = α₁ * Dr := by
        rw [hq_sub]; dsimp [Dr, det2D]; ring
      have hd2 : det2D (S.2.1 - p₀) (q - p₀) = α₂ * Dr := by
        rw [hq_sub]; dsimp [Dr, det2D]; ring
      rw [hd1, hd2]
      exact ⟨mul_nonneg hα1 (le_of_lt hDr_pos), mul_nonneg hα2 (le_of_lt hDr_pos)⟩
    have hCrossAgree : ∀ (a : Fin S_list.length),
        let Sa := S_list[a.val]'a.isLt
        0 ≤ det2D (q - p₀) (Sa.2.2 - p₀) ∧ 0 ≤ det2D (Sa.2.1 - p₀) (q - p₀) →
        det2D (Sa.2.1 - Sa.2.2) (q - p₀) / det2D (Sa.2.1 - p₀) (Sa.2.2 - p₀) = α₁ + α₂ := by
      intro a Sa ⟨hcone1, hcone2⟩
      have hSa_mem : Sa ∈ S_list := List.getElem_mem a.isLt
      have hSa_1 : Sa.1 = p₀ := hS_fst a
      have hSa_tuple : Sa = (p₀, Sa.2.1, Sa.2.2) := Prod.ext hSa_1 rfl
      let Da := det2D (Sa.2.1 - p₀) (Sa.2.2 - p₀)
      have hDa_pos : 0 < Da := hSecDet Sa hSa_mem
      have hDa_ne : Da ≠ 0 := ne_of_gt hDa_pos
      let c₁ := det2D (q - p₀) (Sa.2.2 - p₀) / Da
      let c₂ := det2D (Sa.2.1 - p₀) (q - p₀) / Da
      have hc1_nn : 0 ≤ c₁ := div_nonneg hcone1 (le_of_lt hDa_pos)
      have hc2_nn : 0 ≤ c₂ := div_nonneg hcone2 (le_of_lt hDa_pos)
      have hLHS_eq : det2D (Sa.2.1 - Sa.2.2) (q - p₀) / Da = c₁ + c₂ := by
        rw [hNumEq Sa, add_div]
      rw [show det2D (Sa.2.1 - p₀) (Sa.2.2 - p₀) = Da from rfl, hLHS_eq]
      have hCramer : q - p₀ = c₁ • (Sa.2.1 - p₀) + c₂ • (Sa.2.2 - p₀) := by
        dsimp only [c₁, c₂]
        ext
        · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          field_simp [hDa_ne]
          dsimp only [Da, det2D, Prod.fst_sub, Prod.snd_sub]
          ring
        · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          field_simp [hDa_ne]
          dsimp only [Da, det2D, Prod.fst_sub, Prod.snd_sub]
          ring
      by_cases har : a = r
      · have hSa_S : Sa = S := by
          dsimp only [Sa]
          rw [har, hS_eq]
        have hd1 : det2D (q - p₀) (Sa.2.2 - p₀) = α₁ * Da := by
          dsimp only [Da]; rw [hSa_S, hq_sub]; dsimp [det2D]; ring
        have hd2 : det2D (Sa.2.1 - p₀) (q - p₀) = α₂ * Da := by
          dsimp only [Da]; rw [hSa_S, hq_sub]; dsimp [det2D]; ring
        dsimp only [c₁, c₂]
        rw [hd1, hd2, mul_div_cancel_right₀ α₁ hDa_ne, mul_div_cancel_right₀ α₂ hDa_ne]
      · by_cases hqp0 : q = p₀
        · have hc1_0 : c₁ = 0 := by
            dsimp only [c₁]; rw [hqp0, sub_self]; dsimp [det2D]; ring
          have hc2_0 : c₂ = 0 := by
            dsimp only [c₂]; rw [hqp0, sub_self]; dsimp [det2D]; ring
          have hq_p0_comb : α₀ • p₀ + α₁ • S.2.1 + α₂ • S.2.2 =
              (1 : ℝ) • p₀ + (0 : ℝ) • S.2.1 + (0 : ℝ) • S.2.2 := by
            change q = (1 : ℝ) • p₀ + (0 : ℝ) • S.2.1 + (0 : ℝ) • S.2.2
            rw [hqp0]
            simp
          have huniq := hBaryUniq2D hDr_ne hαsum (by ring : (1 : ℝ) + 0 + 0 = 1) hq_p0_comb
          rw [hc1_0, hc2_0, huniq.2.1, huniq.2.2]
        · have hc12_pos : 0 < c₁ + c₂ := by
            by_contra hle
            have hc1_0 : c₁ = 0 := by linarith
            have hc2_0 : c₂ = 0 := by linarith
            apply hqp0
            apply sub_eq_zero.mp
            rw [hCramer, hc1_0, hc2_0, zero_smul, zero_smul, add_zero]
          let η := min (1 : ℝ) ((c₁ + c₂)⁻¹)
          have hη_pos : 0 < η := lt_min zero_lt_one (inv_pos.mpr hc12_pos)
          have hη_ne : η ≠ 0 := ne_of_gt hη_pos
          have hη_le1 : η ≤ 1 := min_le_left _ _
          have hη_c12 : η * (c₁ + c₂) ≤ 1 := by
            have hle_inv : η ≤ (c₁ + c₂)⁻¹ := min_le_right _ _
            calc η * (c₁ + c₂) ≤ (c₁ + c₂)⁻¹ * (c₁ + c₂) :=
                  mul_le_mul_of_nonneg_right hle_inv (le_of_lt hc12_pos)
              _ = 1 := inv_mul_cancel₀ (ne_of_gt hc12_pos)
          have hη_α12 : η * (α₁ + α₂) ≤ 1 := by
            have hα12_le1 : α₁ + α₂ ≤ 1 := by linarith
            nlinarith
          let q_η := p₀ + η • (q - p₀)
          have hqη_ne : q_η ≠ p₀ := by
            intro hEq
            have hsmul : η • (q - p₀) = 0 := by
              have h1 := congrArg (fun z => z - p₀) hEq
              simpa [q_η] using h1
            rcases smul_eq_zero.mp hsmul with h0 | hsub0
            · exact hη_ne h0
            · exact hqp0 (sub_eq_zero.mp hsub0)
          have hqη_a_eq : q_η = (1 - η * (c₁ + c₂)) • p₀ + (η * c₁) • Sa.2.1 +
              (η * c₂) • Sa.2.2 := by
            dsimp only [q_η]
            rw [hCramer]
            ext <;> simp <;> ring
          have hqη_r_eq : q_η = (1 - η * (α₁ + α₂)) • p₀ + (η * α₁) • S.2.1 +
              (η * α₂) • S.2.2 := by
            dsimp only [q_η]
            rw [hq_sub]
            ext <;> simp <;> ring
          have hqη_in_a : q_η ∈ triHull2D Sa := by
            rw [hSa_tuple, hTriHullBary]
            exact ⟨1 - η * (c₁ + c₂), η * c₁, η * c₂,
              by linarith, mul_nonneg (le_of_lt hη_pos) hc1_nn,
              mul_nonneg (le_of_lt hη_pos) hc2_nn, by ring, hqη_a_eq⟩
          have hqη_in_r : q_η ∈ triHull2D (S_list[r.val]'r.isLt) := by
            rw [hS_eq, hS_tuple, hTriHullBary]
            exact ⟨1 - η * (α₁ + α₂), η * α₁, η * α₂,
              by linarith, mul_nonneg (le_of_lt hη_pos) hα1,
              mul_nonneg (le_of_lt hη_pos) hα2, by ring, hqη_r_eq⟩
          rcases hSecInter a r har q_η ⟨hqη_in_a, hqη_in_r⟩ with
              hq0 | ⟨hadj_ar, hseg_a⟩ | ⟨hadj_ra, hseg_r⟩
          · exact absurd hq0 hqη_ne
          · obtain ⟨s, _, _, hqη_s⟩ := (hSegIff _ _ q_η).mp hseg_a
            have hRay_eq : Sa.2.2 = S.2.1 := by
              have hadj := hS_adj a
              have hR_eq : S_list[(a.val + 1) % S_list.length]'
                  (Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)) = S := by
                rw [hGetEq S_list _ r.isLt hadj_ar, hS_eq]
              dsimp only [Sa]
              rw [hadj, hR_eq]
            have hcomb_a : (1 - η * (c₁ + c₂)) • p₀ + (η * c₁) • Sa.2.1 + (η * c₂) • Sa.2.2 =
                (1 - s) • p₀ + (0 : ℝ) • Sa.2.1 + s • Sa.2.2 := by
              calc (1 - η * (c₁ + c₂)) • p₀ + (η * c₁) • Sa.2.1 + (η * c₂) • Sa.2.2
                  = q_η := hqη_a_eq.symm
                _ = (1 - s) • p₀ + s • Sa.2.2 := hqη_s
                _ = (1 - s) • p₀ + (0 : ℝ) • Sa.2.1 + s • Sa.2.2 := by
                    rw [zero_smul, add_zero]
            have hcomb_r : (1 - η * (α₁ + α₂)) • p₀ + (η * α₁) • S.2.1 + (η * α₂) • S.2.2 =
                (1 - s) • p₀ + s • S.2.1 + (0 : ℝ) • S.2.2 := by
              calc (1 - η * (α₁ + α₂)) • p₀ + (η * α₁) • S.2.1 + (η * α₂) • S.2.2
                  = q_η := hqη_r_eq.symm
                _ = (1 - s) • p₀ + s • Sa.2.2 := hqη_s
                _ = (1 - s) • p₀ + s • S.2.1 + (0 : ℝ) • S.2.2 := by
                    rw [hRay_eq, zero_smul, add_zero]
            have hua := hBaryUniq2D hDa_ne (by ring) (by ring) hcomb_a
            have hur := hBaryUniq2D hDr_ne (by ring) (by ring) hcomb_r
            have hmul_eq : η * ((c₁ + c₂) - (α₁ + α₂)) = 0 := by
              linear_combination hua.2.1 + hua.2.2 - hur.2.1 - hur.2.2
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_eq).resolve_left hη_ne)
          · rw [hS_eq] at hseg_r
            obtain ⟨s, _, _, hqη_s⟩ := (hSegIff _ _ q_η).mp hseg_r
            have hRay_eq : S.2.2 = Sa.2.1 := by
              have hadj := hS_adj r
              have hA_eq : S_list[(r.val + 1) % S_list.length]'
                  (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) = Sa :=
                hGetEq S_list _ a.isLt hadj_ra
              rw [← hS_eq, hadj, hA_eq]
            have hcomb_r : (1 - η * (α₁ + α₂)) • p₀ + (η * α₁) • S.2.1 + (η * α₂) • S.2.2 =
                (1 - s) • p₀ + (0 : ℝ) • S.2.1 + s • S.2.2 := by
              calc (1 - η * (α₁ + α₂)) • p₀ + (η * α₁) • S.2.1 + (η * α₂) • S.2.2
                  = q_η := hqη_r_eq.symm
                _ = (1 - s) • p₀ + s • S.2.2 := hqη_s
                _ = (1 - s) • p₀ + (0 : ℝ) • S.2.1 + s • S.2.2 := by
                    rw [zero_smul, add_zero]
            have hcomb_a : (1 - η * (c₁ + c₂)) • p₀ + (η * c₁) • Sa.2.1 + (η * c₂) • Sa.2.2 =
                (1 - s) • p₀ + s • Sa.2.1 + (0 : ℝ) • Sa.2.2 := by
              calc (1 - η * (c₁ + c₂)) • p₀ + (η * c₁) • Sa.2.1 + (η * c₂) • Sa.2.2
                  = q_η := hqη_a_eq.symm
                _ = (1 - s) • p₀ + s • S.2.2 := hqη_s
                _ = (1 - s) • p₀ + s • Sa.2.1 + (0 : ℝ) • Sa.2.2 := by
                    rw [hRay_eq, zero_smul, add_zero]
            have hur := hBaryUniq2D hDr_ne (by ring) (by ring) hcomb_r
            have hua := hBaryUniq2D hDa_ne (by ring) (by ring) hcomb_a
            have hmul_eq : η * ((c₁ + c₂) - (α₁ + α₂)) = 0 := by
              linear_combination hua.2.1 + hua.2.2 - hur.2.1 - hur.2.2
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_eq).resolve_left hη_ne)
    have hWalk : ∀ (rem idx : ℕ), idx + rem = S_list.length → idx ≤ r.val →
        fc1cDualGaugeAux p₀ q (S_list.drop idx) = α₁ + α₂ := by
      intro rem
      induction rem with
      | zero =>
        intro idx hsum hle
        exfalso
        have := r.isLt
        omega
      | succ rem' ih =>
        cases rem' with
        | zero =>
          intro idx hsum hle
          have hidx_eq : idx = r.val := by have := r.isLt; omega
          have hidx0 : idx < S_list.length := by omega
          have hd0 : S_list.drop idx = (S_list[idx]'hidx0) :: S_list.drop (idx + 1) :=
            List.drop_eq_getElem_cons hidx0
          have hd1 : S_list.drop (idx + 1) = [] := List.drop_of_length_le (by omega)
          rw [hd0, hd1]
          simp only [fc1cDualGaugeAux]
          have hfin_eq : (⟨idx, hidx0⟩ : Fin S_list.length) = r := Fin.ext hidx_eq
          have hS_idx : S_list[idx]'hidx0 = S := by
            rw [hGetEq S_list hidx0 r.isLt hidx_eq, hS_eq]
          refine hCrossAgree ⟨idx, hidx0⟩ ?_
          dsimp only
          rw [hS_idx]
          exact hAtR
        | succ m' =>
          intro idx hsum hle
          have hidx0 : idx < S_list.length := by omega
          have hidx1 : idx + 1 < S_list.length := by omega
          have hd0 : S_list.drop idx = (S_list[idx]'hidx0) :: S_list.drop (idx + 1) :=
            List.drop_eq_getElem_cons hidx0
          have hd1 : S_list.drop (idx + 1) =
              (S_list[idx + 1]'hidx1) :: S_list.drop (idx + 2) :=
            List.drop_eq_getElem_cons hidx1
          rw [hd0, hd1]
          simp only [fc1cDualGaugeAux]
          split_ifs with hguard
          · exact hCrossAgree ⟨idx, hidx0⟩ hguard
          · rw [← hd1]
            have hne_r : idx ≠ r.val := by
              intro heq
              apply hguard
              have hS_idx : S_list[idx]'hidx0 = S := by
                rw [hGetEq S_list hidx0 r.isLt heq, hS_eq]
              rw [hS_idx]
              exact hAtR
            exact ih (idx + 1) (by omega) (by omega)
    unfold fc1cDualGauge
    change fc1cDualGaugeAux p₀ q S_list = α₁ + α₂
    simpa only [List.drop_zero] using hWalk S_list.length 0 (by omega) (Nat.zero_le _)

  exact ⟨hRimEq, hLidSetEq, hSecDet, hSecDisj, hSecInter, hSecGauge⟩


theorem cut2cw_bdry_rim_det_and_ray_inter {n N₂ : ℕ}
    (p₀ q_ctr : ℝ × ℝ) (sgn_x : ℝ)
    (us : List (Fin N₂)) (Q : List (ℝ × ℝ))
    (mBotZOf : Fin N₂ → ℝ) (pVertZOf : Fin n → ℝ)
    (wChainInt wChainBdry : Fin N₂ → List (Fin n))
    (bChain : List (Fin n))
    (hk3 : 3 ≤ us.length)
    (hQlen : Q.length = us.length) :
    (sgn_x = 1 ∨ sgn_x = -1) →
    0 < sgn_x * (q_ctr.1 - p₀.1) →
    q_ctr.2 = p₀.2 →
    (Q[0]'(by omega)).1 = p₀.1 →
    (Q[us.length - 1]'(by omega)).1 = p₀.1 →
    (∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
      0 < sgn_x * ((Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)).1 - p₀.1)) →
    (∀ i : Fin (us.length - 1),
      let B := Q[i.val]'(by omega)
      let C := Q[i.val + 1]'(by omega)
      0 < det2D (B - p₀) (C - p₀)) →
    |mBotZOf (us[0]'(by omega)) - (p₀.2 + (Q[0]'(by omega)).2) / 2| <
      (1 / 64 : ℝ) * |(Q[0]'(by omega)).2 - p₀.2| →
    |mBotZOf (us[us.length - 1]'(by omega)) - (p₀.2 + (Q[us.length - 1]'(by omega)).2) / 2| <
      (1 / 64 : ℝ) * |(Q[us.length - 1]'(by omega)).2 - p₀.2| →
    (∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
      mBotZOf (us[i.val]'i.isLt) =
        (p₀.2 + (Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)).2) / 2) →
    (∀ i : Fin (us.length - 1),
      let B := Q[i.val]'(by omega)
      let C := Q[i.val + 1]'(by omega)
      let c_T := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let m_B : ℝ × ℝ := ((p₀.1 + B.1) / 2, mBotZOf (us[i.val]'(by omega)))
      let m_C : ℝ × ℝ := ((p₀.1 + C.1) / 2, mBotZOf (us[i.val + 1]'(by omega)))
      0 < det2D (m_B - q_ctr) (c_T - q_ctr) ∧ 0 < det2D (c_T - q_ctr) (m_C - q_ctr)) →
    1 ≤ (wChainBdry (us[0]'(by omega))).length →
    1 ≤ (wChainBdry (us[us.length - 1]'(by omega))).length →
    (∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
      1 ≤ (wChainInt (us[i.val]'i.isLt)).length) →
    1 ≤ bChain.length →
    (∀ hw0 : 0 < bChain.length,
      (0 : ℝ) < sgn_x * (pVertZOf (bChain[0]'hw0) - mBotZOf (us[0]'(by omega)))) →
    (∀ r : ℕ, ∀ hr : r + 1 < bChain.length,
      (0 : ℝ) < sgn_x * (pVertZOf (bChain[r + 1]'hr) - pVertZOf (bChain[r]'(Nat.lt_of_succ_lt hr)))) →
    (∀ hwL : bChain.length - 1 < bChain.length,
      (0 : ℝ) < sgn_x * (mBotZOf (us[us.length - 1]'(by omega)) -
        pVertZOf (bChain[bChain.length - 1]'hwL))) →
    let P_rim := cut2cwRimVerts2D p₀ us Q mBotZOf pVertZOf wChainInt wChainBdry bChain false
    let M := P_rim.length
    3 ≤ M ∧
    (∀ r : Fin M,
      0 < det2D ((P_rim[r.val]'r.isLt) - q_ctr)
        ((P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) - q_ctr)) ∧
    (∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
      ∀ q ∈ triHull2D (q_ctr, P_rim[r₁.val]'r₁.isLt,
            P_rim[(r₁.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₁.isLt))) ∩
          triHull2D (q_ctr, P_rim[r₂.val]'r₂.isLt,
            P_rim[(r₂.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₂.isLt))),
        q = q_ctr ∨
        ((r₁.val + 1) % M = r₂.val ∧ q ∈ segment ℝ q_ctr (P_rim[r₂.val]'r₂.isLt)) ∨
        ((r₂.val + 1) % M = r₁.val ∧ q ∈ segment ℝ q_ctr (P_rim[r₁.val]'r₁.isLt))) ∧
    ((⋃ r : Fin M,
        segment ℝ (P_rim[r.val]'r.isLt)
          (P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) =
      segment ℝ (p₀.1, mBotZOf (us[us.length - 1]'(by omega)))
        (p₀.1, mBotZOf (us[0]'(by omega))) ∪
      (⋃ S ∈ cut2cwLidSectorsP0 p₀ us Q mBotZOf false, segment ℝ S.2.1 S.2.2)) :=
by
  have s1_lemma : ∀ {n N₂ : ℕ}
      (p₀ : ℝ × ℝ) (sgn_x : ℝ)
      (us : List (Fin N₂)) (Q : List (ℝ × ℝ))
      (mBotZOf : Fin N₂ → ℝ) (pVertZOf : Fin n → ℝ)
      (wChainInt wChainBdry : Fin N₂ → List (Fin n))
      (bChain : List (Fin n))
      (hk3 : 3 ≤ us.length)
      (hQlen : Q.length = us.length)
      (hsgn : sgn_x = 1 ∨ sgn_x = -1)
      (hQ0x : (Q[0]'(by omega)).1 = p₀.1)
      (hQLx : (Q[us.length - 1]'(by omega)).1 = p₀.1)
      (hwB0 : 1 ≤ (wChainBdry (us[0]'(by omega))).length)
      (hwBL : 1 ≤ (wChainBdry (us[us.length - 1]'(by omega))).length)
      (hwInt : ∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
        1 ≤ (wChainInt (us[i.val]'i.isLt)).length)
      (hbLen : 1 ≤ bChain.length)
      (hpVert0 : ∀ hw0 : 0 < bChain.length,
        (0 : ℝ) < sgn_x * (pVertZOf (bChain[0]'hw0) - mBotZOf (us[0]'(by omega))))
      (hpVertStep : ∀ r : ℕ, ∀ hr : r + 1 < bChain.length,
        (0 : ℝ) < sgn_x * (pVertZOf (bChain[r + 1]'hr) - pVertZOf (bChain[r]'(Nat.lt_of_succ_lt hr))))
      (hpVertLast : ∀ hwL : bChain.length - 1 < bChain.length,
        (0 : ℝ) < sgn_x * (mBotZOf (us[us.length - 1]'(by omega)) -
          pVertZOf (bChain[bChain.length - 1]'hwL))),
      ∃ (W : Fin (2 * (us.length - 1) + 1) → ℝ × ℝ)
        (nBlk : Fin (2 * (us.length - 1) + 1) → ℕ)
        (γBlk : (c : Fin (2 * (us.length - 1) + 1)) → Fin (nBlk c + 1) → ℝ),
        (∀ (i : ℕ) (hi : i < us.length),
          W ⟨2 * i, by omega⟩ =
            (((p₀.1 + (Q[i]'(Nat.lt_of_lt_of_eq hi hQlen.symm)).1) / 2), mBotZOf (us[i]'hi))) ∧
        (∀ (i : ℕ) (hi1 : i + 1 < us.length),
          W ⟨2 * i + 1, by omega⟩ =
            (1 / 3 : ℝ) • p₀ +
              (1 / 3 : ℝ) • (Q[i]'(Nat.lt_of_lt_of_eq (Nat.lt_of_succ_lt hi1) hQlen.symm)) +
              (1 / 3 : ℝ) • (Q[i + 1]'(Nat.lt_of_lt_of_eq hi1 hQlen.symm))) ∧
        (∀ c : Fin (2 * (us.length - 1) + 1), 1 ≤ nBlk c) ∧
        (∀ c : Fin (2 * (us.length - 1) + 1), γBlk c 0 = 0) ∧
        (∀ c : Fin (2 * (us.length - 1) + 1), γBlk c (Fin.last (nBlk c)) = 1) ∧
        (∀ c : Fin (2 * (us.length - 1) + 1), StrictMono (γBlk c)) ∧
        cut2cwRimVerts2D p₀ us Q mBotZOf pVertZOf wChainInt wChainBdry bChain false =
          (List.finRange (2 * (us.length - 1) + 1)).flatMap (fun c =>
            (List.finRange (nBlk c)).map (fun j =>
              let g := γBlk c j.castSucc
              (1 - g) • W c +
                g • W ⟨(c.val + 1) % (2 * (us.length - 1) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)) ∧
        (⋃ S ∈ cut2cwLidSectorsP0 p₀ us Q mBotZOf false, segment ℝ S.2.1 S.2.2) =
          (⋃ a : Fin (2 * (us.length - 1)), segment ℝ (W a.castSucc) (W a.succ)) := by
    intro n N₂ p₀ sgn_x us Q mBotZOf pVertZOf wChainInt wChainBdry bChain
      hk3 hQlen hsgn hQ0x hQLx hwB0 hwBL hwInt hbLen hpVert0 hpVertStep hpVertLast
    let k := us.length
    let K₁ := 2 * (us.length - 1)
    let L := K₁ + 1
    let L_b := bChain.length
    let rev := bChain.reverse
    have hrev_len : rev.length = L_b := List.length_reverse

    have hGetDQ : ∀ (idx : ℕ) (hidx : idx < Q.length), Q.getD idx p₀ = Q[idx]'hidx := by
      intro idx hidx
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]

    have hFinRangeVal : ∀ m : ℕ, (List.finRange m).map Fin.val = List.range m := by
      intro m
      exact List.ext_getElem (by simp) (fun i hi1 hi2 => by simp)

    have hFlatMapTwo : ∀ (m : ℕ) (f : ℕ → List (ℝ × ℝ)),
        (List.range (2 * m)).flatMap f =
          (List.range m).flatMap (fun j => f (2 * j) ++ f (2 * j + 1)) := by
      intro m f
      induction m with
      | zero => rfl
      | succ m ih =>
          have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
          rw [h2, List.range_succ, List.range_succ, List.flatMap_append, List.flatMap_append, ih,
            List.range_succ, List.flatMap_append]
          simp [List.append_assoc]

    let W : Fin L → ℝ × ℝ := fun j =>
      if hev : j.val % 2 = 0 then
        have hidx : j.val / 2 < us.length := by have := j.isLt; omega
        (((p₀.1 + (Q[j.val / 2]'(Nat.lt_of_lt_of_eq hidx hQlen.symm)).1) / 2),
         mBotZOf (us[j.val / 2]'hidx))
      else
        have hidx1 : j.val / 2 + 1 < us.length := by have := j.isLt; omega
        have hidx : j.val / 2 < us.length := Nat.lt_of_succ_lt hidx1
        (1 / 3 : ℝ) • p₀ +
          (1 / 3 : ℝ) • (Q[j.val / 2]'(Nat.lt_of_lt_of_eq hidx hQlen.symm)) +
          (1 / 3 : ℝ) • (Q[j.val / 2 + 1]'(Nat.lt_of_lt_of_eq hidx1 hQlen.symm))

    have hWEven : ∀ (i : ℕ) (hi : i < us.length),
        W ⟨2 * i, by omega⟩ =
          (((p₀.1 + (Q[i]'(Nat.lt_of_lt_of_eq hi hQlen.symm)).1) / 2), mBotZOf (us[i]'hi)) := by
      intro i hi
      dsimp only [W]
      have hmod : (2 * i) % 2 = 0 := by omega
      rw [dif_pos hmod]
      have hq : Q[(2 * i) / 2]'(by omega) = Q[i]'(Nat.lt_of_lt_of_eq hi hQlen.symm) := by
        congr 1; omega
      have hu : us[(2 * i) / 2]'(by omega) = us[i]'hi := by
        congr 1; omega
      rw [hq, hu]

    have hWOdd : ∀ (i : ℕ) (hi1 : i + 1 < us.length),
        W ⟨2 * i + 1, by omega⟩ =
          (1 / 3 : ℝ) • p₀ +
            (1 / 3 : ℝ) • (Q[i]'(Nat.lt_of_lt_of_eq (Nat.lt_of_succ_lt hi1) hQlen.symm)) +
            (1 / 3 : ℝ) • (Q[i + 1]'(Nat.lt_of_lt_of_eq hi1 hQlen.symm)) := by
      intro i hi1
      dsimp only [W]
      have hmod : ¬ ((2 * i + 1) % 2 = 0) := by omega
      rw [dif_neg hmod]
      have hq0 : Q[(2 * i + 1) / 2]'(by omega) =
          Q[i]'(Nat.lt_of_lt_of_eq (Nat.lt_of_succ_lt hi1) hQlen.symm) := by
        congr 1; omega
      have hq1 : Q[(2 * i + 1) / 2 + 1]'(by omega) =
          Q[i + 1]'(Nat.lt_of_lt_of_eq hi1 hQlen.symm) := by
        congr 1; omega
      rw [hq0, hq1]

    have hW0 : W 0 = (p₀.1, mBotZOf (us[0]'(by omega))) := by
      have h := hWEven 0 (by omega)
      have hfin : (⟨2 * 0, by omega⟩ : Fin L) = 0 := Fin.ext rfl
      rw [hfin] at h
      rw [h, hQ0x]
      ext <;> dsimp <;> ring

    have hWLast : W (Fin.last K₁) = (p₀.1, mBotZOf (us[us.length - 1]'(by omega))) := by
      have h := hWEven (us.length - 1) (by omega)
      have hfin : (⟨2 * (us.length - 1), by omega⟩ : Fin L) = Fin.last K₁ := Fin.ext rfl
      rw [hfin] at h
      rw [h, hQLx]
      ext <;> dsimp <;> ring

    let ZNat : ℕ → ℝ := fun t =>
      if t = 0 then
        mBotZOf (us[us.length - 1]'(by omega))
      else if hmid : t < 2 * L_b then
        let s := (t - 1) / 2
        have hs : s < rev.length := by rw [hrev_len]; omega
        if hev : (t - 1) % 2 = 0 then
          pVertZOf (rev[s]'hs)
        else
          have hs1 : s + 1 < rev.length := by rw [hrev_len]; omega
          (1 / 2 : ℝ) * pVertZOf (rev[s]'hs) + (1 / 2 : ℝ) * pVertZOf (rev[s + 1]'hs1)
      else
        mBotZOf (us[0]'(by omega)) - sgn_x * ((t - 2 * L_b : ℕ) : ℝ)

    have hZ0 : ZNat 0 = mBotZOf (us[us.length - 1]'(by omega)) := by
      dsimp only [ZNat]; simp

    have hZLast : ZNat (2 * L_b) = mBotZOf (us[0]'(by omega)) := by
      dsimp only [ZNat]
      rw [if_neg (by omega), dif_neg (by omega)]
      simp

    have hZOdd : ∀ (s : ℕ) (hs : s < L_b),
        ZNat (2 * s + 1) = pVertZOf (rev[s]'(by rw [hrev_len]; exact hs)) := by
      intro s hs
      dsimp only [ZNat]
      rw [if_neg (by omega), dif_pos (by omega), dif_pos (by omega)]
      congr 2; omega

    have hZEvenMid : ∀ (s : ℕ) (hs1 : s + 1 < L_b),
        ZNat (2 * s + 2) =
          (1 / 2 : ℝ) * pVertZOf (rev[s]'(by rw [hrev_len]; omega)) +
            (1 / 2 : ℝ) * pVertZOf (rev[s + 1]'(by rw [hrev_len]; exact hs1)) := by
      intro s hs1
      dsimp only [ZNat]
      rw [if_neg (by omega), dif_pos (by omega), dif_neg (by omega)]
      have hget0 : rev[(2 * s + 2 - 1) / 2]'(by rw [hrev_len]; omega) =
          rev[s]'(by rw [hrev_len]; omega) := by congr 1; omega
      have hget1 : rev[(2 * s + 2 - 1) / 2 + 1]'(by rw [hrev_len]; omega) =
          rev[s + 1]'(by rw [hrev_len]; exact hs1) := by congr 1; omega
      rw [hget0, hget1]

    have hZStep : ∀ t : ℕ, t < 2 * L_b → 0 < sgn_x * (ZNat t - ZNat (t + 1)) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        rw [hZ0, show (0 + 1 : ℕ) = 2 * 0 + 1 from rfl, hZOdd 0 (by omega)]
        have hrev0 : rev[0]'(by rw [hrev_len]; omega) = bChain[L_b - 1]'(by omega) := by
          dsimp only [rev]; rw [List.getElem_reverse]; congr 1
        rw [hrev0]; exact hpVertLast (by omega)
      · by_cases htLast : t = 2 * L_b - 1
        · have ht_eq : t = 2 * (L_b - 1) + 1 := by omega
          have ht1_eq : t + 1 = 2 * L_b := by omega
          rw [ht1_eq, ht_eq, hZOdd (L_b - 1) (by omega), hZLast]
          have hrevL : rev[L_b - 1]'(by rw [hrev_len]; omega) = bChain[0]'(by omega) := by
            dsimp only [rev]; rw [List.getElem_reverse]; congr 1; omega
          rw [hrevL]; exact hpVert0 (by omega)
        · let s := (t - 1) / 2
          have hs1 : s + 1 < L_b := by omega
          have hrev_s : rev[s]'(by rw [hrev_len]; omega) =
              bChain[(L_b - 2 - s) + 1]'(by omega) := by
            dsimp only [rev]; rw [List.getElem_reverse]; congr 1; omega
          have hrev_s1 : rev[s + 1]'(by rw [hrev_len]; exact hs1) =
              bChain[L_b - 2 - s]'(by omega) := by
            dsimp only [rev]; rw [List.getElem_reverse]; congr 1; omega
          have hpos_step := hpVertStep (L_b - 2 - s) (by omega)
          by_cases hev : (t - 1) % 2 = 0
          · have ht_eq : t = 2 * s + 1 := by omega
            have ht1_eq : t + 1 = 2 * s + 2 := by omega
            rw [ht1_eq, ht_eq, hZOdd s (by omega), hZEvenMid s hs1, hrev_s, hrev_s1]
            linarith
          · have ht_eq : t = 2 * s + 2 := by omega
            have ht1_eq : t + 1 = 2 * (s + 1) + 1 := by omega
            rw [ht1_eq, ht_eq, hZEvenMid s hs1, hZOdd (s + 1) hs1, hrev_s, hrev_s1]
            linarith

    have hfZMono : StrictMono (fun m : ℕ => -(sgn_x * ZNat m)) := by
      refine strictMono_nat_of_lt_succ (fun m => ?_)
      by_cases hm : m < 2 * L_b
      · linarith [hZStep m hm]
      · have hsgn_sq : sgn_x * sgn_x = 1 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
        dsimp only [ZNat]
        rw [if_neg (by omega), dif_neg hm, if_neg (by omega), dif_neg (by omega)]
        have hsub : m + 1 - 2 * L_b = (m - 2 * L_b) + 1 := by omega
        rw [hsub, Nat.cast_add, Nat.cast_one]
        nlinarith

    have hZStrict : ∀ t₁ t₂ : ℕ, t₁ < t₂ → 0 < sgn_x * (ZNat t₁ - ZNat t₂) := by
      intro t₁ t₂ hlt
      have hf := hfZMono hlt
      dsimp only at hf
      linarith

    have hDZ_pos : 0 < sgn_x * (ZNat 0 - ZNat (2 * L_b)) := hZStrict 0 (2 * L_b) (by omega)
    have hDZ_ne : ZNat 0 - ZNat (2 * L_b) ≠ 0 := by
      intro heq; rw [heq, mul_zero] at hDZ_pos; exact lt_irrefl 0 hDZ_pos

    let nBlk : Fin L → ℕ := fun c =>
      if c.val = 0 then 2 * (wChainBdry (us[0]'(by omega))).length - 1
      else if hmid : c.val ≤ K₁ - 2 then
        (wChainInt (us[(c.val - 1) / 2 + 1]'(by omega))).length
      else if c.val = K₁ - 1 then
        2 * (wChainBdry (us[us.length - 1]'(by omega))).length - 1
      else
        2 * L_b

    have hnBlkPos : ∀ c : Fin L, 1 ≤ nBlk c := by
      intro c
      dsimp only [nBlk]
      split_ifs with hc0 hmid hcK1
      · omega
      · exact hwInt ⟨(c.val - 1) / 2 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      · omega
      · omega

    have hnBlkK1 : ∀ c : Fin L, c.val = K₁ → nBlk c = 2 * L_b := by
      intro c hc
      dsimp only [nBlk]
      split_ifs with h0 hmid hlast <;> omega

    let γBlk : (c : Fin L) → Fin (nBlk c + 1) → ℝ := fun c j =>
      if c.val = K₁ then
        (ZNat 0 - ZNat j.val) / (ZNat 0 - ZNat (2 * L_b))
      else
        (j.val : ℝ) / (nBlk c : ℝ)

    have hγ0 : ∀ c : Fin L, γBlk c 0 = 0 := by
      intro c
      dsimp only [γBlk]
      split_ifs <;> simp

    have hγLast : ∀ c : Fin L, γBlk c (Fin.last (nBlk c)) = 1 := by
      intro c
      have hnpos : (0 : ℝ) < (nBlk c : ℝ) := Nat.cast_pos.mpr (hnBlkPos c)
      dsimp only [γBlk, Fin.val_last]
      split_ifs with hcK
      · rw [hnBlkK1 c hcK]
        exact div_self hDZ_ne
      · exact div_self (ne_of_gt hnpos)

    have hγMono : ∀ c : Fin L, StrictMono (γBlk c) := by
      intro c j₁ j₂ hlt
      have hnpos : (0 : ℝ) < (nBlk c : ℝ) := Nat.cast_pos.mpr (hnBlkPos c)
      dsimp only [γBlk]
      split_ifs with hcK
      · have hnum_pos : 0 < sgn_x * (ZNat j₁.val - ZNat j₂.val) := hZStrict j₁.val j₂.val hlt
        have hsgn_ne : sgn_x ≠ 0 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
        have hdiff :
            (ZNat 0 - ZNat j₂.val) / (ZNat 0 - ZNat (2 * L_b)) -
              (ZNat 0 - ZNat j₁.val) / (ZNat 0 - ZNat (2 * L_b)) =
            (sgn_x * (ZNat j₁.val - ZNat j₂.val)) / (sgn_x * (ZNat 0 - ZNat (2 * L_b))) := by
          field_simp [hDZ_ne, hsgn_ne]; ring
        have hquot_pos :
            0 < (sgn_x * (ZNat j₁.val - ZNat j₂.val)) / (sgn_x * (ZNat 0 - ZNat (2 * L_b))) :=
          div_pos hnum_pos hDZ_pos
        linarith
      · exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hnpos

    let blkFin : Fin L → List (ℝ × ℝ) := fun c =>
      (List.finRange (nBlk c)).map (fun j =>
        let g := γBlk c j.castSucc
        (1 - g) • W c + g • W ⟨(c.val + 1) % L, Nat.mod_lt _ (Nat.succ_pos _)⟩)

    let blkNat : ℕ → List (ℝ × ℝ) := fun m =>
      if hm : m < L then blkFin ⟨m, hm⟩ else []

    have hBlkSubSeg : ∀ (m : ℕ) (hm : m < K₁),
        blkNat m = cut2cwSubSegPts (W ⟨m, by omega⟩) (W ⟨m + 1, by omega⟩) (nBlk ⟨m, by omega⟩) := by
      intro m hm
      have hmL : m < L := by omega
      dsimp only [blkNat]
      rw [dif_pos hmL]
      dsimp only [blkFin, cut2cwSubSegPts]
      congr 1; funext j
      have hm_ne : m ≠ K₁ := by omega
      have hγeq : γBlk ⟨m, hmL⟩ j.castSucc = (j.val : ℝ) / (nBlk ⟨m, hmL⟩ : ℝ) := by
        dsimp only [γBlk, Fin.val_castSucc]
        exact if_neg hm_ne
      have hmod : (m + 1) % L = m + 1 := Nat.mod_eq_of_lt (by omega)
      have hW_nxt : W ⟨(m + 1) % L, Nat.mod_lt _ (Nat.succ_pos _)⟩ = W ⟨m + 1, by omega⟩ := by
        congr 1; ext; exact hmod
      rw [hγeq, hW_nxt]

    have hFlatSplit :
        (List.finRange L).flatMap blkFin =
          blkNat 0 ++
            (List.range (k - 2)).flatMap (fun j => blkNat (2 * j + 1) ++ blkNat (2 * j + 2)) ++
            blkNat (K₁ - 1) ++
            blkNat K₁ := by
      have h1 : (List.finRange L).flatMap blkFin = (List.range L).flatMap blkNat := by
        rw [← hFinRangeVal L, List.flatMap_map]
        congr 1; funext c; dsimp only [blkNat]; rw [dif_pos c.isLt]
      rw [h1]
      have hL_eq : L = ((1 + 2 * (k - 2)) + 1) + 1 := by omega
      have hK1_sub : 1 + 2 * (k - 2) = K₁ - 1 := by omega
      have hK1_eq : (1 + 2 * (k - 2)) + 1 = K₁ := by omega
      rw [hL_eq, List.range_succ, List.flatMap_append, hK1_eq]
      rw [← hK1_eq, List.range_succ, List.flatMap_append, hK1_sub]
      rw [← hK1_sub, List.range_add, List.flatMap_append, List.flatMap_map]
      have hr1 : (List.range 1).flatMap blkNat = blkNat 0 := by simp
      have hr2 : (List.range (2 * (k - 2))).flatMap (fun d => blkNat (1 + d)) =
          (List.range (k - 2)).flatMap (fun j => blkNat (2 * j + 1) ++ blkNat (2 * j + 2)) := by
        rw [hFlatMapTwo (k - 2) (fun d => blkNat (1 + d))]
        congr 1; funext j
        have ha : 1 + 2 * j = 2 * j + 1 := by omega
        have hb : 1 + (2 * j + 1) = 2 * j + 2 := by omega
        rw [ha, hb]
      rw [hr1, hr2]
      simp [List.append_assoc]

    have hRimEq :
        cut2cwRimVerts2D p₀ us Q mBotZOf pVertZOf wChainInt wChainBdry bChain false =
          (List.finRange L).flatMap blkFin := by
      unfold cut2cwRimVerts2D
      simp only [Bool.false_eq_true, ↓reduceIte, dif_pos hk3]
      rw [hFlatSplit]
      have hP1 : cut2cwSubSegPts (((p₀.1 + (Q.getD 0 p₀).1) / 2), mBotZOf (us[0]'(by omega)))
          ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q.getD 0 p₀ + (1 / 3 : ℝ) • Q.getD 1 p₀)
          (2 * (wChainBdry (us[0]'(by omega))).length - 1) = blkNat 0 := by
        rw [hBlkSubSeg 0 (by omega), hGetDQ 0 (by omega), hGetDQ 1 (by omega)]
        have hw0 : W ⟨0, by omega⟩ =
            (((p₀.1 + (Q[0]'(by omega)).1) / 2), mBotZOf (us[0]'(by omega))) := by
          simpa using hWEven 0 (by omega)
        have hw1 : W ⟨0 + 1, by omega⟩ =
            (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • (Q[0]'(by omega)) + (1 / 3 : ℝ) • (Q[1]'(by omega)) := by
          simpa using hWOdd 0 (by omega)
        have hn0 : nBlk ⟨0, by omega⟩ = 2 * (wChainBdry (us[0]'(by omega))).length - 1 := by
          dsimp only [nBlk]; simp
        rw [hw0, hw1, hn0]
      have hP2 :
          (List.finRange (us.length - 2)).flatMap (fun j =>
            let idx := j.val + 1
            let v := us[idx]'(by omega)
            let A := Q.getD (idx - 1) p₀
            let B := Q.getD idx p₀
            let C := Q.getD (idx + 1) p₀
            let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
            let m_B : ℝ × ℝ := (((p₀.1 + B.1) / 2), mBotZOf v)
            let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
            let m := (wChainInt v).length
            cut2cwSubSegPts c_R m_B m ++ cut2cwSubSegPts m_B c_L m) =
          (List.range (k - 2)).flatMap (fun j => blkNat (2 * j + 1) ++ blkNat (2 * j + 2)) := by
        rw [← hFinRangeVal (k - 2), List.flatMap_map]
        congr 1; funext j
        have hj_lt : j.val < k - 2 := j.isLt
        rw [hBlkSubSeg (2 * j.val + 1) (by omega), hBlkSubSeg (2 * j.val + 2) (by omega)]
        have hA : Q.getD (j.val + 1 - 1) p₀ = Q[j.val]'(by omega) := by
          have hsub : j.val + 1 - 1 = j.val := by omega
          rw [hsub]; exact hGetDQ j.val (by omega)
        have hB : Q.getD (j.val + 1) p₀ = Q[j.val + 1]'(by omega) := hGetDQ (j.val + 1) (by omega)
        have hC : Q.getD (j.val + 1 + 1) p₀ = Q[j.val + 2]'(by omega) := hGetDQ (j.val + 2) (by omega)
        have hw_cR : W ⟨2 * j.val + 1, by omega⟩ =
            (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • (Q[j.val]'(by omega)) +
              (1 / 3 : ℝ) • (Q[j.val + 1]'(by omega)) := hWOdd j.val (by omega)
        have hw_mB : W ⟨2 * j.val + 1 + 1, by omega⟩ =
            (((p₀.1 + (Q[j.val + 1]'(by omega)).1) / 2), mBotZOf (us[j.val + 1]'(by omega))) := by
          simpa [Nat.mul_add] using hWEven (j.val + 1) (by omega)
        have hw_mB' : W ⟨2 * j.val + 2, by omega⟩ = W ⟨2 * j.val + 1 + 1, by omega⟩ := rfl
        have hw_cL : W ⟨2 * j.val + 2 + 1, by omega⟩ =
            (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • (Q[j.val + 1]'(by omega)) +
              (1 / 3 : ℝ) • (Q[j.val + 2]'(by omega)) := by
          have hidx_eq : (⟨2 * j.val + 2 + 1, by omega⟩ : Fin L) =
              ⟨2 * (j.val + 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx_eq]; exact hWOdd (j.val + 1) (by omega)
        have hn1 : nBlk ⟨2 * j.val + 1, by omega⟩ = (wChainInt (us[j.val + 1]'(by omega))).length := by
          dsimp only [nBlk]
          rw [if_neg (by omega), dif_pos (by omega)]
          congr 3; omega
        have hn2 : nBlk ⟨2 * j.val + 2, by omega⟩ = (wChainInt (us[j.val + 1]'(by omega))).length := by
          dsimp only [nBlk]
          rw [if_neg (by omega), dif_pos (by omega)]
          congr 3; omega
        dsimp only
        rw [hA, hB, hC, hw_cR, hw_mB', hw_mB, hw_cL, hn1, hn2]
      have hP3a :
          cut2cwSubSegPts
            ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q.getD (us.length - 2) p₀ +
              (1 / 3 : ℝ) • Q.getD (us.length - 1) p₀)
            (((p₀.1 + (Q.getD (us.length - 1) p₀).1) / 2), mBotZOf (us[us.length - 1]'(by omega)))
            (2 * (wChainBdry (us[us.length - 1]'(by omega))).length - 1) =
          blkNat (K₁ - 1) := by
        rw [hBlkSubSeg (K₁ - 1) (by omega), hGetDQ (us.length - 2) (by omega),
          hGetDQ (us.length - 1) (by omega)]
        have hw_cl : W ⟨K₁ - 1, by omega⟩ =
            (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • (Q[us.length - 2]'(by omega)) +
              (1 / 3 : ℝ) • (Q[us.length - 1]'(by omega)) := by
          have hfin : (⟨K₁ - 1, by omega⟩ : Fin L) = ⟨2 * (us.length - 2) + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hq_last : Q[us.length - 2 + 1]'(by omega) = Q[us.length - 1]'(by omega) := by
            congr 1; omega
          rw [hfin, hWOdd (us.length - 2) (by omega), hq_last]
        have hw_ml : W ⟨K₁ - 1 + 1, by omega⟩ =
            (((p₀.1 + (Q[us.length - 1]'(by omega)).1) / 2), mBotZOf (us[us.length - 1]'(by omega))) := by
          have hfin : (⟨K₁ - 1 + 1, by omega⟩ : Fin L) = ⟨2 * (us.length - 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin]; exact hWEven (us.length - 1) (by omega)
        have hnL : nBlk ⟨K₁ - 1, by omega⟩ =
            2 * (wChainBdry (us[us.length - 1]'(by omega))).length - 1 := by
          dsimp only [nBlk]
          split_ifs with h0 hmid hlast <;> omega
        rw [hw_cl, hw_ml, hnL]
      let zPt : ℕ → ℝ × ℝ := fun t => (p₀.1, ZNat t)
      have hBlkK1_zPt : blkNat K₁ = (List.range (2 * L_b)).map zPt := by
        dsimp only [blkNat]
        rw [dif_pos (by omega)]
        dsimp only [blkFin]
        have hnK : nBlk ⟨K₁, by omega⟩ = 2 * L_b := hnBlkK1 ⟨K₁, by omega⟩ rfl
        refine List.ext_getElem (by simp [hnK]) (fun t ht1 ht2 => ?_)
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
        have hfin_c : (⟨K₁, by omega⟩ : Fin L) = Fin.last K₁ := Fin.ext rfl
        have hmod0 : (K₁ + 1) % L = 0 := Nat.mod_self L
        have hfin_nxt : (⟨(K₁ + 1) % L, Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin L) = 0 :=
          Fin.ext hmod0
        have hγ_t : ∀ j' : Fin (nBlk ⟨K₁, by omega⟩),
            γBlk ⟨K₁, by omega⟩ j'.castSucc =
              (ZNat 0 - ZNat j'.val) / (ZNat 0 - ZNat (2 * L_b)) :=
          fun _ => if_pos rfl
        have hWc_eq : W ⟨K₁, by omega⟩ = (p₀.1, ZNat 0) :=
          (congrArg W hfin_c).trans (hWLast.trans (by rw [← hZ0]))
        have hWnxt_eq : W ⟨(K₁ + 1) % L, Nat.mod_lt _ (Nat.succ_pos _)⟩ = (p₀.1, ZNat (2 * L_b)) :=
          (congrArg W hfin_nxt).trans (hW0.trans (by rw [← hZLast]))
        rw [hγ_t]
        simp only [Fin.coe_cast, zPt]
        rw [hWc_eq, hWnxt_eq]
        ext <;> dsimp
        · ring
        · field_simp [hDZ_ne]; ring
      have hP4 :
          [(((p₀.1 + (Q.getD (us.length - 1) p₀).1) / 2), mBotZOf (us[us.length - 1]'(by omega)))] ++
            (List.finRange bChain.reverse.length).flatMap (fun r =>
              let w_r := bChain.reverse[r.val]'r.isLt
              let P_r : ℝ × ℝ := (p₀.1, pVertZOf w_r)
              if hr : r.val + 1 < bChain.reverse.length then
                let P_nxt : ℝ × ℝ := (p₀.1, pVertZOf (bChain.reverse[r.val + 1]'hr))
                [P_r, (1 / 2 : ℝ) • P_r + (1 / 2 : ℝ) • P_nxt]
              else
                [P_r]) =
          blkNat K₁ := by
        rw [hBlkK1_zPt]
        have h2Lb : 2 * L_b = (1 + 2 * (L_b - 1)) + 1 := by omega
        rw [h2Lb, List.range_succ, List.map_append, List.range_add, List.map_append, List.map_map]
        have hz0 : (List.range 1).map zPt =
            [(((p₀.1 + (Q.getD (us.length - 1) p₀).1) / 2), mBotZOf (us[us.length - 1]'(by omega)))] := by
          simp only [List.range_one, List.map_cons, List.map_nil, zPt]
          rw [hZ0, hGetDQ (us.length - 1) (by omega), hQLx]
          congr 2; ring
        let pairFn : ℕ → List (ℝ × ℝ) := fun r =>
          if hr : r < bChain.reverse.length then
            let w_r := bChain.reverse[r]'hr
            let P_r : ℝ × ℝ := (p₀.1, pVertZOf w_r)
            if hr1 : r + 1 < bChain.reverse.length then
              let P_nxt : ℝ × ℝ := (p₀.1, pVertZOf (bChain.reverse[r + 1]'hr1))
              [P_r, (1 / 2 : ℝ) • P_r + (1 / 2 : ℝ) • P_nxt]
            else
              [P_r]
          else []
        have hFlatRev :
            (List.finRange bChain.reverse.length).flatMap (fun r =>
              let w_r := bChain.reverse[r.val]'r.isLt
              let P_r : ℝ × ℝ := (p₀.1, pVertZOf w_r)
              if hr : r.val + 1 < bChain.reverse.length then
                let P_nxt : ℝ × ℝ := (p₀.1, pVertZOf (bChain.reverse[r.val + 1]'hr))
                [P_r, (1 / 2 : ℝ) • P_r + (1 / 2 : ℝ) • P_nxt]
              else
                [P_r]) =
            (List.range (L_b - 1)).flatMap pairFn ++ pairFn (L_b - 1) := by
          have hcongr :
              (List.finRange bChain.reverse.length).flatMap (fun r =>
                let w_r := bChain.reverse[r.val]'r.isLt
                let P_r : ℝ × ℝ := (p₀.1, pVertZOf w_r)
                if hr : r.val + 1 < bChain.reverse.length then
                  let P_nxt : ℝ × ℝ := (p₀.1, pVertZOf (bChain.reverse[r.val + 1]'hr))
                  [P_r, (1 / 2 : ℝ) • P_r + (1 / 2 : ℝ) • P_nxt]
                else
                  [P_r]) =
              (List.finRange bChain.reverse.length).flatMap (fun r => pairFn r.val) := by
            congr 1; funext r; dsimp only [pairFn]; rw [dif_pos r.isLt]
          have hlen_eq : bChain.reverse.length = (L_b - 1) + 1 := by rw [List.length_reverse]; omega
          rw [hcongr, ← List.flatMap_map, hFinRangeVal, hlen_eq, List.range_succ, List.flatMap_append]
          simp
        have hzMid :
            List.map (zPt ∘ (1 + ·)) (List.range (2 * (L_b - 1))) =
              (List.range (L_b - 1)).flatMap pairFn := by
          have hmap_flat : List.map (zPt ∘ (1 + ·)) (List.range (2 * (L_b - 1))) =
              (List.range (2 * (L_b - 1))).flatMap (fun d => [zPt (1 + d)]) := by
            induction (List.range (2 * (L_b - 1))) with
            | nil => rfl
            | cons x xs ih => simp [ih]
          rw [hmap_flat, hFlatMapTwo (L_b - 1) (fun d => [zPt (1 + d)])]
          refine List.flatMap_congr (fun s hs => ?_)
          have hs_lt : s < L_b - 1 := List.mem_range.mp hs
          have hs_rev : s < bChain.reverse.length := by rw [List.length_reverse]; omega
          have hs1_rev : s + 1 < bChain.reverse.length := by rw [List.length_reverse]; omega
          dsimp only [pairFn, zPt]
          rw [dif_pos hs_rev, dif_pos hs1_rev,
            show 1 + 2 * s = 2 * s + 1 by omega,
            show 1 + (2 * s + 1) = 2 * s + 2 by omega,
            hZOdd s (by omega), hZEvenMid s (by omega)]
          simp only [List.singleton_append, List.cons.injEq, and_true]
          refine ⟨rfl, ?_⟩
          ext <;> dsimp <;> ring
        have hzEnd :
            List.map zPt [1 + 2 * (L_b - 1)] = pairFn (L_b - 1) := by
          have hs_rev : L_b - 1 < bChain.reverse.length := by rw [List.length_reverse]; omega
          have hs1_nrev : ¬ ((L_b - 1) + 1 < bChain.reverse.length) := by rw [List.length_reverse]; omega
          dsimp only [List.map, pairFn, zPt]
          rw [dif_pos hs_rev, dif_neg hs1_nrev,
            show 1 + 2 * (L_b - 1) = 2 * (L_b - 1) + 1 by omega,
            hZOdd (L_b - 1) (by omega)]
        rw [hFlatRev, hz0, hzMid, hzEnd]
        simp
      rw [List.append_assoc, ← hP4, ← List.append_assoc, hP1, hP2, hP3a]
      simp [List.append_assoc]

    have hSecMemIff : ∀ S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        S ∈ cut2cwLidSectorsP0 p₀ us Q mBotZOf false ↔
          ∃ a : Fin K₁, S = (p₀, W a.castSucc, W a.succ) := by
      intro S
      unfold cut2cwLidSectorsP0
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨i, _, hmem⟩
        have hcond : i.val + 1 < us.length := by
          by_contra hnot
          have hiff : ¬ (false = true ∨ i.val + 1 < us.length) := by simp [hnot]
          rw [if_neg hiff] at hmem
          exact List.not_mem_nil hmem
        have hiff : false = true ∨ i.val + 1 < us.length := Or.inr hcond
        rw [if_pos hiff] at hmem
        have hmod : (i.val + 1) % us.length = i.val + 1 := Nat.mod_eq_of_lt hcond
        have hB : Q.getD i.val p₀ = Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm) :=
          hGetDQ i.val _
        have hC : Q.getD ((i.val + 1) % us.length) p₀ =
            Q[i.val + 1]'(Nat.lt_of_lt_of_eq hcond hQlen.symm) := by
          simp only [hmod]
          exact hGetDQ (i.val + 1) _
        have hvC : (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            (us[i.val + 1]'hcond) := by congr 1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · refine ⟨⟨2 * i.val, by omega⟩, ?_⟩
          have hcs : (⟨2 * i.val, by omega⟩ : Fin K₁).castSucc = ⟨2 * i.val, by omega⟩ := Fin.ext rfl
          have hsc : (⟨2 * i.val, by omega⟩ : Fin K₁).succ = ⟨2 * i.val + 1, by omega⟩ := Fin.ext rfl
          rw [hcs, hsc, hWEven i.val i.isLt, hWOdd i.val hcond, hB, hC]
        · refine ⟨⟨2 * i.val + 1, by omega⟩, ?_⟩
          have hcs : (⟨2 * i.val + 1, by omega⟩ : Fin K₁).castSucc =
              ⟨2 * i.val + 1, by omega⟩ := Fin.ext rfl
          have hsc : (⟨2 * i.val + 1, by omega⟩ : Fin K₁).succ =
              ⟨2 * (i.val + 1), by omega⟩ := Fin.ext rfl
          rw [hcs, hsc, hWOdd i.val hcond, hWEven (i.val + 1) hcond, hB, hC, hvC]
      · rintro ⟨a, rfl⟩
        let idx := a.val / 2
        have hidx1 : idx + 1 < us.length := by have := a.isLt; omega
        have hidx : idx < us.length := Nat.lt_of_succ_lt hidx1
        refine ⟨⟨idx, hidx⟩, List.mem_finRange _, ?_⟩
        have hiff : false = true ∨ idx + 1 < us.length := Or.inr hidx1
        dsimp only
        rw [if_pos hiff]
        have hmod : (idx + 1) % us.length = idx + 1 := Nat.mod_eq_of_lt hidx1
        have hB : Q.getD idx p₀ = Q[idx]'(Nat.lt_of_lt_of_eq hidx hQlen.symm) := hGetDQ idx _
        have hC : Q.getD ((idx + 1) % us.length) p₀ =
            Q[idx + 1]'(Nat.lt_of_lt_of_eq hidx1 hQlen.symm) := by
          simp only [hmod]; exact hGetDQ (idx + 1) _
        have hvC : (us[(idx + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx))) =
            (us[idx + 1]'hidx1) := by congr 1
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases hev : a.val % 2 = 0
        · left
          have hcs : a.castSucc = ⟨2 * idx, by omega⟩ := Fin.ext (by dsimp; omega)
          have hsc : a.succ = ⟨2 * idx + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hcs, hsc, hWEven idx hidx, hWOdd idx hidx1, hB, hC]
        · right
          have hcs : a.castSucc = ⟨2 * idx + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hsc : a.succ = ⟨2 * (idx + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hcs, hsc, hWOdd idx hidx1, hWEven (idx + 1) hidx1, hB, hC, hvC]

    have hLidSegEq :
        (⋃ S ∈ cut2cwLidSectorsP0 p₀ us Q mBotZOf false, segment ℝ S.2.1 S.2.2) =
          (⋃ a : Fin K₁, segment ℝ (W a.castSucc) (W a.succ)) := by
      ext q
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨S, hS, hq⟩
        obtain ⟨a, rfl⟩ := (hSecMemIff S).mp hS
        exact ⟨a, hq⟩
      · rintro ⟨a, hq⟩
        exact ⟨(p₀, W a.castSucc, W a.succ), (hSecMemIff _).mpr ⟨a, rfl⟩, hq⟩

    exact ⟨W, nBlk, γBlk, hWEven, hWOdd, hnBlkPos, hγ0, hγLast, hγMono, hRimEq, hLidSegEq⟩

  have s2_lemma : ∀ (p₀ q_ctr : ℝ × ℝ) (sgn_x : ℝ) (K₁ : ℕ) (W : Fin (K₁ + 1) → ℝ × ℝ),
      2 ≤ K₁ →
      (sgn_x = 1 ∨ sgn_x = -1) →
      0 < sgn_x * (q_ctr.1 - p₀.1) →
      q_ctr.2 = p₀.2 →
      (W 0).1 = p₀.1 →
      sgn_x * ((W 0).2 - p₀.2) < 0 →
      (W (Fin.last K₁)).1 = p₀.1 →
      0 < sgn_x * ((W (Fin.last K₁)).2 - p₀.2) →
      (∀ j : Fin (K₁ + 1), j.val ≠ 0 → j.val ≠ K₁ → 0 < sgn_x * ((W j).1 - p₀.1)) →
      (∀ a : Fin K₁, 0 < det2D (W a.castSucc - p₀) (W a.succ - p₀)) →
      (∀ a : Fin K₁, 0 < det2D (W a.castSucc - q_ctr) (W a.succ - q_ctr)) →
      (∀ c : Fin (K₁ + 1),
        0 < det2D (W c - q_ctr)
          (W ⟨(c.val + 1) % (K₁ + 1), Nat.mod_lt _ (Nat.succ_pos K₁)⟩ - q_ctr)) ∧
      (∀ c₁ c₂ : Fin (K₁ + 1), c₁ ≠ c₂ →
        ∀ q ∈ triHull2D (q_ctr, W c₁, W ⟨(c₁.val + 1) % (K₁ + 1), Nat.mod_lt _ (Nat.succ_pos K₁)⟩) ∩
              triHull2D (q_ctr, W c₂, W ⟨(c₂.val + 1) % (K₁ + 1), Nat.mod_lt _ (Nat.succ_pos K₁)⟩),
          q = q_ctr ∨
          ((c₁.val + 1) % (K₁ + 1) = c₂.val ∧ q ∈ segment ℝ q_ctr (W c₂)) ∨
          ((c₂.val + 1) % (K₁ + 1) = c₁.val ∧ q ∈ segment ℝ q_ctr (W c₁))) := by
    intro p₀ q_ctr sgn_x K₁ W _hK₁ hsgn hqCtr_x hqCtr_y
      hW0x hW0y hWLx hWLy hWIntx hDetP0 hDetQ
    let L := K₁ + 1
    let nxt : Fin L → Fin L := fun c => ⟨(c.val + 1) % L, Nat.mod_lt _ (Nat.succ_pos K₁)⟩
    have hsgn_sq : sgn_x * sgn_x = 1 := by
      rcases hsgn with h | h <;> rw [h] <;> norm_num

    have hTriBary : ∀ A B C q : ℝ × ℝ,
        q ∈ triHull2D (A, B, C) ↔
          ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
            q = α₀ • A + α₁ • B + α₂ • C := by
      intro A B C q
      let S : Set (ℝ × ℝ) := {p | ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧
        α₀ + α₁ + α₂ = 1 ∧ p = α₀ • A + α₁ • B + α₂ • C}
      have hConv : Convex ℝ S := by
        rintro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, rfl⟩
               y ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum_b, rfl⟩ u v hu hv huv
        refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
          by positivity, by positivity, by positivity,
          by linear_combination u * hsum_a + v * hsum_b + huv, ?_⟩
        ext <;> simp <;> ring
      have hSub1 : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
        rintro x (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      constructor
      · intro hq
        exact convexHull_min hSub1 hConv hq
      · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩
        have hA : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
        have hB : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
        have hC : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
        by_cases h12 : α₁ + α₂ = 0
        · have h1 : α₁ = 0 := by linarith
          have h2 : α₂ = 0 := by linarith
          have h0 : α₀ = 1 := by linarith
          rw [h0, h1, h2]
          simpa using hA
        · have h12_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
          let p : ℝ × ℝ := (α₁ / (α₁ + α₂)) • B + (α₂ / (α₁ + α₂)) • C
          have hp : p ∈ triHull2D (A, B, C) :=
            (convex_convexHull ℝ _) hB hC (by positivity) (by positivity) (by field_simp)
          have hEq : α₀ • A + α₁ • B + α₂ • C = α₀ • A + (α₁ + α₂) • p := by
            dsimp [p]; ext <;> simp <;> field_simp <;> ring
          rw [hEq]
          exact (convex_convexHull ℝ _) hA hp hα₀ (by linarith) (by linarith)

    let ε_u : ℝ := sgn_x * (q_ctr.1 - p₀.1)
    have hε_pos : 0 < ε_u := hqCtr_x
    let φ : ℝ × ℝ → ℝ × ℝ := fun p => (sgn_x * (p.1 - q_ctr.1), sgn_x * (p.2 - q_ctr.2))
    let ψ : ℝ × ℝ → ℝ × ℝ := fun p => (sgn_x * (p.1 - p₀.1), sgn_x * (p.2 - p₀.2))
    let uOf : Fin L → ℝ × ℝ := fun j => φ (W j)
    let wOf : Fin L → ℝ × ℝ := fun j => ψ (W j)
    let y₀ : ℝ := sgn_x * ((W 0).2 - p₀.2)
    let y_end : ℝ := sgn_x * ((W (Fin.last K₁)).2 - p₀.2)
    have hy₀_neg : y₀ < 0 := hW0y
    have hy_end_pos : 0 < y_end := hWLy

    have hDetPhi : ∀ A B : ℝ × ℝ, det2D (φ A) (φ B) = det2D (A - q_ctr) (B - q_ctr) := by
      intro A B
      calc det2D (φ A) (φ B)
          = (sgn_x * sgn_x) * det2D (A - q_ctr) (B - q_ctr) := by dsimp [φ, det2D]; ring
        _ = det2D (A - q_ctr) (B - q_ctr) := by rw [hsgn_sq, one_mul]

    have hDetPsi : ∀ A B : ℝ × ℝ, det2D (ψ A) (ψ B) = det2D (A - p₀) (B - p₀) := by
      intro A B
      calc det2D (ψ A) (ψ B)
          = (sgn_x * sgn_x) * det2D (A - p₀) (B - p₀) := by dsimp [ψ, det2D]; ring
        _ = det2D (A - p₀) (B - p₀) := by rw [hsgn_sq, one_mul]

    have hPhiBary : ∀ (A B : ℝ × ℝ) (α₀ α₁ α₂ : ℝ),
        α₀ + α₁ + α₂ = 1 → φ (α₀ • q_ctr + α₁ • A + α₂ • B) = α₁ • φ A + α₂ • φ B := by
      intro A B α₀ α₁ α₂ hsum
      have hα₀ : α₀ = 1 - α₁ - α₂ := by linarith
      subst hα₀
      ext <;> dsimp [φ] <;> ring

    have hu0_eq : uOf 0 = (-ε_u, y₀) := by
      ext <;> dsimp [uOf, φ, ε_u, y₀]
      · rw [hW0x]; ring
      · rw [hqCtr_y]

    have huLast_eq : uOf (Fin.last K₁) = (-ε_u, y_end) := by
      ext <;> dsimp [uOf, φ, ε_u, y_end]
      · rw [hWLx]; ring
      · rw [hqCtr_y]

    have hu_snd_eq_w : ∀ j : Fin L, (uOf j).2 = (wOf j).2 := by
      intro j; dsimp [uOf, wOf, φ, ψ]; rw [hqCtr_y]

    have hw_fst_nonneg : ∀ j : Fin L, 0 ≤ (wOf j).1 := by
      intro j
      by_cases hj0 : j.val = 0
      · have hfin : j = 0 := Fin.ext hj0
        rw [hfin]; dsimp [wOf, ψ]; rw [hW0x]; ring_nf; exact le_rfl
      · by_cases hjL : j.val = K₁
        · have hfin : j = Fin.last K₁ := Fin.ext hjL
          rw [hfin]; dsimp [wOf, ψ]; rw [hWLx]; ring_nf; exact le_rfl
        · exact le_of_lt (hWIntx j hj0 hjL)

    have hw_l1_pos : ∀ j : Fin L, 0 < (wOf j).1 + |(wOf j).2| := by
      intro j
      by_cases hj0 : j.val = 0
      · have hfin : j = 0 := Fin.ext hj0
        rw [hfin]; dsimp [wOf, ψ]
        have h1 : sgn_x * ((W 0).1 - p₀.1) = 0 := by rw [hW0x]; ring
        have h2 : 0 < |sgn_x * ((W 0).2 - p₀.2)| := abs_pos.mpr (ne_of_lt hy₀_neg)
        linarith
      · by_cases hjL : j.val = K₁
        · have hfin : j = Fin.last K₁ := Fin.ext hjL
          rw [hfin]; dsimp [wOf, ψ]
          have h1 : sgn_x * ((W (Fin.last K₁)).1 - p₀.1) = 0 := by rw [hWLx]; ring
          have h2 : 0 < |sgn_x * ((W (Fin.last K₁)).2 - p₀.2)| := abs_pos.mpr (ne_of_gt hy_end_pos)
          linarith
        · have hx : 0 < (wOf j).1 := hWIntx j hj0 hjL
          linarith [abs_nonneg (wOf j).2]

    have hCoarseDet : ∀ c : Fin L, 0 < det2D (W c - q_ctr) (W (nxt c) - q_ctr) := by
      intro c
      by_cases hc : c.val < K₁
      · let a : Fin K₁ := ⟨c.val, hc⟩
        have hcs : c = a.castSucc := Fin.ext rfl
        have hmod : (c.val + 1) % L = c.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hsc : nxt c = a.succ := Fin.ext hmod
        rw [hsc, hcs]
        exact hDetQ a
      · have hceq : c = Fin.last K₁ := Fin.ext (by dsimp [L] at *; have := c.isLt; omega)
        have hnxt : nxt (Fin.last K₁) = 0 := Fin.ext (Nat.mod_self L)
        rw [hceq, hnxt, ← hDetPhi, show φ (W (Fin.last K₁)) = uOf (Fin.last K₁) from rfl,
          show φ (W 0) = uOf 0 from rfl, huLast_eq, hu0_eq]
        dsimp [det2D]
        nlinarith

    let τPlus : ℝ × ℝ → ℝ := fun w => w.2 / (w.1 + |w.2|)

    have hTauStep : ∀ u v : ℝ × ℝ,
        0 ≤ u.1 → 0 ≤ v.1 → 0 < u.1 + |u.2| → 0 < v.1 + |v.2| → 0 < det2D u v →
        τPlus u < τPlus v := by
      intro u v hu1 hv1 hul1 hvl1 hdet
      have hnot_pn : ¬ (0 < u.2 ∧ v.2 < 0) := by
        rintro ⟨hu2, hv2⟩
        dsimp [det2D] at hdet
        nlinarith
      have hterm_nonneg : 0 ≤ v.2 * |u.2| - u.2 * |v.2| := by
        by_cases hu2 : 0 ≤ u.2
        · by_cases hv2 : 0 ≤ v.2
          · rw [abs_of_nonneg hu2, abs_of_nonneg hv2]; ring_nf; exact le_rfl
          · exfalso
            have hv2_lt : v.2 < 0 := lt_of_not_ge hv2
            by_cases hu0 : u.2 = 0
            · dsimp [det2D] at hdet; rw [hu0] at hdet; nlinarith
            · exact hnot_pn ⟨lt_of_le_of_ne hu2 (Ne.symm hu0), hv2_lt⟩
        · have hu2_lt : u.2 < 0 := lt_of_not_ge hu2
          rw [abs_of_neg hu2_lt]
          by_cases hv2 : 0 ≤ v.2
          · rw [abs_of_nonneg hv2]; nlinarith
          · rw [abs_of_neg (lt_of_not_ge hv2)]; ring_nf; exact le_rfl
      have hdiff : τPlus v - τPlus u =
          (det2D u v + (v.2 * |u.2| - u.2 * |v.2|)) / ((u.1 + |u.2|) * (v.1 + |v.2|)) := by
        dsimp [τPlus, det2D]
        field_simp [ne_of_gt hul1, ne_of_gt hvl1]
        ring
      have hpos : 0 < (det2D u v + (v.2 * |u.2| - u.2 * |v.2|)) / ((u.1 + |u.2|) * (v.1 + |v.2|)) :=
        div_pos (by linarith) (mul_pos hul1 hvl1)
      linarith

    let NegAxis : Set (ℝ × ℝ) := {w | w.1 ≤ 0 ∧ w.2 = 0}

    have hPolyCross : ∀ (u v : ℝ × ℝ) (θ : ℝ),
        (v.2 - u.2) * ((1 - θ) * u.1 + θ * v.1) - (v.1 - u.1) * ((1 - θ) * u.2 + θ * v.2) =
          det2D u v := by
      intro u v θ; dsimp [det2D]; ring

    have hSegAvoidNeg : ∀ a : Fin K₁, ∀ w ∈ segment ℝ (uOf a.castSucc) (uOf a.succ),
        w ∉ NegAxis := by
      intro a w hw ⟨hw1, hw2⟩
      rw [segment_eq_image] at hw
      rcases hw with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      let u := uOf a.castSucc
      let v := uOf a.succ
      have htau_lt : τPlus (wOf a.castSucc) < τPlus (wOf a.succ) := by
        refine hTauStep _ _ (hw_fst_nonneg _) (hw_fst_nonneg _) (hw_l1_pos _) (hw_l1_pos _) ?_
        rw [hDetPsi]
        exact hDetP0 a
      have hdet_uv : 0 < det2D u v := by
        dsimp [u, v, uOf]
        rw [hDetPhi]
        exact hDetQ a
      have hu2_eq : u.2 = (wOf a.castSucc).2 := hu_snd_eq_w a.castSucc
      have hv2_eq : v.2 = (wOf a.succ).2 := hu_snd_eq_w a.succ
      have hy_comb : (1 - θ) * u.2 + θ * v.2 = 0 := by simpa [u, v] using hw2
      have hu2_le : u.2 ≤ 0 := by
        by_contra hpos
        have hu2_gt : 0 < u.2 := lt_of_not_ge hpos
        have htau_u_pos : 0 < τPlus (wOf a.castSucc) :=
          div_pos (hu2_eq ▸ hu2_gt) (hw_l1_pos _)
        have htau_v_pos : 0 < τPlus (wOf a.succ) := lt_trans htau_u_pos htau_lt
        have hv2_gt : 0 < v.2 := by
          rw [hv2_eq]
          by_contra hv_le
          have hle0 : τPlus (wOf a.succ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hv_le) (le_of_lt (hw_l1_pos _))
          linarith
        have hcomb_pos : 0 < (1 - θ) * u.2 + θ * v.2 := by
          rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
          · simpa using hu2_gt
          · exact add_pos_of_nonneg_of_pos
              (mul_nonneg (by linarith) (le_of_lt hu2_gt)) (mul_pos hθ_pos hv2_gt)
        linarith
      have hv2_ge : 0 ≤ v.2 := by
        by_contra hneg
        have hv2_lt : v.2 < 0 := lt_of_not_ge hneg
        have htau_v_neg : τPlus (wOf a.succ) < 0 :=
          div_neg_of_neg_of_pos (hv2_eq ▸ hv2_lt) (hw_l1_pos _)
        have htau_u_neg : τPlus (wOf a.castSucc) < 0 := lt_trans htau_lt htau_v_neg
        have hu2_lt : u.2 < 0 := by
          rw [hu2_eq]
          by_contra hu_ge
          have hge0 : 0 ≤ τPlus (wOf a.castSucc) :=
            div_nonneg (le_of_not_gt hu_ge) (le_of_lt (hw_l1_pos _))
          linarith
        have hcomb_neg : (1 - θ) * u.2 + θ * v.2 < 0 := by
          rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
          · simpa using hu2_lt
          · exact add_neg_of_nonpos_of_neg
              (mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hu2_lt))
              (mul_neg_of_pos_of_neg hθ_pos hv2_lt)
        linarith
      have hvu2_pos : 0 < v.2 - u.2 := by
        by_contra hle
        have hu0 : u.2 = 0 := by linarith
        have hv0 : v.2 = 0 := by linarith
        dsimp [det2D] at hdet_uv
        rw [hu0, hv0] at hdet_uv
        linarith
      have hcross := hPolyCross u v θ
      rw [hy_comb] at hcross
      have hx_le : (1 - θ) * u.1 + θ * v.1 ≤ 0 := by simpa [u, v] using hw1
      nlinarith

    let θ₁ : ℝ × ℝ → ℝ := fun w =>
      if 0 < w.2 then 1 - w.1 / (|w.1| + w.2)
      else if w.2 = 0 then 0
      else -1 + w.1 / (|w.1| - w.2)

    have hThetaScale : ∀ (lam : ℝ) (w : ℝ × ℝ), 0 < lam → θ₁ (lam • w) = θ₁ w := by
      intro lam w hlam
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam
      dsimp only [θ₁, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      by_cases hw_pos : 0 < w.2
      · have hmul_pos : 0 < lam * w.2 := mul_pos hlam hw_pos
        rw [if_pos hmul_pos, if_pos hw_pos, abs_mul, abs_of_pos hlam]
        have hden : |w.1| + w.2 ≠ 0 := ne_of_gt (by linarith [abs_nonneg w.1])
        field_simp [hlam_ne, hden]
      · rw [if_neg (fun h => hw_pos ((mul_pos_iff_of_pos_left hlam).mp h)), if_neg hw_pos]
        by_cases hw_zero : w.2 = 0
        · simp [hw_zero]
        · have hmul_ne : lam * w.2 ≠ 0 := mul_ne_zero hlam_ne hw_zero
          rw [if_neg hmul_ne, if_neg hw_zero, abs_mul, abs_of_pos hlam]
          have hw_neg : w.2 < 0 := lt_of_le_of_ne (le_of_not_gt hw_pos) hw_zero
          have hden : |w.1| - w.2 ≠ 0 := ne_of_gt (by linarith [abs_nonneg w.1])
          field_simp [hlam_ne, hden]

    have hThetaPos : ∀ w : ℝ × ℝ, 0 < w.2 → 0 < θ₁ w := by
      intro w hw
      dsimp only [θ₁]
      rw [if_pos hw]
      have hden : 0 < |w.1| + w.2 := by linarith [abs_nonneg w.1]
      have hlt : w.1 / (|w.1| + w.2) < 1 := (div_lt_one hden).mpr (by linarith [le_abs_self w.1])
      linarith

    have hThetaNeg : ∀ w : ℝ × ℝ, w.2 < 0 → θ₁ w < 0 := by
      intro w hw
      dsimp only [θ₁]
      rw [if_neg (not_lt.mpr (le_of_lt hw)), if_neg (ne_of_lt hw)]
      have hden : 0 < |w.1| - w.2 := by linarith [abs_nonneg w.1]
      have hlt : w.1 / (|w.1| - w.2) < 1 := (div_lt_one hden).mpr (by linarith [le_abs_self w.1])
      linarith

    let fRat : ℝ → ℝ := fun s => s / (|s| + 1)
    have hfRatMono : ∀ s₁ s₂ : ℝ, s₁ < s₂ → fRat s₁ < fRat s₂ := by
      intro s₁ s₂ hlt
      have hd1 : 0 < |s₁| + 1 := by linarith [abs_nonneg s₁]
      have hd2 : 0 < |s₂| + 1 := by linarith [abs_nonneg s₂]
      have hterm : 0 ≤ s₂ * |s₁| - s₁ * |s₂| := by
        by_cases h1 : 0 ≤ s₁
        · have h2 : 0 ≤ s₂ := le_of_lt (lt_of_le_of_lt h1 hlt)
          rw [abs_of_nonneg h1, abs_of_nonneg h2]; ring_nf; exact le_rfl
        · rw [abs_of_neg (lt_of_not_ge h1)]
          by_cases h2 : 0 ≤ s₂
          · rw [abs_of_nonneg h2]; nlinarith
          · rw [abs_of_neg (lt_of_not_ge h2)]; ring_nf; exact le_rfl
      have hdiff : fRat s₂ - fRat s₁ =
          ((s₂ - s₁) + (s₂ * |s₁| - s₁ * |s₂|)) / ((|s₁| + 1) * (|s₂| + 1)) := by
        dsimp [fRat]
        field_simp [ne_of_gt hd1, ne_of_gt hd2]
        ring
      have hpos : 0 < ((s₂ - s₁) + (s₂ * |s₁| - s₁ * |s₂|)) / ((|s₁| + 1) * (|s₂| + 1)) :=
        div_pos (by linarith) (mul_pos hd1 hd2)
      linarith

    have hThetaSegMono : ∀ u v : ℝ × ℝ,
        0 < det2D u v → (∀ w ∈ segment ℝ u v, w ∉ NegAxis) → θ₁ u < θ₁ v := by
      intro u v hdet havoid
      have hnot_bad : ¬ (v.2 ≤ 0 ∧ 0 ≤ u.2) := by
        rintro ⟨hv2, hu2⟩
        by_cases huv0 : u.2 - v.2 = 0
        · have hu0 : u.2 = 0 := by linarith
          have hv0 : v.2 = 0 := by linarith
          dsimp [det2D] at hdet; rw [hu0, hv0] at hdet; linarith
        · have huv_pos : 0 < u.2 - v.2 := lt_of_le_of_ne (by linarith) (Ne.symm huv0)
          let θ : ℝ := u.2 / (u.2 - v.2)
          have hθ0 : 0 ≤ θ := div_nonneg hu2 (le_of_lt huv_pos)
          have hθ1 : θ ≤ 1 := (div_le_one huv_pos).mpr (by linarith)
          let z : ℝ × ℝ := (1 - θ) • u + θ • v
          have hz_seg : z ∈ segment ℝ u v := by
            rw [segment_eq_image]
            exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
          have hz2 : z.2 = 0 := by
            dsimp [z, θ]; field_simp [ne_of_gt huv_pos]; ring
          have hcross := hPolyCross u v θ
          change (v.2 - u.2) * z.1 - (v.1 - u.1) * z.2 = det2D u v at hcross
          rw [hz2] at hcross
          have hz1 : z.1 ≤ 0 := by nlinarith
          exact havoid z hz_seg ⟨hz1, hz2⟩
      by_cases hu_pos : 0 < u.2
      · have hv_pos : 0 < v.2 := by
          by_contra hv_le
          exact hnot_bad ⟨le_of_not_gt hv_le, le_of_lt hu_pos⟩
        have hsv_lt : v.1 / v.2 < u.1 / u.2 := by
          have hdiff : u.1 / u.2 - v.1 / v.2 = det2D u v / (u.2 * v.2) := by
            dsimp [det2D]; field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos]
          have hpos : 0 < det2D u v / (u.2 * v.2) := div_pos hdet (mul_pos hu_pos hv_pos)
          linarith
        have hf_lt : fRat (v.1 / v.2) < fRat (u.1 / u.2) := hfRatMono _ _ hsv_lt
        have hrew : ∀ w : ℝ × ℝ, 0 < w.2 → θ₁ w = 1 - fRat (w.1 / w.2) := by
          intro w hw
          dsimp only [θ₁, fRat]
          rw [if_pos hw, abs_div, abs_of_pos hw]
          have hw_ne : w.2 ≠ 0 := ne_of_gt hw
          have hd1 : |w.1| + w.2 ≠ 0 := ne_of_gt (by linarith [abs_nonneg w.1])
          field_simp [hw_ne, hd1]
        rw [hrew u hu_pos, hrew v hv_pos]
        linarith
      · by_cases hu_zero : u.2 = 0
        · have hv_pos : 0 < v.2 := by
            by_contra hv_le
            exact hnot_bad ⟨le_of_not_gt hv_le, le_of_eq hu_zero.symm⟩
          have htu : θ₁ u = 0 := by dsimp [θ₁]; simp [hu_zero]
          rw [htu]
          exact hThetaPos v hv_pos
        · have hu_neg : u.2 < 0 := lt_of_le_of_ne (le_of_not_gt hu_pos) hu_zero
          by_cases hv_nonneg : 0 ≤ v.2
          · have htu_neg : θ₁ u < 0 := hThetaNeg u hu_neg
            have htv_nonneg : 0 ≤ θ₁ v := by
              by_cases hv0 : v.2 = 0
              · dsimp [θ₁]; simp [hv0]
              · exact le_of_lt (hThetaPos v (lt_of_le_of_ne hv_nonneg (Ne.symm hv0)))
            linarith
          · have hv_neg : v.2 < 0 := lt_of_not_ge hv_nonneg
            have hnu_pos : 0 < -u.2 := by linarith
            have hnv_pos : 0 < -v.2 := by linarith
            have hu_ne : u.2 ≠ 0 := ne_of_lt hu_neg
            have hv_ne : v.2 ≠ 0 := ne_of_lt hv_neg
            have htu_lt : u.1 / (-u.2) < v.1 / (-v.2) := by
              have hdiff : v.1 / (-v.2) - u.1 / (-u.2) = det2D u v / ((-u.2) * (-v.2)) := by
                dsimp [det2D]; field_simp [hu_ne, hv_ne]; ring
              have hpos : 0 < det2D u v / ((-u.2) * (-v.2)) := div_pos hdet (mul_pos hnu_pos hnv_pos)
              linarith
            have hf_lt : fRat (u.1 / (-u.2)) < fRat (v.1 / (-v.2)) := hfRatMono _ _ htu_lt
            have hrew : ∀ w : ℝ × ℝ, w.2 < 0 → θ₁ w = -1 + fRat (w.1 / (-w.2)) := by
              intro w hw
              have hnw_pos : 0 < -w.2 := by linarith
              have hw_ne : w.2 ≠ 0 := ne_of_lt hw
              dsimp only [θ₁, fRat]
              rw [if_neg (not_lt.mpr (le_of_lt hw)), if_neg hw_ne,
                abs_div, abs_of_pos hnw_pos]
              have hd1 : |w.1| - w.2 ≠ 0 := ne_of_gt (by linarith [abs_nonneg w.1])
              have hd2 : |w.1| / (-w.2) + 1 ≠ 0 := ne_of_gt (by positivity)
              have hfrac : w.1 / (|w.1| - w.2) = (w.1 / (-w.2)) / (|w.1| / (-w.2) + 1) := by
                rw [eq_div_iff hd2]
                field_simp [hw_ne, hd1]
                ring
              rw [hfrac]
            rw [hrew u hu_neg, hrew v hv_neg]
            linarith

    let fThetaNat : ℕ → ℝ := fun m =>
      if hm : m < L then θ₁ (uOf ⟨m, hm⟩)
      else θ₁ (uOf (Fin.last K₁)) + ((m - K₁ : ℕ) : ℝ)

    have hfThetaMono : StrictMono fThetaNat := by
      refine strictMono_nat_of_lt_succ (fun m => ?_)
      dsimp only [fThetaNat]
      by_cases hm1 : m + 1 < L
      · have hm0 : m < L := Nat.lt_of_succ_lt hm1
        rw [dif_pos hm0, dif_pos hm1]
        let a : Fin K₁ := ⟨m, by omega⟩
        have hdet_a : 0 < det2D (uOf a.castSucc) (uOf a.succ) := by
          dsimp [uOf]; rw [hDetPhi]; exact hDetQ a
        exact hThetaSegMono _ _ hdet_a (hSegAvoidNeg a)
      · by_cases hm0 : m < L
        · have hmeq : m = K₁ := by omega
          rw [dif_pos hm0, dif_neg hm1]
          have hfin : (⟨m, hm0⟩ : Fin L) = Fin.last K₁ := Fin.ext hmeq
          rw [hfin]
          have hsub : m + 1 - K₁ = 1 := by omega
          rw [hsub]; norm_num
        · rw [dif_neg hm0, dif_neg hm1]
          have hsub : m + 1 - K₁ = (m - K₁) + 1 := by omega
          rw [hsub, Nat.cast_add, Nat.cast_one]; linarith

    have hThetaUMono : StrictMono (fun j : Fin L => θ₁ (uOf j)) := by
      intro j₁ j₂ hlt
      have hf := hfThetaMono hlt
      dsimp only [fThetaNat] at hf
      rw [dif_pos j₁.isLt, dif_pos j₂.isLt] at hf
      exact hf

    have hConeBound : ∀ (a : Fin K₁) (q : ℝ × ℝ),
        q ∈ triHull2D (q_ctr, W a.castSucc, W a.succ) → q ≠ q_ctr →
        φ q ∉ NegAxis ∧
        θ₁ (uOf a.castSucc) ≤ θ₁ (φ q) ∧
        θ₁ (φ q) ≤ θ₁ (uOf a.succ) ∧
        (θ₁ (φ q) = θ₁ (uOf a.castSucc) → q ∈ segment ℝ q_ctr (W a.castSucc)) ∧
        (θ₁ (φ q) = θ₁ (uOf a.succ) → q ∈ segment ℝ q_ctr (W a.succ)) := by
      intro a q hq hq_ne
      obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, hq_eq⟩ := (hTriBary _ _ _ q).mp hq
      have hlam_pos : 0 < α₁ + α₂ := by
        by_contra hle
        have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        rw [h0, h1, h2] at hq_eq
        exact hq_ne (by simpa using hq_eq)
      let θ : ℝ := α₂ / (α₁ + α₂)
      have hθ0 : 0 ≤ θ := div_nonneg hα₂ (le_of_lt hlam_pos)
      have hθ1 : θ ≤ 1 := (div_le_one hlam_pos).mpr (by linarith)
      have h1mθ : 1 - θ = α₁ / (α₁ + α₂) := by
        dsimp [θ]; field_simp [ne_of_gt hlam_pos]; ring
      let p : ℝ × ℝ := (1 - θ) • uOf a.castSucc + θ • uOf a.succ
      have hp_seg : p ∈ segment ℝ (uOf a.castSucc) (uOf a.succ) := by
        rw [segment_eq_image]
        exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have hp_not_neg : p ∉ NegAxis := hSegAvoidNeg a p hp_seg
      have hphi_q : φ q = (α₁ + α₂) • p := by
        rw [hq_eq, hPhiBary _ _ α₀ α₁ α₂ hsum]
        dsimp [p, uOf]
        rw [h1mθ]
        dsimp [θ]
        ext <;> simp <;> field_simp [ne_of_gt hlam_pos]
      have hphi_not_neg : φ q ∉ NegAxis := by
        rw [hphi_q]
        rintro ⟨hx, hy⟩
        dsimp at hx hy
        exact hp_not_neg ⟨by nlinarith, (mul_eq_zero.mp hy).resolve_left (ne_of_gt hlam_pos)⟩
      have htheta_eq : θ₁ (φ q) = θ₁ p := by
        rw [hphi_q, hThetaScale (α₁ + α₂) p hlam_pos]
      have hdet_uv : 0 < det2D (uOf a.castSucc) (uOf a.succ) := by
        dsimp [uOf]; rw [hDetPhi]; exact hDetQ a
      have hLeftStrict : 0 < α₂ → θ₁ (uOf a.castSucc) < θ₁ p := by
        intro hα₂_pos
        have hθ_pos : 0 < θ := div_pos hα₂_pos hlam_pos
        have hdet_up : 0 < det2D (uOf a.castSucc) p := by
          have hid : det2D (uOf a.castSucc) p = θ * det2D (uOf a.castSucc) (uOf a.succ) := by
            dsimp [p, det2D]; ring
          rw [hid]; exact mul_pos hθ_pos hdet_uv
        have hsub : segment ℝ (uOf a.castSucc) p ⊆ segment ℝ (uOf a.castSucc) (uOf a.succ) :=
          (convex_segment (uOf a.castSucc) (uOf a.succ)).segment_subset
            (left_mem_segment _ _ _) hp_seg
        exact hThetaSegMono _ _ hdet_up (fun w hw => hSegAvoidNeg a w (hsub hw))
      have hRightStrict : 0 < α₁ → θ₁ p < θ₁ (uOf a.succ) := by
        intro hα₁_pos
        have h1mθ_pos : 0 < 1 - θ := by rw [h1mθ]; exact div_pos hα₁_pos hlam_pos
        have hdet_pv : 0 < det2D p (uOf a.succ) := by
          have hid : det2D p (uOf a.succ) = (1 - θ) * det2D (uOf a.castSucc) (uOf a.succ) := by
            dsimp [p, det2D]; ring
          rw [hid]; exact mul_pos h1mθ_pos hdet_uv
        have hsub : segment ℝ p (uOf a.succ) ⊆ segment ℝ (uOf a.castSucc) (uOf a.succ) :=
          (convex_segment (uOf a.castSucc) (uOf a.succ)).segment_subset
            hp_seg (right_mem_segment _ _ _)
        exact hThetaSegMono _ _ hdet_pv (fun w hw => hSegAvoidNeg a w (hsub hw))
      have hLo : θ₁ (uOf a.castSucc) ≤ θ₁ p := by
        rcases eq_or_lt_of_le hα₂ with h0 | hpos
        · have hθz : θ = 0 := by dsimp [θ]; rw [← h0, zero_div]
          have hpeq : p = uOf a.castSucc := by dsimp [p]; rw [hθz]; simp
          rw [hpeq]
        · exact le_of_lt (hLeftStrict hpos)
      have hHi : θ₁ p ≤ θ₁ (uOf a.succ) := by
        rcases eq_or_lt_of_le hα₁ with h0 | hpos
        · have hα₂_ne : α₂ ≠ 0 := by linarith
          have hθ1' : θ = 1 := by
            dsimp [θ]; rw [← h0, zero_add]; exact div_self hα₂_ne
          have hpeq : p = uOf a.succ := by dsimp [p]; rw [hθ1']; simp
          rw [hpeq]
        · exact le_of_lt (hRightStrict hpos)
      refine ⟨hphi_not_neg, htheta_eq ▸ hLo, htheta_eq ▸ hHi, ?_, ?_⟩
      · intro heq
        rw [htheta_eq] at heq
        have hα₂_zero : α₂ = 0 := by
          rcases eq_or_lt_of_le hα₂ with h0 | hpos
          · exact h0.symm
          · linarith [hLeftStrict hpos]
        rw [segment_eq_image]
        refine ⟨α₁, ⟨hα₁, by linarith⟩, ?_⟩
        dsimp only
        have hα₀_eq : 1 - α₁ = α₀ := by linarith
        rw [hα₀_eq, hq_eq, hα₂_zero]; simp
      · intro heq
        rw [htheta_eq] at heq
        have hα₁_zero : α₁ = 0 := by
          rcases eq_or_lt_of_le hα₁ with h0 | hpos
          · exact h0.symm
          · linarith [hRightStrict hpos]
        rw [segment_eq_image]
        refine ⟨α₂, ⟨hα₂, by linarith⟩, ?_⟩
        dsimp only
        have hα₀_eq : 1 - α₂ = α₀ := by linarith
        rw [hα₀_eq, hq_eq, hα₁_zero]; simp

    have hOrderedInter : ∀ c₁ c₂ : Fin L, c₁.val < c₂.val →
        ∀ q ∈ triHull2D (q_ctr, W c₁, W (nxt c₁)) ∩ triHull2D (q_ctr, W c₂, W (nxt c₂)),
          q ≠ q_ctr →
          ((c₁.val + 1) % L = c₂.val ∧ q ∈ segment ℝ q_ctr (W c₂)) ∨
          ((c₂.val + 1) % L = c₁.val ∧ q ∈ segment ℝ q_ctr (W c₁)) := by
      intro c₁ c₂ hlt q ⟨hq₁, hq₂⟩ hq_ne
      have hc₁_lt : c₁.val < K₁ := by have := c₂.isLt; omega
      let a₁ : Fin K₁ := ⟨c₁.val, hc₁_lt⟩
      have hc₁_cs : c₁ = a₁.castSucc := Fin.ext rfl
      have hc₁_sc : nxt c₁ = a₁.succ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hc₁_sc, hc₁_cs] at hq₁
      obtain ⟨hphi_not_neg, hθ_lo₁, hθ_hi₁, hEqLo₁, hEqHi₁⟩ := hConeBound a₁ q hq₁ hq_ne
      by_cases hc₂_lt : c₂.val < K₁
      · let a₂ : Fin K₁ := ⟨c₂.val, hc₂_lt⟩
        have hc₂_cs : c₂ = a₂.castSucc := Fin.ext rfl
        have hc₂_sc : nxt c₂ = a₂.succ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hc₂_sc, hc₂_cs] at hq₂
        obtain ⟨_, hθ_lo₂, _, hEqLo₂, _⟩ := hConeBound a₂ q hq₂ hq_ne
        have hle_idx : a₁.succ ≤ a₂.castSucc := show c₁.val + 1 ≤ c₂.val by omega
        have hmono_le : θ₁ (uOf a₁.succ) ≤ θ₁ (uOf a₂.castSucc) := hThetaUMono.monotone hle_idx
        have heq_u : θ₁ (uOf a₁.succ) = θ₁ (uOf a₂.castSucc) := by linarith
        have hfin_eq : a₁.succ = a₂.castSucc := hThetaUMono.injective heq_u
        have hval_eq : c₁.val + 1 = c₂.val := congrArg Fin.val hfin_eq
        have hmod_eq : (c₁.val + 1) % L = c₂.val := by
          rw [Nat.mod_eq_of_lt (by omega)]; exact hval_eq
        have hq_seg : q ∈ segment ℝ q_ctr (W c₂) := by
          rw [hc₂_cs]
          exact hEqLo₂ (by linarith)
        exact Or.inl ⟨hmod_eq, hq_seg⟩
      · have hc₂_eq : c₂ = Fin.last K₁ := Fin.ext (by dsimp [L] at *; have := c₂.isLt; omega)
        have hnxt_last : nxt (Fin.last K₁) = 0 := Fin.ext (Nat.mod_self L)
        rw [hc₂_eq, hnxt_last] at hq₂
        obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hsum_b, hq_b⟩ := (hTriBary _ _ _ q).mp hq₂
        have hμ_pos : 0 < β₁ + β₂ := by
          by_contra hle
          have h1 : β₁ = 0 := by linarith
          have h2 : β₂ = 0 := by linarith
          have h0 : β₀ = 1 := by linarith
          rw [h0, h1, h2] at hq_b
          exact hq_ne (by simpa using hq_b)
        let z : ℝ := (β₁ * y_end + β₂ * y₀) / (β₁ + β₂)
        have hphi_vert : φ q = (β₁ + β₂) • (-ε_u, z) := by
          rw [hq_b, hPhiBary _ _ β₀ β₁ β₂ hsum_b,
            show φ (W (Fin.last K₁)) = uOf (Fin.last K₁) from rfl,
            show φ (W 0) = uOf 0 from rfl, huLast_eq, hu0_eq]
          dsimp [z]
          ext <;> simp <;> field_simp [ne_of_gt hμ_pos] <;> ring
        have hz_lo : y₀ ≤ z := by
          have hdiff : z - y₀ = β₁ * (y_end - y₀) / (β₁ + β₂) := by
            dsimp [z]; field_simp [ne_of_gt hμ_pos]; ring
          have hnn : 0 ≤ β₁ * (y_end - y₀) / (β₁ + β₂) :=
            div_nonneg (mul_nonneg hβ₁ (by linarith)) (le_of_lt hμ_pos)
          linarith
        have hz_hi : z ≤ y_end := by
          have hdiff : y_end - z = β₂ * (y_end - y₀) / (β₁ + β₂) := by
            dsimp [z]; field_simp [ne_of_gt hμ_pos]; ring
          have hnn : 0 ≤ β₂ * (y_end - y₀) / (β₁ + β₂) :=
            div_nonneg (mul_nonneg hβ₂ (by linarith)) (le_of_lt hμ_pos)
          linarith
        have hz_ne : z ≠ 0 := by
          intro hz0
          apply hphi_not_neg
          rw [hphi_vert, hz0]
          exact ⟨by dsimp; nlinarith, by simp⟩
        have htheta_vert : θ₁ (φ q) = θ₁ (-ε_u, z) := by
          rw [hphi_vert, hThetaScale (β₁ + β₂) (-ε_u, z) hμ_pos]
        rcases lt_or_gt_of_ne hz_ne with hz_neg | hz_pos
        · have hθ_z : θ₁ (-ε_u, z) = -1 - ε_u / (ε_u - z) := by
            dsimp only [θ₁]
            rw [if_neg (not_lt.mpr (le_of_lt hz_neg)), if_neg (ne_of_lt hz_neg),
              abs_neg, abs_of_pos hε_pos]
            ring
          have hθ_u0 : θ₁ (uOf 0) = -1 - ε_u / (ε_u - y₀) := by
            rw [hu0_eq]
            dsimp only [θ₁]
            rw [if_neg (not_lt.mpr (le_of_lt hy₀_neg)), if_neg (ne_of_lt hy₀_neg),
              abs_neg, abs_of_pos hε_pos]
            ring
          have hden_z : 0 < ε_u - z := by linarith
          have hden_y0 : 0 < ε_u - y₀ := by linarith
          have hdiff_u0 : θ₁ (uOf 0) - θ₁ (-ε_u, z) =
              ε_u * (z - y₀) / ((ε_u - y₀) * (ε_u - z)) := by
            rw [hθ_u0, hθ_z]
            field_simp [ne_of_gt hden_y0, ne_of_gt hden_z]
            ring
          have hθ_le_u0 : θ₁ (-ε_u, z) ≤ θ₁ (uOf 0) := by
            have hnn : 0 ≤ ε_u * (z - y₀) / ((ε_u - y₀) * (ε_u - z)) :=
              div_nonneg (mul_nonneg (le_of_lt hε_pos) (by linarith)) (mul_nonneg (le_of_lt hden_y0) (le_of_lt hden_z))
            linarith
          have hu0_le_cs : θ₁ (uOf 0) ≤ θ₁ (uOf a₁.castSucc) :=
            hThetaUMono.monotone (Fin.zero_le _)
          rw [htheta_vert] at hθ_lo₁
          have heq_u0 : θ₁ (uOf 0) = θ₁ (uOf a₁.castSucc) := by linarith
          have hcs_eq0 : a₁.castSucc = 0 := (hThetaUMono.injective heq_u0).symm
          have hc₁_val0 : c₁.val = 0 := congrArg Fin.val hcs_eq0
          have hmod_c2 : (c₂.val + 1) % L = c₁.val := by
            rw [hc₂_eq, Fin.val_last, hc₁_val0]
            exact Nat.mod_self L
          have hz_eq_y0 : z = y₀ := by
            have hdiff0 : ε_u * (z - y₀) / ((ε_u - y₀) * (ε_u - z)) = 0 := by linarith
            have hnum0 : ε_u * (z - y₀) = 0 :=
              (div_eq_zero_iff.mp hdiff0).resolve_right (ne_of_gt (mul_pos hden_y0 hden_z))
            have hzy0 : z - y₀ = 0 := (mul_eq_zero.mp hnum0).resolve_left (ne_of_gt hε_pos)
            linarith
          have hβ₁_zero : β₁ = 0 := by
            have hdiff : z - y₀ = β₁ * (y_end - y₀) / (β₁ + β₂) := by
              dsimp [z]; field_simp [ne_of_gt hμ_pos]; ring
            rw [hz_eq_y0, sub_self] at hdiff
            have hnum0 : β₁ * (y_end - y₀) = 0 :=
              (div_eq_zero_iff.mp hdiff.symm).resolve_right (ne_of_gt hμ_pos)
            exact (mul_eq_zero.mp hnum0).resolve_right (by linarith)
          have hq_seg0 : q ∈ segment ℝ q_ctr (W c₁) := by
            have hc₁_fin0 : c₁ = 0 := Fin.ext hc₁_val0
            rw [hc₁_fin0, segment_eq_image]
            refine ⟨β₂, ⟨hβ₂, by linarith⟩, ?_⟩
            dsimp only
            have hβ₀_eq : 1 - β₂ = β₀ := by linarith
            rw [hβ₀_eq, hq_b, hβ₁_zero]; simp
          exact Or.inr ⟨hmod_c2, hq_seg0⟩
        · have hθ_z : θ₁ (-ε_u, z) = 1 + ε_u / (ε_u + z) := by
            dsimp only [θ₁]
            rw [if_pos hz_pos, abs_neg, abs_of_pos hε_pos]
            ring
          have hθ_uL : θ₁ (uOf (Fin.last K₁)) = 1 + ε_u / (ε_u + y_end) := by
            rw [huLast_eq]
            dsimp only [θ₁]
            rw [if_pos hy_end_pos, abs_neg, abs_of_pos hε_pos]
            ring
          have hden_z : 0 < ε_u + z := by linarith
          have hden_ye : 0 < ε_u + y_end := by linarith
          have hdiff_uL : θ₁ (-ε_u, z) - θ₁ (uOf (Fin.last K₁)) =
              ε_u * (y_end - z) / ((ε_u + z) * (ε_u + y_end)) := by
            rw [hθ_z, hθ_uL]
            field_simp [ne_of_gt hden_z, ne_of_gt hden_ye]
            ring
          have huL_le_z : θ₁ (uOf (Fin.last K₁)) ≤ θ₁ (-ε_u, z) := by
            have hnn : 0 ≤ ε_u * (y_end - z) / ((ε_u + z) * (ε_u + y_end)) :=
              div_nonneg (mul_nonneg (le_of_lt hε_pos) (by linarith)) (mul_nonneg (le_of_lt hden_z) (le_of_lt hden_ye))
            linarith
          have hsc_le_uL : θ₁ (uOf a₁.succ) ≤ θ₁ (uOf (Fin.last K₁)) :=
            hThetaUMono.monotone (Fin.le_last _)
          rw [htheta_vert] at hθ_hi₁
          have heq_uL : θ₁ (uOf a₁.succ) = θ₁ (uOf (Fin.last K₁)) := by linarith
          have hsc_eqL : a₁.succ = Fin.last K₁ := hThetaUMono.injective heq_uL
          have hc₁_succ : c₁.val + 1 = K₁ := congrArg Fin.val hsc_eqL
          have hmod_c1 : (c₁.val + 1) % L = c₂.val := by
            rw [hc₁_succ, hc₂_eq, Fin.val_last, Nat.mod_eq_of_lt (by omega)]
          have hz_eq_ye : z = y_end := by
            have hdiff0 : ε_u * (y_end - z) / ((ε_u + z) * (ε_u + y_end)) = 0 := by linarith
            have hnum0 : ε_u * (y_end - z) = 0 :=
              (div_eq_zero_iff.mp hdiff0).resolve_right (ne_of_gt (mul_pos hden_z hden_ye))
            have hzye : y_end - z = 0 := (mul_eq_zero.mp hnum0).resolve_left (ne_of_gt hε_pos)
            linarith
          have hβ₂_zero : β₂ = 0 := by
            have hdiff : y_end - z = β₂ * (y_end - y₀) / (β₁ + β₂) := by
              dsimp [z]; field_simp [ne_of_gt hμ_pos]; ring
            rw [hz_eq_ye, sub_self] at hdiff
            have hnum0 : β₂ * (y_end - y₀) = 0 :=
              (div_eq_zero_iff.mp hdiff.symm).resolve_right (ne_of_gt hμ_pos)
            exact (mul_eq_zero.mp hnum0).resolve_right (by linarith)
          have hq_segL : q ∈ segment ℝ q_ctr (W c₂) := by
            rw [hc₂_eq, segment_eq_image]
            refine ⟨β₁, ⟨hβ₁, by linarith⟩, ?_⟩
            dsimp only
            have hβ₀_eq : 1 - β₁ = β₀ := by linarith
            rw [hβ₀_eq, hq_b, hβ₂_zero]; simp
          exact Or.inl ⟨hmod_c1, hq_segL⟩

    refine ⟨hCoarseDet, ?_⟩
    intro c₁ c₂ hne q ⟨hq₁, hq₂⟩
    by_cases hq0 : q = q_ctr
    · exact Or.inl hq0
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact Or.inr (hOrderedInter c₁ c₂ hlt q ⟨hq₁, hq₂⟩ hq0)
      · rcases hOrderedInter c₂ c₁ hgt q ⟨hq₂, hq₁⟩ hq0 with h1 | h2
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)

  have s3_lemma : ∀ (c₀ : ℝ × ℝ) (L : ℕ) (W : Fin L → ℝ × ℝ)
      (nBlk : Fin L → ℕ) (γBlk : (c : Fin L) → Fin (nBlk c + 1) → ℝ),
      3 ≤ L →
      (∀ c : Fin L, 1 ≤ nBlk c) →
      (∀ c : Fin L, γBlk c 0 = 0) →
      (∀ c : Fin L, γBlk c (Fin.last (nBlk c)) = 1) →
      (∀ c : Fin L, StrictMono (γBlk c)) →
      (∀ c : Fin L,
        0 < det2D (W c - c₀) (W ⟨(c.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)⟩ - c₀)) →
      (∀ c₁ c₂ : Fin L, c₁ ≠ c₂ →
        ∀ q ∈ triHull2D (c₀, W c₁, W ⟨(c₁.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt c₁.isLt)⟩) ∩
              triHull2D (c₀, W c₂, W ⟨(c₂.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt c₂.isLt)⟩),
          q = c₀ ∨
          ((c₁.val + 1) % L = c₂.val ∧ q ∈ segment ℝ c₀ (W c₂)) ∨
          ((c₂.val + 1) % L = c₁.val ∧ q ∈ segment ℝ c₀ (W c₁))) →
      let P_sub : List (ℝ × ℝ) :=
        (List.finRange L).flatMap (fun c =>
          (List.finRange (nBlk c)).map (fun j =>
            let g := γBlk c j.castSucc
            (1 - g) • W c + g • W ⟨(c.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)⟩))
      let M := P_sub.length
      3 ≤ M ∧
      (∀ r : Fin M,
        0 < det2D ((P_sub[r.val]'r.isLt) - c₀)
          ((P_sub[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) - c₀)) ∧
      (∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
        ∀ q ∈ triHull2D (c₀, P_sub[r₁.val]'r₁.isLt,
                P_sub[(r₁.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₁.isLt))) ∩
              triHull2D (c₀, P_sub[r₂.val]'r₂.isLt,
                P_sub[(r₂.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₂.isLt))),
          q = c₀ ∨
          ((r₁.val + 1) % M = r₂.val ∧ q ∈ segment ℝ c₀ (P_sub[r₂.val]'r₂.isLt)) ∨
          ((r₂.val + 1) % M = r₁.val ∧ q ∈ segment ℝ c₀ (P_sub[r₁.val]'r₁.isLt))) ∧
      ((⋃ r : Fin M,
          segment ℝ (P_sub[r.val]'r.isLt)
            (P_sub[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) =
        (⋃ c : Fin L,
          segment ℝ (W c) (W ⟨(c.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)⟩))) := by
    intro c₀ L W nBlk γBlk hL3 hnBlkPos hγ0 hγLast hγMono hCoarseDet hCoarseInter P_sub M
    let nxt : Fin L → Fin L := fun c => ⟨(c.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)⟩
    let blkFin : Fin L → List (ℝ × ℝ) := fun c =>
      (List.finRange (nBlk c)).map (fun j =>
        let g := γBlk c j.castSucc
        (1 - g) • W c + g • W (nxt c))
    let blk : ℕ → List (ℝ × ℝ) := fun h =>
      if hh : h < L then blkFin ⟨h, hh⟩ else []
    let off : ℕ → ℕ := fun h => ((List.range h).map (fun m => (blk m).length)).sum

    have hTriBary : ∀ A B C q : ℝ × ℝ,
        q ∈ triHull2D (A, B, C) ↔
          ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
            q = α₀ • A + α₁ • B + α₂ • C := by
      intro A B C q
      let S : Set (ℝ × ℝ) := {p | ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧
        α₀ + α₁ + α₂ = 1 ∧ p = α₀ • A + α₁ • B + α₂ • C}
      have hConv : Convex ℝ S := by
        rintro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, rfl⟩
               y ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum_b, rfl⟩ u v hu hv huv
        refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
          by positivity, by positivity, by positivity,
          by linear_combination u * hsum_a + v * hsum_b + huv, ?_⟩
        ext <;> simp <;> ring
      have hSub1 : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
        rintro x (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      constructor
      · intro hq
        exact convexHull_min hSub1 hConv hq
      · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩
        have hA : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
        have hB : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
        have hC : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
        by_cases h12 : α₁ + α₂ = 0
        · have h1 : α₁ = 0 := by linarith
          have h2 : α₂ = 0 := by linarith
          have h0 : α₀ = 1 := by linarith
          rw [h0, h1, h2]
          simpa using hA
        · have h12_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
          let p : ℝ × ℝ := (α₁ / (α₁ + α₂)) • B + (α₂ / (α₁ + α₂)) • C
          have hp : p ∈ triHull2D (A, B, C) :=
            (convex_convexHull ℝ _) hB hC (by positivity) (by positivity) (by field_simp)
          have hEq : α₀ • A + α₁ • B + α₂ • C = α₀ • A + (α₁ + α₂) • p := by
            dsimp [p]; ext <;> simp <;> field_simp <;> ring
          rw [hEq]
          exact (convex_convexHull ℝ _) hA hp hα₀ (by linarith) (by linarith)

    have hBaryUniq2D : ∀ (A B C : ℝ × ℝ) (α₀ α₁ α₂ β₀ β₁ β₂ : ℝ),
        det2D (B - A) (C - A) ≠ 0 →
        α₀ + α₁ + α₂ = 1 → β₀ + β₁ + β₂ = 1 →
        α₀ • A + α₁ • B + α₂ • C = β₀ • A + β₁ • B + β₂ • C →
        α₀ = β₀ ∧ α₁ = β₁ ∧ α₂ = β₂ := by
      intro A B C α₀ α₁ α₂ β₀ β₁ β₂ hdet hsum_a hsum_b heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp at h1 h2
      have hd1 : (α₁ - β₁) * det2D (B - A) (C - A) = 0 := by
        dsimp [det2D]
        linear_combination (C.2 - A.2) * h1 - (C.1 - A.1) * h2 +
          (A.1 * (C.2 - A.2) - A.2 * (C.1 - A.1)) * (hsum_b - hsum_a)
      have heq1 : α₁ = β₁ := sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_right hdet)
      have hd2 : (α₂ - β₂) * det2D (B - A) (C - A) = 0 := by
        dsimp [det2D]
        linear_combination -(B.2 - A.2) * h1 + (B.1 - A.1) * h2 +
          (-(A.1 * (B.2 - A.2)) + A.2 * (B.1 - A.1)) * (hsum_b - hsum_a)
      have heq2 : α₂ = β₂ := sub_eq_zero.mp ((mul_eq_zero.mp hd2).resolve_right hdet)
      exact ⟨by linarith, heq1, heq2⟩

    have hBlkLen : ∀ c : Fin L, (blk c.val).length = nBlk c := by
      intro c
      dsimp only [blk]
      rw [dif_pos c.isLt]
      simp [blkFin]

    have hOffZero : off 0 = 0 := rfl
    have hOffSucc : ∀ h : ℕ, off (h + 1) = off h + (blk h).length := by
      intro h
      dsimp only [off]
      rw [List.range_succ, List.map_append, List.sum_append]
      simp

    have hOffMono : ∀ {a b : ℕ}, a ≤ b → off a ≤ off b := by
      intro a b hle
      induction hle with
      | refl => exact le_rfl
      | step _ ih => rw [hOffSucc]; omega

    have hOffGe : ∀ h : ℕ, h ≤ L → h ≤ off h := by
      intro h hh
      induction h with
      | zero => exact Nat.zero_le _
      | succ m ih =>
          rw [hOffSucc]
          have hmL : m < L := Nat.lt_of_succ_le hh
          have hlen : (blk m).length = nBlk ⟨m, hmL⟩ := hBlkLen ⟨m, hmL⟩
          have hpos := hnBlkPos ⟨m, hmL⟩
          have ihm := ih (le_of_lt hmL)
          omega

    have hFlatLen : ∀ h : ℕ, ((List.range h).flatMap blk).length = off h := by
      intro h
      induction h with
      | zero => rfl
      | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, ih, hOffSucc]
          simp

    have hPSubEq : P_sub = (List.range L).flatMap blk := by
      have hmap : (List.finRange L).map Fin.val = List.range L :=
        List.ext_getElem (by simp) (fun i hi1 hi2 => by simp)
      rw [← hmap, List.flatMap_map]
      dsimp only [P_sub]
      congr 1; funext c
      dsimp only [blk]
      rw [dif_pos c.isLt]

    have hMEqOff : M = off L := by
      dsimp only [M]
      rw [hPSubEq, hFlatLen L]

    have hM3 : 3 ≤ M := by
      rw [hMEqOff]
      exact le_trans hL3 (hOffGe L le_rfl)

    have hFlatGet : ∀ (h : ℕ) (c : Fin L) (j : Fin (nBlk c)),
        c.val < h →
        ∃ hlt : off c.val + j.val < ((List.range h).flatMap blk).length,
          ((List.range h).flatMap blk)[off c.val + j.val]'hlt =
            (1 - γBlk c j.castSucc) • W c + (γBlk c j.castSucc) • W (nxt c) := by
      intro h
      induction h with
      | zero =>
          intro c _ hc; omega
      | succ m ih =>
          intro c j hc
          by_cases hcm : c.val < m
          · obtain ⟨hlt_m, heq_m⟩ := ih c j hcm
            have hlt_s : off c.val + j.val < ((List.range (m + 1)).flatMap blk).length := by
              rw [List.range_succ, List.flatMap_append, List.length_append]
              omega
            refine ⟨hlt_s, ?_⟩
            have happ : (List.range (m + 1)).flatMap blk =
                (List.range m).flatMap blk ++ blk m := by
              rw [List.range_succ, List.flatMap_append]; simp
            have hopt : ((List.range (m + 1)).flatMap blk)[off c.val + j.val]? =
                ((List.range m).flatMap blk)[off c.val + j.val]? := by
              rw [happ, List.getElem?_eq_getElem hlt_m,
                List.getElem?_eq_getElem (by rw [List.length_append]; omega),
                List.getElem_append_left hlt_m]
            rw [List.getElem?_eq_getElem hlt_s, List.getElem?_eq_getElem hlt_m] at hopt
            exact (Option.some.inj hopt).trans heq_m
          · have hceq : c.val = m := by omega
            have happ : (List.range (m + 1)).flatMap blk =
                (List.range m).flatMap blk ++ blk m := by
              rw [List.range_succ, List.flatMap_append]; simp
            have hlen_m : ((List.range m).flatMap blk).length = off m := hFlatLen m
            have hblk_len : (blk m).length = nBlk c := by
              rw [← hceq]; exact hBlkLen c
            have hlt_s : off c.val + j.val < ((List.range (m + 1)).flatMap blk).length := by
              rw [happ, List.length_append, hlen_m, hblk_len, hceq]; omega
            refine ⟨hlt_s, ?_⟩
            have hle_left : ((List.range m).flatMap blk).length ≤ off c.val + j.val := by
              rw [hlen_m, hceq]; omega
            have hsub : off c.val + j.val - ((List.range m).flatMap blk).length = j.val := by
              rw [hlen_m, hceq]; omega
            have hopt : ((List.range (m + 1)).flatMap blk)[off c.val + j.val]? =
                (blk m)[j.val]? := by
              rw [happ, List.getElem?_eq_getElem (by rw [List.length_append, hlen_m, hblk_len, hceq]; omega),
                List.getElem_append_right hle_left,
                List.getElem?_eq_getElem (by rw [hblk_len]; exact j.isLt)]
              congr 2
            have hmL : m < L := hceq ▸ c.isLt
            have hblk_eq : blk m = blkFin c := by
              dsimp only [blk]
              rw [dif_pos hmL]
              congr 1; exact Fin.ext hceq.symm
            have hopt2 : (blk m)[j.val]? = (blkFin c)[j.val]? :=
              congrArg (fun X => X[j.val]?) hblk_eq
            have hcomb := hopt.trans hopt2
            rw [List.getElem?_eq_getElem hlt_s,
              List.getElem?_eq_getElem (by simp [blkFin])] at hcomb
            rw [Option.some.inj hcomb]
            simp [blkFin]

    have hPSubGet : ∀ (c : Fin L) (j : Fin (nBlk c)) (hr : off c.val + j.val < M),
        P_sub[off c.val + j.val]'hr =
          (1 - γBlk c j.castSucc) • W c + (γBlk c j.castSucc) • W (nxt c) := by
      intro c j hr
      obtain ⟨hlt, heq⟩ := hFlatGet L c j c.isLt
      have hopt : P_sub[off c.val + j.val]? = ((List.range L).flatMap blk)[off c.val + j.val]? :=
        congrArg (fun X => X[off c.val + j.val]?) hPSubEq
      rw [List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hlt] at hopt
      exact (Option.some.inj hopt).trans heq

    have hGetIdxEq : ∀ {i₁ i₂ : ℕ} (h₁ : i₁ < M) (h₂ : i₂ < M),
        i₁ = i₂ → P_sub[i₁]'h₁ = P_sub[i₂]'h₂ := by
      rintro i₁ i₂ h₁ h₂ rfl; rfl

    have hDecompAux : ∀ (h : ℕ), h ≤ L → ∀ r < off h,
        ∃ (c : Fin L) (j : Fin (nBlk c)), c.val < h ∧ r = off c.val + j.val := by
      intro h hh
      induction h with
      | zero => intro r hr; simp [off] at hr
      | succ m ih =>
          intro r hr
          have hmL : m < L := Nat.lt_of_succ_le hh
          rw [hOffSucc, hBlkLen ⟨m, hmL⟩] at hr
          by_cases hrm : r < off m
          · obtain ⟨c, j, hcm, heq⟩ := ih (le_of_lt hmL) r hrm
            exact ⟨c, j, Nat.lt_succ_of_lt hcm, heq⟩
          · refine ⟨⟨m, hmL⟩, ⟨r - off m, by omega⟩, Nat.lt_succ_self m, ?_⟩
            dsimp; omega

    have hDecompM : ∀ r : Fin M,
        ∃ (c : Fin L) (j : Fin (nBlk c)), r.val = off c.val + j.val := by
      intro r
      obtain ⟨c, j, _, hr_eq⟩ := hDecompAux L le_rfl r.val (hMEqOff ▸ r.isLt)
      exact ⟨c, j, hr_eq⟩

    have hStepSpec : ∀ (c : Fin L) (j : Fin (nBlk c)),
        let r_val := off c.val + j.val
        have hr : r_val < M := by
          rw [hMEqOff]
          have h1 : off (c.val + 1) ≤ off L := hOffMono c.isLt
          rw [hOffSucc, hBlkLen c] at h1
          have := j.isLt; omega
        let g₀ := γBlk c j.castSucc
        let g₁ := γBlk c j.succ
        r_val < M ∧
        0 ≤ g₀ ∧ g₀ < g₁ ∧ g₁ ≤ 1 ∧
        P_sub[r_val]'hr = (1 - g₀) • W c + g₀ • W (nxt c) ∧
        P_sub[(r_val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) =
          (1 - g₁) • W c + g₁ • W (nxt c) ∧
        (j.val + 1 < nBlk c → (r_val + 1) % M = off c.val + (j.val + 1)) ∧
        (j.val + 1 = nBlk c → (r_val + 1) % M = off (nxt c).val) := by
      intro c j
      have hr : off c.val + j.val < M := by
        rw [hMEqOff]
        have h1 : off (c.val + 1) ≤ off L := hOffMono c.isLt
        rw [hOffSucc, hBlkLen c] at h1
        have := j.isLt; omega
      let g₀ := γBlk c j.castSucc
      let g₁ := γBlk c j.succ
      have hg0_nn : 0 ≤ g₀ := by
        rw [← hγ0 c]; exact (hγMono c).monotone (Fin.zero_le _)
      have hg_lt : g₀ < g₁ := (hγMono c) (show j.castSucc < j.succ by change j.val < j.val + 1; omega)
      have hg1_le : g₁ ≤ 1 := by
        rw [← hγLast c]; exact (hγMono c).monotone (Fin.le_last _)
      have hp0 : P_sub[off c.val + j.val]'hr = (1 - g₀) • W c + g₀ • W (nxt c) :=
        hPSubGet c j hr
      have hIntra : j.val + 1 < nBlk c → (off c.val + j.val + 1) % M = off c.val + (j.val + 1) := by
        intro hj1
        have hltM : off c.val + j.val + 1 < M := by
          rw [hMEqOff]
          have h1 : off (c.val + 1) ≤ off L := hOffMono c.isLt
          rw [hOffSucc, hBlkLen c] at h1; omega
        rw [Nat.mod_eq_of_lt hltM]; omega
      have hWrap : j.val + 1 = nBlk c → (off c.val + j.val + 1) % M = off (nxt c).val := by
        intro hj1
        have hsum_eq : off c.val + j.val + 1 = off (c.val + 1) := by
          rw [hOffSucc, hBlkLen c]; omega
        rw [hsum_eq]
        by_cases hc1 : c.val + 1 < L
        · have hnxt_val : (nxt c).val = c.val + 1 := Nat.mod_eq_of_lt hc1
          have hlt_off : off (c.val + 1) < M := by
            rw [hMEqOff]
            have h1 : off ((c.val + 1) + 1) ≤ off L := hOffMono hc1
            rw [hOffSucc, hBlkLen ⟨c.val + 1, hc1⟩] at h1
            have hpos := hnBlkPos ⟨c.val + 1, hc1⟩
            omega
          rw [Nat.mod_eq_of_lt hlt_off, hnxt_val]
        · have hc_eq : c.val + 1 = L := by have := c.isLt; omega
          have hnxt_val : (nxt c).val = 0 := by
            dsimp [nxt]; rw [hc_eq]; exact Nat.mod_self L
          rw [hc_eq, ← hMEqOff, Nat.mod_self, hnxt_val, hOffZero]
      have hp1 : P_sub[(off c.val + j.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) =
          (1 - g₁) • W c + g₁ • W (nxt c) := by
        by_cases hj1 : j.val + 1 < nBlk c
        · have hmod := hIntra hj1
          let j' : Fin (nBlk c) := ⟨j.val + 1, hj1⟩
          have hj'_cs : j'.castSucc = j.succ := Fin.ext rfl
          have hr' : off c.val + j'.val < M := by rw [← hmod]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hr)
          rw [hGetIdxEq _ hr' hmod, hPSubGet c j' hr', hj'_cs]
        · have hj_eq : j.val + 1 = nBlk c := by have := j.isLt; omega
          have hmod := hWrap hj_eq
          have hj_succ_last : j.succ = Fin.last (nBlk c) :=
            Fin.ext (by dsimp; exact hj_eq)
          have hg1_one : g₁ = 1 := by dsimp [g₁]; rw [hj_succ_last, hγLast c]
          let j0 : Fin (nBlk (nxt c)) := ⟨0, hnBlkPos (nxt c)⟩
          have hj0_cs : j0.castSucc = 0 := Fin.ext rfl
          have hr' : off (nxt c).val + j0.val < M := by
            dsimp [j0]; rw [← hmod]
            exact Nat.mod_lt _ (Nat.zero_lt_of_lt hr)
          have hmod0 : (off c.val + j.val + 1) % M = off (nxt c).val + j0.val := by
            dsimp [j0]; exact hmod
          rw [hGetIdxEq _ hr' hmod0, hPSubGet (nxt c) j0 hr', hj0_cs, hγ0 (nxt c), hg1_one]
          simp
      exact ⟨hr, hg0_nn, hg_lt, hg1_le, hp0, hp1, hIntra, hWrap⟩

    have hSubDet : ∀ r : Fin M,
        0 < det2D ((P_sub[r.val]'r.isLt) - c₀)
          ((P_sub[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) - c₀) := by
      intro r
      obtain ⟨c, j, hr_eq⟩ := hDecompM r
      obtain ⟨hr_lt, _, hg_lt, _, hp0, hp1, _, _⟩ := hStepSpec c j
      have heq0 : P_sub[r.val]'r.isLt = P_sub[off c.val + j.val]'hr_lt := hGetIdxEq _ _ hr_eq
      have heq1 : P_sub[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
          P_sub[(off c.val + j.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr_lt)) :=
        hGetIdxEq _ _ (congrArg (fun x => (x + 1) % M) hr_eq)
      rw [heq0, heq1, hp0, hp1]
      have hdet_id :
          det2D (((1 - γBlk c j.castSucc) • W c + (γBlk c j.castSucc) • W (nxt c)) - c₀)
            (((1 - γBlk c j.succ) • W c + (γBlk c j.succ) • W (nxt c)) - c₀) =
          (γBlk c j.succ - γBlk c j.castSucc) * det2D (W c - c₀) (W (nxt c) - c₀) := by
        dsimp [det2D]; ring
      rw [hdet_id]
      exact mul_pos (by linarith) (hCoarseDet c)

    have hSubInCoarse : ∀ (c : Fin L) (j : Fin (nBlk c)),
        let r_val := off c.val + j.val
        ∀ hr : r_val < M,
          triHull2D (c₀, P_sub[r_val]'hr,
            P_sub[(r_val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))) ⊆
            triHull2D (c₀, W c, W (nxt c)) := by
      intro c j r_val hr
      obtain ⟨hr_lt, hg0_nn, hg_lt, hg1_le, hp0, hp1, _, _⟩ := hStepSpec c j
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro x (rfl | rfl | rfl)
      · exact subset_convexHull ℝ _ (by simp)
      · rw [hGetIdxEq hr hr_lt rfl, hp0, hTriBary]
        exact ⟨0, 1 - γBlk c j.castSucc, γBlk c j.castSucc, le_rfl, by linarith, hg0_nn,
          by ring, by simp⟩
      · rw [hGetIdxEq _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hr_lt)) rfl, hp1, hTriBary]
        exact ⟨0, 1 - γBlk c j.succ, γBlk c j.succ, le_rfl, by linarith, by linarith,
          by ring, by simp⟩

    have hSameBlkOrd : ∀ (c : Fin L) (j₁ j₂ : Fin (nBlk c)), j₁.val < j₂.val →
        ∀ (r₁ r₂ : Fin M), r₁.val = off c.val + j₁.val → r₂.val = off c.val + j₂.val →
        ∀ q ∈ triHull2D (c₀, P_sub[r₁.val]'r₁.isLt,
                P_sub[(r₁.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₁.isLt))) ∩
              triHull2D (c₀, P_sub[r₂.val]'r₂.isLt,
                P_sub[(r₂.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₂.isLt))),
          q ≠ c₀ →
          (r₁.val + 1) % M = r₂.val ∧ q ∈ segment ℝ c₀ (P_sub[r₂.val]'r₂.isLt) := by
      intro c j₁ j₂ hj_lt r₁ r₂ hr₁_eq hr₂_eq q ⟨hq₁, hq₂⟩ hq_ne
      obtain ⟨hr₁_lt, hg10_nn, hg1_lt, hg11_le, hp10, hp11, hIntra₁, _⟩ := hStepSpec c j₁
      obtain ⟨hr₂_lt, hg20_nn, hg2_lt, hg21_le, hp20, hp21, _, _⟩ := hStepSpec c j₂
      obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum_a, hq_a⟩ := (hTriBary _ _ _ q).mp hq₁
      obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hsum_b, hq_b⟩ := (hTriBary _ _ _ q).mp hq₂
      rw [hGetIdxEq _ hr₁_lt hr₁_eq, hp10,
        hGetIdxEq _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hr₁_lt))
          (congrArg (fun x => (x + 1) % M) hr₁_eq), hp11] at hq_a
      rw [hGetIdxEq _ hr₂_lt hr₂_eq, hp20,
        hGetIdxEq _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hr₂_lt))
          (congrArg (fun x => (x + 1) % M) hr₂_eq), hp21] at hq_b
      let g₁₀ := γBlk c j₁.castSucc
      let g₁₁ := γBlk c j₁.succ
      let g₂₀ := γBlk c j₂.castSucc
      let g₂₁ := γBlk c j₂.succ
      have hcomb_a : q = α₀ • c₀ + (α₁ * (1 - g₁₀) + α₂ * (1 - g₁₁)) • W c +
          (α₁ * g₁₀ + α₂ * g₁₁) • W (nxt c) := by
        rw [hq_a]; ext <;> simp [g₁₀, g₁₁] <;> ring
      have hcomb_b : q = β₀ • c₀ + (β₁ * (1 - g₂₀) + β₂ * (1 - g₂₁)) • W c +
          (β₁ * g₂₀ + β₂ * g₂₁) • W (nxt c) := by
        rw [hq_b]; ext <;> simp [g₂₀, g₂₁] <;> ring
      have huniq := hBaryUniq2D c₀ (W c) (W (nxt c))
        α₀ (α₁ * (1 - g₁₀) + α₂ * (1 - g₁₁)) (α₁ * g₁₀ + α₂ * g₁₁)
        β₀ (β₁ * (1 - g₂₀) + β₂ * (1 - g₂₁)) (β₁ * g₂₀ + β₂ * g₂₁)
        (ne_of_gt (hCoarseDet c)) (by linarith) (by linarith) (hcomb_a.symm.trans hcomb_b)
      have hS_pos : 0 < α₁ + α₂ := by
        by_contra hle
        have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        rw [h0, h1, h2] at hq_a
        exact hq_ne (by simpa using hq_a)
      have hS_eq : α₁ + α₂ = β₁ + β₂ := by linarith [huniq.1]
      have hg11_le_g20 : g₁₁ ≤ g₂₀ :=
        (hγMono c).monotone (show j₁.val + 1 ≤ j₂.val by omega)
      have hle1 : α₁ * g₁₀ + α₂ * g₁₁ ≤ (α₁ + α₂) * g₁₁ := by nlinarith
      have hle2 : (α₁ + α₂) * g₁₁ ≤ (β₁ + β₂) * g₂₀ := by rw [← hS_eq]; nlinarith
      have hle3 : (β₁ + β₂) * g₂₀ ≤ β₁ * g₂₀ + β₂ * g₂₁ := by nlinarith
      have heq_w : α₁ * g₁₀ + α₂ * g₁₁ = β₁ * g₂₀ + β₂ * g₂₁ := huniq.2.2
      have hg_eq : g₁₁ = g₂₀ := by nlinarith
      have hfin_j : j₁.succ = j₂.castSucc := (hγMono c).injective hg_eq
      have hj_succ_eq : j₁.val + 1 = j₂.val := congrArg Fin.val hfin_j
      have hα₁_zero : α₁ = 0 := by nlinarith
      have hmod_r : (r₁.val + 1) % M = r₂.val := by
        rw [hr₁_eq, hIntra₁ (by rw [hj_succ_eq]; exact j₂.isLt), hj_succ_eq, hr₂_eq]
      have hseg_r2 : q ∈ segment ℝ c₀ (P_sub[r₂.val]'r₂.isLt) := by
        have hp_eq : P_sub[r₂.val]'r₂.isLt = (1 - g₁₁) • W c + g₁₁ • W (nxt c) := by
          rw [hGetIdxEq _ hr₂_lt hr₂_eq, hp20]
          change (1 - g₂₀) • W c + g₂₀ • W (nxt c) = (1 - g₁₁) • W c + g₁₁ • W (nxt c)
          rw [hg_eq]
        rw [hp_eq, segment_eq_image]
        refine ⟨α₂, ⟨hα₂, by linarith⟩, ?_⟩
        dsimp only
        have hα₀_eq : 1 - α₂ = α₀ := by linarith
        rw [hα₀_eq, hq_a, hα₁_zero]; simp [g₁₁]
      exact ⟨hmod_r, hseg_r2⟩

    have hDiffBlkAdj : ∀ (c₁ c₂ : Fin L) (j₁ : Fin (nBlk c₁)) (j₂ : Fin (nBlk c₂))
        (r₁ r₂ : Fin M),
        r₁.val = off c₁.val + j₁.val → r₂.val = off c₂.val + j₂.val →
        (c₁.val + 1) % L = c₂.val →
        ∀ q ∈ triHull2D (c₀, P_sub[r₁.val]'r₁.isLt,
                P_sub[(r₁.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₁.isLt))) ∩
              triHull2D (c₀, P_sub[r₂.val]'r₂.isLt,
                P_sub[(r₂.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₂.isLt))),
          q ∈ segment ℝ c₀ (W c₂) → q ≠ c₀ →
          (r₁.val + 1) % M = r₂.val ∧ q ∈ segment ℝ c₀ (P_sub[r₂.val]'r₂.isLt) := by
      intro c₁ c₂ j₁ j₂ r₁ r₂ hr₁_eq hr₂_eq hadj_c q ⟨hq₁, hq₂⟩ hq_seg hq_ne
      have hnxt_c1 : nxt c₁ = c₂ := Fin.ext hadj_c
      rw [segment_eq_image] at hq_seg
      rcases hq_seg with ⟨τ, ⟨hτ0, hτ1⟩, hq_τ⟩
      have hτ_pos : 0 < τ := by
        rcases eq_or_lt_of_le hτ0 with rfl | hpos
        · exfalso; apply hq_ne; rw [← hq_τ]; simp
        · exact hpos
      obtain ⟨hr₁_lt, hg10_nn, hg1_lt, hg11_le, hp10, hp11, _, hWrap₁⟩ := hStepSpec c₁ j₁
      obtain ⟨hr₂_lt, hg20_nn, hg2_lt, hg21_le, hp20, hp21, _, _⟩ := hStepSpec c₂ j₂
      obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum_a, hq_a⟩ := (hTriBary _ _ _ q).mp hq₁
      obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hsum_b, hq_b⟩ := (hTriBary _ _ _ q).mp hq₂
      rw [hGetIdxEq _ hr₁_lt hr₁_eq, hp10,
        hGetIdxEq _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hr₁_lt))
          (congrArg (fun x => (x + 1) % M) hr₁_eq), hp11] at hq_a
      rw [hGetIdxEq _ hr₂_lt hr₂_eq, hp20,
        hGetIdxEq _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hr₂_lt))
          (congrArg (fun x => (x + 1) % M) hr₂_eq), hp21] at hq_b
      let g₁₀ := γBlk c₁ j₁.castSucc
      let g₁₁ := γBlk c₁ j₁.succ
      let g₂₀ := γBlk c₂ j₂.castSucc
      let g₂₁ := γBlk c₂ j₂.succ
      have hcomb1_lhs : q = α₀ • c₀ + (α₁ * (1 - g₁₀) + α₂ * (1 - g₁₁)) • W c₁ +
          (α₁ * g₁₀ + α₂ * g₁₁) • W (nxt c₁) := by
        rw [hq_a]; ext <;> simp [g₁₀, g₁₁] <;> ring
      have hcomb1_rhs : q = (1 - τ) • c₀ + (0 : ℝ) • W c₁ + τ • W (nxt c₁) := by
        rw [← hq_τ, hnxt_c1]; simp
      have huniq1 := hBaryUniq2D c₀ (W c₁) (W (nxt c₁))
        α₀ (α₁ * (1 - g₁₀) + α₂ * (1 - g₁₁)) (α₁ * g₁₀ + α₂ * g₁₁)
        (1 - τ) 0 τ
        (ne_of_gt (hCoarseDet c₁)) (by linarith) (by ring) (hcomb1_lhs.symm.trans hcomb1_rhs)
      have hα₁_zero : α₁ = 0 := by nlinarith [huniq1.2.1]
      have hα₂_pos : 0 < α₂ := by
        have h := huniq1.2.2; rw [hα₁_zero, zero_mul, zero_add] at h; nlinarith
      have hg11_one : g₁₁ = 1 := by
        have h := huniq1.2.1; rw [hα₁_zero, zero_mul, zero_add] at h
        have h0 := (mul_eq_zero.mp h).resolve_left (ne_of_gt hα₂_pos)
        linarith
      have hj₁_last : j₁.succ = Fin.last (nBlk c₁) :=
        (hγMono c₁).injective (hg11_one.trans (hγLast c₁).symm)
      have hj₁_val : j₁.val + 1 = nBlk c₁ := congrArg Fin.val hj₁_last
      have hcomb2_lhs : q = β₀ • c₀ + (β₁ * (1 - g₂₀) + β₂ * (1 - g₂₁)) • W c₂ +
          (β₁ * g₂₀ + β₂ * g₂₁) • W (nxt c₂) := by
        rw [hq_b]; ext <;> simp [g₂₀, g₂₁] <;> ring
      have hcomb2_rhs : q = (1 - τ) • c₀ + τ • W c₂ + (0 : ℝ) • W (nxt c₂) := by
        rw [← hq_τ]; simp
      have huniq2 := hBaryUniq2D c₀ (W c₂) (W (nxt c₂))
        β₀ (β₁ * (1 - g₂₀) + β₂ * (1 - g₂₁)) (β₁ * g₂₀ + β₂ * g₂₁)
        (1 - τ) τ 0
        (ne_of_gt (hCoarseDet c₂)) (by linarith) (by ring) (hcomb2_lhs.symm.trans hcomb2_rhs)
      have hg21_pos : 0 < g₂₁ := lt_of_le_of_lt hg20_nn hg2_lt
      have hβ₂_zero : β₂ = 0 := by nlinarith [huniq2.2.2]
      have hβ₁_pos : 0 < β₁ := by
        have h := huniq2.2.1; rw [hβ₂_zero, zero_mul, add_zero] at h
        by_contra hle; have hb0 : β₁ = 0 := by linarith
        rw [hb0, zero_mul] at h; linarith
      have h22 := huniq2.2.2
      rw [hβ₂_zero, zero_mul, add_zero] at h22
      have hg20_zero : g₂₀ = 0 := (mul_eq_zero.mp h22).resolve_left (ne_of_gt hβ₁_pos)
      have hj₂_zero : j₂.castSucc = 0 :=
        (hγMono c₂).injective (hg20_zero.trans (hγ0 c₂).symm)
      have hj₂_val : j₂.val = 0 := congrArg Fin.val hj₂_zero
      have hmod_r : (r₁.val + 1) % M = r₂.val := by
        rw [hr₁_eq, hWrap₁ hj₁_val, hnxt_c1, hr₂_eq, hj₂_val, Nat.add_zero]
      have hp_r2 : P_sub[r₂.val]'r₂.isLt = W c₂ := by
        rw [hGetIdxEq _ hr₂_lt hr₂_eq, hp20]
        change (1 - g₂₀) • W c₂ + g₂₀ • W (nxt c₂) = W c₂
        rw [hg20_zero]; simp
      have hseg_r2 : q ∈ segment ℝ c₀ (P_sub[r₂.val]'r₂.isLt) := by
        rw [hp_r2, segment_eq_image]
        exact ⟨τ, ⟨hτ0, hτ1⟩, hq_τ⟩
      exact ⟨hmod_r, hseg_r2⟩

    have hSubInter : ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
        ∀ q ∈ triHull2D (c₀, P_sub[r₁.val]'r₁.isLt,
                P_sub[(r₁.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₁.isLt))) ∩
              triHull2D (c₀, P_sub[r₂.val]'r₂.isLt,
                P_sub[(r₂.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₂.isLt))),
          q = c₀ ∨
          ((r₁.val + 1) % M = r₂.val ∧ q ∈ segment ℝ c₀ (P_sub[r₂.val]'r₂.isLt)) ∨
          ((r₂.val + 1) % M = r₁.val ∧ q ∈ segment ℝ c₀ (P_sub[r₁.val]'r₁.isLt)) := by
      intro r₁ r₂ hr_ne q ⟨hq₁, hq₂⟩
      by_cases hq0 : q = c₀
      · exact Or.inl hq0
      · obtain ⟨c₁, j₁, hr₁_eq⟩ := hDecompM r₁
        obtain ⟨c₂, j₂, hr₂_eq⟩ := hDecompM r₂
        by_cases hc_eq : c₁ = c₂
        · subst hc_eq
          have hj_ne : j₁.val ≠ j₂.val := by
            intro hjeq; apply hr_ne; ext; rw [hr₁_eq, hr₂_eq, hjeq]
          rcases lt_or_gt_of_ne hj_ne with hlt | hgt
          · exact Or.inr (Or.inl (hSameBlkOrd c₁ j₁ j₂ hlt r₁ r₂ hr₁_eq hr₂_eq q ⟨hq₁, hq₂⟩ hq0))
          · exact Or.inr (Or.inr (hSameBlkOrd c₁ j₂ j₁ hgt r₂ r₁ hr₂_eq hr₁_eq q ⟨hq₂, hq₁⟩ hq0))
        · have hr₁_lt : off c₁.val + j₁.val < M := hr₁_eq ▸ r₁.isLt
          have hr₂_lt : off c₂.val + j₂.val < M := hr₂_eq ▸ r₂.isLt
          have hq_c1 : q ∈ triHull2D (c₀, W c₁, W (nxt c₁)) := by
            refine hSubInCoarse c₁ j₁ hr₁_lt ?_
            have h0 := hGetIdxEq r₁.isLt hr₁_lt hr₁_eq
            have h1 := hGetIdxEq (Nat.mod_lt _ (Nat.zero_lt_of_lt r₁.isLt))
              (Nat.mod_lt _ (Nat.zero_lt_of_lt hr₁_lt))
              (congrArg (fun x => (x + 1) % M) hr₁_eq)
            rwa [← h0, ← h1]
          have hq_c2 : q ∈ triHull2D (c₀, W c₂, W (nxt c₂)) := by
            refine hSubInCoarse c₂ j₂ hr₂_lt ?_
            have h0 := hGetIdxEq r₂.isLt hr₂_lt hr₂_eq
            have h1 := hGetIdxEq (Nat.mod_lt _ (Nat.zero_lt_of_lt r₂.isLt))
              (Nat.mod_lt _ (Nat.zero_lt_of_lt hr₂_lt))
              (congrArg (fun x => (x + 1) % M) hr₂_eq)
            rwa [← h0, ← h1]
          rcases hCoarseInter c₁ c₂ hc_eq q ⟨hq_c1, hq_c2⟩ with h0 | ⟨hadj, hseg⟩ | ⟨hadj, hseg⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl (hDiffBlkAdj c₁ c₂ j₁ j₂ r₁ r₂ hr₁_eq hr₂_eq hadj q ⟨hq₁, hq₂⟩ hseg hq0))
          · exact Or.inr (Or.inr (hDiffBlkAdj c₂ c₁ j₂ j₁ r₂ r₁ hr₂_eq hr₁_eq hadj q ⟨hq₂, hq₁⟩ hseg hq0))

    have hSegUnion :
        (⋃ r : Fin M,
          segment ℝ (P_sub[r.val]'r.isLt)
            (P_sub[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) =
        (⋃ c : Fin L, segment ℝ (W c) (W (nxt c))) := by
      ext q
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨r, hq⟩
        obtain ⟨c, j, hr_eq⟩ := hDecompM r
        obtain ⟨hr_lt, hg0_nn, hg_lt, hg1_le, hp0, hp1, _, _⟩ := hStepSpec c j
        refine ⟨c, ?_⟩
        have heq0 := hGetIdxEq r.isLt hr_lt hr_eq
        have heq1 := hGetIdxEq (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
          (Nat.mod_lt _ (Nat.zero_lt_of_lt hr_lt)) (congrArg (fun x => (x + 1) % M) hr_eq)
        rw [heq0, heq1, hp0, hp1] at hq
        have hm0 : (1 - γBlk c j.castSucc) • W c + (γBlk c j.castSucc) • W (nxt c) ∈
            segment ℝ (W c) (W (nxt c)) := by
          rw [segment_eq_image]
          exact ⟨γBlk c j.castSucc, ⟨hg0_nn, by linarith⟩, rfl⟩
        have hm1 : (1 - γBlk c j.succ) • W c + (γBlk c j.succ) • W (nxt c) ∈
            segment ℝ (W c) (W (nxt c)) := by
          rw [segment_eq_image]
          exact ⟨γBlk c j.succ, ⟨by linarith, hg1_le⟩, rfl⟩
        exact (convex_segment (W c) (W (nxt c))).segment_subset hm0 hm1 hq
      · rintro ⟨c, hq⟩
        rw [segment_eq_image] at hq
        rcases hq with ⟨s, ⟨hs0, hs1⟩, rfl⟩
        let S_idx : Finset (Fin (nBlk c)) :=
          Finset.univ.filter (fun j : Fin (nBlk c) => γBlk c j.castSucc ≤ s)
        let j0 : Fin (nBlk c) := ⟨0, hnBlkPos c⟩
        have hj0_mem : j0 ∈ S_idx := by
          simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and]
          have hcs0 : j0.castSucc = 0 := Fin.ext rfl
          rw [hcs0, hγ0 c]; exact hs0
        let j := S_idx.max' ⟨j0, hj0_mem⟩
        have hj_mem : j ∈ S_idx := Finset.max'_mem S_idx ⟨j0, hj0_mem⟩
        have hg0_le : γBlk c j.castSucc ≤ s := (Finset.mem_filter.mp hj_mem).2
        have hs_le_g1 : s ≤ γBlk c j.succ := by
          by_cases hj1 : j.val + 1 < nBlk c
          · by_contra hgt
            let j' : Fin (nBlk c) := ⟨j.val + 1, hj1⟩
            have hj'_cs : j'.castSucc = j.succ := Fin.ext rfl
            have hj'_mem : j' ∈ S_idx := by
              simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and, hj'_cs]
              linarith
            have hle_max : j' ≤ j := Finset.le_max' S_idx j' hj'_mem
            change j.val + 1 ≤ j.val at hle_max
            omega
          · have hj_last : j.succ = Fin.last (nBlk c) :=
              Fin.ext (by dsimp; have := j.isLt; omega)
            rw [hj_last, hγLast c]; exact hs1
        obtain ⟨hr_lt, _, hg_lt, _, hp0, hp1, _, _⟩ := hStepSpec c j
        let r : Fin M := ⟨off c.val + j.val, hr_lt⟩
        refine ⟨r, ?_⟩
        dsimp only [r]
        rw [hp0, hp1, segment_eq_image]
        let g₀ := γBlk c j.castSucc
        let g₁ := γBlk c j.succ
        have hg_pos : 0 < g₁ - g₀ := by dsimp [g₀, g₁]; linarith
        let t : ℝ := (s - g₀) / (g₁ - g₀)
        have ht0 : 0 ≤ t := div_nonneg (by dsimp [g₀]; linarith) (le_of_lt hg_pos)
        have ht1 : t ≤ 1 := (div_le_one hg_pos).mpr (by dsimp [g₀, g₁]; linarith)
        refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
        dsimp only [t, g₀, g₁]
        ext <;> simp <;> field_simp [ne_of_gt hg_pos] <;> ring

    exact ⟨hM3, hSubDet, hSubInter, hSegUnion⟩

  intro hsgn hqCtr_x hqCtr_y hQ0x hQLx hQIntx hPrimalDet
    hShear0 hShearL hmBotIntMid hCoarseQDet
    hwB0 hwBL hwInt hbLen hpVert0 hpVertStep hpVertLast
    P_rim M
  have hsgn_sq : sgn_x * sgn_x = 1 := by
    rcases hsgn with h | h <;> rw [h] <;> norm_num

  obtain ⟨W, nBlk, γBlk, hWEven, hWOdd, hnBlkPos, hγ0, hγLast, hγMono, hPRimEq, hLidSegEq⟩ :=
    s1_lemma p₀ sgn_x us Q mBotZOf pVertZOf wChainInt wChainBdry bChain
      hk3 hQlen hsgn hQ0x hQLx hwB0 hwBL hwInt hbLen hpVert0 hpVertStep hpVertLast

  let K₁ : ℕ := 2 * (us.length - 1)
  have hK₁_2 : 2 ≤ K₁ := by omega
  have hL3 : 3 ≤ K₁ + 1 := by omega
  have h0_lt : 0 < us.length := by omega
  have hL_lt : us.length - 1 < us.length := by omega

  have hW0_eq : W 0 = (p₀.1, mBotZOf (us[0]'(by omega))) := by
    have h := hWEven 0 h0_lt
    have hfin : (⟨2 * 0, by omega⟩ : Fin (K₁ + 1)) = 0 := Fin.ext rfl
    rw [hfin] at h
    rw [h, hQ0x]
    ext
    · dsimp; ring
    · rfl

  have hWLast_eq : W (Fin.last K₁) = (p₀.1, mBotZOf (us[us.length - 1]'(by omega))) := by
    have h := hWEven (us.length - 1) hL_lt
    have hfin : (⟨2 * (us.length - 1), by omega⟩ : Fin (K₁ + 1)) = Fin.last K₁ := Fin.ext rfl
    rw [hfin] at h
    rw [h, hQLx]
    ext
    · dsimp; ring
    · rfl

  have hW0_1 : (W 0).1 = p₀.1 := by rw [hW0_eq]
  have hWLast_1 : (W (Fin.last K₁)).1 = p₀.1 := by rw [hWLast_eq]

  have hW0_2 : sgn_x * ((W 0).2 - p₀.2) < 0 := by
    rw [hW0_eq]
    dsimp only
    have hdet0 := hPrimalDet ⟨0, by omega⟩
    dsimp only at hdet0
    have h1_int : (0 : ℝ) < sgn_x * ((Q[1]'(by omega)).1 - p₀.1) := by
      simpa using hQIntx ⟨1, by omega⟩ (by simp) (by dsimp only; omega)
    have hdet_rewrite : det2D ((Q[0]'(by omega)) - p₀) ((Q[1]'(by omega)) - p₀) =
        -(sgn_x * ((Q[0]'(by omega)).2 - p₀.2)) *
          (sgn_x * ((Q[1]'(by omega)).1 - p₀.1)) := by
      calc det2D ((Q[0]'(by omega)) - p₀) ((Q[1]'(by omega)) - p₀)
          = -((Q[0]'(by omega)).2 - p₀.2) * ((Q[1]'(by omega)).1 - p₀.1) * 1 := by
              dsimp [det2D]; rw [hQ0x]; ring
        _ = -(sgn_x * ((Q[0]'(by omega)).2 - p₀.2)) *
              (sgn_x * ((Q[1]'(by omega)).1 - p₀.1)) := by
              rw [← hsgn_sq]; ring
    rw [hdet_rewrite] at hdet0
    have hB0_neg : sgn_x * ((Q[0]'(by omega)).2 - p₀.2) < 0 := by nlinarith
    have habs_B0 : |(Q[0]'(by omega)).2 - p₀.2| = -(sgn_x * ((Q[0]'(by omega)).2 - p₀.2)) := by
      rcases hsgn with hs | hs
      · rw [hs, one_mul] at hB0_neg ⊢; exact abs_of_neg hB0_neg
      · rw [hs] at hB0_neg ⊢
        have hpos : (0 : ℝ) < (Q[0]'(by omega)).2 - p₀.2 := by linarith
        rw [abs_of_pos hpos]; ring
    have hsh_hi :
        sgn_x * (mBotZOf (us[0]'(by omega)) - (p₀.2 + (Q[0]'(by omega)).2) / 2) ≤
          |mBotZOf (us[0]'(by omega)) - (p₀.2 + (Q[0]'(by omega)).2) / 2| := by
      rcases hsgn with hs | hs
      · rw [hs, one_mul]; exact le_abs_self _
      · rw [hs, neg_one_mul]; exact neg_le_abs _
    have hid : sgn_x * (mBotZOf (us[0]'(by omega)) - p₀.2) =
        sgn_x * (mBotZOf (us[0]'(by omega)) - (p₀.2 + (Q[0]'(by omega)).2) / 2) +
          (1 / 2) * (sgn_x * ((Q[0]'(by omega)).2 - p₀.2)) := by ring
    linarith [hShear0]

  have hWLast_2 : (0 : ℝ) < sgn_x * ((W (Fin.last K₁)).2 - p₀.2) := by
    rw [hWLast_eq]
    dsimp only
    have hdetL := hPrimalDet ⟨us.length - 2, by omega⟩
    dsimp only at hdetL
    have hQL_sub : Q[us.length - 2 + 1]'(by omega) = Q[us.length - 1]'(by omega) := by
      congr 1; omega
    rw [hQL_sub] at hdetL
    have hprev_int : (0 : ℝ) < sgn_x * ((Q[us.length - 2]'(by omega)).1 - p₀.1) := by
      simpa using hQIntx ⟨us.length - 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    have hdet_rewrite :
        det2D ((Q[us.length - 2]'(by omega)) - p₀) ((Q[us.length - 1]'(by omega)) - p₀) =
        (sgn_x * ((Q[us.length - 2]'(by omega)).1 - p₀.1)) *
          (sgn_x * ((Q[us.length - 1]'(by omega)).2 - p₀.2)) := by
      calc det2D ((Q[us.length - 2]'(by omega)) - p₀) ((Q[us.length - 1]'(by omega)) - p₀)
          = ((Q[us.length - 2]'(by omega)).1 - p₀.1) *
              ((Q[us.length - 1]'(by omega)).2 - p₀.2) * 1 := by
              dsimp [det2D]; rw [hQLx]; ring
        _ = (sgn_x * ((Q[us.length - 2]'(by omega)).1 - p₀.1)) *
              (sgn_x * ((Q[us.length - 1]'(by omega)).2 - p₀.2)) := by
              rw [← hsgn_sq]; ring
    rw [hdet_rewrite] at hdetL
    have hBL_pos : (0 : ℝ) < sgn_x * ((Q[us.length - 1]'(by omega)).2 - p₀.2) := by nlinarith
    have habs_BL : |(Q[us.length - 1]'(by omega)).2 - p₀.2| =
        sgn_x * ((Q[us.length - 1]'(by omega)).2 - p₀.2) := by
      rcases hsgn with hs | hs
      · rw [hs, one_mul] at hBL_pos ⊢; exact abs_of_pos hBL_pos
      · rw [hs] at hBL_pos ⊢
        have hneg : (Q[us.length - 1]'(by omega)).2 - p₀.2 < (0 : ℝ) := by linarith
        rw [abs_of_neg hneg]; ring
    have hsh_lo :
        -|mBotZOf (us[us.length - 1]'(by omega)) - (p₀.2 + (Q[us.length - 1]'(by omega)).2) / 2| ≤
          sgn_x * (mBotZOf (us[us.length - 1]'(by omega)) -
            (p₀.2 + (Q[us.length - 1]'(by omega)).2) / 2) := by
      rcases hsgn with hs | hs
      · rw [hs, one_mul]; exact neg_abs_le _
      · rw [hs, neg_one_mul]; linarith [le_abs_self
          (mBotZOf (us[us.length - 1]'(by omega)) - (p₀.2 + (Q[us.length - 1]'(by omega)).2) / 2)]
    have hid : sgn_x * (mBotZOf (us[us.length - 1]'(by omega)) - p₀.2) =
        sgn_x * (mBotZOf (us[us.length - 1]'(by omega)) -
          (p₀.2 + (Q[us.length - 1]'(by omega)).2) / 2) +
        (1 / 2) * (sgn_x * ((Q[us.length - 1]'(by omega)).2 - p₀.2)) := by ring
    linarith [hShearL]

  have hQx_nonneg : ∀ (idx : ℕ) (hidx : idx < us.length),
      (0 : ℝ) ≤ sgn_x * ((Q[idx]'(Nat.lt_of_lt_of_eq hidx hQlen.symm)).1 - p₀.1) := by
    intro idx hidx
    by_cases h0_eq : idx = 0
    · subst h0_eq; rw [hQ0x]; ring_nf; exact le_rfl
    · by_cases hL_eq : idx = us.length - 1
      · have hqx : (Q[idx]'(Nat.lt_of_lt_of_eq hidx hQlen.symm)).1 = p₀.1 := by
          have hq_eq : (Q[idx]'(Nat.lt_of_lt_of_eq hidx hQlen.symm)) =
              (Q[us.length - 1]'(by omega)) := by congr 1
          rw [hq_eq, hQLx]
        rw [hqx]; ring_nf; exact le_rfl
      · exact le_of_lt (hQIntx ⟨idx, hidx⟩ h0_eq hL_eq)

  have hWInt_1 : ∀ j : Fin (K₁ + 1), j.val ≠ 0 → j.val ≠ K₁ →
      (0 : ℝ) < sgn_x * ((W j).1 - p₀.1) := by
    intro j hj0 hjK
    by_cases hev : j.val % 2 = 0
    · have hidx : j.val / 2 < us.length := by have := j.isLt; omega
      have hj_eq : j = ⟨2 * (j.val / 2), by have := j.isLt; omega⟩ := by
        ext; dsimp only; omega
      rw [hj_eq, hWEven (j.val / 2) hidx]
      have hpos := hQIntx ⟨j.val / 2, hidx⟩ (by dsimp only; omega)
        (by have := j.isLt; dsimp only; omega)
      dsimp only at hpos ⊢
      linarith
    · have hidx1 : j.val / 2 + 1 < us.length := by have := j.isLt; omega
      have hidx : j.val / 2 < us.length := Nat.lt_of_succ_lt hidx1
      have hj_eq : j = ⟨2 * (j.val / 2) + 1, by have := j.isLt; omega⟩ := by
        ext; dsimp only; omega
      rw [hj_eq, hWOdd (j.val / 2) hidx1]
      have hnn0 := hQx_nonneg (j.val / 2) hidx
      have hnn1 := hQx_nonneg (j.val / 2 + 1) hidx1
      have hsum_pos :
          (0 : ℝ) < sgn_x * ((Q[j.val / 2]'(Nat.lt_of_lt_of_eq hidx hQlen.symm)).1 - p₀.1) +
              sgn_x * ((Q[j.val / 2 + 1]'(Nat.lt_of_lt_of_eq hidx1 hQlen.symm)).1 - p₀.1) := by
        by_cases hi0 : j.val / 2 = 0
        · have hp1 := hQIntx ⟨j.val / 2 + 1, hidx1⟩ (by dsimp only; omega) (by dsimp only; omega)
          dsimp only at hp1; linarith
        · have hp0 := hQIntx ⟨j.val / 2, hidx⟩ (by dsimp only; exact hi0) (by dsimp only; omega)
          dsimp only at hp0; linarith
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linarith

  have hWDetP0 : ∀ a : Fin K₁, 0 < det2D (W a.castSucc - p₀) (W a.succ - p₀) := by
    intro a
    by_cases ha0 : a.val = 0
    · have hcs : a.castSucc = 0 := Fin.ext ha0
      have hsc : a.succ = ⟨1, by omega⟩ := Fin.ext (by change a.val + 1 = 1; omega)
      rw [hcs, hsc]
      have hv1_pos : (0 : ℝ) < sgn_x * ((W ⟨1, by omega⟩).1 - p₀.1) :=
        hWInt_1 ⟨1, by omega⟩ (by simp) (by dsimp only; omega)
      have hdet_eq : det2D (W 0 - p₀) (W ⟨1, by omega⟩ - p₀) =
          -(sgn_x * ((W 0).2 - p₀.2)) * (sgn_x * ((W ⟨1, by omega⟩).1 - p₀.1)) := by
        calc det2D (W 0 - p₀) (W ⟨1, by omega⟩ - p₀)
            = -((W 0).2 - p₀.2) * ((W ⟨1, by omega⟩).1 - p₀.1) * 1 := by
                dsimp [det2D]; rw [hW0_1]; ring
          _ = -(sgn_x * ((W 0).2 - p₀.2)) * (sgn_x * ((W ⟨1, by omega⟩).1 - p₀.1)) := by
                rw [← hsgn_sq]; ring
      rw [hdet_eq]; nlinarith
    · by_cases haL : a.val + 1 = K₁
      · have hsc : a.succ = Fin.last K₁ := Fin.ext haL
        have hcs_pos : (0 : ℝ) < sgn_x * ((W a.castSucc).1 - p₀.1) :=
          hWInt_1 a.castSucc ha0 (by dsimp only [Fin.val_castSucc]; omega)
        rw [hsc]
        have hdet_eq : det2D (W a.castSucc - p₀) (W (Fin.last K₁) - p₀) =
            (sgn_x * ((W a.castSucc).1 - p₀.1)) *
              (sgn_x * ((W (Fin.last K₁)).2 - p₀.2)) := by
          calc det2D (W a.castSucc - p₀) (W (Fin.last K₁) - p₀)
              = ((W a.castSucc).1 - p₀.1) * ((W (Fin.last K₁)).2 - p₀.2) * 1 := by
                  dsimp [det2D]; rw [hWLast_1]; ring
            _ = (sgn_x * ((W a.castSucc).1 - p₀.1)) *
                  (sgn_x * ((W (Fin.last K₁)).2 - p₀.2)) := by
                  rw [← hsgn_sq]; ring
        rw [hdet_eq]; exact mul_pos hcs_pos hWLast_2
      · let i := a.val / 2
        have hi1 : i + 1 < us.length := by have := a.isLt; omega
        have hi : i < us.length := Nat.lt_of_succ_lt hi1
        have hdet_i := hPrimalDet ⟨i, by omega⟩
        dsimp only at hdet_i
        by_cases hev : a.val % 2 = 0
        · have hi_pos : i ≠ 0 := by omega
          have hi_notL : i ≠ us.length - 1 := by omega
          have hcs : a.castSucc = ⟨2 * i, by omega⟩ := Fin.ext (by dsimp; omega)
          have hsc : a.succ = ⟨2 * i + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hcs, hsc, hWEven i hi, hWOdd i hi1, hmBotIntMid ⟨i, hi⟩ hi_pos hi_notL]
          have hdet_eq :
              det2D ((((p₀.1 + (Q[i]'(Nat.lt_of_lt_of_eq hi hQlen.symm)).1) / 2,
                  (p₀.2 + (Q[i]'(Nat.lt_of_lt_of_eq hi hQlen.symm)).2) / 2) : ℝ × ℝ) - p₀)
                (((1 / 3 : ℝ) • p₀ +
                  (1 / 3 : ℝ) • (Q[i]'(Nat.lt_of_lt_of_eq hi hQlen.symm)) +
                  (1 / 3 : ℝ) • (Q[i + 1]'(Nat.lt_of_lt_of_eq hi1 hQlen.symm))) - p₀) =
              (1 / 6 : ℝ) * det2D ((Q[i]'(by omega)) - p₀) ((Q[i + 1]'(by omega)) - p₀) := by
            dsimp [det2D]; ring
          rw [hdet_eq]; linarith
        · have hi1_pos : i + 1 ≠ 0 := by omega
          have hi1_notL : i + 1 ≠ us.length - 1 := by have := a.isLt; omega
          have hcs : a.castSucc = ⟨2 * i + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hsc : a.succ = ⟨2 * (i + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hcs, hsc, hWOdd i hi1, hWEven (i + 1) hi1,
            hmBotIntMid ⟨i + 1, hi1⟩ hi1_pos hi1_notL]
          have hdet_eq :
              det2D ((((1 / 3 : ℝ) • p₀ +
                  (1 / 3 : ℝ) • (Q[i]'(Nat.lt_of_lt_of_eq hi hQlen.symm)) +
                  (1 / 3 : ℝ) • (Q[i + 1]'(Nat.lt_of_lt_of_eq hi1 hQlen.symm))) - p₀))
                ((((p₀.1 + (Q[i + 1]'(Nat.lt_of_lt_of_eq hi1 hQlen.symm)).1) / 2,
                  (p₀.2 + (Q[i + 1]'(Nat.lt_of_lt_of_eq hi1 hQlen.symm)).2) / 2) : ℝ × ℝ) - p₀) =
              (1 / 6 : ℝ) * det2D ((Q[i]'(by omega)) - p₀) ((Q[i + 1]'(by omega)) - p₀) := by
            dsimp [det2D]; ring
          rw [hdet_eq]; linarith

  have hWDetQ : ∀ a : Fin K₁, 0 < det2D (W a.castSucc - q_ctr) (W a.succ - q_ctr) := by
    intro a
    let i : Fin (us.length - 1) := ⟨a.val / 2, by have := a.isLt; omega⟩
    have hi1 : i.val + 1 < us.length := by omega
    have hi : i.val < us.length := Nat.lt_of_succ_lt hi1
    obtain ⟨hd_even, hd_odd⟩ := hCoarseQDet i
    by_cases hev : a.val % 2 = 0
    · have hcs : a.castSucc = ⟨2 * i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have hsc : a.succ = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hcs, hsc, hWEven i.val hi, hWOdd i.val hi1]
      exact hd_even
    · have hcs : a.castSucc = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have hsc : a.succ = ⟨2 * (i.val + 1), by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hcs, hsc, hWOdd i.val hi1, hWEven (i.val + 1) hi1]
      exact hd_odd

  obtain ⟨hCoarseDet, hCoarseInter⟩ :=
    s2_lemma p₀ q_ctr sgn_x K₁ W hK₁_2 hsgn hqCtr_x hqCtr_y
      hW0_1 hW0_2 hWLast_1 hWLast_2 hWInt_1 hWDetP0 hWDetQ

  let P_sub : List (ℝ × ℝ) :=
    (List.finRange (K₁ + 1)).flatMap (fun c =>
      (List.finRange (nBlk c)).map (fun j =>
        let g := γBlk c j.castSucc
        (1 - g) • W c +
          g • W ⟨(c.val + 1) % (K₁ + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)⟩))

  obtain ⟨hM3_sub, hDet_sub, hInter_sub, hSeg_sub⟩ :=
    s3_lemma q_ctr (K₁ + 1) W nBlk γBlk hL3 hnBlkPos hγ0 hγLast hγMono hCoarseDet hCoarseInter

  have hPRimSub : P_rim = P_sub := hPRimEq
  have hLenEq : M = P_sub.length := congrArg List.length hPRimSub

  have hGetEq : ∀ (j : ℕ) (hj1 : j < P_rim.length) (hj2 : j < P_sub.length),
      P_rim[j]'hj1 = P_sub[j]'hj2 := by
    intro j hj1 hj2
    have hopt : P_rim[j]? = P_sub[j]? := congrArg (fun X => X[j]?) hPRimSub
    rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at hopt
    exact Option.some.inj hopt

  have hGetIdxSub : ∀ {i j : ℕ} (hi : i < P_sub.length) (hj : j < P_sub.length),
      i = j → P_sub[i]'hi = P_sub[j]'hj := by
    rintro i j hi hj rfl; rfl

  have hM3 : 3 ≤ M := hLenEq ▸ hM3_sub

  have hDet : ∀ r : Fin M,
      0 < det2D ((P_rim[r.val]'r.isLt) - q_ctr)
        ((P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) - q_ctr) := by
    intro r
    let r' : Fin P_sub.length := ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hLenEq⟩
    have h1 := hGetEq r.val r.isLt r'.isLt
    have h2a := hGetEq ((r.val + 1) % M)
      (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
      (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) hLenEq)
    have h2 : P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
        P_sub[(r'.val + 1) % P_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r'.isLt)) := by
      rw [h2a]
      exact hGetIdxSub _ _ (congrArg (fun x => (r.val + 1) % x) hLenEq)
    rw [h1, h2]
    exact hDet_sub r'

  have hInter : ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
      ∀ q ∈ triHull2D (q_ctr, P_rim[r₁.val]'r₁.isLt,
            P_rim[(r₁.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₁.isLt))) ∩
          triHull2D (q_ctr, P_rim[r₂.val]'r₂.isLt,
            P_rim[(r₂.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₂.isLt))),
        q = q_ctr ∨
        ((r₁.val + 1) % M = r₂.val ∧ q ∈ segment ℝ q_ctr (P_rim[r₂.val]'r₂.isLt)) ∨
        ((r₂.val + 1) % M = r₁.val ∧ q ∈ segment ℝ q_ctr (P_rim[r₁.val]'r₁.isLt)) := by
    intro r₁ r₂ hr_ne q ⟨hq₁, hq₂⟩
    let r'₁ : Fin P_sub.length := ⟨r₁.val, Nat.lt_of_lt_of_eq r₁.isLt hLenEq⟩
    let r'₂ : Fin P_sub.length := ⟨r₂.val, Nat.lt_of_lt_of_eq r₂.isLt hLenEq⟩
    have hr'_ne : r'₁ ≠ r'₂ := by
      intro h; apply hr_ne; ext; exact congrArg (fun x : Fin P_sub.length => x.val) h
    have hTriEq : ∀ r : Fin M,
        (q_ctr, P_rim[r.val]'r.isLt,
          P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) =
        (q_ctr, P_sub[r.val]'(Nat.lt_of_lt_of_eq r.isLt hLenEq),
          P_sub[(r.val + 1) % P_sub.length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq r.isLt hLenEq)))) := by
      intro r
      have h1 := hGetEq r.val r.isLt (Nat.lt_of_lt_of_eq r.isLt hLenEq)
      have h2a := hGetEq ((r.val + 1) % M)
        (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
        (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) hLenEq)
      rw [h1, h2a]
      congr 2
      exact hGetIdxSub _ _ (congrArg (fun x => (r.val + 1) % x) hLenEq)
    rw [hTriEq r₁] at hq₁
    rw [hTriEq r₂] at hq₂
    rcases hInter_sub r'₁ r'₂ hr'_ne q ⟨hq₁, hq₂⟩ with hq0 | ⟨hadj, hseg⟩ | ⟨hadj, hseg⟩
    · exact Or.inl hq0
    · right; left
      have hadj' : (r₁.val + 1) % M = r₂.val :=
        (congrArg (fun x => (r₁.val + 1) % x) hLenEq).trans hadj
      rw [hGetEq r₂.val r₂.isLt r'₂.isLt]
      exact ⟨hadj', hseg⟩
    · right; right
      have hadj' : (r₂.val + 1) % M = r₁.val :=
        (congrArg (fun x => (r₂.val + 1) % x) hLenEq).trans hadj
      rw [hGetEq r₁.val r₁.isLt r'₁.isLt]
      exact ⟨hadj', hseg⟩

  have hSegEq :
      (⋃ r : Fin M,
        segment ℝ (P_rim[r.val]'r.isLt)
          (P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) =
      segment ℝ (p₀.1, mBotZOf (us[us.length - 1]'(by omega)))
        (p₀.1, mBotZOf (us[0]'(by omega))) ∪
      (⋃ S ∈ cut2cwLidSectorsP0 p₀ us Q mBotZOf false, segment ℝ S.2.1 S.2.2) := by
    have hLHS :
        (⋃ r : Fin M,
          segment ℝ (P_rim[r.val]'r.isLt)
            (P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) =
        (⋃ r' : Fin P_sub.length,
          segment ℝ (P_sub[r'.val]'r'.isLt)
            (P_sub[(r'.val + 1) % P_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r'.isLt)))) := by
      ext q
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨r, hr⟩
        let r' : Fin P_sub.length := ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hLenEq⟩
        have h1 := hGetEq r.val r.isLt r'.isLt
        have h2a := hGetEq ((r.val + 1) % M)
          (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
          (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) hLenEq)
        have h2 : P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
            P_sub[(r'.val + 1) % P_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r'.isLt)) := by
          rw [h2a]
          exact hGetIdxSub _ _ (congrArg (fun x => (r.val + 1) % x) hLenEq)
        rw [h1, h2] at hr
        exact ⟨r', hr⟩
      · rintro ⟨r', hr'⟩
        let r : Fin M := ⟨r'.val, Nat.lt_of_lt_of_eq r'.isLt hLenEq.symm⟩
        have h1 := hGetEq r.val r.isLt r'.isLt
        have h2a := hGetEq ((r.val + 1) % M)
          (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
          (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) hLenEq)
        have h2 : P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
            P_sub[(r'.val + 1) % P_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r'.isLt)) := by
          rw [h2a]
          exact hGetIdxSub _ _ (congrArg (fun x => (r'.val + 1) % x) hLenEq)
        rw [← h1, ← h2] at hr'
        exact ⟨r, hr'⟩
    rw [hLHS, hSeg_sub, hLidSegEq, ← hWLast_eq, ← hW0_eq]
    ext q
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨c, hq⟩
      by_cases hc : c.val < K₁
      · right
        let a : Fin K₁ := ⟨c.val, hc⟩
        have hcs : c = a.castSucc := Fin.ext rfl
        have hsc : (⟨(c.val + 1) % (K₁ + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)⟩ : Fin (K₁ + 1)) =
            a.succ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hsc, hcs] at hq
        exact ⟨a, hq⟩
      · left
        have hc_last : c = Fin.last K₁ := Fin.ext (by dsimp; have := c.isLt; omega)
        have hsc_0 : (⟨(c.val + 1) % (K₁ + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)⟩ : Fin (K₁ + 1)) =
            0 := Fin.ext (by
              dsimp
              have hc_eq : c.val = K₁ := by have := c.isLt; omega
              rw [hc_eq]
              exact Nat.mod_self _)
        rwa [hsc_0, hc_last] at hq
    · rintro (hq_last | ⟨a, hq_a⟩)
      · refine ⟨Fin.last K₁, ?_⟩
        have hsc_0 : (⟨((Fin.last K₁).val + 1) % (K₁ + 1),
            Nat.mod_lt _ (Nat.zero_lt_of_lt (Fin.last K₁).isLt)⟩ : Fin (K₁ + 1)) = 0 :=
          Fin.ext (Nat.mod_self _)
        rwa [hsc_0]
      · refine ⟨a.castSucc, ?_⟩
        have hsc : (⟨(a.castSucc.val + 1) % (K₁ + 1),
            Nat.mod_lt _ (Nat.zero_lt_of_lt a.castSucc.isLt)⟩ : Fin (K₁ + 1)) = a.succ :=
          Fin.ext (Nat.mod_eq_of_lt (by dsimp; have := a.isLt; omega))
        rwa [hsc]

  exact ⟨hM3, hDet, hInter, hSegEq⟩

