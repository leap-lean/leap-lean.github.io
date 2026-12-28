import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part095
import Submission.ConwayDiagram.ZeroHandle.Part146

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2cw_recentered_star_polygon_eq (p₀ q_ctr : ℝ × ℝ) (sgn_x : ℝ)
    (K₁ : ℕ) (V : Fin (K₁ + 1) → ℝ × ℝ)
    (P_rim : List (ℝ × ℝ)) :
    2 ≤ K₁ →
    3 ≤ P_rim.length →
    (sgn_x = 1 ∨ sgn_x = -1) →
    0 < sgn_x * (q_ctr.1 - p₀.1) →
    q_ctr.2 = p₀.2 →
    (V 0).1 = p₀.1 →
    sgn_x * ((V 0).2 - p₀.2) < 0 →
    (V (Fin.last K₁)).1 = p₀.1 →
    0 < sgn_x * ((V (Fin.last K₁)).2 - p₀.2) →
    (∀ j : Fin (K₁ + 1), j.val ≠ 0 → j.val ≠ K₁ → 0 < sgn_x * ((V j).1 - p₀.1)) →
    (∀ a : Fin K₁, 0 < det2D (V a.castSucc - p₀) (V a.succ - p₀)) →
    (∀ a : Fin K₁, 0 < det2D (V a.castSucc - q_ctr) (V a.succ - q_ctr)) →
    ((⋃ r : Fin P_rim.length,
        segment ℝ (P_rim[r.val]'r.isLt)
          (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) =
      segment ℝ (V (Fin.last K₁)) (V 0) ∪
        (⋃ a : Fin K₁, segment ℝ (V a.castSucc) (V a.succ))) →
    (∀ r : Fin P_rim.length,
      0 < det2D ((P_rim[r.val]'r.isLt) - q_ctr)
        ((P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) - q_ctr)) →
    (∀ r : Fin P_rim.length, ∀ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      cut2cwStarGauge q_ctr P_rim
        (α₀ • q_ctr + α₁ • (P_rim[r.val]'r.isLt) +
          α₂ • (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) =
        α₁ + α₂) →
    (⋃ a : Fin K₁, triHull2D (p₀, V a.castSucc, V a.succ)) =
      (⋃ r : Fin P_rim.length,
        triHull2D (q_ctr, P_rim[r.val]'r.isLt,
          P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) :=
by
  intro hK1 hM3 hsgn hq_x hq_y hV0_x hV0_y hVL_x hVL_y hVint hVDetP0 hVDetQ hBdryEq hPDet hPGauge
  let M : ℕ := P_rim.length
  let P : Fin M → ℝ × ℝ := fun r => P_rim[r.val]'r.isLt
  let Pnxt : Fin M → ℝ × ℝ := fun r =>
    P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
  let D₁ : Set (ℝ × ℝ) := ⋃ a : Fin K₁, triHull2D (p₀, V a.castSucc, V a.succ)
  let D₂ : Set (ℝ × ℝ) := ⋃ r : Fin M, triHull2D (q_ctr, P r, Pnxt r)
  let B_rim : Set (ℝ × ℝ) := ⋃ r : Fin M, segment ℝ (P r) (Pnxt r)
  change D₁ = D₂

  have hsgn_sq : sgn_x * sgn_x = 1 := by
    rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_ne : sgn_x ≠ 0 := by
    rcases hsgn with rfl | rfl <;> norm_num
  have hGetEqP : ∀ {i j : ℕ} (hi : i < M) (hj : j < M), i = j → P_rim[i]'hi = P_rim[j]'hj := by
    rintro i j hi hj rfl
    rfl

  
  have hTriHullBary : ∀ (A B C q : ℝ × ℝ),
      q ∈ triHull2D (A, B, C) ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          q = α₀ • A + α₁ • B + α₂ • C := by
    intro A B C q
    constructor
    · intro hq
      let BSet : Set (ℝ × ℝ) :=
        {z | ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          z = α₀ • A + α₁ • B + α₂ • C}
      have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ BSet := by
        rintro x (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ BSet := by
        rintro x ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
               y ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, rfl⟩ a c ha hc hac
        refine ⟨a * α₀ + c * β₀, a * α₁ + c * β₁, a * α₂ + c * β₂,
          add_nonneg (mul_nonneg ha hα₀) (mul_nonneg hc hβ₀),
          add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hc hβ₁),
          add_nonneg (mul_nonneg ha hα₂) (mul_nonneg hc hβ₂),
          by linear_combination a * hα + c * hβ + hac, ?_⟩
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          ring
      exact convexHull_min hSub hConv hq
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
      have hH_conv : Convex ℝ (triHull2D (A, B, C)) := convex_convexHull ℝ _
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
        let w : ℝ × ℝ := (α₁ / (α₁ + α₂)) • B + (α₂ / (α₁ + α₂)) • C
        have hw_mem : w ∈ triHull2D (A, B, C) :=
          hH_conv hB hC (div_nonneg hα₁ (le_of_lt h12_pos))
            (div_nonneg hα₂ (le_of_lt h12_pos)) (by field_simp)
        have hEq : α₀ • A + α₁ • B + α₂ • C = α₀ • A + (α₁ + α₂) • w := by
          dsimp only [w]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp <;> ring
        rw [hEq]
        exact hH_conv hA hw_mem hα₀ (le_of_lt h12_pos) (by linarith)

  have hSegIff : ∀ (A B q : ℝ × ℝ),
      q ∈ segment ℝ A B ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ q = (1 - s) • A + s • B := by
    intro A B q
    constructor
    · rintro ⟨a, c, ha, hc, hac, rfl⟩
      refine ⟨c, hc, by linarith, ?_⟩
      have ha_eq : a = 1 - c := by linarith
      subst ha_eq; rfl
    · rintro ⟨s, hs0, hs1, rfl⟩
      exact ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩

  have hCramerDecomp : ∀ {A B C : ℝ × ℝ} (q : ℝ × ℝ),
      det2D (B - A) (C - A) ≠ 0 →
      q - A = (det2D (q - A) (C - A) / det2D (B - A) (C - A)) • (B - A) +
              (det2D (B - A) (q - A) / det2D (B - A) (C - A)) • (C - A) ∧
      q = (1 - det2D (q - A) (C - A) / det2D (B - A) (C - A) -
               det2D (B - A) (q - A) / det2D (B - A) (C - A)) • A +
          (det2D (q - A) (C - A) / det2D (B - A) (C - A)) • B +
          (det2D (B - A) (q - A) / det2D (B - A) (C - A)) • C := by
    intro A B C q hΔ
    have h1 : q - A = (det2D (q - A) (C - A) / det2D (B - A) (C - A)) • (B - A) +
        (det2D (B - A) (q - A) / det2D (B - A) (C - A)) • (C - A) := by
      have hm1 : (q.1 - A.1) * det2D (B - A) (C - A) =
          det2D (q - A) (C - A) * (B.1 - A.1) + det2D (B - A) (q - A) * (C.1 - A.1) := by
        dsimp [det2D]; ring
      have hm2 : (q.2 - A.2) * det2D (B - A) (C - A) =
          det2D (q - A) (C - A) * (B.2 - A.2) + det2D (B - A) (q - A) * (C.2 - A.2) := by
        dsimp [det2D]; ring
      ext
      · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        calc q.1 - A.1
            = ((q.1 - A.1) * det2D (B - A) (C - A)) / det2D (B - A) (C - A) :=
                (mul_div_cancel_right₀ _ hΔ).symm
          _ = (det2D (q - A) (C - A) * (B.1 - A.1) + det2D (B - A) (q - A) * (C.1 - A.1)) /
                det2D (B - A) (C - A) := by rw [hm1]
          _ = (det2D (q - A) (C - A) / det2D (B - A) (C - A)) * (B.1 - A.1) +
                (det2D (B - A) (q - A) / det2D (B - A) (C - A)) * (C.1 - A.1) := by ring
      · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        calc q.2 - A.2
            = ((q.2 - A.2) * det2D (B - A) (C - A)) / det2D (B - A) (C - A) :=
                (mul_div_cancel_right₀ _ hΔ).symm
          _ = (det2D (q - A) (C - A) * (B.2 - A.2) + det2D (B - A) (q - A) * (C.2 - A.2)) /
                det2D (B - A) (C - A) := by rw [hm2]
          _ = (det2D (q - A) (C - A) / det2D (B - A) (C - A)) * (B.2 - A.2) +
                (det2D (B - A) (q - A) / det2D (B - A) (C - A)) * (C.2 - A.2) := by ring
    refine ⟨h1, ?_⟩
    have h2 : (1 - det2D (q - A) (C - A) / det2D (B - A) (C - A) -
        det2D (B - A) (q - A) / det2D (B - A) (C - A)) • A +
        (det2D (q - A) (C - A) / det2D (B - A) (C - A)) • B +
        (det2D (B - A) (q - A) / det2D (B - A) (C - A)) • C =
        A + ((det2D (q - A) (C - A) / det2D (B - A) (C - A)) • (B - A) +
          (det2D (B - A) (q - A) / det2D (B - A) (C - A)) • (C - A)) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    rw [h2, ← h1, add_sub_cancel]

  have hCramerCoeffs : ∀ {A B C q : ℝ × ℝ} {α₀ α₁ α₂ : ℝ},
      det2D (B - A) (C - A) ≠ 0 →
      α₀ + α₁ + α₂ = 1 →
      q = α₀ • A + α₁ • B + α₂ • C →
      det2D (q - A) (C - A) / det2D (B - A) (C - A) = α₁ ∧
      det2D (B - A) (q - A) / det2D (B - A) (C - A) = α₂ := by
    intro A B C q α₀ α₁ α₂ hΔ hsum hq
    have hqA : q - A = α₁ • (B - A) + α₂ • (C - A) := by
      rw [hq]
      have hα₀ : α₀ = 1 - α₁ - α₂ := by linarith
      rw [hα₀]
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hd1 : det2D (q - A) (C - A) = α₁ * det2D (B - A) (C - A) := by
      rw [hqA]; dsimp [det2D]; ring
    have hd2 : det2D (B - A) (q - A) = α₂ * det2D (B - A) (C - A) := by
      rw [hqA]; dsimp [det2D]; ring
    exact ⟨by rw [hd1]; field_simp [hΔ], by rw [hd2]; field_simp [hΔ]⟩

  have hContDetL : ∀ (A W : ℝ × ℝ), Continuous (fun q : ℝ × ℝ => det2D (q - A) W) := by
    intro A W
    change Continuous (fun q : ℝ × ℝ => (q.1 - A.1) * W.2 - (q.2 - A.2) * W.1)
    exact ((continuous_fst.sub continuous_const).mul continuous_const).sub
      ((continuous_snd.sub continuous_const).mul continuous_const)

  have hContDetR : ∀ (A W : ℝ × ℝ), Continuous (fun q : ℝ × ℝ => det2D W (q - A)) := by
    intro A W
    change Continuous (fun q : ℝ × ℝ => W.1 * (q.2 - A.2) - W.2 * (q.1 - A.1))
    exact (continuous_const.mul (continuous_snd.sub continuous_const)).sub
      (continuous_const.mul (continuous_fst.sub continuous_const))

  have hClosedTri : ∀ (A B C : ℝ × ℝ), IsClosed (triHull2D (A, B, C)) := by
    intro A B C
    let φ : ℝ × ℝ → ℝ × ℝ := fun p =>
      (1 - p.1) • A + p.1 • ((1 - p.2) • B + p.2 • C)
    have hCont : Continuous φ := by
      change Continuous (fun p : ℝ × ℝ =>
        ((1 - p.1) * A.1 + p.1 * ((1 - p.2) * B.1 + p.2 * C.1),
         (1 - p.1) * A.2 + p.1 * ((1 - p.2) * B.2 + p.2 * C.2)))
      refine Continuous.prodMk ?_ ?_
      · exact (((continuous_const.sub continuous_fst).mul continuous_const).add
          (continuous_fst.mul (((continuous_const.sub continuous_snd).mul continuous_const).add
            (continuous_snd.mul continuous_const))))
      · exact (((continuous_const.sub continuous_fst).mul continuous_const).add
          (continuous_fst.mul (((continuous_const.sub continuous_snd).mul continuous_const).add
            (continuous_snd.mul continuous_const))))
    let K₀ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hCompK₀ : IsCompact K₀ := isCompact_Icc.prod isCompact_Icc
    have hImg : φ '' K₀ = triHull2D (A, B, C) := by
      ext q
      rw [hTriHullBary]
      constructor
      · rintro ⟨⟨t, s⟩, ⟨⟨ht0, ht1⟩, ⟨hs0, hs1⟩⟩, rfl⟩
        refine ⟨1 - t, t * (1 - s), t * s, by linarith,
          mul_nonneg ht0 (by linarith), mul_nonneg ht0 hs0, by ring, ?_⟩
        dsimp only [φ]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          ring
      · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
        by_cases h12 : α₁ + α₂ = 0
        · have h1 : α₁ = 0 := by linarith
          have h2 : α₂ = 0 := by linarith
          have h0 : α₀ = 1 := by linarith
          refine ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
          rw [h0, h1, h2]
          dsimp only [φ]
          ext <;> simp
        · have h12_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
          have h12_ne : α₁ + α₂ ≠ 0 := ne_of_gt h12_pos
          have hs_le1 : α₂ / (α₁ + α₂) ≤ 1 := by
            have hdiff : 1 - α₂ / (α₁ + α₂) = α₁ / (α₁ + α₂) := by field_simp [h12_ne]; ring
            have hnn : 0 ≤ α₁ / (α₁ + α₂) := div_nonneg hα₁ (le_of_lt h12_pos)
            linarith
          refine ⟨(α₁ + α₂, α₂ / (α₁ + α₂)),
            ⟨⟨le_of_lt h12_pos, by linarith⟩, ⟨div_nonneg hα₂ (le_of_lt h12_pos), hs_le1⟩⟩, ?_⟩
          have hα₀_eq : α₀ = 1 - (α₁ + α₂) := by linarith
          rw [hα₀_eq]
          dsimp only [φ]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp [h12_ne] <;> ring
    rw [← hImg]
    exact (hCompK₀.image hCont).isClosed

  have hClosedD1 : IsClosed D₁ :=
    isClosed_iUnion_of_finite (fun a => hClosedTri p₀ (V a.castSucc) (V a.succ))
  have hClosedD2 : IsClosed D₂ :=
    isClosed_iUnion_of_finite (fun r => hClosedTri q_ctr (P r) (Pnxt r))

  have hBdrySubD2 : B_rim ⊆ D₂ := by
    intro q hq
    rcases Set.mem_iUnion.mp hq with ⟨r, hr⟩
    refine Set.mem_iUnion.mpr ⟨r, ?_⟩
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) hr

  let y₀ : ℝ := sgn_x * ((V 0).2 - p₀.2)
  let y_last : ℝ := sgn_x * ((V (Fin.last K₁)).2 - p₀.2)
  have hy₀_neg : y₀ < 0 := hV0_y
  have hyL_pos : 0 < y_last := hVL_y
  have hV0_2_eq : (V 0).2 = p₀.2 + sgn_x * y₀ := by
    dsimp only [y₀]
    calc (V 0).2 = p₀.2 + (sgn_x * sgn_x) * ((V 0).2 - p₀.2) := by rw [hsgn_sq]; ring
      _ = p₀.2 + sgn_x * (sgn_x * ((V 0).2 - p₀.2)) := by ring
  have hVL_2_eq : (V (Fin.last K₁)).2 = p₀.2 + sgn_x * y_last := by
    dsimp only [y_last]
    calc (V (Fin.last K₁)).2 = p₀.2 + (sgn_x * sgn_x) * ((V (Fin.last K₁)).2 - p₀.2) := by
          rw [hsgn_sq]; ring
      _ = p₀.2 + sgn_x * (sgn_x * ((V (Fin.last K₁)).2 - p₀.2)) := by ring

  have hp0_mem_vert : p₀ ∈ segment ℝ (V (Fin.last K₁)) (V 0) := by
    rw [hSegIff]
    have hden_pos : 0 < y_last - y₀ := by linarith
    have hden_ne : y_last - y₀ ≠ 0 := ne_of_gt hden_pos
    have hs_le1 : y_last / (y_last - y₀) ≤ 1 := by
      have hdiff : 1 - y_last / (y_last - y₀) = (-y₀) / (y_last - y₀) := by
        field_simp [hden_ne]; ring
      have hnn : 0 ≤ (-y₀) / (y_last - y₀) := div_nonneg (by linarith) (le_of_lt hden_pos)
      linarith
    refine ⟨y_last / (y_last - y₀), div_nonneg (le_of_lt hyL_pos) (le_of_lt hden_pos), hs_le1, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hVL_x, hV0_x]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hVL_2_eq, hV0_2_eq]
      field_simp [hden_ne]
      ring

  have hVertSubBdry : segment ℝ (V (Fin.last K₁)) (V 0) ⊆ B_rim := by
    intro q hq
    change q ∈ ⋃ r : Fin P_rim.length, segment ℝ (P r) (Pnxt r)
    rw [hBdryEq]
    exact Or.inl hq
  have hSegP0V0 : segment ℝ p₀ (V 0) ⊆ B_rim :=
    ((convex_segment (V (Fin.last K₁)) (V 0)).segment_subset
      hp0_mem_vert (right_mem_segment ℝ _ _)).trans hVertSubBdry
  have hSegP0VL : segment ℝ p₀ (V (Fin.last K₁)) ⊆ B_rim :=
    ((convex_segment (V (Fin.last K₁)) (V 0)).segment_subset
      hp0_mem_vert (left_mem_segment ℝ _ _)).trans hVertSubBdry

  have hBdrySubD1 : B_rim ⊆ D₁ := by
    intro q hq
    have hq' : q ∈ segment ℝ (V (Fin.last K₁)) (V 0) ∪
        (⋃ a : Fin K₁, segment ℝ (V a.castSucc) (V a.succ)) := by
      rwa [← hBdryEq]
    rcases hq' with hq_vert | hq_edges
    · rcases (hSegIff _ _ _).mp hq_vert with ⟨s, hs0, hs1, rfl⟩
      let y_q : ℝ := (1 - s) * y_last + s * y₀
      have hy_lo : y₀ ≤ y_q := by
        have : y_q - y₀ = (1 - s) * (y_last - y₀) := by dsimp [y_q]; ring
        nlinarith
      have hy_hi : y_q ≤ y_last := by
        have : y_last - y_q = s * (y_last - y₀) := by dsimp [y_q]; ring
        nlinarith
      rcases le_or_gt 0 y_q with hy_nn | hy_neg
      · let lam : ℝ := y_q / y_last
        have hyL_ne : y_last ≠ 0 := ne_of_gt hyL_pos
        have hlam0 : 0 ≤ lam := div_nonneg hy_nn (le_of_lt hyL_pos)
        have hlam1 : lam ≤ 1 := by
          have hdiff : 1 - lam = (y_last - y_q) / y_last := by
            dsimp [lam]; field_simp [hyL_ne]
          have hnn : 0 ≤ (y_last - y_q) / y_last := div_nonneg (by linarith) (le_of_lt hyL_pos)
          linarith
        let a_last : Fin K₁ := ⟨K₁ - 1, by omega⟩
        have ha_succ : a_last.succ = Fin.last K₁ := by
          ext; dsimp [a_last, Fin.last]; omega
        refine Set.mem_iUnion.mpr ⟨a_last, ?_⟩
        rw [ha_succ, hTriHullBary]
        refine ⟨1 - lam, 0, lam, by linarith, le_rfl, hlam0, by ring, ?_⟩
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hVL_x, hV0_x]
          ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hVL_2_eq, hV0_2_eq]
          dsimp only [lam, y_q]
          field_simp [hyL_ne]
          ring
      · let lam : ℝ := (-y_q) / (-y₀)
        have hny0_pos : 0 < -y₀ := by linarith
        have hny0_ne : y₀ ≠ 0 := ne_of_lt hy₀_neg
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hny0_pos)
        have hlam1 : lam ≤ 1 := by
          have hdiff : 1 - lam = (y_q - y₀) / (-y₀) := by
            dsimp [lam]; field_simp [hny0_ne]; ring
          have hnn : 0 ≤ (y_q - y₀) / (-y₀) := div_nonneg (by linarith) (le_of_lt hny0_pos)
          linarith
        let a₀ : Fin K₁ := ⟨0, by omega⟩
        have ha_cs : a₀.castSucc = 0 := Fin.ext rfl
        refine Set.mem_iUnion.mpr ⟨a₀, ?_⟩
        rw [ha_cs, hTriHullBary]
        refine ⟨1 - lam, lam, 0, by linarith, hlam0, le_rfl, by ring, ?_⟩
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hVL_x, hV0_x]
          ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hVL_2_eq, hV0_2_eq]
          dsimp only [lam, y_q]
          field_simp [hny0_ne]
          ring
    · rcases Set.mem_iUnion.mp hq_edges with ⟨a, ha⟩
      refine Set.mem_iUnion.mpr ⟨a, ?_⟩
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) ha

  
  have hPreconnOfPairConn : ∀ {E : Set (ℝ × ℝ)},
      (∀ a ∈ E, ∀ b ∈ E, ∃ K ⊆ E, IsPreconnected K ∧ a ∈ K ∧ b ∈ K) →
      IsPreconnected E := by
    intro E hPair u v hu hv hEuv ⟨a, haE, hau⟩ ⟨b, hbE, hbv⟩
    obtain ⟨K, hKE, hKP, haK, hbK⟩ := hPair a haE b hbE
    obtain ⟨z, hzK, hzuv⟩ :=
      hKP u v hu hv (hKE.trans hEuv) ⟨a, haK, hau⟩ ⟨b, hbK, hbv⟩
    exact ⟨z, hKE hzK, hzuv⟩

  let X : Set (ℝ × ℝ) := {q | q ≠ q_ctr}
  have hPreconnX : IsPreconnected X := by
    refine hPreconnOfPairConn ?_
    intro a ha b hb
    by_cases hq_ab : q_ctr ∈ segment ℝ a b
    · rcases (hSegIff a b q_ctr).mp hq_ab with ⟨t, ht0, ht1, hq_t⟩
      have ht_ne0 : t ≠ 0 := by
        rintro rfl
        apply ha
        simpa using hq_t.symm
      have ht_ne1 : t ≠ 1 := by
        rintro rfl
        apply hb
        simpa using hq_t.symm
      have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_ne0)
      have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht_ne1
      let v : ℝ × ℝ := a - q_ctr
      have hv_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
        by_contra hle
        rw [not_lt] at hle
        have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
        have hv2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
        apply ha
        ext
        · dsimp [v] at hv1; linarith
        · dsimp [v] at hv2; linarith
      let z_perp : ℝ × ℝ := (q_ctr.1 - v.2, q_ctr.2 + v.1)
      have hnot_az : q_ctr ∉ segment ℝ a z_perp := by
        intro hmem
        rcases (hSegIff a z_perp q_ctr).mp hmem with ⟨s, hs0, hs1, hq_s⟩
        have eq1 : (1 - s) * v.1 - s * v.2 = 0 := by
          have h := congrArg Prod.fst hq_s
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, z_perp, v,
            Prod.fst_sub, Prod.snd_sub] at h ⊢
          linarith
        have eq2 : (1 - s) * v.2 + s * v.1 = 0 := by
          have h := congrArg Prod.snd hq_s
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, z_perp, v,
            Prod.fst_sub, Prod.snd_sub] at h ⊢
          linarith
        have hprod : ((1 - s) ^ 2 + s ^ 2) * (v.1 ^ 2 + v.2 ^ 2) = 0 := by
          calc ((1 - s) ^ 2 + s ^ 2) * (v.1 ^ 2 + v.2 ^ 2)
              = ((1 - s) * v.1 - s * v.2) ^ 2 + ((1 - s) * v.2 + s * v.1) ^ 2 := by ring
            _ = 0 := by rw [eq1, eq2]; ring
        have hs_pos : 0 < (1 - s) ^ 2 + s ^ 2 := by
          have : 1 + (1 - 2 * s) ^ 2 = 2 * ((1 - s) ^ 2 + s ^ 2) := by ring
          nlinarith [sq_nonneg (1 - 2 * s)]
        nlinarith [mul_pos hs_pos hv_pos]
      have hnot_zb : q_ctr ∉ segment ℝ z_perp b := by
        intro hmem
        rcases (hSegIff z_perp b q_ctr).mp hmem with ⟨s, hs0, hs1, hq_s⟩
        have htb1 : t * (b.1 - q_ctr.1) = -(1 - t) * v.1 := by
          have h := congrArg Prod.fst hq_t
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h
          dsimp [v]; linarith
        have htb2 : t * (b.2 - q_ctr.2) = -(1 - t) * v.2 := by
          have h := congrArg Prod.snd hq_t
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h
          dsimp [v]; linarith
        have hs_b1 : (1 - s) * (-v.2) + s * (b.1 - q_ctr.1) = 0 := by
          have h := congrArg Prod.fst hq_s
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, z_perp] at h
          linarith
        have hs_b2 : (1 - s) * v.1 + s * (b.2 - q_ctr.2) = 0 := by
          have h := congrArg Prod.snd hq_s
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, z_perp] at h
          linarith
        have eq1 : -(t * (1 - s)) * v.2 - s * (1 - t) * v.1 = 0 := by
          calc -(t * (1 - s)) * v.2 - s * (1 - t) * v.1
              = t * ((1 - s) * (-v.2) + s * (b.1 - q_ctr.1)) -
                  s * (t * (b.1 - q_ctr.1) - (-(1 - t) * v.1)) := by ring
            _ = 0 := by rw [hs_b1, htb1]; ring
        have eq2 : t * (1 - s) * v.1 - s * (1 - t) * v.2 = 0 := by
          calc t * (1 - s) * v.1 - s * (1 - t) * v.2
              = t * ((1 - s) * v.1 + s * (b.2 - q_ctr.2)) -
                  s * (t * (b.2 - q_ctr.2) - (-(1 - t) * v.2)) := by ring
            _ = 0 := by rw [hs_b2, htb2]; ring
        have hprod : (t ^ 2 * (1 - s) ^ 2 + s ^ 2 * (1 - t) ^ 2) * (v.1 ^ 2 + v.2 ^ 2) = 0 := by
          calc (t ^ 2 * (1 - s) ^ 2 + s ^ 2 * (1 - t) ^ 2) * (v.1 ^ 2 + v.2 ^ 2)
              = (-(t * (1 - s)) * v.2 - s * (1 - t) * v.1) ^ 2 +
                  (t * (1 - s) * v.1 - s * (1 - t) * v.2) ^ 2 := by ring
            _ = 0 := by rw [eq1, eq2]; ring
        have hcoeff_pos : 0 < t ^ 2 * (1 - s) ^ 2 + s ^ 2 * (1 - t) ^ 2 := by
          rcases eq_or_lt_of_le hs0 with rfl | hs_pos
          · have : 0 < t ^ 2 := sq_pos_of_pos ht_pos
            nlinarith [sq_nonneg (0 * (1 - t))]
          · have hst : 0 < s * (1 - t) := mul_pos hs_pos (by linarith)
            have : 0 < (s * (1 - t)) ^ 2 := sq_pos_of_pos hst
            nlinarith [sq_nonneg (t * (1 - s))]
        nlinarith [mul_pos hcoeff_pos hv_pos]
      refine ⟨segment ℝ a z_perp ∪ segment ℝ z_perp b, ?_,
        IsPreconnected.union z_perp (right_mem_segment ℝ a z_perp) (left_mem_segment ℝ z_perp b)
          (convex_segment a z_perp).isPreconnected (convex_segment z_perp b).isPreconnected,
        Or.inl (left_mem_segment ℝ a z_perp), Or.inr (right_mem_segment ℝ z_perp b)⟩
      rintro w (hw1 | hw2) rfl
      · exact hnot_az hw1
      · exact hnot_zb hw2
    · refine ⟨segment ℝ a b, ?_, (convex_segment a b).isPreconnected,
        left_mem_segment ℝ a b, right_mem_segment ℝ a b⟩
      rintro w hw rfl
      exact hq_ab hw

  let C_cone : Fin M → Set (ℝ × ℝ) := fun r =>
    {q | 0 ≤ det2D (q - q_ctr) (Pnxt r - q_ctr) ∧ 0 ≤ det2D (P r - q_ctr) (q - q_ctr)}
  have hClosedC : ∀ r : Fin M, IsClosed (C_cone r) := fun r =>
    (isClosed_le continuous_const (hContDetL q_ctr (Pnxt r - q_ctr))).inter
      (isClosed_le continuous_const (hContDetR q_ctr (P r - q_ctr)))
  let C_all : Set (ℝ × ℝ) := ⋃ r : Fin M, C_cone r
  have hClosedCall : IsClosed C_all := isClosed_iUnion_of_finite hClosedC
  let S_punct : Set (ℝ × ℝ) := C_all ∩ X

  have hRayWedge : ∀ (r' : Fin M) {c : ℝ}, 0 < c →
      ∃ W ⊆ S_punct, IsOpen W ∧ q_ctr + c • (P r' - q_ctr) ∈ W := by
    intro r' c hc
    let r_prev : Fin M := ⟨(r'.val + M - 1) % M, Nat.mod_lt _ (by omega)⟩
    have hprev_nxt : (r_prev.val + 1) % M = r'.val := by
      dsimp only [r_prev]
      by_cases hr0 : r'.val = 0
      · have h1 : (r'.val + M - 1) % M = M - 1 := by
          rw [hr0, zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1, show M - 1 + 1 = M from by omega, Nat.mod_self, hr0]
      · have h1 : r'.val + M - 1 = (r'.val - 1) + M := by omega
        have h2 : ((r'.val - 1) + M) % M = r'.val - 1 := by
          rw [Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by have := r'.isLt; omega)
        rw [h1, h2, show r'.val - 1 + 1 = r'.val from by omega, Nat.mod_eq_of_lt r'.isLt]
    have hPnxt_prev : Pnxt r_prev = P r' := hGetEqP _ _ hprev_nxt
    let W : Set (ℝ × ℝ) :=
      {w | 0 < det2D (w - q_ctr) (Pnxt r' - q_ctr) ∧
           0 < det2D (P r_prev - q_ctr) (w - q_ctr)}
    have hOpenW : IsOpen W :=
      (isOpen_lt continuous_const (hContDetL q_ctr (Pnxt r' - q_ctr))).inter
        (isOpen_lt continuous_const (hContDetR q_ctr (P r_prev - q_ctr)))
    have hzW : q_ctr + c • (P r' - q_ctr) ∈ W := by
      refine ⟨?_, ?_⟩
      · have hd : det2D ((q_ctr + c • (P r' - q_ctr)) - q_ctr) (Pnxt r' - q_ctr) =
            c * det2D (P r' - q_ctr) (Pnxt r' - q_ctr) := by
          rw [add_sub_cancel_left]; dsimp [det2D]; ring
        rw [hd]
        exact mul_pos hc (hPDet r')
      · have hd : det2D (P r_prev - q_ctr) ((q_ctr + c • (P r' - q_ctr)) - q_ctr) =
            c * det2D (P r_prev - q_ctr) (Pnxt r_prev - q_ctr) := by
          rw [add_sub_cancel_left, ← hPnxt_prev]; dsimp [det2D]; ring
        rw [hd]
        exact mul_pos hc (hPDet r_prev)
    have hWS : W ⊆ S_punct := by
      rintro w ⟨hw1, hw2⟩
      have hw_ne : w ≠ q_ctr := by
        rintro rfl
        simp [det2D] at hw1
      refine ⟨?_, hw_ne⟩
      rcases le_or_gt 0 (det2D (P r' - q_ctr) (w - q_ctr)) with hge | hlt
      · exact Set.mem_iUnion.mpr ⟨r', le_of_lt hw1, hge⟩
      · refine Set.mem_iUnion.mpr ⟨r_prev, ?_, le_of_lt hw2⟩
        rw [hPnxt_prev]
        have hskew : det2D (w - q_ctr) (P r' - q_ctr) = -det2D (P r' - q_ctr) (w - q_ctr) := by
          dsimp [det2D]; ring
        linarith
    exact ⟨W, hWS, hOpenW, hzW⟩

  have hOpenSpunct : IsOpen S_punct := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨hzC, hzX⟩
    rcases Set.mem_iUnion.mp hzC with ⟨r, hz_r1, hz_r2⟩
    have hΔ_pos : 0 < det2D (P r - q_ctr) (Pnxt r - q_ctr) := hPDet r
    have hΔ_ne : det2D (P r - q_ctr) (Pnxt r - q_ctr) ≠ 0 := ne_of_gt hΔ_pos
    let c₁ : ℝ := det2D (z - q_ctr) (Pnxt r - q_ctr) / det2D (P r - q_ctr) (Pnxt r - q_ctr)
    let c₂ : ℝ := det2D (P r - q_ctr) (z - q_ctr) / det2D (P r - q_ctr) (Pnxt r - q_ctr)
    have hc1_nn : 0 ≤ c₁ := div_nonneg hz_r1 (le_of_lt hΔ_pos)
    have hc2_nn : 0 ≤ c₂ := div_nonneg hz_r2 (le_of_lt hΔ_pos)
    have hz_decomp : z - q_ctr = c₁ • (P r - q_ctr) + c₂ • (Pnxt r - q_ctr) :=
      (hCramerDecomp z hΔ_ne).1
    rcases eq_or_lt_of_le hc1_nn with hc1_zero | hc1_pos
    · have hc2_pos : 0 < c₂ := by
        rcases eq_or_lt_of_le hc2_nn with hc2_zero | hc2_pos
        · exfalso
          apply hzX
          have hz0 : z - q_ctr = 0 := by rw [hz_decomp, ← hc1_zero, ← hc2_zero]; simp
          exact sub_eq_zero.mp hz0
        · exact hc2_pos
      let r_nxt : Fin M := ⟨(r.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩
      have hz_eq : z = q_ctr + c₂ • (P r_nxt - q_ctr) := by
        have hP : P r_nxt = Pnxt r := rfl
        rw [hP]
        calc z = q_ctr + (z - q_ctr) := (add_sub_cancel _ _).symm
          _ = q_ctr + c₂ • (Pnxt r - q_ctr) := by rw [hz_decomp, ← hc1_zero, zero_smul, zero_add]
      rw [hz_eq]
      exact hRayWedge r_nxt hc2_pos
    · rcases eq_or_lt_of_le hc2_nn with hc2_zero | hc2_pos
      · have hz_eq : z = q_ctr + c₁ • (P r - q_ctr) := by
          calc z = q_ctr + (z - q_ctr) := (add_sub_cancel _ _).symm
            _ = q_ctr + c₁ • (P r - q_ctr) := by rw [hz_decomp, ← hc2_zero, zero_smul, add_zero]
        rw [hz_eq]
        exact hRayWedge r hc1_pos
      · let W : Set (ℝ × ℝ) :=
          {w | 0 < det2D (w - q_ctr) (Pnxt r - q_ctr) ∧
               0 < det2D (P r - q_ctr) (w - q_ctr)}
        have hOpenW : IsOpen W :=
          (isOpen_lt continuous_const (hContDetL q_ctr (Pnxt r - q_ctr))).inter
            (isOpen_lt continuous_const (hContDetR q_ctr (P r - q_ctr)))
        have hzW : z ∈ W := by
          have hd1_pos : 0 < det2D (z - q_ctr) (Pnxt r - q_ctr) :=
            (div_pos_iff_of_pos_right hΔ_pos).mp hc1_pos
          have hd2_pos : 0 < det2D (P r - q_ctr) (z - q_ctr) :=
            (div_pos_iff_of_pos_right hΔ_pos).mp hc2_pos
          exact ⟨hd1_pos, hd2_pos⟩
        have hWS : W ⊆ S_punct := by
          rintro w ⟨hw1, hw2⟩
          have hw_ne : w ≠ q_ctr := by
            rintro rfl
            simp [det2D] at hw1
          exact ⟨Set.mem_iUnion.mpr ⟨r, le_of_lt hw1, le_of_lt hw2⟩, hw_ne⟩
        exact ⟨W, hWS, hOpenW, hzW⟩

  let r₀ : Fin M := ⟨0, by omega⟩
  have hConeUniv : ∀ q : ℝ × ℝ, ∃ r : Fin M, q ∈ C_cone r := by
    have hX_sub : X ⊆ S_punct := by
      have hDisjOr := (isPreconnected_iff_subset_of_disjoint.mp hPreconnX)
        S_punct (C_allᶜ) hOpenSpunct (isOpen_compl_iff.mpr hClosedCall)
        (by
          intro x hx
          by_cases hxC : x ∈ C_all
          · exact Or.inl ⟨hxC, hx⟩
          · exact Or.inr hxC)
        (by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, ⟨hxC, _⟩, hnxC⟩
          exact hnxC hxC)
      rcases hDisjOr with hsub | hsub_compl
      · exact hsub
      · exfalso
        have hPr0_det : 0 < det2D (P r₀ - q_ctr) (Pnxt r₀ - q_ctr) := hPDet r₀
        have hPr0_ne : P r₀ ≠ q_ctr := by
          intro hEq
          rw [hEq] at hPr0_det
          simp [det2D] at hPr0_det
        have hPr0_C : P r₀ ∈ C_all := by
          refine Set.mem_iUnion.mpr ⟨r₀, le_of_lt hPr0_det, ?_⟩
          have : det2D (P r₀ - q_ctr) (P r₀ - q_ctr) = 0 := by dsimp [det2D]; ring
          linarith
        exact (hsub_compl hPr0_ne) hPr0_C
    intro q
    by_cases hq : q = q_ctr
    · subst hq
      exact ⟨r₀, by simp [C_cone, det2D]⟩
    · exact Set.mem_iUnion.mp (hX_sub hq).1

  
  have hGaugeHomog : ∀ (L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (v : ℝ × ℝ) {t : ℝ},
      0 < t →
      cut2cwStarGaugeAux q_ctr (q_ctr + t • v) L =
        t * cut2cwStarGaugeAux q_ctr (q_ctr + v) L := by
    intro L v t ht
    induction L with
    | nil =>
      simp [cut2cwStarGaugeAux]
    | cons S rest ih =>
      cases rest with
      | nil =>
        simp only [cut2cwStarGaugeAux, add_sub_cancel_left]
        dsimp [det2D]
        ring
      | cons S₂ tail =>
        simp only [cut2cwStarGaugeAux, add_sub_cancel_left]
        have hd1 : det2D (t • v) (S.2.2 - q_ctr) = t * det2D v (S.2.2 - q_ctr) := by
          dsimp [det2D]; ring
        have hd2 : det2D (S.2.1 - q_ctr) (t • v) = t * det2D (S.2.1 - q_ctr) v := by
          dsimp [det2D]; ring
        have hiff : (0 ≤ det2D (t • v) (S.2.2 - q_ctr) ∧ 0 ≤ det2D (S.2.1 - q_ctr) (t • v)) ↔
            (0 ≤ det2D v (S.2.2 - q_ctr) ∧ 0 ≤ det2D (S.2.1 - q_ctr) v) := by
          rw [hd1, hd2, mul_nonneg_iff_of_pos_left ht, mul_nonneg_iff_of_pos_left ht]
        split_ifs with h1 h2 h3
        · rw [hd1, hd2]
          ring
        · exfalso
          exact h2 (hiff.mp h1)
        · exfalso
          exact h1 (hiff.mpr h3)
        · exact ih

  let ρ : ℝ × ℝ → ℝ := cut2cwStarGauge q_ctr P_rim
  have hRhoHomog : ∀ (v : ℝ × ℝ) {t : ℝ}, 0 < t → ρ (q_ctr + t • v) = t * ρ (q_ctr + v) :=
    fun v _ ht => hGaugeHomog (cut2cwStarSectors q_ctr P_rim) v ht

  let f_cone : Fin M → ℝ × ℝ → ℝ := fun r q =>
    (det2D (q - q_ctr) (Pnxt r - q_ctr) + det2D (P r - q_ctr) (q - q_ctr)) /
      det2D (P r - q_ctr) (Pnxt r - q_ctr)

  have hRhoOnCone : ∀ (r : Fin M) (q : ℝ × ℝ), q ∈ C_cone r → ρ q = f_cone r q := by
    intro r q ⟨hq1, hq2⟩
    have hΔ_pos : 0 < det2D (P r - q_ctr) (Pnxt r - q_ctr) := hPDet r
    have hΔ_ne : det2D (P r - q_ctr) (Pnxt r - q_ctr) ≠ 0 := ne_of_gt hΔ_pos
    let c₁ : ℝ := det2D (q - q_ctr) (Pnxt r - q_ctr) / det2D (P r - q_ctr) (Pnxt r - q_ctr)
    let c₂ : ℝ := det2D (P r - q_ctr) (q - q_ctr) / det2D (P r - q_ctr) (Pnxt r - q_ctr)
    have hc1 : 0 ≤ c₁ := div_nonneg hq1 (le_of_lt hΔ_pos)
    have hc2 : 0 ≤ c₂ := div_nonneg hq2 (le_of_lt hΔ_pos)
    have hf_eq : f_cone r q = c₁ + c₂ := add_div _ _ _
    have hq_sub : q - q_ctr = c₁ • (P r - q_ctr) + c₂ • (Pnxt r - q_ctr) :=
      (hCramerDecomp q hΔ_ne).1
    let s : ℝ := c₁ + c₂
    rcases eq_or_lt_of_le (add_nonneg hc1 hc2) with hs_zero | hs_pos
    · have hc1_0 : c₁ = 0 := by linarith
      have hc2_0 : c₂ = 0 := by linarith
      have hq_eq : q = (1 : ℝ) • q_ctr + (0 : ℝ) • P r + (0 : ℝ) • Pnxt r := by
        have h0 : q - q_ctr = 0 := by rw [hq_sub, hc1_0, hc2_0]; simp
        rw [sub_eq_zero.mp h0]
        simp
      rw [hf_eq, ← hs_zero, hq_eq]
      simpa using hPGauge r 1 0 0 zero_le_one le_rfl le_rfl (by ring)
    · have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      let α₁ : ℝ := c₁ / s
      let α₂ : ℝ := c₂ / s
      have hα₁ : 0 ≤ α₁ := div_nonneg hc1 (le_of_lt hs_pos)
      have hα₂ : 0 ≤ α₂ := div_nonneg hc2 (le_of_lt hs_pos)
      have hα_sum : 0 + α₁ + α₂ = 1 := by
        dsimp only [α₁, α₂, s]
        field_simp [hs_ne]
        ring
      let q₁ : ℝ × ℝ := (0 : ℝ) • q_ctr + α₁ • P r + α₂ • Pnxt r
      have hρ_q₁ : ρ q₁ = 1 := by
        have h := hPGauge r 0 α₁ α₂ le_rfl hα₁ hα₂ hα_sum
        change ρ q₁ = α₁ + α₂ at h
        linarith
      have hq_scale : q = q_ctr + s • (q₁ - q_ctr) := by
        have hq1_sub : s • (q₁ - q_ctr) = c₁ • (P r - q_ctr) + c₂ • (Pnxt r - q_ctr) := by
          dsimp only [q₁, α₁, α₂]
          have hαsum' : α₁ + α₂ = 1 := by linarith
          ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul, zero_mul, zero_add] <;>
            field_simp [hs_ne] <;>
            (have hs_def : s = c₁ + c₂ := rfl; rw [hs_def]; ring)
        rw [hq1_sub, ← hq_sub, add_sub_cancel]
      have hq1_shift : q_ctr + (q₁ - q_ctr) = q₁ := add_sub_cancel _ _
      rw [hf_eq, hq_scale, hRhoHomog (q₁ - q_ctr) hs_pos, hq1_shift, hρ_q₁, mul_one]

  have hD2_iff : ∀ q : ℝ × ℝ, q ∈ D₂ ↔ ρ q ≤ 1 := by
    intro q
    constructor
    · intro hq
      rcases Set.mem_iUnion.mp hq with ⟨r, hr⟩
      rcases (hTriHullBary q_ctr (P r) (Pnxt r) q).mp hr with ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
      have h := hPGauge r α₀ α₁ α₂ hα₀ hα₁ hα₂ hα
      change ρ _ = α₁ + α₂ at h
      linarith
    · intro hle
      obtain ⟨r, hqr⟩ := hConeUniv q
      have hΔ_pos : 0 < det2D (P r - q_ctr) (Pnxt r - q_ctr) := hPDet r
      have hΔ_ne : det2D (P r - q_ctr) (Pnxt r - q_ctr) ≠ 0 := ne_of_gt hΔ_pos
      let c₁ : ℝ := det2D (q - q_ctr) (Pnxt r - q_ctr) / det2D (P r - q_ctr) (Pnxt r - q_ctr)
      let c₂ : ℝ := det2D (P r - q_ctr) (q - q_ctr) / det2D (P r - q_ctr) (Pnxt r - q_ctr)
      have hc1 : 0 ≤ c₁ := div_nonneg hqr.1 (le_of_lt hΔ_pos)
      have hc2 : 0 ≤ c₂ := div_nonneg hqr.2 (le_of_lt hΔ_pos)
      have hsum_le : c₁ + c₂ ≤ 1 := by
        have hρ := hRhoOnCone r q hqr
        have hf : f_cone r q = c₁ + c₂ := add_div _ _ _
        linarith
      refine Set.mem_iUnion.mpr ⟨r, (hTriHullBary q_ctr (P r) (Pnxt r) q).mpr ?_⟩
      exact ⟨1 - c₁ - c₂, c₁, c₂, by linarith, hc1, hc2, by ring, (hCramerDecomp q hΔ_ne).2⟩

  have hBdry_iff : ∀ q : ℝ × ℝ, q ∈ B_rim ↔ ρ q = 1 := by
    intro q
    constructor
    · intro hq
      rcases Set.mem_iUnion.mp hq with ⟨r, hr⟩
      rcases (hSegIff (P r) (Pnxt r) q).mp hr with ⟨s, hs0, hs1, rfl⟩
      have hq_eq : (1 - s) • P r + s • Pnxt r = (0 : ℝ) • q_ctr + (1 - s) • P r + s • Pnxt r := by
        simp
      rw [hq_eq]
      have h := hPGauge r 0 (1 - s) s le_rfl (by linarith) hs0 (by ring)
      change ρ _ = (1 - s) + s at h
      linarith
    · intro heq
      obtain ⟨r, hqr⟩ := hConeUniv q
      have hΔ_pos : 0 < det2D (P r - q_ctr) (Pnxt r - q_ctr) := hPDet r
      have hΔ_ne : det2D (P r - q_ctr) (Pnxt r - q_ctr) ≠ 0 := ne_of_gt hΔ_pos
      let c₁ : ℝ := det2D (q - q_ctr) (Pnxt r - q_ctr) / det2D (P r - q_ctr) (Pnxt r - q_ctr)
      let c₂ : ℝ := det2D (P r - q_ctr) (q - q_ctr) / det2D (P r - q_ctr) (Pnxt r - q_ctr)
      have hc1 : 0 ≤ c₁ := div_nonneg hqr.1 (le_of_lt hΔ_pos)
      have hc2 : 0 ≤ c₂ := div_nonneg hqr.2 (le_of_lt hΔ_pos)
      have hsum_eq : c₁ + c₂ = 1 := by
        have hρ := hRhoOnCone r q hqr
        have hf : f_cone r q = c₁ + c₂ := add_div _ _ _
        linarith
      refine Set.mem_iUnion.mpr ⟨r, (hSegIff (P r) (Pnxt r) q).mpr ?_⟩
      refine ⟨c₂, hc2, by linarith, ?_⟩
      have hq_aff := (hCramerDecomp q hΔ_ne).2
      change q = (1 - c₁ - c₂) • q_ctr + c₁ • P r + c₂ • Pnxt r at hq_aff
      have h0 : 1 - c₁ - c₂ = 0 := by linarith
      have hc1' : c₁ = 1 - c₂ := by linarith
      rw [hq_aff, h0, hc1', zero_smul, zero_add]

  let U₂ : Set (ℝ × ℝ) := D₂ \ B_rim
  have hU2_iff : ∀ q : ℝ × ℝ, q ∈ U₂ ↔ ρ q < 1 := by
    intro q
    simp only [U₂, Set.mem_sdiff, hD2_iff, hBdry_iff]
    exact ⟨fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne, fun hlt => ⟨le_of_lt hlt, ne_of_lt hlt⟩⟩

  let G_out : Set (ℝ × ℝ) := ⋃ r : Fin M, (C_cone r ∩ {q | 1 ≤ f_cone r q})
  have hClosedGout : IsClosed G_out := by
    refine isClosed_iUnion_of_finite (fun r => (hClosedC r).inter ?_)
    refine isClosed_le continuous_const ?_
    exact ((hContDetL q_ctr (Pnxt r - q_ctr)).add (hContDetR q_ctr (P r - q_ctr))).div_const _

  have hU2_eq_compl : U₂ = G_outᶜ := by
    ext q
    rw [hU2_iff, Set.mem_compl_iff]
    constructor
    · intro hlt hmem
      rcases Set.mem_iUnion.mp hmem with ⟨r, hqr, hge⟩
      change 1 ≤ f_cone r q at hge
      have hρ := hRhoOnCone r q hqr
      linarith
    · intro hnot
      by_contra hge
      rw [not_lt] at hge
      obtain ⟨r, hqr⟩ := hConeUniv q
      have hρ := hRhoOnCone r q hqr
      exact hnot (Set.mem_iUnion.mpr ⟨r, hqr, show 1 ≤ f_cone r q by linarith⟩)

  have hOpenU2 : IsOpen U₂ := by
    rw [hU2_eq_compl]
    exact isOpen_compl_iff.mpr hClosedGout

  have hRho_qctr : ρ q_ctr = 0 := by
    have hq_eq : q_ctr = (1 : ℝ) • q_ctr + (0 : ℝ) • P r₀ + (0 : ℝ) • Pnxt r₀ := by simp
    nth_rw 1 [hq_eq]
    simpa using hPGauge r₀ 1 0 0 zero_le_one le_rfl le_rfl (by ring)

  have hqctr_mem_U2 : q_ctr ∈ U₂ := by
    rw [hU2_iff, hRho_qctr]
    exact zero_lt_one

  have hStarU2 : ∀ x ∈ U₂, segment ℝ q_ctr x ⊆ U₂ := by
    intro x hx z hz
    rw [hU2_iff] at hx ⊢
    rcases (hSegIff q_ctr x z).mp hz with ⟨s, hs0, hs1, rfl⟩
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp [hRho_qctr]
    · have hz_eq : (1 - s) • q_ctr + s • x = q_ctr + s • (x - q_ctr) := by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      rw [hz_eq, hRhoHomog (x - q_ctr) hs_pos, add_sub_cancel]
      nlinarith

  have hPreconnU2 : IsPreconnected U₂ := by
    refine hPreconnOfPairConn ?_
    intro a ha b hb
    refine ⟨segment ℝ q_ctr a ∪ segment ℝ q_ctr b,
      Set.union_subset (hStarU2 a ha) (hStarU2 b hb),
      IsPreconnected.union q_ctr (left_mem_segment ℝ q_ctr a) (left_mem_segment ℝ q_ctr b)
        (convex_segment q_ctr a).isPreconnected (convex_segment q_ctr b).isPreconnected,
      Or.inl (right_mem_segment ℝ q_ctr a), Or.inr (right_mem_segment ℝ q_ctr b)⟩

  
  let ψ : ℝ × ℝ → ℝ × ℝ := fun q => (sgn_x * (q.1 - p₀.1), sgn_x * (q.2 - p₀.2))
  let H_plus : Set (ℝ × ℝ) := {q | 0 ≤ (ψ q).1}
  let O_plus : Set (ℝ × ℝ) := {q | 0 < (ψ q).1}
  have hOpenOplus : IsOpen O_plus :=
    isOpen_lt continuous_const (continuous_const.mul (continuous_fst.sub continuous_const))

  have hDetPsi : ∀ (A B : ℝ × ℝ), det2D (ψ A) (ψ B) = det2D (A - p₀) (B - p₀) := by
    intro A B
    dsimp [ψ, det2D]
    calc sgn_x * (A.1 - p₀.1) * (sgn_x * (B.2 - p₀.2)) -
           sgn_x * (A.2 - p₀.2) * (sgn_x * (B.1 - p₀.1))
        = (sgn_x * sgn_x) * ((A.1 - p₀.1) * (B.2 - p₀.2) - (A.2 - p₀.2) * (B.1 - p₀.1)) := by ring
      _ = (A.1 - p₀.1) * (B.2 - p₀.2) - (A.2 - p₀.2) * (B.1 - p₀.1) := by rw [hsgn_sq, one_mul]

  have hPsiZeroIff : ∀ q : ℝ × ℝ, ψ q = (0, 0) ↔ q = p₀ := by
    intro q
    constructor
    · intro h
      have h1 : sgn_x * (q.1 - p₀.1) = 0 := congrArg Prod.fst h
      have h2 : sgn_x * (q.2 - p₀.2) = 0 := congrArg Prod.snd h
      have hq1 : q.1 - p₀.1 = 0 := (mul_eq_zero.mp h1).resolve_left hsgn_ne
      have hq2 : q.2 - p₀.2 = 0 := (mul_eq_zero.mp h2).resolve_left hsgn_ne
      exact Prod.ext (sub_eq_zero.mp hq1) (sub_eq_zero.mp hq2)
    · rintro rfl
      ext <;> simp [ψ]

  let τ_plus : ℝ × ℝ → ℝ := fun w => w.2 / (w.1 + |w.2|)

  have hL1Pos : ∀ {w : ℝ × ℝ}, w ≠ (0, 0) → 0 ≤ w.1 → 0 < w.1 + |w.2| := by
    intro w hw hw1
    by_contra hle
    rw [not_lt] at hle
    have habs : 0 ≤ |w.2| := abs_nonneg w.2
    have hw1_0 : w.1 = 0 := by linarith
    have hw2_abs0 : |w.2| = 0 := by linarith
    exact hw (Prod.ext hw1_0 (abs_eq_zero.mp hw2_abs0))

  have hTauBounds : ∀ {w : ℝ × ℝ}, w ≠ (0, 0) → 0 ≤ w.1 → -1 ≤ τ_plus w ∧ τ_plus w ≤ 1 := by
    intro w hw hw1
    have hd_pos : 0 < w.1 + |w.2| := hL1Pos hw hw1
    have hd_ne : w.1 + |w.2| ≠ 0 := ne_of_gt hd_pos
    constructor
    · have hdiff : τ_plus w - (-1) = (w.1 + (|w.2| + w.2)) / (w.1 + |w.2|) := by
        dsimp [τ_plus]; field_simp [hd_ne]; ring
      have hnn : 0 ≤ (w.1 + (|w.2| + w.2)) / (w.1 + |w.2|) :=
        div_nonneg (by linarith [neg_abs_le w.2]) (le_of_lt hd_pos)
      linarith
    · have hdiff : 1 - τ_plus w = (w.1 + (|w.2| - w.2)) / (w.1 + |w.2|) := by
        dsimp [τ_plus]; field_simp [hd_ne]; ring
      have hnn : 0 ≤ (w.1 + (|w.2| - w.2)) / (w.1 + |w.2|) :=
        div_nonneg (by linarith [le_abs_self w.2]) (le_of_lt hd_pos)
      linarith

  have hTauScale : ∀ {w : ℝ × ℝ} {c : ℝ}, 0 < c → τ_plus (c • w) = τ_plus w := by
    intro w c hc
    have hc_ne : c ≠ 0 := ne_of_gt hc
    dsimp [τ_plus]
    simp only [abs_mul, abs_of_pos hc]
    calc c * w.2 / (c * w.1 + c * |w.2|)
        = (c * w.2) / (c * (w.1 + |w.2|)) := by ring
      _ = w.2 / (w.1 + |w.2|) := mul_div_mul_left w.2 (w.1 + |w.2|) hc_ne

  have hTauLtOfDetPos : ∀ {u v : ℝ × ℝ},
      u ≠ (0, 0) → v ≠ (0, 0) → 0 ≤ u.1 → 0 ≤ v.1 → 0 < det2D u v → τ_plus u < τ_plus v := by
    intro u v hu hv hu1 hv1 hdet
    have hdu : 0 < u.1 + |u.2| := hL1Pos hu hu1
    have hdv : 0 < v.1 + |v.2| := hL1Pos hv hv1
    have hdu_ne : u.1 + |u.2| ≠ 0 := ne_of_gt hdu
    have hdv_ne : v.1 + |v.2| ≠ 0 := ne_of_gt hdv
    have hid : (u.1 + |u.2|) * (v.1 + |v.2|) * (τ_plus v - τ_plus u) =
        det2D u v + (v.2 * |u.2| - u.2 * |v.2|) := by
      dsimp [τ_plus, det2D]
      field_simp [hdu_ne, hdv_ne]
      ring
    have hextra : 0 ≤ v.2 * |u.2| - u.2 * |v.2| := by
      rcases le_or_gt 0 u.2 with hu2 | hu2
      · rcases le_or_gt 0 v.2 with hv2 | hv2
        · rw [abs_of_nonneg hu2, abs_of_nonneg hv2]; ring_nf; exact le_rfl
        · exfalso
          dsimp [det2D] at hdet
          nlinarith
      · rcases le_or_gt 0 v.2 with hv2 | hv2
        · rw [abs_of_neg hu2, abs_of_nonneg hv2]; nlinarith
        · rw [abs_of_neg hu2, abs_of_neg hv2]; ring_nf; exact le_rfl
    have hprod_pos : 0 < (u.1 + |u.2|) * (v.1 + |v.2|) := mul_pos hdu hdv
    have hrhs_pos : 0 < (u.1 + |u.2|) * (v.1 + |v.2|) * (τ_plus v - τ_plus u) := by linarith
    nlinarith

  have hDetNonnegOfTauLe : ∀ {u v : ℝ × ℝ},
      u ≠ (0, 0) → v ≠ (0, 0) → 0 ≤ u.1 → 0 ≤ v.1 → τ_plus u ≤ τ_plus v → 0 ≤ det2D u v := by
    intro u v hu hv hu1 hv1 hle
    by_contra hneg
    rw [not_le] at hneg
    have hpos : 0 < det2D v u := by dsimp [det2D] at hneg ⊢; linarith
    have hlt := hTauLtOfDetPos hv hu hv1 hu1 hpos
    linarith

  let w_coarse : Fin (K₁ + 1) → ℝ × ℝ := fun j => ψ (V j)

  have hw_fst_nn : ∀ j : Fin (K₁ + 1), 0 ≤ (w_coarse j).1 := by
    intro j
    by_cases hj0 : j.val = 0
    · have hj : j = 0 := Fin.ext hj0
      rw [hj]; dsimp [w_coarse, ψ]; rw [hV0_x]; simp
    · by_cases hjK : j.val = K₁
      · have hj : j = Fin.last K₁ := Fin.ext hjK
        rw [hj]; dsimp [w_coarse, ψ]; rw [hVL_x]; simp
      · exact le_of_lt (hVint j hj0 hjK)

  have hw_ne_zero : ∀ j : Fin (K₁ + 1), w_coarse j ≠ (0, 0) := by
    intro j hzero
    by_cases hj0 : j.val = 0
    · have hj : j = 0 := Fin.ext hj0
      rw [hj] at hzero
      have h2 : y₀ = 0 := congrArg Prod.snd hzero
      linarith
    · by_cases hjK : j.val = K₁
      · have hj : j = Fin.last K₁ := Fin.ext hjK
        rw [hj] at hzero
        have h2 : y_last = 0 := congrArg Prod.snd hzero
        linarith
      · have hpos := hVint j hj0 hjK
        have h1 : (w_coarse j).1 = 0 := congrArg Prod.fst hzero
        dsimp [w_coarse, ψ] at h1
        linarith

  have hTauW0 : τ_plus (w_coarse 0) = -1 := by
    dsimp [τ_plus, w_coarse, ψ]
    rw [hV0_x, sub_self, mul_zero, zero_add, abs_of_neg hy₀_neg]
    have hne : y₀ ≠ 0 := ne_of_lt hy₀_neg
    change y₀ / (-y₀) = -1
    field_simp [hne]

  have hTauWL : τ_plus (w_coarse (Fin.last K₁)) = 1 := by
    dsimp [τ_plus, w_coarse, ψ]
    rw [hVL_x, sub_self, mul_zero, zero_add, abs_of_pos hyL_pos]
    exact div_self (ne_of_gt hyL_pos)

  have hStrictMonoTau : StrictMono (fun j : Fin (K₁ + 1) => τ_plus (w_coarse j)) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro a
    refine hTauLtOfDetPos (hw_ne_zero a.castSucc) (hw_ne_zero a.succ)
      (hw_fst_nn a.castSucc) (hw_fst_nn a.succ) ?_
    rw [hDetPsi]
    exact hVDetP0 a

  let C_tilde : Fin K₁ → Set (ℝ × ℝ) := fun a =>
    {q | 0 ≤ det2D (q - p₀) (V a.succ - p₀) ∧ 0 ≤ det2D (V a.castSucc - p₀) (q - p₀)}
  have hClosedCtilde : ∀ a : Fin K₁, IsClosed (C_tilde a) := fun a =>
    (isClosed_le continuous_const (hContDetL p₀ (V a.succ - p₀))).inter
      (isClosed_le continuous_const (hContDetR p₀ (V a.castSucc - p₀)))

  let f_tilde : Fin K₁ → ℝ × ℝ → ℝ := fun a q =>
    (det2D (q - p₀) (V a.succ - p₀) + det2D (V a.castSucc - p₀) (q - p₀)) /
      det2D (V a.castSucc - p₀) (V a.succ - p₀)

  have hHplusCover : ∀ q ∈ H_plus, ∃ a : Fin K₁, q ∈ C_tilde a := by
    intro q hq
    by_cases hqp : q = p₀
    · subst hqp
      exact ⟨⟨0, by omega⟩, by simp [C_tilde, det2D]⟩
    · have hw_ne : ψ q ≠ (0, 0) := fun h0 => hqp ((hPsiZeroIff q).mp h0)
      obtain ⟨hτ_lo, hτ_hi⟩ := hTauBounds hw_ne hq
      have hLookup : ∀ (j : ℕ) (hj : j ≤ K₁),
          τ_plus (ψ q) ≤ τ_plus (w_coarse ⟨j, by omega⟩) →
          ∃ a : Fin K₁,
            τ_plus (w_coarse a.castSucc) ≤ τ_plus (ψ q) ∧
            τ_plus (ψ q) ≤ τ_plus (w_coarse a.succ) := by
        intro j
        induction j with
        | zero =>
          intro _ hle0
          have h0_eq : (⟨0, by omega⟩ : Fin (K₁ + 1)) = 0 := Fin.ext rfl
          rw [h0_eq, hTauW0] at hle0
          let a₀ : Fin K₁ := ⟨0, by omega⟩
          refine ⟨a₀, ?_, ?_⟩
          · have hcs : a₀.castSucc = 0 := Fin.ext rfl
            rw [hcs, hTauW0]
            exact hτ_lo
          · have hlt01 : τ_plus (w_coarse 0) < τ_plus (w_coarse a₀.succ) :=
              hStrictMonoTau (show (0 : Fin (K₁ + 1)) < a₀.succ from by
                change 0 < 0 + 1; omega)
            rw [hTauW0] at hlt01
            linarith
        | succ j ih =>
          intro hj1 hle_succ
          rcases le_or_gt (τ_plus (ψ q)) (τ_plus (w_coarse ⟨j, by omega⟩)) with hle_j | hgt_j
          · exact ih (by omega) hle_j
          · refine ⟨⟨j, by omega⟩, le_of_lt hgt_j, hle_succ⟩
      have hLastEq : (⟨K₁, by omega⟩ : Fin (K₁ + 1)) = Fin.last K₁ := Fin.ext rfl
      obtain ⟨a, ha_lo, ha_hi⟩ := hLookup K₁ le_rfl (by rw [hLastEq, hTauWL]; exact hτ_hi)
      refine ⟨a, ?_, ?_⟩
      · rw [← hDetPsi]
        exact hDetNonnegOfTauLe hw_ne (hw_ne_zero a.succ) hq (hw_fst_nn a.succ) ha_hi
      · rw [← hDetPsi]
        exact hDetNonnegOfTauLe (hw_ne_zero a.castSucc) hw_ne (hw_fst_nn a.castSucc) hq ha_lo

  have hPsiCramer : ∀ (a : Fin K₁) (q : ℝ × ℝ),
      let Δ := det2D (V a.castSucc - p₀) (V a.succ - p₀)
      let c₁ := det2D (q - p₀) (V a.succ - p₀) / Δ
      let c₂ := det2D (V a.castSucc - p₀) (q - p₀) / Δ
      ψ q = c₁ • w_coarse a.castSucc + c₂ • w_coarse a.succ := by
    intro a q
    have hΔ_ne : det2D (V a.castSucc - p₀) (V a.succ - p₀) ≠ 0 := ne_of_gt (hVDetP0 a)
    have hsub := (hCramerDecomp q hΔ_ne).1
    have h1 := congrArg Prod.fst hsub
    have h2 := congrArg Prod.snd hsub
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    ext
    · dsimp only [ψ, w_coarse]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [h1]; ring
    · dsimp only [ψ, w_coarse]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [h2]; ring

  have hCtildeTauBounds : ∀ (a : Fin K₁) {q : ℝ × ℝ},
      q ∈ C_tilde a → q ≠ p₀ →
      let Δ := det2D (V a.castSucc - p₀) (V a.succ - p₀)
      let c₁ := det2D (q - p₀) (V a.succ - p₀) / Δ
      let c₂ := det2D (V a.castSucc - p₀) (q - p₀) / Δ
      τ_plus (w_coarse a.castSucc) ≤ τ_plus (ψ q) ∧
      τ_plus (ψ q) ≤ τ_plus (w_coarse a.succ) ∧
      (τ_plus (ψ q) = τ_plus (w_coarse a.castSucc) → c₂ = 0) ∧
      (τ_plus (ψ q) = τ_plus (w_coarse a.succ) → c₁ = 0) := by
    intro a q ⟨hq1, hq2⟩ hqp
    dsimp only
    have hΔ_pos : 0 < det2D (V a.castSucc - p₀) (V a.succ - p₀) := hVDetP0 a
    set Δ := det2D (V a.castSucc - p₀) (V a.succ - p₀)
    set c₁ := det2D (q - p₀) (V a.succ - p₀) / Δ
    set c₂ := det2D (V a.castSucc - p₀) (q - p₀) / Δ
    have hc1_nn : 0 ≤ c₁ := div_nonneg hq1 (le_of_lt hΔ_pos)
    have hc2_nn : 0 ≤ c₂ := div_nonneg hq2 (le_of_lt hΔ_pos)
    have hpsi_eq : ψ q = c₁ • w_coarse a.castSucc + c₂ • w_coarse a.succ := hPsiCramer a q
    have hwq_ne : ψ q ≠ (0, 0) := fun h0 => hqp ((hPsiZeroIff q).mp h0)
    have hwq_nn : 0 ≤ (ψ q).1 := by
      rw [hpsi_eq]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      exact add_nonneg (mul_nonneg hc1_nn (hw_fst_nn a.castSucc))
        (mul_nonneg hc2_nn (hw_fst_nn a.succ))
    have hLo : (c₂ = 0 ∧ τ_plus (ψ q) = τ_plus (w_coarse a.castSucc)) ∨
        (0 < c₂ ∧ τ_plus (w_coarse a.castSucc) < τ_plus (ψ q)) := by
      rcases eq_or_lt_of_le hc2_nn with hc2_0 | hc2_pos
      · left
        refine ⟨hc2_0.symm, ?_⟩
        have hc1_pos : 0 < c₁ := by
          rcases eq_or_lt_of_le hc1_nn with hc1_0 | hc1_pos
          · exfalso; apply hwq_ne; rw [hpsi_eq, ← hc1_0, ← hc2_0]; ext <;> simp
          · exact hc1_pos
        rw [hpsi_eq, ← hc2_0, zero_smul, add_zero, hTauScale hc1_pos]
      · right
        refine ⟨hc2_pos, hTauLtOfDetPos (hw_ne_zero a.castSucc) hwq_ne
          (hw_fst_nn a.castSucc) hwq_nn ?_⟩
        rw [hDetPsi]
        exact (div_pos_iff_of_pos_right hΔ_pos).mp hc2_pos
    have hHi : (c₁ = 0 ∧ τ_plus (ψ q) = τ_plus (w_coarse a.succ)) ∨
        (0 < c₁ ∧ τ_plus (ψ q) < τ_plus (w_coarse a.succ)) := by
      rcases eq_or_lt_of_le hc1_nn with hc1_0 | hc1_pos
      · left
        refine ⟨hc1_0.symm, ?_⟩
        have hc2_pos : 0 < c₂ := by
          rcases eq_or_lt_of_le hc2_nn with hc2_0 | hc2_pos
          · exfalso; apply hwq_ne; rw [hpsi_eq, ← hc1_0, ← hc2_0]; ext <;> simp
          · exact hc2_pos
        rw [hpsi_eq, ← hc1_0, zero_smul, zero_add, hTauScale hc2_pos]
      · right
        refine ⟨hc1_pos, hTauLtOfDetPos hwq_ne (hw_ne_zero a.succ)
          hwq_nn (hw_fst_nn a.succ) ?_⟩
        rw [hDetPsi]
        exact (div_pos_iff_of_pos_right hΔ_pos).mp hc1_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hLo with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    · rcases hHi with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    · intro heq
      rcases hLo with ⟨h0, _⟩ | ⟨_, hlt⟩
      · exact h0
      · linarith
    · intro heq
      rcases hHi with ⟨h0, _⟩ | ⟨_, hlt⟩
      · exact h0
      · linarith

  have hCoarseAgreeLt : ∀ {a b : Fin K₁} {q : ℝ × ℝ},
      a < b → q ∈ C_tilde a → q ∈ C_tilde b → q ≠ p₀ → f_tilde a q = f_tilde b q := by
    intro a b q hab hqa hqb hqp
    obtain ⟨_, ha_hi, _, ha_eq1⟩ := hCtildeTauBounds a hqa hqp
    obtain ⟨hb_lo, _, hb_eq2, _⟩ := hCtildeTauBounds b hqb hqp
    have h_succ_le : a.succ ≤ b.castSucc := Nat.succ_le_of_lt hab
    have hmono : τ_plus (w_coarse a.succ) ≤ τ_plus (w_coarse b.castSucc) :=
      hStrictMonoTau.monotone h_succ_le
    have hEq_a : τ_plus (ψ q) = τ_plus (w_coarse a.succ) := by linarith
    have hEq_b : τ_plus (ψ q) = τ_plus (w_coarse b.castSucc) := by linarith
    have hEq_ab : τ_plus (w_coarse a.succ) = τ_plus (w_coarse b.castSucc) := by linarith
    have hIdxEq : a.succ = b.castSucc := hStrictMonoTau.injective hEq_ab
    have hc1_a : det2D (q - p₀) (V a.succ - p₀) / det2D (V a.castSucc - p₀) (V a.succ - p₀) = 0 :=
      ha_eq1 hEq_a
    have hc2_b : det2D (V b.castSucc - p₀) (q - p₀) / det2D (V b.castSucc - p₀) (V b.succ - p₀) = 0 :=
      hb_eq2 hEq_b
    let c₂_a : ℝ := det2D (V a.castSucc - p₀) (q - p₀) / det2D (V a.castSucc - p₀) (V a.succ - p₀)
    let c₁_b : ℝ := det2D (q - p₀) (V b.succ - p₀) / det2D (V b.castSucc - p₀) (V b.succ - p₀)
    have hpsi_a : ψ q = c₂_a • w_coarse a.succ := by
      have h := hPsiCramer a q
      dsimp only at h
      rw [hc1_a, zero_smul, zero_add] at h
      exact h
    have hpsi_b : ψ q = c₁_b • w_coarse a.succ := by
      have h := hPsiCramer b q
      dsimp only at h
      rw [hc2_b, zero_smul, add_zero] at h
      calc ψ q = c₁_b • w_coarse b.castSucc := h
        _ = c₁_b • w_coarse a.succ := by rw [hIdxEq]
    have hvec_eq : c₂_a • w_coarse a.succ = c₁_b • w_coarse a.succ :=
      hpsi_a.symm.trans hpsi_b
    have hcoeff_eq : c₂_a = c₁_b := by
      let u := w_coarse a.succ
      have hu_ne : u ≠ (0, 0) := hw_ne_zero a.succ
      by_cases hu1 : u.1 = 0
      · have hu2 : u.2 ≠ 0 := fun hu2 => hu_ne (Prod.ext hu1 hu2)
        have h2 : (c₂_a - c₁_b) * u.2 = 0 := by
          have h := congrArg Prod.snd hvec_eq
          simp only [Prod.smul_snd, smul_eq_mul] at h
          change c₂_a * u.2 = c₁_b * u.2 at h
          linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hu2)
      · have h1 : (c₂_a - c₁_b) * u.1 = 0 := by
          have h := congrArg Prod.fst hvec_eq
          simp only [Prod.smul_fst, smul_eq_mul] at h
          change c₂_a * u.1 = c₁_b * u.1 at h
          linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hu1)
    have hfa : f_tilde a q =
        det2D (q - p₀) (V a.succ - p₀) / det2D (V a.castSucc - p₀) (V a.succ - p₀) + c₂_a :=
      add_div _ _ _
    have hfb : f_tilde b q = c₁_b +
        det2D (V b.castSucc - p₀) (q - p₀) / det2D (V b.castSucc - p₀) (V b.succ - p₀) :=
      add_div _ _ _
    rw [hfa, hfb, hc1_a, hc2_b, zero_add, add_zero, hcoeff_eq]

  have hCoarseAgree : ∀ (a b : Fin K₁) {q : ℝ × ℝ},
      q ∈ C_tilde a → q ∈ C_tilde b → f_tilde a q = f_tilde b q := by
    intro a b q hqa hqb
    by_cases hqp : q = p₀
    · subst hqp
      simp [f_tilde, det2D]
    · rcases lt_trichotomy a b with hab | rfl | hba
      · exact hCoarseAgreeLt hab hqa hqb hqp
      · rfl
      · exact (hCoarseAgreeLt hba hqb hqa hqp).symm

  let U₁ : Set (ℝ × ℝ) := D₁ \ B_rim
  let F_out : Set (ℝ × ℝ) := ⋃ a : Fin K₁, (C_tilde a ∩ {q | 1 ≤ f_tilde a q})
  have hClosedFout : IsClosed F_out := by
    refine isClosed_iUnion_of_finite (fun a => (hClosedCtilde a).inter ?_)
    refine isClosed_le continuous_const ?_
    exact ((hContDetL p₀ (V a.succ - p₀)).add (hContDetR p₀ (V a.castSucc - p₀))).div_const _

  have hU1_sub_Oplus : U₁ ⊆ O_plus := by
    rintro q ⟨hqD1, hqNotB⟩
    change 0 < (ψ q).1
    by_contra hle
    rw [not_lt] at hle
    rcases Set.mem_iUnion.mp hqD1 with ⟨a, ha⟩
    rcases (hTriHullBary p₀ (V a.castSucc) (V a.succ) q).mp ha with
      ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, hq_eq⟩
    have hpsi1 : (ψ q).1 = α₁ * (w_coarse a.castSucc).1 + α₂ * (w_coarse a.succ).1 := by
      rw [hq_eq]
      have hα₀_eq : α₀ = 1 - α₁ - α₂ := by linarith
      rw [hα₀_eq]
      dsimp [ψ, w_coarse]
      ring
    have hnn1 : 0 ≤ α₁ * (w_coarse a.castSucc).1 := mul_nonneg hα₁ (hw_fst_nn a.castSucc)
    have hnn2 : 0 ≤ α₂ * (w_coarse a.succ).1 := mul_nonneg hα₂ (hw_fst_nn a.succ)
    have hz1 : α₁ * (w_coarse a.castSucc).1 = 0 := by linarith
    have hz2 : α₂ * (w_coarse a.succ).1 = 0 := by linarith
    by_cases ha0 : a.val = 0
    · have hsc_pos : 0 < (w_coarse a.succ).1 :=
        hVint a.succ (by dsimp; omega) (by dsimp; omega)
      have hα₂_0 : α₂ = 0 := (mul_eq_zero.mp hz2).resolve_right (ne_of_gt hsc_pos)
      have hcs0 : a.castSucc = 0 := Fin.ext ha0
      have hq_seg : q ∈ segment ℝ p₀ (V 0) := by
        rw [hSegIff]
        refine ⟨α₁, hα₁, by linarith, ?_⟩
        rw [hq_eq, hcs0, hα₂_0, zero_smul, add_zero, show α₀ = 1 - α₁ from by linarith]
      exact hqNotB (hSegP0V0 hq_seg)
    · have hcs_pos : 0 < (w_coarse a.castSucc).1 :=
        hVint a.castSucc ha0 (by have := a.isLt; dsimp; omega)
      have hα₁_0 : α₁ = 0 := (mul_eq_zero.mp hz1).resolve_right (ne_of_gt hcs_pos)
      by_cases haL : a.val + 1 = K₁
      · have hscL : a.succ = Fin.last K₁ := Fin.ext haL
        have hq_seg : q ∈ segment ℝ p₀ (V (Fin.last K₁)) := by
          rw [hSegIff]
          refine ⟨α₂, hα₂, by linarith, ?_⟩
          rw [hq_eq, hscL, hα₁_0, zero_smul, add_zero, show α₀ = 1 - α₂ from by linarith]
        exact hqNotB (hSegP0VL hq_seg)
      · have hsc_pos : 0 < (w_coarse a.succ).1 :=
          hVint a.succ (by dsimp; omega) (by dsimp; exact haL)
        have hα₂_0 : α₂ = 0 := (mul_eq_zero.mp hz2).resolve_right (ne_of_gt hsc_pos)
        have hq_p0 : q = p₀ := by
          rw [hq_eq, hα₁_0, hα₂_0, show α₀ = 1 from by linarith]
          simp
        rw [hq_p0] at hqNotB
        exact hqNotB (hSegP0V0 (left_mem_segment ℝ p₀ (V 0)))

  have hU1_eq_sdiff : U₁ = O_plus \ F_out := by
    ext q
    constructor
    · intro hqU
      have hqO : q ∈ O_plus := hU1_sub_Oplus hqU
      refine ⟨hqO, ?_⟩
      intro hqF
      rcases Set.mem_iUnion.mp hqF with ⟨b, hqb, hfb_ge⟩
      rcases Set.mem_iUnion.mp hqU.1 with ⟨a, ha⟩
      rcases (hTriHullBary p₀ (V a.castSucc) (V a.succ) q).mp ha with
        ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, hq_eq⟩
      have hΔ_pos : 0 < det2D (V a.castSucc - p₀) (V a.succ - p₀) := hVDetP0 a
      have hΔ_ne : det2D (V a.castSucc - p₀) (V a.succ - p₀) ≠ 0 := ne_of_gt hΔ_pos
      obtain ⟨hc1_eq, hc2_eq⟩ := hCramerCoeffs hΔ_ne hα hq_eq
      have hqa : q ∈ C_tilde a := by
        refine ⟨?_, ?_⟩
        · have : 0 ≤ det2D (q - p₀) (V a.succ - p₀) / det2D (V a.castSucc - p₀) (V a.succ - p₀) := by
            rw [hc1_eq]; exact hα₁
          exact ((div_nonneg_iff.mp this).resolve_right (fun ⟨_, h⟩ => by linarith)).1
        · have : 0 ≤ det2D (V a.castSucc - p₀) (q - p₀) / det2D (V a.castSucc - p₀) (V a.succ - p₀) := by
            rw [hc2_eq]; exact hα₂
          exact ((div_nonneg_iff.mp this).resolve_right (fun ⟨_, h⟩ => by linarith)).1
      have hfa_eq : f_tilde a q = α₁ + α₂ := by
        dsimp [f_tilde]
        rw [add_div, hc1_eq, hc2_eq]
      change 1 ≤ f_tilde b q at hfb_ge
      have hagree := hCoarseAgree a b hqa hqb
      have hα₀_0 : α₀ = 0 := by linarith
      have hq_edge : q ∈ segment ℝ (V a.castSucc) (V a.succ) := by
        rw [hSegIff]
        refine ⟨α₂, hα₂, by linarith, ?_⟩
        rw [hq_eq, hα₀_0, zero_smul, zero_add, show α₁ = 1 - α₂ from by linarith]
      have hq_bdry : q ∈ B_rim := by
        change q ∈ ⋃ r : Fin P_rim.length, segment ℝ (P r) (Pnxt r)
        rw [hBdryEq]
        exact Or.inr (Set.mem_iUnion.mpr ⟨a, hq_edge⟩)
      exact hqU.2 hq_bdry
    · rintro ⟨hqO, hqNotF⟩
      change 0 < (ψ q).1 at hqO
      have hqH : q ∈ H_plus := show 0 ≤ (ψ q).1 from le_of_lt hqO
      obtain ⟨a, hqa⟩ := hHplusCover q hqH
      have hfa_lt : f_tilde a q < 1 := by
        by_contra hge
        rw [not_lt] at hge
        exact hqNotF (Set.mem_iUnion.mpr ⟨a, hqa, hge⟩)
      have hΔ_pos : 0 < det2D (V a.castSucc - p₀) (V a.succ - p₀) := hVDetP0 a
      have hΔ_ne : det2D (V a.castSucc - p₀) (V a.succ - p₀) ≠ 0 := ne_of_gt hΔ_pos
      let c₁ : ℝ := det2D (q - p₀) (V a.succ - p₀) / det2D (V a.castSucc - p₀) (V a.succ - p₀)
      let c₂ : ℝ := det2D (V a.castSucc - p₀) (q - p₀) / det2D (V a.castSucc - p₀) (V a.succ - p₀)
      have hc1 : 0 ≤ c₁ := div_nonneg hqa.1 (le_of_lt hΔ_pos)
      have hc2 : 0 ≤ c₂ := div_nonneg hqa.2 (le_of_lt hΔ_pos)
      have hf_eq : f_tilde a q = c₁ + c₂ := add_div _ _ _
      have hqD1 : q ∈ D₁ := by
        refine Set.mem_iUnion.mpr ⟨a, (hTriHullBary p₀ (V a.castSucc) (V a.succ) q).mpr ?_⟩
        exact ⟨1 - c₁ - c₂, c₁, c₂, by linarith, hc1, hc2, by ring, (hCramerDecomp q hΔ_ne).2⟩
      refine ⟨hqD1, ?_⟩
      intro hqB
      have hqB' : q ∈ segment ℝ (V (Fin.last K₁)) (V 0) ∪
          (⋃ b : Fin K₁, segment ℝ (V b.castSucc) (V b.succ)) := by
        rwa [← hBdryEq]
      rcases hqB' with hq_vert | hq_edges
      · rcases (hSegIff _ _ _).mp hq_vert with ⟨s, _, _, hq_s⟩
        have hq1 : q.1 = p₀.1 := by
          have h := congrArg Prod.fst hq_s
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hVL_x, hV0_x] at h
          linarith
        have hpsi0 : (ψ q).1 = 0 := by dsimp [ψ]; rw [hq1]; ring
        linarith
      · rcases Set.mem_iUnion.mp hq_edges with ⟨b, hb⟩
        rcases (hSegIff _ _ _).mp hb with ⟨s, hs0, hs1, hq_s⟩
        have hΔb_pos : 0 < det2D (V b.castSucc - p₀) (V b.succ - p₀) := hVDetP0 b
        have hΔb_ne : det2D (V b.castSucc - p₀) (V b.succ - p₀) ≠ 0 := ne_of_gt hΔb_pos
        have hq_aff : q = (0 : ℝ) • p₀ + (1 - s) • V b.castSucc + s • V b.succ := by
          rw [hq_s]; simp
        obtain ⟨hcb1, hcb2⟩ := hCramerCoeffs hΔb_ne (by ring : 0 + (1 - s) + s = 1) hq_aff
        have hqb : q ∈ C_tilde b := by
          refine ⟨?_, ?_⟩
          · have : 0 ≤ det2D (q - p₀) (V b.succ - p₀) / det2D (V b.castSucc - p₀) (V b.succ - p₀) := by
              rw [hcb1]; linarith
            exact ((div_nonneg_iff.mp this).resolve_right (fun ⟨_, h⟩ => by linarith)).1
          · have : 0 ≤ det2D (V b.castSucc - p₀) (q - p₀) / det2D (V b.castSucc - p₀) (V b.succ - p₀) := by
              rw [hcb2]; exact hs0
            exact ((div_nonneg_iff.mp this).resolve_right (fun ⟨_, h⟩ => by linarith)).1
        have hfb_1 : f_tilde b q = 1 := by
          dsimp [f_tilde]
          rw [add_div, hcb1, hcb2]
          ring
        exact hqNotF (Set.mem_iUnion.mpr ⟨b, hqb, le_of_eq hfb_1.symm⟩)

  have hOpenU1 : IsOpen U₁ := by
    rw [hU1_eq_sdiff]
    exact IsOpen.sdiff hOpenOplus hClosedFout

  
  let W_wedge : Fin K₁ → Set (ℝ × ℝ) := fun a =>
    {q | q ∈ O_plus ∧ ∃ α₀ α₁ α₂ : ℝ,
      0 < α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
      q = α₀ • p₀ + α₁ • V a.castSucc + α₂ • V a.succ}

  have hU1_eq_W : U₁ = ⋃ a : Fin K₁, W_wedge a := by
    rw [hU1_eq_sdiff]
    ext q
    constructor
    · rintro ⟨hqO, hqNotF⟩
      change 0 < (ψ q).1 at hqO
      obtain ⟨a, hqa⟩ := hHplusCover q (show 0 ≤ (ψ q).1 from le_of_lt hqO)
      have hfa_lt : f_tilde a q < 1 := by
        by_contra hge
        rw [not_lt] at hge
        exact hqNotF (Set.mem_iUnion.mpr ⟨a, hqa, hge⟩)
      have hΔ_pos : 0 < det2D (V a.castSucc - p₀) (V a.succ - p₀) := hVDetP0 a
      have hΔ_ne : det2D (V a.castSucc - p₀) (V a.succ - p₀) ≠ 0 := ne_of_gt hΔ_pos
      let c₁ : ℝ := det2D (q - p₀) (V a.succ - p₀) / det2D (V a.castSucc - p₀) (V a.succ - p₀)
      let c₂ : ℝ := det2D (V a.castSucc - p₀) (q - p₀) / det2D (V a.castSucc - p₀) (V a.succ - p₀)
      have hc1 : 0 ≤ c₁ := div_nonneg hqa.1 (le_of_lt hΔ_pos)
      have hc2 : 0 ≤ c₂ := div_nonneg hqa.2 (le_of_lt hΔ_pos)
      have hf_eq : f_tilde a q = c₁ + c₂ := add_div _ _ _
      refine Set.mem_iUnion.mpr ⟨a, hqO, 1 - c₁ - c₂, c₁, c₂, by linarith, hc1, hc2, by ring,
        (hCramerDecomp q hΔ_ne).2⟩
    · intro hqW
      rcases Set.mem_iUnion.mp hqW with ⟨a, hqO, α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, hq_eq⟩
      refine ⟨hqO, ?_⟩
      intro hqF
      rcases Set.mem_iUnion.mp hqF with ⟨b, hqb, hfb_ge⟩
      change 1 ≤ f_tilde b q at hfb_ge
      have hΔ_pos : 0 < det2D (V a.castSucc - p₀) (V a.succ - p₀) := hVDetP0 a
      have hΔ_ne : det2D (V a.castSucc - p₀) (V a.succ - p₀) ≠ 0 := ne_of_gt hΔ_pos
      obtain ⟨hc1, hc2⟩ := hCramerCoeffs hΔ_ne hα hq_eq
      have hqa : q ∈ C_tilde a := by
        refine ⟨?_, ?_⟩
        · have : 0 ≤ det2D (q - p₀) (V a.succ - p₀) / det2D (V a.castSucc - p₀) (V a.succ - p₀) := by
            rw [hc1]; exact hα₁
          exact ((div_nonneg_iff.mp this).resolve_right (fun ⟨_, h⟩ => by linarith)).1
        · have : 0 ≤ det2D (V a.castSucc - p₀) (q - p₀) / det2D (V a.castSucc - p₀) (V a.succ - p₀) := by
            rw [hc2]; exact hα₂
          exact ((div_nonneg_iff.mp this).resolve_right (fun ⟨_, h⟩ => by linarith)).1
      have hfa : f_tilde a q = α₁ + α₂ := by dsimp [f_tilde]; rw [add_div, hc1, hc2]
      have hagree := hCoarseAgree a b hqa hqb
      linarith

  have hConvW : ∀ a : Fin K₁, Convex ℝ (W_wedge a) := by
    rintro a x ⟨hxO, α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
             y ⟨hyO, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, rfl⟩ t₁ t₂ ht₁ ht₂ htsum
    change 0 < (ψ _).1 at hxO hyO
    have hPosComb : ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < t₁ * u + t₂ * v := by
      intro u v hu hv
      rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
      · have ht₂_1 : t₂ = 1 := by linarith
        rw [zero_mul, zero_add, ht₂_1, one_mul]
        exact hv
      · exact add_pos_of_pos_of_nonneg (mul_pos ht₁_pos hu) (mul_nonneg ht₂ (le_of_lt hv))
    refine ⟨?_, t₁ * α₀ + t₂ * β₀, t₁ * α₁ + t₂ * β₁, t₁ * α₂ + t₂ * β₂,
      hPosComb hα₀ hβ₀,
      add_nonneg (mul_nonneg ht₁ hα₁) (mul_nonneg ht₂ hβ₁),
      add_nonneg (mul_nonneg ht₁ hα₂) (mul_nonneg ht₂ hβ₂),
      by linear_combination t₁ * hα + t₂ * hβ + htsum, ?_⟩
    · change 0 < (ψ _).1
      have hpsi_lin : (ψ (t₁ • (α₀ • p₀ + α₁ • V a.castSucc + α₂ • V a.succ) +
          t₂ • (β₀ • p₀ + β₁ • V a.castSucc + β₂ • V a.succ))).1 =
          t₁ * (ψ (α₀ • p₀ + α₁ • V a.castSucc + α₂ • V a.succ)).1 +
          t₂ * (ψ (β₀ • p₀ + β₁ • V a.castSucc + β₂ • V a.succ)).1 := by
        dsimp [ψ]
        linear_combination (sgn_x * p₀.1) * htsum
      rw [hpsi_lin]
      exact hPosComb hxO hyO
    · ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        ring

  let P_pref : ℕ → Set (ℝ × ℝ) := fun n =>
    {q | ∃ a : Fin K₁, a.val ≤ n ∧ q ∈ W_wedge a}

  have hPreconnPref : ∀ (n : ℕ), n < K₁ → IsPreconnected (P_pref n) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hEq : P_pref 0 = W_wedge ⟨0, hn⟩ := by
        ext q
        simp only [P_pref, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨a, ha0, hq⟩
          have ha_eq : a = ⟨0, hn⟩ := Fin.ext (Nat.eq_zero_of_le_zero ha0)
          rwa [← ha_eq]
        · intro hq
          exact ⟨⟨0, hn⟩, le_rfl, hq⟩
      rw [hEq]
      exact (hConvW ⟨0, hn⟩).isPreconnected
    | succ n ih =>
      intro hn1
      let a_n : Fin K₁ := ⟨n, by omega⟩
      let a_n1 : Fin K₁ := ⟨n + 1, hn1⟩
      have hEq : P_pref (n + 1) = P_pref n ∪ W_wedge a_n1 := by
        ext q
        simp only [P_pref, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨a, ha_le, hq⟩
          rcases Nat.of_le_succ ha_le with hle | heq
          · exact Or.inl ⟨a, hle, hq⟩
          · have ha_eq : a = a_n1 := Fin.ext heq
            rw [ha_eq] at hq
            exact Or.inr hq
        · rintro (⟨a, ha_le, hq⟩ | hq)
          · exact ⟨a, Nat.le_succ_of_le ha_le, hq⟩
          · exact ⟨a_n1, le_rfl, hq⟩
      let m_mid : ℝ × ℝ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • V a_n.succ
      have hmO : m_mid ∈ O_plus := by
        change 0 < (ψ m_mid).1
        have hpos : 0 < (w_coarse a_n.succ).1 :=
          hVint a_n.succ (by dsimp [a_n]; omega) (by dsimp [a_n]; omega)
        have hpsi : (ψ m_mid).1 = (1 / 2 : ℝ) * (w_coarse a_n.succ).1 := by
          dsimp [ψ, m_mid, w_coarse]
          ring
        linarith
      have hm_an : m_mid ∈ W_wedge a_n := by
        refine ⟨hmO, 1 / 2, 0, 1 / 2, by norm_num, le_rfl, by norm_num, by norm_num, ?_⟩
        dsimp [m_mid]; simp
      have hm_an1 : m_mid ∈ W_wedge a_n1 := by
        have hV_eq : V a_n1.castSucc = V a_n.succ := rfl
        refine ⟨hmO, 1 / 2, 1 / 2, 0, by norm_num, by norm_num, le_rfl, by norm_num, ?_⟩
        rw [hV_eq]; dsimp [m_mid]; simp
      rw [hEq]
      exact IsPreconnected.union m_mid ⟨a_n, le_rfl, hm_an⟩ hm_an1
        (ih (by omega)) (hConvW a_n1).isPreconnected

  have hPreconnU1 : IsPreconnected U₁ := by
    have hEq : U₁ = P_pref (K₁ - 1) := by
      rw [hU1_eq_W]
      ext q
      simp only [Set.mem_iUnion, P_pref, Set.mem_ofPred_eq]
      exact ⟨fun ⟨a, hq⟩ => ⟨a, by have := a.isLt; omega, hq⟩,
             fun ⟨a, _, hq⟩ => ⟨a, hq⟩⟩
    rw [hEq]
    exact hPreconnPref (K₁ - 1) (by omega)

  have hExistsHorizEdge : ∃ a : Fin K₁,
      (w_coarse a.castSucc).2 ≤ 0 ∧ 0 < (w_coarse a.succ).2 := by
    have hStep : ∀ (j : ℕ) (hj : j ≤ K₁),
        0 < (w_coarse ⟨j, by omega⟩).2 →
        ∃ a : Fin K₁, (w_coarse a.castSucc).2 ≤ 0 ∧ 0 < (w_coarse a.succ).2 := by
      intro j
      induction j with
      | zero =>
        intro _ hpos0
        have h0_eq : (⟨0, by omega⟩ : Fin (K₁ + 1)) = 0 := Fin.ext rfl
        rw [h0_eq] at hpos0
        dsimp [w_coarse, ψ] at hpos0
        linarith
      | succ j ih =>
        intro hj1 hpos_succ
        rcases le_or_gt ((w_coarse ⟨j, by omega⟩).2) 0 with hle | hgt
        · exact ⟨⟨j, by omega⟩, hle, hpos_succ⟩
        · exact ih (by omega) hgt
    have hLastEq : (⟨K₁, by omega⟩ : Fin (K₁ + 1)) = Fin.last K₁ := Fin.ext rfl
    exact hStep K₁ le_rfl (by rw [hLastEq]; exact hyL_pos)

  obtain ⟨a_star, hy_minus_le, hy_plus_pos⟩ := hExistsHorizEdge
  let y_minus : ℝ := (w_coarse a_star.castSucc).2
  let y_plus : ℝ := (w_coarse a_star.succ).2
  have hdy_pos : 0 < y_plus - y_minus := by dsimp [y_plus, y_minus]; linarith
  have hdy_ne : y_plus - y_minus ≠ 0 := ne_of_gt hdy_pos
  let t_star : ℝ := (-y_minus) / (y_plus - y_minus)
  have ht_star0 : 0 ≤ t_star := div_nonneg (by dsimp [y_minus]; linarith) (le_of_lt hdy_pos)
  have h1mt_star : 1 - t_star = y_plus / (y_plus - y_minus) := by
    dsimp [t_star]; field_simp [hdy_ne]; ring
  have h1mt_pos : 0 < 1 - t_star := by
    rw [h1mt_star]; exact div_pos hy_plus_pos hdy_pos

  let q_cross : ℝ × ℝ := (1 - t_star) • V a_star.castSucc + t_star • V a_star.succ
  have hV_cs_y : (V a_star.castSucc).2 = p₀.2 + sgn_x * y_minus := by
    dsimp [y_minus, w_coarse, ψ]
    calc (V a_star.castSucc).2
        = p₀.2 + (sgn_x * sgn_x) * ((V a_star.castSucc).2 - p₀.2) := by rw [hsgn_sq]; ring
      _ = p₀.2 + sgn_x * (sgn_x * ((V a_star.castSucc).2 - p₀.2)) := by ring
  have hV_sc_y : (V a_star.succ).2 = p₀.2 + sgn_x * y_plus := by
    dsimp [y_plus, w_coarse, ψ]
    calc (V a_star.succ).2
        = p₀.2 + (sgn_x * sgn_x) * ((V a_star.succ).2 - p₀.2) := by rw [hsgn_sq]; ring
      _ = p₀.2 + sgn_x * (sgn_x * ((V a_star.succ).2 - p₀.2)) := by ring

  have hqcross_2 : q_cross.2 = p₀.2 := by
    dsimp only [q_cross]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hV_cs_y, hV_sc_y]
    rw [h1mt_star]
    dsimp only [t_star]
    field_simp [hdy_ne]
    ring

  let x_cross : ℝ := sgn_x * (q_cross.1 - q_ctr.1)
  have hxcross_pos : 0 < x_cross := by
    let A_q : ℝ × ℝ := V a_star.castSucc - q_ctr
    let B_q : ℝ × ℝ := V a_star.succ - q_ctr
    have hAqBq_y : (1 - t_star) * A_q.2 + t_star * B_q.2 = 0 := by
      have h : (1 - t_star) * A_q.2 + t_star * B_q.2 = q_cross.2 - q_ctr.2 := by
        dsimp [A_q, B_q, q_cross]; ring
      rw [h, hqcross_2, hq_y, sub_self]
    have hdy_eq : y_plus - y_minus = sgn_x * (B_q.2 - A_q.2) := by
      dsimp [y_plus, y_minus, w_coarse, ψ, A_q, B_q]
      rw [hq_y]
      ring
    have hx_eq : x_cross = sgn_x * ((1 - t_star) * A_q.1 + t_star * B_q.1) := by
      dsimp [x_cross, q_cross, A_q, B_q]
      ring
    have hprod_det : (y_plus - y_minus) * x_cross = det2D A_q B_q := by
      rw [hdy_eq, hx_eq]
      calc (sgn_x * (B_q.2 - A_q.2)) * (sgn_x * ((1 - t_star) * A_q.1 + t_star * B_q.1))
          = (sgn_x * sgn_x) * ((B_q.2 - A_q.2) * ((1 - t_star) * A_q.1 + t_star * B_q.1)) := by ring
        _ = (B_q.2 - A_q.2) * ((1 - t_star) * A_q.1 + t_star * B_q.1) -
              (B_q.1 - A_q.1) * ((1 - t_star) * A_q.2 + t_star * B_q.2) := by
              rw [hsgn_sq, one_mul, hAqBq_y, mul_zero, sub_zero]
        _ = det2D A_q B_q := by dsimp [det2D]; ring
    have hdet_pos : 0 < det2D A_q B_q := hVDetQ a_star
    nlinarith

  have hqctr_mem_U1 : q_ctr ∈ U₁ := by
    rw [hU1_eq_W]
    refine Set.mem_iUnion.mpr ⟨a_star, hq_x, ?_⟩
    let ε_u : ℝ := sgn_x * (q_ctr.1 - p₀.1)
    have hε_pos : 0 < ε_u := hq_x
    have hsum_pos : 0 < ε_u + x_cross := add_pos hε_pos hxcross_pos
    have hsum_ne : ε_u + x_cross ≠ 0 := ne_of_gt hsum_pos
    let α₀ : ℝ := x_cross / (ε_u + x_cross)
    let β : ℝ := ε_u / (ε_u + x_cross)
    have hα₀_pos : 0 < α₀ := div_pos hxcross_pos hsum_pos
    have hβ_pos : 0 < β := div_pos hε_pos hsum_pos
    have hαβ : α₀ + β = 1 := by dsimp [α₀, β]; field_simp [hsum_ne]; ring
    have hqctr_1 : q_ctr.1 = p₀.1 + sgn_x * ε_u := by
      dsimp [ε_u]
      calc q_ctr.1 = p₀.1 + (sgn_x * sgn_x) * (q_ctr.1 - p₀.1) := by rw [hsgn_sq]; ring
        _ = p₀.1 + sgn_x * (sgn_x * (q_ctr.1 - p₀.1)) := by ring
    have hqcross_1 : q_cross.1 = p₀.1 + sgn_x * (ε_u + x_cross) := by
      dsimp [ε_u, x_cross]
      calc q_cross.1 = p₀.1 + (sgn_x * sgn_x) * (q_cross.1 - p₀.1) := by rw [hsgn_sq]; ring
        _ = p₀.1 + sgn_x * (sgn_x * (q_ctr.1 - p₀.1) + sgn_x * (q_cross.1 - q_ctr.1)) := by ring
    have hqctr_comb : q_ctr = α₀ • p₀ + β • q_cross := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hqctr_1, hqcross_1]
        dsimp only [α₀, β]
        field_simp [hsum_ne]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hq_y, hqcross_2]
        linear_combination -p₀.2 * hαβ
    refine ⟨α₀, β * (1 - t_star), β * t_star, hα₀_pos,
      mul_nonneg (le_of_lt hβ_pos) (le_of_lt h1mt_pos),
      mul_nonneg (le_of_lt hβ_pos) ht_star0,
      by linear_combination hαβ, ?_⟩
    rw [hqctr_comb]
    dsimp only [q_cross]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      ring

  have hU2_sub_U1 : U₂ ⊆ U₁ := by
    have hDisjOr := (isPreconnected_iff_subset_of_disjoint.mp hPreconnU2)
      U₁ (D₁ᶜ) hOpenU1 (isOpen_compl_iff.mpr hClosedD1)
      (by
        rintro q ⟨_, hqNotB⟩
        by_cases hqD1 : q ∈ D₁
        · exact Or.inl ⟨hqD1, hqNotB⟩
        · exact Or.inr hqD1)
      (by
        ext q
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, ⟨hqD1, _⟩, hnqD1⟩
        exact hnqD1 hqD1)
    rcases hDisjOr with hsub | hsub_compl
    · exact hsub
    · exfalso
      exact (hsub_compl hqctr_mem_U2) hqctr_mem_U1.1

  have hU1_sub_U2 : U₁ ⊆ U₂ := by
    have hDisjOr := (isPreconnected_iff_subset_of_disjoint.mp hPreconnU1)
      U₂ (D₂ᶜ) hOpenU2 (isOpen_compl_iff.mpr hClosedD2)
      (by
        rintro q ⟨_, hqNotB⟩
        by_cases hqD2 : q ∈ D₂
        · exact Or.inl ⟨hqD2, hqNotB⟩
        · exact Or.inr hqD2)
      (by
        ext q
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, ⟨hqD2, _⟩, hnqD2⟩
        exact hnqD2 hqD2)
    rcases hDisjOr with hsub | hsub_compl
    · exact hsub
    · exfalso
      exact (hsub_compl hqctr_mem_U1) hqctr_mem_U2.1

  have hU_eq : U₁ = U₂ := Set.Subset.antisymm hU1_sub_U2 hU2_sub_U1

  calc D₁ = U₁ ∪ B_rim := (Set.sdiff_union_of_subset hBdrySubD1).symm
    _ = U₂ ∪ B_rim := by rw [hU_eq]
    _ = D₂ := Set.sdiff_union_of_subset hBdrySubD2


theorem cut2cw_slanted_lid_fan_and_star_param (W₁₁ M₁_ext K' M₂_ext : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X₁ : Set (Fin W₁₁.n → ℝ))
    (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
    (T_K'_m T_K'_p : Set (Fin K'.n → ℝ))
    (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
    (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
    (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
    (r₂ r₃ c₁ δ s₂ : ℝ)
    (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
    (h' : Fin K'.n → ℝ)
    (ψ' y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ))
    (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
    (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (cyc₂_m cyc₂_p : List (Fin N₂))
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
    (vMap : Fin N₂ → Fin K'.n)
    (usOf : Fin N₂ → List (Fin N₂))
    (shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ)
    (mBotZ : Fin N₂ → Fin N₂ → Bool → ℝ)
    (pVertZ : Fin N₂ → Fin K'.n → ℝ)
    (qCtrOf : Fin N₂ → Bool → ℝ × ℝ)
    (tChainInt : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainInt : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n))
    (tChainBdry : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainBdry : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n))
    (bChainOf : Fin N₂ → Bool → List (Fin K'.n))
    (u : Fin N₂) (b : Bool)
    (cyc_lid : List (Fin (cut2cSdCard K'))) :
    IsCut2ETwoSidedAnnulusExcision W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁
      r₂ r₃ c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂
      K' ι_K' T_K'_m T_K'_p h' ψ' y₂' vMap
      M₂_ext ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ ψ_ext →
    IsCut2CSlantedStarSys K' T_K'_m T_K'_p h' ψ' y₂' c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p
      pFund sh₁ sh₂ vMap usOf shOf mBotZ pVertZ qCtrOf →
    ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
      ∀ v ∈ usOf u,
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
          (tChainInt u v b) (wChainInt u v b)) ∧
     ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      (∀ i : Fin (usOf u).length, i.val ≠ 0 → i.val ≠ (usOf u).length - 1 →
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u ((usOf u)[i.val]'i.isLt) b
          (tChainInt u ((usOf u)[i.val]'i.isLt) b) (wChainInt u ((usOf u)[i.val]'i.isLt) b)) ∧
      (∀ h0 : 0 < (usOf u).length,
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u ((usOf u)[0]'h0) b
          (tChainBdry u ((usOf u)[0]'h0) b) (wChainBdry u ((usOf u)[0]'h0) b)) ∧
      (∀ hL : (usOf u).length - 1 < (usOf u).length,
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u ((usOf u)[(usOf u).length - 1]'hL) b
          (tChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)
          (wChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)) ∧
      (∀ h0 : 0 < (usOf u).length, ∀ hL : (usOf u).length - 1 < (usOf u).length,
        IsCut2CBdryArcChain K' h' c₁ vMap u ((usOf u)[0]'h0)
          ((usOf u)[(usOf u).length - 1]'hL) b (bChainOf u b)))) →
    IsCombDisk2 (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) →
    IsBdryCycleWalk2 (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) cyc_lid →
    (u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
      (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)) =
        (List.finRange (usOf u).length).flatMap (fun i =>
          let v := (usOf u)[i.val]'i.isLt
          (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).dropLast)) →
    (∀ h0 : 0 < (usOf u).length, ∀ hL : (usOf u).length - 1 < (usOf u).length,
      (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)) =
        (cut2cBdryEdgeRimSimps (vMap u) (vMap ((usOf u)[0]'h0))
          (tChainBdry u ((usOf u)[0]'h0) b) (wChainBdry u ((usOf u)[0]'h0) b)).dropLast ++
        ((List.finRange ((usOf u).length - 2)).flatMap (fun i =>
          let v := (usOf u)[i.val + 1]'(by omega)
          (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).dropLast)) ++
        (cut2cBdryEdgeRimSimps (vMap u) (vMap ((usOf u)[(usOf u).length - 1]'hL))
          (tChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)
          (wChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)).reverse ++
        cut2cBdryArcRimSimps (vMap u) (bChainOf u b)) →
    let Q_u := List.ofFn (fun i : Fin (usOf u).length =>
      cut2eAddZ1 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i))
    let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
    let P_rim := cut2cwRimVerts2D (pFund u) (usOf u) Q_u
      (fun v => mBotZ u v b) (fun w => pVertZ u w)
      (fun v => wChainInt u v b) (fun v => wChainBdry u v b) (bChainOf u b) isInt
    let D_lid := cut2cwLidSetP0 (pFund u) (usOf u) Q_u (fun v => mBotZ u v b) isInt
    let q_ctr := qCtrOf u b
    let M := P_rim.length
    let rimTri : Fin M → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun r =>
      (q_ctr, P_rim[r.val]'r.isLt, P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))
    P_rim.length = cyc_lid.length ∧
    3 ≤ M ∧
    (∀ r : Fin M, 0 < det2D ((rimTri r).2.1 - q_ctr) ((rimTri r).2.2 - q_ctr)) ∧
    (∀ r : Fin M, ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      cut2cwStarGauge q_ctr P_rim (α₀ • q_ctr + α₁ • (rimTri r).2.1 + α₂ • (rimTri r).2.2) = α₁ + α₂) ∧
    D_lid = (⋃ r : Fin M, triHull2D (rimTri r)) ∧
    (∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
      ∀ q ∈ triHull2D (rimTri r₁) ∩ triHull2D (rimTri r₂),
        q = q_ctr ∨
        ((r₁.val + 1) % M = r₂.val ∧ q ∈ segment ℝ q_ctr (P_rim[r₂.val]'r₂.isLt)) ∨
        ((r₂.val + 1) % M = r₁.val ∧ q ∈ segment ℝ q_ctr (P_rim[r₁.val]'r₁.isLt))) :=
by
  intro hExc hStarSys hChains _hDisk_lid hCyc_lid hCyc_int hCyc_bdry
    Q_u isInt P_rim D_lid q_ctr M rimTri

  
  obtain ⟨_, _, _, _, _, _, _, _, hStrip, _⟩ := hExc
  obtain ⟨hOriAnn, _hInjPFund, hPFundBounds, hPFundM, hPFundP, _hLiftSmall, hLiftInter, _hCover⟩ :=
    hStrip
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hDisj_mp, _⟩ := hOriAnn
  obtain ⟨hLiftInj, hUsSpec, _hBdsSymm, hSecLift, hqCtrSpec, hmBotSpec, hBdryArcSpec, _⟩ :=
    hStarSys

  let us := usOf u
  let k := us.length
  let p₀ := pFund u
  obtain ⟨hk3, hus_nd, hu_not_us, hUsBranch⟩ := hUsSpec u
  have hus_len : us.length = (usOf u).length := rfl
  have hk_def : k = us.length := rfl
  have hM_def : M = P_rim.length := rfl
  have hQlen : Q_u.length = us.length := List.length_ofFn
  have hCyc3 : 3 ≤ cyc_lid.length := hCyc_lid.1

  have hQGet : ∀ (idx : ℕ) (hidx : idx < us.length) (hQ : idx < Q_u.length),
      Q_u[idx]'hQ = cut2eAddZ1 (pFund (us[idx]'hidx)) (shOf u ⟨idx, hidx⟩) := by
    intro idx hidx hQ
    simp only [Q_u, List.getElem_ofFn]
    rfl

  
  have hTriHullBary : ∀ (A B C q : ℝ × ℝ),
      q ∈ triHull2D (A, B, C) ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          q = α₀ • A + α₁ • B + α₂ • C := by
    intro A B C q
    constructor
    · intro hq
      let BSet : Set (ℝ × ℝ) :=
        {z | ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          z = α₀ • A + α₁ • B + α₂ • C}
      have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ BSet := by
        rintro x (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ BSet := by
        rintro x ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
               y ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, rfl⟩ a c ha hc hac
        refine ⟨a * α₀ + c * β₀, a * α₁ + c * β₁, a * α₂ + c * β₂,
          add_nonneg (mul_nonneg ha hα₀) (mul_nonneg hc hβ₀),
          add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hc hβ₁),
          add_nonneg (mul_nonneg ha hα₂) (mul_nonneg hc hβ₂),
          by linear_combination a * hα + c * hβ + hac, ?_⟩
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          ring
      exact convexHull_min hSub hConv hq
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
      have hH_conv : Convex ℝ (triHull2D (A, B, C)) := convex_convexHull ℝ _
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
        have h12_ne : α₁ + α₂ ≠ 0 := ne_of_gt h12_pos
        let w : ℝ × ℝ := (α₁ / (α₁ + α₂)) • B + (α₂ / (α₁ + α₂)) • C
        have hw_mem : w ∈ triHull2D (A, B, C) :=
          hH_conv hB hC (div_nonneg hα₁ (le_of_lt h12_pos))
            (div_nonneg hα₂ (le_of_lt h12_pos)) (by field_simp)
        have hEq : α₀ • A + α₁ • B + α₂ • C = α₀ • A + (α₁ + α₂) • w := by
          dsimp only [w]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp <;> ring
        rw [hEq]
        exact hH_conv hA hw_mem hα₀ (le_of_lt h12_pos) (by linarith)

  have hBaryUniq2D : ∀ {A B C : ℝ × ℝ} {α₀ α₁ α₂ β₀ β₁ β₂ : ℝ},
      det2D (B - A) (C - A) ≠ 0 →
      α₀ + α₁ + α₂ = 1 →
      β₀ + β₁ + β₂ = 1 →
      α₀ • A + α₁ • B + α₂ • C = β₀ • A + β₁ • B + β₂ • C →
      α₀ = β₀ ∧ α₁ = β₁ ∧ α₂ = β₂ := by
    intro A B C α₀ α₁ α₂ β₀ β₁ β₂ hdet hα hβ hEq
    have h1 : α₀ * A.1 + α₁ * B.1 + α₂ * C.1 = β₀ * A.1 + β₁ * B.1 + β₂ * C.1 := by
      simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hEq
    have h2 : α₀ * A.2 + α₁ * B.2 + α₂ * C.2 = β₀ * A.2 + β₁ * B.2 + β₂ * C.2 := by
      simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hEq
    have hd1 : (α₁ - β₁) * det2D (B - A) (C - A) = 0 := by
      dsimp [det2D]
      linear_combination
        (C.2 - A.2) * h1 - (C.1 - A.1) * h2 -
          ((C.2 - A.2) * A.1 - (C.1 - A.1) * A.2) * hα +
          ((C.2 - A.2) * A.1 - (C.1 - A.1) * A.2) * hβ
    have hd2 : (α₂ - β₂) * det2D (B - A) (C - A) = 0 := by
      dsimp [det2D]
      linear_combination
        -(B.2 - A.2) * h1 + (B.1 - A.1) * h2 +
          ((B.2 - A.2) * A.1 - (B.1 - A.1) * A.2) * hα -
          ((B.2 - A.2) * A.1 - (B.1 - A.1) * A.2) * hβ
    have hα₁ : α₁ = β₁ := sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_right hdet)
    have hα₂ : α₂ = β₂ := sub_eq_zero.mp ((mul_eq_zero.mp hd2).resolve_right hdet)
    exact ⟨by linarith, hα₁, hα₂⟩

  have hSegIff : ∀ (A B q : ℝ × ℝ),
      q ∈ segment ℝ A B ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ q = (1 - s) • A + s • B := by
    intro A B q
    constructor
    · rintro ⟨a, c, ha, hc, hac, rfl⟩
      refine ⟨c, hc, by linarith, ?_⟩
      have ha_eq : a = 1 - c := by linarith
      subst ha_eq; rfl
    · rintro ⟨s, hs0, hs1, rfl⟩
      exact ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩

  
  have hSubSegLen : ∀ (A B : ℝ × ℝ) (S : ℕ), (cut2cwSubSegPts A B S).length = S := by
    intro A B S
    simp [cut2cwSubSegPts]

  have hSumConst : ∀ (m c : ℕ), ((List.finRange m).map (fun _ => c)).sum = m * c := by
    intro m c
    have hrep : (List.finRange m).map (fun _ => c) = List.replicate m c := by
      rw [List.map_const', List.length_finRange]
    rw [hrep, List.sum_replicate, smul_eq_mul]

  have hIntRimDropLen : ∀ (v_u v_v : Fin K'.n)
      (tChain : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wChain : List (Fin K'.n)),
      2 ≤ tChain.length →
      wChain.length + 1 = tChain.length →
      ((cut2cIntEdgeRimSimps v_u v_v tChain wChain).dropLast).length = 2 * wChain.length := by
    intro v_u v_v tChain wChain ht2 hwt
    have ht_ne : tChain ≠ [] := by
      intro hnil
      simp [hnil] at ht2
    have hfull : (cut2cIntEdgeRimSimps v_u v_v tChain wChain).length = 2 * wChain.length + 1 := by
      unfold cut2cIntEdgeRimSimps
      rw [List.getLast?_eq_some_getLast ht_ne]
      simp only [List.length_append, List.length_flatMap, List.length_cons, List.length_nil]
      rw [hSumConst wChain.length 2]
      omega
    rw [List.length_dropLast, hfull]
    omega

  have hBdryRimFullLen : ∀ (v_u v_v : Fin K'.n)
      (tChain : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wChain : List (Fin K'.n)),
      (cut2cBdryEdgeRimSimps v_u v_v tChain wChain).length = 2 * wChain.length := by
    intro v_u v_v tChain wChain
    unfold cut2cBdryEdgeRimSimps
    rw [List.length_flatMap]
    simp only [List.length_cons, List.length_nil]
    rw [hSumConst wChain.length 2]
    omega

  have hLenP : P_rim.length = cyc_lid.length := by
    by_cases hu_int : u ∉ cyc₂_m ∧ u ∉ cyc₂_p
    · have hisInt : isInt = true := decide_eq_true hu_int
      have hCycEq := congrArg List.length (hCyc_int hu_int)
      rw [List.length_map, List.length_flatMap] at hCycEq
      have hPRimLen : P_rim.length =
          ((List.finRange k).map (fun i : Fin k =>
            let v := us[i.val]'i.isLt
            (wChainInt u v b).length + (wChainInt u v b).length)).sum := by
        dsimp only [P_rim, cut2cwRimVerts2D, us, k]
        rw [hisInt, if_pos rfl, List.length_flatMap]
        congr 1
        refine List.map_congr_left ?_
        intro i _
        rw [List.length_append, hSubSegLen, hSubSegLen]
      rw [hPRimLen, hCycEq]
      congr 1
      refine List.map_congr_left ?_
      intro i _
      have hv_mem : (usOf u)[i.val]'i.isLt ∈ usOf u := List.getElem_mem _
      have hCh := hChains.1 hu_int _ hv_mem
      dsimp only [Function.comp_def, us]
      rw [hIntRimDropLen _ _ _ _ hCh.2.2.2.1 hCh.2.2.2.2.1]
      omega
    · have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p := by
        by_cases hm : u ∈ cyc₂_m
        · exact Or.inl hm
        · by_cases hp : u ∈ cyc₂_p
          · exact Or.inr hp
          · exact absurd ⟨hm, hp⟩ hu_int
      have hisInt : isInt = false := decide_eq_false hu_int
      have h0 : 0 < (usOf u).length := by omega
      have hL : (usOf u).length - 1 < (usOf u).length := by omega
      obtain ⟨hChInt, hChB0, hChBL, _hChArc⟩ := hChains.2 hu_bdry
      have hm0_pos : 1 ≤ (wChainBdry u ((usOf u)[0]'h0) b).length := by
        have hB0 := hChB0 h0
        have := hB0.1; have := hB0.2.1
        omega
      have hmL_pos : 1 ≤ (wChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b).length := by
        have hBL := hChBL hL
        have := hBL.1; have := hBL.2.1
        omega
      have hCycEq := congrArg List.length (hCyc_bdry h0 hL hu_bdry)
      rw [List.length_map, List.length_append, List.length_append, List.length_append,
        List.length_dropLast, hBdryRimFullLen, List.length_flatMap,
        List.length_reverse, hBdryRimFullLen] at hCycEq
      have hPiece2Eq :
          ((List.finRange ((usOf u).length - 2)).map (fun j : Fin ((usOf u).length - 2) =>
            (wChainInt u ((usOf u)[j.val + 1]'(by omega)) b).length +
            (wChainInt u ((usOf u)[j.val + 1]'(by omega)) b).length)).sum =
          ((List.finRange ((usOf u).length - 2)).map (fun i : Fin ((usOf u).length - 2) =>
            ((cut2cIntEdgeRimSimps (vMap u) (vMap ((usOf u)[i.val + 1]'(by omega)))
              (tChainInt u ((usOf u)[i.val + 1]'(by omega)) b)
              (wChainInt u ((usOf u)[i.val + 1]'(by omega)) b)).dropLast).length)).sum := by
        congr 1
        refine List.map_congr_left ?_
        intro j _
        let idx : Fin (usOf u).length := ⟨j.val + 1, by omega⟩
        have hCh := hChInt idx (by dsimp [idx]; omega) (by dsimp [idx]; omega)
        have hdrop := hIntRimDropLen (vMap u) (vMap ((usOf u)[idx.val]'idx.isLt))
          (tChainInt u ((usOf u)[idx.val]'idx.isLt) b)
          (wChainInt u ((usOf u)[idx.val]'idx.isLt) b) hCh.2.2.2.1 hCh.2.2.2.2.1
        dsimp only [idx] at hdrop ⊢
        rw [hdrop]
        omega
      have hPiece4Eq :
          ((List.finRange (bChainOf u b).reverse.length).flatMap (fun r =>
            let w_r := (bChainOf u b).reverse[r.val]'r.isLt
            let P_r : ℝ × ℝ := (p₀.1, pVertZ u w_r)
            if hr : r.val + 1 < (bChainOf u b).reverse.length then
              let P_nxt : ℝ × ℝ := (p₀.1, pVertZ u ((bChainOf u b).reverse[r.val + 1]'hr))
              [P_r, (1 / 2 : ℝ) • P_r + (1 / 2 : ℝ) • P_nxt]
            else
              [P_r])).length =
          (cut2cBdryArcRimSimps (vMap u) (bChainOf u b)).length := by
        unfold cut2cBdryArcRimSimps
        rw [List.length_flatMap, List.length_flatMap]
        congr 1
        refine List.map_congr_left ?_
        intro r _
        split_ifs <;> rfl
      have hPRim_eq : P_rim = cut2cwRimVerts2D (pFund u) (usOf u) Q_u
          (fun v => mBotZ u v b) (fun w => pVertZ u w)
          (fun v => wChainInt u v b) (fun v => wChainBdry u v b) (bChainOf u b) false := by
        dsimp only [P_rim]
        rw [hisInt]
      have hPRimUnfold : P_rim.length =
          (2 * (wChainBdry u ((usOf u)[0]'h0) b).length - 1) +
          ((List.finRange ((usOf u).length - 2)).map (fun j : Fin ((usOf u).length - 2) =>
            (wChainInt u ((usOf u)[j.val + 1]'(by omega)) b).length +
            (wChainInt u ((usOf u)[j.val + 1]'(by omega)) b).length)).sum +
          ((2 * (wChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b).length - 1) + 1) +
          (cut2cBdryArcRimSimps (vMap u) (bChainOf u b)).length := by
        rw [hPRim_eq]
        unfold cut2cwRimVerts2D
        dsimp only
        rw [if_neg Bool.false_ne_true, dif_pos hk3]
        rw [List.length_append, List.length_append, List.length_append]
        rw [hSubSegLen, List.length_append, hSubSegLen, List.length_singleton, hPiece4Eq]
        rw [List.length_flatMap]
        congr 3
        congr 1
        refine List.map_congr_left ?_
        intro j _
        rw [List.length_append, hSubSegLen, hSubSegLen]
      have hCycEq' : cyc_lid.length =
          (2 * (wChainBdry u ((usOf u)[0]'h0) b).length - 1) +
          ((List.finRange ((usOf u).length - 2)).map (fun i : Fin ((usOf u).length - 2) =>
            ((cut2cIntEdgeRimSimps (vMap u) (vMap ((usOf u)[i.val + 1]'(by omega)))
              (tChainInt u ((usOf u)[i.val + 1]'(by omega)) b)
              (wChainInt u ((usOf u)[i.val + 1]'(by omega)) b)).dropLast).length)).sum +
          2 * (wChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b).length +
          (cut2cBdryArcRimSimps (vMap u) (bChainOf u b)).length := by
        simpa only [Function.comp_def] using hCycEq
      rw [hPRimUnfold, hPiece2Eq, hCycEq']
      omega

  have hM3 : 3 ≤ M := by
    change 3 ≤ P_rim.length
    omega

  
  have hUnivStarGauge : ∀ (c₀ : ℝ × ℝ) (P : List (ℝ × ℝ)),
      3 ≤ P.length →
      let L := P.length
      let rt : Fin L → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun r =>
        (c₀, P[r.val]'r.isLt, P[(r.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))
      (∀ r : Fin L, 0 < det2D ((rt r).2.1 - c₀) ((rt r).2.2 - c₀)) →
      (∀ r₁ r₂ : Fin L, r₁ ≠ r₂ →
        ∀ q ∈ triHull2D (rt r₁) ∩ triHull2D (rt r₂),
          q = c₀ ∨
          ((r₁.val + 1) % L = r₂.val ∧ q ∈ segment ℝ c₀ (P[r₂.val]'r₂.isLt)) ∨
          ((r₂.val + 1) % L = r₁.val ∧ q ∈ segment ℝ c₀ (P[r₁.val]'r₁.isLt))) →
      ∀ r : Fin L, ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        cut2cwStarGauge c₀ P (α₀ • c₀ + α₁ • (rt r).2.1 + α₂ • (rt r).2.2) = α₁ + α₂ := by
    intro c₀ P hL3 L rt hDet hInter r α₀ α₁ α₂ hα₀ hα₁ hα₂ hαsum
    let q : ℝ × ℝ := α₀ • c₀ + α₁ • (rt r).2.1 + α₂ • (rt r).2.2
    have hGetEqP : ∀ {i j : ℕ} (hi : i < P.length) (hj : j < P.length),
        i = j → P[i]'hi = P[j]'hj := by
      rintro i j hi hj rfl; rfl
    have hq_sub_r : q - c₀ = α₁ • ((rt r).2.1 - c₀) + α₂ • ((rt r).2.2 - c₀) := by
      have hα0_eq : α₀ = 1 - α₁ - α₂ := by linarith
      dsimp only [q]
      rw [hα0_eq]
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hCrossAgree : ∀ (r' : Fin L),
        0 ≤ det2D (q - c₀) ((rt r').2.2 - c₀) ∧ 0 ≤ det2D ((rt r').2.1 - c₀) (q - c₀) →
        (det2D (q - c₀) ((rt r').2.2 - c₀) + det2D ((rt r').2.1 - c₀) (q - c₀)) /
          det2D ((rt r').2.1 - c₀) ((rt r').2.2 - c₀) = α₁ + α₂ := by
      intro r' ⟨hdet1, hdet2⟩
      let U' := (rt r').2.1 - c₀
      let V' := (rt r').2.2 - c₀
      let D' := det2D U' V'
      have hD'_pos : 0 < D' := hDet r'
      have hD'_ne : D' ≠ 0 := ne_of_gt hD'_pos
      let c₁_w : ℝ := det2D (q - c₀) V' / D'
      let c₂_w : ℝ := det2D U' (q - c₀) / D'
      have hc₁_nn : 0 ≤ c₁_w := div_nonneg hdet1 hD'_pos.le
      have hc₂_nn : 0 ≤ c₂_w := div_nonneg hdet2 hD'_pos.le
      have hCramer : q = (1 - c₁_w - c₂_w) • c₀ + c₁_w • (rt r').2.1 + c₂_w • (rt r').2.2 := by
        dsimp only [c₁_w, c₂_w]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          field_simp [hD'_ne] <;> dsimp only [D', U', V', det2D] <;>
          simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.fst_neg, Prod.snd_neg] <;> ring
      have hFracEq :
          (det2D (q - c₀) ((rt r').2.2 - c₀) + det2D ((rt r').2.1 - c₀) (q - c₀)) /
            det2D ((rt r').2.1 - c₀) ((rt r').2.2 - c₀) = c₁_w + c₂_w := add_div _ _ _
      rw [hFracEq]
      by_cases hrr' : r' = r
      · subst hrr'
        obtain ⟨_, heq1, heq2⟩ := hBaryUniq2D hD'_ne (by ring) hαsum hCramer.symm
        linarith
      · by_cases hα12 : α₁ + α₂ = 0
        · have h1 : α₁ = 0 := by linarith
          have h2 : α₂ = 0 := by linarith
          have hq_eq_c0 : q - c₀ = 0 := by
            rw [hq_sub_r, h1, h2]; simp
          have hc1_0 : c₁_w = 0 := by dsimp [c₁_w]; rw [hq_eq_c0]; simp [det2D]
          have hc2_0 : c₂_w = 0 := by dsimp [c₂_w]; rw [hq_eq_c0]; simp [det2D]
          linarith
        · have hα12_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm hα12)
          have hDr_ne : det2D ((rt r).2.1 - c₀) ((rt r).2.2 - c₀) ≠ 0 := ne_of_gt (hDet r)
          have hq_ne : q ≠ c₀ := by
            intro hqc
            have hEq0 : α₀ • c₀ + α₁ • (rt r).2.1 + α₂ • (rt r).2.2 =
                (1 : ℝ) • c₀ + (0 : ℝ) • (rt r).2.1 + (0 : ℝ) • (rt r).2.2 := by
              change q = _; rw [hqc]; simp
            obtain ⟨_, h1, h2⟩ := hBaryUniq2D hDr_ne hαsum (by norm_num) hEq0
            linarith
          have hc12_pos : 0 < c₁_w + c₂_w := by
            by_contra hle
            have hc1_0 : c₁_w = 0 := by linarith
            have hc2_0 : c₂_w = 0 := by linarith
            apply hq_ne
            rw [hCramer, hc1_0, hc2_0]; simp
          let η : ℝ := min 1 ((c₁_w + c₂_w)⁻¹)
          have hη_pos : 0 < η := lt_min zero_lt_one (inv_pos.mpr hc12_pos)
          have hη_ne : η ≠ 0 := ne_of_gt hη_pos
          have hη_le1 : η ≤ 1 := min_le_left _ _
          have hη_inv : η ≤ (c₁_w + c₂_w)⁻¹ := min_le_right _ _
          have hη_c12 : η * (c₁_w + c₂_w) ≤ 1 := by
            calc η * (c₁_w + c₂_w) ≤ (c₁_w + c₂_w)⁻¹ * (c₁_w + c₂_w) :=
                mul_le_mul_of_nonneg_right hη_inv hc12_pos.le
              _ = 1 := inv_mul_cancel₀ (ne_of_gt hc12_pos)
          have hα12_le1 : α₁ + α₂ ≤ 1 := by linarith
          have hη_α12 : η * (α₁ + α₂) ≤ 1 := by nlinarith
          let q_η : ℝ × ℝ := c₀ + η • (q - c₀)
          have hqη_ne : q_η ≠ c₀ := by
            intro heq
            have hsub0 : η • (q - c₀) = 0 := by
              have h1 := congrArg (fun z => z - c₀) heq
              simpa [q_η] using h1
            rcases smul_eq_zero.mp hsub0 with h0 | hsub
            · exact hη_ne h0
            · exact hq_ne (sub_eq_zero.mp hsub)
          have hqη_r : q_η =
              (1 - η * (α₁ + α₂)) • c₀ + (η * α₁) • (rt r).2.1 + (η * α₂) • (rt r).2.2 := by
            dsimp only [q_η]
            rw [hq_sub_r]
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          have hqη_r' : q_η =
              (1 - η * (c₁_w + c₂_w)) • c₀ + (η * c₁_w) • (rt r').2.1 + (η * c₂_w) • (rt r').2.2 := by
            have hq_sub' : q - c₀ = c₁_w • ((rt r').2.1 - c₀) + c₂_w • ((rt r').2.2 - c₀) := by
              conv_lhs => rw [hCramer]
              ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
            dsimp only [q_η]
            rw [hq_sub']
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          have hmem_r : q_η ∈ triHull2D (rt r) :=
            (hTriHullBary c₀ (rt r).2.1 (rt r).2.2 q_η).mpr
              ⟨1 - η * (α₁ + α₂), η * α₁, η * α₂, by linarith,
                mul_nonneg hη_pos.le hα₁, mul_nonneg hη_pos.le hα₂, by ring, hqη_r⟩
          have hmem_r' : q_η ∈ triHull2D (rt r') :=
            (hTriHullBary c₀ (rt r').2.1 (rt r').2.2 q_η).mpr
              ⟨1 - η * (c₁_w + c₂_w), η * c₁_w, η * c₂_w, by linarith,
                mul_nonneg hη_pos.le hc₁_nn, mul_nonneg hη_pos.le hc₂_nn, by ring, hqη_r'⟩
          rcases hInter r' r hrr' q_η ⟨hmem_r', hmem_r⟩ with hq0 | ⟨hadj, hseg⟩ | ⟨hadj, hseg⟩
          · exact absurd hq0 hqη_ne
          · obtain ⟨s, _hs0, _hs1, hqs⟩ := (hSegIff c₀ (P[r.val]'r.isLt) q_η).mp hseg
            have hEq_r :
                (1 - η * (α₁ + α₂)) • c₀ + (η * α₁) • (rt r).2.1 + (η * α₂) • (rt r).2.2 =
                (1 - s) • c₀ + s • (rt r).2.1 + (0 : ℝ) • (rt r).2.2 := by
              rw [← hqη_r, hqs]; dsimp [rt]; simp
            obtain ⟨_, hs_α1, h0_α2⟩ := hBaryUniq2D hDr_ne (by ring) (by ring) hEq_r
            have hrt_r'2 : (rt r').2.2 = P[r.val]'r.isLt :=
              hGetEqP (Nat.mod_lt _ (Nat.zero_lt_of_lt r'.isLt)) r.isLt hadj
            have hEq_r' :
                (1 - η * (c₁_w + c₂_w)) • c₀ + (η * c₁_w) • (rt r').2.1 + (η * c₂_w) • (rt r').2.2 =
                (1 - s) • c₀ + (0 : ℝ) • (rt r').2.1 + s • (rt r').2.2 := by
              rw [← hqη_r', hqs, ← hrt_r'2]; simp
            obtain ⟨_, h0_c1, hs_c2⟩ := hBaryUniq2D hD'_ne (by ring) (by ring) hEq_r'
            have hmul_eq : η * ((c₁_w + c₂_w) - (α₁ + α₂)) = 0 := by linarith
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_eq).resolve_left hη_ne)
          · obtain ⟨s, _hs0, _hs1, hqs⟩ := (hSegIff c₀ (P[r'.val]'r'.isLt) q_η).mp hseg
            have hrt_r2 : (rt r).2.2 = P[r'.val]'r'.isLt :=
              hGetEqP (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) r'.isLt hadj
            have hEq_r :
                (1 - η * (α₁ + α₂)) • c₀ + (η * α₁) • (rt r).2.1 + (η * α₂) • (rt r).2.2 =
                (1 - s) • c₀ + (0 : ℝ) • (rt r).2.1 + s • (rt r).2.2 := by
              rw [← hqη_r, hqs, ← hrt_r2]; simp
            obtain ⟨_, h0_α1, hs_α2⟩ := hBaryUniq2D hDr_ne (by ring) (by ring) hEq_r
            have hEq_r' :
                (1 - η * (c₁_w + c₂_w)) • c₀ + (η * c₁_w) • (rt r').2.1 + (η * c₂_w) • (rt r').2.2 =
                (1 - s) • c₀ + s • (rt r').2.1 + (0 : ℝ) • (rt r').2.2 := by
              rw [← hqη_r', hqs]; dsimp [rt]; simp
            obtain ⟨_, hs_c1, h0_c2⟩ := hBaryUniq2D hD'_ne (by ring) (by ring) hEq_r'
            have hmul_eq : η * ((c₁_w + c₂_w) - (α₁ + α₂)) = 0 := by linarith
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_eq).resolve_left hη_ne)
    have hAtR :
        0 ≤ det2D (q - c₀) ((rt r).2.2 - c₀) ∧ 0 ≤ det2D ((rt r).2.1 - c₀) (q - c₀) := by
      have hDr_pos : 0 < det2D ((rt r).2.1 - c₀) ((rt r).2.2 - c₀) := hDet r
      have hd1 : det2D (q - c₀) ((rt r).2.2 - c₀) =
          α₁ * det2D ((rt r).2.1 - c₀) ((rt r).2.2 - c₀) := by
        rw [hq_sub_r]; dsimp [det2D]; ring
      have hd2 : det2D ((rt r).2.1 - c₀) (q - c₀) =
          α₂ * det2D ((rt r).2.1 - c₀) ((rt r).2.2 - c₀) := by
        rw [hq_sub_r]; dsimp [det2D]; ring
      exact ⟨by rw [hd1]; exact mul_nonneg hα₁ hDr_pos.le,
             by rw [hd2]; exact mul_nonneg hα₂ hDr_pos.le⟩
    let secs := cut2cwStarSectors c₀ P
    have hSecsLen : secs.length = L := by
      simp [secs, cut2cwStarSectors, L]
    have hSecsGet : ∀ (idx : ℕ) (hidx : idx < secs.length),
        secs[idx]'hidx = rt ⟨idx, hSecsLen ▸ hidx⟩ := by
      intro idx hidx
      simp only [secs, cut2cwStarSectors, List.getElem_map, List.getElem_finRange]
      rfl
    have hWalk : ∀ (rem idx : ℕ), idx + rem = L → idx ≤ r.val →
        cut2cwStarGaugeAux c₀ q (secs.drop idx) = α₁ + α₂ := by
      intro rem
      induction rem with
      | zero =>
          intro idx hsum hle
          have := r.isLt
          omega
      | succ m ih =>
          cases m with
          | zero =>
              intro idx hsum hle
              have hr_lt : r.val < L := r.isLt
              have hidx_eq_r : idx = r.val := by omega
              have hidx_lt : idx < secs.length := by rw [hSecsLen]; omega
              have hdrop1 : secs.drop (idx + 1) = [] :=
                List.drop_of_length_le (by rw [hSecsLen]; omega)
              have hdrop0 : secs.drop idx = [rt r] := by
                rw [List.drop_eq_getElem_cons hidx_lt, hdrop1, hSecsGet idx hidx_lt]
                have hfin : (⟨idx, hSecsLen ▸ hidx_lt⟩ : Fin L) = r := Fin.ext hidx_eq_r
                rw [hfin]
              rw [hdrop0]
              exact hCrossAgree r hAtR
          | succ m' =>
              intro idx hsum hle
              have hidx0 : idx < secs.length := by rw [hSecsLen]; omega
              have hidx1 : idx + 1 < secs.length := by rw [hSecsLen]; omega
              let r_idx : Fin L := ⟨idx, by omega⟩
              let r_nxt : Fin L := ⟨idx + 1, by omega⟩
              have htail : secs.drop (idx + 1) = rt r_nxt :: secs.drop (idx + 2) := by
                rw [List.drop_eq_getElem_cons hidx1, hSecsGet (idx + 1) hidx1]
              have hdrop0 : secs.drop idx = rt r_idx :: rt r_nxt :: secs.drop (idx + 2) := by
                rw [List.drop_eq_getElem_cons hidx0, hSecsGet idx hidx0, htail]
              rw [hdrop0]
              simp only [cut2cwStarGaugeAux]
              split_ifs with hCond
              · exact hCrossAgree r_idx hCond
              · have hne_r : idx ≠ r.val := by
                  intro heq
                  have hfin : r_idx = r := Fin.ext heq
                  rw [hfin] at hCond
                  exact hCond hAtR
                have hle_nxt : idx + 1 ≤ r.val := by omega
                rw [← htail]
                exact ih (idx + 1) (by omega) hle_nxt
    change cut2cwStarGaugeAux c₀ q secs = α₁ + α₂
    simpa using hWalk L 0 (by omega) (Nat.zero_le _)

  
  by_cases hu_int : u ∉ cyc₂_m ∧ u ∉ cyc₂_p
  · 
    have hisInt : isInt = true := decide_eq_true hu_int
    have hq_ctr : q_ctr = p₀ := (hqCtrSpec u b).1 hu_int
    have hTriInter : ∀ τ₁ ∈ tris₂, ∀ k₁ : ℤ, ∀ τ₂ ∈ tris₂, ∀ k₂ : ℤ,
        triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ₁ k₁) ∩
          triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ₂ k₂) =
        convexHull ℝ (tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ₁ k₁) ∩
          tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ₂ k₂)) :=
      fun τ₁ hτ₁ k₁ τ₂ hτ₂ k₂ => (hLiftInter τ₁ hτ₁ k₁ τ₂ hτ₂ k₂).2
    have hQLift : ∀ i : Fin us.length, ∃ sh_i : ℤ,
        Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm) =
          cut2eAddZ1 (pFund (us[i.val]'i.isLt)) sh_i := by
      intro i
      exact ⟨shOf u i, hQGet i.val i.isLt _⟩
    have hCoarseSecInt : ∀ i : Fin us.length,
        let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)
        let C := Q_u[(i.val + 1) % us.length]'(Nat.lt_of_lt_of_eq
          (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQlen.symm)
        0 < det2D (B - pFund u) (C - pFund u) ∧
        ∃ τ ∈ tris₂, ∃ k_sh : ℤ,
          tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ k_sh) = {pFund u, B, C} := by
      intro i
      obtain ⟨hdet, τ, hτ, k_sh, _hori, hverts⟩ := hSecLift u i (Or.inl hu_int)
      have hB : Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm) =
          cut2eAddZ1 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i) :=
        hQGet i.val i.isLt _
      let j_idx : Fin (usOf u).length :=
        ⟨(i.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      have hC : Q_u[(i.val + 1) % us.length]'(Nat.lt_of_lt_of_eq
          (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQlen.symm) =
          cut2eAddZ1 (pFund ((usOf u)[j_idx.val]'j_idx.isLt)) (shOf u j_idx) :=
        hQGet j_idx.val j_idx.isLt _
      dsimp only
      rw [hB, hC]
      exact ⟨hdet, τ, hτ, k_sh, hverts⟩
    have hmBotMid : ∀ i : Fin us.length,
        mBotZ u (us[i.val]'i.isLt) b =
          ((pFund u).2 + (Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)).2) / 2 := by
      intro i
      have hv_mem : (usOf u)[i.val]'i.isLt ∈ usOf u := List.getElem_mem _
      have hCh := hChains.1 hu_int _ hv_mem
      have hMid := (hmBotSpec u i b).2 ⟨hCh.2.1, hCh.2.2.1⟩
      have hB := hQGet i.val i.isLt (Nat.lt_of_lt_of_eq i.isLt hQlen.symm)
      rw [hB]
      exact hMid
    obtain ⟨hPRimEq_raw, hDLidEq_raw, hDet_c, hDisj_c, hInter_c, hGauge_c⟩ :=
      cut2cw_int_coarse_dual_sectors_spec tris₂ pFund sh₁ sh₂ u us Q_u
        (fun v => mBotZ u v b) (fun w => pVertZ u w)
        (fun v => wChainInt u v b) (fun v => wChainBdry u v b) (bChainOf u b)
        hk3 hus_nd hu_not_us hQlen hLiftInj hTriInter hQLift hCoarseSecInt hmBotMid
    let mOf : Fin Q_u.length → ℕ := fun i =>
      (wChainInt u (us[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen)) b).length
    have hmPos : ∀ i : Fin Q_u.length, 1 ≤ mOf i := by
      intro i
      have hv_mem : us[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen) ∈ usOf u := List.getElem_mem _
      have hCh := hChains.1 hu_int _ hv_mem
      have ht2 := hCh.2.2.2.1
      have hwt := hCh.2.2.2.2.1
      dsimp only [mOf]
      omega
    have hQ3 : 3 ≤ Q_u.length := by omega
    obtain ⟨_hM3_fc1, hDet_fc1, _hSecGauge_fc1, hStarEq_fc1, _hDisj_fc1, hInter_fc1⟩ :=
      fc1ls_dual_rim_subsector_fan p₀ Q_u mOf hQ3 hmPos hDet_c hDisj_c hInter_c hGauge_c
    let P_fc1 := fc1cwRimVerts2D p₀ Q_u mOf
    have hPRimEq : P_rim = P_fc1 := by
      dsimp only [P_rim, P_fc1, p₀, us]
      rw [hisInt]
      exact hPRimEq_raw
    have hDLidEq : D_lid = fc1cDualStarSet p₀ Q_u := by
      dsimp only [D_lid, p₀, us]
      rw [hisInt]
      exact hDLidEq_raw
    have hLenFc1 : M = P_fc1.length := congrArg List.length hPRimEq
    have hGetPRimFc1 : ∀ (j : ℕ) (hj1 : j < P_rim.length) (hj2 : j < P_fc1.length),
        P_rim[j]'hj1 = P_fc1[j]'hj2 := by
      intro j hj1 hj2
      have hopt : P_rim[j]? = P_fc1[j]? := congrArg (fun L => L[j]?) hPRimEq
      rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at hopt
      exact Option.some.inj hopt
    have hGetIdxFc1 : ∀ {i j : ℕ} (hi : i < P_fc1.length) (hj : j < P_fc1.length),
        i = j → P_fc1[i]'hi = P_fc1[j]'hj := by
      rintro i j hi hj rfl; rfl
    let rt_fc1 : Fin P_fc1.length → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun r' =>
      (p₀, P_fc1[r'.val]'r'.isLt,
       P_fc1[(r'.val + 1) % P_fc1.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r'.isLt)))
    have hRimTriEq : ∀ r : Fin M,
        rimTri r = rt_fc1 ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hLenFc1⟩ := by
      intro r
      have hr_fc1 : r.val < P_fc1.length := Nat.lt_of_lt_of_eq r.isLt hLenFc1
      have hmod_eq : (r.val + 1) % M = (r.val + 1) % P_fc1.length :=
        congrArg (fun n => (r.val + 1) % n) hLenFc1
      have h1 := hGetPRimFc1 r.val r.isLt hr_fc1
      have h2 : P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
          P_fc1[(r.val + 1) % P_fc1.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr_fc1)) := by
        have h2a : P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
            P_fc1[(r.val + 1) % M]'(Nat.lt_of_lt_of_eq
              (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) hLenFc1) :=
          hGetPRimFc1 _ _ _
        rw [h2a]
        exact hGetIdxFc1 _ _ hmod_eq
      dsimp only [rimTri, rt_fc1]
      rw [hq_ctr, h1, h2]
    have hDet_rim : ∀ r : Fin M, 0 < det2D ((rimTri r).2.1 - q_ctr) ((rimTri r).2.2 - q_ctr) := by
      intro r
      rw [hRimTriEq r, hq_ctr]
      exact hDet_fc1 ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hLenFc1⟩
    have hDLid_union : D_lid = (⋃ r : Fin M, triHull2D (rimTri r)) := by
      rw [hDLidEq, hStarEq_fc1]
      ext q
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨r', hr'⟩
        let r : Fin M := ⟨r'.val, Nat.lt_of_lt_of_eq r'.isLt hLenFc1.symm⟩
        have hfin : (⟨r.val, Nat.lt_of_lt_of_eq r.isLt hLenFc1⟩ : Fin P_fc1.length) = r' :=
          Fin.ext rfl
        refine ⟨r, ?_⟩
        rw [hRimTriEq r, hfin]
        exact hr'
      · rintro ⟨r, hr⟩
        refine ⟨⟨r.val, Nat.lt_of_lt_of_eq r.isLt hLenFc1⟩, ?_⟩
        change q ∈ triHull2D (rt_fc1 ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hLenFc1⟩)
        rwa [← hRimTriEq r]
    have hInter_rim : ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
        ∀ q ∈ triHull2D (rimTri r₁) ∩ triHull2D (rimTri r₂),
          q = q_ctr ∨
          ((r₁.val + 1) % M = r₂.val ∧ q ∈ segment ℝ q_ctr (P_rim[r₂.val]'r₂.isLt)) ∨
          ((r₂.val + 1) % M = r₁.val ∧ q ∈ segment ℝ q_ctr (P_rim[r₁.val]'r₁.isLt)) := by
      intro r₁ r₂ hr_ne q ⟨hq₁, hq₂⟩
      let r'₁ : Fin P_fc1.length := ⟨r₁.val, Nat.lt_of_lt_of_eq r₁.isLt hLenFc1⟩
      let r'₂ : Fin P_fc1.length := ⟨r₂.val, Nat.lt_of_lt_of_eq r₂.isLt hLenFc1⟩
      have hr'_ne : r'₁ ≠ r'₂ := by
        intro h; apply hr_ne; ext; exact congrArg (fun x : Fin P_fc1.length => x.val) h
      rw [hRimTriEq r₁] at hq₁
      rw [hRimTriEq r₂] at hq₂
      rcases hInter_fc1 r'₁ r'₂ hr'_ne q ⟨hq₁, hq₂⟩ with hq0 | ⟨hadj, hseg⟩ | ⟨hadj, hseg⟩
      · exact Or.inl (hq0.trans hq_ctr.symm)
      · right; left
        have hadj' : (r₁.val + 1) % M = r₂.val := by
          dsimp only [r'₁, r'₂] at hadj
          rwa [← hLenFc1] at hadj
        have hpt : P_rim[r₂.val]'r₂.isLt = P_fc1[r'₂.val]'r'₂.isLt :=
          hGetPRimFc1 r₂.val r₂.isLt r'₂.isLt
        rw [hq_ctr, hpt]
        exact ⟨hadj', hseg⟩
      · right; right
        have hadj' : (r₂.val + 1) % M = r₁.val := by
          dsimp only [r'₁, r'₂] at hadj
          rwa [← hLenFc1] at hadj
        have hpt : P_rim[r₁.val]'r₁.isLt = P_fc1[r'₁.val]'r'₁.isLt :=
          hGetPRimFc1 r₁.val r₁.isLt r'₁.isLt
        rw [hq_ctr, hpt]
        exact ⟨hadj', hseg⟩
    have hGauge_rim : ∀ r : Fin M, ∀ α₀ α₁ α₂ : ℝ,
        0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        cut2cwStarGauge q_ctr P_rim
          (α₀ • q_ctr + α₁ • (rimTri r).2.1 + α₂ • (rimTri r).2.2) = α₁ + α₂ :=
      hUnivStarGauge q_ctr P_rim hM3 hDet_rim hInter_rim
    exact ⟨hLenP, hM3, hDet_rim, hGauge_rim, hDLid_union, hInter_rim⟩

  · 
    have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p := by
      by_cases hm : u ∈ cyc₂_m
      · exact Or.inl hm
      · by_cases hp : u ∈ cyc₂_p
        · exact Or.inr hp
        · exact absurd ⟨hm, hp⟩ hu_int
    have hisInt : isInt = false := decide_eq_false hu_int
    have h0 : 0 < us.length := by change 0 < k; omega
    have hL : us.length - 1 < us.length := by change k - 1 < k; omega
    let sgn_x : ℝ := if u ∈ cyc₂_m then 1 else -1
    have hsgn_pm : sgn_x = 1 ∨ sgn_x = -1 := by
      dsimp only [sgn_x]; split_ifs <;> simp
    have hsgn_sq : sgn_x * sgn_x = 1 := by
      rcases hsgn_pm with h | h <;> rw [h] <;> norm_num

    obtain ⟨hqCtr_abs, hqCtr_2⟩ := (hqCtrSpec u b).2 hu_bdry
    rcases abs_lt.mp hqCtr_abs with ⟨hqCtr_lo, hqCtr_hi⟩

    have hp0_x_cases :
        (u ∈ cyc₂_m ∧ sgn_x = 1 ∧ p₀.1 = -(1 / 8 : ℝ)) ∨
        (u ∈ cyc₂_p ∧ sgn_x = -1 ∧ p₀.1 = (1 / 8 : ℝ)) := by
      by_cases hm : u ∈ cyc₂_m
      · exact Or.inl ⟨hm, if_pos hm, (hPFundM u).mpr hm⟩
      · have hp : u ∈ cyc₂_p := hu_bdry.resolve_left hm
        exact Or.inr ⟨hp, if_neg hm, (hPFundP u).mpr hp⟩

    have hqCtr_x : 0 < sgn_x * (q_ctr.1 - p₀.1) := by
      rcases hp0_x_cases with ⟨_, hs, hp0x⟩ | ⟨_, hs, hp0x⟩ <;>
        rw [hs, hp0x] <;> dsimp only [q_ctr] <;> linarith

    obtain ⟨_, hUsIntNotBdry, hUs0Bdry, hUsLBdry, _⟩ :=
      hUsBranch.resolve_left (fun h => hu_int ⟨h.1, h.2.1⟩)

    let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap
    have hCycEdgeMem : ∀ {cyc : List (Fin N₂)} {a c : Fin N₂},
        (a, c) ∈ cut2eCycleDirEdges cyc → a ∈ cyc ∧ c ∈ cyc := by
      intro cyc a c hmem
      unfold cut2eCycleDirEdges at hmem
      rcases List.mem_map.mp hmem with ⟨i, _, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨List.getElem_mem _, List.getElem_mem _⟩

    have hBdryDirSameX : ∀ {v : Fin N₂},
        ((u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir) → (pFund v).1 = p₀.1 := by
      intro v hbd
      have hSameCyc : (u ∈ cyc₂_p ∧ v ∈ cyc₂_p) ∨ (u ∈ cyc₂_m ∧ v ∈ cyc₂_m) := by
        rcases hbd with h1 | h2
        · rcases List.mem_append.mp h1 with hp_ed | hm_ed
          · exact Or.inl (hCycEdgeMem hp_ed)
          · rcases List.mem_map.mp hm_ed with ⟨p, hp_in, hswap⟩
            have hp_eq : (p.2, p.1) = (u, v) := hswap
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
            have hm_both := hCycEdgeMem hp_in
            exact Or.inr ⟨hm_both.2, hm_both.1⟩
        · rcases List.mem_append.mp h2 with hp_ed | hm_ed
          · have hp_both := hCycEdgeMem hp_ed
            exact Or.inl ⟨hp_both.2, hp_both.1⟩
          · rcases List.mem_map.mp hm_ed with ⟨p, hp_in, hswap⟩
            have hp_eq : (p.2, p.1) = (v, u) := hswap
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
            exact Or.inr (hCycEdgeMem hp_in)
      rcases hSameCyc with ⟨hup, hvp⟩ | ⟨hum, hvm⟩
      · rw [(hPFundP v).mpr hvp]; exact ((hPFundP u).mpr hup).symm
      · rw [(hPFundM v).mpr hvm]; exact ((hPFundM u).mpr hum).symm

    have hQ0_x : (Q_u[0]'(by omega)).1 = p₀.1 := by
      rw [hQGet 0 h0 (by omega)]
      dsimp only [cut2eAddZ1]
      exact hBdryDirSameX (hUs0Bdry h0)

    have hQL_x : (Q_u[us.length - 1]'(by omega)).1 = p₀.1 := by
      rw [hQGet (us.length - 1) hL (by omega)]
      dsimp only [cut2eAddZ1]
      exact hBdryDirSameX (hUsLBdry hL)

    have hQInt_x : ∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
        0 < sgn_x * ((Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)).1 - p₀.1) := by
      intro i hi0 hiL
      obtain ⟨hnot_m, hnot_p⟩ := hUsIntNotBdry i hi0 hiL
      have hQx : (Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)).1 =
          (pFund (us[i.val]'i.isLt)).1 := by
        rw [hQGet i.val i.isLt _]; rfl
      rw [hQx]
      obtain ⟨hx_lo, hx_hi, _, _⟩ := hPFundBounds (us[i.val]'i.isLt)
      have hx_ne_lo : (pFund (us[i.val]'i.isLt)).1 ≠ -(1 / 8 : ℝ) :=
        fun h => hnot_m ((hPFundM _).mp h)
      have hx_ne_hi : (pFund (us[i.val]'i.isLt)).1 ≠ (1 / 8 : ℝ) :=
        fun h => hnot_p ((hPFundP _).mp h)
      have hx_gt : -(1 / 8 : ℝ) < (pFund (us[i.val]'i.isLt)).1 :=
        lt_of_le_of_ne hx_lo (Ne.symm hx_ne_lo)
      have hx_lt : (pFund (us[i.val]'i.isLt)).1 < (1 / 8 : ℝ) :=
        lt_of_le_of_ne hx_hi hx_ne_hi
      rcases hp0_x_cases with ⟨_, hs, hp0x⟩ | ⟨_, hs, hp0x⟩ <;>
        rw [hs, hp0x] <;> linarith

    have hPrimalDet : ∀ i : Fin (us.length - 1),
        let B := Q_u[i.val]'(by omega)
        let C := Q_u[i.val + 1]'(by omega)
        0 < det2D (B - p₀) (C - p₀) := by
      intro i
      have hi_lt : i.val < (usOf u).length := by change i.val < us.length; omega
      have hi1_lt : i.val + 1 < (usOf u).length := by change i.val + 1 < us.length; omega
      obtain ⟨hdet, _⟩ := hSecLift u ⟨i.val, hi_lt⟩ (Or.inr hi1_lt)
      have hB : Q_u[i.val]'(by omega) =
          cut2eAddZ1 (pFund ((usOf u)[i.val]'hi_lt)) (shOf u ⟨i.val, hi_lt⟩) :=
        hQGet i.val hi_lt _
      have hmod : (i.val + 1) % (usOf u).length = i.val + 1 := Nat.mod_eq_of_lt hi1_lt
      let j_idx : Fin (usOf u).length :=
        ⟨(i.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt hi_lt)⟩
      have hj_eq : j_idx = ⟨i.val + 1, hi1_lt⟩ := Fin.ext hmod
      have hC : Q_u[i.val + 1]'(by omega) =
          cut2eAddZ1 (pFund ((usOf u)[j_idx.val]'j_idx.isLt)) (shOf u j_idx) := by
        rw [hj_eq]
        exact hQGet (i.val + 1) hi1_lt _
      dsimp only
      rw [hB, hC]
      exact hdet

    have hmBotShear0 :
        |mBotZ u (us[0]'(by omega)) b - (p₀.2 + (Q_u[0]'(by omega)).2) / 2| <
          (1 / 64 : ℝ) * |(Q_u[0]'(by omega)).2 - p₀.2| := by
      have hsh := ((hmBotSpec u ⟨0, h0⟩ b).1 (hUs0Bdry h0)).1
      have hB := hQGet 0 h0 (by omega)
      rw [hB]
      simpa using hsh

    have hmBotShearL :
        |mBotZ u (us[us.length - 1]'(by omega)) b -
            (p₀.2 + (Q_u[us.length - 1]'(by omega)).2) / 2| <
          (1 / 64 : ℝ) * |(Q_u[us.length - 1]'(by omega)).2 - p₀.2| := by
      have hsh := ((hmBotSpec u ⟨us.length - 1, hL⟩ b).1 (hUsLBdry hL)).1
      have hB := hQGet (us.length - 1) hL (by omega)
      rw [hB]
      simpa using hsh

    obtain ⟨hChInt, hChB0, hChBL, hChArc⟩ := hChains.2 hu_bdry

    have hmBotIntMid : ∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
        mBotZ u (us[i.val]'i.isLt) b =
          (p₀.2 + (Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)).2) / 2 := by
      intro i hi0 hiL
      have hCh := hChInt i hi0 hiL
      have hMid := (hmBotSpec u i b).2 ⟨hCh.2.1, hCh.2.2.1⟩
      have hB := hQGet i.val i.isLt (Nat.lt_of_lt_of_eq i.isLt hQlen.symm)
      rw [hB]
      exact hMid

    have hbArc := hChArc h0 hL
    obtain ⟨_, hpVert0, hpVertStepFull, hpVertLast, _, hCoarseQDetRaw⟩ :=
      hBdryArcSpec u hu_bdry b h0 hL (bChainOf u b) hbArc

    have hCoarseQDet : ∀ i : Fin (us.length - 1),
        let B := Q_u[i.val]'(by omega)
        let C := Q_u[i.val + 1]'(by omega)
        let c_T := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let m_B : ℝ × ℝ := ((p₀.1 + B.1) / 2, mBotZ u (us[i.val]'(by omega)) b)
        let m_C : ℝ × ℝ := ((p₀.1 + C.1) / 2, mBotZ u (us[i.val + 1]'(by omega)) b)
        0 < det2D (m_B - q_ctr) (c_T - q_ctr) ∧ 0 < det2D (c_T - q_ctr) (m_C - q_ctr) := by
      intro i
      have hraw := hCoarseQDetRaw i
      have hi_lt : i.val < us.length := by omega
      have hi1_lt : i.val + 1 < us.length := by omega
      have hB_eq : Q_u[i.val]'(by omega) =
          cut2eAddZ1 (pFund ((usOf u)[i.val]'hi_lt)) (shOf u ⟨i.val, hi_lt⟩) :=
        hQGet i.val hi_lt _
      have hC_eq : Q_u[i.val + 1]'(by omega) =
          cut2eAddZ1 (pFund ((usOf u)[i.val + 1]'hi1_lt)) (shOf u ⟨i.val + 1, hi1_lt⟩) :=
        hQGet (i.val + 1) hi1_lt _
      have hmB_eq :
          ((p₀.1 + (Q_u[i.val]'(by omega)).1) / 2, mBotZ u (us[i.val]'hi_lt) b) =
          (if i.val = 0 then ((pFund u).1, mBotZ u ((usOf u)[0]'h0) b)
           else (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • (Q_u[i.val]'(by omega))) := by
        split_ifs with hi0
        · have hBx : (Q_u[i.val]'(by omega)).1 = p₀.1 := by
            have hidx : (Q_u[i.val]'(by omega)) = (Q_u[0]'(by omega)) := by congr 1
            rw [hidx, hQ0_x]
          rw [hBx]
          have hv_eq : (us[i.val]'hi_lt) = ((usOf u)[0]'h0) := by
            dsimp [us]; congr 1
          rw [hv_eq]
          ext <;> dsimp [p₀] <;> ring
        · have hmid := hmBotIntMid ⟨i.val, hi_lt⟩ hi0 (by dsimp only; have := i.isLt; omega)
          dsimp only at hmid
          rw [hmid]
          ext <;> simp [p₀] <;> ring
      have hmC_eq :
          ((p₀.1 + (Q_u[i.val + 1]'(by omega)).1) / 2, mBotZ u (us[i.val + 1]'hi1_lt) b) =
          (if i.val + 1 = (usOf u).length - 1 then
            ((pFund u).1, mBotZ u ((usOf u)[(usOf u).length - 1]'hL) b)
           else (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • (Q_u[i.val + 1]'(by omega))) := by
        split_ifs with hiL_eq
        · have hCx : (Q_u[i.val + 1]'(by omega)).1 = p₀.1 := by
            have hidx : (Q_u[i.val + 1]'(by omega)) = (Q_u[us.length - 1]'(by omega)) := by
              congr 1
            rw [hidx, hQL_x]
          rw [hCx]
          have hv_eq : (us[i.val + 1]'hi1_lt) = ((usOf u)[(usOf u).length - 1]'hL) := by
            dsimp [us]; congr 1
          rw [hv_eq]
          ext <;> dsimp [p₀] <;> ring
        · have hmid := hmBotIntMid ⟨i.val + 1, hi1_lt⟩ (by dsimp only; omega)
            (by dsimp only [us]; exact hiL_eq)
          dsimp only at hmid
          rw [hmid]
          ext <;> simp [p₀] <;> ring
      dsimp only at hraw ⊢
      rw [hmB_eq, hmC_eq, hB_eq, hC_eq]
      exact hraw

    have hwB0_len : 1 ≤ (wChainBdry u (us[0]'(by omega)) b).length := by
      have hB0 := hChB0 h0
      have := hB0.1; have := hB0.2.1; dsimp only [us]; omega
    have hwBL_len : 1 ≤ (wChainBdry u (us[us.length - 1]'(by omega)) b).length := by
      have hBL := hChBL hL
      have := hBL.1; have := hBL.2.1; dsimp only [us]; omega
    have hwInt_len : ∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
        1 ≤ (wChainInt u (us[i.val]'i.isLt) b).length := by
      intro i hi0 hiL
      have hCh := hChInt i hi0 hiL
      have := hCh.2.2.2.1; have := hCh.2.2.2.2.1; dsimp only [us]; omega
    have hbChain_len : 1 ≤ (bChainOf u b).length := hbArc.1

    obtain ⟨_hM3_bdry, hDet_bdry, hInter_bdry, hBdrySegEq⟩ :=
      cut2cw_bdry_rim_det_and_ray_inter p₀ q_ctr sgn_x us Q_u
        (fun v => mBotZ u v b) (fun w => pVertZ u w)
        (fun v => wChainInt u v b) (fun v => wChainBdry u v b) (bChainOf u b)
        hk3 hQlen hsgn_pm hqCtr_x hqCtr_2 hQ0_x hQL_x hQInt_x hPrimalDet
        hmBotShear0 hmBotShearL hmBotIntMid hCoarseQDet
        hwB0_len hwBL_len hwInt_len hbChain_len
        (fun hw0 => by dsimp only [sgn_x, us]; simpa only [Nat.cast_zero] using hpVert0 hw0)
        (fun r hr => (hpVertStepFull r hr).1)
        hpVertLast

    let P_bdry := cut2cwRimVerts2D p₀ us Q_u
      (fun v => mBotZ u v b) (fun w => pVertZ u w)
      (fun v => wChainInt u v b) (fun v => wChainBdry u v b) (bChainOf u b) false
    have hPRimBdry : P_rim = P_bdry := by
      dsimp only [P_rim, P_bdry, p₀, us]
      rw [hisInt]

    have hPRimBdry_len : P_rim.length = P_bdry.length := congrArg List.length hPRimBdry
    have hLenBdry : M = P_bdry.length := hPRimBdry_len
    have hGetPRimBdry : ∀ (j : ℕ) (hj1 : j < P_rim.length) (hj2 : j < P_bdry.length),
        P_rim[j]'hj1 = P_bdry[j]'hj2 := by
      intro j hj1 hj2
      have hopt : P_rim[j]? = P_bdry[j]? := congrArg (fun L => L[j]?) hPRimBdry
      rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at hopt
      exact Option.some.inj hopt
    have hGetIdxBdry : ∀ {i j : ℕ} (hi : i < P_bdry.length) (hj : j < P_bdry.length),
        i = j → P_bdry[i]'hi = P_bdry[j]'hj := by
      rintro i j hi hj rfl; rfl

    have hDet_rim : ∀ r : Fin M, 0 < det2D ((rimTri r).2.1 - q_ctr) ((rimTri r).2.2 - q_ctr) := by
      intro r
      let r' : Fin P_bdry.length := ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hLenBdry⟩
      have h1 : (rimTri r).2.1 = P_bdry[r'.val]'r'.isLt := hGetPRimBdry r.val r.isLt r'.isLt
      have h2 : (rimTri r).2.2 =
          P_bdry[(r'.val + 1) % P_bdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r'.isLt)) := by
        dsimp only [rimTri]
        have h2a := hGetPRimBdry ((r.val + 1) % M)
          (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
          (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) hLenBdry)
        rw [h2a]
        exact hGetIdxBdry _ _ (congrArg (fun n => (r.val + 1) % n) hLenBdry)
      rw [h1, h2]
      exact hDet_bdry r'

    have hInter_rim : ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
        ∀ q ∈ triHull2D (rimTri r₁) ∩ triHull2D (rimTri r₂),
          q = q_ctr ∨
          ((r₁.val + 1) % M = r₂.val ∧ q ∈ segment ℝ q_ctr (P_rim[r₂.val]'r₂.isLt)) ∨
          ((r₂.val + 1) % M = r₁.val ∧ q ∈ segment ℝ q_ctr (P_rim[r₁.val]'r₁.isLt)) := by
      intro r₁ r₂ hr_ne q ⟨hq₁, hq₂⟩
      let r'₁ : Fin P_bdry.length := ⟨r₁.val, Nat.lt_of_lt_of_eq r₁.isLt hLenBdry⟩
      let r'₂ : Fin P_bdry.length := ⟨r₂.val, Nat.lt_of_lt_of_eq r₂.isLt hLenBdry⟩
      have hr'_ne : r'₁ ≠ r'₂ := by
        intro h; apply hr_ne; ext; exact congrArg (fun x : Fin P_bdry.length => x.val) h
      have hTriEq : ∀ r : Fin M,
          rimTri r = (q_ctr,
            P_bdry[r.val]'(Nat.lt_of_lt_of_eq r.isLt hLenBdry),
            P_bdry[(r.val + 1) % P_bdry.length]'(Nat.mod_lt _
              (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq r.isLt hLenBdry)))) := by
        intro r
        have h1 := hGetPRimBdry r.val r.isLt (Nat.lt_of_lt_of_eq r.isLt hLenBdry)
        have h2a := hGetPRimBdry ((r.val + 1) % M)
          (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
          (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) hLenBdry)
        dsimp only [rimTri]
        rw [h1, h2a]
        congr 2
        exact hGetIdxBdry _ _ (congrArg (fun n => (r.val + 1) % n) hLenBdry)
      rw [hTriEq r₁] at hq₁
      rw [hTriEq r₂] at hq₂
      rcases hInter_bdry r'₁ r'₂ hr'_ne q ⟨hq₁, hq₂⟩ with hq0 | ⟨hadj, hseg⟩ | ⟨hadj, hseg⟩
      · exact Or.inl hq0
      · right; left
        have hadj' : (r₁.val + 1) % M = r₂.val :=
          (congrArg (fun n => (r₁.val + 1) % n) hLenBdry).trans hadj
        have hpt := hGetPRimBdry r₂.val r₂.isLt r'₂.isLt
        rw [hpt]
        exact ⟨hadj', hseg⟩
      · right; right
        have hadj' : (r₂.val + 1) % M = r₁.val :=
          (congrArg (fun n => (r₂.val + 1) % n) hLenBdry).trans hadj
        have hpt := hGetPRimBdry r₁.val r₁.isLt r'₁.isLt
        rw [hpt]
        exact ⟨hadj', hseg⟩

    have hGauge_rim : ∀ r : Fin M, ∀ α₀ α₁ α₂ : ℝ,
        0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        cut2cwStarGauge q_ctr P_rim
          (α₀ • q_ctr + α₁ • (rimTri r).2.1 + α₂ • (rimTri r).2.2) = α₁ + α₂ :=
      hUnivStarGauge q_ctr P_rim hM3 hDet_rim hInter_rim

    
    let K₁ : ℕ := 2 * (k - 1)
    have hK₁_def : K₁ = 2 * (us.length - 1) := rfl
    have hK₁_2 : 2 ≤ K₁ := by omega
    let V : Fin (K₁ + 1) → ℝ × ℝ := fun j =>
      if hev : j.val % 2 = 0 then
        have hidx : j.val / 2 < us.length := by have := j.isLt; dsimp only [K₁, k] at *; omega
        (((p₀.1 + (Q_u[j.val / 2]'(Nat.lt_of_lt_of_eq hidx hQlen.symm)).1) / 2),
         mBotZ u (us[j.val / 2]'hidx) b)
      else
        have hidx1 : j.val / 2 + 1 < us.length := by have := j.isLt; dsimp only [K₁, k] at *; omega
        have hidx : j.val / 2 < us.length := Nat.lt_of_succ_lt hidx1
        (1 / 3 : ℝ) • p₀ +
          (1 / 3 : ℝ) • (Q_u[j.val / 2]'(Nat.lt_of_lt_of_eq hidx hQlen.symm)) +
          (1 / 3 : ℝ) • (Q_u[j.val / 2 + 1]'(Nat.lt_of_lt_of_eq hidx1 hQlen.symm))

    have hVEven : ∀ (i : ℕ) (hi : i < us.length),
        V ⟨2 * i, by omega⟩ =
          (((p₀.1 + (Q_u[i]'(Nat.lt_of_lt_of_eq hi hQlen.symm)).1) / 2),
           mBotZ u (us[i]'hi) b) := by
      intro i hi
      dsimp only [V]
      have hmod : (2 * i) % 2 = 0 := by omega
      rw [dif_pos hmod]
      have hq : Q_u[(2 * i) / 2]'(by omega) = Q_u[i]'(Nat.lt_of_lt_of_eq hi hQlen.symm) := by
        congr 1; omega
      have hu : us[(2 * i) / 2]'(by omega) = us[i]'hi := by
        congr 1; omega
      rw [hq, hu]

    have hVOdd : ∀ (i : ℕ) (hi1 : i + 1 < us.length),
        V ⟨2 * i + 1, by omega⟩ =
          (1 / 3 : ℝ) • p₀ +
            (1 / 3 : ℝ) • (Q_u[i]'(Nat.lt_of_lt_of_eq (Nat.lt_of_succ_lt hi1) hQlen.symm)) +
            (1 / 3 : ℝ) • (Q_u[i + 1]'(Nat.lt_of_lt_of_eq hi1 hQlen.symm)) := by
      intro i hi1
      dsimp only [V]
      have hmod : ¬ ((2 * i + 1) % 2 = 0) := by omega
      rw [dif_neg hmod]
      have hq0 : Q_u[(2 * i + 1) / 2]'(by omega) =
          Q_u[i]'(Nat.lt_of_lt_of_eq (Nat.lt_of_succ_lt hi1) hQlen.symm) := by
        congr 1; omega
      have hq1 : Q_u[(2 * i + 1) / 2 + 1]'(by omega) =
          Q_u[i + 1]'(Nat.lt_of_lt_of_eq hi1 hQlen.symm) := by
        congr 1; omega
      rw [hq0, hq1]

    have hV0_eq : V 0 = (p₀.1, mBotZ u (us[0]'h0) b) := by
      have h := hVEven 0 h0
      have hfin : (⟨2 * 0, by omega⟩ : Fin (K₁ + 1)) = 0 := Fin.ext rfl
      rw [hfin] at h
      rw [h, hQ0_x]
      ext <;> dsimp <;> ring

    have hVLast_eq : V (Fin.last K₁) = (p₀.1, mBotZ u (us[us.length - 1]'hL) b) := by
      have h := hVEven (us.length - 1) hL
      have hfin : (⟨2 * (us.length - 1), by omega⟩ : Fin (K₁ + 1)) = Fin.last K₁ := by
        ext; simpa using hK₁_def.symm
      rw [hfin] at h
      rw [h, hQL_x]
      ext <;> dsimp <;> ring

    have hV0_1 : (V 0).1 = p₀.1 := by rw [hV0_eq]
    have hVLast_1 : (V (Fin.last K₁)).1 = p₀.1 := by rw [hVLast_eq]

    
    have hV0_2 : sgn_x * ((V 0).2 - p₀.2) < 0 := by
      rw [hV0_eq]
      dsimp only
      have hdet0 := hPrimalDet ⟨0, by omega⟩
      dsimp only at hdet0
      have h1_int : (0 : ℝ) < sgn_x * ((Q_u[1]'(by omega)).1 - p₀.1) := by
        simpa using hQInt_x ⟨1, by omega⟩ (by simp) (by dsimp only; omega)
      have hdet_rewrite : det2D ((Q_u[0]'(by omega)) - p₀) ((Q_u[1]'(by omega)) - p₀) =
          -(sgn_x * ((Q_u[0]'(by omega)).2 - p₀.2)) *
            (sgn_x * ((Q_u[1]'(by omega)).1 - p₀.1)) := by
        calc det2D ((Q_u[0]'(by omega)) - p₀) ((Q_u[1]'(by omega)) - p₀)
            = -((Q_u[0]'(by omega)).2 - p₀.2) * ((Q_u[1]'(by omega)).1 - p₀.1) * 1 := by
                dsimp [det2D]; rw [hQ0_x]; ring
          _ = -(sgn_x * ((Q_u[0]'(by omega)).2 - p₀.2)) *
                (sgn_x * ((Q_u[1]'(by omega)).1 - p₀.1)) := by
                rw [← hsgn_sq]; ring
      rw [hdet_rewrite] at hdet0
      have hB0_neg : sgn_x * ((Q_u[0]'(by omega)).2 - p₀.2) < 0 := by nlinarith
      have habs_B0 : |(Q_u[0]'(by omega)).2 - p₀.2| = -(sgn_x * ((Q_u[0]'(by omega)).2 - p₀.2)) := by
        rcases hsgn_pm with hs | hs
        · rw [hs, one_mul] at hB0_neg ⊢
          exact abs_of_neg hB0_neg
        · rw [hs] at hB0_neg ⊢
          have hpos : (0 : ℝ) < (Q_u[0]'(by omega)).2 - p₀.2 := by linarith
          rw [abs_of_pos hpos]; ring
      have hsh_hi :
          sgn_x * (mBotZ u (us[0]'h0) b - (p₀.2 + (Q_u[0]'(by omega)).2) / 2) ≤
            |mBotZ u (us[0]'h0) b - (p₀.2 + (Q_u[0]'(by omega)).2) / 2| := by
        rcases hsgn_pm with hs | hs
        · rw [hs, one_mul]; exact le_abs_self _
        · rw [hs, neg_one_mul]; exact neg_le_abs _
      have hid : sgn_x * (mBotZ u (us[0]'h0) b - p₀.2) =
          sgn_x * (mBotZ u (us[0]'h0) b - (p₀.2 + (Q_u[0]'(by omega)).2) / 2) +
            (1 / 2) * (sgn_x * ((Q_u[0]'(by omega)).2 - p₀.2)) := by ring
      linarith [hmBotShear0]

    have hVLast_2 : (0 : ℝ) < sgn_x * ((V (Fin.last K₁)).2 - p₀.2) := by
      rw [hVLast_eq]
      dsimp only
      have hdetL := hPrimalDet ⟨us.length - 2, by omega⟩
      dsimp only at hdetL
      have hidxL : us.length - 2 + 1 = us.length - 1 := by omega
      have hQL_sub : Q_u[us.length - 2 + 1]'(by omega) = Q_u[us.length - 1]'(by omega) := by
        congr 1
      rw [hQL_sub] at hdetL
      have hprev_int : (0 : ℝ) < sgn_x * ((Q_u[us.length - 2]'(by omega)).1 - p₀.1) := by
        simpa using hQInt_x ⟨us.length - 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      have hdet_rewrite :
          det2D ((Q_u[us.length - 2]'(by omega)) - p₀) ((Q_u[us.length - 1]'(by omega)) - p₀) =
          (sgn_x * ((Q_u[us.length - 2]'(by omega)).1 - p₀.1)) *
            (sgn_x * ((Q_u[us.length - 1]'(by omega)).2 - p₀.2)) := by
        calc det2D ((Q_u[us.length - 2]'(by omega)) - p₀) ((Q_u[us.length - 1]'(by omega)) - p₀)
            = ((Q_u[us.length - 2]'(by omega)).1 - p₀.1) *
                ((Q_u[us.length - 1]'(by omega)).2 - p₀.2) * 1 := by
                dsimp [det2D]; rw [hQL_x]; ring
          _ = (sgn_x * ((Q_u[us.length - 2]'(by omega)).1 - p₀.1)) *
                (sgn_x * ((Q_u[us.length - 1]'(by omega)).2 - p₀.2)) := by
                rw [← hsgn_sq]; ring
      rw [hdet_rewrite] at hdetL
      have hBL_pos : (0 : ℝ) < sgn_x * ((Q_u[us.length - 1]'(by omega)).2 - p₀.2) := by nlinarith
      have habs_BL : |(Q_u[us.length - 1]'(by omega)).2 - p₀.2| =
          sgn_x * ((Q_u[us.length - 1]'(by omega)).2 - p₀.2) := by
        rcases hsgn_pm with hs | hs
        · rw [hs, one_mul] at hBL_pos ⊢
          exact abs_of_pos hBL_pos
        · rw [hs] at hBL_pos ⊢
          have hneg : (Q_u[us.length - 1]'(by omega)).2 - p₀.2 < (0 : ℝ) := by linarith
          rw [abs_of_neg hneg]; ring
      have hsh_lo :
          -|mBotZ u (us[us.length - 1]'hL) b - (p₀.2 + (Q_u[us.length - 1]'(by omega)).2) / 2| ≤
            sgn_x * (mBotZ u (us[us.length - 1]'hL) b -
              (p₀.2 + (Q_u[us.length - 1]'(by omega)).2) / 2) := by
        rcases hsgn_pm with hs | hs
        · rw [hs, one_mul]; exact neg_abs_le _
        · rw [hs, neg_one_mul]; linarith [le_abs_self
            (mBotZ u (us[us.length - 1]'hL) b - (p₀.2 + (Q_u[us.length - 1]'(by omega)).2) / 2)]
      have hid : sgn_x * (mBotZ u (us[us.length - 1]'hL) b - p₀.2) =
          sgn_x * (mBotZ u (us[us.length - 1]'hL) b -
            (p₀.2 + (Q_u[us.length - 1]'(by omega)).2) / 2) +
          (1 / 2) * (sgn_x * ((Q_u[us.length - 1]'(by omega)).2 - p₀.2)) := by ring
      linarith [hmBotShearL]

    have hQx_nonneg : ∀ (idx : ℕ) (hidx : idx < us.length),
        (0 : ℝ) ≤ sgn_x * ((Q_u[idx]'(Nat.lt_of_lt_of_eq hidx hQlen.symm)).1 - p₀.1) := by
      intro idx hidx
      by_cases h0_eq : idx = 0
      · subst h0_eq; rw [hQ0_x]; ring_nf; exact le_rfl
      · by_cases hL_eq : idx = us.length - 1
        · have hqx : (Q_u[idx]'(Nat.lt_of_lt_of_eq hidx hQlen.symm)).1 = p₀.1 := by
            have hq_eq : (Q_u[idx]'(Nat.lt_of_lt_of_eq hidx hQlen.symm)) =
                (Q_u[us.length - 1]'(by omega)) := by congr 1
            rw [hq_eq, hQL_x]
          rw [hqx]; ring_nf; exact le_rfl
        · exact le_of_lt (hQInt_x ⟨idx, hidx⟩ h0_eq hL_eq)

    have hVInt_1 : ∀ j : Fin (K₁ + 1), j.val ≠ 0 → j.val ≠ K₁ →
        (0 : ℝ) < sgn_x * ((V j).1 - p₀.1) := by
      intro j hj0 hjK
      by_cases hev : j.val % 2 = 0
      · have hidx : j.val / 2 < us.length := by have := j.isLt; omega
        have hj_eq : j = ⟨2 * (j.val / 2), by have := j.isLt; omega⟩ := by
          ext; dsimp only; omega
        rw [hj_eq, hVEven (j.val / 2) hidx]
        have hpos := hQInt_x ⟨j.val / 2, hidx⟩ (by dsimp only; omega)
          (by have := j.isLt; dsimp only; omega)
        dsimp only at hpos ⊢
        linarith
      · have hidx1 : j.val / 2 + 1 < us.length := by have := j.isLt; omega
        have hidx : j.val / 2 < us.length := Nat.lt_of_succ_lt hidx1
        have hj_eq : j = ⟨2 * (j.val / 2) + 1, by have := j.isLt; omega⟩ := by
          ext; dsimp only; omega
        rw [hj_eq, hVOdd (j.val / 2) hidx1]
        have hnn0 := hQx_nonneg (j.val / 2) hidx
        have hnn1 := hQx_nonneg (j.val / 2 + 1) hidx1
        have hsum_pos :
            (0 : ℝ) < sgn_x * ((Q_u[j.val / 2]'(Nat.lt_of_lt_of_eq hidx hQlen.symm)).1 - p₀.1) +
                sgn_x * ((Q_u[j.val / 2 + 1]'(Nat.lt_of_lt_of_eq hidx1 hQlen.symm)).1 - p₀.1) := by
          by_cases hi0 : j.val / 2 = 0
          · have hp1 := hQInt_x ⟨j.val / 2 + 1, hidx1⟩ (by dsimp only; omega) (by dsimp only; omega)
            dsimp only at hp1
            linarith
          · have hp0 := hQInt_x ⟨j.val / 2, hidx⟩ (by dsimp only; exact hi0) (by dsimp only; omega)
            dsimp only at hp0
            linarith
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linarith

    have hVDetP0 : ∀ a : Fin K₁, 0 < det2D (V a.castSucc - p₀) (V a.succ - p₀) := by
      intro a
      by_cases ha0 : a.val = 0
      · have hcs : a.castSucc = 0 := Fin.ext ha0
        have hsc : a.succ = ⟨1, by omega⟩ := Fin.ext (by change a.val + 1 = 1; omega)
        rw [hcs, hsc]
        have hv1_pos : (0 : ℝ) < sgn_x * ((V ⟨1, by omega⟩).1 - p₀.1) :=
          hVInt_1 ⟨1, by omega⟩ (by simp) (by dsimp only; omega)
        have hdet_eq : det2D (V 0 - p₀) (V ⟨1, by omega⟩ - p₀) =
            -(sgn_x * ((V 0).2 - p₀.2)) * (sgn_x * ((V ⟨1, by omega⟩).1 - p₀.1)) := by
          calc det2D (V 0 - p₀) (V ⟨1, by omega⟩ - p₀)
              = -((V 0).2 - p₀.2) * ((V ⟨1, by omega⟩).1 - p₀.1) * 1 := by
                  dsimp [det2D]; rw [hV0_1]; ring
            _ = -(sgn_x * ((V 0).2 - p₀.2)) * (sgn_x * ((V ⟨1, by omega⟩).1 - p₀.1)) := by
                  rw [← hsgn_sq]; ring
        rw [hdet_eq]
        nlinarith
      · by_cases haL : a.val + 1 = K₁
        · have hsc : a.succ = Fin.last K₁ := Fin.ext haL
          have hcs_pos : (0 : ℝ) < sgn_x * ((V a.castSucc).1 - p₀.1) :=
            hVInt_1 a.castSucc ha0 (by dsimp only [Fin.val_castSucc]; omega)
          rw [hsc]
          have hdet_eq : det2D (V a.castSucc - p₀) (V (Fin.last K₁) - p₀) =
              (sgn_x * ((V a.castSucc).1 - p₀.1)) *
                (sgn_x * ((V (Fin.last K₁)).2 - p₀.2)) := by
            calc det2D (V a.castSucc - p₀) (V (Fin.last K₁) - p₀)
                = ((V a.castSucc).1 - p₀.1) * ((V (Fin.last K₁)).2 - p₀.2) * 1 := by
                    dsimp [det2D]; rw [hVLast_1]; ring
              _ = (sgn_x * ((V a.castSucc).1 - p₀.1)) *
                    (sgn_x * ((V (Fin.last K₁)).2 - p₀.2)) := by
                    rw [← hsgn_sq]; ring
          rw [hdet_eq]
          exact mul_pos hcs_pos hVLast_2
        · let i := a.val / 2
          have hi_def : i = a.val / 2 := rfl
          have hi1 : i + 1 < us.length := by have := a.isLt; omega
          have hi : i < us.length := Nat.lt_of_succ_lt hi1
          have hdet_i := hPrimalDet ⟨i, by omega⟩
          dsimp only at hdet_i
          by_cases hev : a.val % 2 = 0
          · have hi_pos : i ≠ 0 := by omega
            have hi_notL : i ≠ us.length - 1 := by omega
            have hcs : a.castSucc = ⟨2 * i, by omega⟩ := by
              ext; dsimp only [Fin.val_castSucc]; omega
            have hsc : a.succ = ⟨2 * i + 1, by omega⟩ := by
              ext; dsimp only [Fin.val_succ]; omega
            rw [hcs, hsc, hVEven i hi, hVOdd i hi1, hmBotIntMid ⟨i, hi⟩ hi_pos hi_notL]
            have hdet_eq :
                det2D ((((p₀.1 + (Q_u[i]'(Nat.lt_of_lt_of_eq hi hQlen.symm)).1) / 2,
                    (p₀.2 + (Q_u[i]'(Nat.lt_of_lt_of_eq hi hQlen.symm)).2) / 2) : ℝ × ℝ) - p₀)
                  (((1 / 3 : ℝ) • p₀ +
                    (1 / 3 : ℝ) • (Q_u[i]'(Nat.lt_of_lt_of_eq hi hQlen.symm)) +
                    (1 / 3 : ℝ) • (Q_u[i + 1]'(Nat.lt_of_lt_of_eq hi1 hQlen.symm))) - p₀) =
                (1 / 6 : ℝ) * det2D ((Q_u[i]'(by omega)) - p₀) ((Q_u[i + 1]'(by omega)) - p₀) := by
              dsimp [det2D]; ring
            rw [hdet_eq]
            linarith
          · have hi1_pos : i + 1 ≠ 0 := by omega
            have hi1_notL : i + 1 ≠ us.length - 1 := by have := a.isLt; omega
            have hcs : a.castSucc = ⟨2 * i + 1, by omega⟩ := by
              ext; dsimp only [Fin.val_castSucc]; omega
            have hsc : a.succ = ⟨2 * (i + 1), by omega⟩ := by
              ext; dsimp only [Fin.val_succ]; omega
            rw [hcs, hsc, hVOdd i hi1, hVEven (i + 1) hi1,
              hmBotIntMid ⟨i + 1, hi1⟩ hi1_pos hi1_notL]
            have hdet_eq :
                det2D ((((1 / 3 : ℝ) • p₀ +
                    (1 / 3 : ℝ) • (Q_u[i]'(Nat.lt_of_lt_of_eq hi hQlen.symm)) +
                    (1 / 3 : ℝ) • (Q_u[i + 1]'(Nat.lt_of_lt_of_eq hi1 hQlen.symm))) - p₀))
                  ((((p₀.1 + (Q_u[i + 1]'(Nat.lt_of_lt_of_eq hi1 hQlen.symm)).1) / 2,
                    (p₀.2 + (Q_u[i + 1]'(Nat.lt_of_lt_of_eq hi1 hQlen.symm)).2) / 2) : ℝ × ℝ) - p₀) =
                (1 / 6 : ℝ) * det2D ((Q_u[i]'(by omega)) - p₀) ((Q_u[i + 1]'(by omega)) - p₀) := by
              dsimp [det2D]; ring
            rw [hdet_eq]
            linarith

    have hVDetQ : ∀ a : Fin K₁, 0 < det2D (V a.castSucc - q_ctr) (V a.succ - q_ctr) := by
      intro a
      let i : Fin (us.length - 1) := ⟨a.val / 2, by have := a.isLt; omega⟩
      have hi_val : i.val = a.val / 2 := rfl
      have hi1 : i.val + 1 < us.length := by omega
      have hi : i.val < us.length := Nat.lt_of_succ_lt hi1
      obtain ⟨hd_even, hd_odd⟩ := hCoarseQDet i
      by_cases hev : a.val % 2 = 0
      · have hcs : a.castSucc = ⟨2 * i.val, by omega⟩ := by
          ext; dsimp only [Fin.val_castSucc]; omega
        have hsc : a.succ = ⟨2 * i.val + 1, by omega⟩ := by
          ext; dsimp only [Fin.val_succ]; omega
        rw [hcs, hsc, hVEven i.val hi, hVOdd i.val hi1]
        exact hd_even
      · have hcs : a.castSucc = ⟨2 * i.val + 1, by omega⟩ := by
          ext; dsimp only [Fin.val_castSucc]; omega
        have hsc : a.succ = ⟨2 * (i.val + 1), by omega⟩ := by
          ext; dsimp only [Fin.val_succ]; omega
        rw [hcs, hsc, hVOdd i.val hi1, hVEven (i.val + 1) hi1]
        exact hd_odd

    have hGetDQ : ∀ (idx : ℕ) (hidx : idx < Q_u.length), Q_u.getD idx p₀ = Q_u[idx]'hidx := by
      intro idx hidx
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]

    have hSecMemIff : ∀ S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        S ∈ cut2cwLidSectorsP0 p₀ us Q_u (fun v => mBotZ u v b) false ↔
          ∃ a : Fin K₁, S = (p₀, V a.castSucc, V a.succ) := by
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
        have hB : Q_u.getD i.val p₀ = Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm) :=
          hGetDQ i.val _
        have hC : Q_u.getD ((i.val + 1) % us.length) p₀ =
            Q_u[i.val + 1]'(Nat.lt_of_lt_of_eq hcond hQlen.symm) := by
          simp only [hmod]
          exact hGetDQ (i.val + 1) _
        have hvC : (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            (us[i.val + 1]'hcond) := by congr 1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · refine ⟨⟨2 * i.val, by omega⟩, ?_⟩
          have hcs : (⟨2 * i.val, by omega⟩ : Fin K₁).castSucc = ⟨2 * i.val, by omega⟩ := Fin.ext rfl
          have hsc : (⟨2 * i.val, by omega⟩ : Fin K₁).succ = ⟨2 * i.val + 1, by omega⟩ := Fin.ext rfl
          rw [hcs, hsc, hVEven i.val i.isLt, hVOdd i.val hcond, hB, hC]
        · refine ⟨⟨2 * i.val + 1, by omega⟩, ?_⟩
          have hcs : (⟨2 * i.val + 1, by omega⟩ : Fin K₁).castSucc =
              ⟨2 * i.val + 1, by omega⟩ := Fin.ext rfl
          have hsc : (⟨2 * i.val + 1, by omega⟩ : Fin K₁).succ =
              ⟨2 * (i.val + 1), by omega⟩ := Fin.ext rfl
          rw [hcs, hsc, hVOdd i.val hcond, hVEven (i.val + 1) hcond, hB, hC, hvC]
      · rintro ⟨a, rfl⟩
        let idx := a.val / 2
        have hidx_def : idx = a.val / 2 := rfl
        have hidx1 : idx + 1 < us.length := by have := a.isLt; omega
        have hidx : idx < us.length := Nat.lt_of_succ_lt hidx1
        refine ⟨⟨idx, hidx⟩, List.mem_finRange _, ?_⟩
        have hiff : false = true ∨ idx + 1 < us.length := Or.inr hidx1
        dsimp only
        rw [if_pos hiff]
        have hmod : (idx + 1) % us.length = idx + 1 := Nat.mod_eq_of_lt hidx1
        have hB : Q_u.getD idx p₀ = Q_u[idx]'(Nat.lt_of_lt_of_eq hidx hQlen.symm) :=
          hGetDQ idx _
        have hC : Q_u.getD ((idx + 1) % us.length) p₀ =
            Q_u[idx + 1]'(Nat.lt_of_lt_of_eq hidx1 hQlen.symm) := by
          simp only [hmod]; exact hGetDQ (idx + 1) _
        have hvC : (us[(idx + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx))) =
            (us[idx + 1]'hidx1) := by congr 1
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases hev : a.val % 2 = 0
        · left
          have hcs : a.castSucc = ⟨2 * idx, by omega⟩ := by
            ext; dsimp only [Fin.val_castSucc]; omega
          have hsc : a.succ = ⟨2 * idx + 1, by omega⟩ := by
            ext; dsimp only [Fin.val_succ]; omega
          rw [hcs, hsc, hVEven idx hidx, hVOdd idx hidx1, hB, hC]
        · right
          have hcs : a.castSucc = ⟨2 * idx + 1, by omega⟩ := by
            ext; dsimp only [Fin.val_castSucc]; omega
          have hsc : a.succ = ⟨2 * (idx + 1), by omega⟩ := by
            ext; dsimp only [Fin.val_succ]; omega
          rw [hcs, hsc, hVOdd idx hidx1, hVEven (idx + 1) hidx1, hB, hC, hvC]

    have hRimSegUnionEq :
        (⋃ r : Fin P_rim.length,
          segment ℝ (P_rim[r.val]'r.isLt)
            (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) =
        segment ℝ (V (Fin.last K₁)) (V 0) ∪
          (⋃ a : Fin K₁, segment ℝ (V a.castSucc) (V a.succ)) := by
      have hLHS :
          (⋃ r : Fin P_rim.length,
            segment ℝ (P_rim[r.val]'r.isLt)
              (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) =
          (⋃ r' : Fin P_bdry.length,
            segment ℝ (P_bdry[r'.val]'r'.isLt)
              (P_bdry[(r'.val + 1) % P_bdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r'.isLt)))) := by
        ext q
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨r, hr⟩
          let r' : Fin P_bdry.length := ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hPRimBdry_len⟩
          have h1 := hGetPRimBdry r.val r.isLt r'.isLt
          have h2a := hGetPRimBdry ((r.val + 1) % P_rim.length)
            (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
            (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) hPRimBdry_len)
          have h2 : P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
              P_bdry[(r'.val + 1) % P_bdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r'.isLt)) := by
            rw [h2a]
            exact hGetIdxBdry _ _ (congrArg (fun n => (r.val + 1) % n) hPRimBdry_len)
          rw [h1, h2] at hr
          exact ⟨r', hr⟩
        · rintro ⟨r', hr'⟩
          let r : Fin P_rim.length := ⟨r'.val, Nat.lt_of_lt_of_eq r'.isLt hPRimBdry_len.symm⟩
          have h1 := hGetPRimBdry r.val r.isLt r'.isLt
          have h2a := hGetPRimBdry ((r.val + 1) % P_rim.length)
            (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
            (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) hPRimBdry_len)
          have h2 : P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
              P_bdry[(r'.val + 1) % P_bdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r'.isLt)) := by
            rw [h2a]
            exact hGetIdxBdry _ _ (congrArg (fun n => (r'.val + 1) % n) hPRimBdry_len)
          rw [← h1, ← h2] at hr'
          exact ⟨r, hr'⟩
      rw [hLHS, hBdrySegEq, hVLast_eq, hV0_eq]
      congr 1
      ext q
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨S, hS, hq⟩
        obtain ⟨a, rfl⟩ := (hSecMemIff S).mp hS
        exact ⟨a, hq⟩
      · rintro ⟨a, hq⟩
        exact ⟨(p₀, V a.castSucc, V a.succ), (hSecMemIff _).mpr ⟨a, rfl⟩, hq⟩

    have hDLid_V : D_lid = (⋃ a : Fin K₁, triHull2D (p₀, V a.castSucc, V a.succ)) := by
      dsimp only [D_lid, p₀, us]
      rw [hisInt]
      unfold cut2cwLidSetP0
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨S, hS, hq⟩
        obtain ⟨a, rfl⟩ := (hSecMemIff S).mp hS
        exact ⟨a, hq⟩
      · rintro ⟨a, hq⟩
        exact ⟨(p₀, V a.castSucc, V a.succ), (hSecMemIff _).mpr ⟨a, rfl⟩, hq⟩

    have hStarRecenter := cut2cw_recentered_star_polygon_eq p₀ q_ctr sgn_x K₁ V P_rim
      hK₁_2 hM3 hsgn_pm hqCtr_x hqCtr_2 hV0_1 hV0_2 hVLast_1 hVLast_2 hVInt_1
      hVDetP0 hVDetQ hRimSegUnionEq hDet_rim hGauge_rim

    have hDLid_union : D_lid = (⋃ r : Fin M, triHull2D (rimTri r)) :=
      hDLid_V.trans hStarRecenter

    exact ⟨hLenP, hM3, hDet_rim, hGauge_rim, hDLid_union, hInter_rim⟩


theorem cut2cw_cone_tets_cover_bounds_and_disj {n N₂ : ℕ} (h' : Fin n → ℝ) (c₁ δ : ℝ)
    (C'₂ : Finset (Fin n)) (v_u : Fin n) (p₀ : ℝ × ℝ) (vMap : Fin N₂ → Fin n)
    (us : List (Fin N₂)) (Q : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ)
    (tChainInt : Fin N₂ → List (Fin n × Fin n × Fin n × Fin n))
    (wChainInt : Fin N₂ → List (Fin n))
    (tChainBdry : Fin N₂ → List (Fin n × Fin n × Fin n × Fin n))
    (wChainBdry : Fin N₂ → List (Fin n))
    (isInt : Bool) (lidTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :
    3 ≤ us.length →
    ∀ (hlen : Q.length = us.length),
    (∀ q ∈ Q, q ≠ p₀) →
    Q.Nodup →
    p₀.1 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) →
    (isInt = true → |p₀.1| < 1 / 8) →
    (∀ i : Fin us.length,
      let v := us[i.val]'i.isLt
      let B := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      B.1 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧ |B.2 - p₀.2| < 1 / 3 ∧
      ∃ δ_B : ℝ, |δ_B| < 1 / 64 ∧
        (((p₀.1 + B.1) / 2, mBotZOf v) : ℝ × ℝ) = (1 / 2 - δ_B) • p₀ + (1 / 2 + δ_B) • B) →
    (∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
      let B := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      let C := Q[(i.val + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
      0 < det2D (B - p₀) (C - p₀)) →
    (∀ i₁ i₂ : Fin us.length,
      (isInt = true ∨ i₁.val + 1 < us.length) →
      (isInt = true ∨ i₂.val + 1 < us.length) →
      let B₁ := Q[i₁.val]'(Nat.lt_of_lt_of_eq i₁.isLt hlen.symm)
      let C₁ := Q[(i₁.val + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)) hlen.symm)
      let B₂ := Q[i₂.val]'(Nat.lt_of_lt_of_eq i₂.isLt hlen.symm)
      let C₂ := Q[(i₂.val + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)) hlen.symm)
      triHull2D (p₀, B₁, C₁) ∩ triHull2D (p₀, B₂, C₂) =
        convexHull ℝ (({p₀, B₁, C₁} : Set (ℝ × ℝ)) ∩ {p₀, B₂, C₂})) →
    ((isInt = true → ∀ v ∈ us,
        1 ≤ (wChainInt v).length ∧ (wChainInt v).length + 1 = (tChainInt v).length) ∧
     (isInt = false →
        (∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
          1 ≤ (wChainInt (us[i.val]'i.isLt)).length ∧
          (wChainInt (us[i.val]'i.isLt)).length + 1 = (tChainInt (us[i.val]'i.isLt)).length) ∧
        (∀ h0 : 0 < us.length,
          1 ≤ (wChainBdry (us[0]'h0)).length ∧
          (wChainBdry (us[0]'h0)).length = (tChainBdry (us[0]'h0)).length) ∧
        (∀ hL : us.length - 1 < us.length,
          1 ≤ (wChainBdry (us[us.length - 1]'hL)).length ∧
          (wChainBdry (us[us.length - 1]'hL)).length = (tChainBdry (us[us.length - 1]'hL)).length))) →
    (∀ d ∈ lidTris2D, 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1)) →
    (∀ i j : Fin lidTris2D.length, i ≠ j →
      Disjoint (interior (triHull2D (lidTris2D[i.val]'i.isLt)))
               (interior (triHull2D (lidTris2D[j.val]'j.isLt)))) →
    cut2cwLidSetP0 p₀ us Q mBotZOf isInt = {q : ℝ × ℝ | ∃ d ∈ lidTris2D, q ∈ triHull2D d} →
    let wallRecs := cut2cwWallRecords h' c₁ δ C'₂ v_u p₀ vMap us Q mBotZOf
      tChainInt wChainInt tChainBdry wChainBdry isInt
    let cupTets := cut2cwCupTets p₀ lidTris2D wallRecs
    let Cyl_u : Set R3 := {x : R3 | ∃ T ∈ cupTets, x ∈ polyCellSet (tetCell T)}
    Cyl_u = cut2cSlantedCupModelSet p₀ us Q mBotZOf isInt ∧
    (∀ T ∈ cupTets, 0 < tetDet T ∧ ∀ x ∈ polyCellSet (tetCell T),
      x 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 ∧
      |x 2 - p₀.2| < 2 / 9 ∧ (isInt = true → |x 0| < 1 / 8)) ∧
    (∀ i j : Fin cupTets.length, i ≠ j →
      Disjoint (interior (polyCellSet (tetCell (cupTets[i.val]'i.isLt))))
               (interior (polyCellSet (tetCell (cupTets[j.val]'j.isLt))))) ∧
    (∀ T ∈ cupTets,
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      ∀ x : R3,
        (x ∈ polyCellSet (tetCell T) ↔ ∀ j : Fin 4, 0 ≤ cut2cwTetBary T x j) ∧
        x = cut2cwTetBary T x 0 • T.1 + cut2cwTetBary T x 1 • T.2.1 +
            cut2cwTetBary T x 2 • T.2.2.1 + cut2cwTetBary T x 3 • T.2.2.2) :=
by
  have hR3Ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext m
    fin_cases m
    · exact h0
    · exact h1
    · exact h2
  have hCol0 : ∀ (τ : ℝ) (q : ℝ × ℝ), (cut2cMkColPt τ q) 0 = q.1 := fun _ _ => rfl
  have hCol1 : ∀ (τ : ℝ) (q : ℝ × ℝ), (cut2cMkColPt τ q) 1 = τ := fun _ _ => rfl
  have hCol2 : ∀ (τ : ℝ) (q : ℝ × ℝ), (cut2cMkColPt τ q) 2 = q.2 := fun _ _ => rfl
  have hProjCol : ∀ (τ : ℝ) (q : ℝ × ℝ), cut2cProj02 (cut2cMkColPt τ q) = q :=
    fun _ _ => Prod.ext rfl rfl
  have hProjAdd : ∀ (x y : R3), cut2cProj02 (x + y) = cut2cProj02 x + cut2cProj02 y :=
    fun _ _ => Prod.ext rfl rfl
  have hProjSmul : ∀ (a : ℝ) (x : R3), cut2cProj02 (a • x) = a • cut2cProj02 x :=
    fun _ _ => Prod.ext rfl rfl
  have hSetSwap34 : ∀ {α : Type} (a b c d : α), ({a, b, c, d} : Set α) = {a, b, d, c} := by
    intro α a b c d; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hSetSwap23 : ∀ {α : Type} (a b c : α), ({a, b, c} : Set α) = {a, c, b} := by
    intro α a b c; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hTetDetCol : ∀ (τ₁ τ₂ τ₃ : ℝ) (q₁ q₂ q₃ : ℝ × ℝ),
      tetDet (cut2cMkColPt 0 p₀, cut2cMkColPt τ₁ q₁, cut2cMkColPt τ₂ q₂, cut2cMkColPt τ₃ q₃) =
        τ₁ * det2D (q₃ - p₀) (q₂ - p₀) +
        τ₂ * det2D (q₁ - p₀) (q₃ - p₀) +
        τ₃ * det2D (q₂ - p₀) (q₁ - p₀) := by
    intro τ₁ τ₂ τ₃ q₁ q₂ q₃
    simp only [tetDet, det3Vec, PiLp.sub_apply, hCol0, hCol1, hCol2, det2D, Prod.fst_sub, Prod.snd_sub]
    ring
  have hGetEqNat : ∀ {α : Type} (L : List α) {m₁ m₂ : ℕ} (h₁ : m₁ < L.length) (h₂ : m₂ < L.length),
      m₁ = m₂ → L[m₁]'h₁ = L[m₂]'h₂ := by
    rintro α L m _ h₁ h₂ rfl; rfl
  have hConv3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (v₀ v₁ v₂ x : E),
      x ∈ convexHull ℝ ({v₀, v₁, v₂} : Set E) ↔
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
          w₀ + w₁ + w₂ = 1 ∧ x = w₀ • v₀ + w₁ • v₁ + w₂ • v₂ := by
    intro E _ _ v₀ v₁ v₂ x
    constructor
    · intro hx
      let W : Set E := {z | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
        w₀ + w₁ + w₂ = 1 ∧ z = w₀ • v₀ + w₁ • v₁ + w₂ • v₂}
      have hSub : ({v₀, v₁, v₂} : Set E) ⊆ W := by
        intro z hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp only [one_smul, zero_smul, add_zero]⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp only [one_smul, zero_smul, zero_add, add_zero]⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp only [one_smul, zero_smul, zero_add]⟩
      have hConvW : Convex ℝ W := by
        rintro z₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ha, rfl⟩ z₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hb, rfl⟩
          t₁ t₂ ht₁ ht₂ htt
        refine ⟨t₁ * a₀ + t₂ * b₀, t₁ * a₁ + t₂ * b₁, t₁ * a₂ + t₂ * b₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        simp only [smul_add, smul_smul, add_smul]
        abel
      exact convexHull_min hSub hConvW hx
    · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
      let S : Set E := {v₀, v₁, v₂}
      let w : Fin 3 → ℝ := ![w₀, w₁, w₂]
      let z : Fin 3 → E := ![v₀, v₁, v₂]
      have hmem := (convex_convexHull ℝ S).sum_mem (t := Finset.univ) (w := w) (z := z)
        (fun i _ => by fin_cases i <;> simp [w, hw₀, hw₁, hw₂])
        (by rw [Fin.sum_univ_three]; simpa only [w, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hsum)
        (fun i _ => subset_convexHull ℝ S (by fin_cases i <;> simp [z, S]))
      rw [Fin.sum_univ_three] at hmem
      simpa only [w, z, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_assoc] using hmem
  have hConv4 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (v₀ v₁ v₂ v₃ x : E),
      x ∈ convexHull ℝ ({v₀, v₁, v₂, v₃} : Set E) ↔
        ∃ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧
          w₀ + w₁ + w₂ + w₃ = 1 ∧
          x = w₀ • v₀ + w₁ • v₁ + w₂ • v₂ + w₃ • v₃ := by
    intro E _ _ v₀ v₁ v₂ v₃ x
    constructor
    · intro hx
      let W : Set E := {z | ∃ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧
        w₀ + w₁ + w₂ + w₃ = 1 ∧ z = w₀ • v₀ + w₁ • v₁ + w₂ • v₂ + w₃ • v₃}
      have hSub : ({v₀, v₁, v₂, v₃} : Set E) ⊆ W := by
        intro z hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp only [one_smul, zero_smul, add_zero]⟩
        · exact ⟨0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp only [one_smul, zero_smul, zero_add, add_zero]⟩
        · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp only [one_smul, zero_smul, zero_add, add_zero]⟩
        · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp only [one_smul, zero_smul, zero_add]⟩
      have hConvW : Convex ℝ W := by
        rintro z₁ ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, ha, rfl⟩
          z₂ ⟨b₀, b₁, b₂, b₃, hb₀, hb₁, hb₂, hb₃, hb, rfl⟩ t₁ t₂ ht₁ ht₂ htt
        refine ⟨t₁ * a₀ + t₂ * b₀, t₁ * a₁ + t₂ * b₁, t₁ * a₂ + t₂ * b₂, t₁ * a₃ + t₂ * b₃,
          by positivity, by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        simp only [smul_add, smul_smul, add_smul]
        abel
      exact convexHull_min hSub hConvW hx
    · rintro ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hsum, rfl⟩
      let S : Set E := {v₀, v₁, v₂, v₃}
      let w : Fin 4 → ℝ := ![w₀, w₁, w₂, w₃]
      let z : Fin 4 → E := ![v₀, v₁, v₂, v₃]
      have hmem := (convex_convexHull ℝ S).sum_mem (t := Finset.univ) (w := w) (z := z)
        (fun i _ => by fin_cases i <;> simp [w, hw₀, hw₁, hw₂, hw₃])
        (by rw [Fin.sum_univ_four]; simpa only [w, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hsum)
        (fun i _ => subset_convexHull ℝ S (by fin_cases i <;> simp [z, S]))
      rw [Fin.sum_univ_four] at hmem
      simpa only [w, z, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_assoc] using hmem
  have hPairwiseFlatMap : ∀ {α β : Type} {R : β → β → Prop} {xs : List α} {f : α → List β},
      (∀ a ∈ xs, List.Pairwise R (f a)) →
      xs.Pairwise (fun a b => ∀ x ∈ f a, ∀ y ∈ f b, R x y) →
      List.Pairwise R (xs.flatMap f) := by
    intro α β R xs f hInner hOuter
    induction xs with
    | nil => exact List.Pairwise.nil
    | cons a rest ih =>
      rw [List.flatMap_cons, List.pairwise_append]
      rw [List.pairwise_cons] at hOuter
      refine ⟨hInner a (List.mem_cons_self ..),
        ih (fun b hb => hInner b (List.mem_cons_of_mem _ hb)) hOuter.2, ?_⟩
      intro x hx y hy
      rcases List.mem_flatMap.mp hy with ⟨b, hb, hyb⟩
      exact hOuter.1 b hb x hx y hyb
  have hTet : ∀ T : Tet3, 0 < tetDet T →
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      (∀ x : R3,
        (x ∈ polyCellSet (tetCell T) ↔ ∀ j : Fin 4, 0 ≤ cut2cwTetBary T x j) ∧
        x = cut2cwTetBary T x 0 • T.1 + cut2cwTetBary T x 1 • T.2.1 +
            cut2cwTetBary T x 2 • T.2.2.1 + cut2cwTetBary T x 3 • T.2.2.2) ∧
      (∀ x ∈ interior (polyCellSet (tetCell T)),
        ∃ b₀ b₁ b₂ b₃ : ℝ, 0 < b₀ ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧
          b₀ + b₁ + b₂ + b₃ = 1 ∧
          x = b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2) := by
    intro T hD
    have hD_ne : tetDet T ≠ 0 := ne_of_gt hD
    have hInner1 : ∀ x : R3, inner ℝ (tetNormal1 T) (x - T.1) = tetDet (T.1, x, T.2.2.1, T.2.2.2) := by
      intro x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [tetNormal1, crossR3, BraidClosure.mkR3, tetDet, det3Vec, PiLp.toLp_apply,
        PiLp.sub_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
        one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, RCLike.inner_apply, conj_trivial]
      ring
    have hInner2 : ∀ x : R3, inner ℝ (tetNormal2 T) (x - T.1) = tetDet (T.1, T.2.1, x, T.2.2.2) := by
      intro x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [tetNormal2, crossR3, BraidClosure.mkR3, tetDet, det3Vec, PiLp.toLp_apply,
        PiLp.sub_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
        one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, RCLike.inner_apply, conj_trivial]
      ring
    have hInner3 : ∀ x : R3, inner ℝ (tetNormal3 T) (x - T.1) = tetDet (T.1, T.2.1, T.2.2.1, x) := by
      intro x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [tetNormal3, crossR3, BraidClosure.mkR3, tetDet, det3Vec, PiLp.toLp_apply,
        PiLp.sub_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
        one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, RCLike.inner_apply, conj_trivial]
      ring
    have hDet0 : ∀ x : R3,
        tetDet (x, T.2.1, T.2.2.1, T.2.2.2) = tetDet T - inner ℝ (tetNormal0 T) (x - T.1) := by
      intro x
      unfold tetNormal0
      rw [inner_add_left, inner_add_left, hInner1, hInner2, hInner3]
      simp only [tetDet, det3Vec, PiLp.sub_apply]
      ring
    have hSum1 : ∀ x : R3,
        cut2cwTetBary T x 0 + cut2cwTetBary T x 1 + cut2cwTetBary T x 2 + cut2cwTetBary T x 3 = 1 := by
      intro x
      simp only [cut2cwTetBary, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons]
      rw [hDet0 x, ← hInner1 x, ← hInner2 x, ← hInner3 x]
      unfold tetNormal0
      rw [inner_add_left, inner_add_left]
      field_simp [hD_ne]
      ring
    have hRecon : ∀ x : R3,
        x = cut2cwTetBary T x 0 • T.1 + cut2cwTetBary T x 1 • T.2.1 +
            cut2cwTetBary T x 2 • T.2.2.1 + cut2cwTetBary T x 3 • T.2.2.2 := by
      intro x
      have hb0 : cut2cwTetBary T x 0 =
          1 - cut2cwTetBary T x 1 - cut2cwTetBary T x 2 - cut2cwTetBary T x 3 := by
        linarith [hSum1 x]
      have hCramer0 :
          (x 0 - T.1 0) * tetDet T =
            tetDet (T.1, x, T.2.2.1, T.2.2.2) * (T.2.1 0 - T.1 0) +
            tetDet (T.1, T.2.1, x, T.2.2.2) * (T.2.2.1 0 - T.1 0) +
            tetDet (T.1, T.2.1, T.2.2.1, x) * (T.2.2.2 0 - T.1 0) := by
        simp only [tetDet, det3Vec, PiLp.sub_apply]; ring
      have hCramer1 :
          (x 1 - T.1 1) * tetDet T =
            tetDet (T.1, x, T.2.2.1, T.2.2.2) * (T.2.1 1 - T.1 1) +
            tetDet (T.1, T.2.1, x, T.2.2.2) * (T.2.2.1 1 - T.1 1) +
            tetDet (T.1, T.2.1, T.2.2.1, x) * (T.2.2.2 1 - T.1 1) := by
        simp only [tetDet, det3Vec, PiLp.sub_apply]; ring
      have hCramer2 :
          (x 2 - T.1 2) * tetDet T =
            tetDet (T.1, x, T.2.2.1, T.2.2.2) * (T.2.1 2 - T.1 2) +
            tetDet (T.1, T.2.1, x, T.2.2.2) * (T.2.2.1 2 - T.1 2) +
            tetDet (T.1, T.2.1, T.2.2.1, x) * (T.2.2.2 2 - T.1 2) := by
        simp only [tetDet, det3Vec, PiLp.sub_apply]; ring
      refine hR3Ext ?_ ?_ ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hb0]; simp only [cut2cwTetBary, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hD_ne]; linarith [hCramer0]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hb0]; simp only [cut2cwTetBary, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hD_ne]; linarith [hCramer1]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hb0]; simp only [cut2cwTetBary, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hD_ne]; linarith [hCramer2]
    have hUniq : ∀ (x : R3) (c0 c1 c2 c3 : ℝ),
        c0 + c1 + c2 + c3 = 1 →
        x = c0 • T.1 + c1 • T.2.1 + c2 • T.2.2.1 + c3 • T.2.2.2 →
        cut2cwTetBary T x 0 = c0 ∧ cut2cwTetBary T x 1 = c1 ∧
        cut2cwTetBary T x 2 = c2 ∧ cut2cwTetBary T x 3 = c3 := by
      intro x c0 c1 c2 c3 hcs hx
      have hc0 : c0 = 1 - c1 - c2 - c3 := by linarith
      have hsub : ∀ m : Fin 3,
          (x - T.1) m = c1 * (T.2.1 - T.1) m + c2 * (T.2.2.1 - T.1) m + c3 * (T.2.2.2 - T.1) m := by
        intro m; rw [hx, hc0]
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hb1 : cut2cwTetBary T x 1 = c1 := by
        simp only [cut2cwTetBary, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val]
        have hd : tetDet (T.1, x, T.2.2.1, T.2.2.2) = c1 * tetDet T := by
          simp only [tetDet, det3Vec, hsub 0, hsub 1, hsub 2]; ring
        rw [hd, mul_div_cancel_right₀ c1 hD_ne]
      have hb2 : cut2cwTetBary T x 2 = c2 := by
        simp only [cut2cwTetBary, Fin.isValue, Matrix.cons_val]
        have hd : tetDet (T.1, T.2.1, x, T.2.2.2) = c2 * tetDet T := by
          simp only [tetDet, det3Vec, hsub 0, hsub 1, hsub 2]; ring
        rw [hd, mul_div_cancel_right₀ c2 hD_ne]
      have hb3 : cut2cwTetBary T x 3 = c3 := by
        simp only [cut2cwTetBary, Fin.isValue, Matrix.cons_val]
        have hd : tetDet (T.1, T.2.1, T.2.2.1, x) = c3 * tetDet T := by
          simp only [tetDet, det3Vec, hsub 0, hsub 1, hsub 2]; ring
        rw [hd, mul_div_cancel_right₀ c3 hD_ne]
      exact ⟨by linarith [hSum1 x], hb1, hb2, hb3⟩
    have hCellIff : ∀ x : R3,
        x ∈ polyCellSet (tetCell T) ↔ ∀ j : Fin 4, 0 ≤ cut2cwTetBary T x j := by
      intro x
      simp only [polyCellSet, tetCell, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, inner_neg_left]
      constructor
      · rintro ⟨h1, h2, h3, h0⟩ j
        have h1' : 0 ≤ tetDet (T.1, x, T.2.2.1, T.2.2.2) := by rw [← hInner1 x, inner_sub_right]; linarith
        have h2' : 0 ≤ tetDet (T.1, T.2.1, x, T.2.2.2) := by rw [← hInner2 x, inner_sub_right]; linarith
        have h3' : 0 ≤ tetDet (T.1, T.2.1, T.2.2.1, x) := by rw [← hInner3 x, inner_sub_right]; linarith
        have h0' : 0 ≤ tetDet (x, T.2.1, T.2.2.1, T.2.2.2) := by rw [hDet0 x, inner_sub_right]; linarith
        fin_cases j <;>
        · simp only [cut2cwTetBary, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          exact div_nonneg (by assumption) (le_of_lt hD)
      · intro hj
        have hb0 : 0 ≤ cut2cwTetBary T x 0 := hj 0
        have hb1 : 0 ≤ cut2cwTetBary T x 1 := hj 1
        have hb2 : 0 ≤ cut2cwTetBary T x 2 := hj 2
        have hb3 : 0 ≤ cut2cwTetBary T x 3 := hj 3
        simp only [cut2cwTetBary, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hb0 hb1 hb2 hb3
        have hd1 : 0 ≤ inner ℝ (tetNormal1 T) (x - T.1) := by
          rw [hInner1 x]; have hm := mul_nonneg hb1 (le_of_lt hD); rwa [div_mul_cancel₀ _ hD_ne] at hm
        have hd2 : 0 ≤ inner ℝ (tetNormal2 T) (x - T.1) := by
          rw [hInner2 x]; have hm := mul_nonneg hb2 (le_of_lt hD); rwa [div_mul_cancel₀ _ hD_ne] at hm
        have hd3 : 0 ≤ inner ℝ (tetNormal3 T) (x - T.1) := by
          rw [hInner3 x]; have hm := mul_nonneg hb3 (le_of_lt hD); rwa [div_mul_cancel₀ _ hD_ne] at hm
        have hd0 : 0 ≤ tetDet T - inner ℝ (tetNormal0 T) (x - T.1) := by
          rw [← hDet0 x]; have hm := mul_nonneg hb0 (le_of_lt hD); rwa [div_mul_cancel₀ _ hD_ne] at hm
        rw [inner_sub_right] at hd1 hd2 hd3 hd0
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hHullEq : polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) := by
      ext x
      rw [hCellIff x, hConv4 T.1 T.2.1 T.2.2.1 T.2.2.2 x]
      constructor
      · intro hj
        exact ⟨cut2cwTetBary T x 0, cut2cwTetBary T x 1, cut2cwTetBary T x 2, cut2cwTetBary T x 3,
          hj 0, hj 1, hj 2, hj 3, hSum1 x, hRecon x⟩
      · rintro ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hsum, hx⟩ j
        obtain ⟨e₀, e₁, e₂, e₃⟩ := hUniq x w₀ w₁ w₂ w₃ hsum hx
        fin_cases j <;> simp [e₀, e₁, e₂, e₃, hw₀, hw₁, hw₂, hw₃]
    refine ⟨hHullEq, fun x => ⟨hCellIff x, hRecon x⟩, ?_⟩
    intro x hxInt
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hxInt
    let ctr : R3 := (1 / 4 : ℝ) • T.1 + (1 / 4 : ℝ) • T.2.1 + (1 / 4 : ℝ) • T.2.2.1 + (1 / 4 : ℝ) • T.2.2.2
    have hpos_denom : 0 < 2 * (‖x - ctr‖ + 1) := by linarith [norm_nonneg (x - ctr)]
    let η : ℝ := ε / (2 * (‖x - ctr‖ + 1))
    have hη : 0 < η := div_pos hε hpos_denom
    let y : R3 := (1 + η) • x - η • ctr
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hyx : y - x = η • (x - ctr) := by
        refine hR3Ext ?_ ?_ ?_ <;> (simp only [y, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      rw [hyx, norm_smul, Real.norm_of_nonneg (le_of_lt hη)]
      have hlt : η * ‖x - ctr‖ < η * (2 * (‖x - ctr‖ + 1)) := by nlinarith [norm_nonneg (x - ctr)]
      have heq : η * (2 * (‖x - ctr‖ + 1)) = ε := div_mul_cancel₀ ε (ne_of_gt hpos_denom)
      linarith
    have hy_cell : y ∈ polyCellSet (tetCell T) := interior_subset (hBall hy_ball)
    have hy_nonneg := (hCellIff y).mp hy_cell
    let b₀ := cut2cwTetBary T x 0
    let b₁ := cut2cwTetBary T x 1
    let b₂ := cut2cwTetBary T x 2
    let b₃ := cut2cwTetBary T x 3
    have hy_comb : y = ((1 + η) * b₀ - η / 4) • T.1 + ((1 + η) * b₁ - η / 4) • T.2.1 +
        ((1 + η) * b₂ - η / 4) • T.2.2.1 + ((1 + η) * b₃ - η / 4) • T.2.2.2 := by
      refine hR3Ext ?_ ?_ ?_ <;>
      · dsimp only [y, ctr, b₀, b₁, b₂, b₃]
        conv_lhs => rw [hRecon x]
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hy_sum : ((1 + η) * b₀ - η / 4) + ((1 + η) * b₁ - η / 4) +
        ((1 + η) * b₂ - η / 4) + ((1 + η) * b₃ - η / 4) = 1 := by
      have hs : b₀ + b₁ + b₂ + b₃ = 1 := hSum1 x
      nlinarith
    obtain ⟨ey₀, ey₁, ey₂, ey₃⟩ := hUniq y _ _ _ _ hy_sum hy_comb
    have h0_pos : 0 < b₀ := by have := hy_nonneg 0; rw [ey₀] at this; nlinarith
    have h1_pos : 0 < b₁ := by have := hy_nonneg 1; rw [ey₁] at this; nlinarith
    have h2_pos : 0 < b₂ := by have := hy_nonneg 2; rw [ey₂] at this; nlinarith
    have h3_pos : 0 < b₃ := by have := hy_nonneg 3; rw [ey₃] at this; nlinarith
    exact ⟨b₀, b₁, b₂, b₃, h0_pos, h1_pos, h2_pos, h3_pos, hSum1 x, hRecon x⟩

  intro hus3 hlen hQ_ne_p0 hQ_nodup hp0_Icc hp0_int hSlant hSecDet hPrimInter
    hChainLens hLidDet hLidDisj hLidCover wallRecs cupTets Cyl_u

  have hGlue : ∃ (S_R S_L : Fin us.length → ℕ),
      (∀ i : Fin us.length, (isInt = true ∨ 0 < i.val) → 1 ≤ S_R i) ∧
      (∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) → 1 ≤ S_L i) ∧
      cut2cwCupTets p₀ lidTris2D
        (cut2cwWallRecords h' c₁ δ C'₂ v_u p₀ vMap us Q mBotZOf
          tChainInt wChainInt tChainBdry wChainBdry isInt) =
      let k := us.length
      let O₀ := cut2cMkColPt 0 p₀
      let wallR_tets : Fin k → List Tet3 := fun i =>
        if isInt = true ∨ 0 < i.val then
          let prev := (i.val + k - 1) % k
          let v := us[i.val]'i.isLt
          let B := Q.getD i.val p₀
          let m₀_2d := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
          let m₁_2d : ℝ × ℝ := (m₀_2d.1, mBotZOf v)
          let M₀ := cut2cMkColPt 0 m₀_2d
          let A := Q.getD prev p₀
          let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
          (O₀, M₀, cut2cMkColPt 0 c_R, cut2cMkColPt 1 c_R) ::
          (List.finRange (S_R i)).map (fun r =>
            let s₀ : ℝ := (r.val : ℝ) / (S_R i : ℝ)
            let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S_R i : ℝ)
            let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁_2d + s₀ • c_R)
            let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁_2d + s₁ • c_R)
            (O₀, M₀, Q₁, Q₀))
        else []
      let wallL_tets : Fin k → List Tet3 := fun i =>
        if isInt = true ∨ i.val + 1 < k then
          let next := (i.val + 1) % k
          let v := us[i.val]'i.isLt
          let B := Q.getD i.val p₀
          let m₀_2d := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
          let m₁_2d : ℝ × ℝ := (m₀_2d.1, mBotZOf v)
          let M₀ := cut2cMkColPt 0 m₀_2d
          let C := Q.getD next p₀
          let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
          (O₀, M₀, cut2cMkColPt 1 c_L, cut2cMkColPt 0 c_L) ::
          (List.finRange (S_L i)).map (fun r =>
            let s₀ : ℝ := (r.val : ℝ) / (S_L i : ℝ)
            let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S_L i : ℝ)
            let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁_2d + s₀ • c_L)
            let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁_2d + s₁ • c_L)
            (O₀, M₀, Q₀, Q₁))
        else []
      lidTris2D.map (fun d =>
        (O₀, cut2cMkColPt 1 d.1, cut2cMkColPt 1 d.2.2, cut2cMkColPt 1 d.2.1)) ++
      (List.finRange k).flatMap (fun i => wallR_tets i ++ wallL_tets i) := by
    clear wallRecs cupTets Cyl_u
    have hFlatLen2 : ∀ {α β : Type} (xs : List α) (f : α → List β),
        (∀ x ∈ xs, (f x).length = 2) → (xs.flatMap f).length = 2 * xs.length := by
      intro α β xs f h
      induction xs with
      | nil => rfl
      | cons a rest ih =>
        rw [List.flatMap_cons, List.length_append, h a (List.mem_cons_self ..),
          ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), List.length_cons]
        omega
    have hBdryLen : ∀ (v_v : Fin n) (tC : List (Fin n × Fin n × Fin n × Fin n)) (wC : List (Fin n)),
        (cut2cBdryEdgeRimSimps v_u v_v tC wC).length = 2 * wC.length := by
      intro v_v tC wC
      unfold cut2cBdryEdgeRimSimps
      rw [hFlatLen2 _ _ (fun _ _ => rfl), List.length_finRange]
    have hIntLen : ∀ (v_v : Fin n) (tC : List (Fin n × Fin n × Fin n × Fin n)) (wC : List (Fin n)),
        wC.length + 1 = tC.length →
        (cut2cIntEdgeRimSimps v_u v_v tC wC).length = 2 * wC.length + 1 := by
      intro v_v tC wC htw
      unfold cut2cIntEdgeRimSimps
      have ht_ne : tC ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [List.length_append, hFlatLen2 _ _ (fun _ _ => rfl), List.length_finRange,
        List.getLast?_eq_some_getLast ht_ne]
      rfl
    let S_R : Fin us.length → ℕ := fun i =>
      let v := us[i.val]'i.isLt
      let rim_R :=
        if isInt = false ∧ i.val = us.length - 1 then
          cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
        else
          ((cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).take
            ((wChainInt v).length + 1)).reverse
      rim_R.length - 1
    let S_L : Fin us.length → ℕ := fun i =>
      let v := us[i.val]'i.isLt
      let rim_L :=
        if isInt = false ∧ i.val = 0 then
          cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
        else
          (cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).drop
            (wChainInt v).length
      rim_L.length - 1
    refine ⟨S_R, S_L, ?_, ?_, ?_⟩
    · intro i hi
      dsimp only [S_R]
      by_cases hcond : isInt = false ∧ i.val = us.length - 1
      · rw [if_pos hcond, hBdryLen]
        have hL : us.length - 1 < us.length := by omega
        have h1 := ((hChainLens.2 hcond.1).2.2 hL).1
        rw [hGetEqNat us i.isLt hL hcond.2]; omega
      · rw [if_neg hcond, List.length_reverse, List.length_take]
        cases his : isInt
        · have hi_pos : 0 < i.val := hi.resolve_left (by rw [his]; decide)
          obtain ⟨hw1, htw⟩ := (hChainLens.2 his).1 i (by omega) (fun h => hcond ⟨his, h⟩)
          rw [hIntLen _ _ _ htw]; omega
        · obtain ⟨hw1, htw⟩ := hChainLens.1 his (us[i.val]'i.isLt) (List.getElem_mem _)
          rw [hIntLen _ _ _ htw]; omega
    · intro i hi
      dsimp only [S_L]
      by_cases hcond : isInt = false ∧ i.val = 0
      · rw [if_pos hcond, hBdryLen]
        have h0 : 0 < us.length := by omega
        have h1 := ((hChainLens.2 hcond.1).2.1 h0).1
        rw [hGetEqNat us i.isLt h0 hcond.2]; omega
      · rw [if_neg hcond, List.length_drop]
        cases his : isInt
        · have hi_lt : i.val + 1 < us.length := hi.resolve_left (by rw [his]; decide)
          obtain ⟨hw1, htw⟩ := (hChainLens.2 his).1 i (fun h => hcond ⟨his, h⟩) (by omega)
          rw [hIntLen _ _ _ htw]; omega
        · obtain ⟨hw1, htw⟩ := hChainLens.1 his (us[i.val]'i.isLt) (List.getElem_mem _)
          rw [hIntLen _ _ _ htw]; omega
    · unfold cut2cwCupTets cut2cwWallRecords
      dsimp only [S_R, S_L]
      congr 1
      rw [List.map_flatMap]
      congr 1; funext i
      rw [List.map_append]
      congr 1
      · split_ifs <;> simp only [List.map_cons, List.map_map, Function.comp_def, List.map_nil]
      · split_ifs <;> simp only [List.map_cons, List.map_map, Function.comp_def, List.map_nil]

  obtain ⟨S_R, S_L, hSR_pos, hSL_pos, hCupEq⟩ := hGlue
  have hPrevSpec : ∀ (i : Fin us.length), (isInt = true ∨ 0 < i.val) →
      let prev := (i.val + us.length - 1) % us.length
      prev < us.length ∧ (prev + 1) % us.length = i.val ∧ (isInt = true ∨ prev + 1 < us.length) := by
    clear wallRecs cupTets Cyl_u hChainLens
    intro i hi
    dsimp only
    have hp_lt : (i.val + us.length - 1) % us.length < us.length := Nat.mod_lt _ (by omega)
    by_cases hi0 : i.val = 0
    · have hInt : isInt = true := hi.resolve_right (by omega)
      have hp_eq : (i.val + us.length - 1) % us.length = us.length - 1 := by
        rw [hi0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨hp_lt, ?_, Or.inl hInt⟩
      rw [hp_eq, Nat.sub_add_cancel (by omega), Nat.mod_self, hi0]
    · have hp_eq : (i.val + us.length - 1) % us.length = i.val - 1 := by
        have h1 : i.val + us.length - 1 = (i.val - 1) + us.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨hp_lt, ?_, Or.inr (by omega)⟩
      rw [hp_eq, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.isLt]
  have hQ_getD : ∀ (idx : ℕ) (hidx : idx < us.length),
      Q.getD idx p₀ = Q[idx]'(Nat.lt_of_lt_of_eq hidx hlen.symm) :=
    fun idx hidx => List.getD_eq_getElem Q p₀ (Nat.lt_of_lt_of_eq hidx hlen.symm)
  let k := us.length
  let O₀ := cut2cMkColPt 0 p₀
  let openTet : Tet3 → Set R3 := fun T =>
    {x : R3 | ∃ b₀ b₁ b₂ b₃ : ℝ, 0 < b₀ ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧
      b₀ + b₁ + b₂ + b₃ = 1 ∧
      x = b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2}
  let wallR_tets : Fin k → List Tet3 := fun i =>
    if isInt = true ∨ 0 < i.val then
      let prev := (i.val + k - 1) % k
      let v := us[i.val]'i.isLt
      let B := Q.getD i.val p₀
      let m₀_2d := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
      let m₁_2d : ℝ × ℝ := (m₀_2d.1, mBotZOf v)
      let M₀ := cut2cMkColPt 0 m₀_2d
      let A := Q.getD prev p₀
      let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      (O₀, M₀, cut2cMkColPt 0 c_R, cut2cMkColPt 1 c_R) ::
      (List.finRange (S_R i)).map (fun r =>
        let s₀ : ℝ := (r.val : ℝ) / (S_R i : ℝ)
        let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S_R i : ℝ)
        let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁_2d + s₀ • c_R)
        let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁_2d + s₁ • c_R)
        (O₀, M₀, Q₁, Q₀))
    else []
  let wallL_tets : Fin k → List Tet3 := fun i =>
    if isInt = true ∨ i.val + 1 < k then
      let next := (i.val + 1) % k
      let v := us[i.val]'i.isLt
      let B := Q.getD i.val p₀
      let m₀_2d := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
      let m₁_2d : ℝ × ℝ := (m₀_2d.1, mBotZOf v)
      let M₀ := cut2cMkColPt 0 m₀_2d
      let C := Q.getD next p₀
      let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      (O₀, M₀, cut2cMkColPt 1 c_L, cut2cMkColPt 0 c_L) ::
      (List.finRange (S_L i)).map (fun r =>
        let s₀ : ℝ := (r.val : ℝ) / (S_L i : ℝ)
        let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S_L i : ℝ)
        let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁_2d + s₀ • c_L)
        let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁_2d + s₁ • c_L)
        (O₀, M₀, Q₀, Q₁))
    else []
  let lidConeTets := lidTris2D.map (fun d =>
    (O₀, cut2cMkColPt 1 d.1, cut2cMkColPt 1 d.2.2, cut2cMkColPt 1 d.2.1))
  let cupTets' := lidConeTets ++ (List.finRange k).flatMap (fun i => wallR_tets i ++ wallL_tets i)
  have hCupEq' : cupTets = cupTets' := hCupEq

  have hBlocks23 :
      (∀ T ∈ cupTets', 0 < tetDet T) ∧
      ({x : R3 | ∃ T ∈ cupTets', x ∈ convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3)} =
        cut2cSlantedCupModelSet p₀ us Q mBotZOf isInt) ∧
      (∀ x ∈ cut2cSlantedCupModelSet p₀ us Q mBotZOf isInt,
        x 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 ∧
        |x 2 - p₀.2| < 2 / 9 ∧ (isInt = true → |x 0| < 1 / 8)) := by
    clear wallRecs cupTets Cyl_u hCupEq hCupEq' hChainLens hQ_ne_p0 hQ_nodup hPrimInter hLidDisj
      openTet hTet hPairwiseFlatMap
    have hk_pos : 0 < k := by dsimp [k]; omega
    have hNextSpec : ∀ (sec : Fin k), (isInt = true ∨ sec.val + 1 < k) →
        let next := (sec.val + 1) % k
        next < k ∧ ((next + k - 1) % k = sec.val) ∧ (isInt = true ∨ 0 < next) := by
      intro sec hsec
      dsimp only
      have hn_lt : (sec.val + 1) % k < k := Nat.mod_lt _ hk_pos
      by_cases hlt : sec.val + 1 < k
      · have hn_eq : (sec.val + 1) % k = sec.val + 1 := Nat.mod_eq_of_lt hlt
        refine ⟨hn_lt, ?_, Or.inr (by omega)⟩
        rw [hn_eq]
        have h1 : sec.val + 1 + k - 1 = sec.val + k := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt sec.isLt]
      · have hInt : isInt = true := hsec.resolve_right hlt
        have hsec_eq : sec.val + 1 = k := by have := sec.isLt; omega
        have hn_eq : (sec.val + 1) % k = 0 := by rw [hsec_eq, Nat.mod_self]
        refine ⟨hn_lt, ?_, Or.inl hInt⟩
        rw [hn_eq, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
    have hDetAll : ∀ T ∈ cupTets', 0 < tetDet T := by
      intro T hT
      rcases List.mem_append.mp hT with hLid | hWall
      · rcases List.mem_map.mp hLid with ⟨d, hd_mem, rfl⟩
        have hd_pos : 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1) := hLidDet d hd_mem
        have hEq : tetDet (O₀, cut2cMkColPt 1 d.1, cut2cMkColPt 1 d.2.2, cut2cMkColPt 1 d.2.1) =
            det2D (d.2.1 - d.1) (d.2.2 - d.1) := by
          dsimp only [O₀]
          rw [hTetDetCol]
          simp only [det2D, Prod.fst_sub, Prod.snd_sub]
          ring
        linarith
      · rcases List.mem_flatMap.mp hWall with ⟨i, _, hiWall⟩
        let B_i := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
        obtain ⟨_, _, δ_B, _, hSlant_i⟩ := hSlant i
        have hB_getD : Q.getD i.val p₀ = B_i := hQ_getD i.val i.isLt
        have hm1_eq : (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • (Q.getD i.val p₀)).1,
            mBotZOf (us[i.val]'i.isLt)) = (1 / 2 - δ_B) • p₀ + (1 / 2 + δ_B) • B_i := by
          rw [hB_getD, ← hSlant_i]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        rcases List.mem_append.mp hiWall with hR | hL
        · dsimp only [wallR_tets] at hR
          split_ifs at hR with hi_valid
          · obtain ⟨hprev_lt, hprev_next, hprev_valid⟩ := hPrevSpec i hi_valid
            let prev_fin : Fin us.length := ⟨(i.val + k - 1) % k, hprev_lt⟩
            let A_i := Q[prev_fin.val]'(Nat.lt_of_lt_of_eq prev_fin.isLt hlen.symm)
            have hA_getD : Q.getD ((i.val + k - 1) % k) p₀ = A_i := hQ_getD prev_fin.val hprev_lt
            have hSecPos : 0 < det2D (A_i - p₀) (B_i - p₀) := by
              have hd := hSecDet prev_fin hprev_valid
              dsimp only at hd
              rwa [hGetEqNat Q _ _ hprev_next] at hd
            rcases List.mem_cons.mp hR with rfl | hRimR
            · have hEq : tetDet (O₀,
                  cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q.getD i.val p₀),
                  cut2cMkColPt 0 ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q.getD ((i.val + k - 1) % k) p₀ +
                    (1 / 3 : ℝ) • Q.getD i.val p₀),
                  cut2cMkColPt 1 ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q.getD ((i.val + k - 1) % k) p₀ +
                    (1 / 3 : ℝ) • Q.getD i.val p₀)) =
                  (1 / 6 : ℝ) * det2D (A_i - p₀) (B_i - p₀) := by
                dsimp only [O₀]
                rw [hB_getD, hA_getD, hTetDetCol]
                simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                  Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
                ring
              linarith
            · rcases List.mem_map.mp hRimR with ⟨r, _, rfl⟩
              have hS_pos : 0 < (S_R i : ℝ) := Nat.cast_pos.mpr (hSR_pos i hi_valid)
              let s₀ : ℝ := (r.val : ℝ) / (S_R i : ℝ)
              let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S_R i : ℝ)
              have hs_diff : 0 < s₁ - s₀ := by
                dsimp only [s₀, s₁]
                rw [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
                exact div_pos one_pos hS_pos
              have hEq : tetDet (O₀,
                  cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q.getD i.val p₀),
                  cut2cMkColPt 1 ((1 - s₁) • (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q.getD i.val p₀).1,
                    mBotZOf (us[i.val]'i.isLt)) + s₁ • ((1 / 3 : ℝ) • p₀ +
                    (1 / 3 : ℝ) • Q.getD ((i.val + k - 1) % k) p₀ + (1 / 3 : ℝ) • Q.getD i.val p₀)),
                  cut2cMkColPt 1 ((1 - s₀) • (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q.getD i.val p₀).1,
                    mBotZOf (us[i.val]'i.isLt)) + s₀ • ((1 / 3 : ℝ) • p₀ +
                    (1 / 3 : ℝ) • Q.getD ((i.val + k - 1) % k) p₀ + (1 / 3 : ℝ) • Q.getD i.val p₀))) =
                  ((s₁ - s₀) / 6) * det2D (A_i - p₀) (B_i - p₀) := by
                dsimp only [O₀]
                rw [hm1_eq, hB_getD, hA_getD, hTetDetCol]
                simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                  Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
                ring
              rw [hEq]; positivity
          · exact False.elim (List.not_mem_nil hR)
        · dsimp only [wallL_tets] at hL
          split_ifs at hL with hi_valid
          · let C_i := Q[(i.val + 1) % k]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm)
            have hC_getD : Q.getD ((i.val + 1) % k) p₀ = C_i := hQ_getD ((i.val + 1) % k) (Nat.mod_lt _ hk_pos)
            have hSecPos : 0 < det2D (B_i - p₀) (C_i - p₀) := hSecDet i hi_valid
            rcases List.mem_cons.mp hL with rfl | hRimL
            · have hEq : tetDet (O₀,
                  cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q.getD i.val p₀),
                  cut2cMkColPt 1 ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q.getD i.val p₀ +
                    (1 / 3 : ℝ) • Q.getD ((i.val + 1) % k) p₀),
                  cut2cMkColPt 0 ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q.getD i.val p₀ +
                    (1 / 3 : ℝ) • Q.getD ((i.val + 1) % k) p₀)) =
                  (1 / 6 : ℝ) * det2D (B_i - p₀) (C_i - p₀) := by
                dsimp only [O₀]
                rw [hB_getD, hC_getD, hTetDetCol]
                simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                  Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
                ring
              linarith
            · rcases List.mem_map.mp hRimL with ⟨r, _, rfl⟩
              have hS_pos : 0 < (S_L i : ℝ) := Nat.cast_pos.mpr (hSL_pos i hi_valid)
              let s₀ : ℝ := (r.val : ℝ) / (S_L i : ℝ)
              let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S_L i : ℝ)
              have hs_diff : 0 < s₁ - s₀ := by
                dsimp only [s₀, s₁]
                rw [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
                exact div_pos one_pos hS_pos
              have hEq : tetDet (O₀,
                  cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q.getD i.val p₀),
                  cut2cMkColPt 1 ((1 - s₀) • (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q.getD i.val p₀).1,
                    mBotZOf (us[i.val]'i.isLt)) + s₀ • ((1 / 3 : ℝ) • p₀ +
                    (1 / 3 : ℝ) • Q.getD i.val p₀ + (1 / 3 : ℝ) • Q.getD ((i.val + 1) % k) p₀)),
                  cut2cMkColPt 1 ((1 - s₁) • (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q.getD i.val p₀).1,
                    mBotZOf (us[i.val]'i.isLt)) + s₁ • ((1 / 3 : ℝ) • p₀ +
                    (1 / 3 : ℝ) • Q.getD i.val p₀ + (1 / 3 : ℝ) • Q.getD ((i.val + 1) % k) p₀))) =
                  ((s₁ - s₀) / 6) * det2D (B_i - p₀) (C_i - p₀) := by
                dsimp only [O₀]
                rw [hm1_eq, hB_getD, hC_getD, hTetDetCol]
                simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                  Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
                ring
              rw [hEq]; positivity
          · exact False.elim (List.not_mem_nil hL)
    have hConeId : ∀ (L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))), L ≠ [] →
        let D : Set (ℝ × ℝ) := {q | ∃ t ∈ L, q ∈ triHull2D t}
        {x : R3 | ∃ t ∈ L,
          x ∈ convexHull ℝ ({O₀, cut2cMkColPt 1 t.1, cut2cMkColPt 1 t.2.2, cut2cMkColPt 1 t.2.1} : Set R3)} =
          cut2cwLidConeSet p₀ D := by
      intro L hL_ne D
      ext x
      constructor
      · rintro ⟨t, htL, hxHull⟩
        obtain ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hsum, hx_eq⟩ := (hConv4 _ _ _ _ x).mp hxHull
        have hx1 : x 1 = w₁ + w₂ + w₃ := by
          rw [hx_eq]; dsimp only [O₀]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCol1]; ring
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        by_cases h0 : x 1 = 0
        · left
          refine ⟨h0, ?_⟩
          have hw10 : w₁ = 0 := by linarith
          have hw20 : w₂ = 0 := by linarith
          have hw30 : w₃ = 0 := by linarith
          have hw01 : w₀ = 1 := by linarith
          rw [hx_eq, hw01, hw10, hw20, hw30]; dsimp only [O₀]
          simp only [one_smul, zero_smul, add_zero, hProjCol]
        · right
          have hx1_pos : 0 < x 1 := lt_of_le_of_ne (by linarith) (Ne.symm h0)
          have hx1_ne : x 1 ≠ 0 := ne_of_gt hx1_pos
          refine ⟨hx1_pos, t, htL, ?_⟩
          rw [triHull2D, hConv3]
          refine ⟨w₁ / x 1, w₃ / x 1, w₂ / x 1,
            div_nonneg hw₁ (le_of_lt hx1_pos),
            div_nonneg hw₃ (le_of_lt hx1_pos),
            div_nonneg hw₂ (le_of_lt hx1_pos),
            by field_simp [hx1_ne]; rw [hx1]; ring, ?_⟩
          have hw0_eq : w₀ = 1 - x 1 := by linarith
          have hproj_x : cut2cProj02 x = w₀ • p₀ + w₁ • t.1 + w₂ • t.2.2 + w₃ • t.2.1 := by
            rw [hx_eq]; dsimp only [O₀]
            simp only [hProjAdd, hProjSmul, hProjCol]
          rw [hproj_x, hw0_eq]
          ext <;>
          · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
            field_simp [hx1_ne]; ring
      · rintro ⟨⟨hx1_0, hx1_1⟩, hcases⟩
        rcases hcases with ⟨hx1_eq, hproj⟩ | ⟨hx1_pos, t, htL, hq_tri⟩
        · obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ ∈ L := List.exists_mem_of_ne_nil L hL_ne
          refine ⟨t₀, ht₀, ?_⟩
          have hxO : x = O₀ := hR3Ext (congrArg Prod.fst hproj) hx1_eq (congrArg Prod.snd hproj)
          rw [hxO]
          exact subset_convexHull ℝ _ (Set.mem_insert _ _)
        · refine ⟨t, htL, ?_⟩
          obtain ⟨α₁, α₃, α₂, hα₁, hα₃, hα₂, hα_sum, hq_eq⟩ := (hConv3 _ _ _ _).mp hq_tri
          rw [hConv4]
          refine ⟨1 - x 1, x 1 * α₁, x 1 * α₂, x 1 * α₃,
            by linarith, by positivity, by positivity, by positivity,
            by nlinarith, ?_⟩
          have hx1_ne : x 1 ≠ 0 := ne_of_gt hx1_pos
          have hq_fst := congrArg Prod.fst hq_eq
          have hq_snd := congrArg Prod.snd hq_eq
          simp only [cut2cProj02, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hq_fst hq_snd
          dsimp only [O₀]
          refine hR3Ext ?_ ?_ ?_
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCol0]
            have hmul : x 1 * (p₀.1 + (x 1)⁻¹ * (x 0 - p₀.1)) =
                x 1 * (α₁ * t.1.1 + α₃ * t.2.1.1 + α₂ * t.2.2.1) := congrArg (x 1 * ·) hq_fst
            have hlhs : x 1 * (p₀.1 + (x 1)⁻¹ * (x 0 - p₀.1)) = (x 1 - 1) * p₀.1 + x 0 := by
              field_simp [hx1_ne]; ring
            linarith
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCol1]; nlinarith
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCol2]
            have hmul : x 1 * (p₀.2 + (x 1)⁻¹ * (x 2 - p₀.2)) =
                x 1 * (α₁ * t.1.2 + α₃ * t.2.1.2 + α₂ * t.2.2.2) := congrArg (x 1 * ·) hq_snd
            have hlhs : x 1 * (p₀.2 + (x 1)⁻¹ * (x 2 - p₀.2)) = (x 1 - 1) * p₀.2 + x 2 := by
              field_simp [hx1_ne]; ring
            linarith
    have hRimSubdiv : ∀ (M₀ : R3) (m₁_2d c_2d : ℝ × ℝ) (S : ℕ), 1 ≤ S →
        let M₁ := cut2cMkColPt 1 m₁_2d
        let C₁ := cut2cMkColPt 1 c_2d
        (∀ x : R3,
          (∃ r ∈ List.finRange S,
            let s₀ : ℝ := (r.val : ℝ) / (S : ℝ)
            let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S : ℝ)
            let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁_2d + s₀ • c_2d)
            let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁_2d + s₁ • c_2d)
            x ∈ convexHull ℝ ({O₀, M₀, Q₀, Q₁} : Set R3)) ↔
          x ∈ convexHull ℝ ({O₀, M₀, C₁, M₁} : Set R3)) := by
      intro M₀ m₁_2d c_2d S hS1 M₁ C₁ x
      have hS_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr hS1
      have hS_ne : (S : ℝ) ≠ 0 := ne_of_gt hS_pos
      have hPtEq : ∀ s : ℝ, cut2cMkColPt 1 ((1 - s) • m₁_2d + s • c_2d) = (1 - s) • M₁ + s • C₁ := by
        intro s
        refine hR3Ext ?_ ?_ ?_ <;>
        · dsimp only [M₁, C₁]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCol0, hCol1, hCol2,
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
          try ring
      constructor
      · rintro ⟨r, _, hx⟩
        let s₀ : ℝ := (r.val : ℝ) / (S : ℝ)
        let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S : ℝ)
        have hs0_0 : 0 ≤ s₀ := by positivity
        have hs0_1 : s₀ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast le_of_lt r.isLt) (le_of_lt hS_pos)
        have hs1_0 : 0 ≤ s₁ := by positivity
        have hs1_1 : s₁ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast r.isLt) (le_of_lt hS_pos)
        refine convexHull_min ?_ (convex_convexHull ℝ _) hx
        intro z hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
        · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · rw [hPtEq s₀, hConv4]
          exact ⟨0, 0, s₀, 1 - s₀, le_rfl, le_rfl, hs0_0, by linarith, by ring,
            by simp only [zero_smul, zero_add]; abel⟩
        · rw [hPtEq s₁, hConv4]
          exact ⟨0, 0, s₁, 1 - s₁, le_rfl, le_rfl, hs1_0, by linarith, by ring,
            by simp only [zero_smul, zero_add]; abel⟩
      · intro hx
        obtain ⟨w₀, w₁, w_C, w_M, hw₀, hw₁, hw_C, hw_M, hsum, hx_eq⟩ := (hConv4 _ _ _ _ x).mp hx
        let τ : ℝ := w_M + w_C
        by_cases hτ : τ = 0
        · have hwM0 : w_M = 0 := by linarith
          have hwC0 : w_C = 0 := by linarith
          let r₀ : Fin S := ⟨0, hS1⟩
          refine ⟨r₀, List.mem_finRange r₀, ?_⟩
          rw [hConv4]
          refine ⟨w₀, w₁, 0, 0, hw₀, hw₁, le_rfl, le_rfl, by linarith, ?_⟩
          rw [hx_eq, hwM0, hwC0]
          simp only [zero_smul, add_zero]
        · have hτ_pos : 0 < τ := lt_of_le_of_ne (by linarith) (Ne.symm hτ)
          have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
          let u : ℝ := w_C / τ
          have hu0 : 0 ≤ u := div_nonneg hw_C (le_of_lt hτ_pos)
          have hu1 : u ≤ 1 := div_le_one_of_le₀ (by linarith) (le_of_lt hτ_pos)
          have hSu0 : 0 ≤ (S : ℝ) * u := mul_nonneg (le_of_lt hS_pos) hu0
          have hSuS : (S : ℝ) * u ≤ (S : ℝ) := by nlinarith
          let k_nat : ℕ := min (S - 1) (Int.floor ((S : ℝ) * u)).toNat
          have hk_lt : k_nat < S := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
          let r : Fin S := ⟨k_nat, hk_lt⟩
          have hfl_nonneg : 0 ≤ Int.floor ((S : ℝ) * u) := Int.floor_nonneg.mpr hSu0
          have htoNat : ((Int.floor ((S : ℝ) * u)).toNat : ℝ) = (Int.floor ((S : ℝ) * u) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
          have hr_bounds : (r.val : ℝ) ≤ (S : ℝ) * u ∧ (S : ℝ) * u ≤ (r.val : ℝ) + 1 := by
            dsimp only [r, k_nat]
            by_cases hmin : S - 1 ≤ (Int.floor ((S : ℝ) * u)).toNat
            · rw [Nat.min_eq_left hmin]
              have hSm1 : ((S - 1 : ℕ) : ℝ) = (S : ℝ) - 1 := by rw [Nat.cast_sub hS1, Nat.cast_one]
              have hle_fl : (S : ℝ) - 1 ≤ (Int.floor ((S : ℝ) * u) : ℝ) := by
                rw [← hSm1, ← htoNat]; exact_mod_cast hmin
              rw [hSm1]
              exact ⟨le_trans hle_fl (Int.floor_le _), by linarith⟩
            · rw [Nat.min_eq_right (le_of_not_ge hmin), htoNat]
              exact ⟨Int.floor_le _, le_of_lt (Int.lt_floor_add_one _)⟩
          let α : ℝ := (S : ℝ) * u - (r.val : ℝ)
          have hα0 : 0 ≤ α := by linarith [hr_bounds.1]
          have hα1 : α ≤ 1 := by linarith [hr_bounds.2]
          refine ⟨r, List.mem_finRange r, ?_⟩
          rw [hConv4]
          refine ⟨w₀, w₁, τ * (1 - α), τ * α, hw₀, hw₁, by positivity, by positivity,
            by linarith, ?_⟩
          rw [hPtEq ((r.val : ℝ) / (S : ℝ)), hPtEq (((r.val + 1 : ℕ) : ℝ) / (S : ℝ)), hx_eq]
          have hwC_eq : τ * u = w_C := mul_div_cancel₀ w_C hτ_ne
          have hwM_eq : τ * (1 - u) = w_M := by dsimp only [τ] at hwC_eq ⊢; linarith
          have hα_id : (1 - α) * ((r.val : ℝ) / (S : ℝ)) + α * (((r.val + 1 : ℕ) : ℝ) / (S : ℝ)) = u := by
            dsimp only [α]; rw [Nat.cast_add, Nat.cast_one]; field_simp [hS_ne]; ring
          refine hR3Ext ?_ ?_ ?_ <;>
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            calc w₀ * O₀ _ + w₁ * M₀ _ + w_C * C₁ _ + w_M * M₁ _
                = w₀ * O₀ _ + w₁ * M₀ _ + τ * (u * C₁ _ + (1 - u) * M₁ _) := by
                  rw [← hwC_eq, ← hwM_eq]; ring
              _ = w₀ * O₀ _ + w₁ * M₀ _ + τ * (((1 - α) * ((r.val : ℝ) / (S : ℝ)) +
                    α * (((r.val + 1 : ℕ) : ℝ) / (S : ℝ))) * C₁ _ +
                  (1 - ((1 - α) * ((r.val : ℝ) / (S : ℝ)) +
                    α * (((r.val + 1 : ℕ) : ℝ) / (S : ℝ)))) * M₁ _) := by rw [hα_id]
              _ = _ := by ring
    have hSecList_ne : cut2cwLidSectorsP0 p₀ us Q mBotZOf isInt ≠ [] := by
      intro hEmpty
      let i0 : Fin k := ⟨0, hk_pos⟩
      have hi0_val : isInt = true ∨ i0.val + 1 < k := Or.inr (by dsimp [i0, k]; omega)
      have hmem : (p₀, (((p₀.1 + (Q.getD 0 p₀).1) / 2), mBotZOf (us[0]'hk_pos)),
          (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q.getD 0 p₀ + (1 / 3 : ℝ) • Q.getD (1 % k) p₀) ∈
          cut2cwLidSectorsP0 p₀ us Q mBotZOf isInt := by
        unfold cut2cwLidSectorsP0
        rw [List.mem_flatMap]
        refine ⟨i0, List.mem_finRange i0, ?_⟩
        simp only [i0, k, hi0_val, ↓reduceIte, Nat.zero_add, List.mem_cons, true_or]
      rw [hEmpty] at hmem
      exact List.not_mem_nil hmem
    have hLidList_ne : lidTris2D ≠ [] := by
      intro hEmpty
      obtain ⟨S₀, hS₀⟩ := List.exists_mem_of_ne_nil _ hSecList_ne
      have hp_in : S₀.1 ∈ cut2cwLidSetP0 p₀ us Q mBotZOf isInt :=
        ⟨S₀, hS₀, subset_convexHull ℝ _ (Set.mem_insert _ _)⟩
      rw [hLidCover, hEmpty] at hp_in
      rcases hp_in with ⟨d, hd, _⟩
      exact List.not_mem_nil hd
    have hCoverEq : {x : R3 | ∃ T ∈ cupTets', x ∈ convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3)} =
        cut2cSlantedCupModelSet p₀ us Q mBotZOf isInt := by
      have hLidPart :
          {x : R3 | ∃ T ∈ lidConeTets, x ∈ convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3)} =
          {x : R3 | ∃ i : Fin k, (isInt = true ∨ i.val + 1 < k) ∧
            let next := (i.val + 1) % k
            let v_B := us[i.val]'i.isLt
            let v_C := us[next]'(Nat.mod_lt _ hk_pos)
            let B := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
            let C := Q[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm)
            let c_T := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
            let m_B1 := cut2cMkColPt 1 (((p₀.1 + B.1) / 2), mBotZOf v_B)
            let m_C1 := cut2cMkColPt 1 (((p₀.1 + C.1) / 2), mBotZOf v_C)
            let C_1 := cut2cMkColPt 1 c_T
            let O_1 := cut2cMkColPt 1 p₀
            x ∈ convexHull ℝ ({O₀, O_1, m_B1, C_1} : Set R3) ∪
                convexHull ℝ ({O₀, O_1, C_1, m_C1} : Set R3)} := by
        have h1 : {x : R3 | ∃ T ∈ lidConeTets, x ∈ convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3)} =
            cut2cwLidConeSet p₀ {q | ∃ d ∈ lidTris2D, q ∈ triHull2D d} := by
          rw [← hConeId lidTris2D hLidList_ne]
          ext x; simp only [lidConeTets, Set.mem_setOf_eq, List.mem_map, exists_exists_and_eq_and]
        have h2 : cut2cwLidConeSet p₀ (cut2cwLidSetP0 p₀ us Q mBotZOf isInt) =
            {x : R3 | ∃ S ∈ cut2cwLidSectorsP0 p₀ us Q mBotZOf isInt,
              x ∈ convexHull ℝ ({O₀, cut2cMkColPt 1 S.1, cut2cMkColPt 1 S.2.2, cut2cMkColPt 1 S.2.1} : Set R3)} :=
          (hConeId (cut2cwLidSectorsP0 p₀ us Q mBotZOf isInt) hSecList_ne).symm
        rw [h1, ← hLidCover, h2]
        ext x
        simp only [Set.mem_setOf_eq, cut2cwLidSectorsP0, List.mem_flatMap, List.mem_finRange, true_and]
        constructor
        · rintro ⟨S, ⟨i, hS_mem⟩, hxS⟩
          split_ifs at hS_mem with hi_val
          · refine ⟨i, hi_val, ?_⟩
            rw [hQ_getD i.val i.isLt, hQ_getD ((i.val + 1) % k) (Nat.mod_lt _ hk_pos)] at hS_mem
            rcases List.mem_cons.mp hS_mem with rfl | hS_mem2
            · left; rw [hSetSwap34] at hxS; exact hxS
            · rcases List.mem_cons.mp hS_mem2 with rfl | hnil
              · right; rw [hSetSwap34] at hxS; exact hxS
              · exact False.elim (List.not_mem_nil hnil)
          · exact False.elim (List.not_mem_nil hS_mem)
        · rintro ⟨i, hi_val, hx1 | hx2⟩
          · refine ⟨(p₀, (((p₀.1 + (Q.getD i.val p₀).1) / 2), mBotZOf (us[i.val]'i.isLt)),
              (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q.getD i.val p₀ + (1 / 3 : ℝ) • Q.getD ((i.val + 1) % k) p₀),
              ⟨i, by dsimp only [k] at hi_val ⊢; simp only [hi_val, ↓reduceIte, List.mem_cons, true_or]⟩, ?_⟩
            dsimp only
            rw [hQ_getD i.val i.isLt, hQ_getD ((i.val + 1) % k) (Nat.mod_lt _ hk_pos), hSetSwap34]
            exact hx1
          · refine ⟨(p₀, (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q.getD i.val p₀ + (1 / 3 : ℝ) • Q.getD ((i.val + 1) % k) p₀,
              (((p₀.1 + (Q.getD ((i.val + 1) % k) p₀).1) / 2), mBotZOf (us[(i.val + 1) % k]'(Nat.mod_lt _ hk_pos)))),
              ⟨i, by dsimp only [k] at hi_val ⊢; simp only [hi_val, ↓reduceIte, List.mem_cons, or_true, true_or]⟩, ?_⟩
            dsimp only
            rw [hQ_getD i.val i.isLt, hQ_getD ((i.val + 1) % k) (Nat.mod_lt _ hk_pos), hSetSwap34]
            exact hx2
      have hWallLPart : ∀ (i : Fin k), (isInt = true ∨ i.val + 1 < k) →
          ∀ x : R3,
          (∃ T ∈ wallL_tets i, x ∈ convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3)) ↔
          (let next := (i.val + 1) % k
           let v_B := us[i.val]'i.isLt
           let B := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
           let C := Q[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm)
           let c_T := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
           let m_B0 := cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B)
           let m_B1 := cut2cMkColPt 1 (((p₀.1 + B.1) / 2), mBotZOf v_B)
           let C_0 := cut2cMkColPt 0 c_T
           let C_1 := cut2cMkColPt 1 c_T
           x ∈ convexHull ℝ ({O₀, m_B0, C_1, m_B1} : Set R3) ∪
               convexHull ℝ ({O₀, m_B0, C_0, C_1} : Set R3)) := by
        intro i hi_val x
        dsimp only [wallL_tets]
        rw [if_pos hi_val, hQ_getD i.val i.isLt, hQ_getD ((i.val + 1) % k) (Nat.mod_lt _ hk_pos)]
        have hm1_fst : (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)).1,
            mBotZOf (us[i.val]'i.isLt)) =
            (((p₀.1 + (Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)).1) / 2),
            mBotZOf (us[i.val]'i.isLt)) := by
          ext <;> simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] <;> ring
        rw [hm1_fst]
        have hSub := hRimSubdiv
          (cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)))
          (((p₀.1 + (Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)).1) / 2), mBotZOf (us[i.val]'i.isLt))
          ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm) +
            (1 / 3 : ℝ) • Q[(i.val + 1) % k]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm))
          (S_L i) (hSL_pos i hi_val) x
        simp only [List.mem_cons, List.mem_map, exists_eq_or_imp, exists_exists_and_eq_and, Set.mem_union]
        rw [hSetSwap34 O₀ _ (cut2cMkColPt 1 _) (cut2cMkColPt 0 _), hSub, or_comm]
      have hWallRPart : ∀ (i' : Fin k), (isInt = true ∨ 0 < i'.val) →
          ∀ x : R3,
          (∃ T ∈ wallR_tets i', x ∈ convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3)) ↔
          (let prev := (i'.val + k - 1) % k
           let v_C := us[i'.val]'i'.isLt
           let B := Q[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm)
           let C := Q[i'.val]'(Nat.lt_of_lt_of_eq i'.isLt hlen.symm)
           let c_T := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
           let m_C0 := cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C)
           let m_C1 := cut2cMkColPt 1 (((p₀.1 + C.1) / 2), mBotZOf v_C)
           let C_0 := cut2cMkColPt 0 c_T
           let C_1 := cut2cMkColPt 1 c_T
           x ∈ convexHull ℝ ({O₀, m_C0, C_1, m_C1} : Set R3) ∪
               convexHull ℝ ({O₀, m_C0, C_0, C_1} : Set R3)) := by
        intro i' hi'_val x
        dsimp only [wallR_tets]
        rw [if_pos hi'_val, hQ_getD i'.val i'.isLt, hQ_getD ((i'.val + k - 1) % k) (Nat.mod_lt _ hk_pos)]
        have hm1_fst : (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q[i'.val]'(Nat.lt_of_lt_of_eq i'.isLt hlen.symm)).1,
            mBotZOf (us[i'.val]'i'.isLt)) =
            (((p₀.1 + (Q[i'.val]'(Nat.lt_of_lt_of_eq i'.isLt hlen.symm)).1) / 2),
            mBotZOf (us[i'.val]'i'.isLt)) := by
          ext <;> simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] <;> ring
        rw [hm1_fst]
        have hSub := hRimSubdiv
          (cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q[i'.val]'(Nat.lt_of_lt_of_eq i'.isLt hlen.symm)))
          (((p₀.1 + (Q[i'.val]'(Nat.lt_of_lt_of_eq i'.isLt hlen.symm)).1) / 2), mBotZOf (us[i'.val]'i'.isLt))
          ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q[(i'.val + k - 1) % k]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm) +
            (1 / 3 : ℝ) • Q[i'.val]'(Nat.lt_of_lt_of_eq i'.isLt hlen.symm))
          (S_R i') (hSR_pos i' hi'_val) x
        simp only [List.mem_cons, List.mem_map, exists_eq_or_imp, exists_exists_and_eq_and, Set.mem_union]
        have hSubSwap : ∀ r : Fin (S_R i'),
            let s₀ : ℝ := (r.val : ℝ) / (S_R i' : ℝ)
            let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S_R i' : ℝ)
            let m₁ := (((p₀.1 + (Q[i'.val]'(Nat.lt_of_lt_of_eq i'.isLt hlen.symm)).1) / 2), mBotZOf (us[i'.val]'i'.isLt))
            let cR := (1 / 3 : ℝ) • p₀ +
              (1 / 3 : ℝ) • Q[(i'.val + k - 1) % k]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm) +
              (1 / 3 : ℝ) • Q[i'.val]'(Nat.lt_of_lt_of_eq i'.isLt hlen.symm)
            ({O₀, cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q[i'.val]'(Nat.lt_of_lt_of_eq i'.isLt hlen.symm)),
              cut2cMkColPt 1 ((1 - s₁) • m₁ + s₁ • cR), cut2cMkColPt 1 ((1 - s₀) • m₁ + s₀ • cR)} : Set R3) =
            {O₀, cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q[i'.val]'(Nat.lt_of_lt_of_eq i'.isLt hlen.symm)),
              cut2cMkColPt 1 ((1 - s₀) • m₁ + s₀ • cR), cut2cMkColPt 1 ((1 - s₁) • m₁ + s₁ • cR)} :=
          fun _ => hSetSwap34 _ _ _ _
        simp_rw [hSubSwap]
        rw [hSub, or_comm]
      ext x
      have hSplitCup :
          (∃ T ∈ cupTets', x ∈ convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3)) ↔
          (∃ T ∈ lidConeTets, x ∈ convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3)) ∨
          (∃ i : Fin k, ∃ T ∈ wallR_tets i, x ∈ convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3)) ∨
          (∃ i : Fin k, ∃ T ∈ wallL_tets i, x ∈ convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3)) := by
        simp only [cupTets', List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        constructor
        · rintro ⟨T, hLid | ⟨i, hR | hL⟩, hx⟩
          · exact Or.inl ⟨T, hLid, hx⟩
          · exact Or.inr (Or.inl ⟨i, T, hR, hx⟩)
          · exact Or.inr (Or.inr ⟨i, T, hL, hx⟩)
        · rintro (⟨T, hLid, hx⟩ | ⟨i, T, hR, hx⟩ | ⟨i, T, hL, hx⟩)
          · exact ⟨T, Or.inl hLid, hx⟩
          · exact ⟨T, Or.inr ⟨i, Or.inl hR⟩, hx⟩
          · exact ⟨T, Or.inr ⟨i, Or.inr hL⟩, hx⟩
      change (∃ T ∈ cupTets', x ∈ convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3)) ↔
        x ∈ cut2cSlantedCupModelSet p₀ us Q mBotZOf isInt
      rw [hSplitCup]
      have hLidMem := Set.ext_iff.mp hLidPart x
      simp only [Set.mem_setOf_eq] at hLidMem
      rw [hLidMem]
      simp only [cut2cSlantedCupModelSet, Set.mem_iUnion]
      constructor
      · rintro (⟨i, hi_val, h1 | h4⟩ | ⟨i', T, hTR, hxT⟩ | ⟨i, T, hTL, hxT⟩)
        · refine ⟨i, ?_⟩; rw [dif_pos ⟨hlen, hi_val⟩]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
        · refine ⟨i, ?_⟩; rw [dif_pos ⟨hlen, hi_val⟩]
          exact Or.inl (Or.inl (Or.inr h4))
        · by_cases hi'_val : isInt = true ∨ 0 < i'.val
          · obtain ⟨hprev_lt, hprev_next, hprev_val⟩ := hPrevSpec i' hi'_val
            let sec : Fin us.length := ⟨(i'.val + k - 1) % k, hprev_lt⟩
            have hxR := (hWallRPart i' hi'_val x).mp ⟨T, hTR, hxT⟩
            refine ⟨sec, ?_⟩
            rw [dif_pos ⟨hlen, hprev_val⟩]
            have hval_eq : (sec.val + 1) % us.length = i'.val := hprev_next
            rcases hxR with h5 | h6
            · left; right
              dsimp only [O₀, sec, k] at hval_eq h5 ⊢
              rw [hGetEqNat us _ i'.isLt hval_eq,
                hGetEqNat Q _ (Nat.lt_of_lt_of_eq i'.isLt hlen.symm) hval_eq]
              exact h5
            · right
              dsimp only [O₀, sec, k] at hval_eq h6 ⊢
              rw [hGetEqNat Q _ (Nat.lt_of_lt_of_eq i'.isLt hlen.symm) hval_eq]
              exact h6
          · dsimp only [wallR_tets] at hTR
            rw [if_neg hi'_val] at hTR
            exact False.elim (List.not_mem_nil hTR)
        · by_cases hi_val : isInt = true ∨ i.val + 1 < k
          · have hxL := (hWallLPart i hi_val x).mp ⟨T, hTL, hxT⟩
            refine ⟨i, ?_⟩; rw [dif_pos ⟨hlen, hi_val⟩]
            rcases hxL with h2 | h3
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
          · dsimp only [wallL_tets] at hTL
            rw [if_neg hi_val] at hTL
            exact False.elim (List.not_mem_nil hTL)
      · rintro ⟨i, hx_i⟩
        split_ifs at hx_i with hcond
        · obtain ⟨_, hi_val⟩ := hcond
          rcases hx_i with ((((h1 | h2) | h3) | h4) | h5) | h6
          · exact Or.inl ⟨i, hi_val, Or.inl h1⟩
          · exact Or.inr (Or.inr ⟨i, (hWallLPart i hi_val x).mpr (Or.inl h2)⟩)
          · exact Or.inr (Or.inr ⟨i, (hWallLPart i hi_val x).mpr (Or.inr h3)⟩)
          · exact Or.inl ⟨i, hi_val, Or.inr h4⟩
          · obtain ⟨hnext_lt, hnext_prev, hnext_val⟩ := hNextSpec i hi_val
            let i' : Fin k := ⟨(i.val + 1) % k, hnext_lt⟩
            refine Or.inr (Or.inl ⟨i', (hWallRPart i' hnext_val x).mpr (Or.inl ?_)⟩)
            have hprev_eq : (i'.val + k - 1) % k = i.val := hnext_prev
            dsimp only [O₀, i', k] at hprev_eq h5 ⊢
            rw [hGetEqNat Q _ (Nat.lt_of_lt_of_eq i.isLt hlen.symm) hprev_eq]
            exact h5
          · obtain ⟨hnext_lt, hnext_prev, hnext_val⟩ := hNextSpec i hi_val
            let i' : Fin k := ⟨(i.val + 1) % k, hnext_lt⟩
            refine Or.inr (Or.inl ⟨i', (hWallRPart i' hnext_val x).mpr (Or.inr ?_)⟩)
            have hprev_eq : (i'.val + k - 1) % k = i.val := hnext_prev
            dsimp only [O₀, i', k] at hprev_eq h6 ⊢
            rw [hGetEqNat Q _ (Nat.lt_of_lt_of_eq i.isLt hlen.symm) hprev_eq]
            exact h6
        · exact False.elim hx_i
    let P₂ : Set (ℝ × ℝ) := {q | q.1 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧
      |q.2 - p₀.2| < 2 / 9 ∧ (isInt = true → |q.1| < 1 / 8)}
    let P₃ : Set R3 := {x | x 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧
      x 1 ∈ Set.Icc (0 : ℝ) 1 ∧ |x 2 - p₀.2| < 2 / 9 ∧ (isInt = true → |x 0| < 1 / 8)}
    have hConvP₃ : Convex ℝ P₃ := by
      rintro x ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩, hx2, hx_int⟩
        y ⟨⟨hy0a, hy0b⟩, ⟨hy1a, hy1b⟩, hy2, hy_int⟩ a b ha hb hab
      simp only [P₃, Set.mem_setOf_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases abs_lt.mp hx2 with ⟨hx2a, hx2b⟩
      rcases abs_lt.mp hy2 with ⟨hy2a, hy2b⟩
      refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
      · rw [abs_lt]
        have hsub : a * x 2 + b * y 2 - p₀.2 = a * (x 2 - p₀.2) + b * (y 2 - p₀.2) := by
          have ha_eq : a = 1 - b := by linarith
          rw [ha_eq]; ring
        rw [hsub]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; exact ⟨by linarith, by linarith⟩
        · exact ⟨by nlinarith, by nlinarith⟩
      · intro hInt
        rcases abs_lt.mp (hx_int hInt) with ⟨hxa, hxb⟩
        rcases abs_lt.mp (hy_int hInt) with ⟨hya, hyb⟩
        rw [abs_lt]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; exact ⟨by linarith, by linarith⟩
        · exact ⟨by nlinarith, by nlinarith⟩
    have hLiftP₃ : ∀ (τ : ℝ) (q : ℝ × ℝ), τ ∈ Set.Icc (0 : ℝ) 1 → q ∈ P₂ → cut2cMkColPt τ q ∈ P₃ := by
      rintro τ q hτ ⟨hq1, hq2, hq_int⟩
      exact ⟨hq1, hτ, hq2, hq_int⟩
    have hp₀_P₂ : p₀ ∈ P₂ := ⟨hp0_Icc, by simp only [sub_self, abs_zero]; norm_num, hp0_int⟩
    have hm0_P₂ : ∀ idx : Fin k,
        let B := Q[idx.val]'(Nat.lt_of_lt_of_eq idx.isLt hlen.symm)
        ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B) ∈ P₂ := by
      intro idx B
      obtain ⟨⟨hB1a, hB1b⟩, hB2, _⟩ := hSlant idx
      rcases abs_lt.mp hB2 with ⟨hB2a, hB2b⟩
      refine ⟨⟨by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith [hp0_Icc.1],
               by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith [hp0_Icc.2]⟩, ?_, ?_⟩
      · rw [abs_lt]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; constructor <;> linarith
      · intro hInt
        rcases abs_lt.mp (hp0_int hInt) with ⟨hp0a, hp0b⟩
        rw [abs_lt]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; constructor <;> linarith
    have hm1_P₂ : ∀ idx : Fin k,
        let v := us[idx.val]'idx.isLt
        let B := Q[idx.val]'(Nat.lt_of_lt_of_eq idx.isLt hlen.symm)
        (((p₀.1 + B.1) / 2), mBotZOf v) ∈ P₂ := by
      intro idx v B
      obtain ⟨⟨hB1a, hB1b⟩, hB2, δ_B, hδ, hEq⟩ := hSlant idx
      rcases abs_lt.mp hB2 with ⟨hB2a, hB2b⟩
      rcases abs_lt.mp hδ with ⟨hδa, hδb⟩
      have hm2 : mBotZOf v = (1 / 2 - δ_B) * p₀.2 + (1 / 2 + δ_B) * B.2 := by
        have := congrArg Prod.snd hEq
        simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using this
      refine ⟨⟨by dsimp only; linarith [hp0_Icc.1], by dsimp only; linarith [hp0_Icc.2]⟩, ?_, ?_⟩
      · dsimp only
        rw [hm2]
        have hsub : (1 / 2 - δ_B) * p₀.2 + (1 / 2 + δ_B) * B.2 - p₀.2 =
            (1 / 2 + δ_B) * (B.2 - p₀.2) := by ring
        rw [hsub, abs_mul, abs_of_pos (by linarith)]
        have hlt : (1 / 2 + δ_B) * |B.2 - p₀.2| < (33 / 64 : ℝ) * (1 / 3) := by
          nlinarith [abs_nonneg (B.2 - p₀.2)]
        linarith
      · intro hInt
        rcases abs_lt.mp (hp0_int hInt) with ⟨hp0a, hp0b⟩
        rw [abs_lt]; dsimp only; constructor <;> linarith
    have hcT_P₂ : ∀ idx₁ idx₂ : Fin k,
        let B := Q[idx₁.val]'(Nat.lt_of_lt_of_eq idx₁.isLt hlen.symm)
        let C := Q[idx₂.val]'(Nat.lt_of_lt_of_eq idx₂.isLt hlen.symm)
        ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C) ∈ P₂ := by
      intro idx₁ idx₂ B C
      obtain ⟨⟨hB1a, hB1b⟩, hB2, _⟩ := hSlant idx₁
      obtain ⟨⟨hC1a, hC1b⟩, hC2, _⟩ := hSlant idx₂
      rcases abs_lt.mp hB2 with ⟨hB2a, hB2b⟩
      rcases abs_lt.mp hC2 with ⟨hC2a, hC2b⟩
      refine ⟨⟨by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith [hp0_Icc.1],
               by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith [hp0_Icc.2]⟩, ?_, ?_⟩
      · rw [abs_lt]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; constructor <;> linarith
      · intro hInt
        rcases abs_lt.mp (hp0_int hInt) with ⟨hp0a, hp0b⟩
        rw [abs_lt]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; constructor <;> linarith
    have hBounds : ∀ x ∈ cut2cSlantedCupModelSet p₀ us Q mBotZOf isInt,
        x 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 ∧
        |x 2 - p₀.2| < 2 / 9 ∧ (isInt = true → |x 0| < 1 / 8) := by
      intro x hx
      change x ∈ P₃
      simp only [cut2cSlantedCupModelSet, Set.mem_iUnion] at hx
      rcases hx with ⟨i, hx_i⟩
      split_ifs at hx_i with hcond
      · let j_idx : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ hk_pos⟩
        have hO0 : cut2cMkColPt 0 p₀ ∈ P₃ := hLiftP₃ 0 p₀ ⟨by norm_num, by norm_num⟩ hp₀_P₂
        have hO1 : cut2cMkColPt 1 p₀ ∈ P₃ := hLiftP₃ 1 p₀ ⟨by norm_num, by norm_num⟩ hp₀_P₂
        have hmB0 := hLiftP₃ 0 _ ⟨by norm_num, by norm_num⟩ (hm0_P₂ i)
        have hmB1 := hLiftP₃ 1 _ ⟨by norm_num, by norm_num⟩ (hm1_P₂ i)
        have hmC0 := hLiftP₃ 0 _ ⟨by norm_num, by norm_num⟩ (hm0_P₂ j_idx)
        have hmC1 := hLiftP₃ 1 _ ⟨by norm_num, by norm_num⟩ (hm1_P₂ j_idx)
        have hC0 := hLiftP₃ 0 _ ⟨by norm_num, by norm_num⟩ (hcT_P₂ i j_idx)
        have hC1 := hLiftP₃ 1 _ ⟨by norm_num, by norm_num⟩ (hcT_P₂ i j_idx)
        have h4Sub : ∀ {v₀ v₁ v₂ v₃ : R3}, v₀ ∈ P₃ → v₁ ∈ P₃ → v₂ ∈ P₃ → v₃ ∈ P₃ →
            convexHull ℝ ({v₀, v₁, v₂, v₃} : Set R3) ⊆ P₃ := by
          intro v₀ v₁ v₂ v₃ h0 h1 h2 h3
          refine convexHull_min ?_ hConvP₃
          intro z hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
        rcases hx_i with ((((hx1 | hx2) | hx3) | hx4) | hx5) | hx6
        · exact h4Sub hO0 hO1 hmB1 hC1 hx1
        · exact h4Sub hO0 hmB0 hC1 hmB1 hx2
        · exact h4Sub hO0 hmB0 hC0 hC1 hx3
        · exact h4Sub hO0 hO1 hC1 hmC1 hx4
        · exact h4Sub hO0 hmC0 hC1 hmC1 hx5
        · exact h4Sub hO0 hmC0 hC0 hC1 hx6
      · exact False.elim hx_i
    exact ⟨hDetAll, hCoverEq, hBounds⟩

  have hDisjOpen : ∀ i j : Fin cupTets'.length, i ≠ j →
      Disjoint (openTet (cupTets'[i.val]'i.isLt)) (openTet (cupTets'[j.val]'j.isLt)) := by
    clear wallRecs cupTets Cyl_u hCupEq hCupEq' hChainLens hp0_Icc hp0_int
      hBlocks23 hTet hConv4 hR3Ext hCol0 hCol2 hTetDetCol hSetSwap34 hGetEqNat
    have hk_pos : 0 < k := by dsimp [k]; omega
    have hCramer2D : ∀ (a u v q : ℝ × ℝ) (α₀ α₁ α₂ : ℝ),
        det2D (u - a) (v - a) ≠ 0 →
        α₀ + α₁ + α₂ = 1 →
        q = α₀ • a + α₁ • u + α₂ • v →
        α₁ = det2D (q - a) (v - a) / det2D (u - a) (v - a) ∧
        α₂ = det2D (u - a) (q - a) / det2D (u - a) (v - a) := by
      intro a u v q α₀ α₁ α₂ hD hsum hq
      have h0 : α₀ = 1 - α₁ - α₂ := by linarith
      have hqa : q - a = α₁ • (u - a) + α₂ • (v - a) := by
        rw [hq, h0]
        ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hd1 : det2D (q - a) (v - a) = α₁ * det2D (u - a) (v - a) := by
        rw [hqa]; simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hd2 : det2D (u - a) (q - a) = α₂ * det2D (u - a) (v - a) := by
        rw [hqa]; simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      exact ⟨by rw [hd1, mul_div_cancel_right₀ α₁ hD], by rw [hd2, mul_div_cancel_right₀ α₂ hD]⟩
    have hTriOpenInt : ∀ (d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (q : ℝ × ℝ) (α₀ α₁ α₂ : ℝ),
        0 < det2D (d.2.1 - d.1) (d.2.2 - d.1) →
        0 < α₀ → 0 < α₁ → 0 < α₂ → α₀ + α₁ + α₂ = 1 →
        q = α₀ • d.1 + α₁ • d.2.1 + α₂ • d.2.2 →
        q ∈ interior (triHull2D d) := by
      intro d q α₀ α₁ α₂ hD hα₀ hα₁ hα₂ hsum hq
      have hD_ne : det2D (d.2.1 - d.1) (d.2.2 - d.1) ≠ 0 := ne_of_gt hD
      let U : Set (ℝ × ℝ) := {z | 0 < det2D (z - d.1) (d.2.2 - d.1) ∧
        0 < det2D (d.2.1 - d.1) (z - d.1) ∧
        det2D (z - d.1) (d.2.2 - d.1) + det2D (d.2.1 - d.1) (z - d.1) <
          det2D (d.2.1 - d.1) (d.2.2 - d.1)}
      have hCont1 : Continuous (fun z : ℝ × ℝ => det2D (z - d.1) (d.2.2 - d.1)) := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]
        exact ((continuous_fst.sub continuous_const).mul continuous_const).sub
          ((continuous_snd.sub continuous_const).mul continuous_const)
      have hCont2 : Continuous (fun z : ℝ × ℝ => det2D (d.2.1 - d.1) (z - d.1)) := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]
        exact (continuous_const.mul (continuous_snd.sub continuous_const)).sub
          (continuous_const.mul (continuous_fst.sub continuous_const))
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const hCont1).inter
          ((isOpen_lt continuous_const hCont2).inter
            (isOpen_lt (hCont1.add hCont2) continuous_const))
      have hU_sub : U ⊆ triHull2D d := by
        rintro z ⟨hz1, hz2, hz12⟩
        rw [triHull2D, hConv3 d.1 d.2.1 d.2.2 z]
        let D_val := det2D (d.2.1 - d.1) (d.2.2 - d.1)
        let w₁ := det2D (z - d.1) (d.2.2 - d.1) / D_val
        let w₂ := det2D (d.2.1 - d.1) (z - d.1) / D_val
        have hw₁ : 0 ≤ w₁ := div_nonneg (le_of_lt hz1) (le_of_lt hD)
        have hw₂ : 0 ≤ w₂ := div_nonneg (le_of_lt hz2) (le_of_lt hD)
        have hw₀ : 0 ≤ 1 - w₁ - w₂ := by
          have hlt1 : w₁ + w₂ < 1 := by
            dsimp only [w₁, w₂]; rw [← add_div, div_lt_one hD]; exact hz12
          linarith
        refine ⟨1 - w₁ - w₂, w₁, w₂, hw₀, hw₁, hw₂, by ring, ?_⟩
        dsimp only [w₁, w₂, D_val]
        ext <;>
        · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          field_simp [hD_ne]
          simp only [det2D, Prod.fst_sub, Prod.snd_sub]
          ring
      obtain ⟨e1, e2⟩ := hCramer2D d.1 d.2.1 d.2.2 q α₀ α₁ α₂ hD_ne hsum hq
      have hq1 : det2D (q - d.1) (d.2.2 - d.1) = α₁ * det2D (d.2.1 - d.1) (d.2.2 - d.1) := by
        rw [e1, div_mul_cancel₀ _ hD_ne]
      have hq2 : det2D (d.2.1 - d.1) (q - d.1) = α₂ * det2D (d.2.1 - d.1) (d.2.2 - d.1) := by
        rw [e2, div_mul_cancel₀ _ hD_ne]
      have hqU : q ∈ U := ⟨by rw [hq1]; positivity, by rw [hq2]; positivity, by
        rw [hq1, hq2]
        have hlt : (α₁ + α₂) * det2D (d.2.1 - d.1) (d.2.2 - d.1) <
            1 * det2D (d.2.1 - d.1) (d.2.2 - d.1) :=
          mul_lt_mul_of_pos_right (by linarith) hD
        linarith⟩
      exact interior_maximal hU_sub hU_open hqU
    let B_of : Fin k → ℝ × ℝ := fun sec => Q[sec.val]'(Nat.lt_of_lt_of_eq sec.isLt hlen.symm)
    let C_of : Fin k → ℝ × ℝ := fun sec =>
      Q[(sec.val + 1) % k]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm)
    let c_of : Fin k → ℝ × ℝ := fun sec =>
      (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B_of sec + (1 / 3 : ℝ) • C_of sec
    let E_of : Fin k → Bool → ℝ × ℝ := fun sec side => if side then B_of sec else C_of sec
    let halfHull : Fin k → Bool → Set (ℝ × ℝ) := fun sec side =>
      convexHull ℝ ({p₀, E_of sec side, c_of sec} : Set (ℝ × ℝ))
    have hHalfDetNe : ∀ (sec : Fin k) (side : Bool),
        (isInt = true ∨ sec.val + 1 < k) →
        det2D (E_of sec side - p₀) (c_of sec - p₀) ≠ 0 := by
      intro sec side hsec
      have hD_pos : 0 < det2D (B_of sec - p₀) (C_of sec - p₀) := hSecDet sec hsec
      cases side
      · have hEq : det2D (E_of sec false - p₀) (c_of sec - p₀) =
            -(1 / 3 : ℝ) * det2D (B_of sec - p₀) (C_of sec - p₀) := by
          dsimp only [E_of, c_of]
          simp only [Bool.false_eq_true, ↓reduceIte, det2D, Prod.fst_sub, Prod.snd_sub,
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        linarith
      · have hEq : det2D (E_of sec true - p₀) (c_of sec - p₀) =
            (1 / 3 : ℝ) * det2D (B_of sec - p₀) (C_of sec - p₀) := by
          dsimp only [E_of, c_of]
          simp only [↓reduceIte, det2D, Prod.fst_sub, Prod.snd_sub,
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        linarith
    have hHalfSubFull : ∀ (sec : Fin k) (side : Bool),
        halfHull sec side ⊆ triHull2D (p₀, B_of sec, C_of sec) := by
      intro sec side
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro z hz
      rcases hz with rfl | rfl | rfl
      · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
      · cases side
        · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · rw [triHull2D, hConv3 p₀ (B_of sec) (C_of sec)]
        exact ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
    have hHalfSecExcl : ∀ (sec₁ sec₂ : Fin k) (side₁ side₂ : Bool)
        (q : ℝ × ℝ) (lam₀ lam_E lam_c : ℝ),
        (isInt = true ∨ sec₁.val + 1 < k) →
        (isInt = true ∨ sec₂.val + 1 < k) →
        0 < lam₀ → 0 < lam_E → 0 < lam_c → lam₀ + lam_E + lam_c = 1 →
        q = lam₀ • p₀ + lam_E • E_of sec₁ side₁ + lam_c • c_of sec₁ →
        q ∈ halfHull sec₂ side₂ →
        sec₁ = sec₂ ∧ side₁ = side₂ := by
      intro sec₁ sec₂ side₁ side₂ q lam₀ lam_E lam_c hsec₁ hsec₂ hlam₀ hlam_E hlam_c hlam_sum hq hq₂
      have hD₁ : 0 < det2D (B_of sec₁ - p₀) (C_of sec₁ - p₀) := hSecDet sec₁ hsec₁
      have hD₂ : 0 < det2D (B_of sec₂ - p₀) (C_of sec₂ - p₀) := hSecDet sec₂ hsec₂
      let μ₀ : ℝ := lam₀ + lam_c / 3
      let μ_B : ℝ := (if side₁ then lam_E else 0) + lam_c / 3
      let μ_C : ℝ := (if side₁ then 0 else lam_E) + lam_c / 3
      have hμ₀ : 0 < μ₀ := by dsimp only [μ₀]; linarith
      have hμ_B : 0 < μ_B := by
        dsimp only [μ_B]; cases side₁ <;> (simp only [Bool.false_eq_true, ↓reduceIte]; linarith)
      have hμ_C : 0 < μ_C := by
        dsimp only [μ_C]; cases side₁ <;> (simp only [Bool.false_eq_true, ↓reduceIte]; linarith)
      have hμ_sum : μ₀ + μ_B + μ_C = 1 := by
        dsimp only [μ₀, μ_B, μ_C]; cases side₁ <;> (simp only [Bool.false_eq_true, ↓reduceIte]; linarith)
      have hq_full : q = μ₀ • p₀ + μ_B • B_of sec₁ + μ_C • C_of sec₁ := by
        rw [hq]; dsimp only [μ₀, μ_B, μ_C, E_of, c_of]
        cases side₁ <;> (ext <;> simp only [Bool.false_eq_true, ↓reduceIte,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
      have hq_in1 : q ∈ triHull2D (p₀, B_of sec₁, C_of sec₁) := by
        rw [triHull2D, hConv3 p₀ (B_of sec₁) (C_of sec₁)]
        exact ⟨μ₀, μ_B, μ_C, le_of_lt hμ₀, le_of_lt hμ_B, le_of_lt hμ_C, hμ_sum, hq_full⟩
      have hq_in2 : q ∈ triHull2D (p₀, B_of sec₂, C_of sec₂) := hHalfSubFull sec₂ side₂ hq₂
      let I : Set (ℝ × ℝ) := ({p₀, B_of sec₁, C_of sec₁} : Set (ℝ × ℝ)) ∩ {p₀, B_of sec₂, C_of sec₂}
      have hq_I : q ∈ convexHull ℝ I := by
        have hInter := hPrimInter sec₁ sec₂ hsec₁ hsec₂
        dsimp only at hInter
        change q ∈ convexHull ℝ (({p₀, B_of sec₁, C_of sec₁} : Set (ℝ × ℝ)) ∩ {p₀, B_of sec₂, C_of sec₂})
        rw [← hInter]
        exact ⟨hq_in1, hq_in2⟩
      have hAffSub : ∀ (z₁ z₂ : ℝ × ℝ) (a b : ℝ), a + b = 1 →
          a • z₁ + b • z₂ - p₀ = a • (z₁ - p₀) + b • (z₂ - p₀) := by
        intro z₁ z₂ a b hab
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
        ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hB_in_I : B_of sec₁ ∈ I := by
        by_contra hnotB
        let Z : Set (ℝ × ℝ) := {z | det2D (z - p₀) (C_of sec₁ - p₀) = 0}
        have hI_Z : I ⊆ Z := by
          intro z hz
          have hz1 : z = p₀ ∨ z = B_of sec₁ ∨ z = C_of sec₁ := hz.1
          rcases hz1 with rfl | hEqB | rfl
          · simp only [Z, Set.mem_setOf_eq, sub_self, det2D, Prod.fst_zero, Prod.snd_zero, zero_mul, sub_zero]
          · exact False.elim (hnotB (hEqB ▸ hz))
          · simp only [Z, Set.mem_setOf_eq, det2D]; ring
        have hConvZ : Convex ℝ Z := by
          rintro z₁ hz₁ z₂ hz₂ a b _ _ hab
          simp only [Z, Set.mem_setOf_eq] at hz₁ hz₂ ⊢
          rw [hAffSub z₁ z₂ a b hab]
          have hd : det2D (a • (z₁ - p₀) + b • (z₂ - p₀)) (C_of sec₁ - p₀) =
              a * det2D (z₁ - p₀) (C_of sec₁ - p₀) + b * det2D (z₂ - p₀) (C_of sec₁ - p₀) := by
            simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          rw [hd, hz₁, hz₂]; ring
        have hqZ : det2D (q - p₀) (C_of sec₁ - p₀) = 0 := convexHull_min hI_Z hConvZ hq_I
        obtain ⟨eB, _⟩ := hCramer2D p₀ (B_of sec₁) (C_of sec₁) q μ₀ μ_B μ_C (ne_of_gt hD₁) hμ_sum hq_full
        rw [hqZ, zero_div] at eB
        linarith
      have hC_in_I : C_of sec₁ ∈ I := by
        by_contra hnotC
        let Z : Set (ℝ × ℝ) := {z | det2D (B_of sec₁ - p₀) (z - p₀) = 0}
        have hI_Z : I ⊆ Z := by
          intro z hz
          have hz1 : z = p₀ ∨ z = B_of sec₁ ∨ z = C_of sec₁ := hz.1
          rcases hz1 with rfl | rfl | hEqC
          · simp only [Z, Set.mem_setOf_eq, sub_self, det2D, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero]
          · simp only [Z, Set.mem_setOf_eq, det2D]; ring
          · exact False.elim (hnotC (hEqC ▸ hz))
        have hConvZ : Convex ℝ Z := by
          rintro z₁ hz₁ z₂ hz₂ a b _ _ hab
          simp only [Z, Set.mem_setOf_eq] at hz₁ hz₂ ⊢
          rw [hAffSub z₁ z₂ a b hab]
          have hd : det2D (B_of sec₁ - p₀) (a • (z₁ - p₀) + b • (z₂ - p₀)) =
              a * det2D (B_of sec₁ - p₀) (z₁ - p₀) + b * det2D (B_of sec₁ - p₀) (z₂ - p₀) := by
            simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          rw [hd, hz₁, hz₂]; ring
        have hqZ : det2D (B_of sec₁ - p₀) (q - p₀) = 0 := convexHull_min hI_Z hConvZ hq_I
        obtain ⟨_, eC⟩ := hCramer2D p₀ (B_of sec₁) (C_of sec₁) q μ₀ μ_B μ_C (ne_of_gt hD₁) hμ_sum hq_full
        rw [hqZ, zero_div] at eC
        linarith
      have hB1_ne_p0 : B_of sec₁ ≠ p₀ := hQ_ne_p0 _ (List.getElem_mem _)
      have hC1_ne_p0 : C_of sec₁ ≠ p₀ := hQ_ne_p0 _ (List.getElem_mem _)
      have hB1_in2 : B_of sec₁ = B_of sec₂ ∨ B_of sec₁ = C_of sec₂ := by
        rcases hB_in_I.2 with h0 | hB | hC
        · exact False.elim (hB1_ne_p0 h0)
        · exact Or.inl hB
        · exact Or.inr hC
      have hC1_in2 : C_of sec₁ = B_of sec₂ ∨ C_of sec₁ = C_of sec₂ := by
        rcases hC_in_I.2 with h0 | hB | hC
        · exact False.elim (hC1_ne_p0 h0)
        · exact Or.inl hB
        · exact Or.inr hC
      have hsec_eq : sec₁ = sec₂ := by
        rcases hB1_in2 with hBB | hBC
        · exact Fin.ext ((hQ_nodup.getElem_inj_iff).mp hBB)
        · rcases hC1_in2 with hCB | hCC
          · have hflip : det2D (B_of sec₂ - p₀) (C_of sec₂ - p₀) =
                -det2D (B_of sec₁ - p₀) (C_of sec₁ - p₀) := by
              rw [← hCB, ← hBC]; simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
            linarith
          · have heqBC : B_of sec₁ = C_of sec₁ := hBC.trans hCC.symm
            have hzero : det2D (B_of sec₁ - p₀) (C_of sec₁ - p₀) = 0 := by
              rw [heqBC]; simp only [det2D]; ring
            linarith
      subst hsec_eq
      refine ⟨rfl, ?_⟩
      by_contra hside_ne
      let σ : ℝ × ℝ → ℝ := fun z => det2D (c_of sec₁ - p₀) (z - p₀)
      have hlam0_eq : lam₀ = 1 - lam_E - lam_c := by linarith
      cases h1 : side₁ <;> cases h2 : side₂
      · exact hside_ne (h1.trans h2.symm)
      · have hσ_q : σ q = (1 / 3 : ℝ) * lam_E * det2D (B_of sec₁ - p₀) (C_of sec₁ - p₀) := by
          rw [hq, hlam0_eq, h1]
          dsimp only [σ, E_of, c_of]
          simp only [Bool.false_eq_true, ↓reduceIte, det2D, Prod.fst_sub, Prod.snd_sub,
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        have hσ_pos : 0 < σ q := by rw [hσ_q]; positivity
        rw [h2] at hq₂
        have hSubL : halfHull sec₁ true ⊆ {z | σ z ≤ 0} := by
          refine convexHull_min ?_ ?_
          · intro z hz
            simp only [Set.mem_setOf_eq]
            rcases hz with rfl | rfl | rfl
            · simp only [σ, sub_self, det2D, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, le_rfl]
            · have hEq : σ (E_of sec₁ true) = -(1 / 3 : ℝ) * det2D (B_of sec₁ - p₀) (C_of sec₁ - p₀) := by
                dsimp only [σ, E_of, c_of]
                simp only [↓reduceIte, det2D, Prod.fst_sub, Prod.snd_sub,
                  Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
              linarith
            · have hEq : σ (c_of sec₁) = 0 := by dsimp only [σ]; simp only [det2D]; ring
              linarith
          · rintro z₁ hz₁ z₂ hz₂ a b ha hb hab
            simp only [Set.mem_setOf_eq] at hz₁ hz₂ ⊢
            have hd : σ (a • z₁ + b • z₂) = a * σ z₁ + b * σ z₂ := by
              dsimp only [σ]; rw [hAffSub z₁ z₂ a b hab]
              simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
            rw [hd]
            exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hz₁) (mul_nonpos_of_nonneg_of_nonpos hb hz₂)
        have hq_le : σ q ≤ 0 := hSubL hq₂
        linarith
      · have hσ_q : σ q = -(1 / 3 : ℝ) * lam_E * det2D (B_of sec₁ - p₀) (C_of sec₁ - p₀) := by
          rw [hq, hlam0_eq, h1]
          dsimp only [σ, E_of, c_of]
          simp only [↓reduceIte, det2D, Prod.fst_sub, Prod.snd_sub,
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        have hσ_neg : σ q < 0 := by
          have : 0 < (1 / 3 : ℝ) * lam_E * det2D (B_of sec₁ - p₀) (C_of sec₁ - p₀) := by positivity
          linarith
        rw [h2] at hq₂
        have hSubR : halfHull sec₁ false ⊆ {z | 0 ≤ σ z} := by
          refine convexHull_min ?_ ?_
          · intro z hz
            simp only [Set.mem_setOf_eq]
            rcases hz with rfl | rfl | rfl
            · simp only [σ, sub_self, det2D, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, le_rfl]
            · have hEq : σ (E_of sec₁ false) = (1 / 3 : ℝ) * det2D (B_of sec₁ - p₀) (C_of sec₁ - p₀) := by
                dsimp only [σ, E_of, c_of]
                simp only [Bool.false_eq_true, ↓reduceIte, det2D, Prod.fst_sub, Prod.snd_sub,
                  Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
              linarith
            · have hEq : σ (c_of sec₁) = 0 := by dsimp only [σ]; simp only [det2D]; ring
              linarith
          · rintro z₁ hz₁ z₂ hz₂ a b ha hb hab
            simp only [Set.mem_setOf_eq] at hz₁ hz₂ ⊢
            have hd : σ (a • z₁ + b • z₂) = a * σ z₁ + b * σ z₂ := by
              dsimp only [σ]; rw [hAffSub z₁ z₂ a b hab]
              simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
            rw [hd]
            exact add_nonneg (mul_nonneg ha hz₁) (mul_nonneg hb hz₂)
        have hq_ge : 0 ≤ σ q := hSubR hq₂
        linarith
      · exact hside_ne (h1.trans h2.symm)
    have hBaseOpenProps : ∀ (sec : Fin k) (side : Bool) (E : ℝ × ℝ) (δ_E : ℝ) (x : R3),
        E = E_of sec side →
        |δ_E| < 1 / 64 →
        (x ∈ openTet (O₀, cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • E),
            cut2cMkColPt 1 (c_of sec), cut2cMkColPt 0 (c_of sec)) ∨
         x ∈ openTet (O₀, cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • E),
            cut2cMkColPt 0 (c_of sec), cut2cMkColPt 1 (c_of sec))) →
        ∃ lam₀ lam_E lam_c : ℝ, 0 < lam₀ ∧ 0 < lam_E ∧ 0 < lam_c ∧ lam₀ + lam_E + lam_c = 1 ∧
          cut2cProj02 x = lam₀ • p₀ + lam_E • E_of sec side + lam_c • c_of sec ∧
          0 < x 1 ∧ x 1 - lam_c < 0 ∧ (1 / 2 + δ_E) * (x 1 - lam_c) - lam_E < 0 := by
      intro sec side E δ_E x hE hδ hx
      rcases abs_lt.mp hδ with ⟨hδa, hδb⟩
      have hUnified : ∃ b_O b_M b_C1 b_C0 : ℝ,
          0 < b_O ∧ 0 < b_M ∧ 0 < b_C1 ∧ 0 < b_C0 ∧
          b_O + b_M + b_C1 + b_C0 = 1 ∧
          x = b_O • O₀ + b_M • cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • E) +
              b_C1 • cut2cMkColPt 1 (c_of sec) + b_C0 • cut2cMkColPt 0 (c_of sec) := by
        rcases hx with ⟨b₀, b₁, b₂, b₃, h0, h1, h2, h3, hs, hxeq⟩ | ⟨b₀, b₁, b₂, b₃, h0, h1, h2, h3, hs, hxeq⟩
        · exact ⟨b₀, b₁, b₂, b₃, h0, h1, h2, h3, hs, hxeq⟩
        · refine ⟨b₀, b₁, b₃, b₂, h0, h1, h3, h2, by linarith, ?_⟩
          rw [hxeq]; abel
      obtain ⟨b_O, b_M, b_C1, b_C0, hbO, hbM, hbC1, hbC0, hbs, hxeq⟩ := hUnified
      have hx1 : x 1 = b_C1 := by
        rw [hxeq]; dsimp only [O₀]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCol1]; ring
      have hPhi1_base : (1 / 2 + δ_E) * (x 1 - (b_C1 + b_C0)) - b_M / 2 < 0 := by
        have hneg : (1 / 2 + δ_E) * (-b_C0) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
        rw [hx1]; linarith
      refine ⟨b_O + b_M / 2, b_M / 2, b_C1 + b_C0,
        by linarith, by linarith, by linarith, by linarith, ?_,
        by linarith, by linarith, hPhi1_base⟩
      rw [← hE, hxeq]; dsimp only [O₀]
      simp only [hProjAdd, hProjSmul, hProjCol]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hRimOpenProps : ∀ (sec : Fin k) (side : Bool) (E m₁ : ℝ × ℝ) (δ_E : ℝ) (S : ℕ) (r : Fin S) (x : R3),
        1 ≤ S →
        E = E_of sec side →
        |δ_E| < 1 / 64 →
        m₁ = (1 / 2 - δ_E) • p₀ + (1 / 2 + δ_E) • E →
        let s₀ : ℝ := (r.val : ℝ) / (S : ℝ)
        let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S : ℝ)
        let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁ + s₀ • c_of sec)
        let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁ + s₁ • c_of sec)
        (x ∈ openTet (O₀, cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • E), Q₀, Q₁) ∨
         x ∈ openTet (O₀, cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • E), Q₁, Q₀)) →
        ∃ lam₀ lam_E lam_c : ℝ, 0 < lam₀ ∧ 0 < lam_E ∧ 0 < lam_c ∧ lam₀ + lam_E + lam_c = 1 ∧
          cut2cProj02 x = lam₀ • p₀ + lam_E • E_of sec side + lam_c • c_of sec ∧
          0 < x 1 ∧ 0 < x 1 - lam_c ∧ (1 / 2 + δ_E) * (x 1 - lam_c) - lam_E < 0 ∧
          ((r.val : ℝ) / (S : ℝ)) * x 1 < lam_c ∧ lam_c < (((r.val + 1 : ℕ) : ℝ) / (S : ℝ)) * x 1 := by
      intro sec side E m₁ δ_E S r x hS1 hE hδ hm₁ s₀ s₁ Q₀ Q₁ hx
      rcases abs_lt.mp hδ with ⟨hδa, hδb⟩
      have hS_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr hS1
      have hs₀_nonneg : 0 ≤ s₀ := by positivity
      have hs₀_lt1 : s₀ < 1 := (div_lt_one hS_pos).mpr (by exact_mod_cast r.isLt)
      have hs₁_pos : 0 < s₁ := by dsimp only [s₁]; positivity
      have hs₁_le1 : s₁ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast r.isLt) (le_of_lt hS_pos)
      have hs₀_lt_s₁ : s₀ < s₁ := by
        dsimp only [s₀, s₁]
        exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self r.val) hS_pos
      have hUnified : ∃ b_O b_M b_0 b_1 : ℝ,
          0 < b_O ∧ 0 < b_M ∧ 0 < b_0 ∧ 0 < b_1 ∧
          b_O + b_M + b_0 + b_1 = 1 ∧
          x = b_O • O₀ + b_M • cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • E) +
              b_0 • Q₀ + b_1 • Q₁ := by
        rcases hx with ⟨b₀, b₁, b₂, b₃, h0, h1, h2, h3, hs, hxeq⟩ | ⟨b₀, b₁, b₂, b₃, h0, h1, h2, h3, hs, hxeq⟩
        · exact ⟨b₀, b₁, b₂, b₃, h0, h1, h2, h3, hs, hxeq⟩
        · refine ⟨b₀, b₁, b₃, b₂, h0, h1, h3, h2, by linarith, ?_⟩
          rw [hxeq]; abel
      obtain ⟨b_O, b_M, b_0, b_1, hbO, hbM, hb0, hb1, hbs, hxeq⟩ := hUnified
      have hx1 : x 1 = b_0 + b_1 := by
        rw [hxeq]; dsimp only [O₀, Q₀, Q₁]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCol1]; ring
      let θ : ℝ := (1 - s₀) * b_0 + (1 - s₁) * b_1
      have hθ_pos : 0 < θ := by
        have t1 : 0 < (1 - s₀) * b_0 := mul_pos (by linarith) hb0
        have t2 : 0 ≤ (1 - s₁) * b_1 := mul_nonneg (by linarith) (le_of_lt hb1)
        linarith
      let lam₀ : ℝ := b_O + b_M / 2 + (1 / 2 - δ_E) * θ
      let lam_E : ℝ := b_M / 2 + (1 / 2 + δ_E) * θ
      let lam_c : ℝ := s₀ * b_0 + s₁ * b_1
      have hlam₀ : 0 < lam₀ := by
        have : 0 < (1 / 2 - δ_E) * θ := mul_pos (by linarith) hθ_pos
        dsimp only [lam₀]; linarith
      have hlam_E : 0 < lam_E := by
        have : 0 < (1 / 2 + δ_E) * θ := mul_pos (by linarith) hθ_pos
        dsimp only [lam_E]; linarith
      have hlam_c : 0 < lam_c := by
        have t1 : 0 ≤ s₀ * b_0 := mul_nonneg hs₀_nonneg (le_of_lt hb0)
        have t2 : 0 < s₁ * b_1 := mul_pos hs₁_pos hb1
        dsimp only [lam_c]; linarith
      have hlam_sum : lam₀ + lam_E + lam_c = 1 := by dsimp only [lam₀, lam_E, lam_c, θ]; linarith
      have hPhi2 : x 1 - lam_c = θ := by rw [hx1]; dsimp only [lam_c, θ]; ring
      have hlo_c : s₀ * x 1 < lam_c := by
        have : 0 < (s₁ - s₀) * b_1 := mul_pos (by linarith) hb1
        rw [hx1]; dsimp only [lam_c]; linarith
      have hhi_c : lam_c < s₁ * x 1 := by
        have : 0 < (s₁ - s₀) * b_0 := mul_pos (by linarith) hb0
        rw [hx1]; dsimp only [lam_c]; linarith
      refine ⟨lam₀, lam_E, lam_c, hlam₀, hlam_E, hlam_c, hlam_sum, ?_,
        by linarith, by linarith, by rw [hPhi2]; dsimp only [lam_E]; linarith,
        hlo_c, hhi_c⟩
      rw [← hE, hxeq]
      dsimp only [O₀, Q₀, Q₁, lam₀, lam_E, lam_c, θ]
      rw [hm₁]
      simp only [hProjAdd, hProjSmul, hProjCol]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hWallMemSummary : ∀ (i : Fin k) (side : Bool) (T : Tet3),
        (if side then T ∈ wallL_tets i else T ∈ wallR_tets i) →
        ∃ (sec : Fin k),
          (isInt = true ∨ sec.val + 1 < k) ∧
          (if side then sec = i else (sec.val + 1) % k = i.val) ∧
          E_of sec side = B_of i ∧
          ∀ x ∈ openTet T,
            ∃ (δ_E : ℝ) (lam₀ lam_E lam_c : ℝ),
              |δ_E| < 1 / 64 ∧
              (((p₀.1 + (B_of i).1) / 2, mBotZOf (us[i.val]'i.isLt)) : ℝ × ℝ) =
                (1 / 2 - δ_E) • p₀ + (1 / 2 + δ_E) • E_of sec side ∧
              0 < lam₀ ∧ 0 < lam_E ∧ 0 < lam_c ∧ lam₀ + lam_E + lam_c = 1 ∧
              cut2cProj02 x = lam₀ • p₀ + lam_E • E_of sec side + lam_c • c_of sec ∧
              (1 / 2 + δ_E) * (x 1 - lam_c) - lam_E < 0 := by
      intro i side T hT
      obtain ⟨_, _, δ_B, hδ_B, hSlant_i⟩ := hSlant i
      have hB_getD : Q.getD i.val p₀ = B_of i := hQ_getD i.val i.isLt
      have hm1_eq : (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q.getD i.val p₀).1,
          mBotZOf (us[i.val]'i.isLt)) = (1 / 2 - δ_B) • p₀ + (1 / 2 + δ_B) • B_of i := by
        rw [hB_getD, ← hSlant_i]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte, wallR_tets] at hT
        split_ifs at hT with hi_val
        · obtain ⟨hprev_lt, hprev_next, hprev_val⟩ := hPrevSpec i hi_val
          let sec : Fin k := ⟨(i.val + k - 1) % k, hprev_lt⟩
          have hE_eq : E_of sec false = B_of i := by
            simp only [E_of, C_of, B_of, sec, Bool.false_eq_true, ↓reduceIte]; congr 1
          have hcR_eq : (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q.getD ((i.val + k - 1) % k) p₀ +
              (1 / 3 : ℝ) • Q.getD i.val p₀ = c_of sec := by
            rw [hQ_getD ((i.val + k - 1) % k) hprev_lt, hB_getD]
            dsimp only [c_of, B_of]; rw [show C_of sec = B_of i from hE_eq]
          refine ⟨sec, hprev_val, hprev_next, hE_eq, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hT with rfl | hRim
          · rw [hcR_eq, hB_getD] at hx
            obtain ⟨lam₀, lam_E, lam_c, hlam₀, hlam_E, hlam_c, hsum, hproj, _, _, hPhi1⟩ :=
              hBaseOpenProps sec false (B_of i) δ_B x hE_eq.symm hδ_B (Or.inr hx)
            exact ⟨δ_B, lam₀, lam_E, lam_c, hδ_B, by rw [hE_eq]; exact hSlant_i,
              hlam₀, hlam_E, hlam_c, hsum, hproj, hPhi1⟩
          · rcases List.mem_map.mp hRim with ⟨r, _, rfl⟩
            rw [hm1_eq, hcR_eq, hB_getD] at hx
            obtain ⟨lam₀, lam_E, lam_c, hlam₀, hlam_E, hlam_c, hsum, hproj, _, _, hPhi1, _, _⟩ :=
              hRimOpenProps sec false (B_of i) ((1 / 2 - δ_B) • p₀ + (1 / 2 + δ_B) • B_of i)
                δ_B (S_R i) r x (hSR_pos i hi_val) hE_eq.symm hδ_B rfl (Or.inr hx)
            exact ⟨δ_B, lam₀, lam_E, lam_c, hδ_B, by rw [hE_eq]; exact hSlant_i,
              hlam₀, hlam_E, hlam_c, hsum, hproj, hPhi1⟩
        · exact False.elim (List.not_mem_nil hT)
      · simp only [↓reduceIte, wallL_tets] at hT
        split_ifs at hT with hi_val
        · have hE_eq : E_of i true = B_of i := rfl
          have hcL_eq : (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q.getD i.val p₀ +
              (1 / 3 : ℝ) • Q.getD ((i.val + 1) % k) p₀ = c_of i := by
            rw [hB_getD, hQ_getD ((i.val + 1) % k) (Nat.mod_lt _ hk_pos)]
          refine ⟨i, hi_val, rfl, hE_eq, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hT with rfl | hRim
          · rw [hcL_eq, hB_getD] at hx
            obtain ⟨lam₀, lam_E, lam_c, hlam₀, hlam_E, hlam_c, hsum, hproj, _, _, hPhi1⟩ :=
              hBaseOpenProps i true (B_of i) δ_B x rfl hδ_B (Or.inl hx)
            exact ⟨δ_B, lam₀, lam_E, lam_c, hδ_B, hSlant_i, hlam₀, hlam_E, hlam_c, hsum, hproj, hPhi1⟩
          · rcases List.mem_map.mp hRim with ⟨r, _, rfl⟩
            rw [hm1_eq, hcL_eq, hB_getD] at hx
            obtain ⟨lam₀, lam_E, lam_c, hlam₀, hlam_E, hlam_c, hsum, hproj, _, _, hPhi1, _, _⟩ :=
              hRimOpenProps i true (B_of i) ((1 / 2 - δ_B) • p₀ + (1 / 2 + δ_B) • B_of i)
                δ_B (S_L i) r x (hSL_pos i hi_val) rfl hδ_B rfl (Or.inl hx)
            exact ⟨δ_B, lam₀, lam_E, lam_c, hδ_B, hSlant_i, hlam₀, hlam_E, hlam_c, hsum, hproj, hPhi1⟩
        · exact False.elim (List.not_mem_nil hT)
    have hPairwiseLid : List.Pairwise (fun T₁ T₂ => Disjoint (openTet T₁) (openTet T₂)) lidConeTets := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      rw [Set.disjoint_left]
      intro x hxa hxb
      simp only [lidConeTets, List.length_map, List.getElem_map] at ha hb hxa hxb
      let da := lidTris2D[a]'ha
      let db := lidTris2D[b]'hb
      obtain ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hasum, hxa_eq⟩ := hxa
      obtain ⟨b₀, b₁, b₂, b₃, hb₀, hb₁, hb₂, hb₃, hbsum, hxb_eq⟩ := hxb
      have hx1a : x 1 = a₁ + a₂ + a₃ := by
        rw [hxa_eq]; dsimp only [O₀]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCol1]; ring
      have hx1b : x 1 = b₁ + b₂ + b₃ := by
        rw [hxb_eq]; dsimp only [O₀]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCol1]; ring
      have hx1_pos : 0 < x 1 := by linarith
      have hx1_ne : x 1 ≠ 0 := ne_of_gt hx1_pos
      let q_lid : ℝ × ℝ := p₀ + (x 1)⁻¹ • (cut2cProj02 x - p₀)
      have hq_da : q_lid = (a₁ / x 1) • da.1 + (a₃ / x 1) • da.2.1 + (a₂ / x 1) • da.2.2 := by
        have ha0_eq : a₀ = 1 - x 1 := by linarith
        have hproj_a : cut2cProj02 x = a₀ • p₀ + a₁ • da.1 + a₂ • da.2.2 + a₃ • da.2.1 := by
          rw [hxa_eq]; dsimp only [O₀, da]
          simp only [hProjAdd, hProjSmul, hProjCol]
        dsimp only [q_lid]
        rw [hproj_a, ha0_eq]
        ext <;>
        · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          field_simp [hx1_ne]; ring
      have hq_db : q_lid = (b₁ / x 1) • db.1 + (b₃ / x 1) • db.2.1 + (b₂ / x 1) • db.2.2 := by
        have hb0_eq : b₀ = 1 - x 1 := by linarith
        have hproj_b : cut2cProj02 x = b₀ • p₀ + b₁ • db.1 + b₂ • db.2.2 + b₃ • db.2.1 := by
          rw [hxb_eq]; dsimp only [O₀, db]
          simp only [hProjAdd, hProjSmul, hProjCol]
        dsimp only [q_lid]
        rw [hproj_b, hb0_eq]
        ext <;>
        · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          field_simp [hx1_ne]; ring
      have hin_a : q_lid ∈ interior (triHull2D da) :=
        hTriOpenInt da q_lid (a₁ / x 1) (a₃ / x 1) (a₂ / x 1) (hLidDet da (List.getElem_mem ha))
          (div_pos ha₁ hx1_pos) (div_pos ha₃ hx1_pos) (div_pos ha₂ hx1_pos)
          (by field_simp [hx1_ne]; rw [hx1a]; ring) hq_da
      have hin_b : q_lid ∈ interior (triHull2D db) :=
        hTriOpenInt db q_lid (b₁ / x 1) (b₃ / x 1) (b₂ / x 1) (hLidDet db (List.getElem_mem hb))
          (div_pos hb₁ hx1_pos) (div_pos hb₃ hx1_pos) (div_pos hb₂ hx1_pos)
          (by field_simp [hx1_ne]; rw [hx1b]; ring) hq_db
      exact Set.disjoint_left.mp (hLidDisj ⟨a, ha⟩ ⟨b, hb⟩ (by intro h; exact Nat.ne_of_lt hab (Fin.mk.inj h)))
        hin_a hin_b
    have hPairwiseHalfWall : ∀ (i : Fin k) (side : Bool),
        List.Pairwise (fun T₁ T₂ => Disjoint (openTet T₁) (openTet T₂))
          (if side then wallL_tets i else wallR_tets i) := by
      intro i side
      obtain ⟨_, _, δ_B, hδ_B, hSlant_i⟩ := hSlant i
      have hB_getD : Q.getD i.val p₀ = B_of i := hQ_getD i.val i.isLt
      have hm1_eq : (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q.getD i.val p₀).1,
          mBotZOf (us[i.val]'i.isLt)) = (1 / 2 - δ_B) • p₀ + (1 / 2 + δ_B) • B_of i := by
        rw [hB_getD, ← hSlant_i]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte, wallR_tets]
        split_ifs with hi_val
        · obtain ⟨hprev_lt, hprev_next, hprev_val⟩ := hPrevSpec i hi_val
          let sec : Fin k := ⟨(i.val + k - 1) % k, hprev_lt⟩
          have hE_eq : E_of sec false = B_of i := by
            simp only [E_of, C_of, B_of, sec, Bool.false_eq_true, ↓reduceIte]; congr 1
          have hcR_eq : (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q.getD ((i.val + k - 1) % k) p₀ +
              (1 / 3 : ℝ) • Q.getD i.val p₀ = c_of sec := by
            rw [hQ_getD ((i.val + k - 1) % k) hprev_lt, hB_getD]
            dsimp only [c_of, B_of]; rw [show C_of sec = B_of i from hE_eq]
          have hDetNe : det2D (E_of sec false - p₀) (c_of sec - p₀) ≠ 0 := hHalfDetNe sec false hprev_val
          rw [List.pairwise_cons]
          refine ⟨?_, ?_⟩
          · intro T₂ hT₂
            rcases List.mem_map.mp hT₂ with ⟨r, _, rfl⟩
            rw [Set.disjoint_left]
            intro x hxBase hxRim
            rw [hcR_eq, hB_getD] at hxBase
            rw [hm1_eq, hcR_eq, hB_getD] at hxRim
            obtain ⟨lam₀, lam_E, lam_c, _, _, _, hsum1, hproj1, _, hPhi2_neg, _⟩ :=
              hBaseOpenProps sec false (B_of i) δ_B x hE_eq.symm hδ_B (Or.inr hxBase)
            obtain ⟨lam'₀, lam'_E, lam'_c, _, _, _, hsum2, hproj2, _, hPhi2_pos, _, _, _⟩ :=
              hRimOpenProps sec false (B_of i) ((1 / 2 - δ_B) • p₀ + (1 / 2 + δ_B) • B_of i)
                δ_B (S_R i) r x (hSR_pos i hi_val) hE_eq.symm hδ_B rfl (Or.inr hxRim)
            have ec1 := (hCramer2D p₀ (E_of sec false) (c_of sec) (cut2cProj02 x) lam₀ lam_E lam_c hDetNe hsum1 hproj1).2
            have ec2 := (hCramer2D p₀ (E_of sec false) (c_of sec) (cut2cProj02 x) lam'₀ lam'_E lam'_c hDetNe hsum2 hproj2).2
            have hlamc_eq : lam_c = lam'_c := ec1.trans ec2.symm
            linarith
          · rw [List.pairwise_map, List.pairwise_iff_getElem]
            intro a b ha hb hab
            rw [List.length_finRange] at ha hb
            rw [Set.disjoint_left]
            intro x hxa hxb
            simp only [List.getElem_finRange] at hxa hxb
            rw [hm1_eq, hcR_eq, hB_getD] at hxa hxb
            obtain ⟨lam₀, lam_E, lam_c, _, _, _, hsum1, hproj1, hx1_pos, _, _, _, hlt1⟩ :=
              hRimOpenProps sec false (B_of i) ((1 / 2 - δ_B) • p₀ + (1 / 2 + δ_B) • B_of i)
                δ_B (S_R i) ⟨a, ha⟩ x (hSR_pos i hi_val) hE_eq.symm hδ_B rfl (Or.inr hxa)
            obtain ⟨lam'₀, lam'_E, lam'_c, _, _, _, hsum2, hproj2, _, _, _, hgt2, _⟩ :=
              hRimOpenProps sec false (B_of i) ((1 / 2 - δ_B) • p₀ + (1 / 2 + δ_B) • B_of i)
                δ_B (S_R i) ⟨b, hb⟩ x (hSR_pos i hi_val) hE_eq.symm hδ_B rfl (Or.inr hxb)
            have ec1 := (hCramer2D p₀ (E_of sec false) (c_of sec) (cut2cProj02 x) lam₀ lam_E lam_c hDetNe hsum1 hproj1).2
            have ec2 := (hCramer2D p₀ (E_of sec false) (c_of sec) (cut2cProj02 x) lam'₀ lam'_E lam'_c hDetNe hsum2 hproj2).2
            have hlamc_eq : lam_c = lam'_c := ec1.trans ec2.symm
            have hS_pos : 0 < (S_R i : ℝ) := Nat.cast_pos.mpr (hSR_pos i hi_val)
            have hstep : (((a + 1 : ℕ) : ℝ) / (S_R i : ℝ)) * x 1 ≤ ((b : ℝ) / (S_R i : ℝ)) * x 1 :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (by exact_mod_cast hab) (le_of_lt hS_pos))
                (le_of_lt hx1_pos)
            linarith
        · exact List.Pairwise.nil
      · simp only [↓reduceIte, wallL_tets]
        split_ifs with hi_val
        · have hcL_eq : (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q.getD i.val p₀ +
              (1 / 3 : ℝ) • Q.getD ((i.val + 1) % k) p₀ = c_of i := by
            rw [hB_getD, hQ_getD ((i.val + 1) % k) (Nat.mod_lt _ hk_pos)]
          have hDetNe : det2D (E_of i true - p₀) (c_of i - p₀) ≠ 0 := hHalfDetNe i true hi_val
          rw [List.pairwise_cons]
          refine ⟨?_, ?_⟩
          · intro T₂ hT₂
            rcases List.mem_map.mp hT₂ with ⟨r, _, rfl⟩
            rw [Set.disjoint_left]
            intro x hxBase hxRim
            rw [hcL_eq, hB_getD] at hxBase
            rw [hm1_eq, hcL_eq, hB_getD] at hxRim
            obtain ⟨lam₀, lam_E, lam_c, _, _, _, hsum1, hproj1, _, hPhi2_neg, _⟩ :=
              hBaseOpenProps i true (B_of i) δ_B x rfl hδ_B (Or.inl hxBase)
            obtain ⟨lam'₀, lam'_E, lam'_c, _, _, _, hsum2, hproj2, _, hPhi2_pos, _, _, _⟩ :=
              hRimOpenProps i true (B_of i) ((1 / 2 - δ_B) • p₀ + (1 / 2 + δ_B) • B_of i)
                δ_B (S_L i) r x (hSL_pos i hi_val) rfl hδ_B rfl (Or.inl hxRim)
            have ec1 := (hCramer2D p₀ (E_of i true) (c_of i) (cut2cProj02 x) lam₀ lam_E lam_c hDetNe hsum1 hproj1).2
            have ec2 := (hCramer2D p₀ (E_of i true) (c_of i) (cut2cProj02 x) lam'₀ lam'_E lam'_c hDetNe hsum2 hproj2).2
            have hlamc_eq : lam_c = lam'_c := ec1.trans ec2.symm
            linarith
          · rw [List.pairwise_map, List.pairwise_iff_getElem]
            intro a b ha hb hab
            rw [List.length_finRange] at ha hb
            rw [Set.disjoint_left]
            intro x hxa hxb
            simp only [List.getElem_finRange] at hxa hxb
            rw [hm1_eq, hcL_eq, hB_getD] at hxa hxb
            obtain ⟨lam₀, lam_E, lam_c, _, _, _, hsum1, hproj1, hx1_pos, _, _, _, hlt1⟩ :=
              hRimOpenProps i true (B_of i) ((1 / 2 - δ_B) • p₀ + (1 / 2 + δ_B) • B_of i)
                δ_B (S_L i) ⟨a, ha⟩ x (hSL_pos i hi_val) rfl hδ_B rfl (Or.inl hxa)
            obtain ⟨lam'₀, lam'_E, lam'_c, _, _, _, hsum2, hproj2, _, _, _, hgt2, _⟩ :=
              hRimOpenProps i true (B_of i) ((1 / 2 - δ_B) • p₀ + (1 / 2 + δ_B) • B_of i)
                δ_B (S_L i) ⟨b, hb⟩ x (hSL_pos i hi_val) rfl hδ_B rfl (Or.inl hxb)
            have ec1 := (hCramer2D p₀ (E_of i true) (c_of i) (cut2cProj02 x) lam₀ lam_E lam_c hDetNe hsum1 hproj1).2
            have ec2 := (hCramer2D p₀ (E_of i true) (c_of i) (cut2cProj02 x) lam'₀ lam'_E lam'_c hDetNe hsum2 hproj2).2
            have hlamc_eq : lam_c = lam'_c := ec1.trans ec2.symm
            have hS_pos : 0 < (S_L i : ℝ) := Nat.cast_pos.mpr (hSL_pos i hi_val)
            have hstep : (((a + 1 : ℕ) : ℝ) / (S_L i : ℝ)) * x 1 ≤ ((b : ℝ) / (S_L i : ℝ)) * x 1 :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (by exact_mod_cast hab) (le_of_lt hS_pos))
                (le_of_lt hx1_pos)
            linarith
        · exact List.Pairwise.nil
    have hDisjCrossHalf : ∀ (i₁ i₂ : Fin k) (side₁ side₂ : Bool) (T₁ T₂ : Tet3),
        (i₁, side₁) ≠ (i₂, side₂) →
        (if side₁ then T₁ ∈ wallL_tets i₁ else T₁ ∈ wallR_tets i₁) →
        (if side₂ then T₂ ∈ wallL_tets i₂ else T₂ ∈ wallR_tets i₂) →
        Disjoint (openTet T₁) (openTet T₂) := by
      intro i₁ i₂ side₁ side₂ T₁ T₂ hne hT₁ hT₂
      obtain ⟨sec₁, hsec₁, hrel₁, _, hSum₁⟩ := hWallMemSummary i₁ side₁ T₁ hT₁
      obtain ⟨sec₂, hsec₂, hrel₂, _, hSum₂⟩ := hWallMemSummary i₂ side₂ T₂ hT₂
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨_, lam₀, lam_E, lam_c, _, _, hlam₀, hlam_E, hlam_c, hsum₁, hproj₁, _⟩ := hSum₁ x hx₁
      obtain ⟨_, lam'₀, lam'_E, lam'_c, _, _, hlam'₀, hlam'_E, hlam'_c, hsum₂, hproj₂, _⟩ := hSum₂ x hx₂
      have hq_in2 : cut2cProj02 x ∈ halfHull sec₂ side₂ := by
        dsimp only [halfHull]
        rw [hConv3 p₀ (E_of sec₂ side₂) (c_of sec₂)]
        exact ⟨lam'₀, lam'_E, lam'_c, le_of_lt hlam'₀, le_of_lt hlam'_E, le_of_lt hlam'_c, hsum₂, hproj₂⟩
      obtain ⟨hsec_eq, hside_eq⟩ :=
        hHalfSecExcl sec₁ sec₂ side₁ side₂ (cut2cProj02 x) lam₀ lam_E lam_c
          hsec₁ hsec₂ hlam₀ hlam_E hlam_c hsum₁ hproj₁ hq_in2
      apply hne
      subst hsec_eq hside_eq
      cases side₁
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrel₁ hrel₂
        exact Prod.ext (Fin.ext (hrel₁.symm.trans hrel₂)) rfl
      · simp only [↓reduceIte] at hrel₁ hrel₂
        exact Prod.ext (hrel₁.symm.trans hrel₂) rfl
    have hDisjLidWall : ∀ (T_lid T_wall : Tet3),
        T_lid ∈ lidConeTets →
        T_wall ∈ (List.finRange k).flatMap (fun i => wallR_tets i ++ wallL_tets i) →
        Disjoint (openTet T_lid) (openTet T_wall) := by
      intro T_lid T_wall hLid hWall
      rcases List.mem_map.mp hLid with ⟨d, hd_mem, rfl⟩
      rcases List.mem_flatMap.mp hWall with ⟨i, _, hiWall⟩
      have hSideWall : ∃ side : Bool, if side then T_wall ∈ wallL_tets i else T_wall ∈ wallR_tets i := by
        rcases List.mem_append.mp hiWall with hR | hL
        · exact ⟨false, hR⟩
        · exact ⟨true, hL⟩
      obtain ⟨side, hT_side⟩ := hSideWall
      obtain ⟨sec, hsec_val, hrel, hE_eq, hSumWall⟩ := hWallMemSummary i side T_wall hT_side
      rw [Set.disjoint_left]
      intro x hxLid hxWall
      obtain ⟨δ_E, lam₀, lam_E, lam_c, hδ_E, hm1_slant, hlam₀, hlam_E, hlam_c, hlam_sum, hproj_wall, hPhi1_neg⟩ :=
        hSumWall x hxWall
      obtain ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hasum, hxa_eq⟩ := hxLid
      have hx1 : x 1 = a₁ + a₂ + a₃ := by
        rw [hxa_eq]; dsimp only [O₀]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCol1]; ring
      have hx1_pos : 0 < x 1 := by linarith
      have hx1_lt1 : x 1 < 1 := by linarith
      have hx1_ne : x 1 ≠ 0 := ne_of_gt hx1_pos
      let q_lid : ℝ × ℝ := p₀ + (x 1)⁻¹ • (cut2cProj02 x - p₀)
      have hq_d : q_lid ∈ triHull2D d := by
        rw [triHull2D, hConv3 d.1 d.2.1 d.2.2 q_lid]
        refine ⟨a₁ / x 1, a₃ / x 1, a₂ / x 1,
          div_nonneg (le_of_lt ha₁) (le_of_lt hx1_pos),
          div_nonneg (le_of_lt ha₃) (le_of_lt hx1_pos),
          div_nonneg (le_of_lt ha₂) (le_of_lt hx1_pos),
          by field_simp [hx1_ne]; rw [hx1]; ring, ?_⟩
        have ha0_eq : a₀ = 1 - x 1 := by linarith
        have hproj_x : cut2cProj02 x = a₀ • p₀ + a₁ • d.1 + a₂ • d.2.2 + a₃ • d.2.1 := by
          rw [hxa_eq]; dsimp only [O₀]
          simp only [hProjAdd, hProjSmul, hProjCol]
        dsimp only [q_lid]
        rw [hproj_x, ha0_eq]
        ext <;>
        · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          field_simp [hx1_ne]; ring
      have hq_lidSet : q_lid ∈ cut2cwLidSetP0 p₀ us Q mBotZOf isInt := by
        rw [hLidCover]; exact ⟨d, hd_mem, hq_d⟩
      rcases hq_lidSet with ⟨S', hS'_mem, hq_S'⟩
      simp only [cut2cwLidSectorsP0, List.mem_flatMap, List.mem_finRange, true_and] at hS'_mem
      rcases hS'_mem with ⟨sec', hS'_sec'⟩
      split_ifs at hS'_sec' with hsec'_val
      · rw [hQ_getD sec'.val sec'.isLt, hQ_getD ((sec'.val + 1) % k) (Nat.mod_lt _ hk_pos)] at hS'_sec'
        let idx_of : Bool → Fin k := fun s => if s then sec' else ⟨(sec'.val + 1) % k, Nat.mod_lt _ hk_pos⟩
        have hS'_cases : ∃ (side' : Bool),
            q_lid ∈ convexHull ℝ
              ({p₀, (((p₀.1 + (B_of (idx_of side')).1) / 2), mBotZOf (us[(idx_of side').val]'(idx_of side').isLt)),
                c_of sec'} : Set (ℝ × ℝ)) := by
          rcases List.mem_cons.mp hS'_sec' with rfl | hrest
          · refine ⟨true, ?_⟩
            simpa only [idx_of, ↓reduceIte, triHull2D, B_of, C_of, c_of, k] using hq_S'
          · rcases List.mem_cons.mp hrest with rfl | hnil
            · refine ⟨false, ?_⟩
              rw [triHull2D, hSetSwap23] at hq_S'
              simpa only [idx_of, Bool.false_eq_true, ↓reduceIte, B_of, C_of, c_of, k] using hq_S'
            · exact False.elim (List.not_mem_nil hnil)
        obtain ⟨side', hq_mE'⟩ := hS'_cases
        let idx' : Fin k := idx_of side'
        change q_lid ∈ convexHull ℝ
          ({p₀, (((p₀.1 + (B_of idx').1) / 2), mBotZOf (us[idx'.val]'idx'.isLt)), c_of sec'} : Set (ℝ × ℝ)) at hq_mE'
        obtain ⟨_, _, δ', hδ', hSlant_idx'⟩ := hSlant idx'
        rcases abs_lt.mp hδ' with ⟨hδ'a, hδ'b⟩
        have hE'_eq : B_of idx' = E_of sec' side' := by
          dsimp only [idx', idx_of, E_of, B_of, C_of]; cases side' <;> rfl
        have hmE'_in_half : (((p₀.1 + (B_of idx').1) / 2), mBotZOf (us[idx'.val]'idx'.isLt)) ∈
            halfHull sec' side' := by
          dsimp only [halfHull]
          rw [hConv3 p₀ (E_of sec' side') (c_of sec')]
          refine ⟨1 / 2 - δ', 1 / 2 + δ', 0, by linarith, by linarith, le_rfl, by ring, ?_⟩
          dsimp only [B_of] at hE'_eq
          rw [hSlant_idx', hE'_eq]
          simp only [zero_smul, add_zero]
        have hqlid_in_half : q_lid ∈ halfHull sec' side' := by
          refine convexHull_min ?_ (convex_convexHull ℝ _) hq_mE'
          intro z hz
          rcases hz with rfl | rfl | rfl
          · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
          · exact hmE'_in_half
          · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        have hproj_decomp : cut2cProj02 x = (1 - x 1) • p₀ + (x 1) • q_lid := by
          dsimp only [q_lid]
          ext <;>
          · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
            field_simp [hx1_ne]; ring
        have hproj_in_half : cut2cProj02 x ∈ halfHull sec' side' := by
          rw [hproj_decomp]
          exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Set.mem_insert _ _)) hqlid_in_half
            (by linarith) (le_of_lt hx1_pos) (by ring)
        obtain ⟨hsec_eq, hside_eq⟩ :=
          hHalfSecExcl sec sec' side side' (cut2cProj02 x) lam₀ lam_E lam_c
            hsec_val hsec'_val hlam₀ hlam_E hlam_c hlam_sum hproj_wall hproj_in_half
        have hidx'_eq_i : idx' = i := by
          dsimp only [idx', idx_of]
          subst hsec_eq hside_eq
          cases side
          · simp only [Bool.false_eq_true, ↓reduceIte] at hrel ⊢
            exact Fin.ext hrel
          · simp only [↓reduceIte] at hrel ⊢
            exact hrel
        rw [hidx'_eq_i, ← hsec_eq] at hq_mE'
        obtain ⟨α₀, α_m, α_c, hα₀, hα_m, hα_c, hα_sum, hqlid_eq⟩ :=
          (hConv3 p₀ (((p₀.1 + (B_of i).1) / 2), mBotZOf (us[i.val]'i.isLt)) (c_of sec) q_lid).mp hq_mE'
        have hproj_alt : cut2cProj02 x =
            (1 - x 1 + x 1 * α₀ + x 1 * α_m * (1 / 2 - δ_E)) • p₀ +
            (x 1 * α_m * (1 / 2 + δ_E)) • E_of sec side +
            (x 1 * α_c) • c_of sec := by
          rw [hproj_decomp, hqlid_eq, hm1_slant]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        have halt_sum : (1 - x 1 + x 1 * α₀ + x 1 * α_m * (1 / 2 - δ_E)) +
            (x 1 * α_m * (1 / 2 + δ_E)) + (x 1 * α_c) = 1 := by
          have hα0_eq : α₀ = 1 - α_m - α_c := by linarith
          rw [hα0_eq]; ring
        have hDetNe : det2D (E_of sec side - p₀) (c_of sec - p₀) ≠ 0 := hHalfDetNe sec side hsec_val
        obtain ⟨eE1, ec1⟩ := hCramer2D p₀ (E_of sec side) (c_of sec) (cut2cProj02 x)
          lam₀ lam_E lam_c hDetNe hlam_sum hproj_wall
        obtain ⟨eE2, ec2⟩ := hCramer2D p₀ (E_of sec side) (c_of sec) (cut2cProj02 x)
          _ _ _ hDetNe halt_sum hproj_alt
        have hlamE_eq : lam_E = x 1 * α_m * (1 / 2 + δ_E) := eE1.trans eE2.symm
        have hlamc_eq : lam_c = x 1 * α_c := ec1.trans ec2.symm
        rcases abs_lt.mp hδ_E with ⟨hδEa, hδEb⟩
        have hPhi1_eq : (1 / 2 + δ_E) * (x 1 - lam_c) - lam_E = (1 / 2 + δ_E) * (x 1) * α₀ := by
          rw [hlamE_eq, hlamc_eq]
          have hα0_eq : α₀ = 1 - α_m - α_c := by linarith
          rw [hα0_eq]; ring
        have hPhi1_nonneg : 0 ≤ (1 / 2 + δ_E) * (x 1 - lam_c) - lam_E := by
          rw [hPhi1_eq]
          exact mul_nonneg (mul_nonneg (by linarith) (le_of_lt hx1_pos)) hα₀
        linarith
      · exact False.elim (List.not_mem_nil hS'_sec')
    have hPairwiseWall : List.Pairwise (fun T₁ T₂ => Disjoint (openTet T₁) (openTet T₂))
        ((List.finRange k).flatMap (fun i => wallR_tets i ++ wallL_tets i)) := by
      refine hPairwiseFlatMap ?_ ?_
      · intro i _
        rw [List.pairwise_append]
        refine ⟨hPairwiseHalfWall i false, hPairwiseHalfWall i true, ?_⟩
        intro T₁ hT₁ T₂ hT₂
        exact hDisjCrossHalf i i false true T₁ T₂ (by simp only [ne_eq, Prod.mk.injEq, Bool.false_eq_true, and_false, not_false_eq_true]) hT₁ hT₂
      · rw [List.pairwise_iff_getElem]
        intro a b ha hb hab T₁ hT₁ T₂ hT₂
        rw [List.length_finRange] at ha hb
        simp only [List.getElem_finRange] at hT₁ hT₂
        have hab_ne : (⟨a, ha⟩ : Fin k) ≠ ⟨b, hb⟩ := fun h => Nat.ne_of_lt hab (Fin.mk.inj h)
        rcases List.mem_append.mp hT₁ with hR1 | hL1 <;> rcases List.mem_append.mp hT₂ with hR2 | hL2
        · exact hDisjCrossHalf ⟨a, ha⟩ ⟨b, hb⟩ false false T₁ T₂ (fun h => hab_ne (Prod.mk.inj h).1) hR1 hR2
        · exact hDisjCrossHalf ⟨a, ha⟩ ⟨b, hb⟩ false true T₁ T₂ (fun h => Bool.noConfusion (Prod.mk.inj h).2) hR1 hL2
        · exact hDisjCrossHalf ⟨a, ha⟩ ⟨b, hb⟩ true false T₁ T₂ (fun h => Bool.noConfusion (Prod.mk.inj h).2) hL1 hR2
        · exact hDisjCrossHalf ⟨a, ha⟩ ⟨b, hb⟩ true true T₁ T₂ (fun h => hab_ne (Prod.mk.inj h).1) hL1 hL2
    have hPairwiseAll : List.Pairwise (fun T₁ T₂ => Disjoint (openTet T₁) (openTet T₂)) cupTets' := by
      rw [List.pairwise_append]
      exact ⟨hPairwiseLid, hPairwiseWall, fun a ha b hb => hDisjLidWall a b ha hb⟩
    intro i j hij
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hPairwiseAll) i.val j.val i.isLt j.isLt hlt
    · exact ((List.pairwise_iff_getElem.mp hPairwiseAll) j.val i.val j.isLt i.isLt hgt).symm

  obtain ⟨hDetAll, hCoverEq, hBounds⟩ := hBlocks23
  have hDetCup : ∀ T ∈ cupTets, 0 < tetDet T := fun T hT => hDetAll T (hCupEq' ▸ hT)
  have hConj4 : ∀ T ∈ cupTets,
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      ∀ x : R3,
        (x ∈ polyCellSet (tetCell T) ↔ ∀ j : Fin 4, 0 ≤ cut2cwTetBary T x j) ∧
        x = cut2cwTetBary T x 0 • T.1 + cut2cwTetBary T x 1 • T.2.1 +
            cut2cwTetBary T x 2 • T.2.2.1 + cut2cwTetBary T x 3 • T.2.2.2 := by
    intro T hT
    obtain ⟨hHull, hBary, _⟩ := hTet T (hDetCup T hT)
    exact ⟨hHull, hBary⟩
  have hConj1 : Cyl_u = cut2cSlantedCupModelSet p₀ us Q mBotZOf isInt := by
    rw [← hCoverEq]
    ext x
    dsimp only [Cyl_u]
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨T, hT, hx⟩
      rw [(hConj4 T hT).1] at hx
      exact ⟨T, hCupEq' ▸ hT, hx⟩
    · rintro ⟨T, hT', hx⟩
      have hT : T ∈ cupTets := hCupEq'.symm ▸ hT'
      rw [← (hConj4 T hT).1] at hx
      exact ⟨T, hT, hx⟩
  have hConj2 : ∀ T ∈ cupTets, 0 < tetDet T ∧ ∀ x ∈ polyCellSet (tetCell T),
      x 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 ∧
      |x 2 - p₀.2| < 2 / 9 ∧ (isInt = true → |x 0| < 1 / 8) := by
    intro T hT
    refine ⟨hDetCup T hT, fun x hx => ?_⟩
    have hxCyl : x ∈ Cyl_u := ⟨T, hT, hx⟩
    rw [hConj1] at hxCyl
    exact hBounds x hxCyl
  have hGetEq : ∀ {L₁ L₂ : List Tet3} (h : L₁ = L₂) (m : ℕ) (hm : m < L₁.length),
      L₁[m]'hm = L₂[m]'(h ▸ hm) := by
    rintro _ _ rfl m hm; rfl
  have hConj3 : ∀ i j : Fin cupTets.length, i ≠ j →
      Disjoint (interior (polyCellSet (tetCell (cupTets[i.val]'i.isLt))))
               (interior (polyCellSet (tetCell (cupTets[j.val]'j.isLt)))) := by
    intro i j hij
    let i' : Fin cupTets'.length := ⟨i.val, hCupEq' ▸ i.isLt⟩
    let j' : Fin cupTets'.length := ⟨j.val, hCupEq' ▸ j.isLt⟩
    have hij' : i' ≠ j' := fun h => hij (Fin.ext (Fin.mk.inj h))
    have hDisj' := hDisjOpen i' j' hij'
    have hTi : cupTets[i.val]'i.isLt = cupTets'[i'.val]'i'.isLt := hGetEq hCupEq' i.val i.isLt
    have hTj : cupTets[j.val]'j.isLt = cupTets'[j'.val]'j'.isLt := hGetEq hCupEq' j.val j.isLt
    rw [hTi, hTj]
    have hSub_i : interior (polyCellSet (tetCell (cupTets'[i'.val]'i'.isLt))) ⊆
        openTet (cupTets'[i'.val]'i'.isLt) :=
      fun x hx => (hTet _ (hDetAll _ (List.getElem_mem _))).2.2 x hx
    have hSub_j : interior (polyCellSet (tetCell (cupTets'[j'.val]'j'.isLt))) ⊆
        openTet (cupTets'[j'.val]'j'.isLt) :=
      fun x hx => (hTet _ (hDetAll _ (List.getElem_mem _))).2.2 x hx
    exact Disjoint.mono hSub_i hSub_j hDisj'
  exact ⟨hConj1, hConj2, hConj3, hConj4⟩

