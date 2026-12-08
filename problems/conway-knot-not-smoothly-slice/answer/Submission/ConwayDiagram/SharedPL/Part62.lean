import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem parabola_common_refinement_rel_poly_homeo (hWind : WindingEngineSpec)
    (hMeisters : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
      ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData Q ε tris ∧
        (ε = 1 →
          ∃ (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
            ParabolaHomeoData Q tris uTris Φ)) :
    RelPolyHomeo2DSpec :=
by
  
  have pcr_filtered_comb3 : ∀ {S : Set (ℝ × ℝ)} {p₀ p₁ p₂ : ℝ × ℝ} {w₀ w₁ w₂ : ℝ},
      0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
      (0 < w₀ → p₀ ∈ S) → (0 < w₁ → p₁ ∈ S) → (0 < w₂ → p₂ ∈ S) →
      w₀ • p₀ + w₁ • p₁ + w₂ • p₂ ∈ convexHull ℝ S := by
    clear hWind hMeisters
    intro S p₀ p₁ p₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum hp₀ hp₁ hp₂
    have hConv := convex_convexHull ℝ S
    rcases eq_or_lt_of_le hw₀ with rfl | hw₀_pos
    · simp only [zero_smul, zero_add]
      rw [zero_add] at hsum
      rcases eq_or_lt_of_le hw₁ with rfl | hw₁_pos
      · rw [zero_add] at hsum; subst hsum
        simp only [zero_smul, zero_add, one_smul]
        exact subset_convexHull ℝ S (hp₂ zero_lt_one)
      · rcases eq_or_lt_of_le hw₂ with rfl | hw₂_pos
        · rw [add_zero] at hsum; subst hsum
          simp only [zero_smul, add_zero, one_smul]
          exact subset_convexHull ℝ S (hp₁ zero_lt_one)
        · exact hConv (subset_convexHull ℝ S (hp₁ hw₁_pos))
            (subset_convexHull ℝ S (hp₂ hw₂_pos)) hw₁ hw₂ hsum
    · have hA : p₀ ∈ convexHull ℝ S := subset_convexHull ℝ S (hp₀ hw₀_pos)
      rcases eq_or_lt_of_le (add_nonneg hw₁ hw₂) with h12_zero | h12_pos
      · have hw₁0 : w₁ = 0 := by linarith
        have hw₂0 : w₂ = 0 := by linarith
        have hw₀1 : w₀ = 1 := by linarith
        rw [hw₀1, hw₁0, hw₂0]
        simp only [one_smul, zero_smul, add_zero]
        exact hA
      · have h12_ne : w₁ + w₂ ≠ 0 := ne_of_gt h12_pos
        let q : ℝ × ℝ := (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂
        have hq : q ∈ convexHull ℝ S := by
          rcases eq_or_lt_of_le hw₁ with rfl | hw₁_pos
          · have hw₂_pos : 0 < w₂ := by linarith
            dsimp only [q]
            rw [zero_div, zero_smul, zero_add, zero_add, div_self (ne_of_gt hw₂_pos), one_smul]
            exact subset_convexHull ℝ S (hp₂ hw₂_pos)
          · rcases eq_or_lt_of_le hw₂ with rfl | hw₂_pos
            · dsimp only [q]
              rw [zero_div, zero_smul, add_zero, add_zero, div_self (ne_of_gt hw₁_pos), one_smul]
              exact subset_convexHull ℝ S (hp₁ hw₁_pos)
            · exact hConv (subset_convexHull ℝ S (hp₁ hw₁_pos))
                (subset_convexHull ℝ S (hp₂ hw₂_pos))
                (div_nonneg hw₁ (le_of_lt h12_pos))
                (div_nonneg hw₂ (le_of_lt h12_pos))
                (by field_simp [h12_ne])
        have hEq : w₀ • p₀ + w₁ • p₁ + w₂ • p₂ = w₀ • p₀ + (w₁ + w₂) • q := by
          dsimp only [q]
          ext <;> dsimp <;> field_simp [h12_ne] <;> ring
        rw [hEq]
        exact hConv hA hq hw₀ (le_of_lt h12_pos) (by linarith)

  have pcr_triHull_iff_comb : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (x : ℝ × ℝ),
      x ∈ triHull2D t ↔
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          x = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := by
    clear hWind hMeisters
    intro t x
    constructor
    · intro hx
      have hSub : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆
          {z | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
            z = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2} := by
        rintro z (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by ext <;> simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by ext <;> simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by ext <;> simp⟩
      have hConv : Convex ℝ
          {z | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
            z = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2} := by
        rintro x₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hasum, rfl⟩
          x₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hbsum, rfl⟩ u v hu hv huv
        refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext <;> dsimp <;> ring
      exact convexHull_min hSub hConv hx
    · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
      exact pcr_filtered_comb3 hw₀ hw₁ hw₂ hsum
        (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)

  have pcr_bary_props : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      (∀ x : ℝ × ℝ, pcr_bary0 t x + pcr_bary1 t x + pcr_bary2 t x = 1) ∧
      (∀ x : ℝ × ℝ,
        pcr_bary0 t x • t.1 + pcr_bary1 t x • t.2.1 + pcr_bary2 t x • t.2.2 = x) ∧
      (∀ (x : ℝ × ℝ) (c₀ c₁ c₂ : ℝ), c₀ + c₁ + c₂ = 1 →
        c₀ • t.1 + c₁ • t.2.1 + c₂ • t.2.2 = x →
        pcr_bary0 t x = c₀ ∧ pcr_bary1 t x = c₁ ∧ pcr_bary2 t x = c₂) ∧
      (∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
        pcr_bary0 t (a • x + b • y) = a * pcr_bary0 t x + b * pcr_bary0 t y ∧
        pcr_bary1 t (a • x + b • y) = a * pcr_bary1 t x + b * pcr_bary1 t y ∧
        pcr_bary2 t (a • x + b • y) = a * pcr_bary2 t x + b * pcr_bary2 t y) ∧
      (∀ x : ℝ × ℝ, x ∈ triHull2D t ↔
        0 ≤ pcr_bary0 t x ∧ 0 ≤ pcr_bary1 t x ∧ 0 ≤ pcr_bary2 t x) ∧
      (∀ x ∈ triHull2D t,
        (x ∈ segment ℝ t.1 t.2.1 ↔ pcr_bary2 t x = 0) ∧
        (x ∈ segment ℝ t.2.1 t.2.2 ↔ pcr_bary0 t x = 0) ∧
        (x ∈ segment ℝ t.2.2 t.1 ↔ pcr_bary1 t x = 0)) ∧
      (∀ x : ℝ × ℝ, x ∈ triInt2D t ↔
        0 < pcr_bary0 t x ∧ 0 < pcr_bary1 t x ∧ 0 < pcr_bary2 t x) := by
    clear hWind hMeisters pcr_filtered_comb3
    intro t hD
    let D := det2D (t.2.1 - t.1) (t.2.2 - t.1)
    have hD_ne : D ≠ 0 := ne_of_gt hD
    have hSum : ∀ x : ℝ × ℝ, pcr_bary0 t x + pcr_bary1 t x + pcr_bary2 t x = 1 := by
      intro x; dsimp [pcr_bary0]; ring
    have hRec : ∀ x : ℝ × ℝ,
        pcr_bary0 t x • t.1 + pcr_bary1 t x • t.2.1 + pcr_bary2 t x • t.2.2 = x := by
      intro x
      ext <;> {
        dsimp only [pcr_bary0, pcr_bary1, pcr_bary2,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [show det2D (t.2.1 - t.1) (t.2.2 - t.1) = D from rfl]
        field_simp [hD_ne]
        dsimp [D, det2D]; ring
      }
    have hUniq : ∀ (x : ℝ × ℝ) (c₀ c₁ c₂ : ℝ), c₀ + c₁ + c₂ = 1 →
        c₀ • t.1 + c₁ • t.2.1 + c₂ • t.2.2 = x →
        pcr_bary0 t x = c₀ ∧ pcr_bary1 t x = c₁ ∧ pcr_bary2 t x = c₂ := by
      intro x c₀ c₁ c₂ hcsum hx
      subst hx
      have hc₀ : c₀ = 1 - c₁ - c₂ := by linarith
      subst hc₀
      have hb1 : pcr_bary1 t ((1 - c₁ - c₂) • t.1 + c₁ • t.2.1 + c₂ • t.2.2) = c₁ := by
        unfold pcr_bary1
        rw [show det2D (t.2.1 - t.1) (t.2.2 - t.1) = D from rfl]
        field_simp [hD_ne]
        dsimp [D, det2D]; ring
      have hb2 : pcr_bary2 t ((1 - c₁ - c₂) • t.1 + c₁ • t.2.1 + c₂ • t.2.2) = c₂ := by
        unfold pcr_bary2
        rw [show det2D (t.2.1 - t.1) (t.2.2 - t.1) = D from rfl]
        field_simp [hD_ne]
        dsimp [D, det2D]; ring
      exact ⟨by dsimp [pcr_bary0]; rw [hb1, hb2], hb1, hb2⟩
    have hAff : ∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
        pcr_bary0 t (a • x + b • y) = a * pcr_bary0 t x + b * pcr_bary0 t y ∧
        pcr_bary1 t (a • x + b • y) = a * pcr_bary1 t x + b * pcr_bary1 t y ∧
        pcr_bary2 t (a • x + b • y) = a * pcr_bary2 t x + b * pcr_bary2 t y := by
      intro x y a b hab
      have hb : b = 1 - a := by linarith
      subst hb
      have h1 : pcr_bary1 t (a • x + (1 - a) • y) =
          a * pcr_bary1 t x + (1 - a) * pcr_bary1 t y := by
        unfold pcr_bary1
        rw [show det2D (t.2.1 - t.1) (t.2.2 - t.1) = D from rfl]
        field_simp [hD_ne]
        dsimp [D, det2D]; ring
      have h2 : pcr_bary2 t (a • x + (1 - a) • y) =
          a * pcr_bary2 t x + (1 - a) * pcr_bary2 t y := by
        unfold pcr_bary2
        rw [show det2D (t.2.1 - t.1) (t.2.2 - t.1) = D from rfl]
        field_simp [hD_ne]
        dsimp [D, det2D]; ring
      refine ⟨?_, h1, h2⟩
      dsimp only [pcr_bary0]; rw [h1, h2]; ring
    have hHull : ∀ x : ℝ × ℝ, x ∈ triHull2D t ↔
        0 ≤ pcr_bary0 t x ∧ 0 ≤ pcr_bary1 t x ∧ 0 ≤ pcr_bary2 t x := by
      intro x
      rw [pcr_triHull_iff_comb]
      constructor
      · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, rfl⟩
        obtain ⟨hb0, hb1, hb2⟩ := hUniq _ w₀ w₁ w₂ hwsum rfl
        exact ⟨hb0.symm ▸ hw₀, hb1.symm ▸ hw₁, hb2.symm ▸ hw₂⟩
      · rintro ⟨h0, h1, h2⟩
        exact ⟨pcr_bary0 t x, pcr_bary1 t x, pcr_bary2 t x, h0, h1, h2, hSum x, (hRec x).symm⟩
    have hSegs : ∀ x ∈ triHull2D t,
        (x ∈ segment ℝ t.1 t.2.1 ↔ pcr_bary2 t x = 0) ∧
        (x ∈ segment ℝ t.2.1 t.2.2 ↔ pcr_bary0 t x = 0) ∧
        (x ∈ segment ℝ t.2.2 t.1 ↔ pcr_bary1 t x = 0) := by
      intro x hx
      obtain ⟨hb0, hb1, hb2⟩ := (hHull x).mp hx
      have hstot := hSum x
      refine ⟨?_, ?_, ?_⟩
      · rw [segment_eq_image]
        constructor
        · rintro ⟨θ, _, rfl⟩
          exact (hUniq _ (1 - θ) θ 0 (by ring) (by simp)).2.2
        · intro h2z
          refine ⟨pcr_bary1 t x, ⟨hb1, by linarith⟩, ?_⟩
          calc (1 - pcr_bary1 t x) • t.1 + pcr_bary1 t x • t.2.1
              = pcr_bary0 t x • t.1 + pcr_bary1 t x • t.2.1 + pcr_bary2 t x • t.2.2 := by
                  rw [show 1 - pcr_bary1 t x = pcr_bary0 t x by linarith, h2z, zero_smul, add_zero]
            _ = x := hRec x
      · rw [segment_eq_image]
        constructor
        · rintro ⟨θ, _, rfl⟩
          have heq : (0 : ℝ) • t.1 + (1 - θ) • t.2.1 + θ • t.2.2 = (1 - θ) • t.2.1 + θ • t.2.2 := by
            simp
          exact (hUniq _ 0 (1 - θ) θ (by ring) heq).1
        · intro h0z
          refine ⟨pcr_bary2 t x, ⟨hb2, by linarith⟩, ?_⟩
          calc (1 - pcr_bary2 t x) • t.2.1 + pcr_bary2 t x • t.2.2
              = pcr_bary0 t x • t.1 + pcr_bary1 t x • t.2.1 + pcr_bary2 t x • t.2.2 := by
                  rw [show 1 - pcr_bary2 t x = pcr_bary1 t x by linarith, h0z, zero_smul, zero_add]
            _ = x := hRec x
      · rw [segment_eq_image]
        constructor
        · rintro ⟨θ, _, rfl⟩
          have heq : θ • t.1 + (0 : ℝ) • t.2.1 + (1 - θ) • t.2.2 = (1 - θ) • t.2.2 + θ • t.1 := by
            ext <;> dsimp <;> ring
          exact (hUniq _ θ 0 (1 - θ) (by ring) heq).2.1
        · intro h1z
          refine ⟨pcr_bary0 t x, ⟨hb0, by linarith⟩, ?_⟩
          calc (1 - pcr_bary0 t x) • t.2.2 + pcr_bary0 t x • t.1
              = pcr_bary0 t x • t.1 + pcr_bary1 t x • t.2.1 + pcr_bary2 t x • t.2.2 := by
                  rw [show 1 - pcr_bary0 t x = pcr_bary2 t x by linarith, h1z, zero_smul, add_zero,
                    add_comm]
            _ = x := hRec x
    refine ⟨hSum, hRec, hUniq, hAff, hHull, hSegs, ?_⟩
    intro x
    unfold triInt2D triEdges2D
    constructor
    · rintro ⟨hx, hne⟩
      obtain ⟨hb0, hb1, hb2⟩ := (hHull x).mp hx
      obtain ⟨hs2, hs0, hs1⟩ := hSegs x hx
      refine ⟨lt_of_le_of_ne hb0 ?_, lt_of_le_of_ne hb1 ?_, lt_of_le_of_ne hb2 ?_⟩
      · intro h; exact hne (Or.inl (Or.inr (hs0.mpr h.symm)))
      · intro h; exact hne (Or.inr (hs1.mpr h.symm))
      · intro h; exact hne (Or.inl (Or.inl (hs2.mpr h.symm)))
    · rintro ⟨hb0, hb1, hb2⟩
      have hx : x ∈ triHull2D t := (hHull x).mpr ⟨le_of_lt hb0, le_of_lt hb1, le_of_lt hb2⟩
      obtain ⟨hs2, hs0, hs1⟩ := hSegs x hx
      refine ⟨hx, ?_⟩
      rintro ((hAB | hBC) | hCA)
      · linarith [hs2.mp hAB]
      · linarith [hs0.mp hBC]
      · linarith [hs1.mp hCA]

  have pcr_disj_int_hull : ∀ {t₁ t₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)},
      0 < det2D (t₁.2.1 - t₁.1) (t₁.2.2 - t₁.1) →
      0 < det2D (t₂.2.1 - t₂.1) (t₂.2.2 - t₂.1) →
      Disjoint (triInt2D t₁) (triInt2D t₂) →
      Disjoint (triInt2D t₁) (triHull2D t₂) := by
    clear hWind hMeisters pcr_filtered_comb3 pcr_triHull_iff_comb
    intro t₁ t₂ hD₁ hD₂ hDisj
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨_, _, hUniq₂, hAff₂, hHull₂, _, hInt₂⟩ := pcr_bary_props t₂ hD₂
    obtain ⟨_, _, _, hAff₁, _, _, hInt₁⟩ := pcr_bary_props t₁ hD₁
    obtain ⟨hp10, hp11, hp12⟩ := (hInt₁ p).mp hp₁
    obtain ⟨hp20, hp21, hp22⟩ := (hHull₂ p).mp hp₂
    let g₂ : ℝ × ℝ := (1 / 3 : ℝ) • t₂.1 + (1 / 3 : ℝ) • t₂.2.1 + (1 / 3 : ℝ) • t₂.2.2
    obtain ⟨hg20, hg21, hg22⟩ := hUniq₂ g₂ (1 / 3) (1 / 3) (1 / 3) (by ring) rfl
    let M : ℝ := 1 + |pcr_bary0 t₁ p - pcr_bary0 t₁ g₂| +
      |pcr_bary1 t₁ p - pcr_bary1 t₁ g₂| + |pcr_bary2 t₁ p - pcr_bary2 t₁ g₂|
    have hM_pos : 0 < M := by
      dsimp only [M]
      linarith [abs_nonneg (pcr_bary0 t₁ p - pcr_bary0 t₁ g₂),
        abs_nonneg (pcr_bary1 t₁ p - pcr_bary1 t₁ g₂),
        abs_nonneg (pcr_bary2 t₁ p - pcr_bary2 t₁ g₂)]
    let m_min : ℝ := min (pcr_bary0 t₁ p) (min (pcr_bary1 t₁ p) (pcr_bary2 t₁ p))
    have hm_pos : 0 < m_min := lt_min hp10 (lt_min hp11 hp12)
    let s : ℝ := min (1 / 2) (m_min / (2 * M))
    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hm_pos (by linarith))
    have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hs_le_div : s ≤ m_min / (2 * M) := min_le_right _ _
    have hsM : s * M ≤ m_min / 2 := by
      have := mul_le_mul_of_nonneg_right hs_le_div (le_of_lt hM_pos)
      have hne : (2 * M) ≠ 0 := ne_of_gt (by linarith)
      calc s * M ≤ (m_min / (2 * M)) * M := this
        _ = m_min / 2 := by field_simp [hne]
    let q : ℝ × ℝ := (1 - s) • p + s • g₂
    have hq₁ : q ∈ triInt2D t₁ := by
      rw [hInt₁]
      obtain ⟨ha0, ha1, ha2⟩ := hAff₁ p g₂ (1 - s) s (by ring)
      dsimp only [q]
      rw [ha0, ha1, ha2]
      have hm0 : m_min ≤ pcr_bary0 t₁ p := min_le_left _ _
      have hm1 : m_min ≤ pcr_bary1 t₁ p := le_trans (min_le_right _ _) (min_le_left _ _)
      have hm2 : m_min ≤ pcr_bary2 t₁ p := le_trans (min_le_right _ _) (min_le_right _ _)
      have hd0 : s * (pcr_bary0 t₁ p - pcr_bary0 t₁ g₂) ≤ s * M := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hs_pos)
        dsimp only [M]
        linarith [le_abs_self (pcr_bary0 t₁ p - pcr_bary0 t₁ g₂),
          abs_nonneg (pcr_bary1 t₁ p - pcr_bary1 t₁ g₂),
          abs_nonneg (pcr_bary2 t₁ p - pcr_bary2 t₁ g₂)]
      have hd1 : s * (pcr_bary1 t₁ p - pcr_bary1 t₁ g₂) ≤ s * M := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hs_pos)
        dsimp only [M]
        linarith [abs_nonneg (pcr_bary0 t₁ p - pcr_bary0 t₁ g₂),
          le_abs_self (pcr_bary1 t₁ p - pcr_bary1 t₁ g₂),
          abs_nonneg (pcr_bary2 t₁ p - pcr_bary2 t₁ g₂)]
      have hd2 : s * (pcr_bary2 t₁ p - pcr_bary2 t₁ g₂) ≤ s * M := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hs_pos)
        dsimp only [M]
        linarith [abs_nonneg (pcr_bary0 t₁ p - pcr_bary0 t₁ g₂),
          abs_nonneg (pcr_bary1 t₁ p - pcr_bary1 t₁ g₂),
          le_abs_self (pcr_bary2 t₁ p - pcr_bary2 t₁ g₂)]
      exact ⟨by linarith, by linarith, by linarith⟩
    have hq₂ : q ∈ triInt2D t₂ := by
      rw [hInt₂]
      obtain ⟨hb0, hb1, hb2⟩ := hAff₂ p g₂ (1 - s) s (by ring)
      dsimp only [q]
      rw [hb0, hb1, hb2, hg20, hg21, hg22]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    exact Set.disjoint_left.mp hDisj hq₁ hq₂

  have pcr_ext_vert : ∀ {t s : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)},
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      triHull2D s ⊆ triHull2D t →
      ∀ {V : ℝ × ℝ}, V ∈ pcr_triVerts2D t → V ∈ triHull2D s →
      V ∈ pcr_triVerts2D s := by
    clear hWind hMeisters pcr_filtered_comb3 pcr_disj_int_hull
    intro t s hD hSub V hVt hVs
    obtain ⟨hSum, hRec, hUniq, hAff, hHull, _, _⟩ := pcr_bary_props t hD
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, hVeq⟩ := (pcr_triHull_iff_comb s V).mp hVs
    have hs0 : s.1 ∈ triHull2D t := hSub (subset_convexHull ℝ _ (by simp))
    have hs1 : s.2.1 ∈ triHull2D t := hSub (subset_convexHull ℝ _ (by simp))
    have hs2 : s.2.2 ∈ triHull2D t := hSub (subset_convexHull ℝ _ (by simp))
    have hCoordEq : ∀ (φ : (ℝ × ℝ) → ℝ),
        (∀ z ∈ triHull2D t, φ z ≤ 1 ∧ (φ z = 1 → z = V)) →
        φ V = w₀ * φ s.1 + w₁ * φ s.2.1 + w₂ * φ s.2.2 →
        φ V = 1 → V ∈ pcr_triVerts2D s := by
      intro φ hφ hlin hφV
      have hle0 := (hφ s.1 hs0).1
      have hle1 := (hφ s.2.1 hs1).1
      have hle2 := (hφ s.2.2 hs2).1
      rcases lt_or_eq_of_le hw₀ with hw₀_pos | rfl
      · have h1 : φ s.1 = 1 := by nlinarith
        exact Or.inl ((hφ s.1 hs0).2 h1).symm
      · rcases lt_or_eq_of_le hw₁ with hw₁_pos | rfl
        · have h1 : φ s.2.1 = 1 := by nlinarith
          exact Or.inr (Or.inl ((hφ s.2.1 hs1).2 h1).symm)
        · have hw₂_pos : 0 < w₂ := by linarith
          have h1 : φ s.2.2 = 1 := by nlinarith
          exact Or.inr (Or.inr ((hφ s.2.2 hs2).2 h1).symm)
    have hAff3 : ∀ (φ : (ℝ × ℝ) → ℝ),
        (∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 → φ (a • x + b • y) = a * φ x + b * φ y) →
        φ (w₀ • s.1 + w₁ • s.2.1 + w₂ • s.2.2) = w₀ * φ s.1 + w₁ * φ s.2.1 + w₂ * φ s.2.2 := by
      intro φ haff
      by_cases h12 : w₁ + w₂ = 0
      · have hw₁0 : w₁ = 0 := by linarith
        have hw₂0 : w₂ = 0 := by linarith
        have hw₀1 : w₀ = 1 := by linarith
        rw [hw₀1, hw₁0, hw₂0]; simp
      · let q := (w₁ / (w₁ + w₂)) • s.2.1 + (w₂ / (w₁ + w₂)) • s.2.2
        have hEq : w₀ • s.1 + w₁ • s.2.1 + w₂ • s.2.2 = w₀ • s.1 + (w₁ + w₂) • q := by
          dsimp only [q]; ext <;> dsimp <;> field_simp [h12] <;> ring
        rw [hEq, haff s.1 q w₀ (w₁ + w₂) (by linarith),
          haff s.2.1 s.2.2 (w₁ / (w₁ + w₂)) (w₂ / (w₁ + w₂)) (by field_simp [h12])]
        field_simp [h12]; ring
    rcases hVt with rfl | rfl | rfl
    · refine hCoordEq (pcr_bary0 t) ?_ ?_ (hUniq t.1 1 0 0 (by ring) (by simp)).1
      · intro z hz
        obtain ⟨hb0, hb1, hb2⟩ := (hHull z).mp hz
        have htot := hSum z
        refine ⟨by linarith, fun h1 => ?_⟩
        have hb1z : pcr_bary1 t z = 0 := by linarith
        have hb2z : pcr_bary2 t z = 0 := by linarith
        have hr := hRec z
        rw [h1, hb1z, hb2z] at hr
        simpa using hr.symm
      · rw [hVeq]; exact hAff3 (pcr_bary0 t) (fun x y a b hab => (hAff x y a b hab).1)
    · refine hCoordEq (pcr_bary1 t) ?_ ?_ (hUniq t.2.1 0 1 0 (by ring) (by simp)).2.1
      · intro z hz
        obtain ⟨hb0, hb1, hb2⟩ := (hHull z).mp hz
        have htot := hSum z
        refine ⟨by linarith, fun h1 => ?_⟩
        have hb0z : pcr_bary0 t z = 0 := by linarith
        have hb2z : pcr_bary2 t z = 0 := by linarith
        have hr := hRec z
        rw [hb0z, h1, hb2z] at hr
        simpa using hr.symm
      · rw [hVeq]; exact hAff3 (pcr_bary1 t) (fun x y a b hab => (hAff x y a b hab).2.1)
    · refine hCoordEq (pcr_bary2 t) ?_ ?_ (hUniq t.2.2 0 0 1 (by ring) (by simp)).2.2
      · intro z hz
        obtain ⟨hb0, hb1, hb2⟩ := (hHull z).mp hz
        have htot := hSum z
        refine ⟨by linarith, fun h1 => ?_⟩
        have hb0z : pcr_bary0 t z = 0 := by linarith
        have hb1z : pcr_bary1 t z = 0 := by linarith
        have hr := hRec z
        rw [hb0z, hb1z, h1] at hr
        simpa using hr.symm
      · rw [hVeq]; exact hAff3 (pcr_bary2 t) (fun x y a b hab => (hAff x y a b hab).2.2)

  
  have simple_poly_reverse_orientation_flip : ∀ (hWind : WindingEngineSpec) (Q : List (ℝ × ℝ)),
      IsSimplePoly2D Q →
      IsSimplePoly2D Q.reverse ∧
      polyEdgeSet2D Q.reverse = polyEdgeSet2D Q ∧
      (∀ x : ℝ × ℝ, wRay Q.reverse x = -wRay Q x) ∧
      (∀ tris₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        PolyTriangulationData Q (-1) tris₀ →
        ∃ x₀ ∉ polyEdgeSet2D Q.reverse, wRay Q.reverse x₀ = 1) ∧
      (∀ tris_rev : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        pcr_RelPolyTri1 Q.reverse 1 tris_rev →
        pcr_RelPolyTri1 Q (-1) (tris_rev.map (fun t => (t.1, t.2.2, t.2.1)))) := by
    clear hWind hMeisters pcr_filtered_comb3 pcr_triHull_iff_comb pcr_bary_props
      pcr_disj_int_hull pcr_ext_vert
    intro hWind Q hSimple
    let M : ℕ := Q.length
    have hM3 : 3 ≤ M := hSimple.1
    have hM_pos : 0 < M := by omega
    have hLenRev : Q.reverse.length = M := List.length_reverse
    let π : ℕ → ℕ := fun k => if k + 1 < M then M - 2 - k else M - 1
    have hπ_lt : ∀ k < M, π k < M := by
      intro k hk; dsimp only [π]; split_ifs <;> omega
    have hπ_inv : ∀ k < M, π (π k) = k := by
      intro k hk; dsimp only [π]; split_ifs <;> omega
    have hRevIdx : ∀ (k : ℕ) (hkR : k < Q.reverse.length) (hk1R : (k + 1) % Q.reverse.length < Q.reverse.length),
        have hk : k < M := hLenRev ▸ hkR
        Q.reverse[k]'hkR = Q[(π k + 1) % M]'(Nat.mod_lt _ hM_pos) ∧
        Q.reverse[(k + 1) % Q.reverse.length]'hk1R = Q[π k]'(hπ_lt k hk) := by
      intro k hkR hk1R
      have hk : k < M := hLenRev ▸ hkR
      rw [List.getElem_reverse, List.getElem_reverse]
      by_cases hk1 : k + 1 < M
      · have hπk : π k = M - 2 - k := by simp [π, hk1]
        have hmod1 : (π k + 1) % M = M - 1 - k := by
          rw [hπk]; exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
        have hmod2 : (k + 1) % Q.reverse.length = k + 1 := by
          rw [hLenRev]; exact Nat.mod_eq_of_lt hk1
        refine ⟨?_, ?_⟩
        · congr 1; omega
        · congr 1; omega
      · have hk_eq : k = M - 1 := by omega
        have hπk : π k = M - 1 := by simp [π, hk1]
        have hmod1 : (π k + 1) % M = 0 := by
          rw [hπk, show M - 1 + 1 = M by omega, Nat.mod_self]
        have hmod2 : (k + 1) % Q.reverse.length = 0 := by
          rw [hLenRev, hk_eq, show M - 1 + 1 = M by omega, Nat.mod_self]
        refine ⟨?_, ?_⟩
        · congr 1; omega
        · congr 1; omega
    have hπ_shift : ∀ k < M,
        let j := π ((k + 1) % M)
        (j + 1) % M = π k ∧ (j + 2) % M = (π k + 1) % M := by
      intro k hk
      dsimp only
      by_cases hk2 : k + 2 < M
      · have h1 : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt (by omega)
        have hπ1 : π ((k + 1) % M) = M - 3 - k := by
          rw [h1]; dsimp only [π]; rw [ite_eq_left_iff.mpr (fun h => absurd hk2 h)]; omega
        have hπk : π k = M - 2 - k := by
          dsimp only [π]; exact ite_eq_left_iff.mpr (fun h => absurd (by omega) h)
        rw [hπ1, hπk]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · by_cases hk1 : k + 1 < M
        · have hk_eq : k = M - 2 := by omega
          subst hk_eq
          have h1 : (M - 2 + 1) % M = M - 1 := (Nat.mod_eq_of_lt (by omega)).trans (by omega)
          have hπ1 : π ((M - 2 + 1) % M) = M - 1 := by
            rw [h1]; dsimp only [π]; exact ite_eq_right_iff.mpr (fun h => by omega)
          have hπk : π (M - 2) = 0 := by
            dsimp only [π]; rw [ite_eq_left_iff.mpr (fun h => by omega)]; omega
          rw [hπ1, hπk]
          have hm1 : (M - 1 + 1) % M = 0 := by rw [show M - 1 + 1 = M by omega, Nat.mod_self]
          have hm2 : (M - 1 + 2) % M = 1 := by
            rw [show M - 1 + 2 = 1 + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hm3 : (0 + 1) % M = 1 := Nat.mod_eq_of_lt (by omega)
          exact ⟨hm1, hm2.trans hm3.symm⟩
        · have hk_eq : k = M - 1 := by omega
          subst hk_eq
          have h1 : (M - 1 + 1) % M = 0 := by rw [show M - 1 + 1 = M by omega, Nat.mod_self]
          have hπ1 : π ((M - 1 + 1) % M) = M - 2 := by
            rw [h1]; dsimp only [π]; rw [ite_eq_left_iff.mpr (fun h => by omega)]; omega
          have hπk : π (M - 1) = M - 1 := by
            dsimp only [π]; exact ite_eq_right_iff.mpr (fun h => by omega)
          rw [hπ1, hπk]
          have hm1 : (M - 2 + 1) % M = M - 1 := (Nat.mod_eq_of_lt (by omega)).trans (by omega)
          have hm2 : (M - 2 + 2) % M = 0 := by rw [show M - 2 + 2 = M by omega, Nat.mod_self]
          have hm3 : (M - 1 + 1) % M = 0 := by rw [show M - 1 + 1 = M by omega, Nat.mod_self]
          exact ⟨hm1, hm2.trans hm3.symm⟩
    have hModSuccInj : ∀ u v : ℕ, u < M → v < M → (u + 1) % M = (v + 1) % M → u = v := by
      intro u v hu hv heq
      by_cases hu1 : u + 1 < M <;> by_cases hv1 : v + 1 < M
      · rw [Nat.mod_eq_of_lt hu1, Nat.mod_eq_of_lt hv1] at heq; omega
      · have hv_eq : v + 1 = M := by omega
        rw [Nat.mod_eq_of_lt hu1, hv_eq, Nat.mod_self] at heq; omega
      · have hu_eq : u + 1 = M := by omega
        rw [hu_eq, Nat.mod_self, Nat.mod_eq_of_lt hv1] at heq; omega
      · omega
    have hSegRev : ∀ (k : ℕ) (hkR : k < Q.reverse.length),
        have hk : k < M := hLenRev ▸ hkR
        segment ℝ (Q.reverse[k]'hkR)
          (Q.reverse[(k + 1) % Q.reverse.length]'(Nat.mod_lt _ (by omega))) =
        segment ℝ (Q[π k]'(hπ_lt k hk)) (Q[(π k + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
      intro k hkR
      obtain ⟨h1, h2⟩ := hRevIdx k hkR (Nat.mod_lt _ (by omega))
      rw [h1, h2, segment_symm ℝ]
    have hEdgeEq : polyEdgeSet2D Q.reverse = polyEdgeSet2D Q := by
      ext x
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hx⟩
        rw [hSegRev i.val i.isLt] at hx
        exact ⟨⟨π i.val, hπ_lt i.val (hLenRev ▸ i.isLt)⟩, hx⟩
      · rintro ⟨j, hx⟩
        have hkR : π j.val < Q.reverse.length := by rw [hLenRev]; exact hπ_lt j.val j.isLt
        refine ⟨⟨π j.val, hkR⟩, ?_⟩
        rw [hSegRev (π j.val) hkR]
        have hinv := hπ_inv j.val j.isLt
        have h1 : Q[π (π j.val)]'(hπ_lt (π j.val) (hπ_lt j.val j.isLt)) = Q[j.val]'j.isLt := by
          congr 1
        have h2 : Q[(π (π j.val) + 1) % M]'(Nat.mod_lt _ hM_pos) =
            Q[(j.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) := by
          congr 1; rw [hinv]
        rwa [h1, h2]
    have hSimpRev : IsSimplePoly2D Q.reverse := by
      refine ⟨by rw [hLenRev]; exact hM3, ?_, ?_, ?_⟩
      · intro k
        obtain ⟨h1, h2⟩ := hRevIdx k.val k.isLt (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        rw [h1, h2]
        exact (hSimple.2.1 ⟨π k.val, hπ_lt k.val (hLenRev ▸ k.isLt)⟩).symm
      · intro k
        have hk : k.val < M := hLenRev ▸ k.isLt
        let k1 := (k.val + 1) % Q.reverse.length
        have hk1R : k1 < Q.reverse.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
        have hk1M : k1 = (k.val + 1) % M := congrArg ((k.val + 1) % ·) hLenRev
        have hk2_eq : (k.val + 2) % Q.reverse.length = (k1 + 1) % Q.reverse.length := by
          dsimp [k1]; rw [Nat.mod_add_mod]
        have hSeg1 := hSegRev k.val k.isLt
        have hSeg2_raw := hSegRev k1 hk1R
        have hGet2 : Q.reverse[(k.val + 2) % Q.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            Q.reverse[(k1 + 1) % Q.reverse.length]'(Nat.mod_lt _ (by omega)) := by
          congr 1
        rw [hSeg1, hGet2, hSeg2_raw]
        obtain ⟨hj1, hj2⟩ := hπ_shift k.val hk
        let j := π ((k.val + 1) % M)
        have hj_lt : j < M := hπ_lt _ (Nat.mod_lt _ hM_pos)
        have hπk1 : π k1 = j := by dsimp [j]; rw [hk1M]
        have hA1 : Q[π k.val]'(hπ_lt k.val hk) = Q[(j + 1) % M]'(Nat.mod_lt _ hM_pos) := by
          congr 1; exact hj1.symm
        have hA2 : Q[(π k.val + 1) % M]'(Nat.mod_lt _ hM_pos) =
            Q[(j + 2) % M]'(Nat.mod_lt _ hM_pos) := by
          congr 1; exact hj2.symm
        have hB1 : Q[π k1]'(hπ_lt k1 (hLenRev ▸ hk1R)) = Q[j]'hj_lt := by congr 1
        have hB2 : Q[(π k1 + 1) % M]'(Nat.mod_lt _ hM_pos) =
            Q[(j + 1) % M]'(Nat.mod_lt _ hM_pos) := by
          congr 1; rw [hπk1]
        rw [hA1, hA2, hB1, hB2, Set.inter_comm]
        have hAdj := hSimple.2.2.1 ⟨j, hj_lt⟩
        refine Set.Subset.trans hAdj ?_
        obtain ⟨_, hEnd⟩ := hRevIdx k.val k.isLt hk1R
        have hTargetEq : Q[(j + 1) % M]'(Nat.mod_lt _ hM_pos) = Q.reverse[k1]'hk1R := by
          rw [hEnd]; congr 1
        rw [hTargetEq]
      · intro k₁ k₂ hne h12 h21
        have hk₁ : k₁.val < M := hLenRev ▸ k₁.isLt
        have hk₂ : k₂.val < M := hLenRev ▸ k₂.isLt
        rw [hSegRev k₁.val k₁.isLt, hSegRev k₂.val k₂.isLt]
        refine hSimple.2.2.2 ⟨π k₁.val, hπ_lt k₁.val hk₁⟩ ⟨π k₂.val, hπ_lt k₂.val hk₂⟩ ?_ ?_ ?_
        · intro heq
          have := congrArg π heq
          rw [hπ_inv k₁.val hk₁, hπ_inv k₂.val hk₂] at this
          exact hne this
        · intro heq
          dsimp only at heq
          have hj1 := (hπ_shift k₂.val hk₂).1
          have hmodEq : (π k₁.val + 1) % M = (π ((k₂.val + 1) % M) + 1) % M := heq.trans hj1.symm
          have hπEq := hModSuccInj _ _ (hπ_lt k₁.val hk₁) (hπ_lt _ (Nat.mod_lt _ hM_pos)) hmodEq
          have := congrArg π hπEq
          rw [hπ_inv k₁.val hk₁, hπ_inv _ (Nat.mod_lt _ hM_pos)] at this
          have h21' : (k₂.val + 1) % M ≠ k₁.val :=
            (congrArg ((k₂.val + 1) % ·) hLenRev).symm.trans_ne h21
          exact h21' this.symm
        · intro heq
          dsimp only at heq
          have hj1 := (hπ_shift k₁.val hk₁).1
          have hmodEq : (π k₂.val + 1) % M = (π ((k₁.val + 1) % M) + 1) % M := heq.trans hj1.symm
          have hπEq := hModSuccInj _ _ (hπ_lt k₂.val hk₂) (hπ_lt _ (Nat.mod_lt _ hM_pos)) hmodEq
          have := congrArg π hπEq
          rw [hπ_inv k₂.val hk₂, hπ_inv _ (Nat.mod_lt _ hM_pos)] at this
          have h12' : (k₁.val + 1) % M ≠ k₂.val :=
            (congrArg ((k₁.val + 1) % ·) hLenRev).symm.trans_ne h12
          exact h12' this.symm
    have hwRayRev : ∀ x : ℝ × ℝ, wRay Q.reverse x = -wRay Q x := by
      intro x
      unfold wRay
      rw [← Fin.sum_univ_def, ← Fin.sum_univ_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun (k : Fin Q.reverse.length) _ => ⟨π k.val, hπ_lt k.val (hLenRev ▸ k.isLt)⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro k₁ _ k₂ _ heq
        have hval : π k₁.val = π k₂.val := Fin.mk.inj heq
        have := congrArg π hval
        rw [hπ_inv k₁.val (hLenRev ▸ k₁.isLt), hπ_inv k₂.val (hLenRev ▸ k₂.isLt)] at this
        exact Fin.ext this
      · intro j _
        refine ⟨⟨π j.val, by rw [hLenRev]; exact hπ_lt j.val j.isLt⟩, Finset.mem_univ _, ?_⟩
        exact Fin.ext (hπ_inv j.val j.isLt)
      · intro k _
        obtain ⟨h1, h2⟩ := hRevIdx k.val k.isLt (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        rw [h1, h2]
        exact hWind.1 _ _ x
    refine ⟨hSimpRev, hEdgeEq, hwRayRev, ?_, ?_⟩
    · intro tris₀ hPT₀
      obtain ⟨δ₀, hδ₀, hJump⟩ := hWind.2.2.2.1 Q hSimple ⟨0, hM_pos⟩
      obtain ⟨hp_ne, hm_ne, hdiff⟩ := hJump (δ₀ / 2) (by linarith) (by linarith)
      have hwp := (hPT₀.2.2.2.2.1 _ hp_ne).2
      have hwm := (hPT₀.2.2.2.2.1 _ hm_ne).2
      refine ⟨_, by rw [hEdgeEq]; exact hm_ne, ?_⟩
      rw [hwRayRev]
      omega
    · intro tris_rev hRel
      let sw : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
        fun t => (t.1, t.2.2, t.2.1)
      have hVertsSw : ∀ t, pcr_triVerts2D (sw t) = pcr_triVerts2D t := by
        intro t; ext x; simp only [pcr_triVerts2D, sw, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨by rintro (h | h | h); exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h),
               by rintro (h | h | h); exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩
      have hHullSw : ∀ t, triHull2D (sw t) = triHull2D t := by
        intro t; unfold triHull2D; exact congrArg (convexHull ℝ) (hVertsSw t)
      have hEdgesSw : ∀ t, triEdges2D (sw t) = triEdges2D t := by
        intro t; unfold triEdges2D; dsimp [sw]
        rw [segment_symm ℝ t.1 t.2.2, segment_symm ℝ t.2.2 t.2.1, segment_symm ℝ t.2.1 t.1]
        ext x; simp only [Set.mem_union]
        exact ⟨by rintro ((h | h) | h); exact Or.inr h; exact Or.inl (Or.inr h); exact Or.inl (Or.inl h),
               by rintro ((h | h) | h); exact Or.inr h; exact Or.inl (Or.inr h); exact Or.inl (Or.inl h)⟩
      have hIntSw : ∀ t, triInt2D (sw t) = triInt2D t := by
        intro t; unfold triInt2D; rw [hHullSw t, hEdgesSw t]
      have hUnionSw : (⋃ t ∈ tris_rev.map sw, triHull2D t) = ⋃ t ∈ tris_rev, triHull2D t := by
        ext x
        simp only [Set.mem_iUnion, List.mem_map]
        constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩
          rw [hHullSw] at hx; exact ⟨t, ht, hx⟩
        · rintro ⟨t, ht, hx⟩
          exact ⟨sw t, ⟨t, ht, rfl⟩, (hHullSw t).symm ▸ hx⟩
      obtain ⟨hPTr, hNe_r, hConf_r, hPur_r, hUnsplit_r⟩ := hRel
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨Or.inr rfl, ?_, ?_, ?_, ?_, ?_⟩
        · intro t' ht'
          rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
          obtain ⟨hv1, hv2, hv3, hdet⟩ := hPTr.2.1 t ht
          rw [List.mem_reverse] at hv1 hv2 hv3
          refine ⟨hv1, hv3, hv2, ?_⟩
          have hdet_sw : det2D ((sw t).2.1 - (sw t).1) ((sw t).2.2 - (sw t).1) =
              -det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
            dsimp [sw, det2D]; ring
          rw [hdet_sw]; push_cast at hdet ⊢; linarith
        · rw [List.pairwise_map]
          exact hPTr.2.2.1.imp (fun {t₁ t₂} h => by rwa [hIntSw, hIntSw])
        · change polyEdgeSet2D Q ⊆ ⋃ t ∈ tris_rev.map sw, triHull2D t
          rw [hUnionSw, ← hEdgeEq]
          exact hPTr.2.2.2.1
        · intro x hx
          have hx_rev : x ∉ polyEdgeSet2D Q.reverse := by rwa [hEdgeEq]
          obtain ⟨hiff, hor⟩ := hPTr.2.2.2.2.1 x hx_rev
          have hw := hwRayRev x
          change (x ∈ (⋃ t ∈ tris_rev.map sw, triHull2D t) ↔ wRay Q x = -1) ∧
            (wRay Q x = 0 ∨ wRay Q x = -1)
          rw [hUnionSw, hiff]
          exact ⟨by omega, by omega⟩
        · intro h1; omega
      · intro hNil
        exact hNe_r (List.map_eq_nil_iff.mp hNil)
      · intro d₁ hd₁ d₂ hd₂
        rcases List.mem_map.mp hd₁ with ⟨t₁, ht₁, rfl⟩
        rcases List.mem_map.mp hd₂ with ⟨t₂, ht₂, rfl⟩
        rw [hHullSw, hHullSw, hVertsSw, hVertsSw]
        exact hConf_r t₁ ht₁ t₂ ht₂
      · intro d hd q hq hqhull
        rcases List.mem_map.mp hd with ⟨t, ht, rfl⟩
        rw [hVertsSw]
        rw [hHullSw] at hqhull
        exact hPur_r t ht q (List.mem_reverse.mpr hq) hqhull
      · intro i
        have hkR : π i.val < Q.reverse.length := by rw [hLenRev]; exact hπ_lt i.val i.isLt
        obtain ⟨t, ht, hseg_mem⟩ := hUnsplit_r ⟨π i.val, hkR⟩
        refine ⟨sw t, List.mem_map_of_mem ht, ?_⟩
        have hSegEq : segment ℝ (Q.reverse[π i.val]'hkR)
            (Q.reverse[(π i.val + 1) % Q.reverse.length]'(Nat.mod_lt _ (by omega))) =
            segment ℝ (Q[i.val]'i.isLt)
              (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
          rw [hSegRev (π i.val) hkR]
          have hinv := hπ_inv i.val i.isLt
          have h1 : Q[π (π i.val)]'(hπ_lt (π i.val) (hπ_lt i.val i.isLt)) = Q[i.val]'i.isLt := by
            congr 1
          have h2 : Q[(π (π i.val) + 1) % M]'(Nat.mod_lt _ hM_pos) =
              Q[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) := by
            congr 1; rw [hinv]
          rw [h1, h2]
        rw [hSegEq] at hseg_mem
        dsimp only [sw]
        rw [segment_symm ℝ t.1 t.2.2, segment_symm ℝ t.2.2 t.2.1, segment_symm ℝ t.2.1 t.1]
        rcases hseg_mem with h1 | h2 | h3
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inl h3

  
  have pcr_aff2d_props : ∀ (m00 m01 m10 m11 b0 b1 : ℝ),
      0 < m00 * m11 - m01 * m10 →
      let A := pcr_mkAff2D m00 m01 m10 m11 b0 b1
      let A_inv := pcr_mkAffInv2D m00 m01 m10 m11 b0 b1
      (∀ p : ℝ × ℝ, A p = (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)) ∧
      (∀ p : ℝ × ℝ, A_inv (A p) = p) ∧
      (∀ q : ℝ × ℝ, A (A_inv q) = q) ∧
      Function.Injective A ∧
      (∀ p q r : ℝ × ℝ,
        det2D (A q - A p) (A r - A p) = (m00 * m11 - m01 * m10) * det2D (q - p) (r - p)) ∧
      (∀ u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        A '' triHull2D u = triHull2D (A u.1, A u.2.1, A u.2.2) ∧
        A '' triEdges2D u = triEdges2D (A u.1, A u.2.1, A u.2.2) ∧
        A '' triInt2D u = triInt2D (A u.1, A u.2.1, A u.2.2)) := by
    clear hWind hMeisters pcr_filtered_comb3 pcr_triHull_iff_comb pcr_bary_props
      pcr_disj_int_hull pcr_ext_vert simple_poly_reverse_orientation_flip
    intro m00 m01 m10 m11 b0 b1 hΔ
    let A := pcr_mkAff2D m00 m01 m10 m11 b0 b1
    let A_inv := pcr_mkAffInv2D m00 m01 m10 m11 b0 b1
    let d := m00 * m11 - m01 * m10
    have hd_ne : d ≠ 0 := ne_of_gt hΔ
    have hEval : ∀ p : ℝ × ℝ,
        A p = (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1) := by
      intro p; ext <;> dsimp [A, pcr_mkAff2D, pcr_mkLin2D]
    have hEvalInv : ∀ q : ℝ × ℝ,
        A_inv q = ((m11 / d) * q.1 + (-m01 / d) * q.2 - (m11 * b0 - m01 * b1) / d,
                   (-m10 / d) * q.1 + (m00 / d) * q.2 - (-m10 * b0 + m00 * b1) / d) := by
      intro q; ext <;> dsimp [A_inv, pcr_mkAffInv2D, pcr_mkLin2D, d] <;> ring
    have hLeft : ∀ p : ℝ × ℝ, A_inv (A p) = p := by
      intro p
      rw [hEvalInv, hEval]
      ext <;> { dsimp only; field_simp [hd_ne]; dsimp [d]; ring }
    have hRight : ∀ q : ℝ × ℝ, A (A_inv q) = q := by
      intro q
      rw [hEval, hEvalInv]
      ext <;> { dsimp only; field_simp [hd_ne]; dsimp [d]; ring }
    have hInj : Function.Injective A := Function.LeftInverse.injective hLeft
    have hDet : ∀ p q r : ℝ × ℝ,
        det2D (A q - A p) (A r - A p) = (m00 * m11 - m01 * m10) * det2D (q - p) (r - p) := by
      intro p q r
      rw [hEval p, hEval q, hEval r]
      dsimp [det2D]; ring
    have hSegImg : ∀ x y : ℝ × ℝ, A '' segment ℝ x y = segment ℝ (A x) (A y) := by
      intro x y
      rw [← convexHull_pair, ← convexHull_pair, A.image_convexHull]
      simp
    refine ⟨hEval, hLeft, hRight, hInj, hDet, ?_⟩
    intro u
    have hHullImg : A '' triHull2D u = triHull2D (A u.1, A u.2.1, A u.2.2) := by
      unfold triHull2D
      rw [A.image_convexHull]
      simp
    have hEdImg : A '' triEdges2D u = triEdges2D (A u.1, A u.2.1, A u.2.2) := by
      unfold triEdges2D
      rw [Set.image_union, Set.image_union, hSegImg, hSegImg, hSegImg]
    have hIntImg : A '' triInt2D u = triInt2D (A u.1, A u.2.1, A u.2.2) := by
      unfold triInt2D
      rw [Set.image_sdiff hInj, hHullImg, hEdImg]
    exact ⟨hHullImg, hEdImg, hIntImg⟩

  have pcr_edges_eq_of_verts : ∀ {t₁ t₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)},
      0 < det2D (t₁.2.1 - t₁.1) (t₁.2.2 - t₁.1) →
      0 < det2D (t₂.2.1 - t₂.1) (t₂.2.2 - t₂.1) →
      pcr_triVerts2D t₁ = pcr_triVerts2D t₂ →
      triEdges2D t₁ = triEdges2D t₂ := by
    clear hWind hMeisters pcr_filtered_comb3 pcr_triHull_iff_comb pcr_bary_props
      pcr_disj_int_hull pcr_ext_vert simple_poly_reverse_orientation_flip pcr_aff2d_props
    intro t₁ t₂ hD₁ hD₂ hV
    have hPairCharacterization : ∀ {q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)},
        0 < det2D (q.2.1 - q.1) (q.2.2 - q.1) →
        triEdges2D q = {x | ∃ u ∈ pcr_triVerts2D q, ∃ v ∈ pcr_triVerts2D q,
          u ≠ v ∧ x ∈ segment ℝ u v} := by
      intro q hDq
      have h12 : q.1 ≠ q.2.1 := by
        intro h; rw [h, sub_self] at hDq; simp [det2D] at hDq
      have h23 : q.2.1 ≠ q.2.2 := by
        intro h
        have hd0 : det2D (q.2.1 - q.1) (q.2.2 - q.1) = 0 := by rw [h]; dsimp [det2D]; ring
        linarith
      have h31 : q.2.2 ≠ q.1 := by
        intro h; rw [h, sub_self] at hDq; simp [det2D] at hDq
      ext x
      unfold triEdges2D pcr_triVerts2D
      constructor
      · rintro ((hx | hx) | hx)
        · exact ⟨q.1, by simp, q.2.1, by simp, h12, hx⟩
        · exact ⟨q.2.1, by simp, q.2.2, by simp, h23, hx⟩
        · exact ⟨q.2.2, by simp, q.1, by simp, h31, hx⟩
      · rintro ⟨u, hu, v, hv, huv, hx⟩
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl huv
        · exact Or.inl (Or.inl hx)
        · rw [segment_symm ℝ] at hx; exact Or.inr hx
        · rw [segment_symm ℝ] at hx; exact Or.inl (Or.inl hx)
        · exact absurd rfl huv
        · exact Or.inl (Or.inr hx)
        · exact Or.inr hx
        · rw [segment_symm ℝ] at hx; exact Or.inl (Or.inr hx)
        · exact absurd rfl huv
    rw [hPairCharacterization hD₁, hPairCharacterization hD₂, hV]

  have parabola_poly_ccw_base_complex_and_secants :
      ∀ (Q : List (ℝ × ℝ)) (tris uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Φ : ℝ × ℝ → ℝ × ℝ),
        IsSimplePoly2D Q →
        PolyTriangulationData Q 1 tris →
        ParabolaHomeoData Q tris uTris Φ →
        pcr_RelPolyTri1 Q 1 tris ∧
        pcr_IsParabolaMesh Q.length uTris ∧
        (∀ i : Fin Q.length, ∃ (n_i : ℝ × ℝ) (μ_i : ℝ),
          ∀ p ∈ convexHull ℝ {p | p ∈ parabolaPoly Q.length},
            pcr_planeEval2D n_i μ_i p ≤ 0 ∧
            (pcr_planeEval2D n_i μ_i p = 0 ↔
              p ∈ segment ℝ (pcr_parabolaPt i.val) (pcr_parabolaPt ((i.val + 1) % Q.length)))) ∧
        (∀ v ∈ uTris, ∀ h ∈ pcr_triHalfPlanes2D v, ∀ i : Fin Q.length,
          (pcr_planeEval2D h.1 h.2 (pcr_parabolaPt i.val) ≤ 0 ∧
           pcr_planeEval2D h.1 h.2 (pcr_parabolaPt ((i.val + 1) % Q.length)) ≤ 0) ∨
          (0 ≤ pcr_planeEval2D h.1 h.2 (pcr_parabolaPt i.val) ∧
           0 ≤ pcr_planeEval2D h.1 h.2 (pcr_parabolaPt ((i.val + 1) % Q.length)))) := by
    clear hWind hMeisters simple_poly_reverse_orientation_flip
    intro Q tris uTris Φ hSimple hPT hParab
    let M : ℕ := Q.length
    have hM3 : 3 ≤ M := hSimple.1
    have hM_pos : 0 < M := by omega
    let C : List (ℝ × ℝ) := parabolaPoly M
    let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}
    obtain ⟨hLenUT, hUnionU_raw, hTrisQ, hDetU, hBijΦ, hEdgeΦ, hTriAff, hBdryΦ⟩ := hParab
    have hUnionU : (⋃ u ∈ uTris, triHull2D u) = convC := hUnionU_raw
    have hMemC : ∀ p : ℝ × ℝ, p ∈ C ↔ ∃ r : Fin M, p = pcr_parabolaPt r.val := by
      intro p
      simp [C, parabolaPoly, pcr_parabolaPt, eq_comm]
    have hPtMemC : ∀ r < M, pcr_parabolaPt r ∈ C :=
      fun r hr => (hMemC _).mpr ⟨⟨r, hr⟩, rfl⟩
    have hPtInConv : ∀ r < M, pcr_parabolaPt r ∈ convC :=
      fun r hr => subset_convexHull ℝ _ (hPtMemC r hr)
    have hPtInj : ∀ a b : ℕ, pcr_parabolaPt a = pcr_parabolaPt b → a = b := by
      intro a b h
      exact Nat.cast_inj.mp (congrArg Prod.fst h)
    have hVand : ∀ a b c : ℕ,
        det2D (pcr_parabolaPt b - pcr_parabolaPt a) (pcr_parabolaPt c - pcr_parabolaPt a) =
          ((b : ℝ) - (a : ℝ)) * ((c : ℝ) - (a : ℝ)) * ((c : ℝ) - (b : ℝ)) := by
      intro a b c; dsimp [det2D, pcr_parabolaPt]; ring
    have hNonColC : ∀ {p₁ p₂ p₃ : ℝ × ℝ}, p₁ ∈ C → p₂ ∈ C → p₃ ∈ C →
        det2D (p₂ - p₁) (p₃ - p₁) = 0 → p₂ = p₁ ∨ p₃ = p₁ ∨ p₃ = p₂ := by
      intro p₁ p₂ p₃ hp₁ hp₂ hp₃ hd0
      rcases (hMemC p₁).mp hp₁ with ⟨r₁, rfl⟩
      rcases (hMemC p₂).mp hp₂ with ⟨r₂, rfl⟩
      rcases (hMemC p₃).mp hp₃ with ⟨r₃, rfl⟩
      rw [hVand] at hd0
      rcases mul_eq_zero.mp hd0 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · left; congr 1; exact Nat.cast_inj.mp (sub_eq_zero.mp h1)
        · right; left; congr 1; exact Nat.cast_inj.mp (sub_eq_zero.mp h2)
      · right; right; congr 1; exact Nat.cast_inj.mp (sub_eq_zero.mp h3)
    have hΦ_pt : ∀ r : Fin M, Φ (pcr_parabolaPt r.val) = Q[r.val]'r.isLt := by
      intro r
      have h := hBdryΦ r 0 ⟨le_rfl, zero_le_one⟩
      simpa [pcr_parabolaPt] using h
    have hExtPtC : ∀ m < M, ∀ q ∈ convC,
        2 * (m : ℝ) * q.1 - q.2 ≤ (m : ℝ) ^ 2 ∧
        (2 * (m : ℝ) * q.1 - q.2 = (m : ℝ) ^ 2 → q = pcr_parabolaPt m) := by
      intro m hm
      let E_m : Set (ℝ × ℝ) := {q | 2 * (m : ℝ) * q.1 - q.2 ≤ (m : ℝ) ^ 2 ∧
        (2 * (m : ℝ) * q.1 - q.2 = (m : ℝ) ^ 2 → q = pcr_parabolaPt m)}
      have hSub : {p | p ∈ C} ⊆ E_m := by
        intro p hp
        rcases (hMemC p).mp hp with ⟨r, rfl⟩
        have hid : 2 * (m : ℝ) * (pcr_parabolaPt r.val).1 - (pcr_parabolaPt r.val).2 - (m : ℝ) ^ 2 =
            -((r.val : ℝ) - (m : ℝ)) ^ 2 := by
          dsimp [pcr_parabolaPt]; ring
        refine ⟨by nlinarith [sq_nonneg ((r.val : ℝ) - (m : ℝ))], fun heq => ?_⟩
        have hsq0 : ((r.val : ℝ) - (m : ℝ)) ^ 2 = 0 := by linarith
        have hrm : r.val = m := Nat.cast_inj.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
        rw [hrm]
      have hConv : Convex ℝ E_m := by
        rintro q₁ ⟨hle₁, heq₁⟩ q₂ ⟨hle₂, heq₂⟩ a b ha hb hab
        have hlin : 2 * (m : ℝ) * (a • q₁ + b • q₂).1 - (a • q₁ + b • q₂).2 =
            a * (2 * (m : ℝ) * q₁.1 - q₁.2) + b * (2 * (m : ℝ) * q₂.1 - q₂.2) := by
          dsimp; ring
        refine ⟨by rw [hlin]; nlinarith, fun htop => ?_⟩
        rw [hlin] at htop
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1
          have h2 : 2 * (m : ℝ) * q₂.1 - q₂.2 = (m : ℝ) ^ 2 := by linarith
          rw [heq₂ h2]; simp
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            subst ha1
            have h1 : 2 * (m : ℝ) * q₁.1 - q₁.2 = (m : ℝ) ^ 2 := by linarith
            rw [heq₁ h1]; simp
          · have h1 : 2 * (m : ℝ) * q₁.1 - q₁.2 = (m : ℝ) ^ 2 := by nlinarith
            have h2 : 2 * (m : ℝ) * q₂.1 - q₂.2 = (m : ℝ) ^ 2 := by nlinarith
            rw [heq₁ h1, heq₂ h2, ← add_smul, hab, one_smul]
      exact fun q hq => convexHull_min hSub hConv hq
    have hExpEdge : ∀ i : Fin M, ∃ (n_i : ℝ × ℝ) (μ_i : ℝ),
        ∀ p ∈ convC,
          pcr_planeEval2D n_i μ_i p ≤ 0 ∧
          (pcr_planeEval2D n_i μ_i p = 0 ↔
            p ∈ segment ℝ (pcr_parabolaPt i.val) (pcr_parabolaPt ((i.val + 1) % M))) := by
      intro i
      let j : ℕ := (i.val + 1) % M
      let pair : (ℝ × ℝ) × ℝ :=
        if i.val + 1 < M then
          ((2 * (i.val : ℝ) + 1, -1), (i.val : ℝ) * ((i.val : ℝ) + 1))
        else
          ((-((M - 1 : ℕ) : ℝ), 1), 0)
      let n_i := pair.1
      let μ_i := pair.2
      have hAffL : ∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
          pcr_planeEval2D n_i μ_i (a • x + b • y) =
            a * pcr_planeEval2D n_i μ_i x + b * pcr_planeEval2D n_i μ_i y := by
        intro x y a b hab
        have hb : b = 1 - a := by linarith
        subst hb
        dsimp [pcr_planeEval2D]; ring
      have hEndsZero : pcr_planeEval2D n_i μ_i (pcr_parabolaPt i.val) = 0 ∧
          pcr_planeEval2D n_i μ_i (pcr_parabolaPt j) = 0 := by
        by_cases hi1 : i.val + 1 < M
        · have hj_eq : j = i.val + 1 := Nat.mod_eq_of_lt hi1
          have hn : n_i = (2 * (i.val : ℝ) + 1, -1) := by simp [n_i, pair, hi1]
          have hμ : μ_i = (i.val : ℝ) * ((i.val : ℝ) + 1) := by simp [μ_i, pair, hi1]
          rw [hn, hμ, hj_eq]
          refine ⟨?_, ?_⟩ <;> { dsimp [pcr_planeEval2D, pcr_parabolaPt]; push_cast; ring }
        · have hi_eq : i.val = M - 1 := by omega
          have hj_eq : j = 0 := by
            dsimp [j]; rw [hi_eq, show M - 1 + 1 = M by omega, Nat.mod_self]
          have hn : n_i = (-((M - 1 : ℕ) : ℝ), 1) := by simp [n_i, pair, hi1]
          have hμ : μ_i = 0 := by simp [μ_i, pair, hi1]
          rw [hn, hμ, hi_eq, hj_eq]
          refine ⟨?_, ?_⟩ <;> { dsimp [pcr_planeEval2D, pcr_parabolaPt]; push_cast; ring }
      have hOnC : ∀ r : Fin M,
          pcr_planeEval2D n_i μ_i (pcr_parabolaPt r.val) ≤ 0 ∧
          (pcr_planeEval2D n_i μ_i (pcr_parabolaPt r.val) = 0 → r.val = i.val ∨ r.val = j) := by
        intro r
        by_cases hi1 : i.val + 1 < M
        · have hj_eq : j = i.val + 1 := Nat.mod_eq_of_lt hi1
          have hn : n_i = (2 * (i.val : ℝ) + 1, -1) := by simp [n_i, pair, hi1]
          have hμ : μ_i = (i.val : ℝ) * ((i.val : ℝ) + 1) := by simp [μ_i, pair, hi1]
          have hval : pcr_planeEval2D n_i μ_i (pcr_parabolaPt r.val) =
              -((r.val : ℝ) - (i.val : ℝ)) * ((r.val : ℝ) - ((i.val : ℝ) + 1)) := by
            rw [hn, hμ]; dsimp [pcr_planeEval2D, pcr_parabolaPt]; ring
          rw [hval]
          refine ⟨?_, ?_⟩
          · by_cases hri : r.val ≤ i.val
            · have h1 : (r.val : ℝ) - (i.val : ℝ) ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr hri)
              have h2 : (r.val : ℝ) - ((i.val : ℝ) + 1) ≤ 0 := by linarith
              nlinarith
            · have hri1 : i.val + 1 ≤ r.val := by omega
              have h2 : 0 ≤ (r.val : ℝ) - ((i.val : ℝ) + 1) := by
                have : ((i.val + 1 : ℕ) : ℝ) ≤ (r.val : ℝ) := Nat.cast_le.mpr hri1
                push_cast at this; linarith
              have h1 : 0 ≤ (r.val : ℝ) - (i.val : ℝ) := by linarith
              nlinarith
          · intro hz
            have hmul0 : ((r.val : ℝ) - (i.val : ℝ)) * ((r.val : ℝ) - ((i.val : ℝ) + 1)) = 0 := by
              linarith
            rcases mul_eq_zero.mp hmul0 with h1 | h2
            · exact Or.inl (Nat.cast_inj.mp (sub_eq_zero.mp h1))
            · right
              rw [hj_eq]
              have : (r.val : ℝ) = ((i.val + 1 : ℕ) : ℝ) := by push_cast; linarith
              exact Nat.cast_inj.mp this
        · have hi_eq : i.val = M - 1 := by omega
          have hj_eq : j = 0 := by
            dsimp [j]; rw [hi_eq, show M - 1 + 1 = M by omega, Nat.mod_self]
          have hn : n_i = (-((M - 1 : ℕ) : ℝ), 1) := by simp [n_i, pair, hi1]
          have hμ : μ_i = 0 := by simp [μ_i, pair, hi1]
          have hval : pcr_planeEval2D n_i μ_i (pcr_parabolaPt r.val) =
              (r.val : ℝ) * ((r.val : ℝ) - ((M - 1 : ℕ) : ℝ)) := by
            rw [hn, hμ]; dsimp [pcr_planeEval2D, pcr_parabolaPt]; ring
          rw [hval]
          have hr0 : (0 : ℝ) ≤ (r.val : ℝ) := Nat.cast_nonneg r.val
          have hrM : (r.val : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          refine ⟨mul_nonpos_of_nonneg_of_nonpos hr0 (by linarith), fun hz => ?_⟩
          rcases mul_eq_zero.mp hz with h1 | h2
          · right; rw [hj_eq]; exact Nat.cast_eq_zero.mp h1
          · left; rw [hi_eq]; exact Nat.cast_inj.mp (sub_eq_zero.mp h2)
      let H_i : Set (ℝ × ℝ) := {q | pcr_planeEval2D n_i μ_i q ≤ 0 ∧
        (pcr_planeEval2D n_i μ_i q = 0 →
          q ∈ segment ℝ (pcr_parabolaPt i.val) (pcr_parabolaPt j))}
      have hSubH : {p | p ∈ C} ⊆ H_i := by
        intro p hp
        rcases (hMemC p).mp hp with ⟨r, rfl⟩
        obtain ⟨hle, heq⟩ := hOnC r
        refine ⟨hle, fun hz => ?_⟩
        rcases heq hz with hri | hrj
        · rw [hri]; exact left_mem_segment ℝ _ _
        · rw [hrj]; exact right_mem_segment ℝ _ _
      have hConvH : Convex ℝ H_i := by
        rintro q₁ ⟨hle₁, heq₁⟩ q₂ ⟨hle₂, heq₂⟩ a b ha hb hab
        change pcr_planeEval2D n_i μ_i (a • q₁ + b • q₂) ≤ 0 ∧
          (pcr_planeEval2D n_i μ_i (a • q₁ + b • q₂) = 0 →
            a • q₁ + b • q₂ ∈ segment ℝ (pcr_parabolaPt i.val) (pcr_parabolaPt j))
        rw [hAffL q₁ q₂ a b hab]
        refine ⟨by nlinarith, fun hz => ?_⟩
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1
          simpa using heq₂ (by linarith)
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            subst ha1
            simpa using heq₁ (by linarith)
          · have h1 : pcr_planeEval2D n_i μ_i q₁ = 0 := by nlinarith
            have h2 : pcr_planeEval2D n_i μ_i q₂ = 0 := by nlinarith
            exact convex_segment _ _ (heq₁ h1) (heq₂ h2) ha hb hab
      refine ⟨n_i, μ_i, fun p hp => ?_⟩
      obtain ⟨hle, hmp⟩ := convexHull_min hSubH hConvH hp
      refine ⟨hle, ⟨hmp, fun hseg => ?_⟩⟩
      rw [segment_eq_image] at hseg
      rcases hseg with ⟨θ, _, rfl⟩
      rw [hAffL _ _ (1 - θ) θ (by ring), hEndsZero.1, hEndsZero.2]
      ring
    have hUTrisNe : uTris ≠ [] := by
      intro hNil
      have hp0 : pcr_parabolaPt 0 ∈ convC := hPtInConv 0 hM_pos
      rw [← hUnionU, hNil] at hp0
      simp at hp0
    have hTrisNe : tris ≠ [] := by
      intro hNil
      rw [hNil, List.length_nil] at hLenUT
      exact hUTrisNe (List.eq_nil_of_length_eq_zero hLenUT)
    have hPairData : ∀ (k : ℕ) (hkT : k < tris.length) (hkU : k < uTris.length),
        let u := uTris[k]'hkU
        let t := tris[k]'hkT
        pcr_triVerts2D t = Φ '' pcr_triVerts2D u ∧
        Φ '' triEdges2D u = triEdges2D t ∧
        Φ '' triInt2D u = triInt2D t ∧
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Function.Injective A ∧
          Set.EqOn Φ A (triHull2D u)) ∧
        (∀ w ∈ pcr_triVerts2D u, w ∈ C) := by
      intro k hkT hkU
      let u := uTris[k]'hkU
      let t := tris[k]'hkT
      obtain ⟨hImgHull, m00, m01, m10, m11, b0, b1, hΔ, hEqOnForm⟩ := hTriAff ⟨k, hkT⟩ hkU
      dsimp only at hImgHull hEqOnForm
      obtain ⟨hAEval, _, _, hAInj, hADet, hATri⟩ := pcr_aff2d_props m00 m01 m10 m11 b0 b1 hΔ
      let A := pcr_mkAff2D m00 m01 m10 m11 b0 b1
      obtain ⟨hAHull, hAEd, hAInt⟩ := hATri u
      have hEqΦA : Set.EqOn Φ A (triHull2D u) :=
        fun p hp => (hEqOnForm p hp).trans (hAEval p).symm
      have hDu : 0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) := hDetU u (List.getElem_mem hkU)
      have hDt : 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := (hTrisQ t (List.getElem_mem hkT)).2.2.2
      have hDAu : 0 < det2D (A u.2.1 - A u.1) (A u.2.2 - A u.1) := by
        rw [hADet u.1 u.2.1 u.2.2]; exact mul_pos hΔ hDu
      have hHullEq : triHull2D (A u.1, A u.2.1, A u.2.2) = triHull2D t := by
        rw [← hAHull, ← hEqΦA.image_eq, hImgHull]
      have hVertsEqA : pcr_triVerts2D t = pcr_triVerts2D (A u.1, A u.2.1, A u.2.2) := by
        apply Set.Subset.antisymm
        · intro v hv
          have hv_hull : v ∈ triHull2D (A u.1, A u.2.1, A u.2.2) := by
            rw [hHullEq]; exact subset_convexHull ℝ _ hv
          exact pcr_ext_vert hDt (le_of_eq hHullEq) hv hv_hull
        · intro v hv
          have hv_hull : v ∈ triHull2D t := by
            rw [← hHullEq]; exact subset_convexHull ℝ _ hv
          exact pcr_ext_vert hDAu (le_of_eq hHullEq.symm) hv hv_hull
      have hSubVertsHull : pcr_triVerts2D u ⊆ triHull2D u := subset_convexHull ℝ _
      have hVertsΦ : pcr_triVerts2D t = Φ '' pcr_triVerts2D u := by
        rw [hVertsEqA, (hEqΦA.mono hSubVertsHull).image_eq]
        ext y; simp [pcr_triVerts2D]
      have hEdEqA : triEdges2D (A u.1, A u.2.1, A u.2.2) = triEdges2D t :=
        pcr_edges_eq_of_verts hDAu hDt hVertsEqA.symm
      have hEdΦ : Φ '' triEdges2D u = triEdges2D t := by
        have hSubEd : triEdges2D u ⊆ triHull2D u := by
          rintro x ((hx | hx) | hx)
          · exact (convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hx
          · exact (convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hx
          · exact (convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hx
        rw [(hEqΦA.mono hSubEd).image_eq, hAEd, hEdEqA]
      have hIntΦ : Φ '' triInt2D u = triInt2D t := by
        have hSubInt : triInt2D u ⊆ triHull2D u := fun _ hx => hx.1
        rw [(hEqΦA.mono hSubInt).image_eq, hAInt]
        unfold triInt2D
        rw [hHullEq, hEdEqA]
      refine ⟨hVertsΦ, hEdΦ, hIntΦ, ⟨A, hAInj, hEqΦA⟩, ?_⟩
      intro w hw
      have hw_conv : w ∈ convC := by
        rw [← hUnionU]
        exact Set.mem_biUnion (List.getElem_mem hkU) (hSubVertsHull hw)
      have hΦw_t : Φ w ∈ pcr_triVerts2D t := by
        rw [hVertsΦ]; exact Set.mem_image_of_mem Φ hw
      obtain ⟨hq1, hq2, hq3, _⟩ := hTrisQ t (List.getElem_mem hkT)
      have hΦw_Q : Φ w ∈ Q := by
        rcases hΦw_t with h | h | h
        · rwa [h]
        · rwa [h]
        · rwa [h]
      obtain ⟨m, hm, hQm⟩ := List.mem_iff_getElem.mp hΦw_Q
      have hΦeq : Φ w = Φ (pcr_parabolaPt m) := by
        rw [hΦ_pt ⟨m, hm⟩, hQm]
      have hw_eq : w = pcr_parabolaPt m :=
        hBijΦ.injOn hw_conv (hPtInConv m hm) hΦeq
      rw [hw_eq]
      exact hPtMemC m hm
    have hVertsInC : ∀ u ∈ uTris, ∀ w ∈ pcr_triVerts2D u, w ∈ C := by
      intro u hu w hw
      obtain ⟨k, hkU, rfl⟩ := List.mem_iff_getElem.mp hu
      have hkT : k < tris.length := hLenUT ▸ hkU
      exact (hPairData k hkT hkU).2.2.2.2 w hw
    have hPairwiseU : List.Pairwise (fun u₁ u₂ => Disjoint (triInt2D u₁) (triInt2D u₂)) uTris := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hiT : i < tris.length := hLenUT ▸ hi
      have hjT : j < tris.length := hLenUT ▸ hj
      have hDisjT : Disjoint (triInt2D (tris[i]'hiT)) (triInt2D (tris[j]'hjT)) :=
        (List.pairwise_iff_getElem.mp hPT.2.2.1) i j hiT hjT hij
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hy₁ : Φ x ∈ triInt2D (tris[i]'hiT) := by
        rw [← (hPairData i hiT hi).2.2.1]; exact Set.mem_image_of_mem Φ hx₁
      have hy₂ : Φ x ∈ triInt2D (tris[j]'hjT) := by
        rw [← (hPairData j hjT hj).2.2.1]; exact Set.mem_image_of_mem Φ hx₂
      exact Set.disjoint_left.mp hDisjT hy₁ hy₂
    have hConfU : ∀ u₁ ∈ uTris, ∀ u₂ ∈ uTris,
        triHull2D u₁ ∩ triHull2D u₂ =
          convexHull ℝ (pcr_triVerts2D u₁ ∩ pcr_triVerts2D u₂) := by
      intro u₁ hu₁ u₂ hu₂
      apply Set.Subset.antisymm
      · obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp hu₁
        obtain ⟨k₂, hk₂, rfl⟩ := List.mem_iff_getElem.mp hu₂
        by_cases hkeq : k₁ = k₂
        · subst hkeq
          rw [Set.inter_self, Set.inter_self]
          rfl
        · have hDisjInt : Disjoint (triInt2D (uTris[k₁]'hk₁)) (triInt2D (uTris[k₂]'hk₂)) := by
            rcases lt_or_gt_of_ne hkeq with hlt | hgt
            · exact (List.pairwise_iff_getElem.mp hPairwiseU) k₁ k₂ hk₁ hk₂ hlt
            · exact ((List.pairwise_iff_getElem.mp hPairwiseU) k₂ k₁ hk₂ hk₁ hgt).symm
          let q₁ := uTris[k₁]'hk₁
          let q₂ := uTris[k₂]'hk₂
          have hD₁ : 0 < det2D (q₁.2.1 - q₁.1) (q₁.2.2 - q₁.1) := hDetU q₁ (List.getElem_mem hk₁)
          have hD₂ : 0 < det2D (q₂.2.1 - q₂.1) (q₂.2.2 - q₂.1) := hDetU q₂ (List.getElem_mem hk₂)
          have hDisj12 : Disjoint (triInt2D q₁) (triHull2D q₂) := pcr_disj_int_hull hD₁ hD₂ hDisjInt
          have hDisj21 : Disjoint (triInt2D q₂) (triHull2D q₁) :=
            pcr_disj_int_hull hD₂ hD₁ hDisjInt.symm
          intro p ⟨hp₁, hp₂⟩
          have hp_not_int1 : p ∉ triInt2D q₁ := fun hi => Set.disjoint_left.mp hDisj12 hi hp₂
          have hp_not_int2 : p ∉ triInt2D q₂ := fun hi => Set.disjoint_left.mp hDisj21 hi hp₁
          have hp_ed1 : p ∈ triEdges2D q₁ := by
            by_contra hne; exact hp_not_int1 ⟨hp₁, hne⟩
          have hp_ed2 : p ∈ triEdges2D q₂ := by
            by_contra hne; exact hp_not_int2 ⟨hp₂, hne⟩
          have hEdgeDecomp : ∀ (q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
              0 < det2D (q.2.1 - q.1) (q.2.2 - q.1) →
              ∀ z ∈ triEdges2D q,
                ∃ (X Y Z : ℝ × ℝ) (φX φY φZ : (ℝ × ℝ) → ℝ),
                  X ∈ pcr_triVerts2D q ∧ Y ∈ pcr_triVerts2D q ∧ Z ∈ pcr_triVerts2D q ∧
                  X ≠ Y ∧ z ∈ segment ℝ X Y ∧
                  (∀ x : ℝ × ℝ, x ∈ triInt2D q ↔ 0 < φX x ∧ 0 < φY x ∧ 0 < φZ x) ∧
                  (∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
                    φX (a • x + b • y) = a * φX x + b * φX y ∧
                    φY (a • x + b • y) = a * φY x + b * φY y ∧
                    φZ (a • x + b • y) = a * φZ x + b * φZ y) ∧
                  φX X = 1 ∧ φY X = 0 ∧ φZ X = 0 ∧
                  φX Y = 0 ∧ φY Y = 1 ∧ φZ Y = 0 ∧
                  (∀ x : ℝ × ℝ, φZ x = 0 → det2D (Y - X) (x - X) = 0) := by
            intro q hDq z hz
            obtain ⟨_, _, hUniq, hAff, _, _, hInt⟩ := pcr_bary_props q hDq
            have hDq_ne : det2D (q.2.1 - q.1) (q.2.2 - q.1) ≠ 0 := ne_of_gt hDq
            have h12 : q.1 ≠ q.2.1 := fun h => by rw [h, sub_self] at hDq; simp [det2D] at hDq
            have h23 : q.2.1 ≠ q.2.2 := fun h => by
              have : det2D (q.2.1 - q.1) (q.2.2 - q.1) = 0 := by rw [h]; dsimp [det2D]; ring
              linarith
            have h31 : q.2.2 ≠ q.1 := fun h => by rw [h, sub_self] at hDq; simp [det2D] at hDq
            obtain ⟨hA0, hA1, hA2⟩ := hUniq q.1 1 0 0 (by ring) (by simp)
            obtain ⟨hB0, hB1, hB2⟩ := hUniq q.2.1 0 1 0 (by ring) (by simp)
            obtain ⟨hC0, hC1, hC2⟩ := hUniq q.2.2 0 0 1 (by ring) (by simp)
            rcases hz with (hzAB | hzBC) | hzCA
            · refine ⟨q.1, q.2.1, q.2.2, pcr_bary0 q, pcr_bary1 q, pcr_bary2 q,
                by simp [pcr_triVerts2D], by simp [pcr_triVerts2D], by simp [pcr_triVerts2D],
                h12, hzAB, hInt, hAff, hA0, hA1, hA2, hB0, hB1, hB2, ?_⟩
              intro x hx0
              exact (div_eq_zero_iff.mp hx0).resolve_right hDq_ne
            · refine ⟨q.2.1, q.2.2, q.1, pcr_bary1 q, pcr_bary2 q, pcr_bary0 q,
                by simp [pcr_triVerts2D], by simp [pcr_triVerts2D], by simp [pcr_triVerts2D],
                h23, hzBC,
                fun x => by rw [hInt x]; exact ⟨fun ⟨h0, h1, h2⟩ => ⟨h1, h2, h0⟩, fun ⟨h1, h2, h0⟩ => ⟨h0, h1, h2⟩⟩,
                fun x y a b hab => by obtain ⟨e0, e1, e2⟩ := hAff x y a b hab; exact ⟨e1, e2, e0⟩,
                hB1, hB2, hB0, hC1, hC2, hC0, ?_⟩
              intro x hx0
              dsimp only [pcr_bary0, pcr_bary1, pcr_bary2] at hx0
              have hmul : det2D (q.2.1 - q.1) (q.2.2 - q.1) -
                  det2D (x - q.1) (q.2.2 - q.1) - det2D (q.2.1 - q.1) (x - q.1) = 0 := by
                have h := congrArg (· * det2D (q.2.1 - q.1) (q.2.2 - q.1)) hx0
                rwa [sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hDq_ne,
                  div_mul_cancel₀ _ hDq_ne, zero_mul] at h
              have hid : det2D (q.2.2 - q.2.1) (x - q.2.1) =
                  det2D (q.2.1 - q.1) (q.2.2 - q.1) -
                  det2D (x - q.1) (q.2.2 - q.1) - det2D (q.2.1 - q.1) (x - q.1) := by
                dsimp [det2D]; ring
              rw [hid, hmul]
            · refine ⟨q.2.2, q.1, q.2.1, pcr_bary2 q, pcr_bary0 q, pcr_bary1 q,
                by simp [pcr_triVerts2D], by simp [pcr_triVerts2D], by simp [pcr_triVerts2D],
                h31, hzCA,
                fun x => by rw [hInt x]; exact ⟨fun ⟨h0, h1, h2⟩ => ⟨h2, h0, h1⟩, fun ⟨h2, h0, h1⟩ => ⟨h0, h1, h2⟩⟩,
                fun x y a b hab => by obtain ⟨e0, e1, e2⟩ := hAff x y a b hab; exact ⟨e2, e0, e1⟩,
                hC2, hC0, hC1, hA2, hA0, hA1, ?_⟩
              intro x hx0
              have h0 := (div_eq_zero_iff.mp hx0).resolve_right hDq_ne
              have hid : det2D (q.1 - q.2.2) (x - q.2.2) = det2D (x - q.1) (q.2.2 - q.1) := by
                dsimp [det2D]; ring
              rw [hid, h0]
          obtain ⟨X₁, Y₁, Z₁, φX, φY, φZ, hX₁v, hY₁v, _, hX₁Y₁, hpSeg₁, hIntφ, hAffφ,
            hXX, hYX, hZX, hXY, hYY, hZY, hZdet⟩ := hEdgeDecomp q₁ hD₁ p hp_ed1
          obtain ⟨X₂, Y₂, _, _, _, _, hX₂v, hY₂v, _, hX₂Y₂, hpSeg₂, _, _,
            _, _, _, _, _, _, _⟩ := hEdgeDecomp q₂ hD₂ p hp_ed2
          have hX₁C : X₁ ∈ C := hVertsInC q₁ (List.getElem_mem hk₁) X₁ hX₁v
          have hY₁C : Y₁ ∈ C := hVertsInC q₁ (List.getElem_mem hk₁) Y₁ hY₁v
          have hX₂C : X₂ ∈ C := hVertsInC q₂ (List.getElem_mem hk₂) X₂ hX₂v
          have hY₂C : Y₂ ∈ C := hVertsInC q₂ (List.getElem_mem hk₂) Y₂ hY₂v
          have hPtOnSegC : ∀ {W A B : ℝ × ℝ}, W ∈ C → A ∈ C → B ∈ C → W ∈ segment ℝ A B →
              W = A ∨ W = B := by
            intro W A B hWC hAC hBC hseg
            rw [segment_eq_image] at hseg
            rcases hseg with ⟨θ, _, rfl⟩
            have hd0 : det2D (B - A) (((1 - θ) • A + θ • B) - A) = 0 := by
              dsimp [det2D]; ring
            rcases hNonColC hAC hBC hWC hd0 with hBA | hWA | hWB
            · right; rw [hBA]; ext <;> dsimp <;> ring
            · exact Or.inl hWA
            · exact Or.inr hWB
          rw [segment_eq_image] at hpSeg₁
          rcases hpSeg₁ with ⟨θ₁, ⟨hθ₁0, hθ₁1⟩, hp_eq1⟩
          rcases eq_or_lt_of_le hθ₁0 with rfl | hθ₁_pos
          · have hpX₁ : p = X₁ := by rw [← hp_eq1]; simp
            subst hpX₁
            rcases hPtOnSegC hX₁C hX₂C hY₂C hpSeg₂ with rfl | rfl
            · exact subset_convexHull ℝ _ ⟨hX₁v, hX₂v⟩
            · exact subset_convexHull ℝ _ ⟨hX₁v, hY₂v⟩
          · rcases eq_or_lt_of_le hθ₁1 with rfl | hθ₁_lt1
            · have hpY₁ : p = Y₁ := by rw [← hp_eq1]; simp
              subst hpY₁
              rcases hPtOnSegC hY₁C hX₂C hY₂C hpSeg₂ with rfl | rfl
              · exact subset_convexHull ℝ _ ⟨hY₁v, hX₂v⟩
              · exact subset_convexHull ℝ _ ⟨hY₁v, hY₂v⟩
            · rw [segment_eq_image] at hpSeg₂
              rcases hpSeg₂ with ⟨θ₂, ⟨hθ₂0, hθ₂1⟩, hp_eq2⟩
              rcases eq_or_lt_of_le hθ₂0 with rfl | hθ₂_pos
              · have hpX₂ : p = X₂ := by rw [← hp_eq2]; simp
                subst hpX₂
                have hpSeg₁' : p ∈ segment ℝ X₁ Y₁ := by
                  rw [segment_eq_image]; exact ⟨θ₁, ⟨le_of_lt hθ₁_pos, le_of_lt hθ₁_lt1⟩, hp_eq1⟩
                rcases hPtOnSegC hX₂C hX₁C hY₁C hpSeg₁' with rfl | rfl
                · exact subset_convexHull ℝ _ ⟨hX₁v, hX₂v⟩
                · exact subset_convexHull ℝ _ ⟨hY₁v, hX₂v⟩
              · rcases eq_or_lt_of_le hθ₂1 with rfl | hθ₂_lt1
                · have hpY₂ : p = Y₂ := by rw [← hp_eq2]; simp
                  subst hpY₂
                  have hpSeg₁' : p ∈ segment ℝ X₁ Y₁ := by
                    rw [segment_eq_image]; exact ⟨θ₁, ⟨le_of_lt hθ₁_pos, le_of_lt hθ₁_lt1⟩, hp_eq1⟩
                  rcases hPtOnSegC hY₂C hX₁C hY₁C hpSeg₁' with rfl | rfl
                  · exact subset_convexHull ℝ _ ⟨hX₁v, hY₂v⟩
                  · exact subset_convexHull ℝ _ ⟨hY₁v, hY₂v⟩
                · by_cases hSamePair : (X₁ = X₂ ∧ Y₁ = Y₂) ∨ (X₁ = Y₂ ∧ Y₁ = X₂)
                  · have hX₁_in : X₁ ∈ pcr_triVerts2D q₁ ∩ pcr_triVerts2D q₂ := by
                      rcases hSamePair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact ⟨hX₁v, hX₂v⟩
                      · exact ⟨hX₁v, hY₂v⟩
                    have hY₁_in : Y₁ ∈ pcr_triVerts2D q₁ ∩ pcr_triVerts2D q₂ := by
                      rcases hSamePair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact ⟨hY₁v, hY₂v⟩
                      · exact ⟨hY₁v, hX₂v⟩
                    rw [← hp_eq1]
                    exact (convex_convexHull ℝ _ (subset_convexHull ℝ _ hX₁_in)
                      (subset_convexHull ℝ _ hY₁_in) (by linarith) (le_of_lt hθ₁_pos) (by ring))
                  · exfalso
                    have hφXp : φX p = 1 - θ₁ := by
                      rw [← hp_eq1, (hAffφ X₁ Y₁ (1 - θ₁) θ₁ (by ring)).1, hXX, hXY]; ring
                    have hφYp : φY p = θ₁ := by
                      rw [← hp_eq1, (hAffφ X₁ Y₁ (1 - θ₁) θ₁ (by ring)).2.1, hYX, hYY]; ring
                    have hφZp : φZ p = 0 := by
                      rw [← hp_eq1, (hAffφ X₁ Y₁ (1 - θ₁) θ₁ (by ring)).2.2, hZX, hZY]; ring
                    have hφZp2 : (1 - θ₂) * φZ X₂ + θ₂ * φZ Y₂ = 0 := by
                      have := (hAffφ X₂ Y₂ (1 - θ₂) θ₂ (by ring)).2.2
                      dsimp only at hp_eq2
                      rw [hp_eq2, hφZp] at this
                      exact this.symm
                    have hNotBothZero : ¬ (φZ X₂ = 0 ∧ φZ Y₂ = 0) := by
                      rintro ⟨hzX₂, hzY₂⟩
                      have hdX₂ := hZdet X₂ hzX₂
                      have hdY₂ := hZdet Y₂ hzY₂
                      have hX₂_1 : X₂ = X₁ ∨ X₂ = Y₁ := by
                        rcases hNonColC hX₁C hY₁C hX₂C hdX₂ with hYX | hXX | hXY
                        · exact absurd hYX.symm hX₁Y₁
                        · exact Or.inl hXX
                        · exact Or.inr hXY
                      have hY₂_1 : Y₂ = X₁ ∨ Y₂ = Y₁ := by
                        rcases hNonColC hX₁C hY₁C hY₂C hdY₂ with hYX | hYX1 | hYY
                        · exact absurd hYX.symm hX₁Y₁
                        · exact Or.inl hYX1
                        · exact Or.inr hYY
                      rcases hX₂_1 with rfl | rfl <;> rcases hY₂_1 with rfl | rfl
                      · exact hX₂Y₂ rfl
                      · exact hSamePair (Or.inl ⟨rfl, rfl⟩)
                      · exact hSamePair (Or.inr ⟨rfl, rfl⟩)
                      · exact hX₂Y₂ rfl
                    have hExistsPos : ∃ W₂ ∈ pcr_triVerts2D q₂, 0 < φZ W₂ := by
                      by_cases hposX : 0 < φZ X₂
                      · exact ⟨X₂, hX₂v, hposX⟩
                      · have hposY : 0 < φZ Y₂ := by
                          by_contra hnpY
                          have hleX : φZ X₂ ≤ 0 := not_lt.mp hposX
                          have hleY : φZ Y₂ ≤ 0 := not_lt.mp hnpY
                          exact hNotBothZero ⟨by nlinarith, by nlinarith⟩
                        exact ⟨Y₂, hY₂v, hposY⟩
                    obtain ⟨W₂, hW₂v, hφZW₂⟩ := hExistsPos
                    have hW₂_hull : W₂ ∈ triHull2D q₂ := subset_convexHull ℝ _ hW₂v
                    let M_b : ℝ := 1 + |φX p - φX W₂| + |φY p - φY W₂|
                    have hMb_pos : 0 < M_b := by
                      dsimp [M_b]; linarith [abs_nonneg (φX p - φX W₂), abs_nonneg (φY p - φY W₂)]
                    let m_p : ℝ := min (1 - θ₁) θ₁
                    have hmp_pos : 0 < m_p := lt_min (by linarith) hθ₁_pos
                    let s : ℝ := min (1 / 2) (m_p / (2 * M_b))
                    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hmp_pos (by linarith))
                    have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
                    have hsMb : s * M_b ≤ m_p / 2 := by
                      have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (m_p / (2 * M_b)))
                        (le_of_lt hMb_pos)
                      have hne : (2 * M_b) ≠ 0 := ne_of_gt (by linarith)
                      calc s * M_b ≤ (m_p / (2 * M_b)) * M_b := this
                        _ = m_p / 2 := by field_simp [hne]
                    let z_pert : ℝ × ℝ := (1 - s) • p + s • W₂
                    have hz_in2 : z_pert ∈ triHull2D q₂ :=
                      (convex_convexHull ℝ _) hp₂ hW₂_hull (by linarith) (le_of_lt hs_pos) (by ring)
                    have hz_int1 : z_pert ∈ triInt2D q₁ := by
                      rw [hIntφ]
                      obtain ⟨eaX, eaY, eaZ⟩ := hAffφ p W₂ (1 - s) s (by ring)
                      dsimp only [z_pert]
                      rw [eaX, eaY, eaZ, hφXp, hφYp, hφZp]
                      have hdX : s * (1 - θ₁ - φX W₂) ≤ s * M_b := by
                        apply mul_le_mul_of_nonneg_left _ (le_of_lt hs_pos)
                        dsimp [M_b]; rw [← hφXp]
                        linarith [le_abs_self (φX p - φX W₂), abs_nonneg (φY p - φY W₂)]
                      have hdY : s * (θ₁ - φY W₂) ≤ s * M_b := by
                        apply mul_le_mul_of_nonneg_left _ (le_of_lt hs_pos)
                        dsimp [M_b]; rw [← hφYp]
                        linarith [abs_nonneg (φX p - φX W₂), le_abs_self (φY p - φY W₂)]
                      exact ⟨by linarith [min_le_left (1 - θ₁) θ₁],
                             by linarith [min_le_right (1 - θ₁) θ₁],
                             by nlinarith⟩
                    exact Set.disjoint_left.mp hDisj12 hz_int1 hz_in2
      · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right)
    have hConfTris : ∀ t₁ ∈ tris, ∀ t₂ ∈ tris,
        triHull2D t₁ ∩ triHull2D t₂ =
          convexHull ℝ (pcr_triVerts2D t₁ ∩ pcr_triVerts2D t₂) := by
      intro t₁ ht₁ t₂ ht₂
      obtain ⟨k₁, hk₁T, rfl⟩ := List.mem_iff_getElem.mp ht₁
      obtain ⟨k₂, hk₂T, rfl⟩ := List.mem_iff_getElem.mp ht₂
      have hk₁U : k₁ < uTris.length := hLenUT.symm ▸ hk₁T
      have hk₂U : k₂ < uTris.length := hLenUT.symm ▸ hk₂T
      let u₁ := uTris[k₁]'hk₁U
      let u₂ := uTris[k₂]'hk₂U
      obtain ⟨hV₁, _, _, ⟨A₁, _, hEqA₁⟩, _⟩ := hPairData k₁ hk₁T hk₁U
      obtain ⟨hV₂, _, _, _, _⟩ := hPairData k₂ hk₂T hk₂U
      have hHull₁ : triHull2D (tris[k₁]'hk₁T) = Φ '' triHull2D u₁ :=
        (hTriAff ⟨k₁, hk₁T⟩ hk₁U).1.symm
      have hHull₂ : triHull2D (tris[k₂]'hk₂T) = Φ '' triHull2D u₂ :=
        (hTriAff ⟨k₂, hk₂T⟩ hk₂U).1.symm
      have hSubU₁ : triHull2D u₁ ⊆ convC := by
        rw [← hUnionU]; exact Set.subset_biUnion_of_mem (List.getElem_mem hk₁U)
      have hSubU₂ : triHull2D u₂ ⊆ convC := by
        rw [← hUnionU]; exact Set.subset_biUnion_of_mem (List.getElem_mem hk₂U)
      rw [hHull₁, hHull₂, ← hBijΦ.injOn.image_inter hSubU₁ hSubU₂,
        hConfU u₁ (List.getElem_mem hk₁U) u₂ (List.getElem_mem hk₂U)]
      have hSubInterHull : convexHull ℝ (pcr_triVerts2D u₁ ∩ pcr_triVerts2D u₂) ⊆ triHull2D u₁ :=
        convexHull_mono Set.inter_subset_left
      have hSubInterVerts : pcr_triVerts2D u₁ ∩ pcr_triVerts2D u₂ ⊆ triHull2D u₁ :=
        Set.Subset.trans Set.inter_subset_left (subset_convexHull ℝ _)
      have hInjΦ : Set.InjOn Φ convC := hBijΦ.injOn
      rw [(hEqA₁.mono hSubInterHull).image_eq, A₁.image_convexHull,
        ← (hEqA₁.mono hSubInterVerts).image_eq,
        hInjΦ.image_inter (Set.Subset.trans (subset_convexHull ℝ (pcr_triVerts2D u₁)) hSubU₁)
          (Set.Subset.trans (subset_convexHull ℝ (pcr_triVerts2D u₂)) hSubU₂),
        ← hV₁, ← hV₂]
    have hPurityTris : ∀ t ∈ tris, ∀ q ∈ Q, q ∈ triHull2D t → q ∈ pcr_triVerts2D t := by
      intro t ht q hq hqhull
      obtain ⟨k, hkT, rfl⟩ := List.mem_iff_getElem.mp ht
      have hkU : k < uTris.length := hLenUT.symm ▸ hkT
      let u := uTris[k]'hkU
      obtain ⟨hV, _, _, _, _⟩ := hPairData k hkT hkU
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hq
      have hHullEq : triHull2D (tris[k]'hkT) = Φ '' triHull2D u :=
        (hTriAff ⟨k, hkT⟩ hkU).1.symm
      rw [hHullEq] at hqhull
      rcases hqhull with ⟨p, hp_u, hp_eq⟩
      have hp_conv : p ∈ convC := by
        rw [← hUnionU]; exact Set.mem_biUnion (List.getElem_mem hkU) hp_u
      have hpeqC : p = pcr_parabolaPt m :=
        hBijΦ.injOn hp_conv (hPtInConv m hm) (hp_eq.trans (hΦ_pt ⟨m, hm⟩).symm)
      subst hpeqC
      obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, hcomb⟩ :=
        (pcr_triHull_iff_comb u (pcr_parabolaPt m)).mp hp_u
      have hu0_c : u.1 ∈ convC := by
        rw [← hUnionU]; exact Set.mem_biUnion (List.getElem_mem hkU) (subset_convexHull ℝ _ (by simp [u]))
      have hu1_c : u.2.1 ∈ convC := by
        rw [← hUnionU]; exact Set.mem_biUnion (List.getElem_mem hkU) (subset_convexHull ℝ _ (by simp [u]))
      have hu2_c : u.2.2 ∈ convC := by
        rw [← hUnionU]; exact Set.mem_biUnion (List.getElem_mem hkU) (subset_convexHull ℝ _ (by simp [u]))
      obtain ⟨hle0, heq0⟩ := hExtPtC m hm u.1 hu0_c
      obtain ⟨hle1, heq1⟩ := hExtPtC m hm u.2.1 hu1_c
      obtain ⟨hle2, heq2⟩ := hExtPtC m hm u.2.2 hu2_c
      have hEvalComb : 2 * (m : ℝ) * (pcr_parabolaPt m).1 - (pcr_parabolaPt m).2 =
          w₀ * (2 * (m : ℝ) * u.1.1 - u.1.2) +
          w₁ * (2 * (m : ℝ) * u.2.1.1 - u.2.1.2) +
          w₂ * (2 * (m : ℝ) * u.2.2.1 - u.2.2.2) := by
        rw [hcomb]; dsimp; ring
      have hSelf : 2 * (m : ℝ) * (pcr_parabolaPt m).1 - (pcr_parabolaPt m).2 = (m : ℝ) ^ 2 := by
        dsimp [pcr_parabolaPt]; ring
      rw [hSelf] at hEvalComb
      have hCm_u : pcr_parabolaPt m ∈ pcr_triVerts2D u := by
        rcases lt_or_eq_of_le hw₀ with hw₀_pos | rfl
        · exact Or.inl (heq0 (by nlinarith)).symm
        · rcases lt_or_eq_of_le hw₁ with hw₁_pos | rfl
          · exact Or.inr (Or.inl (heq1 (by nlinarith)).symm)
          · have hw₂_pos : 0 < w₂ := by linarith
            exact Or.inr (Or.inr (heq2 (by nlinarith)).symm)
      rw [hV, ← hΦ_pt ⟨m, hm⟩]
      exact Set.mem_image_of_mem Φ hCm_u
    have hUnsplitBoth : ∀ i : Fin M,
        (∃ u ∈ uTris,
          pcr_triHasEdgeVerts u (pcr_parabolaPt i.val) (pcr_parabolaPt ((i.val + 1) % M))) ∧
        (∃ t ∈ tris,
          segment ℝ (Q[i.val]'i.isLt)
            (Q[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
            ({segment ℝ t.1 t.2.1, segment ℝ t.2.1 t.2.2, segment ℝ t.2.2 t.1} :
              Set (Set (ℝ × ℝ)))) := by
      clear hConfU hConfTris hPurityTris hExtPtC pcr_bary_props pcr_disj_int_hull
        pcr_ext_vert pcr_aff2d_props pcr_edges_eq_of_verts
      intro i
      let j : ℕ := (i.val + 1) % M
      have hj_lt : j < M := Nat.mod_lt _ hM_pos
      have hij_ne : i.val ≠ j := by
        dsimp [j]
        by_cases hi1 : i.val + 1 < M
        · rw [Nat.mod_eq_of_lt hi1]; omega
        · have hi_eq : i.val = M - 1 := by omega
          rw [hi_eq, show M - 1 + 1 = M by omega, Nat.mod_self]; omega
      let ci := pcr_parabolaPt i.val
      let cj := pcr_parabolaPt j
      have hcij_ne : ci ≠ cj := fun h => hij_ne (hPtInj i.val j h)
      let mid : ℝ × ℝ := (1 / 2 : ℝ) • ci + (1 / 2 : ℝ) • cj
      have hmid_conv : mid ∈ convC :=
        (convex_convexHull ℝ _) (hPtInConv i.val i.isLt) (hPtInConv j hj_lt)
          (by norm_num) (by norm_num) (by ring)
      have hmid_mem : mid ∈ ⋃ u ∈ uTris, triHull2D u := by rwa [hUnionU]
      rcases Set.mem_iUnion₂.mp hmid_mem with ⟨u, hu, hmid_u⟩
      obtain ⟨k, hkU, rfl⟩ := List.mem_iff_getElem.mp hu
      have hkT : k < tris.length := hLenUT ▸ hkU
      let u₀ := uTris[k]'hkU
      obtain ⟨n_i, μ_i, hLi⟩ := hExpEdge i
      have hmid_seg : mid ∈ segment ℝ ci cj := by
        rw [segment_eq_image]; refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        dsimp [mid]; ext <;> dsimp <;> ring
      have hLi_mid : pcr_planeEval2D n_i μ_i mid = 0 := (hLi mid hmid_conv).2.mpr hmid_seg
      obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, hmid_comb⟩ :=
        (pcr_triHull_iff_comb u₀ mid).mp hmid_u
      have hu0_c : u₀.1 ∈ convC :=
        subset_convexHull ℝ _ (hVertsInC u₀ (List.getElem_mem hkU) u₀.1 (by simp [pcr_triVerts2D]))
      have hu1_c : u₀.2.1 ∈ convC :=
        subset_convexHull ℝ _ (hVertsInC u₀ (List.getElem_mem hkU) u₀.2.1 (by simp [pcr_triVerts2D]))
      have hu2_c : u₀.2.2 ∈ convC :=
        subset_convexHull ℝ _ (hVertsInC u₀ (List.getElem_mem hkU) u₀.2.2 (by simp [pcr_triVerts2D]))
      have hle0 := (hLi u₀.1 hu0_c).1
      have hle1 := (hLi u₀.2.1 hu1_c).1
      have hle2 := (hLi u₀.2.2 hu2_c).1
      have hCombEval : pcr_planeEval2D n_i μ_i mid =
          w₀ * pcr_planeEval2D n_i μ_i u₀.1 +
          w₁ * pcr_planeEval2D n_i μ_i u₀.2.1 +
          w₂ * pcr_planeEval2D n_i μ_i u₀.2.2 := by
        rw [hmid_comb]
        have h1 : w₀ + w₁ + w₂ = 1 := hwsum
        have hw₀' : w₀ = 1 - w₁ - w₂ := by linarith
        rw [hw₀']; dsimp [pcr_planeEval2D]; ring
      rw [hLi_mid] at hCombEval
      have hSegPtC : ∀ v ∈ pcr_triVerts2D u₀, pcr_planeEval2D n_i μ_i v = 0 → v = ci ∨ v = cj := by
        intro v hv hv0
        have hvC : v ∈ C := hVertsInC u₀ (List.getElem_mem hkU) v hv
        have hv_conv : v ∈ convC := subset_convexHull ℝ _ hvC
        have hv_seg : v ∈ segment ℝ ci cj := (hLi v hv_conv).2.mp hv0
        rw [segment_eq_image] at hv_seg
        rcases hv_seg with ⟨θ, _, rfl⟩
        have hd0 : det2D (cj - ci) (((1 - θ) • ci + θ • cj) - ci) = 0 := by
          dsimp [det2D]; ring
        rcases hNonColC (hPtMemC i.val i.isLt) (hPtMemC j hj_lt) hvC hd0 with hji | hvi | hvj
        · exact absurd hji.symm hcij_ne
        · exact Or.inl hvi
        · exact Or.inr hvj
      have hPosInPair : (0 < w₀ → u₀.1 ∈ ({ci, cj} : Set (ℝ × ℝ))) ∧
          (0 < w₁ → u₀.2.1 ∈ ({ci, cj} : Set (ℝ × ℝ))) ∧
          (0 < w₂ → u₀.2.2 ∈ ({ci, cj} : Set (ℝ × ℝ))) := by
        refine ⟨fun hp => hSegPtC u₀.1 (by simp [pcr_triVerts2D]) (by nlinarith),
                fun hp => hSegPtC u₀.2.1 (by simp [pcr_triVerts2D]) (by nlinarith),
                fun hp => hSegPtC u₀.2.2 (by simp [pcr_triVerts2D]) (by nlinarith)⟩
      have hMidNotEnd : mid ≠ ci ∧ mid ≠ cj := by
        refine ⟨fun h => hcij_ne ?_, fun h => hcij_ne ?_⟩
        · ext <;> { have := congrArg Prod.fst h; have := congrArg Prod.snd h; dsimp [mid] at *; linarith }
        · ext <;> { have := congrArg Prod.fst h; have := congrArg Prod.snd h; dsimp [mid] at *; linarith }
      have hci_mem : ci ∈ pcr_triVerts2D u₀ := by
        by_contra hnot
        have hSubCj : ∀ v ∈ pcr_triVerts2D u₀, v ∈ ({ci, cj} : Set (ℝ × ℝ)) → v = cj := by
          intro v hv hpair
          rcases hpair with rfl | rfl
          · exact absurd hv hnot
          · rfl
        have hInCj : mid ∈ convexHull ℝ ({cj} : Set (ℝ × ℝ)) := by
          rw [hmid_comb]
          exact pcr_filtered_comb3 hw₀ hw₁ hw₂ hwsum
            (fun hp => hSubCj u₀.1 (by simp [pcr_triVerts2D]) (hPosInPair.1 hp))
            (fun hp => hSubCj u₀.2.1 (by simp [pcr_triVerts2D]) (hPosInPair.2.1 hp))
            (fun hp => hSubCj u₀.2.2 (by simp [pcr_triVerts2D]) (hPosInPair.2.2 hp))
        rw [convexHull_singleton] at hInCj
        exact hMidNotEnd.2 hInCj
      have hcj_mem : cj ∈ pcr_triVerts2D u₀ := by
        by_contra hnot
        have hSubCi : ∀ v ∈ pcr_triVerts2D u₀, v ∈ ({ci, cj} : Set (ℝ × ℝ)) → v = ci := by
          intro v hv hpair
          rcases hpair with rfl | rfl
          · rfl
          · exact absurd hv hnot
        have hInCi : mid ∈ convexHull ℝ ({ci} : Set (ℝ × ℝ)) := by
          rw [hmid_comb]
          exact pcr_filtered_comb3 hw₀ hw₁ hw₂ hwsum
            (fun hp => hSubCi u₀.1 (by simp [pcr_triVerts2D]) (hPosInPair.1 hp))
            (fun hp => hSubCi u₀.2.1 (by simp [pcr_triVerts2D]) (hPosInPair.2.1 hp))
            (fun hp => hSubCi u₀.2.2 (by simp [pcr_triVerts2D]) (hPosInPair.2.2 hp))
        rw [convexHull_singleton] at hInCi
        exact hMidNotEnd.1 hInCi
      have hHasEdge : pcr_triHasEdgeVerts u₀ ci cj := by
        simp only [pcr_triVerts2D, Set.mem_insert_iff, Set.mem_singleton_iff] at hci_mem hcj_mem
        unfold pcr_triHasEdgeVerts
        rcases hci_mem with h1 | h1 | h1 <;> rcases hcj_mem with h2 | h2 | h2
        · exact absurd (h1.trans h2.symm) hcij_ne
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2.symm, h1.symm⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2.symm, h1.symm⟩)))
        · exact absurd (h1.trans h2.symm) hcij_ne
        · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2.symm⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2.symm, h1.symm⟩))))
        · exact absurd (h1.trans h2.symm) hcij_ne
      refine ⟨⟨u₀, List.getElem_mem hkU, hHasEdge⟩, ?_⟩
      let t₀ := tris[k]'hkT
      obtain ⟨hVt₀, _, _, _, _⟩ := hPairData k hkT hkU
      have hSegQiQj : segment ℝ (Q[i.val]'i.isLt) (Q[j]'hj_lt) =
          segment ℝ (Φ ci) (Φ cj) := by
        rw [hΦ_pt i, hΦ_pt ⟨j, hj_lt⟩]
      have hPairSegsT₀ : ∀ {u v : ℝ × ℝ}, u ∈ pcr_triVerts2D t₀ → v ∈ pcr_triVerts2D t₀ → u ≠ v →
          segment ℝ u v ∈ ({segment ℝ t₀.1 t₀.2.1, segment ℝ t₀.2.1 t₀.2.2, segment ℝ t₀.2.2 t₀.1} :
            Set (Set (ℝ × ℝ))) := by
        intro u v hu hv huv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl huv
        · simp
        · rw [segment_symm ℝ t₀.1 t₀.2.2]; simp
        · rw [segment_symm ℝ t₀.2.1 t₀.1]; simp
        · exact absurd rfl huv
        · simp
        · simp
        · rw [segment_symm ℝ t₀.2.2 t₀.2.1]; simp
        · exact absurd rfl huv
      refine ⟨t₀, List.getElem_mem hkT, ?_⟩
      rw [hSegQiQj]
      have hΦci_t : Φ ci ∈ pcr_triVerts2D t₀ := by rw [hVt₀]; exact Set.mem_image_of_mem Φ hci_mem
      have hΦcj_t : Φ cj ∈ pcr_triVerts2D t₀ := by rw [hVt₀]; exact Set.mem_image_of_mem Φ hcj_mem
      have hΦne : Φ ci ≠ Φ cj := by
        rw [hΦ_pt i, hΦ_pt ⟨j, hj_lt⟩]
        exact hSimple.2.1 i
      exact hPairSegsT₀ hΦci_t hΦcj_t hΦne
    have hSecantSigns : ∀ v ∈ uTris, ∀ h ∈ pcr_triHalfPlanes2D v, ∀ i : Fin M,
        (pcr_planeEval2D h.1 h.2 (pcr_parabolaPt i.val) ≤ 0 ∧
         pcr_planeEval2D h.1 h.2 (pcr_parabolaPt ((i.val + 1) % M)) ≤ 0) ∨
        (0 ≤ pcr_planeEval2D h.1 h.2 (pcr_parabolaPt i.val) ∧
         0 ≤ pcr_planeEval2D h.1 h.2 (pcr_parabolaPt ((i.val + 1) % M))) := by
      clear hConfU hConfTris hPurityTris hUnsplitBoth hExtPtC hExpEdge hPairData
        pcr_filtered_comb3 pcr_triHull_iff_comb pcr_bary_props pcr_disj_int_hull
        pcr_ext_vert pcr_aff2d_props pcr_edges_eq_of_verts
      intro v hv h hh i
      have hInPairC : ∃ a < M, ∃ b < M, h = pcr_edgeHalfPlane2D (pcr_parabolaPt a) (pcr_parabolaPt b) := by
        simp only [pcr_triHalfPlanes2D, List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl
        · rcases (hMemC v.1).mp (hVertsInC v hv v.1 (by simp [pcr_triVerts2D])) with ⟨a, ha⟩
          rcases (hMemC v.2.1).mp (hVertsInC v hv v.2.1 (by simp [pcr_triVerts2D])) with ⟨b, hb⟩
          exact ⟨a.val, a.isLt, b.val, b.isLt, by rw [ha, hb]⟩
        · rcases (hMemC v.2.1).mp (hVertsInC v hv v.2.1 (by simp [pcr_triVerts2D])) with ⟨a, ha⟩
          rcases (hMemC v.2.2).mp (hVertsInC v hv v.2.2 (by simp [pcr_triVerts2D])) with ⟨b, hb⟩
          exact ⟨a.val, a.isLt, b.val, b.isLt, by rw [ha, hb]⟩
        · rcases (hMemC v.2.2).mp (hVertsInC v hv v.2.2 (by simp [pcr_triVerts2D])) with ⟨a, ha⟩
          rcases (hMemC v.1).mp (hVertsInC v hv v.1 (by simp [pcr_triVerts2D])) with ⟨b, hb⟩
          exact ⟨a.val, a.isLt, b.val, b.isLt, by rw [ha, hb]⟩
      rcases hInPairC with ⟨a, haM, b, hbM, rfl⟩
      have hFactor : ∀ r : ℕ,
          pcr_planeEval2D (pcr_edgeHalfPlane2D (pcr_parabolaPt a) (pcr_parabolaPt b)).1
            (pcr_edgeHalfPlane2D (pcr_parabolaPt a) (pcr_parabolaPt b)).2 (pcr_parabolaPt r) =
            ((b : ℝ) - (a : ℝ)) * ((r : ℝ) - (a : ℝ)) * ((b : ℝ) - (r : ℝ)) := by
        intro r; dsimp [pcr_planeEval2D, pcr_edgeHalfPlane2D, pcr_parabolaPt]; ring
      have hCore : ∀ (x y : ℕ), x < M → y < M → x ≤ y →
          let f := fun r : ℕ => ((y : ℝ) - (x : ℝ)) * ((r : ℝ) - (x : ℝ)) * ((y : ℝ) - (r : ℝ))
          (f i.val ≤ 0 ∧ f ((i.val + 1) % M) ≤ 0) ∨ (0 ≤ f i.val ∧ 0 ≤ f ((i.val + 1) % M)) := by
        intro x y hxM hyM hxy
        dsimp only
        have hxy_nn : 0 ≤ (y : ℝ) - (x : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hxy)
        by_cases hi1 : i.val + 1 < M
        · rw [Nat.mod_eq_of_lt hi1]
          by_cases h1 : i.val + 1 ≤ x
          · left
            have hi_le_x : (i.val : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr (by omega)
            have hi1_le_x : ((i.val + 1 : ℕ) : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr h1
            have hi_le_y : (i.val : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr (by omega)
            have hi1_le_y : ((i.val + 1 : ℕ) : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr (by omega)
            refine ⟨mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hxy_nn (by linarith)) (by linarith),
                    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hxy_nn (by linarith)) (by linarith)⟩
          · by_cases h2 : i.val + 1 ≤ y
            · right
              have hx_le_i : (x : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr (by omega)
              have hx_le_i1 : (x : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
              have hi_le_y : (i.val : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr (by omega)
              have hi1_le_y : ((i.val + 1 : ℕ) : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr h2
              refine ⟨mul_nonneg (mul_nonneg hxy_nn (by linarith)) (by linarith),
                      mul_nonneg (mul_nonneg hxy_nn (by linarith)) (by linarith)⟩
            · left
              have hy_le_i : (y : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr (by omega)
              have hy_le_i1 : (y : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
              have hx_le_i : (x : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr (by omega)
              have hx_le_i1 : (x : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
              refine ⟨mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hxy_nn (by linarith)) (by linarith),
                      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hxy_nn (by linarith)) (by linarith)⟩
        · have hi_eq : i.val = M - 1 := by omega
          have hmod0 : (i.val + 1) % M = 0 := by
            rw [hi_eq, show M - 1 + 1 = M by omega, Nat.mod_self]
          rw [hmod0, hi_eq]
          left
          have hx_le : (x : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have hy_le : (y : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
          have hy0 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
          refine ⟨mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hxy_nn (by linarith)) (by linarith), ?_⟩
          push_cast
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hxy_nn (by linarith)) (by linarith)
      rw [hFactor i.val, hFactor ((i.val + 1) % M)]
      rcases le_total a b with hab | hba
      · exact hCore a b haM hbM hab
      · rcases hCore b a hbM haM hba with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right
          refine ⟨?_, ?_⟩
          · have hid : ((b : ℝ) - (a : ℝ)) * ((i.val : ℝ) - (a : ℝ)) * ((b : ℝ) - (i.val : ℝ)) =
                -(((a : ℝ) - (b : ℝ)) * ((i.val : ℝ) - (b : ℝ)) * ((a : ℝ) - (i.val : ℝ))) := by ring
            rw [hid]; linarith
          · have hid : ((b : ℝ) - (a : ℝ)) * ((((i.val + 1) % M : ℕ) : ℝ) - (a : ℝ)) *
                  ((b : ℝ) - (((i.val + 1) % M : ℕ) : ℝ)) =
                -(((a : ℝ) - (b : ℝ)) * ((((i.val + 1) % M : ℕ) : ℝ) - (b : ℝ)) *
                  ((a : ℝ) - (((i.val + 1) % M : ℕ) : ℝ))) := by ring
            rw [hid]; linarith
        · left
          refine ⟨?_, ?_⟩
          · have hid : ((b : ℝ) - (a : ℝ)) * ((i.val : ℝ) - (a : ℝ)) * ((b : ℝ) - (i.val : ℝ)) =
                -(((a : ℝ) - (b : ℝ)) * ((i.val : ℝ) - (b : ℝ)) * ((a : ℝ) - (i.val : ℝ))) := by ring
            rw [hid]; linarith
          · have hid : ((b : ℝ) - (a : ℝ)) * ((((i.val + 1) % M : ℕ) : ℝ) - (a : ℝ)) *
                  ((b : ℝ) - (((i.val + 1) % M : ℕ) : ℝ)) =
                -(((a : ℝ) - (b : ℝ)) * ((((i.val + 1) % M : ℕ) : ℝ) - (b : ℝ)) *
                  ((a : ℝ) - (((i.val + 1) % M : ℕ) : ℝ))) := by ring
            rw [hid]; linarith
    refine ⟨?_, ?_, hExpEdge, hSecantSigns⟩
    · exact ⟨hPT, hTrisNe, hConfTris, hPurityTris, fun i => (hUnsplitBoth i).2⟩
    · refine ⟨hUTrisNe, hDetU, hUnionU, hPairwiseU, hConfU, ?_, fun i => (hUnsplitBoth i).1⟩
      intro s hs w hw _
      exact hVertsInC s hs w hw

  
  have cut_single_tri_2d_conforming_and_edge_pres :
      (∀ (n : ℝ × ℝ) (c : ℝ) (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
        pcr_cutSingleTri2D n c t ≠ [] ∧
        (∀ s ∈ pcr_cutSingleTri2D n c t, 0 < det2D (s.2.1 - s.1) (s.2.2 - s.1)) ∧
        (⋃ s ∈ pcr_cutSingleTri2D n c t, triHull2D s) = triHull2D t ∧
        (∀ s ∈ pcr_cutSingleTri2D n c t, triInt2D s ⊆ triInt2D t) ∧
        List.Pairwise (fun s₁ s₂ => Disjoint (triInt2D s₁) (triInt2D s₂)) (pcr_cutSingleTri2D n c t) ∧
        (∀ s₁ ∈ pcr_cutSingleTri2D n c t, ∀ s₂ ∈ pcr_cutSingleTri2D n c t,
          triHull2D s₁ ∩ triHull2D s₂ = convexHull ℝ (pcr_triVerts2D s₁ ∩ pcr_triVerts2D s₂)) ∧
        (∀ s ∈ pcr_cutSingleTri2D n c t,
          (∀ x ∈ triHull2D s, pcr_planeEval2D n c x ≤ 0) ∨
          (∀ x ∈ triHull2D s, 0 ≤ pcr_planeEval2D n c x)) ∧
        (∀ s ∈ pcr_cutSingleTri2D n c t, ∀ w ∈ pcr_triVerts2D s,
          w ∈ pcr_triVerts2D t ∨
          ∃ X ∈ pcr_triVerts2D t, ∃ Y ∈ pcr_triVerts2D t,
            ((pcr_planeEval2D n c X < 0 ∧ 0 < pcr_planeEval2D n c Y) ∨
             (pcr_planeEval2D n c Y < 0 ∧ 0 < pcr_planeEval2D n c X)) ∧
            w = pcr_edgeCutPt2D n c X Y ∧ w ∈ openSegment ℝ X Y) ∧
        (∀ u v : ℝ × ℝ, pcr_triHasEdgeVerts t u v →
          ((pcr_planeEval2D n c u ≤ 0 ∧ pcr_planeEval2D n c v ≤ 0) ∨
           (0 ≤ pcr_planeEval2D n c u ∧ 0 ≤ pcr_planeEval2D n c v)) →
          ∃ s ∈ pcr_cutSingleTri2D n c t, pcr_triHasEdgeVerts s u v)) ∧
      (∀ (n : ℝ × ℝ) (c : ℝ) (t₁ t₂ s₁ s₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (t₁.2.1 - t₁.1) (t₁.2.2 - t₁.1) →
        0 < det2D (t₂.2.1 - t₂.1) (t₂.2.2 - t₂.1) →
        Disjoint (triInt2D t₁) (triInt2D t₂) →
        triHull2D t₁ ∩ triHull2D t₂ = convexHull ℝ (pcr_triVerts2D t₁ ∩ pcr_triVerts2D t₂) →
        triHull2D s₁ ⊆ triHull2D t₁ →
        triHull2D s₂ ⊆ triHull2D t₂ →
        ((∀ x ∈ triHull2D s₁, pcr_planeEval2D n c x ≤ 0) ∨
         (∀ x ∈ triHull2D s₁, 0 ≤ pcr_planeEval2D n c x)) →
        ((∀ x ∈ triHull2D s₂, pcr_planeEval2D n c x ≤ 0) ∨
         (∀ x ∈ triHull2D s₂, 0 ≤ pcr_planeEval2D n c x)) →
        (∀ w ∈ pcr_triVerts2D s₁,
          w ∈ pcr_triVerts2D t₁ ∨
          ∃ X ∈ pcr_triVerts2D t₁, ∃ Y ∈ pcr_triVerts2D t₁,
            ((pcr_planeEval2D n c X < 0 ∧ 0 < pcr_planeEval2D n c Y) ∨
             (pcr_planeEval2D n c Y < 0 ∧ 0 < pcr_planeEval2D n c X)) ∧
            w = pcr_edgeCutPt2D n c X Y ∧ w ∈ openSegment ℝ X Y) →
        (∀ w ∈ pcr_triVerts2D s₂,
          w ∈ pcr_triVerts2D t₂ ∨
          ∃ X ∈ pcr_triVerts2D t₂, ∃ Y ∈ pcr_triVerts2D t₂,
            ((pcr_planeEval2D n c X < 0 ∧ 0 < pcr_planeEval2D n c Y) ∨
             (pcr_planeEval2D n c Y < 0 ∧ 0 < pcr_planeEval2D n c X)) ∧
            w = pcr_edgeCutPt2D n c X Y ∧ w ∈ openSegment ℝ X Y) →
        triHull2D s₁ ∩ triHull2D s₂ = convexHull ℝ (pcr_triVerts2D s₁ ∩ pcr_triVerts2D s₂)) := by
    clear hWind hMeisters simple_poly_reverse_orientation_flip pcr_aff2d_props
      pcr_edges_eq_of_verts parabola_poly_ccw_base_complex_and_secants
    have hAffEval : ∀ (n : ℝ × ℝ) (c : ℝ) (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
        pcr_planeEval2D n c (a • x + b • y) =
          a * pcr_planeEval2D n c x + b * pcr_planeEval2D n c y := by
      intro n c x y a b hab
      have hb : b = 1 - a := by linarith
      subst hb
      dsimp [pcr_planeEval2D]; ring
    have hSignDefVerts : ∀ (n : ℝ × ℝ) (c : ℝ) (s : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        ((pcr_planeEval2D n c s.1 ≤ 0 ∧ pcr_planeEval2D n c s.2.1 ≤ 0 ∧ pcr_planeEval2D n c s.2.2 ≤ 0) →
          ∀ x ∈ triHull2D s, pcr_planeEval2D n c x ≤ 0) ∧
        ((0 ≤ pcr_planeEval2D n c s.1 ∧ 0 ≤ pcr_planeEval2D n c s.2.1 ∧ 0 ≤ pcr_planeEval2D n c s.2.2) →
          ∀ x ∈ triHull2D s, 0 ≤ pcr_planeEval2D n c x) := by
      intro n c s
      refine ⟨?_, ?_⟩
      · rintro ⟨h1, h2, h3⟩ x hx
        obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, rfl⟩ := (pcr_triHull_iff_comb s x).mp hx
        have hw₀' : w₀ = 1 - w₁ - w₂ := by linarith
        have hid : pcr_planeEval2D n c (w₀ • s.1 + w₁ • s.2.1 + w₂ • s.2.2) =
            w₀ * pcr_planeEval2D n c s.1 + w₁ * pcr_planeEval2D n c s.2.1 +
            w₂ * pcr_planeEval2D n c s.2.2 := by
          rw [hw₀']; dsimp [pcr_planeEval2D]; ring
        rw [hid]; nlinarith
      · rintro ⟨h1, h2, h3⟩ x hx
        obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, rfl⟩ := (pcr_triHull_iff_comb s x).mp hx
        have hw₀' : w₀ = 1 - w₁ - w₂ := by linarith
        have hid : pcr_planeEval2D n c (w₀ • s.1 + w₁ • s.2.1 + w₂ • s.2.2) =
            w₀ * pcr_planeEval2D n c s.1 + w₁ * pcr_planeEval2D n c s.2.1 +
            w₂ * pcr_planeEval2D n c s.2.2 := by
          rw [hw₀']; dsimp [pcr_planeEval2D]; ring
        rw [hid]; nlinarith
    have hCutPtSymm : ∀ (n : ℝ × ℝ) (c : ℝ) (X Y : ℝ × ℝ),
        pcr_edgeCutPt2D n c X Y = pcr_edgeCutPt2D n c Y X := by
      intro n c X Y
      unfold pcr_edgeCutPt2D
      dsimp only
      by_cases h : pcr_planeEval2D n c Y - pcr_planeEval2D n c X = 0
      · have h' : pcr_planeEval2D n c X - pcr_planeEval2D n c Y = 0 := by linarith
        rw [h, h', div_zero, div_zero]; simp
      · have h' : pcr_planeEval2D n c X - pcr_planeEval2D n c Y ≠ 0 := fun h0 => h (by linarith)
        ext <;> dsimp <;> field_simp [h, h'] <;> ring
    have hCutPtProps : ∀ (n : ℝ × ℝ) (c : ℝ) (X Y : ℝ × ℝ),
        ((pcr_planeEval2D n c X < 0 ∧ 0 < pcr_planeEval2D n c Y) ∨
         (pcr_planeEval2D n c Y < 0 ∧ 0 < pcr_planeEval2D n c X)) →
        ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
          pcr_edgeCutPt2D n c X Y = (1 - θ) • X + θ • Y ∧
          pcr_edgeCutPt2D n c X Y ∈ openSegment ℝ X Y ∧
          pcr_planeEval2D n c (pcr_edgeCutPt2D n c X Y) = 0 := by
      intro n c X Y hOpp
      let lx := pcr_planeEval2D n c X
      let ly := pcr_planeEval2D n c Y
      let θ := (-lx) / (ly - lx)
      have hne : ly - lx ≠ 0 := by
        rcases hOpp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp [lx, ly] <;> linarith
      have hθ0 : 0 < θ := by
        dsimp [θ, lx, ly]
        rcases hOpp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_pos (by linarith) (by linarith)
        · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      have hθ1 : θ < 1 := by
        have h1mθ : 0 < 1 - θ := by
          have heq : 1 - θ = ly / (ly - lx) := by dsimp only [θ]; field_simp [hne]; ring
          rw [heq]; dsimp [lx, ly]
          rcases hOpp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact div_pos h2 (by linarith)
          · exact div_pos_of_neg_of_neg h1 (by linarith)
        linarith
      have hEq : pcr_edgeCutPt2D n c X Y = (1 - θ) • X + θ • Y := by
        have h1mθ_eq : 1 - θ = ly / (ly - lx) := by dsimp only [θ]; field_simp [hne]; ring
        unfold pcr_edgeCutPt2D
        change (ly / (ly - lx)) • X + (-lx / (ly - lx)) • Y = (1 - θ) • X + θ • Y
        rw [h1mθ_eq]
      have hOpen : pcr_edgeCutPt2D n c X Y ∈ openSegment ℝ X Y := by
        rw [hEq, openSegment_eq_image]
        exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have hZero : pcr_planeEval2D n c (pcr_edgeCutPt2D n c X Y) = 0 := by
        rw [hEq, hAffEval n c X Y (1 - θ) θ (by ring)]
        change (1 - θ) * lx + θ * ly = 0
        dsimp only [θ]
        field_simp [hne]; ring
      exact ⟨θ, hθ0, hθ1, hEq, hOpen, hZero⟩
    let LocalSpec := fun (n : ℝ × ℝ) (c : ℝ)
        (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
        (L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) =>
      L ≠ [] ∧
      (∀ s ∈ L, 0 < det2D (s.2.1 - s.1) (s.2.2 - s.1)) ∧
      (⋃ s ∈ L, triHull2D s) = triHull2D t ∧
      (∀ s ∈ L, triInt2D s ⊆ triInt2D t) ∧
      List.Pairwise (fun s₁ s₂ => Disjoint (triInt2D s₁) (triInt2D s₂)) L ∧
      (∀ s₁ ∈ L, ∀ s₂ ∈ L,
        triHull2D s₁ ∩ triHull2D s₂ = convexHull ℝ (pcr_triVerts2D s₁ ∩ pcr_triVerts2D s₂)) ∧
      (∀ s ∈ L,
        (∀ x ∈ triHull2D s, pcr_planeEval2D n c x ≤ 0) ∨
        (∀ x ∈ triHull2D s, 0 ≤ pcr_planeEval2D n c x)) ∧
      (∀ s ∈ L, ∀ w ∈ pcr_triVerts2D s,
        w ∈ pcr_triVerts2D t ∨
        ∃ X ∈ pcr_triVerts2D t, ∃ Y ∈ pcr_triVerts2D t,
          ((pcr_planeEval2D n c X < 0 ∧ 0 < pcr_planeEval2D n c Y) ∨
           (pcr_planeEval2D n c Y < 0 ∧ 0 < pcr_planeEval2D n c X)) ∧
          w = pcr_edgeCutPt2D n c X Y ∧ w ∈ openSegment ℝ X Y) ∧
      (∀ u v : ℝ × ℝ, pcr_triHasEdgeVerts t u v →
        ((pcr_planeEval2D n c u ≤ 0 ∧ pcr_planeEval2D n c v ≤ 0) ∨
         (0 ≤ pcr_planeEval2D n c u ∧ 0 ≤ pcr_planeEval2D n c v)) →
        ∃ s ∈ L, pcr_triHasEdgeVerts s u v)
    have hRotDet : ∀ t,
        det2D ((pcr_rotTri2D t).2.1 - (pcr_rotTri2D t).1)
              ((pcr_rotTri2D t).2.2 - (pcr_rotTri2D t).1) =
          det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
      intro t; dsimp [pcr_rotTri2D, det2D]; ring
    have hRotSpec : ∀ (n : ℝ × ℝ) (c : ℝ) (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) L,
        LocalSpec n c (pcr_rotTri2D t) L → LocalSpec n c t L := by
      intro n c t L hL
      have hV : pcr_triVerts2D (pcr_rotTri2D t) = pcr_triVerts2D t := by
        ext x; simp only [pcr_triVerts2D, pcr_rotTri2D, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨by rintro (h | h | h); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h,
               by rintro (h | h | h); exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)⟩
      have hH : triHull2D (pcr_rotTri2D t) = triHull2D t := by
        unfold triHull2D; exact congrArg (convexHull ℝ) hV
      have hEd : triEdges2D (pcr_rotTri2D t) = triEdges2D t := by
        ext x; simp only [triEdges2D, pcr_rotTri2D, Set.mem_union]
        exact ⟨by rintro ((h | h) | h); exact Or.inl (Or.inr h); exact Or.inr h; exact Or.inl (Or.inl h),
               by rintro ((h | h) | h); exact Or.inr h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h)⟩
      have hI : triInt2D (pcr_rotTri2D t) = triInt2D t := by
        unfold triInt2D; rw [hH, hEd]
      have hEV : ∀ u v, pcr_triHasEdgeVerts (pcr_rotTri2D t) u v ↔ pcr_triHasEdgeVerts t u v := by
        intro u v; dsimp only [pcr_triHasEdgeVerts, pcr_rotTri2D]
        constructor
        · rintro (h | h | h | h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · rintro (h | h | h | h | h | h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      dsimp only [LocalSpec] at hL ⊢
      rw [hV, hH, hI] at hL
      refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1,
        hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.1, ?_⟩
      intro u v huv hsign
      exact hL.2.2.2.2.2.2.2.2 u v ((hEV u v).mpr huv) hsign
    have hCase1HeadSpec : ∀ (n : ℝ × ℝ) (c : ℝ) (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
        pcr_planeEval2D n c t.1 = 0 →
        ((pcr_planeEval2D n c t.2.1 < 0 ∧ 0 < pcr_planeEval2D n c t.2.2) ∨
         (pcr_planeEval2D n c t.2.2 < 0 ∧ 0 < pcr_planeEval2D n c t.2.1)) →
        LocalSpec n c t (pcr_cutCase1Head2D n c t) := by
      intro n c t hD hlA hOppBC
      let A := t.1; let B := t.2.1; let C := t.2.2
      let P := pcr_edgeCutPt2D n c B C
      let s₁ := (A, B, P)
      let s₂ := (A, P, C)
      obtain ⟨θ, hθ0, hθ1, hP_eq, hP_open, hlP⟩ := hCutPtProps n c B C hOppBC
      have hθ_ne : θ ≠ 0 := ne_of_gt hθ0
      have h1θ_pos : 0 < 1 - θ := by linarith
      have h1θ_ne : 1 - θ ≠ 0 := ne_of_gt h1θ_pos
      have hDs₁ : 0 < det2D (s₁.2.1 - s₁.1) (s₁.2.2 - s₁.1) := by
        have hid : det2D (s₁.2.1 - s₁.1) (s₁.2.2 - s₁.1) = θ * det2D (B - A) (C - A) := by
          dsimp [s₁, P]; rw [hP_eq]; dsimp [det2D]; ring
        rw [hid]; exact mul_pos hθ0 hD
      have hDs₂ : 0 < det2D (s₂.2.1 - s₂.1) (s₂.2.2 - s₂.1) := by
        have hid : det2D (s₂.2.1 - s₂.1) (s₂.2.2 - s₂.1) = (1 - θ) * det2D (B - A) (C - A) := by
          dsimp [s₂, P]; rw [hP_eq]; dsimp [det2D]; ring
        rw [hid]; exact mul_pos h1θ_pos hD
      obtain ⟨hSumT, hRecT, _, _, hHullT, _, hIntT⟩ := pcr_bary_props t hD
      obtain ⟨_, _, hUniq1, _, hHull1, hSeg1, hInt1⟩ := pcr_bary_props s₁ hDs₁
      obtain ⟨_, _, hUniq2, _, hHull2, _, hInt2⟩ := pcr_bary_props s₂ hDs₂
      have hCoords1 : ∀ x : ℝ × ℝ,
          pcr_bary0 s₁ x = pcr_bary0 t x ∧
          pcr_bary1 s₁ x = pcr_bary1 t x - ((1 - θ) / θ) * pcr_bary2 t x ∧
          pcr_bary2 s₁ x = pcr_bary2 t x / θ := by
        intro x
        refine hUniq1 x (pcr_bary0 t x) (pcr_bary1 t x - ((1 - θ) / θ) * pcr_bary2 t x)
          (pcr_bary2 t x / θ) ?_ ?_
        · rw [show pcr_bary0 t x = 1 - pcr_bary1 t x - pcr_bary2 t x by linarith [hSumT x]]
          field_simp [hθ_ne]; ring
        · calc pcr_bary0 t x • A + (pcr_bary1 t x - (1 - θ) / θ * pcr_bary2 t x) • B +
                (pcr_bary2 t x / θ) • P
              = pcr_bary0 t x • A + pcr_bary1 t x • B + pcr_bary2 t x • C := by
                  dsimp [P]; rw [hP_eq]; ext <;> dsimp <;> field_simp [hθ_ne] <;> ring
            _ = x := hRecT x
      have hCoords2 : ∀ x : ℝ × ℝ,
          pcr_bary0 s₂ x = pcr_bary0 t x ∧
          pcr_bary1 s₂ x = pcr_bary1 t x / (1 - θ) ∧
          pcr_bary2 s₂ x = pcr_bary2 t x - (θ / (1 - θ)) * pcr_bary1 t x := by
        intro x
        refine hUniq2 x (pcr_bary0 t x) (pcr_bary1 t x / (1 - θ))
          (pcr_bary2 t x - (θ / (1 - θ)) * pcr_bary1 t x) ?_ ?_
        · rw [show pcr_bary0 t x = 1 - pcr_bary1 t x - pcr_bary2 t x by linarith [hSumT x]]
          field_simp [h1θ_ne]; ring
        · calc pcr_bary0 t x • A + (pcr_bary1 t x / (1 - θ)) • P +
                (pcr_bary2 t x - θ / (1 - θ) * pcr_bary1 t x) • C
              = pcr_bary0 t x • A + pcr_bary1 t x • B + pcr_bary2 t x • C := by
                  dsimp [P]; rw [hP_eq]; ext <;> dsimp <;> field_simp [h1θ_ne] <;> ring
            _ = x := hRecT x
      have hP_in_t : P ∈ triHull2D t := by
        dsimp [P]; rw [hP_eq]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp [B]))
          (subset_convexHull ℝ _ (by simp [C])) (le_of_lt h1θ_pos) (le_of_lt hθ0) (by ring)
      have hSub1 : triHull2D s₁ ⊆ triHull2D t := by
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro z (rfl | rfl | rfl)
        · exact subset_convexHull ℝ _ (by simp [s₁, A])
        · exact subset_convexHull ℝ _ (by simp [s₁, B])
        · exact hP_in_t
      have hSub2 : triHull2D s₂ ⊆ triHull2D t := by
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro z (rfl | rfl | rfl)
        · exact subset_convexHull ℝ _ (by simp [s₂, A])
        · exact hP_in_t
        · exact subset_convexHull ℝ _ (by simp [s₂, C])
      have hSplit12 : triHull2D s₁ ∩ triHull2D s₂ =
          convexHull ℝ (pcr_triVerts2D s₁ ∩ pcr_triVerts2D s₂) := by
        apply Set.Subset.antisymm
        · intro x ⟨hx1, hx2⟩
          obtain ⟨_, hb1_1, _⟩ := (hHull1 x).mp hx1
          obtain ⟨_, _, hb2_2⟩ := (hHull2 x).mp hx2
          rw [(hCoords1 x).2.1] at hb1_1
          rw [(hCoords2 x).2.2] at hb2_2
          have hle1 : (1 - θ) * pcr_bary2 t x ≤ θ * pcr_bary1 t x := by
            rw [div_mul_eq_mul_div] at hb1_1
            have := mul_le_mul_of_nonneg_left hb1_1 (le_of_lt hθ0)
            rw [mul_zero, mul_sub, mul_div_cancel₀ _ hθ_ne] at this; linarith
          have hle2 : θ * pcr_bary1 t x ≤ (1 - θ) * pcr_bary2 t x := by
            rw [div_mul_eq_mul_div] at hb2_2
            have := mul_le_mul_of_nonneg_left hb2_2 (le_of_lt h1θ_pos)
            rw [mul_zero, mul_sub, mul_div_cancel₀ _ h1θ_ne] at this; linarith
          have hb1_zero : pcr_bary1 s₁ x = 0 := by
            rw [(hCoords1 x).2.1]; field_simp [hθ_ne]; linarith
          have hx_seg : x ∈ segment ℝ P A := ((hSeg1 x hx1).2.2).mpr hb1_zero
          rw [← convexHull_pair] at hx_seg
          refine convexHull_mono ?_ hx_seg
          rintro z (rfl | rfl) <;> simp [pcr_triVerts2D, s₁, s₂]
        · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
            (convexHull_mono Set.inter_subset_right)
      dsimp only [LocalSpec, pcr_cutCase1Head2D]
      change [s₁, s₂] ≠ [] ∧ _
      refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl; exact hDs₁; exact hDs₂
      · apply Set.Subset.antisymm
        · intro x hx
          simp only [Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with ⟨s, rfl | rfl, hxs⟩
          · exact hSub1 hxs
          · exact hSub2 hxs
        · intro x hx
          obtain ⟨ht0, ht1, ht2⟩ := (hHullT x).mp hx
          simp only [Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false]
          rcases le_total ((1 - θ) * pcr_bary2 t x) (θ * pcr_bary1 t x) with hle | hge
          · refine ⟨s₁, Or.inl rfl, (hHull1 x).mpr ?_⟩
            rw [(hCoords1 x).1, (hCoords1 x).2.1, (hCoords1 x).2.2]
            refine ⟨ht0, ?_, div_nonneg ht2 (le_of_lt hθ0)⟩
            rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hθ0]; linarith
          · refine ⟨s₂, Or.inr rfl, (hHull2 x).mpr ?_⟩
            rw [(hCoords2 x).1, (hCoords2 x).2.1, (hCoords2 x).2.2]
            refine ⟨ht0, div_nonneg ht1 (le_of_lt h1θ_pos), ?_⟩
            rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ h1θ_pos]; linarith
      · intro s hs x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rw [hIntT]
        rcases hs with rfl | rfl
        · obtain ⟨u0, u1, u2⟩ := (hInt1 x).mp hx
          rw [(hCoords1 x).1] at u0
          rw [(hCoords1 x).2.1] at u1
          rw [(hCoords1 x).2.2] at u2
          have hb2 : 0 < pcr_bary2 t x := by
            have := mul_lt_mul_of_pos_right u2 hθ0; rwa [zero_mul, div_mul_cancel₀ _ hθ_ne] at this
          have hnn : 0 ≤ ((1 - θ) / θ) * pcr_bary2 t x :=
            mul_nonneg (div_nonneg (le_of_lt h1θ_pos) (le_of_lt hθ0)) (le_of_lt hb2)
          exact ⟨u0, by linarith, hb2⟩
        · obtain ⟨v0, v1, v2⟩ := (hInt2 x).mp hx
          rw [(hCoords2 x).1] at v0
          rw [(hCoords2 x).2.1] at v1
          rw [(hCoords2 x).2.2] at v2
          have hb1 : 0 < pcr_bary1 t x := by
            have := mul_lt_mul_of_pos_right v1 h1θ_pos; rwa [zero_mul, div_mul_cancel₀ _ h1θ_ne] at this
          have hnn : 0 ≤ (θ / (1 - θ)) * pcr_bary1 t x :=
            mul_nonneg (div_nonneg (le_of_lt hθ0) (le_of_lt h1θ_pos)) (le_of_lt hb1)
          exact ⟨v0, hb1, by linarith⟩
      · rw [List.pairwise_cons]
        refine ⟨?_, List.pairwise_singleton _ _⟩
        intro s hs; simp only [List.mem_singleton] at hs; subst hs
        rw [Set.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, u1, _⟩ := (hInt1 x).mp hx1
        obtain ⟨_, _, v2⟩ := (hInt2 x).mp hx2
        rw [(hCoords1 x).2.1, div_mul_eq_mul_div] at u1
        rw [(hCoords2 x).2.2, div_mul_eq_mul_div] at v2
        have hlt1 : (1 - θ) * pcr_bary2 t x < θ * pcr_bary1 t x := by
          have := mul_lt_mul_of_pos_left u1 hθ0
          rw [mul_zero, mul_sub, mul_div_cancel₀ _ hθ_ne] at this; linarith
        have hlt2 : θ * pcr_bary1 t x < (1 - θ) * pcr_bary2 t x := by
          have := mul_lt_mul_of_pos_left v2 h1θ_pos
          rw [mul_zero, mul_sub, mul_div_cancel₀ _ h1θ_ne] at this; linarith
        linarith
      · intro a ha b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rw [Set.inter_self, Set.inter_self]; rfl
        · exact hSplit12
        · rw [Set.inter_comm, Set.inter_comm (pcr_triVerts2D s₂)]; exact hSplit12
        · rw [Set.inter_self, Set.inter_self]; rfl
      · intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · rcases hOppBC with ⟨hlB, hlC⟩ | ⟨hlC, hlB⟩
          · exact Or.inl ((hSignDefVerts n c s₁).1 ⟨le_of_eq hlA, le_of_lt hlB, le_of_eq hlP⟩)
          · exact Or.inr ((hSignDefVerts n c s₁).2 ⟨le_of_eq hlA.symm, le_of_lt hlB, le_of_eq hlP.symm⟩)
        · rcases hOppBC with ⟨hlB, hlC⟩ | ⟨hlC, hlB⟩
          · exact Or.inr ((hSignDefVerts n c s₂).2 ⟨le_of_eq hlA.symm, le_of_eq hlP.symm, le_of_lt hlC⟩)
          · exact Or.inl ((hSignDefVerts n c s₂).1 ⟨le_of_eq hlA, le_of_eq hlP, le_of_lt hlC⟩)
      · intro s hs w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> rcases hw with rfl | rfl | rfl
        · exact Or.inl (by simp [pcr_triVerts2D])
        · exact Or.inl (by simp [pcr_triVerts2D])
        · exact Or.inr ⟨B, by simp [pcr_triVerts2D, B], C, by simp [pcr_triVerts2D, C], hOppBC, rfl, hP_open⟩
        · exact Or.inl (by simp [pcr_triVerts2D])
        · exact Or.inr ⟨B, by simp [pcr_triVerts2D, B], C, by simp [pcr_triVerts2D, C], hOppBC, rfl, hP_open⟩
        · exact Or.inl (by simp [pcr_triVerts2D])
      · intro u v huv hsign
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨s₁, List.mem_cons_self, Or.inl ⟨rfl, rfl⟩⟩
        · exfalso; rcases hOppBC with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hsign with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> linarith
        · exact ⟨s₂, List.mem_cons_of_mem _ List.mem_cons_self, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · exact ⟨s₁, List.mem_cons_self, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        · exfalso; rcases hOppBC with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hsign with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> linarith
        · exact ⟨s₂, List.mem_cons_of_mem _ List.mem_cons_self, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
    have hCase2HeadSpec : ∀ (n : ℝ × ℝ) (c : ℝ) (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
        ((pcr_planeEval2D n c t.1 < 0 ∧ 0 < pcr_planeEval2D n c t.2.1 ∧ 0 < pcr_planeEval2D n c t.2.2) ∨
         (0 < pcr_planeEval2D n c t.1 ∧ pcr_planeEval2D n c t.2.1 < 0 ∧ pcr_planeEval2D n c t.2.2 < 0)) →
        LocalSpec n c t (pcr_cutCase2Head2D n c t) := by
      clear hCase1HeadSpec hRotSpec hRotDet hCutPtSymm pcr_disj_int_hull
        pcr_ext_vert pcr_filtered_comb3
      intro n c t hD hSplitSigns
      let A := t.1; let B := t.2.1; let C := t.2.2
      have hOppAB : (pcr_planeEval2D n c A < 0 ∧ 0 < pcr_planeEval2D n c B) ∨
          (pcr_planeEval2D n c B < 0 ∧ 0 < pcr_planeEval2D n c A) := by
        rcases hSplitSigns with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
      have hOppAC : (pcr_planeEval2D n c A < 0 ∧ 0 < pcr_planeEval2D n c C) ∨
          (pcr_planeEval2D n c C < 0 ∧ 0 < pcr_planeEval2D n c A) := by
        rcases hSplitSigns with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
        · exact Or.inl ⟨h1, h3⟩
        · exact Or.inr ⟨h3, h1⟩
      let pab := pcr_edgeCutPt2D n c A B
      let pac := pcr_edgeCutPt2D n c A C
      let s₁ := (A, pab, pac)
      let s₂ := (pab, B, pac)
      let s₃ := (B, C, pac)
      obtain ⟨α, hα0, hα1, hpab_eq, hpab_open, hlpab⟩ := hCutPtProps n c A B hOppAB
      obtain ⟨β, hβ0, hβ1, hpac_eq, hpac_open, hlpac⟩ := hCutPtProps n c A C hOppAC
      have hα_ne : α ≠ 0 := ne_of_gt hα0
      have hβ_ne : β ≠ 0 := ne_of_gt hβ0
      have h1α_pos : 0 < 1 - α := by linarith
      have h1β_pos : 0 < 1 - β := by linarith
      have h1α_ne : 1 - α ≠ 0 := ne_of_gt h1α_pos
      have h1β_ne : 1 - β ≠ 0 := ne_of_gt h1β_pos
      have hDs₁ : 0 < det2D (s₁.2.1 - s₁.1) (s₁.2.2 - s₁.1) := by
        have hid : det2D (s₁.2.1 - s₁.1) (s₁.2.2 - s₁.1) = α * β * det2D (B - A) (C - A) := by
          dsimp [s₁, pab, pac]; rw [hpab_eq, hpac_eq]; dsimp [det2D]; ring
        rw [hid]; exact mul_pos (mul_pos hα0 hβ0) hD
      have hDs₂ : 0 < det2D (s₂.2.1 - s₂.1) (s₂.2.2 - s₂.1) := by
        have hid : det2D (s₂.2.1 - s₂.1) (s₂.2.2 - s₂.1) = (1 - α) * β * det2D (B - A) (C - A) := by
          dsimp [s₂, pab, pac]; rw [hpab_eq, hpac_eq]; dsimp [det2D]; ring
        rw [hid]; exact mul_pos (mul_pos h1α_pos hβ0) hD
      have hDs₃ : 0 < det2D (s₃.2.1 - s₃.1) (s₃.2.2 - s₃.1) := by
        have hid : det2D (s₃.2.1 - s₃.1) (s₃.2.2 - s₃.1) = (1 - β) * det2D (B - A) (C - A) := by
          dsimp [s₃, pac]; rw [hpac_eq]; dsimp [det2D]; ring
        rw [hid]; exact mul_pos h1β_pos hD
      obtain ⟨hSumT, hRecT, _, _, hHullT, _, hIntT⟩ := pcr_bary_props t hD
      obtain ⟨_, _, hUniq1, _, hHull1, hSeg1, hInt1⟩ := pcr_bary_props s₁ hDs₁
      obtain ⟨_, _, hUniq2, _, hHull2, _, hInt2⟩ := pcr_bary_props s₂ hDs₂
      obtain ⟨_, _, hUniq3, _, hHull3, hSeg3, hInt3⟩ := pcr_bary_props s₃ hDs₃
      let S_fn : (ℝ × ℝ) → ℝ := fun x => pcr_bary1 t x / α + pcr_bary2 t x / β
      let U_fn : (ℝ × ℝ) → ℝ := fun x => pcr_bary0 t x / (1 - β) - pcr_bary2 t x / β
      have hCoords1 : ∀ x : ℝ × ℝ,
          pcr_bary0 s₁ x = 1 - S_fn x ∧
          pcr_bary1 s₁ x = pcr_bary1 t x / α ∧
          pcr_bary2 s₁ x = pcr_bary2 t x / β := by
        intro x
        refine hUniq1 x (1 - S_fn x) (pcr_bary1 t x / α) (pcr_bary2 t x / β) (by dsimp [S_fn]; ring) ?_
        calc (1 - S_fn x) • A + (pcr_bary1 t x / α) • pab + (pcr_bary2 t x / β) • pac
            = pcr_bary0 t x • A + pcr_bary1 t x • B + pcr_bary2 t x • C := by
                have hstot := hSumT x
                have hb0 : pcr_bary0 t x = 1 - pcr_bary1 t x - pcr_bary2 t x := by linarith
                rw [hb0]
                dsimp [S_fn, pab, pac]; rw [hpab_eq, hpac_eq]
                ext <;> dsimp <;> field_simp [hα_ne, hβ_ne] <;> ring
          _ = x := hRecT x
      have hCoords2 : ∀ x : ℝ × ℝ,
          pcr_bary0 s₂ x = ((1 - β) / (1 - α)) * U_fn x ∧
          pcr_bary1 s₂ x = (α / (1 - α)) * (S_fn x - 1) ∧
          pcr_bary2 s₂ x = pcr_bary2 t x / β := by
        intro x
        refine hUniq2 x (((1 - β) / (1 - α)) * U_fn x) ((α / (1 - α)) * (S_fn x - 1))
          (pcr_bary2 t x / β) ?_ ?_
        · have hstot := hSumT x
          have hb0 : pcr_bary0 t x = 1 - pcr_bary1 t x - pcr_bary2 t x := by linarith
          dsimp [U_fn, S_fn]; rw [hb0]
          field_simp [h1α_ne, h1β_ne, hα_ne, hβ_ne]; ring
        · calc (((1 - β) / (1 - α)) * U_fn x) • pab + ((α / (1 - α)) * (S_fn x - 1)) • B +
                (pcr_bary2 t x / β) • pac
              = pcr_bary0 t x • A + pcr_bary1 t x • B + pcr_bary2 t x • C := by
                  have hstot := hSumT x
                  have hb0 : pcr_bary0 t x = 1 - pcr_bary1 t x - pcr_bary2 t x := by linarith
                  dsimp [U_fn, S_fn, pab, pac]; rw [hb0, hpab_eq, hpac_eq]
                  ext <;> dsimp <;> field_simp [h1α_ne, h1β_ne, hα_ne, hβ_ne] <;> ring
            _ = x := hRecT x
      have hCoords3 : ∀ x : ℝ × ℝ,
          pcr_bary0 s₃ x = pcr_bary1 t x ∧
          pcr_bary1 s₃ x = -β * U_fn x ∧
          pcr_bary2 s₃ x = pcr_bary0 t x / (1 - β) := by
        intro x
        refine hUniq3 x (pcr_bary1 t x) (-β * U_fn x) (pcr_bary0 t x / (1 - β)) ?_ ?_
        · have hstot := hSumT x
          have hb0 : pcr_bary0 t x = 1 - pcr_bary1 t x - pcr_bary2 t x := by linarith
          dsimp [U_fn]; rw [hb0]
          field_simp [h1β_ne, hβ_ne]; ring
        · calc pcr_bary1 t x • B + (-β * U_fn x) • C + (pcr_bary0 t x / (1 - β)) • pac
              = pcr_bary0 t x • A + pcr_bary1 t x • B + pcr_bary2 t x • C := by
                  dsimp [U_fn, pac]; rw [hpac_eq]
                  ext <;> dsimp <;> field_simp [h1β_ne, hβ_ne] <;> ring
            _ = x := hRecT x
      have hpab_in_t : pab ∈ triHull2D t := by
        dsimp [pab]; rw [hpab_eq]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp [A]))
          (subset_convexHull ℝ _ (by simp [B])) (le_of_lt h1α_pos) (le_of_lt hα0) (by ring)
      have hpac_in_t : pac ∈ triHull2D t := by
        dsimp [pac]; rw [hpac_eq]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp [A]))
          (subset_convexHull ℝ _ (by simp [C])) (le_of_lt h1β_pos) (le_of_lt hβ0) (by ring)
      have hSub1 : triHull2D s₁ ⊆ triHull2D t := by
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro z (rfl | rfl | rfl)
        · exact subset_convexHull ℝ _ (by simp [s₁, A])
        · exact hpab_in_t
        · exact hpac_in_t
      have hSub2 : triHull2D s₂ ⊆ triHull2D t := by
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro z (rfl | rfl | rfl)
        · exact hpab_in_t
        · exact subset_convexHull ℝ _ (by simp [s₂, B])
        · exact hpac_in_t
      have hSub3 : triHull2D s₃ ⊆ triHull2D t := by
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro z (rfl | rfl | rfl)
        · exact subset_convexHull ℝ _ (by simp [s₃, B])
        · exact subset_convexHull ℝ _ (by simp [s₃, C])
        · exact hpac_in_t
      have hInter13 : ∀ x : ℝ × ℝ, x ∈ triHull2D s₁ → x ∈ triHull2D s₃ →
          pcr_bary1 t x = 0 ∧ x = pac := by
        intro x hx1 hx3
        obtain ⟨_, hb1, _⟩ := (hHullT x).mp (hSub1 hx1)
        obtain ⟨hs1_0, _, _⟩ := (hHull1 x).mp hx1
        obtain ⟨_, hs3_1, _⟩ := (hHull3 x).mp hx3
        rw [(hCoords1 x).1] at hs1_0
        rw [(hCoords3 x).2.1] at hs3_1
        have hSle1 : S_fn x ≤ 1 := by linarith
        have hUle0 : U_fn x ≤ 0 := by nlinarith
        have hstot := hSumT x
        have hU_mul : pcr_bary0 t x ≤ (1 - β) * (pcr_bary2 t x / β) := by
          dsimp [U_fn] at hUle0
          have := mul_le_mul_of_nonneg_left (sub_nonpos.mp hUle0) (le_of_lt h1β_pos)
          rwa [mul_div_cancel₀ _ h1β_ne] at this
        have hb1_div : pcr_bary1 t x ≤ pcr_bary1 t x / α := by
          rw [le_div_iff₀ hα0]; nlinarith
        have hcalc : (1 - β) * (pcr_bary2 t x / β) + pcr_bary2 t x = pcr_bary2 t x / β := by
          field_simp [hβ_ne]; ring
        have hS_def : S_fn x = pcr_bary1 t x / α + pcr_bary2 t x / β := rfl
        have hb1_eq_div : pcr_bary1 t x / α = pcr_bary1 t x := by linarith
        have hb1_zero : pcr_bary1 t x = 0 := by
          have := congrArg (α * ·) hb1_eq_div
          change α * (pcr_bary1 t x / α) = α * pcr_bary1 t x at this
          rw [mul_div_cancel₀ _ hα_ne] at this
          nlinarith
        have hb2_div_1 : pcr_bary2 t x / β = 1 := by linarith
        have hb2_eq : pcr_bary2 t x = β := by
          have := congrArg (· * β) hb2_div_1
          change (pcr_bary2 t x / β) * β = 1 * β at this
          rwa [div_mul_cancel₀ _ hβ_ne, one_mul] at this
        have hb0_eq : pcr_bary0 t x = 1 - β := by linarith
        refine ⟨hb1_zero, ?_⟩
        calc x = pcr_bary0 t x • A + pcr_bary1 t x • B + pcr_bary2 t x • C := (hRecT x).symm
          _ = (1 - β) • A + β • C := by rw [hb0_eq, hb1_zero, hb2_eq, zero_smul, add_zero]
          _ = pac := hpac_eq.symm
      have hSplit12 : triHull2D s₁ ∩ triHull2D s₂ =
          convexHull ℝ (pcr_triVerts2D s₁ ∩ pcr_triVerts2D s₂) := by
        apply Set.Subset.antisymm
        · intro x ⟨hx1, hx2⟩
          obtain ⟨u0, _, _⟩ := (hHull1 x).mp hx1
          obtain ⟨_, v1, _⟩ := (hHull2 x).mp hx2
          rw [(hCoords1 x).1] at u0
          rw [(hCoords2 x).2.1] at v1
          have hpos_coeff : 0 < α / (1 - α) := div_pos hα0 h1α_pos
          have hSge1 : 1 ≤ S_fn x := by nlinarith
          have hb0_z : pcr_bary0 s₁ x = 0 := by rw [(hCoords1 x).1]; linarith
          have hx_seg : x ∈ segment ℝ pab pac := ((hSeg1 x hx1).2.1).mpr hb0_z
          rw [← convexHull_pair] at hx_seg
          refine convexHull_mono ?_ hx_seg
          rintro z (rfl | rfl) <;> simp [pcr_triVerts2D, s₁, s₂]
        · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
            (convexHull_mono Set.inter_subset_right)
      have hSplit23 : triHull2D s₂ ∩ triHull2D s₃ =
          convexHull ℝ (pcr_triVerts2D s₂ ∩ pcr_triVerts2D s₃) := by
        apply Set.Subset.antisymm
        · intro x ⟨hx2, hx3⟩
          obtain ⟨v0, _, _⟩ := (hHull2 x).mp hx2
          obtain ⟨_, w1, _⟩ := (hHull3 x).mp hx3
          rw [(hCoords2 x).1] at v0
          rw [(hCoords3 x).2.1] at w1
          have hpos_coeff : 0 < (1 - β) / (1 - α) := div_pos h1β_pos h1α_pos
          have hU0 : U_fn x = 0 := by nlinarith
          have hb1_z : pcr_bary1 s₃ x = 0 := by rw [(hCoords3 x).2.1, hU0, mul_zero]
          have hx_seg : x ∈ segment ℝ pac B := ((hSeg3 x hx3).2.2).mpr hb1_z
          rw [← convexHull_pair] at hx_seg
          refine convexHull_mono ?_ hx_seg
          rintro z (rfl | rfl) <;> simp [pcr_triVerts2D, s₂, s₃]
        · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
            (convexHull_mono Set.inter_subset_right)
      have hSplit13 : triHull2D s₁ ∩ triHull2D s₃ =
          convexHull ℝ (pcr_triVerts2D s₁ ∩ pcr_triVerts2D s₃) := by
        apply Set.Subset.antisymm
        · intro x ⟨hx1, hx3⟩
          rw [(hInter13 x hx1 hx3).2]
          exact subset_convexHull ℝ _ (by simp [pcr_triVerts2D, s₁, s₃])
        · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
            (convexHull_mono Set.inter_subset_right)
      dsimp only [LocalSpec, pcr_cutCase2Head2D]
      change [s₁, s₂, s₃] ≠ [] ∧ _
      refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl; exact hDs₁; exact hDs₂; exact hDs₃
      · apply Set.Subset.antisymm
        · intro x hx
          simp only [Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with ⟨s, rfl | rfl | rfl, hxs⟩
          · exact hSub1 hxs
          · exact hSub2 hxs
          · exact hSub3 hxs
        · intro x hx
          obtain ⟨ht0, ht1, ht2⟩ := (hHullT x).mp hx
          simp only [Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false]
          rcases le_total (S_fn x) 1 with hSle | hSge
          · refine ⟨s₁, Or.inl rfl, (hHull1 x).mpr ?_⟩
            rw [(hCoords1 x).1, (hCoords1 x).2.1, (hCoords1 x).2.2]
            exact ⟨by linarith, div_nonneg ht1 (le_of_lt hα0), div_nonneg ht2 (le_of_lt hβ0)⟩
          · rcases le_total 0 (U_fn x) with hUge | hUle
            · refine ⟨s₂, Or.inr (Or.inl rfl), (hHull2 x).mpr ?_⟩
              rw [(hCoords2 x).1, (hCoords2 x).2.1, (hCoords2 x).2.2]
              exact ⟨mul_nonneg (div_nonneg (le_of_lt h1β_pos) (le_of_lt h1α_pos)) hUge,
                     mul_nonneg (div_nonneg (le_of_lt hα0) (le_of_lt h1α_pos)) (by linarith),
                     div_nonneg ht2 (le_of_lt hβ0)⟩
            · refine ⟨s₃, Or.inr (Or.inr rfl), (hHull3 x).mpr ?_⟩
              rw [(hCoords3 x).1, (hCoords3 x).2.1, (hCoords3 x).2.2]
              exact ⟨ht1, by nlinarith, div_nonneg ht0 (le_of_lt h1β_pos)⟩
      · intro s hs x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        obtain ⟨_, _, hUniqT, _, _, _, _⟩ := pcr_bary_props t hD
        rw [hIntT]
        rcases hs with rfl | rfl | rfl
        · obtain ⟨u0, u1, u2⟩ := (hInt1 x).mp hx
          obtain ⟨hsum1_fn, hRec1, _, _, _, _, _⟩ := pcr_bary_props s₁ hDs₁
          let c0 := pcr_bary0 s₁ x; let c1 := pcr_bary1 s₁ x; let c2 := pcr_bary2 s₁ x
          have hc0 : 0 < c0 := u0; have hc1 : 0 < c1 := u1; have hc2 : 0 < c2 := u2
          have hsum1 : c0 + c1 + c2 = 1 := hsum1_fn x
          have hx_eq : (c0 + (1 - α) * c1 + (1 - β) * c2) • A + (α * c1) • B + (β * c2) • C = x := by
            calc (c0 + (1 - α) * c1 + (1 - β) * c2) • A + (α * c1) • B + (β * c2) • C
                = c0 • A + c1 • pab + c2 • pac := by
                    dsimp [pab, pac]; rw [hpab_eq, hpac_eq]; ext <;> dsimp <;> ring
              _ = x := hRec1 x
          obtain ⟨eb0, eb1, eb2⟩ := hUniqT x _ _ _ (by linarith) hx_eq
          rw [eb0, eb1, eb2]
          exact ⟨by nlinarith, mul_pos hα0 hc1, mul_pos hβ0 hc2⟩
        · obtain ⟨v0, v1, v2⟩ := (hInt2 x).mp hx
          obtain ⟨hsum2_fn, hRec2, _, _, _, _, _⟩ := pcr_bary_props s₂ hDs₂
          let c0 := pcr_bary0 s₂ x; let c1 := pcr_bary1 s₂ x; let c2 := pcr_bary2 s₂ x
          have hc0 : 0 < c0 := v0; have hc1 : 0 < c1 := v1; have hc2 : 0 < c2 := v2
          have hsum2 : c0 + c1 + c2 = 1 := hsum2_fn x
          have hx_eq : ((1 - α) * c0 + (1 - β) * c2) • A + (α * c0 + c1) • B + (β * c2) • C = x := by
            calc ((1 - α) * c0 + (1 - β) * c2) • A + (α * c0 + c1) • B + (β * c2) • C
                = c0 • pab + c1 • B + c2 • pac := by
                    dsimp [pab, pac]; rw [hpab_eq, hpac_eq]; ext <;> dsimp <;> ring
              _ = x := hRec2 x
          obtain ⟨eb0, eb1, eb2⟩ := hUniqT x _ _ _ (by linarith) hx_eq
          rw [eb0, eb1, eb2]
          exact ⟨by nlinarith, by nlinarith, mul_pos hβ0 hc2⟩
        · obtain ⟨w0, w1, w2⟩ := (hInt3 x).mp hx
          obtain ⟨hsum3_fn, hRec3, _, _, _, _, _⟩ := pcr_bary_props s₃ hDs₃
          let c0 := pcr_bary0 s₃ x; let c1 := pcr_bary1 s₃ x; let c2 := pcr_bary2 s₃ x
          have hc0 : 0 < c0 := w0; have hc1 : 0 < c1 := w1; have hc2 : 0 < c2 := w2
          have hsum3 : c0 + c1 + c2 = 1 := hsum3_fn x
          have hx_eq : ((1 - β) * c2) • A + c0 • B + (c1 + β * c2) • C = x := by
            calc ((1 - β) * c2) • A + c0 • B + (c1 + β * c2) • C
                = c0 • B + c1 • C + c2 • pac := by
                    dsimp [pac]; rw [hpac_eq]; ext <;> dsimp <;> ring
              _ = x := hRec3 x
          obtain ⟨eb0, eb1, eb2⟩ := hUniqT x _ _ _ (by linarith) hx_eq
          rw [eb0, eb1, eb2]
          exact ⟨mul_pos h1β_pos hc2, hc0, by nlinarith⟩
      · rw [List.pairwise_cons, List.pairwise_cons]
        refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
        · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · rw [Set.disjoint_left]; intro x hx1 hx2
            obtain ⟨u0, _, _⟩ := (hInt1 x).mp hx1
            obtain ⟨_, v1, _⟩ := (hInt2 x).mp hx2
            rw [(hCoords1 x).1] at u0
            rw [(hCoords2 x).2.1] at v1
            have hpos_coeff : 0 < α / (1 - α) := div_pos hα0 h1α_pos
            nlinarith
          · rw [Set.disjoint_left]; intro x hx1 hx3
            obtain ⟨w0, _, _⟩ := (hInt3 x).mp hx3
            rw [(hCoords3 x).1] at w0
            linarith [(hInter13 x hx1.1 hx3.1).1]
        · intro s hs; simp only [List.mem_singleton] at hs; subst hs
          rw [Set.disjoint_left]; intro x hx2 hx3
          obtain ⟨v0, _, _⟩ := (hInt2 x).mp hx2
          obtain ⟨_, w1, _⟩ := (hInt3 x).mp hx3
          rw [(hCoords2 x).1] at v0
          rw [(hCoords3 x).2.1] at w1
          have hpos_coeff : 0 < (1 - β) / (1 - α) := div_pos h1β_pos h1α_pos
          nlinarith
      · intro a ha b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · rw [Set.inter_self, Set.inter_self]; rfl
        · exact hSplit12
        · exact hSplit13
        · rw [Set.inter_comm, Set.inter_comm (pcr_triVerts2D s₂)]; exact hSplit12
        · rw [Set.inter_self, Set.inter_self]; rfl
        · exact hSplit23
        · rw [Set.inter_comm, Set.inter_comm (pcr_triVerts2D s₃)]; exact hSplit13
        · rw [Set.inter_comm, Set.inter_comm (pcr_triVerts2D s₃)]; exact hSplit23
        · rw [Set.inter_self, Set.inter_self]; rfl
      · intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        · rcases hSplitSigns with ⟨hlA, _, _⟩ | ⟨hlA, _, _⟩
          · exact Or.inl ((hSignDefVerts n c s₁).1 ⟨le_of_lt hlA, le_of_eq hlpab, le_of_eq hlpac⟩)
          · exact Or.inr ((hSignDefVerts n c s₁).2 ⟨le_of_lt hlA, le_of_eq hlpab.symm, le_of_eq hlpac.symm⟩)
        · rcases hSplitSigns with ⟨_, hlB, _⟩ | ⟨_, hlB, _⟩
          · exact Or.inr ((hSignDefVerts n c s₂).2 ⟨le_of_eq hlpab.symm, le_of_lt hlB, le_of_eq hlpac.symm⟩)
          · exact Or.inl ((hSignDefVerts n c s₂).1 ⟨le_of_eq hlpab, le_of_lt hlB, le_of_eq hlpac⟩)
        · rcases hSplitSigns with ⟨_, hlB, hlC⟩ | ⟨_, hlB, hlC⟩
          · exact Or.inr ((hSignDefVerts n c s₃).2 ⟨le_of_lt hlB, le_of_lt hlC, le_of_eq hlpac.symm⟩)
          · exact Or.inl ((hSignDefVerts n c s₃).1 ⟨le_of_lt hlB, le_of_lt hlC, le_of_eq hlpac⟩)
      · intro s hs w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
        · exact Or.inl (by simp [pcr_triVerts2D])
        · exact Or.inr ⟨A, by simp [pcr_triVerts2D, A], B, by simp [pcr_triVerts2D, B], hOppAB, rfl, hpab_open⟩
        · exact Or.inr ⟨A, by simp [pcr_triVerts2D, A], C, by simp [pcr_triVerts2D, C], hOppAC, rfl, hpac_open⟩
        · exact Or.inr ⟨A, by simp [pcr_triVerts2D, A], B, by simp [pcr_triVerts2D, B], hOppAB, rfl, hpab_open⟩
        · exact Or.inl (by simp [pcr_triVerts2D])
        · exact Or.inr ⟨A, by simp [pcr_triVerts2D, A], C, by simp [pcr_triVerts2D, C], hOppAC, rfl, hpac_open⟩
        · exact Or.inl (by simp [pcr_triVerts2D])
        · exact Or.inl (by simp [pcr_triVerts2D])
        · exact Or.inr ⟨A, by simp [pcr_triVerts2D, A], C, by simp [pcr_triVerts2D, C], hOppAC, rfl, hpac_open⟩
      · intro u v huv hsign
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exfalso; rcases hSplitSigns with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rcases hsign with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> linarith
        · exact ⟨s₃, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), Or.inl ⟨rfl, rfl⟩⟩
        · exfalso; rcases hSplitSigns with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> rcases hsign with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> linarith
        · exfalso; rcases hSplitSigns with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rcases hsign with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> linarith
        · exact ⟨s₃, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        · exfalso; rcases hSplitSigns with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> rcases hsign with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> linarith
    refine ⟨?_, ?_⟩
    · intro n c t hD
      change LocalSpec n c t (pcr_cutSingleTri2D n c t)
      unfold pcr_cutSingleTri2D
      dsimp only
      let lA := pcr_planeEval2D n c t.1
      let lB := pcr_planeEval2D n c t.2.1
      let lC := pcr_planeEval2D n c t.2.2
      change LocalSpec n c t (if (lA ≤ 0 ∧ lB ≤ 0 ∧ lC ≤ 0) ∨ (0 ≤ lA ∧ 0 ≤ lB ∧ 0 ≤ lC) then [t]
        else if lA = 0 then pcr_cutCase1Head2D n c t
        else if lB = 0 then pcr_cutCase1Head2D n c (pcr_rotTri2D t)
        else if lC = 0 then pcr_cutCase1Head2D n c (pcr_rotTri2D (pcr_rotTri2D t))
        else if (0 < lB ∧ 0 < lC) ∨ (lB < 0 ∧ lC < 0) then pcr_cutCase2Head2D n c t
        else if (0 < lC ∧ 0 < lA) ∨ (lC < 0 ∧ lA < 0) then pcr_cutCase2Head2D n c (pcr_rotTri2D t)
        else pcr_cutCase2Head2D n c (pcr_rotTri2D (pcr_rotTri2D t)))
      split_ifs with h0 hzA hzB hzC hBC hCA
      · refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s hs; rcases List.mem_singleton.mp hs with rfl; exact hD
        · ext x; simp
        · intro s hs; rcases List.mem_singleton.mp hs with rfl; exact Set.Subset.rfl
        · exact List.pairwise_singleton _ _
        · intro s₁ hs₁ s₂ hs₂
          rcases List.mem_singleton.mp hs₁ with rfl
          rcases List.mem_singleton.mp hs₂ with rfl
          rw [Set.inter_self, Set.inter_self]; rfl
        · intro s hs; rcases List.mem_singleton.mp hs with rfl
          rcases h0 with hneg | hpos
          · exact Or.inl ((hSignDefVerts n c s).1 hneg)
          · exact Or.inr ((hSignDefVerts n c s).2 hpos)
        · intro s hs w hw; rcases List.mem_singleton.mp hs with rfl; exact Or.inl hw
        · intro u v huv _; exact ⟨t, by simp, huv⟩
      · apply hCase1HeadSpec n c t hD hzA
        change (lB < 0 ∧ 0 < lC) ∨ (lC < 0 ∧ 0 < lB)
        rcases lt_trichotomy lB 0 with hb_lt | hb_eq | hb_gt <;>
          rcases lt_trichotomy lC 0 with hc_lt | hc_eq | hc_gt
        · exfalso; exact h0 (Or.inl ⟨le_of_eq hzA, le_of_lt hb_lt, le_of_lt hc_lt⟩)
        · exfalso; exact h0 (Or.inl ⟨le_of_eq hzA, le_of_lt hb_lt, le_of_eq hc_eq⟩)
        · exact Or.inl ⟨hb_lt, hc_gt⟩
        · exfalso; exact h0 (Or.inl ⟨le_of_eq hzA, le_of_eq hb_eq, le_of_lt hc_lt⟩)
        · exfalso; exact h0 (Or.inl ⟨le_of_eq hzA, le_of_eq hb_eq, le_of_eq hc_eq⟩)
        · exfalso; exact h0 (Or.inr ⟨le_of_eq hzA.symm, le_of_eq hb_eq.symm, le_of_lt hc_gt⟩)
        · exact Or.inr ⟨hc_lt, hb_gt⟩
        · exfalso; exact h0 (Or.inr ⟨le_of_eq hzA.symm, le_of_lt hb_gt, le_of_eq hc_eq.symm⟩)
        · exfalso; exact h0 (Or.inr ⟨le_of_eq hzA.symm, le_of_lt hb_gt, le_of_lt hc_gt⟩)
      · apply hRotSpec
        apply hCase1HeadSpec n c (pcr_rotTri2D t) (by rw [hRotDet]; exact hD) hzB
        change (lC < 0 ∧ 0 < lA) ∨ (lA < 0 ∧ 0 < lC)
        rcases lt_or_gt_of_ne hzA with ha_lt | ha_gt <;>
          rcases lt_trichotomy lC 0 with hc_lt | hc_eq | hc_gt
        · exfalso; exact h0 (Or.inl ⟨le_of_lt ha_lt, le_of_eq hzB, le_of_lt hc_lt⟩)
        · exfalso; exact h0 (Or.inl ⟨le_of_lt ha_lt, le_of_eq hzB, le_of_eq hc_eq⟩)
        · exact Or.inr ⟨ha_lt, hc_gt⟩
        · exact Or.inl ⟨hc_lt, ha_gt⟩
        · exfalso; exact h0 (Or.inr ⟨le_of_lt ha_gt, le_of_eq hzB.symm, le_of_eq hc_eq.symm⟩)
        · exfalso; exact h0 (Or.inr ⟨le_of_lt ha_gt, le_of_eq hzB.symm, le_of_lt hc_gt⟩)
      · apply hRotSpec; apply hRotSpec
        apply hCase1HeadSpec n c (pcr_rotTri2D (pcr_rotTri2D t)) (by rw [hRotDet, hRotDet]; exact hD) hzC
        change (lA < 0 ∧ 0 < lB) ∨ (lB < 0 ∧ 0 < lA)
        rcases lt_or_gt_of_ne hzA with ha_lt | ha_gt <;>
          rcases lt_or_gt_of_ne hzB with hb_lt | hb_gt
        · exfalso; exact h0 (Or.inl ⟨le_of_lt ha_lt, le_of_lt hb_lt, le_of_eq hzC⟩)
        · exact Or.inl ⟨ha_lt, hb_gt⟩
        · exact Or.inr ⟨hb_lt, ha_gt⟩
        · exfalso; exact h0 (Or.inr ⟨le_of_lt ha_gt, le_of_lt hb_gt, le_of_eq hzC.symm⟩)
      · apply hCase2HeadSpec n c t hD
        change (lA < 0 ∧ 0 < lB ∧ 0 < lC) ∨ (0 < lA ∧ lB < 0 ∧ lC < 0)
        rcases hBC with ⟨hb, hc⟩ | ⟨hb, hc⟩
        · rcases lt_or_gt_of_ne hzA with ha_lt | ha_gt
          · exact Or.inl ⟨ha_lt, hb, hc⟩
          · exfalso; exact h0 (Or.inr ⟨le_of_lt ha_gt, le_of_lt hb, le_of_lt hc⟩)
        · rcases lt_or_gt_of_ne hzA with ha_lt | ha_gt
          · exfalso; exact h0 (Or.inl ⟨le_of_lt ha_lt, le_of_lt hb, le_of_lt hc⟩)
          · exact Or.inr ⟨ha_gt, hb, hc⟩
      · apply hRotSpec
        apply hCase2HeadSpec n c (pcr_rotTri2D t) (by rw [hRotDet]; exact hD)
        change (lB < 0 ∧ 0 < lC ∧ 0 < lA) ∨ (0 < lB ∧ lC < 0 ∧ lA < 0)
        rcases hCA with ⟨hc, ha⟩ | ⟨hc, ha⟩
        · rcases lt_or_gt_of_ne hzB with hb_lt | hb_gt
          · exact Or.inl ⟨hb_lt, hc, ha⟩
          · exfalso; exact h0 (Or.inr ⟨le_of_lt ha, le_of_lt hb_gt, le_of_lt hc⟩)
        · rcases lt_or_gt_of_ne hzB with hb_lt | hb_gt
          · exfalso; exact h0 (Or.inl ⟨le_of_lt ha, le_of_lt hb_lt, le_of_lt hc⟩)
          · exact Or.inr ⟨hb_gt, hc, ha⟩
      · apply hRotSpec; apply hRotSpec
        apply hCase2HeadSpec n c (pcr_rotTri2D (pcr_rotTri2D t)) (by rw [hRotDet, hRotDet]; exact hD)
        change (lC < 0 ∧ 0 < lA ∧ 0 < lB) ∨ (0 < lC ∧ lA < 0 ∧ lB < 0)
        rcases lt_or_gt_of_ne hzA with ha_lt | ha_gt <;>
          rcases lt_or_gt_of_ne hzB with hb_lt | hb_gt <;>
          rcases lt_or_gt_of_ne hzC with hc_lt | hc_gt
        · exfalso; exact h0 (Or.inl ⟨le_of_lt ha_lt, le_of_lt hb_lt, le_of_lt hc_lt⟩)
        · exact Or.inr ⟨hc_gt, ha_lt, hb_lt⟩
        · exfalso; exact hCA (Or.inr ⟨hc_lt, ha_lt⟩)
        · exfalso; exact hBC (Or.inl ⟨hb_gt, hc_gt⟩)
        · exfalso; exact hBC (Or.inr ⟨hb_lt, hc_lt⟩)
        · exfalso; exact hCA (Or.inl ⟨hc_gt, ha_gt⟩)
        · exact Or.inl ⟨hc_lt, ha_gt, hb_gt⟩
        · exfalso; exact h0 (Or.inr ⟨le_of_lt ha_gt, le_of_lt hb_gt, le_of_lt hc_gt⟩)
    · clear hCase1HeadSpec hCase2HeadSpec hRotSpec hRotDet hSignDefVerts LocalSpec
      intro n c t₁ t₂ s₁ s₂ hD₁ hD₂ hDisj hConfT hSub₁ hSub₂ hSign₁ hSign₂ hOrig₁ hOrig₂
      have hTwoPtHullInter : ∀ (a b : ℝ × ℝ) (S₁ S₂ : Set (ℝ × ℝ)),
          S₁ ⊆ ({a, b} : Set (ℝ × ℝ)) → S₂ ⊆ ({a, b} : Set (ℝ × ℝ)) →
          convexHull ℝ S₁ ∩ convexHull ℝ S₂ ⊆ convexHull ℝ (S₁ ∩ S₂) := by
        intro a b S₁ S₂ hS₁ hS₂ x ⟨hx₁, hx₂⟩
        by_cases ha1 : a ∈ S₁ <;> by_cases hb1 : b ∈ S₁ <;>
          by_cases ha2 : a ∈ S₂ <;> by_cases hb2 : b ∈ S₂
        · refine convexHull_mono ?_ hx₁
          intro z hz; rcases hS₁ hz with rfl | rfl; exact ⟨ha1, ha2⟩; exact ⟨hb1, hb2⟩
        · have hS₂_sub : S₂ ⊆ {a} := fun z hz => by
            rcases hS₂ hz with rfl | rfl; rfl; exact absurd hz hb2
          have hxa : x = a := by
            have := convexHull_mono hS₂_sub hx₂; rwa [convexHull_singleton] at this
          subst hxa; exact subset_convexHull ℝ _ ⟨ha1, ha2⟩
        · have hS₂_sub : S₂ ⊆ {b} := fun z hz => by
            rcases hS₂ hz with rfl | rfl; exact absurd hz ha2; rfl
          have hxb : x = b := by
            have := convexHull_mono hS₂_sub hx₂; rwa [convexHull_singleton] at this
          subst hxb; exact subset_convexHull ℝ _ ⟨hb1, hb2⟩
        · have hS₂_emp : S₂ = ∅ := Set.eq_empty_of_forall_notMem fun z hz => by
            rcases hS₂ hz with rfl | rfl; exact ha2 hz; exact hb2 hz
          rw [hS₂_emp, convexHull_empty] at hx₂; exact hx₂.elim
        · have hS₁_sub : S₁ ⊆ {a} := fun z hz => by
            rcases hS₁ hz with rfl | rfl; rfl; exact absurd hz hb1
          have hxa : x = a := by
            have := convexHull_mono hS₁_sub hx₁; rwa [convexHull_singleton] at this
          subst hxa; exact subset_convexHull ℝ _ ⟨ha1, ha2⟩
        · have hS₁_sub : S₁ ⊆ {a} := fun z hz => by
            rcases hS₁ hz with rfl | rfl; rfl; exact absurd hz hb1
          have hxa : x = a := by
            have := convexHull_mono hS₁_sub hx₁; rwa [convexHull_singleton] at this
          subst hxa; exact subset_convexHull ℝ _ ⟨ha1, ha2⟩
        · have hS₁_sub : S₁ ⊆ {a} := fun z hz => by
            rcases hS₁ hz with rfl | rfl; rfl; exact absurd hz hb1
          have hS₂_sub : S₂ ⊆ {b} := fun z hz => by
            rcases hS₂ hz with rfl | rfl; exact absurd hz ha2; rfl
          have hxa : x = a := by
            have := convexHull_mono hS₁_sub hx₁; rwa [convexHull_singleton] at this
          have hxb : x = b := by
            have := convexHull_mono hS₂_sub hx₂; rwa [convexHull_singleton] at this
          have hab_eq : a = b := hxa.symm.trans hxb
          subst hab_eq; subst hxa
          exact subset_convexHull ℝ _ ⟨ha1, hb2⟩
        · have hS₂_emp : S₂ = ∅ := Set.eq_empty_of_forall_notMem fun z hz => by
            rcases hS₂ hz with rfl | rfl; exact ha2 hz; exact hb2 hz
          rw [hS₂_emp, convexHull_empty] at hx₂; exact hx₂.elim
        · have hS₁_sub : S₁ ⊆ {b} := fun z hz => by
            rcases hS₁ hz with rfl | rfl; exact absurd hz ha1; rfl
          have hxb : x = b := by
            have := convexHull_mono hS₁_sub hx₁; rwa [convexHull_singleton] at this
          subst hxb; exact subset_convexHull ℝ _ ⟨hb1, hb2⟩
        · have hS₁_sub : S₁ ⊆ {b} := fun z hz => by
            rcases hS₁ hz with rfl | rfl; exact absurd hz ha1; rfl
          have hS₂_sub : S₂ ⊆ {a} := fun z hz => by
            rcases hS₂ hz with rfl | rfl; rfl; exact absurd hz hb2
          have hxb : x = b := by
            have := convexHull_mono hS₁_sub hx₁; rwa [convexHull_singleton] at this
          have hxa : x = a := by
            have := convexHull_mono hS₂_sub hx₂; rwa [convexHull_singleton] at this
          have hba_eq : b = a := hxb.symm.trans hxa
          subst hba_eq; subst hxb
          exact subset_convexHull ℝ _ ⟨hb1, ha2⟩
        · have hS₁_sub : S₁ ⊆ {b} := fun z hz => by
            rcases hS₁ hz with rfl | rfl; exact absurd hz ha1; rfl
          have hxb : x = b := by
            have := convexHull_mono hS₁_sub hx₁; rwa [convexHull_singleton] at this
          subst hxb; exact subset_convexHull ℝ _ ⟨hb1, hb2⟩
        · have hS₂_emp : S₂ = ∅ := Set.eq_empty_of_forall_notMem fun z hz => by
            rcases hS₂ hz with rfl | rfl; exact ha2 hz; exact hb2 hz
          rw [hS₂_emp, convexHull_empty] at hx₂; exact hx₂.elim
        · have hS₁_emp : S₁ = ∅ := Set.eq_empty_of_forall_notMem fun z hz => by
            rcases hS₁ hz with rfl | rfl; exact ha1 hz; exact hb1 hz
          rw [hS₁_emp, convexHull_empty] at hx₁; exact hx₁.elim
        · have hS₁_emp : S₁ = ∅ := Set.eq_empty_of_forall_notMem fun z hz => by
            rcases hS₁ hz with rfl | rfl; exact ha1 hz; exact hb1 hz
          rw [hS₁_emp, convexHull_empty] at hx₁; exact hx₁.elim
        · have hS₁_emp : S₁ = ∅ := Set.eq_empty_of_forall_notMem fun z hz => by
            rcases hS₁ hz with rfl | rfl; exact ha1 hz; exact hb1 hz
          rw [hS₁_emp, convexHull_empty] at hx₁; exact hx₁.elim
        · have hS₁_emp : S₁ = ∅ := Set.eq_empty_of_forall_notMem fun z hz => by
            rcases hS₁ hz with rfl | rfl; exact ha1 hz; exact hb1 hz
          rw [hS₁_emp, convexHull_empty] at hx₁; exact hx₁.elim
      have hEdgeTraceOrig : ∀ {t s : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)} {U V : ℝ × ℝ},
          0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
          triHull2D s ⊆ triHull2D t →
          (∀ w ∈ pcr_triVerts2D s,
            w ∈ pcr_triVerts2D t ∨
            ∃ X ∈ pcr_triVerts2D t, ∃ Y ∈ pcr_triVerts2D t,
              ((pcr_planeEval2D n c X < 0 ∧ 0 < pcr_planeEval2D n c Y) ∨
               (pcr_planeEval2D n c Y < 0 ∧ 0 < pcr_planeEval2D n c X)) ∧
              w = pcr_edgeCutPt2D n c X Y ∧ w ∈ openSegment ℝ X Y) →
          U ∈ pcr_triVerts2D t → V ∈ pcr_triVerts2D t → U ≠ V →
          (∀ x ∈ triHull2D s ∩ segment ℝ U V,
            x ∈ convexHull ℝ (pcr_triVerts2D s ∩ segment ℝ U V)) ∧
          (∀ w ∈ pcr_triVerts2D s ∩ segment ℝ U V,
            w = U ∨ w = V ∨
            (((pcr_planeEval2D n c U < 0 ∧ 0 < pcr_planeEval2D n c V) ∨
              (pcr_planeEval2D n c V < 0 ∧ 0 < pcr_planeEval2D n c U)) ∧
             w = pcr_edgeCutPt2D n c U V)) := by
        intro t s U V hDt hSub hOrig hUt hVt hUV
        obtain ⟨_, _, hUniqT, hAffT, hHullT, hSegsT, _⟩ := pcr_bary_props t hDt
        obtain ⟨hA0, hA1, hA2⟩ := hUniqT t.1 1 0 0 (by ring) (by simp)
        obtain ⟨hB0, hB1, hB2⟩ := hUniqT t.2.1 0 1 0 (by ring) (by simp)
        obtain ⟨hC0, hC1, hC2⟩ := hUniqT t.2.2 0 0 1 (by ring) (by simp)
        have hCoordExist : ∃ φ : (ℝ × ℝ) → ℝ,
            (∀ z ∈ triHull2D t, 0 ≤ φ z) ∧
            (∀ z ∈ triHull2D t, φ z = 0 ↔ z ∈ segment ℝ U V) ∧
            (∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 → φ (a • x + b • y) = a * φ x + b * φ y) ∧
            (∀ W ∈ pcr_triVerts2D t, φ W = 0 → W = U ∨ W = V) := by
          rcases hUt with rfl | rfl | rfl <;> rcases hVt with rfl | rfl | rfl
          · exact absurd rfl hUV
          · refine ⟨pcr_bary2 t, fun z hz => ((hHullT z).mp hz).2.2,
              fun z hz => (hSegsT z hz).1.symm,
              fun x y a b hab => (hAffT x y a b hab).2.2, ?_⟩
            rintro W (rfl | rfl | rfl) h0
            · exact Or.inl rfl
            · exact Or.inr rfl
            · linarith
          · refine ⟨pcr_bary1 t, fun z hz => ((hHullT z).mp hz).2.1,
              fun z hz => by rw [segment_symm ℝ]; exact (hSegsT z hz).2.2.symm,
              fun x y a b hab => (hAffT x y a b hab).2.1, ?_⟩
            rintro W (rfl | rfl | rfl) h0
            · exact Or.inl rfl
            · linarith
            · exact Or.inr rfl
          · refine ⟨pcr_bary2 t, fun z hz => ((hHullT z).mp hz).2.2,
              fun z hz => by rw [segment_symm ℝ]; exact (hSegsT z hz).1.symm,
              fun x y a b hab => (hAffT x y a b hab).2.2, ?_⟩
            rintro W (rfl | rfl | rfl) h0
            · exact Or.inr rfl
            · exact Or.inl rfl
            · linarith
          · exact absurd rfl hUV
          · refine ⟨pcr_bary0 t, fun z hz => ((hHullT z).mp hz).1,
              fun z hz => (hSegsT z hz).2.1.symm,
              fun x y a b hab => (hAffT x y a b hab).1, ?_⟩
            rintro W (rfl | rfl | rfl) h0
            · linarith
            · exact Or.inl rfl
            · exact Or.inr rfl
          · refine ⟨pcr_bary1 t, fun z hz => ((hHullT z).mp hz).2.1,
              fun z hz => (hSegsT z hz).2.2.symm,
              fun x y a b hab => (hAffT x y a b hab).2.1, ?_⟩
            rintro W (rfl | rfl | rfl) h0
            · exact Or.inr rfl
            · linarith
            · exact Or.inl rfl
          · refine ⟨pcr_bary0 t, fun z hz => ((hHullT z).mp hz).1,
              fun z hz => by rw [segment_symm ℝ]; exact (hSegsT z hz).2.1.symm,
              fun x y a b hab => (hAffT x y a b hab).1, ?_⟩
            rintro W (rfl | rfl | rfl) h0
            · linarith
            · exact Or.inr rfl
            · exact Or.inl rfl
          · exact absurd rfl hUV
        obtain ⟨φ, hφ_nn, hφ_seg, hφ_aff, hφ_vert⟩ := hCoordExist
        refine ⟨?_, ?_⟩
        · rintro x ⟨hxs, hxseg⟩
          have hxt : x ∈ triHull2D t := hSub hxs
          have hφx0 : φ x = 0 := (hφ_seg x hxt).mpr hxseg
          obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, hx_comb⟩ := (pcr_triHull_iff_comb s x).mp hxs
          have hs0 : s.1 ∈ triHull2D t := hSub (subset_convexHull ℝ _ (by simp))
          have hs1 : s.2.1 ∈ triHull2D t := hSub (subset_convexHull ℝ _ (by simp))
          have hs2 : s.2.2 ∈ triHull2D t := hSub (subset_convexHull ℝ _ (by simp))
          have hφ0_nn := hφ_nn s.1 hs0
          have hφ1_nn := hφ_nn s.2.1 hs1
          have hφ2_nn := hφ_nn s.2.2 hs2
          have hφ_comb : φ x = w₀ * φ s.1 + w₁ * φ s.2.1 + w₂ * φ s.2.2 := by
            rw [hx_comb]
            by_cases h12 : w₁ + w₂ = 0
            · have hw₁0 : w₁ = 0 := by linarith
              have hw₂0 : w₂ = 0 := by linarith
              have hw₀1 : w₀ = 1 := by linarith
              rw [hw₀1, hw₁0, hw₂0]; simp
            · let q := (w₁ / (w₁ + w₂)) • s.2.1 + (w₂ / (w₁ + w₂)) • s.2.2
              have hEq : w₀ • s.1 + w₁ • s.2.1 + w₂ • s.2.2 = w₀ • s.1 + (w₁ + w₂) • q := by
                dsimp only [q]; ext <;> dsimp <;> field_simp [h12] <;> ring
              rw [hEq, hφ_aff s.1 q w₀ (w₁ + w₂) (by linarith),
                hφ_aff s.2.1 s.2.2 (w₁ / (w₁ + w₂)) (w₂ / (w₁ + w₂)) (by field_simp [h12])]
              field_simp [h12]; ring
          rw [hφx0] at hφ_comb
          rw [hx_comb]
          refine pcr_filtered_comb3 hw₀ hw₁ hw₂ hwsum ?_ ?_ ?_
          · intro hp
            exact ⟨by simp [pcr_triVerts2D], (hφ_seg s.1 hs0).mp (by nlinarith)⟩
          · intro hp
            exact ⟨by simp [pcr_triVerts2D], (hφ_seg s.2.1 hs1).mp (by nlinarith)⟩
          · intro hp
            exact ⟨by simp [pcr_triVerts2D], (hφ_seg s.2.2 hs2).mp (by nlinarith)⟩
        · rintro w ⟨hws, hwseg⟩
          have hwt : w ∈ triHull2D t := hSub (subset_convexHull ℝ _ hws)
          have hφw0 : φ w = 0 := (hφ_seg w hwt).mpr hwseg
          rcases hOrig w hws with hwt_v | ⟨X, hXt, Y, hYt, hOppXY, hw_cut, hw_open⟩
          · rcases hφ_vert w hwt_v hφw0 with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · rw [openSegment_eq_image] at hw_open
            rcases hw_open with ⟨η, ⟨hη0, hη1⟩, hw_η⟩
            dsimp only at hw_η
            have hXt_h : X ∈ triHull2D t := subset_convexHull ℝ _ hXt
            have hYt_h : Y ∈ triHull2D t := subset_convexHull ℝ _ hYt
            have hφX_nn := hφ_nn X hXt_h
            have hφY_nn := hφ_nn Y hYt_h
            have hφ_sum : (1 - η) * φ X + η * φ Y = 0 := by
              have := hφ_aff X Y (1 - η) η (by ring)
              rw [hw_η, hφw0] at this; exact this.symm
            have hφX0 : φ X = 0 := by nlinarith
            have hφY0 : φ Y = 0 := by nlinarith
            have hXY_ne : X ≠ Y := by
              intro h; subst h; rcases hOppXY with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
            rcases hφ_vert X hXt hφX0 with rfl | rfl <;>
              rcases hφ_vert Y hYt hφY0 with rfl | rfl
            · exact absurd rfl hXY_ne
            · exact Or.inr (Or.inr ⟨hOppXY, hw_cut⟩)
            · right; right
              refine ⟨?_, hw_cut.trans (hCutPtSymm n c X Y)⟩
              rcases hOppXY with h | h; exact Or.inr h; exact Or.inl h
            · exact absurd rfl hXY_ne
      apply Set.Subset.antisymm
      · have hDisj12 : Disjoint (triInt2D t₁) (triHull2D t₂) := pcr_disj_int_hull hD₁ hD₂ hDisj
        let W : Set (ℝ × ℝ) := pcr_triVerts2D t₁ ∩ pcr_triVerts2D t₂
        have hCase1Pt : ∀ U : ℝ × ℝ, W = {U} →
            triHull2D s₁ ∩ triHull2D s₂ ⊆ convexHull ℝ (pcr_triVerts2D s₁ ∩ pcr_triVerts2D s₂) := by
          intro U hW x ⟨hx1, hx2⟩
          have hx_inter : x ∈ triHull2D t₁ ∩ triHull2D t₂ := ⟨hSub₁ hx1, hSub₂ hx2⟩
          rw [hConfT] at hx_inter
          change x ∈ convexHull ℝ W at hx_inter
          rw [hW, convexHull_singleton] at hx_inter
          subst hx_inter
          have hUW : x ∈ W := by rw [hW]; rfl
          have hxs1 : x ∈ pcr_triVerts2D s₁ := pcr_ext_vert hD₁ hSub₁ hUW.1 hx1
          have hxs2 : x ∈ pcr_triVerts2D s₂ := pcr_ext_vert hD₂ hSub₂ hUW.2 hx2
          exact subset_convexHull ℝ _ ⟨hxs1, hxs2⟩
        have hCase2Pt : ∀ U V : ℝ × ℝ, U ≠ V →
            U ∈ pcr_triVerts2D t₁ → V ∈ pcr_triVerts2D t₁ →
            U ∈ pcr_triVerts2D t₂ → V ∈ pcr_triVerts2D t₂ →
            W = {U, V} →
            triHull2D s₁ ∩ triHull2D s₂ ⊆ convexHull ℝ (pcr_triVerts2D s₁ ∩ pcr_triVerts2D s₂) := by
          intro U V hUV hUt₁ hVt₁ hUt₂ hVt₂ hW x ⟨hx1, hx2⟩
          have hx_seg : x ∈ segment ℝ U V := by
            have hx_inter : x ∈ triHull2D t₁ ∩ triHull2D t₂ := ⟨hSub₁ hx1, hSub₂ hx2⟩
            rw [hConfT] at hx_inter
            change x ∈ convexHull ℝ W at hx_inter
            rwa [hW, convexHull_pair] at hx_inter
          let S₁ := pcr_triVerts2D s₁ ∩ segment ℝ U V
          let S₂ := pcr_triVerts2D s₂ ∩ segment ℝ U V
          obtain ⟨hTr₁, hCh₁⟩ := hEdgeTraceOrig hD₁ hSub₁ hOrig₁ hUt₁ hVt₁ hUV
          obtain ⟨hTr₂, hCh₂⟩ := hEdgeTraceOrig hD₂ hSub₂ hOrig₂ hUt₂ hVt₂ hUV
          have hxS₁ : x ∈ convexHull ℝ S₁ := hTr₁ x ⟨hx1, hx_seg⟩
          have hxS₂ : x ∈ convexHull ℝ S₂ := hTr₂ x ⟨hx2, hx_seg⟩
          have hMono : convexHull ℝ (S₁ ∩ S₂) ⊆ convexHull ℝ (pcr_triVerts2D s₁ ∩ pcr_triVerts2D s₂) :=
            convexHull_mono (fun z ⟨hz1, hz2⟩ => ⟨hz1.1, hz2.1⟩)
          apply hMono
          by_cases hOppUV : (pcr_planeEval2D n c U < 0 ∧ 0 < pcr_planeEval2D n c V) ∨
              (pcr_planeEval2D n c V < 0 ∧ 0 < pcr_planeEval2D n c U)
          · let P := pcr_edgeCutPt2D n c U V
            obtain ⟨θ, hθ0, hθ1, hP_eq, _, _⟩ := hCutPtProps n c U V hOppUV
            have hSub3_1 : S₁ ⊆ {U, P} ∨ S₁ ⊆ {P, V} := by
              by_cases hU_in : U ∈ S₁
              · by_cases hV_in : V ∈ S₁
                · exfalso
                  have hUs : U ∈ triHull2D s₁ := subset_convexHull ℝ _ hU_in.1
                  have hVs : V ∈ triHull2D s₁ := subset_convexHull ℝ _ hV_in.1
                  rcases hSign₁ with hneg | hpos <;> rcases hOppUV with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · linarith [hneg V hVs]
                  · linarith [hneg U hUs]
                  · linarith [hpos U hUs]
                  · linarith [hpos V hVs]
                · left; intro w hw
                  rcases hCh₁ w hw with rfl | rfl | ⟨_, rfl⟩
                  · exact Or.inl rfl
                  · exact absurd hw hV_in
                  · exact Or.inr rfl
              · right; intro w hw
                rcases hCh₁ w hw with rfl | rfl | ⟨_, rfl⟩
                · exact absurd hw hU_in
                · exact Or.inr rfl
                · exact Or.inl rfl
            have hSub3_2 : S₂ ⊆ {U, P} ∨ S₂ ⊆ {P, V} := by
              by_cases hU_in : U ∈ S₂
              · by_cases hV_in : V ∈ S₂
                · exfalso
                  have hUs : U ∈ triHull2D s₂ := subset_convexHull ℝ _ hU_in.1
                  have hVs : V ∈ triHull2D s₂ := subset_convexHull ℝ _ hV_in.1
                  rcases hSign₂ with hneg | hpos <;> rcases hOppUV with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · linarith [hneg V hVs]
                  · linarith [hneg U hUs]
                  · linarith [hpos U hUs]
                  · linarith [hpos V hVs]
                · left; intro w hw
                  rcases hCh₂ w hw with rfl | rfl | ⟨_, rfl⟩
                  · exact Or.inl rfl
                  · exact absurd hw hV_in
                  · exact Or.inr rfl
              · right; intro w hw
                rcases hCh₂ w hw with rfl | rfl | ⟨_, rfl⟩
                · exact absurd hw hU_in
                · exact Or.inr rfl
                · exact Or.inl rfl
            have hLineUniq : ∀ a b : ℝ, (1 - a) • U + a • V = (1 - b) • U + b • V → a = b := by
              intro a b heq
              by_contra hne
              apply hUV
              have h1 : (a - b) * (V.1 - U.1) = 0 := by
                have := congrArg Prod.fst heq; dsimp at this; linarith
              have h2 : (a - b) * (V.2 - U.2) = 0 := by
                have := congrArg Prod.snd heq; dsimp at this; linarith
              have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hne
              ext
              · linarith [(mul_eq_zero.mp h1).resolve_left hab_ne]
              · linarith [(mul_eq_zero.mp h2).resolve_left hab_ne]
            have hSegUP_PV : ∀ z : ℝ × ℝ, z ∈ segment ℝ U P → z ∈ segment ℝ P V → z = P := by
              intro z hz1 hz2
              rw [segment_eq_image] at hz1 hz2
              rcases hz1 with ⟨a, ⟨ha0, ha1⟩, rfl⟩
              rcases hz2 with ⟨b, ⟨hb0, hb1⟩, hzeq⟩
              dsimp only at hzeq ⊢
              have hcomb : (1 - a * θ) • U + (a * θ) • V =
                  (1 - (θ + b * (1 - θ))) • U + (θ + b * (1 - θ)) • V := by
                calc (1 - a * θ) • U + (a * θ) • V
                    = (1 - a) • U + a • P := by dsimp [P]; rw [hP_eq]; ext <;> dsimp <;> ring
                  _ = (1 - b) • P + b • V := hzeq.symm
                  _ = (1 - (θ + b * (1 - θ))) • U + (θ + b * (1 - θ)) • V := by
                        dsimp [P]; rw [hP_eq]; ext <;> dsimp <;> ring
              have hparam := hLineUniq (a * θ) (θ + b * (1 - θ)) hcomb
              have ha_eq1 : a = 1 := by nlinarith
              rw [ha_eq1]; simp
            have hPU_ne : P ≠ U := by
              intro h
              have : (1 - θ) • U + θ • V = (1 - (0 : ℝ)) • U + (0 : ℝ) • V := by
                rw [← hP_eq]; change P = _; rw [h]; simp
              linarith [hLineUniq θ 0 this]
            have hPV_ne : P ≠ V := by
              intro h
              have : (1 - θ) • U + θ • V = (1 - (1 : ℝ)) • U + (1 : ℝ) • V := by
                rw [← hP_eq]; change P = _; rw [h]; simp
              linarith [hLineUniq θ 1 this]
            rcases hSub3_1 with h1UP | h1PV <;> rcases hSub3_2 with h2UP | h2PV
            · exact hTwoPtHullInter U P S₁ S₂ h1UP h2UP ⟨hxS₁, hxS₂⟩
            · have hxUP : x ∈ segment ℝ U P := by
                rw [← convexHull_pair]; exact convexHull_mono h1UP hxS₁
              have hxPV : x ∈ segment ℝ P V := by
                rw [← convexHull_pair]; exact convexHull_mono h2PV hxS₂
              have hxP : x = P := hSegUP_PV x hxUP hxPV
              subst hxP
              have hPS₁ : P ∈ S₁ := by
                by_contra hnP
                have hsubU : S₁ ⊆ {U} := fun z hz => by
                  rcases h1UP hz with rfl | rfl; rfl; exact absurd hz hnP
                have := convexHull_mono hsubU hxS₁
                rw [convexHull_singleton] at this
                exact hPU_ne this
              have hPS₂ : P ∈ S₂ := by
                by_contra hnP
                have hsubV : S₂ ⊆ {V} := fun z hz => by
                  rcases h2PV hz with rfl | rfl; exact absurd hz hnP; rfl
                have := convexHull_mono hsubV hxS₂
                rw [convexHull_singleton] at this
                exact hPV_ne this
              exact subset_convexHull ℝ _ ⟨hPS₁, hPS₂⟩
            · have hxPV : x ∈ segment ℝ P V := by
                rw [← convexHull_pair]; exact convexHull_mono h1PV hxS₁
              have hxUP : x ∈ segment ℝ U P := by
                rw [← convexHull_pair]; exact convexHull_mono h2UP hxS₂
              have hxP : x = P := hSegUP_PV x hxUP hxPV
              subst hxP
              have hPS₁ : P ∈ S₁ := by
                by_contra hnP
                have hsubV : S₁ ⊆ {V} := fun z hz => by
                  rcases h1PV hz with rfl | rfl; exact absurd hz hnP; rfl
                have := convexHull_mono hsubV hxS₁
                rw [convexHull_singleton] at this
                exact hPV_ne this
              have hPS₂ : P ∈ S₂ := by
                by_contra hnP
                have hsubU : S₂ ⊆ {U} := fun z hz => by
                  rcases h2UP hz with rfl | rfl; rfl; exact absurd hz hnP
                have := convexHull_mono hsubU hxS₂
                rw [convexHull_singleton] at this
                exact hPU_ne this
              exact subset_convexHull ℝ _ ⟨hPS₁, hPS₂⟩
            · exact hTwoPtHullInter P V S₁ S₂ h1PV h2PV ⟨hxS₁, hxS₂⟩
          · have hSubUV₁ : S₁ ⊆ {U, V} := by
              intro w hw
              rcases hCh₁ w hw with rfl | rfl | ⟨hOpp, _⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hOpp hOppUV
            have hSubUV₂ : S₂ ⊆ {U, V} := by
              intro w hw
              rcases hCh₂ w hw with rfl | rfl | ⟨hOpp, _⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hOpp hOppUV
            exact hTwoPtHullInter U V S₁ S₂ hSubUV₁ hSubUV₂ ⟨hxS₁, hxS₂⟩
        have h12_ne : t₁.1 ≠ t₁.2.1 := fun h => by rw [h, sub_self] at hD₁; simp [det2D] at hD₁
        have h23_ne : t₁.2.1 ≠ t₁.2.2 := fun h => by
          have : det2D (t₁.2.1 - t₁.1) (t₁.2.2 - t₁.1) = 0 := by rw [h]; dsimp [det2D]; ring
          linarith
        have h31_ne : t₁.2.2 ≠ t₁.1 := fun h => by rw [h, sub_self] at hD₁; simp [det2D] at hD₁
        by_cases hA : t₁.1 ∈ pcr_triVerts2D t₂ <;>
          by_cases hB : t₁.2.1 ∈ pcr_triVerts2D t₂ <;>
          by_cases hC : t₁.2.2 ∈ pcr_triVerts2D t₂
        · exfalso
          have hSub12 : triHull2D t₁ ⊆ triHull2D t₂ := by
            refine convexHull_min ?_ (convex_convexHull ℝ _)
            rintro z (rfl | rfl | rfl)
            · exact subset_convexHull ℝ _ hA
            · exact subset_convexHull ℝ _ hB
            · exact subset_convexHull ℝ _ hC
          obtain ⟨_, _, hUniq1, _, _, _, hInt1⟩ := pcr_bary_props t₁ hD₁
          let g₁ : ℝ × ℝ := (1 / 3 : ℝ) • t₁.1 + (1 / 3 : ℝ) • t₁.2.1 + (1 / 3 : ℝ) • t₁.2.2
          obtain ⟨hg0, hg1, hg2⟩ := hUniq1 g₁ (1 / 3) (1 / 3) (1 / 3) (by ring) rfl
          have hg_int1 : g₁ ∈ triInt2D t₁ := (hInt1 g₁).mpr ⟨by linarith, by linarith, by linarith⟩
          exact Set.disjoint_left.mp hDisj12 hg_int1 (hSub12 hg_int1.1)
        · refine hCase2Pt t₁.1 t₁.2.1 h12_ne (by simp [pcr_triVerts2D]) (by simp [pcr_triVerts2D]) hA hB ?_
          ext z; simp only [W, pcr_triVerts2D, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hz2⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hz2 hC
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hA⟩
            · exact ⟨Or.inr (Or.inl rfl), hB⟩
        · refine hCase2Pt t₁.2.2 t₁.1 h31_ne (by simp [pcr_triVerts2D]) (by simp [pcr_triVerts2D]) hC hA ?_
          ext z; simp only [W, pcr_triVerts2D, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hz2⟩
            · exact Or.inr rfl
            · exact absurd hz2 hB
            · exact Or.inl rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inr rfl), hC⟩
            · exact ⟨Or.inl rfl, hA⟩
        · refine hCase1Pt t₁.1 ?_
          ext z; simp only [W, pcr_triVerts2D, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hz2⟩
            · rfl
            · exact absurd hz2 hB
            · exact absurd hz2 hC
          · rintro rfl; exact ⟨Or.inl rfl, hA⟩
        · refine hCase2Pt t₁.2.1 t₁.2.2 h23_ne (by simp [pcr_triVerts2D]) (by simp [pcr_triVerts2D]) hB hC ?_
          ext z; simp only [W, pcr_triVerts2D, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hz2⟩
            · exact absurd hz2 hA
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hB⟩
            · exact ⟨Or.inr (Or.inr rfl), hC⟩
        · refine hCase1Pt t₁.2.1 ?_
          ext z; simp only [W, pcr_triVerts2D, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hz2⟩
            · exact absurd hz2 hA
            · rfl
            · exact absurd hz2 hC
          · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hB⟩
        · refine hCase1Pt t₁.2.2 ?_
          ext z; simp only [W, pcr_triVerts2D, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hz2⟩
            · exact absurd hz2 hA
            · exact absurd hz2 hB
            · rfl
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hC⟩
        · intro x ⟨hx1, hx2⟩
          have hx_inter : x ∈ triHull2D t₁ ∩ triHull2D t₂ := ⟨hSub₁ hx1, hSub₂ hx2⟩
          rw [hConfT] at hx_inter
          have hW_emp : pcr_triVerts2D t₁ ∩ pcr_triVerts2D t₂ = ∅ := by
            ext z; simp only [pcr_triVerts2D, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false]
            rintro ⟨rfl | rfl | rfl, hz2⟩
            · exact hA hz2
            · exact hB hz2
            · exact hC hz2
          rw [hW_emp, convexHull_empty] at hx_inter
          exact hx_inter.elim
      · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right)

  
  have parabola_mesh_pushforward_rel_homeo_2d :
      ∀ (P₁ P₂ : List (ℝ × ℝ))
        (myTris₁ uTris₁ myTris₂ uTris₂ mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Φ₁ Φ₂ : ℝ × ℝ → ℝ × ℝ),
        IsSimplePoly2D P₁ →
        IsSimplePoly2D P₂ →
        P₁.length = P₂.length →
        ParabolaHomeoData P₁ myTris₁ uTris₁ Φ₁ →
        ParabolaHomeoData P₂ myTris₂ uTris₂ Φ₂ →
        pcr_IsParabolaMesh P₁.length uTris₂ →
        pcr_IsParabolaMesh P₁.length mTris →
        (∀ m ∈ mTris, ∃ u₁ ∈ uTris₁, triHull2D m ⊆ triHull2D u₁) →
        (∀ m ∈ mTris, ∀ u₂ ∈ uTris₂, ∀ h ∈ pcr_triHalfPlanes2D u₂,
          (∀ x ∈ triHull2D m, pcr_planeEval2D h.1 h.2 x ≤ 0) ∨
          (∀ x ∈ triHull2D m, 0 ≤ pcr_planeEval2D h.1 h.2 x)) →
        ∃ (domTris tgtTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
          (φ φ_inv : ℝ × ℝ → ℝ × ℝ),
          domTris ≠ [] ∧
          domTris.length = tgtTris.length ∧
          (∀ t ∈ domTris, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) ∧
          (∀ u ∈ tgtTris, 0 < det2D (u.2.1 - u.1) (u.2.2 - u.1)) ∧
          List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) domTris ∧
          List.Pairwise (fun u₁ u₂ => Disjoint (triInt2D u₁) (triInt2D u₂)) tgtTris ∧
          (∀ d₁ ∈ domTris, ∀ d₂ ∈ domTris,
            triHull2D d₁ ∩ triHull2D d₂ =
              convexHull ℝ (({d₁.1, d₁.2.1, d₁.2.2} : Set (ℝ × ℝ)) ∩ {d₂.1, d₂.2.1, d₂.2.2})) ∧
          (∀ u₁ ∈ tgtTris, ∀ u₂ ∈ tgtTris,
            triHull2D u₁ ∩ triHull2D u₂ =
              convexHull ℝ (({u₁.1, u₁.2.1, u₁.2.2} : Set (ℝ × ℝ)) ∩ {u₂.1, u₂.2.1, u₂.2.2})) ∧
          (∀ d ∈ domTris, ∀ p ∈ ({d.1, d.2.1, d.2.2} : Set (ℝ × ℝ)),
            p ∈ polyEdgeSet2D P₁ → p ∈ P₁) ∧
          (∀ u ∈ tgtTris, ∀ q ∈ ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)),
            q ∈ polyEdgeSet2D P₂ → q ∈ P₂) ∧
          (∀ i : Fin P₁.length, ∃ d ∈ domTris,
            segment ℝ (P₁[i.val]'i.isLt)
              (P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
              ({segment ℝ d.1 d.2.1, segment ℝ d.2.1 d.2.2, segment ℝ d.2.2 d.1} :
                Set (Set (ℝ × ℝ)))) ∧
          (∀ i : Fin P₂.length, ∃ u ∈ tgtTris,
            segment ℝ (P₂[i.val]'i.isLt)
              (P₂[(i.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
              ({segment ℝ u.1 u.2.1, segment ℝ u.2.1 u.2.2, segment ℝ u.2.2 u.1} :
                Set (Set (ℝ × ℝ)))) ∧
          (⋃ t ∈ domTris, triHull2D t) = (⋃ t ∈ myTris₁, triHull2D t) ∧
          (⋃ u ∈ tgtTris, triHull2D u) = (⋃ u ∈ myTris₂, triHull2D u) ∧
          ContinuousOn φ (⋃ t ∈ domTris, triHull2D t) ∧
          ContinuousOn φ_inv (⋃ u ∈ tgtTris, triHull2D u) ∧
          Set.MapsTo φ (⋃ t ∈ domTris, triHull2D t) (⋃ u ∈ tgtTris, triHull2D u) ∧
          Set.MapsTo φ_inv (⋃ u ∈ tgtTris, triHull2D u) (⋃ t ∈ domTris, triHull2D t) ∧
          (∀ p ∈ ⋃ t ∈ domTris, triHull2D t, φ_inv (φ p) = p) ∧
          (∀ q ∈ ⋃ u ∈ tgtTris, triHull2D u, φ (φ_inv q) = q) ∧
          (∀ k : Fin domTris.length, ∀ hk : k.val < tgtTris.length,
            let d := domTris[k.val]'k.isLt
            let u := tgtTris[k.val]'hk
            φ d.1 = u.1 ∧ φ d.2.1 = u.2.1 ∧ φ d.2.2 = u.2.2 ∧
            ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
              φ (α • d.1 + β • d.2.1 + γ • d.2.2) = α • u.1 + β • u.2.1 + γ • u.2.2) ∧
          (∀ i : Fin P₁.length, ∀ hi₂ : i.val < P₂.length,
            ∀ hj₂ : (i.val + 1) % P₁.length < P₂.length,
            ∀ α ∈ Set.Icc (0 : ℝ) 1,
              φ ((1 - α) • (P₁[i.val]'i.isLt) +
                  α • (P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
                (1 - α) • (P₂[i.val]'hi₂) + α • (P₂[(i.val + 1) % P₁.length]'hj₂)) := by
    clear hWind hMeisters pcr_filtered_comb3 pcr_disj_int_hull pcr_ext_vert
      simple_poly_reverse_orientation_flip pcr_edges_eq_of_verts
      parabola_poly_ccw_base_complex_and_secants cut_single_tri_2d_conforming_and_edge_pres
    intro P₁ P₂ myTris₁ uTris₁ myTris₂ uTris₂ mTris Φ₁ Φ₂
      hSimple₁ hSimple₂ hlen hParab₁ hParab₂ hMeshU₂ hMeshM hM_sub_U₁ hM_sign_U₂
    have hHalfPlaneProps : ∀ u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) →
        (∀ x : ℝ × ℝ, x ∈ triHull2D u ↔ ∀ h ∈ pcr_triHalfPlanes2D u, pcr_planeEval2D h.1 h.2 x ≤ 0) ∧
        IsClosed (triHull2D u) := by
      intro u hDu
      let D := det2D (u.2.1 - u.1) (u.2.2 - u.1)
      have hD_ne : D ≠ 0 := ne_of_gt hDu
      have hEdgeEval : ∀ p q x : ℝ × ℝ,
          pcr_planeEval2D (pcr_edgeHalfPlane2D p q).1 (pcr_edgeHalfPlane2D p q).2 x =
            -det2D (q - p) (x - p) := by
        intro p q x; dsimp [pcr_planeEval2D, pcr_edgeHalfPlane2D, det2D]; ring
      have hE1 : ∀ x : ℝ × ℝ,
          pcr_planeEval2D (pcr_edgeHalfPlane2D u.1 u.2.1).1 (pcr_edgeHalfPlane2D u.1 u.2.1).2 x =
            -D * pcr_bary2 u x := by
        intro x; rw [hEdgeEval]; unfold pcr_bary2
        change -det2D (u.2.1 - u.1) (x - u.1) = -D * (det2D (u.2.1 - u.1) (x - u.1) / D)
        field_simp [hD_ne]
      have hE2 : ∀ x : ℝ × ℝ,
          pcr_planeEval2D (pcr_edgeHalfPlane2D u.2.1 u.2.2).1 (pcr_edgeHalfPlane2D u.2.1 u.2.2).2 x =
            -D * pcr_bary0 u x := by
        intro x; rw [hEdgeEval]; unfold pcr_bary0 pcr_bary1 pcr_bary2
        change -det2D (u.2.2 - u.2.1) (x - u.2.1) =
          -D * (1 - det2D (x - u.1) (u.2.2 - u.1) / D - det2D (u.2.1 - u.1) (x - u.1) / D)
        field_simp [hD_ne]; dsimp [D, det2D]; ring
      have hE3 : ∀ x : ℝ × ℝ,
          pcr_planeEval2D (pcr_edgeHalfPlane2D u.2.2 u.1).1 (pcr_edgeHalfPlane2D u.2.2 u.1).2 x =
            -D * pcr_bary1 u x := by
        intro x; rw [hEdgeEval]; unfold pcr_bary1
        change -det2D (u.1 - u.2.2) (x - u.2.2) = -D * (det2D (x - u.1) (u.2.2 - u.1) / D)
        field_simp [hD_ne]; dsimp [D, det2D]; ring
      obtain ⟨_, _, _, _, hHullU, _, _⟩ := pcr_bary_props u hDu
      have hIff : ∀ x : ℝ × ℝ, x ∈ triHull2D u ↔
          ∀ h ∈ pcr_triHalfPlanes2D u, pcr_planeEval2D h.1 h.2 x ≤ 0 := by
        intro x
        rw [hHullU x]
        simp only [pcr_triHalfPlanes2D, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, hE1 x, hE2 x, hE3 x]
        have hD_pos : 0 < D := hDu
        constructor
        · rintro ⟨hb0, hb1, hb2⟩
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
        · rintro ⟨he1, he2, he3⟩
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      refine ⟨hIff, ?_⟩
      have hHalfClosed : ∀ n : ℝ × ℝ, ∀ c : ℝ, IsClosed {x : ℝ × ℝ | pcr_planeEval2D n c x ≤ 0} := by
        intro n c
        exact isClosed_le
          (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).sub continuous_const)
          continuous_const
      let h₁ := pcr_edgeHalfPlane2D u.1 u.2.1
      let h₂ := pcr_edgeHalfPlane2D u.2.1 u.2.2
      let h₃ := pcr_edgeHalfPlane2D u.2.2 u.1
      have hSetEq : triHull2D u =
          {x | pcr_planeEval2D h₁.1 h₁.2 x ≤ 0} ∩
          ({x | pcr_planeEval2D h₂.1 h₂.2 x ≤ 0} ∩ {x | pcr_planeEval2D h₃.1 h₃.2 x ≤ 0}) := by
        ext x
        rw [hIff x]
        simp [pcr_triHalfPlanes2D, h₁, h₂, h₃]
      rw [hSetEq]
      exact (hHalfClosed h₁.1 h₁.2).inter ((hHalfClosed h₂.1 h₂.2).inter (hHalfClosed h₃.1 h₃.2))
    have hM_sub_U₂ : ∀ m ∈ mTris, ∃ u₂ ∈ uTris₂, triHull2D m ⊆ triHull2D u₂ := by
      intro m hm
      let g : ℝ × ℝ := (1 / 3 : ℝ) • m.1 + (1 / 3 : ℝ) • m.2.1 + (1 / 3 : ℝ) • m.2.2
      have hg_m : g ∈ triHull2D m :=
        (pcr_triHull_iff_comb m g).mpr ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by ring, rfl⟩
      have hg_conv : g ∈ convexHull ℝ {p | p ∈ parabolaPoly P₁.length} := by
        rw [← hMeshM.2.2.1]
        exact Set.mem_biUnion hm hg_m
      rw [← hMeshU₂.2.2.1] at hg_conv
      rcases Set.mem_iUnion₂.mp hg_conv with ⟨u₂, hu₂, hg_u₂⟩
      have hDu₂ := hMeshU₂.2.1 u₂ hu₂
      obtain ⟨hHullHP, _⟩ := hHalfPlaneProps u₂ hDu₂
      refine ⟨u₂, hu₂, fun x hxm => (hHullHP x).mpr (fun h hh => ?_)⟩
      have hg_le : pcr_planeEval2D h.1 h.2 g ≤ 0 := (hHullHP g).mp hg_u₂ h hh
      rcases hM_sign_U₂ m hm u₂ hu₂ h hh with hneg | hpos
      · exact hneg x hxm
      · have hm0 : m.1 ∈ triHull2D m := subset_convexHull ℝ _ (by simp)
        have hm1 : m.2.1 ∈ triHull2D m := subset_convexHull ℝ _ (by simp)
        have hm2 : m.2.2 ∈ triHull2D m := subset_convexHull ℝ _ (by simp)
        have hpos0 := hpos m.1 hm0
        have hpos1 := hpos m.2.1 hm1
        have hpos2 := hpos m.2.2 hm2
        have hg_expand : pcr_planeEval2D h.1 h.2 g =
            (1 / 3 : ℝ) * pcr_planeEval2D h.1 h.2 m.1 +
            (1 / 3 : ℝ) * pcr_planeEval2D h.1 h.2 m.2.1 +
            (1 / 3 : ℝ) * pcr_planeEval2D h.1 h.2 m.2.2 := by
          dsimp [g, pcr_planeEval2D]; ring
        have hz0 : pcr_planeEval2D h.1 h.2 m.1 = 0 := by linarith
        have hz1 : pcr_planeEval2D h.1 h.2 m.2.1 = 0 := by linarith
        have hz2 : pcr_planeEval2D h.1 h.2 m.2.2 = 0 := by linarith
        obtain ⟨w₀, w₁, w₂, _, _, _, hwsum, rfl⟩ := (pcr_triHull_iff_comb m x).mp hxm
        have hw₂_eq : w₂ = 1 - w₀ - w₁ := by linarith
        have hx_expand : pcr_planeEval2D h.1 h.2 (w₀ • m.1 + w₁ • m.2.1 + w₂ • m.2.2) =
            w₀ * pcr_planeEval2D h.1 h.2 m.1 +
            w₁ * pcr_planeEval2D h.1 h.2 m.2.1 +
            w₂ * pcr_planeEval2D h.1 h.2 m.2.2 := by
          rw [hw₂_eq]; dsimp [pcr_planeEval2D]; ring
        rw [hx_expand, hz0, hz1, hz2]; norm_num
    have hPushSide : ∀ (P : List (ℝ × ℝ))
        (myTris uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Φ : ℝ × ℝ → ℝ × ℝ),
        IsSimplePoly2D P →
        ParabolaHomeoData P myTris uTris Φ →
        pcr_IsParabolaMesh P.length mTris →
        (∀ m ∈ mTris, ∃ u ∈ uTris, triHull2D m ⊆ triHull2D u) →
        let outTris := mTris.map (fun m => (Φ m.1, Φ m.2.1, Φ m.2.2))
        (∀ m ∈ mTris,
          let d := (Φ m.1, Φ m.2.1, Φ m.2.2)
          0 < det2D (d.2.1 - d.1) (d.2.2 - d.1) ∧
          Φ '' triHull2D m = triHull2D d ∧
          Φ '' triInt2D m = triInt2D d ∧
          pcr_triVerts2D d = Φ '' pcr_triVerts2D m ∧
          (∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
            Φ (α • m.1 + β • m.2.1 + γ • m.2.2) = α • d.1 + β • d.2.1 + γ • d.2.2) ∧
          ∃ (A A_inv : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)),
            Set.EqOn Φ A (triHull2D m) ∧
            (∀ p, A_inv (A p) = p) ∧
            (∀ q, A (A_inv q) = q)) ∧
        outTris ≠ [] ∧
        outTris.length = mTris.length ∧
        (∀ d ∈ outTris, 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1)) ∧
        List.Pairwise (fun d₁ d₂ => Disjoint (triInt2D d₁) (triInt2D d₂)) outTris ∧
        (∀ d₁ ∈ outTris, ∀ d₂ ∈ outTris,
          triHull2D d₁ ∩ triHull2D d₂ =
            convexHull ℝ (({d₁.1, d₁.2.1, d₁.2.2} : Set (ℝ × ℝ)) ∩ {d₂.1, d₂.2.1, d₂.2.2})) ∧
        (∀ d ∈ outTris, ∀ q ∈ ({d.1, d.2.1, d.2.2} : Set (ℝ × ℝ)),
          q ∈ polyEdgeSet2D P → q ∈ P) ∧
        (∀ i : Fin P.length, ∃ d ∈ outTris,
          segment ℝ (P[i.val]'i.isLt)
            (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
            ({segment ℝ d.1 d.2.1, segment ℝ d.2.1 d.2.2, segment ℝ d.2.2 d.1} :
              Set (Set (ℝ × ℝ)))) ∧
        (⋃ d ∈ outTris, triHull2D d) = (⋃ t ∈ myTris, triHull2D t) := by
      intro P myTris uTris Φ hSimpleP hParabP hMeshMP hSubMP
      let MP := P.length
      let C := parabolaPoly MP
      let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}
      obtain ⟨hLenUT, hUnionU_raw, _, _, hBijΦ, hEdgeΦ, hTriAff, hBdryΦ⟩ := hParabP
      obtain ⟨hM_ne, hDetM, hUnionM, hPairM, hConfM, hPurM, hUnsplitM⟩ := hMeshMP
      have hSubMC : ∀ m ∈ mTris, triHull2D m ⊆ convC := by
        intro m hm
        change triHull2D m ⊆ convexHull ℝ {p | p ∈ parabolaPoly P.length}
        rw [← hUnionM]; exact Set.subset_biUnion_of_mem hm
      have hPerM : ∀ m ∈ mTris,
          let d := (Φ m.1, Φ m.2.1, Φ m.2.2)
          0 < det2D (d.2.1 - d.1) (d.2.2 - d.1) ∧
          Φ '' triHull2D m = triHull2D d ∧
          Φ '' triInt2D m = triInt2D d ∧
          pcr_triVerts2D d = Φ '' pcr_triVerts2D m ∧
          (∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
            Φ (α • m.1 + β • m.2.1 + γ • m.2.2) = α • d.1 + β • d.2.1 + γ • d.2.2) ∧
          ∃ (A A_inv : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)),
            Set.EqOn Φ A (triHull2D m) ∧
            (∀ p, A_inv (A p) = p) ∧
            (∀ q, A (A_inv q) = q) := by
        intro m hm
        obtain ⟨u, hu_mem, hSubMU⟩ := hSubMP m hm
        obtain ⟨ku, hku, rfl⟩ := List.mem_iff_getElem.mp hu_mem
        have hkt : ku < myTris.length := hLenUT ▸ hku
        obtain ⟨_, m00, m01, m10, m11, b0, b1, hΔ, hEqForm⟩ := hTriAff ⟨ku, hkt⟩ hku
        dsimp only at hEqForm
        obtain ⟨hAEval, hLeftA, hRightA, _, hADet, hATri⟩ :=
          pcr_aff2d_props m00 m01 m10 m11 b0 b1 hΔ
        let A := pcr_mkAff2D m00 m01 m10 m11 b0 b1
        let A_inv := pcr_mkAffInv2D m00 m01 m10 m11 b0 b1
        have hEqΦA : Set.EqOn Φ A (triHull2D m) :=
          fun p hp => (hEqForm p (hSubMU hp)).trans (hAEval p).symm
        have hm0 : m.1 ∈ triHull2D m := subset_convexHull ℝ _ (by simp)
        have hm1 : m.2.1 ∈ triHull2D m := subset_convexHull ℝ _ (by simp)
        have hm2 : m.2.2 ∈ triHull2D m := subset_convexHull ℝ _ (by simp)
        have hd_eq : (Φ m.1, Φ m.2.1, Φ m.2.2) = (A m.1, A m.2.1, A m.2.2) := by
          rw [hEqΦA hm0, hEqΦA hm1, hEqΦA hm2]
        obtain ⟨hAHull, _, hAInt⟩ := hATri m
        have hDm : 0 < det2D (m.2.1 - m.1) (m.2.2 - m.1) := hDetM m hm
        have hDd : 0 < det2D (Φ m.2.1 - Φ m.1) (Φ m.2.2 - Φ m.1) := by
          rw [hEqΦA hm0, hEqΦA hm1, hEqΦA hm2, hADet m.1 m.2.1 m.2.2]
          exact mul_pos hΔ hDm
        have hImgHull : Φ '' triHull2D m = triHull2D (Φ m.1, Φ m.2.1, Φ m.2.2) := by
          rw [hEqΦA.image_eq, hAHull, ← hd_eq]
        have hImgInt : Φ '' triInt2D m = triInt2D (Φ m.1, Φ m.2.1, Φ m.2.2) := by
          have hSubInt : triInt2D m ⊆ triHull2D m := fun _ hx => hx.1
          rw [(hEqΦA.mono hSubInt).image_eq, hAInt, ← hd_eq]
        have hImgVerts : pcr_triVerts2D (Φ m.1, Φ m.2.1, Φ m.2.2) = Φ '' pcr_triVerts2D m := by
          ext y; simp [pcr_triVerts2D]
        have hBaryAff : ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
            Φ (α • m.1 + β • m.2.1 + γ • m.2.2) =
              α • Φ m.1 + β • Φ m.2.1 + γ • Φ m.2.2 := by
          intro α β γ hα hβ hγ hsum
          have hp_in : α • m.1 + β • m.2.1 + γ • m.2.2 ∈ triHull2D m :=
            (pcr_triHull_iff_comb m _).mpr ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
          rw [hEqΦA hp_in, hEqΦA hm0, hEqΦA hm1, hEqΦA hm2]
          have hγ_eq : γ = 1 - α - β := by linarith
          subst hγ_eq
          rw [hAEval, hAEval, hAEval, hAEval]
          ext <;> dsimp <;> ring
        exact ⟨hDd, hImgHull, hImgInt, hImgVerts, hBaryAff, ⟨A, A_inv, hEqΦA, hLeftA, hRightA⟩⟩
      let outTris := mTris.map (fun m => (Φ m.1, Φ m.2.1, Φ m.2.2))
      have hOutNe : outTris ≠ [] := by
        intro h; exact hM_ne (List.map_eq_nil_iff.mp h)
      refine ⟨hPerM, hOutNe, List.length_map _, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro d hd
        rcases List.mem_map.mp hd with ⟨m, hm, rfl⟩
        exact (hPerM m hm).1
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        have hiM : i < mTris.length := by simpa [outTris] using hi
        have hjM : j < mTris.length := by simpa [outTris] using hj
        let m₁ := mTris[i]'hiM
        let m₂ := mTris[j]'hjM
        have hDisjM : Disjoint (triInt2D m₁) (triInt2D m₂) :=
          (List.pairwise_iff_getElem.mp hPairM) i j hiM hjM hij
        have hInt1 : triInt2D (outTris[i]'hi) = Φ '' triInt2D m₁ := by
          simpa [outTris, m₁] using (hPerM m₁ (List.getElem_mem hiM)).2.2.1.symm
        have hInt2 : triInt2D (outTris[j]'hj) = Φ '' triInt2D m₂ := by
          simpa [outTris, m₂] using (hPerM m₂ (List.getElem_mem hjM)).2.2.1.symm
        rw [hInt1, hInt2, Set.disjoint_left]
        rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
        have hp₁_c : p₁ ∈ convC := hSubMC m₁ (List.getElem_mem hiM) hp₁.1
        have hp₂_c : p₂ ∈ convC := hSubMC m₂ (List.getElem_mem hjM) hp₂.1
        have hp_eq : p₁ = p₂ := hBijΦ.injOn hp₁_c hp₂_c heq.symm
        subst hp_eq
        exact Set.disjoint_left.mp hDisjM hp₁ hp₂
      · intro d₁ hd₁ d₂ hd₂
        rcases List.mem_map.mp hd₁ with ⟨m₁, hm₁, rfl⟩
        rcases List.mem_map.mp hd₂ with ⟨m₂, hm₂, rfl⟩
        obtain ⟨_, hH₁, _, hV₁, _, ⟨A₁, _, hEqA₁, _, _⟩⟩ := hPerM m₁ hm₁
        obtain ⟨_, hH₂, _, hV₂, _, _⟩ := hPerM m₂ hm₂
        have hSub₁ : triHull2D m₁ ⊆ convC := hSubMC m₁ hm₁
        have hSub₂ : triHull2D m₂ ⊆ convC := hSubMC m₂ hm₂
        have hInjΦ : Set.InjOn Φ convC := hBijΦ.injOn
        rw [← hH₁, ← hH₂, ← hInjΦ.image_inter hSub₁ hSub₂, hConfM m₁ hm₁ m₂ hm₂]
        have hSubInterHull : convexHull ℝ (pcr_triVerts2D m₁ ∩ pcr_triVerts2D m₂) ⊆ triHull2D m₁ :=
          convexHull_mono Set.inter_subset_left
        have hSubInterVerts : pcr_triVerts2D m₁ ∩ pcr_triVerts2D m₂ ⊆ triHull2D m₁ :=
          Set.Subset.trans Set.inter_subset_left (subset_convexHull ℝ (pcr_triVerts2D m₁))
        change _ = convexHull ℝ (pcr_triVerts2D (Φ m₁.1, Φ m₁.2.1, Φ m₁.2.2) ∩
          pcr_triVerts2D (Φ m₂.1, Φ m₂.2.1, Φ m₂.2.2))
        rw [(hEqA₁.mono hSubInterHull).image_eq, A₁.image_convexHull,
          ← (hEqA₁.mono hSubInterVerts).image_eq,
          hInjΦ.image_inter (Set.Subset.trans (subset_convexHull ℝ (pcr_triVerts2D m₁)) hSub₁)
            (Set.Subset.trans (subset_convexHull ℝ (pcr_triVerts2D m₂)) hSub₂),
          ← hV₁, ← hV₂]
      · intro d hd q hqd hq_edP
        rcases List.mem_map.mp hd with ⟨m, hm, rfl⟩
        obtain ⟨_, _, _, hVm, _, _⟩ := hPerM m hm
        change q ∈ pcr_triVerts2D (Φ m.1, Φ m.2.1, Φ m.2.2) at hqd
        rw [hVm] at hqd
        rcases hqd with ⟨w, hwm, rfl⟩
        have hw_c : w ∈ convC := hSubMC m hm (subset_convexHull ℝ _ hwm)
        rw [← hEdgeΦ] at hq_edP
        rcases hq_edP with ⟨z, hz_edC, hz_eq⟩
        have hz_c : z ∈ convC := by
          unfold polyEdgeSet2D at hz_edC
          rcases Set.mem_iUnion.mp hz_edC with ⟨i, hi_seg⟩
          exact (convex_convexHull ℝ {p | p ∈ C}).segment_subset
            (subset_convexHull ℝ {p | p ∈ C} (List.getElem_mem i.isLt))
            (subset_convexHull ℝ {p | p ∈ C} (List.getElem_mem _)) hi_seg
        have hw_eq : w = z := hBijΦ.injOn hw_c hz_c hz_eq.symm
        subst hw_eq
        have hw_C : w ∈ C := hPurM m hm w hwm hz_edC
        have hMemC : ∀ p : ℝ × ℝ, p ∈ C ↔ ∃ r : Fin MP, p = pcr_parabolaPt r.val := by
          intro p; simp [C, parabolaPoly, pcr_parabolaPt, eq_comm]
        rcases (hMemC w).mp hw_C with ⟨r, rfl⟩
        have hΦr : Φ (pcr_parabolaPt r.val) = P[r.val]'r.isLt := by
          simpa [pcr_parabolaPt] using hBdryΦ r 0 ⟨le_rfl, zero_le_one⟩
        rw [hΦr]
        exact List.getElem_mem r.isLt
      · intro i
        obtain ⟨m, hm, hEdgeM⟩ := hUnsplitM i
        let d := (Φ m.1, Φ m.2.1, Φ m.2.2)
        have hd_mem : d ∈ outTris := List.mem_map.mpr ⟨m, hm, rfl⟩
        have hΦ0 : Φ (pcr_parabolaPt i.val) = P[i.val]'i.isLt := by
          simpa [pcr_parabolaPt] using hBdryΦ i 0 ⟨le_rfl, zero_le_one⟩
        have hΦ1 : Φ (pcr_parabolaPt ((i.val + 1) % MP)) =
            P[(i.val + 1) % MP]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) := by
          simpa [pcr_parabolaPt] using hBdryΦ i 1 ⟨zero_le_one, le_rfl⟩
        refine ⟨d, hd_mem, ?_⟩
        change segment ℝ (P[i.val]'i.isLt)
            (P[(i.val + 1) % MP]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈ _
        rw [← hΦ0, ← hΦ1]
        rcases hEdgeM with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [d, MP, h1, h2]
        · simp [d, MP, h1, h2]
        · simp [d, MP, h1, h2]
        · rw [segment_symm ℝ (Φ (pcr_parabolaPt i.val))]; simp [d, MP, h1, h2]
        · rw [segment_symm ℝ (Φ (pcr_parabolaPt i.val))]; simp [d, MP, h1, h2]
        · rw [segment_symm ℝ (Φ (pcr_parabolaPt i.val))]; simp [d, MP, h1, h2]
      · rw [← hBijΦ.image_eq, ← hUnionM]
        ext y
        simp only [Set.mem_iUnion, Set.mem_image]
        constructor
        · rintro ⟨d, hd, hy⟩
          rcases List.mem_map.mp hd with ⟨m, hm, rfl⟩
          rw [← (hPerM m hm).2.1] at hy
          rcases hy with ⟨x, hxm, rfl⟩
          exact ⟨x, ⟨m, hm, hxm⟩, rfl⟩
        · rintro ⟨x, ⟨m, hm, hxm⟩, rfl⟩
          refine ⟨(Φ m.1, Φ m.2.1, Φ m.2.2), List.mem_map.mpr ⟨m, hm, rfl⟩, ?_⟩
          rw [← (hPerM m hm).2.1]
          exact ⟨x, hxm, rfl⟩
    have hMeshM₂ : pcr_IsParabolaMesh P₂.length mTris := hlen ▸ hMeshM
    obtain ⟨hPer₁, hDomNe, hLenDomM, hDetDom, hPairDom, hConfDom, hPurDom, hUnsplitDom, hCarrDom⟩ :=
      hPushSide P₁ myTris₁ uTris₁ Φ₁ hSimple₁ hParab₁ hMeshM hM_sub_U₁
    obtain ⟨hPer₂, _, hLenTgtM, hDetTgt, hPairTgt, hConfTgt, hPurTgt, hUnsplitTgt, hCarrTgt⟩ :=
      hPushSide P₂ myTris₂ uTris₂ Φ₂ hSimple₂ hParab₂ hMeshM₂ hM_sub_U₂
    let domTris := mTris.map (fun m => (Φ₁ m.1, Φ₁ m.2.1, Φ₁ m.2.2))
    let tgtTris := mTris.map (fun m => (Φ₂ m.1, Φ₂ m.2.1, Φ₂ m.2.2))
    let M := P₁.length
    let C := parabolaPoly M
    let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}
    let D₁ : Set (ℝ × ℝ) := ⋃ t ∈ myTris₁, triHull2D t
    let D₂ : Set (ℝ × ℝ) := ⋃ u ∈ myTris₂, triHull2D u
    have hSubMC : ∀ m ∈ mTris, triHull2D m ⊆ convC := by
      intro m hm
      change triHull2D m ⊆ convexHull ℝ {p | p ∈ parabolaPoly P₁.length}
      rw [← hMeshM.2.2.1]; exact Set.subset_biUnion_of_mem hm
    have hBij₁ : Set.BijOn Φ₁ convC D₁ := hParab₁.2.2.2.2.1
    have hConvCEq₂ : convexHull ℝ {p | p ∈ parabolaPoly P₂.length} = convC := by
      dsimp [convC, C, M]; rw [hlen]
    have hBij₂ : Set.BijOn Φ₂ convC D₂ := by
      have hb := hParab₂.2.2.2.2.1
      change Set.BijOn Φ₂ (convexHull ℝ {p | p ∈ parabolaPoly P₂.length}) D₂ at hb
      rwa [hConvCEq₂] at hb
    let inv₁ : (ℝ × ℝ) → (ℝ × ℝ) := Function.invFunOn Φ₁ convC
    let inv₂ : (ℝ × ℝ) → (ℝ × ℝ) := Function.invFunOn Φ₂ convC
    have hInv₁_left : ∀ x ∈ convC, inv₁ (Φ₁ x) = x := fun x hx => hBij₁.invOn_invFunOn.1 hx
    have hInv₁_right : ∀ y ∈ D₁, Φ₁ (inv₁ y) = y := fun y hy => hBij₁.invOn_invFunOn.2 hy
    have hInv₁_maps : Set.MapsTo inv₁ D₁ convC := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hBij₁.surjOn hy
      rw [hInv₁_left x hx]; exact hx
    have hInv₂_left : ∀ x ∈ convC, inv₂ (Φ₂ x) = x := fun x hx => hBij₂.invOn_invFunOn.1 hx
    have hInv₂_right : ∀ z ∈ D₂, Φ₂ (inv₂ z) = z := fun z hz => hBij₂.invOn_invFunOn.2 hz
    have hInv₂_maps : Set.MapsTo inv₂ D₂ convC := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := hBij₂.surjOn hz
      rw [hInv₂_left x hx]; exact hx
    let φ : (ℝ × ℝ) → (ℝ × ℝ) := fun y => Φ₂ (inv₁ y)
    let φ_inv : (ℝ × ℝ) → (ℝ × ℝ) := fun z => Φ₁ (inv₂ z)
    have hContUnion : ∀ (f : (ℝ × ℝ) → (ℝ × ℝ))
        (L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        (∀ s ∈ L, IsClosed (triHull2D s)) →
        (∀ s ∈ L, ContinuousOn f (triHull2D s)) →
        IsClosed (⋃ s ∈ L, triHull2D s) ∧ ContinuousOn f (⋃ s ∈ L, triHull2D s) := by
      intro f L
      induction L with
      | nil =>
        intro _ _
        simp [continuousOn_empty]
      | cons a tl ih =>
        intro hCl hCt
        have hCl_a : IsClosed (triHull2D a) := hCl a List.mem_cons_self
        have hCt_a : ContinuousOn f (triHull2D a) := hCt a List.mem_cons_self
        obtain ⟨hCl_tl, hCt_tl⟩ :=
          ih (fun s hs => hCl s (List.mem_cons_of_mem a hs))
             (fun s hs => hCt s (List.mem_cons_of_mem a hs))
        have hEq : (⋃ s ∈ a :: tl, triHull2D s) = triHull2D a ∪ (⋃ s ∈ tl, triHull2D s) := by
          ext x; simp
        rw [hEq]
        exact ⟨hCl_a.union hCl_tl, hCt_a.union_of_isClosed hCt_tl hCl_a hCl_tl⟩
    have hContφ : ContinuousOn φ (⋃ d ∈ domTris, triHull2D d) := by
      refine (hContUnion φ domTris
        (fun d hd => (hHalfPlaneProps d (hDetDom d hd)).2) ?_).2
      intro d hd
      rcases List.mem_map.mp hd with ⟨m, hm, rfl⟩
      obtain ⟨_, hHm₁, _, _, _, ⟨A₁, A₁_inv, hEqA₁, hLeftA₁, _⟩⟩ := hPer₁ m hm
      obtain ⟨_, _, _, _, _, ⟨A₂, _, hEqA₂, _, _⟩⟩ := hPer₂ m hm
      have hCompCont : ContinuousOn (A₂.comp A₁_inv) (triHull2D (Φ₁ m.1, Φ₁ m.2.1, Φ₁ m.2.2)) :=
        (A₂.comp A₁_inv).continuous_of_finiteDimensional.continuousOn
      refine hCompCont.congr (fun y hy => ?_)
      rw [← hHm₁] at hy
      rcases hy with ⟨x, hxm, rfl⟩
      have hx_c : x ∈ convC := hSubMC m hm hxm
      dsimp [φ]
      rw [hInv₁_left x hx_c, hEqA₂ hxm, hEqA₁ hxm, hLeftA₁ x]
    have hContφ_inv : ContinuousOn φ_inv (⋃ u ∈ tgtTris, triHull2D u) := by
      refine (hContUnion φ_inv tgtTris
        (fun u hu => (hHalfPlaneProps u (hDetTgt u hu)).2) ?_).2
      intro u hu
      rcases List.mem_map.mp hu with ⟨m, hm, rfl⟩
      obtain ⟨_, _, _, _, _, ⟨A₁, _, hEqA₁, _, _⟩⟩ := hPer₁ m hm
      obtain ⟨_, hHm₂, _, _, _, ⟨A₂, A₂_inv, hEqA₂, hLeftA₂, _⟩⟩ := hPer₂ m hm
      have hCompCont : ContinuousOn (A₁.comp A₂_inv) (triHull2D (Φ₂ m.1, Φ₂ m.2.1, Φ₂ m.2.2)) :=
        (A₁.comp A₂_inv).continuous_of_finiteDimensional.continuousOn
      refine hCompCont.congr (fun z hz => ?_)
      rw [← hHm₂] at hz
      rcases hz with ⟨x, hxm, rfl⟩
      have hx_c : x ∈ convC := hSubMC m hm hxm
      dsimp [φ_inv]
      rw [hInv₂_left x hx_c, hEqA₁ hxm, hEqA₂ hxm, hLeftA₂ x]
    refine ⟨domTris, tgtTris, φ, φ_inv,
      hDomNe, hLenDomM.trans hLenTgtM.symm,
      hDetDom, hDetTgt, hPairDom, hPairTgt,
      hConfDom, hConfTgt, hPurDom, hPurTgt,
      hUnsplitDom, hUnsplitTgt, hCarrDom, hCarrTgt,
      hContφ, hContφ_inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hCarrDom, hCarrTgt]
      exact fun y hy => hBij₂.mapsTo (hInv₁_maps hy)
    · rw [hCarrDom, hCarrTgt]
      exact fun z hz => hBij₁.mapsTo (hInv₂_maps hz)
    · rw [hCarrDom]
      intro p hp
      dsimp [φ, φ_inv]
      rw [hInv₂_left (inv₁ p) (hInv₁_maps hp), hInv₁_right p hp]
    · rw [hCarrTgt]
      intro q hq
      dsimp [φ, φ_inv]
      rw [hInv₁_left (inv₂ q) (hInv₂_maps hq), hInv₂_right q hq]
    · intro k hkTgt
      have hkM : k.val < mTris.length := hLenDomM ▸ k.isLt
      let m := mTris[k.val]'hkM
      have hm_mem : m ∈ mTris := List.getElem_mem hkM
      obtain ⟨_, _, _, _, hBary₁, _⟩ := hPer₁ m hm_mem
      obtain ⟨_, _, _, _, hBary₂, _⟩ := hPer₂ m hm_mem
      have hd_eq : domTris[k.val]'k.isLt = (Φ₁ m.1, Φ₁ m.2.1, Φ₁ m.2.2) := by
        simp [domTris, m]
      have hu_eq : tgtTris[k.val]'hkTgt = (Φ₂ m.1, Φ₂ m.2.1, Φ₂ m.2.2) := by
        simp [tgtTris, m]
      have hGen : ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
          φ (α • (Φ₁ m.1) + β • (Φ₁ m.2.1) + γ • (Φ₁ m.2.2)) =
            α • (Φ₂ m.1) + β • (Φ₂ m.2.1) + γ • (Φ₂ m.2.2) := by
        intro α β γ hα hβ hγ hsum
        let p_m := α • m.1 + β • m.2.1 + γ • m.2.2
        have hpm_hull : p_m ∈ triHull2D m :=
          (pcr_triHull_iff_comb m p_m).mpr ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
        have hpm_c : p_m ∈ convC := hSubMC m hm_mem hpm_hull
        rw [← hBary₁ α β γ hα hβ hγ hsum]
        dsimp [φ]
        rw [hInv₁_left p_m hpm_c, hBary₂ α β γ hα hβ hγ hsum]
      dsimp only
      rw [hd_eq, hu_eq]
      refine ⟨?_, ?_, ?_, hGen⟩
      · simpa using hGen 1 0 0 zero_le_one le_rfl le_rfl (by ring)
      · simpa using hGen 0 1 0 le_rfl zero_le_one le_rfl (by ring)
      · simpa using hGen 0 0 1 le_rfl le_rfl zero_le_one (by ring)
    · intro i hi₂ hj₂ α hα
      let j₁ : ℕ := (i.val + 1) % M
      let ci : ℝ × ℝ := pcr_parabolaPt i.val
      let ci1 : ℝ × ℝ := pcr_parabolaPt j₁
      let p_c : ℝ × ℝ := (1 - α) • ci + α • ci1
      have hci_mem : ci ∈ C := by
        change ci ∈ parabolaPoly M
        rw [parabolaPoly, List.mem_ofFn]
        exact ⟨i, rfl⟩
      have hj₁_lt : j₁ < M := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
      have hci1_mem : ci1 ∈ C := by
        change ci1 ∈ parabolaPoly M
        rw [parabolaPoly, List.mem_ofFn]
        exact ⟨⟨j₁, hj₁_lt⟩, rfl⟩
      have hpc_c : p_c ∈ convC :=
        (convex_convexHull ℝ {p | p ∈ C})
          (subset_convexHull ℝ {p | p ∈ C} hci_mem)
          (subset_convexHull ℝ {p | p ∈ C} hci1_mem)
          (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α)
      have hΦ₁_pc : Φ₁ p_c = (1 - α) • (P₁[i.val]'i.isLt) +
          α • (P₁[j₁]'hj₁_lt) := by
        simpa [p_c, ci, ci1, j₁, pcr_parabolaPt] using hParab₁.2.2.2.2.2.2.2 i α hα
      let i₂ : Fin P₂.length := ⟨i.val, hi₂⟩
      have hj₂_eq : (i₂.val + 1) % P₂.length = j₁ :=
        congrArg ((i.val + 1) % ·) hlen.symm
      have hΦ₂_raw := hParab₂.2.2.2.2.2.2.2 i₂ α hα
      dsimp only at hΦ₂_raw
      have hci1_eq : (((i₂.val + 1) % P₂.length : ℕ) : ℝ) = (j₁ : ℝ) := by rw [hj₂_eq]
      have hget_eq : P₂[(i₂.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)) =
          P₂[j₁]'hj₂ := by
        congr 1
      have hΦ₂_pc : Φ₂ p_c = (1 - α) • (P₂[i.val]'hi₂) + α • (P₂[j₁]'hj₂) := by
        calc Φ₂ p_c
            = Φ₂ ((1 - α) • ((i₂.val : ℝ), (i₂.val : ℝ) ^ 2) +
                α • ((((i₂.val + 1) % P₂.length : ℕ) : ℝ),
                     (((i₂.val + 1) % P₂.length : ℕ) : ℝ) ^ 2)) := by
                congr 1; simp [p_c, ci, ci1, pcr_parabolaPt, i₂, hj₂_eq]
          _ = (1 - α) • (P₂[i.val]'hi₂) + α • (P₂[j₁]'hj₂) := by
                rw [hΦ₂_raw, hget_eq]
      rw [← hΦ₁_pc]
      dsimp [φ]
      rw [hInv₁_left p_c hpc_c, hΦ₂_pc]

  
  clear pcr_filtered_comb3 pcr_triHull_iff_comb pcr_bary_props
    pcr_disj_int_hull pcr_ext_vert pcr_aff2d_props pcr_edges_eq_of_verts
  refine ⟨?_, ?_⟩
  · intro Q hSimple
    obtain ⟨ε, tris₀, hPT₀, hIf₁⟩ := hMeisters Q hSimple
    rcases hPT₀.1 with rfl | rfl
    · obtain ⟨uTris, Φ, hParab⟩ := hIf₁ rfl
      obtain ⟨hRel, _, _, _⟩ :=
        parabola_poly_ccw_base_complex_and_secants Q tris₀ uTris Φ hSimple hPT₀ hParab
      exact ⟨1, tris₀, hRel.1, hRel.2.1, hRel.2.2.1, hRel.2.2.2.1, hRel.2.2.2.2⟩
    · obtain ⟨hSimpleRev, _, _, hWitRev, hFlipBack⟩ :=
        simple_poly_reverse_orientation_flip hWind Q hSimple
      obtain ⟨x₀, hx₀_ed, hx₀_w⟩ := hWitRev tris₀ hPT₀
      obtain ⟨ε_rev, tris_rev, hPT_rev, hIf_rev⟩ := hMeisters Q.reverse hSimpleRev
      have hε_rev : ε_rev = 1 := by
        have hw_cases := (hPT_rev.2.2.2.2.1 x₀ hx₀_ed).2
        omega
      subst hε_rev
      obtain ⟨uTris_rev, Φ_rev, hParab_rev⟩ := hIf_rev rfl
      obtain ⟨hRel_rev, _, _, _⟩ :=
        parabola_poly_ccw_base_complex_and_secants Q.reverse tris_rev uTris_rev Φ_rev
          hSimpleRev hPT_rev hParab_rev
      have hRel := hFlipBack tris_rev hRel_rev
      exact ⟨-1, tris_rev.map (fun t => (t.1, t.2.2, t.2.1)),
        hRel.1, hRel.2.1, hRel.2.2.1, hRel.2.2.2.1, hRel.2.2.2.2⟩
  · intro P₁ P₂ tris₁ tris₂ hSimple₁ hSimple₂ hlen hPT₁ hPT₂
    have hGetMeistersCCW : ∀ (P : List (ℝ × ℝ))
        (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        IsSimplePoly2D P →
        PolyTriangulationData P 1 tris →
        ∃ (myTris uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
          PolyTriangulationData P 1 myTris ∧
          ParabolaHomeoData P myTris uTris Φ ∧
          (⋃ t ∈ myTris, triHull2D t) = (⋃ t ∈ tris, triHull2D t) := by
      intro P tris hSimpleP hPTP
      have hP_pos : 0 < P.length := by linarith [hSimpleP.1]
      obtain ⟨δ₀, hδ₀_pos, hJump⟩ := hWind.2.2.2.1 P hSimpleP ⟨0, hP_pos⟩
      have hδ_lt : δ₀ / 2 < δ₀ := by linarith
      obtain ⟨hx_plus, hx_minus, hw_diff⟩ := hJump (δ₀ / 2) (half_pos hδ₀_pos) hδ_lt
      have hw_plus_cases := (hPTP.2.2.2.2.1 _ hx_plus).2
      have hw_minus_cases := (hPTP.2.2.2.2.1 _ hx_minus).2
      obtain ⟨ε_m, myTris, hPT_m, hIf_m⟩ := hMeisters P hSimpleP
      have hε_m : ε_m = 1 := by
        have hm_cases := (hPT_m.2.2.2.2.1 _ hx_plus).2
        omega
      subst hε_m
      obtain ⟨uTris, Φ, hParab⟩ := hIf_m rfl
      have hCarr : (⋃ t ∈ myTris, triHull2D t) = (⋃ t ∈ tris, triHull2D t) := by
        ext x
        by_cases hx : x ∈ polyEdgeSet2D P
        · exact ⟨fun _ => hPTP.2.2.2.1 hx, fun _ => hPT_m.2.2.2.1 hx⟩
        · exact (hPT_m.2.2.2.2.1 x hx).1.trans (hPTP.2.2.2.2.1 x hx).1.symm
      exact ⟨myTris, uTris, Φ, hPT_m, hParab, hCarr⟩
    obtain ⟨myTris₁, uTris₁, Φ₁, hPT_m₁, hParab₁, hCarr₁⟩ :=
      hGetMeistersCCW P₁ tris₁ hSimple₁ hPT₁
    obtain ⟨myTris₂, uTris₂, Φ₂, hPT_m₂, hParab₂, hCarr₂⟩ :=
      hGetMeistersCCW P₂ tris₂ hSimple₂ hPT₂
    obtain ⟨_, hMeshU₁, hExpEdge₁, _⟩ :=
      parabola_poly_ccw_base_complex_and_secants P₁ myTris₁ uTris₁ Φ₁ hSimple₁ hPT_m₁ hParab₁
    obtain ⟨_, hMeshU₂_raw, _, hSecantSigns₂_raw⟩ :=
      parabola_poly_ccw_base_complex_and_secants P₂ myTris₂ uTris₂ Φ₂ hSimple₂ hPT_m₂ hParab₂
    let M := P₁.length
    have hMeshU₂ : pcr_IsParabolaMesh M uTris₂ := by
      dsimp [M]; rwa [hlen]
    have hSecantSigns₂ : ∀ v ∈ uTris₂, ∀ h ∈ pcr_triHalfPlanes2D v, ∀ i : Fin M,
        (pcr_planeEval2D h.1 h.2 (pcr_parabolaPt i.val) ≤ 0 ∧
         pcr_planeEval2D h.1 h.2 (pcr_parabolaPt ((i.val + 1) % M)) ≤ 0) ∨
        (0 ≤ pcr_planeEval2D h.1 h.2 (pcr_parabolaPt i.val) ∧
         0 ≤ pcr_planeEval2D h.1 h.2 (pcr_parabolaPt ((i.val + 1) % M))) := by
      intro v hv h hh i
      let i₂ : Fin P₂.length := ⟨i.val, by have hi := i.isLt; dsimp [M] at hi; rwa [← hlen]⟩
      have hj_eq : (i₂.val + 1) % P₂.length = (i.val + 1) % M :=
        congrArg ((i.val + 1) % ·) hlen.symm
      simpa [i₂, hj_eq] using hSecantSigns₂_raw v hv h hh i₂
    obtain ⟨hCutLocal, hCutInter⟩ := cut_single_tri_2d_conforming_and_edge_pres
    have hCutMeshStep : ∀ (K : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (n : ℝ × ℝ) (c : ℝ),
        pcr_IsParabolaMesh M K →
        (∀ i : Fin M,
          (pcr_planeEval2D n c (pcr_parabolaPt i.val) ≤ 0 ∧
           pcr_planeEval2D n c (pcr_parabolaPt ((i.val + 1) % M)) ≤ 0) ∨
          (0 ≤ pcr_planeEval2D n c (pcr_parabolaPt i.val) ∧
           0 ≤ pcr_planeEval2D n c (pcr_parabolaPt ((i.val + 1) % M)))) →
        let K' := K.flatMap (pcr_cutSingleTri2D n c)
        pcr_IsParabolaMesh M K' ∧
        (∀ s' ∈ K', ∃ t ∈ K, triHull2D s' ⊆ triHull2D t) ∧
        (∀ s' ∈ K',
          (∀ x ∈ triHull2D s', pcr_planeEval2D n c x ≤ 0) ∨
          (∀ x ∈ triHull2D s', 0 ≤ pcr_planeEval2D n c x)) := by
      intro K n c hMeshK hSecSign
      obtain ⟨hKne, hDetK, hUnionK, hPairK, hConfK, hPurK, hUnsplitK⟩ := hMeshK
      let K' := K.flatMap (pcr_cutSingleTri2D n c)
      have hSubParent : ∀ {t s' : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)},
          t ∈ K → s' ∈ pcr_cutSingleTri2D n c t → triHull2D s' ⊆ triHull2D t := by
        intro t s' ht hs'
        rw [← (hCutLocal n c t (hDetK t ht)).2.2.1]
        exact Set.subset_biUnion_of_mem hs'
      have hSubK' : ∀ s' ∈ K', ∃ t ∈ K, triHull2D s' ⊆ triHull2D t := by
        intro s' hs'
        rcases List.mem_flatMap.mp hs' with ⟨t, ht, hs't⟩
        exact ⟨t, ht, hSubParent ht hs't⟩
      have hSignK' : ∀ s' ∈ K',
          (∀ x ∈ triHull2D s', pcr_planeEval2D n c x ≤ 0) ∨
          (∀ x ∈ triHull2D s', 0 ≤ pcr_planeEval2D n c x) := by
        intro s' hs'
        rcases List.mem_flatMap.mp hs' with ⟨t, ht, hs't⟩
        exact (hCutLocal n c t (hDetK t ht)).2.2.2.2.2.2.1 s' hs't
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hSubK', hSignK'⟩
      · rcases List.exists_mem_of_ne_nil K hKne with ⟨t₀, ht₀⟩
        have hCutNe := (hCutLocal n c t₀ (hDetK t₀ ht₀)).1
        rcases List.exists_mem_of_ne_nil _ hCutNe with ⟨s₀, hs₀⟩
        intro hNil
        exact List.not_mem_nil (hNil ▸ List.mem_flatMap.mpr ⟨t₀, ht₀, hs₀⟩)
      · intro s' hs'
        rcases List.mem_flatMap.mp hs' with ⟨t, ht, hs't⟩
        exact (hCutLocal n c t (hDetK t ht)).2.1 s' hs't
      · rw [← hUnionK]
        ext x
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨s', hs', hxs'⟩
          rcases List.mem_flatMap.mp hs' with ⟨t, ht, hs't⟩
          refine ⟨t, ht, ?_⟩
          rw [← (hCutLocal n c t (hDetK t ht)).2.2.1]
          exact Set.mem_biUnion hs't hxs'
        · rintro ⟨t, ht, hxt⟩
          rw [← (hCutLocal n c t (hDetK t ht)).2.2.1] at hxt
          rcases Set.mem_iUnion₂.mp hxt with ⟨s', hs't, hxs'⟩
          exact ⟨s', List.mem_flatMap.mpr ⟨t, ht, hs't⟩, hxs'⟩
      · rw [List.pairwise_flatMap]
        refine ⟨fun t ht => (hCutLocal n c t (hDetK t ht)).2.2.2.2.1, ?_⟩
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab x hx y hy
        have hDisjAB : Disjoint (triInt2D (K[a]'ha)) (triInt2D (K[b]'hb)) :=
          (List.pairwise_iff_getElem.mp hPairK) a b ha hb hab
        have hxSub := (hCutLocal n c (K[a]'ha) (hDetK _ (List.getElem_mem ha))).2.2.2.1 x hx
        have hySub := (hCutLocal n c (K[b]'hb) (hDetK _ (List.getElem_mem hb))).2.2.2.1 y hy
        exact Disjoint.mono hxSub hySub hDisjAB
      · intro s₁ hs₁ s₂ hs₂
        rcases List.mem_flatMap.mp hs₁ with ⟨t₁, ht₁, hs₁t⟩
        rcases List.mem_flatMap.mp hs₂ with ⟨t₂, ht₂, hs₂t⟩
        by_cases hEqT : t₁ = t₂
        · subst hEqT
          exact (hCutLocal n c t₁ (hDetK t₁ ht₁)).2.2.2.2.2.1 s₁ hs₁t s₂ hs₂t
        · obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp ht₁
          obtain ⟨k₂, hk₂, rfl⟩ := List.mem_iff_getElem.mp ht₂
          have hk_ne : k₁ ≠ k₂ := fun h => by subst h; exact hEqT rfl
          have hDisjT : Disjoint (triInt2D (K[k₁]'hk₁)) (triInt2D (K[k₂]'hk₂)) := by
            rcases lt_or_gt_of_ne hk_ne with hlt | hgt
            · exact (List.pairwise_iff_getElem.mp hPairK) k₁ k₂ hk₁ hk₂ hlt
            · exact ((List.pairwise_iff_getElem.mp hPairK) k₂ k₁ hk₂ hk₁ hgt).symm
          have hDt₁ := hDetK _ (List.getElem_mem hk₁)
          have hDt₂ := hDetK _ (List.getElem_mem hk₂)
          exact hCutInter n c _ _ s₁ s₂ hDt₁ hDt₂ hDisjT
            (hConfK _ (List.getElem_mem hk₁) _ (List.getElem_mem hk₂))
            (hSubParent (List.getElem_mem hk₁) hs₁t)
            (hSubParent (List.getElem_mem hk₂) hs₂t)
            ((hCutLocal n c _ hDt₁).2.2.2.2.2.2.1 s₁ hs₁t)
            ((hCutLocal n c _ hDt₂).2.2.2.2.2.2.1 s₂ hs₂t)
            ((hCutLocal n c _ hDt₁).2.2.2.2.2.2.2.1 s₁ hs₁t)
            ((hCutLocal n c _ hDt₂).2.2.2.2.2.2.2.1 s₂ hs₂t)
      · intro s' hs' w hws' hw_ed
        rcases List.mem_flatMap.mp hs' with ⟨t, ht, hs't⟩
        have hDt := hDetK t ht
        rcases (hCutLocal n c t hDt).2.2.2.2.2.2.2.1 s' hs't w hws' with
          hwt | ⟨X, hXt, Y, hYt, hOppXY, _, hw_open⟩
        · exact hPurK t ht w hwt hw_ed
        · exfalso
          unfold polyEdgeSet2D at hw_ed
          rcases Set.mem_iUnion.mp hw_ed with ⟨⟨idx, hidx_c⟩, hw_seg_raw⟩
          dsimp only at hw_seg_raw
          have hLenC : (parabolaPoly M).length = M := List.length_ofFn
          have hidx_lt : idx < M := hLenC ▸ hidx_c
          let i : Fin M := ⟨idx, hidx_lt⟩
          have hget_i : (parabolaPoly M)[idx]'hidx_c = pcr_parabolaPt i.val := by
            simp [parabolaPoly, pcr_parabolaPt, i]
          have hj_eq : (idx + 1) % (parabolaPoly M).length = (i.val + 1) % M := by
            dsimp [i]; rw [hLenC]
          have hget_j : (parabolaPoly M)[(idx + 1) % (parabolaPoly M).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_c)) =
              pcr_parabolaPt ((i.val + 1) % M) := by
            have hraw : (parabolaPoly M)[(idx + 1) % (parabolaPoly M).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_c)) =
                pcr_parabolaPt ((idx + 1) % (parabolaPoly M).length) := by
              simp [parabolaPoly, pcr_parabolaPt]
            rw [hraw, hj_eq]
          rw [hget_i, hget_j] at hw_seg_raw
          obtain ⟨n_i, μ_i, hExp_i⟩ := hExpEdge₁ i
          have hSubTC : triHull2D t ⊆ convexHull ℝ {p | p ∈ parabolaPoly M} := by
            rw [← hUnionK]; exact Set.subset_biUnion_of_mem ht
          have hX_c : X ∈ convexHull ℝ {p | p ∈ parabolaPoly M} :=
            hSubTC (subset_convexHull ℝ _ hXt)
          have hY_c : Y ∈ convexHull ℝ {p | p ∈ parabolaPoly M} :=
            hSubTC (subset_convexHull ℝ _ hYt)
          rw [openSegment_eq_image] at hw_open
          rcases hw_open with ⟨θ, ⟨hθ0, hθ1⟩, hw_eq⟩
          dsimp only at hw_eq
          have hw_c : w ∈ convexHull ℝ {p | p ∈ parabolaPoly M} := by
            rw [← hw_eq]
            exact (convex_convexHull ℝ _) hX_c hY_c (by linarith) (le_of_lt hθ0) (by ring)
          have hw_zero : pcr_planeEval2D n_i μ_i w = 0 := (hExp_i w hw_c).2.mpr hw_seg_raw
          have hX_le : pcr_planeEval2D n_i μ_i X ≤ 0 := (hExp_i X hX_c).1
          have hY_le : pcr_planeEval2D n_i μ_i Y ≤ 0 := (hExp_i Y hY_c).1
          have hw_aff : pcr_planeEval2D n_i μ_i w =
              (1 - θ) * pcr_planeEval2D n_i μ_i X + θ * pcr_planeEval2D n_i μ_i Y := by
            rw [← hw_eq]; dsimp [pcr_planeEval2D]; ring
          have hX_zero : pcr_planeEval2D n_i μ_i X = 0 := by nlinarith
          have hY_zero : pcr_planeEval2D n_i μ_i Y = 0 := by nlinarith
          have hX_seg : X ∈ segment ℝ (pcr_parabolaPt i.val) (pcr_parabolaPt ((i.val + 1) % M)) :=
            (hExp_i X hX_c).2.mp hX_zero
          have hY_seg : Y ∈ segment ℝ (pcr_parabolaPt i.val) (pcr_parabolaPt ((i.val + 1) % M)) :=
            (hExp_i Y hY_c).2.mp hY_zero
          rw [segment_eq_image] at hX_seg hY_seg
          rcases hX_seg with ⟨αX, ⟨hαX0, hαX1⟩, rfl⟩
          rcases hY_seg with ⟨αY, ⟨hαY0, hαY1⟩, rfl⟩
          dsimp only at hOppXY
          have hlX : pcr_planeEval2D n c ((1 - αX) • pcr_parabolaPt i.val + αX • pcr_parabolaPt ((i.val + 1) % M)) =
              (1 - αX) * pcr_planeEval2D n c (pcr_parabolaPt i.val) +
              αX * pcr_planeEval2D n c (pcr_parabolaPt ((i.val + 1) % M)) := by
            dsimp [pcr_planeEval2D]; ring
          have hlY : pcr_planeEval2D n c ((1 - αY) • pcr_parabolaPt i.val + αY • pcr_parabolaPt ((i.val + 1) % M)) =
              (1 - αY) * pcr_planeEval2D n c (pcr_parabolaPt i.val) +
              αY * pcr_planeEval2D n c (pcr_parabolaPt ((i.val + 1) % M)) := by
            dsimp [pcr_planeEval2D]; ring
          rcases hSecSign i with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩ <;>
            rcases hOppXY with ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ <;> nlinarith
      · intro i
        obtain ⟨t, ht, hEdgeT⟩ := hUnsplitK i
        obtain ⟨s', hs't, hEdgeS'⟩ :=
          (hCutLocal n c t (hDetK t ht)).2.2.2.2.2.2.2.2 _ _ hEdgeT (hSecSign i)
        exact ⟨s', List.mem_flatMap.mpr ⟨t, ht, hs't⟩, hEdgeS'⟩
    have hIterCut : ∀ (L : List ((ℝ × ℝ) × ℝ)),
        (∀ h ∈ L, ∀ i : Fin M,
          (pcr_planeEval2D h.1 h.2 (pcr_parabolaPt i.val) ≤ 0 ∧
           pcr_planeEval2D h.1 h.2 (pcr_parabolaPt ((i.val + 1) % M)) ≤ 0) ∨
          (0 ≤ pcr_planeEval2D h.1 h.2 (pcr_parabolaPt i.val) ∧
           0 ≤ pcr_planeEval2D h.1 h.2 (pcr_parabolaPt ((i.val + 1) % M)))) →
        let K_L := L.foldr (fun h K => K.flatMap (pcr_cutSingleTri2D h.1 h.2)) uTris₁
        pcr_IsParabolaMesh M K_L ∧
        (∀ m ∈ K_L, ∃ u₁ ∈ uTris₁, triHull2D m ⊆ triHull2D u₁) ∧
        (∀ h ∈ L, ∀ m ∈ K_L,
          (∀ x ∈ triHull2D m, pcr_planeEval2D h.1 h.2 x ≤ 0) ∨
          (∀ x ∈ triHull2D m, 0 ≤ pcr_planeEval2D h.1 h.2 x)) := by
      intro L
      induction L with
      | nil =>
        intro _
        exact ⟨hMeshU₁, fun m hm => ⟨m, hm, Set.Subset.rfl⟩, fun h hh => (List.not_mem_nil hh).elim⟩
      | cons h₀ tl ih =>
        intro hAllSec
        obtain ⟨hMeshTl, hSubTl, hSignTl⟩ :=
          ih (fun h hh => hAllSec h (List.mem_cons_of_mem h₀ hh))
        obtain ⟨hMeshNew, hSubStep, hSignH₀⟩ :=
          hCutMeshStep _ h₀.1 h₀.2 hMeshTl (hAllSec h₀ List.mem_cons_self)
        refine ⟨hMeshNew, ?_, ?_⟩
        · intro m' hm'
          obtain ⟨m, hm, hSubMM'⟩ := hSubStep m' hm'
          obtain ⟨u₁, hu₁, hSubMU₁⟩ := hSubTl m hm
          exact ⟨u₁, hu₁, Set.Subset.trans hSubMM' hSubMU₁⟩
        · intro h hh m' hm'
          rcases List.mem_cons.mp hh with rfl | h_tl
          · exact hSignH₀ m' hm'
          · obtain ⟨m, hm, hSubMM'⟩ := hSubStep m' hm'
            rcases hSignTl h h_tl m hm with hneg | hpos
            · exact Or.inl (fun x hx => hneg x (hSubMM' hx))
            · exact Or.inr (fun x hx => hpos x (hSubMM' hx))
    let lines := uTris₂.flatMap pcr_triHalfPlanes2D
    have hLinesSec : ∀ h ∈ lines, ∀ i : Fin M,
        (pcr_planeEval2D h.1 h.2 (pcr_parabolaPt i.val) ≤ 0 ∧
         pcr_planeEval2D h.1 h.2 (pcr_parabolaPt ((i.val + 1) % M)) ≤ 0) ∨
        (0 ≤ pcr_planeEval2D h.1 h.2 (pcr_parabolaPt i.val) ∧
         0 ≤ pcr_planeEval2D h.1 h.2 (pcr_parabolaPt ((i.val + 1) % M))) := by
      intro h hh i
      rcases List.mem_flatMap.mp hh with ⟨v, hv, hhv⟩
      exact hSecantSigns₂ v hv h hhv i
    obtain ⟨hMeshM, hM_sub_U₁, hM_sign_lines⟩ := hIterCut lines hLinesSec
    let mTris := lines.foldr (fun h K => K.flatMap (pcr_cutSingleTri2D h.1 h.2)) uTris₁
    have hM_sign_U₂ : ∀ m ∈ mTris, ∀ u₂ ∈ uTris₂, ∀ h ∈ pcr_triHalfPlanes2D u₂,
        (∀ x ∈ triHull2D m, pcr_planeEval2D h.1 h.2 x ≤ 0) ∨
        (∀ x ∈ triHull2D m, 0 ≤ pcr_planeEval2D h.1 h.2 x) :=
      fun m hm u₂ hu₂ h hh => hM_sign_lines h (List.mem_flatMap.mpr ⟨u₂, hu₂, hh⟩) m hm
    obtain ⟨domTris, tgtTris, φ, φ_inv,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      hCarrDom, hCarrTgt, h15, h16, h17, h18, h19, h20, h21, h22⟩ :=
      parabola_mesh_pushforward_rel_homeo_2d P₁ P₂ myTris₁ uTris₁ myTris₂ uTris₂ mTris Φ₁ Φ₂
        hSimple₁ hSimple₂ hlen hParab₁ hParab₂ hMeshU₂ hMeshM hM_sub_U₁ hM_sign_U₂
    exact ⟨domTris, tgtTris, φ, φ_inv,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      hCarrDom.trans hCarr₁, hCarrTgt.trans hCarr₂,
      h15, h16, h17, h18, h19, h20, h21, h22⟩


theorem subdivided_extremal_poly_and_model_square (hWind : WindingEngineSpec)
    (hPoly2D : RelPolyHomeo2DSpec) (R₀ : ℝ) (Q₀ : List (ℝ × ℝ))
    (hR₀ : 2 < R₀) (hSimp : IsSimplePoly2D Q₀)
    (hBound : ∀ p ∈ Q₀, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) :
    ∃ (d : ℕ) (Q₁ Q_sq : List (ℝ × ℝ)),
      Q₁.length = Q_sq.length ∧
      IsExtremalInnerPoly2D R₀ Q₁ d ∧
      IsExtremalInnerPoly2D R₀ Q_sq d ∧
      polyEdgeSet2D Q₁ = polyEdgeSet2D Q₀ ∧
      polyEdgeSet2D Q_sq = polyEdgeSet2D (squareLoop2D 1) :=
by
  have hGetCongr : ∀ (L : List (ℝ × ℝ)) {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    intro L a b ha hb h
    subst h
    rfl

  have hModSucc2 : ∀ x m : ℕ, ((x + 1) % m + 1) % m = (x + 2) % m := by
    intro x m
    rw [Nat.mod_add_mod, Nat.add_assoc]

  have hSegCongr : ∀ (L : List (ℝ × ℝ)) {a₁ b₁ : ℕ} (a₂ b₂ : ℕ)
      {ha₁ : a₁ < L.length} {hb₁ : b₁ < L.length}
      (ha₂ : a₂ < L.length) (hb₂ : b₂ < L.length),
      a₁ = a₂ → b₁ = b₂ →
      segment ℝ (L[a₁]'ha₁) (L[b₁]'hb₁) = segment ℝ (L[a₂]'ha₂) (L[b₂]'hb₂) := by
    intro L a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ ha hb
    subst ha; subst hb; rfl

  have hPolyEdgeCongr : ∀ (L : List (ℝ × ℝ)) {a : ℕ} (b : ℕ)
      {ha : a < L.length} (hb : b < L.length),
      a = b →
      segment ℝ (L[a]'ha) (L[(a + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ha))) =
        segment ℝ (L[b]'hb) (L[(b + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hb))) := by
    intro L a b ha hb h
    subst h
    rfl

  have hPolyEdgeCongr2 : ∀ (L : List (ℝ × ℝ)) (i b : ℕ)
      (hi : i < L.length) (hb : b < L.length),
      (i + 1) % L.length = b →
      segment ℝ (L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))
          (L[(i + 2) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) =
        segment ℝ (L[b]'hb)
          (L[(b + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hb))) := by
    intro L i b hi hb hmod
    have h2 : (i + 2) % L.length = (b + 1) % L.length := by
      rw [← hModSucc2 i L.length, hmod]
    exact hSegCongr L b ((b + 1) % L.length) hb (Nat.mod_lt _ (Nat.zero_lt_of_lt hb)) hmod h2

  have hWrayEq : ∀ (P : List (ℝ × ℝ)) (x : ℝ × ℝ),
      wRay P x = ∑ i : Fin P.length,
        edgeCrossInt (P[i.val]'i.isLt)
          (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x :=
    fun P x => (Fin.sum_univ_def _).symm

  
  have hNodupOfSimp : ∀ P : List (ℝ × ℝ), IsSimplePoly2D P → P.Nodup := by
    intro P hS
    rw [List.nodup_iff_injective_getElem]
    intro i j hEq
    change P[i.val]'i.isLt = P[j.val]'j.isLt at hEq
    by_contra hNe
    have hNeVal : i.val ≠ j.val := fun h => hNe (Fin.ext h)
    have hPos : 0 < P.length := Nat.zero_lt_of_lt i.isLt
    by_cases h1 : (i.val + 1) % P.length = j.val
    · exact hS.2.1 i (hEq.trans (hGetCongr P j.isLt _ h1.symm))
    · by_cases h2 : (j.val + 1) % P.length = i.val
      · exact hS.2.1 j (hEq.symm.trans (hGetCongr P i.isLt _ h2.symm))
      · have hDisj := hS.2.2.2 i j hNeVal h1 h2
        have hMem1 : P[i.val]'i.isLt ∈ segment ℝ (P[i.val]'i.isLt)
            (P[(i.val + 1) % P.length]'(Nat.mod_lt _ hPos)) :=
          left_mem_segment ℝ _ _
        have hMem2 : P[i.val]'i.isLt ∈ segment ℝ (P[j.val]'j.isLt)
            (P[(j.val + 1) % P.length]'(Nat.mod_lt _ hPos)) := by
          rw [hEq]
          exact left_mem_segment ℝ _ _
        exact Set.disjoint_left.mp hDisj hMem1 hMem2

  
  have hRevProps : ∀ P : List (ℝ × ℝ), IsSimplePoly2D P →
      IsSimplePoly2D P.reverse ∧
      polyEdgeSet2D P.reverse = polyEdgeSet2D P ∧
      ∀ x : ℝ × ℝ, wRay P.reverse x = -wRay P x := by
    intro P hS
    let L : ℕ := P.length
    have hL3 : 3 ≤ L := hS.1
    have hL_pos : 0 < L := by omega
    have hLenR : P.reverse.length = L := List.length_reverse
    let φv : ℕ → ℕ := fun k => L - 1 - (k + 1) % L
    have hφ_lt : ∀ k : ℕ, φv k < L := by
      intro k
      have := Nat.mod_lt (k + 1) hL_pos
      dsimp only [φv]
      omega
    have hφ_succ : ∀ k : ℕ, k < L → (φv k + 1) % L = L - 1 - k := by
      intro k hk
      dsimp only [φv]
      by_cases hk1 : k + 1 < L
      · rw [Nat.mod_eq_of_lt hk1]
        have hlt : L - 1 - (k + 1) + 1 < L := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      · have hkeq : k + 1 = L := by omega
        rw [hkeq, Nat.mod_self]
        have hsub : L - 1 - 0 + 1 = L := by omega
        rw [hsub, Nat.mod_self]
        omega
    have hφ_inv : ∀ k : ℕ, k < L → φv (φv k) = k := by
      intro k hk
      change L - 1 - (φv k + 1) % L = k
      rw [hφ_succ k hk]
      omega
    let φ : Fin L ≃ Fin L := {
      toFun := fun i => ⟨φv i.val, hφ_lt i.val⟩
      invFun := fun i => ⟨φv i.val, hφ_lt i.val⟩
      left_inv := fun i => Fin.ext (hφ_inv i.val i.isLt)
      right_inv := fun i => Fin.ext (hφ_inv i.val i.isLt)
    }
    have hRevGet0 : ∀ (k : ℕ) (hkR : k < P.reverse.length) (hkL : k < L),
        P.reverse[k]'hkR = P[(φv k + 1) % L]'(Nat.mod_lt _ hL_pos) := by
      intro k hkR hkL
      rw [List.getElem_reverse]
      exact hGetCongr P _ _ (by rw [hφ_succ k hkL])
    have hRevGet1 : ∀ (k : ℕ) (hkL : k < L)
        (hk1R : (k + 1) % P.reverse.length < P.reverse.length),
        P.reverse[(k + 1) % P.reverse.length]'hk1R = P[φv k]'(hφ_lt k) := by
      intro k hkL hk1R
      rw [List.getElem_reverse]
      exact hGetCongr P _ _ (by dsimp only [φv]; rw [hLenR])
    have hRevEdge : ∀ (k : ℕ) (hkR : k < P.reverse.length) (hkL : k < L),
        segment ℝ (P.reverse[k]'hkR)
          (P.reverse[(k + 1) % P.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkR))) =
        segment ℝ (P[φv k]'(hφ_lt k)) (P[(φv k + 1) % L]'(Nat.mod_lt _ hL_pos)) := by
      intro k hkR hkL
      rw [hRevGet0 k hkR hkL, hRevGet1 k hkL _, segment_symm]
    refine ⟨⟨by omega, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i
      have hiL : i.val < L := by rw [← hLenR]; exact i.isLt
      rw [hRevGet0 i.val i.isLt hiL, hRevGet1 i.val hiL _]
      exact (hS.2.1 ⟨φv i.val, hφ_lt i.val⟩).symm
    · intro i
      have hiL : i.val < L := by rw [← hLenR]; exact i.isLt
      let i1 : ℕ := (i.val + 1) % L
      have hi1L : i1 < L := Nat.mod_lt _ hL_pos
      have hi1R : (i.val + 1) % P.reverse.length < P.reverse.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
      have hSeg1 : segment ℝ (P.reverse[i.val]'i.isLt)
          (P.reverse[(i.val + 1) % P.reverse.length]'hi1R) =
          segment ℝ (P[φv i.val]'(hφ_lt i.val)) (P[(φv i.val + 1) % L]'(Nat.mod_lt _ hL_pos)) :=
        hRevEdge i.val i.isLt hiL
      have hi2Eq : ((i.val + 1) % P.reverse.length + 1) % P.reverse.length =
          (i.val + 2) % P.reverse.length :=
        hModSucc2 i.val P.reverse.length
      have hSeg2 : segment ℝ (P.reverse[(i.val + 1) % P.reverse.length]'hi1R)
          (P.reverse[(i.val + 2) % P.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          segment ℝ (P[φv i1]'(hφ_lt i1)) (P[(φv i1 + 1) % L]'(Nat.mod_lt _ hL_pos)) := by
        have hTmp := hRevEdge ((i.val + 1) % P.reverse.length) hi1R
          (lt_of_lt_of_eq hi1R hLenR)
        have hEnd : P.reverse[((i.val + 1) % P.reverse.length + 1) % P.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi1R)) =
            P.reverse[(i.val + 2) % P.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
          hGetCongr P.reverse _ _ hi2Eq
        rw [hEnd] at hTmp
        have hModEq : (i.val + 1) % P.reverse.length = i1 :=
          congrArg ((i.val + 1) % ·) hLenR
        simpa only [hModEq] using hTmp
      have hφ_i1_succ : (φv i1 + 1) % L = φv i.val := hφ_succ i1 hi1L
      have hφ_i1_succ2 : (φv i1 + 2) % L = (φv i.val + 1) % L := by
        rw [← hModSucc2 (φv i1) L, hφ_i1_succ]
      rw [hSeg1, hSeg2, Set.inter_comm]
      have hConsec := hS.2.2.1 ⟨φv i1, hφ_lt i1⟩
      dsimp only at hConsec
      have hM1 : P[(φv i1 + 1) % L]'(Nat.mod_lt _ hL_pos) = P[φv i.val]'(hφ_lt i.val) :=
        hGetCongr P _ _ hφ_i1_succ
      have hM2 : P[(φv i1 + 2) % L]'(Nat.mod_lt _ hL_pos) = P[(φv i.val + 1) % L]'(Nat.mod_lt _ hL_pos) :=
        hGetCongr P _ _ hφ_i1_succ2
      rw [hM1, hM2] at hConsec
      rw [hM1, hRevGet1 i.val hiL hi1R]
      exact hConsec
    · intro i j hne h1 h2
      have hiL : i.val < L := by rw [← hLenR]; exact i.isLt
      have hjL : j.val < L := by rw [← hLenR]; exact j.isLt
      rw [hRevEdge i.val i.isLt hiL, hRevEdge j.val j.isLt hjL]
      refine hS.2.2.2 ⟨φv i.val, hφ_lt i.val⟩ ⟨φv j.val, hφ_lt j.val⟩ ?_ ?_ ?_
      · intro hEq
        have := congrArg φv hEq
        rw [hφ_inv i.val hiL, hφ_inv j.val hjL] at this
        exact hne this
      · intro hEq
        dsimp only at hEq
        rw [hφ_succ i.val hiL] at hEq
        dsimp only [φv] at hEq
        have hmod_lt := Nat.mod_lt (j.val + 1) hL_pos
        have hj1 : (j.val + 1) % L = i.val := by omega
        exact h2 ((congrArg ((j.val + 1) % ·) hLenR).trans hj1)
      · intro hEq
        dsimp only at hEq
        rw [hφ_succ j.val hjL] at hEq
        dsimp only [φv] at hEq
        have hmod_lt := Nat.mod_lt (i.val + 1) hL_pos
        have hi1 : (i.val + 1) % L = j.val := by omega
        exact h1 ((congrArg ((i.val + 1) % ·) hLenR).trans hi1)
    · ext p
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hp⟩
        have hiL : i.val < L := by rw [← hLenR]; exact i.isLt
        rw [hRevEdge i.val i.isLt hiL] at hp
        exact ⟨⟨φv i.val, hφ_lt i.val⟩, hp⟩
      · rintro ⟨k, hp⟩
        let i_val : ℕ := φv k.val
        have hiR : i_val < P.reverse.length := by rw [hLenR]; exact hφ_lt k.val
        refine ⟨⟨i_val, hiR⟩, ?_⟩
        dsimp only
        rw [hRevEdge i_val hiR (hφ_lt k.val)]
        have hInvK : φv i_val = k.val := hφ_inv k.val k.isLt
        have hA : P[φv i_val]'(hφ_lt i_val) = P[k.val]'k.isLt := hGetCongr P _ _ hInvK
        have hB : P[(φv i_val + 1) % L]'(Nat.mod_lt _ hL_pos) =
            P[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos) :=
          hGetCongr P _ _ (by rw [hInvK])
        rwa [hA, hB]
    · intro x
      rw [hWrayEq P.reverse x, hWrayEq P x]
      let eR : Fin L ≃ Fin P.reverse.length := (finCongr hLenR).symm
      rw [← Equiv.sum_comp eR]
      have hTerm : ∀ r : Fin L,
          edgeCrossInt (P.reverse[(eR r).val]'(eR r).isLt)
            (P.reverse[((eR r).val + 1) % P.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (eR r).isLt))) x =
          -edgeCrossInt (P[(φ r).val]'(φ r).isLt)
            (P[((φ r).val + 1) % L]'(Nat.mod_lt _ hL_pos)) x := by
        intro r
        have hr_eq : (eR r).val = r.val := rfl
        have h0 : P.reverse[(eR r).val]'(eR r).isLt = P[(φv r.val + 1) % L]'(Nat.mod_lt _ hL_pos) :=
          hRevGet0 r.val (eR r).isLt r.isLt
        have h1 : P.reverse[((eR r).val + 1) % P.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (eR r).isLt)) =
            P[φv r.val]'(hφ_lt r.val) :=
          hRevGet1 r.val r.isLt _
        rw [h0, h1, hWind.1]
        rfl
      simp_rw [hTerm, Finset.sum_neg_distrib]
      congr 1
      exact Equiv.sum_comp φ (fun k : Fin L =>
        edgeCrossInt (P[k.val]'k.isLt) (P[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos)) x)

  
  let rotOf : List (ℝ × ℝ) → ℕ → List (ℝ × ℝ) := fun P u =>
    List.ofFn (fun r : Fin P.length =>
      P[(u + r.val) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))

  have hRotProps : ∀ (P : List (ℝ × ℝ)) (u : ℕ), IsSimplePoly2D P → u < P.length →
      (rotOf P u).length = P.length ∧
      (∀ v ∈ rotOf P u, v ∈ P) ∧
      IsSimplePoly2D (rotOf P u) ∧
      polyEdgeSet2D (rotOf P u) = polyEdgeSet2D P ∧
      ∀ x : ℝ × ℝ, wRay (rotOf P u) x = wRay P x := by
    intro P u hS hu
    let L : ℕ := P.length
    have hL3 : 3 ≤ L := hS.1
    have hL_pos : 0 < L := by omega
    let Q := rotOf P u
    have hLenQ : Q.length = L := List.length_ofFn
    let ψ : Fin L ≃ Fin L := {
      toFun := fun r => ⟨(u + r.val) % L, Nat.mod_lt _ hL_pos⟩
      invFun := fun s => ⟨(L - u + s.val) % L, Nat.mod_lt _ hL_pos⟩
      left_inv := fun r => by
        ext
        dsimp only
        calc (L - u + (u + r.val) % L) % L = (L - u + (u + r.val)) % L := Nat.add_mod_mod _ _ _
          _ = (r.val + L) % L := by congr 1; omega
          _ = r.val % L := Nat.add_mod_right r.val L
          _ = r.val := Nat.mod_eq_of_lt r.isLt
      right_inv := fun s => by
        ext
        dsimp only
        calc (u + (L - u + s.val) % L) % L = (u + (L - u + s.val)) % L := Nat.add_mod_mod _ _ _
          _ = (s.val + L) % L := by congr 1; omega
          _ = s.val % L := Nat.add_mod_right s.val L
          _ = s.val := Nat.mod_eq_of_lt s.isLt
    }
    have hGetQ0 : ∀ (r : ℕ) (hrQ : r < Q.length),
        Q[r]'hrQ = P[(u + r) % L]'(Nat.mod_lt _ hL_pos) := by
      intro r hrQ
      dsimp only [Q, rotOf]
      rw [List.getElem_ofFn]
    have hGetQ1 : ∀ (r : ℕ) (hr1Q : (r + 1) % Q.length < Q.length),
        Q[(r + 1) % Q.length]'hr1Q = P[((u + r) % L + 1) % L]'(Nat.mod_lt _ hL_pos) := by
      intro r hr1Q
      rw [hGetQ0 _ hr1Q]
      refine hGetCongr P _ _ ?_
      rw [hLenQ, Nat.add_mod_mod, ← Nat.add_assoc, ← Nat.mod_add_mod]
    have hGetQ2 : ∀ (r : ℕ) (hr2Q : (r + 2) % Q.length < Q.length),
        Q[(r + 2) % Q.length]'hr2Q = P[((u + r) % L + 2) % L]'(Nat.mod_lt _ hL_pos) := by
      intro r hr2Q
      rw [hGetQ0 _ hr2Q]
      refine hGetCongr P _ _ ?_
      rw [hLenQ, Nat.add_mod_mod, ← Nat.add_assoc, ← Nat.mod_add_mod]
    refine ⟨hLenQ, ?_, ⟨by rw [hLenQ]; exact hL3, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro v hv
      rcases List.mem_ofFn.mp hv with ⟨r, rfl⟩
      exact List.getElem_mem _
    · intro i
      rw [hGetQ0 i.val i.isLt, hGetQ1 i.val _]
      exact hS.2.1 ⟨(u + i.val) % L, Nat.mod_lt _ hL_pos⟩
    · intro i
      rw [hGetQ0 i.val i.isLt, hGetQ1 i.val _, hGetQ2 i.val _]
      exact hS.2.2.1 ⟨(u + i.val) % L, Nat.mod_lt _ hL_pos⟩
    · intro i j hne h1 h2
      have hiL : i.val < L := by rw [← hLenQ]; exact i.isLt
      have hjL : j.val < L := by rw [← hLenQ]; exact j.isLt
      rw [hGetQ0 i.val i.isLt, hGetQ1 i.val _, hGetQ0 j.val j.isLt, hGetQ1 j.val _]
      refine hS.2.2.2 (ψ ⟨i.val, hiL⟩) (ψ ⟨j.val, hjL⟩) ?_ ?_ ?_
      · intro hEq
        have := ψ.injective (Fin.ext hEq)
        exact hne (Fin.mk.inj this)
      · intro hEq
        change ((u + i.val) % L + 1) % L = (u + j.val) % L at hEq
        let i1 : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hL_pos⟩
        have hEq' : (ψ i1).val = (ψ ⟨j.val, hjL⟩).val := by
          change (u + (i.val + 1) % L) % L = (u + j.val) % L
          rw [Nat.add_mod_mod, ← Nat.add_assoc, ← Nat.mod_add_mod]
          exact hEq
        have hVal : (i.val + 1) % L = j.val := Fin.mk.inj (ψ.injective (Fin.ext hEq'))
        exact h1 ((congrArg ((i.val + 1) % ·) hLenQ).trans hVal)
      · intro hEq
        change ((u + j.val) % L + 1) % L = (u + i.val) % L at hEq
        let j1 : Fin L := ⟨(j.val + 1) % L, Nat.mod_lt _ hL_pos⟩
        have hEq' : (ψ j1).val = (ψ ⟨i.val, hiL⟩).val := by
          change (u + (j.val + 1) % L) % L = (u + i.val) % L
          rw [Nat.add_mod_mod, ← Nat.add_assoc, ← Nat.mod_add_mod]
          exact hEq
        have hVal : (j.val + 1) % L = i.val := Fin.mk.inj (ψ.injective (Fin.ext hEq'))
        exact h2 ((congrArg ((j.val + 1) % ·) hLenQ).trans hVal)
    · ext p
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hp⟩
        rw [hGetQ0 i.val i.isLt, hGetQ1 i.val _] at hp
        exact ⟨⟨(u + i.val) % L, Nat.mod_lt _ hL_pos⟩, hp⟩
      · rintro ⟨k, hp⟩
        let r : Fin L := ψ.symm k
        have hrQ : r.val < Q.length := by rw [hLenQ]; exact r.isLt
        refine ⟨⟨r.val, hrQ⟩, ?_⟩
        dsimp only
        rw [hGetQ0 r.val hrQ, hGetQ1 r.val _]
        have hψr : (u + r.val) % L = k.val := congrArg Fin.val (ψ.apply_symm_apply k)
        have hA : P[(u + r.val) % L]'(Nat.mod_lt _ hL_pos) = P[k.val]'k.isLt :=
          hGetCongr P _ _ hψr
        have hB : P[((u + r.val) % L + 1) % L]'(Nat.mod_lt _ hL_pos) =
            P[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos) :=
          hGetCongr P _ _ (by rw [hψr])
        rwa [hA, hB]
    · intro x
      rw [hWrayEq Q x, hWrayEq P x]
      let eQ : Fin L ≃ Fin Q.length := (finCongr hLenQ).symm
      rw [← Equiv.sum_comp eQ]
      have hTerm : ∀ r : Fin L,
          edgeCrossInt (Q[(eQ r).val]'(eQ r).isLt)
            (Q[((eQ r).val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (eQ r).isLt))) x =
          edgeCrossInt (P[(ψ r).val]'(ψ r).isLt)
            (P[((ψ r).val + 1) % L]'(Nat.mod_lt _ hL_pos)) x := by
        intro r
        rw [hGetQ0 (eQ r).val (eQ r).isLt, hGetQ1 (eQ r).val _]
        rfl
      simp_rw [hTerm]
      exact Equiv.sum_comp ψ (fun k : Fin L =>
        edgeCrossInt (P[k.val]'k.isLt) (P[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos)) x)

  
  have hExtSpan : ∀ P : List (ℝ × ℝ), IsSimplePoly2D P →
      ∃ u₀ d₀ : ℕ, u₀ < P.length ∧ 1 ≤ d₀ ∧ d₀ < P.length ∧
        ∀ (h0 : 0 < (rotOf P u₀).length) (hd : d₀ < (rotOf P u₀).length),
          ((rotOf P u₀)[0]'h0).1 < ((rotOf P u₀)[d₀]'hd).1 ∧
          ∀ v ∈ rotOf P u₀, ((rotOf P u₀)[0]'h0).1 ≤ v.1 ∧ v.1 ≤ ((rotOf P u₀)[d₀]'hd).1 := by
    intro P hS
    let n : ℕ := P.length
    have hn3 : 3 ≤ n := hS.1
    have hn_pos : 0 < n := by omega
    have hUnivNe : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    obtain ⟨i_min, _, hMinLex⟩ :=
      Finset.exists_min_image Finset.univ (fun i : Fin n => toLex (P[i.val]'i.isLt)) hUnivNe
    obtain ⟨i_max, _, hMaxX⟩ :=
      Finset.exists_max_image Finset.univ (fun i : Fin n => (P[i.val]'i.isLt).1) hUnivNe
    have hMinProps : ∀ k : Fin n,
        (P[i_min.val]'i_min.isLt).1 ≤ (P[k.val]'k.isLt).1 ∧
        ((P[k.val]'k.isLt).1 = (P[i_min.val]'i_min.isLt).1 →
          (P[i_min.val]'i_min.isLt).2 ≤ (P[k.val]'k.isLt).2) := by
      intro k
      have hle := Prod.Lex.toLex_le_toLex.mp (hMinLex k (Finset.mem_univ k))
      rcases hle with hlt | ⟨heq, hy⟩
      · exact ⟨le_of_lt hlt, fun h => absurd h (ne_of_gt hlt)⟩
      · exact ⟨le_of_eq heq, fun _ => hy⟩
    have hStrictX : (P[i_min.val]'i_min.isLt).1 < (P[i_max.val]'i_max.isLt).1 := by
      by_contra hNotLt
      have hAllX : ∀ k : Fin n, (P[k.val]'k.isLt).1 = (P[i_min.val]'i_min.isLt).1 := by
        intro k
        have hlo := (hMinProps k).1
        have hhi := hMaxX k (Finset.mem_univ k)
        linarith
      let x₀ : ℝ := (P[i_min.val]'i_min.isLt).1
      let y₀ : ℝ := (P[i_min.val]'i_min.isLt).2
      let i_prev : Fin n := ⟨(n - 1 + i_min.val) % n, Nat.mod_lt _ hn_pos⟩
      let i_next : Fin n := ⟨(i_min.val + 1) % n, Nat.mod_lt _ hn_pos⟩
      have hPrev1 : (i_prev.val + 1) % n = i_min.val := by
        dsimp only [i_prev]
        calc ((n - 1 + i_min.val) % n + 1) % n = (n - 1 + i_min.val + 1) % n := Nat.mod_add_mod _ _ _
          _ = (i_min.val + n) % n := by congr 1; omega
          _ = i_min.val % n := Nat.add_mod_right _ _
          _ = i_min.val := Nat.mod_eq_of_lt i_min.isLt
      have hPrev2 : (i_prev.val + 2) % n = i_next.val := by
        dsimp only [i_prev, i_next]
        calc ((n - 1 + i_min.val) % n + 2) % n = (n - 1 + i_min.val + 2) % n := Nat.mod_add_mod _ _ _
          _ = ((i_min.val + 1) + n) % n := by congr 1; omega
          _ = (i_min.val + 1) % n := Nat.add_mod_right _ _
      have hy_prev_gt : y₀ < (P[i_prev.val]'i_prev.isLt).2 := by
        have hne : P[i_prev.val]'i_prev.isLt ≠ P[i_min.val]'i_min.isLt := by
          intro hEq
          apply hS.2.1 i_prev
          exact hEq.trans (hGetCongr P i_min.isLt _ hPrev1.symm)
        have hx_eq := hAllX i_prev
        have hy_le := (hMinProps i_prev).2 hx_eq
        rcases lt_or_eq_of_le hy_le with hlt | heq
        · exact hlt
        · exfalso; apply hne; ext
          · exact hx_eq
          · exact heq.symm
      have hy_next_gt : y₀ < (P[i_next.val]'i_next.isLt).2 := by
        have hne : P[i_min.val]'i_min.isLt ≠ P[i_next.val]'i_next.isLt := hS.2.1 i_min
        have hx_eq := hAllX i_next
        have hy_le := (hMinProps i_next).2 hx_eq
        rcases lt_or_eq_of_le hy_le with hlt | heq
        · exact hlt
        · exfalso; apply hne; ext
          · exact hx_eq.symm
          · exact heq
      let y_star : ℝ := min (P[i_prev.val]'i_prev.isLt).2 (P[i_next.val]'i_next.isLt).2
      have hy_lt_star : y₀ < y_star := lt_min hy_prev_gt hy_next_gt
      have hstar_le_prev : y_star ≤ (P[i_prev.val]'i_prev.isLt).2 := min_le_left _ _
      have hstar_le_next : y_star ≤ (P[i_next.val]'i_next.isLt).2 := min_le_right _ _
      let p_star : ℝ × ℝ := (x₀, y_star)
      have hp_seg1 : p_star ∈ segment ℝ (P[i_prev.val]'i_prev.isLt)
          (P[(i_prev.val + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
        rw [hGetCongr P _ i_min.isLt hPrev1, segment_eq_image]
        let d₁ : ℝ := (P[i_prev.val]'i_prev.isLt).2 - y₀
        have hd₁_pos : 0 < d₁ := by dsimp only [d₁]; linarith
        have hd₁_ne : d₁ ≠ 0 := ne_of_gt hd₁_pos
        let t₁ : ℝ := ((P[i_prev.val]'i_prev.isLt).2 - y_star) / d₁
        refine ⟨t₁, ⟨div_nonneg (by linarith) (le_of_lt hd₁_pos),
          (div_le_one hd₁_pos).mpr (by dsimp only [d₁]; linarith)⟩, ?_⟩
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hAllX i_prev, p_star, x₀]
          ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, p_star]
          change (1 - t₁) * (P[i_prev.val]'i_prev.isLt).2 + t₁ * y₀ = y_star
          dsimp only [t₁, d₁]
          field_simp [hd₁_ne]
          ring
      have hp_seg2 : p_star ∈ segment ℝ (P[(i_prev.val + 1) % n]'(Nat.mod_lt _ hn_pos))
          (P[(i_prev.val + 2) % n]'(Nat.mod_lt _ hn_pos)) := by
        rw [hGetCongr P _ i_min.isLt hPrev1, hGetCongr P _ i_next.isLt hPrev2, segment_eq_image]
        let d₂ : ℝ := (P[i_next.val]'i_next.isLt).2 - y₀
        have hd₂_pos : 0 < d₂ := by dsimp only [d₂]; linarith
        have hd₂_ne : d₂ ≠ 0 := ne_of_gt hd₂_pos
        let t₂ : ℝ := (y_star - y₀) / d₂
        refine ⟨t₂, ⟨div_nonneg (by linarith) (le_of_lt hd₂_pos),
          (div_le_one hd₂_pos).mpr (by dsimp only [d₂]; linarith)⟩, ?_⟩
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hAllX i_next, p_star, x₀]
          ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, p_star]
          change (1 - t₂) * y₀ + t₂ * (P[i_next.val]'i_next.isLt).2 = y_star
          dsimp only [t₂, d₂]
          field_simp [hd₂_ne]
          ring
      have hp_eq : p_star = P[(i_prev.val + 1) % n]'(Nat.mod_lt _ hn_pos) :=
        hS.2.2.1 i_prev ⟨hp_seg1, hp_seg2⟩
      rw [hGetCongr P _ i_min.isLt hPrev1] at hp_eq
      have hy_eq : y_star = y₀ := congrArg Prod.snd hp_eq
      linarith
    let u₀ : ℕ := i_min.val
    let d₀ : ℕ := (n - u₀ + i_max.val) % n
    have hd₀_lt : d₀ < n := Nat.mod_lt _ hn_pos
    have hu_d_mod : (u₀ + d₀) % n = i_max.val := by
      dsimp only [u₀, d₀]
      calc (i_min.val + (n - i_min.val + i_max.val) % n) % n
          = (i_min.val + (n - i_min.val + i_max.val)) % n := Nat.add_mod_mod _ _ _
        _ = (i_max.val + n) % n := by congr 1; omega
        _ = i_max.val % n := Nat.add_mod_right _ _
        _ = i_max.val := Nat.mod_eq_of_lt i_max.isLt
    have hd₀_ge1 : 1 ≤ d₀ := by
      by_contra h0
      have hd₀_eq : d₀ = 0 := by omega
      rw [hd₀_eq, Nat.add_zero, Nat.mod_eq_of_lt i_min.isLt] at hu_d_mod
      have hFinEq : i_min = i_max := Fin.ext hu_d_mod
      rw [hFinEq] at hStrictX
      exact lt_irrefl _ hStrictX
    refine ⟨u₀, d₀, i_min.isLt, hd₀_ge1, hd₀_lt, ?_⟩
    intro h0 hd
    have hQ0 : (rotOf P u₀)[0]'h0 = P[i_min.val]'i_min.isLt := by
      dsimp only [rotOf]
      rw [List.getElem_ofFn]
      exact hGetCongr P _ _ (by dsimp [u₀]; exact Nat.mod_eq_of_lt i_min.isLt)
    have hQd : (rotOf P u₀)[d₀]'hd = P[i_max.val]'i_max.isLt := by
      dsimp only [rotOf]
      rw [List.getElem_ofFn]
      exact hGetCongr P _ _ hu_d_mod
    rw [hQ0, hQd]
    refine ⟨hStrictX, ?_⟩
    intro v hv
    rcases List.mem_ofFn.mp hv with ⟨r, rfl⟩
    let k : Fin n := ⟨(u₀ + r.val) % n, Nat.mod_lt _ hn_pos⟩
    exact ⟨(hMinProps k).1, hMaxX k (Finset.mem_univ k)⟩

  
  let midSubdiv : List (ℝ × ℝ) → List (ℝ × ℝ) := fun P =>
    List.ofFn (fun r : Fin (2 * P.length) =>
      if r.val % 2 = 0 then
        P[r.val / 2]'(by have := r.isLt; omega)
      else
        (1 / 2 : ℝ) • (P[r.val / 2]'(by have := r.isLt; omega) +
          P[(r.val / 2 + 1) % P.length]'(Nat.mod_lt _ (by have := r.isLt; omega))))

  have hMidSegProps : ∀ (a b : ℝ × ℝ), a ≠ b →
      let m := (1 / 2 : ℝ) • (a + b)
      m ∈ segment ℝ a b ∧
      a ≠ m ∧
      m ≠ b ∧
      b ∉ segment ℝ a m ∧
      a ∉ segment ℝ m b ∧
      segment ℝ a m ∩ segment ℝ m b ⊆ {m} ∧
      segment ℝ a m ∪ segment ℝ m b = segment ℝ a b := by
    intro a b hab m
    have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have hm_mem : m ∈ segment ℝ a b := by
      rw [segment_eq_image]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      dsimp only [m]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hParamL : ∀ s : ℝ, (1 - s) • a + s • m = a + (s / 2) • (b - a) := by
      intro s
      dsimp only [m]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hParamR : ∀ t : ℝ, (1 - t) • m + t • b = a + ((1 + t) / 2) • (b - a) := by
      intro t
      dsimp only [m]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    refine ⟨hm_mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hEq
      have h0 : (1 / 2 : ℝ) • (b - a) = 0 := by
        calc (1 / 2 : ℝ) • (b - a) = m - a := by
              dsimp only [m]
              ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          _ = 0 := by rw [← hEq, sub_self]
      rcases smul_eq_zero.mp h0 with hc | hd
      · norm_num at hc
      · exact hba_ne hd
    · intro hEq
      have h0 : (1 / 2 : ℝ) • (b - a) = 0 := by
        calc (1 / 2 : ℝ) • (b - a) = b - m := by
              dsimp only [m]
              ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          _ = 0 := by rw [hEq, sub_self]
      rcases smul_eq_zero.mp h0 with hc | hd
      · norm_num at hc
      · exact hba_ne hd
    · intro hb_mem
      rw [segment_eq_image] at hb_mem
      rcases hb_mem with ⟨s, ⟨_, hs1⟩, hs_eq⟩
      dsimp only at hs_eq
      rw [hParamL s] at hs_eq
      have h0 : (1 - s / 2) • (b - a) = 0 := by
        calc (1 - s / 2) • (b - a) = b - (a + (s / 2) • (b - a)) := by
              ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          _ = 0 := by rw [hs_eq, sub_self]
      rcases smul_eq_zero.mp h0 with hc | hd
      · linarith
      · exact hba_ne hd
    · intro ha_mem
      rw [segment_eq_image] at ha_mem
      rcases ha_mem with ⟨t, ⟨ht0, _⟩, ht_eq⟩
      dsimp only at ht_eq
      rw [hParamR t] at ht_eq
      have h0 : ((1 + t) / 2) • (b - a) = 0 := by
        calc ((1 + t) / 2) • (b - a) = (a + ((1 + t) / 2) • (b - a)) - a := by abel
          _ = 0 := by rw [ht_eq, sub_self]
      rcases smul_eq_zero.mp h0 with hc | hd
      · linarith
      · exact hba_ne hd
    · rintro p ⟨hp1, hp2⟩
      rw [segment_eq_image] at hp1 hp2
      rcases hp1 with ⟨s, ⟨hs0, hs1⟩, rfl⟩
      rcases hp2 with ⟨t, ⟨ht0, _⟩, hEq⟩
      dsimp only at hEq ⊢
      rw [hParamL s, hParamR t] at hEq
      have h0 : ((1 + t - s) / 2) • (b - a) = 0 := by
        calc ((1 + t - s) / 2) • (b - a)
            = (a + ((1 + t) / 2) • (b - a)) - (a + (s / 2) • (b - a)) := by
              ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          _ = 0 := by rw [hEq, sub_self]
      rcases smul_eq_zero.mp h0 with hc | hd
      · have hs_eq1 : s = 1 := by linarith
        rw [Set.mem_singleton_iff, hs_eq1]
        simp
      · exact absurd hd hba_ne
    · apply Set.Subset.antisymm
      · exact Set.union_subset
          ((convex_segment a b).segment_subset (left_mem_segment ℝ a b) hm_mem)
          ((convex_segment a b).segment_subset hm_mem (right_mem_segment ℝ a b))
      · intro p hp
        rw [segment_eq_image] at hp
        rcases hp with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        dsimp only
        by_cases hth : t ≤ 1 / 2
        · left
          rw [segment_eq_image]
          refine ⟨2 * t, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp only [m]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        · right
          rw [segment_eq_image]
          refine ⟨2 * t - 1, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp only [m]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

  have hSubdivProps : ∀ P : List (ℝ × ℝ), IsSimplePoly2D P →
      (midSubdiv P).length = 2 * P.length ∧
      (∀ (k : ℕ) (hk : k < P.length) (hk2 : 2 * k < (midSubdiv P).length),
        (midSubdiv P)[2 * k]'hk2 = P[k]'hk) ∧
      (∀ v ∈ midSubdiv P, v ∈ P ∨ ∃ a ∈ P, ∃ b ∈ P, v = (1 / 2 : ℝ) • (a + b)) ∧
      IsSimplePoly2D (midSubdiv P) ∧
      polyEdgeSet2D (midSubdiv P) = polyEdgeSet2D P ∧
      ∀ x : ℝ × ℝ, wRay (midSubdiv P) x = wRay P x := by
    intro P hS
    let N : ℕ := P.length
    have hN3 : 3 ≤ N := hS.1
    have hN_pos : 0 < N := by omega
    let Q := midSubdiv P
    have hLenQ : Q.length = 2 * N := List.length_ofFn
    have hGetEven : ∀ (k : ℕ) (hk : k < N) (hk2 : 2 * k < Q.length),
        Q[2 * k]'hk2 = P[k]'hk := by
      intro k hk hk2
      dsimp only [Q, midSubdiv]
      rw [List.getElem_ofFn]
      have hmod : (2 * k) % 2 = 0 := by omega
      have hdiv : (2 * k) / 2 = k := by omega
      simp only [hmod, ↓reduceIte]
      exact hGetCongr P _ hk hdiv
    have hGetOdd : ∀ (k : ℕ) (hk : k < N) (hk1 : 2 * k + 1 < Q.length),
        Q[2 * k + 1]'hk1 =
          (1 / 2 : ℝ) • (P[k]'hk + P[(k + 1) % N]'(Nat.mod_lt _ hN_pos)) := by
      intro k hk hk1
      dsimp only [Q, midSubdiv]
      rw [List.getElem_ofFn]
      have hmod : ¬ ((2 * k + 1) % 2 = 0) := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp only [hmod, ↓reduceIte]
      congr 2
      · exact hGetCongr P _ hk hdiv
      · exact hGetCongr P _ _ (by rw [hdiv])
    have hModEvenSucc : ∀ (k : ℕ), k < N → (2 * k + 1) % Q.length = 2 * k + 1 := by
      intro k hk
      rw [hLenQ]
      exact Nat.mod_eq_of_lt (by omega)
    have hModOddSucc : ∀ (k : ℕ), k < N → ((2 * k + 1) + 1) % Q.length = 2 * ((k + 1) % N) := by
      intro k hk
      rw [hLenQ]
      by_cases hk1 : k + 1 < N
      · rw [Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hkeq : k + 1 = N := by omega
        have h2 : (2 * k + 1) + 1 = 2 * N := by omega
        rw [hkeq, h2, Nat.mod_self, Nat.mod_self, Nat.mul_zero]
    have hEdgeEven : ∀ (k : ℕ) (hk : k < N) (hr : 2 * k < Q.length),
        segment ℝ (Q[2 * k]'hr) (Q[(2 * k + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))) =
          segment ℝ (P[k]'hk)
            ((1 / 2 : ℝ) • (P[k]'hk + P[(k + 1) % N]'(Nat.mod_lt _ hN_pos))) := by
      intro k hk hr
      have hr1 : 2 * k + 1 < Q.length := by rw [hLenQ]; omega
      rw [hGetEven k hk hr, hGetCongr Q _ hr1 (hModEvenSucc k hk), hGetOdd k hk hr1]
    have hEdgeOdd : ∀ (k : ℕ) (hk : k < N) (hr : 2 * k + 1 < Q.length),
        segment ℝ (Q[2 * k + 1]'hr)
            (Q[((2 * k + 1) + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))) =
          segment ℝ ((1 / 2 : ℝ) • (P[k]'hk + P[(k + 1) % N]'(Nat.mod_lt _ hN_pos)))
            (P[(k + 1) % N]'(Nat.mod_lt _ hN_pos)) := by
      intro k hk hr
      have hk_mod : (k + 1) % N < N := Nat.mod_lt _ hN_pos
      have hr2 : 2 * ((k + 1) % N) < Q.length := by rw [hLenQ]; omega
      rw [hGetOdd k hk hr, hGetCongr Q _ hr2 (hModOddSucc k hk), hGetEven _ hk_mod hr2]
    have hSubParent : ∀ (r : ℕ) (hr : r < Q.length),
        have hk : r / 2 < N := by rw [hLenQ] at hr; omega
        segment ℝ (Q[r]'hr) (Q[(r + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))) ⊆
          segment ℝ (P[r / 2]'hk) (P[(r / 2 + 1) % N]'(Nat.mod_lt _ hN_pos)) := by
      intro r hr hk
      have hMid := hMidSegProps (P[r / 2]'hk) (P[(r / 2 + 1) % N]'(Nat.mod_lt _ hN_pos))
        (hS.2.1 ⟨r / 2, hk⟩)
      by_cases hpar : r % 2 = 0
      · have hr_eq : r = 2 * (r / 2) := by omega
        have hr2 : 2 * (r / 2) < Q.length := hr_eq ▸ hr
        rw [hPolyEdgeCongr Q (2 * (r / 2)) hr2 hr_eq, hEdgeEven (r / 2) hk hr2,
          ← hMid.2.2.2.2.2.2]
        exact Set.subset_union_left
      · have hr_eq : r = 2 * (r / 2) + 1 := by omega
        have hr2 : 2 * (r / 2) + 1 < Q.length := hr_eq ▸ hr
        rw [hPolyEdgeCongr Q (2 * (r / 2) + 1) hr2 hr_eq, hEdgeOdd (r / 2) hk hr2,
          ← hMid.2.2.2.2.2.2]
        exact Set.subset_union_right
    have hAdjParentDisj : ∀ (u v : ℕ) (hu : u < Q.length) (hv : v < Q.length),
        ((u / 2) + 1) % N = v / 2 →
        (u + 1) % Q.length ≠ v →
        Disjoint
          (segment ℝ (Q[u]'hu) (Q[(u + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hu))))
          (segment ℝ (Q[v]'hv) (Q[(v + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hv)))) := by
      intro u v hu hv hAdjK hNotNext
      rw [Set.disjoint_left]
      intro p hpu hpv
      let k₁ : ℕ := u / 2
      let k₂ : ℕ := v / 2
      have hk₁ : k₁ < N := by dsimp [k₁]; rw [hLenQ] at hu; omega
      have hk₂ : k₂ < N := by dsimp [k₂]; rw [hLenQ] at hv; omega
      have hp1 : p ∈ segment ℝ (P[k₁]'hk₁) (P[(k₁ + 1) % N]'(Nat.mod_lt _ hN_pos)) :=
        hSubParent u hu hpu
      have hp2 : p ∈ segment ℝ (P[k₂]'hk₂) (P[(k₂ + 1) % N]'(Nat.mod_lt _ hN_pos)) :=
        hSubParent v hv hpv
      have hk₂_succ : (k₂ + 1) % N = (k₁ + 2) % N := by
        dsimp only [k₂] at hAdjK ⊢
        rw [← hAdjK]
        exact hModSucc2 k₁ N
      have hp2' : p ∈ segment ℝ (P[(k₁ + 1) % N]'(Nat.mod_lt _ hN_pos))
          (P[(k₁ + 2) % N]'(Nat.mod_lt _ hN_pos)) := by
        rwa [hSegCongr P ((k₁ + 1) % N) ((k₁ + 2) % N)
          (Nat.mod_lt _ hN_pos) (Nat.mod_lt _ hN_pos) hAdjK.symm hk₂_succ] at hp2
      have hp_eq : p = P[(k₁ + 1) % N]'(Nat.mod_lt _ hN_pos) :=
        hS.2.2.1 ⟨k₁, hk₁⟩ ⟨hp1, hp2'⟩
      have hMid₁ := hMidSegProps (P[k₁]'hk₁) (P[(k₁ + 1) % N]'(Nat.mod_lt _ hN_pos))
        (hS.2.1 ⟨k₁, hk₁⟩)
      have hMid₂ := hMidSegProps (P[k₂]'hk₂) (P[(k₂ + 1) % N]'(Nat.mod_lt _ hN_pos))
        (hS.2.1 ⟨k₂, hk₂⟩)
      have hu_odd : u = 2 * k₁ + 1 := by
        by_cases hpar : u % 2 = 0
        · exfalso
          have hu_eq : u = 2 * k₁ := by dsimp [k₁]; omega
          have hu2 : 2 * k₁ < Q.length := hu_eq ▸ hu
          have hpu' : p ∈ segment ℝ (Q[2 * k₁]'hu2)
              (Q[(2 * k₁ + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hu2))) := by
            rwa [hPolyEdgeCongr Q (2 * k₁) hu2 hu_eq] at hpu
          rw [hEdgeEven k₁ hk₁ hu2, hp_eq] at hpu'
          exact hMid₁.2.2.2.1 hpu'
        · dsimp [k₁]; omega
      have hv_even : v = 2 * k₂ := by
        by_cases hpar : v % 2 = 0
        · dsimp [k₂]; omega
        · exfalso
          have hv_eq : v = 2 * k₂ + 1 := by dsimp [k₂]; omega
          have hv2 : 2 * k₂ + 1 < Q.length := hv_eq ▸ hv
          have hpv' : p ∈ segment ℝ (Q[2 * k₂ + 1]'hv2)
              (Q[((2 * k₂ + 1) + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hv2))) := by
            rwa [hPolyEdgeCongr Q (2 * k₂ + 1) hv2 hv_eq] at hpv
          rw [hEdgeOdd k₂ hk₂ hv2, hp_eq,
            hGetCongr P (Nat.mod_lt _ hN_pos) hk₂ hAdjK] at hpv'
          exact hMid₂.2.2.2.2.1 hpv'
      apply hNotNext
      rw [hu_odd, hModOddSucc k₁ hk₁, hAdjK]
      omega
    have hLenMid : (midSubdiv P).length = 2 * N := hLenQ
    refine ⟨hLenQ, hGetEven, ?_, ⟨by rw [hLenQ]; omega, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro v hv
      rcases List.mem_ofFn.mp hv with ⟨r, rfl⟩
      by_cases hpar : r.val % 2 = 0
      · simp only [hpar, ↓reduceIte]
        exact Or.inl (List.getElem_mem _)
      · simp only [hpar, ↓reduceIte]
        exact Or.inr ⟨_, List.getElem_mem _, _, List.getElem_mem _, rfl⟩
    · intro r
      let k : ℕ := r.val / 2
      have hr_lt2N : r.val < 2 * N := lt_of_lt_of_eq r.isLt hLenMid
      have hk : k < N := by dsimp [k]; omega
      have hMid := hMidSegProps (P[k]'hk) (P[(k + 1) % N]'(Nat.mod_lt _ hN_pos)) (hS.2.1 ⟨k, hk⟩)
      by_cases hpar : r.val % 2 = 0
      · have hr_eq : r.val = 2 * k := by dsimp [k]; omega
        have hr2 : 2 * k < Q.length := hr_eq ▸ r.isLt
        have hr1 : 2 * k + 1 < Q.length := by rw [hLenQ]; omega
        rw [hGetCongr Q r.isLt hr2 hr_eq, hGetEven k hk hr2,
          hGetCongr Q _ hr1 (by rw [hr_eq, hModEvenSucc k hk]), hGetOdd k hk hr1]
        exact hMid.2.1
      · have hr_eq : r.val = 2 * k + 1 := by dsimp [k]; omega
        have hr2 : 2 * k + 1 < Q.length := hr_eq ▸ r.isLt
        have hk_mod : (k + 1) % N < N := Nat.mod_lt _ hN_pos
        have hr_next : 2 * ((k + 1) % N) < Q.length := by rw [hLenQ]; omega
        rw [hGetCongr Q r.isLt hr2 hr_eq, hGetOdd k hk hr2,
          hGetCongr Q _ hr_next (by rw [hr_eq, hModOddSucc k hk]), hGetEven _ hk_mod hr_next]
        exact hMid.2.2.1
    · intro r
      let k : ℕ := r.val / 2
      have hr_lt2N : r.val < 2 * N := lt_of_lt_of_eq r.isLt hLenMid
      have hk : k < N := by dsimp [k]; omega
      have hMid := hMidSegProps (P[k]'hk) (P[(k + 1) % N]'(Nat.mod_lt _ hN_pos)) (hS.2.1 ⟨k, hk⟩)
      by_cases hpar : r.val % 2 = 0
      · have hr_eq : r.val = 2 * k := by dsimp [k]; omega
        have hr2 : 2 * k < Q.length := hr_eq ▸ r.isLt
        have hr1 : 2 * k + 1 < Q.length := by rw [hLenQ]; omega
        have h1eq : (r.val + 1) % Q.length = 2 * k + 1 := by rw [hr_eq, hModEvenSucc k hk]
        have hS1 : segment ℝ (Q[r.val]'r.isLt)
            (Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) =
            segment ℝ (P[k]'hk)
              ((1 / 2 : ℝ) • (P[k]'hk + P[(k + 1) % N]'(Nat.mod_lt _ hN_pos))) := by
          rw [hPolyEdgeCongr Q (2 * k) hr2 hr_eq]
          exact hEdgeEven k hk hr2
        have hS2 : segment ℝ (Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))
            (Q[(r.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) =
            segment ℝ ((1 / 2 : ℝ) • (P[k]'hk + P[(k + 1) % N]'(Nat.mod_lt _ hN_pos)))
              (P[(k + 1) % N]'(Nat.mod_lt _ hN_pos)) := by
          rw [hPolyEdgeCongr2 Q r.val (2 * k + 1) r.isLt hr1 h1eq]
          exact hEdgeOdd k hk hr1
        rw [hS1, hS2, hGetCongr Q _ hr1 h1eq, hGetOdd k hk hr1]
        exact hMid.2.2.2.2.2.1
      · have hr_eq : r.val = 2 * k + 1 := by dsimp [k]; omega
        let k' : ℕ := (k + 1) % N
        have hk' : k' < N := Nat.mod_lt _ hN_pos
        have hr_mid : 2 * k' < Q.length := by rw [hLenQ]; omega
        have h1eq : (r.val + 1) % Q.length = 2 * k' := by
          rw [hr_eq, hModOddSucc k hk]
        intro p ⟨hp1, hp2⟩
        have hp_par1 : p ∈ segment ℝ (P[k]'hk) (P[(k + 1) % N]'(Nat.mod_lt _ hN_pos)) :=
          hSubParent r.val r.isLt hp1
        have hp2_rew : p ∈ segment ℝ (Q[2 * k']'hr_mid)
            (Q[(2 * k' + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr_mid))) := by
          rwa [hPolyEdgeCongr2 Q r.val (2 * k') r.isLt hr_mid h1eq] at hp2
        have h2k_div : (2 * k') / 2 = k' := by omega
        have hp_par2 : p ∈ segment ℝ (P[k']'hk') (P[(k' + 1) % N]'(Nat.mod_lt _ hN_pos)) := by
          have htmp := hSubParent (2 * k') hr_mid hp2_rew
          rwa [hPolyEdgeCongr P k' hk' h2k_div] at htmp
        have hk'_succ : (k' + 1) % N = (k + 2) % N := hModSucc2 k N
        rw [hGetCongr P _ (Nat.mod_lt _ hN_pos) hk'_succ] at hp_par2
        have hp_eq := hS.2.2.1 ⟨k, hk⟩ ⟨hp_par1, hp_par2⟩
        rw [hGetCongr Q _ hr_mid h1eq, hGetEven k' hk' hr_mid]
        exact hp_eq
    · intro r s hne h1 h2
      have hr_lt2N : r.val < 2 * N := lt_of_lt_of_eq r.isLt hLenMid
      have hs_lt2N : s.val < 2 * N := lt_of_lt_of_eq s.isLt hLenMid
      let k₁ : ℕ := r.val / 2
      let k₂ : ℕ := s.val / 2
      have hk₁ : k₁ < N := by dsimp [k₁]; omega
      have hk₂ : k₂ < N := by dsimp [k₂]; omega
      by_cases hk_eq : k₁ = k₂
      · exfalso
        have hor : (r.val = 2 * k₁ ∧ s.val = 2 * k₁ + 1) ∨ (s.val = 2 * k₁ ∧ r.val = 2 * k₁ + 1) := by
          dsimp [k₁, k₂] at hk_eq; omega
        rcases hor with ⟨hr0, hs1⟩ | ⟨hs0, hr1⟩
        · apply h1
          rw [hr0, hModEvenSucc k₁ hk₁, hs1]
        · apply h2
          rw [hs0, hModEvenSucc k₁ hk₁, hr1]
      · by_cases hadj1 : (k₁ + 1) % N = k₂
        · exact hAdjParentDisj r.val s.val r.isLt s.isLt hadj1 h1
        · by_cases hadj2 : (k₂ + 1) % N = k₁
          · exact (hAdjParentDisj s.val r.val s.isLt r.isLt hadj2 h2).symm
          · exact Disjoint.mono (hSubParent r.val r.isLt) (hSubParent s.val s.isLt)
              (hS.2.2.2 ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hk_eq hadj1 hadj2)
    · ext p
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨r, hp⟩
        have hr_lt2N : r.val < 2 * N := lt_of_lt_of_eq r.isLt hLenMid
        have hk : r.val / 2 < N := by omega
        exact ⟨⟨r.val / 2, hk⟩, hSubParent r.val r.isLt hp⟩
      · rintro ⟨k, hp⟩
        have hMid := hMidSegProps (P[k.val]'k.isLt) (P[(k.val + 1) % N]'(Nat.mod_lt _ hN_pos))
          (hS.2.1 k)
        rw [← hMid.2.2.2.2.2.2] at hp
        rcases hp with hpL | hpR
        · have hr0 : 2 * k.val < Q.length := by rw [hLenQ]; omega
          refine ⟨⟨2 * k.val, hr0⟩, ?_⟩
          dsimp only
          rwa [hEdgeEven k.val k.isLt hr0]
        · have hr1 : 2 * k.val + 1 < Q.length := by rw [hLenQ]; omega
          refine ⟨⟨2 * k.val + 1, hr1⟩, ?_⟩
          dsimp only
          rwa [hEdgeOdd k.val k.isLt hr1]
    · intro x
      rw [hWrayEq Q x, hWrayEq P x]
      let e2 : Fin N × Fin 2 ≃ Fin Q.length := {
        toFun := fun p => ⟨2 * p.1.val + p.2.val, by rw [hLenQ]; omega⟩
        invFun := fun r => (⟨r.val / 2, by have := lt_of_lt_of_eq r.isLt hLenQ; omega⟩,
          ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩)
        left_inv := fun ⟨k, b⟩ => by
          ext <;> dsimp only <;> omega
        right_inv := fun r => by
          ext; dsimp only; omega
      }
      rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.sum_univ_two]
      have hr0 : 2 * k.val < Q.length := by rw [hLenQ]; omega
      have hr1 : 2 * k.val + 1 < Q.length := by rw [hLenQ]; omega
      have hk1 : (k.val + 1) % N < N := Nat.mod_lt _ hN_pos
      have hr2 : 2 * ((k.val + 1) % N) < Q.length := by rw [hLenQ]; omega
      have hMid := hMidSegProps (P[k.val]'k.isLt) (P[(k.val + 1) % N]'hk1) (hS.2.1 k)
      have hT0 : edgeCrossInt (Q[(e2 (k, 0)).val]'(e2 (k, 0)).isLt)
          (Q[((e2 (k, 0)).val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (e2 (k, 0)).isLt))) x =
          edgeCrossInt (P[k.val]'k.isLt) ((1 / 2 : ℝ) • (P[k.val]'k.isLt + P[(k.val + 1) % N]'hk1)) x := by
        have hv0 : (e2 (k, 0)).val = 2 * k.val := Nat.add_zero _
        rw [hGetCongr Q _ hr0 hv0, hGetEven k.val k.isLt hr0,
          hGetCongr Q _ hr1 (by rw [hv0, hModEvenSucc k.val k.isLt]), hGetOdd k.val k.isLt hr1]
      have hT1 : edgeCrossInt (Q[(e2 (k, 1)).val]'(e2 (k, 1)).isLt)
          (Q[((e2 (k, 1)).val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (e2 (k, 1)).isLt))) x =
          edgeCrossInt ((1 / 2 : ℝ) • (P[k.val]'k.isLt + P[(k.val + 1) % N]'hk1)) (P[(k.val + 1) % N]'hk1) x := by
        have hv1 : (e2 (k, 1)).val = 2 * k.val + 1 := rfl
        rw [hGetCongr Q _ hr1 hv1, hGetOdd k.val k.isLt hr1,
          hGetCongr Q _ hr2 (by rw [hv1, hModOddSucc k.val k.isLt]), hGetEven _ hk1 hr2]
      rw [hT0, hT1]
      exact hWind.2.1 _ _ _ x hMid.1

  
  have hSegHorizLR : ∀ a b y₀ : ℝ, a < b →
      segment ℝ (a, y₀) (b, y₀) = {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ p.2 = y₀} := by
    intro a b y₀ hab
    ext ⟨px, py⟩
    simp only [segment_eq_image, Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq,
      Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl, rfl⟩
      exact ⟨by nlinarith, by nlinarith, by ring⟩
    · rintro ⟨hlo, hhi, rfl⟩
      have hd_pos : 0 < b - a := by linarith
      have hd_ne : b - a ≠ 0 := ne_of_gt hd_pos
      refine ⟨(px - a) / (b - a), ⟨div_nonneg (by linarith) (le_of_lt hd_pos),
        (div_le_one hd_pos).mpr (by linarith)⟩, ?_, by ring⟩
      field_simp [hd_ne]
      ring

  have hSegHorizRL : ∀ a b y₀ : ℝ, a < b →
      segment ℝ (b, y₀) (a, y₀) = {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ p.2 = y₀} := by
    intro a b y₀ hab
    rw [segment_symm, hSegHorizLR a b y₀ hab]

  have hSegVertBT : ∀ x₀ a b : ℝ, a < b →
      segment ℝ (x₀, a) (x₀, b) = {p : ℝ × ℝ | p.1 = x₀ ∧ a ≤ p.2 ∧ p.2 ≤ b} := by
    intro x₀ a b hab
    ext ⟨px, py⟩
    simp only [segment_eq_image, Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq,
      Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl, rfl⟩
      exact ⟨by ring, by nlinarith, by nlinarith⟩
    · rintro ⟨rfl, hlo, hhi⟩
      have hd_pos : 0 < b - a := by linarith
      have hd_ne : b - a ≠ 0 := ne_of_gt hd_pos
      refine ⟨(py - a) / (b - a), ⟨div_nonneg (by linarith) (le_of_lt hd_pos),
        (div_le_one hd_pos).mpr (by linarith)⟩, by ring, ?_⟩
      field_simp [hd_ne]
      ring

  have hSegVertTB : ∀ x₀ a b : ℝ, a < b →
      segment ℝ (x₀, b) (x₀, a) = {p : ℝ × ℝ | p.1 = x₀ ∧ a ≤ p.2 ∧ p.2 ≤ b} := by
    intro x₀ a b hab
    rw [segment_symm, hSegVertBT x₀ a b hab]

  let modelSq : ℕ → ℕ → List (ℝ × ℝ) := fun M d =>
    List.ofFn (fun k : Fin d =>
      (-1 + 2 * (k.val : ℝ) / ((d - 1 : ℕ) : ℝ), (-1 : ℝ))) ++
    List.ofFn (fun k : Fin (M - d) =>
      (1 - 2 * (k.val : ℝ) / ((M - d - 1 : ℕ) : ℝ), (1 : ℝ)))

  have hModelProps : ∀ (M d : ℕ), 2 ≤ d → d + 2 ≤ M →
      (modelSq M d).length = M ∧
      IsExtremalInnerPoly2D R₀ (modelSq M d) d ∧
      polyEdgeSet2D (modelSq M d) = polyEdgeSet2D (squareLoop2D 1) := by
    intro M d hd2 hdM
    let A : ℕ := d - 1
    let B : ℕ := M - d - 1
    have hA1 : 1 ≤ A := by dsimp [A]; omega
    have hB1 : 1 ≤ B := by dsimp [B]; omega
    have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
    have hA_ne : (A : ℝ) ≠ 0 := ne_of_gt hA_pos
    have hB_ne : (B : ℝ) ≠ 0 := ne_of_gt hB_pos
    let xS : ℕ → ℝ := fun k => -1 + 2 * (k : ℝ) / (A : ℝ)
    let xN : ℕ → ℝ := fun k => 1 - 2 * (k : ℝ) / (B : ℝ)
    have hxS_0 : xS 0 = -1 := by simp [xS]
    have hxS_A : xS A = 1 := by dsimp [xS]; field_simp [hA_ne]; ring
    have hxN_0 : xN 0 = 1 := by simp [xN]
    have hxN_B : xN B = -1 := by dsimp [xN]; field_simp [hB_ne]; ring
    have hxS_lt : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → xS k₁ < xS k₂ := by
      intro k₁ k₂ hlt
      have hk_r : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hlt
      have hdiv : 2 * (k₁ : ℝ) / (A : ℝ) < 2 * (k₂ : ℝ) / (A : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hA_pos
      dsimp only [xS]; linarith
    have hxS_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → xS k₁ ≤ xS k₂ := by
      intro k₁ k₂ hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact le_of_lt (hxS_lt hlt)
      · exact le_rfl
    have hxN_lt : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → xN k₂ < xN k₁ := by
      intro k₁ k₂ hlt
      have hk_r : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hlt
      have hdiv : 2 * (k₁ : ℝ) / (B : ℝ) < 2 * (k₂ : ℝ) / (B : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hB_pos
      dsimp only [xN]; linarith
    have hxN_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → xN k₂ ≤ xN k₁ := by
      intro k₁ k₂ hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact le_of_lt (hxN_lt hlt)
      · exact le_rfl
    let Q := modelSq M d
    have hLenQ : Q.length = M := by
      dsimp only [Q, modelSq]
      rw [List.length_append, List.length_ofFn, List.length_ofFn]
      omega
    have hGetBot : ∀ (i : ℕ) (hi : i < Q.length), i < d → Q[i]'hi = (xS i, -1) := by
      intro i hi hid
      dsimp only [Q, modelSq]
      rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hid), List.getElem_ofFn]
    have hGetTop : ∀ (i : ℕ) (hi : i < Q.length), d ≤ i → Q[i]'hi = (xN (i - d), 1) := by
      intro i hi hdi
      dsimp only [Q, modelSq]
      rw [List.getElem_append_right (by rw [List.length_ofFn]; exact hdi), List.getElem_ofFn]
      simp only [List.length_ofFn]
      rfl
    have hEdgeBot : ∀ (i : ℕ) (hi : i < Q.length), i < d - 1 →
        segment ℝ (Q[i]'hi) (Q[(i + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) =
          {p : ℝ × ℝ | xS i ≤ p.1 ∧ p.1 ≤ xS (i + 1) ∧ p.2 = -1} := by
      intro i hi hid1
      have hi1_lt : i + 1 < Q.length := by rw [hLenQ]; omega
      have hmod : (i + 1) % Q.length = i + 1 := Nat.mod_eq_of_lt hi1_lt
      rw [hGetBot i hi (by omega), hGetCongr Q _ hi1_lt hmod, hGetBot (i + 1) hi1_lt (by omega)]
      exact hSegHorizLR (xS i) (xS (i + 1)) (-1) (hxS_lt (Nat.lt_succ_self i))
    have hEdgeEast : ∀ (hi : d - 1 < Q.length),
        segment ℝ (Q[d - 1]'hi) (Q[(d - 1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) =
          {p : ℝ × ℝ | p.1 = 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1} := by
      intro hi
      have hd_lt : d < Q.length := by rw [hLenQ]; omega
      have hmod : (d - 1 + 1) % Q.length = d := by
        rw [show d - 1 + 1 = d by omega]
        exact Nat.mod_eq_of_lt hd_lt
      rw [hGetBot (d - 1) hi (by omega), show xS (d - 1) = 1 from hxS_A,
        hGetCongr Q _ hd_lt hmod, hGetTop d hd_lt le_rfl, Nat.sub_self, hxN_0]
      exact hSegVertBT 1 (-1) 1 (by norm_num)
    have hEdgeTop : ∀ (i : ℕ) (hi : i < Q.length), d ≤ i → i < M - 1 →
        segment ℝ (Q[i]'hi) (Q[(i + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) =
          {p : ℝ × ℝ | xN ((i - d) + 1) ≤ p.1 ∧ p.1 ≤ xN (i - d) ∧ p.2 = 1} := by
      intro i hi hdi hiM1
      have hi1_lt : i + 1 < Q.length := by rw [hLenQ]; omega
      have hmod : (i + 1) % Q.length = i + 1 := Nat.mod_eq_of_lt hi1_lt
      rw [hGetTop i hi hdi, hGetCongr Q _ hi1_lt hmod, hGetTop (i + 1) hi1_lt (by omega),
        show i + 1 - d = (i - d) + 1 by omega]
      exact hSegHorizRL (xN ((i - d) + 1)) (xN (i - d)) 1 (hxN_lt (Nat.lt_succ_self _))
    have hEdgeWest : ∀ (hi : M - 1 < Q.length),
        segment ℝ (Q[M - 1]'hi) (Q[(M - 1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) =
          {p : ℝ × ℝ | p.1 = -1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1} := by
      intro hi
      have h0_lt : 0 < Q.length := by rw [hLenQ]; omega
      have hmod : (M - 1 + 1) % Q.length = 0 := by
        rw [hLenQ, show M - 1 + 1 = M by omega, Nat.mod_self]
      rw [hGetTop (M - 1) hi (by omega), show M - 1 - d = B by dsimp [B]; omega, hxN_B,
        hGetCongr Q _ h0_lt hmod, hGetBot 0 h0_lt (by omega), hxS_0]
      exact hSegVertTB (-1) (-1) 1 (by norm_num)
    have hSq1Eq : polyEdgeSet2D (squareLoop2D 1) =
        {p : ℝ × ℝ | (p.1 = 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1) ∨
                     (-1 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 1) ∨
                     (p.1 = -1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1) ∨
                     (-1 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = -1)} := by
      ext p
      simp only [polyEdgeSet2D, Set.mem_iUnion, Set.mem_ofPred_eq]
      have hL4 : (squareLoop2D 1).length = 4 := rfl
      constructor
      · rintro ⟨i, hp⟩
        fin_cases i
        · change p ∈ segment ℝ (1, -1) (1, 1) at hp
          rw [hSegVertBT 1 (-1) 1 (by norm_num)] at hp
          exact Or.inl hp
        · change p ∈ segment ℝ (1, 1) (-1, 1) at hp
          rw [hSegHorizRL (-1) 1 1 (by norm_num)] at hp
          exact Or.inr (Or.inl hp)
        · change p ∈ segment ℝ (-1, 1) (-1, -1) at hp
          rw [hSegVertTB (-1) (-1) 1 (by norm_num)] at hp
          exact Or.inr (Or.inr (Or.inl hp))
        · change p ∈ segment ℝ (-1, -1) (1, -1) at hp
          rw [hSegHorizLR (-1) 1 (-1) (by norm_num)] at hp
          exact Or.inr (Or.inr (Or.inr hp))
      · rintro (h0 | h1 | h2 | h3)
        · refine ⟨⟨0, by decide⟩, ?_⟩
          change p ∈ segment ℝ (1, -1) (1, 1)
          rwa [hSegVertBT 1 (-1) 1 (by norm_num)]
        · refine ⟨⟨1, by decide⟩, ?_⟩
          change p ∈ segment ℝ (1, 1) (-1, 1)
          rwa [hSegHorizRL (-1) 1 1 (by norm_num)]
        · refine ⟨⟨2, by decide⟩, ?_⟩
          change p ∈ segment ℝ (-1, 1) (-1, -1)
          rwa [hSegVertTB (-1) (-1) 1 (by norm_num)]
        · refine ⟨⟨3, by decide⟩, ?_⟩
          change p ∈ segment ℝ (-1, -1) (1, -1)
          rwa [hSegHorizLR (-1) 1 (-1) (by norm_num)]
    have hEdgesEq : polyEdgeSet2D Q = polyEdgeSet2D (squareLoop2D 1) := by
      rw [hSq1Eq]
      ext p
      simp only [polyEdgeSet2D, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hp⟩
        have hiM : i.val < M := by rw [← hLenQ]; exact i.isLt
        by_cases h1 : i.val < d - 1
        · rw [hEdgeBot i.val i.isLt h1] at hp
          have hlo : -1 ≤ xS i.val := by rw [← hxS_0]; exact hxS_le (Nat.zero_le _)
          have hhi : xS (i.val + 1) ≤ 1 := by rw [← hxS_A]; exact hxS_le (by dsimp [A]; omega)
          exact Or.inr (Or.inr (Or.inr ⟨le_trans hlo hp.1, le_trans hp.2.1 hhi, hp.2.2⟩))
        · by_cases h2 : i.val = d - 1
          · have hd1_lt : d - 1 < Q.length := h2 ▸ i.isLt
            rw [hPolyEdgeCongr Q (d - 1) hd1_lt h2, hEdgeEast hd1_lt] at hp
            exact Or.inl hp
          · by_cases h3 : i.val < M - 1
            · rw [hEdgeTop i.val i.isLt (by omega) h3] at hp
              have hlo : -1 ≤ xN ((i.val - d) + 1) := by
                rw [← hxN_B]; exact hxN_le (by dsimp [B]; omega)
              have hhi : xN (i.val - d) ≤ 1 := by
                rw [← hxN_0]; exact hxN_le (Nat.zero_le _)
              exact Or.inr (Or.inl ⟨le_trans hlo hp.1, le_trans hp.2.1 hhi, hp.2.2⟩)
            · have hi_eq : i.val = M - 1 := by omega
              have hM1_lt : M - 1 < Q.length := hi_eq ▸ i.isLt
              rw [hPolyEdgeCongr Q (M - 1) hM1_lt hi_eq, hEdgeWest hM1_lt] at hp
              exact Or.inr (Or.inr (Or.inl hp))
      · rintro (hE | hN | hW | hS_side)
        · have hd1_lt : d - 1 < Q.length := by rw [hLenQ]; omega
          refine ⟨⟨d - 1, hd1_lt⟩, ?_⟩
          dsimp only
          rwa [hEdgeEast hd1_lt]
        · rcases hN with ⟨hxlo, hxhi, hy1⟩
          rcases eq_or_lt_of_le hxlo with hx_eq | hx_gt
          · have hi_lt : M - 2 < Q.length := by rw [hLenQ]; omega
            refine ⟨⟨M - 2, hi_lt⟩, ?_⟩
            dsimp only
            rw [hEdgeTop (M - 2) hi_lt (by omega) (by omega),
              show (M - 2 - d) + 1 = B by dsimp [B]; omega, hxN_B]
            refine ⟨by linarith, ?_, hy1⟩
            have hle : xN B ≤ xN (M - 2 - d) := hxN_le (by dsimp [B]; omega)
            rw [hxN_B] at hle
            linarith
          · let u : ℝ := ((1 - p.1) / 2) * (B : ℝ)
            have hu_nn : 0 ≤ u := mul_nonneg (by linarith) (le_of_lt hB_pos)
            have hu_lt : u < (B : ℝ) := by dsimp only [u]; nlinarith
            let k : ℕ := (Int.floor u).toNat
            have hfl_nn : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu_nn
            have hk_int : (k : ℤ) = Int.floor u := Int.toNat_of_nonneg hfl_nn
            have hk_real : (k : ℝ) = (Int.floor u : ℝ) := by exact_mod_cast hk_int
            have hk_lt_B : k < B := by
              have hlt_z : Int.floor u < (B : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hu_lt)
              omega
            have hi_lt : d + k < Q.length := by rw [hLenQ]; dsimp [B] at hk_lt_B; omega
            refine ⟨⟨d + k, hi_lt⟩, ?_⟩
            dsimp only
            rw [hEdgeTop (d + k) hi_lt (by omega) (by dsimp [B] at hk_lt_B; omega),
              Nat.add_sub_cancel_left]
            have hfl_le : (k : ℝ) ≤ u := by rw [hk_real]; exact Int.floor_le u
            have hfl_gt : u ≤ (k : ℝ) + 1 := by
              rw [hk_real]; exact le_of_lt (Int.lt_floor_add_one u)
            refine ⟨?_, ?_, hy1⟩
            · dsimp only [xN, u] at hfl_gt ⊢
              rw [Nat.cast_add, Nat.cast_one]
              have hmul : 2 * (((k : ℝ) + 1) / (B : ℝ)) = 2 * ((k : ℝ) + 1) / (B : ℝ) := by ring
              have hdiv : (1 - p.1) / 2 ≤ ((k : ℝ) + 1) / (B : ℝ) :=
                (le_div_iff₀ hB_pos).mpr hfl_gt
              linarith
            · dsimp only [xN, u] at hfl_le ⊢
              have hmul : 2 * ((k : ℝ) / (B : ℝ)) = 2 * (k : ℝ) / (B : ℝ) := by ring
              have hdiv : (k : ℝ) / (B : ℝ) ≤ (1 - p.1) / 2 :=
                (div_le_iff₀ hB_pos).mpr hfl_le
              linarith
        · have hM1_lt : M - 1 < Q.length := by rw [hLenQ]; omega
          refine ⟨⟨M - 1, hM1_lt⟩, ?_⟩
          dsimp only
          rwa [hEdgeWest hM1_lt]
        · rcases hS_side with ⟨hxlo, hxhi, hy_neg1⟩
          rcases eq_or_lt_of_le hxhi with hx_eq | hx_lt
          · have hi_lt : d - 2 < Q.length := by rw [hLenQ]; omega
            refine ⟨⟨d - 2, hi_lt⟩, ?_⟩
            dsimp only
            rw [hEdgeBot (d - 2) hi_lt (by omega),
              show d - 2 + 1 = A by dsimp [A]; omega, hxS_A]
            refine ⟨?_, by linarith, hy_neg1⟩
            have hle : xS (d - 2) ≤ xS A := hxS_le (by dsimp [A]; omega)
            rw [hxS_A] at hle
            linarith
          · let u : ℝ := ((p.1 + 1) / 2) * (A : ℝ)
            have hu_nn : 0 ≤ u := mul_nonneg (by linarith) (le_of_lt hA_pos)
            have hu_lt : u < (A : ℝ) := by dsimp only [u]; nlinarith
            let m : ℕ := (Int.floor u).toNat
            have hfl_nn : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu_nn
            have hm_int : (m : ℤ) = Int.floor u := Int.toNat_of_nonneg hfl_nn
            have hm_real : (m : ℝ) = (Int.floor u : ℝ) := by exact_mod_cast hm_int
            have hm_lt_A : m < A := by
              have hlt_z : Int.floor u < (A : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hu_lt)
              omega
            have hm_lt : m < Q.length := by rw [hLenQ]; dsimp [A] at hm_lt_A; omega
            refine ⟨⟨m, hm_lt⟩, ?_⟩
            dsimp only
            rw [hEdgeBot m hm_lt (by dsimp [A] at hm_lt_A; omega)]
            have hfl_le : (m : ℝ) ≤ u := by rw [hm_real]; exact Int.floor_le u
            have hfl_gt : u ≤ (m : ℝ) + 1 := by
              rw [hm_real]; exact le_of_lt (Int.lt_floor_add_one u)
            refine ⟨?_, ?_, hy_neg1⟩
            · dsimp only [xS, u] at hfl_le ⊢
              have hmul : 2 * ((m : ℝ) / (A : ℝ)) = 2 * (m : ℝ) / (A : ℝ) := by ring
              have hdiv : (m : ℝ) / (A : ℝ) ≤ (p.1 + 1) / 2 :=
                (div_le_iff₀ hA_pos).mpr hfl_le
              linarith
            · dsimp only [xS, u] at hfl_gt ⊢
              rw [Nat.cast_add, Nat.cast_one]
              have hmul : 2 * (((m : ℝ) + 1) / (A : ℝ)) = 2 * ((m : ℝ) + 1) / (A : ℝ) := by ring
              have hdiv : (p.1 + 1) / 2 ≤ ((m : ℝ) + 1) / (A : ℝ) :=
                (le_div_iff₀ hA_pos).mpr hfl_gt
              linarith
    have hOrderDisj : ∀ (a b : ℕ) (ha : a < Q.length) (hb : b < Q.length),
        a + 2 ≤ b → ¬ (a = 0 ∧ b = M - 1) →
        Disjoint
          (segment ℝ (Q[a]'ha) (Q[(a + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ha))))
          (segment ℝ (Q[b]'hb) (Q[(b + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hb)))) := by
      intro a b ha hb hab2 hNotWrap
      have hbM : b < M := by rw [← hLenQ]; exact hb
      rw [Set.disjoint_left]
      intro p hpa hpb
      by_cases ha_bot : a < d - 1
      · rw [hEdgeBot a ha ha_bot] at hpa
        by_cases hb_bot : b < d - 1
        · rw [hEdgeBot b hb hb_bot] at hpb
          have hlt := hxS_lt (by omega : a + 1 < b)
          linarith [hpa.2.1, hpb.1]
        · by_cases hb_east : b = d - 1
          · have hd1 : d - 1 < Q.length := hb_east ▸ hb
            rw [hPolyEdgeCongr Q (d - 1) hd1 hb_east, hEdgeEast hd1] at hpb
            have hlt : xS (a + 1) < xS A := hxS_lt (by dsimp [A]; omega)
            rw [hxS_A] at hlt
            linarith [hpa.2.1, hpb.1]
          · by_cases hb_top : b < M - 1
            · rw [hEdgeTop b hb (by omega) hb_top] at hpb
              linarith [hpa.2.2, hpb.2.2]
            · have hb_west : b = M - 1 := by omega
              have hM1 : M - 1 < Q.length := hb_west ▸ hb
              rw [hPolyEdgeCongr Q (M - 1) hM1 hb_west, hEdgeWest hM1] at hpb
              have ha_pos : 0 < a := by omega
              have hgt : xS 0 < xS a := hxS_lt ha_pos
              rw [hxS_0] at hgt
              linarith [hpa.1, hpb.1]
      · by_cases ha_east : a = d - 1
        · have hd1 : d - 1 < Q.length := ha_east ▸ ha
          rw [hPolyEdgeCongr Q (d - 1) hd1 ha_east, hEdgeEast hd1] at hpa
          by_cases hb_top : b < M - 1
          · rw [hEdgeTop b hb (by omega) hb_top] at hpb
            have hlt : xN (b - d) < xN 0 := hxN_lt (by omega)
            rw [hxN_0] at hlt
            linarith [hpa.1, hpb.2.1]
          · have hb_west : b = M - 1 := by omega
            have hM1 : M - 1 < Q.length := hb_west ▸ hb
            rw [hPolyEdgeCongr Q (M - 1) hM1 hb_west, hEdgeWest hM1] at hpb
            linarith [hpa.1, hpb.1]
        · have ha_top : a < M - 1 := by omega
          rw [hEdgeTop a ha (by omega) ha_top] at hpa
          by_cases hb_top : b < M - 1
          · rw [hEdgeTop b hb (by omega) hb_top] at hpb
            have hlt : xN (b - d) < xN ((a - d) + 1) := hxN_lt (by omega)
            linarith [hpa.1, hpb.2.1]
          · have hb_west : b = M - 1 := by omega
            have hM1 : M - 1 < Q.length := hb_west ▸ hb
            rw [hPolyEdgeCongr Q (M - 1) hM1 hb_west, hEdgeWest hM1] at hpb
            have hlt : xN B < xN ((a - d) + 1) := hxN_lt (by dsimp [B]; omega)
            rw [hxN_B] at hlt
            linarith [hpa.1, hpb.1]
    have hSimpQ : IsSimplePoly2D Q := by
      refine ⟨by rw [hLenQ]; omega, ?_, ?_, ?_⟩
      · intro i
        have hiM : i.val < M := lt_of_lt_of_eq i.isLt hLenQ
        by_cases h1 : i.val < d - 1
        · have hi1 : i.val + 1 < Q.length := by omega
          rw [hGetBot i.val i.isLt (by omega),
            hGetCongr Q _ hi1 (Nat.mod_eq_of_lt hi1), hGetBot (i.val + 1) hi1 (by omega)]
          intro hEq
          exact ne_of_lt (hxS_lt (Nat.lt_succ_self i.val)) (congrArg Prod.fst hEq)
        · by_cases h2 : i.val = d - 1
          · have hd_lt : d < Q.length := by omega
            have hmod : (i.val + 1) % Q.length = d := by
              rw [h2, show d - 1 + 1 = d by omega]
              exact Nat.mod_eq_of_lt hd_lt
            rw [hGetBot i.val i.isLt (by omega), hGetCongr Q _ hd_lt hmod, hGetTop d hd_lt le_rfl]
            intro hEq
            have := congrArg Prod.snd hEq
            norm_num at this
          · by_cases h3 : i.val < M - 1
            · have hi1 : i.val + 1 < Q.length := by omega
              rw [hGetTop i.val i.isLt (by omega),
                hGetCongr Q _ hi1 (Nat.mod_eq_of_lt hi1), hGetTop (i.val + 1) hi1 (by omega)]
              intro hEq
              have hlt := hxN_lt (show i.val - d < i.val + 1 - d by omega)
              exact ne_of_gt hlt (congrArg Prod.fst hEq)
            · have hi_eq : i.val = M - 1 := by omega
              have h0_lt : 0 < Q.length := by omega
              have hmod : (i.val + 1) % Q.length = 0 := by
                rw [hi_eq, hLenQ, show M - 1 + 1 = M by omega, Nat.mod_self]
              rw [hGetTop i.val i.isLt (by omega), hGetCongr Q _ h0_lt hmod, hGetBot 0 h0_lt (by omega)]
              intro hEq
              have := congrArg Prod.snd hEq
              norm_num at this
      · intro i
        have hiM : i.val < M := lt_of_lt_of_eq i.isLt hLenQ
        intro p ⟨hp1, hp2⟩
        rw [Set.mem_singleton_iff]
        by_cases hc1 : i.val < d - 2
        · have hi1 : i.val + 1 < Q.length := by omega
          have hmod1 : (i.val + 1) % Q.length = i.val + 1 := Nat.mod_eq_of_lt hi1
          rw [hEdgeBot i.val i.isLt (by omega)] at hp1
          have hp2' : p ∈ segment ℝ (Q[i.val + 1]'hi1)
              (Q[(i.val + 1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi1))) := by
            rwa [hPolyEdgeCongr2 Q i.val (i.val + 1) i.isLt hi1 hmod1] at hp2
          rw [hEdgeBot (i.val + 1) hi1 (by omega)] at hp2'
          rw [hGetCongr Q _ hi1 hmod1, hGetBot (i.val + 1) hi1 (by omega)]
          ext
          · linarith [hp1.2.1, hp2'.1]
          · exact hp1.2.2
        · by_cases hc2 : i.val = d - 2
          · have hd1 : d - 1 < Q.length := by omega
            have hmod1 : (i.val + 1) % Q.length = d - 1 := by
              rw [hc2, show d - 2 + 1 = d - 1 by omega]
              exact Nat.mod_eq_of_lt hd1
            rw [hEdgeBot i.val i.isLt (by omega)] at hp1
            have hp2' : p ∈ segment ℝ (Q[d - 1]'hd1)
                (Q[(d - 1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hd1))) := by
              rwa [hPolyEdgeCongr2 Q i.val (d - 1) i.isLt hd1 hmod1] at hp2
            rw [hEdgeEast hd1] at hp2'
            rw [hGetCongr Q _ hd1 hmod1, hGetBot (d - 1) hd1 (by omega), show xS (d - 1) = 1 from hxS_A]
            ext
            · exact hp2'.1
            · exact hp1.2.2
          · by_cases hc3 : i.val = d - 1
            · have hd1 : d - 1 < Q.length := hc3 ▸ i.isLt
              have hd_lt : d < Q.length := by omega
              have hmod1 : (i.val + 1) % Q.length = d := by
                rw [hc3, show d - 1 + 1 = d by omega]
                exact Nat.mod_eq_of_lt hd_lt
              have hp1' : p ∈ segment ℝ (Q[d - 1]'hd1)
                  (Q[(d - 1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hd1))) := by
                rwa [hPolyEdgeCongr Q (d - 1) hd1 hc3] at hp1
              rw [hEdgeEast hd1] at hp1'
              have hp2' : p ∈ segment ℝ (Q[d]'hd_lt)
                  (Q[(d + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hd_lt))) := by
                rwa [hPolyEdgeCongr2 Q i.val d i.isLt hd_lt hmod1] at hp2
              rw [hEdgeTop d hd_lt le_rfl (by omega)] at hp2'
              rw [hGetCongr Q _ hd_lt hmod1, hGetTop d hd_lt le_rfl, Nat.sub_self, hxN_0]
              ext
              · exact hp1'.1
              · exact hp2'.2.2
            · by_cases hc4 : i.val < M - 2
              · have hi1 : i.val + 1 < Q.length := by omega
                have hmod1 : (i.val + 1) % Q.length = i.val + 1 := Nat.mod_eq_of_lt hi1
                rw [hEdgeTop i.val i.isLt (by omega) (by omega)] at hp1
                have hp2' : p ∈ segment ℝ (Q[i.val + 1]'hi1)
                    (Q[(i.val + 1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi1))) := by
                  rwa [hPolyEdgeCongr2 Q i.val (i.val + 1) i.isLt hi1 hmod1] at hp2
                rw [hEdgeTop (i.val + 1) hi1 (by omega) (by omega)] at hp2'
                rw [hGetCongr Q _ hi1 hmod1, hGetTop (i.val + 1) hi1 (by omega)]
                have hsub : i.val + 1 - d = (i.val - d) + 1 := by omega
                rw [hsub] at hp2' ⊢
                ext
                · linarith [hp1.1, hp2'.2.1]
                · exact hp1.2.2
              · by_cases hc5 : i.val = M - 2
                · have hM1 : M - 1 < Q.length := by omega
                  have hmod1 : (i.val + 1) % Q.length = M - 1 := by
                    rw [hc5, show M - 2 + 1 = M - 1 by omega]
                    exact Nat.mod_eq_of_lt hM1
                  rw [hEdgeTop i.val i.isLt (by omega) (by omega)] at hp1
                  have hp2' : p ∈ segment ℝ (Q[M - 1]'hM1)
                      (Q[(M - 1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hM1))) := by
                    rwa [hPolyEdgeCongr2 Q i.val (M - 1) i.isLt hM1 hmod1] at hp2
                  rw [hEdgeWest hM1] at hp2'
                  rw [hGetCongr Q _ hM1 hmod1, hGetTop (M - 1) hM1 (by omega),
                    show M - 1 - d = B by dsimp [B]; omega, hxN_B]
                  ext
                  · exact hp2'.1
                  · exact hp1.2.2
                · have hc6 : i.val = M - 1 := by omega
                  have hM1 : M - 1 < Q.length := hc6 ▸ i.isLt
                  have h0_lt : 0 < Q.length := by omega
                  have hmod1 : (i.val + 1) % Q.length = 0 := by
                    rw [hc6, hLenQ, show M - 1 + 1 = M by omega, Nat.mod_self]
                  have hp1' : p ∈ segment ℝ (Q[M - 1]'hM1)
                      (Q[(M - 1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hM1))) := by
                    rwa [hPolyEdgeCongr Q (M - 1) hM1 hc6] at hp1
                  rw [hEdgeWest hM1] at hp1'
                  have hp2' : p ∈ segment ℝ (Q[0]'h0_lt)
                      (Q[(0 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h0_lt))) := by
                    rwa [hPolyEdgeCongr2 Q i.val 0 i.isLt h0_lt hmod1] at hp2
                  rw [hEdgeBot 0 h0_lt (by omega)] at hp2'
                  rw [hGetCongr Q _ h0_lt hmod1, hGetBot 0 h0_lt (by omega), hxS_0]
                  ext
                  · exact hp1'.1
                  · exact hp2'.2.2
      · intro i j hne h1 h2
        rcases lt_or_gt_of_ne hne with hij | hji
        · refine hOrderDisj i.val j.val i.isLt j.isLt ?_ ?_
          · have hi1 : i.val + 1 < Q.length := Nat.lt_of_le_of_lt hij j.isLt
            rw [Nat.mod_eq_of_lt hi1] at h1
            omega
          · rintro ⟨hi0, hjM⟩
            apply h2
            rw [hjM, hi0, hLenQ, show M - 1 + 1 = M by omega, Nat.mod_self]
        · refine (hOrderDisj j.val i.val j.isLt i.isLt ?_ ?_).symm
          · have hj1 : j.val + 1 < Q.length := Nat.lt_of_le_of_lt hji i.isLt
            rw [Nat.mod_eq_of_lt hj1] at h2
            omega
          · rintro ⟨hj0, hiM⟩
            apply h1
            rw [hiM, hj0, hLenQ, show M - 1 + 1 = M by omega, Nat.mod_self]
    have hZeroNotMem : ((0 : ℝ), (0 : ℝ)) ∉ polyEdgeSet2D Q := by
      rw [hEdgesEq, hSq1Eq]
      simp only [Set.mem_ofPred_eq]
      norm_num
    have hWray0 : wRay Q (0, 0) = 1 := by
      rw [hWrayEq Q (0, 0)]
      have hd1_lt : d - 1 < Q.length := by omega
      let i_east : Fin Q.length := ⟨d - 1, hd1_lt⟩
      rw [Fintype.sum_eq_single i_east]
      · have hd_lt : d < Q.length := by omega
        have hmod : (i_east.val + 1) % Q.length = d := by
          dsimp [i_east]; rw [show d - 1 + 1 = d by omega]; exact Nat.mod_eq_of_lt hd_lt
        rw [hGetBot (d - 1) hd1_lt (by omega), show xS (d - 1) = 1 from hxS_A,
          hGetCongr Q _ hd_lt hmod, hGetTop d hd_lt le_rfl, Nat.sub_self, hxN_0]
        unfold edgeCrossInt
        norm_num
      · intro i hi_ne
        have hi_val_ne : i.val ≠ d - 1 := fun h => hi_ne (Fin.ext h)
        have hiM : i.val < M := lt_of_lt_of_eq i.isLt hLenQ
        by_cases h1 : i.val < d - 1
        · have hi1 : i.val + 1 < Q.length := by omega
          rw [hGetBot i.val i.isLt (by omega),
            hGetCongr Q _ hi1 (Nat.mod_eq_of_lt hi1), hGetBot (i.val + 1) hi1 (by omega)]
          unfold edgeCrossInt
          norm_num
        · by_cases h3 : i.val < M - 1
          · have hi1 : i.val + 1 < Q.length := by omega
            rw [hGetTop i.val i.isLt (by omega),
              hGetCongr Q _ hi1 (Nat.mod_eq_of_lt hi1), hGetTop (i.val + 1) hi1 (by omega)]
            unfold edgeCrossInt
            norm_num
          · have hi_eq : i.val = M - 1 := by omega
            have hM1 : M - 1 < Q.length := hi_eq ▸ i.isLt
            have h0_lt : 0 < Q.length := by rw [hLenQ]; omega
            have hmod : (i.val + 1) % Q.length = 0 := by
              rw [hi_eq, hLenQ, show M - 1 + 1 = M by omega, Nat.mod_self]
            rw [hGetCongr Q i.isLt hM1 hi_eq, hGetTop (M - 1) hM1 (by omega),
              show M - 1 - d = B by dsimp [B]; omega, hxN_B,
              hGetCongr Q _ h0_lt hmod, hGetBot 0 h0_lt (by omega), hxS_0]
            unfold edgeCrossInt
            norm_num
    have hMemBox : ∀ v ∈ Q, -1 ≤ v.1 ∧ v.1 ≤ 1 ∧ |v.2| = 1 := by
      intro v hv
      dsimp only [Q, modelSq] at hv
      rcases List.mem_append.mp hv with hvB | hvT
      · rcases List.mem_ofFn.mp hvB with ⟨k, rfl⟩
        have hlo : -1 ≤ xS k.val := by rw [← hxS_0]; exact hxS_le (Nat.zero_le _)
        have hhi : xS k.val ≤ 1 := by rw [← hxS_A]; exact hxS_le (by dsimp [A]; omega)
        exact ⟨hlo, hhi, by norm_num⟩
      · rcases List.mem_ofFn.mp hvT with ⟨k, rfl⟩
        have hlo : -1 ≤ xN k.val := by rw [← hxN_B]; exact hxN_le (by dsimp [B]; omega)
        have hhi : xN k.val ≤ 1 := by rw [← hxN_0]; exact hxN_le (Nat.zero_le _)
        exact ⟨hlo, hhi, by norm_num⟩
    refine ⟨hLenQ, ⟨hSimpQ, hNodupOfSimp Q hSimpQ, hd2, by rw [hLenQ]; exact hdM,
      ⟨(0, 0), hZeroNotMem, hWray0⟩, ?_, ?_⟩, hEdgesEq⟩
    · intro v hv
      obtain ⟨hlo, hhi, hy1⟩ := hMemBox v hv
      have hv1_abs : |v.1| ≤ 1 := abs_le.mpr ⟨hlo, hhi⟩
      exact ⟨by linarith, by linarith⟩
    · intro h0 hd
      rw [hGetBot 0 h0 (by omega), hxS_0, hGetTop d hd le_rfl, Nat.sub_self, hxN_0]
      refine ⟨by norm_num, ?_⟩
      intro v hv
      obtain ⟨hlo, hhi, _⟩ := hMemBox v hv
      exact ⟨hlo, hhi⟩

  
  have hCCWExists : ∃ (Q_ccw : List (ℝ × ℝ)) (x₀ : ℝ × ℝ),
      IsSimplePoly2D Q_ccw ∧
      polyEdgeSet2D Q_ccw = polyEdgeSet2D Q₀ ∧
      x₀ ∉ polyEdgeSet2D Q_ccw ∧
      wRay Q_ccw x₀ = 1 ∧
      ∀ p ∈ Q_ccw, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 := by
    obtain ⟨ε₀, tris₀, hPT₀, _⟩ := hPoly2D.1 Q₀ hSimp
    have hOffJump : ∃ x_p x_m : ℝ × ℝ,
        x_p ∉ polyEdgeSet2D Q₀ ∧ x_m ∉ polyEdgeSet2D Q₀ ∧ wRay Q₀ x_p - wRay Q₀ x_m = 1 := by
      obtain ⟨δ₀, hδ₀, hJump⟩ := hWind.2.2.2.1 Q₀ hSimp ⟨0, by have := hSimp.1; omega⟩
      exact ⟨_, _, hJump (δ₀ / 2) (by linarith) (by linarith)⟩
    obtain ⟨x_p, x_m, hxp_not, hxm_not, hJumpEq⟩ := hOffJump
    have hValP := (hPT₀.2.2.2.2.1 x_p hxp_not).2
    have hValM := (hPT₀.2.2.2.2.1 x_m hxm_not).2
    rcases hPT₀.1 with rfl | rfl
    · have hwp1 : wRay Q₀ x_p = 1 := by omega
      exact ⟨Q₀, x_p, hSimp, rfl, hxp_not, hwp1, hBound⟩
    · have hwm_neg1 : wRay Q₀ x_m = -1 := by omega
      obtain ⟨hSimpRev, hEdgesRev, hWrayRev⟩ := hRevProps Q₀ hSimp
      refine ⟨Q₀.reverse, x_m, hSimpRev, hEdgesRev, ?_, ?_, ?_⟩
      · rwa [hEdgesRev]
      · rw [hWrayRev x_m, hwm_neg1]; norm_num
      · intro p hp
        exact hBound p (List.mem_reverse.mp hp)

  obtain ⟨Q_ccw, x₀, hSimp_ccw, hEdges_ccw, hx₀_not, hw_ccw, hBound_ccw⟩ := hCCWExists
  obtain ⟨u₀, d₀, hu₀, hd₀_lo, hd₀_hi, hSpan_rot⟩ := hExtSpan Q_ccw hSimp_ccw
  let Q_rot := rotOf Q_ccw u₀
  obtain ⟨hLen_rot, hMem_rot, hSimp_rot, hEdges_rot, hw_rot⟩ :=
    hRotProps Q_ccw u₀ hSimp_ccw hu₀
  let Q₁ := midSubdiv Q_rot
  let d : ℕ := 2 * d₀
  obtain ⟨hLen₁, hEven₁, hVerts₁, hSimp₁, hEdges₁, hw₁⟩ := hSubdivProps Q_rot hSimp_rot
  have hd2 : 2 ≤ d := by dsimp [d]; omega
  have hdM : d + 2 ≤ Q₁.length := by rw [hLen₁, hLen_rot]; dsimp [d]; omega
  have hEdges₁_Q₀ : polyEdgeSet2D Q₁ = polyEdgeSet2D Q₀ :=
    hEdges₁.trans (hEdges_rot.trans hEdges_ccw)
  have hBound_rot : ∀ v ∈ Q_rot, |v.1| < R₀ / 2 ∧ |v.2| < R₀ / 2 :=
    fun v hv => hBound_ccw v (hMem_rot v hv)
  have hExt₁ : IsExtremalInnerPoly2D R₀ Q₁ d := by
    refine ⟨hSimp₁, hNodupOfSimp Q₁ hSimp₁, hd2, hdM,
      ⟨x₀, by rwa [hEdges₁_Q₀, ← hEdges_ccw], by rw [hw₁, hw_rot, hw_ccw]⟩, ?_, ?_⟩
    · intro v hv
      rcases hVerts₁ v hv with hvR | ⟨a, ha, b, hb, rfl⟩
      · exact hBound_rot v hvR
      · obtain ⟨ha1, ha2⟩ := hBound_rot a ha
        obtain ⟨hb1, hb2⟩ := hBound_rot b hb
        refine ⟨?_, ?_⟩
        · change |(1 / 2 : ℝ) * (a.1 + b.1)| < R₀ / 2
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [abs_add_le a.1 b.1]
        · change |(1 / 2 : ℝ) * (a.2 + b.2)| < R₀ / 2
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [abs_add_le a.2 b.2]
    · intro h0 hd_lt
      have h0_rot : 0 < Q_rot.length := by rw [hLen_rot]; have := hSimp_ccw.1; omega
      have hd₀_rot : d₀ < Q_rot.length := by rwa [hLen_rot]
      have hQ1_0 : Q₁[0]'h0 = Q_rot[0]'h0_rot := hEven₁ 0 h0_rot h0
      have hQ1_d : Q₁[d]'hd_lt = Q_rot[d₀]'hd₀_rot := hEven₁ d₀ hd₀_rot hd_lt
      obtain ⟨hStrict_rot, hMinMax_rot⟩ := hSpan_rot h0_rot hd₀_rot
      rw [hQ1_0, hQ1_d]
      refine ⟨hStrict_rot, ?_⟩
      intro v hv
      rcases hVerts₁ v hv with hvR | ⟨a, ha, b, hb, rfl⟩
      · exact hMinMax_rot v hvR
      · obtain ⟨ha_lo, ha_hi⟩ := hMinMax_rot a ha
        obtain ⟨hb_lo, hb_hi⟩ := hMinMax_rot b hb
        change _ ≤ (1 / 2 : ℝ) * (a.1 + b.1) ∧ (1 / 2 : ℝ) * (a.1 + b.1) ≤ _
        exact ⟨by linarith, by linarith⟩

  let Q_sq := modelSq Q₁.length d
  obtain ⟨hLen_sq, hExt_sq, hEdges_sq⟩ := hModelProps Q₁.length d hd2 hdM
  exact ⟨d, Q₁, Q_sq, hLen_sq.symm, hExt₁, hExt_sq, hEdges₁_Q₀, hEdges_sq⟩

