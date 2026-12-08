import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part15

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem parabola_homeo_vertex_isolation_and_fan_decomp : ∀ (Q : List (ℝ × ℝ))
      (tris_M uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ : ℝ × ℝ → ℝ × ℝ),
      3 ≤ Q.length →
      List.Pairwise (fun s₁ s₂ => Disjoint (triInt2D s₁) (triInt2D s₂)) tris_M →
      ParabolaHomeoData Q tris_M uTris Φ →
      (let M := Q.length;
       let C := parabolaPoly M;
       let fanTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
         (List.finRange (M - 2)).map (fun k =>
           (((0 : ℝ), (0 : ℝ)),
            (((k.val + 1 : ℕ) : ℝ), ((k.val + 1 : ℕ) : ℝ) ^ 2),
            (((k.val + 2 : ℕ) : ℝ), ((k.val + 2 : ℕ) : ℝ) ^ 2)));
       (∀ s ∈ tris_M, s.1 ∈ Q ∧ s.2.1 ∈ Q ∧ s.2.2 ∈ Q ∧ 0 < det2D (s.2.1 - s.1) (s.2.2 - s.1)) ∧
       (∀ q ∈ Q, ∀ s ∈ tris_M, q ∈ triHull2D s → q = s.1 ∨ q = s.2.1 ∨ q = s.2.2) ∧
       uTris.length = tris_M.length ∧
       List.Pairwise (fun u₁ u₂ => Disjoint (triInt2D u₁) (triInt2D u₂)) uTris ∧
       (∀ u ∈ uTris, u.1 ∈ C ∧ u.2.1 ∈ C ∧ u.2.2 ∈ C ∧ 0 < det2D (u.2.1 - u.1) (u.2.2 - u.1)) ∧
       (∀ c ∈ C, ∀ u ∈ uTris, c ∈ triHull2D u → c = u.1 ∨ c = u.2.1 ∨ c = u.2.2) ∧
       C.Nodup ∧
       fanTris.length = M - 2 ∧
       List.Pairwise (fun f₁ f₂ => Disjoint (triInt2D f₁) (triInt2D f₂)) fanTris ∧
       (∀ f ∈ fanTris, f.1 ∈ C ∧ f.2.1 ∈ C ∧ f.2.2 ∈ C ∧ 0 < det2D (f.2.1 - f.1) (f.2.2 - f.1)) ∧
       (∀ c ∈ C, ∀ f ∈ fanTris, c ∈ triHull2D f → c = f.1 ∨ c = f.2.1 ∨ c = f.2.2) ∧
       (⋃ u ∈ uTris, triHull2D u) = (⋃ f ∈ fanTris, triHull2D f)) :=
by
  intro Q tris_M uTris Φ hM3 hPair_M hParab M C fanTris
  let fOf : Fin (M - 2) → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun k =>
    (((0 : ℝ), (0 : ℝ)),
     (((k.val + 1 : ℕ) : ℝ), ((k.val + 1 : ℕ) : ℝ) ^ 2),
     (((k.val + 2 : ℕ) : ℝ), ((k.val + 2 : ℕ) : ℝ) ^ 2))
  have hFan_def : fanTris = (List.finRange (M - 2)).map fOf := rfl
  let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}
  rcases hParab with ⟨huLen, huCov, hTrisM, huDet, hBij, _hEdgeImg, hCellAff, hEdgeAff⟩
  have huCov' : (⋃ u ∈ uTris, triHull2D u) = convC := huCov

  have hTriVertsMem : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      t.1 ∈ triHull2D t ∧ t.2.1 ∈ triHull2D t ∧ t.2.2 ∈ triHull2D t := by
    intro t
    refine ⟨subset_convexHull ℝ _ (by simp),
            subset_convexHull ℝ _ (by simp),
            subset_convexHull ℝ _ (by simp)⟩

  have hDetCyc : ∀ p₀ p₁ p₂ : ℝ × ℝ,
      det2D (p₂ - p₁) (p₀ - p₁) = det2D (p₁ - p₀) (p₂ - p₀) ∧
      det2D (p₀ - p₂) (p₁ - p₂) = det2D (p₁ - p₀) (p₂ - p₀) := by
    intro p₀ p₁ p₂
    constructor <;> dsimp [det2D] <;> ring

  have hBaryPkg : ∀ p₀ p₁ p₂ : ℝ × ℝ, 0 < det2D (p₁ - p₀) (p₂ - p₀) →
      (∀ p : ℝ × ℝ,
        p ∈ triHull2D (p₀, p₁, p₂) ↔
          (let D_t := det2D (p₁ - p₀) (p₂ - p₀);
           let l1 := det2D (p - p₀) (p₂ - p₀) / D_t;
           let l2 := det2D (p₁ - p₀) (p - p₀) / D_t;
           0 ≤ 1 - l1 - l2 ∧ 0 ≤ l1 ∧ 0 ≤ l2)) ∧
      (∀ p ∈ triInt2D (p₀, p₁, p₂),
        0 < det2D (p - p₀) (p₂ - p₀) ∧ 0 < det2D (p₁ - p₀) (p - p₀)) ∧
      (∀ s : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        triHull2D (p₀, p₁, p₂) = triHull2D s → p₀ ∈ ({s.1, s.2.1, s.2.2} : Set (ℝ × ℝ))) := by
    intro p₀ p₁ p₂ hDt
    let D_t : ℝ := det2D (p₁ - p₀) (p₂ - p₀)
    have hDt_pos : 0 < D_t := hDt
    have hDt_ne : D_t ≠ 0 := ne_of_gt hDt_pos
    let l1 : ℝ × ℝ → ℝ := fun p => det2D (p - p₀) (p₂ - p₀) / D_t
    let l2 : ℝ × ℝ → ℝ := fun p => det2D (p₁ - p₀) (p - p₀) / D_t
    let l0 : ℝ × ℝ → ℝ := fun p => 1 - l1 p - l2 p
    have hRecon : ∀ p : ℝ × ℝ, l0 p • p₀ + l1 p • p₁ + l2 p • p₂ = p := by
      intro p
      ext <;> dsimp only [l0, l1, l2, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      · field_simp [hDt_ne]; dsimp [D_t, det2D]; ring
      · field_simp [hDt_ne]; dsimp [D_t, det2D]; ring
    have hAff1 : ∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
        l1 (a • x + b • y) = a * l1 x + b * l1 y := by
      intro x y a b hab
      have hsub : (a • x + b • y) - p₀ = a • (x - p₀) + b • (y - p₀) := by
        calc (a • x + b • y) - p₀ = (a • x + b • y) - (a + b) • p₀ := by rw [hab, one_smul]
          _ = a • (x - p₀) + b • (y - p₀) := by ext <;> simp <;> ring
      dsimp only [l1]
      rw [hsub]
      have hnum : det2D (a • (x - p₀) + b • (y - p₀)) (p₂ - p₀) =
          a * det2D (x - p₀) (p₂ - p₀) + b * det2D (y - p₀) (p₂ - p₀) := by
        dsimp [det2D]; ring
      rw [hnum, add_div, mul_div_assoc, mul_div_assoc]
    have hAff2 : ∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
        l2 (a • x + b • y) = a * l2 x + b * l2 y := by
      intro x y a b hab
      have hsub : (a • x + b • y) - p₀ = a • (x - p₀) + b • (y - p₀) := by
        calc (a • x + b • y) - p₀ = (a • x + b • y) - (a + b) • p₀ := by rw [hab, one_smul]
          _ = a • (x - p₀) + b • (y - p₀) := by ext <;> simp <;> ring
      dsimp only [l2]
      rw [hsub]
      have hnum : det2D (p₁ - p₀) (a • (x - p₀) + b • (y - p₀)) =
          a * det2D (p₁ - p₀) (x - p₀) + b * det2D (p₁ - p₀) (y - p₀) := by
        dsimp [det2D]; ring
      rw [hnum, add_div, mul_div_assoc, mul_div_assoc]
    have hAff0 : ∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
        l0 (a • x + b • y) = a * l0 x + b * l0 y := by
      intro x y a b hab
      dsimp only [l0]
      rw [hAff1 x y a b hab, hAff2 x y a b hab]
      linarith
    have hl_p0 : l0 p₀ = 1 ∧ l1 p₀ = 0 ∧ l2 p₀ = 0 := by
      have h1 : l1 p₀ = 0 := by
        have hz : det2D (p₀ - p₀) (p₂ - p₀) = 0 := by dsimp [det2D]; ring
        dsimp [l1]; rw [hz, zero_div]
      have h2 : l2 p₀ = 0 := by
        have hz : det2D (p₁ - p₀) (p₀ - p₀) = 0 := by dsimp [det2D]; ring
        dsimp [l2]; rw [hz, zero_div]
      exact ⟨by dsimp [l0]; linarith, h1, h2⟩
    have hl_p1 : l0 p₁ = 0 ∧ l1 p₁ = 1 ∧ l2 p₁ = 0 := by
      have h1 : l1 p₁ = 1 := div_self hDt_ne
      have h2 : l2 p₁ = 0 := by
        have hz : det2D (p₁ - p₀) (p₁ - p₀) = 0 := by dsimp [det2D]; ring
        dsimp [l2]; rw [hz, zero_div]
      exact ⟨by dsimp [l0]; linarith, h1, h2⟩
    have hl_p2 : l0 p₂ = 0 ∧ l1 p₂ = 0 ∧ l2 p₂ = 1 := by
      have h1 : l1 p₂ = 0 := by
        have hz : det2D (p₂ - p₀) (p₂ - p₀) = 0 := by dsimp [det2D]; ring
        dsimp [l1]; rw [hz, zero_div]
      have h2 : l2 p₂ = 1 := div_self hDt_ne
      exact ⟨by dsimp [l0]; linarith, h1, h2⟩
    have hHullChar : ∀ p : ℝ × ℝ, p ∈ triHull2D (p₀, p₁, p₂) ↔ (0 ≤ l0 p ∧ 0 ≤ l1 p ∧ 0 ≤ l2 p) := by
      intro p
      constructor
      · intro hp
        let B : Set (ℝ × ℝ) := {q | 0 ≤ l0 q ∧ 0 ≤ l1 q ∧ 0 ≤ l2 q}
        have hConvB : Convex ℝ B := by
          intro x hx y hy a b ha hb hab
          refine ⟨?_, ?_, ?_⟩
          · rw [hAff0 x y a b hab]; nlinarith [hx.1, hy.1]
          · rw [hAff1 x y a b hab]; nlinarith [hx.2.1, hy.2.1]
          · rw [hAff2 x y a b hab]; nlinarith [hx.2.2, hy.2.2]
        have hSubB : ({p₀, p₁, p₂} : Set (ℝ × ℝ)) ⊆ B := by
          intro q hq
          rcases hq with rfl | rfl | rfl
          · exact ⟨by linarith [hl_p0.1], by linarith [hl_p0.2.1], by linarith [hl_p0.2.2]⟩
          · exact ⟨by linarith [hl_p1.1], by linarith [hl_p1.2.1], by linarith [hl_p1.2.2]⟩
          · exact ⟨by linarith [hl_p2.1], by linarith [hl_p2.2.1], by linarith [hl_p2.2.2]⟩
        exact convexHull_min hSubB hConvB hp
      · rintro ⟨h0, h1, h2⟩
        obtain ⟨hm0, hm1, hm2⟩ := hTriVertsMem (p₀, p₁, p₂)
        have hConvT : Convex ℝ (triHull2D (p₀, p₁, p₂)) := convex_convexHull ℝ _
        by_cases hs : l1 p + l2 p = 0
        · have hl1z : l1 p = 0 := by linarith
          have hl2z : l2 p = 0 := by linarith
          have hl0o : l0 p = 1 := by dsimp [l0]; linarith
          have hp_eq : p = p₀ := by
            have hr := hRecon p
            rw [hl0o, hl1z, hl2z, one_smul, zero_smul, zero_smul, add_zero, add_zero] at hr
            exact hr.symm
          rw [hp_eq]
          exact hm0
        · have hs_pos : 0 < l1 p + l2 p := lt_of_le_of_ne (add_nonneg h1 h2) (Ne.symm hs)
          have hs_ne : l1 p + l2 p ≠ 0 := ne_of_gt hs_pos
          let s := l1 p + l2 p
          let m := (l1 p / s) • p₁ + (l2 p / s) • p₂
          have hm_in : m ∈ triHull2D (p₀, p₁, p₂) := by
            refine hConvT hm1 hm2 (div_nonneg h1 (le_of_lt hs_pos)) (div_nonneg h2 (le_of_lt hs_pos)) ?_
            rw [← add_div, div_self hs_ne]
          have hp_in : l0 p • p₀ + s • m ∈ triHull2D (p₀, p₁, p₂) := by
            refine hConvT hm0 hm_in h0 (le_of_lt hs_pos) ?_
            dsimp [l0, s]; ring
          have hp_eq : l0 p • p₀ + s • m = p := by
            calc l0 p • p₀ + s • m
                = l0 p • p₀ + ((s * (l1 p / s)) • p₁ + (s * (l2 p / s)) • p₂) := by
                    dsimp [m]; rw [smul_add, smul_smul, smul_smul]
              _ = l0 p • p₀ + l1 p • p₁ + l2 p • p₂ := by
                    rw [mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne, add_assoc]
              _ = p := hRecon p
          rwa [hp_eq] at hp_in
    refine ⟨hHullChar, ?_, ?_⟩
    · intro p ⟨hp_hull, hp_not_ed⟩
      obtain ⟨h0, h1, h2⟩ := (hHullChar p).mp hp_hull
      have hl1_pos : 0 < l1 p := by
        rcases lt_or_eq_of_le h1 with hpos | heq
        · exact hpos
        · exfalso
          apply hp_not_ed
          right
          refine ⟨l2 p, l0 p, h2, h0, by dsimp [l0]; linarith [heq], ?_⟩
          calc l2 p • p₂ + l0 p • p₀
              = l0 p • p₀ + (0 : ℝ) • p₁ + l2 p • p₂ := by simp [add_comm]
            _ = l0 p • p₀ + l1 p • p₁ + l2 p • p₂ := by rw [← heq]
            _ = p := hRecon p
      have hl2_pos : 0 < l2 p := by
        rcases lt_or_eq_of_le h2 with hpos | heq
        · exact hpos
        · exfalso
          apply hp_not_ed
          left; left
          refine ⟨l0 p, l1 p, h0, h1, by dsimp [l0]; linarith [heq], ?_⟩
          calc l0 p • p₀ + l1 p • p₁
              = l0 p • p₀ + l1 p • p₁ + (0 : ℝ) • p₂ := by simp
            _ = l0 p • p₀ + l1 p • p₁ + l2 p • p₂ := by rw [← heq]
            _ = p := hRecon p
      have hd1 : 0 < det2D (p - p₀) (p₂ - p₀) := by
        have hm := mul_pos hl1_pos hDt_pos
        dsimp only [l1] at hm
        rwa [div_mul_cancel₀ _ hDt_ne] at hm
      have hd2 : 0 < det2D (p₁ - p₀) (p - p₀) := by
        have hm := mul_pos hl2_pos hDt_pos
        dsimp only [l2] at hm
        rwa [div_mul_cancel₀ _ hDt_ne] at hm
      exact ⟨hd1, hd2⟩
    · intro s hEqHull
      by_contra hnot
      have hlt1 : ∀ q ∈ ({s.1, s.2.1, s.2.2} : Set (ℝ × ℝ)), l0 q < 1 := by
        intro q hq
        have hq_in : q ∈ triHull2D (p₀, p₁, p₂) := by
          rw [hEqHull]
          exact subset_convexHull ℝ _ hq
        obtain ⟨hq0, hq1, hq2⟩ := (hHullChar q).mp hq_in
        have hle1 : l0 q ≤ 1 := by dsimp [l0]; linarith
        refine lt_of_le_of_ne hle1 ?_
        intro heq1
        have hq1z : l1 q = 0 := by dsimp [l0] at heq1; linarith
        have hq2z : l2 q = 0 := by dsimp [l0] at heq1; linarith
        have hq_eq : q = p₀ := by
          have hr := hRecon q
          rw [heq1, hq1z, hq2z, one_smul, zero_smul, zero_smul, add_zero, add_zero] at hr
          exact hr.symm
        rw [hq_eq] at hq
        exact hnot hq
      let μ : ℝ := max (l0 s.1) (max (l0 s.2.1) (l0 s.2.2))
      have hμ_lt : μ < 1 :=
        max_lt (hlt1 s.1 (by simp)) (max_lt (hlt1 s.2.1 (by simp)) (hlt1 s.2.2 (by simp)))
      let Hμ : Set (ℝ × ℝ) := {q | l0 q ≤ μ}
      have hConvH : Convex ℝ Hμ := by
        intro x hx y hy a b ha hb hab
        change l0 (a • x + b • y) ≤ μ
        rw [hAff0 x y a b hab]
        have hx' : l0 x ≤ μ := hx
        have hy' : l0 y ≤ μ := hy
        nlinarith
      have hSubH : ({s.1, s.2.1, s.2.2} : Set (ℝ × ℝ)) ⊆ Hμ := by
        intro q hq
        change l0 q ≤ μ
        rcases hq with rfl | rfl | rfl
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      have hp0_in_s : p₀ ∈ triHull2D s := by
        rw [← hEqHull]
        exact (hTriVertsMem (p₀, p₁, p₂)).1
      have hp0_le : l0 p₀ ≤ μ := convexHull_min hSubH hConvH hp0_in_s
      linarith [hl_p0.1]

  have hTriHullCyc : ∀ p₀ p₁ p₂ : ℝ × ℝ,
      triHull2D (p₁, p₂, p₀) = triHull2D (p₀, p₁, p₂) ∧
      triHull2D (p₂, p₀, p₁) = triHull2D (p₀, p₁, p₂) := by
    intro p₀ p₁ p₂
    constructor <;> simp only [triHull2D] <;> congr 1 <;> (ext x; simp; tauto)

  have hHullSubVerts : ∀ t s : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      triHull2D t = triHull2D s →
      ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆ {s.1, s.2.1, s.2.2} := by
    intro t s hDt hEq x hx
    have hm0 := (hBaryPkg t.1 t.2.1 t.2.2 hDt).2.2 s hEq
    have hDt1 : 0 < det2D (t.2.2 - t.2.1) (t.1 - t.2.1) := by
      rw [(hDetCyc t.1 t.2.1 t.2.2).1]; exact hDt
    have hEq1 : triHull2D (t.2.1, t.2.2, t.1) = triHull2D s := by
      rw [(hTriHullCyc t.1 t.2.1 t.2.2).1]; exact hEq
    have hm1 := (hBaryPkg t.2.1 t.2.2 t.1 hDt1).2.2 s hEq1
    have hDt2 : 0 < det2D (t.1 - t.2.2) (t.2.1 - t.2.2) := by
      rw [(hDetCyc t.1 t.2.1 t.2.2).2]; exact hDt
    have hEq2 : triHull2D (t.2.2, t.1, t.2.1) = triHull2D s := by
      rw [(hTriHullCyc t.1 t.2.1 t.2.2).2]; exact hEq
    have hm2 := (hBaryPkg t.2.2 t.1 t.2.1 hDt2).2.2 s hEq2
    rcases hx with rfl | rfl | rfl <;> assumption

  have hHullEqVerts : ∀ t s : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      0 < det2D (s.2.1 - s.1) (s.2.2 - s.1) →
      triHull2D t = triHull2D s →
      ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) = {s.1, s.2.1, s.2.2} := by
    intro t s hDt hDs hEq
    exact Set.Subset.antisymm (hHullSubVerts t s hDt hEq) (hHullSubVerts s t hDs hEq.symm)

  have hC_nodup : C.Nodup := by
    change (List.ofFn (fun m : Fin M => ((m.val : ℝ), (m.val : ℝ) ^ 2))).Nodup
    rw [List.nodup_ofFn]
    intro m₁ m₂ hEq
    have h1 : (m₁.val : ℝ) = (m₂.val : ℝ) := congrArg Prod.fst hEq
    exact Fin.ext (Nat.cast_inj.mp h1)

  have hParabIso : ∀ c ∈ C, ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      T.1 ∈ C → T.2.1 ∈ C → T.2.2 ∈ C → c ∈ triHull2D T →
      c = T.1 ∨ c = T.2.1 ∨ c = T.2.2 := by
    intro c hc T hT1 hT2 hT3 hc_hull
    obtain ⟨m, rfl⟩ : ∃ m : Fin M, ((m.val : ℝ), (m.val : ℝ) ^ 2) = c :=
      List.mem_ofFn.mp hc
    by_contra hnot
    have hnot1 : ((m.val : ℝ), (m.val : ℝ) ^ 2) ≠ T.1 := fun h => hnot (Or.inl h)
    have hnot2 : ((m.val : ℝ), (m.val : ℝ) ^ 2) ≠ T.2.1 := fun h => hnot (Or.inr (Or.inl h))
    have hnot3 : ((m.val : ℝ), (m.val : ℝ) ^ 2) ≠ T.2.2 := fun h => hnot (Or.inr (Or.inr h))
    let gm : ℝ × ℝ → ℝ := fun p => p.2 - 2 * (m.val : ℝ) * p.1 + (m.val : ℝ) ^ 2
    let H1 : Set (ℝ × ℝ) := {p | 1 ≤ gm p}
    have hConvH1 : Convex ℝ H1 := by
      intro x hx y hy a b ha hb hab
      change 1 ≤ gm (a • x + b • y)
      have hx' : 1 ≤ gm x := hx
      have hy' : 1 ≤ gm y := hy
      dsimp only [gm, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx' hy' ⊢
      nlinarith
    have hGap : ∀ p ∈ C, p ≠ ((m.val : ℝ), (m.val : ℝ) ^ 2) → p ∈ H1 := by
      intro p hp hp_ne
      obtain ⟨r, rfl⟩ : ∃ r : Fin M, ((r.val : ℝ), (r.val : ℝ) ^ 2) = p :=
        List.mem_ofFn.mp hp
      have hr_ne : r.val ≠ m.val := by
        intro hEq; apply hp_ne; rw [hEq]
      change 1 ≤ gm ((r.val : ℝ), (r.val : ℝ) ^ 2)
      dsimp only [gm]
      have hsplit : r.val + 1 ≤ m.val ∨ m.val + 1 ≤ r.val := by omega
      rcases hsplit with hle | hge
      · have hleR : (r.val : ℝ) + 1 ≤ (m.val : ℝ) := by exact_mod_cast hle
        nlinarith
      · have hgeR : (m.val : ℝ) + 1 ≤ (r.val : ℝ) := by exact_mod_cast hge
        nlinarith
    have hSubH1 : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆ H1 := by
      intro p hp
      rcases hp with rfl | rfl | rfl
      · exact hGap T.1 hT1 hnot1.symm
      · exact hGap T.2.1 hT2 hnot2.symm
      · exact hGap T.2.2 hT3 hnot3.symm
    have hge1 : 1 ≤ gm ((m.val : ℝ), (m.val : ℝ) ^ 2) :=
      convexHull_min hSubH1 hConvH1 hc_hull
    have hzero : gm ((m.val : ℝ), (m.val : ℝ) ^ 2) = 0 := by dsimp [gm]; ring
    linarith

  have hPhiVert : ∀ i : Fin M, Φ ((i.val : ℝ), (i.val : ℝ) ^ 2) = Q[i.val]'i.isLt := by
    intro i
    have h0 := hEdgeAff i 0 ⟨le_rfl, zero_le_one⟩
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using h0

  have hQ_pre : ∀ q ∈ Q, ∃ c ∈ C, c ∈ convC ∧ Φ c = q := by
    intro q hq
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hq
    let i : Fin M := ⟨idx, hidx⟩
    let ci : ℝ × ℝ := ((i.val : ℝ), (i.val : ℝ) ^ 2)
    have hci_C : ci ∈ C := List.mem_ofFn.mpr ⟨i, rfl⟩
    exact ⟨ci, hci_C, subset_convexHull ℝ _ hci_C, hPhiVert i⟩

  have hCellProps : ∀ (k : Fin tris_M.length) (hk : k.val < uTris.length),
      let u := uTris[k.val]'hk
      let s := tris_M[k.val]'k.isLt
      (({Φ u.1, Φ u.2.1, Φ u.2.2} : Set (ℝ × ℝ)) = {s.1, s.2.1, s.2.2}) ∧
      (u.1 ∈ C ∧ u.2.1 ∈ C ∧ u.2.2 ∈ C) ∧
      (∀ p ∈ triInt2D u, Φ p ∈ triInt2D s) := by
    intro k hk
    dsimp only
    let u := uTris[k.val]'hk
    let s := tris_M[k.val]'k.isLt
    have hu_mem : u ∈ uTris := List.getElem_mem hk
    have hs_mem : s ∈ tris_M := List.getElem_mem k.isLt
    have hu_sub_conv : triHull2D u ⊆ convC := by
      intro p hp
      rw [← huCov']
      exact Set.mem_biUnion hu_mem hp
    obtain ⟨hImg_k, m00, m01, m10, m11, b0, b1, hDetA, hEqA⟩ := hCellAff k hk
    let Lk : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := {
      toFun := fun p => (m00 * p.1 + m01 * p.2, m10 * p.1 + m11 * p.2)
      map_add' := fun x y => by ext <;> dsimp <;> ring
      map_smul' := fun r x => by ext <;> dsimp <;> ring
    }
    let Ak : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := {
      toFun := fun p => (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)
      linear := Lk
      map_vadd' := fun p v => by
        ext <;> simp only [Lk, vadd_eq_add, Prod.fst_add, Prod.snd_add, LinearMap.coe_mk, AddHom.coe_mk] <;> ring
    }
    have hAk_eval : ∀ p : ℝ × ℝ, Ak p = (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1) :=
      fun _ => rfl
    have hEqOn_k : Set.EqOn Φ Ak (triHull2D u) := fun p hp => hEqA p hp
    let ΔA : ℝ := m00 * m11 - m01 * m10
    have hΔA_ne : ΔA ≠ 0 := ne_of_gt hDetA
    let Ainv : ℝ × ℝ → ℝ × ℝ := fun y =>
      ((m11 * (y.1 - b0) - m01 * (y.2 - b1)) / ΔA,
       (-m10 * (y.1 - b0) + m00 * (y.2 - b1)) / ΔA)
    have hLeftInvA : Function.LeftInverse Ainv Ak := by
      intro p
      ext
      · dsimp only [Ainv]; rw [hAk_eval]; field_simp [hΔA_ne]; dsimp [ΔA]; ring
      · dsimp only [Ainv]; rw [hAk_eval]; field_simp [hΔA_ne]; dsimp [ΔA]; ring
    have hInjA : Function.Injective Ak := hLeftInvA.injective
    have hDetAu : 0 < det2D (Ak u.2.1 - Ak u.1) (Ak u.2.2 - Ak u.1) := by
      have hId : det2D (Ak u.2.1 - Ak u.1) (Ak u.2.2 - Ak u.1) =
          (m00 * m11 - m01 * m10) * det2D (u.2.1 - u.1) (u.2.2 - u.1) := by
        rw [hAk_eval, hAk_eval, hAk_eval]; dsimp [det2D]; ring
      rw [hId]
      exact mul_pos hDetA (huDet u hu_mem)
    have hAkHull : triHull2D (Ak u.1, Ak u.2.1, Ak u.2.2) = triHull2D s := by
      calc triHull2D (Ak u.1, Ak u.2.1, Ak u.2.2)
          = convexHull ℝ (Ak '' ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ))) := by
              simp only [triHull2D, Set.image_insert_eq, Set.image_singleton]
        _ = Ak '' triHull2D u := (AffineMap.image_convexHull Ak _).symm
        _ = Φ '' triHull2D u := (hEqOn_k.image_eq).symm
        _ = triHull2D s := hImg_k
    have hAVertsEq : ({Ak u.1, Ak u.2.1, Ak u.2.2} : Set (ℝ × ℝ)) = {s.1, s.2.1, s.2.2} :=
      hHullEqVerts (Ak u.1, Ak u.2.1, Ak u.2.2) s hDetAu (hTrisM s hs_mem).2.2.2 hAkHull
    obtain ⟨hu1_in, hu2_in, hu3_in⟩ := hTriVertsMem u
    have hPhi_u1 : Φ u.1 = Ak u.1 := hEqOn_k hu1_in
    have hPhi_u2 : Φ u.2.1 = Ak u.2.1 := hEqOn_k hu2_in
    have hPhi_u3 : Φ u.2.2 = Ak u.2.2 := hEqOn_k hu3_in
    have hPhiVertsEq : ({Φ u.1, Φ u.2.1, Φ u.2.2} : Set (ℝ × ℝ)) = {s.1, s.2.1, s.2.2} := by
      rw [hPhi_u1, hPhi_u2, hPhi_u3]; exact hAVertsEq
    have hVertInC : ∀ v : ℝ × ℝ, v ∈ triHull2D u → Φ v ∈ ({s.1, s.2.1, s.2.2} : Set (ℝ × ℝ)) → v ∈ C := by
      intro v hv_hull hPhiv_mem
      have hPhiv_Q : Φ v ∈ Q := by
        obtain ⟨hs1, hs2, hs3, _⟩ := hTrisM s hs_mem
        rcases hPhiv_mem with hEq | hEq | hEq <;> rw [hEq] <;> assumption
      obtain ⟨ci, hci_C, hci_conv, hPhi_ci⟩ := hQ_pre (Φ v) hPhiv_Q
      have hv_eq : v = ci := hBij.injOn (hu_sub_conv hv_hull) hci_conv (hPhi_ci.symm)
      rwa [hv_eq]
    have huC : u.1 ∈ C ∧ u.2.1 ∈ C ∧ u.2.2 ∈ C := by
      refine ⟨hVertInC u.1 hu1_in ?_, hVertInC u.2.1 hu2_in ?_, hVertInC u.2.2 hu3_in ?_⟩
      · rw [← hPhiVertsEq]; simp
      · rw [← hPhiVertsEq]; simp
      · rw [← hPhiVertsEq]; simp
    have hSegSubEdges : ∀ va ∈ ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)),
        ∀ vb ∈ ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)),
        segment ℝ va vb ⊆ triEdges2D u := by
      intro va hva vb hvb x hx
      dsimp only [triEdges2D]
      rcases hva with rfl | rfl | rfl <;> rcases hvb with rfl | rfl | rfl
      · rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
        have hx_eq : a • u.1 + b • u.1 = u.1 := by rw [← add_smul, hab, one_smul]
        rw [hx_eq]; exact Or.inl (Or.inl (left_mem_segment ℝ u.1 u.2.1))
      · exact Or.inl (Or.inl hx)
      · rw [segment_symm ℝ u.1 u.2.2] at hx; exact Or.inr hx
      · rw [segment_symm ℝ u.2.1 u.1] at hx; exact Or.inl (Or.inl hx)
      · rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
        have hx_eq : a • u.2.1 + b • u.2.1 = u.2.1 := by rw [← add_smul, hab, one_smul]
        rw [hx_eq]; exact Or.inl (Or.inr (left_mem_segment ℝ u.2.1 u.2.2))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
      · rw [segment_symm ℝ u.2.2 u.2.1] at hx; exact Or.inl (Or.inr hx)
      · rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
        have hx_eq : a • u.2.2 + b • u.2.2 = u.2.2 := by rw [← add_smul, hab, one_smul]
        rw [hx_eq]; exact Or.inr (left_mem_segment ℝ u.2.2 u.1)
    have hIntMap : ∀ p ∈ triInt2D u, Φ p ∈ triInt2D s := by
      rintro p ⟨hp_hull, hp_not_ed⟩
      refine ⟨?_, ?_⟩
      · rw [← hImg_k]; exact Set.mem_image_of_mem Φ hp_hull
      · intro hp_ed
        have hPhip : Φ p = Ak p := hEqOn_k hp_hull
        rw [hPhip] at hp_ed
        have hExSeg : ∃ qa ∈ ({s.1, s.2.1, s.2.2} : Set (ℝ × ℝ)),
            ∃ qb ∈ ({s.1, s.2.1, s.2.2} : Set (ℝ × ℝ)), Ak p ∈ segment ℝ qa qb := by
          rcases hp_ed with (h12 | h23) | h31
          · exact ⟨s.1, by simp, s.2.1, by simp, h12⟩
          · exact ⟨s.2.1, by simp, s.2.2, by simp, h23⟩
          · exact ⟨s.2.2, by simp, s.1, by simp, h31⟩
        obtain ⟨qa, hqa, qb, hqb, hAkp_seg⟩ := hExSeg
        rw [← hAVertsEq] at hqa hqb
        have hva_ex : ∃ va ∈ ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)), Ak va = qa := by
          rcases hqa with rfl | rfl | rfl
          · exact ⟨u.1, by simp, rfl⟩
          · exact ⟨u.2.1, by simp, rfl⟩
          · exact ⟨u.2.2, by simp, rfl⟩
        have hvb_ex : ∃ vb ∈ ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)), Ak vb = qb := by
          rcases hqb with rfl | rfl | rfl
          · exact ⟨u.1, by simp, rfl⟩
          · exact ⟨u.2.1, by simp, rfl⟩
          · exact ⟨u.2.2, by simp, rfl⟩
        obtain ⟨va, hva, rfl⟩ := hva_ex
        obtain ⟨vb, hvb, rfl⟩ := hvb_ex
        rcases hAkp_seg with ⟨θ₀, θ₁, hθ₀, hθ₁, hθ01, hcomb⟩
        have hAk_comb : Ak (θ₀ • va + θ₁ • vb) = θ₀ • Ak va + θ₁ • Ak vb := by
          have h1 : θ₀ = 1 - θ₁ := by linarith
          rw [hAk_eval, hAk_eval, hAk_eval, h1]
          ext <;> dsimp <;> ring
        have hp_eq : p = θ₀ • va + θ₁ • vb := hInjA (by rw [hAk_comb, hcomb])
        have hp_seg : p ∈ segment ℝ va vb := ⟨θ₀, θ₁, hθ₀, hθ₁, hθ01, hp_eq.symm⟩
        exact hp_not_ed (hSegSubEdges va hva vb hvb hp_seg)
    exact ⟨hPhiVertsEq, huC, hIntMap⟩

  have hConj5 : ∀ u ∈ uTris, u.1 ∈ C ∧ u.2.1 ∈ C ∧ u.2.2 ∈ C ∧ 0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) := by
    intro u hu
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
    have hidx_M : idx < tris_M.length := by omega
    obtain ⟨_, ⟨h1, h2, h3⟩, _⟩ := hCellProps ⟨idx, hidx_M⟩ hidx
    exact ⟨h1, h2, h3, huDet uTris[idx] hu⟩

  have hConj6 : ∀ c ∈ C, ∀ u ∈ uTris, c ∈ triHull2D u → c = u.1 ∨ c = u.2.1 ∨ c = u.2.2 := by
    intro c hc u hu hc_hull
    obtain ⟨h1, h2, h3, _⟩ := hConj5 u hu
    exact hParabIso c hc u h1 h2 h3 hc_hull

  have hConj4 : List.Pairwise (fun u₁ u₂ => Disjoint (triInt2D u₁) (triInt2D u₂)) uTris := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi_M : i < tris_M.length := by omega
    have hj_M : j < tris_M.length := by omega
    have hDisj_M : Disjoint (triInt2D tris_M[i]) (triInt2D tris_M[j]) :=
      List.pairwise_iff_getElem.mp hPair_M i j hi_M hj_M hij
    rw [Set.disjoint_left] at hDisj_M ⊢
    intro p hpi hpj
    have hPhi_i := (hCellProps ⟨i, hi_M⟩ hi).2.2 p hpi
    have hPhi_j := (hCellProps ⟨j, hj_M⟩ hj).2.2 p hpj
    exact hDisj_M hPhi_i hPhi_j

  have hConj2 : ∀ q ∈ Q, ∀ s ∈ tris_M, q ∈ triHull2D s → q = s.1 ∨ q = s.2.1 ∨ q = s.2.2 := by
    intro q hq s hs hq_hull
    obtain ⟨ci, hci_C, hci_conv, hPhi_ci⟩ := hQ_pre q hq
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hs
    have hidx_u : idx < uTris.length := by omega
    obtain ⟨hPhiVertsEq, _, _⟩ := hCellProps ⟨idx, hidx⟩ hidx_u
    obtain ⟨hImg_k, _⟩ := hCellAff ⟨idx, hidx⟩ hidx_u
    rw [← hImg_k] at hq_hull
    rcases hq_hull with ⟨p, hp_u, hp_eq⟩
    have hp_conv : p ∈ convC := by
      rw [← huCov']
      exact Set.mem_biUnion (List.getElem_mem hidx_u) hp_u
    have hp_ci : p = ci := hBij.injOn hp_conv hci_conv (hp_eq.trans hPhi_ci.symm)
    rw [hp_ci] at hp_u
    have hci_or := hConj6 ci hci_C uTris[idx] (List.getElem_mem hidx_u) hp_u
    have hq_mem : q ∈ ({tris_M[idx].1, tris_M[idx].2.1, tris_M[idx].2.2} : Set (ℝ × ℝ)) := by
      rw [← hPhiVertsEq, ← hPhi_ci]
      rcases hci_or with hEq | hEq | hEq <;> rw [hEq] <;> simp
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hq_mem

  have hConj8 : fanTris.length = M - 2 := by
    rw [hFan_def, List.length_map, List.length_finRange]

  have hFOfProps : ∀ k : Fin (M - 2),
      (fOf k).1 ∈ C ∧ (fOf k).2.1 ∈ C ∧ (fOf k).2.2 ∈ C ∧
      det2D ((fOf k).2.1 - (fOf k).1) ((fOf k).2.2 - (fOf k).1) =
        ((k.val + 1 : ℕ) : ℝ) * ((k.val + 2 : ℕ) : ℝ) ∧
      0 < det2D ((fOf k).2.1 - (fOf k).1) ((fOf k).2.2 - (fOf k).1) := by
    intro k
    have hk_lt : k.val < M - 2 := k.isLt
    have h0_lt : 0 < M := by omega
    have hk1_lt : k.val + 1 < M := by omega
    have hk2_lt : k.val + 2 < M := by omega
    have hm0 : (fOf k).1 ∈ C := by
      change ((0 : ℝ), (0 : ℝ)) ∈ List.ofFn (fun m : Fin M => ((m.val : ℝ), (m.val : ℝ) ^ 2))
      exact List.mem_ofFn.mpr ⟨⟨0, h0_lt⟩, by norm_num⟩
    have hm1 : (fOf k).2.1 ∈ C :=
      List.mem_ofFn.mpr ⟨⟨k.val + 1, hk1_lt⟩, rfl⟩
    have hm2 : (fOf k).2.2 ∈ C :=
      List.mem_ofFn.mpr ⟨⟨k.val + 2, hk2_lt⟩, rfl⟩
    have hDetEq : det2D ((fOf k).2.1 - (fOf k).1) ((fOf k).2.2 - (fOf k).1) =
        ((k.val + 1 : ℕ) : ℝ) * ((k.val + 2 : ℕ) : ℝ) := by
      dsimp [fOf, det2D]
      push_cast
      ring
    have ha_pos : (0 : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by positivity
    have hb_pos : (0 : ℝ) < ((k.val + 2 : ℕ) : ℝ) := by positivity
    exact ⟨hm0, hm1, hm2, hDetEq, by rw [hDetEq]; exact mul_pos ha_pos hb_pos⟩

  have hConj10 : ∀ f ∈ fanTris, f.1 ∈ C ∧ f.2.1 ∈ C ∧ f.2.2 ∈ C ∧ 0 < det2D (f.2.1 - f.1) (f.2.2 - f.1) := by
    intro f hf
    rw [hFan_def] at hf
    rcases List.mem_map.mp hf with ⟨k, _, rfl⟩
    obtain ⟨h1, h2, h3, _, hdet⟩ := hFOfProps k
    exact ⟨h1, h2, h3, hdet⟩

  have hConj11 : ∀ c ∈ C, ∀ f ∈ fanTris, c ∈ triHull2D f → c = f.1 ∨ c = f.2.1 ∨ c = f.2.2 := by
    intro c hc f hf hc_hull
    obtain ⟨h1, h2, h3, _⟩ := hConj10 f hf
    exact hParabIso c hc f h1 h2 h3 hc_hull

  have hFanBand : ∀ (k : Fin (M - 2)) (q : ℝ × ℝ),
      q ∈ triInt2D (fOf k) →
      0 < q.1 ∧
      ((k.val + 1 : ℕ) : ℝ) * q.1 < q.2 ∧
      q.2 < ((k.val + 2 : ℕ) : ℝ) * q.1 := by
    intro k q hq
    obtain ⟨_, _, _, _, hDt_k⟩ := hFOfProps k
    obtain ⟨hd1, hd2⟩ := (hBaryPkg (fOf k).1 (fOf k).2.1 (fOf k).2.2 hDt_k).2.1 q hq
    let a : ℝ := ((k.val + 1 : ℕ) : ℝ)
    have ha1 : (1 : ℝ) ≤ a := by
      dsimp [a]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k.val)
    have hb_eq : ((k.val + 2 : ℕ) : ℝ) = a + 1 := by dsimp [a]; push_cast; ring
    have hd1' : 0 < (a + 1) * ((a + 1) * q.1 - q.2) := by
      have hEq : det2D (q - (fOf k).1) ((fOf k).2.2 - (fOf k).1) =
          (a + 1) * ((a + 1) * q.1 - q.2) := by
        dsimp [fOf, det2D]; rw [hb_eq]; ring
      rwa [hEq] at hd1
    have hd2' : 0 < a * (q.2 - a * q.1) := by
      have hEq : det2D ((fOf k).2.1 - (fOf k).1) (q - (fOf k).1) =
          a * (q.2 - a * q.1) := by
        dsimp [fOf, det2D, a]; ring
      rwa [hEq] at hd2
    have hhi : q.2 < (a + 1) * q.1 := by nlinarith
    have hlo : a * q.1 < q.2 := by nlinarith
    have hq1_pos : 0 < q.1 := by nlinarith
    rw [hb_eq]
    exact ⟨hq1_pos, hlo, hhi⟩

  have hFanDisjLt : ∀ k₁ k₂ : Fin (M - 2), k₁.val < k₂.val →
      Disjoint (triInt2D (fOf k₁)) (triInt2D (fOf k₂)) := by
    intro k₁ k₂ hlt
    rw [Set.disjoint_left]
    intro q hq1 hq2
    obtain ⟨hq_pos, _, hhi1⟩ := hFanBand k₁ q hq1
    obtain ⟨_, hlo2, _⟩ := hFanBand k₂ q hq2
    have hle_nat : k₁.val + 2 ≤ k₂.val + 1 := by omega
    have hle_R : ((k₁.val + 2 : ℕ) : ℝ) ≤ ((k₂.val + 1 : ℕ) : ℝ) := by exact_mod_cast hle_nat
    nlinarith

  have hConj9 : List.Pairwise (fun f₁ f₂ => Disjoint (triInt2D f₁) (triInt2D f₂)) fanTris := by
    rw [hFan_def, List.pairwise_map]
    refine (List.nodup_finRange (M - 2)).pairwise_of_forall_ne ?_
    intro k₁ _ k₂ _ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hFanDisjLt k₁ k₂ hlt
    · exact (hFanDisjLt k₂ k₁ hgt).symm

  have hConj12 : (⋃ u ∈ uTris, triHull2D u) = (⋃ f ∈ fanTris, triHull2D f) := by
    rw [huCov']
    refine Set.Subset.antisymm ?_ ?_
    · let S_parab : Set (ℝ × ℝ) :=
        {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ ((M - 1 : ℕ) : ℝ) * p.1 ∧
          ∀ n : ℕ,
            (2 * ((n + 1 : ℕ) : ℝ) + 1) * p.1 - p.2 ≤
              ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)}
      have hConvS : Convex ℝ S_parab := by
        intro x hx y hy α β hα hβ hαβ
        rcases hx with ⟨hx0, hx1, hx2, hx3⟩
        rcases hy with ⟨hy0, hy1, hy2, hy3⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp; nlinarith
        · dsimp; nlinarith
        · dsimp; nlinarith
        · intro n
          have hxn := hx3 n
          have hyn := hy3 n
          let R_n := ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)
          change (2 * ((n + 1 : ℕ) : ℝ) + 1) * (α * x.1 + β * y.1) - (α * x.2 + β * y.2) ≤ R_n
          have hR : α * R_n + β * R_n = R_n := by rw [← add_mul, hαβ, one_mul]
          nlinarith
      have hSubS : {p | p ∈ C} ⊆ S_parab := by
        intro p hp
        obtain ⟨m, rfl⟩ : ∃ m : Fin M, ((m.val : ℝ), (m.val : ℝ) ^ 2) = p :=
          List.mem_ofFn.mp hp
        have hm_lt : m.val < M := m.isLt
        refine ⟨Nat.cast_nonneg m.val, ?_, ?_, ?_⟩
        · dsimp only
          by_cases hm0 : m.val = 0
          · simp [hm0]
          · have hm1 : 1 ≤ m.val := by omega
            have hm1R : (1 : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast hm1
            nlinarith
        · dsimp only
          have hm_le : m.val ≤ M - 1 := by omega
          have hm_leR : (m.val : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast hm_le
          have hm0R : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg m.val
          nlinarith
        · intro n
          dsimp only
          let a : ℝ := ((n + 1 : ℕ) : ℝ)
          have hsplit : m.val ≤ n + 1 ∨ n + 2 ≤ m.val := by omega
          rcases hsplit with hle | hge
          · have hleR : (m.val : ℝ) ≤ a := by dsimp [a]; exact_mod_cast hle
            nlinarith
          · have hgeR : a + 1 ≤ (m.val : ℝ) := by
              have hcast : ((n + 2 : ℕ) : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast hge
              have hadd : ((n + 2 : ℕ) : ℝ) = a + 1 := by dsimp [a]; push_cast; ring
              linarith
            nlinarith
      have hInS : convC ⊆ S_parab := convexHull_min hSubS hConvS
      intro p hp_conv
      obtain ⟨hp0, hp1, hp2, hp3⟩ := hInS hp_conv
      by_cases hp1_z : p.1 = 0
      · have hp2_z : p.2 = 0 := by rw [hp1_z, mul_zero] at hp2; linarith
        have hp_eq : p = ((0 : ℝ), (0 : ℝ)) := Prod.ext hp1_z hp2_z
        let k0 : Fin (M - 2) := ⟨0, by omega⟩
        have hf0_mem : fOf k0 ∈ fanTris := by
          rw [hFan_def]
          exact List.mem_map.mpr ⟨k0, List.mem_finRange k0, rfl⟩
        refine Set.mem_biUnion hf0_mem ?_
        rw [hp_eq]
        exact (hTriVertsMem (fOf k0)).1
      · have hp1_pos : 0 < p.1 := lt_of_le_of_ne hp0 (Ne.symm hp1_z)
        let s_sl : ℝ := p.2 / p.1
        have hs_lo : 1 ≤ s_sl := (one_le_div hp1_pos).mpr hp1
        have hs_hi : s_sl ≤ ((M - 1 : ℕ) : ℝ) := (div_le_iff₀ hp1_pos).mpr hp2
        have hfl_ge1 : (1 : ℤ) ≤ Int.floor s_sl := Int.le_floor.mpr (by exact_mod_cast hs_lo)
        have hfl_nonneg : 0 ≤ Int.floor s_sl - 1 := by omega
        let r_nat : ℕ := (Int.floor s_sl - 1).toNat
        have hr_int : (r_nat : ℤ) = Int.floor s_sl - 1 := Int.toNat_of_nonneg hfl_nonneg
        have hr_real : (r_nat : ℝ) + 1 = (Int.floor s_sl : ℝ) := by
          have h1 : (Int.floor s_sl : ℝ) = ((r_nat : ℤ) : ℝ) + 1 := by
            have h2 : Int.floor s_sl = (r_nat : ℤ) + 1 := by omega
            exact_mod_cast h2
          simpa using h1.symm
        have hr_lo : (r_nat : ℝ) + 1 ≤ s_sl := by linarith [Int.floor_le s_sl]
        have hr_hi : s_sl < (r_nat : ℝ) + 2 := by linarith [Int.lt_floor_add_one s_sl]
        let k_nat : ℕ := min (M - 3) r_nat
        have hk_lt : k_nat < M - 2 := by omega
        let k : Fin (M - 2) := ⟨k_nat, hk_lt⟩
        have hfk_mem : fOf k ∈ fanTris := by
          rw [hFan_def]
          exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
        refine Set.mem_biUnion hfk_mem ?_
        let ak : ℝ := ((k.val + 1 : ℕ) : ℝ)
        have hak_eq : ak = (k_nat : ℝ) + 1 := by dsimp [ak, k]; push_cast; ring
        have hak1_eq : ((k.val + 2 : ℕ) : ℝ) = ak + 1 := by dsimp [ak, k]; push_cast; ring
        have hak_ge1 : 1 ≤ ak := by
          have hk0 : (0 : ℝ) ≤ (k_nat : ℝ) := Nat.cast_nonneg k_nat
          rw [hak_eq]; linarith
        have hak_le_s : ak ≤ s_sl := by
          have hkle : k_nat ≤ r_nat := Nat.min_le_right _ _
          have hkleR : (k_nat : ℝ) ≤ (r_nat : ℝ) := by exact_mod_cast hkle
          linarith
        have hs_le_ak1 : s_sl ≤ ak + 1 := by
          by_cases hr_le : r_nat ≤ M - 3
          · have hkeq : k_nat = r_nat := Nat.min_eq_right hr_le
            have hkeqR : (k_nat : ℝ) = (r_nat : ℝ) := by exact_mod_cast hkeq
            linarith
          · have hkeq : k_nat = M - 3 := Nat.min_eq_left (by omega)
            have hM_eq : k_nat + 2 = M - 1 := by omega
            have hM_eqR : (k_nat : ℝ) + 2 = ((M - 1 : ℕ) : ℝ) := by exact_mod_cast hM_eq
            linarith
        have hp_lo : ak * p.1 ≤ p.2 := (le_div_iff₀ hp1_pos).mp hak_le_s
        have hp_hi : p.2 ≤ (ak + 1) * p.1 := (div_le_iff₀ hp1_pos).mp hs_le_ak1
        obtain ⟨_, _, _, hDk_eq, hDt_k⟩ := hFOfProps k
        rw [(hBaryPkg (fOf k).1 (fOf k).2.1 (fOf k).2.2 hDt_k).1 p]
        let Dk : ℝ := det2D ((fOf k).2.1 - (fOf k).1) ((fOf k).2.2 - (fOf k).1)
        have hDk_val : Dk = ak * (ak + 1) := by
          change det2D ((fOf k).2.1 - (fOf k).1) ((fOf k).2.2 - (fOf k).1) = ak * (ak + 1)
          rw [hDk_eq, hak1_eq]
        have hDk_pos : 0 < Dk := hDt_k
        have hDk_ne : Dk ≠ 0 := ne_of_gt hDk_pos
        have hd1_eq : det2D (p - (fOf k).1) ((fOf k).2.2 - (fOf k).1) =
            (ak + 1) * ((ak + 1) * p.1 - p.2) := by
          dsimp [fOf, det2D]; rw [hak1_eq]; ring
        have hd2_eq : det2D ((fOf k).2.1 - (fOf k).1) (p - (fOf k).1) =
            ak * (p.2 - ak * p.1) := by
          dsimp [fOf, det2D, ak]; ring
        have hl1_nonneg : 0 ≤ det2D (p - (fOf k).1) ((fOf k).2.2 - (fOf k).1) / Dk := by
          rw [hd1_eq]
          exact div_nonneg (by nlinarith) (le_of_lt hDk_pos)
        have hl2_nonneg : 0 ≤ det2D ((fOf k).2.1 - (fOf k).1) (p - (fOf k).1) / Dk := by
          rw [hd2_eq]
          exact div_nonneg (by nlinarith) (le_of_lt hDk_pos)
        have hl0_nonneg :
            0 ≤ 1 - det2D (p - (fOf k).1) ((fOf k).2.2 - (fOf k).1) / Dk -
                  det2D ((fOf k).2.1 - (fOf k).1) (p - (fOf k).1) / Dk := by
          have hEq0 :
              1 - det2D (p - (fOf k).1) ((fOf k).2.2 - (fOf k).1) / Dk -
                det2D ((fOf k).2.1 - (fOf k).1) (p - (fOf k).1) / Dk =
              (ak * (ak + 1) - ((2 * ak + 1) * p.1 - p.2)) / Dk := by
            rw [hd1_eq, hd2_eq]
            field_simp [hDk_ne]
            rw [hDk_val]
            ring
          rw [hEq0]
          have hch := hp3 k.val
          exact div_nonneg (by dsimp only [ak] at *; linarith) (le_of_lt hDk_pos)
        exact ⟨hl0_nonneg, hl1_nonneg, hl2_nonneg⟩
    · intro p hp
      rcases Set.mem_iUnion₂.mp hp with ⟨f, hf, hpf⟩
      obtain ⟨hf1, hf2, hf3, _⟩ := hConj10 f hf
      have hSub : ({f.1, f.2.1, f.2.2} : Set (ℝ × ℝ)) ⊆ {q | q ∈ C} := by
        intro q hq
        rcases hq with rfl | rfl | rfl <;> assumption
      exact convexHull_mono hSub hpf

  exact ⟨hTrisM, hConj2, huLen, hConj4, hConj5, hConj6, hC_nodup,
         hConj8, hConj9, hConj10, hConj11, hConj12⟩


theorem planar_polygon_triangulation_euler_one : ∀ (hWind : WindingEngineSpec)
      (hMeisters : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
        ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
          PolyTriangulationData Q ε tris ∧
          (ε = 1 →
            ∃ (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
              ParabolaHomeoData Q tris uTris Φ))
      (Q : List (ℝ × ℝ))
      (tris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsSimplePoly2D Q →
      tris₂ ≠ [] →
      tris₂.Nodup →
      (let dirE : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
         tris₂.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]);
       dirE.Nodup →
       (∀ t ∈ tris₂, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) →
       (∀ t₁ ∈ tris₂, ∀ t₂ ∈ tris₂,
         triHull2D t₁ ∩ triHull2D t₂ =
           convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2})) →
       (∀ i : Fin Q.length,
         (Q[i.val]'i.isLt,
          Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈ dirE) →
       (∀ e ∈ dirE,
         (e.2, e.1) ∉ dirE ↔
           ∃ i : Fin Q.length,
             e = (Q[i.val]'i.isLt,
                  Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
       ((sd2PlanarVerts tris₂).card : ℤ) - ((sd2PlanarUndirEdges tris₂).card : ℤ) +
         (tris₂.length : ℤ) = 1) :=
by
  classical
  intro hWind hMeisters Q tris₂ hSimple hTris2_ne hTris2_nd dirE hDirE_nd hDet2 hInter2
    hQ_in_dirE hBdry_iff
  obtain ⟨ε_M, tris_M, hPT_M, hParab_cond⟩ := hMeisters Q hSimple
  obtain ⟨hQ_nd, hQ_sub_V2_mem, hDoubleEdge, hDisj_tris2, hIso_tris2, hε1, hCarrier_2_M,
      hIntBall⟩ :=
    planar_tri_winding_carrier_and_edge_count hWind Q tris₂ ε_M tris_M hSimple hTris2_ne
      hTris2_nd hDirE_nd hDet2 hInter2 hQ_in_dirE hBdry_iff hPT_M
  obtain ⟨uTris, Φ, hParab⟩ := hParab_cond hε1
  obtain ⟨hTriSumPi, hEncloseBig, hConeInv⟩ := local_cone_angle_invariance_2d
  let M : ℕ := Q.length
  let C : List (ℝ × ℝ) := parabolaPoly M
  let fanTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    (List.finRange (M - 2)).map (fun k =>
      (((0 : ℝ), (0 : ℝ)),
       (((k.val + 1 : ℕ) : ℝ), ((k.val + 1 : ℕ) : ℝ) ^ 2),
       (((k.val + 2 : ℕ) : ℝ), ((k.val + 2 : ℕ) : ℝ) ^ 2)))
  have hM3 : 3 ≤ M := hSimple.1
  obtain ⟨hVerts_M, hIso_M, huTris_len, hDisj_uTris, hVerts_uTris, hIso_uTris,
      _hC_nd, hFan_len, hDisj_fan, hVerts_fan, hIso_fan, hCarrier_u_fan⟩ :=
    parabola_homeo_vertex_isolation_and_fan_decomp Q tris_M uTris Φ hM3 hPT_M.2.2.1 hParab
  have hSingleTriSum :
      ∀ (V : Finset (ℝ × ℝ)) (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        t.1 ∈ V → t.2.1 ∈ V → t.2.2 ∈ V →
        0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
        (∀ v ∈ V, v ∈ triHull2D t → v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) →
        ∑ v ∈ V, triLocalAngle2D t v = Real.pi := by
    intro V t ht1 ht2 ht3 hdet hIso
    have h12 : t.1 ≠ t.2.1 := by
      intro hEq; rw [hEq] at hdet; simp [det2D] at hdet
    have h13 : t.1 ≠ t.2.2 := by
      intro hEq; rw [hEq] at hdet; simp [det2D] at hdet
    have h23 : t.2.1 ≠ t.2.2 := by
      intro hEq; rw [hEq] at hdet; dsimp [det2D] at hdet; linarith
    let S : Finset (ℝ × ℝ) := {t.1, t.2.1, t.2.2}
    have hSub : S ⊆ V := by
      intro v hv
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have hZeroOut : ∀ v ∈ V, v ∉ S → triLocalAngle2D t v = 0 := by
      intro v hv hv_not
      have hv_not_hull : v ∉ triHull2D t := by
        intro hv_hull
        have hOr := hIso v hv hv_hull
        apply hv_not
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        exact hOr
      unfold triLocalAngle2D
      simp only [hv_not_hull, not_false_eq_true, ↓reduceIte]
    rw [← Finset.sum_subset hSub hZeroOut]
    have hnot1 : t.1 ∉ ({t.2.1, t.2.2} : Finset (ℝ × ℝ)) := by
      simp [h12, h13]
    have hnot2 : t.2.1 ∉ ({t.2.2} : Finset (ℝ × ℝ)) := by
      simp [h23]
    dsimp only [S]
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton, ← add_assoc]
    exact hTriSumPi t hdet
  have hVertAngleSum :
      ∀ (V : Finset (ℝ × ℝ)) (L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        (∀ t ∈ L, t.1 ∈ V ∧ t.2.1 ∈ V ∧ t.2.2 ∈ V ∧ 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) →
        (∀ v ∈ V, ∀ t ∈ L, v ∈ triHull2D t → v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) →
        ∑ v ∈ V, (L.map (fun t => triLocalAngle2D t v)).sum = (L.length : ℝ) * Real.pi := by
    intro V L
    induction L with
    | nil =>
      intro _ _
      simp
    | cons t ts ih =>
      intro hV_L hIso_L
      have ht := hV_L t (List.mem_cons_self ..)
      have hSingle := hSingleTriSum V t ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
        (fun v hv hvh => hIso_L v hv t (List.mem_cons_self ..) hvh)
      have hRest := ih
        (fun s hs => hV_L s (List.mem_cons_of_mem t hs))
        (fun v hv s hs hvh => hIso_L v hv s (List.mem_cons_of_mem t hs) hvh)
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
      rw [hSingle, hRest]
      push_cast
      ring
  have hSum_uTris :
      ∑ c ∈ C.toFinset, (uTris.map (fun u => triLocalAngle2D u c)).sum =
        (uTris.length : ℝ) * Real.pi := by
    refine hVertAngleSum C.toFinset uTris ?_ ?_
    · intro u hu
      obtain ⟨h1, h2, h3, hdet⟩ := hVerts_uTris u hu
      exact ⟨List.mem_toFinset.mpr h1, List.mem_toFinset.mpr h2, List.mem_toFinset.mpr h3, hdet⟩
    · intro c hc u hu hch
      exact hIso_uTris c (List.mem_toFinset.mp hc) u hu hch
  have hSum_fanTris :
      ∑ c ∈ C.toFinset, (fanTris.map (fun f => triLocalAngle2D f c)).sum =
        (fanTris.length : ℝ) * Real.pi := by
    refine hVertAngleSum C.toFinset fanTris ?_ ?_
    · intro f hf
      obtain ⟨h1, h2, h3, hdet⟩ := hVerts_fan f hf
      exact ⟨List.mem_toFinset.mpr h1, List.mem_toFinset.mpr h2, List.mem_toFinset.mpr h3, hdet⟩
    · intro c hc f hf hch
      exact hIso_fan c (List.mem_toFinset.mp hc) f hf hch
  have hEq_u_fan :
      ∑ c ∈ C.toFinset, (uTris.map (fun u => triLocalAngle2D u c)).sum =
      ∑ c ∈ C.toFinset, (fanTris.map (fun f => triLocalAngle2D f c)).sum := by
    refine Finset.sum_congr rfl fun c _ => ?_
    refine hConeInv uTris fanTris c 1 zero_lt_one
      (fun u hu => (hVerts_uTris u hu).2.2.2) hDisj_uTris
      (fun f hf => (hVerts_fan f hf).2.2.2) hDisj_fan ?_
    rw [hCarrier_u_fan]
  have huTris_len_eq : uTris.length = M - 2 := by
    have hRealEq : (uTris.length : ℝ) * Real.pi = (fanTris.length : ℝ) * Real.pi := by
      rw [← hSum_uTris, ← hSum_fanTris, hEq_u_fan]
    have hNatEq : uTris.length = fanTris.length :=
      Nat.cast_inj.mp (mul_right_cancel₀ Real.pi_ne_zero hRealEq)
    rw [hNatEq, hFan_len]
  have hTrisM_len : tris_M.length = M - 2 := by
    omega
  have hSum_trisM_Q :
      ∑ q ∈ Q.toFinset, (tris_M.map (fun s => triLocalAngle2D s q)).sum =
        ((M - 2 : ℕ) : ℝ) * Real.pi := by
    rw [← hTrisM_len]
    refine hVertAngleSum Q.toFinset tris_M ?_ ?_
    · intro s hs
      obtain ⟨h1, h2, h3, hdet⟩ := hVerts_M s hs
      exact ⟨List.mem_toFinset.mpr h1, List.mem_toFinset.mpr h2, List.mem_toFinset.mpr h3, hdet⟩
    · intro q hq s hs hqh
      exact hIso_M q (List.mem_toFinset.mp hq) s hs hqh
  have hSum_tris2_Q :
      ∑ q ∈ Q.toFinset, (tris₂.map (fun t => triLocalAngle2D t q)).sum =
        ((M - 2 : ℕ) : ℝ) * Real.pi := by
    rw [← hSum_trisM_Q]
    refine Finset.sum_congr rfl fun q _ => ?_
    refine hConeInv tris₂ tris_M q 1 zero_lt_one hDet2 hDisj_tris2
      (fun s hs => (hVerts_M s hs).2.2.2) hPT_M.2.2.1 ?_
    rw [hCarrier_2_M]
  let V₂ : Finset (ℝ × ℝ) := sd2PlanarVerts tris₂
  have hSum_tris2_V2 :
      ∑ v ∈ V₂, (tris₂.map (fun t => triLocalAngle2D t v)).sum =
        (tris₂.length : ℝ) * Real.pi := by
    refine hVertAngleSum V₂ tris₂ ?_ hIso_tris2
    intro t ht
    have ht_fs : t ∈ tris₂.toFinset := List.mem_toFinset.mpr ht
    refine ⟨?_, ?_, ?_, hDet2 t ht⟩
    · exact Finset.mem_biUnion.mpr ⟨t, ht_fs, by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨t, ht_fs, by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨t, ht_fs, by simp⟩
  have hQ_sub_V2 : Q.toFinset ⊆ V₂ := by
    intro q hq
    exact hQ_sub_V2_mem q (List.mem_toFinset.mp hq)
  have hIntTerm :
      ∀ v ∈ V₂ \ Q.toFinset,
        (tris₂.map (fun t => triLocalAngle2D t v)).sum = 2 * Real.pi := by
    intro v hv_sdiff
    have hv_V2 : v ∈ V₂ := (Finset.mem_sdiff.mp hv_sdiff).1
    have hv_not_Q : v ∉ Q := fun hvQ =>
      (Finset.mem_sdiff.mp hv_sdiff).2 (List.mem_toFinset.mpr hvQ)
    obtain ⟨δ, hδ_pos, hBall_sub_D2⟩ := hIntBall v hv_V2 hv_not_Q
    obtain ⟨t_big, hdet_big, hv_int_big, hBall_sub_big⟩ := hEncloseBig v
    let r : ℝ := min δ (1 / 2)
    have hr_pos : 0 < r := lt_min hδ_pos (by norm_num)
    have hBall_r_D2 : Metric.ball v r ⊆ ⋃ t ∈ tris₂, triHull2D t :=
      fun z hz => hBall_sub_D2 (Metric.ball_subset_ball (min_le_left _ _) hz)
    have hBall_r_big : Metric.ball v r ⊆ ⋃ s ∈ ([t_big] : List _), triHull2D s := by
      intro z hz
      simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left]
      exact hBall_sub_big (Metric.ball_subset_ball (min_le_right _ _) hz)
    have hLocalEq :
        Metric.ball v r ∩ (⋃ t ∈ tris₂, triHull2D t) =
          Metric.ball v r ∩ (⋃ s ∈ ([t_big] : List _), triHull2D s) := by
      rw [Set.inter_eq_self_of_subset_left hBall_r_D2,
          Set.inter_eq_self_of_subset_left hBall_r_big]
    have hInv := hConeInv tris₂ [t_big] v r hr_pos hDet2 hDisj_tris2
      (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; exact hdet_big)
      (List.pairwise_singleton _ t_big) hLocalEq
    rw [hInv]
    simp only [List.map_singleton, List.sum_singleton]
    have hv_hull : v ∈ triHull2D t_big := hv_int_big.1
    have hv_not_edges : v ∉ triEdges2D t_big := hv_int_big.2
    have hv_ne1 : v ≠ t_big.1 := fun h =>
      hv_not_edges (Or.inl (Or.inl (h ▸ left_mem_segment ℝ t_big.1 t_big.2.1)))
    have hv_ne2 : v ≠ t_big.2.1 := fun h =>
      hv_not_edges (Or.inl (Or.inr (h ▸ left_mem_segment ℝ t_big.2.1 t_big.2.2)))
    have hv_ne3 : v ≠ t_big.2.2 := fun h =>
      hv_not_edges (Or.inr (h ▸ left_mem_segment ℝ t_big.2.2 t_big.1))
    unfold triLocalAngle2D
    simp only [hv_hull, not_true_eq_false, hv_ne1, hv_ne2, hv_ne3, hv_int_big, ↓reduceIte]
  have hSum_int :
      ∑ v ∈ V₂ \ Q.toFinset, (tris₂.map (fun t => triLocalAngle2D t v)).sum =
        ((V₂ \ Q.toFinset).card : ℝ) * (2 * Real.pi) := by
    rw [Finset.sum_congr rfl hIntTerm, Finset.sum_const, nsmul_eq_mul]
  have hSplit_V2 :
      ∑ v ∈ V₂, (tris₂.map (fun t => triLocalAngle2D t v)).sum =
        ∑ q ∈ Q.toFinset, (tris₂.map (fun t => triLocalAngle2D t q)).sum +
          ∑ v ∈ V₂ \ Q.toFinset, (tris₂.map (fun t => triLocalAngle2D t v)).sum := by
    conv_lhs => rw [← Finset.union_sdiff_of_subset hQ_sub_V2]
    exact Finset.sum_union Finset.disjoint_sdiff
  have hAngleEq :
      (tris₂.length : ℝ) * Real.pi =
        (((M - 2) + 2 * (V₂ \ Q.toFinset).card : ℕ) : ℝ) * Real.pi := by
    rw [← hSum_tris2_V2, hSplit_V2, hSum_tris2_Q, hSum_int]
    push_cast
    ring
  have hTris2_len_nat : tris₂.length = (M - 2) + 2 * (V₂ \ Q.toFinset).card :=
    Nat.cast_inj.mp (mul_right_cancel₀ Real.pi_ne_zero hAngleEq)
  have hCard_Q : Q.toFinset.card = M := List.toFinset_card_of_nodup hQ_nd
  have hCard_V2 : V₂.card = M + (V₂ \ Q.toFinset).card := by
    conv_lhs => rw [← Finset.union_sdiff_of_subset hQ_sub_V2]
    rw [Finset.card_union_of_disjoint Finset.disjoint_sdiff, hCard_Q]
  dsimp only [V₂, M] at hCard_V2 hTris2_len_nat hM3
  omega


theorem sd2_join_ray_mono_and_min_simp_support : ∀ (h_tilde Φ_step : R3 → R3) (Y_m : Set R3)
      (p : ℝ × ℝ) (r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ : ℝ) (K : List AnnTri3)
      (c_shell c_slit η₀ R_box ε_top ε_bot : ℝ)
      (Ψ_K Φ_bic f₂_fn : R3 → ℝ) (π₀ ρ_out : R3 → R3)
      (cells_core cells_MK : List PolyCell3)
      (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cellsOfTet₁ : (Fin (combSd K₀).n × Fin (combSd K₀).n ×
                      Fin (combSd K₀).n × Fin (combSd K₀).n) → List PolyCell3)
      (planes_1 planes_2 : List (R3 × ℝ)) (G₁ : R3 → ℝ)
      (sgn : ℝ) (S_raw : List AnnTri3),
      (∀ i : Fin 3, IsGlobalPA (fun z => Φ_step z i)) →
      0 < δ_r → 4 * δ_r ≤ r₀ → 0 < μ_r → 2 * μ_r ≤ δ_r →
      0 < ℓ_a → ℓ_a < ℓ_b → ℓ_b < ℓ₁' → ℓ₁' < ℓ₂ →
      (sgn = 1 ∨ sgn = -1) →
      IsSd2CoreSlitBundle h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
        c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
        cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ →
      IsSd2SignedSliceStarBundle K₀ V_S₀ sideOfSimp cellsOfTet₁ Ψ_K c_slit sgn S_raw →
      (let K₁ := combSd K₀;
       let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin;
       let V_S₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun u => (eV₁.symm u).1 ⊆ V_S₀);
       let J_sgn := sd2JoinSimps K₀ V_S₀ sideOfSimp sgn;
       ∃ (stars : List ((Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) ×
                        PolyCell3 × R3 × List R3))
         (minSimpV : R3 → Finset (Fin K₁.n))
         (minSimpE : Finset R3 → Finset (Fin K₁.n))
         (minSimpT : AnnTri3 → Finset (Fin K₁.n)),
         IsSd2JoinSupportSpec K₁ V_S₁ J_sgn cellsOfTet₁ Ψ_K c_slit S_raw
           stars minSimpV minSimpE minSimpT) :=
by
  
  have hPillar1 :
      ∀ (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
        (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ),
        (∀ s₁ ∈ combManSimps K₀, ∀ s₂ ∈ combManSimps K₀,
          s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂) →
        (let K₁ := combSd K₀;
         let eV₁ : ↥(combManSimps K₀) ≃ Fin K₁.n := (combManSimps K₀).equivFin;
         let V_S₁ : Finset (Fin K₁.n) := Finset.univ.filter (fun u => (eV₁.symm u).1 ⊆ V_S₀);
         let J_sgn := sd2JoinSimps K₀ V_S₀ sideOfSimp sgn;
         J_sgn ⊆ combManSimps K₁ ∧
         (∀ F ∈ J_sgn,
           (F ∩ V_S₁).Nonempty ∧ (F \ V_S₁).Nonempty ∧
           ∃ t₁ ∈ K₁.tets, F ⊆ tetFinset t₁ ∧ tetFinset t₁ ∈ J_sgn) ∧
         (∀ F ∈ J_sgn, ∀ F' : Finset (Fin K₁.n),
           F' ⊆ F → (F' ∩ V_S₁).Nonempty → (F' \ V_S₁).Nonempty → F' ∈ J_sgn) ∧
         (∀ t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
           (t₁ ∈ K₁.tets ∧ (tetFinset t₁ ∩ V_S₁).Nonempty ∧ (tetFinset t₁ \ V_S₁).Nonempty ∧
             ∀ u ∈ tetFinset t₁ \ V_S₁, sideOfSimp (eV₁.symm u).1 = sgn) ↔
           (t₁ ∈ K₁.tets ∧ tetFinset t₁ ∈ J_sgn)) ∧
         (∀ t₁ ∈ K₁.tets, ∀ q₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁),
           ∃ s_max ∈ combManSimps K₀, s_max ⊆ V_S₀ ∧
             q₀ ∈ K₀.geomMap '' simplexCarrier K₀.n s_max)) := by
    intro K₀ V_S₀ sideOfSimp sgn hSide_mono K₁ eV₁ V_S₁ J_sgn
    have hv_eval : ∀ (u : Fin K₁.n) (s : Finset (Fin K₀.n)) (hs : s ∈ combManSimps K₀),
        u = eV₁ ⟨s, hs⟩ → (eV₁.symm u).1 = s := by
      intro u s hs hu
      rw [hu, Equiv.symm_apply_apply]
    have hSimpNonempty : ∀ u : Fin K₁.n, ((eV₁.symm u).1).Nonempty := by
      intro u
      have hm : (eV₁.symm u).1 ∈ combManSimps K₀ := (eV₁.symm u).2
      simp only [combManSimps, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_erase,
        Finset.mem_powerset] at hm
      rcases hm with ⟨_, _, hne, _⟩
      exact Finset.nonempty_iff_ne_empty.mpr hne
    have hFlagChain : ∀ t₁ ∈ K₁.tets, ∀ a ∈ tetFinset t₁, ∀ b ∈ tetFinset t₁,
        (eV₁.symm a).1 ⊆ (eV₁.symm b).1 ∨ (eV₁.symm b).1 ⊆ (eV₁.symm a).1 := by
      intro t₁ ht₁ a ha b hb
      change t₁ ∈ List.map _ _ at ht₁
      rcases List.mem_map.mp ht₁ with ⟨⟨F_fl, hF_fl⟩, _, hmk⟩
      have hMem : ∃ t₀ ∈ K₀.tets, F_fl ∈ @Finset.filter _ IsCombFlag4 (Classical.decPred _)
          ((tetFinset t₀).powerset ×ˢ ((tetFinset t₀).powerset ×ˢ
            ((tetFinset t₀).powerset ×ˢ {tetFinset t₀}))) := by
        simpa only [Finset.mem_biUnion, List.mem_toFinset] using hF_fl
      rcases hMem with ⟨t₀, _, hFt₀⟩
      have hIsF : IsCombFlag4 F_fl :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hFt₀).2
      have h01 : F_fl.1 ⊆ F_fl.2.1 := hIsF.2.2.2.2.1
      have h12 : F_fl.2.1 ⊆ F_fl.2.2.1 := hIsF.2.2.2.2.2.1
      have h23 : F_fl.2.2.1 ⊆ F_fl.2.2.2 := hIsF.2.2.2.2.2.2
      have hite : ∀ {α : Type} {c : Prop} [Decidable c] {a b x : α},
          (if c then a else b) = x → x = a ∨ x = b := by
        intro α c _ a b x h
        by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      have htet_mem : ∀ {n : ℕ} (q : Fin n × Fin n × Fin n × Fin n) (x : Fin n),
          x ∈ tetFinset q → x = q.1 ∨ x = q.2.1 ∨ x = q.2.2.1 ∨ x = q.2.2.2 := by
        intro n q x hx
        simpa only [tetFinset, Finset.mem_insert, Finset.mem_singleton] using hx
      have hu_in : ∀ u ∈ tetFinset t₁,
          (eV₁.symm u).1 = F_fl.1 ∨ (eV₁.symm u).1 = F_fl.2.1 ∨
          (eV₁.symm u).1 = F_fl.2.2.1 ∨ (eV₁.symm u).1 = F_fl.2.2.2 := by
        intro u hu
        rcases hite hmk with hEq | hEq <;> rcases htet_mem t₁ u hu with hu0 | hu1 | hu2 | hu3
        · exact Or.inl (hv_eval u F_fl.1 _ (by rw [hu0, hEq]; rfl))
        · exact Or.inr (Or.inl (hv_eval u F_fl.2.1 _ (by rw [hu1, hEq]; rfl)))
        · exact Or.inr (Or.inr (Or.inl (hv_eval u F_fl.2.2.1 _ (by rw [hu2, hEq]; rfl))))
        · exact Or.inr (Or.inr (Or.inr (hv_eval u F_fl.2.2.2 _ (by rw [hu3, hEq]; rfl))))
        · exact Or.inl (hv_eval u F_fl.1 _ (by rw [hu0, hEq]; rfl))
        · exact Or.inr (Or.inr (Or.inl (hv_eval u F_fl.2.2.1 _ (by rw [hu1, hEq]; rfl))))
        · exact Or.inr (Or.inl (hv_eval u F_fl.2.1 _ (by rw [hu2, hEq]; rfl)))
        · exact Or.inr (Or.inr (Or.inr (hv_eval u F_fl.2.2.2 _ (by rw [hu3, hEq]; rfl))))
      rcases hu_in a ha with hA | hA | hA | hA <;>
        rcases hu_in b hb with hB | hB | hB | hB <;>
        rw [hA, hB]
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inl h01
      · exact Or.inl (h01.trans h12)
      · exact Or.inl (h01.trans (h12.trans h23))
      · exact Or.inr h01
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inl h12
      · exact Or.inl (h12.trans h23)
      · exact Or.inr (h01.trans h12)
      · exact Or.inr h12
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inl h23
      · exact Or.inr (h01.trans (h12.trans h23))
      · exact Or.inr (h12.trans h23)
      · exact Or.inr h23
      · exact Or.inl Finset.Subset.rfl
    have hJ_mem_iff : ∀ F : Finset (Fin K₁.n), F ∈ J_sgn ↔
        F ∈ combManSimps K₁ ∧ (F ∩ V_S₁).Nonempty ∧ (F \ V_S₁).Nonempty ∧
        ∀ u ∈ F \ V_S₁, sideOfSimp (eV₁.symm u).1 = sgn := by
      intro F
      change F ∈ (combManSimps K₁).filter _ ↔ _
      exact Finset.mem_filter
    have hJ_sub : J_sgn ⊆ combManSimps K₁ := fun F hF => ((hJ_mem_iff F).mp hF).1
    have hTetJ_iff : ∀ t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
        (t₁ ∈ K₁.tets ∧ (tetFinset t₁ ∩ V_S₁).Nonempty ∧ (tetFinset t₁ \ V_S₁).Nonempty ∧
          ∀ u ∈ tetFinset t₁ \ V_S₁, sideOfSimp (eV₁.symm u).1 = sgn) ↔
        (t₁ ∈ K₁.tets ∧ tetFinset t₁ ∈ J_sgn) := by
      intro t₁
      constructor
      · rintro ⟨ht₁, hA, hB, hSgn⟩
        refine ⟨ht₁, ?_⟩
        have hne : tetFinset t₁ ≠ ∅ :=
          Finset.nonempty_iff_ne_empty.mp (hA.mono Finset.inter_subset_left)
        have hmem_simps : tetFinset t₁ ∈ combManSimps K₁ := by
          simp only [combManSimps, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_erase,
            Finset.mem_powerset]
          exact ⟨t₁, ht₁, hne, Finset.Subset.rfl⟩
        exact (hJ_mem_iff (tetFinset t₁)).mpr ⟨hmem_simps, hA, hB, hSgn⟩
      · rintro ⟨ht₁, hJ⟩
        have hJ' := (hJ_mem_iff (tetFinset t₁)).mp hJ
        exact ⟨ht₁, hJ'.2.1, hJ'.2.2.1, hJ'.2.2.2⟩
    have hJ_ext : ∀ F ∈ J_sgn,
        (F ∩ V_S₁).Nonempty ∧ (F \ V_S₁).Nonempty ∧
        ∃ t₁ ∈ K₁.tets, F ⊆ tetFinset t₁ ∧ tetFinset t₁ ∈ J_sgn := by
      intro F hF
      rcases (hJ_mem_iff F).mp hF with ⟨hF_simps, hFA, hFB, hFSgn⟩
      simp only [combManSimps, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_erase,
        Finset.mem_powerset] at hF_simps
      rcases hF_simps with ⟨t₁, ht₁, _, hF_sub⟩
      refine ⟨hFA, hFB, t₁, ht₁, hF_sub, ?_⟩
      have hTA : (tetFinset t₁ ∩ V_S₁).Nonempty :=
        hFA.mono (Finset.inter_subset_inter_right hF_sub)
      have hTB : (tetFinset t₁ \ V_S₁).Nonempty :=
        hFB.mono (Finset.sdiff_subset_sdiff hF_sub Finset.Subset.rfl)
      refine ((hTetJ_iff t₁).mp ⟨ht₁, hTA, hTB, ?_⟩).2
      rcases hFA with ⟨u₀, hu₀⟩
      rcases hFB with ⟨u₁, hu₁⟩
      have hu₀_F : u₀ ∈ F := (Finset.mem_inter.mp hu₀).1
      have hu₀_VS1 : u₀ ∈ V_S₁ := (Finset.mem_inter.mp hu₀).2
      have hs₀_sub : (eV₁.symm u₀).1 ⊆ V_S₀ := (Finset.mem_filter.mp hu₀_VS1).2
      have hu₁_F : u₁ ∈ F := (Finset.mem_sdiff.mp hu₁).1
      have hu₁_nVS1 : u₁ ∉ V_S₁ := (Finset.mem_sdiff.mp hu₁).2
      have hs₁_nsub : ¬ ((eV₁.symm u₁).1 ⊆ V_S₀) := by
        intro hsub
        exact hu₁_nVS1 (Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hsub⟩)
      have hs₀_s₁ : (eV₁.symm u₀).1 ⊆ (eV₁.symm u₁).1 := by
        rcases hFlagChain t₁ ht₁ u₀ (hF_sub hu₀_F) u₁ (hF_sub hu₁_F) with h | h
        · exact h
        · exact False.elim (hs₁_nsub (h.trans hs₀_sub))
      have hs₁_inter : ((eV₁.symm u₁).1 ∩ V_S₀).Nonempty := by
        rcases hSimpNonempty u₀ with ⟨v₀, hv₀⟩
        exact ⟨v₀, Finset.mem_inter.mpr ⟨hs₀_s₁ hv₀, hs₀_sub hv₀⟩⟩
      intro u hu
      have hu_T : u ∈ tetFinset t₁ := (Finset.mem_sdiff.mp hu).1
      have hu_nVS1 : u ∉ V_S₁ := (Finset.mem_sdiff.mp hu).2
      have hs_nsub : ¬ ((eV₁.symm u).1 ⊆ V_S₀) := by
        intro hsub
        exact hu_nVS1 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hsub⟩)
      have hs₀_s : (eV₁.symm u₀).1 ⊆ (eV₁.symm u).1 := by
        rcases hFlagChain t₁ ht₁ u₀ (hF_sub hu₀_F) u hu_T with h | h
        · exact h
        · exact False.elim (hs_nsub (h.trans hs₀_sub))
      have hs_inter : ((eV₁.symm u).1 ∩ V_S₀).Nonempty := by
        rcases hSimpNonempty u₀ with ⟨v₀, hv₀⟩
        exact ⟨v₀, Finset.mem_inter.mpr ⟨hs₀_s hv₀, hs₀_sub hv₀⟩⟩
      have hEq : sideOfSimp (eV₁.symm u).1 = sideOfSimp (eV₁.symm u₁).1 := by
        rcases hFlagChain t₁ ht₁ u hu_T u₁ (hF_sub hu₁_F) with h | h
        · exact hSide_mono _ (eV₁.symm u).2 _ (eV₁.symm u₁).2 h hs_inter hs_nsub
        · exact (hSide_mono _ (eV₁.symm u₁).2 _ (eV₁.symm u).2 h hs₁_inter hs₁_nsub).symm
      rw [hEq]
      exact hFSgn u₁ hu₁
    have hJ_down : ∀ F ∈ J_sgn, ∀ F' : Finset (Fin K₁.n),
        F' ⊆ F → (F' ∩ V_S₁).Nonempty → (F' \ V_S₁).Nonempty → F' ∈ J_sgn := by
      intro F hF F' hsub hFA' hFB'
      rcases (hJ_mem_iff F).mp hF with ⟨hF_simps, _, _, hFSgn⟩
      simp only [combManSimps, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_erase,
        Finset.mem_powerset] at hF_simps
      have hF'_ne : F' ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp (hFA'.mono Finset.inter_subset_left)
      rcases hF_simps with ⟨t₁, ht₁, _, hF_sub⟩
      have hF'_simps : F' ∈ combManSimps K₁ := by
        simp only [combManSimps, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_erase,
          Finset.mem_powerset]
        exact ⟨t₁, ht₁, hF'_ne, hsub.trans hF_sub⟩
      refine (hJ_mem_iff F').mpr ⟨hF'_simps, hFA', hFB', ?_⟩
      intro u hu
      exact hFSgn u (Finset.sdiff_subset_sdiff hsub Finset.Subset.rfl hu)
    have hBasePush : ∀ t₁ ∈ K₁.tets,
        ∀ q₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁),
        ∃ s_max ∈ combManSimps K₀, s_max ⊆ V_S₀ ∧
          q₀ ∈ K₀.geomMap '' simplexCarrier K₀.n s_max := by
      intro t₁ ht₁ q₀ hq₀
      rcases hq₀ with ⟨w₀, hw₀, rfl⟩
      let A : Finset (Fin K₁.n) := tetFinset t₁ ∩ V_S₁
      have hA_ne : A.Nonempty := by
        by_contra h_empty
        rw [Finset.not_nonempty_iff_eq_empty] at h_empty
        have hzero : ∀ u : Fin K₁.n, w₀ u = 0 := by
          intro u
          apply hw₀.2.2 u
          change u ∉ A
          rw [h_empty]
          exact Finset.notMem_empty u
        have hsum0 : ∑ u : Fin K₁.n, w₀ u = 0 :=
          Finset.sum_eq_zero (fun u _ => hzero u)
        linarith [hw₀.2.1]
      obtain ⟨u_max, hu_max_A, hu_max_card⟩ :=
        Finset.exists_max_image A (fun u => ((eV₁.symm u).1).card) hA_ne
      let s_max : Finset (Fin K₀.n) := (eV₁.symm u_max).1
      have hs_max_simps : s_max ∈ combManSimps K₀ := (eV₁.symm u_max).2
      have hs_max_sub : s_max ⊆ V_S₀ :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp hu_max_A).2).2
      have hu_sub_max : ∀ u ∈ A, (eV₁.symm u).1 ⊆ s_max := by
        intro u huA
        have hu_T : u ∈ tetFinset t₁ := (Finset.mem_inter.mp huA).1
        have hum_T : u_max ∈ tetFinset t₁ := (Finset.mem_inter.mp hu_max_A).1
        rcases hFlagChain t₁ ht₁ u hu_T u_max hum_T with h | h
        · exact h
        · have heq := Finset.eq_of_subset_of_card_le h (hu_max_card u huA)
          rw [← heq]
      let w_base : Fin K₀.n → ℝ := fun v =>
        ∑ u ∈ A, w₀ u * simpBarycenter K₀.n (eV₁.symm u).1 v
      have hw_base_mem : w_base ∈ simplexCarrier K₀.n s_max := by
        refine ⟨?_, ?_, ?_⟩
        · intro v
          refine Finset.sum_nonneg (fun u _ => mul_nonneg (hw₀.1 u) ?_)
          dsimp only [simpBarycenter]
          split_ifs
          · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
          · exact le_rfl
        · dsimp only [w_base]
          rw [Finset.sum_comm]
          have h_inner : ∀ u ∈ A,
              ∑ v : Fin K₀.n, w₀ u * simpBarycenter K₀.n (eV₁.symm u).1 v = w₀ u := by
            intro u _
            rw [← Finset.mul_sum]
            have hs_ne : ((eV₁.symm u).1).Nonempty := hSimpNonempty u
            have hcard_pos : 0 < ((eV₁.symm u).1).card := Finset.card_pos.mpr hs_ne
            have hcard_ne : (((eV₁.symm u).1).card : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
            have hbary_sum : ∑ v : Fin K₀.n, simpBarycenter K₀.n (eV₁.symm u).1 v = 1 := by
              simp only [simpBarycenter, Finset.sum_ite_mem, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul]
              exact mul_one_div_cancel hcard_ne
            rw [hbary_sum, mul_one]
          rw [Finset.sum_congr rfl h_inner]
          rw [Finset.sum_subset (Finset.subset_univ A) (fun u _ huA => hw₀.2.2 u huA)]
          exact hw₀.2.1
        · intro v hv_nmax
          refine Finset.sum_eq_zero (fun u huA => ?_)
          have hv_nu : v ∉ (eV₁.symm u).1 := fun h => hv_nmax (hu_sub_max u huA h)
          simp only [simpBarycenter, hv_nu, ↓reduceIte, mul_zero]
      refine ⟨s_max, hs_max_simps, hs_max_sub, w_base, hw_base_mem, ?_⟩
      change ∑ v : Fin K₀.n, w_base v • K₀.pos v = ∑ u : Fin K₁.n, w₀ u • K₁.pos u
      dsimp only [w_base]
      simp_rw [Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      have h_geom_u : ∀ u ∈ A,
          ∑ v : Fin K₀.n, w₀ u • (simpBarycenter K₀.n (eV₁.symm u).1 v • K₀.pos v) =
            w₀ u • K₁.pos u := by
        intro u _
        rw [← Finset.smul_sum]
        rfl
      rw [Finset.sum_congr rfl h_geom_u]
      exact Finset.sum_subset (Finset.subset_univ A) (fun u _ huA => by
        rw [hw₀.2.2 u huA, zero_smul])
    exact ⟨hJ_sub, hJ_ext, hJ_down, hTetJ_iff, hBasePush⟩

  
  have hPillar2 :
      ∀ (K : CombMan3) (t₁ : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        (let T : Tet3 := (K.pos t₁.1, K.pos t₁.2.1, K.pos t₁.2.2.1, K.pos t₁.2.2.2);
         0 < tetDet T →
         (tetFinset t₁).card = 4 ∧
         Convex ℝ (polyCellSet (tetCell T)) ∧
         polyCellSet (tetCell T) = K.geomMap '' simplexCarrier K.n (tetFinset t₁) ∧
         (∃ B : R3 → (Fin K.n → ℝ),
           Continuous B ∧ ∀ w ∈ simplexCarrier K.n (tetFinset t₁), B (K.geomMap w) = w) ∧
         (∀ w ∈ simplexCarrier K.n (tetFinset t₁),
           K.geomMap w ∈ interior (polyCellSet (tetCell T)) ↔ ∀ u ∈ tetFinset t₁, 0 < w u) ∧
         (∀ u_opp ∈ tetFinset t₁,
           let hp := sd2TetOppHalfspace K.pos t₁ u_opp
           hp ∈ tetCell T ∧ hp.1 ≠ 0 ∧
           ∀ y ∈ polyCellSet (tetCell T),
             (inner ℝ hp.1 y = hp.2 ↔
               y ∈ K.geomMap '' simplexCarrier K.n (tetFinset t₁ \ {u_opp})))) := by
    intro K t₁ T hDet
    have hDet_ne : tetDet T ≠ 0 := ne_of_gt hDet
    have hInner : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
      intro u v
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
      ring
    have hne01 : t₁.1 ≠ t₁.2.1 := by
      intro h
      have h0 : tetDet T = 0 := by
        dsimp only [tetDet, T, det3Vec]; rw [h]; simp only [sub_self, PiLp.zero_apply]; ring
      linarith
    have hne02 : t₁.1 ≠ t₁.2.2.1 := by
      intro h
      have h0 : tetDet T = 0 := by
        dsimp only [tetDet, T, det3Vec]; rw [h]; simp only [sub_self, PiLp.zero_apply]; ring
      linarith
    have hne03 : t₁.1 ≠ t₁.2.2.2 := by
      intro h
      have h0 : tetDet T = 0 := by
        dsimp only [tetDet, T, det3Vec]; rw [h]; simp only [sub_self, PiLp.zero_apply]; ring
      linarith
    have hne12 : t₁.2.1 ≠ t₁.2.2.1 := by
      intro h
      have h0 : tetDet T = 0 := by dsimp only [tetDet, T, det3Vec]; rw [h]; ring
      linarith
    have hne13 : t₁.2.1 ≠ t₁.2.2.2 := by
      intro h
      have h0 : tetDet T = 0 := by dsimp only [tetDet, T, det3Vec]; rw [h]; ring
      linarith
    have hne23 : t₁.2.2.1 ≠ t₁.2.2.2 := by
      intro h
      have h0 : tetDet T = 0 := by dsimp only [tetDet, T, det3Vec]; rw [h]; ring
      linarith
    have hCard4 : (tetFinset t₁).card = 4 := by
      dsimp only [tetFinset]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact hne23
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne12, hne13⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne02, hne03⟩
    let e₁ : R3 := T.2.1 - T.1
    let e₂ : R3 := T.2.2.1 - T.1
    let e₃ : R3 := T.2.2.2 - T.1
    have hn1_e1 : inner ℝ (tetNormal1 T) e₁ = tetDet T := by
      rw [hInner]; dsimp only [e₁]; simp [tetNormal1, crossR3, BraidClosure.mkR3, tetDet, det3Vec]; ring
    have hn1_e2 : inner ℝ (tetNormal1 T) e₂ = 0 := by
      rw [hInner]; dsimp only [e₂]; simp [tetNormal1, crossR3, BraidClosure.mkR3]; ring
    have hn1_e3 : inner ℝ (tetNormal1 T) e₃ = 0 := by
      rw [hInner]; dsimp only [e₃]; simp [tetNormal1, crossR3, BraidClosure.mkR3]; ring
    have hn2_e1 : inner ℝ (tetNormal2 T) e₁ = 0 := by
      rw [hInner]; dsimp only [e₁]; simp [tetNormal2, crossR3, BraidClosure.mkR3]; ring
    have hn2_e2 : inner ℝ (tetNormal2 T) e₂ = tetDet T := by
      rw [hInner]; dsimp only [e₂]; simp [tetNormal2, crossR3, BraidClosure.mkR3, tetDet, det3Vec]; ring
    have hn2_e3 : inner ℝ (tetNormal2 T) e₃ = 0 := by
      rw [hInner]; dsimp only [e₃]; simp [tetNormal2, crossR3, BraidClosure.mkR3]; ring
    have hn3_e1 : inner ℝ (tetNormal3 T) e₁ = 0 := by
      rw [hInner]; dsimp only [e₁]; simp [tetNormal3, crossR3, BraidClosure.mkR3]; ring
    have hn3_e2 : inner ℝ (tetNormal3 T) e₂ = 0 := by
      rw [hInner]; dsimp only [e₂]; simp [tetNormal3, crossR3, BraidClosure.mkR3]; ring
    have hn3_e3 : inner ℝ (tetNormal3 T) e₃ = tetDet T := by
      rw [hInner]; dsimp only [e₃]; simp [tetNormal3, crossR3, BraidClosure.mkR3, tetDet, det3Vec]; ring
    have hn1_ne : -tetNormal1 T ≠ 0 := by
      intro h
      have h0 : tetNormal1 T = 0 := neg_eq_zero.mp h
      rw [h0, inner_zero_left] at hn1_e1; linarith
    have hn2_ne : -tetNormal2 T ≠ 0 := by
      intro h
      have h0 : tetNormal2 T = 0 := neg_eq_zero.mp h
      rw [h0, inner_zero_left] at hn2_e2; linarith
    have hn3_ne : -tetNormal3 T ≠ 0 := by
      intro h
      have h0 : tetNormal3 T = 0 := neg_eq_zero.mp h
      rw [h0, inner_zero_left] at hn3_e3; linarith
    have hn0_ne : tetNormal0 T ≠ 0 := by
      intro h
      have h0 : inner ℝ (tetNormal0 T) e₁ = tetDet T := by
        dsimp only [tetNormal0]; rw [inner_add_left, inner_add_left, hn1_e1, hn2_e1, hn3_e1]; ring
      rw [h, inner_zero_left] at h0; linarith
    have hCramer : ∀ x : R3,
        tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
          tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 = x := by
      intro x
      have hv_coord : ∀ (v : R3) (i : Fin 3),
          inner ℝ (tetNormal1 T) v * e₁ i + inner ℝ (tetNormal2 T) v * e₂ i +
            inner ℝ (tetNormal3 T) v * e₃ i = tetDet T * v i := by
        intro v i
        rw [hInner (tetNormal1 T) v, hInner (tetNormal2 T) v, hInner (tetNormal3 T) v]
        dsimp only [e₁, e₂, e₃]
        fin_cases i <;>
          simp [tetNormal1, tetNormal2, tetNormal3, crossR3, BraidClosure.mkR3, tetDet, det3Vec] <;>
          ring
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tetBary0, tetBary1, tetBary2, tetBary3]
      have hc := hv_coord (x - T.1) i
      dsimp only [e₁, e₂, e₃] at hc
      simp only [PiLp.sub_apply] at hc
      have hdiv : (inner ℝ (tetNormal1 T) (x - T.1) / tetDet T) * (T.2.1 i - T.1 i) +
          (inner ℝ (tetNormal2 T) (x - T.1) / tetDet T) * (T.2.2.1 i - T.1 i) +
          (inner ℝ (tetNormal3 T) (x - T.1) / tetDet T) * (T.2.2.2 i - T.1 i) =
          x i - T.1 i := by
        field_simp [hDet_ne]; linarith
      linarith
    have hSumTet : ∀ {M : Type} [AddCommMonoid M] (f : Fin K.n → M),
        (∀ u : Fin K.n, u ∉ tetFinset t₁ → f u = 0) →
        ∑ u : Fin K.n, f u = f t₁.1 + f t₁.2.1 + f t₁.2.2.1 + f t₁.2.2.2 := by
      intro M _ f hf
      rw [← Finset.sum_subset (Finset.subset_univ (tetFinset t₁)) (fun u _ hu => hf u hu)]
      dsimp only [tetFinset]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · simp only [add_assoc]
      · simp only [Finset.mem_singleton]; exact hne23
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne12, hne13⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne02, hne03⟩
    let B : R3 → (Fin K.n → ℝ) := fun x u =>
      if u = t₁.1 then tetBary0 T x
      else if u = t₁.2.1 then tetBary1 T x
      else if u = t₁.2.2.1 then tetBary2 T x
      else if u = t₁.2.2.2 then tetBary3 T x
      else 0
    have hCont_b1 : Continuous (tetBary1 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hCont_b2 : Continuous (tetBary2 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hCont_b3 : Continuous (tetBary3 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have hCont_b0 : Continuous (tetBary0 T) :=
      ((continuous_const.sub hCont_b1).sub hCont_b2).sub hCont_b3
    have hCont_B : Continuous B := by
      refine continuous_pi (fun u => ?_)
      dsimp only [B]
      split_ifs
      · exact hCont_b0
      · exact hCont_b1
      · exact hCont_b2
      · exact hCont_b3
      · exact continuous_const
    have hB_eval0 : ∀ x : R3, B x t₁.1 = tetBary0 T x := fun x => by simp [B]
    have hB_eval1 : ∀ x : R3, B x t₁.2.1 = tetBary1 T x := fun x => by simp [B, hne01.symm]
    have hB_eval2 : ∀ x : R3, B x t₁.2.2.1 = tetBary2 T x := fun x => by
      simp [B, hne02.symm, hne12.symm]
    have hB_eval3 : ∀ x : R3, B x t₁.2.2.2 = tetBary3 T x := fun x => by
      simp [B, hne03.symm, hne13.symm, hne23.symm]
    have hB_out : ∀ (x : R3) (u : Fin K.n), u ∉ tetFinset t₁ → B x u = 0 := by
      intro x u hu
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [B, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]
    have hB_sum : ∀ x : R3, ∑ u : Fin K.n, B x u = 1 := by
      intro x
      rw [hSumTet (B x) (hB_out x), hB_eval0, hB_eval1, hB_eval2, hB_eval3]
      dsimp only [tetBary0]; ring
    have hB_geom : ∀ x : R3, K.geomMap (B x) = x := by
      intro x
      dsimp only [CombMan3.geomMap]
      rw [hSumTet (fun u => B x u • K.pos u) (fun u hu => by rw [hB_out x u hu, zero_smul])]
      rw [hB_eval0, hB_eval1, hB_eval2, hB_eval3]
      exact hCramer x
    have hB_left : ∀ w ∈ simplexCarrier K.n (tetFinset t₁), B (K.geomMap w) = w := by
      intro w hw
      have hw_sum : w t₁.1 + w t₁.2.1 + w t₁.2.2.1 + w t₁.2.2.2 = 1 := by
        rw [← hSumTet w hw.2.2]; exact hw.2.1
      have hw_geom : K.geomMap w =
          w t₁.1 • T.1 + w t₁.2.1 • T.2.1 + w t₁.2.2.1 • T.2.2.1 + w t₁.2.2.2 • T.2.2.2 := by
        dsimp only [CombMan3.geomMap, T]
        exact hSumTet (fun u => w u • K.pos u) (fun u hu => by rw [hw.2.2 u hu, zero_smul])
      have hw_diff : K.geomMap w - T.1 =
          w t₁.2.1 • e₁ + w t₁.2.2.1 • e₂ + w t₁.2.2.2 • e₃ := by
        rw [hw_geom]
        ext i
        dsimp only [e₁, e₂, e₃]
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith [congrArg (· * T.1 i) hw_sum]
      have hb1 : tetBary1 T (K.geomMap w) = w t₁.2.1 := by
        dsimp only [tetBary1]
        rw [hw_diff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, hn1_e1, hn1_e2, hn1_e3]
        field_simp [hDet_ne]; ring
      have hb2 : tetBary2 T (K.geomMap w) = w t₁.2.2.1 := by
        dsimp only [tetBary2]
        rw [hw_diff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, hn2_e1, hn2_e2, hn2_e3]
        field_simp [hDet_ne]; ring
      have hb3 : tetBary3 T (K.geomMap w) = w t₁.2.2.2 := by
        dsimp only [tetBary3]
        rw [hw_diff, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, hn3_e1, hn3_e2, hn3_e3]
        field_simp [hDet_ne]; ring
      have hb0 : tetBary0 T (K.geomMap w) = w t₁.1 := by
        dsimp only [tetBary0]; rw [hb1, hb2, hb3]; linarith
      funext u
      dsimp only [B]
      split_ifs with h0 h1 h2 h3
      · rw [h0, hb0]
      · rw [h1, hb1]
      · rw [h2, hb2]
      · rw [h3, hb3]
      · symm
        apply hw.2.2 u
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h0, h1, h2, h3⟩
    have hIneq1 : ∀ x : R3,
        (inner ℝ (-tetNormal1 T) x ≤ inner ℝ (-tetNormal1 T) T.1 ↔ 0 ≤ tetBary1 T x) ∧
        (inner ℝ (-tetNormal1 T) x < inner ℝ (-tetNormal1 T) T.1 ↔ 0 < tetBary1 T x) ∧
        (inner ℝ (-tetNormal1 T) x = inner ℝ (-tetNormal1 T) T.1 ↔ tetBary1 T x = 0) := by
      intro x
      have hid : inner ℝ (tetNormal1 T) (x - T.1) = inner ℝ (tetNormal1 T) x - inner ℝ (tetNormal1 T) T.1 :=
        inner_sub_right _ _ _
      simp only [inner_neg_left, tetBary1]
      refine ⟨?_, ?_, ?_⟩
      · rw [div_nonneg_iff]; constructor
        · intro h; left; exact ⟨by linarith, le_of_lt hDet⟩
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
      · rw [div_pos_iff]; constructor
        · intro h; left; exact ⟨by linarith, hDet⟩
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
      · rw [div_eq_zero_iff]; constructor
        · intro h; left; linarith
        · rintro (h | h); · linarith
          · exact False.elim (hDet_ne h)
    have hIneq2 : ∀ x : R3,
        (inner ℝ (-tetNormal2 T) x ≤ inner ℝ (-tetNormal2 T) T.1 ↔ 0 ≤ tetBary2 T x) ∧
        (inner ℝ (-tetNormal2 T) x < inner ℝ (-tetNormal2 T) T.1 ↔ 0 < tetBary2 T x) ∧
        (inner ℝ (-tetNormal2 T) x = inner ℝ (-tetNormal2 T) T.1 ↔ tetBary2 T x = 0) := by
      intro x
      have hid : inner ℝ (tetNormal2 T) (x - T.1) = inner ℝ (tetNormal2 T) x - inner ℝ (tetNormal2 T) T.1 :=
        inner_sub_right _ _ _
      simp only [inner_neg_left, tetBary2]
      refine ⟨?_, ?_, ?_⟩
      · rw [div_nonneg_iff]; constructor
        · intro h; left; exact ⟨by linarith, le_of_lt hDet⟩
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
      · rw [div_pos_iff]; constructor
        · intro h; left; exact ⟨by linarith, hDet⟩
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
      · rw [div_eq_zero_iff]; constructor
        · intro h; left; linarith
        · rintro (h | h); · linarith
          · exact False.elim (hDet_ne h)
    have hIneq3 : ∀ x : R3,
        (inner ℝ (-tetNormal3 T) x ≤ inner ℝ (-tetNormal3 T) T.1 ↔ 0 ≤ tetBary3 T x) ∧
        (inner ℝ (-tetNormal3 T) x < inner ℝ (-tetNormal3 T) T.1 ↔ 0 < tetBary3 T x) ∧
        (inner ℝ (-tetNormal3 T) x = inner ℝ (-tetNormal3 T) T.1 ↔ tetBary3 T x = 0) := by
      intro x
      have hid : inner ℝ (tetNormal3 T) (x - T.1) = inner ℝ (tetNormal3 T) x - inner ℝ (tetNormal3 T) T.1 :=
        inner_sub_right _ _ _
      simp only [inner_neg_left, tetBary3]
      refine ⟨?_, ?_, ?_⟩
      · rw [div_nonneg_iff]; constructor
        · intro h; left; exact ⟨by linarith, le_of_lt hDet⟩
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
      · rw [div_pos_iff]; constructor
        · intro h; left; exact ⟨by linarith, hDet⟩
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
      · rw [div_eq_zero_iff]; constructor
        · intro h; left; linarith
        · rintro (h | h); · linarith
          · exact False.elim (hDet_ne h)
    have hIneq0 : ∀ x : R3,
        (inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T ↔ 0 ≤ tetBary0 T x) ∧
        (inner ℝ (tetNormal0 T) x < inner ℝ (tetNormal0 T) T.1 + tetDet T ↔ 0 < tetBary0 T x) ∧
        (inner ℝ (tetNormal0 T) x = inner ℝ (tetNormal0 T) T.1 + tetDet T ↔ tetBary0 T x = 0) := by
      intro x
      have hid0 : tetBary0 T x =
          (tetDet T - (inner ℝ (tetNormal0 T) x - inner ℝ (tetNormal0 T) T.1)) / tetDet T := by
        dsimp only [tetBary0, tetBary1, tetBary2, tetBary3, tetNormal0]
        have hs : inner ℝ (tetNormal1 T + tetNormal2 T + tetNormal3 T) x -
            inner ℝ (tetNormal1 T + tetNormal2 T + tetNormal3 T) T.1 =
            inner ℝ (tetNormal1 T) (x - T.1) + inner ℝ (tetNormal2 T) (x - T.1) +
              inner ℝ (tetNormal3 T) (x - T.1) := by
          rw [← inner_sub_right, inner_add_left, inner_add_left]
        rw [hs]; field_simp [hDet_ne]; ring
      rw [hid0]
      refine ⟨?_, ?_, ?_⟩
      · rw [div_nonneg_iff]; constructor
        · intro h; left; exact ⟨by linarith, le_of_lt hDet⟩
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
      · rw [div_pos_iff]; constructor
        · intro h; left; exact ⟨by linarith, hDet⟩
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
      · rw [div_eq_zero_iff]; constructor
        · intro h; left; linarith
        · rintro (h | h); · linarith
          · exact False.elim (hDet_ne h)
    have hConv : Convex ℝ (polyCellSet (tetCell T)) := by
      intro x hx y hy a b ha hb hab p hp
      have hxp : inner ℝ p.1 x ≤ p.2 := hx p hp
      have hyp : inner ℝ p.1 y ≤ p.2 := hy p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
          ≤ a * p.2 + b * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left hxp ha) (mul_le_mul_of_nonneg_left hyp hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]
    have hCell_iff : ∀ x : R3, x ∈ polyCellSet (tetCell T) ↔
        0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x := by
      intro x
      simp only [polyCellSet, tetCell, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq]
      rw [(hIneq1 x).1, (hIneq2 x).1, (hIneq3 x).1, (hIneq0 x).1]
      tauto
    have hCell_eq : polyCellSet (tetCell T) = K.geomMap '' simplexCarrier K.n (tetFinset t₁) := by
      ext x
      constructor
      · intro hx
        rcases (hCell_iff x).mp hx with ⟨hb0, hb1, hb2, hb3⟩
        refine ⟨B x, ⟨?_, hB_sum x, hB_out x⟩, hB_geom x⟩
        intro u; dsimp only [B]; split_ifs <;> linarith
      · rintro ⟨w, hw, rfl⟩
        rw [hCell_iff]
        have hBw := hB_left w hw
        have h0 : tetBary0 T (K.geomMap w) = w t₁.1 := by rw [← hB_eval0 (K.geomMap w), hBw]
        have h1 : tetBary1 T (K.geomMap w) = w t₁.2.1 := by rw [← hB_eval1 (K.geomMap w), hBw]
        have h2 : tetBary2 T (K.geomMap w) = w t₁.2.2.1 := by rw [← hB_eval2 (K.geomMap w), hBw]
        have h3 : tetBary3 T (K.geomMap w) = w t₁.2.2.2 := by rw [← hB_eval3 (K.geomMap w), hBw]
        exact ⟨h0 ▸ hw.1 t₁.1, h1 ▸ hw.1 t₁.2.1, h2 ▸ hw.1 t₁.2.2.1, h3 ▸ hw.1 t₁.2.2.2⟩
    have hHalfInt : ∀ (v : R3) (c : ℝ), v ≠ 0 →
        interior {x : R3 | inner ℝ v x ≤ c} = {x : R3 | inner ℝ v x < c} := by
      intro v c hv
      apply Set.Subset.antisymm
      · intro x hx
        rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨ε, hε, hball⟩
        have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let t : ℝ := ε / (2 * ‖v‖)
        have ht_pos : 0 < t := div_pos hε (mul_pos zero_lt_two hnorm)
        let x' : R3 := x + t • v
        have hx'_ball : x' ∈ Metric.ball x ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : x' - x = t • v := by simp [x']
          rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hmul : t * ‖v‖ = ε / 2 := by dsimp only [t]; field_simp [ne_of_gt hnorm]
          linarith
        have hx'_mem : x' ∈ {x : R3 | inner ℝ v x ≤ c} := interior_subset (hball hx'_ball)
        have hx'_le : inner ℝ v x' ≤ c := hx'_mem
        dsimp only [x'] at hx'_le
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hx'_le
        have hpos_term : 0 < t * ‖v‖ ^ 2 := mul_pos ht_pos (pow_pos hnorm 2)
        change inner ℝ v x < c
        linarith
      · have hsub_open : {x : R3 | inner ℝ v x < c} ⊆ {x : R3 | inner ℝ v x ≤ c} := by
          intro z hz
          exact le_of_lt (show inner ℝ v z < c from hz)
        exact interior_maximal hsub_open
          (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
    have hInt_iff : ∀ w ∈ simplexCarrier K.n (tetFinset t₁),
        K.geomMap w ∈ interior (polyCellSet (tetCell T)) ↔ ∀ u ∈ tetFinset t₁, 0 < w u := by
      have hSetEq : polyCellSet (tetCell T) =
          {x : R3 | inner ℝ (-tetNormal1 T) x ≤ inner ℝ (-tetNormal1 T) T.1} ∩
          ({x : R3 | inner ℝ (-tetNormal2 T) x ≤ inner ℝ (-tetNormal2 T) T.1} ∩
           ({x : R3 | inner ℝ (-tetNormal3 T) x ≤ inner ℝ (-tetNormal3 T) T.1} ∩
            {x : R3 | inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T})) := by
        ext x
        simp only [polyCellSet, tetCell, Set.mem_ofPred_eq, Set.mem_inter_iff,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      intro w hw
      rw [hSetEq, interior_inter, interior_inter, interior_inter,
        hHalfInt _ _ hn1_ne, hHalfInt _ _ hn2_ne, hHalfInt _ _ hn3_ne, hHalfInt _ _ hn0_ne]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [(hIneq1 (K.geomMap w)).2.1, (hIneq2 (K.geomMap w)).2.1,
        (hIneq3 (K.geomMap w)).2.1, (hIneq0 (K.geomMap w)).2.1]
      have hBw := hB_left w hw
      have h0 : tetBary0 T (K.geomMap w) = w t₁.1 := by rw [← hB_eval0 (K.geomMap w), hBw]
      have h1 : tetBary1 T (K.geomMap w) = w t₁.2.1 := by rw [← hB_eval1 (K.geomMap w), hBw]
      have h2 : tetBary2 T (K.geomMap w) = w t₁.2.2.1 := by rw [← hB_eval2 (K.geomMap w), hBw]
      have h3 : tetBary3 T (K.geomMap w) = w t₁.2.2.2 := by rw [← hB_eval3 (K.geomMap w), hBw]
      rw [h0, h1, h2, h3]
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      tauto
    have hOpp : ∀ u_opp ∈ tetFinset t₁,
        let hp := sd2TetOppHalfspace K.pos t₁ u_opp
        hp ∈ tetCell T ∧ hp.1 ≠ 0 ∧
        ∀ y ∈ polyCellSet (tetCell T),
          (inner ℝ hp.1 y = hp.2 ↔
            y ∈ K.geomMap '' simplexCarrier K.n (tetFinset t₁ \ {u_opp})) := by
      intro u_opp hu_opp
      have hFaceIff : ∀ y ∈ polyCellSet (tetCell T),
          (B y u_opp = 0 ↔ y ∈ K.geomMap '' simplexCarrier K.n (tetFinset t₁ \ {u_opp})) := by
        intro y hy
        rcases (hCell_iff y).mp hy with ⟨hb0, hb1, hb2, hb3⟩
        constructor
        · intro hBu0
          refine ⟨B y, ⟨?_, hB_sum y, ?_⟩, hB_geom y⟩
          · intro u; dsimp only [B]; split_ifs <;> linarith
          · intro u hu_nface
            by_cases hu_eq : u = u_opp
            · rw [hu_eq, hBu0]
            · apply hB_out y u
              intro hu_tet
              exact hu_nface (Finset.mem_sdiff.mpr ⟨hu_tet, Finset.notMem_singleton.mpr hu_eq⟩)
        · rintro ⟨w', hw', rfl⟩
          have hw'_tet : w' ∈ simplexCarrier K.n (tetFinset t₁) :=
            ⟨hw'.1, hw'.2.1, fun u hu => hw'.2.2 u (fun h => hu (Finset.sdiff_subset h))⟩
          rw [hB_left w' hw'_tet]
          exact hw'.2.2 u_opp (fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self u_opp))
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_opp
      rcases hu_opp with rfl | rfl | rfl | rfl
      · dsimp only [sd2TetOppHalfspace]
        simp only [↓reduceIte]
        refine ⟨by simp [tetCell, T], hn0_ne, fun y hy => ?_⟩
        rw [(hIneq0 y).2.2, ← hB_eval0 y, hFaceIff y hy]
      · dsimp only [sd2TetOppHalfspace]
        simp only [hne01.symm, ↓reduceIte]
        refine ⟨by simp [tetCell, T], hn1_ne, fun y hy => ?_⟩
        rw [(hIneq1 y).2.2, ← hB_eval1 y, hFaceIff y hy]
      · dsimp only [sd2TetOppHalfspace]
        simp only [hne02.symm, hne12.symm, ↓reduceIte]
        refine ⟨by simp [tetCell, T], hn2_ne, fun y hy => ?_⟩
        rw [(hIneq2 y).2.2, ← hB_eval2 y, hFaceIff y hy]
      · dsimp only [sd2TetOppHalfspace]
        simp only [hne03.symm, hne13.symm, hne23.symm, ↓reduceIte]
        refine ⟨by simp [tetCell, T], hn3_ne, fun y hy => ?_⟩
        rw [(hIneq3 y).2.2, ← hB_eval3 y, hFaceIff y hy]
    exact ⟨hCard4, hConv, hCell_eq, ⟨B, hCont_B, hB_left⟩, hInt_iff, hOpp⟩

  
  have hPillar3 :
      ∀ (X : Set R3) (cells : List PolyCell3) (Ψ : R3 → ℝ) (v_dir : R3),
        Convex ℝ X →
        IsPolyCellPartition X cells →
        ContinuousOn Ψ X →
        (∀ H ∈ cells, ∃ (w : R3) (d : ℝ), ∀ y ∈ polyCellSet H, Ψ y = inner ℝ w y + d) →
        (∀ H ∈ cells, (∃ y₀ ∈ polyCellSet H, Ψ y₀ < 1) →
          ∀ w : R3, ∀ d : ℝ, (∀ y ∈ polyCellSet H, Ψ y = inner ℝ w y + d) →
            (3 / 10 : ℝ) ≤ inner ℝ w v_dir) →
        ∀ y₁ ∈ X, ∀ y₂ ∈ X, ∀ s : ℝ, 0 < s → y₂ - y₁ = s • v_dir → Ψ y₁ < 1 → Ψ y₁ < Ψ y₂ := by
    intro X cells Ψ v_dir hConv hPart hCont hAff hSlope y₁ hy₁ y₂ hy₂ s hs hy_diff hy₁_lt1
    classical
    let γ : ℝ → R3 := fun τ => (1 - τ) • y₁ + τ • y₂
    have hCont_γ : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ X := by
      intro τ hτ
      exact hConv hy₁ hy₂ (by linarith [hτ.2]) hτ.1 (by ring)
    have hγ0 : γ 0 = y₁ := by simp [γ]
    have hγ1 : γ 1 = y₂ := by simp [γ]
    have hγ_diff : ∀ a b : ℝ, γ b - γ a = ((b - a) * s) • v_dir := by
      intro a b
      have h1 : γ b - γ a = (b - a) • (y₂ - y₁) := by
        dsimp only [γ]
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [h1, hy_diff, smul_smul]
    let clamp01 : ℝ → ℝ := fun τ => max 0 (min 1 τ)
    have hCont_clamp : Continuous clamp01 :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ τ : ℝ, clamp01 τ ∈ Set.Icc (0 : ℝ) 1 := by
      intro τ
      exact ⟨le_max_left 0 (min 1 τ), max_le zero_le_one (min_le_left 1 τ)⟩
    have hclamp_id : ∀ τ ∈ Set.Icc (0 : ℝ) 1, clamp01 τ = τ := by
      intro τ hτ
      dsimp only [clamp01]
      rw [min_eq_right hτ.2, max_eq_right hτ.1]
    let g : ℝ → ℝ := fun τ => Ψ (γ (clamp01 τ))
    have hCont_g : Continuous g :=
      hCont.comp_continuous (hCont_γ.comp hCont_clamp) (fun τ => hγ_mem _ (hclamp_mem τ))
    have hg_eq : ∀ τ ∈ Set.Icc (0 : ℝ) 1, g τ = Ψ (γ τ) := by
      intro τ hτ
      dsimp only [g]
      rw [hclamp_id τ hτ]
    have hg0 : g 0 = Ψ y₁ := by rw [hg_eq 0 ⟨le_rfl, zero_le_one⟩, hγ0]
    have hg1 : g 1 = Ψ y₂ := by rw [hg_eq 1 ⟨zero_le_one, le_rfl⟩, hγ1]
    by_contra h_not_lt
    have hg1_le0 : g 1 ≤ g 0 := by rw [hg0, hg1]; linarith
    let c' : ℝ := (g 0 + 1) / 2
    have hc'_gt0 : g 0 < c' := by dsimp only [c']; linarith [hg0 ▸ hy₁_lt1]
    have hc'_lt1 : c' < 1 := by dsimp only [c']; linarith [hg0 ▸ hy₁_lt1]
    let Z : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {τ : ℝ | c' ≤ g τ}
    have hComp_Z : IsCompact Z :=
      isCompact_Icc.inter_right (isClosed_le continuous_const hCont_g)
    have hExists_τ₀ : ∃ τ₀ ∈ Set.Ico (0 : ℝ) 1,
        g 1 ≤ g τ₀ ∧ ∀ τ ∈ Set.Icc τ₀ 1, g τ ≤ c' := by
      by_cases hZ : Z.Nonempty
      · obtain ⟨τ₀, hτ₀_Z, hτ₀_max⟩ := hComp_Z.exists_isMaxOn hZ continuous_id.continuousOn
        have hτ₀_Icc : τ₀ ∈ Set.Icc (0 : ℝ) 1 := hτ₀_Z.1
        have hc'_le_τ₀ : c' ≤ g τ₀ := hτ₀_Z.2
        have hτ₀_max' : ∀ τ ∈ Z, τ ≤ τ₀ := isMaxOn_iff.mp hτ₀_max
        have hτ₀_lt1 : τ₀ < 1 := by
          rcases lt_or_eq_of_le hτ₀_Icc.2 with hlt | rfl
          · exact hlt
          · linarith
        have hg_Ioc : ∀ τ ∈ Set.Ioc τ₀ 1, g τ < c' := by
          intro τ hτ
          by_contra hge
          have hge' : c' ≤ g τ := not_lt.mp hge
          have hmemZ : τ ∈ Z := ⟨⟨le_trans hτ₀_Icc.1 (le_of_lt hτ.1), hτ.2⟩, hge'⟩
          linarith [hτ₀_max' τ hmemZ, hτ.1]
        have hg_τ₀_le : g τ₀ ≤ c' := by
          by_contra hgt
          have hgt0 : c' < g τ₀ := not_le.mp hgt
          have hOpen_gt : IsOpen {t : ℝ | c' < g t} := isOpen_lt continuous_const hCont_g
          rcases Metric.isOpen_iff.mp hOpen_gt τ₀ hgt0 with ⟨δ, hδ, hball⟩
          let η : ℝ := min (δ / 2) ((1 - τ₀) / 2)
          have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
          have hη_lt_δ : η < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have hη_le_half : η ≤ (1 - τ₀) / 2 := min_le_right _ _
          let t' : ℝ := τ₀ + η
          have ht'_Ioc : t' ∈ Set.Ioc τ₀ 1 :=
            ⟨by dsimp only [t']; linarith, by dsimp only [t']; linarith⟩
          have ht'_ball : t' ∈ Metric.ball τ₀ δ := by
            rw [Metric.mem_ball, Real.dist_eq]
            have hsub : t' - τ₀ = η := by dsimp only [t']; ring
            rw [hsub, abs_of_pos hη_pos]
            exact hη_lt_δ
          have hgt' : c' < g t' := hball ht'_ball
          linarith [hg_Ioc t' ht'_Ioc]
        refine ⟨τ₀, ⟨hτ₀_Icc.1, hτ₀_lt1⟩, by linarith, ?_⟩
        intro τ hτ
        rcases eq_or_lt_of_le hτ.1 with rfl | hlt
        · exact hg_τ₀_le
        · exact le_of_lt (hg_Ioc τ ⟨hlt, hτ.2⟩)
      · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, hg1_le0, ?_⟩
        intro τ hτ
        by_contra hgt
        exact hZ ⟨τ, hτ, le_of_lt (not_le.mp hgt)⟩
    obtain ⟨τ₀, ⟨hτ₀_0, hτ₀_lt1⟩, hg1_le_τ₀, hg_le_c'⟩ := hExists_τ₀
    let φ : ℝ → ℝ := fun τ => g τ - (1 / 5 : ℝ) * s * τ
    have hCont_φ : Continuous φ :=
      hCont_g.sub ((continuous_const.mul continuous_const).mul continuous_id)
    obtain ⟨τ_star, hτ_star_Icc, hφ_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨τ₀, le_rfl, le_of_lt hτ₀_lt1⟩ hCont_φ.continuousOn
    have hφ_max' : ∀ τ ∈ Set.Icc τ₀ 1, φ τ ≤ φ τ_star := isMaxOn_iff.mp hφ_max
    have hτ_star_eq1 : τ_star = 1 := by
      rcases lt_or_eq_of_le hτ_star_Icc.2 with hlt1 | heq1
      · exfalso
        let τ_seq : ℕ → ℝ := fun n => τ_star + (1 - τ_star) / ((n : ℝ) + 1)
        have hτ_seq_Ioc : ∀ n : ℕ, τ_seq n ∈ Set.Ioc τ_star 1 := by
          intro n
          have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have h1_pos : 0 < 1 - τ_star := by linarith
          refine ⟨?_, ?_⟩
          · dsimp only [τ_seq]; linarith [div_pos h1_pos hn1_pos]
          · dsimp only [τ_seq]; linarith [div_le_self (le_of_lt h1_pos) hn1_ge1]
        have hγ_seq_cell : ∀ n : ℕ, ∃ idx : Fin cells.length,
            γ (τ_seq n) ∈ polyCellSet (cells[idx.val]'idx.isLt) := by
          intro n
          have hIcc : τ_seq n ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨le_trans hτ₀_0 (le_trans hτ_star_Icc.1 (le_of_lt (hτ_seq_Ioc n).1)), (hτ_seq_Ioc n).2⟩
          have hmemX : γ (τ_seq n) ∈ X := hγ_mem (τ_seq n) hIcc
          rw [hPart.2.2] at hmemX
          rcases hmemX with ⟨H, hH_mem, hγH⟩
          rcases List.mem_iff_getElem.mp hH_mem with ⟨i, hi, rfl⟩
          exact ⟨⟨i, hi⟩, hγH⟩
        let idx : ℕ → Fin cells.length := fun n => Classical.choose (hγ_seq_cell n)
        have hidx_spec : ∀ n : ℕ, γ (τ_seq n) ∈ polyCellSet (cells[(idx n).val]'(idx n).isLt) :=
          fun n => Classical.choose_spec (hγ_seq_cell n)
        obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx
        let S_inf : Set ℕ := idx ⁻¹' {i₀}
        have hS_inf : S_inf.Infinite := Set.infinite_coe_iff.mp hi₀_inf
        let H₀ : PolyCell3 := cells[i₀.val]'i₀.isLt
        have hH₀_mem : H₀ ∈ cells := List.getElem_mem _
        have hS_in_H₀ : ∀ n ∈ S_inf, γ (τ_seq n) ∈ polyCellSet H₀ := by
          intro n hn
          have heq : idx n = i₀ := Set.mem_preimage.mp hn
          simpa only [H₀, heq] using hidx_spec n
        have hClosed_H₀ : IsClosed (polyCellSet H₀) := by
          have hEq : polyCellSet H₀ = ⋂ p ∈ H₀, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
            ext x; simp [polyCellSet]
          rw [hEq]
          exact isClosed_biInter
            (fun p _ => isClosed_le (continuous_const.inner continuous_id) continuous_const)
        have hγ_star_H₀ : γ τ_star ∈ polyCellSet H₀ := by
          by_contra hnot
          have hOpen_compl : IsOpen ((γ ⁻¹' polyCellSet H₀)ᶜ) :=
            (hClosed_H₀.preimage hCont_γ).isOpen_compl
          rcases Metric.isOpen_iff.mp hOpen_compl τ_star hnot with ⟨δ, hδ, hball⟩
          obtain ⟨N, hN⟩ := exists_nat_gt ((1 - τ_star) / δ)
          obtain ⟨n, hn_S, hN_lt_n⟩ := hS_inf.exists_gt N
          have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hN_lt_n1 : ((1 - τ_star) / δ) < (n : ℝ) + 1 := by
            have hcast : (N : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hN_lt_n
            linarith
          have hmul : 1 - τ_star < ((n : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hN_lt_n1
          have hdiv_lt : (1 - τ_star) / ((n : ℝ) + 1) < δ := by
            rw [div_lt_iff₀ hn1_pos]; linarith
          have h_in_ball : τ_seq n ∈ Metric.ball τ_star δ := by
            rw [Metric.mem_ball, Real.dist_eq]
            have hsub : τ_seq n - τ_star = (1 - τ_star) / ((n : ℝ) + 1) := by
              dsimp only [τ_seq]; ring
            have hpos : 0 < (1 - τ_star) / ((n : ℝ) + 1) := div_pos (by linarith) hn1_pos
            rw [hsub, abs_of_pos hpos]
            exact hdiv_lt
          exact hball h_in_ball (hS_in_H₀ n hn_S)
        obtain ⟨n₀, hn₀_S⟩ := hS_inf.nonempty
        let τ₁ : ℝ := τ_seq n₀
        have hτ₁_Ioc : τ₁ ∈ Set.Ioc τ_star 1 := hτ_seq_Ioc n₀
        have hτ₁_Icc_τ₀ : τ₁ ∈ Set.Icc τ₀ 1 :=
          ⟨le_trans hτ_star_Icc.1 (le_of_lt hτ₁_Ioc.1), hτ₁_Ioc.2⟩
        have hτ_star_Icc0 : τ_star ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans hτ₀_0 hτ_star_Icc.1, hτ_star_Icc.2⟩
        have hτ₁_Icc0 : τ₁ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans hτ₀_0 hτ₁_Icc_τ₀.1, hτ₁_Icc_τ₀.2⟩
        have hγ₁_H₀ : γ τ₁ ∈ polyCellSet H₀ := hS_in_H₀ n₀ hn₀_S
        have hΨ_star_lt1 : Ψ (γ τ_star) < 1 := by
          rw [← hg_eq τ_star hτ_star_Icc0]
          exact lt_of_le_of_lt (hg_le_c' τ_star hτ_star_Icc) hc'_lt1
        obtain ⟨w_H, d_H, hΨ_H₀⟩ := hAff H₀ hH₀_mem
        have hSlope_H₀ : (3 / 10 : ℝ) ≤ inner ℝ w_H v_dir :=
          hSlope H₀ hH₀_mem ⟨γ τ_star, hγ_star_H₀, hΨ_star_lt1⟩ w_H d_H hΨ_H₀
        have hg_diff : g τ₁ - g τ_star = ((τ₁ - τ_star) * s) * inner ℝ w_H v_dir := by
          rw [hg_eq τ₁ hτ₁_Icc0, hg_eq τ_star hτ_star_Icc0,
            hΨ_H₀ (γ τ₁) hγ₁_H₀, hΨ_H₀ (γ τ_star) hγ_star_H₀]
          have hsub : (inner ℝ w_H (γ τ₁) + d_H) - (inner ℝ w_H (γ τ_star) + d_H) =
              inner ℝ w_H (γ τ₁ - γ τ_star) := by
            rw [inner_sub_right]; ring
          rw [hsub, hγ_diff τ_star τ₁, inner_smul_right]
        have hφ_le : φ τ₁ ≤ φ τ_star := hφ_max' τ₁ hτ₁_Icc_τ₀
        dsimp only [φ] at hφ_le
        have hdt_pos : 0 < τ₁ - τ_star := by linarith [hτ₁_Ioc.1]
        have hds_pos : 0 < (τ₁ - τ_star) * s := mul_pos hdt_pos hs
        have h_ge : ((τ₁ - τ_star) * s) * (3 / 10 : ℝ) ≤ g τ₁ - g τ_star := by
          rw [hg_diff]
          exact mul_le_mul_of_nonneg_left hSlope_H₀ (le_of_lt hds_pos)
        linarith
      · exact heq1
    have hφ0_le1 : φ τ₀ ≤ φ 1 := by
      rw [← hτ_star_eq1]
      exact hφ_max' τ₀ ⟨le_rfl, le_of_lt hτ₀_lt1⟩
    dsimp only [φ] at hφ0_le1
    nlinarith

  
  have hPillar4 :
      ∀ (K₁ : CombMan3) (V_S₁ : Finset (Fin K₁.n))
        (J_sgn : Finset (Finset (Fin K₁.n)))
        (cellsOfTet₁ : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List PolyCell3)
        (Ψ_K : R3 → ℝ) (c_slit : ℝ)
        (stars : List ((Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) ×
                       PolyCell3 × R3 × List R3))
        (S_raw : List AnnTri3),
        0 < c_slit → c_slit < 1 →
        Set.InjOn K₁.geomMap K₁.carrier →
        J_sgn ⊆ combManSimps K₁ →
        (∀ F ∈ J_sgn, (F ∩ V_S₁).Nonempty ∧ (F \ V_S₁).Nonempty) →
        (∀ F ∈ J_sgn, ∀ F' : Finset (Fin K₁.n),
          F' ⊆ F → (F' ∩ V_S₁).Nonempty → (F' \ V_S₁).Nonempty → F' ∈ J_sgn) →
        (∀ t₁ ∈ K₁.tets, tetFinset t₁ ∈ J_sgn →
          let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
          (tetFinset t₁).card = 4 ∧
          polyCellSet (tetCell T) = K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) ∧
          (∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
            K₁.geomMap w ∈ interior (polyCellSet (tetCell T)) ↔ ∀ u ∈ tetFinset t₁, 0 < w u) ∧
          IsPolyCellPartition (polyCellSet (tetCell T)) (cellsOfTet₁ t₁) ∧
          (∀ q₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁), Ψ_K q₀ = 0) ∧
          (∀ q₁ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ V_S₁), Ψ_K q₁ = 1)) →
        S_raw = stars.flatMap (fun s => pullbackStarTris s.2.2.1 s.2.2.2) →
        (∀ s ∈ stars,
          s.1 ∈ K₁.tets ∧ tetFinset s.1 ∈ J_sgn ∧ s.2.1 ∈ cellsOfTet₁ s.1 ∧
          ∃ (w_H : R3) (d_H : ℝ),
            (∀ y ∈ polyCellSet s.2.1, Ψ_K y = inner ℝ w_H y + d_H) ∧
            IsSlicePolygonStar s.2.1 w_H (c_slit - d_H) 1 s.2.2.1 s.2.2.2) →
        ∃ (minSimpV : R3 → Finset (Fin K₁.n))
          (minSimpE : Finset R3 → Finset (Fin K₁.n))
          (minSimpT : AnnTri3 → Finset (Fin K₁.n)),
          (∀ v ∈ sd2AnnVertFinset S_raw,
            Ψ_K v = c_slit ∧ minSimpV v ∈ J_sgn ∧
            ∀ F ∈ combManSimps K₁, v ∈ K₁.geomMap '' simplexCarrier K₁.n F ↔ minSimpV v ⊆ F) ∧
          (∀ e ∈ annUndirEdges S_raw,
            minSimpE e = e.biUnion minSimpV ∧ minSimpE e ∈ J_sgn ∧
            ∀ F ∈ combManSimps K₁, (e : Set R3) ⊆ K₁.geomMap '' simplexCarrier K₁.n F ↔ minSimpE e ⊆ F) ∧
          (∀ t ∈ sd2AnnTriFinset S_raw,
            minSimpT t = minSimpV t.1 ∪ minSimpV t.2.1 ∪ minSimpV t.2.2 ∧
            (minSimpT t).card = 4 ∧ minSimpT t ∈ J_sgn ∧
            ∀ F ∈ combManSimps K₁,
              ({t.1, t.2.1, t.2.2} : Set R3) ⊆ K₁.geomMap '' simplexCarrier K₁.n F ↔ minSimpT t ⊆ F) ∧
          (∀ s ∈ stars, ∀ t ∈ pullbackStarTris s.2.2.1 s.2.2.2,
            minSimpV s.2.2.1 = tetFinset s.1 ∧ minSimpT t = tetFinset s.1) := by
    intro K₁ V_S₁ J_sgn cellsOfTet₁ Ψ_K c_slit stars S_raw
      hc_pos hc_lt1 hInj_K₁ hJ_sub hJ_nonempty hJ_down hTet_geom hSraw_eq hStars_mem
    classical
    let minSimpV : R3 → Finset (Fin K₁.n) := fun y =>
      if hy : y ∈ K₁.geomMap '' K₁.carrier then
        Finset.univ.filter (fun u => 0 < (Classical.choose hy) u)
      else ∅
    let minSimpE : Finset R3 → Finset (Fin K₁.n) := fun e => e.biUnion minSimpV
    let minSimpT : AnnTri3 → Finset (Fin K₁.n) := fun t =>
      minSimpV t.1 ∪ minSimpV t.2.1 ∪ minSimpV t.2.2
    have hSimpCar_sub : ∀ F ∈ combManSimps K₁, simplexCarrier K₁.n F ⊆ K₁.carrier := by
      intro F hF w hw
      simp only [combManSimps, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_erase,
        Finset.mem_powerset] at hF
      rcases hF with ⟨t₁, ht₁, _, hF_sub⟩
      exact ⟨t₁, ht₁, hw.1, hw.2.1, fun i hi => hw.2.2 i (fun h => hi (hF_sub h))⟩
    have hMinV_eq : ∀ {w : Fin K₁.n → ℝ}, w ∈ K₁.carrier →
        minSimpV (K₁.geomMap w) = Finset.univ.filter (fun u => 0 < w u) := by
      intro w hw
      have hy : K₁.geomMap w ∈ K₁.geomMap '' K₁.carrier := ⟨w, hw, rfl⟩
      dsimp only [minSimpV]
      simp only [hy, ↓reduceDIte]
      have hch := Classical.choose_spec hy
      have heq : Classical.choose hy = w := hInj_K₁ hch.1 hw hch.2
      rw [heq]
    have hMinV_iff : ∀ {y : R3}, y ∈ K₁.geomMap '' K₁.carrier →
        ∀ F ∈ combManSimps K₁, y ∈ K₁.geomMap '' simplexCarrier K₁.n F ↔ minSimpV y ⊆ F := by
      rintro _ ⟨w, hw, rfl⟩ F hF
      rw [hMinV_eq hw]
      constructor
      · rintro ⟨w_F, hw_F, hgeom⟩
        have heq : w_F = w := hInj_K₁ (hSimpCar_sub F hF hw_F) hw hgeom
        subst heq
        intro u hu
        have hpos : 0 < w_F u := (Finset.mem_filter.mp hu).2
        by_contra hu_nF
        linarith [hw_F.2.2 u hu_nF]
      · intro hsub
        rcases hw with ⟨_, _, hw_tet⟩
        refine ⟨w, ⟨hw_tet.1, hw_tet.2.1, ?_⟩, rfl⟩
        intro u hu_nF
        have hnot_pos : ¬ (0 < w u) := by
          intro hpos
          exact hu_nF (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpos⟩))
        linarith [hw_tet.1 u]
    have hVertJ : ∀ {v : R3} {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
        t₁ ∈ K₁.tets → tetFinset t₁ ∈ J_sgn →
        v ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) →
        Ψ_K v = c_slit →
        minSimpV v ⊆ tetFinset t₁ ∧ minSimpV v ∈ J_sgn ∧ v ∈ K₁.geomMap '' K₁.carrier := by
      intro v t₁ ht₁ hTetJ hv_tet hΨ_v
      rcases hTet_geom t₁ ht₁ hTetJ with ⟨_, _, _, _, hΨ0, hΨ1⟩
      rcases hv_tet with ⟨w_v, hw_v, rfl⟩
      have hw_car : w_v ∈ K₁.carrier := ⟨t₁, ht₁, hw_v⟩
      have hsub_tet : minSimpV (K₁.geomMap w_v) ⊆ tetFinset t₁ :=
        (hMinV_iff ⟨w_v, hw_car, rfl⟩ (tetFinset t₁) (hJ_sub hTetJ)).mp ⟨w_v, hw_v, rfl⟩
      have hFA : (minSimpV (K₁.geomMap w_v) ∩ V_S₁).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hw_diff : w_v ∈ simplexCarrier K₁.n (tetFinset t₁ \ V_S₁) := by
          refine ⟨hw_v.1, hw_v.2.1, ?_⟩
          intro u hu_ndiff
          by_cases hu_tet : u ∈ tetFinset t₁
          · have hu_VS1 : u ∈ V_S₁ := by
              by_contra hu_nVS1
              exact hu_ndiff (Finset.mem_sdiff.mpr ⟨hu_tet, hu_nVS1⟩)
            have hnot_pos : ¬ (0 < w_v u) := by
              intro hpos
              have hu_min : u ∈ minSimpV (K₁.geomMap w_v) := by
                rw [hMinV_eq hw_car]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpos⟩
              have hu_inter : u ∈ minSimpV (K₁.geomMap w_v) ∩ V_S₁ :=
                Finset.mem_inter.mpr ⟨hu_min, hu_VS1⟩
              rw [hempty] at hu_inter
              exact Finset.notMem_empty u hu_inter
            linarith [hw_v.1 u]
          · exact hw_v.2.2 u hu_tet
        have h1 : Ψ_K (K₁.geomMap w_v) = 1 := hΨ1 _ ⟨w_v, hw_diff, rfl⟩
        linarith
      have hFB : (minSimpV (K₁.geomMap w_v) \ V_S₁).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hw_inter : w_v ∈ simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁) := by
          refine ⟨hw_v.1, hw_v.2.1, ?_⟩
          intro u hu_ninter
          by_cases hu_tet : u ∈ tetFinset t₁
          · have hu_nVS1 : u ∉ V_S₁ := fun h => hu_ninter (Finset.mem_inter.mpr ⟨hu_tet, h⟩)
            have hnot_pos : ¬ (0 < w_v u) := by
              intro hpos
              have hu_min : u ∈ minSimpV (K₁.geomMap w_v) := by
                rw [hMinV_eq hw_car]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpos⟩
              have hu_sdiff : u ∈ minSimpV (K₁.geomMap w_v) \ V_S₁ :=
                Finset.mem_sdiff.mpr ⟨hu_min, hu_nVS1⟩
              rw [hempty] at hu_sdiff
              exact Finset.notMem_empty u hu_sdiff
            linarith [hw_v.1 u]
          · exact hw_v.2.2 u hu_tet
        have h0 : Ψ_K (K₁.geomMap w_v) = 0 := hΨ0 _ ⟨w_v, hw_inter, rfl⟩
        linarith
      exact ⟨hsub_tet, hJ_down (tetFinset t₁) hTetJ _ hsub_tet hFA hFB, ⟨w_v, hw_car, rfl⟩⟩
    have hStarPt : ∀ s ∈ stars,
        (s.2.2.1 ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset s.1) ∧
         Ψ_K s.2.2.1 = c_slit ∧
         minSimpV s.2.2.1 = tetFinset s.1) ∧
        (∀ q ∈ s.2.2.2,
          q ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset s.1) ∧
          Ψ_K q = c_slit ∧
          minSimpV q ⊆ tetFinset s.1) := by
      intro s hs
      obtain ⟨ht₁, hTetJ, hH_mem, w_H, d_H, hΨ_aff, hStar⟩ := hStars_mem s hs
      rcases hTet_geom s.1 ht₁ hTetJ with ⟨_, hCell_eq, hInt_iff, hPart, _, _⟩
      have hH_sub : polyCellSet s.2.1 ⊆ polyCellSet
          (tetCell (K₁.pos s.1.1, K₁.pos s.1.2.1, K₁.pos s.1.2.2.1, K₁.pos s.1.2.2.2)) := by
        intro y hy
        rw [hPart.2.2]
        exact ⟨s.2.1, hH_mem, hy⟩
      have hb_int_H : s.2.2.1 ∈ interior (polyCellSet s.2.1) := hStar.2.2.1
      have hb_H : s.2.2.1 ∈ polyCellSet s.2.1 := interior_subset hb_int_H
      have hb_int_T : s.2.2.1 ∈ interior (polyCellSet
          (tetCell (K₁.pos s.1.1, K₁.pos s.1.2.1, K₁.pos s.1.2.2.1, K₁.pos s.1.2.2.2))) :=
        interior_mono hH_sub hb_int_H
      have hb_tet : s.2.2.1 ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset s.1) := by
        rw [← hCell_eq]
        exact hH_sub hb_H
      have hb_Ψ : Ψ_K s.2.2.1 = c_slit := by
        rw [hΨ_aff s.2.2.1 hb_H, hStar.2.2.2.1]; ring
      have hb_min : minSimpV s.2.2.1 = tetFinset s.1 := by
        rcases hb_tet with ⟨w_b, hw_b, hgeom_b⟩
        have hw_car : w_b ∈ K₁.carrier := ⟨s.1, ht₁, hw_b⟩
        rw [← hgeom_b] at hb_int_T ⊢
        have hpos_all : ∀ u ∈ tetFinset s.1, 0 < w_b u := (hInt_iff w_b hw_b).mp hb_int_T
        rw [hMinV_eq hw_car]
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hpos
          by_contra hu_ntet
          linarith [hw_b.2.2 u hu_ntet]
        · exact fun hu => hpos_all u hu
      refine ⟨⟨hb_tet, hb_Ψ, hb_min⟩, ?_⟩
      intro q hq
      have hq_PH := (hStar.2.2.2.2.1 q hq).1
      have hq_H : q ∈ polyCellSet s.2.1 := hq_PH.1
      have hq_tet : q ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset s.1) := by
        rw [← hCell_eq]; exact hH_sub hq_H
      have hq_Ψ : Ψ_K q = c_slit := by
        rw [hΨ_aff q hq_H, hq_PH.2]; ring
      have hq_sub : minSimpV q ⊆ tetFinset s.1 :=
        (hVertJ ht₁ hTetJ hq_tet hq_Ψ).1
      exact ⟨hq_tet, hq_Ψ, hq_sub⟩
    have hTriMem : ∀ s ∈ stars, ∀ t ∈ pullbackStarTris s.2.2.1 s.2.2.2,
        t.1 = s.2.2.1 ∧ t.2.1 ∈ s.2.2.2 ∧ t.2.2 ∈ s.2.2.2 := by
      intro s _ t ht
      simp only [pullbackStarTris, List.mem_map, List.mem_finRange, true_and] at ht
      rcases ht with ⟨j, rfl⟩
      exact ⟨rfl, List.getElem_mem _, List.getElem_mem _⟩
    have hStarTriEq : ∀ s ∈ stars, ∀ t ∈ pullbackStarTris s.2.2.1 s.2.2.2,
        minSimpV s.2.2.1 = tetFinset s.1 ∧ minSimpT t = tetFinset s.1 := by
      intro s hs t ht
      rcases hStarPt s hs with ⟨⟨_, _, hb_min⟩, hqs⟩
      rcases hTriMem s hs t ht with ⟨ht1, ht21, ht22⟩
      refine ⟨hb_min, ?_⟩
      dsimp only [minSimpT]
      rw [ht1, hb_min]
      apply Finset.Subset.antisymm
      · exact Finset.union_subset
          (Finset.union_subset Finset.Subset.rfl (hqs t.2.1 ht21).2.2)
          (hqs t.2.2 ht22).2.2
      · exact Finset.subset_union_left.trans Finset.subset_union_left
    have hVertConj : ∀ v ∈ sd2AnnVertFinset S_raw,
        Ψ_K v = c_slit ∧ minSimpV v ∈ J_sgn ∧
        ∀ F ∈ combManSimps K₁, v ∈ K₁.geomMap '' simplexCarrier K₁.n F ↔ minSimpV v ⊆ F := by
      intro v hv
      have hv_list : v ∈ S_raw.flatMap (fun t => [t.1, t.2.1, t.2.2]) := by
        simpa only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup] using hv
      rw [List.mem_flatMap] at hv_list
      rcases hv_list with ⟨t, ht_Sraw, hv_t⟩
      rw [hSraw_eq, List.mem_flatMap] at ht_Sraw
      rcases ht_Sraw with ⟨s, hs, ht_pb⟩
      obtain ⟨ht₁, hTetJ, _, _⟩ := hStars_mem s hs
      rcases hStarPt s hs with ⟨⟨hb_tet, hb_Ψ, _⟩, hqs⟩
      rcases hTriMem s hs t ht_pb with ⟨ht1, ht21, ht22⟩
      have hv_tet_Ψ : v ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset s.1) ∧ Ψ_K v = c_slit := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_t
        rcases hv_t with rfl | rfl | rfl
        · rw [ht1]; exact ⟨hb_tet, hb_Ψ⟩
        · exact ⟨(hqs t.2.1 ht21).1, (hqs t.2.1 ht21).2.1⟩
        · exact ⟨(hqs t.2.2 ht22).1, (hqs t.2.2 ht22).2.1⟩
      rcases hVertJ ht₁ hTetJ hv_tet_Ψ.1 hv_tet_Ψ.2 with ⟨_, hv_J, hv_car⟩
      exact ⟨hv_tet_Ψ.2, hv_J, hMinV_iff hv_car⟩
    have hTriVertIn : ∀ t ∈ S_raw,
        t.1 ∈ sd2AnnVertFinset S_raw ∧ t.2.1 ∈ sd2AnnVertFinset S_raw ∧ t.2.2 ∈ sd2AnnVertFinset S_raw := by
      intro t ht
      have hmem : ∀ v ∈ [t.1, t.2.1, t.2.2], v ∈ sd2AnnVertFinset S_raw := by
        intro v hv
        simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup, List.mem_flatMap]
        exact ⟨t, ht, hv⟩
      exact ⟨hmem t.1 (by simp), hmem t.2.1 (by simp), hmem t.2.2 (by simp)⟩
    have hEdgeConj : ∀ e ∈ annUndirEdges S_raw,
        minSimpE e = e.biUnion minSimpV ∧ minSimpE e ∈ J_sgn ∧
        ∀ F ∈ combManSimps K₁, (e : Set R3) ⊆ K₁.geomMap '' simplexCarrier K₁.n F ↔ minSimpE e ⊆ F := by
      intro e he
      have he_dir : ∃ d ∈ annDirEdges S_raw, ({d.1, d.2} : Finset R3) = e := by
        simpa only [annUndirEdges, Finset.mem_image, List.mem_toFinset] using he
      rcases he_dir with ⟨d, hd_dir, he_eq⟩
      simp only [annDirEdges, List.mem_flatMap] at hd_dir
      rcases hd_dir with ⟨t, ht_Sraw, hd_t⟩
      rcases hTriVertIn t ht_Sraw with ⟨hv1, hv2, hv3⟩
      have ht_Sraw' := ht_Sraw
      rw [hSraw_eq, List.mem_flatMap] at ht_Sraw'
      rcases ht_Sraw' with ⟨s, hs, ht_pb⟩
      obtain ⟨_, hTetJ, _, _⟩ := hStars_mem s hs
      rcases hStarPt s hs with ⟨⟨_, _, hb_min⟩, hqs⟩
      rcases hTriMem s hs t ht_pb with ⟨ht1, ht21, ht22⟩
      have ht_subs : minSimpV t.1 ⊆ tetFinset s.1 ∧
          minSimpV t.2.1 ⊆ tetFinset s.1 ∧ minSimpV t.2.2 ⊆ tetFinset s.1 :=
        ⟨by rw [ht1, hb_min], (hqs t.2.1 ht21).2.2, (hqs t.2.2 ht22).2.2⟩
      have hd_props : d.1 ∈ sd2AnnVertFinset S_raw ∧ d.2 ∈ sd2AnnVertFinset S_raw ∧
          minSimpV d.1 ⊆ tetFinset s.1 ∧ minSimpV d.2 ⊆ tetFinset s.1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_t
        rcases hd_t with rfl | rfl | rfl
        · exact ⟨hv1, hv2, ht_subs.1, ht_subs.2.1⟩
        · exact ⟨hv2, hv3, ht_subs.2.1, ht_subs.2.2⟩
        · exact ⟨hv3, hv1, ht_subs.2.2, ht_subs.1⟩
      have he_mem_verts : ∀ v ∈ e, v ∈ sd2AnnVertFinset S_raw ∧ minSimpV v ⊆ tetFinset s.1 := by
        intro v hv_e
        rw [← he_eq] at hv_e
        rcases Finset.mem_insert.mp hv_e with rfl | hv_s
        · exact ⟨hd_props.1, hd_props.2.2.1⟩
        · rw [Finset.mem_singleton.mp hv_s]
          exact ⟨hd_props.2.1, hd_props.2.2.2⟩
      have hE_sub : minSimpE e ⊆ tetFinset s.1 :=
        Finset.biUnion_subset.mpr (fun v hv_e => (he_mem_verts v hv_e).2)
      have hd1_in_e : d.1 ∈ e := by rw [← he_eq]; exact Finset.mem_insert_self d.1 {d.2}
      have hd1_sub_E : minSimpV d.1 ⊆ minSimpE e := Finset.subset_biUnion_of_mem minSimpV hd1_in_e
      have hd1_J : minSimpV d.1 ∈ J_sgn := (hVertConj d.1 hd_props.1).2.1
      have hd1_J' : (minSimpV d.1 ∩ V_S₁).Nonempty ∧ (minSimpV d.1 \ V_S₁).Nonempty :=
        hJ_nonempty _ hd1_J
      refine ⟨rfl, hJ_down (tetFinset s.1) hTetJ (minSimpE e) hE_sub
        (hd1_J'.1.mono (Finset.inter_subset_inter_right hd1_sub_E))
        (hd1_J'.2.mono (Finset.sdiff_subset_sdiff hd1_sub_E Finset.Subset.rfl)), ?_⟩
      intro F hF
      rw [Finset.biUnion_subset]
      constructor
      · intro hsub_set v hv_e
        exact ((hVertConj v (he_mem_verts v hv_e).1).2.2 F hF).mp (hsub_set hv_e)
      · intro hsub_F v hv_e
        exact ((hVertConj v (he_mem_verts v hv_e).1).2.2 F hF).mpr (hsub_F v hv_e)
    have hTriConj : ∀ t ∈ sd2AnnTriFinset S_raw,
        minSimpT t = minSimpV t.1 ∪ minSimpV t.2.1 ∪ minSimpV t.2.2 ∧
        (minSimpT t).card = 4 ∧ minSimpT t ∈ J_sgn ∧
        ∀ F ∈ combManSimps K₁,
          ({t.1, t.2.1, t.2.2} : Set R3) ⊆ K₁.geomMap '' simplexCarrier K₁.n F ↔ minSimpT t ⊆ F := by
      intro t ht
      have ht_Sraw : t ∈ S_raw := by simpa only [sd2AnnTriFinset, List.mem_toFinset] using ht
      rcases hTriVertIn t ht_Sraw with ⟨hv1, hv2, hv3⟩
      rw [hSraw_eq, List.mem_flatMap] at ht_Sraw
      rcases ht_Sraw with ⟨s, hs, ht_pb⟩
      obtain ⟨ht₁, hTetJ, _, _⟩ := hStars_mem s hs
      have hT_eq : minSimpT t = tetFinset s.1 := (hStarTriEq s hs t ht_pb).2
      have hCard4 : (tetFinset s.1).card = 4 := (hTet_geom s.1 ht₁ hTetJ).1
      refine ⟨rfl, by rw [hT_eq, hCard4], hT_eq ▸ hTetJ, ?_⟩
      intro F hF
      dsimp only [minSimpT]
      rw [Finset.union_subset_iff, Finset.union_subset_iff,
        ← (hVertConj t.1 hv1).2.2 F hF,
        ← (hVertConj t.2.1 hv2).2.2 F hF,
        ← (hVertConj t.2.2 hv3).2.2 F hF]
      constructor
      · intro hsub
        exact ⟨⟨hsub (by simp), hsub (by simp)⟩, hsub (by simp)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩ x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
    exact ⟨minSimpV, minSimpE, minSimpT, hVertConj, hEdgeConj, hTriConj, hStarTriEq⟩

  
  intro h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
    c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
    cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁
    sgn S_raw
    _hPA_step _hδ_pos _hr₀ _hμ_pos _hδ_μ _hℓa _hℓab _hℓb1 _hℓ12 _hsgn
    hCore hStar
  intro K₁ eV₁ V_S₁ J_sgn
  rcases hCore with ⟨_hc_shell, hc_slit, _hη₀, _hc_η, _hR_box, _hYm, _hε_top, _hε_bot,
    _hLoc_K0, _hInj_K0, _hImg_K0, _hBdry_K0, _hOld_K0, _hSimpBdry_K0,
    hLoc_K1, hInj_K1, hImg_K1, _hBdry_K1, _hVS0_v, _hVS0_b, hVS0_full,
    _hOri_S0, _hCar_S0, _hChi_S0, _hTri_S0, _hSide_S0, _hSide_pm, hSide_mono,
    _hLk_VS0, _hCol_VS1, _hCont_f2, hf2_bary, _hΨ_form, hCont_Ψ, hBounds_Ψ, hZero_Ψ,
    _hCap_Ψ, _hInv_col, _hSlit_bdry, _hFwd_col, _hCont_bic, _hAbs_bic, _hBic_tet,
    hCellsCore_eq, _hPart_W, hTet1_props, hCell_props, _hRest⟩
  rcases hStar with ⟨hOri_Sraw, stars, hStars_nd, hSraw_eq, hStars_iff, hStars_slice⟩
  have hc_pos : 0 < c_slit := by linarith [hc_slit.1]
  have hc_lt1 : c_slit < 1 := by linarith [hc_slit.2]
  obtain ⟨hJ_sub, hJ_ext, hJ_down, hTetJ_iff, hBasePush⟩ :=
    hPillar1 K₀ V_S₀ sideOfSimp sgn hSide_mono
  have hΨ0_bridge : ∀ t₁ ∈ K₁.tets,
      ∀ q₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁), Ψ_K q₀ = 0 := by
    intro t₁ ht₁ q₀ hq₀
    obtain ⟨s_max, hs_max_simps, hs_max_sub, hq₀_base⟩ := hBasePush t₁ ht₁ q₀ hq₀
    have hq₀_Fcore := ((hVS0_full s_max hs_max_simps).mp hs_max_sub) hq₀_base
    have hq₀_Wcore : q₀ ∈ K₁.geomMap '' K₁.carrier := by
      rcases hq₀ with ⟨w₀, hw₀, rfl⟩
      refine ⟨w₀, ⟨t₁, ht₁, hw₀.1, hw₀.2.1,
        fun u hu => hw₀.2.2 u (fun h => hu (Finset.inter_subset_left h))⟩, rfl⟩
    rw [hImg_K1] at hq₀_Wcore
    exact (hZero_Ψ q₀ hq₀_Wcore).mpr hq₀_Fcore
  have hΨ1_bridge : ∀ t₁ ∈ K₁.tets,
      ∀ q₁ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ V_S₁), Ψ_K q₁ = 1 := by
    intro t₁ ht₁ q₁ hq₁
    rcases hq₁ with ⟨w₁, hw₁, rfl⟩
    have hw₁_car : w₁ ∈ K₁.carrier :=
      ⟨t₁, ht₁, hw₁.1, hw₁.2.1, fun u hu => hw₁.2.2 u (fun h => hu (Finset.sdiff_subset h))⟩
    have hq₁_Wcore : K₁.geomMap w₁ ∈ K₁.geomMap '' K₁.carrier := ⟨w₁, hw₁_car, rfl⟩
    rw [hImg_K1] at hq₁_Wcore
    have hf2_eq1 : f₂_fn (K₁.geomMap w₁) = 1 := by
      rw [hf2_bary w₁ hw₁_car]
      have hsub_sdiff : tetFinset t₁ \ V_S₁ ⊆ Finset.univ \ V_S₁ :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
      rw [Finset.sum_subset (Finset.subset_univ (Finset.univ \ V_S₁))
        (fun u _ hu_out => hw₁.2.2 u (fun h => hu_out (hsub_sdiff h)))]
      exact hw₁.2.1
    have hb := hBounds_Ψ (K₁.geomMap w₁) hq₁_Wcore
    linarith [hb.2.1, hb.2.2]
  have hStars_iff_J : ∀ t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n, ∀ H : PolyCell3,
      (t₁, H) ∈ stars.map (fun s => (s.1, s.2.1)) ↔
        t₁ ∈ K₁.tets ∧ tetFinset t₁ ∈ J_sgn ∧ H ∈ cellsOfTet₁ t₁ ∧
        {y : R3 | y ∈ polyCellSet H ∧ Ψ_K y = c_slit}.Nonempty := by
    intro t₁ H
    rw [hStars_iff t₁ H]
    constructor
    · rintro ⟨ht₁, hA, hB, hSgn, hH, hNe⟩
      exact ⟨ht₁, ((hTetJ_iff t₁).mp ⟨ht₁, hA, hB, hSgn⟩).2, hH, hNe⟩
    · rintro ⟨ht₁, hJ, hH, hNe⟩
      rcases (hTetJ_iff t₁).mpr ⟨ht₁, hJ⟩ with ⟨_, hA, hB, hSgn⟩
      exact ⟨ht₁, hA, hB, hSgn, hH, hNe⟩
  have hTet_for_s4 : ∀ t₁ ∈ K₁.tets, tetFinset t₁ ∈ J_sgn →
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      (tetFinset t₁).card = 4 ∧
      polyCellSet (tetCell T) = K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) ∧
      (∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
        K₁.geomMap w ∈ interior (polyCellSet (tetCell T)) ↔ ∀ u ∈ tetFinset t₁, 0 < w u) ∧
      IsPolyCellPartition (polyCellSet (tetCell T)) (cellsOfTet₁ t₁) ∧
      (∀ q₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁), Ψ_K q₀ = 0) ∧
      (∀ q₁ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ V_S₁), Ψ_K q₁ = 1) := by
    intro t₁ ht₁ _
    have htp := hTet1_props t₁ ht₁
    obtain ⟨hCard4, _, hCell_eq, _, hInt_iff, _⟩ := hPillar2 K₁ t₁ htp.1
    exact ⟨hCard4, hCell_eq, hInt_iff, htp.2.2.2.1, hΨ0_bridge t₁ ht₁, hΨ1_bridge t₁ ht₁⟩
  have hStars_for_s4 : ∀ s ∈ stars,
      s.1 ∈ K₁.tets ∧ tetFinset s.1 ∈ J_sgn ∧ s.2.1 ∈ cellsOfTet₁ s.1 ∧
      ∃ (w_H : R3) (d_H : ℝ),
        (∀ y ∈ polyCellSet s.2.1, Ψ_K y = inner ℝ w_H y + d_H) ∧
        IsSlicePolygonStar s.2.1 w_H (c_slit - d_H) 1 s.2.2.1 s.2.2.2 := by
    intro s hs
    have hmem_map : (s.1, s.2.1) ∈ stars.map (fun r => (r.1, r.2.1)) :=
      List.mem_map_of_mem hs
    rcases (hStars_iff_J s.1 s.2.1).mp hmem_map with ⟨ht₁, hTetJ, hH_mem, _⟩
    exact ⟨ht₁, hTetJ, hH_mem, hStars_slice s hs⟩
  obtain ⟨minSimpV, minSimpE, minSimpT, hVertConj, hEdgeConj, hTriConj, hStarTriEq⟩ :=
    hPillar4 K₁ V_S₁ J_sgn cellsOfTet₁ Ψ_K c_slit stars S_raw
      hc_pos hc_lt1 hInj_K1 hJ_sub
      (fun F hF => ⟨(hJ_ext F hF).1, (hJ_ext F hF).2.1⟩)
      hJ_down hTet_for_s4 hSraw_eq hStars_for_s4
  have hCont_Ψ_car : ContinuousOn Ψ_K (K₁.geomMap '' K₁.carrier) := by
    rw [hImg_K1]
    exact hCont_Ψ
  refine ⟨stars, minSimpV, minSimpE, minSimpT,
    hc_pos, hc_lt1, hOri_Sraw, hLoc_K1.2.1, hInj_K1, hCont_Ψ_car,
    hJ_sub, hJ_ext, hJ_down, ?_,
    hStars_nd, hSraw_eq, hStars_iff_J, hStars_slice,
    hVertConj, hEdgeConj, hTriConj, hStarTriEq⟩
  intro t₁ ht₁ _
  let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
  have htp := hTet1_props t₁ ht₁
  obtain ⟨hCard4, hConvT, hCell_eq, hB_ex, hInt_iff, hOpp⟩ := hPillar2 K₁ t₁ htp.1
  have hCont_Ψ_T : ContinuousOn Ψ_K (polyCellSet (tetCell T)) := by
    refine hCont_Ψ_car.mono ?_
    rw [hCell_eq]
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, ⟨t₁, ht₁, hw⟩, rfl⟩
  have hAff_T : ∀ H ∈ cellsOfTet₁ t₁,
      ∃ (w : R3) (d : ℝ), ∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d := by
    intro H hH
    have hH_core : H ∈ cells_core := by
      rw [hCellsCore_eq, List.mem_flatMap]
      exact ⟨t₁, ht₁, hH⟩
    exact (hCell_props H hH_core).2.2.2.2.1
  refine ⟨hCard4, htp.1, hCell_eq, hB_ex, hInt_iff, hOpp, htp.2.2.2.1,
    hΨ0_bridge t₁ ht₁, hΨ1_bridge t₁ ht₁, htp.2.2.2.2.2, ?_⟩
  intro q₀ hq₀ q₁ hq₁ y₁ hy₁ y₂ hy₂ s hs hy_diff hy₁_lt1
  exact hPillar3 (polyCellSet (tetCell T)) (cellsOfTet₁ t₁) Ψ_K (q₁ - q₀)
    hConvT htp.2.2.2.1 hCont_Ψ_T hAff_T
    (fun H hH hy₀ w d hw => htp.2.2.2.2.2 H hH hy₀ w d hw q₀ hq₀ q₁ hq₁)
    y₁ hy₁ y₂ hy₂ s hs hy_diff hy₁_lt1


theorem sd2_join_edge_and_face_chain_slices : ∀ (K₁ : CombMan3) (V_S₁ : Finset (Fin K₁.n))
      (J_sgn : Finset (Finset (Fin K₁.n)))
      (cellsOfTet₁ : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List PolyCell3)
      (Ψ_K : R3 → ℝ) (c_slit : ℝ) (S_raw : List AnnTri3)
      (stars : List ((Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) ×
                      PolyCell3 × R3 × List R3))
      (minSimpV : R3 → Finset (Fin K₁.n))
      (minSimpE : Finset R3 → Finset (Fin K₁.n))
      (minSimpT : AnnTri3 → Finset (Fin K₁.n)),
      IsSd2JoinSupportSpec K₁ V_S₁ J_sgn cellsOfTet₁ Ψ_K c_slit S_raw stars
        minSimpV minSimpE minSimpT →
      (∀ E ∈ J_sgn, E.card = 2 →
        (∃ y_E : R3,
          (∀ y : R3,
            (y ∈ K₁.geomMap '' simplexCarrier K₁.n E ∧ Ψ_K y = c_slit) ↔ y = y_E) ∧
          (∀ v : R3,
            v ∈ (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ E) ↔ v = y_E) ∧
          (annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ E) = ∅ ∧
          (sd2AnnTriFinset S_raw).filter (fun t => minSimpT t ⊆ E) = ∅) ∧
        (((sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ E)).card : ℤ) -
        (((annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ E)).card : ℤ) +
        (((sd2AnnTriFinset S_raw).filter (fun t => minSimpT t ⊆ E)).card : ℤ) = 1) ∧
      (∀ F' ∈ J_sgn, F'.card = 3 →
        (∃ ch : List R3,
          2 ≤ ch.length ∧
          ch.Nodup ∧
          (∀ v : R3,
            v ∈ ch ↔ v ∈ (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ F')) ∧
          (∀ e : Finset R3,
            e ∈ (annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F') ↔
              ∃ (k : ℕ) (hk : k + 1 < ch.length),
                (e : Set R3) = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk}) ∧
          (sd2AnnTriFinset S_raw).filter (fun t => minSimpT t ⊆ F') = ∅ ∧
          (∀ (h0 : 0 < ch.length) (hL : ch.length - 1 < ch.length) (v : R3),
            (v = ch[0]'h0 ∨ v = ch[ch.length - 1]'hL) ↔
              (v ∈ ch ∧ (minSimpV v).card = 2)) ∧
          (∀ (k : ℕ) (hk : k < ch.length),
            0 < k → k < ch.length - 1 → minSimpV (ch[k]'hk) = F')) ∧
        (((sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ F')).card : ℤ) -
        (((annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F')).card : ℤ) +
        (((sd2AnnTriFinset S_raw).filter (fun t => minSimpT t ⊆ F')).card : ℤ) = 1) :=
by
  classical
  
  have h_s4 : ∀ (V_set : Finset R3) (E_set : Finset (Finset R3)) (K_set : Set R3)
      (v_dir : R3) (a_F b_F : ℝ),
      a_F < b_F →
      Set.InjOn (fun y : R3 => inner ℝ v_dir y) K_set →
      (fun y : R3 => inner ℝ v_dir y) '' K_set = Set.Icc a_F b_F →
      (↑V_set : Set R3) ⊆ K_set →
      (∃ v₀ ∈ V_set, inner ℝ v_dir v₀ = a_F) →
      (∃ v₁ ∈ V_set, inner ℝ v_dir v₁ = b_F) →
      (∀ y ∈ K_set, y ∈ (↑V_set : Set R3) ∨ ∃ e ∈ E_set, y ∈ convexHull ℝ (e : Set R3)) →
      (∀ e ∈ E_set, ∃ u ∈ V_set, ∃ w ∈ V_set, u ≠ w ∧
        (e : Set R3) = {u, w} ∧ segment ℝ u w ⊆ K_set ∧
        ∀ v ∈ V_set, v ∈ segment ℝ u w → v = u ∨ v = w) →
      ∃ ch : List R3,
        2 ≤ ch.length ∧
        ch.Nodup ∧
        (∀ v : R3, v ∈ ch ↔ v ∈ V_set) ∧
        (∀ e : Finset R3, e ∈ E_set ↔
          ∃ (k : ℕ) (hk : k + 1 < ch.length),
            (e : Set R3) = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk}) ∧
        (∀ (h0 : 0 < ch.length) (hL : ch.length - 1 < ch.length),
          inner ℝ v_dir (ch[0]'h0) = a_F ∧ inner ℝ v_dir (ch[ch.length - 1]'hL) = b_F) ∧
        (V_set.card : ℤ) - (E_set.card : ℤ) = 1 := by
    intro V_set E_set K_set v_dir a_F b_F h_lt hInj hImg hV_sub hv₀ hv₁ hCover hEdges
    let ℓ : R3 → ℝ := fun y => inner ℝ v_dir y
    have hℓ_aff : ∀ (α β : ℝ) (u w : R3), ℓ (α • u + β • w) = α * ℓ u + β * ℓ w := by
      intro α β u w
      simp only [ℓ, inner_add_right, inner_smul_right]
    have hInjV : Set.InjOn ℓ (↑V_set : Set R3) := hInj.mono hV_sub
    let S_val : Finset ℝ := V_set.image ℓ
    let m : ℕ := S_val.card
    have hm_card : m = V_set.card := Finset.card_image_of_injOn hInjV
    rcases hv₀ with ⟨v₀, hv₀_mem, hv₀_eq⟩
    rcases hv₁ with ⟨v₁, hv₁_mem, hv₁_eq⟩
    change ℓ v₀ = a_F at hv₀_eq
    change ℓ v₁ = b_F at hv₁_eq
    have ha_mem : a_F ∈ S_val := Finset.mem_image.mpr ⟨v₀, hv₀_mem, hv₀_eq⟩
    have hb_mem : b_F ∈ S_val := Finset.mem_image.mpr ⟨v₁, hv₁_mem, hv₁_eq⟩
    have hm2 : 2 ≤ m := by
      have hsub : ({a_F, b_F} : Finset ℝ) ⊆ S_val := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ha_mem
        · rw [Finset.mem_singleton.mp hx]; exact hb_mem
      have hpair : ({a_F, b_F} : Finset ℝ).card = 2 := Finset.card_pair (ne_of_lt h_lt)
      have hle := Finset.card_le_card hsub
      omega
    let e_ord : Fin m ↪o ℝ := S_val.orderEmbOfFin rfl
    have he_mem : ∀ i : Fin m, ∃ v ∈ V_set, ℓ v = e_ord i :=
      fun i => Finset.mem_image.mp (S_val.orderEmbOfFin_mem rfl i)
    let ch_fn : Fin m → R3 := fun i => Classical.choose (he_mem i)
    have hch_mem : ∀ i : Fin m, ch_fn i ∈ V_set := fun i => (Classical.choose_spec (he_mem i)).1
    have hch_val : ∀ i : Fin m, ℓ (ch_fn i) = e_ord i := fun i => (Classical.choose_spec (he_mem i)).2
    have hch_inj : Function.Injective ch_fn := by
      intro i j hij
      apply e_ord.injective
      rw [← hch_val i, ← hch_val j, hij]
    let ch : List R3 := List.ofFn ch_fn
    have hlen : ch.length = m := List.length_ofFn
    have hlen2 : 2 ≤ ch.length := by omega
    have hNodup : ch.Nodup := List.nodup_ofFn.mpr hch_inj
    have hMem : ∀ v : R3, v ∈ ch ↔ v ∈ V_set := by
      intro v
      constructor
      · intro hv
        rcases List.mem_ofFn.mp hv with ⟨i, rfl⟩
        exact hch_mem i
      · intro hv
        have hlv : ℓ v ∈ (↑S_val : Set ℝ) := Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
        rw [← Finset.range_orderEmbOfFin S_val rfl] at hlv
        rcases hlv with ⟨i, hi⟩
        have heq : ch_fn i = v := hInjV (hch_mem i) hv (by rw [hch_val i, hi])
        exact List.mem_ofFn.mpr ⟨i, heq⟩
    have hMono : ∀ (i j : ℕ) (hi : i < ch.length) (hj : j < ch.length),
        i < j → ℓ (ch[i]'hi) < ℓ (ch[j]'hj) := by
      intro i j hi hj hij
      simp only [ch, List.getElem_ofFn, hch_val]
      exact e_ord.strictMono hij
    have hLe : ∀ (i j : ℕ) (hi : i < ch.length) (hj : j < ch.length),
        i ≤ j → ℓ (ch[i]'hi) ≤ ℓ (ch[j]'hj) := by
      intro i j hi hj hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hMono i j hi hj hlt)
    have hBounds : ∀ (k : ℕ) (hk : k < ch.length), a_F ≤ ℓ (ch[k]'hk) ∧ ℓ (ch[k]'hk) ≤ b_F := by
      intro k hk
      have hvK : ch[k]'hk ∈ K_set := hV_sub ((hMem _).mp (List.getElem_mem hk))
      have hmemI : ℓ (ch[k]'hk) ∈ Set.Icc a_F b_F := hImg ▸ Set.mem_image_of_mem ℓ hvK
      exact hmemI
    have hEnd0 : ∀ h0 : 0 < ch.length, ℓ (ch[0]'h0) = a_F := by
      intro h0
      rcases List.mem_iff_getElem.mp ((hMem v₀).mpr hv₀_mem) with ⟨k₀, hk₀, hvk₀⟩
      by_cases hk0_pos : 0 < k₀
      · have h1 := hMono 0 k₀ h0 hk₀ hk0_pos
        have h2 := (hBounds 0 h0).1
        rw [hvk₀, hv₀_eq] at h1
        linarith
      · have hk0_eq : k₀ = 0 := by omega
        subst hk0_eq
        rw [hvk₀]
        exact hv₀_eq
    have hEndL : ∀ hL : ch.length - 1 < ch.length, ℓ (ch[ch.length - 1]'hL) = b_F := by
      intro hL
      rcases List.mem_iff_getElem.mp ((hMem v₁).mpr hv₁_mem) with ⟨k₁, hk₁, hvk₁⟩
      by_cases hk1_lt : k₁ < ch.length - 1
      · have h1 := hMono k₁ (ch.length - 1) hk₁ hL hk1_lt
        have h2 := (hBounds (ch.length - 1) hL).2
        rw [hvk₁, hv₁_eq] at h1
        linarith
      · have hk1_eq : k₁ = ch.length - 1 := by omega
        subst hk1_eq
        rw [hvk₁]
        exact hv₁_eq
    have hConsec : ∀ (i j : ℕ) (hi : i < ch.length) (hj : j < ch.length),
        i < j →
        segment ℝ (ch[i]'hi) (ch[j]'hj) ⊆ K_set →
        (∀ v ∈ V_set, v ∈ segment ℝ (ch[i]'hi) (ch[j]'hj) → v = ch[i]'hi ∨ v = ch[j]'hj) →
        j = i + 1 := by
      intro i j hi hj hij hSegK hAvoid
      by_contra hne
      have hi1_lt_j : i + 1 < j := by omega
      have hi1 : i + 1 < ch.length := Nat.lt_trans hi1_lt_j hj
      let v : R3 := ch[i + 1]'hi1
      have hv_mem : v ∈ V_set := (hMem v).mp (List.getElem_mem hi1)
      have hlt1 : ℓ (ch[i]'hi) < ℓ v := hMono i (i + 1) hi hi1 (Nat.lt_succ_self i)
      have hlt2 : ℓ v < ℓ (ch[j]'hj) := hMono (i + 1) j hi1 hj hi1_lt_j
      have hden_pos : 0 < ℓ (ch[j]'hj) - ℓ (ch[i]'hi) := by linarith
      let t : ℝ := (ℓ v - ℓ (ch[i]'hi)) / (ℓ (ch[j]'hj) - ℓ (ch[i]'hi))
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hden_pos)
      have ht1 : t ≤ 1 := le_of_lt ((div_lt_one hden_pos).mpr (by linarith))
      let z : R3 := (1 - t) • (ch[i]'hi) + t • (ch[j]'hj)
      have hz_seg : z ∈ segment ℝ (ch[i]'hi) (ch[j]'hj) :=
        ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
      have hℓz : ℓ z = ℓ v := by
        dsimp only [z, t]
        rw [hℓ_aff]
        have hden_ne : ℓ (ch[j]'hj) - ℓ (ch[i]'hi) ≠ 0 := ne_of_gt hden_pos
        field_simp [hden_ne]
        ring
      have hz_eq_v : z = v := hInj (hSegK hz_seg) (hV_sub hv_mem) hℓz
      rw [hz_eq_v] at hz_seg
      rcases hAvoid v hv_mem hz_seg with hvi | hvj
      · rw [hvi] at hlt1; exact lt_irrefl _ hlt1
      · rw [hvj] at hlt2; exact lt_irrefl _ hlt2
    have hFwd : ∀ e ∈ E_set, ∃ (k : ℕ) (hk : k + 1 < ch.length),
        (e : Set R3) = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk} := by
      intro e he
      rcases hEdges e he with ⟨u, huV, w, hwV, huw_ne, he_set, hSegK, hAvoid⟩
      rcases List.mem_iff_getElem.mp ((hMem u).mpr huV) with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp ((hMem w).mpr hwV) with ⟨j, hj, rfl⟩
      have hij_ne : i ≠ j := fun h => huw_ne (by subst h; rfl)
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hj_eq : j = i + 1 := hConsec i j hi hj hij hSegK hAvoid
        subst hj_eq
        exact ⟨i, hj, he_set⟩
      · exact absurd rfl hij_ne
      · have hSegK' : segment ℝ (ch[j]'hj) (ch[i]'hi) ⊆ K_set := by
          rwa [segment_symm]
        have hAvoid' : ∀ v ∈ V_set, v ∈ segment ℝ (ch[j]'hj) (ch[i]'hi) →
            v = ch[j]'hj ∨ v = ch[i]'hi := by
          intro v hv hvs
          rw [segment_symm] at hvs
          exact (hAvoid v hv hvs).symm
        have hi_eq : i = j + 1 := hConsec j i hj hi hji hSegK' hAvoid'
        subst hi_eq
        refine ⟨j, hi, ?_⟩
        rw [he_set, Set.pair_comm]
    have hBwdEx : ∀ (k : ℕ) (hk : k + 1 < ch.length),
        ∃ e_k ∈ E_set, (e_k : Set R3) = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk} := by
      intro k hk
      have hk0 : k < ch.length := Nat.lt_of_succ_lt hk
      let μ : ℝ := (ℓ (ch[k]'hk0) + ℓ (ch[k + 1]'hk)) / 2
      have hlt_k : ℓ (ch[k]'hk0) < ℓ (ch[k + 1]'hk) := hMono k (k + 1) hk0 hk (Nat.lt_succ_self k)
      have hμ_lo : ℓ (ch[k]'hk0) < μ := by dsimp only [μ]; linarith
      have hμ_hi : μ < ℓ (ch[k + 1]'hk) := by dsimp only [μ]; linarith
      have ha_le : a_F ≤ ℓ (ch[k]'hk0) := (hBounds k hk0).1
      have hb_ge : ℓ (ch[k + 1]'hk) ≤ b_F := (hBounds (k + 1) hk).2
      have hμ_Icc : μ ∈ Set.Icc a_F b_F := ⟨by linarith, by linarith⟩
      rw [← hImg] at hμ_Icc
      rcases hμ_Icc with ⟨y, hyK, hyℓ⟩
      rcases hCover y hyK with hyV | ⟨e_k, he_k, hy_hull⟩
      · exfalso
        rcases List.mem_iff_getElem.mp ((hMem y).mpr hyV) with ⟨r, hr, rfl⟩
        change ℓ (ch[r]'hr) = μ at hyℓ
        by_cases hrk : r ≤ k
        · have hle := hLe r k hr hk0 hrk
          linarith
        · have hkr : k + 1 ≤ r := by omega
          have hge := hLe (k + 1) r hk hr hkr
          linarith
      · rcases hFwd e_k he_k with ⟨i, hi, hei_set⟩
        have hi0 : i < ch.length := Nat.lt_of_succ_lt hi
        rw [hei_set, convexHull_pair] at hy_hull
        rcases hy_hull with ⟨α, β, hα, hβ, hαβ, rfl⟩
        have hℓ_comb : α * ℓ (ch[i]'hi0) + β * ℓ (ch[i + 1]'hi) = μ := by
          rw [← hℓ_aff α β]
          exact hyℓ
        have hlt_i := hMono i (i + 1) hi0 hi (Nat.lt_succ_self i)
        have hi_le_μ : ℓ (ch[i]'hi0) ≤ μ := by
          have hdiff : 0 ≤ β * (ℓ (ch[i + 1]'hi) - ℓ (ch[i]'hi0)) :=
            mul_nonneg hβ (by linarith)
          calc ℓ (ch[i]'hi0) = (α + β) * ℓ (ch[i]'hi0) := by rw [hαβ, one_mul]
            _ ≤ α * ℓ (ch[i]'hi0) + β * ℓ (ch[i + 1]'hi) := by linarith
            _ = μ := hℓ_comb
        have hμ_le_i1 : μ ≤ ℓ (ch[i + 1]'hi) := by
          have hdiff : 0 ≤ α * (ℓ (ch[i + 1]'hi) - ℓ (ch[i]'hi0)) :=
            mul_nonneg hα (by linarith)
          calc μ = α * ℓ (ch[i]'hi0) + β * ℓ (ch[i + 1]'hi) := hℓ_comb.symm
            _ ≤ (α + β) * ℓ (ch[i + 1]'hi) := by linarith
            _ = ℓ (ch[i + 1]'hi) := by rw [hαβ, one_mul]
        have hik_eq : i = k := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hik | hki
          · have hi1_le_k : i + 1 ≤ k := by omega
            have := hLe (i + 1) k hi hk0 hi1_le_k
            linarith
          · have hk1_le_i : k + 1 ≤ i := by omega
            have := hLe (k + 1) i hk hi0 hk1_le_i
            linarith
        subst hik_eq
        exact ⟨e_k, he_k, hei_set⟩
    have hEdgeIff : ∀ e : Finset R3, e ∈ E_set ↔
        ∃ (k : ℕ) (hk : k + 1 < ch.length),
          (e : Set R3) = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk} := by
      intro e
      constructor
      · exact hFwd e
      · rintro ⟨k, hk, he_set⟩
        rcases hBwdEx k hk with ⟨e_k, he_k, hek_set⟩
        have heq : e = e_k := Finset.coe_inj.mp (he_set.trans hek_set.symm)
        rwa [heq]
    let f_edge : Fin (m - 1) → Finset R3 := fun idx =>
      {ch[idx.val]'(by omega), ch[idx.val + 1]'(by omega)}
    have hf_coe : ∀ idx : Fin (m - 1),
        (f_edge idx : Set R3) = {ch[idx.val]'(by omega), ch[idx.val + 1]'(by omega)} := by
      intro idx
      simp [f_edge]
    have hf_inj : Function.Injective f_edge := by
      intro idx₁ idx₂ hfeq
      ext
      have hset : ({ch[idx₁.val]'(by omega), ch[idx₁.val + 1]'(by omega)} : Set R3) =
          {ch[idx₂.val]'(by omega), ch[idx₂.val + 1]'(by omega)} := by
        rw [← hf_coe idx₁, ← hf_coe idx₂, hfeq]
      have hmem1 : ch[idx₁.val]'(by omega) ∈
          ({ch[idx₂.val]'(by omega), ch[idx₂.val + 1]'(by omega)} : Set R3) := by
        rw [← hset]; simp
      have hmem2 : ch[idx₁.val + 1]'(by omega) ∈
          ({ch[idx₂.val]'(by omega), ch[idx₂.val + 1]'(by omega)} : Set R3) := by
        rw [← hset]; simp
      have hc1 : idx₁.val = idx₂.val ∨ idx₁.val = idx₂.val + 1 := by
        rcases hmem1 with h | h
        · exact Or.inl ((hNodup.getElem_inj_iff).mp h)
        · rw [Set.mem_singleton_iff] at h
          exact Or.inr ((hNodup.getElem_inj_iff).mp h)
      have hc2 : idx₁.val + 1 = idx₂.val ∨ idx₁.val + 1 = idx₂.val + 1 := by
        rcases hmem2 with h | h
        · exact Or.inl ((hNodup.getElem_inj_iff).mp h)
        · rw [Set.mem_singleton_iff] at h
          exact Or.inr ((hNodup.getElem_inj_iff).mp h)
      omega
    have hE_eq_img : E_set = Finset.univ.image f_edge := by
      ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro he
        rcases (hEdgeIff e).mp he with ⟨k, hk, he_set⟩
        refine ⟨⟨k, by omega⟩, Finset.coe_inj.mp ?_⟩
        rw [hf_coe, he_set]
      · rintro ⟨idx, rfl⟩
        exact (hEdgeIff (f_edge idx)).mpr ⟨idx.val, by omega, hf_coe idx⟩
    have hE_card : E_set.card = m - 1 := by
      rw [hE_eq_img, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    refine ⟨ch, hlen2, hNodup, hMem, hEdgeIff,
      fun h0 hL => ⟨hEnd0 h0, hEndL hL⟩, ?_⟩
    rw [← hm_card, hE_card]
    omega
  
  intro K₁ V_S₁ J_sgn cellsOfTet₁ Ψ_K c_slit S_raw stars minSimpV minSimpE minSimpT hSpec
  have hSimpMono : ∀ {F G : Finset (Fin K₁.n)}, F ⊆ G →
      simplexCarrier K₁.n F ⊆ simplexCarrier K₁.n G := by
    intro F G hFG w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hF => hi (hFG hF))⟩
  have hBary1 : ∀ (u : Fin K₁.n) (S : Finset (Fin K₁.n)),
      u ∈ S → K₁.pos u ∈ K₁.geomMap '' simplexCarrier K₁.n S := by
    intro u S hu
    refine ⟨fun i => if i = u then (1 : ℝ) else 0, ?_, ?_⟩
    · refine ⟨fun i => by dsimp only; split_ifs <;> norm_num, by simp, ?_⟩
      intro i hi
      dsimp only
      exact ite_eq_right_iff.mpr (fun h => absurd (h ▸ hu) hi)
    · simp [CombMan3.geomMap, ite_smul]
  have hBary2 : ∀ (u₀ u₁ : Fin K₁.n) (S : Finset (Fin K₁.n)) (a b : ℝ),
      u₀ ∈ S → u₁ ∈ S → 0 ≤ a → 0 ≤ b → a + b = 1 →
      (fun i : Fin K₁.n => (if i = u₀ then a else 0) + (if i = u₁ then b else 0)) ∈
        simplexCarrier K₁.n S ∧
      K₁.geomMap (fun i : Fin K₁.n => (if i = u₀ then a else 0) + (if i = u₁ then b else 0)) =
        a • K₁.pos u₀ + b • K₁.pos u₁ := by
    intro u₀ u₁ S a b hu₀ hu₁ ha hb hab
    constructor
    · refine ⟨fun i => add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith), ?_, ?_⟩
      · rw [Finset.sum_add_distrib]; simp [hab]
      · intro i hi
        have h0 : i ≠ u₀ := fun h => hi (h ▸ hu₀)
        have h1 : i ≠ u₁ := fun h => hi (h ▸ hu₁)
        simp [h0, h1]
    · simp only [CombMan3.geomMap, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hSimpSplit : ∀ (G : Finset (Fin K₁.n)), (G ∩ V_S₁) ∪ (G \ V_S₁) = G := by
    intro G
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hx : x ∈ V_S₁ <;> simp [hx]
  
  have h_s1 : ∀ E ∈ J_sgn, E.card = 2 →
      (∃ y_E : R3,
        (∀ y : R3,
          (y ∈ K₁.geomMap '' simplexCarrier K₁.n E ∧ Ψ_K y = c_slit) ↔ y = y_E) ∧
        (∀ v : R3,
          v ∈ (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ E) ↔ v = y_E) ∧
        (annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ E) = ∅ ∧
        (sd2AnnTriFinset S_raw).filter (fun t => minSimpT t ⊆ E) = ∅) ∧
      (((sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ E)).card : ℤ) -
      (((annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ E)).card : ℤ) +
      (((sd2AnnTriFinset S_raw).filter (fun t => minSimpT t ⊆ E)).card : ℤ) = 1 := by
    intro E hE_J hE_card
    rcases hSpec with ⟨hc_pos, hc_lt1, hSurf, _hNodupTets, _hInjGeom, hContΨ,
      hJ_sub, hJ_nonempty, _hJ_down, hTetProps, _hStarsNodup, hSraw_eq, hStarsIff,
      hStarsSlice, hMinV, hMinE, hMinT, _hStarApex⟩
    rcases hJ_nonempty E hE_J with ⟨hE_in, hE_out, t₁, ht₁_mem, hE_sub_t₁, ht₁_J⟩
    have hCard_sum : (E ∩ V_S₁).card + (E \ V_S₁).card = 2 := by
      rw [Finset.card_inter_add_card_sdiff, hE_card]
    have hc_in_pos : 0 < (E ∩ V_S₁).card := Finset.card_pos.mpr hE_in
    have hc_out_pos : 0 < (E \ V_S₁).card := Finset.card_pos.mpr hE_out
    have hc_in1 : (E ∩ V_S₁).card = 1 := by omega
    have hc_out1 : (E \ V_S₁).card = 1 := by omega
    rcases Finset.card_eq_one.mp hc_in1 with ⟨u₀, hu₀_eq⟩
    rcases Finset.card_eq_one.mp hc_out1 with ⟨u₁, hu₁_eq⟩
    have hu₀_mem : u₀ ∈ E ∩ V_S₁ := by rw [hu₀_eq]; simp
    have hu₁_mem : u₁ ∈ E \ V_S₁ := by rw [hu₁_eq]; simp
    have hu₀_E : u₀ ∈ E := (Finset.mem_inter.mp hu₀_mem).1
    have hu₀_V : u₀ ∈ V_S₁ := (Finset.mem_inter.mp hu₀_mem).2
    have hu₁_E : u₁ ∈ E := (Finset.mem_sdiff.mp hu₁_mem).1
    have hu₁_notV : u₁ ∉ V_S₁ := (Finset.mem_sdiff.mp hu₁_mem).2
    have hu_ne : u₀ ≠ u₁ := fun h => hu₁_notV (h ▸ hu₀_V)
    have hE_pair : E = {u₀, u₁} := by
      rw [← hSimpSplit E, hu₀_eq, hu₁_eq]
      ext x; simp
    rcases hTetProps t₁ ht₁_mem ht₁_J with ⟨htet_card4, _htetDet, hTetCell_eq,
      ⟨B, _hContB, hB_inv⟩, hTetInt, _hOppHp, hPart_t₁, hΨ0, hΨ1, _hSlope, hRayMono⟩
    let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
    let q₀ : R3 := K₁.pos u₀
    let q₁ : R3 := K₁.pos u₁
    have hq₀_mem : q₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁) :=
      hBary1 u₀ _ (Finset.mem_inter.mpr ⟨hE_sub_t₁ hu₀_E, hu₀_V⟩)
    have hq₁_mem : q₁ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ V_S₁) :=
      hBary1 u₁ _ (Finset.mem_sdiff.mpr ⟨hE_sub_t₁ hu₁_E, hu₁_notV⟩)
    have hΨ_q₀ : Ψ_K q₀ = 0 := hΨ0 q₀ hq₀_mem
    have hΨ_q₁ : Ψ_K q₁ = 1 := hΨ1 q₁ hq₁_mem
    have hTauE_eq : K₁.geomMap '' simplexCarrier K₁.n E =
        (fun r : ℝ => (1 - r) • q₀ + r • q₁) '' Set.Icc (0 : ℝ) 1 := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hsum_w : ∑ i ∈ E, w i = 1 := by
          rw [← hw.2.1]
          exact Finset.sum_subset (Finset.subset_univ E) (fun i _ hi => hw.2.2 i hi)
        have hgeom_w : K₁.geomMap w = ∑ i ∈ E, (w i) • K₁.pos i := by
          unfold CombMan3.geomMap
          exact (Finset.sum_subset (Finset.subset_univ E)
            (fun i _ hi => by rw [hw.2.2 i hi, zero_smul])).symm
        rw [hE_pair, Finset.sum_pair hu_ne] at hsum_w hgeom_w
        refine ⟨w u₁, ⟨hw.1 u₁, ?_⟩, ?_⟩
        · have := hw.1 u₀; linarith
        · dsimp only [q₀, q₁]
          rw [hgeom_w, show w u₀ = 1 - w u₁ by linarith]
      · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
        rcases hBary2 u₀ u₁ E (1 - r) r hu₀_E hu₁_E (by linarith) hr0 (by ring) with ⟨hw, hgw⟩
        exact ⟨_, hw, hgw⟩
    have hTauE_sub_tet : K₁.geomMap '' simplexCarrier K₁.n E ⊆ polyCellSet (tetCell T) := by
      rw [hTetCell_eq]
      exact Set.image_mono (hSimpMono hE_sub_t₁)
    have hTet_sub_car : polyCellSet (tetCell T) ⊆ K₁.geomMap '' K₁.carrier := by
      rw [hTetCell_eq]
      exact Set.image_mono (fun w hw => ⟨t₁, ht₁_mem, hw⟩)
    let γ : ℝ → R3 := fun r => (1 - r) • q₀ + r • q₁
    have hCont_γ : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hMaps_γ : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (K₁.geomMap '' K₁.carrier) := by
      intro r hr
      apply hTet_sub_car
      apply hTauE_sub_tet
      rw [hTauE_eq]
      exact Set.mem_image_of_mem γ hr
    have hCont_Ψγ : ContinuousOn (fun r => Ψ_K (γ r)) (Set.Icc (0 : ℝ) 1) :=
      hContΨ.comp hCont_γ.continuousOn hMaps_γ
    have hγ0 : Ψ_K (γ 0) = 0 := by simp [γ, q₀, hΨ_q₀]
    have hγ1 : Ψ_K (γ 1) = 1 := by simp [γ, q₁, hΨ_q₁]
    have hc_mem_Icc : c_slit ∈ Set.Icc (Ψ_K (γ 0)) (Ψ_K (γ 1)) := by
      rw [hγ0, hγ1]; exact ⟨le_of_lt hc_pos, le_of_lt hc_lt1⟩
    rcases intermediate_value_Icc zero_le_one hCont_Ψγ hc_mem_Icc with ⟨r_E, hr_E, hΨ_yE⟩
    let y_E : R3 := γ r_E
    have hyE_tau : y_E ∈ K₁.geomMap '' simplexCarrier K₁.n E := by
      rw [hTauE_eq]; exact Set.mem_image_of_mem γ hr_E
    have hUnique : ∀ y : R3,
        (y ∈ K₁.geomMap '' simplexCarrier K₁.n E ∧ Ψ_K y = c_slit) ↔ y = y_E := by
      intro y
      constructor
      · rintro ⟨hy_tau, hy_psi⟩
        rw [hTauE_eq] at hy_tau
        rcases hy_tau with ⟨r, hr, rfl⟩
        rcases lt_trichotomy r r_E with hlt | rfl | hgt
        · exfalso
          have hdiff : y_E - γ r = (r_E - r) • (q₁ - q₀) := by
            dsimp only [y_E, γ]
            rw [sub_smul, sub_smul, sub_smul, one_smul, smul_sub, smul_sub]
            abel
          have hγr_tet : γ r ∈ polyCellSet (tetCell T) :=
            hTauE_sub_tet (by rw [hTauE_eq]; exact Set.mem_image_of_mem γ hr)
          have hyE_tet : y_E ∈ polyCellSet (tetCell T) := hTauE_sub_tet hyE_tau
          have hstrict := hRayMono q₀ hq₀_mem q₁ hq₁_mem (γ r) hγr_tet y_E hyE_tet
            (r_E - r) (by linarith) hdiff (by linarith)
          linarith
        · rfl
        · exfalso
          have hdiff : γ r - y_E = (r - r_E) • (q₁ - q₀) := by
            dsimp only [y_E, γ]
            rw [sub_smul, sub_smul, sub_smul, one_smul, smul_sub, smul_sub]
            abel
          have hγr_tet : γ r ∈ polyCellSet (tetCell T) :=
            hTauE_sub_tet (by rw [hTauE_eq]; exact Set.mem_image_of_mem γ hr)
          have hyE_tet : y_E ∈ polyCellSet (tetCell T) := hTauE_sub_tet hyE_tau
          have hstrict := hRayMono q₀ hq₀_mem q₁ hq₁_mem y_E hyE_tet (γ r) hγr_tet
            (r - r_E) (by linarith) hdiff (by linarith)
          linarith
      · rintro rfl
        exact ⟨hyE_tau, hΨ_yE⟩
    have hyE_tet : y_E ∈ polyCellSet (tetCell T) := hTauE_sub_tet hyE_tau
    have hyE_part : y_E ∈ {x : R3 | ∃ H ∈ cellsOfTet₁ t₁, x ∈ polyCellSet H} := by
      rw [← hPart_t₁.2.2]; exact hyE_tet
    rcases hyE_part with ⟨H, hH_mem, hyE_H⟩
    have hH_sub_tet : polyCellSet H ⊆ polyCellSet (tetCell T) := by
      intro x hx; rw [hPart_t₁.2.2]; exact ⟨H, hH_mem, hx⟩
    have hStar_mem_map : (t₁, H) ∈ stars.map (fun s => (s.1, s.2.1)) :=
      (hStarsIff t₁ H).mpr ⟨ht₁_mem, ht₁_J, hH_mem, ⟨y_E, hyE_H, hΨ_yE⟩⟩
    rcases List.mem_map.mp hStar_mem_map with ⟨s, hs_mem, hs_pair⟩
    have hs2 : s.2.1 = H := (Prod.mk.inj hs_pair).2
    rcases hStarsSlice s hs_mem with ⟨w_H, d_H, hΨ_aff_H, hSliceStar⟩
    rw [hs2] at hΨ_aff_H hSliceStar
    let b_H : R3 := s.2.2.1
    let qs : List R3 := s.2.2.2
    have hyE_PH : y_E ∈ {y : R3 | y ∈ polyCellSet H ∧ inner ℝ w_H y = c_slit - d_H} := by
      refine ⟨hyE_H, ?_⟩
      have := hΨ_aff_H y_E hyE_H
      linarith
    rcases hyE_tau with ⟨w_E, hw_E, hwE_geom⟩
    have hyE_not_intH : y_E ∉ interior (polyCellSet H) := by
      intro hintH
      have hintT : K₁.geomMap w_E ∈ interior (polyCellSet (tetCell T)) := by
        rw [hwE_geom]; exact interior_mono hH_sub_tet hintH
      have hall_pos : ∀ u ∈ tetFinset t₁, 0 < w_E u :=
        (hTetInt w_E (hSimpMono hE_sub_t₁ hw_E)).mp hintT
      have hdiff_ne : (tetFinset t₁ \ E).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        omega
      rcases hdiff_ne with ⟨u_out, hu_out⟩
      have hu_t1 : u_out ∈ tetFinset t₁ := (Finset.mem_sdiff.mp hu_out).1
      have hu_notE : u_out ∉ E := (Finset.mem_sdiff.mp hu_out).2
      have hpos := hall_pos u_out hu_t1
      have hzero := hw_E.2.2 u_out hu_notE
      linarith
    have hyE_bdryPH : y_E ∈ {y : R3 | y ∈ polyCellSet H ∧ inner ℝ w_H y = c_slit - d_H} \
        interior (polyCellSet H) := ⟨hyE_PH, hyE_not_intH⟩
    rw [hSliceStar.2.2.2.2.2.2.1] at hyE_bdryPH
    rcases Set.mem_iUnion.mp hyE_bdryPH with ⟨j, hj_seg⟩
    let q_a : R3 := qs[j.val]'j.isLt
    let q_b : R3 := qs[(j.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
    have hqa_qs : q_a ∈ qs := List.getElem_mem j.isLt
    have hqb_qs : q_b ∈ qs := List.getElem_mem _
    have hqa_PH := (hSliceStar.2.2.2.2.1 q_a hqa_qs).1
    have hqb_PH := (hSliceStar.2.2.2.2.1 q_b hqb_qs).1
    have hqa_psi : Ψ_K q_a = c_slit := by
      have := hΨ_aff_H q_a hqa_PH.1; have := hqa_PH.2; linarith
    have hqa_tet : q_a ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) := by
      rw [← hTetCell_eq]; exact hH_sub_tet hqa_PH.1
    have hqb_tet : q_b ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) := by
      rw [← hTetCell_eq]; exact hH_sub_tet hqb_PH.1
    rcases hqa_tet with ⟨w_a, hw_a, hwa_geom⟩
    rcases hqb_tet with ⟨w_b, hw_b, hwb_geom⟩
    rcases hj_seg with ⟨α, β, hα0, hβ0, hαβ, hcomb_yE⟩
    have hw_ab_mem : α • w_a + β • w_b ∈ simplexCarrier K₁.n (tetFinset t₁) := by
      refine ⟨fun i => add_nonneg (mul_nonneg hα0 (hw_a.1 i)) (mul_nonneg hβ0 (hw_b.1 i)), ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hw_a.2.1, hw_b.2.1]
        linarith
      · intro i hi; simp [hw_a.2.2 i hi, hw_b.2.2 i hi]
    have hw_ab_geom : K₁.geomMap (α • w_a + β • w_b) = y_E := by
      unfold CombMan3.geomMap
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum]
      change α • K₁.geomMap w_a + β • K₁.geomMap w_b = y_E
      rw [hwa_geom, hwb_geom]
      exact hcomb_yE
    have hwE_eq_ab : w_E = α • w_a + β • w_b := by
      have h1 := hB_inv w_E (hSimpMono hE_sub_t₁ hw_E)
      have h2 := hB_inv (α • w_a + β • w_b) hw_ab_mem
      rw [hwE_geom] at h1; rw [hw_ab_geom] at h2
      exact h1.symm.trans h2
    have hyE_in_qs : y_E ∈ qs := by
      rcases eq_or_lt_of_le hα0 with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        subst hβ1
        rw [← hcomb_yE, zero_smul, one_smul, zero_add]
        exact hqb_qs
      · rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
        · have hα1 : α = 1 := by linarith
          subst hα1
          rw [← hcomb_yE, one_smul, zero_smul, add_zero]
          exact hqa_qs
        · have hwa_in_E : w_a ∈ simplexCarrier K₁.n E := by
            refine ⟨hw_a.1, hw_a.2.1, ?_⟩
            intro i hi
            have h0 : w_E i = 0 := hw_E.2.2 i hi
            have hcomb_i : w_E i = α * w_a i + β * w_b i := by rw [hwE_eq_ab]; rfl
            have hwa_nn := hw_a.1 i
            have hwb_nn := hw_b.1 i
            nlinarith
          have hqa_eq : q_a = y_E :=
            (hUnique q_a).mp ⟨⟨w_a, hwa_in_E, hwa_geom⟩, hqa_psi⟩
          rwa [← hqa_eq]
    have hyE_in_verts : y_E ∈ sd2AnnVertFinset S_raw := by
      rcases List.mem_iff_getElem.mp hyE_in_qs with ⟨idx, hidx, hq_idx⟩
      let t_y : AnnTri3 :=
        (b_H, qs[idx]'hidx,
         qs[(idx + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)))
      have hty_star : t_y ∈ pullbackStarTris b_H qs :=
        List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩
      have hty_Sraw : t_y ∈ S_raw := by
        rw [hSraw_eq]; exact List.mem_flatMap.mpr ⟨s, hs_mem, hty_star⟩
      simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
        List.mem_flatMap]
      exact ⟨t_y, hty_Sraw, by simp [t_y, hq_idx]⟩
    have hVE_iff : ∀ v : R3,
        v ∈ (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ E) ↔ v = y_E := by
      intro v
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hv_mem, hv_sub⟩
        rcases hMinV v hv_mem with ⟨hv_psi, _hv_J, hv_iff⟩
        have hv_tau : v ∈ K₁.geomMap '' simplexCarrier K₁.n E :=
          (hv_iff E (hJ_sub hE_J)).mpr hv_sub
        exact (hUnique v).mp ⟨hv_tau, hv_psi⟩
      · rintro rfl
        exact ⟨hyE_in_verts,
          ((hMinV y_E hyE_in_verts).2.2 E (hJ_sub hE_J)).mp ⟨w_E, hw_E, hwE_geom⟩⟩
    have hEE_empty : (annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ E) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [Finset.mem_filter] at he
      rcases he with ⟨he_undir, he_sub⟩
      have hbiU := (hMinE e he_undir).1
      rw [hbiU] at he_sub
      simp only [annUndirEdges, Finset.mem_image, List.mem_toFinset, annDirEdges,
        List.mem_flatMap] at he_undir
      rcases he_undir with ⟨d, ⟨t_d, htd_Sraw, hd_cases⟩, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_cases
      have hnot_col : ¬ Collinear ℝ ({t_d.1, t_d.2.1, t_d.2.2} : Set R3) :=
        hSurf.2.2.1 t_d htd_Sraw
      have hd_ne : d.1 ≠ d.2 := by
        intro hd_eq
        apply hnot_col
        rcases hd_cases with rfl | rfl | rfl
        · have hset2 : ({t_d.1, t_d.2.1, t_d.2.2} : Set R3) = {t_d.2.1, t_d.2.2} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            dsimp only at hd_eq; rw [hd_eq]; tauto
          rw [hset2]; exact collinear_pair ℝ t_d.2.1 t_d.2.2
        · have hset2 : ({t_d.1, t_d.2.1, t_d.2.2} : Set R3) = {t_d.1, t_d.2.2} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            dsimp only at hd_eq; rw [hd_eq]; tauto
          rw [hset2]; exact collinear_pair ℝ t_d.1 t_d.2.2
        · have hset2 : ({t_d.1, t_d.2.1, t_d.2.2} : Set R3) = {t_d.1, t_d.2.1} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            dsimp only at hd_eq; rw [hd_eq]; tauto
          rw [hset2]; exact collinear_pair ℝ t_d.1 t_d.2.1
      have hd1_vert : d.1 ∈ sd2AnnVertFinset S_raw := by
        simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
          List.mem_flatMap]
        exact ⟨t_d, htd_Sraw, by rcases hd_cases with rfl | rfl | rfl <;> simp⟩
      have hd2_vert : d.2 ∈ sd2AnnVertFinset S_raw := by
        simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
          List.mem_flatMap]
        exact ⟨t_d, htd_Sraw, by rcases hd_cases with rfl | rfl | rfl <;> simp⟩
      have hd1_sub : minSimpV d.1 ⊆ E :=
        Finset.Subset.trans (Finset.subset_biUnion_of_mem minSimpV (by simp)) he_sub
      have hd2_sub : minSimpV d.2 ⊆ E :=
        Finset.Subset.trans (Finset.subset_biUnion_of_mem minSimpV (by simp)) he_sub
      have hd1_eq : d.1 = y_E := (hVE_iff d.1).mp (Finset.mem_filter.mpr ⟨hd1_vert, hd1_sub⟩)
      have hd2_eq : d.2 = y_E := (hVE_iff d.2).mp (Finset.mem_filter.mpr ⟨hd2_vert, hd2_sub⟩)
      exact hd_ne (hd1_eq.trans hd2_eq.symm)
    have hTE_empty : (sd2AnnTriFinset S_raw).filter (fun t => minSimpT t ⊆ E) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      rw [Finset.mem_filter] at ht
      have hc4 := (hMinT t ht.1).2.1
      have hle := Finset.card_le_card ht.2
      omega
    have hVE_eq_sing : (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ E) = {y_E} := by
      ext v
      rw [hVE_iff, Finset.mem_singleton]
    refine ⟨⟨y_E, hUnique, hVE_iff, hEE_empty, hTE_empty⟩, ?_⟩
    rw [hVE_eq_sing, hEE_empty, hTE_empty, Finset.card_singleton, Finset.card_empty]
    norm_num
  
  have h_s3 : ∀ F' ∈ J_sgn, F'.card = 3 →
      let K_F : Set R3 := {y : R3 | y ∈ K₁.geomMap '' simplexCarrier K₁.n F' ∧ Ψ_K y = c_slit}
      let V_F := (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ F')
      let E_F := (annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F')
      let T_F := (sd2AnnTriFinset S_raw).filter (fun t => minSimpT t ⊆ F')
      T_F = ∅ ∧
      (∀ v ∈ sd2AnnVertFinset S_raw, 2 ≤ (minSimpV v).card) ∧
      (∀ v ∈ V_F, v ∈ K_F ∧ (minSimpV v).card ≤ 3 ∧ ((minSimpV v).card = 3 → minSimpV v = F')) ∧
      (∀ y ∈ K_F, y ∈ (↑V_F : Set R3) ∨ ∃ e ∈ E_F, y ∈ convexHull ℝ (e : Set R3)) ∧
      (∀ e ∈ E_F, ∃ u ∈ V_F, ∃ w ∈ V_F, u ≠ w ∧
        (e : Set R3) = {u, w} ∧ segment ℝ u w ⊆ K_F ∧
        ∀ v ∈ V_F, v ∈ segment ℝ u w → v = u ∨ v = w) := by
    intro F' hF'_J hF'_card
    dsimp only
    rcases hSpec with ⟨_hc_pos, _hc_lt1, hSurf, _hNodupTets, _hInjGeom, _hContΨ,
      hJ_sub, hJ_nonempty, _hJ_down, hTetProps, _hStarsNodup, hSraw_eq, hStarsIff,
      hStarsSlice, hMinV, hMinE, hMinT, hStarApex⟩
    have hNotMemSeg : ∀ {a b c : R3}, ¬ Collinear ℝ ({a, b, c} : Set R3) → a ∉ segment ℝ b c := by
      intro a b c hncol hseg
      apply hncol
      rcases hseg with ⟨α, β, _hα, _hβ, hαβ, rfl⟩
      rw [collinear_iff_of_mem (show b ∈ ({α • b + β • c, b, c} : Set R3) by simp)]
      refine ⟨c - b, ?_⟩
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · refine ⟨β, ?_⟩
        rw [vadd_eq_add, show α = 1 - β by linarith, sub_smul, one_smul, smul_sub]
        abel
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    have hTriHull3 : ∀ {a b c y : R3}, y ∈ convexHull ℝ ({a, b, c} : Set R3) →
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          y = w₀ • a + w₁ • b + w₂ • c := by
      intro a b c y hy
      let S_abc : Set R3 := {z : R3 | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
        w₀ + w₁ + w₂ = 1 ∧ z = w₀ • a + w₁ • b + w₂ • c}
      suffices hsub : convexHull ℝ ({a, b, c} : Set R3) ⊆ S_abc from hsub hy
      refine convexHull_min ?_ ?_
      · intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
      · intro x hx z hz α β hα hβ hαβ
        rcases hx with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw, rfl⟩
        rcases hz with ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hu, rfl⟩
        refine ⟨α * w₀ + β * u₀, α * w₁ + β * u₁, α * w₂ + β * u₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        simp only [add_smul, mul_smul, smul_add]
        abel
    have hTF_empty : (sd2AnnTriFinset S_raw).filter (fun t => minSimpT t ⊆ F') = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      rw [Finset.mem_filter] at ht
      have hc4 := (hMinT t ht.1).2.1
      have hle := Finset.card_le_card ht.2
      omega
    have hCardGe2 : ∀ v ∈ sd2AnnVertFinset S_raw, 2 ≤ (minSimpV v).card := by
      intro v hv
      have hvJ := (hMinV v hv).2.1
      rcases hJ_nonempty (minSimpV v) hvJ with ⟨hin, hout, _⟩
      have h1 : 0 < (minSimpV v ∩ V_S₁).card := Finset.card_pos.mpr hin
      have h2 : 0 < (minSimpV v \ V_S₁).card := Finset.card_pos.mpr hout
      have hsum := Finset.card_inter_add_card_sdiff (minSimpV v) V_S₁
      omega
    have hVF_props : ∀ v ∈ (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ F'),
        v ∈ {y : R3 | y ∈ K₁.geomMap '' simplexCarrier K₁.n F' ∧ Ψ_K y = c_slit} ∧
        (minSimpV v).card ≤ 3 ∧ ((minSimpV v).card = 3 → minSimpV v = F') := by
      intro v hv
      rw [Finset.mem_filter] at hv
      rcases hv with ⟨hv_vert, hv_sub⟩
      rcases hMinV v hv_vert with ⟨hv_psi, _hv_J, hv_iff⟩
      have hv_tau : v ∈ K₁.geomMap '' simplexCarrier K₁.n F' :=
        (hv_iff F' (hJ_sub hF'_J)).mpr hv_sub
      have hle3 : (minSimpV v).card ≤ 3 := by
        have := Finset.card_le_card hv_sub; omega
      refine ⟨⟨hv_tau, hv_psi⟩, hle3, ?_⟩
      intro hc3
      exact Finset.eq_of_subset_of_card_le hv_sub (by omega)
    rcases hJ_nonempty F' hF'_J with ⟨_hF_in, _hF_out, t₁, ht₁_mem, hF_sub_t₁, ht₁_J⟩
    rcases hTetProps t₁ ht₁_mem ht₁_J with ⟨htet_card4, _htetDet, hTetCell_eq,
      _hB, _hTetInt, hOppHp, hPart_t₁, _hΨ0, _hΨ1, _hSlope, _hRayMono⟩
    have hsdiff_c1 : (tetFinset t₁ \ F').card = 1 := by
      rw [Finset.card_sdiff_of_subset hF_sub_t₁, htet_card4, hF'_card]
    rcases Finset.card_eq_one.mp hsdiff_c1 with ⟨u_opp, hu_opp_eq⟩
    have hu_opp_mem : u_opp ∈ tetFinset t₁ \ F' := by rw [hu_opp_eq]; simp
    have hu_opp_t₁ : u_opp ∈ tetFinset t₁ := (Finset.mem_sdiff.mp hu_opp_mem).1
    have hu_opp_notF : u_opp ∉ F' := (Finset.mem_sdiff.mp hu_opp_mem).2
    have hF_eq_sdiff : tetFinset t₁ \ {u_opp} = F' := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hxt, hxne⟩
        by_contra hxF
        have : x ∈ tetFinset t₁ \ F' := Finset.mem_sdiff.mpr ⟨hxt, hxF⟩
        rw [hu_opp_eq, Finset.mem_singleton] at this
        exact hxne this
      · intro hxF
        exact ⟨hF_sub_t₁ hxF, fun h => hu_opp_notF (h ▸ hxF)⟩
    let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
    let hp := sd2TetOppHalfspace K₁.pos t₁ u_opp
    rcases hOppHp u_opp hu_opp_t₁ with ⟨hhp_mem, _hhp_ne, hhp_iff⟩
    have hCover : ∀ y ∈ {y : R3 | y ∈ K₁.geomMap '' simplexCarrier K₁.n F' ∧ Ψ_K y = c_slit},
        y ∈ (↑((sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ F')) : Set R3) ∨
        ∃ e ∈ (annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F'),
          y ∈ convexHull ℝ (e : Set R3) := by
      rintro y ⟨hy_tauF, hy_psi⟩
      have hy_tet : y ∈ polyCellSet (tetCell T) := by
        rw [hTetCell_eq]
        exact Set.image_mono (hSimpMono hF_sub_t₁) hy_tauF
      have hy_hp : inner ℝ hp.1 y = hp.2 :=
        (hhp_iff y hy_tet).mpr (by rwa [hF_eq_sdiff])
      have hy_part : y ∈ {x : R3 | ∃ H ∈ cellsOfTet₁ t₁, x ∈ polyCellSet H} := by
        rw [← hPart_t₁.2.2]; exact hy_tet
      rcases hy_part with ⟨H, hH_mem, hy_H⟩
      have hH_sub_tet : polyCellSet H ⊆ polyCellSet (tetCell T) := by
        intro x hx; rw [hPart_t₁.2.2]; exact ⟨H, hH_mem, hx⟩
      have hStar_map : (t₁, H) ∈ stars.map (fun s => (s.1, s.2.1)) :=
        (hStarsIff t₁ H).mpr ⟨ht₁_mem, ht₁_J, hH_mem, ⟨y, hy_H, hy_psi⟩⟩
      rcases List.mem_map.mp hStar_map with ⟨s, hs_mem, hs_pair⟩
      have hs1 : s.1 = t₁ := (Prod.mk.inj hs_pair).1
      have hs2 : s.2.1 = H := (Prod.mk.inj hs_pair).2
      rcases hStarsSlice s hs_mem with ⟨w_H, d_H, hΨ_aff_H, hSliceStar⟩
      rw [hs2] at hΨ_aff_H hSliceStar
      let b_H : R3 := s.2.2.1
      let qs : List R3 := s.2.2.2
      have hy_PH : y ∈ {z : R3 | z ∈ polyCellSet H ∧ inner ℝ w_H z = c_slit - d_H} := by
        refine ⟨hy_H, ?_⟩
        have := hΨ_aff_H y hy_H
        linarith
      rw [hSliceStar.2.2.2.2.2.1] at hy_PH
      rcases hy_PH with ⟨t, ht_star, hy_tri⟩
      have ht_Sraw : t ∈ S_raw := by
        rw [hSraw_eq]; exact List.mem_flatMap.mpr ⟨s, hs_mem, ht_star⟩
      rcases List.mem_map.mp ht_star with ⟨j, _hj_fin, ht_eq⟩
      let q_a : R3 := qs[j.val]'j.isLt
      let q_b : R3 := qs[(j.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      have ht_def : t = (b_H, q_a, q_b) := ht_eq.symm
      have hbH_tet : b_H ∈ polyCellSet (tetCell T) :=
        hH_sub_tet (interior_subset hSliceStar.2.2.1)
      have hbH_le : inner ℝ hp.1 b_H ≤ hp.2 := hbH_tet hp hhp_mem
      have hbH_vert : b_H ∈ sd2AnnVertFinset S_raw := by
        simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
          List.mem_flatMap]
        exact ⟨t, ht_Sraw, by rw [ht_def]; simp⟩
      have hbH_minV : minSimpV b_H = tetFinset t₁ := by
        have := (hStarApex s hs_mem t ht_star).1
        rwa [hs1] at this
      have hbH_lt : inner ℝ hp.1 b_H < hp.2 := by
        rcases lt_or_eq_of_le hbH_le with hlt | heq
        · exact hlt
        · exfalso
          have hbH_tauF : b_H ∈ K₁.geomMap '' simplexCarrier K₁.n F' := by
            rw [← hF_eq_sdiff]; exact (hhp_iff b_H hbH_tet).mp heq
          have hbH_sub : minSimpV b_H ⊆ F' :=
            ((hMinV b_H hbH_vert).2.2 F' (hJ_sub hF'_J)).mp hbH_tauF
          rw [hbH_minV] at hbH_sub
          have := Finset.card_le_card hbH_sub
          omega
      have hqa_qs : q_a ∈ qs := List.getElem_mem j.isLt
      have hqb_qs : q_b ∈ qs := List.getElem_mem _
      have hqa_tet : q_a ∈ polyCellSet (tetCell T) :=
        hH_sub_tet (hSliceStar.2.2.2.2.1 q_a hqa_qs).1.1
      have hqb_tet : q_b ∈ polyCellSet (tetCell T) :=
        hH_sub_tet (hSliceStar.2.2.2.2.1 q_b hqb_qs).1.1
      have hqa_le : inner ℝ hp.1 q_a ≤ hp.2 := hqa_tet hp hhp_mem
      have hqb_le : inner ℝ hp.1 q_b ≤ hp.2 := hqb_tet hp hhp_mem
      have hqa_vert : q_a ∈ sd2AnnVertFinset S_raw := by
        simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
          List.mem_flatMap]
        exact ⟨t, ht_Sraw, by rw [ht_def]; simp⟩
      have hqb_vert : q_b ∈ sd2AnnVertFinset S_raw := by
        simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
          List.mem_flatMap]
        exact ⟨t, ht_Sraw, by rw [ht_def]; simp⟩
      rw [annTriSet, ht_def] at hy_tri
      dsimp only at hy_tri
      rcases hTriHull3 hy_tri with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hy_comb⟩
      have hinner_comb : inner ℝ hp.1 y =
          w₀ * inner ℝ hp.1 b_H + w₁ * inner ℝ hp.1 q_a + w₂ * inner ℝ hp.1 q_b := by
        rw [hy_comb, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right]
      have hp0_nn : 0 ≤ w₀ * (hp.2 - inner ℝ hp.1 b_H) := mul_nonneg hw₀ (by linarith)
      have hp1_nn : 0 ≤ w₁ * (hp.2 - inner ℝ hp.1 q_a) := mul_nonneg hw₁ (by linarith)
      have hp2_nn : 0 ≤ w₂ * (hp.2 - inner ℝ hp.1 q_b) := mul_nonneg hw₂ (by linarith)
      have hp_sum0 : w₀ * (hp.2 - inner ℝ hp.1 b_H) +
          w₁ * (hp.2 - inner ℝ hp.1 q_a) + w₂ * (hp.2 - inner ℝ hp.1 q_b) = 0 := by
        calc w₀ * (hp.2 - inner ℝ hp.1 b_H) +
              w₁ * (hp.2 - inner ℝ hp.1 q_a) + w₂ * (hp.2 - inner ℝ hp.1 q_b)
            = (w₀ + w₁ + w₂) * hp.2 -
                (w₀ * inner ℝ hp.1 b_H + w₁ * inner ℝ hp.1 q_a + w₂ * inner ℝ hp.1 q_b) := by ring
          _ = 1 * hp.2 - inner ℝ hp.1 y := by rw [hw_sum, hinner_comb]
          _ = 0 := by linarith
      have hw₀_zero : w₀ = 0 := by
        have hmul0 : w₀ * (hp.2 - inner ℝ hp.1 b_H) = 0 := by linarith
        exact (mul_eq_zero.mp hmul0).resolve_right (by linarith)
      subst hw₀_zero
      rw [zero_smul, zero_add] at hy_comb
      rcases eq_or_lt_of_le hw₂ with rfl | hw₂_pos
      · have hw₁_one : w₁ = 1 := by linarith
        subst hw₁_one
        rw [one_smul, zero_smul, add_zero] at hy_comb
        subst hy_comb
        left
        simp only [Finset.mem_coe, Finset.mem_filter]
        exact ⟨hqa_vert, ((hMinV q_a hqa_vert).2.2 F' (hJ_sub hF'_J)).mp hy_tauF⟩
      · rcases eq_or_lt_of_le hw₁ with rfl | hw₁_pos
        · have hw₂_one : w₂ = 1 := by linarith
          subst hw₂_one
          rw [zero_smul, one_smul, zero_add] at hy_comb
          subst hy_comb
          left
          simp only [Finset.mem_coe, Finset.mem_filter]
          exact ⟨hqb_vert, ((hMinV q_b hqb_vert).2.2 F' (hJ_sub hF'_J)).mp hy_tauF⟩
        · have hqa_hp : inner ℝ hp.1 q_a = hp.2 := by
            have hmul1 : w₁ * (hp.2 - inner ℝ hp.1 q_a) = 0 := by linarith
            have := (mul_eq_zero.mp hmul1).resolve_left (ne_of_gt hw₁_pos)
            linarith
          have hqb_hp : inner ℝ hp.1 q_b = hp.2 := by
            have hmul2 : w₂ * (hp.2 - inner ℝ hp.1 q_b) = 0 := by linarith
            have := (mul_eq_zero.mp hmul2).resolve_left (ne_of_gt hw₂_pos)
            linarith
          have hqa_tauF : q_a ∈ K₁.geomMap '' simplexCarrier K₁.n F' := by
            rw [← hF_eq_sdiff]; exact (hhp_iff q_a hqa_tet).mp hqa_hp
          have hqb_tauF : q_b ∈ K₁.geomMap '' simplexCarrier K₁.n F' := by
            rw [← hF_eq_sdiff]; exact (hhp_iff q_b hqb_tet).mp hqb_hp
          right
          let e : Finset R3 := {q_a, q_b}
          have he_undir : e ∈ annUndirEdges S_raw := by
            simp only [annUndirEdges, Finset.mem_image, List.mem_toFinset, annDirEdges,
              List.mem_flatMap]
            refine ⟨(q_a, q_b), ⟨t, ht_Sraw, ?_⟩, rfl⟩
            rw [ht_def]; simp
          have he_subF : minSimpE e ⊆ F' := by
            apply ((hMinE e he_undir).2.2 F' (hJ_sub hF'_J)).mp
            intro z hz
            simp only [e, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl
            · exact hqa_tauF
            · exact hqb_tauF
          refine ⟨e, Finset.mem_filter.mpr ⟨he_undir, he_subF⟩, ?_⟩
          simp only [e, Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
          exact ⟨w₁, w₂, hw₁, le_of_lt hw₂_pos, by linarith, hy_comb.symm⟩
    have hTauConv : Convex ℝ (K₁.geomMap '' simplexCarrier K₁.n F') := by
      rintro x ⟨wx, hwx, rfl⟩ z ⟨wz, hwz, rfl⟩ α β hα hβ hαβ
      refine ⟨α • wx + β • wz, ?_, ?_⟩
      · refine ⟨fun i => add_nonneg (mul_nonneg hα (hwx.1 i)) (mul_nonneg hβ (hwz.1 i)), ?_, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hwx.2.1, hwz.2.1]
          linarith
        · intro i hi; simp [hwx.2.2 i hi, hwz.2.2 i hi]
      · unfold CombMan3.geomMap
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
          Finset.sum_add_distrib, ← Finset.smul_sum]
    have hEdges_KF : ∀ e ∈ (annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F'),
        ∃ u ∈ (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ F'),
        ∃ w ∈ (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ F'),
          u ≠ w ∧ (e : Set R3) = {u, w} ∧
          segment ℝ u w ⊆ {y : R3 | y ∈ K₁.geomMap '' simplexCarrier K₁.n F' ∧ Ψ_K y = c_slit} ∧
          ∀ v ∈ (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ F'),
            v ∈ segment ℝ u w → v = u ∨ v = w := by
      intro e he
      rw [Finset.mem_filter] at he
      rcases he with ⟨he_undir, he_subF⟩
      have hbiU := (hMinE e he_undir).1
      simp only [annUndirEdges, Finset.mem_image, List.mem_toFinset, annDirEdges,
        List.mem_flatMap] at he_undir
      rcases he_undir with ⟨d, ⟨t_e, hte_Sraw, hd_cases⟩, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_cases
      let u : R3 := d.1
      let w : R3 := d.2
      have hnot_col_te : ¬ Collinear ℝ ({t_e.1, t_e.2.1, t_e.2.2} : Set R3) :=
        hSurf.2.2.1 t_e hte_Sraw
      have huw_ne : u ≠ w := by
        intro heq
        apply hnot_col_te
        rcases hd_cases with hd1 | hd2 | hd3
        · have heq' : t_e.1 = t_e.2.1 :=
            (congrArg Prod.fst hd1).symm.trans (heq.trans (congrArg Prod.snd hd1))
          have hset2 : ({t_e.1, t_e.2.1, t_e.2.2} : Set R3) = {t_e.2.1, t_e.2.2} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rw [heq']; tauto
          rw [hset2]; exact collinear_pair ℝ t_e.2.1 t_e.2.2
        · have heq' : t_e.2.1 = t_e.2.2 :=
            (congrArg Prod.fst hd2).symm.trans (heq.trans (congrArg Prod.snd hd2))
          have hset2 : ({t_e.1, t_e.2.1, t_e.2.2} : Set R3) = {t_e.1, t_e.2.2} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rw [heq']; tauto
          rw [hset2]; exact collinear_pair ℝ t_e.1 t_e.2.2
        · have heq' : t_e.2.2 = t_e.1 :=
            (congrArg Prod.fst hd3).symm.trans (heq.trans (congrArg Prod.snd hd3))
          have hset2 : ({t_e.1, t_e.2.1, t_e.2.2} : Set R3) = {t_e.1, t_e.2.1} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rw [heq']; tauto
          rw [hset2]; exact collinear_pair ℝ t_e.1 t_e.2.1
      have hu_te : u ∈ ({t_e.1, t_e.2.1, t_e.2.2} : Set R3) := by
        rcases hd_cases with rfl | rfl | rfl <;> simp [u]
      have hw_te : w ∈ ({t_e.1, t_e.2.1, t_e.2.2} : Set R3) := by
        rcases hd_cases with rfl | rfl | rfl <;> simp [w]
      have hu_vert : u ∈ sd2AnnVertFinset S_raw := by
        simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
          List.mem_flatMap]
        exact ⟨t_e, hte_Sraw, by rcases hd_cases with rfl | rfl | rfl <;> simp [u]⟩
      have hw_vert : w ∈ sd2AnnVertFinset S_raw := by
        simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
          List.mem_flatMap]
        exact ⟨t_e, hte_Sraw, by rcases hd_cases with rfl | rfl | rfl <;> simp [w]⟩
      have hu_subF : minSimpV u ⊆ F' := by
        rw [hbiU] at he_subF
        exact Finset.Subset.trans (Finset.subset_biUnion_of_mem minSimpV (by simp [u])) he_subF
      have hw_subF : minSimpV w ⊆ F' := by
        rw [hbiU] at he_subF
        exact Finset.Subset.trans (Finset.subset_biUnion_of_mem minSimpV (by simp [w])) he_subF
      have hu_VF : u ∈ (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ F') :=
        Finset.mem_filter.mpr ⟨hu_vert, hu_subF⟩
      have hw_VF : w ∈ (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ F') :=
        Finset.mem_filter.mpr ⟨hw_vert, hw_subF⟩
      have hu_tauF : u ∈ K₁.geomMap '' simplexCarrier K₁.n F' := (hVF_props u hu_VF).1.1
      have hw_tauF : w ∈ K₁.geomMap '' simplexCarrier K₁.n F' := (hVF_props w hw_VF).1.1
      have hseg_tauF : segment ℝ u w ⊆ K₁.geomMap '' simplexCarrier K₁.n F' :=
        hTauConv.segment_subset hu_tauF hw_tauF
      have hseg_tri : segment ℝ u w ⊆ annTriSet t_e :=
        (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ hu_te) (subset_convexHull ℝ _ hw_te)
      have hte_star_ex : ∃ s' ∈ stars, t_e ∈ pullbackStarTris s'.2.2.1 s'.2.2.2 := by
        have := hte_Sraw
        rw [hSraw_eq, List.mem_flatMap] at this
        exact this
      rcases hte_star_ex with ⟨s', hs'_mem, hte_star⟩
      rcases hStarsSlice s' hs'_mem with ⟨w_H', d_H', hΨ_aff', hSlice'⟩
      have hseg_KF : segment ℝ u w ⊆
          {y : R3 | y ∈ K₁.geomMap '' simplexCarrier K₁.n F' ∧ Ψ_K y = c_slit} := by
        intro z hz
        refine ⟨hseg_tauF hz, ?_⟩
        have hz_PH' : z ∈ {y : R3 | y ∈ polyCellSet s'.2.1 ∧ inner ℝ w_H' y = c_slit - d_H'} := by
          rw [hSlice'.2.2.2.2.2.1]
          exact ⟨t_e, hte_star, hseg_tri hz⟩
        have := hΨ_aff' z hz_PH'.1
        have := hz_PH'.2
        linarith
      refine ⟨u, hu_VF, w, hw_VF, huw_ne, by simp [u, w], hseg_KF, ?_⟩
      intro v hv_VF hv_seg
      have hv_vert : v ∈ sd2AnnVertFinset S_raw := (Finset.mem_filter.mp hv_VF).1
      simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
        List.mem_flatMap] at hv_vert
      rcases hv_vert with ⟨t_v, htv_Sraw, hv_tv_list⟩
      have hv_tv : v ∈ ({t_v.1, t_v.2.1, t_v.2.2} : Set R3) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_tv_list
        simpa using hv_tv_list
      have hnot_col_tv : ¬ Collinear ℝ ({t_v.1, t_v.2.1, t_v.2.2} : Set R3) :=
        hSurf.2.2.1 t_v htv_Sraw
      have hv_inter : v ∈ annTriSet t_v ∩ annTriSet t_e :=
        ⟨subset_convexHull ℝ _ hv_tv, hseg_tri hv_seg⟩
      rw [hSurf.2.2.2.1 t_v htv_Sraw t_e hte_Sraw] at hv_inter
      have hv_in_te : v ∈ ({t_e.1, t_e.2.1, t_e.2.2} : Set R3) := by
        by_contra hv_not_te
        rcases hv_tv with rfl | rfl | rfl
        · have hsub2 : ({t_v.1, t_v.2.1, t_v.2.2} : Set R3) ∩ {t_e.1, t_e.2.1, t_e.2.2} ⊆
              {t_v.2.1, t_v.2.2} := by
            intro x hx
            rcases hx with ⟨hx1, hx2⟩
            rcases hx1 with rfl | hx_rest
            · exact absurd hx2 hv_not_te
            · exact hx_rest
          have hv_seg2 : t_v.1 ∈ segment ℝ t_v.2.1 t_v.2.2 := by
            rw [← convexHull_pair]; exact convexHull_mono hsub2 hv_inter
          exact hNotMemSeg hnot_col_tv hv_seg2
        · have hsub2 : ({t_v.1, t_v.2.1, t_v.2.2} : Set R3) ∩ {t_e.1, t_e.2.1, t_e.2.2} ⊆
              {t_v.1, t_v.2.2} := by
            intro x hx
            rcases hx with ⟨hx1, hx2⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 ⊢
            rcases hx1 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hx2 hv_not_te
            · exact Or.inr rfl
          have hv_seg2 : t_v.2.1 ∈ segment ℝ t_v.1 t_v.2.2 := by
            rw [← convexHull_pair]; exact convexHull_mono hsub2 hv_inter
          have hperm : ({t_v.2.1, t_v.1, t_v.2.2} : Set R3) = {t_v.1, t_v.2.1, t_v.2.2} := by
            ext; simp; tauto
          exact hNotMemSeg (hperm.symm ▸ hnot_col_tv) hv_seg2
        · have hsub2 : ({t_v.1, t_v.2.1, t_v.2.2} : Set R3) ∩ {t_e.1, t_e.2.1, t_e.2.2} ⊆
              {t_v.1, t_v.2.1} := by
            intro x hx
            rcases hx with ⟨hx1, hx2⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 ⊢
            rcases hx1 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hx2 hv_not_te
          have hv_seg2 : t_v.2.2 ∈ segment ℝ t_v.1 t_v.2.1 := by
            rw [← convexHull_pair]; exact convexHull_mono hsub2 hv_inter
          have hperm : ({t_v.2.2, t_v.1, t_v.2.1} : Set R3) = {t_v.1, t_v.2.1, t_v.2.2} := by
            ext; simp; tauto
          exact hNotMemSeg (hperm.symm ▸ hnot_col_tv) hv_seg2
      rcases hd_cases with hd1 | hd2 | hd3
      · have hu_eq : u = t_e.1 := congrArg Prod.fst hd1
        have hw_eq : w = t_e.2.1 := congrArg Prod.snd hd1
        rw [hu_eq, hw_eq] at hv_seg ⊢
        rcases hv_in_te with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso
          have hperm : ({t_e.2.2, t_e.1, t_e.2.1} : Set R3) = {t_e.1, t_e.2.1, t_e.2.2} := by
            ext; simp; tauto
          exact hNotMemSeg (hperm.symm ▸ hnot_col_te) hv_seg
      · have hu_eq : u = t_e.2.1 := congrArg Prod.fst hd2
        have hw_eq : w = t_e.2.2 := congrArg Prod.snd hd2
        rw [hu_eq, hw_eq] at hv_seg ⊢
        rcases hv_in_te with rfl | rfl | rfl
        · exact absurd hv_seg (hNotMemSeg hnot_col_te)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · have hu_eq : u = t_e.2.2 := congrArg Prod.fst hd3
        have hw_eq : w = t_e.1 := congrArg Prod.snd hd3
        rw [hu_eq, hw_eq] at hv_seg ⊢
        rcases hv_in_te with rfl | rfl | rfl
        · exact Or.inr rfl
        · exfalso
          have hperm : ({t_e.2.1, t_e.2.2, t_e.1} : Set R3) = {t_e.1, t_e.2.1, t_e.2.2} := by
            ext; simp; tauto
          exact hNotMemSeg (hperm.symm ▸ hnot_col_te) hv_seg
        · exact Or.inl rfl
    exact ⟨hTF_empty, hCardGe2, hVF_props, hCover, hEdges_KF⟩
  
  have h_s2 : ∀ F' ∈ J_sgn, F'.card = 3 →
      let K_F : Set R3 := {y : R3 | y ∈ K₁.geomMap '' simplexCarrier K₁.n F' ∧ Ψ_K y = c_slit}
      ∃ (v_dir : R3) (E₀ E₁ : Finset (Fin K₁.n)) (y₀ y₁ : R3),
        E₀ ∈ J_sgn ∧ E₁ ∈ J_sgn ∧ E₀ ⊆ F' ∧ E₁ ⊆ F' ∧
        E₀.card = 2 ∧ E₁.card = 2 ∧ E₀ ≠ E₁ ∧
        (∀ E ∈ J_sgn, E ⊆ F' → E.card = 2 → E = E₀ ∨ E = E₁) ∧
        y₀ ∈ K₁.geomMap '' simplexCarrier K₁.n E₀ ∧ Ψ_K y₀ = c_slit ∧
        y₁ ∈ K₁.geomMap '' simplexCarrier K₁.n E₁ ∧ Ψ_K y₁ = c_slit ∧
        y₀ ≠ y₁ ∧
        Set.InjOn (fun y : R3 => inner ℝ v_dir y) K_F ∧
        (fun y : R3 => inner ℝ v_dir y) '' K_F =
          Set.Icc (min (inner ℝ v_dir y₀) (inner ℝ v_dir y₁))
                  (max (inner ℝ v_dir y₀) (inner ℝ v_dir y₁)) := by
    intro F' hF'_J hF'_card
    dsimp only
    rcases hSpec with ⟨hc_pos, hc_lt1, _hSurf, _hNodupTets, _hInjGeom, hContΨ,
      _hJ_sub, hJ_nonempty, hJ_down, hTetProps, _hStarsNodup, _hSraw_eq, _hStarsIff,
      _hStarsSlice, _hMinV, _hMinE, _hMinT, _hStarApex⟩
    have hBary2_mem : ∀ (u₀ u₁ : Fin K₁.n) (S : Finset (Fin K₁.n)) (a b : ℝ),
        u₀ ∈ S → u₁ ∈ S → 0 ≤ a → 0 ≤ b → a + b = 1 →
        a • K₁.pos u₀ + b • K₁.pos u₁ ∈ K₁.geomMap '' simplexCarrier K₁.n S := by
      intro u₀ u₁ S a b hu₀ hu₁ ha hb hab
      rcases hBary2 u₀ u₁ S a b hu₀ hu₁ ha hb hab with ⟨hw, hgw⟩
      exact ⟨_, hw, hgw⟩
    have hBary3 : ∀ (u₀ u₁ v₀ : Fin K₁.n) (S : Finset (Fin K₁.n)) (a b c : ℝ),
        u₀ ∈ S → u₁ ∈ S → v₀ ∈ S → 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
        (fun i : Fin K₁.n =>
          (if i = u₀ then a else 0) + (if i = u₁ then b else 0) + (if i = v₀ then c else 0)) ∈
          simplexCarrier K₁.n S ∧
        K₁.geomMap (fun i : Fin K₁.n =>
          (if i = u₀ then a else 0) + (if i = u₁ then b else 0) + (if i = v₀ then c else 0)) =
          a • K₁.pos u₀ + b • K₁.pos u₁ + c • K₁.pos v₀ := by
      intro u₀ u₁ v₀ S a b c hu₀ hu₁ hv₀ ha hb hc habc
      constructor
      · refine ⟨fun i => add_nonneg
          (add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith))
          (by split_ifs <;> linarith), ?_, ?_⟩
        · rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; simp [habc]
        · intro i hi
          have h0 : i ≠ u₀ := fun h => hi (h ▸ hu₀)
          have h1 : i ≠ u₁ := fun h => hi (h ▸ hu₁)
          have h2 : i ≠ v₀ := fun h => hi (h ▸ hv₀)
          simp [h0, h1, h2]
      · simp only [CombMan3.geomMap, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hSimpBary : ∀ S : Finset (Fin K₁.n), S.Nonempty →
        simpBarycenter K₁.n S ∈ simplexCarrier K₁.n S := by
      intro S hS
      refine ⟨fun i => by simp only [simpBarycenter]; split_ifs <;> positivity, ?_,
        fun i hi => by simp [simpBarycenter, hi]⟩
      rw [← Finset.sum_subset (Finset.subset_univ S)
        (fun i _ hi => by simp [simpBarycenter, hi])]
      have hcongr : ∑ i ∈ S, simpBarycenter K₁.n S i = ∑ _i ∈ S, (1 : ℝ) / (S.card : ℝ) :=
        Finset.sum_congr rfl (fun i hi => by simp [simpBarycenter, hi])
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
      exact mul_one_div_cancel (ne_of_gt hpos)
    rcases hJ_nonempty F' hF'_J with ⟨hF_in, hF_out, t₁, ht₁_mem, hF_sub_t₁, ht₁_J⟩
    rcases hTetProps t₁ ht₁_mem ht₁_J with ⟨htet_card4, _htetDet, hTetCell_eq,
      ⟨B, hContB, hB_inv⟩, _hTetInt, hOppHp, _hPart_t₁, hΨ0, hΨ1, _hSlope, hRayMono⟩
    have hsdiff_c1 : (tetFinset t₁ \ F').card = 1 := by
      rw [Finset.card_sdiff_of_subset hF_sub_t₁, htet_card4, hF'_card]
    rcases Finset.card_eq_one.mp hsdiff_c1 with ⟨u_opp, hu_opp_eq⟩
    have hu_opp_mem : u_opp ∈ tetFinset t₁ \ F' := by rw [hu_opp_eq]; simp
    have hu_opp_t₁ : u_opp ∈ tetFinset t₁ := (Finset.mem_sdiff.mp hu_opp_mem).1
    have hu_opp_notF : u_opp ∉ F' := (Finset.mem_sdiff.mp hu_opp_mem).2
    have hF_eq_sdiff : tetFinset t₁ \ {u_opp} = F' := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hxt, hxne⟩
        by_contra hxF
        have : x ∈ tetFinset t₁ \ F' := Finset.mem_sdiff.mpr ⟨hxt, hxF⟩
        rw [hu_opp_eq, Finset.mem_singleton] at this
        exact hxne this
      · intro hxF
        exact ⟨hF_sub_t₁ hxF, fun h => hu_opp_notF (h ▸ hxF)⟩
    let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
    let hp := sd2TetOppHalfspace K₁.pos t₁ u_opp
    let n_opp : R3 := hp.1
    rcases hOppHp u_opp hu_opp_t₁ with ⟨_hhp_mem, hn_opp_ne, hhp_iff⟩
    have hTauF_sub_tet : K₁.geomMap '' simplexCarrier K₁.n F' ⊆ polyCellSet (tetCell T) := by
      rw [hTetCell_eq]; exact Set.image_mono (hSimpMono hF_sub_t₁)
    have hTet_sub_car : polyCellSet (tetCell T) ⊆ K₁.geomMap '' K₁.carrier := by
      rw [hTetCell_eq]; exact Set.image_mono (fun w hw => ⟨t₁, ht₁_mem, hw⟩)
    have hhp_tauF : ∀ z ∈ K₁.geomMap '' simplexCarrier K₁.n F', inner ℝ n_opp z = hp.2 := by
      intro z hz
      exact (hhp_iff z (hTauF_sub_tet hz)).mpr (by rwa [hF_eq_sdiff])
    let q₀_star : R3 := K₁.geomMap (simpBarycenter K₁.n (F' ∩ V_S₁))
    let q₁_star : R3 := K₁.geomMap (simpBarycenter K₁.n (F' \ V_S₁))
    have hq₀s_F : q₀_star ∈ K₁.geomMap '' simplexCarrier K₁.n F' :=
      ⟨_, hSimpMono Finset.inter_subset_left (hSimpBary _ hF_in), rfl⟩
    have hq₁s_F : q₁_star ∈ K₁.geomMap '' simplexCarrier K₁.n F' :=
      ⟨_, hSimpMono Finset.sdiff_subset (hSimpBary _ hF_out), rfl⟩
    have hq₀s_in : q₀_star ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁) :=
      ⟨_, hSimpMono (Finset.inter_subset_inter_right hF_sub_t₁) (hSimpBary _ hF_in), rfl⟩
    have hq₁s_out : q₁_star ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ V_S₁) :=
      ⟨_, hSimpMono (Finset.sdiff_subset_sdiff hF_sub_t₁ Finset.Subset.rfl) (hSimpBary _ hF_out), rfl⟩
    have hΨ_q₀s : Ψ_K q₀_star = 0 := hΨ0 q₀_star hq₀s_in
    have hΨ_q₁s : Ψ_K q₁_star = 1 := hΨ1 q₁_star hq₁s_out
    let d_F : R3 := q₁_star - q₀_star
    have hd_F_ne : d_F ≠ 0 := by
      intro h0
      have heq : q₁_star = q₀_star := sub_eq_zero.mp h0
      have := congrArg Ψ_K heq
      linarith
    have hn_orth_d : inner ℝ n_opp d_F = 0 := by
      dsimp only [d_F]
      rw [inner_sub_right, hhp_tauF q₁_star hq₁s_F, hhp_tauF q₀_star hq₀s_F, sub_self]
    let v_dir : R3 := crossR3 n_opp d_F
    have hInnerR3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
      intro x y
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [mul_comm]
    have hGramCross : ∀ (n d u : R3) (i : Fin 3),
        ((inner ℝ n n) * (inner ℝ d d) - (inner ℝ n d) ^ 2) * u i =
          ((inner ℝ d d) * (inner ℝ n u) - (inner ℝ n d) * (inner ℝ d u)) * n i +
          ((inner ℝ n n) * (inner ℝ d u) - (inner ℝ n d) * (inner ℝ n u)) * d i +
          (inner ℝ (crossR3 n d) u) * (crossR3 n d) i := by
      intro n d u i
      simp only [hInnerR3]
      fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
    let K_F : Set R3 := {y : R3 | y ∈ K₁.geomMap '' simplexCarrier K₁.n F' ∧ Ψ_K y = c_slit}
    have hInj_KF : Set.InjOn (fun y : R3 => inner ℝ v_dir y) K_F := by
      intro y_a hya y_b hyb hℓ_eq
      dsimp only at hℓ_eq
      let u : R3 := y_b - y_a
      have hn_u : inner ℝ n_opp u = 0 := by
        dsimp only [u]
        rw [inner_sub_right, hhp_tauF y_b hyb.1, hhp_tauF y_a hya.1, sub_self]
      have hv_u : inner ℝ v_dir u = 0 := by
        dsimp only [u]; rw [inner_sub_right, hℓ_eq, sub_self]
      have hn_pos : 0 < inner ℝ n_opp n_opp := by
        rcases lt_or_eq_of_le (@real_inner_self_nonneg _ _ _ n_opp) with h | h
        · exact h
        · exact absurd (inner_self_eq_zero.mp h.symm) hn_opp_ne
      have hd_pos : 0 < inner ℝ d_F d_F := by
        rcases lt_or_eq_of_le (@real_inner_self_nonneg _ _ _ d_F) with h | h
        · exact h
        · exact absurd (inner_self_eq_zero.mp h.symm) hd_F_ne
      let s : ℝ := inner ℝ d_F u / inner ℝ d_F d_F
      have hu_eq_sd : u = s • d_F := by
        ext i
        have hid := hGramCross n_opp d_F u i
        change ((inner ℝ n_opp n_opp) * (inner ℝ d_F d_F) - (inner ℝ n_opp d_F) ^ 2) * u i =
          ((inner ℝ d_F d_F) * (inner ℝ n_opp u) - (inner ℝ n_opp d_F) * (inner ℝ d_F u)) * n_opp i +
          ((inner ℝ n_opp n_opp) * (inner ℝ d_F u) - (inner ℝ n_opp d_F) * (inner ℝ n_opp u)) * d_F i +
          (inner ℝ v_dir u) * v_dir i at hid
        rw [hn_orth_d, hn_u, hv_u] at hid
        have hnn_ne : inner ℝ n_opp n_opp ≠ 0 := ne_of_gt hn_pos
        have hdd_ne : inner ℝ d_F d_F ≠ 0 := ne_of_gt hd_pos
        have hid_mul : inner ℝ n_opp n_opp * (inner ℝ d_F d_F * u i - inner ℝ d_F u * d_F i) = 0 := by
          linarith
        have hlin : inner ℝ d_F d_F * u i - inner ℝ d_F u * d_F i = 0 :=
          (mul_eq_zero.mp hid_mul).resolve_left hnn_ne
        change u i = s * d_F i
        dsimp only [s]
        field_simp [hdd_ne]
        linarith
      rcases lt_trichotomy s 0 with hs_neg | hs0 | hs_pos
      · exfalso
        have hdiff : y_a - y_b = (-s) • (q₁_star - q₀_star) := by
          calc y_a - y_b = -u := by dsimp only [u]; abel
            _ = -(s • d_F) := by rw [hu_eq_sd]
            _ = (-s) • (q₁_star - q₀_star) := by rw [neg_smul]
        have hstrict := hRayMono q₀_star hq₀s_in q₁_star hq₁s_out
          y_b (hTauF_sub_tet hyb.1) y_a (hTauF_sub_tet hya.1) (-s) (by linarith) hdiff
          (by rw [hyb.2]; exact hc_lt1)
        rw [hya.2, hyb.2] at hstrict; exact lt_irrefl _ hstrict
      · rw [hs0, zero_smul] at hu_eq_sd
        exact (sub_eq_zero.mp hu_eq_sd).symm
      · exfalso
        have hstrict := hRayMono q₀_star hq₀s_in q₁_star hq₁s_out
          y_a (hTauF_sub_tet hya.1) y_b (hTauF_sub_tet hyb.1) s hs_pos hu_eq_sd
          (by rw [hya.2]; exact hc_lt1)
        rw [hya.2, hyb.2] at hstrict; exact lt_irrefl _ hstrict
    have hSimpClosed : IsClosed (simplexCarrier K₁.n F') := by
      have heq_set : simplexCarrier K₁.n F' =
          (⋂ i : Fin K₁.n, {w : Fin K₁.n → ℝ | 0 ≤ w i}) ∩
          {w : Fin K₁.n → ℝ | ∑ i : Fin K₁.n, w i = 1} ∩
          (⋂ i : Fin K₁.n, {w : Fin K₁.n → ℝ | i ∉ F' → w i = 0}) := by
        ext w
        simp only [simplexCarrier, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        tauto
      rw [heq_set]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
        (isClosed_iInter fun i => ?_)
      by_cases hi : i ∈ F'
      · have h_univ : {w : Fin K₁.n → ℝ | i ∉ F' → w i = 0} = Set.univ := by ext w; simp [hi]
        rw [h_univ]; exact isClosed_univ
      · have h_eq0 : {w : Fin K₁.n → ℝ | i ∉ F' → w i = 0} = {w : Fin K₁.n → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [h_eq0]; exact isClosed_eq (continuous_apply i) continuous_const
    have hSimpComp : IsCompact (simplexCarrier K₁.n F') := by
      refine IsCompact.of_isClosed_subset
        (isCompact_univ_pi fun _ : Fin K₁.n => isCompact_Icc (a := (0 : ℝ)) (b := 1))
        hSimpClosed ?_
      intro w hw i _
      exact ⟨hw.1 i, by
        rw [← hw.2.1]
        exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩
    have hContGeom : Continuous K₁.geomMap :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
    let τ_F : Set R3 := K₁.geomMap '' simplexCarrier K₁.n F'
    have hCompTau : IsCompact τ_F := hSimpComp.image hContGeom
    letI : CompactSpace τ_F := isCompact_iff_compactSpace.mp hCompTau
    have hContΨ_tau : Continuous (τ_F.domRestrict Ψ_K) :=
      continuousOn_iff_continuous_domRestrict.mp
        (hContΨ.mono (Set.Subset.trans hTauF_sub_tet hTet_sub_car))
    let Z_sub : Set τ_F := {q : τ_F | τ_F.domRestrict Ψ_K q = c_slit}
    have hCompZ : IsCompact Z_sub :=
      (isClosed_eq hContΨ_tau continuous_const).isCompact
    have hKF_eq_img : K_F = Subtype.val '' Z_sub := by
      ext y
      constructor
      · rintro ⟨hy1, hy2⟩; exact ⟨⟨y, hy1⟩, hy2, rfl⟩
      · rintro ⟨⟨y, hy1⟩, hy2, rfl⟩; exact ⟨hy1, hy2⟩
    have hCompKF : IsCompact K_F := hKF_eq_img ▸ hCompZ.image continuous_subtype_val
    have _hCS_KF : CompactSpace K_F := isCompact_iff_compactSpace.mp hCompKF
    have hCard_sum : (F' ∩ V_S₁).card + (F' \ V_S₁).card = 3 := by
      rw [Finset.card_inter_add_card_sdiff, hF'_card]
    have hc_in_pos : 0 < (F' ∩ V_S₁).card := Finset.card_pos.mpr hF_in
    have hc_out_pos : 0 < (F' \ V_S₁).card := Finset.card_pos.mpr hF_out
    have hSplit : ∃ (u₀ u₁ v₀ : Fin K₁.n),
        u₀ ≠ u₁ ∧ u₀ ≠ v₀ ∧ u₁ ≠ v₀ ∧ F' = {u₀, u₁, v₀} ∧
        ((u₀ ∈ V_S₁ ∧ u₁ ∈ V_S₁ ∧ v₀ ∉ V_S₁) ∨ (u₀ ∉ V_S₁ ∧ u₁ ∉ V_S₁ ∧ v₀ ∈ V_S₁)) := by
      have h21_or_12 : ((F' ∩ V_S₁).card = 2 ∧ (F' \ V_S₁).card = 1) ∨
          ((F' ∩ V_S₁).card = 1 ∧ (F' \ V_S₁).card = 2) := by omega
      rcases h21_or_12 with ⟨hc2, hc1⟩ | ⟨hc1, hc2⟩
      · rcases Finset.card_eq_two.mp hc2 with ⟨u₀, u₁, hu01, hpair⟩
        rcases Finset.card_eq_one.mp hc1 with ⟨v₀, hsing⟩
        have hu₀_in : u₀ ∈ F' ∩ V_S₁ := by rw [hpair]; simp
        have hu₁_in : u₁ ∈ F' ∩ V_S₁ := by rw [hpair]; simp
        have hv₀_out : v₀ ∈ F' \ V_S₁ := by rw [hsing]; simp
        have hu₀_V : u₀ ∈ V_S₁ := (Finset.mem_inter.mp hu₀_in).2
        have hu₁_V : u₁ ∈ V_S₁ := (Finset.mem_inter.mp hu₁_in).2
        have hv₀_notV : v₀ ∉ V_S₁ := (Finset.mem_sdiff.mp hv₀_out).2
        refine ⟨u₀, u₁, v₀, hu01, fun h => hv₀_notV (h ▸ hu₀_V), fun h => hv₀_notV (h ▸ hu₁_V), ?_,
          Or.inl ⟨hu₀_V, hu₁_V, hv₀_notV⟩⟩
        ext x
        rw [← hSimpSplit F', hpair, hsing]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      · rcases Finset.card_eq_two.mp hc2 with ⟨u₀, u₁, hu01, hpair⟩
        rcases Finset.card_eq_one.mp hc1 with ⟨v₀, hsing⟩
        have hu₀_out : u₀ ∈ F' \ V_S₁ := by rw [hpair]; simp
        have hu₁_out : u₁ ∈ F' \ V_S₁ := by rw [hpair]; simp
        have hv₀_in : v₀ ∈ F' ∩ V_S₁ := by rw [hsing]; simp
        have hu₀_notV : u₀ ∉ V_S₁ := (Finset.mem_sdiff.mp hu₀_out).2
        have hu₁_notV : u₁ ∉ V_S₁ := (Finset.mem_sdiff.mp hu₁_out).2
        have hv₀_V : v₀ ∈ V_S₁ := (Finset.mem_inter.mp hv₀_in).2
        refine ⟨u₀, u₁, v₀, hu01, fun h => hu₀_notV (h ▸ hv₀_V), fun h => hu₁_notV (h ▸ hv₀_V), ?_,
          Or.inr ⟨hu₀_notV, hu₁_notV, hv₀_V⟩⟩
        ext x
        rw [← hSimpSplit F', hsing, hpair]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
    rcases hSplit with ⟨u₀, u₁, v₀, hu01, hu0v, hu1v, hF_eq3, hSides⟩
    let E₀ : Finset (Fin K₁.n) := {u₀, v₀}
    let E₁ : Finset (Fin K₁.n) := {u₁, v₀}
    have hE₀_sub : E₀ ⊆ F' := by
      rw [hF_eq3]; intro x hx; simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have hE₁_sub : E₁ ⊆ F' := by
      rw [hF_eq3]; intro x hx; simp only [E₁, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have hE₀_c2 : E₀.card = 2 := Finset.card_pair hu0v
    have hE₁_c2 : E₁.card = 2 := Finset.card_pair hu1v
    have hE_ne : E₀ ≠ E₁ := by
      intro heq
      have : u₀ ∈ E₁ := heq ▸ (by simp [E₀])
      simp only [E₁, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact hu01 rfl
      · exact hu0v rfl
    have hE₀_J : E₀ ∈ J_sgn := by
      rcases hSides with ⟨hu₀_V, _hu₁_V, hv₀_notV⟩ | ⟨hu₀_notV, _hu₁_notV, hv₀_V⟩
      · exact hJ_down F' hF'_J E₀ hE₀_sub
          ⟨u₀, Finset.mem_inter.mpr ⟨by simp [E₀], hu₀_V⟩⟩
          ⟨v₀, Finset.mem_sdiff.mpr ⟨by simp [E₀], hv₀_notV⟩⟩
      · exact hJ_down F' hF'_J E₀ hE₀_sub
          ⟨v₀, Finset.mem_inter.mpr ⟨by simp [E₀], hv₀_V⟩⟩
          ⟨u₀, Finset.mem_sdiff.mpr ⟨by simp [E₀], hu₀_notV⟩⟩
    have hE₁_J : E₁ ∈ J_sgn := by
      rcases hSides with ⟨_hu₀_V, hu₁_V, hv₀_notV⟩ | ⟨_hu₀_notV, hu₁_notV, hv₀_V⟩
      · exact hJ_down F' hF'_J E₁ hE₁_sub
          ⟨u₁, Finset.mem_inter.mpr ⟨by simp [E₁], hu₁_V⟩⟩
          ⟨v₀, Finset.mem_sdiff.mpr ⟨by simp [E₁], hv₀_notV⟩⟩
      · exact hJ_down F' hF'_J E₁ hE₁_sub
          ⟨v₀, Finset.mem_inter.mpr ⟨by simp [E₁], hv₀_V⟩⟩
          ⟨u₁, Finset.mem_sdiff.mpr ⟨by simp [E₁], hu₁_notV⟩⟩
    have hE_all : ∀ E ∈ J_sgn, E ⊆ F' → E.card = 2 → E = E₀ ∨ E = E₁ := by
      intro E hEJ hEsub hEc2
      rcases hJ_nonempty E hEJ with ⟨⟨x_in, hx_in⟩, ⟨x_out, hx_out⟩, _⟩
      have hxin_E : x_in ∈ E := (Finset.mem_inter.mp hx_in).1
      have hxin_V : x_in ∈ V_S₁ := (Finset.mem_inter.mp hx_in).2
      have hxout_E : x_out ∈ E := (Finset.mem_sdiff.mp hx_out).1
      have hxout_notV : x_out ∉ V_S₁ := (Finset.mem_sdiff.mp hx_out).2
      have hxin_F : x_in ∈ ({u₀, u₁, v₀} : Finset (Fin K₁.n)) := hF_eq3 ▸ hEsub hxin_E
      have hxout_F : x_out ∈ ({u₀, u₁, v₀} : Finset (Fin K₁.n)) := hF_eq3 ▸ hEsub hxout_E
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxin_F hxout_F
      rcases hSides with ⟨hu₀_V, hu₁_V, hv₀_notV⟩ | ⟨hu₀_notV, hu₁_notV, hv₀_V⟩
      · have hxout_eq : x_out = v₀ := by
          rcases hxout_F with rfl | rfl | rfl
          · exact absurd hu₀_V hxout_notV
          · exact absurd hu₁_V hxout_notV
          · rfl
        subst hxout_eq
        rcases hxin_F with rfl | rfl | rfl
        · left; symm; apply Finset.eq_of_subset_of_card_le _ (by omega)
          intro z hz; simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · right; symm; apply Finset.eq_of_subset_of_card_le _ (by omega)
          intro z hz; simp only [E₁, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · exact absurd hxin_V hv₀_notV
      · have hxin_eq : x_in = v₀ := by
          rcases hxin_F with rfl | rfl | rfl
          · exact absurd hxin_V hu₀_notV
          · exact absurd hxin_V hu₁_notV
          · rfl
        subst hxin_eq
        rcases hxout_F with rfl | rfl | rfl
        · left; symm; apply Finset.eq_of_subset_of_card_le _ (by omega)
          intro z hz; simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · right; symm; apply Finset.eq_of_subset_of_card_le _ (by omega)
          intro z hz; simp only [E₁, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · exact absurd hv₀_V hxout_notV
    have hBy_F : ∀ y ∈ K_F,
        B y ∈ simplexCarrier K₁.n F' ∧
        B y u₀ + B y u₁ + B y v₀ = 1 ∧
        y = (B y u₀) • K₁.pos u₀ + (B y u₁) • K₁.pos u₁ + (B y v₀) • K₁.pos v₀ := by
      rintro y ⟨⟨w, hw, rfl⟩, _hy_psi⟩
      have hBw : B (K₁.geomMap w) = w := hB_inv w (hSimpMono hF_sub_t₁ hw)
      rw [hBw]
      have hsum : ∑ i ∈ F', w i = 1 := by
        rw [← hw.2.1]
        exact Finset.sum_subset (Finset.subset_univ F') (fun i _ hi => hw.2.2 i hi)
      have hgeom : K₁.geomMap w = ∑ i ∈ F', (w i) • K₁.pos i := by
        unfold CombMan3.geomMap
        exact (Finset.sum_subset (Finset.subset_univ F')
          (fun i _ hi => by rw [hw.2.2 i hi, zero_smul])).symm
      have hu0_not : u₀ ∉ ({u₁, v₀} : Finset (Fin K₁.n)) := by simp [hu01, hu0v]
      rw [hF_eq3, Finset.sum_insert hu0_not, Finset.sum_pair hu1v, ← add_assoc] at hsum hgeom
      exact ⟨hw, hsum, hgeom⟩
    have hΨ_v₀_ne : Ψ_K (K₁.pos v₀) ≠ c_slit := by
      have hv₀_t₁ : v₀ ∈ tetFinset t₁ := hF_sub_t₁ (by rw [hF_eq3]; simp)
      rcases hSides with ⟨_, _, hv₀_notV⟩ | ⟨_, _, hv₀_V⟩
      · have h1 := hΨ1 (K₁.pos v₀) (hBary1 v₀ _ (Finset.mem_sdiff.mpr ⟨hv₀_t₁, hv₀_notV⟩))
        linarith
      · have h0 := hΨ0 (K₁.pos v₀) (hBary1 v₀ _ (Finset.mem_inter.mpr ⟨hv₀_t₁, hv₀_V⟩))
        linarith
    have hDenomPos : ∀ y ∈ K_F, 0 < B y u₀ + B y u₁ := by
      intro y hy
      rcases hBy_F y hy with ⟨hBy_simp, hBy_sum, hBy_geom⟩
      have h0_nn : 0 ≤ B y u₀ := hBy_simp.1 u₀
      have h1_nn : 0 ≤ B y u₁ := hBy_simp.1 u₁
      rcases lt_or_eq_of_le (add_nonneg h0_nn h1_nn) with hpos | hzero
      · exact hpos
      · exfalso
        have hu0_z : B y u₀ = 0 := by linarith
        have hu1_z : B y u₁ = 0 := by linarith
        have hv0_o : B y v₀ = 1 := by linarith
        rw [hu0_z, hu1_z, hv0_o, zero_smul, zero_smul, one_smul, zero_add, zero_add] at hBy_geom
        exact hΨ_v₀_ne (hBy_geom ▸ hy.2)
    let r_val : R3 → ℝ := fun y => B y u₁ / (B y u₀ + B y u₁)
    let r_map : K_F → Set.Icc (0 : ℝ) 1 := fun q =>
      ⟨r_val q.1, ⟨div_nonneg ((hBy_F q.1 q.2).1.1 u₁) (le_of_lt (hDenomPos q.1 q.2)),
        (div_le_one (hDenomPos q.1 q.2)).mpr (by linarith [(hBy_F q.1 q.2).1.1 u₀])⟩⟩
    have hCont_r : Continuous r_map := by
      refine Continuous.subtype_mk ?_ _
      exact (((continuous_apply u₁).comp (hContB.comp continuous_subtype_val)).div
        (((continuous_apply u₀).comp (hContB.comp continuous_subtype_val)).add
          ((continuous_apply u₁).comp (hContB.comp continuous_subtype_val)))
        (fun q => ne_of_gt (hDenomPos q.1 q.2)))
    let p_seg : ℝ → R3 := fun r => (1 - r) • K₁.pos u₀ + r • K₁.pos u₁
    have hp_seg_sides : ∀ r ∈ Set.Icc (0 : ℝ) 1,
        ((u₀ ∈ V_S₁ ∧ u₁ ∈ V_S₁ ∧ v₀ ∉ V_S₁) →
          p_seg r ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁) ∧
          K₁.pos v₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ V_S₁)) ∧
        ((u₀ ∉ V_S₁ ∧ u₁ ∉ V_S₁ ∧ v₀ ∈ V_S₁) →
          p_seg r ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ V_S₁) ∧
          K₁.pos v₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ ∩ V_S₁)) := by
      intro r ⟨hr0, hr1⟩
      have hu₀_t₁ : u₀ ∈ tetFinset t₁ := hF_sub_t₁ (by rw [hF_eq3]; simp)
      have hu₁_t₁ : u₁ ∈ tetFinset t₁ := hF_sub_t₁ (by rw [hF_eq3]; simp)
      have hv₀_t₁ : v₀ ∈ tetFinset t₁ := hF_sub_t₁ (by rw [hF_eq3]; simp)
      refine ⟨?_, ?_⟩
      · rintro ⟨hu₀_V, hu₁_V, hv₀_notV⟩
        exact ⟨hBary2_mem u₀ u₁ _ (1 - r) r (Finset.mem_inter.mpr ⟨hu₀_t₁, hu₀_V⟩)
          (Finset.mem_inter.mpr ⟨hu₁_t₁, hu₁_V⟩) (by linarith) hr0 (by ring),
          hBary1 v₀ _ (Finset.mem_sdiff.mpr ⟨hv₀_t₁, hv₀_notV⟩)⟩
      · rintro ⟨hu₀_notV, hu₁_notV, hv₀_V⟩
        exact ⟨hBary2_mem u₀ u₁ _ (1 - r) r (Finset.mem_sdiff.mpr ⟨hu₀_t₁, hu₀_notV⟩)
          (Finset.mem_sdiff.mpr ⟨hu₁_t₁, hu₁_notV⟩) (by linarith) hr0 (by ring),
          hBary1 v₀ _ (Finset.mem_inter.mpr ⟨hv₀_t₁, hv₀_V⟩)⟩
    have hRayDecomp : ∀ q : K_F,
        q.1 = (B q.1 u₀ + B q.1 u₁) • p_seg (r_val q.1) +
          (1 - (B q.1 u₀ + B q.1 u₁)) • K₁.pos v₀ := by
      intro q
      rcases hBy_F q.1 q.2 with ⟨_, hsum, hgeom⟩
      have hθ_ne : B q.1 u₀ + B q.1 u₁ ≠ 0 := ne_of_gt (hDenomPos q.1 q.2)
      have hc0 : (B q.1 u₀ + B q.1 u₁) * (1 - r_val q.1) = B q.1 u₀ := by
        dsimp only [r_val]; field_simp [hθ_ne]; ring
      have hc1 : (B q.1 u₀ + B q.1 u₁) * r_val q.1 = B q.1 u₁ := by
        dsimp only [r_val]; field_simp [hθ_ne]
      have hc2 : 1 - (B q.1 u₀ + B q.1 u₁) = B q.1 v₀ := by linarith
      dsimp only [p_seg]
      rw [smul_add, ← mul_smul, ← mul_smul, hc0, hc1, hc2]
      exact hgeom
    have hInj_r : Function.Injective r_map := by
      intro q_a q_b hr_eq
      have hr_val_eq : r_val q_a.1 = r_val q_b.1 := congrArg Subtype.val hr_eq
      let r : ℝ := r_val q_a.1
      have hr_Icc : r ∈ Set.Icc (0 : ℝ) 1 := (r_map q_a).2
      let θ_a : ℝ := B q_a.1 u₀ + B q_a.1 u₁
      let θ_b : ℝ := B q_b.1 u₀ + B q_b.1 u₁
      have hqa_eq : q_a.1 = θ_a • p_seg r + (1 - θ_a) • K₁.pos v₀ := hRayDecomp q_a
      have hqb_eq : q_b.1 = θ_b • p_seg r + (1 - θ_b) • K₁.pos v₀ := by
        have := hRayDecomp q_b; rwa [← hr_val_eq] at this
      have hθ_eq : θ_a = θ_b := by
        rcases lt_trichotomy θ_a θ_b with hlt | heq | hgt
        · exfalso
          rcases hSides with hS1 | hS2
          · rcases (hp_seg_sides r hr_Icc).1 hS1 with ⟨hp_in, hv_out⟩
            have hdiff : q_a.1 - q_b.1 = (θ_b - θ_a) • (K₁.pos v₀ - p_seg r) := by
              rw [hqa_eq, hqb_eq, sub_smul, sub_smul, sub_smul, one_smul, smul_sub, smul_sub]
              abel
            have hstrict := hRayMono (p_seg r) hp_in (K₁.pos v₀) hv_out
              q_b.1 (hTauF_sub_tet q_b.2.1) q_a.1 (hTauF_sub_tet q_a.2.1)
              (θ_b - θ_a) (by linarith) hdiff (by rw [q_b.2.2]; exact hc_lt1)
            rw [q_a.2.2, q_b.2.2] at hstrict; exact lt_irrefl _ hstrict
          · rcases (hp_seg_sides r hr_Icc).2 hS2 with ⟨hp_out, hv_in⟩
            have hdiff : q_b.1 - q_a.1 = (θ_b - θ_a) • (p_seg r - K₁.pos v₀) := by
              rw [hqa_eq, hqb_eq, sub_smul, sub_smul, sub_smul, one_smul, smul_sub, smul_sub]
              abel
            have hstrict := hRayMono (K₁.pos v₀) hv_in (p_seg r) hp_out
              q_a.1 (hTauF_sub_tet q_a.2.1) q_b.1 (hTauF_sub_tet q_b.2.1)
              (θ_b - θ_a) (by linarith) hdiff (by rw [q_a.2.2]; exact hc_lt1)
            rw [q_a.2.2, q_b.2.2] at hstrict; exact lt_irrefl _ hstrict
        · exact heq
        · exfalso
          rcases hSides with hS1 | hS2
          · rcases (hp_seg_sides r hr_Icc).1 hS1 with ⟨hp_in, hv_out⟩
            have hdiff : q_b.1 - q_a.1 = (θ_a - θ_b) • (K₁.pos v₀ - p_seg r) := by
              rw [hqa_eq, hqb_eq, sub_smul, sub_smul, sub_smul, one_smul, smul_sub, smul_sub]
              abel
            have hstrict := hRayMono (p_seg r) hp_in (K₁.pos v₀) hv_out
              q_a.1 (hTauF_sub_tet q_a.2.1) q_b.1 (hTauF_sub_tet q_b.2.1)
              (θ_a - θ_b) (by linarith) hdiff (by rw [q_a.2.2]; exact hc_lt1)
            rw [q_a.2.2, q_b.2.2] at hstrict; exact lt_irrefl _ hstrict
          · rcases (hp_seg_sides r hr_Icc).2 hS2 with ⟨hp_out, hv_in⟩
            have hdiff : q_a.1 - q_b.1 = (θ_a - θ_b) • (p_seg r - K₁.pos v₀) := by
              rw [hqa_eq, hqb_eq, sub_smul, sub_smul, sub_smul, one_smul, smul_sub, smul_sub]
              abel
            have hstrict := hRayMono (K₁.pos v₀) hv_in (p_seg r) hp_out
              q_b.1 (hTauF_sub_tet q_b.2.1) q_a.1 (hTauF_sub_tet q_a.2.1)
              (θ_a - θ_b) (by linarith) hdiff (by rw [q_b.2.2]; exact hc_lt1)
            rw [q_a.2.2, q_b.2.2] at hstrict; exact lt_irrefl _ hstrict
      ext
      rw [hqa_eq, hqb_eq, hθ_eq]
    have hSurjWith : ∀ r : Set.Icc (0 : ℝ) 1, ∃ q : K_F, r_map q = r ∧
        (r.1 = 0 → q.1 ∈ K₁.geomMap '' simplexCarrier K₁.n E₀) ∧
        (r.1 = 1 → q.1 ∈ K₁.geomMap '' simplexCarrier K₁.n E₁) := by
      intro r
      rcases r with ⟨rv, hrv0, hrv1⟩
      let γ_r : ℝ → R3 := fun θ => θ • p_seg rv + (1 - θ) • K₁.pos v₀
      have hCont_γr : Continuous γ_r :=
        (continuous_id.smul continuous_const).add
          ((continuous_const.sub continuous_id).smul continuous_const)
      have hγr_tauF : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          (fun i : Fin K₁.n =>
            (if i = u₀ then θ * (1 - rv) else 0) +
            (if i = u₁ then θ * rv else 0) +
            (if i = v₀ then 1 - θ else 0)) ∈ simplexCarrier K₁.n F' ∧
          K₁.geomMap (fun i : Fin K₁.n =>
            (if i = u₀ then θ * (1 - rv) else 0) +
            (if i = u₁ then θ * rv else 0) +
            (if i = v₀ then 1 - θ else 0)) = γ_r θ := by
        intro θ ⟨hθ0, hθ1⟩
        rcases hBary3 u₀ u₁ v₀ F' (θ * (1 - rv)) (θ * rv) (1 - θ)
          (by rw [hF_eq3]; simp) (by rw [hF_eq3]; simp) (by rw [hF_eq3]; simp)
          (mul_nonneg hθ0 (by linarith)) (mul_nonneg hθ0 hrv0) (by linarith) (by ring) with ⟨hw, hgw⟩
        refine ⟨hw, ?_⟩
        rw [hgw]
        dsimp only [γ_r, p_seg]
        rw [smul_add, ← mul_smul, ← mul_smul]
      have hMaps_γr : Set.MapsTo γ_r (Set.Icc (0 : ℝ) 1) (K₁.geomMap '' K₁.carrier) := by
        intro θ hθ
        apply hTet_sub_car
        apply hTauF_sub_tet
        exact ⟨_, (hγr_tauF θ hθ).1, (hγr_tauF θ hθ).2⟩
      have hCont_Ψγr : ContinuousOn (fun θ => Ψ_K (γ_r θ)) (Set.Icc (0 : ℝ) 1) :=
        hContΨ.comp hCont_γr.continuousOn hMaps_γr
      have hγr0 : γ_r 0 = K₁.pos v₀ := by simp [γ_r]
      have hγr1 : γ_r 1 = p_seg rv := by simp [γ_r]
      have hIVT_θ : ∃ θ₀ ∈ Set.Icc (0 : ℝ) 1, Ψ_K (γ_r θ₀) = c_slit := by
        rcases hSides with hS1 | hS2
        · rcases (hp_seg_sides rv ⟨hrv0, hrv1⟩).1 hS1 with ⟨hp_in, hv_out⟩
          have h0_val : Ψ_K (γ_r 0) = 1 := by rw [hγr0]; exact hΨ1 _ hv_out
          have h1_val : Ψ_K (γ_r 1) = 0 := by rw [hγr1]; exact hΨ0 _ hp_in
          have hc_mem : c_slit ∈ Set.Icc (Ψ_K (γ_r 1)) (Ψ_K (γ_r 0)) := by
            rw [h0_val, h1_val]; exact ⟨le_of_lt hc_pos, le_of_lt hc_lt1⟩
          exact intermediate_value_Icc' zero_le_one hCont_Ψγr hc_mem
        · rcases (hp_seg_sides rv ⟨hrv0, hrv1⟩).2 hS2 with ⟨hp_out, hv_in⟩
          have h0_val : Ψ_K (γ_r 0) = 0 := by rw [hγr0]; exact hΨ0 _ hv_in
          have h1_val : Ψ_K (γ_r 1) = 1 := by rw [hγr1]; exact hΨ1 _ hp_out
          have hc_mem : c_slit ∈ Set.Icc (Ψ_K (γ_r 0)) (Ψ_K (γ_r 1)) := by
            rw [h0_val, h1_val]; exact ⟨le_of_lt hc_pos, le_of_lt hc_lt1⟩
          exact intermediate_value_Icc zero_le_one hCont_Ψγr hc_mem
      rcases hIVT_θ with ⟨θ₀, hθ₀, hΨ_θ₀⟩
      have hθ₀_pos : 0 < θ₀ := by
        rcases eq_or_lt_of_le hθ₀.1 with rfl | hpos
        · exfalso; rw [hγr0] at hΨ_θ₀; exact hΨ_v₀_ne hΨ_θ₀
        · exact hpos
      rcases hγr_tauF θ₀ hθ₀ with ⟨hw_θ₀, hgw_θ₀⟩
      let q : K_F := ⟨γ_r θ₀, ⟨⟨_, hw_θ₀, hgw_θ₀⟩, hΨ_θ₀⟩⟩
      have hBq : B (γ_r θ₀) =
          (fun i : Fin K₁.n =>
            (if i = u₀ then θ₀ * (1 - rv) else 0) +
            (if i = u₁ then θ₀ * rv else 0) +
            (if i = v₀ then 1 - θ₀ else 0)) := by
        rw [← hgw_θ₀]; exact hB_inv _ (hSimpMono hF_sub_t₁ hw_θ₀)
      have hBq_u0 : B (γ_r θ₀) u₀ = θ₀ * (1 - rv) := by
        rw [hBq]; simp [hu01, hu0v]
      have hBq_u1 : B (γ_r θ₀) u₁ = θ₀ * rv := by
        rw [hBq]; simp [Ne.symm hu01, hu1v]
      have hrmap_q : r_map q = ⟨rv, hrv0, hrv1⟩ := by
        ext
        dsimp only [r_map, r_val, q]
        rw [hBq_u0, hBq_u1]
        have hθ₀_ne : θ₀ ≠ 0 := ne_of_gt hθ₀_pos
        field_simp [hθ₀_ne]
        ring
      refine ⟨q, hrmap_q, ?_, ?_⟩
      · intro hrv_z
        change rv = 0 at hrv_z
        dsimp only [q, γ_r, p_seg]
        rw [hrv_z, sub_zero, one_smul, zero_smul, add_zero]
        exact hBary2_mem u₀ v₀ E₀ θ₀ (1 - θ₀) (by simp [E₀]) (by simp [E₀])
          hθ₀.1 (by linarith [hθ₀.2]) (by ring)
      · intro hrv_o
        change rv = 1 at hrv_o
        dsimp only [q, γ_r, p_seg]
        rw [hrv_o, sub_self, zero_smul, one_smul, zero_add]
        exact hBary2_mem u₁ v₀ E₁ θ₀ (1 - θ₀) (by simp [E₁]) (by simp [E₁])
          hθ₀.1 (by linarith [hθ₀.2]) (by ring)
    have hBij_r : Function.Bijective r_map :=
      ⟨hInj_r, fun r => ⟨(hSurjWith r).choose, (hSurjWith r).choose_spec.1⟩⟩
    let φ : K_F ≃ₜ Set.Icc (0 : ℝ) 1 :=
      @Continuous.homeoOfEquivCompactToT2 _ _ _ _ _hCS_KF _ (Equiv.ofBijective r_map hBij_r) hCont_r
    let i0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let i1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    let y₀ : R3 := (φ.symm i0).1
    let y₁ : R3 := (φ.symm i1).1
    have hy_ne : y₀ ≠ y₁ := by
      intro heq
      have hsub_eq : φ.symm i0 = φ.symm i1 := Subtype.ext heq
      have hi_eq : i0 = i1 := φ.symm.injective hsub_eq
      have : (0 : ℝ) = 1 := congrArg Subtype.val hi_eq
      norm_num at this
    have hy₀_E₀ : y₀ ∈ K₁.geomMap '' simplexCarrier K₁.n E₀ := by
      rcases hSurjWith i0 with ⟨q₀, hq₀_eq, hq₀_E₀, _⟩
      have hsymm_r : r_map (φ.symm i0) = i0 := φ.apply_symm_apply i0
      have hq_eq : φ.symm i0 = q₀ := hInj_r (hsymm_r.trans hq₀_eq.symm)
      change (φ.symm i0).1 ∈ _
      rw [hq_eq]; exact hq₀_E₀ rfl
    have hy₁_E₁ : y₁ ∈ K₁.geomMap '' simplexCarrier K₁.n E₁ := by
      rcases hSurjWith i1 with ⟨q₁, hq₁_eq, _, hq₁_E₁⟩
      have hsymm_r : r_map (φ.symm i1) = i1 := φ.apply_symm_apply i1
      have hq_eq : φ.symm i1 = q₁ := hInj_r (hsymm_r.trans hq₁_eq.symm)
      change (φ.symm i1).1 ∈ _
      rw [hq_eq]; exact hq₁_E₁ rfl
    have hy₀_psi : Ψ_K y₀ = c_slit := (φ.symm i0).2.2
    have hy₁_psi : Ψ_K y₁ = c_slit := (φ.symm i1).2.2
    let clamp01 : ℝ → Set.Icc (0 : ℝ) 1 := fun t =>
      ⟨max 0 (min 1 t), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩⟩
    have hCont_clamp : Continuous clamp01 :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
    have hclamp_id : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1), clamp01 t = ⟨t, ht⟩ := by
      intro t ⟨ht0, ht1⟩
      ext; simp [clamp01, min_eq_right ht1, max_eq_right ht0]
    let g : ℝ → R3 := fun t => (φ.symm (clamp01 t)).1
    let h : ℝ → ℝ := fun t => inner ℝ v_dir (g t)
    have hCont_h : Continuous h :=
      continuous_const.inner (continuous_subtype_val.comp (φ.symm.continuous.comp hCont_clamp))
    have hg0 : g 0 = y₀ := by
      dsimp only [g, y₀]; rw [hclamp_id 0 ⟨le_rfl, zero_le_one⟩]
    have hg1 : g 1 = y₁ := by
      dsimp only [g, y₁]; rw [hclamp_id 1 ⟨zero_le_one, le_rfl⟩]
    have hh0 : h 0 = inner ℝ v_dir y₀ := by dsimp only [h]; rw [hg0]
    have hh1 : h 1 = inner ℝ v_dir y₁ := by dsimp only [h]; rw [hg1]
    have hg_img : g '' Set.Icc (0 : ℝ) 1 = K_F := by
      ext y
      constructor
      · rintro ⟨t, _ht, rfl⟩; exact (φ.symm (clamp01 t)).2
      · intro hy
        let q : K_F := ⟨y, hy⟩
        refine ⟨(φ q).1, (φ q).2, ?_⟩
        dsimp only [g]
        rw [hclamp_id (φ q).1 (φ q).2, Subtype.eta, φ.symm_apply_apply]
    have hh_img : h '' Set.Icc (0 : ℝ) 1 = (fun y : R3 => inner ℝ v_dir y) '' K_F := by
      rw [← hg_img, ← Set.image_comp]; rfl
    have hInj_h : Set.InjOn h (Set.Icc (0 : ℝ) 1) := by
      intro t₁ ht₁ t₂ ht₂ hheq
      have hgeq : g t₁ = g t₂ :=
        hInj_KF (φ.symm (clamp01 t₁)).2 (φ.symm (clamp01 t₂)).2 hheq
      have hsymm_eq : φ.symm (clamp01 t₁) = φ.symm (clamp01 t₂) := Subtype.ext hgeq
      have hcl_eq : clamp01 t₁ = clamp01 t₂ := φ.symm.injective hsymm_eq
      rw [hclamp_id t₁ ht₁, hclamp_id t₂ ht₂] at hcl_eq
      exact congrArg Subtype.val hcl_eq
    have hImg_eq : (fun y : R3 => inner ℝ v_dir y) '' K_F =
        Set.Icc (min (inner ℝ v_dir y₀) (inner ℝ v_dir y₁))
                (max (inner ℝ v_dir y₀) (inner ℝ v_dir y₁)) := by
      rw [← hh_img, ← hh0, ← hh1]
      apply Set.Subset.antisymm
      · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
        rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
        · exact ⟨min_le_left _ _, le_max_left _ _⟩
        · rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
          · exact ⟨min_le_right _ _, le_max_right _ _⟩
          · refine ⟨?_, ?_⟩
            · by_contra hnot_ge
              have hlt_min : h t < min (h 0) (h 1) := lt_of_not_ge hnot_ge
              rcases exists_between hlt_min with ⟨c, htc, hc_min⟩
              have hc0 : c < h 0 := lt_of_lt_of_le hc_min (min_le_left _ _)
              have hc1 : c < h 1 := lt_of_lt_of_le hc_min (min_le_right _ _)
              rcases intermediate_value_Icc' (le_of_lt ht0_pos) hCont_h.continuousOn
                ⟨le_of_lt htc, le_of_lt hc0⟩ with ⟨s₁, hs₁, hcs₁⟩
              rcases intermediate_value_Icc (le_of_lt ht1_lt) hCont_h.continuousOn
                ⟨le_of_lt htc, le_of_lt hc1⟩ with ⟨s₂, hs₂, hcs₂⟩
              have hs₁_lt : s₁ < t := by
                refine lt_of_le_of_ne hs₁.2 ?_
                intro heq; rw [heq] at hcs₁; linarith
              have hs₂_gt : t < s₂ := by
                refine lt_of_le_of_ne hs₂.1 ?_
                intro heq; rw [← heq] at hcs₂; linarith
              have hs_eq : s₁ = s₂ :=
                hInj_h ⟨hs₁.1, le_of_lt (lt_trans hs₁_lt ht1_lt)⟩
                  ⟨le_of_lt (lt_trans ht0_pos hs₂_gt), hs₂.2⟩ (hcs₁.trans hcs₂.symm)
              linarith
            · by_contra hnot_le
              have hgt_max : max (h 0) (h 1) < h t := lt_of_not_ge hnot_le
              rcases exists_between hgt_max with ⟨c, hc_max, hct⟩
              have hc0 : h 0 < c := lt_of_le_of_lt (le_max_left _ _) hc_max
              have hc1 : h 1 < c := lt_of_le_of_lt (le_max_right _ _) hc_max
              rcases intermediate_value_Icc (le_of_lt ht0_pos) hCont_h.continuousOn
                ⟨le_of_lt hc0, le_of_lt hct⟩ with ⟨s₁, hs₁, hcs₁⟩
              rcases intermediate_value_Icc' (le_of_lt ht1_lt) hCont_h.continuousOn
                ⟨le_of_lt hc1, le_of_lt hct⟩ with ⟨s₂, hs₂, hcs₂⟩
              have hs₁_lt : s₁ < t := by
                refine lt_of_le_of_ne hs₁.2 ?_
                intro heq; rw [heq] at hcs₁; linarith
              have hs₂_gt : t < s₂ := by
                refine lt_of_le_of_ne hs₂.1 ?_
                intro heq; rw [← heq] at hcs₂; linarith
              have hs_eq : s₁ = s₂ :=
                hInj_h ⟨hs₁.1, le_of_lt (lt_trans hs₁_lt ht1_lt)⟩
                  ⟨le_of_lt (lt_trans ht0_pos hs₂_gt), hs₂.2⟩ (hcs₁.trans hcs₂.symm)
              linarith
      · have hPre : IsPreconnected (h '' Set.Icc (0 : ℝ) 1) :=
          isPreconnected_Icc.image h hCont_h.continuousOn
        have h0_mem : h 0 ∈ h '' Set.Icc (0 : ℝ) 1 := Set.mem_image_of_mem h ⟨le_rfl, zero_le_one⟩
        have h1_mem : h 1 ∈ h '' Set.Icc (0 : ℝ) 1 := Set.mem_image_of_mem h ⟨zero_le_one, le_rfl⟩
        rcases le_total (h 0) (h 1) with hle | hge
        · rw [min_eq_left hle, max_eq_right hle]
          exact hPre.Icc_subset h0_mem h1_mem
        · rw [min_eq_right hge, max_eq_left hge]
          exact hPre.Icc_subset h1_mem h0_mem
    exact ⟨v_dir, E₀, E₁, y₀, y₁, hE₀_J, hE₁_J, hE₀_sub, hE₁_sub, hE₀_c2, hE₁_c2,
      hE_ne, hE_all, hy₀_E₀, hy₀_psi, hy₁_E₁, hy₁_psi, hy_ne, hInj_KF, hImg_eq⟩
  
  refine ⟨h_s1, ?_⟩
  intro F' hF'_J hF'_card
  rcases h_s2 F' hF'_J hF'_card with ⟨v_dir, E₀, E₁, y₀, y₁,
    hE₀_J, hE₁_J, hE₀_sub, hE₁_sub, hE₀_c2, hE₁_c2, _hE_ne, hE_all,
    hy₀_car, hy₀_psi, hy₁_car, hy₁_psi, hy_ne, hInj_KF, hImg_KF⟩
  rcases h_s3 F' hF'_J hF'_card with ⟨hTF_empty, hCardGe2, hVF_props, hCover_KF, hEdges_KF⟩
  rcases (h_s1 E₀ hE₀_J hE₀_c2).1 with ⟨yE₀, hyE₀_uniq, hyE₀_VE, _, _⟩
  rcases (h_s1 E₁ hE₁_J hE₁_c2).1 with ⟨yE₁, hyE₁_uniq, hyE₁_VE, _, _⟩
  have hy₀_eq_yE₀ : y₀ = yE₀ := (hyE₀_uniq y₀).mp ⟨hy₀_car, hy₀_psi⟩
  have hy₁_eq_yE₁ : y₁ = yE₁ := (hyE₁_uniq y₁).mp ⟨hy₁_car, hy₁_psi⟩
  have hy₀_VE₀ : y₀ ∈ (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ E₀) :=
    (hyE₀_VE y₀).mpr hy₀_eq_yE₀
  have hy₁_VE₁ : y₁ ∈ (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ E₁) :=
    (hyE₁_VE y₁).mpr hy₁_eq_yE₁
  have hy₀_vert : y₀ ∈ sd2AnnVertFinset S_raw := (Finset.mem_filter.mp hy₀_VE₀).1
  have hy₀_subE₀ : minSimpV y₀ ⊆ E₀ := (Finset.mem_filter.mp hy₀_VE₀).2
  have hy₁_vert : y₁ ∈ sd2AnnVertFinset S_raw := (Finset.mem_filter.mp hy₁_VE₁).1
  have hy₁_subE₁ : minSimpV y₁ ⊆ E₁ := (Finset.mem_filter.mp hy₁_VE₁).2
  let V_F := (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ F')
  let E_F := (annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F')
  let K_F : Set R3 := {y : R3 | y ∈ K₁.geomMap '' simplexCarrier K₁.n F' ∧ Ψ_K y = c_slit}
  have hy₀_VF : y₀ ∈ V_F := Finset.mem_filter.mpr ⟨hy₀_vert, Finset.Subset.trans hy₀_subE₀ hE₀_sub⟩
  have hy₁_VF : y₁ ∈ V_F := Finset.mem_filter.mpr ⟨hy₁_vert, Finset.Subset.trans hy₁_subE₁ hE₁_sub⟩
  have hmin_y₀ : minSimpV y₀ = E₀ := by
    have := hCardGe2 y₀ hy₀_vert
    exact Finset.eq_of_subset_of_card_le hy₀_subE₀ (by omega)
  have hmin_y₁ : minSimpV y₁ = E₁ := by
    have := hCardGe2 y₁ hy₁_vert
    exact Finset.eq_of_subset_of_card_le hy₁_subE₁ (by omega)
  have hVF_sub : (↑V_F : Set R3) ⊆ K_F := fun v hv => (hVF_props v hv).1
  have hℓ_ne : inner ℝ v_dir y₀ ≠ inner ℝ v_dir y₁ :=
    fun heq => hy_ne (hInj_KF (hVF_sub hy₀_VF) (hVF_sub hy₁_VF) heq)
  let a_F : ℝ := min (inner ℝ v_dir y₀) (inner ℝ v_dir y₁)
  let b_F : ℝ := max (inner ℝ v_dir y₀) (inner ℝ v_dir y₁)
  have ha_lt_b : a_F < b_F := by
    rcases lt_or_gt_of_ne hℓ_ne with hlt | hgt
    · dsimp only [a_F, b_F]
      rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]; exact hlt
    · dsimp only [a_F, b_F]
      rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]; exact hgt
  have hv₀_ex : ∃ v₀ ∈ V_F, inner ℝ v_dir v₀ = a_F := by
    rcases le_total (inner ℝ v_dir y₀) (inner ℝ v_dir y₁) with hle | hge
    · exact ⟨y₀, hy₀_VF, (min_eq_left hle).symm⟩
    · exact ⟨y₁, hy₁_VF, (min_eq_right hge).symm⟩
  have hv₁_ex : ∃ v₁ ∈ V_F, inner ℝ v_dir v₁ = b_F := by
    rcases le_total (inner ℝ v_dir y₀) (inner ℝ v_dir y₁) with hle | hge
    · exact ⟨y₁, hy₁_VF, (max_eq_right hle).symm⟩
    · exact ⟨y₀, hy₀_VF, (max_eq_left hge).symm⟩
  rcases h_s4 V_F E_F K_F v_dir a_F b_F ha_lt_b hInj_KF hImg_KF hVF_sub hv₀_ex hv₁_ex
    hCover_KF hEdges_KF with ⟨ch, hlen2, hNodup, hMem, hEdgeIff, hEnds_ℓ, hEuler_VE⟩
  have hMinV_J : ∀ v ∈ sd2AnnVertFinset S_raw, minSimpV v ∈ J_sgn :=
    fun v hv => (hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv).2.1
  have hEndIff : ∀ (h0 : 0 < ch.length) (hL : ch.length - 1 < ch.length) (v : R3),
      (v = ch[0]'h0 ∨ v = ch[ch.length - 1]'hL) ↔ (v ∈ ch ∧ (minSimpV v).card = 2) := by
    intro h0 hL v
    rcases hEnds_ℓ h0 hL with ⟨hch0_ℓ, hchL_ℓ⟩
    have hch0_KF : ch[0]'h0 ∈ K_F := hVF_sub ((hMem _).mp (List.getElem_mem h0))
    have hchL_KF : ch[ch.length - 1]'hL ∈ K_F := hVF_sub ((hMem _).mp (List.getElem_mem hL))
    have hEnds_set : (v = ch[0]'h0 ∨ v = ch[ch.length - 1]'hL) ↔ (v = y₀ ∨ v = y₁) := by
      rcases le_total (inner ℝ v_dir y₀) (inner ℝ v_dir y₁) with hle | hge
      · have ha_eq : a_F = inner ℝ v_dir y₀ := min_eq_left hle
        have hb_eq : b_F = inner ℝ v_dir y₁ := max_eq_right hle
        have h0_eq : ch[0]'h0 = y₀ :=
          hInj_KF hch0_KF (hVF_sub hy₀_VF) (hch0_ℓ.trans ha_eq)
        have hL_eq : ch[ch.length - 1]'hL = y₁ :=
          hInj_KF hchL_KF (hVF_sub hy₁_VF) (hchL_ℓ.trans hb_eq)
        rw [h0_eq, hL_eq]
      · have ha_eq : a_F = inner ℝ v_dir y₁ := min_eq_right hge
        have hb_eq : b_F = inner ℝ v_dir y₀ := max_eq_left hge
        have h0_eq : ch[0]'h0 = y₁ :=
          hInj_KF hch0_KF (hVF_sub hy₁_VF) (hch0_ℓ.trans ha_eq)
        have hL_eq : ch[ch.length - 1]'hL = y₀ :=
          hInj_KF hchL_KF (hVF_sub hy₀_VF) (hchL_ℓ.trans hb_eq)
        rw [h0_eq, hL_eq, or_comm]
    rw [hEnds_set]
    constructor
    · rintro (hvy0 | hvy1)
      · rw [hvy0]; exact ⟨(hMem y₀).mpr hy₀_VF, by rw [hmin_y₀]; exact hE₀_c2⟩
      · rw [hvy1]; exact ⟨(hMem y₁).mpr hy₁_VF, by rw [hmin_y₁]; exact hE₁_c2⟩
    · rintro ⟨hv_ch, hv_c2⟩
      have hv_VF : v ∈ V_F := (hMem v).mp hv_ch
      have hv_vert : v ∈ sd2AnnVertFinset S_raw := (Finset.mem_filter.mp hv_VF).1
      have hv_subF : minSimpV v ⊆ F' := (Finset.mem_filter.mp hv_VF).2
      have hv_J : minSimpV v ∈ J_sgn := hMinV_J v hv_vert
      rcases hE_all (minSimpV v) hv_J hv_subF hv_c2 with hv_E₀ | hv_E₁
      · left
        have hv_VE₀ : v ∈ (sd2AnnVertFinset S_raw).filter (fun z => minSimpV z ⊆ E₀) :=
          Finset.mem_filter.mpr ⟨hv_vert, le_of_eq hv_E₀⟩
        exact ((hyE₀_VE v).mp hv_VE₀).trans hy₀_eq_yE₀.symm
      · right
        have hv_VE₁ : v ∈ (sd2AnnVertFinset S_raw).filter (fun z => minSimpV z ⊆ E₁) :=
          Finset.mem_filter.mpr ⟨hv_vert, le_of_eq hv_E₁⟩
        exact ((hyE₁_VE v).mp hv_VE₁).trans hy₁_eq_yE₁.symm
  have hIntSupp : ∀ (k : ℕ) (hk : k < ch.length),
      0 < k → k < ch.length - 1 → minSimpV (ch[k]'hk) = F' := by
    intro k hk hk0 hkL
    have h0 : 0 < ch.length := by omega
    have hL : ch.length - 1 < ch.length := by omega
    have hne0 : ch[k]'hk ≠ ch[0]'h0 := fun heq => by
      have := (hNodup.getElem_inj_iff).mp heq; omega
    have hneL : ch[k]'hk ≠ ch[ch.length - 1]'hL := fun heq => by
      have := (hNodup.getElem_inj_iff).mp heq; omega
    have hnot2 : (minSimpV (ch[k]'hk)).card ≠ 2 := by
      intro hc2
      rcases (hEndIff h0 hL (ch[k]'hk)).mpr ⟨List.getElem_mem hk, hc2⟩ with h | h
      · exact hne0 h
      · exact hneL h
    have hk_VF : ch[k]'hk ∈ V_F := (hMem _).mp (List.getElem_mem hk)
    have hk_ge2 : 2 ≤ (minSimpV (ch[k]'hk)).card :=
      hCardGe2 _ (Finset.mem_filter.mp hk_VF).1
    have hk_le3 : (minSimpV (ch[k]'hk)).card ≤ 3 := (hVF_props _ hk_VF).2.1
    have hk_eq3 : (minSimpV (ch[k]'hk)).card = 3 := by omega
    exact (hVF_props _ hk_VF).2.2 hk_eq3
  refine ⟨⟨ch, hlen2, hNodup, hMem, hEdgeIff, hTF_empty, hEndIff, hIntSupp⟩, ?_⟩
  rw [hTF_empty, Finset.card_empty, Nat.cast_zero, add_zero]
  exact hEuler_VE


theorem sd2_tet_slice_bdry_edges_and_2d_proj : ∀ (K₁ : CombMan3) (V_S₁ : Finset (Fin K₁.n))
      (J_sgn : Finset (Finset (Fin K₁.n)))
      (cellsOfTet₁ : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List PolyCell3)
      (Ψ_K : R3 → ℝ) (c_slit : ℝ) (S_raw : List AnnTri3)
      (stars : List ((Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) ×
                      PolyCell3 × R3 × List R3))
      (minSimpV : R3 → Finset (Fin K₁.n))
      (minSimpE : Finset R3 → Finset (Fin K₁.n))
      (minSimpT : AnnTri3 → Finset (Fin K₁.n))
      (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      IsSd2JoinSupportSpec K₁ V_S₁ J_sgn cellsOfTet₁ Ψ_K c_slit S_raw stars
        minSimpV minSimpE minSimpT →
      t₁ ∈ K₁.tets →
      tetFinset t₁ ∈ J_sgn →
      (let F := tetFinset t₁;
       let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2);
       let S_F : List AnnTri3 :=
         (stars.filter (fun s => decide (s.1 = t₁))).flatMap
           (fun s => pullbackStarTris s.2.2.1 s.2.2.2);
       ∃ π_2D : R3 →ₗ[ℝ] ℝ × ℝ,
         S_F ≠ [] ∧
         S_F.Nodup ∧
         (annDirEdges S_F).Nodup ∧
         Set.InjOn π_2D {y : R3 | y ∈ polyCellSet (tetCell T) ∧ Ψ_K y = c_slit} ∧
         (∀ v ∈ sd2AnnVertFinset S_F, v ∈ polyCellSet (tetCell T) ∧ Ψ_K v = c_slit) ∧
         (let tris₂ := S_F.map (fun t => (π_2D t.1, π_2D t.2.1, π_2D t.2.2));
          let dirE := tris₂.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]);
          tris₂ ≠ [] ∧
          tris₂.Nodup ∧
          dirE.Nodup ∧
          (∀ t ∈ tris₂, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) ∧
          (∀ t₁' ∈ tris₂, ∀ t₂' ∈ tris₂,
            triHull2D t₁' ∩ triHull2D t₂' =
              convexHull ℝ (({t₁'.1, t₁'.2.1, t₁'.2.2} : Set (ℝ × ℝ)) ∩
                            {t₂'.1, t₂'.2.1, t₂'.2.2})) ∧
          (sd2PlanarVerts tris₂).card =
            ((sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ F)).card ∧
          (sd2PlanarUndirEdges tris₂).card =
            ((annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F)).card ∧
          tris₂.length =
            ((sd2AnnTriFinset S_raw).filter (fun t => minSimpT t ⊆ F)).card) ∧
         (∀ d ∈ annDirEdges S_F,
           ((d.2, d.1) ∉ annDirEdges S_F ↔
             ∃ u_opp ∈ F, F \ {u_opp} ∈ J_sgn ∧
               ∃ e ∈ (annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F \ {u_opp}),
                 (e : Set R3) = {d.1, d.2})) ∧
         (∀ u_opp ∈ F, F \ {u_opp} ∈ J_sgn →
           ∀ e ∈ (annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F \ {u_opp}),
             ∃ d ∈ annDirEdges S_F, (d.2, d.1) ∉ annDirEdges S_F ∧ (e : Set R3) = {d.1, d.2})) :=
by
  intro K₁ V_S₁ J_sgn cellsOfTet₁ Ψ_K c_slit S_raw stars minSimpV minSimpE minSimpT t₁
    hSpec ht₁_mem ht₁_J F T S_F
  classical
  let K_F : Set R3 := {y : R3 | y ∈ polyCellSet (tetCell T) ∧ Ψ_K y = c_slit}
  rcases hSpec with
    ⟨hc0, hc1, hOri_raw, hTets_nodup, _hGeom_inj, hΨ_cont, hJ_sub, hJ_ext, hJ_down,
     hTet_prop, hStars_nodup, hSraw_eq, hStars_iff, hStars_star,
     hMinV_spec, hMinE_spec, hMinT_spec, hStarMin⟩
  rcases hOri_raw with ⟨hSraw_nodup, hDirRaw_nodup, hSraw_noncol, hSraw_inter, _⟩
  have hTet_all := hTet_prop t₁ ht₁_mem ht₁_J
  rcases hTet_all with
    ⟨hF_card4, _hTetDet, hPolyEq, _hBaryCont, hIntIff, hOppHp, hPart,
     hΨ0, hΨ1, hGradPos, hRayMono⟩

  
  have hConv_poly : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    calc inner ℝ p.1 (a • x + b • y)
        = a * inner ℝ p.1 x + b * inner ℝ p.1 y := by
          rw [inner_add_right, inner_smul_right, inner_smul_right]
      _ ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = p.2 := by linear_combination p.2 * hab

  have hSimp_mono : ∀ {S₁ S₂ : Finset (Fin K₁.n)},
      S₁ ⊆ S₂ → simplexCarrier K₁.n S₁ ⊆ simplexCarrier K₁.n S₂ := by
    intro S₁ S₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun h1 => hi (hsub h1))⟩

  have hBaryMem : ∀ {S : Finset (Fin K₁.n)},
      S.Nonempty → simpBarycenter K₁.n S ∈ simplexCarrier K₁.n S := by
    intro S hS
    have hcard_pos : 0 < S.card := Finset.card_pos.mpr hS
    have hcard_rpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hcard_pos
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [simpBarycenter]
      split_ifs
      · exact div_nonneg zero_le_one (le_of_lt hcard_rpos)
      · exact le_rfl
    · simp only [simpBarycenter, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      exact mul_one_div_cancel (ne_of_gt hcard_rpos)
    · intro i hi
      simp [simpBarycenter, hi]

  have hGeom_combo : ∀ (α β : ℝ) (w₁ w₂ : Fin K₁.n → ℝ),
      K₁.geomMap (α • w₁ + β • w₂) = α • K₁.geomMap w₁ + β • K₁.geomMap w₂ := by
    intro α β w₁ w₂
    simp only [CombMan3.geomMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

  have hHelperA : ∀ {a b c : R3}, ¬ Collinear ℝ ({a, b, c} : Set R3) →
      ∀ {S : Set R3}, S ⊆ ({a, b, c} : Set R3) → a ∈ convexHull ℝ S → a ∈ S := by
    intro a b c hnc S hS ha
    by_contra hna
    have hS_bc : S ⊆ ({b, c} : Set R3) := by
      intro x hx
      rcases hS hx with rfl | hbc
      · exact False.elim (hna hx)
      · exact hbc
    have ha_seg : a ∈ segment ℝ b c := by
      rw [← convexHull_pair]
      exact convexHull_mono hS_bc ha
    rcases ha_seg with ⟨α, β, _, _, hαβ, hab⟩
    apply hnc
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨b, c - b, ?_⟩
    intro p hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨β, ?_⟩
      have hα : α = 1 - β := by linarith
      rw [← hab, hα, vadd_eq_add]
      ext i; simp; ring
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

  have hHelperB : ∀ {a b c : R3}, ¬ Collinear ℝ ({a, b, c} : Set R3) →
      ∀ {S : Set R3}, S ⊆ ({a, b, c} : Set R3) →
      (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ convexHull ℝ S →
      a ≠ b ∧ a ∈ S ∧ b ∈ S := by
    intro a b c hnc S hS hm
    have hab_ne : a ≠ b := by
      rintro rfl
      apply hnc
      have heq : ({a, a, c} : Set R3) = {a, c} := by ext x; simp
      rw [heq]
      exact collinear_pair ℝ a c
    have hfirst : ∀ {x y z : R3}, ¬ Collinear ℝ ({x, y, z} : Set R3) →
        S ⊆ ({x, y, z} : Set R3) →
        (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ convexHull ℝ S → x ∈ S := by
      intro x y z hnc' hS' hm'
      by_contra hnx
      have hS_yz : S ⊆ ({y, z} : Set R3) := by
        intro w hw
        rcases hS' hw with rfl | hyz
        · exact False.elim (hnx hw)
        · exact hyz
      have hm_seg : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ segment ℝ y z := by
        rw [← convexHull_pair]
        exact convexHull_mono hS_yz hm'
      rcases hm_seg with ⟨α, β, _, _, hαβ, hyz_eq⟩
      have hx_eq : x = (2 * β) • (z - y) + y := by
        ext i
        have hi := congrArg (fun v : R3 => v i) hyz_eq
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hi ⊢
        have hα : α = 1 - β := by linarith
        rw [hα] at hi
        calc x.ofLp i = 2 * ((1 - β) * y.ofLp i + β * z.ofLp i) - y.ofLp i := by linarith
          _ = 2 * β * (z.ofLp i - y.ofLp i) + y.ofLp i := by ring
      apply hnc'
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨y, z - y, ?_⟩
      intro p hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨2 * β, by rw [vadd_eq_add]; exact hx_eq⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    have hperm : ({b, a, c} : Set R3) = {a, b, c} := by
      ext x; simp [or_left_comm]
    refine ⟨hab_ne, hfirst hnc hS hm, hfirst (hperm ▸ hnc) (hperm ▸ hS) ?_⟩
    rwa [add_comm]

  have hCross_self : ∀ a : R3, crossR3 a a = 0 := by
    intro a; ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring

  have hCross_anticomm : ∀ a b : R3, crossR3 a b = -crossR3 b a := by
    intro a b; ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring

  have hCross_add_right : ∀ a b c : R3, crossR3 a (b + c) = crossR3 a b + crossR3 a c := by
    intro a b c; ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring

  have hCross_smul_right : ∀ (r : ℝ) (a b : R3), crossR3 a (r • b) = r • crossR3 a b := by
    intro r a b; ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring

  have hCross_smul_left : ∀ (r : ℝ) (a b : R3), crossR3 (r • a) b = r • crossR3 a b := by
    intro r a b; ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring

  have hCross_baccab : ∀ a b c : R3,
      crossR3 a (crossR3 b c) = (inner ℝ a c) • b - (inner ℝ a b) • c := by
    intro a b c
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

  have hInner_cross_cyclic : ∀ a b c : R3,
      inner ℝ a (crossR3 b c) = inner ℝ (crossR3 a b) c := by
    intro a b c
    simp [crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three]
    ring

  have hDet3_eq : ∀ a b c : R3, det3Vec a b c = inner ℝ a (crossR3 b c) := by
    intro a b c
    simp [det3Vec, crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three]
    ring

  have hDet3_shift : ∀ b x₁ d x₂ : R3,
      det3Vec (x₁ - b) d (x₂ - b) = inner ℝ (x₁ - b) (crossR3 d (x₂ - x₁)) := by
    intro b x₁ d x₂
    simp [det3Vec, crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three]
    ring

  
  have hPillar1 :
      S_F ≠ [] ∧
      S_F.Nodup ∧
      (annDirEdges S_F).Nodup ∧
      (∀ t ∈ S_F, t ∈ S_raw ∧ annTriSet t ⊆ K_F) ∧
      K_F = annSurfCarrier S_F ∧
      (∀ v ∈ sd2AnnVertFinset S_F, v ∈ K_F) ∧
      sd2AnnVertFinset S_F = (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ F) ∧
      annUndirEdges S_F = (annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F) ∧
      sd2AnnTriFinset S_F = (sd2AnnTriFinset S_raw).filter (fun t => minSimpT t ⊆ F) ∧
      S_F.length = ((sd2AnnTriFinset S_raw).filter (fun t => minSimpT t ⊆ F)).card := by
    have hSub_SF : ∀ t ∈ S_F, t ∈ S_raw := by
      intro t ht
      rw [hSraw_eq]
      rcases List.mem_flatMap.mp ht with ⟨s, hs_filt, ht_star⟩
      exact List.mem_flatMap.mpr ⟨s, (List.mem_filter.mp hs_filt).1, ht_star⟩
    have hSub_dir : ∀ d ∈ annDirEdges S_F, d ∈ annDirEdges S_raw := by
      intro d hd
      rcases List.mem_flatMap.mp hd with ⟨t, htSF, hd_t⟩
      exact List.mem_flatMap.mpr ⟨t, hSub_SF t htSF, hd_t⟩
    have hNodup_flat_of_sub : ∀ {α β : Type} {L' L : List α} (f : α → List β),
        L'.Nodup → (∀ x ∈ L', x ∈ L) → (L.flatMap f).Nodup → (L'.flatMap f).Nodup := by
      intro α β L' L f hL' hSub hLF
      obtain ⟨hEach, hPair⟩ := List.nodup_flatMap.mp hLF
      refine List.nodup_flatMap.mpr ⟨fun x hx => hEach x (hSub x hx), ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij e he1 he2
      have hne : L'[i] ≠ L'[j] := by
        intro heq
        exact Nat.ne_of_lt hij ((hL'.getElem_inj_iff).mp heq)
      rcases List.mem_iff_getElem.mp (hSub L'[i] (List.getElem_mem hi)) with ⟨i', hi', hi'_eq⟩
      rcases List.mem_iff_getElem.mp (hSub L'[j] (List.getElem_mem hj)) with ⟨j', hj', hj'_eq⟩
      have hij'_ne : i' ≠ j' := by
        rintro rfl
        exact hne (hi'_eq.symm.trans hj'_eq)
      rcases Nat.lt_or_gt_of_ne hij'_ne with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hPair i' j' hi' hj' hlt)
          (hi'_eq.symm ▸ he1) (hj'_eq.symm ▸ he2)
      · exact (List.pairwise_iff_getElem.mp hPair j' i' hj' hi' hgt)
          (hj'_eq.symm ▸ he2) (hi'_eq.symm ▸ he1)
    have hStars_nodup_raw : stars.Nodup := List.Nodup.of_map _ hStars_nodup
    have hStarsF_nodup : (stars.filter (fun s => decide (s.1 = t₁))).Nodup :=
      List.Sublist.nodup List.filter_sublist hStars_nodup_raw
    have hSF_nodup : S_F.Nodup := by
      refine hNodup_flat_of_sub
        (fun s : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) × PolyCell3 × R3 × List R3 =>
          pullbackStarTris s.2.2.1 s.2.2.2)
        hStarsF_nodup (fun s hs => (List.mem_filter.mp hs).1) ?_
      rwa [← hSraw_eq]
    have hDir_nodup : (annDirEdges S_F).Nodup :=
      hNodup_flat_of_sub (fun t : AnnTri3 => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])
        hSF_nodup hSub_SF hDirRaw_nodup
    have hStar_tri_c : ∀ s ∈ stars, ∀ t ∈ pullbackStarTris s.2.2.1 s.2.2.2,
        ∀ z ∈ annTriSet t, z ∈ polyCellSet s.2.1 ∧ Ψ_K z = c_slit := by
      intro s hs t ht z hz
      obtain ⟨w_H, d_H, hAff, hStar⟩ := hStars_star s hs
      have hz_car : z ∈ annSurfCarrier (pullbackStarTris s.2.2.1 s.2.2.2) := ⟨t, ht, hz⟩
      rw [← hStar.2.2.2.2.2.1] at hz_car
      rcases hz_car with ⟨hz_cell, hz_in⟩
      exact ⟨hz_cell, by linarith [hAff z hz_cell]⟩
    have hStarF_cell : ∀ s ∈ stars, s.1 = t₁ →
        s.2.1 ∈ cellsOfTet₁ t₁ ∧ polyCellSet s.2.1 ⊆ polyCellSet (tetCell T) := by
      intro s hs hs1
      have hmap : (t₁, s.2.1) ∈ stars.map (fun s => (s.1, s.2.1)) :=
        List.mem_map.mpr ⟨s, hs, Prod.ext hs1 rfl⟩
      have hH_mem : s.2.1 ∈ cellsOfTet₁ t₁ := ((hStars_iff t₁ s.2.1).mp hmap).2.2.1
      refine ⟨hH_mem, ?_⟩
      intro y hy
      rw [hPart.2.2]
      exact ⟨s.2.1, hH_mem, hy⟩
    have hSF_tri_KF : ∀ t ∈ S_F, t ∈ S_raw ∧ annTriSet t ⊆ K_F := by
      intro t ht
      refine ⟨hSub_SF t ht, ?_⟩
      rcases List.mem_flatMap.mp ht with ⟨s, hs_filt, ht_star⟩
      rcases List.mem_filter.mp hs_filt with ⟨hs_mem, hs_dec⟩
      have hs1 : s.1 = t₁ := of_decide_eq_true hs_dec
      intro z hz
      obtain ⟨hz_cell, hz_c⟩ := hStar_tri_c s hs_mem t ht_star z hz
      exact ⟨(hStarF_cell s hs_mem hs1).2 hz_cell, hz_c⟩
    have hKF_eq_car : K_F = annSurfCarrier S_F := by
      ext y
      constructor
      · rintro ⟨hy_T, hy_c⟩
        have hy_T' := hy_T
        rw [hPart.2.2] at hy_T'
        rcases hy_T' with ⟨H, hH_mem, hy_H⟩
        have hmap : (t₁, H) ∈ stars.map (fun s => (s.1, s.2.1)) :=
          (hStars_iff t₁ H).mpr ⟨ht₁_mem, ht₁_J, hH_mem, ⟨y, hy_H, hy_c⟩⟩
        rcases List.mem_map.mp hmap with ⟨s, hs_mem, hs_eq⟩
        have hs1 : s.1 = t₁ := (Prod.mk.inj hs_eq).1
        have hs2 : s.2.1 = H := (Prod.mk.inj hs_eq).2
        obtain ⟨w_H, d_H, hAff, hStar⟩ := hStars_star s hs_mem
        have hy_s : y ∈ polyCellSet s.2.1 := hs2 ▸ hy_H
        have hy_PH : y ∈ {z : R3 | z ∈ polyCellSet s.2.1 ∧ inner ℝ w_H z = c_slit - d_H} :=
          ⟨hy_s, by linarith [hAff y hy_s]⟩
        rw [hStar.2.2.2.2.2.1] at hy_PH
        rcases hy_PH with ⟨t, ht_star, hy_t⟩
        have hs_filt : s ∈ stars.filter (fun s => decide (s.1 = t₁)) :=
          List.mem_filter.mpr ⟨hs_mem, decide_eq_true hs1⟩
        exact ⟨t, List.mem_flatMap.mpr ⟨s, hs_filt, ht_star⟩, hy_t⟩
      · rintro ⟨t, htSF, hy_t⟩
        exact (hSF_tri_KF t htSF).2 hy_t
    have hVerts_KF : ∀ v ∈ sd2AnnVertFinset S_F, v ∈ K_F := by
      intro v hv
      simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
        List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with ⟨t, htSF, rfl | rfl | rfl⟩
      · exact (hSF_tri_KF t htSF).2 (subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp))
      · exact (hSF_tri_KF t htSF).2 (subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp))
      · exact (hSF_tri_KF t htSF).2 (subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp))
    have hSF_ne : S_F ≠ [] := by
      obtain ⟨hFA, hFB, _⟩ := hJ_ext F ht₁_J
      let q₀ := K₁.geomMap (simpBarycenter K₁.n (F ∩ V_S₁))
      let q₁ := K₁.geomMap (simpBarycenter K₁.n (F \ V_S₁))
      have hq₀_sub : q₀ ∈ K₁.geomMap '' simplexCarrier K₁.n (F ∩ V_S₁) :=
        ⟨_, hBaryMem hFA, rfl⟩
      have hq₁_sub : q₁ ∈ K₁.geomMap '' simplexCarrier K₁.n (F \ V_S₁) :=
        ⟨_, hBaryMem hFB, rfl⟩
      have hq₀_T : q₀ ∈ polyCellSet (tetCell T) := by
        rw [hPolyEq]
        exact ⟨_, hSimp_mono Finset.inter_subset_left (hBaryMem hFA), rfl⟩
      have hq₁_T : q₁ ∈ polyCellSet (tetCell T) := by
        rw [hPolyEq]
        exact ⟨_, hSimp_mono Finset.sdiff_subset (hBaryMem hFB), rfl⟩
      have hSub_T_car : polyCellSet (tetCell T) ⊆ K₁.geomMap '' K₁.carrier := by
        rw [hPolyEq]
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨w, ⟨t₁, ht₁_mem, hw⟩, rfl⟩
      let γ : ℝ → R3 := fun r => (1 - r) • q₀ + r • q₁
      have hCont_γ : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hMaps_γ : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (polyCellSet (tetCell T)) := by
        intro r hr
        exact hConv_poly (tetCell T) hq₀_T hq₁_T (by linarith [hr.2]) hr.1 (by ring)
      have hCont_Ψγ : ContinuousOn (Ψ_K ∘ γ) (Set.Icc (0 : ℝ) 1) :=
        (hΨ_cont.mono hSub_T_car).comp hCont_γ.continuousOn hMaps_γ
      have hγ0 : (Ψ_K ∘ γ) 0 = 0 := by
        change Ψ_K ((1 - 0 : ℝ) • q₀ + (0 : ℝ) • q₁) = 0
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        exact hΨ0 q₀ hq₀_sub
      have hγ1 : (Ψ_K ∘ γ) 1 = 1 := by
        change Ψ_K ((1 - 1 : ℝ) • q₀ + (1 : ℝ) • q₁) = 1
        simp only [sub_self, zero_smul, one_smul, zero_add]
        exact hΨ1 q₁ hq₁_sub
      have hc_mem : c_slit ∈ Set.Icc ((Ψ_K ∘ γ) 0) ((Ψ_K ∘ γ) 1) := by
        rw [hγ0, hγ1]
        exact ⟨le_of_lt hc0, le_of_lt hc1⟩
      obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc zero_le_one hCont_Ψγ hc_mem
      have hγ_KF : γ r₀ ∈ K_F := ⟨hMaps_γ hr₀_mem, hr₀_eq⟩
      rw [hKF_eq_car] at hγ_KF
      rcases hγ_KF with ⟨t, htSF, _⟩
      intro hnil
      rw [hnil] at htSF
      exact List.not_mem_nil htSF
    have hF_simp : F ∈ combManSimps K₁ := hJ_sub ht₁_J
    have hTri_eq : sd2AnnTriFinset S_F =
        (sd2AnnTriFinset S_raw).filter (fun t => minSimpT t ⊆ F) := by
      ext t
      simp only [sd2AnnTriFinset, Finset.mem_filter, List.mem_toFinset]
      constructor
      · intro htSF
        refine ⟨hSub_SF t htSF, ?_⟩
        rcases List.mem_flatMap.mp htSF with ⟨s, hs_filt, ht_star⟩
        rcases List.mem_filter.mp hs_filt with ⟨hs_mem, hs_dec⟩
        have hs1 : s.1 = t₁ := of_decide_eq_true hs_dec
        rw [(hStarMin s hs_mem t ht_star).2, hs1]
      · rintro ⟨ht_raw, ht_sub⟩
        have ht_raw' : t ∈ sd2AnnTriFinset S_raw := by
          simp only [sd2AnnTriFinset, List.mem_toFinset]
          exact ht_raw
        have ht_card4 : (minSimpT t).card = 4 := (hMinT_spec t ht_raw').2.1
        have ht_eq_F : minSimpT t = F :=
          Finset.eq_of_subset_of_card_le ht_sub (by rw [hF_card4, ht_card4])
        have ht_raw_list := ht_raw
        rw [hSraw_eq] at ht_raw_list
        rcases List.mem_flatMap.mp ht_raw_list with ⟨s', hs'_mem, ht_star'⟩
        have hmap' : (s'.1, s'.2.1) ∈ stars.map (fun s => (s.1, s.2.1)) :=
          List.mem_map.mpr ⟨s', hs'_mem, rfl⟩
        have hs'1_mem : s'.1 ∈ K₁.tets := ((hStars_iff s'.1 s'.2.1).mp hmap').1
        have htet_eq : tetFinset s'.1 = tetFinset t₁ := by
          rw [← (hStarMin s' hs'_mem t ht_star').2, ht_eq_F]
        rcases List.mem_iff_getElem.mp hs'1_mem with ⟨i, hi, hi_eq⟩
        rcases List.mem_iff_getElem.mp ht₁_mem with ⟨j, hj, hj_eq⟩
        have hij_map : (K₁.tets.map tetFinset)[i]'(by simpa using hi) =
            (K₁.tets.map tetFinset)[j]'(by simpa using hj) := by
          simp only [List.getElem_map, hi_eq, hj_eq, htet_eq]
        have hij : i = j := (hTets_nodup.getElem_inj_iff).mp hij_map
        have hs'1_eq : s'.1 = t₁ := by subst hij; exact hi_eq.symm.trans hj_eq
        exact List.mem_flatMap.mpr ⟨s',
          List.mem_filter.mpr ⟨hs'_mem, decide_eq_true hs'1_eq⟩, ht_star'⟩
    have hLen_eq : S_F.length =
        ((sd2AnnTriFinset S_raw).filter (fun t => minSimpT t ⊆ F)).card := by
      rw [← hTri_eq]
      dsimp only [sd2AnnTriFinset]
      exact (List.toFinset_card_of_nodup hSF_nodup).symm
    have hVert_eq : sd2AnnVertFinset S_F =
        (sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ F) := by
      ext v
      simp only [Finset.mem_filter]
      constructor
      · intro hvSF
        have hv_raw : v ∈ sd2AnnVertFinset S_raw := by
          simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset,
            List.mem_dedup, List.mem_flatMap] at hvSF ⊢
          rcases hvSF with ⟨t, htSF, hv_t⟩
          exact ⟨t, hSub_SF t htSF, hv_t⟩
        have hv_KF : v ∈ K_F := hVerts_KF v hvSF
        have hv_car : v ∈ K₁.geomMap '' simplexCarrier K₁.n F := by
          rw [← hPolyEq]
          exact hv_KF.1
        exact ⟨hv_raw, ((hMinV_spec v hv_raw).2.2 F hF_simp).mp hv_car⟩
      · rintro ⟨hv_raw, hv_sub⟩
        have hv_c : Ψ_K v = c_slit := (hMinV_spec v hv_raw).1
        have hv_car : v ∈ K₁.geomMap '' simplexCarrier K₁.n F :=
          ((hMinV_spec v hv_raw).2.2 F hF_simp).mpr hv_sub
        rw [← hPolyEq] at hv_car
        have hv_KF : v ∈ K_F := ⟨hv_car, hv_c⟩
        rw [hKF_eq_car] at hv_KF
        rcases hv_KF with ⟨t, htSF, hv_t⟩
        have hv_raw' := hv_raw
        simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
          List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv_raw' ⊢
        rcases hv_raw' with ⟨t', ht'raw, hv_t'⟩
        have hv_in_t' : v ∈ annTriSet t' := by
          rcases hv_t' with rfl | rfl | rfl <;>
            exact subset_convexHull ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) (by simp)
        have hv_inter : v ∈ convexHull ℝ
            (({t'.1, t'.2.1, t'.2.2} : Set R3) ∩ {t.1, t.2.1, t.2.2}) := by
          rw [← hSraw_inter t' ht'raw t (hSub_SF t htSF)]
          exact ⟨hv_in_t', hv_t⟩
        have hv_in_verts_t : v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
          have hnc' := hSraw_noncol t' ht'raw
          rcases hv_t' with rfl | rfl | rfl
          · exact (hHelperA hnc' Set.inter_subset_left hv_inter).2
          · have hp : ({t'.2.1, t'.2.2, t'.1} : Set R3) = {t'.1, t'.2.1, t'.2.2} := by
              ext z; simp; tauto
            exact (hHelperA (hp ▸ hnc') (hp ▸ Set.inter_subset_left) hv_inter).2
          · have hp : ({t'.2.2, t'.1, t'.2.1} : Set R3) = {t'.1, t'.2.1, t'.2.2} := by
              ext z; simp; tauto
            exact (hHelperA (hp ▸ hnc') (hp ▸ Set.inter_subset_left) hv_inter).2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_in_verts_t
        exact ⟨t, htSF, hv_in_verts_t⟩
    have hEdge_eq : annUndirEdges S_F =
        (annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F) := by
      ext e
      simp only [Finset.mem_filter]
      constructor
      · intro heSF
        have heSF' := heSF
        simp only [annUndirEdges, Finset.mem_image, List.mem_toFinset] at heSF'
        rcases heSF' with ⟨d, hdSF, rfl⟩
        have he_raw : ({d.1, d.2} : Finset R3) ∈ annUndirEdges S_raw := by
          simp only [annUndirEdges, Finset.mem_image, List.mem_toFinset]
          exact ⟨d, hSub_dir d hdSF, by ext z; simp⟩
        rcases List.mem_flatMap.mp hdSF with ⟨t, htSF, hd_t⟩
        have hverts_car : ({t.1, t.2.1, t.2.2} : Set R3) ⊆
            K₁.geomMap '' simplexCarrier K₁.n F := by
          intro z hz
          rw [← hPolyEq]
          exact ((hSF_tri_KF t htSF).2
            (subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) hz)).1
        have hd_sub : (({d.1, d.2} : Finset R3) : Set R3) ⊆
            K₁.geomMap '' simplexCarrier K₁.n F := by
          intro z hz
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_t
          rcases hd_t with rfl | rfl | rfl <;> rcases hz with rfl | rfl <;>
            exact hverts_car (by simp)
        exact ⟨he_raw, ((hMinE_spec _ he_raw).2.2 F hF_simp).mp hd_sub⟩
      · rintro ⟨he_raw, he_sub⟩
        have he_car : (e : Set R3) ⊆ K₁.geomMap '' simplexCarrier K₁.n F :=
          ((hMinE_spec e he_raw).2.2 F hF_simp).mpr he_sub
        have he_raw' := he_raw
        simp only [annUndirEdges, Finset.mem_image, List.mem_toFinset] at he_raw'
        rcases he_raw' with ⟨d', hd'_raw, hd'_eq⟩
        have hd'1_T : d'.1 ∈ polyCellSet (tetCell T) := by
          rw [hPolyEq]
          apply he_car
          simp [← hd'_eq]
        have hd'2_T : d'.2 ∈ polyCellSet (tetCell T) := by
          rw [hPolyEq]
          apply he_car
          simp [← hd'_eq]
        let m : R3 := (1 / 2 : ℝ) • d'.1 + (1 / 2 : ℝ) • d'.2
        have hm_T : m ∈ polyCellSet (tetCell T) :=
          hConv_poly (tetCell T) hd'1_T hd'2_T (by norm_num) (by norm_num) (by norm_num)
        rcases List.mem_flatMap.mp hd'_raw with ⟨t', ht'raw, hd'_t'⟩
        have hm_t' : m ∈ annTriSet t' := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'_t'
          have hconv_t' : Convex ℝ (annTriSet t') := convex_convexHull ℝ _
          rcases hd'_t' with rfl | rfl | rfl <;>
            exact hconv_t'
              (subset_convexHull ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) (by simp))
              (subset_convexHull ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) (by simp))
              (by norm_num) (by norm_num) (by norm_num)
        have ht'raw_s := ht'raw
        rw [hSraw_eq] at ht'raw_s
        rcases List.mem_flatMap.mp ht'raw_s with ⟨s', hs'_mem, ht'_star⟩
        have hm_c : Ψ_K m = c_slit := (hStar_tri_c s' hs'_mem t' ht'_star m hm_t').2
        have hm_KF : m ∈ K_F := ⟨hm_T, hm_c⟩
        rw [hKF_eq_car] at hm_KF
        rcases hm_KF with ⟨t, htSF, hm_t⟩
        have hm_inter : m ∈ convexHull ℝ
            (({t'.1, t'.2.1, t'.2.2} : Set R3) ∩ {t.1, t.2.1, t.2.2}) := by
          rw [← hSraw_inter t' ht'raw t (hSub_SF t htSF)]
          exact ⟨hm_t', hm_t⟩
        have hd'_in_t : d'.1 ≠ d'.2 ∧
            d'.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
            d'.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
          have hnc' := hSraw_noncol t' ht'raw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'_t'
          rcases hd'_t' with rfl | rfl | rfl
          · obtain ⟨hne, h1, h2⟩ := hHelperB hnc' Set.inter_subset_left hm_inter
            exact ⟨hne, h1.2, h2.2⟩
          · have hp : ({t'.2.1, t'.2.2, t'.1} : Set R3) = {t'.1, t'.2.1, t'.2.2} := by
              ext z; simp; tauto
            obtain ⟨hne, h1, h2⟩ := hHelperB (hp ▸ hnc') (hp ▸ Set.inter_subset_left) hm_inter
            exact ⟨hne, h1.2, h2.2⟩
          · have hp : ({t'.2.2, t'.1, t'.2.1} : Set R3) = {t'.1, t'.2.1, t'.2.2} := by
              ext z; simp; tauto
            obtain ⟨hne, h1, h2⟩ := hHelperB (hp ▸ hnc') (hp ▸ Set.inter_subset_left) hm_inter
            exact ⟨hne, h1.2, h2.2⟩
        rcases hd'_in_t with ⟨hd'_ne, hd'1_t, hd'2_t⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd'1_t hd'2_t
        have hex_d : ∃ d ∈ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (R3 × R3)),
            ({d.1, d.2} : Set R3) = {d'.1, d'.2} := by
          rcases hd'1_t with h1 | h1 | h1 <;> rcases hd'2_t with h2 | h2 | h2
          · exact False.elim (hd'_ne (h1.trans h2.symm))
          · exact ⟨(t.1, t.2.1), by simp, by ext z; simp [h1, h2]⟩
          · exact ⟨(t.2.2, t.1), by simp, by ext z; simp [h1, h2, or_comm]⟩
          · exact ⟨(t.1, t.2.1), by simp, by ext z; simp [h1, h2, or_comm]⟩
          · exact False.elim (hd'_ne (h1.trans h2.symm))
          · exact ⟨(t.2.1, t.2.2), by simp, by ext z; simp [h1, h2]⟩
          · exact ⟨(t.2.2, t.1), by simp, by ext z; simp [h1, h2]⟩
          · exact ⟨(t.2.1, t.2.2), by simp, by ext z; simp [h1, h2, or_comm]⟩
          · exact False.elim (hd'_ne (h1.trans h2.symm))
        rcases hex_d with ⟨d, hd_list, hd_pair⟩
        simp only [annUndirEdges, Finset.mem_image, List.mem_toFinset]
        refine ⟨d, List.mem_flatMap.mpr ⟨t, htSF, hd_list⟩, ?_⟩
        ext z
        have hz_pair := Set.ext_iff.mp hd_pair z
        simp only [← hd'_eq, Finset.mem_insert, Finset.mem_singleton]
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz_pair
    exact ⟨hSF_ne, hSF_nodup, hDir_nodup, hSF_tri_KF, hKF_eq_car, hVerts_KF,
      hVert_eq, hEdge_eq, hTri_eq, hLen_eq⟩

  rcases hPillar1 with
    ⟨hSF_ne, hSF_nodup, hDir_nodup, hSF_tri_KF, hKF_eq_car, hVerts_KF,
     hVert_eq, hEdge_eq, _hTri_eq, hLen_eq⟩

  
  have hPillar2 : ∀ d ∈ annDirEdges S_F,
      ((d.2, d.1) ∉ annDirEdges S_F ↔
        ∃ u_opp ∈ F, F \ {u_opp} ∈ J_sgn ∧
          ∃ e ∈ (annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F \ {u_opp}),
            (e : Set R3) = {d.1, d.2}) := by
    have hSpoke_no_rhs : ∀ s ∈ stars, s.1 = t₁ → ∀ u_opp ∈ F,
        ∀ e ∈ (annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F \ {u_opp}),
        s.2.2.1 ∉ (e : Set R3) := by
      intro s hs hs1 u_opp hu_opp e he_filt hb_mem
      obtain ⟨_, _, _, hStar⟩ := hStars_star s hs
      have hk3 : 3 ≤ s.2.2.2.length := hStar.1
      let j0 : Fin s.2.2.2.length := ⟨0, by omega⟩
      let t0 : AnnTri3 :=
        (s.2.2.1, s.2.2.2[j0.val]'j0.isLt,
         s.2.2.2[(j0.val + 1) % s.2.2.2.length]'(Nat.mod_lt _ (by omega)))
      have ht0 : t0 ∈ pullbackStarTris s.2.2.1 s.2.2.2 :=
        List.mem_map.mpr ⟨j0, List.mem_finRange j0, rfl⟩
      have hmin_b : minSimpV s.2.2.1 = F := by
        rw [(hStarMin s hs t0 ht0).1, hs1]
      rcases Finset.mem_filter.mp he_filt with ⟨he_raw, he_sub⟩
      have hmin_e : minSimpE e = e.biUnion minSimpV := (hMinE_spec e he_raw).1
      have hu_in_e : u_opp ∈ minSimpE e := by
        rw [hmin_e]
        exact Finset.mem_biUnion.mpr ⟨s.2.2.1, Finset.mem_coe.mp hb_mem, hmin_b.symm ▸ hu_opp⟩
      have hu_sdiff : u_opp ∈ F \ {u_opp} := he_sub hu_in_e
      exact (Finset.mem_sdiff.mp hu_sdiff).2 (Finset.mem_singleton_self u_opp)

    have hCentroid_isol : ∀ s ∈ stars, s.1 = t₁ → ∀ s' ∈ stars, s'.1 = t₁ →
        s.2.1 ≠ s'.2.1 → s'.2.2.1 ∉ polyCellSet s.2.1 := by
      intro s hs hs1 s' hs' hs'1 hH_ne hb_in
      have hH_mem : s.2.1 ∈ cellsOfTet₁ t₁ :=
        ((hStars_iff t₁ s.2.1).mp (List.mem_map.mpr ⟨s, hs, Prod.ext hs1 rfl⟩)).2.2.1
      have hH'_mem : s'.2.1 ∈ cellsOfTet₁ t₁ :=
        ((hStars_iff t₁ s'.2.1).mp (List.mem_map.mpr ⟨s', hs', Prod.ext hs'1 rfl⟩)).2.2.1
      rcases List.mem_iff_getElem.mp hH_mem with ⟨i, hi, hi_eq⟩
      rcases List.mem_iff_getElem.mp hH'_mem with ⟨j, hj, hj_eq⟩
      have hij : (⟨i, hi⟩ : Fin (cellsOfTet₁ t₁).length) ≠ ⟨j, hj⟩ := by
        intro heq
        have hij_val : i = j := Fin.ext_iff.mp heq
        subst hij_val
        exact hH_ne (hi_eq.symm.trans hj_eq)
      have hDisj : Disjoint (interior (polyCellSet s.2.1)) (interior (polyCellSet s'.2.1)) := by
        simpa only [Fin.getElem_fin, hi_eq, hj_eq] using hPart.2.1 ⟨i, hi⟩ ⟨j, hj⟩ hij
      obtain ⟨_, _, _, hStar_s⟩ := hStars_star s hs
      obtain ⟨_, _, _, hStar_s'⟩ := hStars_star s' hs'
      have hb_int : s.2.2.1 ∈ interior (polyCellSet s.2.1) := hStar_s.2.2.1
      have hb'_int : s'.2.2.1 ∈ interior (polyCellSet s'.2.1) := hStar_s'.2.2.1
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior s'.2.2.1 hb'_int
      let D : ℝ := ‖s.2.2.1 - s'.2.2.1‖ + 1
      have hD_pos : 0 < D := by dsimp only [D]; linarith [norm_nonneg (s.2.2.1 - s'.2.2.1)]
      let δ : ℝ := min (1 / 2) (r / (2 * D))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hr_pos (by linarith))
      have hδ_le12 : δ ≤ 1 / 2 := min_le_left _ _
      have hδ_le_r : δ ≤ r / (2 * D) := min_le_right _ _
      let z : R3 := (1 - δ) • s'.2.2.1 + δ • s.2.2.1
      have hz_int1 : z ∈ interior (polyCellSet s.2.1) :=
        (hConv_poly s.2.1).combo_self_interior_mem_interior hb_in hb_int
          (by linarith) hδ_pos (by ring)
      have hz_diff : z - s'.2.2.1 = δ • (s.2.2.1 - s'.2.2.1) := by
        dsimp only [z]; ext k; simp; ring
      have hz_dist : dist z s'.2.2.1 < r := by
        rw [dist_eq_norm, hz_diff, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
        have hlt_D : ‖s.2.2.1 - s'.2.2.1‖ < D := by dsimp only [D]; linarith
        calc δ * ‖s.2.2.1 - s'.2.2.1‖
            < δ * D := mul_lt_mul_of_pos_left hlt_D hδ_pos
          _ ≤ (r / (2 * D)) * D := mul_le_mul_of_nonneg_right hδ_le_r (le_of_lt hD_pos)
          _ = r / 2 := by field_simp
          _ < r := by linarith
      have hz_int2 : z ∈ interior (polyCellSet s'.2.1) := hr_ball hz_dist
      exact Set.disjoint_left.mp hDisj hz_int1 hz_int2

    have hOpp_lt_on_int : ∀ u_opp ∈ F,
        let hp := sd2TetOppHalfspace K₁.pos t₁ u_opp
        ∀ y ∈ interior (polyCellSet (tetCell T)), inner ℝ hp.1 y < hp.2 := by
      intro u_opp hu_opp hp y hy_int
      obtain ⟨hhp_mem, hhp_ne, _⟩ := hOppHp u_opp hu_opp
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_int
      have hn_pos : 0 < ‖hp.1‖ := norm_pos_iff.mpr hhp_ne
      have hsq_pos : 0 < inner ℝ hp.1 hp.1 := real_inner_self_pos.mpr hhp_ne
      let δ : ℝ := r / (2 * ‖hp.1‖)
      have hδ_pos : 0 < δ := div_pos hr_pos (by linarith)
      have hy_ball : y + δ • hp.1 ∈ Metric.ball y r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδ_pos)]
        calc (r / (2 * ‖hp.1‖)) * ‖hp.1‖ = r / 2 := by field_simp
          _ < r := by linarith
      have hle : inner ℝ hp.1 (y + δ • hp.1) ≤ hp.2 :=
        (interior_subset (hr_ball hy_ball)) hp hhp_mem
      rw [inner_add_right, inner_smul_right] at hle
      have hpos_prod : 0 < δ * inner ℝ hp.1 hp.1 := mul_pos hδ_pos hsq_pos
      linarith

    have hOutward_law : ∀ u_opp ∈ F, F \ {u_opp} ∈ J_sgn →
        ∀ s_st ∈ stars, s_st.1 = t₁ →
        ∀ t_st ∈ pullbackStarTris s_st.2.2.1 s_st.2.2.2,
        t_st.2.1 ∈ K₁.geomMap '' simplexCarrier K₁.n (F \ {u_opp}) →
        t_st.2.2 ∈ K₁.geomMap '' simplexCarrier K₁.n (F \ {u_opp}) →
        0 < inner ℝ
          (crossR3 (sd2TetOppHalfspace K₁.pos t₁ u_opp).1 (sd2JoinDir K₁ V_S₁ (F \ {u_opp})))
          (t_st.2.2 - t_st.2.1) := by
      intro u_opp hu_opp hF'J s_st hs_st hs_st1 t_st ht_st hx1_F' hx2_F'
      let F' := F \ {u_opp}
      let hp := sd2TetOppHalfspace K₁.pos t₁ u_opp
      let d_F' := sd2JoinDir K₁ V_S₁ F'
      obtain ⟨_, hhp_ne, hhp_iff⟩ := hOppHp u_opp hu_opp
      have hsq_n : 0 < inner ℝ hp.1 hp.1 := real_inner_self_pos.mpr hhp_ne
      have hF'_sub_T : K₁.geomMap '' simplexCarrier K₁.n F' ⊆ polyCellSet (tetCell T) := by
        rw [hPolyEq]
        exact Set.image_mono (hSimp_mono Finset.sdiff_subset)
      have hx1_eq : inner ℝ hp.1 t_st.2.1 = hp.2 := (hhp_iff t_st.2.1 (hF'_sub_T hx1_F')).mpr hx1_F'
      have hx2_eq : inner ℝ hp.1 t_st.2.2 = hp.2 := (hhp_iff t_st.2.2 (hF'_sub_T hx2_F')).mpr hx2_F'
      have hdx_orth : inner ℝ hp.1 (t_st.2.2 - t_st.2.1) = 0 := by
        rw [inner_sub_right, hx2_eq, hx1_eq, sub_self]
      have ht_st1_eq : t_st.1 = s_st.2.2.1 := by
        rcases List.mem_map.mp ht_st with ⟨_, _, hmk⟩
        exact (congrArg Prod.fst hmk).symm
      obtain ⟨w_H, d_H, hAff, hStar⟩ := hStars_star s_st hs_st
      have hH_mem : s_st.2.1 ∈ cellsOfTet₁ t₁ :=
        ((hStars_iff t₁ s_st.2.1).mp (List.mem_map.mpr ⟨s_st, hs_st, Prod.ext hs_st1 rfl⟩)).2.2.1
      have hH_sub_T : polyCellSet s_st.2.1 ⊆ polyCellSet (tetCell T) := by
        intro y hy; rw [hPart.2.2]; exact ⟨s_st.2.1, hH_mem, hy⟩
      have hb_int_T : t_st.1 ∈ interior (polyCellSet (tetCell T)) := by
        rw [ht_st1_eq]
        exact interior_mono hH_sub_T hStar.2.2.1
      have hb_lt : inner ℝ hp.1 t_st.1 < hp.2 := hOpp_lt_on_int u_opp hu_opp t_st.1 hb_int_T
      have hu_pos : 0 < inner ℝ hp.1 (t_st.2.1 - t_st.1) := by
        rw [inner_sub_right, hx1_eq]; linarith
      obtain ⟨hF'A, hF'B, _⟩ := hJ_ext F' hF'J
      let q₀' := K₁.geomMap (simpBarycenter K₁.n (F' ∩ V_S₁))
      let q₁' := K₁.geomMap (simpBarycenter K₁.n (F' \ V_S₁))
      have hq₀'_F' : q₀' ∈ K₁.geomMap '' simplexCarrier K₁.n F' :=
        ⟨_, hSimp_mono Finset.inter_subset_left (hBaryMem hF'A), rfl⟩
      have hq₁'_F' : q₁' ∈ K₁.geomMap '' simplexCarrier K₁.n F' :=
        ⟨_, hSimp_mono Finset.sdiff_subset (hBaryMem hF'B), rfl⟩
      have hdF'_orth : inner ℝ hp.1 d_F' = 0 := by
        change inner ℝ hp.1 (q₁' - q₀') = 0
        rw [inner_sub_right,
          (hhp_iff q₁' (hF'_sub_T hq₁'_F')).mpr hq₁'_F',
          (hhp_iff q₀' (hF'_sub_T hq₀'_F')).mpr hq₀'_F', sub_self]
      have hq₀'_FA : q₀' ∈ K₁.geomMap '' simplexCarrier K₁.n (F ∩ V_S₁) :=
        ⟨_, hSimp_mono (Finset.inter_subset_inter_right Finset.sdiff_subset) (hBaryMem hF'A), rfl⟩
      have hq₁'_FB : q₁' ∈ K₁.geomMap '' simplexCarrier K₁.n (F \ V_S₁) :=
        ⟨_, hSimp_mono (Finset.sdiff_subset_sdiff Finset.sdiff_subset Finset.Subset.rfl)
          (hBaryMem hF'B), rfl⟩
      have hb_cell : s_st.2.2.1 ∈ polyCellSet s_st.2.1 := interior_subset hStar.2.2.1
      have hb_psi : Ψ_K s_st.2.2.1 < 1 := by
        have hb_eq : Ψ_K s_st.2.2.1 = c_slit := by linarith [hAff s_st.2.2.1 hb_cell, hStar.2.2.2.1]
        linarith
      have hgrad_pos : (3 / 10 : ℝ) ≤ inner ℝ w_H d_F' :=
        hGradPos s_st.2.1 hH_mem ⟨s_st.2.2.1, hb_cell, hb_psi⟩ w_H d_H hAff q₀' hq₀'_FA q₁' hq₁'_FB
      have hw_pos_gt : c_slit - d_H < inner ℝ w_H (t_st.1 + d_F') := by
        rw [ht_st1_eq, inner_add_right, hStar.2.2.2.1]
        linarith
      have hdet_pos : 0 < det3Vec (t_st.2.1 - t_st.1) d_F' (t_st.2.2 - t_st.1) := by
        have h12 := hStar.2.2.2.2.2.2.2.2.2.2.2.1 t_st ht_st (t_st.1 + d_F') hw_pos_gt
        simpa only [one_mul, add_sub_cancel_left] using h12
      rw [hDet3_shift] at hdet_pos
      have hcross1 : crossR3 hp.1 (crossR3 d_F' (t_st.2.2 - t_st.2.1)) = 0 := by
        rw [hCross_baccab, hdx_orth, hdF'_orth, zero_smul, zero_smul, sub_self]
      have hcross2 : (inner ℝ (crossR3 hp.1 d_F') (t_st.2.2 - t_st.2.1)) • hp.1 =
          (inner ℝ hp.1 hp.1) • crossR3 d_F' (t_st.2.2 - t_st.2.1) := by
        have h0' : crossR3 hp.1 (0 : R3) = 0 := by
          simpa using hCross_smul_right 0 hp.1 hp.1
        have hb := hCross_baccab hp.1 hp.1 (crossR3 d_F' (t_st.2.2 - t_st.2.1))
        rw [hcross1, h0', hInner_cross_cyclic] at hb
        exact eq_of_sub_eq_zero hb.symm
      have hprod_eq :
          (inner ℝ hp.1 (t_st.2.1 - t_st.1)) *
            inner ℝ (crossR3 hp.1 d_F') (t_st.2.2 - t_st.2.1) =
          (inner ℝ hp.1 hp.1) *
            inner ℝ (t_st.2.1 - t_st.1) (crossR3 d_F' (t_st.2.2 - t_st.2.1)) := by
        have hin := congrArg (fun v : R3 => inner ℝ (t_st.2.1 - t_st.1) v) hcross2
        simp only [inner_smul_right] at hin
        rw [← real_inner_comm (t_st.2.1 - t_st.1) hp.1] at hin
        linarith
      have hrhs_pos : 0 < (inner ℝ hp.1 hp.1) *
          inner ℝ (t_st.2.1 - t_st.1) (crossR3 d_F' (t_st.2.2 - t_st.2.1)) :=
        mul_pos hsq_n hdet_pos
      nlinarith

    intro d hd
    constructor
    · intro hnot
      rcases List.mem_flatMap.mp hd with ⟨t, htSF, hd_t⟩
      rcases List.mem_flatMap.mp htSF with ⟨s, hs_filt, ht_star⟩
      rcases List.mem_filter.mp hs_filt with ⟨hs_mem, hs_dec⟩
      have hs1 : s.1 = t₁ := of_decide_eq_true hs_dec
      obtain ⟨w_H, d_H, hAff, hStar⟩ := hStars_star s hs_mem
      have hk3 : 3 ≤ s.2.2.2.length := hStar.1
      have hk_pos : 0 < s.2.2.2.length := by omega
      rcases List.mem_map.mp ht_star with ⟨j, _, ht_eq⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_t
      rcases hd_t with hd_eq | hd_eq | hd_eq
      · 
        exfalso
        let jp : ℕ := (j.val + s.2.2.2.length - 1) % s.2.2.2.length
        have hjp_lt : jp < s.2.2.2.length := Nat.mod_lt _ hk_pos
        have hjp_next : (jp + 1) % s.2.2.2.length = j.val := by
          dsimp only [jp]
          rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
          · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega : s.2.2.2.length - 1 < s.2.2.2.length),
              Nat.sub_add_cancel (by omega : 1 ≤ s.2.2.2.length), Nat.mod_self]
          · have heq_sub : j.val + s.2.2.2.length - 1 = (j.val - 1) + s.2.2.2.length := by omega
            rw [heq_sub, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by have := j.isLt; omega : j.val - 1 < s.2.2.2.length),
              Nat.sub_add_cancel (by omega : 1 ≤ j.val), Nat.mod_eq_of_lt j.isLt]
        let j_prev : Fin s.2.2.2.length := ⟨jp, hjp_lt⟩
        let t_prev : AnnTri3 :=
          (s.2.2.1, s.2.2.2[j_prev.val]'j_prev.isLt,
           s.2.2.2[(j_prev.val + 1) % s.2.2.2.length]'(Nat.mod_lt _ hk_pos))
        have ht_prev_star : t_prev ∈ pullbackStarTris s.2.2.1 s.2.2.2 :=
          List.mem_map.mpr ⟨j_prev, List.mem_finRange j_prev, rfl⟩
        have ht_prev_SF : t_prev ∈ S_F :=
          List.mem_flatMap.mpr ⟨s, hs_filt, ht_prev_star⟩
        have hrev_eq : (d.2, d.1) = (t_prev.2.2, t_prev.1) := by
          rw [hd_eq, ← ht_eq]
          dsimp only [t_prev, j_prev]
          ext <;> simp [hjp_next]
        exact hnot (hrev_eq ▸ List.mem_flatMap.mpr ⟨t_prev, ht_prev_SF, by simp⟩)
      · 
        let q_a := s.2.2.2[j.val]'j.isLt
        let q_b := s.2.2.2[(j.val + 1) % s.2.2.2.length]'(Nat.mod_lt _ hk_pos)
        have hd_qab : d = (q_a, q_b) := by
          rw [hd_eq, ← ht_eq]
        let m : R3 := (1 / 2 : ℝ) • q_a + (1 / 2 : ℝ) • q_b
        have hqa_PH : q_a ∈ {y : R3 | y ∈ polyCellSet s.2.1 ∧ inner ℝ w_H y = c_slit - d_H} :=
          (hStar.2.2.2.2.1 q_a (List.getElem_mem _)).1
        have hqb_PH : q_b ∈ {y : R3 | y ∈ polyCellSet s.2.1 ∧ inner ℝ w_H y = c_slit - d_H} :=
          (hStar.2.2.2.2.1 q_b (List.getElem_mem _)).1
        have hm_cell : m ∈ polyCellSet s.2.1 :=
          hConv_poly s.2.1 hqa_PH.1 hqb_PH.1 (by norm_num) (by norm_num) (by norm_num)
        have hm_in_wH : inner ℝ w_H m = c_slit - d_H := by
          dsimp only [m]
          rw [inner_add_right, inner_smul_right, inner_smul_right, hqa_PH.2, hqb_PH.2]
          ring
        have hm_PH : m ∈ {y : R3 | y ∈ polyCellSet s.2.1 ∧ inner ℝ w_H y = c_slit - d_H} :=
          ⟨hm_cell, hm_in_wH⟩
        have hm_psi : Ψ_K m = c_slit := by linarith [hAff m hm_cell]
        by_cases hm_int : m ∈ interior (polyCellSet (tetCell T))
        · 
          exfalso
          obtain ⟨p, hp_mem, hp_cross, hp_iff⟩ := hStar.2.2.2.2.2.2.2.1 j
          have hp_ne : p.1 ≠ 0 := by
            intro hp0
            apply hp_cross
            have h0 : crossR3 (0 : R3) w_H = 0 := by
              simpa using hCross_smul_left 0 p.1 w_H
            rw [hp0, h0]
          have hnorm_p : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
          have hsq_p : 0 < inner ℝ p.1 p.1 := real_inner_self_pos.mpr hp_ne
          have hm_seg : m ∈ segment ℝ q_a q_b :=
            ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
          have hm_p : inner ℝ p.1 m = p.2 := (hp_iff m hm_PH).mpr hm_seg
          obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp isOpen_interior m hm_int
          let C : ℝ := ε / (2 * ‖p.1‖)
          have hC_pos : 0 < C := div_pos hε_pos (by linarith)
          let x_seq : ℕ → R3 := fun n => m + (C / ((n : ℝ) + 1)) • p.1
          have hx_in_T : ∀ n : ℕ, x_seq n ∈ polyCellSet (tetCell T) := by
            intro n
            have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hδ_pos : 0 < C / ((n : ℝ) + 1) := div_pos hC_pos hn_pos
            have hδ_le : C / ((n : ℝ) + 1) ≤ C :=
              div_le_self (le_of_lt hC_pos) (by linarith [Nat.cast_nonneg (α := ℝ) n])
            have hball : x_seq n ∈ Metric.ball m ε := by
              rw [Metric.mem_ball, dist_eq_norm]
              dsimp only [x_seq]
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
              calc (C / ((n : ℝ) + 1)) * ‖p.1‖
                  ≤ C * ‖p.1‖ := mul_le_mul_of_nonneg_right hδ_le (le_of_lt hnorm_p)
                _ = ε / 2 := by dsimp only [C]; field_simp
                _ < ε := by linarith
            exact interior_subset (hε_ball hball)
          have hx_not_H : ∀ n : ℕ, x_seq n ∉ polyCellSet s.2.1 := by
            intro n hxH
            have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hδ_pos : 0 < C / ((n : ℝ) + 1) := div_pos hC_pos hn_pos
            have hle := hxH p hp_mem
            dsimp only [x_seq] at hle
            rw [inner_add_right, inner_smul_right, hm_p] at hle
            have hgt : 0 < (C / ((n : ℝ) + 1)) * inner ℝ p.1 p.1 := mul_pos hδ_pos hsq_p
            linarith
          have hex_idx : ∀ n : ℕ, ∃ idx : Fin (cellsOfTet₁ t₁).length,
              x_seq n ∈ polyCellSet ((cellsOfTet₁ t₁)[idx.val]'idx.isLt) := by
            intro n
            have hxT := hx_in_T n
            rw [hPart.2.2] at hxT
            rcases hxT with ⟨H_n, hHn_mem, hx_Hn⟩
            rcases List.mem_iff_getElem.mp hHn_mem with ⟨k, hk, hk_eq⟩
            exact ⟨⟨k, hk⟩, hk_eq ▸ hx_Hn⟩
          let idxFn : ℕ → Fin (cellsOfTet₁ t₁).length := fun n => Classical.choose (hex_idx n)
          have hidxFn_spec : ∀ n : ℕ,
              x_seq n ∈ polyCellSet ((cellsOfTet₁ t₁)[(idxFn n).val]'(idxFn n).isLt) :=
            fun n => Classical.choose_spec (hex_idx n)
          obtain ⟨idx', hInf_coe⟩ := Finite.exists_infinite_fiber idxFn
          have hInf : (idxFn ⁻¹' {idx'}).Infinite := Set.infinite_coe_iff.mp hInf_coe
          let H' : PolyCell3 := (cellsOfTet₁ t₁)[idx'.val]'idx'.isLt
          have hH'_mem : H' ∈ cellsOfTet₁ t₁ := List.getElem_mem _
          obtain ⟨n₀, hn₀⟩ := hInf.nonempty
          have hx0_H' : x_seq n₀ ∈ polyCellSet H' := by
            have h := hidxFn_spec n₀
            rw [Set.mem_preimage, Set.mem_singleton_iff] at hn₀
            simpa only [hn₀] using h
          have hH'_ne : s.2.1 ≠ H' := by
            intro heq
            exact hx_not_H n₀ (heq ▸ hx0_H')
          have hm_H' : m ∈ polyCellSet H' := by
            intro p' hp'
            by_contra hgt
            have hη_pos : 0 < inner ℝ p'.1 m - p'.2 := by linarith
            let M_bound : ℝ := (C * |inner ℝ p'.1 p.1|) / (inner ℝ p'.1 m - p'.2)
            obtain ⟨N, hN_gt⟩ := exists_nat_gt M_bound
            obtain ⟨n, hn_mem, hN_lt_n⟩ := hInf.exists_gt N
            have hx_H' : x_seq n ∈ polyCellSet H' := by
              have h := hidxFn_spec n
              rw [Set.mem_preimage, Set.mem_singleton_iff] at hn_mem
              simpa only [hn_mem] using h
            have hle_p' : inner ℝ p'.1 (x_seq n) ≤ p'.2 := hx_H' p' hp'
            dsimp only [x_seq] at hle_p'
            rw [inner_add_right, inner_smul_right] at hle_p'
            have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hδ_pos : 0 < C / ((n : ℝ) + 1) := div_pos hC_pos hn1_pos
            have h1 : inner ℝ p'.1 m - p'.2 ≤
                (C / ((n : ℝ) + 1)) * (-inner ℝ p'.1 p.1) := by linarith
            have h2 : (C / ((n : ℝ) + 1)) * (-inner ℝ p'.1 p.1) ≤
                (C / ((n : ℝ) + 1)) * |inner ℝ p'.1 p.1| :=
              mul_le_mul_of_nonneg_left (neg_le_abs _) (le_of_lt hδ_pos)
            have h3 : ((n : ℝ) + 1) * (inner ℝ p'.1 m - p'.2) ≤
                C * |inner ℝ p'.1 p.1| := by
              have hmul := mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt hn1_pos)
              have hrw : ((n : ℝ) + 1) * ((C / ((n : ℝ) + 1)) * |inner ℝ p'.1 p.1|) =
                  C * |inner ℝ p'.1 p.1| := by field_simp
              linarith
            have hN_lt_n1 : M_bound < (n : ℝ) + 1 := by
              have hcast : (N : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hN_lt_n
              linarith
            have h4 : C * |inner ℝ p'.1 p.1| <
                ((n : ℝ) + 1) * (inner ℝ p'.1 m - p'.2) := by
              have hmul := mul_lt_mul_of_pos_right hN_lt_n1 hη_pos
              have hrw : M_bound * (inner ℝ p'.1 m - p'.2) = C * |inner ℝ p'.1 p.1| := by
                dsimp only [M_bound]
                field_simp
              linarith
            linarith
          have hmap_H' : (t₁, H') ∈ stars.map (fun s => (s.1, s.2.1)) :=
            (hStars_iff t₁ H').mpr ⟨ht₁_mem, ht₁_J, hH'_mem, ⟨m, hm_H', hm_psi⟩⟩
          rcases List.mem_map.mp hmap_H' with ⟨s', hs'_mem, hs'_pair⟩
          have hs'1 : s'.1 = t₁ := (Prod.mk.inj hs'_pair).1
          have hs'2 : s'.2.1 = H' := (Prod.mk.inj hs'_pair).2
          obtain ⟨w_H', d_H', hAff', hStar'⟩ := hStars_star s' hs'_mem
          have hm_s' : m ∈ polyCellSet s'.2.1 := hs'2 ▸ hm_H'
          have hm_PH' : m ∈ {y : R3 | y ∈ polyCellSet s'.2.1 ∧ inner ℝ w_H' y = c_slit - d_H'} :=
            ⟨hm_s', by linarith [hAff' m hm_s']⟩
          rw [hStar'.2.2.2.2.2.1] at hm_PH'
          rcases hm_PH' with ⟨t', ht'_star, hm_t'⟩
          have hs'_filt : s' ∈ stars.filter (fun s => decide (s.1 = t₁)) :=
            List.mem_filter.mpr ⟨hs'_mem, decide_eq_true hs'1⟩
          have ht'_SF : t' ∈ S_F := List.mem_flatMap.mpr ⟨s', hs'_filt, ht'_star⟩
          have hm_t : m ∈ annTriSet t := by
            rw [← ht_eq]
            exact (convex_convexHull ℝ _)
              (subset_convexHull ℝ ({s.2.2.1, q_a, q_b} : Set R3) (by simp))
              (subset_convexHull ℝ ({s.2.2.1, q_a, q_b} : Set R3) (by simp))
              (by norm_num) (by norm_num) (by norm_num)
          have hm_inter : m ∈ convexHull ℝ
              (({t.1, t.2.1, t.2.2} : Set R3) ∩ {t'.1, t'.2.1, t'.2.2}) := by
            rw [← hSraw_inter t (hSF_tri_KF t htSF).1 t' (hSF_tri_KF t' ht'_SF).1]
            exact ⟨hm_t, hm_t'⟩
          have hnc_t : ¬ Collinear ℝ ({q_a, q_b, s.2.2.1} : Set R3) := by
            have hnc0 := hSraw_noncol t (hSF_tri_KF t htSF).1
            rw [← ht_eq] at hnc0
            have hp_set : ({q_a, q_b, s.2.2.1} : Set R3) = {s.2.2.1, q_a, q_b} := by
              ext z; simp; tauto
            exact hp_set ▸ hnc0
          have hm_inter' : m ∈ convexHull ℝ
              (({q_a, q_b, s.2.2.1} : Set R3) ∩ {t'.1, t'.2.1, t'.2.2}) := by
            have hp_set : ({q_a, q_b, s.2.2.1} : Set R3) = {t.1, t.2.1, t.2.2} := by
              rw [← ht_eq]; ext z; simp; tauto
            rwa [hp_set]
          obtain ⟨hqab_ne, hqa_in, hqb_in⟩ :=
            hHelperB hnc_t Set.inter_subset_left hm_inter'
          have hqa_t' := hqa_in.2
          have hqb_t' := hqb_in.2
          have ht'1_eq : t'.1 = s'.2.2.1 := by
            rcases List.mem_map.mp ht'_star with ⟨_, _, hmk⟩
            exact (congrArg Prod.fst hmk).symm
          have hb'_not_H : s'.2.2.1 ∉ polyCellSet s.2.1 :=
            hCentroid_isol s hs_mem hs1 s' hs'_mem hs'1 (hs'2.symm ▸ hH'_ne)
          have hqa_ne_b' : q_a ≠ t'.1 := by
            rw [ht'1_eq]; intro heq; exact hb'_not_H (heq ▸ hqa_PH.1)
          have hqb_ne_b' : q_b ≠ t'.1 := by
            rw [ht'1_eq]; intro heq; exact hb'_not_H (heq ▸ hqb_PH.1)
          have ht_ne_t' : t ≠ t' := by
            intro heq
            have h1 : s.2.2.1 = t'.1 := by rw [← heq, ← ht_eq]
            rw [ht'1_eq] at h1
            exact hb'_not_H (h1 ▸ interior_subset hStar.2.2.1)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hqa_t' hqb_t'
          have hqa_23 : q_a = t'.2.1 ∨ q_a = t'.2.2 := by tauto
          have hqb_23 : q_b = t'.2.1 ∨ q_b = t'.2.2 := by tauto
          rcases hqa_23 with hqa1 | hqa2 <;> rcases hqb_23 with hqb1 | hqb2
          · exact hqab_ne (hqa1.trans hqb1.symm)
          · 
            have hp_nd := (List.nodup_flatMap.mp hDir_nodup).2
            rcases List.mem_iff_getElem.mp htSF with ⟨i_t, hi_t, hi_t_eq⟩
            rcases List.mem_iff_getElem.mp ht'_SF with ⟨i_t', hi_t', hi_t'_eq⟩
            have hij_ne : i_t ≠ i_t' := by
              rintro rfl
              exact ht_ne_t' (hi_t_eq.symm.trans hi_t'_eq)
            have he1 : (q_a, q_b) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] := by
              rw [← ht_eq]; simp [q_a, q_b]
            have he2 : (q_a, q_b) ∈ [(t'.1, t'.2.1), (t'.2.1, t'.2.2), (t'.2.2, t'.1)] := by
              rw [← hqa1, ← hqb2]; simp
            rcases Nat.lt_or_gt_of_ne hij_ne with hlt | hgt
            · exact (List.pairwise_iff_getElem.mp hp_nd i_t i_t' hi_t hi_t' hlt)
                (hi_t_eq.symm ▸ he1) (hi_t'_eq.symm ▸ he2)
            · exact (List.pairwise_iff_getElem.mp hp_nd i_t' i_t hi_t' hi_t hgt)
                (hi_t'_eq.symm ▸ he2) (hi_t_eq.symm ▸ he1)
          · 
            have hrev : (d.2, d.1) = (t'.2.1, t'.2.2) := by
              rw [hd_qab, ← hqb1, ← hqa2]
            exact hnot (hrev ▸ List.mem_flatMap.mpr ⟨t', ht'_SF, by simp⟩)
          · exact hqab_ne (hqa2.trans hqb2.symm)
        · 
          have hH_mem : s.2.1 ∈ cellsOfTet₁ t₁ :=
            ((hStars_iff t₁ s.2.1).mp (List.mem_map.mpr ⟨s, hs_mem, Prod.ext hs1 rfl⟩)).2.2.1
          have hH_sub_T : polyCellSet s.2.1 ⊆ polyCellSet (tetCell T) := by
            intro y hy; rw [hPart.2.2]; exact ⟨s.2.1, hH_mem, hy⟩
          have hqa_car : q_a ∈ K₁.geomMap '' simplexCarrier K₁.n F := by
            rw [← hPolyEq]; exact hH_sub_T hqa_PH.1
          have hqb_car : q_b ∈ K₁.geomMap '' simplexCarrier K₁.n F := by
            rw [← hPolyEq]; exact hH_sub_T hqb_PH.1
          rcases hqa_car with ⟨w_a, hwa_F, hwa_eq⟩
          rcases hqb_car with ⟨w_b, hwb_F, hwb_eq⟩
          let w_m : Fin K₁.n → ℝ := (1 / 2 : ℝ) • w_a + (1 / 2 : ℝ) • w_b
          have hwm_F : w_m ∈ simplexCarrier K₁.n F := by
            refine ⟨fun i => add_nonneg (mul_nonneg (by norm_num) (hwa_F.1 i))
              (mul_nonneg (by norm_num) (hwb_F.1 i)), ?_, ?_⟩
            · simp only [w_m, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Finset.sum_add_distrib, ← Finset.mul_sum, hwa_F.2.1, hwb_F.2.1]
              norm_num
            · intro i hi
              simp [w_m, hwa_F.2.2 i hi, hwb_F.2.2 i hi]
          have hwm_eq : K₁.geomMap w_m = m := by
            dsimp only [w_m, m]
            rw [hGeom_combo, hwa_eq, hwb_eq]
          have hnot_all_pos : ¬ ∀ u ∈ F, 0 < w_m u := by
            intro hall
            exact hm_int (hwm_eq ▸ (hIntIff w_m hwm_F).mpr hall)
          push_neg at hnot_all_pos
          rcases hnot_all_pos with ⟨u_opp, hu_opp, hwm_le0⟩
          have hwa_nonneg : 0 ≤ w_a u_opp := hwa_F.1 u_opp
          have hwb_nonneg : 0 ≤ w_b u_opp := hwb_F.1 u_opp
          have hwm_val : w_m u_opp = (1 / 2 : ℝ) * w_a u_opp + (1 / 2 : ℝ) * w_b u_opp := rfl
          have hwa_zero : w_a u_opp = 0 := by linarith
          have hwb_zero : w_b u_opp = 0 := by linarith
          let F' := F \ {u_opp}
          have hwa_F' : w_a ∈ simplexCarrier K₁.n F' := by
            refine ⟨hwa_F.1, hwa_F.2.1, fun i hi => ?_⟩
            by_cases hiu : i = u_opp
            · exact hiu ▸ hwa_zero
            · exact hwa_F.2.2 i (fun hiF => hi (Finset.mem_sdiff.mpr ⟨hiF,
                fun hmem => hiu (Finset.mem_singleton.mp hmem)⟩))
          have hwb_F' : w_b ∈ simplexCarrier K₁.n F' := by
            refine ⟨hwb_F.1, hwb_F.2.1, fun i hi => ?_⟩
            by_cases hiu : i = u_opp
            · exact hiu ▸ hwb_zero
            · exact hwb_F.2.2 i (fun hiF => hi (Finset.mem_sdiff.mpr ⟨hiF,
                fun hmem => hiu (Finset.mem_singleton.mp hmem)⟩))
          have hqa_F' : q_a ∈ K₁.geomMap '' simplexCarrier K₁.n F' := ⟨w_a, hwa_F', hwa_eq⟩
          have hqb_F' : q_b ∈ K₁.geomMap '' simplexCarrier K₁.n F' := ⟨w_b, hwb_F', hwb_eq⟩
          have hF'_card3 : F'.card = 3 := by
            have hcs := Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu_opp)
            dsimp only [F']
            rw [hcs, show F.card = 4 from hF_card4, Finset.card_singleton]
          have hF'_ne : F' ≠ ∅ :=
            Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
          have hF'_simp : F' ∈ combManSimps K₁ :=
            Finset.mem_biUnion.mpr ⟨t₁, List.mem_toFinset.mpr ht₁_mem,
              Finset.mem_erase.mpr ⟨hF'_ne, Finset.mem_powerset.mpr Finset.sdiff_subset⟩⟩
          have hqa_SF : q_a ∈ sd2AnnVertFinset S_F := by
            simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
              List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
            exact ⟨t, htSF, Or.inr (Or.inl (by rw [← ht_eq]))⟩
          have hqa_raw : q_a ∈ sd2AnnVertFinset S_raw := by
            rw [hVert_eq] at hqa_SF
            exact (Finset.mem_filter.mp hqa_SF).1
          have hmin_qa_J : minSimpV q_a ∈ J_sgn := (hMinV_spec q_a hqa_raw).2.1
          have hmin_qa_sub : minSimpV q_a ⊆ F' :=
            ((hMinV_spec q_a hqa_raw).2.2 F' hF'_simp).mp hqa_F'
          obtain ⟨hminA, hminB, _⟩ := hJ_ext (minSimpV q_a) hmin_qa_J
          have hF'A : (F' ∩ V_S₁).Nonempty :=
            hminA.mono (Finset.inter_subset_inter_right hmin_qa_sub)
          have hF'B : (F' \ V_S₁).Nonempty :=
            hminB.mono (Finset.sdiff_subset_sdiff hmin_qa_sub Finset.Subset.rfl)
          have hF'J : F' ∈ J_sgn := hJ_down F ht₁_J F' Finset.sdiff_subset hF'A hF'B
          let e : Finset R3 := {q_a, q_b}
          have hd_raw : d ∈ annDirEdges S_raw := by
            rcases List.mem_flatMap.mp hd with ⟨t_d, ht_d, hd_td⟩
            exact List.mem_flatMap.mpr ⟨t_d, (hSF_tri_KF t_d ht_d).1, hd_td⟩
          have he_raw : e ∈ annUndirEdges S_raw := by
            simp only [annUndirEdges, Finset.mem_image, List.mem_toFinset]
            exact ⟨d, hd_raw, by ext z; simp [hd_qab, e]⟩
          have he_car : (e : Set R3) ⊆ K₁.geomMap '' simplexCarrier K₁.n F' := by
            intro z hz
            simp only [e, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hqa_F'
            · exact hqb_F'
          have he_sub : minSimpE e ⊆ F' := ((hMinE_spec e he_raw).2.2 F' hF'_simp).mp he_car
          refine ⟨u_opp, hu_opp, hF'J, e, Finset.mem_filter.mpr ⟨he_raw, he_sub⟩, ?_⟩
          rw [hd_qab]
          ext z
          simp [e]
      · 
        exfalso
        let j_next : Fin s.2.2.2.length :=
          ⟨(j.val + 1) % s.2.2.2.length, Nat.mod_lt _ hk_pos⟩
        let t_next : AnnTri3 :=
          (s.2.2.1, s.2.2.2[j_next.val]'j_next.isLt,
           s.2.2.2[(j_next.val + 1) % s.2.2.2.length]'(Nat.mod_lt _ hk_pos))
        have ht_next_star : t_next ∈ pullbackStarTris s.2.2.1 s.2.2.2 :=
          List.mem_map.mpr ⟨j_next, List.mem_finRange j_next, rfl⟩
        have ht_next_SF : t_next ∈ S_F :=
          List.mem_flatMap.mpr ⟨s, hs_filt, ht_next_star⟩
        have hrev_eq : (d.2, d.1) = (t_next.1, t_next.2.1) := by
          rw [hd_eq, ← ht_eq]
        exact hnot (hrev_eq ▸ List.mem_flatMap.mpr ⟨t_next, ht_next_SF, by simp⟩)
    · 
      rintro ⟨u_opp, hu_opp, hF'J, e, he_filt, he_set⟩ hrev_mem
      rcases Finset.mem_filter.mp he_filt with ⟨he_raw, he_sub⟩
      have he_car : (e : Set R3) ⊆ K₁.geomMap '' simplexCarrier K₁.n (F \ {u_opp}) :=
        ((hMinE_spec e he_raw).2.2 (F \ {u_opp}) (hJ_sub hF'J)).mpr he_sub
      have hd1_F' : d.1 ∈ K₁.geomMap '' simplexCarrier K₁.n (F \ {u_opp}) :=
        he_car (by rw [he_set]; simp)
      have hd2_F' : d.2 ∈ K₁.geomMap '' simplexCarrier K₁.n (F \ {u_opp}) :=
        he_car (by rw [he_set]; simp)
      
      rcases List.mem_flatMap.mp hd with ⟨t, htSF, hd_t⟩
      rcases List.mem_flatMap.mp htSF with ⟨s, hs_filt, ht_star⟩
      rcases List.mem_filter.mp hs_filt with ⟨hs_mem, hs_dec⟩
      have hs1 : s.1 = t₁ := of_decide_eq_true hs_dec
      have ht1_eq : t.1 = s.2.2.1 := by
        rcases List.mem_map.mp ht_star with ⟨_, _, hmk⟩
        exact (congrArg Prod.fst hmk).symm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_t
      have hd_rim : d = (t.2.1, t.2.2) := by
        rcases hd_t with h1 | h2 | h3
        · exfalso
          apply hSpoke_no_rhs s hs_mem hs1 u_opp hu_opp e he_filt
          rw [he_set, ← ht1_eq, h1]; simp
        · exact h2
        · exfalso
          apply hSpoke_no_rhs s hs_mem hs1 u_opp hu_opp e he_filt
          rw [he_set, ← ht1_eq, h3]; simp
      
      rcases List.mem_flatMap.mp hrev_mem with ⟨t', ht'SF, hrev_t'⟩
      rcases List.mem_flatMap.mp ht'SF with ⟨s', hs'_filt, ht'_star⟩
      rcases List.mem_filter.mp hs'_filt with ⟨hs'_mem, hs'_dec⟩
      have hs'1 : s'.1 = t₁ := of_decide_eq_true hs'_dec
      have ht'1_eq : t'.1 = s'.2.2.1 := by
        rcases List.mem_map.mp ht'_star with ⟨_, _, hmk⟩
        exact (congrArg Prod.fst hmk).symm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrev_t'
      have hrev_rim : (d.2, d.1) = (t'.2.1, t'.2.2) := by
        rcases hrev_t' with h1 | h2 | h3
        · exfalso
          apply hSpoke_no_rhs s' hs'_mem hs'1 u_opp hu_opp e he_filt
          have hd2_eq : d.2 = t'.1 := (Prod.mk.inj h1).1
          rw [he_set, ← ht'1_eq, ← hd2_eq]; simp
        · exact h2
        · exfalso
          apply hSpoke_no_rhs s' hs'_mem hs'1 u_opp hu_opp e he_filt
          have hd1_eq : d.1 = t'.1 := (Prod.mk.inj h3).2
          rw [he_set, ← ht'1_eq, ← hd1_eq]; simp
      have hpos1 := hOutward_law u_opp hu_opp hF'J s hs_mem hs1 t ht_star
        (by rwa [← (Prod.mk.inj hd_rim).1]) (by rwa [← (Prod.mk.inj hd_rim).2])
      have hpos2 := hOutward_law u_opp hu_opp hF'J s' hs'_mem hs'1 t' ht'_star
        (by rwa [← (Prod.mk.inj hrev_rim).1]) (by rwa [← (Prod.mk.inj hrev_rim).2])
      rw [← (Prod.mk.inj hd_rim).1, ← (Prod.mk.inj hd_rim).2] at hpos1
      rw [← (Prod.mk.inj hrev_rim).1, ← (Prod.mk.inj hrev_rim).2] at hpos2
      have hneg_sub : d.1 - d.2 = -(d.2 - d.1) := by abel
      rw [hneg_sub, inner_neg_right] at hpos2
      linarith

  
  let d_F : R3 := sd2JoinDir K₁ V_S₁ F
  obtain ⟨hFA_ne, hFB_ne, _⟩ := hJ_ext F ht₁_J
  let q₀_F := K₁.geomMap (simpBarycenter K₁.n (F ∩ V_S₁))
  let q₁_F := K₁.geomMap (simpBarycenter K₁.n (F \ V_S₁))
  have hq₀F_mem : q₀_F ∈ K₁.geomMap '' simplexCarrier K₁.n (F ∩ V_S₁) :=
    ⟨_, hBaryMem hFA_ne, rfl⟩
  have hq₁F_mem : q₁_F ∈ K₁.geomMap '' simplexCarrier K₁.n (F \ V_S₁) :=
    ⟨_, hBaryMem hFB_ne, rfl⟩

  have hdF_ne : d_F ≠ 0 := by
    intro hd0
    have hq_eq : q₁_F = q₀_F := sub_eq_zero.mp hd0
    have h0 := hΨ0 q₀_F hq₀F_mem
    have h1 := hΨ1 q₁_F hq₁F_mem
    rw [hq_eq, h0] at h1
    norm_num at h1

  have hRay_inj : ∀ y₁ ∈ K_F, ∀ y₂ ∈ K_F, ∀ s : ℝ, y₂ - y₁ = s • d_F → s = 0 := by
    intro y₁ hy₁ y₂ hy₂ s hs_eq
    rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · exfalso
      have hs_pos' : 0 < -s := neg_pos.mpr hs_neg
      have hswap : y₁ - y₂ = (-s) • (q₁_F - q₀_F) := by
        change y₁ - y₂ = (-s) • d_F
        have h1 : y₁ - y₂ = -(y₂ - y₁) := by abel
        rw [h1, hs_eq, neg_smul]
      have hlt := hRayMono q₀_F hq₀F_mem q₁_F hq₁F_mem y₂ hy₂.1 y₁ hy₁.1 (-s) hs_pos'
        hswap (by rw [hy₂.2]; exact hc1)
      rw [hy₁.2, hy₂.2] at hlt
      exact lt_irrefl _ hlt
    · rfl
    · exfalso
      have hlt := hRayMono q₀_F hq₀F_mem q₁_F hq₁F_mem y₁ hy₁.1 y₂ hy₂.1 s hs_pos
        hs_eq (by rw [hy₁.2]; exact hc1)
      rw [hy₁.2, hy₂.2] at hlt
      exact lt_irrefl _ hlt

  have hDet3_pos : ∀ t ∈ S_F, 0 < det3Vec (t.2.1 - t.1) d_F (t.2.2 - t.1) := by
    intro t htSF
    rcases List.mem_flatMap.mp htSF with ⟨s, hs_filt, ht_star⟩
    rcases List.mem_filter.mp hs_filt with ⟨hs_mem, hs_dec⟩
    have hs1 : s.1 = t₁ := of_decide_eq_true hs_dec
    obtain ⟨w_H, d_H, hAff, hStar⟩ := hStars_star s hs_mem
    have hH_mem : s.2.1 ∈ cellsOfTet₁ t₁ :=
      ((hStars_iff t₁ s.2.1).mp (List.mem_map.mpr ⟨s, hs_mem, Prod.ext hs1 rfl⟩)).2.2.1
    have ht1_eq : t.1 = s.2.2.1 := by
      rcases List.mem_map.mp ht_star with ⟨_, _, hmk⟩
      exact (congrArg Prod.fst hmk).symm
    have hb_cell : s.2.2.1 ∈ polyCellSet s.2.1 := interior_subset hStar.2.2.1
    have hb_psi : Ψ_K s.2.2.1 < 1 := by
      have hb_eq : Ψ_K s.2.2.1 = c_slit := by linarith [hAff s.2.2.1 hb_cell, hStar.2.2.2.1]
      linarith
    have hgrad : (3 / 10 : ℝ) ≤ inner ℝ w_H d_F :=
      hGradPos s.2.1 hH_mem ⟨s.2.2.1, hb_cell, hb_psi⟩ w_H d_H hAff q₀_F hq₀F_mem q₁_F hq₁F_mem
    have hw_pos : c_slit - d_H < inner ℝ w_H (t.1 + d_F) := by
      rw [ht1_eq, inner_add_right, hStar.2.2.2.1]
      linarith
    have h12 := hStar.2.2.2.2.2.2.2.2.2.2.2.1 t ht_star (t.1 + d_F) hw_pos
    simpa only [one_mul, add_sub_cancel_left] using h12

  let e₁_raw : R3 :=
    if d_F 0 ≠ 0 ∨ d_F 1 ≠ 0 then
      BraidClosure.mkR3 (-d_F 1) (d_F 0) 0
    else
      BraidClosure.mkR3 0 (-d_F 2) (d_F 1)
  have he₁_raw_ne : e₁_raw ≠ 0 := by
    dsimp only [e₁_raw]
    by_cases hxy : d_F 0 ≠ 0 ∨ d_F 1 ≠ 0
    · rw [if_pos hxy]
      intro heq
      have h0 : (BraidClosure.mkR3 (-d_F 1) (d_F 0) 0) 0 = 0 := by rw [heq]; simp
      have h1 : (BraidClosure.mkR3 (-d_F 1) (d_F 0) 0) 1 = 0 := by rw [heq]; simp
      simp only [BraidClosure.mkR3, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
        WithLp.ofLp_toLp] at h0 h1
      rcases hxy with hne0 | hne1
      · exact hne0 h1
      · exact hne1 (neg_eq_zero.mp h0)
    · rw [if_neg hxy]
      push_neg at hxy
      have hd2_ne : d_F 2 ≠ 0 := by
        intro hd2
        apply hdF_ne
        ext i
        fin_cases i
        · simp; change d_F 0 = 0; exact hxy.1
        · simp; change d_F 1 = 0; exact hxy.2
        · simp; change d_F 2 = 0; exact hd2
      intro heq
      have h1 : (BraidClosure.mkR3 0 (-d_F 2) (d_F 1)) 1 = 0 := by rw [heq]; simp
      simp only [BraidClosure.mkR3, Fin.val_one, one_ne_zero, ↓reduceIte,
        WithLp.ofLp_toLp] at h1
      exact hd2_ne (neg_eq_zero.mp h1)

  have he₁_raw_orth : inner ℝ e₁_raw d_F = 0 := by
    dsimp only [e₁_raw]
    by_cases hxy : d_F 0 ≠ 0 ∨ d_F 1 ≠ 0
    · rw [if_pos hxy]
      simp [BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three]
      ring
    · rw [if_neg hxy]
      push_neg at hxy
      have hd0 : d_F.ofLp 0 = 0 := hxy.1
      have hd1 : d_F.ofLp 1 = 0 := hxy.2
      simp [BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three, hd0, hd1]

  have hnorm_e1raw : 0 < ‖e₁_raw‖ := norm_pos_iff.mpr he₁_raw_ne
  have hnorm_dF : 0 < ‖d_F‖ := norm_pos_iff.mpr hdF_ne
  let e₁ : R3 := ‖e₁_raw‖⁻¹ • e₁_raw
  let e₃ : R3 := ‖d_F‖⁻¹ • d_F
  let e₂ : R3 := crossR3 e₁ e₃

  have he11 : inner ℝ e₁ e₁ = 1 := by
    dsimp only [e₁]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [ne_of_gt hnorm_e1raw]

  have he33 : inner ℝ e₃ e₃ = 1 := by
    dsimp only [e₃]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [ne_of_gt hnorm_dF]

  have he13 : inner ℝ e₁ e₃ = 0 := by
    dsimp only [e₁, e₃]
    rw [real_inner_smul_left, real_inner_smul_right, he₁_raw_orth, mul_zero, mul_zero]

  have he31 : inner ℝ e₃ e₁ = 0 := by rw [real_inner_comm, he13]

  have he12 : inner ℝ e₁ e₂ = 0 := by
    dsimp only [e₂]
    rw [hInner_cross_cyclic, hCross_self, inner_zero_left]

  have he21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he12]

  have he32 : inner ℝ e₃ e₂ = 0 := by
    dsimp only [e₂]
    rw [hCross_anticomm e₁ e₃, inner_neg_right, hInner_cross_cyclic, hCross_self,
      inner_zero_left, neg_zero]

  have he23 : inner ℝ e₂ e₃ = 0 := by rw [real_inner_comm, he32]

  have hcross_e3_e1 : crossR3 e₃ e₁ = -e₂ := hCross_anticomm e₃ e₁

  have hcross_e3_e2 : crossR3 e₃ e₂ = e₁ := by
    dsimp only [e₂]
    rw [hCross_baccab, he33, he31, one_smul, zero_smul, sub_zero]

  have hcross_e2_e1 : crossR3 e₂ e₁ = e₃ := by
    rw [hCross_anticomm e₂ e₁]
    dsimp only [e₂]
    rw [hCross_baccab, he13, he11, zero_smul, one_smul, zero_sub, neg_neg]

  have he22 : inner ℝ e₂ e₂ = 1 := by
    calc inner ℝ e₂ e₂ = inner ℝ e₂ (crossR3 e₁ e₃) := rfl
      _ = inner ℝ (crossR3 e₂ e₁) e₃ := hInner_cross_cyclic e₂ e₁ e₃
      _ = inner ℝ e₃ e₃ := by rw [hcross_e2_e1]
      _ = 1 := he33

  have hON_props : ∀ (f₁ f₂ f₃ : R3),
      inner ℝ f₁ f₁ = 1 → inner ℝ f₂ f₂ = 1 → inner ℝ f₃ f₃ = 1 →
      inner ℝ f₁ f₂ = 0 → inner ℝ f₂ f₁ = 0 →
      inner ℝ f₁ f₃ = 0 → inner ℝ f₃ f₁ = 0 →
      inner ℝ f₂ f₃ = 0 → inner ℝ f₃ f₂ = 0 →
      crossR3 f₃ f₁ = -f₂ → crossR3 f₃ f₂ = f₁ →
      (∀ u : R3, u = (inner ℝ f₁ u) • f₁ + (inner ℝ f₂ u) • f₂ + (inner ℝ f₃ u) • f₃) ∧
      (∀ u v : R3, inner ℝ u (crossR3 f₃ v) =
        (inner ℝ f₁ u) * (inner ℝ f₂ v) - (inner ℝ f₂ u) * (inner ℝ f₁ v)) := by
    intro f₁ f₂ f₃ hf11 hf22 hf33 hf12 hf21 hf13 hf31 hf23 hf32 hcf31 hcf32
    have hComp : ∀ u : R3,
        u = (inner ℝ f₁ u) • f₁ + (inner ℝ f₂ u) • f₂ + (inner ℝ f₃ u) • f₃ := by
      intro u
      let r : R3 := u - ((inner ℝ f₁ u) • f₁ + (inner ℝ f₂ u) • f₂ + (inner ℝ f₃ u) • f₃)
      have hr1 : inner ℝ f₁ r = 0 := by
        dsimp only [r]
        rw [inner_sub_right, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right, hf11, hf12, hf13]
        ring
      have hr2 : inner ℝ f₂ r = 0 := by
        dsimp only [r]
        rw [inner_sub_right, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right, hf21, hf22, hf23]
        ring
      have hr3 : inner ℝ f₃ r = 0 := by
        dsimp only [r]
        rw [inner_sub_right, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right, hf31, hf32, hf33]
        ring
      have hc1 : crossR3 f₃ (crossR3 f₁ r) = 0 := by
        rw [hCross_baccab, hr3, hf31, zero_smul, zero_smul, sub_self]
      have hin_c1 : inner ℝ f₃ (crossR3 f₁ r) = 0 := by
        rw [hInner_cross_cyclic, hcf31, inner_neg_left, hr2, neg_zero]
      have hc2 : crossR3 f₁ r = 0 := by
        have hb := hCross_baccab f₃ f₃ (crossR3 f₁ r)
        have h0 : crossR3 f₃ (0 : R3) = 0 := by simpa using hCross_smul_right 0 f₃ f₃
        rw [hc1, h0, hin_c1, hf33, zero_smul, one_smul, zero_sub] at hb
        exact neg_eq_zero.mp hb.symm
      have hr_zero : r = 0 := by
        have hb := hCross_baccab f₁ f₁ r
        have h0 : crossR3 f₁ (0 : R3) = 0 := by simpa using hCross_smul_right 0 f₁ f₁
        rw [hc2, h0, hr1, hf11, zero_smul, one_smul, zero_sub] at hb
        exact neg_eq_zero.mp hb.symm
      exact sub_eq_zero.mp hr_zero
    refine ⟨hComp, ?_⟩
    intro u v
    have hcross_v : crossR3 f₃ v = (inner ℝ f₂ v) • f₁ - (inner ℝ f₁ v) • f₂ := by
      conv_lhs => rw [hComp v]
      rw [hCross_add_right, hCross_add_right,
        hCross_smul_right, hCross_smul_right, hCross_smul_right,
        hcf31, hcf32, hCross_self, smul_zero, add_zero, smul_neg]
      abel
    rw [hcross_v, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_comm f₁ u, real_inner_comm f₂ u]
    ring

  obtain ⟨hComplete, hON_det⟩ :=
    hON_props e₁ e₂ e₃ he11 he22 he33 he12 he21 he13 he31 he23 he32 hcross_e3_e1 hcross_e3_e2

  let π_2D : R3 →ₗ[ℝ] ℝ × ℝ := {
    toFun := fun y => (inner ℝ e₁ y, inner ℝ e₂ y)
    map_add' := fun x y => by ext <;> simp [inner_add_right]
    map_smul' := fun r x => by ext <;> simp [inner_smul_right]
  }

  have hInj_π : Set.InjOn π_2D K_F := by
    intro y₁ hy₁ y₂ hy₂ hπ_eq
    have h1 : inner ℝ e₁ (y₂ - y₁) = 0 := by
      rw [inner_sub_right]
      exact sub_eq_zero.mpr (Prod.mk.inj hπ_eq).1.symm
    have h2 : inner ℝ e₂ (y₂ - y₁) = 0 := by
      rw [inner_sub_right]
      exact sub_eq_zero.mpr (Prod.mk.inj hπ_eq).2.symm
    have hdiff : y₂ - y₁ = (inner ℝ e₃ (y₂ - y₁) * ‖d_F‖⁻¹) • d_F := by
      have hc := hComplete (y₂ - y₁)
      rw [h1, h2, zero_smul, zero_smul, zero_add, zero_add] at hc
      dsimp only [e₃] at hc
      rw [smul_smul] at hc
      exact hc
    have hs0 : inner ℝ e₃ (y₂ - y₁) * ‖d_F‖⁻¹ = 0 := hRay_inj y₁ hy₁ y₂ hy₂ _ hdiff
    rw [hs0, zero_smul] at hdiff
    exact (sub_eq_zero.mp hdiff).symm

  have hDet_id : ∀ u v : R3, det3Vec u d_F v = ‖d_F‖ * det2D (π_2D u) (π_2D v) := by
    intro u v
    have hdF_scale : d_F = ‖d_F‖ • e₃ := by
      dsimp only [e₃]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnorm_dF), one_smul]
    calc det3Vec u d_F v
        = inner ℝ u (crossR3 d_F v) := hDet3_eq u d_F v
      _ = inner ℝ u (crossR3 (‖d_F‖ • e₃) v) := congrArg (fun w => inner ℝ u (crossR3 w v)) hdF_scale
      _ = ‖d_F‖ * inner ℝ u (crossR3 e₃ v) := by rw [hCross_smul_left, inner_smul_right]
      _ = ‖d_F‖ * ((inner ℝ e₁ u) * (inner ℝ e₂ v) - (inner ℝ e₂ u) * (inner ℝ e₁ v)) := by
          rw [hON_det u v]
      _ = ‖d_F‖ * det2D (π_2D u) (π_2D v) := rfl

  let tris₂ := S_F.map (fun t => (π_2D t.1, π_2D t.2.1, π_2D t.2.2))
  let dirE := tris₂.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])

  have hSF_verts_KF : ∀ t ∈ S_F, t.1 ∈ K_F ∧ t.2.1 ∈ K_F ∧ t.2.2 ∈ K_F := by
    intro t ht
    exact ⟨(hSF_tri_KF t ht).2 (subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp)),
           (hSF_tri_KF t ht).2 (subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp)),
           (hSF_tri_KF t ht).2 (subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp))⟩

  have hDirSF_KF : ∀ d ∈ annDirEdges S_F, d.1 ∈ K_F ∧ d.2 ∈ K_F := by
    intro d hd
    rcases List.mem_flatMap.mp hd with ⟨t, htSF, hd_t⟩
    obtain ⟨h1, h2, h3⟩ := hSF_verts_KF t htSF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_t
    rcases hd_t with rfl | rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h3⟩
    · exact ⟨h3, h1⟩

  have htris₂_ne : tris₂ ≠ [] := by
    intro hnil
    cases h : S_F with
    | nil => exact hSF_ne h
    | cons hd tl =>
        have hne_cons : tris₂ ≠ [] := by simp [tris₂, h]
        exact hne_cons hnil

  have htris₂_nodup : tris₂.Nodup :=
    hSF_nodup.map_on (fun t₁' ht₁' t₂' ht₂' heq => by
      obtain ⟨h1a, h1b, h1c⟩ := hSF_verts_KF t₁' ht₁'
      obtain ⟨h2a, h2b, h2c⟩ := hSF_verts_KF t₂' ht₂'
      have e1 : t₁'.1 = t₂'.1 := hInj_π h1a h2a (Prod.mk.inj heq).1
      have e2 : t₁'.2.1 = t₂'.2.1 := hInj_π h1b h2b (Prod.mk.inj (Prod.mk.inj heq).2).1
      have e3 : t₁'.2.2 = t₂'.2.2 := hInj_π h1c h2c (Prod.mk.inj (Prod.mk.inj heq).2).2
      exact Prod.ext e1 (Prod.ext e2 e3))

  have hDirE_map : dirE = (annDirEdges S_F).map (fun d => (π_2D d.1, π_2D d.2)) := by
    dsimp only [dirE, tris₂, annDirEdges]
    rw [List.flatMap_map, List.map_flatMap]
    congr 1

  have hdirE_nodup : dirE.Nodup := by
    rw [hDirE_map]
    exact hDir_nodup.map_on (fun d₁ hd₁ d₂ hd₂ heq => by
      obtain ⟨h1a, h1b⟩ := hDirSF_KF d₁ hd₁
      obtain ⟨h2a, h2b⟩ := hDirSF_KF d₂ hd₂
      exact Prod.ext (hInj_π h1a h2a (Prod.mk.inj heq).1)
        (hInj_π h1b h2b (Prod.mk.inj heq).2))

  have htris₂_det : ∀ t' ∈ tris₂, 0 < det2D (t'.2.1 - t'.1) (t'.2.2 - t'.1) := by
    intro t' ht'
    rcases List.mem_map.mp ht' with ⟨t, htSF, rfl⟩
    have hpos3 := hDet3_pos t htSF
    rw [hDet_id, map_sub, map_sub] at hpos3
    nlinarith

  have htris₂_hull : ∀ t₁' ∈ tris₂, ∀ t₂' ∈ tris₂,
      triHull2D t₁' ∩ triHull2D t₂' =
        convexHull ℝ (({t₁'.1, t₁'.2.1, t₁'.2.2} : Set (ℝ × ℝ)) ∩
                      {t₂'.1, t₂'.2.1, t₂'.2.2}) := by
    intro t₁' ht₁' t₂' ht₂'
    rcases List.mem_map.mp ht₁' with ⟨a, haSF, rfl⟩
    rcases List.mem_map.mp ht₂' with ⟨b, hbSF, rfl⟩
    let A : Set R3 := {a.1, a.2.1, a.2.2}
    let B : Set R3 := {b.1, b.2.1, b.2.2}
    have hA_hull : convexHull ℝ A ⊆ K_F := (hSF_tri_KF a haSF).2
    have hB_hull : convexHull ℝ B ⊆ K_F := (hSF_tri_KF b hbSF).2
    have hA0 : A ⊆ K_F := Set.Subset.trans (subset_convexHull ℝ A) hA_hull
    have hB0 : B ⊆ K_F := Set.Subset.trans (subset_convexHull ℝ B) hB_hull
    have hAB : convexHull ℝ A ∩ convexHull ℝ B = convexHull ℝ (A ∩ B) :=
      hSraw_inter a (hSF_tri_KF a haSF).1 b (hSF_tri_KF b hbSF).1
    have himgA : π_2D '' A = {π_2D a.1, π_2D a.2.1, π_2D a.2.2} := by
      simp [A, Set.image_insert_eq, Set.image_singleton]
    have himgB : π_2D '' B = {π_2D b.1, π_2D b.2.1, π_2D b.2.2} := by
      simp [B, Set.image_insert_eq, Set.image_singleton]
    dsimp only [triHull2D]
    rw [← himgA, ← himgB, ← π_2D.image_convexHull A, ← π_2D.image_convexHull B,
      ← hInj_π.image_inter hA_hull hB_hull, hAB,
      π_2D.image_convexHull (A ∩ B), hInj_π.image_inter hA0 hB0]

  have hCardV_eq : (sd2PlanarVerts tris₂).card =
      ((sd2AnnVertFinset S_raw).filter (fun v => minSimpV v ⊆ F)).card := by
    rw [← hVert_eq]
    symm
    refine Finset.card_bij (fun v _ => π_2D v) ?_ ?_ ?_
    · intro v hv
      simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
        List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with ⟨t, htSF, rfl | rfl | rfl⟩ <;> {
        simp only [sd2PlanarVerts, Finset.mem_biUnion, List.mem_toFinset,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨(π_2D t.1, π_2D t.2.1, π_2D t.2.2),
          List.mem_map.mpr ⟨t, htSF, rfl⟩, by simp⟩
      }
    · intro v₁ hv₁ v₂ hv₂ heq
      exact hInj_π (hVerts_KF v₁ hv₁) (hVerts_KF v₂ hv₂) heq
    · intro w hw
      simp only [sd2PlanarVerts, Finset.mem_biUnion, List.mem_toFinset,
        Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with ⟨t', ht'₂, hw_t'⟩
      rcases List.mem_map.mp ht'₂ with ⟨t, htSF, rfl⟩
      rcases hw_t' with rfl | rfl | rfl
      · refine ⟨t.1, ?_, rfl⟩
        simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
          List.mem_flatMap]
        exact ⟨t, htSF, by simp⟩
      · refine ⟨t.2.1, ?_, rfl⟩
        simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
          List.mem_flatMap]
        exact ⟨t, htSF, by simp⟩
      · refine ⟨t.2.2, ?_, rfl⟩
        simp only [sd2AnnVertFinset, annSurfVerts, List.mem_toFinset, List.mem_dedup,
          List.mem_flatMap]
        exact ⟨t, htSF, by simp⟩

  have hCardE_eq : (sd2PlanarUndirEdges tris₂).card =
      ((annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F)).card := by
    rw [← hEdge_eq]
    have hMem_e_KF : ∀ e ∈ annUndirEdges S_F, ∀ x ∈ e, x ∈ K_F := by
      intro e he x hx
      simp only [annUndirEdges, Finset.mem_image, List.mem_toFinset] at he
      rcases he with ⟨d, hdSF, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (hDirSF_KF d hdSF).1
      · exact (hDirSF_KF d hdSF).2
    symm
    refine Finset.card_bij (fun e _ => e.image π_2D) ?_ ?_ ?_
    · intro e he
      simp only [annUndirEdges, Finset.mem_image, List.mem_toFinset] at he
      rcases he with ⟨d, hdSF, hd_eq⟩
      simp only [sd2PlanarUndirEdges, Finset.mem_image, List.mem_toFinset]
      refine ⟨(π_2D d.1, π_2D d.2), ?_, ?_⟩
      · change (π_2D d.1, π_2D d.2) ∈ dirE
        rw [hDirE_map]
        exact List.mem_map.mpr ⟨d, hdSF, rfl⟩
      · ext z
        simp only [← hd_eq, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨d.1, Or.inl rfl, rfl⟩
          · exact ⟨d.2, Or.inr rfl, rfl⟩
        · rintro ⟨x, rfl | rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
    · intro e₁ he₁ e₂ he₂ himg_eq
      ext x
      constructor
      · intro hx1
        have hπ_mem : π_2D x ∈ e₂.image π_2D := by
          rw [← himg_eq]
          exact Finset.mem_image_of_mem π_2D hx1
        rcases Finset.mem_image.mp hπ_mem with ⟨y, hy2, hyx⟩
        have hy_eq : y = x := hInj_π (hMem_e_KF e₂ he₂ y hy2) (hMem_e_KF e₁ he₁ x hx1) hyx
        exact hy_eq ▸ hy2
      · intro hx2
        have hπ_mem : π_2D x ∈ e₁.image π_2D := by
          rw [himg_eq]
          exact Finset.mem_image_of_mem π_2D hx2
        rcases Finset.mem_image.mp hπ_mem with ⟨y, hy1, hyx⟩
        have hy_eq : y = x := hInj_π (hMem_e_KF e₁ he₁ y hy1) (hMem_e_KF e₂ he₂ x hx2) hyx
        exact hy_eq ▸ hy1
    · intro e' he'
      simp only [sd2PlanarUndirEdges, Finset.mem_image, List.mem_toFinset] at he'
      rcases he' with ⟨d', hd'_dirE, hd'_eq⟩
      change d' ∈ dirE at hd'_dirE
      rw [hDirE_map] at hd'_dirE
      rcases List.mem_map.mp hd'_dirE with ⟨d, hdSF, rfl⟩
      let e : Finset R3 := {d.1, d.2}
      have he_SF : e ∈ annUndirEdges S_F := by
        simp only [annUndirEdges, Finset.mem_image, List.mem_toFinset]
        exact ⟨d, hdSF, by ext z; simp [e]⟩
      refine ⟨e, he_SF, ?_⟩
      rw [← hd'_eq]
      ext z
      simp only [e, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨d.1, Or.inl rfl, rfl⟩
        · exact ⟨d.2, Or.inr rfl, rfl⟩

  have hCardT_eq : tris₂.length =
      ((sd2AnnTriFinset S_raw).filter (fun t => minSimpT t ⊆ F)).card := by
    dsimp only [tris₂]
    rw [List.length_map, hLen_eq]

  have hBdry_bwd : ∀ u_opp ∈ F, F \ {u_opp} ∈ J_sgn →
      ∀ e ∈ (annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F \ {u_opp}),
        ∃ d ∈ annDirEdges S_F, (d.2, d.1) ∉ annDirEdges S_F ∧ (e : Set R3) = {d.1, d.2} := by
    intro u_opp hu_opp hF'J e he_filt
    rcases Finset.mem_filter.mp he_filt with ⟨he_raw, he_subF'⟩
    have he_filtF : e ∈ (annUndirEdges S_raw).filter (fun e => minSimpE e ⊆ F) :=
      Finset.mem_filter.mpr ⟨he_raw, Finset.Subset.trans he_subF' Finset.sdiff_subset⟩
    rw [← hEdge_eq] at he_filtF
    simp only [annUndirEdges, Finset.mem_image, List.mem_toFinset] at he_filtF
    rcases he_filtF with ⟨d, hdSF, hd_eq⟩
    have he_set : (e : Set R3) = {d.1, d.2} := by
      ext z
      simp [← hd_eq]
    have hd_not : (d.2, d.1) ∉ annDirEdges S_F :=
      (hPillar2 d hdSF).mpr ⟨u_opp, hu_opp, hF'J, e, he_filt, he_set⟩
    exact ⟨d, hdSF, hd_not, he_set⟩

  exact ⟨π_2D, hSF_ne, hSF_nodup, hDir_nodup, hInj_π, hVerts_KF,
    ⟨htris₂_ne, htris₂_nodup, hdirE_nodup, htris₂_det, htris₂_hull,
     hCardV_eq, hCardE_eq, hCardT_eq⟩,
    hPillar2, hBdry_bwd⟩

