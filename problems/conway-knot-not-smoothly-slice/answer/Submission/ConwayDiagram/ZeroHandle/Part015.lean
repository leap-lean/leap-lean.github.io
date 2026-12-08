import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part21
import Submission.ConwayDiagram.SharedPL.Part22
import Submission.ConwayDiagram.ZeroHandle.Part014

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_outer_collar_pa_pullback_and_sign : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (V : ZHLoopMan3 N_base) (F : R3 → (Fin V.n → ℝ)) (r_loc : ℝ),
      IsValidZHLoopMan3 M_carr M_bdry V →
      IsLocallyInjZHBicollar V F r_loc →
      (∀ x₀ ∈ closedCube3 1, |x₀ 2| < 1 → ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ r_loc →
        ∃ η_open : ℝ, 0 < η_open ∧ ∀ w ∈ V.carrier, ‖w - F x₀‖ < η_open →
          ∃ x₁ ∈ closedCube3 1, ‖x₁ - x₀‖ < r₁ ∧ F x₁ = w) →
      ∀ (C₁ C₂ : List (ℝ × ℝ)) (d_sep : ℝ),
        IsSimplePoly2D C₁ → C₁.Nodup →
        IsSimplePoly2D C₂ → C₂.Nodup →
        jordanDisk2D C₁ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
        jordanDisk2D C₂ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
        IsCompact (jordanDisk2D C₁) →
        IsCompact (jordanDisk2D C₂) →
        IsOpen (jordanInt2D C₁) →
        IsOpen (jordanInt2D C₂) →
        (jordanInt2D C₁).Nonempty →
        (jordanInt2D C₂).Nonempty →
        (∀ p ∈ polyEdgeSet2D C₁, ∃ q ∈ polyEdgeSet2D C₂, F (mkCubePt p 0) = F (mkCubePt q 0)) →
        (∀ q ∈ polyEdgeSet2D C₂, ∃ p ∈ polyEdgeSet2D C₁, F (mkCubePt p 0) = F (mkCubePt q 0)) →
        Set.InjOn (fun p => F (mkCubePt p 0)) (jordanDisk2D C₁) →
        Set.InjOn (fun q => F (mkCubePt q 0)) (polyEdgeSet2D C₂) →
        (jordanDisk2D C₁ ⊆ jordanInt2D C₂ ∨ Disjoint (jordanDisk2D C₁) (jordanDisk2D C₂)) →
        (∀ q ∈ closedSquare2 1 \ polyEdgeSet2D C₂, ∀ p₁ ∈ jordanDisk2D C₁,
          F (mkCubePt q 0) = F (mkCubePt p₁ 0) → q = p₁) →
        0 < d_sep →
        (∀ q₂ ∈ jordanDisk2D C₂, |q₂.1| ≤ 1 - 2 * d_sep ∧ |q₂.2| ≤ 1 - 2 * d_sep) →
        (∀ q ∈ closedSquare2 1 \ jordanDisk2D C₂,
          (∃ q₂ ∈ jordanDisk2D C₂, ‖mkCubePt q 0 - mkCubePt q₂ 0‖ < 2 * d_sep) →
          q ∉ diskSingSet F) →
        ∃ (U₁_out U₁_in : Set (ℝ × ℝ)) (r_U1 η_out η_in ε₀ σ_side : ℝ)
          (C₂_rim : List (ℝ × ℝ)) (cells_col2 : List PolyCell3) (Φ₂₁ : R3 → R3),
          0 < r_U1 ∧
          0 < η_in ∧ η_in ≤ η_out ∧ η_out < 1 ∧
          0 < ε₀ ∧ ε₀ ≤ η_in / 4 ∧
          (σ_side = 1 ∨ σ_side = -1) ∧
          U₁_in ⊆ U₁_out ∧
          U₁_out ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
          (∀ p₀ ∈ jordanDisk2D C₁, ∀ p : ℝ × ℝ,
            ‖mkCubePt p 0 - mkCubePt p₀ 0‖ ≤ r_U1 → p ∈ U₁_in) ∧
          Set.InjOn F {x : R3 | (x 0, x 1) ∈ U₁_out ∧ |x 2| ≤ η_out} ∧
          IsSimplePoly2D C₂_rim ∧
          IsCompact (jordanDisk2D C₂_rim) ∧
          IsOpen (jordanInt2D C₂_rim) ∧
          jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim ∧
          (∀ q ∈ jordanDisk2D C₂_rim, ∃ q₂ ∈ jordanDisk2D C₂,
            ‖mkCubePt q 0 - mkCubePt q₂ 0‖ < d_sep) ∧
          (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
           let W_col2 : Set R3 := {x : R3 | (x 0, x 1) ∈ B_col2 ∧ |x 2| ≤ ε₀}
           IsCompact B_col2 ∧
           IsPolyCellPartition W_col2 cells_col2 ∧
           IsPiecewiseAffineMapOn W_col2 Φ₂₁ ∧
           Set.InjOn Φ₂₁ W_col2 ∧
           Set.MapsTo Φ₂₁ W_col2 {x : R3 | (x 0, x 1) ∈ U₁_out ∧ |x 2| ≤ η_out} ∧
           (∀ y ∈ W_col2, F (Φ₂₁ y) = F y) ∧
           Φ₂₁ '' {mkCubePt q 0 | q ∈ polyEdgeSet2D C₂} = {mkCubePt p 0 | p ∈ polyEdgeSet2D C₁} ∧
           (∀ q ∈ B_col2 \ polyEdgeSet2D C₂, 0 < σ_side * (Φ₂₁ (mkCubePt q 0)) 2) ∧
           (∀ q ∈ closedSquare2 1 \ jordanDisk2D C₂_rim, q ∉ U₁_out →
             F (mkCubePt q 0) ∉ F '' {x : R3 | (x 0, x 1) ∈ U₁_in ∧ |x 2| ≤ η_in})) :=
by
  have h_s4 : ∀ (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (ε₀ : ℝ),
      0 < ε₀ →
      (∀ T ∈ tris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
      (∀ i j : Fin tris.length, i ≠ j →
        Disjoint (triInt2D (tris[i.val]'i.isLt)) (triInt2D (tris[j.val]'j.isLt))) →
      ∃ cells : List PolyCell3,
        IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ (⋃ T ∈ tris, triHull2D T) ∧ |x 2| ≤ ε₀} cells := by
    intro tris ε₀ hε₀ hDet hDisjInt
    have hMk0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := by
      intro p z; simp [mkCubePt, BraidClosure.mkR3]
    have hMk1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := by
      intro p z; simp [mkCubePt, BraidClosure.mkR3]
    have hMk2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := by
      intro p z; simp [mkCubePt, BraidClosure.mkR3]
    have hInnerMk : ∀ (n : ℝ × ℝ) (z : ℝ) (x : R3),
        inner ℝ (mkCubePt n z) x = n.1 * x 0 + n.2 * x 1 + z * x 2 := by
      intro n z x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change x 0 * (mkCubePt n z) 0 + x 1 * (mkCubePt n z) 1 + x 2 * (mkCubePt n z) 2 =
        n.1 * x 0 + n.2 * x 1 + z * x 2
      rw [hMk0, hMk1, hMk2]
      ring
    have hNormMk0_sq : ∀ n : ℝ × ℝ, ‖mkCubePt n 0‖ ^ 2 = n.1 ^ 2 + n.2 ^ 2 := by
      intro n
      have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (mkCubePt n 0)
      rw [Fin.sum_univ_three] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      change ‖mkCubePt n 0‖ ^ 2 = ((mkCubePt n 0) 0) ^ 2 + ((mkCubePt n 0) 1) ^ 2 + ((mkCubePt n 0) 2) ^ 2 at h
      rw [hMk0, hMk1, hMk2] at h
      linarith
    have hContCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hSingleTri : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        (polyCellSet (ocTriPrismCell3 ε₀ T) = {x : R3 | (x 0, x 1) ∈ triHull2D T ∧ |x 2| ≤ ε₀}) ∧
        (interior (polyCellSet (ocTriPrismCell3 ε₀ T))).Nonempty ∧
        (∀ x ∈ interior (polyCellSet (ocTriPrismCell3 ε₀ T)), (x 0, x 1) ∈ triInt2D T) := by
      rintro ⟨A, B, C⟩ hD
      dsimp only at hD
      set D : ℝ := det2D (B - A) (C - A) with hD_def
      have hD_ne : D ≠ 0 := ne_of_gt hD
      let nAB : ℝ × ℝ := ((B - A).2, -(B - A).1)
      let nBC : ℝ × ℝ := ((C - B).2, -(C - B).1)
      let nCA : ℝ × ℝ := ((A - C).2, -(A - C).1)
      let lamA : ℝ × ℝ → ℝ := fun p => -dot2D nBC (p - B) / D
      let lamB : ℝ × ℝ → ℝ := fun p => -dot2D nCA (p - C) / D
      let lamC : ℝ × ℝ → ℝ := fun p => -dot2D nAB (p - A) / D
      have hSum1 : ∀ p : ℝ × ℝ, lamA p + lamB p + lamC p = 1 := by
        intro p
        dsimp only [lamA, lamB, lamC]
        field_simp [hD_ne]
        rw [hD_def]
        simp only [nBC, nCA, nAB, dot2D, det2D, Prod.fst_sub, Prod.snd_sub,
          Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
        ring
      have hComb : ∀ p : ℝ × ℝ, lamA p • A + lamB p • B + lamC p • C = p := by
        intro p
        ext
        · dsimp only [lamA, lamB, lamC, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          field_simp [hD_ne]
          rw [hD_def]
          dsimp only [nBC, nCA, nAB, dot2D, det2D, Prod.fst_sub, Prod.snd_sub]
          ring
        · dsimp only [lamA, lamB, lamC, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          field_simp [hD_ne]
          rw [hD_def]
          dsimp only [nBC, nCA, nAB, dot2D, det2D, Prod.fst_sub, Prod.snd_sub]
          ring
      have hUniq : ∀ (wA wB wC : ℝ), wA + wB + wC = 1 →
          let p := wA • A + wB • B + wC • C
          lamA p = wA ∧ lamB p = wB ∧ lamC p = wC := by
        intro wA wB wC hw p
        have hwC : wC = 1 - wA - wB := by linarith
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [lamA, p]
          field_simp [hD_ne]
          rw [hD_def, hwC]
          dsimp only [nBC, dot2D, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        · dsimp only [lamB, p]
          field_simp [hD_ne]
          rw [hD_def, hwC]
          dsimp only [nCA, dot2D, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        · dsimp only [lamC, p]
          field_simp [hD_ne]
          rw [hD_def, hwC]
          dsimp only [nAB, dot2D, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
      have hAffLam : ∀ (a b : ℝ) (x y : ℝ × ℝ), a + b = 1 →
          lamA (a • x + b • y) = a * lamA x + b * lamA y ∧
          lamB (a • x + b • y) = a * lamB x + b * lamB y ∧
          lamC (a • x + b • y) = a * lamC x + b * lamC y := by
        intro a b x y hab
        have hb : b = 1 - a := by linarith
        refine ⟨?_, ?_, ?_⟩ <;>
        · dsimp only [lamA, lamB, lamC]
          field_simp [hD_ne]
          rw [hb]
          dsimp only [nBC, nCA, nAB, dot2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
      have hHullIff : ∀ p : ℝ × ℝ,
          p ∈ triHull2D (A, B, C) ↔ 0 ≤ lamA p ∧ 0 ≤ lamB p ∧ 0 ≤ lamC p := by
        intro p
        constructor
        · intro hp
          let S : Set (ℝ × ℝ) := {q | 0 ≤ lamA q ∧ 0 ≤ lamB q ∧ 0 ≤ lamC q}
          have hConvS : Convex ℝ S := by
            intro x hx y hy a b ha hb hab
            obtain ⟨hA, hB, hC⟩ := hAffLam a b x y hab
            exact ⟨by rw [hA]; exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
                   by rw [hB]; exact add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),
                   by rw [hC]; exact add_nonneg (mul_nonneg ha hx.2.2) (mul_nonneg hb hy.2.2)⟩
          have hSubS : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
            intro q hq
            rcases hq with rfl | rfl | rfl
            · have h1 := hUniq 1 0 0 (by norm_num)
              simp only [one_smul, zero_smul, add_zero] at h1
              exact ⟨by linarith [h1.1], by linarith [h1.2.1], by linarith [h1.2.2]⟩
            · have h1 := hUniq 0 1 0 (by norm_num)
              simp only [one_smul, zero_smul, zero_add, add_zero] at h1
              exact ⟨by linarith [h1.1], by linarith [h1.2.1], by linarith [h1.2.2]⟩
            · have h1 := hUniq 0 0 1 (by norm_num)
              simp only [one_smul, zero_smul, zero_add] at h1
              exact ⟨by linarith [h1.1], by linarith [h1.2.1], by linarith [h1.2.2]⟩
          exact convexHull_min hSubS hConvS hp
        · rintro ⟨hA0, hB0, hC0⟩
          have hA_mem : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
          have hB_mem : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
          have hC_mem : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
          have hConvT : Convex ℝ (triHull2D (A, B, C)) := convex_convexHull ℝ _
          rw [← hComb p]
          have hs := hSum1 p
          by_cases hBC : lamB p + lamC p = 0
          · have hB_eq : lamB p = 0 := by linarith
            have hC_eq : lamC p = 0 := by linarith
            have hA_eq : lamA p = 1 := by linarith
            rw [hA_eq, hB_eq, hC_eq]
            simpa using hA_mem
          · have hBC_pos : 0 < lamB p + lamC p := lt_of_le_of_ne (by linarith) (Ne.symm hBC)
            let s := lamB p + lamC p
            have hBC_ne : s ≠ 0 := ne_of_gt hBC_pos
            let q := (lamB p / s) • B + (lamC p / s) • C
            have hq_mem : q ∈ triHull2D (A, B, C) := by
              refine hConvT hB_mem hC_mem (div_nonneg hB0 (le_of_lt hBC_pos))
                (div_nonneg hC0 (le_of_lt hBC_pos)) ?_
              dsimp only [s]; field_simp [hBC_ne]
            have hEq : lamA p • A + lamB p • B + lamC p • C = lamA p • A + s • q := by
              dsimp only [q]
              rw [smul_add, smul_smul, smul_smul]
              have h1 : s * (lamB p / s) = lamB p := mul_div_cancel₀ _ hBC_ne
              have h2 : s * (lamC p / s) = lamC p := mul_div_cancel₀ _ hBC_ne
              rw [h1, h2, add_assoc]
            rw [hEq]
            exact hConvT hA_mem hq_mem hA0 (le_of_lt hBC_pos) (by dsimp only [s]; linarith)
      have hDotLeIff : ∀ p : ℝ × ℝ,
          (dot2D nAB p ≤ dot2D nAB A ↔ 0 ≤ lamC p) ∧
          (dot2D nBC p ≤ dot2D nBC B ↔ 0 ≤ lamA p) ∧
          (dot2D nCA p ≤ dot2D nCA C ↔ 0 ≤ lamB p) := by
        intro p
        have hSub : ∀ (n q : ℝ × ℝ), dot2D n p ≤ dot2D n q ↔ 0 ≤ -dot2D n (p - q) / D := by
          intro n q
          rw [div_nonneg_iff]
          have hlin : dot2D n (p - q) = dot2D n p - dot2D n q := by
            dsimp only [dot2D, Prod.fst_sub, Prod.snd_sub]; ring
          rw [hlin]
          constructor
          · intro h; left; exact ⟨by linarith, le_of_lt hD⟩
          · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
            · linarith
            · linarith
        exact ⟨hSub nAB A, hSub nBC B, hSub nCA C⟩
      have hCellEq : polyCellSet (ocTriPrismCell3 ε₀ (A, B, C)) =
          {x : R3 | (x 0, x 1) ∈ triHull2D (A, B, C) ∧ |x 2| ≤ ε₀} := by
        ext x
        simp only [polyCellSet, ocTriPrismCell3, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Set.mem_setOf_eq]
        rw [hInnerMk, hInnerMk, hInnerMk, hInnerMk, hInnerMk]
        simp only [zero_mul, zero_add, add_zero, one_mul, neg_one_mul]
        change (dot2D nAB (x 0, x 1) ≤ dot2D nAB A ∧
                dot2D nBC (x 0, x 1) ≤ dot2D nBC B ∧
                dot2D nCA (x 0, x 1) ≤ dot2D nCA C ∧
                x 2 ≤ ε₀ ∧ -x 2 ≤ ε₀) ↔
               ((x 0, x 1) ∈ triHull2D (A, B, C) ∧ |x 2| ≤ ε₀)
        obtain ⟨h1, h2, h3⟩ := hDotLeIff (x 0, x 1)
        rw [h1, h2, h3, hHullIff (x 0, x 1), abs_le]
        constructor
        · rintro ⟨hc, ha, hb, hz1, hz2⟩
          exact ⟨⟨ha, hb, hc⟩, ⟨by linarith, hz1⟩⟩
        · rintro ⟨⟨ha, hb, hc⟩, ⟨hz2, hz1⟩⟩
          exact ⟨hc, ha, hb, hz1, by linarith⟩
      refine ⟨hCellEq, ?_, ?_⟩
      · let O_open : Set R3 :=
          {x : R3 | dot2D nAB (x 0, x 1) < dot2D nAB A ∧
                    dot2D nBC (x 0, x 1) < dot2D nBC B ∧
                    dot2D nCA (x 0, x 1) < dot2D nCA C ∧
                    |x 2| < ε₀}
        have hOpenO : IsOpen O_open := by
          have hContDot : ∀ n : ℝ × ℝ, Continuous (fun x : R3 => dot2D n (x 0, x 1)) :=
            fun n => (continuous_const.mul (hContCoord 0)).add (continuous_const.mul (hContCoord 1))
          exact (isOpen_lt (hContDot nAB) continuous_const).inter
            ((isOpen_lt (hContDot nBC) continuous_const).inter
              ((isOpen_lt (hContDot nCA) continuous_const).inter
                (isOpen_lt (hContCoord 2).abs continuous_const)))
        have hSubO : O_open ⊆ polyCellSet (ocTriPrismCell3 ε₀ (A, B, C)) := by
          intro x ⟨h1, h2, h3, h4⟩
          rw [hCellEq]
          obtain ⟨e1, e2, e3⟩ := hDotLeIff (x 0, x 1)
          exact ⟨(hHullIff (x 0, x 1)).mpr
            ⟨e2.mp (le_of_lt h2), e3.mp (le_of_lt h3), e1.mp (le_of_lt h1)⟩, le_of_lt h4⟩
        let c2d : ℝ × ℝ := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let c3d : R3 := mkCubePt c2d 0
        refine ⟨c3d, interior_maximal hSubO hOpenO ?_⟩
        have hc01 : (c3d 0, c3d 1) = c2d := Prod.ext (hMk0 c2d 0) (hMk1 c2d 0)
        have hc2 : c3d 2 = 0 := hMk2 c2d 0
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hc01]
          have h_eq : dot2D nAB c2d - dot2D nAB A = -D / 3 := by
            rw [hD_def]; dsimp only [c2d, nAB, dot2D, det2D, Prod.fst_add, Prod.snd_add,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]; ring
          linarith
        · rw [hc01]
          have h_eq : dot2D nBC c2d - dot2D nBC B = -D / 3 := by
            rw [hD_def]; dsimp only [c2d, nBC, dot2D, det2D, Prod.fst_add, Prod.snd_add,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]; ring
          linarith
        · rw [hc01]
          have h_eq : dot2D nCA c2d - dot2D nCA C = -D / 3 := by
            rw [hD_def]; dsimp only [c2d, nCA, dot2D, det2D, Prod.fst_add, Prod.snd_add,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]; ring
          linarith
        · rw [hc2, abs_zero]; exact hε₀
      · intro x hx
        have hx_mem : x ∈ polyCellSet (ocTriPrismCell3 ε₀ (A, B, C)) := interior_subset hx
        have hx_hull : (x 0, x 1) ∈ triHull2D (A, B, C) := by
          rw [hCellEq] at hx_mem; exact hx_mem.1
        obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
        have hSlack : ∀ (n q : ℝ × ℝ),
            (mkCubePt n 0, dot2D n q) ∈ ocTriPrismCell3 ε₀ (A, B, C) →
            n ≠ (0, 0) →
            dot2D n (x 0, x 1) < dot2D n q := by
          intro n q hmem hn_ne
          let v := mkCubePt n 0
          have hv_sq : ‖v‖ ^ 2 = n.1 ^ 2 + n.2 ^ 2 := hNormMk0_sq n
          have hv_pos : 0 < ‖v‖ := by
            by_contra hle
            have hv0 : ‖v‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg v)
            rw [hv0] at hv_sq
            have hn1 : n.1 = 0 := by nlinarith [sq_nonneg n.1, sq_nonneg n.2]
            have hn2 : n.2 = 0 := by nlinarith [sq_nonneg n.1, sq_nonneg n.2]
            exact hn_ne (Prod.ext hn1 hn2)
          let s : ℝ := r / (2 * ‖v‖)
          have hs_pos : 0 < s := div_pos hr (by linarith)
          let y : R3 := x + s • v
          have hy_ball : y ∈ Metric.ball x r := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : y - x = s • v := add_sub_cancel_left x (s • v)
            rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
            dsimp only [s]
            have hmul : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [ne_of_gt hv_pos]
            linarith
          have hy_cell : inner ℝ v y ≤ dot2D n q := hBall hy_ball (v, dot2D n q) hmem
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hy_cell
          have hpos_term : 0 < s * ‖v‖ ^ 2 := mul_pos hs_pos (pow_pos hv_pos 2)
          have hix : inner ℝ v x = dot2D n (x 0, x 1) := by
            dsimp only [v]
            rw [hInnerMk, zero_mul, add_zero]
            rfl
          linarith
        have hnAB_ne : nAB ≠ (0, 0) := by
          intro h0
          have h1 : (B - A).2 = 0 := congrArg Prod.fst h0
          have h2 : -(B - A).1 = 0 := congrArg Prod.snd h0
          have hD0 : D = 0 := by
            rw [hD_def]
            simp only [det2D, Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢
            have hb1 : B.1 = A.1 := by linarith
            have hb2 : B.2 = A.2 := by linarith
            rw [hb1, hb2]; ring
          linarith
        have hnBC_ne : nBC ≠ (0, 0) := by
          intro h0
          have h1 : (C - B).2 = 0 := congrArg Prod.fst h0
          have h2 : -(C - B).1 = 0 := congrArg Prod.snd h0
          have hD0 : D = 0 := by
            rw [hD_def]
            simp only [det2D, Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢
            have hc1 : C.1 = B.1 := by linarith
            have hc2 : C.2 = B.2 := by linarith
            rw [hc1, hc2]; ring
          linarith
        have hnCA_ne : nCA ≠ (0, 0) := by
          intro h0
          have h1 : (A - C).2 = 0 := congrArg Prod.fst h0
          have h2 : -(A - C).1 = 0 := congrArg Prod.snd h0
          have hD0 : D = 0 := by
            rw [hD_def]
            simp only [det2D, Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢
            have hc1 : C.1 = A.1 := by linarith
            have hc2 : C.2 = A.2 := by linarith
            rw [hc1, hc2]; ring
          linarith
        have hsAB : dot2D nAB (x 0, x 1) < dot2D nAB A :=
          hSlack nAB A (by simp [ocTriPrismCell3, nAB]) hnAB_ne
        have hsBC : dot2D nBC (x 0, x 1) < dot2D nBC B :=
          hSlack nBC B (by simp [ocTriPrismCell3, nBC]) hnBC_ne
        have hsCA : dot2D nCA (x 0, x 1) < dot2D nCA C :=
          hSlack nCA C (by simp [ocTriPrismCell3, nCA]) hnCA_ne
        have hposA : 0 < lamA (x 0, x 1) := by
          dsimp only [lamA]
          refine div_pos ?_ hD
          have hlin : dot2D nBC ((x 0, x 1) - B) = dot2D nBC (x 0, x 1) - dot2D nBC B := by
            dsimp only [dot2D, Prod.fst_sub, Prod.snd_sub]; ring
          linarith
        have hposB : 0 < lamB (x 0, x 1) := by
          dsimp only [lamB]
          refine div_pos ?_ hD
          have hlin : dot2D nCA ((x 0, x 1) - C) = dot2D nCA (x 0, x 1) - dot2D nCA C := by
            dsimp only [dot2D, Prod.fst_sub, Prod.snd_sub]; ring
          linarith
        have hposC : 0 < lamC (x 0, x 1) := by
          dsimp only [lamC]
          refine div_pos ?_ hD
          have hlin : dot2D nAB ((x 0, x 1) - A) = dot2D nAB (x 0, x 1) - dot2D nAB A := by
            dsimp only [dot2D, Prod.fst_sub, Prod.snd_sub]; ring
          linarith
        refine ⟨hx_hull, ?_⟩
        rintro ((⟨a, b, _, _, hab, heq⟩ | ⟨b, c, _, _, hbc, heq⟩) | ⟨c, a, _, _, hca, heq⟩)
        · have h0 := (hUniq a b 0 (by linarith)).2.2
          simp only [zero_smul, add_zero] at h0
          rw [heq] at h0; linarith
        · have h0 := (hUniq 0 b c (by linarith)).1
          simp only [zero_smul, zero_add] at h0
          rw [heq] at h0; linarith
        · have h0 := (hUniq a 0 c (by linarith)).2.1
          simp only [zero_smul, add_zero] at h0
          have heq' : (x 0, x 1) = a • A + c • C := by rw [← heq, add_comm]
          rw [← heq'] at h0; linarith
    refine ⟨tris.map (ocTriPrismCell3 ε₀), ?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨T, hT, rfl⟩
      exact (hSingleTri T (hDet T hT)).2.1
    · intro i j hij
      have hi : i.val < tris.length := by simpa using i.isLt
      have hj : j.val < tris.length := by simpa using j.isLt
      have hij' : (⟨i.val, hi⟩ : Fin tris.length) ≠ ⟨j.val, hj⟩ := by
        intro heq
        have hval : i.val = j.val := congrArg (fun u : Fin tris.length => u.val) heq
        exact hij (Fin.ext hval)
      rw [Set.disjoint_left]
      intro x hxi hxj
      change x ∈ interior (polyCellSet ((tris.map (ocTriPrismCell3 ε₀))[i.val]'i.isLt)) at hxi
      change x ∈ interior (polyCellSet ((tris.map (ocTriPrismCell3 ε₀))[j.val]'j.isLt)) at hxj
      simp only [List.getElem_map] at hxi hxj
      have hx_i := (hSingleTri (tris[i.val]'hi) (hDet _ (List.getElem_mem hi))).2.2 x hxi
      have hx_j := (hSingleTri (tris[j.val]'hj) (hDet _ (List.getElem_mem hj))).2.2 x hxj
      exact Set.disjoint_left.mp (hDisjInt ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij') hx_i hx_j
    · ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨⟨T, hT, hxT⟩, hxz⟩
        refine ⟨ocTriPrismCell3 ε₀ T, ⟨T, hT, rfl⟩, ?_⟩
        rw [(hSingleTri T (hDet T hT)).1]
        exact ⟨hxT, hxz⟩
      · rintro ⟨_, ⟨T, hT, rfl⟩, hx⟩
        rw [(hSingleTri T (hDet T hT)).1] at hx
        exact ⟨⟨T, hT, hx.1⟩, hx.2⟩
  have h_s5 : ∀ {n : ℕ} (W_carr : Set (Fin n → ℝ)) (F : R3 → (Fin n → ℝ)) (r_loc : ℝ)
      (D₁ D₂ I₂ E₂ : Set (ℝ × ℝ)),
      0 < r_loc →
      ContinuousOn F (closedCube3 1) →
      Set.MapsTo F (closedCube3 1) W_carr →
      (∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1, ‖x₁ - x₂‖ < r_loc → F x₁ = F x₂ → x₁ = x₂) →
      (∀ x₀ ∈ closedCube3 1, |x₀ 2| < 1 → ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ r_loc →
        ∃ η_open : ℝ, 0 < η_open ∧ ∀ w ∈ W_carr, ‖w - F x₀‖ < η_open →
          ∃ x₁ ∈ closedCube3 1, ‖x₁ - x₀‖ < r₁ ∧ F x₁ = w) →
      D₁.Nonempty → IsCompact D₁ → D₁ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      D₂.Nonempty → IsCompact D₂ → IsOpen I₂ → I₂ ⊆ D₂ →
      E₂.Nonempty → IsCompact E₂ → E₂ ⊆ D₂ →
      D₂ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      (∀ q ∈ E₂, ∃ p ∈ D₁, F (mkCubePt p 0) = F (mkCubePt q 0)) →
      Set.InjOn (fun p => F (mkCubePt p 0)) D₁ →
      Set.InjOn (fun q => F (mkCubePt q 0)) E₂ →
      (D₁ ⊆ I₂ ∨ Disjoint D₁ D₂) →
      (∀ q ∈ closedSquare2 1 \ E₂, ∀ p₁ ∈ D₁, F (mkCubePt q 0) = F (mkCubePt p₁ 0) → q = p₁) →
      ∃ (r_out η_out r_pull d_12 : ℝ),
        0 < r_out ∧ 0 < η_out ∧ η_out < 1 ∧ 0 < r_pull ∧ 0 < d_12 ∧
        (let U₁_out := ocNhdDisk2D D₁ r_out
         let P₁_out := {x : R3 | (x 0, x 1) ∈ U₁_out ∧ |x 2| ≤ η_out}
         U₁_out ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
         IsCompact P₁_out ∧
         P₁_out ⊆ closedCube3 1 ∧
         Set.InjOn F P₁_out ∧
         (D₁ ⊆ I₂ → U₁_out ⊆ I₂) ∧
         (Disjoint D₁ D₂ → ∀ p ∈ U₁_out, ∀ q₂ ∈ D₂, d_12 ≤ ‖mkCubePt p 0 - mkCubePt q₂ 0‖) ∧
         Set.InjOn F {y : R3 | y ∈ closedCube3 1 ∧ ∃ q ∈ E₂, ‖y - mkCubePt q 0‖ ≤ r_pull} ∧
         (∀ y ∈ closedCube3 1, (∃ q ∈ E₂, ‖y - mkCubePt q 0‖ ≤ r_pull) → F y ∈ F '' P₁_out) ∧
         (∀ J_rim : Set (ℝ × ℝ), IsOpen J_rim → E₂ ⊆ J_rim →
           ∃ (r_U1 η_in : ℝ),
             0 < r_U1 ∧ r_U1 ≤ r_out ∧ 0 < η_in ∧ η_in ≤ η_out ∧
             ∀ q ∈ closedSquare2 1 \ J_rim, q ∉ U₁_out →
               F (mkCubePt q 0) ∉ F '' {x : R3 | (x 0, x 1) ∈ ocNhdDisk2D D₁ r_U1 ∧ |x 2| ≤ η_in})) := by
    classical
    intro n W_carr F r_loc D₁ D₂ I₂ E₂ hr_loc hCont_F hMaps_F hLocInj hSurj
      hNe_D1 hComp_D1 hSub_D1 hNe_D2 hComp_D2 hOpen_I2 hSub_I2
      hNe_E2 hComp_E2 hSub_E2 hSub_D2 hMatch_E2 hInj_D1 hInj_E2 hDichot hUnique
    have hMk0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := by
      intro p z; simp [mkCubePt, BraidClosure.mkR3]
    have hMk1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := by
      intro p z; simp [mkCubePt, BraidClosure.mkR3]
    have hMk2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := by
      intro p z; simp [mkCubePt, BraidClosure.mkR3]
    have hMk_inj0 : ∀ {p q : ℝ × ℝ}, mkCubePt p 0 = mkCubePt q 0 → p = q := by
      intro p q hEq
      have h0 := congrArg (fun x : R3 => x 0) hEq
      have h1 := congrArg (fun x : R3 => x 1) hEq
      rw [hMk0, hMk0] at h0; rw [hMk1, hMk1] at h1
      exact Prod.ext h0 h1
    have hContCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_mk : Continuous (fun z : (ℝ × ℝ) × ℝ => mkCubePt z.1 z.2) := by
      change Continuous ((WithLp.toLp 2) ∘ fun z : (ℝ × ℝ) × ℝ =>
        fun i : Fin 3 => if i.val = 0 then z.1.1 else if i.val = 1 then z.1.2 else z.2)
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_fst.fst
      · exact continuous_fst.snd
      · exact continuous_snd
    have hCont_mk0 : Continuous (fun p : ℝ × ℝ => mkCubePt p 0) :=
      hCont_mk.comp (continuous_id.prodMk continuous_const)
    have hCoordLe : ∀ (v : R3) (i : Fin 3), |v i| ≤ ‖v‖ := by
      intro v i; simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have hNorm_sq : ∀ v : R3, ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
      intro v
      have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) v
      rw [Fin.sum_univ_three] at h
      simpa only [Real.norm_eq_abs, sq_abs] using h
    have hXY_le_norm : ∀ (x : R3) (p : ℝ × ℝ),
        ‖mkCubePt (x 0, x 1) 0 - mkCubePt p 0‖ ≤ ‖x - mkCubePt p 0‖ := by
      intro x p
      have hsq1 := hNorm_sq (mkCubePt (x 0, x 1) 0 - mkCubePt p 0)
      have hsq2 := hNorm_sq (x - mkCubePt p 0)
      have hc0 : (mkCubePt (x 0, x 1) 0 - mkCubePt p 0) 0 = (x - mkCubePt p 0) 0 := by
        simp [PiLp.sub_apply, hMk0]
      have hc1 : (mkCubePt (x 0, x 1) 0 - mkCubePt p 0) 1 = (x - mkCubePt p 0) 1 := by
        simp [PiLp.sub_apply, hMk1]
      have hc2 : (mkCubePt (x 0, x 1) 0 - mkCubePt p 0) 2 = 0 := by
        simp [PiLp.sub_apply, hMk2]
      rw [hc0, hc1, hc2] at hsq1
      nlinarith [sq_nonneg ((x - mkCubePt p 0) 2),
        norm_nonneg (mkCubePt (x 0, x 1) 0 - mkCubePt p 0), norm_nonneg (x - mkCubePt p 0)]
    have hNorm_le_xy_z : ∀ (x : R3) (p : ℝ × ℝ),
        ‖x - mkCubePt p 0‖ ≤ ‖mkCubePt (x 0, x 1) 0 - mkCubePt p 0‖ + |x 2| := by
      intro x p
      have hEq : x - mkCubePt p 0 = (mkCubePt (x 0, x 1) 0 - mkCubePt p 0) + mkCubePt (0, 0) (x 2) := by
        ext i
        fin_cases i <;> simp [PiLp.sub_apply, PiLp.add_apply, hMk0, hMk1, hMk2]
      have hNormZ : ‖mkCubePt (0, 0) (x 2)‖ = |x 2| := by
        have hsq := hNorm_sq (mkCubePt (0, 0) (x 2))
        rw [hMk0, hMk1, hMk2] at hsq
        have hsq' : ‖mkCubePt (0, 0) (x 2)‖ ^ 2 = |x 2| ^ 2 := by rw [sq_abs]; linarith
        nlinarith [norm_nonneg (mkCubePt (0, 0) (x 2)), abs_nonneg (x 2)]
      rw [hEq, ← hNormZ]
      exact norm_add_le _ _
    have hMk_mem_cube : ∀ {p : ℝ × ℝ} {z : ℝ},
        p ∈ closedSquare2 1 → |z| ≤ 1 → mkCubePt p z ∈ closedCube3 1 := by
      intro p z hp hz i
      fin_cases i
      · change |(mkCubePt p z) 0| ≤ 1; rw [hMk0]; exact hp.1
      · change |(mkCubePt p z) 1| ≤ 1; rw [hMk1]; exact hp.2
      · change |(mkCubePt p z) 2| ≤ 1; rw [hMk2]; exact hz
    have hCompEqLocus : ∀ {α β : Type} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]
        {K : Set α} (hK : IsCompact K) {f g : α → β}
        (hf : ContinuousOn f K) (hg : ContinuousOn g K),
        IsCompact {z ∈ K | f z = g z} := by
      intro α β _ _ _ K hK f g hf hg
      have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
      have hf' : Continuous (K.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp hf
      have hg' : Continuous (K.domRestrict g) := continuousOn_iff_continuous_domRestrict.mp hg
      let S_sub : Set ↥K := {u : ↥K | K.domRestrict f u = K.domRestrict g u}
      have hCompSub : IsCompact S_sub := (isClosed_eq hf' hg').isCompact
      have hImgEq : (Subtype.val : ↥K → α) '' S_sub = {z ∈ K | f z = g z} := by
        ext z
        constructor
        · rintro ⟨⟨x, hx⟩, hEq, rfl⟩; exact ⟨hx, hEq⟩
        · rintro ⟨hz, hEq⟩; exact ⟨⟨z, hz⟩, hEq, rfl⟩
      rw [← hImgEq]
      exact hCompSub.image continuous_subtype_val
    have hCompSq : ∀ R : ℝ, IsCompact (closedSquare2 R) := by
      intro R
      have hEq : closedSquare2 R = Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
        ext ⟨a, b⟩; simp [closedSquare2, abs_le]; tauto
      rw [hEq]
      exact isCompact_Icc.prod isCompact_Icc
    have hCompCube1 : IsCompact (closedCube3 1) := by
      have hCl : IsClosed (closedCube3 1) := by
        have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
          ext x; simp [closedCube3]
        rw [hEq]
        exact isClosed_iInter fun i => isClosed_le (hContCoord i).abs continuous_const
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hCl ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq := hNorm_sq x
      have h0 : (x 0) ^ 2 ≤ 1 := by have := hx 0; nlinarith [abs_le.mp this]
      have h1 : (x 1) ^ 2 ≤ 1 := by have := hx 1; nlinarith [abs_le.mp this]
      have h2 : (x 2) ^ 2 ≤ 1 := by have := hx 2; nlinarith [abs_le.mp this]
      nlinarith [norm_nonneg x]
    let K_far3 : Set (R3 × R3) :=
      {z : R3 × R3 | z ∈ closedCube3 1 ×ˢ closedCube3 1 ∧ r_loc ≤ ‖z.1 - z.2‖}
    have hComp_Kfar3 : IsCompact K_far3 :=
      IsCompact.of_isClosed_subset (hCompCube1.prod hCompCube1)
        ((hCompCube1.prod hCompCube1).isClosed.inter
          (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm))
        (fun _ hz => hz.1)
    let B_far : Set (R3 × R3) := {z ∈ K_far3 | F z.1 = F z.2}
    have hComp_Bfar : IsCompact B_far :=
      hCompEqLocus hComp_Kfar3
        (hCont_F.comp continuous_fst.continuousOn
          (show Set.MapsTo Prod.fst K_far3 (closedCube3 1) from fun _ hz => hz.1.1))
        (hCont_F.comp continuous_snd.continuousOn
          (show Set.MapsTo Prod.snd K_far3 (closedCube3 1) from fun _ hz => hz.1.2))
    have hTubeInj : ∀ (K : Set R3), K.Nonempty → IsCompact K → K ⊆ closedCube3 1 → Set.InjOn F K →
        ∃ δ : ℝ, 0 < δ ∧ Set.InjOn F {x : R3 | x ∈ closedCube3 1 ∧ ∃ k ∈ K, ‖x - k‖ ≤ δ} := by
      intro K hNeK hCompK hSubK hInjK
      by_cases hNeB : B_far.Nonempty
      · let φ : (R3 × R3) × (R3 × R3) → ℝ :=
          fun w => max ‖w.1.1 - w.2.1‖ ‖w.1.2 - w.2.2‖
        have hContφ : Continuous φ :=
          ((continuous_fst.fst.sub continuous_snd.fst).norm).max
            ((continuous_fst.snd.sub continuous_snd.snd).norm)
        obtain ⟨w₀, hw₀_mem, hMin⟩ :=
          (hComp_Bfar.prod (hCompK.prod hCompK)).exists_isMinOn
            (hNeB.prod (hNeK.prod hNeK)) hContφ.continuousOn
        have hMin' := isMinOn_iff.mp hMin
        have hφ_pos : 0 < φ w₀ := by
          have hnonneg : 0 ≤ φ w₀ := le_trans (norm_nonneg _) (le_max_left _ _)
          rcases lt_or_eq_of_le hnonneg with hpos | hzero
          · exact hpos
          · exfalso
            have hle1 : ‖w₀.1.1 - w₀.2.1‖ ≤ 0 := by
              linarith [le_max_left ‖w₀.1.1 - w₀.2.1‖ ‖w₀.1.2 - w₀.2.2‖]
            have hle2 : ‖w₀.1.2 - w₀.2.2‖ ≤ 0 := by
              linarith [le_max_right ‖w₀.1.1 - w₀.2.1‖ ‖w₀.1.2 - w₀.2.2‖]
            have heq1 : w₀.1.1 = w₀.2.1 :=
              sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle1 (norm_nonneg _)))
            have heq2 : w₀.1.2 = w₀.2.2 :=
              sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle2 (norm_nonneg _)))
            have hFeq : F w₀.2.1 = F w₀.2.2 := by
              rw [← heq1, ← heq2]; exact hw₀_mem.1.2
            have hk_eq : w₀.2.1 = w₀.2.2 := hInjK hw₀_mem.2.1 hw₀_mem.2.2 hFeq
            have hrloc_le : r_loc ≤ ‖w₀.1.1 - w₀.1.2‖ := hw₀_mem.1.1.2
            rw [heq1, heq2, hk_eq, sub_self, norm_zero] at hrloc_le
            linarith
        refine ⟨φ w₀ / 2, by linarith, ?_⟩
        intro x₁ ⟨hx₁_c, k₁, hk₁, hd₁⟩ x₂ ⟨hx₂_c, k₂, hk₂, hd₂⟩ hFeq
        by_cases hlt : ‖x₁ - x₂‖ < r_loc
        · exact hLocInj x₁ hx₁_c x₂ hx₂_c hlt hFeq
        · exfalso
          have hB : (x₁, x₂) ∈ B_far := ⟨⟨⟨hx₁_c, hx₂_c⟩, not_lt.mp hlt⟩, hFeq⟩
          have hle := hMin' ((x₁, x₂), (k₁, k₂)) ⟨hB, ⟨hk₁, hk₂⟩⟩
          have hmax : φ ((x₁, x₂), (k₁, k₂)) ≤ φ w₀ / 2 := max_le hd₁ hd₂
          linarith
      · refine ⟨1, by norm_num, ?_⟩
        intro x₁ ⟨hx₁_c, _⟩ x₂ ⟨hx₂_c, _⟩ hFeq
        by_cases hlt : ‖x₁ - x₂‖ < r_loc
        · exact hLocInj x₁ hx₁_c x₂ hx₂_c hlt hFeq
        · exfalso
          exact hNeB ⟨(x₁, x₂), ⟨⟨hx₁_c, hx₂_c⟩, not_lt.mp hlt⟩, hFeq⟩
    let K₁ : Set R3 := (fun p => mkCubePt p 0) '' D₁
    have hSubSq_D1 : D₁ ⊆ closedSquare2 1 :=
      fun _ hp => ⟨le_of_lt (hSub_D1 hp).1, le_of_lt (hSub_D1 hp).2⟩
    have hSubSq_D2 : D₂ ⊆ closedSquare2 1 :=
      fun _ hp => ⟨le_of_lt (hSub_D2 hp).1, le_of_lt (hSub_D2 hp).2⟩
    have hInj_K1 : Set.InjOn F K₁ := by
      rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
      rw [hInj_D1 hp₁ hp₂ hEq]
    obtain ⟨δ₁, hδ₁, hInj_tube1⟩ := hTubeInj K₁ (hNe_D1.image _) (hComp_D1.image hCont_mk0)
      (by rintro _ ⟨p, hp, rfl⟩; exact hMk_mem_cube (hSubSq_D1 hp) (by norm_num)) hInj_K1
    let K₂ : Set R3 := (fun q => mkCubePt q 0) '' E₂
    have hInj_K2 : Set.InjOn F K₂ := by
      rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ hEq
      rw [hInj_E2 hq₁ hq₂ hEq]
    obtain ⟨δ₂, hδ₂, hInj_tube2⟩ := hTubeInj K₂ (hNe_E2.image _) (hComp_E2.image hCont_mk0)
      (by rintro _ ⟨q, hq, rfl⟩; exact hMk_mem_cube (hSubSq_D2 (hSub_E2 hq)) (by norm_num)) hInj_K2
    obtain ⟨p_max, hp_max_mem, hMax_D1⟩ := hComp_D1.exists_isMaxOn hNe_D1
      ((continuous_fst.abs.max continuous_snd.abs).continuousOn)
    have hMax_D1' := isMaxOn_iff.mp hMax_D1
    let M₁ : ℝ := max |p_max.1| |p_max.2|
    have hM₁_lt1 : M₁ < 1 := max_lt (hSub_D1 hp_max_mem).1 (hSub_D1 hp_max_mem).2
    let r_wall : ℝ := (1 - M₁) / 2
    have hr_wall : 0 < r_wall := by dsimp only [r_wall]; linarith
    have hExists_rout_d12 : ∃ (r_out d_12 : ℝ),
        0 < r_out ∧ r_out ≤ δ₁ / 2 ∧ r_out ≤ r_wall ∧ 0 < d_12 ∧
        (D₁ ⊆ I₂ → ocNhdDisk2D D₁ r_out ⊆ I₂) ∧
        (Disjoint D₁ D₂ → ∀ p ∈ ocNhdDisk2D D₁ r_out, ∀ q₂ ∈ D₂,
          d_12 ≤ ‖mkCubePt p 0 - mkCubePt q₂ 0‖) := by
      rcases hDichot with hD1_sub_I2 | hDisj_D12
      · let K_out2 : Set (ℝ × ℝ) := closedSquare2 1 \ I₂
        have hComp_Kout2 : IsCompact K_out2 := (hCompSq 1).diff hOpen_I2
        have hNe_Kout2 : K_out2.Nonempty := by
          refine ⟨(1, 1), ⟨by norm_num, by norm_num⟩, ?_⟩
          intro h_in
          have hlt := (hSub_D2 (hSub_I2 h_in)).1
          norm_num at hlt
        obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀⟩, hMin_in⟩ :=
          (hComp_D1.prod hComp_Kout2).exists_isMinOn (hNe_D1.prod hNe_Kout2)
            ((hCont_mk0.comp continuous_fst).sub (hCont_mk0.comp continuous_snd)).norm.continuousOn
        have hMin_in' := isMinOn_iff.mp hMin_in
        let d_in : ℝ := ‖mkCubePt p₀ 0 - mkCubePt q₀ 0‖
        have hd_in_pos : 0 < d_in := by
          rcases lt_or_eq_of_le (norm_nonneg (mkCubePt p₀ 0 - mkCubePt q₀ 0)) with hpos | hzero
          · exact hpos
          · exfalso
            have hpq : p₀ = q₀ := hMk_inj0 (sub_eq_zero.mp (norm_eq_zero.mp hzero.symm))
            exact hq₀.2 (hpq ▸ hD1_sub_I2 hp₀)
        let r_out : ℝ := min (δ₁ / 2) (min r_wall (d_in / 2))
        have hr_out : 0 < r_out := lt_min (by linarith) (lt_min hr_wall (by linarith))
        refine ⟨r_out, 1, hr_out, min_le_left _ _,
          le_trans (min_le_right _ _) (min_le_left _ _), by norm_num, ?_, ?_⟩
        · intro _ p ⟨p₁, hp₁, hdist⟩
          have h_wall : r_out ≤ r_wall := le_trans (min_le_right _ _) (min_le_left _ _)
          have h_din : r_out ≤ d_in / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
          have hp₁_M : max |p₁.1| |p₁.2| ≤ M₁ := hMax_D1' p₁ hp₁
          have hp_sq : p ∈ closedSquare2 1 := by
            have hc0 : |p.1 - p₁.1| ≤ r_out := by
              have := hCoordLe (mkCubePt p 0 - mkCubePt p₁ 0) 0
              simp only [PiLp.sub_apply, hMk0] at this; exact le_trans this hdist
            have hc1 : |p.2 - p₁.2| ≤ r_out := by
              have := hCoordLe (mkCubePt p 0 - mkCubePt p₁ 0) 1
              simp only [PiLp.sub_apply, hMk1] at this; exact le_trans this hdist
            have hm1 : |p₁.1| ≤ M₁ := le_trans (le_max_left _ _) hp₁_M
            have hm2 : |p₁.2| ≤ M₁ := le_trans (le_max_right _ _) hp₁_M
            rcases abs_le.mp hc0 with ⟨h0a, h0b⟩
            rcases abs_le.mp hc1 with ⟨h1a, h1b⟩
            rcases abs_le.mp hm1 with ⟨hm1a, hm1b⟩
            rcases abs_le.mp hm2 with ⟨hm2a, hm2b⟩
            exact ⟨abs_le.mpr ⟨by dsimp [r_wall] at h_wall; linarith,
                               by dsimp [r_wall] at h_wall; linarith⟩,
                   abs_le.mpr ⟨by dsimp [r_wall] at h_wall; linarith,
                               by dsimp [r_wall] at h_wall; linarith⟩⟩
          by_contra hp_not_I2
          have hp_Kout : p ∈ K_out2 := ⟨hp_sq, hp_not_I2⟩
          have hle : d_in ≤ ‖mkCubePt p₁ 0 - mkCubePt p 0‖ := hMin_in' (p₁, p) ⟨hp₁, hp_Kout⟩
          rw [norm_sub_rev] at hle
          linarith
        · intro hDisj
          exfalso
          obtain ⟨p_in, hp_in⟩ := hNe_D1
          exact Set.disjoint_left.mp hDisj hp_in (hSub_I2 (hD1_sub_I2 hp_in))
      · obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀⟩, hMin_12⟩ :=
          (hComp_D1.prod hComp_D2).exists_isMinOn (hNe_D1.prod hNe_D2)
            ((hCont_mk0.comp continuous_fst).sub (hCont_mk0.comp continuous_snd)).norm.continuousOn
        have hMin_12' := isMinOn_iff.mp hMin_12
        let m_12 : ℝ := ‖mkCubePt p₀ 0 - mkCubePt q₀ 0‖
        have hm_12_pos : 0 < m_12 := by
          rcases lt_or_eq_of_le (norm_nonneg (mkCubePt p₀ 0 - mkCubePt q₀ 0)) with hpos | hzero
          · exact hpos
          · exfalso
            have hpq : p₀ = q₀ := hMk_inj0 (sub_eq_zero.mp (norm_eq_zero.mp hzero.symm))
            exact Set.disjoint_left.mp hDisj_D12 hp₀ (hpq ▸ hq₀)
        let r_out : ℝ := min (δ₁ / 2) (min r_wall (m_12 / 2))
        have hr_out : 0 < r_out := lt_min (by linarith) (lt_min hr_wall (by linarith))
        refine ⟨r_out, m_12 / 2, hr_out, min_le_left _ _,
          le_trans (min_le_right _ _) (min_le_left _ _), by linarith, ?_, ?_⟩
        · intro hSub
          exfalso
          obtain ⟨p_in, hp_in⟩ := hNe_D1
          exact Set.disjoint_left.mp hDisj_D12 hp_in (hSub_I2 (hSub hp_in))
        · intro _ p ⟨p₁, hp₁, hdist⟩ q₂ hq₂
          have hm_le : m_12 ≤ ‖mkCubePt p₁ 0 - mkCubePt q₂ 0‖ := hMin_12' (p₁, q₂) ⟨hp₁, hq₂⟩
          have htri : ‖mkCubePt p₁ 0 - mkCubePt q₂ 0‖ ≤
              ‖mkCubePt p₁ 0 - mkCubePt p 0‖ + ‖mkCubePt p 0 - mkCubePt q₂ 0‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ (mkCubePt p 0) _
          have hsym : ‖mkCubePt p₁ 0 - mkCubePt p 0‖ = ‖mkCubePt p 0 - mkCubePt p₁ 0‖ :=
            norm_sub_rev _ _
          have h_m12 : r_out ≤ m_12 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
          linarith
    obtain ⟨r_out, d_12, hr_out, hrout_δ1, hrout_wall, hd_12, hNestImp, hDisjImp⟩ := hExists_rout_d12
    let η_out : ℝ := min (1 / 2) (δ₁ / 2)
    have hη_out : 0 < η_out := lt_min (by norm_num) (by linarith)
    have hη_out_lt1 : η_out < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hη_out_δ1 : η_out ≤ δ₁ / 2 := min_le_right _ _
    let U₁_out : Set (ℝ × ℝ) := ocNhdDisk2D D₁ r_out
    let P₁_out : Set R3 := {x : R3 | (x 0, x 1) ∈ U₁_out ∧ |x 2| ≤ η_out}
    have hU1_sub_openSq : U₁_out ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} := by
      rintro p ⟨p₀, hp₀, hdist⟩
      have hp₀_M : max |p₀.1| |p₀.2| ≤ M₁ := hMax_D1' p₀ hp₀
      have hm1 : |p₀.1| ≤ M₁ := le_trans (le_max_left _ _) hp₀_M
      have hm2 : |p₀.2| ≤ M₁ := le_trans (le_max_right _ _) hp₀_M
      have hc0 : |p.1 - p₀.1| ≤ r_out := by
        have := hCoordLe (mkCubePt p 0 - mkCubePt p₀ 0) 0
        simp only [PiLp.sub_apply, hMk0] at this; exact le_trans this hdist
      have hc1 : |p.2 - p₀.2| ≤ r_out := by
        have := hCoordLe (mkCubePt p 0 - mkCubePt p₀ 0) 1
        simp only [PiLp.sub_apply, hMk1] at this; exact le_trans this hdist
      rcases abs_le.mp hc0 with ⟨h0a, h0b⟩
      rcases abs_le.mp hc1 with ⟨h1a, h1b⟩
      rcases abs_le.mp hm1 with ⟨hm1a, hm1b⟩
      rcases abs_le.mp hm2 with ⟨hm2a, hm2b⟩
      exact ⟨abs_lt.mpr ⟨by dsimp [r_wall] at hrout_wall; linarith,
                         by dsimp [r_wall] at hrout_wall; linarith⟩,
             abs_lt.mpr ⟨by dsimp [r_wall] at hrout_wall; linarith,
                         by dsimp [r_wall] at hrout_wall; linarith⟩⟩
    have hComp_U1out : IsCompact U₁_out := by
      let B_disk : Set (ℝ × ℝ) := {d ∈ closedSquare2 r_out | ‖mkCubePt d 0‖ ≤ r_out}
      have hComp_Bdisk : IsCompact B_disk :=
        IsCompact.of_isClosed_subset (hCompSq r_out)
          ((hCompSq r_out).isClosed.inter (isClosed_le hCont_mk0.norm continuous_const))
          (fun _ hd => hd.1)
      have hEqU : (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1 + z.2) '' (D₁ ×ˢ B_disk) = U₁_out := by
        ext p
        constructor
        · rintro ⟨⟨p₀, d⟩, ⟨hp₀, hd⟩, rfl⟩
          refine ⟨p₀, hp₀, ?_⟩
          have hsub : mkCubePt (p₀ + d) 0 - mkCubePt p₀ 0 = mkCubePt d 0 := by
            ext i; fin_cases i <;> simp [PiLp.sub_apply, hMk0, hMk1, hMk2]
          rw [hsub]; exact hd.2
        · rintro ⟨p₀, hp₀, hdist⟩
          refine ⟨(p₀, p - p₀), ⟨hp₀, ?_⟩, add_sub_cancel p₀ p⟩
          have hsub : mkCubePt (p - p₀) 0 = mkCubePt p 0 - mkCubePt p₀ 0 := by
            ext i; fin_cases i <;> simp [PiLp.sub_apply, hMk0, hMk1, hMk2]
          refine ⟨⟨?_, ?_⟩, by rwa [hsub]⟩
          · have := hCoordLe (mkCubePt (p - p₀) 0) 0
            rw [hMk0] at this; exact le_trans this (by rwa [hsub])
          · have := hCoordLe (mkCubePt (p - p₀) 0) 1
            rw [hMk1] at this; exact le_trans this (by rwa [hsub])
      rw [← hEqU]
      exact (hComp_D1.prod hComp_Bdisk).image (continuous_fst.add continuous_snd)
    have hComp_P1out : IsCompact P₁_out := by
      have hEqP : (fun z : (ℝ × ℝ) × ℝ => mkCubePt z.1 z.2) ''
          (U₁_out ×ˢ Set.Icc (-η_out) η_out) = P₁_out := by
        ext x
        constructor
        · rintro ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · rw [hMk0, hMk1]; exact hp
          · rw [hMk2]; exact abs_le.mpr hs
        · rintro ⟨hxU, hxz⟩
          refine ⟨((x 0, x 1), x 2), ⟨hxU, abs_le.mp hxz⟩, ?_⟩
          ext i; fin_cases i <;> simp [hMk0, hMk1, hMk2]
      rw [← hEqP]
      exact (hComp_U1out.prod isCompact_Icc).image hCont_mk
    have hP1out_sub_cube : P₁_out ⊆ closedCube3 1 := by
      intro x ⟨hxU, hxz⟩ i
      obtain ⟨hx0, hx1⟩ := hU1_sub_openSq hxU
      fin_cases i
      · exact le_of_lt hx0
      · exact le_of_lt hx1
      · exact le_of_lt (lt_of_le_of_lt hxz hη_out_lt1)
    have hInj_P1out : Set.InjOn F P₁_out := by
      refine hInj_tube1.mono ?_
      intro x hx
      have hx_P1 : x ∈ P₁_out := hx
      obtain ⟨⟨p₀, hp₀, hdist⟩, hxz⟩ := hx
      refine ⟨hP1out_sub_cube hx_P1, mkCubePt p₀ 0, ⟨p₀, hp₀, rfl⟩, ?_⟩
      calc ‖x - mkCubePt p₀ 0‖
          ≤ ‖mkCubePt (x 0, x 1) 0 - mkCubePt p₀ 0‖ + |x 2| := hNorm_le_xy_z x p₀
        _ ≤ r_out + η_out := add_le_add hdist hxz
        _ ≤ δ₁ := by linarith
    let r₁_surj : ℝ := min r_loc (min r_out η_out)
    have hr₁_pos : 0 < r₁_surj := lt_min hr_loc (lt_min hr_out hη_out)
    have hr₁_le : r₁_surj ≤ r_loc := min_le_left _ _
    have hPointPull : ∀ u : ↥E₂, ∃ ρ : ℝ, 0 < ρ ∧
        ∀ y ∈ closedCube3 1, ‖y - mkCubePt u.1 0‖ < ρ → F y ∈ F '' P₁_out := by
      intro u
      obtain ⟨p₀, hp₀, hFeq⟩ := hMatch_E2 u.1 u.2
      have hp₀_cube : mkCubePt p₀ 0 ∈ closedCube3 1 :=
        hMk_mem_cube (hSubSq_D1 hp₀) (by norm_num)
      have hp₀_z : |(mkCubePt p₀ 0) 2| < 1 := by rw [hMk2]; norm_num
      obtain ⟨η_open, hη_open, hBallSurj⟩ :=
        hSurj (mkCubePt p₀ 0) hp₀_cube hp₀_z r₁_surj hr₁_pos hr₁_le
      have hq₀_cube : mkCubePt u.1 0 ∈ closedCube3 1 :=
        hMk_mem_cube (hSubSq_D2 (hSub_E2 u.2)) (by norm_num)
      obtain ⟨ρ, hρ, hContAt⟩ :=
        Metric.continuousOn_iff.mp hCont_F (mkCubePt u.1 0) hq₀_cube η_open hη_open
      refine ⟨ρ, hρ, ?_⟩
      intro y hy hdist
      have hdist' : dist y (mkCubePt u.1 0) < ρ := by rwa [dist_eq_norm]
      have hFdist : ‖F y - F (mkCubePt p₀ 0)‖ < η_open := by
        rw [hFeq, ← dist_eq_norm]
        exact hContAt y hy hdist'
      obtain ⟨x₁, hx₁_cube, hx₁_lt, hx₁_eq⟩ := hBallSurj (F y) (hMaps_F hy) hFdist
      refine ⟨x₁, ⟨⟨p₀, hp₀, ?_⟩, ?_⟩, hx₁_eq⟩
      · exact le_trans (hXY_le_norm x₁ p₀)
          (le_trans (le_of_lt hx₁_lt) (le_trans (min_le_right _ _) (min_le_left _ _)))
      · have hz_le : |x₁ 2| ≤ ‖x₁ - mkCubePt p₀ 0‖ := by
          have := hCoordLe (x₁ - mkCubePt p₀ 0) 2
          simpa [PiLp.sub_apply, hMk2] using this
        exact le_trans hz_le
          (le_trans (le_of_lt hx₁_lt) (le_trans (min_le_right _ _) (min_le_right _ _)))
    let ρ_fn : ↥E₂ → ℝ := fun u => Classical.choose (hPointPull u)
    have hρ_spec : ∀ u : ↥E₂, 0 < ρ_fn u ∧
        ∀ y ∈ closedCube3 1, ‖y - mkCubePt u.1 0‖ < ρ_fn u → F y ∈ F '' P₁_out :=
      fun u => Classical.choose_spec (hPointPull u)
    have hComp_K2 : IsCompact K₂ := hComp_E2.image hCont_mk0
    obtain ⟨t_cov, ht_cov⟩ := hComp_K2.elim_finite_subcover
      (fun u : ↥E₂ => Metric.ball (mkCubePt u.1 0) (ρ_fn u / 2))
      (fun _ => Metric.isOpen_ball)
      (by
        rintro _ ⟨q, hq, rfl⟩
        exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (by linarith [(hρ_spec ⟨q, hq⟩).1])⟩)
    have ht_ne : t_cov.Nonempty := by
      obtain ⟨q₀, hq₀⟩ := hNe_E2
      have hmem := ht_cov ⟨q₀, hq₀, rfl⟩
      rcases Set.mem_iUnion₂.mp hmem with ⟨u, hu, _⟩
      exact ⟨u, hu⟩
    let r_cov : ℝ := (t_cov.image (fun u => ρ_fn u / 2)).min' (ht_ne.image _)
    have hr_cov_pos : 0 < r_cov := by
      have hmem := Finset.min'_mem (t_cov.image (fun u => ρ_fn u / 2)) (ht_ne.image _)
      rcases Finset.mem_image.mp hmem with ⟨u, _, hEq⟩
      dsimp only [r_cov]
      rw [← hEq]; linarith [(hρ_spec u).1]
    let r_pull : ℝ := min δ₂ (r_cov / 2)
    have hr_pull : 0 < r_pull := lt_min hδ₂ (by linarith)
    refine ⟨r_out, η_out, r_pull, d_12, hr_out, hη_out, hη_out_lt1, hr_pull, hd_12, ?_⟩
    refine ⟨hU1_sub_openSq, hComp_P1out, hP1out_sub_cube, hInj_P1out, hNestImp, hDisjImp,
      ?_, ?_, ?_⟩
    · refine hInj_tube2.mono ?_
      rintro y ⟨hy_c, q, hq, hd⟩
      exact ⟨hy_c, mkCubePt q 0, ⟨q, hq, rfl⟩, le_trans hd (min_le_left _ _)⟩
    · rintro y hy_c ⟨q, hq, hd⟩
      have hmem := ht_cov ⟨q, hq, rfl⟩
      rcases Set.mem_iUnion₂.mp hmem with ⟨u, hu_t, hball⟩
      rw [Metric.mem_ball, dist_eq_norm] at hball
      have hrcov_le : r_cov ≤ ρ_fn u / 2 :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu_t)
      have hrpull_le : r_pull ≤ r_cov / 2 := min_le_right _ _
      have htot : ‖y - mkCubePt u.1 0‖ < ρ_fn u := by
        calc ‖y - mkCubePt u.1 0‖
            ≤ ‖y - mkCubePt q 0‖ + ‖mkCubePt q 0 - mkCubePt u.1 0‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ (mkCubePt q 0) _
          _ < ρ_fn u / 2 + ρ_fn u / 2 := by linarith
          _ = ρ_fn u := by ring
      exact (hρ_spec u).2 y hy_c htot
    · intro J_rim hOpen_Jrim hE2_sub_Jrim
      let O₁ : Set (ℝ × ℝ) :=
        ⋃ p₀ ∈ D₁, (fun p : ℝ × ℝ => mkCubePt p 0) ⁻¹' Metric.ball (mkCubePt p₀ 0) r_out
      have hOpen_O1 : IsOpen O₁ :=
        isOpen_biUnion fun p₀ _ => Metric.isOpen_ball.preimage hCont_mk0
      have hO1_sub_U1 : O₁ ⊆ U₁_out := by
        intro p hp
        rcases Set.mem_iUnion₂.mp hp with ⟨p₀, hp₀, hb⟩
        rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hb
        exact ⟨p₀, hp₀, le_of_lt hb⟩
      have hD1_sub_O1 : D₁ ⊆ O₁ := by
        intro p₀ hp₀
        refine Set.mem_iUnion₂.mpr ⟨p₀, hp₀, ?_⟩
        rw [Set.mem_preimage]
        exact Metric.mem_ball_self hr_out
      let K_far : Set (ℝ × ℝ) := closedSquare2 1 \ (J_rim ∪ O₁)
      have hComp_Kfar : IsCompact K_far := (hCompSq 1).diff (hOpen_Jrim.union hOpen_O1)
      let B_col : Set ((ℝ × ℝ) × R3) :=
        {z ∈ K_far ×ˢ P₁_out | F (mkCubePt z.1 0) = F z.2}
      have hComp_Bcol : IsCompact B_col :=
        hCompEqLocus (hComp_Kfar.prod hComp_P1out)
          (hCont_F.comp (hCont_mk0.comp continuous_fst).continuousOn
            (fun z hz => hMk_mem_cube hz.1.1 (by norm_num)))
          (hCont_F.comp continuous_snd.continuousOn
            (fun z hz => hP1out_sub_cube hz.2))
      by_cases hNe_Bcol : B_col.Nonempty
      · let ψ : ((ℝ × ℝ) × R3) × (ℝ × ℝ) → ℝ :=
          fun w => max ‖mkCubePt (w.1.2 0, w.1.2 1) 0 - mkCubePt w.2 0‖ |w.1.2 2|
        have hContψ : Continuous ψ := by
          have hc0 : Continuous (fun w : ((ℝ × ℝ) × R3) × (ℝ × ℝ) => w.1.2 0) :=
            (hContCoord 0).comp continuous_fst.snd
          have hc1 : Continuous (fun w : ((ℝ × ℝ) × R3) × (ℝ × ℝ) => w.1.2 1) :=
            (hContCoord 1).comp continuous_fst.snd
          have hc2 : Continuous (fun w : ((ℝ × ℝ) × R3) × (ℝ × ℝ) => w.1.2 2) :=
            (hContCoord 2).comp continuous_fst.snd
          exact (((hCont_mk0.comp (hc0.prodMk hc1)).sub (hCont_mk0.comp continuous_snd)).norm).max hc2.abs
        obtain ⟨⟨⟨q₀, x₀⟩, p₀⟩, ⟨hB₀, hp₀⟩, hMinψ⟩ :=
          (hComp_Bcol.prod hComp_D1).exists_isMinOn (hNe_Bcol.prod hNe_D1) hContψ.continuousOn
        have hMinψ' := isMinOn_iff.mp hMinψ
        let μ₀ : ℝ := ψ ((q₀, x₀), p₀)
        have hμ₀_pos : 0 < μ₀ := by
          have hμ₀_nonneg : 0 ≤ μ₀ :=
            le_trans (abs_nonneg (x₀ 2))
              (le_max_right ‖mkCubePt (x₀ 0, x₀ 1) 0 - mkCubePt p₀ 0‖ |x₀ 2|)
          rcases lt_or_eq_of_le hμ₀_nonneg with hpos | hzero
          · exact hpos
          · exfalso
            have hle1 : ‖mkCubePt (x₀ 0, x₀ 1) 0 - mkCubePt p₀ 0‖ ≤ 0 := by
              dsimp [μ₀, ψ] at hzero
              linarith [le_max_left ‖mkCubePt (x₀ 0, x₀ 1) 0 - mkCubePt p₀ 0‖ |x₀ 2|]
            have hle2 : |x₀ 2| ≤ 0 := by
              dsimp [μ₀, ψ] at hzero
              linarith [le_max_right ‖mkCubePt (x₀ 0, x₀ 1) 0 - mkCubePt p₀ 0‖ |x₀ 2|]
            have hxy_eq : (x₀ 0, x₀ 1) = p₀ :=
              hMk_inj0 (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle1 (norm_nonneg _))))
            have hz_eq : x₀ 2 = 0 := abs_eq_zero.mp (le_antisymm hle2 (abs_nonneg _))
            have hx₀_eq : x₀ = mkCubePt p₀ 0 := by
              ext i; fin_cases i
              · change x₀ 0 = (mkCubePt p₀ 0) 0; rw [hMk0]; exact congrArg Prod.fst hxy_eq
              · change x₀ 1 = (mkCubePt p₀ 0) 1; rw [hMk1]; exact congrArg Prod.snd hxy_eq
              · change x₀ 2 = (mkCubePt p₀ 0) 2; rw [hMk2, hz_eq]
            have hFeq : F (mkCubePt q₀ 0) = F (mkCubePt p₀ 0) := by
              rw [← hx₀_eq]; exact hB₀.2
            have hq₀_sq : q₀ ∈ closedSquare2 1 := hB₀.1.1.1
            have hq₀_not_E2 : q₀ ∉ E₂ := fun hqE => hB₀.1.1.2 (Or.inl (hE2_sub_Jrim hqE))
            have hqp_eq : q₀ = p₀ := hUnique q₀ ⟨hq₀_sq, hq₀_not_E2⟩ p₀ hp₀ hFeq
            exact hB₀.1.1.2 (Or.inr (hD1_sub_O1 (hqp_eq ▸ hp₀)))
        let r_U1 : ℝ := min r_out (μ₀ / 2)
        let η_in : ℝ := min η_out (μ₀ / 2)
        refine ⟨r_U1, η_in, lt_min hr_out (by linarith), min_le_left _ _,
          lt_min hη_out (by linarith), min_le_left _ _, ?_⟩
        rintro q ⟨hq_sq, hq_nJ⟩ hq_nU ⟨x, ⟨⟨p₁, hp₁, hdist⟩, hxz⟩, hFeq⟩
        have hq_Kfar : q ∈ K_far := ⟨hq_sq, fun hu => hu.elim hq_nJ (fun ho => hq_nU (hO1_sub_U1 ho))⟩
        have hx_P1out : x ∈ P₁_out :=
          ⟨⟨p₁, hp₁, le_trans hdist (min_le_left _ _)⟩, le_trans hxz (min_le_left _ _)⟩
        have hB : (q, x) ∈ B_col := ⟨⟨hq_Kfar, hx_P1out⟩, hFeq.symm⟩
        have hle := hMinψ' ((q, x), p₁) ⟨hB, hp₁⟩
        have hmax : ψ ((q, x), p₁) ≤ μ₀ / 2 :=
          max_le (le_trans hdist (min_le_right _ _)) (le_trans hxz (min_le_right _ _))
        linarith
      · refine ⟨r_out, η_out, hr_out, le_rfl, hη_out, le_rfl, ?_⟩
        rintro q ⟨hq_sq, hq_nJ⟩ hq_nU ⟨x, hx_P1, hFeq⟩
        have hq_Kfar : q ∈ K_far := ⟨hq_sq, fun hu => hu.elim hq_nJ (fun ho => hq_nU (hO1_sub_U1 ho))⟩
        exact hNe_Bcol ⟨(q, x), ⟨hq_Kfar, hx_P1⟩, hFeq.symm⟩
  have h_s6 : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (V : ZHLoopMan3 N_base) (F : R3 → (Fin V.n → ℝ)) (r_loc : ℝ)
      (P₁ W : Set R3) (cells_W : List PolyCell3),
      IsValidZHLoopMan3 M_carr M_bdry V →
      IsLocallyInjZHBicollar V F r_loc →
      IsCompact P₁ → P₁ ⊆ closedCube3 1 → Set.InjOn F P₁ →
      W ⊆ closedCube3 1 → IsPolyCellPartition W cells_W →
      Set.InjOn F W → F '' W ⊆ F '' P₁ →
      ∃ Φ : R3 → R3,
        IsPiecewiseAffineMapOn W Φ ∧
        Set.InjOn Φ W ∧
        Set.MapsTo Φ W P₁ ∧
        (∀ y ∈ W, F (Φ y) = F y) := by
    classical
    intro N_base M_carr M_bdry V F r_loc P₁ W cells_W
      hVal_V hBic_F hComp_P1 hP1_sub hInj_P1 hW_sub hPart_W hInj_W hImg_sub
    rcases hVal_V with ⟨_, _, _, _, _, hStar_V, _⟩
    rcases hBic_F with ⟨hr_loc, hCont_F, _hMaps_F, ⟨cells_F, hPart_F, hAff_F⟩, _hBdry_F, hLocInj_F⟩
    haveI : CompactSpace ↥P₁ := isCompact_iff_compactSpace.mp hComp_P1
    let f_P1 : ↥P₁ → ↥(F '' P₁) := fun x => ⟨F x.1, Set.mem_image_of_mem F x.2⟩
    have hf_cont : Continuous f_P1 :=
      Continuous.subtype_mk
        (continuousOn_iff_continuous_domRestrict.mp (hCont_F.mono hP1_sub))
        (fun x => Set.mem_image_of_mem F x.2)
    have hf_bij : Function.Bijective f_P1 := by
      refine ⟨?_, ?_⟩
      · intro x₁ x₂ hEq
        exact Subtype.ext (hInj_P1 x₁.2 x₂.2 (congrArg Subtype.val hEq))
      · rintro ⟨_, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    let e_P1 : ↥P₁ ≃ ↥(F '' P₁) := Equiv.ofBijective f_P1 hf_bij
    have he_cont : Continuous e_P1 := hf_cont
    let hHomeo : ↥P₁ ≃ₜ ↥(F '' P₁) := Continuous.homeoOfEquivCompactToT2 he_cont
    let Φ : R3 → R3 := fun y =>
      if hy : y ∈ W then
        (hHomeo.symm ⟨F y, hImg_sub (Set.mem_image_of_mem F hy)⟩).1
      else 0
    have hMaps_Φ : Set.MapsTo Φ W P₁ := by
      intro y hy
      dsimp only [Φ]
      rw [dif_pos hy]
      exact (hHomeo.symm _).2
    have hFEq_Φ : ∀ y ∈ W, F (Φ y) = F y := by
      intro y hy
      dsimp only [Φ]
      rw [dif_pos hy]
      have happ := hHomeo.apply_symm_apply ⟨F y, hImg_sub (Set.mem_image_of_mem F hy)⟩
      exact congrArg Subtype.val happ
    have hInj_Φ : Set.InjOn Φ W := by
      intro y₁ hy₁ y₂ hy₂ hEq
      have hF : F y₁ = F y₂ := by
        rw [← hFEq_Φ y₁ hy₁, ← hFEq_Φ y₂ hy₂, hEq]
      exact hInj_W hy₁ hy₂ hF
    have hCont_Φ : ContinuousOn Φ W := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hDomEq : W.domRestrict Φ =
          fun u : ↥W => (hHomeo.symm ⟨(W.domRestrict F) u, hImg_sub (Set.mem_image_of_mem F u.2)⟩).1 := by
        funext u
        change Φ u.1 = _
        dsimp only [Φ]
        rw [dif_pos u.2]
        rfl
      rw [hDomEq]
      exact continuous_subtype_val.comp (hHomeo.continuous_invFun.comp
        (Continuous.subtype_mk
          (continuousOn_iff_continuous_domRestrict.mp (hCont_F.mono hW_sub))
          (fun u => hImg_sub (Set.mem_image_of_mem F u.2))))
    have hConvCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
      intro H x hx y hy a b ha hb hab p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
          ≤ a * p.2 + b * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
              (mul_le_mul_of_nonneg_left (hy p hp) hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]
    have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact isClosed_biInter fun p _ =>
        isClosed_le (continuous_const.inner continuous_id) continuous_const
    have hCellAppend : ∀ (H : PolyCell3) (q : R3 × ℝ),
        polyCellSet (H ++ [q]) = polyCellSet H ∩ {x : R3 | inner ℝ q.1 x ≤ q.2} := by
      intro H q
      ext x
      constructor
      · intro hx
        exact ⟨fun p hp => hx p (List.mem_append_left _ hp),
               hx q (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩
      · rintro ⟨hx, hq⟩ p hp
        rcases List.mem_append.mp hp with hpH | hpq
        · exact hx p hpH
        · rw [List.mem_singleton.mp hpq]; exact hq
    have hSplitOne : ∀ (p : R3 × ℝ) (H : PolyCell3),
        (interior (polyCellSet H)).Nonempty →
        (∀ K ∈ ocSplitPolyCellByPlane p H,
          (interior (polyCellSet K)).Nonempty ∧
          polyCellSet K ⊆ polyCellSet H ∧
          (p.1 ≠ 0 →
            (∀ x ∈ polyCellSet K, inner ℝ p.1 x ≤ p.2) ∨
            (∀ x ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 x))) ∧
        List.Pairwise (fun K₁ K₂ => Disjoint (interior (polyCellSet K₁)) (interior (polyCellSet K₂)))
          (ocSplitPolyCellByPlane p H) ∧
        (∀ x : R3, x ∈ polyCellSet H ↔ ∃ K ∈ ocSplitPolyCellByPlane p H, x ∈ polyCellSet K) := by
      intro p H hNeH
      by_cases hp0 : p.1 = 0
      · have hEq : ocSplitPolyCellByPlane p H = [H] := by
          unfold ocSplitPolyCellByPlane; simp [hp0]
        rw [hEq]
        refine ⟨?_, List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil, ?_⟩
        · intro K hK
          rw [List.mem_singleton.mp hK]
          exact ⟨hNeH, Set.Subset.rfl, fun hne => absurd hp0 hne⟩
        · intro x; simp
      · have hEq : ocSplitPolyCellByPlane p H =
            ([H ++ [p], H ++ [(-p.1, -p.2)]]).filter (fun H' =>
              @decide (interior (polyCellSet H')).Nonempty (Classical.propDecidable _)) := by
          unfold ocSplitPolyCellByPlane; simp [hp0]
        let H₁ : PolyCell3 := H ++ [p]
        let H₂ : PolyCell3 := H ++ [(-p.1, -p.2)]
        have hH₁_eq : polyCellSet H₁ = {x ∈ polyCellSet H | inner ℝ p.1 x ≤ p.2} := by
          rw [hCellAppend]; rfl
        have hH₂_eq : polyCellSet H₂ = {x ∈ polyCellSet H | p.2 ≤ inner ℝ p.1 x} := by
          rw [hCellAppend]
          ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, inner_neg_left]
          exact ⟨fun ⟨hx, h⟩ => ⟨hx, by linarith⟩, fun ⟨hx, h⟩ => ⟨hx, by linarith⟩⟩
        have hDisj12 : Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂)) := by
          rw [Set.disjoint_left]
          intro x hx1 hx2
          have hge : p.2 ≤ inner ℝ p.1 x := by
            have hx_mem := interior_subset hx2; rw [hH₂_eq] at hx_mem; exact hx_mem.2
          obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx1)
          have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
          let s : ℝ := r / (2 * ‖p.1‖)
          have hs_pos : 0 < s := div_pos hr (by linarith)
          have hy_ball : x + s • p.1 ∈ Metric.ball x r := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt hs_pos)]
            dsimp only [s]
            have : r / (2 * ‖p.1‖) * ‖p.1‖ = r / 2 := by field_simp [ne_of_gt hnorm_pos]
            linarith
          have hy_mem : x + s • p.1 ∈ polyCellSet H₁ := hBall hy_ball
          rw [hH₁_eq] at hy_mem
          have hle := hy_mem.2
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
          have hpos : 0 < s * ‖p.1‖ ^ 2 := mul_pos hs_pos (pow_pos hnorm_pos 2)
          linarith
        rw [hEq]
        refine ⟨?_, ?_, ?_⟩
        · intro K hK
          rcases List.mem_filter.mp hK with ⟨hK_in, hK_dec⟩
          have hK_ne : (interior (polyCellSet K)).Nonempty := of_decide_eq_true hK_dec
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hK_in
          rcases hK_in with rfl | rfl
          · refine ⟨hK_ne, fun x hx => (by rw [hH₁_eq] at hx; exact hx.1), fun _ => Or.inl ?_⟩
            intro x hx; rw [hH₁_eq] at hx; exact hx.2
          · refine ⟨hK_ne, fun x hx => (by rw [hH₂_eq] at hx; exact hx.1), fun _ => Or.inr ?_⟩
            intro x hx; rw [hH₂_eq] at hx; exact hx.2
        · refine List.Pairwise.filter _ ?_
          refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)
          intro K hK
          rw [List.mem_singleton.mp hK]
          exact hDisj12
        · obtain ⟨x₀, hx₀⟩ := hNeH
          obtain ⟨r₀, hr₀, hBall₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
          have hComboInt : ∀ x ∈ polyCellSet H, ∀ lam : ℝ, 0 < lam → lam < 1 →
              (1 - lam) • x + lam • x₀ ∈ interior (polyCellSet H) := by
            intro x hx lam hlam0 hlam1
            let z := (1 - lam) • x + lam • x₀
            refine mem_interior.mpr ⟨Metric.ball z (lam * r₀), ?_, Metric.isOpen_ball,
              Metric.mem_ball_self (mul_pos hlam0 hr₀)⟩
            intro u hu
            rw [Metric.mem_ball, dist_eq_norm] at hu
            let w : R3 := x₀ + lam⁻¹ • (u - z)
            have hw_ball : w ∈ Metric.ball x₀ r₀ := by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hlam0))]
              exact (inv_mul_lt_iff₀ hlam0).mpr hu
            have hu_eq : u = (1 - lam) • x + lam • w := by
              dsimp only [w, z]
              rw [smul_add, smul_inv_smul₀ (ne_of_gt hlam0)]
              abel
            rw [hu_eq]
            exact hConvCell H hx (hBall₀ hw_ball) (by linarith) (le_of_lt hlam0) (by ring)
          have hStrictSurv₁ : (∃ y ∈ interior (polyCellSet H), inner ℝ p.1 y < p.2) →
              (interior (polyCellSet H₁)).Nonempty := by
            rintro ⟨y, hy_int, hlt⟩
            have hOpenLt : IsOpen {u : R3 | inner ℝ p.1 u < p.2} :=
              isOpen_lt (continuous_const.inner continuous_id) continuous_const
            refine ⟨y, interior_maximal ?_ (isOpen_interior.inter hOpenLt) ⟨hy_int, hlt⟩⟩
            intro u ⟨hu_int, hu_lt⟩
            rw [hH₁_eq]; exact ⟨interior_subset hu_int, le_of_lt hu_lt⟩
          have hStrictSurv₂ : (∃ y ∈ interior (polyCellSet H), p.2 < inner ℝ p.1 y) →
              (interior (polyCellSet H₂)).Nonempty := by
            rintro ⟨y, hy_int, hlt⟩
            have hOpenGt : IsOpen {u : R3 | p.2 < inner ℝ p.1 u} :=
              isOpen_lt continuous_const (continuous_const.inner continuous_id)
            refine ⟨y, interior_maximal ?_ (isOpen_interior.inter hOpenGt) ⟨hy_int, hlt⟩⟩
            intro u ⟨hu_int, hu_gt⟩
            rw [hH₂_eq]; exact ⟨interior_subset hu_int, le_of_lt hu_gt⟩
          have hEitherSurv : (interior (polyCellSet H₁)).Nonempty ∨
              (interior (polyCellSet H₂)).Nonempty := by
            rcases lt_trichotomy (inner ℝ p.1 x₀) p.2 with hlt | heq | hgt
            · exact Or.inl (hStrictSurv₁ ⟨x₀, hx₀, hlt⟩)
            · left
              refine hStrictSurv₁ ?_
              have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
              let s : ℝ := r₀ / (3 * ‖p.1‖)
              have hs_pos : 0 < s := div_pos hr₀ (by linarith)
              let y : R3 := x₀ - s • p.1
              have hy_int : y ∈ interior (polyCellSet H) := by
                refine mem_interior.mpr ⟨Metric.ball y (r₀ / 3), ?_, Metric.isOpen_ball,
                  Metric.mem_ball_self (by linarith)⟩
                intro u hu
                apply hBall₀
                rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
                have hdiff : y - x₀ = -(s • p.1) := sub_sub_cancel_left x₀ (s • p.1)
                have hyx : ‖y - x₀‖ = r₀ / 3 := by
                  rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
                  dsimp only [s]; field_simp [ne_of_gt hnorm_pos]
                calc ‖u - x₀‖ ≤ ‖u - y‖ + ‖y - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ y _
                  _ < r₀ / 3 + r₀ / 3 := by linarith
                  _ < r₀ := by linarith
              refine ⟨y, hy_int, ?_⟩
              dsimp only [y]
              rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, heq]
              have : 0 < s * ‖p.1‖ ^ 2 := mul_pos hs_pos (pow_pos hnorm_pos 2)
              linarith
            · exact Or.inr (hStrictSurv₂ ⟨x₀, hx₀, hgt⟩)
          intro x
          constructor
          · intro hx
            rcases lt_trichotomy (inner ℝ p.1 x) p.2 with hlt | heq | hgt
            · let δ : ℝ := p.2 - inner ℝ p.1 x
              have hδ : 0 < δ := by dsimp [δ]; linarith
              let M_bd : ℝ := |inner ℝ p.1 (x₀ - x)| + 1
              have hM_pos : 0 < M_bd := by dsimp [M_bd]; linarith [abs_nonneg (inner ℝ p.1 (x₀ - x))]
              let lam : ℝ := min (1 / 2) (δ / (2 * M_bd))
              have hlam0 : 0 < lam := lt_min (by norm_num) (div_pos hδ (by linarith))
              have hlam1 : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
              have hz_int := hComboInt x hx lam hlam0 hlam1
              have hz_lt : inner ℝ p.1 ((1 - lam) • x + lam • x₀) < p.2 := by
                have hexp : inner ℝ p.1 ((1 - lam) • x + lam • x₀) =
                    inner ℝ p.1 x + lam * inner ℝ p.1 (x₀ - x) := by
                  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right]; ring
                rw [hexp]
                have hle1 : lam ≤ δ / (2 * M_bd) := min_le_right _ _
                have hle2 : inner ℝ p.1 (x₀ - x) ≤ M_bd := by
                  dsimp [M_bd]; linarith [le_abs_self (inner ℝ p.1 (x₀ - x))]
                have hprod : lam * inner ℝ p.1 (x₀ - x) ≤ δ / 2 := by
                  by_cases hnonneg : 0 ≤ inner ℝ p.1 (x₀ - x)
                  · calc lam * inner ℝ p.1 (x₀ - x)
                        ≤ (δ / (2 * M_bd)) * M_bd :=
                          mul_le_mul hle1 hle2 hnonneg (le_of_lt (div_pos hδ (by linarith)))
                      _ = δ / 2 := by field_simp [ne_of_gt hM_pos]
                  · have hneg : lam * inner ℝ p.1 (x₀ - x) ≤ 0 :=
                      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlam0) (le_of_lt (not_le.mp hnonneg))
                    linarith
                dsimp [δ] at hprod; linarith
              have hNe1 := hStrictSurv₁ ⟨_, hz_int, hz_lt⟩
              refine ⟨H₁, List.mem_filter.mpr ⟨by simp [H₁], decide_eq_true hNe1⟩, ?_⟩
              rw [hH₁_eq]; exact ⟨hx, le_of_lt hlt⟩
            · rcases hEitherSurv with hNe1 | hNe2
              · refine ⟨H₁, List.mem_filter.mpr ⟨by simp [H₁], decide_eq_true hNe1⟩, ?_⟩
                rw [hH₁_eq]; exact ⟨hx, le_of_eq heq⟩
              · refine ⟨H₂, List.mem_filter.mpr ⟨by simp [H₂], decide_eq_true hNe2⟩, ?_⟩
                rw [hH₂_eq]; exact ⟨hx, le_of_eq heq.symm⟩
            · let δ : ℝ := inner ℝ p.1 x - p.2
              have hδ : 0 < δ := by dsimp [δ]; linarith
              let M_bd : ℝ := |inner ℝ p.1 (x₀ - x)| + 1
              have hM_pos : 0 < M_bd := by dsimp [M_bd]; linarith [abs_nonneg (inner ℝ p.1 (x₀ - x))]
              let lam : ℝ := min (1 / 2) (δ / (2 * M_bd))
              have hlam0 : 0 < lam := lt_min (by norm_num) (div_pos hδ (by linarith))
              have hlam1 : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
              have hz_int := hComboInt x hx lam hlam0 hlam1
              have hz_gt : p.2 < inner ℝ p.1 ((1 - lam) • x + lam • x₀) := by
                have hexp : inner ℝ p.1 ((1 - lam) • x + lam • x₀) =
                    inner ℝ p.1 x + lam * inner ℝ p.1 (x₀ - x) := by
                  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right]; ring
                rw [hexp]
                have hle1 : lam ≤ δ / (2 * M_bd) := min_le_right _ _
                have hle2 : -M_bd ≤ inner ℝ p.1 (x₀ - x) := by
                  dsimp [M_bd]; linarith [neg_le_abs (inner ℝ p.1 (x₀ - x))]
                have hprod : -(δ / 2) ≤ lam * inner ℝ p.1 (x₀ - x) := by
                  by_cases hnonneg : 0 ≤ inner ℝ p.1 (x₀ - x)
                  · have : 0 ≤ lam * inner ℝ p.1 (x₀ - x) := mul_nonneg (le_of_lt hlam0) hnonneg
                    linarith
                  · have hpos_neg : 0 ≤ -inner ℝ p.1 (x₀ - x) := by linarith
                    have hbd : lam * (-inner ℝ p.1 (x₀ - x)) ≤ δ / 2 := by
                      calc lam * (-inner ℝ p.1 (x₀ - x))
                          ≤ (δ / (2 * M_bd)) * M_bd :=
                            mul_le_mul hle1 (by linarith) hpos_neg
                              (le_of_lt (div_pos hδ (by linarith)))
                        _ = δ / 2 := by field_simp [ne_of_gt hM_pos]
                    linarith
                dsimp [δ] at hprod; linarith
              have hNe2 := hStrictSurv₂ ⟨_, hz_int, hz_gt⟩
              refine ⟨H₂, List.mem_filter.mpr ⟨by simp [H₂], decide_eq_true hNe2⟩, ?_⟩
              rw [hH₂_eq]; exact ⟨hx, le_of_lt hgt⟩
          · rintro ⟨K, hK, hxK⟩
            rcases List.mem_filter.mp hK with ⟨hK_in, _⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hK_in
            rcases hK_in with rfl | rfl
            · rw [hH₁_eq] at hxK; exact hxK.1
            · rw [hH₂_eq] at hxK; exact hxK.1
    have hSplitList : ∀ (p : R3 × ℝ) (L : List PolyCell3),
        IsPolyCellPartition W L →
        IsPolyCellPartition W (ocSplitPolyCellsList p L) ∧
        (∀ K ∈ ocSplitPolyCellsList p L,
          (∃ H ∈ L, polyCellSet K ⊆ polyCellSet H) ∧
          (p.1 ≠ 0 →
            (∀ x ∈ polyCellSet K, inner ℝ p.1 x ≤ p.2) ∨
            (∀ x ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 x))) := by
      intro p L hPartL
      have hMemList : ∀ (M : List PolyCell3) (K : PolyCell3),
          K ∈ ocSplitPolyCellsList p M ↔ ∃ H ∈ M, K ∈ ocSplitPolyCellByPlane p H := by
        intro M
        induction M with
        | nil => intro K; simp [ocSplitPolyCellsList]
        | cons H₀ rest ih =>
          intro K
          simp only [ocSplitPolyCellsList, List.mem_append, ih, List.mem_cons]
          constructor
          · rintro (hK | ⟨H, hH, hKH⟩)
            · exact ⟨H₀, Or.inl rfl, hK⟩
            · exact ⟨H, Or.inr hH, hKH⟩
          · rintro ⟨H, rfl | hH, hKH⟩
            · exact Or.inl hKH
            · exact Or.inr ⟨H, hH, hKH⟩
      have hPairL : List.Pairwise
          (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) L := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        exact hPartL.2.1 ⟨i, hi⟩ ⟨j, hj⟩ (fun h => Nat.ne_of_lt hij (congrArg Fin.val h))
      have hPairOut : ∀ (M : List PolyCell3),
          (∀ H ∈ M, (interior (polyCellSet H)).Nonempty) →
          List.Pairwise
            (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) M →
          List.Pairwise
            (fun K₁ K₂ => Disjoint (interior (polyCellSet K₁)) (interior (polyCellSet K₂)))
            (ocSplitPolyCellsList p M) := by
        intro M
        induction M with
        | nil => intro _ _; exact List.Pairwise.nil
        | cons H₀ rest ih =>
          intro hNeM hPM
          cases hPM with
          | cons hHead hTail =>
            simp only [ocSplitPolyCellsList]
            refine List.pairwise_append.mpr ⟨(hSplitOne p H₀ (hNeM H₀ List.mem_cons_self)).2.1,
              ih (fun H hH => hNeM H (List.mem_cons_of_mem _ hH)) hTail, ?_⟩
            intro K₁ hK₁ K₂ hK₂
            rcases (hMemList rest K₂).mp hK₂ with ⟨H₂, hH₂, hK₂_in⟩
            have hSub1 : interior (polyCellSet K₁) ⊆ interior (polyCellSet H₀) :=
              interior_mono ((hSplitOne p H₀ (hNeM H₀ List.mem_cons_self)).1 K₁ hK₁).2.1
            have hSub2 : interior (polyCellSet K₂) ⊆ interior (polyCellSet H₂) :=
              interior_mono ((hSplitOne p H₂ (hNeM H₂ (List.mem_cons_of_mem _ hH₂))).1 K₂ hK₂_in).2.1
            exact (hHead H₂ hH₂).mono hSub1 hSub2
      have hPO := hPairOut L hPartL.1 hPairL
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro K hK
        rcases (hMemList L K).mp hK with ⟨H, hH, hKH⟩
        exact ((hSplitOne p H (hPartL.1 H hH)).1 K hKH).1
      · intro i j hij
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · exact (List.pairwise_iff_getElem.mp hPO) i.val j.val i.isLt j.isLt hlt
        · exact absurd (Fin.ext heq) hij
        · exact ((List.pairwise_iff_getElem.mp hPO) j.val i.val j.isLt i.isLt hgt).symm
      · rw [hPartL.2.2]
        ext x
        simp only [Set.mem_setOf_eq, hMemList]
        constructor
        · rintro ⟨H, hH, hxH⟩
          obtain ⟨K, hKH, hxK⟩ := ((hSplitOne p H (hPartL.1 H hH)).2.2 x).mp hxH
          exact ⟨K, ⟨H, hH, hKH⟩, hxK⟩
        · rintro ⟨K, ⟨H, hH, hKH⟩, hxK⟩
          exact ⟨H, hH, ((hSplitOne p H (hPartL.1 H hH)).2.2 x).mpr ⟨K, hKH, hxK⟩⟩
      · intro K hK
        rcases (hMemList L K).mp hK with ⟨H, hH, hKH⟩
        have hSpec := (hSplitOne p H (hPartL.1 H hH)).1 K hKH
        exact ⟨⟨H, hH, hSpec.2.1⟩, hSpec.2.2⟩
    have hSplitMany : ∀ (ps : List (R3 × ℝ)) (L : List PolyCell3),
        IsPolyCellPartition W L →
        IsPolyCellPartition W (ocSplitPolyCellsMany ps L) ∧
        (∀ K ∈ ocSplitPolyCellsMany ps L,
          (∃ H ∈ L, polyCellSet K ⊆ polyCellSet H) ∧
          (∀ p ∈ ps, p.1 ≠ 0 →
            (∀ x ∈ polyCellSet K, inner ℝ p.1 x ≤ p.2) ∨
            (∀ x ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 x))) := by
      intro ps
      induction ps with
      | nil =>
        intro L hPartL
        exact ⟨hPartL, fun K hK => ⟨⟨K, hK, Set.Subset.rfl⟩, fun _ hp => nomatch hp⟩⟩
      | cons p₀ rest ih =>
        intro L hPartL
        simp only [ocSplitPolyCellsMany]
        obtain ⟨hPart1, hSpec1⟩ := hSplitList p₀ L hPartL
        obtain ⟨hPart2, hSpec2⟩ := ih (ocSplitPolyCellsList p₀ L) hPart1
        refine ⟨hPart2, ?_⟩
        intro K hK
        obtain ⟨⟨K₁, hK₁, hSubK₁⟩, hRestPlanes⟩ := hSpec2 K hK
        obtain ⟨⟨H₀, hH₀, hSubH₀⟩, hPlane0⟩ := hSpec1 K₁ hK₁
        refine ⟨⟨H₀, hH₀, Set.Subset.trans hSubK₁ hSubH₀⟩, ?_⟩
        intro p hp hp0
        rcases List.mem_cons.mp hp with rfl | hp_rest
        · rcases hPlane0 hp0 with hLe | hGe
          · exact Or.inl fun x hx => hLe x (hSubK₁ hx)
          · exact Or.inr fun x hx => hGe x (hSubK₁ hx)
        · exact hRestPlanes p hp_rest hp0
    let starGeomLin : Fin V.n → ((Fin V.n → ℝ) →ₗ[ℝ] R3) := fun v =>
      { toFun := V.starGeom v
        map_add' := fun x y => by
          simp only [ZHLoopMan3.starGeom, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r x => by
          simp only [ZHLoopMan3.starGeom, Pi.smul_apply, smul_eq_mul, mul_smul,
            RingHom.id_apply, Finset.smul_sum] }
    let A_of : ∀ H : PolyCell3, H ∈ cells_F → (R3 →ᵃ[ℝ] (Fin V.n → ℝ)) :=
      fun H hH => Classical.choose (hAff_F H hH).1
    have hA_spec : ∀ (H : PolyCell3) (hH : H ∈ cells_F),
        Set.EqOn F (A_of H hH) (polyCellSet H) :=
      fun H hH => Classical.choose_spec (hAff_F H hH).1
    let t_of : ∀ H : PolyCell3, H ∈ cells_F → (Fin V.n × Fin V.n × Fin V.n × Fin V.n) :=
      fun H hH => Classical.choose (hAff_F H hH).2
    have ht_spec : ∀ (H : PolyCell3) (hH : H ∈ cells_F),
        t_of H hH ∈ V.tets ∧
        F '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset (t_of H hH)) :=
      fun H hH => Classical.choose_spec (hAff_F H hH).2
    let L_of : ∀ (H : PolyCell3), H ∈ cells_F → Fin V.n → (R3 →ᵃ[ℝ] R3) :=
      fun H hH v => (starGeomLin v).toAffineMap.comp (A_of H hH)
    have hL_inv_exists : ∀ (H : PolyCell3) (hH : H ∈ cells_F) (v : Fin V.n),
        v ∈ tetFinset (t_of H hH) →
        ∃ L_inv : R3 →ᵃ[ℝ] R3, ∀ x : R3, L_inv (L_of H hH v x) = x := by
      intro H hH v hv
      let L := L_of H hH v
      have hCell_sub_cube : polyCellSet H ⊆ closedCube3 1 := by
        intro x hx
        rw [hPart_F.2.2]
        exact ⟨H, hH, hx⟩
      obtain ⟨x₀, hx₀⟩ := hPart_F.1 H hH
      obtain ⟨r₀, hr₀, hBall₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
      let ρ : ℝ := min (r₀ / 2) (r_loc / 2)
      have hρ_pos : 0 < ρ := lt_min (by linarith) (by linarith)
      have hInjLin : Function.Injective L.linear := by
        intro d₁ d₂ hEq
        by_contra hne
        let d : R3 := d₁ - d₂
        have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
        have hd_norm : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
        have hLd : L.linear d = 0 := by rw [map_sub, hEq, sub_self]
        let s : ℝ := ρ / (2 * ‖d‖)
        have hs_pos : 0 < s := div_pos hρ_pos (by linarith)
        let x₁ : R3 := (s • d) +ᵥ x₀
        have hx₁_dist : ‖x₁ - x₀‖ = ρ / 2 := by
          change ‖(s • d + x₀) - x₀‖ = ρ / 2
          rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
          dsimp only [s]; field_simp [ne_of_gt hd_norm]
        have hx₁_H : x₁ ∈ polyCellSet H := by
          apply hBall₀
          rw [Metric.mem_ball, dist_eq_norm, hx₁_dist]
          have : ρ ≤ r₀ / 2 := min_le_left _ _
          linarith
        have hx₀_H : x₀ ∈ polyCellSet H := interior_subset hx₀
        have hLx : L x₁ = L x₀ := by
          dsimp only [x₁]
          rw [AffineMap.map_vadd, map_smul, hLd, smul_zero, zero_vadd]
        have hGeomEq : V.starGeom v (F x₁) = V.starGeom v (F x₀) := by
          rw [hA_spec H hH hx₁_H, hA_spec H hH hx₀_H]
          exact hLx
        have hFx₁_star : F x₁ ∈ V.closedStar v :=
          ⟨t_of H hH, (ht_spec H hH).1, hv, (ht_spec H hH).2 ⟨x₁, hx₁_H, rfl⟩⟩
        have hFx₀_star : F x₀ ∈ V.closedStar v :=
          ⟨t_of H hH, (ht_spec H hH).1, hv, (ht_spec H hH).2 ⟨x₀, hx₀_H, rfl⟩⟩
        have hFEq : F x₁ = F x₀ := (hStar_V v).2 hFx₁_star hFx₀_star hGeomEq
        have hlt_loc : ‖x₁ - x₀‖ < r_loc := by
          rw [hx₁_dist]
          have : ρ ≤ r_loc / 2 := min_le_right _ _
          linarith
        have hx_eq : x₁ = x₀ :=
          hLocInj_F x₁ (hCell_sub_cube hx₁_H) x₀ (hCell_sub_cube hx₀_H) hlt_loc hFEq
        have hsd0 : s • d = 0 := by
          have h1 : s • d + x₀ = x₀ := hx_eq
          calc s • d = (s • d + x₀) - x₀ := (add_sub_cancel_right _ _).symm
            _ = x₀ - x₀ := by rw [h1]
            _ = 0 := sub_self x₀
        exact hd_ne ((smul_eq_zero.mp hsd0).resolve_left (ne_of_gt hs_pos))
      let e : R3 ≃ₗ[ℝ] R3 :=
        LinearEquiv.ofBijective L.linear ⟨hInjLin, LinearMap.injective_iff_surjective.mp hInjLin⟩
      let L_inv : R3 →ᵃ[ℝ] R3 :=
        e.symm.toAffineMap + AffineMap.const ℝ R3 (-e.symm (L 0))
      refine ⟨L_inv, ?_⟩
      intro x
      have hx_vadd : L x = L.linear x + L 0 := by
        have := AffineMap.map_vadd L 0 x
        simpa using this
      change e.symm (L x) + (-e.symm (L 0)) = x
      rw [hx_vadd, map_add]
      have he_x : e.symm (L.linear x) = x := e.symm_apply_apply x
      rw [he_x]
      abel
    let getM : PolyCell3 → PolyCell3 → Fin V.n → (R3 →ᵃ[ℝ] R3) :=
      fun H_src H_tgt v =>
        if h : ∃ (h₁ : H_src ∈ cells_F) (h₂ : H_tgt ∈ cells_F),
            v ∈ tetFinset (t_of H_src h₁) ∧ v ∈ tetFinset (t_of H_tgt h₂) then
          let h₁ := h.choose
          let h₂ := h.choose_spec.choose
          let hv₂ := h.choose_spec.choose_spec.2
          (Classical.choose (hL_inv_exists H_tgt h₂ v hv₂)).comp (L_of H_src h₁ v)
        else
          AffineMap.id ℝ R3
    have hPullbackIff : ∀ (M : R3 →ᵃ[ℝ] R3) (q : R3 × ℝ) (x : R3),
        inner ℝ (pullbackPlane3 M q).1 x ≤ (pullbackPlane3 M q).2 ↔
        inner ℝ q.1 (M x) ≤ q.2 := by
      intro M q x
      dsimp only [pullbackPlane3]
      rw [LinearMap.adjoint_inner_left]
      have hMx : M x = M.linear x + M 0 := by
        have := AffineMap.map_vadd M 0 x
        simpa using this
      rw [hMx, inner_add_right]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    let planes_src : List (R3 × ℝ) := cells_F.flatten
    let planes_pull : List (R3 × ℝ) :=
      cells_F.flatMap (fun H_src =>
        cells_F.flatMap (fun H_tgt =>
          (List.finRange V.n).flatMap (fun v =>
            H_tgt.map (fun q => pullbackPlane3 (getM H_src H_tgt v) q))))
    let allPlanes : List (R3 × ℝ) := planes_src ++ planes_pull
    let cells_ref : List PolyCell3 := ocSplitPolyCellsMany allPlanes cells_W
    obtain ⟨hPart_ref, hSpec_ref⟩ := hSplitMany allPlanes cells_W hPart_W
    have hBallCover : ∀ (U : Set R3), IsOpen U → U.Nonempty →
        ∀ (f : R3 → R3), ContinuousOn f U →
        ∀ (L : List PolyCell3), (∀ u ∈ U, ∃ H ∈ L, f u ∈ polyCellSet H) →
        ∃ H ∈ L, ∃ y₀ : R3, ∃ δ : ℝ, 0 < δ ∧
          Metric.ball y₀ δ ⊆ U ∧ ∀ u ∈ Metric.ball y₀ δ, f u ∈ polyCellSet H := by
      intro U hOpenU hNeU f hf L
      revert U hOpenU hNeU hf
      induction L with
      | nil =>
        intro U _ hNeU _ hCov
        obtain ⟨u₀, hu₀⟩ := hNeU
        rcases hCov u₀ hu₀ with ⟨_, hmem, _⟩
        cases hmem
      | cons H₀ tail ih =>
        intro U hOpenU hNeU hf hCov
        by_cases hHit : ∃ y₀ : R3, ∃ δ : ℝ, 0 < δ ∧
            Metric.ball y₀ δ ⊆ U ∧ ∀ u ∈ Metric.ball y₀ δ, f u ∈ polyCellSet H₀
        · obtain ⟨y₀, δ, hδ, hSub, hAll⟩ := hHit
          exact ⟨H₀, List.mem_cons_self, y₀, δ, hδ, hSub, hAll⟩
        · let U' : Set R3 := {u ∈ U | f u ∉ polyCellSet H₀}
          have hOpenU' : IsOpen U' := by
            rw [Metric.isOpen_iff]
            intro u ⟨huU, hfu⟩
            have hOpenCompl : IsOpen (polyCellSet H₀)ᶜ := isOpen_compl_iff.mpr (hClosedCell H₀)
            obtain ⟨ε, hε, hBallCompl⟩ := Metric.isOpen_iff.mp hOpenCompl (f u) hfu
            obtain ⟨δ₁, hδ₁, hContAt⟩ := Metric.continuousOn_iff.mp hf u huU ε hε
            obtain ⟨δ₂, hδ₂, hBallU⟩ := Metric.isOpen_iff.mp hOpenU u huU
            refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
            intro z hz
            have hzU : z ∈ U :=
              hBallU (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _)))
            have hfz : dist (f z) (f u) < ε :=
              hContAt z hzU (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))
            exact ⟨hzU, hBallCompl (Metric.mem_ball.mpr hfz)⟩
          have hNeU' : U'.Nonempty := by
            obtain ⟨u₀, hu₀⟩ := hNeU
            obtain ⟨δ₀, hδ₀, hBall₀⟩ := Metric.isOpen_iff.mp hOpenU u₀ hu₀
            have hNotAll : ¬ ∀ u ∈ Metric.ball u₀ δ₀, f u ∈ polyCellSet H₀ :=
              fun hAll => hHit ⟨u₀, δ₀, hδ₀, hBall₀, hAll⟩
            push_neg at hNotAll
            obtain ⟨u₁, hu₁_b, hu₁_n⟩ := hNotAll
            exact ⟨u₁, hBall₀ hu₁_b, hu₁_n⟩
          have hCov' : ∀ u ∈ U', ∃ H ∈ tail, f u ∈ polyCellSet H := by
            intro u ⟨huU, hfu⟩
            obtain ⟨H, hH_mem, hfuH⟩ := hCov u huU
            rcases List.mem_cons.mp hH_mem with rfl | hH_tail
            · exact absurd hfuH hfu
            · exact ⟨H, hH_tail, hfuH⟩
          obtain ⟨H, hH_tail, y₀, δ, hδ, hSubU', hAll⟩ :=
            ih U' hOpenU' hNeU' (hf.mono (fun _ hu => hu.1)) hCov'
          exact ⟨H, List.mem_cons_of_mem _ hH_tail, y₀, δ, hδ,
            Set.Subset.trans hSubU' (fun _ hu => hu.1), hAll⟩
    have hBallToCell : ∀ (K : PolyCell3) (y₀ : R3) (δ : ℝ),
        0 < δ → Metric.ball y₀ δ ⊆ polyCellSet K →
        ∀ p : R3 × ℝ,
          (∀ u ∈ Metric.ball y₀ δ, inner ℝ p.1 u ≤ p.2) →
          (p.1 ≠ 0 →
            (∀ z ∈ polyCellSet K, inner ℝ p.1 z ≤ p.2) ∨
            (∀ z ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 z)) →
          ∀ z ∈ polyCellSet K, inner ℝ p.1 z ≤ p.2 := by
      intro K y₀ δ hδ hBallK p hOnBall hSign z hz
      by_cases hp0 : p.1 = 0
      · have hy₀ : inner ℝ p.1 y₀ ≤ p.2 := hOnBall y₀ (Metric.mem_ball_self hδ)
        rw [hp0, inner_zero_left] at hy₀ ⊢
        exact hy₀
      · rcases hSign hp0 with hLe | hGe
        · exact hLe z hz
        · exfalso
          have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
          let s : ℝ := δ / (2 * ‖p.1‖)
          have hs_pos : 0 < s := div_pos hδ (by linarith)
          let u_minus : R3 := y₀ - s • p.1
          have hu_ball : u_minus ∈ Metric.ball y₀ δ := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : u_minus - y₀ = -(s • p.1) := sub_sub_cancel_left y₀ (s • p.1)
            rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
            dsimp only [s]
            have : δ / (2 * ‖p.1‖) * ‖p.1‖ = δ / 2 := by field_simp [ne_of_gt hnorm_pos]
            linarith
          have hge_u : p.2 ≤ inner ℝ p.1 u_minus := hGe u_minus (hBallK hu_ball)
          have hle_y₀ : inner ℝ p.1 y₀ ≤ p.2 := hOnBall y₀ (Metric.mem_ball_self hδ)
          dsimp only [u_minus] at hge_u
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hge_u
          have hpos : 0 < s * ‖p.1‖ ^ 2 := mul_pos hs_pos (pow_pos hnorm_pos 2)
          linarith
    refine ⟨Φ, ⟨hCont_Φ, cells_ref, hPart_ref, ?_⟩, hInj_Φ, hMaps_Φ, hFEq_Φ⟩
    intro K hK
    have hK_sub_W : polyCellSet K ⊆ W := by
      intro x hx
      rw [hPart_ref.2.2]
      exact ⟨K, hK, hx⟩
    have hK_sub_cube : polyCellSet K ⊆ closedCube3 1 := Set.Subset.trans hK_sub_W hW_sub
    obtain ⟨_, hK_planes⟩ := hSpec_ref K hK
    obtain ⟨H_src, hH_src, y₁, δ₁, hδ₁, hBall₁_int, hBall₁_src⟩ :=
      hBallCover (interior (polyCellSet K)) isOpen_interior (hPart_ref.1 K hK)
        id continuousOn_id cells_F
        (fun u hu => by
          have hu_cube : u ∈ closedCube3 1 := hK_sub_cube (interior_subset hu)
          rw [hPart_F.2.2] at hu_cube
          exact hu_cube)
    have hBall₁_K : Metric.ball y₁ δ₁ ⊆ polyCellSet K :=
      Set.Subset.trans hBall₁_int interior_subset
    have hK_sub_src : polyCellSet K ⊆ polyCellSet H_src := by
      intro z hz p hp
      have hp_all : p ∈ allPlanes :=
        List.mem_append_left _ (List.mem_flatten.mpr ⟨H_src, hH_src, hp⟩)
      exact hBallToCell K y₁ δ₁ hδ₁ hBall₁_K p
        (fun u hu => hBall₁_src u hu p hp)
        (hK_planes p hp_all) z hz
    obtain ⟨H_tgt, hH_tgt, y₂, δ₂, hδ₂, hBall₂_sub₁, hBall₂_tgt⟩ :=
      hBallCover (Metric.ball y₁ δ₁) Metric.isOpen_ball ⟨y₁, Metric.mem_ball_self hδ₁⟩
        Φ (hCont_Φ.mono (Set.Subset.trans hBall₁_K hK_sub_W)) cells_F
        (fun u hu => by
          have hu_W : u ∈ W := hK_sub_W (hBall₁_K hu)
          have hΦ_cube : Φ u ∈ closedCube3 1 := hP1_sub (hMaps_Φ hu_W)
          rw [hPart_F.2.2] at hΦ_cube
          exact hΦ_cube)
    have hBall₂_K : Metric.ball y₂ δ₂ ⊆ polyCellSet K :=
      Set.Subset.trans hBall₂_sub₁ hBall₁_K
    have hy₂_mem_ball : y₂ ∈ Metric.ball y₂ δ₂ := Metric.mem_ball_self hδ₂
    have hy₂_K : y₂ ∈ polyCellSet K := hBall₂_K hy₂_mem_ball
    have hy₂_W : y₂ ∈ W := hK_sub_W hy₂_K
    have hFy₂_src : F y₂ ∈ simplexCarrier V.n (tetFinset (t_of H_src hH_src)) :=
      (ht_spec H_src hH_src).2 ⟨y₂, hK_sub_src hy₂_K, rfl⟩
    have hFy₂_tgt : F y₂ ∈ simplexCarrier V.n (tetFinset (t_of H_tgt hH_tgt)) := by
      rw [← hFEq_Φ y₂ hy₂_W]
      exact (ht_spec H_tgt hH_tgt).2 ⟨Φ y₂, hBall₂_tgt y₂ hy₂_mem_ball, rfl⟩
    have hExists_w : ∃ w : Fin V.n, 0 < F y₂ w := by
      by_contra hAllLe
      push_neg at hAllLe
      have hsum_le : ∑ i : Fin V.n, F y₂ i ≤ 0 :=
        Finset.sum_nonpos (fun i _ => hAllLe i)
      have hsum_eq : ∑ i : Fin V.n, F y₂ i = 1 := hFy₂_src.2.1
      linarith
    obtain ⟨w_star, hw_pos⟩ := hExists_w
    have hw_src : w_star ∈ tetFinset (t_of H_src hH_src) := by
      by_contra hnot
      have := hFy₂_src.2.2 w_star hnot
      linarith
    have hw_tgt : w_star ∈ tetFinset (t_of H_tgt hH_tgt) := by
      by_contra hnot
      have := hFy₂_tgt.2.2 w_star hnot
      linarith
    let M_aff : R3 →ᵃ[ℝ] R3 := getM H_src H_tgt w_star
    have hM_eq_comp : ∃ (h₁ : H_src ∈ cells_F) (h₂ : H_tgt ∈ cells_F)
        (hv₂ : w_star ∈ tetFinset (t_of H_tgt h₂)),
        M_aff = (Classical.choose (hL_inv_exists H_tgt h₂ w_star hv₂)).comp (L_of H_src h₁ w_star) := by
      have hex : ∃ (h₁ : H_src ∈ cells_F) (h₂ : H_tgt ∈ cells_F),
          w_star ∈ tetFinset (t_of H_src h₁) ∧ w_star ∈ tetFinset (t_of H_tgt h₂) :=
        ⟨hH_src, hH_tgt, hw_src, hw_tgt⟩
      dsimp only [M_aff, getM]
      rw [dif_pos hex]
      exact ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.2, rfl⟩
    obtain ⟨h₁_M, h₂_M, hv₂_M, hM_def⟩ := hM_eq_comp
    have hBall₂_eq_M : ∀ u ∈ Metric.ball y₂ δ₂, Φ u = M_aff u := by
      intro u hu
      have hu_K : u ∈ polyCellSet K := hBall₂_K hu
      have hu_W : u ∈ W := hK_sub_W hu_K
      have hu_src : u ∈ polyCellSet H_src := hK_sub_src hu_K
      have hu_tgt : Φ u ∈ polyCellSet H_tgt := hBall₂_tgt u hu
      have hL_eq : L_of H_tgt h₂_M w_star (Φ u) = L_of H_src h₁_M w_star u := by
        change V.starGeom w_star (A_of H_tgt h₂_M (Φ u)) = V.starGeom w_star (A_of H_src h₁_M u)
        rw [← hA_spec H_tgt h₂_M hu_tgt, ← hA_spec H_src h₁_M hu_src, hFEq_Φ u hu_W]
      rw [hM_def]
      dsimp only [AffineMap.comp_apply]
      rw [← hL_eq]
      exact (Classical.choose_spec (hL_inv_exists H_tgt h₂_M w_star hv₂_M) (Φ u)).symm
    have hK_maps_tgt : ∀ z ∈ polyCellSet K, M_aff z ∈ polyCellSet H_tgt := by
      intro z hz q hq
      let q' : R3 × ℝ := pullbackPlane3 M_aff q
      have hq'_all : q' ∈ allPlanes := by
        refine List.mem_append_right _ ?_
        refine List.mem_flatMap.mpr ⟨H_src, hH_src, ?_⟩
        refine List.mem_flatMap.mpr ⟨H_tgt, hH_tgt, ?_⟩
        refine List.mem_flatMap.mpr ⟨w_star, List.mem_finRange w_star, ?_⟩
        exact List.mem_map.mpr ⟨q, hq, rfl⟩
      have hOnBall : ∀ u ∈ Metric.ball y₂ δ₂, inner ℝ q'.1 u ≤ q'.2 := by
        intro u hu
        rw [hPullbackIff, ← hBall₂_eq_M u hu]
        exact hBall₂_tgt u hu q hq
      have hOnK := hBallToCell K y₂ δ₂ hδ₂ hBall₂_K q' hOnBall (hK_planes q' hq'_all) z hz
      exact (hPullbackIff M_aff q z).mp hOnK
    have hAffEqGlobal : (A_of H_tgt hH_tgt).comp M_aff = A_of H_src hH_src := by
      let G₁ : R3 →ᵃ[ℝ] (Fin V.n → ℝ) := (A_of H_tgt hH_tgt).comp M_aff
      let G₂ : R3 →ᵃ[ℝ] (Fin V.n → ℝ) := A_of H_src hH_src
      have hG_ball : ∀ u ∈ Metric.ball y₂ δ₂, G₁ u = G₂ u := by
        intro u hu
        have hu_K : u ∈ polyCellSet K := hBall₂_K hu
        have hu_W : u ∈ W := hK_sub_W hu_K
        dsimp only [G₁, G₂, AffineMap.comp_apply]
        rw [← hBall₂_eq_M u hu, ← hA_spec H_tgt hH_tgt (hBall₂_tgt u hu),
            ← hA_spec H_src hH_src (hK_sub_src hu_K), hFEq_Φ u hu_W]
      have hG_y₂ : G₁ y₂ = G₂ y₂ := hG_ball y₂ hy₂_mem_ball
      have hG_lin : ∀ d : R3, G₁.linear d = G₂.linear d := by
        intro d
        by_cases hd0 : d = 0
        · rw [hd0, map_zero, map_zero]
        · have hd_norm : 0 < ‖d‖ := norm_pos_iff.mpr hd0
          let s : ℝ := δ₂ / (2 * ‖d‖)
          have hs_pos : 0 < s := div_pos hδ₂ (by linarith)
          let u : R3 := (s • d) +ᵥ y₂
          have hu_ball : u ∈ Metric.ball y₂ δ₂ := by
            rw [Metric.mem_ball, dist_eq_norm]
            change ‖(s • d + y₂) - y₂‖ < δ₂
            rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
            dsimp only [s]
            have : δ₂ / (2 * ‖d‖) * ‖d‖ = δ₂ / 2 := by field_simp [ne_of_gt hd_norm]
            linarith
          have hEq_u := hG_ball u hu_ball
          dsimp only [u] at hEq_u
          rw [AffineMap.map_vadd, AffineMap.map_vadd, hG_y₂] at hEq_u
          have hsd_eq : G₁.linear (s • d) = G₂.linear (s • d) := add_right_cancel hEq_u
          rw [map_smul, map_smul] at hsd_eq
          exact smul_right_injective _ (ne_of_gt hs_pos) hsd_eq
      ext x i
      have hx1 := AffineMap.map_vadd G₁ y₂ (x - y₂)
      have hx2 := AffineMap.map_vadd G₂ y₂ (x - y₂)
      have hvadd : (x - y₂) +ᵥ y₂ = x := sub_add_cancel x y₂
      rw [hvadd] at hx1 hx2
      change (G₁ x) i = (G₂ x) i
      rw [hx1, hx2, hG_lin (x - y₂), hG_y₂]
    have hTgt_sub_cube : polyCellSet H_tgt ⊆ closedCube3 1 := by
      intro x hx; rw [hPart_F.2.2]; exact ⟨H_tgt, hH_tgt, hx⟩
    refine ⟨M_aff, ?_⟩
    intro z hz
    let γ : ℝ → R3 := fun t => (1 - t) • y₂ + t • z
    have hCont_γ : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ_in_K : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ polyCellSet K := by
      intro t ⟨ht0, ht1⟩
      exact hConvCell K hy₂_K hz (by linarith) ht0 (by ring)
    let g : ℝ → ℝ := fun t => ‖Φ (γ t) - M_aff (γ t)‖
    have hCont_M : Continuous M_aff := AffineMap.continuous_of_finiteDimensional M_aff
    have hCont_g : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
      have hCont_Φγ : ContinuousOn (fun t => Φ (γ t)) (Set.Icc (0 : ℝ) 1) :=
        hCont_Φ.comp hCont_γ.continuousOn (fun t ht => hK_sub_W (hγ_in_K t ht))
      exact (hCont_Φγ.sub (hCont_M.comp hCont_γ).continuousOn).norm
    have hg0 : g 0 = 0 := by
      dsimp only [g, γ]
      simp only [sub_zero, one_smul, zero_smul, add_zero]
      rw [hBall₂_eq_M y₂ hy₂_mem_ball, sub_self, norm_zero]
    have hClopenStep : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t < r_loc → Φ (γ t) = M_aff (γ t) := by
      intro t ht hlt
      have hγK : γ t ∈ polyCellSet K := hγ_in_K t ht
      have hγW : γ t ∈ W := hK_sub_W hγK
      have hΦ_cube : Φ (γ t) ∈ closedCube3 1 := hP1_sub (hMaps_Φ hγW)
      have hM_cube : M_aff (γ t) ∈ closedCube3 1 := hTgt_sub_cube (hK_maps_tgt (γ t) hγK)
      have hF_eq : F (Φ (γ t)) = F (M_aff (γ t)) := by
        rw [hFEq_Φ (γ t) hγW, hA_spec H_src hH_src (hK_sub_src hγK),
            hA_spec H_tgt hH_tgt (hK_maps_tgt (γ t) hγK)]
        exact (congrFun (congrArg DFunLike.coe hAffEqGlobal) (γ t)).symm
      exact hLocInj_F (Φ (γ t)) hΦ_cube (M_aff (γ t)) hM_cube hlt hF_eq
    have hImgUnion : g '' Set.Icc (0 : ℝ) 1 ⊆ Set.Iio (r_loc / 2) ∪ Set.Ioi (r_loc / 2) := by
      rintro _ ⟨t, ht, rfl⟩
      by_cases hlt : g t < r_loc
      · left
        change g t < r_loc / 2
        have heq := hClopenStep t ht hlt
        dsimp only [g]
        rw [heq, sub_self, norm_zero]
        exact half_pos hr_loc
      · right
        change r_loc / 2 < g t
        linarith
    have hInterNe : (g '' Set.Icc (0 : ℝ) 1 ∩ Set.Iio (r_loc / 2)).Nonempty := by
      refine ⟨g 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
      rw [hg0]
      exact half_pos hr_loc
    have hDisjI : Disjoint (Set.Iio (r_loc / 2)) (Set.Ioi (r_loc / 2)) := by
      rw [Set.disjoint_left]
      intro v hv1 hv2
      change v < r_loc / 2 at hv1
      change r_loc / 2 < v at hv2
      linarith
    have hSubLeft : g '' Set.Icc (0 : ℝ) 1 ⊆ Set.Iio (r_loc / 2) :=
      (isPreconnected_Icc.image g hCont_g).subset_left_of_subset_union
        isOpen_Iio isOpen_Ioi hDisjI hImgUnion hInterNe
    have hg1_lt : g 1 < r_loc := by
      have h1 : g 1 < r_loc / 2 := hSubLeft ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      linarith
    have heq1 := hClopenStep 1 ⟨zero_le_one, le_rfl⟩ hg1_lt
    dsimp only [γ] at heq1
    simpa using heq1
  have h_s3 : ∀ (C₂ : List (ℝ × ℝ)) (r_rim : ℝ),
      IsSimplePoly2D C₂ → C₂.Nodup →
      IsCompact (jordanDisk2D C₂) → IsOpen (jordanInt2D C₂) →
      0 < r_rim →
      ∃ (C₂_rim : List (ℝ × ℝ)) (collarTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        IsSimplePoly2D C₂_rim ∧
        IsCompact (jordanDisk2D C₂_rim) ∧
        IsOpen (jordanInt2D C₂_rim) ∧
        jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim ∧
        (∀ q ∈ jordanDisk2D C₂_rim, ∃ q₂ ∈ jordanDisk2D C₂, ‖mkCubePt q 0 - mkCubePt q₂ 0‖ < r_rim) ∧
        (∀ q ∈ jordanDisk2D C₂_rim \ jordanInt2D C₂, ∃ q₂ ∈ polyEdgeSet2D C₂,
          ‖mkCubePt q 0 - mkCubePt q₂ 0‖ < r_rim) ∧
        ((jordanDisk2D C₂_rim \ jordanInt2D C₂) \ polyEdgeSet2D C₂).Nonempty ∧
        IsPreconnected ((jordanDisk2D C₂_rim \ jordanInt2D C₂) \ polyEdgeSet2D C₂) ∧
        jordanDisk2D C₂_rim \ jordanInt2D C₂ = (⋃ T ∈ collarTris, triHull2D T) ∧
        (∀ T ∈ collarTris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
        (∀ i j : Fin collarTris.length, i ≠ j →
          Disjoint (triInt2D (collarTris[i.val]'i.isLt)) (triInt2D (collarTris[j.val]'j.isLt))) := by
    classical
    intro C₂ r_rim hSimp_C2 hNodup_C2 hComp_C2 _hOpen_C2 hr_rim
    let hWind : WindingEngineSpec := w_ray_engine_and_triangle
    have hMk0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := by
      intro p z; simp [mkCubePt, BraidClosure.mkR3]
    have hMk1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := by
      intro p z; simp [mkCubePt, BraidClosure.mkR3]
    have hMk2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := by
      intro p z; simp [mkCubePt, BraidClosure.mkR3]
    have hCont_mk0 : Continuous (fun p : ℝ × ℝ => mkCubePt p 0) := by
      change Continuous ((WithLp.toLp 2) ∘ fun p : ℝ × ℝ =>
        fun i : Fin 3 => if i.val = 0 then p.1 else if i.val = 1 then p.2 else (0 : ℝ))
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
      · exact continuous_const
    have hMk_inj0 : ∀ {p q : ℝ × ℝ}, mkCubePt p 0 = mkCubePt q 0 → p = q := by
      intro p q hEq
      have h0 := congrArg (fun x : R3 => x 0) hEq
      have h1 := congrArg (fun x : R3 => x 1) hEq
      rw [hMk0, hMk0] at h0; rw [hMk1, hMk1] at h1
      exact Prod.ext h0 h1
    have hMkSub0 : ∀ p q : ℝ × ℝ, mkCubePt p 0 - mkCubePt q 0 = mkCubePt (p - q) 0 := by
      intro p q; ext i; fin_cases i <;> simp [PiLp.sub_apply, hMk0, hMk1, hMk2]
    have hMkAdd0 : ∀ p q : ℝ × ℝ, mkCubePt (p + q) 0 = mkCubePt p 0 + mkCubePt q 0 := by
      intro p q; ext i; fin_cases i <;> simp [PiLp.add_apply, hMk0, hMk1, hMk2]
    have hMkSmul0 : ∀ (c : ℝ) (p : ℝ × ℝ), mkCubePt (c • p) 0 = c • mkCubePt p 0 := by
      intro c p; ext i; fin_cases i <;> simp [PiLp.smul_apply, hMk0, hMk1, hMk2]
    have hNormMk0_sq : ∀ v : ℝ × ℝ, ‖mkCubePt v 0‖ ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
      intro v
      have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (mkCubePt v 0)
      rw [Fin.sum_univ_three] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      change ‖mkCubePt v 0‖ ^ 2 = ((mkCubePt v 0) 0) ^ 2 + ((mkCubePt v 0) 1) ^ 2 + ((mkCubePt v 0) 2) ^ 2 at h
      rw [hMk0, hMk1, hMk2] at h
      linarith
    have hWRaySum : ∀ (L : List (ℝ × ℝ)) (x : ℝ × ℝ),
        wRay L x = ∑ i : Fin L.length,
          edgeCrossInt (L[i.val]'i.isLt)
            (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x := by
      intro L x
      unfold wRay
      exact (Fin.sum_univ_def _).symm
    have hOrientNorm : ∃ Q : List (ℝ × ℝ),
        IsSimplePoly2D Q ∧ Q.Nodup ∧
        polyEdgeSet2D Q = polyEdgeSet2D C₂ ∧
        jordanInt2D Q = jordanInt2D C₂ ∧
        jordanDisk2D Q = jordanDisk2D C₂ ∧
        (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Q →
          (x ∈ jordanDisk2D Q ↔ wRay Q x = 1) ∧ (wRay Q x = 0 ∨ wRay Q x = 1)) := by
      obtain ⟨ε, tris₀, hTri, _⟩ :=
        meisters_polygon_triangulation_and_parabola_homeo hWind C₂ hSimp_C2
      obtain ⟨hε, _, _, _, hOff_C2, _⟩ := hTri
      let m : ℕ := C₂.length
      have hm3 : 3 ≤ m := hSimp_C2.1
      have hm0 : 0 < m := by omega
      have hModSuccInj : ∀ {a b : ℕ}, a < m → b < m → (a + 1) % m = (b + 1) % m → a = b := by
        intro a b ha hb heq
        by_cases ha1 : a + 1 = m <;> by_cases hb1 : b + 1 = m
        · omega
        · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
      let revIdx : Fin m → Fin m := fun k => ⟨(2 * m - 2 - k.val) % m, Nat.mod_lt _ hm0⟩
      have hRevSpec : ∀ k : Fin m,
          ((revIdx k).val + 1) % m = m - 1 - k.val ∧
          (k.val < m - 1 → (revIdx k).val = m - 2 - k.val) ∧
          (k.val = m - 1 → (revIdx k).val = m - 1) := by
        intro k
        have hk_lt : k.val < m := k.isLt
        by_cases hk_last : k.val = m - 1
        · have hval : (revIdx k).val = m - 1 := by
            dsimp only [revIdx]
            have hsub : 2 * m - 2 - k.val = m - 1 := by omega
            rw [hsub, Nat.mod_eq_of_lt (by omega)]
          refine ⟨?_, fun hlt => absurd hk_last (ne_of_lt hlt), fun _ => hval⟩
          rw [hval, hk_last]
          have h1 : m - 1 + 1 = m := by omega
          rw [h1, Nat.mod_self]; omega
        · have hk_lt1 : k.val < m - 1 := by omega
          have hval : (revIdx k).val = m - 2 - k.val := by
            dsimp only [revIdx]
            have hsub : 2 * m - 2 - k.val = (m - 2 - k.val) + m := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          refine ⟨?_, fun _ => hval, fun heq => absurd heq hk_last⟩
          rw [hval]
          have h1 : m - 2 - k.val + 1 = m - 1 - k.val := by omega
          rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hRevInvol : Function.Involutive revIdx := by
        intro k
        apply Fin.ext
        obtain ⟨_, hlt_k, heq_k⟩ := hRevSpec k
        by_cases hk_last : k.val = m - 1
        · have hr := heq_k hk_last
          have hr2 := (hRevSpec (revIdx k)).2.2 hr
          omega
        · have hk_lt1 : k.val < m - 1 := by omega
          have hr := hlt_k hk_lt1
          have hr_lt1 : (revIdx k).val < m - 1 := by omega
          have hr2 := (hRevSpec (revIdx k)).2.1 hr_lt1
          omega
      have hRevGet0 : ∀ (k : Fin m) (hk : k.val < C₂.reverse.length),
          C₂.reverse[k.val]'hk = C₂[((revIdx k).val + 1) % m]'(Nat.mod_lt _ hm0) := by
        intro k hk
        rw [List.getElem_reverse]
        congr 1
        exact ((hRevSpec k).1).symm
      have hRevGet1 : ∀ (k : Fin m) (hk1 : (k.val + 1) % C₂.reverse.length < C₂.reverse.length),
          C₂.reverse[(k.val + 1) % C₂.reverse.length]'hk1 = C₂[(revIdx k).val]'(revIdx k).isLt := by
        intro k hk1
        rw [List.getElem_reverse]
        congr 1
        have hlen : C₂.reverse.length = m := List.length_reverse
        rw [hlen]
        change m - 1 - (k.val + 1) % m = (revIdx k).val
        obtain ⟨_, hlt_k, heq_k⟩ := hRevSpec k
        by_cases hk_last : k.val = m - 1
        · rw [heq_k hk_last, hk_last]
          have h1 : m - 1 + 1 = m := by omega
          rw [h1, Nat.mod_self]; omega
        · have hk_lt1 : k.val < m - 1 := by omega
          rw [hlt_k hk_lt1, Nat.mod_eq_of_lt (by omega)]; omega
      have hRevNext : ∀ k : Fin m,
          let k1 : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ hm0⟩
          ((revIdx k1).val + 1) % m = (revIdx k).val := by
        intro k k1
        rw [(hRevSpec k1).1]
        dsimp only [k1]
        obtain ⟨_, hlt_k, heq_k⟩ := hRevSpec k
        by_cases hk_last : k.val = m - 1
        · rw [heq_k hk_last, hk_last]
          have h1 : m - 1 + 1 = m := by omega
          rw [h1, Nat.mod_self]; omega
        · have hk_lt1 : k.val < m - 1 := by omega
          rw [hlt_k hk_lt1, Nat.mod_eq_of_lt (by omega)]; omega
      have hEdgeRev : polyEdgeSet2D C₂.reverse = polyEdgeSet2D C₂ := by
        ext p
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        have hlen : C₂.reverse.length = m := List.length_reverse
        constructor
        · rintro ⟨i, hp⟩
          let k : Fin m := ⟨i.val, hlen ▸ i.isLt⟩
          rw [hRevGet0 k i.isLt, hRevGet1 k _] at hp
          rw [segment_symm ℝ] at hp
          exact ⟨revIdx k, hp⟩
        · rintro ⟨j, hp⟩
          let k : Fin m := revIdx j
          have hk_rev : revIdx k = j := hRevInvol j
          refine ⟨⟨k.val, hlen.symm ▸ k.isLt⟩, ?_⟩
          rw [hRevGet0 k _, hRevGet1 k _, hk_rev, segment_symm ℝ]
          exact hp
      have hSimpRev : IsSimplePoly2D C₂.reverse := by
        have hlen : C₂.reverse.length = m := List.length_reverse
        refine ⟨by rw [hlen]; exact hm3, ?_, ?_, ?_⟩
        · intro i
          let k : Fin m := ⟨i.val, hlen ▸ i.isLt⟩
          rw [hRevGet0 k i.isLt, hRevGet1 k _]
          exact (hSimp_C2.2.1 (revIdx k)).symm
        · intro i
          let iv : ℕ := i.val
          let k : Fin m := ⟨iv, hlen ▸ i.isLt⟩
          let k1 : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ hm0⟩
          have hi2_eq : (iv + 2) % C₂.reverse.length = (k1.val + 1) % C₂.reverse.length := by
            rw [hlen]
            dsimp only [k1, k]
            have : iv + 2 = (iv + 1) + 1 := by omega
            rw [this, ← Nat.mod_add_mod]
          have hg0 : C₂.reverse[i.val]'i.isLt = C₂[((revIdx k).val + 1) % m]'(Nat.mod_lt _ hm0) :=
            hRevGet0 k i.isLt
          have hg1 : C₂.reverse[(i.val + 1) % C₂.reverse.length]'(Nat.mod_lt _ (by rw [hlen]; exact hm0)) =
              C₂[(revIdx k).val]'(revIdx k).isLt :=
            hRevGet1 k (Nat.mod_lt _ (by rw [hlen]; exact hm0))
          have hg2 : C₂.reverse[(i.val + 2) % C₂.reverse.length]'(Nat.mod_lt _ (by rw [hlen]; exact hm0)) =
              C₂[(revIdx k1).val]'(revIdx k1).isLt := by
            have hsub := hRevGet1 k1 (Nat.mod_lt _ (by rw [hlen]; exact hm0))
            simpa only [iv, hi2_eq] using hsub
          rw [hg0, hg1, hg2,
              segment_symm ℝ (C₂[((revIdx k).val + 1) % m]'_) (C₂[(revIdx k).val]'_),
              segment_symm ℝ (C₂[(revIdx k).val]'_) (C₂[(revIdx k1).val]'_),
              Set.inter_comm]
          have hstep1 : ((revIdx k1).val + 1) % m = (revIdx k).val := hRevNext k
          have hstep2 : ((revIdx k1).val + 2) % m = ((revIdx k).val + 1) % m := by
            have : (revIdx k1).val + 2 = ((revIdx k1).val + 1) + 1 := by omega
            rw [this, ← Nat.mod_add_mod, hstep1]
          have hadj := hSimp_C2.2.2.1 (revIdx k1)
          dsimp only [m] at hstep1 hstep2 ⊢
          simpa only [hstep1, hstep2] using hadj
        · intro i j hij hij1 hji1
          let iv : ℕ := i.val
          let jv : ℕ := j.val
          let ki : Fin m := ⟨iv, hlen ▸ i.isLt⟩
          let kj : Fin m := ⟨jv, hlen ▸ j.isLt⟩
          rw [hRevGet0 ki i.isLt, hRevGet1 ki _, hRevGet0 kj j.isLt, hRevGet1 kj _,
              segment_symm ℝ (C₂[((revIdx ki).val + 1) % m]'_) _,
              segment_symm ℝ (C₂[((revIdx kj).val + 1) % m]'_) _]
          dsimp only [m]
          refine hSimp_C2.2.2.2 (revIdx ki) (revIdx kj) ?_ ?_ ?_
          · intro heq
            have hki_kj : ki = kj := by rw [← hRevInvol ki, ← hRevInvol kj, Fin.ext heq]
            exact hij (congrArg (fun u : Fin m => u.val) hki_kj)
          · intro heq
            let kj1 : Fin m := ⟨(kj.val + 1) % m, Nat.mod_lt _ hm0⟩
            have hstep := hRevNext kj
            rw [← heq] at hstep
            have hrev_eq : (revIdx ki).val = (revIdx kj1).val :=
              hModSuccInj (revIdx ki).isLt (revIdx kj1).isLt hstep.symm
            have hki_eq : ki = kj1 := by
              rw [← hRevInvol ki, ← hRevInvol kj1, Fin.ext hrev_eq]
            have hmod_eq : (jv + 1) % C₂.reverse.length = iv := by
              rw [hlen]; exact (congrArg (fun u : Fin m => u.val) hki_eq).symm
            exact hji1 hmod_eq
          · intro heq
            let ki1 : Fin m := ⟨(ki.val + 1) % m, Nat.mod_lt _ hm0⟩
            have hstep := hRevNext ki
            rw [← heq] at hstep
            have hrev_eq : (revIdx kj).val = (revIdx ki1).val :=
              hModSuccInj (revIdx kj).isLt (revIdx ki1).isLt hstep.symm
            have hkj_eq : kj = ki1 := by
              rw [← hRevInvol kj, ← hRevInvol ki1, Fin.ext hrev_eq]
            have hmod_eq : (iv + 1) % C₂.reverse.length = jv := by
              rw [hlen]; exact (congrArg (fun u : Fin m => u.val) hkj_eq).symm
            exact hij1 hmod_eq
      have hWRayRev : ∀ x : ℝ × ℝ, wRay C₂.reverse x = -wRay C₂ x := by
        intro x
        rw [hWRaySum C₂.reverse x, hWRaySum C₂ x]
        have hlen : C₂.reverse.length = m := List.length_reverse
        let eLen : Fin m ≃ Fin C₂.reverse.length :=
          ⟨fun k => ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hlen.symm⟩,
           fun i => ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen⟩,
           fun _ => rfl, fun _ => rfl⟩
        rw [← Equiv.sum_comp eLen]
        have hterm : ∀ k : Fin m,
            edgeCrossInt (C₂.reverse[(eLen k).val]'(eLen k).isLt)
              (C₂.reverse[((eLen k).val + 1) % C₂.reverse.length]'(Nat.mod_lt _ (by rw [hlen]; exact hm0))) x =
            -edgeCrossInt (C₂[(revIdx k).val]'(revIdx k).isLt)
              (C₂[((revIdx k).val + 1) % m]'(Nat.mod_lt _ hm0)) x := by
          intro k
          simp only [eLen, Equiv.coe_fn_mk]
          rw [hRevGet0 k _, hRevGet1 k _]
          exact hWind.1 _ _ x
        simp only [hterm, Finset.sum_neg_distrib]
        congr 1
        let σ : Equiv.Perm (Fin m) := Function.Involutive.toPerm revIdx hRevInvol
        exact Equiv.Perm.sum_comp σ Finset.univ
          (fun j : Fin m => edgeCrossInt (C₂[j.val]'j.isLt) (C₂[(j.val + 1) % m]'(Nat.mod_lt _ hm0)) x)
          (fun _ _ => Finset.mem_univ _)
      rcases hε with rfl | rfl
      · refine ⟨C₂, hSimp_C2, hNodup_C2, rfl, rfl, rfl, ?_⟩
        intro x hx
        obtain ⟨_, hor⟩ := hOff_C2 x hx
        refine ⟨⟨?_, ?_⟩, hor⟩
        · rintro (hx_e | ⟨_, hne0⟩)
          · exact absurd hx_e hx
          · rcases hor with h0 | h1
            · exact absurd h0 hne0
            · exact h1
        · intro h1
          exact Or.inr ⟨hx, by omega⟩
      · refine ⟨C₂.reverse, hSimpRev, List.nodup_reverse.mpr hNodup_C2, hEdgeRev, ?_, ?_, ?_⟩
        · ext x
          simp only [jordanInt2D, hEdgeRev, hWRayRev, ne_eq, neg_eq_zero]
        · simp only [jordanDisk2D, hEdgeRev]
          congr 1
          ext x
          simp only [jordanInt2D, hEdgeRev, hWRayRev, ne_eq, neg_eq_zero]
        · intro x hx
          rw [hEdgeRev] at hx
          obtain ⟨_, hor⟩ := hOff_C2 x hx
          have hor' : wRay C₂.reverse x = 0 ∨ wRay C₂.reverse x = 1 := by
            rw [hWRayRev]
            rcases hor with h0 | hm1
            · left; omega
            · right; omega
          refine ⟨⟨?_, ?_⟩, hor'⟩
          · rintro (hx_e | ⟨_, hne0⟩)
            · rw [hEdgeRev] at hx_e; exact absurd hx_e hx
            · rcases hor' with h0 | h1
              · exact absurd h0 hne0
              · exact h1
          · intro h1
            exact Or.inr ⟨by rwa [hEdgeRev], by omega⟩
    obtain ⟨Q, hSimp_Q, _hNodup_Q, hEdge_Q, hInt_Q, hDisk_Q, hOff_Q⟩ := hOrientNorm
    have hTriCombo : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
        p ∈ triHull2D T ↔
          ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
            p = α • T.1 + β • T.2.1 + γ • T.2.2 := by
      rintro ⟨A, B, C⟩ p
      constructor
      · intro hp
        let S : Set (ℝ × ℝ) := {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          q = α • A + β • B + γ • C}
        have hConvS : Convex ℝ S := by
          rintro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, rfl⟩ y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, rfl⟩
            a b ha hb hab
          refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
            add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hb hα₂),
            add_nonneg (mul_nonneg ha hβ₁) (mul_nonneg hb hβ₂),
            add_nonneg (mul_nonneg ha hγ₁) (mul_nonneg hb hγ₂),
            by linear_combination a * hs₁ + b * hs₂ + hab, ?_⟩
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        have hSubS : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
          intro q hq
          rcases hq with rfl | rfl | rfl
          · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
          · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
          · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
        exact convexHull_min hSubS hConvS hp
      · rintro ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
        have hA : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
        have hB : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
        have hC : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
        have hConv : Convex ℝ (triHull2D (A, B, C)) := convex_convexHull ℝ _
        by_cases hbc : β + γ = 0
        · have hb0 : β = 0 := by linarith
          have hc0 : γ = 0 := by linarith
          have ha1 : α = 1 := by linarith
          rw [ha1, hb0, hc0]; simpa using hA
        · have hbc_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
          have hbc_ne : β + γ ≠ 0 := ne_of_gt hbc_pos
          let q := (β / (β + γ)) • B + (γ / (β + γ)) • C
          have hq : q ∈ triHull2D (A, B, C) :=
            hConv hB hC (div_nonneg hβ (le_of_lt hbc_pos)) (div_nonneg hγ (le_of_lt hbc_pos))
              (by field_simp [hbc_ne])
          have hEq : α • A + β • B + γ • C = α • A + (β + γ) • q := by
            dsimp only [q]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc_ne,
                mul_div_cancel₀ _ hbc_ne, add_assoc]
          rw [hEq]
          exact hConv hA hq hα (le_of_lt hbc_pos) (by linarith)
    have hBaryUniq : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        ∀ (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ),
          α₁ + β₁ + γ₁ = 1 → α₂ + β₂ + γ₂ = 1 →
          α₁ • T.1 + β₁ • T.2.1 + γ₁ • T.2.2 = α₂ • T.1 + β₂ • T.2.1 + γ₂ • T.2.2 →
          α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ := by
      rintro ⟨A, B, C⟩ hD α₁ β₁ γ₁ α₂ β₂ γ₂ hs₁ hs₂ hEq
      dsimp only at hD hEq
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      have hα₁ : α₁ = 1 - β₁ - γ₁ := by linarith
      have hα₂ : α₂ = 1 - β₂ - γ₂ := by linarith
      have hβ_mul : (β₁ - β₂) * det2D (B - A) (C - A) = 0 := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]
        rw [hα₁, hα₂] at h1 h2
        linear_combination (C.2 - A.2) * h1 - (C.1 - A.1) * h2
      have hγ_mul : (γ₁ - γ₂) * det2D (B - A) (C - A) = 0 := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]
        rw [hα₁, hα₂] at h1 h2
        linear_combination -(B.2 - A.2) * h1 + (B.1 - A.1) * h2
      have hβ : β₁ = β₂ := sub_eq_zero.mp ((mul_eq_zero.mp hβ_mul).resolve_right (ne_of_gt hD))
      have hγ : γ₁ = γ₂ := sub_eq_zero.mp ((mul_eq_zero.mp hγ_mul).resolve_right (ne_of_gt hD))
      exact ⟨by linarith, hβ, hγ⟩
    have hTriIntIff : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        ∀ p : ℝ × ℝ, p ∈ triInt2D T ↔
          ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
            p = α • T.1 + β • T.2.1 + γ • T.2.2 := by
      rintro ⟨A, B, C⟩ hD p
      constructor
      · rintro ⟨hp_hull, hp_not_edge⟩
        obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (A, B, C) p).mp hp_hull
        refine ⟨α, β, γ, ?_, ?_, ?_, hs, rfl⟩
        · rcases lt_or_eq_of_le hα with hpos | rfl
          · exact hpos
          · exfalso; apply hp_not_edge; left; right
            exact ⟨β, γ, hβ, hγ, by linarith, by simp⟩
        · rcases lt_or_eq_of_le hβ with hpos | rfl
          · exact hpos
          · exfalso; apply hp_not_edge; right
            exact ⟨γ, α, hγ, hα, by linarith, by simp [add_comm]⟩
        · rcases lt_or_eq_of_le hγ with hpos | rfl
          · exact hpos
          · exfalso; apply hp_not_edge; left; left
            exact ⟨α, β, hα, hβ, by linarith, by simp⟩
      · rintro ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
        refine ⟨(hTriCombo (A, B, C) _).mpr ⟨α, β, γ, le_of_lt hα, le_of_lt hβ, le_of_lt hγ, hs, rfl⟩, ?_⟩
        rintro ((⟨a, b, _, _, hab, heq⟩ | ⟨b, c, _, _, hbc, heq⟩) | ⟨c, a, _, _, hca, heq⟩)
        · have hu := hBaryUniq (A, B, C) hD α β γ a b 0 hs (by linarith) (by simpa using heq.symm)
          linarith [hu.2.2]
        · have hu := hBaryUniq (A, B, C) hD α β γ 0 b c hs (by linarith) (by simpa using heq.symm)
          linarith [hu.1]
        · have heq' : α • A + β • B + γ • C = a • A + (0 : ℝ) • B + c • C := by
            dsimp at heq; rw [← heq]; simp [add_comm]
          have hu := hBaryUniq (A, B, C) hD α β γ a 0 c hs (by linarith) heq'
          linarith [hu.2.1]
    have hDotCombo : ∀ (w P₀ A B C : ℝ × ℝ) (α β γ : ℝ), α + β + γ = 1 →
        dot2D w ((α • A + β • B + γ • C) - P₀) =
          α * dot2D w (A - P₀) + β * dot2D w (B - P₀) + γ * dot2D w (C - P₀) := by
      intro w P₀ A B C α β γ hs
      have hα : α = 1 - β - γ := by linarith
      rw [hα]
      simp only [dot2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hDetCombo : ∀ (w P₀ A B C : ℝ × ℝ) (α β γ : ℝ), α + β + γ = 1 →
        det2D w ((α • A + β • B + γ • C) - P₀) =
          α * det2D w (A - P₀) + β * det2D w (B - P₀) + γ * det2D w (C - P₀) := by
      intro w P₀ A B C α β γ hs
      have hα : α = 1 - β - γ := by linarith
      rw [hα]
      simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    let n : ℕ := Q.length
    have hn3 : 3 ≤ n := hSimp_Q.1
    have hn0 : 0 < n := by omega
    let nxt : Fin n → Fin n := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ hn0⟩
    let prv : Fin n → Fin n := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn0⟩
    have hNxtPrv : ∀ i : Fin n, nxt (prv i) = i := by
      intro i; apply Fin.ext; dsimp only [nxt, prv]
      have hi_lt : i.val < n := i.isLt
      by_cases hi0 : i.val = 0
      · have hsub : 0 + n - 1 = n - 1 := by omega
        have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : n - 1 + 1 = n := by omega
        rw [hi0, hsub, h1, h2, Nat.mod_self]
      · have h1 : (i.val + n - 1) % n = i.val - 1 := by
          have : i.val + n - 1 = (i.val - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : i.val - 1 + 1 = i.val := by omega
        rw [h1, h2, Nat.mod_eq_of_lt hi_lt]
    have hPrvNxt : ∀ i : Fin n, prv (nxt i) = i := by
      intro i; apply Fin.ext; dsimp only [nxt, prv]
      have hi_lt : i.val < n := i.isLt
      by_cases hi_last : i.val + 1 = n
      · rw [hi_last, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : i.val + 1 + n - 1 = i.val + n := by omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
    let nxtPerm : Equiv.Perm (Fin n) :=
      { toFun := nxt, invFun := prv, left_inv := hPrvNxt, right_inv := hNxtPrv }
    have hNxtNe : ∀ i : Fin n, nxt i ≠ i := by
      intro i heq
      have hval := congrArg Fin.val heq
      dsimp only [nxt] at hval
      by_cases hi : i.val + 1 = n
      · rw [hi, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    let q : Fin n → ℝ × ℝ := fun i => Q[i.val]'i.isLt
    let d : Fin n → ℝ × ℝ := fun i => q (nxt i) - q i
    have hd_ne : ∀ i : Fin n, d i ≠ (0, 0) := by
      intro i h0
      have h1 := congrArg Prod.fst h0
      have h2 := congrArg Prod.snd h0
      simp only [d, Prod.fst_sub, Prod.snd_sub] at h1 h2
      exact hSimp_Q.2.1 i (Prod.ext (by linarith) (by linarith))
    let L : Fin n → ℝ := fun i => Real.sqrt ((d i).1 ^ 2 + (d i).2 ^ 2)
    have hL_sq_pos : ∀ i : Fin n, 0 < (d i).1 ^ 2 + (d i).2 ^ 2 := by
      intro i
      by_contra hle
      have h0 : (d i).1 ^ 2 + (d i).2 ^ 2 = 0 :=
        le_antisymm (not_lt.mp hle) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hd1 : (d i).1 = 0 := by nlinarith [sq_nonneg (d i).1, sq_nonneg (d i).2]
      have hd2 : (d i).2 = 0 := by nlinarith [sq_nonneg (d i).1, sq_nonneg (d i).2]
      exact hd_ne i (Prod.ext hd1 hd2)
    have hL_pos : ∀ i : Fin n, 0 < L i := fun i => Real.sqrt_pos.mpr (hL_sq_pos i)
    have hL_sq : ∀ i : Fin n, (L i) ^ 2 = (d i).1 ^ 2 + (d i).2 ^ 2 :=
      fun i => Real.sq_sqrt (le_of_lt (hL_sq_pos i))
    let u : Fin n → ℝ × ℝ := fun i => (L i)⁻¹ • d i
    let nrm : Fin n → ℝ × ℝ := fun i => ((u i).2, -(u i).1)
    have hd_eq_Lu : ∀ i : Fin n, d i = (L i) • u i := by
      intro i; dsimp only [u]; rw [smul_inv_smul₀ (ne_of_gt (hL_pos i))]
    have hq_nxt : ∀ i : Fin n, q (nxt i) = q i + (L i) • u i := by
      intro i; rw [← hd_eq_Lu i]; dsimp only [d]; abel
    have hu_sq : ∀ i : Fin n, (u i).1 ^ 2 + (u i).2 ^ 2 = 1 := by
      intro i
      have hne : L i ≠ 0 := ne_of_gt (hL_pos i)
      simp only [u, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp [hne]
      exact (hL_sq i).symm
    have hnrm_sq : ∀ i : Fin n, (nrm i).1 ^ 2 + (nrm i).2 ^ 2 = 1 := by
      intro i; dsimp only [nrm]; linear_combination hu_sq i
    have hDot_un : ∀ i : Fin n, dot2D (u i) (nrm i) = 0 ∧ dot2D (nrm i) (u i) = 0 := by
      intro i; dsimp only [dot2D, nrm]; exact ⟨by ring, by ring⟩
    have hDot_uu : ∀ i : Fin n, dot2D (u i) (u i) = 1 ∧ dot2D (nrm i) (nrm i) = 1 := by
      intro i; dsimp only [dot2D]; exact ⟨by linear_combination hu_sq i, by linear_combination hnrm_sq i⟩
    have hDet_vu_eq_dot : ∀ (v : ℝ × ℝ) (i : Fin n), det2D v (u i) = dot2D v (nrm i) := by
      intro v i; dsimp only [det2D, dot2D, nrm]; ring
    have hBasisExp : ∀ (v : ℝ × ℝ) (i : Fin n),
        v = (dot2D v (u i)) • u i + (dot2D v (nrm i)) • nrm i := by
      intro v i
      ext
      · simp only [dot2D, nrm, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination -v.1 * (hu_sq i)
      · simp only [dot2D, nrm, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination -v.2 * (hu_sq i)
    have hDenomPos : ∀ i : Fin n, 0 < 1 + dot2D (nrm (prv i)) (nrm i) := by
      intro i
      have hId : 2 * (1 + dot2D (nrm (prv i)) (nrm i)) =
          ((nrm (prv i)).1 + (nrm i).1) ^ 2 + ((nrm (prv i)).2 + (nrm i).2) ^ 2 := by
        dsimp only [dot2D]
        linear_combination -(hnrm_sq (prv i)) - (hnrm_sq i)
      have hNonneg : 0 ≤ 1 + dot2D (nrm (prv i)) (nrm i) := by
        nlinarith [sq_nonneg ((nrm (prv i)).1 + (nrm i).1), sq_nonneg ((nrm (prv i)).2 + (nrm i).2)]
      rcases lt_or_eq_of_le hNonneg with hpos | hzero
      · exact hpos
      · exfalso
        have hs0 : ((nrm (prv i)).1 + (nrm i).1) ^ 2 + ((nrm (prv i)).2 + (nrm i).2) ^ 2 = 0 := by
          linarith
        have hn1 : (nrm (prv i)).1 + (nrm i).1 = 0 := by
          nlinarith [sq_nonneg ((nrm (prv i)).1 + (nrm i).1), sq_nonneg ((nrm (prv i)).2 + (nrm i).2)]
        have hn2 : (nrm (prv i)).2 + (nrm i).2 = 0 := by
          nlinarith [sq_nonneg ((nrm (prv i)).1 + (nrm i).1), sq_nonneg ((nrm (prv i)).2 + (nrm i).2)]
        have hu_opp : u (prv i) = -u i := by
          dsimp only [nrm] at hn1 hn2
          ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> linarith
        let s : ℝ := min (L (prv i)) (L i) / 2
        have hs_pos : 0 < s := div_pos (lt_min (hL_pos (prv i)) (hL_pos i)) (by norm_num)
        let p_ov : ℝ × ℝ := q i + s • u i
        have hp_ne : p_ov ≠ q i := by
          intro heq
          dsimp only [p_ov] at heq
          have hsu : s • u i = 0 := by
            calc s • u i = (q i + s • u i) - q i := (add_sub_cancel_left _ _).symm
              _ = q i - q i := by rw [heq]
              _ = 0 := sub_self _
          have hu0 : u i = 0 := (smul_eq_zero.mp hsu).resolve_left (ne_of_gt hs_pos)
          have h1 : (u i).1 = 0 := congrArg Prod.fst hu0
          have h2 : (u i).2 = 0 := congrArg Prod.snd hu0
          have := hu_sq i; rw [h1, h2] at this; norm_num at this
        have hp_seg2 : p_ov ∈ segment ℝ (q i) (q (nxt i)) := by
          let α := s / L i
          have hα0 : 0 ≤ α := div_nonneg (le_of_lt hs_pos) (le_of_lt (hL_pos i))
          have hα1 : α ≤ 1 := by
            dsimp only [α, s]
            have hle : min (L (prv i)) (L i) ≤ L i := min_le_right _ _
            exact (div_le_one (hL_pos i)).mpr (by linarith [hL_pos i])
          refine ⟨1 - α, α, by linarith, hα0, by ring, ?_⟩
          rw [hq_nxt i, smul_add, smul_smul, div_mul_cancel₀ s (ne_of_gt (hL_pos i)),
              sub_smul, one_smul]
          dsimp only [p_ov]; abel
        have hp_seg1 : p_ov ∈ segment ℝ (q (prv i)) (q i) := by
          let β := s / L (prv i)
          have hβ0 : 0 ≤ β := div_nonneg (le_of_lt hs_pos) (le_of_lt (hL_pos (prv i)))
          have hβ1 : β ≤ 1 := by
            dsimp only [β, s]
            have hle : min (L (prv i)) (L i) ≤ L (prv i) := min_le_left _ _
            exact (div_le_one (hL_pos (prv i))).mpr (by linarith [hL_pos (prv i)])
          have hqp : q (prv i) = q i + (L (prv i)) • u i := by
            have := hq_nxt (prv i)
            rw [hNxtPrv i, hu_opp, smul_neg] at this
            calc q (prv i) = (q (prv i) + -(L (prv i) • u i)) + L (prv i) • u i := by abel
              _ = q i + L (prv i) • u i := by rw [← this]
          refine ⟨β, 1 - β, hβ0, by linarith, by ring, ?_⟩
          rw [hqp, smul_add, smul_smul, div_mul_cancel₀ s (ne_of_gt (hL_pos (prv i))),
              sub_smul, one_smul]
          dsimp only [p_ov]; abel
        have hadj := hSimp_Q.2.2.1 (prv i)
        have hmod1 : ((prv i).val + 1) % n = i.val := congrArg Fin.val (hNxtPrv i)
        have hmod2 : ((prv i).val + 2) % n = (nxt i).val := by
          have : (prv i).val + 2 = ((prv i).val + 1) + 1 := by omega
          rw [this, ← Nat.mod_add_mod, hmod1]
        have hp_both : p_ov ∈ segment ℝ (Q[(prv i).val]'(prv i).isLt)
              (Q[((prv i).val + 1) % Q.length]'(Nat.mod_lt _ hn0)) ∩
            segment ℝ (Q[((prv i).val + 1) % Q.length]'(Nat.mod_lt _ hn0))
              (Q[((prv i).val + 2) % Q.length]'(Nat.mod_lt _ hn0)) := by
          rw [Set.mem_inter_iff]
          dsimp only [n] at hmod1 hmod2
          simpa only [q, hmod1, hmod2] using And.intro hp_seg1 hp_seg2
        have hp_eq : p_ov = q i := by
          have hmem := Set.mem_singleton_iff.mp (hadj hp_both)
          dsimp only [n] at hmod1
          simpa only [q, hmod1] using hmem
        exact hp_ne hp_eq
    let b : Fin n → ℝ × ℝ := fun i => (1 + dot2D (nrm (prv i)) (nrm i))⁻¹ • (nrm (prv i) + nrm i)
    have hb_dot_prv : ∀ i : Fin n, dot2D (b i) (nrm (prv i)) = 1 := by
      intro i
      set D_n := 1 + dot2D (nrm (prv i)) (nrm i) with hDn_def
      have hne : D_n ≠ 0 := ne_of_gt (hDenomPos i)
      have hmul : D_n * dot2D (b i) (nrm (prv i)) = D_n * 1 := by
        have hlin : dot2D (b i) (nrm (prv i)) =
            D_n⁻¹ * (dot2D (nrm (prv i)) (nrm (prv i)) + dot2D (nrm i) (nrm (prv i))) := by
          dsimp only [b]; rw [← hDn_def]; dsimp only [dot2D]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring
        have hsym : dot2D (nrm i) (nrm (prv i)) = dot2D (nrm (prv i)) (nrm i) := by
          dsimp only [dot2D]; ring
        rw [hlin, (hDot_uu (prv i)).2, hsym, ← hDn_def, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, mul_one]
      exact mul_left_cancel₀ hne hmul
    have hb_dot_cur : ∀ i : Fin n, dot2D (b i) (nrm i) = 1 := by
      intro i
      set D_n := 1 + dot2D (nrm (prv i)) (nrm i) with hDn_def
      have hne : D_n ≠ 0 := ne_of_gt (hDenomPos i)
      have hmul : D_n * dot2D (b i) (nrm i) = D_n * 1 := by
        have hlin : dot2D (b i) (nrm i) =
            D_n⁻¹ * (dot2D (nrm (prv i)) (nrm i) + dot2D (nrm i) (nrm i)) := by
          dsimp only [b]; rw [← hDn_def]; dsimp only [dot2D]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring
        rw [hlin, (hDot_uu i).2, add_comm, ← hDn_def, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, mul_one]
      exact mul_left_cancel₀ hne hmul
    have hb_det_u : ∀ i : Fin n, det2D (b i) (u i) = 1 := by
      intro i; rw [hDet_vu_eq_dot, hb_dot_cur]
    have hb_nxt_dot_nrm : ∀ i : Fin n, dot2D (b (nxt i)) (nrm i) = 1 := by
      intro i
      have := hb_dot_prv (nxt i)
      rwa [hPrvNxt i] at this
    have hb_nxt_det_u : ∀ i : Fin n, det2D (b (nxt i)) (u i) = 1 := by
      intro i; rw [hDet_vu_eq_dot, hb_nxt_dot_nrm]
    let B_max : ℝ := 1 + ∑ i : Fin n, ‖mkCubePt (b i) 0‖
    have hB_max_pos : 0 < B_max := by
      dsimp only [B_max]
      have : 0 ≤ ∑ i : Fin n, ‖mkCubePt (b i) 0‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      linarith
    have hb_le_Bmax : ∀ i : Fin n, ‖mkCubePt (b i) 0‖ ≤ B_max := by
      intro i
      dsimp only [B_max]
      have := Finset.single_le_sum (fun j _ => norm_nonneg (mkCubePt (b j) 0)) (Finset.mem_univ i)
      linarith
    let edgeSeg : Fin n → Set (ℝ × ℝ) := fun i => segment ℝ (q i) (q (nxt i))
    have hCompSeg : ∀ a c : ℝ × ℝ, IsCompact (segment ℝ a c) := by
      intro a c; rw [← convexHull_pair]; exact ({a, c} : Set (ℝ × ℝ)).toFinite.isCompact_convexHull ℝ
    have hEdgeNe : ∀ i : Fin n, (edgeSeg i).Nonempty :=
      fun i => ⟨q i, left_mem_segment ℝ _ _⟩
    have hNonAdjSep : ∀ ij : Fin n × Fin n, ∃ δ : ℝ, 0 < δ ∧
        (ij.1 ≠ ij.2 → nxt ij.1 ≠ ij.2 → nxt ij.2 ≠ ij.1 →
          ∀ p₁ ∈ edgeSeg ij.1, ∀ p₂ ∈ edgeSeg ij.2, δ ≤ ‖mkCubePt p₁ 0 - mkCubePt p₂ 0‖) := by
      rintro ⟨i, j⟩
      by_cases hna : i ≠ j ∧ nxt i ≠ j ∧ nxt j ≠ i
      · have hDisj : Disjoint (edgeSeg i) (edgeSeg j) :=
          hSimp_Q.2.2.2 i j (fun h => hna.1 (Fin.ext h))
            (fun h => hna.2.1 (Fin.ext h)) (fun h => hna.2.2 (Fin.ext h))
        obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀⟩, hMin⟩ :=
          ((hCompSeg _ _).prod (hCompSeg _ _)).exists_isMinOn
            ((hEdgeNe i).prod (hEdgeNe j))
            ((hCont_mk0.comp continuous_fst).sub (hCont_mk0.comp continuous_snd)).norm.continuousOn
        have hMin' := isMinOn_iff.mp hMin
        let d_ij := ‖mkCubePt p₀ 0 - mkCubePt q₀ 0‖
        have hd_pos : 0 < d_ij := by
          rcases lt_or_eq_of_le (norm_nonneg (mkCubePt p₀ 0 - mkCubePt q₀ 0)) with hp | hz
          · exact hp
          · exfalso
            have heq : p₀ = q₀ := hMk_inj0 (sub_eq_zero.mp (norm_eq_zero.mp hz.symm))
            exact Set.disjoint_left.mp hDisj hp₀ (heq ▸ hq₀)
        exact ⟨d_ij, hd_pos, fun _ _ _ p₁ hp₁ p₂ hp₂ => hMin' (p₁, p₂) ⟨hp₁, hp₂⟩⟩
      · refine ⟨1, by norm_num, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hna⟩
    let sepFN : Fin n × Fin n → ℝ := fun ij => Classical.choose (hNonAdjSep ij)
    have hSepFN_spec : ∀ ij : Fin n × Fin n, 0 < sepFN ij ∧
        (ij.1 ≠ ij.2 → nxt ij.1 ≠ ij.2 → nxt ij.2 ≠ ij.1 →
          ∀ p₁ ∈ edgeSeg ij.1, ∀ p₂ ∈ edgeSeg ij.2, sepFN ij ≤ ‖mkCubePt p₁ 0 - mkCubePt p₂ 0‖) :=
      fun ij => Classical.choose_spec (hNonAdjSep ij)
    have hUnivPairNe : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
      ⟨(⟨0, hn0⟩, ⟨0, hn0⟩), Finset.mem_univ _⟩
    let d_nonadj : ℝ := ((Finset.univ : Finset (Fin n × Fin n)).image sepFN).min' (hUnivPairNe.image _)
    have hd_nonadj_pos : 0 < d_nonadj := by
      have hmem := Finset.min'_mem ((Finset.univ : Finset (Fin n × Fin n)).image sepFN) (hUnivPairNe.image _)
      rcases Finset.mem_image.mp hmem with ⟨ij, _, hEq⟩
      dsimp only [d_nonadj]; rw [← hEq]; exact (hSepFN_spec ij).1
    have hd_nonadj_le : ∀ i j : Fin n, i ≠ j → nxt i ≠ j → nxt j ≠ i →
        ∀ p₁ ∈ edgeSeg i, ∀ p₂ ∈ edgeSeg j, d_nonadj ≤ ‖mkCubePt p₁ 0 - mkCubePt p₂ 0‖ := by
      intro i j h1 h2 h3 p₁ hp₁ p₂ hp₂
      exact le_trans
        (Finset.min'_le _ _ (Finset.mem_image_of_mem sepFN (Finset.mem_univ (i, j))))
        ((hSepFN_spec (i, j)).2 h1 h2 h3 p₁ hp₁ p₂ hp₂)
    let E_mid : Fin n → Set (ℝ × ℝ) :=
      fun i => (fun α : ℝ => (1 - α) • q i + α • q (nxt i)) '' Set.Icc (1 / 4 : ℝ) (3 / 4)
    have hStripSep : ∀ i : Fin n, ∃ r_s : ℝ, 0 < r_s ∧
        ∀ j : Fin n, j ≠ i → ∀ p₁ ∈ E_mid i, ∀ p₂ ∈ edgeSeg j,
          r_s ≤ ‖mkCubePt p₁ 0 - mkCubePt p₂ 0‖ := by
      intro i
      let Other : Set (ℝ × ℝ) := ⋃ j ∈ Finset.univ.erase i, edgeSeg j
      have hCompMid : IsCompact (E_mid i) :=
        isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
      have hNeMid : (E_mid i).Nonempty :=
        ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
      have hCompOther : IsCompact Other :=
        (Finset.univ.erase i).isCompact_biUnion (fun j _ => hCompSeg _ _)
      have hNeOther : Other.Nonempty := by
        refine ⟨q (nxt i), Set.mem_iUnion₂.mpr ⟨nxt i, ?_, left_mem_segment ℝ _ _⟩⟩
        exact Finset.mem_erase.mpr ⟨hNxtNe i, Finset.mem_univ _⟩
      have hMidSub : E_mid i ⊆ edgeSeg i := by
        rintro _ ⟨α, ⟨hα1, hα2⟩, rfl⟩
        exact ⟨1 - α, α, by linarith, by linarith, by ring, rfl⟩
      have hMidNotEnd : ∀ p ∈ E_mid i, p ≠ q i ∧ p ≠ q (nxt i) := by
        rintro _ ⟨α, ⟨hα1, hα2⟩, rfl⟩
        have hqi_ne : q (nxt i) - q i ≠ 0 := by
          intro h0; exact hSimp_Q.2.1 i (sub_eq_zero.mp h0).symm
        refine ⟨?_, ?_⟩
        · intro heq
          dsimp only at heq
          have hsub : α • (q (nxt i) - q i) = 0 := by
            calc α • (q (nxt i) - q i)
                = ((1 - α) • q i + α • q (nxt i)) - q i := by
                  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
              _ = q i - q i := by rw [heq]
              _ = 0 := sub_self _
          exact hqi_ne ((smul_eq_zero.mp hsub).resolve_left (by linarith))
        · intro heq
          dsimp only at heq
          have hsub : (α - 1) • (q (nxt i) - q i) = 0 := by
            calc (α - 1) • (q (nxt i) - q i)
                = ((1 - α) • q i + α • q (nxt i)) - q (nxt i) := by
                  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
              _ = q (nxt i) - q (nxt i) := by rw [heq]
              _ = 0 := sub_self _
          exact hqi_ne ((smul_eq_zero.mp hsub).resolve_left (by linarith))
      have hDisjMid : Disjoint (E_mid i) Other := by
        rw [Set.disjoint_left]
        intro p hp_mid hp_oth
        rcases Set.mem_iUnion₂.mp hp_oth with ⟨j, hj_er, hp_ej⟩
        have hji : j ≠ i := (Finset.mem_erase.mp hj_er).1
        have hp_ei : p ∈ edgeSeg i := hMidSub hp_mid
        obtain ⟨hne0, hne1⟩ := hMidNotEnd p hp_mid
        by_cases hj_nxt : j = nxt i
        · have hp_enxt : p ∈ edgeSeg (nxt i) := hj_nxt ▸ hp_ej
          have hadj := hSimp_Q.2.2.1 i
          have hmod1 : (i.val + 1) % n = (nxt i).val := rfl
          have hmod2 : (i.val + 2) % n = (nxt (nxt i)).val := by
            dsimp only [nxt]
            have : i.val + 2 = (i.val + 1) + 1 := by omega
            rw [this, ← Nat.mod_add_mod]
          have hp_both : p ∈ segment ℝ (Q[i.val]'i.isLt) (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hn0)) ∩
              segment ℝ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hn0)) (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ hn0)) := by
            rw [Set.mem_inter_iff]
            dsimp only [n] at hmod1 hmod2
            simpa only [edgeSeg, q, hmod1, hmod2] using And.intro hp_ei hp_enxt
          have hpeq : p = q (nxt i) := by
            have hm := Set.mem_singleton_iff.mp (hadj hp_both)
            dsimp only [n] at hmod1
            simpa only [q, hmod1] using hm
          exact hne1 hpeq
        · by_cases hi_nxt : nxt j = i
          · have hadj := hSimp_Q.2.2.1 j
            have hmod1 : (j.val + 1) % n = i.val := congrArg Fin.val hi_nxt
            have hmod2 : (j.val + 2) % n = (nxt i).val := by
              have : j.val + 2 = (j.val + 1) + 1 := by omega
              rw [this, ← Nat.mod_add_mod, hmod1]
            have hp_both : p ∈ segment ℝ (Q[j.val]'j.isLt) (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ hn0)) ∩
                segment ℝ (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ hn0)) (Q[(j.val + 2) % Q.length]'(Nat.mod_lt _ hn0)) := by
              rw [Set.mem_inter_iff]
              dsimp only [n] at hmod1 hmod2
              simpa only [edgeSeg, q, nxt, n, hmod1, hmod2] using And.intro hp_ej hp_ei
            have hpeq : p = q i := by
              have hm := Set.mem_singleton_iff.mp (hadj hp_both)
              dsimp only [n] at hmod1
              simpa only [q, hmod1] using hm
            exact hne0 hpeq
          · exact Set.disjoint_left.mp
              (hSimp_Q.2.2.2 i j (fun h => hji (Fin.ext h).symm)
                (fun h => hj_nxt (Fin.ext h).symm) (fun h => hi_nxt (Fin.ext h)))
              hp_ei hp_ej
      obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀⟩, hMin⟩ :=
        (hCompMid.prod hCompOther).exists_isMinOn (hNeMid.prod hNeOther)
          ((hCont_mk0.comp continuous_fst).sub (hCont_mk0.comp continuous_snd)).norm.continuousOn
      have hMin' := isMinOn_iff.mp hMin
      let r_s := ‖mkCubePt p₀ 0 - mkCubePt q₀ 0‖
      have hrs_pos : 0 < r_s := by
        rcases lt_or_eq_of_le (norm_nonneg (mkCubePt p₀ 0 - mkCubePt q₀ 0)) with hp | hz
        · exact hp
        · exfalso
          have heq : p₀ = q₀ := hMk_inj0 (sub_eq_zero.mp (norm_eq_zero.mp hz.symm))
          exact Set.disjoint_left.mp hDisjMid hp₀ (heq ▸ hq₀)
      refine ⟨r_s, hrs_pos, ?_⟩
      intro j hji p₁ hp₁ p₂ hp₂
      exact hMin' (p₁, p₂) ⟨hp₁, Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hp₂⟩⟩
    let stripFN : Fin n → ℝ := fun i => Classical.choose (hStripSep i)
    have hStripFN_spec : ∀ i : Fin n, 0 < stripFN i ∧
        ∀ j : Fin n, j ≠ i → ∀ p₁ ∈ E_mid i, ∀ p₂ ∈ edgeSeg j,
          stripFN i ≤ ‖mkCubePt p₁ 0 - mkCubePt p₂ 0‖ :=
      fun i => Classical.choose_spec (hStripSep i)
    have hUnivFinNe : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
    let r_strip : ℝ := ((Finset.univ : Finset (Fin n)).image stripFN).min' (hUnivFinNe.image _)
    have hr_strip_pos : 0 < r_strip := by
      have hmem := Finset.min'_mem ((Finset.univ : Finset (Fin n)).image stripFN) (hUnivFinNe.image _)
      rcases Finset.mem_image.mp hmem with ⟨i, _, hEq⟩
      dsimp only [r_strip]; rw [← hEq]; exact (hStripFN_spec i).1
    have hr_strip_le : ∀ i j : Fin n, j ≠ i → ∀ p₁ ∈ E_mid i, ∀ p₂ ∈ edgeSeg j,
        r_strip ≤ ‖mkCubePt p₁ 0 - mkCubePt p₂ 0‖ := by
      intro i j hji p₁ hp₁ p₂ hp₂
      exact le_trans
        (Finset.min'_le _ _ (Finset.mem_image_of_mem stripFN (Finset.mem_univ i)))
        ((hStripFN_spec i).2 j hji p₁ hp₁ p₂ hp₂)
    let algFN : Fin n → ℝ := fun i =>
      min (L i / (8 * (1 + |dot2D (b i) (u i)| + |dot2D (b (nxt i)) (u i)|)))
        (min (L i / (4 * (1 + |det2D (b (nxt i)) (b i)|)))
             (L (nxt i) / (4 * (1 + |det2D (b (nxt i)) (b (nxt (nxt i)))|))))
    have hAlgFN_pos : ∀ i : Fin n, 0 < algFN i := by
      intro i
      dsimp only [algFN]
      refine lt_min ?_ (lt_min ?_ ?_)
      · exact div_pos (hL_pos i) (by linarith [abs_nonneg (dot2D (b i) (u i)), abs_nonneg (dot2D (b (nxt i)) (u i))])
      · exact div_pos (hL_pos i) (by linarith [abs_nonneg (det2D (b (nxt i)) (b i))])
      · exact div_pos (hL_pos (nxt i)) (by linarith [abs_nonneg (det2D (b (nxt i)) (b (nxt (nxt i))))])
    let τ_alg : ℝ := ((Finset.univ : Finset (Fin n)).image algFN).min' (hUnivFinNe.image _)
    have hτ_alg_pos : 0 < τ_alg := by
      have hmem := Finset.min'_mem ((Finset.univ : Finset (Fin n)).image algFN) (hUnivFinNe.image _)
      rcases Finset.mem_image.mp hmem with ⟨i, _, hEq⟩
      dsimp only [τ_alg]; rw [← hEq]; exact hAlgFN_pos i
    have hτ_alg_le : ∀ i : Fin n, τ_alg ≤ algFN i :=
      fun i => Finset.min'_le _ _ (Finset.mem_image_of_mem algFN (Finset.mem_univ i))
    let τ : ℝ := min (r_rim / (2 * B_max)) (min (d_nonadj / (4 * B_max)) (min (r_strip / 2) τ_alg))
    have hτ_pos : 0 < τ :=
      lt_min (div_pos hr_rim (by linarith))
        (lt_min (div_pos hd_nonadj_pos (by linarith))
          (lt_min (by linarith) hτ_alg_pos))
    have hτ_rim : τ * B_max < r_rim := by
      have hle : τ ≤ r_rim / (2 * B_max) := min_le_left _ _
      have h1 : τ * (2 * B_max) ≤ r_rim := (le_div_iff₀ (by linarith)).mp hle
      linarith [mul_pos hτ_pos hB_max_pos]
    have hτ_nonadj : 2 * (τ * B_max) < d_nonadj := by
      have hle : τ ≤ d_nonadj / (4 * B_max) := le_trans (min_le_right _ _) (min_le_left _ _)
      have h1 : τ * (4 * B_max) ≤ d_nonadj := (le_div_iff₀ (by linarith)).mp hle
      linarith [mul_pos hτ_pos hB_max_pos]
    have hτ_strip : τ < r_strip := by
      have hle : τ ≤ r_strip / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith
    have hτ_le_alg : ∀ i : Fin n, τ ≤ algFN i := fun i =>
      le_trans (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) (hτ_alg_le i)
    let q' : Fin n → ℝ × ℝ := fun i => q i + τ • b i
    let C₂_rim : List (ℝ × ℝ) := List.ofFn q'
    have hLen_rim : C₂_rim.length = n := List.length_ofFn
    have hGet_rim : ∀ (i : Fin n) (hi : i.val < C₂_rim.length), C₂_rim[i.val]'hi = q' i := by
      intro i hi; simp [C₂_rim]
    have hGet_rim_nxt : ∀ (i : Fin n) (hi1 : (i.val + 1) % C₂_rim.length < C₂_rim.length),
        C₂_rim[(i.val + 1) % C₂_rim.length]'hi1 = q' (nxt i) := by
      intro i hi1
      simp only [C₂_rim, List.length_ofFn, List.getElem_ofFn]
      rfl
    have hGet_rim_nxt2 : ∀ (i : Fin n) (hi2 : (i.val + 2) % C₂_rim.length < C₂_rim.length),
        C₂_rim[(i.val + 2) % C₂_rim.length]'hi2 = q' (nxt (nxt i)) := by
      intro i hi2
      simp only [C₂_rim, List.length_ofFn, List.getElem_ofFn]
      congr 1; apply Fin.ext; dsimp only [nxt, n]
      have : i.val + 2 = (i.val + 1) + 1 := by omega
      rw [this, ← Nat.mod_add_mod]
    let T₁ : Fin n → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun i => (q i, q' i, q' (nxt i))
    let T₂ : Fin n → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun i => (q i, q' (nxt i), q (nxt i))
    let collarTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
      List.ofFn (fun k : Fin (2 * n) =>
        if k.val % 2 = 0 then T₁ ⟨k.val / 2, by omega⟩ else T₂ ⟨k.val / 2, by omega⟩)
    let Trap : Fin n → Set (ℝ × ℝ) := fun i => triHull2D (T₁ i) ∪ triHull2D (T₂ i)
    have hCollarUnion : (⋃ T ∈ collarTris, triHull2D T) = ⋃ i : Fin n, Trap i := by
      ext p
      simp only [Set.mem_iUnion, Trap, Set.mem_union]
      constructor
      · rintro ⟨T, hT, hpT⟩
        rcases List.mem_ofFn.mp hT with ⟨k, rfl⟩
        by_cases hk : k.val % 2 = 0
        · simp only [hk, ↓reduceIte] at hpT
          exact ⟨⟨k.val / 2, by omega⟩, Or.inl hpT⟩
        · simp only [hk, ↓reduceIte] at hpT
          exact ⟨⟨k.val / 2, by omega⟩, Or.inr hpT⟩
      · rintro ⟨i, hp1 | hp2⟩
        · refine ⟨T₁ i, List.mem_ofFn.mpr ⟨⟨2 * i.val, by omega⟩, ?_⟩, hp1⟩
          have hmod : (2 * i.val) % 2 = 0 := by omega
          have hdiv : (2 * i.val) / 2 = i.val := by omega
          simp [hdiv]
        · refine ⟨T₂ i, List.mem_ofFn.mpr ⟨⟨2 * i.val + 1, by omega⟩, ?_⟩, hp2⟩
          have hmod : (2 * i.val + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
          simp [hmod, hdiv]
    let L' : Fin n → ℝ := fun i => L i + τ * (dot2D (b (nxt i)) (u i) - dot2D (b i) (u i))
    have hL'_gt : ∀ i : Fin n, (3 / 4 : ℝ) * L i < L' i := by
      intro i
      have hle : τ ≤ L i / (8 * (1 + |dot2D (b i) (u i)| + |dot2D (b (nxt i)) (u i)|)) :=
        le_trans (hτ_le_alg i) (min_le_left _ _)
      let D_bd := 1 + |dot2D (b i) (u i)| + |dot2D (b (nxt i)) (u i)|
      have hD_pos : 0 < D_bd := by
        dsimp only [D_bd]; linarith [abs_nonneg (dot2D (b i) (u i)), abs_nonneg (dot2D (b (nxt i)) (u i))]
      have hmul : τ * (8 * D_bd) ≤ L i := (le_div_iff₀ (by linarith)).mp hle
      have hdiff : -(D_bd - 1) ≤ dot2D (b (nxt i)) (u i) - dot2D (b i) (u i) := by
        dsimp only [D_bd]
        linarith [neg_le_abs (dot2D (b (nxt i)) (u i)), le_abs_self (dot2D (b i) (u i))]
      have hprod : -(L i / 8) < τ * (dot2D (b (nxt i)) (u i) - dot2D (b i) (u i)) := by
        have h1 : τ * (-(D_bd - 1)) ≤ τ * (dot2D (b (nxt i)) (u i) - dot2D (b i) (u i)) :=
          mul_le_mul_of_nonneg_left hdiff (le_of_lt hτ_pos)
        have heq_r : τ * (-(D_bd - 1)) = -(τ * (8 * D_bd)) / 8 + τ := by ring
        linarith
      dsimp only [L']; linarith [hL_pos i]
    have hL'_pos : ∀ i : Fin n, 0 < L' i := fun i => lt_trans (by linarith [hL_pos i]) (hL'_gt i)
    have hRimDiff : ∀ i : Fin n, q' (nxt i) - q' i = (L' i) • u i := by
      intro i
      have hb1 := hBasisExp (b i) i
      have hb2 := hBasisExp (b (nxt i)) i
      rw [hb_dot_cur i, one_smul] at hb1
      rw [hb_nxt_dot_nrm i, one_smul] at hb2
      calc q' (nxt i) - q' i
          = (q (nxt i) - q i) + τ • (b (nxt i) - b i) := by
            dsimp only [q']
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        _ = d i + τ • (b (nxt i) - b i) := rfl
        _ = (L i) • u i + τ • ((dot2D (b (nxt i)) (u i) • u i + nrm i) - (dot2D (b i) (u i) • u i + nrm i)) := by
            rw [hd_eq_Lu i, ← hb1, ← hb2]
        _ = (L' i) • u i := by
            dsimp only [L']
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hDet_T1 : ∀ i : Fin n, 0 < det2D ((T₁ i).2.1 - (T₁ i).1) ((T₁ i).2.2 - (T₁ i).1) := by
      intro i
      have h1 : (T₁ i).2.1 - (T₁ i).1 = τ • b i := add_sub_cancel_left (q i) (τ • b i)
      have h2 : (T₁ i).2.2 - (T₁ i).1 = τ • b i + (L' i) • u i := by
        calc q' (nxt i) - q i = (q' i - q i) + (q' (nxt i) - q' i) := by abel
          _ = τ • b i + (L' i) • u i := by rw [h1, hRimDiff i]
      rw [h1, h2]
      have hdet_eq : det2D (τ • b i) (τ • b i + (L' i) • u i) = τ * L' i * det2D (b i) (u i) := by
        simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hdet_eq, hb_det_u i, mul_one]
      exact mul_pos hτ_pos (hL'_pos i)
    have hDet_T2 : ∀ i : Fin n, 0 < det2D ((T₂ i).2.1 - (T₂ i).1) ((T₂ i).2.2 - (T₂ i).1) := by
      intro i
      have h1 : (T₂ i).2.1 - (T₂ i).1 = (L i) • u i + τ • b (nxt i) := by
        dsimp only [T₂, q']; rw [hq_nxt i]; abel
      have h2 : (T₂ i).2.2 - (T₂ i).1 = (L i) • u i := hd_eq_Lu i
      rw [h1, h2]
      have hdet_eq : det2D ((L i) • u i + τ • b (nxt i)) ((L i) • u i) =
          τ * L i * det2D (b (nxt i)) (u i) := by
        simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hdet_eq, hb_nxt_det_u i, mul_one]
      exact mul_pos hτ_pos (hL_pos i)
    have hDet_all : ∀ T ∈ collarTris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
      intro T hT
      rcases List.mem_ofFn.mp hT with ⟨k, rfl⟩
      by_cases hk : k.val % 2 = 0
      · simp only [hk, ↓reduceIte]; exact hDet_T1 _
      · simp only [hk, ↓reduceIte]; exact hDet_T2 _
    let h_nrm : Fin n → ℝ × ℝ → ℝ := fun i p => dot2D (nrm i) (p - q i)
    have hh_verts : ∀ i : Fin n,
        h_nrm i (q i) = 0 ∧ h_nrm i (q (nxt i)) = 0 ∧
        h_nrm i (q' i) = τ ∧ h_nrm i (q' (nxt i)) = τ := by
      intro i
      have hsub0 : q i - q i = 0 := sub_self _
      have hsub1 : q (nxt i) - q i = (L i) • u i := hd_eq_Lu i
      have hsub2 : q' i - q i = τ • b i := add_sub_cancel_left _ _
      have hsub3 : q' (nxt i) - q i = (L i) • u i + τ • b (nxt i) := by
        dsimp only [q']; rw [hq_nxt i]; abel
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [h_nrm]; rw [hsub0]; simp [dot2D]
      · dsimp only [h_nrm]; rw [hsub1]
        have : dot2D (nrm i) ((L i) • u i) = L i * dot2D (nrm i) (u i) := by
          simp [dot2D, smul_eq_mul]; ring
        rw [this, (hDot_un i).2, mul_zero]
      · dsimp only [h_nrm]; rw [hsub2]
        have : dot2D (nrm i) (τ • b i) = τ * dot2D (b i) (nrm i) := by
          simp [dot2D, smul_eq_mul]; ring
        rw [this, hb_dot_cur i, mul_one]
      · dsimp only [h_nrm]; rw [hsub3]
        have : dot2D (nrm i) ((L i) • u i + τ • b (nxt i)) =
            L i * dot2D (nrm i) (u i) + τ * dot2D (b (nxt i)) (nrm i) := by
          simp [dot2D, smul_eq_mul]; ring
        rw [this, (hDot_un i).2, hb_nxt_dot_nrm i]; ring
    have hTrapHeight : ∀ (i : Fin n) (p : ℝ × ℝ),
        (p ∈ Trap i → 0 ≤ h_nrm i p ∧ h_nrm i p ≤ τ) ∧
        ((p ∈ Trap i ∧ h_nrm i p = 0) ↔ p ∈ edgeSeg i) ∧
        ((p ∈ Trap i ∧ h_nrm i p = τ) ↔ p ∈ segment ℝ (q' i) (q' (nxt i))) ∧
        (p ∈ triInt2D (T₁ i) ∪ triInt2D (T₂ i) → 0 < h_nrm i p ∧ h_nrm i p < τ) := by
      intro i p
      obtain ⟨hv0, hv1, hv2, hv3⟩ := hh_verts i
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (hp1 | hp2)
        · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (T₁ i) p).mp hp1
          have hc := hDotCombo (nrm i) (q i) (q i) (q' i) (q' (nxt i)) α β γ hs
          change h_nrm i _ = α * h_nrm i (q i) + β * h_nrm i (q' i) + γ * h_nrm i (q' (nxt i)) at hc
          rw [hc, hv0, hv2, hv3]
          exact ⟨by nlinarith, by nlinarith⟩
        · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (T₂ i) p).mp hp2
          have hc := hDotCombo (nrm i) (q i) (q i) (q' (nxt i)) (q (nxt i)) α β γ hs
          change h_nrm i _ = α * h_nrm i (q i) + β * h_nrm i (q' (nxt i)) + γ * h_nrm i (q (nxt i)) at hc
          rw [hc, hv0, hv3, hv1]
          exact ⟨by nlinarith, by nlinarith⟩
      · constructor
        · rintro ⟨hp1 | hp2, hh0⟩
          · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (T₁ i) p).mp hp1
            have hc := hDotCombo (nrm i) (q i) (q i) (q' i) (q' (nxt i)) α β γ hs
            change h_nrm i _ = α * h_nrm i (q i) + β * h_nrm i (q' i) + γ * h_nrm i (q' (nxt i)) at hc
            rw [hc, hv0, hv2, hv3] at hh0
            have hβ0 : β = 0 := by nlinarith
            have hγ0 : γ = 0 := by nlinarith
            have hα1 : α = 1 := by linarith
            dsimp only [T₁]; rw [hα1, hβ0, hγ0]; simpa using left_mem_segment ℝ (q i) (q (nxt i))
          · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (T₂ i) p).mp hp2
            have hc := hDotCombo (nrm i) (q i) (q i) (q' (nxt i)) (q (nxt i)) α β γ hs
            change h_nrm i _ = α * h_nrm i (q i) + β * h_nrm i (q' (nxt i)) + γ * h_nrm i (q (nxt i)) at hc
            rw [hc, hv0, hv3, hv1] at hh0
            have hβ0 : β = 0 := by nlinarith
            exact ⟨α, γ, hα, hγ, by linarith, by dsimp only [T₂]; rw [hβ0]; simp⟩
        · rintro ⟨a, c, ha, hc, hac, rfl⟩
          refine ⟨Or.inr ((hTriCombo (T₂ i) _).mpr ⟨a, 0, c, ha, le_rfl, hc, by linarith, by dsimp [T₂]; simp⟩), ?_⟩
          have hlin := hDotCombo (nrm i) (q i) (q i) (q' (nxt i)) (q (nxt i)) a 0 c (by linarith)
          simp only [zero_smul, add_zero, zero_mul] at hlin
          change h_nrm i _ = a * h_nrm i (q i) + c * h_nrm i (q (nxt i)) at hlin
          rw [hlin, hv0, hv1]; ring
      · constructor
        · rintro ⟨hp1 | hp2, hhτ⟩
          · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (T₁ i) p).mp hp1
            have hc := hDotCombo (nrm i) (q i) (q i) (q' i) (q' (nxt i)) α β γ hs
            change h_nrm i _ = α * h_nrm i (q i) + β * h_nrm i (q' i) + γ * h_nrm i (q' (nxt i)) at hc
            rw [hc, hv0, hv2, hv3] at hhτ
            have hα0 : α = 0 := by nlinarith
            exact ⟨β, γ, hβ, hγ, by linarith, by dsimp only [T₁]; rw [hα0]; simp⟩
          · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (T₂ i) p).mp hp2
            have hc := hDotCombo (nrm i) (q i) (q i) (q' (nxt i)) (q (nxt i)) α β γ hs
            change h_nrm i _ = α * h_nrm i (q i) + β * h_nrm i (q' (nxt i)) + γ * h_nrm i (q (nxt i)) at hc
            rw [hc, hv0, hv3, hv1] at hhτ
            have hβ1 : β = 1 := by nlinarith
            have hα0 : α = 0 := by linarith
            have hγ0 : γ = 0 := by linarith
            dsimp only [T₂]; rw [hα0, hβ1, hγ0]; simpa using right_mem_segment ℝ (q' i) (q' (nxt i))
        · rintro ⟨β, γ, hβ, hγ, hβγ, rfl⟩
          refine ⟨Or.inl ((hTriCombo (T₁ i) _).mpr ⟨0, β, γ, le_rfl, hβ, hγ, by linarith, by dsimp [T₁]; simp⟩), ?_⟩
          have hlin := hDotCombo (nrm i) (q i) (q i) (q' i) (q' (nxt i)) 0 β γ (by linarith)
          simp only [zero_smul, zero_add, zero_mul] at hlin
          change h_nrm i _ = β * h_nrm i (q' i) + γ * h_nrm i (q' (nxt i)) at hlin
          rw [hlin, hv2, hv3]; linear_combination τ * hβγ
      · rintro (hp1 | hp2)
        · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriIntIff (T₁ i) (hDet_T1 i) p).mp hp1
          have hc := hDotCombo (nrm i) (q i) (q i) (q' i) (q' (nxt i)) α β γ hs
          change h_nrm i _ = α * h_nrm i (q i) + β * h_nrm i (q' i) + γ * h_nrm i (q' (nxt i)) at hc
          rw [hc, hv0, hv2, hv3]
          exact ⟨by nlinarith, by nlinarith⟩
        · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriIntIff (T₂ i) (hDet_T2 i) p).mp hp2
          have hc := hDotCombo (nrm i) (q i) (q i) (q' (nxt i)) (q (nxt i)) α β γ hs
          change h_nrm i _ = α * h_nrm i (q i) + β * h_nrm i (q' (nxt i)) + γ * h_nrm i (q (nxt i)) at hc
          rw [hc, hv0, hv3, hv1]
          exact ⟨by nlinarith, by nlinarith⟩
    have hTrapProj : ∀ (i : Fin n), ∀ p ∈ Trap i,
        ∃ p₀ ∈ edgeSeg i, ‖mkCubePt p 0 - mkCubePt p₀ 0‖ ≤ τ * B_max := by
      intro i p hp
      rcases hp with hp1 | hp2
      · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (T₁ i) p).mp hp1
        let p₀ := (α + β) • q i + γ • q (nxt i)
        have hp₀_mem : p₀ ∈ edgeSeg i := ⟨α + β, γ, add_nonneg hα hβ, hγ, by linarith, rfl⟩
        refine ⟨p₀, hp₀_mem, ?_⟩
        have hdiff : (α • q i + β • q' i + γ • q' (nxt i)) - p₀ =
            (τ * β) • b i + (τ * γ) • b (nxt i) := by
          dsimp only [q', p₀]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        dsimp only [T₁]
        rw [hMkSub0, hdiff, hMkAdd0, hMkSmul0 (τ * β) (b i), hMkSmul0 (τ * γ) (b (nxt i))]
        calc ‖(τ * β) • mkCubePt (b i) 0 + (τ * γ) • mkCubePt (b (nxt i)) 0‖
            ≤ ‖(τ * β) • mkCubePt (b i) 0‖ + ‖(τ * γ) • mkCubePt (b (nxt i)) 0‖ := norm_add_le _ _
          _ = (τ * β) * ‖mkCubePt (b i) 0‖ + (τ * γ) * ‖mkCubePt (b (nxt i)) 0‖ := by
              rw [norm_smul, norm_smul,
                Real.norm_of_nonneg (mul_nonneg (le_of_lt hτ_pos) hβ),
                Real.norm_of_nonneg (mul_nonneg (le_of_lt hτ_pos) hγ)]
          _ ≤ (τ * β) * B_max + (τ * γ) * B_max :=
              add_le_add (mul_le_mul_of_nonneg_left (hb_le_Bmax i) (mul_nonneg (le_of_lt hτ_pos) hβ))
                (mul_le_mul_of_nonneg_left (hb_le_Bmax (nxt i)) (mul_nonneg (le_of_lt hτ_pos) hγ))
          _ = τ * (β + γ) * B_max := by ring
          _ ≤ τ * 1 * B_max := by
              have hβγ : β + γ ≤ 1 := by linarith
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hβγ (le_of_lt hτ_pos)) (le_of_lt hB_max_pos)
          _ = τ * B_max := by ring
      · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (T₂ i) p).mp hp2
        let p₀ := α • q i + (β + γ) • q (nxt i)
        have hp₀_mem : p₀ ∈ edgeSeg i := ⟨α, β + γ, hα, add_nonneg hβ hγ, by linarith, rfl⟩
        refine ⟨p₀, hp₀_mem, ?_⟩
        have hdiff : (α • q i + β • q' (nxt i) + γ • q (nxt i)) - p₀ = (τ * β) • b (nxt i) := by
          dsimp only [q', p₀]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        dsimp only [T₂]
        rw [hMkSub0, hdiff, hMkSmul0 (τ * β) (b (nxt i)), norm_smul,
            Real.norm_of_nonneg (mul_nonneg (le_of_lt hτ_pos) hβ)]
        calc (τ * β) * ‖mkCubePt (b (nxt i)) 0‖
            ≤ (τ * β) * B_max :=
              mul_le_mul_of_nonneg_left (hb_le_Bmax (nxt i)) (mul_nonneg (le_of_lt hτ_pos) hβ)
          _ ≤ τ * 1 * B_max := by
              have hβ1 : β ≤ 1 := by linarith
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hβ1 (le_of_lt hτ_pos)) (le_of_lt hB_max_pos)
          _ = τ * B_max := by ring
    have hTrapDisjNonAdj : ∀ i j : Fin n, i ≠ j → nxt i ≠ j → nxt j ≠ i →
        Disjoint (Trap i) (Trap j) := by
      intro i j h1 h2 h3
      rw [Set.disjoint_left]
      intro p hpi hpj
      obtain ⟨p₁, hp₁, hd₁⟩ := hTrapProj i p hpi
      obtain ⟨p₂, hp₂, hd₂⟩ := hTrapProj j p hpj
      have hge := hd_nonadj_le i j h1 h2 h3 p₁ hp₁ p₂ hp₂
      have htri : ‖mkCubePt p₁ 0 - mkCubePt p₂ 0‖ ≤
          ‖mkCubePt p₁ 0 - mkCubePt p 0‖ + ‖mkCubePt p 0 - mkCubePt p₂ 0‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ (mkCubePt p 0) _
      have hsym : ‖mkCubePt p₁ 0 - mkCubePt p 0‖ = ‖mkCubePt p 0 - mkCubePt p₁ 0‖ :=
        norm_sub_rev _ _
      linarith
    let ell_nxt : Fin n → ℝ × ℝ → ℝ := fun i p => det2D (b (nxt i)) (p - q (nxt i))
    have hEllAdj : ∀ i : Fin n,
        (∀ p ∈ Trap i, ell_nxt i p ≤ 0) ∧
        (∀ p ∈ Trap i, ell_nxt i p = 0 ↔ p ∈ segment ℝ (q (nxt i)) (q' (nxt i))) ∧
        (∀ p ∈ triInt2D (T₁ i) ∪ triInt2D (T₂ i), ell_nxt i p < 0) ∧
        (∀ p ∈ Trap (nxt i), 0 ≤ ell_nxt i p) ∧
        (∀ p ∈ Trap (nxt i), ell_nxt i p = 0 ↔ p ∈ segment ℝ (q (nxt i)) (q' (nxt i))) ∧
        (∀ p ∈ triInt2D (T₁ (nxt i)) ∪ triInt2D (T₂ (nxt i)), 0 < ell_nxt i p) := by
      intro i
      have hv_qi1 : ell_nxt i (q (nxt i)) = 0 := by
        dsimp only [ell_nxt]; rw [sub_self]; simp [det2D]
      have hv_q'i1 : ell_nxt i (q' (nxt i)) = 0 := by
        dsimp only [ell_nxt, q']; rw [add_sub_cancel_left]
        simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hv_qi : ell_nxt i (q i) = -L i := by
        dsimp only [ell_nxt]
        have hsub : q i - q (nxt i) = -(L i) • u i := by
          rw [hq_nxt i]; ext <;> simp [smul_eq_mul]
        rw [hsub]
        have : det2D (b (nxt i)) (-(L i) • u i) = -(L i) * det2D (b (nxt i)) (u i) := by
          simp [det2D, smul_eq_mul]; ring
        rw [this, hb_nxt_det_u i, mul_one]
      have hv_q'i : ell_nxt i (q' i) < -L i / 2 := by
        have hval : ell_nxt i (q' i) = -L i + τ * det2D (b (nxt i)) (b i) := by
          have hsub : q' i - q (nxt i) = (q i - q (nxt i)) + τ • b i := by dsimp [q']; abel
          have hlin : det2D (b (nxt i)) ((q i - q (nxt i)) + τ • b i) =
              ell_nxt i (q i) + τ * det2D (b (nxt i)) (b i) := by
            dsimp only [ell_nxt, det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          dsimp only [ell_nxt]; rw [hsub, hlin, hv_qi]
        have hle : τ ≤ L i / (4 * (1 + |det2D (b (nxt i)) (b i)|)) :=
          le_trans (hτ_le_alg i) (le_trans (min_le_right _ _) (min_le_left _ _))
        let D_bd := 1 + |det2D (b (nxt i)) (b i)|
        have hD_pos : 0 < D_bd := by dsimp [D_bd]; linarith [abs_nonneg (det2D (b (nxt i)) (b i))]
        have hmul : τ * (4 * D_bd) ≤ L i := (le_div_iff₀ (by linarith)).mp hle
        have hprod : τ * det2D (b (nxt i)) (b i) < L i / 4 := by
          have h1 : det2D (b (nxt i)) (b i) ≤ D_bd - 1 := by
            dsimp [D_bd]; linarith [le_abs_self (det2D (b (nxt i)) (b i))]
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hτ_pos)
          have heq_r : τ * (D_bd - 1) = τ * (4 * D_bd) / 4 - τ := by ring
          linarith
        rw [hval]; linarith [hL_pos i]
      have hv_qi2 : ell_nxt i (q (nxt (nxt i))) = L (nxt i) := by
        change det2D (b (nxt i)) (d (nxt i)) = L (nxt i)
        rw [hd_eq_Lu (nxt i)]
        have : det2D (b (nxt i)) ((L (nxt i)) • u (nxt i)) = L (nxt i) * det2D (b (nxt i)) (u (nxt i)) := by
          simp [det2D, smul_eq_mul]; ring
        rw [this, hb_det_u (nxt i), mul_one]
      have hv_q'i2 : L (nxt i) / 2 < ell_nxt i (q' (nxt (nxt i))) := by
        have hval : ell_nxt i (q' (nxt (nxt i))) = L (nxt i) + τ * det2D (b (nxt i)) (b (nxt (nxt i))) := by
          have hsub : q' (nxt (nxt i)) - q (nxt i) =
              (q (nxt (nxt i)) - q (nxt i)) + τ • b (nxt (nxt i)) := by dsimp [q']; abel
          have hlin : det2D (b (nxt i)) ((q (nxt (nxt i)) - q (nxt i)) + τ • b (nxt (nxt i))) =
              ell_nxt i (q (nxt (nxt i))) + τ * det2D (b (nxt i)) (b (nxt (nxt i))) := by
            dsimp only [ell_nxt, det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          dsimp only [ell_nxt]; rw [hsub, hlin, hv_qi2]
        have hle : τ ≤ L (nxt i) / (4 * (1 + |det2D (b (nxt i)) (b (nxt (nxt i)))|)) :=
          le_trans (hτ_le_alg i) (le_trans (min_le_right _ _) (min_le_right _ _))
        let D_bd := 1 + |det2D (b (nxt i)) (b (nxt (nxt i)))|
        have hD_pos : 0 < D_bd := by dsimp [D_bd]; linarith [abs_nonneg (det2D (b (nxt i)) (b (nxt (nxt i))))]
        have hmul : τ * (4 * D_bd) ≤ L (nxt i) := (le_div_iff₀ (by linarith)).mp hle
        have hprod : -(L (nxt i) / 4) < τ * det2D (b (nxt i)) (b (nxt (nxt i))) := by
          have h1 : -(D_bd - 1) ≤ det2D (b (nxt i)) (b (nxt (nxt i))) := by
            dsimp [D_bd]; linarith [neg_le_abs (det2D (b (nxt i)) (b (nxt (nxt i))))]
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hτ_pos)
          have heq_r : τ * (-(D_bd - 1)) = -(τ * (4 * D_bd)) / 4 + τ := by ring
          linarith
        rw [hval]; linarith [hL_pos (nxt i)]
      have hqi_neg : ell_nxt i (q i) < 0 := by rw [hv_qi]; linarith [hL_pos i]
      have hq'i_neg : ell_nxt i (q' i) < 0 := lt_trans hv_q'i (by linarith [hL_pos i])
      have hqi2_pos : 0 < ell_nxt i (q (nxt (nxt i))) := by rw [hv_qi2]; exact hL_pos (nxt i)
      have hq'i2_pos : 0 < ell_nxt i (q' (nxt (nxt i))) := lt_trans (by linarith [hL_pos (nxt i)]) hv_q'i2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro p (hp1 | hp2)
        · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (T₁ i) p).mp hp1
          have hc := hDetCombo (b (nxt i)) (q (nxt i)) (q i) (q' i) (q' (nxt i)) α β γ hs
          change ell_nxt i _ = α * ell_nxt i (q i) + β * ell_nxt i (q' i) + γ * ell_nxt i (q' (nxt i)) at hc
          rw [hc, hv_q'i1]; nlinarith
        · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (T₂ i) p).mp hp2
          have hc := hDetCombo (b (nxt i)) (q (nxt i)) (q i) (q' (nxt i)) (q (nxt i)) α β γ hs
          change ell_nxt i _ = α * ell_nxt i (q i) + β * ell_nxt i (q' (nxt i)) + γ * ell_nxt i (q (nxt i)) at hc
          rw [hc, hv_q'i1, hv_qi1]; nlinarith
      · intro p hp
        constructor
        · intro he0
          rcases hp with hp1 | hp2
          · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (T₁ i) p).mp hp1
            have hc := hDetCombo (b (nxt i)) (q (nxt i)) (q i) (q' i) (q' (nxt i)) α β γ hs
            change ell_nxt i _ = α * ell_nxt i (q i) + β * ell_nxt i (q' i) + γ * ell_nxt i (q' (nxt i)) at hc
            rw [hc, hv_q'i1] at he0
            have hα0 : α = 0 := by nlinarith
            have hβ0 : β = 0 := by nlinarith
            have hγ1 : γ = 1 := by linarith
            dsimp only [T₁]; rw [hα0, hβ0, hγ1]; simpa using right_mem_segment ℝ (q (nxt i)) (q' (nxt i))
          · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (T₂ i) p).mp hp2
            have hc := hDetCombo (b (nxt i)) (q (nxt i)) (q i) (q' (nxt i)) (q (nxt i)) α β γ hs
            change ell_nxt i _ = α * ell_nxt i (q i) + β * ell_nxt i (q' (nxt i)) + γ * ell_nxt i (q (nxt i)) at hc
            rw [hc, hv_q'i1, hv_qi1] at he0
            have hα0 : α = 0 := by nlinarith
            exact ⟨γ, β, hγ, hβ, by linarith, by dsimp only [T₂]; rw [hα0]; simp [add_comm]⟩
        · rintro ⟨a, c, ha, hc, hac, rfl⟩
          have hlin := hDetCombo (b (nxt i)) (q (nxt i)) (q i) (q' (nxt i)) (q (nxt i)) 0 c a (by linarith)
          simp only [zero_smul, zero_add, zero_mul] at hlin
          change ell_nxt i (c • q' (nxt i) + a • q (nxt i)) =
            c * ell_nxt i (q' (nxt i)) + a * ell_nxt i (q (nxt i)) at hlin
          rw [add_comm, hlin, hv_q'i1, hv_qi1]; ring
      · rintro p (hp1 | hp2)
        · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriIntIff (T₁ i) (hDet_T1 i) p).mp hp1
          have hc := hDetCombo (b (nxt i)) (q (nxt i)) (q i) (q' i) (q' (nxt i)) α β γ hs
          change ell_nxt i _ = α * ell_nxt i (q i) + β * ell_nxt i (q' i) + γ * ell_nxt i (q' (nxt i)) at hc
          rw [hc, hv_q'i1]; nlinarith
        · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriIntIff (T₂ i) (hDet_T2 i) p).mp hp2
          have hc := hDetCombo (b (nxt i)) (q (nxt i)) (q i) (q' (nxt i)) (q (nxt i)) α β γ hs
          change ell_nxt i _ = α * ell_nxt i (q i) + β * ell_nxt i (q' (nxt i)) + γ * ell_nxt i (q (nxt i)) at hc
          rw [hc, hv_q'i1, hv_qi1]; nlinarith
      · rintro p (hp1 | hp2)
        · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (T₁ (nxt i)) p).mp hp1
          have hc := hDetCombo (b (nxt i)) (q (nxt i)) (q (nxt i)) (q' (nxt i)) (q' (nxt (nxt i))) α β γ hs
          change ell_nxt i _ = α * ell_nxt i (q (nxt i)) + β * ell_nxt i (q' (nxt i)) + γ * ell_nxt i (q' (nxt (nxt i))) at hc
          rw [hc, hv_qi1, hv_q'i1]; nlinarith
        · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (T₂ (nxt i)) p).mp hp2
          have hc := hDetCombo (b (nxt i)) (q (nxt i)) (q (nxt i)) (q' (nxt (nxt i))) (q (nxt (nxt i))) α β γ hs
          change ell_nxt i _ = α * ell_nxt i (q (nxt i)) + β * ell_nxt i (q' (nxt (nxt i))) + γ * ell_nxt i (q (nxt (nxt i))) at hc
          rw [hc, hv_qi1]; nlinarith
      · intro p hp
        constructor
        · intro he0
          rcases hp with hp1 | hp2
          · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (T₁ (nxt i)) p).mp hp1
            have hc := hDetCombo (b (nxt i)) (q (nxt i)) (q (nxt i)) (q' (nxt i)) (q' (nxt (nxt i))) α β γ hs
            change ell_nxt i _ = α * ell_nxt i (q (nxt i)) + β * ell_nxt i (q' (nxt i)) + γ * ell_nxt i (q' (nxt (nxt i))) at hc
            rw [hc, hv_qi1, hv_q'i1] at he0
            have hγ0 : γ = 0 := by nlinarith
            exact ⟨α, β, hα, hβ, by linarith, by dsimp only [T₁]; rw [hγ0]; simp⟩
          · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (T₂ (nxt i)) p).mp hp2
            have hc := hDetCombo (b (nxt i)) (q (nxt i)) (q (nxt i)) (q' (nxt (nxt i))) (q (nxt (nxt i))) α β γ hs
            change ell_nxt i _ = α * ell_nxt i (q (nxt i)) + β * ell_nxt i (q' (nxt (nxt i))) + γ * ell_nxt i (q (nxt (nxt i))) at hc
            rw [hc, hv_qi1] at he0
            have hβ0 : β = 0 := by nlinarith
            have hγ0 : γ = 0 := by nlinarith
            have hα1 : α = 1 := by linarith
            dsimp only [T₂]; rw [hα1, hβ0, hγ0]; simpa using left_mem_segment ℝ (q (nxt i)) (q' (nxt i))
        · rintro ⟨a, c, ha, hc, hac, rfl⟩
          have hlin := hDetCombo (b (nxt i)) (q (nxt i)) (q (nxt i)) (q' (nxt i)) (q' (nxt (nxt i))) a c 0 (by linarith)
          simp only [zero_smul, add_zero, zero_mul] at hlin
          change ell_nxt i _ = a * ell_nxt i (q (nxt i)) + c * ell_nxt i (q' (nxt i)) at hlin
          rw [hlin, hv_qi1, hv_q'i1]; ring
      · rintro p (hp1 | hp2)
        · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriIntIff (T₁ (nxt i)) (hDet_T1 (nxt i)) p).mp hp1
          have hc := hDetCombo (b (nxt i)) (q (nxt i)) (q (nxt i)) (q' (nxt i)) (q' (nxt (nxt i))) α β γ hs
          change ell_nxt i _ = α * ell_nxt i (q (nxt i)) + β * ell_nxt i (q' (nxt i)) + γ * ell_nxt i (q' (nxt (nxt i))) at hc
          rw [hc, hv_qi1, hv_q'i1]; nlinarith
        · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriIntIff (T₂ (nxt i)) (hDet_T2 (nxt i)) p).mp hp2
          have hc := hDetCombo (b (nxt i)) (q (nxt i)) (q (nxt i)) (q' (nxt (nxt i))) (q (nxt (nxt i))) α β γ hs
          change ell_nxt i _ = α * ell_nxt i (q (nxt i)) + β * ell_nxt i (q' (nxt (nxt i))) + γ * ell_nxt i (q (nxt (nxt i))) at hc
          rw [hc, hv_qi1]; nlinarith
    have hTrapAdjInter : ∀ i : Fin n,
        Trap i ∩ Trap (nxt i) = segment ℝ (q (nxt i)) (q' (nxt i)) := by
      intro i
      obtain ⟨hLe, hEq1, _, hGe, _, _⟩ := hEllAdj i
      ext p
      constructor
      · rintro ⟨hpi, hpi1⟩
        exact (hEq1 p hpi).mp (le_antisymm (hLe p hpi) (hGe p hpi1))
      · intro hp_seg
        rcases hp_seg with ⟨a, c, ha, hc, hac, rfl⟩
        exact ⟨Or.inr ((hTriCombo (T₂ i) _).mpr ⟨0, c, a, le_rfl, hc, ha, by linarith, by dsimp [T₂]; simp [add_comm]⟩),
               Or.inl ((hTriCombo (T₁ (nxt i)) _).mpr ⟨a, c, 0, ha, hc, le_rfl, by linarith, by dsimp [T₁]; simp⟩)⟩
    have hSimp_rim : IsSimplePoly2D C₂_rim := by
      refine ⟨by rw [hLen_rim]; exact hn3, ?_, ?_, ?_⟩
      · rintro ⟨iv, hiv⟩
        let k : Fin n := ⟨iv, hLen_rim ▸ hiv⟩
        dsimp only
        rw [hGet_rim k hiv, hGet_rim_nxt k _]
        intro heq
        have h0 : (L' k) • u k = 0 := by rw [← hRimDiff k, heq, sub_self]
        have hu0 : u k = 0 := (smul_eq_zero.mp h0).resolve_left (ne_of_gt (hL'_pos k))
        have h1 : (u k).1 = 0 := congrArg Prod.fst hu0
        have h2 : (u k).2 = 0 := congrArg Prod.snd hu0
        have := hu_sq k; rw [h1, h2] at this; norm_num at this
      · rintro ⟨iv, hiv⟩ p ⟨hp_s1, hp_s2⟩
        let k : Fin n := ⟨iv, hLen_rim ▸ hiv⟩
        dsimp only at hp_s1 hp_s2 ⊢
        rw [hGet_rim k hiv, hGet_rim_nxt k _] at hp_s1
        rw [hGet_rim_nxt k _, hGet_rim_nxt2 k _] at hp_s2
        have hp_t1 : p ∈ Trap k ∧ h_nrm k p = τ := ((hTrapHeight k p).2.2.1).mpr hp_s1
        have hp_t2 : p ∈ Trap (nxt k) ∧ h_nrm (nxt k) p = τ := ((hTrapHeight (nxt k) p).2.2.1).mpr hp_s2
        have hp_miter : p ∈ segment ℝ (q (nxt k)) (q' (nxt k)) := by
          rw [← hTrapAdjInter k]; exact ⟨hp_t1.1, hp_t2.1⟩
        rcases hp_miter with ⟨a, s, ha, hs, has, rfl⟩
        have hh_val : h_nrm (nxt k) (a • q (nxt k) + s • q' (nxt k)) = s * τ := by
          have hlin := hDotCombo (nrm (nxt k)) (q (nxt k)) (q (nxt k)) (q' (nxt k)) (q' (nxt k)) a s 0 (by linarith)
          simp only [zero_smul, add_zero, zero_mul] at hlin
          change h_nrm (nxt k) _ = a * h_nrm (nxt k) (q (nxt k)) + s * h_nrm (nxt k) (q' (nxt k)) at hlin
          rw [hlin, (hh_verts (nxt k)).1, (hh_verts (nxt k)).2.2.1]; ring
        have hs_mul : s * τ = 1 * τ := by rw [one_mul, ← hh_val, hp_t2.2]
        have hs1 : s = 1 := mul_right_cancel₀ (ne_of_gt hτ_pos) hs_mul
        have ha0 : a = 0 := by linarith
        rw [Set.mem_singleton_iff, hGet_rim_nxt k _, ha0, hs1]; simp
      · rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij hij1 hji1
        dsimp only at hij hij1 hji1 ⊢
        let ki : Fin n := ⟨iv, hLen_rim ▸ hiv⟩
        let kj : Fin n := ⟨jv, hLen_rim ▸ hjv⟩
        rw [hGet_rim ki hiv, hGet_rim_nxt ki _, hGet_rim kj hjv, hGet_rim_nxt kj _]
        have hSub1 : segment ℝ (q' ki) (q' (nxt ki)) ⊆ Trap ki :=
          fun p hp => (((hTrapHeight ki p).2.2.1).mpr hp).1
        have hSub2 : segment ℝ (q' kj) (q' (nxt kj)) ⊆ Trap kj :=
          fun p hp => (((hTrapHeight kj p).2.2.1).mpr hp).1
        exact (hTrapDisjNonAdj ki kj
          (fun h => hij (congrArg (fun u : Fin n => u.val) h))
          (fun h => hij1 (by rw [hLen_rim]; exact congrArg (fun u : Fin n => u.val) h))
          (fun h => hji1 (by rw [hLen_rim]; exact congrArg (fun u : Fin n => u.val) h))).mono hSub1 hSub2
    have hTrapInterEdges : ∀ i : Fin n,
        Trap i ∩ polyEdgeSet2D Q = edgeSeg i ∧
        Trap i ∩ polyEdgeSet2D C₂_rim = segment ℝ (q' i) (q' (nxt i)) := by
      intro i
      refine ⟨?_, ?_⟩
      · ext p
        constructor
        · rintro ⟨hpi, hp_edge⟩
          rcases Set.mem_iUnion.mp hp_edge with ⟨j, hpj⟩
          have hpj_trap : p ∈ Trap j ∧ h_nrm j p = 0 := ((hTrapHeight j p).2.1).mpr hpj
          by_cases hij : i = j
          · rw [← hij] at hpj; exact hpj
          · by_cases h1 : nxt i = j
            · rw [← h1] at hpj_trap
              have hp_m : p ∈ segment ℝ (q (nxt i)) (q' (nxt i)) := by
                rw [← hTrapAdjInter i]; exact ⟨hpi, hpj_trap.1⟩
              rcases hp_m with ⟨a, s, ha, hs, has, rfl⟩
              have hh_val : h_nrm (nxt i) (a • q (nxt i) + s • q' (nxt i)) = s * τ := by
                have hlin := hDotCombo (nrm (nxt i)) (q (nxt i)) (q (nxt i)) (q' (nxt i)) (q' (nxt i)) a s 0 (by linarith)
                simp only [zero_smul, add_zero, zero_mul] at hlin
                change h_nrm (nxt i) _ = a * h_nrm (nxt i) (q (nxt i)) + s * h_nrm (nxt i) (q' (nxt i)) at hlin
                rw [hlin, (hh_verts (nxt i)).1, (hh_verts (nxt i)).2.2.1]; ring
              have hs0 : s = 0 := (mul_eq_zero.mp (hh_val.symm.trans hpj_trap.2)).resolve_right (ne_of_gt hτ_pos)
              have ha1 : a = 1 := by linarith
              rw [ha1, hs0]; simpa using right_mem_segment ℝ (q i) (q (nxt i))
            · by_cases h2 : nxt j = i
              · rw [← h2] at hpi ⊢
                have hp_m : p ∈ segment ℝ (q (nxt j)) (q' (nxt j)) := by
                  rw [← hTrapAdjInter j]; exact ⟨hpj_trap.1, hpi⟩
                rcases hp_m with ⟨a, s, ha, hs, has, rfl⟩
                have hh_val : h_nrm j (a • q (nxt j) + s • q' (nxt j)) = s * τ := by
                  have hlin := hDotCombo (nrm j) (q j) (q (nxt j)) (q' (nxt j)) (q' (nxt j)) a s 0 (by linarith)
                  simp only [zero_smul, add_zero, zero_mul] at hlin
                  change h_nrm j _ = a * h_nrm j (q (nxt j)) + s * h_nrm j (q' (nxt j)) at hlin
                  rw [hlin, (hh_verts j).2.1, (hh_verts j).2.2.2]; ring
                have hs0 : s = 0 := (mul_eq_zero.mp (hh_val.symm.trans hpj_trap.2)).resolve_right (ne_of_gt hτ_pos)
                have ha1 : a = 1 := by linarith
                rw [ha1, hs0]; simpa using left_mem_segment ℝ (q (nxt j)) (q (nxt (nxt j)))
              · exact False.elim (Set.disjoint_left.mp (hTrapDisjNonAdj i j hij h1 h2) hpi hpj_trap.1)
        · intro hp_seg
          exact ⟨(((hTrapHeight i p).2.1).mpr hp_seg).1, Set.mem_iUnion.mpr ⟨i, hp_seg⟩⟩
      · ext p
        constructor
        · rintro ⟨hpi, hp_edge⟩
          rcases Set.mem_iUnion.mp hp_edge with ⟨⟨j0v, hj0⟩, hpj0⟩
          dsimp only at hpj0
          let j : Fin n := ⟨j0v, hLen_rim ▸ hj0⟩
          rw [hGet_rim j hj0, hGet_rim_nxt j _] at hpj0
          have hpj_trap : p ∈ Trap j ∧ h_nrm j p = τ := ((hTrapHeight j p).2.2.1).mpr hpj0
          by_cases hij : i = j
          · rw [← hij] at hpj0; exact hpj0
          · by_cases h1 : nxt i = j
            · rw [← h1] at hpj_trap
              have hp_m : p ∈ segment ℝ (q (nxt i)) (q' (nxt i)) := by
                rw [← hTrapAdjInter i]; exact ⟨hpi, hpj_trap.1⟩
              rcases hp_m with ⟨a, s, ha, hs, has, rfl⟩
              have hh_val : h_nrm (nxt i) (a • q (nxt i) + s • q' (nxt i)) = s * τ := by
                have hlin := hDotCombo (nrm (nxt i)) (q (nxt i)) (q (nxt i)) (q' (nxt i)) (q' (nxt i)) a s 0 (by linarith)
                simp only [zero_smul, add_zero, zero_mul] at hlin
                change h_nrm (nxt i) _ = a * h_nrm (nxt i) (q (nxt i)) + s * h_nrm (nxt i) (q' (nxt i)) at hlin
                rw [hlin, (hh_verts (nxt i)).1, (hh_verts (nxt i)).2.2.1]; ring
              have hs_mul : s * τ = 1 * τ := by rw [one_mul, ← hh_val, hpj_trap.2]
              have hs1 : s = 1 := mul_right_cancel₀ (ne_of_gt hτ_pos) hs_mul
              have ha0 : a = 0 := by linarith
              rw [ha0, hs1]; simpa using right_mem_segment ℝ (q' i) (q' (nxt i))
            · by_cases h2 : nxt j = i
              · rw [← h2] at hpi ⊢
                have hp_m : p ∈ segment ℝ (q (nxt j)) (q' (nxt j)) := by
                  rw [← hTrapAdjInter j]; exact ⟨hpj_trap.1, hpi⟩
                rcases hp_m with ⟨a, s, ha, hs, has, rfl⟩
                have hh_val : h_nrm j (a • q (nxt j) + s • q' (nxt j)) = s * τ := by
                  have hlin := hDotCombo (nrm j) (q j) (q (nxt j)) (q' (nxt j)) (q' (nxt j)) a s 0 (by linarith)
                  simp only [zero_smul, add_zero, zero_mul] at hlin
                  change h_nrm j _ = a * h_nrm j (q (nxt j)) + s * h_nrm j (q' (nxt j)) at hlin
                  rw [hlin, (hh_verts j).2.1, (hh_verts j).2.2.2]; ring
                have hs_mul : s * τ = 1 * τ := by rw [one_mul, ← hh_val, hpj_trap.2]
                have hs1 : s = 1 := mul_right_cancel₀ (ne_of_gt hτ_pos) hs_mul
                have ha0 : a = 0 := by linarith
                rw [ha0, hs1]; simpa using left_mem_segment ℝ (q' (nxt j)) (q' (nxt (nxt j)))
              · exact False.elim (Set.disjoint_left.mp (hTrapDisjNonAdj i j hij h1 h2) hpi hpj_trap.1)
        · intro hp_seg
          refine ⟨(((hTrapHeight i p).2.2.1).mpr hp_seg).1, ?_⟩
          refine Set.mem_iUnion.mpr ⟨⟨i.val, hLen_rim.symm ▸ i.isLt⟩, ?_⟩
          dsimp only
          rwa [hGet_rim i _, hGet_rim_nxt i _]
    have hDiagSep : ∀ i : Fin n,
        (∀ p ∈ triInt2D (T₁ i), det2D (q' (nxt i) - q i) (p - q i) < 0) ∧
        (∀ p ∈ triHull2D (T₂ i), 0 ≤ det2D (q' (nxt i) - q i) (p - q i)) ∧
        (∀ p ∈ triInt2D (T₂ i), 0 < det2D (q' (nxt i) - q i) (p - q i)) ∧
        (∀ p ∈ triHull2D (T₁ i), det2D (q' (nxt i) - q i) (p - q i) ≤ 0) := by
      intro i
      let w_d := q' (nxt i) - q i
      have hv0 : det2D w_d (q i - q i) = 0 := by rw [sub_self]; simp [det2D]
      have hv_diag : det2D w_d (q' (nxt i) - q i) = 0 := by dsimp [w_d, det2D]; ring
      have hv_q'i : det2D w_d (q' i - q i) = -det2D ((T₁ i).2.1 - (T₁ i).1) ((T₁ i).2.2 - (T₁ i).1) := by
        dsimp only [w_d, T₁, det2D]; ring
      have hv_qi1 : det2D w_d (q (nxt i) - q i) = det2D ((T₂ i).2.1 - (T₂ i).1) ((T₂ i).2.2 - (T₂ i).1) := rfl
      have hneg1 : det2D w_d (q' i - q i) < 0 := by rw [hv_q'i]; linarith [hDet_T1 i]
      have hpos2 : 0 < det2D w_d (q (nxt i) - q i) := by rw [hv_qi1]; exact hDet_T2 i
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriIntIff (T₁ i) (hDet_T1 i) p).mp hp
        have hc := hDetCombo w_d (q i) (q i) (q' i) (q' (nxt i)) α β γ hs
        rw [hv0, hv_diag] at hc; change det2D w_d _ = _ at hc; rw [hc]; nlinarith
      · intro p hp
        obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (T₂ i) p).mp hp
        have hc := hDetCombo w_d (q i) (q i) (q' (nxt i)) (q (nxt i)) α β γ hs
        rw [hv0, hv_diag] at hc; change det2D w_d _ = _ at hc; rw [hc]; nlinarith
      · intro p hp
        obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriIntIff (T₂ i) (hDet_T2 i) p).mp hp
        have hc := hDetCombo w_d (q i) (q i) (q' (nxt i)) (q (nxt i)) α β γ hs
        rw [hv0, hv_diag] at hc; change det2D w_d _ = _ at hc; rw [hc]; nlinarith
      · intro p hp
        obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := (hTriCombo (T₁ i) p).mp hp
        have hc := hDetCombo w_d (q i) (q i) (q' i) (q' (nxt i)) α β γ hs
        rw [hv0, hv_diag] at hc; change det2D w_d _ = _ at hc; rw [hc]; nlinarith
    have hTriIntNotOtherHull : ∀ a b : Fin collarTris.length, a ≠ b →
        Disjoint (triInt2D (collarTris[a.val]'a.isLt)) (triHull2D (collarTris[b.val]'b.isLt)) := by
      intro a b hab
      have hlen_ct : collarTris.length = 2 * n := List.length_ofFn
      let ia : Fin n := ⟨a.val / 2, by omega⟩
      let ib : Fin n := ⟨b.val / 2, by omega⟩
      have ha_get : collarTris[a.val]'a.isLt = if a.val % 2 = 0 then T₁ ia else T₂ ia := by
        simp [collarTris, ia]
      have hb_get : collarTris[b.val]'b.isLt = if b.val % 2 = 0 then T₁ ib else T₂ ib := by
        simp [collarTris, ib]
      have ha_in_int : triInt2D (collarTris[a.val]'a.isLt) ⊆ triInt2D (T₁ ia) ∪ triInt2D (T₂ ia) := by
        rw [ha_get]; by_cases h : a.val % 2 = 0 <;> simp [h, Set.subset_union_left, Set.subset_union_right]
      have hb_in_trap : triHull2D (collarTris[b.val]'b.isLt) ⊆ Trap ib := by
        rw [hb_get]; by_cases h : b.val % 2 = 0 <;> simp [h, Trap, Set.subset_union_left, Set.subset_union_right]
      by_cases h_eq_i : ia = ib
      · have hib_eq : ib = ia := h_eq_i.symm
        rw [ha_get, hb_get, hib_eq]
        have hpar : (a.val % 2 = 0 ∧ b.val % 2 ≠ 0) ∨ (a.val % 2 ≠ 0 ∧ b.val % 2 = 0) := by
          have hdiv : a.val / 2 = b.val / 2 := congrArg Fin.val h_eq_i
          have hne_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
          omega
        rcases hpar with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
        · simp only [ha0, hb1, ↓reduceIte]
          rw [Set.disjoint_left]; intro p hp1 hp2
          linarith [(hDiagSep ia).1 p hp1, (hDiagSep ia).2.1 p hp2]
        · simp only [ha1, hb0, ↓reduceIte]
          rw [Set.disjoint_left]; intro p hp1 hp2
          linarith [(hDiagSep ia).2.2.1 p hp1, (hDiagSep ia).2.2.2 p hp2]
      · by_cases h1 : nxt ia = ib
        · rw [Set.disjoint_left]; intro p hpa hpb
          have hlt := (hEllAdj ia).2.2.1 p (ha_in_int hpa)
          have hge := (hEllAdj ia).2.2.2.1 p (h1 ▸ hb_in_trap hpb)
          linarith
        · by_cases h2 : nxt ib = ia
          · rw [Set.disjoint_left]; intro p hpa hpb
            have hgt := (hEllAdj ib).2.2.2.2.2 p (h2 ▸ ha_in_int hpa)
            have hle := (hEllAdj ib).1 p (hb_in_trap hpb)
            linarith
          · exact (hTrapDisjNonAdj ia ib h_eq_i h1 h2).mono
              (fun p hp => by
                rcases ha_in_int hp with h | h
                · exact Or.inl h.1
                · exact Or.inr h.1)
              hb_in_trap
    have hDisjCollarInt : ∀ i j : Fin collarTris.length, i ≠ j →
        Disjoint (triInt2D (collarTris[i.val]'i.isLt)) (triInt2D (collarTris[j.val]'j.isLt)) :=
      fun i j hij => (hTriIntNotOtherHull i j hij).mono_right (fun _ hp => hp.1)
    let P : Fin n → Set (ℝ × ℝ) := fun i => Trap i \ polyEdgeSet2D Q
    have hP_eq_pos : ∀ (i : Fin n) (p : ℝ × ℝ), p ∈ P i ↔ p ∈ Trap i ∧ 0 < h_nrm i p := by
      intro i p
      constructor
      · rintro ⟨hpi, hp_ne⟩
        have hge0 := ((hTrapHeight i p).1 hpi).1
        rcases lt_or_eq_of_le hge0 with hpos | hz
        · exact ⟨hpi, hpos⟩
        · exfalso
          have hp_e : p ∈ edgeSeg i := ((hTrapHeight i p).2.1).mp ⟨hpi, hz.symm⟩
          exact hp_ne (Set.mem_iUnion.mpr ⟨i, hp_e⟩)
      · rintro ⟨hpi, hpos⟩
        refine ⟨hpi, ?_⟩
        intro hp_e
        have hp_ei : p ∈ edgeSeg i := by
          rw [← (hTrapInterEdges i).1]; exact ⟨hpi, hp_e⟩
        have hz := (((hTrapHeight i p).2.1).mpr hp_ei).2
        linarith
    have hPreP : ∀ i : Fin n, IsPreconnected (P i) := by
      intro i
      let P₁_set : Set (ℝ × ℝ) := {p ∈ triHull2D (T₁ i) | 0 < h_nrm i p}
      let P₂_set : Set (ℝ × ℝ) := {p ∈ triHull2D (T₂ i) | 0 < h_nrm i p}
      have hEqP : P i = P₁_set ∪ P₂_set := by
        ext p; rw [hP_eq_pos]
        simp only [Trap, P₁_set, P₂_set, Set.mem_union, Set.mem_setOf_eq]
        tauto
      have hConvH : Convex ℝ {p : ℝ × ℝ | 0 < h_nrm i p} := by
        intro x hx y hy a c ha hc hac
        have hlin := hDotCombo (nrm i) (q i) x y y a c 0 (by linarith)
        simp only [zero_smul, add_zero, zero_mul] at hlin
        change 0 < h_nrm i (a • x + c • y)
        change h_nrm i (a • x + c • y) = a * h_nrm i x + c * h_nrm i y at hlin
        rw [hlin]
        rcases lt_or_eq_of_le ha with ha_pos | rfl
        · have : 0 < a * h_nrm i x := mul_pos ha_pos hx
          have : 0 ≤ c * h_nrm i y := mul_nonneg hc (le_of_lt hy)
          linarith
        · have hc1 : c = 1 := by linarith
          rw [zero_mul, zero_add, hc1, one_mul]; exact hy
      have hPre1 : IsPreconnected P₁_set := ((convex_convexHull ℝ _).inter hConvH).isPreconnected
      have hPre2 : IsPreconnected P₂_set := ((convex_convexHull ℝ _).inter hConvH).isPreconnected
      have hq'_1 : q' (nxt i) ∈ P₁_set :=
        ⟨subset_convexHull ℝ _ (by simp [T₁]), by rw [(hh_verts i).2.2.2]; exact hτ_pos⟩
      have hq'_2 : q' (nxt i) ∈ P₂_set :=
        ⟨subset_convexHull ℝ _ (by simp [T₂]), by rw [(hh_verts i).2.2.2]; exact hτ_pos⟩
      rw [hEqP]
      exact hPre1.union (q' (nxt i)) hq'_1 hq'_2 hPre2
    have hPrePUnion : (⋃ i : Fin n, P i).Nonempty ∧ IsPreconnected (⋃ i : Fin n, P i) := by
      have hq'0 : q' ⟨0, hn0⟩ ∈ P ⟨0, hn0⟩ := by
        rw [hP_eq_pos]
        exact ⟨Or.inl (subset_convexHull ℝ _ (by simp [T₁])), by rw [(hh_verts ⟨0, hn0⟩).2.2.1]; exact hτ_pos⟩
      refine ⟨⟨q' ⟨0, hn0⟩, Set.mem_iUnion.mpr ⟨⟨0, hn0⟩, hq'0⟩⟩, ?_⟩
      let pref : ∀ k : ℕ, k ≤ n → Set (ℝ × ℝ) :=
        fun k hk => ⋃ j : Fin k, P ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
      have hInd : ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ n, IsPreconnected (pref k hk) := by
        intro k hk1
        induction k with
        | zero => omega
        | succ m ih =>
          intro hm1
          by_cases hm0 : m = 0
          · subst hm0
            have hEq1 : pref 1 hm1 = P ⟨0, hn0⟩ := by
              ext p; simp only [pref, Set.mem_iUnion]
              constructor
              · rintro ⟨j, hpj⟩
                have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
                simpa [hj0] using hpj
              · intro hp0; exact ⟨⟨0, Nat.zero_lt_one⟩, hp0⟩
            rw [hEq1]; exact hPreP ⟨0, hn0⟩
          · have hm_ge1 : 1 ≤ m := by omega
            have hm_le : m ≤ n := by omega
            have hEqSucc : pref (m + 1) hm1 = pref m hm_le ∪ P ⟨m, hm1⟩ := by
              ext p; simp only [pref, Set.mem_iUnion, Set.mem_union]
              constructor
              · rintro ⟨j, hpj⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp j.isLt with hlt | heq
                · exact Or.inl ⟨⟨j.val, hlt⟩, hpj⟩
                · exact Or.inr (by simpa [heq] using hpj)
              · rintro (⟨j, hpj⟩ | hpm)
                · exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hpj⟩
                · exact ⟨⟨m, Nat.lt_succ_self m⟩, hpm⟩
            rw [hEqSucc]
            let i_prev : Fin n := ⟨m - 1, by omega⟩
            have hnxt_prev : nxt i_prev = ⟨m, hm1⟩ := by
              apply Fin.ext; dsimp only [nxt, i_prev]
              have : m - 1 + 1 = m := by omega
              rw [this, Nat.mod_eq_of_lt hm1]
            have hmem_left : q' ⟨m, hm1⟩ ∈ pref m hm_le := by
              refine Set.mem_iUnion.mpr ⟨⟨m - 1, by omega⟩, ?_⟩
              change q' ⟨m, hm1⟩ ∈ P i_prev
              rw [← hnxt_prev, hP_eq_pos]
              exact ⟨Or.inl (subset_convexHull ℝ _ (by simp [T₁])),
                by rw [(hh_verts i_prev).2.2.2]; exact hτ_pos⟩
            have hmem_right : q' ⟨m, hm1⟩ ∈ P ⟨m, hm1⟩ := by
              rw [hP_eq_pos]
              exact ⟨Or.inl (subset_convexHull ℝ _ (by simp [T₁])),
                by rw [(hh_verts ⟨m, hm1⟩).2.2.1]; exact hτ_pos⟩
            exact (ih hm_ge1 hm_le).union (q' ⟨m, hm1⟩) hmem_left hmem_right (hPreP ⟨m, hm1⟩)
      have hEqAll : pref n le_rfl = ⋃ i : Fin n, P i := rfl
      rw [← hEqAll]
      exact hInd n (by omega) le_rfl
    have hWRayZeroOnP : ∀ (i : Fin n), ∀ p ∈ P i, wRay Q p = 0 := by
      intro i p hp
      obtain ⟨δ₀, hδ₀, hJump⟩ := hWind.2.2.2.1 Q hSimp_Q i
      let mid : ℝ × ℝ := (1 / 2 : ℝ) • q i + (1 / 2 : ℝ) • q (nxt i)
      let nL : ℝ × ℝ := (-((q (nxt i)).2 - (q i).2), (q (nxt i)).1 - (q i).1)
      have hnL_eq : nL = -(L i) • nrm i := by
        have hdL := hd_eq_Lu i
        have h1 := congrArg Prod.fst hdL
        have h2 := congrArg Prod.snd hdL
        dsimp only [d, nL, nrm] at h1 h2 ⊢
        ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 ⊢ <;> linarith
      let δ : ℝ := min (δ₀ / 2) (r_strip / (2 * L i))
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hr_strip_pos (by linarith [hL_pos i]))
      have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      obtain ⟨hp_plus_ne, hp_minus_ne, hDiff1⟩ := hJump δ hδ_pos hδ_lt
      change wRay Q (mid + δ • nL) - wRay Q (mid - δ • nL) = 1 at hDiff1
      have hw_plus := (hOff_Q (mid + δ • nL) hp_plus_ne).2
      have hw_minus := (hOff_Q (mid - δ • nL) hp_minus_ne).2
      have hw_minus_0 : wRay Q (mid - δ • nL) = 0 := by
        rcases hw_plus with h0 | h1 <;> rcases hw_minus with h0' | h1' <;> omega
      let R_strip : Set (ℝ × ℝ) :=
        {x | ∃ ξ ∈ Set.Ioo (L i / 4) (3 * L i / 4), ∃ ζ ∈ Set.Ioo (0 : ℝ) r_strip,
          x = q i + ξ • u i + ζ • nrm i}
      have hConvStrip : Convex ℝ R_strip := by
        rintro _ ⟨ξ₁, ⟨hξ₁a, hξ₁b⟩, ζ₁, ⟨hζ₁a, hζ₁b⟩, rfl⟩
               _ ⟨ξ₂, ⟨hξ₂a, hξ₂b⟩, ζ₂, ⟨hζ₂a, hζ₂b⟩, rfl⟩ a c ha hc hac
        have hξ_lo : L i / 4 < a * ξ₁ + c * ξ₂ := by
          rcases lt_or_eq_of_le ha with hap | rfl
          · have h1 : a * (L i / 4) < a * ξ₁ := mul_lt_mul_of_pos_left hξ₁a hap
            have h2 : c * (L i / 4) ≤ c * ξ₂ := mul_le_mul_of_nonneg_left (le_of_lt hξ₂a) hc
            linarith [show a * (L i / 4) + c * (L i / 4) = (a + c) * (L i / 4) by ring,
                      show (a + c) * (L i / 4) = L i / 4 by rw [hac, one_mul]]
          · have hc1 : c = 1 := by linarith
            rw [zero_mul, zero_add, hc1, one_mul]; exact hξ₂a
        have hξ_hi : a * ξ₁ + c * ξ₂ < 3 * L i / 4 := by
          rcases lt_or_eq_of_le ha with hap | rfl
          · have h1 : a * ξ₁ < a * (3 * L i / 4) := mul_lt_mul_of_pos_left hξ₁b hap
            have h2 : c * ξ₂ ≤ c * (3 * L i / 4) := mul_le_mul_of_nonneg_left (le_of_lt hξ₂b) hc
            linarith [show a * (3 * L i / 4) + c * (3 * L i / 4) = (a + c) * (3 * L i / 4) by ring,
                      show (a + c) * (3 * L i / 4) = 3 * L i / 4 by rw [hac, one_mul]]
          · have hc1 : c = 1 := by linarith
            rw [zero_mul, zero_add, hc1, one_mul]; exact hξ₂b
        have hζ_lo : 0 < a * ζ₁ + c * ζ₂ := by
          rcases lt_or_eq_of_le ha with hap | rfl
          · linarith [mul_pos hap hζ₁a, mul_nonneg hc (le_of_lt hζ₂a)]
          · have hc1 : c = 1 := by linarith
            rw [zero_mul, zero_add, hc1, one_mul]; exact hζ₂a
        have hζ_hi : a * ζ₁ + c * ζ₂ < r_strip := by
          rcases lt_or_eq_of_le ha with hap | rfl
          · have h1 : a * ζ₁ < a * r_strip := mul_lt_mul_of_pos_left hζ₁b hap
            have h2 : c * ζ₂ ≤ c * r_strip := mul_le_mul_of_nonneg_left (le_of_lt hζ₂b) hc
            linarith [show a * r_strip + c * r_strip = (a + c) * r_strip by ring,
                      show (a + c) * r_strip = r_strip by rw [hac, one_mul]]
          · have hc1 : c = 1 := by linarith
            rw [zero_mul, zero_add, hc1, one_mul]; exact hζ₂b
        refine ⟨a * ξ₁ + c * ξ₂, ⟨hξ_lo, hξ_hi⟩, a * ζ₁ + c * ζ₂, ⟨hζ_lo, hζ_hi⟩, ?_⟩
        have ha' : a = 1 - c := by linarith
        rw [ha']
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hDisjStrip : Disjoint R_strip (polyEdgeSet2D Q) := by
        rw [Set.disjoint_left]
        rintro _ ⟨ξ, ⟨hξ1, hξ2⟩, ζ, ⟨hζ1, hζ2⟩, rfl⟩ hx_edge
        rcases Set.mem_iUnion.mp hx_edge with ⟨j, hxj⟩
        change _ ∈ edgeSeg j at hxj
        by_cases hji : j = i
        · rw [hji] at hxj
          have hh0 : h_nrm i (q i + ξ • u i + ζ • nrm i) = 0 :=
            (((hTrapHeight i _).2.1).mpr hxj).2
          have hh_eq : h_nrm i (q i + ξ • u i + ζ • nrm i) = ζ := by
            dsimp only [h_nrm]
            have hsub : q i + ξ • u i + ζ • nrm i - q i = ξ • u i + ζ • nrm i := by abel
            rw [hsub]
            have : dot2D (nrm i) (ξ • u i + ζ • nrm i) =
                ξ * dot2D (nrm i) (u i) + ζ * dot2D (nrm i) (nrm i) := by
              simp [dot2D, smul_eq_mul]; ring
            rw [this, (hDot_un i).2, (hDot_uu i).2]; ring
          linarith
        · let α := ξ / L i
          let p_base := (1 - α) • q i + α • q (nxt i)
          have hp_base_mid : p_base ∈ E_mid i := by
            refine ⟨α, ⟨?_, ?_⟩, rfl⟩
            · exact (le_div_iff₀ (hL_pos i)).mpr (by linarith)
            · exact (div_le_iff₀ (hL_pos i)).mpr (by linarith)
          have hp_base_eq : p_base = q i + ξ • u i := by
            dsimp only [p_base]
            rw [hq_nxt i, smul_add, smul_smul, div_mul_cancel₀ ξ (ne_of_gt (hL_pos i)),
                sub_smul, one_smul]
            abel
          have hdist_lt : ‖mkCubePt (q i + ξ • u i + ζ • nrm i) 0 - mkCubePt p_base 0‖ < r_strip := by
            rw [hp_base_eq, hMkSub0, add_sub_cancel_left, hMkSmul0, norm_smul,
                Real.norm_of_nonneg (le_of_lt hζ1)]
            have hn_norm : ‖mkCubePt (nrm i) 0‖ = 1 := by
              have hsq := hNormMk0_sq (nrm i)
              rw [hnrm_sq i] at hsq
              nlinarith [norm_nonneg (mkCubePt (nrm i) 0)]
            rw [hn_norm, mul_one]; exact hζ2
          have hge := hr_strip_le i j hji p_base hp_base_mid _ hxj
          rw [norm_sub_rev] at hdist_lt
          linarith
      have hp_minus_strip : mid - δ • nL ∈ R_strip := by
        refine ⟨L i / 2, ⟨by linarith [hL_pos i], by linarith [hL_pos i]⟩,
                δ * L i, ⟨mul_pos hδ_pos (hL_pos i), ?_⟩, ?_⟩
        · have hle : δ ≤ r_strip / (2 * L i) := min_le_right _ _
          have := (le_div_iff₀ (by linarith [hL_pos i])).mp hle
          linarith [mul_pos hδ_pos (hL_pos i)]
        · dsimp only [mid]
          rw [hq_nxt i, hnL_eq]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      let c₂ : ℝ × ℝ := (1 / 3 : ℝ) • q i + (1 / 3 : ℝ) • q' (nxt i) + (1 / 3 : ℝ) • q (nxt i)
      have hc₂_strip : c₂ ∈ R_strip := by
        let σR := dot2D (b (nxt i)) (u i)
        refine ⟨(2 / 3) * L i + (τ / 3) * σR, ⟨?_, ?_⟩,
                τ / 3, ⟨by linarith, by linarith⟩, ?_⟩
        · have hle : τ ≤ L i / (8 * (1 + |dot2D (b i) (u i)| + |σR|)) :=
            le_trans (hτ_le_alg i) (min_le_left _ _)
          let D_bd := 1 + |dot2D (b i) (u i)| + |σR|
          have hD_pos : 0 < D_bd := by dsimp [D_bd]; linarith [abs_nonneg (dot2D (b i) (u i)), abs_nonneg σR]
          have hmul : τ * (8 * D_bd) ≤ L i := (le_div_iff₀ (by linarith)).mp hle
          have h1 : -(D_bd - 1) ≤ σR := by dsimp [D_bd]; linarith [neg_le_abs σR, abs_nonneg (dot2D (b i) (u i))]
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ τ / 3 by linarith)
          have heq_r : (τ / 3) * (-(D_bd - 1)) = -(τ * (8 * D_bd)) / 24 + τ / 3 := by ring
          linarith [hL_pos i]
        · have hle : τ ≤ L i / (8 * (1 + |dot2D (b i) (u i)| + |σR|)) :=
            le_trans (hτ_le_alg i) (min_le_left _ _)
          let D_bd := 1 + |dot2D (b i) (u i)| + |σR|
          have hD_pos : 0 < D_bd := by dsimp [D_bd]; linarith [abs_nonneg (dot2D (b i) (u i)), abs_nonneg σR]
          have hmul : τ * (8 * D_bd) ≤ L i := (le_div_iff₀ (by linarith)).mp hle
          have h1 : σR ≤ D_bd - 1 := by dsimp [D_bd]; linarith [le_abs_self σR, abs_nonneg (dot2D (b i) (u i))]
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ τ / 3 by linarith)
          have heq_r : (τ / 3) * (D_bd - 1) = (τ * (8 * D_bd)) / 24 - τ / 3 := by ring
          linarith [hL_pos i]
        · have hb2 := hBasisExp (b (nxt i)) i
          rw [hb_nxt_dot_nrm i, one_smul] at hb2
          dsimp only [c₂, q']
          rw [hq_nxt i, hb2]
          dsimp only [σR]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hc₂_P : c₂ ∈ P i := by
        rw [hP_eq_pos]
        have hc₂_int : c₂ ∈ triInt2D (T₂ i) :=
          (hTriIntIff (T₂ i) (hDet_T2 i) c₂).mpr ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
        exact ⟨Or.inr hc₂_int.1, ((hTrapHeight i c₂).2.2.2 (Or.inr hc₂_int)).1⟩
      have hc₂_w0 : wRay Q c₂ = 0 := by
        rw [hWind.2.2.1 Q hn3 R_strip hConvStrip.isPreconnected hDisjStrip c₂ hc₂_strip (mid - δ • nL) hp_minus_strip]
        exact hw_minus_0
      have hDisjP : Disjoint (P i) (polyEdgeSet2D Q) := Set.disjoint_sdiff_left
      rw [hWind.2.2.1 Q hn3 (P i) (hPreP i) hDisjP p hp c₂ hc₂_P]
      exact hc₂_w0
    have hDisjTrapIntQ : ∀ i : Fin n, Disjoint (Trap i) (jordanInt2D Q) := by
      intro i
      rw [Set.disjoint_left]
      intro p hpi ⟨hp_ne, hp_wnz⟩
      exact hp_wnz (hWRayZeroOnP i p ⟨hpi, hp_ne⟩)
    have hWRayTri : ∀ (A B C x : ℝ × ℝ),
        wRay [A, B, C] x = edgeCrossInt A B x + edgeCrossInt B C x + edgeCrossInt C A x := by
      intro A B C x
      rw [hWRaySum [A, B, C] x]
      change ∑ i : Fin 3,
        edgeCrossInt ([A, B, C][i.val]'i.isLt) ([A, B, C][(i.val + 1) % 3]'(Nat.mod_lt _ (by decide))) x = _
      rw [Fin.sum_univ_three]
      rfl
    have hTele : ∀ x : ℝ × ℝ,
        wRay C₂_rim x = wRay Q x +
          ∑ i : Fin n, (wRay [q i, q' i, q' (nxt i)] x + wRay [q i, q' (nxt i), q (nxt i)] x) := by
      intro x
      have hRimSum : wRay C₂_rim x = ∑ i : Fin n, edgeCrossInt (q' i) (q' (nxt i)) x := by
        rw [hWRaySum C₂_rim x]
        let eL : Fin n ≃ Fin C₂_rim.length :=
          ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hLen_rim.symm⟩,
           fun j => ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hLen_rim⟩,
           fun _ => rfl, fun _ => rfl⟩
        rw [← Equiv.sum_comp eL]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [eL, Equiv.coe_fn_mk]
        rw [hGet_rim i _, hGet_rim_nxt i _]
      have hQSum : wRay Q x = ∑ i : Fin n, edgeCrossInt (q i) (q (nxt i)) x :=
        hWRaySum Q x
      have hTriTerm : ∀ i : Fin n,
          wRay [q i, q' i, q' (nxt i)] x + wRay [q i, q' (nxt i), q (nxt i)] x =
            (edgeCrossInt (q' i) (q' (nxt i)) x - edgeCrossInt (q i) (q (nxt i)) x) +
            (edgeCrossInt (q i) (q' i) x - edgeCrossInt (q (nxt i)) (q' (nxt i)) x) := by
        intro i
        rw [hWRayTri, hWRayTri, hWind.1 (q' (nxt i)) (q i) x,
            hWind.1 (q' (nxt i)) (q (nxt i)) x, hWind.1 (q (nxt i)) (q i) x]
        ring
      have hShiftSum : ∑ i : Fin n, edgeCrossInt (q (nxt i)) (q' (nxt i)) x =
          ∑ i : Fin n, edgeCrossInt (q i) (q' i) x :=
        Equiv.Perm.sum_comp nxtPerm Finset.univ
          (fun j : Fin n => edgeCrossInt (q j) (q' j) x) (fun _ _ => Finset.mem_univ _)
      simp only [hTriTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hShiftSum, sub_self, add_zero]
      rw [hRimSum, hQSum]
      ring
    let U_col : Set (ℝ × ℝ) := ⋃ i : Fin n, Trap i
    have hTriWind1 : ∀ (i : Fin n) (x : ℝ × ℝ),
        (x ∉ triHull2D (T₁ i) → wRay [q i, q' i, q' (nxt i)] x = 0) ∧
        (x ∈ triInt2D (T₁ i) → wRay [q i, q' i, q' (nxt i)] x = 1) := by
      intro i x
      have hw := hWind.2.2.2.2.1 (q i) (q' i) (q' (nxt i)) 1 (Or.inl rfl)
        (by simpa using hDet_T1 i)
      exact ⟨hw.1 x, hw.2.1 x⟩
    have hTriWind2 : ∀ (i : Fin n) (x : ℝ × ℝ),
        (x ∉ triHull2D (T₂ i) → wRay [q i, q' (nxt i), q (nxt i)] x = 0) ∧
        (x ∈ triInt2D (T₂ i) → wRay [q i, q' (nxt i), q (nxt i)] x = 1) := by
      intro i x
      have hw := hWind.2.2.2.2.1 (q i) (q' (nxt i)) (q (nxt i)) 1 (Or.inl rfl)
        (by simpa using hDet_T2 i)
      exact ⟨hw.1 x, hw.2.1 x⟩
    have hCentRimWind1 : ∀ k : Fin collarTris.length,
        let T := collarTris[k.val]'k.isLt
        let c := (1 / 3 : ℝ) • T.1 + (1 / 3 : ℝ) • T.2.1 + (1 / 3 : ℝ) • T.2.2
        c ∈ triInt2D T ∧ wRay C₂_rim c = 1 := by
      intro k T c
      have hlen_ct : collarTris.length = 2 * n := List.length_ofFn
      have hDetT := hDet_all T (List.getElem_mem k.isLt)
      have hc_int : c ∈ triInt2D T :=
        (hTriIntIff T hDetT c).mpr ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
      refine ⟨hc_int, ?_⟩
      let i₀ : Fin n := ⟨k.val / 2, by omega⟩
      have hc_P : c ∈ P i₀ := by
        rw [hP_eq_pos]
        have hget : T = if k.val % 2 = 0 then T₁ i₀ else T₂ i₀ := by simp [T, collarTris, i₀]
        by_cases hk : k.val % 2 = 0
        · have hT1 : T = T₁ i₀ := by rw [hget]; simp [hk]
          have hc_i1 : c ∈ triInt2D (T₁ i₀) := hT1 ▸ hc_int
          exact ⟨Or.inl hc_i1.1, ((hTrapHeight i₀ c).2.2.2 (Or.inl hc_i1)).1⟩
        · have hT2 : T = T₂ i₀ := by rw [hget]; simp [hk]
          have hc_i2 : c ∈ triInt2D (T₂ i₀) := hT2 ▸ hc_int
          exact ⟨Or.inr hc_i2.1, ((hTrapHeight i₀ c).2.2.2 (Or.inr hc_i2)).1⟩
      rw [hTele c, hWRayZeroOnP i₀ c hc_P, zero_add]
      have hTerm : ∀ j : Fin n,
          wRay [q j, q' j, q' (nxt j)] c + wRay [q j, q' (nxt j), q (nxt j)] c =
            if j = i₀ then 1 else 0 := by
        intro j
        let j_even : Fin collarTris.length := ⟨2 * j.val, by omega⟩
        let j_odd : Fin collarTris.length := ⟨2 * j.val + 1, by omega⟩
        have hget_even : collarTris[j_even.val]'j_even.isLt = T₁ j := by
          have hm : (2 * j.val) % 2 = 0 := by omega
          have hd : (2 * j.val) / 2 = j.val := by omega
          simp [collarTris, j_even, hm, hd]
        have hget_odd : collarTris[j_odd.val]'j_odd.isLt = T₂ j := by
          have hm : (2 * j.val + 1) % 2 ≠ 0 := by omega
          have hd : (2 * j.val + 1) / 2 = j.val := by omega
          simp [collarTris, j_odd, hd]
        by_cases hji : j = i₀
        · simp only [hji, ↓reduceIte]
          by_cases hk : k.val % 2 = 0
          · have hk_eq : k = j_even := Fin.ext (by
              have hjv : j.val = i₀.val := congrArg Fin.val hji
              dsimp [j_even, i₀] at hjv ⊢; omega)
            have hc_1 : c ∈ triInt2D (T₁ i₀) := by rw [← hji, ← hget_even, ← hk_eq]; exact hc_int
            have hc_not2 : c ∉ triHull2D (T₂ i₀) := by
              rw [← hji, ← hget_odd]
              exact Set.disjoint_left.mp
                (hTriIntNotOtherHull k j_odd (by rw [hk_eq]; intro h; have := congrArg Fin.val h; dsimp [j_even, j_odd] at this; omega))
                hc_int
            rw [(hTriWind1 i₀ c).2 hc_1, (hTriWind2 i₀ c).1 hc_not2]; norm_num
          · have hk_eq : k = j_odd := Fin.ext (by
              have hjv : j.val = i₀.val := congrArg Fin.val hji
              dsimp [j_odd, i₀] at hjv ⊢; omega)
            have hc_2 : c ∈ triInt2D (T₂ i₀) := by rw [← hji, ← hget_odd, ← hk_eq]; exact hc_int
            have hc_not1 : c ∉ triHull2D (T₁ i₀) := by
              rw [← hji, ← hget_even]
              exact Set.disjoint_left.mp
                (hTriIntNotOtherHull k j_even (by rw [hk_eq]; intro h; have := congrArg Fin.val h; dsimp [j_even, j_odd] at this; omega))
                hc_int
            rw [(hTriWind1 i₀ c).1 hc_not1, (hTriWind2 i₀ c).2 hc_2]; norm_num
        · simp only [hji, ↓reduceIte]
          have hk_ne_even : k ≠ j_even := by
            intro h; apply hji; apply Fin.ext
            have hv := congrArg Fin.val h; dsimp [j_even, i₀] at hv ⊢; omega
          have hk_ne_odd : k ≠ j_odd := by
            intro h; apply hji; apply Fin.ext
            have hv := congrArg Fin.val h; dsimp [j_odd, i₀] at hv ⊢; omega
          have hc_not1 : c ∉ triHull2D (T₁ j) := by
            rw [← hget_even]; exact Set.disjoint_left.mp (hTriIntNotOtherHull k j_even hk_ne_even) hc_int
          have hc_not2 : c ∉ triHull2D (T₂ j) := by
            rw [← hget_odd]; exact Set.disjoint_left.mp (hTriIntNotOtherHull k j_odd hk_ne_odd) hc_int
          rw [(hTriWind1 j c).1 hc_not1, (hTriWind2 j c).1 hc_not2]; norm_num
      simp only [hTerm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hRimEdgeSubU : polyEdgeSet2D C₂_rim ⊆ U_col := by
      intro p hp
      rcases Set.mem_iUnion.mp hp with ⟨i0, hpi0⟩
      let i : Fin n := ⟨i0.val, hLen_rim ▸ i0.isLt⟩
      rw [hGet_rim i i0.isLt, hGet_rim_nxt i _] at hpi0
      exact Set.mem_iUnion.mpr ⟨i, (((hTrapHeight i p).2.2.1).mpr hpi0).1⟩
    have hQEdgeSubU : polyEdgeSet2D Q ⊆ U_col \ polyEdgeSet2D C₂_rim := by
      intro p hp
      rcases Set.mem_iUnion.mp hp with ⟨i, hpi⟩
      have hp_trap : p ∈ Trap i ∧ h_nrm i p = 0 := ((hTrapHeight i p).2.1).mpr hpi
      refine ⟨Set.mem_iUnion.mpr ⟨i, hp_trap.1⟩, ?_⟩
      intro hp_rim
      have hp_seg : p ∈ segment ℝ (q' i) (q' (nxt i)) := by
        rw [← (hTrapInterEdges i).2]; exact ⟨hp_trap.1, hp_rim⟩
      have hhτ := (((hTrapHeight i p).2.2.1).mpr hp_seg).2
      linarith
    have hWRayRimChar :
        (∀ x : ℝ × ℝ, x ∉ jordanDisk2D Q ∪ U_col → wRay C₂_rim x = 0) ∧
        (∀ x ∈ (jordanDisk2D Q ∪ U_col) \ polyEdgeSet2D C₂_rim, wRay C₂_rim x = 1) := by
      refine ⟨?_, ?_⟩
      · intro x hx_out
        have hx_not_disk : x ∉ jordanDisk2D Q := fun h => hx_out (Or.inl h)
        have hx_not_U : x ∉ U_col := fun h => hx_out (Or.inr h)
        have hx_not_edgeQ : x ∉ polyEdgeSet2D Q := fun h => hx_not_disk (Or.inl h)
        have hwQ0 : wRay Q x = 0 := by
          rcases (hOff_Q x hx_not_edgeQ).2 with h0 | h1
          · exact h0
          · exact absurd ((hOff_Q x hx_not_edgeQ).1.mpr h1) hx_not_disk
        rw [hTele x, hwQ0, zero_add]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have hx_n1 : x ∉ triHull2D (T₁ i) := fun h => hx_not_U (Set.mem_iUnion.mpr ⟨i, Or.inl h⟩)
        have hx_n2 : x ∉ triHull2D (T₂ i) := fun h => hx_not_U (Set.mem_iUnion.mpr ⟨i, Or.inr h⟩)
        rw [(hTriWind1 i x).1 hx_n1, (hTriWind2 i x).1 hx_n2]; norm_num
      · rintro x ⟨hx_in, hx_not_rim⟩
        have hCaseU : x ∈ U_col → wRay C₂_rim x = 1 := by
          intro hxU
          have hx_ct : x ∈ ⋃ T ∈ collarTris, triHull2D T := by rwa [hCollarUnion]
          rcases Set.mem_iUnion₂.mp hx_ct with ⟨T, hT_mem, hxT⟩
          obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hT_mem
          have hlen_ct : collarTris.length = 2 * n := List.length_ofFn
          let kf : Fin collarTris.length := ⟨k, hk_lt⟩
          let i : Fin n := ⟨k / 2, by omega⟩
          have hget_k : collarTris[k]'hk_lt = if k % 2 = 0 then T₁ i else T₂ i := by
            simp [collarTris, i]
          have hT_trap : triHull2D (collarTris[k]'hk_lt) ⊆ Trap i := by
            rw [hget_k]; by_cases h : k % 2 = 0 <;> simp [h, Trap, Set.subset_union_left, Set.subset_union_right]
          let c := (1 / 3 : ℝ) • (collarTris[k]'hk_lt).1 +
                   (1 / 3 : ℝ) • (collarTris[k]'hk_lt).2.1 +
                   (1 / 3 : ℝ) • (collarTris[k]'hk_lt).2.2
          obtain ⟨hc_int, hc_w1⟩ := hCentRimWind1 kf
          have hc_int' : c ∈ triInt2D (collarTris[k]'hk_lt) := hc_int
          have hc_int_union : c ∈ triInt2D (T₁ i) ∪ triInt2D (T₂ i) := by
            rw [hget_k] at hc_int'
            by_cases h : k % 2 = 0
            · simp only [h, ↓reduceIte] at hc_int'; exact Or.inl hc_int'
            · simp only [h, ↓reduceIte] at hc_int'; exact Or.inr hc_int'
          have hc_lt_τ : h_nrm i c < τ := ((hTrapHeight i c).2.2.2 hc_int_union).2
          have hx_lt_τ : h_nrm i x < τ := by
            have hle := ((hTrapHeight i x).1 (hT_trap hxT)).2
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact hlt
            · exfalso
              have hx_seg : x ∈ segment ℝ (q' i) (q' (nxt i)) :=
                ((hTrapHeight i x).2.2.1).mp ⟨hT_trap hxT, heq⟩
              rw [← (hTrapInterEdges i).2] at hx_seg
              exact hx_not_rim hx_seg.2
          have hSegDisj : Disjoint (segment ℝ x c) (polyEdgeSet2D C₂_rim) := by
            rw [Set.disjoint_left]
            intro z hz hz_rim
            have hzT : z ∈ triHull2D (collarTris[k]'hk_lt) :=
              (convex_convexHull ℝ _).segment_subset hxT hc_int.1 hz
            have hz_trap : z ∈ Trap i := hT_trap hzT
            rcases hz with ⟨a, b_w, ha, hb_w, hab, rfl⟩
            have hlin := hDotCombo (nrm i) (q i) x c c a b_w 0 (by linarith)
            simp only [zero_smul, add_zero, zero_mul] at hlin
            change h_nrm i (a • x + b_w • c) = a * h_nrm i x + b_w * h_nrm i c at hlin
            have hz_lt : h_nrm i (a • x + b_w • c) < τ := by
              rw [hlin]
              rcases lt_or_eq_of_le ha with hap | rfl
              · have h1 : a * h_nrm i x < a * τ := mul_lt_mul_of_pos_left hx_lt_τ hap
                have h2 : b_w * h_nrm i c ≤ b_w * τ := mul_le_mul_of_nonneg_left (le_of_lt hc_lt_τ) hb_w
                linarith [show a * τ + b_w * τ = (a + b_w) * τ by ring,
                          show (a + b_w) * τ = τ by rw [hab, one_mul]]
              · have hb1 : b_w = 1 := by linarith
                rw [zero_mul, zero_add, hb1, one_mul]; exact hc_lt_τ
            have hz_seg : a • x + b_w • c ∈ segment ℝ (q' i) (q' (nxt i)) := by
              rw [← (hTrapInterEdges i).2]; exact ⟨hz_trap, hz_rim⟩
            have hz_eq := (((hTrapHeight i _).2.2.1).mpr hz_seg).2
            linarith
          rw [hWind.2.2.1 C₂_rim (by rw [hLen_rim]; exact hn3) (segment ℝ x c)
              (convex_segment x c).isPreconnected hSegDisj x (left_mem_segment ℝ x c) c (right_mem_segment ℝ x c)]
          exact hc_w1
        rcases hx_in with hx_diskQ | hxU
        · rcases hx_diskQ with hx_edgeQ | hx_intQ
          · exact hCaseU (hQEdgeSubU hx_edgeQ).1
          · have hx_not_U : x ∉ U_col := by
              intro hxU
              rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
              exact Set.disjoint_left.mp (hDisjTrapIntQ i) hxi hx_intQ
            have hwQ1 : wRay Q x = 1 :=
              (hOff_Q x hx_intQ.1).1.mp (Or.inr hx_intQ)
            rw [hTele x, hwQ1]
            have hsum0 : ∑ i : Fin n, (wRay [q i, q' i, q' (nxt i)] x + wRay [q i, q' (nxt i), q (nxt i)] x) = 0 := by
              refine Finset.sum_eq_zero (fun i _ => ?_)
              have h1 : x ∉ triHull2D (T₁ i) := fun h => hx_not_U (Set.mem_iUnion.mpr ⟨i, Or.inl h⟩)
              have h2 : x ∉ triHull2D (T₂ i) := fun h => hx_not_U (Set.mem_iUnion.mpr ⟨i, Or.inr h⟩)
              rw [(hTriWind1 i x).1 h1, (hTriWind2 i x).1 h2]; norm_num
            rw [hsum0, add_zero]
        · exact hCaseU hxU
    have hIntRimEq : jordanInt2D C₂_rim = (jordanDisk2D Q ∪ U_col) \ polyEdgeSet2D C₂_rim := by
      ext x
      simp only [jordanInt2D, Set.mem_setOf_eq, Set.mem_sdiff]
      constructor
      · rintro ⟨hx_ne, hx_wnz⟩
        refine ⟨?_, hx_ne⟩
        by_contra hx_out
        exact hx_wnz (hWRayRimChar.1 x hx_out)
      · rintro ⟨hx_in, hx_ne⟩
        refine ⟨hx_ne, ?_⟩
        rw [hWRayRimChar.2 x ⟨hx_in, hx_ne⟩]; decide
    have hDiskRimEq : jordanDisk2D C₂_rim = jordanDisk2D C₂ ∪ (⋃ T ∈ collarTris, triHull2D T) := by
      rw [hCollarUnion, ← hDisk_Q]
      ext x
      simp only [jordanDisk2D, hIntRimEq, Set.mem_union, Set.mem_sdiff]
      constructor
      · rintro (hx_e | ⟨hx_in, _⟩)
        · exact Or.inr (hRimEdgeSubU hx_e)
        · exact hx_in
      · intro hx_in
        by_cases hx_e : x ∈ polyEdgeSet2D C₂_rim
        · exact Or.inl hx_e
        · exact Or.inr ⟨hx_in, hx_e⟩
    have hC2_sub_IntRim : jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim := by
      rw [← hDisk_Q, hIntRimEq]
      intro x hx
      refine ⟨Or.inl hx, ?_⟩
      rcases hx with hx_e | hx_int
      · exact (hQEdgeSubU hx_e).2
      · intro hx_rim
        have hxU := hRimEdgeSubU hx_rim
        rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
        exact Set.disjoint_left.mp (hDisjTrapIntQ i) hxi hx_int
    have hCompRim : IsCompact (jordanDisk2D C₂_rim) := by
      rw [hDiskRimEq]
      refine hComp_C2.union ?_
      rw [hCollarUnion]
      refine isCompact_iUnion (fun i => ?_)
      exact (({(T₁ i).1, (T₁ i).2.1, (T₁ i).2.2} : Set (ℝ × ℝ)).toFinite.isCompact_convexHull ℝ).union
            (({(T₂ i).1, (T₂ i).2.1, (T₂ i).2.2} : Set (ℝ × ℝ)).toFinite.isCompact_convexHull ℝ)
    have hOpenRim : IsOpen (jordanInt2D C₂_rim) := by
      have hCompEdgeRim : IsCompact (polyEdgeSet2D C₂_rim) :=
        isCompact_iUnion (fun i => hCompSeg _ _)
      have hOpenCompl : IsOpen (polyEdgeSet2D C₂_rim)ᶜ :=
        isOpen_compl_iff.mpr hCompEdgeRim.isClosed
      rw [Metric.isOpen_iff]
      intro x ⟨hx_ne, hx_wnz⟩
      obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hOpenCompl x hx_ne
      refine ⟨r, hr, ?_⟩
      intro y hy
      have hy_ne : y ∉ polyEdgeSet2D C₂_rim := hBall hy
      have hDisjBall : Disjoint (Metric.ball x r) (polyEdgeSet2D C₂_rim) :=
        Set.disjoint_left.mpr hBall
      have hEqW := hWind.2.2.1 C₂_rim (by rw [hLen_rim]; exact hn3)
        (Metric.ball x r) (convex_ball x r).isPreconnected hDisjBall y hy x (Metric.mem_ball_self hr)
      exact ⟨hy_ne, by rwa [hEqW]⟩
    have hCollarDiffEq : jordanDisk2D C₂_rim \ jordanInt2D C₂ = ⋃ T ∈ collarTris, triHull2D T := by
      rw [hDiskRimEq, hCollarUnion, ← hInt_Q, ← hDisk_Q]
      ext x
      simp only [Set.mem_sdiff, Set.mem_union, jordanDisk2D]
      constructor
      · rintro ⟨(hx_e | hx_i) | hx_u, hx_ni⟩
        · exact (hQEdgeSubU hx_e).1
        · exact absurd hx_i hx_ni
        · exact hx_u
      · intro hx_u
        refine ⟨Or.inr hx_u, ?_⟩
        rcases Set.mem_iUnion.mp hx_u with ⟨i, hxi⟩
        exact Set.disjoint_left.mp (hDisjTrapIntQ i) hxi
    have hPuncCollarEq : (jordanDisk2D C₂_rim \ jordanInt2D C₂) \ polyEdgeSet2D C₂ = ⋃ i : Fin n, P i := by
      rw [hCollarDiffEq, hCollarUnion, ← hEdge_Q]
      ext x
      simp [P]
    refine ⟨C₂_rim, collarTris, hSimp_rim, hCompRim, hOpenRim, hC2_sub_IntRim,
      ?_, ?_, ?_, ?_, hCollarDiffEq, hDet_all, hDisjCollarInt⟩
    · intro q0 hq0
      rw [hDiskRimEq] at hq0
      rcases hq0 with hq_C2 | hq_col
      · refine ⟨q0, hq_C2, ?_⟩
        rw [sub_self, norm_zero]; exact hr_rim
      · rw [hCollarUnion] at hq_col
        rcases Set.mem_iUnion.mp hq_col with ⟨i, hqi⟩
        obtain ⟨p₀, hp₀, hd⟩ := hTrapProj i q0 hqi
        have hp₀_C2 : p₀ ∈ jordanDisk2D C₂ := by
          left; rw [← hEdge_Q]; exact Set.mem_iUnion.mpr ⟨i, hp₀⟩
        exact ⟨p₀, hp₀_C2, lt_of_le_of_lt hd hτ_rim⟩
    · intro q0 hq0
      rw [hCollarDiffEq, hCollarUnion] at hq0
      rcases Set.mem_iUnion.mp hq0 with ⟨i, hqi⟩
      obtain ⟨p₀, hp₀, hd⟩ := hTrapProj i q0 hqi
      have hp₀_E2 : p₀ ∈ polyEdgeSet2D C₂ := by
        rw [← hEdge_Q]; exact Set.mem_iUnion.mpr ⟨i, hp₀⟩
      exact ⟨p₀, hp₀_E2, lt_of_le_of_lt hd hτ_rim⟩
    · rw [hPuncCollarEq]; exact hPrePUnion.1
    · rw [hPuncCollarEq]; exact hPrePUnion.2
  classical
  intro N_base M_carr M_bdry V F r_loc hVal_V hBic_F hSurj_F
    C₁ C₂ d_sep hSimp_C1 _hNodup_C1 hSimp_C2 hNodup_C2
    hSub_C1 hSub_C2 hComp_C1 hComp_C2 _hOpen_C1 hOpen_C2 hNe_int1 hNe_int2
    hPair12 hPair21 hInj_D1 hInj_E2 hNestOrDisj hUnique_D1
    hd_sep hC2_margin hNoSing_near_C2
  have hMk0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := by
    intro p z; simp [mkCubePt, BraidClosure.mkR3]
  have hMk1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := by
    intro p z; simp [mkCubePt, BraidClosure.mkR3]
  have hMk2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := by
    intro p z; simp [mkCubePt, BraidClosure.mkR3]
  have hCont_mk0 : Continuous (fun p : ℝ × ℝ => mkCubePt p 0) := by
    change Continuous ((WithLp.toLp 2) ∘ fun p : ℝ × ℝ =>
      fun i : Fin 3 => if i.val = 0 then p.1 else if i.val = 1 then p.2 else (0 : ℝ))
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  have hCoordLe : ∀ (v : R3) (i : Fin 3), |v i| ≤ ‖v‖ := by
    intro v i; simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hNorm_sq : ∀ v : R3, ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
    intro v
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) v
    rw [Fin.sum_univ_three] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hNorm_le_xy_z : ∀ (x : R3) (p : ℝ × ℝ),
      ‖x - mkCubePt p 0‖ ≤ ‖mkCubePt (x 0, x 1) 0 - mkCubePt p 0‖ + |x 2| := by
    intro x p
    have hEq : x - mkCubePt p 0 = (mkCubePt (x 0, x 1) 0 - mkCubePt p 0) + mkCubePt (0, 0) (x 2) := by
      ext i; fin_cases i <;> simp [PiLp.sub_apply, PiLp.add_apply, hMk0, hMk1, hMk2]
    have hNormZ : ‖mkCubePt (0, 0) (x 2)‖ = |x 2| := by
      have hsq := hNorm_sq (mkCubePt (0, 0) (x 2))
      rw [hMk0, hMk1, hMk2] at hsq
      have hsq' : ‖mkCubePt (0, 0) (x 2)‖ ^ 2 = |x 2| ^ 2 := by rw [sq_abs]; linarith
      nlinarith [norm_nonneg (mkCubePt (0, 0) (x 2)), abs_nonneg (x 2)]
    rw [hEq, ← hNormZ]
    exact norm_add_le _ _
  have ⟨hr_loc, hCont_F, hMaps_F, _, _, hLocInj_F⟩ := hBic_F
  have hNe_D1 : (jordanDisk2D C₁).Nonempty := hNe_int1.mono Set.subset_union_right
  have hNe_D2 : (jordanDisk2D C₂).Nonempty := hNe_int2.mono Set.subset_union_right
  have hLen0_C2 : 0 < C₂.length := by have := hSimp_C2.1; omega
  have hNe_E2 : (polyEdgeSet2D C₂).Nonempty :=
    ⟨C₂[0]'hLen0_C2, Set.mem_iUnion.mpr ⟨⟨0, hLen0_C2⟩, left_mem_segment ℝ _ _⟩⟩
  have hComp_E2 : IsCompact (polyEdgeSet2D C₂) := by
    refine isCompact_iUnion (fun i => ?_)
    rw [← convexHull_pair]
    exact (Set.toFinite _).isCompact_convexHull ℝ
  have hMatch_E2_D1 : ∀ q ∈ polyEdgeSet2D C₂, ∃ p ∈ jordanDisk2D C₁,
      F (mkCubePt p 0) = F (mkCubePt q 0) := by
    intro q hq
    obtain ⟨p, hp, hEq⟩ := hPair21 q hq
    exact ⟨p, Or.inl hp, hEq⟩
  obtain ⟨r_out, η_out, r_pull, d_12, hr_out, hη_out, hη_out_lt1, hr_pull, hd_12,
    ⟨hU1out_sub, hComp_P1out, hP1out_cube, hInj_P1out, hNestImp, hDisjImp,
     hInj_rpull, hMaps_rpull, hPostSep⟩⟩ :=
    h_s5 V.carrier F r_loc (jordanDisk2D C₁) (jordanDisk2D C₂) (jordanInt2D C₂) (polyEdgeSet2D C₂)
      hr_loc hCont_F hMaps_F hLocInj_F hSurj_F
      hNe_D1 hComp_C1 hSub_C1 hNe_D2 hComp_C2 hOpen_C2 Set.subset_union_right
      hNe_E2 hComp_E2 Set.subset_union_left hSub_C2
      hMatch_E2_D1 hInj_D1 hInj_E2 hNestOrDisj hUnique_D1
  let U₁_out : Set (ℝ × ℝ) := ocNhdDisk2D (jordanDisk2D C₁) r_out
  let P₁_out : Set R3 := {x : R3 | (x 0, x 1) ∈ U₁_out ∧ |x 2| ≤ η_out}
  let r_rim : ℝ := min d_sep (min (r_pull / 2) d_12)
  have hr_rim : 0 < r_rim := lt_min hd_sep (lt_min (by linarith) hd_12)
  obtain ⟨C₂_rim, collarTris, hSimp_rim, hComp_rim, hOpen_rim, hC2_sub_rim,
    hRim_close_D2, hBcol_close_E2, hPunc_ne, hPunc_pre, hBcol_eq_tris,
    hDet_tris, hDisj_tris⟩ :=
    h_s3 C₂ r_rim hSimp_C2 hNodup_C2 hComp_C2 hOpen_C2 hr_rim
  let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
  have hComp_Bcol2 : IsCompact B_col2 := hComp_rim.diff hOpen_C2
  have hDisj_U1_Bcol2 : Disjoint U₁_out B_col2 := by
    rcases hNestOrDisj with hNest | hDisj
    · have hSubI2 : U₁_out ⊆ jordanInt2D C₂ := hNestImp hNest
      rw [Set.disjoint_left]
      intro p hpU hpB
      exact hpB.2 (hSubI2 hpU)
    · rw [Set.disjoint_left]
      intro p hpU hpB
      obtain ⟨q₂, hq₂, hlt⟩ := hRim_close_D2 p hpB.1
      have hge := hDisjImp hDisj p hpU q₂ hq₂
      have hle_d12 : r_rim ≤ d_12 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
  obtain ⟨r_U1, η_in, hr_U1, hr_U1_le, hη_in, hη_in_le, hFar_sep_int⟩ :=
    hPostSep (jordanInt2D C₂_rim) hOpen_rim (Set.Subset.trans Set.subset_union_left hC2_sub_rim)
  let U₁_in : Set (ℝ × ℝ) := ocNhdDisk2D (jordanDisk2D C₁) r_U1
  have hU1in_sub_out : U₁_in ⊆ U₁_out :=
    fun _ ⟨p₀, hp₀, hd⟩ => ⟨p₀, hp₀, le_trans hd hr_U1_le⟩
  let ε₀ : ℝ := min (η_in / 4) (r_pull / 2)
  have hε₀ : 0 < ε₀ := lt_min (by linarith) (by linarith)
  have hε₀_le : ε₀ ≤ η_in / 4 := min_le_left _ _
  have hε₀_lt1 : ε₀ < 1 := by linarith
  let W_col2 : Set R3 := {x : R3 | (x 0, x 1) ∈ B_col2 ∧ |x 2| ≤ ε₀}
  obtain ⟨cells_col2, hPart_Wcol2_tris⟩ := h_s4 collarTris ε₀ hε₀ hDet_tris hDisj_tris
  have hPart_Wcol2 : IsPolyCellPartition W_col2 cells_col2 := by
    dsimp only [W_col2, B_col2]
    rwa [hBcol_eq_tris]
  have hBcol2_sub_sq : B_col2 ⊆ closedSquare2 1 := by
    intro q hq
    obtain ⟨q₂, hq₂, hlt⟩ := hBcol_close_E2 q hq
    obtain ⟨hm1, hm2⟩ := hC2_margin q₂ (Or.inl hq₂)
    have hr_dsep : r_rim ≤ d_sep := min_le_left _ _
    have hc0 : |q.1 - q₂.1| < d_sep := by
      have := hCoordLe (mkCubePt q 0 - mkCubePt q₂ 0) 0
      simp only [PiLp.sub_apply, hMk0] at this; linarith
    have hc1 : |q.2 - q₂.2| < d_sep := by
      have := hCoordLe (mkCubePt q 0 - mkCubePt q₂ 0) 1
      simp only [PiLp.sub_apply, hMk1] at this; linarith
    rcases abs_lt.mp hc0 with ⟨h0a, h0b⟩
    rcases abs_lt.mp hc1 with ⟨h1a, h1b⟩
    rcases abs_le.mp hm1 with ⟨hm1a, hm1b⟩
    rcases abs_le.mp hm2 with ⟨hm2a, hm2b⟩
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hWcol2_in_rpull : W_col2 ⊆
      {y : R3 | y ∈ closedCube3 1 ∧ ∃ q₂ ∈ polyEdgeSet2D C₂, ‖y - mkCubePt q₂ 0‖ ≤ r_pull} := by
    intro y ⟨hyB, hyz⟩
    have hy_sq : (y 0, y 1) ∈ closedSquare2 1 := hBcol2_sub_sq hyB
    have hy_cube : y ∈ closedCube3 1 := by
      intro i; fin_cases i
      · exact hy_sq.1
      · exact hy_sq.2
      · exact le_of_lt (lt_of_le_of_lt hyz hε₀_lt1)
    obtain ⟨q₂, hq₂, hlt⟩ := hBcol_close_E2 (y 0, y 1) hyB
    have hr_rp : r_rim ≤ r_pull / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_rp : ε₀ ≤ r_pull / 2 := min_le_right _ _
    refine ⟨hy_cube, q₂, hq₂, ?_⟩
    calc ‖y - mkCubePt q₂ 0‖
        ≤ ‖mkCubePt (y 0, y 1) 0 - mkCubePt q₂ 0‖ + |y 2| := hNorm_le_xy_z y q₂
      _ ≤ r_pull / 2 + r_pull / 2 := add_le_add (le_trans (le_of_lt hlt) hr_rp) (le_trans hyz hε_rp)
      _ = r_pull := by ring
  have hWcol2_cube : W_col2 ⊆ closedCube3 1 := fun _ hy => (hWcol2_in_rpull hy).1
  have hInj_Wcol2 : Set.InjOn F W_col2 := hInj_rpull.mono hWcol2_in_rpull
  have hImg_Wcol2 : F '' W_col2 ⊆ F '' P₁_out := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hy_c, hq_ex⟩ := hWcol2_in_rpull hy
    exact hMaps_rpull y hy_c hq_ex
  obtain ⟨Φ₂₁, hPA_Φ21, hInj_Φ21, hMaps_Φ21, hFEq_Φ21⟩ :=
    h_s6 N_base M_carr M_bdry V F r_loc P₁_out W_col2 cells_col2
      hVal_V hBic_F hComp_P1out hP1out_cube hInj_P1out
      hWcol2_cube hPart_Wcol2 hInj_Wcol2 hImg_Wcol2
  have hE2_in_Wcol2 : ∀ q ∈ polyEdgeSet2D C₂, mkCubePt q 0 ∈ W_col2 := by
    intro q hq
    have hq_rim : q ∈ jordanDisk2D C₂_rim := Or.inr (hC2_sub_rim (Or.inl hq))
    have hq_not_int : q ∉ jordanInt2D C₂ := fun h => h.1 hq
    refine ⟨?_, ?_⟩
    · rw [hMk0, hMk1]; exact ⟨hq_rim, hq_not_int⟩
    · rw [hMk2, abs_zero]; exact le_of_lt hε₀
  have hE1_in_P1out : ∀ p ∈ polyEdgeSet2D C₁, mkCubePt p 0 ∈ P₁_out := by
    intro p hp
    refine ⟨?_, ?_⟩
    · rw [hMk0, hMk1]
      exact ⟨p, Or.inl hp, by rw [sub_self, norm_zero]; exact le_of_lt hr_out⟩
    · rw [hMk2, abs_zero]; exact le_of_lt hη_out
  have hImg_C2_C1 :
      Φ₂₁ '' {mkCubePt q 0 | q ∈ polyEdgeSet2D C₂} = {mkCubePt p 0 | p ∈ polyEdgeSet2D C₁} := by
    ext z
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨p, hp, hFeq⟩ := hPair21 q hq
      have hW := hE2_in_Wcol2 q hq
      have hF_eq : F (Φ₂₁ (mkCubePt q 0)) = F (mkCubePt p 0) := by
        rw [hFEq_Φ21 _ hW, hFeq]
      have hEq := hInj_P1out (hMaps_Φ21 hW) (hE1_in_P1out p hp) hF_eq
      exact ⟨p, hp, hEq.symm⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, hq, hFeq⟩ := hPair12 p hp
      have hW := hE2_in_Wcol2 q hq
      have hF_eq : F (Φ₂₁ (mkCubePt q 0)) = F (mkCubePt p 0) := by
        rw [hFEq_Φ21 _ hW, hFeq]
      have hEq := hInj_P1out (hMaps_Φ21 hW) (hE1_in_P1out p hp) hF_eq
      exact ⟨mkCubePt q 0, ⟨q, hq, rfl⟩, hEq⟩
  let S_strict : Set (ℝ × ℝ) := B_col2 \ polyEdgeSet2D C₂
  let h_z : ℝ × ℝ → ℝ := fun q => (Φ₂₁ (mkCubePt q 0)) 2
  have hCont_hz : ContinuousOn h_z S_strict := by
    have hMapsS : Set.MapsTo (fun q : ℝ × ℝ => mkCubePt q 0) S_strict W_col2 := by
      intro q hq
      refine ⟨?_, ?_⟩
      · rw [hMk0, hMk1]; exact hq.1
      · rw [hMk2, abs_zero]; exact le_of_lt hε₀
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn
      (hPA_Φ21.1.comp hCont_mk0.continuousOn hMapsS)
  have hhz_ne_zero : ∀ q ∈ S_strict, h_z q ≠ 0 := by
    intro q hq hz0
    have hq_W : mkCubePt q 0 ∈ W_col2 := by
      refine ⟨by rw [hMk0, hMk1]; exact hq.1, by rw [hMk2, abs_zero]; exact le_of_lt hε₀⟩
    let x₁ : R3 := Φ₂₁ (mkCubePt q 0)
    have hx₁_P1 : x₁ ∈ P₁_out := hMaps_Φ21 hq_W
    let p₁ : ℝ × ℝ := (x₁ 0, x₁ 1)
    have hp₁_U1 : p₁ ∈ U₁_out := hx₁_P1.1
    have hp₁_sq : p₁ ∈ closedSquare2 1 :=
      ⟨le_of_lt (hU1out_sub hp₁_U1).1, le_of_lt (hU1out_sub hp₁_U1).2⟩
    have hx₁_eq : x₁ = mkCubePt p₁ 0 := by
      ext i; fin_cases i
      · change x₁ 0 = (mkCubePt p₁ 0) 0; rw [hMk0]
      · change x₁ 1 = (mkCubePt p₁ 0) 1; rw [hMk1]
      · change x₁ 2 = (mkCubePt p₁ 0) 2; rw [hMk2]; exact hz0
    have hp₁_ne_q : p₁ ≠ q := fun heq => Set.disjoint_left.mp hDisj_U1_Bcol2 hp₁_U1 (heq ▸ hq.1)
    have hq_sq : q ∈ closedSquare2 1 := hBcol2_sub_sq hq.1
    have hFeq : F (mkCubePt q 0) = F (mkCubePt p₁ 0) := by
      rw [← hFEq_Φ21 _ hq_W]; change F x₁ = _; rw [hx₁_eq]
    have hq_sing : q ∈ diskSingSet F := ⟨hq_sq, p₁, hp₁_sq, hp₁_ne_q, hFeq⟩
    have hq_not_D2 : q ∉ jordanDisk2D C₂ := by
      rintro (hq_e | hq_i)
      · exact hq.2 hq_e
      · exact hq.1.2 hq_i
    obtain ⟨q₂, hq₂, hlt⟩ := hRim_close_D2 q hq.1.1
    have hr_dsep : r_rim ≤ d_sep := min_le_left _ _
    exact hNoSing_near_C2 q ⟨hq_sq, hq_not_D2⟩ ⟨q₂, hq₂, by linarith⟩ hq_sing
  have hExists_sigma : ∃ σ_side : ℝ,
      (σ_side = 1 ∨ σ_side = -1) ∧ ∀ q ∈ S_strict, 0 < σ_side * h_z q := by
    have hPreImg : IsPreconnected (h_z '' S_strict) := hPunc_pre.image h_z hCont_hz
    have hImgSub : h_z '' S_strict ⊆ Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ) := by
      rintro _ ⟨q, hq, rfl⟩
      rcases lt_or_gt_of_ne (hhz_ne_zero q hq) with hneg | hpos
      · exact Or.inr hneg
      · exact Or.inl hpos
    have hDisjI : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) := by
      rw [Set.disjoint_left]
      intro v hv1 hv2
      change 0 < v at hv1; change v < 0 at hv2; linarith
    obtain ⟨q₀, hq₀⟩ := hPunc_ne
    rcases lt_or_gt_of_ne (hhz_ne_zero q₀ hq₀) with hneg₀ | hpos₀
    · have hSubRight : h_z '' S_strict ⊆ Set.Iio (0 : ℝ) :=
        hPreImg.subset_right_of_subset_union isOpen_Ioi isOpen_Iio hDisjI hImgSub
          ⟨h_z q₀, ⟨q₀, hq₀, rfl⟩, hneg₀⟩
      refine ⟨-1, Or.inr rfl, ?_⟩
      intro q hq
      have hlt : h_z q < 0 := hSubRight ⟨q, hq, rfl⟩
      linarith
    · have hSubLeft : h_z '' S_strict ⊆ Set.Ioi (0 : ℝ) :=
        hPreImg.subset_left_of_subset_union isOpen_Ioi isOpen_Iio hDisjI hImgSub
          ⟨h_z q₀, ⟨q₀, hq₀, rfl⟩, hpos₀⟩
      refine ⟨1, Or.inl rfl, ?_⟩
      intro q hq
      have hgt : 0 < h_z q := hSubLeft ⟨q, hq, rfl⟩
      linarith
  obtain ⟨σ_side, hσ_side, hSign_strict⟩ := hExists_sigma
  refine ⟨U₁_out, U₁_in, r_U1, η_out, η_in, ε₀, σ_side, C₂_rim, cells_col2, Φ₂₁,
    hr_U1, hη_in, hη_in_le, hη_out_lt1, hε₀, hε₀_le, hσ_side,
    hU1in_sub_out, hU1out_sub,
    (fun p₀ hp₀ _ hp => ⟨p₀, hp₀, hp⟩),
    hInj_P1out, hSimp_rim, hComp_rim, hOpen_rim, hC2_sub_rim,
    (fun q hq => by
      obtain ⟨q₂, hq₂, hlt⟩ := hRim_close_D2 q hq
      exact ⟨q₂, hq₂, lt_of_lt_of_le hlt (min_le_left _ _)⟩),
    ⟨hComp_Bcol2, hPart_Wcol2, hPA_Φ21, hInj_Φ21, hMaps_Φ21, hFEq_Φ21,
     hImg_C2_C1, hSign_strict,
     (fun q ⟨hq_sq, hq_nD⟩ hq_nU =>
       hFar_sep_int q ⟨hq_sq, fun hq_int => hq_nD (Or.inr hq_int)⟩ hq_nU)⟩⟩


theorem zh_innermost_double_circle_bicollar_surgery : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (V : ZHLoopMan3 N_base)
      (F : R3 → (Fin V.n → ℝ))
      (cirPairs arcPairs : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
      IsOpen O_B →
      IsValidZHLoopMan3 M_carr M_bdry V →
      ZHImmersedDiskBicollar O_B M_bdry V F cirPairs arcPairs →
      cirPairs ≠ [] →
      ∃ (F' : R3 → (Fin V.n → ℝ))
        (cirPairs' arcPairs' : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
        cirPairs'.length + arcPairs'.length < cirPairs.length + arcPairs.length ∧
        ZHImmersedDiskBicollar O_B M_bdry V F' cirPairs' arcPairs' :=
by
  classical
  intro N_base M_carr M_bdry O_B V F cirPairs arcPairs _hOpen hVal_V hImm hCirNe
  
  have hMk0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := by
    intro p z; simp [mkCubePt, BraidClosure.mkR3]
  have hMk1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := by
    intro p z; simp [mkCubePt, BraidClosure.mkR3]
  have hMk2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := by
    intro p z; simp [mkCubePt, BraidClosure.mkR3]
  have hMk_inj0 : ∀ {p q : ℝ × ℝ}, mkCubePt p 0 = mkCubePt q 0 → p = q := by
    intro p q hEq
    have h0 := congrArg (fun x : R3 => x 0) hEq
    have h1 := congrArg (fun x : R3 => x 1) hEq
    rw [hMk0, hMk0] at h0
    rw [hMk1, hMk1] at h1
    exact Prod.ext h0 h1
  have hMk_mem_cube : ∀ {p : ℝ × ℝ} {z : ℝ},
      p ∈ closedSquare2 1 → |z| ≤ 1 → mkCubePt p z ∈ closedCube3 1 := by
    intro p z hp hz i
    fin_cases i
    · change |(mkCubePt p z) 0| ≤ 1; rw [hMk0]; exact hp.1
    · change |(mkCubePt p z) 1| ≤ 1; rw [hMk1]; exact hp.2
    · change |(mkCubePt p z) 2| ≤ 1; rw [hMk2]; exact hz
  have hScale0 : ∀ (ε : ℝ) (x : R3), (scaleZ3 ε x) 0 = x 0 := by
    intro ε x; simp [scaleZ3, BraidClosure.mkR3]
  have hScale1 : ∀ (ε : ℝ) (x : R3), (scaleZ3 ε x) 1 = x 1 := by
    intro ε x; simp [scaleZ3, BraidClosure.mkR3]
  have hScale2 : ∀ (ε : ℝ) (x : R3), (scaleZ3 ε x) 2 = ε * x 2 := by
    intro ε x; simp [scaleZ3, BraidClosure.mkR3]
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hScale_cont : ∀ ε : ℝ, Continuous (scaleZ3 ε) := by
    intro ε
    change Continuous ((WithLp.toLp 2) ∘ fun x : R3 =>
      fun i : Fin 3 => if i.val = 0 then x 0 else if i.val = 1 then x 1 else ε * x 2)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · change Continuous (fun x : R3 => x 0); exact hCont_coord 0
    · change Continuous (fun x : R3 => x 1); exact hCont_coord 1
    · change Continuous (fun x : R3 => ε * x 2); exact continuous_const.mul (hCont_coord 2)
  have hScale_mk0 : ∀ (ε : ℝ) (p : ℝ × ℝ), scaleZ3 ε (mkCubePt p 0) = mkCubePt p 0 := by
    intro ε p
    ext i
    fin_cases i
    · change (scaleZ3 ε (mkCubePt p 0)) 0 = (mkCubePt p 0) 0; rw [hScale0]
    · change (scaleZ3 ε (mkCubePt p 0)) 1 = (mkCubePt p 0) 1; rw [hScale1]
    · change (scaleZ3 ε (mkCubePt p 0)) 2 = (mkCubePt p 0) 2; rw [hScale2, hMk2, mul_zero]
  have hScale_maps : ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 →
      Set.MapsTo (scaleZ3 ε) (closedCube3 1) (closedCube3 1) := by
    intro ε hε x hx i
    fin_cases i
    · change |(scaleZ3 ε x) 0| ≤ 1; rw [hScale0]; exact hx 0
    · change |(scaleZ3 ε x) 1| ≤ 1; rw [hScale1]; exact hx 1
    · change |(scaleZ3 ε x) 2| ≤ 1
      rw [hScale2, abs_mul, abs_of_pos hε.1]
      calc ε * |x 2| ≤ 1 * 1 :=
          mul_le_mul (le_of_lt hε.2) (hx 2) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hScale_inj : ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 → Function.Injective (scaleZ3 ε) := by
    intro ε hε x₁ x₂ hEq
    have h0 := congrArg (fun x : R3 => x 0) hEq
    have h1 := congrArg (fun x : R3 => x 1) hEq
    have h2 := congrArg (fun x : R3 => x 2) hEq
    rw [hScale0, hScale0] at h0
    rw [hScale1, hScale1] at h1
    rw [hScale2, hScale2] at h2
    have h2' : x₁ 2 = x₂ 2 := mul_left_cancel₀ (ne_of_gt hε.1) h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2'
  have hNorm_sq : ∀ v : R3, ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
    intro v
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) v
    rw [Fin.sum_univ_three] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hCoord_le_norm : ∀ (v : R3) (i : Fin 3), |v i| ≤ ‖v‖ := by
    intro v i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hScale_norm_le : ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ x₁ x₂ : R3, ‖scaleZ3 ε x₁ - scaleZ3 ε x₂‖ ≤ ‖x₁ - x₂‖ := by
    intro ε hε x₁ x₂
    have hsq1 := hNorm_sq (scaleZ3 ε x₁ - scaleZ3 ε x₂)
    have hsq2 := hNorm_sq (x₁ - x₂)
    have hc0 : (scaleZ3 ε x₁ - scaleZ3 ε x₂) 0 = (x₁ - x₂) 0 := by
      simp [PiLp.sub_apply, hScale0]
    have hc1 : (scaleZ3 ε x₁ - scaleZ3 ε x₂) 1 = (x₁ - x₂) 1 := by
      simp [PiLp.sub_apply, hScale1]
    have hc2 : (scaleZ3 ε x₁ - scaleZ3 ε x₂) 2 = ε * ((x₁ - x₂) 2) := by
      simp only [PiLp.sub_apply, hScale2]; ring
    rw [hc0, hc1, hc2] at hsq1
    have hε_sq : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
    have hterm : (ε * ((x₁ - x₂) 2)) ^ 2 ≤ ((x₁ - x₂) 2) ^ 2 := by
      calc (ε * ((x₁ - x₂) 2)) ^ 2 = ε ^ 2 * ((x₁ - x₂) 2) ^ 2 := by ring
        _ ≤ 1 * ((x₁ - x₂) 2) ^ 2 := mul_le_mul_of_nonneg_right hε_sq (sq_nonneg _)
        _ = ((x₁ - x₂) 2) ^ 2 := one_mul _
    have hsq_le : ‖scaleZ3 ε x₁ - scaleZ3 ε x₂‖ ^ 2 ≤ ‖x₁ - x₂‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (scaleZ3 ε x₁ - scaleZ3 ε x₂), norm_nonneg (x₁ - x₂)]

  
  rcases hImm with ⟨hCont_F, hMaps_F, ⟨cells_F, hPart_F, hAff_F⟩, hBdry_F, hRim_F, hEss_F,
    ⟨r_loc, hr_loc, hLocInj_F, hCov_F⟩, hNoTriple_F,
    ⟨hCir_F, hArc_F, hPairDisj_F, hSingEq_F⟩⟩
  have hBic_F : IsLocallyInjZHBicollar V F r_loc :=
    ⟨hr_loc, hCont_F, hMaps_F, ⟨cells_F, hPart_F, hAff_F⟩, hBdry_F, hLocInj_F⟩
  let V_comb : CombMan3 :=
    { n := V.n
      pos := fun _ => 0
      tets := V.tets
      oldBdry := V.oldBdry }
  have hImm_comb : ImmersedDiskBicollar (∅ : Set R3) (Set.univ : Set R3) V_comb F cirPairs arcPairs := by
    refine ⟨hCont_F, hMaps_F, ⟨cells_F, hPart_F, hAff_F⟩, hBdry_F, ?_, ?_, ?_,
      hNoTriple_F, ⟨hCir_F, hArc_F, hPairDisj_F, hSingEq_F⟩⟩
    · intro x hx hmax
      exact ⟨(hRim_F x hx hmax).1, Set.mem_univ _⟩
    · rintro ⟨H, _, hH_in, _, _⟩
      exact (hH_in 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩).2.1
    · refine ⟨r_loc, hr_loc, hLocInj_F, ?_⟩
      intro p hp q hq hqp hEq
      obtain ⟨hDist, hSurj_all⟩ := hCov_F p hp q hq hqp hEq
      exact ⟨hDist, hSurj_all r_loc hr_loc⟩

  
  obtain ⟨C₁, C₂, cirPairs', d_sep, hLen_lt, hSimp_C1, hNodup_C1, hSimp_C2, hNodup_C2,
    hSub_C1, hSub_C2, hComp_C1, hComp_C2, hOpen_C1, hOpen_C2, hNe_C1, hNe_C2,
    hPair12, hPair21, _hDisj_C12_edge, _hDisj_int1_sing, hInj_disk1, hInj_edge2,
    hNestOrDisj, hd_sep, hC2_margin, hNoSing_near_C2, hSub_cir',
    ⟨hPairDisj', hSep_curves', hExtSing', hUniq_disk1⟩⟩ :=
    innermost_circle_selection_and_curve_filter (∅ : Set R3) (Set.univ : Set R3)
      V_comb F cirPairs arcPairs hImm_comb hCirNe

  
  have hSurj_F :=
    zh_bicollar_star_local_surjectivity N_base M_carr M_bdry V F r_loc hVal_V hBic_F

  
  obtain ⟨U₁_out, U₁_in, r_U1, η_out, η_in, ε₀, σ_side, C₂_rim, cells_col2, Φ₂₁,
    hr_U1, hη_in, hη_in_le, hη_out_lt1, hε₀, hε₀_le, hσ_side,
    hU1_in_sub, hU1_out_sub, hU1_in_ball, hInj_P1out,
    hSimp_rim, hComp_rim, hOpen_rim, hC2_sub_rim, hRim_close,
    ⟨hComp_Bcol2, hPart_Wcol2, hPA_Φ21, hInj_Φ21, hMaps_Φ21,
     hEq_F_Φ21, hImg_Φ21_C2, hSign_Φ21, hFar_sep⟩⟩ :=
    zh_outer_collar_pa_pullback_and_sign N_base M_carr M_bdry V F r_loc hVal_V hBic_F hSurj_F
      C₁ C₂ d_sep hSimp_C1 hNodup_C1 hSimp_C2 hNodup_C2 hSub_C1 hSub_C2
      hComp_C1 hComp_C2 hOpen_C1 hOpen_C2 hNe_C1 hNe_C2 hPair12 hPair21
      hInj_disk1 hInj_edge2 hNestOrDisj hUniq_disk1 hd_sep hC2_margin hNoSing_near_C2

  have hSub_rim_openSq : jordanDisk2D C₂_rim ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} := by
    intro q hq
    obtain ⟨q₂, hq₂, hdist⟩ := hRim_close q hq
    obtain ⟨hm1, hm2⟩ := hC2_margin q₂ hq₂
    have hc0 : |q.1 - q₂.1| < d_sep := by
      have hle := hCoord_le_norm (mkCubePt q 0 - mkCubePt q₂ 0) 0
      simp only [PiLp.sub_apply, hMk0] at hle
      exact lt_of_le_of_lt hle hdist
    have hc1 : |q.2 - q₂.2| < d_sep := by
      have hle := hCoord_le_norm (mkCubePt q 0 - mkCubePt q₂ 0) 1
      simp only [PiLp.sub_apply, hMk1] at hle
      exact lt_of_le_of_lt hle hdist
    rcases abs_lt.mp hc0 with ⟨h0a, h0b⟩
    rcases abs_lt.mp hc1 with ⟨h1a, h1b⟩
    rcases abs_le.mp hm1 with ⟨hm1a, hm1b⟩
    rcases abs_le.mp hm2 with ⟨hm2a, hm2b⟩
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

  have hε₀_lt1 : ε₀ < 1 := by linarith
  have hU1_in_openSq : U₁_in ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} :=
    Set.Subset.trans hU1_in_sub hU1_out_sub

  
  obtain ⟨ε, δ₀, d_rim, D_hole, W_keep_cube, cells_hole, cells_keep, Ψ_cap,
    hε_mem, hδ₀, h4ε_lt, hδ₀_ε_le, hd_rim, hClosed_hole, hClosed_keep,
    hUnion_cube, hDisj_int, hPart_hole, hPart_keep, hHole_sub, hC2_in_hole,
    hNear_hole, hPA_cap, hInj_cap, hCap_in, hCap_seam, hCross_inj⟩ :=
    inplace_wedge_lid_bicollar_cap C₁ C₂ C₂_rim U₁_in r_U1 η_in ε₀ σ_side cells_col2 Φ₂₁
      hSimp_C1 hSimp_C2 hSimp_rim hSub_C1 hSub_rim_openSq
      hComp_C1 hComp_C2 hComp_rim hOpen_C1 hOpen_C2 hOpen_rim hNe_C1 hC2_sub_rim
      hr_U1 hη_in hε₀ hε₀_lt1 hσ_side hU1_in_openSq hU1_in_ball
      hComp_Bcol2 hPart_Wcol2 hPA_Φ21 hInj_Φ21 hImg_Φ21_C2 hSign_Φ21

  
  let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
  let W_col2 : Set R3 := {x : R3 | (x 0, x 1) ∈ B_col2 ∧ |x 2| ≤ ε₀}
  let P₁_out : Set R3 := {x : R3 | (x 0, x 1) ∈ U₁_out ∧ |x 2| ≤ η_out}
  let P₁_in : Set R3 := {x : R3 | (x 0, x 1) ∈ U₁_in ∧ |x 2| ≤ η_in}
  let F' : R3 → (Fin V.n → ℝ) := fun x =>
    if x ∈ D_hole then F (Ψ_cap x) else F (scaleZ3 ε x)
  have hε_Ioo1 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_mem.1, lt_trans hε_mem.2 hε₀_lt1⟩

  have hHole_lt1 : ∀ x ∈ D_hole, |x 0| < 1 ∧ |x 1| < 1 := by
    intro x hx
    have hx_int : (x 0, x 1) ∈ jordanInt2D C₂_rim := (hHole_sub hx).2
    exact hSub_rim_openSq (Or.inr hx_int)

  have hCap_P1in : ∀ x ∈ D_hole, Ψ_cap x ∈ P₁_in := by
    intro x hx
    exact ⟨(hCap_in x hx).1, (hCap_in x hx).2.1⟩

  have hP1in_sub_P1out : P₁_in ⊆ P₁_out := by
    intro y hy
    exact ⟨hU1_in_sub hy.1, le_trans hy.2 hη_in_le⟩

  have hP1out_sub_openCube : P₁_out ⊆ openCube3 1 := by
    intro y hy i
    obtain ⟨hy0, hy1⟩ := hU1_out_sub hy.1
    fin_cases i
    · exact hy0
    · exact hy1
    · exact lt_of_le_of_lt hy.2 hη_out_lt1

  have hCap_openCube : ∀ x ∈ D_hole, Ψ_cap x ∈ openCube3 1 :=
    fun x hx => hP1out_sub_openCube (hP1in_sub_P1out (hCap_P1in x hx))

  have hMaps_cap_cube : Set.MapsTo Ψ_cap D_hole (closedCube3 1) :=
    fun x hx i => le_of_lt (hCap_openCube x hx i)

  have hKeep_sub_cube : W_keep_cube ⊆ closedCube3 1 := by
    intro x hx
    rw [← hUnion_cube]
    exact Or.inr hx

  have hScale_in_Wcol2 : ∀ y ∈ closedCube3 1, (y 0, y 1) ∈ B_col2 → scaleZ3 ε y ∈ W_col2 := by
    intro y hy hB
    refine ⟨?_, ?_⟩
    · rw [hScale0, hScale1]; exact hB
    · rw [hScale2, abs_mul, abs_of_pos hε_mem.1]
      calc ε * |y 2| ≤ ε * 1 := mul_le_mul_of_nonneg_left (hy 2) (le_of_lt hε_mem.1)
        _ ≤ ε₀ := by linarith [hε_mem.2]

  have hEqOn_hole : Set.EqOn F' (fun x => F (Ψ_cap x)) D_hole := by
    intro x hx
    dsimp only [F']
    simp only [hx, ↓reduceIte]

  have hEqOn_keep : Set.EqOn F' (fun x => F (scaleZ3 ε x)) W_keep_cube := by
    intro x hx
    by_cases hxh : x ∈ D_hole
    · dsimp only [F']
      simp only [hxh, ↓reduceIte]
      obtain ⟨hxB, hΨeq⟩ := hCap_seam x ⟨hxh, hx⟩
      rw [hΨeq]
      exact hEq_F_Φ21 (scaleZ3 ε x) (hScale_in_Wcol2 x (hKeep_sub_cube hx) hxB)
    · dsimp only [F']
      simp only [hxh, ↓reduceIte]

  
  have hCont_F'_hole : ContinuousOn F' D_hole :=
    (hCont_F.comp hPA_cap.1 hMaps_cap_cube).congr hEqOn_hole
  have hCont_F'_keep : ContinuousOn F' W_keep_cube :=
    (hCont_F.comp (hScale_cont ε).continuousOn
      (fun x hx => hScale_maps hε_Ioo1 (hKeep_sub_cube hx))).congr hEqOn_keep
  have hCont_F' : ContinuousOn F' (closedCube3 1) := by
    rw [← hUnion_cube]
    exact ContinuousOn.union_of_isClosed hCont_F'_hole hCont_F'_keep hClosed_hole hClosed_keep

  have hMaps_F' : Set.MapsTo F' (closedCube3 1) V.carrier := by
    intro x hx
    by_cases hxh : x ∈ D_hole
    · rw [hEqOn_hole hxh]
      exact hMaps_F (hMaps_cap_cube hxh)
    · dsimp only [F']
      simp only [hxh, ↓reduceIte]
      exact hMaps_F (hScale_maps hε_Ioo1 hx)

  
  obtain ⟨cells', hPart_F', hAff_F'⟩ :=
    bicollar_cap_and_rescale_cell_partition V_comb F F' ε D_hole W_keep_cube
      cells_F cells_hole cells_keep Ψ_cap hε_Ioo1 hCont_F' hPart_F hAff_F
      hUnion_cube hDisj_int hPart_hole hPart_keep hPA_cap hMaps_cap_cube
      hEqOn_hole hEqOn_keep

  have hBdry_F' : ∀ x ∈ closedCube3 1, F' x ∈ V.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1 := by
    intro x hx
    by_cases hxh : x ∈ D_hole
    · rw [hEqOn_hole hxh, hBdry_F (Ψ_cap x) (hMaps_cap_cube hxh)]
      have hcap := hCap_openCube x hxh
      have hx_in := hHole_lt1 x hxh
      have hne1 : max (|Ψ_cap x 0|) (|Ψ_cap x 1|) ≠ 1 :=
        ne_of_lt (max_lt (hcap 0) (hcap 1))
      have hne2 : max (|x 0|) (|x 1|) ≠ 1 :=
        ne_of_lt (max_lt hx_in.1 hx_in.2)
      exact ⟨fun h => absurd h hne1, fun h => absurd h hne2⟩
    · dsimp only [F']
      simp only [hxh, ↓reduceIte]
      rw [hBdry_F (scaleZ3 ε x) (hScale_maps hε_Ioo1 hx), hScale0, hScale1]

  have hRim_F' : ∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
      F' x ∉ V.newBdryCarrier ∧ V.baseMap (F' x) ∈ O_B := by
    intro x hx hmax
    have hxh : x ∉ D_hole := by
      intro h_in
      have hlt : max (|x 0|) (|x 1|) < 1 := max_lt (hHole_lt1 x h_in).1 (hHole_lt1 x h_in).2
      linarith
    dsimp only [F']
    simp only [hxh, ↓reduceIte]
    have hmax_s : max (|(scaleZ3 ε x) 0|) (|(scaleZ3 ε x) 1|) = 1 := by
      rwa [hScale0, hScale1]
    exact hRim_F (scaleZ3 ε x) (hScale_maps hε_Ioo1 hx) hmax_s

  have hSqPerim_ge1 : ∀ s : ℝ, 1 ≤ max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) := by
    intro s
    unfold sqPerimParam
    have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp only [h1, ↓reduceIte]
    split_ifs
    · exact le_trans (by norm_num : (1 : ℝ) ≤ |(1 : ℝ)|) (le_max_left _ _)
    · exact le_trans (by norm_num : (1 : ℝ) ≤ |(1 : ℝ)|) (le_max_right _ _)
    · exact le_trans (by norm_num : (1 : ℝ) ≤ |(-1 : ℝ)|) (le_max_left _ _)
    · exact le_trans (by norm_num : (1 : ℝ) ≤ |(-1 : ℝ)|) (le_max_right _ _)

  have hEss_F' : ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_bdry)
      (fun t => V.baseMap (F' (mkCubePt (sqPerimParam 1 (8 * t)) 0))) := by
    have hLoopEq : (fun t => V.baseMap (F' (mkCubePt (sqPerimParam 1 (8 * t)) 0))) =
        (fun t => V.baseMap (F (mkCubePt (sqPerimParam 1 (8 * t)) 0))) := by
      funext t
      set p := sqPerimParam 1 (8 * t)
      have hx_not_hole : mkCubePt p 0 ∉ D_hole := by
        intro h_in
        obtain ⟨h0, h1⟩ := hHole_lt1 (mkCubePt p 0) h_in
        rw [hMk0] at h0
        rw [hMk1] at h1
        have hlt : max (|p.1|) (|p.2|) < 1 := max_lt h0 h1
        linarith [hSqPerim_ge1 (8 * t)]
      dsimp only [F']
      simp only [hx_not_hole, ↓reduceIte, hScale_mk0]
    rwa [hLoopEq]

  
  let r'_0 : ℝ := min r_loc d_rim
  have hr'_0 : 0 < r'_0 := lt_min hr_loc hd_rim
  have hLocInj_F'_0 : ∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1,
      ‖x₁ - x₂‖ < r'_0 → F' x₁ = F' x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hdist hEq
    have hdist_loc : ‖x₁ - x₂‖ < r_loc := lt_of_lt_of_le hdist (min_le_left _ _)
    have hdist_rim : ‖x₁ - x₂‖ < d_rim := lt_of_lt_of_le hdist (min_le_right _ _)
    by_cases h1 : x₁ ∈ D_hole
    · by_cases h2 : x₂ ∈ D_hole
      · rw [hEqOn_hole h1, hEqOn_hole h2] at hEq
        have hΨeq : Ψ_cap x₁ = Ψ_cap x₂ :=
          hInj_P1out (hP1in_sub_P1out (hCap_P1in x₁ h1))
            (hP1in_sub_P1out (hCap_P1in x₂ h2)) hEq
        exact hInj_cap h1 h2 hΨeq
      · have hx₂_keep : x₂ ∈ W_keep_cube := by
          have hu : x₂ ∈ D_hole ∪ W_keep_cube := hUnion_cube.symm ▸ hx₂
          exact hu.resolve_left h2
        have hx₂_B : (x₂ 0, x₂ 1) ∈ B_col2 := hNear_hole x₁ h1 x₂ hx₂_keep hdist_rim
        have hs₂_W : scaleZ3 ε x₂ ∈ W_col2 := hScale_in_Wcol2 x₂ hx₂ hx₂_B
        rw [hEqOn_hole h1] at hEq
        dsimp only [F'] at hEq
        simp only [h2, ↓reduceIte] at hEq
        rw [← hEq_F_Φ21 (scaleZ3 ε x₂) hs₂_W] at hEq
        have hΨeq : Ψ_cap x₁ = Φ₂₁ (scaleZ3 ε x₂) :=
          hInj_P1out (hP1in_sub_P1out (hCap_P1in x₁ h1)) (hMaps_Φ21 hs₂_W) hEq
        exact hCross_inj x₁ h1 x₂ hx₂_keep hx₂_B hΨeq
    · by_cases h2 : x₂ ∈ D_hole
      · have hx₁_keep : x₁ ∈ W_keep_cube := by
          have hu : x₁ ∈ D_hole ∪ W_keep_cube := hUnion_cube.symm ▸ hx₁
          exact hu.resolve_left h1
        have hdist_symm : ‖x₂ - x₁‖ < d_rim := by rwa [norm_sub_rev]
        have hx₁_B : (x₁ 0, x₁ 1) ∈ B_col2 := hNear_hole x₂ h2 x₁ hx₁_keep hdist_symm
        have hs₁_W : scaleZ3 ε x₁ ∈ W_col2 := hScale_in_Wcol2 x₁ hx₁ hx₁_B
        rw [hEqOn_hole h2] at hEq
        dsimp only [F'] at hEq
        simp only [h1, ↓reduceIte] at hEq
        rw [← hEq_F_Φ21 (scaleZ3 ε x₁) hs₁_W] at hEq
        have hΨeq : Ψ_cap x₂ = Φ₂₁ (scaleZ3 ε x₁) :=
          hInj_P1out (hP1in_sub_P1out (hCap_P1in x₂ h2)) (hMaps_Φ21 hs₁_W) hEq.symm
        exact (hCross_inj x₂ h2 x₁ hx₁_keep hx₁_B hΨeq).symm
      · dsimp only [F'] at hEq
        simp only [h1, h2, ↓reduceIte] at hEq
        have hsn : ‖scaleZ3 ε x₁ - scaleZ3 ε x₂‖ < r_loc :=
          lt_of_le_of_lt (hScale_norm_le hε_Ioo1 x₁ x₂) hdist_loc
        have hseq : scaleZ3 ε x₁ = scaleZ3 ε x₂ :=
          hLocInj_F (scaleZ3 ε x₁) (hScale_maps hε_Ioo1 hx₁)
            (scaleZ3 ε x₂) (hScale_maps hε_Ioo1 hx₂) hsn hEq
        exact hScale_inj hε_Ioo1 hseq

  have hBic_F' : IsLocallyInjZHBicollar V F' r'_0 :=
    ⟨hr'_0, hCont_F', hMaps_F', ⟨cells', hPart_F', hAff_F'⟩, hBdry_F', hLocInj_F'_0⟩
  have hSurj_F' :=
    zh_bicollar_star_local_surjectivity N_base M_carr M_bdry V F' r'_0 hVal_V hBic_F'

  
  have hNoHoleSing : ∀ p ∈ closedSquare2 1, ∀ q ∈ closedSquare2 1,
      mkCubePt p 0 ∈ D_hole → F' (mkCubePt p 0) = F' (mkCubePt q 0) → p = q := by
    intro p hp q hq hp_hole hEq
    by_cases hq_hole : mkCubePt q 0 ∈ D_hole
    · rw [hEqOn_hole hp_hole, hEqOn_hole hq_hole] at hEq
      have hΨeq : Ψ_cap (mkCubePt p 0) = Ψ_cap (mkCubePt q 0) :=
        hInj_P1out (hP1in_sub_P1out (hCap_P1in _ hp_hole))
          (hP1in_sub_P1out (hCap_P1in _ hq_hole)) hEq
      exact hMk_inj0 (hInj_cap hp_hole hq_hole hΨeq)
    · exfalso
      have hq_cube : mkCubePt q 0 ∈ closedCube3 1 := hMk_mem_cube hq (by norm_num)
      have hq_keep : mkCubePt q 0 ∈ W_keep_cube :=
        (hUnion_cube.symm ▸ hq_cube).resolve_left hq_hole
      have hq_not_C2 : q ∉ jordanDisk2D C₂ :=
        fun hq_C2 => hq_hole (hC2_in_hole q hq_C2).1
      have hq_not_intC2 : q ∉ jordanInt2D C₂ :=
        fun hq_int => hq_not_C2 (Or.inr hq_int)
      rw [hEqOn_hole hp_hole] at hEq
      dsimp only [F'] at hEq
      simp only [hq_hole, ↓reduceIte, hScale_mk0] at hEq
      by_cases hq_rim : q ∈ jordanDisk2D C₂_rim
      · have hq_B : q ∈ B_col2 := ⟨hq_rim, hq_not_intC2⟩
        have hq_mkB : ((mkCubePt q 0) 0, (mkCubePt q 0) 1) ∈ B_col2 := by
          rw [hMk0, hMk1]; exact hq_B
        have hq_W : scaleZ3 ε (mkCubePt q 0) ∈ W_col2 :=
          hScale_in_Wcol2 (mkCubePt q 0) hq_cube hq_mkB
        have hEq_Φ : F (Ψ_cap (mkCubePt p 0)) = F (Φ₂₁ (scaleZ3 ε (mkCubePt q 0))) := by
          rw [hEq_F_Φ21 _ hq_W, hScale_mk0, hEq]
        have hΨeq : Ψ_cap (mkCubePt p 0) = Φ₂₁ (scaleZ3 ε (mkCubePt q 0)) :=
          hInj_P1out (hP1in_sub_P1out (hCap_P1in _ hp_hole)) (hMaps_Φ21 hq_W) hEq_Φ
        have hmkeq := hCross_inj (mkCubePt p 0) hp_hole (mkCubePt q 0) hq_keep hq_mkB hΨeq
        exact hq_hole (hmkeq ▸ hp_hole)
      · by_cases hq_U1 : q ∈ U₁_out
        · have hq_P1out : mkCubePt q 0 ∈ P₁_out := by
            refine ⟨?_, ?_⟩
            · rw [hMk0, hMk1]; exact hq_U1
            · rw [hMk2, abs_zero]; exact le_trans (le_of_lt hη_in) hη_in_le
          have hΨeq : Ψ_cap (mkCubePt p 0) = mkCubePt q 0 :=
            hInj_P1out (hP1in_sub_P1out (hCap_P1in _ hp_hole)) hq_P1out hEq
          have hz_zero : (Ψ_cap (mkCubePt p 0)) 2 = 0 := by
            rw [hΨeq, hMk2]
          have hlo : δ₀ - ε ≤ σ_side * (Ψ_cap (mkCubePt p 0)) 2 :=
            (hCap_in (mkCubePt p 0) hp_hole).2.2
          rw [hz_zero, mul_zero] at hlo
          linarith [hε_mem.1, h4ε_lt]
        · exact hFar_sep q ⟨hq, hq_rim⟩ hq_U1
            ⟨Ψ_cap (mkCubePt p 0), hCap_P1in _ hp_hole, hEq⟩

  have hDouble_outside : ∀ p ∈ closedSquare2 1, ∀ q ∈ closedSquare2 1,
      p ≠ q → F' (mkCubePt p 0) = F' (mkCubePt q 0) →
      mkCubePt p 0 ∉ D_hole ∧ mkCubePt q 0 ∉ D_hole ∧
      p ∉ jordanDisk2D C₂ ∧ q ∉ jordanDisk2D C₂ ∧
      F (mkCubePt p 0) = F (mkCubePt q 0) := by
    intro p hp q hq hpq hEq
    have hp_nh : mkCubePt p 0 ∉ D_hole :=
      fun h => hpq (hNoHoleSing p hp q hq h hEq)
    have hq_nh : mkCubePt q 0 ∉ D_hole :=
      fun h => hpq (hNoHoleSing q hq p hp h hEq.symm).symm
    have hp_nC2 : p ∉ jordanDisk2D C₂ := fun h => hp_nh (hC2_in_hole p h).1
    have hq_nC2 : q ∉ jordanDisk2D C₂ := fun h => hq_nh (hC2_in_hole q h).1
    have hEq_F : F (mkCubePt p 0) = F (mkCubePt q 0) := by
      dsimp only [F'] at hEq
      simpa only [hp_nh, hq_nh, ↓reduceIte, hScale_mk0] using hEq
    exact ⟨hp_nh, hq_nh, hp_nC2, hq_nC2, hEq_F⟩

  let allCurves' : List (Set (ℝ × ℝ)) :=
    (cirPairs'.flatMap (fun P => [polyEdgeSet2D P.1, polyEdgeSet2D P.2])) ++
    (arcPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]))

  have hCurve_not_hole : ∀ S ∈ allCurves', ∀ p ∈ S,
      mkCubePt p 0 ∉ D_hole ∧ F' (mkCubePt p 0) = F (mkCubePt p 0) := by
    intro S hS p hp
    have hp_nh : mkCubePt p 0 ∉ D_hole := by
      intro h_in
      have hp_int : p ∈ jordanInt2D C₂_rim := by
        have h01 := (hHole_sub h_in).2
        rwa [hMk0, hMk1] at h01
      obtain ⟨q₂, hq₂, hlt⟩ := hRim_close p (Or.inr hp_int)
      have hge := hSep_curves' S hS p hp q₂ hq₂
      linarith
    refine ⟨hp_nh, ?_⟩
    dsimp only [F']
    simp only [hp_nh, ↓reduceIte, hScale_mk0]

  have hPairAppend : ∀ {α : Type} {R : α → α → Prop} {l₁ l₂ : List α},
      List.Pairwise R (l₁ ++ l₂) → List.Pairwise R l₁ ∧ List.Pairwise R l₂ := by
    intro α R l₁ l₂ h
    induction l₁ with
    | nil => exact ⟨List.Pairwise.nil, h⟩
    | cons a tl ih =>
      cases h with
      | cons ha htl =>
        exact ⟨List.Pairwise.cons (fun x hx => ha x (List.mem_append_left _ hx)) (ih htl).1,
          (ih htl).2⟩

  have hPairFlatTwo : ∀ {α β : Type} {R : β → β → Prop}
      (f₁ f₂ : α → β) (xs : List α),
      List.Pairwise R (xs.flatMap (fun P => [f₁ P, f₂ P])) →
      ∀ P ∈ xs, R (f₁ P) (f₂ P) := by
    intro α β R f₁ f₂ xs h
    induction xs with
    | nil => intro P hP; cases hP
    | cons P₀ tl ih =>
      change List.Pairwise R (f₁ P₀ :: f₂ P₀ :: tl.flatMap (fun P => [f₁ P, f₂ P])) at h
      cases h with
      | cons h1 h2 =>
        cases h2 with
        | cons _ htl =>
          intro P hP
          rcases List.mem_cons.mp hP with rfl | hP_tl
          · exact h1 (f₂ P) (List.mem_cons_self)
          · exact ih htl P hP_tl

  obtain ⟨hPairCir', hPairArc'⟩ := hPairAppend hPairDisj'
  have hDisjCirPair : ∀ P ∈ cirPairs', Disjoint (polyEdgeSet2D P.1) (polyEdgeSet2D P.2) :=
    hPairFlatTwo (fun P => polyEdgeSet2D P.1) (fun P => polyEdgeSet2D P.2) cirPairs' hPairCir'
  have hDisjArcPair : ∀ P ∈ arcPairs, Disjoint (polyArcSet2D P.1) (polyArcSet2D P.2) :=
    hPairFlatTwo (fun P => polyArcSet2D P.1) (fun P => polyArcSet2D P.2) arcPairs hPairArc'

  
  refine ⟨F', cirPairs', arcPairs, by omega, ?_⟩
  refine ⟨hCont_F', hMaps_F', ⟨cells', hPart_F', hAff_F'⟩, hBdry_F', hRim_F', hEss_F',
    ?_, ?_, ?_⟩
  · 
    refine ⟨r'_0 / 2, by linarith, ?_, ?_⟩
    · intro x₁ hx₁ x₂ hx₂ hlt hEq
      exact hLocInj_F'_0 x₁ hx₁ x₂ hx₂ (by linarith) hEq
    · intro p hp_sing q hq hqp hEq
      have hp_sq : p ∈ closedSquare2 1 := hp_sing.1
      have hDist : 2 * (r'_0 / 2) ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ := by
        by_contra hlt
        have hlt' : ‖mkCubePt p 0 - mkCubePt q 0‖ < r'_0 := by linarith
        have hmkeq := hLocInj_F'_0 (mkCubePt p 0) (hMk_mem_cube hp_sq (by norm_num))
          (mkCubePt q 0) (hMk_mem_cube hq (by norm_num)) hlt' hEq
        exact hqp (hMk_inj0 hmkeq).symm
      refine ⟨hDist, ?_⟩
      intro r₁ hr₁
      let r₁_eff : ℝ := min r₁ r'_0
      have hr₁_eff_pos : 0 < r₁_eff := lt_min hr₁ hr'_0
      have hr₁_eff_le : r₁_eff ≤ r'_0 := min_le_right _ _
      have hp_cube : mkCubePt p 0 ∈ closedCube3 1 := hMk_mem_cube hp_sq (by norm_num)
      have hp_zlt1 : |(mkCubePt p 0) 2| < 1 := by rw [hMk2]; norm_num
      obtain ⟨η_open, hη_open, hBall_surj⟩ :=
        hSurj_F' (mkCubePt p 0) hp_cube hp_zlt1 r₁_eff hr₁_eff_pos hr₁_eff_le
      have hq_cube : mkCubePt q 0 ∈ closedCube3 1 := hMk_mem_cube hq (by norm_num)
      obtain ⟨δ, hδ, hContAt_q⟩ :=
        Metric.continuousOn_iff.mp hCont_F' (mkCubePt q 0) hq_cube η_open hη_open
      refine ⟨δ, hδ, ?_⟩
      intro q' hq' s hs hclose
      have hy_cube : mkCubePt q' s ∈ closedCube3 1 := hMk_mem_cube hq' hs
      have hdist_y : dist (mkCubePt q' s) (mkCubePt q 0) < δ := by
        rwa [dist_eq_norm]
      have hF_close : ‖F' (mkCubePt q' s) - F' (mkCubePt p 0)‖ < η_open := by
        rw [hEq, ← dist_eq_norm]
        exact hContAt_q (mkCubePt q' s) hy_cube hdist_y
      obtain ⟨x₁, hx₁_cube, hx₁_lt, hx₁_eq⟩ :=
        hBall_surj (F' (mkCubePt q' s)) (hMaps_F' hy_cube) hF_close
      exact ⟨x₁, hx₁_cube, lt_of_lt_of_le hx₁_lt (min_le_left _ _), hx₁_eq.symm⟩
  · 
    intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h13
    by_cases heq12 : p₁ = p₂
    · exact Or.inl heq12
    · by_cases heq13 : p₁ = p₃
      · exact Or.inr (Or.inl heq13)
      · have hF12 := (hDouble_outside p₁ hp₁ p₂ hp₂ heq12 h12).2.2.2.2
        have hF13 := (hDouble_outside p₁ hp₁ p₃ hp₃ heq13 h13).2.2.2.2
        exact hNoTriple_F p₁ hp₁ p₂ hp₂ p₃ hp₃ hF12 hF13
  · 
    have hMemCir1 : ∀ {P}, P ∈ cirPairs' → polyEdgeSet2D P.1 ∈ allCurves' := by
      intro P hP
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨P, hP, by simp⟩)
    have hMemCir2 : ∀ {P}, P ∈ cirPairs' → polyEdgeSet2D P.2 ∈ allCurves' := by
      intro P hP
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨P, hP, by simp⟩)
    have hMemArc1 : ∀ {P}, P ∈ arcPairs → polyArcSet2D P.1 ∈ allCurves' := by
      intro P hP
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨P, hP, by simp⟩)
    have hMemArc2 : ∀ {P}, P ∈ arcPairs → polyArcSet2D P.2 ∈ allCurves' := by
      intro P hP
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨P, hP, by simp⟩)
    have hCir12' : ∀ P ∈ cirPairs',
        ∀ p ∈ polyEdgeSet2D P.1, ∃ q ∈ polyEdgeSet2D P.2, F' (mkCubePt p 0) = F' (mkCubePt q 0) := by
      intro P hP p hp
      obtain ⟨q, hq, hEq⟩ := (hCir_F P (hSub_cir' P hP)).2.2.2.2.2.2.1 p hp
      refine ⟨q, hq, ?_⟩
      rw [(hCurve_not_hole _ (hMemCir1 hP) p hp).2,
          (hCurve_not_hole _ (hMemCir2 hP) q hq).2, hEq]
    have hCir21' : ∀ P ∈ cirPairs',
        ∀ q ∈ polyEdgeSet2D P.2, ∃ p ∈ polyEdgeSet2D P.1, F' (mkCubePt p 0) = F' (mkCubePt q 0) := by
      intro P hP q hq
      obtain ⟨p, hp, hEq⟩ := (hCir_F P (hSub_cir' P hP)).2.2.2.2.2.2.2 q hq
      refine ⟨p, hp, ?_⟩
      rw [(hCurve_not_hole _ (hMemCir1 hP) p hp).2,
          (hCurve_not_hole _ (hMemCir2 hP) q hq).2, hEq]
    have hArc12' : ∀ P ∈ arcPairs,
        ∀ p ∈ polyArcSet2D P.1, ∃ q ∈ polyArcSet2D P.2, F' (mkCubePt p 0) = F' (mkCubePt q 0) := by
      intro P hP p hp
      obtain ⟨q, hq, hEq⟩ := (hArc_F P hP).2.2.1 p hp
      refine ⟨q, hq, ?_⟩
      rw [(hCurve_not_hole _ (hMemArc1 hP) p hp).2,
          (hCurve_not_hole _ (hMemArc2 hP) q hq).2, hEq]
    have hArc21' : ∀ P ∈ arcPairs,
        ∀ q ∈ polyArcSet2D P.2, ∃ p ∈ polyArcSet2D P.1, F' (mkCubePt p 0) = F' (mkCubePt q 0) := by
      intro P hP q hq
      obtain ⟨p, hp, hEq⟩ := (hArc_F P hP).2.2.2 q hq
      refine ⟨p, hp, ?_⟩
      rw [(hCurve_not_hole _ (hMemArc1 hP) p hp).2,
          (hCurve_not_hole _ (hMemArc2 hP) q hq).2, hEq]
    refine ⟨?_, ?_, hPairDisj', ?_⟩
    · intro P hP
      obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := hCir_F P (hSub_cir' P hP)
      exact ⟨h1, h2, h3, h4, h5, h6, hCir12' P hP, hCir21' P hP⟩
    · intro P hP
      obtain ⟨h1, h2, _, _⟩ := hArc_F P hP
      exact ⟨h1, h2, hArc12' P hP, hArc21' P hP⟩
    · ext p
      constructor
      · rintro ⟨hp_sq, q, hq_sq, hqp, hEq⟩
        obtain ⟨_, _, hp_nC2, hq_nC2, hEq_F⟩ :=
          hDouble_outside p hp_sq q hq_sq hqp.symm hEq
        exact hExtSing' p ⟨hp_sq, hp_nC2⟩ q ⟨hq_sq, hq_nC2⟩ hqp.symm hEq_F
      · intro hp_mem
        rcases Set.mem_iUnion₂.mp hp_mem with ⟨S, hS, hpS⟩
        rcases List.mem_append.mp hS with hCirS | hArcS
        · rcases List.mem_flatMap.mp hCirS with ⟨P, hP, hSP⟩
          obtain ⟨_, _, hSub1, _, _, hSub2, _, _⟩ := hCir_F P (hSub_cir' P hP)
          have hSubSq1 : polyEdgeSet2D P.1 ⊆ closedSquare2 1 :=
            fun u hu => ⟨le_of_lt (hSub1 hu).1, le_of_lt (hSub1 hu).2⟩
          have hSubSq2 : polyEdgeSet2D P.2 ⊆ closedSquare2 1 :=
            fun u hu => ⟨le_of_lt (hSub2 hu).1, le_of_lt (hSub2 hu).2⟩
          have hDisj12 := hDisjCirPair P hP
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
          rcases hSP with rfl | rfl
          · obtain ⟨q, hq, hEq'⟩ := hCir12' P hP p hpS
            refine ⟨hSubSq1 hpS, q, hSubSq2 hq, ?_, hEq'⟩
            intro hqp
            exact Set.disjoint_left.mp hDisj12 hpS (hqp ▸ hq)
          · obtain ⟨q, hq, hEq'⟩ := hCir21' P hP p hpS
            refine ⟨hSubSq2 hpS, q, hSubSq1 hq, ?_, hEq'.symm⟩
            intro hqp
            exact Set.disjoint_left.mp hDisj12 (hqp ▸ hq) hpS
        · rcases List.mem_flatMap.mp hArcS with ⟨P, hP, hSP⟩
          obtain ⟨hProp1, hProp2, _, _⟩ := hArc_F P hP
          have hSubSq1 : polyArcSet2D P.1 ⊆ closedSquare2 1 := hProp1.2.2.2.2.1
          have hSubSq2 : polyArcSet2D P.2 ⊆ closedSquare2 1 := hProp2.2.2.2.2.1
          have hDisj12 := hDisjArcPair P hP
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
          rcases hSP with rfl | rfl
          · obtain ⟨q, hq, hEq'⟩ := hArc12' P hP p hpS
            refine ⟨hSubSq1 hpS, q, hSubSq2 hq, ?_, hEq'⟩
            intro hqp
            exact Set.disjoint_left.mp hDisj12 hpS (hqp ▸ hq)
          · obtain ⟨q, hq, hEq'⟩ := hArc21' P hP p hpS
            refine ⟨hSubSq2 hpS, q, hSubSq1 hq, ?_, hEq'.symm⟩
            intro hqp
            exact Set.disjoint_left.mp hDisj12 (hqp ▸ hq) hpS


theorem zh_bicollar_pl_homeo_pullback : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (V : ZHLoopMan3 N_base)
      (F : R3 → (Fin V.n → ℝ))
      (arcPairs arcPairs' : List (List (ℝ × ℝ) × List (ℝ × ℝ)))
      (Θ Θ_inv : ℝ × ℝ → ℝ × ℝ),
      IsValidZHLoopMan3 M_carr M_bdry V →
      ZHImmersedDiskBicollar O_B M_bdry V F [] arcPairs →
      IsOrientPreservingSq2PLHomeo Θ Θ_inv →
      (∀ P' ∈ arcPairs', IsProperSimpleArc2D P'.1 ∧ IsProperSimpleArc2D P'.2) →
      (∀ P' ∈ arcPairs', ∃ P₀ ∈ arcPairs,
        (Θ '' polyArcSet2D P'.1 = polyArcSet2D P₀.1 ∧
         Θ '' polyArcSet2D P'.2 = polyArcSet2D P₀.2) ∨
        (Θ '' polyArcSet2D P'.1 = polyArcSet2D P₀.2 ∧
         Θ '' polyArcSet2D P'.2 = polyArcSet2D P₀.1)) →
      List.Pairwise Disjoint
        (arcPairs'.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2])) →
      (⋃ S ∈ arcPairs'.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]), Θ '' S) =
        (⋃ S ∈ arcPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]), S) →
      ZHImmersedDiskBicollar O_B M_bdry V
        (fun x : R3 => F (mkCubePt (Θ (x 0, x 1)) (x 2))) [] arcPairs' :=
by
  classical
  intro N_base M_carr M_bdry O_B V F arcPairs arcPairs' Θ Θ_inv
    hValid hImm hPL hProper' hMapPairs' hDisj' hUnion'
  obtain ⟨hF_cont, hF_maps, ⟨cells_F, hPart_F, hAff_F⟩, hF_bdry, hF_rim, hF_ess,
    ⟨r_loc, hr_loc, hF_locInj, hF_cross⟩, hF_triple, hF_curves⟩ := hImm
  obtain ⟨hΘ_cont, hΘinv_cont, hΘ_maps, hΘinv_maps, hΘ_left, hΘ_right, hΘ_rim,
    ⟨domTris, ⟨hDet, hDisj2D, hCov2D⟩, hAffΘ⟩, _, ⟨θ, hCont_θ, hPer_θ, hEq_θ⟩⟩ := hPL

  
  let Θ₃ : R3 → R3 := fun x => mkCubePt (Θ (x 0, x 1)) (x 2)
  let Θ₃_inv : R3 → R3 := fun y => mkCubePt (Θ_inv (y 0, y 1)) (y 2)
  let F' : R3 → (Fin V.n → ℝ) := fun x => F (mkCubePt (Θ (x 0, x 1)) (x 2))

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_xy : Continuous (fun x : R3 => (x 0, x 1)) :=
    (hCont_coord 0).prodMk (hCont_coord 1)
  have hCont_mkpz : Continuous (fun q : (ℝ × ℝ) × ℝ => mkCubePt q.1 q.2) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [mkCubePt, BraidClosure.mkR3]
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
    · exact continuous_snd
  have hMaps_xy : Set.MapsTo (fun x : R3 => (x 0, x 1)) (closedCube3 1) (closedSquare2 1) :=
    fun x hx => ⟨hx 0, hx 1⟩
  have hSq_mk0 : ∀ p : ℝ × ℝ, p ∈ closedSquare2 1 → mkCubePt p 0 ∈ closedCube3 1 := by
    intro p hp i
    fin_cases i
    · exact hp.1
    · exact hp.2
    · change |(0 : ℝ)| ≤ 1; norm_num
  have hSq_mks : ∀ p : ℝ × ℝ, p ∈ closedSquare2 1 → ∀ s : ℝ, |s| ≤ 1 →
      mkCubePt p s ∈ closedCube3 1 := by
    intro p hp s hs i
    fin_cases i
    · exact hp.1
    · exact hp.2
    · exact hs
  have hMkXY : ∀ (p : ℝ × ℝ) (z : ℝ), ((mkCubePt p z) 0, (mkCubePt p z) 1) = p :=
    fun _ _ => Prod.ext rfl rfl
  have hMkZ : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := fun _ _ => rfl

  have hCont_Θ₃ : ContinuousOn Θ₃ (closedCube3 1) := by
    have h1 : ContinuousOn (fun x : R3 => (Θ (x 0, x 1), x 2)) (closedCube3 1) :=
      (hΘ_cont.comp hCont_xy.continuousOn hMaps_xy).prodMk (hCont_coord 2).continuousOn
    exact hCont_mkpz.comp_continuousOn h1
  have hCont_Θ₃inv : ContinuousOn Θ₃_inv (closedCube3 1) := by
    have h1 : ContinuousOn (fun y : R3 => (Θ_inv (y 0, y 1), y 2)) (closedCube3 1) :=
      (hΘinv_cont.comp hCont_xy.continuousOn hMaps_xy).prodMk (hCont_coord 2).continuousOn
    exact hCont_mkpz.comp_continuousOn h1
  have hMaps_Θ₃ : Set.MapsTo Θ₃ (closedCube3 1) (closedCube3 1) := by
    intro x hx
    exact hSq_mks (Θ (x 0, x 1)) (hΘ_maps (hMaps_xy hx)) (x 2) (hx 2)
  have hMaps_Θ₃inv : Set.MapsTo Θ₃_inv (closedCube3 1) (closedCube3 1) := by
    intro y hy
    exact hSq_mks (Θ_inv (y 0, y 1)) (hΘinv_maps (hMaps_xy hy)) (y 2) (hy 2)
  have hLeft_Θ₃ : ∀ x ∈ closedCube3 1, Θ₃_inv (Θ₃ x) = x := by
    intro x hx
    dsimp only [Θ₃, Θ₃_inv]
    rw [hMkXY, hMkZ, hΘ_left (x 0, x 1) (hMaps_xy hx)]
    ext k; fin_cases k <;> rfl
  have hRight_Θ₃ : ∀ y ∈ closedCube3 1, Θ₃ (Θ₃_inv y) = y := by
    intro y hy
    dsimp only [Θ₃, Θ₃_inv]
    rw [hMkXY, hMkZ, hΘ_right (y 0, y 1) (hMaps_xy hy)]
    ext k; fin_cases k <;> rfl
  have hRim_Θ₃ : ∀ x ∈ closedCube3 1,
      max (|(Θ₃ x) 0|) (|(Θ₃ x) 1|) = 1 ↔ max (|x 0|) (|x 1|) = 1 :=
    fun x hx => hΘ_rim (x 0, x 1) (hMaps_xy hx)
  have hΘ₃_mk : ∀ (p : ℝ × ℝ) (z : ℝ), Θ₃ (mkCubePt p z) = mkCubePt (Θ p) z := by
    intro p z; dsimp only [Θ₃]; rw [hMkXY, hMkZ]
  have hΘ₃inv_mk : ∀ (q : ℝ × ℝ) (z : ℝ), Θ₃_inv (mkCubePt q z) = mkCubePt (Θ_inv q) z := by
    intro q z; dsimp only [Θ₃_inv]; rw [hMkXY, hMkZ]

  have hOpenCube1 : IsOpen (openCube3 1) := by
    have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hOpenSubClosed1 : openCube3 1 ⊆ closedCube3 1 :=
    fun _ hx i => le_of_lt (hx i)
  have hClosedCube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
      intro i
      have hi := hx i
      have h0 := abs_nonneg (x i)
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg x]

  have hIntClosedCube1 : interior (closedCube3 1) ⊆ openCube3 1 := by
    intro x hx k
    obtain ⟨ε, hε, hBall'⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hBall : Metric.ball x ε ⊆ closedCube3 1 := hBall'.trans interior_subset
    have hAxisNorm : ‖arrAxisVec k‖ ≤ 1 := by
      have hsq : ‖arrAxisVec k‖ ^ 2 = 1 := by
        fin_cases k <;> {
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
          simp [arrAxisVec, BraidClosure.mkR3]
        }
      nlinarith [norm_nonneg (arrAxisVec k)]
    have hMemShift : ∀ δ : ℝ, |δ| < ε → x + δ • arrAxisVec k ∈ closedCube3 1 := by
      intro δ hδ
      apply hBall
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      nlinarith [abs_nonneg δ, norm_nonneg (arrAxisVec k)]
    have hCoordShift : ∀ δ : ℝ, (x + δ • arrAxisVec k) k = x k + δ := by
      intro δ
      fin_cases k <;> simp [arrAxisVec, BraidClosure.mkR3]
    have hHi : |x k + ε / 2| ≤ 1 := by
      rw [← hCoordShift (ε / 2)]
      exact hMemShift (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith) k
    have hLo : |x k + -(ε / 2)| ≤ 1 := by
      rw [← hCoordShift (-(ε / 2))]
      exact hMemShift (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith) k
    exact abs_lt.mpr ⟨by linarith [(abs_le.mp hLo).1], by linarith [(abs_le.mp hHi).2]⟩

  have hMapsOpen_Θ₃ : Set.MapsTo Θ₃ (openCube3 1) (openCube3 1) := by
    intro x hx
    have hxc : x ∈ closedCube3 1 := hOpenSubClosed1 hx
    have hyc : Θ₃ x ∈ closedCube3 1 := hMaps_Θ₃ hxc
    have hmax_lt : max (|x 0|) (|x 1|) < 1 := max_lt (hx 0) (hx 1)
    have hmax_ne : max (|(Θ₃ x) 0|) (|(Θ₃ x) 1|) ≠ 1 :=
      fun hEq => ne_of_lt hmax_lt ((hRim_Θ₃ x hxc).mp hEq)
    have hmax_le : max (|(Θ₃ x) 0|) (|(Θ₃ x) 1|) ≤ 1 := max_le (hyc 0) (hyc 1)
    have hmax_y_lt : max (|(Θ₃ x) 0|) (|(Θ₃ x) 1|) < 1 := lt_of_le_of_ne hmax_le hmax_ne
    intro k
    fin_cases k
    · exact lt_of_le_of_lt (le_max_left _ _) hmax_y_lt
    · exact lt_of_le_of_lt (le_max_right _ _) hmax_y_lt
    · change |x 2| < 1; exact hx 2

  have hMapsOpen_Θ₃inv : Set.MapsTo Θ₃_inv (openCube3 1) (openCube3 1) := by
    intro y hy
    have hyc : y ∈ closedCube3 1 := hOpenSubClosed1 hy
    have hxc : Θ₃_inv y ∈ closedCube3 1 := hMaps_Θ₃inv hyc
    have hmax_lt : max (|y 0|) (|y 1|) < 1 := max_lt (hy 0) (hy 1)
    have hmax_ne : max (|(Θ₃_inv y) 0|) (|(Θ₃_inv y) 1|) ≠ 1 := by
      intro hEq
      have hEq' := (hRim_Θ₃ (Θ₃_inv y) hxc).mpr hEq
      rw [hRight_Θ₃ y hyc] at hEq'
      exact ne_of_lt hmax_lt hEq'
    have hmax_le : max (|(Θ₃_inv y) 0|) (|(Θ₃_inv y) 1|) ≤ 1 := max_le (hxc 0) (hxc 1)
    have hmax_x_lt : max (|(Θ₃_inv y) 0|) (|(Θ₃_inv y) 1|) < 1 := lt_of_le_of_ne hmax_le hmax_ne
    intro k
    fin_cases k
    · exact lt_of_le_of_lt (le_max_left _ _) hmax_x_lt
    · exact lt_of_le_of_lt (le_max_right _ _) hmax_x_lt
    · change |y 2| < 1; exact hy 2

  
  have hPrismSpec : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      (∀ x : R3, x ∈ polyCellSet (ocTriPrismCell3 1 T) ↔
        (x 0, x 1) ∈ triHull2D T ∧ |x 2| ≤ 1) ∧
      (interior (polyCellSet (ocTriPrismCell3 1 T))).Nonempty ∧
      (∀ x : R3, x ∈ interior (polyCellSet (ocTriPrismCell3 1 T)) →
        (x 0, x 1) ∈ interior (triHull2D T)) := by
    have hInnerMk : ∀ (v : ℝ × ℝ) (z₀ : ℝ) (x : R3),
        inner ℝ (mkCubePt v z₀) x = v.1 * x 0 + v.2 * x 1 + z₀ * x 2 := by
      intro v z₀ x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [mkCubePt, BraidClosure.mkR3, RCLike.inner_apply, conj_trivial]
      norm_num
      ring
    rintro ⟨A, B, C⟩ hDT
    dsimp only at hDT
    let D : ℝ := det2D (B - A) (C - A)
    have hD_pos : 0 < D := hDT
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    let nAB : ℝ × ℝ := ((B - A).2, -(B - A).1)
    let nBC : ℝ × ℝ := ((C - B).2, -(C - B).1)
    let nCA : ℝ × ℝ := ((A - C).2, -(A - C).1)
    let β₁ : ℝ × ℝ → ℝ := fun q => det2D (q - A) (C - A) / D
    let β₂ : ℝ × ℝ → ℝ := fun q => det2D (B - A) (q - A) / D
    let β₀ : ℝ × ℝ → ℝ := fun q => 1 - β₁ q - β₂ q
    have hIdAB : ∀ q : ℝ × ℝ, dot2D nAB q - dot2D nAB A = -D * β₂ q := by
      intro q
      dsimp only [β₂]
      rw [neg_mul, mul_div_cancel₀ _ hD_ne]
      dsimp only [nAB, dot2D, det2D]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    have hIdBC : ∀ q : ℝ × ℝ, dot2D nBC q - dot2D nBC B = -D * β₀ q := by
      intro q
      dsimp only [β₀, β₁, β₂]
      field_simp [hD_ne]
      dsimp only [nBC, D, dot2D, det2D]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    have hIdCA : ∀ q : ℝ × ℝ, dot2D nCA q - dot2D nCA C = -D * β₁ q := by
      intro q
      dsimp only [β₁]
      rw [neg_mul, mul_div_cancel₀ _ hD_ne]
      dsimp only [nCA, dot2D, det2D]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    have hBaryEq : ∀ q : ℝ × ℝ, q = β₀ q • A + β₁ q • B + β₂ q • C := by
      intro q
      ext <;> {
        dsimp only [β₀, β₁, β₂, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, smul_eq_mul]
        field_simp [hD_ne]
        dsimp only [D, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      }
    have hTriHullEq : triHull2D (A, B, C) =
        {q : ℝ × ℝ | dot2D nAB q ≤ dot2D nAB A ∧
          dot2D nBC q ≤ dot2D nBC B ∧ dot2D nCA q ≤ dot2D nCA C} := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ ?_
        · intro q hq
          have hD' : 0 < (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) := hD_pos
          rcases hq with hqA | hqB | hqC
          · rw [hqA]
            refine ⟨le_rfl, ?_, ?_⟩
            · dsimp only [nBC, dot2D, Prod.fst_sub, Prod.snd_sub]; nlinarith
            · dsimp only [nCA, dot2D, Prod.fst_sub, Prod.snd_sub]; nlinarith
          · rw [hqB]
            refine ⟨?_, le_rfl, ?_⟩
            · dsimp only [nAB, dot2D, Prod.fst_sub, Prod.snd_sub]; nlinarith
            · dsimp only [nCA, dot2D, Prod.fst_sub, Prod.snd_sub]; nlinarith
          · rw [hqC]
            refine ⟨?_, ?_, le_rfl⟩
            · dsimp only [nAB, dot2D, Prod.fst_sub, Prod.snd_sub]; nlinarith
            · dsimp only [nBC, dot2D, Prod.fst_sub, Prod.snd_sub]; nlinarith
        · intro q₁ hq₁ q₂ hq₂ a b ha hb hab
          have hLin : ∀ (n : ℝ × ℝ) (c : ℝ),
              dot2D n q₁ ≤ c → dot2D n q₂ ≤ c → dot2D n (a • q₁ + b • q₂) ≤ c := by
            intro n c h1 h2
            have hexp : dot2D n (a • q₁ + b • q₂) = a * dot2D n q₁ + b * dot2D n q₂ := by
              dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
              ring
            rw [hexp]
            calc a * dot2D n q₁ + b * dot2D n q₂
                ≤ a * c + b * c :=
                  add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
              _ = (a + b) * c := by ring
              _ = c := by rw [hab, one_mul]
          exact ⟨hLin nAB _ hq₁.1 hq₂.1, hLin nBC _ hq₁.2.1 hq₂.2.1, hLin nCA _ hq₁.2.2 hq₂.2.2⟩
      · rintro q ⟨h1, h2, h3⟩
        have hb2 : 0 ≤ β₂ q := by have := hIdAB q; nlinarith
        have hb0 : 0 ≤ β₀ q := by have := hIdBC q; nlinarith
        have hb1 : 0 ≤ β₁ q := by have := hIdCA q; nlinarith
        have hsum : β₀ q + β₁ q + β₂ q = 1 := by dsimp only [β₀]; ring
        have hA_mem : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (Or.inl rfl)
        have hB_mem : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
        have hC_mem : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
        rw [hBaryEq q]
        rcases eq_or_lt_of_le (add_nonneg hb1 hb2) with h12_zero | h12_pos
        · have hb1_z : β₁ q = 0 := by linarith
          have hb2_z : β₂ q = 0 := by linarith
          have hb0_o : β₀ q = 1 := by linarith
          rw [hb1_z, hb2_z, hb0_o, one_smul, zero_smul, zero_smul, add_zero, add_zero]
          exact hA_mem
        · let s := β₁ q + β₂ q
          have hs_pos : 0 < s := h12_pos
          let qBC : ℝ × ℝ := (β₁ q / s) • B + (β₂ q / s) • C
          have hqBC : qBC ∈ triHull2D (A, B, C) :=
            (convex_convexHull ℝ _) hB_mem hC_mem
              (div_nonneg hb1 (le_of_lt hs_pos)) (div_nonneg hb2 (le_of_lt hs_pos))
              (by dsimp only [s]; field_simp [ne_of_gt hs_pos])
          have hcomb : β₀ q • A + β₁ q • B + β₂ q • C = β₀ q • A + s • qBC := by
            dsimp only [qBC]
            rw [smul_add, smul_smul, smul_smul,
                mul_div_cancel₀ _ (ne_of_gt hs_pos), mul_div_cancel₀ _ (ne_of_gt hs_pos), add_assoc]
          rw [hcomb]
          exact (convex_convexHull ℝ _) hA_mem hqBC hb0 (le_of_lt hs_pos) (by dsimp only [s]; linarith)
    have hPrismEq : ∀ x : R3, x ∈ polyCellSet (ocTriPrismCell3 1 (A, B, C)) ↔
        (x 0, x 1) ∈ triHull2D (A, B, C) ∧ |x 2| ≤ 1 := by
      intro x
      rw [hTriHullEq]
      simp only [polyCellSet, ocTriPrismCell3, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq]
      rw [hInnerMk nAB 0 x, hInnerMk nBC 0 x, hInnerMk nCA 0 x,
          hInnerMk (0, 0) 1 x, hInnerMk (0, 0) (-1) x]
      change (nAB.1 * x 0 + nAB.2 * x 1 + 0 * x 2 ≤ dot2D nAB A ∧
              nBC.1 * x 0 + nBC.2 * x 1 + 0 * x 2 ≤ dot2D nBC B ∧
              nCA.1 * x 0 + nCA.2 * x 1 + 0 * x 2 ≤ dot2D nCA C ∧
              0 * x 0 + 0 * x 1 + 1 * x 2 ≤ 1 ∧
              0 * x 0 + 0 * x 1 + -1 * x 2 ≤ 1) ↔
             (dot2D nAB (x 0, x 1) ≤ dot2D nAB A ∧
              dot2D nBC (x 0, x 1) ≤ dot2D nBC B ∧
              dot2D nCA (x 0, x 1) ≤ dot2D nCA C) ∧ |x 2| ≤ 1
      simp only [dot2D, zero_mul, add_zero, zero_add, one_mul, neg_one_mul, abs_le]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        exact ⟨⟨h1, h2, h3⟩, ⟨by linarith, h4⟩⟩
      · rintro ⟨⟨h1, h2, h3⟩, ⟨h5, h4⟩⟩
        exact ⟨h1, h2, h3, h4, by linarith⟩
    refine ⟨hPrismEq, ?_, ?_⟩
    · let q_c : ℝ × ℝ := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let x_c : R3 := mkCubePt q_c 0
      let O_T : Set R3 := {x : R3 | ∀ p ∈ ocTriPrismCell3 1 (A, B, C), inner ℝ p.1 x < p.2}
      have hOpen_OT : IsOpen O_T := by
        have hEq : O_T = ⋂ p ∈ ocTriPrismCell3 1 (A, B, C), {x : R3 | inner ℝ p.1 x < p.2} := by
          ext x; simp [O_T]
        rw [hEq]
        exact Set.Finite.isOpen_biInter (List.finite_toSet _)
          (fun p _ => isOpen_lt (continuous_const.inner continuous_id) continuous_const)
      have hSub_OT : O_T ⊆ polyCellSet (ocTriPrismCell3 1 (A, B, C)) :=
        fun x hx p hp => le_of_lt (hx p hp)
      refine ⟨x_c, interior_maximal hSub_OT hOpen_OT ?_⟩
      simp only [O_T, ocTriPrismCell3, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq]
      rw [hInnerMk nAB 0 x_c, hInnerMk nBC 0 x_c, hInnerMk nCA 0 x_c,
          hInnerMk (0, 0) 1 x_c, hInnerMk (0, 0) (-1) x_c]
      have hx2 : x_c 2 = 0 := rfl
      rw [hx2]
      have hD' : 0 < (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) := hD_pos
      refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
      · change nAB.1 * q_c.1 + nAB.2 * q_c.2 + 0 * 0 < dot2D nAB A
        dsimp only [nAB, q_c, dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        nlinarith
      · change nBC.1 * q_c.1 + nBC.2 * q_c.2 + 0 * 0 < dot2D nBC B
        dsimp only [nBC, q_c, dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        nlinarith
      · change nCA.1 * q_c.1 + nCA.2 * q_c.2 + 0 * 0 < dot2D nCA C
        dsimp only [nCA, q_c, dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        nlinarith
    · intro x hx
      obtain ⟨ε, hε, hBall'⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have hBall : Metric.ball x ε ⊆ polyCellSet (ocTriPrismCell3 1 (A, B, C)) :=
        hBall'.trans interior_subset
      refine interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self (half_pos hε))
      intro q hq
      rw [Metric.mem_ball, Prod.dist_eq] at hq
      have hq1 : |q.1 - x 0| < ε / 2 := lt_of_le_of_lt (le_max_left _ _) hq
      have hq2 : |q.2 - x 1| < ε / 2 := lt_of_le_of_lt (le_max_right _ _) hq
      let y : R3 := mkCubePt q (x 2)
      have hy_ball : y ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsq : ‖y - x‖ ^ 2 = ∑ i : Fin 3, ‖(y - x).ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (y - x)
        rw [Fin.sum_univ_three] at hsq
        have h0 : ‖(y - x).ofLp 0‖ ^ 2 = |q.1 - x 0| ^ 2 := by
          simp [y, mkCubePt, BraidClosure.mkR3, Real.norm_eq_abs]
        have h1 : ‖(y - x).ofLp 1‖ ^ 2 = |q.2 - x 1| ^ 2 := by
          simp [y, mkCubePt, BraidClosure.mkR3, Real.norm_eq_abs]
        have h2 : ‖(y - x).ofLp 2‖ ^ 2 = 0 := by
          simp [y, mkCubePt, BraidClosure.mkR3]
        rw [h0, h1, h2] at hsq
        have hs1 : |q.1 - x 0| ^ 2 < (ε / 2) ^ 2 := by nlinarith [abs_nonneg (q.1 - x 0)]
        have hs2 : |q.2 - x 1| ^ 2 < (ε / 2) ^ 2 := by nlinarith [abs_nonneg (q.2 - x 1)]
        have hnorm_sq_lt : ‖y - x‖ ^ 2 < ε ^ 2 := by nlinarith
        nlinarith [norm_nonneg (y - x)]
      have hy_prism := (hPrismEq y).mp (hBall hy_ball)
      have hy_tri := hy_prism.1
      have hy01 : (y 0, y 1) = q := Prod.ext rfl rfl
      rwa [hy01] at hy_tri

  
  have hAffLift : ∀ i : Fin domTris.length,
      ∃ M : R3 →ᵃ[ℝ] R3, ∀ x ∈ polyCellSet (ocTriPrismCell3 1 domTris[i]), M x = Θ₃ x := by
    intro i
    obtain ⟨A_T, hEq_AT⟩ := hAffΘ domTris[i] (List.getElem_mem _)
    let L_T : R3 →ₗ[ℝ] R3 := {
      toFun := fun u => mkCubePt (A_T.linear (u 0, u 1)) (u 2)
      map_add' := fun u v => by
        have hxy : ((u + v) 0, (u + v) 1) = (u 0, u 1) + (v 0, v 1) := Prod.ext rfl rfl
        rw [hxy, map_add]
        ext k; fin_cases k <;> simp [mkCubePt, BraidClosure.mkR3]
      map_smul' := fun r u => by
        have hxy : ((r • u) 0, (r • u) 1) = r • (u 0, u 1) := Prod.ext rfl rfl
        rw [hxy, map_smul]
        ext k; fin_cases k <;> simp [mkCubePt, BraidClosure.mkR3]
    }
    let M_T : R3 →ᵃ[ℝ] R3 := L_T.toAffineMap + AffineMap.const ℝ R3 (mkCubePt (A_T 0) 0)
    refine ⟨M_T, fun x hx => ?_⟩
    have hx_tri : (x 0, x 1) ∈ triHull2D domTris[i] :=
      ((hPrismSpec domTris[i] (hDet domTris[i] (List.getElem_mem _))).1 x).mp hx |>.1
    have hAp : A_T (x 0, x 1) = A_T.linear (x 0, x 1) + A_T 0 := by
      simpa only [vadd_eq_add, add_zero] using A_T.map_vadd (0 : ℝ × ℝ) (x 0, x 1)
    have hMT : M_T x = mkCubePt (A_T (x 0, x 1)) (x 2) := by
      change L_T x + mkCubePt (A_T 0) 0 = mkCubePt (A_T (x 0, x 1)) (x 2)
      rw [hAp]
      ext k; fin_cases k <;> simp [L_T, mkCubePt, BraidClosure.mkR3]
    rw [hMT, (hEq_AT hx_tri).symm]

  let M_of : Fin domTris.length → (R3 →ᵃ[ℝ] R3) := fun i => Classical.choose (hAffLift i)
  have hM_of : ∀ (i : Fin domTris.length) (x : R3),
      x ∈ polyCellSet (ocTriPrismCell3 1 domTris[i]) → M_of i x = Θ₃ x :=
    fun i => Classical.choose_spec (hAffLift i)

  have hPullPlaneIff : ∀ (M : R3 →ᵃ[ℝ] R3) (h : R3 × ℝ) (x : R3),
      inner ℝ (pullbackPlane3 M h).1 x ≤ (pullbackPlane3 M h).2 ↔
        inner ℝ h.1 (M x) ≤ h.2 := by
    intro M h x
    dsimp only [pullbackPlane3]
    rw [LinearMap.adjoint_inner_left]
    have hMx : M x = M.linear x + M 0 := by
      simpa only [vadd_eq_add, add_zero] using M.map_vadd (0 : R3) x
    have hlin : M.linear x = M x - M 0 := eq_sub_of_add_eq hMx.symm
    rw [hlin, inner_sub_right]
    exact sub_le_sub_iff_right (inner ℝ h.1 (M 0))

  let mkRefCell : Fin domTris.length × Fin cells_F.length → PolyCell3 :=
    fun ij => ocTriPrismCell3 1 domTris[ij.1] ++ (cells_F[ij.2]).map (pullbackPlane3 (M_of ij.1))

  have hRefCellSet : ∀ (ij : Fin domTris.length × Fin cells_F.length) (x : R3),
      x ∈ polyCellSet (mkRefCell ij) ↔
        x ∈ polyCellSet (ocTriPrismCell3 1 domTris[ij.1]) ∧ Θ₃ x ∈ polyCellSet cells_F[ij.2] := by
    intro ij x
    simp only [mkRefCell, polyCellSet, Set.mem_ofPred_eq, List.mem_append, List.mem_map]
    constructor
    · intro hAll
      have hP : x ∈ polyCellSet (ocTriPrismCell3 1 domTris[ij.1]) :=
        fun p hp => hAll p (Or.inl hp)
      refine ⟨hP, fun q hq => ?_⟩
      have hpb := hAll (pullbackPlane3 (M_of ij.1) q) (Or.inr ⟨q, hq, rfl⟩)
      rw [hPullPlaneIff, hM_of ij.1 x hP] at hpb
      exact hpb
    · rintro ⟨hP, hQ⟩ p (hp | ⟨q, hq, rfl⟩)
      · exact hP p hp
      · rw [hPullPlaneIff, hM_of ij.1 x hP]
        exact hQ q hq

  have hPrismSubCube : ∀ i : Fin domTris.length,
      polyCellSet (ocTriPrismCell3 1 domTris[i]) ⊆ closedCube3 1 := by
    intro i x hx
    have hSpec := (hPrismSpec domTris[i] (hDet domTris[i] (List.getElem_mem _))).1 x
    obtain ⟨hxy_tri, hz_le⟩ := hSpec.mp hx
    have hxy_sq : (x 0, x 1) ∈ closedSquare2 1 := by
      rw [hCov2D]
      exact ⟨domTris[i], List.getElem_mem _, hxy_tri⟩
    intro k
    fin_cases k
    · exact hxy_sq.1
    · exact hxy_sq.2
    · exact hz_le

  have hPolyClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) =
          {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hPolyConv : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    calc inner ℝ p.1 (a • x + b • y)
        = a * inner ℝ p.1 x + b * inner ℝ p.1 y := by
          rw [inner_add_right, inner_smul_right, inner_smul_right]
      _ ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hConvDense : ∀ {C : Set R3}, Convex ℝ C → (interior C).Nonempty →
      ∀ x ∈ C, ∀ ε : ℝ, 0 < ε → ∃ u ∈ interior C, dist u x < ε := by
    intro C hConv ⟨x₀, hx₀⟩ x hx ε hε
    obtain ⟨r₀, hr₀, hBall₀'⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    have hBall₀ : Metric.ball x₀ r₀ ⊆ C := hBall₀'.trans interior_subset
    have hden : 0 < ‖x₀ - x‖ + 1 := by linarith [norm_nonneg (x₀ - x)]
    let t : ℝ := min (1 / 2) (ε / (‖x₀ - x‖ + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hden)
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_div : t ≤ ε / (‖x₀ - x‖ + 1) := min_le_right _ _
    let u : R3 := (1 - t) • x + t • x₀
    refine ⟨u, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self (mul_pos ht_pos hr₀)), ?_⟩
    · intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      let z : R3 := x₀ + t⁻¹ • (w - u)
      have hz_mem : z ∈ C := by
        apply hBall₀
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : z - x₀ = t⁻¹ • (w - u) := by simp [z]
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht_pos]
        exact (inv_mul_lt_iff₀ ht_pos).mpr hw
      have hw_eq : (1 - t) • x + t • z = w := by
        dsimp only [z, u]
        rw [smul_add, smul_inv_smul₀ (ne_of_gt ht_pos)]
        abel
      rw [← hw_eq]
      exact hConv hx hz_mem (by linarith) (le_of_lt ht_pos) (by ring)
    · rw [dist_eq_norm]
      have hdiff : u - x = t • (x₀ - x) := by
        dsimp only [u]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      have h1 : t * (‖x₀ - x‖ + 1) ≤ ε := (le_div_iff₀ hden).mp ht_le_div
      nlinarith [norm_nonneg (x₀ - x)]

  let actIdx : List (Fin domTris.length × Fin cells_F.length) :=
    ((Finset.univ : Finset (Fin domTris.length × Fin cells_F.length)).toList).filter
      (fun ij => @decide (interior (polyCellSet (mkRefCell ij))).Nonempty
        (Classical.propDecidable _))
  let cells' : List PolyCell3 := actIdx.map mkRefCell

  have hActNodup : actIdx.Nodup := (Finset.nodup_toList _).filter _
  have hActMem : ∀ ij : Fin domTris.length × Fin cells_F.length,
      ij ∈ actIdx ↔ (interior (polyCellSet (mkRefCell ij))).Nonempty := by
    intro ij
    simp [actIdx, Finset.mem_toList]

  have hClause3 : ∃ cells : List PolyCell3,
      IsPolyCellPartition (closedCube3 1) cells ∧
      ∀ H ∈ cells,
        (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F' A (polyCellSet H)) ∧
        (∃ t ∈ V.tets, F' '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset t)) := by
    refine ⟨cells', ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨ij, hij, rfl⟩
      exact (hActMem ij).mp hij
    · intro k₁ k₂ hk_ne
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      have hk₁_lt : k₁.val < actIdx.length := by simpa [cells'] using k₁.isLt
      have hk₂_lt : k₂.val < actIdx.length := by simpa [cells'] using k₂.isLt
      have hget₁ : cells'[k₁] = mkRefCell (actIdx[k₁.val]'hk₁_lt) := by simp [cells']
      have hget₂ : cells'[k₂] = mkRefCell (actIdx[k₂.val]'hk₂_lt) := by simp [cells']
      rw [hget₁] at hz₁
      rw [hget₂] at hz₂
      let ij₁ := actIdx[k₁.val]'hk₁_lt
      let ij₂ := actIdx[k₂.val]'hk₂_lt
      have hij_ne : ij₁ ≠ ij₂ := by
        intro hEq
        have hval : k₁.val = k₂.val := (hActNodup.getElem_inj_iff).mp hEq
        exact hk_ne (Fin.ext hval)
      have hSubP₁ : polyCellSet (mkRefCell ij₁) ⊆ polyCellSet (ocTriPrismCell3 1 domTris[ij₁.1]) :=
        fun x hx => ((hRefCellSet ij₁ x).mp hx).1
      have hSubP₂ : polyCellSet (mkRefCell ij₂) ⊆ polyCellSet (ocTriPrismCell3 1 domTris[ij₂.1]) :=
        fun x hx => ((hRefCellSet ij₂ x).mp hx).1
      have hz_tri₁ : (z 0, z 1) ∈ interior (triHull2D domTris[ij₁.1]) :=
        (hPrismSpec domTris[ij₁.1] (hDet domTris[ij₁.1] (List.getElem_mem _))).2.2 z
          (interior_mono hSubP₁ hz₁)
      have hz_tri₂ : (z 0, z 1) ∈ interior (triHull2D domTris[ij₂.1]) :=
        (hPrismSpec domTris[ij₂.1] (hDet domTris[ij₂.1] (List.getElem_mem _))).2.2 z
          (interior_mono hSubP₂ hz₂)
      have hi_eq : ij₁.1 = ij₂.1 := by
        by_contra hne
        exact Set.disjoint_left.mp (hDisj2D ij₁.1 ij₂.1 hne) hz_tri₁ hz_tri₂
      have hj_ne : ij₁.2 ≠ ij₂.2 := fun hjeq => hij_ne (Prod.ext hi_eq hjeq)
      have hPushInt : ∀ ij : Fin domTris.length × Fin cells_F.length,
          z ∈ interior (polyCellSet (mkRefCell ij)) →
          Θ₃ z ∈ interior (polyCellSet cells_F[ij.2]) := by
        intro ij hzij
        obtain ⟨r, hr, hBall_r'⟩ := Metric.isOpen_iff.mp isOpen_interior z hzij
        have hBall_r : Metric.ball z r ⊆ polyCellSet (mkRefCell ij) :=
          hBall_r'.trans interior_subset
        have hz_open : z ∈ openCube3 1 :=
          hIntClosedCube1 (interior_mono
            (Set.Subset.trans (fun x hx => ((hRefCellSet ij x).mp hx).1)
              (hPrismSubCube ij.1)) hzij)
        have hΘz_open : Θ₃ z ∈ openCube3 1 := hMapsOpen_Θ₃ hz_open
        have hΘz_closed : Θ₃ z ∈ closedCube3 1 := hOpenSubClosed1 hΘz_open
        obtain ⟨r_op, hr_op, hBall_op⟩ := Metric.isOpen_iff.mp hOpenCube1 (Θ₃ z) hΘz_open
        obtain ⟨δ₁, hδ₁, hContAt_inv⟩ :=
          Metric.continuousOn_iff.mp hCont_Θ₃inv (Θ₃ z) hΘz_closed r hr
        let δ := min r_op δ₁
        have hδ_pos : 0 < δ := lt_min hr_op hδ₁
        refine interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hδ_pos)
        intro y hy
        have hy_op : y ∈ openCube3 1 :=
          hBall_op (Metric.ball_subset_ball (min_le_left _ _) hy)
        have hy_closed : y ∈ closedCube3 1 := hOpenSubClosed1 hy_op
        have hy_δ₁ : dist y (Θ₃ z) < δ₁ := lt_of_lt_of_le hy (min_le_right _ _)
        have hinv_ball : Θ₃_inv y ∈ Metric.ball z r := by
          rw [Metric.mem_ball, ← hLeft_Θ₃ z (hOpenSubClosed1 hz_open)]
          exact hContAt_inv y hy_closed hy_δ₁
        have hinv_ref := (hRefCellSet ij (Θ₃_inv y)).mp (hBall_r hinv_ball)
        have hy_cell := hinv_ref.2
        rwa [hRight_Θ₃ y hy_closed] at hy_cell
      exact Set.disjoint_left.mp (hPart_F.2.1 ij₁.2 ij₂.2 hj_ne)
        (hPushInt ij₁ hz₁) (hPushInt ij₂ hz₂)
    · apply Set.Subset.antisymm
      · let S_cov : Set R3 := {x : R3 | ∃ H ∈ cells', x ∈ polyCellSet H}
        have hClosed_list : ∀ L : List PolyCell3,
            IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
          intro L
          induction L with
          | nil =>
            have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
              ext x; simp
            rw [hEq]; exact isClosed_empty
          | cons H Hs ih =>
            have hEq : {x : R3 | ∃ H' ∈ H :: Hs, x ∈ polyCellSet H'} =
                polyCellSet H ∪ {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'} := by
              ext x; simp [List.mem_cons, exists_or]
            rw [hEq]; exact (hPolyClosed H).union ih
        have hClosed_Scov : IsClosed S_cov := hClosed_list cells'
        intro x hx
        by_contra hx_not
        obtain ⟨ε, hε, hDisjBall⟩ :=
          Metric.isOpen_iff.mp hClosed_Scov.isOpen_compl x hx_not
        have hx_sq : (x 0, x 1) ∈ closedSquare2 1 := hMaps_xy hx
        rw [hCov2D] at hx_sq
        rcases hx_sq with ⟨T₀, hT₀_mem, hx_tri₀⟩
        rcases List.mem_iff_getElem.mp hT₀_mem with ⟨i_val, hi_lt, rfl⟩
        let i : Fin domTris.length := ⟨i_val, hi_lt⟩
        have hSpec_i := hPrismSpec domTris[i] (hDet domTris[i] (List.getElem_mem _))
        have hx_Pi : x ∈ polyCellSet (ocTriPrismCell3 1 domTris[i]) :=
          (hSpec_i.1 x).mpr ⟨hx_tri₀, hx 2⟩
        obtain ⟨u, hu_int, hu_dist⟩ :=
          hConvDense (hPolyConv _) hSpec_i.2.1 x hx_Pi (ε / 2) (half_pos hε)
        obtain ⟨r_u, hr_u, hBall_u⟩ :=
          Metric.isOpen_iff.mp isOpen_interior u hu_int
        have hu_open : u ∈ openCube3 1 :=
          hIntClosedCube1 (interior_mono (hPrismSubCube i) hu_int)
        have hΘu_open : Θ₃ u ∈ openCube3 1 := hMapsOpen_Θ₃ hu_open
        have hΘu_closed : Θ₃ u ∈ closedCube3 1 := hOpenSubClosed1 hΘu_open
        obtain ⟨r_op, hr_op, hBall_op⟩ :=
          Metric.isOpen_iff.mp hOpenCube1 (Θ₃ u) hΘu_open
        let r₁ : ℝ := min (ε / 2) r_u
        have hr₁_pos : 0 < r₁ := lt_min (half_pos hε) hr_u
        obtain ⟨δ₁, hδ₁, hContAt_inv⟩ :=
          Metric.continuousOn_iff.mp hCont_Θ₃inv (Θ₃ u) hΘu_closed r₁ hr₁_pos
        have hΘu_cov : Θ₃ u ∈ {y : R3 | ∃ H₀ ∈ cells_F, y ∈ polyCellSet H₀} := by
          rwa [← hPart_F.2.2]
        rcases hΘu_cov with ⟨H₀, hH₀_mem, hΘu_H₀⟩
        rcases List.mem_iff_getElem.mp hH₀_mem with ⟨j_val, hj_lt, rfl⟩
        let j : Fin cells_F.length := ⟨j_val, hj_lt⟩
        obtain ⟨v, hv_int, hv_dist⟩ :=
          hConvDense (hPolyConv _) (hPart_F.1 cells_F[j] (List.getElem_mem _))
            (Θ₃ u) hΘu_H₀ (min r_op δ₁) (lt_min hr_op hδ₁)
        have hv_op : v ∈ openCube3 1 :=
          hBall_op (lt_of_lt_of_le hv_dist (min_le_left _ _))
        have hv_closed : v ∈ closedCube3 1 := hOpenSubClosed1 hv_op
        let z : R3 := Θ₃_inv v
        have hz_open : z ∈ openCube3 1 := hMapsOpen_Θ₃inv hv_op
        have hz_closed : z ∈ closedCube3 1 := hOpenSubClosed1 hz_open
        have hz_u_dist : dist z u < r₁ := by
          rw [← hLeft_Θ₃ u (hOpenSubClosed1 hu_open)]
          exact hContAt_inv v hv_closed (lt_of_lt_of_le hv_dist (min_le_right _ _))
        have hz_x_ball : z ∈ Metric.ball x ε := by
          rw [Metric.mem_ball]
          calc dist z x ≤ dist z u + dist u x := dist_triangle z u x
            _ < ε / 2 + ε / 2 :=
                add_lt_add (lt_of_lt_of_le hz_u_dist (min_le_left _ _)) hu_dist
            _ = ε := by ring
        have hz_Pi_int : z ∈ interior (polyCellSet (ocTriPrismCell3 1 domTris[i])) :=
          hBall_u (lt_of_lt_of_le hz_u_dist (min_le_right _ _))
        have hΘz_eq : Θ₃ z = v := hRight_Θ₃ v hv_closed
        obtain ⟨η_P, hη_P, hBall_ηP⟩ :=
          Metric.isOpen_iff.mp isOpen_interior z hz_Pi_int
        obtain ⟨η_v, hη_v, hBall_ηv⟩ :=
          Metric.isOpen_iff.mp isOpen_interior v hv_int
        obtain ⟨η_Θ, hη_Θ, hContAt_Θ⟩ :=
          Metric.continuousOn_iff.mp hCont_Θ₃ z hz_closed η_v hη_v
        let η : ℝ := min η_P η_Θ
        have hη_pos : 0 < η := lt_min hη_P hη_Θ
        have hz_ref_int : z ∈ interior (polyCellSet (mkRefCell (i, j))) := by
          refine interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hη_pos)
          intro w hw
          have hw_Pi : w ∈ polyCellSet (ocTriPrismCell3 1 domTris[i]) :=
            interior_subset (hBall_ηP (Metric.ball_subset_ball (min_le_left _ _) hw))
          have hw_closed : w ∈ closedCube3 1 := hPrismSubCube i hw_Pi
          have hΘw_v : dist (Θ₃ w) v < η_v := by
            rw [← hΘz_eq]
            exact hContAt_Θ w hw_closed (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))
          have hΘw_Hj : Θ₃ w ∈ polyCellSet cells_F[j] :=
            interior_subset (hBall_ηv hΘw_v)
          exact (hRefCellSet (i, j) w).mpr ⟨hw_Pi, hΘw_Hj⟩
        have hij_act : (i, j) ∈ actIdx := (hActMem (i, j)).mpr ⟨z, hz_ref_int⟩
        have hz_Scov : z ∈ S_cov :=
          ⟨mkRefCell (i, j), List.mem_map.mpr ⟨(i, j), hij_act, rfl⟩, interior_subset hz_ref_int⟩
        exact hDisjBall hz_x_ball hz_Scov
      · rintro x ⟨H, hH, hxH⟩
        rcases List.mem_map.mp hH with ⟨ij, _, rfl⟩
        exact hPrismSubCube ij.1 (((hRefCellSet ij x).mp hxH).1)
    · intro H hH
      rcases List.mem_map.mp hH with ⟨ij, _, rfl⟩
      obtain ⟨⟨A_F, hEq_AF⟩, ⟨t_F, ht_F, hSub_tF⟩⟩ :=
        hAff_F cells_F[ij.2] (List.getElem_mem _)
      refine ⟨⟨A_F.comp (M_of ij.1), ?_⟩, ⟨t_F, ht_F, ?_⟩⟩
      · intro x hx
        obtain ⟨hx_P, hx_Q⟩ := (hRefCellSet ij x).mp hx
        change F (Θ₃ x) = A_F (M_of ij.1 x)
        rw [hM_of ij.1 x hx_P]
        exact hEq_AF hx_Q
      · rintro w ⟨x, hx, rfl⟩
        obtain ⟨_, hx_Q⟩ := (hRefCellSet ij x).mp hx
        exact hSub_tF ⟨Θ₃ x, hx_Q, rfl⟩

  
  have hClause6 : ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_bdry)
      (fun t => V.baseMap (F' (mkCubePt (sqPerimParam 1 (8 * t)) 0))) := by
    intro hNull'
    let Y : Set (Fin N_base → ℝ) := O_B ∩ M_bdry
    let S_bdry : Set (ℝ × ℝ) := {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1}
    let γ_bdry : ℝ × ℝ → (Fin N_base → ℝ) := fun p => V.baseMap (F (mkCubePt p 0))
    have hCont_mk0 : Continuous (fun p : ℝ × ℝ => mkCubePt p 0) :=
      hCont_mkpz.comp (continuous_id.prodMk continuous_const)
    have hMaps_mk0 : Set.MapsTo (fun p : ℝ × ℝ => mkCubePt p 0) S_bdry (closedCube3 1) := by
      intro p hp
      have hp_eq : max (|p.1|) (|p.2|) = 1 := hp
      exact hSq_mk0 p ⟨le_trans (le_max_left _ _) (le_of_eq hp_eq),
        le_trans (le_max_right _ _) (le_of_eq hp_eq)⟩
    let baseMapLin : (Fin V.n → ℝ) →ₗ[ℝ] (Fin N_base → ℝ) :=
      { toFun := V.baseMap
        map_add' := fun x y => by
          ext j
          simp only [ZHLoopMan3.baseMap, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r x => by
          ext j
          simp only [ZHLoopMan3.baseMap, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
            RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
    have hCont_base : Continuous V.baseMap := baseMapLin.continuous_of_finiteDimensional
    have hCont_γ : ContinuousOn γ_bdry S_bdry :=
      hCont_base.comp_continuousOn (hF_cont.comp hCont_mk0.continuousOn hMaps_mk0)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hOldBdry_V⟩ := hValid
    have hMaps_γ : Set.MapsTo γ_bdry S_bdry Y := by
      intro p hp
      let z : R3 := mkCubePt p 0
      have hz : z ∈ closedCube3 1 := hMaps_mk0 hp
      have hmax_z : max (|z 0|) (|z 1|) = 1 := hp
      have hRim_z := hF_rim z hz hmax_z
      have hBdry_z : F z ∈ V.bdryCarrier := (hF_bdry z hz).mpr hmax_z
      rcases hBdry_z with ⟨f, hf_bdry, hFz_f⟩
      have hf_old : f ∈ V.oldBdry := by
        by_contra hf_not
        exact hRim_z.1 ⟨f, hf_bdry, hf_not, hFz_f⟩
      exact ⟨hRim_z.2, (hOldBdry_V f hf_old).2 (Set.mem_image_of_mem _ hFz_f)⟩

    let sqWave : ℝ → ℝ × ℝ := fun u =>
      (max (-1) (min 1 (max (3 - u) (-7 + u))),
       max (-1) (min 1 (min (-1 + u) (5 - u))))
    have hWave_cont : Continuous sqWave := by
      refine Continuous.prodMk ?_ ?_
      · exact continuous_const.max (continuous_const.min
          ((continuous_const.sub continuous_id).max (continuous_const.add continuous_id)))
      · exact continuous_const.max (continuous_const.min
          ((continuous_const.add continuous_id).min (continuous_const.sub continuous_id)))
    have hWave0 : sqWave 0 = (1, -1) := by dsimp only [sqWave]; norm_num
    have hWave8 : sqWave 8 = (1, -1) := by dsimp only [sqWave]; norm_num
    have hSq_rem : ∀ x : ℝ,
        sqPerimParam 1 x = sqWave (x - 8 * (Int.floor (x / 8) : ℝ)) ∧
        max (|(sqPerimParam 1 x).1|) (|(sqPerimParam 1 x).2|) = 1 := by
      intro x
      have hfl_lo : (Int.floor (x / 8) : ℝ) ≤ x / 8 := Int.floor_le (x / 8)
      have hfl_hi : x / 8 < (Int.floor (x / 8) : ℝ) + 1 := Int.lt_floor_add_one (x / 8)
      set u : ℝ := x - 8 * (Int.floor (x / 8) : ℝ)
      have hu0 : 0 ≤ u := by linarith
      have hu8 : u < 8 := by linarith
      have hr1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      have hexp : sqPerimParam 1 x =
          if u < 2 then (1, -1 + u)
          else if u < 4 then (3 - u, 1)
          else if u < 6 then (-1, 5 - u)
          else (-7 + u, -1) := by
        unfold sqPerimParam
        simp only [hr1, ↓reduceIte, mul_one]
        rfl
      rw [hexp]
      split_ifs with h2 h4 h6
      · refine ⟨?_, ?_⟩
        · dsimp only [sqWave]
          rw [max_eq_left (by linarith : -7 + u ≤ 3 - u),
              min_eq_left (by linarith : (1 : ℝ) ≤ 3 - u),
              max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
              min_eq_left (by linarith : -1 + u ≤ 5 - u),
              min_eq_right (by linarith : -1 + u ≤ 1),
              max_eq_right (by linarith : -1 ≤ -1 + u)]
        · dsimp only
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1),
              max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
      · refine ⟨?_, ?_⟩
        · dsimp only [sqWave]
          have hm2 : (1 : ℝ) ≤ min (-1 + u) (5 - u) := le_min (by linarith) (by linarith)
          rw [max_eq_left (by linarith : -7 + u ≤ 3 - u),
              min_eq_right (by linarith : 3 - u ≤ 1),
              max_eq_right (by linarith : -1 ≤ 3 - u),
              min_eq_left hm2,
              max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        · dsimp only
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1),
              max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
      · refine ⟨?_, ?_⟩
        · dsimp only [sqWave]
          have hm1 : max (3 - u) (-7 + u) ≤ -1 := max_le (by linarith) (by linarith)
          have hm1' : min 1 (max (3 - u) (-7 + u)) ≤ -1 := le_trans (min_le_right _ _) hm1
          rw [max_eq_left hm1',
              min_eq_right (by linarith : 5 - u ≤ -1 + u),
              min_eq_right (by linarith : 5 - u ≤ 1),
              max_eq_right (by linarith : -1 ≤ 5 - u)]
        · dsimp only
          have habs1 : |(-1 : ℝ)| = 1 := by norm_num
          rw [habs1, max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
      · refine ⟨?_, ?_⟩
        · dsimp only [sqWave]
          rw [max_eq_right (by linarith : 3 - u ≤ -7 + u),
              min_eq_right (by linarith : -7 + u ≤ 1),
              max_eq_right (by linarith : -1 ≤ -7 + u),
              min_eq_right (by linarith : 5 - u ≤ -1 + u),
              min_eq_right (by linarith : 5 - u ≤ 1),
              max_eq_left (by linarith : 5 - u ≤ -1)]
        · dsimp only
          have habs1 : |(-1 : ℝ)| = 1 := by norm_num
          rw [habs1, max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
    have hSq_Icc : ∀ (k : ℤ) (x : ℝ),
        x ∈ Set.Icc (8 * (k : ℝ)) (8 * ((k : ℝ) + 1)) →
        sqPerimParam 1 x = sqWave (x - 8 * (k : ℝ)) := by
      intro k x hx
      rcases lt_or_eq_of_le hx.2 with hlt | rfl
      · have hfl : Int.floor (x / 8) = k :=
          Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith⟩
        rw [(hSq_rem x).1, hfl]
      · have hdiv : (8 * ((k : ℝ) + 1)) / 8 = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
        have hfl : Int.floor ((8 * ((k : ℝ) + 1)) / 8) = k + 1 := by
          rw [hdiv, Int.floor_intCast]
        rw [(hSq_rem _).1, hfl]
        have hsub0 : 8 * ((k : ℝ) + 1) - 8 * ((k + 1 : ℤ) : ℝ) = 0 := by push_cast; ring
        have hsub8 : 8 * ((k : ℝ) + 1) - 8 * (k : ℝ) = 8 := by ring
        rw [hsub0, hsub8, hWave0, hWave8]
    have hSqCont : Continuous (fun x : ℝ => sqPerimParam 1 x) := by
      rw [continuous_iff_continuousAt]
      intro x₀
      let k : ℤ := Int.floor (x₀ / 8)
      have hCont1 : ContinuousOn (fun x : ℝ => sqPerimParam 1 x)
          (Set.Icc (8 * ((k - 1 : ℤ) : ℝ)) (8 * (k : ℝ))) := by
        have hf1 : Continuous (fun x : ℝ => sqWave (x - 8 * ((k - 1 : ℤ) : ℝ))) :=
          hWave_cont.comp (continuous_id.sub continuous_const)
        refine hf1.continuousOn.congr (fun x hx => hSq_Icc (k - 1) x ⟨hx.1, ?_⟩)
        have h1 : 8 * (k : ℝ) = 8 * (((k - 1 : ℤ) : ℝ) + 1) := by push_cast; ring
        linarith [hx.2]
      have hCont2 : ContinuousOn (fun x : ℝ => sqPerimParam 1 x)
          (Set.Icc (8 * (k : ℝ)) (8 * ((k + 1 : ℤ) : ℝ))) := by
        have hf2 : Continuous (fun x : ℝ => sqWave (x - 8 * (k : ℝ))) :=
          hWave_cont.comp (continuous_id.sub continuous_const)
        refine hf2.continuousOn.congr (fun x hx => hSq_Icc k x ⟨hx.1, ?_⟩)
        have h1 : 8 * ((k + 1 : ℤ) : ℝ) = 8 * ((k : ℝ) + 1) := by push_cast; ring
        linarith [hx.2]
      have hUnion : Set.Icc (8 * ((k - 1 : ℤ) : ℝ)) (8 * (k : ℝ)) ∪
          Set.Icc (8 * (k : ℝ)) (8 * ((k + 1 : ℤ) : ℝ)) =
          Set.Icc (8 * ((k - 1 : ℤ) : ℝ)) (8 * ((k + 1 : ℤ) : ℝ)) := by
        ext x
        simp only [Set.mem_union, Set.mem_Icc]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · refine ⟨h1, ?_⟩; push_cast at h2 ⊢; linarith
          · refine ⟨?_, h2⟩; push_cast at h1 ⊢; linarith
        · rintro ⟨h1, h2⟩
          rcases le_total x (8 * (k : ℝ)) with hle | hge
          · exact Or.inl ⟨h1, hle⟩
          · exact Or.inr ⟨hge, h2⟩
      have hContU : ContinuousOn (fun x : ℝ => sqPerimParam 1 x)
          (Set.Icc (8 * ((k - 1 : ℤ) : ℝ)) (8 * ((k + 1 : ℤ) : ℝ))) := by
        rw [← hUnion]
        exact hCont1.union_of_isClosed hCont2 isClosed_Icc isClosed_Icc
      refine hContU.continuousAt (Icc_mem_nhds ?_ ?_)
      · have hlo : (k : ℝ) ≤ x₀ / 8 := Int.floor_le (x₀ / 8)
        push_cast; linarith
      · have hhi : x₀ / 8 < (k : ℝ) + 1 := Int.lt_floor_add_one (x₀ / 8)
        push_cast; linarith
    have hSqMem : ∀ x : ℝ, sqPerimParam 1 x ∈ S_bdry := fun x => (hSq_rem x).2
    have hSqPer : ∀ x : ℝ, sqPerimParam 1 (x + 8) = sqPerimParam 1 x := by
      intro x
      have hdiv : (x + 8) / 8 = x / 8 + 1 := by ring
      have hfl : Int.floor ((x + 8) / 8) = Int.floor (x / 8) + 1 := by
        rw [hdiv, Int.floor_add_one]
      rw [(hSq_rem (x + 8)).1, (hSq_rem x).1, hfl]
      congr 1; push_cast; ring

    let I : Set ℝ := Set.Icc (0 : ℝ) 1
    let Sq : Set (ℝ × ℝ) := I ×ˢ I
    let φ : ℝ → (Fin N_base → ℝ) := fun x => γ_bdry (sqPerimParam 1 x)
    have hφ_cont : Continuous φ := hCont_γ.comp_continuous hSqCont hSqMem
    have hφ_mem : ∀ x : ℝ, φ x ∈ Y := fun x => hMaps_γ (hSqMem x)
    have hφ_per : ∀ x : ℝ, φ (x + 8) = φ x := fun x => congrArg γ_bdry (hSqPer x)

    obtain ⟨H₁, p₀, hp₀, hCont₁, hMaps₁, hPer₁, hEnd₁⟩ := hNull'
    let H₀ : ℝ × ℝ → (Fin N_base → ℝ) := fun p => φ (8 * ((1 - p.1) * p.2 + p.1 * θ p.2))
    have hCont₀ : ContinuousOn H₀ Sq := by
      have hθ_snd : ContinuousOn (fun p : ℝ × ℝ => θ p.2) Sq :=
        hCont_θ.comp continuous_snd.continuousOn (fun _ hp => hp.2)
      have hArg : ContinuousOn (fun p : ℝ × ℝ => 8 * ((1 - p.1) * p.2 + p.1 * θ p.2)) Sq :=
        continuous_const.continuousOn.mul
          (((continuous_const.sub continuous_fst).mul continuous_snd).continuousOn.add
            (continuous_fst.continuousOn.mul hθ_snd))
      exact hφ_cont.comp_continuousOn hArg
    have hSeam : ∀ t ∈ I, H₀ (1, t) = H₁ (0, t) := by
      intro t ht
      have h1 : H₀ (1, t) = φ (8 * θ t) := by
        dsimp only [H₀]; congr 1; ring
      have h2 : φ (8 * θ t) = V.baseMap (F' (mkCubePt (sqPerimParam 1 (8 * t)) 0)) := by
        dsimp only [φ, γ_bdry, F']
        rw [← hEq_θ t ht, hMkXY, hMkZ]
      exact (h1.trans h2).trans ((hEnd₁ t ht).1.symm)

    let H_tot : ℝ × ℝ → (Fin N_base → ℝ) := fun p =>
      if p.1 ≤ 1 / 2 then H₀ (2 * p.1, p.2) else H₁ (2 * p.1 - 1, p.2)
    have hCont_tot : ContinuousOn H_tot Sq := by
      let Sq₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ I
      let Sq₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ I
      have hSqUnion : Sq = Sq₁ ∪ Sq₂ := by
        ext ⟨s, t⟩
        simp only [Sq, Sq₁, Sq₂, I, Set.mem_prod, Set.mem_Icc, Set.mem_union]
        constructor
        · rintro ⟨⟨hs0, hs1⟩, ht⟩
          rcases le_total s (1 / 2) with hle | hge
          · exact Or.inl ⟨⟨hs0, hle⟩, ht⟩
          · exact Or.inr ⟨⟨hge, hs1⟩, ht⟩
        · rintro (⟨⟨hs0, hs1⟩, ht⟩ | ⟨⟨hs0, hs1⟩, ht⟩)
          · exact ⟨⟨hs0, by linarith⟩, ht⟩
          · exact ⟨⟨by linarith, hs1⟩, ht⟩
      have hC1 : ContinuousOn H_tot Sq₁ := by
        have hComp : ContinuousOn (fun p : ℝ × ℝ => H₀ (2 * p.1, p.2)) Sq₁ :=
          hCont₀.comp (((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn)
            (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)
        exact hComp.congr (fun p hp => if_pos hp.1.2)
      have hC2 : ContinuousOn H_tot Sq₂ := by
        have hComp : ContinuousOn (fun p : ℝ × ℝ => H₁ (2 * p.1 - 1, p.2)) Sq₂ :=
          hCont₁.comp
            ((((continuous_const.mul continuous_fst).sub continuous_const).prodMk
              continuous_snd).continuousOn)
            (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)
        refine hComp.congr (fun p hp => ?_)
        dsimp only [H_tot]
        split_ifs with hle
        · have hs : p.1 = 1 / 2 := le_antisymm hle hp.1.1
          rw [hs]; norm_num
          exact hSeam p.2 hp.2
        · rfl
      rw [hSqUnion]
      exact hC1.union_of_isClosed hC2
        (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)

    refine hF_ess ⟨H_tot, p₀, hp₀, hCont_tot, ?_, ?_, ?_⟩
    · intro s hs t ht
      dsimp only [H_tot]
      split_ifs with hle
      · exact hφ_mem _
      · exact hMaps₁ (2 * s - 1) ⟨by linarith [hle], by linarith [hs.2]⟩ t ht
    · intro s hs
      dsimp only [H_tot]
      split_ifs with hle
      · dsimp only [H₀]
        rw [hPer_θ,
            show 8 * ((1 - 2 * s) * 1 + 2 * s * (θ 0 + 1)) =
              8 * ((1 - 2 * s) * 0 + 2 * s * θ 0) + 8 by ring,
            hφ_per]
      · exact hPer₁ (2 * s - 1) ⟨by linarith [hle], by linarith [hs.2]⟩
    · intro t ht
      refine ⟨?_, ?_⟩
      · dsimp only [H_tot, H₀, φ, γ_bdry]
        rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        congr 3; ring
      · dsimp only [H_tot]
        rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
        norm_num
        exact (hEnd₁ t ht).2

  
  have hClause7 : ∃ r_loc' : ℝ, 0 < r_loc' ∧
      (∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1, ‖x₁ - x₂‖ < r_loc' → F' x₁ = F' x₂ → x₁ = x₂) ∧
      (∀ p ∈ diskSingSet F', ∀ q ∈ closedSquare2 1, q ≠ p →
        F' (mkCubePt p 0) = F' (mkCubePt q 0) →
        2 * r_loc' ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ ∧
        ∀ r₁ : ℝ, 0 < r₁ →
          ∃ δ' : ℝ, 0 < δ' ∧ ∀ q' ∈ closedSquare2 1, ∀ s : ℝ,
            |s| ≤ 1 → ‖mkCubePt q' s - mkCubePt q 0‖ < δ' →
            ∃ x₁ ∈ closedCube3 1, ‖x₁ - mkCubePt p 0‖ < r₁ ∧ F' (mkCubePt q' s) = F' x₁) := by
    obtain ⟨R_uc, hR_uc_pos, hUC⟩ :=
      Metric.uniformContinuousOn_iff.mp
        (hCompactCube1.uniformContinuousOn_of_continuous hCont_Θ₃) r_loc hr_loc
    have hInj_Ruc : ∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1,
        ‖x₁ - x₂‖ < R_uc → F' x₁ = F' x₂ → x₁ = x₂ := by
      intro x₁ hx₁ x₂ hx₂ hdist hEq
      have hdist_Θ : ‖Θ₃ x₁ - Θ₃ x₂‖ < r_loc := by
        rw [← dist_eq_norm]
        exact hUC x₁ hx₁ x₂ hx₂ (by rwa [dist_eq_norm])
      have hΘ_eq : Θ₃ x₁ = Θ₃ x₂ :=
        hF_locInj (Θ₃ x₁) (hMaps_Θ₃ hx₁) (Θ₃ x₂) (hMaps_Θ₃ hx₂) hdist_Θ hEq
      calc x₁ = Θ₃_inv (Θ₃ x₁) := (hLeft_Θ₃ x₁ hx₁).symm
        _ = Θ₃_inv (Θ₃ x₂) := by rw [hΘ_eq]
        _ = x₂ := hLeft_Θ₃ x₂ hx₂
    refine ⟨R_uc / 2, half_pos hR_uc_pos,
      fun x₁ hx₁ x₂ hx₂ hlt hEq => hInj_Ruc x₁ hx₁ x₂ hx₂ (by linarith) hEq, ?_⟩
    intro p hp_sing q hq_sq hq_ne hEq_pq
    have hp_sq : p ∈ closedSquare2 1 := hp_sing.1
    refine ⟨?_, ?_⟩
    · by_contra hlt_sep
      have hlt' : ‖mkCubePt p 0 - mkCubePt q 0‖ < R_uc := by linarith
      have hmk_eq : mkCubePt p 0 = mkCubePt q 0 :=
        hInj_Ruc (mkCubePt p 0) (hSq_mk0 p hp_sq) (mkCubePt q 0) (hSq_mk0 q hq_sq) hlt' hEq_pq
      have hpq : p = q := by
        rw [← hMkXY p 0, ← hMkXY q 0, hmk_eq]
      exact hq_ne hpq.symm
    · intro r₁ hr₁
      have hΘp_sq : Θ p ∈ closedSquare2 1 := hΘ_maps hp_sq
      have hΘq_sq : Θ q ∈ closedSquare2 1 := hΘ_maps hq_sq
      have hΘq_ne : Θ q ≠ Θ p := by
        intro hEqΘ
        have hpq : q = p := by
          calc q = Θ_inv (Θ q) := (hΘ_left q hq_sq).symm
            _ = Θ_inv (Θ p) := by rw [hEqΘ]
            _ = p := hΘ_left p hp_sq
        exact hq_ne hpq
      have hEq_Θpq : F (mkCubePt (Θ p) 0) = F (mkCubePt (Θ q) 0) := by
        simpa only [F', hMkXY, hMkZ] using hEq_pq
      have hΘp_sing : Θ p ∈ diskSingSet F := ⟨hΘp_sq, Θ q, hΘq_sq, hΘq_ne, hEq_Θpq⟩
      obtain ⟨r₁_orig, hr₁_orig, hContAt_p⟩ :=
        Metric.continuousOn_iff.mp hCont_Θ₃inv (mkCubePt (Θ p) 0) (hSq_mk0 (Θ p) hΘp_sq) r₁ hr₁
      obtain ⟨δ, hδ_pos, hCross_δ⟩ :=
        (hF_cross (Θ p) hΘp_sing (Θ q) hΘq_sq hΘq_ne hEq_Θpq).2 r₁_orig hr₁_orig
      obtain ⟨δ', hδ'_pos, hContAt_q⟩ :=
        Metric.continuousOn_iff.mp hCont_Θ₃ (mkCubePt q 0) (hSq_mk0 q hq_sq) δ hδ_pos
      refine ⟨δ', hδ'_pos, ?_⟩
      intro q' hq'_sq s hs hdist_q'
      have hq's_cube : mkCubePt q' s ∈ closedCube3 1 := hSq_mks q' hq'_sq s hs
      have hdist_Θq' : ‖mkCubePt (Θ q') s - mkCubePt (Θ q) 0‖ < δ := by
        rw [← hΘ₃_mk q' s, ← hΘ₃_mk q 0, ← dist_eq_norm]
        exact hContAt_q (mkCubePt q' s) hq's_cube (by rwa [dist_eq_norm])
      obtain ⟨y₁, hy₁_cube, hy₁_dist, hy₁_eq⟩ :=
        hCross_δ (Θ q') (hΘ_maps hq'_sq) s hs hdist_Θq'
      let x₁ : R3 := Θ₃_inv y₁
      have hx₁_cube : x₁ ∈ closedCube3 1 := hMaps_Θ₃inv hy₁_cube
      have hx₁_dist : ‖x₁ - mkCubePt p 0‖ < r₁ := by
        have hinv_p : Θ₃_inv (mkCubePt (Θ p) 0) = mkCubePt p 0 := by
          rw [hΘ₃inv_mk, hΘ_left p hp_sq]
        rw [← hinv_p, ← dist_eq_norm]
        exact hContAt_p y₁ hy₁_cube (by rwa [dist_eq_norm])
      have hx₁_eq : F' (mkCubePt q' s) = F' x₁ := by
        change F (Θ₃ (mkCubePt q' s)) = F (Θ₃ (Θ₃_inv y₁))
        rw [hΘ₃_mk q' s, hRight_Θ₃ y₁ hy₁_cube]
        exact hy₁_eq
      exact ⟨x₁, hx₁_cube, hx₁_dist, hx₁_eq⟩

  
  refine ⟨hF_cont.comp hCont_Θ₃ hMaps_Θ₃,
    hF_maps.comp hMaps_Θ₃,
    hClause3, ?_, ?_, hClause6, hClause7, ?_, ?_⟩
  · intro x hx
    exact (hF_bdry (Θ₃ x) (hMaps_Θ₃ hx)).trans (hRim_Θ₃ x hx)
  · intro x hx hmax
    exact hF_rim (Θ₃ x) (hMaps_Θ₃ hx) ((hRim_Θ₃ x hx).mpr hmax)
  · intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h13
    have h12' : F (mkCubePt (Θ p₁) 0) = F (mkCubePt (Θ p₂) 0) := by
      simpa only [F', hMkXY, hMkZ] using h12
    have h13' : F (mkCubePt (Θ p₁) 0) = F (mkCubePt (Θ p₃) 0) := by
      simpa only [F', hMkXY, hMkZ] using h13
    rcases hF_triple (Θ p₁) (hΘ_maps hp₁) (Θ p₂) (hΘ_maps hp₂) (Θ p₃) (hΘ_maps hp₃) h12' h13'
      with hEq | hEq | hEq
    · left; rw [← hΘ_left p₁ hp₁, ← hΘ_left p₂ hp₂, hEq]
    · right; left; rw [← hΘ_left p₁ hp₁, ← hΘ_left p₃ hp₃, hEq]
    · right; right; rw [← hΘ_left p₂ hp₂, ← hΘ_left p₃ hp₃, hEq]
  · let arcCurves' : List (Set (ℝ × ℝ)) :=
      arcPairs'.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2])
    let arcCurves : List (Set (ℝ × ℝ)) :=
      arcPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2])
    have hPullPartner : ∀ {S₁ S₂ T₁ T₂ : Set (ℝ × ℝ)},
        Θ '' S₁ = T₁ → Θ '' S₂ = T₂ →
        (∀ u ∈ T₁, ∃ v ∈ T₂, F (mkCubePt u 0) = F (mkCubePt v 0)) →
        ∀ p ∈ S₁, ∃ q ∈ S₂, F' (mkCubePt p 0) = F' (mkCubePt q 0) := by
      intro S₁ S₂ T₁ T₂ h1 h2 hUV p hp
      have hΘp : Θ p ∈ T₁ := h1 ▸ Set.mem_image_of_mem Θ hp
      obtain ⟨v, hv, hEq⟩ := hUV (Θ p) hΘp
      rw [← h2] at hv
      rcases hv with ⟨q, hq, rfl⟩
      refine ⟨q, hq, ?_⟩
      simpa only [F', hMkXY, hMkZ] using hEq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro P ⟨⟩
    · intro P' hP'
      obtain ⟨hProp1, hProp2⟩ := hProper' P' hP'
      obtain ⟨P₀, hP₀, hOr⟩ := hMapPairs' P' hP'
      obtain ⟨_, _, hP₀_12, hP₀_21⟩ := hF_curves.2.1 P₀ hP₀
      have hP₀_21' : ∀ u ∈ polyArcSet2D P₀.2, ∃ v ∈ polyArcSet2D P₀.1,
          F (mkCubePt u 0) = F (mkCubePt v 0) :=
        fun u hu => let ⟨v, hv, heq⟩ := hP₀_21 u hu; ⟨v, hv, heq.symm⟩
      rcases hOr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨hProp1, hProp2, hPullPartner h1 h2 hP₀_12, fun q hq => ?_⟩
        obtain ⟨p, hp, heq⟩ := hPullPartner h2 h1 hP₀_21' q hq
        exact ⟨p, hp, heq.symm⟩
      · refine ⟨hProp1, hProp2, hPullPartner h1 h2 hP₀_21', fun q hq => ?_⟩
        obtain ⟨p, hp, heq⟩ := hPullPartner h2 h1 hP₀_12 q hq
        exact ⟨p, hp, heq.symm⟩
    · simpa only [List.flatMap_nil, List.nil_append] using hDisj'
    · simp only [List.flatMap_nil, List.nil_append]
      have hSubSq' : ∀ S ∈ arcCurves', S ⊆ closedSquare2 1 := by
        intro S hS
        rcases List.mem_flatMap.mp hS with ⟨P', hP', hSP⟩
        obtain ⟨h1, h2⟩ := hProper' P' hP'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
        rcases hSP with rfl | rfl
        · exact h1.2.2.2.2.1
        · exact h2.2.2.2.2.1
      have hSingF_eq : diskSingSet F = ⋃ S ∈ arcCurves', Θ '' S := by
        have h0 := hF_curves.2.2.2
        simp only [List.flatMap_nil, List.nil_append] at h0
        exact h0.trans hUnion'.symm
      ext p
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hp_sq, q, hq_sq, hqp, hEq⟩
        have hΘq_ne : Θ q ≠ Θ p := by
          intro hEqΘ
          apply hqp
          rw [← hΘ_left q hq_sq, ← hΘ_left p hp_sq, hEqΘ]
        have hΘp_sing : Θ p ∈ diskSingSet F := by
          refine ⟨hΘ_maps hp_sq, Θ q, hΘ_maps hq_sq, hΘq_ne, ?_⟩
          simpa only [F', hMkXY, hMkZ] using hEq
        rw [hSingF_eq] at hΘp_sing
        simp only [Set.mem_iUnion, exists_prop] at hΘp_sing
        rcases hΘp_sing with ⟨S, hS, p', hp'S, hΘeq⟩
        have hp'_sq : p' ∈ closedSquare2 1 := hSubSq' S hS hp'S
        have hp_eq : p = p' := by
          rw [← hΘ_left p hp_sq, ← hΘ_left p' hp'_sq, hΘeq]
        exact ⟨S, hS, hp_eq ▸ hp'S⟩
      · rintro ⟨S, hS, hpS⟩
        have hp_sq : p ∈ closedSquare2 1 := hSubSq' S hS hpS
        have hΘp_sing : Θ p ∈ diskSingSet F := by
          rw [hSingF_eq]
          exact Set.mem_biUnion hS (Set.mem_image_of_mem Θ hpS)
        rcases hΘp_sing with ⟨_, q₀, hq₀_sq, hq₀_ne, hEq₀⟩
        let q : ℝ × ℝ := Θ_inv q₀
        have hq_sq : q ∈ closedSquare2 1 := hΘinv_maps hq₀_sq
        have hΘq : Θ q = q₀ := hΘ_right q₀ hq₀_sq
        have hqp : q ≠ p := by
          intro hEq_qp
          exact hq₀_ne (hΘq.symm.trans (congrArg Θ hEq_qp))
        refine ⟨hp_sq, q, hq_sq, hqp, ?_⟩
        change F (mkCubePt (Θ p) 0) = F (mkCubePt (Θ q) 0)
        rw [hΘq]
        exact hEq₀

