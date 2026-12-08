import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part15

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem triangle_schoenflies_square4 (hToolkit : PASq4LatticeToolkit)
    (A B C : ℝ × ℝ)
    (hA : |A.1| < 4 ∧ |A.2| < 4)
    (hB : |B.1| < 4 ∧ |B.2| < 4)
    (hC : |C.1| < 4 ∧ |C.2| < 4)
    (hDet : 0 < det2D (B - A) (C - A)) :
    ∃ Φ₃ Φ₃_inv : ℝ × ℝ → ℝ × ℝ,
      IsPAHomeoSq4 Φ₃ Φ₃_inv ∧
      Φ₃ '' polyEdgeSet2D [A, B, C] = {p : ℝ × ℝ | p ∈ closedSquare2 4 ∧ max (|p.1|) (|p.2|) = 2} :=
by
  obtain ⟨hTK_aff, hTK_smul, hTK_lat, hTK_mk, hComp⟩ := hToolkit
  have hPA_fst : IsPAScalarSq4 (fun p => p.1) := by
    have hEq : (fun p : ℝ × ℝ => p.1) = (fun p : ℝ × ℝ => 1 * p.1 + 0 * p.2 + 0) := by
      funext p; ring
    rw [hEq]; exact hTK_aff 1 0 0
  have hPA_snd : IsPAScalarSq4 (fun p => p.2) := by
    have hEq : (fun p : ℝ × ℝ => p.2) = (fun p : ℝ × ℝ => 0 * p.1 + 1 * p.2 + 0) := by
      funext p; ring
    rw [hEq]; exact hTK_aff 0 1 0
  have hPA_const : ∀ c : ℝ, IsPAScalarSq4 (fun _ => c) := by
    intro c
    have hEq : (fun _ : ℝ × ℝ => c) = (fun p : ℝ × ℝ => 0 * p.1 + 0 * p.2 + c) := by
      funext p; ring
    rw [hEq]; exact hTK_aff 0 0 c
  have hPA_add : ∀ {f g : ℝ × ℝ → ℝ}, IsPAScalarSq4 f → IsPAScalarSq4 g →
      IsPAScalarSq4 (fun p => f p + g p) := fun hf hg => (hTK_lat _ _ hf hg).1
  have hPA_sub : ∀ {f g : ℝ × ℝ → ℝ}, IsPAScalarSq4 f → IsPAScalarSq4 g →
      IsPAScalarSq4 (fun p => f p - g p) := fun hf hg => (hTK_lat _ _ hf hg).2.1
  have hPA_max : ∀ {f g : ℝ × ℝ → ℝ}, IsPAScalarSq4 f → IsPAScalarSq4 g →
      IsPAScalarSq4 (fun p => max (f p) (g p)) := fun hf hg => (hTK_lat _ _ hf hg).2.2.1
  have hPA_min : ∀ {f g : ℝ × ℝ → ℝ}, IsPAScalarSq4 f → IsPAScalarSq4 g →
      IsPAScalarSq4 (fun p => min (f p) (g p)) := fun hf hg => (hTK_lat _ _ hf hg).2.2.2
  have hPA_neg : ∀ {f : ℝ × ℝ → ℝ}, IsPAScalarSq4 f → IsPAScalarSq4 (fun p => -f p) := by
    intro f hf
    have hEq : (fun p : ℝ × ℝ => -f p) = (fun p : ℝ × ℝ => (-1) * f p) := by funext p; ring
    rw [hEq]; exact hTK_smul (-1) f hf
  have hPA_abs : ∀ {f : ℝ × ℝ → ℝ}, IsPAScalarSq4 f → IsPAScalarSq4 (fun p => |f p|) := by
    intro f hf
    have hEq : (fun p : ℝ × ℝ => |f p|) = (fun p : ℝ × ℝ => max (f p) (-f p)) := by
      funext p
      rcases le_total 0 (f p) with h0 | h0
      · rw [abs_of_nonneg h0, max_eq_left (by linarith)]
      · rw [abs_of_nonpos h0, max_eq_right (by linarith)]
    rw [hEq]; exact hPA_max hf (hPA_neg hf)

  have hMaxAbsEq : ∀ (x y R : ℝ), |x| ≤ R → |y| ≤ R → max (|x|) (|y|) = R →
      (x = R ∨ x = -R) ∨ (y = R ∨ y = -R) := by
    intro x y R hx hy hmax
    have hor : |x| = R ∨ |y| = R := by
      rcases le_total (|x|) (|y|) with hxy | hyx
      · right; rw [max_eq_right hxy] at hmax; exact hmax
      · left; rw [max_eq_left hyx] at hmax; exact hmax
    rcases hor with hxR | hyR
    · left
      rcases le_total 0 x with hx0 | hx0
      · left; linarith [abs_of_nonneg hx0]
      · right; linarith [abs_of_nonpos hx0]
    · right
      rcases le_total 0 y with hy0 | hy0
      · left; linarith [abs_of_nonneg hy0]
      · right; linarith [abs_of_nonpos hy0]

  
  have hEdge3 : ∀ X Y Z : ℝ × ℝ,
      polyEdgeSet2D [X, Y, Z] = segment ℝ X Y ∪ segment ℝ Y Z ∪ segment ℝ Z X := by
    intro X Y Z
    ext p
    simp only [polyEdgeSet2D, Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨⟨k, hk⟩, hp⟩
      have hk3 : k < 3 := by simpa using hk
      rcases k with _ | _ | _ | k
      · exact Or.inl (Or.inl (by simpa using hp))
      · exact Or.inl (Or.inr (by simpa using hp))
      · exact Or.inr (by simpa using hp)
      · omega
    · rintro ((hp | hp) | hp)
      · exact ⟨⟨0, by simp⟩, by simpa using hp⟩
      · exact ⟨⟨1, by simp⟩, by simpa using hp⟩
      · exact ⟨⟨2, by simp⟩, by simpa using hp⟩

  have hBoxAffSeg : ∀ (rx ry m00 m01 m10 m11 b0 b1 : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (X Y : ℝ × ℝ),
      (|X.1| ≤ rx ∧ |X.2| ≤ ry) →
      (|Y.1| ≤ rx ∧ |Y.2| ≤ ry) →
      (∀ p : ℝ × ℝ, |p.1| ≤ rx ∧ |p.2| ≤ ry →
        Φ p = (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)) →
      Φ '' segment ℝ X Y = segment ℝ (Φ X) (Φ Y) := by
    intro rx ry m00 m01 m10 m11 b0 b1 Φ X Y hX hY hAff
    have hComb : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        |(a • X + b • Y).1| ≤ rx ∧ |(a • X + b • Y).2| ≤ ry ∧
        Φ (a • X + b • Y) = a • Φ X + b • Φ Y := by
      intro a b ha hb hab
      have h1 : |a * X.1 + b * Y.1| ≤ rx := by
        calc |a * X.1 + b * Y.1|
            ≤ |a * X.1| + |b * Y.1| := abs_add_le _ _
          _ = a * |X.1| + b * |Y.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * rx + b * rx := add_le_add (mul_le_mul_of_nonneg_left hX.1 ha)
              (mul_le_mul_of_nonneg_left hY.1 hb)
          _ = (a + b) * rx := by ring
          _ = rx := by rw [hab, one_mul]
      have h2 : |a * X.2 + b * Y.2| ≤ ry := by
        calc |a * X.2 + b * Y.2|
            ≤ |a * X.2| + |b * Y.2| := abs_add_le _ _
          _ = a * |X.2| + b * |Y.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * ry + b * ry := add_le_add (mul_le_mul_of_nonneg_left hX.2 ha)
              (mul_le_mul_of_nonneg_left hY.2 hb)
          _ = (a + b) * ry := by ring
          _ = ry := by rw [hab, one_mul]
      have hq1 : |(a • X + b • Y).1| ≤ rx := by simpa [Prod.smul_fst, smul_eq_mul] using h1
      have hq2 : |(a • X + b • Y).2| ≤ ry := by simpa [Prod.smul_snd, smul_eq_mul] using h2
      refine ⟨hq1, hq2, ?_⟩
      rw [hAff _ ⟨hq1, hq2⟩, hAff X hX, hAff Y hY]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      · calc m00 * (a * X.1 + b * Y.1) + m01 * (a * X.2 + b * Y.2) + b0
            = m00 * (a * X.1 + b * Y.1) + m01 * (a * X.2 + b * Y.2) + (a + b) * b0 := by
                rw [hab, one_mul]
          _ = a * (m00 * X.1 + m01 * X.2 + b0) + b * (m00 * Y.1 + m01 * Y.2 + b0) := by ring
      · calc m10 * (a * X.1 + b * Y.1) + m11 * (a * X.2 + b * Y.2) + b1
            = m10 * (a * X.1 + b * Y.1) + m11 * (a * X.2 + b * Y.2) + (a + b) * b1 := by
                rw [hab, one_mul]
          _ = a * (m10 * X.1 + m11 * X.2 + b1) + b * (m10 * Y.1 + m11 * Y.2 + b1) := by ring
    ext w
    constructor
    · rintro ⟨p, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
      exact ⟨a, b, ha, hb, hab, (hComb a b ha hb hab).2.2.symm⟩
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨a • X + b • Y, ⟨a, b, ha, hb, hab, rfl⟩, (hComb a b ha hb hab).2.2⟩

  have hBoxAffTri : ∀ (rx ry m00 m01 m10 m11 b0 b1 : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (X Y Z : ℝ × ℝ),
      (|X.1| ≤ rx ∧ |X.2| ≤ ry) →
      (|Y.1| ≤ rx ∧ |Y.2| ≤ ry) →
      (|Z.1| ≤ rx ∧ |Z.2| ≤ ry) →
      (∀ p : ℝ × ℝ, |p.1| ≤ rx ∧ |p.2| ≤ ry →
        Φ p = (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)) →
      Φ '' polyEdgeSet2D [X, Y, Z] = polyEdgeSet2D [Φ X, Φ Y, Φ Z] := by
    intro rx ry m00 m01 m10 m11 b0 b1 Φ X Y Z hX hY hZ hAff
    rw [hEdge3 X Y Z, hEdge3 (Φ X) (Φ Y) (Φ Z), Set.image_union, Set.image_union,
      hBoxAffSeg rx ry m00 m01 m10 m11 b0 b1 Φ X Y hX hY hAff,
      hBoxAffSeg rx ry m00 m01 m10 m11 b0 b1 Φ Y Z hY hZ hAff,
      hBoxAffSeg rx ry m00 m01 m10 m11 b0 b1 Φ Z X hZ hX hAff]

  
  have hConcentricScale : ∀ (r₁ r₂ : ℝ),
      0 < r₁ → r₁ < 4 → 0 < r₂ → r₂ < 4 →
      ∃ Φ Φ_inv : ℝ × ℝ → ℝ × ℝ,
        IsPAHomeoSq4 Φ Φ_inv ∧
        ∀ p ∈ closedSquare2 r₁, Φ p = ((r₂ / r₁) * p.1, (r₂ / r₁) * p.2) := by
    have hShrinkCore : ∀ (a b : ℝ), 0 < b → b < a → a < 4 →
        ∃ Φ_dn Φ_up : ℝ × ℝ → ℝ × ℝ,
          IsPAHomeoSq4 Φ_dn Φ_up ∧
          IsPAHomeoSq4 Φ_up Φ_dn ∧
          (∀ p ∈ closedSquare2 4, Φ_up (Φ_dn p) = p) ∧
          (∀ p ∈ closedSquare2 a, Φ_dn p = ((b / a) * p.1, (b / a) * p.2)) := by
      intro a b hb_pos hba ha4
      have ha_pos : 0 < a := by linarith
      have h4a_pos : 0 < 4 - a := by linarith
      have h4b_pos : 0 < 4 - b := by linarith
      let k : ℝ := b / a
      let s : ℝ := (4 - b) / (4 - a)
      let c : ℝ := s - k
      let k' : ℝ := a / b
      let s' : ℝ := (4 - a) / (4 - b)
      let c' : ℝ := s' - k'
      have hk_pos : 0 < k := div_pos hb_pos ha_pos
      have hk_lt1 : k < 1 := (div_lt_one ha_pos).mpr hba
      have hs_gt1 : 1 < s := (one_lt_div h4a_pos).mpr (by linarith)
      have hs_pos : 0 < s := by linarith
      have hc_pos : 0 < c := by dsimp [c]; linarith
      have hk'_gt1 : 1 < k' := (one_lt_div hb_pos).mpr hba
      have hk'_pos : 0 < k' := by linarith
      have hs'_pos : 0 < s' := div_pos h4a_pos h4b_pos
      have hs'_lt1 : s' < 1 := (div_lt_one h4b_pos).mpr (by linarith)
      have hc'_neg : c' < 0 := by dsimp [c']; linarith
      have hka : k * a = b := div_mul_cancel₀ b (ne_of_gt ha_pos)
      have hk'b : k' * b = a := div_mul_cancel₀ a (ne_of_gt hb_pos)
      have hsa : s * (4 - a) = 4 - b := div_mul_cancel₀ (4 - b) (ne_of_gt h4a_pos)
      have hs'b : s' * (4 - b) = 4 - a := div_mul_cancel₀ (4 - a) (ne_of_gt h4b_pos)
      have hkk' : k' * k = 1 := by
        dsimp [k, k']; field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
      have hss' : s' * s = 1 := by
        dsimp [s, s']; field_simp [ne_of_gt h4a_pos, ne_of_gt h4b_pos]
      have hc'_mul_s : c' * s = -c * k' := by
        calc c' * s = s' * s - k' * s := by dsimp [c']; ring
          _ = k' * k - k' * s := by rw [hss', hkk']
          _ = -c * k' := by dsimp [c]; ring
      let ρ_dn : ℝ → ℝ := fun u => k * u + c * max 0 (u - a)
      let ω_dn : ℝ → ℝ → ℝ := fun u v => k * u + c * max 0 (v - a)
      let f_dn : ℝ → ℝ → ℝ := fun u v => max (ρ_dn u) (min u (ω_dn u v))
      let g_dn : ℝ → ℝ → ℝ := fun x y => f_dn (max 0 x) (|y|) - f_dn (max 0 (-x)) (|y|)
      let Φ_dn : ℝ × ℝ → ℝ × ℝ := fun p => (g_dn p.1 p.2, g_dn p.2 p.1)
      let ρ_up : ℝ → ℝ := fun u => k' * u + c' * max 0 (u - b)
      let ω_up : ℝ → ℝ → ℝ := fun u v => k' * u + c' * max 0 (v - b)
      let f_up : ℝ → ℝ → ℝ := fun u v => min (ρ_up u) (max u (ω_up u v))
      let g_up : ℝ → ℝ → ℝ := fun x y => f_up (max 0 x) (|y|) - f_up (max 0 (-x)) (|y|)
      let Φ_up : ℝ × ℝ → ℝ × ℝ := fun q => (g_up q.1 q.2, g_up q.2 q.1)

      have hPA_fdn : ∀ {fu fv : ℝ × ℝ → ℝ}, IsPAScalarSq4 fu → IsPAScalarSq4 fv →
          IsPAScalarSq4 (fun p => f_dn (fu p) (fv p)) := by
        intro fu fv hfu hfv
        exact hPA_max
          (hPA_add (hTK_smul k _ hfu) (hTK_smul c _ (hPA_max (hPA_const 0) (hPA_sub hfu (hPA_const a)))))
          (hPA_min hfu
            (hPA_add (hTK_smul k _ hfu) (hTK_smul c _ (hPA_max (hPA_const 0) (hPA_sub hfv (hPA_const a))))))
      have hPA_fup : ∀ {fu fv : ℝ × ℝ → ℝ}, IsPAScalarSq4 fu → IsPAScalarSq4 fv →
          IsPAScalarSq4 (fun p => f_up (fu p) (fv p)) := by
        intro fu fv hfu hfv
        exact hPA_min
          (hPA_add (hTK_smul k' _ hfu) (hTK_smul c' _ (hPA_max (hPA_const 0) (hPA_sub hfu (hPA_const b)))))
          (hPA_max hfu
            (hPA_add (hTK_smul k' _ hfu) (hTK_smul c' _ (hPA_max (hPA_const 0) (hPA_sub hfv (hPA_const b))))))
      have hPA_dn1 : IsPAScalarSq4 (fun p => (Φ_dn p).1) :=
        hPA_sub (hPA_fdn (hPA_max (hPA_const 0) hPA_fst) (hPA_abs hPA_snd))
                (hPA_fdn (hPA_max (hPA_const 0) (hPA_neg hPA_fst)) (hPA_abs hPA_snd))
      have hPA_dn2 : IsPAScalarSq4 (fun p => (Φ_dn p).2) :=
        hPA_sub (hPA_fdn (hPA_max (hPA_const 0) hPA_snd) (hPA_abs hPA_fst))
                (hPA_fdn (hPA_max (hPA_const 0) (hPA_neg hPA_snd)) (hPA_abs hPA_fst))
      have hPA_up1 : IsPAScalarSq4 (fun q => (Φ_up q).1) :=
        hPA_sub (hPA_fup (hPA_max (hPA_const 0) hPA_fst) (hPA_abs hPA_snd))
                (hPA_fup (hPA_max (hPA_const 0) (hPA_neg hPA_fst)) (hPA_abs hPA_snd))
      have hPA_up2 : IsPAScalarSq4 (fun q => (Φ_up q).2) :=
        hPA_sub (hPA_fup (hPA_max (hPA_const 0) hPA_snd) (hPA_abs hPA_fst))
                (hPA_fup (hPA_max (hPA_const 0) (hPA_neg hPA_snd)) (hPA_abs hPA_fst))

      have hfdn_zero : ∀ v : ℝ, f_dn 0 v = 0 := by
        intro v
        dsimp [f_dn, ρ_dn, ω_dn]
        rw [max_eq_left (by linarith : 0 - a ≤ 0)]
        have hw : 0 ≤ k * 0 + c * max 0 (v - a) := by
          have hm : 0 ≤ max 0 (v - a) := le_max_left 0 (v - a)
          nlinarith
        rw [min_eq_left hw]
        simp
      have hfup_zero : ∀ v : ℝ, f_up 0 v = 0 := by
        intro v
        dsimp [f_up, ρ_up, ω_up]
        rw [max_eq_left (by linarith : 0 - b ≤ 0)]
        have hw : k' * 0 + c' * max 0 (v - b) ≤ 0 := by
          have hm : 0 ≤ max 0 (v - b) := le_max_left 0 (v - b)
          nlinarith
        rw [max_eq_left hw]
        simp
      have hgdn_nonneg : ∀ x y : ℝ, 0 ≤ x → g_dn x y = f_dn (|x|) (|y|) := by
        intro x y hx
        dsimp [g_dn]
        rw [max_eq_right hx, max_eq_left (by linarith : -x ≤ 0), hfdn_zero, abs_of_nonneg hx, sub_zero]
      have hgdn_nonpos : ∀ x y : ℝ, x ≤ 0 → g_dn x y = -f_dn (|x|) (|y|) := by
        intro x y hx
        dsimp [g_dn]
        rw [max_eq_left hx, max_eq_right (by linarith : 0 ≤ -x), hfdn_zero, abs_of_nonpos hx, zero_sub]
      have hgup_nonneg : ∀ x y : ℝ, 0 ≤ x → g_up x y = f_up (|x|) (|y|) := by
        intro x y hx
        dsimp [g_up]
        rw [max_eq_right hx, max_eq_left (by linarith : -x ≤ 0), hfup_zero, abs_of_nonneg hx, sub_zero]
      have hgup_nonpos : ∀ x y : ℝ, x ≤ 0 → g_up x y = -f_up (|x|) (|y|) := by
        intro x y hx
        dsimp [g_up]
        rw [max_eq_left hx, max_eq_right (by linarith : 0 ≤ -x), hfup_zero, abs_of_nonpos hx, zero_sub]

      have hρdn_bnds : ∀ u : ℝ, 0 ≤ u → u ≤ 4 → 0 ≤ ρ_dn u ∧ ρ_dn u ≤ u := by
        intro u hu0 hu4
        dsimp [ρ_dn]
        rcases le_total u a with hua | hau
        · rw [max_eq_left (by linarith : u - a ≤ 0), mul_zero, add_zero]
          exact ⟨by nlinarith, by nlinarith⟩
        · rw [max_eq_right (by linarith : 0 ≤ u - a)]
          have hEq : k * u + c * (u - a) = 4 - s * (4 - u) := by
            calc k * u + c * (u - a) = k * a + s * (u - a) := by dsimp [c]; ring
              _ = b + s * (u - a) := by rw [hka]
              _ = 4 - (4 - b) + s * (u - a) := by ring
              _ = 4 - s * (4 - a) + s * (u - a) := by rw [hsa]
              _ = 4 - s * (4 - u) := by ring
          have hEq2 : k * u + c * (u - a) = b + s * (u - a) := by
            calc k * u + c * (u - a) = k * a + s * (u - a) := by dsimp [c]; ring
              _ = b + s * (u - a) := by rw [hka]
          refine ⟨?_, ?_⟩
          · rw [hEq2]; nlinarith
          · rw [hEq]; nlinarith
      have hρup_bnds : ∀ u : ℝ, 0 ≤ u → u ≤ 4 → u ≤ ρ_up u ∧ ρ_up u ≤ 4 := by
        intro u hu0 hu4
        dsimp [ρ_up]
        rcases le_total u b with hub | hbu
        · rw [max_eq_left (by linarith : u - b ≤ 0), mul_zero, add_zero]
          refine ⟨by nlinarith, ?_⟩
          have hle : k' * u ≤ k' * b := mul_le_mul_of_nonneg_left hub (le_of_lt hk'_pos)
          linarith [hk'b]
        · rw [max_eq_right (by linarith : 0 ≤ u - b)]
          have hEq : k' * u + c' * (u - b) = 4 - s' * (4 - u) := by
            calc k' * u + c' * (u - b) = k' * b + s' * (u - b) := by dsimp [c']; ring
              _ = a + s' * (u - b) := by rw [hk'b]
              _ = 4 - (4 - a) + s' * (u - b) := by ring
              _ = 4 - s' * (4 - b) + s' * (u - b) := by rw [hs'b]
              _ = 4 - s' * (4 - u) := by ring
          rw [hEq]
          exact ⟨by nlinarith, by nlinarith⟩

      have hfdn_bnds : ∀ u v : ℝ, 0 ≤ u → u ≤ 4 → 0 ≤ f_dn u v ∧ f_dn u v ≤ 4 := by
        intro u v hu0 hu4
        obtain ⟨h1, h2⟩ := hρdn_bnds u hu0 hu4
        dsimp [f_dn]
        refine ⟨le_trans h1 (le_max_left _ _), ?_⟩
        have hm : max (ρ_dn u) (min u (ω_dn u v)) ≤ u :=
          max_le h2 (min_le_left u _)
        linarith
      have hfup_bnds : ∀ u v : ℝ, 0 ≤ u → u ≤ 4 → 0 ≤ f_up u v ∧ f_up u v ≤ 4 := by
        intro u v hu0 hu4
        obtain ⟨h1, h2⟩ := hρup_bnds u hu0 hu4
        dsimp [f_up]
        refine ⟨?_, le_trans (min_le_left _ _) h2⟩
        have hm : u ≤ min (ρ_up u) (max u (ω_up u v)) :=
          le_min h1 (le_max_left u _)
        linarith

      have hgdn_abs : ∀ x y : ℝ, |x| ≤ 4 →
          |g_dn x y| = f_dn (|x|) (|y|) ∧ (0 ≤ x → 0 ≤ g_dn x y) ∧ (x ≤ 0 → g_dn x y ≤ 0) := by
        intro x y hx4
        obtain ⟨hf0, _⟩ := hfdn_bnds (|x|) (|y|) (abs_nonneg x) hx4
        rcases le_total 0 x with hx | hx
        · have hEq := hgdn_nonneg x y hx
          refine ⟨by rw [hEq, abs_of_nonneg hf0], fun _ => by linarith, fun hx' => ?_⟩
          have hx0 : x = 0 := le_antisymm hx' hx
          subst hx0; simp [g_dn, hfdn_zero]
        · have hEq := hgdn_nonpos x y hx
          refine ⟨by rw [hEq, abs_neg, abs_of_nonneg hf0], fun hx' => ?_, fun _ => by linarith⟩
          have hx0 : x = 0 := le_antisymm hx hx'
          subst hx0; simp [g_dn, hfdn_zero]
      have hgup_abs : ∀ x y : ℝ, |x| ≤ 4 →
          |g_up x y| = f_up (|x|) (|y|) ∧ (0 ≤ x → 0 ≤ g_up x y) ∧ (x ≤ 0 → g_up x y ≤ 0) := by
        intro x y hx4
        obtain ⟨hf0, _⟩ := hfup_bnds (|x|) (|y|) (abs_nonneg x) hx4
        rcases le_total 0 x with hx | hx
        · have hEq := hgup_nonneg x y hx
          refine ⟨by rw [hEq, abs_of_nonneg hf0], fun _ => by linarith, fun hx' => ?_⟩
          have hx0 : x = 0 := le_antisymm hx' hx
          subst hx0; simp [g_up, hfup_zero]
        · have hEq := hgup_nonpos x y hx
          refine ⟨by rw [hEq, abs_neg, abs_of_nonneg hf0], fun hx' => ?_, fun _ => by linarith⟩
          have hx0 : x = 0 := le_antisymm hx hx'
          subst hx0; simp [g_up, hfup_zero]

      have hMaps_dn : Set.MapsTo Φ_dn (closedSquare2 4) (closedSquare2 4) := by
        intro p hp
        refine ⟨?_, ?_⟩
        · change |g_dn p.1 p.2| ≤ 4
          rw [(hgdn_abs p.1 p.2 hp.1).1]
          exact (hfdn_bnds (|p.1|) (|p.2|) (abs_nonneg _) hp.1).2
        · change |g_dn p.2 p.1| ≤ 4
          rw [(hgdn_abs p.2 p.1 hp.2).1]
          exact (hfdn_bnds (|p.2|) (|p.1|) (abs_nonneg _) hp.2).2
      have hMaps_up : Set.MapsTo Φ_up (closedSquare2 4) (closedSquare2 4) := by
        intro q hq
        refine ⟨?_, ?_⟩
        · change |g_up q.1 q.2| ≤ 4
          rw [(hgup_abs q.1 q.2 hq.1).1]
          exact (hfup_bnds (|q.1|) (|q.2|) (abs_nonneg _) hq.1).2
        · change |g_up q.2 q.1| ≤ 4
          rw [(hgup_abs q.2 q.1 hq.2).1]
          exact (hfup_bnds (|q.2|) (|q.1|) (abs_nonneg _) hq.2).2

      have hOct_dn : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 4 →
          f_dn u v = min u (ω_dn u v) ∧ f_dn v u = ρ_dn v ∧ f_dn u v ≤ f_dn v u := by
        intro u v hu0 huv hv4
        have hu4 : u ≤ 4 := le_trans huv hv4
        have hv0 : 0 ≤ v := le_trans hu0 huv
        have hmax_le : max 0 (u - a) ≤ max 0 (v - a) :=
          max_le (le_max_left 0 _) (le_trans (by linarith : u - a ≤ v - a) (le_max_right 0 _))
        have h1 : ρ_dn u ≤ ω_dn u v := by
          dsimp [ρ_dn, ω_dn]; nlinarith
        have h2 : ρ_dn u ≤ u := (hρdn_bnds u hu0 hu4).2
        have hfu : f_dn u v = min u (ω_dn u v) :=
          max_eq_right (le_min h2 h1)
        have h3 : ω_dn v u ≤ ρ_dn v := by
          dsimp [ρ_dn, ω_dn]; nlinarith
        have h4 : ρ_dn v ≤ v := (hρdn_bnds v hv0 hv4).2
        have hfv : f_dn v u = ρ_dn v := by
          dsimp [f_dn]
          rw [min_eq_right (le_trans h3 h4), max_eq_left h3]
        have h5 : ω_dn u v ≤ ρ_dn v := by
          dsimp [ω_dn, ρ_dn]; nlinarith
        exact ⟨hfu, hfv, by rw [hfu, hfv]; exact le_trans (min_le_right u _) h5⟩

      have hOct_up : ∀ u' v' : ℝ, 0 ≤ u' → u' ≤ v' → v' ≤ 4 →
          f_up u' v' = max u' (ω_up u' v') ∧ f_up v' u' = ρ_up v' ∧ f_up u' v' ≤ f_up v' u' := by
        intro u' v' hu0 huv hv4
        have hu4 : u' ≤ 4 := le_trans huv hv4
        have hv0 : 0 ≤ v' := le_trans hu0 huv
        have hmax_le : max 0 (u' - b) ≤ max 0 (v' - b) :=
          max_le (le_max_left 0 _) (le_trans (by linarith : u' - b ≤ v' - b) (le_max_right 0 _))
        have h1 : ω_up u' v' ≤ ρ_up u' := by
          dsimp [ρ_up, ω_up]; nlinarith
        have h2 : u' ≤ ρ_up u' := (hρup_bnds u' hu0 hu4).1
        have hfu : f_up u' v' = max u' (ω_up u' v') :=
          min_eq_right (max_le h2 h1)
        have h3 : ρ_up v' ≤ ω_up v' u' := by
          dsimp [ρ_up, ω_up]; nlinarith
        have h4 : v' ≤ ρ_up v' := (hρup_bnds v' hv0 hv4).1
        have hfv : f_up v' u' = ρ_up v' := by
          dsimp [f_up]
          rw [max_eq_right (le_trans h4 h3), min_eq_left h3]
        have h5 : ω_up u' v' ≤ ρ_up v' := by
          dsimp [ω_up, ρ_up]; nlinarith
        exact ⟨hfu, hfv, by rw [hfu, hfv]; exact max_le (le_trans huv h4) h5⟩

      have hOct_left : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 4 →
          f_up (f_dn u v) (f_dn v u) = u ∧ f_up (f_dn v u) (f_dn u v) = v := by
        intro u v hu0 huv hv4
        have hu4 : u ≤ 4 := le_trans huv hv4
        have hv0 : 0 ≤ v := le_trans hu0 huv
        obtain ⟨hdu, hdv, hd_le⟩ := hOct_dn u v hu0 huv hv4
        have hu'_0 : 0 ≤ f_dn u v := (hfdn_bnds u v hu0 hu4).1
        have hv'_4 : f_dn v u ≤ 4 := (hfdn_bnds v u hv0 hv4).2
        obtain ⟨huu, huv', _⟩ := hOct_up (f_dn u v) (f_dn v u) hu'_0 hd_le hv'_4
        rw [huu, huv', hdu, hdv]
        rcases le_total v a with hva | hav
        · have hua : u ≤ a := le_trans huv hva
          have hρv : ρ_dn v = k * v := by
            dsimp [ρ_dn]; rw [max_eq_left (by linarith : v - a ≤ 0), mul_zero, add_zero]
          have hωu : ω_dn u v = k * u := by
            dsimp [ω_dn]; rw [max_eq_left (by linarith : v - a ≤ 0), mul_zero, add_zero]
          have hmin : min u (ω_dn u v) = k * u := by
            rw [hωu]; exact min_eq_right (by nlinarith)
          have hkv_le_b : k * v ≤ b := by
            have hle : k * v ≤ k * a := mul_le_mul_of_nonneg_left hva (le_of_lt hk_pos)
            linarith [hka]
          rw [hρv, hmin]
          have hρup : ρ_up (k * v) = v := by
            dsimp [ρ_up]
            rw [max_eq_left (by linarith : k * v - b ≤ 0), mul_zero, add_zero]
            calc k' * (k * v) = (k' * k) * v := by ring
              _ = v := by rw [hkk', one_mul]
          have hωup : ω_up (k * u) (k * v) = u := by
            dsimp [ω_up]
            rw [max_eq_left (by linarith : k * v - b ≤ 0), mul_zero, add_zero]
            calc k' * (k * u) = (k' * k) * u := by ring
              _ = u := by rw [hkk', one_mul]
          rw [hρup, hωup, max_eq_right (by nlinarith : k * u ≤ u)]
          exact ⟨rfl, rfl⟩
        · have hρv : ρ_dn v = b + s * (v - a) := by
            dsimp [ρ_dn]
            rw [max_eq_right (by linarith : 0 ≤ v - a)]
            calc k * v + c * (v - a) = k * a + s * (v - a) := by dsimp [c]; ring
              _ = b + s * (v - a) := by rw [hka]
          have hωu : ω_dn u v = k * u + c * (v - a) := by
            dsimp [ω_dn]; rw [max_eq_right (by linarith : 0 ≤ v - a)]
          have hv'_ge_b : b ≤ b + s * (v - a) := by nlinarith
          have hρup : ρ_up (b + s * (v - a)) = v := by
            dsimp [ρ_up]
            rw [max_eq_right (by linarith : 0 ≤ b + s * (v - a) - b)]
            calc k' * (b + s * (v - a)) + c' * (b + s * (v - a) - b)
                = k' * b + (s' * s) * (v - a) := by dsimp [c']; ring
              _ = a + 1 * (v - a) := by rw [hk'b, hss']
              _ = v := by ring
          have hωup_eq : ∀ u' : ℝ, ω_up u' (b + s * (v - a)) = k' * (u' - c * (v - a)) := by
            intro u'
            dsimp [ω_up]
            rw [max_eq_right (by linarith : 0 ≤ b + s * (v - a) - b)]
            calc k' * u' + c' * (b + s * (v - a) - b)
                = k' * u' + (c' * s) * (v - a) := by ring
              _ = k' * u' + (-c * k') * (v - a) := by rw [hc'_mul_s]
              _ = k' * (u' - c * (v - a)) := by ring
          rw [hρv, hρup, hωu]
          refine ⟨?_, rfl⟩
          rcases le_total u (k * u + c * (v - a)) with hu_le | hu_ge
          · rw [min_eq_left hu_le, hωup_eq u]
            refine max_eq_left ?_
            have h1 : k' * (u - c * (v - a)) ≤ k' * (k * u) :=
              mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hk'_pos)
            have h2 : k' * (k * u) = u := by
              calc k' * (k * u) = (k' * k) * u := by ring
                _ = u := by rw [hkk', one_mul]
            linarith
          · rw [min_eq_right hu_ge, hωup_eq (k * u + c * (v - a))]
            have hsimp : k' * (k * u + c * (v - a) - c * (v - a)) = u := by
              calc k' * (k * u + c * (v - a) - c * (v - a)) = (k' * k) * u := by ring
                _ = u := by rw [hkk', one_mul]
            rw [hsimp]
            exact max_eq_right hu_ge

      have hOct_right : ∀ u' v' : ℝ, 0 ≤ u' → u' ≤ v' → v' ≤ 4 →
          f_dn (f_up u' v') (f_up v' u') = u' ∧ f_dn (f_up v' u') (f_up u' v') = v' := by
        intro u' v' hu0 huv hv4
        have hu4 : u' ≤ 4 := le_trans huv hv4
        have hv0 : 0 ≤ v' := le_trans hu0 huv
        obtain ⟨huu, huv_eq, hu_le⟩ := hOct_up u' v' hu0 huv hv4
        have hu_0 : 0 ≤ f_up u' v' := (hfup_bnds u' v' hu0 hu4).1
        have hv_4 : f_up v' u' ≤ 4 := (hfup_bnds v' u' hv0 hv4).2
        obtain ⟨hdu, hdv, _⟩ := hOct_dn (f_up u' v') (f_up v' u') hu_0 hu_le hv_4
        rw [hdu, hdv, huu, huv_eq]
        rcases le_total v' b with hvb | hbv
        · have hub : u' ≤ b := le_trans huv hvb
          have hρv : ρ_up v' = k' * v' := by
            dsimp [ρ_up]; rw [max_eq_left (by linarith : v' - b ≤ 0), mul_zero, add_zero]
          have hωu : ω_up u' v' = k' * u' := by
            dsimp [ω_up]; rw [max_eq_left (by linarith : v' - b ≤ 0), mul_zero, add_zero]
          have hmax : max u' (ω_up u' v') = k' * u' := by
            rw [hωu]; exact max_eq_right (by nlinarith)
          have hkv_le_a : k' * v' ≤ a := by
            have hle : k' * v' ≤ k' * b := mul_le_mul_of_nonneg_left hvb (le_of_lt hk'_pos)
            linarith [hk'b]
          rw [hρv, hmax]
          have hρdn : ρ_dn (k' * v') = v' := by
            dsimp [ρ_dn]
            rw [max_eq_left (by linarith : k' * v' - a ≤ 0), mul_zero, add_zero]
            calc k * (k' * v') = (k' * k) * v' := by ring
              _ = v' := by rw [hkk', one_mul]
          have hωdn : ω_dn (k' * u') (k' * v') = u' := by
            dsimp [ω_dn]
            rw [max_eq_left (by linarith : k' * v' - a ≤ 0), mul_zero, add_zero]
            calc k * (k' * u') = (k' * k) * u' := by ring
              _ = u' := by rw [hkk', one_mul]
          rw [hρdn, hωdn, min_eq_right (by nlinarith : u' ≤ k' * u')]
          exact ⟨rfl, rfl⟩
        · have hρv : ρ_up v' = a + s' * (v' - b) := by
            dsimp [ρ_up]
            rw [max_eq_right (by linarith : 0 ≤ v' - b)]
            calc k' * v' + c' * (v' - b) = k' * b + s' * (v' - b) := by dsimp [c']; ring
              _ = a + s' * (v' - b) := by rw [hk'b]
          have hv_ge_a : a ≤ a + s' * (v' - b) := by nlinarith
          have hρdn : ρ_dn (a + s' * (v' - b)) = v' := by
            dsimp [ρ_dn]
            rw [max_eq_right (by linarith : 0 ≤ a + s' * (v' - b) - a)]
            calc k * (a + s' * (v' - b)) + c * (a + s' * (v' - b) - a)
                = k * a + (s' * s) * (v' - b) := by dsimp [c]; ring
              _ = b + 1 * (v' - b) := by rw [hka, hss']
              _ = v' := by ring
          have hωu : ω_up u' v' = k' * (u' - c * (s' * (v' - b))) := by
            dsimp [ω_up]
            rw [max_eq_right (by linarith : 0 ≤ v' - b)]
            calc k' * u' + c' * (v' - b)
                = k' * u' + c' * ((s' * s) * (v' - b)) := by rw [hss', one_mul]
              _ = k' * u' + (c' * s) * (s' * (v' - b)) := by ring
              _ = k' * u' + (-c * k') * (s' * (v' - b)) := by rw [hc'_mul_s]
              _ = k' * (u' - c * (s' * (v' - b))) := by ring
          have hωdn_eq : ∀ u : ℝ, ω_dn u (a + s' * (v' - b)) = k * u + c * (s' * (v' - b)) := by
            intro u
            dsimp [ω_dn]
            rw [max_eq_right (by linarith : 0 ≤ a + s' * (v' - b) - a)]
            ring
          rw [hρv, hρdn, hωu]
          refine ⟨?_, rfl⟩
          rcases le_total (k' * (u' - c * (s' * (v' - b)))) u' with h_le | h_ge
          · rw [max_eq_left h_le, hωdn_eq u']
            refine min_eq_left ?_
            have h1 : k * (k' * (u' - c * (s' * (v' - b)))) ≤ k * u' :=
              mul_le_mul_of_nonneg_left h_le (le_of_lt hk_pos)
            have h2 : k * (k' * (u' - c * (s' * (v' - b)))) = u' - c * (s' * (v' - b)) := by
              calc k * (k' * (u' - c * (s' * (v' - b))))
                  = (k' * k) * (u' - c * (s' * (v' - b))) := by ring
                _ = u' - c * (s' * (v' - b)) := by rw [hkk', one_mul]
            linarith
          · rw [max_eq_right h_ge, hωdn_eq (k' * (u' - c * (s' * (v' - b))))]
            have hsimp :
                k * (k' * (u' - c * (s' * (v' - b)))) + c * (s' * (v' - b)) = u' := by
              calc k * (k' * (u' - c * (s' * (v' - b)))) + c * (s' * (v' - b))
                  = (k' * k) * (u' - c * (s' * (v' - b))) + c * (s' * (v' - b)) := by ring
                _ = 1 * (u' - c * (s' * (v' - b))) + c * (s' * (v' - b)) := by rw [hkk']
                _ = u' := by ring
            rw [hsimp]
            exact min_eq_right h_ge

      have hQuad_left : ∀ u v : ℝ, 0 ≤ u → u ≤ 4 → 0 ≤ v → v ≤ 4 →
          f_up (f_dn u v) (f_dn v u) = u := by
        intro u v hu0 hu4 hv0 hv4
        rcases le_total u v with huv | hvu
        · exact (hOct_left u v hu0 huv hv4).1
        · exact (hOct_left v u hv0 hvu hu4).2
      have hQuad_right : ∀ u' v' : ℝ, 0 ≤ u' → u' ≤ 4 → 0 ≤ v' → v' ≤ 4 →
          f_dn (f_up u' v') (f_up v' u') = u' := by
        intro u' v' hu0 hu4 hv0 hv4
        rcases le_total u' v' with huv | hvu
        · exact (hOct_right u' v' hu0 huv hv4).1
        · exact (hOct_right v' u' hv0 hvu hu4).2

      have hCoord_left : ∀ x y : ℝ, |x| ≤ 4 → |y| ≤ 4 →
          g_up (g_dn x y) (g_dn y x) = x := by
        intro x y hx4 hy4
        obtain ⟨habx, hgx_pos, hgx_neg⟩ := hgdn_abs x y hx4
        obtain ⟨haby, _, _⟩ := hgdn_abs y x hy4
        have hq := hQuad_left (|x|) (|y|) (abs_nonneg x) hx4 (abs_nonneg y) hy4
        rcases le_total 0 x with hx0 | hx0
        · rw [hgup_nonneg _ _ (hgx_pos hx0), habx, haby, hq, abs_of_nonneg hx0]
        · rw [hgup_nonpos _ _ (hgx_neg hx0), habx, haby, hq, abs_of_nonpos hx0, neg_neg]
      have hCoord_right : ∀ x y : ℝ, |x| ≤ 4 → |y| ≤ 4 →
          g_dn (g_up x y) (g_up y x) = x := by
        intro x y hx4 hy4
        obtain ⟨habx, hgx_pos, hgx_neg⟩ := hgup_abs x y hx4
        obtain ⟨haby, _, _⟩ := hgup_abs y x hy4
        have hq := hQuad_right (|x|) (|y|) (abs_nonneg x) hx4 (abs_nonneg y) hy4
        rcases le_total 0 x with hx0 | hx0
        · rw [hgdn_nonneg _ _ (hgx_pos hx0), habx, haby, hq, abs_of_nonneg hx0]
        · rw [hgdn_nonpos _ _ (hgx_neg hx0), habx, haby, hq, abs_of_nonpos hx0, neg_neg]

      have hInv_left : ∀ p ∈ closedSquare2 4, Φ_up (Φ_dn p) = p := by
        intro p hp
        exact Prod.ext (hCoord_left p.1 p.2 hp.1 hp.2) (hCoord_left p.2 p.1 hp.2 hp.1)
      have hInv_right : ∀ q ∈ closedSquare2 4, Φ_dn (Φ_up q) = q := by
        intro q hq
        exact Prod.ext (hCoord_right q.1 q.2 hq.1 hq.2) (hCoord_right q.2 q.1 hq.2 hq.1)

      have hfdn_4_left : ∀ v : ℝ, f_dn 4 v = 4 := by
        intro v
        have hρ4 : ρ_dn 4 = 4 := by
          dsimp [ρ_dn]
          rw [max_eq_right (by linarith : 0 ≤ 4 - a)]
          calc k * 4 + c * (4 - a) = k * a + s * (4 - a) := by dsimp [c]; ring
            _ = b + (4 - b) := by rw [hka, hsa]
            _ = 4 := by ring
        dsimp [f_dn]
        rw [hρ4]
        exact max_eq_left (min_le_left 4 _)
      have hfdn_4_right : ∀ u : ℝ, 0 ≤ u → u ≤ 4 → f_dn u 4 = u := by
        intro u hu0 hu4
        have hω4 : u ≤ ω_dn u 4 := by
          dsimp [ω_dn]
          rw [max_eq_right (by linarith : 0 ≤ 4 - a)]
          have hEq : k * u + c * (4 - a) = 4 - k * (4 - u) := by
            calc k * u + c * (4 - a) = k * u + s * (4 - a) - k * (4 - a) := by dsimp [c]; ring
              _ = k * u + (4 - b) - (4 * k - k * a) := by rw [hsa]; ring
              _ = k * u + (4 - b) - (4 * k - b) := by rw [hka]
              _ = 4 - k * (4 - u) := by ring
          rw [hEq]; nlinarith
        dsimp [f_dn]
        rw [min_eq_left hω4]
        exact max_eq_right (hρdn_bnds u hu0 hu4).2
      have hgdn_id_of_fdn : ∀ x y : ℝ, f_dn (|x|) (|y|) = |x| → g_dn x y = x := by
        intro x y hf
        rcases le_total 0 x with hx0 | hx0
        · rw [hgdn_nonneg x y hx0, hf, abs_of_nonneg hx0]
        · rw [hgdn_nonpos x y hx0, hf, abs_of_nonpos hx0, neg_neg]

      have hBdry_dn : ∀ p ∈ closedSquare2 4, max (|p.1|) (|p.2|) = 4 → Φ_dn p = p := by
        intro p hp hmax
        have hor : |p.1| = 4 ∨ |p.2| = 4 := by
          rcases le_total (|p.1|) (|p.2|) with hxy | hyx
          · right; rw [max_eq_right hxy] at hmax; exact hmax
          · left; rw [max_eq_left hyx] at hmax; exact hmax
        rcases hor with hp1 | hp2
        · exact Prod.ext
            (hgdn_id_of_fdn p.1 p.2 (by rw [hp1, hfdn_4_left]))
            (hgdn_id_of_fdn p.2 p.1 (by rw [hp1, hfdn_4_right (|p.2|) (abs_nonneg _) hp.2]))
        · exact Prod.ext
            (hgdn_id_of_fdn p.1 p.2 (by rw [hp2, hfdn_4_right (|p.1|) (abs_nonneg _) hp.1]))
            (hgdn_id_of_fdn p.2 p.1 (by rw [hp2, hfdn_4_left]))
      have hBdry_up : ∀ q ∈ closedSquare2 4, max (|q.1|) (|q.2|) = 4 → Φ_up q = q := by
        intro q hq hmax
        calc Φ_up q = Φ_up (Φ_dn q) := by rw [hBdry_dn q hq hmax]
          _ = q := hInv_left q hq

      have hInner_dn : ∀ p ∈ closedSquare2 a, Φ_dn p = ((b / a) * p.1, (b / a) * p.2) := by
        have hCoord_in : ∀ x y : ℝ, |x| ≤ a → |y| ≤ a → g_dn x y = k * x := by
          intro x y hx hy
          have hfdn_in : f_dn (|x|) (|y|) = k * |x| := by
            dsimp [f_dn, ρ_dn, ω_dn]
            rw [max_eq_left (by linarith : |x| - a ≤ 0),
                max_eq_left (by linarith : |y| - a ≤ 0), mul_zero, add_zero]
            have hle : k * |x| ≤ |x| := by
              have h0 : 0 ≤ |x| := abs_nonneg x
              nlinarith
            rw [min_eq_right hle, max_eq_left le_rfl]
          rcases le_total 0 x with hx0 | hx0
          · rw [hgdn_nonneg x y hx0, hfdn_in, abs_of_nonneg hx0]
          · rw [hgdn_nonpos x y hx0, hfdn_in, abs_of_nonpos hx0]; ring
        intro p hp
        exact Prod.ext (hCoord_in p.1 p.2 hp.1 hp.2) (hCoord_in p.2 p.1 hp.2 hp.1)

      exact ⟨Φ_dn, Φ_up,
        hTK_mk Φ_dn Φ_up hPA_dn1 hPA_dn2 hPA_up1 hPA_up2 hMaps_dn hMaps_up hInv_left hInv_right hBdry_dn,
        hTK_mk Φ_up Φ_dn hPA_up1 hPA_up2 hPA_dn1 hPA_dn2 hMaps_up hMaps_dn hInv_right hInv_left hBdry_up,
        hInv_left, hInner_dn⟩

    intro r₁ r₂ hr₁_pos hr₁_lt hr₂_pos hr₂_lt
    rcases lt_trichotomy r₂ r₁ with hlt | rfl | hgt
    · obtain ⟨Φ_dn, Φ_up, hPA_dn, _, _, hInner⟩ := hShrinkCore r₁ r₂ hr₂_pos hlt hr₁_lt
      exact ⟨Φ_dn, Φ_up, hPA_dn, hInner⟩
    · refine ⟨id, id, ?_, ?_⟩
      · exact hTK_mk id id hPA_fst hPA_snd hPA_fst hPA_snd
          (fun _ hp => hp) (fun _ hq => hq) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      · intro p _
        rw [div_self (ne_of_gt hr₁_pos), one_mul, one_mul]
        rfl
    · obtain ⟨Φ_dn, Φ_up, _, hPA_up, hInv_left, hInner_dn⟩ := hShrinkCore r₂ r₁ hr₁_pos hgt hr₂_lt
      refine ⟨Φ_up, Φ_dn, hPA_up, ?_⟩
      intro q hq
      let p : ℝ × ℝ := ((r₂ / r₁) * q.1, (r₂ / r₁) * q.2)
      have hrat_pos : 0 < r₂ / r₁ := div_pos hr₂_pos hr₁_pos
      have hp_r2 : p ∈ closedSquare2 r₂ := by
        refine ⟨?_, ?_⟩
        · change |(r₂ / r₁) * q.1| ≤ r₂
          rw [abs_mul, abs_of_pos hrat_pos]
          calc (r₂ / r₁) * |q.1| ≤ (r₂ / r₁) * r₁ := mul_le_mul_of_nonneg_left hq.1 (le_of_lt hrat_pos)
            _ = r₂ := div_mul_cancel₀ r₂ (ne_of_gt hr₁_pos)
        · change |(r₂ / r₁) * q.2| ≤ r₂
          rw [abs_mul, abs_of_pos hrat_pos]
          calc (r₂ / r₁) * |q.2| ≤ (r₂ / r₁) * r₁ := mul_le_mul_of_nonneg_left hq.2 (le_of_lt hrat_pos)
            _ = r₂ := div_mul_cancel₀ r₂ (ne_of_gt hr₁_pos)
      have hp_4 : p ∈ closedSquare2 4 := ⟨by linarith [hp_r2.1], by linarith [hp_r2.2]⟩
      have hdn_p : Φ_dn p = q := by
        rw [hInner_dn p hp_r2]
        dsimp [p]
        ext <;> field_simp [ne_of_gt hr₁_pos, ne_of_gt hr₂_pos]
      calc Φ_up q = Φ_up (Φ_dn p) := by rw [hdn_p]
        _ = p := hInv_left p hp_4

  
  have hShiftShear :
      (∀ d : ℝ, |d| ≤ 1 →
        (∃ Φ Φ_inv : ℝ × ℝ → ℝ × ℝ, IsPAHomeoSq4 Φ Φ_inv ∧
          ∀ p : ℝ × ℝ, |p.1| ≤ 1 ∧ |p.2| ≤ 2 → Φ p = (p.1 + d, p.2)) ∧
        (∃ Φ Φ_inv : ℝ × ℝ → ℝ × ℝ, IsPAHomeoSq4 Φ Φ_inv ∧
          ∀ p : ℝ × ℝ, |p.1| ≤ 2 ∧ |p.2| ≤ 1 → Φ p = (p.1, p.2 + d))) ∧
      (∀ k : ℝ,
        let R : ℝ := 1 / (|k| + 1)
        (∃ Φ Φ_inv : ℝ × ℝ → ℝ × ℝ, IsPAHomeoSq4 Φ Φ_inv ∧
          ∀ p ∈ closedSquare2 R, Φ p = (p.1 + k * p.2, p.2)) ∧
        (∃ Φ Φ_inv : ℝ × ℝ → ℝ × ℝ, IsPAHomeoSq4 Φ Φ_inv ∧
          ∀ p ∈ closedSquare2 R, Φ p = (p.1, p.2 + k * p.1))) := by
    let fPos : ℝ → ℝ → ℝ := fun dp x =>
      x + max 0 (min dp (x + 3)) - (1 / 2 : ℝ) * max 0 (min (2 * dp) (x - 1))
    let fPosInv : ℝ → ℝ → ℝ := fun dp w =>
      w - (1 / 2 : ℝ) * max 0 (min (2 * dp) (w + 3)) + max 0 (min dp (w - 1 - dp))
    have hfPos_zero : ∀ z : ℝ, fPos 0 z = z ∧ fPosInv 0 z = z := by
      intro z
      refine ⟨?_, ?_⟩
      · dsimp [fPos]
        rw [max_eq_left (min_le_left 0 _), mul_zero, max_eq_left (min_le_left 0 _)]
        ring
      · dsimp [fPosInv]
        rw [mul_zero, max_eq_left (min_le_left 0 _), max_eq_left (min_le_left 0 _)]
        ring
    have hfPos_props : ∀ dp : ℝ, 0 ≤ dp → dp ≤ 1 →
        (∀ x : ℝ, -4 ≤ x → x ≤ 4 →
          -4 ≤ fPos dp x ∧ fPos dp x ≤ 4 ∧ fPosInv dp (fPos dp x) = x) ∧
        (∀ w : ℝ, -4 ≤ w → w ≤ 4 →
          -4 ≤ fPosInv dp w ∧ fPosInv dp w ≤ 4 ∧ fPos dp (fPosInv dp w) = w) ∧
        fPos dp (-4) = -4 ∧ fPos dp 4 = 4 ∧
        (∀ x : ℝ, |x| ≤ 1 → fPos dp x = x + dp) := by
      intro dp hdp0 hdp1
      have hFwd : ∀ x : ℝ, -4 ≤ x → x ≤ 4 →
          -4 ≤ fPos dp x ∧ fPos dp x ≤ 4 ∧ fPosInv dp (fPos dp x) = x := by
        intro x hx_lo hx_hi
        rcases le_total x (-3) with h1 | h1
        · have heq : fPos dp x = x := by
            dsimp [fPos]
            rw [max_eq_left (le_trans (min_le_right _ _) (by linarith : x + 3 ≤ 0)),
                max_eq_left (le_trans (min_le_right _ _) (by linarith : x - 1 ≤ 0))]
            ring
          rw [heq]
          refine ⟨hx_lo, hx_hi, ?_⟩
          dsimp [fPosInv]
          rw [max_eq_left (le_trans (min_le_right _ _) (by linarith : x + 3 ≤ 0)),
              max_eq_left (le_trans (min_le_right _ _) (by linarith : x - 1 - dp ≤ 0))]
          ring
        · rcases le_total x (-3 + dp) with h2 | h2
          · have heq : fPos dp x = 2 * x + 3 := by
              dsimp [fPos]
              rw [min_eq_right (by linarith : x + 3 ≤ dp), max_eq_right (by linarith : 0 ≤ x + 3),
                  max_eq_left (le_trans (min_le_right _ _) (by linarith : x - 1 ≤ 0))]
              ring
            rw [heq]
            refine ⟨by linarith, by linarith, ?_⟩
            dsimp [fPosInv]
            rw [min_eq_right (by linarith : 2 * x + 3 + 3 ≤ 2 * dp),
                max_eq_right (by linarith : 0 ≤ 2 * x + 3 + 3),
                max_eq_left (le_trans (min_le_right _ _) (by linarith : 2 * x + 3 - 1 - dp ≤ 0))]
            ring
          · rcases le_total x 1 with h3 | h3
            · have heq : fPos dp x = x + dp := by
                dsimp [fPos]
                rw [min_eq_left (by linarith : dp ≤ x + 3), max_eq_right hdp0,
                    max_eq_left (le_trans (min_le_right _ _) (by linarith : x - 1 ≤ 0))]
                ring
              rw [heq]
              refine ⟨by linarith, by linarith, ?_⟩
              dsimp [fPosInv]
              rw [min_eq_left (by linarith : 2 * dp ≤ x + dp + 3),
                  max_eq_right (by linarith : 0 ≤ 2 * dp),
                  max_eq_left (le_trans (min_le_right _ _) (by linarith : x + dp - 1 - dp ≤ 0))]
              ring
            · rcases le_total x (1 + 2 * dp) with h4 | h4
              · have heq : fPos dp x = (1 / 2 : ℝ) * x + dp + 1 / 2 := by
                  dsimp [fPos]
                  rw [min_eq_left (by linarith : dp ≤ x + 3), max_eq_right hdp0,
                      min_eq_right (by linarith : x - 1 ≤ 2 * dp),
                      max_eq_right (by linarith : 0 ≤ x - 1)]
                  ring
                rw [heq]
                refine ⟨by linarith, by linarith, ?_⟩
                dsimp [fPosInv]
                rw [min_eq_left (by linarith : 2 * dp ≤ (1 / 2 : ℝ) * x + dp + 1 / 2 + 3),
                    max_eq_right (by linarith : 0 ≤ 2 * dp),
                    min_eq_right (by linarith : (1 / 2 : ℝ) * x + dp + 1 / 2 - 1 - dp ≤ dp),
                    max_eq_right (by linarith : 0 ≤ (1 / 2 : ℝ) * x + dp + 1 / 2 - 1 - dp)]
                ring
              · have heq : fPos dp x = x := by
                  dsimp [fPos]
                  rw [min_eq_left (by linarith : dp ≤ x + 3), max_eq_right hdp0,
                      min_eq_left (by linarith : 2 * dp ≤ x - 1),
                      max_eq_right (by linarith : 0 ≤ 2 * dp)]
                  ring
                rw [heq]
                refine ⟨hx_lo, hx_hi, ?_⟩
                dsimp [fPosInv]
                rw [min_eq_left (by linarith : 2 * dp ≤ x + 3),
                    max_eq_right (by linarith : 0 ≤ 2 * dp),
                    min_eq_left (by linarith : dp ≤ x - 1 - dp), max_eq_right hdp0]
                ring
      have hBwd : ∀ w : ℝ, -4 ≤ w → w ≤ 4 →
          -4 ≤ fPosInv dp w ∧ fPosInv dp w ≤ 4 ∧ fPos dp (fPosInv dp w) = w := by
        intro w hw_lo hw_hi
        rcases le_total w (-3) with h1 | h1
        · have heq : fPosInv dp w = w := by
            dsimp [fPosInv]
            rw [max_eq_left (le_trans (min_le_right _ _) (by linarith : w + 3 ≤ 0)),
                max_eq_left (le_trans (min_le_right _ _) (by linarith : w - 1 - dp ≤ 0))]
            ring
          rw [heq]
          refine ⟨hw_lo, hw_hi, ?_⟩
          dsimp [fPos]
          rw [max_eq_left (le_trans (min_le_right _ _) (by linarith : w + 3 ≤ 0)),
              max_eq_left (le_trans (min_le_right _ _) (by linarith : w - 1 ≤ 0))]
          ring
        · rcases le_total w (-3 + 2 * dp) with h2 | h2
          · have heq : fPosInv dp w = (w - 3) / 2 := by
              dsimp [fPosInv]
              rw [min_eq_right (by linarith : w + 3 ≤ 2 * dp),
                  max_eq_right (by linarith : 0 ≤ w + 3),
                  max_eq_left (le_trans (min_le_right _ _) (by linarith : w - 1 - dp ≤ 0))]
              ring
            rw [heq]
            refine ⟨by linarith, by linarith, ?_⟩
            dsimp [fPos]
            rw [min_eq_right (by linarith : (w - 3) / 2 + 3 ≤ dp),
                max_eq_right (by linarith : 0 ≤ (w - 3) / 2 + 3),
                max_eq_left (le_trans (min_le_right _ _) (by linarith : (w - 3) / 2 - 1 ≤ 0))]
            ring
          · rcases le_total w (1 + dp) with h3 | h3
            · have heq : fPosInv dp w = w - dp := by
                dsimp [fPosInv]
                rw [min_eq_left (by linarith : 2 * dp ≤ w + 3),
                    max_eq_right (by linarith : 0 ≤ 2 * dp),
                    max_eq_left (le_trans (min_le_right _ _) (by linarith : w - 1 - dp ≤ 0))]
                ring
              rw [heq]
              refine ⟨by linarith, by linarith, ?_⟩
              dsimp [fPos]
              rw [min_eq_left (by linarith : dp ≤ w - dp + 3), max_eq_right hdp0,
                  max_eq_left (le_trans (min_le_right _ _) (by linarith : w - dp - 1 ≤ 0))]
              ring
            · rcases le_total w (1 + 2 * dp) with h4 | h4
              · have heq : fPosInv dp w = 2 * w - 2 * dp - 1 := by
                  dsimp [fPosInv]
                  rw [min_eq_left (by linarith : 2 * dp ≤ w + 3),
                      max_eq_right (by linarith : 0 ≤ 2 * dp),
                      min_eq_right (by linarith : w - 1 - dp ≤ dp),
                      max_eq_right (by linarith : 0 ≤ w - 1 - dp)]
                  ring
                rw [heq]
                refine ⟨by linarith, by linarith, ?_⟩
                dsimp [fPos]
                rw [min_eq_left (by linarith : dp ≤ 2 * w - 2 * dp - 1 + 3), max_eq_right hdp0,
                    min_eq_right (by linarith : 2 * w - 2 * dp - 1 - 1 ≤ 2 * dp),
                    max_eq_right (by linarith : 0 ≤ 2 * w - 2 * dp - 1 - 1)]
                ring
              · have heq : fPosInv dp w = w := by
                  dsimp [fPosInv]
                  rw [min_eq_left (by linarith : 2 * dp ≤ w + 3),
                      max_eq_right (by linarith : 0 ≤ 2 * dp),
                      min_eq_left (by linarith : dp ≤ w - 1 - dp), max_eq_right hdp0]
                  ring
                rw [heq]
                refine ⟨hw_lo, hw_hi, ?_⟩
                dsimp [fPos]
                rw [min_eq_left (by linarith : dp ≤ w + 3), max_eq_right hdp0,
                    min_eq_left (by linarith : 2 * dp ≤ w - 1),
                    max_eq_right (by linarith : 0 ≤ 2 * dp)]
                ring
      refine ⟨hFwd, hBwd, ?_, ?_, ?_⟩
      · dsimp [fPos]
        rw [max_eq_left (le_trans (min_le_right _ _) (by norm_num : (-4 : ℝ) + 3 ≤ 0)),
            max_eq_left (le_trans (min_le_right _ _) (by norm_num : (-4 : ℝ) - 1 ≤ 0))]
        ring
      · dsimp [fPos]
        rw [min_eq_left (by linarith : dp ≤ 4 + 3), max_eq_right hdp0,
            min_eq_left (by linarith : 2 * dp ≤ 4 - 1), max_eq_right (by linarith : 0 ≤ 2 * dp)]
        ring
      · intro x hx1
        rcases abs_le.mp hx1 with ⟨hx_lo, hx_hi⟩
        dsimp [fPos]
        rw [min_eq_left (by linarith : dp ≤ x + 3), max_eq_right hdp0,
            max_eq_left (le_trans (min_le_right _ _) (by linarith : x - 1 ≤ 0))]
        ring

    let fSh : ℝ → ℝ → ℝ := fun δ x =>
      fPos (max 0 δ) x - fPos (max 0 (-δ)) (-x) - x
    let fShInv : ℝ → ℝ → ℝ := fun δ w =>
      fPosInv (max 0 δ) w - fPosInv (max 0 (-δ)) (-w) - w

    have hPA_fSh : ∀ {fδ fx : ℝ × ℝ → ℝ}, IsPAScalarSq4 fδ → IsPAScalarSq4 fx →
        IsPAScalarSq4 (fun p => fSh (fδ p) (fx p)) ∧
        IsPAScalarSq4 (fun p => fShInv (fδ p) (fx p)) := by
      intro fδ fx hfδ hfx
      have hPA_pos : ∀ {fd fz : ℝ × ℝ → ℝ}, IsPAScalarSq4 fd → IsPAScalarSq4 fz →
          IsPAScalarSq4 (fun p => fPos (fd p) (fz p)) := fun hfd hfz =>
        hPA_sub
          (hPA_add hfz (hPA_max (hPA_const 0) (hPA_min hfd (hPA_add hfz (hPA_const 3)))))
          (hTK_smul (1 / 2) _ (hPA_max (hPA_const 0)
            (hPA_min (hTK_smul 2 _ hfd) (hPA_sub hfz (hPA_const 1)))))
      have hPA_inv : ∀ {fd fz : ℝ × ℝ → ℝ}, IsPAScalarSq4 fd → IsPAScalarSq4 fz →
          IsPAScalarSq4 (fun p => fPosInv (fd p) (fz p)) := fun hfd hfz =>
        hPA_add
          (hPA_sub hfz (hTK_smul (1 / 2) _ (hPA_max (hPA_const 0)
            (hPA_min (hTK_smul 2 _ hfd) (hPA_add hfz (hPA_const 3))))))
          (hPA_max (hPA_const 0) (hPA_min hfd (hPA_sub (hPA_sub hfz (hPA_const 1)) hfd)))
      exact ⟨hPA_sub (hPA_sub (hPA_pos (hPA_max (hPA_const 0) hfδ) hfx)
                              (hPA_pos (hPA_max (hPA_const 0) (hPA_neg hfδ)) (hPA_neg hfx))) hfx,
             hPA_sub (hPA_sub (hPA_inv (hPA_max (hPA_const 0) hfδ) hfx)
                              (hPA_inv (hPA_max (hPA_const 0) (hPA_neg hfδ)) (hPA_neg hfx))) hfx⟩

    have hfSh_zero : ∀ x : ℝ, fSh 0 x = x := by
      intro x
      dsimp [fSh]
      simp only [neg_zero, max_self, (hfPos_zero x).1, (hfPos_zero (-x)).1]
      ring
    have hfSh_props : ∀ δ : ℝ, |δ| ≤ 1 →
        (∀ x : ℝ, |x| ≤ 4 → |fSh δ x| ≤ 4 ∧ fShInv δ (fSh δ x) = x) ∧
        (∀ w : ℝ, |w| ≤ 4 → |fShInv δ w| ≤ 4 ∧ fSh δ (fShInv δ w) = w) ∧
        fSh δ (-4) = -4 ∧ fSh δ 4 = 4 ∧
        (∀ x : ℝ, |x| ≤ 1 → fSh δ x = x + δ) := by
      intro δ hδ
      rcases abs_le.mp hδ with ⟨hδ_lo, hδ_hi⟩
      rcases le_total 0 δ with hδ0 | hδ0
      · have hEq1 : ∀ x : ℝ, fSh δ x = fPos δ x := by
          intro x; dsimp [fSh]
          rw [max_eq_right hδ0, max_eq_left (by linarith : -δ ≤ 0), (hfPos_zero (-x)).1]; ring
        have hEq2 : ∀ w : ℝ, fShInv δ w = fPosInv δ w := by
          intro w; dsimp [fShInv]
          rw [max_eq_right hδ0, max_eq_left (by linarith : -δ ≤ 0), (hfPos_zero (-w)).2]; ring
        obtain ⟨hF, hB, hm4, hp4, hMid⟩ := hfPos_props δ hδ0 hδ_hi
        refine ⟨?_, ?_, by rw [hEq1, hm4], by rw [hEq1, hp4], fun x hx => by rw [hEq1, hMid x hx]⟩
        · intro x hx
          rcases abs_le.mp hx with ⟨hx_lo, hx_hi⟩
          obtain ⟨h1, h2, h3⟩ := hF x hx_lo hx_hi
          rw [hEq1, hEq2]
          exact ⟨abs_le.mpr ⟨h1, h2⟩, h3⟩
        · intro w hw
          rcases abs_le.mp hw with ⟨hw_lo, hw_hi⟩
          obtain ⟨h1, h2, h3⟩ := hB w hw_lo hw_hi
          rw [hEq2, hEq1]
          exact ⟨abs_le.mpr ⟨h1, h2⟩, h3⟩
      · have hEq1 : ∀ x : ℝ, fSh δ x = -fPos (-δ) (-x) := by
          intro x; dsimp [fSh]
          rw [max_eq_left hδ0, max_eq_right (by linarith : 0 ≤ -δ), (hfPos_zero x).1]; ring
        have hEq2 : ∀ w : ℝ, fShInv δ w = -fPosInv (-δ) (-w) := by
          intro w; dsimp [fShInv]
          rw [max_eq_left hδ0, max_eq_right (by linarith : 0 ≤ -δ), (hfPos_zero w).2]; ring
        obtain ⟨hF, hB, hm4, hp4, hMid⟩ := hfPos_props (-δ) (by linarith) (by linarith)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases abs_le.mp hx with ⟨hx_lo, hx_hi⟩
          obtain ⟨h1, h2, h3⟩ := hF (-x) (by linarith) (by linarith)
          rw [hEq1, hEq2, neg_neg, h3, neg_neg, abs_neg]
          exact ⟨abs_le.mpr ⟨h1, h2⟩, rfl⟩
        · intro w hw
          rcases abs_le.mp hw with ⟨hw_lo, hw_hi⟩
          obtain ⟨h1, h2, h3⟩ := hB (-w) (by linarith) (by linarith)
          rw [hEq2, hEq1, neg_neg, h3, neg_neg, abs_neg]
          exact ⟨abs_le.mpr ⟨h1, h2⟩, rfl⟩
        · rw [hEq1, neg_neg, hp4]
        · rw [hEq1, hm4]; ring
        · intro x hx
          have hnx : |-x| ≤ 1 := by rwa [abs_neg]
          rw [hEq1, hMid (-x) hnx]; ring

    have hMkShiftH : ∀ δ : ℝ → ℝ,
        IsPAScalarSq4 (fun p => δ p.2) →
        (∀ t : ℝ, |t| ≤ 4 → |δ t| ≤ 1) →
        δ (-4) = 0 → δ 4 = 0 →
        IsPAHomeoSq4 (fun p => (fSh (δ p.2) p.1, p.2))
                     (fun q => (fShInv (δ q.2) q.1, q.2)) := by
      intro δ hPAδ hBnd hm4 hp4
      obtain ⟨hPA1, hPAInv1⟩ := hPA_fSh hPAδ hPA_fst
      refine hTK_mk _ _ hPA1 hPA_snd hPAInv1 hPA_snd ?_ ?_ ?_ ?_ ?_
      · intro p hp
        exact ⟨((hfSh_props (δ p.2) (hBnd p.2 hp.2)).1 p.1 hp.1).1, hp.2⟩
      · intro q hq
        exact ⟨((hfSh_props (δ q.2) (hBnd q.2 hq.2)).2.1 q.1 hq.1).1, hq.2⟩
      · intro p hp
        exact Prod.ext (((hfSh_props (δ p.2) (hBnd p.2 hp.2)).1 p.1 hp.1).2) rfl
      · intro q hq
        exact Prod.ext (((hfSh_props (δ q.2) (hBnd q.2 hq.2)).2.1 q.1 hq.1).2) rfl
      · intro p hp hmax
        rcases hMaxAbsEq p.1 p.2 4 hp.1 hp.2 hmax with (hp1 | hp1) | (hp2 | hp2)
        · exact Prod.ext (by rw [hp1, (hfSh_props (δ p.2) (hBnd p.2 hp.2)).2.2.2.1]) rfl
        · exact Prod.ext (by rw [hp1, (hfSh_props (δ p.2) (hBnd p.2 hp.2)).2.2.1]) rfl
        · exact Prod.ext (by rw [hp2, hp4, hfSh_zero]) rfl
        · exact Prod.ext (by rw [hp2, hm4, hfSh_zero]) rfl

    have hMkShiftV : ∀ δ : ℝ → ℝ,
        IsPAScalarSq4 (fun p => δ p.1) →
        (∀ t : ℝ, |t| ≤ 4 → |δ t| ≤ 1) →
        δ (-4) = 0 → δ 4 = 0 →
        IsPAHomeoSq4 (fun p => (p.1, fSh (δ p.1) p.2))
                     (fun q => (q.1, fShInv (δ q.1) q.2)) := by
      intro δ hPAδ hBnd hm4 hp4
      obtain ⟨hPA2, hPAInv2⟩ := hPA_fSh hPAδ hPA_snd
      refine hTK_mk _ _ hPA_fst hPA2 hPA_fst hPAInv2 ?_ ?_ ?_ ?_ ?_
      · intro p hp
        exact ⟨hp.1, ((hfSh_props (δ p.1) (hBnd p.1 hp.1)).1 p.2 hp.2).1⟩
      · intro q hq
        exact ⟨hq.1, ((hfSh_props (δ q.1) (hBnd q.1 hq.1)).2.1 q.2 hq.2).1⟩
      · intro p hp
        exact Prod.ext rfl (((hfSh_props (δ p.1) (hBnd p.1 hp.1)).1 p.2 hp.2).2)
      · intro q hq
        exact Prod.ext rfl (((hfSh_props (δ q.1) (hBnd q.1 hq.1)).2.1 q.2 hq.2).2)
      · intro p hp hmax
        rcases hMaxAbsEq p.1 p.2 4 hp.1 hp.2 hmax with (hp1 | hp1) | (hp2 | hp2)
        · exact Prod.ext rfl (by rw [hp1, hp4, hfSh_zero])
        · exact Prod.ext rfl (by rw [hp1, hm4, hfSh_zero])
        · exact Prod.ext rfl (by rw [hp2, (hfSh_props (δ p.1) (hBnd p.1 hp.1)).2.2.2.1])
        · exact Prod.ext rfl (by rw [hp2, (hfSh_props (δ p.1) (hBnd p.1 hp.1)).2.2.1])

    refine ⟨?_, ?_⟩
    · intro d hd
      let hat : ℝ → ℝ := fun t =>
        (1 / 2 : ℝ) * (max 0 (t + 4) - max 0 (t + 2) - max 0 (t - 2) + max 0 (t - 4))
      have hPA_hat : ∀ {ft : ℝ × ℝ → ℝ}, IsPAScalarSq4 ft →
          IsPAScalarSq4 (fun p => d * hat (ft p)) := fun hft =>
        hTK_smul d _ (hTK_smul (1 / 2) _
          (hPA_add
            (hPA_sub
              (hPA_sub (hPA_max (hPA_const 0) (hPA_add hft (hPA_const 4)))
                       (hPA_max (hPA_const 0) (hPA_add hft (hPA_const 2))))
              (hPA_max (hPA_const 0) (hPA_sub hft (hPA_const 2))))
            (hPA_max (hPA_const 0) (hPA_sub hft (hPA_const 4)))))
      have hHat_props : (∀ t : ℝ, 0 ≤ hat t ∧ hat t ≤ 1) ∧
          hat (-4) = 0 ∧ hat 4 = 0 ∧ (∀ t : ℝ, |t| ≤ 2 → hat t = 1) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro t
          dsimp [hat]
          rcases le_total t (-4) with h1 | h1
          · rw [max_eq_left (by linarith : t + 4 ≤ 0), max_eq_left (by linarith : t + 2 ≤ 0),
                max_eq_left (by linarith : t - 2 ≤ 0), max_eq_left (by linarith : t - 4 ≤ 0)]
            norm_num
          · rcases le_total t (-2) with h2 | h2
            · rw [max_eq_right (by linarith : 0 ≤ t + 4), max_eq_left (by linarith : t + 2 ≤ 0),
                  max_eq_left (by linarith : t - 2 ≤ 0), max_eq_left (by linarith : t - 4 ≤ 0)]
              exact ⟨by linarith, by linarith⟩
            · rcases le_total t 2 with h3 | h3
              · rw [max_eq_right (by linarith : 0 ≤ t + 4), max_eq_right (by linarith : 0 ≤ t + 2),
                    max_eq_left (by linarith : t - 2 ≤ 0), max_eq_left (by linarith : t - 4 ≤ 0)]
                exact ⟨by linarith, by linarith⟩
              · rcases le_total t 4 with h4 | h4
                · rw [max_eq_right (by linarith : 0 ≤ t + 4), max_eq_right (by linarith : 0 ≤ t + 2),
                      max_eq_right (by linarith : 0 ≤ t - 2), max_eq_left (by linarith : t - 4 ≤ 0)]
                  exact ⟨by linarith, by linarith⟩
                · rw [max_eq_right (by linarith : 0 ≤ t + 4), max_eq_right (by linarith : 0 ≤ t + 2),
                      max_eq_right (by linarith : 0 ≤ t - 2), max_eq_right (by linarith : 0 ≤ t - 4)]
                  exact ⟨by linarith, by linarith⟩
        · dsimp [hat]; norm_num
        · dsimp [hat]; norm_num
        · intro t ht2
          rcases abs_le.mp ht2 with ⟨ht_lo, ht_hi⟩
          dsimp [hat]
          rw [max_eq_right (by linarith : 0 ≤ t + 4), max_eq_right (by linarith : 0 ≤ t + 2),
              max_eq_left (by linarith : t - 2 ≤ 0), max_eq_left (by linarith : t - 4 ≤ 0)]
          ring
      have hd_hat_bnd : ∀ t : ℝ, |t| ≤ 4 → |d * hat t| ≤ 1 := by
        intro t _
        obtain ⟨hh0, hh1⟩ := hHat_props.1 t
        rw [abs_mul, abs_of_nonneg hh0]
        calc |d| * hat t ≤ 1 * 1 := mul_le_mul hd hh1 hh0 zero_le_one
          _ = 1 := one_mul 1
      refine ⟨⟨fun p => (fSh (d * hat p.2) p.1, p.2),
               fun q => (fShInv (d * hat q.2) q.1, q.2),
               hMkShiftH (fun t => d * hat t) (hPA_hat hPA_snd) hd_hat_bnd
                 (by rw [hHat_props.2.1, mul_zero]) (by rw [hHat_props.2.2.1, mul_zero]),
               fun p hp => Prod.ext (by
                 dsimp only
                 rw [hHat_props.2.2.2 p.2 hp.2, mul_one,
                     (hfSh_props d hd).2.2.2.2 p.1 hp.1]) rfl⟩,
              ⟨fun p => (p.1, fSh (d * hat p.1) p.2),
               fun q => (q.1, fShInv (d * hat q.1) q.2),
               hMkShiftV (fun t => d * hat t) (hPA_hat hPA_fst) hd_hat_bnd
                 (by rw [hHat_props.2.1, mul_zero]) (by rw [hHat_props.2.2.1, mul_zero]),
               fun p hp => Prod.ext rfl (by
                 dsimp only
                 rw [hHat_props.2.2.2 p.1 hp.1, mul_one,
                     (hfSh_props d hd).2.2.2.2 p.2 hp.2])⟩⟩
    · intro k
      let R : ℝ := 1 / (|k| + 1)
      have hk1_pos : 0 < |k| + 1 := by linarith [abs_nonneg k]
      have hR_pos : 0 < R := div_pos zero_lt_one hk1_pos
      have hR_le1 : R ≤ 1 := (div_le_one hk1_pos).mpr (by linarith [abs_nonneg k])
      let θ : ℝ → ℝ := fun t =>
        -max 0 (t + 2 * R) + 2 * max 0 (t + R) - 2 * max 0 (t - R) + max 0 (t - 2 * R)
      have hPA_θ : ∀ {ft : ℝ × ℝ → ℝ}, IsPAScalarSq4 ft →
          IsPAScalarSq4 (fun p => k * θ (ft p)) := fun hft =>
        hTK_smul k _
          (hPA_add
            (hPA_sub
              (hPA_add
                (hPA_neg (hPA_max (hPA_const 0) (hPA_add hft (hPA_const (2 * R)))))
                (hTK_smul 2 _ (hPA_max (hPA_const 0) (hPA_add hft (hPA_const R)))))
              (hTK_smul 2 _ (hPA_max (hPA_const 0) (hPA_sub hft (hPA_const R)))))
            (hPA_max (hPA_const 0) (hPA_sub hft (hPA_const (2 * R)))))
      have hθ_props : (∀ t : ℝ, |θ t| ≤ R) ∧
          θ (-4) = 0 ∧ θ 4 = 0 ∧ (∀ t : ℝ, |t| ≤ R → θ t = t) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro t
          dsimp [θ]
          rcases le_total t (-2 * R) with h1 | h1
          · rw [max_eq_left (by linarith : t + 2 * R ≤ 0), max_eq_left (by linarith : t + R ≤ 0),
                max_eq_left (by linarith : t - R ≤ 0), max_eq_left (by linarith : t - 2 * R ≤ 0)]
            simp [le_of_lt hR_pos]
          · rcases le_total t (-R) with h2 | h2
            · rw [max_eq_right (by linarith : 0 ≤ t + 2 * R), max_eq_left (by linarith : t + R ≤ 0),
                  max_eq_left (by linarith : t - R ≤ 0), max_eq_left (by linarith : t - 2 * R ≤ 0)]
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            · rcases le_total t R with h3 | h3
              · rw [max_eq_right (by linarith : 0 ≤ t + 2 * R), max_eq_right (by linarith : 0 ≤ t + R),
                    max_eq_left (by linarith : t - R ≤ 0), max_eq_left (by linarith : t - 2 * R ≤ 0)]
                exact abs_le.mpr ⟨by linarith, by linarith⟩
              · rcases le_total t (2 * R) with h4 | h4
                · rw [max_eq_right (by linarith : 0 ≤ t + 2 * R), max_eq_right (by linarith : 0 ≤ t + R),
                      max_eq_right (by linarith : 0 ≤ t - R), max_eq_left (by linarith : t - 2 * R ≤ 0)]
                  exact abs_le.mpr ⟨by linarith, by linarith⟩
                · rw [max_eq_right (by linarith : 0 ≤ t + 2 * R), max_eq_right (by linarith : 0 ≤ t + R),
                      max_eq_right (by linarith : 0 ≤ t - R), max_eq_right (by linarith : 0 ≤ t - 2 * R)]
                  exact abs_le.mpr ⟨by linarith, by linarith⟩
        · dsimp [θ]
          rw [max_eq_left (by linarith : (-4 : ℝ) + 2 * R ≤ 0),
              max_eq_left (by linarith : (-4 : ℝ) + R ≤ 0),
              max_eq_left (by linarith : (-4 : ℝ) - R ≤ 0),
              max_eq_left (by linarith : (-4 : ℝ) - 2 * R ≤ 0)]
          ring
        · dsimp [θ]
          rw [max_eq_right (by linarith : 0 ≤ (4 : ℝ) + 2 * R),
              max_eq_right (by linarith : 0 ≤ (4 : ℝ) + R),
              max_eq_right (by linarith : 0 ≤ (4 : ℝ) - R),
              max_eq_right (by linarith : 0 ≤ (4 : ℝ) - 2 * R)]
          ring
        · intro t htR
          rcases abs_le.mp htR with ⟨ht_lo, ht_hi⟩
          dsimp [θ]
          rw [max_eq_right (by linarith : 0 ≤ t + 2 * R),
              max_eq_right (by linarith : 0 ≤ t + R),
              max_eq_left (by linarith : t - R ≤ 0),
              max_eq_left (by linarith : t - 2 * R ≤ 0)]
          ring
      have hkθ_bnd : ∀ t : ℝ, |k * θ t| ≤ 1 := by
        intro t
        rw [abs_mul]
        calc |k| * |θ t| ≤ |k| * R := mul_le_mul_of_nonneg_left (hθ_props.1 t) (abs_nonneg k)
          _ = |k| / (|k| + 1) := by dsimp [R]; ring
          _ ≤ 1 := (div_le_one hk1_pos).mpr (by linarith)
      refine ⟨⟨fun p => (fSh (k * θ p.2) p.1, p.2),
               fun q => (fShInv (k * θ q.2) q.1, q.2),
               hMkShiftH (fun t => k * θ t) (hPA_θ hPA_snd) (fun t _ => hkθ_bnd t)
                 (by rw [hθ_props.2.1, mul_zero]) (by rw [hθ_props.2.2.1, mul_zero]),
               fun p hp => Prod.ext (by
                 dsimp only
                 have hp1_1 : |p.1| ≤ 1 := le_trans hp.1 hR_le1
                 have hd_le1 : |k * θ p.2| ≤ 1 := hkθ_bnd p.2
                 rw [(hfSh_props (k * θ p.2) hd_le1).2.2.2.2 p.1 hp1_1,
                     hθ_props.2.2.2 p.2 hp.2]) rfl⟩,
              ⟨fun p => (p.1, fSh (k * θ p.1) p.2),
               fun q => (q.1, fShInv (k * θ q.1) q.2),
               hMkShiftV (fun t => k * θ t) (hPA_θ hPA_fst) (fun t _ => hkθ_bnd t)
                 (by rw [hθ_props.2.1, mul_zero]) (by rw [hθ_props.2.2.1, mul_zero]),
               fun p hp => Prod.ext rfl (by
                 dsimp only
                 have hp2_1 : |p.2| ≤ 1 := le_trans hp.2 hR_le1
                 have hd_le1 : |k * θ p.1| ≤ 1 := hkθ_bnd p.1
                 rw [(hfSh_props (k * θ p.1) hd_le1).2.2.2.2 p.2 hp2_1,
                     hθ_props.2.2.2 p.1 hp.1])⟩⟩

  
  have hCornerPop :
      ∃ Ψ Ψ_inv : ℝ × ℝ → ℝ × ℝ,
        IsPAHomeoSq4 Ψ Ψ_inv ∧
        Ψ '' polyEdgeSet2D [(-2, -2), (2, -2), (-2, 2)] =
          {p : ℝ × ℝ | p ∈ closedSquare2 4 ∧ max (|p.1|) (|p.2|) = 2} := by
    let σ_pop : ℝ → ℝ → ℝ := fun H s =>
      s + 2 * max 0 (s + (1 / 2 : ℝ) * H) - (8 / 3 : ℝ) * max 0 s +
        (2 / 3 : ℝ) * max 0 (s - (3 / 2 : ℝ) * H)
    let σ_inv : ℝ → ℝ → ℝ := fun H s' =>
      s' - (2 / 3 : ℝ) * max 0 (s' + (1 / 2 : ℝ) * H) + (8 / 3 : ℝ) * max 0 (s' - H) -
        2 * max 0 (s' - (3 / 2 : ℝ) * H)
    have hσ_props : ∀ H : ℝ, 0 ≤ H →
        (∀ s : ℝ, σ_inv H (σ_pop H s) = s) ∧
        (∀ s' : ℝ, σ_pop H (σ_inv H s') = s') ∧
        (∀ s : ℝ, (H = 0 ∨ s ≤ -(1 / 2 : ℝ) * H ∨ (3 / 2 : ℝ) * H ≤ s) → σ_pop H s = s) ∧
        (∀ s' : ℝ, (H = 0 ∨ s' ≤ -(1 / 2 : ℝ) * H ∨ (3 / 2 : ℝ) * H ≤ s') → σ_inv H s' = s') ∧
        (∀ s : ℝ, -(1 / 2 : ℝ) * H ≤ s → s ≤ (3 / 2 : ℝ) * H →
          -(1 / 2 : ℝ) * H ≤ σ_pop H s ∧ σ_pop H s ≤ (3 / 2 : ℝ) * H) ∧
        (∀ s' : ℝ, -(1 / 2 : ℝ) * H ≤ s' → s' ≤ (3 / 2 : ℝ) * H →
          -(1 / 2 : ℝ) * H ≤ σ_inv H s' ∧ σ_inv H s' ≤ (3 / 2 : ℝ) * H) ∧
        σ_pop H 0 = H := by
      intro H hH
      have hPopL : ∀ s : ℝ, s ≤ -(1 / 2 : ℝ) * H → σ_pop H s = s := by
        intro s hs; dsimp [σ_pop]
        rw [max_eq_left (by linarith : s + (1 / 2 : ℝ) * H ≤ 0),
            max_eq_left (by linarith : s ≤ 0),
            max_eq_left (by linarith : s - (3 / 2 : ℝ) * H ≤ 0)]; ring
      have hPopM1 : ∀ s : ℝ, -(1 / 2 : ℝ) * H ≤ s → s ≤ 0 → σ_pop H s = 3 * s + H := by
        intro s hs1 hs2; dsimp [σ_pop]
        rw [max_eq_right (by linarith : 0 ≤ s + (1 / 2 : ℝ) * H),
            max_eq_left hs2,
            max_eq_left (by linarith : s - (3 / 2 : ℝ) * H ≤ 0)]; ring
      have hPopM2 : ∀ s : ℝ, 0 ≤ s → s ≤ (3 / 2 : ℝ) * H → σ_pop H s = (1 / 3 : ℝ) * s + H := by
        intro s hs1 hs2; dsimp [σ_pop]
        rw [max_eq_right (by linarith : 0 ≤ s + (1 / 2 : ℝ) * H),
            max_eq_right hs1,
            max_eq_left (by linarith : s - (3 / 2 : ℝ) * H ≤ 0)]; ring
      have hPopR : ∀ s : ℝ, (3 / 2 : ℝ) * H ≤ s → σ_pop H s = s := by
        intro s hs; dsimp [σ_pop]
        rw [max_eq_right (by linarith : 0 ≤ s + (1 / 2 : ℝ) * H),
            max_eq_right (by linarith : 0 ≤ s),
            max_eq_right (by linarith : 0 ≤ s - (3 / 2 : ℝ) * H)]; ring
      have hInvL : ∀ s' : ℝ, s' ≤ -(1 / 2 : ℝ) * H → σ_inv H s' = s' := by
        intro s' hs; dsimp [σ_inv]
        rw [max_eq_left (by linarith : s' + (1 / 2 : ℝ) * H ≤ 0),
            max_eq_left (by linarith : s' - H ≤ 0),
            max_eq_left (by linarith : s' - (3 / 2 : ℝ) * H ≤ 0)]; ring
      have hInvM1 : ∀ s' : ℝ, -(1 / 2 : ℝ) * H ≤ s' → s' ≤ H → σ_inv H s' = (s' - H) / 3 := by
        intro s' hs1 hs2; dsimp [σ_inv]
        rw [max_eq_right (by linarith : 0 ≤ s' + (1 / 2 : ℝ) * H),
            max_eq_left (by linarith : s' - H ≤ 0),
            max_eq_left (by linarith : s' - (3 / 2 : ℝ) * H ≤ 0)]; ring
      have hInvM2 : ∀ s' : ℝ, H ≤ s' → s' ≤ (3 / 2 : ℝ) * H → σ_inv H s' = 3 * s' - 3 * H := by
        intro s' hs1 hs2; dsimp [σ_inv]
        rw [max_eq_right (by linarith : 0 ≤ s' + (1 / 2 : ℝ) * H),
            max_eq_right (by linarith : 0 ≤ s' - H),
            max_eq_left (by linarith : s' - (3 / 2 : ℝ) * H ≤ 0)]; ring
      have hInvR : ∀ s' : ℝ, (3 / 2 : ℝ) * H ≤ s' → σ_inv H s' = s' := by
        intro s' hs; dsimp [σ_inv]
        rw [max_eq_right (by linarith : 0 ≤ s' + (1 / 2 : ℝ) * H),
            max_eq_right (by linarith : 0 ≤ s' - H),
            max_eq_right (by linarith : 0 ≤ s' - (3 / 2 : ℝ) * H)]; ring
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro s
        rcases le_total s (-(1 / 2 : ℝ) * H) with h1 | h1
        · rw [hPopL s h1, hInvL s h1]
        · rcases le_total s 0 with h2 | h2
          · rw [hPopM1 s h1 h2, hInvM1 _ (by linarith) (by linarith)]; ring
          · rcases le_total s ((3 / 2 : ℝ) * H) with h3 | h3
            · rw [hPopM2 s h2 h3, hInvM2 _ (by linarith) (by linarith)]; ring
            · rw [hPopR s h3, hInvR s h3]
      · intro s'
        rcases le_total s' (-(1 / 2 : ℝ) * H) with h1 | h1
        · rw [hInvL s' h1, hPopL s' h1]
        · rcases le_total s' H with h2 | h2
          · rw [hInvM1 s' h1 h2, hPopM1 _ (by linarith) (by linarith)]; ring
          · rcases le_total s' ((3 / 2 : ℝ) * H) with h3 | h3
            · rw [hInvM2 s' h2 h3, hPopM2 _ (by linarith) (by linarith)]; ring
            · rw [hInvR s' h3, hPopR s' h3]
      · rintro s (rfl | hs | hs)
        · rcases le_total s 0 with h0 | h0
          · exact hPopL s (by linarith)
          · exact hPopR s (by linarith)
        · exact hPopL s hs
        · exact hPopR s hs
      · rintro s' (rfl | hs | hs)
        · rcases le_total s' 0 with h0 | h0
          · exact hInvL s' (by linarith)
          · exact hInvR s' (by linarith)
        · exact hInvL s' hs
        · exact hInvR s' hs
      · intro s hs1 hs2
        rcases le_total s 0 with h0 | h0
        · rw [hPopM1 s hs1 h0]; exact ⟨by linarith, by linarith⟩
        · rw [hPopM2 s h0 hs2]; exact ⟨by linarith, by linarith⟩
      · intro s' hs1 hs2
        rcases le_total s' H with h0 | h0
        · rw [hInvM1 s' hs1 h0]; exact ⟨by linarith, by linarith⟩
        · rw [hInvM2 s' h0 hs2]; exact ⟨by linarith, by linarith⟩
      · rw [hPopM2 0 le_rfl (by linarith)]; ring

    let H_fn : ℝ × ℝ → ℝ := fun p => max 0 (4 - |p.1 - p.2|)
    let s_fn : ℝ × ℝ → ℝ := fun p => p.1 + p.2
    let Ψ : ℝ × ℝ → ℝ × ℝ := fun p =>
      (p.1 + (1 / 2 : ℝ) * (σ_pop (H_fn p) (s_fn p) - s_fn p),
       p.2 + (1 / 2 : ℝ) * (σ_pop (H_fn p) (s_fn p) - s_fn p))
    let Ψ_inv : ℝ × ℝ → ℝ × ℝ := fun q =>
      (q.1 + (1 / 2 : ℝ) * (σ_inv (H_fn q) (s_fn q) - s_fn q),
       q.2 + (1 / 2 : ℝ) * (σ_inv (H_fn q) (s_fn q) - s_fn q))

    have hPA_H : IsPAScalarSq4 H_fn :=
      hPA_max (hPA_const 0) (hPA_sub (hPA_const 4) (hPA_abs (hPA_sub hPA_fst hPA_snd)))
    have hPA_s : IsPAScalarSq4 s_fn := hPA_add hPA_fst hPA_snd
    have hPA_σpop : IsPAScalarSq4 (fun p => σ_pop (H_fn p) (s_fn p)) :=
      hPA_add
        (hPA_sub
          (hPA_add hPA_s
            (hTK_smul 2 _ (hPA_max (hPA_const 0) (hPA_add hPA_s (hTK_smul (1 / 2) _ hPA_H)))))
          (hTK_smul (8 / 3) _ (hPA_max (hPA_const 0) hPA_s)))
        (hTK_smul (2 / 3) _ (hPA_max (hPA_const 0) (hPA_sub hPA_s (hTK_smul (3 / 2) _ hPA_H))))
    have hPA_σinv : IsPAScalarSq4 (fun q => σ_inv (H_fn q) (s_fn q)) :=
      hPA_sub
        (hPA_add
          (hPA_sub hPA_s
            (hTK_smul (2 / 3) _ (hPA_max (hPA_const 0) (hPA_add hPA_s (hTK_smul (1 / 2) _ hPA_H)))))
          (hTK_smul (8 / 3) _ (hPA_max (hPA_const 0) (hPA_sub hPA_s hPA_H))))
        (hTK_smul 2 _ (hPA_max (hPA_const 0) (hPA_sub hPA_s (hTK_smul (3 / 2) _ hPA_H))))
    have hPA_Ψ1 : IsPAScalarSq4 (fun p => (Ψ p).1) :=
      hPA_add hPA_fst (hTK_smul (1 / 2) _ (hPA_sub hPA_σpop hPA_s))
    have hPA_Ψ2 : IsPAScalarSq4 (fun p => (Ψ p).2) :=
      hPA_add hPA_snd (hTK_smul (1 / 2) _ (hPA_sub hPA_σpop hPA_s))
    have hPA_Ψinv1 : IsPAScalarSq4 (fun q => (Ψ_inv q).1) :=
      hPA_add hPA_fst (hTK_smul (1 / 2) _ (hPA_sub hPA_σinv hPA_s))
    have hPA_Ψinv2 : IsPAScalarSq4 (fun q => (Ψ_inv q).2) :=
      hPA_add hPA_snd (hTK_smul (1 / 2) _ (hPA_sub hPA_σinv hPA_s))

    have hH_nonneg : ∀ p : ℝ × ℝ, 0 ≤ H_fn p := fun p => le_max_left 0 _
    have hH_Ψ : ∀ p : ℝ × ℝ, H_fn (Ψ p) = H_fn p ∧ s_fn (Ψ p) = σ_pop (H_fn p) (s_fn p) := by
      intro p
      refine ⟨?_, ?_⟩
      · dsimp [H_fn, Ψ]
        congr 2; congr 1; ring
      · dsimp [s_fn, Ψ]; ring
    have hH_Ψinv : ∀ q : ℝ × ℝ, H_fn (Ψ_inv q) = H_fn q ∧ s_fn (Ψ_inv q) = σ_inv (H_fn q) (s_fn q) := by
      intro q
      refine ⟨?_, ?_⟩
      · dsimp [H_fn, Ψ_inv]
        congr 2; congr 1; ring
      · dsimp [s_fn, Ψ_inv]; ring

    have hΨ_left : ∀ p : ℝ × ℝ, Ψ_inv (Ψ p) = p := by
      intro p
      obtain ⟨hH_eq, hs_eq⟩ := hH_Ψ p
      have hsinv : σ_inv (H_fn p) (σ_pop (H_fn p) (s_fn p)) = s_fn p :=
        (hσ_props (H_fn p) (hH_nonneg p)).1 (s_fn p)
      ext
      · change (Ψ p).1 + (1 / 2 : ℝ) * (σ_inv (H_fn (Ψ p)) (s_fn (Ψ p)) - s_fn (Ψ p)) = p.1
        rw [hH_eq, hs_eq, hsinv]
        dsimp [Ψ, s_fn]; ring
      · change (Ψ p).2 + (1 / 2 : ℝ) * (σ_inv (H_fn (Ψ p)) (s_fn (Ψ p)) - s_fn (Ψ p)) = p.2
        rw [hH_eq, hs_eq, hsinv]
        dsimp [Ψ, s_fn]; ring
    have hΨ_right : ∀ q : ℝ × ℝ, Ψ (Ψ_inv q) = q := by
      intro q
      obtain ⟨hH_eq, hs_eq⟩ := hH_Ψinv q
      have hspop : σ_pop (H_fn q) (σ_inv (H_fn q) (s_fn q)) = s_fn q :=
        (hσ_props (H_fn q) (hH_nonneg q)).2.1 (s_fn q)
      ext
      · change (Ψ_inv q).1 + (1 / 2 : ℝ) * (σ_pop (H_fn (Ψ_inv q)) (s_fn (Ψ_inv q)) - s_fn (Ψ_inv q)) = q.1
        rw [hH_eq, hs_eq, hspop]
        dsimp [Ψ_inv, s_fn]; ring
      · change (Ψ_inv q).2 + (1 / 2 : ℝ) * (σ_pop (H_fn (Ψ_inv q)) (s_fn (Ψ_inv q)) - s_fn (Ψ_inv q)) = q.2
        rw [hH_eq, hs_eq, hspop]
        dsimp [Ψ_inv, s_fn]; ring

    have hDiamondSq4 : ∀ (p : ℝ × ℝ) (s' : ℝ),
        p ∈ closedSquare2 4 →
        ((H_fn p = 0 ∨ s_fn p ≤ -(1 / 2 : ℝ) * H_fn p ∨ (3 / 2 : ℝ) * H_fn p ≤ s_fn p) → s' = s_fn p) →
        (-(1 / 2 : ℝ) * H_fn p ≤ s_fn p → s_fn p ≤ (3 / 2 : ℝ) * H_fn p →
          -(1 / 2 : ℝ) * H_fn p ≤ s' ∧ s' ≤ (3 / 2 : ℝ) * H_fn p) →
        (p.1 + (1 / 2 : ℝ) * (s' - s_fn p), p.2 + (1 / 2 : ℝ) * (s' - s_fn p)) ∈ closedSquare2 4 := by
      intro p s' hp hId hBnd
      rcases eq_or_lt_of_le (hH_nonneg p) with hH0 | hHpos
      · rw [hId (Or.inl hH0.symm), sub_self, mul_zero, add_zero, add_zero]
        exact hp
      · rcases le_total (s_fn p) (-(1 / 2 : ℝ) * H_fn p) with hsL | hsL
        · rw [hId (Or.inr (Or.inl hsL)), sub_self, mul_zero, add_zero, add_zero]
          exact hp
        · rcases le_total ((3 / 2 : ℝ) * H_fn p) (s_fn p) with hsR | hsR
          · rw [hId (Or.inr (Or.inr hsR)), sub_self, mul_zero, add_zero, add_zero]
            exact hp
          · obtain ⟨hs'_lo, hs'_hi⟩ := hBnd hsL hsR
            have hd_lt4 : |p.1 - p.2| < 4 := by
              by_contra hge
              have h0 : H_fn p = 0 := max_eq_left (by linarith : 4 - |p.1 - p.2| ≤ 0)
              linarith
            have hH_eq : H_fn p = 4 - |p.1 - p.2| :=
              max_eq_right (by linarith : 0 ≤ 4 - |p.1 - p.2|)
            rw [hH_eq] at hs'_lo hs'_hi
            have hd_abs : -( |p.1 - p.2| ) ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ |p.1 - p.2| :=
              abs_le.mp le_rfl
            have hd_nn : 0 ≤ |p.1 - p.2| := abs_nonneg _
            have h1_eq : p.1 + (1 / 2 : ℝ) * (s' - s_fn p) = (s' + (p.1 - p.2)) / 2 := by
              dsimp [s_fn]; ring
            have h2_eq : p.2 + (1 / 2 : ℝ) * (s' - s_fn p) = (s' - (p.1 - p.2)) / 2 := by
              dsimp [s_fn]; ring
            refine ⟨?_, ?_⟩
            · change |p.1 + (1 / 2 : ℝ) * (s' - s_fn p)| ≤ 4
              rw [h1_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
            · change |p.2 + (1 / 2 : ℝ) * (s' - s_fn p)| ≤ 4
              rw [h2_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩

    have hMaps_Ψ : Set.MapsTo Ψ (closedSquare2 4) (closedSquare2 4) := fun p hp =>
      hDiamondSq4 p (σ_pop (H_fn p) (s_fn p)) hp
        ((hσ_props (H_fn p) (hH_nonneg p)).2.2.1 (s_fn p))
        ((hσ_props (H_fn p) (hH_nonneg p)).2.2.2.2.1 (s_fn p))
    have hMaps_Ψinv : Set.MapsTo Ψ_inv (closedSquare2 4) (closedSquare2 4) := fun q hq =>
      hDiamondSq4 q (σ_inv (H_fn q) (s_fn q)) hq
        ((hσ_props (H_fn q) (hH_nonneg q)).2.2.2.1 (s_fn q))
        ((hσ_props (H_fn q) (hH_nonneg q)).2.2.2.2.2.1 (s_fn q))

    have hΨ_fix_cond : ∀ p : ℝ × ℝ,
        (H_fn p = 0 ∨ s_fn p ≤ -(1 / 2 : ℝ) * H_fn p ∨ (3 / 2 : ℝ) * H_fn p ≤ s_fn p) →
        Ψ p = p := by
      intro p hcond
      have hEq := (hσ_props (H_fn p) (hH_nonneg p)).2.2.1 (s_fn p) hcond
      dsimp [Ψ]; rw [hEq, sub_self, mul_zero, add_zero, add_zero]

    have hBdry_Ψ : ∀ p ∈ closedSquare2 4, max (|p.1|) (|p.2|) = 4 → Ψ p = p := by
      intro p hp hmax
      rcases abs_le.mp hp.1 with ⟨hp1_lo, hp1_hi⟩
      rcases abs_le.mp hp.2 with ⟨hp2_lo, hp2_hi⟩
      apply hΨ_fix_cond
      rcases hMaxAbsEq p.1 p.2 4 hp.1 hp.2 hmax with (hp1 | hp1) | (hp2 | hp2)
      · rcases le_total p.2 0 with h0 | h0
        · left
          have hge : 4 ≤ |p.1 - p.2| := by
            rw [abs_of_nonneg (by linarith : 0 ≤ p.1 - p.2)]; linarith
          exact max_eq_left (by linarith : 4 - |p.1 - p.2| ≤ 0)
        · right; right
          have habs : |p.1 - p.2| = 4 - p.2 := by
            rw [abs_of_nonneg (by linarith : 0 ≤ p.1 - p.2)]; linarith
          have hHeq : H_fn p = p.2 := by
            dsimp [H_fn]; rw [habs, max_eq_right (by linarith : 0 ≤ 4 - (4 - p.2))]; ring
          rw [hHeq]; dsimp [s_fn]; linarith
      · rcases le_total 0 p.2 with h0 | h0
        · left
          have hge : 4 ≤ |p.1 - p.2| := by
            rw [abs_of_nonpos (by linarith : p.1 - p.2 ≤ 0)]; linarith
          exact max_eq_left (by linarith : 4 - |p.1 - p.2| ≤ 0)
        · right; left
          have habs : |p.1 - p.2| = p.2 + 4 := by
            rw [abs_of_nonpos (by linarith : p.1 - p.2 ≤ 0)]; linarith
          have hHeq : H_fn p = -p.2 := by
            dsimp [H_fn]; rw [habs, max_eq_right (by linarith : 0 ≤ 4 - (p.2 + 4))]; ring
          rw [hHeq]; dsimp [s_fn]; linarith
      · rcases le_total p.1 0 with h0 | h0
        · left
          have hge : 4 ≤ |p.1 - p.2| := by
            rw [abs_of_nonpos (by linarith : p.1 - p.2 ≤ 0)]; linarith
          exact max_eq_left (by linarith : 4 - |p.1 - p.2| ≤ 0)
        · right; right
          have habs : |p.1 - p.2| = 4 - p.1 := by
            rw [abs_of_nonpos (by linarith : p.1 - p.2 ≤ 0)]; linarith
          have hHeq : H_fn p = p.1 := by
            dsimp [H_fn]; rw [habs, max_eq_right (by linarith : 0 ≤ 4 - (4 - p.1))]; ring
          rw [hHeq]; dsimp [s_fn]; linarith
      · rcases le_total 0 p.1 with h0 | h0
        · left
          have hge : 4 ≤ |p.1 - p.2| := by
            rw [abs_of_nonneg (by linarith : 0 ≤ p.1 - p.2)]; linarith
          exact max_eq_left (by linarith : 4 - |p.1 - p.2| ≤ 0)
        · right; left
          have habs : |p.1 - p.2| = p.1 + 4 := by
            rw [abs_of_nonneg (by linarith : 0 ≤ p.1 - p.2)]; linarith
          have hHeq : H_fn p = -p.1 := by
            dsimp [H_fn]; rw [habs, max_eq_right (by linarith : 0 ≤ 4 - (p.1 + 4))]; ring
          rw [hHeq]; dsimp [s_fn]; linarith

    have hPAHomeo_Ψ : IsPAHomeoSq4 Ψ Ψ_inv :=
      hTK_mk Ψ Ψ_inv hPA_Ψ1 hPA_Ψ2 hPA_Ψinv1 hPA_Ψinv2 hMaps_Ψ hMaps_Ψinv
        (fun p _ => hΨ_left p) (fun q _ => hΨ_right q) hBdry_Ψ

    have hBot_fix : ∀ x : ℝ, -2 ≤ x → x ≤ 2 → Ψ (x, -2) = (x, -2) := by
      intro x hx1 hx2
      apply hΨ_fix_cond
      right; left
      have habs : |x - (-2)| = x + 2 := by
        rw [abs_of_nonneg (by linarith : 0 ≤ x - (-2))]; ring
      have hHeq : H_fn (x, -2) = 2 - x := by
        dsimp [H_fn]; rw [habs, max_eq_right (by linarith : 0 ≤ 4 - (x + 2))]; ring
      rw [hHeq]; dsimp [s_fn]; linarith
    have hLeft_fix : ∀ y : ℝ, -2 ≤ y → y ≤ 2 → Ψ (-2, y) = (-2, y) := by
      intro y hy1 hy2
      apply hΨ_fix_cond
      right; left
      have habs : |-2 - y| = y + 2 := by
        rw [abs_of_nonpos (by linarith : -2 - y ≤ 0)]; ring
      have hHeq : H_fn (-2, y) = 2 - y := by
        dsimp [H_fn]; rw [habs, max_eq_right (by linarith : 0 ≤ 4 - (y + 2))]; ring
      rw [hHeq]; dsimp [s_fn]; linarith
    have hDiag_eval : ∀ x : ℝ, -2 ≤ x → x ≤ 2 →
        Ψ (x, -x) = (x + 2 - |x|, -x + 2 - |x|) := by
      intro x hx1 hx2
      have habs2 : |x - (-x)| = 2 * |x| := by
        rw [show x - (-x) = (2 : ℝ) * x by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hx_abs : |x| ≤ 2 := abs_le.mpr ⟨hx1, hx2⟩
      have hHeq : H_fn (x, -x) = 4 - 2 * |x| := by
        dsimp [H_fn]; rw [habs2]; exact max_eq_right (by linarith)
      have hs0 : s_fn (x, -x) = 0 := by dsimp [s_fn]; ring
      have hpop0 : σ_pop (H_fn (x, -x)) (s_fn (x, -x)) = 4 - 2 * |x| := by
        rw [hs0, (hσ_props _ (hH_nonneg _)).2.2.2.2.2.2, hHeq]
      dsimp [Ψ]
      rw [hpop0, hs0]
      ext <;> dsimp <;> ring

    refine ⟨Ψ, Ψ_inv, hPAHomeo_Ψ, ?_⟩
    rw [hEdge3 (-2, -2) (2, -2) (-2, 2)]
    ext q
    constructor
    · rintro ⟨p, (hp_bot | hp_diag) | hp_left, rfl⟩
      · rcases hp_bot with ⟨a, b, ha, hb, hab, rfl⟩
        have hp_eq : a • ((-2 : ℝ), (-2 : ℝ)) + b • ((2 : ℝ), (-2 : ℝ)) = (-2 * a + 2 * b, -2) := by
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          · ring
          · linarith
        rw [hp_eq, hBot_fix (-2 * a + 2 * b) (by linarith) (by linarith)]
        have habs1 : |-2 * a + 2 * b| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have habs2 : |(-2 : ℝ)| = 2 := by norm_num
        exact ⟨⟨by linarith, by norm_num⟩, by dsimp; rw [habs2, max_eq_right habs1]⟩
      · rcases hp_diag with ⟨a, b, ha, hb, hab, rfl⟩
        let x : ℝ := 2 * a - 2 * b
        have hp_eq : a • ((2 : ℝ), (-2 : ℝ)) + b • ((-2 : ℝ), (2 : ℝ)) = (x, -x) := by
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, x] <;> ring
        have hx_lo : -2 ≤ x := by dsimp [x]; linarith
        have hx_hi : x ≤ 2 := by dsimp [x]; linarith
        rw [hp_eq, hDiag_eval x hx_lo hx_hi]
        rcases le_total 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0]
          have h1 : |(x + 2 - x : ℝ)| = 2 := by ring_nf; norm_num
          have h2 : |(-x + 2 - x : ℝ)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, by dsimp; rw [h1, max_eq_left h2]⟩
        · rw [abs_of_nonpos hx0]
          have h1 : |(x + 2 - -x : ℝ)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          have h2 : |(-x + 2 - -x : ℝ)| = 2 := by ring_nf; norm_num
          exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, by dsimp; rw [h2, max_eq_right h1]⟩
      · rcases hp_left with ⟨a, b, ha, hb, hab, rfl⟩
        have hp_eq : a • ((-2 : ℝ), (2 : ℝ)) + b • ((-2 : ℝ), (-2 : ℝ)) = (-2, 2 * a - 2 * b) := by
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          · linarith
          · ring
        rw [hp_eq, hLeft_fix (2 * a - 2 * b) (by linarith) (by linarith)]
        have habs1 : |(-2 : ℝ)| = 2 := by norm_num
        have habs2 : |2 * a - 2 * b| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨⟨by norm_num, by linarith⟩, by dsimp; rw [habs1, max_eq_left habs2]⟩
    · rintro ⟨_, hmax2⟩
      have hq1_le2 : |q.1| ≤ 2 := by rw [← hmax2]; exact le_max_left _ _
      have hq2_le2 : |q.2| ≤ 2 := by rw [← hmax2]; exact le_max_right _ _
      rcases abs_le.mp hq1_le2 with ⟨hq1_lo, hq1_hi⟩
      rcases abs_le.mp hq2_le2 with ⟨hq2_lo, hq2_hi⟩
      rcases hMaxAbsEq q.1 q.2 2 hq1_le2 hq2_le2 hmax2 with (hq1 | hq1) | (hq2 | hq2)
      · let x : ℝ := 1 - q.2 / 2
        have hx0 : 0 ≤ x := by dsimp [x]; linarith
        have hx2 : x ≤ 2 := by dsimp [x]; linarith
        refine ⟨(x, -x), Or.inl (Or.inr ⟨(2 + x) / 4, (2 - x) / 4, by linarith, by linarith, by ring, ?_⟩), ?_⟩
        · ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
        · rw [hDiag_eval x (by linarith) hx2, abs_of_nonneg hx0]
          ext <;> dsimp [x] <;> linarith
      · refine ⟨q, Or.inr ⟨(2 + q.2) / 4, (2 - q.2) / 4, by linarith, by linarith, by ring, ?_⟩, ?_⟩
        · ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          · linarith
          · ring
        · rw [show q = (-2, q.2) from Prod.ext hq1 rfl, hLeft_fix q.2 hq2_lo hq2_hi]
      · let x : ℝ := q.1 / 2 - 1
        have hx_lo : -2 ≤ x := by dsimp [x]; linarith
        have hx0 : x ≤ 0 := by dsimp [x]; linarith
        refine ⟨(x, -x), Or.inl (Or.inr ⟨(2 + x) / 4, (2 - x) / 4, by linarith, by linarith, by ring, ?_⟩), ?_⟩
        · ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
        · rw [hDiag_eval x hx_lo (by linarith), abs_of_nonpos hx0]
          ext <;> dsimp [x] <;> linarith
      · refine ⟨q, Or.inl (Or.inl ⟨(2 - q.1) / 4, (2 + q.1) / 4, by linarith, by linarith, by ring, ?_⟩), ?_⟩
        · ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          · ring
          · linarith
        · rw [show q = (q.1, -2) from Prod.ext rfl hq2, hBot_fix q.1 hq1_lo hq1_hi]

  
  let CanMap : Set (ℝ × ℝ) → Set (ℝ × ℝ) → Prop := fun S₁ S₂ =>
    ∃ Φ Φ_inv : ℝ × ℝ → ℝ × ℝ, IsPAHomeoSq4 Φ Φ_inv ∧ Φ '' S₁ = S₂
  have hCanTrans : ∀ {S₁ S₂ S₃ : Set (ℝ × ℝ)},
      CanMap S₁ S₂ → CanMap S₂ S₃ → CanMap S₁ S₃ := by
    rintro S₁ S₂ S₃ ⟨Φ₁, Φ₁_inv, h₁, hImg₁⟩ ⟨Φ₂, Φ₂_inv, h₂, hImg₂⟩
    exact ⟨Φ₂ ∘ Φ₁, Φ₁_inv ∘ Φ₂_inv, hComp Φ₁ Φ₁_inv Φ₂ Φ₂_inv h₁ h₂,
      by rw [Set.image_comp, hImg₁, hImg₂]⟩

  have hScaleTri : ∀ (r₁ r₂ : ℝ) (X Y Z : ℝ × ℝ),
      0 < r₁ → r₁ < 4 → 0 < r₂ → r₂ < 4 →
      X ∈ closedSquare2 r₁ → Y ∈ closedSquare2 r₁ → Z ∈ closedSquare2 r₁ →
      CanMap (polyEdgeSet2D [X, Y, Z])
        (polyEdgeSet2D [((r₂ / r₁) * X.1, (r₂ / r₁) * X.2),
                        ((r₂ / r₁) * Y.1, (r₂ / r₁) * Y.2),
                        ((r₂ / r₁) * Z.1, (r₂ / r₁) * Z.2)]) := by
    intro r₁ r₂ X Y Z hr₁ hr₁4 hr₂ hr₂4 hX hY hZ
    obtain ⟨Φ, Φ_inv, hPA, hIn⟩ := hConcentricScale r₁ r₂ hr₁ hr₁4 hr₂ hr₂4
    refine ⟨Φ, Φ_inv, hPA, ?_⟩
    rw [hBoxAffTri r₁ r₁ (r₂ / r₁) 0 0 (r₂ / r₁) 0 0 Φ X Y Z hX hY hZ
      (fun p hp => by rw [hIn p hp]; ext <;> dsimp <;> ring),
      hIn X hX, hIn Y hY, hIn Z hZ]

  have hTransHTri : ∀ (d : ℝ) (X Y Z : ℝ × ℝ),
      |d| ≤ 1 →
      (|X.1| ≤ 1 ∧ |X.2| ≤ 2) → (|Y.1| ≤ 1 ∧ |Y.2| ≤ 2) → (|Z.1| ≤ 1 ∧ |Z.2| ≤ 2) →
      CanMap (polyEdgeSet2D [X, Y, Z])
        (polyEdgeSet2D [(X.1 + d, X.2), (Y.1 + d, Y.2), (Z.1 + d, Z.2)]) := by
    intro d X Y Z hd hX hY hZ
    obtain ⟨Φ, Φ_inv, hPA, hIn⟩ := (hShiftShear.1 d hd).1
    refine ⟨Φ, Φ_inv, hPA, ?_⟩
    rw [hBoxAffTri 1 2 1 0 0 1 d 0 Φ X Y Z hX hY hZ
      (fun p hp => by rw [hIn p hp]; ext <;> dsimp <;> ring),
      hIn X hX, hIn Y hY, hIn Z hZ]

  have hTransVTri : ∀ (d : ℝ) (X Y Z : ℝ × ℝ),
      |d| ≤ 1 →
      (|X.1| ≤ 2 ∧ |X.2| ≤ 1) → (|Y.1| ≤ 2 ∧ |Y.2| ≤ 1) → (|Z.1| ≤ 2 ∧ |Z.2| ≤ 1) →
      CanMap (polyEdgeSet2D [X, Y, Z])
        (polyEdgeSet2D [(X.1, X.2 + d), (Y.1, Y.2 + d), (Z.1, Z.2 + d)]) := by
    intro d X Y Z hd hX hY hZ
    obtain ⟨Φ, Φ_inv, hPA, hIn⟩ := (hShiftShear.1 d hd).2
    refine ⟨Φ, Φ_inv, hPA, ?_⟩
    rw [hBoxAffTri 2 1 1 0 0 1 0 d Φ X Y Z hX hY hZ
      (fun p hp => by rw [hIn p hp]; ext <;> dsimp <;> ring),
      hIn X hX, hIn Y hY, hIn Z hZ]

  have hShearHTri : ∀ (k : ℝ) (X Y Z : ℝ × ℝ),
      X ∈ closedSquare2 (1 / (|k| + 1)) →
      Y ∈ closedSquare2 (1 / (|k| + 1)) →
      Z ∈ closedSquare2 (1 / (|k| + 1)) →
      CanMap (polyEdgeSet2D [X, Y, Z])
        (polyEdgeSet2D [(X.1 + k * X.2, X.2), (Y.1 + k * Y.2, Y.2), (Z.1 + k * Z.2, Z.2)]) := by
    intro k X Y Z hX hY hZ
    obtain ⟨Φ, Φ_inv, hPA, hIn⟩ := (hShiftShear.2 k).1
    refine ⟨Φ, Φ_inv, hPA, ?_⟩
    rw [hBoxAffTri (1 / (|k| + 1)) (1 / (|k| + 1)) 1 k 0 1 0 0 Φ X Y Z hX hY hZ
      (fun p hp => by rw [hIn p hp]; ext <;> dsimp <;> ring),
      hIn X hX, hIn Y hY, hIn Z hZ]

  have hShearVTri : ∀ (k : ℝ) (X Y Z : ℝ × ℝ),
      X ∈ closedSquare2 (1 / (|k| + 1)) →
      Y ∈ closedSquare2 (1 / (|k| + 1)) →
      Z ∈ closedSquare2 (1 / (|k| + 1)) →
      CanMap (polyEdgeSet2D [X, Y, Z])
        (polyEdgeSet2D [(X.1, X.2 + k * X.1), (Y.1, Y.2 + k * Y.1), (Z.1, Z.2 + k * Z.1)]) := by
    intro k X Y Z hX hY hZ
    obtain ⟨Φ, Φ_inv, hPA, hIn⟩ := (hShiftShear.2 k).2
    refine ⟨Φ, Φ_inv, hPA, ?_⟩
    rw [hBoxAffTri (1 / (|k| + 1)) (1 / (|k| + 1)) 1 0 k 1 0 0 Φ X Y Z hX hY hZ
      (fun p hp => by rw [hIn p hp]; ext <;> dsimp <;> ring),
      hIn X hX, hIn Y hY, hIn Z hZ]

  
  let m₀ : ℝ := max (max (|A.1|) (|A.2|)) (max (max (|B.1|) (|B.2|)) (max (|C.1|) (|C.2|)))
  have hm₀_nn : 0 ≤ m₀ := le_trans (abs_nonneg A.1) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm₀_lt4 : m₀ < 4 :=
    max_lt (max_lt hA.1 hA.2) (max_lt (max_lt hB.1 hB.2) (max_lt hC.1 hC.2))
  let r₀ : ℝ := (4 + m₀) / 2
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt4 : r₀ < 4 := by dsimp [r₀]; linarith
  have hm₀_le_r₀ : m₀ ≤ r₀ := by dsimp [r₀]; linarith
  have hA_r₀ : A ∈ closedSquare2 r₀ :=
    ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm₀_le_r₀,
     le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm₀_le_r₀⟩
  have hB_r₀ : B ∈ closedSquare2 r₀ :=
    ⟨le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hm₀_le_r₀,
     le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hm₀_le_r₀⟩
  have hC_r₀ : C ∈ closedSquare2 r₀ :=
    ⟨le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm₀_le_r₀,
     le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm₀_le_r₀⟩
  let c₀ : ℝ := (1 / 2 : ℝ) / r₀
  have hc₀_pos : 0 < c₀ := div_pos (by norm_num) hr₀_pos
  have hc₀_mul : c₀ * r₀ = 1 / 2 := div_mul_cancel₀ (1 / 2) (ne_of_gt hr₀_pos)
  let A₁ : ℝ × ℝ := (c₀ * A.1, c₀ * A.2)
  let B₁ : ℝ × ℝ := (c₀ * B.1, c₀ * B.2)
  let C₁ : ℝ × ℝ := (c₀ * C.1, c₀ * C.2)
  have hStep1 : CanMap (polyEdgeSet2D [A, B, C]) (polyEdgeSet2D [A₁, B₁, C₁]) :=
    hScaleTri r₀ (1 / 2) A B C hr₀_pos hr₀_lt4 (by norm_num) (by norm_num) hA_r₀ hB_r₀ hC_r₀
  have hBnd_half : ∀ p : ℝ × ℝ, p ∈ closedSquare2 r₀ →
      |c₀ * p.1| ≤ 1 / 2 ∧ |c₀ * p.2| ≤ 1 / 2 := by
    intro p hp
    refine ⟨?_, ?_⟩
    · rw [abs_mul, abs_of_pos hc₀_pos]
      calc c₀ * |p.1| ≤ c₀ * r₀ := mul_le_mul_of_nonneg_left hp.1 (le_of_lt hc₀_pos)
        _ = 1 / 2 := hc₀_mul
    · rw [abs_mul, abs_of_pos hc₀_pos]
      calc c₀ * |p.2| ≤ c₀ * r₀ := mul_le_mul_of_nonneg_left hp.2 (le_of_lt hc₀_pos)
        _ = 1 / 2 := hc₀_mul
  have hA₁ : |A₁.1| ≤ 1 / 2 ∧ |A₁.2| ≤ 1 / 2 := hBnd_half A hA_r₀
  have hB₁ : |B₁.1| ≤ 1 / 2 ∧ |B₁.2| ≤ 1 / 2 := hBnd_half B hB_r₀
  have hC₁ : |C₁.1| ≤ 1 / 2 ∧ |C₁.2| ≤ 1 / 2 := hBnd_half C hC_r₀

  
  have hStep2a : CanMap (polyEdgeSet2D [A₁, B₁, C₁])
      (polyEdgeSet2D [(0, A₁.2), (B₁.1 - A₁.1, B₁.2), (C₁.1 - A₁.1, C₁.2)]) := by
    have h := hTransHTri (-A₁.1) A₁ B₁ C₁
      (by rw [abs_neg]; linarith [hA₁.1])
      ⟨by linarith [hA₁.1], by linarith [hA₁.2]⟩
      ⟨by linarith [hB₁.1], by linarith [hB₁.2]⟩
      ⟨by linarith [hC₁.1], by linarith [hC₁.2]⟩
    simpa [sub_eq_add_neg] using h
  let u₀ : ℝ × ℝ := (B₁.1 - A₁.1, B₁.2 - A₁.2)
  let v₀ : ℝ × ℝ := (C₁.1 - A₁.1, C₁.2 - A₁.2)
  have hu₀_1 : |u₀.1| ≤ 1 ∧ |u₀.2| ≤ 1 :=
    ⟨le_trans (abs_sub _ _) (by linarith [hB₁.1, hA₁.1]),
     le_trans (abs_sub _ _) (by linarith [hB₁.2, hA₁.2])⟩
  have hv₀_1 : |v₀.1| ≤ 1 ∧ |v₀.2| ≤ 1 :=
    ⟨le_trans (abs_sub _ _) (by linarith [hC₁.1, hA₁.1]),
     le_trans (abs_sub _ _) (by linarith [hC₁.2, hA₁.2])⟩
  have hStep2b : CanMap (polyEdgeSet2D [(0, A₁.2), (B₁.1 - A₁.1, B₁.2), (C₁.1 - A₁.1, C₁.2)])
      (polyEdgeSet2D [(0, 0), u₀, v₀]) := by
    have h := hTransVTri (-A₁.2) (0, A₁.2) (B₁.1 - A₁.1, B₁.2) (C₁.1 - A₁.1, C₁.2)
      (by rw [abs_neg]; linarith [hA₁.2])
      ⟨by norm_num, by linarith [hA₁.2]⟩
      ⟨by linarith [hu₀_1.1], by linarith [hB₁.2]⟩
      ⟨by linarith [hv₀_1.1], by linarith [hC₁.2]⟩
    simpa [u₀, v₀, sub_eq_add_neg] using h

  
  let u : ℝ × ℝ := ((1 / 4 : ℝ) * u₀.1, (1 / 4 : ℝ) * u₀.2)
  let v : ℝ × ℝ := ((1 / 4 : ℝ) * v₀.1, (1 / 4 : ℝ) * v₀.2)
  have hStep3 : CanMap (polyEdgeSet2D [(0, 0), u₀, v₀]) (polyEdgeSet2D [(0, 0), u, v]) := by
    have h := hScaleTri 1 (1 / 4) (0, 0) u₀ v₀
      zero_lt_one (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ hu₀_1 hv₀_1
    simpa [u, v] using h
  have hu_14 : |u.1| ≤ 1 / 4 ∧ |u.2| ≤ 1 / 4 := by
    refine ⟨?_, ?_⟩ <;> dsimp [u] <;> rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    · linarith [hu₀_1.1]
    · linarith [hu₀_1.2]
  have hv_14 : |v.1| ≤ 1 / 4 ∧ |v.2| ≤ 1 / 4 := by
    refine ⟨?_, ?_⟩ <;> dsimp [v] <;> rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    · linarith [hv₀_1.1]
    · linarith [hv₀_1.2]
  let Δ : ℝ := det2D u v
  have hΔ_eq : Δ = (c₀ ^ 2 / 16) * det2D (B - A) (C - A) := by
    dsimp [Δ, det2D, u, v, u₀, v₀, A₁, B₁, C₁]; ring
  have hΔ_pos : 0 < Δ := by
    rw [hΔ_eq]
    exact mul_pos (div_pos (pow_pos hc₀_pos 2) (by norm_num)) hDet
  have hΔ_le : Δ ≤ 1 / 8 := by
    have h1 : |u.1 * v.2| ≤ 1 / 16 := by
      rw [abs_mul]
      calc |u.1| * |v.2| ≤ (1 / 4) * (1 / 4) :=
            mul_le_mul hu_14.1 hv_14.2 (abs_nonneg _) (by norm_num)
        _ = 1 / 16 := by norm_num
    have h2 : |u.2 * v.1| ≤ 1 / 16 := by
      rw [abs_mul]
      calc |u.2| * |v.1| ≤ (1 / 4) * (1 / 4) :=
            mul_le_mul hu_14.2 hv_14.1 (abs_nonneg _) (by norm_num)
        _ = 1 / 16 := by norm_num
    have h1' : u.1 * v.2 ≤ 1 / 16 := le_trans (le_abs_self _) h1
    have h2' : -(1 / 16 : ℝ) ≤ u.2 * v.1 := (abs_le.mp h2).1
    dsimp [Δ, det2D]; linarith
  let σ : ℝ := Real.sqrt Δ
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hΔ_pos
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
  have hσ_sq : σ * σ = Δ := Real.mul_self_sqrt (le_of_lt hΔ_pos)
  have hσ_lt : σ < 1 / 2 := by nlinarith

  
  let a : ℝ := v.2 / σ
  let b : ℝ := -v.1 / σ
  let c : ℝ := -u.2 / σ
  let d : ℝ := u.1 / σ
  have had_bc : a * d - b * c = 1 := by
    dsimp [a, b, c, d]
    field_simp [hσ_ne]
    have hdet : v.2 * u.1 - -v.1 * -u.2 = Δ := by dsimp [Δ, det2D]; ring
    nlinarith [hdet, hσ_sq]
  have hMu : a * u.1 + b * u.2 = σ ∧ c * u.1 + d * u.2 = 0 := by
    refine ⟨?_, ?_⟩
    · dsimp [a, b]; field_simp [hσ_ne]
      have hdet : v.2 * u.1 + -v.1 * u.2 = Δ := by dsimp [Δ, det2D]; ring
      nlinarith [hdet, hσ_sq]
    · dsimp [c, d]; field_simp [hσ_ne]; ring
  have hMv : a * v.1 + b * v.2 = 0 ∧ c * v.1 + d * v.2 = σ := by
    refine ⟨?_, ?_⟩
    · dsimp [a, b]; field_simp [hσ_ne]; ring
    · dsimp [c, d]; field_simp [hσ_ne]
      have hdet : -u.2 * v.1 + u.1 * v.2 = Δ := by dsimp [Δ, det2D]; ring
      nlinarith [hdet, hσ_sq]

  have hSL2_factor : ∃ k₁ k₂ k₃ k₄ : ℝ, ∀ x y : ℝ,
      let x₁ := x + k₃ * y
      let y₂ := y + k₂ * x₁
      let x₃ := x₁ + k₁ * y₂
      let y₄ := y₂ + k₄ * x₃
      x₃ = a * x + b * y ∧ y₄ = c * x + d * y := by
    by_cases hc : c = 0
    · have had1 : a * d = 1 := by rw [hc, mul_zero, sub_zero] at had_bc; exact had_bc
      have ha_ne : a ≠ 0 := fun ha0 => by rw [ha0, zero_mul] at had1; norm_num at had1
      have hna_ne : -a ≠ 0 := neg_ne_zero.mpr ha_ne
      refine ⟨(a - 1) / (-a), -a, (d - b - 1) / (-a), 1, ?_⟩
      intro x y
      have hy₂ : y + -a * (x + (d - b - 1) / -a * y) = -a * x + (d - b) * y := by
        field_simp [hna_ne]; ring
      have hx₃ : x + (d - b - 1) / -a * y + (a - 1) / -a * (-a * x + (d - b) * y) = a * x + b * y := by
        apply mul_left_cancel₀ hna_ne
        calc -a * (x + (d - b - 1) / -a * y + (a - 1) / -a * (-a * x + (d - b) * y))
            = -a * x + -a * ((d - b - 1) / -a) * y + -a * ((a - 1) / -a) * (-a * x + (d - b) * y) := by ring
          _ = -a * x + (d - b - 1) * y + (a - 1) * (-a * x + (d - b) * y) := by
              rw [mul_div_cancel₀ _ hna_ne, mul_div_cancel₀ _ hna_ne]
          _ = -a ^ 2 * x + (a * d - 1 - a * b) * y := by ring
          _ = -a * (a * x + b * y) := by rw [had1]; ring
      refine ⟨?_, ?_⟩
      · rw [hy₂, hx₃]
      · rw [hy₂, hx₃, hc]; ring
    · refine ⟨(a - 1) / c, c, (d - 1) / c, 0, ?_⟩
      intro x y
      have hy₂ : y + c * (x + (d - 1) / c * y) = c * x + d * y := by
        calc y + c * (x + (d - 1) / c * y)
            = y + c * x + c * ((d - 1) / c) * y := by ring
          _ = y + c * x + (d - 1) * y := by rw [mul_div_cancel₀ _ hc]
          _ = c * x + d * y := by ring
      have hx₃ : x + (d - 1) / c * y + (a - 1) / c * (c * x + d * y) = a * x + b * y := by
        apply mul_left_cancel₀ hc
        calc c * (x + (d - 1) / c * y + (a - 1) / c * (c * x + d * y))
            = c * x + c * ((d - 1) / c) * y + c * ((a - 1) / c) * (c * x + d * y) := by ring
          _ = c * x + (d - 1) * y + (a - 1) * (c * x + d * y) := by
              rw [mul_div_cancel₀ _ hc, mul_div_cancel₀ _ hc]
          _ = a * c * x + (a * d - 1) * y := by ring
          _ = c * (a * x + b * y) := by
              have hbc : a * d - 1 = b * c := by linarith [had_bc]
              rw [hbc]; ring
      refine ⟨?_, ?_⟩
      · rw [hy₂, hx₃]
      · rw [hy₂, zero_mul, add_zero]

  obtain ⟨k₁, k₂, k₃, k₄, hSL2_eq⟩ := hSL2_factor
  let K_max : ℝ := max (max (|k₁|) (|k₂|)) (max (|k₃|) (|k₄|))
  have hK_nn : 0 ≤ K_max := le_trans (abs_nonneg k₁) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hk₁_le : |k₁| ≤ K_max := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk₂_le : |k₂| ≤ K_max := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk₃_le : |k₃| ≤ K_max := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk₄_le : |k₄| ≤ K_max := le_trans (le_max_right _ _) (le_max_right _ _)
  let M_bnd : ℝ := K_max + 1
  have hM_ge1 : 1 ≤ M_bnd := by dsimp [M_bnd]; linarith
  have hM_pos : 0 < M_bnd := by linarith
  let r_tiny : ℝ := 1 / (2 * M_bnd ^ 5)
  have hM5_ge1 : 1 ≤ M_bnd ^ 5 := one_le_pow₀ hM_ge1
  have hr_tiny_pos : 0 < r_tiny := div_pos zero_lt_one (by linarith)
  have hr_tiny_le : r_tiny ≤ 1 / 2 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)

  have hShearBoxSub : ∀ (R_cur k : ℝ), 0 ≤ R_cur → |k| ≤ K_max → R_cur * M_bnd ≤ 1 →
      ∀ p : ℝ × ℝ, p ∈ closedSquare2 R_cur →
        p ∈ closedSquare2 (1 / (|k| + 1)) ∧
        (p.1 + k * p.2, p.2) ∈ closedSquare2 (M_bnd * R_cur) ∧
        (p.1, p.2 + k * p.1) ∈ closedSquare2 (M_bnd * R_cur) := by
    intro R_cur k hR_nn hk_le hRM p hp
    have hk1_pos : 0 < |k| + 1 := by linarith [abs_nonneg k]
    have hR_le_inv : R_cur ≤ 1 / (|k| + 1) := by
      rw [le_div_iff₀ hk1_pos]
      have h1 : |k| + 1 ≤ M_bnd := by dsimp [M_bnd]; linarith
      calc R_cur * (|k| + 1) ≤ R_cur * M_bnd := mul_le_mul_of_nonneg_left h1 hR_nn
        _ ≤ 1 := hRM
    have hSh1 : |p.1 + k * p.2| ≤ M_bnd * R_cur := by
      calc |p.1 + k * p.2|
          ≤ |p.1| + |k * p.2| := abs_add_le _ _
        _ = |p.1| + |k| * |p.2| := by rw [abs_mul]
        _ ≤ R_cur + K_max * R_cur :=
            add_le_add hp.1 (mul_le_mul hk_le hp.2 (abs_nonneg _) hK_nn)
        _ = M_bnd * R_cur := by dsimp [M_bnd]; ring
    have hSh2 : |p.2 + k * p.1| ≤ M_bnd * R_cur := by
      calc |p.2 + k * p.1|
          ≤ |p.2| + |k * p.1| := abs_add_le _ _
        _ = |p.2| + |k| * |p.1| := by rw [abs_mul]
        _ ≤ R_cur + K_max * R_cur :=
            add_le_add hp.2 (mul_le_mul hk_le hp.1 (abs_nonneg _) hK_nn)
        _ = M_bnd * R_cur := by dsimp [M_bnd]; ring
    have hR_le_MR : R_cur ≤ M_bnd * R_cur := le_mul_of_one_le_left hR_nn hM_ge1
    exact ⟨⟨le_trans hp.1 hR_le_inv, le_trans hp.2 hR_le_inv⟩,
           ⟨hSh1, le_trans hp.2 hR_le_MR⟩,
           ⟨le_trans hp.1 hR_le_MR, hSh2⟩⟩

  have hRM0 : r_tiny * M_bnd ≤ 1 := by
    have hge : 1 ≤ 2 * M_bnd ^ 4 := by
      have h4 : 1 ≤ M_bnd ^ 4 := one_le_pow₀ hM_ge1
      linarith
    have hEq : r_tiny * M_bnd = 1 / (2 * M_bnd ^ 4) := by
      dsimp [r_tiny]; field_simp [ne_of_gt hM_pos]
    rw [hEq]; exact (div_le_one (by linarith)).mpr hge
  have hRM1 : (M_bnd * r_tiny) * M_bnd ≤ 1 := by
    have hge : 1 ≤ 2 * M_bnd ^ 3 := by
      have h3 : 1 ≤ M_bnd ^ 3 := one_le_pow₀ hM_ge1
      linarith
    have hEq : (M_bnd * r_tiny) * M_bnd = 1 / (2 * M_bnd ^ 3) := by
      dsimp [r_tiny]; field_simp [ne_of_gt hM_pos]
    rw [hEq]; exact (div_le_one (by linarith)).mpr hge
  have hRM2 : (M_bnd * (M_bnd * r_tiny)) * M_bnd ≤ 1 := by
    have hge : 1 ≤ 2 * M_bnd ^ 2 := by
      have h2 : 1 ≤ M_bnd ^ 2 := one_le_pow₀ hM_ge1
      linarith
    have hEq : (M_bnd * (M_bnd * r_tiny)) * M_bnd = 1 / (2 * M_bnd ^ 2) := by
      dsimp [r_tiny]; field_simp [ne_of_gt hM_pos]
    rw [hEq]; exact (div_le_one (by linarith)).mpr hge
  have hRM3 : (M_bnd * (M_bnd * (M_bnd * r_tiny))) * M_bnd ≤ 1 := by
    have hEq : (M_bnd * (M_bnd * (M_bnd * r_tiny))) * M_bnd = 1 / (2 * M_bnd) := by
      dsimp [r_tiny]; field_simp [ne_of_gt hM_pos]
    rw [hEq]; exact (div_le_one (by linarith)).mpr (by linarith)

  let u_t0 : ℝ × ℝ := (2 * r_tiny * u.1, 2 * r_tiny * u.2)
  let v_t0 : ℝ × ℝ := (2 * r_tiny * v.1, 2 * r_tiny * v.2)
  have hStep4_0 : CanMap (polyEdgeSet2D [(0, 0), u, v]) (polyEdgeSet2D [(0, 0), u_t0, v_t0]) := by
    have h := hScaleTri (1 / 2) r_tiny (0, 0) u v
      (by norm_num) (by norm_num) hr_tiny_pos (by linarith)
      ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hu_14.1], by linarith [hu_14.2]⟩
      ⟨by linarith [hv_14.1], by linarith [hv_14.2]⟩
    have hEq0 : ((r_tiny / (1 / 2 : ℝ)) * (0 : ℝ), (r_tiny / (1 / 2 : ℝ)) * (0 : ℝ)) = (0, 0) := by
      ext <;> dsimp <;> ring
    have hEqU : ((r_tiny / (1 / 2 : ℝ)) * u.1, (r_tiny / (1 / 2 : ℝ)) * u.2) = u_t0 := by
      ext <;> dsimp [u_t0] <;> ring
    have hEqV : ((r_tiny / (1 / 2 : ℝ)) * v.1, (r_tiny / (1 / 2 : ℝ)) * v.2) = v_t0 := by
      ext <;> dsimp [v_t0] <;> ring
    rw [hEq0, hEqU, hEqV] at h
    exact h
  have h0_t0 : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 r_tiny :=
    ⟨by simpa using le_of_lt hr_tiny_pos, by simpa using le_of_lt hr_tiny_pos⟩
  have hu_t0 : u_t0 ∈ closedSquare2 r_tiny := by
    refine ⟨?_, ?_⟩ <;> dsimp [u_t0] <;> rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * r_tiny)]
    · calc 2 * r_tiny * |u.1| ≤ 2 * r_tiny * (1 / 4) :=
            mul_le_mul_of_nonneg_left hu_14.1 (by linarith)
        _ ≤ r_tiny := by linarith
    · calc 2 * r_tiny * |u.2| ≤ 2 * r_tiny * (1 / 4) :=
            mul_le_mul_of_nonneg_left hu_14.2 (by linarith)
        _ ≤ r_tiny := by linarith
  have hv_t0 : v_t0 ∈ closedSquare2 r_tiny := by
    refine ⟨?_, ?_⟩ <;> dsimp [v_t0] <;> rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * r_tiny)]
    · calc 2 * r_tiny * |v.1| ≤ 2 * r_tiny * (1 / 4) :=
            mul_le_mul_of_nonneg_left hv_14.1 (by linarith)
        _ ≤ r_tiny := by linarith
    · calc 2 * r_tiny * |v.2| ≤ 2 * r_tiny * (1 / 4) :=
            mul_le_mul_of_nonneg_left hv_14.2 (by linarith)
        _ ≤ r_tiny := by linarith

  let u_t1 : ℝ × ℝ := (u_t0.1 + k₃ * u_t0.2, u_t0.2)
  let v_t1 : ℝ × ℝ := (v_t0.1 + k₃ * v_t0.2, v_t0.2)
  have hB0_0 := hShearBoxSub r_tiny k₃ (le_of_lt hr_tiny_pos) hk₃_le hRM0 (0, 0) h0_t0
  have hB0_u := hShearBoxSub r_tiny k₃ (le_of_lt hr_tiny_pos) hk₃_le hRM0 u_t0 hu_t0
  have hB0_v := hShearBoxSub r_tiny k₃ (le_of_lt hr_tiny_pos) hk₃_le hRM0 v_t0 hv_t0
  have hStep4_1 : CanMap (polyEdgeSet2D [(0, 0), u_t0, v_t0]) (polyEdgeSet2D [(0, 0), u_t1, v_t1]) := by
    simpa [u_t1, v_t1] using hShearHTri k₃ (0, 0) u_t0 v_t0 hB0_0.1 hB0_u.1 hB0_v.1

  let R₁ : ℝ := M_bnd * r_tiny
  have hR₁_nn : 0 ≤ R₁ := mul_nonneg (le_of_lt hM_pos) (le_of_lt hr_tiny_pos)
  have h0_t1 : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 R₁ := ⟨by simpa using hR₁_nn, by simpa using hR₁_nn⟩
  let u_t2 : ℝ × ℝ := (u_t1.1, u_t1.2 + k₂ * u_t1.1)
  let v_t2 : ℝ × ℝ := (v_t1.1, v_t1.2 + k₂ * v_t1.1)
  have hB1_0 := hShearBoxSub R₁ k₂ hR₁_nn hk₂_le hRM1 (0, 0) h0_t1
  have hB1_u := hShearBoxSub R₁ k₂ hR₁_nn hk₂_le hRM1 u_t1 hB0_u.2.1
  have hB1_v := hShearBoxSub R₁ k₂ hR₁_nn hk₂_le hRM1 v_t1 hB0_v.2.1
  have hStep4_2 : CanMap (polyEdgeSet2D [(0, 0), u_t1, v_t1]) (polyEdgeSet2D [(0, 0), u_t2, v_t2]) := by
    simpa [u_t2, v_t2] using hShearVTri k₂ (0, 0) u_t1 v_t1 hB1_0.1 hB1_u.1 hB1_v.1

  let R₂ : ℝ := M_bnd * R₁
  have hR₂_nn : 0 ≤ R₂ := mul_nonneg (le_of_lt hM_pos) hR₁_nn
  have h0_t2 : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 R₂ := ⟨by simpa using hR₂_nn, by simpa using hR₂_nn⟩
  let u_t3 : ℝ × ℝ := (u_t2.1 + k₁ * u_t2.2, u_t2.2)
  let v_t3 : ℝ × ℝ := (v_t2.1 + k₁ * v_t2.2, v_t2.2)
  have hB2_0 := hShearBoxSub R₂ k₁ hR₂_nn hk₁_le hRM2 (0, 0) h0_t2
  have hB2_u := hShearBoxSub R₂ k₁ hR₂_nn hk₁_le hRM2 u_t2 hB1_u.2.2
  have hB2_v := hShearBoxSub R₂ k₁ hR₂_nn hk₁_le hRM2 v_t2 hB1_v.2.2
  have hStep4_3 : CanMap (polyEdgeSet2D [(0, 0), u_t2, v_t2]) (polyEdgeSet2D [(0, 0), u_t3, v_t3]) := by
    simpa [u_t3, v_t3] using hShearHTri k₁ (0, 0) u_t2 v_t2 hB2_0.1 hB2_u.1 hB2_v.1

  let R₃ : ℝ := M_bnd * R₂
  have hR₃_nn : 0 ≤ R₃ := mul_nonneg (le_of_lt hM_pos) hR₂_nn
  have h0_t3 : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 R₃ := ⟨by simpa using hR₃_nn, by simpa using hR₃_nn⟩
  let r_out : ℝ := 2 * r_tiny * σ
  have hB3_0 := hShearBoxSub R₃ k₄ hR₃_nn hk₄_le hRM3 (0, 0) h0_t3
  have hB3_u := hShearBoxSub R₃ k₄ hR₃_nn hk₄_le hRM3 u_t3 hB2_u.2.1
  have hB3_v := hShearBoxSub R₃ k₄ hR₃_nn hk₄_le hRM3 v_t3 hB2_v.2.1
  have hu_t4_eq : (u_t3.1, u_t3.2 + k₄ * u_t3.1) = (r_out, 0) := by
    obtain ⟨hx₃, hy₄⟩ := hSL2_eq u_t0.1 u_t0.2
    ext
    · change u_t3.1 = 2 * r_tiny * σ
      dsimp [u_t3, u_t2, u_t1]
      rw [hx₃]; dsimp [u_t0]
      calc a * (2 * r_tiny * u.1) + b * (2 * r_tiny * u.2)
          = 2 * r_tiny * (a * u.1 + b * u.2) := by ring
        _ = 2 * r_tiny * σ := by rw [hMu.1]
    · change u_t3.2 + k₄ * u_t3.1 = 0
      dsimp [u_t3, u_t2, u_t1]
      rw [hy₄]; dsimp [u_t0]
      calc c * (2 * r_tiny * u.1) + d * (2 * r_tiny * u.2)
          = 2 * r_tiny * (c * u.1 + d * u.2) := by ring
        _ = 0 := by rw [hMu.2, mul_zero]
  have hv_t4_eq : (v_t3.1, v_t3.2 + k₄ * v_t3.1) = (0, r_out) := by
    obtain ⟨hx₃, hy₄⟩ := hSL2_eq v_t0.1 v_t0.2
    ext
    · change v_t3.1 = 0
      dsimp [v_t3, v_t2, v_t1]
      rw [hx₃]; dsimp [v_t0]
      calc a * (2 * r_tiny * v.1) + b * (2 * r_tiny * v.2)
          = 2 * r_tiny * (a * v.1 + b * v.2) := by ring
        _ = 0 := by rw [hMv.1, mul_zero]
    · change v_t3.2 + k₄ * v_t3.1 = 2 * r_tiny * σ
      dsimp [v_t3, v_t2, v_t1]
      rw [hy₄]; dsimp [v_t0]
      calc c * (2 * r_tiny * v.1) + d * (2 * r_tiny * v.2)
          = 2 * r_tiny * (c * v.1 + d * v.2) := by ring
        _ = 2 * r_tiny * σ := by rw [hMv.2]
  have hStep4_4 : CanMap (polyEdgeSet2D [(0, 0), u_t3, v_t3])
      (polyEdgeSet2D [(0, 0), (r_out, 0), (0, r_out)]) := by
    have h := hShearVTri k₄ (0, 0) u_t3 v_t3 hB3_0.1 hB3_u.1 hB3_v.1
    rw [hu_t4_eq, hv_t4_eq] at h
    simpa using h

  
  have hr_out_pos : 0 < r_out := mul_pos (by linarith) hσ_pos
  have hr_out_lt4 : r_out < 4 := by
    have h2r : 2 * r_tiny ≤ 1 := by linarith [hr_tiny_le]
    nlinarith [hσ_lt]
  have hStep5_1 : CanMap (polyEdgeSet2D [(0, 0), (r_out, 0), (0, r_out)])
      (polyEdgeSet2D [(0, 0), (1, 0), (0, 1)]) := by
    have h := hScaleTri r_out 1 (0, 0) (r_out, 0) (0, r_out)
      hr_out_pos hr_out_lt4 zero_lt_one (by norm_num)
      ⟨by simpa using le_of_lt hr_out_pos, by simpa using le_of_lt hr_out_pos⟩
      ⟨by simp [abs_of_pos hr_out_pos], by simpa using le_of_lt hr_out_pos⟩
      ⟨by simpa using le_of_lt hr_out_pos, by simp [abs_of_pos hr_out_pos]⟩
    have hEq0 : ((1 / r_out) * (0 : ℝ), (1 / r_out) * (0 : ℝ)) = (0, 0) := by
      ext <;> dsimp <;> ring
    have hEq1 : ((1 / r_out) * r_out, (1 / r_out) * (0 : ℝ)) = (1, 0) := by
      ext <;> dsimp
      · exact one_div_mul_cancel (ne_of_gt hr_out_pos)
      · ring
    have hEq2 : ((1 / r_out) * (0 : ℝ), (1 / r_out) * r_out) = (0, 1) := by
      ext <;> dsimp
      · ring
      · exact one_div_mul_cancel (ne_of_gt hr_out_pos)
    rw [hEq0, hEq1, hEq2] at h
    exact h
  have hStep5_2 : CanMap (polyEdgeSet2D [(0, 0), (1, 0), (0, 1)])
      (polyEdgeSet2D [(-1 / 2, 0), (1 / 2, 0), (-1 / 2, 1)]) := by
    have h := hTransHTri (-1 / 2) (0, 0) (1, 0) (0, 1)
      (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    norm_num at h ⊢
    exact h
  have hStep5_3 : CanMap (polyEdgeSet2D [(-1 / 2, 0), (1 / 2, 0), (-1 / 2, 1)])
      (polyEdgeSet2D [(-1 / 2, -1 / 2), (1 / 2, -1 / 2), (-1 / 2, 1 / 2)]) := by
    have h := hTransVTri (-1 / 2) (-1 / 2, 0) (1 / 2, 0) (-1 / 2, 1)
      (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    norm_num at h ⊢
    exact h
  have hStep5_4 : CanMap (polyEdgeSet2D [(-1 / 2, -1 / 2), (1 / 2, -1 / 2), (-1 / 2, 1 / 2)])
      (polyEdgeSet2D [(-2, -2), (2, -2), (-2, 2)]) := by
    have h := hScaleTri (1 / 2) 2 (-1 / 2, -1 / 2) (1 / 2, -1 / 2) (-1 / 2, 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    norm_num at h ⊢
    exact h

  exact hCanTrans hStep1 (hCanTrans hStep2a (hCanTrans hStep2b (hCanTrans hStep3
    (hCanTrans hStep4_0 (hCanTrans hStep4_1 (hCanTrans hStep4_2 (hCanTrans hStep4_3
    (hCanTrans hStep4_4 (hCanTrans hStep5_1 (hCanTrans hStep5_2 (hCanTrans hStep5_3
    (hCanTrans hStep5_4 hCornerPop))))))))))))


theorem ambient_pl_schoenflies_square4 (Q : List (ℝ × ℝ))
    (hSimp : IsSimplePoly2D Q)
    (hInSq : ∀ q ∈ Q, |q.1| < 4 ∧ |q.2| < 4) :
    ∃ Φ₂ Φ₂_inv : ℝ × ℝ → ℝ × ℝ,
      IsPAHomeoSq4 Φ₂ Φ₂_inv ∧
      Φ₂ '' polyEdgeSet2D Q = {p : ℝ × ℝ | p ∈ closedSquare2 4 ∧ max (|p.1|) (|p.2|) = 2} :=
by
  have hEdge3 : ∀ A B C : ℝ × ℝ,
      polyEdgeSet2D [A, B, C] = segment ℝ A B ∪ segment ℝ B C ∪ segment ℝ C A := by
    intro A B C
    ext p
    simp only [polyEdgeSet2D, Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨⟨k, hk⟩, hp⟩
      have hk3 : k < 3 := by simpa using hk
      rcases k with _ | _ | _ | k
      · exact Or.inl (Or.inl (by simpa using hp))
      · exact Or.inl (Or.inr (by simpa using hp))
      · exact Or.inr (by simpa using hp)
      · omega
    · rintro ((hp | hp) | hp)
      · exact ⟨⟨0, by simp⟩, by simpa using hp⟩
      · exact ⟨⟨1, by simp⟩, by simpa using hp⟩
      · exact ⟨⟨2, by simp⟩, by simpa using hp⟩
  have hSwap3 : ∀ A B C : ℝ × ℝ,
      polyEdgeSet2D [A, B, C] = polyEdgeSet2D [A, C, B] := by
    intro A B C
    rw [hEdge3 A B C, hEdge3 A C B,
        segment_symm ℝ A C, segment_symm ℝ C B, segment_symm ℝ B A]
    ext p
    simp only [Set.mem_union]
    tauto
  have hTriDet : ∀ {A B C : ℝ × ℝ},
      IsSimplePoly2D [A, B, C] → det2D (B - A) (C - A) ≠ 0 := by
    intro A B C hS hDet0
    obtain ⟨_, hNeAdj, hInterAdj, _⟩ := hS
    have hAB : A ≠ B := by simpa using hNeAdj ⟨0, by simp⟩
    have hBC : B ≠ C := by simpa using hNeAdj ⟨1, by simp⟩
    have hCA : C ≠ A := by simpa using hNeAdj ⟨2, by simp⟩
    have hI0 : segment ℝ A B ∩ segment ℝ B C ⊆ {B} := by simpa using hInterAdj ⟨0, by simp⟩
    have hI2 : segment ℝ C A ∩ segment ℝ A B ⊆ {A} := by simpa using hInterAdj ⟨2, by simp⟩
    have hCross : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) = 0 := hDet0
    have hCol : ∃ t : ℝ, C = (1 - t) • A + t • B := by
      by_cases h1 : B.1 - A.1 = 0
      · have h2 : B.2 - A.2 ≠ 0 := by
          intro h2
          apply hAB
          ext
          · linarith
          · linarith
        refine ⟨(C.2 - A.2) / (B.2 - A.2), ?_⟩
        have ht2 : (C.2 - A.2) / (B.2 - A.2) * (B.2 - A.2) = C.2 - A.2 :=
          div_mul_cancel₀ _ h2
        have hC1 : C.1 - A.1 = 0 := by
          have hmul : (B.2 - A.2) * (C.1 - A.1) = 0 := by
            rw [h1, zero_mul, zero_sub, neg_eq_zero] at hCross
            exact hCross
          exact (mul_eq_zero.mp hmul).resolve_left h2
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        · rw [show B.1 = A.1 by linarith]; linarith
        · linarith
      · refine ⟨(C.1 - A.1) / (B.1 - A.1), ?_⟩
        have ht1 : (C.1 - A.1) / (B.1 - A.1) * (B.1 - A.1) = C.1 - A.1 :=
          div_mul_cancel₀ _ h1
        have ht2 : (C.1 - A.1) / (B.1 - A.1) * (B.2 - A.2) = C.2 - A.2 := by
          apply mul_left_cancel₀ h1
          calc (B.1 - A.1) * ((C.1 - A.1) / (B.1 - A.1) * (B.2 - A.2))
              = ((C.1 - A.1) / (B.1 - A.1) * (B.1 - A.1)) * (B.2 - A.2) := by ring
            _ = (C.1 - A.1) * (B.2 - A.2) := by rw [ht1]
            _ = (B.1 - A.1) * (C.2 - A.2) := by linarith
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        · linarith
        · linarith
    obtain ⟨t, hC_eq⟩ := hCol
    have ht0 : t ≠ 0 := by
      rintro rfl
      apply hCA
      simpa using hC_eq
    have ht1 : t ≠ 1 := by
      rintro rfl
      apply hBC
      simpa using hC_eq.symm
    rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
    · let s : ℝ := (-t) / (1 - t)
      have h1mt : 0 < 1 - t := by linarith
      have hs0 : 0 ≤ s := div_nonneg (by linarith) (le_of_lt h1mt)
      have h1ms0 : 0 ≤ 1 - s := by
        have hsub : 1 - s = 1 / (1 - t) := by
          dsimp only [s]
          field_simp [ne_of_gt h1mt]
          ring
        rw [hsub]
        exact div_nonneg zero_le_one (le_of_lt h1mt)
      have hA_mem_CB : A ∈ segment ℝ C B := by
        refine ⟨1 - s, s, h1ms0, hs0, by ring, ?_⟩
        rw [hC_eq]
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          smul_eq_mul, s] <;> field_simp [ne_of_gt h1mt] <;> ring
      rw [segment_symm ℝ C B] at hA_mem_CB
      have hA_eq_B : A ∈ ({B} : Set (ℝ × ℝ)) := hI0 ⟨left_mem_segment ℝ A B, hA_mem_CB⟩
      exact hAB (Set.mem_singleton_iff.mp hA_eq_B)
    · rcases lt_or_gt_of_ne ht1 with ht_lt1 | ht_gt1
      · have hC_mem_AB : C ∈ segment ℝ A B :=
          ⟨1 - t, t, by linarith, le_of_lt ht_pos, by ring, hC_eq.symm⟩
        have hC_eq_A : C ∈ ({A} : Set (ℝ × ℝ)) := hI2 ⟨left_mem_segment ℝ C A, hC_mem_AB⟩
        exact hCA (Set.mem_singleton_iff.mp hC_eq_A)
      · let s : ℝ := 1 / t
        have hs0 : 0 ≤ s := div_nonneg zero_le_one (le_of_lt ht_pos)
        have h1ms0 : 0 ≤ 1 - s := by
          dsimp only [s]
          have hle : 1 / t ≤ 1 := (div_le_one ht_pos).mpr (le_of_lt ht_gt1)
          linarith
        have hB_mem_AC : B ∈ segment ℝ A C := by
          refine ⟨1 - s, s, h1ms0, hs0, by ring, ?_⟩
          rw [hC_eq]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            smul_eq_mul, s] <;> field_simp [ne_of_gt ht_pos] <;> ring
        rw [segment_symm ℝ A C] at hB_mem_AC
        have hB_eq_A : B ∈ ({A} : Set (ℝ × ℝ)) := hI2 ⟨hB_mem_AC, right_mem_segment ℝ A B⟩
        exact hAB (Set.mem_singleton_iff.mp hB_eq_A).symm
  have hToolkit : PASq4LatticeToolkit := pa_homeo_sq4_lattice_and_comp
  have hComp := hToolkit.2.2.2.2
  have hMain : ∀ n : ℕ, ∀ P : List (ℝ × ℝ),
      P.length = n →
      IsSimplePoly2D P →
      (∀ q ∈ P, |q.1| < 4 ∧ |q.2| < 4) →
      ∃ Φ₂ Φ₂_inv : ℝ × ℝ → ℝ × ℝ,
        IsPAHomeoSq4 Φ₂ Φ₂_inv ∧
        Φ₂ '' polyEdgeSet2D P = {p : ℝ × ℝ | p ∈ closedSquare2 4 ∧ max (|p.1|) (|p.2|) = 2} := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hlen hSimpP hInSqP
      by_cases hn4 : 4 ≤ P.length
      · obtain ⟨i₁, _, _, _, _, hEar₁, _⟩ := simple_poly2d_two_strict_ears P hSimpP hn4
        obtain ⟨hSimp', hInSq', ψ, ψ_inv, hPA_ψ, hImg_ψ⟩ :=
          strict_ear_diamond_push_sq4 hToolkit P i₁ hSimpP hn4 hInSqP hEar₁
        have hlen_er : (P.eraseIdx i₁.val).length + 1 = P.length :=
          List.length_eraseIdx_add_one i₁.isLt
        have hlt : (P.eraseIdx i₁.val).length < n := by omega
        obtain ⟨Φ', Φ'_inv, hPA_Φ', hImg_Φ'⟩ :=
          ih (P.eraseIdx i₁.val).length hlt (P.eraseIdx i₁.val) rfl hSimp' hInSq'
        refine ⟨Φ' ∘ ψ, ψ_inv ∘ Φ'_inv, hComp ψ ψ_inv Φ' Φ'_inv hPA_ψ hPA_Φ', ?_⟩
        rw [Set.image_comp, hImg_ψ, hImg_Φ']
      · have hlen3 : P.length = 3 := by
          have h3 : 3 ≤ P.length := hSimpP.1
          omega
        rcases P with _ | ⟨A, _ | ⟨B, _ | ⟨C, _ | _⟩⟩⟩
        · simp at hlen3
        · simp at hlen3
        · simp at hlen3
        · have hA : |A.1| < 4 ∧ |A.2| < 4 := hInSqP A (by simp)
          have hB : |B.1| < 4 ∧ |B.2| < 4 := hInSqP B (by simp)
          have hC : |C.1| < 4 ∧ |C.2| < 4 := hInSqP C (by simp)
          have hDetNe : det2D (B - A) (C - A) ≠ 0 := hTriDet hSimpP
          rcases lt_or_gt_of_ne hDetNe with hNeg | hPos
          · have hPosSwap : 0 < det2D (C - A) (B - A) := by
              have hAnti : det2D (C - A) (B - A) = -det2D (B - A) (C - A) := by
                dsimp [det2D]
                ring
              linarith
            obtain ⟨Φ₃, Φ₃_inv, hPA₃, hImg₃⟩ :=
              triangle_schoenflies_square4 hToolkit A C B hA hC hB hPosSwap
            refine ⟨Φ₃, Φ₃_inv, hPA₃, ?_⟩
            rw [hSwap3 A B C]
            exact hImg₃
          · exact triangle_schoenflies_square4 hToolkit A B C hA hB hC hPos
        · simp at hlen3
  exact hMain Q.length Q rfl hSimp hInSq


theorem planar_quad_winding_and_cramer_nesting : (∀ (C₁ W₁ P : List (ℝ × ℝ)) (U₁_in : Set (ℝ × ℝ)) (r_U1 : ℝ)
       (owner_W : Fin P.length → Fin W₁.length),
      IsSimplePoly2D C₁ →
      IsSimplePoly2D W₁ →
      polyEdgeSet2D W₁ = polyEdgeSet2D C₁ →
      0 < r_U1 →
      (∀ p₀ ∈ jordanDisk2D C₁, ∀ p : ℝ × ℝ,
        ‖mkCubePt p 0 - mkCubePt p₀ 0‖ ≤ r_U1 → p ∈ U₁_in) →
      3 ≤ P.length →
      (∀ m : Fin P.length,
        let mp1 : Fin P.length := ⟨(m.val + 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
        owner_W mp1 = owner_W m ∨ (owner_W mp1).val = ((owner_W m).val + 1) % W₁.length) →
      (∀ j : Fin W₁.length,
        ∃! m : Fin P.length,
          let mp1 : Fin P.length := ⟨(m.val + 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
          owner_W m = j ∧ (owner_W mp1).val = (j.val + 1) % W₁.length) →
      (∀ m : Fin P.length,
        ‖mkCubePt (P[m.val]'m.isLt) 0 -
          mkCubePt (W₁[(owner_W m).val]'(owner_W m).isLt) 0‖ ≤ r_U1 / 2) →
      jordanDisk2D P ⊆ U₁_in) ∧
    (∀ (Γ₀ : List (ℝ × ℝ)) (δ₀ ε_raw : ℝ) (M_pos M_neg : ℕ)
       (owner_pos : Fin M_pos → Fin Γ₀.length) (m₀_pos : Fin M_pos)
       (owner_neg : Fin M_neg → Fin Γ₀.length) (m₀_neg : Fin M_neg)
       (G_pos : ℝ → ℝ → Fin M_pos → ℝ × ℝ)
       (G_neg : ℝ → ℝ → Fin M_neg → ℝ × ℝ)
       (Γ_zero : ℝ → List (ℝ × ℝ)),
      IsSimplePoly2D Γ₀ →
      0 < ε_raw → 3 ≤ M_pos → 3 ≤ M_neg →
      (∀ m : Fin M_pos,
        ContinuousOn (fun p : ℝ × ℝ => G_pos p.1 p.2 m)
          (Set.Icc 0 ε_raw ×ˢ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw))) →
      (∀ m : Fin M_neg,
        ContinuousOn (fun p : ℝ × ℝ => G_neg p.1 p.2 m)
          (Set.Icc (-ε_raw) 0 ×ˢ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw))) →
      (∀ m : Fin M_pos,
        let mp1 : Fin M_pos := ⟨(m.val + 1) % M_pos, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
        (owner_pos mp1 = owner_pos m ∨
          (owner_pos mp1).val = ((owner_pos m).val + 1) % Γ₀.length) ∧
        G_pos 0 δ₀ m = Γ₀[(owner_pos m).val]'(owner_pos m).isLt) →
      (∀ k : Fin Γ₀.length,
        ∃! m : Fin M_pos,
          let mp1 : Fin M_pos := ⟨(m.val + 1) % M_pos, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
          owner_pos m = k ∧ (owner_pos mp1).val = (k.val + 1) % Γ₀.length) →
      (owner_pos m₀_pos).val = 0 ∧
        (owner_pos ⟨(m₀_pos.val + 1) % M_pos,
          Nat.mod_lt _ (Nat.zero_lt_of_lt m₀_pos.isLt)⟩).val = 1 % Γ₀.length →
      (∀ m : Fin M_neg,
        let mp1 : Fin M_neg := ⟨(m.val + 1) % M_neg, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
        (owner_neg mp1 = owner_neg m ∨
          (owner_neg mp1).val = ((owner_neg m).val + 1) % Γ₀.length) ∧
        G_neg 0 δ₀ m = Γ₀[(owner_neg m).val]'(owner_neg m).isLt) →
      (∀ k : Fin Γ₀.length,
        ∃! m : Fin M_neg,
          let mp1 : Fin M_neg := ⟨(m.val + 1) % M_neg, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
          owner_neg m = k ∧ (owner_neg mp1).val = (k.val + 1) % Γ₀.length) →
      (owner_neg m₀_neg).val = 0 ∧
        (owner_neg ⟨(m₀_neg.val + 1) % M_neg,
          Nat.mod_lt _ (Nat.zero_lt_of_lt m₀_neg.isLt)⟩).val = 1 % Γ₀.length →
      (let Γ_raw : ℝ → ℝ → List (ℝ × ℝ) := fun s c =>
         if 0 ≤ s then List.ofFn (G_pos s c) else List.ofFn (G_neg s c)
       (∀ c ∈ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw),
         G_pos 0 c m₀_pos = G_neg 0 c m₀_neg ∧
         G_pos 0 c ⟨(m₀_pos.val + 1) % M_pos, Nat.mod_lt _ (Nat.zero_lt_of_lt m₀_pos.isLt)⟩ =
           G_neg 0 c ⟨(m₀_neg.val + 1) % M_neg, Nat.mod_lt _ (Nat.zero_lt_of_lt m₀_neg.isLt)⟩ ∧
         IsSimplePoly2D (Γ_zero c) ∧
         polyEdgeSet2D (List.ofFn (G_pos 0 c)) = polyEdgeSet2D (Γ_zero c) ∧
         (∀ x : ℝ × ℝ, wRay (List.ofFn (G_pos 0 c)) x = wRay (Γ_zero c) x) ∧
         polyEdgeSet2D (List.ofFn (G_neg 0 c)) = polyEdgeSet2D (Γ_zero c) ∧
         (∀ x : ℝ × ℝ, wRay (List.ofFn (G_neg 0 c)) x = wRay (Γ_zero c) x)) →
       (∀ c ∈ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw), ∀ s ∈ Set.Icc (-ε_raw) ε_raw,
         s ≠ 0 → IsSimplePoly2D (Γ_raw s c)) →
       (∀ c ∈ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw),
         ∀ s₁ ∈ Set.Icc (-ε_raw) ε_raw, ∀ s₂ ∈ Set.Icc (-ε_raw) ε_raw,
         s₁ ≠ s₂ → Disjoint (polyEdgeSet2D (Γ_raw s₁ c)) (polyEdgeSet2D (Γ_raw s₂ c))) →
       ∃ ε_nest ∈ Set.Ioc (0 : ℝ) ε_raw, ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧
         ∀ c ∈ Set.Icc (δ₀ - ε_nest) (δ₀ + ε_nest),
         ∀ s₁ ∈ Set.Icc (-ε_nest) ε_nest, ∀ s₂ ∈ Set.Icc (-ε_nest) ε_nest,
         κ * s₂ < κ * s₁ →
         jordanDisk2D (Γ_raw s₁ c) ⊆ jordanInt2D (Γ_raw s₂ c))) :=
by
  classical
  have h_s2 :
      (∀ u v w p : ℝ × ℝ,
        p ∉ triHull2D (u, v, w) →
        edgeCrossInt u v p + edgeCrossInt v w p + edgeCrossInt w u p = 0) ∧
      (∀ (M : ℕ), 3 ≤ M → ∀ (A B : Fin M → ℝ × ℝ) (p : ℝ × ℝ),
        (∀ m : Fin M,
          let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
          p ∉ triHull2D (A m, A mp1, B mp1) ∧ p ∉ triHull2D (A m, B mp1, B m)) →
        wRay (List.ofFn B) p = wRay (List.ofFn A) p) ∧
      (∀ (Q : List (ℝ × ℝ)) (M : ℕ) (owner : Fin M → Fin Q.length),
        3 ≤ Q.length → 3 ≤ M →
        (∀ m : Fin M,
          let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
          owner mp1 = owner m ∨ (owner mp1).val = ((owner m).val + 1) % Q.length) →
        (∀ j : Fin Q.length,
          ∃! m : Fin M,
            let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
            owner m = j ∧ (owner mp1).val = (j.val + 1) % Q.length) →
        (let Q_rep : List (ℝ × ℝ) := List.ofFn (fun m : Fin M => Q[(owner m).val]'(owner m).isLt)
         polyEdgeSet2D Q_rep = polyEdgeSet2D Q ∧ ∀ x : ℝ × ℝ, wRay Q_rep x = wRay Q x)) := by
    obtain ⟨hAnti, hAdd, _, _, hTri, _⟩ := w_ray_engine_and_triangle
    have hSelf : ∀ a x : ℝ × ℝ, edgeCrossInt a a x = 0 := by
      intro a x
      have h := hAnti a a x
      omega
    have hTri3 : ∀ u v w p : ℝ × ℝ,
        p ∉ triHull2D (u, v, w) →
        edgeCrossInt u v p + edgeCrossInt v w p + edgeCrossInt w u p = 0 := by
      intro u v w p hp
      let d : ℝ := det2D (v - u) (w - u)
      by_cases hd : d = 0
      · by_cases hvu : v = u
        · rw [hvu, hSelf, hAnti u w p]
          omega
        · have hcoord : v.1 ≠ u.1 ∨ v.2 ≠ u.2 := by
            by_contra h
            push_neg at h
            exact hvu (Prod.ext h.1 h.2)
          have hdet : (v.1 - u.1) * (w.2 - u.2) = (v.2 - u.2) * (w.1 - u.1) := by
            have hd' : (v.1 - u.1) * (w.2 - u.2) - (v.2 - u.2) * (w.1 - u.1) = 0 := hd
            linarith
          let t : ℝ := if v.1 ≠ u.1 then (w.1 - u.1) / (v.1 - u.1) else (w.2 - u.2) / (v.2 - u.2)
          have hw : w = (1 - t) • u + t • v := by
            by_cases h1 : v.1 ≠ u.1
            · have hsub1 : v.1 - u.1 ≠ 0 := sub_ne_zero.mpr h1
              have ht_eq : t = (w.1 - u.1) / (v.1 - u.1) := if_pos h1
              rw [ht_eq]
              ext
              · dsimp
                field_simp [hsub1]
                ring
              · dsimp
                apply mul_left_cancel₀ hsub1
                calc (v.1 - u.1) * w.2
                    = (v.1 - u.1) * u.2 + (v.1 - u.1) * (w.2 - u.2) := by ring
                  _ = (v.1 - u.1) * u.2 + (v.2 - u.2) * (w.1 - u.1) := by rw [hdet]
                  _ = (v.1 - u.1) * ((1 - (w.1 - u.1) / (v.1 - u.1)) * u.2 +
                        ((w.1 - u.1) / (v.1 - u.1)) * v.2) := by
                      field_simp [hsub1]
                      ring
            · push_neg at h1
              have h2 : v.2 ≠ u.2 := hcoord.resolve_left (not_not.mpr h1)
              have hsub2 : v.2 - u.2 ≠ 0 := sub_ne_zero.mpr h2
              have hw1 : w.1 = u.1 := by
                rw [h1, sub_self, zero_mul] at hdet
                rcases mul_eq_zero.mp hdet.symm with hz | hz
                · exact absurd hz hsub2
                · linarith
              have ht_eq : t = (w.2 - u.2) / (v.2 - u.2) := if_neg (not_not.mpr h1)
              rw [ht_eq]
              ext
              · dsimp
                rw [h1, hw1]
                ring
              · dsimp
                field_simp [hsub2]
                ring
          by_cases ht0 : t < 0
          · have h1t_pos : 0 < 1 - t := by linarith
            have h1t_ne : 1 - t ≠ 0 := ne_of_gt h1t_pos
            let s : ℝ := -t / (1 - t)
            have hs0 : 0 ≤ s := div_nonneg (by linarith) (le_of_lt h1t_pos)
            have h1s0 : 0 ≤ 1 - s := by
              have h1s_eq : 1 - s = 1 / (1 - t) := by dsimp [s]; field_simp [h1t_ne]; ring
              rw [h1s_eq]
              exact div_nonneg zero_le_one (le_of_lt h1t_pos)
            have hu_seg : u ∈ segment ℝ w v := by
              refine ⟨1 - s, s, h1s0, hs0, by ring, ?_⟩
              rw [hw]
              ext <;> dsimp [s] <;> field_simp [h1t_ne] <;> ring
            have h1 := hAdd w v u p hu_seg
            have h2 := hAnti v w p
            omega
          · by_cases ht1 : 1 < t
            · have ht_pos : 0 < t := by linarith
              have ht_ne : t ≠ 0 := ne_of_gt ht_pos
              let s : ℝ := 1 / t
              have hs0 : 0 ≤ s := div_nonneg zero_le_one (le_of_lt ht_pos)
              have h1s0 : 0 ≤ 1 - s := by
                have h1s_eq : 1 - s = (t - 1) / t := by dsimp [s]; field_simp [ht_ne]
                rw [h1s_eq]
                exact div_nonneg (by linarith) (le_of_lt ht_pos)
              have hv_seg : v ∈ segment ℝ u w := by
                refine ⟨1 - s, s, h1s0, hs0, by ring, ?_⟩
                rw [hw]
                ext <;> dsimp [s] <;> field_simp [ht_ne] <;> ring
              have h1 := hAdd u w v p hv_seg
              have h2 := hAnti u w p
              omega
            · have hw_seg : w ∈ segment ℝ u v :=
                ⟨1 - t, t, by linarith, by linarith, by ring, hw.symm⟩
              have h1 := hAdd u v w p hw_seg
              have h2 := hAnti v w p
              have h3 := hAnti u w p
              omega
      · let ε : ℤ := if 0 < d then 1 else -1
        have hε : ε = 1 ∨ ε = -1 := by
          dsimp [ε]
          split_ifs <;> simp
        have hpos : 0 < (ε : ℝ) * det2D (v - u) (w - u) := by
          change 0 < (ε : ℝ) * d
          dsimp [ε]
          split_ifs with hlt
          · simp [hlt]
          · have hlt' : d < 0 := lt_of_le_of_ne (not_lt.mp hlt) hd
            push_cast
            linarith
        have hw0 : wRay [u, v, w] p = 0 := (hTri u v w ε hε hpos).1 p hp
        have hexp : wRay [u, v, w] p =
            edgeCrossInt u v p + edgeCrossInt v w p + edgeCrossInt w u p := by
          unfold wRay
          change (((List.finRange 3).map (fun i : Fin 3 =>
            edgeCrossInt ([u, v, w][i.val]'i.isLt)
              ([u, v, w][(i.val + 1) % 3]'(Nat.mod_lt _ (by decide))) p)).sum) = _
          have hfr : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
          rw [hfr]
          simp
          omega
        omega
    refine ⟨hTri3, ?_, ?_⟩
    · intro M hM3 A B p hAvoid
      have hM_pos : 0 < M := by omega
      let σ : Fin M ≃ Fin M := {
        toFun := fun m => ⟨(m.val + 1) % M, Nat.mod_lt _ hM_pos⟩
        invFun := fun m => ⟨(m.val + M - 1) % M, Nat.mod_lt _ hM_pos⟩
        left_inv := fun m => by
          apply Fin.ext
          dsimp
          have h1 : m.val < M := m.isLt
          by_cases hm : m.val + 1 < M
          · have hmod1 : (m.val + 1) % M = m.val + 1 := Nat.mod_eq_of_lt hm
            rw [hmod1, show m.val + 1 + M - 1 = m.val + M by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt h1]
          · have hm_eq : m.val + 1 = M := by omega
            rw [hm_eq, Nat.mod_self, Nat.zero_add,
              Nat.mod_eq_of_lt (show M - 1 < M by omega)]
            omega
        right_inv := fun m => by
          apply Fin.ext
          dsimp
          have h1 : m.val < M := m.isLt
          by_cases hm : m.val = 0
          · have hmod1 : (M - 1) % M = M - 1 := Nat.mod_eq_of_lt (by omega)
            rw [hm, Nat.zero_add, hmod1, show M - 1 + 1 = M by omega, Nat.mod_self]
          · have hlt : m.val + M - 1 = (m.val - 1) + M := by omega
            have hmod1 : (m.val - 1) % M = m.val - 1 := Nat.mod_eq_of_lt (by omega)
            rw [hlt, Nat.add_mod_right, hmod1,
              show m.val - 1 + 1 = m.val by omega, Nat.mod_eq_of_lt h1]
      }
      have hStep : ∀ m : Fin M,
          edgeCrossInt (B m) (B (σ m)) p =
            edgeCrossInt (A m) (A (σ m)) p +
            (edgeCrossInt (A (σ m)) (B (σ m)) p - edgeCrossInt (A m) (B m) p) := by
        intro m
        obtain ⟨h1, h2⟩ := hAvoid m
        have z1 := hTri3 (A m) (A (σ m)) (B (σ m)) p h1
        have z2 := hTri3 (A m) (B (σ m)) (B m) p h2
        have a1 := hAnti (A m) (B (σ m)) p
        have a2 := hAnti (B m) (B (σ m)) p
        have a3 := hAnti (A m) (B m) p
        omega
      have hwRay_ofFn : ∀ (F : Fin M → ℝ × ℝ),
          wRay (List.ofFn F) p = ∑ m : Fin M, edgeCrossInt (F m) (F (σ m)) p := by
        intro F
        unfold wRay
        rw [← Fin.sum_univ_def]
        let eLen : Fin M ≃ Fin (List.ofFn F).length := finCongr List.length_ofFn.symm
        rw [← Equiv.sum_comp eLen]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hg0 : (List.ofFn F)[(eLen m).val]'(eLen m).isLt = F m := by
          simp [eLen]
        have hg1 : (List.ofFn F)[((eLen m).val + 1) % (List.ofFn F).length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt (eLen m).isLt)) = F (σ m) := by
          rw [List.getElem_ofFn]
          congr 1
          apply Fin.ext
          change (m.val + 1) % (List.ofFn F).length = (m.val + 1) % M
          rw [List.length_ofFn]
        rw [hg0, hg1]
      rw [hwRay_ofFn B, hwRay_ofFn A]
      have hSumStep : (∑ m : Fin M, edgeCrossInt (B m) (B (σ m)) p) =
          (∑ m : Fin M, edgeCrossInt (A m) (A (σ m)) p) +
          ((∑ m : Fin M, edgeCrossInt (A (σ m)) (B (σ m)) p) -
           (∑ m : Fin M, edgeCrossInt (A m) (B m) p)) := by
        simp_rw [hStep]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hTel : (∑ m : Fin M, edgeCrossInt (A (σ m)) (B (σ m)) p) =
          ∑ m : Fin M, edgeCrossInt (A m) (B m) p :=
        Equiv.sum_comp σ (fun m => edgeCrossInt (A m) (B m) p)
      rw [hSumStep, hTel, sub_self, add_zero]
    · intro Q M owner hQ3 hM3 hDichot hUniq Q_rep
      have hQ_pos : 0 < Q.length := by omega
      have hM_pos : 0 < M := by omega
      let nxt : Fin M → Fin M := fun m => ⟨(m.val + 1) % M, Nat.mod_lt _ hM_pos⟩
      let g : Fin Q.length → Fin M := fun j => Classical.choose (hUniq j)
      have hg_spec : ∀ j : Fin Q.length,
          (owner (g j) = j ∧ (owner (nxt (g j))).val = (j.val + 1) % Q.length) ∧
          ∀ m : Fin M, (owner m = j ∧ (owner (nxt m)).val = (j.val + 1) % Q.length) → m = g j :=
        fun j => Classical.choose_spec (hUniq j)
      have hInj_g : Set.InjOn g ↑(Finset.univ : Finset (Fin Q.length)) := by
        intro j₁ _ j₂ _ heq
        rw [← (hg_spec j₁).1.1, heq, (hg_spec j₂).1.1]
      have hStat_off : ∀ m : Fin M, (∀ j : Fin Q.length, m ≠ g j) → owner (nxt m) = owner m := by
        intro m hm_ne
        rcases hDichot m with hsame | hstep
        · exact hsame
        · exfalso
          have hm_eq : m = g (owner m) := (hg_spec (owner m)).2 m ⟨rfl, hstep⟩
          exact hm_ne (owner m) hm_eq
      have hLen_rep : Q_rep.length = M := List.length_ofFn
      have hGet_rep : ∀ i : Fin Q_rep.length,
          let m : Fin M := ⟨i.val, hLen_rep ▸ i.isLt⟩
          Q_rep[i.val]'i.isLt = Q[(owner m).val]'(owner m).isLt ∧
          Q_rep[(i.val + 1) % Q_rep.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            Q[(owner (nxt m)).val]'(owner (nxt m)).isLt := by
        intro i m
        refine ⟨List.getElem_ofFn _, ?_⟩
        change (List.ofFn _)[(i.val + 1) % Q_rep.length]'_ = _
        rw [List.getElem_ofFn]
        have hidx : (⟨(i.val + 1) % Q_rep.length,
            Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hLen_rep⟩ : Fin M) =
            nxt m := by
          apply Fin.ext
          change (m.val + 1) % Q_rep.length = (m.val + 1) % M
          rw [hLen_rep]
        rw [hidx]
      refine ⟨?_, ?_⟩
      · ext p
        constructor
        · intro hp
          rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
          let m : Fin M := ⟨i.val, hLen_rep ▸ i.isLt⟩
          obtain ⟨hg0, hg1⟩ := hGet_rep i
          rw [hg0, hg1] at hi
          rcases hDichot m with hsame | hstep
          · rw [hsame, segment_same ℝ] at hi
            rw [Set.mem_singleton_iff.mp hi]
            exact Set.mem_iUnion.mpr ⟨owner m, left_mem_segment ℝ _ _⟩
          · have heq_nxt : (owner (nxt m)).val = ((owner m).val + 1) % Q.length := hstep
            refine Set.mem_iUnion.mpr ⟨owner m, ?_⟩
            have hseg_eq : segment ℝ (Q[(owner m).val]'(owner m).isLt)
                (Q[(owner (nxt m)).val]'(owner (nxt m)).isLt) =
                segment ℝ (Q[(owner m).val]'(owner m).isLt)
                (Q[((owner m).val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
              congr 2
            rwa [← hseg_eq]
        · intro hp
          rcases Set.mem_iUnion.mp hp with ⟨j, hj⟩
          let m : Fin M := g j
          let i : Fin Q_rep.length := ⟨m.val, hLen_rep.symm ▸ m.isLt⟩
          obtain ⟨hg0, hg1⟩ := hGet_rep i
          refine Set.mem_iUnion.mpr ⟨i, ?_⟩
          rw [hg0, hg1]
          have hm0 : (owner m).val = j.val := congrArg Fin.val (hg_spec j).1.1
          have hm1 : (owner (nxt m)).val = (j.val + 1) % Q.length := (hg_spec j).1.2
          have hseg_eq : segment ℝ (Q[(owner m).val]'(owner m).isLt)
              (Q[(owner (nxt m)).val]'(owner (nxt m)).isLt) =
              segment ℝ (Q[j.val]'j.isLt) (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
            congr 2
          exact hseg_eq ▸ hj
      · intro x
        unfold wRay
        rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
        let g' : Fin Q.length → Fin Q_rep.length := fun j =>
          ⟨(g j).val, hLen_rep.symm ▸ (g j).isLt⟩
        have hInj_g' : Set.InjOn g' ↑(Finset.univ : Finset (Fin Q.length)) := by
          intro j₁ hj₁ j₂ hj₂ heq
          exact hInj_g hj₁ hj₂ (Fin.ext (Fin.mk.inj heq))
        have hZero_off : ∀ i ∈ (Finset.univ : Finset (Fin Q_rep.length)),
            i ∉ Finset.univ.image g' →
            edgeCrossInt (Q_rep[i.val]'i.isLt)
              (Q_rep[(i.val + 1) % Q_rep.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x = 0 := by
          intro i _ hnot
          let m : Fin M := ⟨i.val, hLen_rep ▸ i.isLt⟩
          have hm_ne : ∀ j : Fin Q.length, m ≠ g j := by
            intro j hmj
            apply hnot
            refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
            apply Fin.ext
            change (g j).val = i.val
            rw [← hmj]
          obtain ⟨hg0, hg1⟩ := hGet_rep i
          rw [hg0, hg1]
          have hsame : owner (nxt m) = owner m := hStat_off m hm_ne
          rw [hsame]
          exact hSelf _ x
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g')) hZero_off,
          Finset.sum_image hInj_g']
        refine Finset.sum_congr rfl fun j _ => ?_
        obtain ⟨hg0, hg1⟩ := hGet_rep (g' j)
        rw [hg0, hg1]
        let m : Fin M := g j
        have hm0 : (owner m).val = j.val := congrArg Fin.val (hg_spec j).1.1
        have hm1 : (owner (nxt m)).val = (j.val + 1) % Q.length := (hg_spec j).1.2
        congr 1
        · simp [g', m, hm0]
        · simp [g', m, hm1]
  have h_s3 :
      (∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q →
        IsOpen (jordanInt2D Q) ∧
        IsOpen (jordanDisk2D Q)ᶜ ∧
        IsPreconnected (jordanInt2D Q) ∧
        IsPreconnected (jordanDisk2D Q)ᶜ ∧
        IsPreconnected (polyEdgeSet2D Q) ∧
        (∃ ε_Q : ℤ, (ε_Q = 1 ∨ ε_Q = -1) ∧
          ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Q → wRay Q x = 0 ∨ wRay Q x = ε_Q)) ∧
      (∀ (Q₁ Q₂ : List (ℝ × ℝ)) (p_in p_out : ℝ × ℝ) (t₁ t₂ : ℝ),
        IsSimplePoly2D Q₁ →
        IsSimplePoly2D Q₂ →
        Disjoint (polyEdgeSet2D Q₁) (polyEdgeSet2D Q₂) →
        0 < t₁ → t₁ < t₂ → t₂ < 1 →
        (let γ : ℝ → ℝ × ℝ := fun t => (1 - t) • p_in + t • p_out
         p_in ∈ jordanInt2D Q₁ ∧
         p_in ∈ jordanInt2D Q₂ ∧
         p_out ∉ jordanDisk2D Q₁ ∧
         p_out ∉ jordanDisk2D Q₂ ∧
         γ t₁ ∈ polyEdgeSet2D Q₁ ∧
         (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ polyEdgeSet2D Q₁ → t = t₁) ∧
         γ t₂ ∈ polyEdgeSet2D Q₂ ∧
         (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ polyEdgeSet2D Q₂ → t = t₂) →
         jordanDisk2D Q₁ ⊆ jordanInt2D Q₂)) := by
    obtain ⟨_, _, hConst, hJump, _, _⟩ := w_ray_engine_and_triangle
    have hComplDisk : ∀ (Q : List (ℝ × ℝ)) (x : ℝ × ℝ),
        x ∈ (jordanDisk2D Q)ᶜ ↔ x ∉ polyEdgeSet2D Q ∧ wRay Q x = 0 := by
      intro Q x
      simp only [Set.mem_compl_iff, jordanDisk2D, jordanInt2D, Set.mem_union, Set.mem_setOf_eq]
      tauto
    have hClosedSeg : ∀ a b : ℝ × ℝ, IsClosed (segment ℝ a b) := by
      intro a b
      rw [segment_eq_image ℝ a b]
      exact (isCompact_Icc.image
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).isClosed
    have hClosedEdge : ∀ Q : List (ℝ × ℝ), IsClosed (polyEdgeSet2D Q) := by
      intro Q
      unfold polyEdgeSet2D
      exact isClosed_iUnion_of_finite fun i => hClosedSeg _ _
    have hConvLo : ∀ {α β a c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a ≤ c → a ≤ d →
        a ≤ α * c + β * d := by
      intro α β a c d hα hβ hαβ hc hd
      calc a = (α + β) * a := by rw [hαβ, one_mul]
        _ = α * a + β * a := by ring
        _ ≤ α * c + β * d :=
          add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
    have hConvHi : ∀ {α β b c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → c ≤ b → d ≤ b →
        α * c + β * d ≤ b := by
      intro α β b c d hα hβ hαβ hc hd
      calc α * c + β * d
          ≤ α * b + β * b :=
            add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
        _ = (α + β) * b := by ring
        _ = b := by rw [hαβ, one_mul]
    have hConvLtLo : ∀ {α β a c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a < c → a < d →
        a < α * c + β * d := by
      intro α β a c d hα hβ hαβ hc hd
      by_cases hα0 : α = 0
      · have hβ1 : β = 1 := by linarith
        rw [hα0, hβ1]; linarith
      · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
        calc a = (α + β) * a := by rw [hαβ, one_mul]
          _ = α * a + β * a := by ring
          _ < α * c + β * d :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hc hα_pos)
              (mul_le_mul_of_nonneg_left (le_of_lt hd) hβ)
    have hConvLtHi : ∀ {α β b c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → c < b → d < b →
        α * c + β * d < b := by
      intro α β b c d hα hβ hαβ hc hd
      by_cases hα0 : α = 0
      · have hβ1 : β = 1 := by linarith
        rw [hα0, hβ1]; linarith
      · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
        calc α * c + β * d
            < α * b + β * b :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hc hα_pos)
                (mul_le_mul_of_nonneg_left (le_of_lt hd) hβ)
          _ = (α + β) * b := by ring
          _ = b := by rw [hαβ, one_mul]
    have hPart1 : ∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q →
        IsOpen (jordanInt2D Q) ∧
        IsOpen (jordanDisk2D Q)ᶜ ∧
        IsPreconnected (jordanInt2D Q) ∧
        IsPreconnected (jordanDisk2D Q)ᶜ ∧
        IsPreconnected (polyEdgeSet2D Q) ∧
        (∃ ε_Q : ℤ, (ε_Q = 1 ∨ ε_Q = -1) ∧
          ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Q → wRay Q x = 0 ∨ wRay Q x = ε_Q) := by
      intro Q hSimp
      have hQ3 : 3 ≤ Q.length := hSimp.1
      have hQ_pos : 0 < Q.length := by omega
      have hOpenInt : IsOpen (jordanInt2D Q) := by
        rw [Metric.isOpen_iff]
        intro x hx
        obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp (hClosedEdge Q).isOpen_compl x hx.1
        refine ⟨r, hr, fun y hy => ?_⟩
        have hy_not : y ∉ polyEdgeSet2D Q := hBall hy
        have hDisj : Disjoint (Metric.ball x r) (polyEdgeSet2D Q) :=
          Set.disjoint_left.mpr fun z hz => hBall hz
        have hw : wRay Q y = wRay Q x :=
          hConst Q hQ3 (Metric.ball x r) (convex_ball x r).isPreconnected hDisj
            y hy x (Metric.mem_ball_self hr)
        exact ⟨hy_not, hw ▸ hx.2⟩
      have hOpenOut : IsOpen (jordanDisk2D Q)ᶜ := by
        rw [Metric.isOpen_iff]
        intro x hx
        obtain ⟨hx_not, hx_w0⟩ := (hComplDisk Q x).mp hx
        obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp (hClosedEdge Q).isOpen_compl x hx_not
        refine ⟨r, hr, fun y hy => (hComplDisk Q y).mpr ?_⟩
        have hy_not : y ∉ polyEdgeSet2D Q := hBall hy
        have hDisj : Disjoint (Metric.ball x r) (polyEdgeSet2D Q) :=
          Set.disjoint_left.mpr fun z hz => hBall hz
        have hw : wRay Q y = wRay Q x :=
          hConst Q hQ3 (Metric.ball x r) (convex_ball x r).isPreconnected hDisj
            y hy x (Metric.mem_ball_self hr)
        exact ⟨hy_not, hw.trans hx_w0⟩
      have hPreEdge : IsPreconnected (polyEdgeSet2D Q) := by
        let segAt : Fin Q.length → Set (ℝ × ℝ) := fun i =>
          segment ℝ (Q[i.val]'i.isLt)
            (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos))
        let pref : ℕ → Set (ℝ × ℝ) := fun k =>
          ⋃ i : Fin Q.length, if i.val ≤ k then segAt i else ∅
        have hInd : ∀ k : ℕ, ∀ hk : k < Q.length,
            IsPreconnected (pref k) ∧
            Q[(k + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) ∈ pref k := by
          intro k
          induction k with
          | zero =>
            intro _
            have hEq0 : pref 0 = segAt ⟨0, hQ_pos⟩ := by
              ext p
              simp only [pref, Set.mem_iUnion]
              constructor
              · rintro ⟨i, hi⟩
                by_cases h0 : i.val ≤ 0
                · rw [if_pos h0] at hi
                  have hi_eq : i = ⟨0, hQ_pos⟩ := Fin.ext (by change i.val = 0; omega)
                  rwa [← hi_eq]
                · rw [if_neg h0] at hi
                  exact False.elim hi
              · intro hp
                exact ⟨⟨0, hQ_pos⟩, by simpa using hp⟩
            rw [hEq0]
            exact ⟨(convex_segment _ _).isPreconnected, right_mem_segment ℝ _ _⟩
          | succ k ih =>
            intro hk1
            have hk : k < Q.length := Nat.lt_of_succ_lt hk1
            obtain ⟨hPre_k, hMem_k⟩ := ih hk
            have hEq_succ : pref (k + 1) = pref k ∪ segAt ⟨k + 1, hk1⟩ := by
              ext p
              simp only [pref, Set.mem_iUnion, Set.mem_union]
              constructor
              · rintro ⟨i, hi⟩
                by_cases hle : i.val ≤ k + 1
                · rw [if_pos hle] at hi
                  by_cases hle_k : i.val ≤ k
                  · exact Or.inl ⟨i, by rw [if_pos hle_k]; exact hi⟩
                  · have hi_eq : i = ⟨k + 1, hk1⟩ := Fin.ext (by change i.val = k + 1; omega)
                    exact Or.inr (hi_eq ▸ hi)
                · rw [if_neg hle] at hi
                  exact False.elim hi
              · rintro (⟨i, hi⟩ | hi1)
                · by_cases hle_k : i.val ≤ k
                  · rw [if_pos hle_k] at hi
                    exact ⟨i, by rw [if_pos (by omega)]; exact hi⟩
                  · rw [if_neg hle_k] at hi
                    exact False.elim hi
                · exact ⟨⟨k + 1, hk1⟩, by rw [if_pos le_rfl]; exact hi1⟩
            rw [hEq_succ]
            have hmod_k1 : (k + 1) % Q.length = k + 1 := Nat.mod_eq_of_lt hk1
            have hShared_L : Q[k + 1]'hk1 ∈ pref k := by
              convert hMem_k using 2
              exact hmod_k1.symm
            have hShared_R : Q[k + 1]'hk1 ∈ segAt ⟨k + 1, hk1⟩ := left_mem_segment ℝ _ _
            exact ⟨hPre_k.union (Q[k + 1]'hk1) hShared_L hShared_R (convex_segment _ _).isPreconnected,
              Or.inr (right_mem_segment ℝ _ _)⟩
        have hFull : polyEdgeSet2D Q = pref (Q.length - 1) := by
          ext p
          simp only [polyEdgeSet2D, pref, segAt, Set.mem_iUnion]
          refine exists_congr fun i => ?_
          rw [if_pos (by omega)]
        rw [hFull]
        exact (hInd (Q.length - 1) (by omega)).1
      
      let norms : List ℝ := Q.map (fun q : ℝ × ℝ => |q.1| + |q.2|)
      have hNorms_nn : ∀ r ∈ norms, (0 : ℝ) ≤ r := by
        intro r hr
        rcases List.mem_map.mp hr with ⟨q, _, rfl⟩
        positivity
      let S : ℝ := 1 + norms.sum
      have hS_ge1 : 1 ≤ S := by
        dsimp [S]
        linarith [List.sum_nonneg hNorms_nn]
      have hS_pos : 0 < S := by linarith
      have hS_ne : S ≠ 0 := ne_of_gt hS_pos
      let c : ℝ := 1 / S
      have hc_pos : 0 < c := div_pos one_pos hS_pos
      have hc_ne : c ≠ 0 := ne_of_gt hc_pos
      have hcS : c * S = 1 := one_div_mul_cancel hS_ne
      have hSc : S * c = 1 := mul_one_div_cancel hS_ne
      let f : ℝ × ℝ → ℝ × ℝ := fun p => c • p
      let g : ℝ × ℝ → ℝ × ℝ := fun y => S • y
      have hgf : ∀ p : ℝ × ℝ, g (f p) = p := fun p => by
        dsimp [f, g]
        rw [smul_smul, hSc, one_smul]
      have hfg : ∀ y : ℝ × ℝ, f (g y) = y := fun y => by
        dsimp [f, g]
        rw [smul_smul, hcS, one_smul]
      have hCont_g : Continuous g :=
        (continuous_const : Continuous fun _ : ℝ × ℝ => S).smul continuous_id
      have hSeg_fg : ∀ (a b y : ℝ × ℝ),
          y ∈ segment ℝ (f a) (f b) ↔ g y ∈ segment ℝ a b := by
        intro a b y
        constructor
        · rintro ⟨u, v, hu, hv, huv, rfl⟩
          refine ⟨u, v, hu, hv, huv, ?_⟩
          dsimp [f, g]
          rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
            show S * u * c = (S * c) * u by ring,
            show S * v * c = (S * c) * v by ring,
            hSc, one_mul, one_mul]
        · rintro ⟨u, v, hu, hv, huv, heq⟩
          refine ⟨u, v, hu, hv, huv, ?_⟩
          calc u • f a + v • f b
              = f (u • a + v • b) := by dsimp [f]; ext <;> dsimp <;> ring
            _ = f (g y) := by rw [heq]
            _ = y := hfg y
      let Q' : List (ℝ × ℝ) := Q.map f
      have hLen_Q' : Q'.length = Q.length := List.length_map _
      have hQ'_3 : 3 ≤ Q'.length := by omega
      have hQ'_pos : 0 < Q'.length := by omega
      have hInSq1_Q' : ∀ q' ∈ Q', |q'.1| < 1 ∧ |q'.2| < 1 := by
        intro q' hq'
        rcases List.mem_map.mp hq' with ⟨q, hq, rfl⟩
        have hle_sum : |q.1| + |q.2| ≤ norms.sum :=
          List.single_le_sum hNorms_nn (|q.1| + |q.2|) (List.mem_map.mpr ⟨q, hq, rfl⟩)
        have hlt_S : |q.1| + |q.2| < S := by dsimp [S]; linarith
        dsimp [f]
        rw [abs_mul, abs_mul, abs_of_pos hc_pos]
        have h1 : c * |q.1| ≤ c * (|q.1| + |q.2|) :=
          mul_le_mul_of_nonneg_left (by linarith [abs_nonneg q.2]) (le_of_lt hc_pos)
        have h2 : c * |q.2| ≤ c * (|q.1| + |q.2|) :=
          mul_le_mul_of_nonneg_left (by linarith [abs_nonneg q.1]) (le_of_lt hc_pos)
        have h3 : c * (|q.1| + |q.2|) < 1 := by
          calc c * (|q.1| + |q.2|) < c * S := mul_lt_mul_of_pos_left hlt_S hc_pos
            _ = 1 := hcS
        exact ⟨lt_of_le_of_lt h1 h3, lt_of_le_of_lt h2 h3⟩
      have hInSq4_Q' : ∀ q' ∈ Q', |q'.1| < 4 ∧ |q'.2| < 4 := by
        intro q' hq'
        obtain ⟨h1, h2⟩ := hInSq1_Q' q' hq'
        exact ⟨by linarith, by linarith⟩
      have hEdge_fg : ∀ y : ℝ × ℝ, y ∈ polyEdgeSet2D Q' ↔ g y ∈ polyEdgeSet2D Q := by
        intro y
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩
          let iQ : Fin Q.length := ⟨i.val, hLen_Q' ▸ i.isLt⟩
          have hg0 : Q'[i.val]'i.isLt = f (Q[iQ.val]'iQ.isLt) := List.getElem_map _
          have hg1 : Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              f (Q[(iQ.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
            simp only [Q', List.getElem_map, hLen_Q', iQ]
          rw [hg0, hg1, hSeg_fg] at hi
          exact ⟨iQ, hi⟩
        · rintro ⟨iQ, hiQ⟩
          let i : Fin Q'.length := ⟨iQ.val, hLen_Q'.symm ▸ iQ.isLt⟩
          refine ⟨i, ?_⟩
          have hg0 : Q'[i.val]'i.isLt = f (Q[iQ.val]'iQ.isLt) := List.getElem_map _
          have hg1 : Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              f (Q[(iQ.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
            simp only [Q', List.getElem_map, hLen_Q', i]
          rw [hg0, hg1, hSeg_fg]
          exact hiQ
      have hSimp_Q' : IsSimplePoly2D Q' := by
        refine ⟨hQ'_3, ?_, ?_, ?_⟩
        · intro i heq
          let iQ : Fin Q.length := ⟨i.val, hLen_Q' ▸ i.isLt⟩
          have hg0 : Q'[i.val]'i.isLt = f (Q[iQ.val]'iQ.isLt) := List.getElem_map _
          have hg1 : Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              f (Q[(iQ.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
            simp only [Q', List.getElem_map, hLen_Q', iQ]
          rw [hg0, hg1] at heq
          exact hSimp.2.1 iQ (by rw [← hgf (Q[iQ.val]'_), heq, hgf])
        · intro i y hy
          let iQ : Fin Q.length := ⟨i.val, hLen_Q' ▸ i.isLt⟩
          have hg0 : Q'[i.val]'i.isLt = f (Q[iQ.val]'iQ.isLt) := List.getElem_map _
          have hg1 : Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              f (Q[(iQ.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
            simp only [Q', List.getElem_map, hLen_Q', iQ]
          have hg2 : Q'[(i.val + 2) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              f (Q[(iQ.val + 2) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
            simp only [Q', List.getElem_map, hLen_Q', iQ]
          rcases hy with ⟨hy1, hy2⟩
          rw [hg0, hg1, hSeg_fg] at hy1
          rw [hg1, hg2, hSeg_fg] at hy2
          have hgy_eq : g y = Q[(iQ.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) :=
            hSimp.2.2.1 iQ ⟨hy1, hy2⟩
          rw [Set.mem_singleton_iff, hg1, ← hfg y, hgy_eq]
        · intro i j hij hij1 hji1
          rw [Set.disjoint_left]
          intro y hy1 hy2
          let iQ : Fin Q.length := ⟨i.val, hLen_Q' ▸ i.isLt⟩
          let jQ : Fin Q.length := ⟨j.val, hLen_Q' ▸ j.isLt⟩
          have hg_i0 : Q'[i.val]'i.isLt = f (Q[iQ.val]'iQ.isLt) := List.getElem_map _
          have hg_i1 : Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              f (Q[(iQ.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
            simp only [Q', List.getElem_map, hLen_Q', iQ]
          have hg_j0 : Q'[j.val]'j.isLt = f (Q[jQ.val]'jQ.isLt) := List.getElem_map _
          have hg_j1 : Q'[(j.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
              f (Q[(jQ.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
            simp only [Q', List.getElem_map, hLen_Q', jQ]
          rw [hg_i0, hg_i1, hSeg_fg] at hy1
          rw [hg_j0, hg_j1, hSeg_fg] at hy2
          have hij' : iQ.val ≠ jQ.val := hij
          have hij1' : (iQ.val + 1) % Q.length ≠ jQ.val := by
            change (i.val + 1) % Q.length ≠ j.val
            rwa [← hLen_Q']
          have hji1' : (jQ.val + 1) % Q.length ≠ iQ.val := by
            change (j.val + 1) % Q.length ≠ i.val
            rwa [← hLen_Q']
          exact Set.disjoint_left.mp (hSimp.2.2.2 iQ jQ hij' hij1' hji1') hy1 hy2
      have hEdgeCross_scale : ∀ a b x : ℝ × ℝ,
          edgeCrossInt (f a) (f b) (f x) = edgeCrossInt a b x := by
        intro a b x
        unfold edgeCrossInt
        dsimp [f]
        have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
        have hcond1 : (c * a.2 ≤ c * x.2 ∧ c * x.2 < c * b.2) ↔ (a.2 ≤ x.2 ∧ x.2 < b.2) :=
          ⟨fun ⟨h1, h2⟩ => ⟨(mul_le_mul_iff_right₀ hc_pos).mp h1, (mul_lt_mul_iff_right₀ hc_pos).mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨(mul_le_mul_iff_right₀ hc_pos).mpr h1, (mul_lt_mul_iff_right₀ hc_pos).mpr h2⟩⟩
        have hcond2 : ((c * x.1 - c * a.1) * (c * b.2 - c * a.2) <
            (c * b.1 - c * a.1) * (c * x.2 - c * a.2)) ↔
            ((x.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (x.2 - a.2)) := by
          rw [show (c * x.1 - c * a.1) * (c * b.2 - c * a.2) = c ^ 2 * ((x.1 - a.1) * (b.2 - a.2)) by ring,
            show (c * b.1 - c * a.1) * (c * x.2 - c * a.2) = c ^ 2 * ((b.1 - a.1) * (x.2 - a.2)) by ring]
          exact mul_lt_mul_iff_right₀ hc2_pos
        have hcond3 : (c * b.2 ≤ c * x.2 ∧ c * x.2 < c * a.2) ↔ (b.2 ≤ x.2 ∧ x.2 < a.2) :=
          ⟨fun ⟨h1, h2⟩ => ⟨(mul_le_mul_iff_right₀ hc_pos).mp h1, (mul_lt_mul_iff_right₀ hc_pos).mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨(mul_le_mul_iff_right₀ hc_pos).mpr h1, (mul_lt_mul_iff_right₀ hc_pos).mpr h2⟩⟩
        have hcond4 : ((c * x.1 - c * b.1) * (c * a.2 - c * b.2) <
            (c * a.1 - c * b.1) * (c * x.2 - c * b.2)) ↔
            ((x.1 - b.1) * (a.2 - b.2) < (a.1 - b.1) * (x.2 - b.2)) := by
          rw [show (c * x.1 - c * b.1) * (c * a.2 - c * b.2) = c ^ 2 * ((x.1 - b.1) * (a.2 - b.2)) by ring,
            show (c * a.1 - c * b.1) * (c * x.2 - c * b.2) = c ^ 2 * ((a.1 - b.1) * (x.2 - b.2)) by ring]
          exact mul_lt_mul_iff_right₀ hc2_pos
        simp only [hcond1, hcond2, hcond3, hcond4]
      have hwRay_scale : ∀ x : ℝ × ℝ, wRay Q' (f x) = wRay Q x := by
        intro x
        unfold wRay
        rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
        let eL : Fin Q.length ≃ Fin Q'.length := finCongr hLen_Q'.symm
        rw [← Equiv.sum_comp eL]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hg0 : Q'[(eL i).val]'(eL i).isLt = f (Q[i.val]'i.isLt) := by
          simp [eL, Q']
        have hg1 : Q'[((eL i).val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (eL i).isLt)) =
            f (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
          simp only [eL, Q', List.getElem_map, hLen_Q']
          rfl
        rw [hg0, hg1, hEdgeCross_scale]
      have hEdgeQ'_sub_sq1 : ∀ y ∈ polyEdgeSet2D Q', |y.1| < 1 ∧ |y.2| < 1 := by
        intro y hy
        rcases Set.mem_iUnion.mp hy with ⟨i, u, v, hu, hv, huv, rfl⟩
        obtain ⟨ha1, ha2⟩ := hInSq1_Q' _ (List.getElem_mem _)
        obtain ⟨hb1, hb2⟩ := hInSq1_Q' _ (List.getElem_mem _)
        rcases abs_lt.mp ha1 with ⟨ha1_lo, ha1_hi⟩
        rcases abs_lt.mp ha2 with ⟨ha2_lo, ha2_hi⟩
        rcases abs_lt.mp hb1 with ⟨hb1_lo, hb1_hi⟩
        rcases abs_lt.mp hb2 with ⟨hb2_lo, hb2_hi⟩
        exact ⟨abs_lt.mpr ⟨hConvLtLo hu hv huv ha1_lo hb1_lo, hConvLtHi hu hv huv ha1_hi hb1_hi⟩,
               abs_lt.mpr ⟨hConvLtLo hu hv huv ha2_lo hb2_lo, hConvLtHi hu hv huv ha2_hi hb2_hi⟩⟩
      
      obtain ⟨Φ₂, Φ₂_inv, hPA, hImgE'⟩ := ambient_pl_schoenflies_square4 Q' hSimp_Q' hInSq4_Q'
      rcases hPA with ⟨_, hCont_inv, hMaps_Φ, hMaps_inv, hLeft_Φ, hRight_Φ, hBdry4_Φ, _, _⟩
      let E' : Set (ℝ × ℝ) := polyEdgeSet2D Q'
      have hE'_sub4 : E' ⊆ closedSquare2 4 := by
        intro y hy
        obtain ⟨h1, h2⟩ := hEdgeQ'_sub_sq1 y hy
        exact ⟨by linarith, by linarith⟩
      have hMemE'_iff : ∀ y ∈ closedSquare2 4, y ∈ E' ↔ max (|(Φ₂ y).1|) (|(Φ₂ y).2|) = 2 := by
        intro y hy4
        constructor
        · intro hyE
          have hmem : Φ₂ y ∈ Φ₂ '' E' := Set.mem_image_of_mem Φ₂ hyE
          rw [hImgE'] at hmem
          exact hmem.2
        · intro hmax2
          have hmem : Φ₂ y ∈ Φ₂ '' E' := by
            rw [hImgE']
            exact ⟨hMaps_Φ hy4, hmax2⟩
          rcases hmem with ⟨z, hzE, hzeq⟩
          have hzy : z = y := by
            calc z = Φ₂_inv (Φ₂ z) := (hLeft_Φ z (hE'_sub4 hzE)).symm
              _ = Φ₂_inv (Φ₂ y) := by rw [hzeq]
              _ = y := hLeft_Φ y hy4
          rwa [← hzy]
      let U_in : Set (ℝ × ℝ) := {u : ℝ × ℝ | max (|u.1|) (|u.2|) < 2}
      let U_ann : Set (ℝ × ℝ) := {u : ℝ × ℝ | u ∈ closedSquare2 4 ∧ 2 < max (|u.1|) (|u.2|)}
      let U_far : Set (ℝ × ℝ) := {y : ℝ × ℝ | 4 ≤ max (|y.1|) (|y.2|)}
      let Ω_in : Set (ℝ × ℝ) := Φ₂_inv '' U_in
      let Ω_out : Set (ℝ × ℝ) := (Φ₂_inv '' U_ann) ∪ U_far
      have hUin_sub4 : U_in ⊆ closedSquare2 4 := by
        intro u hu
        have h1 : |u.1| < 2 := lt_of_le_of_lt (le_max_left _ _) hu
        have h2 : |u.2| < 2 := lt_of_le_of_lt (le_max_right _ _) hu
        exact ⟨by linarith, by linarith⟩
      have hUann_sub4 : U_ann ⊆ closedSquare2 4 := fun _ hu => hu.1
      have hConv_Uin : Convex ℝ U_in := by
        intro x hx y hy α β hα hβ hαβ
        have hx' : max (|x.1|) (|x.2|) < 2 := hx
        have hy' : max (|y.1|) (|y.2|) < 2 := hy
        have hx1 := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hx')
        have hx2 := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hx')
        have hy1 := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hy')
        have hy2 := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hy')
        exact max_lt
          (abs_lt.mpr ⟨hConvLtLo hα hβ hαβ hx1.1 hy1.1, hConvLtHi hα hβ hαβ hx1.2 hy1.2⟩)
          (abs_lt.mpr ⟨hConvLtLo hα hβ hαβ hx2.1 hy2.1, hConvLtHi hα hβ hαβ hx2.2 hy2.2⟩)
      have hPre_Ωin : IsPreconnected Ω_in :=
        hConv_Uin.isPreconnected.image Φ₂_inv (hCont_inv.mono hUin_sub4)
      have hPre_Uann : IsPreconnected U_ann := by
        let B_E : Set (ℝ × ℝ) := {u | 2 < u.1 ∧ u.1 ≤ 4 ∧ -4 ≤ u.2 ∧ u.2 ≤ 4}
        let B_N : Set (ℝ × ℝ) := {u | -4 ≤ u.1 ∧ u.1 ≤ 4 ∧ 2 < u.2 ∧ u.2 ≤ 4}
        let B_W : Set (ℝ × ℝ) := {u | -4 ≤ u.1 ∧ u.1 < -2 ∧ -4 ≤ u.2 ∧ u.2 ≤ 4}
        let B_S : Set (ℝ × ℝ) := {u | -4 ≤ u.1 ∧ u.1 ≤ 4 ∧ -4 ≤ u.2 ∧ u.2 < -2}
        have hPE : IsPreconnected B_E := by
          refine Convex.isPreconnected fun x hx y hy α β hα hβ hαβ =>
            ⟨hConvLtLo hα hβ hαβ hx.1 hy.1, hConvHi hα hβ hαβ hx.2.1 hy.2.1,
             hConvLo hα hβ hαβ hx.2.2.1 hy.2.2.1, hConvHi hα hβ hαβ hx.2.2.2 hy.2.2.2⟩
        have hPN : IsPreconnected B_N := by
          refine Convex.isPreconnected fun x hx y hy α β hα hβ hαβ =>
            ⟨hConvLo hα hβ hαβ hx.1 hy.1, hConvHi hα hβ hαβ hx.2.1 hy.2.1,
             hConvLtLo hα hβ hαβ hx.2.2.1 hy.2.2.1, hConvHi hα hβ hαβ hx.2.2.2 hy.2.2.2⟩
        have hPW : IsPreconnected B_W := by
          refine Convex.isPreconnected fun x hx y hy α β hα hβ hαβ =>
            ⟨hConvLo hα hβ hαβ hx.1 hy.1, hConvLtHi hα hβ hαβ hx.2.1 hy.2.1,
             hConvLo hα hβ hαβ hx.2.2.1 hy.2.2.1, hConvHi hα hβ hαβ hx.2.2.2 hy.2.2.2⟩
        have hPS : IsPreconnected B_S := by
          refine Convex.isPreconnected fun x hx y hy α β hα hβ hαβ =>
            ⟨hConvLo hα hβ hαβ hx.1 hy.1, hConvHi hα hβ hαβ hx.2.1 hy.2.1,
             hConvLo hα hβ hαβ hx.2.2.1 hy.2.2.1, hConvLtHi hα hβ hαβ hx.2.2.2 hy.2.2.2⟩
        have hEN : IsPreconnected (B_E ∪ B_N) :=
          hPE.union (3, 3) (by dsimp [B_E]; norm_num) (by dsimp [B_N]; norm_num) hPN
        have hENW : IsPreconnected ((B_E ∪ B_N) ∪ B_W) :=
          hEN.union (-3, 3) (Or.inr (by dsimp [B_N]; norm_num)) (by dsimp [B_W]; norm_num) hPW
        have hENWS : IsPreconnected (((B_E ∪ B_N) ∪ B_W) ∪ B_S) :=
          hENW.union (-3, -3) (Or.inr (by dsimp [B_W]; norm_num)) (by dsimp [B_S]; norm_num) hPS
        have hEq : U_ann = (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
          ext u
          simp only [U_ann, closedSquare2, B_E, B_N, B_W, B_S, Set.mem_setOf_eq, Set.mem_union]
          constructor
          · rintro ⟨⟨hu1, hu2⟩, hmax⟩
            rcases abs_le.mp hu1 with ⟨hu1_lo, hu1_hi⟩
            rcases abs_le.mp hu2 with ⟨hu2_lo, hu2_hi⟩
            rcases lt_max_iff.mp hmax with h1 | h2
            · rcases lt_abs.mp h1 with hpos | hneg
              · left; left; left; exact ⟨hpos, hu1_hi, hu2_lo, hu2_hi⟩
              · left; right; exact ⟨hu1_lo, by linarith, hu2_lo, hu2_hi⟩
            · rcases lt_abs.mp h2 with hpos | hneg
              · left; left; right; exact ⟨hu1_lo, hu1_hi, hpos, hu2_hi⟩
              · right; exact ⟨hu1_lo, hu1_hi, hu2_lo, by linarith⟩
          · rintro (((hE | hN) | hW) | hS)
            · exact ⟨⟨abs_le.mpr ⟨by linarith [hE.1], hE.2.1⟩, abs_le.mpr ⟨hE.2.2.1, hE.2.2.2⟩⟩,
                lt_of_lt_of_le (by linarith [le_abs_self u.1, hE.1]) (le_max_left _ _)⟩
            · exact ⟨⟨abs_le.mpr ⟨hN.1, hN.2.1⟩, abs_le.mpr ⟨by linarith [hN.2.2.1], hN.2.2.2⟩⟩,
                lt_of_lt_of_le (by linarith [le_abs_self u.2, hN.2.2.1]) (le_max_right _ _)⟩
            · exact ⟨⟨abs_le.mpr ⟨hW.1, by linarith [hW.2.1]⟩, abs_le.mpr ⟨hW.2.2.1, hW.2.2.2⟩⟩,
                lt_of_lt_of_le (by linarith [neg_le_abs u.1, hW.2.1]) (le_max_left _ _)⟩
            · exact ⟨⟨abs_le.mpr ⟨hS.1, hS.2.1⟩, abs_le.mpr ⟨hS.2.2.1, by linarith [hS.2.2.2]⟩⟩,
                lt_of_lt_of_le (by linarith [neg_le_abs u.2, hS.2.2.2]) (le_max_right _ _)⟩
        rw [hEq]
        exact hENWS
      have hPre_Ufar : IsPreconnected U_far := by
        let H_E : Set (ℝ × ℝ) := {y | 4 ≤ y.1}
        let H_N : Set (ℝ × ℝ) := {y | 4 ≤ y.2}
        let H_W : Set (ℝ × ℝ) := {y | y.1 ≤ -4}
        let H_S : Set (ℝ × ℝ) := {y | y.2 ≤ -4}
        have hPE : IsPreconnected H_E :=
          Convex.isPreconnected fun x hx y hy α β hα hβ hαβ => hConvLo hα hβ hαβ hx hy
        have hPN : IsPreconnected H_N :=
          Convex.isPreconnected fun x hx y hy α β hα hβ hαβ => hConvLo hα hβ hαβ hx hy
        have hPW : IsPreconnected H_W :=
          Convex.isPreconnected fun x hx y hy α β hα hβ hαβ => hConvHi hα hβ hαβ hx hy
        have hPS : IsPreconnected H_S :=
          Convex.isPreconnected fun x hx y hy α β hα hβ hαβ => hConvHi hα hβ hαβ hx hy
        have hEN : IsPreconnected (H_E ∪ H_N) :=
          hPE.union (4, 4) (by dsimp [H_E]; norm_num) (by dsimp [H_N]; norm_num) hPN
        have hENW : IsPreconnected ((H_E ∪ H_N) ∪ H_W) :=
          hEN.union (-4, 4) (Or.inr (by dsimp [H_N]; norm_num)) (by dsimp [H_W]; norm_num) hPW
        have hENWS : IsPreconnected (((H_E ∪ H_N) ∪ H_W) ∪ H_S) :=
          hENW.union (-4, -4) (Or.inr (by dsimp [H_W]; norm_num)) (by dsimp [H_S]; norm_num) hPS
        have hEq : U_far = (((H_E ∪ H_N) ∪ H_W) ∪ H_S) := by
          ext y
          simp only [U_far, H_E, H_N, H_W, H_S, Set.mem_setOf_eq, Set.mem_union]
          constructor
          · intro hmax
            rcases le_max_iff.mp hmax with h1 | h2
            · rcases le_abs.mp h1 with hp | hn
              · left; left; left; exact hp
              · left; right; linarith
            · rcases le_abs.mp h2 with hp | hn
              · left; left; right; exact hp
              · right; linarith
          · rintro (((hE | hN) | hW) | hS)
            · exact le_trans (by linarith [le_abs_self y.1]) (le_max_left _ _)
            · exact le_trans (by linarith [le_abs_self y.2]) (le_max_right _ _)
            · exact le_trans (by linarith [neg_le_abs y.1]) (le_max_left _ _)
            · exact le_trans (by linarith [neg_le_abs y.2]) (le_max_right _ _)
        rw [hEq]
        exact hENWS
      have hPre_Ωout : IsPreconnected Ω_out := by
        have hPre_img : IsPreconnected (Φ₂_inv '' U_ann) :=
          hPre_Uann.image Φ₂_inv (hCont_inv.mono hUann_sub4)
        have h40_sq4 : ((4 : ℝ), (0 : ℝ)) ∈ closedSquare2 4 := by
          simp [closedSquare2]
        have h40_max : max (|((4 : ℝ), (0 : ℝ)).1|) (|((4 : ℝ), (0 : ℝ)).2|) = 4 := by norm_num
        have h40_ann : ((4 : ℝ), (0 : ℝ)) ∈ U_ann := ⟨h40_sq4, by rw [h40_max]; norm_num⟩
        have h40_fix : Φ₂_inv (4, 0) = (4, 0) := by
          calc Φ₂_inv (4, 0) = Φ₂_inv (Φ₂ (4, 0)) := by rw [hBdry4_Φ (4, 0) h40_sq4 h40_max]
            _ = (4, 0) := hLeft_Φ (4, 0) h40_sq4
        exact hPre_img.union (4, 0) ⟨(4, 0), h40_ann, h40_fix⟩
          (by dsimp [U_far]; rw [h40_max]) hPre_Ufar
      have hDisj_in_E' : Disjoint Ω_in E' := by
        rw [Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ hyE
        have hy4 : Φ₂_inv u ∈ closedSquare2 4 := hMaps_inv (hUin_sub4 hu)
        have hmax2 := (hMemE'_iff (Φ₂_inv u) hy4).mp hyE
        rw [hRight_Φ u (hUin_sub4 hu)] at hmax2
        have hlt2 : max (|u.1|) (|u.2|) < 2 := hu
        linarith
      have hDisj_out_E' : Disjoint Ω_out E' := by
        rw [Set.disjoint_left]
        rintro y (⟨u, hu, rfl⟩ | hy_far) hyE
        · have hy4 : Φ₂_inv u ∈ closedSquare2 4 := hMaps_inv hu.1
          have hmax2 := (hMemE'_iff (Φ₂_inv u) hy4).mp hyE
          rw [hRight_Φ u hu.1] at hmax2
          linarith [hu.2]
        · obtain ⟨hy1, hy2⟩ := hEdgeQ'_sub_sq1 y hyE
          have hlt1 : max (|y.1|) (|y.2|) < 1 := max_lt hy1 hy2
          have hge4 : 4 ≤ max (|y.1|) (|y.2|) := hy_far
          linarith
      have hDisj_in_out : Disjoint Ω_in Ω_out := by
        rw [Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ (⟨v, hv, heq⟩ | hy_far)
        · have huv : v = u := by
            calc v = Φ₂ (Φ₂_inv v) := (hRight_Φ v hv.1).symm
              _ = Φ₂ (Φ₂_inv u) := by rw [heq]
              _ = u := hRight_Φ u (hUin_sub4 hu)
          rw [huv] at hv
          have hlt2 : max (|u.1|) (|u.2|) < 2 := hu
          linarith [hv.2]
        · have hy4 : Φ₂_inv u ∈ closedSquare2 4 := hMaps_inv (hUin_sub4 hu)
          have hle4 : max (|(Φ₂_inv u).1|) (|(Φ₂_inv u).2|) ≤ 4 := max_le hy4.1 hy4.2
          have heq4 : max (|(Φ₂_inv u).1|) (|(Φ₂_inv u).2|) = 4 := le_antisymm hle4 hy_far
          have hfix : Φ₂ (Φ₂_inv u) = Φ₂_inv u := hBdry4_Φ (Φ₂_inv u) hy4 heq4
          rw [hRight_Φ u (hUin_sub4 hu)] at hfix
          rw [← hfix] at heq4
          have hlt2 : max (|u.1|) (|u.2|) < 2 := hu
          linarith
      have hComplE' : E'ᶜ = Ω_in ∪ Ω_out := by
        ext y
        constructor
        · intro hyNotE
          by_cases hfar : 4 ≤ max (|y.1|) (|y.2|)
          · exact Or.inr (Or.inr hfar)
          · push_neg at hfar
            have hy4 : y ∈ closedSquare2 4 :=
              ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hfar),
               le_of_lt (lt_of_le_of_lt (le_max_right _ _) hfar)⟩
            have hne2 : max (|(Φ₂ y).1|) (|(Φ₂ y).2|) ≠ 2 :=
              fun h2 => hyNotE ((hMemE'_iff y hy4).mpr h2)
            rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
            · exact Or.inl ⟨Φ₂ y, hlt2, hLeft_Φ y hy4⟩
            · exact Or.inr (Or.inl ⟨Φ₂ y, ⟨hMaps_Φ hy4, hgt2⟩, hLeft_Φ y hy4⟩)
        · rintro (hy_in | hy_out)
          · exact Set.disjoint_left.mp hDisj_in_E' hy_in
          · exact Set.disjoint_left.mp hDisj_out_E' hy_out
      have h05_out : ((0 : ℝ), (5 : ℝ)) ∈ Ω_out := Or.inr (by dsimp [U_far]; norm_num)
      have hw05 : wRay Q' (0, 5) = 0 := by
        unfold wRay
        have hAll0 : ∀ x ∈ (List.finRange Q'.length).map (fun i =>
            edgeCrossInt (Q'[i.val]'i.isLt)
              (Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ hQ'_pos)) (0, 5)), x = 0 := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
          have ha := (hInSq1_Q' (Q'[i.val]'i.isLt) (List.getElem_mem i.isLt)).2
          have hb := (hInSq1_Q' (Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ hQ'_pos))
            (List.getElem_mem (Nat.mod_lt _ hQ'_pos))).2
          have ha_lt : (Q'[i.val]'i.isLt).2 < 5 := by linarith [(abs_lt.mp ha).2]
          have hb_lt : (Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ hQ'_pos)).2 < 5 := by
            linarith [(abs_lt.mp hb).2]
          unfold edgeCrossInt
          split_ifs with h1 h2 h3
          · linarith [h1.2]
          · rfl
          · linarith [h3.2]
          · rfl
          · rfl
        exact List.sum_eq_zero hAll0
      have hw_out : ∀ y ∈ Ω_out, wRay Q' y = 0 := fun y hy =>
        (hConst Q' hQ'_3 Ω_out hPre_Ωout hDisj_out_E' y hy (0, 5) h05_out).trans hw05
      have h00_in : Φ₂_inv (0, 0) ∈ Ω_in := ⟨(0, 0), by dsimp [U_in]; norm_num, rfl⟩
      let ε_Q : ℤ := wRay Q' (Φ₂_inv (0, 0))
      have hw_in : ∀ y ∈ Ω_in, wRay Q' y = ε_Q := fun y hy =>
        hConst Q' hQ'_3 Ω_in hPre_Ωin hDisj_in_E' y hy (Φ₂_inv (0, 0)) h00_in
      obtain ⟨δ₀, hδ₀_pos, hδ₀_jump⟩ := hJump Q' hSimp_Q' ⟨0, hQ'_pos⟩
      obtain ⟨hp_pos_not, hp_neg_not, hdiff1⟩ :=
        hδ₀_jump (δ₀ / 2) (by linarith) (by linarith)
      let p_pos := ((1 / 2 : ℝ) • Q'[0]'hQ'_pos +
        (1 / 2 : ℝ) • Q'[(0 + 1) % Q'.length]'(Nat.mod_lt _ hQ'_pos)) +
        (δ₀ / 2) • (-((Q'[(0 + 1) % Q'.length]'(Nat.mod_lt _ hQ'_pos)).2 - (Q'[0]'hQ'_pos).2),
                     (Q'[(0 + 1) % Q'.length]'(Nat.mod_lt _ hQ'_pos)).1 - (Q'[0]'hQ'_pos).1)
      let p_neg := ((1 / 2 : ℝ) • Q'[0]'hQ'_pos +
        (1 / 2 : ℝ) • Q'[(0 + 1) % Q'.length]'(Nat.mod_lt _ hQ'_pos)) -
        (δ₀ / 2) • (-((Q'[(0 + 1) % Q'.length]'(Nat.mod_lt _ hQ'_pos)).2 - (Q'[0]'hQ'_pos).2),
                     (Q'[(0 + 1) % Q'.length]'(Nat.mod_lt _ hQ'_pos)).1 - (Q'[0]'hQ'_pos).1)
      have hp_pos_mem : p_pos ∈ Ω_in ∪ Ω_out := by
        rw [← hComplE']
        exact hp_pos_not
      have hp_neg_mem : p_neg ∈ Ω_in ∪ Ω_out := by
        rw [← hComplE']
        exact hp_neg_not
      have hε_cases : ε_Q = 1 ∨ ε_Q = -1 := by
        rcases hp_pos_mem with hpos_in | hpos_out <;> rcases hp_neg_mem with hneg_in | hneg_out
        · rw [hw_in _ hpos_in, hw_in _ hneg_in] at hdiff1; omega
        · rw [hw_in _ hpos_in, hw_out _ hneg_out] at hdiff1; exact Or.inl (by omega)
        · rw [hw_out _ hpos_out, hw_in _ hneg_in] at hdiff1; exact Or.inr (by omega)
        · rw [hw_out _ hpos_out, hw_out _ hneg_out] at hdiff1; omega
      have hε_ne0 : ε_Q ≠ 0 := by rcases hε_cases with h | h <;> omega
      have hInt_Q'_eq : jordanInt2D Q' = Ω_in := by
        ext y
        constructor
        · rintro ⟨hy_notE, hy_wne⟩
          rcases (hComplE' ▸ hy_notE : y ∈ Ω_in ∪ Ω_out) with hy_in | hy_out
          · exact hy_in
          · exact absurd (hw_out y hy_out) hy_wne
        · intro hy_in
          exact ⟨Set.disjoint_left.mp hDisj_in_E' hy_in, (hw_in y hy_in) ▸ hε_ne0⟩
      have hOut_Q'_eq : (jordanDisk2D Q')ᶜ = Ω_out := by
        ext y
        rw [hComplDisk Q' y]
        constructor
        · rintro ⟨hy_notE, hy_w0⟩
          rcases (hComplE' ▸ hy_notE : y ∈ Ω_in ∪ Ω_out) with hy_in | hy_out
          · exfalso; rw [hw_in y hy_in] at hy_w0; exact hε_ne0 hy_w0
          · exact hy_out
        · intro hy_out
          exact ⟨Set.disjoint_left.mp hDisj_out_E' hy_out, hw_out y hy_out⟩
      have hInt_Q_img : jordanInt2D Q = g '' jordanInt2D Q' := by
        ext x
        constructor
        · rintro ⟨hx_not, hx_wne⟩
          refine ⟨f x, ⟨?_, ?_⟩, hgf x⟩
          · intro hfE
            have hgE := (hEdge_fg (f x)).mp hfE
            rw [hgf x] at hgE
            exact hx_not hgE
          · rwa [hwRay_scale x]
        · rintro ⟨y, ⟨hy_not, hy_wne⟩, rfl⟩
          refine ⟨fun hgE => hy_not ((hEdge_fg y).mpr hgE), ?_⟩
          rw [← hwRay_scale (g y), hfg y]
          exact hy_wne
      have hOut_Q_img : (jordanDisk2D Q)ᶜ = g '' (jordanDisk2D Q')ᶜ := by
        ext x
        rw [hComplDisk Q x]
        constructor
        · rintro ⟨hx_not, hx_w0⟩
          refine ⟨f x, (hComplDisk Q' (f x)).mpr ⟨?_, ?_⟩, hgf x⟩
          · intro hfE
            have hgE := (hEdge_fg (f x)).mp hfE
            rw [hgf x] at hgE
            exact hx_not hgE
          · rwa [hwRay_scale x]
        · rintro ⟨y, hy_out, rfl⟩
          obtain ⟨hy_not, hy_w0⟩ := (hComplDisk Q' y).mp hy_out
          refine ⟨fun hgE => hy_not ((hEdge_fg y).mpr hgE), ?_⟩
          rw [← hwRay_scale (g y), hfg y]
          exact hy_w0
      refine ⟨hOpenInt, hOpenOut, ?_, ?_, hPreEdge, ε_Q, hε_cases, ?_⟩
      · rw [hInt_Q_img, hInt_Q'_eq]
        exact hPre_Ωin.image g hCont_g.continuousOn
      · rw [hOut_Q_img, hOut_Q'_eq]
        exact hPre_Ωout.image g hCont_g.continuousOn
      · intro x hx_not
        have hf_not : f x ∉ E' := by
          intro hfE
          have hgE := (hEdge_fg (f x)).mp hfE
          rw [hgf x] at hgE
          exact hx_not hgE
        rw [← hwRay_scale x]
        rcases (hComplE' ▸ hf_not : f x ∈ Ω_in ∪ Ω_out) with hf_in | hf_out
        · exact Or.inr (hw_in (f x) hf_in)
        · exact Or.inl (hw_out (f x) hf_out)
    refine ⟨hPart1, ?_⟩
    intro Q₁ Q₂ p_in p_out t₁ t₂ hSimp₁ hSimp₂ hDisjE ht₁_pos ht₁₂ ht₂_lt1 γ
    rintro ⟨hpin₁, hpin₂, hpout₁, hpout₂, hγt₁, hUniq₁, hγt₂, hUniq₂⟩
    obtain ⟨hOpenI₁, hOpenO₁, hPreI₁, _, hPreE₁, _⟩ := hPart1 Q₁ hSimp₁
    obtain ⟨hOpenI₂, hOpenO₂, _, _, hPreE₂, _⟩ := hPart1 Q₂ hSimp₂
    have hDisjIO₁ : Disjoint (jordanInt2D Q₁) (jordanDisk2D Q₁)ᶜ :=
      Set.disjoint_left.mpr fun x hxI hxO => hxO (Or.inr hxI)
    have hDisjIO₂ : Disjoint (jordanInt2D Q₂) (jordanDisk2D Q₂)ᶜ :=
      Set.disjoint_left.mpr fun x hxI hxO => hxO (Or.inr hxI)
    have hCompl_sub₁ : (polyEdgeSet2D Q₁)ᶜ ⊆ (jordanDisk2D Q₁)ᶜ ∪ jordanInt2D Q₁ := by
      intro x hxNotE
      by_cases hw : wRay Q₁ x = 0
      · exact Or.inl ((hComplDisk Q₁ x).mpr ⟨hxNotE, hw⟩)
      · exact Or.inr ⟨hxNotE, hw⟩
    have hCompl_sub₂ : (polyEdgeSet2D Q₂)ᶜ ⊆ jordanInt2D Q₂ ∪ (jordanDisk2D Q₂)ᶜ := by
      intro x hxNotE
      by_cases hw : wRay Q₂ x = 0
      · exact Or.inr ((hComplDisk Q₂ x).mpr ⟨hxNotE, hw⟩)
      · exact Or.inl ⟨hxNotE, hw⟩
    have hCont_γ : Continuous γ :=
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hγ0 : γ 0 = p_in := by dsimp [γ]; simp
    have hγ1 : γ 1 = p_out := by dsimp [γ]; simp
    
    have hγt₁_in_I₂ : γ t₁ ∈ jordanInt2D Q₂ := by
      let S_in : Set (ℝ × ℝ) := γ '' Set.Ico 0 t₂
      have hPre_Sin : IsPreconnected S_in :=
        (convex_Ico 0 t₂).isPreconnected.image γ hCont_γ.continuousOn
      have hDisj_Sin : Disjoint S_in (polyEdgeSet2D Q₂) := by
        rw [Set.disjoint_left]
        rintro _ ⟨t, ht, rfl⟩ hmemE₂
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
        have heq := hUniq₂ t ht_Icc hmemE₂
        linarith [ht.2]
      have h0_mem : γ 0 ∈ S_in := ⟨0, ⟨le_rfl, by linarith⟩, rfl⟩
      have ht₁_mem : γ t₁ ∈ S_in := ⟨t₁, ⟨le_of_lt ht₁_pos, ht₁₂⟩, rfl⟩
      have hw_eq : wRay Q₂ (γ t₁) = wRay Q₂ p_in := by
        rw [← hγ0]
        exact hConst Q₂ hSimp₂.1 S_in hPre_Sin hDisj_Sin (γ t₁) ht₁_mem (γ 0) h0_mem
      exact ⟨Set.disjoint_left.mp hDisj_Sin ht₁_mem, hw_eq ▸ hpin₂.2⟩
    
    have hγt₂_in_O₁ : γ t₂ ∈ (jordanDisk2D Q₁)ᶜ := by
      let S_out : Set (ℝ × ℝ) := γ '' Set.Ioc t₁ 1
      have hPre_Sout : IsPreconnected S_out :=
        (convex_Ioc t₁ 1).isPreconnected.image γ hCont_γ.continuousOn
      have hDisj_Sout : Disjoint S_out (polyEdgeSet2D Q₁) := by
        rw [Set.disjoint_left]
        rintro _ ⟨t, ht, rfl⟩ hmemE₁
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
        have heq := hUniq₁ t ht_Icc hmemE₁
        linarith [ht.1]
      have h1_mem : γ 1 ∈ S_out := ⟨1, ⟨by linarith, le_rfl⟩, rfl⟩
      have ht₂_mem : γ t₂ ∈ S_out := ⟨t₂, ⟨ht₁₂, le_of_lt ht₂_lt1⟩, rfl⟩
      have hw_eq : wRay Q₁ (γ t₂) = wRay Q₁ p_out := by
        rw [← hγ1]
        exact hConst Q₁ hSimp₁.1 S_out hPre_Sout hDisj_Sout (γ t₂) ht₂_mem (γ 1) h1_mem
      have hpout₁_w0 : wRay Q₁ p_out = 0 := ((hComplDisk Q₁ p_out).mp hpout₁).2
      exact (hComplDisk Q₁ (γ t₂)).mpr
        ⟨Set.disjoint_left.mp hDisj_Sout ht₂_mem, hw_eq.trans hpout₁_w0⟩
    
    have hE₁_sub_I₂ : polyEdgeSet2D Q₁ ⊆ jordanInt2D Q₂ := by
      have hSub : polyEdgeSet2D Q₁ ⊆ jordanInt2D Q₂ ∪ (jordanDisk2D Q₂)ᶜ :=
        fun x hx => hCompl_sub₂ (Set.disjoint_left.mp hDisjE hx)
      exact hPreE₁.subset_left_of_subset_union hOpenI₂ hOpenO₂ hDisjIO₂ hSub
        ⟨γ t₁, hγt₁, hγt₁_in_I₂⟩
    
    have hE₂_sub_O₁ : polyEdgeSet2D Q₂ ⊆ (jordanDisk2D Q₁)ᶜ := by
      have hSub : polyEdgeSet2D Q₂ ⊆ (jordanDisk2D Q₁)ᶜ ∪ jordanInt2D Q₁ :=
        fun x hx => hCompl_sub₁ (Set.disjoint_right.mp hDisjE hx)
      exact hPreE₂.subset_left_of_subset_union hOpenO₁ hOpenI₁ hDisjIO₁.symm hSub
        ⟨γ t₂, hγt₂, hγt₂_in_O₁⟩
    
    have hI₁_sub_I₂ : jordanInt2D Q₁ ⊆ jordanInt2D Q₂ := by
      have hSub : jordanInt2D Q₁ ⊆ jordanInt2D Q₂ ∪ (jordanDisk2D Q₂)ᶜ := by
        intro x hxI₁
        apply hCompl_sub₂
        intro hxE₂
        exact hE₂_sub_O₁ hxE₂ (Or.inr hxI₁)
      exact hPreI₁.subset_left_of_subset_union hOpenI₂ hOpenO₂ hDisjIO₂ hSub
        ⟨p_in, hpin₁, hpin₂⟩
    exact Set.union_subset hE₁_sub_I₂ hI₁_sub_I₂
  have h_s4 :
      ∀ (Γ₀ : List (ℝ × ℝ)) (δ₀ ε_raw δ_jump σ_n : ℝ) (M_pos M_neg : ℕ)
        (owner_pos : Fin M_pos → Fin Γ₀.length) (m₀_pos : Fin M_pos)
        (owner_neg : Fin M_neg → Fin Γ₀.length) (m₀_neg : Fin M_neg)
        (G_pos : ℝ → ℝ → Fin M_pos → ℝ × ℝ)
        (G_neg : ℝ → ℝ → Fin M_neg → ℝ × ℝ),
        IsSimplePoly2D Γ₀ →
        0 < ε_raw → 0 < δ_jump → (σ_n = 1 ∨ σ_n = -1) →
        3 ≤ M_pos → 3 ≤ M_neg →
        (let a₀ : ℝ × ℝ := Γ₀.getD 0 (0, 0)
         let b₀ : ℝ × ℝ := Γ₀.getD 1 (0, 0)
         let m_mid : ℝ × ℝ := (1 / 2 : ℝ) • a₀ + (1 / 2 : ℝ) • b₀
         let nL : ℝ × ℝ := (-(b₀.2 - a₀.2), b₀.1 - a₀.1)
         (∀ δ : ℝ, 0 < δ → δ < δ_jump →
           m_mid + δ • nL ∉ polyEdgeSet2D Γ₀ ∧ m_mid - δ • nL ∉ polyEdgeSet2D Γ₀) →
         (∀ m : Fin M_pos,
           ContinuousOn (fun p : ℝ × ℝ => G_pos p.1 p.2 m)
             (Set.Icc 0 ε_raw ×ˢ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw))) →
         (∀ m : Fin M_neg,
           ContinuousOn (fun p : ℝ × ℝ => G_neg p.1 p.2 m)
             (Set.Icc (-ε_raw) 0 ×ˢ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw))) →
         (∀ m : Fin M_pos,
           let mp1 : Fin M_pos := ⟨(m.val + 1) % M_pos, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
           (owner_pos mp1 = owner_pos m ∨
             (owner_pos mp1).val = ((owner_pos m).val + 1) % Γ₀.length) ∧
           G_pos 0 δ₀ m = Γ₀[(owner_pos m).val]'(owner_pos m).isLt) →
         (∀ k : Fin Γ₀.length,
           ∃! m : Fin M_pos,
             let mp1 : Fin M_pos := ⟨(m.val + 1) % M_pos, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
             owner_pos m = k ∧ (owner_pos mp1).val = (k.val + 1) % Γ₀.length) →
         (owner_pos m₀_pos).val = 0 ∧
           (owner_pos ⟨(m₀_pos.val + 1) % M_pos,
             Nat.mod_lt _ (Nat.zero_lt_of_lt m₀_pos.isLt)⟩).val = 1 % Γ₀.length →
         (∀ m : Fin M_neg,
           let mp1 : Fin M_neg := ⟨(m.val + 1) % M_neg, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
           (owner_neg mp1 = owner_neg m ∨
             (owner_neg mp1).val = ((owner_neg m).val + 1) % Γ₀.length) ∧
           G_neg 0 δ₀ m = Γ₀[(owner_neg m).val]'(owner_neg m).isLt) →
         (∀ k : Fin Γ₀.length,
           ∃! m : Fin M_neg,
             let mp1 : Fin M_neg := ⟨(m.val + 1) % M_neg, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
             owner_neg m = k ∧ (owner_neg mp1).val = (k.val + 1) % Γ₀.length) →
         (owner_neg m₀_neg).val = 0 ∧
           (owner_neg ⟨(m₀_neg.val + 1) % M_neg,
             Nat.mod_lt _ (Nat.zero_lt_of_lt m₀_neg.isLt)⟩).val = 1 % Γ₀.length →
         (∀ c ∈ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw),
           G_pos 0 c m₀_pos = G_neg 0 c m₀_neg ∧
           G_pos 0 c ⟨(m₀_pos.val + 1) % M_pos, Nat.mod_lt _ (Nat.zero_lt_of_lt m₀_pos.isLt)⟩ =
             G_neg 0 c ⟨(m₀_neg.val + 1) % M_neg, Nat.mod_lt _ (Nat.zero_lt_of_lt m₀_neg.isLt)⟩) →
         ∃ (δ_seg r_pts ε_nest : ℝ) (t_cross : ℝ → ℝ → ℝ),
           0 < δ_seg ∧ δ_seg < δ_jump ∧ 0 < r_pts ∧ ε_nest ∈ Set.Ioc (0 : ℝ) ε_raw ∧
           let p_in : ℝ × ℝ := m_mid + (σ_n * δ_seg) • nL
           let p_out : ℝ × ℝ := m_mid - (σ_n * δ_seg) • nL
           let γ : ℝ → ℝ × ℝ := fun t => (1 - t) • p_in + t • p_out
           (∀ q ∈ polyEdgeSet2D Γ₀, r_pts ≤ ‖p_in - q‖ ∧ r_pts ≤ ‖p_out - q‖) ∧
           ContinuousOn (fun p : ℝ × ℝ => t_cross p.1 p.2)
             (Set.Icc (-ε_nest) ε_nest ×ˢ Set.Icc (δ₀ - ε_nest) (δ₀ + ε_nest)) ∧
           ∀ c ∈ Set.Icc (δ₀ - ε_nest) (δ₀ + ε_nest),
             (∀ s ∈ Set.Icc (0 : ℝ) ε_nest, ∀ m : Fin M_pos,
               ‖G_pos s c m - Γ₀[(owner_pos m).val]'(owner_pos m).isLt‖ ≤ r_pts / 2) ∧
             (∀ s ∈ Set.Icc (-ε_nest) 0, ∀ m : Fin M_neg,
               ‖G_neg s c m - Γ₀[(owner_neg m).val]'(owner_neg m).isLt‖ ≤ r_pts / 2) ∧
             (∀ s ∈ Set.Icc (-ε_nest) ε_nest,
               let Γ_sc : List (ℝ × ℝ) :=
                 if 0 ≤ s then List.ofFn (G_pos s c) else List.ofFn (G_neg s c)
               t_cross s c ∈ Set.Ioo (0 : ℝ) 1 ∧
               γ (t_cross s c) ∈ polyEdgeSet2D Γ_sc ∧
               (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ polyEdgeSet2D Γ_sc → t = t_cross s c))) := by
    intro Γ₀ δ₀ ε_raw δ_jump σ_n M_pos M_neg owner_pos m₀_pos owner_neg m₀_neg G_pos G_neg
      hSimp hε_raw hδ_jump hσ_n hM_pos hM_neg
      a₀ b₀ m_mid nL hJump_avoid hCont_pos hCont_neg hStep_pos hUniq_pos hm0_pos
      hStep_neg hUniq_neg hm0_neg hGlue0
    have hL3 : 3 ≤ Γ₀.length := hSimp.1
    have h0 : 0 < Γ₀.length := by omega
    have h1 : 1 < Γ₀.length := by omega
    have h1_mod : 1 % Γ₀.length = 1 := Nat.mod_eq_of_lt h1
    have ha₀_eq : a₀ = Γ₀[0]'h0 := List.getD_eq_getElem Γ₀ (0, 0) h0
    have hb₀_eq : b₀ = Γ₀[1]'h1 := List.getD_eq_getElem Γ₀ (0, 0) h1
    have ha₀_ne_b₀ : a₀ ≠ b₀ := by
      rw [ha₀_eq, hb₀_eq]
      have hne := hSimp.2.1 ⟨0, h0⟩
      simpa only [Nat.zero_add, h1_mod] using hne
    have hnL_ne : nL ≠ (0, 0) := by
      intro hzero
      have hfst : -(b₀.2 - a₀.2) = 0 := congrArg Prod.fst hzero
      have hsnd : b₀.1 - a₀.1 = 0 := congrArg Prod.snd hzero
      exact ha₀_ne_b₀ (Prod.ext (by linarith) (by linarith))
    have hnL_pos : 0 < ‖nL‖ := norm_pos_iff.mpr hnL_ne
    have hSq_pos : 0 < (b₀.1 - a₀.1) ^ 2 + (b₀.2 - a₀.2) ^ 2 := by
      by_contra hle
      have h0_1 : (b₀.1 - a₀.1) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (b₀.2 - a₀.2)]
      have h0_2 : (b₀.2 - a₀.2) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (b₀.1 - a₀.1)]
      have heq1 : b₀.1 = a₀.1 := by nlinarith [sq_nonneg (b₀.1 - a₀.1)]
      have heq2 : b₀.2 = a₀.2 := by nlinarith [sq_nonneg (b₀.2 - a₀.2)]
      exact ha₀_ne_b₀ (Prod.ext heq1.symm heq2.symm)
    have hClosedSeg : ∀ p q : ℝ × ℝ, IsClosed (segment ℝ p q) := by
      intro p q
      rw [segment_eq_image ℝ p q]
      exact (isCompact_Icc.image
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).isClosed
    have hClosedEdge : IsClosed (polyEdgeSet2D Γ₀) := by
      unfold polyEdgeSet2D
      exact isClosed_iUnion_of_finite fun i => hClosedSeg _ _
    
    let K_obs : Set (ℝ × ℝ) :=
      ({a₀} ∪ {b₀}) ∪
        ⋃ k : Fin Γ₀.length,
          if k.val = 0 then ∅
          else segment ℝ (Γ₀[k.val]'k.isLt) (Γ₀[(k.val + 1) % Γ₀.length]'(Nat.mod_lt _ h0))
    have hClosed_Kobs : IsClosed K_obs := by
      refine (isClosed_singleton.union isClosed_singleton).union (isClosed_iUnion_of_finite fun k => ?_)
      split_ifs
      · exact isClosed_empty
      · exact hClosedSeg _ _
    have hm_in_seg0 : m_mid ∈ segment ℝ (Γ₀[0]'h0)
        (Γ₀[(0 + 1) % Γ₀.length]'(Nat.mod_lt _ h0)) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      have hb_mod : Γ₀[(0 + 1) % Γ₀.length]'(Nat.mod_lt _ h0) = b₀ := by
        simp only [Nat.zero_add, h1_mod, hb₀_eq]
      rw [← ha₀_eq, hb_mod]
    have hm_ne_a₀ : m_mid ≠ a₀ := by
      intro heq
      have h1' : (1 / 2 : ℝ) * a₀.1 + (1 / 2 : ℝ) * b₀.1 = a₀.1 := congrArg Prod.fst heq
      have h2' : (1 / 2 : ℝ) * a₀.2 + (1 / 2 : ℝ) * b₀.2 = a₀.2 := congrArg Prod.snd heq
      exact ha₀_ne_b₀ (Prod.ext (by linarith) (by linarith))
    have hm_ne_b₀ : m_mid ≠ b₀ := by
      intro heq
      have h1' : (1 / 2 : ℝ) * a₀.1 + (1 / 2 : ℝ) * b₀.1 = b₀.1 := congrArg Prod.fst heq
      have h2' : (1 / 2 : ℝ) * a₀.2 + (1 / 2 : ℝ) * b₀.2 = b₀.2 := congrArg Prod.snd heq
      exact ha₀_ne_b₀ (Prod.ext (by linarith) (by linarith))
    have hm_not_Kobs : m_mid ∉ K_obs := by
      rintro ((hma | hmb) | hUnion)
      · exact hm_ne_a₀ hma
      · exact hm_ne_b₀ hmb
      · rcases Set.mem_iUnion.mp hUnion with ⟨k, hk_mem⟩
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceIte] at hk_mem
          exact hk_mem
        · simp only [hk0, ↓reduceIte] at hk_mem
          by_cases hk1 : k.val = 1
          · have hadj := hSimp.2.2.1 ⟨0, h0⟩
            have hk_seg : m_mid ∈ segment ℝ (Γ₀[(0 + 1) % Γ₀.length]'(Nat.mod_lt _ h0))
                (Γ₀[(0 + 2) % Γ₀.length]'(Nat.mod_lt _ h0)) := by
              have hseg_eq : segment ℝ (Γ₀[k.val]'k.isLt)
                  (Γ₀[(k.val + 1) % Γ₀.length]'(Nat.mod_lt _ h0)) =
                  segment ℝ (Γ₀[(0 + 1) % Γ₀.length]'(Nat.mod_lt _ h0))
                  (Γ₀[(0 + 2) % Γ₀.length]'(Nat.mod_lt _ h0)) := by
                congr 2
                · rw [hk1, Nat.zero_add, h1_mod]
                · rw [hk1, Nat.zero_add]
              exact hseg_eq ▸ hk_mem
            have h := hadj ⟨hm_in_seg0, hk_seg⟩
            rw [Set.mem_singleton_iff] at h
            apply hm_ne_b₀
            rw [h, hb₀_eq]
            simp [h1_mod]
          · by_cases hk_last : (k.val + 1) % Γ₀.length = 0
            · have hk_eq_sub : k.val + 1 = Γ₀.length := by
                by_cases hlt : k.val + 1 < Γ₀.length
                · rw [Nat.mod_eq_of_lt hlt] at hk_last
                  omega
                · omega
              have hadj := hSimp.2.2.1 k
              have h0_seg : m_mid ∈ segment ℝ (Γ₀[(k.val + 1) % Γ₀.length]'(Nat.mod_lt _ h0))
                  (Γ₀[(k.val + 2) % Γ₀.length]'(Nat.mod_lt _ h0)) := by
                have hmod2 : (k.val + 2) % Γ₀.length = (0 + 1) % Γ₀.length := by
                  rw [show k.val + 2 = 1 + Γ₀.length by omega, Nat.add_mod_right, Nat.zero_add]
                have hseg_eq : segment ℝ (Γ₀[0]'h0)
                    (Γ₀[(0 + 1) % Γ₀.length]'(Nat.mod_lt _ h0)) =
                    segment ℝ (Γ₀[(k.val + 1) % Γ₀.length]'(Nat.mod_lt _ h0))
                    (Γ₀[(k.val + 2) % Γ₀.length]'(Nat.mod_lt _ h0)) := by
                  congr 2
                  · exact hk_last.symm
                  · exact hmod2.symm
                exact hseg_eq ▸ hm_in_seg0
              have h := hadj ⟨hk_mem, h0_seg⟩
              rw [Set.mem_singleton_iff] at h
              apply hm_ne_a₀
              rw [h, ha₀_eq]
              congr 1
            · have h0_ne_k : (⟨0, h0⟩ : Fin Γ₀.length).val ≠ k.val := Ne.symm hk0
              have h01_ne_k : ((⟨0, h0⟩ : Fin Γ₀.length).val + 1) % Γ₀.length ≠ k.val := by
                dsimp
                rw [h1_mod]
                exact Ne.symm hk1
              have hDisj := hSimp.2.2.2 ⟨0, h0⟩ k h0_ne_k h01_ne_k hk_last
              exact Set.disjoint_left.mp hDisj hm_in_seg0 hk_mem
    obtain ⟨r_clear, hr_clear_pos, hBall_clear⟩ :=
      Metric.isOpen_iff.mp hClosed_Kobs.isOpen_compl m_mid hm_not_Kobs
    have hClear : ∀ y ∈ K_obs, r_clear ≤ ‖y - m_mid‖ := by
      intro y hy
      by_contra hlt
      exact hBall_clear (by rw [Metric.mem_ball, dist_eq_norm]; linarith) hy
    
    let δ_seg : ℝ := min (δ_jump / 2) (r_clear / (4 * ‖nL‖))
    have hδ_seg_pos : 0 < δ_seg :=
      lt_min (by linarith) (div_pos hr_clear_pos (by positivity))
    have hδ_seg_lt : δ_seg < δ_jump :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_nL_le : δ_seg * ‖nL‖ ≤ r_clear / 4 := by
      have hle : δ_seg ≤ r_clear / (4 * ‖nL‖) := min_le_right _ _
      calc δ_seg * ‖nL‖ ≤ (r_clear / (4 * ‖nL‖)) * ‖nL‖ :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hnL_pos)
        _ = r_clear / 4 := by field_simp [ne_of_gt hnL_pos]
    let p_in : ℝ × ℝ := m_mid + (σ_n * δ_seg) • nL
    let p_out : ℝ × ℝ := m_mid - (σ_n * δ_seg) • nL
    let γ : ℝ → ℝ × ℝ := fun t => (1 - t) • p_in + t • p_out
    obtain ⟨hPlus_not, hMinus_not⟩ := hJump_avoid δ_seg hδ_seg_pos hδ_seg_lt
    have hpin_not : p_in ∉ polyEdgeSet2D Γ₀ := by
      dsimp [p_in]
      rcases hσ_n with rfl | rfl
      · simpa only [one_mul] using hPlus_not
      · rw [show (-1 : ℝ) * δ_seg = -δ_seg by ring, neg_smul, ← sub_eq_add_neg]
        exact hMinus_not
    have hpout_not : p_out ∉ polyEdgeSet2D Γ₀ := by
      dsimp [p_out]
      rcases hσ_n with rfl | rfl
      · simpa only [one_mul] using hMinus_not
      · rw [show (-1 : ℝ) * δ_seg = -δ_seg by ring, neg_smul, sub_neg_eq_add]
        exact hPlus_not
    obtain ⟨r₁, hr₁_pos, hBall₁⟩ :=
      Metric.isOpen_iff.mp hClosedEdge.isOpen_compl p_in hpin_not
    obtain ⟨r₂, hr₂_pos, hBall₂⟩ :=
      Metric.isOpen_iff.mp hClosedEdge.isOpen_compl p_out hpout_not
    let r_pts : ℝ := min r₁ r₂
    have hr_pts_pos : 0 < r_pts := lt_min hr₁_pos hr₂_pos
    have hr_pts_spec : ∀ q ∈ polyEdgeSet2D Γ₀, r_pts ≤ ‖p_in - q‖ ∧ r_pts ≤ ‖p_out - q‖ := by
      intro q hq
      refine ⟨?_, ?_⟩
      · by_contra hlt
        have hlt1 : dist q p_in < r₁ := by
          rw [dist_comm, dist_eq_norm]
          exact lt_of_lt_of_le (not_le.mp hlt) (min_le_left _ _)
        exact hBall₁ hlt1 hq
      · by_contra hlt
        have hlt2 : dist q p_out < r₂ := by
          rw [dist_comm, dist_eq_norm]
          exact lt_of_lt_of_le (not_le.mp hlt) (min_le_right _ _)
        exact hBall₂ hlt2 hq
    have hσ_abs : |σ_n| = 1 := by rcases hσ_n with rfl | rfl <;> norm_num
    have hγ_dist : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t - m_mid‖ ≤ r_clear / 4 := by
      intro t ht
      have hdiff : γ t - m_mid = ((1 - 2 * t) * σ_n * δ_seg) • nL := by
        ext <;> dsimp [γ, p_in, p_out] <;> ring
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, hσ_abs, mul_one,
        abs_of_pos hδ_seg_pos]
      have h12 : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      calc |1 - 2 * t| * δ_seg * ‖nL‖
          = |1 - 2 * t| * (δ_seg * ‖nL‖) := by ring
        _ ≤ 1 * (r_clear / 4) :=
            mul_le_mul h12 hδ_nL_le (by positivity) zero_le_one
        _ = r_clear / 4 := one_mul _
    
    let mp1_0_pos : Fin M_pos :=
      ⟨(m₀_pos.val + 1) % M_pos, Nat.mod_lt _ (Nat.zero_lt_of_lt m₀_pos.isLt)⟩
    let mp1_0_neg : Fin M_neg :=
      ⟨(m₀_neg.val + 1) % M_neg, Nat.mod_lt _ (Nat.zero_lt_of_lt m₀_neg.isLt)⟩
    let R_neg : Set (ℝ × ℝ) := Set.Icc (-ε_raw) 0 ×ˢ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw)
    let R_pos : Set (ℝ × ℝ) := Set.Icc 0 ε_raw ×ˢ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw)
    let R_raw : Set (ℝ × ℝ) := Set.Icc (-ε_raw) ε_raw ×ˢ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw)
    have hUnion_R : R_neg ∪ R_pos = R_raw := by
      ext p
      simp only [R_neg, R_pos, R_raw, Set.mem_union, Set.mem_prod, Set.mem_Icc]
      constructor
      · rintro (⟨⟨h1, h2⟩, hc⟩ | ⟨⟨h1, h2⟩, hc⟩)
        · exact ⟨⟨h1, by linarith⟩, hc⟩
        · exact ⟨⟨by linarith, h2⟩, hc⟩
      · rintro ⟨⟨h1, h2⟩, hc⟩
        rcases le_total p.1 0 with hle | hge
        · exact Or.inl ⟨⟨h1, hle⟩, hc⟩
        · exact Or.inr ⟨⟨hge, h2⟩, hc⟩
    have hClosed_Rneg : IsClosed R_neg := isClosed_Icc.prod isClosed_Icc
    have hClosed_Rpos : IsClosed R_pos := isClosed_Icc.prod isClosed_Icc
    let A : ℝ × ℝ → ℝ × ℝ := fun p =>
      if 0 ≤ p.1 then G_pos p.1 p.2 m₀_pos else G_neg p.1 p.2 m₀_neg
    let B : ℝ × ℝ → ℝ × ℝ := fun p =>
      if 0 ≤ p.1 then G_pos p.1 p.2 mp1_0_pos else G_neg p.1 p.2 mp1_0_neg
    have hCont_A : ContinuousOn A R_raw := by
      rw [← hUnion_R]
      refine ContinuousOn.union_of_isClosed ?_ ?_ hClosed_Rneg hClosed_Rpos
      · refine (hCont_neg m₀_neg).congr fun p hp => ?_
        dsimp [A]
        by_cases hp0 : 0 ≤ p.1
        · have hp_eq0 : p.1 = 0 := le_antisymm hp.1.2 hp0
          simp only [hp0, ↓reduceIte]
          rw [hp_eq0]
          exact (hGlue0 p.2 hp.2).1
        · simp only [hp0, ↓reduceIte]
      · refine (hCont_pos m₀_pos).congr fun p hp => ?_
        dsimp [A]
        simp only [hp.1.1, ↓reduceIte]
    have hCont_B : ContinuousOn B R_raw := by
      rw [← hUnion_R]
      refine ContinuousOn.union_of_isClosed ?_ ?_ hClosed_Rneg hClosed_Rpos
      · refine (hCont_neg mp1_0_neg).congr fun p hp => ?_
        dsimp [B]
        by_cases hp0 : 0 ≤ p.1
        · have hp_eq0 : p.1 = 0 := le_antisymm hp.1.2 hp0
          simp only [hp0, ↓reduceIte]
          rw [hp_eq0]
          exact (hGlue0 p.2 hp.2).2
        · simp only [hp0, ↓reduceIte]
      · refine (hCont_pos mp1_0_pos).congr fun p hp => ?_
        dsimp [B]
        simp only [hp.1.1, ↓reduceIte]
    let u_seg : ℝ × ℝ := p_out - p_in
    let D : ℝ × ℝ → ℝ := fun p => -det2D u_seg (B p - A p)
    let N_t : ℝ × ℝ → ℝ := fun p => -det2D (A p - p_in) (B p - A p)
    let N_α : ℝ × ℝ → ℝ := fun p => det2D u_seg (A p - p_in)
    let t_cross : ℝ → ℝ → ℝ := fun s c => N_t (s, c) / D (s, c)
    let α_cross : ℝ → ℝ → ℝ := fun s c => N_α (s, c) / D (s, c)
    have hCramer_fwd : ∀ (A₀ B₀ : ℝ × ℝ) (t α : ℝ),
        let d := -det2D u_seg (B₀ - A₀)
        d ≠ 0 →
        γ t = (1 - α) • A₀ + α • B₀ →
        t = -det2D (A₀ - p_in) (B₀ - A₀) / d ∧
        α = det2D u_seg (A₀ - p_in) / d := by
      intro A₀ B₀ t α d hd heq
      have h1 : (1 - t) * p_in.1 + t * p_out.1 = (1 - α) * A₀.1 + α * B₀.1 :=
        congrArg Prod.fst heq
      have h2 : (1 - t) * p_in.2 + t * p_out.2 = (1 - α) * A₀.2 + α * B₀.2 :=
        congrArg Prod.snd heq
      have hlin1 : t * u_seg.1 - (A₀.1 - p_in.1) = α * (B₀.1 - A₀.1) := by
        dsimp [u_seg]; linarith
      have hlin2 : t * u_seg.2 - (A₀.2 - p_in.2) = α * (B₀.2 - A₀.2) := by
        dsimp [u_seg]; linarith
      have ht_mul : t * d = -det2D (A₀ - p_in) (B₀ - A₀) := by
        have hcross : (t * u_seg.1 - (A₀.1 - p_in.1)) * (B₀.2 - A₀.2) =
            (t * u_seg.2 - (A₀.2 - p_in.2)) * (B₀.1 - A₀.1) := by
          calc (t * u_seg.1 - (A₀.1 - p_in.1)) * (B₀.2 - A₀.2)
              = α * (B₀.1 - A₀.1) * (B₀.2 - A₀.2) := by rw [hlin1]
            _ = α * (B₀.2 - A₀.2) * (B₀.1 - A₀.1) := by ring
            _ = (t * u_seg.2 - (A₀.2 - p_in.2)) * (B₀.1 - A₀.1) := by rw [← hlin2]
        dsimp [d, det2D]
        linarith
      have hα_mul : α * d = det2D u_seg (A₀ - p_in) := by
        have hcross : u_seg.1 * (α * (B₀.2 - A₀.2) + (A₀.2 - p_in.2)) =
            u_seg.2 * (α * (B₀.1 - A₀.1) + (A₀.1 - p_in.1)) := by
          have h1' : α * (B₀.1 - A₀.1) + (A₀.1 - p_in.1) = t * u_seg.1 := by linarith
          have h2' : α * (B₀.2 - A₀.2) + (A₀.2 - p_in.2) = t * u_seg.2 := by linarith
          rw [h1', h2']
          ring
        dsimp [d, det2D]
        linarith
      exact ⟨eq_div_of_mul_eq hd ht_mul, eq_div_of_mul_eq hd hα_mul⟩
    have hCramer_bwd : ∀ (A₀ B₀ : ℝ × ℝ),
        let d := -det2D u_seg (B₀ - A₀)
        d ≠ 0 →
        let t := -det2D (A₀ - p_in) (B₀ - A₀) / d
        let α := det2D u_seg (A₀ - p_in) / d
        γ t = (1 - α) • A₀ + α • B₀ := by
      intro A₀ B₀ d hd t α
      ext
      · change (1 - (-det2D (A₀ - p_in) (B₀ - A₀) / d)) * p_in.1 +
            (-det2D (A₀ - p_in) (B₀ - A₀) / d) * p_out.1 =
          (1 - det2D u_seg (A₀ - p_in) / d) * A₀.1 + (det2D u_seg (A₀ - p_in) / d) * B₀.1
        field_simp [hd]
        dsimp [d, det2D, u_seg]
        ring
      · change (1 - (-det2D (A₀ - p_in) (B₀ - A₀) / d)) * p_in.2 +
            (-det2D (A₀ - p_in) (B₀ - A₀) / d) * p_out.2 =
          (1 - det2D u_seg (A₀ - p_in) / d) * A₀.2 + (det2D u_seg (A₀ - p_in) / d) * B₀.2
        field_simp [hd]
        dsimp [d, det2D, u_seg]
        ring
    
    have hA_base : A (0, δ₀) = a₀ := by
      dsimp [A]
      simp only [le_refl, ↓reduceIte]
      rw [(hStep_pos m₀_pos).2, ha₀_eq]
      congr 1
      exact hm0_pos.1
    have hB_base : B (0, δ₀) = b₀ := by
      dsimp [B]
      simp only [le_refl, ↓reduceIte]
      rw [(hStep_pos mp1_0_pos).2, hb₀_eq]
      congr 1
      exact hm0_pos.2.trans h1_mod
    have hD_base_ne : D (0, δ₀) ≠ 0 := by
      have hD_eq : D (0, δ₀) =
          -2 * σ_n * δ_seg * ((b₀.1 - a₀.1) ^ 2 + (b₀.2 - a₀.2) ^ 2) := by
        dsimp [D, u_seg, p_out, p_in, nL, det2D]
        rw [hA_base, hB_base]
        ring
      rw [hD_eq]
      have hσ_ne : σ_n ≠ 0 := by rcases hσ_n with rfl | rfl <;> norm_num
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hσ_ne) (ne_of_gt hδ_seg_pos))
        (ne_of_gt hSq_pos)
    have hBase_cross : t_cross 0 δ₀ = 1 / 2 ∧ α_cross 0 δ₀ = 1 / 2 := by
      have hmid_eq : γ (1 / 2) = (1 - (1 / 2 : ℝ)) • A (0, δ₀) + (1 / 2 : ℝ) • B (0, δ₀) := by
        rw [hA_base, hB_base]
        ext <;> dsimp [γ, p_in, p_out, m_mid] <;> ring
      have hres := hCramer_fwd (A (0, δ₀)) (B (0, δ₀)) (1 / 2) (1 / 2) hD_base_ne hmid_eq
      exact ⟨hres.1.symm, hres.2.symm⟩
    
    have hCont_det : ∀ (f g : ℝ × ℝ → ℝ × ℝ) (S : Set (ℝ × ℝ)),
        ContinuousOn f S → ContinuousOn g S →
        ContinuousOn (fun p => det2D (f p) (g p)) S := by
      intro f g S hf hg
      dsimp [det2D]
      exact ((continuous_fst.comp_continuousOn hf).mul (continuous_snd.comp_continuousOn hg)).sub
        ((continuous_snd.comp_continuousOn hf).mul (continuous_fst.comp_continuousOn hg))
    have hCont_D : ContinuousOn D R_raw :=
      (hCont_det (fun _ => u_seg) (fun p => B p - A p) R_raw
        continuousOn_const (hCont_B.sub hCont_A)).neg
    have hCont_Nt : ContinuousOn N_t R_raw :=
      (hCont_det (fun p => A p - p_in) (fun p => B p - A p) R_raw
        (hCont_A.sub continuousOn_const) (hCont_B.sub hCont_A)).neg
    have hCont_Nα : ContinuousOn N_α R_raw :=
      hCont_det (fun _ => u_seg) (fun p => A p - p_in) R_raw
        continuousOn_const (hCont_A.sub continuousOn_const)
    have hp0_raw : ((0 : ℝ), δ₀) ∈ R_raw :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨δ_D, hδ_D_pos, hCont_D0⟩ :=
      Metric.continuousOn_iff.mp hCont_D (0, δ₀) hp0_raw (|D (0, δ₀)| / 2)
        (half_pos (abs_pos.mpr hD_base_ne))
    let ε₁ : ℝ := min ε_raw (δ_D / 2)
    have hε₁_pos : 0 < ε₁ := lt_min hε_raw (half_pos hδ_D_pos)
    have hε₁_le_raw : ε₁ ≤ ε_raw := min_le_left _ _
    let R₁ : Set (ℝ × ℝ) := Set.Icc (-ε₁) ε₁ ×ˢ Set.Icc (δ₀ - ε₁) (δ₀ + ε₁)
    have hR₁_sub_raw : R₁ ⊆ R_raw :=
      fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
                   ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hD_ne_R₁ : ∀ p ∈ R₁, D p ≠ 0 := by
      intro p hp hDz
      have hdist : dist p (0, δ₀) < δ_D := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
        have h1 : |p.1| ≤ ε₁ := abs_le.mpr hp.1
        have h2 : |p.2 - δ₀| ≤ ε₁ := abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
        have hle : ε₁ ≤ δ_D / 2 := min_le_right _ _
        exact max_lt (by linarith) (by linarith)
      have hlt := hCont_D0 p (hR₁_sub_raw hp) hdist
      rw [Real.dist_eq, hDz, zero_sub, abs_neg] at hlt
      linarith [abs_pos.mpr hD_base_ne]
    have hCont_t_R₁ : ContinuousOn (fun p : ℝ × ℝ => t_cross p.1 p.2) R₁ :=
      (hCont_Nt.mono hR₁_sub_raw).div (hCont_D.mono hR₁_sub_raw) hD_ne_R₁
    have hCont_α_R₁ : ContinuousOn (fun p : ℝ × ℝ => α_cross p.1 p.2) R₁ :=
      (hCont_Nα.mono hR₁_sub_raw).div (hCont_D.mono hR₁_sub_raw) hD_ne_R₁
    have hp0_R₁ : ((0 : ℝ), δ₀) ∈ R₁ :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨δ_t, hδ_t_pos, hCont_t0⟩ :=
      Metric.continuousOn_iff.mp hCont_t_R₁ (0, δ₀) hp0_R₁ (1 / 4) (by norm_num)
    obtain ⟨δ_α, hδ_α_pos, hCont_α0⟩ :=
      Metric.continuousOn_iff.mp hCont_α_R₁ (0, δ₀) hp0_R₁ (1 / 4) (by norm_num)
    let η_vert : ℝ := min (r_clear / 4) (r_pts / 2)
    have hη_vert_pos : 0 < η_vert := lt_min (by linarith) (half_pos hr_pts_pos)
    have hCont_Gpos_pi : ContinuousOn (fun (p : ℝ × ℝ) (m : Fin M_pos) => G_pos p.1 p.2 m) R_pos :=
      continuousOn_pi.mpr hCont_pos
    have hCont_Gneg_pi : ContinuousOn (fun (p : ℝ × ℝ) (m : Fin M_neg) => G_neg p.1 p.2 m) R_neg :=
      continuousOn_pi.mpr hCont_neg
    obtain ⟨δ_gp, hδ_gp_pos, hCont_gp0⟩ :=
      Metric.continuousOn_iff.mp hCont_Gpos_pi (0, δ₀)
        ⟨⟨le_rfl, le_of_lt hε_raw⟩, ⟨by linarith, by linarith⟩⟩ η_vert hη_vert_pos
    obtain ⟨δ_gn, hδ_gn_pos, hCont_gn0⟩ :=
      Metric.continuousOn_iff.mp hCont_Gneg_pi (0, δ₀)
        ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, by linarith⟩⟩ η_vert hη_vert_pos
    let ε_nest : ℝ := min ε₁ (min (min (δ_t / 2) (δ_α / 2)) (min (δ_gp / 2) (δ_gn / 2)))
    have hε_nest_pos : 0 < ε_nest :=
      lt_min hε₁_pos
        (lt_min (lt_min (half_pos hδ_t_pos) (half_pos hδ_α_pos))
                (lt_min (half_pos hδ_gp_pos) (half_pos hδ_gn_pos)))
    have hε_nest_le1 : ε_nest ≤ ε₁ := min_le_left _ _
    have hε_nest_le_raw : ε_nest ≤ ε_raw := le_trans hε_nest_le1 hε₁_le_raw
    have hε_nest_lt_t : ε_nest < δ_t := by
      have h : ε_nest ≤ δ_t / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith
    have hε_nest_lt_α : ε_nest < δ_α := by
      have h : ε_nest ≤ δ_α / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      linarith
    have hε_nest_lt_gp : ε_nest < δ_gp := by
      have h : ε_nest ≤ δ_gp / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith
    have hε_nest_lt_gn : ε_nest < δ_gn := by
      have h : ε_nest ≤ δ_gn / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      linarith
    let R_nest : Set (ℝ × ℝ) :=
      Set.Icc (-ε_nest) ε_nest ×ˢ Set.Icc (δ₀ - ε_nest) (δ₀ + ε_nest)
    have hRnest_sub_R₁ : R_nest ⊆ R₁ :=
      fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
                   ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hDist_le_nest : ∀ s ∈ Set.Icc (-ε_nest) ε_nest,
        ∀ c ∈ Set.Icc (δ₀ - ε_nest) (δ₀ + ε_nest),
        dist (s, c) (0, δ₀) ≤ ε_nest := by
      intro s hs c hc
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_le (abs_le.mpr hs) (abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩)
    refine ⟨δ_seg, r_pts, ε_nest, t_cross,
      hδ_seg_pos, hδ_seg_lt, hr_pts_pos, ⟨hε_nest_pos, hε_nest_le_raw⟩,
      hr_pts_spec, hCont_t_R₁.mono hRnest_sub_R₁, ?_⟩
    intro c hc
    have hVert_pos : ∀ s ∈ Set.Icc (0 : ℝ) ε_nest, ∀ m : Fin M_pos,
        ‖G_pos s c m - Γ₀[(owner_pos m).val]'(owner_pos m).isLt‖ < η_vert := by
      intro s hs m
      have hs_Icc : s ∈ Set.Icc (-ε_nest) ε_nest := ⟨by linarith [hs.1], hs.2⟩
      have hp_pos : (s, c) ∈ R_pos :=
        ⟨⟨hs.1, le_trans hs.2 hε_nest_le_raw⟩,
         ⟨by linarith [hc.1], by linarith [hc.2]⟩⟩
      have hdist : dist (s, c) (0, δ₀) < δ_gp :=
        lt_of_le_of_lt (hDist_le_nest s hs_Icc c hc) hε_nest_lt_gp
      have hpi := (dist_pi_lt_iff hη_vert_pos).mp (hCont_gp0 (s, c) hp_pos hdist) m
      rw [dist_eq_norm, (hStep_pos m).2] at hpi
      exact hpi
    have hVert_neg : ∀ s ∈ Set.Icc (-ε_nest) 0, ∀ m : Fin M_neg,
        ‖G_neg s c m - Γ₀[(owner_neg m).val]'(owner_neg m).isLt‖ < η_vert := by
      intro s hs m
      have hs_Icc : s ∈ Set.Icc (-ε_nest) ε_nest := ⟨hs.1, by linarith [hs.2]⟩
      have hp_neg : (s, c) ∈ R_neg :=
        ⟨⟨by linarith [hs.1], hs.2⟩,
         ⟨by linarith [hc.1], by linarith [hc.2]⟩⟩
      have hdist : dist (s, c) (0, δ₀) < δ_gn :=
        lt_of_le_of_lt (hDist_le_nest s hs_Icc c hc) hε_nest_lt_gn
      have hpi := (dist_pi_lt_iff hη_vert_pos).mp (hCont_gn0 (s, c) hp_neg hdist) m
      rw [dist_eq_norm, (hStep_neg m).2] at hpi
      exact hpi
    refine ⟨fun s hs m => le_trans (le_of_lt (hVert_pos s hs m)) (min_le_right _ _),
            fun s hs m => le_trans (le_of_lt (hVert_neg s hs m)) (min_le_right _ _), ?_⟩
    intro s hs Γ_sc
    have hp_nest : (s, c) ∈ R_nest := ⟨hs, hc⟩
    have hp_R₁ : (s, c) ∈ R₁ := hRnest_sub_R₁ hp_nest
    have hD_sc_ne : D (s, c) ≠ 0 := hD_ne_R₁ (s, c) hp_R₁
    have ht_close : |t_cross s c - 1 / 2| < 1 / 4 := by
      have h := hCont_t0 (s, c) hp_R₁ (lt_of_le_of_lt (hDist_le_nest s hs c hc) hε_nest_lt_t)
      rwa [Real.dist_eq, hBase_cross.1] at h
    have hα_close : |α_cross s c - 1 / 2| < 1 / 4 := by
      have h := hCont_α0 (s, c) hp_R₁ (lt_of_le_of_lt (hDist_le_nest s hs c hc) hε_nest_lt_α)
      rwa [Real.dist_eq, hBase_cross.2] at h
    have ht_Ioo : t_cross s c ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [(abs_lt.mp ht_close).1], by linarith [(abs_lt.mp ht_close).2]⟩
    have hα_Icc : α_cross s c ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [(abs_lt.mp hα_close).1], by linarith [(abs_lt.mp hα_close).2]⟩
    have hCross_eq : γ (t_cross s c) =
        (1 - α_cross s c) • A (s, c) + α_cross s c • B (s, c) :=
      hCramer_bwd (A (s, c)) (B (s, c)) hD_sc_ne
    refine ⟨ht_Ioo, ?_, ?_⟩
    · 
      by_cases hs0 : 0 ≤ s
      · have hΓ_eq : Γ_sc = List.ofFn (G_pos s c) := if_pos hs0
        rw [hΓ_eq]
        let i0 : Fin (List.ofFn (G_pos s c)).length :=
          ⟨m₀_pos.val, by rw [List.length_ofFn]; exact m₀_pos.isLt⟩
        refine Set.mem_iUnion.mpr ⟨i0, 1 - α_cross s c, α_cross s c,
          by linarith [hα_Icc.2], hα_Icc.1, by ring, ?_⟩
        have hg0 : (List.ofFn (G_pos s c))[i0.val]'i0.isLt = A (s, c) := by
          dsimp [A, i0]
          simp only [hs0, ↓reduceIte, List.getElem_ofFn]
        have hg1 : (List.ofFn (G_pos s c))[(i0.val + 1) % (List.ofFn (G_pos s c)).length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt i0.isLt)) = B (s, c) := by
          dsimp [B, i0]
          simp only [hs0, ↓reduceIte, List.getElem_ofFn]
          congr 1
          apply Fin.ext
          change (m₀_pos.val + 1) % (List.ofFn (G_pos s c)).length = (m₀_pos.val + 1) % M_pos
          rw [List.length_ofFn]
        rw [hg0, hg1]
        exact hCross_eq.symm
      · have hΓ_eq : Γ_sc = List.ofFn (G_neg s c) := if_neg hs0
        rw [hΓ_eq]
        let i0 : Fin (List.ofFn (G_neg s c)).length :=
          ⟨m₀_neg.val, by rw [List.length_ofFn]; exact m₀_neg.isLt⟩
        refine Set.mem_iUnion.mpr ⟨i0, 1 - α_cross s c, α_cross s c,
          by linarith [hα_Icc.2], hα_Icc.1, by ring, ?_⟩
        have hg0 : (List.ofFn (G_neg s c))[i0.val]'i0.isLt = A (s, c) := by
          dsimp [A, i0]
          simp only [hs0, ↓reduceIte, List.getElem_ofFn]
        have hg1 : (List.ofFn (G_neg s c))[(i0.val + 1) % (List.ofFn (G_neg s c)).length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt i0.isLt)) = B (s, c) := by
          dsimp [B, i0]
          simp only [hs0, ↓reduceIte, List.getElem_ofFn]
          congr 1
          apply Fin.ext
          change (m₀_neg.val + 1) % (List.ofFn (G_neg s c)).length = (m₀_neg.val + 1) % M_neg
          rw [List.length_ofFn]
        rw [hg0, hg1]
        exact hCross_eq.symm
    · 
      intro t ht hmem
      by_cases hs0 : 0 ≤ s
      · have hΓ_eq : Γ_sc = List.ofFn (G_pos s c) := if_pos hs0
        rw [hΓ_eq] at hmem
        rcases Set.mem_iUnion.mp hmem with ⟨i, u, α, hu, hα, huα, hseg⟩
        let m : Fin M_pos := ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
        let mp1 : Fin M_pos := ⟨(m.val + 1) % M_pos, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
        have hg0 : (List.ofFn (G_pos s c))[i.val]'i.isLt = G_pos s c m := List.getElem_ofFn _
        have hg1 : (List.ofFn (G_pos s c))[(i.val + 1) % (List.ofFn (G_pos s c)).length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt i.isLt)) =
            G_pos s c mp1 := by
          rw [List.getElem_ofFn]
          congr 1
          apply Fin.ext
          change (m.val + 1) % (List.ofFn (G_pos s c)).length = (m.val + 1) % M_pos
          rw [List.length_ofFn]
        rw [hg0, hg1] at hseg
        by_cases hm_eq : m = m₀_pos
        · have hmp1_eq : mp1 = mp1_0_pos := by
            apply Fin.ext
            dsimp [mp1, mp1_0_pos]
            rw [hm_eq]
          have hA_sc : G_pos s c m = A (s, c) := by
            dsimp [A]; simp only [hs0, ↓reduceIte, hm_eq]
          have hB_sc : G_pos s c mp1 = B (s, c) := by
            dsimp [B]; simp only [hs0, ↓reduceIte, hmp1_eq]
          have hu_eq : u = 1 - α := by linarith
          rw [hA_sc, hB_sc, hu_eq] at hseg
          exact (hCramer_fwd (A (s, c)) (B (s, c)) t α hD_sc_ne hseg.symm).1
        · exfalso
          let q₀ : ℝ × ℝ := u • (Γ₀[(owner_pos m).val]'(owner_pos m).isLt) +
            α • (Γ₀[(owner_pos mp1).val]'(owner_pos mp1).isLt)
          have hq₀_obs : q₀ ∈ K_obs := by
            let k := owner_pos m
            rcases (hStep_pos m).1 with hsame | hstep
            · have hq₀_eq : q₀ = Γ₀[k.val]'k.isLt := by
                dsimp [q₀]
                rw [hsame, ← add_smul, huα, one_smul]
              rw [hq₀_eq]
              by_cases hk0 : k.val = 0
              · refine Or.inl (Or.inl ?_)
                rw [ha₀_eq]
                congr 1
              · refine Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩)
                simp only [hk0, ↓reduceIte]
                exact left_mem_segment ℝ _ _
            · have hk0 : k.val ≠ 0 := by
                intro hk0_eq
                have hk_fin : k = ⟨0, h0⟩ := Fin.ext hk0_eq
                obtain ⟨_, hUniq0⟩ := Classical.choose_spec (hUniq_pos ⟨0, h0⟩)
                have hm_c := hUniq0 m ⟨hk_fin, by dsimp; rw [hstep, hk0_eq]⟩
                have hm0_c := hUniq0 m₀_pos ⟨Fin.ext hm0_pos.1, by simp [hm0_pos.2]⟩
                exact hm_eq (hm_c.trans hm0_c.symm)
              refine Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩)
              simp only [hk0, ↓reduceIte]
              refine ⟨u, α, hu, hα, huα, ?_⟩
              dsimp [q₀]
              congr 3
              exact hstep.symm
          have hs_pos : s ∈ Set.Icc (0 : ℝ) ε_nest := ⟨hs0, hs.2⟩
          have hd1 : ‖G_pos s c m - Γ₀[(owner_pos m).val]'(owner_pos m).isLt‖ ≤ r_clear / 4 :=
            le_trans (le_of_lt (hVert_pos s hs_pos m)) (min_le_left _ _)
          have hd2 : ‖G_pos s c mp1 - Γ₀[(owner_pos mp1).val]'(owner_pos mp1).isLt‖ ≤ r_clear / 4 :=
            le_trans (le_of_lt (hVert_pos s hs_pos mp1)) (min_le_left _ _)
          have hseg' : γ t = u • G_pos s c m + α • G_pos s c mp1 := hseg.symm
          have hdiff_q : γ t - q₀ =
              u • (G_pos s c m - Γ₀[(owner_pos m).val]'(owner_pos m).isLt) +
              α • (G_pos s c mp1 - Γ₀[(owner_pos mp1).val]'(owner_pos mp1).isLt) := by
            rw [hseg']
            ext <;> dsimp [q₀] <;> ring
          have hnorm_q : ‖q₀ - γ t‖ ≤ r_clear / 4 := by
            rw [norm_sub_rev, hdiff_q]
            calc ‖u • (G_pos s c m - Γ₀[(owner_pos m).val]'(owner_pos m).isLt) +
                  α • (G_pos s c mp1 - Γ₀[(owner_pos mp1).val]'(owner_pos mp1).isLt)‖
                ≤ ‖u • (G_pos s c m - Γ₀[(owner_pos m).val]'(owner_pos m).isLt)‖ +
                  ‖α • (G_pos s c mp1 - Γ₀[(owner_pos mp1).val]'(owner_pos mp1).isLt)‖ :=
                  norm_add_le _ _
              _ = u * ‖G_pos s c m - Γ₀[(owner_pos m).val]'(owner_pos m).isLt‖ +
                  α * ‖G_pos s c mp1 - Γ₀[(owner_pos mp1).val]'(owner_pos mp1).isLt‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hα]
              _ ≤ u * (r_clear / 4) + α * (r_clear / 4) :=
                  add_le_add (mul_le_mul_of_nonneg_left hd1 hu) (mul_le_mul_of_nonneg_left hd2 hα)
              _ = (u + α) * (r_clear / 4) := by ring
              _ = r_clear / 4 := by rw [huα, one_mul]
          have hge := hClear q₀ hq₀_obs
          have htri : ‖q₀ - m_mid‖ ≤ ‖q₀ - γ t‖ + ‖γ t - m_mid‖ := by
            rw [show q₀ - m_mid = (q₀ - γ t) + (γ t - m_mid) by abel]
            exact norm_add_le _ _
          linarith [hγ_dist t ht]
      · have hΓ_eq : Γ_sc = List.ofFn (G_neg s c) := if_neg hs0
        rw [hΓ_eq] at hmem
        rcases Set.mem_iUnion.mp hmem with ⟨i, u, α, hu, hα, huα, hseg⟩
        let m : Fin M_neg := ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
        let mp1 : Fin M_neg := ⟨(m.val + 1) % M_neg, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
        have hg0 : (List.ofFn (G_neg s c))[i.val]'i.isLt = G_neg s c m := List.getElem_ofFn _
        have hg1 : (List.ofFn (G_neg s c))[(i.val + 1) % (List.ofFn (G_neg s c)).length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt i.isLt)) =
            G_neg s c mp1 := by
          rw [List.getElem_ofFn]
          congr 1
          apply Fin.ext
          change (m.val + 1) % (List.ofFn (G_neg s c)).length = (m.val + 1) % M_neg
          rw [List.length_ofFn]
        rw [hg0, hg1] at hseg
        by_cases hm_eq : m = m₀_neg
        · have hmp1_eq : mp1 = mp1_0_neg := by
            apply Fin.ext
            dsimp [mp1, mp1_0_neg]
            rw [hm_eq]
          have hA_sc : G_neg s c m = A (s, c) := by
            dsimp [A]; simp only [hs0, ↓reduceIte, hm_eq]
          have hB_sc : G_neg s c mp1 = B (s, c) := by
            dsimp [B]; simp only [hs0, ↓reduceIte, hmp1_eq]
          have hu_eq : u = 1 - α := by linarith
          rw [hA_sc, hB_sc, hu_eq] at hseg
          exact (hCramer_fwd (A (s, c)) (B (s, c)) t α hD_sc_ne hseg.symm).1
        · exfalso
          let q₀ : ℝ × ℝ := u • (Γ₀[(owner_neg m).val]'(owner_neg m).isLt) +
            α • (Γ₀[(owner_neg mp1).val]'(owner_neg mp1).isLt)
          have hq₀_obs : q₀ ∈ K_obs := by
            let k := owner_neg m
            rcases (hStep_neg m).1 with hsame | hstep
            · have hq₀_eq : q₀ = Γ₀[k.val]'k.isLt := by
                dsimp [q₀]
                rw [hsame, ← add_smul, huα, one_smul]
              rw [hq₀_eq]
              by_cases hk0 : k.val = 0
              · refine Or.inl (Or.inl ?_)
                rw [ha₀_eq]
                congr 1
              · refine Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩)
                simp only [hk0, ↓reduceIte]
                exact left_mem_segment ℝ _ _
            · have hk0 : k.val ≠ 0 := by
                intro hk0_eq
                have hk_fin : k = ⟨0, h0⟩ := Fin.ext hk0_eq
                obtain ⟨_, hUniq0⟩ := Classical.choose_spec (hUniq_neg ⟨0, h0⟩)
                have hm_c := hUniq0 m ⟨hk_fin, by dsimp; rw [hstep, hk0_eq]⟩
                have hm0_c := hUniq0 m₀_neg ⟨Fin.ext hm0_neg.1, by simp [hm0_neg.2]⟩
                exact hm_eq (hm_c.trans hm0_c.symm)
              refine Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩)
              simp only [hk0, ↓reduceIte]
              refine ⟨u, α, hu, hα, huα, ?_⟩
              dsimp [q₀]
              congr 3
              exact hstep.symm
          have hs_neg : s ∈ Set.Icc (-ε_nest) 0 := ⟨hs.1, le_of_not_ge hs0⟩
          have hd1 : ‖G_neg s c m - Γ₀[(owner_neg m).val]'(owner_neg m).isLt‖ ≤ r_clear / 4 :=
            le_trans (le_of_lt (hVert_neg s hs_neg m)) (min_le_left _ _)
          have hd2 : ‖G_neg s c mp1 - Γ₀[(owner_neg mp1).val]'(owner_neg mp1).isLt‖ ≤ r_clear / 4 :=
            le_trans (le_of_lt (hVert_neg s hs_neg mp1)) (min_le_left _ _)
          have hseg' : γ t = u • G_neg s c m + α • G_neg s c mp1 := hseg.symm
          have hdiff_q : γ t - q₀ =
              u • (G_neg s c m - Γ₀[(owner_neg m).val]'(owner_neg m).isLt) +
              α • (G_neg s c mp1 - Γ₀[(owner_neg mp1).val]'(owner_neg mp1).isLt) := by
            rw [hseg']
            ext <;> dsimp [q₀] <;> ring
          have hnorm_q : ‖q₀ - γ t‖ ≤ r_clear / 4 := by
            rw [norm_sub_rev, hdiff_q]
            calc ‖u • (G_neg s c m - Γ₀[(owner_neg m).val]'(owner_neg m).isLt) +
                  α • (G_neg s c mp1 - Γ₀[(owner_neg mp1).val]'(owner_neg mp1).isLt)‖
                ≤ ‖u • (G_neg s c m - Γ₀[(owner_neg m).val]'(owner_neg m).isLt)‖ +
                  ‖α • (G_neg s c mp1 - Γ₀[(owner_neg mp1).val]'(owner_neg mp1).isLt)‖ :=
                  norm_add_le _ _
              _ = u * ‖G_neg s c m - Γ₀[(owner_neg m).val]'(owner_neg m).isLt‖ +
                  α * ‖G_neg s c mp1 - Γ₀[(owner_neg mp1).val]'(owner_neg mp1).isLt‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hα]
              _ ≤ u * (r_clear / 4) + α * (r_clear / 4) :=
                  add_le_add (mul_le_mul_of_nonneg_left hd1 hu) (mul_le_mul_of_nonneg_left hd2 hα)
              _ = (u + α) * (r_clear / 4) := by ring
              _ = r_clear / 4 := by rw [huα, one_mul]
          have hge := hClear q₀ hq₀_obs
          have htri : ‖q₀ - m_mid‖ ≤ ‖q₀ - γ t‖ + ‖γ t - m_mid‖ := by
            rw [show q₀ - m_mid = (q₀ - γ t) + (γ t - m_mid) by abel]
            exact norm_add_le _ _
          linarith [hγ_dist t ht]
  obtain ⟨_, _, hConst, hJump, _, _⟩ := w_ray_engine_and_triangle
  refine ⟨?_, ?_⟩
  · 
    intro C₁ W₁ P U₁_in r_U1 owner_W hSimp_C1 hSimp_W1 hEdge_W1_C1 hr_U1 hU1_nhd hP3
      hDichot_W hUniq_W hDist_PW
    have hP_pos : 0 < P.length := by omega
    let A : Fin P.length → ℝ × ℝ := fun m => W₁[(owner_W m).val]'(owner_W m).isLt
    let B : Fin P.length → ℝ × ℝ := fun m => P[m.val]'m.isLt
    have hOfFn_B : List.ofFn B = P := List.ofFn_getElem
    obtain ⟨hEdge_Wfull, hwRay_Wfull⟩ :=
      h_s2.2.2 W₁ P.length owner_W hSimp_W1.1 hP3 hDichot_W hUniq_W
    have hMk_lin : ∀ (x₁ x₂ : ℝ × ℝ) (α β : ℝ),
        mkCubePt (α • x₁ + β • x₂) 0 = α • mkCubePt x₁ 0 + β • mkCubePt x₂ 0 := by
      intro x₁ x₂ α β
      ext i
      fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3] <;> ring
    have hConvTube3 : ∀ (a b : ℝ × ℝ) (R : ℝ), 0 ≤ R →
        Convex ℝ {x : ℝ × ℝ | ∃ p₀ ∈ segment ℝ a b, ‖mkCubePt x 0 - mkCubePt p₀ 0‖ ≤ R} := by
      rintro a b R _ x₁ ⟨p₁, hp₁, hd₁⟩ x₂ ⟨p₂, hp₂, hd₂⟩ α β hα hβ hαβ
      refine ⟨α • p₁ + β • p₂, convex_segment a b hp₁ hp₂ hα hβ hαβ, ?_⟩
      rw [hMk_lin, hMk_lin,
        show (α • mkCubePt x₁ 0 + β • mkCubePt x₂ 0) - (α • mkCubePt p₁ 0 + β • mkCubePt p₂ 0) =
          α • (mkCubePt x₁ 0 - mkCubePt p₁ 0) + β • (mkCubePt x₂ 0 - mkCubePt p₂ 0) by
          rw [smul_sub, smul_sub]; abel]
      calc ‖α • (mkCubePt x₁ 0 - mkCubePt p₁ 0) + β • (mkCubePt x₂ 0 - mkCubePt p₂ 0)‖
          ≤ ‖α • (mkCubePt x₁ 0 - mkCubePt p₁ 0)‖ + ‖β • (mkCubePt x₂ 0 - mkCubePt p₂ 0)‖ :=
            norm_add_le _ _
        _ = α * ‖mkCubePt x₁ 0 - mkCubePt p₁ 0‖ + β * ‖mkCubePt x₂ 0 - mkCubePt p₂ 0‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
        _ ≤ α * R + β * R :=
            add_le_add (mul_le_mul_of_nonneg_left hd₁ hα) (mul_le_mul_of_nonneg_left hd₂ hβ)
        _ = R := by rw [← add_mul, hαβ, one_mul]
    have hQuad_U1 : ∀ m : Fin P.length,
        let mp1 : Fin P.length := ⟨(m.val + 1) % P.length, Nat.mod_lt _ hP_pos⟩
        triHull2D (A m, A mp1, B mp1) ⊆ U₁_in ∧
        triHull2D (A m, B mp1, B m) ⊆ U₁_in ∧
        segment ℝ (B m) (B mp1) ⊆ U₁_in := by
      intro m mp1
      let T_m : Set (ℝ × ℝ) :=
        {x : ℝ × ℝ | ∃ p₀ ∈ segment ℝ (A m) (A mp1), ‖mkCubePt x 0 - mkCubePt p₀ 0‖ ≤ r_U1 / 2}
      have hConv_Tm : Convex ℝ T_m := hConvTube3 (A m) (A mp1) (r_U1 / 2) (by linarith)
      have hTm_sub : T_m ⊆ U₁_in := by
        rintro x ⟨p₀, hp₀_seg, hd⟩
        have hp₀_edge : p₀ ∈ polyEdgeSet2D (List.ofFn A) := by
          let iA : Fin (List.ofFn A).length := ⟨m.val, by rw [List.length_ofFn]; exact m.isLt⟩
          refine Set.mem_iUnion.mpr ⟨iA, ?_⟩
          have hg0 : (List.ofFn A)[iA.val]'iA.isLt = A m := List.getElem_ofFn _
          have hg1 : (List.ofFn A)[(iA.val + 1) % (List.ofFn A).length]'(Nat.mod_lt _
              (Nat.zero_lt_of_lt iA.isLt)) = A mp1 := by
            rw [List.getElem_ofFn]
            congr 1
            apply Fin.ext
            change (m.val + 1) % (List.ofFn A).length = (m.val + 1) % P.length
            rw [List.length_ofFn]
          rw [hg0, hg1]
          exact hp₀_seg
        rw [hEdge_Wfull, hEdge_W1_C1] at hp₀_edge
        exact hU1_nhd p₀ (Or.inl hp₀_edge) x (by linarith)
      have hAm : A m ∈ T_m :=
        ⟨A m, left_mem_segment ℝ _ _, by rw [sub_self, norm_zero]; linarith⟩
      have hAmp1 : A mp1 ∈ T_m :=
        ⟨A mp1, right_mem_segment ℝ _ _, by rw [sub_self, norm_zero]; linarith⟩
      have hBm : B m ∈ T_m := ⟨A m, left_mem_segment ℝ _ _, hDist_PW m⟩
      have hBmp1 : B mp1 ∈ T_m := ⟨A mp1, right_mem_segment ℝ _ _, hDist_PW mp1⟩
      have hSub1 : ({A m, A mp1, B mp1} : Set (ℝ × ℝ)) ⊆ T_m := by
        rintro x (rfl | rfl | rfl)
        · exact hAm
        · exact hAmp1
        · exact hBmp1
      have hSub2 : ({A m, B mp1, B m} : Set (ℝ × ℝ)) ⊆ T_m := by
        rintro x (rfl | rfl | rfl)
        · exact hAm
        · exact hBmp1
        · exact hBm
      have hSegB : segment ℝ (B m) (B mp1) ⊆ T_m := by
        rintro x ⟨u, v, hu, hv, huv, rfl⟩
        exact hConv_Tm hBm hBmp1 hu hv huv
      exact ⟨Set.Subset.trans (convexHull_min hSub1 hConv_Tm) hTm_sub,
             Set.Subset.trans (convexHull_min hSub2 hConv_Tm) hTm_sub,
             Set.Subset.trans hSegB hTm_sub⟩
    intro p hp
    rcases hp with hp_edge | ⟨_, hp_wne⟩
    · rcases Set.mem_iUnion.mp hp_edge with ⟨m, hm_seg⟩
      exact (hQuad_U1 m).2.2 hm_seg
    · by_contra hp_notU1
      have hAvoid : ∀ m : Fin P.length,
          let mp1 : Fin P.length := ⟨(m.val + 1) % P.length, Nat.mod_lt _ hP_pos⟩
          p ∉ triHull2D (A m, A mp1, B mp1) ∧ p ∉ triHull2D (A m, B mp1, B m) :=
        fun m => ⟨fun h => hp_notU1 ((hQuad_U1 m).1 h), fun h => hp_notU1 ((hQuad_U1 m).2.1 h)⟩
      have hw_BP : wRay P p = wRay W₁ p := by
        calc wRay P p = wRay (List.ofFn B) p := by rw [hOfFn_B]
          _ = wRay (List.ofFn A) p := h_s2.2.1 P.length hP3 A B p hAvoid
          _ = wRay W₁ p := hwRay_Wfull p
      have hw_W1_ne : wRay W₁ p ≠ 0 := hw_BP ▸ hp_wne
      have hp_not_C1 : p ∈ (jordanDisk2D C₁)ᶜ := by
        intro hpC1
        exact hp_notU1 (hU1_nhd p hpC1 p (by rw [sub_self, norm_zero]; exact le_of_lt hr_U1))
      have hPre_C1_out : IsPreconnected (jordanDisk2D C₁)ᶜ := (h_s3.1 C₁ hSimp_C1).2.2.2.1
      have hDisj_W1 : Disjoint (jordanDisk2D C₁)ᶜ (polyEdgeSet2D W₁) := by
        rw [hEdge_W1_C1, Set.disjoint_left]
        exact fun x hxOut hxEdge => hxOut (Or.inl hxEdge)
      have hAbove_zero : ∀ (L : List (ℝ × ℝ)) (Y : ℝ), 3 ≤ L.length →
          (∀ q ∈ L, q.2 < Y) → (0, Y) ∉ polyEdgeSet2D L ∧ wRay L (0, Y) = 0 := by
        intro L Y hL3 hltY
        have hL_pos : 0 < L.length := by omega
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨i, rfl⟩, u, v, hu, hv, huv, heq⟩
          have ha := hltY (L[i.val]'i.isLt) (List.getElem_mem i.isLt)
          have hb := hltY (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hL_pos))
            (List.getElem_mem (Nat.mod_lt _ hL_pos))
          have hY_eq : u * (L[i.val]'i.isLt).2 +
              v * (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hL_pos)).2 = Y :=
            congrArg Prod.snd heq
          by_cases hu0 : u = 0
          · have hv1 : v = 1 := by linarith
            rw [hu0, hv1] at hY_eq
            linarith
          · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
            have hlt_sum : u * (L[i.val]'i.isLt).2 +
                v * (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hL_pos)).2 < (u + v) * Y := by
              calc u * (L[i.val]'i.isLt).2 + v * (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hL_pos)).2
                  < u * Y + v * Y :=
                    add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha hu_pos)
                      (mul_le_mul_of_nonneg_left (le_of_lt hb) hv)
                _ = (u + v) * Y := by ring
            rw [huv, one_mul] at hlt_sum
            linarith
        · unfold wRay
          refine List.sum_eq_zero ?_
          intro x hx
          rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
          have ha := hltY (L[i.val]'i.isLt) (List.getElem_mem i.isLt)
          have hb := hltY (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hL_pos))
            (List.getElem_mem (Nat.mod_lt _ hL_pos))
          unfold edgeCrossInt
          split_ifs with h1 _ h2
          · linarith [h1.2]
          · rfl
          · linarith [h2.2]
          · rfl
          · rfl
      let S₁ : ℝ := (C₁.map (fun q : ℝ × ℝ => |q.2|)).sum
      let S₂ : ℝ := (W₁.map (fun q : ℝ × ℝ => |q.2|)).sum
      have hS₁_nn : ∀ r ∈ C₁.map (fun q : ℝ × ℝ => |q.2|), (0 : ℝ) ≤ r := by
        intro r hr; rcases List.mem_map.mp hr with ⟨q, _, rfl⟩; exact abs_nonneg _
      have hS₂_nn : ∀ r ∈ W₁.map (fun q : ℝ × ℝ => |q.2|), (0 : ℝ) ≤ r := by
        intro r hr; rcases List.mem_map.mp hr with ⟨q, _, rfl⟩; exact abs_nonneg _
      let Y : ℝ := 1 + S₁ + S₂
      have hC1_ltY : ∀ q ∈ C₁, q.2 < Y := by
        intro q hq
        have hle := List.single_le_sum hS₁_nn |q.2| (List.mem_map.mpr ⟨q, hq, rfl⟩)
        have hS₂_ge0 := List.sum_nonneg hS₂_nn
        dsimp [Y, S₁, S₂] at *
        linarith [le_abs_self q.2]
      have hW1_ltY : ∀ q ∈ W₁, q.2 < Y := by
        intro q hq
        have hle := List.single_le_sum hS₂_nn |q.2| (List.mem_map.mpr ⟨q, hq, rfl⟩)
        have hS₁_ge0 := List.sum_nonneg hS₁_nn
        dsimp [Y, S₁, S₂] at *
        linarith [le_abs_self q.2]
      obtain ⟨hY_notC1, hY_wC1⟩ := hAbove_zero C₁ Y hSimp_C1.1 hC1_ltY
      obtain ⟨_, hY_wW1⟩ := hAbove_zero W₁ Y hSimp_W1.1 hW1_ltY
      have hY_outC1 : (0, Y) ∈ (jordanDisk2D C₁)ᶜ := by
        rintro (hE | ⟨_, hw⟩)
        · exact hY_notC1 hE
        · exact hw hY_wC1
      have hw_eq0 : wRay W₁ p = 0 :=
        (hConst W₁ hSimp_W1.1 (jordanDisk2D C₁)ᶜ hPre_C1_out hDisj_W1
          p hp_not_C1 (0, Y) hY_outC1).trans hY_wW1
      exact hw_W1_ne hw_eq0
  · 
    intro Γ₀ δ₀ ε_raw M_pos M_neg owner_pos m₀_pos owner_neg m₀_neg G_pos G_neg Γ_zero
      hSimp_Γ₀ hε_raw hM_pos hM_neg hCont_pos hCont_neg hStep_pos hUniq_pos hm0_pos
      hStep_neg hUniq_neg hm0_neg Γ_raw hZero_all hSimp_raw hDisj_raw
    have hL3 : 3 ≤ Γ₀.length := hSimp_Γ₀.1
    have h0 : 0 < Γ₀.length := by omega
    have h1 : 1 < Γ₀.length := by omega
    have h1_mod : 1 % Γ₀.length = 1 := Nat.mod_eq_of_lt h1
    let a₀ : ℝ × ℝ := Γ₀.getD 0 (0, 0)
    let b₀ : ℝ × ℝ := Γ₀.getD 1 (0, 0)
    let m_mid : ℝ × ℝ := (1 / 2 : ℝ) • a₀ + (1 / 2 : ℝ) • b₀
    let nL : ℝ × ℝ := (-(b₀.2 - a₀.2), b₀.1 - a₀.1)
    have ha₀_get : Γ₀[0]'h0 = a₀ := (List.getD_eq_getElem Γ₀ (0, 0) h0).symm
    have hb₀_get : Γ₀[(0 + 1) % Γ₀.length]'(Nat.mod_lt _ h0) = b₀ := by
      simp only [Nat.zero_add, h1_mod, b₀, List.getD_eq_getElem Γ₀ (0, 0) h1]
    obtain ⟨δ_jump, hδ_jump_pos, hJump0⟩ := hJump Γ₀ hSimp_Γ₀ ⟨0, h0⟩
    have hJump_ab : ∀ δ : ℝ, 0 < δ → δ < δ_jump →
        m_mid + δ • nL ∉ polyEdgeSet2D Γ₀ ∧
        m_mid - δ • nL ∉ polyEdgeSet2D Γ₀ ∧
        wRay Γ₀ (m_mid + δ • nL) - wRay Γ₀ (m_mid - δ • nL) = 1 := by
      intro δ hδ0 hδ1
      have hj := hJump0 δ hδ0 hδ1
      dsimp only at hj
      rwa [ha₀_get, hb₀_get] at hj
    obtain ⟨ε_Γ₀, hε_Γ₀_cases, hw_Γ₀_dichot⟩ := (h_s3.1 Γ₀ hSimp_Γ₀).2.2.2.2.2
    let σ_n : ℝ := if ε_Γ₀ = 1 then 1 else -1
    have hσ_n_cases : σ_n = 1 ∨ σ_n = -1 := by
      dsimp [σ_n]; split_ifs <;> simp
    obtain ⟨δ_seg, r_pts, ε_nest, t_cross,
        hδ_seg_pos, hδ_seg_lt, hr_pts_pos, hε_nest_Ioc,
        hr_pts_spec, hCont_t, hCross_all⟩ :=
      h_s4 Γ₀ δ₀ ε_raw δ_jump σ_n M_pos M_neg owner_pos m₀_pos owner_neg m₀_neg G_pos G_neg
        hSimp_Γ₀ hε_raw hδ_jump_pos hσ_n_cases hM_pos hM_neg
        (fun δ h1 h2 => ⟨(hJump_ab δ h1 h2).1, (hJump_ab δ h1 h2).2.1⟩)
        hCont_pos hCont_neg hStep_pos hUniq_pos hm0_pos
        hStep_neg hUniq_neg hm0_neg
        (fun c hc => ⟨(hZero_all c hc).1, (hZero_all c hc).2.1⟩)
    let p_in : ℝ × ℝ := m_mid + (σ_n * δ_seg) • nL
    let p_out : ℝ × ℝ := m_mid - (σ_n * δ_seg) • nL
    let γ : ℝ → ℝ × ℝ := fun t => (1 - t) • p_in + t • p_out
    
    obtain ⟨hPlus_not, hMinus_not, hDiff1⟩ := hJump_ab δ_seg hδ_seg_pos hδ_seg_lt
    have hpin_Γ₀ : p_in ∈ jordanInt2D Γ₀ ∧ p_out ∉ jordanDisk2D Γ₀ := by
      have hw_plus := hw_Γ₀_dichot _ hPlus_not
      have hw_minus := hw_Γ₀_dichot _ hMinus_not
      rcases hε_Γ₀_cases with hε1 | hεm1
      · have hσ1 : σ_n = 1 := if_pos hε1
        have hpin_eq : p_in = m_mid + δ_seg • nL := by dsimp [p_in]; rw [hσ1, one_mul]
        have hpout_eq : p_out = m_mid - δ_seg • nL := by dsimp [p_out]; rw [hσ1, one_mul]
        rw [hε1] at hw_plus hw_minus
        have hvals : wRay Γ₀ (m_mid + δ_seg • nL) = 1 ∧ wRay Γ₀ (m_mid - δ_seg • nL) = 0 := by
          rcases hw_plus with hp0 | hp1 <;> rcases hw_minus with hm0 | hm1 <;> omega
        rw [hpin_eq, hpout_eq]
        refine ⟨⟨hPlus_not, by omega⟩, ?_⟩
        rintro (hE | ⟨_, hw⟩)
        · exact hMinus_not hE
        · exact hw hvals.2
      · have hσm1 : σ_n = -1 := if_neg (by omega)
        have hpin_eq : p_in = m_mid - δ_seg • nL := by
          dsimp [p_in]; rw [hσm1, show (-1 : ℝ) * δ_seg = -δ_seg by ring, neg_smul, ← sub_eq_add_neg]
        have hpout_eq : p_out = m_mid + δ_seg • nL := by
          dsimp [p_out]; rw [hσm1, show (-1 : ℝ) * δ_seg = -δ_seg by ring, neg_smul, sub_neg_eq_add]
        rw [hεm1] at hw_plus hw_minus
        have hvals : wRay Γ₀ (m_mid + δ_seg • nL) = 0 ∧ wRay Γ₀ (m_mid - δ_seg • nL) = -1 := by
          rcases hw_plus with hp0 | hp1 <;> rcases hw_minus with hm0 | hm1 <;> omega
        rw [hpin_eq, hpout_eq]
        refine ⟨⟨hMinus_not, by omega⟩, ?_⟩
        rintro (hE | ⟨_, hw⟩)
        · exact hPlus_not hE
        · exact hw hvals.1
    
    have hConvTube2 : ∀ (a b : ℝ × ℝ) (R : ℝ), 0 ≤ R →
        Convex ℝ {x : ℝ × ℝ | ∃ q ∈ segment ℝ a b, ‖x - q‖ ≤ R} := by
      rintro a b R _ x₁ ⟨q₁, hq₁, hd₁⟩ x₂ ⟨q₂, hq₂, hd₂⟩ α β hα hβ hαβ
      refine ⟨α • q₁ + β • q₂, convex_segment a b hq₁ hq₂ hα hβ hαβ, ?_⟩
      rw [show (α • x₁ + β • x₂) - (α • q₁ + β • q₂) = α • (x₁ - q₁) + β • (x₂ - q₂) by
        rw [smul_sub, smul_sub]; abel]
      calc ‖α • (x₁ - q₁) + β • (x₂ - q₂)‖
          ≤ ‖α • (x₁ - q₁)‖ + ‖β • (x₂ - q₂)‖ := norm_add_le _ _
        _ = α * ‖x₁ - q₁‖ + β * ‖x₂ - q₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
        _ ≤ α * R + β * R :=
            add_le_add (mul_le_mul_of_nonneg_left hd₁ hα) (mul_le_mul_of_nonneg_left hd₂ hβ)
        _ = R := by rw [← add_mul, hαβ, one_mul]
    have hWalk_pert : ∀ (M : ℕ) (owner : Fin M → Fin Γ₀.length) (B : Fin M → ℝ × ℝ),
        3 ≤ M →
        (∀ m : Fin M,
          let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
          owner mp1 = owner m ∨ (owner mp1).val = ((owner m).val + 1) % Γ₀.length) →
        (∀ k : Fin Γ₀.length,
          ∃! m : Fin M,
            let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
            owner m = k ∧ (owner mp1).val = (k.val + 1) % Γ₀.length) →
        (∀ m : Fin M, ‖B m - Γ₀[(owner m).val]'(owner m).isLt‖ ≤ r_pts / 2) →
        p_in ∈ jordanInt2D (List.ofFn B) ∧ p_out ∉ jordanDisk2D (List.ofFn B) := by
      intro M owner B hM3 hDichot hUniq hClose
      have hM_pos : 0 < M := by omega
      let A : Fin M → ℝ × ℝ := fun m => Γ₀[(owner m).val]'(owner m).isLt
      obtain ⟨hEdge_A, hwRay_A⟩ := h_s2.2.2 Γ₀ M owner hL3 hM3 hDichot hUniq
      have hPt_keep : ∀ pt : ℝ × ℝ, (∀ q ∈ polyEdgeSet2D Γ₀, r_pts ≤ ‖pt - q‖) →
          pt ∉ polyEdgeSet2D (List.ofFn B) ∧ wRay (List.ofFn B) pt = wRay Γ₀ pt := by
        intro pt hClear_pt
        have hNotInTube : ∀ m : Fin M,
            let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ hM_pos⟩
            pt ∉ {x : ℝ × ℝ | ∃ q ∈ segment ℝ (A m) (A mp1), ‖x - q‖ ≤ r_pts / 2} := by
          intro m mp1 ⟨q, hq_seg, hq_le⟩
          have hq_edge : q ∈ polyEdgeSet2D (List.ofFn A) := by
            let iA : Fin (List.ofFn A).length := ⟨m.val, by rw [List.length_ofFn]; exact m.isLt⟩
            refine Set.mem_iUnion.mpr ⟨iA, ?_⟩
            have hg0 : (List.ofFn A)[iA.val]'iA.isLt = A m := List.getElem_ofFn _
            have hg1 : (List.ofFn A)[(iA.val + 1) % (List.ofFn A).length]'(Nat.mod_lt _
                (Nat.zero_lt_of_lt iA.isLt)) = A mp1 := by
              rw [List.getElem_ofFn]
              congr 1
              apply Fin.ext
              change (m.val + 1) % (List.ofFn A).length = (m.val + 1) % M
              rw [List.length_ofFn]
            rw [hg0, hg1]
            exact hq_seg
          rw [hEdge_A] at hq_edge
          linarith [hClear_pt q hq_edge]
        have hQuad_sub : ∀ m : Fin M,
            let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ hM_pos⟩
            let T_m := {x : ℝ × ℝ | ∃ q ∈ segment ℝ (A m) (A mp1), ‖x - q‖ ≤ r_pts / 2}
            triHull2D (A m, A mp1, B mp1) ⊆ T_m ∧
            triHull2D (A m, B mp1, B m) ⊆ T_m ∧
            segment ℝ (B m) (B mp1) ⊆ T_m := by
          intro m mp1 T_m
          have hConv : Convex ℝ T_m := hConvTube2 (A m) (A mp1) (r_pts / 2) (by linarith)
          have hAm : A m ∈ T_m := ⟨A m, left_mem_segment ℝ _ _, by rw [sub_self, norm_zero]; linarith⟩
          have hAmp1 : A mp1 ∈ T_m := ⟨A mp1, right_mem_segment ℝ _ _, by rw [sub_self, norm_zero]; linarith⟩
          have hBm : B m ∈ T_m := ⟨A m, left_mem_segment ℝ _ _, hClose m⟩
          have hBmp1 : B mp1 ∈ T_m := ⟨A mp1, right_mem_segment ℝ _ _, hClose mp1⟩
          refine ⟨convexHull_min (by rintro x (rfl | rfl | rfl); exacts [hAm, hAmp1, hBmp1]) hConv,
                  convexHull_min (by rintro x (rfl | rfl | rfl); exacts [hAm, hBmp1, hBm]) hConv,
                  fun x ⟨u, v, hu, hv, huv, hxeq⟩ => hxeq ▸ hConv hBm hBmp1 hu hv huv⟩
        refine ⟨?_, ?_⟩
        · intro hE
          rcases Set.mem_iUnion.mp hE with ⟨i, hi_seg⟩
          let m : Fin M := ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
          let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ hM_pos⟩
          have hg0 : (List.ofFn B)[i.val]'i.isLt = B m := List.getElem_ofFn _
          have hg1 : (List.ofFn B)[(i.val + 1) % (List.ofFn B).length]'(Nat.mod_lt _
              (Nat.zero_lt_of_lt i.isLt)) = B mp1 := by
            rw [List.getElem_ofFn]
            congr 1
            apply Fin.ext
            change (m.val + 1) % (List.ofFn B).length = (m.val + 1) % M
            rw [List.length_ofFn]
          rw [hg0, hg1] at hi_seg
          exact hNotInTube m ((hQuad_sub m).2.2 hi_seg)
        · calc wRay (List.ofFn B) pt = wRay (List.ofFn A) pt :=
              h_s2.2.1 M hM3 A B pt (fun m =>
                ⟨fun h => hNotInTube m ((hQuad_sub m).1 h),
                 fun h => hNotInTube m ((hQuad_sub m).2.1 h)⟩)
            _ = wRay Γ₀ pt := hwRay_A pt
      obtain ⟨hpin_notB, hpin_wB⟩ := hPt_keep p_in (fun q hq => (hr_pts_spec q hq).1)
      obtain ⟨hpout_notB, hpout_wB⟩ := hPt_keep p_out (fun q hq => (hr_pts_spec q hq).2)
      have hpout_w0 : wRay Γ₀ p_out = 0 := by
        by_contra hne
        exact hpin_Γ₀.2 (Or.inr ⟨fun hE => hpin_Γ₀.2 (Or.inl hE), hne⟩)
      refine ⟨⟨hpin_notB, hpin_wB ▸ hpin_Γ₀.1.2⟩, ?_⟩
      rintro (hE | ⟨_, hw⟩)
      · exact hpout_notB hE
      · exact hw (hpout_wB.trans hpout_w0)
    
    have hε_nest_pos : 0 < ε_nest := hε_nest_Ioc.1
    have hε_nest_le_raw : ε_nest ≤ ε_raw := hε_nest_Ioc.2
    let I : Set ℝ := Set.Icc (-ε_nest) ε_nest
    let J : Set ℝ := Set.Icc (δ₀ - ε_nest) (δ₀ + ε_nest)
    have hI_sub : I ⊆ Set.Icc (-ε_raw) ε_raw :=
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hJ_sub : J ⊆ Set.Icc (δ₀ - ε_raw) (δ₀ + ε_raw) :=
      fun c hc => ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hInj_t : ∀ c ∈ J, Set.InjOn (fun s => t_cross s c) I := by
      intro c hc s₁ hs₁ s₂ hs₂ heq
      by_contra hne
      have heq' : t_cross s₁ c = t_cross s₂ c := heq
      have hDisj := hDisj_raw c (hJ_sub hc) s₁ (hI_sub hs₁) s₂ (hI_sub hs₂) hne
      have hm1 := ((hCross_all c hc).2.2 s₁ hs₁).2.1
      have hm2 := ((hCross_all c hc).2.2 s₂ hs₂).2.1
      dsimp only at hm1 hm2
      rw [heq'] at hm1
      exact Set.disjoint_left.mp hDisj hm1 hm2
    let Δt : ℝ → ℝ := fun c => t_cross ε_nest c - t_cross (-ε_nest) c
    have hCont_Δt : ContinuousOn Δt J := by
      have h1 : ContinuousOn (fun c : ℝ => t_cross ε_nest c) J :=
        hCont_t.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun c hc => ⟨⟨by linarith, le_rfl⟩, hc⟩)
      have h2 : ContinuousOn (fun c : ℝ => t_cross (-ε_nest) c) J :=
        hCont_t.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun c hc => ⟨⟨le_rfl, by linarith⟩, hc⟩)
      exact h1.sub h2
    have hΔt_ne0 : ∀ c ∈ J, Δt c ≠ 0 := by
      intro c hc hzero
      have heq : t_cross ε_nest c = t_cross (-ε_nest) c := sub_eq_zero.mp hzero
      have hs_eq := hInj_t c hc ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ heq
      linarith
    have hPre_Δt : IsPreconnected (Δt '' J) :=
      (convex_Icc _ _).isPreconnected.image Δt hCont_Δt
    have hSub_Ioi_Iio : Δt '' J ⊆ Set.Ioi 0 ∪ Set.Iio 0 := by
      rintro _ ⟨c, hc, rfl⟩
      rcases lt_or_gt_of_ne (hΔt_ne0 c hc) with hlt | hgt
      · exact Or.inr hlt
      · exact Or.inl hgt
    have hδ₀_memJ : δ₀ ∈ J := ⟨by linarith, by linarith⟩
    let κ : ℝ := if 0 < Δt δ₀ then -1 else 1
    have hκ_cases : κ = 1 ∨ κ = -1 := by
      dsimp [κ]; split_ifs <;> simp
    refine ⟨ε_nest, hε_nest_Ioc, κ, hκ_cases, ?_⟩
    intro c hc s₁ hs₁ s₂ hs₂ hκ_lt
    
    have hCont_s : ContinuousOn (fun s : ℝ => t_cross s c) I :=
      hCont_t.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs, hc⟩)
    have ht_lt_and_ne : t_cross s₁ c < t_cross s₂ c ∧ s₁ ≠ s₂ := by
      by_cases hpos0 : 0 < Δt δ₀
      · have hκ_eq : κ = -1 := if_pos hpos0
        have hs12 : s₁ < s₂ := by rw [hκ_eq] at hκ_lt; linarith
        have hSub_pos : Δt '' J ⊆ Set.Ioi 0 :=
          hPre_Δt.subset_left_of_subset_union isOpen_Ioi isOpen_Iio
            (Set.disjoint_left.mpr fun x (hx1 : 0 < x) (hx2 : x < 0) => by linarith)
            hSub_Ioi_Iio ⟨Δt δ₀, ⟨δ₀, hδ₀_memJ, rfl⟩, hpos0⟩
        have hΔc_pos : 0 < Δt c := hSub_pos ⟨c, hc, rfl⟩
        have hMono : StrictMonoOn (fun s => t_cross s c) I :=
          ContinuousOn.strictMonoOn_of_injOn_Icc (by linarith) (by dsimp [Δt] at hΔc_pos; linarith)
            hCont_s (hInj_t c hc)
        exact ⟨hMono hs₁ hs₂ hs12, ne_of_lt hs12⟩
      · have hκ_eq : κ = 1 := if_neg hpos0
        have hs21 : s₂ < s₁ := by rw [hκ_eq] at hκ_lt; linarith
        have hneg0 : Δt δ₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos0) (hΔt_ne0 δ₀ hδ₀_memJ)
        have hSub_neg : Δt '' J ⊆ Set.Iio 0 :=
          hPre_Δt.subset_right_of_subset_union isOpen_Ioi isOpen_Iio
            (Set.disjoint_left.mpr fun x (hx1 : 0 < x) (hx2 : x < 0) => by linarith)
            hSub_Ioi_Iio ⟨Δt δ₀, ⟨δ₀, hδ₀_memJ, rfl⟩, hneg0⟩
        have hΔc_neg : Δt c < 0 := hSub_neg ⟨c, hc, rfl⟩
        have hAnti : StrictAntiOn (fun s => t_cross s c) I :=
          ContinuousOn.strictAntiOn_of_injOn_Icc (by linarith) (by dsimp [Δt] at hΔc_neg; linarith)
            hCont_s (hInj_t c hc)
        exact ⟨hAnti hs₂ hs₁ hs21, ne_of_gt hs21⟩
    
    let Γ_eff : ℝ → List (ℝ × ℝ) := fun s => if s = 0 then Γ_zero c else Γ_raw s c
    have hEff_props : ∀ s ∈ I,
        IsSimplePoly2D (Γ_eff s) ∧
        polyEdgeSet2D (Γ_eff s) = polyEdgeSet2D (Γ_raw s c) ∧
        jordanInt2D (Γ_eff s) = jordanInt2D (Γ_raw s c) ∧
        jordanDisk2D (Γ_eff s) = jordanDisk2D (Γ_raw s c) ∧
        p_in ∈ jordanInt2D (Γ_eff s) ∧
        p_out ∉ jordanDisk2D (Γ_eff s) := by
      intro s hs
      have hPts_raw : p_in ∈ jordanInt2D (Γ_raw s c) ∧ p_out ∉ jordanDisk2D (Γ_raw s c) := by
        dsimp [Γ_raw]
        by_cases hs0 : 0 ≤ s
        · simp only [hs0, ↓reduceIte]
          exact hWalk_pert M_pos owner_pos (G_pos s c) hM_pos
            (fun m => (hStep_pos m).1) hUniq_pos
            ((hCross_all c hc).1 s ⟨hs0, hs.2⟩)
        · simp only [hs0, ↓reduceIte]
          exact hWalk_pert M_neg owner_neg (G_neg s c) hM_neg
            (fun m => (hStep_neg m).1) hUniq_neg
            ((hCross_all c hc).2.1 s ⟨hs.1, le_of_not_ge hs0⟩)
      by_cases hs_z : s = 0
      · have hEff_0 : Γ_eff s = Γ_zero c := if_pos hs_z
        rw [hEff_0, hs_z]
        rw [hs_z] at hPts_raw
        have hRaw0 : Γ_raw 0 c = List.ofFn (G_pos 0 c) := by
          dsimp [Γ_raw]; simp
        obtain ⟨_, _, hSimp_z, hEdge_z, hw_z, _, _⟩ := hZero_all c (hJ_sub hc)
        have hInt_z : jordanInt2D (Γ_zero c) = jordanInt2D (Γ_raw 0 c) := by
          rw [hRaw0]
          ext x
          simp only [jordanInt2D, Set.mem_setOf_eq, hEdge_z, hw_z]
        have hDisk_z : jordanDisk2D (Γ_zero c) = jordanDisk2D (Γ_raw 0 c) := by
          unfold jordanDisk2D
          rw [hInt_z, hRaw0, hEdge_z]
        exact ⟨hSimp_z, by rw [hRaw0, hEdge_z], hInt_z, hDisk_z,
               hInt_z.symm ▸ hPts_raw.1, hDisk_z.symm ▸ hPts_raw.2⟩
      · have hEff_ne : Γ_eff s = Γ_raw s c := if_neg hs_z
        rw [hEff_ne]
        exact ⟨hSimp_raw c (hJ_sub hc) s (hI_sub hs) hs_z, rfl, rfl, rfl,
               hPts_raw.1, hPts_raw.2⟩
    obtain ⟨hSimp₁, hEdge₁, _, hDisk₁, hpin₁, hpout₁⟩ := hEff_props s₁ hs₁
    obtain ⟨hSimp₂, hEdge₂, hInt₂, _, hpin₂, hpout₂⟩ := hEff_props s₂ hs₂
    obtain ⟨ht₁_Ioo, hγt₁, hUniq₁⟩ := (hCross_all c hc).2.2 s₁ hs₁
    obtain ⟨ht₂_Ioo, hγt₂, hUniq₂⟩ := (hCross_all c hc).2.2 s₂ hs₂
    have hDisj_eff : Disjoint (polyEdgeSet2D (Γ_eff s₁)) (polyEdgeSet2D (Γ_eff s₂)) := by
      rw [hEdge₁, hEdge₂]
      exact hDisj_raw c (hJ_sub hc) s₁ (hI_sub hs₁) s₂ (hI_sub hs₂) ht_lt_and_ne.2
    rw [← hDisk₁, ← hInt₂]
    refine h_s3.2 (Γ_eff s₁) (Γ_eff s₂) p_in p_out (t_cross s₁ c) (t_cross s₂ c)
      hSimp₁ hSimp₂ hDisj_eff ht₁_Ioo.1 ht_lt_and_ne.1 ht₂_Ioo.2 ?_
    refine ⟨hpin₁, hpin₂, hpout₁, hpout₂, ?_, ?_, ?_, ?_⟩
    · rwa [hEdge₁]
    · intro t ht hmem; rw [hEdge₁] at hmem; exact hUniq₁ t ht hmem
    · rwa [hEdge₂]
    · intro t ht hmem; rw [hEdge₂] at hmem; exact hUniq₂ t ht hmem

