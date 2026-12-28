import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.Bridge.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem std_prism_and_untwisted_miter_hex : ((∀ (T : Tet3), 0 < tetDet T →
      (∀ y ∈ interior (polyCellSet (tetCell T)),
        0 < tetBary0 T y ∧ 0 < tetBary1 T y ∧ 0 < tetBary2 T y ∧ 0 < tetBary3 T y) ∧
      (∀ (j : Fin 4) (m : Fin 3) (S : Tet3) (y : R3),
        let x := tetAffineMap T (stdPrismTet j m) y
        tetBary0 (stdPrismTet j m) x = tetBary0 T y ∧
        tetBary1 (stdPrismTet j m) x = tetBary1 T y ∧
        tetBary2 (stdPrismTet j m) x = tetBary2 T y ∧
        tetBary3 (stdPrismTet j m) x = tetBary3 T y ∧
        tetAffineMap (stdPrismTet j m) S x = tetAffineMap T S y) ∧
      (∀ (j : Fin 4) (m : Fin 3) (y : R3),
        y ∈ polyCellSet (truncTetCell T m (2 / 3)) →
        let x := tetAffineMap T (stdPrismTet j m) y
        x ∈ polyCellSet (tetCell (stdPrismTet j m)) ∧
        |x 0| ≤ 2 / 3 ∧ |x 1| ≤ 2 / 3 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1)) ∧
    (∀ (j₁ j₂ : Fin 4) (m₁ m₂ : Fin 3) (x : R3),
      (j₁, m₁) ≠ (j₂, m₂) →
      0 < tetBary0 (stdPrismTet j₁ m₁) x →
      0 < tetBary1 (stdPrismTet j₁ m₁) x →
      0 < tetBary2 (stdPrismTet j₁ m₁) x →
      0 < tetBary3 (stdPrismTet j₁ m₁) x →
      0 < tetBary0 (stdPrismTet j₂ m₂) x →
      0 < tetBary1 (stdPrismTet j₂ m₂) x →
      0 < tetBary2 (stdPrismTet j₂ m₂) x →
      0 < tetBary3 (stdPrismTet j₂ m₂) x →
      False) ∧
    (∀ (M k : ℕ), 10 ≤ M → k < M →
      (∀ (j₁ j₂ : Fin 4) (m₁ m₂ : Fin 3) (x : R3),
        x ∈ polyCellSet (tetCell (stdPrismTet j₁ m₁)) →
        x ∈ polyCellSet (tetCell (stdPrismTet j₂ m₂)) →
        tetAffineMap (stdPrismTet j₁ m₁) (domTet M k j₁ m₁) x =
        tetAffineMap (stdPrismTet j₂ m₂) (domTet M k j₂ m₂) x) ∧
      (∀ (j₁ j₂ : Fin 4) (m₁ m₂ : Fin 3) (w₁ w₂ : ℝ),
        let x₁ := BraidClosure.mkR3 w₁ w₂ 1
        let x₂ := BraidClosure.mkR3 w₁ w₂ 0
        x₁ ∈ polyCellSet (tetCell (stdPrismTet j₁ m₁)) →
        x₂ ∈ polyCellSet (tetCell (stdPrismTet j₂ m₂)) →
        tetAffineMap (stdPrismTet j₁ m₁) (domTet M k j₁ m₁) x₁ =
        tetAffineMap (stdPrismTet j₂ m₂) (domTet M ((k + 1) % M) j₂ m₂) x₂))) ∧
    (∀ (P₀ Q₀ u b₀ b₁ f₁ f₂ : R3) (L β_min r_star : ℝ),
      IsRightHandedONFrame u f₁ f₂ →
      0 < L → 0 < β_min → 0 < r_star →
      Q₀ - P₀ = L • u →
      β_min ≤ inner ℝ u b₀ → ‖b₀‖ ≤ 2 →
      β_min ≤ inner ℝ u b₁ → ‖b₁‖ ≤ 2 →
      r_star ≤ L * β_min / 16 →
      let Pc : Fin 4 → R3 := fun j =>
        miterPoint P₀ u b₀ f₁ f₂ r_star (stdCorner2 j).1 (stdCorner2 j).2
      let Qc : Fin 4 → R3 := fun j =>
        miterPoint Q₀ u b₁ f₁ f₂ r_star (stdCorner2 j).1 (stdCorner2 j).2
      let T : Fin 4 → Fin 3 → Tet3 := fun j m => prism12Tet P₀ Pc Q₀ Qc j m
      (∀ j m, 0 < tetDet (T j m)) ∧
      (∀ j m, ∀ y ∈ polyCellSet (tetCell (T j m)),
        ∃ p ∈ segment ℝ P₀ Q₀, ‖y - p‖ ≤ 8 * r_star / β_min) ∧
      (∀ j m, ∀ y ∈ polyCellSet (tetCell (T j m)),
        let x := tetAffineMap (T j m) (stdPrismTet j m) y
        x ∈ polyCellSet (tetCell (stdPrismTet j m)) ∧
        inner ℝ (y - P₀) f₁ = r_star * x 0 ∧
        inner ℝ (y - P₀) f₂ = r_star * x 1 ∧
        0 ≤ inner ℝ (y - P₀) b₀ ∧
        inner ℝ (y - Q₀) b₁ ≤ 0 ∧
        (inner ℝ (y - P₀) b₀ = 0 ↔ (x 2 = 0 ∧ y = miterPoint P₀ u b₀ f₁ f₂ r_star (x 0) (x 1))) ∧
        (inner ℝ (y - Q₀) b₁ = 0 ↔ (x 2 = 1 ∧ y = miterPoint Q₀ u b₁ f₁ f₂ r_star (x 0) (x 1)))) ∧
      (∀ j m, ∀ y ∈ interior (polyCellSet (tetCell (T j m))),
        0 < inner ℝ (y - P₀) b₀ ∧ inner ℝ (y - Q₀) b₁ < 0) ∧
      (∀ j₁ m₁ j₂ m₂, ∀ y : R3,
        y ∈ polyCellSet (tetCell (T j₁ m₁)) →
        y ∈ polyCellSet (tetCell (T j₂ m₂)) →
        tetAffineMap (T j₁ m₁) (stdPrismTet j₁ m₁) y =
        tetAffineMap (T j₂ m₂) (stdPrismTet j₂ m₂) y) ∧
      (∀ y : R3,
        0 ≤ inner ℝ (y - P₀) b₀ →
        inner ℝ (y - Q₀) b₁ ≤ 0 →
        |inner ℝ (y - P₀) f₁| ≤ r_star →
        |inner ℝ (y - P₀) f₂| ≤ r_star →
        ∃ j m, y ∈ polyCellSet (tetCell (T j m)))) :=
by
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hAddApp : ∀ (a b : R3) (i : Fin 3), (a + b) i = a i + b i := fun _ _ _ => rfl
  have hSubApp : ∀ (a b : R3) (i : Fin 3), (a - b) i = a i - b i := fun _ _ _ => rfl
  have hSmulApp : ∀ (c : ℝ) (a : R3) (i : Fin 3), (c • a) i = c * a i := fun _ _ _ => rfl
  have hR3Ext : ∀ a b : R3, a 0 = b 0 → a 1 = b 1 → a 2 = b 2 → a = b := by
    intro a b h0 h1 h2
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hFin4 : ∀ P : Fin 4 → Prop, P 0 → P 1 → P 2 → P 3 → ∀ j : Fin 4, P j := by
    intro P h0 h1 h2 h3 j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hFin3 : ∀ P : Fin 3 → Prop, P 0 → P 1 → P 2 → ∀ m : Fin 3, P m := by
    intro P h0 h1 h2 m
    fin_cases m
    · exact h0
    · exact h1
    · exact h2
  have hnx0 : nextCornerIdx 0 = 1 := rfl
  have hnx1 : nextCornerIdx 1 = 2 := rfl
  have hnx2 : nextCornerIdx 2 = 3 := rfl
  have hnx3 : nextCornerIdx 3 = 0 := rfl
  have hc0 : stdCorner2 0 = (1, -1) := rfl
  have hc1 : stdCorner2 1 = (1, 1) := rfl
  have hc2 : stdCorner2 2 = (-1, 1) := rfl
  have hc3 : stdCorner2 3 = (-1, -1) := rfl
  have hm0 : (0 : Fin 3).val = 0 := rfl
  have hm1 : (1 : Fin 3).val = 1 := rfl
  have hm2 : (2 : Fin 3).val = 2 := rfl
  have hInnerEq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring

  obtain ⟨stdClamp, hClampDef⟩ :
      ∃ f : ℝ → ℝ → ℝ → ℝ, ∀ t lo hi, f t lo hi = max lo (min hi t) :=
    ⟨fun t lo hi => max lo (min hi t), fun _ _ _ => rfl⟩
  obtain ⟨stdCrossR, hCrossRDef⟩ :
      ∃ f : ℝ → ℝ → ℝ, ∀ w₁ w₂, f w₁ w₂ = max (|w₁|) (|w₂|) :=
    ⟨fun w₁ w₂ => max (|w₁|) (|w₂|), fun _ _ => rfl⟩
  obtain ⟨stdCrossMu, hCrossMuDef⟩ :
      ∃ f : ℝ → ℝ → Fin 4 → ℝ, ∀ w₁ w₂ r,
        f w₁ w₂ r = (1 / 2 : ℝ) *
          min (stdCrossR w₁ w₂ + (stdCorner2 r).1 * w₁)
              (stdCrossR w₁ w₂ + (stdCorner2 r).2 * w₂) :=
    ⟨fun w₁ w₂ r => (1 / 2 : ℝ) *
      min (stdCrossR w₁ w₂ + (stdCorner2 r).1 * w₁)
          (stdCrossR w₁ w₂ + (stdCorner2 r).2 * w₂), fun _ _ _ => rfl⟩
  obtain ⟨stdPrismEval, hPrismEvalDef⟩ :
      ∃ F : R3 → (Fin 4 → R3) → R3 → (Fin 4 → R3) → R3 → R3,
        ∀ P₀ Pc Q₀ Qc x,
          F P₀ Pc Q₀ Qc x =
            let w₁ := x 0
            let w₂ := x 1
            let z := x 2
            let R := stdCrossR w₁ w₂
            let wQ₀ := stdClamp (z - R) 0 (1 - R)
            let wP₀ := (1 - R) - wQ₀
            let qFn : Fin 4 → ℝ := fun r =>
              stdClamp (z - stdCrossMu w₁ w₂ (nextCornerIdx r)) 0 (stdCrossMu w₁ w₂ r)
            let pFn : Fin 4 → ℝ := fun r => stdCrossMu w₁ w₂ r - qFn r
            wP₀ • P₀ + wQ₀ • Q₀ + ∑ r : Fin 4, (pFn r • Pc r + qFn r • Qc r) :=
    ⟨fun P₀ Pc Q₀ Qc x =>
      let w₁ := x 0
      let w₂ := x 1
      let z := x 2
      let R := stdCrossR w₁ w₂
      let wQ₀ := stdClamp (z - R) 0 (1 - R)
      let wP₀ := (1 - R) - wQ₀
      let qFn : Fin 4 → ℝ := fun r =>
        stdClamp (z - stdCrossMu w₁ w₂ (nextCornerIdx r)) 0 (stdCrossMu w₁ w₂ r)
      let pFn : Fin 4 → ℝ := fun r => stdCrossMu w₁ w₂ r - qFn r
      wP₀ • P₀ + wQ₀ • Q₀ + ∑ r : Fin 4, (pFn r • Pc r + qFn r • Qc r),
     fun _ _ _ _ _ => rfl⟩
  obtain ⟨nu1, hNu1Def⟩ :
      ∃ f : Fin 4 → ℝ → ℝ → ℝ, ∀ j w₁ w₂,
        f j w₁ w₂ = (1 / 2 : ℝ) * ((stdCorner2 j).1 * w₁ + (stdCorner2 j).2 * w₂) :=
    ⟨fun j w₁ w₂ => (1 / 2 : ℝ) * ((stdCorner2 j).1 * w₁ + (stdCorner2 j).2 * w₂),
     fun _ _ _ => rfl⟩
  obtain ⟨nu2, hNu2Def⟩ :
      ∃ f : Fin 4 → ℝ → ℝ → ℝ, ∀ j w₁ w₂, f j w₁ w₂ = nu1 (nextCornerIdx j) w₁ w₂ :=
    ⟨fun j w₁ w₂ => nu1 (nextCornerIdx j) w₁ w₂, fun _ _ _ => rfl⟩

  have hNuRecon : ∀ (j : Fin 4) (w₁ w₂ : ℝ),
      w₁ = nu1 j w₁ w₂ * (stdCorner2 j).1 + nu2 j w₁ w₂ * (stdCorner2 (nextCornerIdx j)).1 ∧
      w₂ = nu1 j w₁ w₂ * (stdCorner2 j).2 + nu2 j w₁ w₂ * (stdCorner2 (nextCornerIdx j)).2 := by
    intro j w₁ w₂; revert j; refine hFin4 _ ?_ ?_ ?_ ?_ <;> {
      simp only [hNu2Def, hNu1Def, hnx0, hnx1, hnx2, hnx3, hc0, hc1, hc2, hc3]
      constructor <;> ring
    }
  have hActiveQuad : ∀ (j : Fin 4) (w₁ w₂ : ℝ),
      0 ≤ nu1 j w₁ w₂ → 0 ≤ nu2 j w₁ w₂ →
      stdCrossR w₁ w₂ = nu1 j w₁ w₂ + nu2 j w₁ w₂ ∧
      stdCrossMu w₁ w₂ j = nu1 j w₁ w₂ ∧
      stdCrossMu w₁ w₂ (nextCornerIdx j) = nu2 j w₁ w₂ ∧
      stdCrossMu w₁ w₂ (nextCornerIdx (nextCornerIdx j)) = 0 ∧
      stdCrossMu w₁ w₂ (nextCornerIdx (nextCornerIdx (nextCornerIdx j))) = 0 := by
    have hQuad0 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        max (|a + b|) (|-a + b|) = a + b ∧
        max (|a - b|) (|a + b|) = a + b ∧
        max (|-(a + b)|) (|a - b|) = a + b ∧
        max (|-a + b|) (|-(a + b)|) = a + b := by
      intro a b ha hb
      have hab : |a + b| = a + b := abs_of_nonneg (by linarith)
      have hnab : |-(a + b)| = a + b := by rw [abs_neg, hab]
      have h1 : |-a + b| ≤ a + b := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |a - b| ≤ a + b := abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨by rw [hab]; exact max_eq_left h1,
             by rw [hab]; exact max_eq_right h2,
             by rw [hnab]; exact max_eq_left h2,
             by rw [hnab]; exact max_eq_right h1⟩
    have hQuadGen : ∀ (j : Fin 4) (a b w₁ w₂ : ℝ),
        0 ≤ a → 0 ≤ b →
        w₁ = a * (stdCorner2 j).1 + b * (stdCorner2 (nextCornerIdx j)).1 →
        w₂ = a * (stdCorner2 j).2 + b * (stdCorner2 (nextCornerIdx j)).2 →
        stdCrossR w₁ w₂ = a + b ∧
        stdCrossMu w₁ w₂ j = a ∧
        stdCrossMu w₁ w₂ (nextCornerIdx j) = b ∧
        stdCrossMu w₁ w₂ (nextCornerIdx (nextCornerIdx j)) = 0 ∧
        stdCrossMu w₁ w₂ (nextCornerIdx (nextCornerIdx (nextCornerIdx j))) = 0 := by
      refine hFin4 _ ?_ ?_ ?_ ?_
      · intro a b w₁ w₂ ha hb hw1 hw2
        simp only [hnx0, hnx1, hnx2, hnx3, hc0, hc1, hc2, hc3] at hw1 hw2 ⊢
        obtain ⟨q0, _, _, _⟩ := hQuad0 a b ha hb
        have hR : stdCrossR w₁ w₂ = a + b := by
          rw [hCrossRDef, hw1, hw2,
              show a * 1 + b * 1 = a + b by ring,
              show a * -1 + b * 1 = -a + b by ring]
          exact q0
        refine ⟨hR, ?_, ?_, ?_, ?_⟩ <;> {
          rw [hCrossMuDef, hR, hw1, hw2]
          simp only [hc0, hc1, hc2, hc3]
          first
          | (rw [min_eq_right (by linarith)]; ring)
          | (rw [min_eq_left (by linarith)]; ring)
        }
      · intro a b w₁ w₂ ha hb hw1 hw2
        simp only [hnx0, hnx1, hnx2, hnx3, hc0, hc1, hc2, hc3] at hw1 hw2 ⊢
        obtain ⟨_, q1, _, _⟩ := hQuad0 a b ha hb
        have hR : stdCrossR w₁ w₂ = a + b := by
          rw [hCrossRDef, hw1, hw2,
              show a * 1 + b * -1 = a - b by ring,
              show a * 1 + b * 1 = a + b by ring]
          exact q1
        refine ⟨hR, ?_, ?_, ?_, ?_⟩ <;> {
          rw [hCrossMuDef, hR, hw1, hw2]
          simp only [hc0, hc1, hc2, hc3]
          first
          | (rw [min_eq_right (by linarith)]; ring)
          | (rw [min_eq_left (by linarith)]; ring)
        }
      · intro a b w₁ w₂ ha hb hw1 hw2
        simp only [hnx0, hnx1, hnx2, hnx3, hc0, hc1, hc2, hc3] at hw1 hw2 ⊢
        obtain ⟨_, _, q2, _⟩ := hQuad0 a b ha hb
        have hR : stdCrossR w₁ w₂ = a + b := by
          rw [hCrossRDef, hw1, hw2,
              show a * -1 + b * -1 = -(a + b) by ring,
              show a * 1 + b * -1 = a - b by ring]
          exact q2
        refine ⟨hR, ?_, ?_, ?_, ?_⟩ <;> {
          rw [hCrossMuDef, hR, hw1, hw2]
          simp only [hc0, hc1, hc2, hc3]
          first
          | (rw [min_eq_right (by linarith)]; ring)
          | (rw [min_eq_left (by linarith)]; ring)
        }
      · intro a b w₁ w₂ ha hb hw1 hw2
        simp only [hnx0, hnx1, hnx2, hnx3, hc0, hc1, hc2, hc3] at hw1 hw2 ⊢
        obtain ⟨_, _, _, q3⟩ := hQuad0 a b ha hb
        have hR : stdCrossR w₁ w₂ = a + b := by
          rw [hCrossRDef, hw1, hw2,
              show a * -1 + b * 1 = -a + b by ring,
              show a * -1 + b * -1 = -(a + b) by ring]
          exact q3
        refine ⟨hR, ?_, ?_, ?_, ?_⟩ <;> {
          rw [hCrossMuDef, hR, hw1, hw2]
          simp only [hc0, hc1, hc2, hc3]
          first
          | (rw [min_eq_right (by linarith)]; ring)
          | (rw [min_eq_left (by linarith)]; ring)
        }
    intro j w₁ w₂ ha hb
    obtain ⟨hw1, hw2⟩ := hNuRecon j w₁ w₂
    exact hQuadGen j (nu1 j w₁ w₂) (nu2 j w₁ w₂) w₁ w₂ ha hb hw1 hw2
  have hExistsQuad : ∀ w₁ w₂ : ℝ, ∃ j : Fin 4, 0 ≤ nu1 j w₁ w₂ ∧ 0 ≤ nu2 j w₁ w₂ := by
    intro w₁ w₂
    rcases le_total (|w₂|) (|w₁|) with h21 | h12
    · rcases le_abs.mp h21 with hw1 | hw1
      · obtain ⟨_, _⟩ := abs_le.mp hw1
        exact ⟨0, by rw [hNu1Def, hc0]; linarith, by rw [hNu2Def, hnx0, hNu1Def, hc1]; linarith⟩
      · obtain ⟨_, _⟩ := abs_le.mp hw1
        exact ⟨2, by rw [hNu1Def, hc2]; linarith, by rw [hNu2Def, hnx2, hNu1Def, hc3]; linarith⟩
    · rcases le_abs.mp h12 with hw2 | hw2
      · obtain ⟨_, _⟩ := abs_le.mp hw2
        exact ⟨1, by rw [hNu1Def, hc1]; linarith, by rw [hNu2Def, hnx1, hNu1Def, hc2]; linarith⟩
      · obtain ⟨_, _⟩ := abs_le.mp hw2
        exact ⟨3, by rw [hNu1Def, hc3]; linarith, by rw [hNu2Def, hnx3, hNu1Def, hc0]; linarith⟩
  have hSumPerm4 : ∀ (j : Fin 4) (f : Fin 4 → R3),
      ∑ r : Fin 4, f r =
        f j + f (nextCornerIdx j) +
        f (nextCornerIdx (nextCornerIdx j)) +
        f (nextCornerIdx (nextCornerIdx (nextCornerIdx j))) := by
    intro j f; revert j; refine hFin4 _ ?_ ?_ ?_ ?_ <;> {
      rw [Fin.sum_univ_four]; simp only [hnx0, hnx1, hnx2, hnx3]; try abel
    }
  have hSumPerm4R : ∀ (j : Fin 4) (f : Fin 4 → ℝ),
      ∑ r : Fin 4, f r =
        f j + f (nextCornerIdx j) +
        f (nextCornerIdx (nextCornerIdx j)) +
        f (nextCornerIdx (nextCornerIdx (nextCornerIdx j))) := by
    intro j f; revert j; refine hFin4 _ ?_ ?_ ?_ ?_ <;> {
      rw [Fin.sum_univ_four]; simp only [hnx0, hnx1, hnx2, hnx3]; try ring
    }
  have hClampBounds : ∀ t hi : ℝ, 0 ≤ hi → 0 ≤ stdClamp t 0 hi ∧ stdClamp t 0 hi ≤ hi := by
    intro t hi hhi; rw [hClampDef]; exact ⟨le_max_left 0 _, max_le hhi (min_le_left hi t)⟩
  have hClampLo : ∀ t hi : ℝ, t ≤ 0 → 0 ≤ hi → stdClamp t 0 hi = 0 := by
    intro t hi ht hhi; rw [hClampDef, min_eq_right (le_trans ht hhi), max_eq_left ht]
  have hClampMid : ∀ t hi : ℝ, 0 ≤ t → t ≤ hi → stdClamp t 0 hi = t := by
    intro t hi ht0 hthi; rw [hClampDef, min_eq_right hthi, max_eq_right ht0]
  have hClampHi : ∀ t hi : ℝ, 0 ≤ hi → hi ≤ t → stdClamp t 0 hi = hi := by
    intro t hi hhi hhit; rw [hClampDef, min_eq_left hhit, max_eq_right hhi]
  have hClampZero : ∀ t : ℝ, stdClamp t 0 0 = 0 := by
    intro t; rw [hClampDef, max_eq_left (min_le_left 0 t)]

  have hStdDet : ∀ (j : Fin 4) (m : Fin 3), tetDet (stdPrismTet j m) = 2 := by
    intro j m; revert j m
    refine hFin4 _ ?_ ?_ ?_ ?_ <;> refine hFin3 _ ?_ ?_ ?_ <;> {
      simp only [stdPrismTet, prism12Tet, stdBotCorner, stdTopCorner,
        hnx0, hnx1, hnx2, hnx3, hc0, hc1, hc2, hc3, hm0, hm1, hm2,
        ↓reduceIte, Nat.reduceEqDiff, tetDet, det3Vec, hMk0, hMk1, hMk2, hSubApp]
      norm_num
    }

  have hTetCore : ∀ (T : Tet3), 0 < tetDet T →
      (∀ y ∈ interior (polyCellSet (tetCell T)),
        0 < tetBary0 T y ∧ 0 < tetBary1 T y ∧ 0 < tetBary2 T y ∧ 0 < tetBary3 T y) ∧
      (∀ (j : Fin 4) (m : Fin 3) (S : Tet3) (y : R3),
        let x := tetAffineMap T (stdPrismTet j m) y
        tetBary0 (stdPrismTet j m) x = tetBary0 T y ∧
        tetBary1 (stdPrismTet j m) x = tetBary1 T y ∧
        tetBary2 (stdPrismTet j m) x = tetBary2 T y ∧
        tetBary3 (stdPrismTet j m) x = tetBary3 T y ∧
        tetAffineMap (stdPrismTet j m) S x = tetAffineMap T S y ∧
        (y ∈ polyCellSet (tetCell T) ↔ x ∈ polyCellSet (tetCell (stdPrismTet j m))) ∧
        tetAffineMap (stdPrismTet j m) T x = y ∧
        (∀ z ∈ polyCellSet (tetCell (stdPrismTet j m)),
          tetAffineMap (stdPrismTet j m) T z ∈ polyCellSet (tetCell T))) ∧
      (∀ (j : Fin 4) (m : Fin 3) (y : R3),
        y ∈ polyCellSet (truncTetCell T m (2 / 3)) →
        let x := tetAffineMap T (stdPrismTet j m) y
        x ∈ polyCellSet (tetCell (stdPrismTet j m)) ∧
        |x 0| ≤ 2 / 3 ∧ |x 1| ≤ 2 / 3 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1) := by
    have hCramer : ∀ R₀ : Tet3,
        let e₁ := R₀.2.1 - R₀.1
        let e₂ := R₀.2.2.1 - R₀.1
        let e₃ := R₀.2.2.2 - R₀.1
        inner ℝ (tetNormal1 R₀) e₁ = tetDet R₀ ∧
        inner ℝ (tetNormal2 R₀) e₁ = 0 ∧
        inner ℝ (tetNormal3 R₀) e₁ = 0 ∧
        inner ℝ (tetNormal1 R₀) e₂ = 0 ∧
        inner ℝ (tetNormal2 R₀) e₂ = tetDet R₀ ∧
        inner ℝ (tetNormal3 R₀) e₂ = 0 ∧
        inner ℝ (tetNormal1 R₀) e₃ = 0 ∧
        inner ℝ (tetNormal2 R₀) e₃ = 0 ∧
        inner ℝ (tetNormal3 R₀) e₃ = tetDet R₀ := by
      intro R₀; dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
        simp only [hInnerEq, tetNormal1, tetNormal2, tetNormal3, crossR3, tetDet, det3Vec,
          hMk0, hMk1, hMk2, hSubApp]
        ring
      }
    have hVecCramer : ∀ (R₀ : Tet3) (u : R3),
        inner ℝ (tetNormal1 R₀) u • (R₀.2.1 - R₀.1) +
        inner ℝ (tetNormal2 R₀) u • (R₀.2.2.1 - R₀.1) +
        inner ℝ (tetNormal3 R₀) u • (R₀.2.2.2 - R₀.1) =
        tetDet R₀ • u := by
      intro R₀ u
      refine hR3Ext _ _ ?_ ?_ ?_ <;> {
        simp only [hInnerEq, tetNormal1, tetNormal2, tetNormal3, crossR3, tetDet, det3Vec,
          hMk0, hMk1, hMk2, hAddApp, hSubApp, hSmulApp]
        ring
      }
    have hAffEval : ∀ (R₀ S : Tet3) (z : R3),
        tetAffineMap R₀ S z =
          tetBary0 R₀ z • S.1 + tetBary1 R₀ z • S.2.1 +
          tetBary2 R₀ z • S.2.2.1 + tetBary3 R₀ z • S.2.2.2 := by
      intro R₀ S z
      change tetLinearPart R₀ S z + (S.1 - tetLinearPart R₀ S R₀.1) = _
      have hLinSub : tetLinearPart R₀ S z - tetLinearPart R₀ S R₀.1 =
          tetLinearPart R₀ S (z - R₀.1) := (LinearMap.map_sub (tetLinearPart R₀ S) z R₀.1).symm
      have hExpand : tetLinearPart R₀ S (z - R₀.1) =
          tetBary1 R₀ z • (S.2.1 - S.1) + tetBary2 R₀ z • (S.2.2.1 - S.1) +
          tetBary3 R₀ z • (S.2.2.2 - S.1) := rfl
      calc tetLinearPart R₀ S z + (S.1 - tetLinearPart R₀ S R₀.1)
          = S.1 + (tetLinearPart R₀ S z - tetLinearPart R₀ S R₀.1) := by abel
        _ = S.1 + (tetBary1 R₀ z • (S.2.1 - S.1) + tetBary2 R₀ z • (S.2.2.1 - S.1) +
              tetBary3 R₀ z • (S.2.2.2 - S.1)) := by rw [hLinSub, hExpand]
        _ = _ := by dsimp only [tetBary0]; module
    have hBaryPull : ∀ (R₁ R₂ : Tet3), tetDet R₂ ≠ 0 → ∀ z : R3,
        let w := tetAffineMap R₁ R₂ z
        tetBary0 R₂ w = tetBary0 R₁ z ∧
        tetBary1 R₂ w = tetBary1 R₁ z ∧
        tetBary2 R₂ w = tetBary2 R₁ z ∧
        tetBary3 R₂ w = tetBary3 R₁ z := by
      intro R₁ R₂ hD₂ z w
      obtain ⟨h11, h21, h31, h12, h22, h32, h13, h23, h33⟩ := hCramer R₂
      have hw_sub : w - R₂.1 =
          tetBary1 R₁ z • (R₂.2.1 - R₂.1) + tetBary2 R₁ z • (R₂.2.2.1 - R₂.1) +
          tetBary3 R₁ z • (R₂.2.2.2 - R₂.1) := by
        dsimp only [w]; rw [hAffEval R₁ R₂ z]; dsimp only [tetBary0]; module
      have hb1 : tetBary1 R₂ w = tetBary1 R₁ z := by
        change inner ℝ (tetNormal1 R₂) (w - R₂.1) / tetDet R₂ = tetBary1 R₁ z
        rw [hw_sub, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, h11, h12, h13]
        field_simp [hD₂]; ring
      have hb2 : tetBary2 R₂ w = tetBary2 R₁ z := by
        change inner ℝ (tetNormal2 R₂) (w - R₂.1) / tetDet R₂ = tetBary2 R₁ z
        rw [hw_sub, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, h21, h22, h23]
        field_simp [hD₂]; ring
      have hb3 : tetBary3 R₂ w = tetBary3 R₁ z := by
        change inner ℝ (tetNormal3 R₂) (w - R₂.1) / tetDet R₂ = tetBary3 R₁ z
        rw [hw_sub, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, h31, h32, h33]
        field_simp [hD₂]; ring
      have hb0 : tetBary0 R₂ w = tetBary0 R₁ z := by
        dsimp only [tetBary0]; rw [hb1, hb2, hb3]
      exact ⟨hb0, hb1, hb2, hb3⟩
    have hCellIff : ∀ (R₀ : Tet3), 0 < tetDet R₀ → ∀ z : R3,
        z ∈ polyCellSet (tetCell R₀) ↔
          (0 ≤ tetBary0 R₀ z ∧ 0 ≤ tetBary1 R₀ z ∧ 0 ≤ tetBary2 R₀ z ∧ 0 ≤ tetBary3 R₀ z) := by
      intro R₀ hD z
      have hsum : inner ℝ (tetNormal0 R₀) (z - R₀.1) / tetDet R₀ =
          tetBary1 R₀ z + tetBary2 R₀ z + tetBary3 R₀ z := by
        dsimp only [tetNormal0, tetBary1, tetBary2, tetBary3]
        simp only [inner_add_left]; ring
      constructor
      · intro hz
        have h1 := hz (-tetNormal1 R₀, inner ℝ (-tetNormal1 R₀) R₀.1) (by simp [tetCell])
        have h2 := hz (-tetNormal2 R₀, inner ℝ (-tetNormal2 R₀) R₀.1) (by simp [tetCell])
        have h3 := hz (-tetNormal3 R₀, inner ℝ (-tetNormal3 R₀) R₀.1) (by simp [tetCell])
        have h0 := hz (tetNormal0 R₀, inner ℝ (tetNormal0 R₀) R₀.1 + tetDet R₀) (by simp [tetCell])
        dsimp only at h1 h2 h3 h0
        simp only [inner_neg_left] at h1 h2 h3
        have hn1 : 0 ≤ inner ℝ (tetNormal1 R₀) (z - R₀.1) := by rw [inner_sub_right]; linarith
        have hn2 : 0 ≤ inner ℝ (tetNormal2 R₀) (z - R₀.1) := by rw [inner_sub_right]; linarith
        have hn3 : 0 ≤ inner ℝ (tetNormal3 R₀) (z - R₀.1) := by rw [inner_sub_right]; linarith
        have hn0 : inner ℝ (tetNormal0 R₀) (z - R₀.1) ≤ 1 * tetDet R₀ := by
          rw [inner_sub_right]; linarith
        have hb0_le : tetBary1 R₀ z + tetBary2 R₀ z + tetBary3 R₀ z ≤ 1 := by
          rw [← hsum, div_le_iff₀ hD]; exact hn0
        exact ⟨by dsimp only [tetBary0]; linarith,
          div_nonneg hn1 (le_of_lt hD), div_nonneg hn2 (le_of_lt hD), div_nonneg hn3 (le_of_lt hD)⟩
      · rintro ⟨hb0, hb1, hb2, hb3⟩ p hp
        simp only [tetCell, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · dsimp only; simp only [inner_neg_left]
          have h := (le_div_iff₀ hD).mp hb1; rw [zero_mul, inner_sub_right] at h; linarith
        · dsimp only; simp only [inner_neg_left]
          have h := (le_div_iff₀ hD).mp hb2; rw [zero_mul, inner_sub_right] at h; linarith
        · dsimp only; simp only [inner_neg_left]
          have h := (le_div_iff₀ hD).mp hb3; rw [zero_mul, inner_sub_right] at h; linarith
        · dsimp only
          have hle1 : tetBary1 R₀ z + tetBary2 R₀ z + tetBary3 R₀ z ≤ 1 := by
            dsimp only [tetBary0] at hb0; linarith
          rw [← hsum, div_le_iff₀ hD, one_mul, inner_sub_right] at hle1; linarith
    have hStrictHalf : ∀ (H : PolyCell3) (n : R3) (c : ℝ),
        (n, c) ∈ H → n ≠ 0 → ∀ y ∈ interior (polyCellSet H), inner ℝ n y < c := by
      intro H n c hmem hn y hy
      have hle : inner ℝ n y ≤ c := (interior_subset hy) (n, c) hmem
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
        have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
        have hn_ne : ‖n‖ ≠ 0 := ne_of_gt hn_pos
        let t : ℝ := ε / (2 * ‖n‖)
        have ht_pos : 0 < t := div_pos hε (mul_pos (by norm_num) hn_pos)
        let y' : R3 := y + t • n
        have hy'_ball : y' ∈ Metric.ball y ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : y' - y = t • n := by dsimp only [y']; abel
          rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hcalc : t * ‖n‖ = ε / 2 := by dsimp only [t]; field_simp [hn_ne]
          linarith
        have hy'_le : inner ℝ n y' ≤ c := (interior_subset (hBall hy'_ball)) (n, c) hmem
        have hy'_gt : c < inner ℝ n y' := by
          dsimp only [y']
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, heq]
          have hpos : 0 < t * ‖n‖ ^ 2 := mul_pos ht_pos (pow_pos hn_pos 2)
          linarith
        linarith
    intro T hD
    have hD_ne : tetDet T ≠ 0 := ne_of_gt hD
    obtain ⟨h11, c21, c31, _, h22, _, _, _, h33⟩ := hCramer T
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      have hn1_ne : -tetNormal1 T ≠ 0 := by
        intro h0; rw [neg_eq_zero.mp h0, inner_zero_left] at h11; linarith
      have hn2_ne : -tetNormal2 T ≠ 0 := by
        intro h0; rw [neg_eq_zero.mp h0, inner_zero_left] at h22; linarith
      have hn3_ne : -tetNormal3 T ≠ 0 := by
        intro h0; rw [neg_eq_zero.mp h0, inner_zero_left] at h33; linarith
      have hn0_ne : tetNormal0 T ≠ 0 := by
        intro h0
        have h : inner ℝ (tetNormal0 T) (T.2.1 - T.1) = tetDet T := by
          dsimp only [tetNormal0]; rw [inner_add_left, inner_add_left, h11, c21, c31]; ring
        rw [h0, inner_zero_left] at h; linarith
      have hs1 := hStrictHalf (tetCell T) (-tetNormal1 T) (inner ℝ (-tetNormal1 T) T.1)
        (by simp [tetCell]) hn1_ne y hy
      have hs2 := hStrictHalf (tetCell T) (-tetNormal2 T) (inner ℝ (-tetNormal2 T) T.1)
        (by simp [tetCell]) hn2_ne y hy
      have hs3 := hStrictHalf (tetCell T) (-tetNormal3 T) (inner ℝ (-tetNormal3 T) T.1)
        (by simp [tetCell]) hn3_ne y hy
      have hs0 := hStrictHalf (tetCell T) (tetNormal0 T) (inner ℝ (tetNormal0 T) T.1 + tetDet T)
        (by simp [tetCell]) hn0_ne y hy
      simp only [inner_neg_left] at hs1 hs2 hs3
      have hp1 : 0 < inner ℝ (tetNormal1 T) (y - T.1) := by rw [inner_sub_right]; linarith
      have hp2 : 0 < inner ℝ (tetNormal2 T) (y - T.1) := by rw [inner_sub_right]; linarith
      have hp3 : 0 < inner ℝ (tetNormal3 T) (y - T.1) := by rw [inner_sub_right]; linarith
      have hp0 : inner ℝ (tetNormal0 T) (y - T.1) < 1 * tetDet T := by
        rw [inner_sub_right]; linarith
      have hsum : inner ℝ (tetNormal0 T) (y - T.1) / tetDet T =
          tetBary1 T y + tetBary2 T y + tetBary3 T y := by
        dsimp only [tetNormal0, tetBary1, tetBary2, tetBary3]
        simp only [inner_add_left]; ring
      have hb0_lt : tetBary1 T y + tetBary2 T y + tetBary3 T y < 1 := by
        rw [← hsum, div_lt_iff₀ hD]; exact hp0
      exact ⟨by dsimp only [tetBary0]; linarith,
        div_pos hp1 hD, div_pos hp2 hD, div_pos hp3 hD⟩
    · intro j m S y x
      have hDs_pos : 0 < tetDet (stdPrismTet j m) := by rw [hStdDet j m]; norm_num
      have hDs_ne : tetDet (stdPrismTet j m) ≠ 0 := ne_of_gt hDs_pos
      obtain ⟨hb0, hb1, hb2, hb3⟩ := hBaryPull T (stdPrismTet j m) hDs_ne y
      change tetBary0 (stdPrismTet j m) x = _ at hb0
      change tetBary1 (stdPrismTet j m) x = _ at hb1
      change tetBary2 (stdPrismTet j m) x = _ at hb2
      change tetBary3 (stdPrismTet j m) x = _ at hb3
      have hComp : ∀ S' : Tet3, tetAffineMap (stdPrismTet j m) S' x = tetAffineMap T S' y := by
        intro S'
        rw [hAffEval (stdPrismTet j m) S' x, hAffEval T S' y, hb0, hb1, hb2, hb3]
      have hSelf : tetAffineMap T T y = y := by
        change tetLinearPart T T y + (T.1 - tetLinearPart T T T.1) = y
        have hLinSub : tetLinearPart T T y - tetLinearPart T T T.1 =
            tetLinearPart T T (y - T.1) := (LinearMap.map_sub (tetLinearPart T T) y T.1).symm
        have hId : tetLinearPart T T (y - T.1) = y - T.1 := by
          change (inner ℝ (tetNormal1 T) (y - T.1) / tetDet T) • (T.2.1 - T.1) +
                 (inner ℝ (tetNormal2 T) (y - T.1) / tetDet T) • (T.2.2.1 - T.1) +
                 (inner ℝ (tetNormal3 T) (y - T.1) / tetDet T) • (T.2.2.2 - T.1) = y - T.1
          have hvc := hVecCramer T (y - T.1)
          refine hR3Ext _ _ ?_ ?_ ?_
          · have hvci := congrArg (fun v : R3 => v 0) hvc
            simp only [hAddApp, hSubApp, hSmulApp] at hvci ⊢
            field_simp [hD_ne]; linarith
          · have hvci := congrArg (fun v : R3 => v 1) hvc
            simp only [hAddApp, hSubApp, hSmulApp] at hvci ⊢
            field_simp [hD_ne]; linarith
          · have hvci := congrArg (fun v : R3 => v 2) hvc
            simp only [hAddApp, hSubApp, hSmulApp] at hvci ⊢
            field_simp [hD_ne]; linarith
        calc tetLinearPart T T y + (T.1 - tetLinearPart T T T.1)
            = T.1 + (tetLinearPart T T y - tetLinearPart T T T.1) := by abel
          _ = T.1 + (y - T.1) := by rw [hLinSub, hId]
          _ = y := by abel
      have hCellEq : y ∈ polyCellSet (tetCell T) ↔
          x ∈ polyCellSet (tetCell (stdPrismTet j m)) := by
        rw [hCellIff T hD y, hCellIff (stdPrismTet j m) hDs_pos x, hb0, hb1, hb2, hb3]
      have hZ : ∀ z ∈ polyCellSet (tetCell (stdPrismTet j m)),
          tetAffineMap (stdPrismTet j m) T z ∈ polyCellSet (tetCell T) := by
        intro z hz
        rw [hCellIff (stdPrismTet j m) hDs_pos z] at hz
        obtain ⟨gb0, gb1, gb2, gb3⟩ := hBaryPull (stdPrismTet j m) T hD_ne z
        rw [hCellIff T hD (tetAffineMap (stdPrismTet j m) T z)]
        exact ⟨gb0 ▸ hz.1, gb1 ▸ hz.2.1, gb2 ▸ hz.2.2.1, gb3 ▸ hz.2.2.2⟩
      exact ⟨hb0, hb1, hb2, hb3, hComp S, hCellEq, (hComp T).trans hSelf, hZ⟩
    · intro j m
      have hCornerAbs : ∀ r : Fin 4, |(stdCorner2 r).1| = 1 ∧ |(stdCorner2 r).2| = 1 := by
        intro r; revert r; refine hFin4 _ ?_ ?_ ?_ ?_ <;> simp [hc0, hc1, hc2, hc3]
      obtain ⟨hcj1, hcj2⟩ := hCornerAbs j
      obtain ⟨hcn1, hcn2⟩ := hCornerAbs (nextCornerIdx j)
      have hTri3 : ∀ (b₁ b₂ b₃ s₁ s₂ s₃ : ℝ),
          0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → |s₁| = 1 → |s₂| = 1 → |s₃| = 1 →
          b₁ + b₂ + b₃ ≤ 2 / 3 → |b₁ * s₁ + b₂ * s₂ + b₃ * s₃| ≤ 2 / 3 := by
        intro b₁ b₂ b₃ s₁ s₂ s₃ hb1 hb2 hb3 hs1 hs2 hs3 hsum
        calc |b₁ * s₁ + b₂ * s₂ + b₃ * s₃|
            ≤ |b₁ * s₁ + b₂ * s₂| + |b₃ * s₃| := abs_add_le _ _
          _ ≤ |b₁ * s₁| + |b₂ * s₂| + |b₃ * s₃| := add_le_add (abs_add_le _ _) le_rfl
          _ = b₁ + b₂ + b₃ := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hb1, abs_of_nonneg hb2,
                abs_of_nonneg hb3, hs1, hs2, hs3, mul_one, mul_one, mul_one]
          _ ≤ 2 / 3 := hsum
      have hTri2 : ∀ (b₂ b₃ s₂ s₃ : ℝ),
          0 ≤ b₂ → 0 ≤ b₃ → |s₂| = 1 → |s₃| = 1 →
          b₂ + b₃ ≤ 2 / 3 → |b₂ * s₂ + b₃ * s₃| ≤ 2 / 3 := by
        intro b₂ b₃ s₂ s₃ hb2 hb3 hs2 hs3 hsum
        calc |b₂ * s₂ + b₃ * s₃|
            ≤ |b₂ * s₂| + |b₃ * s₃| := abs_add_le _ _
          _ = b₂ + b₃ := by
              rw [abs_mul, abs_mul, abs_of_nonneg hb2, abs_of_nonneg hb3, hs2, hs3, mul_one, mul_one]
          _ ≤ 2 / 3 := hsum
      revert m; refine hFin3 _ ?_ ?_ ?_
      · intro y hy x
        have hy_tet : y ∈ polyCellSet (tetCell T) := fun p hp => hy p (List.mem_append_left _ hp)
        have hDs_pos : 0 < tetDet (stdPrismTet j 0) := by rw [hStdDet j 0]; norm_num
        obtain ⟨hb0, hb1, hb2, hb3⟩ := hBaryPull T (stdPrismTet j 0) (ne_of_gt hDs_pos) y
        obtain ⟨hb0_ge, hb1_ge, hb2_ge, hb3_ge⟩ := (hCellIff T hD y).mp hy_tet
        have hx_tet : x ∈ polyCellSet (tetCell (stdPrismTet j 0)) := by
          rw [hCellIff (stdPrismTet j 0) hDs_pos x]
          exact ⟨hb0 ▸ hb0_ge, hb1 ▸ hb1_ge, hb2 ▸ hb2_ge, hb3 ▸ hb3_ge⟩
        have hcut_raw := hy (tetNormal0 T, inner ℝ (tetNormal0 T) T.1 + (2 / 3) * tetDet T)
          (by simp [truncTetCell])
        dsimp only at hcut_raw
        have hsum_le : tetBary1 T y + tetBary2 T y + tetBary3 T y ≤ 2 / 3 := by
          have hn_eq : inner ℝ (tetNormal0 T) (y - T.1) / tetDet T =
              tetBary1 T y + tetBary2 T y + tetBary3 T y := by
            dsimp only [tetNormal0, tetBary1, tetBary2, tetBary3]; simp only [inner_add_left]; ring
          rw [← hn_eq, div_le_iff₀ hD, inner_sub_right]; linarith
        have hx_eval : x = tetBary0 T y • (stdPrismTet j 0).1 +
            tetBary1 T y • (stdPrismTet j 0).2.1 + tetBary2 T y • (stdPrismTet j 0).2.2.1 +
            tetBary3 T y • (stdPrismTet j 0).2.2.2 := hAffEval T (stdPrismTet j 0) y
        have hx0 : x 0 = tetBary1 T y * (stdCorner2 (nextCornerIdx j)).1 +
            tetBary2 T y * (stdCorner2 j).1 + tetBary3 T y * (stdCorner2 (nextCornerIdx j)).1 := by
          rw [hx_eval]; simp [stdPrismTet, prism12Tet, stdBotCorner, stdTopCorner, hMk0, hAddApp, hSmulApp]
        have hx1 : x 1 = tetBary1 T y * (stdCorner2 (nextCornerIdx j)).2 +
            tetBary2 T y * (stdCorner2 j).2 + tetBary3 T y * (stdCorner2 (nextCornerIdx j)).2 := by
          rw [hx_eval]; simp [stdPrismTet, prism12Tet, stdBotCorner, stdTopCorner, hMk1, hAddApp, hSmulApp]
        have hx2 : x 2 = tetBary1 T y := by
          rw [hx_eval]; simp [stdPrismTet, prism12Tet, stdBotCorner, stdTopCorner, hMk2, hAddApp, hSmulApp]
        exact ⟨hx_tet, hx0 ▸ hTri3 _ _ _ _ _ _ hb1_ge hb2_ge hb3_ge hcn1 hcj1 hcn1 hsum_le,
          hx1 ▸ hTri3 _ _ _ _ _ _ hb1_ge hb2_ge hb3_ge hcn2 hcj2 hcn2 hsum_le,
          by rw [hx2]; exact hb1_ge, by rw [hx2]; linarith⟩
      · intro y hy x
        have hy_tet : y ∈ polyCellSet (tetCell T) := fun p hp => hy p (List.mem_append_left _ hp)
        have hDs_pos : 0 < tetDet (stdPrismTet j 1) := by rw [hStdDet j 1]; norm_num
        obtain ⟨hb0, hb1, hb2, hb3⟩ := hBaryPull T (stdPrismTet j 1) (ne_of_gt hDs_pos) y
        obtain ⟨hb0_ge, hb1_ge, hb2_ge, hb3_ge⟩ := (hCellIff T hD y).mp hy_tet
        have hx_tet : x ∈ polyCellSet (tetCell (stdPrismTet j 1)) := by
          rw [hCellIff (stdPrismTet j 1) hDs_pos x]
          exact ⟨hb0 ▸ hb0_ge, hb1 ▸ hb1_ge, hb2 ▸ hb2_ge, hb3 ▸ hb3_ge⟩
        have hcut_raw := hy (tetNormal0 T, inner ℝ (tetNormal0 T) T.1 + (2 / 3) * tetDet T)
          (by simp [truncTetCell])
        dsimp only at hcut_raw
        have hsum_le : tetBary1 T y + tetBary2 T y + tetBary3 T y ≤ 2 / 3 := by
          have hn_eq : inner ℝ (tetNormal0 T) (y - T.1) / tetDet T =
              tetBary1 T y + tetBary2 T y + tetBary3 T y := by
            dsimp only [tetNormal0, tetBary1, tetBary2, tetBary3]; simp only [inner_add_left]; ring
          rw [← hn_eq, div_le_iff₀ hD, inner_sub_right]; linarith
        have hx_eval : x = tetBary0 T y • (stdPrismTet j 1).1 +
            tetBary1 T y • (stdPrismTet j 1).2.1 + tetBary2 T y • (stdPrismTet j 1).2.2.1 +
            tetBary3 T y • (stdPrismTet j 1).2.2.2 := hAffEval T (stdPrismTet j 1) y
        have hx0 : x 0 = tetBary1 T y * (stdCorner2 j).1 +
            tetBary2 T y * (stdCorner2 j).1 + tetBary3 T y * (stdCorner2 (nextCornerIdx j)).1 := by
          rw [hx_eval]; simp [stdPrismTet, prism12Tet, stdBotCorner, stdTopCorner, hMk0, hAddApp, hSmulApp]
        have hx1 : x 1 = tetBary1 T y * (stdCorner2 j).2 +
            tetBary2 T y * (stdCorner2 j).2 + tetBary3 T y * (stdCorner2 (nextCornerIdx j)).2 := by
          rw [hx_eval]; simp [stdPrismTet, prism12Tet, stdBotCorner, stdTopCorner, hMk1, hAddApp, hSmulApp]
        have hx2 : x 2 = tetBary1 T y + tetBary3 T y := by
          rw [hx_eval]; simp [stdPrismTet, prism12Tet, stdBotCorner, stdTopCorner, hMk2, hAddApp, hSmulApp]
        exact ⟨hx_tet, hx0 ▸ hTri3 _ _ _ _ _ _ hb1_ge hb2_ge hb3_ge hcj1 hcj1 hcn1 hsum_le,
          hx1 ▸ hTri3 _ _ _ _ _ _ hb1_ge hb2_ge hb3_ge hcj2 hcj2 hcn2 hsum_le,
          by rw [hx2]; linarith, by rw [hx2]; linarith⟩
      · intro y hy x
        have hy_tet : y ∈ polyCellSet (tetCell T) := fun p hp => hy p (List.mem_append_left _ hp)
        have hDs_pos : 0 < tetDet (stdPrismTet j 2) := by rw [hStdDet j 2]; norm_num
        obtain ⟨hb0, hb1, hb2, hb3⟩ := hBaryPull T (stdPrismTet j 2) (ne_of_gt hDs_pos) y
        obtain ⟨hb0_ge, hb1_ge, hb2_ge, hb3_ge⟩ := (hCellIff T hD y).mp hy_tet
        have hx_tet : x ∈ polyCellSet (tetCell (stdPrismTet j 2)) := by
          rw [hCellIff (stdPrismTet j 2) hDs_pos x]
          exact ⟨hb0 ▸ hb0_ge, hb1 ▸ hb1_ge, hb2 ▸ hb2_ge, hb3 ▸ hb3_ge⟩
        have hcut_raw := hy (tetNormal2 T + tetNormal3 T,
          inner ℝ (tetNormal2 T + tetNormal3 T) T.1 + (2 / 3) * tetDet T)
          (by simp [truncTetCell])
        dsimp only at hcut_raw
        have hsum_le : tetBary2 T y + tetBary3 T y ≤ 2 / 3 := by
          have hn_eq : inner ℝ (tetNormal2 T + tetNormal3 T) (y - T.1) / tetDet T =
              tetBary2 T y + tetBary3 T y := by
            dsimp only [tetBary2, tetBary3]; simp only [inner_add_left]; ring
          rw [← hn_eq, div_le_iff₀ hD, inner_sub_right]; linarith
        have hx_eval : x = tetBary0 T y • (stdPrismTet j 2).1 +
            tetBary1 T y • (stdPrismTet j 2).2.1 + tetBary2 T y • (stdPrismTet j 2).2.2.1 +
            tetBary3 T y • (stdPrismTet j 2).2.2.2 := hAffEval T (stdPrismTet j 2) y
        have hx0 : x 0 = tetBary2 T y * (stdCorner2 j).1 +
            tetBary3 T y * (stdCorner2 (nextCornerIdx j)).1 := by
          rw [hx_eval]; simp [stdPrismTet, prism12Tet, stdTopCorner, hMk0, hAddApp, hSmulApp]
        have hx1 : x 1 = tetBary2 T y * (stdCorner2 j).2 +
            tetBary3 T y * (stdCorner2 (nextCornerIdx j)).2 := by
          rw [hx_eval]; simp [stdPrismTet, prism12Tet, stdTopCorner, hMk1, hAddApp, hSmulApp]
        have hx2 : x 2 = tetBary1 T y + tetBary2 T y + tetBary3 T y := by
          rw [hx_eval]; simp [stdPrismTet, prism12Tet, stdTopCorner, hMk2, hAddApp, hSmulApp]
        have hx2_le : x 2 ≤ 1 := by rw [hx2]; dsimp only [tetBary0] at hb0_ge; linarith
        exact ⟨hx_tet, hx0 ▸ hTri2 _ _ _ _ hb2_ge hb3_ge hcj1 hcn1 hsum_le,
          hx1 ▸ hTri2 _ _ _ _ hb2_ge hb3_ge hcj2 hcn2 hsum_le,
          by rw [hx2]; linarith, hx2_le⟩

  have hStdPrism :
      (∀ (j : Fin 4) (m : Fin 3) (x : R3),
        0 < tetBary0 (stdPrismTet j m) x →
        0 < tetBary1 (stdPrismTet j m) x →
        0 < tetBary2 (stdPrismTet j m) x →
        0 < tetBary3 (stdPrismTet j m) x →
        0 < x 2 ∧ x 2 < 1) ∧
      (∀ (j₁ j₂ : Fin 4) (m₁ m₂ : Fin 3) (x : R3),
        (j₁, m₁) ≠ (j₂, m₂) →
        0 < tetBary0 (stdPrismTet j₁ m₁) x →
        0 < tetBary1 (stdPrismTet j₁ m₁) x →
        0 < tetBary2 (stdPrismTet j₁ m₁) x →
        0 < tetBary3 (stdPrismTet j₁ m₁) x →
        0 < tetBary0 (stdPrismTet j₂ m₂) x →
        0 < tetBary1 (stdPrismTet j₂ m₂) x →
        0 < tetBary2 (stdPrismTet j₂ m₂) x →
        0 < tetBary3 (stdPrismTet j₂ m₂) x →
        False) ∧
      (∀ (P₀ : R3) (Pc : Fin 4 → R3) (Q₀ : R3) (Qc : Fin 4 → R3)
          (j : Fin 4) (m : Fin 3) (x : R3),
        x ∈ polyCellSet (tetCell (stdPrismTet j m)) →
        |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 ∧
        tetAffineMap (stdPrismTet j m) (prism12Tet P₀ Pc Q₀ Qc j m) x =
          stdPrismEval P₀ Pc Q₀ Qc x) ∧
      (∀ (P₀ : R3) (Pc : Fin 4 → R3) (Q₀ : R3) (Qc : Fin 4 → R3) (w₁ w₂ : ℝ),
        |w₁| ≤ 1 → |w₂| ≤ 1 →
        stdPrismEval P₀ Pc Q₀ Qc (BraidClosure.mkR3 w₁ w₂ 0) =
          (1 - stdCrossR w₁ w₂) • P₀ + ∑ r : Fin 4, stdCrossMu w₁ w₂ r • Pc r ∧
        stdPrismEval P₀ Pc Q₀ Qc (BraidClosure.mkR3 w₁ w₂ 1) =
          (1 - stdCrossR w₁ w₂) • Q₀ + ∑ r : Fin 4, stdCrossMu w₁ w₂ r • Qc r) ∧
      (∀ x : R3, |x 0| ≤ 1 → |x 1| ≤ 1 → 0 ≤ x 2 → x 2 ≤ 1 →
        ∃ (j : Fin 4) (m : Fin 3), x ∈ polyCellSet (tetCell (stdPrismTet j m))) := by
    have hStdBary0 : ∀ (j : Fin 4) (x : R3),
        tetBary0 (stdPrismTet j 0) x = 1 - (nu1 j (x 0) (x 1) + nu2 j (x 0) (x 1)) ∧
        tetBary1 (stdPrismTet j 0) x = x 2 ∧
        tetBary2 (stdPrismTet j 0) x = nu1 j (x 0) (x 1) ∧
        tetBary3 (stdPrismTet j 0) x = nu2 j (x 0) (x 1) - x 2 := by
      intro j x; revert j; refine hFin4 _ ?_ ?_ ?_ ?_ <;> {
        rw [tetBary0, tetBary1, tetBary2, tetBary3, hStdDet]
        simp only [hNu2Def, hNu1Def, tetNormal1, tetNormal2, tetNormal3,
          stdPrismTet, prism12Tet, stdBotCorner, stdTopCorner,
          hnx0, hnx1, hnx2, hnx3, hc0, hc1, hc2, hc3, hm0, ↓reduceIte,
          crossR3, hInnerEq, hMk0, hMk1, hMk2, hSubApp]
        refine ⟨by ring, by ring, by ring, by ring⟩
      }
    have hStdBary1 : ∀ (j : Fin 4) (x : R3),
        tetBary0 (stdPrismTet j 1) x = 1 - (nu1 j (x 0) (x 1) + nu2 j (x 0) (x 1)) ∧
        tetBary1 (stdPrismTet j 1) x = x 2 - nu2 j (x 0) (x 1) ∧
        tetBary2 (stdPrismTet j 1) x = (nu1 j (x 0) (x 1) + nu2 j (x 0) (x 1)) - x 2 ∧
        tetBary3 (stdPrismTet j 1) x = nu2 j (x 0) (x 1) := by
      intro j x; revert j; refine hFin4 _ ?_ ?_ ?_ ?_ <;> {
        rw [tetBary0, tetBary1, tetBary2, tetBary3, hStdDet]
        simp only [hNu2Def, hNu1Def, tetNormal1, tetNormal2, tetNormal3,
          stdPrismTet, prism12Tet, stdBotCorner, stdTopCorner,
          hnx0, hnx1, hnx2, hnx3, hc0, hc1, hc2, hc3, hm1, ↓reduceIte, Nat.reduceEqDiff,
          crossR3, hInnerEq, hMk0, hMk1, hMk2, hSubApp]
        refine ⟨by ring, by ring, by ring, by ring⟩
      }
    have hStdBary2 : ∀ (j : Fin 4) (x : R3),
        tetBary0 (stdPrismTet j 2) x = 1 - x 2 ∧
        tetBary1 (stdPrismTet j 2) x = x 2 - (nu1 j (x 0) (x 1) + nu2 j (x 0) (x 1)) ∧
        tetBary2 (stdPrismTet j 2) x = nu1 j (x 0) (x 1) ∧
        tetBary3 (stdPrismTet j 2) x = nu2 j (x 0) (x 1) := by
      intro j x; revert j; refine hFin4 _ ?_ ?_ ?_ ?_ <;> {
        rw [tetBary0, tetBary1, tetBary2, tetBary3, hStdDet]
        simp only [hNu2Def, hNu1Def, tetNormal1, tetNormal2, tetNormal3,
          stdPrismTet, prism12Tet, stdTopCorner,
          hnx0, hnx1, hnx2, hnx3, hc0, hc1, hc2, hc3, hm2, ↓reduceIte, Nat.reduceEqDiff,
          crossR3, hInnerEq, hMk0, hMk1, hMk2, hSubApp]
        refine ⟨by ring, by ring, by ring, by ring⟩
      }
    have hStdCellIff : ∀ (j : Fin 4) (m : Fin 3) (x : R3),
        x ∈ polyCellSet (tetCell (stdPrismTet j m)) ↔
          (0 ≤ tetBary0 (stdPrismTet j m) x ∧ 0 ≤ tetBary1 (stdPrismTet j m) x ∧
           0 ≤ tetBary2 (stdPrismTet j m) x ∧ 0 ≤ tetBary3 (stdPrismTet j m) x) := by
      intro j m x
      have hDs : 0 < tetDet (stdPrismTet j m) := by rw [hStdDet j m]; norm_num
      have hsum : inner ℝ (tetNormal0 (stdPrismTet j m)) (x - (stdPrismTet j m).1) /
          tetDet (stdPrismTet j m) =
          tetBary1 (stdPrismTet j m) x + tetBary2 (stdPrismTet j m) x +
          tetBary3 (stdPrismTet j m) x := by
        dsimp only [tetNormal0, tetBary1, tetBary2, tetBary3]; simp only [inner_add_left]; ring
      constructor
      · intro hx
        have h1 := hx (-tetNormal1 (stdPrismTet j m),
          inner ℝ (-tetNormal1 (stdPrismTet j m)) (stdPrismTet j m).1) (by simp [tetCell])
        have h2 := hx (-tetNormal2 (stdPrismTet j m),
          inner ℝ (-tetNormal2 (stdPrismTet j m)) (stdPrismTet j m).1) (by simp [tetCell])
        have h3 := hx (-tetNormal3 (stdPrismTet j m),
          inner ℝ (-tetNormal3 (stdPrismTet j m)) (stdPrismTet j m).1) (by simp [tetCell])
        have h0 := hx (tetNormal0 (stdPrismTet j m),
          inner ℝ (tetNormal0 (stdPrismTet j m)) (stdPrismTet j m).1 +
            tetDet (stdPrismTet j m)) (by simp [tetCell])
        dsimp only at h1 h2 h3 h0
        simp only [inner_neg_left] at h1 h2 h3
        have hn1 : 0 ≤ inner ℝ (tetNormal1 (stdPrismTet j m)) (x - (stdPrismTet j m).1) := by
          rw [inner_sub_right]; linarith
        have hn2 : 0 ≤ inner ℝ (tetNormal2 (stdPrismTet j m)) (x - (stdPrismTet j m).1) := by
          rw [inner_sub_right]; linarith
        have hn3 : 0 ≤ inner ℝ (tetNormal3 (stdPrismTet j m)) (x - (stdPrismTet j m).1) := by
          rw [inner_sub_right]; linarith
        have hn0 : inner ℝ (tetNormal0 (stdPrismTet j m)) (x - (stdPrismTet j m).1) ≤
            1 * tetDet (stdPrismTet j m) := by rw [inner_sub_right]; linarith
        have hle1 : tetBary1 (stdPrismTet j m) x + tetBary2 (stdPrismTet j m) x +
            tetBary3 (stdPrismTet j m) x ≤ 1 := by rw [← hsum, div_le_iff₀ hDs]; exact hn0
        exact ⟨by dsimp only [tetBary0]; linarith,
          div_nonneg hn1 (le_of_lt hDs), div_nonneg hn2 (le_of_lt hDs),
          div_nonneg hn3 (le_of_lt hDs)⟩
      · rintro ⟨gb0, gb1, gb2, gb3⟩ p hp
        simp only [tetCell, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · dsimp only; simp only [inner_neg_left]
          have h := (le_div_iff₀ hDs).mp gb1; rw [zero_mul, inner_sub_right] at h; linarith
        · dsimp only; simp only [inner_neg_left]
          have h := (le_div_iff₀ hDs).mp gb2; rw [zero_mul, inner_sub_right] at h; linarith
        · dsimp only; simp only [inner_neg_left]
          have h := (le_div_iff₀ hDs).mp gb3; rw [zero_mul, inner_sub_right] at h; linarith
        · dsimp only
          have hle1 : tetBary1 (stdPrismTet j m) x + tetBary2 (stdPrismTet j m) x +
              tetBary3 (stdPrismTet j m) x ≤ 1 := by dsimp only [tetBary0] at gb0; linarith
          rw [← hsum, div_le_iff₀ hDs, one_mul, inner_sub_right] at hle1; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j m x; revert m; refine hFin3 _ ?_ ?_ ?_
      · intro hb0 hb1 hb2 hb3
        obtain ⟨e0, e1, e2, e3⟩ := hStdBary0 j x
        rw [e0] at hb0; rw [e1] at hb1; rw [e2] at hb2; rw [e3] at hb3
        exact ⟨hb1, by linarith⟩
      · intro hb0 hb1 hb2 hb3
        obtain ⟨e0, e1, e2, e3⟩ := hStdBary1 j x
        rw [e0] at hb0; rw [e1] at hb1; rw [e2] at hb2; rw [e3] at hb3
        exact ⟨by linarith, by linarith⟩
      · intro hb0 hb1 hb2 hb3
        obtain ⟨e0, e1, e2, e3⟩ := hStdBary2 j x
        rw [e0] at hb0; rw [e1] at hb1; rw [e2] at hb2; rw [e3] at hb3
        exact ⟨by linarith, by linarith⟩
    · intro j₁ j₂ m₁ m₂ x hne hb10 hb11 hb12 hb13 hb20 hb21 hb22 hb23
      have hNuPos : ∀ (j : Fin 4) (m : Fin 3),
          0 < tetBary0 (stdPrismTet j m) x →
          0 < tetBary1 (stdPrismTet j m) x →
          0 < tetBary2 (stdPrismTet j m) x →
          0 < tetBary3 (stdPrismTet j m) x →
          0 < nu1 j (x 0) (x 1) ∧ 0 < nu2 j (x 0) (x 1) := by
        intro j m; revert m; refine hFin3 _ ?_ ?_ ?_
        · intro _ g1 g2 g3
          obtain ⟨_, e1, e2, e3⟩ := hStdBary0 j x
          rw [e1] at g1; rw [e2] at g2; rw [e3] at g3
          exact ⟨g2, by linarith⟩
        · intro _ g1 g2 g3
          obtain ⟨_, e1, e2, e3⟩ := hStdBary1 j x
          rw [e1] at g1; rw [e2] at g2; rw [e3] at g3
          exact ⟨by linarith, g3⟩
        · intro _ _ g2 g3
          obtain ⟨_, _, e2, e3⟩ := hStdBary2 j x
          rw [e2] at g2; rw [e3] at g3
          exact ⟨g2, g3⟩
      obtain ⟨hnu1_1, hnu2_1⟩ := hNuPos j₁ m₁ hb10 hb11 hb12 hb13
      obtain ⟨hnu1_2, hnu2_2⟩ := hNuPos j₂ m₂ hb20 hb21 hb22 hb23
      have hSameJ : ∀ r₁ r₂ : Fin 4,
          0 < nu1 r₁ (x 0) (x 1) → 0 < nu2 r₁ (x 0) (x 1) →
          0 < nu1 r₂ (x 0) (x 1) → 0 < nu2 r₂ (x 0) (x 1) → r₁ = r₂ := by
        refine hFin4 _ ?_ ?_ ?_ ?_ <;> refine hFin4 _ ?_ ?_ ?_ ?_ <;> {
          intro p1 p2 q1 q2
          first
          | rfl
          | { exfalso
              simp only [hNu2Def, hNu1Def, hnx0, hnx1, hnx2, hnx3, hc0, hc1, hc2, hc3]
                at p1 p2 q1 q2
              linarith }
        }
      have hj_eq : j₁ = j₂ := hSameJ j₁ j₂ hnu1_1 hnu2_1 hnu1_2 hnu2_2
      subst hj_eq
      have hSameM : ∀ r₁ r₂ : Fin 3,
          0 < tetBary1 (stdPrismTet j₁ r₁) x → 0 < tetBary2 (stdPrismTet j₁ r₁) x →
          0 < tetBary3 (stdPrismTet j₁ r₁) x →
          0 < tetBary1 (stdPrismTet j₁ r₂) x → 0 < tetBary2 (stdPrismTet j₁ r₂) x →
          0 < tetBary3 (stdPrismTet j₁ r₂) x → r₁ = r₂ := by
        obtain ⟨_, s01, _, s03⟩ := hStdBary0 j₁ x
        obtain ⟨_, s11, s12, _⟩ := hStdBary1 j₁ x
        obtain ⟨_, s21, _, _⟩ := hStdBary2 j₁ x
        refine hFin3 _ ?_ ?_ ?_ <;> refine hFin3 _ ?_ ?_ ?_ <;> {
          intro g11 g12 g13 g21 g22 g23
          first
          | rfl
          | (exfalso; linarith)
        }
      exact hne (congrArg (Prod.mk j₁) (hSameM m₁ m₂ hb11 hb12 hb13 hb21 hb22 hb23))
    · intro P₀ Pc Q₀ Qc j m x
      have hAffStd : ∀ (m' : Fin 3) (S : Tet3),
          tetAffineMap (stdPrismTet j m') S x =
            tetBary0 (stdPrismTet j m') x • S.1 +
            tetBary1 (stdPrismTet j m') x • S.2.1 +
            tetBary2 (stdPrismTet j m') x • S.2.2.1 +
            tetBary3 (stdPrismTet j m') x • S.2.2.2 := by
        intro m' S
        change tetLinearPart (stdPrismTet j m') S x +
          (S.1 - tetLinearPart (stdPrismTet j m') S (stdPrismTet j m').1) = _
        have hLinSub : tetLinearPart (stdPrismTet j m') S x -
            tetLinearPart (stdPrismTet j m') S (stdPrismTet j m').1 =
            tetLinearPart (stdPrismTet j m') S (x - (stdPrismTet j m').1) :=
          (LinearMap.map_sub (tetLinearPart (stdPrismTet j m') S) x (stdPrismTet j m').1).symm
        calc tetLinearPart (stdPrismTet j m') S x +
              (S.1 - tetLinearPart (stdPrismTet j m') S (stdPrismTet j m').1)
            = S.1 + tetLinearPart (stdPrismTet j m') S (x - (stdPrismTet j m').1) := by
              rw [← hLinSub]; abel
          _ = _ := by
              change S.1 + (tetBary1 (stdPrismTet j m') x • (S.2.1 - S.1) +
                tetBary2 (stdPrismTet j m') x • (S.2.2.1 - S.1) +
                tetBary3 (stdPrismTet j m') x • (S.2.2.2 - S.1)) = _
              dsimp only [tetBary0]; module
      have hBoxBounds : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
          x 0 = a * (stdCorner2 j).1 + b * (stdCorner2 (nextCornerIdx j)).1 →
          x 1 = a * (stdCorner2 j).2 + b * (stdCorner2 (nextCornerIdx j)).2 →
          |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
        intro a b ha hb hab hx0 hx1
        have hCornerAbs : ∀ r : Fin 4, |(stdCorner2 r).1| = 1 ∧ |(stdCorner2 r).2| = 1 := by
          intro r; revert r; refine hFin4 _ ?_ ?_ ?_ ?_ <;> simp [hc0, hc1, hc2, hc3]
        obtain ⟨cj1, cj2⟩ := hCornerAbs j
        obtain ⟨cn1, cn2⟩ := hCornerAbs (nextCornerIdx j)
        constructor
        · rw [hx0]
          calc |a * (stdCorner2 j).1 + b * (stdCorner2 (nextCornerIdx j)).1|
              ≤ |a * (stdCorner2 j).1| + |b * (stdCorner2 (nextCornerIdx j)).1| := abs_add_le _ _
            _ = a + b := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, cj1, cn1, mul_one, mul_one]
            _ ≤ 1 := hab
        · rw [hx1]
          calc |a * (stdCorner2 j).2 + b * (stdCorner2 (nextCornerIdx j)).2|
              ≤ |a * (stdCorner2 j).2| + |b * (stdCorner2 (nextCornerIdx j)).2| := abs_add_le _ _
            _ = a + b := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, cj2, cn2, mul_one, mul_one]
            _ ≤ 1 := hab
      obtain ⟨hw1, hw2⟩ := hNuRecon j (x 0) (x 1)
      let j₁ := nextCornerIdx j
      revert m; refine hFin3 _ ?_ ?_ ?_
      · intro hx
        obtain ⟨hb0, hb1, hb2, hb3⟩ := (hStdCellIff j 0 x).mp hx
        obtain ⟨e0, e1, e2, e3⟩ := hStdBary0 j x
        have ha : 0 ≤ nu1 j (x 0) (x 1) := by linarith
        have hb : 0 ≤ nu2 j (x 0) (x 1) := by linarith
        have hab : nu1 j (x 0) (x 1) + nu2 j (x 0) (x 1) ≤ 1 := by linarith
        obtain ⟨hx0, hx1⟩ := hBoxBounds _ _ ha hb hab hw1 hw2
        obtain ⟨hR, hmu0, hmu1, hmu2, hmu3⟩ := hActiveQuad j (x 0) (x 1) ha hb
        refine ⟨hx0, hx1, by linarith, by linarith, ?_⟩
        rw [hAffStd 0 (prism12Tet P₀ Pc Q₀ Qc j 0), hPrismEvalDef P₀ Pc Q₀ Qc x]
        dsimp only
        rw [hSumPerm4 j]
        change tetBary0 (stdPrismTet j 0) x • P₀ +
            tetBary1 (stdPrismTet j 0) x • Qc j₁ +
            tetBary2 (stdPrismTet j 0) x • Pc j +
            tetBary3 (stdPrismTet j 0) x • Pc j₁ = _
        dsimp only [j₁]
        rw [e0, e1, e2, e3, hR, hmu0, hmu1, hmu2, hmu3]
        rw [hClampLo (x 2 - (nu1 j (x 0) (x 1) + nu2 j (x 0) (x 1))) _ (by linarith) (by linarith),
            hClampLo (x 2 - nu2 j (x 0) (x 1)) _ (by linarith) ha,
            hClampMid (x 2 - 0) (nu2 j (x 0) (x 1)) (by linarith) (by linarith),
            hClampZero, hClampZero]
        module
      · intro hx
        obtain ⟨hb0, hb1, hb2, hb3⟩ := (hStdCellIff j 1 x).mp hx
        obtain ⟨e0, e1, e2, e3⟩ := hStdBary1 j x
        have ha : 0 ≤ nu1 j (x 0) (x 1) := by linarith
        have hb : 0 ≤ nu2 j (x 0) (x 1) := by linarith
        have hab : nu1 j (x 0) (x 1) + nu2 j (x 0) (x 1) ≤ 1 := by linarith
        obtain ⟨hx0, hx1⟩ := hBoxBounds _ _ ha hb hab hw1 hw2
        obtain ⟨hR, hmu0, hmu1, hmu2, hmu3⟩ := hActiveQuad j (x 0) (x 1) ha hb
        refine ⟨hx0, hx1, by linarith, by linarith, ?_⟩
        rw [hAffStd 1 (prism12Tet P₀ Pc Q₀ Qc j 1), hPrismEvalDef P₀ Pc Q₀ Qc x]
        dsimp only
        rw [hSumPerm4 j]
        change tetBary0 (stdPrismTet j 1) x • P₀ +
            tetBary1 (stdPrismTet j 1) x • Qc j +
            tetBary2 (stdPrismTet j 1) x • Pc j +
            tetBary3 (stdPrismTet j 1) x • Qc j₁ = _
        dsimp only [j₁]
        rw [e0, e1, e2, e3, hR, hmu0, hmu1, hmu2, hmu3]
        rw [hClampLo (x 2 - (nu1 j (x 0) (x 1) + nu2 j (x 0) (x 1))) _ (by linarith) (by linarith),
            hClampMid (x 2 - nu2 j (x 0) (x 1)) _ (by linarith) (by linarith),
            hClampHi (x 2 - 0) (nu2 j (x 0) (x 1)) hb (by linarith),
            hClampZero, hClampZero]
        module
      · intro hx
        obtain ⟨hb0, hb1, hb2, hb3⟩ := (hStdCellIff j 2 x).mp hx
        obtain ⟨e0, e1, e2, e3⟩ := hStdBary2 j x
        have ha : 0 ≤ nu1 j (x 0) (x 1) := by linarith
        have hb : 0 ≤ nu2 j (x 0) (x 1) := by linarith
        have hab : nu1 j (x 0) (x 1) + nu2 j (x 0) (x 1) ≤ 1 := by linarith
        obtain ⟨hx0, hx1⟩ := hBoxBounds _ _ ha hb hab hw1 hw2
        obtain ⟨hR, hmu0, hmu1, hmu2, hmu3⟩ := hActiveQuad j (x 0) (x 1) ha hb
        refine ⟨hx0, hx1, by linarith, by linarith, ?_⟩
        rw [hAffStd 2 (prism12Tet P₀ Pc Q₀ Qc j 2), hPrismEvalDef P₀ Pc Q₀ Qc x]
        dsimp only
        rw [hSumPerm4 j]
        change tetBary0 (stdPrismTet j 2) x • P₀ +
            tetBary1 (stdPrismTet j 2) x • Q₀ +
            tetBary2 (stdPrismTet j 2) x • Qc j +
            tetBary3 (stdPrismTet j 2) x • Qc j₁ = _
        dsimp only [j₁]
        rw [e0, e1, e2, e3, hR, hmu0, hmu1, hmu2, hmu3]
        rw [hClampMid (x 2 - (nu1 j (x 0) (x 1) + nu2 j (x 0) (x 1))) _ (by linarith) (by linarith),
            hClampHi (x 2 - nu2 j (x 0) (x 1)) _ ha (by linarith),
            hClampHi (x 2 - 0) (nu2 j (x 0) (x 1)) hb (by linarith),
            hClampZero, hClampZero]
        module
    · intro P₀ Pc Q₀ Qc w₁ w₂ hw₁ hw₂
      obtain ⟨j, ha, hb⟩ := hExistsQuad w₁ w₂
      obtain ⟨hR, hmu0, hmu1, hmu2, hmu3⟩ := hActiveQuad j w₁ w₂ ha hb
      have hR_le : stdCrossR w₁ w₂ ≤ 1 := by rw [hCrossRDef]; exact max_le hw₁ hw₂
      have hab1 : nu1 j w₁ w₂ + nu2 j w₁ w₂ ≤ 1 := hR ▸ hR_le
      constructor
      · rw [hPrismEvalDef P₀ Pc Q₀ Qc (BraidClosure.mkR3 w₁ w₂ 0)]
        dsimp only
        rw [hMk0, hMk1, hMk2, hSumPerm4 j, hSumPerm4 j]
        rw [hR, hmu0, hmu1, hmu2, hmu3]
        rw [hClampLo (0 - (nu1 j w₁ w₂ + nu2 j w₁ w₂)) _ (by linarith) (by linarith),
            hClampLo (0 - nu2 j w₁ w₂) _ (by linarith) ha,
            hClampLo (0 - 0) _ (by linarith) hb,
            hClampZero, hClampZero]
        module
      · rw [hPrismEvalDef P₀ Pc Q₀ Qc (BraidClosure.mkR3 w₁ w₂ 1)]
        dsimp only
        rw [hMk0, hMk1, hMk2, hSumPerm4 j, hSumPerm4 j]
        rw [hR, hmu0, hmu1, hmu2, hmu3]
        rw [hClampHi (1 - (nu1 j w₁ w₂ + nu2 j w₁ w₂)) _ (by linarith) (by linarith),
            hClampHi (1 - nu2 j w₁ w₂) _ ha (by linarith),
            hClampHi (1 - 0) _ hb (by linarith),
            hClampZero, hClampZero]
        module
    · intro x hx0 hx1 hz0 hz1
      obtain ⟨j, ha, hb⟩ := hExistsQuad (x 0) (x 1)
      obtain ⟨hR, _, _, _, _⟩ := hActiveQuad j (x 0) (x 1) ha hb
      have hab : nu1 j (x 0) (x 1) + nu2 j (x 0) (x 1) ≤ 1 := by
        rw [← hR, hCrossRDef]; exact max_le hx0 hx1
      by_cases hz_m0 : x 2 ≤ nu2 j (x 0) (x 1)
      · refine ⟨j, 0, (hStdCellIff j 0 x).mpr ?_⟩
        obtain ⟨e0, e1, e2, e3⟩ := hStdBary0 j x
        rw [e0, e1, e2, e3]
        exact ⟨by linarith, hz0, ha, by linarith⟩
      · by_cases hz_m1 : x 2 ≤ nu1 j (x 0) (x 1) + nu2 j (x 0) (x 1)
        · refine ⟨j, 1, (hStdCellIff j 1 x).mpr ?_⟩
          obtain ⟨e0, e1, e2, e3⟩ := hStdBary1 j x
          rw [e0, e1, e2, e3]
          exact ⟨by linarith, by linarith, by linarith, hb⟩
        · refine ⟨j, 2, (hStdCellIff j 2 x).mpr ?_⟩
          obtain ⟨e0, e1, e2, e3⟩ := hStdBary2 j x
          rw [e0, e1, e2, e3]
          exact ⟨by linarith, by linarith, ha, hb⟩

  have hDomSeam : ∀ (M k : ℕ), 10 ≤ M → k < M →
      domCoreNextPt M k = domCorePt M ((k + 1) % M) ∧
      (∀ r : Fin 4, domCornerNextPt M k (3 / 2) r = domCornerPt M ((k + 1) % M) (3 / 2) r) := by
    have hRot1 : ∀ x₀ z₀ : ℝ,
        rotZ90 (BraidClosure.mkR3 x₀ (-1 * x₀) z₀) = BraidClosure.mkR3 x₀ (1 * x₀) z₀ := by
      intro x₀ z₀; refine hR3Ext _ _ ?_ ?_ ?_ <;> {
        dsimp [rotZ90]; simp only [hMk0, hMk1, hMk2]; try ring
      }
    have hRot1_core :
        rotZ90 (BraidClosure.mkR3 2 (2 * (-1)) 0) = BraidClosure.mkR3 2 (2 * 1) 0 := by
      refine hR3Ext _ _ ?_ ?_ ?_ <;> { dsimp [rotZ90]; simp only [hMk0, hMk1, hMk2]; try ring }
    have hRot3 : ∀ x₀ z₀ : ℝ,
        ((rotZ90)^[3]) (BraidClosure.mkR3 x₀ (1 * x₀) z₀) =
          BraidClosure.mkR3 x₀ (-1 * x₀) z₀ := by
      intro x₀ z₀
      change rotZ90 (rotZ90 (rotZ90 (BraidClosure.mkR3 x₀ (1 * x₀) z₀))) = _
      refine hR3Ext _ _ ?_ ?_ ?_ <;> { dsimp [rotZ90]; simp only [hMk0, hMk1, hMk2]; try ring }
    have hRot3_core :
        ((rotZ90)^[3]) (BraidClosure.mkR3 2 (2 * 1) 0) = BraidClosure.mkR3 2 (2 * (-1)) 0 := by
      change rotZ90 (rotZ90 (rotZ90 (BraidClosure.mkR3 2 (2 * 1) 0))) = _
      refine hR3Ext _ _ ?_ ?_ ?_ <;> { dsimp [rotZ90]; simp only [hMk0, hMk1, hMk2]; try ring }
    intro M k hM hk
    let n_east : ℕ := M - 3
    have hn_pos : 0 < n_east := by dsimp [n_east]; omega
    have hn_ne : (n_east : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hc_1 : k + 1 < n_east
    · have hk_lt : k < n_east := by omega
      have hmod : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt (by omega)
      constructor
      · rw [hmod]
        simp only [domCoreNextPt, domCorePt, domSliceParams, show k < M - 3 from hk_lt,
          show k + 1 < M - 3 from hc_1, ↓reduceIte]
      · intro r
        rw [hmod]
        simp only [domCornerNextPt, domCornerPt, domSliceParams, show k < M - 3 from hk_lt,
          show k + 1 < M - 3 from hc_1, ↓reduceIte]
    · by_cases hc_2 : k + 1 = n_east
      · have hk_lt : k < n_east := by omega
        have hmod : (k + 1) % M = n_east := by
          rw [hc_2]; exact Nat.mod_eq_of_lt (by dsimp [n_east]; omega)
        have hnot : ¬ (n_east < M - 3) := by dsimp [n_east]; omega
        have hsub1 : n_east - (M - 3) + 1 = 1 := by dsimp [n_east]; omega
        have hb_eq : -1 + 2 * ((k + 1 : ℕ) : ℝ) / ((M - 3 : ℕ) : ℝ) = 1 := by
          have hcast : ((k + 1 : ℕ) : ℝ) = (n_east : ℝ) := by exact_mod_cast hc_2
          change -1 + 2 * ((k + 1 : ℕ) : ℝ) / (n_east : ℝ) = 1
          rw [hcast, mul_div_assoc, div_self hn_ne]; ring
        constructor
        · rw [hmod]
          simp only [domCoreNextPt, domCorePt, domSliceParams, show k < M - 3 from hk_lt,
            hnot, ↓reduceIte, hsub1, hb_eq, Function.iterate_zero, id_eq, Function.iterate_one]
          exact hRot1_core.symm
        · intro r
          rw [hmod]
          simp only [domCornerNextPt, domCornerPt, domSliceParams, show k < M - 3 from hk_lt,
            hnot, ↓reduceIte, hsub1, hb_eq, Function.iterate_zero, id_eq, Function.iterate_one]
          exact (hRot1 _ _).symm
      · by_cases hc_3 : k + 1 < M
        · have hk_not : ¬ (k < M - 3) := by dsimp [n_east] at hc_1 hc_2; omega
          have hk1_not : ¬ (k + 1 < M - 3) := by dsimp [n_east] at hc_1; omega
          have hmod : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt hc_3
          let m₀ : ℕ := k - (M - 3) + 1
          have hm_1 : k + 1 - (M - 3) + 1 = m₀ + 1 := by dsimp [m₀]; omega
          constructor
          · rw [hmod]
            simp only [domCoreNextPt, domCorePt, domSliceParams, hk_not, hk1_not, ↓reduceIte, hm_1]
            change ((rotZ90)^[m₀]) (BraidClosure.mkR3 2 (2 * 1) 0) =
              ((rotZ90)^[m₀.succ]) (BraidClosure.mkR3 2 (2 * (-1)) 0)
            rw [Function.iterate_succ_apply rotZ90 m₀, hRot1_core]
          · intro r
            rw [hmod]
            simp only [domCornerNextPt, domCornerPt, domSliceParams, hk_not, hk1_not, ↓reduceIte, hm_1]
            change ((rotZ90)^[m₀]) _ = ((rotZ90)^[m₀.succ]) _
            rw [Function.iterate_succ_apply rotZ90 m₀, hRot1]
        · have hk_eq : k + 1 = M := by omega
          have hk_not : ¬ (k < M - 3) := by omega
          have h0_lt : 0 < M - 3 := hn_pos
          have hmod : (k + 1) % M = 0 := by rw [hk_eq, Nat.mod_self]
          have hm_3 : k - (M - 3) + 1 = 3 := by omega
          have ha0 : -1 + 2 * ((0 : ℕ) : ℝ) / ((M - 3 : ℕ) : ℝ) = -1 := by simp
          constructor
          · rw [hmod]
            simp only [domCoreNextPt, domCorePt, domSliceParams, hk_not, h0_lt, ↓reduceIte,
              hm_3, ha0, Function.iterate_zero, id_eq]
            exact hRot3_core
          · intro r
            rw [hmod]
            simp only [domCornerNextPt, domCornerPt, domSliceParams, hk_not, h0_lt, ↓reduceIte,
              hm_3, ha0, Function.iterate_zero, id_eq]
            exact hRot3 _ _

  have hUntwisted :
      ∀ (P₀ Q₀ u b₀ b₁ f₁ f₂ : R3) (L β_min r_star : ℝ),
        IsRightHandedONFrame u f₁ f₂ →
        0 < L → 0 < β_min → 0 < r_star →
        Q₀ - P₀ = L • u →
        β_min ≤ inner ℝ u b₀ → ‖b₀‖ ≤ 2 →
        β_min ≤ inner ℝ u b₁ → ‖b₁‖ ≤ 2 →
        r_star ≤ L * β_min / 16 →
        let Pc : Fin 4 → R3 := fun j =>
          miterPoint P₀ u b₀ f₁ f₂ r_star (stdCorner2 j).1 (stdCorner2 j).2
        let Qc : Fin 4 → R3 := fun j =>
          miterPoint Q₀ u b₁ f₁ f₂ r_star (stdCorner2 j).1 (stdCorner2 j).2
        let T : Fin 4 → Fin 3 → Tet3 := fun j m => prism12Tet P₀ Pc Q₀ Qc j m
        (∀ j m, 0 < tetDet (T j m)) ∧
        (∀ x : R3, |x 0| ≤ 1 → |x 1| ≤ 1 → 0 ≤ x 2 → x 2 ≤ 1 →
          ∃ p ∈ segment ℝ P₀ Q₀, ‖stdPrismEval P₀ Pc Q₀ Qc x - p‖ ≤ 8 * r_star / β_min) ∧
        (∀ x : R3, |x 0| ≤ 1 → |x 1| ≤ 1 → 0 ≤ x 2 → x 2 ≤ 1 →
          let y := stdPrismEval P₀ Pc Q₀ Qc x
          inner ℝ (y - P₀) f₁ = r_star * x 0 ∧
          inner ℝ (y - P₀) f₂ = r_star * x 1 ∧
          0 ≤ inner ℝ (y - P₀) b₀ ∧
          inner ℝ (y - Q₀) b₁ ≤ 0 ∧
          (inner ℝ (y - P₀) b₀ = 0 ↔ (x 2 = 0 ∧ y = miterPoint P₀ u b₀ f₁ f₂ r_star (x 0) (x 1))) ∧
          (inner ℝ (y - Q₀) b₁ = 0 ↔ (x 2 = 1 ∧ y = miterPoint Q₀ u b₁ f₁ f₂ r_star (x 0) (x 1)))) ∧
        (∀ x₁ x₂ : R3,
          |x₁ 0| ≤ 1 → |x₁ 1| ≤ 1 → 0 ≤ x₁ 2 → x₁ 2 ≤ 1 →
          |x₂ 0| ≤ 1 → |x₂ 1| ≤ 1 → 0 ≤ x₂ 2 → x₂ 2 ≤ 1 →
          stdPrismEval P₀ Pc Q₀ Qc x₁ = stdPrismEval P₀ Pc Q₀ Qc x₂ →
          x₁ = x₂) ∧
        (∀ y : R3,
          0 ≤ inner ℝ (y - P₀) b₀ →
          inner ℝ (y - Q₀) b₁ ≤ 0 →
          |inner ℝ (y - P₀) f₁| ≤ r_star →
          |inner ℝ (y - P₀) f₂| ≤ r_star →
          ∃ x : R3, |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 ∧
            stdPrismEval P₀ Pc Q₀ Qc x = y) := by
    intro P₀ Q₀ u b₀ b₁ f₁ f₂ L β_min r_star hFrame hL hβ hr hQP hb0_lo hb0_norm hb1_lo hb1_norm hr_le
    intro Pc Qc T
    rcases hFrame with ⟨hu_norm, hf1_norm, hf2_norm, huf1, huf2, hf12, hdet⟩
    have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm]; norm_num
    have hf11 : inner ℝ f₁ f₁ = 1 := by rw [real_inner_self_eq_norm_sq, hf1_norm]; norm_num
    have hf22 : inner ℝ f₂ f₂ = 1 := by rw [real_inner_self_eq_norm_sq, hf2_norm]; norm_num
    have hf1u : inner ℝ f₁ u = 0 := by rw [real_inner_comm, huf1]
    have hf2u : inner ℝ f₂ u = 0 := by rw [real_inner_comm, huf2]
    have hf21 : inner ℝ f₂ f₁ = 0 := by rw [real_inner_comm, hf12]
    have hr_ne : r_star ≠ 0 := ne_of_gt hr
    have hL_ne : L ≠ 0 := ne_of_gt hL
    have hβ_ne : β_min ≠ 0 := ne_of_gt hβ
    have hub0_pos : 0 < inner ℝ u b₀ := lt_of_lt_of_le hβ hb0_lo
    have hub1_pos : 0 < inner ℝ u b₁ := lt_of_lt_of_le hβ hb1_lo
    have hub0_ne : inner ℝ u b₀ ≠ 0 := ne_of_gt hub0_pos
    have hub1_ne : inner ℝ u b₁ ≠ 0 := ne_of_gt hub1_pos
    have hQ0_eq : Q₀ = P₀ + L • u := by
      calc Q₀ = P₀ + (Q₀ - P₀) := by abel
        _ = P₀ + L • u := by rw [hQP]
    have hβ_le2 : β_min ≤ 2 := by
      have h1 : inner ℝ u b₀ ≤ |inner ℝ u b₀| := le_abs_self _
      have h2 : |inner ℝ u b₀| ≤ ‖u‖ * ‖b₀‖ := abs_real_inner_le_norm u b₀
      rw [hu_norm, one_mul] at h2
      linarith

    have hBasis : ∀ v : R3, v = inner ℝ v u • u + inner ℝ v f₁ • f₁ + inner ℝ v f₂ • f₂ := by
      have hCrossEq : ∀ a b w : R3,
          inner ℝ a a = 1 → inner ℝ b b = 1 → inner ℝ w w = 1 →
          inner ℝ a b = 0 → det3Vec w a b = 1 →
          crossR3 a b = w := by
        intro a b w haa hbb hww hab hd
        have hsq : ‖crossR3 a b - w‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq]
          have hPoly : inner ℝ (crossR3 a b - w) (crossR3 a b - w) =
              (inner ℝ a a) * (inner ℝ b b) - (inner ℝ a b) ^ 2 -
              2 * det3Vec w a b + inner ℝ w w := by
            simp only [hInnerEq, crossR3, det3Vec, hMk0, hMk1, hMk2, hSubApp]
            ring
          rw [hPoly, haa, hbb, hab, hd, hww]; ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      have hc_1 : crossR3 f₁ f₂ = u := hCrossEq f₁ f₂ u hf11 hf22 huu hf12 hdet
      have hc_2 : crossR3 f₂ u = f₁ :=
        hCrossEq f₂ u f₁ hf22 huu hf11 hf2u (by simp only [det3Vec] at hdet ⊢; linarith)
      have hc_3 : crossR3 u f₁ = f₂ :=
        hCrossEq u f₁ f₂ huu hf11 hf22 huf1 (by simp only [det3Vec] at hdet ⊢; linarith)
      intro v
      have hCram : inner ℝ (crossR3 f₁ f₂) v • u +
          inner ℝ (crossR3 f₂ u) v • f₁ +
          inner ℝ (crossR3 u f₁) v • f₂ = det3Vec u f₁ f₂ • v := by
        refine hR3Ext _ _ ?_ ?_ ?_ <;> {
          simp only [hInnerEq, crossR3, det3Vec, hMk0, hMk1, hMk2, hAddApp, hSmulApp]
          ring
        }
      rw [hc_1, hc_2, hc_3, hdet, one_smul] at hCram
      rw [real_inner_comm u v, real_inner_comm f₁ v, real_inner_comm f₂ v]
      exact hCram.symm

    obtain ⟨ell0, hEll0Def⟩ :
        ∃ f : ℝ → ℝ → ℝ, ∀ w₁ w₂,
          f w₁ w₂ = inner ℝ ((r_star * w₁) • f₁ + (r_star * w₂) • f₂) b₀ / inner ℝ u b₀ :=
      ⟨fun w₁ w₂ => inner ℝ ((r_star * w₁) • f₁ + (r_star * w₂) • f₂) b₀ / inner ℝ u b₀,
       fun _ _ => rfl⟩
    obtain ⟨ell1, hEll1Def⟩ :
        ∃ f : ℝ → ℝ → ℝ, ∀ w₁ w₂,
          f w₁ w₂ = inner ℝ ((r_star * w₁) • f₁ + (r_star * w₂) • f₂) b₁ / inner ℝ u b₁ :=
      ⟨fun w₁ w₂ => inner ℝ ((r_star * w₁) • f₁ + (r_star * w₂) • f₂) b₁ / inner ℝ u b₁,
       fun _ _ => rfl⟩
    obtain ⟨dL, hdLDef⟩ :
        ∃ f : Fin 4 → ℝ, ∀ r,
          f r = L + ell0 (stdCorner2 r).1 (stdCorner2 r).2 - ell1 (stdCorner2 r).1 (stdCorner2 r).2 :=
      ⟨fun r => L + ell0 (stdCorner2 r).1 (stdCorner2 r).2 - ell1 (stdCorner2 r).1 (stdCorner2 r).2,
       fun _ => rfl⟩

    have hEll0Lin : ∀ a b x₁ x₂ y₁ y₂ : ℝ,
        ell0 (a * x₁ + b * y₁) (a * x₂ + b * y₂) = a * ell0 x₁ x₂ + b * ell0 y₁ y₂ := by
      intro a b x₁ x₂ y₁ y₂
      simp only [hEll0Def]
      have hv : (r_star * (a * x₁ + b * y₁)) • f₁ + (r_star * (a * x₂ + b * y₂)) • f₂ =
          a • ((r_star * x₁) • f₁ + (r_star * x₂) • f₂) +
          b • ((r_star * y₁) • f₁ + (r_star * y₂) • f₂) := by module
      rw [hv, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      ring
    have hEll1Lin : ∀ a b x₁ x₂ y₁ y₂ : ℝ,
        ell1 (a * x₁ + b * y₁) (a * x₂ + b * y₂) = a * ell1 x₁ x₂ + b * ell1 y₁ y₂ := by
      intro a b x₁ x₂ y₁ y₂
      simp only [hEll1Def]
      have hv : (r_star * (a * x₁ + b * y₁)) • f₁ + (r_star * (a * x₂ + b * y₂)) • f₂ =
          a • ((r_star * x₁) • f₁ + (r_star * x₂) • f₂) +
          b • ((r_star * y₁) • f₁ + (r_star * y₂) • f₂) := by module
      rw [hv, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      ring

    have hMiter0Eq : ∀ w₁ w₂ : ℝ,
        miterPoint P₀ u b₀ f₁ f₂ r_star w₁ w₂ =
          P₀ + (r_star * w₁) • f₁ + (r_star * w₂) • f₂ - ell0 w₁ w₂ • u := by
      intro w₁ w₂
      dsimp only [miterPoint]
      rw [← hEll0Def w₁ w₂, add_assoc]
    have hMiter1Eq : ∀ w₁ w₂ : ℝ,
        miterPoint Q₀ u b₁ f₁ f₂ r_star w₁ w₂ =
          Q₀ + (r_star * w₁) • f₁ + (r_star * w₂) • f₂ - ell1 w₁ w₂ • u := by
      intro w₁ w₂
      dsimp only [miterPoint]
      rw [← hEll1Def w₁ w₂, add_assoc]

    have hCornerBounds : ∀ r : Fin 4,
        |ell0 (stdCorner2 r).1 (stdCorner2 r).2| ≤ 4 * r_star / β_min ∧
        |ell1 (stdCorner2 r).1 (stdCorner2 r).2| ≤ 4 * r_star / β_min ∧
        |ell0 (stdCorner2 r).1 (stdCorner2 r).2| ≤ L / 4 ∧
        |ell1 (stdCorner2 r).1 (stdCorner2 r).2| ≤ L / 4 ∧
        L / 2 ≤ dL r ∧
        ‖Pc r - P₀‖ ≤ 8 * r_star / β_min ∧
        ‖Qc r - Q₀‖ ≤ 8 * r_star / β_min ∧
        Qc r = Pc r + dL r • u := by
      intro r
      have hCAbs : |(stdCorner2 r).1| = 1 ∧ |(stdCorner2 r).2| = 1 := by
        revert r; refine hFin4 _ ?_ ?_ ?_ ?_ <;> simp [hc0, hc1, hc2, hc3]
      let v_r : R3 := (r_star * (stdCorner2 r).1) • f₁ + (r_star * (stdCorner2 r).2) • f₂
      have hvr_norm : ‖v_r‖ ≤ 2 * r_star := by
        calc ‖v_r‖ ≤ ‖(r_star * (stdCorner2 r).1) • f₁‖ + ‖(r_star * (stdCorner2 r).2) • f₂‖ :=
            norm_add_le _ _
          _ = |r_star * (stdCorner2 r).1| * ‖f₁‖ + |r_star * (stdCorner2 r).2| * ‖f₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ = 2 * r_star := by
            rw [hf1_norm, hf2_norm, abs_mul, abs_mul, abs_of_pos hr, hCAbs.1, hCAbs.2]
            ring
      have he0_4r : |ell0 (stdCorner2 r).1 (stdCorner2 r).2| ≤ 4 * r_star / β_min := by
        rw [hEll0Def, abs_div, abs_of_pos hub0_pos, div_le_iff₀ hub0_pos]
        have h1 : |inner ℝ v_r b₀| ≤ 4 * r_star := by
          calc |inner ℝ v_r b₀| ≤ ‖v_r‖ * ‖b₀‖ := abs_real_inner_le_norm v_r b₀
            _ ≤ (2 * r_star) * 2 := mul_le_mul hvr_norm hb0_norm (norm_nonneg _) (by linarith)
            _ = 4 * r_star := by ring
        have h2 : (4 * r_star / β_min) * β_min ≤ (4 * r_star / β_min) * inner ℝ u b₀ :=
          mul_le_mul_of_nonneg_left hb0_lo (div_nonneg (by linarith) (le_of_lt hβ))
        rw [div_mul_cancel₀ _ hβ_ne] at h2
        linarith
      have he1_4r : |ell1 (stdCorner2 r).1 (stdCorner2 r).2| ≤ 4 * r_star / β_min := by
        rw [hEll1Def, abs_div, abs_of_pos hub1_pos, div_le_iff₀ hub1_pos]
        have h1 : |inner ℝ v_r b₁| ≤ 4 * r_star := by
          calc |inner ℝ v_r b₁| ≤ ‖v_r‖ * ‖b₁‖ := abs_real_inner_le_norm v_r b₁
            _ ≤ (2 * r_star) * 2 := mul_le_mul hvr_norm hb1_norm (norm_nonneg _) (by linarith)
            _ = 4 * r_star := by ring
        have h2 : (4 * r_star / β_min) * β_min ≤ (4 * r_star / β_min) * inner ℝ u b₁ :=
          mul_le_mul_of_nonneg_left hb1_lo (div_nonneg (by linarith) (le_of_lt hβ))
        rw [div_mul_cancel₀ _ hβ_ne] at h2
        linarith
      have h4r_L4 : 4 * r_star / β_min ≤ L / 4 := by
        rw [div_le_iff₀ hβ]; linarith
      have he0_L4 : |ell0 (stdCorner2 r).1 (stdCorner2 r).2| ≤ L / 4 := le_trans he0_4r h4r_L4
      have he1_L4 : |ell1 (stdCorner2 r).1 (stdCorner2 r).2| ≤ L / 4 := le_trans he1_4r h4r_L4
      have hdL_ge : L / 2 ≤ dL r := by
        rw [hdLDef]
        linarith [(abs_le.mp he0_L4).1, (abs_le.mp he1_L4).2]
      have h2r_le : 2 * r_star ≤ 4 * r_star / β_min := by
        rw [le_div_iff₀ hβ]; nlinarith
      have h44 : 4 * r_star / β_min + 4 * r_star / β_min = 8 * r_star / β_min := by ring
      have hPc_norm : ‖Pc r - P₀‖ ≤ 8 * r_star / β_min := by
        have hdiff : Pc r - P₀ = v_r - ell0 (stdCorner2 r).1 (stdCorner2 r).2 • u := by
          change miterPoint P₀ u b₀ f₁ f₂ r_star (stdCorner2 r).1 (stdCorner2 r).2 - P₀ = _
          rw [hMiter0Eq]; dsimp only [v_r]; abel
        rw [hdiff]
        calc ‖v_r - ell0 (stdCorner2 r).1 (stdCorner2 r).2 • u‖
            ≤ ‖v_r‖ + ‖ell0 (stdCorner2 r).1 (stdCorner2 r).2 • u‖ := norm_sub_le _ _
          _ = ‖v_r‖ + |ell0 (stdCorner2 r).1 (stdCorner2 r).2| := by
            rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
          _ ≤ 8 * r_star / β_min := by linarith
      have hQc_norm : ‖Qc r - Q₀‖ ≤ 8 * r_star / β_min := by
        have hdiff : Qc r - Q₀ = v_r - ell1 (stdCorner2 r).1 (stdCorner2 r).2 • u := by
          change miterPoint Q₀ u b₁ f₁ f₂ r_star (stdCorner2 r).1 (stdCorner2 r).2 - Q₀ = _
          rw [hMiter1Eq]; dsimp only [v_r]; abel
        rw [hdiff]
        calc ‖v_r - ell1 (stdCorner2 r).1 (stdCorner2 r).2 • u‖
            ≤ ‖v_r‖ + ‖ell1 (stdCorner2 r).1 (stdCorner2 r).2 • u‖ := norm_sub_le _ _
          _ = ‖v_r‖ + |ell1 (stdCorner2 r).1 (stdCorner2 r).2| := by
            rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
          _ ≤ 8 * r_star / β_min := by linarith
      have hQc_eq : Qc r = Pc r + dL r • u := by
        change miterPoint Q₀ u b₁ f₁ f₂ r_star (stdCorner2 r).1 (stdCorner2 r).2 =
          miterPoint P₀ u b₀ f₁ f₂ r_star (stdCorner2 r).1 (stdCorner2 r).2 + dL r • u
        rw [hMiter0Eq, hMiter1Eq, hQ0_eq, hdLDef]
        module
      exact ⟨he0_4r, he1_4r, he0_L4, he1_L4, hdL_ge, hPc_norm, hQc_norm, hQc_eq⟩

    have hDetAll : ∀ j m, 0 < tetDet (T j m) := by
      have hDetFrame : ∀ a₁ b₁' c₁ a₂ b₂' c₂ a₃ b₃' c₃ : ℝ,
          det3Vec (a₁ • u + b₁' • f₁ + c₁ • f₂)
                  (a₂ • u + b₂' • f₁ + c₂ • f₂)
                  (a₃ • u + b₃' • f₁ + c₃ • f₂) =
          (a₁ * (b₂' * c₃ - c₂ * b₃') -
           b₁' * (a₂ * c₃ - c₂ * a₃) +
           c₁ * (a₂ * b₃' - b₂' * a₃)) * det3Vec u f₁ f₂ := by
        intros; simp only [det3Vec, hAddApp, hSmulApp]; ring
      have hPcSub : ∀ r : Fin 4,
          Pc r - P₀ = (-ell0 (stdCorner2 r).1 (stdCorner2 r).2) • u +
            (r_star * (stdCorner2 r).1) • f₁ + (r_star * (stdCorner2 r).2) • f₂ := by
        intro r
        change miterPoint P₀ u b₀ f₁ f₂ r_star (stdCorner2 r).1 (stdCorner2 r).2 - P₀ = _
        rw [hMiter0Eq]; module
      have hQcSub : ∀ r : Fin 4,
          Qc r - P₀ = (L - ell1 (stdCorner2 r).1 (stdCorner2 r).2) • u +
            (r_star * (stdCorner2 r).1) • f₁ + (r_star * (stdCorner2 r).2) • f₂ := by
        intro r
        change miterPoint Q₀ u b₁ f₁ f₂ r_star (stdCorner2 r).1 (stdCorner2 r).2 - P₀ = _
        rw [hMiter1Eq, hQ0_eq]; module
      have hQ0Sub : Q₀ - P₀ = L • u + (0 : ℝ) • f₁ + (0 : ℝ) • f₂ := by
        rw [hQP]; module
      have hCross2 : ∀ j : Fin 4,
          (stdCorner2 j).1 * (stdCorner2 (nextCornerIdx j)).2 -
          (stdCorner2 j).2 * (stdCorner2 (nextCornerIdx j)).1 = 2 := by
        intro j; revert j; refine hFin4 _ ?_ ?_ ?_ ?_ <;> {
          simp only [hnx0, hnx1, hnx2, hnx3, hc0, hc1, hc2, hc3]; norm_num
        }
      intro j m
      let j₁ := nextCornerIdx j
      have hdL0 : L / 2 ≤ dL j := (hCornerBounds j).2.2.2.2.1
      have hdL1 : L / 2 ≤ dL j₁ := (hCornerBounds j₁).2.2.2.2.1
      have hcr2 := hCross2 j
      have hr2_pos : 0 < r_star ^ 2 := pow_pos hr 2
      revert m; refine hFin3 _ ?_ ?_ ?_
      · change 0 < det3Vec (Qc j₁ - P₀) (Pc j - P₀) (Pc j₁ - P₀)
        rw [hQcSub j₁, hPcSub j, hPcSub j₁, hDetFrame, hdet, mul_one]
        have hEq :
            ((L - ell1 (stdCorner2 j₁).1 (stdCorner2 j₁).2) *
              ((r_star * (stdCorner2 j).1) * (r_star * (stdCorner2 j₁).2) -
               (r_star * (stdCorner2 j).2) * (r_star * (stdCorner2 j₁).1)) -
             (r_star * (stdCorner2 j₁).1) *
              ((-ell0 (stdCorner2 j).1 (stdCorner2 j).2) * (r_star * (stdCorner2 j₁).2) -
               (r_star * (stdCorner2 j).2) * (-ell0 (stdCorner2 j₁).1 (stdCorner2 j₁).2)) +
             (r_star * (stdCorner2 j₁).2) *
              ((-ell0 (stdCorner2 j).1 (stdCorner2 j).2) * (r_star * (stdCorner2 j₁).1) -
               (r_star * (stdCorner2 j).1) * (-ell0 (stdCorner2 j₁).1 (stdCorner2 j₁).2))) =
            r_star ^ 2 * ((stdCorner2 j).1 * (stdCorner2 j₁).2 -
              (stdCorner2 j).2 * (stdCorner2 j₁).1) * dL j₁ := by
          rw [hdLDef j₁]; ring
        rw [hEq, hcr2]; nlinarith
      · change 0 < det3Vec (Qc j - P₀) (Pc j - P₀) (Qc j₁ - P₀)
        rw [hQcSub j, hPcSub j, hQcSub j₁, hDetFrame, hdet, mul_one]
        have hEq :
            ((L - ell1 (stdCorner2 j).1 (stdCorner2 j).2) *
              ((r_star * (stdCorner2 j).1) * (r_star * (stdCorner2 j₁).2) -
               (r_star * (stdCorner2 j).2) * (r_star * (stdCorner2 j₁).1)) -
             (r_star * (stdCorner2 j).1) *
              ((-ell0 (stdCorner2 j).1 (stdCorner2 j).2) * (r_star * (stdCorner2 j₁).2) -
               (r_star * (stdCorner2 j).2) * (L - ell1 (stdCorner2 j₁).1 (stdCorner2 j₁).2)) +
             (r_star * (stdCorner2 j).2) *
              ((-ell0 (stdCorner2 j).1 (stdCorner2 j).2) * (r_star * (stdCorner2 j₁).1) -
               (r_star * (stdCorner2 j).1) * (L - ell1 (stdCorner2 j₁).1 (stdCorner2 j₁).2))) =
            r_star ^ 2 * ((stdCorner2 j).1 * (stdCorner2 j₁).2 -
              (stdCorner2 j).2 * (stdCorner2 j₁).1) * dL j := by
          rw [hdLDef j]; ring
        rw [hEq, hcr2]; nlinarith
      · change 0 < det3Vec (Q₀ - P₀) (Qc j - P₀) (Qc j₁ - P₀)
        rw [hQ0Sub, hQcSub j, hQcSub j₁, hDetFrame, hdet, mul_one]
        have hEq :
            (L * ((r_star * (stdCorner2 j).1) * (r_star * (stdCorner2 j₁).2) -
                  (r_star * (stdCorner2 j).2) * (r_star * (stdCorner2 j₁).1)) -
             0 * ((L - ell1 (stdCorner2 j).1 (stdCorner2 j).2) * (r_star * (stdCorner2 j₁).2) -
                  (r_star * (stdCorner2 j).2) * (L - ell1 (stdCorner2 j₁).1 (stdCorner2 j₁).2)) +
             0 * ((L - ell1 (stdCorner2 j).1 (stdCorner2 j).2) * (r_star * (stdCorner2 j₁).1) -
                  (r_star * (stdCorner2 j).1) * (L - ell1 (stdCorner2 j₁).1 (stdCorner2 j₁).2))) =
            r_star ^ 2 * ((stdCorner2 j).1 * (stdCorner2 j₁).2 -
              (stdCorner2 j).2 * (stdCorner2 j₁).1) * L := by
          ring
        rw [hEq, hcr2]; nlinarith

    have hDistBox : ∀ x : R3, |x 0| ≤ 1 → |x 1| ≤ 1 → 0 ≤ x 2 → x 2 ≤ 1 →
        ∃ p ∈ segment ℝ P₀ Q₀, ‖stdPrismEval P₀ Pc Q₀ Qc x - p‖ ≤ 8 * r_star / β_min := by
      intro x hx0 hx1 hz0 hz1
      obtain ⟨j, ha, hb⟩ := hExistsQuad (x 0) (x 1)
      obtain ⟨hR, hmu0, hmu1, hmu2, hmu3⟩ := hActiveQuad j (x 0) (x 1) ha hb
      let j₁ := nextCornerIdx j
      let R := stdCrossR (x 0) (x 1)
      have hR_le : R ≤ 1 := by dsimp [R]; rw [hCrossRDef]; exact max_le hx0 hx1
      have h1R : 0 ≤ 1 - R := by linarith
      set wQ₀ := stdClamp (x 2 - R) 0 (1 - R)
      set wP₀ := (1 - R) - wQ₀
      set q₀ := stdClamp (x 2 - nu2 j (x 0) (x 1)) 0 (nu1 j (x 0) (x 1))
      set p₀ := nu1 j (x 0) (x 1) - q₀
      set q₁ := stdClamp (x 2 - 0) 0 (nu2 j (x 0) (x 1))
      set p₁ := nu2 j (x 0) (x 1) - q₁
      obtain ⟨hwQ_lo, hwQ_hi⟩ := hClampBounds (x 2 - R) (1 - R) h1R
      obtain ⟨hq0_lo, hq0_hi⟩ := hClampBounds (x 2 - nu2 j (x 0) (x 1)) (nu1 j (x 0) (x 1)) ha
      obtain ⟨hq1_lo, hq1_hi⟩ := hClampBounds (x 2 - 0) (nu2 j (x 0) (x 1)) hb
      have hwP_lo : 0 ≤ wP₀ := by dsimp only [wP₀]; linarith
      have hp0_lo : 0 ≤ p₀ := by dsimp only [p₀]; linarith
      have hp1_lo : 0 ≤ p₁ := by dsimp only [p₁]; linarith
      let θ := wQ₀ + q₀ + q₁
      have hθ_lo : 0 ≤ θ := by dsimp only [θ]; linarith
      have hθ_hi : θ ≤ 1 := by
        have hsum : (wP₀ + p₀ + p₁) + θ = 1 := by
          dsimp only [wP₀, p₀, p₁, θ, R]; linarith [hR]
        linarith
      let p : R3 := (1 - θ) • P₀ + θ • Q₀
      have hp_seg : p ∈ segment ℝ P₀ Q₀ := ⟨1 - θ, θ, by linarith, hθ_lo, by ring, rfl⟩
      refine ⟨p, hp_seg, ?_⟩
      have hDiff : stdPrismEval P₀ Pc Q₀ Qc x - p =
          p₀ • (Pc j - P₀) + q₀ • (Qc j - Q₀) +
          p₁ • (Pc j₁ - P₀) + q₁ • (Qc j₁ - Q₀) := by
        rw [hPrismEvalDef P₀ Pc Q₀ Qc x]
        dsimp only [p]
        rw [hSumPerm4 j]
        rw [hmu0, hmu1, hmu2, hmu3, hClampZero, hClampZero]
        have hw : 1 - θ = wP₀ + p₀ + p₁ := by
          dsimp only [wP₀, p₀, p₁, θ, R]; linarith [hR]
        rw [hw]
        dsimp only [θ, wP₀, wQ₀, p₀, q₀, p₁, q₁, R, j₁]
        module
      rw [hDiff]
      let B := 8 * r_star / β_min
      have hB_pos : 0 ≤ B := div_nonneg (by linarith) (le_of_lt hβ)
      have hb_Pj : ‖Pc j - P₀‖ ≤ B := (hCornerBounds j).2.2.2.2.2.1
      have hb_Qj : ‖Qc j - Q₀‖ ≤ B := (hCornerBounds j).2.2.2.2.2.2.1
      have hb_Pj1 : ‖Pc j₁ - P₀‖ ≤ B := (hCornerBounds j₁).2.2.2.2.2.1
      have hb_Qj1 : ‖Qc j₁ - Q₀‖ ≤ B := (hCornerBounds j₁).2.2.2.2.2.2.1
      calc ‖p₀ • (Pc j - P₀) + q₀ • (Qc j - Q₀) + p₁ • (Pc j₁ - P₀) + q₁ • (Qc j₁ - Q₀)‖
          ≤ ‖p₀ • (Pc j - P₀) + q₀ • (Qc j - Q₀) + p₁ • (Pc j₁ - P₀)‖ + ‖q₁ • (Qc j₁ - Q₀)‖ :=
            norm_add_le _ _
        _ ≤ ‖p₀ • (Pc j - P₀) + q₀ • (Qc j - Q₀)‖ + ‖p₁ • (Pc j₁ - P₀)‖ + ‖q₁ • (Qc j₁ - Q₀)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ‖p₀ • (Pc j - P₀)‖ + ‖q₀ • (Qc j - Q₀)‖ + ‖p₁ • (Pc j₁ - P₀)‖ + ‖q₁ • (Qc j₁ - Q₀)‖ :=
            add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
        _ = p₀ * ‖Pc j - P₀‖ + q₀ * ‖Qc j - Q₀‖ + p₁ * ‖Pc j₁ - P₀‖ + q₁ * ‖Qc j₁ - Q₀‖ := by
            rw [norm_smul, norm_smul, norm_smul, norm_smul,
                Real.norm_of_nonneg hp0_lo, Real.norm_of_nonneg hq0_lo,
                Real.norm_of_nonneg hp1_lo, Real.norm_of_nonneg hq1_lo]
        _ ≤ p₀ * B + q₀ * B + p₁ * B + q₁ * B := by gcongr
        _ = R * B := by
            have hpq : p₀ + q₀ + p₁ + q₁ = R := by
              dsimp only [p₀, p₁, R]; linarith [hR]
            calc p₀ * B + q₀ * B + p₁ * B + q₁ * B
                = (p₀ + q₀ + p₁ + q₁) * B := by ring
              _ = R * B := by rw [hpq]
        _ ≤ 1 * B := mul_le_mul_of_nonneg_right hR_le hB_pos
        _ = B := one_mul B

    obtain ⟨G, hGDef⟩ :
        ∃ f : ℝ → ℝ → ℝ → ℝ, ∀ w₁ w₂ t,
          f w₁ w₂ t =
            let R := stdCrossR w₁ w₂
            L * stdClamp (t - R) 0 (1 - R) +
              ∑ r : Fin 4,
                dL r * stdClamp (t - stdCrossMu w₁ w₂ (nextCornerIdx r)) 0 (stdCrossMu w₁ w₂ r) :=
      ⟨fun w₁ w₂ t =>
        let R := stdCrossR w₁ w₂
        L * stdClamp (t - R) 0 (1 - R) +
          ∑ r : Fin 4,
            dL r * stdClamp (t - stdCrossMu w₁ w₂ (nextCornerIdx r)) 0 (stdCrossMu w₁ w₂ r),
       fun _ _ _ => rfl⟩

    have hGActive : ∀ (j : Fin 4) (w₁ w₂ t : ℝ),
        0 ≤ nu1 j w₁ w₂ → 0 ≤ nu2 j w₁ w₂ →
        G w₁ w₂ t =
          dL (nextCornerIdx j) * stdClamp t 0 (nu2 j w₁ w₂) +
          dL j * stdClamp (t - nu2 j w₁ w₂) 0 (nu1 j w₁ w₂) +
          L * stdClamp (t - (nu1 j w₁ w₂ + nu2 j w₁ w₂)) 0 (1 - (nu1 j w₁ w₂ + nu2 j w₁ w₂)) := by
      intro j w₁ w₂ t ha hb
      obtain ⟨hR, hmu0, hmu1, hmu2, hmu3⟩ := hActiveQuad j w₁ w₂ ha hb
      rw [hGDef w₁ w₂ t]
      dsimp only
      rw [hSumPerm4R j, hR, hmu0, hmu1, hmu2, hmu3, sub_zero, hClampZero, hClampZero]
      ring

    have hEvalFiber : ∀ x : R3, |x 0| ≤ 1 → |x 1| ≤ 1 →
        stdPrismEval P₀ Pc Q₀ Qc x =
          miterPoint P₀ u b₀ f₁ f₂ r_star (x 0) (x 1) + G (x 0) (x 1) (x 2) • u := by
      intro x _ _
      set w₁ := x 0
      set w₂ := x 1
      set t := x 2
      obtain ⟨j, ha, hb⟩ := hExistsQuad w₁ w₂
      obtain ⟨hw1, hw2⟩ := hNuRecon j w₁ w₂
      obtain ⟨hR, hmu0, hmu1, hmu2, hmu3⟩ := hActiveQuad j w₁ w₂ ha hb
      let j₁ := nextCornerIdx j
      have hQc_j : Qc j = Pc j + dL j • u := (hCornerBounds j).2.2.2.2.2.2.2
      have hQc_j1 : Qc j₁ = Pc j₁ + dL j₁ • u := (hCornerBounds j₁).2.2.2.2.2.2.2
      have hG_eq := hGActive j w₁ w₂ t ha hb
      have hBaseEq :
          (1 - (nu1 j w₁ w₂ + nu2 j w₁ w₂)) • P₀ +
          nu1 j w₁ w₂ • Pc j + nu2 j w₁ w₂ • Pc j₁ =
          miterPoint P₀ u b₀ f₁ f₂ r_star w₁ w₂ := by
        have he0_lin : ell0 w₁ w₂ =
            nu1 j w₁ w₂ * ell0 (stdCorner2 j).1 (stdCorner2 j).2 +
            nu2 j w₁ w₂ * ell0 (stdCorner2 j₁).1 (stdCorner2 j₁).2 := by
          have h := hEll0Lin (nu1 j w₁ w₂) (nu2 j w₁ w₂)
            (stdCorner2 j).1 (stdCorner2 j).2 (stdCorner2 j₁).1 (stdCorner2 j₁).2
          rw [← hw1, ← hw2] at h
          exact h
        have hrw : (r_star * w₁) • f₁ + (r_star * w₂) • f₂ =
            (r_star * (nu1 j w₁ w₂ * (stdCorner2 j).1 + nu2 j w₁ w₂ * (stdCorner2 j₁).1)) • f₁ +
            (r_star * (nu1 j w₁ w₂ * (stdCorner2 j).2 + nu2 j w₁ w₂ * (stdCorner2 j₁).2)) • f₂ := by
          dsimp only [j₁]; rw [← hw1, ← hw2]
        change (1 - (nu1 j w₁ w₂ + nu2 j w₁ w₂)) • P₀ +
            nu1 j w₁ w₂ • miterPoint P₀ u b₀ f₁ f₂ r_star (stdCorner2 j).1 (stdCorner2 j).2 +
            nu2 j w₁ w₂ • miterPoint P₀ u b₀ f₁ f₂ r_star (stdCorner2 j₁).1 (stdCorner2 j₁).2 =
            miterPoint P₀ u b₀ f₁ f₂ r_star w₁ w₂
        rw [hMiter0Eq, hMiter0Eq, hMiter0Eq, he0_lin]
        have hRhs : P₀ + (r_star * w₁) • f₁ + (r_star * w₂) • f₂ =
            P₀ + ((r_star * w₁) • f₁ + (r_star * w₂) • f₂) := by abel
        rw [hRhs, hrw]
        dsimp only [j₁]
        module
      rw [hPrismEvalDef P₀ Pc Q₀ Qc x]
      change (let R := stdCrossR w₁ w₂
        let wQ₀ := stdClamp (t - R) 0 (1 - R)
        let wP₀ := (1 - R) - wQ₀
        let qFn : Fin 4 → ℝ := fun r =>
          stdClamp (t - stdCrossMu w₁ w₂ (nextCornerIdx r)) 0 (stdCrossMu w₁ w₂ r)
        let pFn : Fin 4 → ℝ := fun r => stdCrossMu w₁ w₂ r - qFn r
        wP₀ • P₀ + wQ₀ • Q₀ + ∑ r : Fin 4, (pFn r • Pc r + qFn r • Qc r)) =
        miterPoint P₀ u b₀ f₁ f₂ r_star w₁ w₂ + G w₁ w₂ t • u
      dsimp only
      rw [hSumPerm4 j]
      rw [hR, hmu0, hmu1, hmu2, hmu3, sub_zero, hClampZero, hClampZero,
          hQ0_eq, hQc_j, hQc_j1, hG_eq, ← hBaseEq]
      dsimp only [j₁]
      module

    have hGProps : ∀ w₁ w₂ : ℝ, |w₁| ≤ 1 → |w₂| ≤ 1 →
        G w₁ w₂ 0 = 0 ∧
        G w₁ w₂ 1 = L + ell0 w₁ w₂ - ell1 w₁ w₂ ∧
        miterPoint P₀ u b₀ f₁ f₂ r_star w₁ w₂ + G w₁ w₂ 1 • u =
          miterPoint Q₀ u b₁ f₁ f₂ r_star w₁ w₂ ∧
        (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 →
          (L / 2) * (t₂ - t₁) ≤ G w₁ w₂ t₂ - G w₁ w₂ t₁) := by
      intro w₁ w₂ hw₁ hw₂
      obtain ⟨j, ha, hb⟩ := hExistsQuad w₁ w₂
      obtain ⟨hw1_eq, hw2_eq⟩ := hNuRecon j w₁ w₂
      obtain ⟨hR, _, _, _, _⟩ := hActiveQuad j w₁ w₂ ha hb
      let j₁ := nextCornerIdx j
      set μ₁ := nu1 j w₁ w₂
      set μ₂ := nu2 j w₁ w₂
      let R := μ₁ + μ₂
      have hR_le : R ≤ 1 := by
        dsimp only [R]; rw [← hR, hCrossRDef]; exact max_le hw₁ hw₂
      have hG0 : G w₁ w₂ 0 = 0 := by
        rw [hGActive j w₁ w₂ 0 ha hb]
        rw [hClampLo 0 μ₂ le_rfl hb, hClampLo (0 - μ₂) μ₁ (by linarith) ha,
            hClampLo (0 - R) (1 - R) (by dsimp [R]; linarith) (by dsimp [R]; linarith)]
        ring
      have hG1 : G w₁ w₂ 1 = L + ell0 w₁ w₂ - ell1 w₁ w₂ := by
        rw [hGActive j w₁ w₂ 1 ha hb]
        rw [hClampHi 1 μ₂ hb (by dsimp [R] at hR_le; linarith),
            hClampHi (1 - μ₂) μ₁ ha (by dsimp [R] at hR_le; linarith),
            hClampMid (1 - R) (1 - R) (by dsimp [R] at hR_le; linarith) le_rfl]
        have he0 : ell0 w₁ w₂ =
            μ₁ * ell0 (stdCorner2 j).1 (stdCorner2 j).2 +
            μ₂ * ell0 (stdCorner2 j₁).1 (stdCorner2 j₁).2 := by
          have h := hEll0Lin μ₁ μ₂
            (stdCorner2 j).1 (stdCorner2 j).2 (stdCorner2 j₁).1 (stdCorner2 j₁).2
          rw [← hw1_eq, ← hw2_eq] at h; exact h
        have he1 : ell1 w₁ w₂ =
            μ₁ * ell1 (stdCorner2 j).1 (stdCorner2 j).2 +
            μ₂ * ell1 (stdCorner2 j₁).1 (stdCorner2 j₁).2 := by
          have h := hEll1Lin μ₁ μ₂
            (stdCorner2 j).1 (stdCorner2 j).2 (stdCorner2 j₁).1 (stdCorner2 j₁).2
          rw [← hw1_eq, ← hw2_eq] at h; exact h
        rw [hdLDef j, hdLDef j₁, he0, he1]
        dsimp only [R, j₁]
        ring
      have hMit1 : miterPoint P₀ u b₀ f₁ f₂ r_star w₁ w₂ + G w₁ w₂ 1 • u =
          miterPoint Q₀ u b₁ f₁ f₂ r_star w₁ w₂ := by
        rw [hG1, hMiter0Eq, hMiter1Eq, hQ0_eq]
        module
      have hGMono : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 →
          (L / 2) * (t₂ - t₁) ≤ G w₁ w₂ t₂ - G w₁ w₂ t₁ := by
        have hPiece : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
            let a := min μ₂ t
            let b := min R (max μ₂ t)
            let c := max R t
            stdClamp t 0 μ₂ = a ∧
            stdClamp (t - μ₂) 0 μ₁ = b - μ₂ ∧
            stdClamp (t - R) 0 (1 - R) = c - R ∧
            a + b + c = μ₂ + R + t := by
          intro t ht0 ht1 a b c
          have hμ2_le_R : μ₂ ≤ R := by dsimp [R]; linarith
          rcases le_total t μ₂ with ht_mu2 | hmu2_t
          · have ha_eq : a = t := min_eq_right ht_mu2
            have hb_eq : b = μ₂ := by
              dsimp [b]; rw [max_eq_left ht_mu2, min_eq_right hμ2_le_R]
            have hc_eq : c = R := max_eq_left (le_trans ht_mu2 hμ2_le_R)
            refine ⟨?_, ?_, ?_, by linarith⟩
            · rw [ha_eq]; exact hClampMid t μ₂ ht0 ht_mu2
            · rw [hb_eq, sub_self]; exact hClampLo (t - μ₂) μ₁ (by linarith) ha
            · rw [hc_eq, sub_self]; exact hClampLo (t - R) (1 - R) (by linarith) (by linarith)
          · rcases le_total t R with ht_R | hR_t
            · have ha_eq : a = μ₂ := min_eq_left hmu2_t
              have hb_eq : b = t := by
                dsimp [b]; rw [max_eq_right hmu2_t, min_eq_right ht_R]
              have hc_eq : c = R := max_eq_left ht_R
              refine ⟨?_, ?_, ?_, by linarith⟩
              · rw [ha_eq]; exact hClampHi t μ₂ hb hmu2_t
              · rw [hb_eq]; exact hClampMid (t - μ₂) μ₁ (by linarith) (by dsimp [R] at ht_R; linarith)
              · rw [hc_eq, sub_self]; exact hClampLo (t - R) (1 - R) (by linarith) (by linarith)
            · have ha_eq : a = μ₂ := min_eq_left (le_trans hμ2_le_R hR_t)
              have hb_eq : b = R := by
                dsimp [b]; rw [max_eq_right (le_trans hμ2_le_R hR_t), min_eq_left hR_t]
              have hc_eq : c = t := max_eq_right hR_t
              refine ⟨?_, ?_, ?_, by linarith⟩
              · rw [ha_eq]; exact hClampHi t μ₂ hb (le_trans hμ2_le_R hR_t)
              · rw [hb_eq, show R - μ₂ = μ₁ by dsimp [R]; ring]
                exact hClampHi (t - μ₂) μ₁ ha (by dsimp [R] at hR_t; linarith)
              · rw [hc_eq]; exact hClampMid (t - R) (1 - R) (by linarith) (by linarith)
        intro t₁ t₂ ht1_0 ht12 ht2_1
        obtain ⟨p1a, p1b, p1c, p1s⟩ := hPiece t₁ ht1_0 (le_trans ht12 ht2_1)
        obtain ⟨p2a, p2b, p2c, p2s⟩ := hPiece t₂ (le_trans ht1_0 ht12) ht2_1
        rw [hGActive j w₁ w₂ t₁ ha hb, hGActive j w₁ w₂ t₂ ha hb]
        change (L / 2) * (t₂ - t₁) ≤
          (dL j₁ * stdClamp t₂ 0 μ₂ + dL j * stdClamp (t₂ - μ₂) 0 μ₁ + L * stdClamp (t₂ - R) 0 (1 - R)) -
          (dL j₁ * stdClamp t₁ 0 μ₂ + dL j * stdClamp (t₁ - μ₂) 0 μ₁ + L * stdClamp (t₁ - R) 0 (1 - R))
        rw [p1a, p1b, p1c, p2a, p2b, p2c]
        have hda : 0 ≤ min μ₂ t₂ - min μ₂ t₁ := sub_nonneg.mpr (min_le_min_left μ₂ ht12)
        have hdb : 0 ≤ min R (max μ₂ t₂) - min R (max μ₂ t₁) :=
          sub_nonneg.mpr (min_le_min_left R (max_le_max_left μ₂ ht12))
        have hdc : 0 ≤ max R t₂ - max R t₁ := sub_nonneg.mpr (max_le_max_left R ht12)
        have hdL_j1 : L / 2 ≤ dL j₁ := (hCornerBounds j₁).2.2.2.2.1
        have hdL_j : L / 2 ≤ dL j := (hCornerBounds j).2.2.2.2.1
        nlinarith
      exact ⟨hG0, hG1, hMit1, hGMono⟩

    have hMiterProps : ∀ w₁ w₂ : ℝ,
        inner ℝ (miterPoint P₀ u b₀ f₁ f₂ r_star w₁ w₂ - P₀) f₁ = r_star * w₁ ∧
        inner ℝ (miterPoint P₀ u b₀ f₁ f₂ r_star w₁ w₂ - P₀) f₂ = r_star * w₂ ∧
        inner ℝ (miterPoint P₀ u b₀ f₁ f₂ r_star w₁ w₂ - P₀) u = -ell0 w₁ w₂ ∧
        inner ℝ (miterPoint P₀ u b₀ f₁ f₂ r_star w₁ w₂ - P₀) b₀ = 0 ∧
        inner ℝ (miterPoint Q₀ u b₁ f₁ f₂ r_star w₁ w₂ - Q₀) b₁ = 0 := by
      intro w₁ w₂
      have hSub0 : miterPoint P₀ u b₀ f₁ f₂ r_star w₁ w₂ - P₀ =
          ((r_star * w₁) • f₁ + (r_star * w₂) • f₂) - ell0 w₁ w₂ • u := by
        rw [hMiter0Eq]; abel
      have hSub1 : miterPoint Q₀ u b₁ f₁ f₂ r_star w₁ w₂ - Q₀ =
          ((r_star * w₁) • f₁ + (r_star * w₂) • f₂) - ell1 w₁ w₂ • u := by
        rw [hMiter1Eq]; abel
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hSub0]
        simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hf11, hf21, huf1]
        ring
      · rw [hSub0]
        simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hf12, hf22, huf2]
        ring
      · rw [hSub0]
        simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hf1u, hf2u, huu]
        ring
      · rw [hSub0, inner_sub_left, real_inner_smul_left, hEll0Def]
        rw [div_mul_cancel₀ _ hub0_ne, sub_self]
      · rw [hSub1, inner_sub_left, real_inner_smul_left, hEll1Def]
        rw [div_mul_cancel₀ _ hub1_ne, sub_self]

    have hFibCell : ∀ x : R3, |x 0| ≤ 1 → |x 1| ≤ 1 → 0 ≤ x 2 → x 2 ≤ 1 →
        let y := stdPrismEval P₀ Pc Q₀ Qc x
        inner ℝ (y - P₀) f₁ = r_star * x 0 ∧
        inner ℝ (y - P₀) f₂ = r_star * x 1 ∧
        0 ≤ inner ℝ (y - P₀) b₀ ∧
        inner ℝ (y - Q₀) b₁ ≤ 0 ∧
        (inner ℝ (y - P₀) b₀ = 0 ↔ (x 2 = 0 ∧ y = miterPoint P₀ u b₀ f₁ f₂ r_star (x 0) (x 1))) ∧
        (inner ℝ (y - Q₀) b₁ = 0 ↔ (x 2 = 1 ∧ y = miterPoint Q₀ u b₁ f₁ f₂ r_star (x 0) (x 1))) := by
      intro x hx0 hx1 hz0 hz1 y
      have hy_eq : y = miterPoint P₀ u b₀ f₁ f₂ r_star (x 0) (x 1) + G (x 0) (x 1) (x 2) • u :=
        hEvalFiber x hx0 hx1
      obtain ⟨hG0, hG1, hMit1, hGMono⟩ := hGProps (x 0) (x 1) hx0 hx1
      obtain ⟨hmf1, hmf2, _, hmb0, hmb1⟩ := hMiterProps (x 0) (x 1)
      have hy_sub0 : y - P₀ =
          (miterPoint P₀ u b₀ f₁ f₂ r_star (x 0) (x 1) - P₀) + G (x 0) (x 1) (x 2) • u := by
        rw [hy_eq]; abel
      have hy_sub1 : y - Q₀ =
          (miterPoint Q₀ u b₁ f₁ f₂ r_star (x 0) (x 1) - Q₀) -
            (G (x 0) (x 1) 1 - G (x 0) (x 1) (x 2)) • u := by
        rw [hy_eq, ← hMit1, sub_smul]; abel
      have hin_f1 : inner ℝ (y - P₀) f₁ = r_star * x 0 := by
        rw [hy_sub0, inner_add_left, real_inner_smul_left, hmf1, huf1, mul_zero, add_zero]
      have hin_f2 : inner ℝ (y - P₀) f₂ = r_star * x 1 := by
        rw [hy_sub0, inner_add_left, real_inner_smul_left, hmf2, huf2, mul_zero, add_zero]
      have hin_b0 : inner ℝ (y - P₀) b₀ = G (x 0) (x 1) (x 2) * inner ℝ u b₀ := by
        rw [hy_sub0, inner_add_left, real_inner_smul_left, hmb0, zero_add]
      have hin_b1 : inner ℝ (y - Q₀) b₁ = -(G (x 0) (x 1) 1 - G (x 0) (x 1) (x 2)) * inner ℝ u b₁ := by
        rw [hy_sub1, inner_sub_left, real_inner_smul_left, hmb1]; ring
      have hG_ge : (L / 2) * x 2 ≤ G (x 0) (x 1) (x 2) := by
        have h := hGMono 0 (x 2) le_rfl hz0 hz1
        rw [hG0, sub_zero, sub_zero] at h; exact h
      have hG_diff_ge : (L / 2) * (1 - x 2) ≤ G (x 0) (x 1) 1 - G (x 0) (x 1) (x 2) :=
        hGMono (x 2) 1 hz0 hz1 le_rfl
      have hb0_nonneg : 0 ≤ inner ℝ (y - P₀) b₀ := by
        rw [hin_b0]; exact mul_nonneg (by nlinarith) (le_of_lt hub0_pos)
      have hb1_nonpos : inner ℝ (y - Q₀) b₁ ≤ 0 := by
        rw [hin_b1]
        have hpos : 0 ≤ (G (x 0) (x 1) 1 - G (x 0) (x 1) (x 2)) * inner ℝ u b₁ :=
          mul_nonneg (by nlinarith) (le_of_lt hub1_pos)
        linarith
      refine ⟨hin_f1, hin_f2, hb0_nonneg, hb1_nonpos, ?_, ?_⟩
      · constructor
        · intro h0
          rw [hin_b0] at h0
          have hG_zero : G (x 0) (x 1) (x 2) = 0 :=
            (mul_eq_zero.mp h0).resolve_right hub0_ne
          have hx2_zero : x 2 = 0 := by nlinarith
          refine ⟨hx2_zero, ?_⟩
          rw [hy_eq, hG_zero, zero_smul, add_zero]
        · rintro ⟨hx2_zero, _⟩
          rw [hin_b0, hx2_zero, hG0, zero_mul]
      · constructor
        · intro h0
          rw [hin_b1] at h0
          have hdiff_zero : -(G (x 0) (x 1) 1 - G (x 0) (x 1) (x 2)) = 0 :=
            (mul_eq_zero.mp h0).resolve_right hub1_ne
          have hx2_one : x 2 = 1 := by nlinarith
          refine ⟨hx2_one, ?_⟩
          rw [hy_eq, hx2_one, hMit1]
        · rintro ⟨hx2_one, _⟩
          rw [hin_b1, hx2_one, sub_self, neg_zero, zero_mul]

    refine ⟨hDetAll, hDistBox, hFibCell, ?_, ?_⟩
    · intro x₁ x₂ hx10 hx11 hz10 hz11 hx20 hx21 hz20 hz21 hEqEval
      obtain ⟨hf1_1, hf2_1, _, _, _, _⟩ := hFibCell x₁ hx10 hx11 hz10 hz11
      obtain ⟨hf1_2, hf2_2, _, _, _, _⟩ := hFibCell x₂ hx20 hx21 hz20 hz21
      dsimp only at hf1_1 hf2_1 hf1_2 hf2_2
      rw [hEqEval] at hf1_1 hf2_1
      have hw0 : x₁ 0 = x₂ 0 := mul_left_cancel₀ hr_ne (hf1_1.symm.trans hf1_2)
      have hw1 : x₁ 1 = x₂ 1 := mul_left_cancel₀ hr_ne (hf2_1.symm.trans hf2_2)
      have hEqF1 := hEvalFiber x₁ hx10 hx11
      have hEqF2 := hEvalFiber x₂ hx20 hx21
      rw [hw0, hw1] at hEqF1
      have hVecEq : G (x₂ 0) (x₂ 1) (x₁ 2) • u = G (x₂ 0) (x₂ 1) (x₂ 2) • u := by
        have h : miterPoint P₀ u b₀ f₁ f₂ r_star (x₂ 0) (x₂ 1) + G (x₂ 0) (x₂ 1) (x₁ 2) • u =
            miterPoint P₀ u b₀ f₁ f₂ r_star (x₂ 0) (x₂ 1) + G (x₂ 0) (x₂ 1) (x₂ 2) • u :=
          hEqF1.symm.trans (hEqEval.trans hEqF2)
        exact add_left_cancel h
      have hGEq : G (x₂ 0) (x₂ 1) (x₁ 2) = G (x₂ 0) (x₂ 1) (x₂ 2) := by
        have h := congrArg (fun v : R3 => inner ℝ v u) hVecEq
        simpa only [real_inner_smul_left, huu, mul_one] using h
      obtain ⟨_, _, _, hGMono⟩ := hGProps (x₂ 0) (x₂ 1) hx20 hx21
      have hz_eq : x₁ 2 = x₂ 2 := by
        rcases le_total (x₁ 2) (x₂ 2) with h12 | h21
        · have h := hGMono (x₁ 2) (x₂ 2) hz10 h12 hz21; nlinarith
        · have h := hGMono (x₂ 2) (x₁ 2) hz20 h21 hz11; nlinarith
      exact hR3Ext x₁ x₂ hw0 hw1 hz_eq
    · intro y hy_b0 hy_b1 hy_f1 hy_f2
      let w₁ : ℝ := r_star⁻¹ * inner ℝ (y - P₀) f₁
      let w₂ : ℝ := r_star⁻¹ * inner ℝ (y - P₀) f₂
      have hw₁_abs : |w₁| ≤ 1 := by
        dsimp only [w₁]
        rw [abs_mul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr, mul_one]
        exact hy_f1
      have hw₂_abs : |w₂| ≤ 1 := by
        dsimp only [w₂]
        rw [abs_mul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr, mul_one]
        exact hy_f2
      let γ : ℝ := inner ℝ (y - P₀) u + ell0 w₁ w₂
      have hy_decomp : y = miterPoint P₀ u b₀ f₁ f₂ r_star w₁ w₂ + γ • u := by
        have hB := hBasis (y - P₀)
        have hrw1 : r_star * w₁ = inner ℝ (y - P₀) f₁ := by
          dsimp only [w₁]; field_simp [hr_ne]
        have hrw2 : r_star * w₂ = inner ℝ (y - P₀) f₂ := by
          dsimp only [w₂]; field_simp [hr_ne]
        rw [hMiter0Eq]
        dsimp only [γ]
        rw [hrw1, hrw2]
        calc y = P₀ + (y - P₀) := by abel
          _ = P₀ + (inner ℝ (y - P₀) u • u + inner ℝ (y - P₀) f₁ • f₁ + inner ℝ (y - P₀) f₂ • f₂) := by
            rw [← hB]
          _ = _ := by module
      obtain ⟨_, _, hMit1, _⟩ := hGProps w₁ w₂ hw₁_abs hw₂_abs
      obtain ⟨_, _, _, hmb0, hmb1⟩ := hMiterProps w₁ w₂
      have hγ_lo : 0 ≤ γ := by
        have h : inner ℝ (y - P₀) b₀ = γ * inner ℝ u b₀ := by
          have hsub : y - P₀ = (miterPoint P₀ u b₀ f₁ f₂ r_star w₁ w₂ - P₀) + γ • u := by
            rw [hy_decomp]; abel
          rw [hsub, inner_add_left, real_inner_smul_left, hmb0, zero_add]
        rw [h] at hy_b0
        exact nonneg_of_mul_nonneg_left hy_b0 hub0_pos
      have hγ_hi : γ ≤ G w₁ w₂ 1 := by
        have h : inner ℝ (y - Q₀) b₁ = (γ - G w₁ w₂ 1) * inner ℝ u b₁ := by
          have hsub : y - Q₀ = (miterPoint Q₀ u b₁ f₁ f₂ r_star w₁ w₂ - Q₀) + (γ - G w₁ w₂ 1) • u := by
            rw [hy_decomp, ← hMit1, sub_smul]; abel
          rw [hsub, inner_add_left, real_inner_smul_left, hmb1, zero_add]
        rw [h] at hy_b1
        have hle0 : γ - G w₁ w₂ 1 ≤ 0 := by
          by_contra hgt
          have hpos : 0 < (γ - G w₁ w₂ 1) * inner ℝ u b₁ :=
            mul_pos (not_le.mp hgt) hub1_pos
          linarith
        linarith
      obtain ⟨j, ha, hb⟩ := hExistsQuad w₁ w₂
      obtain ⟨hR, _, _, _, _⟩ := hActiveQuad j w₁ w₂ ha hb
      let j₁ := nextCornerIdx j
      set μ₁ := nu1 j w₁ w₂
      set μ₂ := nu2 j w₁ w₂
      let R := μ₁ + μ₂
      have hR_le : R ≤ 1 := by
        dsimp only [R]; rw [← hR, hCrossRDef]; exact max_le hw₁_abs hw₂_abs
      have hdL_j1_ge : L / 2 ≤ dL j₁ := (hCornerBounds j₁).2.2.2.2.1
      have hdL_j_ge : L / 2 ≤ dL j := (hCornerBounds j).2.2.2.2.1
      have hdL_j1_pos : 0 < dL j₁ := by linarith
      have hdL_j_pos : 0 < dL j := by linarith
      have hdL_j1_ne : dL j₁ ≠ 0 := ne_of_gt hdL_j1_pos
      have hdL_j_ne : dL j ≠ 0 := ne_of_gt hdL_j_pos
      let γ₁ : ℝ := dL j₁ * μ₂
      let γ₂ : ℝ := γ₁ + dL j * μ₁
      have hG1_expand : G w₁ w₂ 1 = γ₂ + L * (1 - R) := by
        rw [hGActive j w₁ w₂ 1 ha hb]
        rw [hClampHi 1 μ₂ hb (by dsimp [R] at hR_le; linarith),
            hClampHi (1 - μ₂) μ₁ ha (by dsimp [R] at hR_le; linarith),
            hClampMid (1 - R) (1 - R) (by dsimp [R] at hR_le; linarith) le_rfl]
      have hExistsT : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ G w₁ w₂ t = γ := by
        by_cases hc_1 : γ ≤ γ₁
        · let t := γ / dL j₁
          have ht0 : 0 ≤ t := div_nonneg hγ_lo (le_of_lt hdL_j1_pos)
          have ht_mu2 : t ≤ μ₂ := by
            dsimp only [t]; rw [div_le_iff₀ hdL_j1_pos]
            dsimp only [γ₁] at hc_1; linarith
          have ht1 : t ≤ 1 := by dsimp only [R] at hR_le; linarith
          refine ⟨t, ht0, ht1, ?_⟩
          rw [hGActive j w₁ w₂ t ha hb]
          rw [hClampMid t μ₂ ht0 ht_mu2,
              hClampLo (t - μ₂) μ₁ (by linarith) ha,
              hClampLo (t - R) (1 - R) (by dsimp only [R]; linarith) (by dsimp only [R]; linarith)]
          change dL j₁ * (γ / dL j₁) + dL j * 0 + L * 0 = γ
          rw [mul_zero, mul_zero, add_zero, add_zero]
          exact mul_div_cancel₀ γ hdL_j1_ne
        · have hc_1' : γ₁ < γ := not_le.mp hc_1
          by_cases hc_2 : γ ≤ γ₂
          · let t := μ₂ + (γ - γ₁) / dL j
            have hdiv_ge : 0 ≤ (γ - γ₁) / dL j := div_nonneg (by linarith) (le_of_lt hdL_j_pos)
            have hdiv_le : (γ - γ₁) / dL j ≤ μ₁ := by
              rw [div_le_iff₀ hdL_j_pos]; dsimp only [γ₂] at hc_2; linarith
            have ht0 : 0 ≤ t := by dsimp only [t]; linarith
            have ht_R : t ≤ R := by dsimp only [t, R]; linarith
            have ht1 : t ≤ 1 := le_trans ht_R hR_le
            refine ⟨t, ht0, ht1, ?_⟩
            rw [hGActive j w₁ w₂ t ha hb]
            rw [hClampHi t μ₂ hb (by dsimp only [t]; linarith),
                hClampMid (t - μ₂) μ₁ (by dsimp only [t]; linarith) (by dsimp only [t]; linarith),
                hClampLo (t - R) (1 - R) (by linarith) (by dsimp only [R] at hR_le; linarith)]
            have hsub_t : t - μ₂ = (γ - γ₁) / dL j := by dsimp only [t]; ring
            rw [hsub_t]
            change dL j₁ * μ₂ + dL j * ((γ - γ₁) / dL j) + L * 0 = γ
            rw [mul_div_cancel₀ _ hdL_j_ne]
            dsimp only [γ₁]; ring
          · have hc_2' : γ₂ < γ := not_le.mp hc_2
            let t := R + (γ - γ₂) / L
            have hdiv_ge : 0 ≤ (γ - γ₂) / L := div_nonneg (by linarith) (le_of_lt hL)
            have hdiv_le : (γ - γ₂) / L ≤ 1 - R := by
              rw [div_le_iff₀ hL]; linarith [hG1_expand, hγ_hi]
            have ht0 : 0 ≤ t := by dsimp only [t, R]; linarith
            have ht1 : t ≤ 1 := by dsimp only [t]; linarith
            refine ⟨t, ht0, ht1, ?_⟩
            rw [hGActive j w₁ w₂ t ha hb]
            rw [hClampHi t μ₂ hb (by dsimp only [t, R]; linarith),
                hClampHi (t - μ₂) μ₁ ha (by dsimp only [t, R]; linarith),
                hClampMid (t - R) (1 - R) (by dsimp only [t]; linarith) (by dsimp only [t]; linarith)]
            have hsub_t : t - R = (γ - γ₂) / L := by dsimp only [t]; ring
            change dL j₁ * μ₂ + dL j * μ₁ + L * (t - R) = γ
            rw [hsub_t, mul_div_cancel₀ _ hL_ne]
            dsimp only [γ₂, γ₁]; ring
      obtain ⟨t, ht0, ht1, hGt⟩ := hExistsT
      let x : R3 := BraidClosure.mkR3 w₁ w₂ t
      have hx0 : |x 0| ≤ 1 := hw₁_abs
      have hx1 : |x 1| ≤ 1 := hw₂_abs
      have hx2_0 : 0 ≤ x 2 := ht0
      have hx2_1 : x 2 ≤ 1 := ht1
      refine ⟨x, hx0, hx1, hx2_0, hx2_1, ?_⟩
      rw [hEvalFiber x hx0 hx1]
      change miterPoint P₀ u b₀ f₁ f₂ r_star w₁ w₂ + G w₁ w₂ t • u = y
      rw [hGt, hy_decomp]

  refine ⟨⟨?_, hStdPrism.2.1, ?_⟩, ?_⟩
  · intro T hD
    obtain ⟨hInt, hFac, hTrunc⟩ := hTetCore T hD
    refine ⟨hInt, ?_, hTrunc⟩
    intro j m S y
    obtain ⟨b0, b1, b2, b3, hComp, _, _, _⟩ := hFac j m S y
    exact ⟨b0, b1, b2, b3, hComp⟩
  · intro M k hM hk
    refine ⟨?_, ?_⟩
    · intro j₁ j₂ m₁ m₂ x hx₁ hx₂
      have h1 := (hStdPrism.2.2.1 (domCorePt M k) (domCornerPt M k (3 / 2))
        (domCoreNextPt M k) (domCornerNextPt M k (3 / 2)) j₁ m₁ x hx₁).2.2.2.2
      have h2 := (hStdPrism.2.2.1 (domCorePt M k) (domCornerPt M k (3 / 2))
        (domCoreNextPt M k) (domCornerNextPt M k (3 / 2)) j₂ m₂ x hx₂).2.2.2.2
      exact h1.trans h2.symm
    · intro j₁ j₂ m₁ m₂ w₁ w₂ x₁ x₂ hx₁ hx₂
      obtain ⟨hw₁, hw₂, _, _, hEq₁⟩ :=
        hStdPrism.2.2.1 (domCorePt M k) (domCornerPt M k (3 / 2))
          (domCoreNextPt M k) (domCornerNextPt M k (3 / 2)) j₁ m₁ x₁ hx₁
      obtain ⟨_, _, _, _, hEq₂⟩ :=
        hStdPrism.2.2.1 (domCorePt M ((k + 1) % M)) (domCornerPt M ((k + 1) % M) (3 / 2))
          (domCoreNextPt M ((k + 1) % M)) (domCornerNextPt M ((k + 1) % M) (3 / 2)) j₂ m₂ x₂ hx₂
      change |w₁| ≤ 1 at hw₁
      change |w₂| ≤ 1 at hw₂
      have hSeam₁ := (hStdPrism.2.2.2.1 (domCorePt M k) (domCornerPt M k (3 / 2))
        (domCoreNextPt M k) (domCornerNextPt M k (3 / 2)) w₁ w₂ hw₁ hw₂).2
      have hSeam₂ := (hStdPrism.2.2.2.1 (domCorePt M ((k + 1) % M))
        (domCornerPt M ((k + 1) % M) (3 / 2))
        (domCoreNextPt M ((k + 1) % M)) (domCornerNextPt M ((k + 1) % M) (3 / 2))
        w₁ w₂ hw₁ hw₂).1
      obtain ⟨hCoreEq, hCornerEq⟩ := hDomSeam M k hM hk
      have hCornerFunEq : domCornerNextPt M k (3 / 2) = domCornerPt M ((k + 1) % M) (3 / 2) :=
        funext hCornerEq
      change tetAffineMap (stdPrismTet j₁ m₁) (domTet M k j₁ m₁) x₁ =
        tetAffineMap (stdPrismTet j₂ m₂) (domTet M ((k + 1) % M) j₂ m₂) x₂
      dsimp only [domTet, x₁, x₂] at hEq₁ hEq₂ ⊢
      rw [hEq₁, hEq₂, hSeam₁, hSeam₂, hCoreEq, hCornerFunEq]
  · intro P₀ Q₀ u b₀ b₁ f₁ f₂ L β_min r_star hFrame hL hβ hr hQP hb0_lo hb0_norm hb1_lo hb1_norm hr_le
    intro Pc Qc T
    obtain ⟨hDetAll, hDistBox, hFibCell, hFibInj, hFibSurj⟩ :=
      hUntwisted P₀ Q₀ u b₀ b₁ f₁ f₂ L β_min r_star hFrame hL hβ hr hQP
        hb0_lo hb0_norm hb1_lo hb1_norm hr_le
    have hBridge : ∀ j m, ∀ y ∈ polyCellSet (tetCell (T j m)),
        let x := tetAffineMap (T j m) (stdPrismTet j m) y
        x ∈ polyCellSet (tetCell (stdPrismTet j m)) ∧
        |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 ∧
        stdPrismEval P₀ Pc Q₀ Qc x = y := by
      intro j m y hy x
      obtain ⟨_, hFac, _⟩ := hTetCore (T j m) (hDetAll j m)
      obtain ⟨_, _, _, _, _, hCellEq, hInv, _⟩ := hFac j m (T j m) y
      have hx_cell : x ∈ polyCellSet (tetCell (stdPrismTet j m)) := hCellEq.mp hy
      obtain ⟨hx0, hx1, hz0, hz1, hEvalEq⟩ := hStdPrism.2.2.1 P₀ Pc Q₀ Qc j m x hx_cell
      exact ⟨hx_cell, hx0, hx1, hz0, hz1, hEvalEq.symm.trans hInv⟩
    refine ⟨hDetAll, ?_, ?_, ?_, ?_, ?_⟩
    · intro j m y hy
      obtain ⟨_, hx0, hx1, hz0, hz1, hy_eq⟩ := hBridge j m y hy
      rw [← hy_eq]
      exact hDistBox _ hx0 hx1 hz0 hz1
    · intro j m y hy x
      obtain ⟨hx_cell, hx0, hx1, hz0, hz1, hy_eq⟩ := hBridge j m y hy
      have hfc := hFibCell x hx0 hx1 hz0 hz1
      dsimp only at hfc
      rw [hy_eq] at hfc
      exact ⟨hx_cell, hfc⟩
    · intro j m y hy_int
      have hy : y ∈ polyCellSet (tetCell (T j m)) := interior_subset hy_int
      obtain ⟨_, hx0, hx1, hz0, hz1, hy_eq⟩ := hBridge j m y hy
      let x := tetAffineMap (T j m) (stdPrismTet j m) y
      have hfc := hFibCell x hx0 hx1 hz0 hz1
      dsimp only at hfc
      rw [hy_eq] at hfc
      obtain ⟨_, _, hb0_ge, hb1_le, hb0_iff, hb1_iff⟩ := hfc
      obtain ⟨hIntB, hFac, _⟩ := hTetCore (T j m) (hDetAll j m)
      obtain ⟨tb0, tb1, tb2, tb3⟩ := hIntB y hy_int
      obtain ⟨eb0, eb1, eb2, eb3, _, _, _, _⟩ := hFac j m (T j m) y
      obtain ⟨hz_gt0, hz_lt1⟩ := hStdPrism.1 j m x (eb0 ▸ tb0) (eb1 ▸ tb1) (eb2 ▸ tb2) (eb3 ▸ tb3)
      have hne0 : inner ℝ (y - P₀) b₀ ≠ 0 := fun h0 => by
        have hx20 : x 2 = 0 := (hb0_iff.mp h0).1; linarith
      have hne1 : inner ℝ (y - Q₀) b₁ ≠ 0 := fun h0 => by
        have hx21 : x 2 = 1 := (hb1_iff.mp h0).1; linarith
      exact ⟨lt_of_le_of_ne hb0_ge hne0.symm, lt_of_le_of_ne hb1_le hne1⟩
    · intro j₁ m₁ j₂ m₂ y hy₁ hy₂
      obtain ⟨_, hx10, hx11, hz10, hz11, hy_eq1⟩ := hBridge j₁ m₁ y hy₁
      obtain ⟨_, hx20, hx21, hz20, hz21, hy_eq2⟩ := hBridge j₂ m₂ y hy₂
      exact hFibInj _ _ hx10 hx11 hz10 hz11 hx20 hx21 hz20 hz21 (hy_eq1.trans hy_eq2.symm)
    · intro y hy_b0 hy_b1 hy_f1 hy_f2
      obtain ⟨x, hx0, hx1, hz0, hz1, hEvalY⟩ := hFibSurj y hy_b0 hy_b1 hy_f1 hy_f2
      obtain ⟨j, m, hx_std⟩ := hStdPrism.2.2.2.2 x hx0 hx1 hz0 hz1
      obtain ⟨_, hFac, _⟩ := hTetCore (T j m) (hDetAll j m)
      obtain ⟨_, _, _, _, _, _, _, hZ⟩ := hFac j m (T j m) y
      have hMemT : tetAffineMap (stdPrismTet j m) (T j m) x ∈ polyCellSet (tetCell (T j m)) :=
        hZ x hx_std
      have hAffEq : tetAffineMap (stdPrismTet j m) (T j m) x = stdPrismEval P₀ Pc Q₀ Qc x :=
        (hStdPrism.2.2.1 P₀ Pc Q₀ Qc j m x hx_std).2.2.2.2
      rw [hAffEq, hEvalY] at hMemT
      exact ⟨j, m, hMemT⟩


theorem twisted_slab_12tet_homeo_and_slice_inverse : ∀ (W_k u₀ f₁ f₂ : R3) (L₀ r_star c_d s_d : ℝ),
    IsRightHandedONFrame u₀ f₁ f₂ →
    0 < L₀ → 0 < r_star →
    c_d ^ 2 + s_d ^ 2 = 1 →
    (4 / 5 : ℝ) ≤ c_d → |s_d| ≤ 3 / 5 →
    let T : Fin 4 → Fin 3 → Tet3 := fun j m =>
      twistPrismTet W_k u₀ f₁ f₂ L₀ r_star c_d s_d j m
    let g₁ : R3 := c_d • f₁ + s_d • f₂
    let g₂ : R3 := (-s_d) • f₁ + c_d • f₂
    (∀ j m, 0 < tetDet (T j m)) ∧
    (∀ j m, ∀ y ∈ polyCellSet (tetCell (T j m)),
      ∃ p ∈ segment ℝ W_k (W_k + L₀ • u₀), ‖y - p‖ ≤ 2 * r_star) ∧
    (∀ j m, ∀ y ∈ polyCellSet (tetCell (T j m)),
      let x := tetAffineMap (T j m) (stdPrismTet j m) y
      x ∈ polyCellSet (tetCell (stdPrismTet j m)) ∧
      inner ℝ (y - W_k) u₀ = L₀ * x 2 ∧
      0 ≤ inner ℝ (y - W_k) u₀ ∧
      inner ℝ (y - (W_k + L₀ • u₀)) u₀ ≤ 0 ∧
      (inner ℝ (y - W_k) u₀ = 0 ↔
        (x 2 = 0 ∧ y = W_k + (r_star * x 0) • f₁ + (r_star * x 1) • f₂)) ∧
      (inner ℝ (y - (W_k + L₀ • u₀)) u₀ = 0 ↔
        (x 2 = 1 ∧ y = (W_k + L₀ • u₀) + (r_star * x 0) • g₁ + (r_star * x 1) • g₂))) ∧
    (∀ j m, ∀ y ∈ interior (polyCellSet (tetCell (T j m))),
      0 < inner ℝ (y - W_k) u₀ ∧ inner ℝ (y - (W_k + L₀ • u₀)) u₀ < 0) ∧
    (∀ j₁ m₁ j₂ m₂, ∀ y : R3,
      y ∈ polyCellSet (tetCell (T j₁ m₁)) →
      y ∈ polyCellSet (tetCell (T j₂ m₂)) →
      tetAffineMap (T j₁ m₁) (stdPrismTet j₁ m₁) y =
      tetAffineMap (T j₂ m₂) (stdPrismTet j₂ m₂) y) ∧
    ∃ ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ,
      ContinuousOn ψ (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
      (∀ z : ℝ × ℝ, ψ (0, z) = z) ∧
      (∀ z : ℝ × ℝ, |c_d * z.1 + s_d * z.2| ≤ 1 → |-s_d * z.1 + c_d * z.2| ≤ 1 →
        ψ (1, z) = (c_d * z.1 + s_d * z.2, -s_d * z.1 + c_d * z.2)) ∧
      (∀ j m, ∀ y ∈ polyCellSet (tetCell (T j m)),
        let x := tetAffineMap (T j m) (stdPrismTet j m) y
        ψ (x 2, (r_star⁻¹ * inner ℝ (y - W_k) f₁, r_star⁻¹ * inner ℝ (y - W_k) f₂)) = (x 0, x 1)) ∧
      (∀ y : R3,
        let t := L₀⁻¹ * inner ℝ (y - W_k) u₀
        let z := (r_star⁻¹ * inner ℝ (y - W_k) f₁, r_star⁻¹ * inner ℝ (y - W_k) f₂)
        0 ≤ t → t ≤ 1 → |(ψ (t, z)).1| ≤ 1 → |(ψ (t, z)).2| ≤ 1 →
        ∃ j m, y ∈ polyCellSet (tetCell (T j m))) :=
by
  intro W_k u₀ f₁ f₂ L₀ r_star c_d s_d hFr hL₀ hr_star hcs hcd hsd T g₁ g₂
  have hL₀_ne : L₀ ≠ 0 := ne_of_gt hL₀
  have hr_ne : r_star ≠ 0 := ne_of_gt hr_star
  rcases abs_le.mp hsd with ⟨hsd_lo, hsd_hi⟩
  have hcm_pos : 0 < c_d - s_d := by linarith only [hcd, hsd_hi]
  have hcp_pos : 0 < c_d + s_d := by linarith only [hcd, hsd_lo]
  have hcm_ne : c_d - s_d ≠ 0 := ne_of_gt hcm_pos

  
  
  
  have hm_split : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by
    intro m; fin_cases m <;> simp
  have hj_split : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    intro j; fin_cases j <;> simp
  have hSC0 : stdCorner2 0 = (1, -1) := rfl
  have hSC1 : stdCorner2 1 = (1, 1) := rfl
  have hSC2 : stdCorner2 2 = (-1, 1) := rfl
  have hSC3 : stdCorner2 3 = (-1, -1) := rfl
  have hNC0 : nextCornerIdx 0 = 1 := rfl
  have hNC1 : nextCornerIdx 1 = 2 := rfl
  have hNC2 : nextCornerIdx 2 = 3 := rfl
  have hNC3 : nextCornerIdx 3 = 0 := rfl
  have hP12_0 : ∀ P₀ Pc Q₀ Qc j, prism12Tet P₀ Pc Q₀ Qc j 0 =
      (P₀, Qc (nextCornerIdx j), Pc j, Pc (nextCornerIdx j)) := fun _ _ _ _ _ => rfl
  have hP12_1 : ∀ P₀ Pc Q₀ Qc j, prism12Tet P₀ Pc Q₀ Qc j 1 =
      (P₀, Qc j, Pc j, Qc (nextCornerIdx j)) := fun _ _ _ _ _ => rfl
  have hP12_2 : ∀ P₀ Pc Q₀ Qc j, prism12Tet P₀ Pc Q₀ Qc j 2 =
      (P₀, Q₀, Qc j, Qc (nextCornerIdx j)) := fun _ _ _ _ _ => rfl

  have hInnerEq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring
  have hNormSqEq : ∀ u : R3, ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    intro u
    rw [← real_inner_self_eq_norm_sq, hInnerEq]
    ring
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hAddApp : ∀ (a b : R3) (i : Fin 3), (a + b) i = a i + b i := fun _ _ _ => rfl
  have hSubApp : ∀ (a b : R3) (i : Fin 3), (a - b) i = a i - b i := fun _ _ _ => rfl
  have hSmulApp : ∀ (r : ℝ) (a : R3) (i : Fin 3), (r • a) i = r * a i := fun _ _ _ => rfl
  have hExtR3 : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hCramer : ∀ S : Tet3,
      let e₁ := S.2.1 - S.1
      let e₂ := S.2.2.1 - S.1
      let e₃ := S.2.2.2 - S.1
      inner ℝ (tetNormal1 S) e₁ = tetDet S ∧
      inner ℝ (tetNormal2 S) e₁ = 0 ∧
      inner ℝ (tetNormal3 S) e₁ = 0 ∧
      inner ℝ (tetNormal1 S) e₂ = 0 ∧
      inner ℝ (tetNormal2 S) e₂ = tetDet S ∧
      inner ℝ (tetNormal3 S) e₂ = 0 ∧
      inner ℝ (tetNormal1 S) e₃ = 0 ∧
      inner ℝ (tetNormal2 S) e₃ = 0 ∧
      inner ℝ (tetNormal3 S) e₃ = tetDet S ∧
      (∀ u : R3,
        inner ℝ (tetNormal1 S) u • e₁ +
        inner ℝ (tetNormal2 S) u • e₂ +
        inner ℝ (tetNormal3 S) u • e₃ = tetDet S • u) := by
    intro S
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hInnerEq, tetNormal1, crossR3, tetDet, det3Vec, hMk0, hMk1, hMk2, hSubApp]; ring
    · simp only [hInnerEq, tetNormal2, crossR3, hMk0, hMk1, hMk2, hSubApp]; ring
    · simp only [hInnerEq, tetNormal3, crossR3, hMk0, hMk1, hMk2, hSubApp]; ring
    · simp only [hInnerEq, tetNormal1, crossR3, hMk0, hMk1, hMk2, hSubApp]; ring
    · simp only [hInnerEq, tetNormal2, crossR3, tetDet, det3Vec, hMk0, hMk1, hMk2, hSubApp]; ring
    · simp only [hInnerEq, tetNormal3, crossR3, hMk0, hMk1, hMk2, hSubApp]; ring
    · simp only [hInnerEq, tetNormal1, crossR3, hMk0, hMk1, hMk2, hSubApp]; ring
    · simp only [hInnerEq, tetNormal2, crossR3, hMk0, hMk1, hMk2, hSubApp]; ring
    · simp only [hInnerEq, tetNormal3, crossR3, tetDet, det3Vec, hMk0, hMk1, hMk2, hSubApp]; ring
    · intro u
      refine hExtR3 ?_ ?_ ?_ <;> {
        simp only [hInnerEq, tetNormal1, tetNormal2, tetNormal3, crossR3, tetDet, det3Vec,
          hMk0, hMk1, hMk2, hAddApp, hSubApp, hSmulApp]
        ring
      }

  have hTetBaryCell : ∀ (S : Tet3), 0 < tetDet S → ∀ y : R3,
      (y ∈ polyCellSet (tetCell S) ↔
        0 ≤ tetBary0 S y ∧ 0 ≤ tetBary1 S y ∧ 0 ≤ tetBary2 S y ∧ 0 ≤ tetBary3 S y) ∧
      y = tetBary0 S y • S.1 + tetBary1 S y • S.2.1 + tetBary2 S y • S.2.2.1 +
          tetBary3 S y • S.2.2.2 ∧
      (∀ S' : Tet3,
        tetAffineMap S S' y =
          tetBary0 S y • S'.1 + tetBary1 S y • S'.2.1 + tetBary2 S y • S'.2.2.1 +
          tetBary3 S y • S'.2.2.2) := by
    intro S hD y
    have hD_ne : tetDet S ≠ 0 := ne_of_gt hD
    obtain ⟨_, _, _, _, _, _, _, _, _, hRec⟩ := hCramer S
    refine ⟨?_, ?_, ?_⟩
    · simp only [polyCellSet, tetCell, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
      have h1 : (inner ℝ (-tetNormal1 S) y ≤ inner ℝ (-tetNormal1 S) S.1) ↔ 0 ≤ tetBary1 S y := by
        rw [inner_neg_left, inner_neg_left, tetBary1, le_div_iff₀ hD, zero_mul]
        have hsub : inner ℝ (tetNormal1 S) (y - S.1) =
            inner ℝ (tetNormal1 S) y - inner ℝ (tetNormal1 S) S.1 := inner_sub_right _ _ _
        constructor <;> intro h <;> linarith only [h, hsub]
      have h2 : (inner ℝ (-tetNormal2 S) y ≤ inner ℝ (-tetNormal2 S) S.1) ↔ 0 ≤ tetBary2 S y := by
        rw [inner_neg_left, inner_neg_left, tetBary2, le_div_iff₀ hD, zero_mul]
        have hsub : inner ℝ (tetNormal2 S) (y - S.1) =
            inner ℝ (tetNormal2 S) y - inner ℝ (tetNormal2 S) S.1 := inner_sub_right _ _ _
        constructor <;> intro h <;> linarith only [h, hsub]
      have h3 : (inner ℝ (-tetNormal3 S) y ≤ inner ℝ (-tetNormal3 S) S.1) ↔ 0 ≤ tetBary3 S y := by
        rw [inner_neg_left, inner_neg_left, tetBary3, le_div_iff₀ hD, zero_mul]
        have hsub : inner ℝ (tetNormal3 S) (y - S.1) =
            inner ℝ (tetNormal3 S) y - inner ℝ (tetNormal3 S) S.1 := inner_sub_right _ _ _
        constructor <;> intro h <;> linarith only [h, hsub]
      have h0 : (inner ℝ (tetNormal0 S) y ≤ inner ℝ (tetNormal0 S) S.1 + tetDet S) ↔
          0 ≤ tetBary0 S y := by
        have hsub : inner ℝ (tetNormal0 S) y - inner ℝ (tetNormal0 S) S.1 =
            (tetBary1 S y + tetBary2 S y + tetBary3 S y) * tetDet S := by
          rw [← inner_sub_right]
          dsimp only [tetNormal0, tetBary1, tetBary2, tetBary3]
          rw [inner_add_left, inner_add_left]
          field_simp [hD_ne]
        dsimp only [tetBary0]
        constructor
        · intro hle
          have hmul : (tetBary1 S y + tetBary2 S y + tetBary3 S y) * tetDet S ≤ 1 * tetDet S := by
            linarith only [hle, hsub]
          have hsum_le : tetBary1 S y + tetBary2 S y + tetBary3 S y ≤ 1 :=
            le_of_mul_le_mul_right hmul hD
          linarith only [hsum_le]
        · intro hge
          have hsum_le : tetBary1 S y + tetBary2 S y + tetBary3 S y ≤ 1 := by linarith only [hge]
          have hmul : (tetBary1 S y + tetBary2 S y + tetBary3 S y) * tetDet S ≤ 1 * tetDet S :=
            mul_le_mul_of_nonneg_right hsum_le (le_of_lt hD)
          linarith only [hmul, hsub]
      rw [h1, h2, h3, h0]
      tauto
    · have hVec := congr_arg (fun v : R3 => (tetDet S)⁻¹ • v) (hRec (y - S.1))
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hD_ne, one_smul] at hVec
      have hb1 : (tetDet S)⁻¹ * inner ℝ (tetNormal1 S) (y - S.1) = tetBary1 S y := by
        dsimp only [tetBary1]; ring
      have hb2 : (tetDet S)⁻¹ * inner ℝ (tetNormal2 S) (y - S.1) = tetBary2 S y := by
        dsimp only [tetBary2]; ring
      have hb3 : (tetDet S)⁻¹ * inner ℝ (tetNormal3 S) (y - S.1) = tetBary3 S y := by
        dsimp only [tetBary3]; ring
      rw [hb1, hb2, hb3] at hVec
      dsimp only [tetBary0]
      calc y = S.1 + (y - S.1) := by abel
        _ = S.1 + (tetBary1 S y • (S.2.1 - S.1) + tetBary2 S y • (S.2.2.1 - S.1) +
              tetBary3 S y • (S.2.2.2 - S.1)) := by rw [← hVec]
        _ = (1 - tetBary1 S y - tetBary2 S y - tetBary3 S y) • S.1 +
              tetBary1 S y • S.2.1 + tetBary2 S y • S.2.2.1 + tetBary3 S y • S.2.2.2 := by module
    · intro S'
      change tetLinearPart S S' y + (S'.1 - tetLinearPart S S' S.1) = _
      have hLinSub : tetLinearPart S S' y - tetLinearPart S S' S.1 =
          tetLinearPart S S' (y - S.1) := (LinearMap.map_sub (tetLinearPart S S') y S.1).symm
      calc tetLinearPart S S' y + (S'.1 - tetLinearPart S S' S.1)
          = S'.1 + (tetLinearPart S S' y - tetLinearPart S S' S.1) := by abel
        _ = S'.1 + tetLinearPart S S' (y - S.1) := by rw [hLinSub]
        _ = S'.1 + (tetBary1 S y • (S'.2.1 - S'.1) + tetBary2 S y • (S'.2.2.1 - S'.1) +
              tetBary3 S y • (S'.2.2.2 - S'.1)) := rfl
        _ = tetBary0 S y • S'.1 + tetBary1 S y • S'.2.1 + tetBary2 S y • S'.2.2.1 +
              tetBary3 S y • S'.2.2.2 := by dsimp only [tetBary0]; module

  have hBaryCombMem : ∀ (S : Tet3), 0 < tetDet S →
      ∀ (b₀ b₁ b₂ b₃ : ℝ), b₀ + b₁ + b₂ + b₃ = 1 →
      0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ →
      b₀ • S.1 + b₁ • S.2.1 + b₂ • S.2.2.1 + b₃ • S.2.2.2 ∈ polyCellSet (tetCell S) := by
    intro S hD b₀ b₁ b₂ b₃ hsum h0 h1 h2 h3
    have hD_ne : tetDet S ≠ 0 := ne_of_gt hD
    obtain ⟨c11, c21, c31, c12, c22, c32, c13, c23, c33, _⟩ := hCramer S
    set z : R3 := b₀ • S.1 + b₁ • S.2.1 + b₂ • S.2.2.1 + b₃ • S.2.2.2
    have hz_sub : z - S.1 = b₁ • (S.2.1 - S.1) + b₂ • (S.2.2.1 - S.1) + b₃ • (S.2.2.2 - S.1) := by
      have hb0_eq : b₀ = 1 - b₁ - b₂ - b₃ := by linarith only [hsum]
      dsimp only [z]
      rw [hb0_eq]
      module
    have hb1 : tetBary1 S z = b₁ := by
      dsimp only [tetBary1]
      rw [hz_sub, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, c11, c12, c13]
      field_simp [hD_ne]; ring
    have hb2 : tetBary2 S z = b₂ := by
      dsimp only [tetBary2]
      rw [hz_sub, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, c21, c22, c23]
      field_simp [hD_ne]; ring
    have hb3 : tetBary3 S z = b₃ := by
      dsimp only [tetBary3]
      rw [hz_sub, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, c31, c32, c33]
      field_simp [hD_ne]; ring
    have hb0 : tetBary0 S z = b₀ := by
      dsimp only [tetBary0]
      rw [hb1, hb2, hb3]
      linarith only [hsum]
    rw [(hTetBaryCell S hD z).1, hb0, hb1, hb2, hb3]
    exact ⟨h0, h1, h2, h3⟩

  have hTetIntPos : ∀ (S : Tet3), 0 < tetDet S →
      ∀ y ∈ interior (polyCellSet (tetCell S)),
      0 < tetBary0 S y ∧ 0 < tetBary1 S y ∧ 0 < tetBary2 S y ∧ 0 < tetBary3 S y := by
    intro S hD y hy_int
    have hD_ne : tetDet S ≠ 0 := ne_of_gt hD
    obtain ⟨c11, c21, c31, _, c22, _, _, _, c33, _⟩ := hCramer S
    have hShift : ∀ v : R3, ∃ δ : ℝ, 0 < δ ∧
        y + δ • v ∈ polyCellSet (tetCell S) ∧ y + (-δ) • v ∈ polyCellSet (tetCell S) := by
      intro v
      have hCont : Continuous (fun s : ℝ => y + s • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hNhds : (fun s : ℝ => y + s • v) ⁻¹' interior (polyCellSet (tetCell S)) ∈ nhds (0 : ℝ) := by
        refine hCont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
        rwa [zero_smul, add_zero]
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
      refine ⟨ε / 2, by linarith only [hε], ?_, ?_⟩
      · refine interior_subset (hBall ?_)
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith only [hε])]
        linarith only [hε]
      · refine interior_subset (hBall ?_)
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith only [hε])]
        linarith only [hε]
    obtain ⟨δ₁, hδ₁, h1_pos, h1_neg⟩ := hShift (S.2.1 - S.1)
    obtain ⟨δ₂, hδ₂, _, h2_neg⟩ := hShift (S.2.2.1 - S.1)
    obtain ⟨δ₃, hδ₃, _, h3_neg⟩ := hShift (S.2.2.2 - S.1)
    have hSubShift : ∀ (s : ℝ) (v : R3), y + s • v - S.1 = (y - S.1) + s • v := by
      intro s v; abel
    have hb1_pos : 0 < tetBary1 S y := by
      have hm := ((hTetBaryCell S hD _).1.mp h1_neg).2.1
      dsimp only [tetBary1] at hm ⊢
      rw [hSubShift (-δ₁), inner_add_right, inner_smul_right, c11, add_div,
        mul_div_assoc, div_self hD_ne, mul_one] at hm
      linarith only [hm, hδ₁]
    have hb2_pos : 0 < tetBary2 S y := by
      have hm := ((hTetBaryCell S hD _).1.mp h2_neg).2.2.1
      dsimp only [tetBary2] at hm ⊢
      rw [hSubShift (-δ₂), inner_add_right, inner_smul_right, c22, add_div,
        mul_div_assoc, div_self hD_ne, mul_one] at hm
      linarith only [hm, hδ₂]
    have hb3_pos : 0 < tetBary3 S y := by
      have hm := ((hTetBaryCell S hD _).1.mp h3_neg).2.2.2
      dsimp only [tetBary3] at hm ⊢
      rw [hSubShift (-δ₃), inner_add_right, inner_smul_right, c33, add_div,
        mul_div_assoc, div_self hD_ne, mul_one] at hm
      linarith only [hm, hδ₃]
    have hb0_pos : 0 < tetBary0 S y := by
      have hm := ((hTetBaryCell S hD _).1.mp h1_pos).1
      dsimp only [tetBary0, tetBary1, tetBary2, tetBary3] at hm ⊢
      simp only [hSubShift δ₁, inner_add_right, inner_smul_right, c11, c21, c31,
        mul_zero, add_zero, add_div, mul_div_assoc, div_self hD_ne, mul_one] at hm
      linarith only [hm, hδ₁]
    exact ⟨hb0_pos, hb1_pos, hb2_pos, hb3_pos⟩

  have hStdDet : ∀ (j : Fin 4) (m : Fin 3), 0 < tetDet (stdPrismTet j m) := by
    intro j m
    fin_cases j <;> fin_cases m <;>
      norm_num [stdPrismTet, prism12Tet, stdBotCorner, stdTopCorner, stdCorner2,
        nextCornerIdx, tetDet, det3Vec, BraidClosure.mkR3]

  have hStdCov : ∀ w₁ w₂ t : ℝ, |w₁| ≤ 1 → |w₂| ≤ 1 → 0 ≤ t → t ≤ 1 →
      ∃ (j : Fin 4) (m : Fin 3),
        BraidClosure.mkR3 w₁ w₂ t ∈ polyCellSet (tetCell (stdPrismTet j m)) := by
    intro w₁ w₂ t hw₁ hw₂ ht0 ht1
    rcases abs_le.mp hw₁ with ⟨hw₁_lo, hw₁_hi⟩
    rcases abs_le.mp hw₂ with ⟨hw₂_lo, hw₂_hi⟩
    let u₁ : ℝ := (w₁ - w₂) / 2
    let u₂ : ℝ := (w₁ + w₂) / 2
    have hQuad : ∃ (j : Fin 4) (μ₁ μ₂ : ℝ),
        0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₁ + μ₂ ≤ 1 ∧
        w₁ = μ₁ * (stdCorner2 j).1 + μ₂ * (stdCorner2 (nextCornerIdx j)).1 ∧
        w₂ = μ₁ * (stdCorner2 j).2 + μ₂ * (stdCorner2 (nextCornerIdx j)).2 := by
      rcases le_total 0 u₁ with hu₁ | hu₁ <;> rcases le_total 0 u₂ with hu₂ | hu₂
      · refine ⟨0, u₁, u₂, hu₁, hu₂, by dsimp only [u₁, u₂]; linarith only [hw₁_hi], ?_, ?_⟩ <;>
          { rw [hNC0, hSC0, hSC1]; dsimp only [u₁, u₂]; ring }
      · refine ⟨3, -u₂, u₁, by linarith only [hu₂], hu₁,
          by dsimp only [u₁, u₂]; linarith only [hw₂_lo], ?_, ?_⟩ <;>
          { rw [hNC3, hSC3, hSC0]; dsimp only [u₁, u₂]; ring }
      · refine ⟨1, u₂, -u₁, hu₂, by linarith only [hu₁],
          by dsimp only [u₁, u₂]; linarith only [hw₂_hi], ?_, ?_⟩ <;>
          { rw [hNC1, hSC1, hSC2]; dsimp only [u₁, u₂]; ring }
      · refine ⟨2, -u₁, -u₂, by linarith only [hu₁], by linarith only [hu₂],
          by dsimp only [u₁, u₂]; linarith only [hw₁_lo], ?_, ?_⟩ <;>
          { rw [hNC2, hSC2, hSC3]; dsimp only [u₁, u₂]; ring }
    obtain ⟨j, μ₁, μ₂, hμ₁, hμ₂, hμ12, hw₁_eq, hw₂_eq⟩ := hQuad
    rcases le_total t μ₂ with ht_μ₂ | hμ₂_t
    · refine ⟨j, 0, ?_⟩
      have hEqPt : BraidClosure.mkR3 w₁ w₂ t =
          (1 - μ₁ - μ₂) • (stdPrismTet j 0).1 + t • (stdPrismTet j 0).2.1 +
          μ₁ • (stdPrismTet j 0).2.2.1 + (μ₂ - t) • (stdPrismTet j 0).2.2.2 := by
        rw [stdPrismTet, hP12_0]
        refine hExtR3 ?_ ?_ ?_ <;> {
          dsimp only [stdBotCorner, stdTopCorner]
          simp only [hAddApp, hSmulApp, hMk0, hMk1, hMk2, hw₁_eq, hw₂_eq]
          ring
        }
      rw [hEqPt]
      exact hBaryCombMem (stdPrismTet j 0) (hStdDet j 0) _ _ _ _
        (by ring) (by linarith only [hμ12]) ht0 hμ₁ (by linarith only [ht_μ₂])
    · rcases le_total t (μ₁ + μ₂) with ht_sum | hsum_t
      · refine ⟨j, 1, ?_⟩
        have hEqPt : BraidClosure.mkR3 w₁ w₂ t =
            (1 - μ₁ - μ₂) • (stdPrismTet j 1).1 + (t - μ₂) • (stdPrismTet j 1).2.1 +
            (μ₁ + μ₂ - t) • (stdPrismTet j 1).2.2.1 + μ₂ • (stdPrismTet j 1).2.2.2 := by
          rw [stdPrismTet, hP12_1]
          refine hExtR3 ?_ ?_ ?_ <;> {
            dsimp only [stdBotCorner, stdTopCorner]
            simp only [hAddApp, hSmulApp, hMk0, hMk1, hMk2, hw₁_eq, hw₂_eq]
            ring
          }
        rw [hEqPt]
        exact hBaryCombMem (stdPrismTet j 1) (hStdDet j 1) _ _ _ _
          (by ring) (by linarith only [hμ12]) (by linarith only [hμ₂_t])
          (by linarith only [ht_sum]) hμ₂
      · refine ⟨j, 2, ?_⟩
        have hEqPt : BraidClosure.mkR3 w₁ w₂ t =
            (1 - t) • (stdPrismTet j 2).1 + (t - μ₁ - μ₂) • (stdPrismTet j 2).2.1 +
            μ₁ • (stdPrismTet j 2).2.2.1 + μ₂ • (stdPrismTet j 2).2.2.2 := by
          rw [stdPrismTet, hP12_2]
          refine hExtR3 ?_ ?_ ?_ <;> {
            dsimp only [stdBotCorner, stdTopCorner]
            simp only [hAddApp, hSmulApp, hMk0, hMk1, hMk2, hw₁_eq, hw₂_eq]
            ring
          }
        rw [hEqPt]
        exact hBaryCombMem (stdPrismTet j 2) (hStdDet j 2) _ _ _ _
          (by ring) (by linarith only [ht1]) (by linarith only [hsum_t]) hμ₁ hμ₂

  
  
  
  let twistConeMu : (ℝ × ℝ) → Fin 4 → ℝ := fun w r =>
    max 0 (((stdCorner2 r).1 * w.1 + (stdCorner2 r).2 * w.2) / 2)
  let twistConeNu : ℝ → (ℝ × ℝ) → Fin 4 → ℝ := fun t w r =>
    max 0 (min (twistConeMu w r) (t - twistConeMu w (nextCornerIdx r)))
  let twistRotCorner : Fin 4 → ℝ × ℝ := fun r =>
    (c_d * (stdCorner2 r).1 - s_d * (stdCorner2 r).2,
     s_d * (stdCorner2 r).1 + c_d * (stdCorner2 r).2)
  let twistSliceFwd : ℝ → (ℝ × ℝ) → ℝ × ℝ := fun t w =>
    (w.1 + ∑ r : Fin 4, twistConeNu t w r * ((twistRotCorner r).1 - (stdCorner2 r).1),
     w.2 + ∑ r : Fin 4, twistConeNu t w r * ((twistRotCorner r).2 - (stdCorner2 r).2))

  have hNext4 : ∀ j : Fin 4,
      nextCornerIdx (nextCornerIdx (nextCornerIdx (nextCornerIdx j))) = j := by
    intro j
    rcases hj_split j with rfl | rfl | rfl | rfl <;>
      simp only [hNC0, hNC1, hNC2, hNC3]
  have hSumQuad : ∀ (j : Fin 4) (g : Fin 4 → ℝ),
      ∑ r : Fin 4, g r =
        g j + g (nextCornerIdx j) +
        g (nextCornerIdx (nextCornerIdx j)) +
        g (nextCornerIdx (nextCornerIdx (nextCornerIdx j))) := by
    intro j g
    rw [Fin.sum_univ_four]
    rcases hj_split j with rfl | rfl | rfl | rfl
    · simp only [hNC0, hNC1, hNC2]
    · simp only [hNC1, hNC2, hNC3]; ring
    · simp only [hNC2, hNC3, hNC0]; ring
    · simp only [hNC3, hNC0, hNC1]; ring

  have hFwdOnQuad : ∀ (j : Fin 4) (t μ₁ μ₂ : ℝ), 0 ≤ μ₁ → 0 ≤ μ₂ →
      let j1 := nextCornerIdx j
      let w : ℝ × ℝ :=
        (μ₁ * (stdCorner2 j).1 + μ₂ * (stdCorner2 j1).1,
         μ₁ * (stdCorner2 j).2 + μ₂ * (stdCorner2 j1).2)
      let ν₀ := max 0 (min μ₁ (t - μ₂))
      let ν₁ := max 0 (min μ₂ t)
      twistSliceFwd t w =
        (w.1 + ν₀ * ((twistRotCorner j).1 - (stdCorner2 j).1) +
               ν₁ * ((twistRotCorner j1).1 - (stdCorner2 j1).1),
         w.2 + ν₀ * ((twistRotCorner j).2 - (stdCorner2 j).2) +
               ν₁ * ((twistRotCorner j1).2 - (stdCorner2 j1).2)) := by
    intro j t μ₁ μ₂ hμ₁ hμ₂ j1 w ν₀ ν₁
    let j2 := nextCornerIdx j1
    let j3 := nextCornerIdx j2
    have hd :
        ((stdCorner2 j).1 * w.1 + (stdCorner2 j).2 * w.2) / 2 = μ₁ ∧
        ((stdCorner2 j1).1 * w.1 + (stdCorner2 j1).2 * w.2) / 2 = μ₂ ∧
        ((stdCorner2 j2).1 * w.1 + (stdCorner2 j2).2 * w.2) / 2 = -μ₁ ∧
        ((stdCorner2 j3).1 * w.1 + (stdCorner2 j3).2 * w.2) / 2 = -μ₂ := by
      dsimp only [w, j1, j2, j3]
      rcases hj_split j with rfl | rfl | rfl | rfl <;> {
        simp only [hNC0, hNC1, hNC2, hNC3, hSC0, hSC1, hSC2, hSC3]
        refine ⟨by ring, by ring, by ring, by ring⟩
      }
    obtain ⟨hd0, hd1, hd2, hd3⟩ := hd
    have hm0 : twistConeMu w j = μ₁ := by dsimp only [twistConeMu]; rw [hd0]; exact max_eq_right hμ₁
    have hm1 : twistConeMu w j1 = μ₂ := by dsimp only [twistConeMu]; rw [hd1]; exact max_eq_right hμ₂
    have hm2 : twistConeMu w j2 = 0 := by
      dsimp only [twistConeMu]; rw [hd2]; exact max_eq_left (by linarith only [hμ₁])
    have hm3 : twistConeMu w j3 = 0 := by
      dsimp only [twistConeMu]; rw [hd3]; exact max_eq_left (by linarith only [hμ₂])
    have hn0 : twistConeNu t w j = ν₀ := by
      dsimp only [twistConeNu, ν₀, j1]; rw [hm0, hm1]
    have hn1 : twistConeNu t w j1 = ν₁ := by
      change max 0 (min (twistConeMu w j1) (t - twistConeMu w j2)) = ν₁
      rw [hm1, hm2, sub_zero]
    have hn2 : twistConeNu t w j2 = 0 := by
      change max 0 (min (twistConeMu w j2) (t - twistConeMu w j3)) = 0
      rw [hm2]
      exact max_eq_left (min_le_left 0 _)
    have hn3 : twistConeNu t w j3 = 0 := by
      change max 0 (min (twistConeMu w j3) (t - twistConeMu w (nextCornerIdx j3))) = 0
      rw [hm3]
      exact max_eq_left (min_le_left 0 _)
    dsimp only [twistSliceFwd]
    rw [hSumQuad j, hSumQuad j]
    change (w.1 + (twistConeNu t w j * _ + twistConeNu t w j1 * _ +
              twistConeNu t w j2 * _ + twistConeNu t w j3 * _),
            w.2 + (twistConeNu t w j * _ + twistConeNu t w j1 * _ +
              twistConeNu t w j2 * _ + twistConeNu t w j3 * _)) = _
    rw [hn0, hn1, hn2, hn3]
    ext <;> dsimp <;> ring

  
  
  
  rcases hFr with ⟨hu_norm, hf1_norm, hf2_norm, hu1, hu2, h12, hdet_fr⟩
  have huu : inner ℝ u₀ u₀ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm]; norm_num
  have hf11 : inner ℝ f₁ f₁ = 1 := by rw [real_inner_self_eq_norm_sq, hf1_norm]; norm_num
  have hf22 : inner ℝ f₂ f₂ = 1 := by rw [real_inner_self_eq_norm_sq, hf2_norm]; norm_num
  have h1u : inner ℝ f₁ u₀ = 0 := by rw [real_inner_comm, hu1]
  have h2u : inner ℝ f₂ u₀ = 0 := by rw [real_inner_comm, hu2]
  have h21 : inner ℝ f₂ f₁ = 0 := by rw [real_inner_comm, h12]

  have hg1_norm : ‖g₁‖ = 1 := by
    have hsq : ‖g₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [g₁]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
        hf11, hf22, h12, h21]
      linear_combination hcs
    have hnn : 0 ≤ ‖g₁‖ := norm_nonneg g₁
    nlinarith only [hsq, hnn]
  have hg2_norm : ‖g₂‖ = 1 := by
    have hsq : ‖g₂‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [g₂]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
        hf11, hf22, h12, h21]
      linear_combination hcs
    have hnn : 0 ≤ ‖g₂‖ := norm_nonneg g₂
    nlinarith only [hsq, hnn]

  have hCrossUnit : ∀ (a b c : R3),
      ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → inner ℝ b c = 0 → det3Vec a b c = 1 →
      crossR3 b c = a := by
    intro a b c ha hb hc hbc hdet
    have ha2 : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by rw [← hNormSqEq, ha]; norm_num
    have hb2 : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1 := by rw [← hNormSqEq, hb]; norm_num
    have hc2 : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 1 := by rw [← hNormSqEq, hc]; norm_num
    have hbc' : b 0 * c 0 + b 1 * c 1 + b 2 * c 2 = 0 := by rwa [← hInnerEq]
    have hSqZero :
        ((crossR3 b c) 0 - a 0) ^ 2 + ((crossR3 b c) 1 - a 1) ^ 2 + ((crossR3 b c) 2 - a 2) ^ 2 = 0 := by
      dsimp only [crossR3]
      rw [hMk0, hMk1, hMk2]
      calc (b 1 * c 2 - b 2 * c 1 - a 0) ^ 2 + (b 2 * c 0 - b 0 * c 2 - a 1) ^ 2 +
            (b 0 * c 1 - b 1 * c 0 - a 2) ^ 2
          = (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) -
            (b 0 * c 0 + b 1 * c 1 + b 2 * c 2) ^ 2 +
            (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) - 2 * det3Vec a b c := by
              dsimp only [det3Vec]; ring
        _ = 1 * 1 - 0 ^ 2 + 1 - 2 * 1 := by rw [hb2, hc2, hbc', ha2, hdet]
        _ = 0 := by ring
    have hs0 := sq_nonneg ((crossR3 b c) 0 - a 0)
    have hs1 := sq_nonneg ((crossR3 b c) 1 - a 1)
    have hs2 := sq_nonneg ((crossR3 b c) 2 - a 2)
    have hz0 : ((crossR3 b c) 0 - a 0) ^ 2 = 0 := by linarith only [hSqZero, hs0, hs1, hs2]
    have hz1 : ((crossR3 b c) 1 - a 1) ^ 2 = 0 := by linarith only [hSqZero, hs0, hs1, hs2]
    have hz2 : ((crossR3 b c) 2 - a 2) ^ 2 = 0 := by linarith only [hSqZero, hs0, hs1, hs2]
    exact hExtR3 (sub_eq_zero.mp (sq_eq_zero_iff.mp hz0))
      (sub_eq_zero.mp (sq_eq_zero_iff.mp hz1))
      (sub_eq_zero.mp (sq_eq_zero_iff.mp hz2))

  have hBasisEq : ∀ y₁ y₂ : R3,
      inner ℝ (y₁ - W_k) u₀ = inner ℝ (y₂ - W_k) u₀ →
      inner ℝ (y₁ - W_k) f₁ = inner ℝ (y₂ - W_k) f₁ →
      inner ℝ (y₁ - W_k) f₂ = inner ℝ (y₂ - W_k) f₂ →
      y₁ = y₂ := by
    intro y₁ y₂ he0 he1 he2
    have hcr0 : crossR3 f₁ f₂ = u₀ := hCrossUnit u₀ f₁ f₂ hu_norm hf1_norm hf2_norm h12 hdet_fr
    have hcr1 : crossR3 f₂ u₀ = f₁ :=
      hCrossUnit f₁ f₂ u₀ hf1_norm hf2_norm hu_norm h2u
        (by dsimp only [det3Vec] at hdet_fr ⊢; linear_combination hdet_fr)
    have hcr2 : crossR3 u₀ f₁ = f₂ :=
      hCrossUnit f₂ u₀ f₁ hf2_norm hu_norm hf1_norm hu1
        (by dsimp only [det3Vec] at hdet_fr ⊢; linear_combination hdet_fr)
    let S_fr : Tet3 := (0, u₀, f₁, f₂)
    obtain ⟨_, _, _, _, _, _, _, _, _, hRecFr⟩ := hCramer S_fr
    have hRec_y := hRecFr (y₁ - y₂)
    dsimp only [S_fr, tetNormal1, tetNormal2, tetNormal3, tetDet] at hRec_y
    simp only [sub_zero, hcr0, hcr1, hcr2, hdet_fr, one_smul] at hRec_y
    have hd0 : inner ℝ u₀ (y₁ - y₂) = 0 := by
      rw [real_inner_comm]
      have : y₁ - y₂ = (y₁ - W_k) - (y₂ - W_k) := by abel
      rw [this, inner_sub_left, he0, sub_self]
    have hd1 : inner ℝ f₁ (y₁ - y₂) = 0 := by
      rw [real_inner_comm]
      have : y₁ - y₂ = (y₁ - W_k) - (y₂ - W_k) := by abel
      rw [this, inner_sub_left, he1, sub_self]
    have hd2 : inner ℝ f₂ (y₁ - y₂) = 0 := by
      rw [real_inner_comm]
      have : y₁ - y₂ = (y₁ - W_k) - (y₂ - W_k) := by abel
      rw [this, inner_sub_left, he2, sub_self]
    rw [hd0, hd1, hd2, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hRec_y
    exact sub_eq_zero.mp hRec_y.symm

  let linF : ℝ → ℝ → ℝ → R3 := fun a b c => a • u₀ + b • f₁ + c • f₂
  have hDetLin : ∀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ,
      det3Vec (linF a₁ b₁ c₁) (linF a₂ b₂ c₂) (linF a₃ b₃ c₃) =
        a₁ * (b₂ * c₃ - b₃ * c₂) - b₁ * (a₂ * c₃ - a₃ * c₂) + c₁ * (a₂ * b₃ - a₃ * b₂) := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃
    calc det3Vec (linF a₁ b₁ c₁) (linF a₂ b₂ c₂) (linF a₃ b₃ c₃)
        = (a₁ * (b₂ * c₃ - b₃ * c₂) - b₁ * (a₂ * c₃ - a₃ * c₂) + c₁ * (a₂ * b₃ - a₃ * b₂)) *
            det3Vec u₀ f₁ f₂ := by
              dsimp only [linF, det3Vec]
              simp only [hAddApp, hSmulApp]
              ring
      _ = a₁ * (b₂ * c₃ - b₃ * c₂) - b₁ * (a₂ * c₃ - a₃ * c₂) + c₁ * (a₂ * b₃ - a₃ * b₂) := by
            rw [hdet_fr, mul_one]

  let Pc : Fin 4 → R3 := fun r =>
    W_k + (r_star * (stdCorner2 r).1) • f₁ + (r_star * (stdCorner2 r).2) • f₂
  let Q₀ : R3 := W_k + L₀ • u₀
  let Qc : Fin 4 → R3 := fun r =>
    Q₀ + (r_star * (stdCorner2 r).1) • g₁ + (r_star * (stdCorner2 r).2) • g₂

  have hPc_lin : ∀ r : Fin 4,
      Pc r - W_k = linF 0 (r_star * (stdCorner2 r).1) (r_star * (stdCorner2 r).2) := by
    intro r; dsimp only [Pc, linF]; module
  have hQ₀_lin : Q₀ - W_k = linF L₀ 0 0 := by
    dsimp only [Q₀, linF]; module
  have hQc_lin : ∀ r : Fin 4,
      Qc r - W_k = linF L₀ (r_star * (twistRotCorner r).1) (r_star * (twistRotCorner r).2) := by
    intro r; dsimp only [Qc, Q₀, g₁, g₂, twistRotCorner, linF]; module

  have hDetT : ∀ (j : Fin 4) (m : Fin 3), 0 < tetDet (T j m) := by
    intro j m
    have hT_eq : T j m = prism12Tet W_k Pc Q₀ Qc j m := rfl
    rw [hT_eq]
    rcases hm_split m with rfl | rfl | rfl
    · rw [hP12_0]
      dsimp only [tetDet]
      rw [hQc_lin, hPc_lin, hPc_lin, hDetLin]
      have hval : L₀ * ((r_star * (stdCorner2 j).1) * (r_star * (stdCorner2 (nextCornerIdx j)).2) -
          (r_star * (stdCorner2 (nextCornerIdx j)).1) * (r_star * (stdCorner2 j).2)) -
          (r_star * (twistRotCorner (nextCornerIdx j)).1) *
            (0 * (r_star * (stdCorner2 (nextCornerIdx j)).2) - 0 * (r_star * (stdCorner2 j).2)) +
          (r_star * (twistRotCorner (nextCornerIdx j)).2) *
            (0 * (r_star * (stdCorner2 (nextCornerIdx j)).1) - 0 * (r_star * (stdCorner2 j).1)) =
          2 * L₀ * r_star ^ 2 := by
        dsimp only [twistRotCorner]
        rcases hj_split j with rfl | rfl | rfl | rfl <;>
          { simp only [hNC0, hNC1, hNC2, hNC3, hSC0, hSC1, hSC2, hSC3]; ring }
      rw [hval]
      positivity
    · rw [hP12_1]
      dsimp only [tetDet]
      rw [hQc_lin, hPc_lin, hQc_lin, hDetLin]
      have hval : L₀ * ((r_star * (stdCorner2 j).1) * (r_star * (twistRotCorner (nextCornerIdx j)).2) -
          (r_star * (twistRotCorner (nextCornerIdx j)).1) * (r_star * (stdCorner2 j).2)) -
          (r_star * (twistRotCorner j).1) *
            (0 * (r_star * (twistRotCorner (nextCornerIdx j)).2) - L₀ * (r_star * (stdCorner2 j).2)) +
          (r_star * (twistRotCorner j).2) *
            (0 * (r_star * (twistRotCorner (nextCornerIdx j)).1) - L₀ * (r_star * (stdCorner2 j).1)) =
          2 * (c_d - s_d) * L₀ * r_star ^ 2 := by
        dsimp only [twistRotCorner]
        rcases hj_split j with rfl | rfl | rfl | rfl <;>
          { simp only [hNC0, hNC1, hNC2, hNC3, hSC0, hSC1, hSC2, hSC3]; ring }
      rw [hval]
      positivity
    · rw [hP12_2]
      dsimp only [tetDet]
      rw [hQ₀_lin, hQc_lin, hQc_lin, hDetLin]
      have hval : L₀ * ((r_star * (twistRotCorner j).1) * (r_star * (twistRotCorner (nextCornerIdx j)).2) -
          (r_star * (twistRotCorner (nextCornerIdx j)).1) * (r_star * (twistRotCorner j).2)) -
          0 * (L₀ * (r_star * (twistRotCorner (nextCornerIdx j)).2) -
               L₀ * (r_star * (twistRotCorner j).2)) +
          0 * (L₀ * (r_star * (twistRotCorner (nextCornerIdx j)).1) -
               L₀ * (r_star * (twistRotCorner j).1)) =
          2 * (c_d ^ 2 + s_d ^ 2) * L₀ * r_star ^ 2 := by
        dsimp only [twistRotCorner]
        rcases hj_split j with rfl | rfl | rfl | rfl <;>
          { simp only [hNC0, hNC1, hNC2, hNC3, hSC0, hSC1, hSC2, hSC3]; ring }
      rw [hval, hcs]
      positivity

  have hLinInners : ∀ a b c : ℝ,
      inner ℝ (linF a b c) u₀ = a ∧
      inner ℝ (linF a b c) f₁ = b ∧
      inner ℝ (linF a b c) f₂ = c := by
    intro a b c
    dsimp only [linF]
    refine ⟨?_, ?_, ?_⟩
    · simp only [inner_add_left, real_inner_smul_left, huu, h1u, h2u]; ring
    · simp only [inner_add_left, real_inner_smul_left, hu1, hf11, h21]; ring
    · simp only [inner_add_left, real_inner_smul_left, hu2, h12, hf22]; ring

  have hCornerAbs : ∀ r : Fin 4, |(stdCorner2 r).1| = 1 ∧ |(stdCorner2 r).2| = 1 := by
    intro r
    rcases hj_split r with rfl | rfl | rfl | rfl <;>
      { simp only [hSC0, hSC1, hSC2, hSC3]; norm_num }

  have hCornerNormPc : ∀ r : Fin 4, ‖Pc r - W_k‖ ≤ 2 * r_star := by
    intro r
    have hdiff : Pc r - W_k =
        (r_star * (stdCorner2 r).1) • f₁ + (r_star * (stdCorner2 r).2) • f₂ := by
      dsimp only [Pc]; abel
    obtain ⟨hc1, hc2⟩ := hCornerAbs r
    rw [hdiff]
    calc ‖(r_star * (stdCorner2 r).1) • f₁ + (r_star * (stdCorner2 r).2) • f₂‖
        ≤ ‖(r_star * (stdCorner2 r).1) • f₁‖ + ‖(r_star * (stdCorner2 r).2) • f₂‖ := norm_add_le _ _
      _ = |r_star * (stdCorner2 r).1| * ‖f₁‖ + |r_star * (stdCorner2 r).2| * ‖f₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = 2 * r_star := by
          rw [hf1_norm, hf2_norm, abs_mul, abs_mul, abs_of_pos hr_star, hc1, hc2]; ring

  have hCornerNormQc : ∀ r : Fin 4, ‖Qc r - Q₀‖ ≤ 2 * r_star := by
    intro r
    have hdiff : Qc r - Q₀ =
        (r_star * (stdCorner2 r).1) • g₁ + (r_star * (stdCorner2 r).2) • g₂ := by
      dsimp only [Qc]; abel
    obtain ⟨hc1, hc2⟩ := hCornerAbs r
    rw [hdiff]
    calc ‖(r_star * (stdCorner2 r).1) • g₁ + (r_star * (stdCorner2 r).2) • g₂‖
        ≤ ‖(r_star * (stdCorner2 r).1) • g₁‖ + ‖(r_star * (stdCorner2 r).2) • g₂‖ := norm_add_le _ _
      _ = |r_star * (stdCorner2 r).1| * ‖g₁‖ + |r_star * (stdCorner2 r).2| * ‖g₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = 2 * r_star := by
          rw [hg1_norm, hg2_norm, abs_mul, abs_mul, abs_of_pos hr_star, hc1, hc2]; ring

  have hBaryEval : ∀ (j : Fin 4) (m : Fin 3) (b₀ b₁ b₂ b₃ : ℝ),
      b₀ + b₁ + b₂ + b₃ = 1 →
      let x := b₀ • (stdPrismTet j m).1 + b₁ • (stdPrismTet j m).2.1 +
               b₂ • (stdPrismTet j m).2.2.1 + b₃ • (stdPrismTet j m).2.2.2
      let y := b₀ • (T j m).1 + b₁ • (T j m).2.1 + b₂ • (T j m).2.2.1 + b₃ • (T j m).2.2.2
      inner ℝ (y - W_k) u₀ = L₀ * x 2 ∧
      inner ℝ (y - (W_k + L₀ • u₀)) u₀ = L₀ * (x 2 - 1) ∧
      (0 < b₀ → 0 < b₁ → 0 < b₂ → 0 < b₃ → 0 < x 2 ∧ x 2 < 1) ∧
      (0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ →
        0 ≤ x 2 ∧ x 2 ≤ 1 ∧
        (∃ p ∈ segment ℝ W_k (W_k + L₀ • u₀), ‖y - p‖ ≤ 2 * r_star) ∧
        (x 2 = 0 → y = W_k + (r_star * x 0) • f₁ + (r_star * x 1) • f₂) ∧
        (x 2 = 1 → y = (W_k + L₀ • u₀) + (r_star * x 0) • g₁ + (r_star * x 1) • g₂) ∧
        (r_star⁻¹ * inner ℝ (y - W_k) f₁, r_star⁻¹ * inner ℝ (y - W_k) f₂) =
          twistSliceFwd (x 2) (x 0, x 1)) := by
    intro j m b₀ b₁ b₂ b₃ hsum
    have hTopSub : ∀ v : R3, inner ℝ (v - (W_k + L₀ • u₀)) u₀ = inner ℝ (v - W_k) u₀ - L₀ := by
      intro v
      have : v - (W_k + L₀ • u₀) = (v - W_k) - L₀ • u₀ := by abel
      rw [this, inner_sub_left, real_inner_smul_left, huu, mul_one]
    let j1 := nextCornerIdx j
    rcases hm_split m with rfl | rfl | rfl
    · 
      intro x y
      have hStd0 : stdPrismTet j 0 =
          (BraidClosure.mkR3 0 0 0, stdTopCorner j1, stdBotCorner j, stdBotCorner j1) := rfl
      have hTgt0 : T j 0 = (W_k, Qc j1, Pc j, Pc j1) := rfl
      have hx0 : x 0 = b₂ * (stdCorner2 j).1 + (b₁ + b₃) * (stdCorner2 j1).1 := by
        dsimp only [x]; rw [hStd0]; dsimp only [stdBotCorner, stdTopCorner]
        simp only [hAddApp, hSmulApp, hMk0]; ring
      have hx1 : x 1 = b₂ * (stdCorner2 j).2 + (b₁ + b₃) * (stdCorner2 j1).2 := by
        dsimp only [x]; rw [hStd0]; dsimp only [stdBotCorner, stdTopCorner]
        simp only [hAddApp, hSmulApp, hMk1]; ring
      have hx2 : x 2 = b₁ := by
        dsimp only [x]; rw [hStd0]; dsimp only [stdBotCorner, stdTopCorner]
        simp only [hAddApp, hSmulApp, hMk2]; ring
      have hy_lin : y - W_k = linF (L₀ * b₁)
          (r_star * (b₁ * (twistRotCorner j1).1 + b₂ * (stdCorner2 j).1 + b₃ * (stdCorner2 j1).1))
          (r_star * (b₁ * (twistRotCorner j1).2 + b₂ * (stdCorner2 j).2 + b₃ * (stdCorner2 j1).2)) := by
        have hb0_eq : b₀ = 1 - b₁ - b₂ - b₃ := by linarith only [hsum]
        have hy_sub : y - W_k = b₁ • (Qc j1 - W_k) + b₂ • (Pc j - W_k) + b₃ • (Pc j1 - W_k) := by
          dsimp only [y]; rw [hTgt0, hb0_eq]; module
        rw [hy_sub, hQc_lin, hPc_lin, hPc_lin]
        dsimp only [linF]; module
      obtain ⟨hy_u0, hy_f1, hy_f2⟩ := hLinInners _ _ _
      rw [← hy_lin] at hy_u0 hy_f1 hy_f2
      refine ⟨by rw [hy_u0, hx2], by rw [hTopSub, hy_u0, hx2]; ring, ?_, ?_⟩
      · intro h0 h1 h2 h3
        rw [hx2]; exact ⟨h1, by linarith only [hsum, h0, h2, h3]⟩
      · intro h0 h1 h2 h3
        refine ⟨by rw [hx2]; exact h1, by rw [hx2]; linarith only [hsum, h0, h2, h3],
          ?_, ?_, ?_, ?_⟩
        · let p : R3 := (1 - b₁) • W_k + b₁ • (W_k + L₀ • u₀)
          have hp_seg : p ∈ segment ℝ W_k (W_k + L₀ • u₀) :=
            ⟨1 - b₁, b₁, by linarith only [hsum, h0, h2, h3], h1, by ring, rfl⟩
          have hyp_eq : y - p = b₁ • (Qc j1 - Q₀) + b₂ • (Pc j - W_k) + b₃ • (Pc j1 - W_k) := by
            have hb0_eq : b₀ = 1 - b₁ - b₂ - b₃ := by linarith only [hsum]
            dsimp only [y, p, Q₀]; rw [hTgt0, hb0_eq]; module
          refine ⟨p, hp_seg, ?_⟩
          rw [hyp_eq]
          calc ‖b₁ • (Qc j1 - Q₀) + b₂ • (Pc j - W_k) + b₃ • (Pc j1 - W_k)‖
              ≤ ‖b₁ • (Qc j1 - Q₀) + b₂ • (Pc j - W_k)‖ + ‖b₃ • (Pc j1 - W_k)‖ := norm_add_le _ _
            _ ≤ ‖b₁ • (Qc j1 - Q₀)‖ + ‖b₂ • (Pc j - W_k)‖ + ‖b₃ • (Pc j1 - W_k)‖ :=
                add_le_add (norm_add_le _ _) le_rfl
            _ = b₁ * ‖Qc j1 - Q₀‖ + b₂ * ‖Pc j - W_k‖ + b₃ * ‖Pc j1 - W_k‖ := by
                simp only [norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2,
                  Real.norm_of_nonneg h3]
            _ ≤ b₁ * (2 * r_star) + b₂ * (2 * r_star) + b₃ * (2 * r_star) :=
                add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hCornerNormQc j1) h1)
                  (mul_le_mul_of_nonneg_left (hCornerNormPc j) h2))
                  (mul_le_mul_of_nonneg_left (hCornerNormPc j1) h3)
            _ = (b₁ + b₂ + b₃) * (2 * r_star) := by ring
            _ ≤ 2 * r_star :=
                mul_le_of_le_one_left (by positivity) (by linarith only [hsum, h0])
        · intro hx2_0
          have hb1_0 : b₁ = 0 := by linarith only [hx2, hx2_0]
          have hb0_eq : b₀ = 1 - b₂ - b₃ := by linarith only [hsum, hb1_0]
          dsimp only [y]; rw [hTgt0, hx0, hx1, hb1_0, hb0_eq]
          dsimp only [Pc]; module
        · intro hx2_1
          have hb1_1 : b₁ = 1 := by linarith only [hx2, hx2_1]
          have hb0_0 : b₀ = 0 := by linarith only [hsum, hb1_1, h0, h2, h3]
          have hb2_0 : b₂ = 0 := by linarith only [hsum, hb1_1, h0, h2, h3]
          have hb3_0 : b₃ = 0 := by linarith only [hsum, hb1_1, h0, h2, h3]
          dsimp only [y]; rw [hTgt0, hx0, hx1, hb1_1, hb0_0, hb2_0, hb3_0]
          dsimp only [Qc, Q₀]; module
        · have hFwd := hFwdOnQuad j b₁ b₂ (b₁ + b₃) h2 (by linarith only [h1, h3])
          dsimp only at hFwd
          have hν0 : max 0 (min b₂ (b₁ - (b₁ + b₃))) = 0 := by
            rw [show b₁ - (b₁ + b₃) = -b₃ by ring, min_eq_right (by linarith only [h2, h3]),
              max_eq_left (by linarith only [h3])]
          have hν1 : max 0 (min (b₁ + b₃) b₁) = b₁ := by
            rw [min_eq_right (by linarith only [h3]), max_eq_right h1]
          rw [hν0, hν1] at hFwd
          rw [hx0, hx1, hx2, hFwd, hy_f1, hy_f2]
          ext <;> { dsimp only; field_simp [hr_ne]; ring }
    · 
      intro x y
      have hStd1 : stdPrismTet j 1 =
          (BraidClosure.mkR3 0 0 0, stdTopCorner j, stdBotCorner j, stdTopCorner j1) := rfl
      have hTgt1 : T j 1 = (W_k, Qc j, Pc j, Qc j1) := rfl
      have hx0 : x 0 = (b₁ + b₂) * (stdCorner2 j).1 + b₃ * (stdCorner2 j1).1 := by
        dsimp only [x]; rw [hStd1]; dsimp only [stdBotCorner, stdTopCorner]
        simp only [hAddApp, hSmulApp, hMk0]; ring
      have hx1 : x 1 = (b₁ + b₂) * (stdCorner2 j).2 + b₃ * (stdCorner2 j1).2 := by
        dsimp only [x]; rw [hStd1]; dsimp only [stdBotCorner, stdTopCorner]
        simp only [hAddApp, hSmulApp, hMk1]; ring
      have hx2 : x 2 = b₁ + b₃ := by
        dsimp only [x]; rw [hStd1]; dsimp only [stdBotCorner, stdTopCorner]
        simp only [hAddApp, hSmulApp, hMk2]; ring
      have hy_lin : y - W_k = linF (L₀ * (b₁ + b₃))
          (r_star * (b₁ * (twistRotCorner j).1 + b₂ * (stdCorner2 j).1 + b₃ * (twistRotCorner j1).1))
          (r_star * (b₁ * (twistRotCorner j).2 + b₂ * (stdCorner2 j).2 + b₃ * (twistRotCorner j1).2)) := by
        have hb0_eq : b₀ = 1 - b₁ - b₂ - b₃ := by linarith only [hsum]
        have hy_sub : y - W_k = b₁ • (Qc j - W_k) + b₂ • (Pc j - W_k) + b₃ • (Qc j1 - W_k) := by
          dsimp only [y]; rw [hTgt1, hb0_eq]; module
        rw [hy_sub, hQc_lin, hPc_lin, hQc_lin]
        dsimp only [linF]; module
      obtain ⟨hy_u0, hy_f1, hy_f2⟩ := hLinInners _ _ _
      rw [← hy_lin] at hy_u0 hy_f1 hy_f2
      refine ⟨by rw [hy_u0, hx2], by rw [hTopSub, hy_u0, hx2]; ring, ?_, ?_⟩
      · intro h0 h1 h2 h3
        rw [hx2]; exact ⟨by linarith only [h1, h3], by linarith only [hsum, h0, h2]⟩
      · intro h0 h1 h2 h3
        refine ⟨by rw [hx2]; linarith only [h1, h3], by rw [hx2]; linarith only [hsum, h0, h2],
          ?_, ?_, ?_, ?_⟩
        · let p : R3 := (1 - (b₁ + b₃)) • W_k + (b₁ + b₃) • (W_k + L₀ • u₀)
          have hp_seg : p ∈ segment ℝ W_k (W_k + L₀ • u₀) :=
            ⟨1 - (b₁ + b₃), b₁ + b₃, by linarith only [hsum, h0, h2],
              by linarith only [h1, h3], by ring, rfl⟩
          have hyp_eq : y - p = b₁ • (Qc j - Q₀) + b₂ • (Pc j - W_k) + b₃ • (Qc j1 - Q₀) := by
            have hb0_eq : b₀ = 1 - b₁ - b₂ - b₃ := by linarith only [hsum]
            dsimp only [y, p, Q₀]; rw [hTgt1, hb0_eq]; module
          refine ⟨p, hp_seg, ?_⟩
          rw [hyp_eq]
          calc ‖b₁ • (Qc j - Q₀) + b₂ • (Pc j - W_k) + b₃ • (Qc j1 - Q₀)‖
              ≤ ‖b₁ • (Qc j - Q₀) + b₂ • (Pc j - W_k)‖ + ‖b₃ • (Qc j1 - Q₀)‖ := norm_add_le _ _
            _ ≤ ‖b₁ • (Qc j - Q₀)‖ + ‖b₂ • (Pc j - W_k)‖ + ‖b₃ • (Qc j1 - Q₀)‖ :=
                add_le_add (norm_add_le _ _) le_rfl
            _ = b₁ * ‖Qc j - Q₀‖ + b₂ * ‖Pc j - W_k‖ + b₃ * ‖Qc j1 - Q₀‖ := by
                simp only [norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2,
                  Real.norm_of_nonneg h3]
            _ ≤ b₁ * (2 * r_star) + b₂ * (2 * r_star) + b₃ * (2 * r_star) :=
                add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hCornerNormQc j) h1)
                  (mul_le_mul_of_nonneg_left (hCornerNormPc j) h2))
                  (mul_le_mul_of_nonneg_left (hCornerNormQc j1) h3)
            _ = (b₁ + b₂ + b₃) * (2 * r_star) := by ring
            _ ≤ 2 * r_star :=
                mul_le_of_le_one_left (by positivity) (by linarith only [hsum, h0])
        · intro hx2_0
          have hb1_0 : b₁ = 0 := by linarith only [hx2, hx2_0, h1, h3]
          have hb3_0 : b₃ = 0 := by linarith only [hx2, hx2_0, h1, h3]
          have hb0_eq : b₀ = 1 - b₂ := by linarith only [hsum, hb1_0, hb3_0]
          dsimp only [y]; rw [hTgt1, hx0, hx1, hb1_0, hb3_0, hb0_eq]
          dsimp only [Pc]; module
        · intro hx2_1
          have hb0_0 : b₀ = 0 := by linarith only [hsum, hx2, hx2_1, h0, h2]
          have hb2_0 : b₂ = 0 := by linarith only [hsum, hx2, hx2_1, h0, h2]
          have hb3_eq : b₃ = 1 - b₁ := by linarith only [hx2, hx2_1]
          dsimp only [y]; rw [hTgt1, hx0, hx1, hb0_0, hb2_0, hb3_eq]
          dsimp only [Qc, Q₀]; module
        · have hFwd := hFwdOnQuad j (b₁ + b₃) (b₁ + b₂) b₃ (by linarith only [h1, h2]) h3
          dsimp only at hFwd
          have hν0 : max 0 (min (b₁ + b₂) (b₁ + b₃ - b₃)) = b₁ := by
            rw [add_sub_cancel_right, min_eq_right (by linarith only [h2]), max_eq_right h1]
          have hν1 : max 0 (min b₃ (b₁ + b₃)) = b₃ := by
            rw [min_eq_left (by linarith only [h1]), max_eq_right h3]
          rw [hν0, hν1] at hFwd
          rw [hx0, hx1, hx2, hFwd, hy_f1, hy_f2]
          ext <;> { dsimp only; field_simp [hr_ne]; ring }
    · 
      intro x y
      have hStd2 : stdPrismTet j 2 =
          (BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 0 0 1, stdTopCorner j, stdTopCorner j1) := rfl
      have hTgt2 : T j 2 = (W_k, Q₀, Qc j, Qc j1) := rfl
      have hx0 : x 0 = b₂ * (stdCorner2 j).1 + b₃ * (stdCorner2 j1).1 := by
        dsimp only [x]; rw [hStd2]; dsimp only [stdBotCorner, stdTopCorner]
        simp only [hAddApp, hSmulApp, hMk0]; ring
      have hx1 : x 1 = b₂ * (stdCorner2 j).2 + b₃ * (stdCorner2 j1).2 := by
        dsimp only [x]; rw [hStd2]; dsimp only [stdBotCorner, stdTopCorner]
        simp only [hAddApp, hSmulApp, hMk1]; ring
      have hx2 : x 2 = b₁ + b₂ + b₃ := by
        dsimp only [x]; rw [hStd2]; dsimp only [stdBotCorner, stdTopCorner]
        simp only [hAddApp, hSmulApp, hMk2]; ring
      have hy_lin : y - W_k = linF (L₀ * (b₁ + b₂ + b₃))
          (r_star * (b₂ * (twistRotCorner j).1 + b₃ * (twistRotCorner j1).1))
          (r_star * (b₂ * (twistRotCorner j).2 + b₃ * (twistRotCorner j1).2)) := by
        have hb0_eq : b₀ = 1 - b₁ - b₂ - b₃ := by linarith only [hsum]
        have hy_sub : y - W_k = b₁ • (Q₀ - W_k) + b₂ • (Qc j - W_k) + b₃ • (Qc j1 - W_k) := by
          dsimp only [y]; rw [hTgt2, hb0_eq]; module
        rw [hy_sub, hQ₀_lin, hQc_lin, hQc_lin]
        dsimp only [linF]; module
      obtain ⟨hy_u0, hy_f1, hy_f2⟩ := hLinInners _ _ _
      rw [← hy_lin] at hy_u0 hy_f1 hy_f2
      refine ⟨by rw [hy_u0, hx2], by rw [hTopSub, hy_u0, hx2]; ring, ?_, ?_⟩
      · intro h0 h1 h2 h3
        rw [hx2]; exact ⟨by linarith only [h1, h2, h3], by linarith only [hsum, h0]⟩
      · intro h0 h1 h2 h3
        refine ⟨by rw [hx2]; linarith only [h1, h2, h3], by rw [hx2]; linarith only [hsum, h0],
          ?_, ?_, ?_, ?_⟩
        · let p : R3 := (1 - (b₁ + b₂ + b₃)) • W_k + (b₁ + b₂ + b₃) • (W_k + L₀ • u₀)
          have hp_seg : p ∈ segment ℝ W_k (W_k + L₀ • u₀) :=
            ⟨1 - (b₁ + b₂ + b₃), b₁ + b₂ + b₃, by linarith only [hsum, h0],
              by linarith only [h1, h2, h3], by ring, rfl⟩
          have hyp_eq : y - p = b₂ • (Qc j - Q₀) + b₃ • (Qc j1 - Q₀) := by
            have hb0_eq : b₀ = 1 - b₁ - b₂ - b₃ := by linarith only [hsum]
            dsimp only [y, p, Q₀]; rw [hTgt2, hb0_eq]; module
          refine ⟨p, hp_seg, ?_⟩
          rw [hyp_eq]
          calc ‖b₂ • (Qc j - Q₀) + b₃ • (Qc j1 - Q₀)‖
              ≤ ‖b₂ • (Qc j - Q₀)‖ + ‖b₃ • (Qc j1 - Q₀)‖ := norm_add_le _ _
            _ = b₂ * ‖Qc j - Q₀‖ + b₃ * ‖Qc j1 - Q₀‖ := by
                simp only [norm_smul, Real.norm_of_nonneg h2, Real.norm_of_nonneg h3]
            _ ≤ b₂ * (2 * r_star) + b₃ * (2 * r_star) :=
                add_le_add (mul_le_mul_of_nonneg_left (hCornerNormQc j) h2)
                  (mul_le_mul_of_nonneg_left (hCornerNormQc j1) h3)
            _ = (b₂ + b₃) * (2 * r_star) := by ring
            _ ≤ 2 * r_star :=
                mul_le_of_le_one_left (by positivity) (by linarith only [hsum, h0, h1])
        · intro hx2_0
          have hb1_0 : b₁ = 0 := by linarith only [hx2, hx2_0, h1, h2, h3]
          have hb2_0 : b₂ = 0 := by linarith only [hx2, hx2_0, h1, h2, h3]
          have hb3_0 : b₃ = 0 := by linarith only [hx2, hx2_0, h1, h2, h3]
          have hb0_1 : b₀ = 1 := by linarith only [hsum, hb1_0, hb2_0, hb3_0]
          dsimp only [y]; rw [hTgt2, hx0, hx1, hb1_0, hb2_0, hb3_0, hb0_1]
          module
        · intro hx2_1
          have hb0_0 : b₀ = 0 := by linarith only [hsum, hx2, hx2_1]
          have hb1_eq : b₁ = 1 - b₂ - b₃ := by linarith only [hx2, hx2_1]
          dsimp only [y]; rw [hTgt2, hx0, hx1, hb0_0, hb1_eq]
          dsimp only [Qc, Q₀]; module
        · have hFwd := hFwdOnQuad j (b₁ + b₂ + b₃) b₂ b₃ h2 h3
          dsimp only at hFwd
          have hν0 : max 0 (min b₂ (b₁ + b₂ + b₃ - b₃)) = b₂ := by
            rw [add_sub_cancel_right, min_eq_left (by linarith only [h1]), max_eq_right h2]
          have hν1 : max 0 (min b₃ (b₁ + b₂ + b₃)) = b₃ := by
            rw [min_eq_left (by linarith only [h1, h2]), max_eq_right h3]
          rw [hν0, hν1] at hFwd
          rw [hx0, hx1, hx2, hFwd, hy_f1, hy_f2]
          ext <;> { dsimp only; field_simp [hr_ne]; ring }

  
  
  
  have hAbsMax : ∀ a b a' b' : ℝ, |max a b - max a' b'| ≤ max (|a - a'|) (|b - b'|) := by
    intro a b a' b'
    rw [abs_sub_le_iff]
    constructor
    · refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
      · linarith only [le_max_left a' b', le_max_left (|a - a'|) (|b - b'|), le_abs_self (a - a')]
      · linarith only [le_max_right a' b', le_max_right (|a - a'|) (|b - b'|), le_abs_self (b - b')]
    · refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
      · linarith only [le_max_left a b, le_max_left (|a - a'|) (|b - b'|), neg_le_abs (a - a')]
      · linarith only [le_max_right a b, le_max_right (|a - a'|) (|b - b'|), neg_le_abs (b - b')]

  have hAbsMin : ∀ a b a' b' : ℝ, |min a b - min a' b'| ≤ max (|a - a'|) (|b - b'|) := by
    intro a b a' b'
    rw [abs_sub_le_iff]
    constructor
    · refine sub_le_iff_le_add.mpr ?_
      have h1 : min a b - max (|a - a'|) (|b - b'|) ≤ min a' b' := by
        refine le_min ?_ ?_
        · linarith only [min_le_left a b, le_max_left (|a - a'|) (|b - b'|), le_abs_self (a - a')]
        · linarith only [min_le_right a b, le_max_right (|a - a'|) (|b - b'|), le_abs_self (b - b')]
      linarith only [h1]
    · refine sub_le_iff_le_add.mpr ?_
      have h1 : min a' b' - max (|a - a'|) (|b - b'|) ≤ min a b := by
        refine le_min ?_ ?_
        · linarith only [min_le_left a' b', le_max_left (|a - a'|) (|b - b'|), neg_le_abs (a - a')]
        · linarith only [min_le_right a' b', le_max_right (|a - a'|) (|b - b'|), neg_le_abs (b - b')]
      linarith only [h1]

  let N_fn : ℝ → ℝ → ℝ → ℝ := fun t x y => max 0 (min (max 0 x) (t - max 0 y))
  let F_fn : ℝ → ℝ → ℝ → ℝ := fun t x y => N_fn t x y - N_fn t (-x) (-y)

  have hNLip : ∀ t x y x' y' : ℝ, |N_fn t x y - N_fn t x' y'| ≤ max (|x - x'|) (|y - y'|) := by
    intro t x y x' y'
    dsimp only [N_fn]
    calc |max 0 (min (max 0 x) (t - max 0 y)) - max 0 (min (max 0 x') (t - max 0 y'))|
        ≤ max (|(0 : ℝ) - 0|) (|min (max 0 x) (t - max 0 y) - min (max 0 x') (t - max 0 y')|) :=
          hAbsMax _ _ _ _
      _ = |min (max 0 x) (t - max 0 y) - min (max 0 x') (t - max 0 y')| := by
          rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      _ ≤ max (|max 0 x - max 0 x'|) (|(t - max 0 y) - (t - max 0 y')|) := hAbsMin _ _ _ _
      _ ≤ max (|x - x'|) (|y - y'|) := by
          refine max_le ?_ ?_
          · calc |max 0 x - max 0 x'| ≤ max (|(0 : ℝ) - 0|) (|x - x'|) := hAbsMax _ _ _ _
              _ = |x - x'| := by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
              _ ≤ max (|x - x'|) (|y - y'|) := le_max_left _ _
          · have hsub_eq : |(t - max 0 y) - (t - max 0 y')| = |max 0 y - max 0 y'| := by
              rw [show (t - max 0 y) - (t - max 0 y') = -(max 0 y - max 0 y') by ring, abs_neg]
            rw [hsub_eq]
            calc |max 0 y - max 0 y'| ≤ max (|(0 : ℝ) - 0|) (|y - y'|) := hAbsMax _ _ _ _
              _ = |y - y'| := by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
              _ ≤ max (|x - x'|) (|y - y'|) := le_max_right _ _

  have hNZero : ∀ t x y : ℝ, x ≤ 0 → N_fn t x y = 0 := by
    intro t x y hx
    dsimp only [N_fn]
    rw [max_eq_left hx]
    exact max_eq_left (min_le_left 0 _)

  have hNBnds : ∀ t x y : ℝ, 0 ≤ x → 0 ≤ N_fn t x y ∧ N_fn t x y ≤ x := by
    intro t x y hx
    dsimp only [N_fn]
    refine ⟨le_max_left 0 _, max_le hx ?_⟩
    exact le_trans (min_le_left _ _) (le_of_eq (max_eq_right hx))

  have hFLip : ∀ t x y x' y' : ℝ, |F_fn t x y - F_fn t x' y'| ≤ max (|x - x'|) (|y - y'|) := by
    intro t x y x' y'
    dsimp only [F_fn]
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 x' with hx' | hx'
    · rw [hNZero t (-x) (-y) (by linarith only [hx]), hNZero t (-x') (-y') (by linarith only [hx']),
        sub_zero, sub_zero]
      exact hNLip t x y x' y'
    · rw [hNZero t (-x) (-y) (by linarith only [hx]), hNZero t x' y' hx',
        sub_zero, zero_sub, sub_neg_eq_add]
      obtain ⟨h1_lo, h1_hi⟩ := hNBnds t x y hx
      obtain ⟨h2_lo, h2_hi⟩ := hNBnds t (-x') (-y') (by linarith only [hx'])
      rw [abs_of_nonneg (by linarith only [h1_lo, h2_lo])]
      calc N_fn t x y + N_fn t (-x') (-y') ≤ x + (-x') := add_le_add h1_hi h2_hi
        _ = |x - x'| := (abs_of_nonneg (by linarith only [hx, hx'])).symm
        _ ≤ max (|x - x'|) (|y - y'|) := le_max_left _ _
    · rw [hNZero t x y hx, hNZero t (-x') (-y') (by linarith only [hx']), zero_sub, sub_zero]
      obtain ⟨h1_lo, h1_hi⟩ := hNBnds t (-x) (-y) (by linarith only [hx])
      obtain ⟨h2_lo, h2_hi⟩ := hNBnds t x' y' hx'
      rw [show -N_fn t (-x) (-y) - N_fn t x' y' = -(N_fn t (-x) (-y) + N_fn t x' y') by ring,
        abs_neg, abs_of_nonneg (by linarith only [h1_lo, h2_lo])]
      calc N_fn t (-x) (-y) + N_fn t x' y' ≤ -x + x' := add_le_add h1_hi h2_hi
        _ = |x - x'| := by
            rw [show -x + x' = -(x - x') by ring, abs_of_nonpos (by linarith only [hx, hx'])]
        _ ≤ max (|x - x'|) (|y - y'|) := le_max_left _ _
    · rw [hNZero t x y hx, hNZero t x' y' hx', zero_sub, zero_sub,
        show -N_fn t (-x) (-y) - -N_fn t (-x') (-y') = -(N_fn t (-x) (-y) - N_fn t (-x') (-y')) by ring,
        abs_neg]
      calc |N_fn t (-x) (-y) - N_fn t (-x') (-y')|
          ≤ max (|-x - -x'|) (|-y - -y'|) := hNLip t (-x) (-y) (-x') (-y')
        _ = max (|x - x'|) (|y - y'|) := by
            rw [show -x - -x' = -(x - x') by ring, show -y - -y' = -(y - y') by ring,
              abs_neg, abs_neg]

  have hInjFwd : ∀ (t : ℝ), Function.Injective (twistSliceFwd t) := by
    intro t w w' hEq
    let u₁ : ℝ := (w.1 - w.2) / 2
    let u₂ : ℝ := (w.1 + w.2) / 2
    let u₁' : ℝ := (w'.1 - w'.2) / 2
    let u₂' : ℝ := (w'.1 + w'.2) / 2
    let A : ℝ := F_fn t u₁ u₂
    let B : ℝ := F_fn t u₂ (-u₁)
    let A' : ℝ := F_fn t u₁' u₂'
    let B' : ℝ := F_fn t u₂' (-u₁')
    let d0x : ℝ := c_d + s_d - 1
    let d0y : ℝ := s_d - c_d + 1
    let d1x : ℝ := c_d - s_d - 1
    let d1y : ℝ := s_d + c_d - 1
    have hExpand : ∀ q : ℝ × ℝ,
        twistSliceFwd t q =
          (q.1 + F_fn t ((q.1 - q.2) / 2) ((q.1 + q.2) / 2) * d0x +
                 F_fn t ((q.1 + q.2) / 2) (-((q.1 - q.2) / 2)) * d1x,
           q.2 + F_fn t ((q.1 - q.2) / 2) ((q.1 + q.2) / 2) * d0y +
                 F_fn t ((q.1 + q.2) / 2) (-((q.1 - q.2) / 2)) * d1y) := by
      intro q
      dsimp only [twistSliceFwd, F_fn, N_fn, twistConeNu, twistConeMu, twistRotCorner,
        d0x, d0y, d1x, d1y]
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [hNC0, hNC1, hNC2, hNC3, hSC0, hSC1, hSC2, hSC3]
      have hs0 : ((1 : ℝ) * q.1 + -1 * q.2) / 2 = (q.1 - q.2) / 2 := by ring
      have hs1 : ((1 : ℝ) * q.1 + 1 * q.2) / 2 = (q.1 + q.2) / 2 := by ring
      have hs2 : ((-1 : ℝ) * q.1 + 1 * q.2) / 2 = -((q.1 - q.2) / 2) := by ring
      have hs3 : ((-1 : ℝ) * q.1 + -1 * q.2) / 2 = -((q.1 + q.2) / 2) := by ring
      have hs2' : - -((q.1 - q.2) / 2) = (q.1 - q.2) / 2 := by ring
      rw [hs0, hs1, hs2, hs3, hs2']
      ext <;> dsimp <;> ring
    have hEq1 : w.1 - w'.1 = -((A - A') * d0x + (B - B') * d1x) := by
      have hc := congr_arg Prod.fst ((hExpand w).symm.trans (hEq.trans (hExpand w')))
      dsimp only [A, B, A', B', u₁, u₂, u₁', u₂'] at hc ⊢
      linarith only [hc]
    have hEq2 : w.2 - w'.2 = -((A - A') * d0y + (B - B') * d1y) := by
      have hc := congr_arg Prod.snd ((hExpand w).symm.trans (hEq.trans (hExpand w')))
      dsimp only [A, B, A', B', u₁, u₂, u₁', u₂'] at hc ⊢
      linarith only [hc]
    have hPertSq : ((A - A') * d0x + (B - B') * d1x) ^ 2 +
        ((A - A') * d0y + (B - B') * d1y) ^ 2 =
        4 * (1 - c_d) * ((A - A') ^ 2 + (B - B') ^ 2) := by
      dsimp only [d0x, d0y, d1x, d1y]
      linear_combination (2 * ((A - A') ^ 2 + (B - B') ^ 2)) * hcs
    let M : ℝ := max (|u₁ - u₁'|) (|u₂ - u₂'|)
    have hAB_M : |A - A'| ≤ M ∧ |B - B'| ≤ M := by
      refine ⟨hFLip t u₁ u₂ u₁' u₂', ?_⟩
      calc |B - B'| ≤ max (|u₂ - u₂'|) (|-u₁ - -u₁'|) := hFLip t u₂ (-u₁) u₂' (-u₁')
        _ = M := by
            dsimp only [M]
            rw [show -u₁ - -u₁' = -(u₁ - u₁') by ring, abs_neg, max_comm]
    have hM_sq : 2 * M ^ 2 ≤ (w.1 - w'.1) ^ 2 + (w.2 - w'.2) ^ 2 := by
      have hu_id : 2 * ((u₁ - u₁') ^ 2 + (u₂ - u₂') ^ 2) =
          (w.1 - w'.1) ^ 2 + (w.2 - w'.2) ^ 2 := by
        dsimp only [u₁, u₂, u₁', u₂']; ring
      rcases max_choice (|u₁ - u₁'|) (|u₂ - u₂'|) with hM_eq | hM_eq
      · have hm2 : M ^ 2 = (u₁ - u₁') ^ 2 := by dsimp only [M]; rw [hM_eq, sq_abs]
        have hnn := sq_nonneg (u₂ - u₂')
        linarith only [hu_id, hm2, hnn]
      · have hm2 : M ^ 2 = (u₂ - u₂') ^ 2 := by dsimp only [M]; rw [hM_eq, sq_abs]
        have hnn := sq_nonneg (u₁ - u₁')
        linarith only [hu_id, hm2, hnn]
    have hAB_sq : (A - A') ^ 2 + (B - B') ^ 2 ≤ (w.1 - w'.1) ^ 2 + (w.2 - w'.2) ^ 2 := by
      have hA2 : (A - A') ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (A - A')]; exact pow_le_pow_left₀ (abs_nonneg _) hAB_M.1 2
      have hB2 : (B - B') ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (B - B')]; exact pow_le_pow_left₀ (abs_nonneg _) hAB_M.2 2
      linarith only [hA2, hB2, hM_sq]
    have hc_le1 : 0 ≤ 1 - c_d := by
      have hc2 : c_d ^ 2 ≤ 1 := by linarith only [hcs, sq_nonneg s_d]
      nlinarith only [hc2]
    have hContr : (w.1 - w'.1) ^ 2 + (w.2 - w'.2) ^ 2 ≤
        (4 / 5 : ℝ) * ((w.1 - w'.1) ^ 2 + (w.2 - w'.2) ^ 2) := by
      calc (w.1 - w'.1) ^ 2 + (w.2 - w'.2) ^ 2
          = ((A - A') * d0x + (B - B') * d1x) ^ 2 +
              ((A - A') * d0y + (B - B') * d1y) ^ 2 := by rw [hEq1, hEq2]; ring
        _ = 4 * (1 - c_d) * ((A - A') ^ 2 + (B - B') ^ 2) := hPertSq
        _ ≤ 4 * (1 - c_d) * ((w.1 - w'.1) ^ 2 + (w.2 - w'.2) ^ 2) :=
            mul_le_mul_of_nonneg_left hAB_sq (by linarith only [hc_le1])
        _ ≤ (4 / 5 : ℝ) * ((w.1 - w'.1) ^ 2 + (w.2 - w'.2) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [hcd]) (by positivity)
    have hsq1 := sq_nonneg (w.1 - w'.1)
    have hsq2 := sq_nonneg (w.2 - w'.2)
    have hz1 : (w.1 - w'.1) ^ 2 = 0 := by linarith only [hContr, hsq1, hsq2]
    have hz2 : (w.2 - w'.2) ^ 2 = 0 := by linarith only [hContr, hsq1, hsq2]
    ext
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz1)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz2)

  
  let N_mid : Fin 4 → ℝ × ℝ := fun j =>
    (((stdCorner2 j).1 + (stdCorner2 (nextCornerIdx j)).1) / 2,
     ((stdCorner2 j).2 + (stdCorner2 (nextCornerIdx j)).2) / 2)
  let RN_mid : Fin 4 → ℝ × ℝ := fun j =>
    (c_d * (N_mid j).1 - s_d * (N_mid j).2,
     s_d * (N_mid j).1 + c_d * (N_mid j).2)
  let p_fn : Fin 4 → ℝ × (ℝ × ℝ) → ℝ := fun j pt =>
    (pt.2.1 - pt.1 * (twistRotCorner j).1) * (stdCorner2 j).1 +
    (pt.2.2 - pt.1 * (twistRotCorner j).2) * (stdCorner2 j).2
  let q_fn : Fin 4 → ℝ × (ℝ × ℝ) → ℝ := fun j pt =>
    (pt.2.1 - pt.1 * (twistRotCorner j).1) * (stdCorner2 (nextCornerIdx j)).1 +
    (pt.2.2 - pt.1 * (twistRotCorner j).2) * (stdCorner2 (nextCornerIdx j)).2
  let h_fn : Fin 4 → ℝ × (ℝ × ℝ) → ℝ := fun j pt =>
    pt.2.1 * (RN_mid j).1 + pt.2.2 * (RN_mid j).2 - pt.1

  have hId_hpq : ∀ (j : Fin 4) (pt : ℝ × (ℝ × ℝ)),
      2 * h_fn j pt = (c_d - s_d) * p_fn j pt + (c_d + s_d) * q_fn j pt := by
    intro j pt
    dsimp only [h_fn, p_fn, q_fn, RN_mid, N_mid, twistRotCorner]
    rcases hj_split j with rfl | rfl | rfl | rfl <;> {
      simp only [hNC0, hNC1, hNC2, hNC3, hSC0, hSC1, hSC2, hSC3]
      linear_combination (2 * pt.1) * hcs
    }

  have hId_pq_next : ∀ (j : Fin 4) (pt : ℝ × (ℝ × ℝ)),
      p_fn (nextCornerIdx j) pt = q_fn j pt - 2 * (c_d - s_d) * pt.1 := by
    intro j pt
    dsimp only [p_fn, q_fn, twistRotCorner]
    rcases hj_split j with rfl | rfl | rfl | rfl <;> {
      simp only [hNC0, hNC1, hNC2, hNC3, hSC0, hSC1, hSC2, hSC3]
      ring
    }

  have hId_p_sum : ∀ pt : ℝ × (ℝ × ℝ),
      p_fn 0 pt + p_fn 1 pt + p_fn 2 pt + p_fn 3 pt = -8 * c_d * pt.1 := by
    intro pt
    dsimp only [p_fn, twistRotCorner]
    simp only [hSC0, hSC1, hSC2, hSC3]
    ring

  let D_dom : Set (ℝ × (ℝ × ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ Set.univ
  let R_Q : Set (ℝ × (ℝ × ℝ)) :=
    {pt | 0 ≤ pt.1 ∧ pt.1 ≤ 1 ∧ h_fn 0 pt ≤ 0 ∧ h_fn 1 pt ≤ 0 ∧ h_fn 2 pt ≤ 0 ∧ h_fn 3 pt ≤ 0}
  let R_W : Fin 4 → Set (ℝ × (ℝ × ℝ)) := fun j =>
    {pt | 0 ≤ pt.1 ∧ pt.1 ≤ 1 ∧ 0 ≤ p_fn (nextCornerIdx j) pt ∧ q_fn (nextCornerIdx j) pt ≤ 0}
  let R_S : Fin 4 → Set (ℝ × (ℝ × ℝ)) := fun j =>
    {pt | 0 ≤ pt.1 ∧ pt.1 ≤ 1 ∧ 0 ≤ h_fn j pt ∧ 0 ≤ q_fn j pt ∧ p_fn (nextCornerIdx j) pt ≤ 0}

  let ψ_Q : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun pt =>
    (c_d * pt.2.1 + s_d * pt.2.2, -s_d * pt.2.1 + c_d * pt.2.2)
  let ψ_W : Fin 4 → ℝ × (ℝ × ℝ) → ℝ × ℝ := fun j pt =>
    let j1 := nextCornerIdx j
    let γ₁ := -q_fn j1 pt / 2
    let γ₂ := p_fn j1 pt / 2
    (γ₁ * (stdCorner2 j).1 + (pt.1 + γ₂) * (stdCorner2 j1).1,
     γ₁ * (stdCorner2 j).2 + (pt.1 + γ₂) * (stdCorner2 j1).2)
  let ψ_S : Fin 4 → ℝ × (ℝ × ℝ) → ℝ × ℝ := fun j pt =>
    let j1 := nextCornerIdx j
    let α := q_fn j pt / (2 * (c_d - s_d))
    let β := h_fn j pt / (c_d - s_d)
    ((pt.1 - α + β) * (stdCorner2 j).1 + α * (stdCorner2 j1).1,
     (pt.1 - α + β) * (stdCorner2 j).2 + α * (stdCorner2 j1).2)

  have hCover9 : ∀ pt ∈ D_dom,
      pt ∈ R_Q ∨ pt ∈ R_W 0 ∨ pt ∈ R_W 1 ∨ pt ∈ R_W 2 ∨ pt ∈ R_W 3 ∨
      pt ∈ R_S 0 ∨ pt ∈ R_S 1 ∨ pt ∈ R_S 2 ∨ pt ∈ R_S 3 := by
    rintro pt ⟨⟨ht0, ht1⟩, _⟩
    by_contra hNone
    push Not at hNone
    rcases hNone with ⟨hnQ, hnW0, hnW1, hnW2, hnW3, hnS0, hnS1, hnS2, hnS3⟩
    have hnW : ∀ j : Fin 4, pt ∉ R_W j := by
      intro j
      rcases hj_split j with rfl | rfl | rfl | rfl
      · exact hnW0
      · exact hnW1
      · exact hnW2
      · exact hnW3
    have hnS : ∀ j : Fin 4, pt ∉ R_S j := by
      intro j
      rcases hj_split j with rfl | rfl | rfl | rfl
      · exact hnS0
      · exact hnS1
      · exact hnS2
      · exact hnS3
    have hExH : ∃ j₀ : Fin 4, 0 < h_fn j₀ pt := by
      by_contra hAllLe
      push Not at hAllLe
      exact hnQ ⟨ht0, ht1, hAllLe 0, hAllLe 1, hAllLe 2, hAllLe 3⟩
    have hStep : ∀ j : Fin 4, 0 < h_fn j pt →
        0 < p_fn (nextCornerIdx j) pt ∧ 0 < h_fn (nextCornerIdx j) pt := by
      intro j hhj
      have hqj : 0 < q_fn j pt := by
        by_contra hqj_le
        push Not at hqj_le
        have hpj_pos : 0 < p_fn j pt := by
          have hid := hId_hpq j pt
          have hq_nonpos : (c_d + s_d) * q_fn j pt ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt hcp_pos) hqj_le
          have hmp_pos : 0 < (c_d - s_d) * p_fn j pt := by linarith only [hhj, hid, hq_nonpos]
          nlinarith only [hmp_pos, hcm_pos]
        let j_prev : Fin 4 := nextCornerIdx (nextCornerIdx (nextCornerIdx j))
        have hj_prev : nextCornerIdx j_prev = j := hNext4 j
        exact hnW j_prev ⟨ht0, ht1, hj_prev.symm ▸ le_of_lt hpj_pos, hj_prev.symm ▸ hqj_le⟩
      have hp_next : 0 < p_fn (nextCornerIdx j) pt := by
        by_contra hp_le
        push Not at hp_le
        exact hnS j ⟨ht0, ht1, le_of_lt hhj, le_of_lt hqj, hp_le⟩
      have hq_next : 0 < q_fn (nextCornerIdx j) pt := by
        by_contra hq_le
        push Not at hq_le
        exact hnW j ⟨ht0, ht1, le_of_lt hp_next, hq_le⟩
      have hh_next : 0 < h_fn (nextCornerIdx j) pt := by
        have hid := hId_hpq (nextCornerIdx j) pt
        have h1 : 0 < (c_d - s_d) * p_fn (nextCornerIdx j) pt := mul_pos hcm_pos hp_next
        have h2 : 0 < (c_d + s_d) * q_fn (nextCornerIdx j) pt := mul_pos hcp_pos hq_next
        linarith only [hid, h1, h2]
      exact ⟨hp_next, hh_next⟩
    obtain ⟨j₀, hj₀⟩ := hExH
    obtain ⟨hp1, hh1⟩ := hStep j₀ hj₀
    obtain ⟨hp2, hh2⟩ := hStep (nextCornerIdx j₀) hh1
    obtain ⟨hp3, hh3⟩ := hStep (nextCornerIdx (nextCornerIdx j₀)) hh2
    obtain ⟨hp4, _⟩ := hStep (nextCornerIdx (nextCornerIdx (nextCornerIdx j₀))) hh3
    have hSumPos : 0 < p_fn 0 pt + p_fn 1 pt + p_fn 2 pt + p_fn 3 pt := by
      rcases hj_split j₀ with rfl | rfl | rfl | rfl <;> {
        simp only [hNC0, hNC1, hNC2, hNC3] at hp1 hp2 hp3 hp4
        linarith only [hp1, hp2, hp3, hp4]
      }
    have hSumNonpos : p_fn 0 pt + p_fn 1 pt + p_fn 2 pt + p_fn 3 pt ≤ 0 := by
      rw [hId_p_sum pt]
      nlinarith only [hcd, ht0]
    linarith only [hSumPos, hSumNonpos]

  have hRight_Q : ∀ pt ∈ R_Q, twistSliceFwd pt.1 (ψ_Q pt) = pt.2 := by
    rintro ⟨t, z⟩ ⟨ht0, _, hh0, hh1, hh2, hh3⟩
    dsimp only [ψ_Q]
    set w : ℝ × ℝ := (c_d * z.1 + s_d * z.2, -s_d * z.1 + c_d * z.2)
    have hw1_hi : w.1 ≤ t := by
      dsimp only [h_fn, RN_mid, N_mid] at hh0
      simp only [hNC0, hSC0, hSC1] at hh0
      dsimp only [w]
      linarith only [hh0]
    have hw1_lo : -t ≤ w.1 := by
      dsimp only [h_fn, RN_mid, N_mid] at hh2
      simp only [hNC2, hSC2, hSC3] at hh2
      dsimp only [w]
      linarith only [hh2]
    have hw2_hi : w.2 ≤ t := by
      dsimp only [h_fn, RN_mid, N_mid] at hh1
      simp only [hNC1, hSC1, hSC2] at hh1
      dsimp only [w]
      linarith only [hh1]
    have hw2_lo : -t ≤ w.2 := by
      dsimp only [h_fn, RN_mid, N_mid] at hh3
      simp only [hNC3, hSC3, hSC0] at hh3
      dsimp only [w]
      linarith only [hh3]
    have hMax0Add : ∀ u v : ℝ, u ≤ t → v ≤ t → u + v ≤ t → max 0 u + max 0 v ≤ t := by
      intro u v hu hv huv
      rcases le_total 0 u with h1 | h1 <;> rcases le_total 0 v with h2 | h2
      · rw [max_eq_right h1, max_eq_right h2]; exact huv
      · rw [max_eq_right h1, max_eq_left h2]; linarith only [hu]
      · rw [max_eq_left h1, max_eq_right h2]; linarith only [hv]
      · rw [max_eq_left h1, max_eq_left h2]; linarith only [ht0]
    have hMuSumLe : ∀ r : Fin 4, twistConeMu w r + twistConeMu w (nextCornerIdx r) ≤ t := by
      intro r
      dsimp only [twistConeMu]
      rcases hj_split r with rfl | rfl | rfl | rfl <;> {
        simp only [hNC0, hNC1, hNC2, hNC3, hSC0, hSC1, hSC2, hSC3]
        exact hMax0Add _ _ (by linarith only [hw1_lo, hw1_hi, hw2_lo, hw2_hi])
          (by linarith only [hw1_lo, hw1_hi, hw2_lo, hw2_hi])
          (by linarith only [hw1_lo, hw1_hi, hw2_lo, hw2_hi])
      }
    have hNuEqMu : ∀ r : Fin 4, twistConeNu t w r = twistConeMu w r := by
      intro r
      dsimp only [twistConeNu]
      have hle : twistConeMu w r ≤ t - twistConeMu w (nextCornerIdx r) := by
        linarith only [hMuSumLe r]
      rw [min_eq_left hle, max_eq_right (le_max_left 0 _)]
    have hMaxSub : ∀ u : ℝ, max 0 u - max 0 (-u) = u := by
      intro u
      rcases le_total 0 u with hu | hu
      · rw [max_eq_right hu, max_eq_left (by linarith only [hu])]; ring
      · rw [max_eq_left hu, max_eq_right (by linarith only [hu])]; ring
    dsimp only [twistSliceFwd]
    simp only [hNuEqMu, Fin.sum_univ_four]
    dsimp only [twistConeMu, twistRotCorner]
    simp only [hSC0, hSC1, hSC2, hSC3]
    have hs2 : ((-1 : ℝ) * w.1 + 1 * w.2) / 2 = -(((1 : ℝ) * w.1 + -1 * w.2) / 2) := by ring
    have hs3 : ((-1 : ℝ) * w.1 + -1 * w.2) / 2 = -(((1 : ℝ) * w.1 + 1 * w.2) / 2) := by ring
    rw [hs2, hs3]
    set a := ((1 : ℝ) * w.1 + -1 * w.2) / 2
    set b := ((1 : ℝ) * w.1 + 1 * w.2) / 2
    have ha_sub := hMaxSub a
    have hb_sub := hMaxSub b
    ext
    · dsimp only
      calc w.1 + (max 0 a * (c_d * 1 - s_d * -1 - 1) + max 0 b * (c_d * 1 - s_d * 1 - 1) +
            max 0 (-a) * (c_d * -1 - s_d * 1 - -1) + max 0 (-b) * (c_d * -1 - s_d * -1 - -1))
          = w.1 + (max 0 a - max 0 (-a)) * (c_d + s_d - 1) +
              (max 0 b - max 0 (-b)) * (c_d - s_d - 1) := by ring
        _ = w.1 + a * (c_d + s_d - 1) + b * (c_d - s_d - 1) := by rw [ha_sub, hb_sub]
        _ = z.1 := by
            dsimp only [a, b, w]
            linear_combination z.1 * hcs
    · dsimp only
      calc w.2 + (max 0 a * (s_d * 1 + c_d * -1 - -1) + max 0 b * (s_d * 1 + c_d * 1 - 1) +
            max 0 (-a) * (s_d * -1 + c_d * 1 - 1) + max 0 (-b) * (s_d * -1 + c_d * -1 - -1))
          = w.2 + (max 0 a - max 0 (-a)) * (s_d - c_d + 1) +
              (max 0 b - max 0 (-b)) * (s_d + c_d - 1) := by ring
        _ = w.2 + a * (s_d - c_d + 1) + b * (s_d + c_d - 1) := by rw [ha_sub, hb_sub]
        _ = z.2 := by
            dsimp only [a, b, w]
            linear_combination z.2 * hcs

  have hRight_W : ∀ (j : Fin 4), ∀ pt ∈ R_W j, twistSliceFwd pt.1 (ψ_W j pt) = pt.2 := by
    intro j ⟨t, z⟩ ⟨ht0, _, hp_ge, hq_le⟩
    let j1 := nextCornerIdx j
    let γ₁ : ℝ := -q_fn j1 (t, z) / 2
    let γ₂ : ℝ := p_fn j1 (t, z) / 2
    have hγ₁ : 0 ≤ γ₁ := by dsimp only [γ₁, j1]; linarith only [hq_le]
    have hγ₂ : 0 ≤ γ₂ := by dsimp only [γ₂, j1]; linarith only [hp_ge]
    have hFwd := hFwdOnQuad j t γ₁ (t + γ₂) hγ₁ (by linarith only [ht0, hγ₂])
    dsimp only at hFwd
    have hν0 : max 0 (min γ₁ (t - (t + γ₂))) = 0 := by
      rw [show t - (t + γ₂) = -γ₂ by ring, min_eq_right (by linarith only [hγ₁, hγ₂]),
        max_eq_left (by linarith only [hγ₂])]
    have hν1 : max 0 (min (t + γ₂) t) = t := by
      rw [min_eq_right (by linarith only [hγ₂]), max_eq_right ht0]
    rw [hν0, hν1] at hFwd
    change twistSliceFwd t
        (γ₁ * (stdCorner2 j).1 + (t + γ₂) * (stdCorner2 j1).1,
         γ₁ * (stdCorner2 j).2 + (t + γ₂) * (stdCorner2 j1).2) = z
    rw [hFwd]
    dsimp only [γ₁, γ₂, p_fn, q_fn, j1, twistRotCorner]
    rcases hj_split j with rfl | rfl | rfl | rfl <;> {
      simp only [hNC0, hNC1, hNC2, hNC3, hSC0, hSC1, hSC2, hSC3]
      ext <;> dsimp <;> ring
    }

  have hRight_S : ∀ (j : Fin 4), ∀ pt ∈ R_S j, twistSliceFwd pt.1 (ψ_S j pt) = pt.2 := by
    intro j ⟨t, z⟩ ⟨ht0, _, hh_ge, hq_ge, hp1_le⟩
    let j1 := nextCornerIdx j
    let α : ℝ := q_fn j (t, z) / (2 * (c_d - s_d))
    let β : ℝ := h_fn j (t, z) / (c_d - s_d)
    have h2cm_pos : 0 < 2 * (c_d - s_d) := by linarith only [hcm_pos]
    have h2cm_ne : 2 * (c_d - s_d) ≠ 0 := ne_of_gt h2cm_pos
    have hα_ge : 0 ≤ α := div_nonneg hq_ge (le_of_lt h2cm_pos)
    have hβ_ge : 0 ≤ β := div_nonneg hh_ge (le_of_lt hcm_pos)
    have hα_le_t : α ≤ t := by
      have hid := hId_pq_next j (t, z)
      have hq_le_t : q_fn j (t, z) ≤ t * (2 * (c_d - s_d)) := by linarith only [hid, hp1_le]
      exact (div_le_iff₀ h2cm_pos).mpr hq_le_t
    have hFwd := hFwdOnQuad j t (t - α + β) α (by linarith only [hα_le_t, hβ_ge]) hα_ge
    dsimp only at hFwd
    have hν0 : max 0 (min (t - α + β) (t - α)) = t - α := by
      rw [min_eq_right (by linarith only [hβ_ge]), max_eq_right (by linarith only [hα_le_t])]
    have hν1 : max 0 (min α t) = α := by
      rw [min_eq_left hα_le_t, max_eq_right hα_ge]
    rw [hν0, hν1] at hFwd
    change twistSliceFwd t
        ((t - α + β) * (stdCorner2 j).1 + α * (stdCorner2 j1).1,
         (t - α + β) * (stdCorner2 j).2 + α * (stdCorner2 j1).2) = z
    rw [hFwd]
    have hα_mul : 2 * (c_d - s_d) * α = q_fn j (t, z) := by
      dsimp only [α]; field_simp [hcm_ne]
    have hβ_mul : 2 * (c_d - s_d) * β = (c_d - s_d) * p_fn j (t, z) + (c_d + s_d) * q_fn j (t, z) := by
      calc 2 * (c_d - s_d) * β = 2 * h_fn j (t, z) := by dsimp only [β]; field_simp [hcm_ne]
        _ = (c_d - s_d) * p_fn j (t, z) + (c_d + s_d) * q_fn j (t, z) := hId_hpq j (t, z)
    ext
    · apply mul_left_cancel₀ h2cm_ne
      dsimp only [j1]
      calc 2 * (c_d - s_d) *
            (((t - α + β) * (stdCorner2 j).1 + α * (stdCorner2 (nextCornerIdx j)).1) +
              (t - α) * ((twistRotCorner j).1 - (stdCorner2 j).1) +
              α * ((twistRotCorner (nextCornerIdx j)).1 - (stdCorner2 (nextCornerIdx j)).1))
          = (2 * (c_d - s_d) * β) * (stdCorner2 j).1 +
            (2 * (c_d - s_d) * α) * ((twistRotCorner (nextCornerIdx j)).1 - (twistRotCorner j).1) +
            2 * (c_d - s_d) * t * (twistRotCorner j).1 := by ring
        _ = 2 * (c_d - s_d) * z.1 := by
            rw [hβ_mul, hα_mul]
            dsimp only [p_fn, q_fn, twistRotCorner]
            rcases hj_split j with rfl | rfl | rfl | rfl <;> {
              simp only [hNC0, hNC1, hNC2, hNC3, hSC0, hSC1, hSC2, hSC3]
              ring
            }
    · apply mul_left_cancel₀ h2cm_ne
      dsimp only [j1]
      calc 2 * (c_d - s_d) *
            (((t - α + β) * (stdCorner2 j).2 + α * (stdCorner2 (nextCornerIdx j)).2) +
              (t - α) * ((twistRotCorner j).2 - (stdCorner2 j).2) +
              α * ((twistRotCorner (nextCornerIdx j)).2 - (stdCorner2 (nextCornerIdx j)).2))
          = (2 * (c_d - s_d) * β) * (stdCorner2 j).2 +
            (2 * (c_d - s_d) * α) * ((twistRotCorner (nextCornerIdx j)).2 - (twistRotCorner j).2) +
            2 * (c_d - s_d) * t * (twistRotCorner j).2 := by ring
        _ = 2 * (c_d - s_d) * z.2 := by
            rw [hβ_mul, hα_mul]
            dsimp only [p_fn, q_fn, twistRotCorner]
            rcases hj_split j with rfl | rfl | rfl | rfl <;> {
              simp only [hNC0, hNC1, hNC2, hNC3, hSC0, hSC1, hSC2, hSC3]
              ring
            }

  classical
  let ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun pt =>
    if pt ∈ R_Q then ψ_Q pt
    else if pt ∈ R_W 0 then ψ_W 0 pt
    else if pt ∈ R_W 1 then ψ_W 1 pt
    else if pt ∈ R_W 2 then ψ_W 2 pt
    else if pt ∈ R_W 3 then ψ_W 3 pt
    else if pt ∈ R_S 0 then ψ_S 0 pt
    else if pt ∈ R_S 1 then ψ_S 1 pt
    else if pt ∈ R_S 2 then ψ_S 2 pt
    else ψ_S 3 pt

  have hGlobalRight : ∀ pt ∈ D_dom, twistSliceFwd pt.1 (ψ pt) = pt.2 := by
    intro pt hpt
    dsimp only [ψ]
    split_ifs with hQ hW0 hW1 hW2 hW3 hS0 hS1 hS2
    · exact hRight_Q pt hQ
    · exact hRight_W 0 pt hW0
    · exact hRight_W 1 pt hW1
    · exact hRight_W 2 pt hW2
    · exact hRight_W 3 pt hW3
    · exact hRight_S 0 pt hS0
    · exact hRight_S 1 pt hS1
    · exact hRight_S 2 pt hS2
    · rcases hCover9 pt hpt with hc | hc | hc | hc | hc | hc | hc | hc | hc
      · exact absurd hc hQ
      · exact absurd hc hW0
      · exact absurd hc hW1
      · exact absurd hc hW2
      · exact absurd hc hW3
      · exact absurd hc hS0
      · exact absurd hc hS1
      · exact absurd hc hS2
      · exact hRight_S 3 pt hc

  have hGlobalLeft : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w : ℝ × ℝ, ψ (t, twistSliceFwd t w) = w := by
    intro t ht w
    apply hInjFwd t
    exact hGlobalRight (t, twistSliceFwd t w) ⟨ht, trivial⟩

  have hCont_p : ∀ j : Fin 4, Continuous (p_fn j) := by
    intro j; dsimp only [p_fn]; fun_prop
  have hCont_q : ∀ j : Fin 4, Continuous (q_fn j) := by
    intro j; dsimp only [q_fn]; fun_prop
  have hCont_h : ∀ j : Fin 4, Continuous (h_fn j) := by
    intro j; dsimp only [h_fn]; fun_prop
  have hCont_ψQ : Continuous ψ_Q := by dsimp only [ψ_Q]; fun_prop
  have hCont_ψW : ∀ j : Fin 4, Continuous (ψ_W j) := by
    intro j; dsimp only [ψ_W]; fun_prop
  have hCont_ψS : ∀ j : Fin 4, Continuous (ψ_S j) := by
    intro j; dsimp only [ψ_S]; fun_prop

  have hClosed_Q : IsClosed R_Q := by
    have hEq : R_Q =
        {pt | 0 ≤ pt.1} ∩ {pt | pt.1 ≤ 1} ∩ {pt | h_fn 0 pt ≤ 0} ∩
        {pt | h_fn 1 pt ≤ 0} ∩ {pt | h_fn 2 pt ≤ 0} ∩ {pt | h_fn 3 pt ≤ 0} := by
      ext pt; simp only [R_Q, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [hEq]
    exact ((((((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)).inter
      (isClosed_le (hCont_h 0) continuous_const)).inter
      (isClosed_le (hCont_h 1) continuous_const)).inter
      (isClosed_le (hCont_h 2) continuous_const)).inter
      (isClosed_le (hCont_h 3) continuous_const))

  have hClosed_W : ∀ j : Fin 4, IsClosed (R_W j) := by
    intro j
    have hEq : R_W j =
        {pt | 0 ≤ pt.1} ∩ {pt | pt.1 ≤ 1} ∩
        {pt | 0 ≤ p_fn (nextCornerIdx j) pt} ∩ {pt | q_fn (nextCornerIdx j) pt ≤ 0} := by
      ext pt; simp only [R_W, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [hEq]
    exact (((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)).inter
      (isClosed_le continuous_const (hCont_p _))).inter
      (isClosed_le (hCont_q _) continuous_const)

  have hClosed_S : ∀ j : Fin 4, IsClosed (R_S j) := by
    intro j
    have hEq : R_S j =
        {pt | 0 ≤ pt.1} ∩ {pt | pt.1 ≤ 1} ∩ {pt | 0 ≤ h_fn j pt} ∩
        {pt | 0 ≤ q_fn j pt} ∩ {pt | p_fn (nextCornerIdx j) pt ≤ 0} := by
      ext pt; simp only [R_S, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [hEq]
    exact ((((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)).inter
      (isClosed_le continuous_const (hCont_h j))).inter
      (isClosed_le continuous_const (hCont_q j))).inter
      (isClosed_le (hCont_p _) continuous_const)

  have hPieceCont : ∀ {A : Set (ℝ × (ℝ × ℝ))} {f_a : ℝ × (ℝ × ℝ) → ℝ × ℝ},
      Continuous f_a → A ⊆ D_dom →
      (∀ pt ∈ A, twistSliceFwd pt.1 (f_a pt) = pt.2) →
      ContinuousOn ψ A := by
    intro A f_a hCont_a hSubD hRight_a
    refine hCont_a.continuousOn.congr ?_
    intro pt hpt
    apply hInjFwd pt.1
    rw [hGlobalRight pt (hSubD hpt), hRight_a pt hpt]

  have hContOn_Q : ContinuousOn ψ R_Q :=
    hPieceCont hCont_ψQ (fun _ h => ⟨⟨h.1, h.2.1⟩, trivial⟩) hRight_Q
  have hContOn_W : ∀ j : Fin 4, ContinuousOn ψ (R_W j) :=
    fun j => hPieceCont (hCont_ψW j) (fun _ h => ⟨⟨h.1, h.2.1⟩, trivial⟩) (hRight_W j)
  have hContOn_S : ∀ j : Fin 4, ContinuousOn ψ (R_S j) :=
    fun j => hPieceCont (hCont_ψS j) (fun _ h => ⟨⟨h.1, h.2.1⟩, trivial⟩) (hRight_S j)

  have hDomUnion : D_dom =
      ((((((((R_Q ∪ R_W 0) ∪ R_W 1) ∪ R_W 2) ∪ R_W 3) ∪ R_S 0) ∪ R_S 1) ∪ R_S 2) ∪ R_S 3) := by
    ext pt
    simp only [Set.mem_union]
    constructor
    · intro hpt
      rcases hCover9 pt hpt with h | h | h | h | h | h | h | h | h
      · left; left; left; left; left; left; left; left; exact h
      · left; left; left; left; left; left; left; right; exact h
      · left; left; left; left; left; left; right; exact h
      · left; left; left; left; left; right; exact h
      · left; left; left; left; right; exact h
      · left; left; left; right; exact h
      · left; left; right; exact h
      · left; right; exact h
      · right; exact h
    · rintro ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;>
        exact ⟨⟨h.1, h.2.1⟩, trivial⟩

  have hContΨ : ContinuousOn ψ D_dom := by
    rw [hDomUnion]
    have c1 := hContOn_Q.union_of_isClosed (hContOn_W 0) hClosed_Q (hClosed_W 0)
    have cl1 := hClosed_Q.union (hClosed_W 0)
    have c2 := c1.union_of_isClosed (hContOn_W 1) cl1 (hClosed_W 1)
    have cl2 := cl1.union (hClosed_W 1)
    have c3 := c2.union_of_isClosed (hContOn_W 2) cl2 (hClosed_W 2)
    have cl3 := cl2.union (hClosed_W 2)
    have c4 := c3.union_of_isClosed (hContOn_W 3) cl3 (hClosed_W 3)
    have cl4 := cl3.union (hClosed_W 3)
    have c5 := c4.union_of_isClosed (hContOn_S 0) cl4 (hClosed_S 0)
    have cl5 := cl4.union (hClosed_S 0)
    have c6 := c5.union_of_isClosed (hContOn_S 1) cl5 (hClosed_S 1)
    have cl6 := cl5.union (hClosed_S 1)
    have c7 := c6.union_of_isClosed (hContOn_S 2) cl6 (hClosed_S 2)
    have cl7 := cl6.union (hClosed_S 2)
    exact c7.union_of_isClosed (hContOn_S 3) cl7 (hClosed_S 3)

  have hΨ0 : ∀ z : ℝ × ℝ, ψ (0, z) = z := by
    intro z
    have hFwd0 : twistSliceFwd 0 z = z := by
      have hNu0 : ∀ r : Fin 4, twistConeNu 0 z r = 0 := by
        intro r
        dsimp only [twistConeNu]
        have hm_nn : 0 ≤ twistConeMu z (nextCornerIdx r) := le_max_left 0 _
        exact max_eq_left (le_trans (min_le_right _ _) (by linarith only [hm_nn]))
      dsimp only [twistSliceFwd]
      simp only [hNu0, zero_mul, Finset.sum_const_zero, add_zero]
    calc ψ (0, z) = ψ (0, twistSliceFwd 0 z) := by rw [hFwd0]
      _ = z := hGlobalLeft 0 ⟨le_rfl, zero_le_one⟩ z

  have hΨ1 : ∀ z : ℝ × ℝ, |c_d * z.1 + s_d * z.2| ≤ 1 → |-s_d * z.1 + c_d * z.2| ≤ 1 →
      ψ (1, z) = (c_d * z.1 + s_d * z.2, -s_d * z.1 + c_d * z.2) := by
    intro z hz1 hz2
    rcases abs_le.mp hz1 with ⟨hz1_lo, hz1_hi⟩
    rcases abs_le.mp hz2 with ⟨hz2_lo, hz2_hi⟩
    have hInQ : (1, z) ∈ R_Q := by
      refine ⟨zero_le_one, le_rfl, ?_, ?_, ?_, ?_⟩
      · dsimp only [h_fn, RN_mid, N_mid]; simp only [hNC0, hSC0, hSC1]; linarith only [hz1_hi]
      · dsimp only [h_fn, RN_mid, N_mid]; simp only [hNC1, hSC1, hSC2]; linarith only [hz2_hi]
      · dsimp only [h_fn, RN_mid, N_mid]; simp only [hNC2, hSC2, hSC3]; linarith only [hz1_lo]
      · dsimp only [h_fn, RN_mid, N_mid]; simp only [hNC3, hSC3, hSC0]; linarith only [hz2_lo]
    apply hInjFwd 1
    rw [hGlobalRight (1, z) ⟨⟨zero_le_one, le_rfl⟩, trivial⟩, ← hRight_Q (1, z) hInQ]

  
  
  
  have hTetEval : ∀ (j : Fin 4) (m : Fin 3) (y : R3),
      y ∈ polyCellSet (tetCell (T j m)) →
      let x := tetAffineMap (T j m) (stdPrismTet j m) y
      x ∈ polyCellSet (tetCell (stdPrismTet j m)) ∧
      inner ℝ (y - W_k) u₀ = L₀ * x 2 ∧
      inner ℝ (y - (W_k + L₀ • u₀)) u₀ = L₀ * (x 2 - 1) ∧
      0 ≤ x 2 ∧ x 2 ≤ 1 ∧
      (∃ p ∈ segment ℝ W_k (W_k + L₀ • u₀), ‖y - p‖ ≤ 2 * r_star) ∧
      (x 2 = 0 → y = W_k + (r_star * x 0) • f₁ + (r_star * x 1) • f₂) ∧
      (x 2 = 1 → y = (W_k + L₀ • u₀) + (r_star * x 0) • g₁ + (r_star * x 1) • g₂) ∧
      ψ (x 2, (r_star⁻¹ * inner ℝ (y - W_k) f₁, r_star⁻¹ * inner ℝ (y - W_k) f₂)) = (x 0, x 1) := by
    intro j m y hy x
    obtain ⟨hMemIff, hy_bary, hx_bary⟩ := hTetBaryCell (T j m) (hDetT j m) y
    obtain ⟨hb0, hb1, hb2, hb3⟩ := hMemIff.mp hy
    have hsum : tetBary0 (T j m) y + tetBary1 (T j m) y + tetBary2 (T j m) y + tetBary3 (T j m) y = 1 := by
      dsimp only [tetBary0]; ring
    have hx_eq := hx_bary (stdPrismTet j m)
    change x = _ at hx_eq
    have hx_mem : x ∈ polyCellSet (tetCell (stdPrismTet j m)) := by
      rw [hx_eq]
      exact hBaryCombMem (stdPrismTet j m) (hStdDet j m) _ _ _ _ hsum hb0 hb1 hb2 hb3
    obtain ⟨hu0_eq, htop_eq, _, hNonnegProps⟩ :=
      hBaryEval j m (tetBary0 (T j m) y) (tetBary1 (T j m) y) (tetBary2 (T j m) y)
        (tetBary3 (T j m) y) hsum
    dsimp only at hu0_eq htop_eq hNonnegProps
    rw [← hy_bary, ← hx_eq] at hu0_eq htop_eq hNonnegProps
    obtain ⟨hx2_lo, hx2_hi, hSeg, hBot, hTop, hFwdEq⟩ := hNonnegProps hb0 hb1 hb2 hb3
    have hPsiEq : ψ (x 2, (r_star⁻¹ * inner ℝ (y - W_k) f₁, r_star⁻¹ * inner ℝ (y - W_k) f₂)) =
        (x 0, x 1) := by
      rw [hFwdEq]
      exact hGlobalLeft (x 2) ⟨hx2_lo, hx2_hi⟩ (x 0, x 1)
    exact ⟨hx_mem, hu0_eq, htop_eq, hx2_lo, hx2_hi, hSeg, hBot, hTop, hPsiEq⟩

  refine ⟨hDetT, ?_, ?_, ?_, ?_, ψ, hContΨ, hΨ0, hΨ1, ?_, ?_⟩
  · 
    intro j m y hy
    exact (hTetEval j m y hy).2.2.2.2.2.1
  · 
    intro j m y hy x
    obtain ⟨hx_mem, hu0_eq, htop_eq, hx2_lo, hx2_hi, _, hBot, hTop, _⟩ := hTetEval j m y hy
    change x ∈ polyCellSet (tetCell (stdPrismTet j m)) at hx_mem
    refine ⟨hx_mem, hu0_eq, ?_, ?_, ?_, ?_⟩
    · rw [hu0_eq]; exact mul_nonneg (le_of_lt hL₀) hx2_lo
    · rw [htop_eq]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hL₀) (by linarith only [hx2_hi])
    · rw [hu0_eq]
      constructor
      · intro hmul0
        have hx2_0 : x 2 = 0 := (mul_eq_zero.mp hmul0).resolve_left hL₀_ne
        exact ⟨hx2_0, hBot hx2_0⟩
      · rintro ⟨hx2_0, _⟩
        rw [hx2_0, mul_zero]
    · rw [htop_eq]
      constructor
      · intro hmul0
        have hx2_1 : x 2 = 1 := by
          have hs := (mul_eq_zero.mp hmul0).resolve_left hL₀_ne
          linarith only [hs]
        exact ⟨hx2_1, hTop hx2_1⟩
      · rintro ⟨hx2_1, _⟩
        rw [hx2_1, sub_self, mul_zero]
  · 
    intro j m y hy_int
    obtain ⟨hb0, hb1, hb2, hb3⟩ := hTetIntPos (T j m) (hDetT j m) y hy_int
    obtain ⟨_, hy_bary, _⟩ := hTetBaryCell (T j m) (hDetT j m) y
    have hsum : tetBary0 (T j m) y + tetBary1 (T j m) y + tetBary2 (T j m) y + tetBary3 (T j m) y = 1 := by
      dsimp only [tetBary0]; ring
    obtain ⟨hu0_eq, htop_eq, hStrictX2, _⟩ :=
      hBaryEval j m (tetBary0 (T j m) y) (tetBary1 (T j m) y) (tetBary2 (T j m) y)
        (tetBary3 (T j m) y) hsum
    dsimp only at hu0_eq htop_eq hStrictX2
    rw [← hy_bary] at hu0_eq htop_eq
    obtain ⟨hx2_pos, hx2_lt1⟩ := hStrictX2 hb0 hb1 hb2 hb3
    rw [hu0_eq, htop_eq]
    exact ⟨mul_pos hL₀ hx2_pos, mul_neg_of_pos_of_neg hL₀ (by linarith only [hx2_lt1])⟩
  · 
    intro j₁ m₁ j₂ m₂ y hy₁ hy₂
    obtain ⟨_, hu0_1, _, _, _, _, _, _, hPsi_1⟩ := hTetEval j₁ m₁ y hy₁
    obtain ⟨_, hu0_2, _, _, _, _, _, _, hPsi_2⟩ := hTetEval j₂ m₂ y hy₂
    let x₁ := tetAffineMap (T j₁ m₁) (stdPrismTet j₁ m₁) y
    let x₂ := tetAffineMap (T j₂ m₂) (stdPrismTet j₂ m₂) y
    have hx2_eq : x₁ 2 = x₂ 2 :=
      mul_left_cancel₀ hL₀_ne (hu0_1.symm.trans hu0_2)
    have hPair_eq : (x₁ 0, x₁ 1) = (x₂ 0, x₂ 1) := by
      calc (x₁ 0, x₁ 1)
          = ψ (x₁ 2, (r_star⁻¹ * inner ℝ (y - W_k) f₁, r_star⁻¹ * inner ℝ (y - W_k) f₂)) :=
            hPsi_1.symm
        _ = ψ (x₂ 2, (r_star⁻¹ * inner ℝ (y - W_k) f₁, r_star⁻¹ * inner ℝ (y - W_k) f₂)) := by
            rw [hx2_eq]
        _ = (x₂ 0, x₂ 1) := hPsi_2
    exact hExtR3 (congr_arg Prod.fst hPair_eq) (congr_arg Prod.snd hPair_eq) hx2_eq
  · 
    intro j m y hy
    exact (hTetEval j m y hy).2.2.2.2.2.2.2.2
  · 
    intro y t z ht0 ht1 hw1 hw2
    let w := ψ (t, z)
    obtain ⟨j, m, hx_mem⟩ := hStdCov w.1 w.2 t hw1 hw2 ht0 ht1
    let x : R3 := BraidClosure.mkR3 w.1 w.2 t
    change x ∈ polyCellSet (tetCell (stdPrismTet j m)) at hx_mem
    obtain ⟨hMemStd, hx_bary, hy'_bary⟩ := hTetBaryCell (stdPrismTet j m) (hStdDet j m) x
    obtain ⟨hμ0, hμ1, hμ2, hμ3⟩ := hMemStd.mp hx_mem
    let y' : R3 := tetAffineMap (stdPrismTet j m) (T j m) x
    have hy'_eq : y' =
        tetBary0 (stdPrismTet j m) x • (T j m).1 +
        tetBary1 (stdPrismTet j m) x • (T j m).2.1 +
        tetBary2 (stdPrismTet j m) x • (T j m).2.2.1 +
        tetBary3 (stdPrismTet j m) x • (T j m).2.2.2 := hy'_bary (T j m)
    have hsum :
        tetBary0 (stdPrismTet j m) x + tetBary1 (stdPrismTet j m) x +
        tetBary2 (stdPrismTet j m) x + tetBary3 (stdPrismTet j m) x = 1 := by
      dsimp only [tetBary0]; ring
    have hy'_mem : y' ∈ polyCellSet (tetCell (T j m)) := by
      rw [hy'_eq]
      exact hBaryCombMem (T j m) (hDetT j m) _ _ _ _ hsum hμ0 hμ1 hμ2 hμ3
    obtain ⟨hy'_u0, _, _, hNonnegY'⟩ :=
      hBaryEval j m (tetBary0 (stdPrismTet j m) x) (tetBary1 (stdPrismTet j m) x)
        (tetBary2 (stdPrismTet j m) x) (tetBary3 (stdPrismTet j m) x) hsum
    dsimp only at hy'_u0 hNonnegY'
    rw [← hx_bary, ← hy'_eq] at hy'_u0 hNonnegY'
    have hFwdY' := (hNonnegY' hμ0 hμ1 hμ2 hμ3).2.2.2.2.2
    have hx0 : x 0 = w.1 := rfl
    have hx1 : x 1 = w.2 := rfl
    have hx2 : x 2 = t := rfl
    rw [hx2] at hy'_u0
    rw [hx0, hx1, hx2] at hFwdY'
    have hRightZ : twistSliceFwd t (w.1, w.2) = z := by
      rw [Prod.mk.eta]
      exact hGlobalRight (t, z) ⟨⟨ht0, ht1⟩, trivial⟩
    rw [hRightZ] at hFwdY'
    have he0 : inner ℝ (y - W_k) u₀ = inner ℝ (y' - W_k) u₀ := by
      rw [hy'_u0]
      dsimp only [t]
      rw [← mul_assoc, mul_inv_cancel₀ hL₀_ne, one_mul]
    have he1 : inner ℝ (y - W_k) f₁ = inner ℝ (y' - W_k) f₁ := by
      have hc := congr_arg Prod.fst hFwdY'
      dsimp only [z] at hc
      exact mul_left_cancel₀ (inv_ne_zero hr_ne) hc.symm
    have he2 : inner ℝ (y - W_k) f₂ = inner ℝ (y' - W_k) f₂ := by
      have hc := congr_arg Prod.snd hFwdY'
      dsimp only [z] at hc
      exact mul_left_cancel₀ (inv_ne_zero hr_ne) hc.symm
    have hy_eq_y' : y = y' := hBasisEq y y' he0 he1 he2
    exact ⟨j, m, hy_eq_y' ▸ hy'_mem⟩


theorem miter_polygon_frames_and_prism_disjointness (P : PLKnot) (hSimple : P.IsSimple)
    (U : Set R3) (hOpenU : IsOpen U) (hInU : P.image ⊆ U)
    (R_box : ℝ) (hR_box : 0 < R_box) (hU_sub : U ⊆ openCube3 R_box) :
    let W := subdivEdge0Vertices P.vertices
    let M := W.length
    10 ≤ M ∧
    (⋃ k : Fin M, segment ℝ (W[k.val]'k.isLt)
      (W[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) = P.image ∧
    ∃ (Pc_tgt : ℕ → Fin 4 → R3),
      let P_tgt : ℕ → R3 := fun k => W.getD (k % M) 0
      let tgtTet : ℕ → Fin 4 → Fin 3 → Tet3 := fun k j m =>
        prism12Tet (P_tgt k) (Pc_tgt (k % M)) (P_tgt ((k + 1) % M)) (Pc_tgt ((k + 1) % M)) j m
      (∀ idx ∈ allPrismIndices M, 0 < tetDet (tgtTet idx.1 idx.2.1 idx.2.2)) ∧
      (∀ idx ∈ allPrismIndices M, polyCellSet (tetCell (tgtTet idx.1 idx.2.1 idx.2.2)) ⊆ U) ∧
      (∀ i j : Fin (allPrismIndices M).length, i ≠ j →
        let idx₁ := (allPrismIndices M)[i]
        let idx₂ := (allPrismIndices M)[j]
        Disjoint (interior (polyCellSet (tetCell (tgtTet idx₁.1 idx₁.2.1 idx₁.2.2))))
                 (interior (polyCellSet (tetCell (tgtTet idx₂.1 idx₂.2.1 idx₂.2.2))))) ∧
      (∀ idx₁ ∈ allPrismIndices M, ∀ idx₂ ∈ allPrismIndices M, ∀ y : R3,
        y ∈ polyCellSet (tetCell (tgtTet idx₁.1 idx₁.2.1 idx₁.2.2)) →
        y ∈ polyCellSet (tetCell (tgtTet idx₂.1 idx₂.2.1 idx₂.2.2)) →
        tetAffineMap (tgtTet idx₁.1 idx₁.2.1 idx₁.2.2) (domTet M idx₁.1 idx₁.2.1 idx₁.2.2) y =
        tetAffineMap (tgtTet idx₂.1 idx₂.2.1 idx₂.2.2) (domTet M idx₂.1 idx₂.2.1 idx₂.2.2) y) ∧
      (∀ idx ∈ allPrismIndices M,
        polyCellSet (truncTetCell (tgtTet idx.1 idx.2.1 idx.2.2) idx.2.2 (2 / 3)) ⊆
          interior {y : R3 | ∃ idx' ∈ allPrismIndices M,
            y ∈ polyCellSet (tetCell (tgtTet idx'.1 idx'.2.1 idx'.2.2))}) :=
by
  intro W M
  let P_pt : ℕ → R3 := fun k => W.getD (k % M) 0
  let L_len : ℕ → ℝ := fun k => ‖P_pt (k + 1) - P_pt k‖
  let u_tan : ℕ → R3 := fun k => (L_len k)⁻¹ • (P_pt (k + 1) - P_pt k)
  let b_mit : ℕ → R3 := fun k => u_tan ((k + M - 1) % M) + u_tan (k % M)
  have hS4 :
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
    subdiv_edge0_polygon_clearance_and_miter_bounds P hSimple U hOpenU hInU R_box hR_box hU_sub
  obtain ⟨hM10, hEdgeImg, L_min, β_min, δ_sep, δ_U,
      hL_min_pos, hβ_min_pos, hδ_sep_pos, hδ_U_pos,
      hEdge_k, hEdge0, hMit0, hMit_k, hSep, hTubU⟩ := hS4
  obtain ⟨⟨hTetGen, hStdDisj, hDomSeam⟩, hUntwist⟩ := std_prism_and_untwisted_miter_hex
  have h2smul : ∀ z : R3, inner ℝ z ((2 : ℝ) • u_tan 0) = 2 * inner ℝ z (u_tan 0) :=
    fun z => real_inner_smul_right z (u_tan 0) 2
  have hM_pos : 0 < M := by omega
  have hM_ne : M ≠ 0 := by omega
  have hP_mod : ∀ k : ℕ, P_pt (k % M) = P_pt k := by
    intro k; dsimp only [P_pt]; rw [Nat.mod_mod]
  have hP_succ_mod : ∀ k : ℕ, P_pt (k % M + 1) = P_pt (k + 1) := by
    intro k; dsimp only [P_pt]; rw [Nat.mod_add_mod]
  have hL_mod : ∀ k : ℕ, L_len (k % M) = L_len k := by
    intro k; dsimp only [L_len]; rw [hP_succ_mod, hP_mod]
  have hu_mod : ∀ k : ℕ, u_tan (k % M) = u_tan k := by
    intro k; dsimp only [u_tan]; rw [hL_mod, hP_succ_mod, hP_mod]
  have hb_mod : ∀ k : ℕ, b_mit (k % M) = b_mit k := by
    intro k
    dsimp only [b_mit]
    have h1 : k % M + M - 1 = k % M + (M - 1) := by omega
    have h2 : k + M - 1 = k + (M - 1) := by omega
    rw [h1, h2, Nat.mod_add_mod, Nat.mod_mod]
  have hPrev_next : ∀ k < M, ((k + 1) % M + M - 1) % M = k := by
    intro k hk
    by_cases hk1 : k + 1 < M
    · rw [Nat.mod_eq_of_lt hk1]
      have hEq : k + 1 + M - 1 = k + M := by omega
      rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · have hk_eq : k + 1 = M := by omega
      rw [hk_eq, Nat.mod_self, zero_add]
      have hlt : M - 1 < M := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
  have hNext_prev : ∀ r < M, ((r + M - 1) % M + 1) % M = r := by
    intro r hr
    have h1 : r + M - 1 = r + (M - 1) := by omega
    rw [h1, Nat.mod_add_mod]
    have h2 : r + (M - 1) + 1 = r + M := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  have hβ_le_two : β_min ≤ 2 := by
    have h0_lt : 0 < M := hM_pos
    have h1 : β_min ≤ inner ℝ (u_tan 0) (b_mit 0) := (hMit_k 0 h0_lt).2.2.1
    have h2 : inner ℝ (u_tan 0) (b_mit 0) ≤ |inner ℝ (u_tan 0) (b_mit 0)| := le_abs_self _
    have h3 : |inner ℝ (u_tan 0) (b_mit 0)| ≤ ‖u_tan 0‖ * ‖b_mit 0‖ :=
      abs_real_inner_le_norm _ _
    rw [(hEdge_k 0 h0_lt).2.1, one_mul] at h3
    linarith [(hMit_k 0 h0_lt).2.2.2]
  have hb_pos_for_s5 : ∀ k < M, 0 < inner ℝ (u_tan k) (u_tan ((k + M - 1) % M) + u_tan k) := by
    intro k hk
    have hk_mod : k % M = k := Nat.mod_eq_of_lt hk
    have hEq : u_tan ((k + M - 1) % M) + u_tan k = b_mit k := by
      dsimp only [b_mit]; rw [hk_mod]
    rw [hEq]
    exact lt_of_lt_of_le hβ_min_pos (hMit_k k hk).2.2.1
  have hS5 :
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
    polygon_so3_frames_and_rational_holonomy M hM10 u_tan hu_mod
      (fun k hk => (hEdge_k k hk).2.1) (fun k hk => (hEdge0 k hk).2) hb_pos_for_s5
  obtain ⟨F₁, F₂, cd, sd, hF_mod, hF_frame, hF_seam, hF1_10, hF2_10, hHol⟩ := hS5
  
  have hFrameInners : ∀ {u f₁ f₂ : R3}, IsRightHandedONFrame u f₁ f₂ →
      inner ℝ u u = 1 ∧ inner ℝ f₁ f₁ = 1 ∧ inner ℝ f₂ f₂ = 1 ∧
      inner ℝ f₁ u = 0 ∧ inner ℝ f₂ u = 0 ∧ inner ℝ f₂ f₁ = 0 ∧
      (∀ (W_pt b : R3) (scale w₁ w₂ : ℝ),
        inner ℝ (miterPoint W_pt u b f₁ f₂ scale w₁ w₂ - W_pt) f₁ = scale * w₁ ∧
        inner ℝ (miterPoint W_pt u b f₁ f₂ scale w₁ w₂ - W_pt) f₂ = scale * w₂) ∧
      (∀ (W_pt : R3) (scale w₁ w₂ : ℝ),
        miterPoint W_pt u ((2 : ℝ) • u) f₁ f₂ scale w₁ w₂ =
          W_pt + (scale * w₁) • f₁ + (scale * w₂) • f₂) := by
    intro u f₁ f₂ hf
    rcases hf with ⟨hu, hf1, hf2, huf1, huf2, hf12, _⟩
    have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    have hf11 : inner ℝ f₁ f₁ = 1 := by rw [real_inner_self_eq_norm_sq, hf1]; norm_num
    have hf22 : inner ℝ f₂ f₂ = 1 := by rw [real_inner_self_eq_norm_sq, hf2]; norm_num
    have hf1u : inner ℝ f₁ u = 0 := by rw [real_inner_comm, huf1]
    have hf2u : inner ℝ f₂ u = 0 := by rw [real_inner_comm, huf2]
    have hf21 : inner ℝ f₂ f₁ = 0 := by rw [real_inner_comm, hf12]
    refine ⟨huu, hf11, hf22, hf1u, hf2u, hf21, ?_, ?_⟩
    · intro W_pt b scale w₁ w₂
      dsimp only [miterPoint]
      set v : R3 := (scale * w₁) • f₁ + (scale * w₂) • f₂
      set c : ℝ := inner ℝ v b / inner ℝ u b
      have hdiff : W_pt + v - c • u - W_pt = (scale * w₁) • f₁ + (scale * w₂) • f₂ - c • u := by
        dsimp only [v]; abel
      rw [hdiff]
      constructor
      · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hf11, hf21, huf1]
        ring
      · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hf12, hf22, huf2]
        ring
    · intro W_pt scale w₁ w₂
      dsimp only [miterPoint]
      have hv0 : inner ℝ ((scale * w₁) • f₁ + (scale * w₂) • f₂) ((2 : ℝ) • u) = 0 := by
        simp only [inner_add_left, inner_smul_right, real_inner_smul_left, hf1u, hf2u]
        ring
      rw [hv0, zero_div, zero_smul, sub_zero, add_assoc]
  
  let ρ_star : ℝ := min (L_min * β_min / 32) (min (δ_sep * β_min / 48) (δ_U * β_min / 32))
  let r_star : ℝ := (3 / 2 : ℝ) * ρ_star
  have hρ_pos : 0 < ρ_star :=
    lt_min (div_pos (mul_pos hL_min_pos hβ_min_pos) (by norm_num))
      (lt_min (div_pos (mul_pos hδ_sep_pos hβ_min_pos) (by norm_num))
        (div_pos (mul_pos hδ_U_pos hβ_min_pos) (by norm_num)))
  have hr_pos : 0 < r_star := mul_pos (by norm_num) hρ_pos
  have hr_ne : r_star ≠ 0 := ne_of_gt hr_pos
  have hr_le_L : ∀ k < M, r_star ≤ L_len k * β_min / 16 := by
    intro k hk
    have hρ1 : ρ_star ≤ L_min * β_min / 32 := min_le_left _ _
    have hLk : L_min * β_min ≤ L_len k * β_min :=
      mul_le_mul_of_nonneg_right (hEdge_k k hk).1 (le_of_lt hβ_min_pos)
    dsimp only [r_star]
    linarith
  have h8r_lt_U : 8 * r_star / β_min < δ_U := by
    have hρ3 : ρ_star ≤ δ_U * β_min / 32 := le_trans (min_le_right _ _) (min_le_right _ _)
    have h1 : 8 * r_star = 12 * ρ_star := by dsimp only [r_star]; ring
    have h2 : 12 * ρ_star ≤ (3 / 8 : ℝ) * δ_U * β_min := by linarith
    have h3 : (12 * ρ_star) / β_min ≤ (3 / 8 : ℝ) * δ_U :=
      (div_le_iff₀ hβ_min_pos).mpr h2
    rw [h1]
    linarith
  have h16r_lt_sep : 8 * r_star / β_min + 8 * r_star / β_min < δ_sep := by
    have hρ2 : ρ_star ≤ δ_sep * β_min / 48 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h1 : 8 * r_star + 8 * r_star = 24 * ρ_star := by dsimp only [r_star]; ring
    have h2 : 24 * ρ_star ≤ (1 / 2 : ℝ) * δ_sep * β_min := by linarith
    have h3 : (24 * ρ_star) / β_min ≤ (1 / 2 : ℝ) * δ_sep :=
      (div_le_iff₀ hβ_min_pos).mpr h2
    have h4 : 8 * r_star / β_min + 8 * r_star / β_min = (24 * ρ_star) / β_min := by
      rw [← add_div, h1]
    linarith
  have h2r_le_8r : 2 * r_star ≤ 8 * r_star / β_min := by
    rw [le_div_iff₀ hβ_min_pos]
    nlinarith
  let Pc_tgt : ℕ → Fin 4 → R3 := fun k j =>
    miterPoint (P_pt k) (u_tan (k % M)) (b_mit (k % M)) (F₁ (k % M)) (F₂ (k % M))
      r_star (stdCorner2 j).1 (stdCorner2 j).2
  refine ⟨hM10, hEdgeImg, Pc_tgt, ?_⟩
  intro P_tgt tgtTet
  have hPtgt_eq : ∀ k : ℕ, P_tgt k = P_pt k := fun _ => rfl
  have hPc_mod : ∀ k : ℕ, Pc_tgt (k % M) = Pc_tgt k := by
    intro k
    ext j : 1
    dsimp only [Pc_tgt]
    rw [hP_mod, Nat.mod_mod]
  have hPc_lt : ∀ {k : ℕ}, k < M → ∀ j : Fin 4,
      Pc_tgt k j = miterPoint (P_pt k) (u_tan k) (b_mit k) (F₁ k) (F₂ k)
        r_star (stdCorner2 j).1 (stdCorner2 j).2 := by
    intro k hk j
    dsimp only [Pc_tgt]
    rw [Nat.mod_eq_of_lt hk]
  have hMitNext_ge : ∀ k < M, β_min ≤ inner ℝ (u_tan k) (b_mit ((k + 1) % M)) := by
    intro k hk
    let k₁ : ℕ := (k + 1) % M
    have hk₁ : k₁ < M := Nat.mod_lt _ hM_pos
    have hEq := (hMit_k k₁ hk₁).1
    rw [hPrev_next k hk] at hEq
    rw [← hEq]
    exact (hMit_k k₁ hk₁).2.2.1
  have hMitNext_norm : ∀ k : ℕ, ‖b_mit ((k + 1) % M)‖ ≤ 2 :=
    fun k => (hMit_k ((k + 1) % M) (Nat.mod_lt _ hM_pos)).2.2.2
  
  have hTgt_untwisted : ∀ k < M, (k = 0 ∨ 7 ≤ k) → ∀ j m,
      tgtTet k j m =
        prism12Tet (P_pt k)
          (fun r => miterPoint (P_pt k) (u_tan k) (b_mit k) (F₁ k) (F₂ k)
            r_star (stdCorner2 r).1 (stdCorner2 r).2)
          (P_pt (k + 1))
          (fun r => miterPoint (P_pt (k + 1)) (u_tan k) (b_mit ((k + 1) % M)) (F₁ k) (F₂ k)
            r_star (stdCorner2 r).1 (stdCorner2 r).2) j m := by
    intro k hk hReg j m
    dsimp only [tgtTet]
    have h1 : P_tgt k = P_pt k := rfl
    have h2 : P_tgt ((k + 1) % M) = P_pt (k + 1) := hP_mod (k + 1)
    have h3 : Pc_tgt (k % M) = fun r =>
        miterPoint (P_pt k) (u_tan k) (b_mit k) (F₁ k) (F₂ k)
          r_star (stdCorner2 r).1 (stdCorner2 r).2 := by
      ext r : 1
      rw [hPc_mod, hPc_lt hk]
    have h4 : Pc_tgt ((k + 1) % M) = fun r =>
        miterPoint (P_pt (k + 1)) (u_tan k) (b_mit ((k + 1) % M)) (F₁ k) (F₂ k)
          r_star (stdCorner2 r).1 (stdCorner2 r).2 := by
      ext r : 1
      have hk1_lt : (k + 1) % M < M := Nat.mod_lt _ hM_pos
      rw [hPc_lt hk1_lt, hP_mod (k + 1)]
      exact (hF_seam k hk hReg (P_pt (k + 1)) r_star (stdCorner2 r).1 (stdCorner2 r).2).symm
    rw [h1, h2, h3, h4]
  
  have hTgt_twisted : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → ∀ j m,
      tgtTet k j m = twistPrismTet (P_pt k) (u_tan 0) (F₁ k) (F₂ k) (L_len 0)
        r_star (cd k) (sd k) j m := by
    intro k hk1 hk6 j m
    have hk_lt : k < M := by omega
    have hk1_lt : k + 1 < M := by omega
    have hk1_mod : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt hk1_lt
    have hu_k : u_tan k = u_tan 0 := (hEdge0 k (by omega)).2
    have hu_k1 : u_tan (k + 1) = u_tan 0 := (hEdge0 (k + 1) (by omega)).2
    have hL_k : L_len k = L_len 0 := (hEdge0 k (by omega)).1
    have hb_k : b_mit k = (2 : ℝ) • u_tan 0 := hMit0 k hk1 (by omega)
    have hb_k1 : b_mit (k + 1) = (2 : ℝ) • u_tan 0 := hMit0 (k + 1) (by omega) (by omega)
    have hFr_k : IsRightHandedONFrame (u_tan 0) (F₁ k) (F₂ k) := hu_k ▸ hF_frame k hk_lt
    have hFr_k1 : IsRightHandedONFrame (u_tan 0) (F₁ (k + 1)) (F₂ (k + 1)) :=
      hu_k1 ▸ hF_frame (k + 1) hk1_lt
    obtain ⟨_, _, _, _, _, _, _, hMitEq_k⟩ := hFrameInners hFr_k
    obtain ⟨_, _, _, _, _, _, _, hMitEq_k1⟩ := hFrameInners hFr_k1
    obtain ⟨_, _, _, hF1_step, hF2_step⟩ := hHol k hk1 hk6
    have hP_k1 : P_pt (k + 1) = P_pt k + (L_len 0) • u_tan 0 := by
      have hsub := (hEdge_k k hk_lt).2.2
      rw [hL_k, hu_k] at hsub
      calc P_pt (k + 1) = P_pt k + (P_pt (k + 1) - P_pt k) := by abel
        _ = P_pt k + (L_len 0) • u_tan 0 := by rw [hsub]
    dsimp only [tgtTet, twistPrismTet]
    have hA : P_tgt k = P_pt k := rfl
    have hB : P_tgt ((k + 1) % M) = P_pt k + (L_len 0) • u_tan 0 := by
      rw [hk1_mod]; exact hP_k1
    have hC : Pc_tgt (k % M) = fun r =>
        P_pt k + (r_star * (stdCorner2 r).1) • F₁ k + (r_star * (stdCorner2 r).2) • F₂ k := by
      ext r : 1
      rw [hPc_mod, hPc_lt hk_lt, hu_k, hb_k, hMitEq_k]
    have hD : Pc_tgt ((k + 1) % M) = fun r =>
        (P_pt k + (L_len 0) • u_tan 0) +
          (r_star * (stdCorner2 r).1) • ((cd k) • F₁ k + (sd k) • F₂ k) +
          (r_star * (stdCorner2 r).2) • ((-sd k) • F₁ k + (cd k) • F₂ k) := by
      ext r : 1
      rw [hk1_mod, hPc_lt hk1_lt, hu_k1, hb_k1, hMitEq_k1, hP_k1, hF1_step, hF2_step]
    rw [hA, hB, hC, hD]
  
  have hPrismAll : ∀ k < M,
      let k_next := (k + 1) % M
      (∀ j m, 0 < tetDet (tgtTet k j m)) ∧
      (∀ j m, ∀ y ∈ polyCellSet (tetCell (tgtTet k j m)),
        ∃ p ∈ segment ℝ (P_pt k) (P_pt (k + 1)), ‖y - p‖ ≤ 8 * r_star / β_min) ∧
      (∀ j m, ∀ y ∈ polyCellSet (tetCell (tgtTet k j m)),
        let x := tetAffineMap (tgtTet k j m) (stdPrismTet j m) y
        x ∈ polyCellSet (tetCell (stdPrismTet j m)) ∧
        0 ≤ inner ℝ (y - P_pt k) (b_mit k) ∧
        inner ℝ (y - P_pt k_next) (b_mit k_next) ≤ 0 ∧
        (inner ℝ (y - P_pt k) (b_mit k) = 0 ↔
          (x 2 = 0 ∧ y = miterPoint (P_pt k) (u_tan k) (b_mit k) (F₁ k) (F₂ k)
            r_star (x 0) (x 1))) ∧
        (inner ℝ (y - P_pt k_next) (b_mit k_next) = 0 ↔
          (x 2 = 1 ∧ y = miterPoint (P_pt k_next) (u_tan k_next) (b_mit k_next)
            (F₁ k_next) (F₂ k_next) r_star (x 0) (x 1)))) ∧
      (∀ j m, ∀ y ∈ interior (polyCellSet (tetCell (tgtTet k j m))),
        0 < inner ℝ (y - P_pt k) (b_mit k) ∧
        inner ℝ (y - P_pt k_next) (b_mit k_next) < 0) ∧
      (∀ j₁ m₁ j₂ m₂, ∀ y : R3,
        y ∈ polyCellSet (tetCell (tgtTet k j₁ m₁)) →
        y ∈ polyCellSet (tetCell (tgtTet k j₂ m₂)) →
        tetAffineMap (tgtTet k j₁ m₁) (stdPrismTet j₁ m₁) y =
        tetAffineMap (tgtTet k j₂ m₂) (stdPrismTet j₂ m₂) y) := by
    intro k hk
    dsimp only
    have hRegSplit : (k = 0 ∨ 7 ≤ k) ∨ (1 ≤ k ∧ k ≤ 6) := by omega
    rcases hRegSplit with hRegU | ⟨hk1, hk6⟩
    · have hLk_pos : 0 < L_len k := lt_of_lt_of_le hL_min_pos (hEdge_k k hk).1
      obtain ⟨hDet, hDist, hCell, hInt, hSame, _⟩ :=
        hUntwist (P_pt k) (P_pt (k + 1)) (u_tan k) (b_mit k) (b_mit ((k + 1) % M))
          (F₁ k) (F₂ k) (L_len k) β_min r_star
          (hF_frame k hk) hLk_pos hβ_min_pos hr_pos (hEdge_k k hk).2.2
          (hMit_k k hk).2.2.1 (hMit_k k hk).2.2.2
          (hMitNext_ge k hk) (hMitNext_norm k) (hr_le_L k hk)
      have hFunEq : tgtTet k = fun j m =>
          prism12Tet (P_pt k)
            (fun r => miterPoint (P_pt k) (u_tan k) (b_mit k) (F₁ k) (F₂ k)
              r_star (stdCorner2 r).1 (stdCorner2 r).2)
            (P_pt (k + 1))
            (fun r => miterPoint (P_pt (k + 1)) (u_tan k) (b_mit ((k + 1) % M)) (F₁ k) (F₂ k)
              r_star (stdCorner2 r).1 (stdCorner2 r).2) j m := by
        funext j m; exact hTgt_untwisted k hk hRegU j m
      rw [hFunEq]
      refine ⟨hDet, hDist, ?_, ?_, hSame⟩
      · intro j m y hy
        obtain ⟨hx_mem, _, _, hb0_nonneg, hb1_nonpos, hb0_iff, hb1_iff⟩ := hCell j m y hy
        rw [hP_mod (k + 1)]
        refine ⟨hx_mem, hb0_nonneg, hb1_nonpos, hb0_iff, ?_⟩
        rw [← hF_seam k hk hRegU (P_pt (k + 1)) r_star _ _]
        exact hb1_iff
      · intro j m y hy
        rw [hP_mod (k + 1)]
        exact hInt j m y hy
    · have hk1_lt : k + 1 < M := by omega
      have hk1_mod : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt hk1_lt
      have hL0_pos : 0 < L_len 0 := lt_of_lt_of_le hL_min_pos (hEdge_k 0 hM_pos).1
      have hu_k : u_tan k = u_tan 0 := (hEdge0 k (by omega)).2
      have hu_k1 : u_tan (k + 1) = u_tan 0 := (hEdge0 (k + 1) (by omega)).2
      have hL_k : L_len k = L_len 0 := (hEdge0 k (by omega)).1
      have hb_k : b_mit k = (2 : ℝ) • u_tan 0 := hMit0 k hk1 (by omega)
      have hb_k1 : b_mit (k + 1) = (2 : ℝ) • u_tan 0 := hMit0 (k + 1) (by omega) (by omega)
      have hFr_k : IsRightHandedONFrame (u_tan 0) (F₁ k) (F₂ k) := hu_k ▸ hF_frame k hk
      have hFr_k1 : IsRightHandedONFrame (u_tan 0) (F₁ (k + 1)) (F₂ (k + 1)) :=
        hu_k1 ▸ hF_frame (k + 1) hk1_lt
      obtain ⟨_, _, _, _, _, _, _, hMitEq_k⟩ := hFrameInners hFr_k
      obtain ⟨_, _, _, _, _, _, _, hMitEq_k1⟩ := hFrameInners hFr_k1
      obtain ⟨hcs, hcd, hsd, hF1_step, hF2_step⟩ := hHol k hk1 hk6
      have hP_k1 : P_pt (k + 1) = P_pt k + (L_len 0) • u_tan 0 := by
        have hsub := (hEdge_k k hk).2.2
        rw [hL_k, hu_k] at hsub
        calc P_pt (k + 1) = P_pt k + (P_pt (k + 1) - P_pt k) := by abel
          _ = P_pt k + (L_len 0) • u_tan 0 := by rw [hsub]
      obtain ⟨hDet, hDist, hCell, hInt, hSame, _⟩ :=
        twisted_slab_12tet_homeo_and_slice_inverse (P_pt k) (u_tan 0) (F₁ k) (F₂ k)
          (L_len 0) r_star (cd k) (sd k) hFr_k hL0_pos hr_pos hcs hcd hsd
      have hFunEq : tgtTet k = fun j m =>
          twistPrismTet (P_pt k) (u_tan 0) (F₁ k) (F₂ k) (L_len 0) r_star (cd k) (sd k) j m := by
        funext j m; exact hTgt_twisted k hk1 hk6 j m
      rw [hFunEq]
      refine ⟨hDet, ?_, ?_, ?_, hSame⟩
      · intro j m y hy
        obtain ⟨p, hp_seg, hp_dist⟩ := hDist j m y hy
        rw [← hP_k1] at hp_seg
        exact ⟨p, hp_seg, le_trans hp_dist h2r_le_8r⟩
      · intro j m y hy
        obtain ⟨hx_mem, _, hu0_lo, hu0_hi, hu0_iff0, hu0_iff1⟩ := hCell j m y hy
        rw [hk1_mod, hb_k, hb_k1, hu_k, hu_k1, hP_k1, h2smul, h2smul]
        have h2iff : ∀ a : ℝ, 2 * a = 0 ↔ a = 0 :=
          fun a => ⟨fun h => by linarith, fun h => by linarith⟩
        refine ⟨hx_mem, by linarith, by linarith, ?_, ?_⟩
        · rw [h2iff, hMitEq_k]; exact hu0_iff0
        · rw [h2iff, hMitEq_k1, hF1_step, hF2_step]; exact hu0_iff1
      · intro j m y hy
        obtain ⟨h1, h2⟩ := hInt j m y hy
        rw [hk1_mod, hb_k, hb_k1, hP_k1, h2smul, h2smul]
        exact ⟨by linarith, by linarith⟩
  
  have hMemIdx : ∀ idx : ℕ × Fin 4 × Fin 3, idx ∈ allPrismIndices M ↔ idx.1 < M := by
    rintro ⟨k, j, m⟩
    simp only [allPrismIndices, List.mem_flatMap, List.mem_range, List.mem_finRange, List.mem_map]
    constructor
    · rintro ⟨k', hk', j', _, m', _, hEq⟩
      injection hEq with hk_eq _
      omega
    · intro hk
      exact ⟨k, hk, j, trivial, m, trivial, rfl⟩
  have hNodupIdx : (allPrismIndices M).Nodup := by
    dsimp only [allPrismIndices]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro k _
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro j _
        exact (List.nodup_finRange 3).map (fun m₁ m₂ h => by injection h with _ h2; injection h2)
      · refine (List.nodup_finRange 4).imp ?_
        intro j₁ j₂ hj x hx₁ hx₂
        simp only [List.mem_map, List.mem_finRange, true_and] at hx₁ hx₂
        rcases hx₁ with ⟨m₁, rfl⟩
        rcases hx₂ with ⟨m₂, hEq⟩
        injection hEq with _ hEq2
        injection hEq2 with hj_eq _
        exact hj hj_eq.symm
    · refine (List.nodup_range).imp ?_
      intro k₁ k₂ hk x hx₁ hx₂
      simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and] at hx₁ hx₂
      rcases hx₁ with ⟨j₁, m₁, rfl⟩
      rcases hx₂ with ⟨j₂, m₂, hEq⟩
      injection hEq with hk_eq _
      exact hk hk_eq.symm
  
  have hAdjOverlap : ∀ (k₁ : ℕ) (hk₁ : k₁ < M) (j₁ j₂ : Fin 4) (m₁ m₂ : Fin 3) (y : R3),
      let k₂ := (k₁ + 1) % M
      y ∈ polyCellSet (tetCell (tgtTet k₁ j₁ m₁)) →
      y ∈ polyCellSet (tetCell (tgtTet k₂ j₂ m₂)) →
      tetAffineMap (tgtTet k₁ j₁ m₁) (domTet M k₁ j₁ m₁) y =
      tetAffineMap (tgtTet k₂ j₂ m₂) (domTet M k₂ j₂ m₂) y := by
    intro k₁ hk₁ j₁ j₂ m₁ m₂ y k₂ hy₁ hy₂
    have hk₂ : k₂ < M := Nat.mod_lt _ hM_pos
    obtain ⟨hDet₁, _, hCell₁, _, _⟩ := hPrismAll k₁ hk₁
    obtain ⟨hDet₂, _, hCell₂, _, _⟩ := hPrismAll k₂ hk₂
    obtain ⟨hx₁_mem, _, hb₁_hi, _, hb₁_iff1⟩ := hCell₁ j₁ m₁ y hy₁
    obtain ⟨hx₂_mem, hb₂_lo, _, hb₂_iff0, _⟩ := hCell₂ j₂ m₂ y hy₂
    have hb_zero : inner ℝ (y - P_pt k₂) (b_mit k₂) = 0 := le_antisymm hb₁_hi hb₂_lo
    obtain ⟨hx₁_2, hy_eq1⟩ := hb₁_iff1.mp hb_zero
    obtain ⟨hx₂_2, hy_eq2⟩ := hb₂_iff0.mp hb_zero
    let x₁ := tetAffineMap (tgtTet k₁ j₁ m₁) (stdPrismTet j₁ m₁) y
    let x₂ := tetAffineMap (tgtTet k₂ j₂ m₂) (stdPrismTet j₂ m₂) y
    obtain ⟨_, _, _, _, _, _, hMitCoords₂, _⟩ := hFrameInners (hF_frame k₂ hk₂)
    have hEqMit : miterPoint (P_pt k₂) (u_tan k₂) (b_mit k₂) (F₁ k₂) (F₂ k₂) r_star (x₁ 0) (x₁ 1) =
        miterPoint (P_pt k₂) (u_tan k₂) (b_mit k₂) (F₁ k₂) (F₂ k₂) r_star (x₂ 0) (x₂ 1) :=
      hy_eq1.symm.trans hy_eq2
    have hc0 : r_star * x₁ 0 = r_star * x₂ 0 := by
      have hL := (hMitCoords₂ (P_pt k₂) (b_mit k₂) r_star (x₁ 0) (x₁ 1)).1
      have hR := (hMitCoords₂ (P_pt k₂) (b_mit k₂) r_star (x₂ 0) (x₂ 1)).1
      rw [hEqMit] at hL
      exact hL.symm.trans hR
    have hc1 : r_star * x₁ 1 = r_star * x₂ 1 := by
      have hL := (hMitCoords₂ (P_pt k₂) (b_mit k₂) r_star (x₁ 0) (x₁ 1)).2
      have hR := (hMitCoords₂ (P_pt k₂) (b_mit k₂) r_star (x₂ 0) (x₂ 1)).2
      rw [hEqMit] at hL
      exact hL.symm.trans hR
    have hx0_eq : x₁ 0 = x₂ 0 := mul_left_cancel₀ hr_ne hc0
    have hx1_eq : x₁ 1 = x₂ 1 := mul_left_cancel₀ hr_ne hc1
    have hx₁_mk : x₁ = BraidClosure.mkR3 (x₁ 0) (x₁ 1) 1 := by
      ext i; fin_cases i
      · rfl
      · rfl
      · exact hx₁_2
    have hx₂_mk : x₂ = BraidClosure.mkR3 (x₁ 0) (x₁ 1) 0 := by
      ext i; fin_cases i
      · exact hx0_eq.symm
      · exact hx1_eq.symm
      · exact hx₂_2
    have hFac₁ := ((hTetGen (tgtTet k₁ j₁ m₁) (hDet₁ j₁ m₁)).2.1 j₁ m₁ (domTet M k₁ j₁ m₁) y).2.2.2.2
    have hFac₂ := ((hTetGen (tgtTet k₂ j₂ m₂) (hDet₂ j₂ m₂)).2.1 j₂ m₂ (domTet M k₂ j₂ m₂) y).2.2.2.2
    change tetAffineMap (stdPrismTet j₁ m₁) (domTet M k₁ j₁ m₁) x₁ = _ at hFac₁
    change tetAffineMap (stdPrismTet j₂ m₂) (domTet M k₂ j₂ m₂) x₂ = _ at hFac₂
    rw [← hFac₁, ← hFac₂, hx₁_mk, hx₂_mk]
    exact (hDomSeam M k₁ hM10 hk₁).2 j₁ j₂ m₁ m₂ (x₁ 0) (x₁ 1)
      (hx₁_mk ▸ hx₁_mem) (hx₂_mk ▸ hx₂_mem)
  
  have hNonAdjEmpty : ∀ {k₁ k₂ : ℕ}, k₁ < M → k₂ < M →
      k₁ ≠ k₂ → (k₁ + 1) % M ≠ k₂ → (k₂ + 1) % M ≠ k₁ →
      ∀ (j₁ j₂ : Fin 4) (m₁ m₂ : Fin 3) (y : R3),
        y ∈ polyCellSet (tetCell (tgtTet k₁ j₁ m₁)) →
        y ∈ polyCellSet (tetCell (tgtTet k₂ j₂ m₂)) → False := by
    intro k₁ k₂ hk₁ hk₂ hne h12 h21 j₁ j₂ m₁ m₂ y hy₁ hy₂
    obtain ⟨p₁, hp₁_seg, hp₁_dist⟩ := (hPrismAll k₁ hk₁).2.1 j₁ m₁ y hy₁
    obtain ⟨p₂, hp₂_seg, hp₂_dist⟩ := (hPrismAll k₂ hk₂).2.1 j₂ m₂ y hy₂
    have hge : δ_sep ≤ ‖p₁ - p₂‖ := hSep k₁ k₂ hk₁ hk₂ hne h12 h21 p₁ hp₁_seg p₂ hp₂_seg
    have htri : ‖p₁ - p₂‖ ≤ ‖y - p₁‖ + ‖y - p₂‖ := by
      calc ‖p₁ - p₂‖ = ‖(p₁ - y) + (y - p₂)‖ := by congr 1; abel
        _ ≤ ‖p₁ - y‖ + ‖y - p₂‖ := norm_add_le _ _
        _ = ‖y - p₁‖ + ‖y - p₂‖ := by rw [norm_sub_rev]
    linarith
  
  have hContInner : ∀ (c v : R3), Continuous (fun y : R3 => inner ℝ (y - c) v) :=
    fun c v => (continuous_id.sub continuous_const).inner continuous_const
  let Y_big : Set R3 := {y : R3 | ∃ idx' ∈ allPrismIndices M,
    y ∈ polyCellSet (tetCell (tgtTet idx'.1 idx'.2.1 idx'.2.2))}
  have hInYbig : ∀ {k : ℕ} (hk : k < M) (j : Fin 4) (m : Fin 3) {y : R3},
      y ∈ polyCellSet (tetCell (tgtTet k j m)) → y ∈ Y_big :=
    fun {k} hk j m {_} hy => ⟨(k, j, m), (hMemIdx (k, j, m)).mpr hk, hy⟩
  let Q_open : Set (ℝ × ℝ) := {w : ℝ × ℝ | |w.1| < 1 ∧ |w.2| < 1}
  have hOpenQ : IsOpen Q_open :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  
  have hSeamOut : ∀ (r : ℕ) (hr : r < M) (w₁ w₂ : ℝ),
      |w₁| ≤ 2 / 3 → |w₂| ≤ 2 / 3 →
      let y₀ := miterPoint (P_pt r) (u_tan r) (b_mit r) (F₁ r) (F₂ r) r_star w₁ w₂
      ∃ O_out : Set R3, IsOpen O_out ∧ y₀ ∈ O_out ∧
        (∀ y ∈ O_out, 0 ≤ inner ℝ (y - P_pt r) (b_mit r) → y ∈ Y_big) := by
    intro r hr w₁ w₂ hw₁ hw₂ y₀
    have hRegSplit : (r = 0 ∨ 7 ≤ r) ∨ (1 ≤ r ∧ r ≤ 6) := by omega
    rcases hRegSplit with hRegU | ⟨hr1, hr6⟩
    · have hLr_pos : 0 < L_len r := lt_of_lt_of_le hL_min_pos (hEdge_k r hr).1
      obtain ⟨_, _, _, _, _, _, hMitCoords_r, _⟩ := hFrameInners (hF_frame r hr)
      obtain ⟨_, _, _, _, _, hHexCov⟩ :=
        hUntwist (P_pt r) (P_pt (r + 1)) (u_tan r) (b_mit r) (b_mit ((r + 1) % M))
          (F₁ r) (F₂ r) (L_len r) β_min r_star
          (hF_frame r hr) hLr_pos hβ_min_pos hr_pos (hEdge_k r hr).2.2
          (hMit_k r hr).2.2.1 (hMit_k r hr).2.2.2
          (hMitNext_ge r hr) (hMitNext_norm r) (hr_le_L r hr)
      let b₁ : R3 := b_mit ((r + 1) % M)
      let O_out : Set R3 :=
        {y : R3 | inner ℝ (y - P_pt (r + 1)) b₁ < 0} ∩
        {y : R3 | |inner ℝ (y - P_pt r) (F₁ r)| < r_star} ∩
        {y : R3 | |inner ℝ (y - P_pt r) (F₂ r)| < r_star}
      have hOpenOut : IsOpen O_out :=
        ((isOpen_lt (hContInner _ _) continuous_const).inter
          (isOpen_lt (hContInner _ _).abs continuous_const)).inter
          (isOpen_lt (hContInner _ _).abs continuous_const)
      have hy₀_in : y₀ ∈ O_out := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · let v : R3 := (r_star * w₁) • F₁ r + (r_star * w₂) • F₂ r
          let c : ℝ := inner ℝ v (b_mit r) / inner ℝ (u_tan r) (b_mit r)
          have hFr := hF_frame r hr
          have hv_norm : ‖v‖ ≤ 2 * r_star := by
            have habs1 : |r_star * w₁| = r_star * |w₁| := by rw [abs_mul, abs_of_pos hr_pos]
            have habs2 : |r_star * w₂| = r_star * |w₂| := by rw [abs_mul, abs_of_pos hr_pos]
            calc ‖v‖ ≤ ‖(r_star * w₁) • F₁ r‖ + ‖(r_star * w₂) • F₂ r‖ := norm_add_le _ _
              _ = |r_star * w₁| * ‖F₁ r‖ + |r_star * w₂| * ‖F₂ r‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
              _ = r_star * |w₁| + r_star * |w₂| := by
                  rw [hFr.2.1, hFr.2.2.1, mul_one, mul_one, habs1, habs2]
              _ ≤ 2 * r_star := by nlinarith
          have hub0_pos : 0 < inner ℝ (u_tan r) (b_mit r) :=
            lt_of_lt_of_le hβ_min_pos (hMit_k r hr).2.2.1
          have hvb0_abs : |inner ℝ v (b_mit r)| ≤ 4 * r_star := by
            calc |inner ℝ v (b_mit r)| ≤ ‖v‖ * ‖b_mit r‖ := abs_real_inner_le_norm _ _
              _ ≤ (2 * r_star) * 2 :=
                  mul_le_mul hv_norm (hMit_k r hr).2.2.2 (norm_nonneg _) (by linarith)
              _ = 4 * r_star := by ring
          have hc_abs : |c| ≤ L_len r / 4 := by
            dsimp only [c]
            rw [abs_div, abs_of_pos hub0_pos, div_le_iff₀ hub0_pos]
            have h1 : 4 * r_star ≤ (L_len r / 4) * β_min := by linarith [hr_le_L r hr]
            have h2 : (L_len r / 4) * β_min ≤ (L_len r / 4) * inner ℝ (u_tan r) (b_mit r) :=
              mul_le_mul_of_nonneg_left (hMit_k r hr).2.2.1 (by linarith)
            linarith
          have hc_lo : -(L_len r / 4) ≤ c := (abs_le.mp hc_abs).1
          have hvb1_le : inner ℝ v b₁ ≤ L_len r * β_min / 4 := by
            have h1 : inner ℝ v b₁ ≤ |inner ℝ v b₁| := le_abs_self _
            have h2 : |inner ℝ v b₁| ≤ ‖v‖ * ‖b₁‖ := abs_real_inner_le_norm _ _
            have h3 : ‖v‖ * ‖b₁‖ ≤ (2 * r_star) * 2 :=
              mul_le_mul hv_norm (hMitNext_norm r) (norm_nonneg _) (by linarith)
            linarith [hr_le_L r hr]
          have hy₀_sub : y₀ - P_pt (r + 1) = v - (c + L_len r) • u_tan r := by
            have h1 : y₀ - P_pt r = v - c • u_tan r := by
              dsimp only [y₀, miterPoint, v, c]; abel
            have h2 : P_pt (r + 1) - P_pt r = (L_len r) • u_tan r := (hEdge_k r hr).2.2
            calc y₀ - P_pt (r + 1) = (y₀ - P_pt r) - (P_pt (r + 1) - P_pt r) := by abel
              _ = (v - c • u_tan r) - (L_len r) • u_tan r := by rw [h1, h2]
              _ = v - (c + L_len r) • u_tan r := by rw [add_smul]; abel
          change inner ℝ (y₀ - P_pt (r + 1)) b₁ < 0
          rw [hy₀_sub, inner_sub_left, real_inner_smul_left]
          have hcoef_pos : 0 ≤ c + L_len r := by linarith
          have hmul_ge : (3 / 4 : ℝ) * L_len r * β_min ≤ (c + L_len r) * inner ℝ (u_tan r) b₁ := by
            calc (3 / 4 : ℝ) * L_len r * β_min
                ≤ (c + L_len r) * β_min :=
                  mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hβ_min_pos)
              _ ≤ (c + L_len r) * inner ℝ (u_tan r) b₁ :=
                  mul_le_mul_of_nonneg_left (hMitNext_ge r hr) hcoef_pos
          have hLB_pos : 0 < L_len r * β_min := mul_pos hLr_pos hβ_min_pos
          linarith
        · change |inner ℝ (y₀ - P_pt r) (F₁ r)| < r_star
          rw [(hMitCoords_r (P_pt r) (b_mit r) r_star w₁ w₂).1, abs_mul, abs_of_pos hr_pos]
          nlinarith
        · change |inner ℝ (y₀ - P_pt r) (F₂ r)| < r_star
          rw [(hMitCoords_r (P_pt r) (b_mit r) r_star w₁ w₂).2, abs_mul, abs_of_pos hr_pos]
          nlinarith
      refine ⟨O_out, hOpenOut, hy₀_in, ?_⟩
      rintro y ⟨⟨hy_b1, hy_f1⟩, hy_f2⟩ hy_b0
      obtain ⟨j', m', hy_tet⟩ :=
        hHexCov y hy_b0 (le_of_lt hy_b1) (le_of_lt hy_f1) (le_of_lt hy_f2)
      dsimp only at hy_tet
      rw [← hTgt_untwisted r hr hRegU j' m'] at hy_tet
      exact hInYbig hr j' m' hy_tet
    · have hL0_pos : 0 < L_len 0 := lt_of_lt_of_le hL_min_pos (hEdge_k 0 hM_pos).1
      have hL0_inv_pos : 0 < (L_len 0)⁻¹ := inv_pos.mpr hL0_pos
      have hu_r : u_tan r = u_tan 0 := (hEdge0 r (by omega)).2
      have hb_r : b_mit r = (2 : ℝ) • u_tan 0 := hMit0 r hr1 (by omega)
      have hFr_r : IsRightHandedONFrame (u_tan 0) (F₁ r) (F₂ r) := hu_r ▸ hF_frame r hr
      obtain ⟨_, h11, h22, h1u, h2u, h21, _, hMitEq_r⟩ := hFrameInners hFr_r
      have h12 : inner ℝ (F₁ r) (F₂ r) = 0 := hFr_r.2.2.2.2.2.1
      have hu1 : inner ℝ (u_tan 0) (F₁ r) = 0 := hFr_r.2.2.2.1
      have hu2 : inner ℝ (u_tan 0) (F₂ r) = 0 := hFr_r.2.2.2.2.1
      obtain ⟨hcs, hcd, hsd, _, _⟩ := hHol r hr1 hr6
      obtain ⟨_, _, _, _, _, ψ, hContΨ, hΨ0, _, _, hCovΨ⟩ :=
        twisted_slab_12tet_homeo_and_slice_inverse (P_pt r) (u_tan 0) (F₁ r) (F₂ r)
          (L_len 0) r_star (cd r) (sd r) hFr_r hL0_pos hr_pos hcs hcd hsd
      let t_fn : R3 → ℝ := fun y => (L_len 0)⁻¹ * inner ℝ (y - P_pt r) (u_tan 0)
      let z_fn : R3 → ℝ × ℝ := fun y =>
        (r_star⁻¹ * inner ℝ (y - P_pt r) (F₁ r), r_star⁻¹ * inner ℝ (y - P_pt r) (F₂ r))
      let t_clamp : R3 → ℝ := fun y => max 0 (t_fn y)
      let g_out : R3 → ℝ × ℝ := fun y => ψ (t_clamp y, z_fn y)
      let U_hi : Set R3 := {y : R3 | t_fn y < 1}
      have hCont_t : Continuous t_fn := continuous_const.mul (hContInner _ _)
      have hCont_z : Continuous z_fn :=
        (continuous_const.mul (hContInner _ _)).prodMk (continuous_const.mul (hContInner _ _))
      have hOpenUhi : IsOpen U_hi := isOpen_lt hCont_t continuous_const
      have hCont_pair : Continuous (fun y : R3 => (t_clamp y, z_fn y)) :=
        (continuous_const.max hCont_t).prodMk hCont_z
      have hMaps : Set.MapsTo (fun y : R3 => (t_clamp y, z_fn y)) U_hi
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
        intro y hy
        exact ⟨⟨le_max_left 0 (t_fn y), max_le (by norm_num) (le_of_lt hy)⟩, trivial⟩
      have hCont_g : ContinuousOn g_out U_hi :=
        hContΨ.comp hCont_pair.continuousOn hMaps
      let O_out : Set R3 := U_hi ∩ g_out ⁻¹' Q_open
      have hOpenOut : IsOpen O_out := hCont_g.isOpen_inter_preimage hOpenUhi hOpenQ
      have hy₀_sub : y₀ - P_pt r = (r_star * w₁) • F₁ r + (r_star * w₂) • F₂ r := by
        dsimp only [y₀]
        rw [hu_r, hb_r, hMitEq_r]
        abel
      have ht_y₀ : t_fn y₀ = 0 := by
        dsimp only [t_fn]
        rw [hy₀_sub]
        simp only [inner_add_left, real_inner_smul_left, h1u, h2u]
        ring
      have hz_y₀ : z_fn y₀ = (w₁, w₂) := by
        dsimp only [z_fn]
        rw [hy₀_sub]
        ext <;> {
          simp only [inner_add_left, real_inner_smul_left, h11, h22, h12, h21]
          field_simp [hr_ne]
          ring
        }
      have hy₀_in : y₀ ∈ O_out := by
        refine ⟨show t_fn y₀ < 1 by rw [ht_y₀]; norm_num, ?_⟩
        change |((ψ (max 0 (t_fn y₀), z_fn y₀)).1)| < 1 ∧
               |((ψ (max 0 (t_fn y₀), z_fn y₀)).2)| < 1
        rw [ht_y₀, max_self, hz_y₀, hΨ0]
        exact ⟨by linarith, by linarith⟩
      refine ⟨O_out, hOpenOut, hy₀_in, ?_⟩
      rintro y ⟨hy_hi, hy_Q⟩ hy_b0
      rw [hb_r, h2smul] at hy_b0
      have hu0_nonneg : 0 ≤ inner ℝ (y - P_pt r) (u_tan 0) := by linarith
      have ht_nonneg : 0 ≤ t_fn y := mul_nonneg (le_of_lt hL0_inv_pos) hu0_nonneg
      have hclamp_eq : t_clamp y = t_fn y := max_eq_right ht_nonneg
      have hy_Q' : |(ψ (t_fn y, z_fn y)).1| < 1 ∧ |(ψ (t_fn y, z_fn y)).2| < 1 := by
        simpa only [g_out, Q_open, Set.mem_preimage, Set.mem_ofPred_eq, hclamp_eq] using hy_Q
      obtain ⟨j', m', hy_tet⟩ :=
        hCovΨ y ht_nonneg (le_of_lt hy_hi) (le_of_lt hy_Q'.1) (le_of_lt hy_Q'.2)
      dsimp only at hy_tet
      rw [← hTgt_twisted r hr1 hr6 j' m'] at hy_tet
      exact hInYbig hr j' m' hy_tet
  
  have hSeamIn : ∀ (r : ℕ) (hr : r < M) (w₁ w₂ : ℝ),
      |w₁| ≤ 2 / 3 → |w₂| ≤ 2 / 3 →
      let y₀ := miterPoint (P_pt r) (u_tan r) (b_mit r) (F₁ r) (F₂ r) r_star w₁ w₂
      ∃ O_in : Set R3, IsOpen O_in ∧ y₀ ∈ O_in ∧
        (∀ y ∈ O_in, inner ℝ (y - P_pt r) (b_mit r) ≤ 0 → y ∈ Y_big) := by
    intro r hr w₁ w₂ hw₁ hw₂ y₀
    let rp : ℕ := (r + M - 1) % M
    have hrp : rp < M := Nat.mod_lt _ hM_pos
    have hrp_next : (rp + 1) % M = r := hNext_prev r hr
    have hPrp1 : P_pt (rp + 1) = P_pt r := by
      rw [← hP_mod (rp + 1), hrp_next]
    have hRegSplit : (rp = 0 ∨ 7 ≤ rp) ∨ (1 ≤ rp ∧ rp ≤ 6) := by omega
    rcases hRegSplit with hRegU | ⟨hrp1, hrp6⟩
    · have hLrp_pos : 0 < L_len rp := lt_of_lt_of_le hL_min_pos (hEdge_k rp hrp).1
      obtain ⟨_, h11, h22, h1u, h2u, h21, _, _⟩ := hFrameInners (hF_frame rp hrp)
      have h12 : inner ℝ (F₁ rp) (F₂ rp) = 0 := (hF_frame rp hrp).2.2.2.2.2.1
      have hu1 : inner ℝ (u_tan rp) (F₁ rp) = 0 := (hF_frame rp hrp).2.2.2.1
      have hu2 : inner ℝ (u_tan rp) (F₂ rp) = 0 := (hF_frame rp hrp).2.2.2.2.1
      obtain ⟨_, _, _, _, _, hHexCov⟩ :=
        hUntwist (P_pt rp) (P_pt (rp + 1)) (u_tan rp) (b_mit rp) (b_mit ((rp + 1) % M))
          (F₁ rp) (F₂ rp) (L_len rp) β_min r_star
          (hF_frame rp hrp) hLrp_pos hβ_min_pos hr_pos (hEdge_k rp hrp).2.2
          (hMit_k rp hrp).2.2.1 (hMit_k rp hrp).2.2.2
          (hMitNext_ge rp hrp) (hMitNext_norm rp) (hr_le_L rp hrp)
      have hy₀_rp : y₀ = miterPoint (P_pt r) (u_tan rp) (b_mit r) (F₁ rp) (F₂ rp) r_star w₁ w₂ := by
        have hSeam := hF_seam rp hrp hRegU (P_pt r) r_star w₁ w₂
        rw [hrp_next] at hSeam
        exact hSeam.symm
      let b₀ : R3 := b_mit rp
      let O_in : Set R3 :=
        {y : R3 | 0 < inner ℝ (y - P_pt rp) b₀} ∩
        {y : R3 | |inner ℝ (y - P_pt rp) (F₁ rp)| < r_star} ∩
        {y : R3 | |inner ℝ (y - P_pt rp) (F₂ rp)| < r_star}
      have hOpenIn : IsOpen O_in :=
        ((isOpen_lt continuous_const (hContInner _ _)).inter
          (isOpen_lt (hContInner _ _).abs continuous_const)).inter
          (isOpen_lt (hContInner _ _).abs continuous_const)
      let v : R3 := (r_star * w₁) • F₁ rp + (r_star * w₂) • F₂ rp
      let c : ℝ := inner ℝ v (b_mit r) / inner ℝ (u_tan rp) (b_mit r)
      have hy₀_sub_rp : y₀ - P_pt rp = v + (L_len rp - c) • u_tan rp := by
        have h1 : y₀ - P_pt r = v - c • u_tan rp := by
          rw [hy₀_rp]; dsimp only [miterPoint, v, c]; abel
        have h2 : P_pt r - P_pt rp = (L_len rp) • u_tan rp := by
          rw [← hPrp1]; exact (hEdge_k rp hrp).2.2
        calc y₀ - P_pt rp = (y₀ - P_pt r) + (P_pt r - P_pt rp) := by abel
          _ = (v - c • u_tan rp) + (L_len rp) • u_tan rp := by rw [h1, h2]
          _ = v + (L_len rp - c) • u_tan rp := by rw [sub_smul]; abel
      have hy₀_in : y₀ ∈ O_in := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · have hFr := hF_frame rp hrp
          have hv_norm : ‖v‖ ≤ 2 * r_star := by
            have habs1 : |r_star * w₁| = r_star * |w₁| := by rw [abs_mul, abs_of_pos hr_pos]
            have habs2 : |r_star * w₂| = r_star * |w₂| := by rw [abs_mul, abs_of_pos hr_pos]
            calc ‖v‖ ≤ ‖(r_star * w₁) • F₁ rp‖ + ‖(r_star * w₂) • F₂ rp‖ := norm_add_le _ _
              _ = |r_star * w₁| * ‖F₁ rp‖ + |r_star * w₂| * ‖F₂ rp‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
              _ = r_star * |w₁| + r_star * |w₂| := by
                  rw [hFr.2.1, hFr.2.2.1, mul_one, mul_one, habs1, habs2]
              _ ≤ 2 * r_star := by nlinarith
          have hub1_ge : β_min ≤ inner ℝ (u_tan rp) (b_mit r) := by
            rw [← hrp_next]; exact hMitNext_ge rp hrp
          have hub1_pos : 0 < inner ℝ (u_tan rp) (b_mit r) := lt_of_lt_of_le hβ_min_pos hub1_ge
          have hvb1_abs : |inner ℝ v (b_mit r)| ≤ 4 * r_star := by
            calc |inner ℝ v (b_mit r)| ≤ ‖v‖ * ‖b_mit r‖ := abs_real_inner_le_norm _ _
              _ ≤ (2 * r_star) * 2 :=
                  mul_le_mul hv_norm (hMit_k r hr).2.2.2 (norm_nonneg _) (by linarith)
              _ = 4 * r_star := by ring
          have hc_abs : |c| ≤ L_len rp / 4 := by
            dsimp only [c]
            rw [abs_div, abs_of_pos hub1_pos, div_le_iff₀ hub1_pos]
            have h1 : 4 * r_star ≤ (L_len rp / 4) * β_min := by linarith [hr_le_L rp hrp]
            have h2 : (L_len rp / 4) * β_min ≤ (L_len rp / 4) * inner ℝ (u_tan rp) (b_mit r) :=
              mul_le_mul_of_nonneg_left hub1_ge (by linarith)
            linarith
          have hc_hi : c ≤ L_len rp / 4 := (abs_le.mp hc_abs).2
          have hvb0_ge : -(L_len rp * β_min / 4) ≤ inner ℝ v b₀ := by
            have h1 : -|inner ℝ v b₀| ≤ inner ℝ v b₀ := neg_abs_le _
            have h2 : |inner ℝ v b₀| ≤ ‖v‖ * ‖b₀‖ := abs_real_inner_le_norm _ _
            have h3 : ‖v‖ * ‖b₀‖ ≤ (2 * r_star) * 2 :=
              mul_le_mul hv_norm (hMit_k rp hrp).2.2.2 (norm_nonneg _) (by linarith)
            linarith [hr_le_L rp hrp]
          change 0 < inner ℝ (y₀ - P_pt rp) b₀
          rw [hy₀_sub_rp, inner_add_left, real_inner_smul_left]
          have hcoef_pos : 0 ≤ L_len rp - c := by linarith
          have hmul_ge : (3 / 4 : ℝ) * L_len rp * β_min ≤
              (L_len rp - c) * inner ℝ (u_tan rp) b₀ := by
            calc (3 / 4 : ℝ) * L_len rp * β_min
                ≤ (L_len rp - c) * β_min :=
                  mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hβ_min_pos)
              _ ≤ (L_len rp - c) * inner ℝ (u_tan rp) b₀ :=
                  mul_le_mul_of_nonneg_left (hMit_k rp hrp).2.2.1 hcoef_pos
          have hLB_pos : 0 < L_len rp * β_min := mul_pos hLrp_pos hβ_min_pos
          linarith
        · change |inner ℝ (y₀ - P_pt rp) (F₁ rp)| < r_star
          have hIn1 : inner ℝ (y₀ - P_pt rp) (F₁ rp) = r_star * w₁ := by
            rw [hy₀_sub_rp]
            dsimp only [v]
            simp only [inner_add_left, real_inner_smul_left, h11, h21, hu1]
            ring
          rw [hIn1, abs_mul, abs_of_pos hr_pos]
          nlinarith
        · change |inner ℝ (y₀ - P_pt rp) (F₂ rp)| < r_star
          have hIn2 : inner ℝ (y₀ - P_pt rp) (F₂ rp) = r_star * w₂ := by
            rw [hy₀_sub_rp]
            dsimp only [v]
            simp only [inner_add_left, real_inner_smul_left, h12, h22, hu2]
            ring
          rw [hIn2, abs_mul, abs_of_pos hr_pos]
          nlinarith
      refine ⟨O_in, hOpenIn, hy₀_in, ?_⟩
      rintro y ⟨⟨hy_b0, hy_f1⟩, hy_f2⟩ hy_b1
      have hy_b1' : inner ℝ (y - P_pt (rp + 1)) (b_mit ((rp + 1) % M)) ≤ 0 := by
        rwa [hPrp1, hrp_next]
      obtain ⟨j', m', hy_tet⟩ :=
        hHexCov y (le_of_lt hy_b0) hy_b1' (le_of_lt hy_f1) (le_of_lt hy_f2)
      dsimp only at hy_tet
      rw [← hTgt_untwisted rp hrp hRegU j' m'] at hy_tet
      exact hInYbig hrp j' m' hy_tet
    · have hr_eq : r = rp + 1 := by
        have hlt : rp + 1 < M := by omega
        rw [← hrp_next, Nat.mod_eq_of_lt hlt]
      have hL0_pos : 0 < L_len 0 := lt_of_lt_of_le hL_min_pos (hEdge_k 0 hM_pos).1
      have hL0_ne : L_len 0 ≠ 0 := ne_of_gt hL0_pos
      have hL0_inv_pos : 0 < (L_len 0)⁻¹ := inv_pos.mpr hL0_pos
      have hu_rp : u_tan rp = u_tan 0 := (hEdge0 rp (by omega)).2
      have hu_r : u_tan r = u_tan 0 := (hEdge0 r (by omega)).2
      have hL_rp : L_len rp = L_len 0 := (hEdge0 rp (by omega)).1
      have hb_r : b_mit r = (2 : ℝ) • u_tan 0 := hMit0 r (by omega) (by omega)
      have hFr_rp : IsRightHandedONFrame (u_tan 0) (F₁ rp) (F₂ rp) := hu_rp ▸ hF_frame rp hrp
      have hFr_r : IsRightHandedONFrame (u_tan 0) (F₁ r) (F₂ r) := hu_r ▸ hF_frame r hr
      obtain ⟨huu, h11, h22, h1u, h2u, h21, _, _⟩ := hFrameInners hFr_rp
      have h12 : inner ℝ (F₁ rp) (F₂ rp) = 0 := hFr_rp.2.2.2.2.2.1
      have hu1 : inner ℝ (u_tan 0) (F₁ rp) = 0 := hFr_rp.2.2.2.1
      have hu2 : inner ℝ (u_tan 0) (F₂ rp) = 0 := hFr_rp.2.2.2.2.1
      obtain ⟨_, _, _, _, _, _, _, hMitEq_r⟩ := hFrameInners hFr_r
      obtain ⟨hcs, hcd, hsd, hF1_step, hF2_step⟩ := hHol rp hrp1 hrp6
      have hP_r : P_pt r = P_pt rp + (L_len 0) • u_tan 0 := by
        have hsub := (hEdge_k rp hrp).2.2
        rw [← hr_eq, hL_rp, hu_rp] at hsub
        calc P_pt r = P_pt rp + (P_pt r - P_pt rp) := by abel
          _ = P_pt rp + (L_len 0) • u_tan 0 := by rw [hsub]
      obtain ⟨_, _, _, _, _, ψ, hContΨ, _, hΨ1, _, hCovΨ⟩ :=
        twisted_slab_12tet_homeo_and_slice_inverse (P_pt rp) (u_tan 0) (F₁ rp) (F₂ rp)
          (L_len 0) r_star (cd rp) (sd rp) hFr_rp hL0_pos hr_pos hcs hcd hsd
      let t_fn : R3 → ℝ := fun y => (L_len 0)⁻¹ * inner ℝ (y - P_pt rp) (u_tan 0)
      let z_fn : R3 → ℝ × ℝ := fun y =>
        (r_star⁻¹ * inner ℝ (y - P_pt rp) (F₁ rp), r_star⁻¹ * inner ℝ (y - P_pt rp) (F₂ rp))
      let t_clamp : R3 → ℝ := fun y => min 1 (t_fn y)
      let g_in : R3 → ℝ × ℝ := fun y => ψ (t_clamp y, z_fn y)
      let U_lo : Set R3 := {y : R3 | 0 < t_fn y}
      have hCont_t : Continuous t_fn := continuous_const.mul (hContInner _ _)
      have hCont_z : Continuous z_fn :=
        (continuous_const.mul (hContInner _ _)).prodMk (continuous_const.mul (hContInner _ _))
      have hOpenUlo : IsOpen U_lo := isOpen_lt continuous_const hCont_t
      have hCont_pair : Continuous (fun y : R3 => (t_clamp y, z_fn y)) :=
        (continuous_const.min hCont_t).prodMk hCont_z
      have hMaps : Set.MapsTo (fun y : R3 => (t_clamp y, z_fn y)) U_lo
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
        intro y hy
        exact ⟨⟨le_min (by norm_num) (le_of_lt hy), min_le_left 1 (t_fn y)⟩, trivial⟩
      have hCont_g : ContinuousOn g_in U_lo :=
        hContΨ.comp hCont_pair.continuousOn hMaps
      let O_in : Set R3 := U_lo ∩ g_in ⁻¹' Q_open
      have hOpenIn : IsOpen O_in := hCont_g.isOpen_inter_preimage hOpenUlo hOpenQ
      have hy₀_sub : y₀ - P_pt rp = (L_len 0) • u_tan 0 +
          (r_star * (cd rp * w₁ - sd rp * w₂)) • F₁ rp +
          (r_star * (sd rp * w₁ + cd rp * w₂)) • F₂ rp := by
        have hy₀_eq : y₀ = P_pt r + (r_star * w₁) • F₁ r + (r_star * w₂) • F₂ r := by
          dsimp only [y₀]
          rw [hu_r, hb_r, hMitEq_r]
        rw [hy₀_eq, hP_r, hr_eq, hF1_step, hF2_step]
        simp only [smul_add, smul_smul, mul_neg]
        module
      have ht_y₀ : t_fn y₀ = 1 := by
        dsimp only [t_fn]
        rw [hy₀_sub]
        simp only [inner_add_left, real_inner_smul_left, huu, h1u, h2u]
        field_simp [hL0_ne]
        ring
      have hz_y₀ : z_fn y₀ = (cd rp * w₁ - sd rp * w₂, sd rp * w₁ + cd rp * w₂) := by
        dsimp only [z_fn]
        rw [hy₀_sub]
        ext <;> {
          simp only [inner_add_left, real_inner_smul_left, hu1, hu2, h11, h22, h12, h21]
          field_simp [hr_ne]
          ring
        }
      have hRot1 : cd rp * (z_fn y₀).1 + sd rp * (z_fn y₀).2 = w₁ := by
        rw [hz_y₀]
        calc cd rp * (cd rp * w₁ - sd rp * w₂) + sd rp * (sd rp * w₁ + cd rp * w₂)
            = ((cd rp) ^ 2 + (sd rp) ^ 2) * w₁ := by ring
          _ = w₁ := by rw [hcs, one_mul]
      have hRot2 : -sd rp * (z_fn y₀).1 + cd rp * (z_fn y₀).2 = w₂ := by
        rw [hz_y₀]
        calc -sd rp * (cd rp * w₁ - sd rp * w₂) + cd rp * (sd rp * w₁ + cd rp * w₂)
            = ((cd rp) ^ 2 + (sd rp) ^ 2) * w₂ := by ring
          _ = w₂ := by rw [hcs, one_mul]
      have hy₀_in : y₀ ∈ O_in := by
        refine ⟨show 0 < t_fn y₀ by rw [ht_y₀]; norm_num, ?_⟩
        change |((ψ (min 1 (t_fn y₀), z_fn y₀)).1)| < 1 ∧
               |((ψ (min 1 (t_fn y₀), z_fn y₀)).2)| < 1
        rw [ht_y₀, min_self, hΨ1 (z_fn y₀) (by rw [hRot1]; linarith) (by rw [hRot2]; linarith),
          hRot1, hRot2]
        exact ⟨by linarith, by linarith⟩
      refine ⟨O_in, hOpenIn, hy₀_in, ?_⟩
      rintro y ⟨hy_lo, hy_Q⟩ hy_b1
      rw [hb_r, hP_r, h2smul] at hy_b1
      have hdiff_le : inner ℝ (y - (P_pt rp + (L_len 0) • u_tan 0)) (u_tan 0) ≤ 0 := by linarith
      have hu0_le : inner ℝ (y - P_pt rp) (u_tan 0) ≤ L_len 0 := by
        have hEqSub : y - (P_pt rp + (L_len 0) • u_tan 0) =
            (y - P_pt rp) - (L_len 0) • u_tan 0 := by abel
        rw [hEqSub, inner_sub_left, real_inner_smul_left, huu, mul_one] at hdiff_le
        linarith
      have ht_le_one : t_fn y ≤ 1 := by
        dsimp only [t_fn]
        calc (L_len 0)⁻¹ * inner ℝ (y - P_pt rp) (u_tan 0)
            ≤ (L_len 0)⁻¹ * L_len 0 := mul_le_mul_of_nonneg_left hu0_le (le_of_lt hL0_inv_pos)
          _ = 1 := inv_mul_cancel₀ hL0_ne
      have hclamp_eq : t_clamp y = t_fn y := min_eq_right ht_le_one
      have hy_Q' : |(ψ (t_fn y, z_fn y)).1| < 1 ∧ |(ψ (t_fn y, z_fn y)).2| < 1 := by
        simpa only [g_in, Q_open, Set.mem_preimage, Set.mem_ofPred_eq, hclamp_eq] using hy_Q
      obtain ⟨j', m', hy_tet⟩ :=
        hCovΨ y (le_of_lt hy_lo) ht_le_one (le_of_lt hy_Q'.1) (le_of_lt hy_Q'.2)
      dsimp only at hy_tet
      rw [← hTgt_twisted rp hrp1 hrp6 j' m'] at hy_tet
      exact hInYbig hrp j' m' hy_tet
  
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · 
    rintro ⟨k, j, m⟩ hidx
    exact (hPrismAll k ((hMemIdx (k, j, m)).mp hidx)).1 j m
  · 
    rintro ⟨k, j, m⟩ hidx y hy
    have hk : k < M := (hMemIdx (k, j, m)).mp hidx
    obtain ⟨p, hp_seg, hp_dist⟩ := (hPrismAll k hk).2.1 j m y hy
    exact hTubU k hk p hp_seg y (lt_of_le_of_lt hp_dist h8r_lt_U)
  · 
    intro i j hij idx₁ idx₂
    have hmem₁ : idx₁ ∈ allPrismIndices M := List.getElem_mem _
    have hmem₂ : idx₂ ∈ allPrismIndices M := List.getElem_mem _
    have hIdxNe : idx₁ ≠ idx₂ := by
      intro hEq
      have hval : i.val = j.val := (hNodupIdx.getElem_inj_iff).mp hEq
      exact hij (Fin.ext hval)
    rcases hEq₁ : idx₁ with ⟨k₁, j₁, m₁⟩
    rcases hEq₂ : idx₂ with ⟨k₂, j₂, m₂⟩
    rw [hEq₁] at hmem₁ hIdxNe
    rw [hEq₂] at hmem₂ hIdxNe
    dsimp only
    have hk₁ : k₁ < M := (hMemIdx (k₁, j₁, m₁)).mp hmem₁
    have hk₂ : k₂ < M := (hMemIdx (k₂, j₂, m₂)).mp hmem₂
    rw [Set.disjoint_left]
    intro y hy₁_int hy₂_int
    have hy₁ : y ∈ polyCellSet (tetCell (tgtTet k₁ j₁ m₁)) := interior_subset hy₁_int
    have hy₂ : y ∈ polyCellSet (tetCell (tgtTet k₂ j₂ m₂)) := interior_subset hy₂_int
    by_cases hk_eq : k₁ = k₂
    · subst hk_eq
      have hjm_ne : (j₁, m₁) ≠ (j₂, m₂) := by
        intro hEq
        injection hEq with hj_eq hm_eq
        exact hIdxNe (by rw [hj_eq, hm_eq])
      obtain ⟨hDet, _, _, _, hSame⟩ := hPrismAll k₁ hk₁
      have hx_eq : tetAffineMap (tgtTet k₁ j₁ m₁) (stdPrismTet j₁ m₁) y =
          tetAffineMap (tgtTet k₁ j₂ m₂) (stdPrismTet j₂ m₂) y :=
        hSame j₁ m₁ j₂ m₂ y hy₁ hy₂
      let x := tetAffineMap (tgtTet k₁ j₁ m₁) (stdPrismTet j₁ m₁) y
      obtain ⟨hIntB₁, hFacB₁, _⟩ := hTetGen (tgtTet k₁ j₁ m₁) (hDet j₁ m₁)
      obtain ⟨hIntB₂, hFacB₂, _⟩ := hTetGen (tgtTet k₁ j₂ m₂) (hDet j₂ m₂)
      obtain ⟨hb1_0, hb1_1, hb1_2, hb1_3⟩ := hIntB₁ y hy₁_int
      obtain ⟨hb2_0, hb2_1, hb2_2, hb2_3⟩ := hIntB₂ y hy₂_int
      obtain ⟨he1_0, he1_1, he1_2, he1_3, _⟩ := hFacB₁ j₁ m₁ (stdPrismTet j₁ m₁) y
      obtain ⟨he2_0, he2_1, he2_2, he2_3, _⟩ := hFacB₂ j₂ m₂ (stdPrismTet j₂ m₂) y
      change tetBary0 (stdPrismTet j₁ m₁) x = _ at he1_0
      change tetBary1 (stdPrismTet j₁ m₁) x = _ at he1_1
      change tetBary2 (stdPrismTet j₁ m₁) x = _ at he1_2
      change tetBary3 (stdPrismTet j₁ m₁) x = _ at he1_3
      rw [← hx_eq] at he2_0 he2_1 he2_2 he2_3
      exact hStdDisj j₁ j₂ m₁ m₂ x hjm_ne
        (he1_0 ▸ hb1_0) (he1_1 ▸ hb1_1) (he1_2 ▸ hb1_2) (he1_3 ▸ hb1_3)
        (he2_0 ▸ hb2_0) (he2_1 ▸ hb2_1) (he2_2 ▸ hb2_2) (he2_3 ▸ hb2_3)
    · by_cases h12 : (k₁ + 1) % M = k₂
      · have hhi := ((hPrismAll k₁ hk₁).2.2.2.1 j₁ m₁ y hy₁_int).2
        have hlo := ((hPrismAll k₂ hk₂).2.2.2.1 j₂ m₂ y hy₂_int).1
        rw [h12] at hhi
        linarith
      · by_cases h21 : (k₂ + 1) % M = k₁
        · have hhi := ((hPrismAll k₂ hk₂).2.2.2.1 j₂ m₂ y hy₂_int).2
          have hlo := ((hPrismAll k₁ hk₁).2.2.2.1 j₁ m₁ y hy₁_int).1
          rw [h21] at hhi
          linarith
        · exact hNonAdjEmpty hk₁ hk₂ hk_eq h12 h21 j₁ j₂ m₁ m₂ y hy₁ hy₂
  · 
    rintro ⟨k₁, j₁, m₁⟩ hidx₁ ⟨k₂, j₂, m₂⟩ hidx₂ y hy₁ hy₂
    have hk₁ : k₁ < M := (hMemIdx (k₁, j₁, m₁)).mp hidx₁
    have hk₂ : k₂ < M := (hMemIdx (k₂, j₂, m₂)).mp hidx₂
    by_cases hk_eq : k₁ = k₂
    · subst hk_eq
      obtain ⟨hDet, _, hCell, _, hSame⟩ := hPrismAll k₁ hk₁
      let x := tetAffineMap (tgtTet k₁ j₁ m₁) (stdPrismTet j₁ m₁) y
      have hx_eq : x = tetAffineMap (tgtTet k₁ j₂ m₂) (stdPrismTet j₂ m₂) y :=
        hSame j₁ m₁ j₂ m₂ y hy₁ hy₂
      have hx_mem1 : x ∈ polyCellSet (tetCell (stdPrismTet j₁ m₁)) := (hCell j₁ m₁ y hy₁).1
      have hx_mem2 : x ∈ polyCellSet (tetCell (stdPrismTet j₂ m₂)) :=
        hx_eq.symm ▸ (hCell j₂ m₂ y hy₂).1
      have hFac₁ :=
        ((hTetGen (tgtTet k₁ j₁ m₁) (hDet j₁ m₁)).2.1 j₁ m₁ (domTet M k₁ j₁ m₁) y).2.2.2.2
      have hFac₂ :=
        ((hTetGen (tgtTet k₁ j₂ m₂) (hDet j₂ m₂)).2.1 j₂ m₂ (domTet M k₁ j₂ m₂) y).2.2.2.2
      change tetAffineMap (stdPrismTet j₁ m₁) (domTet M k₁ j₁ m₁) x = _ at hFac₁
      rw [← hx_eq] at hFac₂
      rw [← hFac₁, ← hFac₂]
      exact (hDomSeam M k₁ hM10 hk₁).1 j₁ j₂ m₁ m₂ x hx_mem1 hx_mem2
    · by_cases h12 : (k₁ + 1) % M = k₂
      · subst h12
        exact hAdjOverlap k₁ hk₁ j₁ j₂ m₁ m₂ y hy₁ hy₂
      · by_cases h21 : (k₂ + 1) % M = k₁
        · subst h21
          exact (hAdjOverlap k₂ hk₂ j₂ j₁ m₂ m₁ y hy₂ hy₁).symm
        · exact False.elim (hNonAdjEmpty hk₁ hk₂ hk_eq h12 h21 j₁ j₂ m₁ m₂ y hy₁ hy₂)
  · 
    rintro ⟨k, j, m⟩ hidx y₀ hy₀_trunc
    have hk : k < M := (hMemIdx (k, j, m)).mp hidx
    have hy₀_tet : y₀ ∈ polyCellSet (tetCell (tgtTet k j m)) :=
      fun p hp => hy₀_trunc p (List.mem_append_left _ hp)
    obtain ⟨hDet_k, _, hCell_k, _, _⟩ := hPrismAll k hk
    obtain ⟨_, hw0, hw1, _, _⟩ :=
      (hTetGen (tgtTet k j m) (hDet_k j m)).2.2 j m y₀ hy₀_trunc
    let x₀ := tetAffineMap (tgtTet k j m) (stdPrismTet j m) y₀
    change |x₀ 0| ≤ 2 / 3 at hw0
    change |x₀ 1| ≤ 2 / 3 at hw1
    obtain ⟨_, hb0_nonneg, hb1_nonpos, hb0_iff, hb1_iff⟩ := hCell_k j m y₀ hy₀_tet
    rcases eq_or_lt_of_le hb0_nonneg with hb0_zero | hb0_pos
    · 
      obtain ⟨_, hy₀_eq⟩ := hb0_iff.mp hb0_zero.symm
      obtain ⟨O_out, hOpenOut, hy₀_out, hSubOut⟩ := hSeamOut k hk (x₀ 0) (x₀ 1) hw0 hw1
      obtain ⟨O_in, hOpenIn, hy₀_in, hSubIn⟩ := hSeamIn k hk (x₀ 0) (x₀ 1) hw0 hw1
      rw [← hy₀_eq] at hy₀_out hy₀_in
      refine interior_maximal ?_ (hOpenIn.inter hOpenOut) ⟨hy₀_in, hy₀_out⟩
      rintro y ⟨hy_in, hy_out⟩
      rcases le_total (inner ℝ (y - P_pt k) (b_mit k)) 0 with hle | hge
      · exact hSubIn y hy_in hle
      · exact hSubOut y hy_out hge
    · rcases lt_or_eq_of_le hb1_nonpos with hb1_neg | hb1_zero
      · 
        have hRegSplit : (k = 0 ∨ 7 ≤ k) ∨ (1 ≤ k ∧ k ≤ 6) := by omega
        rcases hRegSplit with hRegU | ⟨hk1, hk6⟩
        · have hLk_pos : 0 < L_len k := lt_of_lt_of_le hL_min_pos (hEdge_k k hk).1
          obtain ⟨_, _, hCellU, _, _, hHexCov⟩ :=
            hUntwist (P_pt k) (P_pt (k + 1)) (u_tan k) (b_mit k) (b_mit ((k + 1) % M))
              (F₁ k) (F₂ k) (L_len k) β_min r_star
              (hF_frame k hk) hLk_pos hβ_min_pos hr_pos (hEdge_k k hk).2.2
              (hMit_k k hk).2.2.1 (hMit_k k hk).2.2.2
              (hMitNext_ge k hk) (hMitNext_norm k) (hr_le_L k hk)
          have hy₀_U : y₀ ∈ polyCellSet (tetCell
              (prism12Tet (P_pt k)
                (fun r => miterPoint (P_pt k) (u_tan k) (b_mit k) (F₁ k) (F₂ k)
                  r_star (stdCorner2 r).1 (stdCorner2 r).2)
                (P_pt (k + 1))
                (fun r => miterPoint (P_pt (k + 1)) (u_tan k) (b_mit ((k + 1) % M)) (F₁ k) (F₂ k)
                  r_star (stdCorner2 r).1 (stdCorner2 r).2) j m)) := by
            rwa [← hTgt_untwisted k hk hRegU j m]
          obtain ⟨_, hf1_eq, hf2_eq, _, _, _, _⟩ := hCellU j m y₀ hy₀_U
          dsimp only at hf1_eq hf2_eq
          rw [← hTgt_untwisted k hk hRegU j m] at hf1_eq hf2_eq
          change inner ℝ (y₀ - P_pt k) (F₁ k) = r_star * x₀ 0 at hf1_eq
          change inner ℝ (y₀ - P_pt k) (F₂ k) = r_star * x₀ 1 at hf2_eq
          let O_k : Set R3 :=
            {y : R3 | 0 < inner ℝ (y - P_pt k) (b_mit k)} ∩
            {y : R3 | inner ℝ (y - P_pt (k + 1)) (b_mit ((k + 1) % M)) < 0} ∩
            {y : R3 | |inner ℝ (y - P_pt k) (F₁ k)| < r_star} ∩
            {y : R3 | |inner ℝ (y - P_pt k) (F₂ k)| < r_star}
          have hOpenOk : IsOpen O_k :=
            (((isOpen_lt continuous_const (hContInner _ _)).inter
              (isOpen_lt (hContInner _ _) continuous_const)).inter
              (isOpen_lt (hContInner _ _).abs continuous_const)).inter
              (isOpen_lt (hContInner _ _).abs continuous_const)
          have hy₀_Ok : y₀ ∈ O_k := by
            refine ⟨⟨⟨hb0_pos, ?_⟩, ?_⟩, ?_⟩
            · change inner ℝ (y₀ - P_pt (k + 1)) (b_mit ((k + 1) % M)) < 0
              rwa [← hP_mod (k + 1)]
            · change |inner ℝ (y₀ - P_pt k) (F₁ k)| < r_star
              rw [hf1_eq, abs_mul, abs_of_pos hr_pos]; nlinarith
            · change |inner ℝ (y₀ - P_pt k) (F₂ k)| < r_star
              rw [hf2_eq, abs_mul, abs_of_pos hr_pos]; nlinarith
          refine interior_maximal ?_ hOpenOk hy₀_Ok
          rintro y ⟨⟨⟨hy_b0, hy_b1⟩, hy_f1⟩, hy_f2⟩
          obtain ⟨j', m', hy_tet⟩ :=
            hHexCov y (le_of_lt hy_b0) (le_of_lt hy_b1) (le_of_lt hy_f1) (le_of_lt hy_f2)
          dsimp only at hy_tet
          rw [← hTgt_untwisted k hk hRegU j' m'] at hy_tet
          exact hInYbig hk j' m' hy_tet
        · have hk1_lt : k + 1 < M := by omega
          have hk1_mod : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt hk1_lt
          have hL0_pos : 0 < L_len 0 := lt_of_lt_of_le hL_min_pos (hEdge_k 0 hM_pos).1
          have hL0_ne : L_len 0 ≠ 0 := ne_of_gt hL0_pos
          have hL0_inv_pos : 0 < (L_len 0)⁻¹ := inv_pos.mpr hL0_pos
          have hu_k : u_tan k = u_tan 0 := (hEdge0 k (by omega)).2
          have hL_k : L_len k = L_len 0 := (hEdge0 k (by omega)).1
          have hb_k : b_mit k = (2 : ℝ) • u_tan 0 := hMit0 k hk1 (by omega)
          have hb_k1 : b_mit (k + 1) = (2 : ℝ) • u_tan 0 := hMit0 (k + 1) (by omega) (by omega)
          have hFr_k : IsRightHandedONFrame (u_tan 0) (F₁ k) (F₂ k) := hu_k ▸ hF_frame k hk
          obtain ⟨huu, _, _, _, _, _, _, _⟩ := hFrameInners hFr_k
          obtain ⟨hcs, hcd, hsd, _, _⟩ := hHol k hk1 hk6
          have hP_k1 : P_pt (k + 1) = P_pt k + (L_len 0) • u_tan 0 := by
            have hsub := (hEdge_k k hk).2.2
            rw [hL_k, hu_k] at hsub
            calc P_pt (k + 1) = P_pt k + (P_pt (k + 1) - P_pt k) := by abel
              _ = P_pt k + (L_len 0) • u_tan 0 := by rw [hsub]
          obtain ⟨_, _, hCellT, _, _, ψ, hContΨ, _, _, hΨInv, hCovΨ⟩ :=
            twisted_slab_12tet_homeo_and_slice_inverse (P_pt k) (u_tan 0) (F₁ k) (F₂ k)
              (L_len 0) r_star (cd k) (sd k) hFr_k hL0_pos hr_pos hcs hcd hsd
          have hy₀_T : y₀ ∈ polyCellSet (tetCell
              (twistPrismTet (P_pt k) (u_tan 0) (F₁ k) (F₂ k) (L_len 0)
                r_star (cd k) (sd k) j m)) := by
            rwa [← hTgt_twisted k hk1 hk6 j m]
          have hLong := (hCellT j m y₀ hy₀_T).2.1
          have hInvEq := hΨInv j m y₀ hy₀_T
          dsimp only at hLong hInvEq
          rw [← hTgt_twisted k hk1 hk6 j m] at hLong hInvEq
          change inner ℝ (y₀ - P_pt k) (u_tan 0) = L_len 0 * x₀ 2 at hLong
          change ψ (x₀ 2, (r_star⁻¹ * inner ℝ (y₀ - P_pt k) (F₁ k),
            r_star⁻¹ * inner ℝ (y₀ - P_pt k) (F₂ k))) = (x₀ 0, x₀ 1) at hInvEq
          let t_fn : R3 → ℝ := fun y => (L_len 0)⁻¹ * inner ℝ (y - P_pt k) (u_tan 0)
          let z_fn : R3 → ℝ × ℝ := fun y =>
            (r_star⁻¹ * inner ℝ (y - P_pt k) (F₁ k), r_star⁻¹ * inner ℝ (y - P_pt k) (F₂ k))
          let g_mid : R3 → ℝ × ℝ := fun y => ψ (t_fn y, z_fn y)
          let S_open : Set R3 := {y : R3 | 0 < t_fn y} ∩ {y : R3 | t_fn y < 1}
          have hCont_t : Continuous t_fn := continuous_const.mul (hContInner _ _)
          have hCont_z : Continuous z_fn :=
            (continuous_const.mul (hContInner _ _)).prodMk (continuous_const.mul (hContInner _ _))
          have hOpenS : IsOpen S_open :=
            (isOpen_lt continuous_const hCont_t).inter (isOpen_lt hCont_t continuous_const)
          have hMaps : Set.MapsTo (fun y : R3 => (t_fn y, z_fn y)) S_open
              (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
            rintro y ⟨hy0, hy1⟩
            exact ⟨⟨le_of_lt hy0, le_of_lt hy1⟩, trivial⟩
          have hCont_g : ContinuousOn g_mid S_open :=
            hContΨ.comp (hCont_t.prodMk hCont_z).continuousOn hMaps
          let O_k : Set R3 := S_open ∩ g_mid ⁻¹' Q_open
          have hOpenOk : IsOpen O_k := hCont_g.isOpen_inter_preimage hOpenS hOpenQ
          have ht_y₀_eq : t_fn y₀ = x₀ 2 := by
            dsimp only [t_fn]
            rw [hLong, ← mul_assoc, inv_mul_cancel₀ hL0_ne, one_mul]
          have ht_y₀_pos : 0 < t_fn y₀ := by
            rw [hb_k, h2smul] at hb0_pos
            exact mul_pos hL0_inv_pos (by linarith)
          have ht_y₀_lt1 : t_fn y₀ < 1 := by
            rw [hk1_mod, hb_k1, hP_k1, h2smul] at hb1_neg
            have hdiff_lt : inner ℝ (y₀ - (P_pt k + (L_len 0) • u_tan 0)) (u_tan 0) < 0 := by
              linarith
            have hEqSub : y₀ - (P_pt k + (L_len 0) • u_tan 0) =
                (y₀ - P_pt k) - (L_len 0) • u_tan 0 := by abel
            rw [hEqSub, inner_sub_left, real_inner_smul_left, huu, mul_one] at hdiff_lt
            dsimp only [t_fn]
            calc (L_len 0)⁻¹ * inner ℝ (y₀ - P_pt k) (u_tan 0)
                < (L_len 0)⁻¹ * L_len 0 := mul_lt_mul_of_pos_left (by linarith) hL0_inv_pos
              _ = 1 := inv_mul_cancel₀ hL0_ne
          have hy₀_Ok : y₀ ∈ O_k := by
            refine ⟨⟨ht_y₀_pos, ht_y₀_lt1⟩, ?_⟩
            change |((ψ (t_fn y₀, z_fn y₀)).1)| < 1 ∧ |((ψ (t_fn y₀, z_fn y₀)).2)| < 1
            rw [ht_y₀_eq, hInvEq]
            exact ⟨by linarith, by linarith⟩
          refine interior_maximal ?_ hOpenOk hy₀_Ok
          rintro y ⟨⟨hy0, hy1⟩, hy_Q⟩
          obtain ⟨j', m', hy_tet⟩ :=
            hCovΨ y (le_of_lt hy0) (le_of_lt hy1) (le_of_lt hy_Q.1) (le_of_lt hy_Q.2)
          dsimp only at hy_tet
          rw [← hTgt_twisted k hk1 hk6 j' m'] at hy_tet
          exact hInYbig hk j' m' hy_tet
      · 
        let kn : ℕ := (k + 1) % M
        have hkn : kn < M := Nat.mod_lt _ hM_pos
        obtain ⟨_, hy₀_eq⟩ := hb1_iff.mp hb1_zero
        obtain ⟨O_out, hOpenOut, hy₀_out, hSubOut⟩ := hSeamOut kn hkn (x₀ 0) (x₀ 1) hw0 hw1
        obtain ⟨O_in, hOpenIn, hy₀_in, hSubIn⟩ := hSeamIn kn hkn (x₀ 0) (x₀ 1) hw0 hw1
        rw [← hy₀_eq] at hy₀_out hy₀_in
        refine interior_maximal ?_ (hOpenIn.inter hOpenOut) ⟨hy₀_in, hy₀_out⟩
        rintro y ⟨hy_in, hy_out⟩
        rcases le_total (inner ℝ (y - P_pt kn) (b_mit kn)) 0 with hle | hge
        · exact hSubIn y hy_in hle
        · exact hSubOut y hy_out hge


theorem simplicial_tet_bijection_pl_homeo {ι : Type} (L : List ι) (domT tgtT : ι → Tet3)
    (hL_ne : L ≠ [])
    (hDet : ∀ a ∈ L, 0 < tetDet (domT a) ∧ 0 < tetDet (tgtT a))
    (X_big Y_big X_one X_half : Set R3) (mOf : ι → Fin 3)
    (hPartDomBig : IsPolyCellPartition X_big (L.map (fun a => tetCell (domT a))))
    (hPartTgtBig : IsPolyCellPartition Y_big (L.map (fun a => tetCell (tgtT a))))
    (hPartDomOne : IsPolyCellPartition X_one (L.map (fun a => truncTetCell (domT a) (mOf a) (2 / 3))))
    (hPartDomHalf : IsPolyCellPartition X_half (L.map (fun a => truncTetCell (domT a) (mOf a) (1 / 3))))
    (hDomOverlap : ∀ a ∈ L, ∀ b ∈ L, ∀ x : R3,
      x ∈ polyCellSet (tetCell (domT a)) →
      x ∈ polyCellSet (tetCell (domT b)) →
      tetAffineMap (domT a) (tgtT a) x = tetAffineMap (domT b) (tgtT b) x)
    (hTgtOverlap : ∀ a ∈ L, ∀ b ∈ L, ∀ y : R3,
      y ∈ polyCellSet (tetCell (tgtT a)) →
      y ∈ polyCellSet (tetCell (tgtT b)) →
      tetAffineMap (tgtT a) (domT a) y = tetAffineMap (tgtT b) (domT b) y) :
    ∃ (Ψ Ψ_inv : R3 → R3),
      (∀ a ∈ L, Set.EqOn Ψ (tetAffineMap (domT a) (tgtT a)) (polyCellSet (tetCell (domT a)))) ∧
      (∀ a ∈ L, Set.EqOn Ψ_inv (tetAffineMap (tgtT a) (domT a)) (polyCellSet (tetCell (tgtT a)))) ∧
      IsPLHomeoOn X_big Y_big Ψ Ψ_inv ∧
      Y_big = Ψ '' X_big ∧
      IsPLHomeoOn X_one (Ψ '' X_one) Ψ Ψ_inv ∧
      IsPolyCellPartition (Ψ '' X_one) (L.map (fun a => truncTetCell (tgtT a) (mOf a) (2 / 3))) ∧
      IsPolyCellPartition (Ψ '' X_half) (L.map (fun a => truncTetCell (tgtT a) (mOf a) (1 / 3))) :=
by
  classical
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
  have hSmulApp : ∀ (r : ℝ) (a : R3) (i : Fin 3), (r • a) i = r * a i := fun _ _ _ => rfl
  have hCramer : ∀ T : Tet3,
      let e₁ := T.2.1 - T.1
      let e₂ := T.2.2.1 - T.1
      let e₃ := T.2.2.2 - T.1
      inner ℝ (tetNormal1 T) e₁ = tetDet T ∧
      inner ℝ (tetNormal2 T) e₁ = 0 ∧
      inner ℝ (tetNormal3 T) e₁ = 0 ∧
      inner ℝ (tetNormal1 T) e₂ = 0 ∧
      inner ℝ (tetNormal2 T) e₂ = tetDet T ∧
      inner ℝ (tetNormal3 T) e₂ = 0 ∧
      inner ℝ (tetNormal1 T) e₃ = 0 ∧
      inner ℝ (tetNormal2 T) e₃ = 0 ∧
      inner ℝ (tetNormal3 T) e₃ = tetDet T := by
    intro T
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
      simp only [hInnerEq, tetNormal1, tetNormal2, tetNormal3, crossR3, tetDet, det3Vec,
        hMk0, hMk1, hMk2, hSubApp]
      ring
    }
  have hCramerVec : ∀ (T : Tet3) (u : R3),
      inner ℝ (tetNormal1 T) u • (T.2.1 - T.1) +
      inner ℝ (tetNormal2 T) u • (T.2.2.1 - T.1) +
      inner ℝ (tetNormal3 T) u • (T.2.2.2 - T.1) =
      tetDet T • u := by
    intro T u
    ext i
    fin_cases i
    · change (inner ℝ (tetNormal1 T) u • (T.2.1 - T.1) +
        inner ℝ (tetNormal2 T) u • (T.2.2.1 - T.1) +
        inner ℝ (tetNormal3 T) u • (T.2.2.2 - T.1)) 0 = (tetDet T • u) 0
      simp only [hAddApp, hSubApp, hSmulApp, hInnerEq, tetNormal1, tetNormal2, tetNormal3,
        crossR3, tetDet, det3Vec, hMk0, hMk1, hMk2]
      ring
    · change (inner ℝ (tetNormal1 T) u • (T.2.1 - T.1) +
        inner ℝ (tetNormal2 T) u • (T.2.2.1 - T.1) +
        inner ℝ (tetNormal3 T) u • (T.2.2.2 - T.1)) 1 = (tetDet T • u) 1
      simp only [hAddApp, hSubApp, hSmulApp, hInnerEq, tetNormal1, tetNormal2, tetNormal3,
        crossR3, tetDet, det3Vec, hMk0, hMk1, hMk2]
      ring
    · change (inner ℝ (tetNormal1 T) u • (T.2.1 - T.1) +
        inner ℝ (tetNormal2 T) u • (T.2.2.1 - T.1) +
        inner ℝ (tetNormal3 T) u • (T.2.2.2 - T.1)) 2 = (tetDet T • u) 2
      simp only [hAddApp, hSubApp, hSmulApp, hInnerEq, tetNormal1, tetNormal2, tetNormal3,
        crossR3, tetDet, det3Vec, hMk0, hMk1, hMk2]
      ring
  have hAffEval : ∀ (T S : Tet3) (x : R3),
      tetAffineMap T S x =
        S.1 +
        tetBary1 T x • (S.2.1 - S.1) +
        tetBary2 T x • (S.2.2.1 - S.1) +
        tetBary3 T x • (S.2.2.2 - S.1) := by
    intro T S x
    have hLinDiff : tetLinearPart T S x - tetLinearPart T S T.1 =
        tetLinearPart T S (x - T.1) := (LinearMap.map_sub (tetLinearPart T S) x T.1).symm
    calc tetAffineMap T S x
        = tetLinearPart T S x + (S.1 - tetLinearPart T S T.1) := rfl
      _ = S.1 + (tetLinearPart T S x - tetLinearPart T S T.1) := by abel
      _ = S.1 + tetLinearPart T S (x - T.1) := by rw [hLinDiff]
      _ = S.1 + (tetBary1 T x • (S.2.1 - S.1) +
                 tetBary2 T x • (S.2.2.1 - S.1) +
                 tetBary3 T x • (S.2.2.2 - S.1)) := rfl
      _ = S.1 + tetBary1 T x • (S.2.1 - S.1) +
          tetBary2 T x • (S.2.2.1 - S.1) +
          tetBary3 T x • (S.2.2.2 - S.1) := by abel
  have hBaryPres : ∀ (T S : Tet3), 0 < tetDet S → ∀ x : R3,
      tetBary1 S (tetAffineMap T S x) = tetBary1 T x ∧
      tetBary2 S (tetAffineMap T S x) = tetBary2 T x ∧
      tetBary3 S (tetAffineMap T S x) = tetBary3 T x := by
    intro T S hDS x
    have hDS_ne : tetDet S ≠ 0 := ne_of_gt hDS
    obtain ⟨h11, h21, h31, h12, h22, h32, h13, h23, h33⟩ := hCramer S
    have hDiff : tetAffineMap T S x - S.1 =
        tetBary1 T x • (S.2.1 - S.1) +
        tetBary2 T x • (S.2.2.1 - S.1) +
        tetBary3 T x • (S.2.2.2 - S.1) := by
      rw [hAffEval T S x]
      abel
    refine ⟨?_, ?_, ?_⟩
    · change inner ℝ (tetNormal1 S) (tetAffineMap T S x - S.1) / tetDet S = tetBary1 T x
      rw [hDiff, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right,
        h11, h12, h13]
      have hNum : tetBary1 T x * tetDet S + tetBary2 T x * 0 + tetBary3 T x * 0 =
          tetBary1 T x * tetDet S := by ring
      rw [hNum, mul_div_cancel_right₀ _ hDS_ne]
    · change inner ℝ (tetNormal2 S) (tetAffineMap T S x - S.1) / tetDet S = tetBary2 T x
      rw [hDiff, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right,
        h21, h22, h23]
      have hNum : tetBary1 T x * 0 + tetBary2 T x * tetDet S + tetBary3 T x * 0 =
          tetBary2 T x * tetDet S := by ring
      rw [hNum, mul_div_cancel_right₀ _ hDS_ne]
    · change inner ℝ (tetNormal3 S) (tetAffineMap T S x - S.1) / tetDet S = tetBary3 T x
      rw [hDiff, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right,
        h31, h32, h33]
      have hNum : tetBary1 T x * 0 + tetBary2 T x * 0 + tetBary3 T x * tetDet S =
          tetBary3 T x * tetDet S := by ring
      rw [hNum, mul_div_cancel_right₀ _ hDS_ne]
  have hAffLeftInv : ∀ (T S : Tet3), 0 < tetDet T → 0 < tetDet S → ∀ x : R3,
      tetAffineMap S T (tetAffineMap T S x) = x := by
    intro T S hDT hDS x
    have hDT_ne : tetDet T ≠ 0 := ne_of_gt hDT
    obtain ⟨hb1, hb2, hb3⟩ := hBaryPres T S hDS x
    have hSum : tetBary1 T x • (T.2.1 - T.1) +
        tetBary2 T x • (T.2.2.1 - T.1) +
        tetBary3 T x • (T.2.2.2 - T.1) = x - T.1 := by
      dsimp only [tetBary1, tetBary2, tetBary3]
      simp only [div_eq_inv_mul, mul_smul]
      rw [← smul_add, ← smul_add, hCramerVec T (x - T.1), smul_smul,
        inv_mul_cancel₀ hDT_ne, one_smul]
    calc tetAffineMap S T (tetAffineMap T S x)
        = T.1 +
          tetBary1 S (tetAffineMap T S x) • (T.2.1 - T.1) +
          tetBary2 S (tetAffineMap T S x) • (T.2.2.1 - T.1) +
          tetBary3 S (tetAffineMap T S x) • (T.2.2.2 - T.1) := hAffEval S T (tetAffineMap T S x)
      _ = T.1 +
          tetBary1 T x • (T.2.1 - T.1) +
          tetBary2 T x • (T.2.2.1 - T.1) +
          tetBary3 T x • (T.2.2.2 - T.1) := by rw [hb1, hb2, hb3]
      _ = T.1 + (tetBary1 T x • (T.2.1 - T.1) +
                 tetBary2 T x • (T.2.2.1 - T.1) +
                 tetBary3 T x • (T.2.2.2 - T.1)) := by abel
      _ = T.1 + (x - T.1) := by rw [hSum]
      _ = x := by abel
  have hTruncSubTet : ∀ (T : Tet3) (m : Fin 3) (ratio : ℝ),
      polyCellSet (truncTetCell T m ratio) ⊆ polyCellSet (tetCell T) := by
    intro T m ratio x hx p hp
    exact hx p (List.mem_append_left _ hp)
  have hNegHalfIff : ∀ (n x v₀ : R3) (d : ℝ), 0 < d →
      (inner ℝ (-n) x ≤ inner ℝ (-n) v₀ ↔ 0 ≤ inner ℝ n (x - v₀) / d) := by
    intro n x v₀ d hd
    rw [le_div_iff₀ hd, zero_mul, inner_neg_left, inner_neg_left, inner_sub_right]
    constructor <;> intro h <;> linarith
  have hPosHalfIff : ∀ (n x v₀ : R3) (r d : ℝ), 0 < d →
      (inner ℝ n x ≤ inner ℝ n v₀ + r * d ↔ inner ℝ n (x - v₀) / d ≤ r) := by
    intro n x v₀ r d hd
    rw [div_le_iff₀ hd, inner_sub_right]
    constructor <;> intro h <;> linarith
  have hTetCellBary : ∀ (T : Tet3), 0 < tetDet T → ∀ x : R3,
      x ∈ polyCellSet (tetCell T) ↔
        0 ≤ tetBary1 T x ∧
        0 ≤ tetBary2 T x ∧
        0 ≤ tetBary3 T x ∧
        tetBary1 T x + tetBary2 T x + tetBary3 T x ≤ 1 := by
    intro T hDT x
    have hMem : x ∈ polyCellSet (tetCell T) ↔
        inner ℝ (-tetNormal1 T) x ≤ inner ℝ (-tetNormal1 T) T.1 ∧
        inner ℝ (-tetNormal2 T) x ≤ inner ℝ (-tetNormal2 T) T.1 ∧
        inner ℝ (-tetNormal3 T) x ≤ inner ℝ (-tetNormal3 T) T.1 ∧
        inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T := by
      simp [polyCellSet, tetCell]
    rw [hMem,
        hNegHalfIff (tetNormal1 T) x T.1 (tetDet T) hDT,
        hNegHalfIff (tetNormal2 T) x T.1 (tetDet T) hDT,
        hNegHalfIff (tetNormal3 T) x T.1 (tetDet T) hDT]
    have hFourth : (inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T) ↔
        tetBary1 T x + tetBary2 T x + tetBary3 T x ≤ 1 := by
      rw [show inner ℝ (tetNormal0 T) T.1 + tetDet T =
          inner ℝ (tetNormal0 T) T.1 + 1 * tetDet T by ring,
        hPosHalfIff (tetNormal0 T) x T.1 1 (tetDet T) hDT]
      dsimp only [tetNormal0, tetBary1, tetBary2, tetBary3]
      rw [inner_add_left, inner_add_left, add_div, add_div]
    rw [hFourth]
    rfl
  have hTruncCellBary : ∀ (T : Tet3), 0 < tetDet T → ∀ (m : Fin 3) (ratio : ℝ) (x : R3),
      x ∈ polyCellSet (truncTetCell T m ratio) ↔
        x ∈ polyCellSet (tetCell T) ∧
        (if m.val = 2 then tetBary2 T x + tetBary3 T x
         else tetBary1 T x + tetBary2 T x + tetBary3 T x) ≤ ratio := by
    intro T hDT m ratio x
    let n_cut : R3 := if m.val = 2 then tetNormal2 T + tetNormal3 T else tetNormal0 T
    have hMem : x ∈ polyCellSet (truncTetCell T m ratio) ↔
        x ∈ polyCellSet (tetCell T) ∧
        inner ℝ n_cut x ≤ inner ℝ n_cut T.1 + ratio * tetDet T := by
      change (∀ p ∈ tetCell T ++ [(n_cut, inner ℝ n_cut T.1 + ratio * tetDet T)],
          inner ℝ p.1 x ≤ p.2) ↔
        (∀ p ∈ tetCell T, inner ℝ p.1 x ≤ p.2) ∧
        inner ℝ n_cut x ≤ inner ℝ n_cut T.1 + ratio * tetDet T
      rw [List.forall_mem_append, List.forall_mem_singleton]
    rw [hMem, hPosHalfIff n_cut x T.1 ratio (tetDet T) hDT]
    have hCutEq : inner ℝ n_cut (x - T.1) / tetDet T =
        (if m.val = 2 then tetBary2 T x + tetBary3 T x
         else tetBary1 T x + tetBary2 T x + tetBary3 T x) := by
      by_cases hm : m.val = 2
      · simp only [n_cut, hm, ↓reduceIte, inner_add_left, add_div, tetBary2, tetBary3]
      · simp only [n_cut, hm, ↓reduceIte, tetNormal0, inner_add_left, add_div,
          tetBary1, tetBary2, tetBary3]
    rw [hCutEq]
  have hMapTetCell : ∀ (T S : Tet3), 0 < tetDet T → 0 < tetDet S → ∀ x : R3,
      x ∈ polyCellSet (tetCell T) ↔ tetAffineMap T S x ∈ polyCellSet (tetCell S) := by
    intro T S hDT hDS x
    obtain ⟨hb1, hb2, hb3⟩ := hBaryPres T S hDS x
    rw [hTetCellBary T hDT x, hTetCellBary S hDS (tetAffineMap T S x), hb1, hb2, hb3]
  have hMapTruncCell : ∀ (T S : Tet3), 0 < tetDet T → 0 < tetDet S →
      ∀ (m : Fin 3) (ratio : ℝ) (x : R3),
      x ∈ polyCellSet (truncTetCell T m ratio) ↔
        tetAffineMap T S x ∈ polyCellSet (truncTetCell S m ratio) := by
    intro T S hDT hDS m ratio x
    obtain ⟨hb1, hb2, hb3⟩ := hBaryPres T S hDS x
    rw [hTruncCellBary T hDT m ratio x,
        hTruncCellBary S hDS m ratio (tetAffineMap T S x),
        hMapTetCell T S hDT hDS x, hb1, hb2, hb3]
  have hContAff : ∀ (T S : Tet3), Continuous (tetAffineMap T S) :=
    fun T S => AffineMap.continuous_of_finiteDimensional (tetAffineMap T S)
  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons p H' ih =>
      have hEq : polyCellSet (p :: H') = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet H' := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
  have hClosedCoverCont : ∀ (M : List ι) (cellFn : ι → PolyCell3)
      (affFn : ι → (R3 →ᵃ[ℝ] R3)) (F : R3 → R3),
      (∀ a ∈ M, Set.EqOn F (affFn a) (polyCellSet (cellFn a))) →
      IsClosed {x : R3 | ∃ a ∈ M, x ∈ polyCellSet (cellFn a)} ∧
      ContinuousOn F {x : R3 | ∃ a ∈ M, x ∈ polyCellSet (cellFn a)} := by
    intro M cellFn affFn F hEqM
    induction M with
    | nil =>
      have hEmpty : {x : R3 | ∃ a ∈ ([] : List ι), x ∈ polyCellSet (cellFn a)} = ∅ := by
        ext x
        simp
      rw [hEmpty]
      exact ⟨isClosed_empty, continuousOn_empty F⟩
    | cons a M' ih =>
      have hUnion : {x : R3 | ∃ b ∈ (a :: M'), x ∈ polyCellSet (cellFn b)} =
          polyCellSet (cellFn a) ∪ {x : R3 | ∃ b ∈ M', x ∈ polyCellSet (cellFn b)} := by
        ext x
        change (∃ b ∈ a :: M', x ∈ polyCellSet (cellFn b)) ↔
          x ∈ polyCellSet (cellFn a) ∨ ∃ b ∈ M', x ∈ polyCellSet (cellFn b)
        simp only [List.mem_cons, exists_eq_or_imp]
      rw [hUnion]
      have hSubEq : ∀ b ∈ M', Set.EqOn F (affFn b) (polyCellSet (cellFn b)) :=
        fun b hb => hEqM b (List.mem_cons.mpr (Or.inr hb))
      obtain ⟨hClM', hContM'⟩ := ih hSubEq
      have hClA : IsClosed (polyCellSet (cellFn a)) := hClosedCell (cellFn a)
      have hContA : ContinuousOn F (polyCellSet (cellFn a)) :=
        (AffineMap.continuous_of_finiteDimensional (affFn a)).continuousOn.congr
          (hEqM a (List.mem_cons.mpr (Or.inl rfl)))
      exact ⟨hClA.union hClM', hContA.union_of_isClosed hContM' hClA hClM'⟩
  let Ψ : R3 → R3 := fun x =>
    if h : ∃ a ∈ L, x ∈ polyCellSet (tetCell (domT a)) then
      tetAffineMap (domT (Classical.choose h)) (tgtT (Classical.choose h)) x
    else 0
  let Ψ_inv : R3 → R3 := fun y =>
    if h : ∃ a ∈ L, y ∈ polyCellSet (tetCell (tgtT a)) then
      tetAffineMap (tgtT (Classical.choose h)) (domT (Classical.choose h)) y
    else 0
  have hEqΨ : ∀ a ∈ L, Set.EqOn Ψ (tetAffineMap (domT a) (tgtT a))
      (polyCellSet (tetCell (domT a))) := by
    intro a ha x hx
    have h : ∃ b ∈ L, x ∈ polyCellSet (tetCell (domT b)) := ⟨a, ha, hx⟩
    dsimp only [Ψ]
    simp only [h, ↓reduceDIte]
    obtain ⟨hb, hxb⟩ := Classical.choose_spec h
    exact hDomOverlap (Classical.choose h) hb a ha x hxb hx
  have hEqΨinv : ∀ a ∈ L, Set.EqOn Ψ_inv (tetAffineMap (tgtT a) (domT a))
      (polyCellSet (tetCell (tgtT a))) := by
    intro a ha y hy
    have h : ∃ b ∈ L, y ∈ polyCellSet (tetCell (tgtT b)) := ⟨a, ha, hy⟩
    dsimp only [Ψ_inv]
    simp only [h, ↓reduceDIte]
    obtain ⟨hb, hyb⟩ := Classical.choose_spec h
    exact hTgtOverlap (Classical.choose h) hb a ha y hyb hy
  have hXbigSet : X_big = {x : R3 | ∃ a ∈ L, x ∈ polyCellSet (tetCell (domT a))} := by
    rw [hPartDomBig.2.2]
    ext x
    change (∃ H ∈ L.map (fun a => tetCell (domT a)), x ∈ polyCellSet H) ↔
      ∃ a ∈ L, x ∈ polyCellSet (tetCell (domT a))
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
      exact ⟨a, ha, hx⟩
    · rintro ⟨a, ha, hx⟩
      exact ⟨tetCell (domT a), ⟨a, ha, rfl⟩, hx⟩
  have hYbigSet : Y_big = {y : R3 | ∃ a ∈ L, y ∈ polyCellSet (tetCell (tgtT a))} := by
    rw [hPartTgtBig.2.2]
    ext y
    change (∃ H ∈ L.map (fun a => tetCell (tgtT a)), y ∈ polyCellSet H) ↔
      ∃ a ∈ L, y ∈ polyCellSet (tetCell (tgtT a))
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hy⟩
      exact ⟨a, ha, hy⟩
    · rintro ⟨a, ha, hy⟩
      exact ⟨tetCell (tgtT a), ⟨a, ha, rfl⟩, hy⟩
  have hContΨ : ContinuousOn Ψ X_big := by
    rw [hXbigSet]
    exact (hClosedCoverCont L (fun a => tetCell (domT a))
      (fun a => tetAffineMap (domT a) (tgtT a)) Ψ hEqΨ).2
  have hContΨinv : ContinuousOn Ψ_inv Y_big := by
    rw [hYbigSet]
    exact (hClosedCoverCont L (fun a => tetCell (tgtT a))
      (fun a => tetAffineMap (tgtT a) (domT a)) Ψ_inv hEqΨinv).2
  have hPA_Ψ_big : IsPiecewiseAffineMapOn X_big Ψ := by
    refine ⟨hContΨ, L.map (fun a => tetCell (domT a)), hPartDomBig, ?_⟩
    intro H hH
    rcases List.mem_map.mp hH with ⟨a, ha, rfl⟩
    exact ⟨tetAffineMap (domT a) (tgtT a), hEqΨ a ha⟩
  have hPA_Ψinv_big : IsPiecewiseAffineMapOn Y_big Ψ_inv := by
    refine ⟨hContΨinv, L.map (fun a => tetCell (tgtT a)), hPartTgtBig, ?_⟩
    intro H hH
    rcases List.mem_map.mp hH with ⟨a, ha, rfl⟩
    exact ⟨tetAffineMap (tgtT a) (domT a), hEqΨinv a ha⟩
  have hMapsToΨ : Set.MapsTo Ψ X_big Y_big := by
    intro x hx
    rw [hXbigSet] at hx
    rcases hx with ⟨a, ha, hxa⟩
    have hy : Ψ x ∈ polyCellSet (tetCell (tgtT a)) := by
      rw [hEqΨ a ha hxa]
      exact (hMapTetCell (domT a) (tgtT a) (hDet a ha).1 (hDet a ha).2 x).mp hxa
    rw [hYbigSet]
    exact ⟨a, ha, hy⟩
  have hMapsToInv : Set.MapsTo Ψ_inv Y_big X_big := by
    intro y hy
    rw [hYbigSet] at hy
    rcases hy with ⟨a, ha, hya⟩
    have hx : Ψ_inv y ∈ polyCellSet (tetCell (domT a)) := by
      rw [hEqΨinv a ha hya]
      exact (hMapTetCell (tgtT a) (domT a) (hDet a ha).2 (hDet a ha).1 y).mp hya
    rw [hXbigSet]
    exact ⟨a, ha, hx⟩
  have hLeftInv : ∀ x ∈ X_big, Ψ_inv (Ψ x) = x := by
    intro x hx
    rw [hXbigSet] at hx
    rcases hx with ⟨a, ha, hxa⟩
    have hΨx : Ψ x = tetAffineMap (domT a) (tgtT a) x := hEqΨ a ha hxa
    have hya : tetAffineMap (domT a) (tgtT a) x ∈ polyCellSet (tetCell (tgtT a)) :=
      (hMapTetCell (domT a) (tgtT a) (hDet a ha).1 (hDet a ha).2 x).mp hxa
    rw [hΨx, hEqΨinv a ha hya]
    exact hAffLeftInv (domT a) (tgtT a) (hDet a ha).1 (hDet a ha).2 x
  have hRightInv : ∀ y ∈ Y_big, Ψ (Ψ_inv y) = y := by
    intro y hy
    rw [hYbigSet] at hy
    rcases hy with ⟨a, ha, hya⟩
    have hΨinvy : Ψ_inv y = tetAffineMap (tgtT a) (domT a) y := hEqΨinv a ha hya
    have hxa : tetAffineMap (tgtT a) (domT a) y ∈ polyCellSet (tetCell (domT a)) :=
      (hMapTetCell (tgtT a) (domT a) (hDet a ha).2 (hDet a ha).1 y).mp hya
    rw [hΨinvy, hEqΨ a ha hxa]
    exact hAffLeftInv (tgtT a) (domT a) (hDet a ha).2 (hDet a ha).1 y
  have hPLBig : IsPLHomeoOn X_big Y_big Ψ Ψ_inv :=
    ⟨hPA_Ψ_big, hPA_Ψinv_big, hMapsToΨ, hMapsToInv, hLeftInv, hRightInv⟩
  have hYbigEq : Y_big = Ψ '' X_big := by
    ext y
    constructor
    · intro hy
      exact ⟨Ψ_inv y, hMapsToInv hy, hRightInv y hy⟩
    · rintro ⟨x, hx, rfl⟩
      exact hMapsToΨ hx
  have hTruncTransfer : ∀ (X_r : Set R3) (ratio : ℝ),
      IsPolyCellPartition X_r (L.map (fun a => truncTetCell (domT a) (mOf a) ratio)) →
      X_r ⊆ X_big ∧
      IsPolyCellPartition (Ψ '' X_r) (L.map (fun a => truncTetCell (tgtT a) (mOf a) ratio)) := by
    intro X_r ratio hPartDom_r
    have hSubBig : X_r ⊆ X_big := by
      intro x hx
      rw [hPartDom_r.2.2] at hx
      rcases hx with ⟨_, hH, hxH⟩
      rcases List.mem_map.mp hH with ⟨a, ha, rfl⟩
      rw [hXbigSet]
      exact ⟨a, ha, hTruncSubTet (domT a) (mOf a) ratio hxH⟩
    refine ⟨hSubBig, ?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨a, ha, rfl⟩
      have hDomMem : truncTetCell (domT a) (mOf a) ratio ∈
          L.map (fun b => truncTetCell (domT b) (mOf b) ratio) :=
        List.mem_map.mpr ⟨a, ha, rfl⟩
      obtain ⟨x₀, hx₀⟩ := hPartDom_r.1 _ hDomMem
      let f : R3 →ᵃ[ℝ] R3 := tetAffineMap (domT a) (tgtT a)
      let g : R3 →ᵃ[ℝ] R3 := tetAffineMap (tgtT a) (domT a)
      let U : Set R3 := g ⁻¹' interior (polyCellSet (truncTetCell (domT a) (mOf a) ratio))
      have hOpenU : IsOpen U := isOpen_interior.preimage (hContAff (tgtT a) (domT a))
      have hf_in_U : f x₀ ∈ U := by
        change g (f x₀) ∈ interior (polyCellSet (truncTetCell (domT a) (mOf a) ratio))
        rw [hAffLeftInv (domT a) (tgtT a) (hDet a ha).1 (hDet a ha).2 x₀]
        exact hx₀
      have hUSub : U ⊆ polyCellSet (truncTetCell (tgtT a) (mOf a) ratio) := by
        intro y hy
        have hgy : g y ∈ polyCellSet (truncTetCell (domT a) (mOf a) ratio) :=
          interior_subset hy
        have hfgy : f (g y) ∈ polyCellSet (truncTetCell (tgtT a) (mOf a) ratio) :=
          (hMapTruncCell (domT a) (tgtT a) (hDet a ha).1 (hDet a ha).2 (mOf a) ratio (g y)).mp hgy
        rwa [hAffLeftInv (tgtT a) (domT a) (hDet a ha).2 (hDet a ha).1 y] at hfgy
      exact ⟨f x₀, interior_maximal hUSub hOpenU hf_in_U⟩
    · intro i j hij
      have hi : i.val < L.length := by simpa only [List.length_map] using i.isLt
      have hj : j.val < L.length := by simpa only [List.length_map] using j.isLt
      have hi_big : i.val < (L.map (fun a => tetCell (tgtT a))).length := by
        simp only [List.length_map]; exact hi
      have hj_big : j.val < (L.map (fun a => tetCell (tgtT a))).length := by
        simp only [List.length_map]; exact hj
      have hij_big : (⟨i.val, hi_big⟩ : Fin (L.map (fun a => tetCell (tgtT a))).length) ≠
          ⟨j.val, hj_big⟩ := by
        intro hEq
        exact hij (Fin.ext (Fin.mk.inj hEq))
      have hDisjBig := hPartTgtBig.2.1 ⟨i.val, hi_big⟩ ⟨j.val, hj_big⟩ hij_big
      change Disjoint
        (interior (polyCellSet ((L.map (fun a => truncTetCell (tgtT a) (mOf a) ratio))[i.val]'i.isLt)))
        (interior (polyCellSet ((L.map (fun a => truncTetCell (tgtT a) (mOf a) ratio))[j.val]'j.isLt)))
      change Disjoint
        (interior (polyCellSet ((L.map (fun a => tetCell (tgtT a)))[i.val]'hi_big)))
        (interior (polyCellSet ((L.map (fun a => tetCell (tgtT a)))[j.val]'hj_big))) at hDisjBig
      rw [List.getElem_map, List.getElem_map]
      rw [List.getElem_map, List.getElem_map] at hDisjBig
      exact Disjoint.mono
        (interior_mono (hTruncSubTet (tgtT (L[i.val]'hi)) (mOf (L[i.val]'hi)) ratio))
        (interior_mono (hTruncSubTet (tgtT (L[j.val]'hj)) (mOf (L[j.val]'hj)) ratio))
        hDisjBig
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hPartDom_r.2.2] at hx
        rcases hx with ⟨_, hH, hxH⟩
        rcases List.mem_map.mp hH with ⟨a, ha, rfl⟩
        have hxTet : x ∈ polyCellSet (tetCell (domT a)) :=
          hTruncSubTet (domT a) (mOf a) ratio hxH
        have hyTr : Ψ x ∈ polyCellSet (truncTetCell (tgtT a) (mOf a) ratio) := by
          rw [hEqΨ a ha hxTet]
          exact (hMapTruncCell (domT a) (tgtT a) (hDet a ha).1 (hDet a ha).2 (mOf a) ratio x).mp hxH
        exact ⟨truncTetCell (tgtT a) (mOf a) ratio, List.mem_map.mpr ⟨a, ha, rfl⟩, hyTr⟩
      · rintro ⟨_, hH, hyH⟩
        rcases List.mem_map.mp hH with ⟨a, ha, rfl⟩
        let x : R3 := tetAffineMap (tgtT a) (domT a) y
        have hxTr : x ∈ polyCellSet (truncTetCell (domT a) (mOf a) ratio) :=
          (hMapTruncCell (tgtT a) (domT a) (hDet a ha).2 (hDet a ha).1 (mOf a) ratio y).mp hyH
        have hx_in_Xr : x ∈ X_r := by
          rw [hPartDom_r.2.2]
          exact ⟨truncTetCell (domT a) (mOf a) ratio, List.mem_map.mpr ⟨a, ha, rfl⟩, hxTr⟩
        have hxTet : x ∈ polyCellSet (tetCell (domT a)) :=
          hTruncSubTet (domT a) (mOf a) ratio hxTr
        have hΨx : Ψ x = y := by
          rw [hEqΨ a ha hxTet]
          exact hAffLeftInv (tgtT a) (domT a) (hDet a ha).2 (hDet a ha).1 y
        exact ⟨x, hx_in_Xr, hΨx⟩
  obtain ⟨hSubOne, hPartImgOne⟩ := hTruncTransfer X_one (2 / 3) hPartDomOne
  obtain ⟨_, hPartImgHalf⟩ := hTruncTransfer X_half (1 / 3) hPartDomHalf
  have hImgOneSubY : Ψ '' X_one ⊆ Y_big := by
    rw [hYbigEq]
    exact Set.image_mono hSubOne
  have hPA_Ψ_one : IsPiecewiseAffineMapOn X_one Ψ := by
    refine ⟨hContΨ.mono hSubOne, L.map (fun a => truncTetCell (domT a) (mOf a) (2 / 3)),
      hPartDomOne, ?_⟩
    intro H hH
    rcases List.mem_map.mp hH with ⟨a, ha, rfl⟩
    exact ⟨tetAffineMap (domT a) (tgtT a),
      (hEqΨ a ha).mono (hTruncSubTet (domT a) (mOf a) (2 / 3))⟩
  have hPA_Ψinv_one : IsPiecewiseAffineMapOn (Ψ '' X_one) Ψ_inv := by
    refine ⟨hContΨinv.mono hImgOneSubY, L.map (fun a => truncTetCell (tgtT a) (mOf a) (2 / 3)),
      hPartImgOne, ?_⟩
    intro H hH
    rcases List.mem_map.mp hH with ⟨a, ha, rfl⟩
    exact ⟨tetAffineMap (tgtT a) (domT a),
      (hEqΨinv a ha).mono (hTruncSubTet (tgtT a) (mOf a) (2 / 3))⟩
  have hMapsToΨ_one : Set.MapsTo Ψ X_one (Ψ '' X_one) :=
    fun x hx => Set.mem_image_of_mem Ψ hx
  have hMapsToInv_one : Set.MapsTo Ψ_inv (Ψ '' X_one) X_one := by
    rintro y ⟨x, hx, rfl⟩
    rw [hLeftInv x (hSubOne hx)]
    exact hx
  have hLeftInv_one : ∀ x ∈ X_one, Ψ_inv (Ψ x) = x :=
    fun x hx => hLeftInv x (hSubOne hx)
  have hRightInv_one : ∀ y ∈ Ψ '' X_one, Ψ (Ψ_inv y) = y :=
    fun y hy => hRightInv y (hImgOneSubY hy)
  have hPLOne : IsPLHomeoOn X_one (Ψ '' X_one) Ψ Ψ_inv :=
    ⟨hPA_Ψ_one, hPA_Ψinv_one, hMapsToΨ_one, hMapsToInv_one, hLeftInv_one, hRightInv_one⟩
  exact ⟨Ψ, Ψ_inv, hEqΨ, hEqΨinv, hPLBig, hYbigEq, hPLOne, hPartImgOne, hPartImgHalf⟩


theorem exterior_cube_hyperplane_chamber_partition (R_box : ℝ) (hR_box : 0 < R_box)
    (Ψ Ψ_inv : R3 → R3) (cells_half : List PolyCell3)
    (hPL : IsPLHomeoOn (plSolidTorus 1) (Ψ '' plSolidTorus 1) Ψ Ψ_inv)
    (hSubCube : Ψ '' plSolidTorus 1 ⊆ openCube3 R_box)
    (hOpenHalf : IsOpen (Ψ '' plOpenSolidTorus (1 / 2)))
    (hPartHalf : IsPolyCellPartition (Ψ '' plSolidTorus (1 / 2)) cells_half) :
    ∃ cells_ext : List PolyCell3,
      cells_ext ≠ [] ∧
      IsPolyCellPartition (closedCube3 R_box \ (Ψ '' plOpenSolidTorus (1 / 2))) cells_ext :=
by
  classical
  have hInnerEq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl

  
  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons p rest ih =>
      have hEq : polyCellSet (p :: rest) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet rest := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
  have hClosedUnion : ∀ L : List PolyCell3, IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x
        simp
      rw [hEq]
      exact isClosed_empty
    | cons H rest ih =>
      have hEq : {x : R3 | ∃ H' ∈ H :: rest, x ∈ polyCellSet H'} =
          polyCellSet H ∪ {x : R3 | ∃ H' ∈ rest, x ∈ polyCellSet H'} := by
        ext x
        constructor
        · rintro ⟨H', hH', hx⟩
          rcases List.mem_cons.mp hH' with rfl | hmem
          · exact Or.inl hx
          · exact Or.inr ⟨H', hmem, hx⟩
        · rintro (hx | ⟨H', hmem, hx⟩)
          · exact ⟨H, List.mem_cons_self, hx⟩
          · exact ⟨H', List.mem_cons_of_mem H hmem, hx⟩
      rw [hEq]
      exact (hClosedCell H).union ih

  let K_half : Set R3 := Ψ '' plSolidTorus (1 / 2)
  let O_half : Set R3 := Ψ '' plOpenSolidTorus (1 / 2)
  let X_ext : Set R3 := closedCube3 R_box \ O_half
  let V_out : Set R3 := openCube3 R_box \ K_half
  have hClosedK : IsClosed K_half := by
    dsimp only [K_half]
    rw [hPartHalf.2.2]
    exact hClosedUnion cells_half
  have hOpenCube : IsOpen (openCube3 R_box) := by
    have hEq : openCube3 R_box = ⋂ i : Fin 3, {x : R3 | |x i| < R_box} := by
      ext x
      simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).abs continuous_const
  have hOpenVout : IsOpen V_out := hOpenCube.sdiff hClosedK
  have hO_sub_K : O_half ⊆ K_half :=
    Set.image_mono (fun u hu => show plTorusDist u ≤ 1 / 2 from le_of_lt hu)

  
  have hAllBool : ∀ n : ℕ,
      (allBoolLists n).Nodup ∧ ∀ σ : List Bool, σ ∈ allBoolLists n ↔ σ.length = n := by
    intro n
    induction n with
    | zero =>
      refine ⟨List.nodup_singleton [], ?_⟩
      intro σ
      simp only [allBoolLists, List.mem_singleton, List.length_eq_zero_iff]
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · dsimp only [allBoolLists]
        refine List.Nodup.append (ih.1.map ?_) (ih.1.map ?_) ?_
        · intro a b h
          exact (List.cons.inj h).2
        · intro a b h
          exact (List.cons.inj h).2
        · intro xs h1 h2
          rcases List.mem_map.mp h1 with ⟨a, _, ha⟩
          rcases List.mem_map.mp h2 with ⟨b, _, hb⟩
          have hEq : false :: a = true :: b := ha.trans hb.symm
          exact Bool.false_ne_true (List.cons.inj hEq).1
      · intro σ
        dsimp only [allBoolLists]
        rw [List.mem_append, List.mem_map, List.mem_map]
        constructor
        · rintro (⟨bs, hbs, rfl⟩ | ⟨bs, hbs, rfl⟩)
          · simp [(ih.2 bs).mp hbs]
          · simp [(ih.2 bs).mp hbs]
        · intro hlen
          cases σ with
          | nil => simp at hlen
          | cons b bs =>
            have hbs : bs ∈ allBoolLists k := (ih.2 bs).mpr (Nat.succ.inj hlen)
            cases b
            · exact Or.inl ⟨bs, hbs, rfl⟩
            · exact Or.inr ⟨bs, hbs, rfl⟩

  let strictCell : PolyCell3 → Set R3 := fun H => {x : R3 | ∀ q ∈ H, inner ℝ q.1 x < q.2}
  have hOpenStrict : ∀ H : PolyCell3, IsOpen (strictCell H) := by
    intro H
    induction H with
    | nil =>
      have hEq : strictCell [] = Set.univ := by
        ext x
        simp [strictCell]
      rw [hEq]
      exact isOpen_univ
    | cons q rest ih =>
      have hEq : strictCell (q :: rest) = {x : R3 | inner ℝ q.1 x < q.2} ∩ strictCell rest := by
        ext x
        constructor
        · intro hx
          exact ⟨hx q List.mem_cons_self, fun r hr => hx r (List.mem_cons_of_mem q hr)⟩
        · rintro ⟨hqx, hrest⟩ r hr
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact hqx
          · exact hrest r hmem
      rw [hEq]
      exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih
  have hIntCellEq : ∀ H : PolyCell3,
      (∀ q ∈ H, q.1 ≠ 0) → interior (polyCellSet H) = strictCell H := by
    intro H hNZ
    apply Set.Subset.antisymm
    · intro x hx q hq
      have hle : inner ℝ q.1 x ≤ q.2 := interior_subset hx q hq
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        have hNormPos : 0 < ‖q.1‖ := norm_pos_iff.mpr (hNZ q hq)
        have hNormNe : ‖q.1‖ ≠ 0 := ne_of_gt hNormPos
        let t : ℝ := ε / (2 * ‖q.1‖)
        have ht_pos : 0 < t := div_pos hε (by positivity)
        let x' : R3 := x + t • q.1
        have hx'_ball : x' ∈ Metric.ball x ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : x' - x = t • q.1 := by
            dsimp only [x']
            abel
          rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hmul : t * ‖q.1‖ = ε / 2 := by
            dsimp only [t]
            field_simp
          linarith
        have hx'_le : inner ℝ q.1 x' ≤ q.2 := interior_subset (hBall hx'_ball) q hq
        have hx'_gt : q.2 < inner ℝ q.1 x' := by
          dsimp only [x']
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, heq]
          have hpos_prod : 0 < t * ‖q.1‖ ^ 2 := mul_pos ht_pos (pow_pos hNormPos 2)
          linarith
        linarith
    · exact interior_maximal (fun x hx q hq => le_of_lt (hx q hq)) (hOpenStrict H)

  let cubeCell : PolyCell3 :=
    [(BraidClosure.mkR3 1 0 0, R_box),
     (BraidClosure.mkR3 (-1) 0 0, R_box),
     (BraidClosure.mkR3 0 1 0, R_box),
     (BraidClosure.mkR3 0 (-1) 0, R_box),
     (BraidClosure.mkR3 0 0 1, R_box),
     (BraidClosure.mkR3 0 0 (-1), R_box)]
  let signPlane : Bool → R3 × ℝ → R3 × ℝ := fun b p => if b then p else (-p.1, -p.2)
  let planes : List (R3 × ℝ) := (cells_half.flatten).filter (fun p => decide (p.1 ≠ 0))
  let chamberCell : List Bool → PolyCell3 := fun σ => cubeCell ++ List.zipWith signPlane σ planes

  have hPlanesNZ : ∀ p ∈ planes, p.1 ≠ 0 := by
    intro p hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  have hCubeNZ : ∀ q ∈ cubeCell, q.1 ≠ 0 := by
    intro q hq hZero
    simp only [cubeCell, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · have h := congr_arg (fun v : R3 => v 0) hZero
      change (1 : ℝ) = 0 at h
      norm_num at h
    · have h := congr_arg (fun v : R3 => v 0) hZero
      change (-1 : ℝ) = 0 at h
      norm_num at h
    · have h := congr_arg (fun v : R3 => v 1) hZero
      change (1 : ℝ) = 0 at h
      norm_num at h
    · have h := congr_arg (fun v : R3 => v 1) hZero
      change (-1 : ℝ) = 0 at h
      norm_num at h
    · have h := congr_arg (fun v : R3 => v 2) hZero
      change (1 : ℝ) = 0 at h
      norm_num at h
    · have h := congr_arg (fun v : R3 => v 2) hZero
      change (-1 : ℝ) = 0 at h
      norm_num at h
  have hCubePoly : polyCellSet cubeCell = closedCube3 R_box := by
    ext x
    simp only [polyCellSet, cubeCell, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, hInnerEq, hMk0, hMk1, hMk2]
    constructor
    · rintro ⟨h0p, h0n, h1p, h1n, h2p, h2n⟩ i
      fin_cases i
      · change |x 0| ≤ R_box; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |x 1| ≤ R_box; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |x 2| ≤ R_box; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro hx
      have h0 := abs_le.mp (hx 0)
      have h1 := abs_le.mp (hx 1)
      have h2 := abs_le.mp (hx 2)
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hCubeStrict : strictCell cubeCell = openCube3 R_box := by
    ext x
    simp only [strictCell, cubeCell, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, hInnerEq, hMk0, hMk1, hMk2]
    constructor
    · rintro ⟨h0p, h0n, h1p, h1n, h2p, h2n⟩ i
      fin_cases i
      · change |x 0| < R_box; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · change |x 1| < R_box; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · change |x 2| < R_box; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · intro hx
      have h0 := abs_lt.mp (hx 0)
      have h1 := abs_lt.mp (hx 1)
      have h2 := abs_lt.mp (hx 2)
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hChamberNZ : ∀ σ : List Bool, ∀ q ∈ chamberCell σ, q.1 ≠ 0 := by
    intro σ q hq
    rcases List.mem_append.mp hq with hqC | hqZ
    · exact hCubeNZ q hqC
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hqZ
      have hk1 : k < σ.length := by
        rw [List.length_zipWith] at hk
        omega
      have hk2 : k < planes.length := by
        rw [List.length_zipWith] at hk
        omega
      rw [List.getElem_zipWith]
      have hpNZ : (planes[k]'hk2).1 ≠ 0 := hPlanesNZ _ (List.getElem_mem _)
      cases σ[k]'hk1
      · exact neg_ne_zero.mpr hpNZ
      · exact hpNZ
  have hIntChamber : ∀ σ : List Bool,
      interior (polyCellSet (chamberCell σ)) = strictCell (chamberCell σ) :=
    fun σ => hIntCellEq (chamberCell σ) (hChamberNZ σ)

  have hDisjChambers : ∀ σ₁ ∈ allBoolLists planes.length, ∀ σ₂ ∈ allBoolLists planes.length,
      σ₁ ≠ σ₂ →
      Disjoint (interior (polyCellSet (chamberCell σ₁)))
               (interior (polyCellSet (chamberCell σ₂))) := by
    intro σ₁ hσ₁ σ₂ hσ₂ hne
    have hlen₁ : σ₁.length = planes.length := ((hAllBool planes.length).2 σ₁).mp hσ₁
    have hlen₂ : σ₂.length = planes.length := ((hAllBool planes.length).2 σ₂).mp hσ₂
    have hDiffIdx : ∃ (k : ℕ) (hk : k < planes.length),
        σ₁[k]'(hlen₁.symm ▸ hk) ≠ σ₂[k]'(hlen₂.symm ▸ hk) := by
      by_contra hNoDiff
      apply hne
      exact List.ext_getElem (hlen₁.trans hlen₂.symm) (fun k hk1 _ =>
        Classical.not_not.mp (fun hne_k => hNoDiff ⟨k, hlen₁ ▸ hk1, hne_k⟩))
    obtain ⟨k, hk, hk_ne⟩ := hDiffIdx
    rw [hIntChamber σ₁, hIntChamber σ₂, Set.disjoint_left]
    intro x hx₁ hx₂
    have hk_z₁ : k < (List.zipWith signPlane σ₁ planes).length := by
      rw [List.length_zipWith, hlen₁, min_self]
      exact hk
    have hk_z₂ : k < (List.zipWith signPlane σ₂ planes).length := by
      rw [List.length_zipWith, hlen₂, min_self]
      exact hk
    have hmem₁ : (List.zipWith signPlane σ₁ planes)[k]'hk_z₁ ∈ chamberCell σ₁ :=
      List.mem_append_right _ (List.getElem_mem _)
    have hmem₂ : (List.zipWith signPlane σ₂ planes)[k]'hk_z₂ ∈ chamberCell σ₂ :=
      List.mem_append_right _ (List.getElem_mem _)
    have hlt₁ := hx₁ _ hmem₁
    have hlt₂ := hx₂ _ hmem₂
    rw [List.getElem_zipWith] at hlt₁ hlt₂
    revert hk_ne hlt₁ hlt₂
    generalize σ₁[k]'(hlen₁.symm ▸ hk) = b₁
    generalize σ₂[k]'(hlen₂.symm ▸ hk) = b₂
    cases b₁ <;> cases b₂
    · intro h; exact absurd rfl h
    · intro _ h1 h2
      simp only [signPlane, Bool.false_eq_true, ↓reduceIte, inner_neg_left] at h1 h2
      linarith
    · intro _ h1 h2
      simp only [signPlane, Bool.false_eq_true, ↓reduceIte, inner_neg_left] at h1 h2
      linarith
    · intro h; exact absurd rfl h

  have hSubExtChamber : ∀ σ : List Bool,
      (interior (polyCellSet (chamberCell σ))).Nonempty →
      Disjoint (interior (polyCellSet (chamberCell σ))) O_half →
      polyCellSet (chamberCell σ) ⊆ X_ext := by
    intro σ hNE hDisjO x hx
    have hx_cube : x ∈ closedCube3 R_box := by
      rw [← hCubePoly]
      intro q hq
      exact hx q (List.mem_append_left _ hq)
    refine ⟨hx_cube, ?_⟩
    intro hxO
    obtain ⟨y, hy⟩ := hNE
    rw [hIntChamber σ] at hy
    obtain ⟨ε, hε, hBallO⟩ := Metric.isOpen_iff.mp hOpenHalf x hxO
    let D : ℝ := ‖y - x‖ + 1
    have hD_pos : 0 < D := by
      dsimp only [D]
      linarith [norm_nonneg (y - x)]
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    let t : ℝ := min (1 / 2) (ε / (2 * D))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have ht_le1 : t ≤ 1 / 2 := min_le_left _ _
    have ht_le2 : t ≤ ε / (2 * D) := min_le_right _ _
    have h1t_nonneg : 0 ≤ 1 - t := by linarith
    let z : R3 := (1 - t) • x + t • y
    have hz_in_O : z ∈ O_half := by
      apply hBallO
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z - x = t • (y - x) := by
        dsimp only [z]
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      have hltD : ‖y - x‖ < D := by dsimp only [D]; linarith
      have h1 : t * ‖y - x‖ < t * D := mul_lt_mul_of_pos_left hltD ht_pos
      have h2 : t * D ≤ (ε / (2 * D)) * D := mul_le_mul_of_nonneg_right ht_le2 (le_of_lt hD_pos)
      have h3 : (ε / (2 * D)) * D = ε / 2 := by field_simp
      linarith
    have hz_in_int : z ∈ interior (polyCellSet (chamberCell σ)) := by
      rw [hIntChamber σ]
      intro q hq
      dsimp only [z]
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hqx : inner ℝ q.1 x ≤ q.2 := hx q hq
      have hqy : inner ℝ q.1 y < q.2 := hy q hq
      have hle_x : (1 - t) * inner ℝ q.1 x ≤ (1 - t) * q.2 :=
        mul_le_mul_of_nonneg_left hqx h1t_nonneg
      have hlt_y : t * inner ℝ q.1 y < t * q.2 :=
        mul_lt_mul_of_pos_left hqy ht_pos
      linarith
    exact Set.disjoint_left.mp hDisjO hz_in_int hz_in_O

  
  have hClosedBallAvoid : ∀ (L : List (R3 × ℝ)), (∀ p ∈ L, p.1 ≠ 0) →
      ∀ (c : R3) (ρ : ℝ), 0 < ρ →
      ∃ (c' : R3) (ρ' : ℝ),
        0 < ρ' ∧
        Metric.closedBall c' ρ' ⊆ Metric.closedBall c ρ ∧
        ∀ p ∈ L, ∀ x ∈ Metric.closedBall c' ρ', inner ℝ p.1 x ≠ p.2 := by
    intro L
    induction L with
    | nil =>
      intro _ c ρ hρ
      exact ⟨c, ρ, hρ, Set.Subset.rfl, fun p hp => nomatch hp⟩
    | cons p rest ih =>
      intro hL c ρ hρ
      have hp : p.1 ≠ 0 := hL p List.mem_cons_self
      have hRest : ∀ q ∈ rest, q.1 ≠ 0 := fun q hq => hL q (List.mem_cons_of_mem p hq)
      have hNormPos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp
      have hNormNe : ‖p.1‖ ≠ 0 := ne_of_gt hNormPos
      have hStep1 : ∃ (c₁ : R3) (ρ₁ : ℝ),
          0 < ρ₁ ∧
          Metric.closedBall c₁ ρ₁ ⊆ Metric.closedBall c ρ ∧
          ∀ x ∈ Metric.closedBall c₁ ρ₁, inner ℝ p.1 x ≠ p.2 := by
        by_cases heq : inner ℝ p.1 c = p.2
        · let s : ℝ := ρ / (2 * ‖p.1‖)
          have hs_pos : 0 < s := div_pos hρ (by positivity)
          let c₁ : R3 := c + s • p.1
          let ρ₁ : ℝ := ρ / 4
          have hρ₁ : 0 < ρ₁ := by dsimp only [ρ₁]; linarith
          refine ⟨c₁, ρ₁, hρ₁, ?_, ?_⟩
          · intro x hx
            rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
            have hdecomp : x - c = (x - c₁) + s • p.1 := by
              dsimp only [c₁]
              abel
            have htri : ‖x - c‖ ≤ ‖x - c₁‖ + ‖s • p.1‖ := by
              rw [hdecomp]
              exact norm_add_le _ _
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)] at htri
            have hmul : s * ‖p.1‖ = ρ / 2 := by
              dsimp only [s]
              field_simp
            dsimp only [ρ₁] at hx
            linarith
          · intro x hx hpx
            rw [Metric.mem_closedBall, dist_eq_norm] at hx
            have hc₁_val : inner ℝ p.1 c₁ = p.2 + (ρ / 2) * ‖p.1‖ := by
              dsimp only [c₁, s]
              rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, heq]
              field_simp
            have hcs : |inner ℝ p.1 (x - c₁)| ≤ ‖p.1‖ * ‖x - c₁‖ :=
              abs_real_inner_le_norm p.1 (x - c₁)
            rw [inner_sub_right] at hcs
            have hbd : ‖p.1‖ * ‖x - c₁‖ ≤ ‖p.1‖ * (ρ / 4) :=
              mul_le_mul_of_nonneg_left hx (le_of_lt hNormPos)
            have hlo : -(‖p.1‖ * (ρ / 4)) ≤ inner ℝ p.1 x - inner ℝ p.1 c₁ := by
              linarith [(abs_le.mp hcs).1]
            have hprod : 0 < ρ * ‖p.1‖ := mul_pos hρ hNormPos
            linarith
        · let d : ℝ := |inner ℝ p.1 c - p.2|
          have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr heq)
          let ρ₁ : ℝ := min ρ (d / (2 * ‖p.1‖))
          have hρ₁ : 0 < ρ₁ := lt_min hρ (div_pos hd_pos (by positivity))
          refine ⟨c, ρ₁, hρ₁, Metric.closedBall_subset_closedBall (min_le_left _ _), ?_⟩
          intro x hx hpx
          rw [Metric.mem_closedBall, dist_eq_norm] at hx
          have hx_le : ‖x - c‖ ≤ d / (2 * ‖p.1‖) := le_trans hx (min_le_right _ _)
          have hcs : |inner ℝ p.1 (x - c)| ≤ ‖p.1‖ * ‖x - c‖ :=
            abs_real_inner_le_norm p.1 (x - c)
          rw [inner_sub_right, hpx, abs_sub_comm] at hcs
          have hmul : ‖p.1‖ * ‖x - c‖ ≤ d / 2 := by
            calc ‖p.1‖ * ‖x - c‖
                ≤ ‖p.1‖ * (d / (2 * ‖p.1‖)) :=
                  mul_le_mul_of_nonneg_left hx_le (le_of_lt hNormPos)
              _ = d / 2 := by field_simp
          dsimp only [d] at hmul
          linarith
      obtain ⟨c₁, ρ₁, hρ₁, hSub₁, hAvoid₁⟩ := hStep1
      obtain ⟨c', ρ', hρ', hSub₂, hAvoid₂⟩ := ih hRest c₁ ρ₁ hρ₁
      refine ⟨c', ρ', hρ', hSub₂.trans hSub₁, ?_⟩
      intro q hq x hx
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact hAvoid₁ x (hSub₂ hx)
      · exact hAvoid₂ q hmem x hx

  
  have hDenseVout : X_ext ⊆ closure V_out := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro δ hδ
    by_cases hxK : x ∈ K_half
    · rcases hxK with ⟨u, hu_le, rfl⟩
      have hu_half : plTorusDist u ≤ 1 / 2 := hu_le
      have hu_eq : plTorusDist u = 1 / 2 := by
        rcases lt_or_eq_of_le hu_half with hlt | heq
        · exfalso
          exact hx.2 (Set.mem_image_of_mem Ψ hlt)
        · exact heq
      let M : ℝ := max (|u 0|) (|u 1|)
      have hM_dist : |M - 2| ≤ 1 / 2 := by
        have hle : |M - 2| ≤ plTorusDist u := le_max_left _ _
        linarith
      have hM_lo : 3 / 2 ≤ M := by linarith [(abs_le.mp hM_dist).1]
      have hM_pos : 0 < M := by linarith
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      let radialScale : ℝ → R3 := fun lam =>
        let c : ℝ := (2 + lam * (M - 2)) / M
        BraidClosure.mkR3 (c * u 0) (c * u 1) (lam * u 2)
      have hRad1 : radialScale 1 = u := by
        ext i
        have hc1 : (2 + (1 : ℝ) * (M - 2)) / M = 1 := by
          have hnum : 2 + (1 : ℝ) * (M - 2) = M := by ring
          rw [hnum, div_self hM_ne]
        fin_cases i
        · change ((2 + (1 : ℝ) * (M - 2)) / M) * u 0 = u 0; rw [hc1, one_mul]
        · change ((2 + (1 : ℝ) * (M - 2)) / M) * u 1 = u 1; rw [hc1, one_mul]
        · change (1 : ℝ) * u 2 = u 2; rw [one_mul]
      have hRadCont : Continuous radialScale := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> dsimp [radialScale, BraidClosure.mkR3]
        · exact (((continuous_const.add (continuous_id.mul continuous_const)).div_const M).mul
            continuous_const)
        · exact (((continuous_const.add (continuous_id.mul continuous_const)).div_const M).mul
            continuous_const)
        · exact continuous_id.mul continuous_const
      have hRadIcc : ∀ lam ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
          plTorusDist (radialScale lam) = lam / 2 ∧ radialScale lam ∈ plSolidTorus 1 := by
        intro lam hlam
        rcases hlam with ⟨hlam_lo, hlam_hi⟩
        have hlam_nonneg : 0 ≤ lam := by linarith
        have hM2_lo : -(1 / 2 : ℝ) ≤ M - 2 := (abs_le.mp hM_dist).1
        have hnum_pos : 0 < 2 + lam * (M - 2) := by nlinarith
        have hc_pos : 0 < (2 + lam * (M - 2)) / M := div_pos hnum_pos hM_pos
        have hc_nonneg : 0 ≤ (2 + lam * (M - 2)) / M := le_of_lt hc_pos
        let c : ℝ := (2 + lam * (M - 2)) / M
        have hr0 : (radialScale lam) 0 = c * u 0 := rfl
        have hr1 : (radialScale lam) 1 = c * u 1 := rfl
        have hr2 : (radialScale lam) 2 = lam * u 2 := rfl
        have hmax_c : max (|c * u 0|) (|c * u 1|) = 2 + lam * (M - 2) := by
          rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ hc_nonneg]
          dsimp only [c, M]
          exact div_mul_cancel₀ _ hM_ne
        have hdist_eq : plTorusDist (radialScale lam) = lam / 2 := by
          dsimp only [plTorusDist]
          rw [hr0, hr1, hr2, hmax_c]
          have hsub : 2 + lam * (M - 2) - 2 = lam * (M - 2) := by ring
          rw [hsub, abs_mul, abs_mul, abs_of_nonneg hlam_nonneg,
            ← mul_max_of_nonneg _ _ hlam_nonneg]
          change lam * plTorusDist u = lam / 2
          rw [hu_eq]
          ring
        refine ⟨hdist_eq, ?_⟩
        change plTorusDist (radialScale lam) ≤ 1
        rw [hdist_eq]
        linarith
      let f : ℝ → R3 := fun lam => Ψ (radialScale lam)
      have hContOn_f : ContinuousOn f (Set.Icc (1 / 2 : ℝ) (3 / 2)) :=
        hPL.1.1.comp hRadCont.continuousOn (fun lam hlam => (hRadIcc lam hlam).2)
      have hContAt_f : ContinuousAt f 1 :=
        hContOn_f.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
      obtain ⟨ε_r, hε_r, hNear⟩ := Metric.continuousAt_iff.mp hContAt_f δ hδ
      let s : ℝ := min (ε_r / 2) (1 / 4)
      have hs_pos : 0 < s := lt_min (by linarith) (by norm_num)
      have hs_le1 : s ≤ ε_r / 2 := min_le_left _ _
      have hs_le2 : s ≤ 1 / 4 := min_le_right _ _
      let lam₀ : ℝ := 1 + s
      have hlam₀_Icc : lam₀ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) :=
        ⟨by dsimp [lam₀]; linarith, by dsimp [lam₀]; linarith⟩
      obtain ⟨hDistLam₀, huStar1⟩ := hRadIcc lam₀ hlam₀_Icc
      refine ⟨f lam₀, ⟨?_, ?_⟩, ?_⟩
      · exact hSubCube (Set.mem_image_of_mem Ψ huStar1)
      · rintro ⟨w, hw_half, hw_eq⟩
        have hw_le : plTorusDist w ≤ 1 / 2 := hw_half
        have hw1 : w ∈ plSolidTorus 1 := show plTorusDist w ≤ 1 by linarith
        have hu_eq_w : radialScale lam₀ = w := by
          calc radialScale lam₀ = Ψ_inv (Ψ (radialScale lam₀)) := (hPL.2.2.2.2.1 _ huStar1).symm
            _ = Ψ_inv (Ψ w) := by rw [hw_eq]
            _ = w := hPL.2.2.2.2.1 w hw1
        rw [hu_eq_w] at hDistLam₀
        dsimp only [lam₀] at hDistLam₀
        linarith
      · have hf1 : f 1 = Ψ u := by
          dsimp only [f]
          rw [hRad1]
        rw [← hf1, dist_comm]
        apply hNear
        rw [Real.dist_eq]
        have hsub : lam₀ - 1 = s := by dsimp [lam₀]; ring
        rw [hsub, abs_of_pos hs_pos]
        linarith
    · obtain ⟨ε_K, hε_K, hBallK⟩ := Metric.isOpen_iff.mp hClosedK.isOpen_compl x hxK
      let η : ℝ := min δ ε_K
      have hη_pos : 0 < η := lt_min hδ hε_K
      have hη_le1 : η ≤ δ := min_le_left _ _
      have hη_le2 : η ≤ ε_K := min_le_right _ _
      let D : ℝ := ‖x‖ + 1
      have hD_pos : 0 < D := by dsimp only [D]; linarith [norm_nonneg x]
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      let t : ℝ := min (1 / 2) (η / (2 * D))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hη_pos (by positivity))
      have ht_le1 : t ≤ 1 / 2 := min_le_left _ _
      have ht_le2 : t ≤ η / (2 * D) := min_le_right _ _
      have h1t_nonneg : 0 ≤ 1 - t := by linarith
      let z : R3 := (1 - t) • x
      have hDistXZ : dist x z < η := by
        rw [dist_eq_norm]
        have hsub : x - z = t • x := by
          dsimp only [z]
          rw [sub_smul, one_smul]
          abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hltD : ‖x‖ < D := by dsimp only [D]; linarith
        have h1 : t * ‖x‖ < t * D := mul_lt_mul_of_pos_left hltD ht_pos
        have h2 : t * D ≤ (η / (2 * D)) * D := mul_le_mul_of_nonneg_right ht_le2 (le_of_lt hD_pos)
        have h3 : (η / (2 * D)) * D = η / 2 := by field_simp
        linarith
      refine ⟨z, ⟨?_, ?_⟩, lt_of_lt_of_le hDistXZ hη_le1⟩
      · intro i
        have hzi : z i = (1 - t) * x i := rfl
        rw [hzi, abs_mul, abs_of_nonneg h1t_nonneg]
        have hle : (1 - t) * |x i| ≤ (1 - t) * R_box :=
          mul_le_mul_of_nonneg_left (hx.1 i) h1t_nonneg
        have hpos_tR : 0 < t * R_box := mul_pos ht_pos hR_box
        linarith
      · have hz_ball : z ∈ Metric.ball x ε_K := by
          rw [Metric.mem_ball, dist_comm]
          exact lt_of_lt_of_le hDistXZ hη_le2
        exact hBallK hz_ball

  
  let isExtSig : List Bool → Bool := fun σ =>
    decide ((interior (polyCellSet (chamberCell σ))).Nonempty ∧
      Disjoint (interior (polyCellSet (chamberCell σ))) K_half)
  let validSigs : List (List Bool) := (allBoolLists planes.length).filter isExtSig
  let cells_ext : List PolyCell3 := validSigs.map chamberCell
  let U_cov : Set R3 := {x : R3 | ∃ C ∈ cells_ext, x ∈ polyCellSet C}

  have hPartExt : IsPolyCellPartition X_ext cells_ext := by
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      rcases List.mem_map.mp hC with ⟨σ, hσ, rfl⟩
      exact (of_decide_eq_true (List.mem_filter.mp hσ).2).1
    · intro i j hij
      have hNodupValid : validSigs.Nodup := (hAllBool planes.length).1.filter isExtSig
      have hi : i.val < validSigs.length := by simpa only [cells_ext, List.length_map] using i.isLt
      have hj : j.val < validSigs.length := by simpa only [cells_ext, List.length_map] using j.isLt
      change Disjoint (interior (polyCellSet (cells_ext[i.val]'i.isLt)))
                      (interior (polyCellSet (cells_ext[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map]
      have hσ_ne : validSigs[i.val]'hi ≠ validSigs[j.val]'hj := by
        intro hEq
        have hIdxEq : i.val = j.val := (hNodupValid.getElem_inj_iff).mp hEq
        exact hij (Fin.ext hIdxEq)
      exact hDisjChambers
        (validSigs[i.val]'hi) (List.mem_filter.mp (List.getElem_mem _)).1
        (validSigs[j.val]'hj) (List.mem_filter.mp (List.getElem_mem _)).1
        hσ_ne
    · apply Set.Subset.antisymm
      · have hVout_sub : V_out ⊆ U_cov := by
          intro z hz
          dsimp only [U_cov]
          rw [← (hClosedUnion cells_ext).closure_eq, Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨r₀, hr₀, hBallV⟩ := Metric.isOpen_iff.mp hOpenVout z hz
          let r : ℝ := min ε r₀
          have hr : 0 < r := lt_min hε hr₀
          obtain ⟨w, ρ', hρ', hSubBall, hAvoidW⟩ :=
            hClosedBallAvoid planes hPlanesNZ z (r / 2) (by linarith)
          have hw_in_r2 : w ∈ Metric.closedBall z (r / 2) :=
            hSubBall (Metric.mem_closedBall_self (le_of_lt hρ'))
          have hw_ball : w ∈ Metric.ball z r :=
            Metric.closedBall_subset_ball (by linarith) hw_in_r2
          have hw_Vout : w ∈ V_out :=
            hBallV (Metric.ball_subset_ball (min_le_right _ _) hw_ball)
          have hw_avoid : ∀ p ∈ planes, inner ℝ p.1 w ≠ p.2 :=
            fun p hp => hAvoidW p hp w (Metric.mem_closedBall_self (le_of_lt hρ'))
          let σ : List Bool := planes.map (fun p => decide (inner ℝ p.1 w ≤ p.2))
          have hσ_len : σ.length = planes.length := List.length_map _
          have hσ_all : σ ∈ allBoolLists planes.length := ((hAllBool planes.length).2 σ).mpr hσ_len
          have hw_int : w ∈ interior (polyCellSet (chamberCell σ)) := by
            rw [hIntChamber σ]
            intro q hq
            rcases List.mem_append.mp hq with hqC | hqZ
            · have hw_cube : w ∈ strictCell cubeCell := by
                rw [hCubeStrict]
                exact hw_Vout.1
              exact hw_cube q hqC
            · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hqZ
              have hk1 : k < σ.length := by rw [List.length_zipWith] at hk; omega
              have hk2 : k < planes.length := by rw [List.length_zipWith] at hk; omega
              rw [List.getElem_zipWith]
              have hσk : σ[k]'hk1 = decide (inner ℝ (planes[k]'hk2).1 w ≤ (planes[k]'hk2).2) := by
                simp [σ]
              rw [hσk]
              have hp_mem : planes[k]'hk2 ∈ planes := List.getElem_mem _
              by_cases hle : inner ℝ (planes[k]'hk2).1 w ≤ (planes[k]'hk2).2
              · simp only [decide_eq_true hle, signPlane, ↓reduceIte]
                exact lt_of_le_of_ne hle (hw_avoid _ hp_mem)
              · simp only [decide_eq_false hle, signPlane, Bool.false_eq_true, ↓reduceIte,
                  inner_neg_left]
                linarith [not_le.mp hle]
          have hDisjSigK : Disjoint (interior (polyCellSet (chamberCell σ))) K_half := by
            rw [Set.disjoint_left]
            intro q hq_int hq_K
            rw [hIntChamber σ] at hq_int
            have hq_set : q ∈ {x : R3 | ∃ H ∈ cells_half, x ∈ polyCellSet H} := by
              dsimp only [K_half] at hq_K
              rwa [← hPartHalf.2.2]
            rcases hq_set with ⟨H, hH, hqH⟩
            have hwH : w ∈ polyCellSet H := by
              intro p hp
              by_cases hp0 : p.1 = 0
              · obtain ⟨x₀, hx₀⟩ := hPartHalf.1 H hH
                have hx₀_le : inner ℝ p.1 x₀ ≤ p.2 := interior_subset hx₀ p hp
                rw [hp0, inner_zero_left] at hx₀_le ⊢
                exact hx₀_le
              · have hp_planes : p ∈ planes :=
                  List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨H, hH, hp⟩, decide_eq_true hp0⟩
                by_cases hle : inner ℝ p.1 w ≤ p.2
                · exact hle
                · exfalso
                  obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hp_planes
                  have hk_z : k < (List.zipWith signPlane σ planes).length := by
                    rw [List.length_zipWith, hσ_len, min_self]
                    exact hk
                  have hmem_z : (List.zipWith signPlane σ planes)[k]'hk_z ∈ chamberCell σ :=
                    List.mem_append_right _ (List.getElem_mem _)
                  have hq_lt := hq_int _ hmem_z
                  rw [List.getElem_zipWith] at hq_lt
                  have hσk : σ[k]'(hσ_len.symm ▸ hk) = false := by
                    dsimp only [σ]
                    rw [List.getElem_map, hk_eq]
                    exact decide_eq_false hle
                  rw [hσk, hk_eq] at hq_lt
                  simp only [signPlane, Bool.false_eq_true, ↓reduceIte, inner_neg_left] at hq_lt
                  have hqp_le : inner ℝ p.1 q ≤ p.2 := hqH p hp
                  linarith
            have hwK : w ∈ K_half := by
              dsimp only [K_half]
              rw [hPartHalf.2.2]
              exact ⟨H, hH, hwH⟩
            exact hw_Vout.2 hwK
          have hσ_valid : σ ∈ validSigs :=
            List.mem_filter.mpr ⟨hσ_all, decide_eq_true ⟨⟨w, hw_int⟩, hDisjSigK⟩⟩
          have hC_mem : chamberCell σ ∈ cells_ext :=
            List.mem_map.mpr ⟨σ, hσ_valid, rfl⟩
          have hDistZW : dist z w < ε := by
            rw [dist_comm]
            exact lt_of_lt_of_le (Metric.mem_ball.mp hw_ball) (min_le_left _ _)
          exact ⟨w, ⟨chamberCell σ, hC_mem, interior_subset hw_int⟩, hDistZW⟩
        exact hDenseVout.trans (closure_minimal hVout_sub (hClosedUnion cells_ext))
      · rintro x ⟨C, hC, hxC⟩
        rcases List.mem_map.mp hC with ⟨σ, hσ, rfl⟩
        obtain ⟨hNE, hDisjK⟩ := of_decide_eq_true (List.mem_filter.mp hσ).2
        exact hSubExtChamber σ hNE (hDisjK.mono_right hO_sub_K) hxC

  have hCellsNe : cells_ext ≠ [] := by
    let x_bdry : R3 := BraidClosure.mkR3 R_box 0 0
    have hx_cube : x_bdry ∈ closedCube3 R_box := by
      intro i
      fin_cases i
      · change |R_box| ≤ R_box; rw [abs_of_pos hR_box]
      · change |(0 : ℝ)| ≤ R_box; rw [abs_zero]; exact le_of_lt hR_box
      · change |(0 : ℝ)| ≤ R_box; rw [abs_zero]; exact le_of_lt hR_box
    have hx_not_O : x_bdry ∉ O_half := by
      rintro ⟨u, hu, hΨu⟩
      have hu_lt : plTorusDist u < 1 / 2 := hu
      have hu1 : u ∈ plSolidTorus 1 := show plTorusDist u ≤ 1 by linarith
      have hx_open : x_bdry ∈ openCube3 R_box := by
        rw [← hΨu]
        exact hSubCube (Set.mem_image_of_mem Ψ hu1)
      have h0 : |x_bdry 0| < R_box := hx_open 0
      change |R_box| < R_box at h0
      rw [abs_of_pos hR_box] at h0
      linarith
    have hx_ext : x_bdry ∈ X_ext := ⟨hx_cube, hx_not_O⟩
    rw [hPartExt.2.2] at hx_ext
    rcases hx_ext with ⟨C, hC, _⟩
    exact List.ne_nil_of_mem hC

  exact ⟨cells_ext, hCellsNe, hPartExt⟩

