import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem model_shell_96tet_bijections_and_retractions : (∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ plTorusBdry r, modelBdryRescale r r u = u) ∧
    (∀ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₃ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ u ∈ plTorusBdry r₁,
        modelBdryRescale r₂ r₃ (modelBdryRescale r₁ r₂ u) = modelBdryRescale r₁ r₃ u) ∧
    (∀ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1,
      Set.MapsTo (modelBdryRescale r₁ r₂) (plTorusBdry r₁) (plTorusBdry r₂)) ∧
    (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ < 1 →
      IsPolyCellPartition (plTorusShell r₁ r₂)
        (allShellIndices.map (fun idx => tetCell (shellTet r₁ r₂ idx)))) ∧
    (∀ r₁ r₂ r₁' r₂' : ℝ,
      0 < r₁ → r₁ < r₂ → r₂ < 1 → 0 < r₁' → r₁' < r₂' → r₂' < 1 →
      ∃ Ψ Ψ_inv : R3 → R3,
        HasOrientedPAOn 1 (plTorusShell r₁ r₂) Ψ ∧
        HasOrientedPAOn 1 (plTorusShell r₁' r₂') Ψ_inv ∧
        IsPLHomeoOn (plTorusShell r₁ r₂) (plTorusShell r₁' r₂') Ψ Ψ_inv ∧
        (∀ u ∈ plTorusShell r₁ r₂,
          plTorusDist (Ψ u) = r₁' + (r₂' - r₁') / (r₂ - r₁) * (plTorusDist u - r₁)) ∧
        (∀ u ∈ plTorusBdry r₁, Ψ u = modelBdryRescale r₁ r₁' u) ∧
        (∀ u ∈ plTorusBdry r₂, Ψ u = modelBdryRescale r₂ r₂' u) ∧
        (∀ u ∈ plTorusShell r₁ r₂, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (1 - t) • u + t • Ψ u ∈ plTorusShell (min r₁ r₁') (max r₂ r₂'))) ∧
    (∀ r₁ r₂ r₁' r₂' : ℝ,
      0 < r₁ → r₁ < r₂ → r₂ < 1 → 0 < r₁' → r₁' < r₂' → r₂' < 1 →
      ∃ ℱ ℱ_inv : R3 → R3,
        HasOrientedPAOn (-1) (plTorusShell r₁ r₂) ℱ ∧
        HasOrientedPAOn (-1) (plTorusShell r₁' r₂') ℱ_inv ∧
        IsPLHomeoOn (plTorusShell r₁ r₂) (plTorusShell r₁' r₂') ℱ ℱ_inv ∧
        (∀ u ∈ plTorusShell r₁ r₂,
          plTorusDist (ℱ u) = r₂' - (r₂' - r₁') / (r₂ - r₁) * (plTorusDist u - r₁)) ∧
        (∀ u ∈ plTorusBdry r₁, ℱ u = modelBdryRescale r₁ r₂' u) ∧
        (∀ u ∈ plTorusBdry r₂, ℱ u = modelBdryRescale r₂ r₁' u)) ∧
    (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ < 1 →
      ∃ π_lo π_hi : R3 → R3,
        IsPiecewiseAffineMapOn (plTorusShell r₁ r₂) π_lo ∧
        IsPiecewiseAffineMapOn (plTorusShell r₁ r₂) π_hi ∧
        Set.MapsTo π_lo (plTorusShell r₁ r₂) (plTorusBdry r₁) ∧
        Set.MapsTo π_hi (plTorusShell r₁ r₂) (plTorusBdry r₂) ∧
        (∀ u ∈ plTorusBdry r₁, π_lo u = u) ∧
        (∀ u ∈ plTorusBdry r₂, π_hi u = u) ∧
        (∀ u ∈ plTorusBdry r₂, π_lo u = modelBdryRescale r₂ r₁ u) ∧
        (∀ u ∈ plTorusBdry r₁, π_hi u = modelBdryRescale r₁ r₂ u) ∧
        (∀ u ∈ plTorusShell r₁ r₂, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (1 - t) • u + t • π_lo u ∈ plTorusShell r₁ r₂ ∧
          (1 - t) • u + t • π_hi u ∈ plTorusShell r₁ r₂)) ∧
    IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (5 / 8)) modelCollarBaseProj ∧
    Set.MapsTo modelCollarBaseProj (plTorusShell (1 / 2) (5 / 8)) (plTorusBdry (1 / 2)) ∧
    (∀ u ∈ plTorusBdry (1 / 2), ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      modelCollarPrismExt (u, s) ∈ plTorusShell (1 / 2) (5 / 8) ∧
      modelCollarBaseProj (modelCollarPrismExt (u, s)) = u ∧
      modelCollarHeight (modelCollarPrismExt (u, s)) = s) ∧
    (∀ w ∈ plTorusShell (1 / 2) (5 / 8),
      modelCollarPrismExt (modelCollarBaseProj w, modelCollarHeight w) = w) ∧
    (∀ u ∈ plTorusBdry (1 / 2),
      modelCollarPrismExt (u, 0) = u ∧
      modelCollarPrismExt (u, 1 / 2) = modelBdryRescale (1 / 2) (5 / 8) u) :=
by
  have hS2_fn : Unit →
      ((∀ T : Tet3, 0 < tetDet T →
        (∀ x : R3,
          tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 ∧
          x = tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
              tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2) ∧
        (∀ b₀ b₁ b₂ b₃ : ℝ, b₀ + b₁ + b₂ + b₃ = 1 →
          let x := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
          tetBary0 T x = b₀ ∧ tetBary1 T x = b₁ ∧ tetBary2 T x = b₂ ∧ tetBary3 T x = b₃) ∧
        (∀ x : R3, x ∈ polyCellSet (tetCell T) ↔
          0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x) ∧
        (∀ x : R3, x ∈ interior (polyCellSet (tetCell T)) →
          0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x) ∧
        (interior (polyCellSet (tetCell T))).Nonempty ∧
        (∀ S : Tet3,
          LinearMap.det (tetAffineMap T S).linear = tetDet S / tetDet T ∧
          ∀ x : R3, tetAffineMap T S x =
            tetBary0 T x • S.1 + tetBary1 T x • S.2.1 +
            tetBary2 T x • S.2.2.1 + tetBary3 T x • S.2.2.2) ∧
        (∀ (idx : ShellIdx) (Q : ShellVertLay → R3) (x : R3),
          tetAffineMap T (evalShellTet Q idx) x =
            ms96_evalWeights (ms96_baryWeight idx
              (tetBary0 T x) (tetBary1 T x) (tetBary2 T x) (tetBary3 T x)) Q)) ∧
      (∀ n : ℕ,
        (∀ u : R3, ((rotZ90)^[n]) (((ms96_rotZ90Inv)^[n]) u) = u ∧
                   ((ms96_rotZ90Inv)^[n]) (((rotZ90)^[n]) u) = u) ∧
        (∀ u y : R3, ∀ α β : ℝ,
          ((rotZ90)^[n]) (α • u + β • y) = α • ((rotZ90)^[n]) u + β • ((rotZ90)^[n]) y) ∧
        (∀ u : R3, plTorusDist (((rotZ90)^[n]) u) = plTorusDist u) ∧
        (∀ T : Tet3, tetDet (ms96_rotTet n T) = tetDet T ∧
          ∀ x : R3,
            (((rotZ90)^[n]) x ∈ polyCellSet (tetCell (ms96_rotTet n T)) ↔
              x ∈ polyCellSet (tetCell T)) ∧
            (((rotZ90)^[n]) x ∈ interior (polyCellSet (tetCell (ms96_rotTet n T))) ↔
              x ∈ interior (polyCellSet (tetCell T))))) ∧
      (Continuous ms96_symXZ ∧
        (∀ u : R3, ms96_symXZ (ms96_symXZ u) = u ∧ plTorusDist (ms96_symXZ u) = plTorusDist u) ∧
        (∀ u y : R3, ∀ α β : ℝ, ms96_symXZ (α • u + β • y) = α • ms96_symXZ u + β • ms96_symXZ y) ∧
        (∃ L_sym : R3 →ₗ[ℝ] R3, LinearMap.det L_sym = 1 ∧ ∀ u : R3, ms96_symXZ u = L_sym u) ∧
        (∀ T : Tet3, tetDet (ms96_symXZTet T) = tetDet T ∧
          ∀ x : R3,
            (ms96_symXZ x ∈ polyCellSet (tetCell (ms96_symXZTet T)) ↔
              x ∈ polyCellSet (tetCell T)) ∧
            (ms96_symXZ x ∈ interior (polyCellSet (tetCell (ms96_symXZTet T))) ↔
              x ∈ interior (polyCellSet (tetCell T))))) ∧
      (∀ (r_a r_b t : ℝ) (k j : Fin 4),
        (1 - t) • shellVert r_a k j + t • shellVert r_b k j =
          shellVert ((1 - t) * r_a + t * r_b) k j ∧
        rotZ90 (shellVert r_a k j) = shellVert r_a (nextCornerIdx k) j ∧
        ms96_symXZ (shellVert r_a k j) = shellVert r_a (ms96_flipIdx4 k) (ms96_flipIdx4 j)) ∧
      (∀ (r₁ r₂ : ℝ), 0 < r₁ → r₁ < r₂ → r₂ < 1 →
        ∀ idx ∈ allShellIndices,
          0 < tetDet (shellTet r₁ r₂ idx) ∧ tetDet (shellTet r₂ r₁ idx) < 0) ∧
      (∀ (r_a r_b : ℝ) (idx : ShellIdx),
        let (k, j, h, m) := idx
        let idx_star : ShellIdx :=
          (ms96_negIdx4 k, ms96_negIdx4 j, ⟨1 - h.val, by omega⟩, ⟨2 - m.val, by omega⟩)
        let T_star := shellTet r_b r_a idx_star
        ms96_symXZTet (shellTet r_a r_b idx) =
          if (h.val + m.val) % 2 = 0 then
            (T_star.2.2.2, T_star.2.2.1, T_star.1, T_star.2.1)
          else
            (T_star.2.2.1, T_star.2.2.2, T_star.2.1, T_star.1))) := fun u_dummy => by
    clear u_dummy
    have hFin2 : ∀ x : Fin 2, x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by decide
    have hFin3 : ∀ x : Fin 3,
        x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by decide
    have hFin4 : ∀ x : Fin 4,
        x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨ x = ⟨3, by decide⟩ :=
      by decide
    have hInner : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
      intro u v
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [mul_comm]
    have hContCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCross0 : ∀ u v : R3, (crossR3 u v) 0 = u 1 * v 2 - u 2 * v 1 := fun _ _ => rfl
    have hCross1 : ∀ u v : R3, (crossR3 u v) 1 = u 2 * v 0 - u 0 * v 2 := fun _ _ => rfl
    have hCross2 : ∀ u v : R3, (crossR3 u v) 2 = u 0 * v 1 - u 1 * v 0 := fun _ _ => rfl
    have hInnerCross : ∀ u v w : R3, inner ℝ (crossR3 v w) u = det3Vec u v w := by
      intro u v w
      rw [hInner, hCross0, hCross1, hCross2]
      dsimp [det3Vec]
      ring
    have hBasisDet : ∀ L : R3 →ₗ[ℝ] R3,
        LinearMap.det L =
          det3Vec (L (BraidClosure.mkR3 1 0 0)) (L (BraidClosure.mkR3 0 1 0))
            (L (BraidClosure.mkR3 0 0 1)) := by
      intro L
      let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      have hb0 : b 0 = BraidClosure.mkR3 1 0 0 := by
        ext i; rcases hFin3 i with rfl | rfl | rfl <;> simp [b, BraidClosure.mkR3, PiLp.single_apply]
      have hb1 : b 1 = BraidClosure.mkR3 0 1 0 := by
        ext i; rcases hFin3 i with rfl | rfl | rfl <;> simp [b, BraidClosure.mkR3, PiLp.single_apply]
      have hb2 : b 2 = BraidClosure.mkR3 0 0 1 := by
        ext i; rcases hFin3 i with rfl | rfl | rfl <;> simp [b, BraidClosure.mkR3, PiLp.single_apply]
      have hRepr : ∀ (v : R3) (i : Fin 3), (b.repr v) i = v i := by
        intro v i
        simp [b]
      rw [← LinearMap.det_toMatrix b L, Matrix.det_fin_three]
      simp only [LinearMap.toMatrix_apply, hRepr, hb0, hb1, hb2, det3Vec]
      ring
    have hDeltaEval : ∀ (v₀ : ShellVertLay) (c : ℝ) (Q : ShellVertLay → R3),
        ms96_evalWeights (fun vl => if vl = v₀ then c else 0) Q = c • Q v₀ := by
      intro v₀ c Q
      rcases v₀ with ⟨⟨k₀, j₀⟩, l₀⟩
      dsimp only [ms96_evalWeights]
      have h1 : ∀ k : Fin 4, ∀ j : Fin 4,
          (∑ lay : Fin 2, (if ((k, j), lay) = ((k₀, j₀), l₀) then c else 0) • Q ((k, j), lay)) =
            if (k, j) = (k₀, j₀) then c • Q ((k₀, j₀), l₀) else 0 := by
        intro k j
        by_cases hkj : (k, j) = (k₀, j₀)
        · rcases Prod.mk.inj hkj with ⟨rfl, rfl⟩
          simp only [Prod.mk.injEq, true_and, and_self, ↓reduceIte, ite_smul, zero_smul,
            Fintype.sum_ite_eq']
        · simp only [Prod.mk.injEq, show ¬(k = k₀ ∧ j = j₀) from fun h => hkj (Prod.ext h.1 h.2),
            false_and, ↓reduceIte, zero_smul, Finset.sum_const_zero]
      simp_rw [h1]
      have h2 : ∀ k : Fin 4,
          (∑ j : Fin 4, if (k, j) = (k₀, j₀) then c • Q ((k₀, j₀), l₀) else 0) =
            if k = k₀ then c • Q ((k₀, j₀), l₀) else 0 := by
        intro k
        by_cases hk : k = k₀
        · subst hk
          simp only [Prod.mk.injEq, true_and, ↓reduceIte, Fintype.sum_ite_eq']
        · simp only [Prod.mk.injEq, hk, false_and, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [h2, Fintype.sum_ite_eq']
    have hS2_1 : ∀ T : Tet3, 0 < tetDet T →
        (∀ x : R3,
          tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 ∧
          x = tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
              tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2) ∧
        (∀ b₀ b₁ b₂ b₃ : ℝ, b₀ + b₁ + b₂ + b₃ = 1 →
          let x := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
          tetBary0 T x = b₀ ∧ tetBary1 T x = b₁ ∧ tetBary2 T x = b₂ ∧ tetBary3 T x = b₃) ∧
        (∀ x : R3, x ∈ polyCellSet (tetCell T) ↔
          0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x) ∧
        (∀ x : R3, x ∈ interior (polyCellSet (tetCell T)) →
          0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x) ∧
        (interior (polyCellSet (tetCell T))).Nonempty ∧
        (∀ S : Tet3,
          LinearMap.det (tetAffineMap T S).linear = tetDet S / tetDet T ∧
          ∀ x : R3, tetAffineMap T S x =
            tetBary0 T x • S.1 + tetBary1 T x • S.2.1 +
            tetBary2 T x • S.2.2.1 + tetBary3 T x • S.2.2.2) ∧
        (∀ (idx : ShellIdx) (Q : ShellVertLay → R3) (x : R3),
          tetAffineMap T (evalShellTet Q idx) x =
            ms96_evalWeights (ms96_baryWeight idx
              (tetBary0 T x) (tetBary1 T x) (tetBary2 T x) (tetBary3 T x)) Q) := by
      intro T hDetPos
      have hDetNe : tetDet T ≠ 0 := ne_of_gt hDetPos
      let e₁ := T.2.1 - T.1
      let e₂ := T.2.2.1 - T.1
      let e₃ := T.2.2.2 - T.1
      have hN11 : inner ℝ (tetNormal1 T) e₁ = tetDet T := hInnerCross e₁ e₂ e₃
      have hN12 : inner ℝ (tetNormal1 T) e₂ = 0 := by
        rw [tetNormal1, hInnerCross]; dsimp [det3Vec, e₁, e₂, e₃]; ring
      have hN13 : inner ℝ (tetNormal1 T) e₃ = 0 := by
        rw [tetNormal1, hInnerCross]; dsimp [det3Vec, e₁, e₂, e₃]; ring
      have hN21 : inner ℝ (tetNormal2 T) e₁ = 0 := by
        rw [tetNormal2, hInnerCross]; dsimp [det3Vec, e₁, e₂, e₃]; ring
      have hN22 : inner ℝ (tetNormal2 T) e₂ = tetDet T := by
        rw [tetNormal2, hInnerCross]; dsimp [tetDet, det3Vec, e₁, e₂, e₃]; ring
      have hN23 : inner ℝ (tetNormal2 T) e₃ = 0 := by
        rw [tetNormal2, hInnerCross]; dsimp [det3Vec, e₁, e₂, e₃]; ring
      have hN31 : inner ℝ (tetNormal3 T) e₁ = 0 := by
        rw [tetNormal3, hInnerCross]; dsimp [det3Vec, e₁, e₂, e₃]; ring
      have hN32 : inner ℝ (tetNormal3 T) e₂ = 0 := by
        rw [tetNormal3, hInnerCross]; dsimp [det3Vec, e₁, e₂, e₃]; ring
      have hN33 : inner ℝ (tetNormal3 T) e₃ = tetDet T := by
        rw [tetNormal3, hInnerCross]; dsimp [tetDet, det3Vec, e₁, e₂, e₃]; ring
      have hCramer : ∀ (w : R3) (i : Fin 3),
          tetDet T * w i =
            inner ℝ (tetNormal1 T) w * e₁ i +
            inner ℝ (tetNormal2 T) w * e₂ i +
            inner ℝ (tetNormal3 T) w * e₃ i := by
        intro w i
        rw [tetNormal1, tetNormal2, tetNormal3, hInnerCross, hInnerCross, hInnerCross]
        rcases hFin3 i with rfl | rfl | rfl <;> (dsimp [tetDet, det3Vec, e₁, e₂, e₃]; ring)
      have hPart1 : ∀ x : R3,
          tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 ∧
          x = tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
              tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 := by
        intro x
        refine ⟨by dsimp [tetBary0]; ring, ?_⟩
        have hSub : x - T.1 =
            tetBary1 T x • e₁ + tetBary2 T x • e₂ + tetBary3 T x • e₃ := by
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tetBary1, tetBary2, tetBary3]
          have hcr := hCramer (x - T.1) i
          field_simp [hDetNe]
          linarith
        have hEq : T.1 + (tetBary1 T x • e₁ + tetBary2 T x • e₂ + tetBary3 T x • e₃) =
            tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
              tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 := by
          dsimp [tetBary0, e₁, e₂, e₃]
          module
        calc x = T.1 + (x - T.1) := (add_sub_cancel T.1 x).symm
          _ = T.1 + (tetBary1 T x • e₁ + tetBary2 T x • e₂ + tetBary3 T x • e₃) := by rw [hSub]
          _ = _ := hEq
      have hPart2 : ∀ b₀ b₁ b₂ b₃ : ℝ, b₀ + b₁ + b₂ + b₃ = 1 →
          let x := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
          tetBary0 T x = b₀ ∧ tetBary1 T x = b₁ ∧ tetBary2 T x = b₂ ∧ tetBary3 T x = b₃ := by
        intro b₀ b₁ b₂ b₃ hSum x
        have hxSub : x - T.1 = b₁ • e₁ + b₂ • e₂ + b₃ • e₃ := by
          have hb₀ : b₀ = 1 - b₁ - b₂ - b₃ := by linarith
          dsimp [x, e₁, e₂, e₃]
          rw [hb₀]
          module
        have hb1 : tetBary1 T x = b₁ := by
          dsimp [tetBary1]
          rw [hxSub, inner_add_right, inner_add_right,
              inner_smul_right, inner_smul_right, inner_smul_right,
              hN11, hN12, hN13]
          field_simp [hDetNe]; ring
        have hb2 : tetBary2 T x = b₂ := by
          dsimp [tetBary2]
          rw [hxSub, inner_add_right, inner_add_right,
              inner_smul_right, inner_smul_right, inner_smul_right,
              hN21, hN22, hN23]
          field_simp [hDetNe]; ring
        have hb3 : tetBary3 T x = b₃ := by
          dsimp [tetBary3]
          rw [hxSub, inner_add_right, inner_add_right,
              inner_smul_right, inner_smul_right, inner_smul_right,
              hN31, hN32, hN33]
          field_simp [hDetNe]; ring
        have hb0 : tetBary0 T x = b₀ := by
          dsimp [tetBary0]
          rw [hb1, hb2, hb3]
          linarith
        exact ⟨hb0, hb1, hb2, hb3⟩
      have hPart3 : ∀ x : R3, x ∈ polyCellSet (tetCell T) ↔
          0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x := by
        intro x
        simp only [polyCellSet, tetCell, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, inner_neg_left, Set.mem_setOf_eq]
        have hI1 : (-inner ℝ (tetNormal1 T) x ≤ -inner ℝ (tetNormal1 T) T.1) ↔
            0 ≤ tetBary1 T x := by
          dsimp [tetBary1]
          rw [div_nonneg_iff]
          have hSubI : inner ℝ (tetNormal1 T) (x - T.1) =
              inner ℝ (tetNormal1 T) x - inner ℝ (tetNormal1 T) T.1 := inner_sub_right _ _ _
          rw [hSubI]
          constructor
          · intro h; left; exact ⟨by linarith, le_of_lt hDetPos⟩
          · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
        have hI2 : (-inner ℝ (tetNormal2 T) x ≤ -inner ℝ (tetNormal2 T) T.1) ↔
            0 ≤ tetBary2 T x := by
          dsimp [tetBary2]
          rw [div_nonneg_iff, inner_sub_right]
          constructor
          · intro h; left; exact ⟨by linarith, le_of_lt hDetPos⟩
          · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
        have hI3 : (-inner ℝ (tetNormal3 T) x ≤ -inner ℝ (tetNormal3 T) T.1) ↔
            0 ≤ tetBary3 T x := by
          dsimp [tetBary3]
          rw [div_nonneg_iff, inner_sub_right]
          constructor
          · intro h; left; exact ⟨by linarith, le_of_lt hDetPos⟩
          · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
        have hI0 : (inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T) ↔
            0 ≤ tetBary0 T x := by
          have h0_eq : inner ℝ (tetNormal0 T) x - inner ℝ (tetNormal0 T) T.1 =
              (1 - tetBary0 T x) * tetDet T := by
            rw [← inner_sub_right, tetNormal0, inner_add_left, inner_add_left]
            dsimp [tetBary0, tetBary1, tetBary2, tetBary3]
            field_simp [hDetNe]; ring
          constructor
          · intro h
            have hle : (1 - tetBary0 T x) * tetDet T ≤ 1 * tetDet T := by linarith
            have hle' := le_of_mul_le_mul_right hle hDetPos
            linarith
          · intro h
            have hmul : (1 - tetBary0 T x) * tetDet T ≤ 1 * tetDet T :=
              mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hDetPos)
            linarith
        rw [hI1, hI2, hI3, hI0]
        tauto
      have hPart4 : ∀ x : R3, x ∈ interior (polyCellSet (tetCell T)) →
          0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x := by
        intro x hx
        obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
        have hStep : ∀ v : R3, ∃ η : ℝ, 0 < η ∧ x + η • v ∈ polyCellSet (tetCell T) := by
          intro v
          let η : ℝ := ε / (2 * (‖v‖ + 1))
          have hDen : 0 < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
          have hη : 0 < η := div_pos hε hDen
          refine ⟨η, hη, hBall ?_⟩
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt hη)]
          have hlt : η * ‖v‖ < η * (2 * (‖v‖ + 1)) :=
            mul_lt_mul_of_pos_left (by linarith [norm_nonneg v]) hη
          have hcancel : η * (2 * (‖v‖ + 1)) = ε := div_mul_cancel₀ ε (ne_of_gt hDen)
          linarith
        obtain ⟨bSum, hxRec⟩ := hPart1 x
        refine ⟨?_, ?_, ?_, ?_⟩
        · obtain ⟨η, hη, hMem⟩ := hStep e₁
          have hEqPt : x + η • e₁ =
              (tetBary0 T x - η) • T.1 + (tetBary1 T x + η) • T.2.1 +
                tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 := by
            conv_lhs => rw [hxRec]
            dsimp [e₁]; module
          have hB := hPart2 (tetBary0 T x - η) (tetBary1 T x + η) (tetBary2 T x) (tetBary3 T x)
            (by linarith)
          dsimp only at hB
          rw [← hEqPt] at hB
          have hGe := (hPart3 (x + η • e₁)).mp hMem
          linarith [hB.1, hGe.1]
        · obtain ⟨η, hη, hMem⟩ := hStep (-e₁)
          have hEqPt : x + η • (-e₁) =
              (tetBary0 T x + η) • T.1 + (tetBary1 T x - η) • T.2.1 +
                tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 := by
            conv_lhs => rw [hxRec]
            dsimp [e₁]; module
          have hB := hPart2 (tetBary0 T x + η) (tetBary1 T x - η) (tetBary2 T x) (tetBary3 T x)
            (by linarith)
          dsimp only at hB
          rw [← hEqPt] at hB
          have hGe := (hPart3 (x + η • (-e₁))).mp hMem
          linarith [hB.2.1, hGe.2.1]
        · obtain ⟨η, hη, hMem⟩ := hStep (-e₂)
          have hEqPt : x + η • (-e₂) =
              (tetBary0 T x + η) • T.1 + tetBary1 T x • T.2.1 +
                (tetBary2 T x - η) • T.2.2.1 + tetBary3 T x • T.2.2.2 := by
            conv_lhs => rw [hxRec]
            dsimp [e₂]; module
          have hB := hPart2 (tetBary0 T x + η) (tetBary1 T x) (tetBary2 T x - η) (tetBary3 T x)
            (by linarith)
          dsimp only at hB
          rw [← hEqPt] at hB
          have hGe := (hPart3 (x + η • (-e₂))).mp hMem
          linarith [hB.2.2.1, hGe.2.2.1]
        · obtain ⟨η, hη, hMem⟩ := hStep (-e₃)
          have hEqPt : x + η • (-e₃) =
              (tetBary0 T x + η) • T.1 + tetBary1 T x • T.2.1 +
                tetBary2 T x • T.2.2.1 + (tetBary3 T x - η) • T.2.2.2 := by
            conv_lhs => rw [hxRec]
            dsimp [e₃]; module
          have hB := hPart2 (tetBary0 T x + η) (tetBary1 T x) (tetBary2 T x) (tetBary3 T x - η)
            (by linarith)
          dsimp only at hB
          rw [← hEqPt] at hB
          have hGe := (hPart3 (x + η • (-e₃))).mp hMem
          linarith [hB.2.2.2, hGe.2.2.2]
      have hPart5 : (interior (polyCellSet (tetCell T))).Nonempty := by
        let c : R3 := (1 / 4 : ℝ) • T.1 + (1 / 4 : ℝ) • T.2.1 +
                      (1 / 4 : ℝ) • T.2.2.1 + (1 / 4 : ℝ) • T.2.2.2
        have hcB := hPart2 (1 / 4) (1 / 4) (1 / 4) (1 / 4) (by norm_num)
        dsimp only at hcB
        have hContB1 : Continuous (tetBary1 T) :=
          (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
        have hContB2 : Continuous (tetBary2 T) :=
          (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
        have hContB3 : Continuous (tetBary3 T) :=
          (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
        have hContB0 : Continuous (tetBary0 T) :=
          ((continuous_const.sub hContB1).sub hContB2).sub hContB3
        let U : Set R3 :=
          {z : R3 | 0 < tetBary0 T z ∧ 0 < tetBary1 T z ∧ 0 < tetBary2 T z ∧ 0 < tetBary3 T z}
        have hOpenU : IsOpen U :=
          (isOpen_lt continuous_const hContB0).inter
            ((isOpen_lt continuous_const hContB1).inter
              ((isOpen_lt continuous_const hContB2).inter (isOpen_lt continuous_const hContB3)))
        have hSubU : U ⊆ polyCellSet (tetCell T) := fun z hz =>
          (hPart3 z).mpr ⟨le_of_lt hz.1, le_of_lt hz.2.1, le_of_lt hz.2.2.1, le_of_lt hz.2.2.2⟩
        refine ⟨c, interior_maximal hSubU hOpenU ?_⟩
        change 0 < tetBary0 T c ∧ 0 < tetBary1 T c ∧ 0 < tetBary2 T c ∧ 0 < tetBary3 T c
        rw [hcB.1, hcB.2.1, hcB.2.2.1, hcB.2.2.2]
        norm_num
      have hPart6 : ∀ S : Tet3,
          LinearMap.det (tetAffineMap T S).linear = tetDet S / tetDet T ∧
          ∀ x : R3, tetAffineMap T S x =
            tetBary0 T x • S.1 + tetBary1 T x • S.2.1 +
            tetBary2 T x • S.2.2.1 + tetBary3 T x • S.2.2.2 := by
        intro S
        have hLinEq : (tetAffineMap T S).linear = tetLinearPart T S := by
          simp [tetAffineMap]
        have hEval : ∀ x : R3, tetAffineMap T S x =
            tetBary0 T x • S.1 + tetBary1 T x • S.2.1 +
            tetBary2 T x • S.2.2.1 + tetBary3 T x • S.2.2.2 := by
          intro x
          change tetLinearPart T S x + (S.1 - tetLinearPart T S T.1) = _
          have hSubL : tetLinearPart T S x - tetLinearPart T S T.1 = tetLinearPart T S (x - T.1) :=
            (map_sub (tetLinearPart T S) x T.1).symm
          calc tetLinearPart T S x + (S.1 - tetLinearPart T S T.1)
              = S.1 + (tetLinearPart T S x - tetLinearPart T S T.1) := by abel
            _ = S.1 + tetLinearPart T S (x - T.1) := by rw [hSubL]
            _ = tetBary0 T x • S.1 + tetBary1 T x • S.2.1 +
                tetBary2 T x • S.2.2.1 + tetBary3 T x • S.2.2.2 := by
                dsimp [tetLinearPart, tetBary0, tetBary1, tetBary2, tetBary3]
                module
        let frameOp : Tet3 → (R3 →ₗ[ℝ] R3) := fun U =>
          { toFun := fun x =>
              (x 0) • (U.2.1 - U.1) + (x 1) • (U.2.2.1 - U.1) + (x 2) • (U.2.2.2 - U.1)
            map_add' := fun x y => by
              simp only [PiLp.add_apply, add_smul]; abel
            map_smul' := fun r x => by
              simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add] }
        have hFrameDet : ∀ U : Tet3, LinearMap.det (frameOp U) = tetDet U := by
          intro U
          rw [hBasisDet]
          have hf0 : frameOp U (BraidClosure.mkR3 1 0 0) = U.2.1 - U.1 := by
            change (1 : ℝ) • (U.2.1 - U.1) + (0 : ℝ) • (U.2.2.1 - U.1) + (0 : ℝ) • (U.2.2.2 - U.1) = _
            simp
          have hf1 : frameOp U (BraidClosure.mkR3 0 1 0) = U.2.2.1 - U.1 := by
            change (0 : ℝ) • (U.2.1 - U.1) + (1 : ℝ) • (U.2.2.1 - U.1) + (0 : ℝ) • (U.2.2.2 - U.1) = _
            simp
          have hf2 : frameOp U (BraidClosure.mkR3 0 0 1) = U.2.2.2 - U.1 := by
            change (0 : ℝ) • (U.2.1 - U.1) + (0 : ℝ) • (U.2.2.1 - U.1) + (1 : ℝ) • (U.2.2.2 - U.1) = _
            simp
          rw [hf0, hf1, hf2]
          rfl
        have hCompFrame : (tetLinearPart T S).comp (frameOp T) = frameOp S := by
          ext x i
          have he1 : tetLinearPart T S e₁ = S.2.1 - S.1 := by
            simp [tetLinearPart, hN11, hN21, hN31, hDetNe]
          have he2 : tetLinearPart T S e₂ = S.2.2.1 - S.1 := by
            simp [tetLinearPart, hN12, hN22, hN32, hDetNe]
          have he3 : tetLinearPart T S e₃ = S.2.2.2 - S.1 := by
            simp [tetLinearPart, hN13, hN23, hN33, hDetNe]
          change (tetLinearPart T S ((x 0) • e₁ + (x 1) • e₂ + (x 2) • e₃)) i = (frameOp S x) i
          rw [map_add, map_add, map_smul, map_smul, map_smul, he1, he2, he3]
          rfl
        have hDetMul : LinearMap.det (tetLinearPart T S) * tetDet T = tetDet S := by
          rw [← hFrameDet T, ← hFrameDet S, ← LinearMap.det_comp, hCompFrame]
        refine ⟨?_, hEval⟩
        rw [hLinEq]
        exact eq_div_of_mul_eq hDetNe hDetMul
      have hPart7 : ∀ (idx : ShellIdx) (Q : ShellVertLay → R3) (x : R3),
          tetAffineMap T (evalShellTet Q idx) x =
            ms96_evalWeights (ms96_baryWeight idx
              (tetBary0 T x) (tetBary1 T x) (tetBary2 T x) (tetBary3 T x)) Q := by
        intro idx Q x
        rw [(hPart6 (evalShellTet Q idx)).2 x]
        dsimp only [evalShellTet, ms96_baryWeight, ms96_evalWeights]
        simp only [add_smul, Finset.sum_add_distrib]
        exact (congr_arg₂ (· + ·)
          (congr_arg₂ (· + ·)
            (congr_arg₂ (· + ·)
              (hDeltaEval (shellTetVerts idx).1 (tetBary0 T x) Q)
              (hDeltaEval (shellTetVerts idx).2.1 (tetBary1 T x) Q))
            (hDeltaEval (shellTetVerts idx).2.2.1 (tetBary2 T x) Q))
          (hDeltaEval (shellTetVerts idx).2.2.2 (tetBary3 T x) Q)).symm
      exact ⟨hPart1, hPart2, hPart3, hPart4, hPart5, hPart6, hPart7⟩
    have hSO3Cell : ∀ (f finv : R3 → R3),
        Continuous f → Continuous finv →
        (∀ u, finv (f u) = u) → (∀ u, f (finv u) = u) →
        (∀ u v, f (u - v) = f u - f v) →
        (∀ u v, f (u + v) = f u + f v) →
        (∀ u, f (-u) = -f u) →
        (∀ u v, inner ℝ (f u) (f v) = inner ℝ u v) →
        (∀ u v, crossR3 (f u) (f v) = f (crossR3 u v)) →
        ∀ (T : Tet3),
          let fT : Tet3 := (f T.1, f T.2.1, f T.2.2.1, f T.2.2.2)
          tetDet fT = tetDet T ∧
          ∀ x : R3,
            (f x ∈ polyCellSet (tetCell fT) ↔ x ∈ polyCellSet (tetCell T)) ∧
            (f x ∈ interior (polyCellSet (tetCell fT)) ↔ x ∈ interior (polyCellSet (tetCell T))) := by
      intro f finv hCf hCfinv hLeft hRight hSub hAdd hNeg hIn hCr T fT
      have hDet : tetDet fT = tetDet T := by
        dsimp [tetDet, fT]
        rw [← hInnerCross, ← hInnerCross, ← hSub, ← hSub, ← hSub, hCr, hIn]
      have hN1 : tetNormal1 fT = f (tetNormal1 T) := by
        dsimp [tetNormal1, fT]; rw [← hSub, ← hSub, hCr]
      have hN2 : tetNormal2 fT = f (tetNormal2 T) := by
        dsimp [tetNormal2, fT]; rw [← hSub, ← hSub, hCr]
      have hN3 : tetNormal3 fT = f (tetNormal3 T) := by
        dsimp [tetNormal3, fT]; rw [← hSub, ← hSub, hCr]
      have hN0 : tetNormal0 fT = f (tetNormal0 T) := by
        dsimp [tetNormal0]; rw [hN1, hN2, hN3, ← hAdd, ← hAdd]
      have hMem : ∀ z : R3, z ∈ polyCellSet (tetCell fT) ↔ finv z ∈ polyCellSet (tetCell T) := by
        intro z
        have hz : z = f (finv z) := (hRight z).symm
        conv_lhs => rw [hz]
        simp only [polyCellSet, tetCell, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Set.mem_setOf_eq]
        dsimp only [fT]
        rw [hN1, hN2, hN3, hN0, hDet, ← hNeg, ← hNeg, ← hNeg, hIn, hIn, hIn, hIn, hIn, hIn, hIn, hIn]
      have hPre : polyCellSet (tetCell T) = f ⁻¹' polyCellSet (tetCell fT) := by
        ext z
        simp only [Set.mem_preimage]
        rw [hMem (f z), hLeft z]
      let eHomeo : R3 ≃ₜ R3 := {
        toFun := f
        invFun := finv
        left_inv := hLeft
        right_inv := hRight
        continuous_toFun := hCf
        continuous_invFun := hCfinv
      }
      refine ⟨hDet, fun x => ⟨?_, ?_⟩⟩
      · rw [hMem (f x), hLeft x]
      · have hCoerce : (eHomeo : R3 → R3) = f := rfl
        have hIntEq : interior (polyCellSet (tetCell T)) =
            eHomeo ⁻¹' interior (polyCellSet (tetCell fT)) := by
          rw [eHomeo.preimage_interior, hCoerce, ← hPre]
        change f x ∈ interior (polyCellSet (tetCell fT)) ↔ x ∈ interior (polyCellSet (tetCell T))
        rw [hIntEq]
        rfl
    have hContRot : Continuous rotZ90 := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      rcases hFin3 i with rfl | rfl | rfl <;> dsimp [rotZ90, BraidClosure.mkR3]
      · exact (hContCoord 1).neg
      · exact hContCoord 0
      · exact hContCoord 2
    have hContRotInv : Continuous ms96_rotZ90Inv := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      rcases hFin3 i with rfl | rfl | rfl <;> dsimp [ms96_rotZ90Inv, BraidClosure.mkR3]
      · exact hContCoord 1
      · exact (hContCoord 0).neg
      · exact hContCoord 2
    have hRot1Left : ∀ u : R3, ms96_rotZ90Inv (rotZ90 u) = u := by
      intro u; ext i; rcases hFin3 i with rfl | rfl | rfl <;>
        simp [rotZ90, ms96_rotZ90Inv, BraidClosure.mkR3]
    have hRot1Right : ∀ u : R3, rotZ90 (ms96_rotZ90Inv u) = u := by
      intro u; ext i; rcases hFin3 i with rfl | rfl | rfl <;>
        simp [rotZ90, ms96_rotZ90Inv, BraidClosure.mkR3]
    have hRot1Lin : ∀ u y : R3, ∀ α β : ℝ, rotZ90 (α • u + β • y) = α • rotZ90 u + β • rotZ90 y := by
      intro u y α β; ext i; rcases hFin3 i with rfl | rfl | rfl <;>
        (simp [rotZ90, BraidClosure.mkR3]; try ring)
    have hRot1Dist : ∀ u : R3, plTorusDist (rotZ90 u) = plTorusDist u := by
      intro u
      dsimp [plTorusDist]
      have h0 : (rotZ90 u) 0 = -u 1 := rfl
      have h1 : (rotZ90 u) 1 = u 0 := rfl
      have h2 : (rotZ90 u) 2 = u 2 := rfl
      rw [h0, h1, h2, abs_neg, max_comm (|u 1|) (|u 0|)]
    have hRot1In : ∀ u v : R3, inner ℝ (rotZ90 u) (rotZ90 v) = inner ℝ u v := by
      intro u v; rw [hInner, hInner]
      change (-u 1) * (-v 1) + u 0 * v 0 + u 2 * v 2 = _; ring
    have hRot1Cr : ∀ u v : R3, crossR3 (rotZ90 u) (rotZ90 v) = rotZ90 (crossR3 u v) := by
      intro u v; ext i; rcases hFin3 i with rfl | rfl | rfl <;>
        (dsimp [crossR3, rotZ90, BraidClosure.mkR3]; ring)
    have hInvAll : ∀ m : ℕ, ∀ u : R3,
        ((rotZ90)^[m]) (((ms96_rotZ90Inv)^[m]) u) = u ∧
        ((ms96_rotZ90Inv)^[m]) (((rotZ90)^[m]) u) = u := by
      intro m; induction m with
      | zero => intro u; simp
      | succ k ih =>
        intro u
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
            Function.iterate_succ_apply', Function.iterate_succ_apply]
        exact ⟨by rw [(ih (ms96_rotZ90Inv u)).1, hRot1Right],
               by rw [(ih (rotZ90 u)).2, hRot1Left]⟩
    have hLinAll : ∀ m : ℕ, ∀ u y : R3, ∀ α β : ℝ,
        ((rotZ90)^[m]) (α • u + β • y) = α • ((rotZ90)^[m]) u + β • ((rotZ90)^[m]) y := by
      intro m; induction m with
      | zero => intro u y α β; simp
      | succ k ih =>
        intro u y α β
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', ih, hRot1Lin]
    have hDistAll : ∀ m : ℕ, ∀ u : R3, plTorusDist (((rotZ90)^[m]) u) = plTorusDist u := by
      intro m; induction m with
      | zero => intro u; rfl
      | succ k ih => intro u; rw [Function.iterate_succ_apply', hRot1Dist, ih]
    have hInAll : ∀ m : ℕ, ∀ u v : R3,
        inner ℝ (((rotZ90)^[m]) u) (((rotZ90)^[m]) v) = inner ℝ u v := by
      intro m; induction m with
      | zero => intro u v; rfl
      | succ k ih =>
        intro u v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hRot1In, ih]
    have hCrAll : ∀ m : ℕ, ∀ u v : R3,
        crossR3 (((rotZ90)^[m]) u) (((rotZ90)^[m]) v) = ((rotZ90)^[m]) (crossR3 u v) := by
      intro m; induction m with
      | zero => intro u v; rfl
      | succ k ih =>
        intro u v
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', hRot1Cr, ih]
    have hS2_2 : ∀ n : ℕ,
        (∀ u : R3, ((rotZ90)^[n]) (((ms96_rotZ90Inv)^[n]) u) = u ∧
                   ((ms96_rotZ90Inv)^[n]) (((rotZ90)^[n]) u) = u) ∧
        (∀ u y : R3, ∀ α β : ℝ,
          ((rotZ90)^[n]) (α • u + β • y) = α • ((rotZ90)^[n]) u + β • ((rotZ90)^[n]) y) ∧
        (∀ u : R3, plTorusDist (((rotZ90)^[n]) u) = plTorusDist u) ∧
        (∀ T : Tet3, tetDet (ms96_rotTet n T) = tetDet T ∧
          ∀ x : R3,
            (((rotZ90)^[n]) x ∈ polyCellSet (tetCell (ms96_rotTet n T)) ↔
              x ∈ polyCellSet (tetCell T)) ∧
            (((rotZ90)^[n]) x ∈ interior (polyCellSet (tetCell (ms96_rotTet n T))) ↔
              x ∈ interior (polyCellSet (tetCell T)))) := by
      intro n
      exact ⟨hInvAll n, hLinAll n, hDistAll n, fun T =>
        hSO3Cell ((rotZ90)^[n]) ((ms96_rotZ90Inv)^[n])
          (hContRot.iterate n) (hContRotInv.iterate n)
          (fun u => (hInvAll n u).2) (fun u => (hInvAll n u).1)
          (fun u v => by simpa [sub_eq_add_neg] using hLinAll n u v 1 (-1))
          (fun u v => by simpa using hLinAll n u v 1 1)
          (fun u => by simpa using hLinAll n u 0 (-1) 0)
          (hInAll n) (hCrAll n) T⟩
    have hContSym : Continuous ms96_symXZ := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      rcases hFin3 i with rfl | rfl | rfl <;> dsimp [ms96_symXZ, BraidClosure.mkR3]
      · exact (hContCoord 0).neg
      · exact hContCoord 1
      · exact (hContCoord 2).neg
    have hSymInvol : ∀ u : R3, ms96_symXZ (ms96_symXZ u) = u := by
      intro u; ext i; rcases hFin3 i with rfl | rfl | rfl <;> simp [ms96_symXZ, BraidClosure.mkR3]
    have hSymDist : ∀ u : R3, plTorusDist (ms96_symXZ u) = plTorusDist u := by
      intro u
      dsimp [plTorusDist]
      have h0 : (ms96_symXZ u) 0 = -u 0 := rfl
      have h1 : (ms96_symXZ u) 1 = u 1 := rfl
      have h2 : (ms96_symXZ u) 2 = -u 2 := rfl
      rw [h0, h1, h2, abs_neg, abs_neg]
    have hSymLin : ∀ u y : R3, ∀ α β : ℝ,
        ms96_symXZ (α • u + β • y) = α • ms96_symXZ u + β • ms96_symXZ y := by
      intro u y α β; ext i; rcases hFin3 i with rfl | rfl | rfl <;>
        (simp [ms96_symXZ, BraidClosure.mkR3]; try ring)
    let L_sym : R3 →ₗ[ℝ] R3 :=
      { toFun := ms96_symXZ
        map_add' := fun u y => by simpa using hSymLin u y 1 1
        map_smul' := fun α u => by simpa using hSymLin u 0 α 0 }
    have hDetSym : LinearMap.det L_sym = 1 := by
      rw [hBasisDet]
      have hs0 : L_sym (BraidClosure.mkR3 1 0 0) = BraidClosure.mkR3 (-1) 0 0 := by
        ext i; rcases hFin3 i with rfl | rfl | rfl <;> simp [L_sym, ms96_symXZ, BraidClosure.mkR3]
      have hs1 : L_sym (BraidClosure.mkR3 0 1 0) = BraidClosure.mkR3 0 1 0 := by
        ext i; rcases hFin3 i with rfl | rfl | rfl <;> simp [L_sym, ms96_symXZ, BraidClosure.mkR3]
      have hs2 : L_sym (BraidClosure.mkR3 0 0 1) = BraidClosure.mkR3 0 0 (-1) := by
        ext i; rcases hFin3 i with rfl | rfl | rfl <;> simp [L_sym, ms96_symXZ, BraidClosure.mkR3]
      rw [hs0, hs1, hs2]
      dsimp [det3Vec, BraidClosure.mkR3]
      norm_num
    have hSymIn : ∀ u v : R3, inner ℝ (ms96_symXZ u) (ms96_symXZ v) = inner ℝ u v := by
      intro u v; rw [hInner, hInner]
      change (-u 0) * (-v 0) + u 1 * v 1 + (-u 2) * (-v 2) = _; ring
    have hSymCr : ∀ u v : R3, crossR3 (ms96_symXZ u) (ms96_symXZ v) = ms96_symXZ (crossR3 u v) := by
      intro u v; ext i; rcases hFin3 i with rfl | rfl | rfl <;>
        (dsimp [crossR3, ms96_symXZ, BraidClosure.mkR3]; ring)
    have hS2_3 : Continuous ms96_symXZ ∧
        (∀ u : R3, ms96_symXZ (ms96_symXZ u) = u ∧ plTorusDist (ms96_symXZ u) = plTorusDist u) ∧
        (∀ u y : R3, ∀ α β : ℝ, ms96_symXZ (α • u + β • y) = α • ms96_symXZ u + β • ms96_symXZ y) ∧
        (∃ L_sym : R3 →ₗ[ℝ] R3, LinearMap.det L_sym = 1 ∧ ∀ u : R3, ms96_symXZ u = L_sym u) ∧
        (∀ T : Tet3, tetDet (ms96_symXZTet T) = tetDet T ∧
          ∀ x : R3,
            (ms96_symXZ x ∈ polyCellSet (tetCell (ms96_symXZTet T)) ↔
              x ∈ polyCellSet (tetCell T)) ∧
            (ms96_symXZ x ∈ interior (polyCellSet (tetCell (ms96_symXZTet T))) ↔
              x ∈ interior (polyCellSet (tetCell T)))) :=
      ⟨hContSym, fun u => ⟨hSymInvol u, hSymDist u⟩, hSymLin, ⟨L_sym, hDetSym, fun _ => rfl⟩,
        fun T => hSO3Cell ms96_symXZ ms96_symXZ hContSym hContSym hSymInvol hSymInvol
          (fun u v => by simpa [sub_eq_add_neg] using hSymLin u v 1 (-1))
          (fun u v => by simpa using hSymLin u v 1 1)
          (fun u => by simpa using hSymLin u 0 (-1) 0)
          hSymIn hSymCr T⟩
    have hRot4 : ∀ u : R3, ((rotZ90)^[4]) u = u := by
      intro u; ext i; rcases hFin3 i with rfl | rfl | rfl <;>
        (simp [Function.iterate_succ_apply', rotZ90, BraidClosure.mkR3])
    have hS2_4 : ∀ (r_a r_b t : ℝ) (k j : Fin 4),
        (1 - t) • shellVert r_a k j + t • shellVert r_b k j =
          shellVert ((1 - t) * r_a + t * r_b) k j ∧
        rotZ90 (shellVert r_a k j) = shellVert r_a (nextCornerIdx k) j ∧
        ms96_symXZ (shellVert r_a k j) = shellVert r_a (ms96_flipIdx4 k) (ms96_flipIdx4 j) := by
      intro r_a r_b t k j
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [shellVert]
        rw [← (hS2_2 k.val).2.1 _ _ (1 - t) t]
        congr 1
        ext i; rcases hFin3 i with rfl | rfl | rfl <;> (simp [BraidClosure.mkR3]; ring)
      · rcases hFin4 k with rfl | rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
        · change ((rotZ90)^[4]) _ = ((rotZ90)^[0]) _
          rw [hRot4]; rfl
      · ext i
        rcases hFin4 k with rfl | rfl | rfl | rfl <;>
          rcases hFin4 j with rfl | rfl | rfl | rfl <;>
          rcases hFin3 i with rfl | rfl | rfl <;>
          (simp [shellVert, ms96_flipIdx4, stdCorner2, rotZ90, ms96_symXZ, BraidClosure.mkR3]; try ring)
    have hRotNextVert : ∀ (r : ℝ) (k j : Fin 4),
        shellVert r (nextCornerIdx k) j = ((rotZ90)^[k.val]) (shellVert r (nextCornerIdx 0) j) := by
      intro r k j
      rcases hFin4 k with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · change ((rotZ90)^[0]) _ = ((rotZ90)^[3]) (rotZ90 _)
        rw [← Function.iterate_succ_apply rotZ90 3, hRot4]; rfl
    have hShellTetRot : ∀ (r_a r_b : ℝ) (k j : Fin 4) (h : Fin 2) (m : Fin 3),
        shellTet r_a r_b (k, j, h, m) = ms96_rotTet k.val (shellTet r_a r_b (0, j, h, m)) := by
      intro r_a r_b k j h m
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
          (dsimp [shellTet, evalShellTet, shellTetVerts, shellTriVerts, ms96_rotTet];
           (repeat rw [hRotNextVert _ k]); rfl)
    have hDet0Formula : ∀ (r_a r_b : ℝ) (j : Fin 4) (h : Fin 2) (m : Fin 3),
        ∃ (r_α r_β c_s : ℝ),
          (r_α = r_a ∨ r_α = r_b) ∧
          (r_β = r_a ∨ r_β = r_b) ∧
          (c_s = 1 ∨ c_s = -1) ∧
          tetDet (shellTet r_a r_b (0, j, h, m)) =
            4 * (r_b - r_a) * r_α * (2 + c_s * r_β) := by
      intro r_a r_b j h m
      let c_star : ℝ := if h.val = 0 then (stdCorner2 (nextCornerIdx j)).1 else (stdCorner2 j).1
      have hc_star : c_star = 1 ∨ c_star = -1 := by
        rcases hFin2 h with rfl | rfl <;> rcases hFin4 j with rfl | rfl | rfl | rfl <;>
          (dsimp [c_star, nextCornerIdx, stdCorner2]; simp)
      rcases hFin2 h with rfl | rfl
      · rcases hFin3 m with rfl | rfl | rfl
        · refine ⟨r_a, r_a, c_star, Or.inl rfl, Or.inl rfl, hc_star, ?_⟩
          rcases hFin4 j with rfl | rfl | rfl | rfl <;>
            (simp [c_star, shellTet, evalShellTet, shellTetVerts, shellTriVerts, nextCornerIdx,
              shellVert, stdCorner2, rotZ90, tetDet, det3Vec, BraidClosure.mkR3]; ring)
        · refine ⟨r_a, r_b, c_star, Or.inl rfl, Or.inr rfl, hc_star, ?_⟩
          rcases hFin4 j with rfl | rfl | rfl | rfl <;>
            (simp [c_star, shellTet, evalShellTet, shellTetVerts, shellTriVerts, nextCornerIdx,
              shellVert, stdCorner2, rotZ90, tetDet, det3Vec, BraidClosure.mkR3]; ring)
        · refine ⟨r_b, r_b, c_star, Or.inr rfl, Or.inr rfl, hc_star, ?_⟩
          rcases hFin4 j with rfl | rfl | rfl | rfl <;>
            (simp [c_star, shellTet, evalShellTet, shellTetVerts, shellTriVerts,
              nextCornerIdx, shellVert, stdCorner2, rotZ90, tetDet, det3Vec, BraidClosure.mkR3]; ring)
      · rcases hFin3 m with rfl | rfl | rfl
        · refine ⟨r_a, r_a, c_star, Or.inl rfl, Or.inl rfl, hc_star, ?_⟩
          rcases hFin4 j with rfl | rfl | rfl | rfl <;>
            (simp [c_star, shellTet, evalShellTet, shellTetVerts, shellTriVerts, nextCornerIdx,
              shellVert, stdCorner2, rotZ90, tetDet, det3Vec, BraidClosure.mkR3]; ring)
        · refine ⟨r_b, r_a, c_star, Or.inr rfl, Or.inl rfl, hc_star, ?_⟩
          rcases hFin4 j with rfl | rfl | rfl | rfl <;>
            (simp [c_star, shellTet, evalShellTet, shellTetVerts, shellTriVerts, nextCornerIdx,
              shellVert, stdCorner2, rotZ90, tetDet, det3Vec, BraidClosure.mkR3]; ring)
        · refine ⟨r_b, r_b, c_star, Or.inr rfl, Or.inr rfl, hc_star, ?_⟩
          rcases hFin4 j with rfl | rfl | rfl | rfl <;>
            (simp [c_star, shellTet, evalShellTet, shellTetVerts, shellTriVerts, nextCornerIdx,
              shellVert, stdCorner2, rotZ90, tetDet, det3Vec, BraidClosure.mkR3]; ring)
    have hS2_5 : ∀ (r₁ r₂ : ℝ), 0 < r₁ → r₁ < r₂ → r₂ < 1 →
        ∀ idx ∈ allShellIndices,
          0 < tetDet (shellTet r₁ r₂ idx) ∧ tetDet (shellTet r₂ r₁ idx) < 0 := by
      intro r₁ r₂ hr₁ hr₁₂ hr₂ ⟨k, j, h, m⟩ _
      rw [hShellTetRot r₁ r₂ k j h m, hShellTetRot r₂ r₁ k j h m,
          ((hS2_2 k.val).2.2.2 _).1, ((hS2_2 k.val).2.2.2 _).1]
      refine ⟨?_, ?_⟩
      · obtain ⟨r_α, r_β, c_s, hα, hβ, hcs, hEq⟩ := hDet0Formula r₁ r₂ j h m
        rw [hEq]
        have hα_pos : 0 < r_α := by rcases hα with rfl | rfl <;> linarith
        have hβ_in : 0 < r_β ∧ r_β < 1 := by
          rcases hβ with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
        have h2_pos : 0 < 2 + c_s * r_β := by
          rcases hcs with rfl | rfl <;> linarith [hβ_in.1, hβ_in.2]
        have hd_pos : 0 < 4 * (r₂ - r₁) := by linarith
        exact mul_pos (mul_pos hd_pos hα_pos) h2_pos
      · obtain ⟨r_α, r_β, c_s, hα, hβ, hcs, hEq⟩ := hDet0Formula r₂ r₁ j h m
        rw [hEq]
        have hα_pos : 0 < r_α := by rcases hα with rfl | rfl <;> linarith
        have hβ_in : 0 < r_β ∧ r_β < 1 := by
          rcases hβ with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
        have h2_pos : 0 < 2 + c_s * r_β := by
          rcases hcs with rfl | rfl <;> linarith [hβ_in.1, hβ_in.2]
        have hd_neg : 4 * (r₁ - r₂) < 0 := by linarith
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hd_neg hα_pos) h2_pos
    have hFlipNext : ∀ i : Fin 4, ms96_flipIdx4 (nextCornerIdx i) = ms96_negIdx4 i := by decide
    have hFlipSelf : ∀ i : Fin 4, ms96_flipIdx4 i = nextCornerIdx (ms96_negIdx4 i) := by decide
    have hS2_6 : ∀ (r_a r_b : ℝ) (idx : ShellIdx),
        let (k, j, h, m) := idx
        let idx_star : ShellIdx :=
          (ms96_negIdx4 k, ms96_negIdx4 j, ⟨1 - h.val, by omega⟩, ⟨2 - m.val, by omega⟩)
        let T_star := shellTet r_b r_a idx_star
        ms96_symXZTet (shellTet r_a r_b idx) =
          if (h.val + m.val) % 2 = 0 then
            (T_star.2.2.2, T_star.2.2.1, T_star.1, T_star.2.1)
          else
            (T_star.2.2.1, T_star.2.2.2, T_star.2.1, T_star.1) := by
      rintro r_a r_b ⟨k, j, h, m⟩
      have hSV : ∀ (r : ℝ) (k' j' : Fin 4),
          ms96_symXZ (shellVert r k' j') = shellVert r (ms96_flipIdx4 k') (ms96_flipIdx4 j') :=
        fun r k' j' => (hS2_4 r 0 0 k' j').2.2
      rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
        (dsimp [ms96_symXZTet, shellTet, evalShellTet, shellTetVerts, shellTriVerts];
         simp only [hSV, hFlipNext, hFlipSelf])
    exact ⟨hS2_1, hS2_2, hS2_3, hS2_4, hS2_5, hS2_6⟩
  have hS3_fn : Unit →
      ((∀ (r_a r_b : ℝ) (idx : ShellIdx) (b₀ b₁ b₂ b₃ : ℝ),
        0 < r_a → r_a < 1 → 0 < r_b → r_b < 1 →
        0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
        let T := shellTet r_a r_b idx
        let u := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
        let τ := ∑ k' : Fin 4, ∑ j' : Fin 4,
          ms96_baryWeight idx b₀ b₁ b₂ b₃ ((k', j'), ⟨1, by decide⟩)
        plTorusDist u = r_a * (1 - τ) + r_b * τ) ∧
      (∀ (r₁ r₂ : ℝ), 0 < r₁ → r₁ < r₂ → r₂ < 1 →
        (∀ u ∈ plTorusShell r₁ r₂,
          ∃ idx ∈ allShellIndices, ∃ b₀ b₁ b₂ b₃ : ℝ,
            0 ≤ b₀ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ 0 ≤ b₃ ∧ b₀ + b₁ + b₂ + b₃ = 1 ∧
            u = (let T := shellTet r₁ r₂ idx
                 b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2)) ∧
        (∀ (idx₁ idx₂ : ShellIdx) (b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : ℝ),
          0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
          0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
          (let T₁ := shellTet r₁ r₂ idx₁
           b₀ • T₁.1 + b₁ • T₁.2.1 + b₂ • T₁.2.2.1 + b₃ • T₁.2.2.2) =
          (let T₂ := shellTet r₁ r₂ idx₂
           c₀ • T₂.1 + c₁ • T₂.2.1 + c₂ • T₂.2.2.1 + c₃ • T₂.2.2.2) →
          ∀ vl : ShellVertLay,
            ms96_baryWeight idx₁ b₀ b₁ b₂ b₃ vl = ms96_baryWeight idx₂ c₀ c₁ c₂ c₃ vl) ∧
        (∀ (idx₁ idx₂ : ShellIdx) (b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : ℝ),
          idx₁ ≠ idx₂ →
          0 < b₀ → 0 < b₁ → 0 < b₂ → 0 < b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
          0 < c₀ → 0 < c₁ → 0 < c₂ → 0 < c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
          (let T₁ := shellTet r₁ r₂ idx₁
           b₀ • T₁.1 + b₁ • T₁.2.1 + b₂ • T₁.2.2.1 + b₃ • T₁.2.2.2) =
          (let T₂ := shellTet r₁ r₂ idx₂
           c₀ • T₂.1 + c₁ • T₂.2.1 + c₂ • T₂.2.2.1 + c₃ • T₂.2.2.2) →
          False))) := fun u_dummy => by
    clear u_dummy hS2_fn
    have hFin2 : ∀ x : Fin 2, x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by decide
    have hFin3 : ∀ x : Fin 3,
        x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by decide
    have hFin4 : ∀ x : Fin 4,
        x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨ x = ⟨3, by decide⟩ :=
      by decide
    have hFinMk2 : (⟨0, by decide⟩ : Fin 2) = 0 ∧ (⟨1, by decide⟩ : Fin 2) = 1 := ⟨rfl, rfl⟩
    have hFinMk3 : (⟨0, by decide⟩ : Fin 3) = 0 ∧ (⟨1, by decide⟩ : Fin 3) = 1 ∧
        (⟨2, by decide⟩ : Fin 3) = 2 := ⟨rfl, rfl, rfl⟩
    have hFinMk4 : (⟨0, by decide⟩ : Fin 4) = 0 ∧ (⟨1, by decide⟩ : Fin 4) = 1 ∧
        (⟨2, by decide⟩ : Fin 4) = 2 ∧ (⟨3, by decide⟩ : Fin 4) = 3 := ⟨rfl, rfl, rfl, rfl⟩
    have hSC2 : stdCorner2 0 = (1, -1) ∧ stdCorner2 1 = (1, 1) ∧
        stdCorner2 2 = (-1, 1) ∧ stdCorner2 3 = (-1, -1) := ⟨rfl, rfl, rfl, rfl⟩
    have hNC4 : nextCornerIdx 0 = 1 ∧ nextCornerIdx 1 = 2 ∧
        nextCornerIdx 2 = 3 ∧ nextCornerIdx 3 = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have hPV4 : prevIdx4 0 = 3 ∧ prevIdx4 1 = 0 ∧
        prevIdx4 2 = 1 ∧ prevIdx4 3 = 2 := ⟨rfl, rfl, rfl, rfl⟩
    have hVal2 : (0 : Fin 2).val = 0 ∧ (1 : Fin 2).val = 1 := ⟨rfl, rfl⟩
    have hVal3 : (0 : Fin 3).val = 0 ∧ (1 : Fin 3).val = 1 ∧ (2 : Fin 3).val = 2 := ⟨rfl, rfl, rfl⟩
    have hVal4 : (0 : Fin 4).val = 0 ∧ (1 : Fin 4).val = 1 ∧
        (2 : Fin 4).val = 2 ∧ (3 : Fin 4).val = 3 := ⟨rfl, rfl, rfl, rfl⟩
    have hz0_eq : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have hz1_eq : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    have hSV0 : ∀ (r : ℝ) (p : Fin 4),
        (shellVert r 0 p) 0 = 2 + r * (stdCorner2 p).1 ∧
        (shellVert r 0 p) 1 = 2 + r * (stdCorner2 p).1 ∧
        (shellVert r 0 p) 2 = r * (stdCorner2 p).2 :=
      fun _ _ => ⟨rfl, rfl, rfl⟩
    have hSV1 : ∀ (r : ℝ) (p : Fin 4),
        (shellVert r 1 p) 0 = -(2 + r * (stdCorner2 p).1) ∧
        (shellVert r 1 p) 1 = 2 + r * (stdCorner2 p).1 ∧
        (shellVert r 1 p) 2 = r * (stdCorner2 p).2 :=
      fun _ _ => ⟨rfl, rfl, rfl⟩
    have hCoordLin4 : ∀ (a b c d : ℝ) (v₀ v₁ v₂ v₃ : R3) (i : Fin 3),
        (a • v₀ + b • v₁ + c • v₂ + d • v₃) i =
          a * v₀ i + b * v₁ i + c * v₂ i + d * v₃ i :=
      fun _ _ _ _ _ _ _ _ _ => rfl
    have hNoChord : ∀ i : Fin 4,
        nextCornerIdx i ≠ i ∧
        nextCornerIdx (nextCornerIdx i) ≠ i ∧
        nextCornerIdx (nextCornerIdx i) ≠ nextCornerIdx i ∧
        prevIdx4 i ≠ i ∧
        prevIdx4 i ≠ nextCornerIdx i ∧
        prevIdx4 i ≠ nextCornerIdx (nextCornerIdx i) ∧
        prevIdx4 (nextCornerIdx i) = i ∧
        nextCornerIdx (prevIdx4 i) = i := by decide
    have hCoverFin4 : ∀ p j' : Fin 4,
        j' = p ∨ j' = nextCornerIdx p ∨ j' = nextCornerIdx (nextCornerIdx p) ∨ j' = prevIdx4 p :=
      by decide
    have hMemAll : ∀ idx : ShellIdx, idx ∈ allShellIndices := by
      rintro ⟨k, j, h, m⟩
      exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
        List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
          List.mem_flatMap.mpr ⟨h, List.mem_finRange h,
            List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩⟩⟩⟩
    have hRot1Left : ∀ u : R3, ms96_rotZ90Inv (rotZ90 u) = u := by
      intro u; ext i; rcases hFin3 i with rfl | rfl | rfl <;>
        simp [rotZ90, ms96_rotZ90Inv, BraidClosure.mkR3]
    have hRot1Right : ∀ u : R3, rotZ90 (ms96_rotZ90Inv u) = u := by
      intro u; ext i; rcases hFin3 i with rfl | rfl | rfl <;>
        simp [rotZ90, ms96_rotZ90Inv, BraidClosure.mkR3]
    have hRot1Lin : ∀ u y : R3, ∀ α β : ℝ, rotZ90 (α • u + β • y) = α • rotZ90 u + β • rotZ90 y := by
      intro u y α β; ext i; rcases hFin3 i with rfl | rfl | rfl <;>
        (simp [rotZ90, BraidClosure.mkR3]; try ring)
    have hRotInv1Lin : ∀ u y : R3, ∀ α β : ℝ,
        ms96_rotZ90Inv (α • u + β • y) = α • ms96_rotZ90Inv u + β • ms96_rotZ90Inv y := by
      intro u y α β; ext i; rcases hFin3 i with rfl | rfl | rfl <;>
        (simp [ms96_rotZ90Inv, BraidClosure.mkR3]; try ring)
    have hRot1Dist : ∀ u : R3, plTorusDist (rotZ90 u) = plTorusDist u := by
      intro u; dsimp [plTorusDist]
      have h0 : (rotZ90 u) 0 = -u 1 := rfl
      have h1 : (rotZ90 u) 1 = u 0 := rfl
      have h2 : (rotZ90 u) 2 = u 2 := rfl
      rw [h0, h1, h2, abs_neg, max_comm (|u 1|) (|u 0|)]
    have hRotNInv : ∀ m : ℕ, ∀ u : R3,
        ((rotZ90)^[m]) (((ms96_rotZ90Inv)^[m]) u) = u ∧
        ((ms96_rotZ90Inv)^[m]) (((rotZ90)^[m]) u) = u := by
      intro m; induction m with
      | zero => intro u; simp
      | succ k ih =>
        intro u
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
            Function.iterate_succ_apply', Function.iterate_succ_apply]
        exact ⟨by rw [(ih (ms96_rotZ90Inv u)).1, hRot1Right],
               by rw [(ih (rotZ90 u)).2, hRot1Left]⟩
    have hRotNLin : ∀ m : ℕ, ∀ u y : R3, ∀ α β : ℝ,
        ((rotZ90)^[m]) (α • u + β • y) = α • ((rotZ90)^[m]) u + β • ((rotZ90)^[m]) y := by
      intro m; induction m with
      | zero => intro u y α β; simp
      | succ k ih =>
        intro u y α β
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', ih, hRot1Lin]
    have hRotNAdd : ∀ m : ℕ, ∀ u y : R3,
        ((rotZ90)^[m]) (u + y) = ((rotZ90)^[m]) u + ((rotZ90)^[m]) y :=
      fun m u y => by simpa using hRotNLin m u y 1 1
    have hRotNSmul : ∀ m : ℕ, ∀ (α : ℝ) (u : R3),
        ((rotZ90)^[m]) (α • u) = α • ((rotZ90)^[m]) u :=
      fun m α u => by simpa using hRotNLin m u 0 α 0
    have hRotNDist : ∀ m : ℕ, ∀ u : R3, plTorusDist (((rotZ90)^[m]) u) = plTorusDist u := by
      intro m; induction m with
      | zero => intro u; rfl
      | succ k ih => intro u; rw [Function.iterate_succ_apply', hRot1Dist, ih]
    have hRot4 : ∀ u : R3, ((rotZ90)^[4]) u = u := by
      intro u; ext i; rcases hFin3 i with rfl | rfl | rfl <;>
        simp [Function.iterate_succ_apply', rotZ90, BraidClosure.mkR3]
    have hRotNextVert : ∀ (r : ℝ) (k j : Fin 4),
        shellVert r (nextCornerIdx k) j = ((rotZ90)^[k.val]) (shellVert r (nextCornerIdx 0) j) := by
      intro r k j
      rcases hFin4 k with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · change ((rotZ90)^[0]) _ = ((rotZ90)^[3]) (rotZ90 _)
        rw [← Function.iterate_succ_apply rotZ90 3, hRot4]; rfl
    have hRot1Vert : ∀ (r : ℝ) (k j : Fin 4),
        rotZ90 (shellVert r k j) = shellVert r (nextCornerIdx k) j := by
      intro r k j
      rcases hFin4 k with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · change ((rotZ90)^[4]) _ = ((rotZ90)^[0]) _; rw [hRot4]; rfl
    have hRotTetComb : ∀ (r_a r_b : ℝ) (k j : Fin 4) (h : Fin 2) (m : Fin 3) (b₀ b₁ b₂ b₃ : ℝ),
        (let T := shellTet r_a r_b (k, j, h, m)
         b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2) =
        ((rotZ90)^[k.val])
          (let T₀ := shellTet r_a r_b (0, j, h, m)
           b₀ • T₀.1 + b₁ • T₀.2.1 + b₂ • T₀.2.2.1 + b₃ • T₀.2.2.2) := by
      intro r_a r_b k j h m b₀ b₁ b₂ b₃
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · dsimp only
        rw [hRotNAdd, hRotNAdd, hRotNAdd, hRotNSmul, hRotNSmul, hRotNSmul, hRotNSmul]
        rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
          (dsimp [shellTet, evalShellTet, shellTetVerts, shellTriVerts];
           (repeat rw [hRotNextVert _ k]); rfl)
    have hDelta2D : ∀ (v₀ : Fin 4 × Fin 4) (c : ℝ),
        (∑ k' : Fin 4, ∑ j' : Fin 4, if (k', j') = v₀ then c else 0) = c := by
      rintro ⟨k₀, j₀⟩ c
      have h1 : ∀ k' : Fin 4,
          (∑ j' : Fin 4, if (k', j') = (k₀, j₀) then c else 0) =
            if k' = k₀ then c else 0 := by
        intro k'
        by_cases hk : k' = k₀
        · subst hk; simp only [Prod.mk.injEq, true_and, ↓reduceIte, Fintype.sum_ite_eq']
        · simp only [Prod.mk.injEq, hk, false_and, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [h1, Fintype.sum_ite_eq']
    have hLay1Sum : ∀ (idx : ShellIdx) (b₀ b₁ b₂ b₃ : ℝ),
        (∑ k' : Fin 4, ∑ j' : Fin 4, ms96_baryWeight idx b₀ b₁ b₂ b₃ ((k', j'), ⟨1, by decide⟩)) =
          let (_, _, h, m) := idx
          if h.val = 0 then
            if m.val = 0 then b₂ else if m.val = 1 then b₂ + b₃ else b₁ + b₂ + b₃
          else
            if m.val = 0 then b₃ else if m.val = 1 then b₂ + b₃ else b₁ + b₂ + b₃ := by
      intro ⟨k, j, h, m⟩ b₀ b₁ b₂ b₃
      have hSingle : ∀ (vl₀ : ShellVertLay) (c : ℝ),
          (∑ k' : Fin 4, ∑ j' : Fin 4,
            if (((k', j'), (⟨1, by decide⟩ : Fin 2)) : ShellVertLay) = vl₀ then c else 0) =
            if vl₀.2 = ⟨1, by decide⟩ then c else 0 := by
        rintro ⟨⟨k₀, j₀⟩, l₀⟩ c
        by_cases hl : l₀ = ⟨1, by decide⟩
        · subst hl
          have hEqP : ∀ k' j' : Fin 4,
              ((((k', j'), (⟨1, by decide⟩ : Fin 2)) : ShellVertLay) = ((k₀, j₀), ⟨1, by decide⟩)) ↔
                ((k', j') = (k₀, j₀)) :=
            fun _ _ => ⟨fun h => (Prod.mk.inj h).1, fun h => Prod.ext h rfl⟩
          simp only [hEqP, ↓reduceIte]
          exact hDelta2D (k₀, j₀) c
        · rw [if_neg hl]
          simp only [Prod.mk.injEq, Ne.symm hl, and_false, ↓reduceIte, Finset.sum_const_zero]
      dsimp only [ms96_baryWeight]
      simp only [Finset.sum_add_distrib, hSingle]
      rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
        (dsimp [shellTetVerts]; norm_num; try ring)
    have hMerQuad : ∀ (w : R3) (j : Fin 4) (Q_j Q_j1 : ℝ),
        let j1 := nextCornerIdx j
        let j2 := nextCornerIdx j1
        let jm1 := prevIdx4 j
        0 ≤ Q_j → 0 ≤ Q_j1 → Q_j + Q_j1 < 1 →
        |w 0| ≤ w 1 →
        w 1 - 2 = (stdCorner2 j).1 * Q_j + (stdCorner2 j1).1 * Q_j1 →
        w 2 = (stdCorner2 j).2 * Q_j + (stdCorner2 j1).2 * Q_j1 →
        plTorusDist w = Q_j + Q_j1 ∧
        ms96_northMerQ w j = Q_j ∧
        ms96_northMerQ w j1 = Q_j1 ∧
        ms96_northMerQ w j2 = 0 ∧
        ms96_northMerQ w jm1 = 0 := by
      intro w j Q_j Q_j1 j1 j2 jm1 hQj hQj1 hQlt hw_abs hw1 hw2
      have hw1_gt : 1 < w 1 := by
        rcases hFin4 j with rfl | rfl | rfl | rfl <;>
          (simp only [j1, hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                      hNC4.1, hNC4.2.1, hNC4.2.2.1, hNC4.2.2.2,
                      hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2] at hw1; linarith)
      have hw_max : max (|w 0|) (|w 1|) = w 1 := by
        rw [abs_of_pos (lt_trans zero_lt_one hw1_gt)]
        exact max_eq_right hw_abs
      have hDistFormula : plTorusDist w = max (|w 1 - 2|) (|w 2|) := by
        dsimp [plTorusDist]; rw [hw_max]
      rcases hFin4 j with rfl | rfl | rfl | rfl
      · simp only [j1, j2, jm1, hFinMk4.1, hNC4.1, hNC4.2.1, hPV4.1,
                   hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2] at hw1 hw2 ⊢
        have hw1' : w 1 - 2 = Q_j + Q_j1 := by linarith
        have hw2' : w 2 = Q_j1 - Q_j := by linarith
        have hd : plTorusDist w = Q_j + Q_j1 := by
          rw [hDistFormula, hw1', abs_of_nonneg (by linarith)]
          exact max_eq_left (abs_le.mpr ⟨by rw [hw2']; linarith, by rw [hw2']; linarith⟩)
        refine ⟨hd, ?_, ?_, ?_, ?_⟩
        · dsimp only [ms96_northMerQ]; simp only [hSC2.1]; rw [hd, hw1', hw2']
          rw [show Q_j + Q_j1 + 1 * (Q_j + Q_j1) = 2 * (Q_j + Q_j1) by ring,
              show Q_j + Q_j1 + -1 * (Q_j1 - Q_j) = 2 * Q_j by ring,
              min_eq_right (by linarith), max_eq_right (by linarith)]; ring
        · dsimp only [ms96_northMerQ]; simp only [hSC2.2.1]; rw [hd, hw1', hw2']
          rw [show Q_j + Q_j1 + 1 * (Q_j + Q_j1) = 2 * (Q_j + Q_j1) by ring,
              show Q_j + Q_j1 + 1 * (Q_j1 - Q_j) = 2 * Q_j1 by ring,
              min_eq_right (by linarith), max_eq_right (by linarith)]; ring
        · dsimp only [ms96_northMerQ]; simp only [hSC2.2.2.1]; rw [hd, hw1']
          rw [show Q_j + Q_j1 + -1 * (Q_j + Q_j1) = 0 by ring,
              max_eq_left (min_le_left 0 _), zero_div]
        · dsimp only [ms96_northMerQ]; simp only [hSC2.2.2.2]; rw [hd, hw1']
          rw [show Q_j + Q_j1 + -1 * (Q_j + Q_j1) = 0 by ring,
              max_eq_left (min_le_left 0 _), zero_div]
      · simp only [j1, j2, jm1, hFinMk4.2.1, hNC4.2.1, hNC4.2.2.1, hPV4.2.1,
                   hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2] at hw1 hw2 ⊢
        have hw1' : w 1 - 2 = Q_j - Q_j1 := by linarith
        have hw2' : w 2 = Q_j + Q_j1 := by linarith
        have hd : plTorusDist w = Q_j + Q_j1 := by
          rw [hDistFormula, hw2', abs_of_nonneg (add_nonneg hQj hQj1)]
          exact max_eq_right (abs_le.mpr ⟨by rw [hw1']; linarith, by rw [hw1']; linarith⟩)
        refine ⟨hd, ?_, ?_, ?_, ?_⟩
        · dsimp only [ms96_northMerQ]; simp only [hSC2.2.1]; rw [hd, hw1', hw2']
          rw [show Q_j + Q_j1 + 1 * (Q_j - Q_j1) = 2 * Q_j by ring,
              show Q_j + Q_j1 + 1 * (Q_j + Q_j1) = 2 * (Q_j + Q_j1) by ring,
              min_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · dsimp only [ms96_northMerQ]; simp only [hSC2.2.2.1]; rw [hd, hw1', hw2']
          rw [show Q_j + Q_j1 + -1 * (Q_j - Q_j1) = 2 * Q_j1 by ring,
              show Q_j + Q_j1 + 1 * (Q_j + Q_j1) = 2 * (Q_j + Q_j1) by ring,
              min_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · dsimp only [ms96_northMerQ]; simp only [hSC2.2.2.2]; rw [hd, hw2']
          rw [show Q_j + Q_j1 + -1 * (Q_j + Q_j1) = 0 by ring,
              max_eq_left (min_le_right _ 0), zero_div]
        · dsimp only [ms96_northMerQ]; simp only [hSC2.1]; rw [hd, hw2']
          rw [show Q_j + Q_j1 + -1 * (Q_j + Q_j1) = 0 by ring,
              max_eq_left (min_le_right _ 0), zero_div]
      · simp only [j1, j2, jm1, hFinMk4.2.2.1, hNC4.2.2.1, hNC4.2.2.2, hPV4.2.2.1,
                   hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2] at hw1 hw2 ⊢
        have hw1' : w 1 - 2 = -(Q_j + Q_j1) := by linarith
        have hw2' : w 2 = Q_j - Q_j1 := by linarith
        have hd : plTorusDist w = Q_j + Q_j1 := by
          rw [hDistFormula, hw1', abs_neg, abs_of_nonneg (by linarith)]
          exact max_eq_left (abs_le.mpr ⟨by rw [hw2']; linarith, by rw [hw2']; linarith⟩)
        refine ⟨hd, ?_, ?_, ?_, ?_⟩
        · dsimp only [ms96_northMerQ]; simp only [hSC2.2.2.1]; rw [hd, hw1', hw2']
          rw [show Q_j + Q_j1 + -1 * -(Q_j + Q_j1) = 2 * (Q_j + Q_j1) by ring,
              show Q_j + Q_j1 + 1 * (Q_j - Q_j1) = 2 * Q_j by ring,
              min_eq_right (by linarith), max_eq_right (by linarith)]; ring
        · dsimp only [ms96_northMerQ]; simp only [hSC2.2.2.2]; rw [hd, hw1', hw2']
          rw [show Q_j + Q_j1 + -1 * -(Q_j + Q_j1) = 2 * (Q_j + Q_j1) by ring,
              show Q_j + Q_j1 + -1 * (Q_j - Q_j1) = 2 * Q_j1 by ring,
              min_eq_right (by linarith), max_eq_right (by linarith)]; ring
        · dsimp only [ms96_northMerQ]; simp only [hSC2.1]; rw [hd, hw1']
          rw [show Q_j + Q_j1 + 1 * -(Q_j + Q_j1) = 0 by ring,
              max_eq_left (min_le_left 0 _), zero_div]
        · dsimp only [ms96_northMerQ]; simp only [hSC2.2.1]; rw [hd, hw1']
          rw [show Q_j + Q_j1 + 1 * -(Q_j + Q_j1) = 0 by ring,
              max_eq_left (min_le_left 0 _), zero_div]
      · simp only [j1, j2, jm1, hFinMk4.2.2.2, hNC4.2.2.2, hNC4.1, hPV4.2.2.2,
                   hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2] at hw1 hw2 ⊢
        have hw1' : w 1 - 2 = Q_j1 - Q_j := by linarith
        have hw2' : w 2 = -(Q_j + Q_j1) := by linarith
        have hd : plTorusDist w = Q_j + Q_j1 := by
          rw [hDistFormula, hw2', abs_neg, abs_of_nonneg (add_nonneg hQj hQj1)]
          exact max_eq_right (abs_le.mpr ⟨by rw [hw1']; linarith, by rw [hw1']; linarith⟩)
        refine ⟨hd, ?_, ?_, ?_, ?_⟩
        · dsimp only [ms96_northMerQ]; simp only [hSC2.2.2.2]; rw [hd, hw1', hw2']
          rw [show Q_j + Q_j1 + -1 * (Q_j1 - Q_j) = 2 * Q_j by ring,
              show Q_j + Q_j1 + -1 * -(Q_j + Q_j1) = 2 * (Q_j + Q_j1) by ring,
              min_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · dsimp only [ms96_northMerQ]; simp only [hSC2.1]; rw [hd, hw1', hw2']
          rw [show Q_j + Q_j1 + 1 * (Q_j1 - Q_j) = 2 * Q_j1 by ring,
              show Q_j + Q_j1 + -1 * -(Q_j + Q_j1) = 2 * (Q_j + Q_j1) by ring,
              min_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · dsimp only [ms96_northMerQ]; simp only [hSC2.2.1]; rw [hd, hw2']
          rw [show Q_j + Q_j1 + 1 * -(Q_j + Q_j1) = 0 by ring,
              max_eq_left (min_le_right _ 0), zero_div]
        · dsimp only [ms96_northMerQ]; simp only [hSC2.2.2.1]; rw [hd, hw2']
          rw [show Q_j + Q_j1 + 1 * -(Q_j + Q_j1) = 0 by ring,
              max_eq_left (min_le_right _ 0), zero_div]
    have hNorthTetCoords : ∀ (r_a r_b : ℝ) (j : Fin 4) (h : Fin 2) (m : Fin 3) (b₀ b₁ b₂ b₃ : ℝ),
        0 < r_a → r_a < 1 → 0 < r_b → r_b < 1 →
        0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
        let T₀ := shellTet r_a r_b (0, j, h, m)
        let w := b₀ • T₀.1 + b₁ • T₀.2.1 + b₂ • T₀.2.2.1 + b₃ • T₀.2.2.2
        let z0 : Fin 2 := ⟨0, by decide⟩
        let z1 : Fin 2 := ⟨1, by decide⟩
        let j1 := nextCornerIdx j
        let W := ms96_baryWeight (0, j, h, m) b₀ b₁ b₂ b₃
        let Q_j := r_a * (W ((0, j), z0) + W ((1, j), z0)) +
                   r_b * (W ((0, j), z1) + W ((1, j), z1))
        let Q_j1 := r_a * (W ((0, j1), z0) + W ((1, j1), z0)) +
                    r_b * (W ((0, j1), z1) + W ((1, j1), z1))
        let τ := ∑ k' : Fin 4, ∑ j' : Fin 4, W ((k', j'), z1)
        0 ≤ Q_j ∧ 0 ≤ Q_j1 ∧ Q_j + Q_j1 = r_a * (1 - τ) + r_b * τ ∧ Q_j + Q_j1 < 1 ∧
        |w 0| ≤ w 1 ∧
        w 1 - 2 = (stdCorner2 j).1 * Q_j + (stdCorner2 j1).1 * Q_j1 ∧
        w 2 = (stdCorner2 j).2 * Q_j + (stdCorner2 j1).2 * Q_j1 ∧
        (w 1 - w 0) / 2 =
          (2 + r_a * (stdCorner2 j).1) * W ((1, j), z0) +
          (2 + r_b * (stdCorner2 j).1) * W ((1, j), z1) +
          (2 + r_a * (stdCorner2 j1).1) * W ((1, j1), z0) +
          (2 + r_b * (stdCorner2 j1).1) * W ((1, j1), z1) := by
      intro r_a r_b j h m b₀ b₁ b₂ b₃ hra0 hra1 hrb0 hrb1 hb₀ hb₁ hb₂ hb₃ hbsum
      dsimp only
      rw [hLay1Sum]
      have hjNe : j ≠ nextCornerIdx j := Ne.symm (hNoChord j).1
      have h10 : (1 : Fin 4) ≠ 0 := by decide
      have hz01 : (0 : Fin 2) ≠ 1 := by decide
      have hMa_j : 0 < 2 + r_a * (stdCorner2 j).1 := by
        rcases hFin4 j with rfl | rfl | rfl | rfl <;>
          (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                      hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
      have hMb_j : 0 < 2 + r_b * (stdCorner2 j).1 := by
        rcases hFin4 j with rfl | rfl | rfl | rfl <;>
          (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                      hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
      have hMa_j1 : 0 < 2 + r_a * (stdCorner2 (nextCornerIdx j)).1 := by
        rcases hFin4 j with rfl | rfl | rfl | rfl <;>
          (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                      hNC4.1, hNC4.2.1, hNC4.2.2.1, hNC4.2.2.2,
                      hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
      have hMb_j1 : 0 < 2 + r_b * (stdCorner2 (nextCornerIdx j)).1 := by
        rcases hFin4 j with rfl | rfl | rfl | rfl <;>
          (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                      hNC4.1, hNC4.2.1, hNC4.2.2.1, hNC4.2.2.2,
                      hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
      have hb0_sub : b₀ = 1 - b₁ - b₂ - b₃ := by linarith [hbsum]
      have hra_b0 := mul_nonneg (le_of_lt hra0) hb₀
      have hra_b1 := mul_nonneg (le_of_lt hra0) hb₁
      have hra_b2 := mul_nonneg (le_of_lt hra0) hb₂
      have hra_b3 := mul_nonneg (le_of_lt hra0) hb₃
      have hrb_b0 := mul_nonneg (le_of_lt hrb0) hb₀
      have hrb_b1 := mul_nonneg (le_of_lt hrb0) hb₁
      have hrb_b2 := mul_nonneg (le_of_lt hrb0) hb₂
      have hrb_b3 := mul_nonneg (le_of_lt hrb0) hb₃
      have hua0 : r_a * b₀ ≤ max r_a r_b * b₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) hb₀
      have hua1 : r_a * b₁ ≤ max r_a r_b * b₁ := mul_le_mul_of_nonneg_right (le_max_left _ _) hb₁
      have hua2 : r_a * b₂ ≤ max r_a r_b * b₂ := mul_le_mul_of_nonneg_right (le_max_left _ _) hb₂
      have hua3 : r_a * b₃ ≤ max r_a r_b * b₃ := mul_le_mul_of_nonneg_right (le_max_left _ _) hb₃
      have hub0 : r_b * b₀ ≤ max r_a r_b * b₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hb₀
      have hub1 : r_b * b₁ ≤ max r_a r_b * b₁ := mul_le_mul_of_nonneg_right (le_max_right _ _) hb₁
      have hub2 : r_b * b₂ ≤ max r_a r_b * b₂ := mul_le_mul_of_nonneg_right (le_max_right _ _) hb₂
      have hub3 : r_b * b₃ ≤ max r_a r_b * b₃ := mul_le_mul_of_nonneg_right (le_max_right _ _) hb₃
      have hrm_sum :
          max r_a r_b * b₀ + max r_a r_b * b₁ + max r_a r_b * b₂ + max r_a r_b * b₃ < 1 := by
        calc max r_a r_b * b₀ + max r_a r_b * b₁ + max r_a r_b * b₂ + max r_a r_b * b₃
            = max r_a r_b * (b₀ + b₁ + b₂ + b₃) := by ring
          _ = max r_a r_b := by rw [hbsum, mul_one]
          _ < 1 := max_lt hra1 hrb1
      have hm_a_j_0 := mul_nonneg hb₀ (le_of_lt hMa_j)
      have hm_a_j_1 := mul_nonneg hb₁ (le_of_lt hMa_j)
      have hm_b_j_0 := mul_nonneg hb₀ (le_of_lt hMb_j)
      have hm_b_j_1 := mul_nonneg hb₁ (le_of_lt hMb_j)
      have hm_b_j_2 := mul_nonneg hb₂ (le_of_lt hMb_j)
      have hm_b_j_3 := mul_nonneg hb₃ (le_of_lt hMb_j)
      have hm_a_j1_0 := mul_nonneg hb₀ (le_of_lt hMa_j1)
      have hm_a_j1_1 := mul_nonneg hb₁ (le_of_lt hMa_j1)
      have hm_a_j1_2 := mul_nonneg hb₂ (le_of_lt hMa_j1)
      have hm_a_j1_3 := mul_nonneg hb₃ (le_of_lt hMa_j1)
      have hm_b_j1_0 := mul_nonneg hb₀ (le_of_lt hMb_j1)
      have hm_b_j1_1 := mul_nonneg hb₁ (le_of_lt hMb_j1)
      have hm_b_j1_2 := mul_nonneg hb₂ (le_of_lt hMb_j1)
      have hm_b_j1_3 := mul_nonneg hb₃ (le_of_lt hMb_j1)
      rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
        (dsimp only [ms96_baryWeight, shellTet, evalShellTet, shellTetVerts, shellTriVerts];
         simp only [hFinMk2.1, hFinMk2.2, hVal2.1, hVal2.2, Prod.mk.injEq,
           show nextCornerIdx (0 : Fin 4) = 1 by decide,
           eq_self, Nat.reduceEqDiff,
           hjNe, Ne.symm hjNe, h10, Ne.symm h10, hz01, Ne.symm hz01,
           and_true, true_and, and_false, false_and, and_self, ↓reduceIte,
           zero_add, add_zero, mul_zero];
         refine ⟨by (try simp only [mul_add]); linarith,
           by (try simp only [mul_add]); linarith,
           by rw [hb0_sub]; ring,
           by (try simp only [mul_add]); linarith,
           ?_, ?_, ?_, ?_⟩;
         · rw [abs_le, hCoordLin4, hCoordLin4]
           simp only [(hSV0 _ _).1, (hSV0 _ _).2.1, (hSV1 _ _).1, (hSV1 _ _).2.1, mul_neg]
           exact ⟨by linarith, by linarith⟩
         · rw [hCoordLin4]; simp only [(hSV0 _ _).2.1, (hSV1 _ _).2.1]; rw [hb0_sub]; ring
         · rw [hCoordLin4]; simp only [(hSV0 _ _).2.2, (hSV1 _ _).2.2]; ring
         · rw [hCoordLin4, hCoordLin4]
           simp only [(hSV0 _ _).1, (hSV0 _ _).2.1, (hSV1 _ _).1, (hSV1 _ _).2.1]; ring)
    have hS3_1 : ∀ (r_a r_b : ℝ) (idx : ShellIdx) (b₀ b₁ b₂ b₃ : ℝ),
        0 < r_a → r_a < 1 → 0 < r_b → r_b < 1 →
        0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
        let T := shellTet r_a r_b idx
        let u := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
        let τ := ∑ k' : Fin 4, ∑ j' : Fin 4,
          ms96_baryWeight idx b₀ b₁ b₂ b₃ ((k', j'), ⟨1, by decide⟩)
        plTorusDist u = r_a * (1 - τ) + r_b * τ := by
      rintro r_a r_b ⟨k, j, h, m⟩ b₀ b₁ b₂ b₃ hra0 hra1 hrb0 hrb1 hb₀ hb₁ hb₂ hb₃ hbsum
      dsimp only
      rw [hRotTetComb r_a r_b k j h m b₀ b₁ b₂ b₃, hRotNDist]
      have hTauEq :
          (∑ k' : Fin 4, ∑ j' : Fin 4,
            ms96_baryWeight (k, j, h, m) b₀ b₁ b₂ b₃ ((k', j'), ⟨1, by decide⟩)) =
          (∑ k' : Fin 4, ∑ j' : Fin 4,
            ms96_baryWeight (0, j, h, m) b₀ b₁ b₂ b₃ ((k', j'), ⟨1, by decide⟩)) := by
        rw [hLay1Sum, hLay1Sum]
      rw [hTauEq]
      obtain ⟨hQj, hQj1, hQsum, hQlt, hw_abs, hw1, hw2, _⟩ :=
        hNorthTetCoords r_a r_b j h m b₀ b₁ b₂ b₃ hra0 hra1 hrb0 hrb1 hb₀ hb₁ hb₂ hb₃ hbsum
      have hM := hMerQuad _ j _ _ hQj hQj1 hQlt hw_abs hw1 hw2
      exact hM.1.trans hQsum
    have hFwdNorth : ∀ (r₁ r₂ : ℝ), 0 < r₁ → r₁ < r₂ → r₂ < 1 →
        ∀ (j : Fin 4) (h : Fin 2) (m : Fin 3) (b₀ b₁ b₂ b₃ : ℝ),
          0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
          let T₀ := shellTet r₁ r₂ (0, j, h, m)
          let w := b₀ • T₀.1 + b₁ • T₀.2.1 + b₂ • T₀.2.2.1 + b₃ • T₀.2.2.2
          ∀ vl : ShellVertLay,
            ms96_northSliceWeight r₁ r₂ w vl = ms96_baryWeight (0, j, h, m) b₀ b₁ b₂ b₃ vl := by
      intro r₁ r₂ hr₁ hr₁₂ hr₂ j h m b₀ b₁ b₂ b₃ hb₀ hb₁ hb₂ hb₃ hbsum
      dsimp only
      let T₀ := shellTet r₁ r₂ (0, j, h, m)
      let w := b₀ • T₀.1 + b₁ • T₀.2.1 + b₂ • T₀.2.2.1 + b₃ • T₀.2.2.2
      have hr₂_pos : 0 < r₂ := lt_trans hr₁ hr₁₂
      have hr₁_ne : r₁ ≠ 0 := ne_of_gt hr₁
      have hr₂_ne : r₂ ≠ 0 := ne_of_gt hr₂_pos
      have hdr_pos : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
      have hdr_ne : r₂ - r₁ ≠ 0 := ne_of_gt hdr_pos
      let z0 : Fin 2 := ⟨0, by decide⟩
      let z1 : Fin 2 := ⟨1, by decide⟩
      let j1 := nextCornerIdx j
      let j2 := nextCornerIdx j1
      let jm1 := prevIdx4 j
      let M₁_j := 2 + r₁ * (stdCorner2 j).1
      let M₂_j := 2 + r₂ * (stdCorner2 j).1
      let M₁_j1 := 2 + r₁ * (stdCorner2 j1).1
      let M₂_j1 := 2 + r₂ * (stdCorner2 j1).1
      have hM1j_pos : 0 < M₁_j := by
        dsimp only [M₁_j]
        rcases hFin4 j with rfl | rfl | rfl | rfl <;>
          (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                      hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
      have hM2j_pos : 0 < M₂_j := by
        dsimp only [M₂_j]
        rcases hFin4 j with rfl | rfl | rfl | rfl <;>
          (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                      hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
      have hM1j1_pos : 0 < M₁_j1 := by
        dsimp only [M₁_j1, j1]
        rcases hFin4 j with rfl | rfl | rfl | rfl <;>
          (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                      hNC4.1, hNC4.2.1, hNC4.2.2.1, hNC4.2.2.2,
                      hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
      have hM2j1_pos : 0 < M₂_j1 := by
        dsimp only [M₂_j1, j1]
        rcases hFin4 j with rfl | rfl | rfl | rfl <;>
          (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                      hNC4.1, hNC4.2.1, hNC4.2.2.1, hNC4.2.2.2,
                      hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
      have hM1j_ne : M₁_j ≠ 0 := ne_of_gt hM1j_pos
      have hM2j_ne : M₂_j ≠ 0 := ne_of_gt hM2j_pos
      have hM1j1_ne : M₁_j1 ≠ 0 := ne_of_gt hM1j1_pos
      have hM2j1_ne : M₂_j1 ≠ 0 := ne_of_gt hM2j1_pos
      obtain ⟨hQj, hQj1, hQsum, hQlt, hw_abs, hw1, hw2, hL1_eq⟩ :=
        hNorthTetCoords r₁ r₂ j h m b₀ b₁ b₂ b₃ hr₁ (lt_trans hr₁₂ hr₂) hr₂_pos hr₂
          hb₀ hb₁ hb₂ hb₃ hbsum
      obtain ⟨hd_eq, hMQ_j, hMQ_j1, hMQ_j2, hMQ_jm1⟩ :=
        hMerQuad w j _ _ hQj hQj1 hQlt hw_abs hw1 hw2
      let W := ms96_baryWeight (0, j, h, m) b₀ b₁ b₂ b₃
      let τ := ∑ k' : Fin 4, ∑ j' : Fin 4, W ((k', j'), z1)
      have hTau_eq : (plTorusDist w - r₁) / (r₂ - r₁) = τ := by
        rw [hd_eq, hQsum]
        field_simp [hdr_ne]; ring
      have hZeroMerRay1 : ∀ q : Fin 4, ms96_northMerQ w q = 0 →
          ms96_northRay1B1 r₁ r₂ w q = 0 ∧ ms96_northRay1B0 r₁ r₂ w q = 0 := by
        intro q hMq0
        have hTauRem_ge : 0 ≤ (plTorusDist w - r₁) / (r₂ - r₁) -
            min ((plTorusDist w - r₁) / (r₂ - r₁)) (ms96_northMerQ w (nextCornerIdx q) / r₂) :=
          sub_nonneg.mpr (min_le_left _ _)
        have hLrem_ge : 0 ≤ max (0 : ℝ) ((w 1 - w 0) / 2 -
            ((2 + r₁ * (stdCorner2 (nextCornerIdx q)).1) *
              (max (0 : ℝ) (ms96_northMerQ w (nextCornerIdx q) -
                r₂ * ((plTorusDist w - r₁) / (r₂ - r₁))) / r₁) +
             (2 + r₂ * (stdCorner2 (nextCornerIdx q)).1) *
              min ((plTorusDist w - r₁) / (r₂ - r₁))
                (ms96_northMerQ w (nextCornerIdx q) / r₂))) := le_max_left 0 _
        have hM2q_pos : 0 < 2 + r₂ * (stdCorner2 q).1 := by
          rcases hFin4 q with rfl | rfl | rfl | rfl <;>
            (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                        hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
        refine ⟨?_, ?_⟩
        · dsimp [ms96_northRay1B1]
          rw [hMq0, zero_div,
              min_eq_left (div_nonneg hLrem_ge (le_of_lt hM2q_pos)),
              min_eq_right hTauRem_ge]
        · dsimp [ms96_northRay1B0]
          rw [hMq0]
          have hProd : 0 ≤ r₂ * ((plTorusDist w - r₁) / (r₂ - r₁) -
              min ((plTorusDist w - r₁) / (r₂ - r₁))
                (ms96_northMerQ w (nextCornerIdx q) / r₂)) :=
            mul_nonneg (le_of_lt hr₂_pos) hTauRem_ge
          have hNeg : (0 - r₂ * ((plTorusDist w - r₁) / (r₂ - r₁) -
              min ((plTorusDist w - r₁) / (r₂ - r₁))
                (ms96_northMerQ w (nextCornerIdx q) / r₂))) / r₁ ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith [hProd]) (le_of_lt hr₁)
          exact max_eq_left (le_trans (min_le_left _ _) hNeg)
      have hZ_j2 := hZeroMerRay1 j2 hMQ_j2
      have hZ_jm1 := hZeroMerRay1 jm1 hMQ_jm1
      have hSumFin4 : ∀ f : Fin 4 → ℝ, ∑ q : Fin 4, f q = f j + f j1 + f j2 + f jm1 := by
        intro f
        rcases hFin4 j with rfl | rfl | rfl | rfl <;>
          (rw [Fin.sum_univ_four];
           simp only [j1, j2, jm1, hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                      hNC4.1, hNC4.2.1, hNC4.2.2.1, hNC4.2.2.2,
                      hPV4.1, hPV4.2.1, hPV4.2.2.1, hPV4.2.2.2]; try ring)
      have hSumB1 : ∑ q : Fin 4, ms96_northRay1B1 r₁ r₂ w q =
          ms96_northRay1B1 r₁ r₂ w j + ms96_northRay1B1 r₁ r₂ w j1 := by
        rw [hSumFin4, hZ_j2.1, hZ_jm1.1]; ring
      have hTau_nonneg : 0 ≤ τ := by
        dsimp [τ]; rw [hLay1Sum]
        rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
          (dsimp; linarith)
      have hL1_nonneg : 0 ≤ (w 1 - w 0) / 2 := by
        obtain ⟨h0a, h0b⟩ := abs_le.mp hw_abs; linarith
      have hZ0_tau : max (0 : ℝ) (0 - r₂ * τ) = 0 :=
        max_eq_left (by linarith [mul_nonneg (le_of_lt hr₂_pos) hTau_nonneg])
      have hB1_j1_simp :
          ms96_northRay1B1 r₁ r₂ w j1 =
            min τ (min (ms96_northMerQ w j1 / r₂) ((w 1 - w 0) / 2 / M₂_j1)) := by
        dsimp [ms96_northRay1B1]
        change min ((plTorusDist w - r₁) / (r₂ - r₁) -
            min ((plTorusDist w - r₁) / (r₂ - r₁)) (ms96_northMerQ w j2 / r₂))
          (min (ms96_northMerQ w j1 / r₂)
            (max 0 ((w 1 - w 0) / 2 -
              ((2 + r₁ * (stdCorner2 j2).1) *
                (max 0 (ms96_northMerQ w j2 - r₂ * ((plTorusDist w - r₁) / (r₂ - r₁))) / r₁) +
               (2 + r₂ * (stdCorner2 j2).1) *
                min ((plTorusDist w - r₁) / (r₂ - r₁)) (ms96_northMerQ w j2 / r₂))) / M₂_j1)) = _
        rw [hTau_eq, hMQ_j2, zero_div, min_eq_right hTau_nonneg, sub_zero,
            hZ0_tau, zero_div, mul_zero, mul_zero, add_zero, sub_zero,
            max_eq_right hL1_nonneg]
      have hB0_j1_simp :
          ms96_northRay1B0 r₁ r₂ w j1 =
            max (0 : ℝ) (min ((ms96_northMerQ w j1 - r₂ * τ) / r₁)
                             (((w 1 - w 0) / 2 - M₂_j1 * τ) / M₁_j1)) := by
        dsimp [ms96_northRay1B0]
        change max 0 (min ((ms96_northMerQ w j1 - r₂ *
              ((plTorusDist w - r₁) / (r₂ - r₁) -
                min ((plTorusDist w - r₁) / (r₂ - r₁)) (ms96_northMerQ w j2 / r₂))) / r₁)
            ((max 0 ((w 1 - w 0) / 2 -
              ((2 + r₁ * (stdCorner2 j2).1) *
                (max 0 (ms96_northMerQ w j2 - r₂ * ((plTorusDist w - r₁) / (r₂ - r₁))) / r₁) +
               (2 + r₂ * (stdCorner2 j2).1) *
                min ((plTorusDist w - r₁) / (r₂ - r₁)) (ms96_northMerQ w j2 / r₂))) -
              M₂_j1 * ((plTorusDist w - r₁) / (r₂ - r₁) -
                min ((plTorusDist w - r₁) / (r₂ - r₁)) (ms96_northMerQ w j2 / r₂))) / M₁_j1)) = _
        rw [hTau_eq, hMQ_j2, zero_div, min_eq_right hTau_nonneg, sub_zero,
            hZ0_tau, zero_div, mul_zero, mul_zero, add_zero, sub_zero,
            max_eq_right hL1_nonneg]
      have hRay1_6cases :
          ms96_northRay1B1 r₁ r₂ w j1 = W ((1, j1), z1) ∧
          ms96_northRay1B0 r₁ r₂ w j1 = W ((1, j1), z0) ∧
          ms96_northRay1B1 r₁ r₂ w j = W ((1, j), z1) ∧
          ms96_northRay1B0 r₁ r₂ w j = W ((1, j), z0) := by
        have hjNe : j ≠ nextCornerIdx j := Ne.symm (hNoChord j).1
        have h10 : (1 : Fin 4) ≠ 0 := by decide
        have hz01 : (0 : Fin 2) ≠ 1 := by decide
        have hB1_j_simp : ms96_northRay1B1 r₁ r₂ w j =
            let diag1 := min τ (ms96_northMerQ w j1 / r₂)
            let diag0 := max (0 : ℝ) (ms96_northMerQ w j1 - r₂ * τ) / r₁
            let L_diag := M₁_j1 * diag0 + M₂_j1 * diag1
            let tau_rem := τ - diag1
            let L_rem := max (0 : ℝ) ((w 1 - w 0) / 2 - L_diag)
            min tau_rem (min (ms96_northMerQ w j / r₂) (L_rem / M₂_j)) := by
          dsimp [ms96_northRay1B1, M₁_j1, M₂_j, M₂_j1, j1]; rw [hTau_eq]
        have hB0_j_simp : ms96_northRay1B0 r₁ r₂ w j =
            let diag1 := min τ (ms96_northMerQ w j1 / r₂)
            let diag0 := max (0 : ℝ) (ms96_northMerQ w j1 - r₂ * τ) / r₁
            let L_diag := M₁_j1 * diag0 + M₂_j1 * diag1
            let tau_rem := τ - diag1
            let L_rem := max (0 : ℝ) ((w 1 - w 0) / 2 - L_diag)
            max (0 : ℝ) (min ((ms96_northMerQ w j - r₂ * tau_rem) / r₁)
                             ((L_rem - M₂_j * tau_rem) / M₁_j)) := by
          dsimp [ms96_northRay1B0, M₁_j, M₁_j1, M₂_j, M₂_j1, j1]; rw [hTau_eq]
        have hL1_M : (w 1 - w 0) / 2 =
            M₁_j * W ((1, j), z0) + M₂_j * W ((1, j), z1) +
            M₁_j1 * W ((1, j1), z0) + M₂_j1 * W ((1, j1), z1) := hL1_eq
        rw [hB1_j1_simp, hB0_j1_simp, hB1_j_simp, hB0_j_simp, hMQ_j, hMQ_j1, hL1_M]
        dsimp only [τ]
        rw [hLay1Sum]
        clear hB1_j1_simp hB0_j1_simp hB1_j_simp hB0_j_simp hSumB1 hZ_j2 hZ_jm1
          hZeroMerRay1 hTau_eq hd_eq hMQ_j hMQ_j1 hMQ_j2 hMQ_jm1 hw_abs hw1 hw2 hL1_eq hL1_M
          hTau_nonneg hL1_nonneg hZ0_tau τ w T₀
        rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl
        all_goals
          dsimp only [W, ms96_baryWeight, shellTetVerts, shellTriVerts, j1, z0, z1]
          simp only [hFinMk2.1, hFinMk2.2, Prod.mk.injEq, show nextCornerIdx (0 : Fin 4) = 1 by decide,
            eq_self, Nat.reduceEqDiff,
            hjNe, Ne.symm hjNe, h10, Ne.symm h10, hz01, Ne.symm hz01,
            and_true, true_and, and_false, false_and, and_self, ↓reduceIte,
            zero_add, add_zero, mul_zero]
        · have hQ1_ge : b₂ ≤ (r₁ * (b₁ + b₃) + r₂ * b₂) / r₂ := by
            rw [le_div_iff₀ hr₂_pos]; linarith [mul_nonneg (le_of_lt hr₁) (add_nonneg hb₁ hb₃)]
          have hL1_ge : b₂ ≤ (M₁_j1 * b₃ + M₂_j1 * b₂) / M₂_j1 := by
            rw [le_div_iff₀ hM2j1_pos]; linarith [mul_nonneg (le_of_lt hM1j1_pos) hb₃]
          have hD1 : min b₂ ((r₁ * (b₁ + b₃) + r₂ * b₂) / r₂) = b₂ := min_eq_left hQ1_ge
          have hD0 : max (0 : ℝ) (r₁ * (b₁ + b₃) + r₂ * b₂ - r₂ * b₂) / r₁ = b₁ + b₃ := by
            rw [show r₁ * (b₁ + b₃) + r₂ * b₂ - r₂ * b₂ = r₁ * (b₁ + b₃) by ring,
                max_eq_right (mul_nonneg (le_of_lt hr₁) (add_nonneg hb₁ hb₃))]
            field_simp [hr₁_ne]
          have hLrem0 : max (0 : ℝ) (M₁_j1 * b₃ + M₂_j1 * b₂ - (M₁_j1 * (b₁ + b₃) + M₂_j1 * b₂)) = 0 := by
            rw [show M₁_j1 * b₃ + M₂_j1 * b₂ - (M₁_j1 * (b₁ + b₃) + M₂_j1 * b₂) = -(M₁_j1 * b₁) by ring]
            exact max_eq_left (neg_nonpos.mpr (mul_nonneg (le_of_lt hM1j1_pos) hb₁))
          refine ⟨?_, ?_, ?_, ?_⟩
          · exact le_antisymm (min_le_left _ _) (le_min le_rfl (le_min hQ1_ge hL1_ge))
          · rw [show (r₁ * (b₁ + b₃) + r₂ * b₂ - r₂ * b₂) / r₁ = b₁ + b₃ by field_simp [hr₁_ne]; ring,
                show (M₁_j1 * b₃ + M₂_j1 * b₂ - M₂_j1 * b₂) / M₁_j1 = b₃ by field_simp [hM1j1_ne]; ring,
                min_eq_right (by linarith), max_eq_right hb₃]
          · rw [hD1, sub_self]
            refine min_eq_left (le_min ?_ ?_)
            · exact div_nonneg (mul_nonneg (le_of_lt hr₁) hb₀) (le_of_lt hr₂_pos)
            · exact div_nonneg (le_max_left 0 _) (le_of_lt hM2j_pos)
          · rw [hD1, hD0, sub_self, mul_zero, sub_zero, hLrem0, mul_zero, sub_zero, zero_div,
                min_eq_right (div_nonneg (mul_nonneg (le_of_lt hr₁) hb₀) (le_of_lt hr₁)), max_self]
        · have hQ1_ge : b₂ + b₃ ≤ (r₁ * b₁ + r₂ * (b₂ + b₃)) / r₂ := by
            rw [le_div_iff₀ hr₂_pos]; linarith [mul_nonneg (le_of_lt hr₁) hb₁]
          have hL1_eq' : M₂_j1 * b₃ / M₂_j1 = b₃ := by field_simp [hM2j1_ne]
          have hMinIn : min ((r₁ * b₁ + r₂ * (b₂ + b₃)) / r₂) b₃ = b₃ := min_eq_right (by linarith [hQ1_ge])
          have hD1 : min (b₂ + b₃) ((r₁ * b₁ + r₂ * (b₂ + b₃)) / r₂) = b₂ + b₃ := min_eq_left hQ1_ge
          have hD0 : max (0 : ℝ) (r₁ * b₁ + r₂ * (b₂ + b₃) - r₂ * (b₂ + b₃)) / r₁ = b₁ := by
            rw [show r₁ * b₁ + r₂ * (b₂ + b₃) - r₂ * (b₂ + b₃) = r₁ * b₁ by ring,
                max_eq_right (mul_nonneg (le_of_lt hr₁) hb₁)]
            field_simp [hr₁_ne]
          have hLrem0 : max (0 : ℝ) (M₂_j1 * b₃ - (M₁_j1 * b₁ + M₂_j1 * (b₂ + b₃))) = 0 :=
            max_eq_left (by linarith [mul_nonneg (le_of_lt hM1j1_pos) hb₁, mul_nonneg (le_of_lt hM2j1_pos) hb₂])
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hL1_eq', hMinIn, min_eq_right (by linarith)]
          · have hNeg : (M₂_j1 * b₃ - M₂_j1 * (b₂ + b₃)) / M₁_j1 ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith [mul_nonneg (le_of_lt hM2j1_pos) hb₂]) (le_of_lt hM1j1_pos)
            exact max_eq_left (le_trans (min_le_right _ _) hNeg)
          · rw [hD1, sub_self]
            exact min_eq_left (le_min (div_nonneg (mul_nonneg (le_of_lt hr₁) hb₀) (le_of_lt hr₂_pos))
              (div_nonneg (le_max_left 0 _) (le_of_lt hM2j_pos)))
          · rw [hD1, hD0, sub_self, mul_zero, sub_zero, hLrem0, mul_zero, sub_zero, zero_div,
                min_eq_right (div_nonneg (mul_nonneg (le_of_lt hr₁) hb₀) (le_of_lt hr₁)), max_self]
        · rw [show b₃ + b₂ = b₂ + b₃ by ring]
          have hQ1_eq' : r₂ * (b₂ + b₃) / r₂ = b₂ + b₃ := by field_simp [hr₂_ne]
          have hL1_eq' : M₂_j1 * b₂ / M₂_j1 = b₂ := by field_simp [hM2j1_ne]
          have hMinIn : min (b₂ + b₃) b₂ = b₂ := min_eq_right (by linarith)
          have hD1 : min (b₁ + b₂ + b₃) (r₂ * (b₂ + b₃) / r₂) = b₂ + b₃ := by
            rw [hQ1_eq']; exact min_eq_right (by linarith)
          have hD0 : max (0 : ℝ) (r₂ * (b₂ + b₃) - r₂ * (b₁ + b₂ + b₃)) / r₁ = 0 := by
            rw [max_eq_left (by linarith [mul_nonneg (le_of_lt hr₂_pos) hb₁]), zero_div]
          have hLrem0 : max (0 : ℝ) (M₂_j1 * b₂ - M₂_j1 * (b₂ + b₃)) = 0 :=
            max_eq_left (by linarith [mul_nonneg (le_of_lt hM2j1_pos) hb₃])
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hQ1_eq', hL1_eq', hMinIn, min_eq_right (by linarith)]
          · have hNeg : (M₂_j1 * b₂ - M₂_j1 * (b₁ + b₂ + b₃)) / M₁_j1 ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg
                (by linarith [mul_nonneg (le_of_lt hM2j1_pos) (add_nonneg hb₁ hb₃)])
                (le_of_lt hM1j1_pos)
            exact max_eq_left (le_trans (min_le_right _ _) hNeg)
          · rw [hD1, hD0, mul_zero, zero_add, hLrem0, zero_div,
                min_eq_right (div_nonneg
                  (add_nonneg (mul_nonneg (le_of_lt hr₁) hb₀) (mul_nonneg (le_of_lt hr₂_pos) hb₁))
                  (le_of_lt hr₂_pos)),
                min_eq_right (by linarith)]
          · rw [hD1, hD0, mul_zero, zero_add, hLrem0,
                show b₁ + b₂ + b₃ - (b₂ + b₃) = b₁ by ring]
            have hNeg : (0 - M₂_j * b₁) / M₁_j ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith [mul_nonneg (le_of_lt hM2j_pos) hb₁]) (le_of_lt hM1j_pos)
            exact max_eq_left (le_trans (min_le_right _ _) hNeg)
        · have hQ1_ge : b₃ ≤ (r₁ * b₂ + r₂ * b₃) / r₂ := by
            rw [le_div_iff₀ hr₂_pos]; linarith [mul_nonneg (le_of_lt hr₁) hb₂]
          have hL1_ge : b₃ ≤ (M₁_j * b₁ + M₁_j1 * b₂ + M₂_j1 * b₃) / M₂_j1 := by
            rw [le_div_iff₀ hM2j1_pos]
            linarith [mul_nonneg (le_of_lt hM1j_pos) hb₁, mul_nonneg (le_of_lt hM1j1_pos) hb₂]
          have hD1 : min b₃ ((r₁ * b₂ + r₂ * b₃) / r₂) = b₃ := min_eq_left hQ1_ge
          have hD0 : max (0 : ℝ) (r₁ * b₂ + r₂ * b₃ - r₂ * b₃) / r₁ = b₂ := by
            rw [show r₁ * b₂ + r₂ * b₃ - r₂ * b₃ = r₁ * b₂ by ring,
                max_eq_right (mul_nonneg (le_of_lt hr₁) hb₂)]
            field_simp [hr₁_ne]
          have hLrem : max (0 : ℝ) (M₁_j * b₁) = M₁_j * b₁ :=
            max_eq_right (mul_nonneg (le_of_lt hM1j_pos) hb₁)
          refine ⟨?_, ?_, ?_, ?_⟩
          · exact le_antisymm (min_le_left _ _) (le_min le_rfl (le_min hQ1_ge hL1_ge))
          · have h1 : (r₁ * b₂ + r₂ * b₃ - r₂ * b₃) / r₁ = b₂ := by field_simp [hr₁_ne]; ring
            have h2 : b₂ ≤ (M₁_j * b₁ + M₁_j1 * b₂ + M₂_j1 * b₃ - M₂_j1 * b₃) / M₁_j1 := by
              rw [le_div_iff₀ hM1j1_pos]; linarith [mul_nonneg (le_of_lt hM1j_pos) hb₁]
            rw [h1, min_eq_left h2, max_eq_right hb₂]
          · rw [hD1, sub_self]
            exact min_eq_left (le_min
              (div_nonneg (mul_nonneg (le_of_lt hr₁) (add_nonneg hb₀ hb₁)) (le_of_lt hr₂_pos))
              (div_nonneg (le_max_left 0 _) (le_of_lt hM2j_pos)))
          · rw [hD1, hD0, sub_self, mul_zero, sub_zero,
                show M₁_j * b₁ + M₁_j1 * b₂ + M₂_j1 * b₃ - (M₁_j1 * b₂ + M₂_j1 * b₃) = M₁_j * b₁ by ring,
                hLrem, mul_zero, sub_zero,
                show r₁ * (b₀ + b₁) / r₁ = b₀ + b₁ by field_simp [hr₁_ne],
                show M₁_j * b₁ / M₁_j = b₁ by field_simp [hM1j_ne],
                min_eq_right (by linarith), max_eq_right hb₁]
        · have hQ1_eq' : r₂ * b₂ / r₂ = b₂ := by field_simp [hr₂_ne]
          have hL1_ge : b₂ ≤ (M₁_j * b₁ + M₂_j * b₃ + M₂_j1 * b₂) / M₂_j1 := by
            rw [le_div_iff₀ hM2j1_pos]
            linarith [mul_nonneg (le_of_lt hM1j_pos) hb₁, mul_nonneg (le_of_lt hM2j_pos) hb₃]
          have hD1 : min (b₂ + b₃) (r₂ * b₂ / r₂) = b₂ := by
            rw [hQ1_eq']; exact min_eq_right (by linarith)
          have hD0 : max (0 : ℝ) (r₂ * b₂ - r₂ * (b₂ + b₃)) / r₁ = 0 := by
            rw [max_eq_left (by linarith [mul_nonneg (le_of_lt hr₂_pos) hb₃]), zero_div]
          have hLrem : max (0 : ℝ) (M₁_j * b₁ + M₂_j * b₃) = M₁_j * b₁ + M₂_j * b₃ :=
            max_eq_right (add_nonneg (mul_nonneg (le_of_lt hM1j_pos) hb₁) (mul_nonneg (le_of_lt hM2j_pos) hb₃))
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hQ1_eq', min_eq_left hL1_ge, min_eq_right (by linarith)]
          · have hNeg : (r₂ * b₂ - r₂ * (b₂ + b₃)) / r₁ ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith [mul_nonneg (le_of_lt hr₂_pos) hb₃]) (le_of_lt hr₁)
            exact max_eq_left (le_trans (min_le_left _ _) hNeg)
          · rw [hD1, hD0, mul_zero, zero_add,
                show b₂ + b₃ - b₂ = b₃ by ring,
                show M₁_j * b₁ + M₂_j * b₃ + M₂_j1 * b₂ - M₂_j1 * b₂ = M₁_j * b₁ + M₂_j * b₃ by ring,
                hLrem]
            have hQj_ge : b₃ ≤ (r₁ * (b₀ + b₁) + r₂ * b₃) / r₂ := by
              rw [le_div_iff₀ hr₂_pos]; linarith [mul_nonneg (le_of_lt hr₁) (add_nonneg hb₀ hb₁)]
            have hLj_ge : b₃ ≤ (M₁_j * b₁ + M₂_j * b₃) / M₂_j := by
              rw [le_div_iff₀ hM2j_pos]; linarith [mul_nonneg (le_of_lt hM1j_pos) hb₁]
            exact le_antisymm (min_le_left _ _) (le_min le_rfl (le_min hQj_ge hLj_ge))
          · rw [hD1, hD0, mul_zero, zero_add,
                show b₂ + b₃ - b₂ = b₃ by ring,
                show M₁_j * b₁ + M₂_j * b₃ + M₂_j1 * b₂ - M₂_j1 * b₂ = M₁_j * b₁ + M₂_j * b₃ by ring,
                hLrem,
                show (r₁ * (b₀ + b₁) + r₂ * b₃ - r₂ * b₃) / r₁ = b₀ + b₁ by field_simp [hr₁_ne]; ring,
                show (M₁_j * b₁ + M₂_j * b₃ - M₂_j * b₃) / M₁_j = b₁ by field_simp [hM1j_ne]; ring,
                min_eq_right (by linarith), max_eq_right hb₁]
        · have hQ1_eq' : r₂ * b₃ / r₂ = b₃ := by field_simp [hr₂_ne]
          have hL1_ge : b₃ ≤ (M₂_j * b₂ + M₂_j1 * b₃) / M₂_j1 := by
            rw [le_div_iff₀ hM2j1_pos]; linarith [mul_nonneg (le_of_lt hM2j_pos) hb₂]
          have hD1 : min (b₁ + b₂ + b₃) (r₂ * b₃ / r₂) = b₃ := by
            rw [hQ1_eq']; exact min_eq_right (by linarith)
          have hD0 : max (0 : ℝ) (r₂ * b₃ - r₂ * (b₁ + b₂ + b₃)) / r₁ = 0 := by
            rw [max_eq_left (by linarith [mul_nonneg (le_of_lt hr₂_pos) (add_nonneg hb₁ hb₂)]), zero_div]
          have hLrem : max (0 : ℝ) (M₂_j * b₂) = M₂_j * b₂ :=
            max_eq_right (mul_nonneg (le_of_lt hM2j_pos) hb₂)
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hQ1_eq', min_eq_left hL1_ge, min_eq_right (by linarith)]
          · have hNeg : (r₂ * b₃ - r₂ * (b₁ + b₂ + b₃)) / r₁ ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg
                (by linarith [mul_nonneg (le_of_lt hr₂_pos) (add_nonneg hb₁ hb₂)]) (le_of_lt hr₁)
            exact max_eq_left (le_trans (min_le_left _ _) hNeg)
          · rw [hD1, hD0, mul_zero, zero_add,
                show b₁ + b₂ + b₃ - b₃ = b₁ + b₂ by ring,
                show M₂_j * b₂ + M₂_j1 * b₃ - M₂_j1 * b₃ = M₂_j * b₂ by ring,
                hLrem,
                show M₂_j * b₂ / M₂_j = b₂ by field_simp [hM2j_ne]]
            have hQj_ge : b₂ ≤ (r₁ * b₀ + r₂ * (b₁ + b₂)) / r₂ := by
              rw [le_div_iff₀ hr₂_pos]
              linarith [mul_nonneg (le_of_lt hr₁) hb₀, mul_nonneg (le_of_lt hr₂_pos) hb₁]
            rw [min_eq_right hQj_ge, min_eq_right (by linarith)]
          · rw [hD1, hD0, mul_zero, zero_add,
                show b₁ + b₂ + b₃ - b₃ = b₁ + b₂ by ring,
                show M₂_j * b₂ + M₂_j1 * b₃ - M₂_j1 * b₃ = M₂_j * b₂ by ring,
                hLrem]
            have hNeg : (M₂_j * b₂ - M₂_j * (b₁ + b₂)) / M₁_j ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith [mul_nonneg (le_of_lt hM2j_pos) hb₁]) (le_of_lt hM1j_pos)
            exact max_eq_left (le_trans (min_le_right _ _) hNeg)
      rintro ⟨⟨k₀, j₀⟩, lay⟩
      have hjNe : j ≠ nextCornerIdx j := Ne.symm (hNoChord j).1
      have hj2_not : j2 ≠ j ∧ j2 ≠ j1 := ⟨(hNoChord j).2.1, (hNoChord j).2.2.1⟩
      have hjm1_not : jm1 ≠ j ∧ jm1 ≠ j1 := ⟨(hNoChord j).2.2.2.1, (hNoChord j).2.2.2.2.1⟩
      rcases hFin4 k₀ with rfl | rfl | rfl | rfl
      · have hQrem_j : ms96_northMerQ w j - r₁ * ms96_northRay1B0 r₁ r₂ w j -
            r₂ * ms96_northRay1B1 r₁ r₂ w j = r₁ * W ((0, j), z0) + r₂ * W ((0, j), z1) := by
          rw [hMQ_j, hRay1_6cases.2.2.2, hRay1_6cases.2.2.1]; ring
        have hQrem_j1 : ms96_northMerQ w j1 - r₁ * ms96_northRay1B0 r₁ r₂ w j1 -
            r₂ * ms96_northRay1B1 r₁ r₂ w j1 = r₁ * W ((0, j1), z0) + r₂ * W ((0, j1), z1) := by
          rw [hMQ_j1, hRay1_6cases.2.1, hRay1_6cases.1]; ring
        have hQrem_j2 : ms96_northMerQ w j2 - r₁ * ms96_northRay1B0 r₁ r₂ w j2 -
            r₂ * ms96_northRay1B1 r₁ r₂ w j2 = 0 := by
          rw [hMQ_j2, hZ_j2.2, hZ_j2.1]; ring
        have hQrem_jm1 : ms96_northMerQ w jm1 - r₁ * ms96_northRay1B0 r₁ r₂ w jm1 -
            r₂ * ms96_northRay1B1 r₁ r₂ w jm1 = 0 := by
          rw [hMQ_jm1, hZ_jm1.2, hZ_jm1.1]; ring
        have hTauAfter : (plTorusDist w - r₁) / (r₂ - r₁) - ∑ q : Fin 4, ms96_northRay1B1 r₁ r₂ w q =
            W ((0, j), z1) + W ((0, j1), z1) := by
          rw [hTau_eq, hSumB1, hRay1_6cases.2.2.1, hRay1_6cases.1]
          dsimp only [τ, W, z1]
          rw [hLay1Sum]
          dsimp only [j1]
          have h10 : (1 : Fin 4) ≠ 0 := by decide
          have hz01 : (0 : Fin 2) ≠ 1 := by decide
          rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
            (dsimp [ms96_baryWeight, shellTetVerts, shellTriVerts];
             simp only [Prod.mk.injEq, show nextCornerIdx (0 : Fin 4) = 1 by decide,
               hjNe, Ne.symm hjNe, h10, Ne.symm h10, hz01, Ne.symm hz01,
               and_true, true_and, and_false, false_and, and_self, ↓reduceIte];
             ring)
        rcases hCoverFin4 j j₀ with hj0 | h_j1 | h_j2 | h_jm1
        · rw [hj0, hFinMk4.1]
          dsimp [ms96_northSliceWeight]
          change (if lay.val = 0 then
            ((ms96_northMerQ w j - r₁ * ms96_northRay1B0 r₁ r₂ w j - r₂ * ms96_northRay1B1 r₁ r₂ w j) -
              r₂ * min (max 0 (((plTorusDist w - r₁) / (r₂ - r₁) - ∑ q : Fin 4, ms96_northRay1B1 r₁ r₂ w q) -
                (ms96_northMerQ w j1 - r₁ * ms96_northRay1B0 r₁ r₂ w j1 -
                  r₂ * ms96_northRay1B1 r₁ r₂ w j1) / r₂))
                ((ms96_northMerQ w j - r₁ * ms96_northRay1B0 r₁ r₂ w j -
                  r₂ * ms96_northRay1B1 r₁ r₂ w j) / r₂)) / r₁
            else _) = W ((0, j), lay)
          rw [hQrem_j, hQrem_j1, hTauAfter]
          have ha1_eq :
              min (max (0 : ℝ) (W ((0, j), z1) + W ((0, j1), z1) -
                  (r₁ * W ((0, j1), z0) + r₂ * W ((0, j1), z1)) / r₂))
                ((r₁ * W ((0, j), z0) + r₂ * W ((0, j), z1)) / r₂) = W ((0, j), z1) := by
            clear hQrem_j hQrem_j1 hQrem_j2 hQrem_jm1 hTauAfter hRay1_6cases hB1_j1_simp hB0_j1_simp
              hSumB1 hZ_j2 hZ_jm1 hZeroMerRay1 hTau_eq hd_eq hMQ_j hMQ_j1 hMQ_j2 hMQ_jm1
              hw_abs hw1 hw2 hL1_eq hTau_nonneg hL1_nonneg hZ0_tau τ w T₀
            have h10 : (1 : Fin 4) ≠ 0 := by decide
            have hz01 : (0 : Fin 2) ≠ 1 := by decide
            rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
              (dsimp [W, ms96_baryWeight, shellTetVerts, shellTriVerts, j1, z0, z1];
               simp only [Prod.mk.injEq, show nextCornerIdx (0 : Fin 4) = 1 by decide,
                 hjNe, Ne.symm hjNe, h10, Ne.symm h10, hz01, Ne.symm hz01,
                 and_true, true_and, and_false, false_and, and_self, ↓reduceIte];
               simp only [zero_add, add_zero, mul_zero])
            · rw [zero_sub, max_eq_left (neg_nonpos.mpr
                    (div_nonneg (mul_nonneg (le_of_lt hr₁) hb₁) (le_of_lt hr₂_pos))),
                  min_eq_left (div_nonneg (mul_nonneg (le_of_lt hr₁) hb₀) (le_of_lt hr₂_pos))]
            · rw [show b₂ - (r₁ * b₁ + r₂ * b₂) / r₂ = -(r₁ * b₁ / r₂) by field_simp [hr₂_ne]; ring,
                  max_eq_left (neg_nonpos.mpr
                    (div_nonneg (mul_nonneg (le_of_lt hr₁) hb₁) (le_of_lt hr₂_pos))),
                  min_eq_left (div_nonneg (mul_nonneg (le_of_lt hr₁) hb₀) (le_of_lt hr₂_pos))]
            · rw [show b₁ + b₃ - r₂ * b₃ / r₂ = b₁ by field_simp [hr₂_ne]; ring,
                  max_eq_right hb₁,
                  min_eq_left ((le_div_iff₀ hr₂_pos).mpr
                    (by linarith [mul_nonneg (le_of_lt hr₁) hb₀]))]
            · rw [zero_div, sub_zero, max_self,
                  min_eq_left (div_nonneg (mul_nonneg (le_of_lt hr₁) hb₀) (le_of_lt hr₂_pos))]
            · rw [zero_div, sub_zero, max_self,
                  min_eq_left (div_nonneg (mul_nonneg (le_of_lt hr₁) hb₀) (le_of_lt hr₂_pos))]
            · rw [zero_div, sub_zero, max_eq_right hb₁,
                  min_eq_left ((le_div_iff₀ hr₂_pos).mpr
                    (by linarith [mul_nonneg (le_of_lt hr₁) hb₀]))]
          rw [ha1_eq]
          rcases hFin2 lay with rfl | rfl
          · simp only [eq_self, ↓reduceIte]; dsimp only [z0]; field_simp [hr₁_ne]; ring
          · rfl
        · change j₀ = j1 at h_j1; rw [h_j1, hFinMk4.1]
          dsimp [ms96_northSliceWeight]
          change (if lay.val = 0 then
            ((ms96_northMerQ w j1 - r₁ * ms96_northRay1B0 r₁ r₂ w j1 - r₂ * ms96_northRay1B1 r₁ r₂ w j1) -
              r₂ * min (max 0 (((plTorusDist w - r₁) / (r₂ - r₁) - ∑ q : Fin 4, ms96_northRay1B1 r₁ r₂ w q) -
                (ms96_northMerQ w j2 - r₁ * ms96_northRay1B0 r₁ r₂ w j2 -
                  r₂ * ms96_northRay1B1 r₁ r₂ w j2) / r₂))
                ((ms96_northMerQ w j1 - r₁ * ms96_northRay1B0 r₁ r₂ w j1 -
                  r₂ * ms96_northRay1B1 r₁ r₂ w j1) / r₂)) / r₁
            else _) = W ((0, j1), lay)
          rw [hQrem_j1, hQrem_j2, hTauAfter, zero_div, sub_zero]
          have ha1_eq :
              min (max (0 : ℝ) (W ((0, j), z1) + W ((0, j1), z1)))
                ((r₁ * W ((0, j1), z0) + r₂ * W ((0, j1), z1)) / r₂) = W ((0, j1), z1) := by
            clear hQrem_j hQrem_j1 hQrem_j2 hQrem_jm1 hTauAfter hRay1_6cases hB1_j1_simp hB0_j1_simp
              hSumB1 hZ_j2 hZ_jm1 hZeroMerRay1 hTau_eq hd_eq hMQ_j hMQ_j1 hMQ_j2 hMQ_jm1
              hw_abs hw1 hw2 hL1_eq hTau_nonneg hL1_nonneg hZ0_tau τ w T₀
            have h10 : (1 : Fin 4) ≠ 0 := by decide
            have hz01 : (0 : Fin 2) ≠ 1 := by decide
            rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
              (dsimp [W, ms96_baryWeight, shellTetVerts, shellTriVerts, j1, z0, z1];
               simp only [Prod.mk.injEq, show nextCornerIdx (0 : Fin 4) = 1 by decide,
                 hjNe, Ne.symm hjNe, h10, Ne.symm h10, hz01, Ne.symm hz01,
                 and_true, true_and, and_false, false_and, and_self, ↓reduceIte];
               simp only [zero_add, add_zero, mul_zero])
            · rw [max_self, min_eq_left
                  (div_nonneg (mul_nonneg (le_of_lt hr₁) hb₁) (le_of_lt hr₂_pos))]
            · rw [max_eq_right hb₂, min_eq_left
                  ((le_div_iff₀ hr₂_pos).mpr (by linarith [mul_nonneg (le_of_lt hr₁) hb₁]))]
            · rw [max_eq_right (by linarith),
                  show r₂ * b₃ / r₂ = b₃ by field_simp [hr₂_ne],
                  min_eq_right (by linarith)]
            · rw [max_self, zero_div, min_self]
            · rw [max_self, zero_div, min_self]
            · rw [max_eq_right hb₁, zero_div, min_eq_right hb₁]
          rw [ha1_eq]
          rcases hFin2 lay with rfl | rfl
          · simp only [eq_self, ↓reduceIte]; dsimp only [z0]; field_simp [hr₁_ne]; ring
          · rfl
        · change j₀ = j2 at h_j2; rw [h_j2, hFinMk4.1]
          dsimp [ms96_northSliceWeight]
          change (if lay.val = 0 then
            ((ms96_northMerQ w j2 - r₁ * ms96_northRay1B0 r₁ r₂ w j2 - r₂ * ms96_northRay1B1 r₁ r₂ w j2) -
              r₂ * min (max 0 _)
                ((ms96_northMerQ w j2 - r₁ * ms96_northRay1B0 r₁ r₂ w j2 -
                  r₂ * ms96_northRay1B1 r₁ r₂ w j2) / r₂)) / r₁
            else _) = W ((0, j2), lay)
          rw [hQrem_j2, zero_div, min_eq_right (le_max_left 0 _)]
          have hW0 : W ((0, j2), lay) = 0 := by
            rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
              (dsimp [W, ms96_baryWeight, shellTetVerts, shellTriVerts];
               simp [j1, hj2_not.1, hj2_not.2])
          dsimp only [W] at hW0 ⊢; rw [hW0]
          rcases hFin2 lay with rfl | rfl <;> simp
        · change j₀ = jm1 at h_jm1; rw [h_jm1, hFinMk4.1]
          dsimp [ms96_northSliceWeight]
          change (if lay.val = 0 then
            ((ms96_northMerQ w jm1 - r₁ * ms96_northRay1B0 r₁ r₂ w jm1 - r₂ * ms96_northRay1B1 r₁ r₂ w jm1) -
              r₂ * min (max 0 _)
                ((ms96_northMerQ w jm1 - r₁ * ms96_northRay1B0 r₁ r₂ w jm1 -
                  r₂ * ms96_northRay1B1 r₁ r₂ w jm1) / r₂)) / r₁
            else _) = W ((0, jm1), lay)
          rw [hQrem_jm1, zero_div, min_eq_right (le_max_left 0 _)]
          have hW0 : W ((0, jm1), lay) = 0 := by
            rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
              (dsimp [W, ms96_baryWeight, shellTetVerts, shellTriVerts];
               simp [j1, hjm1_not.1, hjm1_not.2])
          dsimp only [W] at hW0 ⊢; rw [hW0]
          rcases hFin2 lay with rfl | rfl <;> simp
      · rw [hFinMk4.2.1]
        rcases hCoverFin4 j j₀ with hj0 | h_j1 | h_j2 | h_jm1
        · rw [hj0]
          rcases hFin2 lay with rfl | rfl
          · exact hRay1_6cases.2.2.2
          · exact hRay1_6cases.2.2.1
        · change j₀ = j1 at h_j1; rw [h_j1]
          rcases hFin2 lay with rfl | rfl
          · exact hRay1_6cases.2.1
          · exact hRay1_6cases.1
        · change j₀ = j2 at h_j2; rw [h_j2]
          have hW0 : W ((1, j2), lay) = 0 := by
            rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
              (dsimp [W, ms96_baryWeight, shellTetVerts, shellTriVerts];
               simp [j1, hj2_not.1, hj2_not.2])
          dsimp only [W] at hW0 ⊢; rw [hW0]
          rcases hFin2 lay with rfl | rfl
          · exact hZ_j2.2
          · exact hZ_j2.1
        · change j₀ = jm1 at h_jm1; rw [h_jm1]
          have hW0 : W ((1, jm1), lay) = 0 := by
            rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
              (dsimp [W, ms96_baryWeight, shellTetVerts, shellTriVerts];
               simp [j1, hjm1_not.1, hjm1_not.2])
          dsimp only [W] at hW0 ⊢; rw [hW0]
          rcases hFin2 lay with rfl | rfl
          · exact hZ_jm1.2
          · exact hZ_jm1.1
      · dsimp [ms96_northSliceWeight, W, ms96_baryWeight]
        rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
          simp [shellTetVerts, shellTriVerts, nextCornerIdx]
      · dsimp [ms96_northSliceWeight, W, ms96_baryWeight]
        rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
          simp [shellTetVerts, shellTriVerts, nextCornerIdx]
    have hToNorth : ∀ u : R3, ∃ k : Fin 4,
        |(((ms96_rotZ90Inv)^[k.val]) u) 0| ≤ (((ms96_rotZ90Inv)^[k.val]) u) 1 := by
      intro u
      by_cases h01 : |u 0| ≤ |u 1|
      · rcases le_total 0 (u 1) with hu1 | hu1
        · refine ⟨0, ?_⟩
          simp only [hVal4.1, Function.iterate_zero, id_eq]
          rwa [abs_of_nonneg hu1] at h01
        · refine ⟨2, ?_⟩
          simp [hVal4.2.2.1, Function.iterate_succ_apply', ms96_rotZ90Inv, BraidClosure.mkR3]
          rwa [abs_of_nonpos hu1] at h01
      · have h10 : |u 1| ≤ |u 0| := le_of_not_ge h01
        rcases le_total 0 (u 0) with hu0 | hu0
        · refine ⟨3, ?_⟩
          simp [hVal4.2.2.2, Function.iterate_succ_apply', ms96_rotZ90Inv, BraidClosure.mkR3]
          rwa [abs_of_nonneg hu0] at h10
        · refine ⟨1, ?_⟩
          simp [hVal4.2.1, Function.iterate_succ_apply', ms96_rotZ90Inv, BraidClosure.mkR3]
          rwa [abs_of_nonpos hu0] at h10
    have hS3_2 : ∀ (r₁ r₂ : ℝ), 0 < r₁ → r₁ < r₂ → r₂ < 1 →
        (∀ u ∈ plTorusShell r₁ r₂,
          ∃ idx ∈ allShellIndices, ∃ b₀ b₁ b₂ b₃ : ℝ,
            0 ≤ b₀ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ 0 ≤ b₃ ∧ b₀ + b₁ + b₂ + b₃ = 1 ∧
            u = (let T := shellTet r₁ r₂ idx
                 b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2)) ∧
        (∀ (idx₁ idx₂ : ShellIdx) (b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : ℝ),
          0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
          0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
          (let T₁ := shellTet r₁ r₂ idx₁
           b₀ • T₁.1 + b₁ • T₁.2.1 + b₂ • T₁.2.2.1 + b₃ • T₁.2.2.2) =
          (let T₂ := shellTet r₁ r₂ idx₂
           c₀ • T₂.1 + c₁ • T₂.2.1 + c₂ • T₂.2.2.1 + c₃ • T₂.2.2.2) →
          ∀ vl : ShellVertLay,
            ms96_baryWeight idx₁ b₀ b₁ b₂ b₃ vl = ms96_baryWeight idx₂ c₀ c₁ c₂ c₃ vl) ∧
        (∀ (idx₁ idx₂ : ShellIdx) (b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : ℝ),
          idx₁ ≠ idx₂ →
          0 < b₀ → 0 < b₁ → 0 < b₂ → 0 < b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
          0 < c₀ → 0 < c₁ → 0 < c₂ → 0 < c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
          (let T₁ := shellTet r₁ r₂ idx₁
           b₀ • T₁.1 + b₁ • T₁.2.1 + b₂ • T₁.2.2.1 + b₃ • T₁.2.2.2) =
          (let T₂ := shellTet r₁ r₂ idx₂
           c₀ • T₂.1 + c₁ • T₂.2.1 + c₂ • T₂.2.2.1 + c₃ • T₂.2.2.2) →
          False) := by
      intro r₁ r₂ hr₁ hr₁₂ hr₂
      have hr₂_pos : 0 < r₂ := lt_trans hr₁ hr₁₂
      have hr₁_ne : r₁ ≠ 0 := ne_of_gt hr₁
      have hr₂_ne : r₂ ≠ 0 := ne_of_gt hr₂_pos
      have hdr_pos : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
      have hdr_ne : r₂ - r₁ ≠ 0 := ne_of_gt hdr_pos
      have hCover : ∀ u ∈ plTorusShell r₁ r₂,
          ∃ idx ∈ allShellIndices, ∃ b₀ b₁ b₂ b₃ : ℝ,
            0 ≤ b₀ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ 0 ≤ b₃ ∧ b₀ + b₁ + b₂ + b₃ = 1 ∧
            u = (let T := shellTet r₁ r₂ idx
                 b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2) := by
        intro u ⟨hu_lo, hu_hi⟩
        obtain ⟨k, hkNorth⟩ := hToNorth u
        let w : R3 := ((ms96_rotZ90Inv)^[k.val]) u
        have hu_eq : u = ((rotZ90)^[k.val]) w := (hRotNInv k.val u).1.symm
        have hw_abs : |w 0| ≤ w 1 := hkNorth
        have hw_nonneg : 0 ≤ w 1 := le_trans (abs_nonneg _) hw_abs
        have hw_max : max (|w 0|) (|w 1|) = w 1 := by
          rw [abs_of_nonneg hw_nonneg]; exact max_eq_right hw_abs
        let rw := plTorusDist w
        have hrw_eq : rw = plTorusDist u := by
          dsimp [rw]; rw [hu_eq, hRotNDist]
        have hrw_lo : r₁ ≤ rw := by linarith
        have hrw_hi : rw ≤ r₂ := by linarith
        let w₁ := w 1 - 2
        let w₂ := w 2
        have hmax_rw : max (|w₁|) (|w₂|) = rw := by
          dsimp [rw, plTorusDist]; rwa [hw_max]
        obtain ⟨a1, b1⟩ := abs_le.mp (show |w₁| ≤ rw by rw [← hmax_rw]; exact le_max_left _ _)
        obtain ⟨a2, b2⟩ := abs_le.mp (show |w₂| ≤ rw by rw [← hmax_rw]; exact le_max_right _ _)
        have hMerSec : ∃ (j : Fin 4) (Q_j Q_j1 : ℝ),
            0 ≤ Q_j ∧ 0 ≤ Q_j1 ∧ Q_j + Q_j1 = rw ∧
            w₁ = (stdCorner2 j).1 * Q_j + (stdCorner2 (nextCornerIdx j)).1 * Q_j1 ∧
            w₂ = (stdCorner2 j).2 * Q_j + (stdCorner2 (nextCornerIdx j)).2 * Q_j1 := by
          rcases max_choice (|w₁|) (|w₂|) with hm1 | hm2
          · rw [hm1] at hmax_rw
            rcases le_total 0 w₁ with hp | hn
            · have hw1_e : w₁ = rw := by rwa [abs_of_nonneg hp] at hmax_rw
              refine ⟨0, (rw - w₂) / 2, (rw + w₂) / 2, by linarith, by linarith, by ring,
                by simp only [hNC4.1, hSC2.1, hSC2.2.1]; linarith,
                by simp only [hNC4.1, hSC2.1, hSC2.2.1]; ring⟩
            · have hw1_e : w₁ = -rw := by rw [abs_of_nonpos hn] at hmax_rw; linarith
              refine ⟨2, (rw + w₂) / 2, (rw - w₂) / 2, by linarith, by linarith, by ring,
                by simp only [hNC4.2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith,
                by simp only [hNC4.2.2.1, hSC2.2.2.1, hSC2.2.2.2]; ring⟩
          · rw [hm2] at hmax_rw
            rcases le_total 0 w₂ with hp | hn
            · have hw2_e : w₂ = rw := by rwa [abs_of_nonneg hp] at hmax_rw
              refine ⟨1, (rw + w₁) / 2, (rw - w₁) / 2, by linarith, by linarith, by ring,
                by simp only [hNC4.2.1, hSC2.2.1, hSC2.2.2.1]; ring,
                by simp only [hNC4.2.1, hSC2.2.1, hSC2.2.2.1]; linarith⟩
            · have hw2_e : w₂ = -rw := by rw [abs_of_nonpos hn] at hmax_rw; linarith
              refine ⟨3, (rw - w₁) / 2, (rw + w₁) / 2, by linarith, by linarith, by ring,
                by simp only [hNC4.2.2.2, hSC2.2.2.2, hSC2.1]; ring,
                by simp only [hNC4.2.2.2, hSC2.2.2.2, hSC2.1]; linarith⟩
        obtain ⟨j, Q_j, Q_j1, hQj, hQj1, hQsum, hw1_eq, hw2_eq⟩ := hMerSec
        let j1 := nextCornerIdx j
        let M₁_j := 2 + r₁ * (stdCorner2 j).1
        let M₂_j := 2 + r₂ * (stdCorner2 j).1
        let M₁_j1 := 2 + r₁ * (stdCorner2 j1).1
        let M₂_j1 := 2 + r₂ * (stdCorner2 j1).1
        have hM1j_pos : 0 < M₁_j := by
          dsimp only [M₁_j]
          rcases hFin4 j with rfl | rfl | rfl | rfl <;>
            (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                        hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
        have hM2j_pos : 0 < M₂_j := by
          dsimp only [M₂_j]
          rcases hFin4 j with rfl | rfl | rfl | rfl <;>
            (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                        hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
        have hM1j1_pos : 0 < M₁_j1 := by
          dsimp only [M₁_j1, j1]
          rcases hFin4 j with rfl | rfl | rfl | rfl <;>
            (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                        hNC4.1, hNC4.2.1, hNC4.2.2.1, hNC4.2.2.2,
                        hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
        have hM2j1_pos : 0 < M₂_j1 := by
          dsimp only [M₂_j1, j1]
          rcases hFin4 j with rfl | rfl | rfl | rfl <;>
            (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                        hNC4.1, hNC4.2.1, hNC4.2.2.1, hNC4.2.2.2,
                        hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
        have hM1j_ne : M₁_j ≠ 0 := ne_of_gt hM1j_pos
        have hM2j_ne : M₂_j ≠ 0 := ne_of_gt hM2j_pos
        have hM1j1_ne : M₁_j1 ≠ 0 := ne_of_gt hM1j1_pos
        have hM2j1_ne : M₂_j1 ≠ 0 := ne_of_gt hM2j1_pos
        let τ : ℝ := (rw - r₁) / (r₂ - r₁)
        have hτ0 : 0 ≤ τ := div_nonneg (by linarith) (le_of_lt hdr_pos)
        have hτ1 : τ ≤ 1 := (div_le_one hdr_pos).mpr (by linarith)
        have hrw_tau : Q_j + Q_j1 = r₁ * (1 - τ) + r₂ * τ := by
          rw [hQsum]; dsimp [τ]; field_simp [hdr_ne]; ring
        let L₁ : ℝ := (w 1 - w 0) / 2
        obtain ⟨hw0_lo, hw0_hi⟩ := abs_le.mp hw_abs
        have hL1_lo : 0 ≤ L₁ := by dsimp [L₁]; linarith
        have hL1_hi : L₁ ≤ w 1 := by dsimp [L₁]; linarith
        have hw1_full : w 1 = 2 + (stdCorner2 j).1 * Q_j + (stdCorner2 j1).1 * Q_j1 := by
          have : w 1 - 2 = w₁ := rfl; linarith [hw1_eq]
        have hw0_L1 : w 0 = w 1 - 2 * L₁ := by dsimp [L₁]; ring
        let diag1 := min τ (Q_j1 / r₂)
        let diag0 := max (0 : ℝ) (Q_j1 - r₂ * τ) / r₁
        let L_diag := M₁_j1 * diag0 + M₂_j1 * diag1
        have hLift : ∀ (h : Fin 2) (m : Fin 3) (b₀ b₁ b₂ b₃ : ℝ),
            0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
            w = (let T₀ := shellTet r₁ r₂ (0, j, h, m)
                 b₀ • T₀.1 + b₁ • T₀.2.1 + b₂ • T₀.2.2.1 + b₃ • T₀.2.2.2) →
            ∃ idx ∈ allShellIndices, ∃ c₀ c₁ c₂ c₃ : ℝ,
              0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ c₀ + c₁ + c₂ + c₃ = 1 ∧
              u = (let T := shellTet r₁ r₂ idx
                   c₀ • T.1 + c₁ • T.2.1 + c₂ • T.2.2.1 + c₃ • T.2.2.2) := by
          intro h m b₀ b₁ b₂ b₃ hb0 hb1 hb2 hb3 hbs hwEq
          refine ⟨(k, j, h, m), hMemAll _, b₀, b₁, b₂, b₃, hb0, hb1, hb2, hb3, hbs, ?_⟩
          rw [hRotTetComb r₁ r₂ k j h m b₀ b₁ b₂ b₃, ← hwEq, ← hu_eq]
        by_cases hH : L₁ ≤ L_diag
        · by_cases hm0 : M₂_j1 * τ ≤ L₁
          · have hr2tau_le : r₂ * τ ≤ Q_j1 := by
              by_contra hlt
              have hlt' : Q_j1 < r₂ * τ := not_le.mp hlt
              have hdiv_lt : Q_j1 / r₂ < τ := (div_lt_iff₀ hr₂_pos).mpr (by linarith : Q_j1 < τ * r₂)
              have hD1 : diag1 = Q_j1 / r₂ := min_eq_right (le_of_lt hdiv_lt)
              have hD0 : diag0 = 0 := by
                dsimp [diag0]; rw [max_eq_left (by linarith), zero_div]
              have hLd : L_diag < M₂_j1 * τ := by
                dsimp [L_diag]; rw [hD0, hD1, mul_zero, zero_add]
                exact mul_lt_mul_of_pos_left hdiv_lt hM2j1_pos
              linarith
            have hD1 : diag1 = τ := min_eq_left ((le_div_iff₀ hr₂_pos).mpr (by linarith : τ * r₂ ≤ Q_j1))
            have hD0 : diag0 = (Q_j1 - r₂ * τ) / r₁ := by
              dsimp [diag0]; rw [max_eq_right (by linarith)]
            let b₂ := τ
            let b₃ := (L₁ - M₂_j1 * τ) / M₁_j1
            let b₁ := (Q_j1 - r₂ * τ) / r₁ - b₃
            let b₀ := Q_j / r₁
            have hb₃_ge : 0 ≤ b₃ := div_nonneg (by linarith) (le_of_lt hM1j1_pos)
            have hb₁_ge : 0 ≤ b₁ := by
              dsimp only [b₁, b₃]
              have hLd_eq : L_diag = M₁_j1 * ((Q_j1 - r₂ * τ) / r₁) + M₂_j1 * τ := by
                dsimp [L_diag]; rw [hD0, hD1]
              have hdiv : (L₁ - M₂_j1 * τ) / M₁_j1 ≤ (Q_j1 - r₂ * τ) / r₁ :=
                (div_le_iff₀ hM1j1_pos).mpr (by linarith [hH, hLd_eq])
              linarith
            have hb0_mul : r₁ * b₀ = Q_j := mul_div_cancel₀ _ hr₁_ne
            have hb13_mul : r₁ * (b₁ + b₃) = Q_j1 - r₂ * τ := by
              dsimp only [b₁]; rw [sub_add_cancel]; exact mul_div_cancel₀ _ hr₁_ne
            have hbs : b₀ + b₁ + b₂ + b₃ = 1 := by
              have hmul : r₁ * (b₀ + b₁ + b₂ + b₃) = r₁ * 1 := by
                calc r₁ * (b₀ + b₁ + b₂ + b₃)
                    = r₁ * b₀ + r₁ * (b₁ + b₃) + r₁ * τ := by dsimp only [b₂]; ring
                  _ = r₁ * 1 := by linarith [hrw_tau, hb0_mul, hb13_mul]
              exact mul_left_cancel₀ hr₁_ne hmul
            apply hLift 0 0 b₀ b₁ b₂ b₃ (div_nonneg hQj (le_of_lt hr₁)) hb₁_ge hτ0 hb₃_ge hbs
            ext i
            have hb3_mul : M₁_j1 * b₃ = L₁ - M₂_j1 * τ := mul_div_cancel₀ _ hM1j1_ne
            rcases hFin3 i with rfl | rfl | rfl
            · change w 0 = b₀ * M₁_j + b₁ * M₁_j1 + b₂ * (-M₂_j1) + b₃ * (-M₁_j1)
              rw [hw0_L1, hw1_full]
              dsimp [M₁_j, M₁_j1, M₂_j1, b₂] at hb3_mul ⊢
              linear_combination (stdCorner2 j).1 * hb0_mul.symm +
                (stdCorner2 j1).1 * hb13_mul.symm + 2 * hbs.symm + 2 * hb3_mul
            · change w 1 = b₀ * M₁_j + b₁ * M₁_j1 + b₂ * M₂_j1 + b₃ * M₁_j1
              rw [hw1_full]; dsimp [M₁_j, M₁_j1, M₂_j1, b₂]
              linear_combination (stdCorner2 j).1 * hb0_mul.symm +
                (stdCorner2 j1).1 * hb13_mul.symm + 2 * hbs.symm
            · change w₂ = b₀ * (r₁ * (stdCorner2 j).2) + b₁ * (r₁ * (stdCorner2 j1).2) +
                b₂ * (r₂ * (stdCorner2 j1).2) + b₃ * (r₁ * (stdCorner2 j1).2)
              rw [hw2_eq]; dsimp [b₂, j1]
              linear_combination (stdCorner2 j).2 * hb0_mul.symm +
                (stdCorner2 j1).2 * hb13_mul.symm
          · by_cases hm1 : r₂ * τ ≤ Q_j1
            · let b₃ := L₁ / M₂_j1
              let b₂ := τ - b₃
              let b₁ := (Q_j1 - r₂ * τ) / r₁
              let b₀ := Q_j / r₁
              have hb₃_ge : 0 ≤ b₃ := div_nonneg hL1_lo (le_of_lt hM2j1_pos)
              have hb₂_ge : 0 ≤ b₂ := by
                dsimp [b₂, b₃]; rw [sub_nonneg, div_le_iff₀ hM2j1_pos]; linarith
              have hb₁_ge : 0 ≤ b₁ := div_nonneg (by linarith) (le_of_lt hr₁)
              have hb0_mul : r₁ * b₀ = Q_j := mul_div_cancel₀ _ hr₁_ne
              have hb1_mul : r₁ * b₁ = Q_j1 - r₂ * τ := mul_div_cancel₀ _ hr₁_ne
              have hbs : b₀ + b₁ + b₂ + b₃ = 1 := by
                have hmul : r₁ * (b₀ + b₁ + b₂ + b₃) = r₁ * 1 := by
                  calc r₁ * (b₀ + b₁ + b₂ + b₃)
                      = r₁ * b₀ + r₁ * b₁ + r₁ * τ := by dsimp only [b₂]; ring
                    _ = r₁ * 1 := by linarith [hrw_tau, hb0_mul, hb1_mul]
                exact mul_left_cancel₀ hr₁_ne hmul
              apply hLift 0 1 b₀ b₁ b₂ b₃ (div_nonneg hQj (le_of_lt hr₁)) hb₁_ge hb₂_ge hb₃_ge hbs
              ext i
              have hb3_mul : M₂_j1 * b₃ = L₁ := mul_div_cancel₀ _ hM2j1_ne
              have hb23 : b₂ + b₃ = τ := by dsimp [b₂]; ring
              rcases hFin3 i with rfl | rfl | rfl
              · change w 0 = b₀ * M₁_j + b₁ * M₁_j1 + b₂ * M₂_j1 + b₃ * (-M₂_j1)
                rw [hw0_L1, hw1_full]; dsimp [M₁_j, M₁_j1, M₂_j1] at hb3_mul ⊢
                linear_combination (stdCorner2 j).1 * hb0_mul.symm +
                  (stdCorner2 j1).1 * hb1_mul.symm + 2 * hbs.symm +
                  (2 + r₂ * (stdCorner2 j1).1) * hb23.symm + 2 * hb3_mul
              · change w 1 = b₀ * M₁_j + b₁ * M₁_j1 + b₂ * M₂_j1 + b₃ * M₂_j1
                rw [hw1_full]; dsimp [M₁_j, M₁_j1, M₂_j1]
                linear_combination (stdCorner2 j).1 * hb0_mul.symm +
                  (stdCorner2 j1).1 * hb1_mul.symm + 2 * hbs.symm +
                  (2 + r₂ * (stdCorner2 j1).1) * hb23.symm
              · change w₂ = b₀ * (r₁ * (stdCorner2 j).2) + b₁ * (r₁ * (stdCorner2 j1).2) +
                  b₂ * (r₂ * (stdCorner2 j1).2) + b₃ * (r₂ * (stdCorner2 j1).2)
                rw [hw2_eq]; dsimp [j1]
                linear_combination (stdCorner2 j).2 * hb0_mul.symm +
                  (stdCorner2 j1).2 * hb1_mul.symm +
                  r₂ * (stdCorner2 j1).2 * hb23.symm
            · have hlt : Q_j1 < r₂ * τ := not_le.mp hm1
              have hdiv_lt : Q_j1 / r₂ < τ := (div_lt_iff₀ hr₂_pos).mpr (by linarith : Q_j1 < τ * r₂)
              have hD1 : diag1 = Q_j1 / r₂ := min_eq_right (le_of_lt hdiv_lt)
              have hD0 : diag0 = 0 := by
                dsimp [diag0]; rw [max_eq_left (by linarith), zero_div]
              have hLd_eq : L_diag = M₂_j1 * (Q_j1 / r₂) := by
                dsimp [L_diag]; rw [hD0, hD1]; ring
              let b₂ := L₁ / M₂_j1
              let b₃ := Q_j1 / r₂ - b₂
              let b₁ := τ - Q_j1 / r₂
              let b₀ := 1 - τ
              have hb₂_ge : 0 ≤ b₂ := div_nonneg hL1_lo (le_of_lt hM2j1_pos)
              have hb₃_ge : 0 ≤ b₃ := by
                dsimp only [b₃, b₂]
                have hdiv : L₁ / M₂_j1 ≤ Q_j1 / r₂ :=
                  (div_le_iff₀ hM2j1_pos).mpr (by linarith [hH, hLd_eq])
                linarith
              have hb₁_ge : 0 ≤ b₁ := by
                dsimp only [b₁]; linarith [hdiv_lt]
              have hb₀_ge : 0 ≤ b₀ := by dsimp [b₀]; linarith
              have hbs : b₀ + b₁ + b₂ + b₃ = 1 := by dsimp [b₀, b₁, b₂, b₃]; ring
              apply hLift 0 2 b₀ b₁ b₂ b₃ hb₀_ge hb₁_ge hb₂_ge hb₃_ge hbs
              ext i
              have hb2_mul : M₂_j1 * b₂ = L₁ := mul_div_cancel₀ _ hM2j1_ne
              have hQ1_mul : r₂ * (b₂ + b₃) = Q_j1 := by
                dsimp [b₃]; rw [add_sub_cancel]; exact mul_div_cancel₀ _ hr₂_ne
              have hQj_mul : r₁ * b₀ + r₂ * b₁ = Q_j := by
                dsimp [b₀, b₁]
                have hq1 : r₂ * (Q_j1 / r₂) = Q_j1 := mul_div_cancel₀ _ hr₂_ne
                linarith [hrw_tau, hq1]
              rcases hFin3 i with rfl | rfl | rfl
              · change w 0 = b₀ * M₁_j + b₁ * M₂_j + b₂ * (-M₂_j1) + b₃ * M₂_j1
                rw [hw0_L1, hw1_full]; dsimp [M₁_j, M₂_j, M₂_j1] at hb2_mul ⊢
                linear_combination (stdCorner2 j).1 * hQj_mul.symm +
                  (stdCorner2 j1).1 * hQ1_mul.symm + 2 * hbs.symm + 2 * hb2_mul
              · change w 1 = b₀ * M₁_j + b₁ * M₂_j + b₂ * M₂_j1 + b₃ * M₂_j1
                rw [hw1_full]; dsimp [M₁_j, M₂_j, M₂_j1]
                linear_combination (stdCorner2 j).1 * hQj_mul.symm +
                  (stdCorner2 j1).1 * hQ1_mul.symm + 2 * hbs.symm
              · change w₂ = b₀ * (r₁ * (stdCorner2 j).2) + b₁ * (r₂ * (stdCorner2 j).2) +
                  b₂ * (r₂ * (stdCorner2 j1).2) + b₃ * (r₂ * (stdCorner2 j1).2)
                rw [hw2_eq]; dsimp [j1]
                linear_combination (stdCorner2 j).2 * hQj_mul.symm +
                  (stdCorner2 j1).2 * hQ1_mul.symm
        · have hGt : L_diag < L₁ := not_le.mp hH
          by_cases hm0 : r₂ * τ ≤ Q_j1
          · have hD1 : diag1 = τ := min_eq_left ((le_div_iff₀ hr₂_pos).mpr (by linarith : τ * r₂ ≤ Q_j1))
            have hD0 : diag0 = (Q_j1 - r₂ * τ) / r₁ := by
              dsimp [diag0]; rw [max_eq_right (by linarith)]
            have hLd_eq : L_diag = M₁_j1 * ((Q_j1 - r₂ * τ) / r₁) + M₂_j1 * τ := by
              dsimp [L_diag]; rw [hD0, hD1]
            let b₃ := τ
            let b₂ := (Q_j1 - r₂ * τ) / r₁
            let b₁ := (L₁ - L_diag) / M₁_j
            let b₀ := 1 - τ - b₂ - b₁
            have hb₂_ge : 0 ≤ b₂ := div_nonneg (by linarith) (le_of_lt hr₁)
            have hb₁_ge : 0 ≤ b₁ := div_nonneg (by linarith) (le_of_lt hM1j_pos)
            have hb2_mul : r₁ * b₂ = Q_j1 - r₂ * τ := mul_div_cancel₀ _ hr₁_ne
            have hb1_mul : M₁_j * b₁ = L₁ - L_diag := mul_div_cancel₀ _ hM1j_ne
            have hQ1_b : Q_j1 = r₁ * b₂ + r₂ * τ := by linarith [hb2_mul]
            have hQj_eq : Q_j = r₁ * (1 - τ - b₂) := by linarith [hrw_tau, hb2_mul]
            have hLd_b : L_diag = M₁_j1 * b₂ + M₂_j1 * b₃ := hLd_eq
            have hw1_decomp : w 1 = M₁_j * (1 - τ - b₂) + L_diag := by
              rw [hw1_full, hQj_eq, hQ1_b, hLd_b]
              dsimp only [M₁_j, M₁_j1, M₂_j1, b₃]
              ring
            have hb₀_ge : 0 ≤ b₀ := by
              have hM_b0 : M₁_j * b₀ = w 1 - L₁ := by
                dsimp only [b₀]; linarith [hw1_decomp, hb1_mul]
              exact nonneg_of_mul_nonneg_right (by linarith) hM1j_pos
            have hbs : b₀ + b₁ + b₂ + b₃ = 1 := by dsimp only [b₀, b₃]; ring
            apply hLift 1 0 b₀ b₁ b₂ b₃ hb₀_ge hb₁_ge hb₂_ge hτ0 hbs
            ext i
            have hb1_L : L₁ = M₁_j * b₁ + L_diag := by linarith [hb1_mul]
            rcases hFin3 i with rfl | rfl | rfl
            · change w 0 = b₀ * M₁_j + b₁ * (-M₁_j) + b₂ * (-M₁_j1) + b₃ * (-M₂_j1)
              rw [hw0_L1, hw1_decomp, hb1_L, hLd_b]; dsimp only [b₀]; ring
            · change w 1 = b₀ * M₁_j + b₁ * M₁_j + b₂ * M₁_j1 + b₃ * M₂_j1
              rw [hw1_decomp, hLd_b]; dsimp only [b₀]; ring
            · change w₂ = b₀ * (r₁ * (stdCorner2 j).2) + b₁ * (r₁ * (stdCorner2 j).2) +
                b₂ * (r₁ * (stdCorner2 j1).2) + b₃ * (r₂ * (stdCorner2 j1).2)
              rw [hw2_eq, hQj_eq, hQ1_b]; dsimp only [b₀, b₃, j1]; ring
          · have hlt : Q_j1 < r₂ * τ := not_le.mp hm0
            have hdiv_lt : Q_j1 / r₂ < τ := (div_lt_iff₀ hr₂_pos).mpr (by linarith : Q_j1 < τ * r₂)
            have hD1 : diag1 = Q_j1 / r₂ := min_eq_right (le_of_lt hdiv_lt)
            have hD0 : diag0 = 0 := by
              dsimp [diag0]; rw [max_eq_left (by linarith), zero_div]
            have hLd_eq : L_diag = M₂_j1 * (Q_j1 / r₂) := by
              dsimp [L_diag]; rw [hD0, hD1]; ring
            let tau_rem := τ - Q_j1 / r₂
            let L_rem := L₁ - L_diag
            have htau_rem_ge : 0 ≤ tau_rem := by dsimp [tau_rem]; linarith
            have hL_rem_ge : 0 ≤ L_rem := by dsimp [L_rem]; linarith
            have hQ1_mul : r₂ * (Q_j1 / r₂) = Q_j1 := mul_div_cancel₀ _ hr₂_ne
            have hQj_decomp : Q_j = r₁ * (1 - τ) + r₂ * tau_rem := by
              dsimp [tau_rem]; linarith [hrw_tau, hQ1_mul]
            by_cases hm1 : M₂_j * tau_rem ≤ L_rem
            · let b₂ := Q_j1 / r₂
              let b₃ := tau_rem
              let b₁ := (L_rem - M₂_j * tau_rem) / M₁_j
              let b₀ := 1 - τ - b₁
              have hb₂_ge : 0 ≤ b₂ := div_nonneg hQj1 (le_of_lt hr₂_pos)
              have hb₁_ge : 0 ≤ b₁ := div_nonneg (by linarith) (le_of_lt hM1j_pos)
              have hb1_mul : M₁_j * b₁ = L_rem - M₂_j * tau_rem := mul_div_cancel₀ _ hM1j_ne
              have hQ1_b : Q_j1 = r₂ * b₂ := hQ1_mul.symm
              have htau_b : τ = b₂ + b₃ := by dsimp only [b₂, b₃, tau_rem]; ring
              have hQj_b : Q_j = r₁ * (1 - b₂ - b₃) + r₂ * b₃ := by
                rw [hQj_decomp, htau_b]; dsimp only [b₃]; ring
              have hLd_b : L_diag = M₂_j1 * b₂ := hLd_eq
              have hw1_decomp : w 1 = M₁_j * (1 - τ) + M₂_j * tau_rem + L_diag := by
                rw [hw1_full, hQj_b, hQ1_b, hLd_b, htau_b]
                dsimp only [M₁_j, M₂_j, M₂_j1, b₃]
                ring
              have hb₀_ge : 0 ≤ b₀ := by
                have hM_b0 : M₁_j * b₀ = w 1 - L₁ := by
                  dsimp only [b₀, L_rem] at hb1_mul ⊢; linarith [hw1_decomp, hb1_mul]
                exact nonneg_of_mul_nonneg_right (by linarith) hM1j_pos
              have hbs : b₀ + b₁ + b₂ + b₃ = 1 := by dsimp only [b₀, b₂, b₃, tau_rem]; ring
              apply hLift 1 1 b₀ b₁ b₂ b₃ hb₀_ge hb₁_ge hb₂_ge htau_rem_ge hbs
              ext i
              have hb1_L : L₁ = M₁_j * b₁ + M₂_j * b₃ + L_diag := by
                dsimp only [L_rem, b₃] at hb1_mul ⊢; linarith [hb1_mul]
              rcases hFin3 i with rfl | rfl | rfl
              · change w 0 = b₀ * M₁_j + b₁ * (-M₁_j) + b₂ * (-M₂_j1) + b₃ * (-M₂_j)
                rw [hw0_L1, hw1_decomp, hb1_L, hLd_b]; dsimp only [b₀, b₃]; ring
              · change w 1 = b₀ * M₁_j + b₁ * M₁_j + b₂ * M₂_j1 + b₃ * M₂_j
                rw [hw1_decomp, hLd_b]; dsimp only [b₀, b₃]; ring
              · change w₂ = b₀ * (r₁ * (stdCorner2 j).2) + b₁ * (r₁ * (stdCorner2 j).2) +
                  b₂ * (r₂ * (stdCorner2 j1).2) + b₃ * (r₂ * (stdCorner2 j).2)
                rw [hw2_eq, hQj_decomp, hQ1_b]; dsimp only [b₀, b₃, j1]; ring
            · let b₃ := Q_j1 / r₂
              let b₂ := L_rem / M₂_j
              let b₁ := tau_rem - b₂
              let b₀ := 1 - τ
              have hb₃_ge : 0 ≤ b₃ := div_nonneg hQj1 (le_of_lt hr₂_pos)
              have hb₂_ge : 0 ≤ b₂ := div_nonneg hL_rem_ge (le_of_lt hM2j_pos)
              have hb₁_ge : 0 ≤ b₁ := by
                dsimp [b₁, b₂]; rw [sub_nonneg, div_le_iff₀ hM2j_pos]; linarith
              have hb₀_ge : 0 ≤ b₀ := by dsimp [b₀]; linarith
              have hbs : b₀ + b₁ + b₂ + b₃ = 1 := by dsimp only [b₀, b₁, b₃, tau_rem]; ring
              apply hLift 1 2 b₀ b₁ b₂ b₃ hb₀_ge hb₁_ge hb₂_ge hb₃_ge hbs
              ext i
              have hb2_mul : M₂_j * b₂ = L_rem := mul_div_cancel₀ _ hM2j_ne
              have hQ1_b : Q_j1 = r₂ * b₃ := hQ1_mul.symm
              have htau_b : τ = tau_rem + b₃ := by dsimp only [tau_rem, b₃]; ring
              have hLd_b : L_diag = M₂_j1 * b₃ := hLd_eq
              have hb2_L : L₁ = M₂_j * b₂ + L_diag := by
                dsimp only [L_rem] at hb2_mul; linarith [hb2_mul]
              have hw1_decomp : w 1 = M₁_j * b₀ + M₂_j * tau_rem + M₂_j1 * b₃ := by
                rw [hw1_full, hQj_decomp, hQ1_b]
                dsimp only [M₁_j, M₂_j, M₂_j1, b₀]
                rw [htau_b]
                ring
              rcases hFin3 i with rfl | rfl | rfl
              · change w 0 = b₀ * M₁_j + b₁ * M₂_j + b₂ * (-M₂_j) + b₃ * (-M₂_j1)
                rw [hw0_L1, hw1_decomp, hb2_L, hLd_b]; dsimp only [b₁]; ring
              · change w 1 = b₀ * M₁_j + b₁ * M₂_j + b₂ * M₂_j + b₃ * M₂_j1
                rw [hw1_decomp]; dsimp only [b₁]; ring
              · change w₂ = b₀ * (r₁ * (stdCorner2 j).2) + b₁ * (r₂ * (stdCorner2 j).2) +
                  b₂ * (r₂ * (stdCorner2 j).2) + b₃ * (r₂ * (stdCorner2 j1).2)
                rw [hw2_eq, hQj_decomp, hQ1_b]; dsimp only [b₀, b₁, j1]; ring
      have hBaryRot1 : ∀ (idx : ShellIdx) (b₀ b₁ b₂ b₃ : ℝ) (vl : ShellVertLay),
          let (k, j, h, m) := idx
          ms96_baryWeight (nextCornerIdx k, j, h, m) b₀ b₁ b₂ b₃
            ((nextCornerIdx vl.1.1, vl.1.2), vl.2) =
            ms96_baryWeight idx b₀ b₁ b₂ b₃ vl := by
        rintro ⟨k, j, h, m⟩ b₀ b₁ b₂ b₃ ⟨⟨k', j'⟩, lay⟩
        have hInjNext : ∀ a b : Fin 4, (nextCornerIdx a = nextCornerIdx b) ↔ (a = b) := by decide
        rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
          (dsimp [ms96_baryWeight, shellTetVerts, shellTriVerts];
           simp only [Prod.mk.injEq, hInjNext])
      have hSlice1ToSlice0 : ∀ (j' : Fin 4) (h' : Fin 2) (m' : Fin 3) (c₀ c₁ c₂ c₃ : ℝ),
          0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
          let T₂ := shellTet r₁ r₂ (1, j', h', m')
          let q := c₀ • T₂.1 + c₁ • T₂.2.1 + c₂ • T₂.2.2.1 + c₃ • T₂.2.2.2
          0 ≤ q 0 + q 1 →
          ∃ (m₀ : Fin 3) (d₀ d₁ d₂ d₃ : ℝ),
            0 ≤ d₀ ∧ 0 ≤ d₁ ∧ 0 ≤ d₂ ∧ 0 ≤ d₃ ∧ d₀ + d₁ + d₂ + d₃ = 1 ∧
            (let T₀ := shellTet r₁ r₂ (0, j', 1, m₀)
             d₀ • T₀.1 + d₁ • T₀.2.1 + d₂ • T₀.2.2.1 + d₃ • T₀.2.2.2) = q ∧
            ∀ vl : ShellVertLay,
              ms96_baryWeight (0, j', 1, m₀) d₀ d₁ d₂ d₃ vl =
                ms96_baryWeight (1, j', h', m') c₀ c₁ c₂ c₃ vl := by
        intro j' h' m' c₀ c₁ c₂ c₃ hc₀ hc₁ hc₂ hc₃ hcsum T₂ q hqSum
        have hIf0 : ∀ (vl x : ShellVertLay), (if vl = x then (0 : ℝ) else 0) = 0 :=
          fun vl x => by by_cases h : vl = x <;> simp [h]
        have hBW_expand : ∀ (idx : ShellIdx) {v₀ v₁ v₂ v₃ : ShellVertLay}
            (a₀ a₁ a₂ a₃ : ℝ) (vl : ShellVertLay),
            shellTetVerts idx = (v₀, v₁, v₂, v₃) →
            ms96_baryWeight idx a₀ a₁ a₂ a₃ vl =
              (if vl = v₀ then a₀ else 0) + (if vl = v₁ then a₁ else 0) +
              (if vl = v₂ then a₂ else 0) + (if vl = v₃ then a₃ else 0) := by
          intro idx v₀ v₁ v₂ v₃ a₀ a₁ a₂ a₃ vl hEq
          unfold ms96_baryWeight
          rw [hEq]
        have hTV0_10 : shellTetVerts (0, j', 1, 0) =
            (((0, j'), 0), ((1, j'), 0), ((1, nextCornerIdx j'), 0), ((1, nextCornerIdx j'), 1)) := rfl
        have hTV0_11 : shellTetVerts (0, j', 1, 1) =
            (((0, j'), 0), ((1, j'), 0), ((1, nextCornerIdx j'), 1), ((1, j'), 1)) := rfl
        have hTV1_00 : shellTetVerts (1, j', 0, 0) =
            (((1, j'), 0), ((1, nextCornerIdx j'), 0), ((2, nextCornerIdx j'), 1), ((2, nextCornerIdx j'), 0)) := rfl
        have hTV1_01 : shellTetVerts (1, j', 0, 1) =
            (((1, j'), 0), ((1, nextCornerIdx j'), 0), ((1, nextCornerIdx j'), 1), ((2, nextCornerIdx j'), 1)) := rfl
        have hTV1_02 : shellTetVerts (1, j', 0, 2) =
            (((1, j'), 0), ((1, j'), 1), ((2, nextCornerIdx j'), 1), ((1, nextCornerIdx j'), 1)) := rfl
        have hTV1_10 : shellTetVerts (1, j', 1, 0) =
            (((1, j'), 0), ((2, j'), 0), ((2, nextCornerIdx j'), 0), ((2, nextCornerIdx j'), 1)) := rfl
        have hTV1_11 : shellTetVerts (1, j', 1, 1) =
            (((1, j'), 0), ((2, j'), 0), ((2, nextCornerIdx j'), 1), ((2, j'), 1)) := rfl
        have hTV1_12 : shellTetVerts (1, j', 1, 2) =
            (((1, j'), 0), ((1, j'), 1), ((2, j'), 1), ((2, nextCornerIdx j'), 1)) := rfl
        have hZero1 : ∀ {a x : ℝ}, 0 < a → 0 ≤ x → 0 ≤ -2 * a * x → x = 0 := by
          intro a x ha hx hle
          by_contra hne
          have hpos : 0 < a * x := mul_pos ha (lt_of_le_of_ne hx (Ne.symm hne))
          linarith
        have hZero2 : ∀ {a b x y : ℝ}, 0 < a → 0 < b → 0 ≤ x → 0 ≤ y →
            0 ≤ -2 * a * x - 2 * b * y → x = 0 ∧ y = 0 := by
          intro a b x y ha hb hx hy hle
          have hax : 0 ≤ a * x := mul_nonneg (le_of_lt ha) hx
          have hby : 0 ≤ b * y := mul_nonneg (le_of_lt hb) hy
          exact ⟨hZero1 ha hx (by linarith), hZero1 hb hy (by linarith)⟩
        have hZero3 : ∀ {a b d x y z : ℝ}, 0 < a → 0 < b → 0 < d →
            0 ≤ x → 0 ≤ y → 0 ≤ z →
            0 ≤ -2 * a * x - 2 * b * y - 2 * d * z → x = 0 ∧ y = 0 ∧ z = 0 := by
          intro a b d x y z ha hb hd hx hy hz hle
          have hax : 0 ≤ a * x := mul_nonneg (le_of_lt ha) hx
          have hby : 0 ≤ b * y := mul_nonneg (le_of_lt hb) hy
          have hdz : 0 ≤ d * z := mul_nonneg (le_of_lt hd) hz
          exact ⟨hZero1 ha hx (by linarith), hZero1 hb hy (by linarith),
            hZero1 hd hz (by linarith)⟩
        have hM1_pos : 0 < 2 + r₁ * (stdCorner2 j').1 := by
          rcases hFin4 j' with rfl | rfl | rfl | rfl <;>
            (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                        hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
        have hM2_pos : 0 < 2 + r₂ * (stdCorner2 j').1 := by
          rcases hFin4 j' with rfl | rfl | rfl | rfl <;>
            (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                        hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
        have hM1n_pos : 0 < 2 + r₁ * (stdCorner2 (nextCornerIdx j')).1 := by
          rcases hFin4 j' with rfl | rfl | rfl | rfl <;>
            (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                        hNC4.1, hNC4.2.1, hNC4.2.2.1, hNC4.2.2.2,
                        hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
        have hM2n_pos : 0 < 2 + r₂ * (stdCorner2 (nextCornerIdx j')).1 := by
          rcases hFin4 j' with rfl | rfl | rfl | rfl <;>
            (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                        hNC4.1, hNC4.2.1, hNC4.2.2.1, hNC4.2.2.2,
                        hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
        have hRaySum1 : ∀ (r : ℝ) (p : Fin 4),
            (shellVert r 1 p) 0 + (shellVert r 1 p) 1 = 0 := by
          intro r p; dsimp [shellVert, rotZ90, BraidClosure.mkR3]; ring
        have hRaySum2 : ∀ (r : ℝ) (p : Fin 4),
            (shellVert r 2 p) 0 + (shellVert r 2 p) 1 = -2 * (2 + r * (stdCorner2 p).1) := by
          intro r p; simp [shellVert, hVal4.2.2.1, Function.iterate_succ_apply', rotZ90, BraidClosure.mkR3]; ring
        have hqSumExpand : q 0 + q 1 =
            c₀ * (T₂.1 0 + T₂.1 1) + c₁ * (T₂.2.1 0 + T₂.2.1 1) +
            c₂ * (T₂.2.2.1 0 + T₂.2.2.1 1) + c₃ * (T₂.2.2.2 0 + T₂.2.2.2 1) := by
          dsimp only [q]; rw [hCoordLin4, hCoordLin4]; ring
        rcases hFin2 h' with rfl | rfl <;> rcases hFin3 m' with rfl | rfl | rfl
        · have hSum : q 0 + q 1 =
              -2 * (2 + r₂ * (stdCorner2 (nextCornerIdx j')).1) * c₂ -
               2 * (2 + r₁ * (stdCorner2 (nextCornerIdx j')).1) * c₃ := by
            rw [hqSumExpand]
            dsimp [T₂, shellTet, evalShellTet, shellTetVerts, shellTriVerts]
            simp only [show nextCornerIdx (1 : Fin 4) = 2 by decide, hRaySum1, hRaySum2]; ring
          obtain ⟨hc₂0, hc₃0⟩ := hZero2 hM2n_pos hM1n_pos hc₂ hc₃ (hSum ▸ hqSum)
          refine ⟨0, 0, c₀, c₁, 0, le_rfl, hc₀, hc₁, le_rfl, by linarith, ?_, ?_⟩
          · dsimp [q, T₂, shellTet, evalShellTet, shellTetVerts, shellTriVerts]
            rw [hc₂0, hc₃0]
            simp only [show nextCornerIdx (0 : Fin 4) = 1 by decide, zero_smul, add_zero, zero_add]
          · intro vl
            simp only [hFinMk2.1, hFinMk3.1]
            rw [hBW_expand (0, j', 1, 0) 0 c₀ c₁ 0 vl hTV0_10,
                hBW_expand (1, j', 0, 0) c₀ c₁ c₂ c₃ vl hTV1_00,
                hc₂0, hc₃0]
            simp only [hIf0]
            ring
        · have hSum : q 0 + q 1 =
              -2 * (2 + r₂ * (stdCorner2 (nextCornerIdx j')).1) * c₃ := by
            rw [hqSumExpand]
            dsimp [T₂, shellTet, evalShellTet, shellTetVerts, shellTriVerts]
            simp only [show nextCornerIdx (1 : Fin 4) = 2 by decide, hRaySum1, hRaySum2]; ring
          have hc₃0 : c₃ = 0 := hZero1 hM2n_pos hc₃ (hSum ▸ hqSum)
          refine ⟨0, 0, c₀, c₁, c₂, le_rfl, hc₀, hc₁, hc₂, by linarith, ?_, ?_⟩
          · dsimp [q, T₂, shellTet, evalShellTet, shellTetVerts, shellTriVerts]
            rw [hc₃0]
            simp only [show nextCornerIdx (0 : Fin 4) = 1 by decide, zero_smul, add_zero, zero_add]
          · intro vl
            simp only [hFinMk2.1, hFinMk3.2.1]
            rw [hBW_expand (0, j', 1, 0) 0 c₀ c₁ c₂ vl hTV0_10,
                hBW_expand (1, j', 0, 1) c₀ c₁ c₂ c₃ vl hTV1_01,
                hc₃0]
            simp only [hIf0]
            ring
        · have hSum : q 0 + q 1 =
              -2 * (2 + r₂ * (stdCorner2 (nextCornerIdx j')).1) * c₂ := by
            rw [hqSumExpand]
            dsimp [T₂, shellTet, evalShellTet, shellTetVerts, shellTriVerts]
            simp only [show nextCornerIdx (1 : Fin 4) = 2 by decide, hRaySum1, hRaySum2]; ring
          have hc₂0 : c₂ = 0 := hZero1 hM2n_pos hc₂ (hSum ▸ hqSum)
          refine ⟨1, 0, c₀, c₃, c₁, le_rfl, hc₀, hc₃, hc₁, by linarith, ?_, ?_⟩
          · dsimp [q, T₂, shellTet, evalShellTet, shellTetVerts, shellTriVerts]
            rw [hc₂0]
            simp only [show nextCornerIdx (0 : Fin 4) = 1 by decide]
            module
          · intro vl
            simp only [hFinMk2.1, hFinMk3.2.2]
            rw [hBW_expand (0, j', 1, 1) 0 c₀ c₃ c₁ vl hTV0_11,
                hBW_expand (1, j', 0, 2) c₀ c₁ c₂ c₃ vl hTV1_02,
                hc₂0]
            simp only [hIf0]
            ring
        · have hSum : q 0 + q 1 =
              -2 * (2 + r₁ * (stdCorner2 j').1) * c₁ -
               2 * (2 + r₁ * (stdCorner2 (nextCornerIdx j')).1) * c₂ -
               2 * (2 + r₂ * (stdCorner2 (nextCornerIdx j')).1) * c₃ := by
            rw [hqSumExpand]
            dsimp [T₂, shellTet, evalShellTet, shellTetVerts, shellTriVerts]
            simp only [show nextCornerIdx (1 : Fin 4) = 2 by decide, hRaySum1, hRaySum2]; ring
          obtain ⟨hc₁0, hc₂0, hc₃0⟩ := hZero3 hM1_pos hM1n_pos hM2n_pos hc₁ hc₂ hc₃ (hSum ▸ hqSum)
          refine ⟨0, 0, c₀, 0, 0, le_rfl, hc₀, le_rfl, le_rfl, by linarith, ?_, ?_⟩
          · dsimp [q, T₂, shellTet, evalShellTet, shellTetVerts, shellTriVerts]
            rw [hc₁0, hc₂0, hc₃0]
            simp only [show nextCornerIdx (0 : Fin 4) = 1 by decide, zero_smul, add_zero, zero_add]
          · intro vl
            simp only [hFinMk2.2, hFinMk3.1]
            rw [hBW_expand (0, j', 1, 0) 0 c₀ 0 0 vl hTV0_10,
                hBW_expand (1, j', 1, 0) c₀ c₁ c₂ c₃ vl hTV1_10,
                hc₁0, hc₂0, hc₃0]
            simp only [hIf0]
            ring
        · have hSum : q 0 + q 1 =
              -2 * (2 + r₁ * (stdCorner2 j').1) * c₁ -
               2 * (2 + r₂ * (stdCorner2 (nextCornerIdx j')).1) * c₂ -
               2 * (2 + r₂ * (stdCorner2 j').1) * c₃ := by
            rw [hqSumExpand]
            dsimp [T₂, shellTet, evalShellTet, shellTetVerts, shellTriVerts]
            simp only [show nextCornerIdx (1 : Fin 4) = 2 by decide, hRaySum1, hRaySum2]; ring
          obtain ⟨hc₁0, hc₂0, hc₃0⟩ := hZero3 hM1_pos hM2n_pos hM2_pos hc₁ hc₂ hc₃ (hSum ▸ hqSum)
          refine ⟨0, 0, c₀, 0, 0, le_rfl, hc₀, le_rfl, le_rfl, by linarith, ?_, ?_⟩
          · dsimp [q, T₂, shellTet, evalShellTet, shellTetVerts, shellTriVerts]
            rw [hc₁0, hc₂0, hc₃0]
            simp only [show nextCornerIdx (0 : Fin 4) = 1 by decide, zero_smul, add_zero, zero_add]
          · intro vl
            simp only [hFinMk2.2, hFinMk3.2.1]
            rw [hBW_expand (0, j', 1, 0) 0 c₀ 0 0 vl hTV0_10,
                hBW_expand (1, j', 1, 1) c₀ c₁ c₂ c₃ vl hTV1_11,
                hc₁0, hc₂0, hc₃0]
            simp only [hIf0]
            ring
        · have hSum : q 0 + q 1 =
              -2 * (2 + r₂ * (stdCorner2 j').1) * c₂ -
               2 * (2 + r₂ * (stdCorner2 (nextCornerIdx j')).1) * c₃ := by
            rw [hqSumExpand]
            dsimp [T₂, shellTet, evalShellTet, shellTetVerts, shellTriVerts]
            simp only [show nextCornerIdx (1 : Fin 4) = 2 by decide, hRaySum1, hRaySum2]; ring
          obtain ⟨hc₂0, hc₃0⟩ := hZero2 hM2_pos hM2n_pos hc₂ hc₃ (hSum ▸ hqSum)
          refine ⟨1, 0, c₀, 0, c₁, le_rfl, hc₀, le_rfl, hc₁, by linarith, ?_, ?_⟩
          · dsimp [q, T₂, shellTet, evalShellTet, shellTetVerts, shellTriVerts]
            rw [hc₂0, hc₃0]
            simp only [show nextCornerIdx (0 : Fin 4) = 1 by decide, zero_smul, add_zero, zero_add]
          · intro vl
            simp only [hFinMk2.2, hFinMk3.2.2]
            rw [hBW_expand (0, j', 1, 1) 0 c₀ 0 c₁ vl hTV0_11,
                hBW_expand (1, j', 1, 2) c₀ c₁ c₂ c₃ vl hTV1_12,
                hc₂0, hc₃0]
            simp only [hIf0]
            ring
      have hUniqK0_012 : ∀ (j₁ : Fin 4) (h₁ : Fin 2) (m₁ : Fin 3)
          (k₂ j₂ : Fin 4) (h₂ : Fin 2) (m₂ : Fin 3)
          (b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : ℝ),
          k₂ ≠ 3 →
          0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
          0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
          (let T₁ := shellTet r₁ r₂ (0, j₁, h₁, m₁)
           b₀ • T₁.1 + b₁ • T₁.2.1 + b₂ • T₁.2.2.1 + b₃ • T₁.2.2.2) =
          (let T₂ := shellTet r₁ r₂ (k₂, j₂, h₂, m₂)
           c₀ • T₂.1 + c₁ • T₂.2.1 + c₂ • T₂.2.2.1 + c₃ • T₂.2.2.2) →
          ∀ vl : ShellVertLay,
            ms96_baryWeight (0, j₁, h₁, m₁) b₀ b₁ b₂ b₃ vl =
              ms96_baryWeight (k₂, j₂, h₂, m₂) c₀ c₁ c₂ c₃ vl := by
        intro j₁ h₁ m₁ k₂ j₂ h₂ m₂ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ hk₂
          hb₀ hb₁ hb₂ hb₃ hbsum hc₀ hc₁ hc₂ hc₃ hcsum hEqPt vl
        dsimp only at hEqPt
        rcases hFin4 k₂ with rfl | rfl | rfl | rfl
        · rw [hFinMk4.1] at hEqPt ⊢
          have hF1 := hFwdNorth r₁ r₂ hr₁ hr₁₂ hr₂ j₁ h₁ m₁ b₀ b₁ b₂ b₃ hb₀ hb₁ hb₂ hb₃ hbsum vl
          have hF2 := hFwdNorth r₁ r₂ hr₁ hr₁₂ hr₂ j₂ h₂ m₂ c₀ c₁ c₂ c₃ hc₀ hc₁ hc₂ hc₃ hcsum vl
          rw [← hF1, hEqPt, hF2]
        · rw [hFinMk4.2.1] at hEqPt ⊢
          let q := (let T₁ := shellTet r₁ r₂ (0, j₁, h₁, m₁)
                    b₀ • T₁.1 + b₁ • T₁.2.1 + b₂ • T₁.2.2.1 + b₃ • T₁.2.2.2)
          have hq_ge : 0 ≤ q 0 + q 1 := by
            obtain ⟨_, _, _, _, hq_abs, hw1, _, _⟩ :=
              hNorthTetCoords r₁ r₂ j₁ h₁ m₁ b₀ b₁ b₂ b₃ hr₁ (lt_trans hr₁₂ hr₂) hr₂_pos hr₂
                hb₀ hb₁ hb₂ hb₃ hbsum
            obtain ⟨hq0_lo, _⟩ := abs_le.mp hq_abs
            linarith
          have hq_ge' : 0 ≤
              (let T₂ := shellTet r₁ r₂ (1, j₂, h₂, m₂)
               c₀ • T₂.1 + c₁ • T₂.2.1 + c₂ • T₂.2.2.1 + c₃ • T₂.2.2.2) 0 +
              (let T₂ := shellTet r₁ r₂ (1, j₂, h₂, m₂)
               c₀ • T₂.1 + c₁ • T₂.2.1 + c₂ • T₂.2.2.1 + c₃ • T₂.2.2.2) 1 := by
            dsimp only; rw [← hEqPt]; exact hq_ge
          obtain ⟨m₀, d₀, d₁, d₂, d₃, hd₀, hd₁, hd₂, hd₃, hdsum, hEqT0, hEqW⟩ :=
            hSlice1ToSlice0 j₂ h₂ m₂ c₀ c₁ c₂ c₃ hc₀ hc₁ hc₂ hc₃ hcsum hq_ge'
          rw [← hEqW vl]
          have hF1 := hFwdNorth r₁ r₂ hr₁ hr₁₂ hr₂ j₁ h₁ m₁ b₀ b₁ b₂ b₃ hb₀ hb₁ hb₂ hb₃ hbsum vl
          have hF2 := hFwdNorth r₁ r₂ hr₁ hr₁₂ hr₂ j₂ 1 m₀ d₀ d₁ d₂ d₃ hd₀ hd₁ hd₂ hd₃ hdsum vl
          dsimp only at hF1 hF2 hEqT0
          rw [← hF1, hEqPt, ← hEqT0, hF2]
        · exfalso
          rw [hFinMk4.2.2.1] at hEqPt
          obtain ⟨hQj_a, hQj1_a, _, hQlt_a, _, hw1_a, _, _⟩ :=
            hNorthTetCoords r₁ r₂ j₁ h₁ m₁ b₀ b₁ b₂ b₃ hr₁ (lt_trans hr₁₂ hr₂) hr₂_pos hr₂
              hb₀ hb₁ hb₂ hb₃ hbsum
          obtain ⟨hQj_b, hQj1_b, _, hQlt_b, _, hw1_b, _, _⟩ :=
            hNorthTetCoords r₁ r₂ j₂ h₂ m₂ c₀ c₁ c₂ c₃ hr₁ (lt_trans hr₁₂ hr₂) hr₂_pos hr₂
              hc₀ hc₁ hc₂ hc₃ hcsum
          have hy_pos : 1 < (let T₁ := shellTet r₁ r₂ (0, j₁, h₁, m₁)
                             b₀ • T₁.1 + b₁ • T₁.2.1 + b₂ • T₁.2.2.1 + b₃ • T₁.2.2.2) 1 := by
            dsimp only
            rcases hFin4 j₁ with rfl | rfl | rfl | rfl <;>
              (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                          hNC4.1, hNC4.2.1, hNC4.2.2.1, hNC4.2.2.2,
                          hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]
                at hQj_a hQj1_a hQlt_a hw1_a ⊢; linarith)
          have hy_base_pos : 1 < (let T₂₀ := shellTet r₁ r₂ (0, j₂, h₂, m₂)
                                  c₀ • T₂₀.1 + c₁ • T₂₀.2.1 + c₂ • T₂₀.2.2.1 + c₃ • T₂₀.2.2.2) 1 := by
            dsimp only
            rcases hFin4 j₂ with rfl | rfl | rfl | rfl <;>
              (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                          hNC4.1, hNC4.2.1, hNC4.2.2.1, hNC4.2.2.2,
                          hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]
                at hQj_b hQj1_b hQlt_b hw1_b ⊢; linarith)
          have hRot2_y : ∀ v : R3, (((rotZ90)^[2]) v) 1 = -v 1 := fun _ => rfl
          have hRot2 := hRotTetComb r₁ r₂ 2 j₂ h₂ m₂ c₀ c₁ c₂ c₃
          have hy_eq := congr_arg (fun x : R3 => x 1) hEqPt
          dsimp only at hRot2 hy_eq hy_pos hy_base_pos
          rw [hRot2, hVal4.2.2.1, hRot2_y] at hy_eq
          linarith
        · exact absurd rfl hk₂
      have hRotStepEq : ∀ (idx₁ idx₂ : ShellIdx) (b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : ℝ),
          (let T₁ := shellTet r₁ r₂ idx₁
           b₀ • T₁.1 + b₁ • T₁.2.1 + b₂ • T₁.2.2.1 + b₃ • T₁.2.2.2) =
          (let T₂ := shellTet r₁ r₂ idx₂
           c₀ • T₂.1 + c₁ • T₂.2.1 + c₂ • T₂.2.2.1 + c₃ • T₂.2.2.2) →
          let (k₁, j₁, h₁, m₁) := idx₁
          let (k₂, j₂, h₂, m₂) := idx₂
          (let T₁' := shellTet r₁ r₂ (nextCornerIdx k₁, j₁, h₁, m₁)
           b₀ • T₁'.1 + b₁ • T₁'.2.1 + b₂ • T₁'.2.2.1 + b₃ • T₁'.2.2.2) =
          (let T₂' := shellTet r₁ r₂ (nextCornerIdx k₂, j₂, h₂, m₂)
           c₀ • T₂'.1 + c₁ • T₂'.2.1 + c₂ • T₂'.2.2.1 + c₃ • T₂'.2.2.2) := by
        rintro ⟨k₁, j₁, h₁, m₁⟩ ⟨k₂, j₂, h₂, m₂⟩ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ hEq
        have hST00 : ∀ (r_a r_b : ℝ) (k j : Fin 4),
            shellTet r_a r_b (k, j, 0, 0) =
              (shellVert r_a k j, shellVert r_a k (nextCornerIdx j),
               shellVert r_b (nextCornerIdx k) (nextCornerIdx j),
               shellVert r_a (nextCornerIdx k) (nextCornerIdx j)) := fun _ _ _ _ => rfl
        have hST01 : ∀ (r_a r_b : ℝ) (k j : Fin 4),
            shellTet r_a r_b (k, j, 0, 1) =
              (shellVert r_a k j, shellVert r_a k (nextCornerIdx j),
               shellVert r_b k (nextCornerIdx j),
               shellVert r_b (nextCornerIdx k) (nextCornerIdx j)) := fun _ _ _ _ => rfl
        have hST02 : ∀ (r_a r_b : ℝ) (k j : Fin 4),
            shellTet r_a r_b (k, j, 0, 2) =
              (shellVert r_a k j, shellVert r_b k j,
               shellVert r_b (nextCornerIdx k) (nextCornerIdx j),
               shellVert r_b k (nextCornerIdx j)) := fun _ _ _ _ => rfl
        have hST10 : ∀ (r_a r_b : ℝ) (k j : Fin 4),
            shellTet r_a r_b (k, j, 1, 0) =
              (shellVert r_a k j, shellVert r_a (nextCornerIdx k) j,
               shellVert r_a (nextCornerIdx k) (nextCornerIdx j),
               shellVert r_b (nextCornerIdx k) (nextCornerIdx j)) := fun _ _ _ _ => rfl
        have hST11 : ∀ (r_a r_b : ℝ) (k j : Fin 4),
            shellTet r_a r_b (k, j, 1, 1) =
              (shellVert r_a k j, shellVert r_a (nextCornerIdx k) j,
               shellVert r_b (nextCornerIdx k) (nextCornerIdx j),
               shellVert r_b (nextCornerIdx k) j) := fun _ _ _ _ => rfl
        have hST12 : ∀ (r_a r_b : ℝ) (k j : Fin 4),
            shellTet r_a r_b (k, j, 1, 2) =
              (shellVert r_a k j, shellVert r_b k j,
               shellVert r_b (nextCornerIdx k) j,
               shellVert r_b (nextCornerIdx k) (nextCornerIdx j)) := fun _ _ _ _ => rfl
        have hRotComb1 : ∀ (k j : Fin 4) (h : Fin 2) (m : Fin 3) (d₀ d₁ d₂ d₃ : ℝ),
            rotZ90 (let T := shellTet r₁ r₂ (k, j, h, m)
                    d₀ • T.1 + d₁ • T.2.1 + d₂ • T.2.2.1 + d₃ • T.2.2.2) =
              (let T' := shellTet r₁ r₂ (nextCornerIdx k, j, h, m)
               d₀ • T'.1 + d₁ • T'.2.1 + d₂ • T'.2.2.1 + d₃ • T'.2.2.2) := by
          intro k j h m d₀ d₁ d₂ d₃
          dsimp only
          rw [← Function.iterate_one rotZ90,
              hRotNAdd 1, hRotNAdd 1, hRotNAdd 1,
              hRotNSmul 1, hRotNSmul 1, hRotNSmul 1, hRotNSmul 1]
          rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
            simp only [Function.iterate_one, hFinMk2.1, hFinMk2.2, hFinMk3.1, hFinMk3.2.1, hFinMk3.2.2,
              hST00, hST01, hST02, hST10, hST11, hST12, hRot1Vert]
        exact (hRotComb1 k₁ j₁ h₁ m₁ b₀ b₁ b₂ b₃).symm.trans
          ((congr_arg rotZ90 hEq).trans (hRotComb1 k₂ j₂ h₂ m₂ c₀ c₁ c₂ c₃))
      have hUniqRot1 : ∀ (idx₁ idx₂ : ShellIdx) (b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : ℝ),
          let (k₁, j₁, h₁, m₁) := idx₁
          let (k₂, j₂, h₂, m₂) := idx₂
          (∀ vl : ShellVertLay,
            ms96_baryWeight (nextCornerIdx k₁, j₁, h₁, m₁) b₀ b₁ b₂ b₃ vl =
              ms96_baryWeight (nextCornerIdx k₂, j₂, h₂, m₂) c₀ c₁ c₂ c₃ vl) →
          ∀ vl : ShellVertLay,
            ms96_baryWeight idx₁ b₀ b₁ b₂ b₃ vl = ms96_baryWeight idx₂ c₀ c₁ c₂ c₃ vl := by
        rintro ⟨k₁, j₁, h₁, m₁⟩ ⟨k₂, j₂, h₂, m₂⟩ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ hNext ⟨⟨k', j'⟩, lay⟩
        rw [← hBaryRot1 (k₁, j₁, h₁, m₁) b₀ b₁ b₂ b₃ ((k', j'), lay),
            ← hBaryRot1 (k₂, j₂, h₂, m₂) c₀ c₁ c₂ c₃ ((k', j'), lay)]
        exact hNext ((nextCornerIdx k', j'), lay)
      have hUniqK0All : ∀ (j₁ : Fin 4) (h₁ : Fin 2) (m₁ : Fin 3)
          (k₂ j₂ : Fin 4) (h₂ : Fin 2) (m₂ : Fin 3)
          (b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : ℝ),
          0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
          0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
          (let T₁ := shellTet r₁ r₂ (0, j₁, h₁, m₁)
           b₀ • T₁.1 + b₁ • T₁.2.1 + b₂ • T₁.2.2.1 + b₃ • T₁.2.2.2) =
          (let T₂ := shellTet r₁ r₂ (k₂, j₂, h₂, m₂)
           c₀ • T₂.1 + c₁ • T₂.2.1 + c₂ • T₂.2.2.1 + c₃ • T₂.2.2.2) →
          ∀ vl : ShellVertLay,
            ms96_baryWeight (0, j₁, h₁, m₁) b₀ b₁ b₂ b₃ vl =
              ms96_baryWeight (k₂, j₂, h₂, m₂) c₀ c₁ c₂ c₃ vl := by
        intro j₁ h₁ m₁ k₂ j₂ h₂ m₂ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
          hb₀ hb₁ hb₂ hb₃ hbsum hc₀ hc₁ hc₂ hc₃ hcsum hEq
        by_cases hk₂3 : k₂ = 3
        · subst hk₂3
          apply hUniqRot1
          have hEq' := hRotStepEq (0, j₁, h₁, m₁) (3, j₂, h₂, m₂) b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ hEq
          dsimp only at hEq'
          have hn0 : nextCornerIdx (0 : Fin 4) = 1 := by decide
          have hn3 : nextCornerIdx (3 : Fin 4) = 0 := by decide
          rw [hn0, hn3] at hEq' ⊢
          intro vl
          exact (hUniqK0_012 j₂ h₂ m₂ 1 j₁ h₁ m₁ c₀ c₁ c₂ c₃ b₀ b₁ b₂ b₃
            (by decide) hc₀ hc₁ hc₂ hc₃ hcsum hb₀ hb₁ hb₂ hb₃ hbsum hEq'.symm vl).symm
        · exact hUniqK0_012 j₁ h₁ m₁ k₂ j₂ h₂ m₂ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ hk₂3
            hb₀ hb₁ hb₂ hb₃ hbsum hc₀ hc₁ hc₂ hc₃ hcsum hEq
      have hUniqAll : ∀ (idx₁ idx₂ : ShellIdx) (b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : ℝ),
          0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
          0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
          (let T₁ := shellTet r₁ r₂ idx₁
           b₀ • T₁.1 + b₁ • T₁.2.1 + b₂ • T₁.2.2.1 + b₃ • T₁.2.2.2) =
          (let T₂ := shellTet r₁ r₂ idx₂
           c₀ • T₂.1 + c₁ • T₂.2.1 + c₂ • T₂.2.2.1 + c₃ • T₂.2.2.2) →
          ∀ vl : ShellVertLay,
            ms96_baryWeight idx₁ b₀ b₁ b₂ b₃ vl = ms96_baryWeight idx₂ c₀ c₁ c₂ c₃ vl := by
        rintro ⟨k₁, j₁, h₁, m₁⟩ ⟨k₂, j₂, h₂, m₂⟩ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
          hb₀ hb₁ hb₂ hb₃ hbsum hc₀ hc₁ hc₂ hc₃ hcsum hEq
        rcases hFin4 k₁ with rfl | rfl | rfl | rfl
        · exact hUniqK0All j₁ h₁ m₁ k₂ j₂ h₂ m₂ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
            hb₀ hb₁ hb₂ hb₃ hbsum hc₀ hc₁ hc₂ hc₃ hcsum hEq
        · rw [hFinMk4.2.1] at hEq ⊢
          apply hUniqRot1; apply hUniqRot1; apply hUniqRot1
          have h1 := hRotStepEq (1, j₁, h₁, m₁) (k₂, j₂, h₂, m₂) b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ hEq
          have h2 := hRotStepEq _ _ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ h1
          have h3 := hRotStepEq _ _ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ h2
          dsimp only at h3 ⊢
          have hn1 : nextCornerIdx (nextCornerIdx (nextCornerIdx (1 : Fin 4))) = 0 := by decide
          rw [hn1] at h3 ⊢
          exact hUniqK0All j₁ h₁ m₁ _ j₂ h₂ m₂ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
            hb₀ hb₁ hb₂ hb₃ hbsum hc₀ hc₁ hc₂ hc₃ hcsum h3
        · rw [hFinMk4.2.2.1] at hEq ⊢
          apply hUniqRot1; apply hUniqRot1
          have h1 := hRotStepEq (2, j₁, h₁, m₁) (k₂, j₂, h₂, m₂) b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ hEq
          have h2 := hRotStepEq _ _ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ h1
          dsimp only at h2 ⊢
          have hn2 : nextCornerIdx (nextCornerIdx (2 : Fin 4)) = 0 := by decide
          rw [hn2] at h2 ⊢
          exact hUniqK0All j₁ h₁ m₁ _ j₂ h₂ m₂ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
            hb₀ hb₁ hb₂ hb₃ hbsum hc₀ hc₁ hc₂ hc₃ hcsum h2
        · rw [hFinMk4.2.2.2] at hEq ⊢
          apply hUniqRot1
          have h1 := hRotStepEq (3, j₁, h₁, m₁) (k₂, j₂, h₂, m₂) b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ hEq
          dsimp only at h1 ⊢
          have hn3 : nextCornerIdx (3 : Fin 4) = 0 := by decide
          rw [hn3] at h1 ⊢
          exact hUniqK0All j₁ h₁ m₁ _ j₂ h₂ m₂ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
            hb₀ hb₁ hb₂ hb₃ hbsum hc₀ hc₁ hc₂ hc₃ hcsum h1
      have hDisjInt : ∀ (idx₁ idx₂ : ShellIdx) (b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : ℝ),
          idx₁ ≠ idx₂ →
          0 < b₀ → 0 < b₁ → 0 < b₂ → 0 < b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
          0 < c₀ → 0 < c₁ → 0 < c₂ → 0 < c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
          (let T₁ := shellTet r₁ r₂ idx₁
           b₀ • T₁.1 + b₁ • T₁.2.1 + b₂ • T₁.2.2.1 + b₃ • T₁.2.2.2) =
          (let T₂ := shellTet r₁ r₂ idx₂
           c₀ • T₂.1 + c₁ • T₂.2.1 + c₂ • T₂.2.2.1 + c₃ • T₂.2.2.2) →
          False := by
        have hTV00 : ∀ k j : Fin 4,
            shellTetVerts (k, j, 0, 0) =
              (((k, j), 0), ((k, nextCornerIdx j), 0), ((nextCornerIdx k, nextCornerIdx j), 1),
               ((nextCornerIdx k, nextCornerIdx j), 0)) := fun _ _ => rfl
        have hTV01 : ∀ k j : Fin 4,
            shellTetVerts (k, j, 0, 1) =
              (((k, j), 0), ((k, nextCornerIdx j), 0), ((k, nextCornerIdx j), 1),
               ((nextCornerIdx k, nextCornerIdx j), 1)) := fun _ _ => rfl
        have hTV02 : ∀ k j : Fin 4,
            shellTetVerts (k, j, 0, 2) =
              (((k, j), 0), ((k, j), 1), ((nextCornerIdx k, nextCornerIdx j), 1),
               ((k, nextCornerIdx j), 1)) := fun _ _ => rfl
        have hTV10 : ∀ k j : Fin 4,
            shellTetVerts (k, j, 1, 0) =
              (((k, j), 0), ((nextCornerIdx k, j), 0), ((nextCornerIdx k, nextCornerIdx j), 0),
               ((nextCornerIdx k, nextCornerIdx j), 1)) := fun _ _ => rfl
        have hTV11 : ∀ k j : Fin 4,
            shellTetVerts (k, j, 1, 1) =
              (((k, j), 0), ((nextCornerIdx k, j), 0), ((nextCornerIdx k, nextCornerIdx j), 1),
               ((nextCornerIdx k, j), 1)) := fun _ _ => rfl
        have hTV12 : ∀ k j : Fin 4,
            shellTetVerts (k, j, 1, 2) =
              (((k, j), 0), ((k, j), 1), ((nextCornerIdx k, j), 1),
               ((nextCornerIdx k, nextCornerIdx j), 1)) := fun _ _ => rfl
        have hPairEq4 : ∀ a b : Fin 4,
            (a = b ∨ a = nextCornerIdx b) →
            (nextCornerIdx a = b ∨ nextCornerIdx a = nextCornerIdx b) →
            a = b := by decide
        have hSepVert : ∀ idx₁ idx₂ : ShellIdx, idx₁ ≠ idx₂ →
            let vs := shellTetVerts idx₁
            let ws := shellTetVerts idx₂
            (vs.1 ≠ ws.1 ∧ vs.1 ≠ ws.2.1 ∧ vs.1 ≠ ws.2.2.1 ∧ vs.1 ≠ ws.2.2.2) ∨
            (vs.2.1 ≠ ws.1 ∧ vs.2.1 ≠ ws.2.1 ∧ vs.2.1 ≠ ws.2.2.1 ∧ vs.2.1 ≠ ws.2.2.2) ∨
            (vs.2.2.1 ≠ ws.1 ∧ vs.2.2.1 ≠ ws.2.1 ∧ vs.2.2.1 ≠ ws.2.2.1 ∧ vs.2.2.1 ≠ ws.2.2.2) ∨
            (vs.2.2.2 ≠ ws.1 ∧ vs.2.2.2 ≠ ws.2.1 ∧ vs.2.2.2 ≠ ws.2.2.1 ∧ vs.2.2.2 ≠ ws.2.2.2) := by
          rintro ⟨k₁, j₁, h₁, m₁⟩ ⟨k₂, j₂, h₂, m₂⟩ hNe
          dsimp only
          by_contra hNot
          let inW : ShellVertLay → Prop := fun vl =>
            let ws := shellTetVerts (k₂, j₂, h₂, m₂)
            vl = ws.1 ∨ vl = ws.2.1 ∨ vl = ws.2.2.1 ∨ vl = ws.2.2.2
          have hToInW : ∀ v : ShellVertLay,
              (let ws := shellTetVerts (k₂, j₂, h₂, m₂)
               ¬(v ≠ ws.1 ∧ v ≠ ws.2.1 ∧ v ≠ ws.2.2.1 ∧ v ≠ ws.2.2.2)) →
              inW v := by
            intro v h
            dsimp only [inW] at h ⊢
            by_cases e1 : v = (shellTetVerts (k₂, j₂, h₂, m₂)).1; · exact Or.inl e1
            by_cases e2 : v = (shellTetVerts (k₂, j₂, h₂, m₂)).2.1; · exact Or.inr (Or.inl e2)
            by_cases e3 : v = (shellTetVerts (k₂, j₂, h₂, m₂)).2.2.1; · exact Or.inr (Or.inr (Or.inl e3))
            by_cases e4 : v = (shellTetVerts (k₂, j₂, h₂, m₂)).2.2.2; · exact Or.inr (Or.inr (Or.inr e4))
            exact False.elim (h ⟨e1, e2, e3, e4⟩)
          have hsub0 : inW (shellTetVerts (k₁, j₁, h₁, m₁)).1 :=
            hToInW _ (fun h => hNot (Or.inl h))
          have hsub1 : inW (shellTetVerts (k₁, j₁, h₁, m₁)).2.1 :=
            hToInW _ (fun h => hNot (Or.inr (Or.inl h)))
          have hsub2 : inW (shellTetVerts (k₁, j₁, h₁, m₁)).2.2.1 :=
            hToInW _ (fun h => hNot (Or.inr (Or.inr (Or.inl h))))
          have hsub3 : inW (shellTetVerts (k₁, j₁, h₁, m₁)).2.2.2 :=
            hToInW _ (fun h => hNot (Or.inr (Or.inr (Or.inr h))))
          have hInW_coords : ∀ vl : ShellVertLay, inW vl →
              (vl.1.1 = k₂ ∨ vl.1.1 = nextCornerIdx k₂) ∧
              (vl.1.2 = j₂ ∨ vl.1.2 = nextCornerIdx j₂) := by
            rintro ⟨⟨k', j'⟩, lay⟩ hIn
            rcases hFin2 h₂ with rfl | rfl <;> rcases hFin3 m₂ with rfl | rfl | rfl <;>
              (simp only [inW, hFinMk2.1, hFinMk2.2, hFinMk3.1, hFinMk3.2.1, hFinMk3.2.2,
                          hTV00, hTV01, hTV02, hTV10, hTV11, hTV12] at hIn;
               rcases hIn with e | e | e | e <;>
                 (rcases Prod.mk.inj (Prod.mk.inj e).1 with ⟨rfl, rfl⟩; simp))
          have hV0_in : inW ((k₁, j₁), 0) := by
            have hEq0 : (shellTetVerts (k₁, j₁, h₁, m₁)).1 = ((k₁, j₁), 0) := by
              rcases hFin2 h₁ with rfl | rfl <;> rcases hFin3 m₁ with rfl | rfl | rfl <;> rfl
            rwa [← hEq0]
          have hV2_in : inW ((nextCornerIdx k₁, nextCornerIdx j₁), 1) := by
            rcases hFin2 h₁ with rfl | rfl <;> rcases hFin3 m₁ with rfl | rfl | rfl
            · exact hsub2
            · exact hsub3
            · exact hsub2
            · exact hsub3
            · exact hsub2
            · exact hsub3
          have hk_eq : k₁ = k₂ :=
            hPairEq4 k₁ k₂ (hInW_coords _ hV0_in).1 (hInW_coords _ hV2_in).1
          have hj_eq : j₁ = j₂ :=
            hPairEq4 j₁ j₂ (hInW_coords _ hV0_in).2 (hInW_coords _ hV2_in).2
          subst hk_eq; subst hj_eq
          have hkNe : nextCornerIdx k₁ ≠ k₁ := (hNoChord k₁).1
          have hjNe : nextCornerIdx j₁ ≠ j₁ := (hNoChord j₁).1
          have hzNe : (0 : Fin 2) ≠ 1 := by decide
          rcases hFin2 h₁ with rfl | rfl <;> rcases hFin3 m₁ with rfl | rfl | rfl <;>
            rcases hFin2 h₂ with rfl | rfl <;> rcases hFin3 m₂ with rfl | rfl | rfl
          all_goals
            first
            | exact hNe rfl
            | (simp only [inW, hFinMk2.1, hFinMk2.2, hFinMk3.1, hFinMk3.2.1, hFinMk3.2.2,
                          hTV00, hTV01, hTV02, hTV10, hTV11, hTV12,
                          Prod.mk.injEq, eq_self, hkNe, hjNe, Ne.symm hkNe, Ne.symm hjNe,
                          hzNe, Ne.symm hzNe, and_true, true_and, and_false, false_and,
                          or_false, false_or] at hsub1 hsub2 hsub3)
        intro idx₁ idx₂ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ hNe
          hb₀ hb₁ hb₂ hb₃ hbsum hc₀ hc₁ hc₂ hc₃ hcsum hEq
        have hW := hUniqAll idx₁ idx₂ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃
          (le_of_lt hb₀) (le_of_lt hb₁) (le_of_lt hb₂) (le_of_lt hb₃) hbsum
          (le_of_lt hc₀) (le_of_lt hc₁) (le_of_lt hc₂) (le_of_lt hc₃) hcsum hEq
        have hSep := hSepVert idx₁ idx₂ hNe
        dsimp only at hSep
        have hNonnegIte : ∀ (P : Prop) [Decidable P] {a : ℝ}, 0 < a → 0 ≤ (if P then a else 0) := by
          intro P _ a ha; split_ifs <;> linarith
        rcases hSep with h0 | h1 | h2 | h3
        · have hEqV := hW (shellTetVerts idx₁).1
          dsimp [ms96_baryWeight] at hEqV
          simp only [↓reduceIte, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, add_zero] at hEqV
          have g1 := hNonnegIte ((shellTetVerts idx₁).1 = (shellTetVerts idx₁).2.1) hb₁
          have g2 := hNonnegIte ((shellTetVerts idx₁).1 = (shellTetVerts idx₁).2.2.1) hb₂
          have g3 := hNonnegIte ((shellTetVerts idx₁).1 = (shellTetVerts idx₁).2.2.2) hb₃
          linarith
        · have hEqV := hW (shellTetVerts idx₁).2.1
          dsimp [ms96_baryWeight] at hEqV
          simp only [↓reduceIte, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, add_zero] at hEqV
          have g0 := hNonnegIte ((shellTetVerts idx₁).2.1 = (shellTetVerts idx₁).1) hb₀
          have g2 := hNonnegIte ((shellTetVerts idx₁).2.1 = (shellTetVerts idx₁).2.2.1) hb₂
          have g3 := hNonnegIte ((shellTetVerts idx₁).2.1 = (shellTetVerts idx₁).2.2.2) hb₃
          linarith
        · have hEqV := hW (shellTetVerts idx₁).2.2.1
          dsimp [ms96_baryWeight] at hEqV
          simp only [↓reduceIte, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, add_zero] at hEqV
          have g0 := hNonnegIte ((shellTetVerts idx₁).2.2.1 = (shellTetVerts idx₁).1) hb₀
          have g1 := hNonnegIte ((shellTetVerts idx₁).2.2.1 = (shellTetVerts idx₁).2.1) hb₁
          have g3 := hNonnegIte ((shellTetVerts idx₁).2.2.1 = (shellTetVerts idx₁).2.2.2) hb₃
          linarith
        · have hEqV := hW (shellTetVerts idx₁).2.2.2
          dsimp [ms96_baryWeight] at hEqV
          simp only [↓reduceIte, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, add_zero] at hEqV
          have g0 := hNonnegIte ((shellTetVerts idx₁).2.2.2 = (shellTetVerts idx₁).1) hb₀
          have g1 := hNonnegIte ((shellTetVerts idx₁).2.2.2 = (shellTetVerts idx₁).2.1) hb₁
          have g2 := hNonnegIte ((shellTetVerts idx₁).2.2.2 = (shellTetVerts idx₁).2.2.1) hb₂
          linarith
      exact ⟨hCover, hUniqAll, hDisjInt⟩
    exact ⟨hS3_1, hS3_2⟩
  have hS4_S5_fn : Unit →
      (((∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ plTorusBdry r,
          ∃ (k j : Fin 4) (h : Fin 2) (b₀ b₁ b₂ : ℝ),
            0 ≤ b₀ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ b₀ + b₁ + b₂ = 1 ∧
            let vp := shellTriVerts k j h
            u = b₀ • shellVert r vp.1.1 vp.1.2 + b₁ • shellVert r vp.2.1.1 vp.2.1.2 +
                b₂ • shellVert r vp.2.2.1 vp.2.2.2) ∧
        (∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ (k j : Fin 4) (h : Fin 2) (b₀ b₁ b₂ : ℝ),
          0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → b₀ + b₁ + b₂ = 1 →
          let vp := shellTriVerts k j h
          let u := b₀ • shellVert r vp.1.1 vp.1.2 + b₁ • shellVert r vp.2.1.1 vp.2.1.2 +
                   b₂ • shellVert r vp.2.2.1 vp.2.2.2
          plTorusDist u = r ∧
          ∀ k' j' : Fin 4,
            shellLambda r u k' j' =
              if (k', j') = vp.1 then b₀
              else if (k', j') = vp.2.1 then b₁
              else if (k', j') = vp.2.2 then b₂
              else 0) ∧
        (∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ plTorusBdry r, modelBdryRescale r r u = u) ∧
        (∀ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₃ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ u ∈ plTorusBdry r₁,
            modelBdryRescale r₂ r₃ (modelBdryRescale r₁ r₂ u) = modelBdryRescale r₁ r₃ u) ∧
        (∀ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1,
          Set.MapsTo (modelBdryRescale r₁ r₂) (plTorusBdry r₁) (plTorusBdry r₂))) ∧
      ((∀ (k j : Fin 4) (h : Fin 2) (lam₀ lam₁ lam₂ : ℝ),
          0 ≤ lam₀ → 0 ≤ lam₁ → 0 ≤ lam₂ → lam₀ + lam₁ + lam₂ = 1 →
          let vp := shellTriVerts k j h
          let u := lam₀ • shellVert (1 / 2) vp.1.1 vp.1.2 + lam₁ • shellVert (1 / 2) vp.2.1.1 vp.2.1.2 +
                   lam₂ • shellVert (1 / 2) vp.2.2.1 vp.2.2.2
          (∀ k' j' : Fin 4,
            shellLambda (1 / 2) u k' j' =
              if (k', j') = vp.1 then lam₀
              else if (k', j') = vp.2.1 then lam₁
              else if (k', j') = vp.2.2 then lam₂
              else 0) →
          modelCollarPrismExt (u, 0) = u ∧
          modelCollarPrismExt (u, 1 / 2) = modelBdryRescale (1 / 2) (5 / 8) u ∧
          ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
            ∃ (m : Fin 3) (q₀ q₁ q₂ q₃ : ℝ),
              0 ≤ q₀ ∧ 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ 0 ≤ q₃ ∧ q₀ + q₁ + q₂ + q₃ = 1 ∧
              let idx : ShellIdx := (k, j, h, m)
              let T := shellTet (1 / 2) (5 / 8) idx
              let T_base := evalShellTet (fun vl => shellVert (1 / 2) vl.1.1 vl.1.2) idx
              modelCollarPrismExt (u, s) =
                q₀ • T.1 + q₁ • T.2.1 + q₂ • T.2.2.1 + q₃ • T.2.2.2 ∧
              q₀ • T_base.1 + q₁ • T_base.2.1 + q₂ • T_base.2.2.1 + q₃ • T_base.2.2.2 = u ∧
              (∑ k' : Fin 4, ∑ j' : Fin 4,
                ms96_baryWeight idx q₀ q₁ q₂ q₃ ((k', j'), ⟨1, by decide⟩)) = 2 * s) ∧
        (∀ (idx : ShellIdx) (q₀ q₁ q₂ q₃ : ℝ),
          0 ≤ q₀ → 0 ≤ q₁ → 0 ≤ q₂ → 0 ≤ q₃ → q₀ + q₁ + q₂ + q₃ = 1 →
          let (k, j, h, m) := idx
          let vp := shellTriVerts k j h
          let T := shellTet (1 / 2) (5 / 8) idx
          let T_base := evalShellTet (fun vl => shellVert (1 / 2) vl.1.1 vl.1.2) idx
          let w := q₀ • T.1 + q₁ • T.2.1 + q₂ • T.2.2.1 + q₃ • T.2.2.2
          let u := q₀ • T_base.1 + q₁ • T_base.2.1 + q₂ • T_base.2.2.1 + q₃ • T_base.2.2.2
          let s := (1 / 2 : ℝ) * (∑ k' : Fin 4, ∑ j' : Fin 4,
            ms96_baryWeight idx q₀ q₁ q₂ q₃ ((k', j'), ⟨1, by decide⟩))
          let z0 : Fin 2 := ⟨0, by decide⟩
          let z1 : Fin 2 := ⟨1, by decide⟩
          let lam₀ := ms96_baryWeight idx q₀ q₁ q₂ q₃ (vp.1, z0) +
                    ms96_baryWeight idx q₀ q₁ q₂ q₃ (vp.1, z1)
          let lam₁ := ms96_baryWeight idx q₀ q₁ q₂ q₃ (vp.2.1, z0) +
                    ms96_baryWeight idx q₀ q₁ q₂ q₃ (vp.2.1, z1)
          let lam₂ := ms96_baryWeight idx q₀ q₁ q₂ q₃ (vp.2.2, z0) +
                    ms96_baryWeight idx q₀ q₁ q₂ q₃ (vp.2.2, z1)
          0 ≤ lam₀ ∧ 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ lam₀ + lam₁ + lam₂ = 1 ∧
          u = lam₀ • shellVert (1 / 2) vp.1.1 vp.1.2 + lam₁ • shellVert (1 / 2) vp.2.1.1 vp.2.1.2 +
              lam₂ • shellVert (1 / 2) vp.2.2.1 vp.2.2.2 ∧
          ((∀ k' j' : Fin 4,
            shellLambda (1 / 2) u k' j' =
              if (k', j') = vp.1 then lam₀
              else if (k', j') = vp.2.1 then lam₁
              else if (k', j') = vp.2.2 then lam₂
              else 0) → modelCollarPrismExt (u, s) = w)))) := fun u_dummy => by
    clear u_dummy hS2_fn hS3_fn
    have hFin2 : ∀ x : Fin 2, x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by decide
    have hFin3 : ∀ x : Fin 3,
        x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by decide
    have hFin4 : ∀ x : Fin 4,
        x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨ x = ⟨3, by decide⟩ :=
      by decide
    have hFinMk2 : (⟨0, by decide⟩ : Fin 2) = 0 ∧ (⟨1, by decide⟩ : Fin 2) = 1 := ⟨rfl, rfl⟩
    have hFinMk3 : (⟨0, by decide⟩ : Fin 3) = 0 ∧ (⟨1, by decide⟩ : Fin 3) = 1 ∧
        (⟨2, by decide⟩ : Fin 3) = 2 := ⟨rfl, rfl, rfl⟩
    have hFinMk4 : (⟨0, by decide⟩ : Fin 4) = 0 ∧ (⟨1, by decide⟩ : Fin 4) = 1 ∧
        (⟨2, by decide⟩ : Fin 4) = 2 ∧ (⟨3, by decide⟩ : Fin 4) = 3 := ⟨rfl, rfl, rfl, rfl⟩
    have hSC2 : stdCorner2 0 = (1, -1) ∧ stdCorner2 1 = (1, 1) ∧
        stdCorner2 2 = (-1, 1) ∧ stdCorner2 3 = (-1, -1) := ⟨rfl, rfl, rfl, rfl⟩
    have hLS4 : lonSign4 0 = (1, 1) ∧ lonSign4 1 = (-1, 1) ∧
        lonSign4 2 = (-1, -1) ∧ lonSign4 3 = (1, -1) := ⟨rfl, rfl, rfl, rfl⟩
    have hNC4 : nextCornerIdx 0 = 1 ∧ nextCornerIdx 1 = 2 ∧
        nextCornerIdx 2 = 3 ∧ nextCornerIdx 3 = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have hPV4 : prevIdx4 0 = 3 ∧ prevIdx4 1 = 0 ∧
        prevIdx4 2 = 1 ∧ prevIdx4 3 = 2 := ⟨rfl, rfl, rfl, rfl⟩
    have hVal2 : (0 : Fin 2).val = 0 ∧ (1 : Fin 2).val = 1 := ⟨rfl, rfl⟩
    have hVal3 : (0 : Fin 3).val = 0 ∧ (1 : Fin 3).val = 1 ∧ (2 : Fin 3).val = 2 := ⟨rfl, rfl, rfl⟩
    have hVal4 : (0 : Fin 4).val = 0 ∧ (1 : Fin 4).val = 1 ∧
        (2 : Fin 4).val = 2 ∧ (3 : Fin 4).val = 3 := ⟨rfl, rfl, rfl, rfl⟩
    have hTri0 : ∀ k j : Fin 4,
        shellTriVerts k j 0 = ((k, j), (k, nextCornerIdx j), (nextCornerIdx k, nextCornerIdx j)) :=
      fun _ _ => rfl
    have hTri1 : ∀ k j : Fin 4,
        shellTriVerts k j 1 = ((k, j), (nextCornerIdx k, j), (nextCornerIdx k, nextCornerIdx j)) :=
      fun _ _ => rfl
    have hSV0 : ∀ (r : ℝ) (p : Fin 4),
        (shellVert r 0 p) 0 = 2 + r * (stdCorner2 p).1 ∧
        (shellVert r 0 p) 1 = 2 + r * (stdCorner2 p).1 ∧
        (shellVert r 0 p) 2 = r * (stdCorner2 p).2 :=
      fun _ _ => ⟨rfl, rfl, rfl⟩
    have hSV1 : ∀ (r : ℝ) (p : Fin 4),
        (shellVert r 1 p) 0 = -(2 + r * (stdCorner2 p).1) ∧
        (shellVert r 1 p) 1 = 2 + r * (stdCorner2 p).1 ∧
        (shellVert r 1 p) 2 = r * (stdCorner2 p).2 :=
      fun _ _ => ⟨rfl, rfl, rfl⟩
    have hCoordLin : ∀ (a b c : ℝ) (v₀ v₁ v₂ : R3) (i : Fin 3),
        (a • v₀ + b • v₁ + c • v₂) i = a * v₀ i + b * v₁ i + c * v₂ i :=
      fun _ _ _ _ _ _ _ => rfl
    have hNoChord : ∀ i : Fin 4,
        nextCornerIdx i ≠ i ∧
        nextCornerIdx (nextCornerIdx i) ≠ i ∧
        nextCornerIdx (nextCornerIdx i) ≠ nextCornerIdx i ∧
        prevIdx4 i ≠ i ∧
        prevIdx4 i ≠ nextCornerIdx i ∧
        prevIdx4 i ≠ nextCornerIdx (nextCornerIdx i) ∧
        prevIdx4 (nextCornerIdx i) = i ∧
        nextCornerIdx (prevIdx4 i) = i := by decide
    have hTriDist : ∀ (k j : Fin 4) (h : Fin 2),
        let vp := shellTriVerts k j h
        vp.1 ≠ vp.2.1 ∧ vp.1 ≠ vp.2.2 ∧ vp.2.1 ≠ vp.2.2 := by decide
    have hDelta2D : ∀ {E : Type} [AddCommGroup E] (v₀ : Fin 4 × Fin 4) (c : E),
        (∑ k : Fin 4, ∑ j : Fin 4, if (k, j) = v₀ then c else 0) = c := by
      intro E _ ⟨k₀, j₀⟩ c
      have h1 : ∀ k : Fin 4,
          (∑ j : Fin 4, if (k, j) = (k₀, j₀) then c else 0) =
            if k = k₀ then c else 0 := by
        intro k
        by_cases hk : k = k₀
        · subst hk; simp only [Prod.mk.injEq, true_and, ↓reduceIte, Fintype.sum_ite_eq']
        · simp only [Prod.mk.injEq, hk, false_and, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [h1, Fintype.sum_ite_eq']
    have hCollapse3 : ∀ {E : Type} [AddCommGroup E]
        (v₀ v₁ v₂ : Fin 4 × Fin 4)
        (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
        (g₀ g₁ g₂ : E),
        (∑ k : Fin 4, ∑ j : Fin 4,
          if (k, j) = v₀ then g₀
          else if (k, j) = v₁ then g₁
          else if (k, j) = v₂ then g₂
          else 0) = g₀ + g₁ + g₂ := by
      intro E _ v₀ v₁ v₂ h01 h02 h12 g₀ g₁ g₂
      have hSplit : ∀ k j : Fin 4,
          (if (k, j) = v₀ then g₀
           else if (k, j) = v₁ then g₁
           else if (k, j) = v₂ then g₂
           else 0) =
            (if (k, j) = v₀ then g₀ else 0) +
            (if (k, j) = v₁ then g₁ else 0) +
            (if (k, j) = v₂ then g₂ else 0) := by
        intro k j
        by_cases e0 : (k, j) = v₀
        · subst e0
          simp only [↓reduceIte, h01, h02, add_zero]
        · by_cases e1 : (k, j) = v₁
          · subst e1
            simp only [e0, ↓reduceIte, h12, zero_add, add_zero]
          · by_cases e2 : (k, j) = v₂
            · subst e2
              simp only [e0, e1, ↓reduceIte, zero_add]
            · simp only [e0, e1, e2, ↓reduceIte, add_zero]
      simp_rw [hSplit, Finset.sum_add_distrib]
      rw [hDelta2D v₀ g₀, hDelta2D v₁ g₁, hDelta2D v₂ g₂]
    have hRot1Right : ∀ u : R3, rotZ90 (ms96_rotZ90Inv u) = u := by
      intro u; ext i; rcases hFin3 i with rfl | rfl | rfl <;>
        simp [rotZ90, ms96_rotZ90Inv, BraidClosure.mkR3]
    have hRot1Left : ∀ u : R3, ms96_rotZ90Inv (rotZ90 u) = u := by
      intro u; ext i; rcases hFin3 i with rfl | rfl | rfl <;>
        simp [rotZ90, ms96_rotZ90Inv, BraidClosure.mkR3]
    have hRot1Lin : ∀ u y : R3, ∀ α β : ℝ, rotZ90 (α • u + β • y) = α • rotZ90 u + β • rotZ90 y := by
      intro u y α β; ext i; rcases hFin3 i with rfl | rfl | rfl <;>
        (simp [rotZ90, BraidClosure.mkR3]; try ring)
    have hRot1Dist : ∀ u : R3, plTorusDist (rotZ90 u) = plTorusDist u := by
      intro u; dsimp [plTorusDist]
      have h0 : (rotZ90 u) 0 = -u 1 := rfl
      have h1 : (rotZ90 u) 1 = u 0 := rfl
      have h2 : (rotZ90 u) 2 = u 2 := rfl
      rw [h0, h1, h2, abs_neg, max_comm (|u 1|) (|u 0|)]
    have hRotNRight : ∀ (n : ℕ) (u : R3), ((rotZ90)^[n]) (((ms96_rotZ90Inv)^[n]) u) = u := by
      intro n; induction n with
      | zero => intro u; rfl
      | succ k ih =>
        intro u; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, hRot1Right]
    have hRot1Lin3 : ∀ (a b c : ℝ) (u v w : R3),
        rotZ90 (a • u + b • v + c • w) = a • rotZ90 u + b • rotZ90 v + c • rotZ90 w := by
      intro a b c u v w; ext i
      rcases hFin3 i with rfl | rfl | rfl <;> (simp [rotZ90, BraidClosure.mkR3]; try ring)
    have hRotNLin3 : ∀ (n : ℕ) (a b c : ℝ) (u v w : R3),
        ((rotZ90)^[n]) (a • u + b • v + c • w) =
          a • ((rotZ90)^[n]) u + b • ((rotZ90)^[n]) v + c • ((rotZ90)^[n]) w := by
      intro n; induction n with
      | zero => intro a b c u v w; rfl
      | succ k ih =>
        intro a b c u v w
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hRot1Lin3]
    have hRotNDist : ∀ (n : ℕ) (u : R3), plTorusDist (((rotZ90)^[n]) u) = plTorusDist u := by
      intro n; induction n with
      | zero => intro u; rfl
      | succ k ih => intro u; rw [Function.iterate_succ_apply', hRot1Dist, ih]
    have hRot4 : ∀ u : R3, ((rotZ90)^[4]) u = u := by
      intro u; ext i; rcases hFin3 i with rfl | rfl | rfl <;>
        simp [Function.iterate_succ_apply', rotZ90, BraidClosure.mkR3]
    have hRotNextVert : ∀ (r : ℝ) (k j : Fin 4),
        rotZ90 (shellVert r k j) = shellVert r (nextCornerIdx k) j := by
      intro r k j
      rcases hFin4 k with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · change ((rotZ90)^[4]) _ = ((rotZ90)^[0]) _; rw [hRot4]; rfl
    have hMerRot : ∀ (r : ℝ) (u : R3) (j : Fin 4),
        shellMerMu r (rotZ90 u) j = shellMerMu r u j := by
      intro r u j
      dsimp [shellMerMu]
      have h0 : (rotZ90 u) 0 = -u 1 := rfl
      have h1 : (rotZ90 u) 1 = u 0 := rfl
      have h2 : (rotZ90 u) 2 = u 2 := rfl
      rw [h0, h1, h2, abs_neg, max_comm (|u 1|) (|u 0|)]
    have hRayRot : ∀ (u : R3) (k : Fin 4),
        shellRayVal (rotZ90 u) (nextCornerIdx k) = shellRayVal u k := by
      intro u k
      dsimp [shellRayVal]
      have h0 : (rotZ90 u) 0 = -u 1 := rfl
      have h1 : (rotZ90 u) 1 = u 0 := rfl
      rw [h0, h1, abs_neg, max_comm (|u 1|) (|u 0|)]
      let M := max (|u 0|) (|u 1|)
      rcases hFin4 k with rfl | rfl | rfl | rfl <;>
        (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                    hNC4.1, hNC4.2.1, hNC4.2.2.1, hNC4.2.2.2,
                    hLS4.1, hLS4.2.1, hLS4.2.2.1, hLS4.2.2.2];
         rw [min_comm];
         exact congr_arg (fun z => max (0 : ℝ) z / 2)
           (congr_arg₂ min (by ring) (by ring)))
    have hLamRot : ∀ (r : ℝ) (u : R3) (k j : Fin 4),
        shellLambda r (rotZ90 u) (nextCornerIdx k) j = shellLambda r u k j := by
      intro r u k j
      dsimp [shellLambda]
      have hp : prevIdx4 (nextCornerIdx k) = nextCornerIdx (prevIdx4 k) := by
        rw [(hNoChord k).2.2.2.2.2.2.1, (hNoChord k).2.2.2.2.2.2.2]
      rw [hp, hRayRot u (prevIdx4 k), hRayRot u (nextCornerIdx k), hRayRot u k,
          hMerRot, hMerRot, hMerRot]
    have hToNorth : ∀ u : R3, ∃ k : Fin 4,
        |(((ms96_rotZ90Inv)^[k.val]) u) 0| ≤ (((ms96_rotZ90Inv)^[k.val]) u) 1 := by
      intro u
      by_cases h01 : |u 0| ≤ |u 1|
      · rcases le_total 0 (u 1) with hu1 | hu1
        · refine ⟨0, ?_⟩
          simp only [hVal4.1, Function.iterate_zero, id_eq]
          rwa [abs_of_nonneg hu1] at h01
        · refine ⟨2, ?_⟩
          simp [hVal4.2.2.1, Function.iterate_succ_apply', ms96_rotZ90Inv, BraidClosure.mkR3]
          rwa [abs_of_nonpos hu1] at h01
      · have h10 : |u 1| ≤ |u 0| := le_of_not_ge h01
        rcases le_total 0 (u 0) with hu0 | hu0
        · refine ⟨3, ?_⟩
          simp [hVal4.2.2.2, Function.iterate_succ_apply', ms96_rotZ90Inv, BraidClosure.mkR3]
          rwa [abs_of_nonneg hu0] at h10
        · refine ⟨1, ?_⟩
          simp [hVal4.2.1, Function.iterate_succ_apply', ms96_rotZ90Inv, BraidClosure.mkR3]
          rwa [abs_of_nonpos hu0] at h10
    have hS4_1 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ plTorusBdry r,
        ∃ (k j : Fin 4) (h : Fin 2) (b₀ b₁ b₂ : ℝ),
          0 ≤ b₀ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ b₀ + b₁ + b₂ = 1 ∧
          let vp := shellTriVerts k j h
          u = b₀ • shellVert r vp.1.1 vp.1.2 + b₁ • shellVert r vp.2.1.1 vp.2.1.2 +
              b₂ • shellVert r vp.2.2.1 vp.2.2.2 := by
      intro r ⟨hr0, hr1⟩ u hu
      have hr_ne : r ≠ 0 := ne_of_gt hr0
      obtain ⟨k, hkNorth⟩ := hToNorth u
      let q : R3 := ((ms96_rotZ90Inv)^[k.val]) u
      have hq_abs : |q 0| ≤ q 1 := hkNorth
      have hq_nonneg : 0 ≤ q 1 := le_trans (abs_nonneg _) hq_abs
      have hq_max : max (|q 0|) (|q 1|) = q 1 := by
        rw [abs_of_nonneg hq_nonneg]
        exact max_eq_right hq_abs
      have hq_dist : plTorusDist q = r := by
        have hu_eq : u = ((rotZ90)^[k.val]) q := (hRotNRight k.val u).symm
        have hd : plTorusDist u = r := hu
        rwa [hu_eq, hRotNDist] at hd
      let w₁ : ℝ := q 1 - 2
      let w₂ : ℝ := q 2
      have hw_max : max (|w₁|) (|w₂|) = r := by
        dsimp [plTorusDist] at hq_dist
        rwa [hq_max] at hq_dist
      have hw1_le : |w₁| ≤ r := by rw [← hw_max]; exact le_max_left _ _
      have hw2_le : |w₂| ≤ r := by rw [← hw_max]; exact le_max_right _ _
      obtain ⟨a1, b1⟩ := abs_le.mp hw1_le
      obtain ⟨a2, b2⟩ := abs_le.mp hw2_le
      have hMerDecomp : ∃ (j : Fin 4) (μ_j μ_j1 : ℝ),
          0 ≤ μ_j ∧ 0 ≤ μ_j1 ∧ μ_j + μ_j1 = 1 ∧
          w₁ = r * ((stdCorner2 j).1 * μ_j + (stdCorner2 (nextCornerIdx j)).1 * μ_j1) ∧
          w₂ = r * ((stdCorner2 j).2 * μ_j + (stdCorner2 (nextCornerIdx j)).2 * μ_j1) := by
        rcases max_choice (|w₁|) (|w₂|) with hm1 | hm2
        · rw [hm1] at hw_max
          rcases le_total 0 w₁ with hw1p | hw1n
          · have hw1_eq : w₁ = r := by rwa [abs_of_nonneg hw1p] at hw_max
            refine ⟨0, (r - w₂) / (2 * r), (r + w₂) / (2 * r),
              div_nonneg (by linarith) (by linarith),
              div_nonneg (by linarith) (by linarith),
              by field_simp [hr_ne]; ring, ?_, ?_⟩
            · simp only [hNC4.1, hSC2.1, hSC2.2.1]; rw [hw1_eq]; field_simp [hr_ne]; ring
            · simp only [hNC4.1, hSC2.1, hSC2.2.1]; field_simp [hr_ne]; ring
          · have hw1_eq : w₁ = -r := by
              have := hw_max; rw [abs_of_nonpos hw1n] at this; linarith
            refine ⟨2, (r + w₂) / (2 * r), (r - w₂) / (2 * r),
              div_nonneg (by linarith) (by linarith),
              div_nonneg (by linarith) (by linarith),
              by field_simp [hr_ne]; ring, ?_, ?_⟩
            · simp only [hNC4.2.2.1, hSC2.2.2.1, hSC2.2.2.2]; rw [hw1_eq]; field_simp [hr_ne]; ring
            · simp only [hNC4.2.2.1, hSC2.2.2.1, hSC2.2.2.2]; field_simp [hr_ne]; ring
        · rw [hm2] at hw_max
          rcases le_total 0 w₂ with hw2p | hw2n
          · have hw2_eq : w₂ = r := by rwa [abs_of_nonneg hw2p] at hw_max
            refine ⟨1, (r + w₁) / (2 * r), (r - w₁) / (2 * r),
              div_nonneg (by linarith) (by linarith),
              div_nonneg (by linarith) (by linarith),
              by field_simp [hr_ne]; ring, ?_, ?_⟩
            · simp only [hNC4.2.1, hSC2.2.1, hSC2.2.2.1]; field_simp [hr_ne]; ring
            · simp only [hNC4.2.1, hSC2.2.1, hSC2.2.2.1]; rw [hw2_eq]; field_simp [hr_ne]; ring
          · have hw2_eq : w₂ = -r := by
              have := hw_max; rw [abs_of_nonpos hw2n] at this; linarith
            refine ⟨3, (r - w₁) / (2 * r), (r + w₁) / (2 * r),
              div_nonneg (by linarith) (by linarith),
              div_nonneg (by linarith) (by linarith),
              by field_simp [hr_ne]; ring, ?_, ?_⟩
            · simp only [hNC4.2.2.2, hSC2.2.2.2, hSC2.1]; field_simp [hr_ne]; ring
            · simp only [hNC4.2.2.2, hSC2.2.2.2, hSC2.1]; rw [hw2_eq]; field_simp [hr_ne]; ring
      obtain ⟨j, μ_j, μ_j1, hμ0, hμ1, hμsum, hw1_eq, hw2_eq⟩ := hMerDecomp
      let j1 := nextCornerIdx j
      let M_j := 2 + r * (stdCorner2 j).1
      let M_j1 := 2 + r * (stdCorner2 j1).1
      have hMj_pos : 0 < M_j := by
        dsimp only [M_j]
        rcases hFin4 j with rfl | rfl | rfl | rfl <;>
          (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                      hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
      have hMj1_pos : 0 < M_j1 := by
        dsimp only [M_j1, j1]
        rcases hFin4 j with rfl | rfl | rfl | rfl <;>
          (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                      hNC4.1, hNC4.2.1, hNC4.2.2.1, hNC4.2.2.2,
                      hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
      have hq1_eq : q 1 = M_j * μ_j + M_j1 * μ_j1 := by
        have hw : q 1 - 2 = w₁ := rfl
        dsimp [M_j, M_j1, j1]
        linarith [hw1_eq]
      let L₁ : ℝ := (q 1 - q 0) / 2
      obtain ⟨q0_lo, q0_hi⟩ := abs_le.mp hq_abs
      have hL1_lo : 0 ≤ L₁ := by dsimp [L₁]; linarith
      have hL1_hi : L₁ ≤ q 1 := by dsimp [L₁]; linarith
      have hRotTri : ∀ (h : Fin 2) (b₀ b₁ b₂ : ℝ),
          q = b₀ • shellVert r (shellTriVerts 0 j h).1.1 (shellTriVerts 0 j h).1.2 +
              b₁ • shellVert r (shellTriVerts 0 j h).2.1.1 (shellTriVerts 0 j h).2.1.2 +
              b₂ • shellVert r (shellTriVerts 0 j h).2.2.1 (shellTriVerts 0 j h).2.2.2 →
          u = b₀ • shellVert r (shellTriVerts k j h).1.1 (shellTriVerts k j h).1.2 +
              b₁ • shellVert r (shellTriVerts k j h).2.1.1 (shellTriVerts k j h).2.1.2 +
              b₂ • shellVert r (shellTriVerts k j h).2.2.1 (shellTriVerts k j h).2.2.2 := by
        intro h b₀ b₁ b₂ hqEq
        have hu_eq : u = ((rotZ90)^[k.val]) q := (hRotNRight k.val u).symm
        have hVert0 : ∀ p : Fin 4,
            ((rotZ90)^[k.val]) (shellVert r 0 p) = shellVert r k p := fun _ => rfl
        have hVert1 : ∀ p : Fin 4,
            ((rotZ90)^[k.val]) (shellVert r 1 p) = shellVert r (nextCornerIdx k) p := by
          intro p
          rcases hFin4 k with rfl | rfl | rfl | rfl
          · rfl
          · rfl
          · rfl
          · change ((rotZ90)^[3]) (rotZ90 _) = ((rotZ90)^[0]) _
            rw [← Function.iterate_succ_apply rotZ90 3, hRot4]; rfl
        rw [hu_eq, hqEq, hRotNLin3]
        rcases hFin2 h with rfl | rfl
        · rw [hFinMk2.1, hTri0 0 j, hTri0 k j, hNC4.1]
          simp only [hVert0, hVert1]
        · rw [hFinMk2.2, hTri1 0 j, hTri1 k j, hNC4.1]
          simp only [hVert0, hVert1]
      by_cases hSplit : L₁ ≤ M_j1 * μ_j1
      · let b₂ : ℝ := L₁ / M_j1
        let b₁ : ℝ := μ_j1 - b₂
        let b₀ : ℝ := μ_j
        have hb₂0 : 0 ≤ b₂ := div_nonneg hL1_lo (le_of_lt hMj1_pos)
        have hb₁0 : 0 ≤ b₁ := by
          dsimp [b₁, b₂]
          rw [sub_nonneg, div_le_iff₀ hMj1_pos]
          linarith
        refine ⟨k, j, 0, b₀, b₁, b₂, hμ0, hb₁0, hb₂0, by dsimp [b₀, b₁, b₂]; linarith, ?_⟩
        apply hRotTri 0 b₀ b₁ b₂
        rw [hTri0 0 j, hNC4.1]; dsimp only
        ext i
        rw [hCoordLin]
        have hM1_ne : M_j1 ≠ 0 := ne_of_gt hMj1_pos
        rcases hFin3 i with rfl | rfl | rfl
        · rw [hFinMk3.1]; change q 0 = _
          rw [(hSV0 r j).1, (hSV0 r (nextCornerIdx j)).1, (hSV1 r (nextCornerIdx j)).1]
          have hmul : L₁ / M_j1 * M_j1 = L₁ := div_mul_cancel₀ L₁ hM1_ne
          dsimp [b₀, b₁, b₂, L₁, M_j, M_j1, j1] at hmul ⊢
          linarith [hq1_eq]
        · rw [hFinMk3.2.1]; change q 1 = _
          rw [(hSV0 r j).2.1, (hSV0 r (nextCornerIdx j)).2.1, (hSV1 r (nextCornerIdx j)).2.1]
          dsimp [b₀, b₁, b₂, M_j, M_j1, j1]
          linarith [hq1_eq]
        · rw [hFinMk3.2.2]; change w₂ = _
          rw [(hSV0 r j).2.2, (hSV0 r (nextCornerIdx j)).2.2, (hSV1 r (nextCornerIdx j)).2.2]
          dsimp [b₀, b₁, b₂]
          linarith [hw2_eq]
      · have hGt : M_j1 * μ_j1 < L₁ := not_le.mp hSplit
        let b₂ : ℝ := μ_j1
        let b₁ : ℝ := (L₁ - M_j1 * μ_j1) / M_j
        let b₀ : ℝ := μ_j - b₁
        have hb₁0 : 0 ≤ b₁ := div_nonneg (by linarith) (le_of_lt hMj_pos)
        have hb₀0 : 0 ≤ b₀ := by
          dsimp [b₀, b₁]
          rw [sub_nonneg, div_le_iff₀ hMj_pos]
          linarith [hq1_eq, hL1_hi]
        refine ⟨k, j, 1, b₀, b₁, b₂, hb₀0, hb₁0, hμ1, by dsimp [b₀, b₁, b₂]; linarith, ?_⟩
        apply hRotTri 1 b₀ b₁ b₂
        rw [hTri1 0 j, hNC4.1]; dsimp only
        ext i
        rw [hCoordLin]
        have hM_ne : M_j ≠ 0 := ne_of_gt hMj_pos
        rcases hFin3 i with rfl | rfl | rfl
        · rw [hFinMk3.1]; change q 0 = _
          rw [(hSV0 r j).1, (hSV1 r j).1, (hSV1 r (nextCornerIdx j)).1]
          have hmul : b₁ * M_j = L₁ - M_j1 * μ_j1 := div_mul_cancel₀ _ hM_ne
          have hL1_def : 2 * L₁ = q 1 - q 0 := by dsimp [L₁]; ring
          dsimp [b₀, b₂, M_j, M_j1, j1] at hmul ⊢
          linarith [hq1_eq, hmul, hL1_def]
        · rw [hFinMk3.2.1]; change q 1 = _
          rw [(hSV0 r j).2.1, (hSV1 r j).2.1, (hSV1 r (nextCornerIdx j)).2.1]
          dsimp [b₀, b₂, M_j, M_j1, j1]
          linarith [hq1_eq]
        · rw [hFinMk3.2.2]; change w₂ = _
          rw [(hSV0 r j).2.2, (hSV1 r j).2.2, (hSV1 r (nextCornerIdx j)).2.2]
          dsimp [b₀, b₂]
          linarith [hw2_eq]
    have hEvalK0 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ (j : Fin 4) (h : Fin 2) (b₀ b₁ b₂ : ℝ),
        0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → b₀ + b₁ + b₂ = 1 →
        let vp := shellTriVerts 0 j h
        let u := b₀ • shellVert r vp.1.1 vp.1.2 + b₁ • shellVert r vp.2.1.1 vp.2.1.2 +
                 b₂ • shellVert r vp.2.2.1 vp.2.2.2
        plTorusDist u = r ∧
        ∀ k' j' : Fin 4,
          shellLambda r u k' j' =
            if (k', j') = vp.1 then b₀
            else if (k', j') = vp.2.1 then b₁
            else if (k', j') = vp.2.2 then b₂
            else 0 := by
      intro r ⟨hr0, hr1⟩ j h b₀ b₁ b₂ hb₀ hb₁ hb₂ hbsum
      have hr_ne : r ≠ 0 := ne_of_gt hr0
      have h2r_pos : 0 < 2 * r := by linarith
      have h2r_ne : 2 * r ≠ 0 := ne_of_gt h2r_pos
      let j1 := nextCornerIdx j
      let j2 := nextCornerIdx j1
      let jm1 := prevIdx4 j
      let M_j := 2 + r * (stdCorner2 j).1
      let M_j1 := 2 + r * (stdCorner2 j1).1
      have hMj_pos : 0 < M_j := by
        dsimp only [M_j]
        rcases hFin4 j with rfl | rfl | rfl | rfl <;>
          (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                      hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
      have hMj1_pos : 0 < M_j1 := by
        dsimp only [M_j1, j1]
        rcases hFin4 j with rfl | rfl | rfl | rfl <;>
          (simp only [hFinMk4.1, hFinMk4.2.1, hFinMk4.2.2.1, hFinMk4.2.2.2,
                      hNC4.1, hNC4.2.1, hNC4.2.2.1, hNC4.2.2.2,
                      hSC2.1, hSC2.2.1, hSC2.2.2.1, hSC2.2.2.2]; linarith)
      have hMj_ne : M_j ≠ 0 := ne_of_gt hMj_pos
      have hMj1_ne : M_j1 ≠ 0 := ne_of_gt hMj1_pos
      let μ_j : ℝ := if h.val = 0 then b₀ else b₀ + b₁
      let μ_j1 : ℝ := if h.val = 0 then b₁ + b₂ else b₂
      have hμ0 : 0 ≤ μ_j := by rcases hFin2 h with rfl | rfl <;> (dsimp [μ_j]; linarith)
      have hμ1 : 0 ≤ μ_j1 := by rcases hFin2 h with rfl | rfl <;> (dsimp [μ_j1]; linarith)
      have hμsum : μ_j + μ_j1 = 1 := by rcases hFin2 h with rfl | rfl <;> (dsimp [μ_j, μ_j1]; linarith)
      let vpair := shellTriVerts 0 j h
      let u : R3 := b₀ • shellVert r vpair.1.1 vpair.1.2 +
                    b₁ • shellVert r vpair.2.1.1 vpair.2.1.2 +
                    b₂ • shellVert r vpair.2.2.1 vpair.2.2.2
      change plTorusDist u = r ∧ ∀ k' j' : Fin 4,
        shellLambda r u k' j' =
          if (k', j') = vpair.1 then b₀
          else if (k', j') = vpair.2.1 then b₁
          else if (k', j') = vpair.2.2 then b₂
          else 0
      have hu_coords0 : h = ⟨0, by decide⟩ →
          u 0 = b₀ * M_j + b₁ * M_j1 - b₂ * M_j1 ∧
          u 1 = b₀ * M_j + b₁ * M_j1 + b₂ * M_j1 ∧
          u 2 = r * ((stdCorner2 j).2 * b₀ + (stdCorner2 j1).2 * (b₁ + b₂)) := by
        rintro rfl
        dsimp only [u, vpair]
        rw [hFinMk2.1, hTri0 0 j, hNC4.1]
        refine ⟨?_, ?_, ?_⟩
        · rw [hCoordLin, (hSV0 r j).1, (hSV0 r (nextCornerIdx j)).1, (hSV1 r (nextCornerIdx j)).1]
          dsimp only [M_j, M_j1, j1]; ring
        · rw [hCoordLin, (hSV0 r j).2.1, (hSV0 r (nextCornerIdx j)).2.1, (hSV1 r (nextCornerIdx j)).2.1]
        · rw [hCoordLin, (hSV0 r j).2.2, (hSV0 r (nextCornerIdx j)).2.2, (hSV1 r (nextCornerIdx j)).2.2]
          dsimp only [j1]; ring
      have hu_coords1 : h = ⟨1, by decide⟩ →
          u 0 = b₀ * M_j - b₁ * M_j - b₂ * M_j1 ∧
          u 1 = b₀ * M_j + b₁ * M_j + b₂ * M_j1 ∧
          u 2 = r * ((stdCorner2 j).2 * (b₀ + b₁) + (stdCorner2 j1).2 * b₂) := by
        rintro rfl
        dsimp only [u, vpair]
        rw [hFinMk2.2, hTri1 0 j, hNC4.1]
        refine ⟨?_, ?_, ?_⟩
        · rw [hCoordLin, (hSV0 r j).1, (hSV1 r j).1, (hSV1 r (nextCornerIdx j)).1]
          dsimp only [M_j, M_j1, j1]; ring
        · rw [hCoordLin, (hSV0 r j).2.1, (hSV1 r j).2.1, (hSV1 r (nextCornerIdx j)).2.1]
        · rw [hCoordLin, (hSV0 r j).2.2, (hSV1 r j).2.2, (hSV1 r (nextCornerIdx j)).2.2]
          dsimp only [j1]; ring
      have hMb0 : 0 ≤ M_j * b₀ ∧ 0 ≤ b₀ * M_j :=
        ⟨mul_nonneg (le_of_lt hMj_pos) hb₀, mul_nonneg hb₀ (le_of_lt hMj_pos)⟩
      have hMb1 : 0 ≤ M_j * b₁ ∧ 0 ≤ b₁ * M_j :=
        ⟨mul_nonneg (le_of_lt hMj_pos) hb₁, mul_nonneg hb₁ (le_of_lt hMj_pos)⟩
      have hM1b1 : 0 ≤ M_j1 * b₁ ∧ 0 ≤ b₁ * M_j1 :=
        ⟨mul_nonneg (le_of_lt hMj1_pos) hb₁, mul_nonneg hb₁ (le_of_lt hMj1_pos)⟩
      have hM1b2 : 0 ≤ M_j1 * b₂ ∧ 0 ≤ b₂ * M_j1 :=
        ⟨mul_nonneg (le_of_lt hMj1_pos) hb₂, mul_nonneg hb₂ (le_of_lt hMj1_pos)⟩
      have hu1 : u 1 = M_j * μ_j + M_j1 * μ_j1 := by
        rcases hFin2 h with rfl | rfl
        · rw [(hu_coords0 rfl).2.1]; dsimp [μ_j, μ_j1]; ring
        · rw [(hu_coords1 rfl).2.1]; dsimp [μ_j, μ_j1]; ring
      have hu2 : u 2 = r * ((stdCorner2 j).2 * μ_j + (stdCorner2 j1).2 * μ_j1) := by
        rcases hFin2 h with rfl | rfl
        · rw [(hu_coords0 rfl).2.2]; dsimp [μ_j, μ_j1]
        · rw [(hu_coords1 rfl).2.2]; dsimp [μ_j, μ_j1]
      have hu0_abs : |u 0| ≤ u 1 := by
        rw [abs_le]
        rcases hFin2 h with rfl | rfl
        · rw [(hu_coords0 rfl).1, (hu_coords0 rfl).2.1]
          exact ⟨by linarith [hMb0.2, hM1b1.2, hM1b2.2], by linarith [hMb0.2, hM1b1.2, hM1b2.2]⟩
        · rw [(hu_coords1 rfl).1, (hu_coords1 rfl).2.1]
          exact ⟨by linarith [hMb0.2, hMb1.2, hM1b2.2], by linarith [hMb0.2, hMb1.2, hM1b2.2]⟩
      have hu1_pos : 0 < u 1 := by
        rw [hu1]
        have p1 : 0 ≤ M_j * μ_j := mul_nonneg (le_of_lt hMj_pos) hμ0
        have p2 : 0 ≤ M_j1 * μ_j1 := mul_nonneg (le_of_lt hMj1_pos) hμ1
        rcases lt_or_eq_of_le hμ0 with hp | h0
        · linarith [mul_pos hMj_pos hp]
        · have hp1 : 0 < μ_j1 := by linarith [hμsum]
          linarith [mul_pos hMj1_pos hp1]
      have hu_max : max (|u 0|) (|u 1|) = u 1 := by
        rw [abs_of_pos hu1_pos]; exact max_eq_right hu0_abs
      have hw1 : max (|u 0|) (|u 1|) - 2 =
          r * ((stdCorner2 j).1 * μ_j + (stdCorner2 j1).1 * μ_j1) := by
        rw [hu_max, hu1]; dsimp [M_j, M_j1]
        linarith [hμsum]
      have hMerAll : plTorusDist u = r ∧
          shellMerMu r u j = μ_j ∧
          shellMerMu r u j1 = μ_j1 ∧
          shellMerMu r u j2 = 0 ∧
          shellMerMu r u jm1 = 0 := by
        have hDistEq : plTorusDist u = max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) := rfl
        have hμ1_sub : μ_j1 = 1 - μ_j := by linarith [hμsum]
        have h2rμ0_ge : 0 ≤ 2 * r * μ_j := mul_nonneg (le_of_lt h2r_pos) hμ0
        have h2rμ1_ge : 0 ≤ 2 * r * μ_j1 := mul_nonneg (le_of_lt h2r_pos) hμ1
        have h2rμ0_le : 2 * r * μ_j ≤ 2 * r := by
          have hle1 : μ_j ≤ 1 := by linarith [hμsum, hμ1]
          calc 2 * r * μ_j ≤ 2 * r * 1 := mul_le_mul_of_nonneg_left hle1 (le_of_lt h2r_pos)
            _ = 2 * r := mul_one _
        have h2rμ1_le : 2 * r * μ_j1 ≤ 2 * r := by
          have hle1 : μ_j1 ≤ 1 := by linarith [hμsum, hμ0]
          calc 2 * r * μ_j1 ≤ 2 * r * 1 := mul_le_mul_of_nonneg_left hle1 (le_of_lt h2r_pos)
            _ = 2 * r := mul_one _
        have hr_diff_abs1 : |r * (μ_j1 - μ_j)| ≤ r := by
          have habs : |μ_j1 - μ_j| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hμsum, hμ0, hμ1], by linarith [hμsum, hμ0, hμ1]⟩
          calc |r * (μ_j1 - μ_j)| = r * |μ_j1 - μ_j| := by rw [abs_mul, abs_of_pos hr0]
            _ ≤ r * 1 := mul_le_mul_of_nonneg_left habs (le_of_lt hr0)
            _ = r := mul_one _
        have hr_diff_abs0 : |r * (μ_j - μ_j1)| ≤ r := by
          have habs : |μ_j - μ_j1| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hμsum, hμ0, hμ1], by linarith [hμsum, hμ0, hμ1]⟩
          calc |r * (μ_j - μ_j1)| = r * |μ_j - μ_j1| := by rw [abs_mul, abs_of_pos hr0]
            _ ≤ r * 1 := mul_le_mul_of_nonneg_left habs (le_of_lt hr0)
            _ = r := mul_one _
        rcases hFin4 j with rfl | rfl | rfl | rfl
        · have hw1' : max (|u 0|) (|u 1|) - 2 = r := by
            rw [hw1]; simp only [j1, hFinMk4.1, hNC4.1, hSC2.1, hSC2.2.1]; rw [hμ1_sub]; ring
          have hw2' : u 2 = r * (μ_j1 - μ_j) := by
            rw [hu2]; simp only [j1, hFinMk4.1, hNC4.1, hSC2.1, hSC2.2.1]; ring
          have hw2_abs : |u 2| ≤ r := by rw [hw2']; exact hr_diff_abs1
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hDistEq, hw1', abs_of_pos hr0]; exact max_eq_left hw2_abs
          · dsimp only [shellMerMu]; rw [hw1', hw2']; simp only [hFinMk4.1, hSC2.1]
            have h1 : r + 1 * r = 2 * r := by ring
            have h2 : r + -1 * (r * (μ_j1 - μ_j)) = 2 * r * μ_j := by rw [hμ1_sub]; ring
            rw [h1, h2, min_eq_right h2rμ0_le, max_eq_right h2rμ0_ge]; field_simp [hr_ne]
          · dsimp only [shellMerMu]; rw [hw1', hw2']; simp only [j1, hFinMk4.1, hNC4.1, hSC2.2.1]
            have h1 : r + 1 * r = 2 * r := by ring
            have h2 : r + 1 * (r * (μ_j1 - μ_j)) = 2 * r * μ_j1 := by rw [hμ1_sub]; ring
            rw [h1, h2, min_eq_right h2rμ1_le, max_eq_right h2rμ1_ge]; field_simp [hr_ne]
          · dsimp only [shellMerMu]; rw [hw1']; simp only [j2, j1, hFinMk4.1, hNC4.1, hNC4.2.1, hSC2.2.2.1]
            have h0 : r + -1 * r = 0 := by ring
            rw [h0, max_eq_left (min_le_left 0 _), zero_div]
          · dsimp only [shellMerMu]; rw [hw1']; simp only [jm1, hFinMk4.1, hPV4.1, hSC2.2.2.2]
            have h0 : r + -1 * r = 0 := by ring
            rw [h0, max_eq_left (min_le_left 0 _), zero_div]
        · have hw1' : max (|u 0|) (|u 1|) - 2 = r * (μ_j - μ_j1) := by
            rw [hw1]; simp only [j1, hFinMk4.2.1, hNC4.2.1, hSC2.2.1, hSC2.2.2.1]; ring
          have hw2' : u 2 = r := by
            rw [hu2]; simp only [j1, hFinMk4.2.1, hNC4.2.1, hSC2.2.1, hSC2.2.2.1]; rw [hμ1_sub]; ring
          have hw1_abs : |max (|u 0|) (|u 1|) - 2| ≤ r := by rw [hw1']; exact hr_diff_abs0
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hDistEq, hw2', abs_of_pos hr0]; exact max_eq_right hw1_abs
          · dsimp only [shellMerMu]; rw [hw1', hw2']; simp only [hFinMk4.2.1, hSC2.2.1]
            have h1 : r + 1 * (r * (μ_j - μ_j1)) = 2 * r * μ_j := by rw [hμ1_sub]; ring
            have h2 : r + 1 * r = 2 * r := by ring
            rw [h1, h2, min_eq_left h2rμ0_le, max_eq_right h2rμ0_ge]; field_simp [hr_ne]
          · dsimp only [shellMerMu]; rw [hw1', hw2']; simp only [j1, hFinMk4.2.1, hNC4.2.1, hSC2.2.2.1]
            have h1 : r + -1 * (r * (μ_j - μ_j1)) = 2 * r * μ_j1 := by rw [hμ1_sub]; ring
            have h2 : r + 1 * r = 2 * r := by ring
            rw [h1, h2, min_eq_left h2rμ1_le, max_eq_right h2rμ1_ge]; field_simp [hr_ne]
          · dsimp only [shellMerMu]; rw [hw2']; simp only [j2, j1, hFinMk4.2.1, hNC4.2.1, hNC4.2.2.1, hSC2.2.2.2]
            have h0 : r + -1 * r = 0 := by ring
            rw [h0, max_eq_left (min_le_right _ 0), zero_div]
          · dsimp only [shellMerMu]; rw [hw2']; simp only [jm1, hFinMk4.2.1, hPV4.2.1, hSC2.1]
            have h0 : r + -1 * r = 0 := by ring
            rw [h0, max_eq_left (min_le_right _ 0), zero_div]
        · have hw1' : max (|u 0|) (|u 1|) - 2 = -r := by
            rw [hw1]; simp only [j1, hFinMk4.2.2.1, hNC4.2.2.1, hSC2.2.2.1, hSC2.2.2.2]; rw [hμ1_sub]; ring
          have hw2' : u 2 = r * (μ_j - μ_j1) := by
            rw [hu2]; simp only [j1, hFinMk4.2.2.1, hNC4.2.2.1, hSC2.2.2.1, hSC2.2.2.2]; ring
          have hw2_abs : |u 2| ≤ r := by rw [hw2']; exact hr_diff_abs0
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hDistEq, hw1', abs_neg, abs_of_pos hr0]; exact max_eq_left hw2_abs
          · dsimp only [shellMerMu]; rw [hw1', hw2']; simp only [hFinMk4.2.2.1, hSC2.2.2.1]
            have h1 : r + -1 * (-r) = 2 * r := by ring
            have h2 : r + 1 * (r * (μ_j - μ_j1)) = 2 * r * μ_j := by rw [hμ1_sub]; ring
            rw [h1, h2, min_eq_right h2rμ0_le, max_eq_right h2rμ0_ge]; field_simp [hr_ne]
          · dsimp only [shellMerMu]; rw [hw1', hw2']; simp only [j1, hFinMk4.2.2.1, hNC4.2.2.1, hSC2.2.2.2]
            have h1 : r + -1 * (-r) = 2 * r := by ring
            have h2 : r + -1 * (r * (μ_j - μ_j1)) = 2 * r * μ_j1 := by rw [hμ1_sub]; ring
            rw [h1, h2, min_eq_right h2rμ1_le, max_eq_right h2rμ1_ge]; field_simp [hr_ne]
          · dsimp only [shellMerMu]; rw [hw1']; simp only [j2, j1, hFinMk4.2.2.1, hNC4.2.2.1, hNC4.2.2.2, hSC2.1]
            have h0 : r + 1 * (-r) = 0 := by ring
            rw [h0, max_eq_left (min_le_left 0 _), zero_div]
          · dsimp only [shellMerMu]; rw [hw1']; simp only [jm1, hFinMk4.2.2.1, hPV4.2.2.1, hSC2.2.1]
            have h0 : r + 1 * (-r) = 0 := by ring
            rw [h0, max_eq_left (min_le_left 0 _), zero_div]
        · have hw1' : max (|u 0|) (|u 1|) - 2 = r * (μ_j1 - μ_j) := by
            rw [hw1]; simp only [j1, hFinMk4.2.2.2, hNC4.2.2.2, hSC2.2.2.2, hSC2.1]; ring
          have hw2' : u 2 = -r := by
            rw [hu2]; simp only [j1, hFinMk4.2.2.2, hNC4.2.2.2, hSC2.2.2.2, hSC2.1]; rw [hμ1_sub]; ring
          have hw1_abs : |max (|u 0|) (|u 1|) - 2| ≤ r := by rw [hw1']; exact hr_diff_abs1
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hDistEq, hw2', abs_neg, abs_of_pos hr0]; exact max_eq_right hw1_abs
          · dsimp only [shellMerMu]; rw [hw1', hw2']; simp only [hFinMk4.2.2.2, hSC2.2.2.2]
            have h1 : r + -1 * (r * (μ_j1 - μ_j)) = 2 * r * μ_j := by rw [hμ1_sub]; ring
            have h2 : r + -1 * (-r) = 2 * r := by ring
            rw [h1, h2, min_eq_left h2rμ0_le, max_eq_right h2rμ0_ge]; field_simp [hr_ne]
          · dsimp only [shellMerMu]; rw [hw1', hw2']; simp only [j1, hFinMk4.2.2.2, hNC4.2.2.2, hSC2.1]
            have h1 : r + 1 * (r * (μ_j1 - μ_j)) = 2 * r * μ_j1 := by rw [hμ1_sub]; ring
            have h2 : r + -1 * (-r) = 2 * r := by ring
            rw [h1, h2, min_eq_left h2rμ1_le, max_eq_right h2rμ1_ge]; field_simp [hr_ne]
          · dsimp only [shellMerMu]; rw [hw2']; simp only [j2, j1, hFinMk4.2.2.2, hNC4.2.2.2, hNC4.1, hSC2.2.1]
            have h0 : r + 1 * (-r) = 0 := by ring
            rw [h0, max_eq_left (min_le_right _ 0), zero_div]
          · dsimp only [shellMerMu]; rw [hw2']; simp only [jm1, hFinMk4.2.2.2, hPV4.2.2.2, hSC2.2.2.1]
            have h0 : r + 1 * (-r) = 0 := by ring
            rw [h0, max_eq_left (min_le_right _ 0), zero_div]
      obtain ⟨hu0_lo, hu0_hi⟩ := abs_le.mp hu0_abs
      have hRay0 : shellRayVal u 0 = (u 1 + u 0) / 2 := by
        dsimp only [shellRayVal]; simp only [hLS4.1]; rw [hu_max]
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        ring
      have hRay1 : shellRayVal u 1 = (u 1 - u 0) / 2 := by
        dsimp only [shellRayVal]; simp only [hLS4.2.1]; rw [hu_max]
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        ring
      have hRay2 : shellRayVal u 2 = 0 := by
        dsimp only [shellRayVal]; simp only [hLS4.2.2.1]; rw [hu_max]
        have h0 : u 1 + -1 * u 1 = 0 := by ring
        rw [h0, max_eq_left (min_le_right _ 0), zero_div]
      have hRay3 : shellRayVal u 3 = 0 := by
        dsimp only [shellRayVal]; simp only [hLS4.2.2.2]; rw [hu_max]
        have h0 : u 1 + -1 * u 1 = 0 := by ring
        rw [h0, max_eq_left (min_le_right _ 0), zero_div]
      have hR0_h0 : h = ⟨0, by decide⟩ → shellRayVal u 0 = M_j * b₀ + M_j1 * b₁ := by
        intro hh; rw [hRay0, (hu_coords0 hh).1, (hu_coords0 hh).2.1]; ring
      have hR1_h0 : h = ⟨0, by decide⟩ → shellRayVal u 1 = M_j1 * b₂ := by
        intro hh; rw [hRay1, (hu_coords0 hh).1, (hu_coords0 hh).2.1]; ring
      have hR0_h1 : h = ⟨1, by decide⟩ → shellRayVal u 0 = M_j * b₀ := by
        intro hh; rw [hRay0, (hu_coords1 hh).1, (hu_coords1 hh).2.1]; ring
      have hR1_h1 : h = ⟨1, by decide⟩ → shellRayVal u 1 = M_j * b₁ + M_j1 * b₂ := by
        intro hh; rw [hRay1, (hu_coords1 hh).1, (hu_coords1 hh).2.1]; ring
      have hvpair0 : h = ⟨0, by decide⟩ → vpair = ((0, j), (0, j1), (1, j1)) := by
        rintro rfl; dsimp only [vpair, j1]; rw [hFinMk2.1, hTri0 0 j, hNC4.1]
      have hvpair1 : h = ⟨1, by decide⟩ → vpair = ((0, j), (1, j), (1, j1)) := by
        rintro rfl; dsimp only [vpair, j1]; rw [hFinMk2.2, hTri1 0 j, hNC4.1]
      have hμ_h0 : h = ⟨0, by decide⟩ → μ_j = b₀ ∧ μ_j1 = b₁ + b₂ := by
        rintro rfl; exact ⟨rfl, rfl⟩
      have hμ_h1 : h = ⟨1, by decide⟩ → μ_j = b₀ + b₁ ∧ μ_j1 = b₂ := by
        rintro rfl; exact ⟨rfl, rfl⟩
      have hCoverFin4 : ∀ p j' : Fin 4,
          j' = p ∨ j' = nextCornerIdx p ∨ j' = nextCornerIdx (nextCornerIdx p) ∨ j' = prevIdx4 p :=
        by decide
      refine ⟨hMerAll.1, fun k' j' => ?_⟩
      have hjNe1 : j ≠ j1 := Ne.symm (hNoChord j).1
      have hj2_not : j2 ≠ j ∧ j2 ≠ j1 := ⟨(hNoChord j).2.1, (hNoChord j).2.2.1⟩
      have hjm1_not : jm1 ≠ j ∧ jm1 ≠ j1 := ⟨(hNoChord j).2.2.2.1, (hNoChord j).2.2.2.2.1⟩
      have hPrevJ1 : prevIdx4 j1 = j := (hNoChord j).2.2.2.2.2.2.1
      rcases hFin4 k' with hk' | hk' | hk' | hk'
      · rw [hk', hFinMk4.1]
        rcases hCoverFin4 j j' with hj_eq | h_j1 | h_j2 | h_jm1
        · rw [hj_eq]
          rcases hFin2 h with hh | hh
          · rw [hvpair0 hh]; simp only [↓reduceIte]
            dsimp only [shellLambda]; rw [hPV4.1, hNC4.1]
            change max 0 (min (shellRayVal u 0)
              (M_j * shellMerMu r u j -
                max 0 (shellRayVal u 3 - (2 + r * (stdCorner2 jm1).1) * shellMerMu r u jm1) -
                max 0 (shellRayVal u 1 - M_j1 * shellMerMu r u j1))) / M_j = b₀
            rw [hR0_h0 hh, hR1_h0 hh, hRay3, hMerAll.2.1, hMerAll.2.2.1, hMerAll.2.2.2.2,
                (hμ_h0 hh).1, (hμ_h0 hh).2]
            rw [show (0 : ℝ) - (2 + r * (stdCorner2 jm1).1) * 0 = 0 by ring, max_self,
                show M_j1 * b₂ - M_j1 * (b₁ + b₂) = -(M_j1 * b₁) by ring,
                max_eq_left (neg_nonpos.mpr hM1b1.1),
                show M_j * b₀ - 0 - 0 = M_j * b₀ by ring,
                min_eq_right (le_add_of_nonneg_right hM1b1.1), max_eq_right hMb0.1]
            field_simp [hMj_ne]
          · rw [hvpair1 hh]; simp only [↓reduceIte]
            dsimp only [shellLambda]; rw [hPV4.1, hNC4.1]
            change max 0 (min (shellRayVal u 0)
              (M_j * shellMerMu r u j -
                max 0 (shellRayVal u 3 - (2 + r * (stdCorner2 jm1).1) * shellMerMu r u jm1) -
                max 0 (shellRayVal u 1 - M_j1 * shellMerMu r u j1))) / M_j = b₀
            rw [hR0_h1 hh, hR1_h1 hh, hRay3, hMerAll.2.1, hMerAll.2.2.1, hMerAll.2.2.2.2,
                (hμ_h1 hh).1, (hμ_h1 hh).2]
            rw [show (0 : ℝ) - (2 + r * (stdCorner2 jm1).1) * 0 = 0 by ring, max_self,
                show M_j * b₁ + M_j1 * b₂ - M_j1 * b₂ = M_j * b₁ by ring,
                max_eq_right hMb1.1,
                show M_j * (b₀ + b₁) - 0 - M_j * b₁ = M_j * b₀ by ring,
                min_self, max_eq_right hMb0.1]
            field_simp [hMj_ne]
        · change j' = j1 at h_j1; rw [h_j1]
          rcases hFin2 h with hh | hh
          · rw [hvpair0 hh]
            simp only [Prod.mk.injEq, true_and, Ne.symm hjNe1, and_self, ↓reduceIte]
            dsimp only [shellLambda]; rw [hPV4.1, hNC4.1]
            change max 0 (min (shellRayVal u 0)
              (M_j1 * shellMerMu r u j1 -
                max 0 (shellRayVal u 3 - (2 + r * (stdCorner2 (prevIdx4 j1)).1) *
                  shellMerMu r u (prevIdx4 j1)) -
                max 0 (shellRayVal u 1 - (2 + r * (stdCorner2 j2).1) * shellMerMu r u j2))) / M_j1 = b₁
            rw [hPrevJ1, hR0_h0 hh, hR1_h0 hh, hRay3, hMerAll.2.1, hMerAll.2.2.1, hMerAll.2.2.2.1,
                (hμ_h0 hh).1, (hμ_h0 hh).2]
            rw [show (0 : ℝ) - (2 + r * (stdCorner2 j).1) * b₀ = -(M_j * b₀) by dsimp [M_j]; ring,
                max_eq_left (neg_nonpos.mpr hMb0.1),
                show M_j1 * b₂ - (2 + r * (stdCorner2 j2).1) * 0 = M_j1 * b₂ by ring,
                max_eq_right hM1b2.1,
                show M_j1 * (b₁ + b₂) - 0 - M_j1 * b₂ = M_j1 * b₁ by ring,
                min_eq_right (le_add_of_nonneg_left hMb0.1), max_eq_right hM1b1.1]
            field_simp [hMj1_ne]
          · rw [hvpair1 hh]
            simp only [Prod.mk.injEq, Ne.symm hjNe1, show (0 : Fin 4) ≠ 1 by decide,
              and_false, false_and, ↓reduceIte]
            dsimp only [shellLambda]; rw [hPV4.1, hNC4.1]
            change max 0 (min (shellRayVal u 0)
              (M_j1 * shellMerMu r u j1 -
                max 0 (shellRayVal u 3 - (2 + r * (stdCorner2 (prevIdx4 j1)).1) *
                  shellMerMu r u (prevIdx4 j1)) -
                max 0 (shellRayVal u 1 - (2 + r * (stdCorner2 j2).1) * shellMerMu r u j2))) / M_j1 = 0
            rw [hPrevJ1, hR1_h1 hh, hRay3, hMerAll.2.1, hMerAll.2.2.1, hMerAll.2.2.2.1,
                (hμ_h1 hh).1, (hμ_h1 hh).2]
            have hlp0 : 0 ≤ max (0 : ℝ) (0 - (2 + r * (stdCorner2 j).1) * (b₀ + b₁)) := le_max_left 0 _
            have hln_eq : max (0 : ℝ) (M_j * b₁ + M_j1 * b₂ - (2 + r * (stdCorner2 j2).1) * 0) =
                M_j * b₁ + M_j1 * b₂ := by
              rw [show M_j * b₁ + M_j1 * b₂ - (2 + r * (stdCorner2 j2).1) * 0 = M_j * b₁ + M_j1 * b₂ by ring]
              exact max_eq_right (by linarith [hMb1.1, hM1b2.1])
            rw [hln_eq]
            have hle0 : M_j1 * b₂ - max (0 : ℝ) (0 - (2 + r * (stdCorner2 j).1) * (b₀ + b₁)) -
                (M_j * b₁ + M_j1 * b₂) ≤ 0 := by linarith [hMb1.1, hlp0]
            rw [max_eq_left (le_trans (min_le_right _ _) hle0), zero_div]
        · change j' = j2 at h_j2
          have hZM : shellLambda r u 0 j2 = 0 := by
            dsimp [shellLambda]; rw [hMerAll.2.2.2.1]
            have hlp : 0 ≤ max (0 : ℝ) (shellRayVal u (prevIdx4 0) - (2 + r * (stdCorner2 (prevIdx4 j2)).1) * shellMerMu r u (prevIdx4 j2)) := le_max_left 0 _
            have hln : 0 ≤ max (0 : ℝ) (shellRayVal u (nextCornerIdx 0) - (2 + r * (stdCorner2 (nextCornerIdx j2)).1) * shellMerMu r u (nextCornerIdx j2)) := le_max_left 0 _
            have hle : (2 + r * (stdCorner2 j2).1) * 0 - max (0 : ℝ) (shellRayVal u (prevIdx4 0) - (2 + r * (stdCorner2 (prevIdx4 j2)).1) * shellMerMu r u (prevIdx4 j2)) - max (0 : ℝ) (shellRayVal u (nextCornerIdx 0) - (2 + r * (stdCorner2 (nextCornerIdx j2)).1) * shellMerMu r u (nextCornerIdx j2)) ≤ 0 := by linarith
            rw [max_eq_left (le_trans (min_le_right _ _) hle), zero_div]
          rw [h_j2, hZM]
          rcases hFin2 h with hh | hh
          · rw [hvpair0 hh]; simp [hj2_not.1, hj2_not.2]
          · rw [hvpair1 hh]; simp [hj2_not.1, hj2_not.2]
        · change j' = jm1 at h_jm1
          have hZM : shellLambda r u 0 jm1 = 0 := by
            dsimp [shellLambda]; rw [hMerAll.2.2.2.2]
            have hlp : 0 ≤ max (0 : ℝ) (shellRayVal u (prevIdx4 0) - (2 + r * (stdCorner2 (prevIdx4 jm1)).1) * shellMerMu r u (prevIdx4 jm1)) := le_max_left 0 _
            have hln : 0 ≤ max (0 : ℝ) (shellRayVal u (nextCornerIdx 0) - (2 + r * (stdCorner2 (nextCornerIdx jm1)).1) * shellMerMu r u (nextCornerIdx jm1)) := le_max_left 0 _
            have hle : (2 + r * (stdCorner2 jm1).1) * 0 - max (0 : ℝ) (shellRayVal u (prevIdx4 0) - (2 + r * (stdCorner2 (prevIdx4 jm1)).1) * shellMerMu r u (prevIdx4 jm1)) - max (0 : ℝ) (shellRayVal u (nextCornerIdx 0) - (2 + r * (stdCorner2 (nextCornerIdx jm1)).1) * shellMerMu r u (nextCornerIdx jm1)) ≤ 0 := by linarith
            rw [max_eq_left (le_trans (min_le_right _ _) hle), zero_div]
          rw [h_jm1, hZM]
          rcases hFin2 h with hh | hh
          · rw [hvpair0 hh]; simp [hjm1_not.1, hjm1_not.2]
          · rw [hvpair1 hh]; simp [hjm1_not.1, hjm1_not.2]
      · rw [hk', hFinMk4.2.1]
        rcases hCoverFin4 j j' with hj_eq | h_j1 | h_j2 | h_jm1
        · rw [hj_eq]
          rcases hFin2 h with hh | hh
          · rw [hvpair0 hh]
            simp only [Prod.mk.injEq, show (1 : Fin 4) ≠ 0 by decide, hjNe1,
              false_and, and_false, ↓reduceIte]
            dsimp only [shellLambda]; rw [hPV4.2.1, hNC4.2.1]
            change max 0 (min (shellRayVal u 1)
              (M_j * shellMerMu r u j -
                max 0 (shellRayVal u 0 - (2 + r * (stdCorner2 jm1).1) * shellMerMu r u jm1) -
                max 0 (shellRayVal u 2 - M_j1 * shellMerMu r u j1))) / M_j = 0
            rw [hR0_h0 hh, hRay2, hMerAll.2.1, hMerAll.2.2.2.2, (hμ_h0 hh).1]
            have hlp_eq : max (0 : ℝ) (M_j * b₀ + M_j1 * b₁ - (2 + r * (stdCorner2 jm1).1) * 0) =
                M_j * b₀ + M_j1 * b₁ := by
              rw [show M_j * b₀ + M_j1 * b₁ - (2 + r * (stdCorner2 jm1).1) * 0 = M_j * b₀ + M_j1 * b₁ by ring]
              exact max_eq_right (by linarith [hMb0.1, hM1b1.1])
            have hln0 : 0 ≤ max (0 : ℝ) (0 - M_j1 * shellMerMu r u j1) := le_max_left 0 _
            rw [hlp_eq]
            have hle0 : M_j * b₀ - (M_j * b₀ + M_j1 * b₁) -
                max (0 : ℝ) (0 - M_j1 * shellMerMu r u j1) ≤ 0 := by linarith [hM1b1.1, hln0]
            rw [max_eq_left (le_trans (min_le_right _ _) hle0), zero_div]
          · rw [hvpair1 hh]
            simp only [Prod.mk.injEq, show (1 : Fin 4) ≠ 0 by decide, false_and, and_self, ↓reduceIte]
            dsimp only [shellLambda]; rw [hPV4.2.1, hNC4.2.1]
            change max 0 (min (shellRayVal u 1)
              (M_j * shellMerMu r u j -
                max 0 (shellRayVal u 0 - (2 + r * (stdCorner2 jm1).1) * shellMerMu r u jm1) -
                max 0 (shellRayVal u 2 - M_j1 * shellMerMu r u j1))) / M_j = b₁
            rw [hR0_h1 hh, hR1_h1 hh, hRay2, hMerAll.2.1, hMerAll.2.2.1, hMerAll.2.2.2.2,
                (hμ_h1 hh).1, (hμ_h1 hh).2]
            rw [show M_j * b₀ - (2 + r * (stdCorner2 jm1).1) * 0 = M_j * b₀ by ring,
                max_eq_right hMb0.1,
                show (0 : ℝ) - M_j1 * b₂ = -(M_j1 * b₂) by ring,
                max_eq_left (neg_nonpos.mpr hM1b2.1),
                show M_j * (b₀ + b₁) - M_j * b₀ - 0 = M_j * b₁ by ring,
                min_eq_right (le_add_of_nonneg_right hM1b2.1), max_eq_right hMb1.1]
            field_simp [hMj_ne]
        · change j' = j1 at h_j1; rw [h_j1]
          rcases hFin2 h with hh | hh
          · rw [hvpair0 hh]
            simp only [Prod.mk.injEq, show (1 : Fin 4) ≠ 0 by decide, false_and, and_self, ↓reduceIte]
            dsimp only [shellLambda]; rw [hPV4.2.1, hNC4.2.1]
            change max 0 (min (shellRayVal u 1)
              (M_j1 * shellMerMu r u j1 -
                max 0 (shellRayVal u 0 - (2 + r * (stdCorner2 (prevIdx4 j1)).1) *
                  shellMerMu r u (prevIdx4 j1)) -
                max 0 (shellRayVal u 2 - (2 + r * (stdCorner2 j2).1) * shellMerMu r u j2))) / M_j1 = b₂
            rw [hPrevJ1, hR0_h0 hh, hR1_h0 hh, hRay2, hMerAll.2.1, hMerAll.2.2.1, hMerAll.2.2.2.1,
                (hμ_h0 hh).1, (hμ_h0 hh).2]
            rw [show (2 + r * (stdCorner2 j).1) = M_j from rfl,
                show M_j * b₀ + M_j1 * b₁ - M_j * b₀ = M_j1 * b₁ by ring,
                max_eq_right hM1b1.1,
                show (0 : ℝ) - (2 + r * (stdCorner2 j2).1) * 0 = 0 by ring, max_self,
                show M_j1 * (b₁ + b₂) - M_j1 * b₁ - 0 = M_j1 * b₂ by ring,
                min_self, max_eq_right hM1b2.1]
            field_simp [hMj1_ne]
          · rw [hvpair1 hh]
            simp only [Prod.mk.injEq, show (1 : Fin 4) ≠ 0 by decide, false_and,
              Ne.symm hjNe1, and_false, and_self, ↓reduceIte]
            dsimp only [shellLambda]; rw [hPV4.2.1, hNC4.2.1]
            change max 0 (min (shellRayVal u 1)
              (M_j1 * shellMerMu r u j1 -
                max 0 (shellRayVal u 0 - (2 + r * (stdCorner2 (prevIdx4 j1)).1) *
                  shellMerMu r u (prevIdx4 j1)) -
                max 0 (shellRayVal u 2 - (2 + r * (stdCorner2 j2).1) * shellMerMu r u j2))) / M_j1 = b₂
            rw [hPrevJ1, hR0_h1 hh, hR1_h1 hh, hRay2, hMerAll.2.1, hMerAll.2.2.1, hMerAll.2.2.2.1,
                (hμ_h1 hh).1, (hμ_h1 hh).2]
            rw [show (2 + r * (stdCorner2 j).1) = M_j from rfl,
                show M_j * b₀ - M_j * (b₀ + b₁) = -(M_j * b₁) by ring,
                max_eq_left (neg_nonpos.mpr hMb1.1),
                show (0 : ℝ) - (2 + r * (stdCorner2 j2).1) * 0 = 0 by ring, max_self,
                show M_j1 * b₂ - 0 - 0 = M_j1 * b₂ by ring,
                min_eq_right (le_add_of_nonneg_left hMb1.1), max_eq_right hM1b2.1]
            field_simp [hMj1_ne]
        · change j' = j2 at h_j2
          have hZM : shellLambda r u 1 j2 = 0 := by
            dsimp [shellLambda]; rw [hMerAll.2.2.2.1]
            have hlp : 0 ≤ max (0 : ℝ) (shellRayVal u (prevIdx4 1) - (2 + r * (stdCorner2 (prevIdx4 j2)).1) * shellMerMu r u (prevIdx4 j2)) := le_max_left 0 _
            have hln : 0 ≤ max (0 : ℝ) (shellRayVal u (nextCornerIdx 1) - (2 + r * (stdCorner2 (nextCornerIdx j2)).1) * shellMerMu r u (nextCornerIdx j2)) := le_max_left 0 _
            have hle : (2 + r * (stdCorner2 j2).1) * 0 - max (0 : ℝ) (shellRayVal u (prevIdx4 1) - (2 + r * (stdCorner2 (prevIdx4 j2)).1) * shellMerMu r u (prevIdx4 j2)) - max (0 : ℝ) (shellRayVal u (nextCornerIdx 1) - (2 + r * (stdCorner2 (nextCornerIdx j2)).1) * shellMerMu r u (nextCornerIdx j2)) ≤ 0 := by linarith
            rw [max_eq_left (le_trans (min_le_right _ _) hle), zero_div]
          rw [h_j2, hZM]
          rcases hFin2 h with hh | hh
          · rw [hvpair0 hh]; simp [hj2_not.1, hj2_not.2]
          · rw [hvpair1 hh]; simp [hj2_not.1, hj2_not.2]
        · change j' = jm1 at h_jm1
          have hZM : shellLambda r u 1 jm1 = 0 := by
            dsimp [shellLambda]; rw [hMerAll.2.2.2.2]
            have hlp : 0 ≤ max (0 : ℝ) (shellRayVal u (prevIdx4 1) - (2 + r * (stdCorner2 (prevIdx4 jm1)).1) * shellMerMu r u (prevIdx4 jm1)) := le_max_left 0 _
            have hln : 0 ≤ max (0 : ℝ) (shellRayVal u (nextCornerIdx 1) - (2 + r * (stdCorner2 (nextCornerIdx jm1)).1) * shellMerMu r u (nextCornerIdx jm1)) := le_max_left 0 _
            have hle : (2 + r * (stdCorner2 jm1).1) * 0 - max (0 : ℝ) (shellRayVal u (prevIdx4 1) - (2 + r * (stdCorner2 (prevIdx4 jm1)).1) * shellMerMu r u (prevIdx4 jm1)) - max (0 : ℝ) (shellRayVal u (nextCornerIdx 1) - (2 + r * (stdCorner2 (nextCornerIdx jm1)).1) * shellMerMu r u (nextCornerIdx jm1)) ≤ 0 := by linarith
            rw [max_eq_left (le_trans (min_le_right _ _) hle), zero_div]
          rw [h_jm1, hZM]
          rcases hFin2 h with hh | hh
          · rw [hvpair0 hh]; simp [hjm1_not.1, hjm1_not.2]
          · rw [hvpair1 hh]; simp [hjm1_not.1, hjm1_not.2]
      · have hZR : shellLambda r u 2 j' = 0 := by
          dsimp [shellLambda]; rw [hRay2, max_eq_left (min_le_left 0 _), zero_div]
        rw [hk', hFinMk4.2.2.1, hZR]
        rcases hFin2 h with hh | hh
        · rw [hvpair0 hh]; simp
        · rw [hvpair1 hh]; simp
      · have hZR : shellLambda r u 3 j' = 0 := by
          dsimp [shellLambda]; rw [hRay3, max_eq_left (min_le_left 0 _), zero_div]
        rw [hk', hFinMk4.2.2.2, hZR]
        rcases hFin2 h with hh | hh
        · rw [hvpair0 hh]; simp
        · rw [hvpair1 hh]; simp
    have hS4_2 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ (k j : Fin 4) (h : Fin 2) (b₀ b₁ b₂ : ℝ),
        0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → b₀ + b₁ + b₂ = 1 →
        let vp := shellTriVerts k j h
        let u := b₀ • shellVert r vp.1.1 vp.1.2 + b₁ • shellVert r vp.2.1.1 vp.2.1.2 +
                 b₂ • shellVert r vp.2.2.1 vp.2.2.2
        plTorusDist u = r ∧
        ∀ k' j' : Fin 4,
          shellLambda r u k' j' =
            if (k', j') = vp.1 then b₀
            else if (k', j') = vp.2.1 then b₁
            else if (k', j') = vp.2.2 then b₂
            else 0 := by
      intro r hr k j h b₀ b₁ b₂ hb₀ hb₁ hb₂ hbsum
      have hStepK : ∀ (k₀ : Fin 4),
          (let vp := shellTriVerts k₀ j h
           let u := b₀ • shellVert r vp.1.1 vp.1.2 + b₁ • shellVert r vp.2.1.1 vp.2.1.2 +
                    b₂ • shellVert r vp.2.2.1 vp.2.2.2
           plTorusDist u = r ∧
           ∀ k' j' : Fin 4,
             shellLambda r u k' j' =
               if (k', j') = vp.1 then b₀
               else if (k', j') = vp.2.1 then b₁
               else if (k', j') = vp.2.2 then b₂
               else 0) →
          (let vp := shellTriVerts (nextCornerIdx k₀) j h
           let u := b₀ • shellVert r vp.1.1 vp.1.2 + b₁ • shellVert r vp.2.1.1 vp.2.1.2 +
                    b₂ • shellVert r vp.2.2.1 vp.2.2.2
           plTorusDist u = r ∧
           ∀ k' j' : Fin 4,
             shellLambda r u k' j' =
               if (k', j') = vp.1 then b₀
               else if (k', j') = vp.2.1 then b₁
               else if (k', j') = vp.2.2 then b₂
               else 0) := by
        intro k₀ ih
        dsimp only at ih ⊢
        let vp₀ := shellTriVerts k₀ j h
        let vp₁ := shellTriVerts (nextCornerIdx k₀) j h
        let u₀ := b₀ • shellVert r vp₀.1.1 vp₀.1.2 + b₁ • shellVert r vp₀.2.1.1 vp₀.2.1.2 +
                  b₂ • shellVert r vp₀.2.2.1 vp₀.2.2.2
        have hRotU : rotZ90 u₀ =
            b₀ • shellVert r vp₁.1.1 vp₁.1.2 + b₁ • shellVert r vp₁.2.1.1 vp₁.2.1.2 +
            b₂ • shellVert r vp₁.2.2.1 vp₁.2.2.2 := by
          dsimp only [u₀]; rw [hRot1Lin3]
          rcases hFin2 h with rfl | rfl
          · dsimp only [vp₀, vp₁]; rw [hFinMk2.1, hTri0, hTri0]; simp only [hRotNextVert]
          · dsimp only [vp₀, vp₁]; rw [hFinMk2.2, hTri1, hTri1]; simp only [hRotNextVert]
        rw [← hRotU, hRot1Dist, ih.1]
        refine ⟨rfl, fun k' j' => ?_⟩
        have hk'_eq : k' = nextCornerIdx (prevIdx4 k') := ((hNoChord k').2.2.2.2.2.2.2).symm
        conv_lhs => rw [hk'_eq, hLamRot r u₀ (prevIdx4 k') j']
        rw [ih.2 (prevIdx4 k') j']
        have hIff : ∀ p : Fin 4 × Fin 4,
            ((prevIdx4 k', j') = p ↔ (k', j') = (nextCornerIdx p.1, p.2)) := by
          rintro ⟨p1, p2⟩
          simp only [Prod.mk.injEq]
          constructor
          · rintro ⟨h1, h2⟩; rw [← h1, ← hk'_eq]; exact ⟨rfl, h2⟩
          · rintro ⟨h1, h2⟩; rw [h1, (hNoChord p1).2.2.2.2.2.2.1]; exact ⟨rfl, h2⟩
        rcases hFin2 h with rfl | rfl
        · rw [hFinMk2.1, hTri0 k₀ j, hTri0 (nextCornerIdx k₀) j]
          dsimp only
          simp only [hIff]
        · rw [hFinMk2.2, hTri1 k₀ j, hTri1 (nextCornerIdx k₀) j]
          dsimp only
          simp only [hIff]
      have h0 := hEvalK0 r hr j h b₀ b₁ b₂ hb₀ hb₁ hb₂ hbsum
      have h1 := hStepK 0 h0
      have h2 := hStepK 1 h1
      have h3 := hStepK 2 h2
      rcases hFin4 k with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    have hRescaleOnTri : ∀ (r₁ r₂ : ℝ), r₁ ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ (k j : Fin 4) (h : Fin 2) (b₀ b₁ b₂ : ℝ),
          0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → b₀ + b₁ + b₂ = 1 →
          let vp := shellTriVerts k j h
          let u := b₀ • shellVert r₁ vp.1.1 vp.1.2 + b₁ • shellVert r₁ vp.2.1.1 vp.2.1.2 +
                   b₂ • shellVert r₁ vp.2.2.1 vp.2.2.2
          modelBdryRescale r₁ r₂ u =
            b₀ • shellVert r₂ vp.1.1 vp.1.2 + b₁ • shellVert r₂ vp.2.1.1 vp.2.1.2 +
            b₂ • shellVert r₂ vp.2.2.1 vp.2.2.2 := by
      intro r₁ r₂ hr₁ k j h b₀ b₁ b₂ hb₀ hb₁ hb₂ hbsum
      dsimp only
      let vp := shellTriVerts k j h
      let u := b₀ • shellVert r₁ vp.1.1 vp.1.2 + b₁ • shellVert r₁ vp.2.1.1 vp.2.1.2 +
               b₂ • shellVert r₁ vp.2.2.1 vp.2.2.2
      have hLam := (hS4_2 r₁ hr₁ k j h b₀ b₁ b₂ hb₀ hb₁ hb₂ hbsum).2
      have hDistV := hTriDist k j h
      dsimp only [modelBdryRescale]
      have hTerm : ∀ k' j' : Fin 4,
          shellLambda r₁ u k' j' • shellVert r₂ k' j' =
            if (k', j') = vp.1 then b₀ • shellVert r₂ vp.1.1 vp.1.2
            else if (k', j') = vp.2.1 then b₁ • shellVert r₂ vp.2.1.1 vp.2.1.2
            else if (k', j') = vp.2.2 then b₂ • shellVert r₂ vp.2.2.1 vp.2.2.2
            else 0 := by
        intro k' j'
        rw [hLam k' j']
        by_cases e0 : (k', j') = vp.1
        · rcases Prod.mk.inj e0 with ⟨hk', hj'⟩
          rw [if_pos e0, if_pos e0, hk', hj']
        · by_cases e1 : (k', j') = vp.2.1
          · rcases Prod.mk.inj e1 with ⟨hk', hj'⟩
            rw [if_neg e0, if_pos e1, if_neg e0, if_pos e1, hk', hj']
          · by_cases e2 : (k', j') = vp.2.2
            · rcases Prod.mk.inj e2 with ⟨hk', hj'⟩
              rw [if_neg e0, if_neg e1, if_pos e2, if_neg e0, if_neg e1, if_pos e2, hk', hj']
            · rw [if_neg e0, if_neg e1, if_neg e2, if_neg e0, if_neg e1, if_neg e2, zero_smul]
      rw [Finset.sum_congr rfl (fun k' _ => Finset.sum_congr rfl (fun j' _ => hTerm k' j'))]
      exact hCollapse3 vp.1 vp.2.1 vp.2.2 hDistV.1 hDistV.2.1 hDistV.2.2 _ _ _
    have hS4_3 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ plTorusBdry r, modelBdryRescale r r u = u := by
      intro r hr u hu
      obtain ⟨k, j, h, b₀, b₁, b₂, hb₀, hb₁, hb₂, hbsum, huEq⟩ := hS4_1 r hr u hu
      dsimp only at huEq
      rw [huEq]
      exact hRescaleOnTri r r hr k j h b₀ b₁ b₂ hb₀ hb₁ hb₂ hbsum
    have hS4_4 : ∀ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₃ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ u ∈ plTorusBdry r₁,
          modelBdryRescale r₂ r₃ (modelBdryRescale r₁ r₂ u) = modelBdryRescale r₁ r₃ u := by
      intro r₁ hr₁ r₂ hr₂ r₃ _ u hu
      obtain ⟨k, j, h, b₀, b₁, b₂, hb₀, hb₁, hb₂, hbsum, huEq⟩ := hS4_1 r₁ hr₁ u hu
      have hR12 := hRescaleOnTri r₁ r₂ hr₁ k j h b₀ b₁ b₂ hb₀ hb₁ hb₂ hbsum
      have hR23 := hRescaleOnTri r₂ r₃ hr₂ k j h b₀ b₁ b₂ hb₀ hb₁ hb₂ hbsum
      have hR13 := hRescaleOnTri r₁ r₃ hr₁ k j h b₀ b₁ b₂ hb₀ hb₁ hb₂ hbsum
      dsimp only at huEq hR12 hR23 hR13
      rw [huEq, hR12, hR23, hR13]
    have hS4_5 : ∀ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1,
        Set.MapsTo (modelBdryRescale r₁ r₂) (plTorusBdry r₁) (plTorusBdry r₂) := by
      intro r₁ hr₁ r₂ hr₂ u hu
      obtain ⟨k, j, h, b₀, b₁, b₂, hb₀, hb₁, hb₂, hbsum, huEq⟩ := hS4_1 r₁ hr₁ u hu
      have hR12 := hRescaleOnTri r₁ r₂ hr₁ k j h b₀ b₁ b₂ hb₀ hb₁ hb₂ hbsum
      dsimp only at huEq hR12
      change plTorusDist (modelBdryRescale r₁ r₂ u) = r₂
      rw [huEq, hR12]
      exact (hS4_2 r₂ hr₂ k j h b₀ b₁ b₂ hb₀ hb₁ hb₂ hbsum).1
    have hCollarCollapse : ∀ (k j : Fin 4) (h : Fin 2) (lam₀ lam₁ lam₂ s : ℝ),
        let vp := shellTriVerts k j h
        let u := lam₀ • shellVert (1 / 2) vp.1.1 vp.1.2 + lam₁ • shellVert (1 / 2) vp.2.1.1 vp.2.1.2 +
                 lam₂ • shellVert (1 / 2) vp.2.2.1 vp.2.2.2
        (∀ k' j' : Fin 4,
          shellLambda (1 / 2) u k' j' =
            if (k', j') = vp.1 then lam₀
            else if (k', j') = vp.2.1 then lam₁
            else if (k', j') = vp.2.2 then lam₂
            else 0) →
        let m₂ := max (0 : ℝ) (min (2 * s) lam₂)
        let m₁ := max (0 : ℝ) (min (2 * s - lam₂) lam₁)
        let m₀ := max (0 : ℝ) (min (2 * s - lam₁ - lam₂) lam₀)
        modelCollarPrismExt (u, s) =
          (lam₀ - m₀) • shellVert (1 / 2) vp.1.1 vp.1.2 + m₀ • shellVert (5 / 8) vp.1.1 vp.1.2 +
          (lam₁ - m₁) • shellVert (1 / 2) vp.2.1.1 vp.2.1.2 + m₁ • shellVert (5 / 8) vp.2.1.1 vp.2.1.2 +
          (lam₂ - m₂) • shellVert (1 / 2) vp.2.2.1 vp.2.2.2 + m₂ • shellVert (5 / 8) vp.2.2.1 vp.2.2.2 := by
      intro k j h lam₀ lam₁ lam₂ s
      dsimp only
      let vp := shellTriVerts k j h
      let u := lam₀ • shellVert (1 / 2) vp.1.1 vp.1.2 + lam₁ • shellVert (1 / 2) vp.2.1.1 vp.2.1.2 +
               lam₂ • shellVert (1 / 2) vp.2.2.1 vp.2.2.2
      intro hLam
      have hDistV := hTriDist k j h
      let m₂ := max (0 : ℝ) (min (2 * s) lam₂)
      let m₁ := max (0 : ℝ) (min (2 * s - lam₂) lam₁)
      let m₀ := max (0 : ℝ) (min (2 * s - lam₁ - lam₂) lam₀)
      let ΔV : Fin 4 × Fin 4 → R3 :=
        fun p => shellVert (5 / 8) p.1 p.2 - shellVert (1 / 2) p.1 p.2
      have hTerm : ∀ k' j' : Fin 4,
          (let k1' := nextCornerIdx k'
           let j1' := nextCornerIdx j'
           let before := shellLambda (1 / 2) u k' j1' + shellLambda (1 / 2) u k1' j' +
             shellLambda (1 / 2) u k1' j1'
           max (0 : ℝ) (min (2 * s - before) (shellLambda (1 / 2) u k' j')) •
             (shellVert (5 / 8) k' j' - shellVert (1 / 2) k' j')) =
            if (k', j') = vp.1 then m₀ • ΔV vp.1
            else if (k', j') = vp.2.1 then m₁ • ΔV vp.2.1
            else if (k', j') = vp.2.2 then m₂ • ΔV vp.2.2
            else 0 := by
        intro k' j'
        dsimp only
        have hk := hNoChord k
        have hj := hNoChord j
        by_cases e0 : (k', j') = vp.1
        · rcases hFin2 h with rfl | rfl
          · dsimp [u, vp, shellTriVerts] at e0 hLam ⊢
            rcases Prod.mk.inj e0 with ⟨hk', hj'⟩; rw [hk', hj']
            simp only [↓reduceIte]
            rw [hLam k (nextCornerIdx j), hLam (nextCornerIdx k) j,
                hLam (nextCornerIdx k) (nextCornerIdx j), hLam k j]
            simp only [Prod.mk.injEq, eq_self, hk.1, hj.1, Ne.symm hk.1, Ne.symm hj.1,
              and_true, true_and, and_false, false_and, ↓reduceIte]
            dsimp [m₀, ΔV]
            exact congrArg (fun x => (max (0 : ℝ) (min x _)) • _) (by ring)
          · dsimp [u, vp, shellTriVerts] at e0 hLam ⊢
            rcases Prod.mk.inj e0 with ⟨hk', hj'⟩; rw [hk', hj']
            simp only [↓reduceIte]
            rw [hLam k (nextCornerIdx j), hLam (nextCornerIdx k) j,
                hLam (nextCornerIdx k) (nextCornerIdx j), hLam k j]
            simp only [Prod.mk.injEq, eq_self, hk.1, hj.1, Ne.symm hk.1, Ne.symm hj.1,
              and_true, true_and, and_false, false_and, ↓reduceIte]
            dsimp [m₀, ΔV]
            exact congrArg (fun x => (max (0 : ℝ) (min x _)) • _) (by ring)
        · by_cases e1 : (k', j') = vp.2.1
          · rcases hFin2 h with rfl | rfl
            · dsimp [u, vp, shellTriVerts] at e0 e1 hLam ⊢
              rcases Prod.mk.inj e1 with ⟨hk', hj'⟩; rw [hk', hj']
              simp only [Prod.mk.injEq, eq_self, true_and, hj.1, ↓reduceIte]
              rw [hLam k (nextCornerIdx (nextCornerIdx j)),
                  hLam (nextCornerIdx k) (nextCornerIdx j),
                  hLam (nextCornerIdx k) (nextCornerIdx (nextCornerIdx j)),
                  hLam k (nextCornerIdx j)]
              simp only [Prod.mk.injEq, eq_self, hk.1, hj.1, hj.2.1, hj.2.2.1,
                and_true, true_and, false_and, and_false, ↓reduceIte]
              dsimp [m₁, ΔV]
              exact congrArg (fun x => (max (0 : ℝ) (min x _)) • _) (by ring)
            · dsimp [u, vp, shellTriVerts] at e0 e1 hLam ⊢
              rcases Prod.mk.inj e1 with ⟨hk', hj'⟩; rw [hk', hj']
              simp only [Prod.mk.injEq, eq_self, hk.1, and_true, ↓reduceIte]
              rw [hLam (nextCornerIdx k) (nextCornerIdx j),
                  hLam (nextCornerIdx (nextCornerIdx k)) j,
                  hLam (nextCornerIdx (nextCornerIdx k)) (nextCornerIdx j),
                  hLam (nextCornerIdx k) j]
              simp only [Prod.mk.injEq, eq_self, hk.1, hj.1, hk.2.1, hk.2.2.1,
                and_true, true_and, false_and, and_false, ↓reduceIte]
              dsimp [m₁, ΔV]
              exact congrArg (fun x => (max (0 : ℝ) (min x _)) • _) (by ring)
          · by_cases e2 : (k', j') = vp.2.2
            · rcases hFin2 h with rfl | rfl
              · dsimp [u, vp, shellTriVerts] at e0 e1 e2 hLam ⊢
                rcases Prod.mk.inj e2 with ⟨hk', hj'⟩; rw [hk', hj']
                simp only [Prod.mk.injEq, eq_self, hk.1, hj.1, true_and, false_and, ↓reduceIte]
                rw [hLam (nextCornerIdx k) (nextCornerIdx (nextCornerIdx j)),
                    hLam (nextCornerIdx (nextCornerIdx k)) (nextCornerIdx j),
                    hLam (nextCornerIdx (nextCornerIdx k)) (nextCornerIdx (nextCornerIdx j)),
                    hLam (nextCornerIdx k) (nextCornerIdx j)]
                simp only [Prod.mk.injEq, eq_self, hk.1, hj.1, hk.2.1, hk.2.2.1, hj.2.1, hj.2.2.1,
                  and_true, true_and, false_and, and_false, ↓reduceIte]
                dsimp [m₂, ΔV]
                exact congrArg (fun x => (max (0 : ℝ) (min x _)) • _) (by ring)
              · dsimp [u, vp, shellTriVerts] at e0 e1 e2 hLam ⊢
                rcases Prod.mk.inj e2 with ⟨hk', hj'⟩; rw [hk', hj']
                simp only [Prod.mk.injEq, eq_self, hk.1, hj.1, true_and, false_and, ↓reduceIte]
                rw [hLam (nextCornerIdx k) (nextCornerIdx (nextCornerIdx j)),
                    hLam (nextCornerIdx (nextCornerIdx k)) (nextCornerIdx j),
                    hLam (nextCornerIdx (nextCornerIdx k)) (nextCornerIdx (nextCornerIdx j)),
                    hLam (nextCornerIdx k) (nextCornerIdx j)]
                simp only [Prod.mk.injEq, eq_self, hk.1, hj.1, hk.2.1, hk.2.2.1, hj.2.1, hj.2.2.1,
                  and_true, true_and, false_and, and_false, ↓reduceIte]
                dsimp [m₂, ΔV]
                exact congrArg (fun x => (max (0 : ℝ) (min x _)) • _) (by ring)
            · simp only [e0, e1, e2, ↓reduceIte]
              have hL0 : shellLambda (1 / 2) u k' j' = 0 := by
                rw [hLam k' j', if_neg e0, if_neg e1, if_neg e2]
              rw [hL0, max_eq_left (min_le_right _ 0), zero_smul]
      dsimp only [modelCollarPrismExt]
      rw [Finset.sum_congr rfl (fun k' _ => Finset.sum_congr rfl (fun j' _ => hTerm k' j'))]
      rw [hCollapse3 vp.1 vp.2.1 vp.2.2 hDistV.1 hDistV.2.1 hDistV.2.2 _ _ _]
      dsimp [u, ΔV]
      module
    have hLay1Sum : ∀ (idx : ShellIdx) (q₀ q₁ q₂ q₃ : ℝ),
        (∑ k' : Fin 4, ∑ j' : Fin 4, ms96_baryWeight idx q₀ q₁ q₂ q₃ ((k', j'), ⟨1, by decide⟩)) =
          let (_, _, h, m) := idx
          if h.val = 0 then
            if m.val = 0 then q₂ else if m.val = 1 then q₂ + q₃ else q₁ + q₂ + q₃
          else
            if m.val = 0 then q₃ else if m.val = 1 then q₂ + q₃ else q₁ + q₂ + q₃ := by
      intro ⟨k, j, h, m⟩ q₀ q₁ q₂ q₃
      have hSingleLay1 : ∀ (vl₀ : ShellVertLay) (c : ℝ),
          (∑ k' : Fin 4, ∑ j' : Fin 4,
            if (((k', j'), (⟨1, by decide⟩ : Fin 2)) : ShellVertLay) = vl₀ then c else 0) =
            if vl₀.2 = ⟨1, by decide⟩ then c else 0 := by
        rintro ⟨⟨k₀, j₀⟩, l₀⟩ c
        by_cases hl : l₀ = ⟨1, by decide⟩
        · subst hl
          have hEqP : ∀ k' j' : Fin 4,
              ((((k', j'), (⟨1, by decide⟩ : Fin 2)) : ShellVertLay) = ((k₀, j₀), ⟨1, by decide⟩)) ↔
                ((k', j') = (k₀, j₀)) :=
            fun _ _ => ⟨fun h => (Prod.mk.inj h).1, fun h => Prod.ext h rfl⟩
          simp only [hEqP, ↓reduceIte]
          exact hDelta2D (k₀, j₀) c
        · rw [if_neg hl]
          simp only [Prod.mk.injEq, Ne.symm hl, and_false, ↓reduceIte, Finset.sum_const_zero]
      dsimp only [ms96_baryWeight]
      simp only [Finset.sum_add_distrib, hSingleLay1]
      rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
        (dsimp [shellTetVerts]; norm_num; try ring)
    have hS5_1 : ∀ (k j : Fin 4) (h : Fin 2) (lam₀ lam₁ lam₂ : ℝ),
        0 ≤ lam₀ → 0 ≤ lam₁ → 0 ≤ lam₂ → lam₀ + lam₁ + lam₂ = 1 →
        let vp := shellTriVerts k j h
        let u := lam₀ • shellVert (1 / 2) vp.1.1 vp.1.2 + lam₁ • shellVert (1 / 2) vp.2.1.1 vp.2.1.2 +
                 lam₂ • shellVert (1 / 2) vp.2.2.1 vp.2.2.2
        (∀ k' j' : Fin 4,
          shellLambda (1 / 2) u k' j' =
            if (k', j') = vp.1 then lam₀
            else if (k', j') = vp.2.1 then lam₁
            else if (k', j') = vp.2.2 then lam₂
            else 0) →
        modelCollarPrismExt (u, 0) = u ∧
        modelCollarPrismExt (u, 1 / 2) = modelBdryRescale (1 / 2) (5 / 8) u ∧
        ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
          ∃ (m : Fin 3) (q₀ q₁ q₂ q₃ : ℝ),
            0 ≤ q₀ ∧ 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ 0 ≤ q₃ ∧ q₀ + q₁ + q₂ + q₃ = 1 ∧
            let idx : ShellIdx := (k, j, h, m)
            let T := shellTet (1 / 2) (5 / 8) idx
            let T_base := evalShellTet (fun vl => shellVert (1 / 2) vl.1.1 vl.1.2) idx
            modelCollarPrismExt (u, s) =
              q₀ • T.1 + q₁ • T.2.1 + q₂ • T.2.2.1 + q₃ • T.2.2.2 ∧
            q₀ • T_base.1 + q₁ • T_base.2.1 + q₂ • T_base.2.2.1 + q₃ • T_base.2.2.2 = u ∧
            (∑ k' : Fin 4, ∑ j' : Fin 4,
              ms96_baryWeight idx q₀ q₁ q₂ q₃ ((k', j'), ⟨1, by decide⟩)) = 2 * s := by
      intro k j h lam₀ lam₁ lam₂ hlam₀ hlam₁ hlam₂ hlamsum
      dsimp only
      let vp := shellTriVerts k j h
      let u := lam₀ • shellVert (1 / 2) vp.1.1 vp.1.2 + lam₁ • shellVert (1 / 2) vp.2.1.1 vp.2.1.2 +
               lam₂ • shellVert (1 / 2) vp.2.2.1 vp.2.2.2
      intro hLam
      refine ⟨?_, ?_, ?_⟩
      · rw [hCollarCollapse k j h lam₀ lam₁ lam₂ 0 hLam]
        have hm2 : max (0 : ℝ) (min (2 * 0) lam₂) = 0 := by
          rw [mul_zero, min_eq_left hlam₂, max_self]
        have hm1 : max (0 : ℝ) (min (2 * 0 - lam₂) lam₁) = 0 :=
          max_eq_left (le_trans (min_le_left _ _) (by linarith))
        have hm0 : max (0 : ℝ) (min (2 * 0 - lam₁ - lam₂) lam₀) = 0 :=
          max_eq_left (le_trans (min_le_left _ _) (by linarith))
        rw [hm2, hm1, hm0]
        module
      · rw [hCollarCollapse k j h lam₀ lam₁ lam₂ (1 / 2) hLam]
        have hm2 : max (0 : ℝ) (min (2 * (1 / 2)) lam₂) = lam₂ := by
          rw [min_eq_right (by linarith), max_eq_right hlam₂]
        have hm1 : max (0 : ℝ) (min (2 * (1 / 2) - lam₂) lam₁) = lam₁ := by
          rw [min_eq_right (by linarith), max_eq_right hlam₁]
        have hm0 : max (0 : ℝ) (min (2 * (1 / 2) - lam₁ - lam₂) lam₀) = lam₀ := by
          rw [min_eq_right (by linarith), max_eq_right hlam₀]
        rw [hm2, hm1, hm0]
        rw [hRescaleOnTri (1 / 2) (5 / 8) ⟨by norm_num, by norm_num⟩ k j h lam₀ lam₁ lam₂ hlam₀ hlam₁ hlam₂ hlamsum]
        module
      · intro s ⟨hs0, hs1⟩
        rw [hCollarCollapse k j h lam₀ lam₁ lam₂ s hLam]
        by_cases hc0 : 2 * s ≤ lam₂
        · have hm2 : max (0 : ℝ) (min (2 * s) lam₂) = 2 * s := by
            rw [min_eq_left hc0, max_eq_right (by linarith)]
          have hm1 : max (0 : ℝ) (min (2 * s - lam₂) lam₁) = 0 :=
            max_eq_left (le_trans (min_le_left _ _) (by linarith))
          have hm0 : max (0 : ℝ) (min (2 * s - lam₁ - lam₂) lam₀) = 0 :=
            max_eq_left (le_trans (min_le_left _ _) (by linarith))
          rw [hm2, hm1, hm0]
          rcases hFin2 h with rfl | rfl
          · refine ⟨0, lam₀, lam₁, 2 * s, lam₂ - 2 * s, hlam₀, hlam₁, by linarith, by linarith, by linarith,
              ?_, ?_, ?_⟩
            · dsimp [shellTet, evalShellTet, shellTetVerts, vp, shellTriVerts]; module
            · dsimp [evalShellTet, shellTetVerts, u, vp, shellTriVerts]; module
            · rw [hLay1Sum]; dsimp
          · refine ⟨0, lam₀, lam₁, lam₂ - 2 * s, 2 * s, hlam₀, hlam₁, by linarith, by linarith, by linarith,
              ?_, ?_, ?_⟩
            · dsimp [shellTet, evalShellTet, shellTetVerts, vp, shellTriVerts]; module
            · dsimp [evalShellTet, shellTetVerts, u, vp, shellTriVerts]; module
            · rw [hLay1Sum]; dsimp
        · by_cases hc1 : 2 * s ≤ lam₁ + lam₂
          · have hm2 : max (0 : ℝ) (min (2 * s) lam₂) = lam₂ := by
              rw [min_eq_right (by linarith), max_eq_right hlam₂]
            have hm1 : max (0 : ℝ) (min (2 * s - lam₂) lam₁) = 2 * s - lam₂ := by
              rw [min_eq_left (by linarith), max_eq_right (by linarith)]
            have hm0 : max (0 : ℝ) (min (2 * s - lam₁ - lam₂) lam₀) = 0 :=
              max_eq_left (le_trans (min_le_left _ _) (by linarith))
            rw [hm2, hm1, hm0]
            refine ⟨1, lam₀, lam₁ + lam₂ - 2 * s,
              if h.val = 0 then 2 * s - lam₂ else lam₂,
              if h.val = 0 then lam₂ else 2 * s - lam₂,
              hlam₀, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rcases hFin2 h with rfl | rfl <;> (dsimp; linarith)
            · rcases hFin2 h with rfl | rfl <;> (dsimp; linarith)
            · rcases hFin2 h with rfl | rfl <;> (dsimp; linarith)
            · rcases hFin2 h with rfl | rfl <;>
                (dsimp [shellTet, evalShellTet, shellTetVerts, vp, shellTriVerts]; module)
            · rcases hFin2 h with rfl | rfl <;>
                (dsimp [evalShellTet, shellTetVerts, u, vp, shellTriVerts]; module)
            · rw [hLay1Sum]; rcases hFin2 h with rfl | rfl <;> (dsimp; linarith)
          · have hm2 : max (0 : ℝ) (min (2 * s) lam₂) = lam₂ := by
              rw [min_eq_right (by linarith), max_eq_right hlam₂]
            have hm1 : max (0 : ℝ) (min (2 * s - lam₂) lam₁) = lam₁ := by
              rw [min_eq_right (by linarith), max_eq_right hlam₁]
            have hm0 : max (0 : ℝ) (min (2 * s - lam₁ - lam₂) lam₀) = 2 * s - lam₁ - lam₂ := by
              rw [min_eq_left (by linarith), max_eq_right (by linarith)]
            rw [hm2, hm1, hm0]
            refine ⟨2, 1 - 2 * s, 2 * s - lam₁ - lam₂,
              if h.val = 0 then lam₂ else lam₁,
              if h.val = 0 then lam₁ else lam₂,
              by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rcases hFin2 h with rfl | rfl <;> (dsimp; linarith)
            · rcases hFin2 h with rfl | rfl <;> (dsimp; linarith)
            · rcases hFin2 h with rfl | rfl <;> (dsimp; linarith)
            · rcases hFin2 h with rfl | rfl
              · have hsub0 : lam₀ - (2 * s - lam₁ - lam₂) = 1 - 2 * s := by linarith
                rw [hsub0]
                dsimp [shellTet, evalShellTet, shellTetVerts, vp, shellTriVerts]; module
              · have hsub0 : lam₀ - (2 * s - lam₁ - lam₂) = 1 - 2 * s := by linarith
                rw [hsub0]
                dsimp [shellTet, evalShellTet, shellTetVerts, vp, shellTriVerts]; module
            · rcases hFin2 h with rfl | rfl <;>
                (have h1sub : lam₀ = 1 - 2 * s + (2 * s - lam₁ - lam₂) := by linarith
                 dsimp [evalShellTet, shellTetVerts, u, vp, shellTriVerts]
                 rw [h1sub]; module)
            · rw [hLay1Sum]; rcases hFin2 h with rfl | rfl <;> (dsimp; linarith)
    have hS5_2 : ∀ (idx : ShellIdx) (q₀ q₁ q₂ q₃ : ℝ),
        0 ≤ q₀ → 0 ≤ q₁ → 0 ≤ q₂ → 0 ≤ q₃ → q₀ + q₁ + q₂ + q₃ = 1 →
        let (k, j, h, m) := idx
        let vp := shellTriVerts k j h
        let T := shellTet (1 / 2) (5 / 8) idx
        let T_base := evalShellTet (fun vl => shellVert (1 / 2) vl.1.1 vl.1.2) idx
        let w := q₀ • T.1 + q₁ • T.2.1 + q₂ • T.2.2.1 + q₃ • T.2.2.2
        let u := q₀ • T_base.1 + q₁ • T_base.2.1 + q₂ • T_base.2.2.1 + q₃ • T_base.2.2.2
        let s := (1 / 2 : ℝ) * (∑ k' : Fin 4, ∑ j' : Fin 4,
          ms96_baryWeight idx q₀ q₁ q₂ q₃ ((k', j'), ⟨1, by decide⟩))
        let z0 : Fin 2 := ⟨0, by decide⟩
        let z1 : Fin 2 := ⟨1, by decide⟩
        let lam₀ := ms96_baryWeight idx q₀ q₁ q₂ q₃ (vp.1, z0) +
                  ms96_baryWeight idx q₀ q₁ q₂ q₃ (vp.1, z1)
        let lam₁ := ms96_baryWeight idx q₀ q₁ q₂ q₃ (vp.2.1, z0) +
                  ms96_baryWeight idx q₀ q₁ q₂ q₃ (vp.2.1, z1)
        let lam₂ := ms96_baryWeight idx q₀ q₁ q₂ q₃ (vp.2.2, z0) +
                  ms96_baryWeight idx q₀ q₁ q₂ q₃ (vp.2.2, z1)
        0 ≤ lam₀ ∧ 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ lam₀ + lam₁ + lam₂ = 1 ∧
        u = lam₀ • shellVert (1 / 2) vp.1.1 vp.1.2 + lam₁ • shellVert (1 / 2) vp.2.1.1 vp.2.1.2 +
            lam₂ • shellVert (1 / 2) vp.2.2.1 vp.2.2.2 ∧
        ((∀ k' j' : Fin 4,
          shellLambda (1 / 2) u k' j' =
            if (k', j') = vp.1 then lam₀
            else if (k', j') = vp.2.1 then lam₁
            else if (k', j') = vp.2.2 then lam₂
            else 0) → modelCollarPrismExt (u, s) = w) := by
      rintro ⟨k, j, h, m⟩ q₀ q₁ q₂ q₃ hq₀ hq₁ hq₂ hq₃ hqsum
      dsimp only
      rw [hLay1Sum]
      have hDistV := hTriDist k j h
      have hz01 : (0 : Fin 2) ≠ 1 := by decide
      rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl
      all_goals
        dsimp only at hDistV ⊢
        simp only [hFinMk2.1, hFinMk2.2, hFinMk3.1, hFinMk3.2.1, hFinMk3.2.2,
                   eq_self, Nat.reduceEqDiff, ↓reduceIte] at hDistV ⊢
      · have hL0 : ms96_baryWeight (k, j, 0, 0) q₀ q₁ q₂ q₃ ((shellTriVerts k j 0).1, 0) +
            ms96_baryWeight (k, j, 0, 0) q₀ q₁ q₂ q₃ ((shellTriVerts k j 0).1, 1) = q₀ := by
          dsimp [ms96_baryWeight, shellTetVerts]
          simp only [Prod.mk.injEq, hDistV.1, hDistV.2.1, hz01, Ne.symm hz01,
            and_true, and_false, false_and, and_self, ↓reduceIte]; ring
        have hL1 : ms96_baryWeight (k, j, 0, 0) q₀ q₁ q₂ q₃ ((shellTriVerts k j 0).2.1, 0) +
            ms96_baryWeight (k, j, 0, 0) q₀ q₁ q₂ q₃ ((shellTriVerts k j 0).2.1, 1) = q₁ := by
          dsimp [ms96_baryWeight, shellTetVerts]
          simp only [Prod.mk.injEq, Ne.symm hDistV.1, hDistV.2.2, hz01, Ne.symm hz01,
            and_true, and_false, false_and, and_self, ↓reduceIte]; ring
        have hL2 : ms96_baryWeight (k, j, 0, 0) q₀ q₁ q₂ q₃ ((shellTriVerts k j 0).2.2, 0) +
            ms96_baryWeight (k, j, 0, 0) q₀ q₁ q₂ q₃ ((shellTriVerts k j 0).2.2, 1) = q₂ + q₃ := by
          dsimp [ms96_baryWeight, shellTetVerts]
          simp only [Prod.mk.injEq, Ne.symm hDistV.2.1, Ne.symm hDistV.2.2, hz01, Ne.symm hz01,
            and_true, and_false, false_and, and_self, ↓reduceIte]; ring
        rw [hL0, hL1, hL2]
        have huEq : (let T_base := evalShellTet (fun vl => shellVert (1 / 2) vl.1.1 vl.1.2) (k, j, 0, 0)
            q₀ • T_base.1 + q₁ • T_base.2.1 + q₂ • T_base.2.2.1 + q₃ • T_base.2.2.2) =
            q₀ • shellVert (1 / 2) (shellTriVerts k j 0).1.1 (shellTriVerts k j 0).1.2 +
            q₁ • shellVert (1 / 2) (shellTriVerts k j 0).2.1.1 (shellTriVerts k j 0).2.1.2 +
            (q₂ + q₃) • shellVert (1 / 2) (shellTriVerts k j 0).2.2.1 (shellTriVerts k j 0).2.2.2 := by
          dsimp [evalShellTet, shellTetVerts]; module
        refine ⟨hq₀, hq₁, by linarith, by linarith, huEq, fun hLam => ?_⟩
        rw [huEq] at hLam ⊢
        rw [hCollarCollapse k j 0 q₀ q₁ (q₂ + q₃) ((1 / 2 : ℝ) * q₂) hLam]
        have hm2 : max (0 : ℝ) (min (2 * (1 / 2 * q₂)) (q₂ + q₃)) = q₂ := by
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
        have hm1 : max (0 : ℝ) (min (2 * (1 / 2 * q₂) - (q₂ + q₃)) q₁) = 0 :=
          max_eq_left (le_trans (min_le_left _ _) (by linarith))
        have hm0 : max (0 : ℝ) (min (2 * (1 / 2 * q₂) - q₁ - (q₂ + q₃)) q₀) = 0 :=
          max_eq_left (le_trans (min_le_left _ _) (by linarith))
        rw [hm0, hm1, hm2]
        dsimp [shellTet, evalShellTet, shellTetVerts]; module
      · have hL0 : ms96_baryWeight (k, j, 0, 1) q₀ q₁ q₂ q₃ ((shellTriVerts k j 0).1, 0) +
            ms96_baryWeight (k, j, 0, 1) q₀ q₁ q₂ q₃ ((shellTriVerts k j 0).1, 1) = q₀ := by
          dsimp [ms96_baryWeight, shellTetVerts]
          simp only [Prod.mk.injEq, hDistV.1, hDistV.2.1, hz01, Ne.symm hz01,
            and_true, and_false, false_and, and_self, ↓reduceIte]; ring
        have hL1 : ms96_baryWeight (k, j, 0, 1) q₀ q₁ q₂ q₃ ((shellTriVerts k j 0).2.1, 0) +
            ms96_baryWeight (k, j, 0, 1) q₀ q₁ q₂ q₃ ((shellTriVerts k j 0).2.1, 1) = q₁ + q₂ := by
          dsimp [ms96_baryWeight, shellTetVerts]
          simp only [Prod.mk.injEq, Ne.symm hDistV.1, hDistV.2.2, hz01, Ne.symm hz01,
            and_true, and_false, false_and, and_self, ↓reduceIte]; ring
        have hL2 : ms96_baryWeight (k, j, 0, 1) q₀ q₁ q₂ q₃ ((shellTriVerts k j 0).2.2, 0) +
            ms96_baryWeight (k, j, 0, 1) q₀ q₁ q₂ q₃ ((shellTriVerts k j 0).2.2, 1) = q₃ := by
          dsimp [ms96_baryWeight, shellTetVerts]
          simp only [Prod.mk.injEq, Ne.symm hDistV.2.1, Ne.symm hDistV.2.2, hz01, Ne.symm hz01,
            and_true, and_false, false_and, and_self, ↓reduceIte]; ring
        rw [hL0, hL1, hL2]
        have huEq : (let T_base := evalShellTet (fun vl => shellVert (1 / 2) vl.1.1 vl.1.2) (k, j, 0, 1)
            q₀ • T_base.1 + q₁ • T_base.2.1 + q₂ • T_base.2.2.1 + q₃ • T_base.2.2.2) =
            q₀ • shellVert (1 / 2) (shellTriVerts k j 0).1.1 (shellTriVerts k j 0).1.2 +
            (q₁ + q₂) • shellVert (1 / 2) (shellTriVerts k j 0).2.1.1 (shellTriVerts k j 0).2.1.2 +
            q₃ • shellVert (1 / 2) (shellTriVerts k j 0).2.2.1 (shellTriVerts k j 0).2.2.2 := by
          dsimp [evalShellTet, shellTetVerts]; module
        refine ⟨hq₀, by linarith, hq₃, by linarith, huEq, fun hLam => ?_⟩
        rw [huEq] at hLam ⊢
        rw [hCollarCollapse k j 0 q₀ (q₁ + q₂) q₃ ((1 / 2 : ℝ) * (q₂ + q₃)) hLam]
        have hm2 : max (0 : ℝ) (min (2 * (1 / 2 * (q₂ + q₃))) q₃) = q₃ := by
          rw [min_eq_right (by linarith), max_eq_right hq₃]
        have hm1 : max (0 : ℝ) (min (2 * (1 / 2 * (q₂ + q₃)) - q₃) (q₁ + q₂)) = q₂ := by
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
        have hm0 : max (0 : ℝ) (min (2 * (1 / 2 * (q₂ + q₃)) - (q₁ + q₂) - q₃) q₀) = 0 :=
          max_eq_left (le_trans (min_le_left _ _) (by linarith))
        rw [hm0, hm1, hm2]
        dsimp [shellTet, evalShellTet, shellTetVerts]; module
      · have hL0 : ms96_baryWeight (k, j, 0, 2) q₀ q₁ q₂ q₃ ((shellTriVerts k j 0).1, 0) +
            ms96_baryWeight (k, j, 0, 2) q₀ q₁ q₂ q₃ ((shellTriVerts k j 0).1, 1) = q₀ + q₁ := by
          dsimp [ms96_baryWeight, shellTetVerts]
          simp only [Prod.mk.injEq, hDistV.1, hDistV.2.1, hz01, Ne.symm hz01,
            and_true, and_false, false_and, and_self, ↓reduceIte]; ring
        have hL1 : ms96_baryWeight (k, j, 0, 2) q₀ q₁ q₂ q₃ ((shellTriVerts k j 0).2.1, 0) +
            ms96_baryWeight (k, j, 0, 2) q₀ q₁ q₂ q₃ ((shellTriVerts k j 0).2.1, 1) = q₃ := by
          dsimp [ms96_baryWeight, shellTetVerts]
          simp only [Prod.mk.injEq, Ne.symm hDistV.1, hDistV.2.2, hz01, Ne.symm hz01,
            and_true, and_false, false_and, and_self, ↓reduceIte]; ring
        have hL2 : ms96_baryWeight (k, j, 0, 2) q₀ q₁ q₂ q₃ ((shellTriVerts k j 0).2.2, 0) +
            ms96_baryWeight (k, j, 0, 2) q₀ q₁ q₂ q₃ ((shellTriVerts k j 0).2.2, 1) = q₂ := by
          dsimp [ms96_baryWeight, shellTetVerts]
          simp only [Prod.mk.injEq, Ne.symm hDistV.2.1, Ne.symm hDistV.2.2, hz01, Ne.symm hz01,
            and_true, and_false, false_and, and_self, ↓reduceIte]; ring
        rw [hL0, hL1, hL2]
        have huEq : (let T_base := evalShellTet (fun vl => shellVert (1 / 2) vl.1.1 vl.1.2) (k, j, 0, 2)
            q₀ • T_base.1 + q₁ • T_base.2.1 + q₂ • T_base.2.2.1 + q₃ • T_base.2.2.2) =
            (q₀ + q₁) • shellVert (1 / 2) (shellTriVerts k j 0).1.1 (shellTriVerts k j 0).1.2 +
            q₃ • shellVert (1 / 2) (shellTriVerts k j 0).2.1.1 (shellTriVerts k j 0).2.1.2 +
            q₂ • shellVert (1 / 2) (shellTriVerts k j 0).2.2.1 (shellTriVerts k j 0).2.2.2 := by
          dsimp [evalShellTet, shellTetVerts]; module
        refine ⟨by linarith, hq₃, hq₂, by linarith, huEq, fun hLam => ?_⟩
        rw [huEq] at hLam ⊢
        rw [hCollarCollapse k j 0 (q₀ + q₁) q₃ q₂ ((1 / 2 : ℝ) * (q₁ + q₂ + q₃)) hLam]
        have hm2 : max (0 : ℝ) (min (2 * (1 / 2 * (q₁ + q₂ + q₃))) q₂) = q₂ := by
          rw [min_eq_right (by linarith), max_eq_right hq₂]
        have hm1 : max (0 : ℝ) (min (2 * (1 / 2 * (q₁ + q₂ + q₃)) - q₂) q₃) = q₃ := by
          rw [min_eq_right (by linarith), max_eq_right hq₃]
        have hm0 : max (0 : ℝ) (min (2 * (1 / 2 * (q₁ + q₂ + q₃)) - q₃ - q₂) (q₀ + q₁)) = q₁ := by
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
        rw [hm0, hm1, hm2]
        dsimp [shellTet, evalShellTet, shellTetVerts]; module
      · have hL0 : ms96_baryWeight (k, j, 1, 0) q₀ q₁ q₂ q₃ ((shellTriVerts k j 1).1, 0) +
            ms96_baryWeight (k, j, 1, 0) q₀ q₁ q₂ q₃ ((shellTriVerts k j 1).1, 1) = q₀ := by
          dsimp [ms96_baryWeight, shellTetVerts]
          simp only [Prod.mk.injEq, hDistV.1, hDistV.2.1, hz01, Ne.symm hz01,
            and_true, and_false, false_and, and_self, ↓reduceIte]; ring
        have hL1 : ms96_baryWeight (k, j, 1, 0) q₀ q₁ q₂ q₃ ((shellTriVerts k j 1).2.1, 0) +
            ms96_baryWeight (k, j, 1, 0) q₀ q₁ q₂ q₃ ((shellTriVerts k j 1).2.1, 1) = q₁ := by
          dsimp [ms96_baryWeight, shellTetVerts]
          simp only [Prod.mk.injEq, Ne.symm hDistV.1, hDistV.2.2, hz01, Ne.symm hz01,
            and_true, and_false, false_and, and_self, ↓reduceIte]; ring
        have hL2 : ms96_baryWeight (k, j, 1, 0) q₀ q₁ q₂ q₃ ((shellTriVerts k j 1).2.2, 0) +
            ms96_baryWeight (k, j, 1, 0) q₀ q₁ q₂ q₃ ((shellTriVerts k j 1).2.2, 1) = q₂ + q₃ := by
          dsimp [ms96_baryWeight, shellTetVerts]
          simp only [Prod.mk.injEq, Ne.symm hDistV.2.1, Ne.symm hDistV.2.2, hz01, Ne.symm hz01,
            and_true, and_false, false_and, and_self, ↓reduceIte]; ring
        rw [hL0, hL1, hL2]
        have huEq : (let T_base := evalShellTet (fun vl => shellVert (1 / 2) vl.1.1 vl.1.2) (k, j, 1, 0)
            q₀ • T_base.1 + q₁ • T_base.2.1 + q₂ • T_base.2.2.1 + q₃ • T_base.2.2.2) =
            q₀ • shellVert (1 / 2) (shellTriVerts k j 1).1.1 (shellTriVerts k j 1).1.2 +
            q₁ • shellVert (1 / 2) (shellTriVerts k j 1).2.1.1 (shellTriVerts k j 1).2.1.2 +
            (q₂ + q₃) • shellVert (1 / 2) (shellTriVerts k j 1).2.2.1 (shellTriVerts k j 1).2.2.2 := by
          dsimp [evalShellTet, shellTetVerts]; module
        refine ⟨hq₀, hq₁, by linarith, by linarith, huEq, fun hLam => ?_⟩
        rw [huEq] at hLam ⊢
        rw [hCollarCollapse k j 1 q₀ q₁ (q₂ + q₃) ((1 / 2 : ℝ) * q₃) hLam]
        have hm2 : max (0 : ℝ) (min (2 * (1 / 2 * q₃)) (q₂ + q₃)) = q₃ := by
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
        have hm1 : max (0 : ℝ) (min (2 * (1 / 2 * q₃) - (q₂ + q₃)) q₁) = 0 :=
          max_eq_left (le_trans (min_le_left _ _) (by linarith))
        have hm0 : max (0 : ℝ) (min (2 * (1 / 2 * q₃) - q₁ - (q₂ + q₃)) q₀) = 0 :=
          max_eq_left (le_trans (min_le_left _ _) (by linarith))
        rw [hm0, hm1, hm2]
        dsimp [shellTet, evalShellTet, shellTetVerts]; module
      · have hL0 : ms96_baryWeight (k, j, 1, 1) q₀ q₁ q₂ q₃ ((shellTriVerts k j 1).1, 0) +
            ms96_baryWeight (k, j, 1, 1) q₀ q₁ q₂ q₃ ((shellTriVerts k j 1).1, 1) = q₀ := by
          dsimp [ms96_baryWeight, shellTetVerts]
          simp only [Prod.mk.injEq, hDistV.1, hDistV.2.1, hz01, Ne.symm hz01,
            and_true, and_false, false_and, and_self, ↓reduceIte]; ring
        have hL1 : ms96_baryWeight (k, j, 1, 1) q₀ q₁ q₂ q₃ ((shellTriVerts k j 1).2.1, 0) +
            ms96_baryWeight (k, j, 1, 1) q₀ q₁ q₂ q₃ ((shellTriVerts k j 1).2.1, 1) = q₁ + q₃ := by
          dsimp [ms96_baryWeight, shellTetVerts]
          simp only [Prod.mk.injEq, Ne.symm hDistV.1, hDistV.2.2, hz01, Ne.symm hz01,
            and_true, and_false, false_and, and_self, ↓reduceIte]; ring
        have hL2 : ms96_baryWeight (k, j, 1, 1) q₀ q₁ q₂ q₃ ((shellTriVerts k j 1).2.2, 0) +
            ms96_baryWeight (k, j, 1, 1) q₀ q₁ q₂ q₃ ((shellTriVerts k j 1).2.2, 1) = q₂ := by
          dsimp [ms96_baryWeight, shellTetVerts]
          simp only [Prod.mk.injEq, Ne.symm hDistV.2.1, Ne.symm hDistV.2.2, hz01, Ne.symm hz01,
            and_true, and_false, false_and, and_self, ↓reduceIte]; ring
        rw [hL0, hL1, hL2]
        have huEq : (let T_base := evalShellTet (fun vl => shellVert (1 / 2) vl.1.1 vl.1.2) (k, j, 1, 1)
            q₀ • T_base.1 + q₁ • T_base.2.1 + q₂ • T_base.2.2.1 + q₃ • T_base.2.2.2) =
            q₀ • shellVert (1 / 2) (shellTriVerts k j 1).1.1 (shellTriVerts k j 1).1.2 +
            (q₁ + q₃) • shellVert (1 / 2) (shellTriVerts k j 1).2.1.1 (shellTriVerts k j 1).2.1.2 +
            q₂ • shellVert (1 / 2) (shellTriVerts k j 1).2.2.1 (shellTriVerts k j 1).2.2.2 := by
          dsimp [evalShellTet, shellTetVerts]; module
        refine ⟨hq₀, by linarith, hq₂, by linarith, huEq, fun hLam => ?_⟩
        rw [huEq] at hLam ⊢
        rw [hCollarCollapse k j 1 q₀ (q₁ + q₃) q₂ ((1 / 2 : ℝ) * (q₂ + q₃)) hLam]
        have hm2 : max (0 : ℝ) (min (2 * (1 / 2 * (q₂ + q₃))) q₂) = q₂ := by
          rw [min_eq_right (by linarith), max_eq_right hq₂]
        have hm1 : max (0 : ℝ) (min (2 * (1 / 2 * (q₂ + q₃)) - q₂) (q₁ + q₃)) = q₃ := by
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
        have hm0 : max (0 : ℝ) (min (2 * (1 / 2 * (q₂ + q₃)) - (q₁ + q₃) - q₂) q₀) = 0 :=
          max_eq_left (le_trans (min_le_left _ _) (by linarith))
        rw [hm0, hm1, hm2]
        dsimp [shellTet, evalShellTet, shellTetVerts]; module
      · have hL0 : ms96_baryWeight (k, j, 1, 2) q₀ q₁ q₂ q₃ ((shellTriVerts k j 1).1, 0) +
            ms96_baryWeight (k, j, 1, 2) q₀ q₁ q₂ q₃ ((shellTriVerts k j 1).1, 1) = q₀ + q₁ := by
          dsimp [ms96_baryWeight, shellTetVerts]
          simp only [Prod.mk.injEq, hDistV.1, hDistV.2.1, hz01, Ne.symm hz01,
            and_true, and_false, false_and, and_self, ↓reduceIte]; ring
        have hL1 : ms96_baryWeight (k, j, 1, 2) q₀ q₁ q₂ q₃ ((shellTriVerts k j 1).2.1, 0) +
            ms96_baryWeight (k, j, 1, 2) q₀ q₁ q₂ q₃ ((shellTriVerts k j 1).2.1, 1) = q₂ := by
          dsimp [ms96_baryWeight, shellTetVerts]
          simp only [Prod.mk.injEq, Ne.symm hDistV.1, hDistV.2.2, hz01, Ne.symm hz01,
            and_true, and_false, false_and, and_self, ↓reduceIte]; ring
        have hL2 : ms96_baryWeight (k, j, 1, 2) q₀ q₁ q₂ q₃ ((shellTriVerts k j 1).2.2, 0) +
            ms96_baryWeight (k, j, 1, 2) q₀ q₁ q₂ q₃ ((shellTriVerts k j 1).2.2, 1) = q₃ := by
          dsimp [ms96_baryWeight, shellTetVerts]
          simp only [Prod.mk.injEq, Ne.symm hDistV.2.1, Ne.symm hDistV.2.2, hz01, Ne.symm hz01,
            and_true, and_false, false_and, and_self, ↓reduceIte]; ring
        rw [hL0, hL1, hL2]
        have huEq : (let T_base := evalShellTet (fun vl => shellVert (1 / 2) vl.1.1 vl.1.2) (k, j, 1, 2)
            q₀ • T_base.1 + q₁ • T_base.2.1 + q₂ • T_base.2.2.1 + q₃ • T_base.2.2.2) =
            (q₀ + q₁) • shellVert (1 / 2) (shellTriVerts k j 1).1.1 (shellTriVerts k j 1).1.2 +
            q₂ • shellVert (1 / 2) (shellTriVerts k j 1).2.1.1 (shellTriVerts k j 1).2.1.2 +
            q₃ • shellVert (1 / 2) (shellTriVerts k j 1).2.2.1 (shellTriVerts k j 1).2.2.2 := by
          dsimp [evalShellTet, shellTetVerts]; module
        refine ⟨by linarith, hq₂, hq₃, by linarith, huEq, fun hLam => ?_⟩
        rw [huEq] at hLam ⊢
        rw [hCollarCollapse k j 1 (q₀ + q₁) q₂ q₃ ((1 / 2 : ℝ) * (q₁ + q₂ + q₃)) hLam]
        have hm2 : max (0 : ℝ) (min (2 * (1 / 2 * (q₁ + q₂ + q₃))) q₃) = q₃ := by
          rw [min_eq_right (by linarith), max_eq_right hq₃]
        have hm1 : max (0 : ℝ) (min (2 * (1 / 2 * (q₁ + q₂ + q₃)) - q₃) q₂) = q₂ := by
          rw [min_eq_right (by linarith), max_eq_right hq₂]
        have hm0 : max (0 : ℝ) (min (2 * (1 / 2 * (q₁ + q₂ + q₃)) - q₂ - q₃) (q₀ + q₁)) = q₁ := by
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
        rw [hm0, hm1, hm2]
        dsimp [shellTet, evalShellTet, shellTetVerts]; module
    exact ⟨⟨hS4_1, hS4_2, hS4_3, hS4_4, hS4_5⟩, ⟨hS5_1, hS5_2⟩⟩
  have hS2 := hS2_fn ()
  have hS3 := hS3_fn ()
  have hS4_S5 := hS4_S5_fn ()
  clear hS2_fn hS3_fn hS4_S5_fn
  have hFin2 : ∀ x : Fin 2, x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by decide
  have hFin3 : ∀ x : Fin 3,
      x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by decide
  have hConvBound : ∀ {a b x y t : ℝ}, a ≤ x → x ≤ b → a ≤ y → y ≤ b → 0 ≤ t → t ≤ 1 →
      a ≤ (1 - t) * x + t * y ∧ (1 - t) * x + t * y ≤ b := by
    intro a b x y t hx1 hx2 hy1 hy2 ht0 ht1
    have h1t : 0 ≤ 1 - t := by linarith
    refine ⟨?_, ?_⟩
    · calc a = (1 - t) * a + t * a := by ring
        _ ≤ (1 - t) * x + t * y :=
          add_le_add (mul_le_mul_of_nonneg_left hx1 h1t) (mul_le_mul_of_nonneg_left hy1 ht0)
    · calc (1 - t) * x + t * y
        ≤ (1 - t) * b + t * b :=
          add_le_add (mul_le_mul_of_nonneg_left hx2 h1t) (mul_le_mul_of_nonneg_left hy2 ht0)
        _ = b := by ring
  have hNodupFlat : ∀ {α β : Type} (L : List α) (f : α → List β),
      L.Nodup → (∀ a ∈ L, (f a).Nodup) →
      (∀ a₁ ∈ L, ∀ a₂ ∈ L, a₁ ≠ a₂ → ∀ y ∈ f a₁, y ∉ f a₂) →
      (L.flatMap f).Nodup := by
    intro α β L f
    induction L with
    | nil => intro _ _ _; exact List.nodup_nil
    | cons a rest ih =>
      intro hL hf hDisj
      rw [List.nodup_cons] at hL
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hf a List.mem_cons_self,
        ih hL.2 (fun x hx => hf x (List.mem_cons_of_mem _ hx))
          (fun x₁ hx₁ x₂ hx₂ hne =>
            hDisj x₁ (List.mem_cons_of_mem _ hx₁) x₂ (List.mem_cons_of_mem _ hx₂) hne),
        ?_⟩
      intro y hy₁ _ hy₂ hEq; subst hEq
      rcases List.mem_flatMap.mp hy₂ with ⟨a₂, ha₂, hya₂⟩
      have hne : a ≠ a₂ := fun h => hL.1 (h ▸ ha₂)
      exact hDisj a List.mem_cons_self a₂ (List.mem_cons_of_mem _ ha₂) hne y hy₁ hya₂
  have hNodupAll : allShellIndices.Nodup := by
    dsimp [allShellIndices]
    refine hNodupFlat _ _ (List.nodup_finRange 4) (fun k _ => ?_) (fun k₁ _ k₂ _ hne y hy₁ hy₂ => ?_)
    · refine hNodupFlat _ _ (List.nodup_finRange 4) (fun j _ => ?_) (fun j₁ _ j₂ _ hne y hy₁ hy₂ => ?_)
      · refine hNodupFlat _ _ (List.nodup_finRange 2) (fun h _ => ?_) (fun h₁ _ h₂ _ hne y hy₁ hy₂ => ?_)
        · exact (List.nodup_finRange 3).map (fun m₁ m₂ hm => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hm).2).2).2)
        · rcases List.mem_map.mp hy₁ with ⟨_, _, rfl⟩
          rcases List.mem_map.mp hy₂ with ⟨_, _, hEq⟩
          exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2).1.symm
      · rcases List.mem_flatMap.mp hy₁ with ⟨_, _, hy₁'⟩
        rcases List.mem_map.mp hy₁' with ⟨_, _, rfl⟩
        rcases List.mem_flatMap.mp hy₂ with ⟨_, _, hy₂'⟩
        rcases List.mem_map.mp hy₂' with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj (Prod.mk.inj hEq).2).1.symm
    · rcases List.mem_flatMap.mp hy₁ with ⟨_, _, hy₁'⟩
      rcases List.mem_flatMap.mp hy₁' with ⟨_, _, hy₁''⟩
      rcases List.mem_map.mp hy₁'' with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp hy₂ with ⟨_, _, hy₂'⟩
      rcases List.mem_flatMap.mp hy₂' with ⟨_, _, hy₂''⟩
      rcases List.mem_map.mp hy₂'' with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  have hMemAll : ∀ idx : ShellIdx, idx ∈ allShellIndices := by
    rintro ⟨k, j, h, m⟩
    exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
      List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
        List.mem_flatMap.mpr ⟨h, List.mem_finRange h,
          List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩⟩⟩⟩
  have hTriDist : ∀ (k j : Fin 4) (h : Fin 2),
      let vp := shellTriVerts k j h
      vp.1 ≠ vp.2.1 ∧ vp.1 ≠ vp.2.2 ∧ vp.2.1 ≠ vp.2.2 := by decide
  obtain ⟨hTetBary, _, hSymProps, hSVProps, hDetSigns, hSymPerm⟩ := hS2
  obtain ⟨hContSym, hSymInvDist, hSymLin, ⟨L_sym, hDetLsym, hSymEqL⟩, hSymTet⟩ := hSymProps
  obtain ⟨hPrismDist, hShellCovUniq⟩ := hS3
  obtain ⟨⟨hBdryTriCov, hLamEval, hρ_id, hρ_comp, hρ_maps⟩, ⟨hCollarFwd0, hCollarBwd0⟩⟩ := hS4_S5
  have hDelta2D : ∀ {E : Type} [AddCommGroup E] (v₀ : Fin 4 × Fin 4) (c : E),
      (∑ k : Fin 4, ∑ j : Fin 4, if (k, j) = v₀ then c else 0) = c := by
    intro E _ ⟨k₀, j₀⟩ c
    have h1 : ∀ k : Fin 4,
        (∑ j : Fin 4, if (k, j) = (k₀, j₀) then c else 0) =
          if k = k₀ then c else 0 := by
      intro k
      by_cases hk : k = k₀
      · subst hk; simp only [Prod.mk.injEq, true_and, ↓reduceIte, Fintype.sum_ite_eq']
      · simp only [Prod.mk.injEq, hk, false_and, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [h1, Fintype.sum_ite_eq']
  have hCollapse3 : ∀ {E : Type} [AddCommGroup E]
      (v₀ v₁ v₂ : Fin 4 × Fin 4)
      (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
      (g₀ g₁ g₂ : E),
      (∑ k : Fin 4, ∑ j : Fin 4,
        if (k, j) = v₀ then g₀
        else if (k, j) = v₁ then g₁
        else if (k, j) = v₂ then g₂
        else 0) = g₀ + g₁ + g₂ := by
    intro E _ v₀ v₁ v₂ h01 h02 h12 g₀ g₁ g₂
    have hSplit : ∀ k j : Fin 4,
        (if (k, j) = v₀ then g₀
         else if (k, j) = v₁ then g₁
         else if (k, j) = v₂ then g₂
         else 0) =
          (if (k, j) = v₀ then g₀ else 0) +
          (if (k, j) = v₁ then g₁ else 0) +
          (if (k, j) = v₂ then g₂ else 0) := by
      intro k j
      by_cases e0 : (k, j) = v₀
      · subst e0; simp only [↓reduceIte, h01, h02, add_zero]
      · by_cases e1 : (k, j) = v₁
        · subst e1; simp only [e0, ↓reduceIte, h12, zero_add, add_zero]
        · by_cases e2 : (k, j) = v₂
          · subst e2; simp only [e0, e1, ↓reduceIte, zero_add]
          · simp only [e0, e1, e2, ↓reduceIte, add_zero]
    simp_rw [hSplit, Finset.sum_add_distrib]
    rw [hDelta2D v₀ g₀, hDelta2D v₁ g₁, hDelta2D v₂ g₂]
  have hRescaleOnTri : ∀ (r₁ r₂ : ℝ), r₁ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ (k j : Fin 4) (h : Fin 2) (b₀ b₁ b₂ : ℝ),
        0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → b₀ + b₁ + b₂ = 1 →
        let vp := shellTriVerts k j h
        let u := b₀ • shellVert r₁ vp.1.1 vp.1.2 + b₁ • shellVert r₁ vp.2.1.1 vp.2.1.2 +
                 b₂ • shellVert r₁ vp.2.2.1 vp.2.2.2
        modelBdryRescale r₁ r₂ u =
          b₀ • shellVert r₂ vp.1.1 vp.1.2 + b₁ • shellVert r₂ vp.2.1.1 vp.2.1.2 +
          b₂ • shellVert r₂ vp.2.2.1 vp.2.2.2 := by
    intro r₁ r₂ hr₁ k j h b₀ b₁ b₂ hb₀ hb₁ hb₂ hbsum
    dsimp only
    let vp := shellTriVerts k j h
    let u := b₀ • shellVert r₁ vp.1.1 vp.1.2 + b₁ • shellVert r₁ vp.2.1.1 vp.2.1.2 +
             b₂ • shellVert r₁ vp.2.2.1 vp.2.2.2
    have hLam := (hLamEval r₁ hr₁ k j h b₀ b₁ b₂ hb₀ hb₁ hb₂ hbsum).2
    have hDistV := hTriDist k j h
    dsimp only [modelBdryRescale]
    have hTerm : ∀ k' j' : Fin 4,
        shellLambda r₁ u k' j' • shellVert r₂ k' j' =
          if (k', j') = vp.1 then b₀ • shellVert r₂ vp.1.1 vp.1.2
          else if (k', j') = vp.2.1 then b₁ • shellVert r₂ vp.2.1.1 vp.2.1.2
          else if (k', j') = vp.2.2 then b₂ • shellVert r₂ vp.2.2.1 vp.2.2.2
          else 0 := by
      intro k' j'
      rw [hLam k' j']
      by_cases e0 : (k', j') = vp.1
      · rcases Prod.mk.inj e0 with ⟨hk', hj'⟩
        rw [if_pos e0, if_pos e0, hk', hj']
      · by_cases e1 : (k', j') = vp.2.1
        · rcases Prod.mk.inj e1 with ⟨hk', hj'⟩
          rw [if_neg e0, if_pos e1, if_neg e0, if_pos e1, hk', hj']
        · by_cases e2 : (k', j') = vp.2.2
          · rcases Prod.mk.inj e2 with ⟨hk', hj'⟩
            rw [if_neg e0, if_neg e1, if_pos e2, if_neg e0, if_neg e1, if_pos e2, hk', hj']
          · rw [if_neg e0, if_neg e1, if_neg e2, if_neg e0, if_neg e1, if_neg e2, zero_smul]
    rw [Finset.sum_congr rfl (fun k' _ => Finset.sum_congr rfl (fun j' _ => hTerm k' j'))]
    exact hCollapse3 vp.1 vp.2.1 vp.2.2 hDistV.1 hDistV.2.1 hDistV.2.2 _ _ _
  have hLay1Sum : ∀ (idx : ShellIdx) (b₀ b₁ b₂ b₃ : ℝ),
      (∑ k' : Fin 4, ∑ j' : Fin 4, ms96_baryWeight idx b₀ b₁ b₂ b₃ ((k', j'), ⟨1, by decide⟩)) =
        let (_, _, h, m) := idx
        if h.val = 0 then
          if m.val = 0 then b₂ else if m.val = 1 then b₂ + b₃ else b₁ + b₂ + b₃
        else
          if m.val = 0 then b₃ else if m.val = 1 then b₂ + b₃ else b₁ + b₂ + b₃ := by
    intro ⟨k, j, h, m⟩ b₀ b₁ b₂ b₃
    have hSingle : ∀ (vl₀ : ShellVertLay) (c : ℝ),
        (∑ k' : Fin 4, ∑ j' : Fin 4,
          if (((k', j'), (⟨1, by decide⟩ : Fin 2)) : ShellVertLay) = vl₀ then c else 0) =
          if vl₀.2 = ⟨1, by decide⟩ then c else 0 := by
      rintro ⟨⟨k₀, j₀⟩, l₀⟩ c
      by_cases hl : l₀ = ⟨1, by decide⟩
      · subst hl
        have hEqP : ∀ k' j' : Fin 4,
            ((((k', j'), (⟨1, by decide⟩ : Fin 2)) : ShellVertLay) = ((k₀, j₀), ⟨1, by decide⟩)) ↔
              ((k', j') = (k₀, j₀)) :=
          fun _ _ => ⟨fun h => (Prod.mk.inj h).1, fun h => Prod.ext h rfl⟩
        simp only [hEqP, ↓reduceIte]
        exact hDelta2D (k₀, j₀) c
      · rw [if_neg hl]
        simp only [Prod.mk.injEq, Ne.symm hl, and_false, ↓reduceIte, Finset.sum_const_zero]
    dsimp only [ms96_baryWeight]
    simp only [Finset.sum_add_distrib, hSingle]
    rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
      (dsimp [shellTetVerts]; norm_num; try ring)
  have hTauBounds : ∀ (idx : ShellIdx) (b₀ b₁ b₂ b₃ : ℝ),
      0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
      let τ := ∑ k' : Fin 4, ∑ j' : Fin 4,
        ms96_baryWeight idx b₀ b₁ b₂ b₃ ((k', j'), ⟨1, by decide⟩)
      0 ≤ τ ∧ τ ≤ 1 := by
    rintro ⟨k, j, h, m⟩ b₀ b₁ b₂ b₃ hb₀ hb₁ hb₂ hb₃ hbsum
    dsimp only; rw [hLay1Sum]
    rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl <;>
      exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  have hPartShell : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ < 1 →
      IsPolyCellPartition (plTorusShell r₁ r₂)
        (allShellIndices.map (fun idx => tetCell (shellTet r₁ r₂ idx))) := by
    intro r₁ r₂ hr₁ hr₁₂ hr₂
    have hr₂_pos : 0 < r₂ := lt_trans hr₁ hr₁₂
    have hr₁_lt1 : r₁ < 1 := lt_trans hr₁₂ hr₂
    let cells := allShellIndices.map (fun idx => tetCell (shellTet r₁ r₂ idx))
    refine ⟨?_, ?_, ?_⟩
    · rintro H hH
      rcases List.mem_map.mp hH with ⟨idx, hIdx, rfl⟩
      exact (hTetBary _ (hDetSigns r₁ r₂ hr₁ hr₁₂ hr₂ idx hIdx).1).2.2.2.2.1
    · intro i j hij
      have hi_lt : i.val < allShellIndices.length := by simpa [cells] using i.isLt
      have hj_lt : j.val < allShellIndices.length := by simpa [cells] using j.isLt
      simp only [cells, Fin.getElem_fin, List.getElem_map]
      let idx₁ := allShellIndices[i.val]'hi_lt
      let idx₂ := allShellIndices[j.val]'hj_lt
      have hIdxNe : idx₁ ≠ idx₂ := fun hEq =>
        hij (Fin.ext ((List.Nodup.getElem_inj_iff hNodupAll).mp hEq))
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hT1 := hTetBary (shellTet r₁ r₂ idx₁)
        (hDetSigns r₁ r₂ hr₁ hr₁₂ hr₂ idx₁ (List.getElem_mem _)).1
      have hT2 := hTetBary (shellTet r₁ r₂ idx₂)
        (hDetSigns r₁ r₂ hr₁ hr₁₂ hr₂ idx₂ (List.getElem_mem _)).1
      obtain ⟨hb0, hb1, hb2, hb3⟩ := hT1.2.2.2.1 x hx₁
      obtain ⟨hc0, hc1, hc2, hc3⟩ := hT2.2.2.2.1 x hx₂
      obtain ⟨hbSum, hx1Eq⟩ := hT1.1 x
      obtain ⟨hcSum, hx2Eq⟩ := hT2.1 x
      exact (hShellCovUniq r₁ r₂ hr₁ hr₁₂ hr₂).2.2 idx₁ idx₂
        _ _ _ _ _ _ _ _ hIdxNe hb0 hb1 hb2 hb3 hbSum hc0 hc1 hc2 hc3 hcSum
        (hx1Eq.symm.trans hx2Eq)
    · ext x
      simp only [cells, List.mem_map, Set.mem_setOf_eq]
      constructor
      · intro hx
        obtain ⟨idx, hIdx, b₀, b₁, b₂, b₃, hb0, hb1, hb2, hb3, hbsum, hxEq⟩ :=
          (hShellCovUniq r₁ r₂ hr₁ hr₁₂ hr₂).1 x hx
        have hT := hTetBary (shellTet r₁ r₂ idx) (hDetSigns r₁ r₂ hr₁ hr₁₂ hr₂ idx hIdx).1
        have hB := hT.2.1 b₀ b₁ b₂ b₃ hbsum
        dsimp only at hB hxEq
        rw [← hxEq] at hB
        exact ⟨_, ⟨idx, hIdx, rfl⟩,
          (hT.2.2.1 x).mpr ⟨hB.1 ▸ hb0, hB.2.1 ▸ hb1, hB.2.2.1 ▸ hb2, hB.2.2.2 ▸ hb3⟩⟩
      · rintro ⟨_, ⟨idx, hIdx, rfl⟩, hx⟩
        have hT := hTetBary (shellTet r₁ r₂ idx) (hDetSigns r₁ r₂ hr₁ hr₁₂ hr₂ idx hIdx).1
        obtain ⟨hb0, hb1, hb2, hb3⟩ := (hT.2.2.1 x).mp hx
        obtain ⟨hbSum, hxRec⟩ := hT.1 x
        have hd := hPrismDist r₁ r₂ idx _ _ _ _ hr₁ hr₁_lt1 hr₂_pos hr₂ hb0 hb1 hb2 hb3 hbSum
        dsimp only at hd
        rw [← hxRec] at hd
        obtain ⟨hτ0, hτ1⟩ := hTauBounds idx _ _ _ _ hb0 hb1 hb2 hb3 hbSum
        have hCommTau : ∀ τ : ℝ, r₁ * (1 - τ) + r₂ * τ = (1 - τ) * r₁ + τ * r₂ := fun _ => by ring
        change r₁ ≤ plTorusDist x ∧ plTorusDist x ≤ r₂
        rw [hd, hCommTau]
        exact hConvBound le_rfl (le_of_lt hr₁₂) (le_of_lt hr₁₂) le_rfl hτ0 hτ1
  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
      ext x; simp [polyCellSet]
    rw [hEq]
    exact isClosed_biInter fun p _ =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hContUnionCells : ∀ (F : R3 → R3) (L : List PolyCell3),
      (∀ H ∈ L, ContinuousOn F (polyCellSet H)) →
      IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} ∧
      ContinuousOn F {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro F L
    induction L with
    | nil =>
      intro _
      have hEmpty : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hEmpty]
      exact ⟨isClosed_empty, continuousOn_empty F⟩
    | cons H₀ rest ih =>
      intro hContL
      obtain ⟨hClRest, hContRest⟩ := ih (fun H hH => hContL H (List.mem_cons_of_mem _ hH))
      have hEqU : {x : R3 | ∃ H ∈ H₀ :: rest, x ∈ polyCellSet H} =
          polyCellSet H₀ ∪ {x : R3 | ∃ H ∈ rest, x ∈ polyCellSet H} := by
        ext x; simp [List.mem_cons, or_and_right, exists_or]
      rw [hEqU]
      exact ⟨(hClosedCell H₀).union hClRest,
        (hContL H₀ List.mem_cons_self).union_of_isClosed hContRest (hClosedCell H₀) hClRest⟩
  have hSimpMaster : ∀ {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < 1)
      (Q : ShellVertLay → R3),
      (∀ idx ∈ allShellIndices,
        Set.EqOn (shellSimplicialMap r₁ r₂ Q)
          (tetAffineMap (shellTet r₁ r₂ idx) (evalShellTet Q idx))
          (polyCellSet (tetCell (shellTet r₁ r₂ idx)))) ∧
      (∀ (idx : ShellIdx) (b₀ b₁ b₂ b₃ : ℝ),
        0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
        let T := shellTet r₁ r₂ idx
        let S := evalShellTet Q idx
        shellSimplicialMap r₁ r₂ Q (b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2) =
          b₀ • S.1 + b₁ • S.2.1 + b₂ • S.2.2.1 + b₃ • S.2.2.2) ∧
      IsPiecewiseAffineMapOn (plTorusShell r₁ r₂) (shellSimplicialMap r₁ r₂ Q) ∧
      (∀ σ : ℝ, (∀ idx ∈ allShellIndices, 0 < σ * tetDet (evalShellTet Q idx)) →
        HasOrientedPAOn σ (plTorusShell r₁ r₂) (shellSimplicialMap r₁ r₂ Q)) := by
    intro r₁ r₂ hr₁ hr₁₂ hr₂ Q
    have hEqCell : ∀ idx ∈ allShellIndices,
        Set.EqOn (shellSimplicialMap r₁ r₂ Q)
          (tetAffineMap (shellTet r₁ r₂ idx) (evalShellTet Q idx))
          (polyCellSet (tetCell (shellTet r₁ r₂ idx))) := by
      intro idx hIdx x hx
      dsimp only [shellSimplicialMap]
      split
      · next idx₀ hFind =>
        have hMem₀ : idx₀ ∈ allShellIndices := List.mem_of_find?_eq_some hFind
        have hx₀ : x ∈ polyCellSet (tetCell (shellTet r₁ r₂ idx₀)) := by
          have hDec := @List.find?_some ShellIdx
            (fun idx => @decide (x ∈ polyCellSet (tetCell (shellTet r₁ r₂ idx)))
              (Classical.propDecidable _))
            idx₀ allShellIndices hFind
          exact @of_decide_eq_true _ (Classical.propDecidable _) hDec
        have hT := hTetBary (shellTet r₁ r₂ idx) (hDetSigns r₁ r₂ hr₁ hr₁₂ hr₂ idx hIdx).1
        have hT₀ := hTetBary (shellTet r₁ r₂ idx₀) (hDetSigns r₁ r₂ hr₁ hr₁₂ hr₂ idx₀ hMem₀).1
        obtain ⟨hb0, hb1, hb2, hb3⟩ := (hT.2.2.1 x).mp hx
        obtain ⟨hc0, hc1, hc2, hc3⟩ := (hT₀.2.2.1 x).mp hx₀
        obtain ⟨hbSum, hxRec⟩ := hT.1 x
        obtain ⟨hcSum, hx₀Rec⟩ := hT₀.1 x
        have hW : ms96_baryWeight idx₀
              (tetBary0 (shellTet r₁ r₂ idx₀) x) (tetBary1 (shellTet r₁ r₂ idx₀) x)
              (tetBary2 (shellTet r₁ r₂ idx₀) x) (tetBary3 (shellTet r₁ r₂ idx₀) x) =
            ms96_baryWeight idx
              (tetBary0 (shellTet r₁ r₂ idx) x) (tetBary1 (shellTet r₁ r₂ idx) x)
              (tetBary2 (shellTet r₁ r₂ idx) x) (tetBary3 (shellTet r₁ r₂ idx) x) := by
          ext vl
          exact (hShellCovUniq r₁ r₂ hr₁ hr₁₂ hr₂).2.1 idx₀ idx _ _ _ _ _ _ _ _
            hc0 hc1 hc2 hc3 hcSum hb0 hb1 hb2 hb3 hbSum (hx₀Rec.symm.trans hxRec) vl
        rw [hT₀.2.2.2.2.2.2 idx₀ Q x, hT.2.2.2.2.2.2 idx Q x, hW]
      · next hNone =>
        exfalso
        have hFalse := List.find?_eq_none.mp hNone idx hIdx
        simp [hx] at hFalse
    have hEvalComb : ∀ (idx : ShellIdx) (b₀ b₁ b₂ b₃ : ℝ),
        0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
        let T := shellTet r₁ r₂ idx
        let S := evalShellTet Q idx
        shellSimplicialMap r₁ r₂ Q (b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2) =
          b₀ • S.1 + b₁ • S.2.1 + b₂ • S.2.2.1 + b₃ • S.2.2.2 := by
      intro idx b₀ b₁ b₂ b₃ hb0 hb1 hb2 hb3 hbsum
      dsimp only
      let T := shellTet r₁ r₂ idx
      let x := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
      have hT := hTetBary T (hDetSigns r₁ r₂ hr₁ hr₁₂ hr₂ idx (hMemAll idx)).1
      have hB := hT.2.1 b₀ b₁ b₂ b₃ hbsum
      dsimp only at hB
      have hxMem : x ∈ polyCellSet (tetCell T) :=
        (hT.2.2.1 x).mpr ⟨hB.1 ▸ hb0, hB.2.1 ▸ hb1, hB.2.2.1 ▸ hb2, hB.2.2.2 ▸ hb3⟩
      rw [hEqCell idx (hMemAll idx) hxMem, (hT.2.2.2.2.2.1 (evalShellTet Q idx)).2 x,
          hB.1, hB.2.1, hB.2.2.1, hB.2.2.2]
    let cells := allShellIndices.map (fun idx => tetCell (shellTet r₁ r₂ idx))
    have hPart := hPartShell r₁ r₂ hr₁ hr₁₂ hr₂
    have hContSimp : ContinuousOn (shellSimplicialMap r₁ r₂ Q) (plTorusShell r₁ r₂) := by
      rw [hPart.2.2]
      refine (hContUnionCells (shellSimplicialMap r₁ r₂ Q) cells ?_).2
      intro H hH
      rcases List.mem_map.mp hH with ⟨idx, hIdx, rfl⟩
      exact (tetAffineMap (shellTet r₁ r₂ idx)
        (evalShellTet Q idx)).continuous_of_finiteDimensional.continuousOn.congr
        (hEqCell idx hIdx)
    have hPA : IsPiecewiseAffineMapOn (plTorusShell r₁ r₂) (shellSimplicialMap r₁ r₂ Q) := by
      refine ⟨hContSimp, cells, hPart, ?_⟩
      intro H hH
      rcases List.mem_map.mp hH with ⟨idx, hIdx, rfl⟩
      exact ⟨tetAffineMap (shellTet r₁ r₂ idx) (evalShellTet Q idx), hEqCell idx hIdx⟩
    have hOri : ∀ σ : ℝ, (∀ idx ∈ allShellIndices, 0 < σ * tetDet (evalShellTet Q idx)) →
        HasOrientedPAOn σ (plTorusShell r₁ r₂) (shellSimplicialMap r₁ r₂ Q) := by
      intro σ hPosS
      refine ⟨hContSimp, cells, hPart, ?_⟩
      intro H hH
      rcases List.mem_map.mp hH with ⟨idx, hIdx, rfl⟩
      have hDetT := (hDetSigns r₁ r₂ hr₁ hr₁₂ hr₂ idx hIdx).1
      have hDetAff :=
        ((hTetBary (shellTet r₁ r₂ idx) hDetT).2.2.2.2.2.1 (evalShellTet Q idx)).1
      refine ⟨tetAffineMap (shellTet r₁ r₂ idx) (evalShellTet Q idx), ?_, hEqCell idx hIdx⟩
      rw [hDetAff, ← mul_div_assoc]
      exact div_pos (hPosS idx hIdx) hDetT
    exact ⟨hEqCell, hEvalComb, hPA, hOri⟩
  let Q_pair : ℝ → ℝ → ShellVertLay → R3 :=
    fun r_a r_b vl => shellVert (if vl.2.val = 0 then r_a else r_b) vl.1.1 vl.1.2
  have hSimpBdry : ∀ {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < 1)
      (r_a r_b : ℝ),
      (∀ u ∈ plTorusBdry r₁,
        shellSimplicialMap r₁ r₂ (Q_pair r_a r_b) u = modelBdryRescale r₁ r_a u) ∧
      (∀ u ∈ plTorusBdry r₂,
        shellSimplicialMap r₁ r₂ (Q_pair r_a r_b) u = modelBdryRescale r₂ r_b u) := by
    intro r₁ r₂ hr₁ hr₁₂ hr₂ r_a r_b
    have hr₂_pos : 0 < r₂ := lt_trans hr₁ hr₁₂
    have hr₁_lt1 : r₁ < 1 := lt_trans hr₁₂ hr₂
    have hdr : r₂ - r₁ ≠ 0 := ne_of_gt (sub_pos.mpr hr₁₂)
    have hr₁_Ioo : r₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr₁, hr₁_lt1⟩
    have hr₂_Ioo : r₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr₂_pos, hr₂⟩
    refine ⟨?_, ?_⟩
    · intro u hu
      have hu_shell : u ∈ plTorusShell r₁ r₂ := by
        have hd : plTorusDist u = r₁ := hu
        exact ⟨le_of_eq hd.symm, by linarith⟩
      obtain ⟨⟨k, j, h, m⟩, _, b₀, b₁, b₂, b₃, hb0, hb1, hb2, hb3, hbsum, huEq⟩ :=
        (hShellCovUniq r₁ r₂ hr₁ hr₁₂ hr₂).1 u hu_shell
      dsimp only at huEq
      have hd_u : plTorusDist u = r₁ := hu
      have hd_prism :=
        hPrismDist r₁ r₂ (k, j, h, m) b₀ b₁ b₂ b₃ hr₁ hr₁_lt1 hr₂_pos hr₂ hb0 hb1 hb2 hb3 hbsum
      dsimp only at hd_prism
      rw [← huEq, hd_u] at hd_prism
      have hTau0 : (∑ k' : Fin 4, ∑ j' : Fin 4,
          ms96_baryWeight (k, j, h, m) b₀ b₁ b₂ b₃ ((k', j'), ⟨1, by decide⟩)) = 0 := by
        have : (r₂ - r₁) * (∑ k' : Fin 4, ∑ j' : Fin 4,
          ms96_baryWeight (k, j, h, m) b₀ b₁ b₂ b₃ ((k', j'), ⟨1, by decide⟩)) = 0 := by
          linarith [hd_prism]
        exact (mul_eq_zero.mp this).resolve_left hdr
      rw [hLay1Sum] at hTau0
      rw [huEq, (hSimpMaster hr₁ hr₁₂ hr₂ (Q_pair r_a r_b)).2.1
        (k, j, h, m) b₀ b₁ b₂ b₃ hb0 hb1 hb2 hb3 hbsum]
      change (let S := shellTet r_a r_b (k, j, h, m)
              b₀ • S.1 + b₁ • S.2.1 + b₂ • S.2.2.1 + b₃ • S.2.2.2) =
        modelBdryRescale r₁ r_a
          (let T := shellTet r₁ r₂ (k, j, h, m)
           b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2)
      rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl
      · dsimp at hTau0; subst hTau0
        have h1 := hRescaleOnTri r₁ r_a hr₁_Ioo k j 0 b₀ b₁ b₃ hb0 hb1 hb3 (by linarith)
        dsimp [shellTet, evalShellTet, shellTetVerts] at h1 ⊢
        simpa only [zero_smul, add_zero] using h1.symm
      · dsimp at hTau0
        have hb2_0 : b₂ = 0 := by linarith
        have hb3_0 : b₃ = 0 := by linarith
        subst hb2_0; subst hb3_0
        have h1 := hRescaleOnTri r₁ r_a hr₁_Ioo k j 0 b₀ b₁ 0 hb0 hb1 le_rfl (by linarith)
        dsimp [shellTet, evalShellTet, shellTetVerts] at h1 ⊢
        simpa only [zero_smul, add_zero] using h1.symm
      · dsimp at hTau0
        have hb1_0 : b₁ = 0 := by linarith
        have hb2_0 : b₂ = 0 := by linarith
        have hb3_0 : b₃ = 0 := by linarith
        subst hb1_0; subst hb2_0; subst hb3_0
        have h1 := hRescaleOnTri r₁ r_a hr₁_Ioo k j 0 b₀ 0 0 hb0 le_rfl le_rfl (by linarith)
        dsimp [shellTet, evalShellTet, shellTetVerts] at h1 ⊢
        simpa only [zero_smul, add_zero] using h1.symm
      · dsimp at hTau0; subst hTau0
        have h1 := hRescaleOnTri r₁ r_a hr₁_Ioo k j 1 b₀ b₁ b₂ hb0 hb1 hb2 (by linarith)
        dsimp [shellTet, evalShellTet, shellTetVerts] at h1 ⊢
        simpa only [zero_smul, add_zero] using h1.symm
      · dsimp at hTau0
        have hb2_0 : b₂ = 0 := by linarith
        have hb3_0 : b₃ = 0 := by linarith
        subst hb2_0; subst hb3_0
        have h1 := hRescaleOnTri r₁ r_a hr₁_Ioo k j 1 b₀ b₁ 0 hb0 hb1 le_rfl (by linarith)
        dsimp [shellTet, evalShellTet, shellTetVerts] at h1 ⊢
        simpa only [zero_smul, add_zero] using h1.symm
      · dsimp at hTau0
        have hb1_0 : b₁ = 0 := by linarith
        have hb2_0 : b₂ = 0 := by linarith
        have hb3_0 : b₃ = 0 := by linarith
        subst hb1_0; subst hb2_0; subst hb3_0
        have h1 := hRescaleOnTri r₁ r_a hr₁_Ioo k j 1 b₀ 0 0 hb0 le_rfl le_rfl (by linarith)
        dsimp [shellTet, evalShellTet, shellTetVerts] at h1 ⊢
        simpa only [zero_smul, add_zero] using h1.symm
    · intro u hu
      have hu_shell : u ∈ plTorusShell r₁ r₂ := by
        have hd : plTorusDist u = r₂ := hu
        exact ⟨by linarith, le_of_eq hd⟩
      obtain ⟨⟨k, j, h, m⟩, _, b₀, b₁, b₂, b₃, hb0, hb1, hb2, hb3, hbsum, huEq⟩ :=
        (hShellCovUniq r₁ r₂ hr₁ hr₁₂ hr₂).1 u hu_shell
      dsimp only at huEq
      have hd_u : plTorusDist u = r₂ := hu
      have hd_prism :=
        hPrismDist r₁ r₂ (k, j, h, m) b₀ b₁ b₂ b₃ hr₁ hr₁_lt1 hr₂_pos hr₂ hb0 hb1 hb2 hb3 hbsum
      dsimp only at hd_prism
      rw [← huEq, hd_u] at hd_prism
      have hTau1 : (∑ k' : Fin 4, ∑ j' : Fin 4,
          ms96_baryWeight (k, j, h, m) b₀ b₁ b₂ b₃ ((k', j'), ⟨1, by decide⟩)) = 1 := by
        have : (r₂ - r₁) * (1 - ∑ k' : Fin 4, ∑ j' : Fin 4,
          ms96_baryWeight (k, j, h, m) b₀ b₁ b₂ b₃ ((k', j'), ⟨1, by decide⟩)) = 0 := by
          linarith [hd_prism]
        linarith [(mul_eq_zero.mp this).resolve_left hdr]
      rw [hLay1Sum] at hTau1
      rw [huEq, (hSimpMaster hr₁ hr₁₂ hr₂ (Q_pair r_a r_b)).2.1
        (k, j, h, m) b₀ b₁ b₂ b₃ hb0 hb1 hb2 hb3 hbsum]
      change (let S := shellTet r_a r_b (k, j, h, m)
              b₀ • S.1 + b₁ • S.2.1 + b₂ • S.2.2.1 + b₃ • S.2.2.2) =
        modelBdryRescale r₂ r_b
          (let T := shellTet r₁ r₂ (k, j, h, m)
           b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2)
      rcases hFin2 h with rfl | rfl <;> rcases hFin3 m with rfl | rfl | rfl
      · dsimp at hTau1
        have hb0_0 : b₀ = 0 := by linarith
        have hb1_0 : b₁ = 0 := by linarith
        have hb3_0 : b₃ = 0 := by linarith
        subst hb0_0; subst hb1_0; subst hb3_0
        have h1 := hRescaleOnTri r₂ r_b hr₂_Ioo k j 0 0 0 b₂ le_rfl le_rfl hb2 (by linarith)
        dsimp [shellTet, evalShellTet, shellTetVerts] at h1 ⊢
        simpa only [zero_smul, zero_add, add_zero] using h1.symm
      · dsimp at hTau1
        have hb0_0 : b₀ = 0 := by linarith
        have hb1_0 : b₁ = 0 := by linarith
        subst hb0_0; subst hb1_0
        have h1 := hRescaleOnTri r₂ r_b hr₂_Ioo k j 0 0 b₂ b₃ le_rfl hb2 hb3 (by linarith)
        dsimp [shellTet, evalShellTet, shellTetVerts] at h1 ⊢
        simpa only [zero_smul, zero_add] using h1.symm
      · dsimp at hTau1
        have hb0_0 : b₀ = 0 := by linarith
        subst hb0_0
        have h1 := hRescaleOnTri r₂ r_b hr₂_Ioo k j 0 b₁ b₃ b₂ hb1 hb3 hb2 (by linarith)
        dsimp [shellTet, evalShellTet, shellTetVerts] at h1 ⊢
        simp only [zero_smul, zero_add] at h1 ⊢
        have hCommT : b₁ • shellVert r₂ (shellTriVerts k j 0).1.1 (shellTriVerts k j 0).1.2 +
            b₂ • shellVert r₂ (shellTriVerts k j 0).2.2.1 (shellTriVerts k j 0).2.2.2 +
            b₃ • shellVert r₂ (shellTriVerts k j 0).2.1.1 (shellTriVerts k j 0).2.1.2 =
            b₁ • shellVert r₂ (shellTriVerts k j 0).1.1 (shellTriVerts k j 0).1.2 +
            b₃ • shellVert r₂ (shellTriVerts k j 0).2.1.1 (shellTriVerts k j 0).2.1.2 +
            b₂ • shellVert r₂ (shellTriVerts k j 0).2.2.1 (shellTriVerts k j 0).2.2.2 := by abel
        rw [hCommT, h1]; abel
      · dsimp at hTau1
        have hb0_0 : b₀ = 0 := by linarith
        have hb1_0 : b₁ = 0 := by linarith
        have hb2_0 : b₂ = 0 := by linarith
        subst hb0_0; subst hb1_0; subst hb2_0
        have h1 := hRescaleOnTri r₂ r_b hr₂_Ioo k j 1 0 0 b₃ le_rfl le_rfl hb3 (by linarith)
        dsimp [shellTet, evalShellTet, shellTetVerts] at h1 ⊢
        simpa only [zero_smul, zero_add] using h1.symm
      · dsimp at hTau1
        have hb0_0 : b₀ = 0 := by linarith
        have hb1_0 : b₁ = 0 := by linarith
        subst hb0_0; subst hb1_0
        have h1 := hRescaleOnTri r₂ r_b hr₂_Ioo k j 1 0 b₃ b₂ le_rfl hb3 hb2 (by linarith)
        dsimp [shellTet, evalShellTet, shellTetVerts] at h1 ⊢
        simp only [zero_smul, zero_add] at h1 ⊢
        have hCommT : b₂ • shellVert r₂ (shellTriVerts k j 1).2.2.1 (shellTriVerts k j 1).2.2.2 +
            b₃ • shellVert r₂ (shellTriVerts k j 1).2.1.1 (shellTriVerts k j 1).2.1.2 =
            b₃ • shellVert r₂ (shellTriVerts k j 1).2.1.1 (shellTriVerts k j 1).2.1.2 +
            b₂ • shellVert r₂ (shellTriVerts k j 1).2.2.1 (shellTriVerts k j 1).2.2.2 := by abel
        rw [hCommT, h1]; abel
      · dsimp at hTau1
        have hb0_0 : b₀ = 0 := by linarith
        subst hb0_0
        have h1 := hRescaleOnTri r₂ r_b hr₂_Ioo k j ⟨1, by decide⟩ b₁ b₂ b₃ hb1 hb2 hb3 (by linarith)
        dsimp [shellTet, evalShellTet, shellTetVerts] at h1 ⊢
        simpa only [zero_smul, zero_add] using h1.symm
  have hSimpDistAndHomotopy : ∀ {r₁ r₂ r_a r_b : ℝ}
      (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < 1)
      (hra0 : 0 < r_a) (hra1 : r_a < 1) (hrb0 : 0 < r_b) (hrb1 : r_b < 1)
      {u : R3} (hu : u ∈ plTorusShell r₁ r₂),
      let F := shellSimplicialMap r₁ r₂ (Q_pair r_a r_b)
      plTorusDist (F u) = r_a + (r_b - r_a) / (r₂ - r₁) * (plTorusDist u - r₁) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        plTorusDist ((1 - t) • u + t • F u) =
          (1 - t) * plTorusDist u + t * plTorusDist (F u) := by
    intro r₁ r₂ r_a r_b hr₁ hr₁₂ hr₂ hra0 hra1 hrb0 hrb1 u hu
    have hr₂_pos : 0 < r₂ := lt_trans hr₁ hr₁₂
    have hr₁_lt1 : r₁ < 1 := lt_trans hr₁₂ hr₂
    have hdr : r₂ - r₁ ≠ 0 := ne_of_gt (sub_pos.mpr hr₁₂)
    obtain ⟨idx, _, b₀, b₁, b₂, b₃, hb0, hb1, hb2, hb3, hbsum, huEq⟩ :=
      (hShellCovUniq r₁ r₂ hr₁ hr₁₂ hr₂).1 u hu
    dsimp only at huEq ⊢
    have hFu : shellSimplicialMap r₁ r₂ (Q_pair r_a r_b) u =
        (let S := shellTet r_a r_b idx
         b₀ • S.1 + b₁ • S.2.1 + b₂ • S.2.2.1 + b₃ • S.2.2.2) := by
      rw [huEq]
      exact (hSimpMaster hr₁ hr₁₂ hr₂ (Q_pair r_a r_b)).2.1 idx b₀ b₁ b₂ b₃ hb0 hb1 hb2 hb3 hbsum
    have hd_u := hPrismDist r₁ r₂ idx b₀ b₁ b₂ b₃ hr₁ hr₁_lt1 hr₂_pos hr₂ hb0 hb1 hb2 hb3 hbsum
    have hd_Fu := hPrismDist r_a r_b idx b₀ b₁ b₂ b₃ hra0 hra1 hrb0 hrb1 hb0 hb1 hb2 hb3 hbsum
    dsimp only at hd_u hd_Fu
    rw [← huEq] at hd_u
    rw [← hFu] at hd_Fu
    refine ⟨?_, ?_⟩
    · rw [hd_Fu, hd_u]; field_simp [hdr]; ring
    · intro t ⟨ht0, ht1⟩
      let ra_t := (1 - t) * r₁ + t * r_a
      let rb_t := (1 - t) * r₂ + t * r_b
      have hLerpIoo : ∀ {x y : ℝ}, 0 < x → x < 1 → 0 < y → y < 1 →
          0 < (1 - t) * x + t * y ∧ (1 - t) * x + t * y < 1 := by
        intro x y hx0 hx1 hy0 hy1
        have h1t : 0 ≤ 1 - t := by linarith
        refine ⟨?_, ?_⟩
        · rcases eq_or_lt_of_le ht0 with rfl | htp
          · simp [hx0]
          · exact add_pos_of_nonneg_of_pos (mul_nonneg h1t (le_of_lt hx0)) (mul_pos htp hy0)
        · rcases eq_or_lt_of_le ht0 with rfl | htp
          · linarith
          · have h1 : (1 - t) * x ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left (le_of_lt hx1) h1t
            have h2 : t * y < t * 1 := mul_lt_mul_of_pos_left hy1 htp
            linarith
      have hrat := hLerpIoo hr₁ hr₁_lt1 hra0 hra1
      have hrbt := hLerpIoo hr₂_pos hr₂ hrb0 hrb1
      have hrat0 : 0 < ra_t := hrat.1
      have hrat1 : ra_t < 1 := hrat.2
      have hrbt0 : 0 < rb_t := hrbt.1
      have hrbt1 : rb_t < 1 := hrbt.2
      have hLerpTet : (1 - t) • u + t • shellSimplicialMap r₁ r₂ (Q_pair r_a r_b) u =
          (let T_t := shellTet ra_t rb_t idx
           b₀ • T_t.1 + b₁ • T_t.2.1 + b₂ • T_t.2.2.1 + b₃ • T_t.2.2.2) := by
        rw [hFu, huEq]
        dsimp only
        have hV : ∀ vl : ShellVertLay,
            (1 - t) • Q_pair r₁ r₂ vl + t • Q_pair r_a r_b vl = Q_pair ra_t rb_t vl := by
          rintro ⟨⟨k', j'⟩, lay⟩
          rcases hFin2 lay with rfl | rfl <;>
            exact (hSVProps _ _ t k' j').1
        change (1 - t) • (b₀ • Q_pair r₁ r₂ (shellTetVerts idx).1 +
                          b₁ • Q_pair r₁ r₂ (shellTetVerts idx).2.1 +
                          b₂ • Q_pair r₁ r₂ (shellTetVerts idx).2.2.1 +
                          b₃ • Q_pair r₁ r₂ (shellTetVerts idx).2.2.2) +
               t • (b₀ • Q_pair r_a r_b (shellTetVerts idx).1 +
                    b₁ • Q_pair r_a r_b (shellTetVerts idx).2.1 +
                    b₂ • Q_pair r_a r_b (shellTetVerts idx).2.2.1 +
                    b₃ • Q_pair r_a r_b (shellTetVerts idx).2.2.2) =
               b₀ • Q_pair ra_t rb_t (shellTetVerts idx).1 +
               b₁ • Q_pair ra_t rb_t (shellTetVerts idx).2.1 +
               b₂ • Q_pair ra_t rb_t (shellTetVerts idx).2.2.1 +
               b₃ • Q_pair ra_t rb_t (shellTetVerts idx).2.2.2
        rw [← hV, ← hV, ← hV, ← hV]
        module
      have hd_t := hPrismDist ra_t rb_t idx b₀ b₁ b₂ b₃
        hrat0 hrat1 hrbt0 hrbt1 hb0 hb1 hb2 hb3 hbsum
      dsimp only at hd_t
      rw [hLerpTet, hd_t, hd_u, hd_Fu]
      dsimp [ra_t, rb_t]; ring
  have hΨ_all : ∀ r₁ r₂ r₁' r₂' : ℝ,
      0 < r₁ → r₁ < r₂ → r₂ < 1 → 0 < r₁' → r₁' < r₂' → r₂' < 1 →
      ∃ Ψ Ψ_inv : R3 → R3,
        HasOrientedPAOn 1 (plTorusShell r₁ r₂) Ψ ∧
        HasOrientedPAOn 1 (plTorusShell r₁' r₂') Ψ_inv ∧
        IsPLHomeoOn (plTorusShell r₁ r₂) (plTorusShell r₁' r₂') Ψ Ψ_inv ∧
        (∀ u ∈ plTorusShell r₁ r₂,
          plTorusDist (Ψ u) = r₁' + (r₂' - r₁') / (r₂ - r₁) * (plTorusDist u - r₁)) ∧
        (∀ u ∈ plTorusBdry r₁, Ψ u = modelBdryRescale r₁ r₁' u) ∧
        (∀ u ∈ plTorusBdry r₂, Ψ u = modelBdryRescale r₂ r₂' u) ∧
        (∀ u ∈ plTorusShell r₁ r₂, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (1 - t) • u + t • Ψ u ∈ plTorusShell (min r₁ r₁') (max r₂ r₂')) := by
    intro r₁ r₂ r₁' r₂' hr₁ hr₁₂ hr₂ hr₁' hr₁₂' hr₂'
    let Ψ := shellSimplicialMap r₁ r₂ (Q_pair r₁' r₂')
    let Ψ_inv := shellSimplicialMap r₁' r₂' (Q_pair r₁ r₂)
    have hM1 := hSimpMaster hr₁ hr₁₂ hr₂ (Q_pair r₁' r₂')
    have hM2 := hSimpMaster hr₁' hr₁₂' hr₂' (Q_pair r₁ r₂)
    have hOri1 : HasOrientedPAOn 1 (plTorusShell r₁ r₂) Ψ := by
      refine hM1.2.2.2 1 (fun idx hIdx => ?_)
      rw [one_mul]
      exact (hDetSigns r₁' r₂' hr₁' hr₁₂' hr₂' idx hIdx).1
    have hOri2 : HasOrientedPAOn 1 (plTorusShell r₁' r₂') Ψ_inv := by
      refine hM2.2.2.2 1 (fun idx hIdx => ?_)
      rw [one_mul]
      exact (hDetSigns r₁ r₂ hr₁ hr₁₂ hr₂ idx hIdx).1
    have hDistΨ : ∀ u ∈ plTorusShell r₁ r₂,
        plTorusDist (Ψ u) = r₁' + (r₂' - r₁') / (r₂ - r₁) * (plTorusDist u - r₁) :=
      fun u hu => (hSimpDistAndHomotopy hr₁ hr₁₂ hr₂
        hr₁' (lt_trans hr₁₂' hr₂') (lt_trans hr₁' hr₁₂') hr₂' hu).1
    have hDistΨinv : ∀ y ∈ plTorusShell r₁' r₂',
        plTorusDist (Ψ_inv y) = r₁ + (r₂ - r₁) / (r₂' - r₁') * (plTorusDist y - r₁') :=
      fun y hy => (hSimpDistAndHomotopy hr₁' hr₁₂' hr₂'
        hr₁ (lt_trans hr₁₂ hr₂) (lt_trans hr₁ hr₁₂) hr₂ hy).1
    have hMapsΨ : Set.MapsTo Ψ (plTorusShell r₁ r₂) (plTorusShell r₁' r₂') := by
      intro u hu
      change r₁' ≤ plTorusDist (Ψ u) ∧ plTorusDist (Ψ u) ≤ r₂'
      rw [hDistΨ u hu]
      have hq0 : 0 ≤ (r₂' - r₁') / (r₂ - r₁) :=
        div_nonneg (by linarith) (by linarith)
      have hle : (r₂' - r₁') / (r₂ - r₁) * (plTorusDist u - r₁) ≤ r₂' - r₁' := by
        calc (r₂' - r₁') / (r₂ - r₁) * (plTorusDist u - r₁)
            ≤ (r₂' - r₁') / (r₂ - r₁) * (r₂ - r₁) :=
              mul_le_mul_of_nonneg_left (by linarith [hu.2]) hq0
          _ = r₂' - r₁' := div_mul_cancel₀ _ (by linarith)
      exact ⟨by linarith [mul_nonneg hq0 (by linarith [hu.1] : 0 ≤ plTorusDist u - r₁)], by linarith⟩
    have hMapsΨinv : Set.MapsTo Ψ_inv (plTorusShell r₁' r₂') (plTorusShell r₁ r₂) := by
      intro y hy
      change r₁ ≤ plTorusDist (Ψ_inv y) ∧ plTorusDist (Ψ_inv y) ≤ r₂
      rw [hDistΨinv y hy]
      have hq0 : 0 ≤ (r₂ - r₁) / (r₂' - r₁') :=
        div_nonneg (by linarith) (by linarith)
      have hle : (r₂ - r₁) / (r₂' - r₁') * (plTorusDist y - r₁') ≤ r₂ - r₁ := by
        calc (r₂ - r₁) / (r₂' - r₁') * (plTorusDist y - r₁')
            ≤ (r₂ - r₁) / (r₂' - r₁') * (r₂' - r₁') :=
              mul_le_mul_of_nonneg_left (by linarith [hy.2]) hq0
          _ = r₂ - r₁ := div_mul_cancel₀ _ (by linarith)
      exact ⟨by linarith [mul_nonneg hq0 (by linarith [hy.1] : 0 ≤ plTorusDist y - r₁')], by linarith⟩
    have hLeftInv : ∀ u ∈ plTorusShell r₁ r₂, Ψ_inv (Ψ u) = u := by
      intro u hu
      obtain ⟨idx, _, b₀, b₁, b₂, b₃, hb0, hb1, hb2, hb3, hbsum, huEq⟩ :=
        (hShellCovUniq r₁ r₂ hr₁ hr₁₂ hr₂).1 u hu
      dsimp only [Ψ, Ψ_inv] at huEq ⊢
      rw [huEq, hM1.2.1 idx b₀ b₁ b₂ b₃ hb0 hb1 hb2 hb3 hbsum]
      change shellSimplicialMap r₁' r₂' (Q_pair r₁ r₂)
        (let T := shellTet r₁' r₂' idx
         b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2) = _
      rw [hM2.2.1 idx b₀ b₁ b₂ b₃ hb0 hb1 hb2 hb3 hbsum]; rfl
    have hRightInv : ∀ y ∈ plTorusShell r₁' r₂', Ψ (Ψ_inv y) = y := by
      intro y hy
      obtain ⟨idx, _, b₀, b₁, b₂, b₃, hb0, hb1, hb2, hb3, hbsum, hyEq⟩ :=
        (hShellCovUniq r₁' r₂' hr₁' hr₁₂' hr₂').1 y hy
      dsimp only [Ψ, Ψ_inv] at hyEq ⊢
      rw [hyEq, hM2.2.1 idx b₀ b₁ b₂ b₃ hb0 hb1 hb2 hb3 hbsum]
      change shellSimplicialMap r₁ r₂ (Q_pair r₁' r₂')
        (let T := shellTet r₁ r₂ idx
         b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2) = _
      rw [hM1.2.1 idx b₀ b₁ b₂ b₃ hb0 hb1 hb2 hb3 hbsum]; rfl
    have hBdryΨ := hSimpBdry hr₁ hr₁₂ hr₂ r₁' r₂'
    refine ⟨Ψ, Ψ_inv, hOri1, hOri2,
      ⟨hM1.2.2.1, hM2.2.2.1, hMapsΨ, hMapsΨinv, hLeftInv, hRightInv⟩,
      hDistΨ, hBdryΨ.1, hBdryΨ.2, ?_⟩
    intro u hu t ht
    have hd_t := (hSimpDistAndHomotopy hr₁ hr₁₂ hr₂
      hr₁' (lt_trans hr₁₂' hr₂') (lt_trans hr₁' hr₁₂') hr₂' hu).2 t ht
    have hy := hMapsΨ hu
    change min r₁ r₁' ≤ plTorusDist ((1 - t) • u + t • Ψ u) ∧
           plTorusDist ((1 - t) • u + t • Ψ u) ≤ max r₂ r₂'
    rw [hd_t]
    have hmin1 : min r₁ r₁' ≤ plTorusDist u := le_trans (min_le_left _ _) hu.1
    have hmin2 : min r₁ r₁' ≤ plTorusDist (Ψ u) := le_trans (min_le_right _ _) hy.1
    have hmax1 : plTorusDist u ≤ max r₂ r₂' := le_trans hu.2 (le_max_left _ _)
    have hmax2 : plTorusDist (Ψ u) ≤ max r₂ r₂' := le_trans hy.2 (le_max_right _ _)
    exact hConvBound hmin1 hmax1 hmin2 hmax2 ht.1 ht.2
  have hFlipLeftGen : ∀ {a₁ a₂ b₁ b₂ : ℝ}
      (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) (ha₂ : a₂ < 1)
      (hb₁ : 0 < b₁) (hb₁₂ : b₁ < b₂) (hb₂ : b₂ < 1),
      ∀ u ∈ plTorusShell a₁ a₂,
        ms96_symXZ (shellSimplicialMap b₁ b₂ (Q_pair a₂ a₁)
          (ms96_symXZ (shellSimplicialMap a₁ a₂ (Q_pair b₂ b₁) u))) = u := by
    intro a₁ a₂ b₁ b₂ ha₁ ha₁₂ ha₂ hb₁ hb₁₂ hb₂ u hu
    have hMa := hSimpMaster ha₁ ha₁₂ ha₂ (Q_pair b₂ b₁)
    have hMb := hSimpMaster hb₁ hb₁₂ hb₂ (Q_pair a₂ a₁)
    obtain ⟨⟨k, j, h, m⟩, _, c₀, c₁, c₂, c₃, hc0, hc1, hc2, hc3, hcsum, huEq⟩ :=
      (hShellCovUniq a₁ a₂ ha₁ ha₁₂ ha₂).1 u hu
    dsimp only at huEq
    let idx : ShellIdx := (k, j, h, m)
    let idx_star : ShellIdx :=
      (ms96_negIdx4 k, ms96_negIdx4 j, ⟨1 - h.val, by omega⟩, ⟨2 - m.val, by omega⟩)
    have hFu : shellSimplicialMap a₁ a₂ (Q_pair b₂ b₁) u =
        (let S := shellTet b₂ b₁ idx
         c₀ • S.1 + c₁ • S.2.1 + c₂ • S.2.2.1 + c₃ • S.2.2.2) := by
      rw [huEq]
      exact hMa.2.1 idx c₀ c₁ c₂ c₃ hc0 hc1 hc2 hc3 hcsum
    have hSymComb : ∀ (T : Tet3) (d₀ d₁ d₂ d₃ : ℝ),
        ms96_symXZ (d₀ • T.1 + d₁ • T.2.1 + d₂ • T.2.2.1 + d₃ • T.2.2.2) =
          d₀ • (ms96_symXZTet T).1 + d₁ • (ms96_symXZTet T).2.1 +
          d₂ • (ms96_symXZTet T).2.2.1 + d₃ • (ms96_symXZTet T).2.2.2 := by
      intro T d₀ d₁ d₂ d₃
      simp only [hSymEqL, map_add, map_smul, ms96_symXZTet]
    have hPermB := hSymPerm b₂ b₁ idx
    have hPermA := hSymPerm a₁ a₂ idx
    dsimp only [idx] at hPermB hPermA
    by_cases hEven : (h.val + m.val) % 2 = 0
    · simp only [hEven, ↓reduceIte] at hPermB hPermA
      have hSymFu : ms96_symXZ (shellSimplicialMap a₁ a₂ (Q_pair b₂ b₁) u) =
          (let T_s := shellTet b₁ b₂ idx_star
           c₂ • T_s.1 + c₃ • T_s.2.1 + c₁ • T_s.2.2.1 + c₀ • T_s.2.2.2) := by
        rw [hFu, hSymComb, hPermB]; dsimp only; abel
      have hSymU : ms96_symXZ u =
          (let S_s := shellTet a₂ a₁ idx_star
           c₂ • S_s.1 + c₃ • S_s.2.1 + c₁ • S_s.2.2.1 + c₀ • S_s.2.2.2) := by
        rw [huEq, hSymComb, hPermA]; dsimp only; abel
      rw [hSymFu, hMb.2.1 idx_star c₂ c₃ c₁ c₀ hc2 hc3 hc1 hc0 (by linarith)]
      change ms96_symXZ (let S_s := shellTet a₂ a₁ idx_star
                         c₂ • S_s.1 + c₃ • S_s.2.1 + c₁ • S_s.2.2.1 + c₀ • S_s.2.2.2) = u
      rw [← hSymU, (hSymInvDist u).1]
    · simp only [hEven, ↓reduceIte] at hPermB hPermA
      have hSymFu : ms96_symXZ (shellSimplicialMap a₁ a₂ (Q_pair b₂ b₁) u) =
          (let T_s := shellTet b₁ b₂ idx_star
           c₃ • T_s.1 + c₂ • T_s.2.1 + c₀ • T_s.2.2.1 + c₁ • T_s.2.2.2) := by
        rw [hFu, hSymComb, hPermB]; dsimp only; abel
      have hSymU : ms96_symXZ u =
          (let S_s := shellTet a₂ a₁ idx_star
           c₃ • S_s.1 + c₂ • S_s.2.1 + c₀ • S_s.2.2.1 + c₁ • S_s.2.2.2) := by
        rw [huEq, hSymComb, hPermA]; dsimp only; abel
      rw [hSymFu, hMb.2.1 idx_star c₃ c₂ c₀ c₁ hc3 hc2 hc0 hc1 (by linarith)]
      change ms96_symXZ (let S_s := shellTet a₂ a₁ idx_star
                         c₃ • S_s.1 + c₂ • S_s.2.1 + c₀ • S_s.2.2.1 + c₁ • S_s.2.2.2) = u
      rw [← hSymU, (hSymInvDist u).1]
  have hℱ_all : ∀ r₁ r₂ r₁' r₂' : ℝ,
      0 < r₁ → r₁ < r₂ → r₂ < 1 → 0 < r₁' → r₁' < r₂' → r₂' < 1 →
      ∃ ℱ ℱ_inv : R3 → R3,
        HasOrientedPAOn (-1) (plTorusShell r₁ r₂) ℱ ∧
        HasOrientedPAOn (-1) (plTorusShell r₁' r₂') ℱ_inv ∧
        IsPLHomeoOn (plTorusShell r₁ r₂) (plTorusShell r₁' r₂') ℱ ℱ_inv ∧
        (∀ u ∈ plTorusShell r₁ r₂,
          plTorusDist (ℱ u) = r₂' - (r₂' - r₁') / (r₂ - r₁) * (plTorusDist u - r₁)) ∧
        (∀ u ∈ plTorusBdry r₁, ℱ u = modelBdryRescale r₁ r₂' u) ∧
        (∀ u ∈ plTorusBdry r₂, ℱ u = modelBdryRescale r₂ r₁' u) := by
    intro r₁ r₂ r₁' r₂' hr₁ hr₁₂ hr₂ hr₁' hr₁₂' hr₂'
    let ℱ := shellSimplicialMap r₁ r₂ (Q_pair r₂' r₁')
    let ℱ' := shellSimplicialMap r₁' r₂' (Q_pair r₂ r₁)
    let ℱ_inv : R3 → R3 := fun y => ms96_symXZ (ℱ' (ms96_symXZ y))
    have hM1 := hSimpMaster hr₁ hr₁₂ hr₂ (Q_pair r₂' r₁')
    have hM2 := hSimpMaster hr₁' hr₁₂' hr₂' (Q_pair r₂ r₁)
    have hOri1 : HasOrientedPAOn (-1) (plTorusShell r₁ r₂) ℱ := by
      refine hM1.2.2.2 (-1) (fun idx hIdx => ?_)
      have hNeg := (hDetSigns r₁' r₂' hr₁' hr₁₂' hr₂' idx hIdx).2
      change 0 < (-1 : ℝ) * tetDet (shellTet r₂' r₁' idx)
      linarith
    have hOri2' : HasOrientedPAOn (-1) (plTorusShell r₁' r₂') ℱ' := by
      refine hM2.2.2.2 (-1) (fun idx hIdx => ?_)
      have hNeg := (hDetSigns r₁ r₂ hr₁ hr₁₂ hr₂ idx hIdx).2
      change 0 < (-1 : ℝ) * tetDet (shellTet r₂ r₁ idx)
      linarith
    have hMapsSym : Set.MapsTo ms96_symXZ (plTorusShell r₁' r₂') (plTorusShell r₁' r₂') := by
      intro y hy
      change r₁' ≤ plTorusDist (ms96_symXZ y) ∧ plTorusDist (ms96_symXZ y) ≤ r₂'
      rwa [(hSymInvDist y).2]
    have hContℱinv : ContinuousOn ℱ_inv (plTorusShell r₁' r₂') :=
      hContSym.comp_continuousOn (hOri2'.1.comp hContSym.continuousOn hMapsSym)
    let cells_sym := allShellIndices.map (fun idx => tetCell (ms96_symXZTet (shellTet r₁' r₂' idx)))
    have hPartSym : IsPolyCellPartition (plTorusShell r₁' r₂') cells_sym := by
      have hBasePart := hPartShell r₁' r₂' hr₁' hr₁₂' hr₂'
      refine ⟨?_, ?_, ?_⟩
      · rintro H hH
        rcases List.mem_map.mp hH with ⟨idx, hIdx, rfl⟩
        have hDetPos : 0 < tetDet (ms96_symXZTet (shellTet r₁' r₂' idx)) := by
          rw [(hSymTet _).1]
          exact (hDetSigns r₁' r₂' hr₁' hr₁₂' hr₂' idx hIdx).1
        exact (hTetBary _ hDetPos).2.2.2.2.1
      · intro i j hij
        have hi_lt : i.val < allShellIndices.length := by simpa [cells_sym] using i.isLt
        have hj_lt : j.val < allShellIndices.length := by simpa [cells_sym] using j.isLt
        simp only [cells_sym, Fin.getElem_fin, List.getElem_map]
        rw [Set.disjoint_left]
        intro y hy₁ hy₂
        have hz₁ : ms96_symXZ y ∈ interior (polyCellSet (tetCell
            (shellTet r₁' r₂' (allShellIndices[i.val]'hi_lt)))) := by
          have h := ((hSymTet (shellTet r₁' r₂' (allShellIndices[i.val]'hi_lt))).2
            (ms96_symXZ y)).2
          rw [(hSymInvDist y).1] at h
          exact h.mp hy₁
        have hz₂ : ms96_symXZ y ∈ interior (polyCellSet (tetCell
            (shellTet r₁' r₂' (allShellIndices[j.val]'hj_lt)))) := by
          have h := ((hSymTet (shellTet r₁' r₂' (allShellIndices[j.val]'hj_lt))).2
            (ms96_symXZ y)).2
          rw [(hSymInvDist y).1] at h
          exact h.mp hy₂
        let i' : Fin (allShellIndices.map (fun idx => tetCell (shellTet r₁' r₂' idx))).length :=
          ⟨i.val, by simpa using hi_lt⟩
        let j' : Fin (allShellIndices.map (fun idx => tetCell (shellTet r₁' r₂' idx))).length :=
          ⟨j.val, by simpa using hj_lt⟩
        have hij' : i' ≠ j' := fun h => hij (Fin.ext (Fin.mk.inj h))
        have hDisjBase := hBasePart.2.1 i' j' hij'
        simp only [i', j', Fin.getElem_fin, List.getElem_map] at hDisjBase
        exact Set.disjoint_left.mp hDisjBase hz₁ hz₂
      · ext y
        simp only [cells_sym, List.mem_map, Set.mem_setOf_eq]
        constructor
        · intro hy
          have hsy : ms96_symXZ y ∈ plTorusShell r₁' r₂' := hMapsSym hy
          rw [hBasePart.2.2] at hsy
          simp only [Set.mem_setOf_eq, List.mem_map] at hsy
          rcases hsy with ⟨_, ⟨idx, hIdx, rfl⟩, hMem⟩
          refine ⟨_, ⟨idx, hIdx, rfl⟩, ?_⟩
          have h := ((hSymTet (shellTet r₁' r₂' idx)).2 (ms96_symXZ y)).1
          rw [(hSymInvDist y).1] at h
          exact h.mpr hMem
        · rintro ⟨_, ⟨idx, hIdx, rfl⟩, hyCell⟩
          have hsyCell : ms96_symXZ y ∈ polyCellSet (tetCell (shellTet r₁' r₂' idx)) := by
            have h := ((hSymTet (shellTet r₁' r₂' idx)).2 (ms96_symXZ y)).1
            rw [(hSymInvDist y).1] at h
            exact h.mp hyCell
          have hsyShell : ms96_symXZ y ∈ plTorusShell r₁' r₂' := by
            rw [hBasePart.2.2]
            exact ⟨_, List.mem_map.mpr ⟨idx, hIdx, rfl⟩, hsyCell⟩
          change r₁' ≤ plTorusDist y ∧ plTorusDist y ≤ r₂'
          rw [← (hSymInvDist y).2]
          exact hsyShell
    have hOri2 : HasOrientedPAOn (-1) (plTorusShell r₁' r₂') ℱ_inv := by
      refine ⟨hContℱinv, cells_sym, hPartSym, ?_⟩
      intro H hH
      rcases List.mem_map.mp hH with ⟨idx, hIdx, rfl⟩
      let A_mid := tetAffineMap (shellTet r₁' r₂' idx) (shellTet r₂ r₁ idx)
      let A_conj : R3 →ᵃ[ℝ] R3 := (L_sym.toAffineMap).comp (A_mid.comp L_sym.toAffineMap)
      have hDetMidPos : 0 < (-1 : ℝ) * LinearMap.det A_mid.linear := by
        have hDetT := (hDetSigns r₁' r₂' hr₁' hr₁₂' hr₂' idx hIdx).1
        have hDetS := (hDetSigns r₁ r₂ hr₁ hr₁₂ hr₂ idx hIdx).2
        have hEqD := ((hTetBary _ hDetT).2.2.2.2.2.1 (shellTet r₂ r₁ idx)).1
        have hDivNeg : tetDet (shellTet r₂ r₁ idx) / tetDet (shellTet r₁' r₂' idx) < 0 :=
          div_neg_of_neg_of_pos hDetS hDetT
        rw [hEqD]; linarith
      refine ⟨A_conj, ?_, ?_⟩
      · dsimp [A_conj]
        rw [AffineMap.comp_linear, AffineMap.comp_linear, LinearMap.toAffineMap_linear,
            LinearMap.det_comp, LinearMap.det_comp, hDetLsym, one_mul, mul_one]
        exact hDetMidPos
      · intro y hy
        have hsy : ms96_symXZ y ∈ polyCellSet (tetCell (shellTet r₁' r₂' idx)) := by
          have h := ((hSymTet (shellTet r₁' r₂' idx)).2 (ms96_symXZ y)).1
          rw [(hSymInvDist y).1] at h
          exact h.mp hy
        dsimp [ℱ_inv, A_conj]
        rw [hSymEqL (ℱ' (ms96_symXZ y)), ← hSymEqL y]
        exact congr_arg L_sym (hM2.1 idx hIdx hsy)
    have hPA_ℱinv : IsPiecewiseAffineMapOn (plTorusShell r₁' r₂') ℱ_inv := by
      obtain ⟨_, cells', hPart', hAff'⟩ := hOri2
      exact ⟨hContℱinv, cells', hPart', fun H hH => let ⟨A, _, hEq⟩ := hAff' H hH; ⟨A, hEq⟩⟩
    have hDistℱ : ∀ u ∈ plTorusShell r₁ r₂,
        plTorusDist (ℱ u) = r₂' - (r₂' - r₁') / (r₂ - r₁) * (plTorusDist u - r₁) := by
      intro u hu
      have hd := (hSimpDistAndHomotopy hr₁ hr₁₂ hr₂
        (lt_trans hr₁' hr₁₂') hr₂' hr₁' (lt_trans hr₁₂' hr₂') hu).1
      dsimp only [ℱ] at hd ⊢
      rw [hd]; ring
    have hDistℱ' : ∀ z ∈ plTorusShell r₁' r₂',
        plTorusDist (ℱ' z) = r₂ - (r₂ - r₁) / (r₂' - r₁') * (plTorusDist z - r₁') := by
      intro z hz
      have hd := (hSimpDistAndHomotopy hr₁' hr₁₂' hr₂'
        (lt_trans hr₁ hr₁₂) hr₂ hr₁ (lt_trans hr₁₂ hr₂) hz).1
      dsimp only [ℱ'] at hd ⊢
      rw [hd]; ring
    have hMapsℱ : Set.MapsTo ℱ (plTorusShell r₁ r₂) (plTorusShell r₁' r₂') := by
      intro u hu
      change r₁' ≤ plTorusDist (ℱ u) ∧ plTorusDist (ℱ u) ≤ r₂'
      rw [hDistℱ u hu]
      have hq0 : 0 ≤ (r₂' - r₁') / (r₂ - r₁) := div_nonneg (by linarith) (by linarith)
      have hle : (r₂' - r₁') / (r₂ - r₁) * (plTorusDist u - r₁) ≤ r₂' - r₁' := by
        calc (r₂' - r₁') / (r₂ - r₁) * (plTorusDist u - r₁)
            ≤ (r₂' - r₁') / (r₂ - r₁) * (r₂ - r₁) :=
              mul_le_mul_of_nonneg_left (by linarith [hu.2]) hq0
          _ = r₂' - r₁' := div_mul_cancel₀ _ (by linarith)
      exact ⟨by linarith, by linarith [mul_nonneg hq0 (by linarith [hu.1] : 0 ≤ plTorusDist u - r₁)]⟩
    have hMapsℱinv : Set.MapsTo ℱ_inv (plTorusShell r₁' r₂') (plTorusShell r₁ r₂) := by
      intro y hy
      change r₁ ≤ plTorusDist (ms96_symXZ (ℱ' (ms96_symXZ y))) ∧
             plTorusDist (ms96_symXZ (ℱ' (ms96_symXZ y))) ≤ r₂
      have hsy : ms96_symXZ y ∈ plTorusShell r₁' r₂' := hMapsSym hy
      rw [(hSymInvDist _).2, hDistℱ' (ms96_symXZ y) hsy, (hSymInvDist y).2]
      have hq0 : 0 ≤ (r₂ - r₁) / (r₂' - r₁') := div_nonneg (by linarith) (by linarith)
      have hle : (r₂ - r₁) / (r₂' - r₁') * (plTorusDist y - r₁') ≤ r₂ - r₁ := by
        calc (r₂ - r₁) / (r₂' - r₁') * (plTorusDist y - r₁')
            ≤ (r₂ - r₁) / (r₂' - r₁') * (r₂' - r₁') :=
              mul_le_mul_of_nonneg_left (by linarith [hy.2]) hq0
          _ = r₂ - r₁ := div_mul_cancel₀ _ (by linarith)
      exact ⟨by linarith, by linarith [mul_nonneg hq0 (by linarith [hy.1] : 0 ≤ plTorusDist y - r₁')]⟩
    have hLeftInv : ∀ u ∈ plTorusShell r₁ r₂, ℱ_inv (ℱ u) = u :=
      fun u hu => hFlipLeftGen hr₁ hr₁₂ hr₂ hr₁' hr₁₂' hr₂' u hu
    have hRightInv : ∀ y ∈ plTorusShell r₁' r₂', ℱ (ℱ_inv y) = y := by
      intro y hy
      have hSymEq := hFlipLeftGen hr₁' hr₁₂' hr₂' hr₁ hr₁₂ hr₂ (ms96_symXZ y) (hMapsSym hy)
      calc ℱ (ℱ_inv y)
          = ms96_symXZ (ms96_symXZ (ℱ (ℱ_inv y))) := ((hSymInvDist _).1).symm
        _ = ms96_symXZ (ms96_symXZ y) := congr_arg ms96_symXZ hSymEq
        _ = y := (hSymInvDist y).1
    have hBdryℱ := hSimpBdry hr₁ hr₁₂ hr₂ r₂' r₁'
    exact ⟨ℱ, ℱ_inv, hOri1, hOri2,
      ⟨hM1.2.2.1, hPA_ℱinv, hMapsℱ, hMapsℱinv, hLeftInv, hRightInv⟩,
      hDistℱ, hBdryℱ.1, hBdryℱ.2⟩
  have hπ_all : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ < 1 →
      ∃ π_lo π_hi : R3 → R3,
        IsPiecewiseAffineMapOn (plTorusShell r₁ r₂) π_lo ∧
        IsPiecewiseAffineMapOn (plTorusShell r₁ r₂) π_hi ∧
        Set.MapsTo π_lo (plTorusShell r₁ r₂) (plTorusBdry r₁) ∧
        Set.MapsTo π_hi (plTorusShell r₁ r₂) (plTorusBdry r₂) ∧
        (∀ u ∈ plTorusBdry r₁, π_lo u = u) ∧
        (∀ u ∈ plTorusBdry r₂, π_hi u = u) ∧
        (∀ u ∈ plTorusBdry r₂, π_lo u = modelBdryRescale r₂ r₁ u) ∧
        (∀ u ∈ plTorusBdry r₁, π_hi u = modelBdryRescale r₁ r₂ u) ∧
        (∀ u ∈ plTorusShell r₁ r₂, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (1 - t) • u + t • π_lo u ∈ plTorusShell r₁ r₂ ∧
          (1 - t) • u + t • π_hi u ∈ plTorusShell r₁ r₂) := by
    intro r₁ r₂ hr₁ hr₁₂ hr₂
    have hr₂_pos : 0 < r₂ := lt_trans hr₁ hr₁₂
    have hr₁_lt1 : r₁ < 1 := lt_trans hr₁₂ hr₂
    let π_lo := shellSimplicialMap r₁ r₂ (Q_pair r₁ r₁)
    let π_hi := shellSimplicialMap r₁ r₂ (Q_pair r₂ r₂)
    have hMlo := hSimpMaster hr₁ hr₁₂ hr₂ (Q_pair r₁ r₁)
    have hMhi := hSimpMaster hr₁ hr₁₂ hr₂ (Q_pair r₂ r₂)
    have hBdryLo := hSimpBdry hr₁ hr₁₂ hr₂ r₁ r₁
    have hBdryHi := hSimpBdry hr₁ hr₁₂ hr₂ r₂ r₂
    have hDistLo : ∀ u ∈ plTorusShell r₁ r₂, plTorusDist (π_lo u) = r₁ := by
      intro u hu
      have hd := (hSimpDistAndHomotopy hr₁ hr₁₂ hr₂ hr₁ hr₁_lt1 hr₁ hr₁_lt1 hu).1
      dsimp only [π_lo] at hd ⊢
      rw [hd]; ring
    have hDistHi : ∀ u ∈ plTorusShell r₁ r₂, plTorusDist (π_hi u) = r₂ := by
      intro u hu
      have hd := (hSimpDistAndHomotopy hr₁ hr₁₂ hr₂ hr₂_pos hr₂ hr₂_pos hr₂ hu).1
      dsimp only [π_hi] at hd ⊢
      rw [hd]; ring
    refine ⟨π_lo, π_hi, hMlo.2.2.1, hMhi.2.2.1, hDistLo, hDistHi, ?_, ?_, hBdryLo.2, hBdryHi.1, ?_⟩
    · intro u hu
      dsimp only [π_lo]
      rw [hBdryLo.1 u hu, hρ_id r₁ ⟨hr₁, hr₁_lt1⟩ u hu]
    · intro u hu
      dsimp only [π_hi]
      rw [hBdryHi.2 u hu, hρ_id r₂ ⟨hr₂_pos, hr₂⟩ u hu]
    · intro u hu t ht
      have hlo_t := (hSimpDistAndHomotopy hr₁ hr₁₂ hr₂ hr₁ hr₁_lt1 hr₁ hr₁_lt1 hu).2 t ht
      have hhi_t := (hSimpDistAndHomotopy hr₁ hr₁₂ hr₂ hr₂_pos hr₂ hr₂_pos hr₂ hu).2 t ht
      dsimp only [π_lo, π_hi] at hlo_t hhi_t ⊢
      rw [hDistLo u hu] at hlo_t
      rw [hDistHi u hu] at hhi_t
      exact ⟨by change r₁ ≤ _ ∧ _ ≤ r₂; rw [hlo_t];
                exact hConvBound hu.1 hu.2 le_rfl (le_of_lt hr₁₂) ht.1 ht.2,
             by change r₁ ≤ _ ∧ _ ≤ r₂; rw [hhi_t];
                exact hConvBound hu.1 hu.2 (le_of_lt hr₁₂) le_rfl ht.1 ht.2⟩
  have hBaseEqQ : (fun vl : ShellVertLay => shellVert (1 / 2) vl.1.1 vl.1.2) =
      Q_pair (1 / 2) (1 / 2) := by
    ext ⟨⟨k, j⟩, lay⟩ i
    rcases hFin2 lay with rfl | rfl <;> rfl
  have hM_collar := hSimpMaster (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 5 / 8 by norm_num) (show (5 / 8 : ℝ) < 1 by norm_num)
    (fun vl => shellVert (1 / 2) vl.1.1 vl.1.2)
  have hPA_base : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (5 / 8)) modelCollarBaseProj :=
    hM_collar.2.2.1
  have hMaps_base : Set.MapsTo modelCollarBaseProj (plTorusShell (1 / 2) (5 / 8))
      (plTorusBdry (1 / 2)) := by
    intro w hw
    change plTorusDist (shellSimplicialMap (1 / 2) (5 / 8)
      (fun vl => shellVert (1 / 2) vl.1.1 vl.1.2) w) = 1 / 2
    rw [hBaseEqQ]
    have hd := (@hSimpDistAndHomotopy (1 / 2) (5 / 8) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) w hw).1
    rw [hd]; ring
  have h12_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hCollarFwd : ∀ u ∈ plTorusBdry (1 / 2), ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      modelCollarPrismExt (u, s) ∈ plTorusShell (1 / 2) (5 / 8) ∧
      modelCollarBaseProj (modelCollarPrismExt (u, s)) = u ∧
      modelCollarHeight (modelCollarPrismExt (u, s)) = s := by
    intro u hu s hs
    obtain ⟨k, j, h, lam₀, lam₁, lam₂, h0, h1, h2, hsum, huEq⟩ := hBdryTriCov (1 / 2) h12_Ioo u hu
    have hLam := (hLamEval (1 / 2) h12_Ioo k j h lam₀ lam₁ lam₂ h0 h1 h2 hsum).2
    dsimp only at huEq
    rw [← huEq] at hLam
    have hFwd := hCollarFwd0 k j h lam₀ lam₁ lam₂ h0 h1 h2 hsum
    dsimp only at hFwd
    rw [← huEq] at hFwd
    obtain ⟨m, q₀, q₁, q₂, q₃, hq0, hq1, hq2, hq3, hqsum, hExtEq, hBaseEq, hTauEq⟩ :=
      (hFwd hLam).2.2 s hs
    have hd_ext := hPrismDist (1 / 2) (5 / 8) (k, j, h, m) q₀ q₁ q₂ q₃
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq0 hq1 hq2 hq3 hqsum
    dsimp only at hd_ext
    rw [← hExtEq, hTauEq] at hd_ext
    have hd_val : plTorusDist (modelCollarPrismExt (u, s)) = 1 / 2 + s / 4 := by
      rw [hd_ext]; ring
    refine ⟨⟨by rw [hd_val]; linarith [hs.1], by rw [hd_val]; linarith [hs.2]⟩, ?_, ?_⟩
    · dsimp [modelCollarBaseProj]
      rw [hExtEq, hM_collar.2.1 (k, j, h, m) q₀ q₁ q₂ q₃ hq0 hq1 hq2 hq3 hqsum, hBaseEq]
    · dsimp [modelCollarHeight]
      rw [hd_val]; ring
  have hCollarBwd : ∀ w ∈ plTorusShell (1 / 2) (5 / 8),
      modelCollarPrismExt (modelCollarBaseProj w, modelCollarHeight w) = w := by
    intro w hw
    obtain ⟨idx, _, q₀, q₁, q₂, q₃, hq0, hq1, hq2, hq3, hqsum, hwEq⟩ :=
      (hShellCovUniq (1 / 2) (5 / 8) (by norm_num) (by norm_num) (by norm_num)).1 w hw
    dsimp only at hwEq
    have hd_w := hPrismDist (1 / 2) (5 / 8) idx q₀ q₁ q₂ q₃
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq0 hq1 hq2 hq3 hqsum
    dsimp only at hd_w
    rw [← hwEq] at hd_w
    have hBaseW : modelCollarBaseProj w =
        (let T_base := evalShellTet (fun vl => shellVert (1 / 2) vl.1.1 vl.1.2) idx
         q₀ • T_base.1 + q₁ • T_base.2.1 + q₂ • T_base.2.2.1 + q₃ • T_base.2.2.2) := by
      dsimp [modelCollarBaseProj]
      rw [hwEq]
      exact hM_collar.2.1 idx q₀ q₁ q₂ q₃ hq0 hq1 hq2 hq3 hqsum
    have hHtW : modelCollarHeight w =
        (1 / 2 : ℝ) * (∑ k' : Fin 4, ∑ j' : Fin 4,
          ms96_baryWeight idx q₀ q₁ q₂ q₃ ((k', j'), ⟨1, by decide⟩)) := by
      dsimp [modelCollarHeight]
      rw [hd_w]
      have h1eq : (1 : Fin 2) = ⟨1, by decide⟩ := rfl
      simp only [h1eq]; ring
    have hBwd := hCollarBwd0 idx q₀ q₁ q₂ q₃ hq0 hq1 hq2 hq3 hqsum
    rcases idx with ⟨k, j, h, m⟩
    dsimp only at hBwd hBaseW
    obtain ⟨hlam0, hlam1, hlam2, hlamsum, huTriEq, hImp⟩ := hBwd
    have hLam := (hLamEval (1 / 2) h12_Ioo k j h _ _ _ hlam0 hlam1 hlam2 hlamsum).2
    rw [← huTriEq] at hLam
    rw [hBaseW, hHtW, hwEq]
    exact hImp hLam
  have hCollarEnds : ∀ u ∈ plTorusBdry (1 / 2),
      modelCollarPrismExt (u, 0) = u ∧
      modelCollarPrismExt (u, 1 / 2) = modelBdryRescale (1 / 2) (5 / 8) u := by
    intro u hu
    obtain ⟨k, j, h, lam₀, lam₁, lam₂, h0, h1, h2, hsum, huEq⟩ := hBdryTriCov (1 / 2) h12_Ioo u hu
    have hLam := (hLamEval (1 / 2) h12_Ioo k j h lam₀ lam₁ lam₂ h0 h1 h2 hsum).2
    dsimp only at huEq
    rw [← huEq] at hLam
    have hFwd := hCollarFwd0 k j h lam₀ lam₁ lam₂ h0 h1 h2 hsum
    dsimp only at hFwd
    rw [← huEq] at hFwd
    exact ⟨(hFwd hLam).1, (hFwd hLam).2.1⟩
  exact ⟨hρ_id, hρ_comp, hρ_maps, hPartShell, hΨ_all, hℱ_all, hπ_all,
    hPA_base, hMaps_base, hCollarFwd, hCollarBwd, hCollarEnds⟩

