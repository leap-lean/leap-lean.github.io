import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem csus_sls_star_tet_branches_and_carrier : csus_sls_TetSliceHyp →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (K_fcore : List AnnTri3) (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cells_core cells_MK : List PolyCell3),
      (σ_ori = 1 ∨ σ_ori = -1) →
      (sgn = 1 ∨ sgn = -1) →
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      ContinuousOn Φ_col (V_out \ O_sub) →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_IsDerivedCoreBase V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
        R_box η₀ cells_βin cells_βout K₀ V_S₀ K_fcore sideOfSimp →
      csus_IsBlendProps V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ K
        K₀ V_S₀ sideOfSimp cells_core cells_MK →
      (let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
       let Ψ_K := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
       let M_K := {y : R3 | y ∈ W_core ∧ 1 / 2 ≤ Ψ_K y}
       interior W_core = {y : R3 | y ∈ W_core ∧ r₁ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂} →
       (∀ y ∈ W_core, Ψ_K y = 1 / 2 → y ∈ M_K \ interior M_K) →
       ∃ (ℓ_C_of ℓ_A_of ℓ_B_of :
           (Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n ×
             Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n) → (R3 →ᵃ[ℝ] ℝ))
         (trisOf :
           (Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n ×
             Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n) → List AnnTri3),
         csus_sls_IsStarSliceSystem V_out O_sub σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ sgn
           K₀ V_S₀ sideOfSimp ℓ_C_of ℓ_A_of ℓ_B_of trisOf) :=
by
  
  
  
  let innerLin : R3 → (R3 →ₗ[ℝ] ℝ) := fun n =>
    { toFun := fun x => inner ℝ n x
      map_add' := fun x y => inner_add_right n x y
      map_smul' := fun r x => by simp [inner_smul_right] }

  have hInnerEq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring

  have hCrossCoord : ∀ u v : R3,
      (crossR3 u v) 0 = u 1 * v 2 - u 2 * v 1 ∧
      (crossR3 u v) 1 = u 2 * v 0 - u 0 * v 2 ∧
      (crossR3 u v) 2 = u 0 * v 1 - u 1 * v 0 := by
    intro u v
    simp [crossR3, BraidClosure.mkR3]

  have hInnerCross : ∀ a b c : R3, inner ℝ (crossR3 b c) a = det3Vec a b c := by
    intro a b c
    obtain ⟨hc0, hc1, hc2⟩ := hCrossCoord b c
    rw [hInnerEq, hc0, hc1, hc2]
    unfold det3Vec
    ring

  have hDet3Lin : ∀ (L : R3 →ₗ[ℝ] R3) (a b d : R3),
      det3Vec (L a) (L b) (L d) = LinearMap.det L * det3Vec a b d := by
    intro L a b d
    let b3 := PiLp.basisFun 2 ℝ (Fin 3)
    let M := (LinearMap.toMatrix b3 b3) L
    have hDetM : LinearMap.det L = M.det := (LinearMap.det_toMatrix b3 L).symm
    have hExp : ∀ (x : R3) (i : Fin 3),
        (L x) i = M i 0 * x 0 + M i 1 * x 1 + M i 2 * x 2 := by
      intro x i
      have hx : x = ∑ j : Fin 3, (b3.repr x j) • b3 j := (b3.sum_repr x).symm
      have hLx : L x = ∑ j : Fin 3, (b3.repr x j) • L (b3 j) := by
        conv_lhs => rw [hx]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => map_smul L _ _
      have hEntry : ∀ j : Fin 3, (L (b3 j)) i = M i j := by
        intro j
        have h1 : M i j = b3.repr (L (b3 j)) i := LinearMap.toMatrix_apply b3 b3 L i j
        rw [h1, PiLp.basisFun_repr]
      have hRepr : ∀ j : Fin 3, b3.repr x j = x j := by
        intro j
        rw [PiLp.basisFun_repr]
      rw [hLx, Fin.sum_univ_three]
      change ((b3.repr x 0) • L (b3 0) + (b3.repr x 1) • L (b3 1) + (b3.repr x 2) • L (b3 2)) i = _
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hRepr, hEntry]
      ring
    rw [hDetM, Matrix.det_fin_three]
    unfold det3Vec
    rw [hExp a 0, hExp a 1, hExp a 2, hExp b 0, hExp b 1, hExp b 2, hExp d 0, hExp d 1, hExp d 2]
    ring

  have hCramerTet : ∀ (T : Tet3), 0 < tetDet T →
      let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
      let bary : Fin 4 → R3 → ℝ := ![tetBary0 T, tetBary1 T, tetBary2 T, tetBary3 T]
      (∃ lam : Fin 4 → (R3 →ᵃ[ℝ] ℝ), ∀ (i : Fin 4) (x : R3), lam i x = bary i x) ∧
      (∀ x : R3, (∑ i : Fin 4, bary i x = 1) ∧ (∑ i : Fin 4, (bary i x) • vtx i = x)) ∧
      (∀ (c : Fin 4 → ℝ) (x : R3),
        (∑ i : Fin 4, c i = 1) → (∑ i : Fin 4, (c i) • vtx i = x) →
        ∀ i : Fin 4, bary i x = c i) ∧
      (∀ i j : Fin 4, bary i (vtx j) = if i = j then 1 else 0) ∧
      Function.Injective vtx ∧
      (∀ x : R3, x ∈ polyCellSet (tetCell T) ↔ ∀ i : Fin 4, 0 ≤ bary i x) ∧
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      interior (polyCellSet (tetCell T)) = {x : R3 | ∀ i : Fin 4, 0 < bary i x} ∧
      (interior (polyCellSet (tetCell T))).Nonempty := by
    intro T hDet vtx bary
    have hDet_ne : tetDet T ≠ 0 := ne_of_gt hDet
    let d₁ : R3 := T.2.1 - T.1
    let d₂ : R3 := T.2.2.1 - T.1
    let d₃ : R3 := T.2.2.2 - T.1
    let lam1 : R3 →ᵃ[ℝ] ℝ :=
      (tetDet T)⁻¹ • (innerLin (tetNormal1 T)).toAffineMap -
        AffineMap.const ℝ R3 (inner ℝ (tetNormal1 T) T.1 / tetDet T)
    let lam2 : R3 →ᵃ[ℝ] ℝ :=
      (tetDet T)⁻¹ • (innerLin (tetNormal2 T)).toAffineMap -
        AffineMap.const ℝ R3 (inner ℝ (tetNormal2 T) T.1 / tetDet T)
    let lam3 : R3 →ᵃ[ℝ] ℝ :=
      (tetDet T)⁻¹ • (innerLin (tetNormal3 T)).toAffineMap -
        AffineMap.const ℝ R3 (inner ℝ (tetNormal3 T) T.1 / tetDet T)
    let lam0 : R3 →ᵃ[ℝ] ℝ := AffineMap.const ℝ R3 (1 : ℝ) - lam1 - lam2 - lam3
    let lam : Fin 4 → (R3 →ᵃ[ℝ] ℝ) := ![lam0, lam1, lam2, lam3]
    have hLamEq : ∀ (i : Fin 4) (x : R3), lam i x = bary i x := by
      intro i x
      fin_cases i
      · dsimp [lam, bary, lam0, lam1, lam2, lam3, innerLin, tetBary0, tetBary1, tetBary2, tetBary3]
        simp only [inner_sub_right]
        ring
      · dsimp [lam, bary, lam1, innerLin, tetBary1]
        rw [inner_sub_right]
        ring
      · dsimp [lam, bary, lam2, innerLin, tetBary2]
        rw [inner_sub_right]
        ring
      · dsimp [lam, bary, lam3, innerLin, tetBary3]
        rw [inner_sub_right]
        ring
    have hRecon : ∀ x : R3, (∑ i : Fin 4, bary i x = 1) ∧ (∑ i : Fin 4, (bary i x) • vtx i = x) := by
      intro x
      have hSum1 : ∑ i : Fin 4, bary i x = 1 := by
        rw [Fin.sum_univ_four]
        dsimp [bary, tetBary0]
        ring
      refine ⟨hSum1, ?_⟩
      let δ : R3 := x - T.1
      have hLag : ∀ q : Fin 3,
          inner ℝ (tetNormal1 T) δ * d₁ q +
          inner ℝ (tetNormal2 T) δ * d₂ q +
          inner ℝ (tetNormal3 T) δ * d₃ q = tetDet T * δ q := by
        intro q
        have hDetEq : tetDet T = det3Vec d₁ d₂ d₃ := rfl
        rw [tetNormal1, tetNormal2, tetNormal3, hDetEq,
          hInnerCross δ d₂ d₃, hInnerCross δ d₃ d₁, hInnerCross δ d₁ d₂]
        unfold det3Vec
        fin_cases q
        · change _ * d₁ 0 + _ * d₂ 0 + _ * d₃ 0 = _ * δ 0; ring
        · change _ * d₁ 1 + _ * d₂ 1 + _ * d₃ 1 = _ * δ 1; ring
        · change _ * d₁ 2 + _ * d₂ 2 + _ * d₃ 2 = _ * δ 2; ring
      ext q
      change (∑ i : Fin 4, (bary i x) • vtx i) q = x q
      rw [Fin.sum_univ_four]
      dsimp [bary, vtx]
      have hq := hLag q
      have hδq : δ q = x q - (T.1) q := rfl
      have hd1q : d₁ q = (T.2.1) q - (T.1) q := rfl
      have hd2q : d₂ q = (T.2.2.1) q - (T.1) q := rfl
      have hd3q : d₃ q = (T.2.2.2) q - (T.1) q := rfl
      have hb0 : tetBary0 T x = 1 - tetBary1 T x - tetBary2 T x - tetBary3 T x := rfl
      have hb1 : tetBary1 T x * tetDet T = inner ℝ (tetNormal1 T) δ :=
        div_mul_cancel₀ _ hDet_ne
      have hb2 : tetBary2 T x * tetDet T = inner ℝ (tetNormal2 T) δ :=
        div_mul_cancel₀ _ hDet_ne
      have hb3 : tetBary3 T x * tetDet T = inner ℝ (tetNormal3 T) δ :=
        div_mul_cancel₀ _ hDet_ne
      apply mul_right_cancel₀ hDet_ne
      calc (tetBary0 T x * (T.1) q + tetBary1 T x * (T.2.1) q +
            tetBary2 T x * (T.2.2.1) q + tetBary3 T x * (T.2.2.2) q) * tetDet T
          = (tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x) * (T.1) q * tetDet T +
            (tetBary1 T x * tetDet T) * d₁ q +
            (tetBary2 T x * tetDet T) * d₂ q +
            (tetBary3 T x * tetDet T) * d₃ q := by
              rw [hd1q, hd2q, hd3q]; ring
        _ = 1 * (T.1) q * tetDet T + tetDet T * δ q := by
              rw [hb0, hb1, hb2, hb3, ← hq]; ring
        _ = x q * tetDet T := by rw [hδq]; ring
    have hUniq : ∀ (c : Fin 4 → ℝ) (x : R3),
        (∑ i : Fin 4, c i = 1) → (∑ i : Fin 4, (c i) • vtx i = x) →
        ∀ i : Fin 4, bary i x = c i := by
      intro c x hc1 hcx
      have hSub : x - T.1 = c 1 • d₁ + c 2 • d₂ + c 3 • d₃ := by
        rw [← hcx, Fin.sum_univ_four]
        dsimp [vtx, d₁, d₂, d₃]
        have hc0 : c 0 = 1 - c 1 - c 2 - c 3 := by
          rw [Fin.sum_univ_four] at hc1; linarith
        ext q
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0]
        ring
      have hPair :
          inner ℝ (tetNormal1 T) d₁ = tetDet T ∧ inner ℝ (tetNormal1 T) d₂ = 0 ∧ inner ℝ (tetNormal1 T) d₃ = 0 ∧
          inner ℝ (tetNormal2 T) d₁ = 0 ∧ inner ℝ (tetNormal2 T) d₂ = tetDet T ∧ inner ℝ (tetNormal2 T) d₃ = 0 ∧
          inner ℝ (tetNormal3 T) d₁ = 0 ∧ inner ℝ (tetNormal3 T) d₂ = 0 ∧ inner ℝ (tetNormal3 T) d₃ = tetDet T := by
        simp only [tetNormal1, tetNormal2, tetNormal3, tetDet, hInnerCross]
        unfold det3Vec
        refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      have hb1 : tetBary1 T x = c 1 := by
        dsimp [tetBary1]
        rw [hSub, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right,
          hPair.1, hPair.2.1, hPair.2.2.1]
        field_simp [hDet_ne]
        ring
      have hb2 : tetBary2 T x = c 2 := by
        dsimp [tetBary2]
        rw [hSub, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right,
          hPair.2.2.2.1, hPair.2.2.2.2.1, hPair.2.2.2.2.2.1]
        field_simp [hDet_ne]
        ring
      have hb3 : tetBary3 T x = c 3 := by
        dsimp [tetBary3]
        rw [hSub, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right,
          hPair.2.2.2.2.2.2.1, hPair.2.2.2.2.2.2.2.1, hPair.2.2.2.2.2.2.2.2]
        field_simp [hDet_ne]
        ring
      have hb0 : tetBary0 T x = c 0 := by
        dsimp [tetBary0]
        rw [hb1, hb2, hb3]
        rw [Fin.sum_univ_four] at hc1
        linarith
      intro i
      fin_cases i
      · exact hb0
      · exact hb1
      · exact hb2
      · exact hb3
    have hBaryVtx : ∀ i j : Fin 4, bary i (vtx j) = if i = j then 1 else 0 := by
      intro i j
      let c : Fin 4 → ℝ := fun k => if k = j then 1 else 0
      have hc1 : ∑ k : Fin 4, c k = 1 := by simp [c]
      have hcx : ∑ k : Fin 4, (c k) • vtx k = vtx j := by simp [c]
      exact hUniq c (vtx j) hc1 hcx i
    have hInjVtx : Function.Injective vtx := by
      intro i j hij
      have h1 := hBaryVtx i i
      have h2 := hBaryVtx i j
      rw [hij] at h1
      rw [if_pos rfl] at h1
      by_contra hne
      rw [if_neg hne] at h2
      linarith
    have hCellIff : ∀ x : R3, x ∈ polyCellSet (tetCell T) ↔ ∀ i : Fin 4, 0 ≤ bary i x := by
      intro x
      simp only [polyCellSet, tetCell, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, inner_neg_left]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩ i
        have hi1 : 0 ≤ inner ℝ (tetNormal1 T) (x - T.1) := by rw [inner_sub_right]; linarith
        have hi2 : 0 ≤ inner ℝ (tetNormal2 T) (x - T.1) := by rw [inner_sub_right]; linarith
        have hi3 : 0 ≤ inner ℝ (tetNormal3 T) (x - T.1) := by rw [inner_sub_right]; linarith
        have hi0 : inner ℝ (tetNormal1 T) (x - T.1) + inner ℝ (tetNormal2 T) (x - T.1) +
            inner ℝ (tetNormal3 T) (x - T.1) ≤ tetDet T := by
          have h4' : inner ℝ (tetNormal0 T) (x - T.1) ≤ tetDet T := by
            rw [inner_sub_right]; linarith
          simpa only [tetNormal0, inner_add_left] using h4'
        fin_cases i
        · dsimp [bary, tetBary0, tetBary1, tetBary2, tetBary3]
          have hsum_le : (inner ℝ (tetNormal1 T) (x - T.1) + inner ℝ (tetNormal2 T) (x - T.1) +
              inner ℝ (tetNormal3 T) (x - T.1)) / tetDet T ≤ 1 :=
            (div_le_one hDet).mpr hi0
          linarith [show inner ℝ (tetNormal1 T) (x - T.1) / tetDet T +
              inner ℝ (tetNormal2 T) (x - T.1) / tetDet T +
              inner ℝ (tetNormal3 T) (x - T.1) / tetDet T =
            (inner ℝ (tetNormal1 T) (x - T.1) + inner ℝ (tetNormal2 T) (x - T.1) +
              inner ℝ (tetNormal3 T) (x - T.1)) / tetDet T by ring]
        · exact div_nonneg hi1 (le_of_lt hDet)
        · exact div_nonneg hi2 (le_of_lt hDet)
        · exact div_nonneg hi3 (le_of_lt hDet)
      · intro hb
        have hb0 := hb 0
        have hb1 := hb 1
        have hb2 := hb 2
        have hb3 := hb 3
        dsimp [bary, tetBary0, tetBary1, tetBary2, tetBary3] at hb0 hb1 hb2 hb3
        have hi1 : 0 ≤ inner ℝ (tetNormal1 T) (x - T.1) := by
          have := mul_nonneg hb1 (le_of_lt hDet)
          rwa [div_mul_cancel₀ _ hDet_ne] at this
        have hi2 : 0 ≤ inner ℝ (tetNormal2 T) (x - T.1) := by
          have := mul_nonneg hb2 (le_of_lt hDet)
          rwa [div_mul_cancel₀ _ hDet_ne] at this
        have hi3 : 0 ≤ inner ℝ (tetNormal3 T) (x - T.1) := by
          have := mul_nonneg hb3 (le_of_lt hDet)
          rwa [div_mul_cancel₀ _ hDet_ne] at this
        have hsum_le : (inner ℝ (tetNormal1 T) (x - T.1) + inner ℝ (tetNormal2 T) (x - T.1) +
            inner ℝ (tetNormal3 T) (x - T.1)) / tetDet T ≤ 1 := by
          linarith [show (inner ℝ (tetNormal1 T) (x - T.1) + inner ℝ (tetNormal2 T) (x - T.1) +
              inner ℝ (tetNormal3 T) (x - T.1)) / tetDet T =
            inner ℝ (tetNormal1 T) (x - T.1) / tetDet T +
              inner ℝ (tetNormal2 T) (x - T.1) / tetDet T +
              inner ℝ (tetNormal3 T) (x - T.1) / tetDet T by ring]
        have hi0 : inner ℝ (tetNormal0 T) (x - T.1) ≤ tetDet T := by
          have := (div_le_one hDet).mp hsum_le
          simpa only [tetNormal0, inner_add_left] using this
        rw [inner_sub_right] at hi1 hi2 hi3 hi0
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hHull : polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) := by
      refine Set.Subset.antisymm ?_ ?_
      · intro x hx
        have hb := (hCellIff x).mp hx
        obtain ⟨hsum1, hsumx⟩ := hRecon x
        rw [← hsumx]
        refine (convex_convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3)).sum_mem
          (fun i _ => hb i) (by simpa using hsum1) ?_
        intro i _
        apply subset_convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3)
        fin_cases i <;> simp [vtx]
      · refine convexHull_min ?_ ?_
        · intro x hx
          rw [hCellIff]
          rcases hx with rfl | rfl | rfl | rfl
          · intro i; rw [show T.1 = vtx 0 from rfl, hBaryVtx i 0]; split_ifs <;> norm_num
          · intro i; rw [show T.2.1 = vtx 1 from rfl, hBaryVtx i 1]; split_ifs <;> norm_num
          · intro i; rw [show T.2.2.1 = vtx 2 from rfl, hBaryVtx i 2]; split_ifs <;> norm_num
          · intro i; rw [show T.2.2.2 = vtx 3 from rfl, hBaryVtx i 3]; split_ifs <;> norm_num
        · intro x hx y hy a b ha hb_nn hab p hp
          calc inner ℝ p.1 (a • x + b • y)
              = a * inner ℝ p.1 x + b * inner ℝ p.1 y := by
                  rw [inner_add_right, inner_smul_right, inner_smul_right]
            _ ≤ a * p.2 + b * p.2 :=
                  add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
                    (mul_le_mul_of_nonneg_left (hy p hp) hb_nn)
            _ = (a + b) * p.2 := by ring
            _ = p.2 := by rw [hab, one_mul]
    let b_star : R3 := ∑ j : Fin 4, (1 / 4 : ℝ) • vtx j
    have hb_star : ∀ i : Fin 4, bary i b_star = 1 / 4 := by
      refine hUniq (fun _ => 1 / 4) b_star ?_ rfl
      norm_num
    have hIntEq : interior (polyCellSet (tetCell T)) = {x : R3 | ∀ i : Fin 4, 0 < bary i x} := by
      refine Set.Subset.antisymm ?_ ?_
      · intro x hx i
        have hx_cell : x ∈ polyCellSet (tetCell T) := interior_subset hx
        have hge : 0 ≤ bary i x := (hCellIff x).mp hx_cell i
        rcases lt_or_eq_of_le hge with hpos | hzero
        · exact hpos
        · exfalso
          obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
          let D : ℝ := ‖b_star - x‖ + 1
          have hD_pos : 0 < D := by dsimp [D]; linarith [norm_nonneg (b_star - x)]
          let s : ℝ := ε / (2 * D)
          have hs_pos : 0 < s := div_pos hε (by linarith)
          let z : R3 := AffineMap.lineMap x b_star (-s)
          have hz_sub : z - x = (-s) • (b_star - x) := by
            dsimp [z]
            rw [AffineMap.lineMap_apply_module]
            ext q
            change ((1 - -s) • x + -s • b_star - x) q = ((-s) • (b_star - x)) q
            simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          have hz_ball : z ∈ Metric.ball x ε := by
            rw [Metric.mem_ball, dist_eq_norm, hz_sub, norm_smul,
              Real.norm_eq_abs, abs_neg, abs_of_pos hs_pos]
            have hle : ‖b_star - x‖ < D := by dsimp [D]; linarith
            calc s * ‖b_star - x‖ < s * D := mul_lt_mul_of_pos_left hle hs_pos
              _ = ε / 2 := by dsimp [s]; field_simp [ne_of_gt hD_pos]
              _ < ε := by linarith
          have hz_cell : z ∈ polyCellSet (tetCell T) := interior_subset (hBall hz_ball)
          have hz_ge : 0 ≤ bary i z := (hCellIff z).mp hz_cell i
          have hz_val : bary i z = -s * (1 / 4) := by
            rw [← hLamEq i z]
            change (lam i) (AffineMap.lineMap x b_star (-s)) = _
            rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
              hLamEq i x, hLamEq i b_star, ← hzero, hb_star i]
            ring
          linarith
      · have hOpen : IsOpen {x : R3 | ∀ i : Fin 4, 0 < bary i x} := by
          have hSetEq : {x : R3 | ∀ i : Fin 4, 0 < bary i x} =
              ⋂ i : Fin 4, {x : R3 | 0 < lam i x} := by
            ext x; simp [hLamEq]
          rw [hSetEq]
          exact isOpen_iInter_of_finite fun i =>
            isOpen_lt continuous_const (AffineMap.continuous_of_finiteDimensional (lam i))
        refine interior_maximal (fun x hx => ?_) hOpen
        rw [hCellIff]
        exact fun i => le_of_lt (hx i)
    have hIntNE : (interior (polyCellSet (tetCell T))).Nonempty := by
      refine ⟨b_star, ?_⟩
      rw [hIntEq]
      intro i
      rw [hb_star i]
      norm_num
    exact ⟨⟨lam, hLamEq⟩, hRecon, hUniq, hBaryVtx, hInjVtx, hCellIff, hHull, hIntEq, hIntNE⟩

  have hCollarDet02 : ∀ (T : Tet3) (inV0 : Fin 4 → Bool) (τ : AnnTri3)
      (X_sh : Set R3) (cells_β : List PolyCell3) (β Φ_col : R3 → R3)
      (A_Φ : R3 →ᵃ[ℝ] R3) (σ_ori sgn c c_s : ℝ),
      0 < tetDet T →
      (σ_ori = 1 ∨ σ_ori = -1) →
      (sgn = 1 ∨ sgn = -1) →
      (∃ i : Fin 4, inV0 i = true) →
      (∃ j : Fin 4, inV0 j = false) →
      IsPolyCellPartition X_sh cells_β →
      (∀ H ∈ cells_β, ∃ B : R3 →ᵃ[ℝ] R3,
        0 < σ_ori * LinearMap.det B.linear ∧ Set.EqOn β B (polyCellSet H)) →
      (let Δ_T := polyCellSet (tetCell T)
       let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
       let V0_fin := (Finset.univ : Finset (Fin 4)).filter (fun i => inV0 i = true)
       let V1_fin := (Finset.univ : Finset (Fin 4)).filter (fun j => inV0 j = false)
       let ξ_T : R3 := ((V1_fin.card : ℝ)⁻¹ • ∑ j ∈ V1_fin, vtx j) -
         ((V0_fin.card : ℝ)⁻¹ • ∑ i ∈ V0_fin, vtx i)
       Set.EqOn Φ_col A_Φ Δ_T →
       (∀ y ∈ Δ_T, Φ_col y ∈ X_sh ∧ β (Φ_col y) = y) →
       (∀ i : Fin 4, inV0 i = true → (Φ_col (vtx i)) 1 = c) →
       (∀ j : Fin 4, inV0 j = false → 0 < sgn * ((Φ_col (vtx j)) 1 - c)) →
       τ.1 ∈ Δ_T → τ.2.1 ∈ Δ_T → τ.2.2 ∈ Δ_T →
       ((Φ_col τ.1) 1 = c_s ∧ (Φ_col τ.2.1) 1 = c_s ∧ (Φ_col τ.2.2) 1 = c_s) →
       0 < (sgn * σ_ori) * det3Vec (τ.2.1 - τ.1) ξ_T (τ.2.2 - τ.1) →
       0 < ((Φ_col τ.2.1) 0 - (Φ_col τ.1) 0) * ((Φ_col τ.2.2) 2 - (Φ_col τ.1) 2) -
           ((Φ_col τ.2.1) 2 - (Φ_col τ.1) 2) * ((Φ_col τ.2.2) 0 - (Φ_col τ.1) 0)) := by
    intro T inV0 τ X_sh cells_β β Φ_col A_Φ σ_ori sgn c c_s
      hDet hσ hsgn hEx0 hEx1 hPart hCells
      Δ_T vtx V0_fin V1_fin ξ_T
      hEqA hRet hCol0 hCol1 hτ0 hτ1 hτ2 hτ_cs hOri_τ
    obtain ⟨_, _, _, hBaryVtx, _, hCellIff, _, _, hIntNE⟩ := hCramerTet T hDet
    have hVtx_mem : ∀ k : Fin 4, vtx k ∈ Δ_T := by
      intro k
      rw [hCellIff]
      intro i
      rw [hBaryVtx i k]
      split_ifs <;> norm_num
    have hCont_A : Continuous A_Φ := AffineMap.continuous_of_finiteDimensional A_Φ
    have hClosed_CH : ∀ H : PolyCell3, IsClosed (A_Φ ⁻¹' polyCellSet H) := by
      intro H
      have hClosed_H : IsClosed (polyCellSet H) := by
        have hEq : polyCellSet H = ⋂ p ∈ H, {u : R3 | inner ℝ p.1 u ≤ p.2} := by
          ext u; simp [polyCellSet]
        rw [hEq]
        exact isClosed_biInter fun p _ =>
          isClosed_le (LinearMap.continuous_of_finiteDimensional (innerLin p.1)) continuous_const
      exact hClosed_H.preimage hCont_A
    let unionOf : List PolyCell3 → Set R3 :=
      fun L => L.foldr (fun H acc => (A_Φ ⁻¹' polyCellSet H) ∪ acc) ∅
    have hClosed_union : ∀ L : List PolyCell3, IsClosed (unionOf L) := by
      intro L
      induction L with
      | nil => exact isClosed_empty
      | cons H rs ih => exact (hClosed_CH H).union ih
    have hMem_union : ∀ (L : List PolyCell3) (x : R3),
        x ∈ unionOf L ↔ ∃ H ∈ L, x ∈ A_Φ ⁻¹' polyCellSet H := by
      intro L x
      induction L with
      | nil => simp [unionOf]
      | cons H rs ih =>
          change x ∈ (A_Φ ⁻¹' polyCellSet H) ∪ unionOf rs ↔ _
          rw [Set.mem_union, ih]
          simp [List.mem_cons, or_and_right, exists_or]
    have hExtract : ∀ (L : List PolyCell3) (U : Set R3),
        IsOpen U → U.Nonempty → U ⊆ unionOf L →
        ∃ H ∈ L, ∃ z ∈ U, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball z ρ ⊆ U ∩ (A_Φ ⁻¹' polyCellSet H) := by
      intro L
      induction L with
      | nil =>
          intro U _ ⟨z, hz⟩ hSub
          exfalso
          exact hSub hz
      | cons H₀ rs ih =>
          intro U hOpenU hNE hSub
          by_cases hDiff : (U \ unionOf rs).Nonempty
          · obtain ⟨z, hzU, hzNot⟩ := hDiff
            have hOpenDiff : IsOpen (U \ unionOf rs) := hOpenU.sdiff (hClosed_union rs)
            obtain ⟨ρ, hρ, hBall⟩ := Metric.isOpen_iff.mp hOpenDiff z ⟨hzU, hzNot⟩
            refine ⟨H₀, List.mem_cons_self, z, hzU, ρ, hρ, ?_⟩
            intro x hx
            obtain ⟨hxU, hxNot⟩ := hBall hx
            refine ⟨hxU, ?_⟩
            rcases hSub hxU with hxH₀ | hxRs
            · exact hxH₀
            · exact absurd hxRs hxNot
          · refine let ⟨H, hH, z, hz, ρ, hρ, hB⟩ := ih U hOpenU hNE (fun x hx => ?_)
              ⟨H, List.mem_cons_of_mem H₀ hH, z, hz, ρ, hρ, hB⟩
            by_contra hxNot
            exact hDiff ⟨x, hx, hxNot⟩
    have hCov_int : interior Δ_T ⊆ unionOf cells_β := by
      intro x hx
      rw [hMem_union]
      have hxΔ : x ∈ Δ_T := interior_subset hx
      have hxSh : Φ_col x ∈ X_sh := (hRet x hxΔ).1
      rw [hPart.2.2] at hxSh
      obtain ⟨H, hH, hxH⟩ := hxSh
      rw [hEqA hxΔ] at hxH
      exact ⟨H, hH, hxH⟩
    obtain ⟨H, hH_mem, z_star, hz_int, ρ, hρ, hBall⟩ :=
      hExtract cells_β (interior Δ_T) isOpen_interior hIntNE hCov_int
    obtain ⟨B, hDetB, hEqB⟩ := hCells H hH_mem
    have hBA_ball : ∀ x ∈ Metric.ball z_star ρ, B (A_Φ x) = x := by
      intro x hx
      obtain ⟨hx_int, hx_H⟩ := hBall hx
      have hxΔ : x ∈ Δ_T := interior_subset hx_int
      calc B (A_Φ x) = β (A_Φ x) := (hEqB hx_H).symm
        _ = β (Φ_col x) := by rw [← hEqA hxΔ]
        _ = x := (hRet x hxΔ).2
    have hComp_id : B.linear.comp A_Φ.linear = LinearMap.id := by
      apply LinearMap.ext
      intro v
      change B.linear (A_Φ.linear v) = v
      let D : ℝ := ‖v‖ + 1
      have hD_pos : 0 < D := by dsimp [D]; linarith [norm_nonneg v]
      let s : ℝ := ρ / (2 * D)
      have hs_pos : 0 < s := div_pos hρ (by linarith)
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hz_self : B (A_Φ z_star) = z_star := hBA_ball z_star (Metric.mem_ball_self hρ)
      have hz_shift_mem : (s • v + z_star) ∈ Metric.ball z_star ρ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
          Real.norm_eq_abs, abs_of_pos hs_pos]
        have hlt : ‖v‖ < D := by dsimp [D]; linarith
        calc s * ‖v‖ < s * D := mul_lt_mul_of_pos_left hlt hs_pos
          _ = ρ / 2 := by dsimp [s]; field_simp [ne_of_gt hD_pos]
          _ < ρ := by linarith
      have hz_shift : B (A_Φ (s • v + z_star)) = s • v + z_star :=
        hBA_ball (s • v + z_star) hz_shift_mem
      have hVadd : B (A_Φ (s • v + z_star)) = s • B.linear (A_Φ.linear v) + B (A_Φ z_star) := by
        have h1 : A_Φ (s • v + z_star) = A_Φ.linear (s • v) + A_Φ z_star :=
          A_Φ.map_vadd z_star (s • v)
        have h2 : B (A_Φ.linear (s • v) + A_Φ z_star) =
            B.linear (A_Φ.linear (s • v)) + B (A_Φ z_star) :=
          B.map_vadd (A_Φ z_star) (A_Φ.linear (s • v))
        rw [h1, h2, map_smul, map_smul]
      rw [hz_shift, hz_self] at hVadd
      have hSmulEq : s • B.linear (A_Φ.linear v) = s • v := add_right_cancel hVadd.symm
      simpa only [inv_smul_smul₀ hs_ne] using congr_arg (fun w : R3 => s⁻¹ • w) hSmulEq
    have hDetProd : LinearMap.det B.linear * LinearMap.det A_Φ.linear = 1 := by
      rw [← LinearMap.det_comp, hComp_id, LinearMap.det_id]
    have hσ_sq : σ_ori * σ_ori = 1 := by
      rcases hσ with rfl | rfl <;> norm_num
    have hDetA_pos : 0 < σ_ori * LinearMap.det A_Φ.linear := by nlinarith
    have hDecomp : ∀ p : R3, A_Φ.linear p = A_Φ p - A_Φ 0 :=
      fun p => congr_fun (AffineMap.decomp' A_Φ) p
    have hDiffA : ∀ p q : R3, A_Φ.linear (p - q) = A_Φ p - A_Φ q := by
      intro p q
      rw [map_sub, hDecomp p, hDecomp q]
      abel
    let a₁ : R3 := τ.2.1 - τ.1
    let a₂ : R3 := τ.2.2 - τ.1
    let u₁ : R3 := A_Φ.linear a₁
    let u₂ : R3 := A_Φ.linear a₂
    let w : R3 := A_Φ.linear ξ_T
    have hu₁_eq : u₁ = Φ_col τ.2.1 - Φ_col τ.1 := by
      dsimp [u₁, a₁]; rw [hDiffA, hEqA hτ1, hEqA hτ0]
    have hu₂_eq : u₂ = Φ_col τ.2.2 - Φ_col τ.1 := by
      dsimp [u₂, a₂]; rw [hDiffA, hEqA hτ2, hEqA hτ0]
    have hu₁_1 : u₁ 1 = 0 := by
      rw [hu₁_eq, PiLp.sub_apply, hτ_cs.2.1, hτ_cs.1, sub_self]
    have hu₂_1 : u₂ 1 = 0 := by
      rw [hu₂_eq, PiLp.sub_apply, hτ_cs.2.2, hτ_cs.1, sub_self]
    obtain ⟨i₀, hi₀⟩ := hEx0
    obtain ⟨j₀, hj₀⟩ := hEx1
    have hV0_ne : V0_fin.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    have hV1_ne : V1_fin.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    have hV0_pos : (0 : ℝ) < (V0_fin.card : ℝ) := Nat.cast_pos.mpr hV0_ne.card_pos
    have hV1_pos : (0 : ℝ) < (V1_fin.card : ℝ) := Nat.cast_pos.mpr hV1_ne.card_pos
    have hV0_ne0 : (V0_fin.card : ℝ) ≠ 0 := ne_of_gt hV0_pos
    have hV1_ne0 : (V1_fin.card : ℝ) ≠ 0 := ne_of_gt hV1_pos
    have hCoord1Lin : ∀ s : Finset (Fin 4),
        (A_Φ.linear (∑ k ∈ s, vtx k)) 1 = (∑ k ∈ s, (A_Φ (vtx k)) 1) - (s.card : ℝ) * (A_Φ 0) 1 := by
      intro s
      rw [map_sum]
      have hEval1 : ∀ f : Fin 4 → R3, (∑ k ∈ s, f k) 1 = ∑ k ∈ s, (f k) 1 := by
        intro f
        let π1 : R3 →ₗ[ℝ] ℝ := { toFun := fun x => x 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        exact map_sum π1 f s
      rw [hEval1]
      have hTerm : ∀ k ∈ s, (A_Φ.linear (vtx k)) 1 = (A_Φ (vtx k)) 1 - (A_Φ 0) 1 := by
        intro k _
        rw [hDecomp (vtx k), PiLp.sub_apply]
      rw [Finset.sum_congr rfl hTerm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hw1_eq : w 1 = (V1_fin.card : ℝ)⁻¹ * ∑ j ∈ V1_fin, ((Φ_col (vtx j)) 1 - c) := by
      dsimp [w, ξ_T]
      rw [map_sub, map_smul, map_smul, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, hCoord1Lin V1_fin, hCoord1Lin V0_fin]
      have hSum0 : ∑ i ∈ V0_fin, (A_Φ (vtx i)) 1 = (V0_fin.card : ℝ) * c := by
        have hEach : ∀ i ∈ V0_fin, (A_Φ (vtx i)) 1 = c := by
          intro i hi
          rw [← hEqA (hVtx_mem i)]
          exact hCol0 i (Finset.mem_filter.mp hi).2
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul]
      have hSum1 : ∑ j ∈ V1_fin, (A_Φ (vtx j)) 1 = ∑ j ∈ V1_fin, (Φ_col (vtx j)) 1 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hEqA (hVtx_mem j)]
      have hSub1 : ∑ j ∈ V1_fin, ((Φ_col (vtx j)) 1 - c) =
          (∑ j ∈ V1_fin, (Φ_col (vtx j)) 1) - (V1_fin.card : ℝ) * c := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hSum0, hSum1, hSub1]
      field_simp [hV0_ne0, hV1_ne0]
      ring
    have hsgn_w1_pos : 0 < sgn * w 1 := by
      rw [hw1_eq]
      have hRewrite : sgn * ((V1_fin.card : ℝ)⁻¹ * ∑ j ∈ V1_fin, ((Φ_col (vtx j)) 1 - c)) =
          (V1_fin.card : ℝ)⁻¹ * ∑ j ∈ V1_fin, sgn * ((Φ_col (vtx j)) 1 - c) := by
        rw [← mul_assoc, mul_comm sgn (V1_fin.card : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
      rw [hRewrite]
      refine mul_pos (inv_pos.mpr hV1_pos) (Finset.sum_pos ?_ hV1_ne)
      intro j hj
      exact hCol1 j (Finset.mem_filter.mp hj).2
    have hCofactor : det3Vec u₁ w u₂ = w 1 * (u₁ 0 * u₂ 2 - u₁ 2 * u₂ 0) := by
      unfold det3Vec; rw [hu₁_1, hu₂_1]; ring
    have hProdPos : 0 < (σ_ori * LinearMap.det A_Φ.linear) *
        ((sgn * σ_ori) * det3Vec a₁ ξ_T a₂) :=
      mul_pos hDetA_pos hOri_τ
    have hProdEq : (σ_ori * LinearMap.det A_Φ.linear) *
        ((sgn * σ_ori) * det3Vec a₁ ξ_T a₂) =
        (sgn * w 1) * (u₁ 0 * u₂ 2 - u₁ 2 * u₂ 0) := by
      calc (σ_ori * LinearMap.det A_Φ.linear) * ((sgn * σ_ori) * det3Vec a₁ ξ_T a₂)
          = (σ_ori * σ_ori) * sgn * (LinearMap.det A_Φ.linear * det3Vec a₁ ξ_T a₂) := by ring
        _ = 1 * sgn * det3Vec u₁ w u₂ := by rw [hσ_sq, ← hDet3Lin A_Φ.linear a₁ ξ_T a₂]
        _ = (sgn * w 1) * (u₁ 0 * u₂ 2 - u₁ 2 * u₂ 0) := by rw [hCofactor]; ring
    rw [hProdEq] at hProdPos
    have hDet02_u : 0 < u₁ 0 * u₂ 2 - u₁ 2 * u₂ 0 := by nlinarith
    simpa only [hu₁_eq, hu₂_eq, PiLp.sub_apply] using hDet02_u

  have hFaceSeamEq : ∀ (F : Set R3) (ℓ_C₁ ℓ_A₁ ℓ_B₁ ℓ_C₂ ℓ_A₂ ℓ_B₂ : R3 →ᵃ[ℝ] ℝ) (I : Set R3),
      Set.EqOn ℓ_C₁ ℓ_C₂ F → Set.EqOn ℓ_A₁ ℓ_A₂ F → Set.EqOn ℓ_B₁ ℓ_B₂ F →
      (csus_sls_IsFaceSliceSeg F ℓ_C₁ ℓ_A₁ ℓ_B₁ I ↔ csus_sls_IsFaceSliceSeg F ℓ_C₂ ℓ_A₂ ℓ_B₂ I) := by
    intro F ℓ_C₁ ℓ_A₁ ℓ_B₁ ℓ_C₂ ℓ_A₂ ℓ_B₂ I hC hA hB
    have hSet1 : {y ∈ F | ℓ_C₁ y = 0 ∧ ℓ_A₁ y ≤ 0} = {y ∈ F | ℓ_C₂ y = 0 ∧ ℓ_A₂ y ≤ 0} := by
      ext y; exact and_congr_right fun hy => by rw [hC hy, hA hy]
    have hEx2 : (∃ y ∈ F, ℓ_A₁ y = 0 ∧ ℓ_C₁ y < 0 ∧ 0 ≤ ℓ_B₁ y) ↔
        (∃ y ∈ F, ℓ_A₂ y = 0 ∧ ℓ_C₂ y < 0 ∧ 0 ≤ ℓ_B₂ y) :=
      exists_congr fun y => and_congr_right fun hy => by rw [hA hy, hC hy, hB hy]
    have hSet2 : {y ∈ F | ℓ_A₁ y = 0 ∧ ℓ_C₁ y ≤ 0 ∧ 0 ≤ ℓ_B₁ y} =
        {y ∈ F | ℓ_A₂ y = 0 ∧ ℓ_C₂ y ≤ 0 ∧ 0 ≤ ℓ_B₂ y} := by
      ext y; exact and_congr_right fun hy => by rw [hA hy, hC hy, hB hy]
    have hEx3 : (∃ y ∈ F, ℓ_B₁ y = 0 ∧ 0 < ℓ_A₁ y) ↔ (∃ y ∈ F, ℓ_B₂ y = 0 ∧ 0 < ℓ_A₂ y) :=
      exists_congr fun y => and_congr_right fun hy => by rw [hB hy, hA hy]
    have hSet3 : {y ∈ F | ℓ_B₁ y = 0 ∧ 0 ≤ ℓ_A₁ y} = {y ∈ F | ℓ_B₂ y = 0 ∧ 0 ≤ ℓ_A₂ y} := by
      ext y; exact and_congr_right fun hy => by rw [hB hy, hA hy]
    unfold csus_sls_IsFaceSliceSeg
    rw [hSet1, hEx2, hSet2, hEx3, hSet3]

  have hFaceSeamNegA : ∀ (F : Set R3) (ℓ_C₁ ℓ_A₁ ℓ_B₁ ℓ_C₂ ℓ_A₂ ℓ_B₂ : R3 →ᵃ[ℝ] ℝ) (I : Set R3),
      Set.EqOn ℓ_C₁ ℓ_C₂ F →
      (∀ y ∈ F, ℓ_A₁ y < 0) →
      (∀ y ∈ F, ℓ_A₂ y < 0) →
      (csus_sls_IsFaceSliceSeg F ℓ_C₁ ℓ_A₁ ℓ_B₁ I ↔ csus_sls_IsFaceSliceSeg F ℓ_C₂ ℓ_A₂ ℓ_B₂ I) := by
    intro F ℓ_C₁ ℓ_A₁ ℓ_B₁ ℓ_C₂ ℓ_A₂ ℓ_B₂ I hC hNeg1 hNeg2
    have hRed : ∀ (ℓ_C ℓ_A ℓ_B : R3 →ᵃ[ℝ] ℝ),
        (∀ y ∈ F, ℓ_A y < 0) →
        (csus_sls_IsFaceSliceSeg F ℓ_C ℓ_A ℓ_B I ↔ I = {y ∈ F | ℓ_C y = 0}) := by
      intro ℓ_C ℓ_A ℓ_B hNeg
      unfold csus_sls_IsFaceSliceSeg
      have hSet : {y ∈ F | ℓ_C y = 0 ∧ ℓ_A y ≤ 0} = {y ∈ F | ℓ_C y = 0} := by
        ext y
        simp only [Set.mem_setOf_eq]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, le_of_lt (hNeg y h.1)⟩⟩
      constructor
      · rintro (h1 | ⟨⟨y, hyF, hyA, _⟩, _⟩ | ⟨⟨y, hyF, _, hyA⟩, _⟩)
        · rwa [hSet] at h1
        · exact absurd hyA (ne_of_lt (hNeg y hyF))
        · exact absurd hyA (not_lt_of_gt (hNeg y hyF))
      · intro hI; left; rwa [hSet]
    rw [hRed ℓ_C₁ ℓ_A₁ ℓ_B₁ hNeg1, hRed ℓ_C₂ ℓ_A₂ ℓ_B₂ hNeg2]
    have hSetC : {y ∈ F | ℓ_C₁ y = 0} = {y ∈ F | ℓ_C₂ y = 0} := by
      ext y; exact and_congr_right fun hy => by rw [hC hy]
    rw [hSetC]

  have hMaxMinShift : ∀ p q th r : ℝ,
      max (min (p - th - 1 / 2) (q - th - 1 / 2)) (r - 1 / 2) + 1 / 2 =
        max (min p q - th) r := by
    intro p q th r
    cases' le_total p q with hpq hpq
    · rw [min_eq_left hpq, min_eq_left (by linarith)]
      cases' le_total (p - th) r with hpr hpr
      · rw [max_eq_right hpr, max_eq_right (by linarith)]; ring
      · rw [max_eq_left hpr, max_eq_left (by linarith)]; ring
    · rw [min_eq_right hpq, min_eq_right (by linarith)]
      cases' le_total (q - th) r with hqr hqr
      · rw [max_eq_right hqr, max_eq_right (by linarith)]; ring
      · rw [max_eq_left hqr, max_eq_left (by linarith)]; ring

  
  
  
  intro hTetSlice V_out O_sub σ_ori β_out β_in Φ_col
    c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn cells_βin cells_βout
    K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK
    hσ_ori hsgn _hOri_βout _hInj_βout _hMaps_βout _hOri_βin _hInj_βin _hMaps_βin
    _hCont_Φcol hMaps_Φcol _hInv_βout _hInv_βin _hc_Ioo
    hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hBase hBlend
  dsimp only
  intro hInt_Wcore hSheet_bdry

  let K₁ := sdCombMan K₀
  let V_S₁ := csus_VS1 K₀ V_S₀
  let L_sgn := csus_blockVerts K₀ V_S₀ sideOfSimp sgn ∅
  let starTets := csus_sls_starTets K₀ V_S₀ sideOfSimp sgn
  let target_sgn := sgn * σ_ori
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let Ψ_K := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
  let M_K := {y : R3 | y ∈ W_core ∧ 1 / 2 ≤ Ψ_K y}

  obtain ⟨_, _, hη₀_pos, _hη₀_le, _, hPart_βin, hCells_βin, hPart_βout, hCells_βout,
      _, _, _, _, _, _, _, _, _, _, _, hDet_K1, hInj_K1, hImg_K1,
      _, _, _, hFcore_K1, _, _, _, hPureSign_K1, hVS1_col, hOff_col, hTet_col,
      hCol_id, _, _⟩ := id hBase

  obtain ⟨_, _, _, hBounds_Ψ, _, hZero_Ψ, _, hAbs_bic, hCol_slit, _⟩ := id hBlend

  let r_a : ℝ := csus_rA r₁' δ_col
  let r_b : ℝ := csus_rB r₁' δ_col
  let r_c : ℝ := csus_rC r₂' δ_col
  let r_d : ℝ := csus_rD r₂' δ_col
  have hr_a_r_b : r_a < r_b := by dsimp [r_a, r_b, csus_rA, csus_rB]; linarith
  have hr_b_516 : r_b < 5 / 16 := by dsimp [r_b, csus_rB]; linarith
  have h716_r_c : 7 / 16 < r_c := by dsimp [r_c, csus_rC]; linarith
  have hr_c_r_d : r_c < r_d := by dsimp [r_c, r_d, csus_rC, csus_rD]; linarith

  have hTheta_bounds : ∀ y : R3,
      0 ≤ csus_theta Φ_col r₁' r₂' δ_col y ∧ csus_theta Φ_col r₁' r₂' δ_col y ≤ 1 := by
    intro y
    dsimp [csus_theta]
    exact ⟨le_min zero_le_one (le_min (le_max_left 0 _) (le_max_left 0 _)), min_le_left 1 _⟩

  have hTheta_one : ∀ y : R3,
      r_b ≤ plTorusDist (Φ_col y) → plTorusDist (Φ_col y) ≤ r_c →
      csus_theta Φ_col r₁' r₂' δ_col y = 1 := by
    intro y hlo hhi
    dsimp [csus_theta]
    change min 1 (min (max 0 ((plTorusDist (Φ_col y) - r_a) / (r_b - r_a)))
      (max 0 ((r_d - plTorusDist (Φ_col y)) / (r_d - r_c)))) = 1
    have h1 : 1 ≤ (plTorusDist (Φ_col y) - r_a) / (r_b - r_a) :=
      (one_le_div (by linarith)).mpr (by linarith)
    have h2 : 1 ≤ (r_d - plTorusDist (Φ_col y)) / (r_d - r_c) :=
      (one_le_div (by linarith)).mpr (by linarith)
    exact min_eq_left (le_min (le_trans h1 (le_max_right _ _)) (le_trans h2 (le_max_right _ _)))

  have hLsgn_props : ∀ u : Fin K₁.n, u ∈ L_sgn →
      (sdSimplexDef K₀ u ∩ V_S₀).Nonempty ∧
      u ∉ V_S₁ ∧
      sideOfSimp (sdSimplexDef K₀ u) = sgn := by
    intro u hu
    have hu' : u ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn ∅ := hu
    unfold csus_blockVerts at hu'
    have hmem := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hu'
    rcases hmem.2.2.1 with ⟨v, hv⟩
    have hv' := (@Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp hv
    refine ⟨⟨v, Finset.mem_inter.mpr hv'⟩, ?_, hmem.2.2.2.2⟩
    intro hu_VS1
    have hMemFilterAny :
        ∀ {inst : DecidablePred (fun a : Fin (sdCombMan K₀).n => sdSimplexDef K₀ a ⊆ V_S₀)},
        u ∈ @Finset.filter (Fin (sdCombMan K₀).n) (fun a => sdSimplexDef K₀ a ⊆ V_S₀) inst Finset.univ →
        sdSimplexDef K₀ u ⊆ V_S₀ :=
      fun {inst} ha => ((@Finset.mem_filter _ _ inst _ _).mp ha).2
    have hu_VS1' : u ∈ csus_VS1 K₀ V_S₀ := hu_VS1
    unfold csus_VS1 at hu_VS1'
    exact hmem.2.2.2.1 (hMemFilterAny hu_VS1')

  classical

  have hTargetSgn : target_sgn = 1 ∨ target_sgn = -1 := by
    dsimp [target_sgn]
    rcases hsgn with rfl | rfl <;> rcases hσ_ori with rfl | rfl <;> norm_num

  have hTetDict : ∀ t₁ ∈ K₁.tets,
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
      let idx : Fin 4 → Fin K₁.n := ![t₁.1, t₁.2.1, t₁.2.2.1, t₁.2.2.2]
      let inV0 : Fin 4 → Bool := fun i => @decide (idx i ∈ V_S₁) (Classical.propDecidable _)
      let Δ_T := polyCellSet (tetCell T)
      0 < tetDet T ∧
      Δ_T = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      Δ_T = K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) ∧
      interior Δ_T =
        K₁.geomMap '' {w ∈ simplexCarrier K₁.n (tetFinset t₁) | ∀ u ∈ tetFinset t₁, 0 < w u} ∧
      Δ_T ⊆ W_core ∧
      (∀ i : Fin 4, vtx i ∈ Δ_T) ∧
      (∃ f2_aff : R3 →ᵃ[ℝ] ℝ,
        (∀ y ∈ Δ_T, f2_aff y = csus_f2 K₀ V_S₀ y) ∧
        (∀ i : Fin 4, f2_aff (vtx i) = if inV0 i then (0 : ℝ) else (1 : ℝ))) ∧
      ((∃ y ∈ Δ_T, Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * (1 / 2)) → t₁ ∈ starTets) ∧
      (t₁ ∈ starTets →
        (∃ i : Fin 4, inV0 i = true) ∧
        (∃ j : Fin 4, inV0 j = false) ∧
        (∀ j : Fin 4, inV0 j = false → idx j ∈ L_sgn) ∧
        (∀ y ∈ Δ_T, 0 < csus_f2 K₀ V_S₀ y → Φ_bic y = sgn * Ψ_K y)) := by
    intro t₁ ht₁ T vtx idx inV0 Δ_T
    have hDet : 0 < tetDet T := hDet_K1 t₁ ht₁
    obtain ⟨⟨lam, hLamEq⟩, hRecon, hUniq, hBaryVtx, hInjVtx, hCellIff, hHull, hIntEq, _⟩ :=
      hCramerTet T hDet
    let bary : Fin 4 → R3 → ℝ := ![tetBary0 T, tetBary1 T, tetBary2 T, tetBary3 T]
    have hVtxIdx : ∀ i : Fin 4, vtx i = K₁.pos (idx i) := fun i => by fin_cases i <;> rfl
    have hInjIdx : Function.Injective idx := fun i j hij =>
      hInjVtx (show vtx i = vtx j by rw [hVtxIdx i, hVtxIdx j, hij])
    have hTetFinEq : tetFinset t₁ = Finset.univ.image idx := by
      ext u
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [idx]
    have hSumIdx : ∀ g : Fin K₁.n → ℝ,
        (∀ u, u ∉ tetFinset t₁ → g u = 0) → ∑ u : Fin K₁.n, g u = ∑ i : Fin 4, g (idx i) := by
      intro g hg
      rw [← Finset.sum_subset (Finset.subset_univ (tetFinset t₁)) (fun u _ hu => hg u hu),
        hTetFinEq, Finset.sum_image (fun i _ j _ hij => hInjIdx hij)]
    have hSumVecIdx : ∀ g : Fin K₁.n → R3,
        (∀ u, u ∉ tetFinset t₁ → g u = 0) → ∑ u : Fin K₁.n, g u = ∑ i : Fin 4, g (idx i) := by
      intro g hg
      rw [← Finset.sum_subset (Finset.subset_univ (tetFinset t₁)) (fun u _ hu => hg u hu),
        hTetFinEq, Finset.sum_image (fun i _ j _ hij => hInjIdx hij)]
    let w_T : R3 → Fin K₁.n → ℝ :=
      fun x u => ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => idx i = u), bary i x
    have hw_idx : ∀ (x : R3) (i : Fin 4), w_T x (idx i) = bary i x := by
      intro x i
      have hFilt : Finset.univ.filter (fun k : Fin 4 => idx k = idx i) = {i} := by
        ext k; simp [hInjIdx.eq_iff]
      dsimp [w_T]
      rw [hFilt, Finset.sum_singleton]
    have hw_out : ∀ (x : R3) (u : Fin K₁.n), u ∉ tetFinset t₁ → w_T x u = 0 := by
      intro x u hu
      dsimp [w_T]
      refine Finset.sum_eq_zero fun i hi => ?_
      exfalso
      apply hu
      rw [hTetFinEq]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
    have hw_sum : ∀ x : R3, ∑ u : Fin K₁.n, w_T x u = 1 := by
      intro x
      rw [hSumIdx (w_T x) (hw_out x)]
      simp only [hw_idx]
      exact (hRecon x).1
    have hw_geom : ∀ x : R3, K₁.geomMap (w_T x) = x := by
      intro x
      unfold CombMan3.geomMap
      rw [hSumVecIdx _ (fun u hu => by rw [hw_out x u hu, zero_smul])]
      simp only [hw_idx, ← hVtxIdx]
      exact (hRecon x).2
    have hw_nonneg : ∀ x ∈ Δ_T, ∀ u : Fin K₁.n, 0 ≤ w_T x u := by
      intro x hx u
      by_cases hu : u ∈ tetFinset t₁
      · rw [hTetFinEq] at hu
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        rw [hw_idx]
        exact (hCellIff x).mp hx i
      · rw [hw_out x u hu]
    have hCarrEq : Δ_T = K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) := by
      refine Set.Subset.antisymm ?_ ?_
      · intro x hx
        exact ⟨w_T x, ⟨hw_nonneg x hx, hw_sum x, hw_out x⟩, hw_geom x⟩
      · rintro _ ⟨w, ⟨hw0, hw1, hw_supp⟩, rfl⟩
        rw [hCellIff]
        have hc1 : ∑ i : Fin 4, w (idx i) = 1 := by
          rw [← hSumIdx w hw_supp]; exact hw1
        have hcx : ∑ i : Fin 4, (w (idx i)) • vtx i = K₁.geomMap w := by
          unfold CombMan3.geomMap
          rw [hSumVecIdx _ (fun u hu => by rw [hw_supp u hu, zero_smul])]
          refine Finset.sum_congr rfl fun i _ => by rw [hVtxIdx]
        intro i
        rw [hUniq _ _ hc1 hcx i]
        exact hw0 (idx i)
    have hIntCarrEq : interior Δ_T =
        K₁.geomMap '' {w ∈ simplexCarrier K₁.n (tetFinset t₁) | ∀ u ∈ tetFinset t₁, 0 < w u} := by
      refine Set.Subset.antisymm ?_ ?_
      · intro x hx
        have hxΔ : x ∈ Δ_T := interior_subset hx
        rw [hIntEq] at hx
        refine ⟨w_T x, ⟨⟨hw_nonneg x hxΔ, hw_sum x, hw_out x⟩, ?_⟩, hw_geom x⟩
        intro u hu
        rw [hTetFinEq] at hu
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        rw [hw_idx]
        exact hx i
      · rintro _ ⟨w, ⟨⟨hw0, hw1, hw_supp⟩, hw_pos⟩, rfl⟩
        rw [hIntEq]
        have hc1 : ∑ i : Fin 4, w (idx i) = 1 := by
          rw [← hSumIdx w hw_supp]; exact hw1
        have hcx : ∑ i : Fin 4, (w (idx i)) • vtx i = K₁.geomMap w := by
          unfold CombMan3.geomMap
          rw [hSumVecIdx _ (fun u hu => by rw [hw_supp u hu, zero_smul])]
          refine Finset.sum_congr rfl fun i _ => by rw [hVtxIdx]
        intro i
        rw [hUniq _ _ hc1 hcx i]
        apply hw_pos
        rw [hTetFinEq]
        exact Finset.mem_image_of_mem idx (Finset.mem_univ i)
    have hSubCore : Δ_T ⊆ W_core := by
      intro y hy
      change y ∈ compCoreShell V_out O_sub Φ_col r₁ r₂
      rw [← hImg_K1]
      exact ⟨w_T y, ⟨t₁, ht₁, hw_nonneg y hy, hw_sum y, hw_out y⟩, hw_geom y⟩
    have hVtxMem : ∀ i : Fin 4, vtx i ∈ Δ_T := by
      intro i
      change vtx i ∈ polyCellSet (tetCell T)
      rw [hHull]
      apply subset_convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3)
      fin_cases i <;> simp [vtx]
    have hBaryCoordEq : ∀ y ∈ Δ_T, csus_baryCoords K₀ y = w_T y := by
      intro y hy
      have hEx : ∃ w ∈ K₁.carrier, K₁.geomMap w = y :=
        ⟨w_T y, ⟨t₁, ht₁, hw_nonneg y hy, hw_sum y, hw_out y⟩, hw_geom y⟩
      have hDef : csus_baryCoords K₀ y = Classical.choose hEx := dif_pos hEx
      rw [hDef]
      exact hInj_K1 (Classical.choose_spec hEx).1
        ⟨t₁, ht₁, hw_nonneg y hy, hw_sum y, hw_out y⟩
        ((Classical.choose_spec hEx).2.trans (hw_geom y).symm)
    let f2_aff : R3 →ᵃ[ℝ] ℝ :=
      (if inV0 0 then (0 : ℝ) else 1) • lam 0 +
      (if inV0 1 then (0 : ℝ) else 1) • lam 1 +
      (if inV0 2 then (0 : ℝ) else 1) • lam 2 +
      (if inV0 3 then (0 : ℝ) else 1) • lam 3
    have hF2AffEq : ∀ y ∈ Δ_T, f2_aff y = csus_f2 K₀ V_S₀ y := by
      intro y hy
      let g : Fin K₁.n → ℝ := fun u => if u ∈ V_S₁ then 0 else w_T y u
      have hF2_g : csus_f2 K₀ V_S₀ y = ∑ u : Fin K₁.n, g u := by
        unfold csus_f2
        rw [hBaryCoordEq y hy]
        have hCongr : ∑ u ∈ @SDiff.sdiff (Finset (Fin K₁.n)) _ Finset.univ V_S₁, w_T y u =
            ∑ u ∈ @SDiff.sdiff (Finset (Fin K₁.n)) _ Finset.univ V_S₁, g u := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hnot : u ∉ V_S₁ := (Finset.mem_sdiff.mp hu).2
          dsimp [g]
          rw [if_neg hnot]
        rw [hCongr]
        refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
        have hin : u ∈ V_S₁ := by
          by_contra hnot
          exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩)
        dsimp [g]
        rw [if_pos hin]
      have hg_supp : ∀ u, u ∉ tetFinset t₁ → g u = 0 := by
        intro u hu
        dsimp [g]
        rw [hw_out y u hu, ite_self]
      rw [hF2_g, hSumIdx g hg_supp, Fin.sum_univ_four]
      have hTerm : ∀ i : Fin 4,
          (if inV0 i then (0 : ℝ) else 1) * lam i y = g (idx i) := by
        intro i
        dsimp [g, inV0]
        rw [hLamEq i y, hw_idx y i]
        by_cases hmem : idx i ∈ V_S₁ <;> simp [hmem, bary]
      dsimp [f2_aff]
      change (if inV0 0 then (0 : ℝ) else 1) * lam 0 y +
          (if inV0 1 then (0 : ℝ) else 1) * lam 1 y +
          (if inV0 2 then (0 : ℝ) else 1) * lam 2 y +
          (if inV0 3 then (0 : ℝ) else 1) * lam 3 y = _
      rw [hTerm 0, hTerm 1, hTerm 2, hTerm 3]
    have hF2Vtx : ∀ i : Fin 4, f2_aff (vtx i) = if inV0 i then (0 : ℝ) else (1 : ℝ) := by
      intro i
      dsimp [f2_aff]
      change (if inV0 0 then (0 : ℝ) else 1) * lam 0 (vtx i) +
          (if inV0 1 then (0 : ℝ) else 1) * lam 1 (vtx i) +
          (if inV0 2 then (0 : ℝ) else 1) * lam 2 (vtx i) +
          (if inV0 3 then (0 : ℝ) else 1) * lam 3 (vtx i) = _
      rw [hLamEq 0, hLamEq 1, hLamEq 2, hLamEq 3,
        hBaryVtx 0 i, hBaryVtx 1 i, hBaryVtx 2 i, hBaryVtx 3 i]
      fin_cases i <;> simp
    have hStarComp : (∃ y ∈ Δ_T, Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * (1 / 2)) → t₁ ∈ starTets := by
      rintro ⟨y, hyΔ, hΨ_le, hΦ_eq⟩
      have hyCore : y ∈ W_core := hSubCore hyΔ
      have hAbs : |Φ_bic y| = Ψ_K y := hAbs_bic y hyCore hΨ_le
      have hΨ_half : Ψ_K y = 1 / 2 := by
        rw [← hAbs, hΦ_eq]
        rcases hsgn with rfl | rfl <;> norm_num
      have hf2_le : csus_f2 K₀ V_S₀ y ≤ 1 / 2 := by
        linarith [(hBounds_Ψ y hyCore).2.1]
      let g₀ : Fin K₁.n → ℝ := fun u => if u ∈ V_S₁ then w_T y u else 0
      let g₁ : Fin K₁.n → ℝ := fun u => if u ∈ V_S₁ then 0 else w_T y u
      have hSumSplit : (∑ u : Fin K₁.n, g₀ u) + csus_f2 K₀ V_S₀ y = 1 := by
        have hF2_g1 : csus_f2 K₀ V_S₀ y = ∑ u : Fin K₁.n, g₁ u := by
          unfold csus_f2
          rw [hBaryCoordEq y hyΔ]
          have hCongr : ∑ u ∈ @SDiff.sdiff (Finset (Fin K₁.n)) _ Finset.univ V_S₁, w_T y u =
              ∑ u ∈ @SDiff.sdiff (Finset (Fin K₁.n)) _ Finset.univ V_S₁, g₁ u := by
            refine Finset.sum_congr rfl fun u hu => ?_
            dsimp [g₁]; rw [if_neg (Finset.mem_sdiff.mp hu).2]
          rw [hCongr]
          refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
          have hin : u ∈ V_S₁ := by
            by_contra hnot; exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩)
          dsimp [g₁]; rw [if_pos hin]
        rw [hF2_g1, ← Finset.sum_add_distrib]
        have hAdd : ∀ u : Fin K₁.n, g₀ u + g₁ u = w_T y u := by
          intro u; dsimp [g₀, g₁]; split_ifs <;> ring
        simp only [hAdd]
        exact hw_sum y
      have hPos_g₀ : 0 < ∑ u : Fin K₁.n, g₀ u := by linarith
      obtain ⟨u₀, _, hu₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hPos_g₀)
      have hu₀_VS1 : u₀ ∈ V_S₁ := by
        by_contra hnot
        dsimp [g₀] at hu₀_ne
        rw [if_neg hnot] at hu₀_ne
        exact hu₀_ne rfl
      have hu₀_tet : u₀ ∈ tetFinset t₁ := by
        by_contra hnot
        dsimp [g₀] at hu₀_ne
        rw [if_pos hu₀_VS1, hw_out y u₀ hnot] at hu₀_ne
        exact hu₀_ne rfl
      have hNE_VS1 : (tetFinset t₁ ∩ V_S₁).Nonempty :=
        ⟨u₀, Finset.mem_inter.mpr ⟨hu₀_tet, hu₀_VS1⟩⟩
      let sdiff_bic : Finset (Fin K₁.n) :=
        @SDiff.sdiff _ (@Finset.instSDiff _ (fun a b => Classical.propDecidable (a = b))) Finset.univ V_S₁
      have hExBic : ∃ u ∈ sdiff_bic, 0 < csus_baryCoords K₀ y u := by
        by_contra hno
        have hZeroBic : Φ_bic y = 0 := by
          dsimp [Φ_bic, csus_bicFn]
          exact dif_neg hno
        rw [hΦ_eq] at hZeroBic
        rcases hsgn with rfl | rfl <;> norm_num at hZeroBic
      let u₁ : Fin K₁.n := Classical.choose hExBic
      have hu₁_spec := Classical.choose_spec hExBic
      have hu₁_not_VS1 : u₁ ∉ V_S₁ :=
        (@Finset.mem_sdiff _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp hu₁_spec.1 |>.2
      have hu₁_wpos : 0 < w_T y u₁ := by
        have hEq_u₁ := congr_fun (hBaryCoordEq y hyΔ) u₁
        have hu₁_cpos : 0 < csus_baryCoords K₀ y u₁ := hu₁_spec.2
        linarith
      have hu₁_tet : u₁ ∈ tetFinset t₁ := by
        by_contra hnot
        rw [hw_out y u₁ hnot] at hu₁_wpos
        exact lt_irrefl 0 hu₁_wpos
      have hNotSub : ¬ (tetFinset t₁ ⊆ V_S₁) := fun hsub => hu₁_not_VS1 (hsub hu₁_tet)
      have hBicVal : Φ_bic y = sideOfSimp (sdSimplexDef K₀ u₁) * Ψ_K y := by
        dsimp [Φ_bic, csus_bicFn]
        exact dif_pos hExBic
      rw [hΦ_eq, hΨ_half] at hBicVal
      have hSide_u₁ : sideOfSimp (sdSimplexDef K₀ u₁) = sgn := by linarith
      obtain ⟨sgn', _, hAll_sgn'⟩ := hPureSign_K1 t₁ ht₁ hNE_VS1 hNotSub
      have hu₁_blk : u₁ ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn' ∅ :=
        hAll_sgn' u₁ (Finset.mem_sdiff.mpr ⟨hu₁_tet, hu₁_not_VS1⟩)
      have hSide_eq : sideOfSimp (sdSimplexDef K₀ u₁) = sgn' :=
        ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hu₁_blk).2.2.2.2
      have hsgn_eq : sgn' = sgn := hSide_eq.symm.trans hSide_u₁
      rw [hsgn_eq] at hu₁_blk
      have hNE_VS1_cl : (@Inter.inter _ (@Finset.instInter _ (fun a b => Classical.propDecidable (a = b))) (tetFinset t₁) V_S₁).Nonempty :=
        ⟨u₀, (@Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mpr ⟨hu₀_tet, hu₀_VS1⟩⟩
      have hNE_Lsgn_cl : (@Inter.inter _ (@Finset.instInter _ (fun a b => Classical.propDecidable (a = b))) (tetFinset t₁) L_sgn).Nonempty :=
        ⟨u₁, (@Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mpr ⟨hu₁_tet, hu₁_blk⟩⟩
      exact List.mem_filter.mpr ⟨ht₁, @decide_eq_true _ (Classical.propDecidable _) ⟨hNE_VS1_cl, hNE_Lsgn_cl⟩⟩
    have hStarProps : t₁ ∈ starTets →
        (∃ i : Fin 4, inV0 i = true) ∧
        (∃ j : Fin 4, inV0 j = false) ∧
        (∀ j : Fin 4, inV0 j = false → idx j ∈ L_sgn) ∧
        (∀ y ∈ Δ_T, 0 < csus_f2 K₀ V_S₀ y → Φ_bic y = sgn * Ψ_K y) := by
      intro hStar
      have hFilt := List.mem_filter.mp hStar
      obtain ⟨⟨u₀, hu₀_int⟩, ⟨u₁, hu₁_int⟩⟩ :=
        @of_decide_eq_true _ (Classical.propDecidable _) hFilt.2
      obtain ⟨hu₀_tet, hu₀_VS1⟩ :=
        (@Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp hu₀_int
      obtain ⟨hu₁_tet, hu₁_Lsgn⟩ :=
        (@Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp hu₁_int
      have hu₁_not_VS1 : u₁ ∉ V_S₁ := (hLsgn_props u₁ hu₁_Lsgn).2.1
      have hEx_i : ∃ i : Fin 4, inV0 i = true := by
        rw [hTetFinEq] at hu₀_tet
        rcases Finset.mem_image.mp hu₀_tet with ⟨i, _, rfl⟩
        exact ⟨i, @decide_eq_true _ (Classical.propDecidable _) hu₀_VS1⟩
      have hEx_j : ∃ j : Fin 4, inV0 j = false := by
        rw [hTetFinEq] at hu₁_tet
        rcases Finset.mem_image.mp hu₁_tet with ⟨j, _, rfl⟩
        exact ⟨j, @decide_eq_false _ (Classical.propDecidable _) hu₁_not_VS1⟩
      have hNotSub : ¬ (tetFinset t₁ ⊆ V_S₁) := fun hsub => hu₁_not_VS1 (hsub hu₁_tet)
      obtain ⟨sgn', _, hAll_sgn'⟩ :=
        hPureSign_K1 t₁ ht₁ ⟨u₀, Finset.mem_inter.mpr ⟨hu₀_tet, hu₀_VS1⟩⟩ hNotSub
      have hu₁_blk' : u₁ ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn' ∅ :=
        hAll_sgn' u₁ (Finset.mem_sdiff.mpr ⟨hu₁_tet, hu₁_not_VS1⟩)
      have hsgn'_eq : sgn' = sgn := by
        have h1 := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hu₁_blk').2.2.2.2
        have h2 := (hLsgn_props u₁ hu₁_Lsgn).2.2
        exact h1.symm.trans h2
      have hAll_Lsgn : ∀ u ∈ tetFinset t₁, u ∉ V_S₁ → u ∈ L_sgn := by
        intro u hu_tet hu_not
        have h := hAll_sgn' u (Finset.mem_sdiff.mpr ⟨hu_tet, hu_not⟩)
        rwa [hsgn'_eq] at h
      have hIdx_Lsgn : ∀ j : Fin 4, inV0 j = false → idx j ∈ L_sgn := by
        intro j hj
        have hnot : idx j ∉ V_S₁ := @of_decide_eq_false _ (Classical.propDecidable _) hj
        have htet : idx j ∈ tetFinset t₁ := by
          rw [hTetFinEq]; exact Finset.mem_image_of_mem idx (Finset.mem_univ j)
        exact hAll_Lsgn (idx j) htet hnot
      have hBicPos : ∀ y ∈ Δ_T, 0 < csus_f2 K₀ V_S₀ y → Φ_bic y = sgn * Ψ_K y := by
        intro y hyΔ hf2_pos
        let sdiff_bic : Finset (Fin K₁.n) :=
          @SDiff.sdiff _ (@Finset.instSDiff _ (fun a b => Classical.propDecidable (a = b))) Finset.univ V_S₁
        have hEx : ∃ u ∈ sdiff_bic, 0 < csus_baryCoords K₀ y u := by
          by_contra hno
          push_neg at hno
          have hZero : csus_f2 K₀ V_S₀ y = 0 := by
            unfold csus_f2
            refine Finset.sum_eq_zero fun u hu => ?_
            have hu_not : u ∉ V_S₁ := (Finset.mem_sdiff.mp hu).2
            have hu_bic : u ∈ sdiff_bic :=
              (@Finset.mem_sdiff _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mpr
                ⟨Finset.mem_univ u, hu_not⟩
            have hle : csus_baryCoords K₀ y u ≤ 0 := hno u hu_bic
            have hge : 0 ≤ csus_baryCoords K₀ y u := by
              rw [hBaryCoordEq y hyΔ]; exact hw_nonneg y hyΔ u
            linarith
          linarith
        let u_c : Fin K₁.n := Classical.choose hEx
        have hu_c := Classical.choose_spec hEx
        have huc_not : u_c ∉ V_S₁ :=
          (@Finset.mem_sdiff _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp hu_c.1 |>.2
        have huc_wpos : 0 < w_T y u_c := by
          have hEq_uc := congr_fun (hBaryCoordEq y hyΔ) u_c
          have huc_cpos : 0 < csus_baryCoords K₀ y u_c := hu_c.2
          linarith
        have huc_tet : u_c ∈ tetFinset t₁ := by
          by_contra hnot
          rw [hw_out y u_c hnot] at huc_wpos
          exact lt_irrefl 0 huc_wpos
        have huc_Lsgn : u_c ∈ L_sgn := hAll_Lsgn u_c huc_tet huc_not
        have hSide_uc : sideOfSimp (sdSimplexDef K₀ u_c) = sgn :=
          (hLsgn_props u_c huc_Lsgn).2.2
        have hDefBic : Φ_bic y = sideOfSimp (sdSimplexDef K₀ u_c) * Ψ_K y := by
          dsimp [Φ_bic, csus_bicFn]
          exact dif_pos hEx
        rw [hDefBic, hSide_uc]
      exact ⟨hEx_i, hEx_j, hIdx_Lsgn, hBicPos⟩
    exact ⟨hDet, hHull, hCarrEq, hIntCarrEq, hSubCore, hVtxMem,
      ⟨f2_aff, hF2AffEq, hF2Vtx⟩, hStarComp, hStarProps⟩

  
  
  
  let T_of : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Tet3 :=
    fun t₁ => (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
  let Δ_of : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Set R3 :=
    fun t₁ => polyCellSet (tetCell (T_of t₁))
  let isEast : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Prop :=
    fun t₁ => (∀ y ∈ Δ_of t₁, 0 ≤ (Φ_col y) 0) ∧
      ((∀ y ∈ Δ_of t₁, plTorusDist (Φ_col y) ≤ r_b) ∨
       (∀ y ∈ Δ_of t₁, r_c ≤ plTorusDist (Φ_col y)))
  let π1_aff : R3 →ᵃ[ℝ] ℝ :=
    ({ toFun := fun x : R3 => x 1
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : R3 →ₗ[ℝ] ℝ).toAffineMap

  have hStarPkg : ∀ t₁ ∈ starTets,
      let T : Tet3 := T_of t₁
      let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
      let idx : Fin 4 → Fin K₁.n := ![t₁.1, t₁.2.1, t₁.2.2.1, t₁.2.2.2]
      let inV0 : Fin 4 → Bool := fun i => @decide (idx i ∈ V_S₁) (Classical.propDecidable _)
      let Δ_T := Δ_of t₁
      let V0_fin := (Finset.univ : Finset (Fin 4)).filter (fun i => inV0 i = true)
      let V1_fin := (Finset.univ : Finset (Fin 4)).filter (fun j => inV0 j = false)
      let ξ_T : R3 := ((V1_fin.card : ℝ)⁻¹ • ∑ j ∈ V1_fin, vtx j) -
        ((V0_fin.card : ℝ)⁻¹ • ∑ i ∈ V0_fin, vtx i)
      ∃ pkg : (R3 →ᵃ[ℝ] ℝ) × (R3 →ᵃ[ℝ] ℝ) × (R3 →ᵃ[ℝ] ℝ) × List AnnTri3,
        let ℓ_C := pkg.1
        let ℓ_A := pkg.2.1
        let ℓ_B := pkg.2.2.1
        let tris_T := pkg.2.2.2
        let L_max : R3 → ℝ := fun y => max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y)
        (∀ y ∈ Δ_T, ℓ_C y = csus_f2 K₀ V_S₀ y - 1 / 2) ∧
        (if isEast t₁ then
           ∀ y ∈ Δ_T,
             ℓ_A y = 1 / 4 + (1 / 2) * csus_f2 K₀ V_S₀ y - csus_theta Φ_col r₁' r₂' δ_col y ∧
             ℓ_B y = (sgn / (2 * η₀)) * ((Φ_col y) 1 - c) - csus_theta Φ_col r₁' r₂' δ_col y - 1 / 2
         else
           (∀ y ∈ Δ_T, r_b ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r_c) ∧
           (∀ y ∈ Δ_T, ℓ_A y = csus_f2 K₀ V_S₀ y - 3 / 2 ∧ ℓ_B y = csus_f2 K₀ V_S₀ y - 1 / 2)) ∧
        (0 < tetDet T ∧
         (∃ i : Fin 4, inV0 i = true) ∧
         (∃ j : Fin 4, inV0 j = false) ∧
         (∀ j : Fin 4, inV0 j = false → idx j ∈ L_sgn) ∧
         (∀ i : Fin 4, ℓ_C (vtx i) = if inV0 i then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) ∧
         (∀ i : Fin 4, inV0 i = true → ℓ_B (vtx i) < 0) ∧
         (∀ i j : Fin 4, inV0 i = true → inV0 j = false →
           3 / 10 ≤ ℓ_C (vtx j) - ℓ_C (vtx i) ∧
           3 / 10 ≤ ℓ_A (vtx j) - ℓ_A (vtx i) ∧
           3 / 10 ≤ ℓ_B (vtx j) - ℓ_B (vtx i)) ∧
         (∀ k : Fin 4, (3 / 2 : ℝ) * ℓ_C (vtx k) ≤ ℓ_B (vtx k) - ℓ_A (vtx k)) ∧
         (∀ y ∈ Δ_T, (L_max y = 0 ↔ Ψ_K y = 1 / 2) ∧ (Ψ_K y < 1 → Ψ_K y = L_max y + 1 / 2)) ∧
         tris_T ≠ [] ∧
         tris_T.Nodup ∧
         (annDirEdges tris_T).Nodup ∧
         (∀ τ ∈ tris_T, ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3)) ∧
         (∀ τ₁ ∈ tris_T, ∀ τ₂ ∈ tris_T,
           annTriSet τ₁ ∩ annTriSet τ₂ =
             convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3))) ∧
         annSurfCarrier tris_T = {y : R3 | y ∈ Δ_T ∧ L_max y = 0} ∧
         (∀ τ ∈ tris_T,
           τ.1 ∈ interior Δ_T ∧ τ.2.1 ∈ Δ_T ∧ τ.2.2 ∈ Δ_T ∧
           (annTriSet τ ∩ (Δ_T \ interior Δ_T) =
             segment ℝ τ.2.1 τ.2.2 ∩ (Δ_T \ interior Δ_T)) ∧
           0 < target_sgn * det3Vec (τ.2.1 - τ.1) ξ_T (τ.2.2 - τ.1)) ∧
         (∀ v ∈ annSurfVerts tris_T, v ∉ interior Δ_T →
           (∃ i j : Fin 4, inV0 i = true ∧ inV0 j = false ∧
             v ∈ openSegment ℝ (vtx i) (vtx j) ∧ L_max v = 0) ∨
           (∃ m : Fin 4,
             let F_m := convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)
             v ∈ F_m ∧
             (∀ i : Fin 4, i ≠ m → ∀ j : Fin 4, j ≠ m → i ≠ j → v ∉ segment ℝ (vtx i) (vtx j)) ∧
             L_max v = 0)) ∧
         (∀ e : R3 × R3, e ∈ annBdryEdges tris_T ↔
           ∃ m : Fin 4,
             (∃ i ∈ Finset.univ.erase m, inV0 i = true) ∧
             (∃ j ∈ Finset.univ.erase m, inV0 j = false) ∧
             (let F_m := convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)
              let V0_m := (Finset.univ.erase m).filter (fun i => inV0 i = true)
              let V1_m := (Finset.univ.erase m).filter (fun j => inV0 j = false)
              let ξ_Fm : R3 := ((V1_m.card : ℝ)⁻¹ • ∑ j ∈ V1_m, vtx j) -
                ((V0_m.card : ℝ)⁻¹ • ∑ i ∈ V0_m, vtx i)
              e.1 ≠ e.2 ∧
              segment ℝ e.1 e.2 ⊆ F_m ∧
              target_sgn * det3Vec (vtx m - e.1) ξ_Fm (e.2 - e.1) < 0 ∧
              csus_sls_IsFaceSliceSeg F_m ℓ_C ℓ_A ℓ_B (segment ℝ e.1 e.2))) ∧
         (letI := Classical.decEq R3
          let V_int := (annSurfVerts tris_T).filter (fun v =>
            @decide (v ∈ interior Δ_T) (Classical.propDecidable _))
          let E_int := ((annDirEdges tris_T).toFinset.image (fun e => ({e.1, e.2} : Finset R3))).filter
            (fun s => @decide (∃ e ∈ annDirEdges tris_T, s = {e.1, e.2} ∧
              (1 / 2 : ℝ) • (e.1 + e.2) ∈ interior Δ_T) (Classical.propDecidable _))
          (V_int.length : ℤ) - (E_int.card : ℤ) + (tris_T.length : ℤ) = 1)) := by
    intro t₁ ht₁_star T vtx idx inV0 Δ_T V0_fin V1_fin ξ_T
    have ht₁ : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_star).1
    have hVtxIdx : ∀ i : Fin 4, vtx i = K₁.pos (idx i) := fun i => by fin_cases i <;> rfl
    obtain ⟨hDet, _, _, _, hSubCore, hVtxMem, ⟨f2_aff, hF2Eq, hF2Vtx⟩, _, hStarP⟩ :=
      hTetDict t₁ ht₁
    obtain ⟨hEx0, hEx1, hIdxLsgn, _⟩ := hStarP ht₁_star
    have hEx0' : ∃ i : Fin 4, inV0 i = true := hEx0
    have hEx1' : ∃ j : Fin 4, inV0 j = false := hEx1
    have hIdxLsgn' : ∀ j : Fin 4, inV0 j = false → idx j ∈ L_sgn := hIdxLsgn
    have hF2Vtx' : ∀ i : Fin 4, f2_aff (vtx i) = if inV0 i then (0 : ℝ) else (1 : ℝ) := hF2Vtx
    let ℓ_C : R3 →ᵃ[ℝ] ℝ := f2_aff - AffineMap.const ℝ R3 (1 / 2 : ℝ)
    have hLC_eq : ∀ y ∈ Δ_T, ℓ_C y = csus_f2 K₀ V_S₀ y - 1 / 2 := by
      intro y hy
      change f2_aff y - 1 / 2 = _
      rw [hF2Eq y hy]
    have hLC_vtx : ∀ i : Fin 4, ℓ_C (vtx i) = if inV0 i then -(1 / 2 : ℝ) else (1 / 2 : ℝ) := by
      intro i
      change f2_aff (vtx i) - 1 / 2 = _
      rw [hF2Vtx' i]
      cases inV0 i <;> norm_num
    by_cases hE : isEast t₁
    · 
      obtain ⟨hEast0, hEastR⟩ := hE
      obtain ⟨⟨A_Φ, hEqA⟩, _, ⟨g_th, hEqTh, hLipTh⟩, _, hSide1, _, _, _⟩ := hTet_col t₁ ht₁
      let ℓ_A : R3 →ᵃ[ℝ] ℝ :=
        AffineMap.const ℝ R3 (1 / 4 : ℝ) + (1 / 2 : ℝ) • f2_aff - g_th
      let ℓ_B : R3 →ᵃ[ℝ] ℝ :=
        (sgn / (2 * η₀)) • (π1_aff.comp A_Φ - AffineMap.const ℝ R3 c) -
          g_th - AffineMap.const ℝ R3 (1 / 2 : ℝ)
      have hAB_eq : ∀ y ∈ Δ_T,
          ℓ_A y = 1 / 4 + (1 / 2) * csus_f2 K₀ V_S₀ y - csus_theta Φ_col r₁' r₂' δ_col y ∧
          ℓ_B y = (sgn / (2 * η₀)) * ((Φ_col y) 1 - c) -
            csus_theta Φ_col r₁' r₂' δ_col y - 1 / 2 := by
        intro y hy
        refine ⟨?_, ?_⟩
        · change (1 / 4 + (1 / 2) * f2_aff y) - g_th y = _
          rw [hF2Eq y hy, ← hEqTh hy]
        · change (sgn / (2 * η₀)) * ((A_Φ y) 1 - c) - g_th y - 1 / 2 = _
          rw [← hEqA hy, ← hEqTh hy]
      have hVtx0_c : ∀ i : Fin 4, inV0 i = true → (Φ_col (vtx i)) 1 = c := by
        intro i hi
        have hmem : idx i ∈ V_S₁ := @of_decide_eq_true _ (Classical.propDecidable _) hi
        have hrad : plTorusDist (Φ_col (K₁.pos (idx i))) ≤ r_b ∨
            r_c ≤ plTorusDist (Φ_col (K₁.pos (idx i))) := by
          rw [← hVtxIdx i]
          exact hEastR.imp (fun h => h _ (hVtxMem i)) (fun h => h _ (hVtxMem i))
        rw [hVtxIdx i]
        exact (hVS1_col (idx i) hmem hrad).2
      have hVtx1_sep : ∀ j : Fin 4, inV0 j = false →
          4 * η₀ ≤ sgn * ((Φ_col (vtx j)) 1 - c) ∧
          2 ≤ (sgn / (2 * η₀)) * ((Φ_col (vtx j)) 1 - c) := by
        intro j hj
        have hLs := hIdxLsgn' j hj
        obtain ⟨hNE_s0, hNot_VS1, hSide_j⟩ := hLsgn_props (idx j) hLs
        have hSdiff : idx j ∈ @SDiff.sdiff (Finset (Fin K₁.n)) _ Finset.univ V_S₁ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNot_VS1⟩
        have h0_j : 0 ≤ (Φ_col (K₁.pos (idx j))) 0 := by
          rw [← hVtxIdx j]; exact hEast0 (vtx j) (hVtxMem j)
        have hrad_j : plTorusDist (Φ_col (K₁.pos (idx j))) ≤ r_b ∨
            r_c ≤ plTorusDist (Φ_col (K₁.pos (idx j))) := by
          rw [← hVtxIdx j]
          exact hEastR.imp (fun h => h _ (hVtxMem j)) (fun h => h _ (hVtxMem j))
        obtain ⟨hAbs4, hPosS⟩ := hOff_col (idx j) hSdiff h0_j hrad_j
        have hPos_j : 0 < sgn * ((Φ_col (vtx j)) 1 - c) := by
          have := hPosS hNE_s0
          rwa [hSide_j, ← hVtxIdx j] at this
        rw [← hVtxIdx j] at hAbs4
        have h4 : 4 * η₀ ≤ sgn * ((Φ_col (vtx j)) 1 - c) := by
          rcases hsgn with rfl | rfl
          · have hd : 0 < (Φ_col (vtx j)) 1 - c := by linarith
            rw [abs_of_pos hd] at hAbs4; linarith
          · have hd : (Φ_col (vtx j)) 1 - c < 0 := by linarith
            rw [abs_of_neg hd] at hAbs4; linarith
        have h2 : 2 ≤ (sgn / (2 * η₀)) * ((Φ_col (vtx j)) 1 - c) := by
          have hpos2 : 0 < 2 * η₀ := by linarith
          rw [div_mul_eq_mul_div, le_div_iff₀ hpos2]
          linarith
        exact ⟨h4, h2⟩
      have hLB_neg : ∀ i : Fin 4, inV0 i = true → ℓ_B (vtx i) < 0 := by
        intro i hi
        rw [(hAB_eq (vtx i) (hVtxMem i)).2, hVtx0_c i hi]
        linarith [(hTheta_bounds (vtx i)).1]
      have hSlopes : ∀ i j : Fin 4, inV0 i = true → inV0 j = false →
          3 / 10 ≤ ℓ_C (vtx j) - ℓ_C (vtx i) ∧
          3 / 10 ≤ ℓ_A (vtx j) - ℓ_A (vtx i) ∧
          3 / 10 ≤ ℓ_B (vtx j) - ℓ_B (vtx i) := by
        intro i j hi hj
        have hThDiff : csus_theta Φ_col r₁' r₂' δ_col (vtx j) -
            csus_theta Φ_col r₁' r₂' δ_col (vtx i) ≤ 1 / 5 := by
          rw [hEqTh (hVtxMem j), hEqTh (hVtxMem i)]
          exact (abs_le.mp (hLipTh (vtx j) (hVtxMem j) (vtx i) (hVtxMem i))).2
        have hC_diff : 3 / 10 ≤ ℓ_C (vtx j) - ℓ_C (vtx i) := by
          rw [hLC_vtx j, hLC_vtx i, hi, hj]; norm_num
        have hA_diff : 3 / 10 ≤ ℓ_A (vtx j) - ℓ_A (vtx i) := by
          rw [(hAB_eq (vtx j) (hVtxMem j)).1, (hAB_eq (vtx i) (hVtxMem i)).1,
            ← hF2Eq (vtx j) (hVtxMem j), ← hF2Eq (vtx i) (hVtxMem i),
            hF2Vtx' j, hF2Vtx' i, hi, hj]
          simp only [Bool.false_eq_true, ↓reduceIte]
          linarith
        have hB_diff : 3 / 10 ≤ ℓ_B (vtx j) - ℓ_B (vtx i) := by
          rw [(hAB_eq (vtx j) (hVtxMem j)).2, (hAB_eq (vtx i) (hVtxMem i)).2, hVtx0_c i hi]
          linarith [(hVtx1_sep j hj).2]
        exact ⟨hC_diff, hA_diff, hB_diff⟩
      have hGap : ∀ k : Fin 4, (3 / 2 : ℝ) * ℓ_C (vtx k) ≤ ℓ_B (vtx k) - ℓ_A (vtx k) := by
        intro k
        rw [hLC_vtx k, (hAB_eq (vtx k) (hVtxMem k)).1, (hAB_eq (vtx k) (hVtxMem k)).2,
          ← hF2Eq (vtx k) (hVtxMem k), hF2Vtx' k]
        cases hk : inV0 k
        · simp only [Bool.false_eq_true, ↓reduceIte]
          linarith [(hVtx1_sep k hk).2]
        · simp only [↓reduceIte, hVtx0_c k hk]
          linarith
      have hAbsSign : ∀ y ∈ Δ_T, |(Φ_col y) 1 - c| = sgn * ((Φ_col y) 1 - c) := by
        obtain ⟨j₀, hj₀⟩ := hEx1'
        have h4_j₀ := (hVtx1_sep j₀ hj₀).1
        intro y hy
        rcases hsgn with rfl | rfl
        · have hgt : c < (Φ_col (vtx j₀)) 1 := by linarith
          rcases hSide1 with hle_all | hge_all
          · linarith [hle_all (vtx j₀) (hVtxMem j₀)]
          · rw [abs_of_nonneg (by linarith [hge_all y hy])]; ring
        · have hlt : (Φ_col (vtx j₀)) 1 < c := by linarith
          rcases hSide1 with hle_all | hge_all
          · rw [abs_of_nonpos (by linarith [hle_all y hy])]; ring
          · linarith [hge_all (vtx j₀) (hVtxMem j₀)]
      have hPsiMatch : ∀ y ∈ Δ_T,
          let L_max := max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y)
          (L_max = 0 ↔ Ψ_K y = 1 / 2) ∧ (Ψ_K y < 1 → Ψ_K y = L_max + 1 / 2) := by
        intro y hy
        have hZone : csus_inCollarZone Φ_col r₁' r₂' δ_col y :=
          ⟨hEast0 y hy, hEastR.imp (fun h => h y hy) (fun h => h y hy)⟩
        have hPsiEq : Ψ_K y = min 1 (max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y) + 1 / 2) := by
          dsimp [Ψ_K, csus_psiFn]
          rw [if_pos hZone, hLC_eq y hy, (hAB_eq y hy).1, (hAB_eq y hy).2]
          have h1 : (1 / 4 : ℝ) + (1 / 2) * csus_f2 K₀ V_S₀ y - csus_theta Φ_col r₁' r₂' δ_col y =
              ((3 / 4 : ℝ) + (1 / 2) * csus_f2 K₀ V_S₀ y) - csus_theta Φ_col r₁' r₂' δ_col y - 1 / 2 := by
            ring
          have h2 : (sgn / (2 * η₀)) * ((Φ_col y) 1 - c) = |(Φ_col y) 1 - c| / (2 * η₀) := by
            rw [div_mul_eq_mul_div, ← hAbsSign y hy]
          rw [h1, h2, hMaxMinShift]
        refine ⟨?_, ?_⟩
        · rw [hPsiEq]
          constructor
          · intro h0; rw [h0]; norm_num
          · intro hhalf
            cases' le_total 1 (max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y) + 1 / 2) with hle hle
            · rw [min_eq_left hle] at hhalf; norm_num at hhalf
            · rw [min_eq_right hle] at hhalf; linarith
        · rw [hPsiEq]
          intro hlt
          refine min_eq_right (le_of_lt ?_)
          by_contra hge
          rw [min_eq_left (not_lt.mp hge)] at hlt
          exact lt_irrefl 1 hlt
      obtain ⟨tris_T, hSlice⟩ :=
        hTetSlice T inV0 ℓ_C ℓ_A ℓ_B target_sgn hDet hTargetSgn hEx0' hEx1'
          hLC_vtx hLB_neg hSlopes hGap
      refine ⟨(ℓ_C, ℓ_A, ℓ_B, tris_T), hLC_eq, ?_,
        hDet, hEx0', hEx1', hIdxLsgn', hLC_vtx, hLB_neg, hSlopes, hGap, hPsiMatch, hSlice⟩
      rw [if_pos ⟨hEast0, hEastR⟩]
      exact hAB_eq
    · 
      have hPlat : ∀ y ∈ Δ_T, r_b ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r_c := by
        obtain ⟨_, _, _, hTri0, _, hCut, _, _⟩ := hTet_col t₁ ht₁
        have hNoExt : ¬ ((∀ y ∈ Δ_T, plTorusDist (Φ_col y) ≤ r_b) ∨
            (∀ y ∈ Δ_T, r_c ≤ plTorusDist (Φ_col y))) := by
          intro hExt
          obtain ⟨i₀, hi₀⟩ := hEx0'
          have hmem0 : idx i₀ ∈ V_S₁ := @of_decide_eq_true _ (Classical.propDecidable _) hi₀
          have hrad0 : plTorusDist (Φ_col (K₁.pos (idx i₀))) ≤ r_b ∨
              r_c ≤ plTorusDist (Φ_col (K₁.pos (idx i₀))) := by
            rw [← hVtxIdx i₀]
            exact hExt.imp (fun h => h _ (hVtxMem i₀)) (fun h => h _ (hVtxMem i₀))
          have h32 : 3 / 2 ≤ (Φ_col (vtx i₀)) 0 := by
            rw [hVtxIdx i₀]; exact (hVS1_col (idx i₀) hmem0 hrad0).1
          rcases hTri0 with hle0 | hle1 | hge1
          · linarith [hle0 (vtx i₀) (hVtxMem i₀)]
          · linarith [(hle1 (vtx i₀) (hVtxMem i₀)).2]
          · exact hE ⟨fun y hy => le_trans zero_le_one (hge1 y hy), hExt⟩
        have hrb_or := hCut r_b (by simp [r_b])
        have hrc_or := hCut r_c (by simp [r_c])
        have hrb_ge : ∀ y ∈ Δ_T, r_b ≤ plTorusDist (Φ_col y) :=
          hrb_or.resolve_left (fun h => hNoExt (Or.inl h))
        have hrc_le : ∀ y ∈ Δ_T, plTorusDist (Φ_col y) ≤ r_c :=
          hrc_or.resolve_right (fun h => hNoExt (Or.inr h))
        exact fun y hy => ⟨hrb_ge y hy, hrc_le y hy⟩
      let ℓ_A : R3 →ᵃ[ℝ] ℝ := f2_aff - AffineMap.const ℝ R3 (3 / 2 : ℝ)
      let ℓ_B : R3 →ᵃ[ℝ] ℝ := ℓ_C
      have hAB_eq : ∀ y ∈ Δ_T,
          ℓ_A y = csus_f2 K₀ V_S₀ y - 3 / 2 ∧ ℓ_B y = csus_f2 K₀ V_S₀ y - 1 / 2 := by
        intro y hy
        refine ⟨?_, hLC_eq y hy⟩
        change f2_aff y - 3 / 2 = _
        rw [hF2Eq y hy]
      have hLB_neg : ∀ i : Fin 4, inV0 i = true → ℓ_B (vtx i) < 0 := by
        intro i hi
        change ℓ_C (vtx i) < 0
        rw [hLC_vtx i, hi]
        norm_num
      have hSlopes : ∀ i j : Fin 4, inV0 i = true → inV0 j = false →
          3 / 10 ≤ ℓ_C (vtx j) - ℓ_C (vtx i) ∧
          3 / 10 ≤ ℓ_A (vtx j) - ℓ_A (vtx i) ∧
          3 / 10 ≤ ℓ_B (vtx j) - ℓ_B (vtx i) := by
        intro i j hi hj
        have hC_d : 3 / 10 ≤ ℓ_C (vtx j) - ℓ_C (vtx i) := by
          rw [hLC_vtx j, hLC_vtx i, hi, hj]; norm_num
        have hA_d : 3 / 10 ≤ ℓ_A (vtx j) - ℓ_A (vtx i) := by
          change 3 / 10 ≤ (f2_aff (vtx j) - 3 / 2) - (f2_aff (vtx i) - 3 / 2)
          rw [hF2Vtx' j, hF2Vtx' i, hi, hj]; norm_num
        exact ⟨hC_d, hA_d, hC_d⟩
      have hGap : ∀ k : Fin 4, (3 / 2 : ℝ) * ℓ_C (vtx k) ≤ ℓ_B (vtx k) - ℓ_A (vtx k) := by
        intro k
        have hDiff : ℓ_B (vtx k) - ℓ_A (vtx k) = 1 := by
          change (f2_aff (vtx k) - 1 / 2) - (f2_aff (vtx k) - 3 / 2) = 1
          ring
        rw [hDiff, hLC_vtx k]
        cases inV0 k <;> norm_num
      have hPsiMatch : ∀ y ∈ Δ_T,
          let L_max := max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y)
          (L_max = 0 ↔ Ψ_K y = 1 / 2) ∧ (Ψ_K y < 1 → Ψ_K y = L_max + 1 / 2) := by
        intro y hy
        have hLmax : max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y) = csus_f2 K₀ V_S₀ y - 1 / 2 := by
          change max (min (ℓ_A y) (ℓ_C y)) (ℓ_C y) = _
          rw [(hAB_eq y hy).1, hLC_eq y hy,
            min_eq_left (by linarith), max_eq_right (by linarith)]
        have hyCore : y ∈ W_core := hSubCore hy
        obtain ⟨hf2_0, hf2_le_psi, hpsi_1⟩ := hBounds_Ψ y hyCore
        have hf2_1 : csus_f2 K₀ V_S₀ y ≤ 1 := le_trans hf2_le_psi hpsi_1
        have hPsiEq : Ψ_K y = csus_f2 K₀ V_S₀ y := by
          dsimp [Ψ_K, csus_psiFn]
          by_cases hZone : csus_inCollarZone Φ_col r₁' r₂' δ_col y
          · rw [if_pos hZone, hTheta_one y (hPlat y hy).1 (hPlat y hy).2]
            have hf1_le : min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ y)
                (|(Φ_col y) 1 - c| / (2 * η₀)) - 1 ≤ csus_f2 K₀ V_S₀ y := by
              have := min_le_left ((3 / 4 : ℝ) + (1 / 2 : ℝ) * csus_f2 K₀ V_S₀ y)
                (|(Φ_col y) 1 - c| / (2 * η₀))
              linarith
            rw [max_eq_right hf1_le, min_eq_right hf2_1]
          · rw [if_neg hZone]
        rw [hLmax, hPsiEq]
        exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, fun _ => by ring⟩
      obtain ⟨tris_T, hSlice⟩ :=
        hTetSlice T inV0 ℓ_C ℓ_A ℓ_B target_sgn hDet hTargetSgn hEx0' hEx1'
          hLC_vtx hLB_neg hSlopes hGap
      refine ⟨(ℓ_C, ℓ_A, ℓ_B, tris_T), hLC_eq, ?_,
        hDet, hEx0', hEx1', hIdxLsgn', hLC_vtx, hLB_neg, hSlopes, hGap, hPsiMatch, hSlice⟩
      rw [if_neg hE]
      exact ⟨hPlat, hAB_eq⟩

  let pkgOf : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) →
      (R3 →ᵃ[ℝ] ℝ) × (R3 →ᵃ[ℝ] ℝ) × (R3 →ᵃ[ℝ] ℝ) × List AnnTri3 :=
    fun t₁ =>
      if ht : t₁ ∈ starTets then Classical.choose (hStarPkg t₁ ht)
      else (AffineMap.const ℝ R3 0, AffineMap.const ℝ R3 0, AffineMap.const ℝ R3 0, [])
  let ℓ_C_of := fun t₁ => (pkgOf t₁).1
  let ℓ_A_of := fun t₁ => (pkgOf t₁).2.1
  let ℓ_B_of := fun t₁ => (pkgOf t₁).2.2.1
  let trisOf := fun t₁ => (pkgOf t₁).2.2.2

  have hPkgSpec : ∀ t₁ (ht : t₁ ∈ starTets), pkgOf t₁ = Classical.choose (hStarPkg t₁ ht) :=
    fun t₁ ht => dif_pos ht

  refine ⟨ℓ_C_of, ℓ_A_of, ℓ_B_of, trisOf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  
  · intro t₁ ht₁
    obtain ⟨_, hHull, hCarr, hIntCarr, _, _, _, hStarComp, _⟩ := hTetDict t₁ ht₁
    exact ⟨hHull, hCarr, hIntCarr, hStarComp⟩
  
  · intro t₁ ht₁_star
    have hSpec := Classical.choose_spec (hStarPkg t₁ ht₁_star)
    have hEq := hPkgSpec t₁ ht₁_star
    dsimp only [ℓ_C_of, ℓ_A_of, ℓ_B_of, trisOf]
    rw [hEq]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19⟩ :=
      hSpec.2.2
    let inV0_t1 : Fin 4 → Bool :=
      fun i => @decide (![t₁.1, t₁.2.1, t₁.2.2.1, t₁.2.2.2] i ∈ V_S₁) (Classical.propDecidable _)
    let vtx_t1 : Fin 4 → R3 := ![(T_of t₁).1, (T_of t₁).2.1, (T_of t₁).2.2.1, (T_of t₁).2.2.2]
    have hEr : ∀ m : Fin 4,
        @Finset.erase (Fin 4) (fun a b => Classical.propDecidable (a = b)) Finset.univ m =
        Finset.univ.erase m := fun m => by ext k; simp
    have hFmEq : ∀ m : Fin 4,
        @Finset.image (Fin 4) R3 (fun a b => Classical.propDecidable (a = b))
          ![(sdCombMan K₀).pos t₁.1, (sdCombMan K₀).pos t₁.2.1,
            (sdCombMan K₀).pos t₁.2.2.1, (sdCombMan K₀).pos t₁.2.2.2]
          (@Finset.erase (Fin 4) (fun a b => Classical.propDecidable (a = b)) Finset.univ m) =
        (Finset.univ.erase m).image vtx_t1 := fun m => by
      ext p; simp [vtx_t1, T_of, K₁]
    refine ⟨c1, c2, c3, c4, ?_, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, ?_, ?_, ?_, ?_⟩
    · intro i
      have hi := c5 i
      dsimp only [T_of, K₁, V_S₁] at hi ⊢
      by_cases h : @decide (![t₁.1, t₁.2.1, t₁.2.2.1, t₁.2.2.2] i ∈ csus_VS1 K₀ V_S₀)
          (Classical.propDecidable _) = true
      · simp [h] at hi ⊢; exact hi
      · simp [h] at hi ⊢; exact hi
    · intro τ hτ
      obtain ⟨p1, p2, p3, p4, p5⟩ := c16 τ hτ
      refine ⟨p1, p2, p3, p4, ?_⟩
      have hV1 : @Finset.filter (Fin 4) (fun j => inV0_t1 j = false)
          (fun _ => Classical.propDecidable _) Finset.univ =
          (Finset.univ : Finset (Fin 4)).filter (fun j => inV0_t1 j = false) := by
        ext j; simp
      have hV0 : @Finset.filter (Fin 4) (fun i => inV0_t1 i = true)
          (fun _ => Classical.propDecidable _) Finset.univ =
          (Finset.univ : Finset (Fin 4)).filter (fun i => inV0_t1 i = true) := by
        ext i; simp
      dsimp only [T_of, K₁, V_S₁, target_sgn, inV0_t1] at p5 ⊢
      rw [hV1, hV0]
      exact p5
    · intro v hv hv_int
      refine (c17 v hv hv_int).imp id ?_
      rintro ⟨m, hm1, hm2, hm3⟩
      refine ⟨m, ?_, hm2, hm3⟩
      rw [hFmEq m]
      exact hm1
    · intro e
      rw [c18 e]
      refine exists_congr fun m => ?_
      have hV1m : @Finset.filter (Fin 4) (fun j => inV0_t1 j = false)
          (fun _ => Classical.propDecidable _)
          (@Finset.erase (Fin 4) (fun a b => Classical.propDecidable (a = b)) Finset.univ m) =
          (Finset.univ.erase m).filter (fun j => inV0_t1 j = false) := by
        ext j; simp
      have hV0m : @Finset.filter (Fin 4) (fun i => inV0_t1 i = true)
          (fun _ => Classical.propDecidable _)
          (@Finset.erase (Fin 4) (fun a b => Classical.propDecidable (a = b)) Finset.univ m) =
          (Finset.univ.erase m).filter (fun i => inV0_t1 i = true) := by
        ext i; simp
      dsimp only [V_S₁, inV0_t1]
      rw [hFmEq m, hV1m, hV0m, hEr m]
    · dsimp only [Δ_of, T_of, K₁] at c19 ⊢
      convert c19 using 3
      congr 1
      congr 1
      ext s
      simp only [Finset.mem_filter, Finset.mem_image, List.mem_toFinset,
        @decide_eq_true_eq _ (Classical.propDecidable _),
        Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton]
  
  · intro t₁ ht₁_star t₂ ht₂_star f _hcard hf1 hf2 F I
    have ht₁ : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_star).1
    have ht₂ : t₂ ∈ K₁.tets := (List.mem_filter.mp ht₂_star).1
    have hF_sub : ∀ t ∈ K₁.tets, f ⊆ tetFinset t → F ⊆ Δ_of t := by
      intro t ht hsub
      obtain ⟨_, hHull, _, _, _, _, _, _, _⟩ := hTetDict t ht
      dsimp only [F, Δ_of, T_of]
      rw [hHull]
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro p hp
      rcases (@Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp
          (Finset.mem_coe.mp hp) with ⟨u, hu_f, rfl⟩
      have hu_tet := hsub hu_f
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_tet
      apply subset_convexHull ℝ _
      rcases hu_tet with rfl | rfl | rfl | rfl <;> dsimp [K₁] <;> simp
    have hF1 : F ⊆ Δ_of t₁ := hF_sub t₁ ht₁ hf1
    have hF2 : F ⊆ Δ_of t₂ := hF_sub t₂ ht₂ hf2
    have hSpec1 := Classical.choose_spec (hStarPkg t₁ ht₁_star)
    have hSpec2 := Classical.choose_spec (hStarPkg t₂ ht₂_star)
    dsimp only [ℓ_C_of, ℓ_A_of, ℓ_B_of]
    rw [hPkgSpec t₁ ht₁_star, hPkgSpec t₂ ht₂_star]
    have hEqC : Set.EqOn (Classical.choose (hStarPkg t₁ ht₁_star)).1
        (Classical.choose (hStarPkg t₂ ht₂_star)).1 F := by
      intro y hy
      rw [hSpec1.1 y (hF1 hy), hSpec2.1 y (hF2 hy)]
    by_cases hE1 : isEast t₁ <;> by_cases hE2 : isEast t₂
    · have hAB1 := hSpec1.2.1; rw [if_pos hE1] at hAB1
      have hAB2 := hSpec2.2.1; rw [if_pos hE2] at hAB2
      refine hFaceSeamEq F _ _ _ _ _ _ I hEqC (fun y hy => ?_) (fun y hy => ?_)
      · rw [(hAB1 y (hF1 hy)).1, (hAB2 y (hF2 hy)).1]
      · rw [(hAB1 y (hF1 hy)).2, (hAB2 y (hF2 hy)).2]
    · have hAB1 := hSpec1.2.1; rw [if_pos hE1] at hAB1
      have hAB2 := hSpec2.2.1; rw [if_neg hE2] at hAB2
      refine hFaceSeamNegA F _ _ _ _ _ _ I hEqC (fun y hy => ?_) (fun y hy => ?_)
      · have hy1 := hF1 hy
        have hy2 := hF2 hy
        have hyCore : y ∈ W_core := (hTetDict t₁ ht₁).2.2.2.2.1 hy1
        have hf2_le1 : csus_f2 K₀ V_S₀ y ≤ 1 :=
          le_trans (hBounds_Ψ y hyCore).2.1 (hBounds_Ψ y hyCore).2.2
        rw [(hAB1 y hy1).1, hTheta_one y (hAB2.1 y hy2).1 (hAB2.1 y hy2).2]
        linarith
      · have hy2 := hF2 hy
        have hyCore : y ∈ W_core := (hTetDict t₂ ht₂).2.2.2.2.1 hy2
        have hf2_le1 : csus_f2 K₀ V_S₀ y ≤ 1 :=
          le_trans (hBounds_Ψ y hyCore).2.1 (hBounds_Ψ y hyCore).2.2
        rw [(hAB2.2 y hy2).1]
        linarith
    · have hAB1 := hSpec1.2.1; rw [if_neg hE1] at hAB1
      have hAB2 := hSpec2.2.1; rw [if_pos hE2] at hAB2
      refine hFaceSeamNegA F _ _ _ _ _ _ I hEqC (fun y hy => ?_) (fun y hy => ?_)
      · have hy1 := hF1 hy
        have hyCore : y ∈ W_core := (hTetDict t₁ ht₁).2.2.2.2.1 hy1
        have hf2_le1 : csus_f2 K₀ V_S₀ y ≤ 1 :=
          le_trans (hBounds_Ψ y hyCore).2.1 (hBounds_Ψ y hyCore).2.2
        rw [(hAB1.2 y hy1).1]
        linarith
      · have hy1 := hF1 hy
        have hy2 := hF2 hy
        have hyCore : y ∈ W_core := (hTetDict t₂ ht₂).2.2.2.2.1 hy2
        have hf2_le1 : csus_f2 K₀ V_S₀ y ≤ 1 :=
          le_trans (hBounds_Ψ y hyCore).2.1 (hBounds_Ψ y hyCore).2.2
        rw [(hAB2 y hy2).1, hTheta_one y (hAB1.1 y hy1).1 (hAB1.1 y hy1).2]
        linarith
    · have hAB1 := hSpec1.2.1; rw [if_neg hE1] at hAB1
      have hAB2 := hSpec2.2.1; rw [if_neg hE2] at hAB2
      refine hFaceSeamEq F _ _ _ _ _ _ I hEqC (fun y hy => ?_) (fun y hy => ?_)
      · rw [(hAB1.2 y (hF1 hy)).1, (hAB2.2 y (hF2 hy)).1]
      · rw [(hAB1.2 y (hF1 hy)).2, (hAB2.2 y (hF2 hy)).2]
  
  · refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨τ, hτ_S, hy_τ⟩
      rcases List.mem_flatMap.mp hτ_S with ⟨t₁, ht₁_star, hτ_t1⟩
      have ht₁ : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_star).1
      obtain ⟨_, _, _, _, hSubCore, _, _, _, hStarP⟩ := hTetDict t₁ ht₁
      obtain ⟨_, _, _, hBicPos⟩ := hStarP ht₁_star
      have hSpec := (Classical.choose_spec (hStarPkg t₁ ht₁_star)).2.2
      dsimp only [trisOf] at hτ_t1
      rw [hPkgSpec t₁ ht₁_star] at hτ_t1
      have hPsiMatch := hSpec.2.2.2.2.2.2.2.2.1
      have hCarr_t1 := hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hy_carr : y ∈ annSurfCarrier (Classical.choose (hStarPkg t₁ ht₁_star)).2.2.2 :=
        ⟨τ, hτ_t1, hy_τ⟩
      rw [hCarr_t1] at hy_carr
      obtain ⟨hyΔ, hLmax0⟩ := hy_carr
      have hyCore : y ∈ W_core := hSubCore hyΔ
      have hΨ_half : Ψ_K y = 1 / 2 := (hPsiMatch y hyΔ).1.mp hLmax0
      have hf2_pos : 0 < csus_f2 K₀ V_S₀ y := by
        rcases lt_or_eq_of_le (hBounds_Ψ y hyCore).1 with hpos | hzero
        · exact hpos
        · exfalso
          have hExW : ∃ w ∈ K₁.carrier, K₁.geomMap w = y := by
            have hyCore' : y ∈ compCoreShell V_out O_sub Φ_col r₁ r₂ := hyCore
            rw [← hImg_K1] at hyCore'
            rcases hyCore' with ⟨w, hw, rfl⟩
            exact ⟨w, hw, rfl⟩
          have hBaryDef : csus_baryCoords K₀ y = Classical.choose hExW := dif_pos hExW
          obtain ⟨hw_carr, hw_geom⟩ := Classical.choose_spec hExW
          obtain ⟨t_w, _, hw_0, _, _⟩ := id hw_carr
          have hAllVS1 : ∀ u : Fin K₁.n, 0 < Classical.choose hExW u → u ∈ V_S₁ := by
            intro u hu_pos
            by_contra hu_not
            have hf2_sum : csus_f2 K₀ V_S₀ y =
                ∑ v ∈ @SDiff.sdiff (Finset (Fin K₁.n)) _ Finset.univ V_S₁, Classical.choose hExW v := by
              unfold csus_f2; rw [hBaryDef]
            have hu_mem : u ∈ @SDiff.sdiff (Finset (Fin K₁.n)) _ Finset.univ V_S₁ :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not⟩
            have hle_sum : Classical.choose hExW u ≤ csus_f2 K₀ V_S₀ y := by
              rw [hf2_sum]
              exact Finset.single_le_sum (fun v _ => hw_0 v) hu_mem
            linarith
          have hy_Fcore : y ∈ F_core := by
            rw [← hw_geom]
            exact (hFcore_K1 _ hw_carr).mpr hAllVS1
          have hΨ_zero : Ψ_K y = 0 := (hZero_Ψ y hyCore).mpr hy_Fcore
          linarith
      have hΦ_val : Φ_bic y = sgn * (1 / 2) := by
        rw [hBicPos y hyΔ hf2_pos, hΨ_half]
      exact ⟨hyCore, by linarith, hΦ_val⟩
    · rintro y ⟨hyCore, hΨ_34, hΦ_val⟩
      have hy_img : y ∈ K₁.geomMap '' K₁.carrier := by rwa [hImg_K1]
      rcases hy_img with ⟨w, ⟨t₁, ht₁, hw_simp⟩, rfl⟩
      obtain ⟨_, _, hCarr, _, _, _, _, hStarComp, _⟩ := hTetDict t₁ ht₁
      have hyΔ : K₁.geomMap w ∈ Δ_of t₁ := by
        dsimp [Δ_of, T_of]
        rw [hCarr]
        exact ⟨w, hw_simp, rfl⟩
      have ht₁_star : t₁ ∈ starTets :=
        hStarComp ⟨K₁.geomMap w, hyΔ, hΨ_34, hΦ_val⟩
      have hAbs : |Φ_bic (K₁.geomMap w)| = Ψ_K (K₁.geomMap w) :=
        hAbs_bic (K₁.geomMap w) hyCore hΨ_34
      have hΨ_half : Ψ_K (K₁.geomMap w) = 1 / 2 := by
        dsimp only [Φ_bic, Ψ_K] at hAbs ⊢
        rw [← hAbs, hΦ_val]
        rcases hsgn with rfl | rfl <;> norm_num
      have hSpec := (Classical.choose_spec (hStarPkg t₁ ht₁_star)).2.2
      have hPsiMatch := hSpec.2.2.2.2.2.2.2.2.1
      have hCarr_t1 := hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hLmax0 := (hPsiMatch (K₁.geomMap w) hyΔ).1.mpr hΨ_half
      have hy_t1 : K₁.geomMap w ∈
          annSurfCarrier (Classical.choose (hStarPkg t₁ ht₁_star)).2.2.2 := by
        rw [hCarr_t1]
        exact ⟨hyΔ, hLmax0⟩
      rcases hy_t1 with ⟨τ, hτ_mem, hy_τ⟩
      refine ⟨τ, List.mem_flatMap.mpr ⟨t₁, ht₁_star, ?_⟩, hy_τ⟩
      dsimp only [trisOf]
      rwa [hPkgSpec t₁ ht₁_star]
  
  · intro y hyS
    rcases hyS with ⟨τ, hτ_S, hy_τ⟩
    rcases List.mem_flatMap.mp hτ_S with ⟨t₁, ht₁_star, hτ_t1⟩
    have ht₁ : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_star).1
    have hSubCore := (hTetDict t₁ ht₁).2.2.2.2.1
    have hSpec := (Classical.choose_spec (hStarPkg t₁ ht₁_star)).2.2
    dsimp only [trisOf] at hτ_t1
    rw [hPkgSpec t₁ ht₁_star] at hτ_t1
    have hPsiMatch := hSpec.2.2.2.2.2.2.2.2.1
    have hCarr_t1 := hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hy_carr : y ∈ annSurfCarrier (Classical.choose (hStarPkg t₁ ht₁_star)).2.2.2 :=
      ⟨τ, hτ_t1, hy_τ⟩
    rw [hCarr_t1] at hy_carr
    exact hSheet_bdry y (hSubCore hy_carr.1) ((hPsiMatch y hy_carr.1).1.mp hy_carr.2)
  
  · intro τ hτ_S
    rcases List.mem_flatMap.mp hτ_S with ⟨t₁, ht₁_star, hτ_t1⟩
    have ht₁ : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_star).1
    have hSubCore := (hTetDict t₁ ht₁).2.2.2.2.1
    have hSpec := (Classical.choose_spec (hStarPkg t₁ ht₁_star)).2.2
    dsimp only [trisOf] at hτ_t1
    rw [hPkgSpec t₁ ht₁_star] at hτ_t1
    have hτ_int : τ.1 ∈ interior (Δ_of t₁) :=
      (hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ_t1).1
    have hτ_Wint : τ.1 ∈ interior W_core := interior_mono hSubCore hτ_int
    rw [hInt_Wcore] at hτ_Wint
    exact ⟨τ.1, subset_convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) (by simp),
      hτ_Wint.2.1, hτ_Wint.2.2⟩
  
  · intro τ hτ_S
    rcases List.mem_flatMap.mp hτ_S with ⟨t₁, ht₁_star, hτ_t1⟩
    have ht₁ : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_star).1
    let T := T_of t₁
    let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
    let idx : Fin 4 → Fin K₁.n := ![t₁.1, t₁.2.1, t₁.2.2.1, t₁.2.2.2]
    let inV0 : Fin 4 → Bool := fun i => @decide (idx i ∈ V_S₁) (Classical.propDecidable _)
    let Δ_T := Δ_of t₁
    have hVtxIdx : ∀ i : Fin 4, vtx i = K₁.pos (idx i) := fun i => by fin_cases i <;> rfl
    obtain ⟨hDet, hHull, _, _, hSubCore, hVtxMem, _, _, hStarP⟩ := hTetDict t₁ ht₁
    obtain ⟨hEx0, hEx1, hIdxLsgn, hBicPos⟩ := hStarP ht₁_star
    have hEx0' : ∃ i : Fin 4, inV0 i = true := hEx0
    have hEx1' : ∃ j : Fin 4, inV0 j = false := hEx1
    have hIdxLsgn' : ∀ j : Fin 4, inV0 j = false → idx j ∈ L_sgn := hIdxLsgn
    have hSpec := (Classical.choose_spec (hStarPkg t₁ ht₁_star)).2.2
    dsimp only [trisOf] at hτ_t1
    rw [hPkgSpec t₁ ht₁_star] at hτ_t1
    have hPsiMatch := hSpec.2.2.2.2.2.2.2.2.1
    have hCarr_t1 := hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨hτ1_int, hτ2_mem, hτ3_mem, _, hOri_τ⟩ :=
      hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ_t1
    have hτ1_mem : τ.1 ∈ Δ_T := interior_subset hτ1_int
    have hTriSubΔ : annTriSet τ ⊆ Δ_T := by
      unfold annTriSet
      have hConvΔ : Convex ℝ Δ_T := by
        dsimp [Δ_T, Δ_of, T_of]; rw [hHull]; exact convex_convexHull ℝ _
      refine convexHull_min ?_ hConvΔ
      intro p hp
      rcases hp with rfl | rfl | rfl
      · exact hτ1_mem
      · exact hτ2_mem
      · exact hτ3_mem
    obtain ⟨⟨A_Φ, hEqA⟩, _, _, hTri0, _, hCut, _, _⟩ := hTet_col t₁ ht₁
    have hCut_a : (∀ y ∈ annTriSet τ, plTorusDist (Φ_col y) ≤ r_a) ∨
        (∀ y ∈ annTriSet τ, r_a ≤ plTorusDist (Φ_col y)) :=
      (hCut r_a (by simp [r_a])).imp
        (fun h y hy => h y (hTriSubΔ hy)) (fun h y hy => h y (hTriSubΔ hy))
    have hCut_d : (∀ y ∈ annTriSet τ, plTorusDist (Φ_col y) ≤ r_d) ∨
        (∀ y ∈ annTriSet τ, r_d ≤ plTorusDist (Φ_col y)) :=
      (hCut r_d (by simp [r_d])).imp
        (fun h y hy => h y (hTriSubΔ hy)) (fun h y hy => h y (hTriSubΔ hy))
    refine ⟨hCut_a, hCut_d, ?_⟩
    have hτ1_tri : τ.1 ∈ annTriSet τ :=
      subset_convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) (by simp)
    have hτ2_tri : τ.2.1 ∈ annTriSet τ :=
      subset_convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) (by simp)
    have hτ3_tri : τ.2.2 ∈ annTriSet τ :=
      subset_convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) (by simp)
    have hSheetPt : ∀ p ∈ annTriSet τ, p ∈ W_core ∧ Ψ_K p ≤ 3 / 4 ∧ Φ_bic p = sgn * (1 / 2) := by
      intro p hp
      have hp_carr : p ∈ annSurfCarrier (Classical.choose (hStarPkg t₁ ht₁_star)).2.2.2 :=
        ⟨τ, hτ_t1, hp⟩
      rw [hCarr_t1] at hp_carr
      have hpCore : p ∈ W_core := hSubCore hp_carr.1
      have hΨ_half : Ψ_K p = 1 / 2 := (hPsiMatch p hp_carr.1).1.mp hp_carr.2
      have hf2_pos : 0 < csus_f2 K₀ V_S₀ p := by
        rcases lt_or_eq_of_le (hBounds_Ψ p hpCore).1 with hpos | hzero
        · exact hpos
        · exfalso
          have hExW : ∃ w ∈ K₁.carrier, K₁.geomMap w = p := by
            have hpCore' : p ∈ compCoreShell V_out O_sub Φ_col r₁ r₂ := hpCore
            rw [← hImg_K1] at hpCore'
            rcases hpCore' with ⟨w, hw, rfl⟩
            exact ⟨w, hw, rfl⟩
          have hBaryDef : csus_baryCoords K₀ p = Classical.choose hExW := dif_pos hExW
          obtain ⟨hw_carr, hw_geom⟩ := Classical.choose_spec hExW
          obtain ⟨_, _, hw_0, _, _⟩ := id hw_carr
          have hAllVS1 : ∀ u : Fin K₁.n, 0 < Classical.choose hExW u → u ∈ V_S₁ := by
            intro u hu_pos
            by_contra hu_not
            have hf2_sum : csus_f2 K₀ V_S₀ p =
                ∑ v ∈ @SDiff.sdiff (Finset (Fin K₁.n)) _ Finset.univ V_S₁, Classical.choose hExW v := by
              unfold csus_f2; rw [hBaryDef]
            have hle_sum : Classical.choose hExW u ≤ csus_f2 K₀ V_S₀ p := by
              rw [hf2_sum]
              exact Finset.single_le_sum (fun v _ => hw_0 v)
                (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not⟩)
            linarith
          have hp_Fcore : p ∈ F_core := by
            rw [← hw_geom]; exact (hFcore_K1 _ hw_carr).mpr hAllVS1
          have hΨ_zero : Ψ_K p = 0 := (hZero_Ψ p hpCore).mpr hp_Fcore
          linarith
      exact ⟨hpCore, by linarith, by rw [hBicPos p hp_carr.1 hf2_pos, hΨ_half]⟩
    rintro (hLe_a | hGe_d)
    · 
      have hLe_b_Δ : ∀ y ∈ Δ_T, plTorusDist (Φ_col y) ≤ r_b := by
        rcases hCut r_b (by simp [r_b]) with hle | hge
        · exact hle
        · exfalso
          linarith [hLe_a τ.1 hτ1_tri, hge τ.1 hτ1_mem]
      have hEast0_Δ : ∀ y ∈ Δ_T, 0 ≤ (Φ_col y) 0 := by
        obtain ⟨i₀, hi₀⟩ := hEx0'
        have hmem0 : idx i₀ ∈ V_S₁ := @of_decide_eq_true _ (Classical.propDecidable _) hi₀
        have hrad0 : plTorusDist (Φ_col (K₁.pos (idx i₀))) ≤ r_b ∨
            r_c ≤ plTorusDist (Φ_col (K₁.pos (idx i₀))) := by
          rw [← hVtxIdx i₀]; exact Or.inl (hLe_b_Δ (vtx i₀) (hVtxMem i₀))
        have h32 : 3 / 2 ≤ (Φ_col (vtx i₀)) 0 := by
          rw [hVtxIdx i₀]; exact (hVS1_col (idx i₀) hmem0 hrad0).1
        rcases hTri0 with hle0 | hle1 | hge1
        · linarith [hle0 (vtx i₀) (hVtxMem i₀)]
        · linarith [(hle1 (vtx i₀) (hVtxMem i₀)).2]
        · exact fun y hy => le_trans zero_le_one (hge1 y hy)
      have hRet_in : ∀ y ∈ Δ_T, Φ_col y ∈ plTorusShell (1 / 4) (5 / 16) ∧ β_in (Φ_col y) = y := by
        intro y hy
        have hyCore : y ∈ W_core := hSubCore hy
        have hySh := hMaps_Φcol hyCore.1
        have hr_le : plTorusDist (Φ_col y) ≤ r_b := hLe_b_Δ y hy
        exact ⟨⟨hySh.1, by linarith⟩, (hCol_id y hyCore).1 hr_le⟩
      have hCol0_in : ∀ i : Fin 4, inV0 i = true → (Φ_col (vtx i)) 1 = c := by
        intro i hi
        have hmem : idx i ∈ V_S₁ := @of_decide_eq_true _ (Classical.propDecidable _) hi
        rw [hVtxIdx i]
        exact (hVS1_col (idx i) hmem (Or.inl (by rw [← hVtxIdx i]; exact hLe_b_Δ _ (hVtxMem i)))).2
      have hCol1_in : ∀ j : Fin 4, inV0 j = false → 0 < sgn * ((Φ_col (vtx j)) 1 - c) := by
        intro j hj
        obtain ⟨hNE_s0, hNot_VS1, hSide_j⟩ := hLsgn_props (idx j) (hIdxLsgn' j hj)
        have hSdiff : idx j ∈ @SDiff.sdiff (Finset (Fin K₁.n)) _ Finset.univ V_S₁ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNot_VS1⟩
        have hPos := (hOff_col (idx j) hSdiff
          (by rw [← hVtxIdx j]; exact hEast0_Δ _ (hVtxMem j))
          (Or.inl (by rw [← hVtxIdx j]; exact hLe_b_Δ _ (hVtxMem j)))).2 hNE_s0
        rwa [hSide_j, ← hVtxIdx j] at hPos
      have hCoord_cs : ∀ p ∈ annTriSet τ, (Φ_col p) 1 = c + sgn * η₀ := by
        intro p hp
        obtain ⟨hpCore, hΨ34, hΦp⟩ := hSheetPt p hp
        exact (((hCol_slit p hpCore (Or.inl (hLe_a p hp))).2 sgn hsgn).mp ⟨hΨ34, hΦp⟩).2
      exact hCollarDet02 T inV0 τ (plTorusShell (1 / 4) (5 / 16)) cells_βin β_in Φ_col A_Φ
        σ_ori sgn c (c + sgn * η₀) hDet hσ_ori hsgn hEx0' hEx1' hPart_βin hCells_βin
        hEqA hRet_in hCol0_in hCol1_in hτ1_mem hτ2_mem hτ3_mem
        ⟨hCoord_cs τ.1 hτ1_tri, hCoord_cs τ.2.1 hτ2_tri, hCoord_cs τ.2.2 hτ3_tri⟩ hOri_τ
    · 
      have hGe_c_Δ : ∀ y ∈ Δ_T, r_c ≤ plTorusDist (Φ_col y) := by
        rcases hCut r_c (by simp [r_c]) with hle | hge
        · exfalso
          linarith [hGe_d τ.1 hτ1_tri, hle τ.1 hτ1_mem]
        · exact hge
      have hEast0_Δ : ∀ y ∈ Δ_T, 0 ≤ (Φ_col y) 0 := by
        obtain ⟨i₀, hi₀⟩ := hEx0'
        have hmem0 : idx i₀ ∈ V_S₁ := @of_decide_eq_true _ (Classical.propDecidable _) hi₀
        have hrad0 : plTorusDist (Φ_col (K₁.pos (idx i₀))) ≤ r_b ∨
            r_c ≤ plTorusDist (Φ_col (K₁.pos (idx i₀))) := by
          rw [← hVtxIdx i₀]; exact Or.inr (hGe_c_Δ (vtx i₀) (hVtxMem i₀))
        have h32 : 3 / 2 ≤ (Φ_col (vtx i₀)) 0 := by
          rw [hVtxIdx i₀]; exact (hVS1_col (idx i₀) hmem0 hrad0).1
        rcases hTri0 with hle0 | hle1 | hge1
        · linarith [hle0 (vtx i₀) (hVtxMem i₀)]
        · linarith [(hle1 (vtx i₀) (hVtxMem i₀)).2]
        · exact fun y hy => le_trans zero_le_one (hge1 y hy)
      have hRet_out : ∀ y ∈ Δ_T, Φ_col y ∈ plTorusShell (7 / 16) (1 / 2) ∧ β_out (Φ_col y) = y := by
        intro y hy
        have hyCore : y ∈ W_core := hSubCore hy
        have hySh := hMaps_Φcol hyCore.1
        have hr_ge : r_c ≤ plTorusDist (Φ_col y) := hGe_c_Δ y hy
        exact ⟨⟨by linarith, hySh.2⟩, (hCol_id y hyCore).2 hr_ge⟩
      have hCol0_out : ∀ i : Fin 4, inV0 i = true → (Φ_col (vtx i)) 1 = c := by
        intro i hi
        have hmem : idx i ∈ V_S₁ := @of_decide_eq_true _ (Classical.propDecidable _) hi
        rw [hVtxIdx i]
        exact (hVS1_col (idx i) hmem (Or.inr (by rw [← hVtxIdx i]; exact hGe_c_Δ _ (hVtxMem i)))).2
      have hCol1_out : ∀ j : Fin 4, inV0 j = false → 0 < sgn * ((Φ_col (vtx j)) 1 - c) := by
        intro j hj
        obtain ⟨hNE_s0, hNot_VS1, hSide_j⟩ := hLsgn_props (idx j) (hIdxLsgn' j hj)
        have hSdiff : idx j ∈ @SDiff.sdiff (Finset (Fin K₁.n)) _ Finset.univ V_S₁ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNot_VS1⟩
        have hPos := (hOff_col (idx j) hSdiff
          (by rw [← hVtxIdx j]; exact hEast0_Δ _ (hVtxMem j))
          (Or.inr (by rw [← hVtxIdx j]; exact hGe_c_Δ _ (hVtxMem j)))).2 hNE_s0
        rwa [hSide_j, ← hVtxIdx j] at hPos
      have hCoord_cs : ∀ p ∈ annTriSet τ, (Φ_col p) 1 = c + sgn * η₀ := by
        intro p hp
        obtain ⟨hpCore, hΨ34, hΦp⟩ := hSheetPt p hp
        exact (((hCol_slit p hpCore (Or.inr (hGe_d p hp))).2 sgn hsgn).mp ⟨hΨ34, hΦp⟩).2
      exact hCollarDet02 T inV0 τ (plTorusShell (7 / 16) (1 / 2)) cells_βout β_out Φ_col A_Φ
        σ_ori sgn c (c + sgn * η₀) hDet hσ_ori hsgn hEx0' hEx1' hPart_βout hCells_βout
        hEqA hRet_out hCol0_out hCol1_out hτ1_mem hτ2_mem hτ3_mem
        ⟨hCoord_cs τ.1 hτ1_tri, hCoord_cs τ.2.1 hτ2_tri, hCoord_cs τ.2.2 hτ3_tri⟩ hOri_τ


theorem csus_sls_face_deg_conforming_and_bdry : (∀ c : ℝ, c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      (∀ r₁ r₂ : ℝ, 1 / 4 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 1 / 2 →
        {u : R3 | u ∈ plTorusShell r₁ r₂ ∧ 0 ≤ u 0 ∧ u 1 = c} = planarFrame c r₁ r₂ ∧
        ∀ u ∈ planarFrame c r₁ r₂, plTorusDist u = max (|u 0 - 2|) (|u 2|)) ∧
      (∀ r : ℝ, 1 / 4 ≤ r → r ≤ 1 / 2 →
        {u : R3 | u ∈ plTorusBdry r ∧ 0 ≤ u 0 ∧ u 1 = c} = planarFrameBdry c r)) →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (K_fcore : List AnnTri3) (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cells_core cells_MK : List PolyCell3)
      (ℓ_C_of ℓ_A_of ℓ_B_of :
        (Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n ×
          Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n) → (R3 →ᵃ[ℝ] ℝ))
      (trisOf :
        (Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n ×
          Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n) → List AnnTri3),
      (σ_ori = 1 ∨ σ_ori = -1) →
      (sgn = 1 ∨ sgn = -1) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_IsDerivedCoreBase V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
        R_box η₀ cells_βin cells_βout K₀ V_S₀ K_fcore sideOfSimp →
      csus_IsBlendProps V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ K
        K₀ V_S₀ sideOfSimp cells_core cells_MK →
      (let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
       let c_s := c + sgn * η₀
       let S := (csus_sls_starTets K₀ V_S₀ sideOfSimp sgn).flatMap trisOf
       interior W_core = {y : R3 | y ∈ W_core ∧ r₁ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂} →
       csus_sls_IsStarSliceSystem V_out O_sub σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ sgn
         K₀ V_S₀ sideOfSimp ℓ_C_of ℓ_A_of ℓ_B_of trisOf →
       csus_sls_IsPreSurf S ∧
       annBdryCarrier S =
         (β_in '' {v : R3 | v ∈ plTorusBdry r₁ ∧ 0 ≤ v 0 ∧ v 1 = c_s}) ∪
         (β_out '' {u : R3 | u ∈ plTorusBdry r₂ ∧ 0 ≤ u 0 ∧ u 1 = c_s}) ∧
       (∀ y ∈ annBdryCarrier S, plTorusDist (Φ_col y) = r₁ ∨ plTorusDist (Φ_col y) = r₂) ∧
       (∀ e ∈ annBdryEdges S,
         ((Φ_col e.1 ∈ planarFrameBdry c_s r₁ ∧ Φ_col e.2 ∈ planarFrameBdry c_s r₁ ∧
           (((Φ_col e.1) 0 - 2 ≤ (Φ_col e.1) 2 ∧ (Φ_col e.2) 0 - 2 ≤ (Φ_col e.2) 2) ∨
            ((Φ_col e.1) 2 ≤ (Φ_col e.1) 0 - 2 ∧ (Φ_col e.2) 2 ≤ (Φ_col e.2) 0 - 2)) ∧
           (((Φ_col e.1) 0 - 2 ≤ -((Φ_col e.1) 2) ∧ (Φ_col e.2) 0 - 2 ≤ -((Φ_col e.2) 2)) ∨
            (-((Φ_col e.1) 2) ≤ (Φ_col e.1) 0 - 2 ∧ -((Φ_col e.2) 2) ≤ (Φ_col e.2) 0 - 2)) ∧
           ∀ H ∈ cells_βin, ∀ h ∈ H,
             (∀ v ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), inner ℝ h.1 v ≤ h.2) ∨
             (∀ v ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), h.2 ≤ inner ℝ h.1 v)) ∨
          (Φ_col e.1 ∈ planarFrameBdry c_s r₂ ∧ Φ_col e.2 ∈ planarFrameBdry c_s r₂ ∧
           (((Φ_col e.1) 0 - 2 ≤ (Φ_col e.1) 2 ∧ (Φ_col e.2) 0 - 2 ≤ (Φ_col e.2) 2) ∨
            ((Φ_col e.1) 2 ≤ (Φ_col e.1) 0 - 2 ∧ (Φ_col e.2) 2 ≤ (Φ_col e.2) 0 - 2)) ∧
           (((Φ_col e.1) 0 - 2 ≤ -((Φ_col e.1) 2) ∧ (Φ_col e.2) 0 - 2 ≤ -((Φ_col e.2) 2)) ∨
            (-((Φ_col e.1) 2) ≤ (Φ_col e.1) 0 - 2 ∧ -((Φ_col e.2) 2) ≤ (Φ_col e.2) 0 - 2)) ∧
           ∀ H ∈ cells_βout, ∀ h ∈ H,
             (∀ u ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), inner ℝ h.1 u ≤ h.2) ∨
             (∀ u ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), h.2 ≤ inner ℝ h.1 u))))) :=
by
  intro hFrame V_out O_sub σ_ori β_out β_in Φ_col
    c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn cells_βin cells_βout
    K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK
    ℓ_C_of ℓ_A_of ℓ_B_of trisOf
    hσ_ori hsgn hMaps_βout hMaps_βin _hMaps_Φcol hInv_βout hInv_βin _hc_Ioo
    hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hBase hBlend
  dsimp only
  intro hInt_Wcore hSys
  classical

  let K₁ := sdCombMan K₀
  let V_S₁ := csus_VS1 K₀ V_S₀
  let L_sgn := csus_blockVerts K₀ V_S₀ sideOfSimp sgn ∅
  let starTets := csus_sls_starTets K₀ V_S₀ sideOfSimp sgn
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let c_s := c + sgn * η₀
  let S := starTets.flatMap trisOf
  let target_sgn := sgn * σ_ori

  
  have hcs_all : ∀ sgn' : ℝ, (sgn' = 1 ∨ sgn' = -1) →
      c + sgn' * η₀ ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) :=
    hBase.2.2.2.2.1
  have hNodup_tets_map : (K₁.tets.map tetFinset).Nodup := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := id hBase; exact h
  have hDet_pos : ∀ t₁ ∈ K₁.tets,
      0 < det3Vec (K₁.pos t₁.2.1 - K₁.pos t₁.1)
        (K₁.pos t₁.2.2.1 - K₁.pos t₁.1) (K₁.pos t₁.2.2.2 - K₁.pos t₁.1) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := id hBase; exact h
  have hInj_geom : Set.InjOn K₁.geomMap K₁.carrier := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := id hBase; exact h
  have hImg_geom : K₁.geomMap '' K₁.carrier = W_core := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := id hBase; exact h
  have hTet_col := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, h, _, _⟩ := id hBase
    exact h
  have hCol_id : ∀ y ∈ W_core,
      (plTorusDist (Φ_col y) ≤ csus_rB r₁' δ_col → β_in (Φ_col y) = y) ∧
      (csus_rC r₂' δ_col ≤ plTorusDist (Φ_col y) → β_out (Φ_col y) = y) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, h, _, _⟩ := id hBase
    exact h
  have hCol_slit := by
    obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := id hBlend
    exact h
  have hSys_tets := hSys.1
  have hSys_star := hSys.2.1
  have hSys_seam := hSys.2.2.1
  have hSys_carr := hSys.2.2.2.1
  have hSys_rad := hSys.2.2.2.2.2.2
  clear hBase hBlend hSys

  have hstar_sub_tets : ∀ t ∈ starTets, t ∈ K₁.tets := by
    intro t ht
    exact (List.mem_filter.mp ht).1

  have hNodup_tets : K₁.tets.Nodup := List.Nodup.of_map tetFinset hNodup_tets_map
  have hNodup_star : starTets.Nodup := hNodup_tets.filter _

  have hTetFinset_inj : ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
      tetFinset t₁ = tetFinset t₂ → t₁ = t₂ :=
    (List.nodup_map_iff_inj_on hNodup_tets).mp hNodup_tets_map

  
  
  
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl

  have hInnerR3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]

  have hAffDiff : ∀ {F : Type} [AddCommGroup F] [Module ℝ F]
      (g : R3 →ᵃ[ℝ] F) (x y : R3), g x - g y = g.linear (x - y) := by
    intro F _ _ g x y
    simpa only [vsub_eq_sub] using (AffineMap.linear_apply_vsub g x y).symm

  have hAffCombo2 : ∀ {F : Type} [AddCommGroup F] [Module ℝ F]
      (g : R3 →ᵃ[ℝ] F) (a b : ℝ) (x y : R3),
      a + b = 1 → g (a • x + b • y) = a • g x + b • g y := by
    intro F _ _ g a b x y hab
    have hdiff : g (a • x + b • y) - g x = b • (g y - g x) := by
      rw [hAffDiff, hAffDiff,
        show a • x + b • y - x = b • (y - x) by
          rw [show a = 1 - b by linarith]; module,
        map_smul]
    calc g (a • x + b • y)
        = g x + (g (a • x + b • y) - g x) := by abel
      _ = g x + b • (g y - g x) := by rw [hdiff]
      _ = a • g x + b • g y := by rw [show a = 1 - b by linarith]; module

  have hInner_cross_right : ∀ u v w : R3, inner ℝ u (crossR3 v w) = det3Vec u v w := by
    intro u v w
    rw [hInnerR3]
    unfold crossR3 det3Vec
    rw [hMk0, hMk1, hMk2]
    ring

  have hInner_cross_left : ∀ u v w : R3, inner ℝ (crossR3 u v) w = det3Vec u v w := by
    intro u v w
    rw [hInnerR3]
    unfold crossR3 det3Vec
    rw [hMk0, hMk1, hMk2]
    ring

  have hCross_proj : ∀ u v n : R3,
      (inner ℝ n n) • crossR3 u v - (det3Vec u v n) • n =
        (inner ℝ u n) • crossR3 n v - (inner ℝ v n) • crossR3 n u := by
    intro u v n
    rw [hInnerR3 n n, hInnerR3 u n, hInnerR3 v n]
    ext k
    fin_cases k
    · change (n 0 * n 0 + n 1 * n 1 + n 2 * n 2) * (crossR3 u v) 0 - det3Vec u v n * n 0 =
        (u 0 * n 0 + u 1 * n 1 + u 2 * n 2) * (crossR3 n v) 0 -
        (v 0 * n 0 + v 1 * n 1 + v 2 * n 2) * (crossR3 n u) 0
      unfold crossR3 det3Vec; rw [hMk0, hMk0, hMk0]; ring
    · change (n 0 * n 0 + n 1 * n 1 + n 2 * n 2) * (crossR3 u v) 1 - det3Vec u v n * n 1 =
        (u 0 * n 0 + u 1 * n 1 + u 2 * n 2) * (crossR3 n v) 1 -
        (v 0 * n 0 + v 1 * n 1 + v 2 * n 2) * (crossR3 n u) 1
      unfold crossR3 det3Vec; rw [hMk1, hMk1, hMk1]; ring
    · change (n 0 * n 0 + n 1 * n 1 + n 2 * n 2) * (crossR3 u v) 2 - det3Vec u v n * n 2 =
        (u 0 * n 0 + u 1 * n 1 + u 2 * n 2) * (crossR3 n v) 2 -
        (v 0 * n 0 + v 1 * n 1 + v 2 * n 2) * (crossR3 n u) 2
      unfold crossR3 det3Vec; rw [hMk2, hMk2, hMk2]; ring

  have hCross_lagrange : ∀ u v : R3,
      crossR3 (crossR3 u v) u = (inner ℝ u u) • v - (inner ℝ u v) • u := by
    intro u v
    rw [hInnerR3 u u, hInnerR3 u v]
    ext k
    fin_cases k
    · change (crossR3 (crossR3 u v) u) 0 =
        (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) * v 0 -
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u 0
      unfold crossR3; rw [hMk0, hMk1, hMk2]; ring
    · change (crossR3 (crossR3 u v) u) 1 =
        (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) * v 1 -
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u 1
      unfold crossR3; rw [hMk1, hMk2, hMk0]; ring
    · change (crossR3 (crossR3 u v) u) 2 =
        (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) * v 2 -
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u 2
      unfold crossR3; rw [hMk2, hMk0, hMk1]; ring

  have hCramer3 : ∀ u v n w : R3,
      (det3Vec u v n) • w =
        (det3Vec w v n) • u + (det3Vec u w n) • v + (det3Vec u v w) • n := by
    intro u v n w
    ext k
    fin_cases k
    · change ((det3Vec u v n) • w) 0 =
        ((det3Vec w v n) • u + (det3Vec u w n) • v + (det3Vec u v w) • n) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det3Vec]; ring
    · change ((det3Vec u v n) • w) 1 =
        ((det3Vec w v n) • u + (det3Vec u w n) • v + (det3Vec u v w) • n) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det3Vec]; ring
    · change ((det3Vec u v n) • w) 2 =
        ((det3Vec w v n) • u + (det3Vec u w n) • v + (det3Vec u v w) • n) 2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det3Vec]; ring

  let tetLam : Tet3 → Fin 4 → R3 → ℝ :=
    fun T => ![tetBary0 T, tetBary1 T, tetBary2 T, tetBary3 T]
  let tetNormVec : Tet3 → Fin 4 → R3 :=
    fun T => ![-tetNormal0 T, tetNormal1 T, tetNormal2 T, tetNormal3 T]
  let tetVtx : Tet3 → Fin 4 → R3 :=
    fun T => ![T.1, T.2.1, T.2.2.1, T.2.2.2]

  have hTetLam_diff : ∀ (T : Tet3) (i : Fin 4) (x y : R3),
      tetLam T i x - tetLam T i y = inner ℝ (tetNormVec T i) (x - y) / tetDet T := by
    intro T i x y
    have h1 : tetBary1 T x - tetBary1 T y = inner ℝ (tetNormal1 T) (x - y) / tetDet T := by
      unfold tetBary1
      rw [← sub_div, ← inner_sub_right, show (x - T.1) - (y - T.1) = x - y by abel]
    have h2 : tetBary2 T x - tetBary2 T y = inner ℝ (tetNormal2 T) (x - y) / tetDet T := by
      unfold tetBary2
      rw [← sub_div, ← inner_sub_right, show (x - T.1) - (y - T.1) = x - y by abel]
    have h3 : tetBary3 T x - tetBary3 T y = inner ℝ (tetNormal3 T) (x - y) / tetDet T := by
      unfold tetBary3
      rw [← sub_div, ← inner_sub_right, show (x - T.1) - (y - T.1) = x - y by abel]
    fin_cases i
    · change tetBary0 T x - tetBary0 T y = inner ℝ (-tetNormal0 T) (x - y) / tetDet T
      unfold tetBary0 tetNormal0
      rw [show (1 - tetBary1 T x - tetBary2 T x - tetBary3 T x) -
            (1 - tetBary1 T y - tetBary2 T y - tetBary3 T y) =
            -((tetBary1 T x - tetBary1 T y) + (tetBary2 T x - tetBary2 T y) +
              (tetBary3 T x - tetBary3 T y)) by ring,
          h1, h2, h3, inner_neg_left, inner_add_left, inner_add_left]
      ring
    · exact h1
    · exact h2
    · exact h3

  have hTetLam_combo : ∀ (T : Tet3) (i : Fin 4) (a b : ℝ) (x y : R3),
      a + b = 1 → tetLam T i (a • x + b • y) = a * tetLam T i x + b * tetLam T i y := by
    intro T i a b x y hab
    have hd : tetLam T i (a • x + b • y) - tetLam T i x =
        b * (tetLam T i y - tetLam T i x) := by
      rw [hTetLam_diff, hTetLam_diff,
        show a • x + b • y - x = b • (y - x) by
          rw [show a = 1 - b by linarith]; module,
        inner_smul_right, mul_div_assoc]
    calc tetLam T i (a • x + b • y)
        = tetLam T i x + (tetLam T i (a • x + b • y) - tetLam T i x) := by ring
      _ = tetLam T i x + b * (tetLam T i y - tetLam T i x) := by rw [hd]
      _ = (1 - b) * tetLam T i x + b * tetLam T i y := by ring
      _ = a * tetLam T i x + b * tetLam T i y := by rw [show 1 - b = a by linarith]

  have hTetLam_cont : ∀ (T : Tet3) (i : Fin 4), Continuous (tetLam T i) := by
    intro T i
    have h1 : Continuous (tetBary1 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have h2 : Continuous (tetBary2 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    have h3 : Continuous (tetBary3 T) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
    fin_cases i
    · exact ((continuous_const.sub h1).sub h2).sub h3
    · exact h1
    · exact h2
    · exact h3

  have hTetLam_sum : ∀ (T : Tet3) (x : R3), ∑ i : Fin 4, tetLam T i x = 1 := by
    intro T x
    rw [Fin.sum_univ_four]
    change tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1
    unfold tetBary0
    ring

  have hTetLam_reconstruct : ∀ (T : Tet3), tetDet T ≠ 0 → ∀ x : R3,
      ∑ i : Fin 4, (tetLam T i x) • tetVtx T i = x := by
    intro T hDet x
    rw [Fin.sum_univ_four]
    change tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
        tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 = x
    let lhs := tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
        tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2
    change lhs = x
    ext k
    fin_cases k
    · change lhs 0 = x 0
      dsimp only [lhs, tetBary0, tetBary1, tetBary2, tetBary3]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hDet]
      rw [hInnerR3 (tetNormal1 T), hInnerR3 (tetNormal2 T), hInnerR3 (tetNormal3 T)]
      unfold tetNormal1 tetNormal2 tetNormal3 crossR3 tetDet det3Vec
      rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]
      simp only [PiLp.sub_apply]; ring
    · change lhs 1 = x 1
      dsimp only [lhs, tetBary0, tetBary1, tetBary2, tetBary3]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hDet]
      rw [hInnerR3 (tetNormal1 T), hInnerR3 (tetNormal2 T), hInnerR3 (tetNormal3 T)]
      unfold tetNormal1 tetNormal2 tetNormal3 crossR3 tetDet det3Vec
      rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]
      simp only [PiLp.sub_apply]; ring
    · change lhs 2 = x 2
      dsimp only [lhs, tetBary0, tetBary1, tetBary2, tetBary3]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hDet]
      rw [hInnerR3 (tetNormal1 T), hInnerR3 (tetNormal2 T), hInnerR3 (tetNormal3 T)]
      unfold tetNormal1 tetNormal2 tetNormal3 crossR3 tetDet det3Vec
      rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]
      simp only [PiLp.sub_apply]; ring

  have hTetLam_eval : ∀ (T : Tet3), tetDet T ≠ 0 →
      ∀ (b : Fin 4 → ℝ), (∑ i : Fin 4, b i = 1) →
      let x := ∑ i : Fin 4, (b i) • tetVtx T i
      ∀ j : Fin 4, tetLam T j x = b j := by
    intro T hDet b hb x j
    have hb0 : b 0 = 1 - b 1 - b 2 - b 3 := by
      rw [Fin.sum_univ_four] at hb
      linarith
    have hx_sub : x - T.1 =
        b 1 • (T.2.1 - T.1) + b 2 • (T.2.2.1 - T.1) + b 3 • (T.2.2.2 - T.1) := by
      dsimp only [x]
      rw [Fin.sum_univ_four, hb0]
      change (1 - b 1 - b 2 - b 3) • T.1 + b 1 • T.2.1 + b 2 • T.2.2.1 + b 3 • T.2.2.2 - T.1 =
        b 1 • (T.2.1 - T.1) + b 2 • (T.2.2.1 - T.1) + b 3 • (T.2.2.2 - T.1)
      module
    have hN1 : tetBary1 T x = b 1 := by
      unfold tetBary1
      rw [hx_sub, inner_add_right, inner_add_right, inner_smul_right,
        inner_smul_right, inner_smul_right]
      have h11 : inner ℝ (tetNormal1 T) (T.2.1 - T.1) = tetDet T := by
        rw [tetNormal1, hInner_cross_left, tetDet]; unfold det3Vec; ring
      have h12 : inner ℝ (tetNormal1 T) (T.2.2.1 - T.1) = 0 := by
        rw [tetNormal1, hInner_cross_left]; unfold det3Vec; ring
      have h13 : inner ℝ (tetNormal1 T) (T.2.2.2 - T.1) = 0 := by
        rw [tetNormal1, hInner_cross_left]; unfold det3Vec; ring
      rw [h11, h12, h13]
      field_simp [hDet]; ring
    have hN2 : tetBary2 T x = b 2 := by
      unfold tetBary2
      rw [hx_sub, inner_add_right, inner_add_right, inner_smul_right,
        inner_smul_right, inner_smul_right]
      have h21 : inner ℝ (tetNormal2 T) (T.2.1 - T.1) = 0 := by
        rw [tetNormal2, hInner_cross_left]; unfold det3Vec; ring
      have h22 : inner ℝ (tetNormal2 T) (T.2.2.1 - T.1) = tetDet T := by
        rw [tetNormal2, hInner_cross_left, tetDet]; unfold det3Vec; ring
      have h23 : inner ℝ (tetNormal2 T) (T.2.2.2 - T.1) = 0 := by
        rw [tetNormal2, hInner_cross_left]; unfold det3Vec; ring
      rw [h21, h22, h23]
      field_simp [hDet]; ring
    have hN3 : tetBary3 T x = b 3 := by
      unfold tetBary3
      rw [hx_sub, inner_add_right, inner_add_right, inner_smul_right,
        inner_smul_right, inner_smul_right]
      have h31 : inner ℝ (tetNormal3 T) (T.2.1 - T.1) = 0 := by
        rw [tetNormal3, hInner_cross_left]; unfold det3Vec; ring
      have h32 : inner ℝ (tetNormal3 T) (T.2.2.1 - T.1) = 0 := by
        rw [tetNormal3, hInner_cross_left]; unfold det3Vec; ring
      have h33 : inner ℝ (tetNormal3 T) (T.2.2.2 - T.1) = tetDet T := by
        rw [tetNormal3, hInner_cross_left, tetDet]
      rw [h31, h32, h33]
      field_simp [hDet]; ring
    fin_cases j
    · change tetBary0 T x = b 0
      unfold tetBary0
      rw [hN1, hN2, hN3, hb0]
    · exact hN1
    · exact hN2
    · exact hN3

  have hTetLam_vtx : ∀ (T : Tet3), tetDet T ≠ 0 → ∀ i j : Fin 4,
      tetLam T i (tetVtx T j) = if i = j then 1 else 0 := by
    intro T hDet i j
    let b : Fin 4 → ℝ := fun k => if k = j then 1 else 0
    have hb_sum : ∑ k : Fin 4, b k = 1 := by simp [b]
    have hx_eq : ∑ k : Fin 4, (b k) • tetVtx T k = tetVtx T j := by simp [b]
    have h := hTetLam_eval T hDet b hb_sum i
    simpa only [hx_eq, b] using h

  have hConv3 : ∀ {C : Set R3}, Convex ℝ C → ∀ {x₁ x₂ x₃ : R3},
      x₁ ∈ C → x₂ ∈ C → x₃ ∈ C →
      ∀ {c₁ c₂ c₃ : ℝ}, 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₁ + c₂ + c₃ = 1 →
      c₁ • x₁ + c₂ • x₂ + c₃ • x₃ ∈ C := by
    intro C hC x₁ x₂ x₃ hx₁ hx₂ hx₃ c₁ c₂ c₃ hc₁ hc₂ hc₃ hsum
    by_cases h23 : c₂ + c₃ = 0
    · have hc₂0 : c₂ = 0 := by linarith
      have hc₃0 : c₃ = 0 := by linarith
      have hc₁1 : c₁ = 1 := by linarith
      simpa [hc₁1, hc₂0, hc₃0] using hx₁
    · have h23_pos : 0 < c₂ + c₃ := lt_of_le_of_ne (by linarith) (Ne.symm h23)
      have h23_ne : c₂ + c₃ ≠ 0 := ne_of_gt h23_pos
      have hy : (c₂ / (c₂ + c₃)) • x₂ + (c₃ / (c₂ + c₃)) • x₃ ∈ C :=
        hC hx₂ hx₃ (div_nonneg hc₂ (le_of_lt h23_pos)) (div_nonneg hc₃ (le_of_lt h23_pos))
          (by field_simp [h23_ne])
      have hEq : c₁ • x₁ + (c₂ + c₃) • ((c₂ / (c₂ + c₃)) • x₂ + (c₃ / (c₂ + c₃)) • x₃) =
          c₁ • x₁ + c₂ • x₂ + c₃ • x₃ := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h23_ne,
          mul_div_cancel₀ _ h23_ne, add_assoc]
      rw [← hEq]
      exact hC hx₁ hy hc₁ (le_of_lt h23_pos) (by linarith)

  
  
  
  let idxOf : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Fin 4 → Fin K₁.n :=
    fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  let tetOf : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Tet3 :=
    fun t => (K₁.pos t.1, K₁.pos t.2.1, K₁.pos t.2.2.1, K₁.pos t.2.2.2)

  have hVtx_eq_comp : ∀ t, tetVtx (tetOf t) = K₁.pos ∘ idxOf t := by
    intro t; ext i; fin_cases i <;> rfl

  have hIdx_img : ∀ t, Finset.univ.image (idxOf t) = tetFinset t := by
    intro t
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, tetFinset,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩

  have hTet_nondeg : ∀ t ∈ K₁.tets,
      0 < tetDet (tetOf t) ∧
      Function.Injective (tetVtx (tetOf t)) ∧
      Function.Injective (idxOf t) ∧
      (tetFinset t).card = 4 := by
    intro t ht
    have hPos : 0 < tetDet (tetOf t) := hDet_pos t ht
    have hInj_vtx : Function.Injective (tetVtx (tetOf t)) := by
      intro i j hij
      by_contra hne
      have hZero : tetDet (tetOf t) = 0 := by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hne
        · change K₁.pos t.1 = K₁.pos t.2.1 at hij; unfold tetDet tetOf det3Vec; dsimp only; rw [hij]; simp only [PiLp.sub_apply]; ring
        · change K₁.pos t.1 = K₁.pos t.2.2.1 at hij; unfold tetDet tetOf det3Vec; dsimp only; rw [hij]; simp only [PiLp.sub_apply]; ring
        · change K₁.pos t.1 = K₁.pos t.2.2.2 at hij; unfold tetDet tetOf det3Vec; dsimp only; rw [hij]; simp only [PiLp.sub_apply]; ring
        · change K₁.pos t.2.1 = K₁.pos t.1 at hij; unfold tetDet tetOf det3Vec; dsimp only; rw [hij]; simp only [PiLp.sub_apply]; ring
        · exact absurd rfl hne
        · change K₁.pos t.2.1 = K₁.pos t.2.2.1 at hij; unfold tetDet tetOf det3Vec; dsimp only; rw [hij]; simp only [PiLp.sub_apply]; ring
        · change K₁.pos t.2.1 = K₁.pos t.2.2.2 at hij; unfold tetDet tetOf det3Vec; dsimp only; rw [hij]; simp only [PiLp.sub_apply]; ring
        · change K₁.pos t.2.2.1 = K₁.pos t.1 at hij; unfold tetDet tetOf det3Vec; dsimp only; rw [hij]; simp only [PiLp.sub_apply]; ring
        · change K₁.pos t.2.2.1 = K₁.pos t.2.1 at hij; unfold tetDet tetOf det3Vec; dsimp only; rw [hij]; simp only [PiLp.sub_apply]; ring
        · exact absurd rfl hne
        · change K₁.pos t.2.2.1 = K₁.pos t.2.2.2 at hij; unfold tetDet tetOf det3Vec; dsimp only; rw [hij]; simp only [PiLp.sub_apply]; ring
        · change K₁.pos t.2.2.2 = K₁.pos t.1 at hij; unfold tetDet tetOf det3Vec; dsimp only; rw [hij]; simp only [PiLp.sub_apply]; ring
        · change K₁.pos t.2.2.2 = K₁.pos t.2.1 at hij; unfold tetDet tetOf det3Vec; dsimp only; rw [hij]; simp only [PiLp.sub_apply]; ring
        · change K₁.pos t.2.2.2 = K₁.pos t.2.2.1 at hij; unfold tetDet tetOf det3Vec; dsimp only; rw [hij]; simp only [PiLp.sub_apply]; ring
        · exact absurd rfl hne
      linarith
    have hInj_idx : Function.Injective (idxOf t) := by
      intro i j hij
      apply hInj_vtx
      rw [hVtx_eq_comp, Function.comp_apply, Function.comp_apply, hij]
    have hCard : (tetFinset t).card = 4 := by
      rw [← hIdx_img t, Finset.card_image_of_injective _ hInj_idx, Finset.card_fin]
    exact ⟨hPos, hInj_vtx, hInj_idx, hCard⟩

  have hMakeSimplexWeight : ∀ t ∈ K₁.tets, ∀ (idx : Fin 4 → Fin K₁.n),
      Function.Injective idx →
      Finset.univ.image idx = tetFinset t →
      ∀ (b : Fin 4 → ℝ),
        let w : Fin K₁.n → ℝ := fun u => ∑ i : Fin 4, if idx i = u then b i else 0
        (∀ i : Fin 4, w (idx i) = b i) ∧
        K₁.geomMap w = ∑ i : Fin 4, (b i) • K₁.pos (idx i) ∧
        ((∀ i : Fin 4, 0 ≤ b i) → (∑ i : Fin 4, b i = 1) →
          w ∈ simplexCarrier K₁.n (tetFinset t)) := by
    intro t _ht idx hInj hImg b w
    have hw_at : ∀ i : Fin 4, w (idx i) = b i := by
      intro i
      dsimp only [w]
      have hEq : ∀ j : Fin 4, (idx j = idx i) ↔ (j = i) := fun j => hInj.eq_iff
      simp only [hEq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hGeom : K₁.geomMap w = ∑ i : Fin 4, (b i) • K₁.pos (idx i) := by
      unfold CombMan3.geomMap
      dsimp only [w]
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine ⟨hw_at, hGeom, fun hb_nonneg hb_sum => ⟨?_, ?_, ?_⟩⟩
    · intro u
      exact Finset.sum_nonneg fun i _ => by split_ifs; exacts [hb_nonneg i, le_rfl]
    · dsimp only [w]
      rw [Finset.sum_comm]
      simpa only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hb_sum
    · intro u hu
      dsimp only [w]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : idx i ≠ u := by
        intro heq
        apply hu
        rw [← hImg, ← heq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      simp only [hne, ↓reduceIte]

  have hDelta_iff : ∀ t ∈ K₁.tets, ∀ x : R3,
      (x ∈ polyCellSet (tetCell (tetOf t)) ↔ ∀ i : Fin 4, 0 ≤ tetLam (tetOf t) i x) ∧
      (x ∈ interior (polyCellSet (tetCell (tetOf t))) ↔ ∀ i : Fin 4, 0 < tetLam (tetOf t) i x) := by
    intro t ht x
    obtain ⟨hPos, _, hInj_idx, _⟩ := hTet_nondeg t ht
    have hDet_ne : tetDet (tetOf t) ≠ 0 := ne_of_gt hPos
    obtain ⟨_, hCell_img, hInt_img, _⟩ := hSys_tets t ht
    have hExpand_w : ∀ w ∈ simplexCarrier K₁.n (tetFinset t),
        (∑ i : Fin 4, w (idxOf t i) = 1) ∧
        K₁.geomMap w = ∑ i : Fin 4, (w (idxOf t i)) • tetVtx (tetOf t) i := by
      intro w hw
      have hSub : tetFinset t ⊆ Finset.univ := Finset.subset_univ _
      have hZero : ∀ u ∈ Finset.univ, u ∉ tetFinset t → w u = 0 := fun u _ hu => hw.2.2 u hu
      have hZero_smul : ∀ u ∈ Finset.univ, u ∉ tetFinset t → w u • K₁.pos u = 0 := by
        intro u _ hu; rw [hw.2.2 u hu, zero_smul]
      have hs1 : ∑ i : Fin 4, w (idxOf t i) = 1 := by
        calc ∑ i : Fin 4, w (idxOf t i)
            = ∑ u ∈ Finset.univ.image (idxOf t), w u :=
              (Finset.sum_image fun _ _ _ _ h => hInj_idx h).symm
          _ = ∑ u ∈ tetFinset t, w u := by rw [hIdx_img]
          _ = ∑ u : Fin K₁.n, w u := Finset.sum_subset hSub hZero
          _ = 1 := hw.2.1
      have hs2 : K₁.geomMap w = ∑ i : Fin 4, (w (idxOf t i)) • tetVtx (tetOf t) i := by
        unfold CombMan3.geomMap
        rw [← Finset.sum_subset hSub hZero_smul, ← hIdx_img,
          Finset.sum_image fun _ _ _ _ h => hInj_idx h]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hVtx_eq_comp]; rfl
      exact ⟨hs1, hs2⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro hx i
      rw [hCell_img] at hx
      rcases hx with ⟨w, hw, rfl⟩
      obtain ⟨hs1, hs2⟩ := hExpand_w w hw
      rw [hs2, hTetLam_eval (tetOf t) hDet_ne (fun k => w (idxOf t k)) hs1 i]
      exact hw.1 (idxOf t i)
    · intro hnonneg
      rw [hCell_img]
      obtain ⟨_, hGeom, hw_mem⟩ :=
        hMakeSimplexWeight t ht (idxOf t) hInj_idx (hIdx_img t) (fun i => tetLam (tetOf t) i x)
      refine ⟨_, hw_mem hnonneg (hTetLam_sum (tetOf t) x), ?_⟩
      rw [hGeom]
      simpa only [hVtx_eq_comp, Function.comp_apply] using hTetLam_reconstruct (tetOf t) hDet_ne x
    · intro hx i
      rw [hInt_img] at hx
      rcases hx with ⟨w, ⟨hw, hw_pos⟩, rfl⟩
      obtain ⟨hs1, hs2⟩ := hExpand_w w hw
      rw [hs2, hTetLam_eval (tetOf t) hDet_ne (fun k => w (idxOf t k)) hs1 i]
      refine hw_pos (idxOf t i) ?_
      rw [← hIdx_img t]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro hpos
      rw [hInt_img]
      obtain ⟨hw_at, hGeom, hw_mem⟩ :=
        hMakeSimplexWeight t ht (idxOf t) hInj_idx (hIdx_img t) (fun i => tetLam (tetOf t) i x)
      refine ⟨_, ⟨hw_mem (fun i => le_of_lt (hpos i)) (hTetLam_sum (tetOf t) x), ?_⟩, ?_⟩
      · intro u hu
        rw [← hIdx_img t] at hu
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        have hwi := hw_at i
        dsimp only at hwi
        rw [hwi]
        exact hpos i
      · rw [hGeom]
        simpa only [hVtx_eq_comp, Function.comp_apply] using hTetLam_reconstruct (tetOf t) hDet_ne x

  have hSubHull_eq : ∀ t ∈ K₁.tets, ∀ I : Finset (Fin 4),
      convexHull ℝ ((tetVtx (tetOf t)) '' (I : Set (Fin 4))) =
        {x : R3 | x ∈ polyCellSet (tetCell (tetOf t)) ∧
          ∀ k : Fin 4, k ∉ I → tetLam (tetOf t) k x = 0} := by
    intro t ht I
    obtain ⟨hPos, _, _, _⟩ := hTet_nondeg t ht
    have hDet_ne : tetDet (tetOf t) ≠ 0 := ne_of_gt hPos
    obtain ⟨hHull_T, _, _, _⟩ := hSys_tets t ht
    have hConv_Δ : Convex ℝ (polyCellSet (tetCell (tetOf t))) := by
      rw [hHull_T]; exact convex_convexHull ℝ _
    refine Set.Subset.antisymm ?_ ?_
    · refine convexHull_min ?_ ?_
      · rintro y ⟨i, hi, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [(hDelta_iff t ht _).1]
          intro j
          rw [hTetLam_vtx (tetOf t) hDet_ne j i]
          split_ifs <;> norm_num
        · intro k hk
          have hki : k ≠ i := fun h => hk (h ▸ hi)
          rw [hTetLam_vtx (tetOf t) hDet_ne k i]
          simp [hki]
      · intro x hx y hy a b ha hb hab
        refine ⟨hConv_Δ hx.1 hy.1 ha hb hab, fun k hk => ?_⟩
        rw [hTetLam_combo (tetOf t) k a b x y hab, hx.2 k hk, hy.2 k hk]
        ring
    · rintro x ⟨hx_Δ, hx_zero⟩
      have hnonneg : ∀ i : Fin 4, 0 ≤ tetLam (tetOf t) i x := (hDelta_iff t ht x).1.mp hx_Δ
      have hsum_I : ∑ i ∈ I, tetLam (tetOf t) i x = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ I) (fun k _ hk => hx_zero k hk)]
        exact hTetLam_sum (tetOf t) x
      have hx_sum : ∑ i ∈ I, (tetLam (tetOf t) i x) • tetVtx (tetOf t) i = x := by
        have hz : ∀ k ∈ (Finset.univ : Finset (Fin 4)), k ∉ I →
            (tetLam (tetOf t) k x) • tetVtx (tetOf t) k = 0 := by
          intro k _ hk; rw [hx_zero k hk, zero_smul]
        rw [Finset.sum_subset (Finset.subset_univ I) hz]
        exact hTetLam_reconstruct (tetOf t) hDet_ne x
      have hcm := I.centerMass_mem_convexHull (fun i _ => hnonneg i)
        (by rw [hsum_I]; exact zero_lt_one)
        (z := tetVtx (tetOf t)) (s := (tetVtx (tetOf t)) '' (I : Set (Fin 4)))
        (fun i hi => ⟨i, hi, rfl⟩)
      simpa only [Finset.centerMass, hsum_I, inv_one, one_smul, hx_sum] using hcm

  have hSub_Δ : ∀ t ∈ K₁.tets, ∀ u ∈ tetFinset t,
      K₁.pos u ∈ polyCellSet (tetCell (tetOf t)) := by
    intro t ht u hu
    obtain ⟨hHull_T, _, _, _⟩ := hSys_tets t ht
    rw [hHull_T]
    apply subset_convexHull ℝ
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

  have hSub_Wcore : ∀ t ∈ K₁.tets, polyCellSet (tetCell (tetOf t)) ⊆ W_core := by
    intro t ht y hy
    rw [(hSys_tets t ht).2.1] at hy
    rcases hy with ⟨w, hw, rfl⟩
    rw [← hImg_geom]
    exact ⟨w, ⟨t, ht, hw⟩, rfl⟩

  have hTetInter_hull : ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
      polyCellSet (tetCell (tetOf t₁)) ∩ polyCellSet (tetCell (tetOf t₂)) =
        convexHull ℝ (K₁.pos '' ((tetFinset t₁ ∩ tetFinset t₂ : Finset (Fin K₁.n)) : Set (Fin K₁.n))) ∧
      (t₁ ≠ t₂ →
        (tetFinset t₁ ∩ tetFinset t₂).card ≤ 3 ∧
        Disjoint (interior (polyCellSet (tetCell (tetOf t₁))))
                 (polyCellSet (tetCell (tetOf t₂)))) := by
    intro t₁ ht₁ t₂ ht₂
    obtain ⟨hPos₁, _, hInj₁, hCard₁⟩ := hTet_nondeg t₁ ht₁
    have hDet₁_ne : tetDet (tetOf t₁) ≠ 0 := ne_of_gt hPos₁
    let I₁ : Finset (Fin 4) := Finset.univ.filter (fun i => idxOf t₁ i ∈ tetFinset t₂)
    have hImg_eq : (tetVtx (tetOf t₁)) '' (I₁ : Set (Fin 4)) =
        K₁.pos '' ((tetFinset t₁ ∩ tetFinset t₂ : Finset (Fin K₁.n)) : Set (Fin K₁.n)) := by
      ext y
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_inter, I₁]
      constructor
      · rintro ⟨i, hi₂, rfl⟩
        refine ⟨idxOf t₁ i, ⟨?_, hi₂⟩, by rw [hVtx_eq_comp]; rfl⟩
        rw [← hIdx_img t₁]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · rintro ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
        rw [← hIdx_img t₁] at hu₁
        rcases Finset.mem_image.mp hu₁ with ⟨i, _, rfl⟩
        exact ⟨i, hu₂, by rw [hVtx_eq_comp]; rfl⟩
    have hInter_eq :
        polyCellSet (tetCell (tetOf t₁)) ∩ polyCellSet (tetCell (tetOf t₂)) =
          convexHull ℝ (K₁.pos '' ((tetFinset t₁ ∩ tetFinset t₂ : Finset (Fin K₁.n)) : Set (Fin K₁.n))) := by
      rw [← hImg_eq, hSubHull_eq t₁ ht₁ I₁]
      refine Set.Subset.antisymm ?_ ?_
      · rintro x ⟨hx₁, hx₂⟩
        refine ⟨hx₁, fun k hk => ?_⟩
        have hk_not₂ : idxOf t₁ k ∉ tetFinset t₂ := by
          simpa only [I₁, Finset.mem_filter, Finset.mem_univ, true_and] using hk
        obtain ⟨hw₁_at, hGeom₁, hw₁_mem⟩ :=
          hMakeSimplexWeight t₁ ht₁ (idxOf t₁) hInj₁ (hIdx_img t₁)
            (fun i => tetLam (tetOf t₁) i x)
        let w₁ := fun u => ∑ i : Fin 4, if idxOf t₁ i = u then tetLam (tetOf t₁) i x else 0
        have hw₁_s : w₁ ∈ simplexCarrier K₁.n (tetFinset t₁) :=
          hw₁_mem ((hDelta_iff t₁ ht₁ x).1.mp hx₁) (hTetLam_sum (tetOf t₁) x)
        have hx_w₁ : K₁.geomMap w₁ = x := by
          rw [hGeom₁]
          simpa only [hVtx_eq_comp, Function.comp_apply] using hTetLam_reconstruct (tetOf t₁) hDet₁_ne x
        rw [(hSys_tets t₂ ht₂).2.1] at hx₂
        rcases hx₂ with ⟨w₂, hw₂_s, hx_w₂⟩
        have hw_eq : w₁ = w₂ :=
          hInj_geom ⟨t₁, ht₁, hw₁_s⟩ ⟨t₂, ht₂, hw₂_s⟩ (hx_w₁.trans hx_w₂.symm)
        calc tetLam (tetOf t₁) k x
            = w₁ (idxOf t₁ k) := (hw₁_at k).symm
          _ = w₂ (idxOf t₁ k) := by rw [hw_eq]
          _ = 0 := hw₂_s.2.2 (idxOf t₁ k) hk_not₂
      · intro x hx
        refine ⟨hx.1, ?_⟩
        have hx_mem : x ∈ convexHull ℝ ((tetVtx (tetOf t₁)) '' (I₁ : Set (Fin 4))) := by
          rwa [hSubHull_eq t₁ ht₁ I₁]
        rw [hImg_eq] at hx_mem
        obtain ⟨hHull₂, _, _, _⟩ := hSys_tets t₂ ht₂
        refine convexHull_min ?_ (by rw [hHull₂]; exact convex_convexHull ℝ _) hx_mem
        rintro y ⟨u, hu, rfl⟩
        exact hSub_Δ t₂ ht₂ u (Finset.mem_inter.mp hu).2
    refine ⟨hInter_eq, fun hne => ?_⟩
    have hCard_le : (tetFinset t₁ ∩ tetFinset t₂).card ≤ 3 := by
      by_contra hgt
      have hge4 : 4 ≤ (tetFinset t₁ ∩ tetFinset t₂).card := by omega
      have hEq1 : tetFinset t₁ ∩ tetFinset t₂ = tetFinset t₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      obtain ⟨_, _, _, hCard₂⟩ := hTet_nondeg t₂ ht₂
      have hEq2 : tetFinset t₁ ∩ tetFinset t₂ = tetFinset t₂ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hne (hTetFinset_inj t₁ ht₁ t₂ ht₂ (hEq1.symm.trans hEq2))
    refine ⟨hCard_le, Set.disjoint_left.mpr fun x hx_int hx₂ => ?_⟩
    have hx₁ : x ∈ polyCellSet (tetCell (tetOf t₁)) := interior_subset hx_int
    have hx_inter : x ∈ convexHull ℝ ((tetVtx (tetOf t₁)) '' (I₁ : Set (Fin 4))) := by
      rw [hImg_eq, ← hInter_eq]
      exact ⟨hx₁, hx₂⟩
    rw [hSubHull_eq t₁ ht₁ I₁] at hx_inter
    have hI₁_ne_univ : I₁ ≠ Finset.univ := by
      intro hUniv
      have hSub₂ : tetFinset t₁ ⊆ tetFinset t₂ := by
        intro u hu₁
        rw [← hIdx_img t₁] at hu₁
        rcases Finset.mem_image.mp hu₁ with ⟨i, _, rfl⟩
        have hi : i ∈ I₁ := by rw [hUniv]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
      have hInter_t₁ : tetFinset t₁ ∩ tetFinset t₂ = tetFinset t₁ :=
        Finset.inter_eq_left.mpr hSub₂
      rw [hInter_t₁, hCard₁] at hCard_le
      omega
    obtain ⟨k, _, hk_not⟩ := Finset.not_subset.mp (fun hsub =>
      hI₁_ne_univ (Finset.Subset.antisymm (Finset.subset_univ _) hsub))
    have hpos_k : 0 < tetLam (tetOf t₁) k x := ((hDelta_iff t₁ ht₁ x).2.mp hx_int) k
    have hzero_k : tetLam (tetOf t₁) k x = 0 := hx_inter.2 k hk_not
    linarith

  
  
  
  have hMixedFace_dichotomy : ∀ t₀ ∈ starTets, ∀ f : Finset (Fin K₁.n),
      f.card = 3 → f ⊆ tetFinset t₀ → (f ∩ V_S₁).Nonempty → ¬ (f ⊆ V_S₁) →
      (∀ t ∈ K₁.tets, f ⊆ tetFinset t → t ∈ starTets) ∧
      (∀ a b c₀ : Fin K₁.n, a ≠ b → a ≠ c₀ → b ≠ c₀ → f = {a, b, c₀} →
        let n_f := crossR3 (K₁.pos b - K₁.pos a) (K₁.pos c₀ - K₁.pos a)
        n_f ≠ 0 ∧
        ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets, t₁ ≠ t₂ →
          f ⊆ tetFinset t₁ → f ⊆ tetFinset t₂ →
          ∀ d₁ ∈ tetFinset t₁ \ f, ∀ d₂ ∈ tetFinset t₂ \ f,
            inner ℝ n_f (K₁.pos d₁ - K₁.pos a) * inner ℝ n_f (K₁.pos d₂ - K₁.pos a) < 0) ∧
      (((∀ t ∈ starTets, f ⊆ tetFinset t → t = t₀) ∧
        ((∀ y ∈ convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))), plTorusDist (Φ_col y) = r₁) ∨
         (∀ y ∈ convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))), plTorusDist (Φ_col y) = r₂))) ∨
       (∃ t' ∈ starTets, t' ≠ t₀ ∧ f ⊆ tetFinset t' ∧
        (∀ t ∈ starTets, f ⊆ tetFinset t → t = t₀ ∨ t = t') ∧
        (∃ p_star ∈ convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))),
          r₁ < plTorusDist (Φ_col p_star) ∧ plTorusDist (Φ_col p_star) < r₂))) := by
    intro t₀ ht₀_star f hf_card hf_sub₀ hf_V0 hf_not_V0
    have ht₀ : t₀ ∈ K₁.tets := hstar_sub_tets t₀ ht₀_star
    obtain ⟨u₁, hu₁_f, hu₁_not_V0⟩ := Finset.not_subset.mp hf_not_V0
    have hu₁_L : u₁ ∈ L_sgn := by
      have hu₁_t₀ : u₁ ∈ tetFinset t₀ := hf_sub₀ hu₁_f
      rw [← hIdx_img t₀] at hu₁_t₀
      rcases Finset.mem_image.mp hu₁_t₀ with ⟨j, _, rfl⟩
      have hfalse : @decide (idxOf t₀ j ∈ V_S₁) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) hu₁_not_V0
      exact (hSys_star t₀ ht₀_star).2.2.2.1 j hfalse
    have hf_Lsgn : (f ∩ L_sgn).Nonempty := ⟨u₁, Finset.mem_inter.mpr ⟨hu₁_f, hu₁_L⟩⟩
    have hStarClose : ∀ t ∈ K₁.tets, f ⊆ tetFinset t → t ∈ starTets := by
      intro t ht hf_sub
      have hSub_V0 : f ∩ V_S₁ ⊆ tetFinset t ∩ V_S₁ := fun u hu =>
        Finset.mem_inter.mpr ⟨hf_sub (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hu).2⟩
      have hSub_L : f ∩ L_sgn ⊆ tetFinset t ∩ L_sgn := fun u hu =>
        Finset.mem_inter.mpr ⟨hf_sub (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hu).2⟩
      dsimp only [starTets, csus_sls_starTets]
      rw [List.mem_filter]
      refine ⟨ht, @decide_eq_true _ (Classical.propDecidable _) ⟨?_, ?_⟩⟩
      · convert hf_V0.mono hSub_V0
      · convert hf_Lsgn.mono hSub_L

    have hOrdProps : ∀ a b c₀ : Fin K₁.n, a ≠ b → a ≠ c₀ → b ≠ c₀ → f = {a, b, c₀} →
        let A := K₁.pos a
        let B := K₁.pos b
        let C₀ := K₁.pos c₀
        let n_f := crossR3 (B - A) (C₀ - A)
        let p_star := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C₀
        n_f ≠ 0 ∧
        0 < inner ℝ n_f n_f ∧
        p_star ∈ convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))) ∧
        (∀ t ∈ K₁.tets, f ⊆ tetFinset t →
          ∃! d_t : Fin K₁.n, d_t ∈ tetFinset t \ f) ∧
        (∀ t ∈ K₁.tets, f ⊆ tetFinset t → ∀ d_t ∈ tetFinset t \ f,
          let κ_t := inner ℝ n_f (K₁.pos d_t - A)
          κ_t ≠ 0 ∧
          (∀ x ∈ polyCellSet (tetCell (tetOf t)), 0 ≤ inner ℝ n_f (x - A) / κ_t) ∧
          (∃ δ_t > 0, ∀ x ∈ Metric.ball p_star δ_t,
            (0 ≤ inner ℝ n_f (x - A) / κ_t → x ∈ polyCellSet (tetCell (tetOf t))) ∧
            (0 < inner ℝ n_f (x - A) / κ_t → x ∈ interior (polyCellSet (tetCell (tetOf t)))))) := by
      intro a b c₀ hab hac hbc hf_eq A B C₀ n_f p_star
      have hUniqD : ∀ t ∈ K₁.tets, f ⊆ tetFinset t → ∃! d_t : Fin K₁.n, d_t ∈ tetFinset t \ f := by
        intro t ht hf_sub
        obtain ⟨_, _, _, hCard_t⟩ := hTet_nondeg t ht
        have hCard_sdiff : (tetFinset t \ f).card = 1 := by
          have hadd := Finset.card_sdiff_add_card_eq_card hf_sub
          omega
        obtain ⟨d_t, hd_eq⟩ := Finset.card_eq_one.mp hCard_sdiff
        exact ⟨d_t, by rw [hd_eq]; exact Finset.mem_singleton_self _,
          fun y hy => by rw [hd_eq] at hy; exact Finset.mem_singleton.mp hy⟩
      have hnf_ne : n_f ≠ 0 := by
        obtain ⟨hPos₀, _, _, _⟩ := hTet_nondeg t₀ ht₀
        have hDet₀_ne : tetDet (tetOf t₀) ≠ 0 := ne_of_gt hPos₀
        have ha_mem : a ∈ tetFinset t₀ := hf_sub₀ (by rw [hf_eq]; simp)
        have hb_mem : b ∈ tetFinset t₀ := hf_sub₀ (by rw [hf_eq]; simp)
        have hc_mem : c₀ ∈ tetFinset t₀ := hf_sub₀ (by rw [hf_eq]; simp)
        rw [← hIdx_img t₀] at ha_mem hb_mem hc_mem
        rcases Finset.mem_image.mp ha_mem with ⟨ia, _, hia⟩
        rcases Finset.mem_image.mp hb_mem with ⟨ib, _, hib⟩
        rcases Finset.mem_image.mp hc_mem with ⟨ic, _, hic⟩
        have hib_ia : ib ≠ ia := fun h => hab (hia.symm.trans (h ▸ hib))
        have hic_ia : ic ≠ ia := fun h => hac (hia.symm.trans (h ▸ hic))
        have hic_ib : ic ≠ ib := fun h => hbc (hib.symm.trans (h ▸ hic))
        intro hnf_zero
        dsimp only [n_f] at hnf_zero
        have hLag := hCross_lagrange (B - A) (C₀ - A)
        rw [hnf_zero, show crossR3 (0 : R3) (B - A) = 0 by
          ext k; fin_cases k <;> simp [crossR3, BraidClosure.mkR3]] at hLag
        have hEq_vec : (inner ℝ (B - A) (B - A)) • (C₀ - A) =
            (inner ℝ (B - A) (C₀ - A)) • (B - A) := sub_eq_zero.mp hLag.symm
        have hLam_c_A : tetLam (tetOf t₀) ic A = 0 := by
          have hA : A = tetVtx (tetOf t₀) ia := by rw [hVtx_eq_comp, Function.comp_apply, hia]
          rw [hA, hTetLam_vtx (tetOf t₀) hDet₀_ne ic ia]; simp [hic_ia]
        have hLam_c_B : tetLam (tetOf t₀) ic B = 0 := by
          have hB : B = tetVtx (tetOf t₀) ib := by rw [hVtx_eq_comp, Function.comp_apply, hib]
          rw [hB, hTetLam_vtx (tetOf t₀) hDet₀_ne ic ib]; simp [hic_ib]
        have hLam_c_C : tetLam (tetOf t₀) ic C₀ = 1 := by
          have hC : C₀ = tetVtx (tetOf t₀) ic := by rw [hVtx_eq_comp, Function.comp_apply, hic]
          rw [hC, hTetLam_vtx (tetOf t₀) hDet₀_ne ic ic]; simp
        have hDiff_C : inner ℝ (tetNormVec (tetOf t₀) ic) (C₀ - A) / tetDet (tetOf t₀) = 1 := by
          rw [← hTetLam_diff, hLam_c_C, hLam_c_A]; ring
        have hDiff_B : inner ℝ (tetNormVec (tetOf t₀) ic) (B - A) = 0 := by
          have hd : inner ℝ (tetNormVec (tetOf t₀) ic) (B - A) / tetDet (tetOf t₀) = 0 := by
            rw [← hTetLam_diff, hLam_c_B, hLam_c_A]; ring
          exact (div_eq_zero_iff.mp hd).resolve_right hDet₀_ne
        have hInner_eq := congr_arg (inner ℝ (tetNormVec (tetOf t₀) ic)) hEq_vec
        rw [inner_smul_right, inner_smul_right, hDiff_B, mul_zero] at hInner_eq
        have hC_ne_zero : inner ℝ (tetNormVec (tetOf t₀) ic) (C₀ - A) ≠ 0 := by
          intro hz; rw [hz, zero_div] at hDiff_C; norm_num at hDiff_C
        have hBA_zero : inner ℝ (B - A) (B - A) = 0 :=
          (mul_eq_zero.mp hInner_eq).resolve_right hC_ne_zero
        have hB_eq_A : B = A := sub_eq_zero.mp (inner_self_eq_zero.mp hBA_zero)
        have hLam_b_A : tetLam (tetOf t₀) ib A = 0 := by
          have hA : A = tetVtx (tetOf t₀) ia := by rw [hVtx_eq_comp, Function.comp_apply, hia]
          rw [hA, hTetLam_vtx (tetOf t₀) hDet₀_ne ib ia]; simp [hib_ia]
        have hLam_b_B : tetLam (tetOf t₀) ib B = 1 := by
          have hB : B = tetVtx (tetOf t₀) ib := by rw [hVtx_eq_comp, Function.comp_apply, hib]
          rw [hB, hTetLam_vtx (tetOf t₀) hDet₀_ne ib ib]; simp
        rw [hB_eq_A, hLam_b_A] at hLam_b_B
        norm_num at hLam_b_B
      have hnf_pos : 0 < inner ℝ n_f n_f :=
        lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr hnf_ne))
      have hp_mem : p_star ∈ convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))) :=
        hConv3 (convex_convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))))
          (subset_convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))) ⟨a, by rw [hf_eq]; simp, rfl⟩)
          (subset_convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))) ⟨b, by rw [hf_eq]; simp, rfl⟩)
          (subset_convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))) ⟨c₀, by rw [hf_eq]; simp, rfl⟩)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨hnf_ne, hnf_pos, hp_mem, hUniqD, ?_⟩
      intro t ht hf_sub d_t hd_t
      obtain ⟨hPos_t, _, _, _⟩ := hTet_nondeg t ht
      have hDet_t_ne : tetDet (tetOf t) ≠ 0 := ne_of_gt hPos_t
      let D_t := K₁.pos d_t
      let T' : Tet3 := (A, B, C₀, D_t)
      let κ_t := inner ℝ n_f (D_t - A)
      have hDet_T' : tetDet T' = κ_t := by
        dsimp only [κ_t, n_f, T']
        rw [hInner_cross_left, tetDet]
      have hd_mem_t : d_t ∈ tetFinset t := (Finset.mem_sdiff.mp hd_t).1
      have hd_not_f : d_t ∉ f := (Finset.mem_sdiff.mp hd_t).2
      rw [← hIdx_img t] at hd_mem_t
      rcases Finset.mem_image.mp hd_mem_t with ⟨id_idx, _, hid_eq⟩
      have hκ_ne : κ_t ≠ 0 := by
        let ν : R3 := (tetDet (tetOf t))⁻¹ • tetNormVec (tetOf t) id_idx
        have hν_diff : ∀ x y : R3,
            inner ℝ (x - y) ν = tetLam (tetOf t) id_idx x - tetLam (tetOf t) id_idx y := by
          intro x y
          rw [real_inner_comm, hTetLam_diff, inner_smul_left, RCLike.conj_to_real, div_eq_inv_mul]
        have hLam_f_zero : ∀ u ∈ f, tetLam (tetOf t) id_idx (K₁.pos u) = 0 := by
          intro u hu
          have hu_t : u ∈ tetFinset t := hf_sub hu
          rw [← hIdx_img t] at hu_t
          rcases Finset.mem_image.mp hu_t with ⟨iu, _, hiu⟩
          have hne_idx : id_idx ≠ iu := fun h => hd_not_f (hid_eq ▸ h ▸ hiu.symm ▸ hu)
          have hpos_eq : K₁.pos u = tetVtx (tetOf t) iu := by
            rw [hVtx_eq_comp, Function.comp_apply, hiu]
          rw [hpos_eq, hTetLam_vtx (tetOf t) hDet_t_ne id_idx iu]; simp [hne_idx]
        have hLam_D_one : tetLam (tetOf t) id_idx D_t = 1 := by
          have hD_eq : D_t = tetVtx (tetOf t) id_idx := by
            dsimp only [D_t]; rw [hVtx_eq_comp, Function.comp_apply, hid_eq]
          rw [hD_eq, hTetLam_vtx (tetOf t) hDet_t_ne id_idx id_idx]; simp
        have hν_BA : inner ℝ (B - A) ν = 0 := by
          rw [hν_diff, hLam_f_zero b (by rw [hf_eq]; simp),
            hLam_f_zero a (by rw [hf_eq]; simp), sub_self]
        have hν_CA : inner ℝ (C₀ - A) ν = 0 := by
          rw [hν_diff, hLam_f_zero c₀ (by rw [hf_eq]; simp),
            hLam_f_zero a (by rw [hf_eq]; simp), sub_self]
        have hν_DA : inner ℝ (D_t - A) ν = 1 := by
          rw [hν_diff, hLam_D_one, hLam_f_zero a (by rw [hf_eq]; simp), sub_zero]
        have hν_ne : ν ≠ 0 := by
          intro h0; rw [h0, inner_zero_right] at hν_DA; norm_num at hν_DA
        have hν_pos : 0 < inner ℝ ν ν :=
          lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr hν_ne))
        have hProj := hCross_proj (B - A) (C₀ - A) ν
        rw [hν_BA, hν_CA, zero_smul, zero_smul, sub_zero, sub_eq_zero] at hProj
        have hc1_ne : det3Vec (B - A) (C₀ - A) ν ≠ 0 := by
          intro hc1
          rw [hc1, zero_smul] at hProj
          exact hnf_ne (smul_eq_zero.mp hProj |>.resolve_left (ne_of_gt hν_pos))
        have hInner_DA : (inner ℝ ν ν) * inner ℝ n_f (D_t - A) = det3Vec (B - A) (C₀ - A) ν := by
          have h1 : inner ℝ ((inner ℝ ν ν) • n_f) (D_t - A) =
              inner ℝ (det3Vec (B - A) (C₀ - A) ν • ν) (D_t - A) :=
            congr_arg (fun v => inner ℝ v (D_t - A)) hProj
          rw [inner_smul_left, RCLike.conj_to_real] at h1
          calc (inner ℝ ν ν) * inner ℝ n_f (D_t - A)
              = inner ℝ (det3Vec (B - A) (C₀ - A) ν • ν) (D_t - A) := h1
            _ = det3Vec (B - A) (C₀ - A) ν * inner ℝ ν (D_t - A) := by
                rw [inner_smul_left, RCLike.conj_to_real]
            _ = det3Vec (B - A) (C₀ - A) ν := by
                rw [real_inner_comm (D_t - A) ν, hν_DA, mul_one]
        intro hκ_zero
        have h0 : inner ℝ n_f (D_t - A) = 0 := hκ_zero
        rw [h0, mul_zero] at hInner_DA
        exact hc1_ne hInner_DA.symm
      have hDet_T'_ne : tetDet T' ≠ 0 := by rwa [hDet_T']
      let idx' : Fin 4 → Fin K₁.n := ![a, b, c₀, d_t]
      have had : a ≠ d_t := fun h => hd_not_f (h ▸ by rw [hf_eq]; simp)
      have hbd : b ≠ d_t := fun h => hd_not_f (h ▸ by rw [hf_eq]; simp)
      have hcd : c₀ ≠ d_t := fun h => hd_not_f (h ▸ by rw [hf_eq]; simp)
      have hInj_idx' : Function.Injective idx' := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hab
        · exact absurd hij hac
        · exact absurd hij had
        · exact absurd hij.symm hab
        · rfl
        · exact absurd hij hbc
        · exact absurd hij hbd
        · exact absurd hij.symm hac
        · exact absurd hij.symm hbc
        · rfl
        · exact absurd hij hcd
        · exact absurd hij.symm had
        · exact absurd hij.symm hbd
        · exact absurd hij.symm hcd
        · rfl
      have hImg_idx' : Finset.univ.image idx' = tetFinset t := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro u hu
          rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
          fin_cases i
          · change a ∈ tetFinset t; exact hf_sub (by rw [hf_eq]; simp)
          · change b ∈ tetFinset t; exact hf_sub (by rw [hf_eq]; simp)
          · change c₀ ∈ tetFinset t; exact hf_sub (by rw [hf_eq]; simp)
          · change d_t ∈ tetFinset t; exact (Finset.mem_sdiff.mp hd_t).1
        · obtain ⟨_, _, _, hCard_t⟩ := hTet_nondeg t ht
          rw [Finset.card_image_of_injective _ hInj_idx', Finset.card_fin, hCard_t]
      have hVtx_T' : tetVtx T' = K₁.pos ∘ idx' := by
        ext i; fin_cases i <;> rfl
      have hBary3_eq : ∀ x : R3, tetLam T' 3 x = inner ℝ n_f (x - A) / κ_t := by
        intro x
        change tetBary3 T' x = inner ℝ n_f (x - A) / κ_t
        unfold tetBary3 tetNormal3
        rw [hDet_T']
      have hNonneg_on_Δ : ∀ x ∈ polyCellSet (tetCell (tetOf t)), 0 ≤ inner ℝ n_f (x - A) / κ_t := by
        intro x hx
        rw [(hSys_tets t ht).2.1] at hx
        rcases hx with ⟨w, hw, rfl⟩
        have hSub : tetFinset t ⊆ Finset.univ := Finset.subset_univ _
        have hs1 : ∑ i : Fin 4, w (idx' i) = 1 := by
          calc ∑ i : Fin 4, w (idx' i)
              = ∑ u ∈ Finset.univ.image idx', w u :=
                (Finset.sum_image fun _ _ _ _ h => hInj_idx' h).symm
            _ = ∑ u ∈ tetFinset t, w u := by rw [hImg_idx']
            _ = ∑ u : Fin K₁.n, w u := Finset.sum_subset hSub (fun u _ hu => hw.2.2 u hu)
            _ = 1 := hw.2.1
        have hs2 : K₁.geomMap w = ∑ i : Fin 4, (w (idx' i)) • tetVtx T' i := by
          unfold CombMan3.geomMap
          rw [← Finset.sum_subset hSub (fun u _ hu => by rw [hw.2.2 u hu, zero_smul]),
            ← hImg_idx', Finset.sum_image fun _ _ _ _ h => hInj_idx' h]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hVtx_T']; rfl
        rw [← hBary3_eq, hs2, hTetLam_eval T' hDet_T'_ne (fun i => w (idx' i)) hs1 3]
        exact hw.1 d_t
      have hp_eval : ∀ j : Fin 4, tetLam T' j p_star = ![1 / 3, 1 / 3, 1 / 3, 0] j := by
        intro j
        let bp : Fin 4 → ℝ := ![1 / 3, 1 / 3, 1 / 3, 0]
        have hbp_sum : ∑ i : Fin 4, bp i = 1 := by
          rw [Fin.sum_univ_four]; dsimp [bp]; norm_num
        have hxp : ∑ i : Fin 4, bp i • tetVtx T' i = p_star := by
          rw [Fin.sum_univ_four]
          change (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C₀ + (0 : ℝ) • D_t = p_star
          simp [p_star]
        simpa only [hxp] using hTetLam_eval T' hDet_T'_ne bp hbp_sum j
      have hOpen012 : IsOpen {x : R3 |
          0 < tetLam T' 0 x ∧ 0 < tetLam T' 1 x ∧ 0 < tetLam T' 2 x} :=
        (isOpen_lt continuous_const (hTetLam_cont T' 0)).inter
          ((isOpen_lt continuous_const (hTetLam_cont T' 1)).inter
            (isOpen_lt continuous_const (hTetLam_cont T' 2)))
      have hp_in012 : p_star ∈ {x : R3 |
          0 < tetLam T' 0 x ∧ 0 < tetLam T' 1 x ∧ 0 < tetLam T' 2 x} := by
        change 0 < tetLam T' 0 p_star ∧ 0 < tetLam T' 1 p_star ∧ 0 < tetLam T' 2 p_star
        rw [hp_eval 0, hp_eval 1, hp_eval 2]; norm_num
      obtain ⟨δ_t, hδ_t_pos, hBall_t⟩ := Metric.isOpen_iff.mp hOpen012 p_star hp_in012
      refine ⟨hκ_ne, hNonneg_on_Δ, δ_t, hδ_t_pos, fun x hx_ball => ?_⟩
      obtain ⟨h0_pos, h1_pos, h2_pos⟩ := hBall_t hx_ball
      obtain ⟨hw_at, hGeom, hw_mem⟩ :=
        hMakeSimplexWeight t ht idx' hInj_idx' hImg_idx' (fun i => tetLam T' i x)
      have hx_w : K₁.geomMap (fun u => ∑ i : Fin 4, if idx' i = u then tetLam T' i x else 0) = x := by
        rw [hGeom]
        simpa only [hVtx_T', Function.comp_apply] using hTetLam_reconstruct T' hDet_T'_ne x
      refine ⟨fun h3_nonneg => ?_, fun h3_pos => ?_⟩
      · rw [(hSys_tets t ht).2.1]
        refine ⟨_, hw_mem ?_ (hTetLam_sum T' x), hx_w⟩
        intro i
        fin_cases i
        · exact le_of_lt h0_pos
        · exact le_of_lt h1_pos
        · exact le_of_lt h2_pos
        · change 0 ≤ tetLam T' 3 x; rwa [hBary3_eq]
      · rw [(hSys_tets t ht).2.2.1]
        refine ⟨_, ⟨hw_mem ?_ (hTetLam_sum T' x), ?_⟩, hx_w⟩
        · intro i
          fin_cases i
          · exact le_of_lt h0_pos
          · exact le_of_lt h1_pos
          · exact le_of_lt h2_pos
          · change 0 ≤ tetLam T' 3 x; rw [hBary3_eq]; exact le_of_lt h3_pos
        · intro u hu
          rw [← hImg_idx'] at hu
          rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
          have hwi := hw_at i
          dsimp only at hwi
          rw [hwi]
          fin_cases i
          · exact h0_pos
          · exact h1_pos
          · exact h2_pos
          · change 0 < tetLam T' 3 x; rwa [hBary3_eq]

    have hOppSign : ∀ a b c₀ : Fin K₁.n, a ≠ b → a ≠ c₀ → b ≠ c₀ → f = {a, b, c₀} →
        let n_f := crossR3 (K₁.pos b - K₁.pos a) (K₁.pos c₀ - K₁.pos a)
        n_f ≠ 0 ∧
        ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets, t₁ ≠ t₂ →
          f ⊆ tetFinset t₁ → f ⊆ tetFinset t₂ →
          ∀ d₁ ∈ tetFinset t₁ \ f, ∀ d₂ ∈ tetFinset t₂ \ f,
            inner ℝ n_f (K₁.pos d₁ - K₁.pos a) * inner ℝ n_f (K₁.pos d₂ - K₁.pos a) < 0 := by
      intro a b c₀ hab hac hbc hf_eq n_f
      obtain ⟨hnf_ne, hnf_pos, _, _, hTetP⟩ := hOrdProps a b c₀ hab hac hbc hf_eq
      refine ⟨hnf_ne, fun t₁ ht₁ t₂ ht₂ hne hf₁ hf₂ d₁ hd₁ d₂ hd₂ => ?_⟩
      let A := K₁.pos a
      let B := K₁.pos b
      let C₀ := K₁.pos c₀
      let p_star := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C₀
      obtain ⟨hκ₁_ne, _, δ₁, hδ₁, hB₁⟩ := hTetP t₁ ht₁ hf₁ d₁ hd₁
      obtain ⟨hκ₂_ne, _, δ₂, hδ₂, hB₂⟩ := hTetP t₂ ht₂ hf₂ d₂ hd₂
      let κ₁ := inner ℝ n_f (K₁.pos d₁ - A)
      let κ₂ := inner ℝ n_f (K₁.pos d₂ - A)
      by_contra hnot_lt
      have hge : 0 ≤ κ₁ * κ₂ := not_lt.mp hnot_lt
      have hpos_prod : 0 < κ₁ * κ₂ :=
        lt_of_le_of_ne hge (Ne.symm (mul_ne_zero hκ₁_ne hκ₂_ne))
      let s : ℝ := if 0 < κ₁ then 1 else -1
      have hs_κ₁ : 0 < s / κ₁ := by
        dsimp only [s]
        split_ifs with h1
        · exact div_pos one_pos h1
        · have hneg : κ₁ < 0 := lt_of_le_of_ne (not_lt.mp h1) hκ₁_ne
          exact div_pos_of_neg_of_neg (by norm_num) hneg
      have hs_κ₂ : 0 < s / κ₂ := by
        dsimp only [s]
        split_ifs with h1
        · have h2 : 0 < κ₂ := by nlinarith
          exact div_pos one_pos h2
        · have h1_neg : κ₁ < 0 := lt_of_le_of_ne (not_lt.mp h1) hκ₁_ne
          have h2_neg : κ₂ < 0 := by nlinarith
          exact div_pos_of_neg_of_neg (by norm_num) h2_neg
      have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
      let δ := min δ₁ δ₂
      have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
      have hden_pos : 0 < 2 * (‖n_f‖ + 1) := by linarith [norm_nonneg n_f]
      let ε := δ / (2 * (‖n_f‖ + 1))
      have hε_pos : 0 < ε := div_pos hδ_pos hden_pos
      let x_ε := p_star + (s * ε) • n_f
      have hdist_lt : dist x_ε p_star < δ := by
        rw [dist_eq_norm, show x_ε - p_star = (s * ε) • n_f by dsimp [x_ε]; abel,
          norm_smul, Real.norm_eq_abs, abs_mul, hs_abs, one_mul, abs_of_pos hε_pos]
        dsimp only [ε]
        have hlt1 : ‖n_f‖ < 2 * (‖n_f‖ + 1) := by linarith [norm_nonneg n_f]
        calc δ / (2 * (‖n_f‖ + 1)) * ‖n_f‖
            = δ * (‖n_f‖ / (2 * (‖n_f‖ + 1))) := by ring
          _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden_pos).mpr hlt1) hδ_pos
          _ = δ := mul_one δ
      have hp_orth : inner ℝ n_f (p_star - A) = 0 := by
        have hp_sub : p_star - A = (1 / 3 : ℝ) • (B - A) + (1 / 3 : ℝ) • (C₀ - A) := by
          dsimp only [p_star]; module
        rw [hp_sub, inner_add_right, inner_smul_right, inner_smul_right]
        have h1 : inner ℝ n_f (B - A) = 0 := by
          dsimp only [n_f]; rw [hInner_cross_left]; unfold det3Vec; ring
        have h2 : inner ℝ n_f (C₀ - A) = 0 := by
          dsimp only [n_f]; rw [hInner_cross_left]; unfold det3Vec; ring
        rw [h1, h2]; ring
      have hx_inner : inner ℝ n_f (x_ε - A) = s * ε * inner ℝ n_f n_f := by
        rw [show x_ε - A = (p_star - A) + (s * ε) • n_f by dsimp [x_ε]; abel,
          inner_add_right, hp_orth, zero_add, inner_smul_right]
      have hq₁ : 0 < inner ℝ n_f (x_ε - A) / κ₁ := by
        rw [hx_inner, show s * ε * inner ℝ n_f n_f / κ₁ =
          ε * inner ℝ n_f n_f * (s / κ₁) by ring]
        exact mul_pos (mul_pos hε_pos hnf_pos) hs_κ₁
      have hq₂ : 0 < inner ℝ n_f (x_ε - A) / κ₂ := by
        rw [hx_inner, show s * ε * inner ℝ n_f n_f / κ₂ =
          ε * inner ℝ n_f n_f * (s / κ₂) by ring]
        exact mul_pos (mul_pos hε_pos hnf_pos) hs_κ₂
      have hin₁ : x_ε ∈ interior (polyCellSet (tetCell (tetOf t₁))) :=
        (hB₁ x_ε (lt_of_lt_of_le hdist_lt (min_le_left _ _))).2 hq₁
      have hin₂ : x_ε ∈ polyCellSet (tetCell (tetOf t₂)) :=
        interior_subset ((hB₂ x_ε (lt_of_lt_of_le hdist_lt (min_le_right _ _))).2 hq₂)
      exact Set.disjoint_left.mp ((hTetInter_hull t₁ ht₁ t₂ ht₂).2 hne).2 hin₁ hin₂

    obtain ⟨a, b, c₀, hab, hac, hbc, hf_eq⟩ := Finset.card_eq_three.mp hf_card
    obtain ⟨hnf_ne, hnf_pos, hp_mem, hUniqD, hTetP⟩ := hOrdProps a b c₀ hab hac hbc hf_eq
    let A := K₁.pos a
    let B := K₁.pos b
    let C₀ := K₁.pos c₀
    let n_f := crossR3 (B - A) (C₀ - A)
    let p_star := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C₀
    have hp_orth : inner ℝ n_f (p_star - A) = 0 := by
      have hp_sub : p_star - A = (1 / 3 : ℝ) • (B - A) + (1 / 3 : ℝ) • (C₀ - A) := by
        dsimp only [p_star]; module
      rw [hp_sub, inner_add_right, inner_smul_right, inner_smul_right]
      have h1 : inner ℝ n_f (B - A) = 0 := by
        dsimp only [n_f]; rw [hInner_cross_left]; unfold det3Vec; ring
      have h2 : inner ℝ n_f (C₀ - A) = 0 := by
        dsimp only [n_f]; rw [hInner_cross_left]; unfold det3Vec; ring
      rw [h1, h2]; ring

    refine ⟨hStarClose, hOppSign, ?_⟩
    by_cases hHasOther : ∃ t' ∈ starTets, t' ≠ t₀ ∧ f ⊆ tetFinset t'
    · right
      rcases hHasOther with ⟨t', ht'_star, ht'_ne, hf_sub'⟩
      have ht' : t' ∈ K₁.tets := hstar_sub_tets t' ht'_star
      obtain ⟨d₀, hd₀_mem, _⟩ := hUniqD t₀ ht₀ hf_sub₀
      obtain ⟨d', hd'_mem, _⟩ := hUniqD t' ht' hf_sub'
      have hκ_opp : inner ℝ n_f (K₁.pos d₀ - A) * inner ℝ n_f (K₁.pos d' - A) < 0 :=
        (hOppSign a b c₀ hab hac hbc hf_eq).2 t₀ ht₀ t' ht' ht'_ne.symm hf_sub₀ hf_sub'
          d₀ hd₀_mem d' hd'_mem
      have hAtMostTwo : ∀ t ∈ starTets, f ⊆ tetFinset t → t = t₀ ∨ t = t' := by
        intro t ht_star hf_t
        by_contra hneither
        have hne₀ : t ≠ t₀ := fun h => hneither (Or.inl h)
        have hne' : t ≠ t' := fun h => hneither (Or.inr h)
        have ht_k : t ∈ K₁.tets := hstar_sub_tets t ht_star
        obtain ⟨d_t, hdt_mem, _⟩ := hUniqD t ht_k hf_t
        have h1 := (hOppSign a b c₀ hab hac hbc hf_eq).2 t ht_k t₀ ht₀ hne₀
          hf_t hf_sub₀ d_t hdt_mem d₀ hd₀_mem
        have h2 := (hOppSign a b c₀ hab hac hbc hf_eq).2 t ht_k t' ht' hne'
          hf_t hf_sub' d_t hdt_mem d' hd'_mem
        nlinarith [sq_nonneg (inner ℝ n_f (K₁.pos d_t - A))]
      obtain ⟨_, _, δ₀, hδ₀, hB₀⟩ := hTetP t₀ ht₀ hf_sub₀ d₀ hd₀_mem
      obtain ⟨_, _, δ', hδ', hB'⟩ := hTetP t' ht' hf_sub' d' hd'_mem
      let δ := min δ₀ δ'
      have hδ_pos : 0 < δ := lt_min hδ₀ hδ'
      have hBall_W : Metric.ball p_star δ ⊆ W_core := by
        intro x hx
        by_cases h0_ge : 0 ≤ inner ℝ n_f (x - A) / inner ℝ n_f (K₁.pos d₀ - A)
        · exact hSub_Wcore t₀ ht₀
            ((hB₀ x (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _)))).1 h0_ge)
        · have h0_lt : inner ℝ n_f (x - A) / inner ℝ n_f (K₁.pos d₀ - A) < 0 := not_le.mp h0_ge
          have h'_gt : 0 < inner ℝ n_f (x - A) / inner ℝ n_f (K₁.pos d' - A) := by
            let v := inner ℝ n_f (x - A)
            let k₀ := inner ℝ n_f (K₁.pos d₀ - A)
            let k' := inner ℝ n_f (K₁.pos d' - A)
            have hv_ne : v ≠ 0 := by
              intro hv0; change v / k₀ < 0 at h0_lt; rw [hv0, zero_div] at h0_lt; linarith
            have hv_sq : 0 < v ^ 2 := sq_pos_of_ne_zero hv_ne
            have hprod_neg : (v / k₀) * (v / k') < 0 := by
              rw [div_mul_div_comm, ← sq]
              exact div_neg_of_pos_of_neg hv_sq hκ_opp
            nlinarith
          exact hSub_Wcore t' ht'
            (interior_subset ((hB' x (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)))).2 h'_gt))
      have hp_intW : p_star ∈ interior W_core :=
        mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨δ, hδ_pos, hBall_W⟩)
      rw [hInt_Wcore] at hp_intW
      exact ⟨t', ht'_star, ht'_ne, hf_sub', hAtMostTwo, p_star, hp_mem, hp_intW.2⟩
    · left
      have hOnly_t₀_star : ∀ t ∈ starTets, f ⊆ tetFinset t → t = t₀ := by
        intro t ht_star hf_t
        by_contra hne
        exact hHasOther ⟨t, ht_star, hne, hf_t⟩
      have hOnly_t₀_all : ∀ t ∈ K₁.tets, f ⊆ tetFinset t → t = t₀ :=
        fun t ht hf_t => hOnly_t₀_star t (hStarClose t ht hf_t) hf_t
      have hp_not_intW : p_star ∉ interior W_core := by
        intro hp_intW
        obtain ⟨δ_W, hδ_W_pos, hBall_W⟩ :=
          Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_intW)
        let S_other := K₁.tets.toFinset.filter (fun t => t ≠ t₀)
        let C_other : Set R3 := ⋃ t ∈ S_other, polyCellSet (tetCell (tetOf t))
        have hClosed_other : IsClosed C_other := by
          refine S_other.finite_toSet.isClosed_biUnion fun t _ht_s => ?_
          have hPoly_eq : polyCellSet (tetCell (tetOf t)) =
              ⋂ p : R3 × ℝ, ⋂ (_ : p ∈ tetCell (tetOf t)), {x : R3 | inner ℝ p.1 x ≤ p.2} := by
            ext x; simp [polyCellSet]
          rw [hPoly_eq]
          exact isClosed_iInter fun p => isClosed_iInter fun _ =>
            isClosed_le (continuous_const.inner continuous_id) continuous_const
        have hp_not_other : p_star ∉ C_other := by
          intro hp_in
          rcases Set.mem_iUnion₂.mp hp_in with ⟨t, ht_s, hp_t⟩
          have ht_k : t ∈ K₁.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht_s).1
          have ht_ne : t ≠ t₀ := (Finset.mem_filter.mp ht_s).2
          let w_p : Fin K₁.n → ℝ := fun u => if u ∈ f then 1 / 3 else 0
          have hwp_s : w_p ∈ simplexCarrier K₁.n (tetFinset t₀) := by
            refine ⟨fun u => by dsimp [w_p]; split_ifs <;> norm_num, ?_, ?_⟩
            · dsimp only [w_p]
              rw [← Finset.sum_filter, show (Finset.univ : Finset (Fin K₁.n)).filter (· ∈ f) = f by
                ext u; simp, Finset.sum_const, hf_card]
              norm_num
            · intro u hu
              have huf : u ∉ f := fun h => hu (hf_sub₀ h)
              simp [w_p, huf]
          have hwp_geom : K₁.geomMap w_p = p_star := by
            unfold CombMan3.geomMap
            have hz : ∀ u ∈ (Finset.univ : Finset (Fin K₁.n)), u ∉ f → w_p u • K₁.pos u = 0 := by
              intro u _ huf; simp [w_p, huf]
            rw [← Finset.sum_subset (Finset.subset_univ f) hz]
            have hval : ∀ u ∈ f, w_p u • K₁.pos u = (1 / 3 : ℝ) • K₁.pos u := by
              intro u hu; simp [w_p, hu]
            rw [Finset.sum_congr rfl hval, hf_eq,
              Finset.sum_insert (by simp [hab, hac]),
              Finset.sum_insert (by simp [hbc]),
              Finset.sum_singleton]
            dsimp only [p_star, A, B, C₀]
            abel
          rw [(hSys_tets t ht_k).2.1] at hp_t
          rcases hp_t with ⟨w_t, hwt_s, hwt_geom⟩
          have hw_eq : w_t = w_p :=
            hInj_geom ⟨t, ht_k, hwt_s⟩ ⟨t₀, ht₀, hwp_s⟩ (hwt_geom.trans hwp_geom.symm)
          have hf_sub_t : f ⊆ tetFinset t := by
            intro u hu
            by_contra hu_not
            have h0 : w_t u = 0 := hwt_s.2.2 u hu_not
            rw [hw_eq] at h0
            simp [w_p, hu] at h0
          exact ht_ne (hOnly_t₀_all t ht_k hf_sub_t)
        obtain ⟨δ_C, hδ_C_pos, hBall_C⟩ :=
          Metric.mem_nhds_iff.mp (hClosed_other.compl_mem_nhds hp_not_other)
        obtain ⟨d₀, hd₀_mem, _⟩ := hUniqD t₀ ht₀ hf_sub₀
        obtain ⟨hκ₀_ne, hNonneg_t₀, _, _, _⟩ := hTetP t₀ ht₀ hf_sub₀ d₀ hd₀_mem
        let κ₀ := inner ℝ n_f (K₁.pos d₀ - A)
        let s : ℝ := if 0 < κ₀ then -1 else 1
        have hs_neg : s / κ₀ < 0 := by
          dsimp only [s]
          split_ifs with hpos
          · exact div_neg_of_neg_of_pos (by norm_num) hpos
          · have hneg : κ₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hκ₀_ne
            exact div_neg_of_pos_of_neg one_pos hneg
        have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
        let δ := min δ_W δ_C
        have hδ_pos : 0 < δ := lt_min hδ_W_pos hδ_C_pos
        have hden_pos : 0 < 2 * (‖n_f‖ + 1) := by linarith [norm_nonneg n_f]
        let ε := δ / (2 * (‖n_f‖ + 1))
        have hε_pos : 0 < ε := div_pos hδ_pos hden_pos
        let q := p_star + (s * ε) • n_f
        have hdist_q : dist q p_star < δ := by
          rw [dist_eq_norm, show q - p_star = (s * ε) • n_f by dsimp [q]; abel,
            norm_smul, Real.norm_eq_abs, abs_mul, hs_abs, one_mul, abs_of_pos hε_pos]
          dsimp only [ε]
          have hlt1 : ‖n_f‖ < 2 * (‖n_f‖ + 1) := by linarith [norm_nonneg n_f]
          calc δ / (2 * (‖n_f‖ + 1)) * ‖n_f‖
              = δ * (‖n_f‖ / (2 * (‖n_f‖ + 1))) := by ring
            _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden_pos).mpr hlt1) hδ_pos
            _ = δ := mul_one δ
        have hq_W : q ∈ W_core := hBall_W (lt_of_lt_of_le hdist_q (min_le_left _ _))
        have hq_not_other : q ∉ C_other := hBall_C (lt_of_lt_of_le hdist_q (min_le_right _ _))
        rw [← hImg_geom] at hq_W
        rcases hq_W with ⟨w_q, ⟨t_q, ht_q, hw_q⟩, hq_eq⟩
        have hq_cell : q ∈ polyCellSet (tetCell (tetOf t_q)) := by
          rw [(hSys_tets t_q ht_q).2.1]
          exact ⟨w_q, hw_q, hq_eq⟩
        have htq_eq : t_q = t₀ := by
          by_contra hne
          apply hq_not_other
          exact Set.mem_iUnion₂.mpr ⟨t_q,
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht_q, hne⟩, hq_cell⟩
        rw [htq_eq] at hq_cell
        have hge := hNonneg_t₀ q hq_cell
        have hq_inner : inner ℝ n_f (q - A) = s * ε * inner ℝ n_f n_f := by
          rw [show q - A = (p_star - A) + (s * ε) • n_f by dsimp [q]; abel,
            inner_add_right, hp_orth, zero_add, inner_smul_right]
        have hlt : inner ℝ n_f (q - A) / κ₀ < 0 := by
          rw [hq_inner, show s * ε * inner ℝ n_f n_f / κ₀ =
            ε * inner ℝ n_f n_f * (s / κ₀) by ring]
          exact mul_neg_of_pos_of_neg (mul_pos hε_pos hnf_pos) hs_neg
        linarith
      obtain ⟨_, ⟨g_r, hg_r⟩, _⟩ := hTet_col t₀ ht₀
      have hf_in_Δ₀ : convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))) ⊆
          polyCellSet (tetCell (tetOf t₀)) := by
        obtain ⟨hHull₀, _, _, _⟩ := hSys_tets t₀ ht₀
        refine convexHull_min ?_ (by rw [hHull₀]; exact convex_convexHull ℝ _)
        rintro y ⟨u, hu, rfl⟩
        exact hSub_Δ t₀ ht₀ u (hf_sub₀ hu)
      have hA_Δ : A ∈ polyCellSet (tetCell (tetOf t₀)) :=
        hf_in_Δ₀ (subset_convexHull ℝ _ ⟨a, by rw [hf_eq]; simp, rfl⟩)
      have hB_Δ : B ∈ polyCellSet (tetCell (tetOf t₀)) :=
        hf_in_Δ₀ (subset_convexHull ℝ _ ⟨b, by rw [hf_eq]; simp, rfl⟩)
      have hC_Δ : C₀ ∈ polyCellSet (tetCell (tetOf t₀)) :=
        hf_in_Δ₀ (subset_convexHull ℝ _ ⟨c₀, by rw [hf_eq]; simp, rfl⟩)
      have hp_Δ : p_star ∈ polyCellSet (tetCell (tetOf t₀)) := hf_in_Δ₀ hp_mem
      have hBounds_Δ : ∀ y ∈ polyCellSet (tetCell (tetOf t₀)), r₁ ≤ g_r y ∧ g_r y ≤ r₂ := by
        intro y hy
        have hy_W : y ∈ W_core := hSub_Wcore t₀ ht₀ hy
        have hy_eq : plTorusDist (Φ_col y) = g_r y := hg_r hy
        rw [← hy_eq]
        exact ⟨hy_W.2.1, hy_W.2.2⟩
      have hp_W : p_star ∈ W_core := hSub_Wcore t₀ ht₀ hp_Δ
      have hp_bdry : g_r p_star = r₁ ∨ g_r p_star = r₂ := by
        have hnot_open : ¬ (r₁ < plTorusDist (Φ_col p_star) ∧ plTorusDist (Φ_col p_star) < r₂) := by
          intro hopen
          apply hp_not_intW
          rw [hInt_Wcore]
          exact ⟨hp_W, hopen⟩
        have hgp : plTorusDist (Φ_col p_star) = g_r p_star := hg_r hp_Δ
        rw [hgp] at hnot_open
        obtain ⟨hlo, hhi⟩ := hBounds_Δ p_star hp_Δ
        rcases lt_or_eq_of_le hlo with hlt1 | heq1
        · rcases lt_or_eq_of_le hhi with hlt2 | heq2
          · exact absurd ⟨hlt1, hlt2⟩ hnot_open
          · exact Or.inr heq2
        · exact Or.inl heq1.symm
      have hgr_avg : g_r p_star = (1 / 3 : ℝ) * (g_r A + g_r B + g_r C₀) := by
        have hdiff : g_r p_star - g_r A =
            (1 / 3 : ℝ) * (g_r B - g_r A) + (1 / 3 : ℝ) * (g_r C₀ - g_r A) := by
          rw [hAffDiff g_r p_star A,
            show p_star - A = (1 / 3 : ℝ) • (B - A) + (1 / 3 : ℝ) • (C₀ - A) by
              dsimp [p_star]; module,
            map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
            ← hAffDiff g_r B A, ← hAffDiff g_r C₀ A]
        linarith
      obtain ⟨hA_lo, hA_hi⟩ := hBounds_Δ A hA_Δ
      obtain ⟨hB_lo, hB_hi⟩ := hBounds_Δ B hB_Δ
      obtain ⟨hC_lo, hC_hi⟩ := hBounds_Δ C₀ hC_Δ
      dsimp only [A, B, C₀] at hA_lo hA_hi hB_lo hB_hi hC_lo hC_hi hgr_avg
      refine ⟨hOnly_t₀_star, ?_⟩
      rcases hp_bdry with hp_r₁ | hp_r₂
      · left
        have hConst : convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))) ⊆ {y : R3 | g_r y = r₁} := by
          refine convexHull_min ?_ (fun x hx y hy α β _ _ hαβ => by
            change g_r (α • x + β • y) = r₁
            change g_r x = r₁ at hx; change g_r y = r₁ at hy
            rw [hAffCombo2 g_r α β x y hαβ, hx, hy, smul_eq_mul, smul_eq_mul, ← add_mul, hαβ, one_mul])
          rintro y ⟨u, hu, rfl⟩
          change g_r (K₁.pos u) = r₁
          rw [hf_eq] at hu
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hu
          rcases hu with rfl | rfl | rfl <;> linarith
        intro y hy
        exact (hg_r (hf_in_Δ₀ hy)).trans (hConst hy)
      · right
        have hConst : convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))) ⊆ {y : R3 | g_r y = r₂} := by
          refine convexHull_min ?_ (fun x hx y hy α β _ _ hαβ => by
            change g_r (α • x + β • y) = r₂
            change g_r x = r₂ at hx; change g_r y = r₂ at hy
            rw [hAffCombo2 g_r α β x y hαβ, hx, hy, smul_eq_mul, smul_eq_mul, ← add_mul, hαβ, one_mul])
          rintro y ⟨u, hu, rfl⟩
          change g_r (K₁.pos u) = r₂
          rw [hf_eq] at hu
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hu
          rcases hu with rfl | rfl | rfl <;> linarith
        intro y hy
        exact (hg_r (hf_in_Δ₀ hy)).trans (hConst hy)

  
  
  
  have hLmax_lt_of_lt : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ},
      a₁ < a₂ → b₁ < b₂ → c₁ < c₂ →
      max (min a₁ b₁) c₁ < max (min a₂ b₂) c₂ := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ ha hb hc
    have hmin : min a₁ b₁ < min a₂ b₂ :=
      lt_min (lt_of_le_of_lt (min_le_left _ _) ha) (lt_of_le_of_lt (min_le_right _ _) hb)
    exact max_lt (lt_of_lt_of_le hmin (le_max_left _ _)) (lt_of_lt_of_le hc (le_max_right _ _))

  have hHull_insert_seg : ∀ (p : R3) (X : Set R3), X.Nonempty →
      ∀ y ∈ convexHull ℝ (insert p X), ∃ z ∈ convexHull ℝ X, y ∈ segment ℝ p z := by
    intro p X ⟨x₀, hx₀⟩ y hy
    let C := convexHull ℝ X
    have hC : Convex ℝ C := convex_convexHull ℝ X
    have hx₀_C : x₀ ∈ C := subset_convexHull ℝ X hx₀
    have hSub : convexHull ℝ (insert p X) ⊆ ({u : R3 | ∃ z ∈ C, u ∈ segment ℝ p z} : Set R3) := by
      refine convexHull_min ?_ ?_
      · rintro u (hu_eq | huX)
        · rw [hu_eq]; exact ⟨x₀, hx₀_C, left_mem_segment ℝ p x₀⟩
        · exact ⟨u, subset_convexHull ℝ X huX, right_mem_segment ℝ p u⟩
      · rintro y₁ ⟨z₁, hz₁, a₁, b₁, ha₁, hb₁, hab₁, rfl⟩
          y₂ ⟨z₂, hz₂, a₂, b₂, ha₂, hb₂, hab₂, rfl⟩ c₁ c₂ hc₁ hc₂ hc
        by_cases hs : c₁ * b₁ + c₂ * b₂ = 0
        · have hcb₁ : c₁ * b₁ = 0 := by nlinarith
          have hcb₂ : c₂ * b₂ = 0 := by nlinarith
          have hca : c₁ * a₁ + c₂ * a₂ = 1 := by nlinarith
          have hp_eq : c₁ • (a₁ • p + b₁ • z₁) + c₂ • (a₂ • p + b₂ • z₂) = p := by
            calc c₁ • (a₁ • p + b₁ • z₁) + c₂ • (a₂ • p + b₂ • z₂)
                = (c₁ * a₁ + c₂ * a₂) • p + (c₁ * b₁) • z₁ + (c₂ * b₂) • z₂ := by module
              _ = p := by rw [hca, hcb₁, hcb₂]; simp
          rw [hp_eq]
          exact ⟨z₁, hz₁, left_mem_segment ℝ p z₁⟩
        · have hs_pos : 0 < c₁ * b₁ + c₂ * b₂ :=
            lt_of_le_of_ne (by nlinarith) (Ne.symm hs)
          have hs_ne : c₁ * b₁ + c₂ * b₂ ≠ 0 := ne_of_gt hs_pos
          let s := c₁ * b₁ + c₂ * b₂
          let z := (c₁ * b₁ / s) • z₁ + (c₂ * b₂ / s) • z₂
          have hz : z ∈ C := hC hz₁ hz₂
            (div_nonneg (mul_nonneg hc₁ hb₁) (le_of_lt hs_pos))
            (div_nonneg (mul_nonneg hc₂ hb₂) (le_of_lt hs_pos))
            (by dsimp [s]; field_simp [hs_ne])
          refine ⟨z, hz, c₁ * a₁ + c₂ * a₂, s, by nlinarith, le_of_lt hs_pos, by dsimp [s]; nlinarith, ?_⟩
          dsimp only [z]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne]
          module
    exact hSub hy

  have hNodup_flatMap_of_disj : ∀ {α β : Type} (l : List α) (f : α → List β),
      l.Nodup →
      (∀ x ∈ l, (f x).Nodup) →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ f x → z ∈ f y → False) →
      (l.flatMap f).Nodup := by
    intro α β l f hl hfn hdisj
    induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.flatMap_cons, List.nodup_append]
      obtain ⟨ha_not_mem, htl_nodup⟩ := List.nodup_cons.mp hl
      refine ⟨hfn a (by simp),
        ih htl_nodup (fun x hx => hfn x (by simp [hx]))
          (fun x hx y hy hne => hdisj x (by simp [hx]) y (by simp [hy]) hne),
        ?_⟩
      intro z hz₁ w hw₂ hzw
      subst hzw
      rcases List.mem_flatMap.mp hw₂ with ⟨b, hb, hz_b⟩
      exact hdisj a (by simp) b (by simp [hb]) (fun h => ha_not_mem (h ▸ hb)) z hz₁ hz_b

  have hMem_bdryEdges : ∀ (L : List AnnTri3) (e : R3 × R3),
      e ∈ annBdryEdges L ↔ e ∈ annDirEdges L ∧ (e.2, e.1) ∉ annDirEdges L := by
    intro L e
    unfold annBdryEdges
    rw [List.mem_filter, @decide_eq_true_iff _ (Classical.propDecidable _)]

  have hFaceHull_iff : ∀ t ∈ K₁.tets, ∀ (m : Fin 4) (x : R3),
      x ∈ convexHull ℝ ((tetVtx (tetOf t)) '' ((Finset.univ.erase m : Finset (Fin 4)) : Set (Fin 4))) ↔
        x ∈ polyCellSet (tetCell (tetOf t)) ∧ tetLam (tetOf t) m x = 0 := by
    intro t ht m x
    rw [hSubHull_eq t ht (Finset.univ.erase m)]
    change (x ∈ polyCellSet (tetCell (tetOf t)) ∧
        ∀ k : Fin 4, k ∉ Finset.univ.erase m → tetLam (tetOf t) k x = 0) ↔ _
    constructor
    · rintro ⟨hx, hz⟩
      exact ⟨hx, hz m (by simp)⟩
    · rintro ⟨hx, hzm⟩
      refine ⟨hx, fun k hk => ?_⟩
      have hkm : k = m := by
        by_contra hne
        exact hk (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)
      rwa [hkm]

  have hFaceIdx_of_finset : ∀ t ∈ K₁.tets, ∀ f : Finset (Fin K₁.n),
      f.card = 3 → f ⊆ tetFinset t →
      ∃ m : Fin 4,
        idxOf t m ∈ tetFinset t \ f ∧
        (Finset.univ.erase m).image (idxOf t) = f ∧
        convexHull ℝ ((tetVtx (tetOf t)) '' ((Finset.univ.erase m : Finset (Fin 4)) : Set (Fin 4))) =
          convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))) := by
    intro t ht f hf_card hf_sub
    obtain ⟨_, _, hInj_idx, hCard_t⟩ := hTet_nondeg t ht
    have hCard_sdiff : (tetFinset t \ f).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hf_sub
      omega
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hCard_sdiff
    have hd_mem : d ∈ tetFinset t \ f := by rw [hd_eq]; exact Finset.mem_singleton_self d
    have hd_t : d ∈ tetFinset t := (Finset.mem_sdiff.mp hd_mem).1
    rw [← hIdx_img t] at hd_t
    rcases Finset.mem_image.mp hd_t with ⟨m, _, rfl⟩
    have hImg_f : (Finset.univ.erase m).image (idxOf t) = f := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro u hu
        rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
        have him : i ≠ m := (Finset.mem_erase.mp hi).1
        have hu_t : idxOf t i ∈ tetFinset t := by
          rw [← hIdx_img t]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        by_contra huf
        have hu_sd : idxOf t i ∈ tetFinset t \ f := Finset.mem_sdiff.mpr ⟨hu_t, huf⟩
        rw [hd_eq, Finset.mem_singleton] at hu_sd
        exact him (hInj_idx hu_sd)
      · rw [Finset.card_image_of_injective _ hInj_idx,
          Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin, hf_card]
    refine ⟨m, hd_mem, hImg_f, ?_⟩
    congr 1
    rw [← Finset.coe_image, ← Finset.coe_image, ← hImg_f, Finset.image_image, hVtx_eq_comp]

  have hTri_edges_ne : ∀ t₁ ∈ starTets, ∀ τ ∈ trisOf t₁,
      τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 := by
    intro t₁ ht₁_star τ hτ
    have hNoncol : ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) :=
      (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ
    refine ⟨?_, ?_, ?_⟩
    · intro h
      apply hNoncol
      have hset : ({τ.1, τ.2.1, τ.2.2} : Set R3) = {τ.1, τ.2.2} := by
        rw [← h]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset]; exact collinear_pair ℝ _ _
    · intro h
      apply hNoncol
      have hset : ({τ.1, τ.2.1, τ.2.2} : Set R3) = {τ.1, τ.2.1} := by
        rw [← h]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset]; exact collinear_pair ℝ _ _
    · intro h
      apply hNoncol
      have hset : ({τ.1, τ.2.1, τ.2.2} : Set R3) = {τ.1, τ.2.1} := by
        rw [h]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset]; exact collinear_pair ℝ _ _

  let inV0Of : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Fin 4 → Bool :=
    fun t i => @decide (idxOf t i ∈ V_S₁) (Classical.propDecidable _)

  have hT9_clean : ∀ t₁ ∈ starTets, ∀ e : R3 × R3,
      e ∈ annBdryEdges (trisOf t₁) ↔
      ∃ m : Fin 4,
        (∃ i ∈ Finset.univ.erase m, inV0Of t₁ i = true) ∧
        (∃ j ∈ Finset.univ.erase m, inV0Of t₁ j = false) ∧
        (let F_m := convexHull ℝ ((tetVtx (tetOf t₁)) '' ((Finset.univ.erase m : Finset (Fin 4)) : Set (Fin 4)))
         let V0_m := (Finset.univ.erase m).filter (fun i => inV0Of t₁ i = true)
         let V1_m := (Finset.univ.erase m).filter (fun j => inV0Of t₁ j = false)
         let ξ_Fm : R3 := ((V1_m.card : ℝ)⁻¹ • ∑ j ∈ V1_m, tetVtx (tetOf t₁) j) -
           ((V0_m.card : ℝ)⁻¹ • ∑ i ∈ V0_m, tetVtx (tetOf t₁) i)
         e.1 ≠ e.2 ∧
         segment ℝ e.1 e.2 ⊆ F_m ∧
         target_sgn * det3Vec (tetVtx (tetOf t₁) m - e.1) ξ_Fm (e.2 - e.1) < 0 ∧
         csus_sls_IsFaceSliceSeg F_m (ℓ_C_of t₁) (ℓ_A_of t₁) (ℓ_B_of t₁) (segment ℝ e.1 e.2)) := by
    intro t₁ ht₁_star e
    have hT9 := (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e
    rw [hT9]
    refine exists_congr fun m => ?_
    dsimp only [inV0Of, idxOf, tetVtx, tetOf, target_sgn, K₁, V_S₁]
    simp only [Finset.coe_image]
    convert Iff.rfl

  
  have hStarTet_roots : ∀ t₁ ∈ starTets,
      let L_max : R3 → ℝ := fun y => max (min (ℓ_A_of t₁ y) (ℓ_B_of t₁ y)) (ℓ_C_of t₁ y)
      let inV0 : Fin 4 → Bool := inV0Of t₁
      (∀ I : Finset (Fin 4),
        (∃ y ∈ convexHull ℝ ((tetVtx (tetOf t₁)) '' (I : Set (Fin 4))), L_max y = 0) →
        (∃ i ∈ I, inV0 i = true) ∧ (∃ j ∈ I, inV0 j = false)) ∧
      (∀ i j : Fin 4, ∀ p ∈ segment ℝ (tetVtx (tetOf t₁) i) (tetVtx (tetOf t₁) j),
        ∀ q ∈ segment ℝ (tetVtx (tetOf t₁) i) (tetVtx (tetOf t₁) j),
        L_max p = 0 → L_max q = 0 → p = q) ∧
      (∀ m₁ m₂ : Fin 4,
        ∀ p ∈ polyCellSet (tetCell (tetOf t₁)),
        ∀ q ∈ polyCellSet (tetCell (tetOf t₁)),
        p ≠ q → L_max p = 0 → L_max q = 0 →
        tetLam (tetOf t₁) m₁ p = 0 → tetLam (tetOf t₁) m₁ q = 0 →
        tetLam (tetOf t₁) m₂ p = 0 → tetLam (tetOf t₁) m₂ q = 0 →
        m₁ = m₂) := by
    intro t₁ ht₁_star L_max inV0
    have ht₁ : t₁ ∈ K₁.tets := hstar_sub_tets t₁ ht₁_star
    obtain ⟨_, _, _, _, hLC_vtx, hLB_neg, hSlopes, _⟩ := hSys_star t₁ ht₁_star
    have hUnmixed : ∀ I : Finset (Fin 4),
        (∃ y ∈ convexHull ℝ ((tetVtx (tetOf t₁)) '' (I : Set (Fin 4))), L_max y = 0) →
        (∃ i ∈ I, inV0 i = true) ∧ (∃ j ∈ I, inV0 j = false) := by
      intro I ⟨y, hy_hull, hy_zero⟩
      constructor
      · by_contra hno0
        have hall_false : ∀ i ∈ I, inV0 i = false := by
          intro i hi
          cases hb : inV0 i
          · rfl
          · exact absurd ⟨i, hi, hb⟩ hno0
        have hLC_half : y ∈ ({z : R3 | ℓ_C_of t₁ z = 1 / 2} : Set R3) := by
          refine convexHull_min ?_ (fun x₁ hx₁ x₂ hx₂ a b _ _ hab => by
            change ℓ_C_of t₁ (a • x₁ + b • x₂) = 1 / 2
            change ℓ_C_of t₁ x₁ = 1 / 2 at hx₁; change ℓ_C_of t₁ x₂ = 1 / 2 at hx₂
            rw [hAffCombo2 (ℓ_C_of t₁) a b x₁ x₂ hab, hx₁, hx₂, smul_eq_mul, smul_eq_mul]
            linarith) hy_hull
          rintro z ⟨i, hi, rfl⟩
          have h := hLC_vtx i
          dsimp only at h
          split_ifs at h with htrue
          · have hf_i : inV0 i = true := htrue
            rw [hall_false i hi] at hf_i; cases hf_i
          · exact h
        change ℓ_C_of t₁ y = 1 / 2 at hLC_half
        have hle : (1 / 2 : ℝ) ≤ L_max y := by
          dsimp only [L_max]; rw [← hLC_half]; exact le_max_right _ _
        linarith
      · by_contra hno1
        have hall_true : ∀ i ∈ I, inV0 i = true := by
          intro i hi
          cases hb : inV0 i
          · exact absurd ⟨i, hi, hb⟩ hno1
          · rfl
        have hNeg_combo : ∀ {a b u v : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → u < 0 → v < 0 →
            a * u + b * v < 0 := by
          intro a b u v ha hb hab hu hv
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            rw [hb1]; linarith
          · have h1 := mul_neg_of_pos_of_neg ha_pos hu
            have h2 := mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hv)
            linarith
        have hNeg : y ∈ ({z : R3 | ℓ_B_of t₁ z < 0 ∧ ℓ_C_of t₁ z < 0} : Set R3) := by
          refine convexHull_min ?_ (fun x₁ hx₁ x₂ hx₂ a b ha hb hab => ?_) hy_hull
          · rintro z ⟨i, hi, rfl⟩
            have ht := hall_true i hi
            have hB : ℓ_B_of t₁ (tetVtx (tetOf t₁) i) < 0 := hLB_neg i ht
            have hC := hLC_vtx i
            dsimp only at hC
            split_ifs at hC with htrue
            · have hC' : ℓ_C_of t₁ (tetVtx (tetOf t₁) i) = -(1 / 2 : ℝ) := hC
              change ℓ_B_of t₁ (tetVtx (tetOf t₁) i) < 0 ∧ ℓ_C_of t₁ (tetVtx (tetOf t₁) i) < 0
              exact ⟨hB, by linarith⟩
            · exact absurd ht htrue
          · change ℓ_B_of t₁ (a • x₁ + b • x₂) < 0 ∧ ℓ_C_of t₁ (a • x₁ + b • x₂) < 0
            change ℓ_B_of t₁ x₁ < 0 ∧ ℓ_C_of t₁ x₁ < 0 at hx₁
            change ℓ_B_of t₁ x₂ < 0 ∧ ℓ_C_of t₁ x₂ < 0 at hx₂
            refine ⟨?_, ?_⟩
            · rw [hAffCombo2 (ℓ_B_of t₁) a b x₁ x₂ hab, smul_eq_mul, smul_eq_mul]
              exact hNeg_combo ha hb hab hx₁.1 hx₂.1
            · rw [hAffCombo2 (ℓ_C_of t₁) a b x₁ x₂ hab, smul_eq_mul, smul_eq_mul]
              exact hNeg_combo ha hb hab hx₁.2 hx₂.2
        have hlt : L_max y < 0 :=
          max_lt (lt_of_le_of_lt (min_le_right _ _) hNeg.1) hNeg.2
        linarith
    have hEdge_mixed : ∀ i j : Fin 4, inV0 i = true → inV0 j = false →
        ∀ p ∈ segment ℝ (tetVtx (tetOf t₁) i) (tetVtx (tetOf t₁) j),
        ∀ q ∈ segment ℝ (tetVtx (tetOf t₁) i) (tetVtx (tetOf t₁) j),
        L_max p = 0 → L_max q = 0 → p = q := by
      intro i j hi hj p hp q hq hLp hLq
      rcases hp with ⟨a₁, b₁, _, _, hab₁, rfl⟩
      rcases hq with ⟨a₂, b₂, _, _, hab₂, rfl⟩
      obtain ⟨hsC, hsA, hsB⟩ := hSlopes i j hi hj
      let U := tetVtx (tetOf t₁) i
      let V := tetVtx (tetOf t₁) j
      have hdA : 0 < ℓ_A_of t₁ V - ℓ_A_of t₁ U := by
        have h : (3 / 10 : ℝ) ≤ ℓ_A_of t₁ V - ℓ_A_of t₁ U := hsA
        linarith
      have hdB : 0 < ℓ_B_of t₁ V - ℓ_B_of t₁ U := by
        have h : (3 / 10 : ℝ) ≤ ℓ_B_of t₁ V - ℓ_B_of t₁ U := hsB
        linarith
      have hdC : 0 < ℓ_C_of t₁ V - ℓ_C_of t₁ U := by
        have h : (3 / 10 : ℝ) ≤ ℓ_C_of t₁ V - ℓ_C_of t₁ U := hsC
        linarith
      have hEval : ∀ (g : R3 →ᵃ[ℝ] ℝ) (a b : ℝ), a + b = 1 →
          g (a • U + b • V) = g U + b * (g V - g U) := by
        intro g a b hab
        rw [hAffCombo2 g a b U V hab, smul_eq_mul, smul_eq_mul, show a = 1 - b by linarith]
        ring
      have hb_eq : b₁ = b₂ := by
        rcases lt_trichotomy b₁ b₂ with hlt | heq | hgt
        · have hltL : L_max (a₁ • U + b₁ • V) < L_max (a₂ • U + b₂ • V) := by
            apply hLmax_lt_of_lt
            · rw [hEval (ℓ_A_of t₁) a₁ b₁ hab₁, hEval (ℓ_A_of t₁) a₂ b₂ hab₂]
              linarith [mul_lt_mul_of_pos_right hlt hdA]
            · rw [hEval (ℓ_B_of t₁) a₁ b₁ hab₁, hEval (ℓ_B_of t₁) a₂ b₂ hab₂]
              linarith [mul_lt_mul_of_pos_right hlt hdB]
            · rw [hEval (ℓ_C_of t₁) a₁ b₁ hab₁, hEval (ℓ_C_of t₁) a₂ b₂ hab₂]
              linarith [mul_lt_mul_of_pos_right hlt hdC]
          linarith
        · exact heq
        · have hltL : L_max (a₂ • U + b₂ • V) < L_max (a₁ • U + b₁ • V) := by
            apply hLmax_lt_of_lt
            · rw [hEval (ℓ_A_of t₁) a₂ b₂ hab₂, hEval (ℓ_A_of t₁) a₁ b₁ hab₁]
              linarith [mul_lt_mul_of_pos_right hgt hdA]
            · rw [hEval (ℓ_B_of t₁) a₂ b₂ hab₂, hEval (ℓ_B_of t₁) a₁ b₁ hab₁]
              linarith [mul_lt_mul_of_pos_right hgt hdB]
            · rw [hEval (ℓ_C_of t₁) a₂ b₂ hab₂, hEval (ℓ_C_of t₁) a₁ b₁ hab₁]
              linarith [mul_lt_mul_of_pos_right hgt hdC]
          linarith
      have ha_eq : a₁ = a₂ := by linarith
      rw [ha_eq, hb_eq]
    have hEdge_uniq : ∀ i j : Fin 4,
        ∀ p ∈ segment ℝ (tetVtx (tetOf t₁) i) (tetVtx (tetOf t₁) j),
        ∀ q ∈ segment ℝ (tetVtx (tetOf t₁) i) (tetVtx (tetOf t₁) j),
        L_max p = 0 → L_max q = 0 → p = q := by
      intro i j p hp q hq hLp hLq
      have hp_hull : p ∈ convexHull ℝ ((tetVtx (tetOf t₁)) '' (({i, j} : Finset (Fin 4)) : Set (Fin 4))) := by
        rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
          convexHull_pair]
        exact hp
      obtain ⟨⟨i₀, hi₀_mem, hi₀⟩, ⟨j₀, hj₀_mem, hj₀⟩⟩ := hUnmixed {i, j} ⟨p, hp_hull, hLp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi₀_mem hj₀_mem
      rcases hi₀_mem with rfl | rfl <;> rcases hj₀_mem with rfl | rfl
      · rw [hi₀] at hj₀; cases hj₀
      · exact hEdge_mixed i₀ j₀ hi₀ hj₀ p hp q hq hLp hLq
      · rw [segment_symm] at hp hq
        exact hEdge_mixed i₀ j₀ hi₀ hj₀ p hp q hq hLp hLq
      · rw [hi₀] at hj₀; cases hj₀
    refine ⟨hUnmixed, hEdge_uniq, fun m₁ m₂ p hp q hq hpq hLp hLq hm₁p hm₁q hm₂p hm₂q => ?_⟩
    by_contra hne
    let I₂ : Finset (Fin 4) := (Finset.univ.erase m₁).erase m₂
    have hCard_I₂ : I₂.card = 2 := by
      dsimp only [I₂]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ m₂⟩),
        Finset.card_erase_of_mem (Finset.mem_univ m₁), Finset.card_fin]
    obtain ⟨i, j, _, hI₂_eq⟩ := Finset.card_eq_two.mp hCard_I₂
    have hp_I₂ : p ∈ convexHull ℝ ((tetVtx (tetOf t₁)) '' (I₂ : Set (Fin 4))) := by
      rw [hSubHull_eq t₁ ht₁ I₂]
      refine ⟨hp, fun k hk => ?_⟩
      by_cases hkm₁ : k = m₁
      · rwa [hkm₁]
      · have hkm₂ : k = m₂ := by
          by_contra hkm₂
          exact hk (Finset.mem_erase.mpr ⟨hkm₂, Finset.mem_erase.mpr ⟨hkm₁, Finset.mem_univ k⟩⟩)
        rwa [hkm₂]
    have hq_I₂ : q ∈ convexHull ℝ ((tetVtx (tetOf t₁)) '' (I₂ : Set (Fin 4))) := by
      rw [hSubHull_eq t₁ ht₁ I₂]
      refine ⟨hq, fun k hk => ?_⟩
      by_cases hkm₁ : k = m₁
      · rwa [hkm₁]
      · have hkm₂ : k = m₂ := by
          by_contra hkm₂
          exact hk (Finset.mem_erase.mpr ⟨hkm₂, Finset.mem_erase.mpr ⟨hkm₁, Finset.mem_univ k⟩⟩)
        rwa [hkm₂]
    rw [hI₂_eq, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, convexHull_pair] at hp_I₂ hq_I₂
    exact hpq (hEdge_uniq i j p hp_I₂ q hq_I₂ hLp hLq)

  have hShared_edge_face : ∀ t₁ ∈ starTets, ∀ t₂ ∈ starTets, t₁ ≠ t₂ →
      ∀ p ∈ polyCellSet (tetCell (tetOf t₁)) ∩ polyCellSet (tetCell (tetOf t₂)),
      ∀ q ∈ polyCellSet (tetCell (tetOf t₁)) ∩ polyCellSet (tetCell (tetOf t₂)),
      p ≠ q →
      max (min (ℓ_A_of t₁ p) (ℓ_B_of t₁ p)) (ℓ_C_of t₁ p) = 0 →
      max (min (ℓ_A_of t₁ q) (ℓ_B_of t₁ q)) (ℓ_C_of t₁ q) = 0 →
      (tetFinset t₁ ∩ tetFinset t₂).card = 3 := by
    intro t₁ ht₁_star t₂ ht₂_star hne p hp q hq hpq hLp hLq
    have ht₁ : t₁ ∈ K₁.tets := hstar_sub_tets t₁ ht₁_star
    have ht₂ : t₂ ∈ K₁.tets := hstar_sub_tets t₂ ht₂_star
    obtain ⟨_, _, hInj₁, _⟩ := hTet_nondeg t₁ ht₁
    obtain ⟨hInter_eq, hInter_ne⟩ := hTetInter_hull t₁ ht₁ t₂ ht₂
    obtain ⟨hCard_le, _⟩ := hInter_ne hne
    let I₁ : Finset (Fin 4) := Finset.univ.filter (fun i => idxOf t₁ i ∈ tetFinset t₂)
    have hI₁_img : I₁.image (idxOf t₁) = tetFinset t₁ ∩ tetFinset t₂ := by
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, I₁]
      constructor
      · rintro ⟨i, hi₂, rfl⟩
        exact ⟨by rw [← hIdx_img t₁]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _), hi₂⟩
      · rintro ⟨hu₁, hu₂⟩
        rw [← hIdx_img t₁] at hu₁
        rcases Finset.mem_image.mp hu₁ with ⟨i, _, rfl⟩
        exact ⟨i, hu₂, rfl⟩
    have hCard_I₁ : I₁.card = (tetFinset t₁ ∩ tetFinset t₂).card := by
      rw [← hI₁_img, Finset.card_image_of_injective _ hInj₁]
    have hSet_eq : (tetVtx (tetOf t₁)) '' (I₁ : Set (Fin 4)) =
        K₁.pos '' ((tetFinset t₁ ∩ tetFinset t₂ : Finset (Fin K₁.n)) : Set (Fin K₁.n)) := by
      rw [← Finset.coe_image, ← Finset.coe_image, ← hI₁_img, Finset.image_image, hVtx_eq_comp]
    have hp_hull : p ∈ convexHull ℝ ((tetVtx (tetOf t₁)) '' (I₁ : Set (Fin 4))) := by
      rw [hSet_eq, ← hInter_eq]; exact hp
    have hq_hull : q ∈ convexHull ℝ ((tetVtx (tetOf t₁)) '' (I₁ : Set (Fin 4))) := by
      rw [hSet_eq, ← hInter_eq]; exact hq
    by_contra hnot3
    have hle2 : I₁.card ≤ 2 := by omega
    interval_cases hcard : I₁.card
    · rw [Finset.card_eq_zero.mp hcard] at hp_hull
      simp at hp_hull
    · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hcard
      rw [hi_eq, Finset.coe_singleton, Set.image_singleton, convexHull_singleton] at hp_hull hq_hull
      exact hpq (hp_hull.trans hq_hull.symm)
    · obtain ⟨i, j, _, hij_eq⟩ := Finset.card_eq_two.mp hcard
      rw [hij_eq, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
        Set.image_singleton, convexHull_pair] at hp_hull hq_hull
      exact hpq ((hStarTet_roots t₁ ht₁_star).2.1 i j p hp_hull q hq_hull hLp hLq)

  have hIntraTet_noncancel : ∀ t₁ ∈ starTets, ∀ τ ∈ trisOf t₁, ∀ m : Fin 4,
      segment ℝ τ.2.1 τ.2.2 ⊆
        convexHull ℝ ((tetVtx (tetOf t₁)) '' ((Finset.univ.erase m : Finset (Fin 4)) : Set (Fin 4))) →
      (τ.2.1, τ.2.2) ∈ annBdryEdges (trisOf t₁) := by
    intro t₁ ht₁_star τ hτ m hSeg_Fm
    have ht₁ : t₁ ∈ K₁.tets := hstar_sub_tets t₁ ht₁_star
    obtain ⟨hPos₁, _, _, _⟩ := hTet_nondeg t₁ ht₁
    have hDet₁_ne : tetDet (tetOf t₁) ≠ 0 := ne_of_gt hPos₁
    let L_max : R3 → ℝ := fun y => max (min (ℓ_A_of t₁ y) (ℓ_B_of t₁ y)) (ℓ_C_of t₁ y)
    let inV0 : Fin 4 → Bool := inV0Of t₁
    have hSlopes := (hSys_star t₁ ht₁_star).2.2.2.2.2.2.1
    have hT5 := (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hCarr := (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hT7 := (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let a := τ.2.1
    let b := τ.2.2
    have hDir : (a, b) ∈ annDirEdges (trisOf t₁) :=
      List.mem_flatMap.mpr ⟨τ, hτ, by simp [a, b]⟩
    rw [hMem_bdryEdges]
    refine ⟨hDir, fun hRev => ?_⟩
    have hab_ne : a ≠ b := (hTri_edges_ne t₁ ht₁_star τ hτ).2.1
    have ha_Fm := hSeg_Fm (left_mem_segment ℝ a b)
    have hb_Fm := hSeg_Fm (right_mem_segment ℝ a b)
    have ha_lam : tetLam (tetOf t₁) m a = 0 := ((hFaceHull_iff t₁ ht₁ m a).mp ha_Fm).2
    have hb_lam : tetLam (tetOf t₁) m b = 0 := ((hFaceHull_iff t₁ ht₁ m b).mp hb_Fm).2
    have hLmax_tri : ∀ τ₀ ∈ trisOf t₁, ∀ y ∈ annTriSet τ₀, L_max y = 0 := by
      intro τ₀ hτ₀ y hy
      have hy_c : y ∈ annSurfCarrier (trisOf t₁) := ⟨τ₀, hτ₀, hy⟩
      rw [hCarr] at hy_c
      exact hy_c.2
    have hLa : L_max a = 0 := hLmax_tri τ hτ a (subset_convexHull ℝ _ (by simp [a]))
    have hLb : L_max b = 0 := hLmax_tri τ hτ b (subset_convexHull ℝ _ (by simp [b]))
    rcases List.mem_flatMap.mp hRev with ⟨τ', hτ', hEdge'⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hEdge'
    have hα_pos : 0 < tetLam (tetOf t₁) m τ.1 :=
      (hDelta_iff t₁ ht₁ τ.1).2.mp (hT7 τ hτ).1 m
    have hα'_pos : 0 < tetLam (tetOf t₁) m τ'.1 :=
      (hDelta_iff t₁ ht₁ τ'.1).2.mp (hT7 τ' hτ').1 m
    have hτ'_2 : τ'.2.1 = b ∧ τ'.2.2 = a := by
      rcases hEdge' with h1 | h2 | h3
      · have hb_eq : b = τ'.1 := (Prod.mk.inj h1).1
        rw [← hb_eq, hb_lam] at hα'_pos; linarith
      · exact ⟨(Prod.mk.inj h2).1.symm, (Prod.mk.inj h2).2.symm⟩
      · have ha_eq : a = τ'.1 := (Prod.mk.inj h3).2
        rw [← ha_eq, ha_lam] at hα'_pos; linarith
    have hApex_ne : τ.1 ≠ τ'.1 := by
      intro hEq
      have hd1 := (hT7 τ hτ).2.2.2.2
      have hd2 := (hT7 τ' hτ').2.2.2.2
      rw [hτ'_2.1, hτ'_2.2, ← hEq] at hd2
      have hanti : ∀ ξ : R3, det3Vec (b - τ.1) ξ (a - τ.1) = -det3Vec (a - τ.1) ξ (b - τ.1) := by
        intro ξ; unfold det3Vec; ring
      rw [hanti] at hd2
      linarith
    obtain ⟨⟨i₀, hi₀_er, hi₀⟩, ⟨j₀, hj₀_er, hj₀⟩⟩ :=
      (hStarTet_roots t₁ ht₁_star).1 (Finset.univ.erase m) ⟨a, ha_Fm, hLa⟩
    let V0_m := (Finset.univ.erase m).filter (fun i => inV0 i = true)
    let V1_m := (Finset.univ.erase m).filter (fun j => inV0 j = false)
    have hV0_ne : V0_m.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀_er, hi₀⟩⟩
    have hV1_ne : V1_m.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀_er, hj₀⟩⟩
    have hV0_pos : 0 < (V0_m.card : ℝ) := Nat.cast_pos.mpr hV0_ne.card_pos
    have hV1_pos : 0 < (V1_m.card : ℝ) := Nat.cast_pos.mpr hV1_ne.card_pos
    let vtx := tetVtx (tetOf t₁)
    let ξ_Fm : R3 := ((V1_m.card : ℝ)⁻¹ • ∑ j ∈ V1_m, vtx j) -
      ((V0_m.card : ℝ)⁻¹ • ∑ i ∈ V0_m, vtx i)
    have hξ_dsum : ξ_Fm = ((V0_m.card : ℝ) * (V1_m.card : ℝ))⁻¹ •
        ∑ i ∈ V0_m, ∑ j ∈ V1_m, (vtx j - vtx i) := by
      have h0_ne : (V0_m.card : ℝ) ≠ 0 := ne_of_gt hV0_pos
      have h1_ne : (V1_m.card : ℝ) ≠ 0 := ne_of_gt hV1_pos
      have hconst_vec : ∀ (s : Finset (Fin 4)) (z : R3), (∑ _i ∈ s, z) = (s.card : ℝ) • z := by
        intro s z
        calc (∑ _i ∈ s, z) = ∑ _i ∈ s, (1 : ℝ) • z := by simp
          _ = (∑ _i ∈ s, (1 : ℝ)) • z := Finset.sum_smul.symm
          _ = (s.card : ℝ) • z := by simp
      have hd : ∑ i ∈ V0_m, ∑ j ∈ V1_m, (vtx j - vtx i) =
          (V0_m.card : ℝ) • (∑ j ∈ V1_m, vtx j) - (V1_m.card : ℝ) • (∑ i ∈ V0_m, vtx i) := by
        calc ∑ i ∈ V0_m, ∑ j ∈ V1_m, (vtx j - vtx i)
            = ∑ i ∈ V0_m, ((∑ j ∈ V1_m, vtx j) - (V1_m.card : ℝ) • vtx i) :=
              Finset.sum_congr rfl fun i _ => by rw [Finset.sum_sub_distrib, hconst_vec V1_m]
          _ = (∑ _i ∈ V0_m, ∑ j ∈ V1_m, vtx j) - ∑ i ∈ V0_m, (V1_m.card : ℝ) • vtx i := by
              rw [Finset.sum_sub_distrib]
          _ = (V0_m.card : ℝ) • (∑ j ∈ V1_m, vtx j) - (V1_m.card : ℝ) • (∑ i ∈ V0_m, vtx i) := by
              rw [hconst_vec V0_m, ← Finset.smul_sum]
      dsimp only [ξ_Fm]
      rw [hd, smul_sub, smul_smul, smul_smul]
      congr 1
      · congr 1
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ h0_ne, mul_one]
      · congr 1
        rw [mul_inv_rev, mul_right_comm, inv_mul_cancel₀ h1_ne, one_mul]
    have hξ_slopes : 3 / 10 ≤ (ℓ_C_of t₁).linear ξ_Fm ∧
        3 / 10 ≤ (ℓ_A_of t₁).linear ξ_Fm ∧
        3 / 10 ≤ (ℓ_B_of t₁).linear ξ_Fm := by
      have hOne : ∀ (g : R3 →ᵃ[ℝ] ℝ),
          (∀ i j : Fin 4, inV0 i = true → inV0 j = false → 3 / 10 ≤ g (vtx j) - g (vtx i)) →
          3 / 10 ≤ g.linear ξ_Fm := by
        intro g hg
        rw [hξ_dsum, map_smul, smul_eq_mul, map_sum]
        simp_rw [map_sum, ← hAffDiff]
        have hsum_ge : (V0_m.card : ℝ) * ((V1_m.card : ℝ) * (3 / 10)) ≤
            ∑ i ∈ V0_m, ∑ j ∈ V1_m, (g (vtx j) - g (vtx i)) := by
          calc (V0_m.card : ℝ) * ((V1_m.card : ℝ) * (3 / 10))
              = ∑ _i ∈ V0_m, ∑ _j ∈ V1_m, (3 / 10 : ℝ) := by simp
            _ ≤ ∑ i ∈ V0_m, ∑ j ∈ V1_m, (g (vtx j) - g (vtx i)) :=
                Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
                  hg i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
        have hprod_pos : 0 < (V0_m.card : ℝ) * (V1_m.card : ℝ) := mul_pos hV0_pos hV1_pos
        have hprod_ne : (V0_m.card : ℝ) * (V1_m.card : ℝ) ≠ 0 := ne_of_gt hprod_pos
        calc (3 / 10 : ℝ)
            = ((V0_m.card : ℝ) * (V1_m.card : ℝ))⁻¹ *
                ((V0_m.card : ℝ) * ((V1_m.card : ℝ) * (3 / 10))) := by
              rw [← mul_assoc (V0_m.card : ℝ) (V1_m.card : ℝ),
                inv_mul_cancel_left₀ hprod_ne]
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (le_of_lt hprod_pos))
      exact ⟨hOne (ℓ_C_of t₁) (fun i j hi hj => (hSlopes i j hi hj).1),
        hOne (ℓ_A_of t₁) (fun i j hi hj => (hSlopes i j hi hj).2.1),
        hOne (ℓ_B_of t₁) (fun i j hi hj => (hSlopes i j hi hj).2.2)⟩
    let n_m := tetNormVec (tetOf t₁) m
    have hnm_diff : ∀ x y : R3,
        inner ℝ n_m (x - y) = (tetLam (tetOf t₁) m x - tetLam (tetOf t₁) m y) * tetDet (tetOf t₁) := by
      intro x y
      rw [hTetLam_diff (tetOf t₁) m x y, div_mul_cancel₀ _ hDet₁_ne]
    have hnm_ne : n_m ≠ 0 := by
      intro h0
      have hd := hnm_diff (vtx m) a
      have hm1 : tetLam (tetOf t₁) m (vtx m) = 1 := by
        dsimp [vtx]; rw [hTetLam_vtx (tetOf t₁) hDet₁_ne m m]; simp
      rw [h0, inner_zero_left, hm1, ha_lam, sub_zero, one_mul] at hd
      exact hDet₁_ne hd.symm
    have hnm_pos : 0 < inner ℝ n_m n_m :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr hnm_ne))
    let u := b - a
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hab_ne.symm
    have hu_pos : 0 < inner ℝ u u :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr hu_ne))
    have hnm_u : inner ℝ u n_m = 0 := by
      rw [real_inner_comm, hnm_diff b a, hb_lam, ha_lam, sub_self, zero_mul]
    have hnm_ξ : inner ℝ ξ_Fm n_m = 0 := by
      rw [real_inner_comm, hξ_dsum, inner_smul_right, inner_sum]
      suffices hz : ∑ i ∈ V0_m, inner ℝ n_m (∑ j ∈ V1_m, (vtx j - vtx i)) = 0 by
        rw [hz, mul_zero]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have him : m ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1.symm
      have hjm : m ≠ j := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1.symm
      rw [hnm_diff (vtx j) (vtx i)]
      dsimp only [vtx]
      rw [hTetLam_vtx (tetOf t₁) hDet₁_ne m j, hTetLam_vtx (tetOf t₁) hDet₁_ne m i]
      simp [him, hjm]
    let D₀ := det3Vec u ξ_Fm n_m
    have hProj := hCross_proj u ξ_Fm n_m
    rw [hnm_u, hnm_ξ, zero_smul, zero_smul, sub_zero, sub_eq_zero] at hProj
    have hD₀_ne : D₀ ≠ 0 := by
      intro hD₀_zero
      have hcr0 : crossR3 u ξ_Fm = 0 := by
        change (inner ℝ n_m n_m) • crossR3 u ξ_Fm = D₀ • n_m at hProj
        rw [hD₀_zero, zero_smul] at hProj
        exact (smul_eq_zero.mp hProj).resolve_left (ne_of_gt hnm_pos)
      have hLag := hCross_lagrange u ξ_Fm
      rw [hcr0, show crossR3 (0 : R3) u = 0 by
        ext k; fin_cases k <;> simp [crossR3, BraidClosure.mkR3]] at hLag
      have hVec : (inner ℝ u u) • ξ_Fm = (inner ℝ u ξ_Fm) • u := sub_eq_zero.mp hLag.symm
      let μ := inner ℝ u ξ_Fm
      have hRel : ∀ g : R3 →ᵃ[ℝ] ℝ, (inner ℝ u u) * g.linear ξ_Fm = μ * (g b - g a) := by
        intro g
        have h := congr_arg g.linear hVec
        simpa only [map_smul, smul_eq_mul, ← hAffDiff, u, μ] using h
      have hC_pos : 0 < μ * (ℓ_C_of t₁ b - ℓ_C_of t₁ a) := by
        rw [← hRel (ℓ_C_of t₁)]; exact mul_pos hu_pos (by linarith [hξ_slopes.1])
      have hA_pos : 0 < μ * (ℓ_A_of t₁ b - ℓ_A_of t₁ a) := by
        rw [← hRel (ℓ_A_of t₁)]; exact mul_pos hu_pos (by linarith [hξ_slopes.2.1])
      have hB_pos : 0 < μ * (ℓ_B_of t₁ b - ℓ_B_of t₁ a) := by
        rw [← hRel (ℓ_B_of t₁)]; exact mul_pos hu_pos (by linarith [hξ_slopes.2.2])
      rcases lt_trichotomy μ 0 with hμ_neg | hμ_zero | hμ_pos
      · have h_neg_diff : ∀ {x y : ℝ}, 0 < μ * (x - y) → x < y := by
          intro x y hpos
          by_contra hge
          have hle0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hμ_neg) (sub_nonneg.mpr (not_lt.mp hge))
          linarith
        have hlt : L_max b < L_max a :=
          hLmax_lt_of_lt (h_neg_diff hA_pos) (h_neg_diff hB_pos) (h_neg_diff hC_pos)
        linarith
      · rw [hμ_zero, zero_mul] at hC_pos; linarith
      · have h_pos_diff : ∀ {x y : ℝ}, 0 < μ * (x - y) → y < x := by
          intro x y hpos
          by_contra hge
          have hle0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hμ_pos) (sub_nonpos.mpr (not_lt.mp hge))
          linarith
        have hlt : L_max a < L_max b :=
          hLmax_lt_of_lt (h_pos_diff hA_pos) (h_pos_diff hB_pos) (h_pos_diff hC_pos)
        linarith
    let M : R3 := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    have hM_lam : tetLam (tetOf t₁) m M = 0 := by
      rw [hTetLam_combo (tetOf t₁) m (1 / 2) (1 / 2) a b (by norm_num), ha_lam, hb_lam]; ring
    let α := tetLam (tetOf t₁) m τ.1
    let α' := tetLam (tetOf t₁) m τ'.1
    let w := α' • (τ.1 - M) - α • (τ'.1 - M)
    have hnm_w : inner ℝ n_m w = 0 := by
      dsimp only [w]
      rw [inner_sub_right, inner_smul_right, inner_smul_right,
        hnm_diff τ.1 M, hnm_diff τ'.1 M, hM_lam]
      dsimp only [α, α']; ring
    have hDet_w_zero : det3Vec u ξ_Fm w = 0 := by
      have h1 := congr_arg (fun v => inner ℝ v w) hProj
      rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
        hInner_cross_left, hnm_w, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt hnm_pos)
    let β := det3Vec w ξ_Fm n_m / D₀
    let γ := det3Vec u w n_m / D₀
    have hw_eq : w = β • u + γ • ξ_Fm := by
      have hCr := hCramer3 u ξ_Fm n_m w
      rw [hDet_w_zero, zero_smul, add_zero] at hCr
      have hD_smul : D₀ • (β • u + γ • ξ_Fm) = D₀ • w := by
        dsimp only [β, γ, D₀]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hD₀_ne,
          mul_div_cancel₀ _ hD₀_ne, hCr]
      exact smul_right_injective R3 hD₀_ne hD_smul.symm
    let K_den : ℝ := max 1 (max (2 * α') (max (2 * α) (4 * |β|)))
    have hK_ge1 : 1 ≤ K_den := le_max_left _ _
    have hK_pos : 0 < K_den := lt_of_lt_of_le one_pos hK_ge1
    let ε : ℝ := K_den⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr hK_pos
    have hε_α' : ε * α' ≤ 1 / 2 := by
      have hle : 2 * α' ≤ K_den := le_trans (le_max_left _ _) (le_max_right _ _)
      have h1 : ε * (2 * α') ≤ 1 := by
        dsimp only [ε]; exact (inv_mul_le_iff₀ hK_pos).mpr (by linarith)
      linarith
    have hε_α : ε * α ≤ 1 / 2 := by
      have hle : 2 * α ≤ K_den :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
      have h1 : ε * (2 * α) ≤ 1 := by
        dsimp only [ε]; exact (inv_mul_le_iff₀ hK_pos).mpr (by linarith)
      linarith
    have hε_β : |ε * β| ≤ 1 / 4 := by
      have hle : 4 * |β| ≤ K_den :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
      have h1 : ε * (4 * |β|) ≤ 1 := by
        dsimp only [ε]; exact (inv_mul_le_iff₀ hK_pos).mpr (by linarith)
      rw [abs_mul, abs_of_pos hε_pos]
      linarith
    let s_neg := max 0 (-(ε * β))
    let s_pos := max 0 (ε * β)
    have hs_bounds : 0 ≤ s_neg ∧ s_neg ≤ 1 / 4 ∧ 0 ≤ s_pos ∧ s_pos ≤ 1 / 4 ∧
        s_pos - s_neg = ε * β := by
      have habs := abs_le.mp hε_β
      refine ⟨le_max_left _ _, max_le (by norm_num) (by linarith),
        le_max_left _ _, max_le (by norm_num) (by linarith), ?_⟩
      rcases le_total 0 (ε * β) with hge | hle
      · rw [show s_pos = ε * β from max_eq_right hge,
          show s_neg = 0 from max_eq_left (by linarith)]; ring
      · rw [show s_pos = 0 from max_eq_left hle,
          show s_neg = -(ε * β) from max_eq_right (by linarith)]; ring
    let p := (ε * α') • τ.1 + ((1 - ε * α') / 2 - s_neg) • a + ((1 - ε * α') / 2 + s_neg) • b
    let p' := (ε * α) • τ'.1 + ((1 - ε * α) / 2 - s_pos) • a + ((1 - ε * α) / 2 + s_pos) • b
    have hp_tri : p ∈ annTriSet τ :=
      hConv3 (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp [a]))
        (subset_convexHull ℝ _ (by simp [b]))
        (mul_nonneg (le_of_lt hε_pos) (le_of_lt hα'_pos))
        (by linarith [hs_bounds.2.1])
        (by linarith [hs_bounds.1])
        (by ring)
    have hp'_tri : p' ∈ annTriSet τ' :=
      hConv3 (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp [hτ'_2.2]))
        (subset_convexHull ℝ _ (by simp [hτ'_2.1]))
        (mul_nonneg (le_of_lt hε_pos) (le_of_lt hα_pos))
        (by linarith [hs_bounds.2.2.2.1])
        (by linarith [hs_bounds.2.2.1])
        (by ring)
    have hpp'_diff : p - p' = (ε * γ) • ξ_Fm := by
      have h1 : p - p' = ε • w - (s_pos - s_neg) • u := by
        dsimp only [p, p', w, M, u]; module
      rw [h1, hs_bounds.2.2.2.2, hw_eq]; module
    have hLp : L_max p = 0 := hLmax_tri τ hτ p hp_tri
    have hLp' : L_max p' = 0 := hLmax_tri τ' hτ' p' hp'_tri
    have hγ_zero : γ = 0 := by
      have hLin : ∀ g : R3 →ᵃ[ℝ] ℝ, g p - g p' = (ε * γ) * g.linear ξ_Fm := by
        intro g
        rw [hAffDiff g p p', hpp'_diff, map_smul, smul_eq_mul]
      rcases lt_trichotomy γ 0 with hneg | hzero | hpos
      · have hεγ : ε * γ < 0 := mul_neg_of_pos_of_neg hε_pos hneg
        have hlt : L_max p < L_max p' := by
          apply hLmax_lt_of_lt
          · exact sub_neg.mp (by rw [hLin (ℓ_A_of t₁)]; exact mul_neg_of_neg_of_pos hεγ (by linarith [hξ_slopes.2.1]))
          · exact sub_neg.mp (by rw [hLin (ℓ_B_of t₁)]; exact mul_neg_of_neg_of_pos hεγ (by linarith [hξ_slopes.2.2]))
          · exact sub_neg.mp (by rw [hLin (ℓ_C_of t₁)]; exact mul_neg_of_neg_of_pos hεγ (by linarith [hξ_slopes.1]))
        linarith
      · exact hzero
      · have hεγ : 0 < ε * γ := mul_pos hε_pos hpos
        have hlt : L_max p' < L_max p := by
          apply hLmax_lt_of_lt
          · exact sub_pos.mp (by rw [hLin (ℓ_A_of t₁)]; exact mul_pos hεγ (by linarith [hξ_slopes.2.1]))
          · exact sub_pos.mp (by rw [hLin (ℓ_B_of t₁)]; exact mul_pos hεγ (by linarith [hξ_slopes.2.2]))
          · exact sub_pos.mp (by rw [hLin (ℓ_C_of t₁)]; exact mul_pos hεγ (by linarith [hξ_slopes.1]))
        linarith
    have hp_eq_p' : p = p' := sub_eq_zero.mp (by rw [hpp'_diff, hγ_zero, mul_zero, zero_smul])
    have hp_inter : p ∈ annTriSet τ ∩ annTriSet τ' := ⟨hp_tri, hp_eq_p' ▸ hp'_tri⟩
    rw [hT5 τ hτ τ' hτ'] at hp_inter
    have hV_sub : ({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ ({τ'.1, τ'.2.1, τ'.2.2} : Set R3) ⊆ {a, b} := by
      intro z ⟨hz₁, hz₂⟩
      rw [hτ'_2.1, hτ'_2.2] at hz₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz₁ hz₂ ⊢
      rcases hz₁ with rfl | rfl | rfl
      · rcases hz₂ with hEq | hEq | hEq
        · exact absurd hEq hApex_ne
        · exact Or.inr hEq
        · exact Or.inl hEq
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hp_seg : p ∈ segment ℝ a b := by
      rw [← convexHull_pair]
      exact convexHull_mono hV_sub hp_inter
    have hp_lam_zero : tetLam (tetOf t₁) m p = 0 :=
      ((hFaceHull_iff t₁ ht₁ m p).mp (hSeg_Fm hp_seg)).2
    have hp_sub_M : p - M = (ε * α') • (τ.1 - M) + s_neg • u := by
      dsimp only [p, M, u]; module
    have hp_lam_pos : tetLam (tetOf t₁) m p = ε * α' * α := by
      have hd := hTetLam_diff (tetOf t₁) m p M
      change tetLam (tetOf t₁) m p - tetLam (tetOf t₁) m M =
        inner ℝ n_m (p - M) / tetDet (tetOf t₁) at hd
      rw [hM_lam, sub_zero, hp_sub_M, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm u n_m, hnm_u, mul_zero, add_zero, hnm_diff τ.1 M, hM_lam, sub_zero] at hd
      rw [hd]
      dsimp only [α]
      field_simp [hDet₁_ne]
    have hpos3 : 0 < ε * α' * α := mul_pos (mul_pos hε_pos hα'_pos) hα_pos
    linarith

  have hCrossTet_cancel : ∀ t₁ ∈ starTets, ∀ t₂ ∈ starTets, t₁ ≠ t₂ →
      ∀ f : Finset (Fin K₁.n), f.card = 3 → f ⊆ tetFinset t₁ → f ⊆ tetFinset t₂ →
      ∀ e ∈ annBdryEdges (trisOf t₁),
      segment ℝ e.1 e.2 ⊆ convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))) →
      e ∉ annBdryEdges (trisOf t₂) ∧ (e.2, e.1) ∈ annBdryEdges (trisOf t₂) := by
    intro t₁ ht₁_star t₂ ht₂_star hne f hf_card hf_sub₁ hf_sub₂ e he_bdry₁ hSeg_f
    have ht₁ : t₁ ∈ K₁.tets := hstar_sub_tets t₁ ht₁_star
    have ht₂ : t₂ ∈ K₁.tets := hstar_sub_tets t₂ ht₂_star
    obtain ⟨_, _, hInj₁, _⟩ := hTet_nondeg t₁ ht₁
    obtain ⟨_, _, hInj₂, _⟩ := hTet_nondeg t₂ ht₂
    obtain ⟨m₁, hdm₁, hImg₁, hHull_m₁⟩ := hFaceIdx_of_finset t₁ ht₁ f hf_card hf_sub₁
    obtain ⟨m₂, hdm₂, hImg₂, hHull_m₂⟩ := hFaceIdx_of_finset t₂ ht₂ f hf_card hf_sub₂
    have hCarr₁ := (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have he_dir₁ : e ∈ annDirEdges (trisOf t₁) := (hMem_bdryEdges _ _).mp he_bdry₁ |>.1
    have he_carr₁ : e.1 ∈ annSurfCarrier (trisOf t₁) ∧ e.2 ∈ annSurfCarrier (trisOf t₁) := by
      rcases List.mem_flatMap.mp he_dir₁ with ⟨τ₁, hτ₁, hMem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · exact ⟨⟨τ₁, hτ₁, subset_convexHull ℝ _ (by simp)⟩, ⟨τ₁, hτ₁, subset_convexHull ℝ _ (by simp)⟩⟩
      · exact ⟨⟨τ₁, hτ₁, subset_convexHull ℝ _ (by simp)⟩, ⟨τ₁, hτ₁, subset_convexHull ℝ _ (by simp)⟩⟩
      · exact ⟨⟨τ₁, hτ₁, subset_convexHull ℝ _ (by simp)⟩, ⟨τ₁, hτ₁, subset_convexHull ℝ _ (by simp)⟩⟩
    rw [hCarr₁] at he_carr₁
    obtain ⟨m', hi_m', hj_m', he_ne, hSeg_m', hDet₁_neg, hSlice₁⟩ := (hT9_clean t₁ ht₁_star e).mp he_bdry₁
    have hm'_eq : m' = m₁ := by
      have he1_m₁ := (hFaceHull_iff t₁ ht₁ m₁ e.1).mp (hHull_m₁.symm ▸ hSeg_f (left_mem_segment ℝ _ _))
      have he2_m₁ := (hFaceHull_iff t₁ ht₁ m₁ e.2).mp (hHull_m₁.symm ▸ hSeg_f (right_mem_segment ℝ _ _))
      have he1_m' := (hFaceHull_iff t₁ ht₁ m' e.1).mp (hSeg_m' (left_mem_segment ℝ _ _))
      have he2_m' := (hFaceHull_iff t₁ ht₁ m' e.2).mp (hSeg_m' (right_mem_segment ℝ _ _))
      exact (hStarTet_roots t₁ ht₁_star).2.2 m' m₁ e.1 he1_m₁.1 e.2 he2_m₁.1
        he_ne he_carr₁.1.2 he_carr₁.2.2 he1_m'.2 he2_m'.2 he1_m₁.2 he2_m₁.2
    subst m'
    let f₀ := f.filter (· ∈ V_S₁)
    let f₁ := f.filter (· ∉ V_S₁)
    let ξ_f : R3 := ((f₁.card : ℝ)⁻¹ • ∑ u ∈ f₁, K₁.pos u) -
      ((f₀.card : ℝ)⁻¹ • ∑ u ∈ f₀, K₁.pos u)
    have hSub_map : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        Function.Injective (idxOf t) → ∀ m : Fin 4,
        (Finset.univ.erase m).image (idxOf t) = f →
        let inV0_t : Fin 4 → Bool := inV0Of t
        let V0_t := (Finset.univ.erase m).filter (fun i => inV0_t i = true)
        let V1_t := (Finset.univ.erase m).filter (fun j => inV0_t j = false)
        V0_t.image (idxOf t) = f₀ ∧ V1_t.image (idxOf t) = f₁ ∧
        (((V1_t.card : ℝ)⁻¹ • ∑ j ∈ V1_t, tetVtx (tetOf t) j) -
         ((V0_t.card : ℝ)⁻¹ • ∑ i ∈ V0_t, tetVtx (tetOf t) i)) = ξ_f := by
      intro t hInj m hImg inV0_t V0_t V1_t
      have h0 : V0_t.image (idxOf t) = f₀ := by
        ext u
        simp only [V0_t, f₀, inV0_t, inV0Of, Finset.mem_image, Finset.mem_filter,
          @decide_eq_true_iff _ (Classical.propDecidable _)]
        constructor
        · rintro ⟨i, ⟨hi_er, hi_V0⟩, rfl⟩
          exact ⟨by rw [← hImg]; exact Finset.mem_image_of_mem _ hi_er, hi_V0⟩
        · rintro ⟨hu_f, hu_V0⟩
          rw [← hImg] at hu_f
          rcases Finset.mem_image.mp hu_f with ⟨i, hi_er, rfl⟩
          exact ⟨i, ⟨hi_er, hu_V0⟩, rfl⟩
      have h1 : V1_t.image (idxOf t) = f₁ := by
        ext u
        simp only [V1_t, f₁, inV0_t, inV0Of, Finset.mem_image, Finset.mem_filter,
          @decide_eq_false_iff_not _ (Classical.propDecidable _)]
        constructor
        · rintro ⟨j, ⟨hj_er, hj_V1⟩, rfl⟩
          exact ⟨by rw [← hImg]; exact Finset.mem_image_of_mem _ hj_er, hj_V1⟩
        · rintro ⟨hu_f, hu_V1⟩
          rw [← hImg] at hu_f
          rcases Finset.mem_image.mp hu_f with ⟨j, hj_er, rfl⟩
          exact ⟨j, ⟨hj_er, hu_V1⟩, rfl⟩
      refine ⟨h0, h1, ?_⟩
      dsimp only [ξ_f]
      rw [← h0, ← h1, Finset.card_image_of_injective _ hInj,
        Finset.card_image_of_injective _ hInj,
        Finset.sum_image (fun _ _ _ _ h => hInj h),
        Finset.sum_image (fun _ _ _ _ h => hInj h)]
      simp only [hVtx_eq_comp, Function.comp_apply]
    obtain ⟨h0_1, h1_1, hξ₁_eq⟩ := hSub_map t₁ hInj₁ m₁ hImg₁
    obtain ⟨h0_2, h1_2, hξ₂_eq⟩ := hSub_map t₂ hInj₂ m₂ hImg₂
    rcases hi_m' with ⟨i₁, hi₁_er, hi₁_true⟩
    rcases hj_m' with ⟨j₁, hj₁_er, hj₁_false⟩
    have hf₀_ne : f₀.Nonempty := by
      rw [← h0_1]
      exact ⟨idxOf t₁ i₁, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi₁_er, hi₁_true⟩)⟩
    have hf₁_ne : f₁.Nonempty := by
      rw [← h1_1]
      exact ⟨idxOf t₁ j₁, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hj₁_er, hj₁_false⟩)⟩
    have hf_V0 : (f ∩ V_S₁).Nonempty := by
      rcases hf₀_ne with ⟨u, hu⟩
      exact ⟨u, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩⟩
    have hf_not_V0 : ¬ (f ⊆ V_S₁) := by
      rcases hf₁_ne with ⟨u, hu⟩
      exact fun hsub => (Finset.mem_filter.mp hu).2 (hsub (Finset.mem_filter.mp hu).1)
    have hi_m₂ : ∃ i ∈ Finset.univ.erase m₂, inV0Of t₂ i = true := by
      rcases hf₀_ne with ⟨u, hu⟩
      rw [← h0_2] at hu
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      exact ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
    have hj_m₂ : ∃ j ∈ Finset.univ.erase m₂, inV0Of t₂ j = false := by
      rcases hf₁_ne with ⟨u, hu⟩
      rw [← h1_2] at hu
      rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      exact ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩
    obtain ⟨a, b, c₀, hab, hac, hbc, hf_eq⟩ := Finset.card_eq_three.mp hf_card
    obtain ⟨_, hOpp, _⟩ := hMixedFace_dichotomy t₁ ht₁_star f hf_card hf_sub₁ hf_V0 hf_not_V0
    obtain ⟨hnf_ne, hOpp_sign⟩ := hOpp a b c₀ hab hac hbc hf_eq
    let A := K₁.pos a
    let B := K₁.pos b
    let C₀ := K₁.pos c₀
    let n_f := crossR3 (B - A) (C₀ - A)
    have hnf_pos : 0 < inner ℝ n_f n_f :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr hnf_ne))
    let D₁ := tetVtx (tetOf t₁) m₁
    let D₂ := tetVtx (tetOf t₂) m₂
    have hD₁_eq : D₁ = K₁.pos (idxOf t₁ m₁) := by dsimp only [D₁]; rw [hVtx_eq_comp]; rfl
    have hD₂_eq : D₂ = K₁.pos (idxOf t₂ m₂) := by dsimp only [D₂]; rw [hVtx_eq_comp]; rfl
    have hκ_opp : inner ℝ n_f (D₁ - A) * inner ℝ n_f (D₂ - A) < 0 := by
      rw [hD₁_eq, hD₂_eq]
      exact hOpp_sign t₁ ht₁ t₂ ht₂ hne hf_sub₁ hf_sub₂ (idxOf t₁ m₁) hdm₁ (idxOf t₂ m₂) hdm₂
    have hOrth_f : convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))) ⊆
        {x : R3 | inner ℝ n_f (x - A) = 0} := by
      refine convexHull_min ?_ (fun x hx y hy α β _ _ hαβ => ?_)
      · rintro y ⟨u, hu, rfl⟩
        change inner ℝ n_f (K₁.pos u - A) = 0
        rw [hf_eq] at hu
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl | rfl
        · simp [A]
        · dsimp only [n_f, B, A]; rw [hInner_cross_left]; unfold det3Vec; ring
        · dsimp only [n_f, C₀, A]; rw [hInner_cross_left]; unfold det3Vec; ring
      · change inner ℝ n_f ((α • x + β • y) - A) = 0
        change inner ℝ n_f (x - A) = 0 at hx
        change inner ℝ n_f (y - A) = 0 at hy
        rw [show (α • x + β • y) - A = α • (x - A) + β • (y - A) by
          rw [show α = 1 - β by linarith]; module,
          inner_add_right, inner_smul_right, inner_smul_right, hx, hy]; ring
    have he1_orth : inner ℝ n_f (e.1 - A) = 0 := hOrth_f (hSeg_f (left_mem_segment ℝ _ _))
    have he2_orth : inner ℝ n_f (e.2 - A) = 0 := hOrth_f (hSeg_f (right_mem_segment ℝ _ _))
    have he_diff_orth : inner ℝ (e.2 - e.1) n_f = 0 := by
      rw [real_inner_comm, show e.2 - e.1 = (e.2 - A) - (e.1 - A) by abel,
        inner_sub_right, he2_orth, he1_orth, sub_self]
    have hξ_orth : inner ℝ ξ_f n_f = 0 := by
      rw [real_inner_comm]
      have hu_eq : ∀ u ∈ f, inner ℝ n_f (K₁.pos u) = inner ℝ n_f A := by
        intro u hu
        have h0 : inner ℝ n_f (K₁.pos u - A) = 0 := hOrth_f (subset_convexHull ℝ _ ⟨u, hu, rfl⟩)
        rw [inner_sub_right] at h0
        exact sub_eq_zero.mp h0
      dsimp only [ξ_f]
      rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_sum, inner_sum,
        Finset.sum_congr rfl (fun u hu => hu_eq u (Finset.mem_filter.mp hu).1),
        Finset.sum_congr rfl (fun u hu => hu_eq u (Finset.mem_filter.mp hu).1),
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have h0_ne : (f₀.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hf₀_ne)
      have h1_ne : (f₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hf₁_ne)
      rw [inv_mul_cancel_left₀ h1_ne, inv_mul_cancel_left₀ h0_ne, sub_self]
    have hProj := hCross_proj ξ_f (e.2 - e.1) n_f
    rw [hξ_orth, he_diff_orth, zero_smul, zero_smul, sub_zero, sub_eq_zero] at hProj
    have hDet_rel : ∀ D : R3,
        (inner ℝ n_f n_f) * det3Vec (D - e.1) ξ_f (e.2 - e.1) =
          det3Vec ξ_f (e.2 - e.1) n_f * inner ℝ n_f (D - A) := by
      intro D
      calc (inner ℝ n_f n_f) * det3Vec (D - e.1) ξ_f (e.2 - e.1)
          = (inner ℝ n_f n_f) * inner ℝ (D - e.1) (crossR3 ξ_f (e.2 - e.1)) := by
            rw [hInner_cross_right (D - e.1) ξ_f (e.2 - e.1)]
        _ = inner ℝ (D - e.1) ((inner ℝ n_f n_f) • crossR3 ξ_f (e.2 - e.1)) := by
            rw [inner_smul_right]
        _ = inner ℝ (D - e.1) (det3Vec ξ_f (e.2 - e.1) n_f • n_f) := by
            rw [hProj]
        _ = det3Vec ξ_f (e.2 - e.1) n_f * inner ℝ n_f ((D - A) - (e.1 - A)) := by
            rw [inner_smul_right, real_inner_comm n_f (D - e.1),
              show D - e.1 = (D - A) - (e.1 - A) by abel]
        _ = det3Vec ξ_f (e.2 - e.1) n_f * inner ℝ n_f (D - A) := by
            rw [inner_sub_right, he1_orth, sub_zero]
    change target_sgn * det3Vec (D₁ - e.1) _ (e.2 - e.1) < 0 at hDet₁_neg
    rw [hξ₁_eq] at hDet₁_neg
    have hDet₂_pos : 0 < target_sgn * det3Vec (D₂ - e.1) ξ_f (e.2 - e.1) := by
      let C_det := det3Vec ξ_f (e.2 - e.1) n_f
      have h1 : (inner ℝ n_f n_f) * (target_sgn * det3Vec (D₁ - e.1) ξ_f (e.2 - e.1)) =
          (target_sgn * C_det) * inner ℝ n_f (D₁ - A) := by
        calc (inner ℝ n_f n_f) * (target_sgn * det3Vec (D₁ - e.1) ξ_f (e.2 - e.1))
            = target_sgn * ((inner ℝ n_f n_f) * det3Vec (D₁ - e.1) ξ_f (e.2 - e.1)) := by ring
          _ = (target_sgn * C_det) * inner ℝ n_f (D₁ - A) := by rw [hDet_rel D₁]; dsimp [C_det]; ring
      have h2 : (inner ℝ n_f n_f) * (target_sgn * det3Vec (D₂ - e.1) ξ_f (e.2 - e.1)) =
          (target_sgn * C_det) * inner ℝ n_f (D₂ - A) := by
        calc (inner ℝ n_f n_f) * (target_sgn * det3Vec (D₂ - e.1) ξ_f (e.2 - e.1))
            = target_sgn * ((inner ℝ n_f n_f) * det3Vec (D₂ - e.1) ξ_f (e.2 - e.1)) := by ring
          _ = (target_sgn * C_det) * inner ℝ n_f (D₂ - A) := by rw [hDet_rel D₂]; dsimp [C_det]; ring
      have hlhs₁_neg : (target_sgn * C_det) * inner ℝ n_f (D₁ - A) < 0 := by
        rw [← h1]; exact mul_neg_of_pos_of_neg hnf_pos hDet₁_neg
      have htc_ne : target_sgn * C_det ≠ 0 := fun hz => by rw [hz, zero_mul] at hlhs₁_neg; linarith
      have htc_sq : 0 < (target_sgn * C_det) ^ 2 := sq_pos_of_ne_zero htc_ne
      have hprod_neg : ((target_sgn * C_det) * inner ℝ n_f (D₁ - A)) *
          ((target_sgn * C_det) * inner ℝ n_f (D₂ - A)) < 0 := by
        calc ((target_sgn * C_det) * inner ℝ n_f (D₁ - A)) *
              ((target_sgn * C_det) * inner ℝ n_f (D₂ - A))
            = (target_sgn * C_det) ^ 2 * (inner ℝ n_f (D₁ - A) * inner ℝ n_f (D₂ - A)) := by ring
          _ < 0 := mul_neg_of_pos_of_neg htc_sq hκ_opp
      have hlhs₂_pos : 0 < (target_sgn * C_det) * inner ℝ n_f (D₂ - A) := by
        by_contra hle
        have := mul_nonneg_of_nonpos_of_nonpos (le_of_lt hlhs₁_neg) (not_lt.mp hle)
        linarith
      rw [← h2] at hlhs₂_pos
      by_contra hle
      have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hnf_pos) (not_lt.mp hle)
      linarith
    refine ⟨?_, ?_⟩
    · intro he_bdry₂
      have hCarr₂ := (hSys_star t₂ ht₂_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have he_dir₂ : e ∈ annDirEdges (trisOf t₂) := (hMem_bdryEdges _ _).mp he_bdry₂ |>.1
      have he_carr₂ : e.1 ∈ annSurfCarrier (trisOf t₂) ∧ e.2 ∈ annSurfCarrier (trisOf t₂) := by
        rcases List.mem_flatMap.mp he_dir₂ with ⟨τ₂, hτ₂, hMem⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · exact ⟨⟨τ₂, hτ₂, subset_convexHull ℝ _ (by simp)⟩, ⟨τ₂, hτ₂, subset_convexHull ℝ _ (by simp)⟩⟩
        · exact ⟨⟨τ₂, hτ₂, subset_convexHull ℝ _ (by simp)⟩, ⟨τ₂, hτ₂, subset_convexHull ℝ _ (by simp)⟩⟩
        · exact ⟨⟨τ₂, hτ₂, subset_convexHull ℝ _ (by simp)⟩, ⟨τ₂, hτ₂, subset_convexHull ℝ _ (by simp)⟩⟩
      rw [hCarr₂] at he_carr₂
      obtain ⟨m₂', _, _, _, hSeg_m₂', hDet₂_neg, _⟩ := (hT9_clean t₂ ht₂_star e).mp he_bdry₂
      have hm₂'_eq : m₂' = m₂ := by
        have he1_m₂ := (hFaceHull_iff t₂ ht₂ m₂ e.1).mp (hHull_m₂.symm ▸ hSeg_f (left_mem_segment ℝ _ _))
        have he2_m₂ := (hFaceHull_iff t₂ ht₂ m₂ e.2).mp (hHull_m₂.symm ▸ hSeg_f (right_mem_segment ℝ _ _))
        have he1_m₂' := (hFaceHull_iff t₂ ht₂ m₂' e.1).mp (hSeg_m₂' (left_mem_segment ℝ _ _))
        have he2_m₂' := (hFaceHull_iff t₂ ht₂ m₂' e.2).mp (hSeg_m₂' (right_mem_segment ℝ _ _))
        exact (hStarTet_roots t₂ ht₂_star).2.2 m₂' m₂ e.1 he1_m₂.1 e.2 he2_m₂.1
          he_ne he_carr₂.1.2 he_carr₂.2.2 he1_m₂'.2 he2_m₂'.2 he1_m₂.2 he2_m₂.2
      subst m₂'
      change target_sgn * det3Vec (D₂ - e.1) _ (e.2 - e.1) < 0 at hDet₂_neg
      rw [hξ₂_eq] at hDet₂_neg
      linarith
    · rw [hT9_clean t₂ ht₂_star (e.2, e.1)]
      refine ⟨m₂, hi_m₂, hj_m₂, ?_⟩
      dsimp only
      have hSeam := hSys_seam t₁ ht₁_star t₂ ht₂_star f hf_card hf_sub₁ hf_sub₂
      dsimp only at hSeam
      simp only [Finset.coe_image] at hSeam
      rw [hHull_m₁] at hSlice₁
      have hSlice₂ := (hSeam (segment ℝ e.1 e.2)).mp hSlice₁
      rw [segment_symm ℝ e.1 e.2, ← hHull_m₂] at hSlice₂
      refine ⟨he_ne.symm, ?_, ?_, hSlice₂⟩
      · rw [segment_symm ℝ e.2 e.1, hHull_m₂]; exact hSeg_f
      · change target_sgn * det3Vec (D₂ - e.2) _ (e.1 - e.2) < 0
        rw [hξ₂_eq, show det3Vec (D₂ - e.2) ξ_f (e.1 - e.2) =
          -det3Vec (D₂ - e.1) ξ_f (e.2 - e.1) by unfold det3Vec; simp only [PiLp.sub_apply]; ring]
        linarith

  
  have hTri_sub_Δ : ∀ t₁ ∈ starTets, ∀ τ ∈ trisOf t₁,
      annTriSet τ ⊆ polyCellSet (tetCell (tetOf t₁)) := by
    intro t₁ ht₁_star τ hτ
    have ht₁ : t₁ ∈ K₁.tets := hstar_sub_tets t₁ ht₁_star
    have hT7 := (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ
    obtain ⟨hHull₁, _, _, _⟩ := hSys_tets t₁ ht₁
    refine convexHull_min ?_ (by rw [hHull₁]; exact convex_convexHull ℝ _)
    rintro z (rfl | rfl | rfl)
    · exact interior_subset hT7.1
    · exact hT7.2.1
    · exact hT7.2.2.1

  have hPreSurf : csus_sls_IsPreSurf S := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · 
      refine hNodup_flatMap_of_disj starTets trisOf hNodup_star
        (fun t₁ ht₁ => (hSys_star t₁ ht₁).2.2.2.2.2.2.2.2.2.2.1)
        (fun t₁ ht₁_star t₂ ht₂_star hne τ hτ₁ hτ₂ => ?_)
      have ht₁ : t₁ ∈ K₁.tets := hstar_sub_tets t₁ ht₁_star
      have ht₂ : t₂ ∈ K₁.tets := hstar_sub_tets t₂ ht₂_star
      have hin₁ : τ.1 ∈ interior (polyCellSet (tetCell (tetOf t₁))) :=
        ((hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ₁).1
      have hin₂ : τ.1 ∈ polyCellSet (tetCell (tetOf t₂)) :=
        interior_subset (((hSys_star t₂ ht₂_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ₂).1)
      exact Set.disjoint_left.mp ((hTetInter_hull t₁ ht₁ t₂ ht₂).2 hne).2 hin₁ hin₂
    · 
      have hDir_eq : annDirEdges S = starTets.flatMap (fun t => annDirEdges (trisOf t)) := by
        unfold annDirEdges; dsimp only [S]; rw [List.flatMap_assoc]
      rw [hDir_eq]
      refine hNodup_flatMap_of_disj starTets (fun t => annDirEdges (trisOf t)) hNodup_star
        (fun t₁ ht₁ => (hSys_star t₁ ht₁).2.2.2.2.2.2.2.2.2.2.2.1)
        (fun t₁ ht₁_star t₂ ht₂_star hne e he₁ he₂ => ?_)
      have ht₁ : t₁ ∈ K₁.tets := hstar_sub_tets t₁ ht₁_star
      have ht₂ : t₂ ∈ K₁.tets := hstar_sub_tets t₂ ht₂_star
      have hDisj₁₂ := ((hTetInter_hull t₁ ht₁ t₂ ht₂).2 hne).2
      have hDisj₂₁ := ((hTetInter_hull t₂ ht₂ t₁ ht₁).2 hne.symm).2
      have hCarr₁ := (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hT7₁ := (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hT7₂ := (hSys_star t₂ ht₂_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have he_in_Δ₂ : e.1 ∈ polyCellSet (tetCell (tetOf t₂)) ∧
          e.2 ∈ polyCellSet (tetCell (tetOf t₂)) := by
        rcases List.mem_flatMap.mp he₂ with ⟨τ₂, hτ₂, hMem⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        have h7 := hT7₂ τ₂ hτ₂
        rcases hMem with rfl | rfl | rfl
        · exact ⟨interior_subset h7.1, h7.2.1⟩
        · exact ⟨h7.2.1, h7.2.2.1⟩
        · exact ⟨h7.2.2.1, interior_subset h7.1⟩
      have he_in_Δ₁ : e.1 ∈ polyCellSet (tetCell (tetOf t₁)) ∧
          e.2 ∈ polyCellSet (tetCell (tetOf t₁)) := by
        rcases List.mem_flatMap.mp he₁ with ⟨τ₁, hτ₁, hMem⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        have h7 := hT7₁ τ₁ hτ₁
        rcases hMem with rfl | rfl | rfl
        · exact ⟨interior_subset h7.1, h7.2.1⟩
        · exact ⟨h7.2.1, h7.2.2.1⟩
        · exact ⟨h7.2.2.1, interior_subset h7.1⟩
      rcases List.mem_flatMap.mp he₁ with ⟨τ₁, hτ₁, hMem₁⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem₁
      have he_eq₁ : e = (τ₁.2.1, τ₁.2.2) := by
        rcases hMem₁ with h1 | h2 | h3
        · exfalso
          have h := he_in_Δ₂.1; rw [(Prod.mk.inj h1).1] at h
          exact Set.disjoint_left.mp hDisj₁₂ (hT7₁ τ₁ hτ₁).1 h
        · exact h2
        · exfalso
          have h := he_in_Δ₂.2; rw [(Prod.mk.inj h3).2] at h
          exact Set.disjoint_left.mp hDisj₁₂ (hT7₁ τ₁ hτ₁).1 h
      rcases List.mem_flatMap.mp he₂ with ⟨τ₂, hτ₂, hMem₂⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem₂
      have he_eq₂ : e = (τ₂.2.1, τ₂.2.2) := by
        rcases hMem₂ with h1 | h2 | h3
        · exfalso
          have h := he_in_Δ₁.1; rw [(Prod.mk.inj h1).1] at h
          exact Set.disjoint_left.mp hDisj₂₁ (hT7₂ τ₂ hτ₂).1 h
        · exact h2
        · exfalso
          have h := he_in_Δ₁.2; rw [(Prod.mk.inj h3).2] at h
          exact Set.disjoint_left.mp hDisj₂₁ (hT7₂ τ₂ hτ₂).1 h
      have he_ne : e.1 ≠ e.2 := by rw [he_eq₁]; exact (hTri_edges_ne t₁ ht₁_star τ₁ hτ₁).2.1
      have hL₁_e1 : max (min (ℓ_A_of t₁ e.1) (ℓ_B_of t₁ e.1)) (ℓ_C_of t₁ e.1) = 0 := by
        have hc : e.1 ∈ annSurfCarrier (trisOf t₁) :=
          ⟨τ₁, hτ₁, subset_convexHull ℝ _ (by rw [he_eq₁]; simp)⟩
        rw [hCarr₁] at hc; exact hc.2
      have hL₁_e2 : max (min (ℓ_A_of t₁ e.2) (ℓ_B_of t₁ e.2)) (ℓ_C_of t₁ e.2) = 0 := by
        have hc : e.2 ∈ annSurfCarrier (trisOf t₁) :=
          ⟨τ₁, hτ₁, subset_convexHull ℝ _ (by rw [he_eq₁]; simp)⟩
        rw [hCarr₁] at hc; exact hc.2
      let f := tetFinset t₁ ∩ tetFinset t₂
      have hf_card : f.card = 3 :=
        hShared_edge_face t₁ ht₁_star t₂ ht₂_star hne
          e.1 ⟨he_in_Δ₁.1, he_in_Δ₂.1⟩ e.2 ⟨he_in_Δ₁.2, he_in_Δ₂.2⟩ he_ne hL₁_e1 hL₁_e2
      have hInter_f : polyCellSet (tetCell (tetOf t₁)) ∩ polyCellSet (tetCell (tetOf t₂)) =
          convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))) :=
        (hTetInter_hull t₁ ht₁ t₂ ht₂).1
      have hSeg_f : segment ℝ e.1 e.2 ⊆ convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))) := by
        rw [← convexHull_pair]
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro z (rfl | rfl) <;> rw [← hInter_f]
        · exact ⟨he_in_Δ₁.1, he_in_Δ₂.1⟩
        · exact ⟨he_in_Δ₁.2, he_in_Δ₂.2⟩
      obtain ⟨m₁, _, _, hHull_m₁⟩ := hFaceIdx_of_finset t₁ ht₁ f hf_card Finset.inter_subset_left
      obtain ⟨m₂, _, _, hHull_m₂⟩ := hFaceIdx_of_finset t₂ ht₂ f hf_card Finset.inter_subset_right
      have hBdry₁ : e ∈ annBdryEdges (trisOf t₁) := by
        rw [he_eq₁]
        exact hIntraTet_noncancel t₁ ht₁_star τ₁ hτ₁ m₁ (by rw [hHull_m₁]; simpa only [he_eq₁] using hSeg_f)
      have hBdry₂ : e ∈ annBdryEdges (trisOf t₂) := by
        rw [he_eq₂]
        exact hIntraTet_noncancel t₂ ht₂_star τ₂ hτ₂ m₂ (by rw [hHull_m₂]; simpa only [he_eq₂] using hSeg_f)
      exact (hCrossTet_cancel t₁ ht₁_star t₂ ht₂_star hne f hf_card
        Finset.inter_subset_left Finset.inter_subset_right e hBdry₁ hSeg_f).1 hBdry₂
    · 
      intro τ hτ
      rcases List.mem_flatMap.mp hτ with ⟨t₁, ht₁_star, hτ₁⟩
      exact (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ₁
    · 
      have H_open : ∀ t_a ∈ starTets, ∀ t_b ∈ starTets, t_a ≠ t_b →
          ∀ τ_a ∈ trisOf t_a, ∀ τ_b ∈ trisOf t_b,
          ∀ y ∈ annTriSet τ_b,
          ∀ a_a b_a : ℝ, 0 < a_a → 0 < b_a → a_a + b_a = 1 →
          a_a • τ_a.2.1 + b_a • τ_a.2.2 = y →
          y ∈ convexHull ℝ (({τ_a.1, τ_a.2.1, τ_a.2.2} : Set R3) ∩ ({τ_b.1, τ_b.2.1, τ_b.2.2} : Set R3)) := by
        intro t_a ht_a_star t_b ht_b_star hne τ_a hτ_a τ_b hτ_b y hy_b a_a b_a ha_pos hb_pos hab_sum hy_eq
        have ht_a : t_a ∈ K₁.tets := hstar_sub_tets t_a ht_a_star
        have ht_b : t_b ∈ K₁.tets := hstar_sub_tets t_b ht_b_star
        have hy_a : y ∈ annTriSet τ_a := by
          rw [← hy_eq]
          exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
            (subset_convexHull ℝ _ (by simp)) (le_of_lt ha_pos) (le_of_lt hb_pos) hab_sum
        have hy_inter : y ∈ polyCellSet (tetCell (tetOf t_a)) ∩ polyCellSet (tetCell (tetOf t_b)) :=
          ⟨hTri_sub_Δ t_a ht_a_star τ_a hτ_a hy_a, hTri_sub_Δ t_b ht_b_star τ_b hτ_b hy_b⟩
        let I_a : Finset (Fin 4) := Finset.univ.filter (fun i => idxOf t_a i ∈ tetFinset t_b)
        obtain ⟨_, _, hInj_a, _⟩ := hTet_nondeg t_a ht_a
        have hI_a_set : (tetVtx (tetOf t_a)) '' (I_a : Set (Fin 4)) =
            K₁.pos '' ((tetFinset t_a ∩ tetFinset t_b : Finset (Fin K₁.n)) : Set (Fin K₁.n)) := by
          ext z
          simp only [I_a, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_inter]
          constructor
          · rintro ⟨i, hi_b, rfl⟩
            exact ⟨idxOf t_a i, ⟨by rw [← hIdx_img t_a]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _), hi_b⟩,
              by rw [hVtx_eq_comp]; rfl⟩
          · rintro ⟨u, ⟨hu_a, hu_b⟩, rfl⟩
            rw [← hIdx_img t_a] at hu_a
            rcases Finset.mem_image.mp hu_a with ⟨i, _, rfl⟩
            exact ⟨i, hu_b, by rw [hVtx_eq_comp]; rfl⟩
        have hy_Ia : y ∈ convexHull ℝ ((tetVtx (tetOf t_a)) '' (I_a : Set (Fin 4))) := by
          rw [hI_a_set, ← (hTetInter_hull t_a ht_a t_b ht_b).1]; exact hy_inter
        rw [hSubHull_eq t_a ht_a I_a] at hy_Ia
        have hT7_a := (hSys_star t_a ht_a_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ_a hτ_a
        have hp_Ia : τ_a.2.1 ∈ convexHull ℝ ((tetVtx (tetOf t_a)) '' (I_a : Set (Fin 4))) := by
          rw [hSubHull_eq t_a ht_a I_a]
          refine ⟨hT7_a.2.1, fun k hk => ?_⟩
          have hz := hy_Ia.2 k hk
          rw [← hy_eq, hTetLam_combo (tetOf t_a) k a_a b_a _ _ hab_sum] at hz
          have h1 := (hDelta_iff t_a ht_a τ_a.2.1).1.mp hT7_a.2.1 k
          have h2 := (hDelta_iff t_a ht_a τ_a.2.2).1.mp hT7_a.2.2.1 k
          nlinarith
        have hq_Ia : τ_a.2.2 ∈ convexHull ℝ ((tetVtx (tetOf t_a)) '' (I_a : Set (Fin 4))) := by
          rw [hSubHull_eq t_a ht_a I_a]
          refine ⟨hT7_a.2.2.1, fun k hk => ?_⟩
          have hz := hy_Ia.2 k hk
          rw [← hy_eq, hTetLam_combo (tetOf t_a) k a_a b_a _ _ hab_sum] at hz
          have h1 := (hDelta_iff t_a ht_a τ_a.2.1).1.mp hT7_a.2.1 k
          have h2 := (hDelta_iff t_a ht_a τ_a.2.2).1.mp hT7_a.2.2.1 k
          nlinarith
        rw [hI_a_set, ← (hTetInter_hull t_a ht_a t_b ht_b).1] at hp_Ia hq_Ia
        have hCarr_a := (hSys_star t_a ht_a_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hLp : max (min (ℓ_A_of t_a τ_a.2.1) (ℓ_B_of t_a τ_a.2.1)) (ℓ_C_of t_a τ_a.2.1) = 0 := by
          have hc : τ_a.2.1 ∈ annSurfCarrier (trisOf t_a) := ⟨τ_a, hτ_a, subset_convexHull ℝ _ (by simp)⟩
          rw [hCarr_a] at hc; exact hc.2
        have hLq : max (min (ℓ_A_of t_a τ_a.2.2) (ℓ_B_of t_a τ_a.2.2)) (ℓ_C_of t_a τ_a.2.2) = 0 := by
          have hc : τ_a.2.2 ∈ annSurfCarrier (trisOf t_a) := ⟨τ_a, hτ_a, subset_convexHull ℝ _ (by simp)⟩
          rw [hCarr_a] at hc; exact hc.2
        let f := tetFinset t_a ∩ tetFinset t_b
        have hf_card : f.card = 3 :=
          hShared_edge_face t_a ht_a_star t_b ht_b_star hne τ_a.2.1 hp_Ia τ_a.2.2 hq_Ia
            (hTri_edges_ne t_a ht_a_star τ_a hτ_a).2.1 hLp hLq
        have hSeg_f : segment ℝ τ_a.2.1 τ_a.2.2 ⊆ convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))) := by
          rw [← convexHull_pair, ← (hTetInter_hull t_a ht_a t_b ht_b).1]
          refine convexHull_min ?_ (by rw [(hTetInter_hull t_a ht_a t_b ht_b).1]; exact convex_convexHull ℝ _)
          rintro z (rfl | rfl)
          · exact hp_Ia
          · exact hq_Ia
        obtain ⟨m_a, _, _, hHull_ma⟩ := hFaceIdx_of_finset t_a ht_a f hf_card Finset.inter_subset_left
        obtain ⟨m_b, _, _, hHull_mb⟩ := hFaceIdx_of_finset t_b ht_b f hf_card Finset.inter_subset_right
        have hBdry_a : (τ_a.2.1, τ_a.2.2) ∈ annBdryEdges (trisOf t_a) :=
          hIntraTet_noncancel t_a ht_a_star τ_a hτ_a m_a (hHull_ma.symm ▸ hSeg_f)
        have hBdry_b : (τ_a.2.2, τ_a.2.1) ∈ annBdryEdges (trisOf t_b) :=
          (hCrossTet_cancel t_a ht_a_star t_b ht_b_star hne f hf_card
            Finset.inter_subset_left Finset.inter_subset_right (τ_a.2.1, τ_a.2.2) hBdry_a hSeg_f).2
        have hDir_b : (τ_a.2.2, τ_a.2.1) ∈ annDirEdges (trisOf t_b) :=
          (hMem_bdryEdges _ _).mp hBdry_b |>.1
        rcases List.mem_flatMap.mp hDir_b with ⟨τ_bs, hτ_bs, hMem_bs⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem_bs
        have hT7_b := (hSys_star t_b ht_b_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hApex_bs_pos : 0 < tetLam (tetOf t_b) m_b τ_bs.1 :=
          (hDelta_iff t_b ht_b τ_bs.1).2.mp (hT7_b τ_bs hτ_bs).1 m_b
        have hp_mb_zero : tetLam (tetOf t_b) m_b τ_a.2.1 = 0 :=
          ((hFaceHull_iff t_b ht_b m_b τ_a.2.1).mp (hHull_mb.symm ▸ hSeg_f (left_mem_segment ℝ _ _))).2
        have hq_mb_zero : tetLam (tetOf t_b) m_b τ_a.2.2 = 0 :=
          ((hFaceHull_iff t_b ht_b m_b τ_a.2.2).mp (hHull_mb.symm ▸ hSeg_f (right_mem_segment ℝ _ _))).2
        have hτ_bs_eq : τ_bs.2.1 = τ_a.2.2 ∧ τ_bs.2.2 = τ_a.2.1 := by
          rcases hMem_bs with h1 | h2 | h3
          · have hq_eq : τ_a.2.2 = τ_bs.1 := (Prod.mk.inj h1).1
            rw [← hq_eq, hq_mb_zero] at hApex_bs_pos; linarith
          · exact ⟨(Prod.mk.inj h2).1.symm, (Prod.mk.inj h2).2.symm⟩
          · have hp_eq : τ_a.2.1 = τ_bs.1 := (Prod.mk.inj h3).2
            rw [← hp_eq, hp_mb_zero] at hApex_bs_pos; linarith
        have hy_bs : y ∈ annTriSet τ_bs := by
          rw [← hy_eq]
          exact convex_convexHull ℝ _
            (subset_convexHull ℝ _ (by simp [hτ_bs_eq.2]))
            (subset_convexHull ℝ _ (by simp [hτ_bs_eq.1]))
            (le_of_lt ha_pos) (le_of_lt hb_pos) hab_sum
        have hT5_b := (hSys_star t_b ht_b_star).2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ_bs hτ_bs τ_b hτ_b
        have hy_inter_b : y ∈ annTriSet τ_bs ∩ annTriSet τ_b := ⟨hy_bs, hy_b⟩
        rw [hT5_b] at hy_inter_b
        let V_b : Set R3 := {τ_b.1, τ_b.2.1, τ_b.2.2}
        let X₀ : Set R3 := ({τ_a.2.1, τ_a.2.2} : Set R3) ∩ V_b
        have hSub_ins : ({τ_bs.1, τ_bs.2.1, τ_bs.2.2} : Set R3) ∩ V_b ⊆ insert τ_bs.1 X₀ := by
          rintro z ⟨hz₁, hz₂⟩
          rw [hτ_bs_eq.1, hτ_bs_eq.2] at hz₁
          rcases hz₁ with rfl | rfl | rfl
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ ⟨Or.inr rfl, hz₂⟩
          · exact Set.mem_insert_of_mem _ ⟨Or.inl rfl, hz₂⟩
        have hy_ins : y ∈ convexHull ℝ (insert τ_bs.1 X₀) :=
          convexHull_mono hSub_ins hy_inter_b
        have hy_mb_zero : tetLam (tetOf t_b) m_b y = 0 := by
          rw [← hy_eq, hTetLam_combo (tetOf t_b) m_b a_a b_a _ _ hab_sum, hp_mb_zero, hq_mb_zero]; ring
        have hX₀_ne : X₀.Nonempty := by
          by_contra hEmpty
          have hSub_s : insert τ_bs.1 X₀ ⊆ {τ_bs.1} := by
            rintro w (rfl | hw)
            · rfl
            · exact absurd ⟨w, hw⟩ hEmpty
          have hy_bs1 : y ∈ convexHull ℝ ({τ_bs.1} : Set R3) := convexHull_mono hSub_s hy_ins
          rw [convexHull_singleton, Set.mem_singleton_iff] at hy_bs1
          rw [hy_bs1] at hy_mb_zero
          linarith
        obtain ⟨z, hz_X₀, α, β, hα_ge, _, hαβ, hy_z⟩ := hHull_insert_seg τ_bs.1 X₀ hX₀_ne y hy_ins
        have hz_mb_zero : tetLam (tetOf t_b) m_b z = 0 := by
          have hz_seg : z ∈ segment ℝ τ_a.2.1 τ_a.2.2 := by
            rw [← convexHull_pair]
            exact convexHull_mono Set.inter_subset_left hz_X₀
          exact ((hFaceHull_iff t_b ht_b m_b z).mp (hHull_mb.symm ▸ hSeg_f hz_seg)).2
        have hα_zero : α = 0 := by
          have hl := hy_mb_zero
          rw [← hy_z, hTetLam_combo (tetOf t_b) m_b α β _ _ hαβ, hz_mb_zero, mul_zero, add_zero] at hl
          exact (mul_eq_zero.mp hl).resolve_right (ne_of_gt hApex_bs_pos)
        have hβ_one : β = 1 := by linarith
        have hy_eq_z : y = z := by rw [← hy_z, hα_zero, hβ_one, zero_smul, one_smul, zero_add]
        rw [hy_eq_z]
        refine convexHull_mono ?_ hz_X₀
        rintro w ⟨hw₁, hw₂⟩
        exact ⟨by rcases hw₁ with rfl | rfl <;> simp, hw₂⟩
      intro τ₁ hτ₁_S τ₂ hτ₂_S
      rcases List.mem_flatMap.mp hτ₁_S with ⟨t₁, ht₁_star, hτ₁⟩
      rcases List.mem_flatMap.mp hτ₂_S with ⟨t₂, ht₂_star, hτ₂⟩
      by_cases hEq_t : t₁ = t₂
      · subst hEq_t
        exact (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ₁ hτ₁ τ₂ hτ₂
      · refine Set.Subset.antisymm ?_
          (Set.subset_inter (convexHull_mono Set.inter_subset_left)
            (convexHull_mono Set.inter_subset_right))
        rintro y ⟨hy₁, hy₂⟩
        have ht₁ : t₁ ∈ K₁.tets := hstar_sub_tets t₁ ht₁_star
        have ht₂ : t₂ ∈ K₁.tets := hstar_sub_tets t₂ ht₂_star
        have hy_Δ₁ : y ∈ polyCellSet (tetCell (tetOf t₁)) := hTri_sub_Δ t₁ ht₁_star τ₁ hτ₁ hy₁
        have hy_Δ₂ : y ∈ polyCellSet (tetCell (tetOf t₂)) := hTri_sub_Δ t₂ ht₂_star τ₂ hτ₂ hy₂
        have hy_not_int₁ : y ∉ interior (polyCellSet (tetCell (tetOf t₁))) := fun hint =>
          Set.disjoint_left.mp ((hTetInter_hull t₁ ht₁ t₂ ht₂).2 hEq_t).2 hint hy_Δ₂
        have hy_not_int₂ : y ∉ interior (polyCellSet (tetCell (tetOf t₂))) := fun hint =>
          Set.disjoint_left.mp ((hTetInter_hull t₂ ht₂ t₁ ht₁).2 (Ne.symm hEq_t)).2 hint hy_Δ₁
        have hT7₁ := (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ₁ hτ₁
        have hT7₂ := (hSys_star t₂ ht₂_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ₂ hτ₂
        have hy_seg₁ : y ∈ segment ℝ τ₁.2.1 τ₁.2.2 := by
          have hm : y ∈ annTriSet τ₁ ∩ (polyCellSet (tetCell (tetOf t₁)) \
              interior (polyCellSet (tetCell (tetOf t₁)))) := ⟨hy₁, hy_Δ₁, hy_not_int₁⟩
          rw [hT7₁.2.2.2.1] at hm; exact hm.1
        have hy_seg₂ : y ∈ segment ℝ τ₂.2.1 τ₂.2.2 := by
          have hm : y ∈ annTriSet τ₂ ∩ (polyCellSet (tetCell (tetOf t₂)) \
              interior (polyCellSet (tetCell (tetOf t₂)))) := ⟨hy₂, hy_Δ₂, hy_not_int₂⟩
          rw [hT7₂.2.2.2.1] at hm; exact hm.1
        rcases hy_seg₁ with ⟨a₁, b₁, ha₁, hb₁, hab₁, hy_eq₁⟩
        rcases hy_seg₂ with ⟨a₂, b₂, ha₂, hb₂, hab₂, hy_eq₂⟩
        rcases eq_or_lt_of_le ha₁ with rfl | ha₁_pos
        · have hb₁_one : b₁ = 1 := by linarith
          have hy_v₁ : y ∈ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) := by
            rw [← hy_eq₁, hb₁_one]; simp
          rcases eq_or_lt_of_le ha₂ with rfl | ha₂_pos
          · have hb₂_one : b₂ = 1 := by linarith
            exact subset_convexHull ℝ _ ⟨hy_v₁, by rw [← hy_eq₂, hb₂_one]; simp⟩
          · rcases eq_or_lt_of_le hb₂ with rfl | hb₂_pos
            · have ha₂_one : a₂ = 1 := by linarith
              exact subset_convexHull ℝ _ ⟨hy_v₁, by rw [← hy_eq₂, ha₂_one]; simp⟩
            · rw [Set.inter_comm]
              exact H_open t₂ ht₂_star t₁ ht₁_star (Ne.symm hEq_t) τ₂ hτ₂ τ₁ hτ₁ y hy₁
                a₂ b₂ ha₂_pos hb₂_pos hab₂ hy_eq₂
        · rcases eq_or_lt_of_le hb₁ with rfl | hb₁_pos
          · have ha₁_one : a₁ = 1 := by linarith
            have hy_v₁ : y ∈ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) := by
              rw [← hy_eq₁, ha₁_one]; simp
            rcases eq_or_lt_of_le ha₂ with rfl | ha₂_pos
            · have hb₂_one : b₂ = 1 := by linarith
              exact subset_convexHull ℝ _ ⟨hy_v₁, by rw [← hy_eq₂, hb₂_one]; simp⟩
            · rcases eq_or_lt_of_le hb₂ with rfl | hb₂_pos
              · have ha₂_one : a₂ = 1 := by linarith
                exact subset_convexHull ℝ _ ⟨hy_v₁, by rw [← hy_eq₂, ha₂_one]; simp⟩
              · rw [Set.inter_comm]
                exact H_open t₂ ht₂_star t₁ ht₁_star (Ne.symm hEq_t) τ₂ hτ₂ τ₁ hτ₁ y hy₁
                  a₂ b₂ ha₂_pos hb₂_pos hab₂ hy_eq₂
          · exact H_open t₁ ht₁_star t₂ ht₂_star hEq_t τ₁ hτ₁ τ₂ hτ₂ y hy₂
              a₁ b₁ ha₁_pos hb₁_pos hab₁ hy_eq₁

  
  have hBdryEdgeRad :
      (∀ e ∈ annBdryEdges S,
        ∃ t₁ ∈ starTets, ∃ τ ∈ trisOf t₁,
          e = (τ.2.1, τ.2.2) ∧
          ((∀ y ∈ segment ℝ e.1 e.2, plTorusDist (Φ_col y) = r₁) ∨
           (∀ y ∈ segment ℝ e.1 e.2, plTorusDist (Φ_col y) = r₂))) ∧
      (∀ t₁ ∈ starTets, ∀ τ ∈ trisOf t₁,
        ((∀ y ∈ segment ℝ τ.2.1 τ.2.2, plTorusDist (Φ_col y) = r₁) ∨
         (∀ y ∈ segment ℝ τ.2.1 τ.2.2, plTorusDist (Φ_col y) = r₂)) →
        (τ.2.1, τ.2.2) ∈ annBdryEdges S) := by
    have hDir_eq : annDirEdges S = starTets.flatMap (fun t => annDirEdges (trisOf t)) := by
      unfold annDirEdges; dsimp only [S]; rw [List.flatMap_assoc]
    constructor
    · intro e he_S
      obtain ⟨he_dir_S, he_not_rev_S⟩ := (hMem_bdryEdges S e).mp he_S
      rw [hDir_eq] at he_dir_S
      rcases List.mem_flatMap.mp he_dir_S with ⟨t₁, ht₁_star, he_dir₁⟩
      have ht₁ : t₁ ∈ K₁.tets := hstar_sub_tets t₁ ht₁_star
      have he_not_rev₁ : (e.2, e.1) ∉ annDirEdges (trisOf t₁) := fun hrev =>
        he_not_rev_S (by rw [hDir_eq]; exact List.mem_flatMap.mpr ⟨t₁, ht₁_star, hrev⟩)
      have he_bdry₁ : e ∈ annBdryEdges (trisOf t₁) :=
        (hMem_bdryEdges _ _).mpr ⟨he_dir₁, he_not_rev₁⟩
      have hT7₁ := (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨m₁, hi_m₁, hj_m₁, _, hSeg_m₁, _, _⟩ := (hT9_clean t₁ ht₁_star e).mp he_bdry₁
      rcases List.mem_flatMap.mp he_dir₁ with ⟨τ, hτ, hMem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      have hApex_pos : 0 < tetLam (tetOf t₁) m₁ τ.1 :=
        (hDelta_iff t₁ ht₁ τ.1).2.mp (hT7₁ τ hτ).1 m₁
      have he1_zero : tetLam (tetOf t₁) m₁ e.1 = 0 :=
        ((hFaceHull_iff t₁ ht₁ m₁ e.1).mp (hSeg_m₁ (left_mem_segment ℝ _ _))).2
      have he2_zero : tetLam (tetOf t₁) m₁ e.2 = 0 :=
        ((hFaceHull_iff t₁ ht₁ m₁ e.2).mp (hSeg_m₁ (right_mem_segment ℝ _ _))).2
      have he_eq : e = (τ.2.1, τ.2.2) := by
        rcases hMem with h1 | h2 | h3
        · have h := (Prod.mk.inj h1).1; rw [← h, he1_zero] at hApex_pos; linarith
        · exact h2
        · have h := (Prod.mk.inj h3).2; rw [← h, he2_zero] at hApex_pos; linarith
      obtain ⟨_, _, hInj₁, _⟩ := hTet_nondeg t₁ ht₁
      let f := (Finset.univ.erase m₁).image (idxOf t₁)
      have hf_card : f.card = 3 := by
        dsimp only [f]
        rw [Finset.card_image_of_injective _ hInj₁,
          Finset.card_erase_of_mem (Finset.mem_univ m₁), Finset.card_fin]
      have hf_sub₁ : f ⊆ tetFinset t₁ := by
        rw [← hIdx_img t₁]; exact Finset.image_subset_image (Finset.erase_subset _ _)
      rcases hi_m₁ with ⟨i₀, hi₀_er, hi₀_true⟩
      rcases hj_m₁ with ⟨j₀, hj₀_er, hj₀_false⟩
      have hf_V0 : (f ∩ V_S₁).Nonempty :=
        ⟨idxOf t₁ i₀, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hi₀_er,
          @of_decide_eq_true _ (Classical.propDecidable _) hi₀_true⟩⟩
      have hf_not_V0 : ¬ (f ⊆ V_S₁) := fun hsub =>
        @of_decide_eq_false _ (Classical.propDecidable _) hj₀_false
          (hsub (Finset.mem_image_of_mem _ hj₀_er))
      have hHull_f : convexHull ℝ ((tetVtx (tetOf t₁)) '' ((Finset.univ.erase m₁ : Finset (Fin 4)) : Set (Fin 4))) =
          convexHull ℝ (K₁.pos '' (f : Set (Fin K₁.n))) := by
        congr 1
        rw [← Finset.coe_image, ← Finset.coe_image, Finset.image_image, hVtx_eq_comp]
      obtain ⟨_, _, hDich⟩ := hMixedFace_dichotomy t₁ ht₁_star f hf_card hf_sub₁ hf_V0 hf_not_V0
      rcases hDich with ⟨_, hRad_f⟩ | ⟨t', ht'_star, ht'_ne, hf_sub', _, _⟩
      · refine ⟨t₁, ht₁_star, τ, hτ, he_eq, ?_⟩
        rw [hHull_f] at hSeg_m₁
        rcases hRad_f with hr₁ | hr₂
        · exact Or.inl fun y hy => hr₁ y (hSeg_m₁ hy)
        · exact Or.inr fun y hy => hr₂ y (hSeg_m₁ hy)
      · exfalso
        have hRev' : (e.2, e.1) ∈ annBdryEdges (trisOf t') :=
          (hCrossTet_cancel t₁ ht₁_star t' ht'_star ht'_ne.symm f hf_card hf_sub₁ hf_sub'
            e he_bdry₁ (hHull_f ▸ hSeg_m₁)).2
        exact he_not_rev_S (by
          rw [hDir_eq]
          exact List.mem_flatMap.mpr ⟨t', ht'_star, (hMem_bdryEdges _ _).mp hRev' |>.1⟩)
    · intro t₁ ht₁_star τ hτ hRad_seg
      have ht₁ : t₁ ∈ K₁.tets := hstar_sub_tets t₁ ht₁_star
      obtain ⟨hPos₁, _, _, _⟩ := hTet_nondeg t₁ ht₁
      have hDet₁_ne : tetDet (tetOf t₁) ≠ 0 := ne_of_gt hPos₁
      have hT7₁ := (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ
      have hCarr₁ := (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      let M : R3 := (1 / 2 : ℝ) • τ.2.1 + (1 / 2 : ℝ) • τ.2.2
      have hM_seg : M ∈ segment ℝ τ.2.1 τ.2.2 := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      have hM_not_intW : M ∉ interior W_core := by
        intro hInt
        rw [hInt_Wcore] at hInt
        rcases hRad_seg with h1 | h2
        · have hm := h1 M hM_seg; linarith [hInt.2.1]
        · have hm := h2 M hM_seg; linarith [hInt.2.2]
      have hM_not_intΔ : M ∉ interior (polyCellSet (tetCell (tetOf t₁))) := fun hInt =>
        hM_not_intW (interior_mono (hSub_Wcore t₁ ht₁) hInt)
      have hM_Δ : M ∈ polyCellSet (tetCell (tetOf t₁)) :=
        hTri_sub_Δ t₁ ht₁_star τ hτ (convex_convexHull ℝ _
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
          (by norm_num) (by norm_num) (by norm_num))
      have hNot_all_pos : ¬ ∀ i : Fin 4, 0 < tetLam (tetOf t₁) i M :=
        fun hall => hM_not_intΔ ((hDelta_iff t₁ ht₁ M).2.mpr hall)
      obtain ⟨m₁, hm₁_not_pos⟩ : ∃ m₁ : Fin 4, ¬ 0 < tetLam (tetOf t₁) m₁ M := by
        by_contra hnone
        exact hNot_all_pos fun i => by by_contra hi; exact hnone ⟨i, hi⟩
      have hm₁_M_zero : tetLam (tetOf t₁) m₁ M = 0 :=
        le_antisymm (not_lt.mp hm₁_not_pos) ((hDelta_iff t₁ ht₁ M).1.mp hM_Δ m₁)
      have hm₁_combo := hTetLam_combo (tetOf t₁) m₁ (1 / 2) (1 / 2) τ.2.1 τ.2.2 (by norm_num)
      change tetLam (tetOf t₁) m₁ M = _ at hm₁_combo
      have hm₁_p : tetLam (tetOf t₁) m₁ τ.2.1 = 0 := by
        nlinarith [hm₁_M_zero, hm₁_combo,
          (hDelta_iff t₁ ht₁ τ.2.1).1.mp hT7₁.2.1 m₁,
          (hDelta_iff t₁ ht₁ τ.2.2).1.mp hT7₁.2.2.1 m₁]
      have hm₁_q : tetLam (tetOf t₁) m₁ τ.2.2 = 0 := by
        nlinarith [hm₁_M_zero, hm₁_combo,
          (hDelta_iff t₁ ht₁ τ.2.1).1.mp hT7₁.2.1 m₁,
          (hDelta_iff t₁ ht₁ τ.2.2).1.mp hT7₁.2.2.1 m₁]
      have hSeg_Fm₁ : segment ℝ τ.2.1 τ.2.2 ⊆
          convexHull ℝ ((tetVtx (tetOf t₁)) '' ((Finset.univ.erase m₁ : Finset (Fin 4)) : Set (Fin 4))) := by
        rw [← convexHull_pair]
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro z (rfl | rfl) <;> rw [hFaceHull_iff t₁ ht₁ m₁]
        · exact ⟨hT7₁.2.1, hm₁_p⟩
        · exact ⟨hT7₁.2.2.1, hm₁_q⟩
      have hBdry₁ : (τ.2.1, τ.2.2) ∈ annBdryEdges (trisOf t₁) :=
        hIntraTet_noncancel t₁ ht₁_star τ hτ m₁ hSeg_Fm₁
      rw [hMem_bdryEdges]
      refine ⟨by rw [hDir_eq]; exact List.mem_flatMap.mpr ⟨t₁, ht₁_star, (hMem_bdryEdges _ _).mp hBdry₁ |>.1⟩,
        fun hRev_S => ?_⟩
      rw [hDir_eq] at hRev_S
      rcases List.mem_flatMap.mp hRev_S with ⟨t₂, ht₂_star, hRev₂⟩
      have ht₂_ne : t₂ ≠ t₁ := fun hEq => by
        subst hEq; exact ((hMem_bdryEdges _ _).mp hBdry₁).2 hRev₂
      have ht₂ : t₂ ∈ K₁.tets := hstar_sub_tets t₂ ht₂_star
      have hT7₂ := (hSys_star t₂ ht₂_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hpq_Δ₂ : τ.2.1 ∈ polyCellSet (tetCell (tetOf t₂)) ∧
          τ.2.2 ∈ polyCellSet (tetCell (tetOf t₂)) := by
        rcases List.mem_flatMap.mp hRev₂ with ⟨τ₂, hτ₂, hMem⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        have h7 := hT7₂ τ₂ hτ₂
        rcases hMem with h1 | h2 | h3
        · exact ⟨(Prod.mk.inj h1).2 ▸ h7.2.1, (Prod.mk.inj h1).1 ▸ interior_subset h7.1⟩
        · exact ⟨(Prod.mk.inj h2).2 ▸ h7.2.2.1, (Prod.mk.inj h2).1 ▸ h7.2.1⟩
        · exact ⟨(Prod.mk.inj h3).2 ▸ interior_subset h7.1, (Prod.mk.inj h3).1 ▸ h7.2.2.1⟩
      have hLp : max (min (ℓ_A_of t₁ τ.2.1) (ℓ_B_of t₁ τ.2.1)) (ℓ_C_of t₁ τ.2.1) = 0 := by
        have hc : τ.2.1 ∈ annSurfCarrier (trisOf t₁) := ⟨τ, hτ, subset_convexHull ℝ _ (by simp)⟩
        rw [hCarr₁] at hc; exact hc.2
      have hLq : max (min (ℓ_A_of t₁ τ.2.2) (ℓ_B_of t₁ τ.2.2)) (ℓ_C_of t₁ τ.2.2) = 0 := by
        have hc : τ.2.2 ∈ annSurfCarrier (trisOf t₁) := ⟨τ, hτ, subset_convexHull ℝ _ (by simp)⟩
        rw [hCarr₁] at hc; exact hc.2
      have hpq_ne : τ.2.1 ≠ τ.2.2 := (hTri_edges_ne t₁ ht₁_star τ hτ).2.1
      let f := tetFinset t₁ ∩ tetFinset t₂
      have hf_card : f.card = 3 :=
        hShared_edge_face t₁ ht₁_star t₂ ht₂_star (Ne.symm ht₂_ne)
          τ.2.1 ⟨hT7₁.2.1, hpq_Δ₂.1⟩ τ.2.2 ⟨hT7₁.2.2.1, hpq_Δ₂.2⟩ hpq_ne hLp hLq
      obtain ⟨m', _, hImg_m', hHull_m'⟩ := hFaceIdx_of_finset t₁ ht₁ f hf_card Finset.inter_subset_left
      have hp_m' : tetLam (tetOf t₁) m' τ.2.1 = 0 := by
        refine ((hFaceHull_iff t₁ ht₁ m' τ.2.1).mp ?_).2
        rw [hHull_m', ← (hTetInter_hull t₁ ht₁ t₂ ht₂).1]; exact ⟨hT7₁.2.1, hpq_Δ₂.1⟩
      have hq_m' : tetLam (tetOf t₁) m' τ.2.2 = 0 := by
        refine ((hFaceHull_iff t₁ ht₁ m' τ.2.2).mp ?_).2
        rw [hHull_m', ← (hTetInter_hull t₁ ht₁ t₂ ht₂).1]; exact ⟨hT7₁.2.2.1, hpq_Δ₂.2⟩
      have hm'_eq : m' = m₁ :=
        (hStarTet_roots t₁ ht₁_star).2.2 m' m₁ τ.2.1 hT7₁.2.1 τ.2.2 hT7₁.2.2.1
          hpq_ne hLp hLq hp_m' hq_m' hm₁_p hm₁_q
      subst m'
      obtain ⟨⟨i₀, hi₀_er, hi₀_t⟩, ⟨j₀, hj₀_er, hj₀_f⟩⟩ :=
        (hStarTet_roots t₁ ht₁_star).1 (Finset.univ.erase m₁)
          ⟨τ.2.1, hSeg_Fm₁ (left_mem_segment ℝ _ _), hLp⟩
      have hf_V0 : (f ∩ V_S₁).Nonempty :=
        ⟨idxOf t₁ i₀, Finset.mem_inter.mpr ⟨by rw [← hImg_m']; exact Finset.mem_image_of_mem _ hi₀_er,
          @of_decide_eq_true _ (Classical.propDecidable _) hi₀_t⟩⟩
      have hf_not_V0 : ¬ (f ⊆ V_S₁) := fun hsub =>
        @of_decide_eq_false _ (Classical.propDecidable _) hj₀_f
          (hsub (by rw [← hImg_m']; exact Finset.mem_image_of_mem _ hj₀_er))
      obtain ⟨_, ⟨g_r, hg_r⟩, _⟩ := hTet_col t₁ ht₁
      have hBounds_gr : ∀ y ∈ polyCellSet (tetCell (tetOf t₁)), r₁ ≤ g_r y ∧ g_r y ≤ r₂ := by
        intro y hy
        have hy_W := hSub_Wcore t₁ ht₁ hy
        have heq : plTorusDist (Φ_col y) = g_r y := hg_r hy
        rw [← heq]; exact ⟨hy_W.2.1, hy_W.2.2⟩
      have hgr_expand : ∀ x : R3,
          g_r x = ∑ i : Fin 4, tetLam (tetOf t₁) i x * g_r (tetVtx (tetOf t₁) i) := by
        intro x
        have hdiff : g_r x - g_r (tetVtx (tetOf t₁) 0) =
            ∑ i : Fin 4, tetLam (tetOf t₁) i x *
              (g_r (tetVtx (tetOf t₁) i) - g_r (tetVtx (tetOf t₁) 0)) := by
          have hx_sub : x - tetVtx (tetOf t₁) 0 =
              ∑ i : Fin 4, (tetLam (tetOf t₁) i x) • (tetVtx (tetOf t₁) i - tetVtx (tetOf t₁) 0) := by
            simp_rw [smul_sub]
            rw [Finset.sum_sub_distrib, hTetLam_reconstruct (tetOf t₁) hDet₁_ne x,
              ← Finset.sum_smul, hTetLam_sum, one_smul]
          rw [hAffDiff g_r x (tetVtx (tetOf t₁) 0), hx_sub, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, smul_eq_mul, ← hAffDiff]
        have hsum1 := hTetLam_sum (tetOf t₁) x
        calc g_r x
            = (g_r x - g_r (tetVtx (tetOf t₁) 0)) + 1 * g_r (tetVtx (tetOf t₁) 0) := by ring
          _ = (∑ i : Fin 4, tetLam (tetOf t₁) i x * (g_r (tetVtx (tetOf t₁) i) - g_r (tetVtx (tetOf t₁) 0))) +
              (∑ i : Fin 4, tetLam (tetOf t₁) i x) * g_r (tetVtx (tetOf t₁) 0) := by rw [hdiff, hsum1]
          _ = ∑ i : Fin 4, tetLam (tetOf t₁) i x * g_r (tetVtx (tetOf t₁) i) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
      have h_vtx_Δ : ∀ i : Fin 4, tetVtx (tetOf t₁) i ∈ polyCellSet (tetCell (tetOf t₁)) := by
        intro i; rw [hVtx_eq_comp, Function.comp_apply]
        exact hSub_Δ t₁ ht₁ (idxOf t₁ i) (by rw [← hIdx_img t₁]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hSum4_zero : ∀ (q : Fin 4 → ℝ), (∀ i : Fin 4, 0 ≤ q i) →
          (∑ i : Fin 4, q i = 0) → ∀ j : Fin 4, q j = 0 := by
        intro q hq_ge hq_sum j
        rw [Fin.sum_univ_four] at hq_sum
        have h0 := hq_ge 0; have h1 := hq_ge 1; have h2 := hq_ge 2; have h3 := hq_ge 3
        fin_cases j
        · change q 0 = 0; linarith
        · change q 1 = 0; linarith
        · change q 2 = 0; linarith
        · change q 3 = 0; linarith
      have hVtx_r1 : (∀ y ∈ segment ℝ τ.2.1 τ.2.2, plTorusDist (Φ_col y) = r₁) →
          ∀ j ∈ Finset.univ.erase m₁, g_r (tetVtx (tetOf t₁) j) = r₁ := by
        intro hseg1 j hj
        have hjm : j ≠ m₁ := (Finset.mem_erase.mp hj).1
        have hZero_at : ∀ x ∈ polyCellSet (tetCell (tetOf t₁)), g_r x = r₁ →
            g_r (tetVtx (tetOf t₁) j) ≠ r₁ → tetLam (tetOf t₁) j x = 0 := by
          intro x hx_Δ hgx hne
          let q : Fin 4 → ℝ := fun i => tetLam (tetOf t₁) i x * (g_r (tetVtx (tetOf t₁) i) - r₁)
          have hq_ge : ∀ i : Fin 4, 0 ≤ q i := fun i =>
            mul_nonneg ((hDelta_iff t₁ ht₁ x).1.mp hx_Δ i)
              (sub_nonneg.mpr (hBounds_gr _ (h_vtx_Δ i)).1)
          have hq_sum : ∑ i : Fin 4, q i = 0 := by
            dsimp only [q]
            simp_rw [mul_sub]
            rw [Finset.sum_sub_distrib, ← hgr_expand x, ← Finset.sum_mul,
              hTetLam_sum (tetOf t₁) x, one_mul, hgx, sub_self]
          have hqj : q j = 0 := hSum4_zero q hq_ge hq_sum j
          exact (mul_eq_zero.mp hqj).resolve_right (sub_ne_zero.mpr hne)
        have hgp1 : g_r τ.2.1 = r₁ := (hg_r hT7₁.2.1).symm.trans (hseg1 _ (left_mem_segment ℝ _ _))
        have hgq1 : g_r τ.2.2 = r₁ := (hg_r hT7₁.2.2.1).symm.trans (hseg1 _ (right_mem_segment ℝ _ _))
        by_contra hne_r1
        exact hjm ((hStarTet_roots t₁ ht₁_star).2.2 j m₁ τ.2.1 hT7₁.2.1 τ.2.2 hT7₁.2.2.1
          hpq_ne hLp hLq (hZero_at τ.2.1 hT7₁.2.1 hgp1 hne_r1)
          (hZero_at τ.2.2 hT7₁.2.2.1 hgq1 hne_r1) hm₁_p hm₁_q)
      have hVtx_r2 : (∀ y ∈ segment ℝ τ.2.1 τ.2.2, plTorusDist (Φ_col y) = r₂) →
          ∀ j ∈ Finset.univ.erase m₁, g_r (tetVtx (tetOf t₁) j) = r₂ := by
        intro hseg2 j hj
        have hjm : j ≠ m₁ := (Finset.mem_erase.mp hj).1
        have hZero_at : ∀ x ∈ polyCellSet (tetCell (tetOf t₁)), g_r x = r₂ →
            g_r (tetVtx (tetOf t₁) j) ≠ r₂ → tetLam (tetOf t₁) j x = 0 := by
          intro x hx_Δ hgx hne
          let q : Fin 4 → ℝ := fun i => tetLam (tetOf t₁) i x * (r₂ - g_r (tetVtx (tetOf t₁) i))
          have hq_ge : ∀ i : Fin 4, 0 ≤ q i := fun i =>
            mul_nonneg ((hDelta_iff t₁ ht₁ x).1.mp hx_Δ i)
              (sub_nonneg.mpr (hBounds_gr _ (h_vtx_Δ i)).2)
          have hq_sum : ∑ i : Fin 4, q i = 0 := by
            dsimp only [q]
            simp_rw [mul_sub]
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hTetLam_sum (tetOf t₁) x,
              one_mul, ← hgr_expand x, hgx, sub_self]
          have hqj : q j = 0 := hSum4_zero q hq_ge hq_sum j
          exact (mul_eq_zero.mp hqj).resolve_right (sub_ne_zero.mpr hne.symm)
        have hgp2 : g_r τ.2.1 = r₂ := (hg_r hT7₁.2.1).symm.trans (hseg2 _ (left_mem_segment ℝ _ _))
        have hgq2 : g_r τ.2.2 = r₂ := (hg_r hT7₁.2.2.1).symm.trans (hseg2 _ (right_mem_segment ℝ _ _))
        by_contra hne_r2
        exact hjm ((hStarTet_roots t₁ ht₁_star).2.2 j m₁ τ.2.1 hT7₁.2.1 τ.2.2 hT7₁.2.2.1
          hpq_ne hLp hLq (hZero_at τ.2.1 hT7₁.2.1 hgp2 hne_r2)
          (hZero_at τ.2.2 hT7₁.2.2.1 hgq2 hne_r2) hm₁_p hm₁_q)
      obtain ⟨_, _, hDich⟩ := hMixedFace_dichotomy t₁ ht₁_star f hf_card
        Finset.inter_subset_left hf_V0 hf_not_V0
      rcases hDich with ⟨hOnly₁, _⟩ | ⟨_, _, _, _, _, p_star, hp_f, hp_open⟩
      · exact ht₂_ne (hOnly₁ t₂ ht₂_star Finset.inter_subset_right)
      · have hp_Fm₁ : p_star ∈ convexHull ℝ ((tetVtx (tetOf t₁)) ''
            ((Finset.univ.erase m₁ : Finset (Fin 4)) : Set (Fin 4))) := by
          rwa [hHull_m']
        have hp_Δ₁ : p_star ∈ polyCellSet (tetCell (tetOf t₁)) :=
          ((hFaceHull_iff t₁ ht₁ m₁ p_star).mp hp_Fm₁).1
        rcases hRad_seg with hseg1 | hseg2
        · have hConst : p_star ∈ ({z : R3 | g_r z = r₁} : Set R3) := by
            refine convexHull_min ?_ (fun x hx y hy a b _ _ hab => by
              change g_r (a • x + b • y) = r₁
              change g_r x = r₁ at hx; change g_r y = r₁ at hy
              rw [hAffCombo2 g_r a b x y hab, hx, hy, smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul]) hp_Fm₁
            rintro z ⟨j, hj, rfl⟩
            exact hVtx_r1 hseg1 j hj
          change g_r p_star = r₁ at hConst
          have hgp : plTorusDist (Φ_col p_star) = g_r p_star := hg_r hp_Δ₁
          linarith [hp_open.1]
        · have hConst : p_star ∈ ({z : R3 | g_r z = r₂} : Set R3) := by
            refine convexHull_min ?_ (fun x hx y hy a b _ _ hab => by
              change g_r (a • x + b • y) = r₂
              change g_r x = r₂ at hx; change g_r y = r₂ at hy
              rw [hAffCombo2 g_r a b x y hab, hx, hy, smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul]) hp_Fm₁
            rintro z ⟨j, hj, rfl⟩
            exact hVtx_r2 hseg2 j hj
          change g_r p_star = r₂ at hConst
          have hgp : plTorusDist (Φ_col p_star) = g_r p_star := hg_r hp_Δ₁
          linarith [hp_open.2]

  
  
  
  have hr₁_gt_qtr : 1 / 4 < r₁ := by linarith
  have hr_a_gt : r₁' < csus_rA r₁' δ_col := by unfold csus_rA; linarith
  have hr_ab : csus_rA r₁' δ_col < csus_rB r₁' δ_col := by unfold csus_rA csus_rB; linarith
  have hr_b_lt : csus_rB r₁' δ_col < 5 / 16 := by unfold csus_rB; linarith
  have hr_c_gt : 7 / 16 < csus_rC r₂' δ_col := by unfold csus_rC; linarith
  have hr_cd : csus_rC r₂' δ_col < csus_rD r₂' δ_col := by unfold csus_rC csus_rD; linarith
  have hr_d_lt : csus_rD r₂' δ_col < r₂' := by unfold csus_rD; linarith
  have hr₂_lt_half : r₂ < 1 / 2 := by linarith
  let r_a := csus_rA r₁' δ_col
  let r_b := csus_rB r₁' δ_col
  let r_c := csus_rC r₂' δ_col
  let r_d := csus_rD r₂' δ_col
  have hc_s : c_s ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) := hcs_all sgn hsgn
  have hFrameBdry_r₁ : {v : R3 | v ∈ plTorusBdry r₁ ∧ 0 ≤ v 0 ∧ v 1 = c_s} =
      planarFrameBdry c_s r₁ :=
    (hFrame c_s hc_s).2 r₁ (by linarith) (by linarith)
  have hFrameBdry_r₂ : {u : R3 | u ∈ plTorusBdry r₂ ∧ 0 ≤ u 0 ∧ u 1 = c_s} =
      planarFrameBdry c_s r₂ :=
    (hFrame c_s hc_s).2 r₂ (by linarith) (by linarith)

  have hSeg_sub_carr : ∀ t₁ ∈ starTets, ∀ τ ∈ trisOf t₁, ∀ y ∈ segment ℝ τ.2.1 τ.2.2,
      y ∈ W_core ∧
      csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ y ≤ 3 / 4 ∧
      csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp y = sgn * (1 / 2) := by
    intro t₁ ht₁_star τ hτ y hy_seg
    have hy_tri : y ∈ annTriSet τ := by
      rw [← convexHull_pair] at hy_seg
      exact convexHull_mono (by rintro z (rfl | rfl) <;> simp) hy_seg
    have hy_S : y ∈ annSurfCarrier S :=
      ⟨τ, List.mem_flatMap.mpr ⟨t₁, ht₁_star, hτ⟩, hy_tri⟩
    rwa [hSys_carr] at hy_S

  
  have hC3 : ∀ y ∈ annBdryCarrier S,
      plTorusDist (Φ_col y) = r₁ ∨ plTorusDist (Φ_col y) = r₂ := by
    rintro y ⟨e, he, hy_seg⟩
    obtain ⟨_, _, _, _, _, hRad⟩ := hBdryEdgeRad.1 e he
    rcases hRad with hr₁ | hr₂
    · exact Or.inl (hr₁ y hy_seg)
    · exact Or.inr (hr₂ y hy_seg)

  
  have hCoverBdry : ∀ (r_star : ℝ) (β_star : R3 → R3) (P_zone : R3 → Prop),
      1 / 4 < r_star → r_star < 1 / 2 →
      (r_star = r₁ ∨ r_star = r₂) →
      (∀ w ∈ planarFrameBdry c_s r_star,
        β_star w ∈ W_core ∧ Φ_col (β_star w) = w ∧ P_zone (β_star w)) →
      (∀ y ∈ W_core, P_zone y →
        (plTorusDist (Φ_col y) ≤ r_a ∨ r_d ≤ plTorusDist (Φ_col y)) ∧
        β_star (Φ_col y) = y) →
      (∀ τ ∈ S, (∃ y ∈ annTriSet τ, plTorusDist (Φ_col y) = r_star) →
        (∀ y ∈ annTriSet τ, P_zone y)) →
      ∀ v ∈ planarFrameBdry c_s r_star, β_star v ∈ annBdryCarrier S := by
    intro r_star β_star P_zone hr_lo hr_hi hr_eq hMap_w hZone_id hZone_tri v hv
    have hr_pos : 0 < r_star := by linarith
    have hFB_eq : {w : R3 | w ∈ plTorusBdry r_star ∧ 0 ≤ w 0 ∧ w 1 = c_s} =
        planarFrameBdry c_s r_star :=
      (hFrame c_s hc_s).2 r_star (by linarith) (by linarith)
    let S_zone : Finset AnnTri3 := S.toFinset.filter (fun τ =>
      @decide (∀ y ∈ annTriSet τ, P_zone y) (Classical.propDecidable _))
    let U_of : AnnTri3 → Set R3 := fun τ => Φ_col '' annTriSet τ
    have hClosed_U : ∀ τ ∈ S_zone, IsClosed (U_of τ) := by
      intro τ hτ_z
      have hτ_S : τ ∈ S := List.mem_toFinset.mp (Finset.mem_filter.mp hτ_z).1
      rcases List.mem_flatMap.mp hτ_S with ⟨t_τ, ht_τ_star, hτ_t⟩
      have ht_τ : t_τ ∈ K₁.tets := hstar_sub_tets t_τ ht_τ_star
      obtain ⟨⟨A_τ, hA_τ⟩, _⟩ := hTet_col t_τ ht_τ
      have hEq_tri : Set.EqOn Φ_col A_τ (annTriSet τ) :=
        hA_τ.mono (hTri_sub_Δ t_τ ht_τ_star τ hτ_t)
      dsimp only [U_of]
      rw [hEq_tri.image_eq]
      dsimp only [annTriSet]
      rw [AffineMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
      let p₁ := A_τ τ.1
      let p₂ := A_τ τ.2.1
      let p₃ := A_τ τ.2.2
      let K_sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      let φ_tri : ℝ × ℝ → R3 := fun ts =>
        (1 - ts.1) • p₁ + ts.1 • ((1 - ts.2) • p₂ + ts.2 • p₃)
      have hCont_φ : Continuous φ_tri :=
        ((continuous_const.sub continuous_fst).smul continuous_const).add
          (continuous_fst.smul
            (((continuous_const.sub continuous_snd).smul continuous_const).add
              (continuous_snd.smul continuous_const)))
      have hImg_φ : φ_tri '' K_sq = convexHull ℝ ({p₁, p₂, p₃} : Set R3) := by
        refine Set.Subset.antisymm ?_ ?_
        · rintro _ ⟨⟨t_c, s_c⟩, ⟨⟨ht0, ht1⟩, ⟨hs0, hs1⟩⟩, rfl⟩
          dsimp only [φ_tri] at ht0 ht1 hs0 hs1 ⊢
          have hC := convex_convexHull ℝ ({p₁, p₂, p₃} : Set R3)
          have hp₁ : p₁ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set R3) :=
            subset_convexHull ℝ ({p₁, p₂, p₃} : Set R3) (Set.mem_insert _ _)
          have hp₂ : p₂ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set R3) :=
            subset_convexHull ℝ ({p₁, p₂, p₃} : Set R3) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          have hp₃ : p₃ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set R3) :=
            subset_convexHull ℝ ({p₁, p₂, p₃} : Set R3)
              (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          exact hC hp₁ (hC hp₂ hp₃ (by linarith) hs0 (by ring)) (by linarith) ht0 (by ring)
        · intro y hy
          obtain ⟨z, hz_hull, a₁, t_c, ha₁, ht0, hat, hy_z⟩ :=
            hHull_insert_seg p₁ ({p₂, p₃} : Set R3) ⟨p₂, by simp⟩ y hy
          rw [convexHull_pair] at hz_hull
          rcases hz_hull with ⟨a₂, s_c, ha₂, hs0, has, hz_eq⟩
          refine ⟨(t_c, s_c), ⟨⟨ht0, by linarith⟩, ⟨hs0, by linarith⟩⟩, ?_⟩
          dsimp only [φ_tri]
          rw [show 1 - t_c = a₁ by linarith, show 1 - s_c = a₂ by linarith, hz_eq, hy_z]
      rw [← hImg_φ]
      exact ((isCompact_Icc.prod isCompact_Icc).image hCont_φ).isClosed
    have hCover_U : ∀ w ∈ planarFrameBdry c_s r_star, ∃ τ ∈ S_zone, w ∈ U_of τ := by
      intro w hw
      have hw_set : w ∈ {u : R3 | u ∈ plTorusBdry r_star ∧ 0 ≤ u 0 ∧ u 1 = c_s} := by
        rwa [hFB_eq]
      obtain ⟨hw_bdry, hw0, hw1⟩ := hw_set
      obtain ⟨hbw_W, hbw_Φ, hbw_P⟩ := hMap_w w hw
      have hbw_zone := (hZone_id (β_star w) hbw_W hbw_P).1
      have hbw_bic : csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ (β_star w) ≤ 3 / 4 ∧
          csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp (β_star w) = sgn * (1 / 2) := by
        refine ((hCol_slit (β_star w) hbw_W hbw_zone).2 sgn hsgn).mpr ?_
        rw [hbw_Φ]; exact ⟨hw0, hw1⟩
      have hbw_S : β_star w ∈ annSurfCarrier S := by
        rw [hSys_carr]; exact ⟨hbw_W, hbw_bic.1, hbw_bic.2⟩
      rcases hbw_S with ⟨τ, hτ_S, hbw_tri⟩
      have hτ_allP : ∀ y ∈ annTriSet τ, P_zone y :=
        hZone_tri τ hτ_S ⟨β_star w, hbw_tri, by rw [hbw_Φ]; exact hw_bdry⟩
      refine ⟨τ, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hτ_S,
        @decide_eq_true _ (Classical.propDecidable _) hτ_allP⟩, β_star w, hbw_tri, hbw_Φ⟩
    have hPull_U : ∀ τ ∈ S_zone, ∀ w ∈ U_of τ, β_star w ∈ annTriSet τ := by
      rintro τ hτ_z w ⟨y, hy_tri, rfl⟩
      have hτ_S : τ ∈ S := List.mem_toFinset.mp (Finset.mem_filter.mp hτ_z).1
      have hτ_allP : ∀ z ∈ annTriSet τ, P_zone z :=
        @of_decide_eq_true _ (Classical.propDecidable _) (Finset.mem_filter.mp hτ_z).2
      have hy_S : y ∈ annSurfCarrier S := ⟨τ, hτ_S, hy_tri⟩
      rw [hSys_carr] at hy_S
      rw [(hZone_id y hy_S.1 (hτ_allP y hy_tri)).2]
      exact hy_tri
    have hv_max : max (|v 0 - 2|) (|v 2|) = r_star := hv.1
    have hv1 : v 1 = c_s := hv.2
    have hv_adj_ex : ∃ v_adj : R3, v_adj ≠ v ∧
        ∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • v + θ • v_adj ∈ planarFrameBdry c_s r_star := by
      by_cases hx_eq : |v 0 - 2| = r_star
      · let z_adj : ℝ := if v 2 = 0 then r_star else 0
        let v_adj := BraidClosure.mkR3 (v 0) c_s z_adj
        have hz_le : |z_adj| ≤ r_star := by
          dsimp only [z_adj]; split_ifs <;> simp [abs_of_pos hr_pos, le_of_lt hr_pos]
        have hv2_le : |v 2| ≤ r_star := by
          calc |v 2| ≤ max (|v 0 - 2|) (|v 2|) := le_max_right _ _
            _ = r_star := hv_max
        refine ⟨v_adj, ?_, fun θ ⟨hθ0, hθ1⟩ => ?_⟩
        · intro hEq
          have h2 := congr_arg (fun u : R3 => u 2) hEq
          dsimp only [v_adj, z_adj] at h2
          rw [hMk2] at h2
          split_ifs at h2 with hv2_0
          · linarith
          · exact hv2_0 h2.symm
        · refine ⟨?_, ?_⟩
          · have hc0 : ((1 - θ) • v + θ • v_adj) 0 = v 0 := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_adj, hMk0]; ring
            have hc2 : |((1 - θ) • v + θ • v_adj) 2| ≤ r_star := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_adj, hMk2]
              calc |(1 - θ) * v 2 + θ * z_adj|
                  ≤ |(1 - θ) * v 2| + |θ * z_adj| := abs_add_le _ _
                _ = (1 - θ) * |v 2| + θ * |z_adj| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
                _ ≤ (1 - θ) * r_star + θ * r_star :=
                    add_le_add (mul_le_mul_of_nonneg_left hv2_le (by linarith))
                      (mul_le_mul_of_nonneg_left hz_le hθ0)
                _ = r_star := by ring
            rw [hc0, hx_eq, max_eq_left hc2]
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_adj, hMk1, hv1]; ring
      · have hx_le : |v 0 - 2| ≤ r_star := by
          calc |v 0 - 2| ≤ max (|v 0 - 2|) (|v 2|) := le_max_left _ _
            _ = r_star := hv_max
        have hz_eq : |v 2| = r_star := by
          rcases max_choice (|v 0 - 2|) (|v 2|) with h | h
          · rw [h] at hv_max; exact absurd hv_max hx_eq
          · rw [← h]; exact hv_max
        let x_adj : ℝ := if v 0 = 2 then 2 + r_star else 2
        let v_adj := BraidClosure.mkR3 x_adj c_s (v 2)
        have hx_adj_le : |x_adj - 2| ≤ r_star := by
          dsimp only [x_adj]
          split_ifs
          · rw [show 2 + r_star - 2 = r_star by ring, abs_of_pos hr_pos]
          · rw [sub_self, abs_zero]; exact le_of_lt hr_pos
        refine ⟨v_adj, ?_, fun θ ⟨hθ0, hθ1⟩ => ?_⟩
        · intro hEq
          have h0 := congr_arg (fun u : R3 => u 0) hEq
          dsimp only [v_adj, x_adj] at h0
          rw [hMk0] at h0
          split_ifs at h0 with hv0_2
          · linarith
          · exact hv0_2 h0.symm
        · refine ⟨?_, ?_⟩
          · have hc2 : ((1 - θ) • v + θ • v_adj) 2 = v 2 := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_adj, hMk2]; ring
            have hc0 : |((1 - θ) • v + θ • v_adj) 0 - 2| ≤ r_star := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_adj, hMk0]
              rw [show (1 - θ) * v 0 + θ * x_adj - 2 =
                (1 - θ) * (v 0 - 2) + θ * (x_adj - 2) by ring]
              calc |(1 - θ) * (v 0 - 2) + θ * (x_adj - 2)|
                  ≤ |(1 - θ) * (v 0 - 2)| + |θ * (x_adj - 2)| := abs_add_le _ _
                _ = (1 - θ) * |v 0 - 2| + θ * |x_adj - 2| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
                _ ≤ (1 - θ) * r_star + θ * r_star :=
                    add_le_add (mul_le_mul_of_nonneg_left hx_le (by linarith))
                      (mul_le_mul_of_nonneg_left hx_adj_le hθ0)
                _ = r_star := by ring
            rw [hc2, hz_eq, max_eq_right hc0]
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_adj, hMk1, hv1]; ring
    obtain ⟨v_adj, hv_adj_ne, hγ_mem⟩ := hv_adj_ex
    let γ : ℝ → R3 := fun θ => (1 - θ) • v + θ • v_adj
    have hCont_γ : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    let S_away := S_zone.filter (fun τ => @decide (v ∉ U_of τ) (Classical.propDecidable _))
    let C_away : Set ℝ := ⋃ τ ∈ S_away, γ ⁻¹' (U_of τ)
    have hClosed_away : IsClosed C_away :=
      S_away.finite_toSet.isClosed_biUnion fun τ hτ_a =>
        (hClosed_U τ (Finset.mem_filter.mp hτ_a).1).preimage hCont_γ
    have h0_not_away : (0 : ℝ) ∉ C_away := by
      intro h0
      rcases Set.mem_iUnion₂.mp h0 with ⟨τ, hτ_a, hγ0⟩
      have hv_not : v ∉ U_of τ :=
        @of_decide_eq_true _ (Classical.propDecidable _) (Finset.mem_filter.mp hτ_a).2
      change γ 0 ∈ U_of τ at hγ0
      have hγ0_eq : γ 0 = v := by dsimp [γ]; simp
      exact hv_not (hγ0_eq ▸ hγ0)
    obtain ⟨δ_a, hδ_a_pos, hBall_a⟩ :=
      Metric.mem_nhds_iff.mp (hClosed_away.compl_mem_nhds h0_not_away)
    let θ_s : ℝ := min (1 / 2) (δ_a / 2)
    have hθ_pos : 0 < θ_s := lt_min (by norm_num) (half_pos hδ_a_pos)
    have hθ_Icc : θ_s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_of_lt hθ_pos, le_trans (min_le_left _ _) (by norm_num)⟩
    have hθ_not_away : θ_s ∉ C_away := by
      refine hBall_a (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hw_s_mem : γ θ_s ∈ planarFrameBdry c_s r_star := hγ_mem θ_s hθ_Icc
    obtain ⟨τ₀, hτ₀_z, hw_s_U⟩ := hCover_U (γ θ_s) hw_s_mem
    have hv_U : v ∈ U_of τ₀ := by
      by_contra hv_not
      apply hθ_not_away
      exact Set.mem_iUnion₂.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀_z,
        @decide_eq_true _ (Classical.propDecidable _) hv_not⟩, hw_s_U⟩
    let y₁ := β_star v
    let y₂ := β_star (γ θ_s)
    have hy₁_tri : y₁ ∈ annTriSet τ₀ := hPull_U τ₀ hτ₀_z v hv_U
    have hy₂_tri : y₂ ∈ annTriSet τ₀ := hPull_U τ₀ hτ₀_z (γ θ_s) hw_s_U
    have hy₁₂_ne : y₁ ≠ y₂ := by
      intro hEq
      have hΦ := congr_arg Φ_col hEq
      rw [(hMap_w v hv).2.1, (hMap_w (γ θ_s) hw_s_mem).2.1] at hΦ
      have hdiff : γ θ_s - v = θ_s • (v_adj - v) := by dsimp [γ]; module
      rw [← hΦ, sub_self] at hdiff
      rcases smul_eq_zero.mp hdiff.symm with hθ0 | hv0
      · linarith
      · exact hv_adj_ne (sub_eq_zero.mp hv0)
    have hτ₀_S : τ₀ ∈ S := List.mem_toFinset.mp (Finset.mem_filter.mp hτ₀_z).1
    rcases List.mem_flatMap.mp hτ₀_S with ⟨t₀, ht₀_star, hτ₀_t⟩
    have ht₀ : t₀ ∈ K₁.tets := hstar_sub_tets t₀ ht₀_star
    obtain ⟨_, ⟨g_r, hg_r⟩, _⟩ := hTet_col t₀ ht₀
    have hT7₀ := (hSys_star t₀ ht₀_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ₀ hτ₀_t
    have hApex_intW : τ₀.1 ∈ interior W_core :=
      interior_mono (hSub_Wcore t₀ ht₀) hT7₀.1
    rw [hInt_Wcore] at hApex_intW
    have hApex_gr : r₁ < g_r τ₀.1 ∧ g_r τ₀.1 < r₂ := by
      obtain ⟨_, hlo, hhi⟩ := hApex_intW
      have heq : plTorusDist (Φ_col τ₀.1) = g_r τ₀.1 := hg_r (interior_subset hT7₀.1)
      rw [heq] at hlo hhi
      exact ⟨hlo, hhi⟩
    have hBounds_gr : ∀ y ∈ polyCellSet (tetCell (tetOf t₀)), r₁ ≤ g_r y ∧ g_r y ≤ r₂ := by
      intro y hy
      have hy_W := hSub_Wcore t₀ ht₀ hy
      have heq : plTorusDist (Φ_col y) = g_r y := hg_r hy
      rw [← heq]; exact ⟨hy_W.2.1, hy_W.2.2⟩
    have hForce_seg : ∀ y ∈ annTriSet τ₀, g_r y = r_star → y ∈ segment ℝ τ₀.2.1 τ₀.2.2 := by
      intro y hy hgy
      obtain ⟨z, hz_hull, α, β, hα0, hβ0, hαβ, hy_eq⟩ :=
        hHull_insert_seg τ₀.1 ({τ₀.2.1, τ₀.2.2} : Set R3) ⟨τ₀.2.1, by simp⟩ y hy
      rw [convexHull_pair] at hz_hull
      have hz_Δ : z ∈ polyCellSet (tetCell (tetOf t₀)) :=
        hTri_sub_Δ t₀ ht₀_star τ₀ hτ₀_t
          (convexHull_mono (Set.subset_insert τ₀.1 {τ₀.2.1, τ₀.2.2})
            (by rwa [convexHull_pair]))
      obtain ⟨hz_lo, hz_hi⟩ := hBounds_gr z hz_Δ
      have hgy_combo : g_r y = α * g_r τ₀.1 + β * g_r z := by
        rw [← hy_eq, hAffCombo2 g_r α β τ₀.1 z hαβ, smul_eq_mul, smul_eq_mul]
      have hα_zero : α = 0 := by
        rcases eq_or_lt_of_le hα0 with heq | hα_pos
        · exact heq.symm
        · exfalso
          rcases hr_eq with hr1_eq | hr2_eq
          · have hgy1 : g_r y = r₁ := hgy.trans hr1_eq
            have h1 : 0 < α * (g_r τ₀.1 - r₁) := mul_pos hα_pos (sub_pos.mpr hApex_gr.1)
            have h2 : 0 ≤ β * (g_r z - r₁) := mul_nonneg hβ0 (sub_nonneg.mpr hz_lo)
            have h3 : α * (g_r τ₀.1 - r₁) + β * (g_r z - r₁) = 0 := by
              calc α * (g_r τ₀.1 - r₁) + β * (g_r z - r₁)
                  = (α * g_r τ₀.1 + β * g_r z) - (α + β) * r₁ := by ring
                _ = r₁ - 1 * r₁ := by rw [← hgy_combo, hgy1, hαβ]
                _ = 0 := by ring
            linarith
          · have hgy2 : g_r y = r₂ := hgy.trans hr2_eq
            have h1 : 0 < α * (r₂ - g_r τ₀.1) := mul_pos hα_pos (sub_pos.mpr hApex_gr.2)
            have h2 : 0 ≤ β * (r₂ - g_r z) := mul_nonneg hβ0 (sub_nonneg.mpr hz_hi)
            have h3 : α * (r₂ - g_r τ₀.1) + β * (r₂ - g_r z) = 0 := by
              calc α * (r₂ - g_r τ₀.1) + β * (r₂ - g_r z)
                  = (α + β) * r₂ - (α * g_r τ₀.1 + β * g_r z) := by ring
                _ = 1 * r₂ - r₂ := by rw [hαβ, ← hgy_combo, hgy2]
                _ = 0 := by ring
            linarith
      have hβ_one : β = 1 := by linarith
      rw [← hy_eq, hα_zero, hβ_one, zero_smul, one_smul, zero_add]
      exact hz_hull
    have hv_bdry : plTorusDist v = r_star := by
      have hv_set : v ∈ {u : R3 | u ∈ plTorusBdry r_star ∧ 0 ≤ u 0 ∧ u 1 = c_s} := by rwa [hFB_eq]
      exact hv_set.1
    have hws_bdry : plTorusDist (γ θ_s) = r_star := by
      have hw_set : γ θ_s ∈ {u : R3 | u ∈ plTorusBdry r_star ∧ 0 ≤ u 0 ∧ u 1 = c_s} := by
        rwa [hFB_eq]
      exact hw_set.1
    have hy₁_gr : g_r y₁ = r_star := by
      have heq : plTorusDist (Φ_col y₁) = g_r y₁ := hg_r (hTri_sub_Δ t₀ ht₀_star τ₀ hτ₀_t hy₁_tri)
      rw [← heq, (hMap_w v hv).2.1, hv_bdry]
    have hy₂_gr : g_r y₂ = r_star := by
      have heq : plTorusDist (Φ_col y₂) = g_r y₂ := hg_r (hTri_sub_Δ t₀ ht₀_star τ₀ hτ₀_t hy₂_tri)
      rw [← heq, (hMap_w (γ θ_s) hw_s_mem).2.1, hws_bdry]
    have hy₁_seg : y₁ ∈ segment ℝ τ₀.2.1 τ₀.2.2 := hForce_seg y₁ hy₁_tri hy₁_gr
    have hy₂_seg : y₂ ∈ segment ℝ τ₀.2.1 τ₀.2.2 := hForce_seg y₂ hy₂_tri hy₂_gr
    have hSeg_const : ∀ y ∈ segment ℝ τ₀.2.1 τ₀.2.2, plTorusDist (Φ_col y) = r_star := by
      rcases hy₁_seg with ⟨a₁, b₁, _, _, hab₁, hy₁_ab⟩
      rcases hy₂_seg with ⟨a₂, b₂, _, _, hab₂, hy₂_ab⟩
      have hb_ne : b₁ ≠ b₂ := by
        intro hb_eq
        have ha_eq : a₁ = a₂ := by linarith
        exact hy₁₂_ne (by rw [← hy₁_ab, ← hy₂_ab, ha_eq, hb_eq])
      have h1 : a₁ * g_r τ₀.2.1 + b₁ * g_r τ₀.2.2 = r_star := by
        rw [← smul_eq_mul, ← smul_eq_mul, ← hAffCombo2 g_r a₁ b₁ _ _ hab₁, hy₁_ab, hy₁_gr]
      have h2 : a₂ * g_r τ₀.2.1 + b₂ * g_r τ₀.2.2 = r_star := by
        rw [← smul_eq_mul, ← smul_eq_mul, ← hAffCombo2 g_r a₂ b₂ _ _ hab₂, hy₂_ab, hy₂_gr]
      have hdiff_zero : (b₁ - b₂) * (g_r τ₀.2.2 - g_r τ₀.2.1) = 0 := by
        have ha₁_sub : a₁ = 1 - b₁ := by linarith
        have ha₂_sub : a₂ = 1 - b₂ := by linarith
        calc (b₁ - b₂) * (g_r τ₀.2.2 - g_r τ₀.2.1)
            = ((1 - b₁) * g_r τ₀.2.1 + b₁ * g_r τ₀.2.2) -
              ((1 - b₂) * g_r τ₀.2.1 + b₂ * g_r τ₀.2.2) := by ring
          _ = r_star - r_star := by rw [← ha₁_sub, ← ha₂_sub, h1, h2]
          _ = 0 := sub_self _
      have hg_eq : g_r τ₀.2.2 = g_r τ₀.2.1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff_zero).resolve_left (sub_ne_zero.mpr hb_ne))
      have hg1 : g_r τ₀.2.1 = r_star := by
        rw [hg_eq, ← add_mul, hab₁, one_mul] at h1; exact h1
      have hg2 : g_r τ₀.2.2 = r_star := hg_eq.trans hg1
      rintro y ⟨a, b, ha, hb, hab, rfl⟩
      have hy_Δ : a • τ₀.2.1 + b • τ₀.2.2 ∈ polyCellSet (tetCell (tetOf t₀)) :=
        hTri_sub_Δ t₀ ht₀_star τ₀ hτ₀_t (convex_convexHull ℝ _
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) ha hb hab)
      have heq : plTorusDist (Φ_col (a • τ₀.2.1 + b • τ₀.2.2)) = g_r (a • τ₀.2.1 + b • τ₀.2.2) :=
        hg_r hy_Δ
      rw [heq, hAffCombo2 g_r a b _ _ hab, hg1, hg2, smul_eq_mul, smul_eq_mul,
        ← add_mul, hab, one_mul]
    have hEdge_bdry : (τ₀.2.1, τ₀.2.2) ∈ annBdryEdges S := by
      refine hBdryEdgeRad.2 t₀ ht₀_star τ₀ hτ₀_t ?_
      rcases hr_eq with hr1_eq | hr2_eq
      · exact Or.inl fun y hy => (hSeg_const y hy).trans hr1_eq
      · exact Or.inr fun y hy => (hSeg_const y hy).trans hr2_eq
    exact ⟨(τ₀.2.1, τ₀.2.2), hEdge_bdry, hy₁_seg⟩

  
  have hC2 : annBdryCarrier S =
      (β_in '' {v : R3 | v ∈ plTorusBdry r₁ ∧ 0 ≤ v 0 ∧ v 1 = c_s}) ∪
      (β_out '' {u : R3 | u ∈ plTorusBdry r₂ ∧ 0 ≤ u 0 ∧ u 1 = c_s}) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨e, he, hy_seg⟩
      obtain ⟨t₁, ht₁_star, τ, hτ, he_eq, hRad⟩ := hBdryEdgeRad.1 e he
      have hy_seg' : y ∈ segment ℝ τ.2.1 τ.2.2 := by simpa only [he_eq] using hy_seg
      obtain ⟨hy_W, hy_psi, hy_bic⟩ := hSeg_sub_carr t₁ ht₁_star τ hτ y hy_seg'
      rcases hRad with hr₁ | hr₂
      · left
        have hy_r : plTorusDist (Φ_col y) = r₁ := hr₁ y hy_seg
        have hy_ra : plTorusDist (Φ_col y) ≤ csus_rA r₁' δ_col := by linarith
        have hy_rb : plTorusDist (Φ_col y) ≤ csus_rB r₁' δ_col := by linarith
        obtain ⟨hy0, hy1⟩ :=
          ((hCol_slit y hy_W (Or.inl hy_ra)).2 sgn hsgn).mp ⟨hy_psi, hy_bic⟩
        exact ⟨Φ_col y, ⟨hy_r, hy0, hy1⟩, (hCol_id y hy_W).1 hy_rb⟩
      · right
        have hy_r : plTorusDist (Φ_col y) = r₂ := hr₂ y hy_seg
        have hy_rd : csus_rD r₂' δ_col ≤ plTorusDist (Φ_col y) := by linarith
        have hy_rc : csus_rC r₂' δ_col ≤ plTorusDist (Φ_col y) := by linarith
        obtain ⟨hy0, hy1⟩ :=
          ((hCol_slit y hy_W (Or.inr hy_rd)).2 sgn hsgn).mp ⟨hy_psi, hy_bic⟩
        exact ⟨Φ_col y, ⟨hy_r, hy0, hy1⟩, (hCol_id y hy_W).2 hy_rc⟩
    · rw [hFrameBdry_r₁, hFrameBdry_r₂]
      rintro y (⟨v, hv, rfl⟩ | ⟨u, hu, rfl⟩)
      · refine hCoverBdry r₁ β_in (fun z => plTorusDist (Φ_col z) ≤ r_a)
          hr₁_gt_qtr (by linarith) (Or.inl rfl) ?_ ?_ ?_ v hv
        · intro w hw
          have hw_set : w ∈ {z : R3 | z ∈ plTorusBdry r₁ ∧ 0 ≤ z 0 ∧ z 1 = c_s} := by
            rwa [hFrameBdry_r₁]
          have hwd : plTorusDist w = r₁ := hw_set.1
          have hw_sh : w ∈ plTorusShell (1 / 4) (5 / 16) :=
            ⟨by rw [hwd]; linarith, by rw [hwd]; linarith⟩
          have hΦ : Φ_col (β_in w) = w := hInv_βin w hw_sh
          exact ⟨⟨hMaps_βin hw_sh, by rw [hΦ, hwd], by rw [hΦ, hwd]; linarith⟩,
            hΦ, by dsimp [r_a]; rw [hΦ, hwd]; linarith⟩
        · intro z hz_W hz_P
          dsimp only [r_a, r_d] at hz_P ⊢
          exact ⟨Or.inl hz_P, (hCol_id z hz_W).1 (by linarith)⟩
        · intro τ hτ ⟨y₀, hy₀_tri, hy₀_r⟩
          rcases (hSys_rad τ hτ).1 with hle | hge
          · exact hle
          · exfalso; have := hge y₀ hy₀_tri; linarith
      · refine hCoverBdry r₂ β_out (fun z => r_d ≤ plTorusDist (Φ_col z))
          (by linarith) hr₂_lt_half (Or.inr rfl) ?_ ?_ ?_ u hu
        · intro w hw
          have hw_set : w ∈ {z : R3 | z ∈ plTorusBdry r₂ ∧ 0 ≤ z 0 ∧ z 1 = c_s} := by
            rwa [hFrameBdry_r₂]
          have hwd : plTorusDist w = r₂ := hw_set.1
          have hw_sh : w ∈ plTorusShell (7 / 16) (1 / 2) :=
            ⟨by rw [hwd]; linarith, by rw [hwd]; linarith⟩
          have hΦ : Φ_col (β_out w) = w := hInv_βout w hw_sh
          exact ⟨⟨hMaps_βout hw_sh, by rw [hΦ, hwd]; linarith, by rw [hΦ, hwd]⟩,
            hΦ, by dsimp [r_d]; rw [hΦ, hwd]; linarith⟩
        · intro z hz_W hz_P
          dsimp only [r_a, r_d] at hz_P ⊢
          exact ⟨Or.inr hz_P, (hCol_id z hz_W).2 (by linarith)⟩
        · intro τ hτ ⟨y₀, hy₀_tri, hy₀_r⟩
          rcases (hSys_rad τ hτ).2.1 with hle | hge
          · exfalso; have := hle y₀ hy₀_tri; linarith
          · exact hge

  
  have hC4 : ∀ e ∈ annBdryEdges S,
      ((Φ_col e.1 ∈ planarFrameBdry c_s r₁ ∧ Φ_col e.2 ∈ planarFrameBdry c_s r₁ ∧
        (((Φ_col e.1) 0 - 2 ≤ (Φ_col e.1) 2 ∧ (Φ_col e.2) 0 - 2 ≤ (Φ_col e.2) 2) ∨
         ((Φ_col e.1) 2 ≤ (Φ_col e.1) 0 - 2 ∧ (Φ_col e.2) 2 ≤ (Φ_col e.2) 0 - 2)) ∧
        (((Φ_col e.1) 0 - 2 ≤ -((Φ_col e.1) 2) ∧ (Φ_col e.2) 0 - 2 ≤ -((Φ_col e.2) 2)) ∨
         (-((Φ_col e.1) 2) ≤ (Φ_col e.1) 0 - 2 ∧ -((Φ_col e.2) 2) ≤ (Φ_col e.2) 0 - 2)) ∧
        ∀ H ∈ cells_βin, ∀ h ∈ H,
          (∀ v ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), inner ℝ h.1 v ≤ h.2) ∨
          (∀ v ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), h.2 ≤ inner ℝ h.1 v)) ∨
       (Φ_col e.1 ∈ planarFrameBdry c_s r₂ ∧ Φ_col e.2 ∈ planarFrameBdry c_s r₂ ∧
        (((Φ_col e.1) 0 - 2 ≤ (Φ_col e.1) 2 ∧ (Φ_col e.2) 0 - 2 ≤ (Φ_col e.2) 2) ∨
         ((Φ_col e.1) 2 ≤ (Φ_col e.1) 0 - 2 ∧ (Φ_col e.2) 2 ≤ (Φ_col e.2) 0 - 2)) ∧
        (((Φ_col e.1) 0 - 2 ≤ -((Φ_col e.1) 2) ∧ (Φ_col e.2) 0 - 2 ≤ -((Φ_col e.2) 2)) ∨
         (-((Φ_col e.1) 2) ≤ (Φ_col e.1) 0 - 2 ∧ -((Φ_col e.2) 2) ≤ (Φ_col e.2) 0 - 2)) ∧
        ∀ H ∈ cells_βout, ∀ h ∈ H,
          (∀ u ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), inner ℝ h.1 u ≤ h.2) ∨
          (∀ u ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), h.2 ≤ inner ℝ h.1 u))) := by
    intro e he
    obtain ⟨t₁, ht₁_star, τ, hτ, he_eq, hRad⟩ := hBdryEdgeRad.1 e he
    have ht₁ : t₁ ∈ K₁.tets := hstar_sub_tets t₁ ht₁_star
    have hT7₁ := (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ
    have he1_Δ : e.1 ∈ polyCellSet (tetCell (tetOf t₁)) := by rw [he_eq]; exact hT7₁.2.1
    have he2_Δ : e.2 ∈ polyCellSet (tetCell (tetOf t₁)) := by rw [he_eq]; exact hT7₁.2.2.1
    obtain ⟨he1_W, he1_psi, he1_bic⟩ :=
      hSeg_sub_carr t₁ ht₁_star τ hτ e.1 (by rw [he_eq]; exact left_mem_segment ℝ _ _)
    obtain ⟨he2_W, he2_psi, he2_bic⟩ :=
      hSeg_sub_carr t₁ ht₁_star τ hτ e.2 (by rw [he_eq]; exact right_mem_segment ℝ _ _)
    obtain ⟨_, _, _, _, _, hCut, hAlign_in, hAlign_out⟩ := hTet_col t₁ ht₁
    rcases hRad with hr₁ | hr₂
    · left
      have hr_e1 : plTorusDist (Φ_col e.1) = r₁ := hr₁ e.1 (left_mem_segment ℝ _ _)
      have hr_e2 : plTorusDist (Φ_col e.2) = r₁ := hr₁ e.2 (right_mem_segment ℝ _ _)
      have hFB1 : Φ_col e.1 ∈ planarFrameBdry c_s r₁ := by
        rw [← hFrameBdry_r₁]
        obtain ⟨h0, h1⟩ := ((hCol_slit e.1 he1_W (Or.inl (by linarith))).2 sgn hsgn).mp ⟨he1_psi, he1_bic⟩
        exact ⟨hr_e1, h0, h1⟩
      have hFB2 : Φ_col e.2 ∈ planarFrameBdry c_s r₁ := by
        rw [← hFrameBdry_r₁]
        obtain ⟨h0, h1⟩ := ((hCol_slit e.2 he2_W (Or.inl (by linarith))).2 sgn hsgn).mp ⟨he2_psi, he2_bic⟩
        exact ⟨hr_e2, h0, h1⟩
      have hAll_rb : ∀ y ∈ polyCellSet (tetCell (tetOf t₁)), plTorusDist (Φ_col y) ≤ csus_rB r₁' δ_col := by
        rcases hCut (csus_rB r₁' δ_col) (by simp) with hle | hge
        · exact hle
        · exfalso; have := hge e.1 he1_Δ; linarith
      obtain ⟨hDiag1, hDiag2, hCells⟩ := hAlign_in hAll_rb
      refine ⟨hFB1, hFB2, ?_, ?_, fun H hH h hh => ?_⟩
      · rcases hDiag1 with h | h
        · exact Or.inl ⟨h e.1 he1_Δ, h e.2 he2_Δ⟩
        · exact Or.inr ⟨h e.1 he1_Δ, h e.2 he2_Δ⟩
      · rcases hDiag2 with h | h
        · exact Or.inl ⟨h e.1 he1_Δ, h e.2 he2_Δ⟩
        · exact Or.inr ⟨h e.1 he1_Δ, h e.2 he2_Δ⟩
      · rcases hCells H hH h hh with hle | hge
        · left
          rintro v ⟨a, b, ha, hb, hab, rfl⟩
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          calc a * inner ℝ h.1 (Φ_col e.1) + b * inner ℝ h.1 (Φ_col e.2)
              ≤ a * h.2 + b * h.2 := add_le_add
                (mul_le_mul_of_nonneg_left (hle e.1 he1_Δ) ha)
                (mul_le_mul_of_nonneg_left (hle e.2 he2_Δ) hb)
            _ = h.2 := by rw [← add_mul, hab, one_mul]
        · right
          rintro v ⟨a, b, ha, hb, hab, rfl⟩
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          calc h.2 = a * h.2 + b * h.2 := by rw [← add_mul, hab, one_mul]
            _ ≤ a * inner ℝ h.1 (Φ_col e.1) + b * inner ℝ h.1 (Φ_col e.2) := add_le_add
                (mul_le_mul_of_nonneg_left (hge e.1 he1_Δ) ha)
                (mul_le_mul_of_nonneg_left (hge e.2 he2_Δ) hb)
    · right
      have hr_e1 : plTorusDist (Φ_col e.1) = r₂ := hr₂ e.1 (left_mem_segment ℝ _ _)
      have hr_e2 : plTorusDist (Φ_col e.2) = r₂ := hr₂ e.2 (right_mem_segment ℝ _ _)
      have hFB1 : Φ_col e.1 ∈ planarFrameBdry c_s r₂ := by
        rw [← hFrameBdry_r₂]
        obtain ⟨h0, h1⟩ := ((hCol_slit e.1 he1_W (Or.inr (by linarith))).2 sgn hsgn).mp ⟨he1_psi, he1_bic⟩
        exact ⟨hr_e1, h0, h1⟩
      have hFB2 : Φ_col e.2 ∈ planarFrameBdry c_s r₂ := by
        rw [← hFrameBdry_r₂]
        obtain ⟨h0, h1⟩ := ((hCol_slit e.2 he2_W (Or.inr (by linarith))).2 sgn hsgn).mp ⟨he2_psi, he2_bic⟩
        exact ⟨hr_e2, h0, h1⟩
      have hAll_rc : ∀ y ∈ polyCellSet (tetCell (tetOf t₁)), csus_rC r₂' δ_col ≤ plTorusDist (Φ_col y) := by
        rcases hCut (csus_rC r₂' δ_col) (by simp) with hle | hge
        · exfalso; have := hle e.1 he1_Δ; linarith
        · exact hge
      obtain ⟨hDiag1, hDiag2, hCells⟩ := hAlign_out hAll_rc
      refine ⟨hFB1, hFB2, ?_, ?_, fun H hH h hh => ?_⟩
      · rcases hDiag1 with h | h
        · exact Or.inl ⟨h e.1 he1_Δ, h e.2 he2_Δ⟩
        · exact Or.inr ⟨h e.1 he1_Δ, h e.2 he2_Δ⟩
      · rcases hDiag2 with h | h
        · exact Or.inl ⟨h e.1 he1_Δ, h e.2 he2_Δ⟩
        · exact Or.inr ⟨h e.1 he1_Δ, h e.2 he2_Δ⟩
      · rcases hCells H hH h hh with hle | hge
        · left
          rintro u ⟨a, b, ha, hb, hab, rfl⟩
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          calc a * inner ℝ h.1 (Φ_col e.1) + b * inner ℝ h.1 (Φ_col e.2)
              ≤ a * h.2 + b * h.2 := add_le_add
                (mul_le_mul_of_nonneg_left (hle e.1 he1_Δ) ha)
                (mul_le_mul_of_nonneg_left (hle e.2 he2_Δ) hb)
            _ = h.2 := by rw [← add_mul, hab, one_mul]
        · right
          rintro u ⟨a, b, ha, hb, hab, rfl⟩
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          calc h.2 = a * h.2 + b * h.2 := by rw [← add_mul, hab, one_mul]
            _ ≤ a * inner ℝ h.1 (Φ_col e.1) + b * inner ℝ h.1 (Φ_col e.2) := add_le_add
                (mul_le_mul_of_nonneg_left (hge e.1 he1_Δ) ha)
                (mul_le_mul_of_nonneg_left (hge e.2 he2_Δ) hb)

  exact ⟨hPreSurf, hC2, hC3, hC4⟩

