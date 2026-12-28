import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part08

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem boundary_and_edge_crossing_local_germs : ∀ (d₀ : ℝ) (D_til : Set R3) (Θ : R3 → R3)
      (planes_til : List (R3 × ℝ))
      (cleanPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)))
      (deckPlanes richPlanes : List (R3 × ℝ))
      (m : ℕ) (ε_bic ρ_gp : ℝ)
      (gv : GridVert m → R3) (cv : Fin (2 * m) × Fin (2 * m) → R3),
      IsCleanDeckChamberSystem d₀ D_til Θ planes_til cleanPieces deckPlanes richPlanes →
      IsGeneralPositionGridLift m cleanPieces richPlanes gv cv →
      IsCrossedGridBicollarCore m ε_bic gv cv →
      HasCrossedGridMeshProps d₀ D_til Θ m ε_bic ρ_gp gv cv →
      let S_sing := doubleSingSet2D D_til Θ m ε_bic gv cv
      let C_set := cellPairDoubleSet cleanPieces m ε_bic gv cv
      (∀ p₀ ∈ S_sing, max (|p₀.1|) (|p₀.2|) = 1 →
        ∃ (τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (i₁ i₂ : Fin cleanPieces.length),
          p₀ ∈ C_set τ₁ τ₂ i₁ i₂ ∧
          (C_set τ₁ τ₂ i₁ i₂).Nontrivial ∧
          (∀ (τ₁' τ₂' : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (j₁ j₂ : Fin cleanPieces.length),
            p₀ ∈ C_set τ₁' τ₂' j₁ j₂ →
            τ₁' = τ₁ ∧ τ₂' = τ₂ ∧ j₁ = i₁ ∧ j₂ = i₂)) ∧
      (∀ p₀ ∈ S_sing, max (|p₀.1|) (|p₀.2|) < 1 →
        ∀ τ₁_a τ₁_b : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
          IsSharedInteriorCrossEdgePt m p₀ τ₁_a τ₁_b →
          ∃ (τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (i₁ i₂ : Fin cleanPieces.length),
            p₀ ∈ C_set τ₁_a τ₂ i₁ i₂ ∧
            p₀ ∈ C_set τ₁_b τ₂ i₁ i₂ ∧
            (C_set τ₁_a τ₂ i₁ i₂).Nontrivial ∧
            (C_set τ₁_b τ₂ i₁ i₂).Nontrivial ∧
            (∀ (τ₁' τ₂' : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (j₁ j₂ : Fin cleanPieces.length),
              p₀ ∈ C_set τ₁' τ₂' j₁ j₂ →
              (τ₁' = τ₁_a ∨ τ₁' = τ₁_b) ∧ τ₂' = τ₂ ∧ j₁ = i₁ ∧ j₂ = i₂)) :=
by
  intro d₀ D_til Θ planes_til cleanPieces deckPlanes richPlanes m ε_bic ρ_gp gv cv
    hClean hGP hCore hMesh
  let Ψ := crossedGridBicollar m ε_bic gv cv
  let ψ₀ : ℝ × ℝ → R3 := fun p => Ψ (mkCubePt p 0)
  let S_sing := doubleSingSet2D D_til Θ m ε_bic gv cv
  let C_set := cellPairDoubleSet cleanPieces m ε_bic gv cv
  change (∀ p₀ ∈ S_sing, max (|p₀.1|) (|p₀.2|) = 1 → _) ∧
         (∀ p₀ ∈ S_sing, max (|p₀.1|) (|p₀.2|) < 1 → _)
  rcases hClean with ⟨_, _, hD_cube, hΘ_maps, hΘ_inv, hΘ_bdry, hCube_deck, hDeck_rich,
    _, hRich_nz, hPieces, _, hCover_piece, hUniq_int, _, hUniq_bdry⟩
  rcases hGP with ⟨_, _, _, _, hGP_tri, hGP_pair⟩
  rcases hCore with ⟨hSqTri, _, _, _, hCoreMaps, _, _, hCoreBdry, _⟩
  rcases hMesh with ⟨_, _, _, hMeshTri, hInj_ψ₀, hMeshZ, hMeshDisj, hMeshTrich⟩
  have hMC_pb : ∀ (M : R3 →ᵃ[ℝ] R3) (h : R3 × ℝ) (x : R3),
      inner ℝ (pullbackPlane3 M h).1 x = (pullbackPlane3 M h).2 ↔ inner ℝ h.1 (M x) = h.2 := by
    intro M h x
    dsimp [pullbackPlane3]
    rw [LinearMap.adjoint_inner_left]
    have hlin : M.linear x = M x - M 0 := by
      have hx0 : x = x -ᵥ (0 : R3) := by simp [vsub_eq_sub]
      conv_lhs => rw [hx0]
      rw [AffineMap.linear_apply_vsub, vsub_eq_sub]
    rw [hlin, inner_sub_right]
    constructor <;> intro heq <;> linarith
  have hAffComb2 : ∀ {PE PF : Type} [AddCommGroup PE] [Module ℝ PE]
      [AddCommGroup PF] [Module ℝ PF] (F : PE →ᵃ[ℝ] PF) (u v : PE) (a b : ℝ),
      a + b = 1 → F (a • u + b • v) = a • F u + b • F v := by
    intro PE PF _ _ _ _ F u v a b hab
    have ha : a = 1 - b := by linarith
    rw [ha, ← AffineMap.lineMap_apply_module, AffineMap.apply_lineMap,
      AffineMap.lineMap_apply_module]
  have hAffComb3 : ∀ {PE PF : Type} [AddCommGroup PE] [Module ℝ PE]
      [AddCommGroup PF] [Module ℝ PF] (F : PE →ᵃ[ℝ] PF) (A B C : PE) (α β γ : ℝ),
      α + β + γ = 1 → F (α • A + β • B + γ • C) = α • F A + β • F B + γ • F C := by
    intro PE PF _ _ _ _ F A B C α β γ hsum
    have hα : α = 1 - β - γ := by linarith
    have h1 : α • A + β • B + γ • C = (β • (B - A) + γ • (C - A)) +ᵥ A := by
      change α • A + β • B + γ • C = (β • (B - A) + γ • (C - A)) + A
      rw [hα]
      module
    rw [h1, AffineMap.map_vadd, map_add, map_smul, map_smul,
      ← vsub_eq_sub, ← vsub_eq_sub, AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub,
      vsub_eq_sub, vsub_eq_sub, vadd_eq_add, hα]
    module
  have hAffShift : ∀ (F : R3 →ᵃ[ℝ] R3) (u B A : R3) (s : ℝ),
      F (u + s • (B - A)) = F u + s • (F B - F A) := by
    intro F u B A s
    have h1 : u + s • (B - A) = (s • (B - A)) +ᵥ u := by
      change u + s • (B - A) = s • (B - A) + u
      abel
    rw [h1, AffineMap.map_vadd, map_smul, ← vsub_eq_sub, AffineMap.linear_apply_vsub,
      vsub_eq_sub, vadd_eq_add]
    abel
  have hCrossDet : ∀ (u v h : R3), inner ℝ h (crossR3 u v) = det3Vec u v h := by
    intro u v h
    simp [PiLp.inner_apply, Fin.sum_univ_three, crossR3, BraidClosure.mkR3, det3Vec]
    ring
  have hCrossOrth : ∀ (u v : R3),
      inner ℝ u (crossR3 u v) = 0 ∧ inner ℝ v (crossR3 u v) = 0 := by
    intro u v
    constructor <;> {
      simp [PiLp.inner_apply, Fin.sum_univ_three, crossR3, BraidClosure.mkR3]
      ring
    }
  have hTriSubSq : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
      triHull2D (crossDomTri2D m τ) ⊆ closedSquare2 1 := by
    intro τ p hp
    rw [hSqTri.2.2]
    exact ⟨crossDomTri2D m τ, (hMeshTri τ).1, hp⟩
  have hDetPos : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
      0 < det2D ((crossDomTri2D m τ).2.1 - (crossDomTri2D m τ).1)
                ((crossDomTri2D m τ).2.2 - (crossDomTri2D m τ).1) :=
    fun τ => hSqTri.1 _ (hMeshTri τ).1
  have hVertsInHull : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      T.1 ∈ triHull2D T ∧ T.2.1 ∈ triHull2D T ∧ T.2.2 ∈ triHull2D T := by
    intro T
    exact ⟨subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp),
      subset_convexHull ℝ _ (by simp)⟩
  have hMkCube : ∀ p ∈ closedSquare2 1, mkCubePt p 0 ∈ closedCube3 1 := by
    intro p hp i
    fin_cases i
    · simpa [mkCubePt, BraidClosure.mkR3] using hp.1
    · simpa [mkCubePt, BraidClosure.mkR3] using hp.2
    · simp [mkCubePt, BraidClosure.mkR3]
  have hPsiCube : ∀ p ∈ closedSquare2 1, ψ₀ p ∈ closedCube3 1 ∧ |ψ₀ p 2| < 1 :=
    fun p hp => ⟨(hCoreMaps (hMkCube p hp)).1, (hMeshZ p hp).1⟩
  have hChart : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
      let T := crossDomTri2D m τ
      let Δ := crossLiftTri3D m gv cv τ
      let n_Δ := crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)
      ∃ (L_τ : (ℝ × ℝ) →ᵃ[ℝ] R3) (π_τ : R3 →ᵃ[ℝ] (ℝ × ℝ)),
        (∀ p : ℝ × ℝ, π_τ (L_τ p) = p) ∧
        Set.EqOn ψ₀ L_τ (triHull2D T) ∧
        L_τ T.1 = Δ.1 ∧ L_τ T.2.1 = Δ.2.1 ∧ L_τ T.2.2 = Δ.2.2 ∧
        Set.range L_τ = {y : R3 | inner ℝ n_Δ (y - Δ.1) = 0} :=
    fun τ => (hMeshTri τ).2.2.2.2 (hGP_tri τ).1
  have hDetLin : ∀ (L : R3 →ₗ[ℝ] R3) (a b c : R3),
      let e₀ := BraidClosure.mkR3 1 0 0
      let e₁ := BraidClosure.mkR3 0 1 0
      let e₂ := BraidClosure.mkR3 0 0 1
      det3Vec (L a) (L b) (L c) = det3Vec (L e₀) (L e₁) (L e₂) * det3Vec a b c := by
    intro L a b c
    let e₀ := BraidClosure.mkR3 1 0 0
    let e₁ := BraidClosure.mkR3 0 1 0
    let e₂ := BraidClosure.mkR3 0 0 1
    have hBasis : ∀ u : R3, L u = (u 0) • L e₀ + (u 1) • L e₁ + (u 2) • L e₂ := by
      intro u
      have hu : u = (u 0) • e₀ + (u 1) • e₁ + (u 2) • e₂ := by
        ext i; fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
      conv_lhs => rw [hu]
      simp [map_add, map_smul]
    change det3Vec (L a) (L b) (L c) = det3Vec (L e₀) (L e₁) (L e₂) * det3Vec a b c
    rw [hBasis a, hBasis b, hBasis c]
    simp [det3Vec]
    ring
  have hAffInv : ∀ P ∈ cleanPieces,
      ∃ (M_inv : R3 →ᵃ[ℝ] R3) (c_det : ℝ),
        c_det ≠ 0 ∧
        (∀ x : R3, M_inv (P.2 x) = x) ∧
        (∀ y : R3, P.2 (M_inv y) = y) ∧
        (∀ A B C y : R3,
          inner ℝ (crossR3 (P.2 B - P.2 A) (P.2 C - P.2 A)) (y - P.2 A) =
            c_det * inner ℝ (crossR3 (B - A) (C - A)) (M_inv y - A)) := by
    intro P hP
    have hBij : Function.Bijective P.2 := (hPieces P hP).2.2.2.1
    let eqv : R3 ≃ᵃ[ℝ] R3 := AffineEquiv.ofBijective hBij
    let M_inv : R3 →ᵃ[ℝ] R3 := eqv.symm.toAffineMap
    have hL : ∀ x : R3, M_inv (P.2 x) = x := by
      intro x
      change eqv.symm (P.2 x) = x
      rw [← AffineEquiv.ofBijective_apply hBij x]
      exact eqv.symm_apply_apply x
    have hR : ∀ y : R3, P.2 (M_inv y) = y := by
      intro y
      change P.2 (eqv.symm y) = y
      rw [← AffineEquiv.ofBijective_apply hBij (eqv.symm y)]
      exact eqv.apply_symm_apply y
    let e₀ := BraidClosure.mkR3 1 0 0
    let e₁ := BraidClosure.mkR3 0 1 0
    let e₂ := BraidClosure.mkR3 0 0 1
    let c_det : ℝ := det3Vec (P.2.linear e₀) (P.2.linear e₁) (P.2.linear e₂)
    have hLinLR : ∀ v : R3, P.2.linear (M_inv.linear v) = v := by
      intro v
      have hv : v = v -ᵥ (0 : R3) := by simp [vsub_eq_sub]
      rw [hv, AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub, hR v, hR 0, ← hv]
    have hc_one : c_det * det3Vec (M_inv.linear e₀) (M_inv.linear e₁) (M_inv.linear e₂) = 1 := by
      have hmul := hDetLin P.2.linear (M_inv.linear e₀) (M_inv.linear e₁) (M_inv.linear e₂)
      dsimp only at hmul
      rw [hLinLR e₀, hLinLR e₁, hLinLR e₂] at hmul
      have he012 : det3Vec e₀ e₁ e₂ = 1 := by
        simp [det3Vec, e₀, e₁, e₂, BraidClosure.mkR3]
      linarith
    have hc_ne : c_det ≠ 0 := fun h0 => by rw [h0, zero_mul] at hc_one; norm_num at hc_one
    refine ⟨M_inv, c_det, hc_ne, hL, hR, ?_⟩
    intro A B C y
    rw [real_inner_comm, hCrossDet, real_inner_comm (M_inv y - A) (crossR3 (B - A) (C - A)),
      hCrossDet]
    have hBA : P.2 B - P.2 A = P.2.linear (B - A) := by
      rw [← vsub_eq_sub, ← vsub_eq_sub, AffineMap.linear_apply_vsub]
    have hCA : P.2 C - P.2 A = P.2.linear (C - A) := by
      rw [← vsub_eq_sub, ← vsub_eq_sub, AffineMap.linear_apply_vsub]
    have hyA : y - P.2 A = P.2.linear (M_inv y - A) := by
      conv_lhs => rw [← hR y]
      rw [← vsub_eq_sub, ← vsub_eq_sub, AffineMap.linear_apply_vsub]
    rw [hBA, hCA, hyA]
    exact hDetLin P.2.linear (B - A) (C - A) (M_inv y - A)
  have hExPiece : ∀ y ∈ D_til, |y 2| < 1 → |Θ y 2| < 1 →
      ∃ P ∈ cleanPieces, y ∈ polyCellSet P.1 := by
    intro y hy_D hy_z hΘy_z
    obtain ⟨δ, hδ, hBallP⟩ := hCover_piece y hy_D hy_z hΘy_z
    exact (hBallP y (hD_cube hy_D) (by simp [hδ])).1
  have hPsiMaxIff : ∀ p ∈ closedSquare2 1,
      max (|ψ₀ p 0|) (|ψ₀ p 1|) = 1 ↔ max (|p.1|) (|p.2|) = 1 := by
    intro p hp
    have hb := (hCoreBdry (mkCubePt p 0) (hMkCube p hp)).2.2.2.2
    simpa [ψ₀, mkCubePt, BraidClosure.mkR3] using hb
  have hSingPartner : ∀ p₀ ∈ S_sing,
      ∃ q₀ ∈ S_sing,
        q₀ ≠ p₀ ∧
        ψ₀ p₀ ∈ D_til ∧
        ψ₀ q₀ ∈ D_til ∧
        Θ (ψ₀ p₀) = ψ₀ q₀ ∧
        Θ (ψ₀ q₀) = ψ₀ p₀ ∧
        (max (|p₀.1|) (|p₀.2|) = 1 ↔ max (|q₀.1|) (|q₀.2|) = 1) ∧
        (∀ (τ₁' τ₂' : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (j₁ j₂ : Fin cleanPieces.length),
          p₀ ∈ C_set τ₁' τ₂' j₁ j₂ ↔
            p₀ ∈ triHull2D (crossDomTri2D m τ₁') ∧
            q₀ ∈ triHull2D (crossDomTri2D m τ₂') ∧
            ψ₀ p₀ ∈ polyCellSet (cleanPieces[j₁.val]'j₁.isLt).1 ∧
            ψ₀ q₀ ∈ polyCellSet (cleanPieces[j₂.val]'j₂.isLt).1) := by
    intro p₀ hp₀
    rcases hp₀ with ⟨hp₀_sq, q₀, hq₀_sq, hqp_ne, hy₁_D, hΘ_pq⟩
    change ψ₀ p₀ ∈ D_til at hy₁_D
    change Θ (ψ₀ p₀) = ψ₀ q₀ at hΘ_pq
    have hy₂_D : ψ₀ q₀ ∈ D_til := hΘ_pq ▸ hΘ_maps hy₁_D
    have hΘ_qp : Θ (ψ₀ q₀) = ψ₀ p₀ := by rw [← hΘ_pq, (hΘ_inv (ψ₀ p₀) hy₁_D).1]
    have hq₀_sing : q₀ ∈ S_sing := ⟨hq₀_sq, p₀, hp₀_sq, hqp_ne.symm, hy₂_D, hΘ_qp⟩
    have hMaxEq : max (|p₀.1|) (|p₀.2|) = 1 ↔ max (|q₀.1|) (|q₀.2|) = 1 := by
      rw [← hPsiMaxIff p₀ hp₀_sq, ← hPsiMaxIff q₀ hq₀_sq, ← hΘ_pq]
      exact (hΘ_bdry (ψ₀ p₀) hy₁_D).symm
    refine ⟨q₀, hq₀_sing, hqp_ne, hy₁_D, hy₂_D, hΘ_pq, hΘ_qp, hMaxEq, ?_⟩
    intro τ₁' τ₂' j₁ j₂
    let P₁' := cleanPieces[j₁.val]'j₁.isLt
    let P₂' := cleanPieces[j₂.val]'j₂.isLt
    have hP₁'_mem : P₁' ∈ cleanPieces := List.getElem_mem _
    constructor
    · rintro ⟨hp_T₁, hy₁_P₁, hy_P₂, q', hq'_T₂, hq'_eq⟩
      change ψ₀ p₀ ∈ polyCellSet P₁'.1 at hy₁_P₁
      have hP₁_eq : P₁'.2 (ψ₀ p₀) = ψ₀ q₀ := by
        rw [← ((hPieces P₁' hP₁'_mem).2.2.2.2.1 hy₁_P₁), hΘ_pq]
      rw [hP₁_eq] at hy_P₂ hq'_eq
      have hq'_eq_q₀ : q' = q₀ := hInj_ψ₀ (hTriSubSq τ₂' hq'_T₂) hq₀_sq hq'_eq
      rw [hq'_eq_q₀] at hq'_T₂
      exact ⟨hp_T₁, hq'_T₂, hy₁_P₁, hy_P₂⟩
    · rintro ⟨hp_T₁, hq_T₂, hy₁_P₁, hy₂_P₂⟩
      have hP₁_eq : P₁'.2 (ψ₀ p₀) = ψ₀ q₀ := by
        rw [← ((hPieces P₁' hP₁'_mem).2.2.2.2.1 hy₁_P₁), hΘ_pq]
      refine ⟨hp_T₁, hy₁_P₁, ?_⟩
      change P₁'.2 (ψ₀ p₀) ∈ polyCellSet P₂'.1 ∩ ψ₀ '' triHull2D (crossDomTri2D m τ₂')
      rw [hP₁_eq]
      exact ⟨hy₂_P₂, q₀, hq_T₂, rfl⟩
  have hNonVert : ∀ p ∈ S_sing, ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
      p ∉ ({(crossDomTri2D m τ).1, (crossDomTri2D m τ).2.1, (crossDomTri2D m τ).2.2} :
        Set (ℝ × ℝ)) := by
    intro p hp τ₁ hp_vert
    obtain ⟨q, hq_sing, _, hyp_D, hyq_D, hΘ_pq, hΘ_qp, _, _⟩ := hSingPartner p hp
    have hp_sq : p ∈ closedSquare2 1 := hp.1
    have hq_sq : q ∈ closedSquare2 1 := hq_sing.1
    have hq_ex : ∃ T ∈ crossedGridTris m, q ∈ triHull2D T := by
      have h := hq_sq
      rw [hSqTri.2.2] at h
      exact h
    rcases hq_ex with ⟨T₂_raw, hT₂_mem, hq_T₂⟩
    rcases List.mem_map.mp hT₂_mem with ⟨τ₂, _, rfl⟩
    have hp_T₁ : p ∈ triHull2D (crossDomTri2D m τ₁) := subset_convexHull ℝ _ hp_vert
    have hDisj : DisjointCrossTri m τ₁ τ₂ :=
      (hMeshDisj τ₁ τ₂ p hp_T₁ q hq_T₂ hyp_D hΘ_pq).2
    have hyq_z : |ψ₀ q 2| < 1 := (hPsiCube q hq_sq).2
    have hΘyq_z : |Θ (ψ₀ q) 2| < 1 := by rw [hΘ_qp]; exact (hPsiCube p hp_sq).2
    obtain ⟨P₂, hP₂_mem, hyq_P₂⟩ := hExPiece (ψ₀ q) hyq_D hyq_z hΘyq_z
    have hM₂_eq : P₂.2 (ψ₀ q) = ψ₀ p := by
      rw [← ((hPieces P₂ hP₂_mem).2.2.2.2.1 hyq_P₂), hΘ_qp]
    obtain ⟨L₁, _, _, hEqL₁, hL₁_1, hL₁_21, hL₁_22, _⟩ := hChart τ₁
    obtain ⟨L₂, _, _, hEqL₂, _, _, _, hRangeL₂⟩ := hChart τ₂
    obtain ⟨M₂_inv, c_det, _, hM₂_L, _, hCof⟩ := hAffInv P₂ hP₂_mem
    let Δ₁ := crossLiftTri3D m gv cv τ₁
    let Δ₂ := crossLiftTri3D m gv cv τ₂
    have hyp_vert3 : ψ₀ p ∈ ({Δ₁.1, Δ₁.2.1, Δ₁.2.2} : Set R3) := by
      rw [hEqL₁ hp_T₁]
      rcases hp_vert with rfl | rfl | rfl
      · rw [hL₁_1]; exact Set.mem_insert _ _
      · rw [hL₁_21]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rw [hL₁_22]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hyq_range : ψ₀ q ∈ Set.range L₂ := by
      rw [hEqL₂ hq_T₂]
      exact ⟨q, rfl⟩
    rw [hRangeL₂] at hyq_range
    have hyq_orth : inner ℝ (crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1)) (ψ₀ q - Δ₂.1) = 0 :=
      hyq_range
    have hyp_aff₂ : inner ℝ (crossR3 (P₂.2 Δ₂.2.1 - P₂.2 Δ₂.1) (P₂.2 Δ₂.2.2 - P₂.2 Δ₂.1))
        (ψ₀ p - P₂.2 Δ₂.1) = 0 := by
      rw [hCof Δ₂.1 Δ₂.2.1 Δ₂.2.2 (ψ₀ p), ← hM₂_eq, hM₂_L (ψ₀ q), hyq_orth, mul_zero]
    exact (hGP_pair τ₁ τ₂ hDisj P₂ hP₂_mem).2.1 (ψ₀ p) hyp_vert3 hyp_aff₂
  constructor
  · 
    intro p₀ hp₀_sing hmax1
    obtain ⟨q₀, hq₀_sing, _, hy₁_D, hy₂_D, hΘ_pq, hΘ_qp, hMaxEq, hCsetIff⟩ :=
      hSingPartner p₀ hp₀_sing
    have hp₀_sq : p₀ ∈ closedSquare2 1 := hp₀_sing.1
    have hq₀_sq : q₀ ∈ closedSquare2 1 := hq₀_sing.1
    have hq_max1 : max (|q₀.1|) (|q₀.2|) = 1 := hMaxEq.mp hmax1
    let y₁ : R3 := ψ₀ p₀
    let y₂ : R3 := ψ₀ q₀
    obtain ⟨_, hy₁_ne01, τ₁, hBdry₁, hp₀_open, hτ₁_uniq⟩ :=
      (hMeshTrich p₀ hp₀_sq (hNonVert p₀ hp₀_sing)).1 hmax1
    obtain ⟨_, hy₂_ne01, τ₂, hBdry₂, hq₀_open, hτ₂_uniq⟩ :=
      (hMeshTrich q₀ hq₀_sq (hNonVert q₀ hq₀_sing)).1 hq_max1
    let T₁ := crossDomTri2D m τ₁
    let T₂ := crossDomTri2D m τ₂
    let Δ₁ := crossLiftTri3D m gv cv τ₁
    let Δ₂ := crossLiftTri3D m gv cv τ₂
    have hp₀_T₁ : p₀ ∈ triHull2D T₁ := (hτ₁_uniq τ₁).mpr rfl
    have hq₀_T₂ : q₀ ∈ triHull2D T₂ := (hτ₂_uniq τ₂).mpr rfl
    have hDisj₁₂ : DisjointCrossTri m τ₁ τ₂ :=
      (hMeshDisj τ₁ τ₂ p₀ hp₀_T₁ q₀ hq₀_T₂ hy₁_D hΘ_pq).2
    have hDisj₂₁ : DisjointCrossTri m τ₂ τ₁ := ⟨hDisj₁₂.1.symm, hDisj₁₂.2.symm⟩
    have hApexLt1 : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        let Δ := crossLiftTri3D m gv cv τ
        |Δ.1 0| < 1 ∧ |Δ.1 1| < 1 := by
      intro τ
      let T := crossDomTri2D m τ
      let Δ := crossLiftTri3D m gv cv τ
      have hm_lt : τ.1.1.val < 2 * m := τ.1.1.isLt
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hc1_lt : |(T.1).1| < 1 := by
        have hc0 : (0 : ℝ) ≤ (τ.1.1.val : ℝ) := Nat.cast_nonneg _
        have hc1 : (τ.1.1.val : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast τ.1.1.isLt
        have hlo : 0 < ((τ.1.1.val : ℝ) + 1 / 2) / (m : ℝ) := div_pos (by linarith) hm_pos
        have hhi : ((τ.1.1.val : ℝ) + 1 / 2) / (m : ℝ) < 2 :=
          (div_lt_iff₀ hm_pos).mpr (by linarith)
        change |-1 + ((τ.1.1.val : ℝ) + 1 / 2) / (m : ℝ)| < 1
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hc2_lt : |(T.1).2| < 1 := by
        have hc0 : (0 : ℝ) ≤ (τ.1.2.val : ℝ) := Nat.cast_nonneg _
        have hc1 : (τ.1.2.val : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast τ.1.2.isLt
        have hlo : 0 < ((τ.1.2.val : ℝ) + 1 / 2) / (m : ℝ) := div_pos (by linarith) hm_pos
        have hhi : ((τ.1.2.val : ℝ) + 1 / 2) / (m : ℝ) < 2 :=
          (div_lt_iff₀ hm_pos).mpr (by linarith)
        change |-1 + ((τ.1.2.val : ℝ) + 1 / 2) / (m : ℝ)| < 1
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hT1_sq : T.1 ∈ closedSquare2 1 := hTriSubSq τ (hVertsInHull T).1
      obtain ⟨L_τ, _, _, hEqL, hL1, _, _, _⟩ := hChart τ
      have hψT1 : ψ₀ T.1 = Δ.1 := by rw [hEqL (hVertsInHull T).1, hL1]
      have hΔ1_cube : Δ.1 ∈ closedCube3 1 := hψT1 ▸ (hPsiCube T.1 hT1_sq).1
      have hMaxNe : max (|Δ.1 0|) (|Δ.1 1|) ≠ 1 := by
        intro hEq
        have hEq' : max (|ψ₀ T.1 0|) (|ψ₀ T.1 1|) = 1 := by rwa [hψT1]
        rw [hPsiMaxIff T.1 hT1_sq] at hEq'
        exact ne_of_lt (max_lt hc1_lt hc2_lt) hEq'
      have hMaxLe : max (|Δ.1 0|) (|Δ.1 1|) ≤ 1 := max_le (hΔ1_cube 0) (hΔ1_cube 1)
      exact max_lt_iff.mp (lt_of_le_of_ne hMaxLe hMaxNe)
    have hAxisSignLock : ∀ (i_ax j_perp : Fin 3) (σ : ℝ) (n_w y : R3),
        ((i_ax = 0 ∧ j_perp = 1) ∨ (i_ax = 1 ∧ j_perp = 0)) →
        (σ = 1 ∨ σ = -1) →
        (∀ z : R3, inner ℝ n_w z = σ * z i_ax) →
        y ∈ closedCube3 1 →
        |y 0| ≠ |y 1| →
        inner ℝ n_w y = 1 →
        ∃ δ_w : ℝ, 0 < δ_w ∧
          (∀ z ∈ closedCube3 1, max (|z 0|) (|z 1|) < 1 → inner ℝ n_w z < 1) ∧
          (∀ z ∈ closedCube3 1, max (|z 0|) (|z 1|) = 1 → ‖z - y‖ < δ_w →
            inner ℝ n_w z = 1) := by
      intro i_ax j_perp σ n_w y h_ij hσ h_in hy_cube hy01 hy1
      have hy_ax_abs : |y i_ax| = 1 := by
        rw [h_in y] at hy1
        rcases hσ with rfl | rfl
        · have : y i_ax = 1 := by linarith
          simp [this]
        · have : y i_ax = -1 := by linarith
          simp [this]
      have hy_ne : |y i_ax| ≠ |y j_perp| := by
        rcases h_ij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hy01
        · exact hy01.symm
      have hy_perp_lt : |y j_perp| < 1 :=
        lt_of_le_of_ne (hy_cube j_perp) (fun h => hy_ne (hy_ax_abs.trans h.symm))
      let δ_w : ℝ := (1 - |y j_perp|) / 2
      have hδ_pos : 0 < δ_w := by dsimp [δ_w]; linarith
      have hδ_le : δ_w ≤ 1 / 2 := by dsimp [δ_w]; linarith [abs_nonneg (y j_perp)]
      refine ⟨δ_w, hδ_pos, ?_, ?_⟩
      · intro z _ hz_lt
        have hz_ax_lt : |z i_ax| < 1 := by
          rcases h_ij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (max_lt_iff.mp hz_lt).1
          · exact (max_lt_iff.mp hz_lt).2
        rcases abs_lt.mp hz_ax_lt with ⟨hz_lo, hz_hi⟩
        rw [h_in z]
        rcases hσ with rfl | rfl <;> linarith
      · intro z _ hz_max hz_dist
        have hd_perp : |z j_perp - y j_perp| < δ_w :=
          lt_of_le_of_lt
            (by simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (z - y) j_perp) hz_dist
        have hd_ax : |z i_ax - y i_ax| < δ_w :=
          lt_of_le_of_lt
            (by simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (z - y) i_ax) hz_dist
        have hz_perp_lt : |z j_perp| < 1 := by
          rcases abs_lt.mp hd_perp with ⟨h1, h2⟩
          rcases abs_lt.mp hy_perp_lt with ⟨h3, h4⟩
          have habs1 := le_abs_self (y j_perp)
          have habs2 := neg_le_abs (y j_perp)
          exact abs_lt.mpr ⟨by dsimp [δ_w] at h1; linarith, by dsimp [δ_w] at h2; linarith⟩
        have hz_ax_abs : |z i_ax| = 1 := by
          rcases h_ij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> {
            rcases max_eq_iff.mp hz_max with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
          }
        rw [h_in z]
        rw [h_in y] at hy1
        rcases abs_lt.mp hd_ax with ⟨ha1, ha2⟩
        rcases eq_or_eq_neg_of_abs_eq hz_ax_abs with hza | hza <;>
          rcases hσ with rfl | rfl <;> linarith
    have hAffExt : ∀ {u v a b : ℝ}, |u| ≤ 1 → |v| ≤ 1 → 0 < a → 0 < b → a + b = 1 →
        (a * u + b * v = 1 → u = 1 ∧ v = 1) ∧
        (a * u + b * v = -1 → u = -1 ∧ v = -1) := by
      intro u v a b hu hv ha hb hab
      rcases abs_le.mp hu with ⟨hu1, hu2⟩
      rcases abs_le.mp hv with ⟨hv1, hv2⟩
      exact ⟨fun h => ⟨by nlinarith, by nlinarith⟩, fun h => ⟨by nlinarith, by nlinarith⟩⟩
    have hLatWall : ∀ (p : ℝ × ℝ) (τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4),
        let T := crossDomTri2D m τ
        let Δ := crossLiftTri3D m gv cv τ
        p ∈ openSegment ℝ T.2.1 T.2.2 →
        max (|p.1|) (|p.2|) = 1 →
        |ψ₀ p 0| ≠ |ψ₀ p 1| →
        ∃ (h_wall : R3 × ℝ) (δ_w : ℝ),
          h_wall ∈ pullbackCubePlanes 1 ∧
          h_wall.1 2 = 0 ∧
          inner ℝ h_wall.1 (ψ₀ p) = 1 ∧
          inner ℝ h_wall.1 Δ.2.1 = 1 ∧
          inner ℝ h_wall.1 Δ.2.2 = 1 ∧
          inner ℝ h_wall.1 Δ.1 < 1 ∧
          0 < δ_w ∧
          (∀ z ∈ closedCube3 1, max (|z 0|) (|z 1|) < 1 → inner ℝ h_wall.1 z < 1) ∧
          (∀ z ∈ closedCube3 1, max (|z 0|) (|z 1|) = 1 → ‖z - ψ₀ p‖ < δ_w →
            inner ℝ h_wall.1 z = 1) := by
      intro p τ T Δ hp_open hp_max hy_ne
      have hB_sq : T.2.1 ∈ closedSquare2 1 := hTriSubSq τ (hVertsInHull T).2.1
      have hC_sq : T.2.2 ∈ closedSquare2 1 := hTriSubSq τ (hVertsInHull T).2.2
      have hp_T : p ∈ triHull2D T :=
        segment_subset_convexHull (by simp) (by simp) (openSegment_subset_segment ℝ _ _ hp_open)
      have hp_sq : p ∈ closedSquare2 1 := hTriSubSq τ hp_T
      have hyp_cube : ψ₀ p ∈ closedCube3 1 := (hPsiCube p hp_sq).1
      obtain ⟨L_τ, _, _, hEqL, _, hL21, hL22, _⟩ := hChart τ
      have hψB : ψ₀ T.2.1 = Δ.2.1 := by rw [hEqL (hVertsInHull T).2.1, hL21]
      have hψC : ψ₀ T.2.2 = Δ.2.2 := by rw [hEqL (hVertsInHull T).2.2, hL22]
      have hAp := hApexLt1 τ
      rcases abs_lt.mp hAp.1 with ⟨hAp0_lo, hAp0_hi⟩
      rcases abs_lt.mp hAp.2 with ⟨hAp1_lo, hAp1_hi⟩
      rcases hp_open with ⟨a, b, ha, hb, hab, hp_ab⟩
      have hp1_ab : a * (T.2.1).1 + b * (T.2.2).1 = p.1 := congrArg Prod.fst hp_ab
      have hp2_ab : a * (T.2.1).2 + b * (T.2.2).2 = p.2 := congrArg Prod.snd hp_ab
      rcases max_eq_iff.mp hp_max with ⟨hp1_abs, _⟩ | ⟨hp2_abs, _⟩
      · rcases eq_or_eq_neg_of_abs_eq hp1_abs with hp1 | hp1
        · obtain ⟨hB1, hC1⟩ := (hAffExt hB_sq.1 hC_sq.1 ha hb hab).1 (hp1_ab.trans hp1)
          let hw : R3 × ℝ := (BraidClosure.mkR3 1 0 0, 1)
          have h_in : ∀ z : R3, inner ℝ hw.1 z = (1 : ℝ) * z 0 := by
            intro z; simp [hw, PiLp.inner_apply, BraidClosure.mkR3]
          have hyp0 : ψ₀ p 0 = 1 :=
            (hCoreBdry _ (hMkCube p hp_sq)).1 (by simp [mkCubePt, BraidClosure.mkR3, hp1])
          have hΔB0 : Δ.2.1 0 = 1 := hψB ▸
            (hCoreBdry _ (hMkCube _ hB_sq)).1 (by simp [mkCubePt, BraidClosure.mkR3, hB1])
          have hΔC0 : Δ.2.2 0 = 1 := hψC ▸
            (hCoreBdry _ (hMkCube _ hC_sq)).1 (by simp [mkCubePt, BraidClosure.mkR3, hC1])
          have hy1 : inner ℝ hw.1 (ψ₀ p) = 1 := by rw [h_in, hyp0, mul_one]
          obtain ⟨δ_w, hδ, hSL1, hSL2⟩ :=
            hAxisSignLock 0 1 1 hw.1 (ψ₀ p) (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl) h_in hyp_cube hy_ne hy1
          exact ⟨hw, δ_w, by simp [hw, pullbackCubePlanes], by simp [hw, BraidClosure.mkR3],
            hy1, by rw [h_in, hΔB0, mul_one], by rw [h_in, hΔC0, mul_one],
            by rw [h_in]; linarith, hδ, hSL1, hSL2⟩
        · obtain ⟨hB1, hC1⟩ := (hAffExt hB_sq.1 hC_sq.1 ha hb hab).2 (hp1_ab.trans hp1)
          let hw : R3 × ℝ := (BraidClosure.mkR3 (-1) 0 0, 1)
          have h_in : ∀ z : R3, inner ℝ hw.1 z = (-1 : ℝ) * z 0 := by
            intro z; simp [hw, PiLp.inner_apply, BraidClosure.mkR3]
          have hyp0 : ψ₀ p 0 = -1 :=
            (hCoreBdry _ (hMkCube p hp_sq)).2.1 (by simp [mkCubePt, BraidClosure.mkR3, hp1])
          have hΔB0 : Δ.2.1 0 = -1 := hψB ▸
            (hCoreBdry _ (hMkCube _ hB_sq)).2.1 (by simp [mkCubePt, BraidClosure.mkR3, hB1])
          have hΔC0 : Δ.2.2 0 = -1 := hψC ▸
            (hCoreBdry _ (hMkCube _ hC_sq)).2.1 (by simp [mkCubePt, BraidClosure.mkR3, hC1])
          have hy1 : inner ℝ hw.1 (ψ₀ p) = 1 := by rw [h_in, hyp0]; norm_num
          obtain ⟨δ_w, hδ, hSL1, hSL2⟩ :=
            hAxisSignLock 0 1 (-1) hw.1 (ψ₀ p) (Or.inl ⟨rfl, rfl⟩) (Or.inr rfl) h_in hyp_cube hy_ne hy1
          exact ⟨hw, δ_w, by simp [hw, pullbackCubePlanes], by simp [hw, BraidClosure.mkR3],
            hy1, by rw [h_in, hΔB0]; norm_num, by rw [h_in, hΔC0]; norm_num,
            by rw [h_in]; linarith, hδ, hSL1, hSL2⟩
      · rcases eq_or_eq_neg_of_abs_eq hp2_abs with hp2 | hp2
        · obtain ⟨hB2, hC2⟩ := (hAffExt hB_sq.2 hC_sq.2 ha hb hab).1 (hp2_ab.trans hp2)
          let hw : R3 × ℝ := (BraidClosure.mkR3 0 1 0, 1)
          have h_in : ∀ z : R3, inner ℝ hw.1 z = (1 : ℝ) * z 1 := by
            intro z; simp [hw, PiLp.inner_apply, Fin.sum_univ_three, BraidClosure.mkR3]
          have hyp1 : ψ₀ p 1 = 1 :=
            (hCoreBdry _ (hMkCube p hp_sq)).2.2.1 (by simp [mkCubePt, BraidClosure.mkR3, hp2])
          have hΔB1 : Δ.2.1 1 = 1 := hψB ▸
            (hCoreBdry _ (hMkCube _ hB_sq)).2.2.1 (by simp [mkCubePt, BraidClosure.mkR3, hB2])
          have hΔC1 : Δ.2.2 1 = 1 := hψC ▸
            (hCoreBdry _ (hMkCube _ hC_sq)).2.2.1 (by simp [mkCubePt, BraidClosure.mkR3, hC2])
          have hy1 : inner ℝ hw.1 (ψ₀ p) = 1 := by rw [h_in, hyp1, mul_one]
          obtain ⟨δ_w, hδ, hSL1, hSL2⟩ :=
            hAxisSignLock 1 0 1 hw.1 (ψ₀ p) (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl) h_in hyp_cube hy_ne hy1
          exact ⟨hw, δ_w, by simp [hw, pullbackCubePlanes], by simp [hw, BraidClosure.mkR3],
            hy1, by rw [h_in, hΔB1, mul_one], by rw [h_in, hΔC1, mul_one],
            by rw [h_in]; linarith, hδ, hSL1, hSL2⟩
        · obtain ⟨hB2, hC2⟩ := (hAffExt hB_sq.2 hC_sq.2 ha hb hab).2 (hp2_ab.trans hp2)
          let hw : R3 × ℝ := (BraidClosure.mkR3 0 (-1) 0, 1)
          have h_in : ∀ z : R3, inner ℝ hw.1 z = (-1 : ℝ) * z 1 := by
            intro z; simp [hw, PiLp.inner_apply, Fin.sum_univ_three, BraidClosure.mkR3]
          have hyp1 : ψ₀ p 1 = -1 :=
            (hCoreBdry _ (hMkCube p hp_sq)).2.2.2.1 (by simp [mkCubePt, BraidClosure.mkR3, hp2])
          have hΔB1 : Δ.2.1 1 = -1 := hψB ▸
            (hCoreBdry _ (hMkCube _ hB_sq)).2.2.2.1 (by simp [mkCubePt, BraidClosure.mkR3, hB2])
          have hΔC1 : Δ.2.2 1 = -1 := hψC ▸
            (hCoreBdry _ (hMkCube _ hC_sq)).2.2.2.1 (by simp [mkCubePt, BraidClosure.mkR3, hC2])
          have hy1 : inner ℝ hw.1 (ψ₀ p) = 1 := by rw [h_in, hyp1]; norm_num
          obtain ⟨δ_w, hδ, hSL1, hSL2⟩ :=
            hAxisSignLock 1 0 (-1) hw.1 (ψ₀ p) (Or.inr ⟨rfl, rfl⟩) (Or.inr rfl) h_in hyp_cube hy_ne hy1
          exact ⟨hw, δ_w, by simp [hw, pullbackCubePlanes], by simp [hw, BraidClosure.mkR3],
            hy1, by rw [h_in, hΔB1]; norm_num, by rw [h_in, hΔC1]; norm_num,
            by rw [h_in]; linarith, hδ, hSL1, hSL2⟩
    obtain ⟨h_wall₁, δ_w₁, hw₁_mem, hw₁_z, hw₁_y1, hw₁_B1, hw₁_C1, hw₁_A1,
      hδ_w₁, hSL₁_lt, hSL₁_eq⟩ := hLatWall p₀ τ₁ hp₀_open hmax1 hy₁_ne01
    obtain ⟨h_wall₂, _, hw₂_mem, hw₂_z, hw₂_y2, hw₂_B2, hw₂_C2, _, _, _, _⟩ :=
      hLatWall q₀ τ₂ hq₀_open hq_max1 hy₂_ne01
    obtain ⟨L₁, π₁, hπL₁, hEqL₁, hL₁_1, hL₁_21, hL₁_22, hRangeL₁⟩ := hChart τ₁
    obtain ⟨L₂, π₂, hπL₂, hEqL₂, hL₂_1, hL₂_21, hL₂_22, hRangeL₂⟩ := hChart τ₂
    have hy₁_z : |y₁ 2| < 1 := (hPsiCube p₀ hp₀_sq).2
    have hy₂_z : |y₂ 2| < 1 := (hPsiCube q₀ hq₀_sq).2
    have hΘy₁_z : |Θ y₁ 2| < 1 := hΘ_pq.symm ▸ hy₂_z
    have hΘy₂_z : |Θ y₂ 2| < 1 := hΘ_qp.symm ▸ hy₁_z
    obtain ⟨P₁_0, hP₁_0_mem, hy₁_P₁0⟩ := hExPiece y₁ hy₁_D hy₁_z hΘy₁_z
    obtain ⟨P₂_0, hP₂_0_mem, hy₂_P₂0⟩ := hExPiece y₂ hy₂_D hy₂_z hΘy₂_z
    have hy₁_seg₁ : y₁ ∈ segment ℝ Δ₁.2.1 Δ₁.2.2 := by
      have hseg : L₁ p₀ ∈ segment ℝ (L₁ T₁.2.1) (L₁ T₁.2.2) :=
        image_segment ℝ L₁ T₁.2.1 T₁.2.2 ▸
          Set.mem_image_of_mem L₁ (openSegment_subset_segment ℝ _ _ hp₀_open)
      rwa [← hEqL₁ hp₀_T₁, hL₁_21, hL₁_22] at hseg
    have hy₂_seg₂ : y₂ ∈ segment ℝ Δ₂.2.1 Δ₂.2.2 := by
      have hseg : L₂ q₀ ∈ segment ℝ (L₂ T₂.2.1) (L₂ T₂.2.2) :=
        image_segment ℝ L₂ T₂.2.1 T₂.2.2 ▸
          Set.mem_image_of_mem L₂ (openSegment_subset_segment ℝ _ _ hq₀_open)
      rwa [← hEqL₂ hq₀_T₂, hL₂_21, hL₂_22] at hseg
    have hy₁_copl : ∀ h ∈ deckPlanes, inner ℝ h.1 y₁ = h.2 → IsCoplanarPlanePair h_wall₁ h := by
      intro h hh_deck hh_eq
      have hy₁_M₂0 : y₁ ∈ segment ℝ (P₂_0.2 Δ₂.2.1) (P₂_0.2 Δ₂.2.2) := by
        have hEq : P₂_0.2 y₂ = y₁ := by
          rw [← ((hPieces P₂_0 hP₂_0_mem).2.2.2.2.1 hy₂_P₂0), hΘ_qp]
        rw [← hEq, ← image_segment ℝ P₂_0.2 Δ₂.2.1 Δ₂.2.2]
        exact Set.mem_image_of_mem P₂_0.2 hy₂_seg₂
      have hgp := ((hGP_pair τ₁ τ₂ hDisj₁₂ P₂_0 hP₂_0_mem).2.2.2.2.2.2.1 hBdry₁ hBdry₂
        y₁ ⟨hy₁_seg₁, hy₁_M₂0⟩).2 h_wall₁ hw₁_mem ⟨hw₁_z, hw₁_y1⟩ h (hDeck_rich h hh_deck).2
      by_contra h_ncopl
      exact hgp h_ncopl hh_eq
    have hy₂_copl : ∀ h ∈ deckPlanes, inner ℝ h.1 y₂ = h.2 → IsCoplanarPlanePair h_wall₂ h := by
      intro h hh_deck hh_eq
      have hy₂_M₁0 : y₂ ∈ segment ℝ (P₁_0.2 Δ₁.2.1) (P₁_0.2 Δ₁.2.2) := by
        have hEq : P₁_0.2 y₁ = y₂ := by
          rw [← ((hPieces P₁_0 hP₁_0_mem).2.2.2.2.1 hy₁_P₁0), hΘ_pq]
        rw [← hEq, ← image_segment ℝ P₁_0.2 Δ₁.2.1 Δ₁.2.2]
        exact Set.mem_image_of_mem P₁_0.2 hy₁_seg₁
      have hgp := ((hGP_pair τ₂ τ₁ hDisj₂₁ P₁_0 hP₁_0_mem).2.2.2.2.2.2.1 hBdry₂ hBdry₁
        y₂ ⟨hy₂_seg₂, hy₂_M₁0⟩).2 h_wall₂ hw₂_mem ⟨hw₂_z, hw₂_y2⟩ h (hDeck_rich h hh_deck).2
      by_contra h_ncopl
      exact hgp h_ncopl hh_eq
    obtain ⟨⟨i₁, hy₁_P₁, hi₁_uniq⟩, hBall_gen₁⟩ :=
      hUniq_bdry y₁ hy₁_D hy₁_z hΘy₁_z h_wall₁ hw₁_mem ⟨hw₁_z, hw₁_y1, hy₁_ne01⟩ hy₁_copl
    obtain ⟨r₁, hr₁, hBall₁⟩ := hBall_gen₁ i₁ hy₁_P₁
    obtain ⟨⟨i₂, hy₂_P₂, hi₂_uniq⟩, hBall_gen₂⟩ :=
      hUniq_bdry y₂ hy₂_D hy₂_z hΘy₂_z h_wall₂ hw₂_mem ⟨hw₂_z, hw₂_y2, hy₂_ne01⟩ hy₂_copl
    obtain ⟨r₂, hr₂, hBall₂⟩ := hBall_gen₂ i₂ hy₂_P₂
    have hp₀_C : p₀ ∈ C_set τ₁ τ₂ i₁ i₂ :=
      (hCsetIff τ₁ τ₂ i₁ i₂).mpr ⟨hp₀_T₁, hq₀_T₂, hy₁_P₁, hy₂_P₂⟩
    have hUniq_quad : ∀ (τ₁' τ₂' : (Fin (2 * m) × Fin (2 * m)) × Fin 4)
        (j₁ j₂ : Fin cleanPieces.length),
        p₀ ∈ C_set τ₁' τ₂' j₁ j₂ →
        τ₁' = τ₁ ∧ τ₂' = τ₂ ∧ j₁ = i₁ ∧ j₂ = i₂ := by
      intro τ₁' τ₂' j₁ j₂ hC'
      rcases (hCsetIff τ₁' τ₂' j₁ j₂).mp hC' with ⟨hp', hq', hj₁', hj₂'⟩
      exact ⟨(hτ₁_uniq τ₁').mp hp', (hτ₂_uniq τ₂').mp hq', hi₁_uniq j₁ hj₁', hi₂_uniq j₂ hj₂'⟩
    
    let P₁ := cleanPieces[i₁.val]'i₁.isLt
    let P₂ := cleanPieces[i₂.val]'i₂.isLt
    have hP₁_mem : P₁ ∈ cleanPieces := List.getElem_mem _
    have hP₂_mem : P₂ ∈ cleanPieces := List.getElem_mem _
    let M₂ : R3 →ᵃ[ℝ] R3 := P₂.2
    obtain ⟨M₂_inv, c_det, hc_ne, hM₂_L, hM₂_R, hCof₂⟩ := hAffInv P₂ hP₂_mem
    have hM₂_y₂ : M₂ y₂ = y₁ := by
      rw [← ((hPieces P₂ hP₂_mem).2.2.2.2.1 hy₂_P₂), hΘ_qp]
    rcases hp₀_open with ⟨a₁, b₁, ha₁_pos, hb₁_pos, hab₁, hp₀_ab⟩
    rcases hq₀_open with ⟨a₂, b₂, ha₂_pos, hb₂_pos, hab₂, hq₀_ab⟩
    have hy₂_ab : y₂ = a₂ • Δ₂.2.1 + b₂ • Δ₂.2.2 := by
      change ψ₀ q₀ = _
      rw [hEqL₂ hq₀_T₂, ← hq₀_ab, hAffComb2 L₂ _ _ a₂ b₂ hab₂, hL₂_21, hL₂_22]
    have hy₁_M₂_ab : y₁ = a₂ • M₂ Δ₂.2.1 + b₂ • M₂ Δ₂.2.2 := by
      rw [← hM₂_y₂, hy₂_ab, hAffComb2 M₂ Δ₂.2.1 Δ₂.2.2 a₂ b₂ hab₂]
    
    have hM₂_base_wall : inner ℝ h_wall₁.1 (M₂ Δ₂.2.1) = 1 ∧
        inner ℝ h_wall₁.1 (M₂ Δ₂.2.2) = 1 := by
      let B_s : ℝ := max (‖Δ₂.2.2 - Δ₂.2.1‖ + 1) (‖M₂ Δ₂.2.2 - M₂ Δ₂.2.1‖ + 1)
      have hBs_ge1 : 1 ≤ B_s := le_trans (by linarith [norm_nonneg (Δ₂.2.2 - Δ₂.2.1)])
        (le_max_left _ _)
      have hBs_pos : 0 < B_s := by linarith
      let m_num : ℝ := min (min a₂ b₂) (min r₂ δ_w₁)
      have hm_pos : 0 < m_num :=
        lt_min (lt_min ha₂_pos hb₂_pos) (lt_min hr₂ hδ_w₁)
      let s₀ : ℝ := m_num / (2 * B_s)
      have hs₀_pos : 0 < s₀ := div_pos hm_pos (by linarith)
      have hs₀_Bs : s₀ * B_s < m_num := by
        have h1 : s₀ * B_s = m_num / 2 := by dsimp [s₀]; field_simp [ne_of_gt hBs_pos]
        linarith
      have hs₀_a₂ : s₀ < a₂ := by
        have : m_num ≤ a₂ := le_trans (min_le_left _ _) (min_le_left _ _)
        nlinarith
      have hs₀_b₂ : s₀ < b₂ := by
        have : m_num ≤ b₂ := le_trans (min_le_left _ _) (min_le_right _ _)
        nlinarith
      have hs₀_r₂ : s₀ * ‖Δ₂.2.2 - Δ₂.2.1‖ < r₂ := by
        have h1 : ‖Δ₂.2.2 - Δ₂.2.1‖ + 1 ≤ B_s := le_max_left _ _
        have h2 : m_num ≤ r₂ := le_trans (min_le_right _ _) (min_le_left _ _)
        nlinarith
      have hs₀_δw : s₀ * ‖M₂ Δ₂.2.2 - M₂ Δ₂.2.1‖ < δ_w₁ := by
        have h1 : ‖M₂ Δ₂.2.2 - M₂ Δ₂.2.1‖ + 1 ≤ B_s := le_max_right _ _
        have h2 : m_num ≤ δ_w₁ := le_trans (min_le_right _ _) (min_le_right _ _)
        nlinarith
      let q_s : ℝ × ℝ := (a₂ - s₀) • T₂.2.1 + (b₂ + s₀) • T₂.2.2
      have hqs_seg : q_s ∈ segment ℝ T₂.2.1 T₂.2.2 :=
        ⟨a₂ - s₀, b₂ + s₀, by linarith, by linarith, by linarith, rfl⟩
      have hqs_T₂ : q_s ∈ triHull2D T₂ :=
        segment_subset_convexHull (by simp) (by simp) hqs_seg
      have hqs_sq : q_s ∈ closedSquare2 1 := hTriSubSq τ₂ hqs_T₂
      let z_s : R3 := ψ₀ q_s
      have hzs_cube : z_s ∈ closedCube3 1 := (hPsiCube q_s hqs_sq).1
      have hzs_eq : z_s = y₂ + s₀ • (Δ₂.2.2 - Δ₂.2.1) := by
        change ψ₀ q_s = _
        rw [hEqL₂ hqs_T₂, hAffComb2 L₂ T₂.2.1 T₂.2.2 (a₂ - s₀) (b₂ + s₀) (by linarith),
          hL₂_21, hL₂_22, hy₂_ab]
        module
      have hzs_ball : z_s ∈ Metric.ball y₂ r₂ := by
        rw [Metric.mem_ball, dist_eq_norm, hzs_eq, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hs₀_pos)]
        exact hs₀_r₂
      have hzs_P₂ : z_s ∈ polyCellSet P₂.1 := hBall₂ ⟨hzs_ball, hzs_cube⟩
      have hzs_D : z_s ∈ D_til := (hPieces P₂ hP₂_mem).2.2.1 hzs_P₂
      have hzs_w2 : inner ℝ h_wall₂.1 z_s = 1 := by
        rw [hzs_eq, inner_add_right, inner_smul_right, inner_sub_right, hw₂_y2, hw₂_B2, hw₂_C2]
        ring
      have hzs_max1 : max (|z_s 0|) (|z_s 1|) = 1 := by
        have hle : max (|z_s 0|) (|z_s 1|) ≤ 1 := max_le (hzs_cube 0) (hzs_cube 1)
        have hge : 1 ≤ max (|z_s 0|) (|z_s 1|) := by
          have hw₂' := hw₂_mem
          simp only [pullbackCubePlanes, List.mem_cons, List.not_mem_nil, or_false] at hw₂'
          rcases hw₂' with rfl | rfl | rfl | rfl | h_bad | h_bad
          · simp [PiLp.inner_apply, BraidClosure.mkR3] at hzs_w2
            exact le_trans (by simp [hzs_w2]) (le_max_left _ _)
          · simp [PiLp.inner_apply, BraidClosure.mkR3] at hzs_w2
            have : z_s 0 = -1 := by linarith
            exact le_trans (by simp [this]) (le_max_left _ _)
          · simp [PiLp.inner_apply, Fin.sum_univ_three, BraidClosure.mkR3] at hzs_w2
            exact le_trans (by simp [hzs_w2]) (le_max_right _ _)
          · simp [PiLp.inner_apply, Fin.sum_univ_three, BraidClosure.mkR3] at hzs_w2
            have : z_s 1 = -1 := by linarith
            exact le_trans (by simp [this]) (le_max_right _ _)
          · exfalso; simp [h_bad, BraidClosure.mkR3] at hw₂_z
          · exfalso; simp [h_bad, BraidClosure.mkR3] at hw₂_z
        exact le_antisymm hle hge
      have hM₂zs_eq_Θ : M₂ z_s = Θ z_s := ((hPieces P₂ hP₂_mem).2.2.2.2.1 hzs_P₂).symm
      have hM₂zs_cube : M₂ z_s ∈ closedCube3 1 := hM₂zs_eq_Θ ▸ hD_cube (hΘ_maps hzs_D)
      have hM₂zs_max1 : max (|M₂ z_s 0|) (|M₂ z_s 1|) = 1 := by
        rw [hM₂zs_eq_Θ]
        exact (hΘ_bdry z_s hzs_D).mpr hzs_max1
      have hM₂zs_shift : M₂ z_s = y₁ + s₀ • (M₂ Δ₂.2.2 - M₂ Δ₂.2.1) := by
        rw [hzs_eq, hAffShift M₂ y₂ Δ₂.2.2 Δ₂.2.1 s₀, hM₂_y₂]
      have hM₂zs_dist : ‖M₂ z_s - y₁‖ < δ_w₁ := by
        rw [hM₂zs_shift, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hs₀_pos)]
        exact hs₀_δw
      have hM₂zs_w1 : inner ℝ h_wall₁.1 (M₂ z_s) = 1 :=
        hSL₁_eq (M₂ z_s) hM₂zs_cube hM₂zs_max1 hM₂zs_dist
      rw [hM₂zs_shift, inner_add_right, inner_smul_right, inner_sub_right, hw₁_y1] at hM₂zs_w1
      have hBC_eq : inner ℝ h_wall₁.1 (M₂ Δ₂.2.1) = inner ℝ h_wall₁.1 (M₂ Δ₂.2.2) := by
        nlinarith
      have hBC_comb : a₂ * inner ℝ h_wall₁.1 (M₂ Δ₂.2.1) +
          b₂ * inner ℝ h_wall₁.1 (M₂ Δ₂.2.2) = 1 := by
        have h : inner ℝ h_wall₁.1 y₁ = 1 := hw₁_y1
        rw [hy₁_M₂_ab, inner_add_right, inner_smul_right, inner_smul_right] at h
        exact h
      exact ⟨by nlinarith, by nlinarith⟩
    
    have hM₂_apex_lt1 : inner ℝ h_wall₁.1 (M₂ Δ₂.1) < 1 := by
      let B_t : ℝ := ‖Δ₂.1 - y₂‖ + 1
      have hBt_ge1 : 1 ≤ B_t := by dsimp [B_t]; linarith [norm_nonneg (Δ₂.1 - y₂)]
      let t₀ : ℝ := min (1 / 2) (r₂ / (2 * B_t))
      have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (div_pos hr₂ (by linarith))
      have ht₀_lt1 : t₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have ht₀_r₂ : t₀ * ‖Δ₂.1 - y₂‖ < r₂ := by
        have h1 : t₀ ≤ r₂ / (2 * B_t) := min_le_right _ _
        have h2 : (r₂ / (2 * B_t)) * B_t = r₂ / 2 := by field_simp [show B_t ≠ 0 by linarith]
        have h3 : t₀ * B_t ≤ r₂ / 2 := by nlinarith
        dsimp [B_t] at h3
        nlinarith [norm_nonneg (Δ₂.1 - y₂)]
      let q_t : ℝ × ℝ := t₀ • T₂.1 + ((1 - t₀) * a₂) • T₂.2.1 + ((1 - t₀) * b₂) • T₂.2.2
      have hsum_t : t₀ + (1 - t₀) * a₂ + (1 - t₀) * b₂ = 1 := by nlinarith
      have hqt_int : q_t ∈ interior (triHull2D T₂) := by
        rw [(hMeshTri τ₂).2.2.2.1]
        exact ⟨t₀, (1 - t₀) * a₂, (1 - t₀) * b₂, ht₀_pos,
          mul_pos (by linarith) ha₂_pos, mul_pos (by linarith) hb₂_pos, hsum_t, rfl⟩
      have hqt_max_lt : max (|q_t.1|) (|q_t.2|) < 1 := (hMeshTri τ₂).2.2.1 q_t hqt_int
      have hqt_T₂ : q_t ∈ triHull2D T₂ := interior_subset hqt_int
      have hqt_sq : q_t ∈ closedSquare2 1 := hTriSubSq τ₂ hqt_T₂
      let z_t : R3 := ψ₀ q_t
      have hzt_cube : z_t ∈ closedCube3 1 := (hPsiCube q_t hqt_sq).1
      have hzt_eq : z_t = (1 - t₀) • y₂ + t₀ • Δ₂.1 := by
        change ψ₀ q_t = _
        rw [hEqL₂ hqt_T₂,
          hAffComb3 L₂ T₂.1 T₂.2.1 T₂.2.2 t₀ ((1 - t₀) * a₂) ((1 - t₀) * b₂) hsum_t,
          hL₂_1, hL₂_21, hL₂_22, hy₂_ab]
        module
      have hzt_ball : z_t ∈ Metric.ball y₂ r₂ := by
        have hdiff : z_t - y₂ = t₀ • (Δ₂.1 - y₂) := by rw [hzt_eq]; module
        rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht₀_pos)]
        exact ht₀_r₂
      have hzt_P₂ : z_t ∈ polyCellSet P₂.1 := hBall₂ ⟨hzt_ball, hzt_cube⟩
      have hzt_D : z_t ∈ D_til := (hPieces P₂ hP₂_mem).2.2.1 hzt_P₂
      have hzt_max_lt : max (|z_t 0|) (|z_t 1|) < 1 := by
        have hle : max (|z_t 0|) (|z_t 1|) ≤ 1 := max_le (hzt_cube 0) (hzt_cube 1)
        have hne : max (|z_t 0|) (|z_t 1|) ≠ 1 := by
          intro hEq
          change max (|ψ₀ q_t 0|) (|ψ₀ q_t 1|) = 1 at hEq
          rw [hPsiMaxIff q_t hqt_sq] at hEq
          exact ne_of_lt hqt_max_lt hEq
        exact lt_of_le_of_ne hle hne
      have hM₂zt_eq_Θ : M₂ z_t = Θ z_t := ((hPieces P₂ hP₂_mem).2.2.2.2.1 hzt_P₂).symm
      have hM₂zt_cube : M₂ z_t ∈ closedCube3 1 := hM₂zt_eq_Θ ▸ hD_cube (hΘ_maps hzt_D)
      have hM₂zt_max_lt : max (|M₂ z_t 0|) (|M₂ z_t 1|) < 1 := by
        rw [hM₂zt_eq_Θ]
        have hle : max (|Θ z_t 0|) (|Θ z_t 1|) ≤ 1 := max_le (hM₂zt_eq_Θ ▸ hM₂zt_cube 0)
          (hM₂zt_eq_Θ ▸ hM₂zt_cube 1)
        have hne : max (|Θ z_t 0|) (|Θ z_t 1|) ≠ 1 := by
          intro hEq
          rw [hΘ_bdry z_t hzt_D] at hEq
          exact ne_of_lt hzt_max_lt hEq
        exact lt_of_le_of_ne hle hne
      have hM₂zt_w1 : inner ℝ h_wall₁.1 (M₂ z_t) < 1 :=
        hSL₁_lt (M₂ z_t) hM₂zt_cube hM₂zt_max_lt
      have hM₂zt_comb : M₂ z_t = (1 - t₀) • y₁ + t₀ • M₂ Δ₂.1 := by
        rw [hzt_eq, hAffComb2 M₂ y₂ Δ₂.1 (1 - t₀) t₀ (by ring), hM₂_y₂]
      rw [hM₂zt_comb, inner_add_right, inner_smul_right, inner_smul_right, hw₁_y1] at hM₂zt_w1
      nlinarith
    
    have hBaryProps : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        let T := crossDomTri2D m τ
        (∀ x : ℝ × ℝ, pcr_bary0 T x + pcr_bary1 T x + pcr_bary2 T x = 1) ∧
        (∀ x : ℝ × ℝ, x = pcr_bary0 T x • T.1 + pcr_bary1 T x • T.2.1 + pcr_bary2 T x • T.2.2) ∧
        (∀ a b : ℝ, a + b = 1 →
          pcr_bary1 T (a • T.2.1 + b • T.2.2) = a ∧ pcr_bary2 T (a • T.2.1 + b • T.2.2) = b) ∧
        Continuous (pcr_bary1 T) ∧ Continuous (pcr_bary2 T) := by
      intro τ T
      have hD_ne : det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 := ne_of_gt (hDetPos τ)
      refine ⟨fun x => by unfold pcr_bary0; ring, ?_, ?_, ?_, ?_⟩
      · intro x
        unfold pcr_bary0 pcr_bary1 pcr_bary2
        ext <;> {
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          field_simp [hD_ne]
          unfold det2D; dsimp; ring
        }
      · intro a b hab
        have ha : a = 1 - b := by linarith
        constructor
        · rw [ha]; unfold pcr_bary1; field_simp [hD_ne]; unfold det2D; dsimp; ring
        · rw [ha]; unfold pcr_bary2; field_simp [hD_ne]; unfold det2D; dsimp; ring
      · unfold pcr_bary1 det2D; fun_prop
      · unfold pcr_bary2 det2D; fun_prop
    let n₁ : R3 := crossR3 (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1)
    let n₂ : R3 := crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1)
    let n₂' : R3 := crossR3 (M₂ Δ₂.2.1 - M₂ Δ₂.1) (M₂ Δ₂.2.2 - M₂ Δ₂.1)
    let d_3d : R3 := crossR3 n₁ n₂'
    have hd_nz : d_3d ≠ 0 := (hGP_pair τ₁ τ₂ hDisj₁₂ P₂ hP₂_mem).1
    have hw₁_rich : h_wall₁ ∈ richPlanes := (hDeck_rich h_wall₁ (hCube_deck h_wall₁ hw₁_mem)).2
    have hdet_w1_nz : inner ℝ h_wall₁.1 d_3d ≠ 0 := by
      rw [hCrossDet n₁ n₂' h_wall₁.1]
      exact (hGP_pair τ₁ τ₂ hDisj₁₂ P₂ hP₂_mem).2.2.2.2.2.2.2.2.2.2 h_wall₁ hw₁_rich
    let w : R3 := if inner ℝ h_wall₁.1 d_3d < 0 then d_3d else -d_3d
    have hw_nz : w ≠ 0 := by
      dsimp [w]; split_ifs
      · exact hd_nz
      · exact neg_ne_zero.mpr hd_nz
    have hw_neg : inner ℝ h_wall₁.1 w < 0 := by
      dsimp [w]; split_ifs with hlt
      · exact hlt
      · rw [inner_neg_right]
        have : 0 < inner ℝ h_wall₁.1 d_3d :=
          lt_of_le_of_ne (le_of_not_gt hlt) hdet_w1_nz.symm
        linarith
    have hw_orth : inner ℝ n₁ w = 0 ∧ inner ℝ n₂' w = 0 := by
      obtain ⟨h1, h2⟩ := hCrossOrth n₁ n₂'
      dsimp [w]; split_ifs
      · exact ⟨h1, h2⟩
      · exact ⟨by rw [inner_neg_right, neg_eq_zero]; exact h1,
               by rw [inner_neg_right, neg_eq_zero]; exact h2⟩
    let y_ray : ℝ → R3 := fun ε => y₁ + ε • w
    let p_ray : ℝ → ℝ × ℝ := fun ε => π₁ (y_ray ε)
    let q_ray : ℝ → ℝ × ℝ := fun ε => π₂ (M₂_inv (y_ray ε))
    have hy₁_L₁ : L₁ p₀ = y₁ := (hEqL₁ hp₀_T₁).symm
    have hy₂_L₂ : L₂ q₀ = y₂ := (hEqL₂ hq₀_T₂).symm
    have hL₁_pray : ∀ ε : ℝ, L₁ (p_ray ε) = y_ray ε := by
      intro ε
      have h_in_range : y_ray ε ∈ Set.range L₁ := by
        have hy₁_r : y₁ ∈ Set.range L₁ := ⟨p₀, hy₁_L₁⟩
        rw [hRangeL₁] at hy₁_r ⊢
        change inner ℝ n₁ (y₁ + ε • w - Δ₁.1) = 0
        have hrew : y₁ + ε • w - Δ₁.1 = (y₁ - Δ₁.1) + ε • w := by abel
        rw [hrew, inner_add_right, inner_smul_right, hy₁_r, hw_orth.1, mul_zero, add_zero]
      rcases h_in_range with ⟨p', hp'⟩
      dsimp [p_ray]
      rw [← hp', hπL₁ p']
    have hL₂_qray : ∀ ε : ℝ, L₂ (q_ray ε) = M₂_inv (y_ray ε) := by
      intro ε
      have hy₂_r : y₂ ∈ Set.range L₂ := ⟨q₀, hy₂_L₂⟩
      rw [hRangeL₂] at hy₂_r
      have h_in_range : M₂_inv (y_ray ε) ∈ Set.range L₂ := by
        rw [hRangeL₂]
        change inner ℝ n₂ (M₂_inv (y_ray ε) - Δ₂.1) = 0
        have hc_prod : c_det * inner ℝ n₂ (M₂_inv (y_ray ε) - Δ₂.1) = 0 := by
          rw [← hCof₂ Δ₂.1 Δ₂.2.1 Δ₂.2.2 (y_ray ε)]
          change inner ℝ n₂' (y₁ + ε • w - M₂ Δ₂.1) = 0
          have hrew : y₁ + ε • w - M₂ Δ₂.1 = (y₁ - M₂ Δ₂.1) + ε • w := by abel
          have hy₁_orth : inner ℝ n₂' (y₁ - M₂ Δ₂.1) = 0 := by
            change inner ℝ (crossR3 (M₂ Δ₂.2.1 - M₂ Δ₂.1) (M₂ Δ₂.2.2 - M₂ Δ₂.1))
              (y₁ - M₂ Δ₂.1) = 0
            rw [hCof₂ Δ₂.1 Δ₂.2.1 Δ₂.2.2 y₁, ← hM₂_y₂, hM₂_L y₂, hy₂_r, mul_zero]
          rw [hrew, inner_add_right, inner_smul_right, hy₁_orth, hw_orth.2, mul_zero, add_zero]
        exact (mul_eq_zero.mp hc_prod).resolve_left hc_ne
      rcases h_in_range with ⟨q', hq'⟩
      dsimp [q_ray]
      rw [← hq', hπL₂ q']
    obtain ⟨hB1_sum, hB1_id, hB1_seg, hCont_b11, hCont_b12⟩ := hBaryProps τ₁
    obtain ⟨hB2_sum, hB2_id, hB2_seg, hCont_b21, hCont_b22⟩ := hBaryProps τ₂
    have hα₁_pos : ∀ ε : ℝ, 0 < ε → 0 < pcr_bary0 T₁ (p_ray ε) := by
      intro ε hε
      have hExp : y_ray ε = pcr_bary0 T₁ (p_ray ε) • Δ₁.1 +
          pcr_bary1 T₁ (p_ray ε) • Δ₁.2.1 + pcr_bary2 T₁ (p_ray ε) • Δ₁.2.2 := by
        calc y_ray ε = L₁ (p_ray ε) := (hL₁_pray ε).symm
          _ = L₁ (pcr_bary0 T₁ (p_ray ε) • T₁.1 + pcr_bary1 T₁ (p_ray ε) • T₁.2.1 +
                pcr_bary2 T₁ (p_ray ε) • T₁.2.2) := congrArg L₁ (hB1_id (p_ray ε))
          _ = pcr_bary0 T₁ (p_ray ε) • Δ₁.1 + pcr_bary1 T₁ (p_ray ε) • Δ₁.2.1 +
                pcr_bary2 T₁ (p_ray ε) • Δ₁.2.2 := by
              rw [hAffComb3 L₁ T₁.1 T₁.2.1 T₁.2.2 _ _ _ (hB1_sum (p_ray ε)),
                hL₁_1, hL₁_21, hL₁_22]
      have hIn := congrArg (inner ℝ h_wall₁.1) hExp
      dsimp [y_ray] at hIn
      rw [inner_add_right, inner_smul_right, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right,
        hw₁_y1, hw₁_B1, hw₁_C1] at hIn
      have hSum := hB1_sum (p_ray ε)
      have hId : pcr_bary0 T₁ (p_ray ε) * (1 - inner ℝ h_wall₁.1 Δ₁.1) =
          -ε * inner ℝ h_wall₁.1 w := by linarith
      have hPosRhs : 0 < -ε * inner ℝ h_wall₁.1 w := by nlinarith
      have hPosGap : 0 < 1 - inner ℝ h_wall₁.1 Δ₁.1 := by linarith
      nlinarith
    have hα₂_pos : ∀ ε : ℝ, 0 < ε → 0 < pcr_bary0 T₂ (q_ray ε) := by
      intro ε hε
      have hExp : y_ray ε = pcr_bary0 T₂ (q_ray ε) • M₂ Δ₂.1 +
          pcr_bary1 T₂ (q_ray ε) • M₂ Δ₂.2.1 + pcr_bary2 T₂ (q_ray ε) • M₂ Δ₂.2.2 := by
        calc y_ray ε = M₂ (M₂_inv (y_ray ε)) := (hM₂_R (y_ray ε)).symm
          _ = M₂ (L₂ (q_ray ε)) := by rw [hL₂_qray ε]
          _ = (M₂.comp L₂) (pcr_bary0 T₂ (q_ray ε) • T₂.1 + pcr_bary1 T₂ (q_ray ε) • T₂.2.1 +
                pcr_bary2 T₂ (q_ray ε) • T₂.2.2) :=
              congrArg (M₂.comp L₂) (hB2_id (q_ray ε))
          _ = pcr_bary0 T₂ (q_ray ε) • M₂ Δ₂.1 + pcr_bary1 T₂ (q_ray ε) • M₂ Δ₂.2.1 +
                pcr_bary2 T₂ (q_ray ε) • M₂ Δ₂.2.2 := by
              rw [hAffComb3 (M₂.comp L₂) T₂.1 T₂.2.1 T₂.2.2 _ _ _ (hB2_sum (q_ray ε))]
              simp only [AffineMap.comp_apply, T₂, Δ₂, hL₂_1, hL₂_21, hL₂_22]
      have hIn := congrArg (inner ℝ h_wall₁.1) hExp
      dsimp [y_ray] at hIn
      rw [inner_add_right, inner_smul_right, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right,
        hw₁_y1, hM₂_base_wall.1, hM₂_base_wall.2] at hIn
      have hSum := hB2_sum (q_ray ε)
      have hId : pcr_bary0 T₂ (q_ray ε) * (1 - inner ℝ h_wall₁.1 (M₂ Δ₂.1)) =
          -ε * inner ℝ h_wall₁.1 w := by linarith
      have hPosRhs : 0 < -ε * inner ℝ h_wall₁.1 w := by nlinarith
      have hPosGap : 0 < 1 - inner ℝ h_wall₁.1 (M₂ Δ₂.1) := by linarith
      nlinarith
    have hy_cont : Continuous y_ray :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hp_cont : Continuous p_ray := π₁.continuous_of_finiteDimensional.comp hy_cont
    have hMinv_cont : Continuous (fun ε => M₂_inv (y_ray ε)) :=
      M₂_inv.continuous_of_finiteDimensional.comp hy_cont
    have hq_cont : Continuous q_ray := π₂.continuous_of_finiteDimensional.comp hMinv_cont
    let U_ray : Set ℝ :=
      {ε : ℝ | 0 < pcr_bary1 T₁ (p_ray ε)} ∩
      {ε : ℝ | 0 < pcr_bary2 T₁ (p_ray ε)} ∩
      {ε : ℝ | 0 < pcr_bary1 T₂ (q_ray ε)} ∩
      {ε : ℝ | 0 < pcr_bary2 T₂ (q_ray ε)} ∩
      (y_ray ⁻¹' Metric.ball y₁ r₁) ∩
      ((fun ε => M₂_inv (y_ray ε)) ⁻¹' Metric.ball y₂ r₂)
    have hOpen_Uray : IsOpen U_ray :=
      (((((isOpen_lt continuous_const (hCont_b11.comp hp_cont)).inter
          (isOpen_lt continuous_const (hCont_b12.comp hp_cont))).inter
          (isOpen_lt continuous_const (hCont_b21.comp hq_cont))).inter
          (isOpen_lt continuous_const (hCont_b22.comp hq_cont))).inter
          (Metric.isOpen_ball.preimage hy_cont)).inter
          (Metric.isOpen_ball.preimage hMinv_cont)
    have hp_ray0 : p_ray 0 = p₀ := by
      dsimp [p_ray, y_ray]
      rw [zero_smul, add_zero, ← hy₁_L₁, hπL₁ p₀]
    have hMinv_ray0 : M₂_inv (y_ray 0) = y₂ := by
      dsimp [y_ray]
      rw [zero_smul, add_zero, ← hM₂_y₂, hM₂_L y₂]
    have hq_ray0 : q_ray 0 = q₀ := by
      dsimp [q_ray]
      rw [hMinv_ray0, ← hy₂_L₂, hπL₂ q₀]
    have h0_Uray : (0 : ℝ) ∈ U_ray := by
      obtain ⟨hb11, hb12⟩ := hB1_seg a₁ b₁ hab₁
      obtain ⟨hb21, hb22⟩ := hB2_seg a₂ b₂ hab₂
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · change 0 < pcr_bary1 T₁ (p_ray 0)
        rw [hp_ray0, ← hp₀_ab, hb11]; exact ha₁_pos
      · change 0 < pcr_bary2 T₁ (p_ray 0)
        rw [hp_ray0, ← hp₀_ab, hb12]; exact hb₁_pos
      · change 0 < pcr_bary1 T₂ (q_ray 0)
        rw [hq_ray0, ← hq₀_ab, hb21]; exact ha₂_pos
      · change 0 < pcr_bary2 T₂ (q_ray 0)
        rw [hq_ray0, ← hq₀_ab, hb22]; exact hb₂_pos
      · change y_ray 0 ∈ Metric.ball y₁ r₁
        dsimp [y_ray]; rw [zero_smul, add_zero]; exact Metric.mem_ball_self hr₁
      · change M₂_inv (y_ray 0) ∈ Metric.ball y₂ r₂
        rw [hMinv_ray0]; exact Metric.mem_ball_self hr₂
    obtain ⟨δ_r, hδ_r, hSub_Uray⟩ := Metric.isOpen_iff.mp hOpen_Uray 0 h0_Uray
    let ε_star : ℝ := δ_r / 2
    have hε_pos : 0 < ε_star := by dsimp [ε_star]; linarith
    have hε_mem : ε_star ∈ U_ray := by
      apply hSub_Uray
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      dsimp [ε_star]; linarith
    rcases hε_mem with ⟨⟨⟨⟨⟨hb11_pos, hb12_pos⟩, hb21_pos⟩, hb22_pos⟩, hyε_ball⟩, hMinvε_ball⟩
    have hpε_int : p_ray ε_star ∈ interior (triHull2D T₁) := by
      rw [(hMeshTri τ₁).2.2.2.1]
      exact ⟨pcr_bary0 T₁ (p_ray ε_star), pcr_bary1 T₁ (p_ray ε_star), pcr_bary2 T₁ (p_ray ε_star),
        hα₁_pos ε_star hε_pos, hb11_pos, hb12_pos, hB1_sum _, hB1_id _⟩
    have hqε_int : q_ray ε_star ∈ interior (triHull2D T₂) := by
      rw [(hMeshTri τ₂).2.2.2.1]
      exact ⟨pcr_bary0 T₂ (q_ray ε_star), pcr_bary1 T₂ (q_ray ε_star), pcr_bary2 T₂ (q_ray ε_star),
        hα₂_pos ε_star hε_pos, hb21_pos, hb22_pos, hB2_sum _, hB2_id _⟩
    have hpε_T₁ : p_ray ε_star ∈ triHull2D T₁ := interior_subset hpε_int
    have hqε_T₂ : q_ray ε_star ∈ triHull2D T₂ := interior_subset hqε_int
    have hψ_pε : ψ₀ (p_ray ε_star) = y_ray ε_star := by
      rw [hEqL₁ hpε_T₁, hL₁_pray ε_star]
    have hψ_qε : ψ₀ (q_ray ε_star) = M₂_inv (y_ray ε_star) := by
      rw [hEqL₂ hqε_T₂, hL₂_qray ε_star]
    have hyε_cube : y_ray ε_star ∈ closedCube3 1 :=
      hψ_pε ▸ (hPsiCube _ (hTriSubSq τ₁ hpε_T₁)).1
    have hMinvε_cube : M₂_inv (y_ray ε_star) ∈ closedCube3 1 :=
      hψ_qε ▸ (hPsiCube _ (hTriSubSq τ₂ hqε_T₂)).1
    have hyε_P₁ : ψ₀ (p_ray ε_star) ∈ polyCellSet P₁.1 := by
      rw [hψ_pε]; exact hBall₁ ⟨hyε_ball, hyε_cube⟩
    have hqε_P₂ : ψ₀ (q_ray ε_star) ∈ polyCellSet P₂.1 := by
      rw [hψ_qε]; exact hBall₂ ⟨hMinvε_ball, hMinvε_cube⟩
    have hqε_D : ψ₀ (q_ray ε_star) ∈ D_til := (hPieces P₂ hP₂_mem).2.2.1 hqε_P₂
    have hΘ_qε : Θ (ψ₀ (q_ray ε_star)) = y_ray ε_star := by
      rw [(hPieces P₂ hP₂_mem).2.2.2.2.1 hqε_P₂, hψ_qε]
      exact hM₂_R (y_ray ε_star)
    have hP₁_pε : P₁.2 (ψ₀ (p_ray ε_star)) = ψ₀ (q_ray ε_star) := by
      rw [← ((hPieces P₁ hP₁_mem).2.2.2.2.1 hyε_P₁), hψ_pε, ← hΘ_qε]
      exact (hΘ_inv _ hqε_D).1
    have hpε_C : p_ray ε_star ∈ C_set τ₁ τ₂ i₁ i₂ :=
      ⟨hpε_T₁, hyε_P₁, by rw [hP₁_pε]; exact ⟨hqε_P₂, q_ray ε_star, hqε_T₂, rfl⟩⟩
    have hpε_ne : p_ray ε_star ≠ p₀ := by
      intro hEq
      have hL_eq : L₁ (p_ray ε_star) = L₁ p₀ := congrArg L₁ hEq
      rw [hL₁_pray ε_star, hy₁_L₁] at hL_eq
      dsimp [y_ray] at hL_eq
      have hsmul : ε_star • w = 0 := by
        calc ε_star • w = (y₁ + ε_star • w) - y₁ := by abel
          _ = y₁ - y₁ := by rw [hL_eq]
          _ = 0 := sub_self y₁
      rcases smul_eq_zero.mp hsmul with h0 | hw0
      · linarith
      · exact hw_nz hw0
    exact ⟨τ₁, τ₂, i₁, i₂, hp₀_C, (Set.nontrivial_iff_exists_ne hp₀_C).mpr ⟨p_ray ε_star, hpε_C, hpε_ne⟩,
      hUniq_quad⟩
  · 
    intro p₀ hp₀_sing hmax_lt τ₁_a τ₁_b hEdge
    obtain ⟨q₀, hq₀_sing, _, hy₁_D, hy₂_D, hΘ_pq, hΘ_qp, hMaxEq, hCsetIff⟩ :=
      hSingPartner p₀ hp₀_sing
    have hp₀_sq : p₀ ∈ closedSquare2 1 := hp₀_sing.1
    have hq₀_sq : q₀ ∈ closedSquare2 1 := hq₀_sing.1
    have hq_max_lt : max (|q₀.1|) (|q₀.2|) < 1 := by
      have hle : max (|q₀.1|) (|q₀.2|) ≤ 1 := max_le hq₀_sq.1 hq₀_sq.2
      have hne : max (|q₀.1|) (|q₀.2|) ≠ 1 := fun h1 =>
        ne_of_lt hmax_lt (hMaxEq.mpr h1)
      exact lt_of_le_of_ne hle hne
    let y₁ : R3 := ψ₀ p₀
    let y₂ : R3 := ψ₀ q₀
    have hLiftEdge3 : ∀ (p : ℝ × ℝ) (τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4)
        (e_X e_Y p_Z : ℝ × ℝ),
        let T := crossDomTri2D m τ
        let Δ := crossLiftTri3D m gv cv τ
        e_X ≠ e_Y →
        p ∈ openSegment ℝ e_X e_Y →
        ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) = {e_X, e_Y, p_Z} →
        (¬ isBdryCrossTri m τ ∨ e_X = T.1 ∨ e_Y = T.1) →
        ψ₀ p ∈ segment ℝ Δ.1 Δ.2.1 ∨
        ψ₀ p ∈ segment ℝ Δ.1 Δ.2.2 ∨
        (¬ isBdryCrossTri m τ ∧ ψ₀ p ∈ segment ℝ Δ.2.1 Δ.2.2) := by
      intro p τ e_X e_Y p_Z T Δ hXY_ne hp_open hVerts hIntCond
      obtain ⟨L_τ, _, _, hEqL, hL1, hL21, hL22, _⟩ := hChart τ
      have heX_mem : e_X ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) := hVerts ▸ (by simp)
      have heY_mem : e_Y ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) := hVerts ▸ (by simp)
      have hp_seg : p ∈ segment ℝ e_X e_Y := openSegment_subset_segment ℝ _ _ hp_open
      have hp_T : p ∈ triHull2D T := segment_subset_convexHull heX_mem heY_mem hp_seg
      have hψp : ψ₀ p = L_τ p := hEqL hp_T
      have hMapSeg : ∀ u v : ℝ × ℝ, p ∈ segment ℝ u v → L_τ p ∈ segment ℝ (L_τ u) (L_τ v) :=
        fun u v h => image_segment ℝ L_τ u v ▸ Set.mem_image_of_mem L_τ h
      have hD_pos : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hDetPos τ
      have h21_ne_1 : T.2.1 ≠ T.1 := by
        intro hEq; rw [hEq] at hD_pos; simp [det2D] at hD_pos
      have h22_ne_1 : T.2.2 ≠ T.1 := by
        intro hEq; rw [hEq] at hD_pos; simp [det2D] at hD_pos
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heX_mem heY_mem
      rcases heX_mem with heX | heX | heX <;> rcases heY_mem with heY | heY | heY
      · exact absurd (heX.trans heY.symm) hXY_ne
      · left; rw [hψp, ← hL1, ← hL21]; rw [heX, heY] at hp_seg; exact hMapSeg _ _ hp_seg
      · right; left; rw [hψp, ← hL1, ← hL22]; rw [heX, heY] at hp_seg; exact hMapSeg _ _ hp_seg
      · left; rw [hψp, ← hL1, ← hL21]; rw [heX, heY, segment_symm ℝ] at hp_seg
        exact hMapSeg _ _ hp_seg
      · exact absurd (heX.trans heY.symm) hXY_ne
      · right; right
        have hnb : ¬ isBdryCrossTri m τ := by
          rcases hIntCond with hnb | hx1 | hy1
          · exact hnb
          · exact absurd (heX.symm.trans hx1) h21_ne_1
          · exact absurd (heY.symm.trans hy1) h22_ne_1
        refine ⟨hnb, ?_⟩
        rw [hψp, ← hL21, ← hL22]; rw [heX, heY] at hp_seg; exact hMapSeg _ _ hp_seg
      · right; left; rw [hψp, ← hL1, ← hL22]; rw [heX, heY, segment_symm ℝ] at hp_seg
        exact hMapSeg _ _ hp_seg
      · right; right
        have hnb : ¬ isBdryCrossTri m τ := by
          rcases hIntCond with hnb | hx1 | hy1
          · exact hnb
          · exact absurd (heX.symm.trans hx1) h22_ne_1
          · exact absurd (heY.symm.trans hy1) h21_ne_1
        refine ⟨hnb, ?_⟩
        rw [hψp, ← hL21, ← hL22]; rw [heX, heY, segment_symm ℝ] at hp_seg
        exact hMapSeg _ _ hp_seg
      · exact absurd (heX.trans heY.symm) hXY_ne
    obtain ⟨hy₁_open3, _⟩ := (hMeshTrich p₀ hp₀_sq (hNonVert p₀ hp₀_sing)).2 hmax_lt
    obtain ⟨hy₂_open3, hq₀_cases⟩ := (hMeshTrich q₀ hq₀_sq (hNonVert q₀ hq₀_sing)).2 hq_max_lt
    rcases hEdge with ⟨_, hτ₁_iff, e_X, e_Y, p_Za, p_Zb, hXY_ne, hp₀_open,
      hVerts_a, hVerts_b, hInt_a, hInt_b, hdet_a, hdet_b⟩
    have hp₀_Ta : p₀ ∈ triHull2D (crossDomTri2D m τ₁_a) := (hτ₁_iff τ₁_a).mpr (Or.inl rfl)
    have hp₀_Tb : p₀ ∈ triHull2D (crossDomTri2D m τ₁_b) := (hτ₁_iff τ₁_b).mpr (Or.inr rfl)
    have hy₁_edge3 : y₁ ∈ segment ℝ (crossLiftTri3D m gv cv τ₁_a).1 (crossLiftTri3D m gv cv τ₁_a).2.1 ∨
        y₁ ∈ segment ℝ (crossLiftTri3D m gv cv τ₁_a).1 (crossLiftTri3D m gv cv τ₁_a).2.2 ∨
        (¬ isBdryCrossTri m τ₁_a ∧
          y₁ ∈ segment ℝ (crossLiftTri3D m gv cv τ₁_a).2.1 (crossLiftTri3D m gv cv τ₁_a).2.2) :=
      hLiftEdge3 p₀ τ₁_a e_X e_Y p_Za hXY_ne hp₀_open hVerts_a hInt_a
    have hy₁_z : |y₁ 2| < 1 := hy₁_open3 2
    have hy₂_z : |y₂ 2| < 1 := hy₂_open3 2
    have hΘy₁_z : |Θ y₁ 2| < 1 := hΘ_pq.symm ▸ hy₂_z
    have hΘy₂_z : |Θ y₂ 2| < 1 := hΘ_qp.symm ▸ hy₁_z
    obtain ⟨P₁_0, hP₁_0_mem, hy₁_P₁0⟩ := hExPiece y₁ hy₁_D hy₁_z hΘy₁_z
    obtain ⟨P₂_0, hP₂_0_mem, hy₂_P₂0⟩ := hExPiece y₂ hy₂_D hy₂_z hΘy₂_z
    have hM₂0_y₂ : P₂_0.2 y₂ = y₁ := by
      rw [← ((hPieces P₂_0 hP₂_0_mem).2.2.2.2.1 hy₂_P₂0), hΘ_qp]
    have hM₁0_y₁ : P₁_0.2 y₁ = y₂ := by
      rw [← ((hPieces P₁_0 hP₁_0_mem).2.2.2.2.1 hy₁_P₁0), hΘ_pq]
    
    have hq₀_int_ex : ∃ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        q₀ ∈ interior (triHull2D (crossDomTri2D m τ₂)) ∧
        ∀ τ' : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
          q₀ ∈ triHull2D (crossDomTri2D m τ') ↔ τ' = τ₂ := by
      rcases hq₀_cases with hInt₂ | ⟨τ₂_a, τ₂_b, _, hτ₂_iff, e_X2, e_Y2, p_Za2, _,
        hXY2_ne, hq₀_open2, hVerts_a2, _, hInt_a2, _, _, _⟩
      · exact hInt₂
      · exfalso
        have hq₀_Ta2 : q₀ ∈ triHull2D (crossDomTri2D m τ₂_a) := (hτ₂_iff τ₂_a).mpr (Or.inl rfl)
        have hDisj_aa : DisjointCrossTri m τ₁_a τ₂_a :=
          (hMeshDisj τ₁_a τ₂_a p₀ hp₀_Ta q₀ hq₀_Ta2 hy₁_D hΘ_pq).2
        have hy₂_edge3 := hLiftEdge3 q₀ τ₂_a e_X2 e_Y2 p_Za2 hXY2_ne hq₀_open2 hVerts_a2 hInt_a2
        let Δ₂a := crossLiftTri3D m gv cv τ₂_a
        have hy₁_Medge :
            y₁ ∈ segment ℝ (P₂_0.2 Δ₂a.1) (P₂_0.2 Δ₂a.2.1) ∨
            y₁ ∈ segment ℝ (P₂_0.2 Δ₂a.1) (P₂_0.2 Δ₂a.2.2) ∨
            (¬ isBdryCrossTri m τ₂_a ∧ y₁ ∈ segment ℝ (P₂_0.2 Δ₂a.2.1) (P₂_0.2 Δ₂a.2.2)) := by
          rw [← hM₂0_y₂]
          rcases hy₂_edge3 with h1 | h2 | ⟨hnb2, h3⟩
          · exact Or.inl (image_segment ℝ P₂_0.2 _ _ ▸ Set.mem_image_of_mem P₂_0.2 h1)
          · exact Or.inr (Or.inl (image_segment ℝ P₂_0.2 _ _ ▸ Set.mem_image_of_mem P₂_0.2 h2))
          · exact Or.inr (Or.inr ⟨hnb2, image_segment ℝ P₂_0.2 _ _ ▸ Set.mem_image_of_mem P₂_0.2 h3⟩)
        rcases hGP_pair τ₁_a τ₂_a hDisj_aa P₂_0 hP₂_0_mem with
          ⟨_, _, _, hDisj_rad1, hDisj_rad2, hDisj_grid, _, _, _, _, _⟩
        rcases hy₁_edge3 with he1 | he1 | ⟨hnb1, he1⟩
        · rcases hy₁_Medge with he2 | he2 | ⟨_, he2⟩
          · exact Set.disjoint_left.mp (hDisj_rad1 _ (by simp) _ (by simp [Δ₂a])) he1 he2
          · exact Set.disjoint_left.mp (hDisj_rad1 _ (by simp) _ (by simp [Δ₂a])) he1 he2
          · exact Set.disjoint_left.mp (hDisj_rad1 _ (by simp) _ (by simp [Δ₂a])) he1 he2
        · rcases hy₁_Medge with he2 | he2 | ⟨_, he2⟩
          · exact Set.disjoint_left.mp (hDisj_rad1 _ (by simp) _ (by simp [Δ₂a])) he1 he2
          · exact Set.disjoint_left.mp (hDisj_rad1 _ (by simp) _ (by simp [Δ₂a])) he1 he2
          · exact Set.disjoint_left.mp (hDisj_rad1 _ (by simp) _ (by simp [Δ₂a])) he1 he2
        · rcases hy₁_Medge with he2 | he2 | ⟨_, he2⟩
          · exact Set.disjoint_left.mp (hDisj_rad2 _ (by simp) _ (by simp [Δ₂a])) he1 he2
          · exact Set.disjoint_left.mp (hDisj_rad2 _ (by simp) _ (by simp [Δ₂a])) he1 he2
          · exact Set.disjoint_left.mp (hDisj_grid (Or.inl hnb1)) he1 he2
    obtain ⟨τ₂, hq₀_int, hτ₂_uniq⟩ := hq₀_int_ex
    let T₂ := crossDomTri2D m τ₂
    let Δ₂ := crossLiftTri3D m gv cv τ₂
    have hq₀_T₂ : q₀ ∈ triHull2D T₂ := interior_subset hq₀_int
    have hDisj_a : DisjointCrossTri m τ₁_a τ₂ :=
      (hMeshDisj τ₁_a τ₂ p₀ hp₀_Ta q₀ hq₀_T₂ hy₁_D hΘ_pq).2
    have hDisj_b : DisjointCrossTri m τ₁_b τ₂ :=
      (hMeshDisj τ₁_b τ₂ p₀ hp₀_Tb q₀ hq₀_T₂ hy₁_D hΘ_pq).2
    obtain ⟨L₂, π₂, hπL₂, hEqL₂, _, _, _, hRangeL₂⟩ := hChart τ₂
    
    have hy₁_avoid_rich : ∀ h ∈ richPlanes, inner ℝ h.1 y₁ ≠ h.2 := by
      intro h hh_rich hh_eq
      obtain ⟨M₂0_inv, c_det0, _, hM₂0_L, _, hCof0⟩ := hAffInv P₂_0 hP₂_0_mem
      have hy₂_r : y₂ ∈ Set.range L₂ := ⟨q₀, (hEqL₂ hq₀_T₂).symm⟩
      rw [hRangeL₂] at hy₂_r
      have hy₁_aff₂ : inner ℝ (crossR3 (P₂_0.2 Δ₂.2.1 - P₂_0.2 Δ₂.1) (P₂_0.2 Δ₂.2.2 - P₂_0.2 Δ₂.1))
          (y₁ - P₂_0.2 Δ₂.1) = 0 := by
        rw [hCof0 Δ₂.1 Δ₂.2.1 Δ₂.2.2 y₁, ← hM₂0_y₂, hM₂0_L y₂, hy₂_r, mul_zero]
      have hgp8 := (hGP_pair τ₁_a τ₂ hDisj_a P₂_0 hP₂_0_mem).2.2.2.2.2.2.2.1
      rcases hy₁_edge3 with he1 | he1 | ⟨hnb1, he1⟩
      · exact hgp8 _ (by simp) h hh_rich y₁ he1 hh_eq hy₁_aff₂
      · exact hgp8 _ (by simp) h hh_rich y₁ he1 hh_eq hy₁_aff₂
      · exact hgp8 _ (by simp [hnb1]) h hh_rich y₁ he1 hh_eq hy₁_aff₂
    have hy₁_avoid_deck : ∀ h ∈ deckPlanes, inner ℝ h.1 y₁ ≠ h.2 :=
      fun h hh => hy₁_avoid_rich h (hDeck_rich h hh).2
    have hy₂_avoid_deck : ∀ h ∈ deckPlanes, inner ℝ h.1 y₂ ≠ h.2 := by
      intro h hh_deck hh_eq
      have hpb_rich : pullbackPlane3 P₁_0.2 h ∈ richPlanes :=
        ((hPieces P₁_0 hP₁_0_mem).2.2.2.2.2.1 h hh_deck).1
      have hpb_eq : inner ℝ (pullbackPlane3 P₁_0.2 h).1 y₁ = (pullbackPlane3 P₁_0.2 h).2 := by
        rw [hMC_pb P₁_0.2 h y₁, hM₁0_y₁]
        exact hh_eq
      exact hy₁_avoid_rich _ hpb_rich hpb_eq
    obtain ⟨i₁, hy₁_P₁, hi₁_uniq⟩ :=
      hUniq_int y₁ ⟨hy₁_D, hy₁_open3⟩ hΘy₁_z hy₁_avoid_deck
    obtain ⟨i₂, hy₂_P₂, hi₂_uniq⟩ :=
      hUniq_int y₂ ⟨hy₂_D, hy₂_open3⟩ hΘy₂_z hy₂_avoid_deck
    
    have hStrictListOpen : ∀ L : List (R3 × ℝ),
        IsOpen {x : R3 | ∀ g ∈ L, inner ℝ g.1 x < g.2} := by
      intro L
      induction L with
      | nil =>
        have : {x : R3 | ∀ g ∈ ([] : List (R3 × ℝ)), inner ℝ g.1 x < g.2} = Set.univ := by
          ext x; simp
        rw [this]; exact isOpen_univ
      | cons g gs ih =>
        have : {x : R3 | ∀ h ∈ g :: gs, inner ℝ h.1 x < h.2} =
            {x : R3 | inner ℝ g.1 x < g.2} ∩ {x : R3 | ∀ h ∈ gs, inner ℝ h.1 x < h.2} := by
          ext x; simp
        rw [this]
        exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih
    have hOpenBallOfAvoidDeck : ∀ P ∈ cleanPieces, ∀ y ∈ polyCellSet P.1,
        (∀ h ∈ deckPlanes, inner ℝ h.1 y ≠ h.2) →
        ∃ r : ℝ, 0 < r ∧ Metric.ball y r ⊆ polyCellSet P.1 := by
      intro P hP y hy_cell hy_avoid
      have hy_strict : y ∈ {x : R3 | ∀ g ∈ P.1, inner ℝ g.1 x < g.2} := by
        intro g hg
        have hle : inner ℝ g.1 y ≤ g.2 := hy_cell g hg
        have hne : inner ℝ g.1 y ≠ g.2 := by
          rcases ((hPieces P hP).2.1 g hg).2 with hg_in | hg_neg
          · exact hy_avoid g hg_in
          · intro hEq
            apply hy_avoid (-g.1, -g.2) hg_neg
            simp [inner_neg_left, hEq]
        exact lt_of_le_of_ne hle hne
      obtain ⟨r, hr, hBallSub⟩ := Metric.isOpen_iff.mp (hStrictListOpen P.1) y hy_strict
      exact ⟨r, hr, fun x hx g hg => le_of_lt (hBallSub hx g hg)⟩
    let P₁ := cleanPieces[i₁.val]'i₁.isLt
    let P₂ := cleanPieces[i₂.val]'i₂.isLt
    have hP₁_mem : P₁ ∈ cleanPieces := List.getElem_mem _
    have hP₂_mem : P₂ ∈ cleanPieces := List.getElem_mem _
    obtain ⟨r₁, hr₁, hBall₁⟩ := hOpenBallOfAvoidDeck P₁ hP₁_mem y₁ hy₁_P₁ hy₁_avoid_deck
    obtain ⟨r₂, hr₂, hBall₂⟩ := hOpenBallOfAvoidDeck P₂ hP₂_mem y₂ hy₂_P₂ hy₂_avoid_deck
    have hp₀_Ca : p₀ ∈ C_set τ₁_a τ₂ i₁ i₂ :=
      (hCsetIff τ₁_a τ₂ i₁ i₂).mpr ⟨hp₀_Ta, hq₀_T₂, hy₁_P₁, hy₂_P₂⟩
    have hp₀_Cb : p₀ ∈ C_set τ₁_b τ₂ i₁ i₂ :=
      (hCsetIff τ₁_b τ₂ i₁ i₂).mpr ⟨hp₀_Tb, hq₀_T₂, hy₁_P₁, hy₂_P₂⟩
    have hUniq_pair : ∀ (τ₁' τ₂' : (Fin (2 * m) × Fin (2 * m)) × Fin 4)
        (j₁ j₂ : Fin cleanPieces.length),
        p₀ ∈ C_set τ₁' τ₂' j₁ j₂ →
        (τ₁' = τ₁_a ∨ τ₁' = τ₁_b) ∧ τ₂' = τ₂ ∧ j₁ = i₁ ∧ j₂ = i₂ := by
      intro τ₁' τ₂' j₁ j₂ hC'
      rcases (hCsetIff τ₁' τ₂' j₁ j₂).mp hC' with ⟨hp', hq', hj₁', hj₂'⟩
      exact ⟨(hτ₁_iff τ₁').mp hp', (hτ₂_uniq τ₂').mp hq', hi₁_uniq j₁ hj₁', hi₂_uniq j₂ hj₂'⟩
    
    let M₂ : R3 →ᵃ[ℝ] R3 := P₂.2
    obtain ⟨M₂_inv, c_det, hc_ne, hM₂_L, hM₂_R, hCof₂⟩ := hAffInv P₂ hP₂_mem
    have hM₂_y₂ : M₂ y₂ = y₁ := by
      rw [← ((hPieces P₂ hP₂_mem).2.2.2.2.1 hy₂_P₂), hΘ_qp]
    have hy₂_L₂ : L₂ q₀ = y₂ := (hEqL₂ hq₀_T₂).symm
    have hSingleEdgeNt : ∀ (τ₁ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (p_Z : ℝ × ℝ),
        DisjointCrossTri m τ₁ τ₂ →
        ({(crossDomTri2D m τ₁).1, (crossDomTri2D m τ₁).2.1, (crossDomTri2D m τ₁).2.2} :
          Set (ℝ × ℝ)) = {e_X, e_Y, p_Z} →
        det2D (e_Y - e_X) (p_Z - e_X) ≠ 0 →
        p₀ ∈ C_set τ₁ τ₂ i₁ i₂ →
        (C_set τ₁ τ₂ i₁ i₂).Nontrivial := by
      intro τ₁ p_Z hDisj₁ hVerts₁ hdet_ne hp₀_C₁
      let T₁ := crossDomTri2D m τ₁
      let Δ₁ := crossLiftTri3D m gv cv τ₁
      obtain ⟨L₁, _, _, hEqL₁, hL₁_1, hL₁_21, hL₁_22, _⟩ := hChart τ₁
      have hp₀_T₁ : p₀ ∈ triHull2D T₁ := hp₀_C₁.1
      have hy₁_L₁ : L₁ p₀ = y₁ := (hEqL₁ hp₀_T₁).symm
      let n₂ : R3 := crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1)
      let n₂' : R3 := crossR3 (M₂ Δ₂.2.1 - M₂ Δ₂.1) (M₂ Δ₂.2.2 - M₂ Δ₂.1)
      let f : ℝ × ℝ → ℝ := fun p => inner ℝ n₂' (L₁ p - M₂ Δ₂.1)
      have hf_aff : ∀ (u v : ℝ × ℝ) (a b : ℝ), a + b = 1 →
          f (a • u + b • v) = a * f u + b * f v := by
        intro u v a b hab
        dsimp [f]
        have ha : a = 1 - b := by linarith
        have hsub : L₁ (a • u + b • v) - M₂ Δ₂.1 =
            a • (L₁ u - M₂ Δ₂.1) + b • (L₁ v - M₂ Δ₂.1) := by
          rw [hAffComb2 L₁ u v a b hab, ha]
          module
        rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
      have hf_p₀ : f p₀ = 0 := by
        dsimp [f, n₂']
        rw [hy₁_L₁, hCof₂ Δ₂.1 Δ₂.2.1 Δ₂.2.2 y₁, ← hM₂_y₂, hM₂_L y₂]
        have hy₂_r : y₂ ∈ Set.range L₂ := ⟨q₀, hy₂_L₂⟩
        rw [hRangeL₂] at hy₂_r
        change c_det * inner ℝ (crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1)) (y₂ - Δ₂.1) = 0
        rw [hy₂_r, mul_zero]
      have hf_vert_nz : ∀ u ∈ ({e_X, e_Y, p_Z} : Set (ℝ × ℝ)), f u ≠ 0 := by
        intro u hu
        have hu_T : u ∈ ({T₁.1, T₁.2.1, T₁.2.2} : Set (ℝ × ℝ)) := hVerts₁.symm ▸ hu
        have hLu_Δ : L₁ u ∈ ({Δ₁.1, Δ₁.2.1, Δ₁.2.2} : Set R3) := by
          rcases hu_T with rfl | rfl | rfl
          · rw [hL₁_1]; exact Set.mem_insert _ _
          · rw [hL₁_21]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
          · rw [hL₁_22]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        exact (hGP_pair τ₁ τ₂ hDisj₁ P₂ hP₂_mem).2.1 (L₁ u) hLu_Δ
      have hfX_nz : f e_X ≠ 0 := hf_vert_nz e_X (by simp)
      have hfY_nz : f e_Y ≠ 0 := hf_vert_nz e_Y (by simp)
      have hfZ_nz : f p_Z ≠ 0 := hf_vert_nz p_Z (by simp)
      rcases hp₀_open with ⟨a₀, b₀, ha₀_pos, hb₀_pos, hab₀, hp₀_ab⟩
      have hf_comb0 : a₀ * f e_X + b₀ * f e_Y = 0 := by
        rw [← hf_aff e_X e_Y a₀ b₀ hab₀, hp₀_ab, hf_p₀]
      have hfXY_neg : f e_X * f e_Y < 0 := by
        have hsq : 0 < (f e_X) ^ 2 := sq_pos_of_ne_zero hfX_nz
        have hpos_a : 0 < a₀ * (f e_X) ^ 2 := mul_pos ha₀_pos hsq
        have hrel : b₀ * (f e_X * f e_Y) = -(a₀ * (f e_X) ^ 2) := by
          have hbY : b₀ * f e_Y = -(a₀ * f e_X) := by linarith
          calc b₀ * (f e_X * f e_Y) = (b₀ * f e_Y) * f e_X := by ring
            _ = (-(a₀ * f e_X)) * f e_X := by rw [hbY]
            _ = -(a₀ * (f e_X) ^ 2) := by ring
        nlinarith
      have h_opp_ex : ∃ e_opp : ℝ × ℝ,
          (e_opp = e_X ∨ e_opp = e_Y) ∧ f e_opp * f p_Z < 0 := by
        have hsqZ : 0 < (f p_Z) ^ 2 := sq_pos_of_ne_zero hfZ_nz
        have hprod : (f e_X * f p_Z) * (f e_Y * f p_Z) < 0 := by nlinarith
        by_cases hXZ : f e_X * f p_Z < 0
        · exact ⟨e_X, Or.inl rfl, hXZ⟩
        · refine ⟨e_Y, Or.inr rfl, ?_⟩
          have hXZ_ge : 0 ≤ f e_X * f p_Z := le_of_not_gt hXZ
          by_contra hYZ
          have hYZ_ge : 0 ≤ f e_Y * f p_Z := le_of_not_gt hYZ
          linarith [mul_nonneg hXZ_ge hYZ_ge]
      obtain ⟨e_opp, he_opp_choice, hf_opp_neg⟩ := h_opp_ex
      have hdiff_nz : f p_Z - f e_opp ≠ 0 := by
        intro hEq
        have : f p_Z = f e_opp := sub_eq_zero.mp hEq
        rw [this] at hf_opp_neg
        nlinarith [sq_nonneg (f e_opp)]
      let θ : ℝ := -f e_opp / (f p_Z - f e_opp)
      have hθ_bounds : 0 < θ ∧ θ < 1 := by
        rcases lt_or_gt_of_ne hdiff_nz with hneg | hpos
        · have h1 : 0 < f e_opp := by nlinarith
          have h2 : f p_Z < 0 := by nlinarith
          exact ⟨div_pos_of_neg_of_neg (by linarith) hneg,
            (div_lt_one_of_neg hneg).mpr (by linarith)⟩
        · have h1 : f e_opp < 0 := by nlinarith
          have h2 : 0 < f p_Z := by nlinarith
          exact ⟨div_pos (by linarith) hpos,
            (div_lt_one hpos).mpr (by linarith)⟩
      let p_W : ℝ × ℝ := (1 - θ) • e_opp + θ • p_Z
      have he_opp_T₁ : e_opp ∈ triHull2D T₁ := by
        apply subset_convexHull ℝ {T₁.1, T₁.2.1, T₁.2.2}
        rw [hVerts₁]
        rcases he_opp_choice with rfl | rfl <;> simp
      have hpZ_T₁ : p_Z ∈ triHull2D T₁ := by
        apply subset_convexHull ℝ {T₁.1, T₁.2.1, T₁.2.2}
        rw [hVerts₁]; simp
      have hpW_T₁ : p_W ∈ triHull2D T₁ :=
        convex_convexHull ℝ _ he_opp_T₁ hpZ_T₁
          (by linarith [hθ_bounds.2]) (le_of_lt hθ_bounds.1) (by ring)
      have hf_pW : f p_W = 0 := by
        dsimp [p_W]
        rw [hf_aff e_opp p_Z (1 - θ) θ (by ring)]
        dsimp [θ]
        field_simp [hdiff_nz]
        ring
      have hpW_ne_p₀ : p_W ≠ p₀ := by
        have hdet_p₀ : det2D (e_Y - e_X) (p₀ - e_X) = 0 := by
          have ha0' : a₀ = 1 - b₀ := by linarith
          rw [← hp₀_ab, ha0']
          unfold det2D; dsimp; ring
        have hdet_pW : det2D (e_Y - e_X) (p_W - e_X) = θ * det2D (e_Y - e_X) (p_Z - e_X) := by
          rcases he_opp_choice with rfl | rfl <;> {
            dsimp [p_W]; unfold det2D; dsimp; ring
          }
        intro hEq
        rw [hEq, hdet_p₀] at hdet_pW
        exact mul_ne_zero (ne_of_gt hθ_bounds.1) hdet_ne hdet_pW.symm
      let p_seg : ℝ → ℝ × ℝ := fun s => (1 - s) • p₀ + s • p_W
      let y_seg : ℝ → R3 := fun s => L₁ (p_seg s)
      let q_seg : ℝ → ℝ × ℝ := fun s => π₂ (M₂_inv (y_seg s))
      have hp_seg_cont : Continuous p_seg :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hy_seg_cont : Continuous y_seg :=
        L₁.continuous_of_finiteDimensional.comp hp_seg_cont
      have hMinv_seg_cont : Continuous (fun s => M₂_inv (y_seg s)) :=
        M₂_inv.continuous_of_finiteDimensional.comp hy_seg_cont
      have hq_seg_cont : Continuous q_seg :=
        π₂.continuous_of_finiteDimensional.comp hMinv_seg_cont
      let U_seg : Set ℝ :=
        (y_seg ⁻¹' Metric.ball y₁ r₁) ∩
        ((fun s => M₂_inv (y_seg s)) ⁻¹' Metric.ball y₂ r₂) ∩
        (q_seg ⁻¹' interior (triHull2D T₂))
      have hOpen_Useg : IsOpen U_seg :=
        ((Metric.isOpen_ball.preimage hy_seg_cont).inter
          (Metric.isOpen_ball.preimage hMinv_seg_cont)).inter
          (isOpen_interior.preimage hq_seg_cont)
      have hy_seg0 : y_seg 0 = y₁ := by
        dsimp [y_seg, p_seg]
        rw [sub_zero, one_smul, zero_smul, add_zero, hy₁_L₁]
      have hMinv_seg0 : M₂_inv (y_seg 0) = y₂ := by
        rw [hy_seg0, ← hM₂_y₂, hM₂_L y₂]
      have hq_seg0 : q_seg 0 = q₀ := by
        dsimp [q_seg]
        rw [hMinv_seg0, ← hy₂_L₂, hπL₂ q₀]
      have h0_Useg : (0 : ℝ) ∈ U_seg := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · change y_seg 0 ∈ Metric.ball y₁ r₁
          rw [hy_seg0]; exact Metric.mem_ball_self hr₁
        · change M₂_inv (y_seg 0) ∈ Metric.ball y₂ r₂
          rw [hMinv_seg0]; exact Metric.mem_ball_self hr₂
        · change q_seg 0 ∈ interior (triHull2D T₂)
          rw [hq_seg0]; exact hq₀_int
      obtain ⟨δ_s, hδ_s, hSub_Useg⟩ := Metric.isOpen_iff.mp hOpen_Useg 0 h0_Useg
      let s_star : ℝ := min (1 / 2) (δ_s / 2)
      have hs_pos : 0 < s_star := lt_min (by norm_num) (by linarith)
      have hs_lt1 : s_star < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hs_mem : s_star ∈ U_seg := by
        apply hSub_Useg
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
        have : s_star ≤ δ_s / 2 := min_le_right _ _
        linarith
      rcases hs_mem with ⟨⟨hys_ball, hMinvs_ball⟩, hqs_int⟩
      have hps_T₁ : p_seg s_star ∈ triHull2D T₁ :=
        convex_convexHull ℝ _ hp₀_T₁ hpW_T₁ (by linarith) (le_of_lt hs_pos) (by ring)
      have hqs_T₂ : q_seg s_star ∈ triHull2D T₂ := interior_subset hqs_int
      have hψ_ps : ψ₀ (p_seg s_star) = y_seg s_star := hEqL₁ hps_T₁
      have hL₂_qs : L₂ (q_seg s_star) = M₂_inv (y_seg s_star) := by
        have h_in_range : M₂_inv (y_seg s_star) ∈ Set.range L₂ := by
          rw [hRangeL₂]
          change inner ℝ n₂ (M₂_inv (y_seg s_star) - Δ₂.1) = 0
          have hc_prod : c_det * inner ℝ n₂ (M₂_inv (y_seg s_star) - Δ₂.1) = 0 := by
            rw [← hCof₂ Δ₂.1 Δ₂.2.1 Δ₂.2.2 (y_seg s_star)]
            change f (p_seg s_star) = 0
            dsimp [p_seg]
            rw [hf_aff p₀ p_W (1 - s_star) s_star (by ring), hf_p₀, hf_pW]
            ring
          exact (mul_eq_zero.mp hc_prod).resolve_left hc_ne
        rcases h_in_range with ⟨q', hq'⟩
        dsimp [q_seg]
        rw [← hq', hπL₂ q']
      have hψ_qs : ψ₀ (q_seg s_star) = M₂_inv (y_seg s_star) := by
        rw [hEqL₂ hqs_T₂, hL₂_qs]
      have hys_P₁ : ψ₀ (p_seg s_star) ∈ polyCellSet P₁.1 := by
        rw [hψ_ps]; exact hBall₁ hys_ball
      have hqs_P₂ : ψ₀ (q_seg s_star) ∈ polyCellSet P₂.1 := by
        rw [hψ_qs]; exact hBall₂ hMinvs_ball
      have hqs_D : ψ₀ (q_seg s_star) ∈ D_til := (hPieces P₂ hP₂_mem).2.2.1 hqs_P₂
      have hΘ_qs : Θ (ψ₀ (q_seg s_star)) = y_seg s_star := by
        rw [(hPieces P₂ hP₂_mem).2.2.2.2.1 hqs_P₂, hψ_qs]
        exact hM₂_R (y_seg s_star)
      have hP₁_ps : P₁.2 (ψ₀ (p_seg s_star)) = ψ₀ (q_seg s_star) := by
        rw [← ((hPieces P₁ hP₁_mem).2.2.2.2.1 hys_P₁), hψ_ps, ← hΘ_qs]
        exact (hΘ_inv _ hqs_D).1
      have hps_C : p_seg s_star ∈ C_set τ₁ τ₂ i₁ i₂ :=
        ⟨hps_T₁, hys_P₁, by rw [hP₁_ps]; exact ⟨hqs_P₂, q_seg s_star, hqs_T₂, rfl⟩⟩
      have hps_ne : p_seg s_star ≠ p₀ := by
        intro hEq
        have hdiff : s_star • (p_W - p₀) = 0 := by
          calc s_star • (p_W - p₀) = ((1 - s_star) • p₀ + s_star • p_W) - p₀ := by module
            _ = p₀ - p₀ := by change p_seg s_star - p₀ = p₀ - p₀; rw [hEq]
            _ = 0 := sub_self p₀
        rcases smul_eq_zero.mp hdiff with hs0 | hsub0
        · linarith
        · exact hpW_ne_p₀ (sub_eq_zero.mp hsub0)
      exact (Set.nontrivial_iff_exists_ne hp₀_C₁).mpr ⟨p_seg s_star, hps_C, hps_ne⟩
    exact ⟨τ₂, i₁, i₂, hp₀_Ca, hp₀_Cb,
      hSingleEdgeNt τ₁_a p_Za hDisj_a hVerts_a (ne_of_gt hdet_a) hp₀_Ca,
      hSingleEdgeNt τ₁_b p_Zb hDisj_b hVerts_b (ne_of_lt hdet_b) hp₀_Cb,
      hUniq_pair⟩


theorem interior_crease_crossing_degree_two_germ : ∀ (d₀ : ℝ) (D_til : Set R3) (Θ : R3 → R3)
      (planes_til : List (R3 × ℝ))
      (cleanPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)))
      (deckPlanes richPlanes : List (R3 × ℝ))
      (m : ℕ) (ε_bic ρ_gp : ℝ)
      (gv : GridVert m → R3) (cv : Fin (2 * m) × Fin (2 * m) → R3),
      IsCleanDeckChamberSystem d₀ D_til Θ planes_til cleanPieces deckPlanes richPlanes →
      IsGeneralPositionGridLift m cleanPieces richPlanes gv cv →
      IsCrossedGridBicollarCore m ε_bic gv cv →
      HasCrossedGridMeshProps d₀ D_til Θ m ε_bic ρ_gp gv cv →
      let Ψ := crossedGridBicollar m ε_bic gv cv
      let ψ₀ : ℝ × ℝ → R3 := fun p => Ψ (mkCubePt p 0)
      let S_sing := doubleSingSet2D D_til Θ m ε_bic gv cv
      let C_set := cellPairDoubleSet cleanPieces m ε_bic gv cv
      ∀ (p₀ q₀ : ℝ × ℝ) (τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4),
        p₀ ∈ S_sing →
        q₀ ∈ closedSquare2 1 →
        Θ (ψ₀ p₀) = ψ₀ q₀ →
        p₀ ∈ interior (triHull2D (crossDomTri2D m τ₁)) →
        q₀ ∈ interior (triHull2D (crossDomTri2D m τ₂)) →
        ((∃ h ∈ deckPlanes, inner ℝ h.1 (ψ₀ p₀) = h.2) ∨
         (∃ h ∈ deckPlanes, inner ℝ h.1 (ψ₀ q₀) = h.2)) →
        ∃ (p_a p_b : Fin cleanPieces.length × Fin cleanPieces.length),
          p_a ≠ p_b ∧
          p₀ ∈ C_set τ₁ τ₂ p_a.1 p_a.2 ∧
          p₀ ∈ C_set τ₁ τ₂ p_b.1 p_b.2 ∧
          (C_set τ₁ τ₂ p_a.1 p_a.2).Nontrivial ∧
          (C_set τ₁ τ₂ p_b.1 p_b.2).Nontrivial ∧
          (∀ (τ₁' τ₂' : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (j₁ j₂ : Fin cleanPieces.length),
            p₀ ∈ C_set τ₁' τ₂' j₁ j₂ →
            (C_set τ₁' τ₂' j₁ j₂).Nontrivial →
            τ₁' = τ₁ ∧ τ₂' = τ₂ ∧ ((j₁, j₂) = p_a ∨ (j₁, j₂) = p_b)) :=
by
  classical
  intro d₀ D_til Θ planes_til cleanPieces deckPlanes richPlanes m ε_bic ρ_gp gv cv
    hClean hGP hCore hMesh Ψ ψ₀ S_sing C_set
  rcases hClean with ⟨_, _, hD_sub_cube, hMaps_Θ, hInvSep_Θ, _, _, hDeckInRich, _, hRichNz,
    hCleanPieces, hDisjCleanInt, hCoverClean, hSmoothGerm, hCreaseGerm, _⟩
  rcases hGP with ⟨_, _, _, _, hGP_tri, hGP_pair⟩
  rcases hCore with ⟨hSqTri, _, _, _, hMapsΨ, _, _, hSideΨ, _⟩
  rcases hMesh with ⟨_, hAllIdxMem, _, hTriProps, hInj_ψ₀, _, hDisjPair, _⟩

  have hTriSubSq : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
      triHull2D (crossDomTri2D m τ) ⊆ closedSquare2 1 := by
    intro τ p hp
    rw [hSqTri.2.2]
    exact ⟨crossDomTri2D m τ, (hTriProps τ).1, hp⟩

  have hmkCubeMem : ∀ p ∈ closedSquare2 1, mkCubePt p 0 ∈ closedCube3 1 := by
    intro p hp i
    fin_cases i
    · change |p.1| ≤ 1; exact hp.1
    · change |p.2| ≤ 1; exact hp.2
    · change |(0 : ℝ)| ≤ 1; norm_num

  have hIntOpenCube : ∀ (τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (p : ℝ × ℝ),
      p ∈ interior (triHull2D (crossDomTri2D m τ)) → ψ₀ p ∈ openCube3 1 := by
    intro τ p hp_int
    have hmax_lt : max (|p.1|) (|p.2|) < 1 := (hTriProps τ).2.2.1 p hp_int
    have hp_sq : p ∈ closedSquare2 1 := hTriSubSq τ (interior_subset hp_int)
    have hx_cube : mkCubePt p 0 ∈ closedCube3 1 := hmkCubeMem p hp_sq
    obtain ⟨hΨ_cube, hΨ_z⟩ := hMapsΨ hx_cube
    have hSide := (hSideΨ (mkCubePt p 0) hx_cube).2.2.2.2
    have hmax_Ψ_le : max (|ψ₀ p 0|) (|ψ₀ p 1|) ≤ 1 := max_le (hΨ_cube 0) (hΨ_cube 1)
    have hmax_Ψ_ne : max (|ψ₀ p 0|) (|ψ₀ p 1|) ≠ 1 := by
      intro heq
      have h1 : max (|(mkCubePt p 0) 0|) (|(mkCubePt p 0) 1|) = 1 := hSide.mp heq
      change max (|p.1|) (|p.2|) = 1 at h1
      linarith
    have hmax_Ψ_lt : max (|ψ₀ p 0|) (|ψ₀ p 1|) < 1 := lt_of_le_of_ne hmax_Ψ_le hmax_Ψ_ne
    obtain ⟨h0_lt, h1_lt⟩ := max_lt_iff.mp hmax_Ψ_lt
    intro i
    fin_cases i
    · exact h0_lt
    · exact h1_lt
    · change |ψ₀ p 2| < 1; linarith

  have hPartnerImp : ∀ {p q : ℝ × ℝ}, p ∈ closedSquare2 1 → q ∈ closedSquare2 1 →
      Θ (ψ₀ p) = ψ₀ q →
      ∀ (τ₁' τ₂' : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (j₁ j₂ : Fin cleanPieces.length),
        p ∈ C_set τ₁' τ₂' j₁ j₂ → q ∈ C_set τ₂' τ₁' j₂ j₁ := by
    intro p q _ hq_sq hΘ_eq τ₁' τ₂' j₁ j₂ ⟨hp_tri, hy_P1, hM1_P2, ⟨q', hq'_tri, hq'_eq⟩⟩
    have hPj₁ : cleanPieces[j₁] ∈ cleanPieces := by
      rw [Fin.getElem_fin]; exact List.getElem_mem j₁.isLt
    have hPj₂ : cleanPieces[j₂] ∈ cleanPieces := by
      rw [Fin.getElem_fin]; exact List.getElem_mem j₂.isLt
    have hp_D : ψ₀ p ∈ D_til := (hCleanPieces _ hPj₁).2.2.1 hy_P1
    have hM1_p : cleanPieces[j₁].2 (ψ₀ p) = ψ₀ q :=
      ((hCleanPieces _ hPj₁).2.2.2.2.1 hy_P1).symm.trans hΘ_eq
    have hq'_q : q' = q :=
      hInj_ψ₀ (hTriSubSq τ₂' hq'_tri) hq_sq (hq'_eq.trans hM1_p)
    have hq_tri : q ∈ triHull2D (crossDomTri2D m τ₂') := hq'_q ▸ hq'_tri
    have hy_q_P2 : ψ₀ q ∈ polyCellSet cleanPieces[j₂].1 := hM1_p ▸ hM1_P2
    have hM2_q : cleanPieces[j₂].2 (ψ₀ q) = ψ₀ p := by
      calc cleanPieces[j₂].2 (ψ₀ q) = Θ (ψ₀ q) := ((hCleanPieces _ hPj₂).2.2.2.2.1 hy_q_P2).symm
        _ = Θ (Θ (ψ₀ p)) := by rw [← hΘ_eq]
        _ = ψ₀ p := (hInvSep_Θ (ψ₀ p) hp_D).1
    exact ⟨hq_tri, hy_q_P2, ⟨hM2_q.symm ▸ hy_P1, ⟨p, hp_tri, hM2_q.symm⟩⟩⟩

  have hPartnerNtImp : ∀ (τ₁' τ₂' : (Fin (2 * m) × Fin (2 * m)) × Fin 4)
      (j₁ j₂ : Fin cleanPieces.length),
      (C_set τ₁' τ₂' j₁ j₂).Nontrivial → (C_set τ₂' τ₁' j₂ j₁).Nontrivial := by
    rintro τ₁' τ₂' j₁ j₂ ⟨p₁, hp₁, p₂, hp₂, hp_ne⟩
    have hPj₁ : cleanPieces[j₁] ∈ cleanPieces := by
      rw [Fin.getElem_fin]; exact List.getElem_mem j₁.isLt
    rcases hp₁.2.2.2 with ⟨q₁, hq₁_tri, hq₁_eq⟩
    rcases hp₂.2.2.2 with ⟨q₂, hq₂_tri, hq₂_eq⟩
    have hp₁_sq : p₁ ∈ closedSquare2 1 := hTriSubSq τ₁' hp₁.1
    have hp₂_sq : p₂ ∈ closedSquare2 1 := hTriSubSq τ₁' hp₂.1
    have hq₁_sq : q₁ ∈ closedSquare2 1 := hTriSubSq τ₂' hq₁_tri
    have hq₂_sq : q₂ ∈ closedSquare2 1 := hTriSubSq τ₂' hq₂_tri
    have hΘ₁ : Θ (ψ₀ p₁) = ψ₀ q₁ :=
      ((hCleanPieces _ hPj₁).2.2.2.2.1 hp₁.2.1).trans hq₁_eq.symm
    have hΘ₂ : Θ (ψ₀ p₂) = ψ₀ q₂ :=
      ((hCleanPieces _ hPj₁).2.2.2.2.1 hp₂.2.1).trans hq₂_eq.symm
    have hq₁_C : q₁ ∈ C_set τ₂' τ₁' j₂ j₁ := hPartnerImp hp₁_sq hq₁_sq hΘ₁ τ₁' τ₂' j₁ j₂ hp₁
    have hq₂_C : q₂ ∈ C_set τ₂' τ₁' j₂ j₁ := hPartnerImp hp₂_sq hq₂_sq hΘ₂ τ₁' τ₂' j₁ j₂ hp₂
    have hq_ne : q₁ ≠ q₂ := by
      intro hq_eq
      have hp₁_D : ψ₀ p₁ ∈ D_til := (hCleanPieces _ hPj₁).2.2.1 hp₁.2.1
      have hp₂_D : ψ₀ p₂ ∈ D_til := (hCleanPieces _ hPj₁).2.2.1 hp₂.2.1
      have hψ_eq : ψ₀ p₁ = ψ₀ p₂ := by
        calc ψ₀ p₁ = Θ (Θ (ψ₀ p₁)) := ((hInvSep_Θ _ hp₁_D).1).symm
          _ = Θ (ψ₀ q₁) := by rw [hΘ₁]
          _ = Θ (ψ₀ q₂) := by rw [hq_eq]
          _ = Θ (Θ (ψ₀ p₂)) := by rw [← hΘ₂]
          _ = ψ₀ p₂ := (hInvSep_Θ _ hp₂_D).1
      exact hp_ne (hInj_ψ₀ hp₁_sq hp₂_sq hψ_eq)
    exact ⟨q₁, hq₁_C, q₂, hq₂_C, hq_ne⟩

  have hDetCross : ∀ u v w : R3, det3Vec u v w = inner ℝ w (crossR3 u v) := by
    intro u v w
    simp [det3Vec, crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three]
    ring

  have hCrossOrth : ∀ u v : R3, inner ℝ u (crossR3 u v) = 0 ∧ inner ℝ v (crossR3 u v) = 0 := by
    intro u v
    refine ⟨?_, ?_⟩ <;> {
      simp [crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three]
      ring
    }

  have hTriUniq : ∀ (τ τ' : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (p : ℝ × ℝ),
      p ∈ interior (triHull2D (crossDomTri2D m τ)) →
      p ∈ triHull2D (crossDomTri2D m τ') →
      τ' = τ := by
    intro τ τ' p hp_int hp_mem'
    let T := crossDomTri2D m τ
    let T' := crossDomTri2D m τ'
    let c' : ℝ × ℝ := (1 / 3 : ℝ) • T'.1 + (1 / 3 : ℝ) • T'.2.1 + (1 / 3 : ℝ) • T'.2.2
    have hc'_int : c' ∈ interior (triHull2D T') := by
      rw [(hTriProps τ').2.2.2.1]
      exact ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
    have hdenom_pos : 0 < 2 * (‖c' - p‖ + 1) := by linarith [norm_nonneg (c' - p)]
    let t : ℝ := min (1 / 2) (ε / (2 * (‖c' - p‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hdenom_pos)
    have ht_le1 : t ≤ 1 / 2 := min_le_left _ _
    have ht_le2 : t ≤ ε / (2 * (‖c' - p‖ + 1)) := min_le_right _ _
    let p_t : ℝ × ℝ := p + t • (c' - p)
    have hpt_int : p_t ∈ interior (triHull2D T) := by
      apply hBall
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : p_t - p = t • (c' - p) := by dsimp [p_t]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      have hmul : t * (2 * (‖c' - p‖ + 1)) ≤ ε := (le_div_iff₀ hdenom_pos).mp ht_le2
      nlinarith [norm_nonneg (c' - p)]
    have hpt_int' : p_t ∈ interior (triHull2D T') :=
      (convex_convexHull ℝ _).add_smul_sub_mem_interior hp_mem' hc'_int ⟨ht_pos, by linarith⟩
    obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp (hAllIdxMem τ)
    obtain ⟨k', hk', hk'_eq⟩ := List.mem_iff_getElem.mp (hAllIdxMem τ')
    have hlen : (crossedGridTris m).length = (allCrossTriIndices m).length := by
      simp [crossedGridTris]
    let ik : Fin (crossedGridTris m).length := ⟨k, hlen.symm ▸ hk⟩
    let ik' : Fin (crossedGridTris m).length := ⟨k', hlen.symm ▸ hk'⟩
    have hTk : (crossedGridTris m)[ik] = T := by
      simp [ik, crossedGridTris, hk_eq, T]
    have hTk' : (crossedGridTris m)[ik'] = T' := by
      simp [ik', crossedGridTris, hk'_eq, T']
    have hik_eq : ik' = ik := by
      by_contra hne
      have hdisj := hSqTri.2.1 ik' ik hne
      rw [hTk', hTk] at hdisj
      exact Set.disjoint_left.mp hdisj hpt_int' hpt_int
    have hk_eq_k' : k' = k := Fin.mk.inj hik_eq
    subst hk_eq_k'
    exact hk'_eq.symm.trans hk_eq

  have hSmoothBall : ∀ (y₂ : R3), y₂ ∈ D_til ∩ openCube3 1 → |Θ y₂ 2| < 1 →
      (∀ h ∈ deckPlanes, inner ℝ h.1 y₂ ≠ h.2) →
      ∃ (i₂ : Fin cleanPieces.length) (r₂ : ℝ),
        0 < r₂ ∧
        Metric.ball y₂ r₂ ⊆ polyCellSet cleanPieces[i₂].1 ∧
        (∀ j : Fin cleanPieces.length, y₂ ∈ polyCellSet cleanPieces[j].1 → j = i₂) := by
    intro y₂ hy₂ hΘ2 hNoDeck
    obtain ⟨i₂, hi₂_mem, hi₂_uniq⟩ := hSmoothGerm y₂ hy₂ hΘ2 hNoDeck
    let H₂ := cleanPieces[i₂].1
    have hP₂_mem : cleanPieces[i₂] ∈ cleanPieces := by
      rw [Fin.getElem_fin]
      exact List.getElem_mem i₂.isLt
    have hStrict : ∀ g ∈ H₂, inner ℝ g.1 y₂ < g.2 := by
      intro g hg
      have hle : inner ℝ g.1 y₂ ≤ g.2 := hi₂_mem g hg
      have hne : inner ℝ g.1 y₂ ≠ g.2 := by
        rcases (hCleanPieces _ hP₂_mem).2.1 g hg with ⟨_, h_in | hneg_in⟩
        · exact hNoDeck g h_in
        · intro heq
          apply hNoDeck (-g.1, -g.2) hneg_in
          simp [inner_neg_left, heq]
      exact lt_of_le_of_ne hle hne
    let O₂ : Set R3 :=
      ⋂ g ∈ ({g : R3 × ℝ | g ∈ H₂} : Set (R3 × ℝ)), {x : R3 | inner ℝ g.1 x < g.2}
    have hOpen_O₂ : IsOpen O₂ := by
      refine (List.finite_toSet H₂).isOpen_biInter fun g _ => ?_
      exact isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hy₂_O₂ : y₂ ∈ O₂ := Set.mem_biInter fun g hg => hStrict g hg
    obtain ⟨r₂, hr₂, hBall⟩ := Metric.isOpen_iff.mp hOpen_O₂ y₂ hy₂_O₂
    refine ⟨i₂, r₂, hr₂, ?_, fun j hj => hi₂_uniq j hj⟩
    intro x hx g hg
    have hx_O₂ := hBall hx
    simp only [O₂, Set.mem_iInter, Set.mem_ofPred_eq] at hx_O₂
    exact le_of_lt (hx_O₂ g hg)

  have hPolyConv : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx z hz a b ha hb hab p hp
    have hx_le : inner ℝ p.1 x ≤ p.2 := hx p hp
    have hz_le : inner ℝ p.1 z ≤ p.2 := hz p hp
    calc inner ℝ p.1 (a • x + b • z)
        = a * inner ℝ p.1 x + b * inner ℝ p.1 z := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hz_le hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hGlobalHalf1 : ∀ (y : R3) (r : ℝ) (h : R3 × ℝ) (i_a i_b : Fin cleanPieces.length),
      0 < r → i_a ≠ i_b → inner ℝ h.1 y = h.2 →
      {x ∈ Metric.ball y r | inner ℝ h.1 x ≤ h.2} ⊆ polyCellSet cleanPieces[i_a].1 →
      {x ∈ Metric.ball y r | h.2 ≤ inner ℝ h.1 x} ⊆ polyCellSet cleanPieces[i_b].1 →
      ∀ x ∈ polyCellSet cleanPieces[i_a].1, inner ℝ h.1 x ≤ h.2 := by
    intro y r h i_a i_b hr hne hy_eq hSub_a hSub_b x hx
    by_contra hnot_le
    have hgt : h.2 < inner ℝ h.1 x := not_le.mp hnot_le
    have hy_a : y ∈ polyCellSet cleanPieces[i_a].1 :=
      hSub_a ⟨Metric.mem_ball_self hr, le_of_eq hy_eq⟩
    have hdenom : 0 < 2 * (‖x - y‖ + 1) := by linarith [norm_nonneg (x - y)]
    let lam : ℝ := min (1 / 2) (r / (2 * (‖x - y‖ + 1)))
    have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hr hdenom)
    have hlam_le1 : lam ≤ 1 / 2 := min_le_left _ _
    have hlam_le2 : lam ≤ r / (2 * (‖x - y‖ + 1)) := min_le_right _ _
    let x_lam : R3 := (1 - lam) • y + lam • x
    have hxlam_a : x_lam ∈ polyCellSet cleanPieces[i_a].1 :=
      hPolyConv _ hy_a hx (by linarith) (le_of_lt hlam_pos) (by ring)
    have hxlam_ball : x_lam ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : x_lam - y = lam • (x - y) := by
        dsimp [x_lam]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hlam_pos)]
      have hmul : lam * (2 * (‖x - y‖ + 1)) ≤ r := (le_div_iff₀ hdenom).mp hlam_le2
      nlinarith [norm_nonneg (x - y)]
    have hxlam_gt : h.2 < inner ℝ h.1 x_lam := by
      have hin : inner ℝ h.1 x_lam = (1 - lam) * h.2 + lam * inner ℝ h.1 x := by
        dsimp [x_lam]
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hy_eq]
      rw [hin]
      nlinarith
    let U_gt : Set R3 := Metric.ball y r ∩ {w : R3 | h.2 < inner ℝ h.1 w}
    have hOpen_Ugt : IsOpen U_gt :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id))
    have hSub_Ugt : U_gt ⊆ interior (polyCellSet cleanPieces[i_b].1) :=
      hOpen_Ugt.subset_interior_iff.mpr fun w hw => hSub_b ⟨hw.1, le_of_lt hw.2⟩
    have hxlam_int_b : x_lam ∈ interior (polyCellSet cleanPieces[i_b].1) :=
      hSub_Ugt ⟨hxlam_ball, hxlam_gt⟩
    have hPa_mem : cleanPieces[i_a] ∈ cleanPieces := by
      rw [Fin.getElem_fin]; exact List.getElem_mem i_a.isLt
    obtain ⟨z_a, hza_int⟩ := (hCleanPieces _ hPa_mem).1
    obtain ⟨ε_b, hε_b, hBall_b⟩ := Metric.isOpen_iff.mp isOpen_interior x_lam hxlam_int_b
    have hdenom2 : 0 < 2 * (‖z_a - x_lam‖ + 1) := by linarith [norm_nonneg (z_a - x_lam)]
    let t : ℝ := min (1 / 2) (ε_b / (2 * (‖z_a - x_lam‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε_b hdenom2)
    have ht_le1 : t ≤ 1 / 2 := min_le_left _ _
    have ht_le2 : t ≤ ε_b / (2 * (‖z_a - x_lam‖ + 1)) := min_le_right _ _
    let w_t : R3 := x_lam + t • (z_a - x_lam)
    have hwt_int_b : w_t ∈ interior (polyCellSet cleanPieces[i_b].1) := by
      apply hBall_b
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : w_t - x_lam = t • (z_a - x_lam) := by dsimp [w_t]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      have hmul : t * (2 * (‖z_a - x_lam‖ + 1)) ≤ ε_b := (le_div_iff₀ hdenom2).mp ht_le2
      nlinarith [norm_nonneg (z_a - x_lam)]
    have hwt_int_a : w_t ∈ interior (polyCellSet cleanPieces[i_a].1) :=
      (hPolyConv _).add_smul_sub_mem_interior hxlam_a hza_int ⟨ht_pos, by linarith⟩
    exact Set.disjoint_left.mp (hDisjCleanInt i_a i_b hne) hwt_int_a hwt_int_b

  have hCopScalar : ∀ (h₁ g : R3 × ℝ), h₁.1 ≠ 0 → g.1 ≠ 0 → IsCoplanarPlanePair h₁ g →
      ∃ κ : ℝ, κ ≠ 0 ∧ ∀ x : R3, inner ℝ g.1 x - g.2 = κ * (inner ℝ h₁.1 x - h₁.2) := by
    intro h₁ g hh₁ hg ⟨hcross, hconst⟩
    have hh₁_sq : inner ℝ h₁.1 h₁.1 ≠ 0 := inner_self_eq_zero.not.mpr hh₁
    let κ : ℝ := inner ℝ h₁.1 g.1 / inner ℝ h₁.1 h₁.1
    have hbac : (inner ℝ h₁.1 h₁.1) • g.1 - (inner ℝ h₁.1 g.1) • h₁.1 =
        -(crossR3 h₁.1 (crossR3 h₁.1 g.1)) := by
      ext i
      fin_cases i <;> {
        simp only [crossR3, BraidClosure.mkR3, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
        dsimp
        ring
      }
    have hcross_zero : crossR3 h₁.1 (0 : R3) = 0 := by
      ext i
      fin_cases i <;> simp [crossR3, BraidClosure.mkR3]
    have hvec_eq : (inner ℝ h₁.1 h₁.1) • g.1 = (inner ℝ h₁.1 g.1) • h₁.1 := by
      rw [hcross, hcross_zero, neg_zero] at hbac
      exact sub_eq_zero.mp hbac
    have hg1_eq : g.1 = κ • h₁.1 := by
      calc g.1 = (inner ℝ h₁.1 h₁.1)⁻¹ • ((inner ℝ h₁.1 h₁.1) • g.1) := by
            rw [inv_smul_smul₀ hh₁_sq]
        _ = (inner ℝ h₁.1 h₁.1)⁻¹ • ((inner ℝ h₁.1 g.1) • h₁.1) := by rw [hvec_eq]
        _ = κ • h₁.1 := by rw [smul_smul, ← div_eq_inv_mul]
    have hκ_ne : κ ≠ 0 := by
      intro hκ0
      rw [hκ0, zero_smul] at hg1_eq
      exact hg hg1_eq
    have hg2_eq : g.2 = κ * h₁.2 := by
      have hsmul : (g.2 - κ * h₁.2) • h₁.1 = 0 := by
        rw [sub_smul, mul_comm κ h₁.2, ← smul_smul, ← hg1_eq, hconst, sub_self]
      rcases smul_eq_zero.mp hsmul with hsub | hh₁_z
      · linarith
      · exact absurd hh₁_z hh₁
    refine ⟨κ, hκ_ne, fun x => ?_⟩
    rw [hg1_eq, hg2_eq, real_inner_smul_left]
    ring

  have hPullEval : ∀ (M : R3 →ᵃ[ℝ] R3) (h : R3 × ℝ) (x : R3),
      inner ℝ (pullbackPlane3 M h).1 x - (pullbackPlane3 M h).2 = inner ℝ h.1 (M x) - h.2 := by
    intro M h x
    change inner ℝ (LinearMap.adjoint M.linear h.1) x - (h.2 - inner ℝ h.1 (M 0)) =
      inner ℝ h.1 (M x) - h.2
    rw [LinearMap.adjoint_inner_left]
    have hlin : M.linear x = M x - M 0 := by
      simpa only [vsub_eq_sub, sub_zero] using AffineMap.linear_apply_vsub M x 0
    rw [hlin, inner_sub_right]
    ring

  have hCofactor : ∀ (M M_inv : R3 →ᵃ[ℝ] R3),
      (∀ x : R3, M_inv (M x) = x) →
      (∀ y : R3, M (M_inv y) = y) →
      ∃ c_det : ℝ, c_det ≠ 0 ∧
        ∀ A B C y : R3,
          inner ℝ (crossR3 (M B - M A) (M C - M A)) (y - M A) =
            c_det * inner ℝ (crossR3 (B - A) (C - A)) (M_inv y - A) := by
    intro M M_inv _ hRight
    let L := M.linear
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    have hv_decomp : ∀ v : R3, v = v 0 • e₀ + v 1 • e₁ + v 2 • e₂ := by
      intro v; ext i; fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
    have hL_decomp : ∀ v : R3, L v = v 0 • L e₀ + v 1 • L e₁ + v 2 • L e₂ := by
      intro v
      conv_lhs => rw [hv_decomp v]
      rw [map_add, map_add, map_smul, map_smul, map_smul]
    let c_det : ℝ := det3Vec (L e₀) (L e₁) (L e₂)
    have hdet_mul : ∀ u v w : R3, det3Vec (L u) (L v) (L w) = c_det * det3Vec u v w := by
      intro u v w
      rw [hL_decomp u, hL_decomp v, hL_decomp w]
      dsimp [c_det, det3Vec]
      ring
    have hL_surj : ∀ w : R3, L (M_inv (w + M 0)) = w := by
      intro w
      have hlin : L (M_inv (w + M 0)) = M (M_inv (w + M 0)) - M 0 := by
        simpa only [vsub_eq_sub, sub_zero] using AffineMap.linear_apply_vsub M (M_inv (w + M 0)) 0
      rw [hlin, hRight, add_sub_cancel_right]
    have hc_ne : c_det ≠ 0 := by
      intro hc0
      have h1 := hdet_mul (M_inv (e₀ + M 0)) (M_inv (e₁ + M 0)) (M_inv (e₂ + M 0))
      rw [hL_surj, hL_surj, hL_surj, hc0, zero_mul] at h1
      have he123 : det3Vec e₀ e₁ e₂ = 1 := by simp [det3Vec, e₀, e₁, e₂, BraidClosure.mkR3]
      linarith
    have hInDet : ∀ u v w : R3, inner ℝ (crossR3 u v) w = det3Vec u v w := by
      intro u v w
      simp [det3Vec, crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three]
      ring
    refine ⟨c_det, hc_ne, fun A B C y => ?_⟩
    have hBA : M B - M A = L (B - A) := by
      simpa only [vsub_eq_sub] using (AffineMap.linear_apply_vsub M B A).symm
    have hCA : M C - M A = L (C - A) := by
      simpa only [vsub_eq_sub] using (AffineMap.linear_apply_vsub M C A).symm
    have hyA : y - M A = L (M_inv y - A) := by
      have h := (AffineMap.linear_apply_vsub M (M_inv y) A).symm
      simpa only [vsub_eq_sub, hRight y] using h
    rw [hBA, hCA, hyA, hInDet, hInDet, hdet_mul]

  have hRichCop : ∀ (τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4),
      DisjointCrossTri m τ₁ τ₂ →
      ∀ P ∈ cleanPieces,
      ∀ p₀ ∈ triHull2D (crossDomTri2D m τ₁),
      ∀ q₀ ∈ triHull2D (crossDomTri2D m τ₂),
      P.2 (ψ₀ q₀) = ψ₀ p₀ →
      ∀ g₁ ∈ richPlanes, ∀ g₂ ∈ richPlanes,
      inner ℝ g₁.1 (ψ₀ p₀) = g₁.2 →
      inner ℝ g₂.1 (ψ₀ p₀) = g₂.2 →
      IsCoplanarPlanePair g₁ g₂ := by
    intro τ₁ τ₂ hDisj P hP p₀ hp₀_tri q₀ hq₀_tri hM_qp g₁ hg₁ g₂ hg₂ hy₁_g₁ hy₁_g₂
    let M := P.2
    have hBij_M : Function.Bijective M := (hCleanPieces P hP).2.2.2.1
    let e_M := AffineEquiv.ofBijective hBij_M
    let M_inv : R3 →ᵃ[ℝ] R3 := e_M.symm.toAffineMap
    have hLeft_M : ∀ x : R3, M_inv (M x) = x := e_M.symm_apply_apply
    have hRight_M : ∀ y : R3, M (M_inv y) = y := e_M.apply_symm_apply
    obtain ⟨c_det, _, hCof1⟩ := hCofactor M M_inv hLeft_M hRight_M
    obtain ⟨L₁, _, _, hEqL₁, _, _, _, hRangeL₁⟩ := (hTriProps τ₁).2.2.2.2 (hGP_tri τ₁).1
    obtain ⟨L₂, _, _, hEqL₂, _, _, _, hRangeL₂⟩ := (hTriProps τ₂).2.2.2.2 (hGP_tri τ₂).1
    let Δ₁ := crossLiftTri3D m gv cv τ₁
    let Δ₂ := crossLiftTri3D m gv cv τ₂
    have hy₁_aff₁ : inner ℝ (crossR3 (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1)) (ψ₀ p₀ - Δ₁.1) = 0 := by
      have hmem : ψ₀ p₀ ∈ Set.range L₁ := ⟨p₀, (hEqL₁ hp₀_tri).symm⟩
      rwa [hRangeL₁] at hmem
    have hy₂_aff₂ : inner ℝ (crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1)) (ψ₀ q₀ - Δ₂.1) = 0 := by
      have hmem : ψ₀ q₀ ∈ Set.range L₂ := ⟨q₀, (hEqL₂ hq₀_tri).symm⟩
      rwa [hRangeL₂] at hmem
    have hy₁_aff₂' :
        inner ℝ (crossR3 (M Δ₂.2.1 - M Δ₂.1) (M Δ₂.2.2 - M Δ₂.1)) (ψ₀ p₀ - M Δ₂.1) = 0 := by
      rw [hCof1 Δ₂.1 Δ₂.2.1 Δ₂.2.2 (ψ₀ p₀), ← hM_qp, hLeft_M (ψ₀ q₀), hy₂_aff₂, mul_zero]
    rcases hGP_pair τ₁ τ₂ hDisj P hP with ⟨_, _, _, _, _, _, _, _, _, hNoTwoRich, _⟩
    by_contra hNotCop
    exact hNoTwoRich g₁ hg₁ g₂ hg₂ hNotCop (ψ₀ p₀) ⟨hy₁_aff₁, hy₁_aff₂'⟩ ⟨hy₁_g₁, hy₁_g₂⟩

  have hAvoidCrease : ∀ (τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4),
      DisjointCrossTri m τ₁ τ₂ →
      ∀ P ∈ cleanPieces,
      ∀ p₀ ∈ triHull2D (crossDomTri2D m τ₁),
      ∀ p ∈ triHull2D (crossDomTri2D m τ₁),
      ∀ q₀ ∈ triHull2D (crossDomTri2D m τ₂),
      p ≠ p₀ →
      P.2 (ψ₀ p₀) = ψ₀ q₀ →
      P.2 (ψ₀ p) ∈ ψ₀ '' triHull2D (crossDomTri2D m τ₂) →
      ∀ h₁ ∈ deckPlanes, inner ℝ h₁.1 (ψ₀ p₀) = h₁.2 →
      inner ℝ h₁.1 (ψ₀ p) ≠ h₁.2 := by
    intro τ₁ τ₂ hDisj P hP p₀ hp₀_tri p hp_tri q₀ hq₀_tri hp_ne hM_p₀ hM_p h₁ hh₁ hy₁_h₁ heq_p
    have hDisj21 : DisjointCrossTri m τ₂ τ₁ := ⟨hDisj.1.symm, hDisj.2.symm⟩
    let M := P.2
    have hBij_M : Function.Bijective M := (hCleanPieces P hP).2.2.2.1
    let e_M := AffineEquiv.ofBijective hBij_M
    let M_inv : R3 →ᵃ[ℝ] R3 := e_M.symm.toAffineMap
    have hLeft_M : ∀ x : R3, M_inv (M x) = x := e_M.symm_apply_apply
    have hRight_M : ∀ y : R3, M (M_inv y) = y := e_M.apply_symm_apply
    obtain ⟨c_det, _, hCof1⟩ := hCofactor M M_inv hLeft_M hRight_M
    obtain ⟨L₁, π₁, hπL₁, hEqL₁, _, _, _, hRangeL₁⟩ := (hTriProps τ₁).2.2.2.2 (hGP_tri τ₁).1
    obtain ⟨L₂, _, _, hEqL₂, _, _, _, hRangeL₂⟩ := (hTriProps τ₂).2.2.2.2 (hGP_tri τ₂).1
    let Δ₁ := crossLiftTri3D m gv cv τ₁
    let Δ₂ := crossLiftTri3D m gv cv τ₂
    let n₁ := crossR3 (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1)
    let n₂ := crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1)
    let n₁' := crossR3 (M Δ₁.2.1 - M Δ₁.1) (M Δ₁.2.2 - M Δ₁.1)
    rcases hGP_pair τ₂ τ₁ hDisj21 P hP with ⟨hd_ne, _, _, _, _, _, _, _, _, _, hDetRich_ne⟩
    let d := crossR3 n₂ n₁'
    let z₀ := M (ψ₀ p₀)
    let z := M (ψ₀ p)
    let w := z - z₀
    have hy_ne : ψ₀ p ≠ ψ₀ p₀ := by
      intro hy_eq
      have hLp : ψ₀ p = L₁ p := hEqL₁ hp_tri
      have hLp₀ : ψ₀ p₀ = L₁ p₀ := hEqL₁ hp₀_tri
      rw [hLp, hLp₀] at hy_eq
      have hp_eq : p = p₀ := by rw [← hπL₁ p, hy_eq, hπL₁ p₀]
      exact hp_ne hp_eq
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr fun hz_eq => hy_ne (hBij_M.1 hz_eq)
    have hw_n₂ : inner ℝ n₂ w = 0 := by
      have hz₀_aff₂ : inner ℝ n₂ (z₀ - Δ₂.1) = 0 := by
        have hmem : ψ₀ q₀ ∈ Set.range L₂ := ⟨q₀, (hEqL₂ hq₀_tri).symm⟩
        rw [hRangeL₂] at hmem
        rwa [show z₀ = ψ₀ q₀ from hM_p₀]
      have hz_aff₂ : inner ℝ n₂ (z - Δ₂.1) = 0 := by
        rcases hM_p with ⟨q, hq_tri, hq_eq⟩
        have hmem : z ∈ Set.range L₂ := ⟨q, (hEqL₂ hq_tri).symm.trans hq_eq⟩
        rwa [hRangeL₂] at hmem
      have hdiff : w = (z - Δ₂.1) - (z₀ - Δ₂.1) := by dsimp [w]; abel
      rw [hdiff, inner_sub_right, hz_aff₂, hz₀_aff₂, sub_self]
    have hw_n₁' : inner ℝ n₁' w = 0 := by
      have hz₀_aff₁' : inner ℝ n₁' (z₀ - M Δ₁.1) = 0 := by
        have hmem : ψ₀ p₀ ∈ Set.range L₁ := ⟨p₀, (hEqL₁ hp₀_tri).symm⟩
        rw [hRangeL₁] at hmem
        dsimp [n₁', z₀]
        rw [hCof1 Δ₁.1 Δ₁.2.1 Δ₁.2.2 (M (ψ₀ p₀)), hLeft_M (ψ₀ p₀)]
        change c_det * inner ℝ n₁ (ψ₀ p₀ - Δ₁.1) = 0
        rw [hmem, mul_zero]
      have hz_aff₁' : inner ℝ n₁' (z - M Δ₁.1) = 0 := by
        have hmem : ψ₀ p ∈ Set.range L₁ := ⟨p, (hEqL₁ hp_tri).symm⟩
        rw [hRangeL₁] at hmem
        dsimp [n₁', z]
        rw [hCof1 Δ₁.1 Δ₁.2.1 Δ₁.2.2 (M (ψ₀ p)), hLeft_M (ψ₀ p)]
        change c_det * inner ℝ n₁ (ψ₀ p - Δ₁.1) = 0
        rw [hmem, mul_zero]
      have hdiff : w = (z - M Δ₁.1) - (z₀ - M Δ₁.1) := by dsimp [w]; abel
      rw [hdiff, inner_sub_right, hz_aff₁', hz₀_aff₁', sub_self]
    have hwd : crossR3 w d = (inner ℝ n₁' w) • n₂ - (inner ℝ n₂ w) • n₁' := by
      ext i
      fin_cases i <;> {
        simp only [d, crossR3, BraidClosure.mkR3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
        dsimp
        ring
      }
    rw [hw_n₁', hw_n₂, zero_smul, zero_smul, sub_self] at hwd
    have hbac_d : (inner ℝ d d) • w - (inner ℝ d w) • d = crossR3 d (crossR3 w d) := by
      ext i
      fin_cases i <;> {
        simp only [crossR3, BraidClosure.mkR3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
        dsimp
        ring
      }
    have hd0 : crossR3 d (0 : R3) = 0 := by
      ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]
    rw [hwd, hd0] at hbac_d
    have hw_col : (inner ℝ d d) • w = (inner ℝ d w) • d := sub_eq_zero.mp hbac_d
    have hdd_ne : inner ℝ d d ≠ 0 := inner_self_eq_zero.not.mpr hd_ne
    have hdw_ne : inner ℝ d w ≠ 0 := by
      intro hzero
      rw [hzero, zero_smul] at hw_col
      rcases smul_eq_zero.mp hw_col with hdd0 | hw0
      · exact hdd_ne hdd0
      · exact hw_ne hw0
    obtain ⟨_, h_push, hh_push_mem, hh_push_iff⟩ := (hCleanPieces P hP).2.2.2.2.2.1 h₁ hh₁
    have hz_push : inner ℝ h_push.1 z = h_push.2 :=
      (hh_push_iff z).mpr ⟨ψ₀ p, rfl, heq_p⟩
    have hz₀_push : inner ℝ h_push.1 z₀ = h_push.2 :=
      (hh_push_iff z₀).mpr ⟨ψ₀ p₀, rfl, hy₁_h₁⟩
    have hin_w : inner ℝ h_push.1 w = 0 := by
      dsimp [w]
      rw [inner_sub_right, hz_push, hz₀_push, sub_self]
    have hin_col := congrArg (inner ℝ h_push.1) hw_col
    rw [real_inner_smul_right, real_inner_smul_right, hin_w, mul_zero] at hin_col
    have hd_orth : inner ℝ h_push.1 d = 0 :=
      (mul_eq_zero.mp hin_col.symm).resolve_left hdw_ne
    exact hDetRich_ne h_push hh_push_mem ((hDetCross n₂ n₁' h_push.1).trans hd_orth)

  have hRayPerturb : ∀ (τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4),
      DisjointCrossTri m τ₁ τ₂ →
      ∀ P ∈ cleanPieces,
      ∀ p₀ ∈ interior (triHull2D (crossDomTri2D m τ₁)),
      ∀ q₀ ∈ interior (triHull2D (crossDomTri2D m τ₂)),
      P.2 (ψ₀ p₀) = ψ₀ q₀ →
      ∀ h₁ ∈ deckPlanes, inner ℝ h₁.1 (ψ₀ p₀) = h₁.2 →
      ∀ r₀ : ℝ, 0 < r₀ →
      (∃ p_lt : ℝ × ℝ, p_lt ≠ p₀ ∧
        p_lt ∈ triHull2D (crossDomTri2D m τ₁) ∧
        ψ₀ p_lt ∈ Metric.ball (ψ₀ p₀) r₀ ∧
        P.2 (ψ₀ p_lt) ∈ Metric.ball (ψ₀ q₀) r₀ ∩ ψ₀ '' triHull2D (crossDomTri2D m τ₂) ∧
        inner ℝ h₁.1 (ψ₀ p_lt) < h₁.2) ∧
      (∃ p_gt : ℝ × ℝ, p_gt ≠ p₀ ∧
        p_gt ∈ triHull2D (crossDomTri2D m τ₁) ∧
        ψ₀ p_gt ∈ Metric.ball (ψ₀ p₀) r₀ ∧
        P.2 (ψ₀ p_gt) ∈ Metric.ball (ψ₀ q₀) r₀ ∩ ψ₀ '' triHull2D (crossDomTri2D m τ₂) ∧
        h₁.2 < inner ℝ h₁.1 (ψ₀ p_gt)) := by
    intro τ₁ τ₂ hDisj P hP p₀ hp₀_int q₀ hq₀_int hM_p₀ h₁ hh₁ hy₁_h₁ r₀ hr₀
    have hp₀_tri : p₀ ∈ triHull2D (crossDomTri2D m τ₁) := interior_subset hp₀_int
    have hq₀_tri : q₀ ∈ triHull2D (crossDomTri2D m τ₂) := interior_subset hq₀_int
    have hDisj21 : DisjointCrossTri m τ₂ τ₁ := ⟨hDisj.1.symm, hDisj.2.symm⟩
    let M := P.2
    have hBij_M : Function.Bijective M := (hCleanPieces P hP).2.2.2.1
    let e_M := AffineEquiv.ofBijective hBij_M
    let M_inv : R3 →ᵃ[ℝ] R3 := e_M.symm.toAffineMap
    have hLeft_M : ∀ x : R3, M_inv (M x) = x := e_M.symm_apply_apply
    have hRight_M : ∀ y : R3, M (M_inv y) = y := e_M.apply_symm_apply
    obtain ⟨c_det, hc_det_ne, hCof1⟩ := hCofactor M M_inv hLeft_M hRight_M
    obtain ⟨L₁, π₁, hπL₁, hEqL₁, _, _, _, hRangeL₁⟩ := (hTriProps τ₁).2.2.2.2 (hGP_tri τ₁).1
    obtain ⟨L₂, π₂, hπL₂, hEqL₂, _, _, _, hRangeL₂⟩ := (hTriProps τ₂).2.2.2.2 (hGP_tri τ₂).1
    let Δ₁ := crossLiftTri3D m gv cv τ₁
    let Δ₂ := crossLiftTri3D m gv cv τ₂
    let n₁ := crossR3 (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1)
    let n₂ := crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1)
    let n₁' := crossR3 (M Δ₁.2.1 - M Δ₁.1) (M Δ₁.2.2 - M Δ₁.1)
    rcases hGP_pair τ₂ τ₁ hDisj21 P hP with ⟨hd_ne, _, _, _, _, _, _, _, _, _, _⟩
    let d := crossR3 n₂ n₁'
    let y₁ := ψ₀ p₀
    let y₂ := ψ₀ q₀
    let z_ray : ℝ → R3 := fun s => y₂ + s • d
    let y_ray : ℝ → R3 := fun s => M_inv (z_ray s)
    let p_ray : ℝ → ℝ × ℝ := fun s => π₁ (y_ray s)
    let q_ray : ℝ → ℝ × ℝ := fun s => π₂ (z_ray s)
    have hz0 : z_ray 0 = y₂ := by dsimp [z_ray]; rw [zero_smul, add_zero]
    have hy0 : y_ray 0 = y₁ := by
      dsimp [y_ray, y₁, y₂]
      rw [hz0]
      change M_inv (ψ₀ q₀) = ψ₀ p₀
      rw [← hM_p₀, hLeft_M]
    have hp0 : p_ray 0 = p₀ := by
      have hLp₀ : ψ₀ p₀ = L₁ p₀ := hEqL₁ hp₀_tri
      dsimp [p_ray, y₁]
      rw [hy0]
      change π₁ (ψ₀ p₀) = p₀
      rw [hLp₀, hπL₁]
    have hq0 : q_ray 0 = q₀ := by
      have hLq₀ : ψ₀ q₀ = L₂ q₀ := hEqL₂ hq₀_tri
      dsimp [q_ray, y₂]
      rw [hz0]
      change π₂ (ψ₀ q₀) = q₀
      rw [hLq₀, hπL₂]
    have hy₂_aff₂ : inner ℝ n₂ (y₂ - Δ₂.1) = 0 := by
      have hmem : y₂ ∈ Set.range L₂ := ⟨q₀, (hEqL₂ hq₀_tri).symm⟩
      rwa [hRangeL₂] at hmem
    have hy₁_aff₁ : inner ℝ n₁ (y₁ - Δ₁.1) = 0 := by
      have hmem : y₁ ∈ Set.range L₁ := ⟨p₀, (hEqL₁ hp₀_tri).symm⟩
      rwa [hRangeL₁] at hmem
    have hy₂_aff₁' : inner ℝ n₁' (y₂ - M Δ₁.1) = 0 := by
      dsimp [n₁', y₂]
      rw [← hM_p₀, hCof1 Δ₁.1 Δ₁.2.1 Δ₁.2.2 (M y₁), hLeft_M y₁]
      change c_det * inner ℝ n₁ (y₁ - Δ₁.1) = 0
      rw [hy₁_aff₁, mul_zero]
    obtain ⟨hd_orth₂, hd_orth₁'⟩ := hCrossOrth n₂ n₁'
    have hL₂_qray : ∀ s : ℝ, L₂ (q_ray s) = z_ray s := by
      intro s
      have hmem : z_ray s ∈ Set.range L₂ := by
        rw [hRangeL₂]
        change inner ℝ n₂ ((y₂ + s • d) - Δ₂.1) = 0
        rw [show (y₂ + s • d) - Δ₂.1 = (y₂ - Δ₂.1) + s • d by abel,
          inner_add_right, real_inner_smul_right, hy₂_aff₂, hd_orth₂]
        ring
      rcases hmem with ⟨q', hq'⟩
      dsimp [q_ray]
      rw [← hq', hπL₂]
    have hL₁_pray : ∀ s : ℝ, L₁ (p_ray s) = y_ray s := by
      intro s
      have hmem : y_ray s ∈ Set.range L₁ := by
        rw [hRangeL₁]
        have hz_aff₁' : inner ℝ n₁' (z_ray s - M Δ₁.1) = 0 := by
          change inner ℝ n₁' ((y₂ + s • d) - M Δ₁.1) = 0
          rw [show (y₂ + s • d) - M Δ₁.1 = (y₂ - M Δ₁.1) + s • d by abel,
            inner_add_right, real_inner_smul_right, hy₂_aff₁', hd_orth₁']
          ring
        dsimp [n₁'] at hz_aff₁'
        rw [hCof1 Δ₁.1 Δ₁.2.1 Δ₁.2.2 (z_ray s)] at hz_aff₁'
        exact (mul_eq_zero.mp hz_aff₁').resolve_left hc_det_ne
      rcases hmem with ⟨p', hp'⟩
      dsimp [p_ray]
      rw [← hp', hπL₁]
    have hz_cont : Continuous z_ray :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hy_cont : Continuous y_ray := M_inv.continuous_of_finiteDimensional.comp hz_cont
    have hp_cont : Continuous p_ray := π₁.continuous_of_finiteDimensional.comp hy_cont
    have hq_cont : Continuous q_ray := π₂.continuous_of_finiteDimensional.comp hz_cont
    let U_s : Set ℝ :=
      (p_ray ⁻¹' interior (triHull2D (crossDomTri2D m τ₁))) ∩
      (q_ray ⁻¹' interior (triHull2D (crossDomTri2D m τ₂))) ∩
      (y_ray ⁻¹' Metric.ball y₁ r₀) ∩
      (z_ray ⁻¹' Metric.ball y₂ r₀)
    have hOpen_Us : IsOpen U_s :=
      (((isOpen_interior.preimage hp_cont).inter (isOpen_interior.preimage hq_cont)).inter
        (Metric.isOpen_ball.preimage hy_cont)).inter (Metric.isOpen_ball.preimage hz_cont)
    have h0_Us : (0 : ℝ) ∈ U_s :=
      ⟨⟨⟨by simp [hp0, hp₀_int], by simp [hq0, hq₀_int]⟩,
        by simp [hy0, hr₀]⟩, by simp [hz0, hr₀]⟩
    obtain ⟨δ, hδ_pos, hBall_δ⟩ := Metric.isOpen_iff.mp hOpen_Us 0 h0_Us
    let c_slope : ℝ := inner ℝ h₁.1 (M_inv.linear d)
    have hRaySpec : ∀ s : ℝ, s ≠ 0 → |s| < δ →
        p_ray s ≠ p₀ ∧
        p_ray s ∈ triHull2D (crossDomTri2D m τ₁) ∧
        ψ₀ (p_ray s) ∈ Metric.ball y₁ r₀ ∧
        M (ψ₀ (p_ray s)) ∈ Metric.ball y₂ r₀ ∩ ψ₀ '' triHull2D (crossDomTri2D m τ₂) ∧
        inner ℝ h₁.1 (ψ₀ (p_ray s)) - h₁.2 = s * c_slope := by
      intro s hs_ne hs_lt
      have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
        rwa [Metric.mem_ball, Real.dist_eq, sub_zero]
      rcases hBall_δ hs_ball with ⟨⟨⟨hp_s_int, hq_s_int⟩, hy_s_ball⟩, hz_s_ball⟩
      have hp_s_tri : p_ray s ∈ triHull2D (crossDomTri2D m τ₁) := interior_subset hp_s_int
      have hq_s_tri : q_ray s ∈ triHull2D (crossDomTri2D m τ₂) := interior_subset hq_s_int
      have hψ_p : ψ₀ (p_ray s) = y_ray s := (hEqL₁ hp_s_tri).trans (hL₁_pray s)
      have hψ_q : ψ₀ (q_ray s) = z_ray s := (hEqL₂ hq_s_tri).trans (hL₂_qray s)
      have hM_ps : M (ψ₀ (p_ray s)) = z_ray s := by rw [hψ_p]; exact hRight_M (z_ray s)
      have hp_s_ne : p_ray s ≠ p₀ := by
        intro hp_eq
        have hy_eq : y_ray s = y₁ := by rw [← hψ_p, hp_eq]
        have hz_eq : z_ray s = y₂ := by
          calc z_ray s = M (y_ray s) := (hRight_M (z_ray s)).symm
            _ = M y₁ := by rw [hy_eq]
            _ = y₂ := hM_p₀
        have hsd : s • d = 0 := by
          have hsub : z_ray s - y₂ = 0 := sub_eq_zero.mpr hz_eq
          simpa [z_ray] using hsub
        rcases smul_eq_zero.mp hsd with rfl | hd_z
        · exact hs_ne rfl
        · exact hd_ne hd_z
      have hval : inner ℝ h₁.1 (ψ₀ (p_ray s)) - h₁.2 = s * c_slope := by
        rw [hψ_p, ← hy₁_h₁, ← inner_sub_right]
        have hdiff_y : y_ray s - y₁ = s • M_inv.linear d := by
          have hv := (AffineMap.linear_apply_vsub M_inv (z_ray s) y₂).symm
          have hv' : M_inv (z_ray s) - M_inv y₂ = M_inv.linear (z_ray s - y₂) := by
            simpa only [vsub_eq_sub] using hv
          have hy₁_inv : M_inv y₂ = y₁ := by dsimp [y₂]; rw [← hM_p₀, hLeft_M]
          rw [← hy₁_inv]
          dsimp [y_ray]
          rw [hv', show z_ray s - y₂ = s • d by dsimp [z_ray]; abel, LinearMap.map_smul]
        rw [hdiff_y, real_inner_smul_right]
      exact ⟨hp_s_ne, hp_s_tri, hψ_p.symm ▸ hy_s_ball,
        ⟨hM_ps.symm ▸ hz_s_ball, ⟨q_ray s, hq_s_tri, hψ_q.trans hM_ps.symm⟩⟩, hval⟩
    let s₀ : ℝ := δ / 2
    have hs₀_pos : 0 < s₀ := by dsimp [s₀]; linarith
    have hs₀_ne : s₀ ≠ 0 := ne_of_gt hs₀_pos
    have hns₀_ne : -s₀ ≠ 0 := neg_ne_zero.mpr hs₀_ne
    have hs₀_abs : |s₀| < δ := by rw [abs_of_pos hs₀_pos]; dsimp [s₀]; linarith
    have hns₀_abs : |-s₀| < δ := by rw [abs_neg]; exact hs₀_abs
    have hSpec_pos := hRaySpec s₀ hs₀_ne hs₀_abs
    have hSpec_neg := hRaySpec (-s₀) hns₀_ne hns₀_abs
    have hne_h₁ : inner ℝ h₁.1 (ψ₀ (p_ray s₀)) ≠ h₁.2 :=
      hAvoidCrease τ₁ τ₂ hDisj P hP p₀ hp₀_tri (p_ray s₀) hSpec_pos.2.1 q₀ hq₀_tri
        hSpec_pos.1 hM_p₀ hSpec_pos.2.2.2.1.2 h₁ hh₁ hy₁_h₁
    have hc_slope_ne : c_slope ≠ 0 := by
      intro hzero
      apply hne_h₁
      linarith [hSpec_pos.2.2.2.2, show s₀ * c_slope = 0 by rw [hzero, mul_zero]]
    rcases lt_or_gt_of_ne hc_slope_ne with hc_neg | hc_pos
    · refine ⟨⟨p_ray s₀, hSpec_pos.1, hSpec_pos.2.1, hSpec_pos.2.2.1, hSpec_pos.2.2.2.1, ?_⟩,
        ⟨p_ray (-s₀), hSpec_neg.1, hSpec_neg.2.1, hSpec_neg.2.2.1, hSpec_neg.2.2.2.1, ?_⟩⟩
      · nlinarith [hSpec_pos.2.2.2.2]
      · nlinarith [hSpec_neg.2.2.2.2]
    · refine ⟨⟨p_ray (-s₀), hSpec_neg.1, hSpec_neg.2.1, hSpec_neg.2.2.1, hSpec_neg.2.2.2.1, ?_⟩,
        ⟨p_ray s₀, hSpec_pos.1, hSpec_pos.2.1, hSpec_pos.2.2.1, hSpec_pos.2.2.2.1, ?_⟩⟩
      · nlinarith [hSpec_neg.2.2.2.2]
      · nlinarith [hSpec_pos.2.2.2.2]

  have hPrimary : ∀ (p₀ q₀ : ℝ × ℝ) (τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4),
      p₀ ∈ S_sing →
      q₀ ∈ closedSquare2 1 →
      Θ (ψ₀ p₀) = ψ₀ q₀ →
      p₀ ∈ interior (triHull2D (crossDomTri2D m τ₁)) →
      q₀ ∈ interior (triHull2D (crossDomTri2D m τ₂)) →
      (∃ h ∈ deckPlanes, inner ℝ h.1 (ψ₀ p₀) = h.2) →
      ∃ (p_a p_b : Fin cleanPieces.length × Fin cleanPieces.length),
        p_a ≠ p_b ∧
        p₀ ∈ C_set τ₁ τ₂ p_a.1 p_a.2 ∧
        p₀ ∈ C_set τ₁ τ₂ p_b.1 p_b.2 ∧
        (C_set τ₁ τ₂ p_a.1 p_a.2).Nontrivial ∧
        (C_set τ₁ τ₂ p_b.1 p_b.2).Nontrivial ∧
        (∀ (τ₁' τ₂' : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (j₁ j₂ : Fin cleanPieces.length),
          p₀ ∈ C_set τ₁' τ₂' j₁ j₂ →
          (C_set τ₁' τ₂' j₁ j₂).Nontrivial →
          τ₁' = τ₁ ∧ τ₂' = τ₂ ∧ ((j₁, j₂) = p_a ∨ (j₁, j₂) = p_b)) := by
    intro p₀ q₀ τ₁ τ₂ hp₀ hq₀_sq hΘ_pq hp₀_int1 hq₀_int2 ⟨h₁, hh₁, hy₁_h₁⟩
    let y₁ := ψ₀ p₀
    let y₂ := ψ₀ q₀
    have hp₀_tri1 : p₀ ∈ triHull2D (crossDomTri2D m τ₁) := interior_subset hp₀_int1
    have hq₀_tri2 : q₀ ∈ triHull2D (crossDomTri2D m τ₂) := interior_subset hq₀_int2
    have hy₁_D : y₁ ∈ D_til := by
      rcases hp₀.2 with ⟨_, _, _, hD, _⟩
      exact hD
    have hy₂_D : y₂ ∈ D_til := by
      dsimp [y₂]
      rw [← hΘ_pq]
      exact hMaps_Θ hy₁_D
    have hΘ_qp : Θ y₂ = y₁ := by
      dsimp [y₁, y₂]
      rw [← hΘ_pq, (hInvSep_Θ (ψ₀ p₀) hy₁_D).1]
    have hDisj12 : DisjointCrossTri m τ₁ τ₂ :=
      (hDisjPair τ₁ τ₂ p₀ hp₀_tri1 q₀ hq₀_tri2 hy₁_D hΘ_pq).2
    have hDisj21 : DisjointCrossTri m τ₂ τ₁ := ⟨hDisj12.1.symm, hDisj12.2.symm⟩
    have hBij_pq : ∀ (τ₁' τ₂' : (Fin (2 * m) × Fin (2 * m)) × Fin 4)
        (j₁ j₂ : Fin cleanPieces.length),
        p₀ ∈ C_set τ₁' τ₂' j₁ j₂ ↔ q₀ ∈ C_set τ₂' τ₁' j₂ j₁ :=
      fun τ₁' τ₂' j₁ j₂ =>
        ⟨hPartnerImp hp₀.1 hq₀_sq hΘ_pq τ₁' τ₂' j₁ j₂,
         hPartnerImp hq₀_sq hp₀.1 hΘ_qp τ₂' τ₁' j₂ j₁⟩
    have hy₁_open : y₁ ∈ openCube3 1 := hIntOpenCube τ₁ p₀ hp₀_int1
    have hy₂_open : y₂ ∈ openCube3 1 := hIntOpenCube τ₂ q₀ hq₀_int2
    have hy₁_z : |y₁ 2| < 1 := hy₁_open 2
    have hy₂_z : |y₂ 2| < 1 := hy₂_open 2
    have hΘy₁_z : |Θ y₁ 2| < 1 := by dsimp [y₁]; rw [hΘ_pq]; exact hy₂_z
    have hΘy₂_z : |Θ y₂ 2| < 1 := by rw [hΘ_qp]; exact hy₁_z
    obtain ⟨δ_c, hδ_c, hCov_y₂⟩ := hCoverClean y₂ hy₂_D hy₂_z hΘy₂_z
    obtain ⟨⟨P₂_0, hP₂_0, hy₂_P₂0⟩, _⟩ :=
      hCov_y₂ y₂ (hD_sub_cube hy₂_D) (by simp [hδ_c])
    have hP₂0_y₂ : P₂_0.2 y₂ = y₁ :=
      ((hCleanPieces P₂_0 hP₂_0).2.2.2.2.1 hy₂_P₂0).symm.trans hΘ_qp
    have hCop_y₁_rich : ∀ g₁ ∈ richPlanes, ∀ g₂ ∈ richPlanes,
        inner ℝ g₁.1 y₁ = g₁.2 → inner ℝ g₂.1 y₁ = g₂.2 → IsCoplanarPlanePair g₁ g₂ :=
      hRichCop τ₁ τ₂ hDisj12 P₂_0 hP₂_0 p₀ hp₀_tri1 q₀ hq₀_tri2 hP₂0_y₂
    have hCop_y₁_deck : ∀ h ∈ deckPlanes, inner ℝ h.1 y₁ = h.2 → IsCoplanarPlanePair h₁ h :=
      fun h hh hy => hCop_y₁_rich h₁ (hDeckInRich h₁ hh₁).2 h (hDeckInRich h hh).2 hy₁_h₁ hy
    obtain ⟨r₁, i₁_pos, i₁_neg, hr₁, hi₁_ne, _, hSub_pos1, hSub_neg1, hOnly1, hNoFold1⟩ :=
      hCreaseGerm y₁ ⟨hy₁_D, hy₁_open⟩ hΘy₁_z h₁ hh₁ hy₁_h₁ hCop_y₁_deck
    have hP₁_pos_mem : cleanPieces[i₁_pos] ∈ cleanPieces := by
      rw [Fin.getElem_fin]; exact List.getElem_mem i₁_pos.isLt
    have hP₁_neg_mem : cleanPieces[i₁_neg] ∈ cleanPieces := by
      rw [Fin.getElem_fin]; exact List.getElem_mem i₁_neg.isLt
    have hy₁_pos : y₁ ∈ polyCellSet cleanPieces[i₁_pos].1 :=
      hSub_pos1 ⟨Metric.mem_ball_self hr₁, le_of_eq hy₁_h₁⟩
    have hy₁_neg : y₁ ∈ polyCellSet cleanPieces[i₁_neg].1 :=
      hSub_neg1 ⟨Metric.mem_ball_self hr₁, le_of_eq hy₁_h₁.symm⟩
    have hM₁_pos_y₁ : cleanPieces[i₁_pos].2 y₁ = y₂ :=
      ((hCleanPieces _ hP₁_pos_mem).2.2.2.2.1 hy₁_pos).symm.trans hΘ_pq
    have hM₁_neg_y₁ : cleanPieces[i₁_neg].2 y₁ = y₂ :=
      ((hCleanPieces _ hP₁_neg_mem).2.2.2.2.1 hy₁_neg).symm.trans hΘ_pq
    have hGlob_pos1 : ∀ x ∈ polyCellSet cleanPieces[i₁_pos].1, inner ℝ h₁.1 x ≤ h₁.2 :=
      hGlobalHalf1 y₁ r₁ h₁ i₁_pos i₁_neg hr₁ hi₁_ne hy₁_h₁ hSub_pos1 hSub_neg1
    have hGlob_neg1 : ∀ x ∈ polyCellSet cleanPieces[i₁_neg].1, h₁.2 ≤ inner ℝ h₁.1 x := by
      intro x hx
      have hle := hGlobalHalf1 y₁ r₁ (-h₁.1, -h₁.2) i₁_neg i₁_pos hr₁ hi₁_ne.symm
        (by simp [inner_neg_left]; exact hy₁_h₁)
        (fun w hw => hSub_neg1 ⟨hw.1, by simp [inner_neg_left] at hw; linarith [hw.2]⟩)
        (fun w hw => hSub_pos1 ⟨hw.1, by simp [inner_neg_left] at hw; linarith [hw.2]⟩) x hx
      simp [inner_neg_left] at hle
      linarith

    by_cases hCr2 : ∃ h₂ ∈ deckPlanes, inner ℝ h₂.1 y₂ = h₂.2
    · obtain ⟨h₂, hh₂, hy₂_h₂⟩ := hCr2
      have hCop_y₂_rich : ∀ g₁ ∈ richPlanes, ∀ g₂ ∈ richPlanes,
          inner ℝ g₁.1 y₂ = g₁.2 → inner ℝ g₂.1 y₂ = g₂.2 → IsCoplanarPlanePair g₁ g₂ :=
        hRichCop τ₂ τ₁ hDisj21 cleanPieces[i₁_pos] hP₁_pos_mem q₀ hq₀_tri2 p₀ hp₀_tri1 hM₁_pos_y₁
      have hCop_y₂_deck : ∀ h ∈ deckPlanes, inner ℝ h.1 y₂ = h.2 → IsCoplanarPlanePair h₂ h :=
        fun h hh hy => hCop_y₂_rich h₂ (hDeckInRich h₂ hh₂).2 h (hDeckInRich h hh).2 hy₂_h₂ hy
      obtain ⟨r₂, j₂_pos, j₂_neg, hr₂, hj₂_ne, _, hSub_pos2, hSub_neg2, hOnly2, _⟩ :=
        hCreaseGerm y₂ ⟨hy₂_D, hy₂_open⟩ hΘy₂_z h₂ hh₂ hy₂_h₂ hCop_y₂_deck
      have hGlob_pos2 : ∀ w ∈ polyCellSet cleanPieces[j₂_pos].1, inner ℝ h₂.1 w ≤ h₂.2 :=
        hGlobalHalf1 y₂ r₂ h₂ j₂_pos j₂_neg hr₂ hj₂_ne hy₂_h₂ hSub_pos2 hSub_neg2
      have hGlob_neg2 : ∀ w ∈ polyCellSet cleanPieces[j₂_neg].1, h₂.2 ≤ inner ℝ h₂.1 w := by
        intro w hw
        have hle := hGlobalHalf1 y₂ r₂ (-h₂.1, -h₂.2) j₂_neg j₂_pos hr₂ hj₂_ne.symm
          (by simp [inner_neg_left, hy₂_h₂])
          (fun u hu => hSub_neg2 ⟨hu.1, by simp [inner_neg_left] at hu; linarith [hu.2]⟩)
          (fun u hu => hSub_pos2 ⟨hu.1, by simp [inner_neg_left] at hu; linarith [hu.2]⟩) w hw
        simp [inner_neg_left] at hle
        linarith
      let g_pos := pullbackPlane3 cleanPieces[i₁_pos].2 h₂
      let g_neg := pullbackPlane3 cleanPieces[i₁_neg].2 h₂
      have hg_pos_rich : g_pos ∈ richPlanes :=
        ((hCleanPieces _ hP₁_pos_mem).2.2.2.2.2.1 h₂ hh₂).1
      have hg_neg_rich : g_neg ∈ richPlanes :=
        ((hCleanPieces _ hP₁_neg_mem).2.2.2.2.2.1 h₂ hh₂).1
      have hy₁_gpos : inner ℝ g_pos.1 y₁ = g_pos.2 := by
        have hp := hPullEval cleanPieces[i₁_pos].2 h₂ y₁
        rw [hM₁_pos_y₁, hy₂_h₂, sub_self] at hp
        exact sub_eq_zero.mp hp
      have hy₁_gneg : inner ℝ g_neg.1 y₁ = g_neg.2 := by
        have hn := hPullEval cleanPieces[i₁_neg].2 h₂ y₁
        rw [hM₁_neg_y₁, hy₂_h₂, sub_self] at hn
        exact sub_eq_zero.mp hn
      have hh₁_nz : h₁.1 ≠ 0 := (hDeckInRich h₁ hh₁).1
      obtain ⟨κ_pos, hκ_pos_ne, hEq_gpos⟩ :=
        hCopScalar h₁ g_pos hh₁_nz (hRichNz g_pos hg_pos_rich)
          (hCop_y₁_rich h₁ (hDeckInRich h₁ hh₁).2 g_pos hg_pos_rich hy₁_h₁ hy₁_gpos)
      obtain ⟨κ_neg, _, hEq_gneg⟩ :=
        hCopScalar h₁ g_neg hh₁_nz (hRichNz g_neg hg_neg_rich)
          (hCop_y₁_rich h₁ (hDeckInRich h₁ hh₁).2 g_neg hg_neg_rich hy₁_h₁ hy₁_gneg)
      have hPull_pos : ∀ x : R3,
          inner ℝ h₂.1 (cleanPieces[i₁_pos].2 x) - h₂.2 = κ_pos * (inner ℝ h₁.1 x - h₁.2) :=
        fun x => (hPullEval cleanPieces[i₁_pos].2 h₂ x).symm.trans (hEq_gpos x)
      have hPull_neg : ∀ x : R3,
          inner ℝ h₂.1 (cleanPieces[i₁_neg].2 x) - h₂.2 = κ_neg * (inner ℝ h₁.1 x - h₁.2) :=
        fun x => (hPullEval cleanPieces[i₁_neg].2 h₂ x).symm.trans (hEq_gneg x)
      have hh₁_norm_pos : 0 < ‖h₁.1‖ := norm_pos_iff.mpr hh₁_nz
      have hh₁_norm_ne : ‖h₁.1‖ ≠ 0 := ne_of_gt hh₁_norm_pos
      let step₁ : ℝ := r₁ / (2 * ‖h₁.1‖)
      have hstep₁_pos : 0 < step₁ := div_pos hr₁ (by positivity)
      let z_nf : R3 := y₁ - step₁ • h₁.1
      have hz_nf_ball : z_nf ∈ Metric.ball y₁ r₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : z_nf - y₁ = -(step₁ • h₁.1) := by dsimp [z_nf]; abel
        rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hstep₁_pos)]
        have hprod : step₁ * ‖h₁.1‖ = r₁ / 2 := by dsimp [step₁]; field_simp
        linarith
      have hz_nf_lt : inner ℝ h₁.1 z_nf < h₁.2 := by
        have hin : inner ℝ h₁.1 z_nf = h₁.2 - step₁ * ‖h₁.1‖ ^ 2 := by
          dsimp [z_nf]
          rw [inner_sub_right, hy₁_h₁, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hpos_prod : 0 < step₁ * ‖h₁.1‖ ^ 2 := by positivity
        linarith
      obtain ⟨w_nf, hw_nf_eq⟩ :=
        (hCleanPieces _ hP₁_neg_mem).2.2.2.1.2 (cleanPieces[i₁_pos].2 z_nf)
      have hw_nf_lt : inner ℝ h₁.1 w_nf < h₁.2 :=
        hNoFold1 z_nf hz_nf_ball hz_nf_lt w_nf hw_nf_eq
      set dz : ℝ := inner ℝ h₁.1 z_nf - h₁.2
      set dw : ℝ := inner ℝ h₁.1 w_nf - h₁.2
      have hdz_neg : dz < 0 := sub_neg.mpr hz_nf_lt
      have hdw_neg : dw < 0 := sub_neg.mpr hw_nf_lt
      have hκ_eq : κ_neg * dw = κ_pos * dz := by
        calc κ_neg * dw = inner ℝ h₂.1 (cleanPieces[i₁_neg].2 w_nf) - h₂.2 := (hPull_neg w_nf).symm
          _ = inner ℝ h₂.1 (cleanPieces[i₁_pos].2 z_nf) - h₂.2 := by rw [hw_nf_eq]
          _ = κ_pos * dz := hPull_pos z_nf
      have hSigns : (0 < κ_pos ∧ 0 < κ_neg) ∨ (κ_pos < 0 ∧ κ_neg < 0) := by
        rcases lt_or_gt_of_ne hκ_pos_ne with hlt | hgt
        · right; exact ⟨hlt, by nlinarith⟩
        · left; exact ⟨hgt, by nlinarith⟩
      have hNorm : ∃ (h₂' : R3 × ℝ) (i₂_p i₂_n : Fin cleanPieces.length) (κ_p κ_n : ℝ),
          0 < κ_p ∧ 0 < κ_n ∧ i₂_p ≠ i₂_n ∧
          inner ℝ h₂'.1 y₂ = h₂'.2 ∧
          {w ∈ Metric.ball y₂ r₂ | inner ℝ h₂'.1 w ≤ h₂'.2} ⊆ polyCellSet cleanPieces[i₂_p].1 ∧
          {w ∈ Metric.ball y₂ r₂ | h₂'.2 ≤ inner ℝ h₂'.1 w} ⊆ polyCellSet cleanPieces[i₂_n].1 ∧
          (∀ w ∈ polyCellSet cleanPieces[i₂_p].1, inner ℝ h₂'.1 w ≤ h₂'.2) ∧
          (∀ w ∈ polyCellSet cleanPieces[i₂_n].1, h₂'.2 ≤ inner ℝ h₂'.1 w) ∧
          (∀ k : Fin cleanPieces.length,
            (Metric.ball y₂ r₂ ∩ polyCellSet cleanPieces[k].1).Nonempty → k = i₂_p ∨ k = i₂_n) ∧
          (∀ x : R3,
            inner ℝ h₂'.1 (cleanPieces[i₁_pos].2 x) - h₂'.2 = κ_p * (inner ℝ h₁.1 x - h₁.2)) ∧
          (∀ x : R3,
            inner ℝ h₂'.1 (cleanPieces[i₁_neg].2 x) - h₂'.2 = κ_n * (inner ℝ h₁.1 x - h₁.2)) := by
        rcases hSigns with ⟨hpos1, hpos2⟩ | ⟨hneg1, hneg2⟩
        · exact ⟨h₂, j₂_pos, j₂_neg, κ_pos, κ_neg, hpos1, hpos2, hj₂_ne, hy₂_h₂,
            hSub_pos2, hSub_neg2, hGlob_pos2, hGlob_neg2, hOnly2, hPull_pos, hPull_neg⟩
        · refine ⟨(-h₂.1, -h₂.2), j₂_neg, j₂_pos, -κ_pos, -κ_neg,
            by linarith, by linarith, hj₂_ne.symm,
            by simp [inner_neg_left, hy₂_h₂], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro w hw; exact hSub_neg2 ⟨hw.1, by simp [inner_neg_left] at hw; linarith [hw.2]⟩
          · intro w hw; exact hSub_pos2 ⟨hw.1, by simp [inner_neg_left] at hw; linarith [hw.2]⟩
          · intro w hw; have h := hGlob_neg2 w hw; simp [inner_neg_left]; linarith
          · intro w hw; have h := hGlob_pos2 w hw; simp [inner_neg_left]; linarith
          · intro k hk; exact (hOnly2 k hk).symm
          · intro x; simp only [inner_neg_left]; linarith [hPull_pos x]
          · intro x; simp only [inner_neg_left]; linarith [hPull_neg x]
      obtain ⟨h₂', i₂_p, i₂_n, κ_p, κ_n, hκp_pos, hκn_pos, _, hy₂_h₂',
        hSub_p2, hSub_n2, hGlob_p2, hGlob_n2, hOnly2', hPull_p, hPull_n⟩ := hNorm
      have hy₂_ip : y₂ ∈ polyCellSet cleanPieces[i₂_p].1 :=
        hSub_p2 ⟨Metric.mem_ball_self hr₂, le_of_eq hy₂_h₂'⟩
      have hy₂_in : y₂ ∈ polyCellSet cleanPieces[i₂_n].1 :=
        hSub_n2 ⟨Metric.mem_ball_self hr₂, le_of_eq hy₂_h₂'.symm⟩
      let p_a : Fin cleanPieces.length × Fin cleanPieces.length := (i₁_pos, i₂_p)
      let p_b : Fin cleanPieces.length × Fin cleanPieces.length := (i₁_neg, i₂_n)
      have hpa_ne_pb : p_a ≠ p_b := fun heq => hi₁_ne (congrArg Prod.fst heq)
      have hp₀_Ca : p₀ ∈ C_set τ₁ τ₂ i₁_pos i₂_p :=
        ⟨hp₀_tri1, hy₁_pos, ⟨hM₁_pos_y₁.symm ▸ hy₂_ip, ⟨q₀, hq₀_tri2, hM₁_pos_y₁.symm⟩⟩⟩
      have hp₀_Cb : p₀ ∈ C_set τ₁ τ₂ i₁_neg i₂_n :=
        ⟨hp₀_tri1, hy₁_neg, ⟨hM₁_neg_y₁.symm ▸ hy₂_in, ⟨q₀, hq₀_tri2, hM₁_neg_y₁.symm⟩⟩⟩
      let r₀ : ℝ := min r₁ r₂
      have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
      have hr₀_le1 : r₀ ≤ r₁ := min_le_left _ _
      have hr₀_le2 : r₀ ≤ r₂ := min_le_right _ _
      obtain ⟨⟨p_lt, hplt_ne, hplt_tri1, hplt_ball1, ⟨hplt_ball2, hplt_img2⟩, hplt_lt⟩, _⟩ :=
        hRayPerturb τ₁ τ₂ hDisj12 cleanPieces[i₁_pos] hP₁_pos_mem
          p₀ hp₀_int1 q₀ hq₀_int2 hM₁_pos_y₁ h₁ hh₁ hy₁_h₁ r₀ hr₀
      have hplt_Ca : p_lt ∈ C_set τ₁ τ₂ i₁_pos i₂_p := by
        have hy_lt_pos : ψ₀ p_lt ∈ polyCellSet cleanPieces[i₁_pos].1 :=
          hSub_pos1 ⟨Metric.ball_subset_ball hr₀_le1 hplt_ball1, le_of_lt hplt_lt⟩
        have hz_lt_le : inner ℝ h₂'.1 (cleanPieces[i₁_pos].2 (ψ₀ p_lt)) ≤ h₂'.2 := by
          have hp := hPull_p (ψ₀ p_lt)
          nlinarith
        have hz_lt_ip : cleanPieces[i₁_pos].2 (ψ₀ p_lt) ∈ polyCellSet cleanPieces[i₂_p].1 :=
          hSub_p2 ⟨Metric.ball_subset_ball hr₀_le2 hplt_ball2, hz_lt_le⟩
        exact ⟨hplt_tri1, hy_lt_pos, ⟨hz_lt_ip, hplt_img2⟩⟩
      have hNt_Ca : (C_set τ₁ τ₂ i₁_pos i₂_p).Nontrivial :=
        Set.nontrivial_of_exists_ne hp₀_Ca ⟨p_lt, hplt_Ca, hplt_ne⟩
      obtain ⟨_, ⟨p_gt, hpgt_ne, hpgt_tri1, hpgt_ball1, ⟨hpgt_ball2, hpgt_img2⟩, hpgt_gt⟩⟩ :=
        hRayPerturb τ₁ τ₂ hDisj12 cleanPieces[i₁_neg] hP₁_neg_mem
          p₀ hp₀_int1 q₀ hq₀_int2 hM₁_neg_y₁ h₁ hh₁ hy₁_h₁ r₀ hr₀
      have hpgt_Cb : p_gt ∈ C_set τ₁ τ₂ i₁_neg i₂_n := by
        have hy_gt_neg : ψ₀ p_gt ∈ polyCellSet cleanPieces[i₁_neg].1 :=
          hSub_neg1 ⟨Metric.ball_subset_ball hr₀_le1 hpgt_ball1, le_of_lt hpgt_gt⟩
        have hz_gt_ge : h₂'.2 ≤ inner ℝ h₂'.1 (cleanPieces[i₁_neg].2 (ψ₀ p_gt)) := by
          have hn := hPull_n (ψ₀ p_gt)
          nlinarith
        have hz_gt_in : cleanPieces[i₁_neg].2 (ψ₀ p_gt) ∈ polyCellSet cleanPieces[i₂_n].1 :=
          hSub_n2 ⟨Metric.ball_subset_ball hr₀_le2 hpgt_ball2, hz_gt_ge⟩
        exact ⟨hpgt_tri1, hy_gt_neg, ⟨hz_gt_in, hpgt_img2⟩⟩
      have hNt_Cb : (C_set τ₁ τ₂ i₁_neg i₂_n).Nontrivial :=
        Set.nontrivial_of_exists_ne hp₀_Cb ⟨p_gt, hpgt_Cb, hpgt_ne⟩
      have hNotNt_pn : ¬ (C_set τ₁ τ₂ i₁_pos i₂_n).Nontrivial := by
        intro hNt
        obtain ⟨p, hp_C, hp_ne⟩ := hNt.exists_ne p₀
        have hne_h₁ : inner ℝ h₁.1 (ψ₀ p) ≠ h₁.2 :=
          hAvoidCrease τ₁ τ₂ hDisj12 cleanPieces[i₁_pos] hP₁_pos_mem
            p₀ hp₀_tri1 p hp_C.1 q₀ hq₀_tri2 hp_ne hM₁_pos_y₁ hp_C.2.2.2 h₁ hh₁ hy₁_h₁
        have hlt_h₁ : inner ℝ h₁.1 (ψ₀ p) < h₁.2 :=
          lt_of_le_of_ne (hGlob_pos1 (ψ₀ p) hp_C.2.1) hne_h₁
        have hge_h₂' : h₂'.2 ≤ inner ℝ h₂'.1 (cleanPieces[i₁_pos].2 (ψ₀ p)) :=
          hGlob_n2 _ hp_C.2.2.1
        have hp_eq := hPull_p (ψ₀ p)
        nlinarith
      have hNotNt_np : ¬ (C_set τ₁ τ₂ i₁_neg i₂_p).Nontrivial := by
        intro hNt
        obtain ⟨p, hp_C, hp_ne⟩ := hNt.exists_ne p₀
        have hne_h₁ : inner ℝ h₁.1 (ψ₀ p) ≠ h₁.2 :=
          hAvoidCrease τ₁ τ₂ hDisj12 cleanPieces[i₁_neg] hP₁_neg_mem
            p₀ hp₀_tri1 p hp_C.1 q₀ hq₀_tri2 hp_ne hM₁_neg_y₁ hp_C.2.2.2 h₁ hh₁ hy₁_h₁
        have hgt_h₁ : h₁.2 < inner ℝ h₁.1 (ψ₀ p) :=
          lt_of_le_of_ne (hGlob_neg1 (ψ₀ p) hp_C.2.1) hne_h₁.symm
        have hle_h₂' : inner ℝ h₂'.1 (cleanPieces[i₁_neg].2 (ψ₀ p)) ≤ h₂'.2 :=
          hGlob_p2 _ hp_C.2.2.1
        have hn_eq := hPull_n (ψ₀ p)
        nlinarith
      refine ⟨p_a, p_b, hpa_ne_pb, hp₀_Ca, hp₀_Cb, hNt_Ca, hNt_Cb, ?_⟩
      intro τ₁' τ₂' j₁ j₂ hp₀_C' hNt'
      have hτ₁' : τ₁' = τ₁ := hTriUniq τ₁ τ₁' p₀ hp₀_int1 hp₀_C'.1
      have hq₀_C' : q₀ ∈ C_set τ₂' τ₁' j₂ j₁ := (hBij_pq τ₁' τ₂' j₁ j₂).mp hp₀_C'
      have hτ₂' : τ₂' = τ₂ := hTriUniq τ₂ τ₂' q₀ hq₀_int2 hq₀_C'.1
      rw [hτ₁', hτ₂'] at hp₀_C' hNt'
      have hj₁ : j₁ = i₁_pos ∨ j₁ = i₁_neg :=
        hOnly1 j₁ ⟨y₁, Metric.mem_ball_self hr₁, hp₀_C'.2.1⟩
      have hPj₁_mem : cleanPieces[j₁] ∈ cleanPieces := by
        rw [Fin.getElem_fin]; exact List.getElem_mem j₁.isLt
      have hy₂_j₂ : y₂ ∈ polyCellSet cleanPieces[j₂].1 := by
        have hEq : cleanPieces[j₁].2 y₁ = y₂ :=
          ((hCleanPieces _ hPj₁_mem).2.2.2.2.1 hp₀_C'.2.1).symm.trans hΘ_pq
        exact hEq ▸ hp₀_C'.2.2.1
      have hj₂ : j₂ = i₂_p ∨ j₂ = i₂_n :=
        hOnly2' j₂ ⟨y₂, Metric.mem_ball_self hr₂, hy₂_j₂⟩
      rcases hj₁ with rfl | rfl <;> rcases hj₂ with rfl | rfl
      · exact ⟨hτ₁', hτ₂', Or.inl rfl⟩
      · exact absurd hNt' hNotNt_pn
      · exact absurd hNt' hNotNt_np
      · exact ⟨hτ₁', hτ₂', Or.inr rfl⟩
    · have hNoDeck2 : ∀ h ∈ deckPlanes, inner ℝ h.1 y₂ ≠ h.2 :=
        fun h hh heq => hCr2 ⟨h, hh, heq⟩
      obtain ⟨i₂, r₂, hr₂, hBall2, hUniq2⟩ :=
        hSmoothBall y₂ ⟨hy₂_D, hy₂_open⟩ hΘy₂_z hNoDeck2
      have hy₂_i₂ : y₂ ∈ polyCellSet cleanPieces[i₂].1 := hBall2 (Metric.mem_ball_self hr₂)
      let p_a : Fin cleanPieces.length × Fin cleanPieces.length := (i₁_pos, i₂)
      let p_b : Fin cleanPieces.length × Fin cleanPieces.length := (i₁_neg, i₂)
      have hpa_ne_pb : p_a ≠ p_b := fun heq => hi₁_ne (congrArg Prod.fst heq)
      have hp₀_Ca : p₀ ∈ C_set τ₁ τ₂ i₁_pos i₂ :=
        ⟨hp₀_tri1, hy₁_pos, ⟨hM₁_pos_y₁.symm ▸ hy₂_i₂, ⟨q₀, hq₀_tri2, hM₁_pos_y₁.symm⟩⟩⟩
      have hp₀_Cb : p₀ ∈ C_set τ₁ τ₂ i₁_neg i₂ :=
        ⟨hp₀_tri1, hy₁_neg, ⟨hM₁_neg_y₁.symm ▸ hy₂_i₂, ⟨q₀, hq₀_tri2, hM₁_neg_y₁.symm⟩⟩⟩
      let r₀ : ℝ := min r₁ r₂
      have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
      have hr₀_le1 : r₀ ≤ r₁ := min_le_left _ _
      have hr₀_le2 : r₀ ≤ r₂ := min_le_right _ _
      obtain ⟨⟨p_lt, hplt_ne, hplt_tri1, hplt_ball1, ⟨hplt_ball2, hplt_img2⟩, hplt_lt⟩, _⟩ :=
        hRayPerturb τ₁ τ₂ hDisj12 cleanPieces[i₁_pos] hP₁_pos_mem
          p₀ hp₀_int1 q₀ hq₀_int2 hM₁_pos_y₁ h₁ hh₁ hy₁_h₁ r₀ hr₀
      have hplt_Ca : p_lt ∈ C_set τ₁ τ₂ i₁_pos i₂ :=
        ⟨hplt_tri1, hSub_pos1 ⟨Metric.ball_subset_ball hr₀_le1 hplt_ball1, le_of_lt hplt_lt⟩,
          ⟨hBall2 (Metric.ball_subset_ball hr₀_le2 hplt_ball2), hplt_img2⟩⟩
      have hNt_Ca : (C_set τ₁ τ₂ i₁_pos i₂).Nontrivial :=
        Set.nontrivial_of_exists_ne hp₀_Ca ⟨p_lt, hplt_Ca, hplt_ne⟩
      obtain ⟨_, ⟨p_gt, hpgt_ne, hpgt_tri1, hpgt_ball1, ⟨hpgt_ball2, hpgt_img2⟩, hpgt_gt⟩⟩ :=
        hRayPerturb τ₁ τ₂ hDisj12 cleanPieces[i₁_neg] hP₁_neg_mem
          p₀ hp₀_int1 q₀ hq₀_int2 hM₁_neg_y₁ h₁ hh₁ hy₁_h₁ r₀ hr₀
      have hpgt_Cb : p_gt ∈ C_set τ₁ τ₂ i₁_neg i₂ :=
        ⟨hpgt_tri1, hSub_neg1 ⟨Metric.ball_subset_ball hr₀_le1 hpgt_ball1, le_of_lt hpgt_gt⟩,
          ⟨hBall2 (Metric.ball_subset_ball hr₀_le2 hpgt_ball2), hpgt_img2⟩⟩
      have hNt_Cb : (C_set τ₁ τ₂ i₁_neg i₂).Nontrivial :=
        Set.nontrivial_of_exists_ne hp₀_Cb ⟨p_gt, hpgt_Cb, hpgt_ne⟩
      refine ⟨p_a, p_b, hpa_ne_pb, hp₀_Ca, hp₀_Cb, hNt_Ca, hNt_Cb, ?_⟩
      intro τ₁' τ₂' j₁ j₂ hp₀_C' _
      have hτ₁' : τ₁' = τ₁ := hTriUniq τ₁ τ₁' p₀ hp₀_int1 hp₀_C'.1
      have hq₀_C' : q₀ ∈ C_set τ₂' τ₁' j₂ j₁ := (hBij_pq τ₁' τ₂' j₁ j₂).mp hp₀_C'
      have hτ₂' : τ₂' = τ₂ := hTriUniq τ₂ τ₂' q₀ hq₀_int2 hq₀_C'.1
      rw [hτ₁', hτ₂'] at hp₀_C'
      have hj₁ : j₁ = i₁_pos ∨ j₁ = i₁_neg :=
        hOnly1 j₁ ⟨y₁, Metric.mem_ball_self hr₁, hp₀_C'.2.1⟩
      have hPj₁_mem : cleanPieces[j₁] ∈ cleanPieces := by
        rw [Fin.getElem_fin]; exact List.getElem_mem j₁.isLt
      have hy₂_j₂ : y₂ ∈ polyCellSet cleanPieces[j₂].1 := by
        have hEq : cleanPieces[j₁].2 y₁ = y₂ :=
          ((hCleanPieces _ hPj₁_mem).2.2.2.2.1 hp₀_C'.2.1).symm.trans hΘ_pq
        exact hEq ▸ hp₀_C'.2.2.1
      have hj₂ : j₂ = i₂ := hUniq2 j₂ hy₂_j₂
      rcases hj₁ with rfl | rfl
      · exact ⟨hτ₁', hτ₂', Or.inl (Prod.ext rfl hj₂)⟩
      · exact ⟨hτ₁', hτ₂', Or.inr (Prod.ext rfl hj₂)⟩

  intro p₀ q₀ τ₁ τ₂ hp₀ hq₀_sq hΘ_pq hp₀_int1 hq₀_int2 hCrease
  rcases hCrease with hCr1 | hCr2
  · exact hPrimary p₀ q₀ τ₁ τ₂ hp₀ hq₀_sq hΘ_pq hp₀_int1 hq₀_int2 hCr1
  · have hp₀_D : ψ₀ p₀ ∈ D_til := by
      rcases hp₀.2 with ⟨_, _, _, hD, _⟩
      exact hD
    have hq₀_D : ψ₀ q₀ ∈ D_til := by
      rw [← hΘ_pq]
      exact hMaps_Θ hp₀_D
    have hΘ_qp : Θ (ψ₀ q₀) = ψ₀ p₀ := by
      rw [← hΘ_pq, (hInvSep_Θ (ψ₀ p₀) hp₀_D).1]
    have hq₀_ne : q₀ ≠ p₀ :=
      (hDisjPair τ₁ τ₂ p₀ (interior_subset hp₀_int1) q₀ (interior_subset hq₀_int2)
        hp₀_D hΘ_pq).1
    have hq₀_sing : q₀ ∈ S_sing := ⟨hq₀_sq, p₀, hp₀.1, hq₀_ne.symm, hq₀_D, hΘ_qp⟩
    obtain ⟨q_a, q_b, hq_ne, hq_Ca, hq_Cb, hNt_qa, hNt_qb, hUniq_q⟩ :=
      hPrimary q₀ p₀ τ₂ τ₁ hq₀_sing hp₀.1 hΘ_qp hq₀_int2 hp₀_int1 hCr2
    refine ⟨(q_a.2, q_a.1), (q_b.2, q_b.1), ?_,
      hPartnerImp hq₀_sq hp₀.1 hΘ_qp τ₂ τ₁ q_a.1 q_a.2 hq_Ca,
      hPartnerImp hq₀_sq hp₀.1 hΘ_qp τ₂ τ₁ q_b.1 q_b.2 hq_Cb,
      hPartnerNtImp τ₂ τ₁ q_a.1 q_a.2 hNt_qa,
      hPartnerNtImp τ₂ τ₁ q_b.1 q_b.2 hNt_qb, ?_⟩
    · intro heq
      exact hq_ne (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
    · intro τ₁' τ₂' j₁ j₂ hp₀_C' hNt'
      have hq₀_C' : q₀ ∈ C_set τ₂' τ₁' j₂ j₁ :=
        hPartnerImp hp₀.1 hq₀_sq hΘ_pq τ₁' τ₂' j₁ j₂ hp₀_C'
      have hNt_q' : (C_set τ₂' τ₁' j₂ j₁).Nontrivial :=
        hPartnerNtImp τ₁' τ₂' j₁ j₂ hNt'
      obtain ⟨hτ₂', hτ₁', hpair⟩ := hUniq_q τ₂' τ₁' j₂ j₁ hq₀_C' hNt_q'
      refine ⟨hτ₁', hτ₂', ?_⟩
      rcases hpair with hqa | hqb
      · exact Or.inl (Prod.ext (congrArg Prod.snd hqa) (congrArg Prod.fst hqa))
      · exact Or.inr (Prod.ext (congrArg Prod.snd hqb) (congrArg Prod.fst hqb))


theorem transverse_double_locus_segment_graph : ∀ (d₀ : ℝ) (D_til : Set R3) (Θ : R3 → R3)
      (planes_til : List (R3 × ℝ))
      (cleanPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)))
      (deckPlanes richPlanes : List (R3 × ℝ))
      (m : ℕ) (ε_bic ρ_gp : ℝ)
      (gv : GridVert m → R3) (cv : Fin (2 * m) × Fin (2 * m) → R3),
      2 ≤ m →
      2 / (m : ℝ) < d₀ / 4 →
      0 < ε_bic →
      ε_bic ≤ d₀ / 4 →
      0 < ρ_gp →
      ρ_gp ≤ (1 / (m : ℝ)) / 16 →
      ρ_gp ≤ ε_bic / 4 →
      IsCleanDeckChamberSystem d₀ D_til Θ planes_til cleanPieces deckPlanes richPlanes →
      IsValidCrossedGridPerturb m ρ_gp gv cv →
      IsGeneralPositionGridLift m cleanPieces richPlanes gv cv →
      IsCrossedGridBicollarCore m ε_bic gv cv →
      ∃ rawSegs : List ((ℝ × ℝ) × (ℝ × ℝ)),
        IsValidDoubleSegGraph (crossedGridTris m) planes_til (crossedGridBicollar m ε_bic gv cv)
          {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧
            ∃ q ∈ closedSquare2 1, q ≠ p ∧
              crossedGridBicollar m ε_bic gv cv (mkCubePt p 0) ∈ D_til ∧
              Θ (crossedGridBicollar m ε_bic gv cv (mkCubePt p 0)) =
                crossedGridBicollar m ε_bic gv cv (mkCubePt q 0)}
          rawSegs :=
by
  classical
  intro d₀ D_til Θ planes_til cleanPieces deckPlanes richPlanes m ε_bic ρ_gp gv cv
    hm hmesh hε_pos hε_le hρ_pos hρ_le1 hρ_le2 hClean hBox hGP hCore
  let Ψ : R3 → R3 := crossedGridBicollar m ε_bic gv cv
  let ψ₀ : ℝ × ℝ → R3 := fun p => Ψ (mkCubePt p 0)
  let S_sing : Set (ℝ × ℝ) := doubleSingSet2D D_til Θ m ε_bic gv cv
  let C_set := cellPairDoubleSet cleanPieces m ε_bic gv cv
  change ∃ rawSegs : List ((ℝ × ℝ) × (ℝ × ℝ)),
    IsValidDoubleSegGraph (crossedGridTris m) planes_til Ψ S_sing rawSegs

  have hClean' := hClean
  rcases hClean' with
    ⟨hd₀_pos, _, _, _, hInvSep_Θ, hBdry_Θ, _, _, _, _, hCleanPieces, _⟩
  have hSep_Θ : ∀ x ∈ D_til, ∃ i : Fin 3, d₀ ≤ |Θ x i - x i| :=
    fun x hx => (hInvSep_Θ x hx).2
  have hρ_d₀ : ρ_gp ≤ d₀ / 16 := by linarith

  have hMesh : HasCrossedGridMeshProps d₀ D_til Θ m ε_bic ρ_gp gv cv :=
    crossed_grid_point_classification_and_disjoint_lift d₀ D_til Θ m ε_bic ρ_gp gv cv
      hm hd₀_pos hmesh hρ_pos hρ_le1 hρ_d₀ hSep_Θ hBox hCore
  have hMesh' := hMesh
  rcases hMesh' with
    ⟨_, _, _, hTriProps, _, _, hDisjPair, hTrichot⟩
  have hCore' := hCore
  rcases hCore' with ⟨hSqTri, _, _, _, _, _, _, hSideΨ, _⟩

  obtain ⟨hS3_partner, hS3_seg, hS3_smooth⟩ :=
    cell_pair_segment_extraction_and_interior_smoothness d₀ D_til Θ planes_til cleanPieces
      deckPlanes richPlanes m ε_bic ρ_gp gv cv hClean hGP hCore hMesh
  obtain ⟨hS4_bdry, hS4_edge⟩ :=
    boundary_and_edge_crossing_local_germs d₀ D_til Θ planes_til cleanPieces
      deckPlanes richPlanes m ε_bic ρ_gp gv cv hClean hGP hCore hMesh
  have hS5_crease :=
    interior_crease_crossing_degree_two_germ d₀ D_til Θ planes_til cleanPieces
      deckPlanes richPlanes m ε_bic ρ_gp gv cv hClean hGP hCore hMesh

  let TriIdx := (Fin (2 * m) × Fin (2 * m)) × Fin 4
  let ChIdx := Fin cleanPieces.length
  let QuadType := TriIdx × TriIdx × ChIdx × ChIdx

  have hDisjOfNontriv : ∀ q : QuadType,
      (C_set q.1 q.2.1 q.2.2.1 q.2.2.2).Nontrivial →
      DisjointCrossTri m q.1 q.2.1 := by
    intro q hNontriv
    obtain ⟨p, hp⟩ := hNontriv.nonempty
    rcases hp with ⟨hp_tri, hp_P1, _, ⟨q', hq'_tri, hq'_eq⟩⟩
    let P₁ := cleanPieces[q.2.2.1.val]'q.2.2.1.isLt
    have hP₁_props := hCleanPieces P₁ (List.getElem_mem _)
    have hp_D : ψ₀ p ∈ D_til := hP₁_props.2.2.1 hp_P1
    have hΘ_eq : Θ (ψ₀ p) = ψ₀ q' := by
      rw [hP₁_props.2.2.2.2.1 hp_P1]
      exact hq'_eq.symm
    exact (hDisjPair q.1 q.2.1 p hp_tri q' hq'_tri hp_D hΘ_eq).2

  have hActExists : ∃ L : List QuadType,
      L.Nodup ∧ ∀ q : QuadType, q ∈ L ↔ (C_set q.1 q.2.1 q.2.2.1 q.2.2.2).Nontrivial := by
    let activeFinset : Finset QuadType :=
      Finset.univ.filter (fun q : QuadType => (C_set q.1 q.2.1 q.2.2.1 q.2.2.2).Nontrivial)
    refine ⟨activeFinset.toList, Finset.nodup_toList activeFinset, fun q => ?_⟩
    simp only [activeFinset, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨activeQuads, hActNodup, hActMem⟩ := hActExists

  have hOpenSegIoo : ∀ {u v p : ℝ × ℝ},
      p ∈ openSegment ℝ u v →
      ∃ α ∈ Set.Ioo (0 : ℝ) 1, p = (1 - α) • u + α • v := by
    rintro u v p ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]

  have hRawExists : ∃ rawSegs : List ((ℝ × ℝ) × (ℝ × ℝ)),
      rawSegs.length = activeQuads.length ∧
      ∀ (j : Fin rawSegs.length) (hj : j.val < activeQuads.length),
        let q_j : QuadType := activeQuads[j.val]'hj
        (rawSegs[j]).1 ≠ (rawSegs[j]).2 ∧
        (rawSegs[j]).1 ∈ closedSquare2 1 ∧
        (rawSegs[j]).2 ∈ closedSquare2 1 ∧
        C_set q_j.1 q_j.2.1 q_j.2.2.1 q_j.2.2.2 = segment ℝ (rawSegs[j]).1 (rawSegs[j]).2 ∧
        (∀ p ∈ openSegment ℝ (rawSegs[j]).1 (rawSegs[j]).2,
          max (|p.1|) (|p.2|) < 1 ∧
          p ∈ interior (triHull2D (crossDomTri2D m q_j.1)) ∧
          (∀ h ∈ deckPlanes, inner ℝ h.1 (ψ₀ p) ≠ h.2) ∧
          (∃ q_p ∈ interior (triHull2D (crossDomTri2D m q_j.2.1)),
            Θ (ψ₀ p) = ψ₀ q_p ∧
            ∀ h ∈ deckPlanes, inner ℝ h.1 (ψ₀ q_p) ≠ h.2)) ∧
        (∀ α ∈ Set.Ioo (0 : ℝ) 1,
          (1 - α) • (rawSegs[j]).1 + α • (rawSegs[j]).2 ∈
            interior (triHull2D (crossDomTri2D m q_j.1))) ∧
        (∀ p ∈ planes_til, p.1 ≠ 0 →
          ¬ ∀ α ∈ Set.Ioo (0 : ℝ) 1,
            inner ℝ p.1 (ψ₀ ((1 - α) • (rawSegs[j]).1 + α • (rawSegs[j]).2)) = p.2) := by
    have hSegExists : ∀ q : {q : QuadType // q ∈ activeQuads},
        ∃ s : (ℝ × ℝ) × (ℝ × ℝ),
          s.1 ≠ s.2 ∧
          s.1 ∈ closedSquare2 1 ∧
          s.2 ∈ closedSquare2 1 ∧
          C_set q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 = segment ℝ s.1 s.2 ∧
          (∀ α ∈ Set.Ioo (0 : ℝ) 1,
            let p_α := (1 - α) • s.1 + α • s.2
            max (|p_α.1|) (|p_α.2|) < 1 ∧
            p_α ∈ interior (triHull2D (crossDomTri2D m q.1.1)) ∧
            (∀ h ∈ deckPlanes, inner ℝ h.1 (ψ₀ p_α) ≠ h.2) ∧
            (∃ q_α ∈ interior (triHull2D (crossDomTri2D m q.1.2.1)),
              Θ (ψ₀ p_α) = ψ₀ q_α ∧
              ∀ h ∈ deckPlanes, inner ℝ h.1 (ψ₀ q_α) ≠ h.2)) ∧
          (∀ p ∈ planes_til, p.1 ≠ 0 →
            ¬ ∀ α ∈ Set.Ioo (0 : ℝ) 1, inner ℝ p.1 (ψ₀ ((1 - α) • s.1 + α • s.2)) = p.2) := by
      intro ⟨q, hq⟩
      have hNontriv : (C_set q.1 q.2.1 q.2.2.1 q.2.2.2).Nontrivial := (hActMem q).mp hq
      have hDisj : DisjointCrossTri m q.1 q.2.1 := hDisjOfNontriv q hNontriv
      obtain ⟨u, v, huv_ne, hu_sq, hv_sq, hC_eq, hOpen, hPlanes⟩ :=
        (hS3_seg q.1 q.2.1 q.2.2.1 q.2.2.2).2.2 hDisj hNontriv
      exact ⟨(u, v), huv_ne, hu_sq, hv_sq, hC_eq, hOpen, hPlanes⟩
    obtain ⟨segOf, hSegSpec⟩ := Classical.axiomOfChoice hSegExists
    let L : List ((ℝ × ℝ) × (ℝ × ℝ)) := activeQuads.attach.map segOf
    refine ⟨L, by simp [L], ?_⟩
    intro j hj
    have hget : L[j] = segOf ⟨activeQuads[j.val]'hj, List.getElem_mem hj⟩ := by
      dsimp only [L]
      simp only [Fin.getElem_fin, List.getElem_map, List.getElem_attach]
    have hSpec := hSegSpec ⟨activeQuads[j.val]'hj, List.getElem_mem hj⟩
    dsimp only at hSpec ⊢
    rw [hget]
    refine ⟨hSpec.1, hSpec.2.1, hSpec.2.2.1, hSpec.2.2.2.1, ?_, ?_, hSpec.2.2.2.2.2⟩
    · intro p hp_open
      obtain ⟨α, hα, rfl⟩ := hOpenSegIoo hp_open
      exact hSpec.2.2.2.2.1 α hα
    · intro α hα
      exact (hSpec.2.2.2.2.1 α hα).2.1
  obtain ⟨rawSegs, hLen, hRawSpec0⟩ := hRawExists
  have hRawSpec := fun j : Fin rawSegs.length => hRawSpec0 j (hLen ▸ j.isLt)
  have hRawMem : ∀ j : Fin rawSegs.length, rawSegs[j] ∈ rawSegs := by
    intro j
    rw [Fin.getElem_fin]
    exact List.getElem_mem j.isLt

  have hTriSubSq : ∀ τ : TriIdx, triHull2D (crossDomTri2D m τ) ⊆ closedSquare2 1 := by
    intro τ p hp
    rw [hSqTri.2.2]
    exact ⟨crossDomTri2D m τ, (hTriProps τ).1, hp⟩

  have hmkCubeMem : ∀ p ∈ closedSquare2 1, mkCubePt p 0 ∈ closedCube3 1 := by
    intro p hp i
    fin_cases i
    · change |p.1| ≤ 1; exact hp.1
    · change |p.2| ≤ 1; exact hp.2
    · change |(0 : ℝ)| ≤ 1; norm_num

  have hOpenSegUniq : ∀ (j : Fin rawSegs.length) {p : ℝ × ℝ},
      p ∈ openSegment ℝ (rawSegs[j]).1 (rawSegs[j]).2 →
      ∀ q' : QuadType, p ∈ C_set q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 →
      q' = activeQuads[j.val]'(hLen ▸ j.isLt) := by
    intro j p hp_open q' hp_q'
    have hj : j.val < activeQuads.length := hLen ▸ j.isLt
    let q_j : QuadType := activeQuads[j.val]'hj
    have hSpec := hRawSpec j
    obtain ⟨_, hp_int1, hp_noDeck1, q_α, hq_int2, hΘ_p, hq_noDeck2⟩ :=
      hSpec.2.2.2.2.1 p hp_open
    have hp_seg : p ∈ segment ℝ (rawSegs[j]).1 (rawSegs[j]).2 :=
      openSegment_subset_segment ℝ (rawSegs[j]).1 (rawSegs[j]).2 hp_open
    have hp_C_j : p ∈ C_set q_j.1 q_j.2.1 q_j.2.2.1 q_j.2.2.2 := by
      rw [hSpec.2.2.2.1]
      exact hp_seg
    have hp_sing : p ∈ S_sing :=
      (hS3_seg q_j.1 q_j.2.1 q_j.2.2.1 q_j.2.2.2).1 hp_C_j
    have hq_sq : q_α ∈ closedSquare2 1 :=
      hTriSubSq q_j.2.1 (interior_subset hq_int2)
    obtain ⟨i₁_s, i₂_s, _, _, _, hUniq_s⟩ :=
      hS3_smooth p q_α q_j.1 q_j.2.1 hp_sing hq_sq hΘ_p hp_int1 hq_int2 hp_noDeck1 hq_noDeck2
    have h1 := hUniq_s q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 hp_q'
    have h2 := hUniq_s q_j.1 q_j.2.1 q_j.2.2.1 q_j.2.2.2 hp_C_j
    exact Prod.ext (h1.1.trans h2.1.symm)
      (Prod.ext (h1.2.1.trans h2.2.1.symm)
        (Prod.ext (h1.2.2.1.trans h2.2.2.1.symm) (h1.2.2.2.trans h2.2.2.2.symm)))

  have hOpenSegIdxUniq : ∀ (j k : Fin rawSegs.length) {p : ℝ × ℝ},
      p ∈ openSegment ℝ (rawSegs[j]).1 (rawSegs[j]).2 →
      p ∈ segment ℝ (rawSegs[k]).1 (rawSegs[k]).2 →
      k = j := by
    intro j k p hp_open hp_seg
    have hk : k.val < activeQuads.length := hLen ▸ k.isLt
    have hj : j.val < activeQuads.length := hLen ▸ j.isLt
    have hSpec_k := hRawSpec k
    have hp_Ck : p ∈ C_set (activeQuads[k.val]'hk).1 (activeQuads[k.val]'hk).2.1
        (activeQuads[k.val]'hk).2.2.1 (activeQuads[k.val]'hk).2.2.2 := by
      rw [hSpec_k.2.2.2.1]
      exact hp_seg
    have hEqQ : activeQuads[k.val]'hk = activeQuads[j.val]'hj :=
      hOpenSegUniq j hp_open _ hp_Ck
    exact Fin.ext ((hActNodup.getElem_inj_iff).mp hEqQ)

  have hIdxOfMem : ∀ {q : QuadType}, q ∈ activeQuads →
      ∃ j : Fin rawSegs.length, activeQuads[j.val]'(hLen ▸ j.isLt) = q := by
    intro q hq
    obtain ⟨n, hn, hn_eq⟩ := List.mem_iff_getElem.mp hq
    exact ⟨⟨n, hLen.symm ▸ hn⟩, hn_eq⟩

  have hSegEqC : ∀ j : Fin rawSegs.length,
      let q_j := activeQuads[j.val]'(hLen ▸ j.isLt)
      segment ℝ (rawSegs[j]).1 (rawSegs[j]).2 = C_set q_j.1 q_j.2.1 q_j.2.2.1 q_j.2.2.2 :=
    fun j => (hRawSpec j).2.2.2.1.symm

  have hClassify : ∀ p₀ ∈ S_sing,
      (max (|p₀.1|) (|p₀.2|) = 1 →
        ∃ q_star : QuadType, q_star ∈ activeQuads ∧
          p₀ ∈ C_set q_star.1 q_star.2.1 q_star.2.2.1 q_star.2.2.2 ∧
          ∀ q' : QuadType, q' ∈ activeQuads →
            p₀ ∈ C_set q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 → q' = q_star) ∧
      (max (|p₀.1|) (|p₀.2|) < 1 →
        (∃ j_star : Fin rawSegs.length,
          p₀ ∈ openSegment ℝ (rawSegs[j_star]).1 (rawSegs[j_star]).2) ∨
        (∃ q_a q_b : QuadType,
          q_a ∈ activeQuads ∧ q_b ∈ activeQuads ∧ q_a ≠ q_b ∧
          p₀ ∈ C_set q_a.1 q_a.2.1 q_a.2.2.1 q_a.2.2.2 ∧
          p₀ ∈ C_set q_b.1 q_b.2.1 q_b.2.2.1 q_b.2.2.2 ∧
          ∀ q' : QuadType, q' ∈ activeQuads →
            p₀ ∈ C_set q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 → q' = q_a ∨ q' = q_b)) := by
    intro p₀ hp₀
    refine ⟨?_, ?_⟩
    · intro hmax1
      obtain ⟨τ₁, τ₂, i₁, i₂, hp₀_C, hNontriv, hUniq⟩ := hS4_bdry p₀ hp₀ hmax1
      refine ⟨(τ₁, τ₂, i₁, i₂), (hActMem _).mpr hNontriv, hp₀_C, ?_⟩
      intro q' _ hp₀_q'
      have hU := hUniq q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 hp₀_q'
      exact Prod.ext hU.1 (Prod.ext hU.2.1 (Prod.ext hU.2.2.1 hU.2.2.2))
    · intro hmax_lt
      obtain ⟨hp₀_nvert, q₀, hq₀_sing, _, hΘ_pq, _, hBij_pq⟩ := hS3_partner p₀ hp₀
      change Θ (ψ₀ p₀) = ψ₀ q₀ at hΘ_pq
      obtain ⟨hq₀_nvert, _⟩ := hS3_partner q₀ hq₀_sing
      have hp₀_sq : p₀ ∈ closedSquare2 1 := hp₀.1
      have hq₀_sq : q₀ ∈ closedSquare2 1 := hq₀_sing.1
      have hp₀_D : ψ₀ p₀ ∈ D_til := by
        rcases hp₀.2 with ⟨q₁, hq₁_sq, _, hp_D, _⟩
        exact hp_D
      have hq₀_max_le : max (|q₀.1|) (|q₀.2|) ≤ 1 := max_le hq₀_sq.1 hq₀_sq.2
      have hq₀_max_lt : max (|q₀.1|) (|q₀.2|) < 1 := by
        rcases lt_or_eq_of_le hq₀_max_le with hlt | heq
        · exact hlt
        · exfalso
          have h1 : max (|ψ₀ q₀ 0|) (|ψ₀ q₀ 1|) = 1 :=
            (hSideΨ (mkCubePt q₀ 0) (hmkCubeMem q₀ hq₀_sq)).2.2.2.2.mpr heq
          rw [← hΘ_pq] at h1
          have h2 : max (|ψ₀ p₀ 0|) (|ψ₀ p₀ 1|) = 1 := (hBdry_Θ (ψ₀ p₀) hp₀_D).mp h1
          have h3 : max (|p₀.1|) (|p₀.2|) = 1 :=
            (hSideΨ (mkCubePt p₀ 0) (hmkCubeMem p₀ hp₀_sq)).2.2.2.2.mp h2
          linarith
      obtain ⟨_, hTri_p₀⟩ := (hTrichot p₀ hp₀_sq hp₀_nvert).2 hmax_lt
      rcases hTri_p₀ with ⟨τ₁, hp₀_int1, _⟩ | ⟨τ₁_a, τ₁_b, hEdge_p₀⟩
      · obtain ⟨_, hTri_q₀⟩ := (hTrichot q₀ hq₀_sq hq₀_nvert).2 hq₀_max_lt
        rcases hTri_q₀ with ⟨τ₂, hq₀_int2, _⟩ | ⟨τ₂_a, τ₂_b, hEdge_q₀⟩
        · by_cases hCrease :
            (∃ h ∈ deckPlanes, inner ℝ h.1 (ψ₀ p₀) = h.2) ∨
            (∃ h ∈ deckPlanes, inner ℝ h.1 (ψ₀ q₀) = h.2)
          · right
            obtain ⟨p_a, p_b, hne_ab, hp₀_Ca, hp₀_Cb, hNt_a, hNt_b, hUniq5⟩ :=
              hS5_crease p₀ q₀ τ₁ τ₂ hp₀ hq₀_sq hΘ_pq hp₀_int1 hq₀_int2 hCrease
            let q_a : QuadType := (τ₁, τ₂, p_a.1, p_a.2)
            let q_b : QuadType := (τ₁, τ₂, p_b.1, p_b.2)
            have hqa_ne_qb : q_a ≠ q_b := by
              intro hEq
              have hp_eq : p_a = p_b := Prod.ext
                (congrArg (fun x : QuadType => x.2.2.1) hEq)
                (congrArg (fun x : QuadType => x.2.2.2) hEq)
              exact hne_ab hp_eq
            refine ⟨q_a, q_b, (hActMem q_a).mpr hNt_a, (hActMem q_b).mpr hNt_b,
              hqa_ne_qb, hp₀_Ca, hp₀_Cb, ?_⟩
            intro q' hq'_act hp₀_q'
            have hNt' := (hActMem q').mp hq'_act
            obtain ⟨hτ₁, hτ₂, hpair⟩ := hUniq5 q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 hp₀_q' hNt'
            rcases hpair with hpa | hpb
            · left
              exact Prod.ext hτ₁ (Prod.ext hτ₂
                (Prod.ext (congrArg Prod.fst hpa) (congrArg Prod.snd hpa)))
            · right
              exact Prod.ext hτ₁ (Prod.ext hτ₂
                (Prod.ext (congrArg Prod.fst hpb) (congrArg Prod.snd hpb)))
          · left
            have hNoDeck1 : ∀ h ∈ deckPlanes, inner ℝ h.1 (ψ₀ p₀) ≠ h.2 :=
              fun h hh heq => hCrease (Or.inl ⟨h, hh, heq⟩)
            have hNoDeck2 : ∀ h ∈ deckPlanes, inner ℝ h.1 (ψ₀ q₀) ≠ h.2 :=
              fun h hh heq => hCrease (Or.inr ⟨h, hh, heq⟩)
            obtain ⟨i₁, i₂, _, hNt_sm, hOpen_sm, _⟩ :=
              hS3_smooth p₀ q₀ τ₁ τ₂ hp₀ hq₀_sq hΘ_pq hp₀_int1 hq₀_int2 hNoDeck1 hNoDeck2
            let q_sm : QuadType := (τ₁, τ₂, i₁, i₂)
            obtain ⟨j_sm, hj_sm_eq⟩ := hIdxOfMem ((hActMem q_sm).mpr hNt_sm)
            refine ⟨j_sm, ?_⟩
            have hSeg_sm : C_set τ₁ τ₂ i₁ i₂ = segment ℝ (rawSegs[j_sm]).1 (rawSegs[j_sm]).2 := by
              have hEq := (hSegEqC j_sm).symm
              simpa only [hj_sm_eq] using hEq
            exact hOpen_sm _ _ hSeg_sm
        · 
          right
          obtain ⟨τ₁_q, i₂, i₁, hq₀_Ca, hq₀_Cb, hNt_qa, hNt_qb, hUniq_q⟩ :=
            hS4_edge q₀ hq₀_sing hq₀_max_lt τ₂_a τ₂_b hEdge_q₀
          let q_a : QuadType := (τ₁_q, τ₂_a, i₁, i₂)
          let q_b : QuadType := (τ₁_q, τ₂_b, i₁, i₂)
          have hp₀_Ca : p₀ ∈ C_set τ₁_q τ₂_a i₁ i₂ := (hBij_pq τ₁_q τ₂_a i₁ i₂).mpr hq₀_Ca
          have hp₀_Cb : p₀ ∈ C_set τ₁_q τ₂_b i₁ i₂ := (hBij_pq τ₁_q τ₂_b i₁ i₂).mpr hq₀_Cb
          have hNt_pa : (C_set τ₁_q τ₂_a i₁ i₂).Nontrivial :=
            (hS3_seg τ₁_q τ₂_a i₁ i₂).2.1.mpr hNt_qa
          have hNt_pb : (C_set τ₁_q τ₂_b i₁ i₂).Nontrivial :=
            (hS3_seg τ₁_q τ₂_b i₁ i₂).2.1.mpr hNt_qb
          have hqa_ne_qb : q_a ≠ q_b := by
            intro hEq
            exact hEdge_q₀.1 (congrArg (fun x : QuadType => x.2.1) hEq)
          refine ⟨q_a, q_b, (hActMem q_a).mpr hNt_pa, (hActMem q_b).mpr hNt_pb,
            hqa_ne_qb, hp₀_Ca, hp₀_Cb, ?_⟩
          intro q' _ hp₀_q'
          have hq₀_q' : q₀ ∈ C_set q'.2.1 q'.1 q'.2.2.2 q'.2.2.1 :=
            (hBij_pq q'.1 q'.2.1 q'.2.2.1 q'.2.2.2).mp hp₀_q'
          obtain ⟨hτ₂_or, hτ₁_eq, hj₂_eq, hj₁_eq⟩ :=
            hUniq_q q'.2.1 q'.1 q'.2.2.2 q'.2.2.1 hq₀_q'
          rcases hτ₂_or with hτ₂a | hτ₂b
          · left; exact Prod.ext hτ₁_eq (Prod.ext hτ₂a (Prod.ext hj₁_eq hj₂_eq))
          · right; exact Prod.ext hτ₁_eq (Prod.ext hτ₂b (Prod.ext hj₁_eq hj₂_eq))
      · 
        right
        obtain ⟨τ₂, i₁, i₂, hp₀_Ca, hp₀_Cb, hNt_a, hNt_b, hUniq2⟩ :=
          hS4_edge p₀ hp₀ hmax_lt τ₁_a τ₁_b hEdge_p₀
        let q_a : QuadType := (τ₁_a, τ₂, i₁, i₂)
        let q_b : QuadType := (τ₁_b, τ₂, i₁, i₂)
        have hqa_ne_qb : q_a ≠ q_b := by
          intro hEq
          exact hEdge_p₀.1 (congrArg Prod.fst hEq)
        refine ⟨q_a, q_b, (hActMem q_a).mpr hNt_a, (hActMem q_b).mpr hNt_b,
          hqa_ne_qb, hp₀_Ca, hp₀_Cb, ?_⟩
        intro q' _ hp₀_q'
        obtain ⟨hτ₁_or, hτ₂_eq, hj₁_eq, hj₂_eq⟩ :=
          hUniq2 q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 hp₀_q'
        rcases hτ₁_or with hτ₁a | hτ₁b
        · left; exact Prod.ext hτ₁a (Prod.ext hτ₂_eq (Prod.ext hj₁_eq hj₂_eq))
        · right; exact Prod.ext hτ₁b (Prod.ext hτ₂_eq (Prod.ext hj₁_eq hj₂_eq))

  refine ⟨rawSegs, ?_, ?_, ?_, ?_, ?_⟩
  · 
    intro s hs
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hs
    let j : Fin rawSegs.length := ⟨n, hn⟩
    change (rawSegs[j]).1 ≠ (rawSegs[j]).2 ∧
      (rawSegs[j]).1 ∈ closedSquare2 1 ∧
      (rawSegs[j]).2 ∈ closedSquare2 1
    have hSpec := hRawSpec j
    exact ⟨hSpec.1, hSpec.2.1, hSpec.2.2.1⟩
  · 
    refine Set.Subset.antisymm ?_ ?_
    · intro p₀ hp₀
      have hp₀_max_le : max (|p₀.1|) (|p₀.2|) ≤ 1 := max_le hp₀.1.1 hp₀.1.2
      obtain ⟨hCl_bdry, hCl_int⟩ := hClassify p₀ hp₀
      rcases lt_or_eq_of_le hp₀_max_le with hlt | heq
      · rcases hCl_int hlt with ⟨j_star, hp₀_open⟩ | ⟨q_a, _, hqa_act, _, _, hp₀_Ca, _, _⟩
        · exact Set.mem_biUnion (hRawMem j_star)
            (openSegment_subset_segment ℝ _ _ hp₀_open)
        · obtain ⟨j_a, hj_a_eq⟩ := hIdxOfMem hqa_act
          refine Set.mem_biUnion (hRawMem j_a) ?_
          rw [hSegEqC j_a]
          simpa only [hj_a_eq] using hp₀_Ca
      · obtain ⟨q_star, hq_act, hp₀_C, _⟩ := hCl_bdry heq
        obtain ⟨j_star, hj_eq⟩ := hIdxOfMem hq_act
        refine Set.mem_biUnion (hRawMem j_star) ?_
        rw [hSegEqC j_star]
        simpa only [hj_eq] using hp₀_C
    · intro p hp
      rcases Set.mem_iUnion₂.mp hp with ⟨s, hs_mem, hp_seg⟩
      obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hs_mem
      let j : Fin rawSegs.length := ⟨n, hn⟩
      change p ∈ segment ℝ (rawSegs[j]).1 (rawSegs[j]).2 at hp_seg
      rw [hSegEqC j] at hp_seg
      exact (hS3_seg _ _ _ _).1 hp_seg
  · 
    intro i j hij
    let s₁ := rawSegs[i]
    let s₂ := rawSegs[j]
    have hmid₁ : (1 / 2 : ℝ) • s₁.1 + (1 / 2 : ℝ) • s₁.2 ∈ openSegment ℝ s₁.1 s₁.2 :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      change s₁ = s₂ at hEq
      have hmid_seg₂ : (1 / 2 : ℝ) • s₁.1 + (1 / 2 : ℝ) • s₁.2 ∈ segment ℝ s₂.1 s₂.2 := by
        rw [← hEq]
        exact openSegment_subset_segment ℝ _ _ hmid₁
      exact hij (hOpenSegIdxUniq i j hmid₁ hmid_seg₂).symm
    · intro hRev
      have h1 : s₁.1 = s₂.2 := congrArg Prod.fst hRev
      have h2 : s₁.2 = s₂.1 := congrArg Prod.snd hRev
      have hmid_seg₂ : (1 / 2 : ℝ) • s₁.1 + (1 / 2 : ℝ) • s₁.2 ∈ segment ℝ s₂.1 s₂.2 := by
        rw [segment_symm ℝ s₂.1 s₂.2, ← h1, ← h2]
        exact openSegment_subset_segment ℝ _ _ hmid₁
      exact hij (hOpenSegIdxUniq i j hmid₁ hmid_seg₂).symm
    · refine Set.Subset.antisymm ?_ ?_
      · rintro p ⟨hp₁, hp₂⟩
        have hp₁' := hp₁
        rw [← insert_endpoints_openSegment ℝ s₁.1 s₁.2] at hp₁
        have hp_end₁ : p ∈ ({s₁.1, s₁.2} : Set (ℝ × ℝ)) := by
          rcases hp₁ with rfl | rfl | hp_open₁
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (hOpenSegIdxUniq i j hp_open₁ hp₂).symm hij
        rw [← insert_endpoints_openSegment ℝ s₂.1 s₂.2] at hp₂
        have hp_end₂ : p ∈ ({s₂.1, s₂.2} : Set (ℝ × ℝ)) := by
          rcases hp₂ with rfl | rfl | hp_open₂
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (hOpenSegIdxUniq j i hp_open₂ hp₁') hij
        exact ⟨hp_end₁, hp_end₂⟩
      · rintro p ⟨hp₁, hp₂⟩
        refine ⟨?_, ?_⟩
        · rcases hp₁ with rfl | rfl
          · exact left_mem_segment ℝ _ _
          · exact right_mem_segment ℝ _ _
        · rcases hp₂ with rfl | rfl
          · exact left_mem_segment ℝ _ _
          · exact right_mem_segment ℝ _ _
  · 
    intro s hs
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hs
    let j : Fin rawSegs.length := ⟨n, hn⟩
    change (∀ p ∈ openSegment ℝ (rawSegs[j]).1 (rawSegs[j]).2, max (|p.1|) (|p.2|) < 1) ∧
      (∃ T ∈ crossedGridTris m, ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        (1 - α) • (rawSegs[j]).1 + α • (rawSegs[j]).2 ∈ interior (triHull2D T)) ∧
      (∀ p ∈ planes_til, p.1 ≠ 0 →
        ¬ ∀ α ∈ Set.Ioo (0 : ℝ) 1,
          inner ℝ p.1 (Ψ (mkCubePt ((1 - α) • (rawSegs[j]).1 + α • (rawSegs[j]).2) 0)) = p.2)
    have hj : j.val < activeQuads.length := hLen ▸ j.isLt
    have hSpec := hRawSpec j
    exact ⟨fun p hp => (hSpec.2.2.2.2.1 p hp).1,
      ⟨crossDomTri2D m (activeQuads[j.val]'hj).1,
        (hTriProps (activeQuads[j.val]'hj).1).1, hSpec.2.2.2.2.2.1⟩,
      hSpec.2.2.2.2.2.2⟩
  · 
    rintro v ⟨s₀, hs₀_mem, hv_end₀⟩
    obtain ⟨n₀, hn₀, rfl⟩ := List.mem_iff_getElem.mp hs₀_mem
    let j₀ : Fin rawSegs.length := ⟨n₀, hn₀⟩
    have hv_seg₀ : v ∈ segment ℝ (rawSegs[j₀]).1 (rawSegs[j₀]).2 := by
      change v = (rawSegs[j₀]).1 ∨ v = (rawSegs[j₀]).2 at hv_end₀
      rcases hv_end₀ with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    have hv_sing : v ∈ S_sing := by
      have hv_C₀ := hv_seg₀
      rw [hSegEqC j₀] at hv_C₀
      exact (hS3_seg _ _ _ _).1 hv_C₀
    obtain ⟨hCl_bdry, hCl_int⟩ := hClassify v hv_sing
    refine ⟨?_, ?_⟩
    · intro hmax1
      obtain ⟨q_star, hq_act, hv_C, hUniq⟩ := hCl_bdry hmax1
      obtain ⟨i_star, hi_star_eq⟩ := hIdxOfMem hq_act
      have hNotOpen : ∀ j : Fin rawSegs.length,
          v ∉ openSegment ℝ (rawSegs[j]).1 (rawSegs[j]).2 := by
        intro j hv_open
        have hlt : max (|v.1|) (|v.2|) < 1 := ((hRawSpec j).2.2.2.2.1 v hv_open).1
        linarith
      have hEndIff : ∀ j : Fin rawSegs.length,
          (v = (rawSegs[j]).1 ∨ v = (rawSegs[j]).2) ↔ j = i_star := by
        intro j
        have hj : j.val < activeQuads.length := hLen ▸ j.isLt
        constructor
        · intro hv_end
          have hv_seg : v ∈ segment ℝ (rawSegs[j]).1 (rawSegs[j]).2 := by
            rcases hv_end with rfl | rfl
            · exact left_mem_segment ℝ _ _
            · exact right_mem_segment ℝ _ _
          rw [hSegEqC j] at hv_seg
          have hq_eq : activeQuads[j.val]'hj = q_star :=
            hUniq _ (List.getElem_mem hj) hv_seg
          rw [← hi_star_eq] at hq_eq
          exact Fin.ext ((hActNodup.getElem_inj_iff).mp hq_eq)
        · intro hj_eq
          subst j
          have hv_seg : v ∈ segment ℝ (rawSegs[i_star]).1 (rawSegs[i_star]).2 := by
            rw [hSegEqC i_star]
            simpa only [hi_star_eq] using hv_C
          rw [← insert_endpoints_openSegment ℝ (rawSegs[i_star]).1 (rawSegs[i_star]).2] at hv_seg
          rcases hv_seg with h1 | h2 | hopen
          · exact Or.inl h1
          · exact Or.inr h2
          · exact absurd hopen (hNotOpen i_star)
      exact ⟨i_star, (hEndIff i_star).mpr rfl, fun j hj_end => (hEndIff j).mp hj_end⟩
    · intro hmax_lt
      have hv_lt : |v.1| < 1 ∧ |v.2| < 1 := max_lt_iff.mp hmax_lt
      refine ⟨hv_lt.1, hv_lt.2, ?_⟩
      rcases hCl_int hmax_lt with ⟨j_star, hv_open_star⟩ |
          ⟨q_a, q_b, hqa_act, hqb_act, hqa_ne_qb, hv_Ca, hv_Cb, hUniq2⟩
      · exfalso
        have hj_eq : j₀ = j_star := hOpenSegIdxUniq j_star j₀ hv_open_star hv_seg₀
        rw [← hj_eq] at hv_open_star
        have hne₀ : (rawSegs[j₀]).1 ≠ (rawSegs[j₀]).2 := (hRawSpec j₀).1
        change v = (rawSegs[j₀]).1 ∨ v = (rawSegs[j₀]).2 at hv_end₀
        rcases hv_end₀ with rfl | rfl
        · exact hne₀ (left_mem_openSegment_iff.mp hv_open_star)
        · exact hne₀ (right_mem_openSegment_iff.mp hv_open_star)
      · obtain ⟨i₁, hi₁_eq⟩ := hIdxOfMem hqa_act
        obtain ⟨i₂, hi₂_eq⟩ := hIdxOfMem hqb_act
        have hi_ne : i₁ ≠ i₂ := by
          rintro rfl
          exact hqa_ne_qb (hi₁_eq.symm.trans hi₂_eq)
        have hNotOpen : ∀ j : Fin rawSegs.length,
            v ∉ openSegment ℝ (rawSegs[j]).1 (rawSegs[j]).2 := by
          intro j hv_open
          have ha_eq := hOpenSegUniq j hv_open q_a hv_Ca
          have hb_eq := hOpenSegUniq j hv_open q_b hv_Cb
          exact hqa_ne_qb (ha_eq.trans hb_eq.symm)
        have hEndOfEq : ∀ (i : Fin rawSegs.length) {q : QuadType},
            activeQuads[i.val]'(hLen ▸ i.isLt) = q →
            v ∈ C_set q.1 q.2.1 q.2.2.1 q.2.2.2 →
            v = (rawSegs[i]).1 ∨ v = (rawSegs[i]).2 := by
          intro i q hi_eq hv_Cq
          have hv_seg : v ∈ segment ℝ (rawSegs[i]).1 (rawSegs[i]).2 := by
            rw [hSegEqC i]
            simpa only [hi_eq] using hv_Cq
          rw [← insert_endpoints_openSegment ℝ (rawSegs[i]).1 (rawSegs[i]).2] at hv_seg
          rcases hv_seg with h1 | h2 | hopen
          · exact Or.inl h1
          · exact Or.inr h2
          · exact absurd hopen (hNotOpen i)
        refine ⟨i₁, i₂, hi_ne, hEndOfEq i₁ hi₁_eq hv_Ca, hEndOfEq i₂ hi₂_eq hv_Cb, ?_⟩
        intro j hv_end
        have hj : j.val < activeQuads.length := hLen ▸ j.isLt
        have hv_seg : v ∈ segment ℝ (rawSegs[j]).1 (rawSegs[j]).2 := by
          rcases hv_end with rfl | rfl
          · exact left_mem_segment ℝ _ _
          · exact right_mem_segment ℝ _ _
        rw [hSegEqC j] at hv_seg
        rcases hUniq2 _ (List.getElem_mem hj) hv_seg with hqa | hqb
        · rw [← hi₁_eq] at hqa
          exact Or.inl (Fin.ext ((hActNodup.getElem_inj_iff).mp hqa))
        · rw [← hi₂_eq] at hqb
          exact Or.inr (Fin.ext ((hActNodup.getElem_inj_iff).mp hqb))


theorem degree_two_segment_graph_decomposition : ∀ (tris₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (planes_til : List (R3 × ℝ)) (Ψ : R3 → R3) (S_sing : Set (ℝ × ℝ))
      (rawSegs : List ((ℝ × ℝ) × (ℝ × ℝ))),
      IsValidDoubleSegGraph tris₀ planes_til Ψ S_sing rawSegs →
      ∃ rawCirs rawArcs : List (List (ℝ × ℝ)),
        (∀ C ∈ rawCirs, IsSimplePoly2D C ∧ C.Nodup ∧
          polyEdgeSet2D C ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1}) ∧
        (∀ A ∈ rawArcs, IsProperSimpleArc2D A) ∧
        List.Pairwise Disjoint ((rawCirs.map polyEdgeSet2D) ++ (rawArcs.map polyArcSet2D)) ∧
        S_sing = (⋃ C ∈ rawCirs, polyEdgeSet2D C) ∪ (⋃ A ∈ rawArcs, polyArcSet2D A) ∧
        (∀ C ∈ rawCirs, ∀ i : Fin C.length,
          (∃ T ∈ tris₀, ∀ α ∈ Set.Ioo (0 : ℝ) 1,
            (1 - α) • (C[i.val]'i.isLt) +
              α • (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
              interior (triHull2D T)) ∧
          (∀ p ∈ planes_til, p.1 ≠ 0 →
            ¬ ∀ α ∈ Set.Ioo (0 : ℝ) 1,
              inner ℝ p.1 (Ψ (mkCubePt
                ((1 - α) • (C[i.val]'i.isLt) +
                  α • (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) 0)) =
                p.2)) :=
by
  classical
  intro tris₀ planes_til Ψ
  let segIncAt : ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → Prop :=
    fun s v => v = s.1 ∨ v = s.2
  let segOtherEnd : ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → (ℝ × ℝ) :=
    fun s v => if v = s.1 then s.2 else s.1
  let IsSaturatedSegCut : ∀ (segs : List ((ℝ × ℝ) × (ℝ × ℝ))),
      Set (ℝ × ℝ) → Finset (Fin segs.length) → Prop :=
    fun segs V_peel used =>
      used.Nonempty ∧
      (∀ i ∈ used, (segs[i]).1 ∈ V_peel ∧ (segs[i]).2 ∈ V_peel) ∧
      (∀ j : Fin segs.length, ((segs[j]).1 ∈ V_peel ∨ (segs[j]).2 ∈ V_peel) → j ∈ used)
  let IsOpenWalk : ∀ (segs : List ((ℝ × ℝ) × (ℝ × ℝ))),
      (ℝ × ℝ) → List (ℝ × ℝ) → List (Fin segs.length) → Prop :=
    fun segs v₀ verts edges =>
      verts.length = edges.length + 1 ∧
      1 ≤ edges.length ∧
      (∀ h0 : 0 < verts.length, verts[0]'h0 = v₀) ∧
      verts.Nodup ∧
      edges.Nodup ∧
      (∀ (r : ℕ) (hr : r < edges.length)
        (hr0 : r < verts.length) (hr1 : r + 1 < verts.length),
          segIncAt (segs[edges[r]'hr]) (verts[r]'hr0) ∧
          verts[r + 1]'hr1 = segOtherEnd (segs[edges[r]'hr]) (verts[r]'hr0)) ∧
      (∀ r : ℕ, 0 < r → r < edges.length →
        ∀ hr : r < verts.length,
          max (|(verts[r]'hr).1|) (|(verts[r]'hr).2|) < 1)

  have hSqConv : Convex ℝ (closedSquare2 1) := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · change |a * x.1 + b * y.1| ≤ 1
      calc |a * x.1 + b * y.1|
          ≤ |a * x.1| + |b * y.1| := abs_add_le _ _
        _ = a * |x.1| + b * |y.1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
        _ = 1 := by linarith
    · change |a * x.2 + b * y.2| ≤ 1
      calc |a * x.2 + b * y.2|
          ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
        _ = a * |x.2| + b * |y.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
        _ = 1 := by linarith

  have hOtherProps : ∀ (s : (ℝ × ℝ) × (ℝ × ℝ)) (v : ℝ × ℝ),
      s.1 ≠ s.2 → segIncAt s v →
      ((v, segOtherEnd s v) = s ∨ (v, segOtherEnd s v) = (s.2, s.1)) ∧
      segOtherEnd s v ≠ v ∧
      segIncAt s (segOtherEnd s v) ∧
      (({v, segOtherEnd s v} : Set (ℝ × ℝ)) = {s.1, s.2}) ∧
      segment ℝ v (segOtherEnd s v) = segment ℝ s.1 s.2 ∧
      openSegment ℝ v (segOtherEnd s v) = openSegment ℝ s.1 s.2 := by
    intro s v hne hinc
    by_cases hv1 : v = s.1
    · have hother : segOtherEnd s v = s.2 := by simp [segOtherEnd, hv1]
      rw [hother, hv1]
      exact ⟨Or.inl (Prod.ext rfl rfl), hne.symm, Or.inr rfl, rfl, rfl, rfl⟩
    · have hv2 : v = s.2 := hinc.resolve_left hv1
      have hother : segOtherEnd s v = s.1 := by simp [segOtherEnd, hv1]
      rw [hother, hv2]
      exact ⟨Or.inr rfl, hne, Or.inl rfl, Set.pair_comm s.2 s.1,
        segment_symm ℝ s.2 s.1, openSegment_symm ℝ s.2 s.1⟩

  have hSegMem : ∀ {segs : List ((ℝ × ℝ) × (ℝ × ℝ))} (i : Fin segs.length),
      segs[i] ∈ segs := fun i => List.getElem_mem i.isLt

  have hStep : ∀ {S_cur : Set (ℝ × ℝ)} {segs : List ((ℝ × ℝ) × (ℝ × ℝ))},
      IsValidDoubleSegGraph tris₀ planes_til Ψ S_cur segs →
      ∀ (v : ℝ × ℝ) (e_prev : Fin segs.length),
        segIncAt (segs[e_prev]) v →
        max (|v.1|) (|v.2|) < 1 →
        ∃ e_next : Fin segs.length,
          e_next ≠ e_prev ∧
          segIncAt (segs[e_next]) v ∧
          ∀ j : Fin segs.length, segIncAt (segs[j]) v → j = e_prev ∨ j = e_next := by
    intro S_cur segs hVal v e_prev hInc hInt
    have hv_ex : ∃ s ∈ segs, v = s.1 ∨ v = s.2 := ⟨segs[e_prev], hSegMem e_prev, hInc⟩
    obtain ⟨_, _, i₁, i₂, hi12, hInc1, hInc2, hAll⟩ := (hVal.2.2.2.2 v hv_ex).2 hInt
    rcases hAll e_prev hInc with rfl | rfl
    · exact ⟨i₂, hi12.symm, hInc2, fun j hj => hAll j hj⟩
    · exact ⟨i₁, hi12, hInc1, fun j hj => (hAll j hj).symm⟩

  have hExtendOpenWalk : ∀ {S_cur : Set (ℝ × ℝ)} {segs : List ((ℝ × ℝ) × (ℝ × ℝ))},
      IsValidDoubleSegGraph tris₀ planes_til Ψ S_cur segs →
      ∀ (v₀ : ℝ × ℝ) (verts : List (ℝ × ℝ)) (edges : List (Fin segs.length)),
        IsOpenWalk segs v₀ verts edges →
        (∀ hL : edges.length < verts.length,
          max (|(verts[edges.length]'hL).1|) (|(verts[edges.length]'hL).2|) < 1) →
        ∃ (e_next : Fin segs.length) (v_next : ℝ × ℝ),
          (∀ hm1 : edges.length - 1 < edges.length, e_next ≠ edges[edges.length - 1]'hm1) ∧
          (∀ hL : edges.length < verts.length,
            segIncAt (segs[e_next]) (verts[edges.length]'hL) ∧
            v_next = segOtherEnd (segs[e_next]) (verts[edges.length]'hL)) ∧
          e_next ∉ edges ∧
          (edges ++ [e_next]).Nodup ∧
          edges.length + 1 ≤ segs.length ∧
          (∀ r : ℕ, 0 < r → ∀ hr : r < verts.length, v_next ≠ verts[r]'hr) ∧
          (v_next ≠ v₀ → IsOpenWalk segs v₀ (verts ++ [v_next]) (edges ++ [e_next])) := by
    intro S_cur segs hVal v₀ verts edges hWalk hIntL
    rcases hWalk with ⟨hLen, hPosE, hV0, hNodupV, hNodupE, hStepW, hIntW⟩
    let L : ℕ := edges.length
    have hL_lt : L < verts.length := by omega
    have hm1_lt : L - 1 < edges.length := by omega
    have hm1_v : L - 1 < verts.length := by omega
    have hm1_v1 : (L - 1) + 1 < verts.length := by omega
    let e_last : Fin segs.length := edges[L - 1]'hm1_lt
    let v_L : ℝ × ℝ := verts[L]'hL_lt
    have hLastW := hStepW (L - 1) hm1_lt hm1_v hm1_v1
    have hvL_eq : v_L = segOtherEnd (segs[e_last]) (verts[L - 1]'hm1_v) := by
      dsimp only [v_L, e_last]
      have htmp := hLastW.2
      convert htmp using 2
      omega
    have hs_last_ne : (segs[e_last]).1 ≠ (segs[e_last]).2 :=
      (hVal.1 (segs[e_last]) (hSegMem e_last)).1
    have hInc_last_vL : segIncAt (segs[e_last]) v_L := by
      rw [hvL_eq]
      exact (hOtherProps (segs[e_last]) (verts[L - 1]'hm1_v) hs_last_ne hLastW.1).2.2.1
    obtain ⟨e_next, hNe_last, hInc_next, _⟩ :=
      hStep hVal v_L e_last hInc_last_vL (hIntL hL_lt)
    let v_next : ℝ × ℝ := segOtherEnd (segs[e_next]) v_L
    have hs_next_ne : (segs[e_next]).1 ≠ (segs[e_next]).2 :=
      (hVal.1 (segs[e_next]) (hSegMem e_next)).1
    have hNextProps := hOtherProps (segs[e_next]) v_L hs_next_ne hInc_next
    have he_not_mem : e_next ∉ edges := by
      intro hmem
      obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp hmem
      by_cases hm_last : m = L - 1
      · apply hNe_last
        dsimp only [e_last]
        rw [← hm_eq]
        congr 1
      · have hm_lt_L1 : m + 1 < L := by omega
        have hm_v0 : m < verts.length := by omega
        have hm_v1 : m + 1 < verts.length := by omega
        have hmW := hStepW m hm hm_v0 hm_v1
        have hs_m_ne : (segs[edges[m]'hm]).1 ≠ (segs[edges[m]'hm]).2 :=
          (hVal.1 _ (hSegMem (edges[m]'hm))).1
        have hPair_m : ({verts[m]'hm_v0, verts[m + 1]'hm_v1} : Set (ℝ × ℝ)) =
            {(segs[edges[m]'hm]).1, (segs[edges[m]'hm]).2} := by
          rw [hmW.2]
          exact (hOtherProps _ _ hs_m_ne hmW.1).2.2.2.1
        have hvL_in : v_L ∈ ({(segs[edges[m]'hm]).1, (segs[edges[m]'hm]).2} : Set (ℝ × ℝ)) := by
          change v_L = (segs[edges[m]'hm]).1 ∨ v_L = (segs[edges[m]'hm]).2
          rw [congrArg (fun x : Fin segs.length => segs[x]) hm_eq]
          exact hInc_next
        rw [← hPair_m] at hvL_in
        rcases hvL_in with hEq0 | hEq1
        · have hIdx : L = m := (hNodupV.getElem_inj_iff).mp hEq0
          omega
        · have hIdx : L = m + 1 := (hNodupV.getElem_inj_iff).mp hEq1
          omega
    have hNodupE' : (edges ++ [e_next]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hNodupE, List.nodup_singleton e_next,
        fun a ha b hb hEq => he_not_mem ((hEq.trans (List.mem_singleton.mp hb)) ▸ ha)⟩
    have hLenBound : L + 1 ≤ segs.length := by
      have hc1 : (edges ++ [e_next]).toFinset.card = (edges ++ [e_next]).length :=
        List.toFinset_card_of_nodup hNodupE'
      have hc2 : (edges ++ [e_next]).toFinset.card ≤ (Finset.univ : Finset (Fin segs.length)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      have hc3 : (Finset.univ : Finset (Fin segs.length)).card = segs.length :=
        Finset.card_fin segs.length
      have hlen_app : (edges ++ [e_next]).length = L + 1 := by simp [L]
      omega
    have hNoRev : ∀ r : ℕ, 0 < r → ∀ hr : r < verts.length, v_next ≠ verts[r]'hr := by
      intro r hr_pos hr hEqV
      by_cases hr_eq : r = L
      · apply hNextProps.2.1
        dsimp only [v_next, v_L] at hEqV ⊢
        rw [hEqV]
        congr 1
      · have hr_lt_L : r < L := by omega
        have hrm1_lt : r - 1 < L := by omega
        have hrm1_v0 : r - 1 < verts.length := by omega
        have hrm1_v1 : (r - 1) + 1 < verts.length := by omega
        have hr_v1 : r + 1 < verts.length := by omega
        have hPrevW := hStepW (r - 1) hrm1_lt hrm1_v0 hrm1_v1
        have hCurW := hStepW r hr_lt_L hr hr_v1
        have hs_prev_ne : (segs[edges[r - 1]'hrm1_lt]).1 ≠ (segs[edges[r - 1]'hrm1_lt]).2 :=
          (hVal.1 _ (hSegMem (edges[r - 1]'hrm1_lt))).1
        have hInc_prev_r : segIncAt (segs[edges[r - 1]'hrm1_lt]) (verts[r]'hr) := by
          have hVr : verts[r]'hr =
              segOtherEnd (segs[edges[r - 1]'hrm1_lt]) (verts[r - 1]'hrm1_v0) := by
            have htmp := hPrevW.2
            convert htmp using 2
            omega
          rw [hVr]
          exact (hOtherProps _ _ hs_prev_ne hPrevW.1).2.2.1
        have hInc_cur_r : segIncAt (segs[edges[r]'hr_lt_L]) (verts[r]'hr) := hCurW.1
        have hNe_prev_cur : edges[r]'hr_lt_L ≠ edges[r - 1]'hrm1_lt := by
          intro hEqE
          have hIdx : r = r - 1 := (hNodupE.getElem_inj_iff).mp hEqE
          omega
        obtain ⟨e', _, _, hTwo⟩ :=
          hStep hVal (verts[r]'hr) (edges[r - 1]'hrm1_lt) hInc_prev_r (hIntW r hr_pos hr_lt_L hr)
        have he'_eq : edges[r]'hr_lt_L = e' :=
          (hTwo (edges[r]'hr_lt_L) hInc_cur_r).resolve_left hNe_prev_cur
        have hInc_next_r : segIncAt (segs[e_next]) (verts[r]'hr) := by
          rw [← hEqV]
          exact hNextProps.2.2.1
        rcases hTwo e_next hInc_next_r with hE1 | hE2
        · exact he_not_mem (hE1 ▸ List.getElem_mem hrm1_lt)
        · exact he_not_mem ((hE2.trans he'_eq.symm) ▸ List.getElem_mem hr_lt_L)
    refine ⟨e_next, v_next, fun _ => hNe_last, fun _ => ⟨hInc_next, rfl⟩,
      he_not_mem, hNodupE', hLenBound, hNoRev, ?_⟩
    intro hNeV0
    have hv_not_mem : v_next ∉ verts := by
      intro hmem
      obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp hmem
      by_cases hr0 : r = 0
      · apply hNeV0
        rw [← hr_eq]
        have h0_lt : 0 < verts.length := by omega
        rw [← hV0 h0_lt]
        congr 1
      · exact hNoRev r (by omega) hr hr_eq.symm
    have hNodupV' : (verts ++ [v_next]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hNodupV, List.nodup_singleton v_next,
        fun a ha b hb hEq => hv_not_mem ((hEq.trans (List.mem_singleton.mp hb)) ▸ ha)⟩
    refine ⟨by simp [hLen], by simp, ?_, hNodupV', hNodupE', ?_, ?_⟩
    · intro h0'
      have h0 : 0 < verts.length := by omega
      rw [List.getElem_append_left h0]
      exact hV0 h0
    · intro r hr hr0' hr1'
      have hr_len : r < L + 1 := by simpa [L] using hr
      by_cases hr_lt : r < L
      · have hr0 : r < verts.length := by omega
        have hr1 : r + 1 < verts.length := by omega
        have he_eq : (edges ++ [e_next])[r]'hr = edges[r]'hr_lt :=
          List.getElem_append_left hr_lt
        rw [congrArg (fun x : Fin segs.length => segs[x]) he_eq,
            List.getElem_append_left hr0, List.getElem_append_left hr1]
        exact hStepW r hr_lt hr0 hr1
      · have hr_eq : r = L := by omega
        have he_eq : (edges ++ [e_next])[r]'hr = e_next := by
          rw [List.getElem_append_right (show edges.length ≤ r by omega)]
          simp [hr_eq, L]
        have hv0_eq : (verts ++ [v_next])[r]'hr0' = v_L := by
          rw [List.getElem_append_left (show r < verts.length by omega)]
          dsimp only [v_L]
          congr 1
        have hv1_eq : (verts ++ [v_next])[r + 1]'hr1' = v_next := by
          rw [List.getElem_append_right (show verts.length ≤ r + 1 by omega)]
          have hsub : r + 1 - verts.length = 0 := by omega
          simp [hsub]
        rw [congrArg (fun x : Fin segs.length => segs[x]) he_eq, hv0_eq, hv1_eq]
        exact ⟨hInc_next, rfl⟩
    · intro r hr_pos hr_lt' hr'
      have hr_lt_verts : r < verts.length := by simp at hr_lt'; omega
      rw [List.getElem_append_left hr_lt_verts]
      by_cases hr_lt_L : r < L
      · exact hIntW r hr_pos hr_lt_L hr_lt_verts
      · have hr_eq : r = L := by simp [L] at hr_lt' ⊢; omega
        subst hr_eq
        exact hIntL hr_lt_verts

  have hExtractArc : ∀ {S_cur : Set (ℝ × ℝ)} {segs : List ((ℝ × ℝ) × (ℝ × ℝ))},
      IsValidDoubleSegGraph tris₀ planes_til Ψ S_cur segs →
      (∃ b₀ : ℝ × ℝ, (∃ s ∈ segs, b₀ = s.1 ∨ b₀ = s.2) ∧ max (|b₀.1|) (|b₀.2|) = 1) →
      ∃ (A : List (ℝ × ℝ)) (used : Finset (Fin segs.length)),
        IsProperSimpleArc2D A ∧
        polyArcSet2D A = (⋃ i ∈ used, segment ℝ (segs[i]).1 (segs[i]).2) ∧
        IsSaturatedSegCut segs {v : ℝ × ℝ | v ∈ A} used := by
    intro S_cur segs hVal ⟨b₀, hb₀_ex, hb₀_max⟩
    obtain ⟨e₀, he₀_inc, he₀_uniq⟩ := (hVal.2.2.2.2 b₀ hb₀_ex).1 hb₀_max
    let v₁ : ℝ × ℝ := segOtherEnd (segs[e₀]) b₀
    have hs₀_ne : (segs[e₀]).1 ≠ (segs[e₀]).2 := (hVal.1 _ (hSegMem e₀)).1
    have hv₁_ne : v₁ ≠ b₀ := (hOtherProps (segs[e₀]) b₀ hs₀_ne he₀_inc).2.1
    have hInitWalk : IsOpenWalk segs b₀ [b₀, v₁] [e₀] := by
      refine ⟨rfl, le_rfl, fun _ => rfl, ?_, List.nodup_singleton e₀, ?_, ?_⟩
      · simp [hv₁_ne.symm]
      · intro r hr _ _
        simp at hr
        subst hr
        exact ⟨he₀_inc, rfl⟩
      · intro r hr_pos hr_lt
        simp at hr_lt
        omega
    have hWalkRec : ∀ d : ℕ,
        ∀ (verts : List (ℝ × ℝ)) (edges : List (Fin segs.length)),
          segs.length - edges.length = d →
          IsOpenWalk segs b₀ verts edges →
          ∃ (A : List (ℝ × ℝ)) (used : Finset (Fin segs.length)),
            IsProperSimpleArc2D A ∧
            polyArcSet2D A = (⋃ i ∈ used, segment ℝ (segs[i]).1 (segs[i]).2) ∧
            IsSaturatedSegCut segs {v : ℝ × ℝ | v ∈ A} used := by
      intro d
      refine Nat.strongRecOn d ?_
      intro d ih verts edges hd hWalk
      let L : ℕ := edges.length
      have hLen : verts.length = L + 1 := hWalk.1
      have hPosL : 1 ≤ L := hWalk.2.1
      have hL_lt : L < verts.length := by omega
      have hm1_lt : L - 1 < edges.length := by omega
      have hm1_v : L - 1 < verts.length := by omega
      have hm1_v1 : (L - 1) + 1 < verts.length := by omega
      let v_L : ℝ × ℝ := verts[L]'hL_lt
      let e_last : Fin segs.length := edges[L - 1]'hm1_lt
      have hLastW := hWalk.2.2.2.2.2.1 (L - 1) hm1_lt hm1_v hm1_v1
      have hs_last : segs[e_last] ∈ segs := hSegMem e_last
      have hs_last_ne : (segs[e_last]).1 ≠ (segs[e_last]).2 := (hVal.1 _ hs_last).1
      have hvL_eq : v_L = segOtherEnd (segs[e_last]) (verts[L - 1]'hm1_v) := by
        have htmp := hLastW.2
        dsimp only [v_L, e_last]
        convert htmp using 2
        omega
      have hInc_last_vL : segIncAt (segs[e_last]) v_L := by
        rw [hvL_eq]
        exact (hOtherProps _ _ hs_last_ne hLastW.1).2.2.1
      have hvL_sq : v_L ∈ closedSquare2 1 := by
        rcases hInc_last_vL with h1 | h2
        · rw [h1]; exact (hVal.1 _ hs_last).2.1
        · rw [h2]; exact (hVal.1 _ hs_last).2.2
      have hvL_max_le : max (|v_L.1|) (|v_L.2|) ≤ 1 := max_le hvL_sq.1 hvL_sq.2
      rcases lt_or_eq_of_le hvL_max_le with hvL_int | hvL_bdry
      · obtain ⟨e_next, v_next, _, hNextIncEq, he_not_mem, _, hLenBound, _, hNextWalk⟩ :=
          hExtendOpenWalk hVal b₀ verts edges hWalk (fun _ => hvL_int)
        have hv_ne_b0 : v_next ≠ b₀ := by
          intro hEqB0
          have hs_next_ne : (segs[e_next]).1 ≠ (segs[e_next]).2 :=
            (hVal.1 _ (hSegMem e_next)).1
          have hInc_next_vnext : segIncAt (segs[e_next]) v_next := by
            rw [(hNextIncEq hL_lt).2]
            exact (hOtherProps _ _ hs_next_ne (hNextIncEq hL_lt).1).2.2.1
          rw [hEqB0] at hInc_next_vnext
          have he_eq_e0 : e_next = e₀ := he₀_uniq e_next hInc_next_vnext
          have h0_e : 0 < edges.length := by omega
          have h0_v : 0 < verts.length := by omega
          have h0_v1 : 1 < verts.length := by omega
          have hInc_0 : segIncAt (segs[edges[0]'h0_e]) b₀ := by
            rw [← hWalk.2.2.1 h0_v]
            exact (hWalk.2.2.2.2.2.1 0 h0_e h0_v h0_v1).1
          have he0_eq_0 : edges[0]'h0_e = e₀ := he₀_uniq (edges[0]'h0_e) hInc_0
          exact he_not_mem ((he_eq_e0.trans he0_eq_0.symm) ▸ List.getElem_mem h0_e)
        have hWalk' := hNextWalk hv_ne_b0
        have hd_lt : segs.length - (edges ++ [e_next]).length < d := by
          simp only [List.length_append, List.length_singleton]
          omega
        exact ih _ hd_lt (verts ++ [v_next]) (edges ++ [e_next]) rfl hWalk'
      · rcases hWalk with ⟨_, _, hV0, hNodupV, hNodupE, hStepW, hIntW⟩
        let used : Finset (Fin segs.length) := edges.toFinset
        have hSegEqAt : ∀ r : ℕ, ∀ hr : r < L,
            ∀ hr0 : r < verts.length, ∀ hr1 : r + 1 < verts.length,
            segment ℝ (verts[r]'hr0) (verts[r + 1]'hr1) =
              segment ℝ (segs[edges[r]'hr]).1 (segs[edges[r]'hr]).2 ∧
            openSegment ℝ (verts[r]'hr0) (verts[r + 1]'hr1) =
              openSegment ℝ (segs[edges[r]'hr]).1 (segs[edges[r]'hr]).2 ∧
            ({verts[r]'hr0, verts[r + 1]'hr1} : Set (ℝ × ℝ)) =
              {(segs[edges[r]'hr]).1, (segs[edges[r]'hr]).2} := by
          intro r hr hr0 hr1
          have hW := hStepW r hr hr0 hr1
          have hs_ne : (segs[edges[r]'hr]).1 ≠ (segs[edges[r]'hr]).2 :=
            (hVal.1 _ (hSegMem (edges[r]'hr))).1
          have hOP := hOtherProps _ _ hs_ne hW.1
          rw [hW.2]
          exact ⟨hOP.2.2.2.2.1, hOP.2.2.2.2.2, hOP.2.2.2.1⟩
        have hArcUnion : polyArcSet2D verts = (⋃ i ∈ used, segment ℝ (segs[i]).1 (segs[i]).2) := by
          ext p
          simp only [polyArcSet2D, used, Set.mem_iUnion, List.mem_toFinset]
          constructor
          · rintro ⟨i, hp⟩
            have hiL : i.val < L := by omega
            have hi0 : i.val < verts.length := by omega
            have hi1 : i.val + 1 < verts.length := by omega
            rw [(hSegEqAt i.val hiL hi0 hi1).1] at hp
            exact ⟨edges[i.val]'hiL, List.getElem_mem hiL, hp⟩
          · rintro ⟨k, hk_mem, hp⟩
            obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hk_mem
            have hr_sub : r < verts.length - 1 := by omega
            have hr0 : r < verts.length := by omega
            have hr1 : r + 1 < verts.length := by omega
            refine ⟨⟨r, hr_sub⟩, ?_⟩
            change p ∈ segment ℝ (verts[r]'hr0) (verts[r + 1]'hr1)
            rwa [(hSegEqAt r hr hr0 hr1).1]
        have hSat : IsSaturatedSegCut segs {v : ℝ × ℝ | v ∈ verts} used := by
          refine ⟨⟨edges[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem (by omega))⟩, ?_, ?_⟩
          · intro k hk
            obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hk)
            have hr0 : r < verts.length := by omega
            have hr1 : r + 1 < verts.length := by omega
            have hPair := (hSegEqAt r hr hr0 hr1).2.2
            have h1 : (segs[edges[r]'hr]).1 ∈ ({verts[r]'hr0, verts[r + 1]'hr1} : Set (ℝ × ℝ)) := by
              rw [hPair]; exact Or.inl rfl
            have h2 : (segs[edges[r]'hr]).2 ∈ ({verts[r]'hr0, verts[r + 1]'hr1} : Set (ℝ × ℝ)) := by
              rw [hPair]; exact Or.inr rfl
            refine ⟨?_, ?_⟩
            · rcases h1 with hEq | hEq <;> rw [hEq] <;> exact List.getElem_mem _
            · rcases h2 with hEq | hEq <;> rw [hEq] <;> exact List.getElem_mem _
          · intro j hj
            have hex : ∃ v ∈ verts, segIncAt (segs[j]) v := by
              rcases hj with h1 | h2
              · exact ⟨(segs[j]).1, h1, Or.inl rfl⟩
              · exact ⟨(segs[j]).2, h2, Or.inr rfl⟩
            obtain ⟨v, hv_mem, hj_inc⟩ := hex
            obtain ⟨r, hr_v, rfl⟩ := List.mem_iff_getElem.mp hv_mem
            rw [List.mem_toFinset]
            by_cases hr0_eq : r = 0
            · have h0_e : 0 < edges.length := by omega
              have h0_v : 0 < verts.length := by omega
              have h0_v1 : 1 < verts.length := by omega
              have hv_eq_b0 : verts[r]'hr_v = b₀ := by
                rw [← hV0 h0_v]
                congr 1
              rw [hv_eq_b0] at hj_inc
              have hj_eq : j = e₀ := he₀_uniq j hj_inc
              have hInc_0 : segIncAt (segs[edges[0]'h0_e]) b₀ := by
                rw [← hV0 h0_v]
                exact (hStepW 0 h0_e h0_v h0_v1).1
              have he0_eq : edges[0]'h0_e = e₀ := he₀_uniq (edges[0]'h0_e) hInc_0
              rw [hj_eq, ← he0_eq]
              exact List.getElem_mem h0_e
            · by_cases hrL_eq : r = L
              · have hv_eq_vL : verts[r]'hr_v = v_L := by
                  dsimp only [v_L]
                  congr 1
                rw [hv_eq_vL] at hj_inc
                have hvL_ex : ∃ s ∈ segs, v_L = s.1 ∨ v_L = s.2 :=
                  ⟨segs[j], hSegMem j, hj_inc⟩
                obtain ⟨e_u, _, he_u_uniq⟩ := (hVal.2.2.2.2 v_L hvL_ex).1 hvL_bdry
                have hj_eq : j = e_u := he_u_uniq j hj_inc
                have hel_eq : e_last = e_u := he_u_uniq e_last hInc_last_vL
                rw [hj_eq, ← hel_eq]
                exact List.getElem_mem hm1_lt
              · have hr_lt_L : r < L := by omega
                have hrm1_lt : r - 1 < L := by omega
                have hrm1_v0 : r - 1 < verts.length := by omega
                have hrm1_v1 : (r - 1) + 1 < verts.length := by omega
                have hr_v1 : r + 1 < verts.length := by omega
                have hPrevW := hStepW (r - 1) hrm1_lt hrm1_v0 hrm1_v1
                have hs_prev_ne : (segs[edges[r - 1]'hrm1_lt]).1 ≠ (segs[edges[r - 1]'hrm1_lt]).2 :=
                  (hVal.1 _ (hSegMem (edges[r - 1]'hrm1_lt))).1
                have hInc_prev : segIncAt (segs[edges[r - 1]'hrm1_lt]) (verts[r]'hr_v) := by
                  have hVr : verts[r]'hr_v =
                      segOtherEnd (segs[edges[r - 1]'hrm1_lt]) (verts[r - 1]'hrm1_v0) := by
                    have htmp := hPrevW.2
                    convert htmp using 2
                    omega
                  rw [hVr]
                  exact (hOtherProps _ _ hs_prev_ne hPrevW.1).2.2.1
                have hInc_cur : segIncAt (segs[edges[r]'hr_lt_L]) (verts[r]'hr_v) :=
                  (hStepW r hr_lt_L hr_v hr_v1).1
                have hNe_pc : edges[r]'hr_lt_L ≠ edges[r - 1]'hrm1_lt := by
                  intro hEqE
                  have hIdx : r = r - 1 := (hNodupE.getElem_inj_iff).mp hEqE
                  omega
                obtain ⟨e', _, _, hTwo⟩ :=
                  hStep hVal (verts[r]'hr_v) (edges[r - 1]'hrm1_lt) hInc_prev
                    (hIntW r (by omega) hr_lt_L hr_v)
                have he'_eq : edges[r]'hr_lt_L = e' :=
                  (hTwo (edges[r]'hr_lt_L) hInc_cur).resolve_left hNe_pc
                rcases hTwo j hj_inc with h1 | h2
                · exact h1 ▸ List.getElem_mem hrm1_lt
                · exact (h2.trans he'_eq.symm) ▸ List.getElem_mem hr_lt_L
        have hProper : IsProperSimpleArc2D verts := by
          refine ⟨by omega, hNodupV, ?_, ?_, ?_, ?_⟩
          · intro i p hp
            have hi0_L : i.val < L := by omega
            have hi1_L : i.val + 1 < L := by omega
            have hv0 : i.val < verts.length := by omega
            have hv1 : i.val + 1 < verts.length := by omega
            have hv2 : i.val + 2 < verts.length := by omega
            have hNeE : edges[i.val]'hi0_L ≠ edges[i.val + 1]'hi1_L := by
              intro hEqE
              have hIdx : i.val = i.val + 1 := (hNodupE.getElem_inj_iff).mp hEqE
              omega
            have hInter : segment ℝ (verts[i.val]'hv0) (verts[i.val + 1]'hv1) ∩
                segment ℝ (verts[i.val + 1]'hv1) (verts[i.val + 2]'hv2) =
                ({verts[i.val]'hv0, verts[i.val + 1]'hv1} : Set (ℝ × ℝ)) ∩
                  {verts[i.val + 1]'hv1, verts[i.val + 2]'hv2} := by
              rw [(hSegEqAt i.val hi0_L hv0 hv1).1,
                  (hSegEqAt (i.val + 1) hi1_L hv1 hv2).1,
                  (hVal.2.2.1 (edges[i.val]'hi0_L) (edges[i.val + 1]'hi1_L) hNeE).2.2,
                  ← (hSegEqAt i.val hi0_L hv0 hv1).2.2,
                  ← (hSegEqAt (i.val + 1) hi1_L hv1 hv2).2.2]
            change p ∈ segment ℝ (verts[i.val]'hv0) (verts[i.val + 1]'hv1) ∩
                segment ℝ (verts[i.val + 1]'hv1) (verts[i.val + 2]'hv2) at hp
            rw [hInter] at hp
            rcases hp with ⟨hA, hB⟩
            rcases hA with hEq0 | hEq1
            · rcases hB with hEq1' | hEq2
              · exact hEq1'
              · exfalso
                have hIdx : i.val = i.val + 2 :=
                  (hNodupV.getElem_inj_iff).mp (hEq0.symm.trans hEq2)
                omega
            · exact hEq1
          · intro i j hij hij1 hji1
            rw [Set.disjoint_left]
            intro p hp_i hp_j
            have hiL : i.val < L := by omega
            have hjL : j.val < L := by omega
            have hi0 : i.val < verts.length := by omega
            have hi1 : i.val + 1 < verts.length := by omega
            have hj0 : j.val < verts.length := by omega
            have hj1 : j.val + 1 < verts.length := by omega
            have hNeE : edges[i.val]'hiL ≠ edges[j.val]'hjL := by
              intro hEqE
              exact hij ((hNodupE.getElem_inj_iff).mp hEqE)
            have hp_inter : p ∈ segment ℝ (segs[edges[i.val]'hiL]).1 (segs[edges[i.val]'hiL]).2 ∩
                segment ℝ (segs[edges[j.val]'hjL]).1 (segs[edges[j.val]'hjL]).2 := by
              exact ⟨(hSegEqAt i.val hiL hi0 hi1).1 ▸ hp_i,
                     (hSegEqAt j.val hjL hj0 hj1).1 ▸ hp_j⟩
            rw [(hVal.2.2.1 (edges[i.val]'hiL) (edges[j.val]'hjL) hNeE).2.2,
                ← (hSegEqAt i.val hiL hi0 hi1).2.2,
                ← (hSegEqAt j.val hjL hj0 hj1).2.2] at hp_inter
            rcases hp_inter with ⟨hEqA | hEqA, hEqB | hEqB⟩
            · exact hij ((hNodupV.getElem_inj_iff).mp (hEqA.symm.trans hEqB))
            · have : i.val = j.val + 1 := (hNodupV.getElem_inj_iff).mp (hEqA.symm.trans hEqB)
              omega
            · have : i.val + 1 = j.val := (hNodupV.getElem_inj_iff).mp (hEqA.symm.trans hEqB)
              omega
            · have : i.val + 1 = j.val + 1 := (hNodupV.getElem_inj_iff).mp (hEqA.symm.trans hEqB)
              omega
          · rw [hArcUnion]
            intro p hp
            simp only [Set.mem_iUnion] at hp
            obtain ⟨k, _, hp_seg⟩ := hp
            have hk_s := hVal.1 (segs[k]) (hSegMem k)
            exact hSqConv.segment_subset hk_s.2.1 hk_s.2.2 hp_seg
          · intro p hp
            have h0_v : 0 < verts.length := by omega
            constructor
            · intro hp_max
              simp only [polyArcSet2D, Set.mem_iUnion] at hp
              obtain ⟨i, hp_seg⟩ := hp
              have hiL : i.val < L := by omega
              have hi0 : i.val < verts.length := by omega
              have hi1 : i.val + 1 < verts.length := by omega
              change p ∈ segment ℝ (verts[i.val]'hi0) (verts[i.val + 1]'hi1) at hp_seg
              rw [← insert_endpoints_openSegment ℝ (verts[i.val]'hi0) (verts[i.val + 1]'hi1)] at hp_seg
              refine ⟨h0_v, ?_⟩
              rcases hp_seg with rfl | rfl | hp_open
              · by_cases hi_zero : i.val = 0
                · left
                  congr 1
                · exfalso
                  have hlt := hIntW i.val (by omega) hiL hi0
                  linarith
              · by_cases hi1_eq : i.val + 1 = L
                · right
                  congr 1
                  omega
                · exfalso
                  have hlt := hIntW (i.val + 1) (by omega) (by omega) hi1
                  linarith
              · exfalso
                rw [(hSegEqAt i.val hiL hi0 hi1).2.1] at hp_open
                have hlt := (hVal.2.2.2.1 (segs[edges[i.val]'hiL]) (hSegMem _)).1 p hp_open
                linarith
            · rintro ⟨h0', hp_end | hp_end⟩
              · rw [hp_end, hV0 h0']
                exact hb₀_max
              · rw [hp_end]
                have hLastEq : verts[verts.length - 1]'(Nat.sub_lt h0' Nat.zero_lt_one) = v_L := by
                  dsimp only [v_L]
                  congr 1
                  omega
                rw [hLastEq]
                exact hvL_bdry
        exact ⟨verts, used, hProper, hArcUnion, hSat⟩
    exact hWalkRec (segs.length - [e₀].length) [b₀, v₁] [e₀] rfl hInitWalk

  have hExtractCycle : ∀ {S_cur : Set (ℝ × ℝ)} {segs : List ((ℝ × ℝ) × (ℝ × ℝ))},
      IsValidDoubleSegGraph tris₀ planes_til Ψ S_cur segs →
      segs ≠ [] →
      (∀ v : ℝ × ℝ, (∃ s ∈ segs, v = s.1 ∨ v = s.2) → max (|v.1|) (|v.2|) < 1) →
      ∃ (C : List (ℝ × ℝ)) (used : Finset (Fin segs.length)),
        IsSimplePoly2D C ∧ C.Nodup ∧
        polyEdgeSet2D C ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
        (∀ i : Fin C.length,
          (∃ T ∈ tris₀, ∀ α ∈ Set.Ioo (0 : ℝ) 1,
            (1 - α) • (C[i.val]'i.isLt) +
              α • (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
              interior (triHull2D T)) ∧
          (∀ p ∈ planes_til, p.1 ≠ 0 →
            ¬ ∀ α ∈ Set.Ioo (0 : ℝ) 1,
              inner ℝ p.1 (Ψ (mkCubePt
                ((1 - α) • (C[i.val]'i.isLt) +
                  α • (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) 0)) =
                p.2)) ∧
        polyEdgeSet2D C = (⋃ i ∈ used, segment ℝ (segs[i]).1 (segs[i]).2) ∧
        IsSaturatedSegCut segs {v : ℝ × ℝ | v ∈ C} used := by
    intro S_cur segs hVal hNe hAllInt
    let e₀ : Fin segs.length := ⟨0, List.length_pos_of_ne_nil hNe⟩
    let v₀ : ℝ × ℝ := (segs[e₀]).1
    let v₁ : ℝ × ℝ := segOtherEnd (segs[e₀]) v₀
    have hs₀_ne : (segs[e₀]).1 ≠ (segs[e₀]).2 := (hVal.1 _ (hSegMem e₀)).1
    have hv₁_ne : v₁ ≠ v₀ := (hOtherProps (segs[e₀]) v₀ hs₀_ne (Or.inl rfl)).2.1
    have hInitWalk : IsOpenWalk segs v₀ [v₀, v₁] [e₀] := by
      refine ⟨rfl, le_rfl, fun _ => rfl, ?_, List.nodup_singleton e₀, ?_, ?_⟩
      · simp [hv₁_ne.symm]
      · intro r hr _ _
        simp at hr
        subst hr
        exact ⟨Or.inl rfl, rfl⟩
      · intro r hr_pos hr_lt
        simp at hr_lt
        omega
    have hWalkRec : ∀ d : ℕ,
        ∀ (verts : List (ℝ × ℝ)) (edges : List (Fin segs.length)),
          segs.length - edges.length = d →
          IsOpenWalk segs v₀ verts edges →
          ∃ (C : List (ℝ × ℝ)) (used : Finset (Fin segs.length)),
            IsSimplePoly2D C ∧ C.Nodup ∧
            polyEdgeSet2D C ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
            (∀ i : Fin C.length,
              (∃ T ∈ tris₀, ∀ α ∈ Set.Ioo (0 : ℝ) 1,
                (1 - α) • (C[i.val]'i.isLt) +
                  α • (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
                  interior (triHull2D T)) ∧
              (∀ p ∈ planes_til, p.1 ≠ 0 →
                ¬ ∀ α ∈ Set.Ioo (0 : ℝ) 1,
                  inner ℝ p.1 (Ψ (mkCubePt
                    ((1 - α) • (C[i.val]'i.isLt) +
                      α • (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) 0)) =
                    p.2)) ∧
            polyEdgeSet2D C = (⋃ i ∈ used, segment ℝ (segs[i]).1 (segs[i]).2) ∧
            IsSaturatedSegCut segs {v : ℝ × ℝ | v ∈ C} used := by
      intro d
      refine Nat.strongRecOn d ?_
      intro d ih verts edges hd hWalk
      let L : ℕ := edges.length
      have hLen : verts.length = L + 1 := hWalk.1
      have hPosL : 1 ≤ L := hWalk.2.1
      have hL_lt : L < verts.length := by omega
      have hm1_lt : L - 1 < edges.length := by omega
      have hm1_v : L - 1 < verts.length := by omega
      have hm1_v1 : (L - 1) + 1 < verts.length := by omega
      have hLastW := hWalk.2.2.2.2.2.1 (L - 1) hm1_lt hm1_v hm1_v1
      have hs_last_ne : (segs[edges[L - 1]'hm1_lt]).1 ≠ (segs[edges[L - 1]'hm1_lt]).2 :=
        (hVal.1 _ (hSegMem (edges[L - 1]'hm1_lt))).1
      have hInt_vL : ∀ hL' : edges.length < verts.length,
          max (|(verts[edges.length]'hL').1|) (|(verts[edges.length]'hL').2|) < 1 := by
        intro hL'
        have hvL_eq : verts[edges.length]'hL' =
            segOtherEnd (segs[edges[L - 1]'hm1_lt]) (verts[L - 1]'hm1_v) := by
          have htmp := hLastW.2
          convert htmp using 2
          omega
        have hInc_vL : segIncAt (segs[edges[L - 1]'hm1_lt]) (verts[edges.length]'hL') := by
          rw [hvL_eq]
          exact (hOtherProps _ _ hs_last_ne hLastW.1).2.2.1
        exact hAllInt _ ⟨segs[edges[L - 1]'hm1_lt], hSegMem _, hInc_vL⟩
      obtain ⟨e_next, v_next, hNe_last, hNextIncEq, he_not_mem, hNodupAll, hLenBound, _, hNextWalk⟩ :=
        hExtendOpenWalk hVal v₀ verts edges hWalk hInt_vL
      by_cases hv_close : v_next = v₀
      · rcases hWalk with ⟨_, _, hV0, hNodupV, _, hStepW, _⟩
        let M : ℕ := verts.length
        let allEdges : List (Fin segs.length) := edges ++ [e_next]
        let used : Finset (Fin segs.length) := allEdges.toFinset
        have hM_eq : M = L + 1 := hLen
        have hAllLen : allEdges.length = M := by simp [allEdges, M, L, hLen]
        have hM_ge3 : 3 ≤ M := by
          by_contra hlt3
          have hL1 : L = 1 := by omega
          have h0_e : 0 < edges.length := by omega
          have h0_v : 0 < verts.length := by omega
          have h1_v : 1 < verts.length := by omega
          let e_f : Fin segs.length := edges[0]'h0_e
          have hNe_ef : e_next ≠ e_f := by
            have hm1 := hNe_last hm1_lt
            dsimp only [e_f]
            convert hm1 using 2
            omega
          have hW0 := hStepW 0 h0_e h0_v h1_v
          have hs_f_ne : (segs[e_f]).1 ≠ (segs[e_f]).2 := (hVal.1 _ (hSegMem e_f)).1
          have hs_n_ne : (segs[e_next]).1 ≠ (segs[e_next]).2 := (hVal.1 _ (hSegMem e_next)).1
          have hPair0 := (hOtherProps (segs[e_f]) (verts[0]'h0_v) hs_f_ne hW0.1).1
          rw [show segOtherEnd (segs[e_f]) (verts[0]'h0_v) = verts[1]'h1_v from hW0.2.symm,
              hV0 h0_v] at hPair0
          have hv1_eq_vL : verts[1]'h1_v = verts[edges.length]'hL_lt := by
            congr 1
            omega
          rw [hv1_eq_vL] at hPair0
          have hNext0 := hNextIncEq hL_lt
          have hPair1 := (hOtherProps (segs[e_next]) (verts[edges.length]'hL_lt) hs_n_ne hNext0.1).1
          rw [← hNext0.2, hv_close] at hPair1
          have hCl3 := hVal.2.2.1 e_next e_f hNe_ef
          rcases hPair0 with hA | hA <;> rcases hPair1 with hB | hB
          · apply hCl3.2.1
            rw [← hB, Prod.ext_iff, ← hA]
            exact ⟨rfl, rfl⟩
          · apply hCl3.1
            have : ((segs[e_next]).2, (segs[e_next]).1) = ((segs[e_f]).2, (segs[e_f]).1) := by
              rw [← hB, Prod.ext_iff, ← hA]
              exact ⟨rfl, rfl⟩
            exact Prod.ext (Prod.ext_iff.mp this).2 (Prod.ext_iff.mp this).1
          · apply hCl3.1
            rw [← hB, Prod.ext_iff]
            have hA' := Prod.ext_iff.mp hA
            exact ⟨hA'.2, hA'.1⟩
          · apply hCl3.2.1
            have hA' := Prod.ext_iff.mp hA
            have hB' := Prod.ext_iff.mp hB
            exact Prod.ext (hB'.2.symm.trans hA'.1) (hB'.1.symm.trans hA'.2)
        have hCycMatch : ∀ i : Fin M, ∀ hiE : i.val < allEdges.length,
            let u := verts[i.val]'i.isLt
            let w := verts[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
            let s := segs[allEdges[i.val]'hiE]
            (u, w) = s ∨ (u, w) = (s.2, s.1) := by
          intro i hiE
          by_cases hiL : i.val < L
          · have hmod : (i.val + 1) % M = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            have he_eq : allEdges[i.val]'hiE = edges[i.val]'hiL := List.getElem_append_left hiL
            have hi1_v : i.val + 1 < verts.length := by omega
            have hw_eq : verts[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                verts[i.val + 1]'hi1_v := by
              congr 1
            have hWi := hStepW i.val hiL i.isLt hi1_v
            have hs_ne : (segs[edges[i.val]'hiL]).1 ≠ (segs[edges[i.val]'hiL]).2 :=
              (hVal.1 _ (hSegMem (edges[i.val]'hiL))).1
            dsimp only
            rw [congrArg (fun x : Fin segs.length => segs[x]) he_eq, hw_eq, hWi.2]
            exact (hOtherProps _ _ hs_ne hWi.1).1
          · have hi_eq : i.val = L := by omega
            have hmod : (i.val + 1) % M = 0 := by
              have : i.val + 1 = M := by omega
              rw [this, Nat.mod_self]
            have he_eq : allEdges[i.val]'hiE = e_next := by
              dsimp only [allEdges]
              rw [List.getElem_append_right (show edges.length ≤ i.val by omega)]
              have hsub : i.val - edges.length = 0 := by omega
              simp [hsub]
            have h0_v : 0 < verts.length := by omega
            have hw_eq : verts[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = v₀ := by
              rw [← hV0 h0_v]
              congr 1
            have hu_eq : verts[i.val]'i.isLt = verts[edges.length]'hL_lt := by
              congr 1
            have hNext0 := hNextIncEq hL_lt
            have hs_ne : (segs[e_next]).1 ≠ (segs[e_next]).2 := (hVal.1 _ (hSegMem e_next)).1
            dsimp only
            rw [congrArg (fun x : Fin segs.length => segs[x]) he_eq, hu_eq, hw_eq, ← hv_close, hNext0.2]
            exact (hOtherProps _ _ hs_ne hNext0.1).1
        have hCycSeg : ∀ i : Fin M, ∀ hiE : i.val < allEdges.length,
            let u := verts[i.val]'i.isLt
            let w := verts[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
            let s := segs[allEdges[i.val]'hiE]
            u ≠ w ∧
            segment ℝ u w = segment ℝ s.1 s.2 ∧
            (({u, w} : Set (ℝ × ℝ)) = {s.1, s.2}) ∧
            segIncAt s u ∧ segIncAt s w := by
          intro i hiE
          have hs_ne : (segs[allEdges[i.val]'hiE]).1 ≠ (segs[allEdges[i.val]'hiE]).2 :=
            (hVal.1 _ (hSegMem (allEdges[i.val]'hiE))).1
          rcases hCycMatch i hiE with hEq | hEq
          · obtain ⟨hu, hw⟩ := Prod.ext_iff.mp hEq
            dsimp only at hu hw ⊢
            rw [hu, hw]
            exact ⟨hs_ne, rfl, rfl, Or.inl rfl, Or.inr rfl⟩
          · obtain ⟨hu, hw⟩ := Prod.ext_iff.mp hEq
            dsimp only at hu hw ⊢
            rw [hu, hw]
            exact ⟨hs_ne.symm, segment_symm ℝ _ _, Set.pair_comm _ _, Or.inr rfl, Or.inl rfl⟩
        have hMod2 : ∀ k : ℕ, k < M → ((k + 1) % M + 1) % M = (k + 2) % M := by
          intro k hk
          by_cases hk1 : k + 1 < M
          · rw [Nat.mod_eq_of_lt hk1]
          · have hk_eq : k + 1 = M := by omega
            have hk2_eq : k + 2 = 1 + M := by omega
            rw [hk_eq, Nat.mod_self, Nat.zero_add, hk2_eq, Nat.add_mod_right]
        have hMod1_ne : ∀ k : ℕ, k < M → (k + 1) % M ≠ k := by
          intro k hk
          by_cases hk1 : k + 1 < M
          · rw [Nat.mod_eq_of_lt hk1]; omega
          · rw [show k + 1 = M by omega, Nat.mod_self]; omega
        have hMod2_ne : ∀ k : ℕ, k < M → (k + 2) % M ≠ k := by
          intro k hk
          by_cases hk2 : k + 2 < M
          · rw [Nat.mod_eq_of_lt hk2]; omega
          · by_cases hk2_eq : k + 2 = M
            · rw [hk2_eq, Nat.mod_self]; omega
            · rw [show k + 2 = 1 + M by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (show 1 < M by omega)]
              omega
        have hMod1_inj : ∀ a b : ℕ, a < M → b < M → (a + 1) % M = (b + 1) % M → a = b := by
          intro a b ha hb hEqM
          by_cases ha1 : a + 1 < M <;> by_cases hb1 : b + 1 < M
          · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hEqM; omega
          · rw [Nat.mod_eq_of_lt ha1, show b + 1 = M by omega, Nat.mod_self] at hEqM; omega
          · rw [show a + 1 = M by omega, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hEqM; omega
          · omega
        have hSimpleC : IsSimplePoly2D verts := by
          refine ⟨hM_ge3, ?_, ?_, ?_⟩
          · intro i
            exact (hCycSeg i (by omega)).1
          · intro i p hp
            let i1_val : ℕ := (i.val + 1) % M
            have hi1_lt : i1_val < M := Nat.mod_lt _ (by omega)
            let i1 : Fin M := ⟨i1_val, hi1_lt⟩
            have hiE : i.val < allEdges.length := by omega
            have hi1E : i1.val < allEdges.length := by omega
            have hNeE : allEdges[i.val]'hiE ≠ allEdges[i1.val]'hi1E := by
              intro hEqE
              exact hMod1_ne i.val i.isLt ((hNodupAll.getElem_inj_iff).mp hEqE).symm
            have hV2Eq : verts[(i1.val + 1) % M]'(Nat.mod_lt _ (by omega)) =
                verts[(i.val + 2) % M]'(Nat.mod_lt _ (by omega)) := by
              congr 1
              exact hMod2 i.val i.isLt
            have hSeg0 := hCycSeg i hiE
            have hSeg1 := hCycSeg i1 hi1E
            change p ∈ segment ℝ (verts[i.val]'i.isLt) (verts[i1.val]'hi1_lt) ∩
                segment ℝ (verts[i1.val]'hi1_lt)
                  (verts[(i.val + 2) % M]'(Nat.mod_lt _ (by omega))) at hp
            rw [← hV2Eq, hSeg0.2.1, hSeg1.2.1,
                (hVal.2.2.1 (allEdges[i.val]'hiE) (allEdges[i1.val]'hi1E) hNeE).2.2,
                ← hSeg0.2.2.1, ← hSeg1.2.2.1, hV2Eq] at hp
            rcases hp with ⟨hEqA | hEqA, hEqB | hEqB⟩
            · exact hEqB
            · exfalso
              exact hMod2_ne i.val i.isLt ((hNodupV.getElem_inj_iff).mp (hEqA.symm.trans hEqB)).symm
            · exact hEqA
            · exact hEqA
          · intro i j hij hij1 hji1
            rw [Set.disjoint_left]
            intro p hp_i hp_j
            have hiE : i.val < allEdges.length := by omega
            have hjE : j.val < allEdges.length := by omega
            have hNeE : allEdges[i.val]'hiE ≠ allEdges[j.val]'hjE := by
              intro hEqE
              exact hij ((hNodupAll.getElem_inj_iff).mp hEqE)
            have hSeg_i := hCycSeg i hiE
            have hSeg_j := hCycSeg j hjE
            have hp_inter : p ∈ segment ℝ (segs[allEdges[i.val]'hiE]).1 (segs[allEdges[i.val]'hiE]).2 ∩
                segment ℝ (segs[allEdges[j.val]'hjE]).1 (segs[allEdges[j.val]'hjE]).2 :=
              ⟨hSeg_i.2.1 ▸ hp_i, hSeg_j.2.1 ▸ hp_j⟩
            rw [(hVal.2.2.1 _ _ hNeE).2.2, ← hSeg_i.2.2.1, ← hSeg_j.2.2.1] at hp_inter
            rcases hp_inter with ⟨hEqA | hEqA, hEqB | hEqB⟩
            · exact hij ((hNodupV.getElem_inj_iff).mp (hEqA.symm.trans hEqB))
            · exact hji1 ((hNodupV.getElem_inj_iff).mp (hEqA.symm.trans hEqB)).symm
            · exact hij1 ((hNodupV.getElem_inj_iff).mp (hEqA.symm.trans hEqB))
            · exact hij (hMod1_inj i.val j.val i.isLt j.isLt
                ((hNodupV.getElem_inj_iff).mp (hEqA.symm.trans hEqB)))
        have hPolyUnion : polyEdgeSet2D verts = (⋃ k ∈ used, segment ℝ (segs[k]).1 (segs[k]).2) := by
          ext p
          simp only [polyEdgeSet2D, used, Set.mem_iUnion, List.mem_toFinset]
          constructor
          · rintro ⟨i, hp⟩
            have hiE : i.val < allEdges.length := by omega
            rw [(hCycSeg i hiE).2.1] at hp
            exact ⟨allEdges[i.val]'hiE, List.getElem_mem hiE, hp⟩
          · rintro ⟨k, hk_mem, hp⟩
            obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hk_mem
            have hrM : r < M := by omega
            refine ⟨⟨r, hrM⟩, ?_⟩
            change p ∈ segment ℝ (verts[r]'hrM)
              (verts[(r + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrM)))
            rwa [(hCycSeg ⟨r, hrM⟩ hr).2.1]
        have hSubInt : polyEdgeSet2D verts ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} := by
          rw [hPolyUnion]
          intro p hp
          simp only [Set.mem_iUnion] at hp
          obtain ⟨k, _, hp_seg⟩ := hp
          rw [← insert_endpoints_openSegment ℝ (segs[k]).1 (segs[k]).2] at hp_seg
          have hMaxLt : max (|p.1|) (|p.2|) < 1 := by
            rcases hp_seg with rfl | rfl | hp_open
            · exact hAllInt _ ⟨segs[k], hSegMem k, Or.inl rfl⟩
            · exact hAllInt _ ⟨segs[k], hSegMem k, Or.inr rfl⟩
            · exact (hVal.2.2.2.1 (segs[k]) (hSegMem k)).1 p hp_open
          exact max_lt_iff.mp hMaxLt
        have hEdgesProps : ∀ i : Fin verts.length,
            (∃ T ∈ tris₀, ∀ α ∈ Set.Ioo (0 : ℝ) 1,
              (1 - α) • (verts[i.val]'i.isLt) +
                α • (verts[(i.val + 1) % verts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
                interior (triHull2D T)) ∧
            (∀ p ∈ planes_til, p.1 ≠ 0 →
              ¬ ∀ α ∈ Set.Ioo (0 : ℝ) 1,
                inner ℝ p.1 (Ψ (mkCubePt
                  ((1 - α) • (verts[i.val]'i.isLt) +
                    α • (verts[(i.val + 1) % verts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) 0)) =
                  p.2) := by
          intro i
          have hiE : i.val < allEdges.length := by omega
          let s := segs[allEdges[i.val]'hiE]
          obtain ⟨_, ⟨T, hT_mem, hT_int⟩, hPlanes⟩ := hVal.2.2.2.1 s (hSegMem _)
          rcases hCycMatch i hiE with hEq | hEq
          · obtain ⟨hu, hw⟩ := Prod.ext_iff.mp hEq
            dsimp only at hu hw
            rw [hu, hw]
            exact ⟨⟨T, hT_mem, hT_int⟩, hPlanes⟩
          · obtain ⟨hu, hw⟩ := Prod.ext_iff.mp hEq
            dsimp only at hu hw
            rw [hu, hw]
            have hFlip : ∀ α : ℝ, (1 - α) • s.2 + α • s.1 = (1 - (1 - α)) • s.1 + (1 - α) • s.2 := by
              intro α
              rw [sub_sub_cancel, add_comm]
            refine ⟨⟨T, hT_mem, ?_⟩, ?_⟩
            · intro α hα
              rw [hFlip α]
              exact hT_int (1 - α) ⟨by linarith [hα.2], by linarith [hα.1]⟩
            · intro p hp_mem hp_ne hAllα
              apply hPlanes p hp_mem hp_ne
              intro β hβ
              have hEqβ : (1 - β) • s.1 + β • s.2 = (1 - (1 - β)) • s.2 + (1 - β) • s.1 := by
                rw [sub_sub_cancel, add_comm]
              rw [hEqβ]
              exact hAllα (1 - β) ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
        have hSat : IsSaturatedSegCut segs {v : ℝ × ℝ | v ∈ verts} used := by
          refine ⟨⟨allEdges[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem (by omega))⟩, ?_, ?_⟩
          · intro k hk
            obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hk)
            have hrM : r < M := by omega
            have hPair := (hCycSeg ⟨r, hrM⟩ hr).2.2.1
            have h1 : (segs[allEdges[r]'hr]).1 ∈
                ({verts[r]'hrM, verts[(r + 1) % M]'(Nat.mod_lt _ (by omega))} : Set (ℝ × ℝ)) := by
              rw [hPair]; exact Or.inl rfl
            have h2 : (segs[allEdges[r]'hr]).2 ∈
                ({verts[r]'hrM, verts[(r + 1) % M]'(Nat.mod_lt _ (by omega))} : Set (ℝ × ℝ)) := by
              rw [hPair]; exact Or.inr rfl
            refine ⟨?_, ?_⟩
            · rcases h1 with hEq | hEq <;> rw [hEq] <;> exact List.getElem_mem _
            · rcases h2 with hEq | hEq <;> rw [hEq] <;> exact List.getElem_mem _
          · intro j hj
            have hex : ∃ v ∈ verts, segIncAt (segs[j]) v := by
              rcases hj with h1 | h2
              · exact ⟨(segs[j]).1, h1, Or.inl rfl⟩
              · exact ⟨(segs[j]).2, h2, Or.inr rfl⟩
            obtain ⟨v, hv_mem, hj_inc⟩ := hex
            obtain ⟨r, hrM, rfl⟩ := List.mem_iff_getElem.mp hv_mem
            rw [List.mem_toFinset]
            let r_prev : ℕ := if r = 0 then M - 1 else r - 1
            have hr_prev_M : r_prev < M := by dsimp [r_prev]; split_ifs <;> omega
            have hr_prev_ne : r_prev ≠ r := by dsimp [r_prev]; split_ifs <;> omega
            have hr_prev_succ : (r_prev + 1) % M = r := by
              dsimp only [r_prev]
              split_ifs with hr0
              · rw [hr0, show M - 1 + 1 = M by omega, Nat.mod_self]
              · rw [show r - 1 + 1 = r by omega, Nat.mod_eq_of_lt hrM]
            have hrE : r < allEdges.length := by omega
            have hrpE : r_prev < allEdges.length := by omega
            have hInc_prev : segIncAt (segs[allEdges[r_prev]'hrpE]) (verts[r]'hrM) := by
              have htmp := (hCycSeg ⟨r_prev, hr_prev_M⟩ hrpE).2.2.2.2
              convert htmp using 2
              exact hr_prev_succ.symm
            have hInc_cur : segIncAt (segs[allEdges[r]'hrE]) (verts[r]'hrM) :=
              (hCycSeg ⟨r, hrM⟩ hrE).2.2.2.1
            have hNe_pc : allEdges[r]'hrE ≠ allEdges[r_prev]'hrpE := by
              intro hEqE
              exact hr_prev_ne ((hNodupAll.getElem_inj_iff).mp hEqE).symm
            have hInt_vr : max (|(verts[r]'hrM).1|) (|(verts[r]'hrM).2|) < 1 :=
              hAllInt _ ⟨segs[allEdges[r]'hrE], hSegMem _, hInc_cur⟩
            obtain ⟨e', _, _, hTwo⟩ :=
              hStep hVal (verts[r]'hrM) (allEdges[r_prev]'hrpE) hInc_prev hInt_vr
            have he'_eq : allEdges[r]'hrE = e' :=
              (hTwo (allEdges[r]'hrE) hInc_cur).resolve_left hNe_pc
            rcases hTwo j hj_inc with h1 | h2
            · exact h1 ▸ List.getElem_mem hrpE
            · exact (h2.trans he'_eq.symm) ▸ List.getElem_mem hrE
        exact ⟨verts, used, hSimpleC, hNodupV, hSubInt, hEdgesProps, hPolyUnion, hSat⟩
      · have hWalk' := hNextWalk hv_close
        have hd_lt : segs.length - (edges ++ [e_next]).length < d := by
          simp only [List.length_append, List.length_singleton]
          omega
        exact ih _ hd_lt (verts ++ [v_next]) (edges ++ [e_next]) rfl hWalk'
    exact hWalkRec (segs.length - [e₀].length) [v₀, v₁] [e₀] rfl hInitWalk

  have hCutRemoval : ∀ {S_cur V_peel : Set (ℝ × ℝ)} {segs : List ((ℝ × ℝ) × (ℝ × ℝ))}
      {used : Finset (Fin segs.length)},
      IsValidDoubleSegGraph tris₀ planes_til Ψ S_cur segs →
      IsSaturatedSegCut segs V_peel used →
      ∃ (remSegs : List ((ℝ × ℝ) × (ℝ × ℝ))) (S_rem : Set (ℝ × ℝ)),
        remSegs.length < segs.length ∧
        S_cur = (⋃ i ∈ used, segment ℝ (segs[i]).1 (segs[i]).2) ∪ S_rem ∧
        Disjoint (⋃ i ∈ used, segment ℝ (segs[i]).1 (segs[i]).2) S_rem ∧
        IsValidDoubleSegGraph tris₀ planes_til Ψ S_rem remSegs := by
    intro S_cur V_peel segs used hVal ⟨hNonempty, hSat1, hSat2⟩
    let remIdx : List (Fin segs.length) :=
      (List.finRange segs.length).filter (fun i => decide (i ∉ used))
    let remSegs : List ((ℝ × ℝ) × (ℝ × ℝ)) := remIdx.map (fun i => segs[i])
    let S_rem : Set (ℝ × ℝ) := ⋃ s ∈ remSegs, segment ℝ s.1 s.2
    have hMemRemIdx : ∀ i : Fin segs.length, i ∈ remIdx ↔ i ∉ used := by
      intro i
      simp [remIdx, List.mem_filter, List.mem_finRange]
    have hNodupRem : remIdx.Nodup :=
      List.Nodup.filter _ (List.nodup_finRange segs.length)
    have hLtLen : remSegs.length < segs.length := by
      obtain ⟨i₀, hi₀⟩ := hNonempty
      have hcard_eq : remIdx.toFinset.card = remIdx.length :=
        List.toFinset_card_of_nodup hNodupRem
      have hssub : remIdx.toFinset ⊂ (Finset.univ : Finset (Fin segs.length)) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun hEq => ?_⟩
        have hi₀_in : i₀ ∈ remIdx.toFinset := hEq ▸ Finset.mem_univ i₀
        exact ((hMemRemIdx i₀).mp (List.mem_toFinset.mp hi₀_in)) hi₀
      have hlt_card : remIdx.toFinset.card < (Finset.univ : Finset (Fin segs.length)).card :=
        Finset.card_lt_card hssub
      have hlen_map : remSegs.length = remIdx.length := List.length_map _
      have huniv : (Finset.univ : Finset (Fin segs.length)).card = segs.length :=
        Finset.card_fin segs.length
      omega
    have hSplitUnion : S_cur = (⋃ i ∈ used, segment ℝ (segs[i]).1 (segs[i]).2) ∪ S_rem := by
      rw [hVal.2.1]
      ext p
      simp only [S_rem, remSegs, Set.mem_union, Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨s, hs, hp⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
        let j : Fin segs.length := ⟨k, hk⟩
        by_cases hj : j ∈ used
        · exact Or.inl ⟨j, hj, hp⟩
        · exact Or.inr ⟨segs[j], ⟨j, (hMemRemIdx j).mpr hj, rfl⟩, hp⟩
      · rintro (⟨i, _, hp⟩ | ⟨s, ⟨j, _, rfl⟩, hp⟩)
        · exact ⟨segs[i], hSegMem i, hp⟩
        · exact ⟨segs[j], hSegMem j, hp⟩
    have hDisjCut : Disjoint (⋃ i ∈ used, segment ℝ (segs[i]).1 (segs[i]).2) S_rem := by
      rw [Set.disjoint_left]
      intro p hp_u hp_r
      simp only [Set.mem_iUnion] at hp_u
      simp only [S_rem, remSegs, Set.mem_iUnion, List.mem_map] at hp_r
      obtain ⟨i, hi_u, hp_i⟩ := hp_u
      obtain ⟨_, ⟨j, hj_rem, rfl⟩, hp_j⟩ := hp_r
      have hj_not : j ∉ used := (hMemRemIdx j).mp hj_rem
      have hij : i ≠ j := fun hEq => hj_not (hEq ▸ hi_u)
      have hp_end : p ∈ ({(segs[i]).1, (segs[i]).2} : Set (ℝ × ℝ)) ∩ {(segs[j]).1, (segs[j]).2} := by
        rw [← (hVal.2.2.1 i j hij).2.2]
        exact ⟨hp_i, hp_j⟩
      have hp_peel : p ∈ V_peel := by
        rcases hp_end.1 with rfl | rfl
        · exact (hSat1 i hi_u).1
        · exact (hSat1 i hi_u).2
      apply hj_not
      apply hSat2 j
      rcases hp_end.2 with rfl | rfl
      · exact Or.inl hp_peel
      · exact Or.inr hp_peel
    let f : Fin remSegs.length → Fin segs.length :=
      fun a => remIdx[a.val]'(by simpa [remSegs] using a.isLt)
    have hf_get : ∀ a : Fin remSegs.length, remSegs[a] = segs[f a] := by
      intro a
      change (remIdx.map (fun i => segs[i]))[a.val]'a.isLt = segs[f a]
      rw [List.getElem_map]
    have hf_inj : Function.Injective f := by
      intro a b hab
      exact Fin.ext ((hNodupRem.getElem_inj_iff).mp hab)
    have hf_not_used : ∀ a : Fin remSegs.length, f a ∉ used := by
      intro a
      exact (hMemRemIdx (f a)).mp (List.getElem_mem _)
    have hf_surj : ∀ j : Fin segs.length, j ∉ used → ∃ a : Fin remSegs.length, f a = j := by
      intro j hj
      obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp ((hMemRemIdx j).mpr hj)
      exact ⟨⟨k, by simpa [remSegs] using hk⟩, hk_eq⟩
    have hRemSub : ∀ s ∈ remSegs, s ∈ segs := by
      intro s hs
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
      exact hSegMem j
    refine ⟨remSegs, S_rem, hLtLen, hSplitUnion, hDisjCut, ?_, rfl, ?_, ?_, ?_⟩
    · intro s hs
      exact hVal.1 s (hRemSub s hs)
    · intro a b hab
      rw [hf_get a, hf_get b]
      exact hVal.2.2.1 (f a) (f b) (fun hEq => hab (hf_inj hEq))
    · intro s hs
      exact hVal.2.2.2.1 s (hRemSub s hs)
    · intro v ⟨s₀, hs₀, hv_s₀⟩
      obtain ⟨j₀, hj₀_rem, rfl⟩ := List.mem_map.mp hs₀
      have hj₀_not : j₀ ∉ used := (hMemRemIdx j₀).mp hj₀_rem
      have hv_not_peel : v ∉ V_peel := by
        intro hv_p
        apply hj₀_not
        apply hSat2 j₀
        rcases hv_s₀ with rfl | rfl
        · exact Or.inl hv_p
        · exact Or.inr hv_p
      have hInc_not_used : ∀ j : Fin segs.length, segIncAt (segs[j]) v → j ∉ used := by
        intro j hj_inc hj_u
        apply hv_not_peel
        rcases hj_inc with rfl | rfl
        · exact (hSat1 j hj_u).1
        · exact (hSat1 j hj_u).2
      have hv_ex_orig : ∃ s ∈ segs, v = s.1 ∨ v = s.2 := ⟨segs[j₀], hSegMem j₀, hv_s₀⟩
      have hCl5 := hVal.2.2.2.2 v hv_ex_orig
      refine ⟨?_, ?_⟩
      · intro hv_max1
        obtain ⟨i, hi_inc, hi_uniq⟩ := hCl5.1 hv_max1
        obtain ⟨a, ha_eq⟩ := hf_surj i (hInc_not_used i hi_inc)
        refine ⟨a, ?_, ?_⟩
        · dsimp only
          rw [hf_get a, congrArg (fun x : Fin segs.length => segs[x]) ha_eq]
          exact hi_inc
        · intro b hb_inc
          rw [hf_get b] at hb_inc
          exact hf_inj ((hi_uniq (f b) hb_inc).trans ha_eq.symm)
      · intro hv_lt1
        obtain ⟨hv1, hv2, i₁, i₂, hi12, hInc1, hInc2, hAll⟩ := hCl5.2 hv_lt1
        obtain ⟨a₁, ha₁⟩ := hf_surj i₁ (hInc_not_used i₁ hInc1)
        obtain ⟨a₂, ha₂⟩ := hf_surj i₂ (hInc_not_used i₂ hInc2)
        refine ⟨hv1, hv2, a₁, a₂, ?_, ?_, ?_, ?_⟩
        · intro hEq; exact hi12 (ha₁.symm.trans (congrArg f hEq |>.trans ha₂))
        · rw [hf_get a₁, congrArg (fun x : Fin segs.length => segs[x]) ha₁]; exact hInc1
        · rw [hf_get a₂, congrArg (fun x : Fin segs.length => segs[x]) ha₂]; exact hInc2
        · intro b hb_inc
          rw [hf_get b] at hb_inc
          rcases hAll (f b) hb_inc with h1 | h2
          · exact Or.inl (hf_inj (h1.trans ha₁.symm))
          · exact Or.inr (hf_inj (h2.trans ha₂.symm))

  have hMainInd : ∀ (n : ℕ) (S_sing : Set (ℝ × ℝ)) (rawSegs : List ((ℝ × ℝ) × (ℝ × ℝ))),
      rawSegs.length = n →
      IsValidDoubleSegGraph tris₀ planes_til Ψ S_sing rawSegs →
      ∃ rawCirs rawArcs : List (List (ℝ × ℝ)),
        (∀ C ∈ rawCirs, IsSimplePoly2D C ∧ C.Nodup ∧
          polyEdgeSet2D C ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1}) ∧
        (∀ A ∈ rawArcs, IsProperSimpleArc2D A) ∧
        List.Pairwise Disjoint ((rawCirs.map polyEdgeSet2D) ++ (rawArcs.map polyArcSet2D)) ∧
        S_sing = (⋃ C ∈ rawCirs, polyEdgeSet2D C) ∪ (⋃ A ∈ rawArcs, polyArcSet2D A) ∧
        (∀ C ∈ rawCirs, ∀ i : Fin C.length,
          (∃ T ∈ tris₀, ∀ α ∈ Set.Ioo (0 : ℝ) 1,
            (1 - α) • (C[i.val]'i.isLt) +
              α • (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
              interior (triHull2D T)) ∧
          (∀ p ∈ planes_til, p.1 ≠ 0 →
            ¬ ∀ α ∈ Set.Ioo (0 : ℝ) 1,
              inner ℝ p.1 (Ψ (mkCubePt
                ((1 - α) • (C[i.val]'i.isLt) +
                  α • (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) 0)) =
                p.2)) := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih S_sing rawSegs hn hValid
    cases rawSegs with
    | nil =>
      refine ⟨[], [], by simp, by simp, by simp, ?_, by simp⟩
      simpa using hValid.2.1
    | cons s₀ restSegs =>
      let curSegs := s₀ :: restSegs
      have hNe : curSegs ≠ [] := List.cons_ne_nil s₀ restSegs
      by_cases hBdry : ∃ b₀ : ℝ × ℝ,
          (∃ s ∈ curSegs, b₀ = s.1 ∨ b₀ = s.2) ∧ max (|b₀.1|) (|b₀.2|) = 1
      · obtain ⟨A, used, hProperA, hArcEq, hSat⟩ := hExtractArc hValid hBdry
        obtain ⟨remSegs, S_rem, hLt, hSingSplit, hDisjCut, hValidRem⟩ := hCutRemoval hValid hSat
        rw [← hArcEq] at hSingSplit hDisjCut
        obtain ⟨rawCirs', rawArcs', hCirs', hArcs', hPair', hRemEq, hCirEdges'⟩ :=
          ih remSegs.length (hn ▸ hLt) S_rem remSegs rfl hValidRem
        refine ⟨rawCirs', A :: rawArcs', hCirs', ?_, ?_, ?_, hCirEdges'⟩
        · intro B hB
          rcases List.mem_cons.mp hB with rfl | hB'
          · exact hProperA
          · exact hArcs' B hB'
        · obtain ⟨hPC, hPA, hCross⟩ := List.pairwise_append.mp hPair'
          have hSubC : ∀ X ∈ rawCirs'.map polyEdgeSet2D, X ⊆ S_rem := by
            intro X hX p hp
            obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hX
            rw [hRemEq]
            exact Or.inl (Set.mem_biUnion hC hp)
          have hSubA : ∀ Y ∈ rawArcs'.map polyArcSet2D, Y ⊆ S_rem := by
            intro Y hY p hp
            obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hY
            rw [hRemEq]
            exact Or.inr (Set.mem_biUnion hB hp)
          simp only [List.map_cons]
          refine List.pairwise_append.mpr ⟨hPC, List.pairwise_cons.mpr ⟨?_, hPA⟩, ?_⟩
          · intro Y hY
            exact hDisjCut.mono_right (hSubA Y hY)
          · intro X hX Y hY
            rcases List.mem_cons.mp hY with rfl | hY'
            · exact (hDisjCut.mono_right (hSubC X hX)).symm
            · exact hCross X hX Y hY'
        · rw [hSingSplit, hRemEq]
          ext p
          simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons]
          constructor
          · rintro (hpA | (⟨C, hC, hpC⟩ | ⟨B, hB, hpB⟩))
            · exact Or.inr ⟨A, Or.inl rfl, hpA⟩
            · exact Or.inl ⟨C, hC, hpC⟩
            · exact Or.inr ⟨B, Or.inr hB, hpB⟩
          · rintro (⟨C, hC, hpC⟩ | ⟨B, rfl | hB, hpB⟩)
            · exact Or.inr (Or.inl ⟨C, hC, hpC⟩)
            · exact Or.inl hpB
            · exact Or.inr (Or.inr ⟨B, hB, hpB⟩)
      · have hAllInt : ∀ v : ℝ × ℝ,
            (∃ s ∈ curSegs, v = s.1 ∨ v = s.2) → max (|v.1|) (|v.2|) < 1 := by
          intro v ⟨s, hs, hv⟩
          have hv_sq : v ∈ closedSquare2 1 := by
            rcases hv with rfl | rfl
            · exact (hValid.1 s hs).2.1
            · exact (hValid.1 s hs).2.2
          have hle : max (|v.1|) (|v.2|) ≤ 1 := max_le hv_sq.1 hv_sq.2
          have hne : max (|v.1|) (|v.2|) ≠ 1 := fun hEq => hBdry ⟨v, ⟨s, hs, hv⟩, hEq⟩
          exact lt_of_le_of_ne hle hne
        obtain ⟨C, used, hSimpleC, hNodupC, hSubC, hEdgesC, hPolyEq, hSat⟩ :=
          hExtractCycle hValid hNe hAllInt
        obtain ⟨remSegs, S_rem, hLt, hSingSplit, hDisjCut, hValidRem⟩ := hCutRemoval hValid hSat
        rw [← hPolyEq] at hSingSplit hDisjCut
        obtain ⟨rawCirs', rawArcs', hCirs', hArcs', hPair', hRemEq, hCirEdges'⟩ :=
          ih remSegs.length (hn ▸ hLt) S_rem remSegs rfl hValidRem
        refine ⟨C :: rawCirs', rawArcs', ?_, hArcs', ?_, ?_, ?_⟩
        · intro D hD
          rcases List.mem_cons.mp hD with rfl | hD'
          · exact ⟨hSimpleC, hNodupC, hSubC⟩
          · exact hCirs' D hD'
        · simp only [List.map_cons, List.cons_append]
          refine List.pairwise_cons.mpr ⟨?_, hPair'⟩
          intro Z hZ
          have hZ_sub : Z ⊆ S_rem := by
            intro p hp
            rw [hRemEq]
            rcases List.mem_append.mp hZ with hZC | hZA
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hZC
              exact Or.inl (Set.mem_biUnion hD hp)
            · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hZA
              exact Or.inr (Set.mem_biUnion hB hp)
          exact hDisjCut.mono_right hZ_sub
        · rw [hSingSplit, hRemEq]
          ext p
          simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons]
          constructor
          · rintro (hpC | (⟨D, hD, hpD⟩ | ⟨B, hB, hpB⟩))
            · exact Or.inl ⟨C, Or.inl rfl, hpC⟩
            · exact Or.inl ⟨D, Or.inr hD, hpD⟩
            · exact Or.inr ⟨B, hB, hpB⟩
          · rintro (⟨D, rfl | hD, hpD⟩ | ⟨B, hB, hpB⟩)
            · exact Or.inl hpD
            · exact Or.inr (Or.inl ⟨D, hD, hpD⟩)
            · exact Or.inr (Or.inr ⟨B, hB, hpB⟩)
        · intro D hD
          rcases List.mem_cons.mp hD with rfl | hD'
          · exact hEdgesC
          · exact hCirEdges' D hD'

  intro S_sing rawSegs hValid
  exact hMainInd rawSegs.length S_sing rawSegs rfl hValid


theorem equivariant_crossed_grid_general_position : ∀ (d₀ : ℝ) (D_til : Set R3) (Θ : R3 → R3)
      (deckPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)))
      (planes_til : List (R3 × ℝ)),
      IsValidDeckInvolutionData d₀ D_til Θ deckPieces →
      ∃ (tris₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Ψ : R3 → R3)
        (rawCirs rawArcs : List (List (ℝ × ℝ))),
        IsPerturbedBicollarDisk d₀ D_til Θ planes_til tris₀ Ψ rawCirs rawArcs :=
by
  intro d₀ D_til Θ deckPieces planes_til hDeck
  have hd₀_pos : 0 < d₀ := hDeck.1
  have hd₀_lt : d₀ < 1 / 2 := hDeck.2.1
  let m_gp : ℕ := Nat.ceil (8 / d₀) + 2
  let ε_bic : ℝ := d₀ / 4
  let ρ_gp : ℝ := min ((1 / (m_gp : ℝ)) / 16) (ε_bic / 4)
  have hm_ge2 : 2 ≤ m_gp := Nat.le_add_left 2 (Nat.ceil (8 / d₀))
  have hm_pos_nat : 0 < m_gp := by omega
  have hm_pos : (0 : ℝ) < (m_gp : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  have hceil : 8 / d₀ ≤ (Nat.ceil (8 / d₀) : ℝ) := Nat.le_ceil (8 / d₀)
  have hm_gt : 8 / d₀ < (m_gp : ℝ) := by
    have hcast : (m_gp : ℝ) = (Nat.ceil (8 / d₀) : ℝ) + 2 := by
      dsimp only [m_gp]
      push_cast
      ring
    linarith
  have h8_lt : 8 < (m_gp : ℝ) * d₀ := (div_lt_iff₀ hd₀_pos).mp hm_gt
  have hmesh_lt : 2 / (m_gp : ℝ) < d₀ / 4 := by
    rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hε_pos : 0 < ε_bic := by
    dsimp only [ε_bic]
    linarith
  have hε_le : ε_bic ≤ d₀ / 4 := le_rfl
  have hε_lt : ε_bic < 1 / 8 := by
    dsimp only [ε_bic]
    linarith
  have hρ_pos : 0 < ρ_gp := by
    dsimp only [ρ_gp]
    refine lt_min ?_ (by linarith)
    positivity
  have hρ_le1 : ρ_gp ≤ (1 / (m_gp : ℝ)) / 16 := min_le_left _ _
  have hρ_le2 : ρ_gp ≤ ε_bic / 4 := min_le_right _ _
  obtain ⟨cleanPieces, deckPlanes, richPlanes, hClean⟩ :=
    deck_chamber_refinement_and_local_germs d₀ D_til Θ deckPieces planes_til hDeck
  have hClean' := hClean
  rcases hClean' with ⟨_, _, _, _, _, _, _, _, _, hNz_rich, hCleanPieces, _⟩
  have hBij_clean : ∀ P ∈ cleanPieces, Function.Bijective P.2 :=
    fun P hP => (hCleanPieces P hP).2.2.2.1
  obtain ⟨gv, cv, hBox, hGP⟩ :=
    moment_curve_crossed_grid_vertices m_gp ρ_gp cleanPieces richPlanes
      hm_ge2 hρ_pos hρ_le1 hBij_clean hNz_rich
  have hCore : IsCrossedGridBicollarCore m_gp ε_bic gv cv :=
    crossed_grid_mesh_and_bicollar_contraction m_gp ε_bic ρ_gp gv cv
      hm_ge2 hε_pos hε_lt hρ_pos hρ_le1 hρ_le2 hBox
  obtain ⟨rawSegs, hSegGraph⟩ :=
    transverse_double_locus_segment_graph d₀ D_til Θ planes_til cleanPieces deckPlanes richPlanes
      m_gp ε_bic ρ_gp gv cv hm_ge2 hmesh_lt hε_pos hε_le hρ_pos hρ_le1 hρ_le2
      hClean hBox hGP hCore
  let tris₀ := crossedGridTris m_gp
  let Ψ := crossedGridBicollar m_gp ε_bic gv cv
  let S_sing : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧
      ∃ q ∈ closedSquare2 1, q ≠ p ∧
        Ψ (mkCubePt p 0) ∈ D_til ∧ Θ (Ψ (mkCubePt p 0)) = Ψ (mkCubePt q 0)}
  obtain ⟨rawCirs, rawArcs, hCirs, hArcs, hDisj, hSingEq, hCirEdges⟩ :=
    degree_two_segment_graph_decomposition tris₀ planes_til Ψ S_sing rawSegs hSegGraph
  rcases hCore with ⟨hSqTri, _, _, hContΨ, hMapsΨ, hAffΨ, hLipΨ, hSideΨ, hSlabΨ⟩
  exact ⟨tris₀, Ψ, rawCirs, rawArcs,
    hSqTri, hContΨ, hMapsΨ, hAffΨ, hLipΨ, hSideΨ, hSlabΨ,
    hCirs, hArcs, hDisj, hSingEq, hCirEdges⟩


theorem zh_perturbed_prism_partition_and_rim_homotopy : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (V V_tilde : ZHLoopMan3 N_base)
      (p_cov : Fin V_tilde.n → Fin V.n)
      (τ_cov : Fin V_tilde.n → Fin V_tilde.n)
      (cells_til : List PolyCell3)
      (B_til : R3 → (Fin V_tilde.n → ℝ))
      (d₀ : ℝ) (D_til : Set R3) (Θ : R3 → R3)
      (deckPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)))
      (tris₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Ψ : R3 → R3)
      (rawCirs rawArcs : List (List (ℝ × ℝ))),
      IsValidZHLoopMan3 M_carr M_bdry V_tilde →
      ContinuousOn B_til (closedCube3 1) →
      Set.InjOn B_til (closedCube3 1) →
      Set.MapsTo B_til (closedCube3 1) V_tilde.carrier →
      IsPolyCellPartition (closedCube3 1) cells_til →
      (∀ H ∈ cells_til,
        (∃ A : R3 →ᵃ[ℝ] (Fin V_tilde.n → ℝ), Set.EqOn B_til A (polyCellSet H)) ∧
        (∃ t ∈ V_tilde.tets, B_til '' (polyCellSet H) ⊆ simplexCarrier V_tilde.n (tetFinset t))) →
      (∀ x ∈ closedCube3 1, B_til x ∈ V_tilde.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1) →
      (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
        B_til x ∉ V_tilde.newBdryCarrier ∧ V_tilde.baseMap (B_til x) ∈ O_B) →
      ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_bdry)
        (fun t => V_tilde.baseMap (B_til (zhSqRim t))) →
      Set.MapsTo (pushBary p_cov) V_tilde.carrier V.carrier →
      (∀ z : Fin V_tilde.n → ℝ, V.baseMap (pushBary p_cov z) = V_tilde.baseMap z) →
      (∀ z₁ ∈ V_tilde.carrier, ∀ z₂ ∈ V_tilde.carrier,
        pushBary p_cov z₁ = pushBary p_cov z₂ ↔ (z₁ = z₂ ∨ z₂ = pushBary τ_cov z₁)) →
      (∀ z ∈ V_tilde.carrier,
        (pushBary p_cov z ∈ V.bdryCarrier ↔ z ∈ V_tilde.bdryCarrier) ∧
        (pushBary p_cov z ∈ V.newBdryCarrier ↔ z ∈ V_tilde.newBdryCarrier)) →
      (∀ t_til ∈ V_tilde.tets, ∃ t_V ∈ V.tets,
        (pushBary p_cov) '' (simplexCarrier V_tilde.n (tetFinset t_til)) ⊆
          simplexCarrier V.n (tetFinset t_V)) →
      IsValidDeckInvolutionData d₀ D_til Θ deckPieces →
      (∀ x ∈ closedCube3 1, x ∈ D_til ↔ pushBary τ_cov (B_til x) ∈ B_til '' closedCube3 1) →
      (∀ x ∈ D_til, B_til (Θ x) = pushBary τ_cov (B_til x)) →
      IsPerturbedBicollarDisk d₀ D_til Θ cells_til.flatten tris₀ Ψ rawCirs rawArcs →
      ∃ (F₀ : R3 → (Fin V.n → ℝ)) (cells_F₀ : List PolyCell3),
        ContinuousOn F₀ (closedCube3 1) ∧
        Set.MapsTo F₀ (closedCube3 1) V.carrier ∧
        IsPolyCellPartition (closedCube3 1) cells_F₀ ∧
        (∀ H ∈ cells_F₀,
          (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F₀ A (polyCellSet H)) ∧
          (∃ t ∈ V.tets, F₀ '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset t))) ∧
        (∀ x ∈ closedCube3 1, F₀ x ∈ V.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1) ∧
        (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
          F₀ x ∉ V.newBdryCarrier ∧ V.baseMap (F₀ x) ∈ O_B) ∧
        ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_bdry)
          (fun t => V.baseMap (F₀ (mkCubePt (sqPerimParam 1 (8 * t)) 0))) ∧
        (∃ r_loc : ℝ, 0 < r_loc ∧
          (∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1, ‖x₁ - x₂‖ < r_loc → F₀ x₁ = F₀ x₂ → x₁ = x₂) ∧
          (∀ p ∈ diskSingSet F₀, ∀ q ∈ closedSquare2 1, q ≠ p →
            F₀ (mkCubePt p 0) = F₀ (mkCubePt q 0) →
            2 * r_loc ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ ∧
            ∀ r₁ : ℝ, 0 < r₁ →
              ∃ δ : ℝ, 0 < δ ∧ ∀ q' ∈ closedSquare2 1, ∀ s : ℝ,
                |s| ≤ 1 → ‖mkCubePt q' s - mkCubePt q 0‖ < δ →
                ∃ x₁ ∈ closedCube3 1, ‖x₁ - mkCubePt p 0‖ < r₁ ∧ F₀ (mkCubePt q' s) = F₀ x₁)) ∧
        (∀ p₁ ∈ closedSquare2 1, ∀ p₂ ∈ closedSquare2 1, ∀ p₃ ∈ closedSquare2 1,
          F₀ (mkCubePt p₁ 0) = F₀ (mkCubePt p₂ 0) →
          F₀ (mkCubePt p₁ 0) = F₀ (mkCubePt p₃ 0) →
          (p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃)) ∧
        diskSingSet F₀ = (⋃ C ∈ rawCirs, polyEdgeSet2D C) ∪ (⋃ A ∈ rawArcs, polyArcSet2D A) ∧
        (∀ C ∈ rawCirs, ∀ i : Fin C.length,
          ∃ S_bad : Finset ℝ, ∀ α ∈ Set.Ioo (0 : ℝ) 1, α ∉ S_bad →
            ∃ H ∈ cells_F₀,
              mkCubePt ((1 - α) • (C[i.val]'i.isLt) +
                α • (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) 0 ∈
                interior (polyCellSet H)) :=
by
  classical
  intro N_base M_carr M_bdry O_B V V_tilde p_cov τ_cov cells_til B_til
    d₀ D_til Θ deckPieces tris₀ Ψ rawCirs rawArcs
    hValid_til hCont_B hInj_B hMaps_B hPart_B hAff_B hProp_B hRim_B hEss_B
    hMaps_p hBase_p hFiber2 hBdryRefl hSimp_p hDeck hMem_D hEq_Θ hPert
  rcases hValid_til with ⟨_, _, _, _, _, _, _, _, _, _, _, hOldBdry_til⟩
  rcases hDeck with ⟨hd₀_pos, _, _, hD_sub_cube, _, _, _, hMaps_Θ, hSep_Θ, _, hOpen_Θ⟩
  rcases hPert with ⟨hTri0, hCont_Ψ, hMaps_Ψ_half, hAff_Ψ, hLip_Ψ_ex, hSides_Ψ,
    hSlab_Ψ_ex, _, _, _, hSing_Ψ, hCir_Ψ⟩
  have hMaps_Ψ : Set.MapsTo Ψ (closedCube3 1) (closedCube3 1) :=
    fun _ hx => (hMaps_Ψ_half hx).1

  
  let L_p : (Fin V_tilde.n → ℝ) →ₗ[ℝ] (Fin V.n → ℝ) :=
    { toFun := pushBary p_cov
      map_add' := fun x y => by
        ext j
        simp only [pushBary, Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext j
        simp only [pushBary, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum] }
  let L_base_til : (Fin V_tilde.n → ℝ) →ₗ[ℝ] (Fin N_base → ℝ) :=
    { toFun := V_tilde.baseMap
      map_add' := fun x y => by
        ext j
        simp only [ZHLoopMan3.baseMap, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext j
        simp only [ZHLoopMan3.baseMap, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
          RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  let F₀ : R3 → (Fin V.n → ℝ) := fun x => pushBary p_cov (B_til (Ψ x))
  let G : R3 → (Fin N_base → ℝ) := fun y => V_tilde.baseMap (B_til y)

  have hCont_F₀ : ContinuousOn F₀ (closedCube3 1) :=
    L_p.continuous_of_finiteDimensional.comp_continuousOn (hCont_B.comp hCont_Ψ hMaps_Ψ)
  have hCont_G : ContinuousOn G (closedCube3 1) :=
    L_base_til.continuous_of_finiteDimensional.comp_continuousOn hCont_B
  have hMaps_F₀ : Set.MapsTo F₀ (closedCube3 1) V.carrier :=
    hMaps_p.comp (hMaps_B.comp hMaps_Ψ)
  have hProp_F₀ : ∀ x ∈ closedCube3 1, F₀ x ∈ V.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1 := by
    intro x hx
    have hΨx : Ψ x ∈ closedCube3 1 := hMaps_Ψ hx
    have hBx : B_til (Ψ x) ∈ V_tilde.carrier := hMaps_B hΨx
    exact ((hBdryRefl (B_til (Ψ x)) hBx).1.trans (hProp_B (Ψ x) hΨx)).trans
      (hSides_Ψ x hx).2.2.2.2
  have hRim_F₀ : ∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
      F₀ x ∉ V.newBdryCarrier ∧ V.baseMap (F₀ x) ∈ O_B := by
    intro x hx hmax
    have hΨx : Ψ x ∈ closedCube3 1 := hMaps_Ψ hx
    have hBx : B_til (Ψ x) ∈ V_tilde.carrier := hMaps_B hΨx
    have hmaxΨ : max (|Ψ x 0|) (|Ψ x 1|) = 1 := (hSides_Ψ x hx).2.2.2.2.mpr hmax
    obtain ⟨hNotNew_til, hOB_til⟩ := hRim_B (Ψ x) hΨx hmaxΨ
    refine ⟨fun hNew => hNotNew_til ((hBdryRefl (B_til (Ψ x)) hBx).2.mp hNew), ?_⟩
    dsimp only [F₀]
    rwa [hBase_p (B_til (Ψ x))]
  have hG_bdry : ∀ y ∈ closedCube3 1, max (|y 0|) (|y 1|) = 1 → G y ∈ O_B ∩ M_bdry := by
    intro y hy hmax
    obtain ⟨f, hf_bdry, hy_f⟩ := (hProp_B y hy).mpr hmax
    obtain ⟨hNotNew, hInOB⟩ := hRim_B y hy hmax
    have hf_old : f ∈ V_tilde.oldBdry := by
      by_contra hf_not_old
      exact hNotNew ⟨f, hf_bdry, hf_not_old, hy_f⟩
    exact ⟨hInOB, (hOldBdry_til f hf_old).2 (Set.mem_image_of_mem V_tilde.baseMap hy_f)⟩

  
  have hInnerR3 : ∀ w x : R3, inner ℝ w x = w 0 * x 0 + w 1 * x 1 + w 2 * x 2 := by
    intro w x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hAffAdd : ∀ (A : R3 →ᵃ[ℝ] R3) (x₀ v : R3), A (x₀ + v) = A x₀ + A.linear v := by
    intro A x₀ v
    have hv : x₀ + v = v +ᵥ x₀ := by rw [vadd_eq_add, add_comm]
    rw [hv, AffineMap.map_vadd, vadd_eq_add, add_comm]
  have hPolyClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
  have hHalfSpaceInt : ∀ (w : R3) (r : ℝ), w ≠ 0 →
      interior {x : R3 | inner ℝ w x ≤ r} = {x : R3 | inner ℝ w x < r} := by
    intro w r hw
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      change inner ℝ w x < r
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
      have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let t : ℝ := ε / (2 * ‖w‖)
      have ht_pos : 0 < t := div_pos hε (mul_pos two_pos hnorm)
      have hmem : x + t • w ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hcalc : t * ‖w‖ = ε / 2 := by
          dsimp [t]; field_simp [ne_of_gt hnorm]
        linarith
      have hle : inner ℝ w (x + t • w) ≤ r := hball hmem
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
      have hpos_term : 0 < t * ‖w‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hnorm)
      linarith
    · exact interior_maximal (fun y (hy : inner ℝ w y < r) => show inner ℝ w y ≤ r from le_of_lt hy)
        (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
  have hPolyInt : ∀ H : PolyCell3, (∀ p ∈ H, p.1 ≠ 0) →
      interior (polyCellSet H) = {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} := by
    intro H hNz
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq, interior_univ]
      ext x; simp
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x; simp [polyCellSet]
      rw [hEq, interior_inter, hHalfSpaceInt p.1 p.2 (hNz p List.mem_cons_self),
        ih (fun q hq => hNz q (List.mem_cons_of_mem p hq))]
      ext x; simp
  have hPolyClosInt : ∀ H : PolyCell3, (∀ p ∈ H, p.1 ≠ 0) → (interior (polyCellSet H)).Nonempty →
      polyCellSet H ⊆ closure (interior (polyCellSet H)) := by
    intro H hNz ⟨x₀, hx₀⟩ x hx
    rw [hPolyInt H hNz] at hx₀
    rw [Metric.mem_closure_iff]
    intro ε hε
    let D : ℝ := ‖x₀ - x‖ + 1
    have hD_pos : 0 < D := by dsimp [D]; linarith [norm_nonneg (x₀ - x)]
    let t : ℝ := min (1 / 2) (ε / (2 * D))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (mul_pos two_pos hD_pos))
    have ht_le1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    have h1t_nonneg : 0 ≤ 1 - t := by linarith
    refine ⟨(1 - t) • x + t • x₀, ?_, ?_⟩
    · rw [hPolyInt H hNz]
      intro p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have h1 : (1 - t) * inner ℝ p.1 x ≤ (1 - t) * p.2 :=
        mul_le_mul_of_nonneg_left (hx p hp) h1t_nonneg
      have h2 : t * inner ℝ p.1 x₀ < t * p.2 :=
        mul_lt_mul_of_pos_left (hx₀ p hp) ht_pos
      linarith
    · rw [dist_comm, dist_eq_norm]
      have hsub : (1 - t) • x + t • x₀ - x = t • (x₀ - x) := by module
      rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      have ht_bound : t ≤ ε / (2 * D) := min_le_right _ _
      have hmul1 : t * ‖x₀ - x‖ ≤ (ε / (2 * D)) * ‖x₀ - x‖ :=
        mul_le_mul_of_nonneg_right ht_bound (norm_nonneg _)
      have hmul2 : (ε / (2 * D)) * ‖x₀ - x‖ < (ε / (2 * D)) * D :=
        mul_lt_mul_of_pos_left (by dsimp [D]; linarith) (div_pos hε (mul_pos two_pos hD_pos))
      have hcancel : (ε / (2 * D)) * D = ε / 2 := by field_simp [ne_of_gt hD_pos]
      linarith
  let nzFilter : PolyCell3 → PolyCell3 := fun H => H.filter (fun p => decide (p.1 ≠ 0))
  have hNzMem : ∀ (H : PolyCell3) (p : R3 × ℝ), p ∈ nzFilter H → p ∈ H :=
    fun _ _ hp => List.mem_of_mem_filter hp
  have hNzNe : ∀ (H : PolyCell3) (p : R3 × ℝ), p ∈ nzFilter H → p.1 ≠ 0 :=
    fun _ _ hp => of_decide_eq_true (List.mem_filter.mp hp).2
  have hNzSet : ∀ H : PolyCell3, (polyCellSet H).Nonempty →
      polyCellSet (nzFilter H) = polyCellSet H := by
    intro H ⟨x₀, hx₀⟩
    ext x
    constructor
    · intro hx p hp
      by_cases hpz : p.1 = 0
      · have h0le : inner ℝ p.1 x₀ ≤ p.2 := hx₀ p hp
        rw [hpz, inner_zero_left] at h0le ⊢
        exact h0le
      · exact hx p (List.mem_filter.mpr ⟨hp, decide_eq_true hpz⟩)
    · exact fun hx p hp => hx p (hNzMem H p hp)

  
  have hStepPrism : ∃ prismCell : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → PolyCell3,
      ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        (∀ p ∈ prismCell T, p.1 ≠ 0) ∧
        polyCellSet (prismCell T) = {x : R3 | (x 0, x 1) ∈ triHull2D T ∧ |x 2| ≤ 1} ∧
        interior (polyCellSet (prismCell T)) =
          {x : R3 | (x 0, x 1) ∈ interior (triHull2D T) ∧ |x 2| < 1} ∧
        (interior (polyCellSet (prismCell T))).Nonempty := by
    let prismCell : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → PolyCell3 := fun T =>
      let a := T.1; let b := T.2.1; let c := T.2.2
      [(BraidClosure.mkR3 (b.2 - a.2) (-(b.1 - a.1)) 0, a.1 * (b.2 - a.2) - a.2 * (b.1 - a.1)),
       (BraidClosure.mkR3 (c.2 - b.2) (-(c.1 - b.1)) 0, b.1 * (c.2 - b.2) - b.2 * (c.1 - b.1)),
       (BraidClosure.mkR3 (a.2 - c.2) (-(a.1 - c.1)) 0, c.1 * (a.2 - c.2) - c.2 * (a.1 - c.1)),
       (BraidClosure.mkR3 0 0 1, 1),
       (BraidClosure.mkR3 0 0 (-1), 1)]
    refine ⟨prismCell, ?_⟩
    rintro ⟨a, b, c⟩ hDet
    set D : ℝ := det2D (b - a) (c - a)
    have hD_ne : D ≠ 0 := ne_of_gt hDet
    let lam1 : ℝ × ℝ → ℝ := fun q => det2D (q - a) (c - a) / D
    let lam2 : ℝ × ℝ → ℝ := fun q => det2D (b - a) (q - a) / D
    let lam0 : ℝ × ℝ → ℝ := fun q => 1 - lam1 q - lam2 q
    have hD_lam1 : ∀ q : ℝ × ℝ, D * lam1 q = det2D (q - a) (c - a) := fun _ =>
      mul_div_cancel₀ _ hD_ne
    have hD_lam2 : ∀ q : ℝ × ℝ, D * lam2 q = det2D (b - a) (q - a) := fun _ =>
      mul_div_cancel₀ _ hD_ne
    have hD_lam0 : ∀ q : ℝ × ℝ, D * lam0 q = D - det2D (q - a) (c - a) - det2D (b - a) (q - a) := by
      intro q; dsimp [lam0]; rw [mul_sub, mul_sub, mul_one, hD_lam1, hD_lam2]
    have hRecons : ∀ q : ℝ × ℝ, lam0 q • a + lam1 q • b + lam2 q • c = q := by
      intro q
      refine smul_right_injective (ℝ × ℝ) hD_ne ?_
      simp only [smul_add, smul_smul, hD_lam0, hD_lam1, hD_lam2]
      ext <;> simp [D, det2D] <;> ring
    have hUniq : ∀ (α₀ α₁ α₂ : ℝ), α₀ + α₁ + α₂ = 1 →
        let q := α₀ • a + α₁ • b + α₂ • c
        lam0 q = α₀ ∧ lam1 q = α₁ ∧ lam2 q = α₂ := by
      intro α₀ α₁ α₂ hsum
      have hα₀ : α₀ = 1 - α₁ - α₂ := by linarith
      dsimp only
      have hl1 : lam1 (α₀ • a + α₁ • b + α₂ • c) = α₁ := by
        dsimp [lam1]; rw [div_eq_iff hD_ne, hα₀]; simp [D, det2D]; ring
      have hl2 : lam2 (α₀ • a + α₁ • b + α₂ • c) = α₂ := by
        dsimp [lam2]; rw [div_eq_iff hD_ne, hα₀]; simp [D, det2D]; ring
      refine ⟨?_, hl1, hl2⟩
      dsimp [lam0]; linarith
    have hHullIff : ∀ q : ℝ × ℝ, q ∈ triHull2D (a, b, c) ↔ 0 ≤ lam0 q ∧ 0 ≤ lam1 q ∧ 0 ≤ lam2 q := by
      have hSub : triHull2D (a, b, c) ⊆ {q : ℝ × ℝ | 0 ≤ lam0 q ∧ 0 ≤ lam1 q ∧ 0 ≤ lam2 q} := by
        refine convexHull_min ?_ ?_
        · intro q hq
          rcases hq with rfl | rfl | rfl
          · obtain ⟨h0, h1, h2⟩ := hUniq 1 0 0 (by norm_num)
            simp only [one_smul, zero_smul, add_zero] at h0 h1 h2
            exact ⟨by linarith, by linarith, by linarith⟩
          · obtain ⟨h0, h1, h2⟩ := hUniq 0 1 0 (by norm_num)
            simp only [one_smul, zero_smul, zero_add, add_zero] at h0 h1 h2
            exact ⟨by linarith, by linarith, by linarith⟩
          · obtain ⟨h0, h1, h2⟩ := hUniq 0 0 1 (by norm_num)
            simp only [one_smul, zero_smul, zero_add] at h0 h1 h2
            exact ⟨by linarith, by linarith, by linarith⟩
        · intro q₁ hq₁ q₂ hq₂ u v hu hv huv
          have hcomb : u • q₁ + v • q₂ =
              (u * lam0 q₁ + v * lam0 q₂) • a +
              (u * lam1 q₁ + v * lam1 q₂) • b +
              (u * lam2 q₁ + v * lam2 q₂) • c := by
            calc u • q₁ + v • q₂
                = u • (lam0 q₁ • a + lam1 q₁ • b + lam2 q₁ • c) +
                  v • (lam0 q₂ • a + lam1 q₂ • b + lam2 q₂ • c) := by
                    rw [hRecons q₁, hRecons q₂]
              _ = (u * lam0 q₁ + v * lam0 q₂) • a +
                  (u * lam1 q₁ + v * lam1 q₂) • b +
                  (u * lam2 q₁ + v * lam2 q₂) • c := by module
          have hsum : (u * lam0 q₁ + v * lam0 q₂) + (u * lam1 q₁ + v * lam1 q₂) +
              (u * lam2 q₁ + v * lam2 q₂) = 1 := by
            dsimp [lam0]; linear_combination huv
          obtain ⟨h0, h1, h2⟩ := hUniq _ _ _ hsum
          rw [← hcomb] at h0 h1 h2
          exact ⟨by rw [h0]; nlinarith [hq₁.1, hq₂.1],
                 by rw [h1]; nlinarith [hq₁.2.1, hq₂.2.1],
                 by rw [h2]; nlinarith [hq₁.2.2, hq₂.2.2]⟩
      intro q
      refine ⟨fun hq => hSub hq, ?_⟩
      rintro ⟨h0, h1, h2⟩
      have hConv := convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))
      have ha : a ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hb : b ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hc : c ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
      rw [← hRecons q]
      rcases lt_or_eq_of_le (add_nonneg h1 h2) with h12_pos | h12_zero
      · have hbc : (lam1 q / (lam1 q + lam2 q)) • b + (lam2 q / (lam1 q + lam2 q)) • c ∈
            triHull2D (a, b, c) :=
          hConv hb hc (div_nonneg h1 (le_of_lt h12_pos)) (div_nonneg h2 (le_of_lt h12_pos))
            (by rw [← add_div, div_self (ne_of_gt h12_pos)])
        have habc : lam0 q • a + (lam1 q + lam2 q) •
            ((lam1 q / (lam1 q + lam2 q)) • b + (lam2 q / (lam1 q + lam2 q)) • c) ∈
            triHull2D (a, b, c) :=
          hConv ha hbc h0 (le_of_lt h12_pos) (by dsimp [lam0]; ring)
        have hEq : lam0 q • a + (lam1 q + lam2 q) •
            ((lam1 q / (lam1 q + lam2 q)) • b + (lam2 q / (lam1 q + lam2 q)) • c) =
            lam0 q • a + lam1 q • b + lam2 q • c := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt h12_pos),
            mul_div_cancel₀ _ (ne_of_gt h12_pos), ← add_assoc]
        rwa [← hEq]
      · have hl1 : lam1 q = 0 := by linarith
        have hl2 : lam2 q = 0 := by linarith
        have hl0 : lam0 q = 1 := by dsimp [lam0]; linarith
        rw [hl0, hl1, hl2, one_smul, zero_smul, zero_smul, add_zero, add_zero]
        exact ha
    have hIntIff : ∀ q : ℝ × ℝ, q ∈ interior (triHull2D (a, b, c)) ↔
        0 < lam0 q ∧ 0 < lam1 q ∧ 0 < lam2 q := by
      intro q
      refine ⟨?_, ?_⟩
      · intro hq
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
        have hPush : ∀ v : ℝ × ℝ, ∃ δ : ℝ, 0 < δ ∧ q + δ • (q - v) ∈ triHull2D (a, b, c) := by
          intro v
          let K : ℝ := ‖q - v‖ + 1
          have hK_pos : 0 < K := by dsimp [K]; linarith [norm_nonneg (q - v)]
          let δ : ℝ := ε / (2 * K)
          have hδ_pos : 0 < δ := div_pos hε (mul_pos two_pos hK_pos)
          refine ⟨δ, hδ_pos, hball ?_⟩
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt hδ_pos)]
          have hmul : δ * ‖q - v‖ < δ * K :=
            mul_lt_mul_of_pos_left (by dsimp [K]; linarith) hδ_pos
          have hcancel : δ * K = ε / 2 := by dsimp [δ]; field_simp [ne_of_gt hK_pos]
          linarith
        obtain ⟨δa, hδa, hqa⟩ := hPush a
        obtain ⟨δb, hδb, hqb⟩ := hPush b
        obtain ⟨δc, hδc, hqc⟩ := hPush c
        have hqa_eq : q + δa • (q - a) =
            ((1 + δa) * lam0 q - δa) • a + ((1 + δa) * lam1 q) • b + ((1 + δa) * lam2 q) • c := by
          calc q + δa • (q - a)
              = (1 + δa) • q - δa • a := by module
            _ = (1 + δa) • (lam0 q • a + lam1 q • b + lam2 q • c) - δa • a := by rw [hRecons q]
            _ = ((1 + δa) * lam0 q - δa) • a + ((1 + δa) * lam1 q) • b + ((1 + δa) * lam2 q) • c := by module
        have hqb_eq : q + δb • (q - b) =
            ((1 + δb) * lam0 q) • a + ((1 + δb) * lam1 q - δb) • b + ((1 + δb) * lam2 q) • c := by
          calc q + δb • (q - b)
              = (1 + δb) • q - δb • b := by module
            _ = (1 + δb) • (lam0 q • a + lam1 q • b + lam2 q • c) - δb • b := by rw [hRecons q]
            _ = ((1 + δb) * lam0 q) • a + ((1 + δb) * lam1 q - δb) • b + ((1 + δb) * lam2 q) • c := by module
        have hqc_eq : q + δc • (q - c) =
            ((1 + δc) * lam0 q) • a + ((1 + δc) * lam1 q) • b + ((1 + δc) * lam2 q - δc) • c := by
          calc q + δc • (q - c)
              = (1 + δc) • q - δc • c := by module
            _ = (1 + δc) • (lam0 q • a + lam1 q • b + lam2 q • c) - δc • c := by rw [hRecons q]
            _ = ((1 + δc) * lam0 q) • a + ((1 + δc) * lam1 q) • b + ((1 + δc) * lam2 q - δc) • c := by module
        have h0_ge := ((hHullIff _).mp hqa).1
        rw [hqa_eq, (hUniq _ _ _ (by dsimp [lam0]; ring)).1] at h0_ge
        have h1_ge := ((hHullIff _).mp hqb).2.1
        rw [hqb_eq, (hUniq _ _ _ (by dsimp [lam0]; ring)).2.1] at h1_ge
        have h2_ge := ((hHullIff _).mp hqc).2.2
        rw [hqc_eq, (hUniq _ _ _ (by dsimp [lam0]; ring)).2.2] at h2_ge
        refine ⟨?_, ?_, ?_⟩
        · by_contra hle; rw [not_lt] at hle; nlinarith
        · by_contra hle; rw [not_lt] at hle; nlinarith
        · by_contra hle; rw [not_lt] at hle; nlinarith
      · have hCont1 : Continuous lam1 := by
          dsimp [lam1, det2D]
          exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
            ((continuous_snd.sub continuous_const).mul continuous_const)).div_const D
        have hCont2 : Continuous lam2 := by
          dsimp [lam2, det2D]
          exact ((continuous_const.mul (continuous_snd.sub continuous_const)).sub
            (continuous_const.mul (continuous_fst.sub continuous_const))).div_const D
        have hCont0 : Continuous lam0 := (continuous_const.sub hCont1).sub hCont2
        have hOpen : IsOpen {p : ℝ × ℝ | 0 < lam0 p ∧ 0 < lam1 p ∧ 0 < lam2 p} :=
          (isOpen_lt continuous_const hCont0).inter
            ((isOpen_lt continuous_const hCont1).inter (isOpen_lt continuous_const hCont2))
        exact fun hpos =>
          interior_maximal
            (fun p (hp : 0 < lam0 p ∧ 0 < lam1 p ∧ 0 < lam2 p) =>
              (hHullIff p).mpr ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2⟩)
            hOpen hpos
    have hPT_nz : ∀ p ∈ prismCell (a, b, c), p.1 ≠ 0 := by
      intro p hp
      simp only [prismCell, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · intro h0
        have h00 := congrArg (fun u : R3 => u 0) h0
        have h01 := congrArg (fun u : R3 => u 1) h0
        simp [BraidClosure.mkR3] at h00 h01
        have hb1 : b.1 = a.1 := by linarith
        have hb2 : b.2 = a.2 := by linarith
        exact hD_ne (by simp [D, det2D, hb1, hb2])
      · intro h0
        have h00 := congrArg (fun u : R3 => u 0) h0
        have h01 := congrArg (fun u : R3 => u 1) h0
        simp [BraidClosure.mkR3] at h00 h01
        have hc1 : c.1 = b.1 := by linarith
        have hc2 : c.2 = b.2 := by linarith
        exact hD_ne (by simp [D, det2D, hc1, hc2]; ring)
      · intro h0
        have h00 := congrArg (fun u : R3 => u 0) h0
        have h01 := congrArg (fun u : R3 => u 1) h0
        simp [BraidClosure.mkR3] at h00 h01
        have hc1 : c.1 = a.1 := by linarith
        have hc2 : c.2 = a.2 := by linarith
        exact hD_ne (by simp [D, det2D, hc1, hc2])
      · intro h0
        have h02 := congrArg (fun u : R3 => u 2) h0
        simp [BraidClosure.mkR3] at h02
      · intro h0
        have h02 := congrArg (fun u : R3 => u 2) h0
        simp [BraidClosure.mkR3] at h02
    have hId_ab : ∀ x : R3,
        (a.1 * (b.2 - a.2) - a.2 * (b.1 - a.1)) -
          inner ℝ (BraidClosure.mkR3 (b.2 - a.2) (-(b.1 - a.1)) 0) x =
          D * lam2 (x 0, x 1) := by
      intro x; rw [hInnerR3, hD_lam2]; simp [BraidClosure.mkR3, det2D]; ring
    have hId_bc : ∀ x : R3,
        (b.1 * (c.2 - b.2) - b.2 * (c.1 - b.1)) -
          inner ℝ (BraidClosure.mkR3 (c.2 - b.2) (-(c.1 - b.1)) 0) x =
          D * lam0 (x 0, x 1) := by
      intro x; rw [hInnerR3, hD_lam0]; simp [BraidClosure.mkR3, D, det2D]; ring
    have hId_ca : ∀ x : R3,
        (c.1 * (a.2 - c.2) - c.2 * (a.1 - c.1)) -
          inner ℝ (BraidClosure.mkR3 (a.2 - c.2) (-(a.1 - c.1)) 0) x =
          D * lam1 (x 0, x 1) := by
      intro x; rw [hInnerR3, hD_lam1]; simp [BraidClosure.mkR3, det2D]; ring
    have hId_zpos : ∀ x : R3, inner ℝ (BraidClosure.mkR3 0 0 1) x = x 2 := by
      intro x; rw [hInnerR3]; simp [BraidClosure.mkR3]
    have hId_zneg : ∀ x : R3, inner ℝ (BraidClosure.mkR3 0 0 (-1)) x = -(x 2) := by
      intro x; rw [hInnerR3]; simp [BraidClosure.mkR3]
    have hPT_set : polyCellSet (prismCell (a, b, c)) =
        {x : R3 | (x 0, x 1) ∈ triHull2D (a, b, c) ∧ |x 2| ≤ 1} := by
      ext x
      simp only [polyCellSet, prismCell, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq, hHullIff, hId_zpos, hId_zneg, abs_le]
      have hab := hId_ab x
      have hbc := hId_bc x
      have hca := hId_ca x
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨⟨?_, ?_, ?_⟩, ⟨by linarith, h4⟩⟩
        · by_contra hlt; rw [not_le] at hlt; nlinarith [hDet]
        · by_contra hlt; rw [not_le] at hlt; nlinarith [hDet]
        · by_contra hlt; rw [not_le] at hlt; nlinarith [hDet]
      · rintro ⟨⟨hl0, hl1, hl2⟩, ⟨hz1, hz2⟩⟩
        exact ⟨by nlinarith [hDet], by nlinarith [hDet], by nlinarith [hDet], hz2, by linarith⟩
    have hPT_int : interior (polyCellSet (prismCell (a, b, c))) =
        {x : R3 | (x 0, x 1) ∈ interior (triHull2D (a, b, c)) ∧ |x 2| < 1} := by
      rw [hPolyInt (prismCell (a, b, c)) hPT_nz]
      ext x
      simp only [prismCell, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Set.mem_ofPred_eq, hIntIff, hId_zpos, hId_zneg, abs_lt]
      have hab := hId_ab x
      have hbc := hId_bc x
      have hca := hId_ca x
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨⟨?_, ?_, ?_⟩, ⟨by linarith, h4⟩⟩
        · by_contra hle; rw [not_lt] at hle; nlinarith [hDet]
        · by_contra hle; rw [not_lt] at hle; nlinarith [hDet]
        · by_contra hle; rw [not_lt] at hle; nlinarith [hDet]
      · rintro ⟨⟨hl0, hl1, hl2⟩, ⟨hz1, hz2⟩⟩
        exact ⟨by nlinarith [hDet], by nlinarith [hDet], by nlinarith [hDet], hz2, by linarith⟩
    refine ⟨hPT_nz, hPT_set, hPT_int, ?_⟩
    rw [hPT_int]
    let q_c : ℝ × ℝ := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
    refine ⟨mkCubePt q_c 0, ?_⟩
    have hqc_coords : (mkCubePt q_c 0 0, mkCubePt q_c 0 1) = q_c := by
      ext <;> simp [mkCubePt, BraidClosure.mkR3]
    have hqc_z : |(mkCubePt q_c 0) 2| < 1 := by simp [mkCubePt, BraidClosure.mkR3]
    rw [Set.mem_ofPred_eq, hqc_coords, hIntIff]
    obtain ⟨h0, h1, h2⟩ := hUniq (1 / 3) (1 / 3) (1 / 3) (by norm_num)
    exact ⟨⟨by linarith, by linarith, by linarith⟩, hqc_z⟩
  obtain ⟨prismCell, hPrismSpec⟩ := hStepPrism

  have hStepPull : ∃ pullPlane : (R3 →ᵃ[ℝ] R3) → (R3 × ℝ) → (R3 × ℝ),
      (∀ (A : R3 →ᵃ[ℝ] R3), Function.Bijective A →
        ∀ (p : R3 × ℝ), p.1 ≠ 0 → (pullPlane A p).1 ≠ 0) ∧
      (∀ (A : R3 →ᵃ[ℝ] R3) (p : R3 × ℝ) (x : R3),
        (inner ℝ (pullPlane A p).1 x ≤ (pullPlane A p).2 ↔ inner ℝ p.1 (A x) ≤ p.2) ∧
        (inner ℝ (pullPlane A p).1 x < (pullPlane A p).2 ↔ inner ℝ p.1 (A x) < p.2)) := by
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    let pullPlane : (R3 →ᵃ[ℝ] R3) → (R3 × ℝ) → (R3 × ℝ) := fun A p =>
      (BraidClosure.mkR3 (inner ℝ p.1 (A.linear e₀)) (inner ℝ p.1 (A.linear e₁))
          (inner ℝ p.1 (A.linear e₂)),
       p.2 - inner ℝ p.1 (A 0))
    have hPullEval : ∀ (A : R3 →ᵃ[ℝ] R3) (p : R3 × ℝ) (x : R3),
        inner ℝ (pullPlane A p).1 x = inner ℝ p.1 (A x) - inner ℝ p.1 (A 0) := by
      intro A p x
      have hx_basis : x = (x 0) • e₀ + (x 1) • e₁ + (x 2) • e₂ := by
        ext i; fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
      have hAx : A x = A 0 + A.linear x := by simpa using hAffAdd A 0 x
      rw [hInnerR3 (pullPlane A p).1 x]
      simp only [pullPlane, BraidClosure.mkR3, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
        one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
      calc inner ℝ p.1 (A.linear e₀) * x 0 + inner ℝ p.1 (A.linear e₁) * x 1 +
              inner ℝ p.1 (A.linear e₂) * x 2
          = inner ℝ p.1 ((x 0) • A.linear e₀ + (x 1) • A.linear e₁ + (x 2) • A.linear e₂) := by
            rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
            ring
        _ = inner ℝ p.1 (A.linear x) := by
            congr 1
            conv_rhs => rw [hx_basis]
            simp only [map_add, map_smul]
        _ = inner ℝ p.1 (A x) - inner ℝ p.1 (A 0) := by
            rw [hAx, inner_add_right]; ring
    refine ⟨pullPlane, ?_, ?_⟩
    · intro A hBij p hp h0
      obtain ⟨v, hv⟩ := hBij.2 (p.1 + A 0)
      have hev := hPullEval A p v
      rw [h0, inner_zero_left, hv, inner_add_right, add_sub_cancel_right,
        real_inner_self_eq_norm_sq] at hev
      have hpos : 0 < ‖p.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
      linarith
    · intro A p x
      have hev := hPullEval A p x
      exact ⟨⟨fun h => by dsimp [pullPlane] at h; linarith,
              fun h => by dsimp [pullPlane]; linarith⟩,
             ⟨fun h => by dsimp [pullPlane] at h; linarith,
              fun h => by dsimp [pullPlane]; linarith⟩⟩
  obtain ⟨pullPlane, hPullNz, hPullIff⟩ := hStepPull

  have hStepPart : ∃ cells_F₀ : List PolyCell3,
      IsPolyCellPartition (closedCube3 1) cells_F₀ ∧
      (∀ H' ∈ cells_F₀,
        (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F₀ A (polyCellSet H')) ∧
        (∃ t ∈ V.tets, F₀ '' (polyCellSet H') ⊆ simplexCarrier V.n (tetFinset t))) ∧
      (∀ C ∈ rawCirs, ∀ i : Fin C.length,
        ∃ S_bad : Finset ℝ, ∀ α ∈ Set.Ioo (0 : ℝ) 1, α ∉ S_bad →
          ∃ H' ∈ cells_F₀,
            mkCubePt ((1 - α) • (C[i.val]'i.isLt) +
              α • (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) 0 ∈
              interior (polyCellSet H')) := by
    rcases hTri0 with ⟨hTriDet, hTriDisj, hTriCov⟩
    have hMemFin : ∀ {β : Type} (L : List β) (b : β), b ∈ L → ∃ idx : Fin L.length, L[idx] = b := by
      intro β L b hb
      obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hb
      exact ⟨⟨n, hn⟩, by simp⟩
    have hTriMem : ∀ k : Fin tris₀.length, tris₀[k] ∈ tris₀ := by
      intro k; simp
    have hCellMem : ∀ j : Fin cells_til.length, cells_til[j] ∈ cells_til := by
      intro j; simp
    have hStepA : ∃ A_of : Fin tris₀.length → (R3 →ᵃ[ℝ] R3),
        (∀ k : Fin tris₀.length, Function.Bijective (A_of k)) ∧
        (∀ k : Fin tris₀.length,
          Set.EqOn Ψ (A_of k) {x : R3 | (x 0, x 1) ∈ triHull2D tris₀[k] ∧ |x 2| ≤ 1}) := by
      refine ⟨fun k => Classical.choose (hAff_Ψ tris₀[k] (hTriMem k)),
        fun k => (Classical.choose_spec (hAff_Ψ tris₀[k] (hTriMem k))).1,
        fun k => (Classical.choose_spec (hAff_Ψ tris₀[k] (hTriMem k))).2⟩
    obtain ⟨A_of, hA_bij, hA_eq⟩ := hStepA
    have hPrismK : ∀ k : Fin tris₀.length,
        (∀ p ∈ prismCell tris₀[k], p.1 ≠ 0) ∧
        polyCellSet (prismCell tris₀[k]) =
          {x : R3 | (x 0, x 1) ∈ triHull2D tris₀[k] ∧ |x 2| ≤ 1} ∧
        interior (polyCellSet (prismCell tris₀[k])) =
          {x : R3 | (x 0, x 1) ∈ interior (triHull2D tris₀[k]) ∧ |x 2| < 1} ∧
        (interior (polyCellSet (prismCell tris₀[k]))).Nonempty :=
      fun k => hPrismSpec tris₀[k] (hTriDet tris₀[k] (hTriMem k))
    have hPrismSubCube : ∀ k : Fin tris₀.length,
        polyCellSet (prismCell tris₀[k]) ⊆ closedCube3 1 := by
      intro k x hx
      rw [(hPrismK k).2.1] at hx
      have hxy : (x 0, x 1) ∈ closedSquare2 1 := by
        rw [hTriCov]
        exact ⟨tris₀[k], hTriMem k, hx.1⟩
      intro idx
      fin_cases idx
      · exact hxy.1
      · exact hxy.2
      · exact hx.2
    have hCellTilNe : ∀ j : Fin cells_til.length, (polyCellSet cells_til[j]).Nonempty :=
      fun j => (hPart_B.1 cells_til[j] (hCellMem j)).mono interior_subset
    have hStepCand : ∃ candCell : Fin tris₀.length → Fin cells_til.length → PolyCell3,
        (∀ (k : Fin tris₀.length) (j : Fin cells_til.length),
          polyCellSet (candCell k j) =
            polyCellSet (prismCell tris₀[k]) ∩
              {x : R3 | A_of k x ∈ polyCellSet cells_til[j]}) ∧
        (∀ (k : Fin tris₀.length) (j : Fin cells_til.length),
          interior (polyCellSet (candCell k j)) =
            interior (polyCellSet (prismCell tris₀[k])) ∩
              {x : R3 | A_of k x ∈ interior (polyCellSet cells_til[j])}) := by
      let candCell : Fin tris₀.length → Fin cells_til.length → PolyCell3 := fun k j =>
        prismCell tris₀[k] ++ (nzFilter cells_til[j]).map (pullPlane (A_of k))
      have hCandNz : ∀ (k : Fin tris₀.length) (j : Fin cells_til.length),
          ∀ p ∈ candCell k j, p.1 ≠ 0 := by
        intro k j p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact (hPrismK k).1 p hp1
        · rcases List.mem_map.mp hp2 with ⟨q, hq, rfl⟩
          exact hPullNz (A_of k) (hA_bij k) q (hNzNe _ q hq)
      refine ⟨candCell, ?_, ?_⟩
      · intro k j
        rw [← hNzSet cells_til[j] (hCellTilNe j)]
        ext x
        simp only [candCell, polyCellSet, List.mem_append, List.mem_map, Set.mem_inter_iff,
          Set.mem_ofPred_eq]
        constructor
        · intro hx
          refine ⟨fun p hp => hx p (Or.inl hp), fun q hq => ?_⟩
          exact (hPullIff (A_of k) q x).1.mp (hx _ (Or.inr ⟨q, hq, rfl⟩))
        · rintro ⟨hx1, hx2⟩ p (hp1 | ⟨q, hq, rfl⟩)
          · exact hx1 p hp1
          · exact (hPullIff (A_of k) q x).1.mpr (hx2 q hq)
      · intro k j
        rw [hPolyInt (candCell k j) (hCandNz k j),
          hPolyInt (prismCell tris₀[k]) (hPrismK k).1,
          ← hNzSet cells_til[j] (hCellTilNe j),
          hPolyInt (nzFilter cells_til[j]) (hNzNe _)]
        ext x
        simp only [candCell, List.mem_append, List.mem_map, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro hx
          refine ⟨fun p hp => hx p (Or.inl hp), fun q hq => ?_⟩
          exact (hPullIff (A_of k) q x).2.mp (hx _ (Or.inr ⟨q, hq, rfl⟩))
        · rintro ⟨hx1, hx2⟩ p (hp1 | ⟨q, hq, rfl⟩)
          · exact hx1 p hp1
          · exact (hPullIff (A_of k) q x).2.mpr (hx2 q hq)
    obtain ⟨candCell, hCandSet, hCandInt⟩ := hStepCand

    let allPairs : List (Fin tris₀.length × Fin cells_til.length) :=
      (Finset.univ : Finset (Fin tris₀.length × Fin cells_til.length)).toList
    let goodPairs : List (Fin tris₀.length × Fin cells_til.length) :=
      allPairs.filter (fun kj => decide (interior (polyCellSet (candCell kj.1 kj.2))).Nonempty)
    let cells_F₀ : List PolyCell3 :=
      goodPairs.map (fun kj => candCell kj.1 kj.2)
    have hGoodNodup : goodPairs.Nodup := (Finset.nodup_toList _).filter _
    have hMemGood : ∀ (k : Fin tris₀.length) (j : Fin cells_til.length),
        (k, j) ∈ goodPairs ↔ (interior (polyCellSet (candCell k j))).Nonempty := by
      intro k j
      simp only [goodPairs, allPairs, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
        true_and, decide_eq_true_eq]
    have hElimBad : ∀ {α : Type} (L : List α) (S : α → Set R3) (U : Set R3),
        IsOpen U →
        (∀ a ∈ L, IsClosed (S a) ∧ interior (S a) = ∅) →
        U ⊆ (⋃ a ∈ L, S a) →
        U = ∅ := by
      intro α L S U hOpenU hS hSub
      induction L generalizing U with
      | nil =>
        simpa using hSub
      | cons b bs ih =>
        obtain ⟨hClosed_b, hInt_b⟩ := hS b List.mem_cons_self
        have hOpenDiff : IsOpen (U \ S b) := hOpenU.sdiff hClosed_b
        have hDiffSub : U \ S b ⊆ ⋃ a ∈ bs, S a := by
          intro x ⟨hxU, hxnb⟩
          rcases Set.mem_iUnion₂.mp (hSub hxU) with ⟨a, ha_cons, hxa⟩
          rcases List.mem_cons.mp ha_cons with rfl | ha_bs
          · exact False.elim (hxnb hxa)
          · exact Set.mem_iUnion₂.mpr ⟨a, ha_bs, hxa⟩
        have hDiffEmpty : U \ S b = ∅ :=
          ih (U \ S b) hOpenDiff (fun a ha => hS a (List.mem_cons_of_mem b ha)) hDiffSub
        have hUSubB : U ⊆ S b := Set.diff_eq_empty.mp hDiffEmpty
        have hUSubInt : U ⊆ interior (S b) := interior_maximal hUSubB hOpenU
        rw [hInt_b] at hUSubInt
        exact Set.subset_eq_empty hUSubInt rfl
    have hClosedListUnion : ∀ {α : Type} (L : List α) (S : α → Set R3),
        (∀ a ∈ L, IsClosed (S a)) → IsClosed (⋃ a ∈ L, S a) := by
      intro α L S hS
      induction L with
      | nil => simp
      | cons b bs ih =>
        have hEq : (⋃ a ∈ b :: bs, S a) = S b ∪ (⋃ a ∈ bs, S a) := by
          ext x; simp [List.mem_cons]
        rw [hEq]
        exact (hS b List.mem_cons_self).union (ih fun a ha => hS a (List.mem_cons_of_mem b ha))
    have hPrismCov : ∀ (k : Fin tris₀.length) (z : R3),
        z ∈ polyCellSet (prismCell tris₀[k]) →
        ∃ j : Fin cells_til.length, (k, j) ∈ goodPairs ∧ z ∈ polyCellSet (candCell k j) := by
      intro k
      let allJ : List (Fin cells_til.length) := List.finRange cells_til.length
      let goodJ : List (Fin cells_til.length) :=
        allJ.filter (fun j => decide (interior (polyCellSet (candCell k j))).Nonempty)
      let badJ : List (Fin cells_til.length) :=
        allJ.filter (fun j => decide (¬ (interior (polyCellSet (candCell k j))).Nonempty))
      let G_k : Set R3 := ⋃ j ∈ goodJ, polyCellSet (candCell k j)
      have hClosed_Gk : IsClosed G_k :=
        hClosedListUnion goodJ (fun j => polyCellSet (candCell k j))
          (fun j _ => hPolyClosed (candCell k j))
      have hBadProps : ∀ j ∈ badJ,
          IsClosed (polyCellSet (candCell k j)) ∧ interior (polyCellSet (candCell k j)) = ∅ := by
        intro j hj
        have hnot : ¬ (interior (polyCellSet (candCell k j))).Nonempty :=
          of_decide_eq_true (List.mem_filter.mp hj).2
        exact ⟨hPolyClosed (candCell k j), Set.not_nonempty_iff_eq_empty.mp hnot⟩
      have hDiffSubBad : interior (polyCellSet (prismCell tris₀[k])) \ G_k ⊆
          ⋃ j ∈ badJ, polyCellSet (candCell k j) := by
        intro y ⟨hy_int, hy_not_G⟩
        have hy_prism : y ∈ polyCellSet (prismCell tris₀[k]) := interior_subset hy_int
        have hy_cube : y ∈ closedCube3 1 := hPrismSubCube k hy_prism
        have hAy_eq : A_of k y = Ψ y := by
          have hy_tri := hy_prism
          rw [(hPrismK k).2.1] at hy_tri
          exact (hA_eq k hy_tri).symm
        have hAy_cube : A_of k y ∈ closedCube3 1 := by
          rw [hAy_eq]; exact hMaps_Ψ hy_cube
        rw [hPart_B.2.2] at hAy_cube
        rcases hAy_cube with ⟨H, hH_mem, hAy_H⟩
        obtain ⟨j, rfl⟩ := hMemFin cells_til H hH_mem
        have hy_cand : y ∈ polyCellSet (candCell k j) := by
          rw [hCandSet k j]
          exact ⟨hy_prism, hAy_H⟩
        by_cases hne : (interior (polyCellSet (candCell k j))).Nonempty
        · exfalso
          apply hy_not_G
          exact Set.mem_biUnion (List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hne⟩) hy_cand
        · exact Set.mem_biUnion (List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hne⟩) hy_cand
      have hDiffEmpty : interior (polyCellSet (prismCell tris₀[k])) \ G_k = ∅ :=
        hElimBad badJ (fun j => polyCellSet (candCell k j)) _
          (isOpen_interior.sdiff hClosed_Gk) hBadProps hDiffSubBad
      have hIntSubG : interior (polyCellSet (prismCell tris₀[k])) ⊆ G_k :=
        Set.diff_eq_empty.mp hDiffEmpty
      have hClosSubG : polyCellSet (prismCell tris₀[k]) ⊆ G_k :=
        (hPolyClosInt _ (hPrismK k).1 (hPrismK k).2.2.2).trans (closure_minimal hIntSubG hClosed_Gk)
      intro z hz
      rcases Set.mem_iUnion₂.mp (hClosSubG hz) with ⟨j, hj_good, hz_cand⟩
      have hne : (interior (polyCellSet (candCell k j))).Nonempty :=
        of_decide_eq_true (List.mem_filter.mp hj_good).2
      exact ⟨j, (hMemGood k j).mpr hne, hz_cand⟩

    refine ⟨cells_F₀, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro H' hH'
        rcases List.mem_map.mp hH' with ⟨⟨k, j⟩, hkj, rfl⟩
        exact (hMemGood k j).mp hkj
      · intro r₁ r₂ hr_ne
        have hlen : cells_F₀.length = goodPairs.length := List.length_map _
        have hr₁_lt : r₁.val < goodPairs.length := hlen ▸ r₁.isLt
        have hr₂_lt : r₂.val < goodPairs.length := hlen ▸ r₂.isLt
        have hval_ne : r₁.val ≠ r₂.val := Fin.val_ne_of_ne hr_ne
        have hkj_ne : goodPairs[r₁.val]'hr₁_lt ≠ goodPairs[r₂.val]'hr₂_lt :=
          fun h => hval_ne ((hGoodNodup.getElem_inj_iff (hi := hr₁_lt) (hj := hr₂_lt)).mp h)
        let k₁ : Fin tris₀.length := (goodPairs[r₁.val]'hr₁_lt).1
        let j₁ : Fin cells_til.length := (goodPairs[r₁.val]'hr₁_lt).2
        let k₂ : Fin tris₀.length := (goodPairs[r₂.val]'hr₂_lt).1
        let j₂ : Fin cells_til.length := (goodPairs[r₂.val]'hr₂_lt).2
        have hpair_ne : (k₁, j₁) ≠ (k₂, j₂) := hkj_ne
        have hc1 : cells_F₀[r₁] = candCell k₁ j₁ := by
          simp [cells_F₀, k₁, j₁]
        have hc2 : cells_F₀[r₂] = candCell k₂ j₂ := by
          simp [cells_F₀, k₂, j₂]
        rw [hc1, hc2, Set.disjoint_left]
        intro x hx1 hx2
        rw [hCandInt k₁ j₁] at hx1
        rw [hCandInt k₂ j₂] at hx2
        by_cases hk_eq : k₁ = k₂
        · have hj_ne : j₁ ≠ j₂ := fun hj => hpair_ne (Prod.ext hk_eq hj)
          have hDisjTil := hPart_B.2.1 j₁ j₂ hj_ne
          have hAx1 : A_of k₁ x ∈ interior (polyCellSet cells_til[j₁]) := hx1.2
          have hAx2 : A_of k₁ x ∈ interior (polyCellSet cells_til[j₂]) := by
            have h2 : A_of k₂ x ∈ interior (polyCellSet cells_til[j₂]) := hx2.2
            rwa [← hk_eq] at h2
          exact Set.disjoint_left.mp hDisjTil hAx1 hAx2
        · have hx1_tri := hx1.1
          have hx2_tri := hx2.1
          rw [(hPrismK k₁).2.2.1] at hx1_tri
          rw [(hPrismK k₂).2.2.1] at hx2_tri
          have hDisjTri := hTriDisj k₁ k₂ hk_eq
          exact Set.disjoint_left.mp hDisjTri hx1_tri.1 hx2_tri.1
      · ext x
        constructor
        · intro hx
          have hxy : (x 0, x 1) ∈ closedSquare2 1 := ⟨hx 0, hx 1⟩
          rw [hTriCov] at hxy
          rcases hxy with ⟨T, hT_mem, hx_T⟩
          obtain ⟨k, rfl⟩ := hMemFin tris₀ T hT_mem
          have hx_prism : x ∈ polyCellSet (prismCell tris₀[k]) := by
            rw [(hPrismK k).2.1]
            exact ⟨hx_T, hx 2⟩
          obtain ⟨j, hkj_good, hx_cand⟩ := hPrismCov k x hx_prism
          exact ⟨candCell k j, List.mem_map.mpr ⟨(k, j), hkj_good, rfl⟩, hx_cand⟩
        · rintro ⟨H', hH', hxH'⟩
          rcases List.mem_map.mp hH' with ⟨⟨k, j⟩, _, rfl⟩
          rw [hCandSet k j] at hxH'
          exact hPrismSubCube k hxH'.1
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨⟨k, j⟩, _, rfl⟩
      obtain ⟨⟨A_H, hEq_B⟩, ⟨t_til, ht_til, hSub_B⟩⟩ := hAff_B cells_til[j] (hCellMem j)
      obtain ⟨t_V, ht_V, hSub_p⟩ := hSimp_p t_til ht_til
      have hΨ_on_cand : ∀ x ∈ polyCellSet (candCell k j),
          Ψ x = A_of k x ∧ Ψ x ∈ polyCellSet cells_til[j] := by
        intro x hx
        rw [hCandSet k j] at hx
        have hx_prism := hx.1
        rw [(hPrismK k).2.1] at hx_prism
        have hΨeq : Ψ x = A_of k x := hA_eq k hx_prism
        exact ⟨hΨeq, hΨeq.symm ▸ hx.2⟩
      refine ⟨⟨(L_p.toAffineMap.comp A_H).comp (A_of k), ?_⟩, ⟨t_V, ht_V, ?_⟩⟩
      · intro x hx
        obtain ⟨hΨeq, hΨH⟩ := hΨ_on_cand x hx
        change pushBary p_cov (B_til (Ψ x)) = pushBary p_cov (A_H (A_of k x))
        rw [hEq_B hΨH, hΨeq]
      · rintro y ⟨x, hx, rfl⟩
        obtain ⟨_, hΨH⟩ := hΨ_on_cand x hx
        exact hSub_p (Set.mem_image_of_mem (pushBary p_cov) (hSub_B (Set.mem_image_of_mem B_til hΨH)))
    · intro C hC i
      let p₀ : ℝ × ℝ := C[i.val]'i.isLt
      let p₁ : ℝ × ℝ := C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let q_seg : ℝ → ℝ × ℝ := fun α => (1 - α) • p₀ + α • p₁
      obtain ⟨⟨T, hT_mem, hEdgeInT⟩, hNotAll⟩ := hCir_Ψ C hC i
      obtain ⟨k, rfl⟩ := hMemFin tris₀ T hT_mem
      let x₀ : R3 := mkCubePt p₀ 0
      let v_dir : R3 := mkCubePt p₁ 0 - x₀
      have hSeg3D : ∀ α : ℝ, mkCubePt (q_seg α) 0 = x₀ + α • v_dir := by
        intro α
        ext idx; fin_cases idx <;> simp [mkCubePt, BraidClosure.mkR3, q_seg, x₀, v_dir] <;> ring
      let c₀ : (R3 × ℝ) → ℝ := fun p => inner ℝ p.1 (A_of k x₀)
      let c₁ : (R3 × ℝ) → ℝ := fun p => inner ℝ p.1 ((A_of k).linear v_dir)
      have hLineEval : ∀ (p : R3 × ℝ) (α : ℝ),
          inner ℝ p.1 (A_of k (mkCubePt (q_seg α) 0)) = c₀ p + α * c₁ p := by
        intro p α
        rw [hSeg3D α, hAffAdd (A_of k) x₀ (α • v_dir), map_smul, inner_add_right, inner_smul_right]
      let S_bad : Finset ℝ :=
        ((cells_til.flatten.filter (fun p => decide (p.1 ≠ 0 ∧ c₁ p ≠ 0))).map
          (fun p => (p.2 - c₀ p) / c₁ p)).toFinset
      refine ⟨S_bad, ?_⟩
      intro α hα hα_not_bad
      have hq_int : q_seg α ∈ interior (triHull2D tris₀[k]) := hEdgeInT α hα
      have hxα_int_prism : mkCubePt (q_seg α) 0 ∈
          interior (polyCellSet (prismCell tris₀[k])) := by
        rw [(hPrismK k).2.2.1]
        have hxy : (mkCubePt (q_seg α) 0 0, mkCubePt (q_seg α) 0 1) = q_seg α := by
          ext <;> simp [mkCubePt, BraidClosure.mkR3]
        have hz : |(mkCubePt (q_seg α) 0) 2| < 1 := by simp [mkCubePt, BraidClosure.mkR3]
        rw [Set.mem_ofPred_eq, hxy]
        exact ⟨hq_int, hz⟩
      obtain ⟨j, hkj_good, hxα_cand⟩ :=
        hPrismCov k (mkCubePt (q_seg α) 0) (interior_subset hxα_int_prism)
      refine ⟨candCell k j, List.mem_map.mpr ⟨(k, j), hkj_good, rfl⟩, ?_⟩
      rw [hCandInt k j]
      refine ⟨hxα_int_prism, ?_⟩
      rw [← hNzSet cells_til[j] (hCellTilNe j),
        hPolyInt (nzFilter cells_til[j]) (hNzNe _)]
      intro p hp_nz
      have hp_cell : p ∈ cells_til[j] := hNzMem _ p hp_nz
      have hp_ne : p.1 ≠ 0 := hNzNe _ p hp_nz
      have hp_flat : p ∈ cells_til.flatten :=
        List.mem_flatten.mpr ⟨cells_til[j], hCellMem j, hp_cell⟩
      have hle : inner ℝ p.1 (A_of k (mkCubePt (q_seg α) 0)) ≤ p.2 := by
        rw [hCandSet k j] at hxα_cand
        exact hxα_cand.2 p hp_cell
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        rw [hLineEval p α] at heq
        by_cases hc₁ : c₁ p = 0
        · have hc₀_eq : c₀ p = p.2 := by rw [hc₁, mul_zero, add_zero] at heq; exact heq
          apply hNotAll p hp_flat hp_ne
          intro β hβ
          have hqβ_hull : q_seg β ∈ triHull2D tris₀[k] :=
            interior_subset (hEdgeInT β hβ)
          have hxβ_dom : (mkCubePt (q_seg β) 0 0, mkCubePt (q_seg β) 0 1) ∈
              triHull2D tris₀[k] ∧ |(mkCubePt (q_seg β) 0) 2| ≤ 1 := by
            have hxy : (mkCubePt (q_seg β) 0 0, mkCubePt (q_seg β) 0 1) = q_seg β := by
              ext <;> simp [mkCubePt, BraidClosure.mkR3]
            rw [hxy]
            exact ⟨hqβ_hull, by simp [mkCubePt, BraidClosure.mkR3]⟩
          have hΨβ : Ψ (mkCubePt (q_seg β) 0) = A_of k (mkCubePt (q_seg β) 0) :=
            hA_eq k hxβ_dom
          change inner ℝ p.1 (Ψ (mkCubePt (q_seg β) 0)) = p.2
          rw [hΨβ, hLineEval p β, hc₁, hc₀_eq]
          ring
        · have hα_root : α = (p.2 - c₀ p) / c₁ p :=
            (eq_div_iff hc₁).mpr (by linarith)
          apply hα_not_bad
          rw [hα_root]
          exact List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp_flat, decide_eq_true ⟨hp_ne, hc₁⟩⟩, rfl⟩)
  obtain ⟨cells_F₀, hPart_F₀, hAff_F₀, hCirInt_F₀⟩ := hStepPart

  
  have hContMkR3 : ∀ {α : Type} [TopologicalSpace α] {f₀ f₁ f₂ : α → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) := by
    intro α _ f₀ f₁ f₂ hc0 hc1 hc2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simpa [BraidClosure.mkR3] using hc0
    · simpa [BraidClosure.mkR3] using hc1
    · simpa [BraidClosure.mkR3] using hc2
  have hContZhSqRim : Continuous zhSqRim := by
    have hc1 : Continuous (fun t : ℝ => BraidClosure.mkR3 1 (-1 + 8 * t) 0) :=
      hContMkR3 continuous_const
        (continuous_const.add (continuous_const.mul continuous_id)) continuous_const
    have hc2 : Continuous (fun t : ℝ => BraidClosure.mkR3 (3 - 8 * t) 1 0) :=
      hContMkR3
        (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const continuous_const
    have hc3 : Continuous (fun t : ℝ => BraidClosure.mkR3 (-1) (5 - 8 * t) 0) :=
      hContMkR3 continuous_const
        (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const
    have hc4 : Continuous (fun t : ℝ => BraidClosure.mkR3 (-7 + 8 * t) (-1) 0) :=
      hContMkR3
        (continuous_const.add (continuous_const.mul continuous_id)) continuous_const continuous_const
    have hc34 : Continuous (fun t : ℝ =>
        if t ≤ 3 / 4 then BraidClosure.mkR3 (-1) (5 - 8 * t) 0
        else BraidClosure.mkR3 (-7 + 8 * t) (-1) 0) := by
      refine continuous_if_le continuous_id continuous_const hc3.continuousOn hc4.continuousOn ?_
      intro t ht; ext i; fin_cases i <;> simp [BraidClosure.mkR3, ht] <;> norm_num
    have hc234 : Continuous (fun t : ℝ =>
        if t ≤ 1 / 2 then BraidClosure.mkR3 (3 - 8 * t) 1 0
        else if t ≤ 3 / 4 then BraidClosure.mkR3 (-1) (5 - 8 * t) 0
        else BraidClosure.mkR3 (-7 + 8 * t) (-1) 0) := by
      refine continuous_if_le continuous_id continuous_const hc2.continuousOn hc34.continuousOn ?_
      intro t ht
      have hle : (1 / 2 : ℝ) ≤ 3 / 4 := by norm_num
      simp only [ht, hle, ↓reduceIte]
      ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
    unfold zhSqRim
    refine continuous_if_le continuous_id continuous_const hc1.continuousOn hc234.continuousOn ?_
    intro t ht
    have hle : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [ht, hle, ↓reduceIte]
    ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
  have hRimEq : ∀ t ∈ Set.Icc (0 : ℝ) 1, zhSqRim t = mkCubePt (sqPerimParam 1 (8 * t)) 0 := by
    intro t ⟨ht0, ht1⟩
    rcases lt_or_eq_of_le ht1 with hlt1 | rfl
    · have hdiv : (8 * t) / (8 * (1 : ℝ)) = t := by ring
      have hfl : Int.floor ((8 * t) / (8 * (1 : ℝ))) = 0 := by
        rw [hdiv]
        exact Int.floor_eq_iff.mpr ⟨by norm_num; exact ht0, by norm_num; exact hlt1⟩
      have h1not : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      unfold zhSqRim sqPerimParam mkCubePt
      simp only [h1not, ↓reduceIte, hfl, Int.cast_zero, mul_zero, sub_zero]
      split_ifs <;> (ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith)
    · unfold zhSqRim sqPerimParam mkCubePt
      norm_num
  have hRimPer : zhSqRim 0 = zhSqRim 1 := by
    unfold zhSqRim
    norm_num
  have hRimLat : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      zhSqRim t ∈ closedCube3 1 ∧
      (zhSqRim t 0 = 1 ∨ zhSqRim t 0 = -1 ∨ zhSqRim t 1 = 1 ∨ zhSqRim t 1 = -1) := by
    intro t ⟨ht0, ht1⟩
    refine ⟨?_, ?_⟩
    · intro i
      unfold zhSqRim
      split_ifs <;> fin_cases i <;> simp [BraidClosure.mkR3, abs_le] <;> constructor <;> linarith
    · unfold zhSqRim
      split_ifs
      · exact Or.inl (by simp [BraidClosure.mkR3])
      · exact Or.inr (Or.inr (Or.inl (by simp [BraidClosure.mkR3])))
      · exact Or.inr (Or.inl (by simp [BraidClosure.mkR3]))
      · exact Or.inr (Or.inr (Or.inr (by simp [BraidClosure.mkR3])))

  have hEss_F₀ : ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_bdry)
      (fun t => V.baseMap (F₀ (mkCubePt (sqPerimParam 1 (8 * t)) 0))) := by
    rintro ⟨H₁, p₀, hp₀_mem, hCont_H₁, hMaps_H₁, hPer_H₁, hEnd_H₁⟩
    apply hEss_B
    let I2 : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    let y_int : ℝ × ℝ → R3 := fun q => (1 - q.1) • zhSqRim q.2 + q.1 • Ψ (zhSqRim q.2)
    let Φ_rim : ℝ × ℝ → (Fin N_base → ℝ) := fun q => G (y_int q)
    have hy_int_lat : ∀ q ∈ I2, y_int q ∈ closedCube3 1 ∧ max (|y_int q 0|) (|y_int q 1|) = 1 := by
      rintro ⟨u, t⟩ ⟨⟨hu0, hu1⟩, ht⟩
      obtain ⟨hRimCube, hRimFace⟩ := hRimLat t ht
      have hΨCube : Ψ (zhSqRim t) ∈ closedCube3 1 := hMaps_Ψ hRimCube
      have h1u : 0 ≤ 1 - u := by linarith
      have hy_cube : y_int (u, t) ∈ closedCube3 1 := by
        intro i
        have hcoord : y_int (u, t) i = (1 - u) * zhSqRim t i + u * Ψ (zhSqRim t) i := by
          simp [y_int]
        rw [hcoord]
        calc |(1 - u) * zhSqRim t i + u * Ψ (zhSqRim t) i|
            ≤ |(1 - u) * zhSqRim t i| + |u * Ψ (zhSqRim t) i| := abs_add_le _ _
          _ = (1 - u) * |zhSqRim t i| + u * |Ψ (zhSqRim t) i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1u, abs_of_nonneg hu0]
          _ ≤ (1 - u) * 1 + u * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left (hRimCube i) h1u)
                (mul_le_mul_of_nonneg_left (hΨCube i) hu0)
          _ = 1 := by ring
      refine ⟨hy_cube, ?_⟩
      have hle_max : max (|y_int (u, t) 0|) (|y_int (u, t) 1|) ≤ 1 :=
        max_le (hy_cube 0) (hy_cube 1)
      have hSides := hSides_Ψ (zhSqRim t) hRimCube
      rcases hRimFace with hf0_pos | hf0_neg | hf1_pos | hf1_neg
      · have hΨ0 : Ψ (zhSqRim t) 0 = 1 := hSides.1 hf0_pos
        have hy0 : y_int (u, t) 0 = 1 := by simp [y_int, hf0_pos, hΨ0]
        exact le_antisymm hle_max (by rw [hy0, abs_one]; exact le_max_left _ _)
      · have hΨ0 : Ψ (zhSqRim t) 0 = -1 := hSides.2.1 hf0_neg
        have hy0 : y_int (u, t) 0 = -1 := by simp [y_int, hf0_neg, hΨ0]; ring
        exact le_antisymm hle_max (by rw [hy0, abs_neg, abs_one]; exact le_max_left _ _)
      · have hΨ1 : Ψ (zhSqRim t) 1 = 1 := hSides.2.2.1 hf1_pos
        have hy1 : y_int (u, t) 1 = 1 := by simp [y_int, hf1_pos, hΨ1]
        exact le_antisymm hle_max (by rw [hy1, abs_one]; exact le_max_right _ _)
      · have hΨ1 : Ψ (zhSqRim t) 1 = -1 := hSides.2.2.2.1 hf1_neg
        have hy1 : y_int (u, t) 1 = -1 := by simp [y_int, hf1_neg, hΨ1]; ring
        exact le_antisymm hle_max (by rw [hy1, abs_neg, abs_one]; exact le_max_right _ _)
    have hCont_y : ContinuousOn y_int I2 := by
      have hCont_rim2 : ContinuousOn (fun q : ℝ × ℝ => zhSqRim q.2) I2 :=
        (hContZhSqRim.comp continuous_snd).continuousOn
      have hCont_Ψrim : ContinuousOn (fun q : ℝ × ℝ => Ψ (zhSqRim q.2)) I2 :=
        hCont_Ψ.comp hCont_rim2 (fun q hq => (hRimLat q.2 hq.2).1)
      exact (((continuous_const.sub continuous_fst).continuousOn.smul hCont_rim2).add
        (continuous_fst.continuousOn.smul hCont_Ψrim))
    have hCont_Φrim : ContinuousOn Φ_rim I2 :=
      hCont_G.comp hCont_y (fun q hq => (hy_int_lat q hq).1)
    let H₀ : ℝ × ℝ → (Fin N_base → ℝ) := fun q =>
      if q.1 ≤ 1 / 2 then Φ_rim (2 * q.1, q.2) else H₁ (2 * q.1 - 1, q.2)
    let S₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
    let S₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hI2_union : S₁ ∪ S₂ = I2 := by
      ext ⟨s, t⟩
      simp only [S₁, S₂, I2, Set.mem_union, Set.mem_prod, Set.mem_Icc]
      constructor
      · rintro (⟨⟨hs0, hs12⟩, ht⟩ | ⟨⟨hs12, hs1⟩, ht⟩)
        · exact ⟨⟨hs0, by linarith⟩, ht⟩
        · exact ⟨⟨by linarith, hs1⟩, ht⟩
      · rintro ⟨⟨hs0, hs1⟩, ht⟩
        by_cases hs12 : s ≤ 1 / 2
        · exact Or.inl ⟨⟨hs0, hs12⟩, ht⟩
        · exact Or.inr ⟨⟨by linarith, hs1⟩, ht⟩
    have hCont_S₁ : ContinuousOn H₀ S₁ := by
      have hSub1 : ContinuousOn (fun q : ℝ × ℝ => Φ_rim (2 * q.1, q.2)) S₁ :=
        hCont_Φrim.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
          (fun ⟨s, t⟩ ⟨⟨hs0, hs12⟩, ht⟩ => ⟨⟨by linarith, by linarith⟩, ht⟩)
      exact hSub1.congr (fun ⟨s, t⟩ ⟨⟨_, hs12⟩, _⟩ => by dsimp only [H₀]; rw [if_pos hs12])
    have hCont_S₂ : ContinuousOn H₀ S₂ := by
      have hSub2 : ContinuousOn (fun q : ℝ × ℝ => H₁ (2 * q.1 - 1, q.2)) S₂ :=
        hCont_H₁.comp
          (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
            continuous_snd).continuousOn
          (fun ⟨s, t⟩ ⟨⟨hs12, hs1⟩, ht⟩ => ⟨⟨by linarith, by linarith⟩, ht⟩)
      refine hSub2.congr (fun ⟨s, t⟩ ⟨⟨hs12, _⟩, ht⟩ => ?_)
      dsimp only [H₀]
      split_ifs with hs_le
      · have hs_eq : s = 1 / 2 := le_antisymm hs_le hs12
        subst hs_eq
        norm_num
        change G ((1 - 1) • zhSqRim t + (1 : ℝ) • Ψ (zhSqRim t)) = H₁ (0, t)
        simp only [sub_self, zero_smul, one_smul, zero_add]
        rw [(hEnd_H₁ t ht).1, hRimEq t ht]
        dsimp only [G, F₀]
        exact (hBase_p _).symm
      · rfl
    have hCont_H₀ : ContinuousOn H₀ I2 := by
      rw [← hI2_union]
      exact hCont_S₁.union_of_isClosed hCont_S₂
        (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
    refine ⟨H₀, p₀, hp₀_mem, hCont_H₀, ?_, ?_, ?_⟩
    · intro s ⟨hs0, hs1⟩ t ht
      dsimp only [H₀]
      split_ifs with hs12
      · have hlat := hy_int_lat (2 * s, t) ⟨⟨by linarith, by linarith⟩, ht⟩
        exact hG_bdry _ hlat.1 hlat.2
      · exact hMaps_H₁ (2 * s - 1) ⟨by linarith, by linarith⟩ t ht
    · intro s ⟨hs0, hs1⟩
      dsimp only [H₀]
      split_ifs with hs12
      · dsimp only [Φ_rim, y_int]
        rw [hRimPer]
      · exact hPer_H₁ (2 * s - 1) ⟨by linarith, by linarith⟩
    · intro t ht
      refine ⟨?_, ?_⟩
      · have h0le : (0 : ℝ) ≤ 1 / 2 := by norm_num
        simp only [H₀, h0le, ↓reduceIte, mul_zero, Φ_rim, y_int, sub_zero, one_smul,
          zero_smul, add_zero]
        rfl
      · have h1nle : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
        simp only [H₀, h1nle, ↓reduceIte]
        norm_num
        exact (hEnd_H₁ t ht).2

  
  have hCompCube : IsCompact (closedCube3 1) := by
    have hClosedCube : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i =>
        isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
      intro i
      have hi : |x i| ≤ 1 := hx i
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    nlinarith [norm_nonneg x]

  rcases hLip_Ψ_ex with ⟨c_lip, hc_lip, hLip_Ψ⟩
  rcases hSlab_Ψ_ex with ⟨ε_slab, hε_slab, hMid_slab, hCov_slab⟩
  have hInj_BΨ : ∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1,
      B_til (Ψ x₁) = B_til (Ψ x₂) → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hBeq
    have hΨeq : Ψ x₁ = Ψ x₂ := hInj_B (hMaps_Ψ hx₁) (hMaps_Ψ hx₂) hBeq
    have hlip := hLip_Ψ x₁ hx₁ x₂ hx₂
    rw [hΨeq, sub_self, norm_zero] at hlip
    have hnorm0 : ‖x₁ - x₂‖ = 0 := by nlinarith [norm_nonneg (x₁ - x₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hDeckEqToF₀ : ∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1,
      Ψ x₁ ∈ D_til → Θ (Ψ x₁) = Ψ x₂ → F₀ x₁ = F₀ x₂ := by
    intro x₁ hx₁ x₂ hx₂ hΨ1_D hΘeq
    have hBeq : B_til (Ψ x₂) = pushBary τ_cov (B_til (Ψ x₁)) := by
      rw [← hΘeq, hEq_Θ (Ψ x₁) hΨ1_D]
    exact (hFiber2 (B_til (Ψ x₁)) (hMaps_B (hMaps_Ψ hx₁))
      (B_til (Ψ x₂)) (hMaps_B (hMaps_Ψ hx₂))).mpr (Or.inr hBeq)
  have hOffDiag : ∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1, x₁ ≠ x₂ →
      (F₀ x₁ = F₀ x₂ ↔ Ψ x₁ ∈ D_til ∧ Θ (Ψ x₁) = Ψ x₂) := by
    intro x₁ hx₁ x₂ hx₂ hne
    refine ⟨?_, fun ⟨hD, hΘ⟩ => hDeckEqToF₀ x₁ hx₁ x₂ hx₂ hD hΘ⟩
    intro hFeq
    rcases (hFiber2 (B_til (Ψ x₁)) (hMaps_B (hMaps_Ψ hx₁))
      (B_til (Ψ x₂)) (hMaps_B (hMaps_Ψ hx₂))).mp hFeq with hSame | hTau
    · exact False.elim (hne (hInj_BΨ x₁ hx₁ x₂ hx₂ hSame))
    · have hΨ1_D : Ψ x₁ ∈ D_til :=
        (hMem_D (Ψ x₁) (hMaps_Ψ hx₁)).mpr ⟨Ψ x₂, hMaps_Ψ hx₂, hTau⟩
      have hBΘ : B_til (Θ (Ψ x₁)) = B_til (Ψ x₂) := by
        rw [hEq_Θ (Ψ x₁) hΨ1_D, hTau]
      exact ⟨hΨ1_D, hInj_B (hD_sub_cube (hMaps_Θ hΨ1_D)) (hMaps_Ψ hx₂) hBΘ⟩

  have hMkCubeMem : ∀ p ∈ closedSquare2 1, ∀ s : ℝ, |s| ≤ 1 → mkCubePt p s ∈ closedCube3 1 := by
    intro p hp s hs idx
    fin_cases idx
    · simpa [mkCubePt, BraidClosure.mkR3] using hp.1
    · simpa [mkCubePt, BraidClosure.mkR3] using hp.2
    · simpa [mkCubePt, BraidClosure.mkR3] using hs
  have hMkCubeInj : ∀ p q : ℝ × ℝ, mkCubePt p 0 = mkCubePt q 0 ↔ p = q := by
    intro p q
    refine ⟨?_, fun h => h ▸ rfl⟩
    intro h
    have h0 := congrArg (fun x : R3 => x 0) h
    have h1 := congrArg (fun x : R3 => x 1) h
    simp [mkCubePt, BraidClosure.mkR3] at h0 h1
    exact Prod.ext h0 h1

  have hNoTriple_F₀ : ∀ p₁ ∈ closedSquare2 1, ∀ p₂ ∈ closedSquare2 1, ∀ p₃ ∈ closedSquare2 1,
      F₀ (mkCubePt p₁ 0) = F₀ (mkCubePt p₂ 0) →
      F₀ (mkCubePt p₁ 0) = F₀ (mkCubePt p₃ 0) →
      (p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃) := by
    intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h13
    by_cases hp12 : p₁ = p₂
    · exact Or.inl hp12
    · by_cases hp13 : p₁ = p₃
      · exact Or.inr (Or.inl hp13)
      · right; right
        have hx1 : mkCubePt p₁ 0 ∈ closedCube3 1 := hMkCubeMem p₁ hp₁ 0 (by norm_num)
        have hx2 : mkCubePt p₂ 0 ∈ closedCube3 1 := hMkCubeMem p₂ hp₂ 0 (by norm_num)
        have hx3 : mkCubePt p₃ 0 ∈ closedCube3 1 := hMkCubeMem p₃ hp₃ 0 (by norm_num)
        have hΘ2 := ((hOffDiag _ hx1 _ hx2 (mt (hMkCubeInj p₁ p₂).mp hp12)).mp h12).2
        have hΘ3 := ((hOffDiag _ hx1 _ hx3 (mt (hMkCubeInj p₁ p₃).mp hp13)).mp h13).2
        have hΨ23 : Ψ (mkCubePt p₂ 0) = Ψ (mkCubePt p₃ 0) := hΘ2.symm.trans hΘ3
        exact (hMkCubeInj p₂ p₃).mp (hInj_BΨ _ hx2 _ hx3 (congrArg B_til hΨ23))

  have hSingEq_F₀ : diskSingSet F₀ =
      (⋃ C ∈ rawCirs, polyEdgeSet2D C) ∪ (⋃ A ∈ rawArcs, polyArcSet2D A) := by
    rw [← hSing_Ψ]
    ext p
    simp only [diskSingSet, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨hp, q, hq, hqp, hFeq⟩
      have hx_p : mkCubePt p 0 ∈ closedCube3 1 := hMkCubeMem p hp 0 (by norm_num)
      have hx_q : mkCubePt q 0 ∈ closedCube3 1 := hMkCubeMem q hq 0 (by norm_num)
      obtain ⟨hD, hΘ⟩ := (hOffDiag _ hx_p _ hx_q (mt (hMkCubeInj p q).mp hqp.symm)).mp hFeq
      exact ⟨hp, q, hq, hqp, hD, hΘ⟩
    · rintro ⟨hp, q, hq, hqp, hD, hΘ⟩
      have hx_p : mkCubePt p 0 ∈ closedCube3 1 := hMkCubeMem p hp 0 (by norm_num)
      have hx_q : mkCubePt q 0 ∈ closedCube3 1 := hMkCubeMem q hq 0 (by norm_num)
      exact ⟨hp, q, hq, hqp, hDeckEqToF₀ _ hx_p _ hx_q hD hΘ⟩

  have hLoc_F₀ : ∃ r_loc : ℝ, 0 < r_loc ∧
      (∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1, ‖x₁ - x₂‖ < r_loc → F₀ x₁ = F₀ x₂ → x₁ = x₂) ∧
      (∀ p ∈ diskSingSet F₀, ∀ q ∈ closedSquare2 1, q ≠ p →
        F₀ (mkCubePt p 0) = F₀ (mkCubePt q 0) →
        2 * r_loc ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ ∧
        ∀ r₁ : ℝ, 0 < r₁ →
          ∃ δ : ℝ, 0 < δ ∧ ∀ q' ∈ closedSquare2 1, ∀ s : ℝ,
            |s| ≤ 1 → ‖mkCubePt q' s - mkCubePt q 0‖ < δ →
            ∃ x₁ ∈ closedCube3 1, ‖x₁ - mkCubePt p 0‖ < r₁ ∧ F₀ (mkCubePt q' s) = F₀ x₁) := by
    obtain ⟨η_d₀, hη_pos, hUC_Ψ⟩ :=
      Metric.uniformContinuousOn_iff.mp
        (hCompCube.uniformContinuousOn_of_continuous hCont_Ψ) d₀ hd₀_pos
    let r_loc : ℝ := η_d₀ / 3
    have hr_loc_pos : 0 < r_loc := by dsimp [r_loc]; linarith
    have hSep_F₀ : ∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1,
        x₁ ≠ x₂ → F₀ x₁ = F₀ x₂ → η_d₀ ≤ ‖x₁ - x₂‖ := by
      intro x₁ hx₁ x₂ hx₂ hne hFeq
      by_contra hlt
      rw [not_le] at hlt
      have hdist_lt : dist x₁ x₂ < η_d₀ := by rwa [dist_eq_norm]
      have hΨ_lt : dist (Ψ x₁) (Ψ x₂) < d₀ := hUC_Ψ x₁ hx₁ x₂ hx₂ hdist_lt
      rw [dist_comm, dist_eq_norm] at hΨ_lt
      obtain ⟨hΨ1_D, hΘeq⟩ := (hOffDiag x₁ hx₁ x₂ hx₂ hne).mp hFeq
      obtain ⟨idx, hsep_i⟩ := (hSep_Θ (Ψ x₁) hΨ1_D).2
      rw [hΘeq] at hsep_i
      have hcoord_le : |Ψ x₂ idx - Ψ x₁ idx| ≤ ‖Ψ x₂ - Ψ x₁‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (Ψ x₂ - Ψ x₁) idx
      linarith
    refine ⟨r_loc, hr_loc_pos, ?_, ?_⟩
    · intro x₁ hx₁ x₂ hx₂ hlt hFeq
      by_contra hne
      have hge := hSep_F₀ x₁ hx₁ x₂ hx₂ hne hFeq
      dsimp [r_loc] at hlt
      linarith
    · intro p hp_sing q hq hqp hFpq
      have hp : p ∈ closedSquare2 1 := hp_sing.1
      let x_p : R3 := mkCubePt p 0
      let x_q : R3 := mkCubePt q 0
      have hx_p : x_p ∈ closedCube3 1 := hMkCubeMem p hp 0 (by norm_num)
      have hx_q : x_q ∈ closedCube3 1 := hMkCubeMem q hq 0 (by norm_num)
      have hxpq_ne : x_p ≠ x_q := mt (hMkCubeInj p q).mp hqp.symm
      have hsep_pq : 2 * r_loc ≤ ‖x_p - x_q‖ := by
        have hge := hSep_F₀ x_p hx_p x_q hx_q hxpq_ne hFpq
        dsimp [r_loc]
        linarith
      refine ⟨hsep_pq, ?_⟩
      intro r₁ hr₁
      obtain ⟨hy₁_D, hΘy₁⟩ := (hOffDiag x_p hx_p x_q hx_q hxpq_ne).mp hFpq
      let y₁ : R3 := Ψ x_p
      have hy₁_z : |y₁ 2| < 1 := lt_of_le_of_lt (hMaps_Ψ_half hx_p).2 (by norm_num)
      have hΘy₁_z : |Θ y₁ 2| < 1 := by
        change |Θ (Ψ x_p) 2| < 1
        rw [hΘy₁]
        exact lt_of_le_of_lt (hMaps_Ψ_half hx_q).2 (by norm_num)
      let r_target : ℝ := min (c_lip * r₁) (ε_slab / 2)
      have hr_target : 0 < r_target := lt_min (mul_pos hc_lip hr₁) (half_pos hε_slab)
      obtain ⟨δ_Θ, hδ_Θ, hΘ_ball⟩ := hOpen_Θ y₁ hy₁_D hy₁_z hΘy₁_z r_target hr_target
      obtain ⟨δ, hδ_pos, hΨ_ball⟩ := Metric.continuousOn_iff.mp hCont_Ψ x_q hx_q δ_Θ hδ_Θ
      refine ⟨δ, hδ_pos, ?_⟩
      intro q' hq' s hs hdist_q'
      let x' : R3 := mkCubePt q' s
      have hx' : x' ∈ closedCube3 1 := hMkCubeMem q' hq' s hs
      have hΨ_close : ‖Ψ x' - Θ y₁‖ < δ_Θ := by
        change ‖Ψ x' - Θ (Ψ x_p)‖ < δ_Θ
        rw [hΘy₁, ← dist_eq_norm]
        exact hΨ_ball x' hx' (by rwa [dist_eq_norm])
      obtain ⟨hΨ'_D, hΘ'_close⟩ := hΘ_ball (Ψ x') (hMaps_Ψ hx') hΨ_close
      let w : R3 := Θ (Ψ x')
      have hw_cube : w ∈ closedCube3 1 := hD_sub_cube (hMaps_Θ hΨ'_D)
      have hw_z : |w 2| ≤ ε_slab := by
        have hdiff_z : |w 2 - y₁ 2| ≤ ‖w - y₁‖ := by
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (w - y₁) 2
        have hy₁_mid : |y₁ 2| < ε_slab / 2 := hMid_slab p hp
        have hr_le : r_target ≤ ε_slab / 2 := min_le_right _ _
        have htri : |w 2| ≤ |w 2 - y₁ 2| + |y₁ 2| := by
          simpa only [sub_add_cancel] using abs_add_le (w 2 - y₁ 2) (y₁ 2)
        linarith
      obtain ⟨x₁, hx₁, hΨx₁⟩ := hCov_slab ⟨hw_cube, hw_z⟩
      have hlip_x₁ : c_lip * ‖x₁ - x_p‖ ≤ ‖w - y₁‖ := by
        simpa only [hΨx₁, y₁] using hLip_Ψ x₁ hx₁ x_p hx_p
      have hr_le_lip : r_target ≤ c_lip * r₁ := min_le_left _ _
      have hmul_lt : c_lip * ‖x₁ - x_p‖ < c_lip * r₁ := by linarith
      have hx₁_close : ‖x₁ - x_p‖ < r₁ := lt_of_mul_lt_mul_left hmul_lt (le_of_lt hc_lip)
      exact ⟨x₁, hx₁, hx₁_close, hDeckEqToF₀ x' hx' x₁ hx₁ hΨ'_D hΨx₁.symm⟩

  exact ⟨F₀, cells_F₀, hCont_F₀, hMaps_F₀, hPart_F₀, hAff_F₀, hProp_F₀, hRim_F₀, hEss_F₀,
    hLoc_F₀, hNoTriple_F₀, hSingEq_F₀, hCirInt_F₀⟩

