import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.TorusShell.Part27

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem csus_eps0_star_ray_homeo : ∀ (V_out O_sub : Set R3) (Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ η₀ sgn : ℝ) (K : List AnnTri3)
      (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ) (S : List AnnTri3),
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      (sgn = 1 ∨ sgn = -1) →
      0 < η₀ →
      η₀ ≤ 1 / 1024 →
      (let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
       let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
       let K₁ := sdCombMan K₀
       let V_S₁ := csus_VS1 K₀ V_S₀
       let Ψ_K := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
       let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
       let π₀ := csus_pi0Fn K₀ V_S₀
       let ρ_out := csus_rhoOutFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
       let ε₀ := η₀ / 3
       let S_eps := {z : R3 | z ∈ W_core ∧ csus_f2 K₀ V_S₀ z = ε₀ ∧ 0 < sgn * Φ_bic z}
       F_core ⊆ W_core →
       K₁.geomMap '' K₁.carrier = W_core →
       (∀ y ∈ W_core, csus_baryCoords K₀ y ∈ K₁.carrier ∧
         K₁.geomMap (csus_baryCoords K₀ y) = y) →
       (∀ w ∈ K₁.carrier, csus_baryCoords K₀ (K₁.geomMap w) = w) →
       (∀ (p q : R3) (σ : Finset (Fin K₀.n)) (t : ℝ),
         p ∈ F_core →
         σ ∈ sdVertFinset K₀ →
         σ ⊆ V_S₀ →
         (∀ u : Fin K₁.n, 0 < csus_baryCoords K₀ p u → sdSimplexDef K₀ u ⊆ σ) →
         q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ →
         t ∈ Set.Ioo (0 : ℝ) 1 →
         let z := (1 - t) • p + t • q
         z ∈ W_core ∧
         csus_baryCoords K₀ z = (1 - t) • csus_baryCoords K₀ p + t • csus_baryCoords K₀ q ∧
         csus_f2 K₀ V_S₀ z = t ∧
         π₀ z = p ∧
         Φ_bic z = sgn * Ψ_K z ∧
         0 < sgn * Φ_bic z ∧
         ∃ t₁ ∈ K₁.tets,
           csus_baryCoords K₀ p ∈ simplexCarrier K₁.n (tetFinset t₁) ∧
           csus_baryCoords K₀ q ∈ simplexCarrier K₁.n (tetFinset t₁) ∧
           csus_baryCoords K₀ z ∈ simplexCarrier K₁.n (tetFinset t₁)) →
       (∀ z ∈ W_core,
         let t := csus_f2 K₀ V_S₀ z
         t ∈ Set.Ioo (0 : ℝ) 1 →
         0 < sgn * Φ_bic z →
         let p := π₀ z
         let q := p + t⁻¹ • (z - p)
         p ∈ F_core ∧
         z = (1 - t) • p + t • q ∧
         ∃ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ ∧
           (∃ u : Fin K₁.n, 0 < csus_baryCoords K₀ p u ∧ sdSimplexDef K₀ u = σ) ∧
           (∀ u : Fin K₁.n, 0 < csus_baryCoords K₀ p u → sdSimplexDef K₀ u ⊆ σ) ∧
           q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ) →
       (∀ t₁ ∈ K₁.tets, 0 < det3Vec (K₁.pos t₁.2.1 - K₁.pos t₁.1)
         (K₁.pos t₁.2.2.1 - K₁.pos t₁.1) (K₁.pos t₁.2.2.2 - K₁.pos t₁.1)) →
       (∀ w ∈ K₁.carrier, K₁.geomMap w ∈ F_core ↔ ∀ u : Fin K₁.n, 0 < w u → u ∈ V_S₁) →
       (∀ u ∈ V_S₁,
         let z := K₁.pos u
         (plTorusDist (Φ_col z) ≤ csus_rB r₁' δ_col ∨
           csus_rC r₂' δ_col ≤ plTorusDist (Φ_col z)) →
         3 / 2 ≤ (Φ_col z) 0 ∧ (Φ_col z) 1 = c) →
       (∀ u ∈ Finset.univ \ V_S₁,
         let z := K₁.pos u
         0 ≤ (Φ_col z) 0 →
         (plTorusDist (Φ_col z) ≤ csus_rB r₁' δ_col ∨
           csus_rC r₂' δ_col ≤ plTorusDist (Φ_col z)) →
         4 * η₀ ≤ |(Φ_col z) 1 - c| ∧
           ((sdSimplexDef K₀ u ∩ V_S₀).Nonempty →
             0 < sideOfSimp (sdSimplexDef K₀ u) * ((Φ_col z) 1 - c))) →
       (∀ t₁ ∈ K₁.tets,
         let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
         (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (polyCellSet (tetCell T))) ∧
         (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r (polyCellSet (tetCell T))) ∧
         (∃ g_th : R3 →ᵃ[ℝ] ℝ, Set.EqOn (csus_theta Φ_col r₁' r₂' δ_col) g_th (polyCellSet (tetCell T)) ∧
           ∀ y₁ ∈ polyCellSet (tetCell T), ∀ y₂ ∈ polyCellSet (tetCell T),
             |g_th y₁ - g_th y₂| ≤ 1 / 5) ∧
         ((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 ≤ 0) ∨
          (∀ y ∈ polyCellSet (tetCell T), 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 0 ≤ 1) ∨
          (∀ y ∈ polyCellSet (tetCell T), 1 ≤ (Φ_col y) 0)) ∧
         (∀ r_cut ∈ ([r₁, r₁', csus_rA r₁' δ_col, csus_rB r₁' δ_col,
                      csus_rC r₂' δ_col, csus_rD r₂' δ_col, r₂', r₂] : List ℝ),
           (∀ y ∈ polyCellSet (tetCell T), plTorusDist (Φ_col y) ≤ r_cut) ∨
           (∀ y ∈ polyCellSet (tetCell T), r_cut ≤ plTorusDist (Φ_col y)))) →
       ContinuousOn (csus_f2 K₀ V_S₀) W_core →
       (∀ y ∈ W_core, 0 ≤ csus_f2 K₀ V_S₀ y ∧ csus_f2 K₀ V_S₀ y ≤ Ψ_K y ∧ Ψ_K y ≤ 1) →
       (∀ y ∈ W_core, Ψ_K y = 0 ↔ y ∈ F_core) →
       (∀ y ∈ W_core, Ψ_K y ≤ 3 / 4 → |Φ_bic y| = Ψ_K y) →
       ContinuousOn π₀ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 1 / 2} →
       ContinuousOn ρ_out (W_core \ F_core) →
       Set.MapsTo ρ_out (W_core \ F_core) {y : R3 | y ∈ W_core ∧ 1 / 2 ≤ Ψ_K y} →
       (∀ y ∈ W_core, Ψ_K y ≤ 1 / 2 → 0 < Φ_bic y →
         Ψ_K (ρ_out y) = 1 / 2 ∧ Φ_bic (ρ_out y) = 1 / 2 ∧ π₀ (ρ_out y) = π₀ y) →
       (∀ y ∈ W_core, Ψ_K y ≤ 1 / 2 → Φ_bic y < 0 →
         Ψ_K (ρ_out y) = 1 / 2 ∧ Φ_bic (ρ_out y) = -(1 / 2) ∧ π₀ (ρ_out y) = π₀ y) →
       annSurfCarrier S = {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * (1 / 2)} →
       ∃ inv_ε : R3 → R3,
         ContinuousOn ρ_out S_eps ∧
         Set.MapsTo ρ_out S_eps (annSurfCarrier S) ∧
         ContinuousOn inv_ε (annSurfCarrier S) ∧
         Set.MapsTo inv_ε (annSurfCarrier S) S_eps ∧
         (∀ z ∈ S_eps, inv_ε (ρ_out z) = z ∧ π₀ (ρ_out z) = π₀ z) ∧
         (∀ y ∈ annSurfCarrier S, ρ_out (inv_ε y) = y ∧ π₀ (inv_ε y) = π₀ y)) :=
by
  classical
  intro V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ sgn K K₀ V_S₀ sideOfSimp S
    hMaps_Φcol hc hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_hi hr₂'_lo hr₂'_r₂ hr₂_hi
    hsgn hη₀_pos hη₀_le
  dsimp only
  intro hFcore_sub hK1_img hBary_right hBary_left hJoin_fwd hJoin_rev
    hK1_det hK1_full hVS1_col hOut_col hTet_sub hCont_f2 hf2_bounds
    hPsi_zero hBic_abs hCont_pi0 hCont_rho hMaps_rho hRay_pos hRay_neg hCarr_S

  let W_core : Set R3 := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core : Set R3 :=
    {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let K₁ : CombMan3 := sdCombMan K₀
  let V_S₁ : Finset (Fin K₁.n) := csus_VS1 K₀ V_S₀
  let Ψ_K : R3 → ℝ := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let Φ_bic : R3 → ℝ := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
  let π₀ : R3 → R3 := csus_pi0Fn K₀ V_S₀
  let ρ_out : R3 → R3 := csus_rhoOutFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let ε₀ : ℝ := η₀ / 3
  let S_eps : Set R3 := {z : R3 | z ∈ W_core ∧ csus_f2 K₀ V_S₀ z = ε₀ ∧ 0 < sgn * Φ_bic z}
  let r_a : ℝ := csus_rA r₁' δ_col
  let r_b : ℝ := csus_rB r₁' δ_col
  let r_c : ℝ := csus_rC r₂' δ_col
  let r_d : ℝ := csus_rD r₂' δ_col

  
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hε₀_lt_half : ε₀ < 1 / 2 := by dsimp [ε₀]; linarith
  have hε₀_Ioo : ε₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε₀_pos, by linarith⟩
  have hε₀_ne : ε₀ ≠ 0 := ne_of_gt hε₀_pos
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num

  have hrba_pos : 0 < r_b - r_a := by dsimp [r_a, r_b, csus_rA, csus_rB]; linarith
  have hrdc_pos : 0 < r_d - r_c := by dsimp [r_c, r_d, csus_rC, csus_rD]; linarith

  have hTheta_nonneg : ∀ y : R3, 0 ≤ csus_theta Φ_col r₁' r₂' δ_col y := fun y =>
    le_min zero_le_one (le_min (le_max_left 0 _) (le_max_left 0 _))
  have hTheta_le_one : ∀ y : R3, csus_theta Φ_col r₁' r₂' δ_col y ≤ 1 := fun y =>
    min_le_left 1 _

  have hTheta_mid : ∀ y : R3,
      r_b ≤ plTorusDist (Φ_col y) → plTorusDist (Φ_col y) ≤ r_c →
      csus_theta Φ_col r₁' r₂' δ_col y = 1 := by
    intro y hlo hhi
    refine le_antisymm (hTheta_le_one y) ?_
    unfold csus_theta
    change 1 ≤ min 1 (min (max 0 ((plTorusDist (Φ_col y) - r_a) / (r_b - r_a)))
      (max 0 ((r_d - plTorusDist (Φ_col y)) / (r_d - r_c))))
    have h1 : 1 ≤ (plTorusDist (Φ_col y) - r_a) / (r_b - r_a) :=
      (one_le_div hrba_pos).mpr (by linarith)
    have h2 : 1 ≤ (r_d - plTorusDist (Φ_col y)) / (r_d - r_c) :=
      (one_le_div hrdc_pos).mpr (by linarith)
    exact le_min le_rfl (le_min (le_trans h1 (le_max_right 0 _)) (le_trans h2 (le_max_right 0 _)))

  have hShell_y1 : ∀ y ∈ W_core, |(Φ_col y) 1 - c| < 3 := by
    intro y hy
    have hsh : Φ_col y ∈ plTorusShell (1 / 4) (1 / 2) := hMaps_Φcol hy.1
    have hdist : max (|max (|(Φ_col y) 0|) (|(Φ_col y) 1|) - 2|) (|(Φ_col y) 2|) ≤ 1 / 2 := hsh.2
    have h1 : |max (|(Φ_col y) 0|) (|(Φ_col y) 1|) - 2| ≤ 1 / 2 :=
      le_trans (le_max_left _ _) hdist
    have hm : max (|(Φ_col y) 0|) (|(Φ_col y) 1|) ≤ 5 / 2 := by
      linarith [(abs_le.mp h1).2]
    have hy1_abs : |(Φ_col y) 1| ≤ 5 / 2 := le_trans (le_max_right _ _) hm
    rcases abs_le.mp hy1_abs with ⟨hy1_lo, hy1_hi⟩
    rcases hc with ⟨hc_lo, hc_hi⟩
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

  
  have hConv_cell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hpx := mul_le_mul_of_nonneg_left (hx p hp) ha
    have hpy := mul_le_mul_of_nonneg_left (hy p hp) hb
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 := add_le_add hpx hpy
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hCross_inner : ∀ u v w : R3, inner ℝ (crossR3 u v) w = det3Vec w u v := by
    intro u v w
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [crossR3, BraidClosure.mkR3, det3Vec]
    ring

  have hDet_zero0 : ∀ u v : R3, det3Vec 0 u v = 0 := by
    intro u v; simp [det3Vec]
  have hDet_eq12 : ∀ a b : R3, det3Vec a a b = 0 := by
    intro a b; unfold det3Vec; ring
  have hDet_eq13 : ∀ a b : R3, det3Vec a b a = 0 := by
    intro a b; unfold det3Vec; ring
  have hDet_cyc1 : ∀ a b c : R3, det3Vec b c a = det3Vec a b c := by
    intro a b c; unfold det3Vec; ring
  have hDet_cyc2 : ∀ a b c : R3, det3Vec c a b = det3Vec a b c := by
    intro a b c; unfold det3Vec; ring

  have hMem_tetCell : ∀ (T : Tet3) (v : R3),
      v ∈ polyCellSet (tetCell T) ↔
        0 ≤ inner ℝ (tetNormal1 T) (v - T.1) ∧
        0 ≤ inner ℝ (tetNormal2 T) (v - T.1) ∧
        0 ≤ inner ℝ (tetNormal3 T) (v - T.1) ∧
        inner ℝ (tetNormal1 T) (v - T.1) + inner ℝ (tetNormal2 T) (v - T.1) +
          inner ℝ (tetNormal3 T) (v - T.1) ≤ tetDet T := by
    intro T v
    simp only [polyCellSet, tetCell, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    have h1 : inner ℝ (-tetNormal1 T) v ≤ inner ℝ (-tetNormal1 T) T.1 ↔
        0 ≤ inner ℝ (tetNormal1 T) (v - T.1) := by
      rw [inner_neg_left, inner_neg_left, inner_sub_right]
      constructor <;> intro h <;> linarith
    have h2 : inner ℝ (-tetNormal2 T) v ≤ inner ℝ (-tetNormal2 T) T.1 ↔
        0 ≤ inner ℝ (tetNormal2 T) (v - T.1) := by
      rw [inner_neg_left, inner_neg_left, inner_sub_right]
      constructor <;> intro h <;> linarith
    have h3 : inner ℝ (-tetNormal3 T) v ≤ inner ℝ (-tetNormal3 T) T.1 ↔
        0 ≤ inner ℝ (tetNormal3 T) (v - T.1) := by
      rw [inner_neg_left, inner_neg_left, inner_sub_right]
      constructor <;> intro h <;> linarith
    have h4 : inner ℝ (tetNormal0 T) v ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T ↔
        inner ℝ (tetNormal1 T) (v - T.1) + inner ℝ (tetNormal2 T) (v - T.1) +
          inner ℝ (tetNormal3 T) (v - T.1) ≤ tetDet T := by
      unfold tetNormal0
      rw [inner_add_left, inner_add_left, inner_add_left, inner_add_left,
          inner_sub_right, inner_sub_right, inner_sub_right]
      constructor <;> intro h <;> linarith
    rw [h1, h2, h3, h4]

  have hTet_verts : ∀ T : Tet3, 0 < tetDet T →
      T.1 ∈ polyCellSet (tetCell T) ∧
      T.2.1 ∈ polyCellSet (tetCell T) ∧
      T.2.2.1 ∈ polyCellSet (tetCell T) ∧
      T.2.2.2 ∈ polyCellSet (tetCell T) := by
    intro T hDet
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hMem_tetCell, sub_self]
      unfold tetNormal1 tetNormal2 tetNormal3
      rw [hCross_inner, hCross_inner, hCross_inner, hDet_zero0, hDet_zero0, hDet_zero0]
      exact ⟨le_rfl, le_rfl, le_rfl, by linarith⟩
    · rw [hMem_tetCell]
      unfold tetNormal1 tetNormal2 tetNormal3 tetDet
      rw [hCross_inner, hCross_inner, hCross_inner, hDet_eq13, hDet_eq12]
      exact ⟨le_of_lt hDet, le_rfl, le_rfl, by linarith⟩
    · rw [hMem_tetCell]
      unfold tetNormal1 tetNormal2 tetNormal3 tetDet
      rw [hCross_inner, hCross_inner, hCross_inner, hDet_eq12, hDet_cyc1, hDet_eq13]
      exact ⟨le_rfl, le_of_lt hDet, le_rfl, by linarith⟩
    · rw [hMem_tetCell]
      unfold tetNormal1 tetNormal2 tetNormal3 tetDet
      rw [hCross_inner, hCross_inner, hCross_inner, hDet_eq13, hDet_eq12, hDet_cyc2]
      exact ⟨le_rfl, le_rfl, le_of_lt hDet, by linarith⟩

  have hPos_in_Δ : ∀ t₁ ∈ K₁.tets, ∀ u ∈ tetFinset t₁,
      K₁.pos u ∈ polyCellSet (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) := by
    intro t₁ ht₁ u hu
    have hDet : 0 < tetDet (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2) :=
      hK1_det t₁ ht₁
    obtain ⟨hv0, hv1, hv2, hv3⟩ := hTet_verts _ hDet
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3

  have hGeom_in_Δ : ∀ t₁ ∈ K₁.tets, ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁),
      K₁.geomMap w = (∑ u ∈ tetFinset t₁, w u • K₁.pos u) ∧
      (∑ u ∈ tetFinset t₁, w u = 1) ∧
      K₁.geomMap w ∈ polyCellSet (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) := by
    intro t₁ ht₁ w hw
    rcases hw with ⟨hw_nn, hw_sum, hw_supp⟩
    have hgm_eq : K₁.geomMap w = ∑ u ∈ tetFinset t₁, w u • K₁.pos u := by
      unfold CombMan3.geomMap
      exact (Finset.sum_subset (Finset.subset_univ (tetFinset t₁))
        (fun u _ hu => by rw [hw_supp u hu, zero_smul])).symm
    have hsum_eq : ∑ u ∈ tetFinset t₁, w u = 1 := by
      rw [← hw_sum]
      exact Finset.sum_subset (Finset.subset_univ (tetFinset t₁)) (fun u _ hu => hw_supp u hu)
    refine ⟨hgm_eq, hsum_eq, ?_⟩
    rw [hgm_eq]
    exact (hConv_cell _).sum_mem (fun u _ => hw_nn u) hsum_eq (hPos_in_Δ t₁ ht₁)

  have hAff_seg : ∀ {Δ : Set R3} {g : R3 → ℝ} {L : R3 →ₗ[ℝ] ℝ} {c₀ : ℝ},
      (∀ y ∈ Δ, g y = L y + c₀) →
      ∀ {p q : R3} (t : ℝ), p ∈ Δ → q ∈ Δ → (1 - t) • p + t • q ∈ Δ →
        g ((1 - t) • p + t • q) = (1 - t) * g p + t * g q := by
    intro Δ g L c₀ hg p q t hp hq hz
    rw [hg _ hz, hg _ hp, hg _ hq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring

  have hAff_bary : ∀ {Δ : Set R3} {g : R3 → ℝ} {L : R3 →ₗ[ℝ] ℝ} {c₀ : ℝ},
      (∀ y ∈ Δ, g y = L y + c₀) →
      ∀ (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (w : Fin K₁.n → ℝ),
        t₁ ∈ K₁.tets → w ∈ simplexCarrier K₁.n (tetFinset t₁) →
        (∀ u ∈ tetFinset t₁, K₁.pos u ∈ Δ) → K₁.geomMap w ∈ Δ →
        g (K₁.geomMap w) = ∑ u ∈ tetFinset t₁, w u * g (K₁.pos u) := by
    intro Δ g L c₀ hg t₁ w ht₁ hw hpos hgm
    obtain ⟨hgm_eq, hw_sum, _⟩ := hGeom_in_Δ t₁ ht₁ w hw
    rw [hg _ hgm, hgm_eq, map_sum]
    have hc₀ : c₀ = (∑ u ∈ tetFinset t₁, w u) * c₀ := by rw [hw_sum, one_mul]
    rw [hc₀, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [map_smul, smul_eq_mul, hg _ (hpos u hu)]
    ring

  
  have hMasterRay : ∀ (p q : R3) (σ : Finset (Fin K₀.n)),
      p ∈ F_core →
      σ ∈ sdVertFinset K₀ →
      σ ⊆ V_S₀ →
      (∀ u : Fin K₁.n, 0 < csus_baryCoords K₀ p u → sdSimplexDef K₀ u ⊆ σ) →
      q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ →
      let r_ray : ℝ → R3 := fun t => (1 - t) • p + t • q
      (∀ t ∈ Set.Ioc (0 : ℝ) ε₀, Ψ_K (r_ray t) < 1 / 2) ∧
      (∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t₂ ∈ Set.Ioo (0 : ℝ) 1,
        t₁ < t₂ → Ψ_K (r_ray t₂) < 1 → Ψ_K (r_ray t₁) < Ψ_K (r_ray t₂)) ∧
      (∃ s' ∈ Set.Ioo (0 : ℝ) 1, ρ_out (r_ray ε₀) = r_ray s') := by
    intro p q σ hp hσ hσ_sub hsupp_p hq
    dsimp only
    let r_ray : ℝ → R3 := fun t => (1 - t) • p + t • q
    let w_p : Fin K₁.n → ℝ := csus_baryCoords K₀ p
    let w_q : Fin K₁.n → ℝ := csus_baryCoords K₀ q

    have hp_W : p ∈ W_core := hFcore_sub hp
    obtain ⟨hw_p_carr, hgeom_wp⟩ := hBary_right p hp_W
    have hsupp_VS1 : ∀ u : Fin K₁.n, 0 < w_p u → u ∈ V_S₁ :=
      (hK1_full w_p hw_p_carr).mp (by rwa [hgeom_wp])

    rcases hq with ⟨w_q', hw_q'_carr, hw_q'_supp, hw_q'_geom⟩
    have hq_mem : q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ :=
      ⟨w_q', hw_q'_carr, hw_q'_supp, hw_q'_geom⟩
    have hq_W : q ∈ W_core := by
      dsimp [W_core]
      rw [← hK1_img]
      exact ⟨w_q', hw_q'_carr, hw_q'_geom⟩
    have hw_q_eq : w_q = w_q' := by
      dsimp [w_q]
      rw [← hw_q'_geom]
      exact hBary_left w_q' hw_q'_carr
    have hgeom_wq : K₁.geomMap w_q = q := by rw [hw_q_eq, hw_q'_geom]
    have hsupp_wq : ∀ v : Fin K₁.n, 0 < w_q v → v ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ := by
      rw [hw_q_eq]; exact hw_q'_supp

    obtain ⟨_, _, _, _, _, _, t₁, ht₁, hw_p_tet, hw_q_tet, _⟩ :=
      hJoin_fwd p q σ (1 / 2) hp hσ hσ_sub hsupp_p hq_mem ⟨by norm_num, by norm_num⟩

    let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
    let Δ_T : Set R3 := polyCellSet (tetCell T)

    obtain ⟨_, hsum_wp, hp_Δ_raw⟩ := hGeom_in_Δ t₁ ht₁ w_p hw_p_tet
    have hp_Δ : p ∈ Δ_T := by rwa [hgeom_wp] at hp_Δ_raw
    obtain ⟨_, hsum_wq, hq_Δ_raw⟩ := hGeom_in_Δ t₁ ht₁ w_q hw_q_tet
    have hq_Δ : q ∈ Δ_T := by rwa [hgeom_wq] at hq_Δ_raw

    have hray_Δ : ∀ t ∈ Set.Icc (0 : ℝ) 1, r_ray t ∈ Δ_T := fun t ht =>
      hConv_cell (tetCell T) hp_Δ hq_Δ (by linarith [ht.2]) ht.1 (by ring)

    have hray_join : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        r_ray t ∈ W_core ∧ csus_f2 K₀ V_S₀ (r_ray t) = t ∧ π₀ (r_ray t) = p := by
      intro t ht
      obtain ⟨hz_W, _, hf2_z, hpi0_z, _, _, _⟩ := hJoin_fwd p q σ t hp hσ hσ_sub hsupp_p hq_mem ht
      exact ⟨hz_W, hf2_z, hpi0_z⟩

    obtain ⟨⟨A, hEq_A⟩, _, ⟨g_th, hEq_th, hLip_th⟩, hPhi0_tri, hRcut⟩ := hTet_sub t₁ ht₁

    have hDichot : (∀ y ∈ Δ_T, r_b ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r_c) ∨
        ((∀ y ∈ Δ_T, plTorusDist (Φ_col y) ≤ r_b) ∨ (∀ y ∈ Δ_T, r_c ≤ plTorusDist (Φ_col y))) := by
      have hrb_mem : r_b ∈ ([r₁, r₁', csus_rA r₁' δ_col, csus_rB r₁' δ_col,
          csus_rC r₂' δ_col, csus_rD r₂' δ_col, r₂', r₂] : List ℝ) := by simp [r_b]
      have hrc_mem : r_c ∈ ([r₁, r₁', csus_rA r₁' δ_col, csus_rB r₁' δ_col,
          csus_rC r₂' δ_col, csus_rD r₂' δ_col, r₂', r₂] : List ℝ) := by simp [r_c]
      rcases hRcut r_b hrb_mem with hle_b | hge_b
      · exact Or.inr (Or.inl hle_b)
      · rcases hRcut r_c hrc_mem with hle_c | hge_c
        · exact Or.inl (fun y hy => ⟨hge_b y hy, hle_c y hy⟩)
        · exact Or.inr (Or.inr hge_c)

    rcases hDichot with hRegM | hRegC
    · 
      have hTheta_one_Δ : ∀ y ∈ Δ_T, csus_theta Φ_col r₁' r₂' δ_col y = 1 :=
        fun y hy => hTheta_mid y (hRegM y hy).1 (hRegM y hy).2
      have hΨ_eq_t : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Ψ_K (r_ray t) = t := by
        intro t ht
        have hf2_t : csus_f2 K₀ V_S₀ (r_ray t) = t := (hray_join t ht).2.1
        have hth_t : csus_theta Φ_col r₁' r₂' δ_col (r_ray t) = 1 :=
          hTheta_one_Δ (r_ray t) (hray_Δ t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
        change csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ (r_ray t) = t
        unfold csus_psiFn
        dsimp only
        rw [hf2_t]
        split_ifs with hcz
        · rw [hth_t]
          have hf1_le : min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * t)
              (|(Φ_col (r_ray t)) 1 - c| / (2 * η₀)) - 1 ≤ t := by
            have hle := min_le_left ((3 / 4 : ℝ) + (1 / 2 : ℝ) * t)
              (|(Φ_col (r_ray t)) 1 - c| / (2 * η₀))
            linarith [ht.1]
          rw [max_eq_right hf1_le, min_eq_right (le_of_lt ht.2)]
        · rfl
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_lt ht.2 hε₀_Ioo.2⟩
        rw [hΨ_eq_t t ht_Ioo]
        exact lt_of_le_of_lt ht.2 hε₀_lt_half
      · intro s₁ hs₁ s₂ hs₂ hlt _
        rw [hΨ_eq_t s₁ hs₁, hΨ_eq_t s₂ hs₂]
        exact hlt
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        let z : R3 := r_ray ε₀
        have hΨ_z : csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ z < 1 / 2 := by
          change Ψ_K z < 1 / 2
          rw [hΨ_eq_t ε₀ hε₀_Ioo]
          exact hε₀_lt_half
        obtain ⟨_, hf2_z, hpi0_z⟩ := hray_join ε₀ hε₀_Ioo
        have hpi0_z' : csus_pi0Fn K₀ V_S₀ z = p := hpi0_z
        have hscale_eq : p + (1 / (2 * ε₀)) • (z - p) = r_ray (1 / 2) := by
          have hz_sub : z - p = ε₀ • (q - p) := by dsimp [z, r_ray]; module
          rw [hz_sub, smul_smul, show (1 / (2 * ε₀)) * ε₀ = (1 / 2 : ℝ) by field_simp [hε₀_ne]]
          dsimp [r_ray]
          module
        change csus_rhoOutFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ z = r_ray (1 / 2)
        unfold csus_rhoOutFn
        dsimp only
        rw [if_neg (not_le.mpr hΨ_z), hpi0_z', hf2_z]
        split_ifs with hcz
        · have hth_p : csus_theta Φ_col r₁' r₂' δ_col p = 1 := hTheta_one_Δ p hp_Δ
          have hth_z : csus_theta Φ_col r₁' r₂' δ_col z = 1 :=
            hTheta_one_Δ z (hray_Δ ε₀ ⟨le_of_lt hε₀_pos, le_of_lt hε₀_Ioo.2⟩)
          rw [hth_p, hth_z, sub_self, sub_zero]
          have hb1 : (1 - 1 / 4 : ℝ) / ((1 / 2) * ε₀) = 3 / (2 * ε₀) := by
            field_simp [hε₀_ne]; ring
          rw [hb1]
          have hle_sc : 1 / (2 * ε₀) ≤
              max (3 / (2 * ε₀)) ((1 / 2 + 1) / (|(Φ_col z) 1 - c| / (2 * η₀) - 0)) := by
            refine le_trans ?_ (le_max_left _ _)
            exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
          rw [min_eq_left hle_sc]
          exact hscale_eq
        · exact hscale_eq

    · 
      have hRad_Δ : ∀ y ∈ Δ_T, plTorusDist (Φ_col y) ≤ r_b ∨ r_c ≤ plTorusDist (Φ_col y) := by
        intro y hy
        rcases hRegC with hle | hge
        · exact Or.inl (hle y hy)
        · exact Or.inr (hge y hy)

      let L_A : Fin 3 → (R3 →ₗ[ℝ] ℝ) := fun i =>
        { toFun := fun x => (A.linear x) i
          map_add' := fun x y => by simp [PiLp.add_apply]
          map_smul' := fun r x => by simp [PiLp.smul_apply] }
      have hPhi_aff : ∀ (i : Fin 3) (y : R3), y ∈ Δ_T → (Φ_col y) i = L_A i y + (A 0) i := by
        intro i y hy
        rw [hEq_A hy]
        have hd := congr_fun (AffineMap.decomp A) y
        change (A y) i = (A.linear y) i + (A 0) i
        rw [hd]
        simp [PiLp.add_apply]

      have hp_col0 : 3 / 2 ≤ (Φ_col p) 0 := by
        have hsum_p0 : (Φ_col p) 0 = ∑ u ∈ tetFinset t₁, w_p u * (Φ_col (K₁.pos u)) 0 := by
          rw [← hgeom_wp]
          exact hAff_bary (hPhi_aff 0) t₁ w_p ht₁ hw_p_tet (hPos_in_Δ t₁ ht₁)
            (by rwa [hgeom_wp])
        rw [hsum_p0]
        calc (3 / 2 : ℝ) = (∑ u ∈ tetFinset t₁, w_p u) * (3 / 2) := by rw [hsum_wp, one_mul]
          _ = ∑ u ∈ tetFinset t₁, w_p u * (3 / 2) := Finset.sum_mul _ _ _
          _ ≤ ∑ u ∈ tetFinset t₁, w_p u * (Φ_col (K₁.pos u)) 0 := by
              refine Finset.sum_le_sum fun u hu => ?_
              rcases eq_or_lt_of_le (hw_p_tet.1 u) with h0 | hpos
              · dsimp [w_p]; rw [← h0, zero_mul, zero_mul]
              · have hu_VS1 : u ∈ V_S₁ := hsupp_VS1 u hpos
                have hu_col := hVS1_col u hu_VS1 (hRad_Δ (K₁.pos u) (hPos_in_Δ t₁ ht₁ u hu))
                exact mul_le_mul_of_nonneg_left hu_col.1 (le_of_lt hpos)

      have hp_col1 : (Φ_col p) 1 = c := by
        have hsum_p1 : (Φ_col p) 1 = ∑ u ∈ tetFinset t₁, w_p u * (Φ_col (K₁.pos u)) 1 := by
          rw [← hgeom_wp]
          exact hAff_bary (hPhi_aff 1) t₁ w_p ht₁ hw_p_tet (hPos_in_Δ t₁ ht₁)
            (by rwa [hgeom_wp])
        rw [hsum_p1]
        have hcongr : (∑ u ∈ tetFinset t₁, w_p u * (Φ_col (K₁.pos u)) 1) =
            ∑ u ∈ tetFinset t₁, w_p u * c := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rcases eq_or_lt_of_le (hw_p_tet.1 u) with h0 | hpos
          · dsimp [w_p]; rw [← h0, zero_mul, zero_mul]
          · have hu_VS1 : u ∈ V_S₁ := hsupp_VS1 u hpos
            have hu_col := hVS1_col u hu_VS1 (hRad_Δ (K₁.pos u) (hPos_in_Δ t₁ ht₁ u hu))
            rw [hu_col.2]
        rw [hcongr, ← Finset.sum_mul, hsum_wp, one_mul]

      have hPhi0_ge1 : ∀ y ∈ Δ_T, 1 ≤ (Φ_col y) 0 := by
        rcases hPhi0_tri with hle0 | h01 | hge1
        · exfalso; linarith [hle0 p hp_Δ]
        · exfalso; linarith [(h01 p hp_Δ).2]
        · exact hge1

      have hInCZ : ∀ y ∈ Δ_T, csus_inCollarZone Φ_col r₁' r₂' δ_col y :=
        fun y hy => ⟨by linarith [hPhi0_ge1 y hy], hRad_Δ y hy⟩

      have hq_sep : 4 * η₀ ≤ |(Φ_col q) 1 - c| := by
        have hsum_q1 : (Φ_col q) 1 = ∑ v ∈ tetFinset t₁, w_q v * (Φ_col (K₁.pos v)) 1 := by
          rw [← hgeom_wq]
          exact hAff_bary (hPhi_aff 1) t₁ w_q ht₁ hw_q_tet (hPos_in_Δ t₁ ht₁)
            (by rwa [hgeom_wq])
        have hlin_q : sgn * ((Φ_col q) 1 - c) =
            ∑ v ∈ tetFinset t₁, w_q v * (sgn * ((Φ_col (K₁.pos v)) 1 - c)) := by
          have hc_eq : c = ∑ v ∈ tetFinset t₁, w_q v * c := by
            rw [← Finset.sum_mul, hsum_wq, one_mul]
          calc sgn * ((Φ_col q) 1 - c)
              = sgn * ((∑ v ∈ tetFinset t₁, w_q v * (Φ_col (K₁.pos v)) 1) -
                  (∑ v ∈ tetFinset t₁, w_q v * c)) := by
                    rw [← hsum_q1, ← hc_eq]
            _ = sgn * (∑ v ∈ tetFinset t₁, (w_q v * (Φ_col (K₁.pos v)) 1 - w_q v * c)) := by
                  rw [Finset.sum_sub_distrib]
            _ = ∑ v ∈ tetFinset t₁, sgn * (w_q v * (Φ_col (K₁.pos v)) 1 - w_q v * c) :=
                  Finset.mul_sum _ _ _
            _ = ∑ v ∈ tetFinset t₁, w_q v * (sgn * ((Φ_col (K₁.pos v)) 1 - c)) := by
                  refine Finset.sum_congr rfl fun v _ => ?_; ring
        have hle_sgn : 4 * η₀ ≤ sgn * ((Φ_col q) 1 - c) := by
          rw [hlin_q]
          calc 4 * η₀ = (∑ v ∈ tetFinset t₁, w_q v) * (4 * η₀) := by rw [hsum_wq, one_mul]
            _ = ∑ v ∈ tetFinset t₁, w_q v * (4 * η₀) := Finset.sum_mul _ _ _
            _ ≤ ∑ v ∈ tetFinset t₁, w_q v * (sgn * ((Φ_col (K₁.pos v)) 1 - c)) := by
                refine Finset.sum_le_sum fun v hv => ?_
                rcases eq_or_lt_of_le (hw_q_tet.1 v) with h0 | hpos
                · dsimp [w_q]; rw [← h0, zero_mul, zero_mul]
                · have hv_blk : v ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ := hsupp_wq v hpos
                  simp only [csus_blockVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv_blk
                  rcases hv_blk with ⟨_, ⟨x₀, hx₀⟩, hv_notsub, hv_side⟩
                  have hx₀_pair : x₀ ∈ sdSimplexDef K₀ v ∧ x₀ ∈ V_S₀ :=
                    (@Finset.mem_inter (Fin K₀.n) (fun a b => Classical.propDecidable (a = b))
                      x₀ (sdSimplexDef K₀ v) V_S₀).mp hx₀
                  have hv_out : v ∈ Finset.univ \ V_S₁ := by
                    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hv_in => ?_⟩
                    exact hv_notsub (Finset.mem_filter.mp hv_in).2
                  have hv_Δ : K₁.pos v ∈ Δ_T := hPos_in_Δ t₁ ht₁ v hv
                  obtain ⟨hv_abs, hv_pos_fn⟩ := hOut_col v hv_out
                    (by linarith [hPhi0_ge1 (K₁.pos v) hv_Δ]) (hRad_Δ (K₁.pos v) hv_Δ)
                  have hv_pos_sgn : 0 < sgn * ((Φ_col (K₁.pos v)) 1 - c) := by
                    have hp_raw := hv_pos_fn ⟨x₀, Finset.mem_inter.mpr hx₀_pair⟩
                    rwa [hv_side] at hp_raw
                  have hv_lin : 4 * η₀ ≤ sgn * ((Φ_col (K₁.pos v)) 1 - c) := by
                    have habs_eq : |sgn * ((Φ_col (K₁.pos v)) 1 - c)| =
                        |(Φ_col (K₁.pos v)) 1 - c| := by
                      rw [abs_mul, hsgn_abs, one_mul]
                    rw [abs_of_pos hv_pos_sgn] at habs_eq
                    linarith
                  exact mul_le_mul_of_nonneg_left hv_lin (le_of_lt hpos)
        calc 4 * η₀ ≤ sgn * ((Φ_col q) 1 - c) := hle_sgn
          _ ≤ |sgn * ((Φ_col q) 1 - c)| := le_abs_self _
          _ = |(Φ_col q) 1 - c| := by rw [abs_mul, hsgn_abs, one_mul]

      let G_q : ℝ := |(Φ_col q) 1 - c| / (2 * η₀)
      have hGq_ge2 : 2 ≤ G_q := (le_div_iff₀ (by linarith)).mpr (by linarith)
      have hGq_hi : 2 * η₀ * G_q < 3 := by
        have hmul : 2 * η₀ * G_q = |(Φ_col q) 1 - c| := by
          dsimp [G_q]; field_simp [ne_of_gt hη₀_pos]
        rw [hmul]
        exact hShell_y1 q hq_W

      let th_p : ℝ := csus_theta Φ_col r₁' r₂' δ_col p
      let δ_θ : ℝ := g_th q - g_th p
      have hth_p_nn : 0 ≤ th_p := hTheta_nonneg p
      have hgth_p : g_th p = th_p := (hEq_th hp_Δ).symm
      have hdth_le : δ_θ ≤ 1 / 5 := (abs_le.mp (hLip_th q hq_Δ p hp_Δ)).2

      have hTheta_aff : ∀ y ∈ Δ_T,
          csus_theta Φ_col r₁' r₂' δ_col y = g_th.linear y + g_th 0 := by
        intro y hy
        rw [hEq_th hy]
        exact congr_fun (AffineMap.decomp g_th) y

      have hTheta_ray : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          csus_theta Φ_col r₁' r₂' δ_col (r_ray t) = th_p + t * δ_θ := by
        intro t ht
        rw [hAff_seg hTheta_aff t hp_Δ hq_Δ (hray_Δ t ht), hEq_th hp_Δ, hEq_th hq_Δ]
        dsimp [th_p, δ_θ]
        rw [hgth_p]
        ring

      have hG1_ray : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          |(Φ_col (r_ray t)) 1 - c| / (2 * η₀) = t * G_q := by
        intro t ht
        have hy1_t : (Φ_col (r_ray t)) 1 = (1 - t) * (Φ_col p) 1 + t * (Φ_col q) 1 :=
          hAff_seg (hPhi_aff 1) t hp_Δ hq_Δ (hray_Δ t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
        have hsub_t : (Φ_col (r_ray t)) 1 - c = t * ((Φ_col q) 1 - c) := by
          rw [hy1_t, hp_col1]; ring
        rw [hsub_t, abs_mul, abs_of_pos ht.1, mul_div_assoc]

      let L₁ : ℝ → ℝ := fun t => 3 / 4 - th_p + (1 / 2 - δ_θ) * t
      let L₂ : ℝ → ℝ := fun t => -th_p + (G_q - δ_θ) * t

      have hΨ_ray_C : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          Ψ_K (r_ray t) = min 1 (max (min (L₁ t) (L₂ t)) t) := by
        intro t ht
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        have hf2_t : csus_f2 K₀ V_S₀ (r_ray t) = t := (hray_join t ht).2.1
        change csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ (r_ray t) = _
        unfold csus_psiFn
        dsimp only
        rw [if_pos (hInCZ (r_ray t) (hray_Δ t ht_Icc)), hf2_t, hG1_ray t ht,
            hTheta_ray t ht_Icc, ← min_sub_sub_right]
        have h1 : (3 / 4 : ℝ) + (1 / 2 : ℝ) * t - (th_p + t * δ_θ) = L₁ t := by dsimp [L₁]; ring
        have h2 : t * G_q - (th_p + t * δ_θ) = L₂ t := by dsimp [L₂]; ring
        rw [h1, h2]

      refine ⟨?_, ?_, ?_⟩
      · 
        intro t ht
        have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_lt ht.2 hε₀_Ioo.2⟩
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht_Ioo.2⟩
        rw [hΨ_ray_C t ht_Ioo]
        have hth_nn : 0 ≤ th_p + t * δ_θ := by
          rw [← hTheta_ray t ht_Icc]
          exact hTheta_nonneg (r_ray t)
        have hL2_le : L₂ t ≤ t * G_q := by dsimp [L₂]; linarith
        have htGq_lt : t * G_q < 1 / 2 := by
          have hmul1 : t * (2 * η₀ * G_q) < t * 3 := mul_lt_mul_of_pos_left hGq_hi ht.1
          have ht3 : t * 3 ≤ η₀ := by
            have ht_eps : t ≤ η₀ / 3 := ht.2
            linarith
          have hmul2 : (2 * η₀) * (t * G_q) < (2 * η₀) * (1 / 2) := by
            calc (2 * η₀) * (t * G_q) = t * (2 * η₀ * G_q) := by ring
              _ < t * 3 := hmul1
              _ ≤ η₀ := ht3
              _ = (2 * η₀) * (1 / 2) := by ring
          exact lt_of_mul_lt_mul_left hmul2 (by linarith)
        have hmin_lt : min (L₁ t) (L₂ t) < 1 / 2 :=
          lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt hL2_le htGq_lt)
        have hmax_lt : max (min (L₁ t) (L₂ t)) t < 1 / 2 :=
          max_lt hmin_lt (lt_of_le_of_lt ht.2 hε₀_lt_half)
        exact lt_of_le_of_lt (min_le_right 1 _) hmax_lt

      · 
        intro s₁ hs₁ s₂ hs₂ hlt hΨ_lt1
        rw [hΨ_ray_C s₁ hs₁, hΨ_ray_C s₂ hs₂]
        rw [hΨ_ray_C s₂ hs₂] at hΨ_lt1
        have hL1_lt : L₁ s₁ < L₁ s₂ := by
          have hpos : 0 < (1 / 2 - δ_θ) * (s₂ - s₁) := mul_pos (by linarith) (by linarith)
          dsimp [L₁]
          linarith
        have hL2_lt : L₂ s₁ < L₂ s₂ := by
          have hpos : 0 < (G_q - δ_θ) * (s₂ - s₁) := mul_pos (by linarith) (by linarith)
          dsimp [L₂]
          linarith
        have hmin_lt : min (L₁ s₁) (L₂ s₁) < min (L₁ s₂) (L₂ s₂) :=
          lt_min (lt_of_le_of_lt (min_le_left _ _) hL1_lt)
            (lt_of_le_of_lt (min_le_right _ _) hL2_lt)
        let M₁ : ℝ := max (min (L₁ s₁) (L₂ s₁)) s₁
        let M₂ : ℝ := max (min (L₁ s₂) (L₂ s₂)) s₂
        have hM_lt : M₁ < M₂ :=
          max_lt (lt_of_lt_of_le hmin_lt (le_max_left _ _))
            (lt_of_lt_of_le hlt (le_max_right _ _))
        have hM₂_lt1 : M₂ < 1 := by
          by_contra hge1
          have hle1 : 1 ≤ M₂ := not_lt.mp hge1
          have heq1 : min 1 M₂ = 1 := min_eq_left hle1
          change min 1 M₂ < 1 at hΨ_lt1
          linarith
        change min 1 M₁ < min 1 M₂
        rw [min_eq_right (le_of_lt (lt_trans hM_lt hM₂_lt1)), min_eq_right (le_of_lt hM₂_lt1)]
        exact hM_lt

      · 
        let z : R3 := r_ray ε₀
        have hz_Δ : z ∈ Δ_T := hray_Δ ε₀ ⟨le_of_lt hε₀_pos, le_of_lt hε₀_Ioo.2⟩
        have hΨ_z_lt : csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ z < 1 / 2 := by
          change Ψ_K z < 1 / 2
          rw [hΨ_ray_C ε₀ hε₀_Ioo]
          have hth_nn : 0 ≤ th_p + ε₀ * δ_θ := by
            rw [← hTheta_ray ε₀ ⟨le_of_lt hε₀_pos, le_of_lt hε₀_Ioo.2⟩]
            exact hTheta_nonneg z
          have hL2_le : L₂ ε₀ ≤ ε₀ * G_q := by dsimp [L₂]; linarith
          have hepsGq_lt : ε₀ * G_q < 1 / 2 := by
            have hmul1 : ε₀ * (2 * η₀ * G_q) < ε₀ * 3 := mul_lt_mul_of_pos_left hGq_hi hε₀_pos
            have hmul2 : (2 * η₀) * (ε₀ * G_q) < (2 * η₀) * (1 / 2) := by
              calc (2 * η₀) * (ε₀ * G_q) = ε₀ * (2 * η₀ * G_q) := by ring
                _ < ε₀ * 3 := hmul1
                _ = η₀ := by dsimp [ε₀]; ring
                _ = (2 * η₀) * (1 / 2) := by ring
            exact lt_of_mul_lt_mul_left hmul2 (by linarith)
          have hmin_lt : min (L₁ ε₀) (L₂ ε₀) < 1 / 2 :=
            lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt hL2_le hepsGq_lt)
          exact lt_of_le_of_lt (min_le_right 1 _) (max_lt hmin_lt hε₀_lt_half)
        obtain ⟨_, hf2_z, hpi0_z⟩ := hray_join ε₀ hε₀_Ioo
        have hpi0_z' : csus_pi0Fn K₀ V_S₀ z = p := hpi0_z
        let dth : ℝ := csus_theta Φ_col r₁' r₂' δ_col z - th_p
        let g₁ : ℝ := |(Φ_col z) 1 - c| / (2 * η₀)
        let sc : ℝ := min (1 / (2 * ε₀))
          (max ((th_p - 1 / 4) / ((1 / 2) * ε₀ - dth)) ((1 / 2 + th_p) / (g₁ - dth)))
        have hdth_eq : dth = ε₀ * δ_θ := by
          dsimp [dth, z]
          rw [hTheta_ray ε₀ ⟨le_of_lt hε₀_pos, le_of_lt hε₀_Ioo.2⟩]
          ring
        have hg₁_eq : g₁ = ε₀ * G_q := hG1_ray ε₀ hε₀_Ioo
        have hb2_pos : 0 < (1 / 2 + th_p) / (g₁ - dth) := by
          refine div_pos (by linarith) ?_
          rw [hg₁_eq, hdth_eq, show ε₀ * G_q - ε₀ * δ_θ = ε₀ * (G_q - δ_θ) by ring]
          exact mul_pos hε₀_pos (by linarith)
        have hsc_pos : 0 < sc :=
          lt_min (div_pos zero_lt_one (by linarith)) (lt_of_lt_of_le hb2_pos (le_max_right _ _))
        have hsc_le : sc ≤ 1 / (2 * ε₀) := min_le_left _ _
        let s' : ℝ := sc * ε₀
        have hs'_pos : 0 < s' := mul_pos hsc_pos hε₀_pos
        have hs'_le_half : s' ≤ 1 / 2 := by
          calc s' = sc * ε₀ := rfl
            _ ≤ (1 / (2 * ε₀)) * ε₀ := mul_le_mul_of_nonneg_right hsc_le (le_of_lt hε₀_pos)
            _ = 1 / 2 := by field_simp [hε₀_ne]
        refine ⟨s', ⟨hs'_pos, by linarith⟩, ?_⟩
        change csus_rhoOutFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ z = r_ray s'
        unfold csus_rhoOutFn
        dsimp only
        rw [if_neg (not_le.mpr hΨ_z_lt), hpi0_z', hf2_z, if_pos (hInCZ z hz_Δ)]
        change p + sc • (z - p) = r_ray s'
        have hz_sub : z - p = ε₀ • (q - p) := by dsimp [z, r_ray]; module
        rw [hz_sub, smul_smul]
        dsimp [r_ray, s']
        module

  
  have hC1 : ∀ z ∈ W_core,
      csus_f2 K₀ V_S₀ z ∈ Set.Ioc (0 : ℝ) ε₀ → 0 < sgn * Φ_bic z → Ψ_K z < 1 / 2 := by
    intro z hz_W ht_Ioc hz_bic
    have ht_Ioo : csus_f2 K₀ V_S₀ z ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨ht_Ioc.1, lt_of_le_of_lt ht_Ioc.2 hε₀_Ioo.2⟩
    obtain ⟨hp, hz_eq, σ, hσ, hσ_sub, _, hsupp_p, hq⟩ := hJoin_rev z hz_W ht_Ioo hz_bic
    have hlt := (hMasterRay (π₀ z) (π₀ z + (csus_f2 K₀ V_S₀ z)⁻¹ • (z - π₀ z)) σ
      hp hσ hσ_sub hsupp_p hq).1 (csus_f2 K₀ V_S₀ z) ht_Ioc
    dsimp only at hlt
    rwa [← hz_eq] at hlt

  have hC2 : ∀ y ∈ annSurfCarrier S,
      y ∈ W_core ∧ Ψ_K y = 1 / 2 ∧ 0 < sgn * Φ_bic y ∧
      ε₀ < csus_f2 K₀ V_S₀ y ∧ csus_f2 K₀ V_S₀ y ≤ 1 / 2 := by
    intro y hy
    rw [hCarr_S] at hy
    rcases hy with ⟨hy_W, hy_Ψ34, hy_bic⟩
    have hΨ_eq : Ψ_K y = 1 / 2 := by
      have habs : |Φ_bic y| = Ψ_K y := hBic_abs y hy_W hy_Ψ34
      dsimp [Φ_bic] at habs
      rw [hy_bic, abs_mul, hsgn_abs, one_mul] at habs
      norm_num at habs
      exact habs.symm
    have hsgn_bic : 0 < sgn * Φ_bic y := by
      dsimp [Φ_bic]
      rw [hy_bic, ← mul_assoc, hsgn_sq, one_mul]
      norm_num
    obtain ⟨hf2_nn, hf2_le_Ψ, _⟩ := hf2_bounds y hy_W
    have hf2_le_half : csus_f2 K₀ V_S₀ y ≤ 1 / 2 := by linarith
    have hf2_ne_zero : csus_f2 K₀ V_S₀ y ≠ 0 := by
      intro hf2_zero
      obtain ⟨hw_carr, hw_geom⟩ := hBary_right y hy_W
      rcases hw_carr with ⟨t₁, ht₁, hw_tet⟩
      have hw_carr' : csus_baryCoords K₀ y ∈ K₁.carrier := ⟨t₁, ht₁, hw_tet⟩
      have hzero_all : ∀ u ∈ Finset.univ \ V_S₁, csus_baryCoords K₀ y u = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hw_tet.1 u)).mp hf2_zero
      have hsupp_in_VS1 : ∀ u : Fin K₁.n, 0 < csus_baryCoords K₀ y u → u ∈ V_S₁ := by
        intro u hu_pos
        by_contra hu_not
        have h0 := hzero_all u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not⟩)
        linarith
      have hy_F : y ∈ F_core := by
        rw [← hw_geom]
        exact (hK1_full (csus_baryCoords K₀ y) hw_carr').mpr hsupp_in_VS1
      have hΨ_zero : Ψ_K y = 0 := (hPsi_zero y hy_W).mpr hy_F
      linarith
    have hf2_pos : 0 < csus_f2 K₀ V_S₀ y := lt_of_le_of_ne hf2_nn hf2_ne_zero.symm
    have hf2_gt_eps : ε₀ < csus_f2 K₀ V_S₀ y := by
      by_contra hle
      have hlt_half := hC1 y hy_W ⟨hf2_pos, not_lt.mp hle⟩ hsgn_bic
      linarith
    exact ⟨hy_W, hΨ_eq, hsgn_bic, hf2_gt_eps, hf2_le_half⟩

  
  have hSub_Seps : S_eps ⊆ W_core \ F_core := by
    intro z hz
    rcases hz with ⟨hz_W, hz_f2, _⟩
    refine ⟨hz_W, fun hz_F => ?_⟩
    have hΨ0 : Ψ_K z = 0 := (hPsi_zero z hz_W).mpr hz_F
    have hle := (hf2_bounds z hz_W).2.1
    linarith

  have hCont_rho_Seps : ContinuousOn ρ_out S_eps := hCont_rho.mono hSub_Seps

  have hFwd_Seps : ∀ z ∈ S_eps, ρ_out z ∈ annSurfCarrier S ∧ π₀ (ρ_out z) = π₀ z := by
    intro z hz
    have hρ_W : ρ_out z ∈ W_core := (hMaps_rho (hSub_Seps hz)).1
    rcases hz with ⟨hz_W, hz_f2, hz_bic⟩
    have hΨ_lt : Ψ_K z < 1 / 2 :=
      hC1 z hz_W ⟨by rw [hz_f2]; exact hε₀_pos, by rw [hz_f2]⟩ hz_bic
    have hΨ_le : Ψ_K z ≤ 1 / 2 := le_of_lt hΨ_lt
    rcases hsgn with rfl | rfl
    · have hΦ_pos : 0 < Φ_bic z := by linarith
      obtain ⟨hΨ_ρ, hΦ_ρ, hπ_ρ⟩ := hRay_pos z hz_W hΨ_le hΦ_pos
      refine ⟨?_, hπ_ρ⟩
      rw [hCarr_S]
      exact ⟨hρ_W, by linarith, by linarith⟩
    · have hΦ_neg : Φ_bic z < 0 := by linarith
      obtain ⟨hΨ_ρ, hΦ_ρ, hπ_ρ⟩ := hRay_neg z hz_W hΨ_le hΦ_neg
      refine ⟨?_, hπ_ρ⟩
      rw [hCarr_S]
      exact ⟨hρ_W, by linarith, by linarith⟩

  have hMaps_rho_Seps : Set.MapsTo ρ_out S_eps (annSurfCarrier S) :=
    fun z hz => (hFwd_Seps z hz).1

  
  let inv_ε : R3 → R3 := fun y => π₀ y + (ε₀ / csus_f2 K₀ V_S₀ y) • (y - π₀ y)

  have hCont_inv_S : ContinuousOn inv_ε (annSurfCarrier S) := by
    have hSub_pi0 : annSurfCarrier S ⊆ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 1 / 2} :=
      fun y hy => ⟨(hC2 y hy).1, le_of_eq (hC2 y hy).2.1⟩
    have hSub_W : annSurfCarrier S ⊆ W_core := fun y hy => (hC2 y hy).1
    have hCont_pi0_S : ContinuousOn π₀ (annSurfCarrier S) := hCont_pi0.mono hSub_pi0
    have hCont_f2_S : ContinuousOn (csus_f2 K₀ V_S₀) (annSurfCarrier S) := hCont_f2.mono hSub_W
    have hf2_ne_S : ∀ y ∈ annSurfCarrier S, csus_f2 K₀ V_S₀ y ≠ 0 :=
      fun y hy => ne_of_gt (lt_trans hε₀_pos (hC2 y hy).2.2.2.1)
    have hCont_ratio : ContinuousOn (fun y : R3 => ε₀ / csus_f2 K₀ V_S₀ y) (annSurfCarrier S) :=
      continuousOn_const.div hCont_f2_S hf2_ne_S
    exact hCont_pi0_S.add (hCont_ratio.smul (continuousOn_id.sub hCont_pi0_S))

  have hDecomp_S : ∀ y ∈ annSurfCarrier S,
      let t_y := csus_f2 K₀ V_S₀ y
      let p := π₀ y
      let q := p + t_y⁻¹ • (y - p)
      t_y ∈ Set.Ioo (0 : ℝ) 1 ∧
      p ∈ F_core ∧
      y = (1 - t_y) • p + t_y • q ∧
      inv_ε y = (1 - ε₀) • p + ε₀ • q ∧
      inv_ε y ∈ S_eps ∧
      π₀ (inv_ε y) = p ∧
      ∃ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ ∧
        (∀ u : Fin K₁.n, 0 < csus_baryCoords K₀ p u → sdSimplexDef K₀ u ⊆ σ) ∧
        q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ := by
    intro y hy
    dsimp only
    obtain ⟨hy_W, _, hy_bic, hgt_eps, hle_half⟩ := hC2 y hy
    let t_y : ℝ := csus_f2 K₀ V_S₀ y
    have ht_y_Ioo : t_y ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_trans hε₀_pos hgt_eps, lt_of_le_of_lt hle_half (by norm_num)⟩
    have ht_y_ne : t_y ≠ 0 := ne_of_gt ht_y_Ioo.1
    obtain ⟨hp, hy_eq, σ, hσ, hσ_sub, _, hsupp_p, hq⟩ := hJoin_rev y hy_W ht_y_Ioo hy_bic
    let p : R3 := π₀ y
    let q : R3 := p + t_y⁻¹ • (y - p)
    have hinv_eq : inv_ε y = (1 - ε₀) • p + ε₀ • q := by
      have hy_sub : y - p = t_y • (q - p) := by
        calc y - p = ((1 - t_y) • p + t_y • q) - p := by rw [← hy_eq]
          _ = t_y • (q - p) := by module
      dsimp [inv_ε, p, t_y]
      rw [hy_sub, smul_smul, div_mul_cancel₀ ε₀ ht_y_ne]
      module
    obtain ⟨hinv_W, _, hf2_inv, hpi0_inv, _, hsgn_inv, _⟩ :=
      hJoin_fwd p q σ ε₀ hp hσ hσ_sub hsupp_p hq hε₀_Ioo
    rw [← hinv_eq] at hinv_W hf2_inv hpi0_inv hsgn_inv
    exact ⟨ht_y_Ioo, hp, hy_eq, hinv_eq, ⟨hinv_W, hf2_inv, hsgn_inv⟩, hpi0_inv,
      σ, hσ, hσ_sub, hsupp_p, hq⟩

  have hMaps_inv_S : Set.MapsTo inv_ε (annSurfCarrier S) S_eps :=
    fun y hy => (hDecomp_S y hy).2.2.2.2.1

  
  have hLeft_inv : ∀ z ∈ S_eps, inv_ε (ρ_out z) = z := by
    intro z hz
    rcases hz with ⟨hz_W, hz_f2, hz_bic⟩
    have ht_z_Ioo : csus_f2 K₀ V_S₀ z ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [hz_f2]; exact hε₀_Ioo
    obtain ⟨hp, hz_eq_raw, σ, hσ, hσ_sub, _, hsupp_p, hq⟩ := hJoin_rev z hz_W ht_z_Ioo hz_bic
    let p : R3 := π₀ z
    let q : R3 := p + (csus_f2 K₀ V_S₀ z)⁻¹ • (z - p)
    have hz_eq : z = (1 - ε₀) • p + ε₀ • q := by
      change z = (1 - ε₀) • π₀ z + ε₀ • q
      rw [← hz_f2]
      exact hz_eq_raw
    obtain ⟨s', hs'_Ioo, hρ_eq_raw⟩ := (hMasterRay p q σ hp hσ hσ_sub hsupp_p hq).2.2
    have hρ_eq : ρ_out z = (1 - s') • p + s' • q := by
      rw [hz_eq]
      exact hρ_eq_raw
    obtain ⟨_, _, hf2_ρ, hpi0_ρ, _, _, _⟩ := hJoin_fwd p q σ s' hp hσ hσ_sub hsupp_p hq hs'_Ioo
    rw [← hρ_eq] at hf2_ρ hpi0_ρ
    have hρ_sub : ρ_out z - p = s' • (q - p) := by
      rw [hρ_eq]; module
    have hs'_ne : s' ≠ 0 := ne_of_gt hs'_Ioo.1
    dsimp [inv_ε, π₀]
    rw [hpi0_ρ, hf2_ρ, hρ_sub, smul_smul, div_mul_cancel₀ ε₀ hs'_ne, hz_eq]
    module

  have hRight_inv : ∀ y ∈ annSurfCarrier S, ρ_out (inv_ε y) = y := by
    intro y hy
    obtain ⟨ht_y_Ioo, hp, hy_eq, hinv_eq, hinv_mem, _, σ, hσ, hσ_sub, hsupp_p, hq⟩ :=
      hDecomp_S y hy
    let t_y : ℝ := csus_f2 K₀ V_S₀ y
    let p : R3 := π₀ y
    let q : R3 := p + t_y⁻¹ • (y - p)
    let r_ray : ℝ → R3 := fun t => (1 - t) • p + t • q
    obtain ⟨_, hMono, hRayOut⟩ := hMasterRay p q σ hp hσ hσ_sub hsupp_p hq
    obtain ⟨s', hs'_Ioo, hρ_inv_raw⟩ := hRayOut
    have hρ_inv : ρ_out (inv_ε y) = r_ray s' := by
      rw [hinv_eq]
      exact hρ_inv_raw
    have hρ_in_S : ρ_out (inv_ε y) ∈ annSurfCarrier S := hMaps_rho_Seps hinv_mem
    have hΨ_s' : Ψ_K (r_ray s') = 1 / 2 := by
      rw [← hρ_inv]
      exact (hC2 _ hρ_in_S).2.1
    have hΨ_ty : Ψ_K (r_ray t_y) = 1 / 2 := by
      have hy_ray : r_ray t_y = y := hy_eq.symm
      rw [hy_ray]
      exact (hC2 y hy).2.1
    have hs'_eq_ty : s' = t_y := by
      rcases lt_trichotomy s' t_y with hlt | heq | hgt
      · exfalso
        have hlt_Ψ := hMono s' hs'_Ioo t_y ht_y_Ioo hlt (by rw [hΨ_ty]; norm_num)
        linarith
      · exact heq
      · exfalso
        have hlt_Ψ := hMono t_y ht_y_Ioo s' hs'_Ioo hgt (by rw [hΨ_s']; norm_num)
        linarith
    rw [hρ_inv, hs'_eq_ty]
    exact hy_eq.symm

  exact ⟨inv_ε, hCont_rho_Seps, hMaps_rho_Seps, hCont_inv_S, hMaps_inv_S,
    fun z hz => ⟨hLeft_inv z hz, (hFwd_Seps z hz).2⟩,
    fun y hy => ⟨hRight_inv y hy, (hDecomp_S y hy).2.2.2.2.2.1⟩⟩


theorem csus_simplicial_dual_cell_homotopy : ∀ (W_core F_core : Set R3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ) (Φ_col : R3 → R3)
      (c r₁' r₂' δ_col η₀ sgn ε₀ : ℝ),
      F_core ⊆ W_core →
      ε₀ ∈ Set.Ioo (0 : ℝ) 1 →
      (sgn = 1 ∨ sgn = -1) →
      (let K₁ := sdCombMan K₀
       let V_S₁ := csus_VS1 K₀ V_S₀
       let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
       let π₀ := csus_pi0Fn K₀ V_S₀
       let S_eps := {z : R3 | z ∈ W_core ∧ csus_f2 K₀ V_S₀ z = ε₀ ∧ 0 < sgn * Φ_bic z}
       (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ →
         let B_set := csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ
         ∃ (q₀ : R3) (H_B : ℝ × R3 → R3),
           q₀ ∈ B_set ∧
           ContinuousOn H_B (Set.Icc (0 : ℝ) 1 ×ˢ B_set) ∧
           (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ B_set, H_B (t, q) ∈ B_set) ∧
           (∀ q ∈ B_set, H_B (0, q) = q ∧ H_B (1, q) = q₀)) →
       (∀ w ∈ K₁.carrier, K₁.geomMap w ∈ F_core ↔ ∀ u : Fin K₁.n, 0 < w u → u ∈ V_S₁) →
       ContinuousOn (csus_baryCoords K₀) W_core →
       (∀ y ∈ W_core, csus_baryCoords K₀ y ∈ K₁.carrier ∧
         K₁.geomMap (csus_baryCoords K₀ y) = y) →
       (∀ w ∈ K₁.carrier, csus_baryCoords K₀ (K₁.geomMap w) = w) →
       (∀ w : Fin K₁.n → ℝ, w ∈ K₁.carrier ↔
         (∀ u : Fin K₁.n, 0 ≤ w u) ∧
         (∑ u : Fin K₁.n, w u = 1) ∧
         (∀ u₁ u₂ : Fin K₁.n, 0 < w u₁ → 0 < w u₂ →
           sdSimplexDef K₀ u₁ ⊆ sdSimplexDef K₀ u₂ ∨
             sdSimplexDef K₀ u₂ ⊆ sdSimplexDef K₀ u₁)) →
       (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ →
         1 ≤ σ.card ∧ σ.card ≤ 3 ∧ IsCompact (csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ)) →
       (∀ σ₁ σ₂ : Finset (Fin K₀.n), σ₁ ⊆ σ₂ →
         csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₂ ⊆
           csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₁) →
       (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → σ.card = 3 →
         ∀ q₁ ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ,
         ∀ q₂ ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ, q₁ = q₂) →
       (∀ (p q : R3) (σ : Finset (Fin K₀.n)),
         p ∈ F_core →
         σ ∈ sdVertFinset K₀ →
         σ ⊆ V_S₀ →
         (∀ u : Fin K₁.n, 0 < csus_baryCoords K₀ p u → sdSimplexDef K₀ u ⊆ σ) →
         q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ →
         let z := (1 - ε₀) • p + ε₀ • q
         z ∈ W_core ∧
         csus_baryCoords K₀ z = (1 - ε₀) • csus_baryCoords K₀ p + ε₀ • csus_baryCoords K₀ q ∧
         csus_f2 K₀ V_S₀ z = ε₀ ∧
         π₀ z = p ∧
         0 < sgn * Φ_bic z) →
       (∀ z ∈ W_core,
         csus_f2 K₀ V_S₀ z = ε₀ →
         0 < sgn * Φ_bic z →
         let p := π₀ z
         let q := p + ε₀⁻¹ • (z - p)
         p ∈ F_core ∧
         z = (1 - ε₀) • p + ε₀ • q ∧
         ∃ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ ∧
           (∃ u : Fin K₁.n, 0 < csus_baryCoords K₀ p u ∧ sdSimplexDef K₀ u = σ) ∧
           (∀ u : Fin K₁.n, 0 < csus_baryCoords K₀ p u → sdSimplexDef K₀ u ⊆ σ) ∧
           q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ) →
       ∃ (j_simp : R3 → R3) (H_simp : ℝ × R3 → R3),
         ContinuousOn j_simp F_core ∧
         Set.MapsTo j_simp F_core S_eps ∧
         ContinuousOn H_simp (Set.Icc (0 : ℝ) 1 ×ˢ S_eps) ∧
         (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_eps, H_simp (u, z) ∈ S_eps) ∧
         (∀ z ∈ S_eps, H_simp (0, z) = z ∧ H_simp (1, z) = j_simp (π₀ z))) :=
by
 have test_s3 (W_core F_core S_eps : Set R3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)) (ε₀ : ℝ)
    (hF_sub : F_core ⊆ W_core)
    (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hFull : ∀ w ∈ (sdCombMan K₀).carrier, (sdCombMan K₀).geomMap w ∈ F_core ↔
      ∀ u : Fin (sdCombMan K₀).n, 0 < w u → u ∈ csus_VS1 K₀ V_S₀)
    (hCont_bary : ContinuousOn (csus_baryCoords K₀) W_core)
    (hBary_right : ∀ y ∈ W_core, csus_baryCoords K₀ y ∈ (sdCombMan K₀).carrier ∧
      (sdCombMan K₀).geomMap (csus_baryCoords K₀ y) = y)
    (hFlag_iff : ∀ w : Fin (sdCombMan K₀).n → ℝ, w ∈ (sdCombMan K₀).carrier ↔
      (∀ u : Fin (sdCombMan K₀).n, 0 ≤ w u) ∧
      (∑ u : Fin (sdCombMan K₀).n, w u = 1) ∧
      (∀ u₁ u₂ : Fin (sdCombMan K₀).n, 0 < w u₁ → 0 < w u₂ →
        sdSimplexDef K₀ u₁ ⊆ sdSimplexDef K₀ u₂ ∨
          sdSimplexDef K₀ u₂ ⊆ sdSimplexDef K₀ u₁))
    (hCard : ∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → 1 ≤ σ.card ∧ σ.card ≤ 3)
    (hSeps : ∀ z ∈ S_eps, z ∈ W_core ∧ csus_f2 K₀ V_S₀ z = ε₀) :
    sdch_IsSuppAlg F_core K₀ V_S₀ ∧
    ContinuousOn (csus_pi0Fn K₀ V_S₀) S_eps ∧
    ∀ k : ℕ, ContinuousOn (sdch_alpha K₀ V_S₀ k) F_core := by
  let K₁ := sdCombMan K₀
  let V_S₁ := csus_VS1 K₀ V_S₀
  have hSd_mem : ∀ u : Fin (sdCombMan K₀).n, sdSimplexDef K₀ u ∈ sdVertFinset K₀ :=
    fun u => ((sdVertEquiv K₀).symm u).2
  have hSd_inj : Function.Injective (sdSimplexDef K₀) := by
    intro u₁ u₂ h
    exact (sdVertEquiv K₀).symm.injective (Subtype.ext h)
  have hBaryPt_eq : ∀ u : Fin (sdCombMan K₀).n,
      sdch_baryPt K₀ (sdSimplexDef K₀ u) = (sdCombMan K₀).pos u := by
    intro u
    have hmem : sdSimplexDef K₀ u ∈ sdVertFinset K₀ := hSd_mem u
    unfold sdch_baryPt
    rw [dif_pos hmem]
    have hsub : (⟨sdSimplexDef K₀ u, hmem⟩ : ↥(sdVertFinset K₀)) = (sdVertEquiv K₀).symm u :=
      Subtype.ext rfl
    have hidx : (sdVertEquiv K₀ ⟨sdSimplexDef K₀ u, hmem⟩ : Fin (sdCombMan K₀).n) = u :=
      (congrArg (sdVertEquiv K₀) hsub).trans ((sdVertEquiv K₀).apply_symm_apply u)
    exact congrArg (sdCombMan K₀).pos hidx
  have hVS1_union : V_S₁ = (sdch_VS1k K₀ V_S₀ 1 ∪ sdch_VS1k K₀ V_S₀ 2) ∪ sdch_VS1k K₀ V_S₀ 3 := by
    ext u
    simp only [Finset.mem_union, sdch_VS1k, Finset.mem_filter]
    constructor
    · intro hu
      have hsub : sdSimplexDef K₀ u ⊆ V_S₀ := by
        simpa [V_S₁, csus_VS1] using hu
      have hc := hCard (sdSimplexDef K₀ u) (hSd_mem u) hsub
      have h123 : (sdSimplexDef K₀ u).card = 1 ∨ (sdSimplexDef K₀ u).card = 2 ∨
          (sdSimplexDef K₀ u).card = 3 := by omega
      rcases h123 with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨hu, h1⟩)
      · exact Or.inl (Or.inr ⟨hu, h2⟩)
      · exact Or.inr ⟨hu, h3⟩
    · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
  have hDisj12 : Disjoint (sdch_VS1k K₀ V_S₀ 1) (sdch_VS1k K₀ V_S₀ 2) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have h1 := (Finset.mem_filter.mp hu1).2
    have h2 := (Finset.mem_filter.mp hu2).2
    omega
  have hDisj12_3 : Disjoint (sdch_VS1k K₀ V_S₀ 1 ∪ sdch_VS1k K₀ V_S₀ 2) (sdch_VS1k K₀ V_S₀ 3) := by
    rw [Finset.disjoint_left]
    intro u hu12 hu3
    have h3 := (Finset.mem_filter.mp hu3).2
    rcases Finset.mem_union.mp hu12 with hu1 | hu2
    · have h1 := (Finset.mem_filter.mp hu1).2; omega
    · have h2 := (Finset.mem_filter.mp hu2).2; omega
  have hUniq_k : ∀ p ∈ F_core, ∀ k : ℕ, 0 < sdch_alpha K₀ V_S₀ k p →
      sdch_suppSimp K₀ V_S₀ k p ∈ sdVertFinset K₀ ∧
      sdch_suppSimp K₀ V_S₀ k p ⊆ V_S₀ ∧
      (sdch_suppSimp K₀ V_S₀ k p).card = k ∧
      sdch_suppPos K₀ V_S₀ k p = sdch_baryPt K₀ (sdch_suppSimp K₀ V_S₀ k p) ∧
      (∃ u ∈ sdch_VS1k K₀ V_S₀ k,
        0 < csus_baryCoords K₀ p u ∧
        sdSimplexDef K₀ u = sdch_suppSimp K₀ V_S₀ k p ∧
        K₁.pos u = sdch_suppPos K₀ V_S₀ k p) ∧
      (∀ u ∈ sdch_VS1k K₀ V_S₀ k, 0 < csus_baryCoords K₀ p u →
        sdSimplexDef K₀ u = sdch_suppSimp K₀ V_S₀ k p ∧
        K₁.pos u = sdch_suppPos K₀ V_S₀ k p ∧
        csus_baryCoords K₀ p u = sdch_alpha K₀ V_S₀ k p) := by
    intro p hp k hpos
    have hpW : p ∈ W_core := hF_sub hp
    have hw_carr : csus_baryCoords K₀ p ∈ K₁.carrier := (hBary_right p hpW).1
    obtain ⟨hw_nn, _, hw_chain⟩ := (hFlag_iff (csus_baryCoords K₀ p)).mp hw_carr
    have hex : ∃ (u : Fin (sdCombMan K₀).n),
        u ∈ sdch_VS1k K₀ V_S₀ k ∧ 0 < csus_baryCoords K₀ p u := by
      by_contra hno
      push_neg at hno
      have hzero : sdch_alpha K₀ V_S₀ k p = 0 := by
        unfold sdch_alpha
        exact Finset.sum_eq_zero fun u hu => le_antisymm (hno u hu) (hw_nn u)
      linarith
    let u₀ := Classical.choose hex
    have hu₀_spec := Classical.choose_spec hex
    have hu₀_mem : u₀ ∈ sdch_VS1k K₀ V_S₀ k := hu₀_spec.1
    have hu₀_pos : 0 < csus_baryCoords K₀ p u₀ := hu₀_spec.2
    have hSimp_eq : sdch_suppSimp K₀ V_S₀ k p = sdSimplexDef K₀ u₀ := by
      unfold sdch_suppSimp; split_ifs; rfl
    have hPos_eq : sdch_suppPos K₀ V_S₀ k p = K₁.pos u₀ := by
      unfold sdch_suppPos; split_ifs; rfl
    have hu₀_VS1 : u₀ ∈ V_S₁ := (Finset.mem_filter.mp hu₀_mem).1
    have hu₀_card : (sdSimplexDef K₀ u₀).card = k := (Finset.mem_filter.mp hu₀_mem).2
    have hu₀_sub : sdSimplexDef K₀ u₀ ⊆ V_S₀ := by
      simpa [V_S₁, csus_VS1] using hu₀_VS1
    have hAll_eq : ∀ u ∈ sdch_VS1k K₀ V_S₀ k, 0 < csus_baryCoords K₀ p u → u = u₀ := by
      intro u hu hw_pos
      have hu_card : (sdSimplexDef K₀ u).card = k := (Finset.mem_filter.mp hu).2
      have h_sd_eq : sdSimplexDef K₀ u = sdSimplexDef K₀ u₀ := by
        rcases hw_chain u u₀ hw_pos hu₀_pos with hsub1 | hsub2
        · exact Finset.eq_of_subset_of_card_le hsub1 (by omega)
        · exact (Finset.eq_of_subset_of_card_le hsub2 (by omega)).symm
      exact hSd_inj h_sd_eq
    have hAlpha_eq : sdch_alpha K₀ V_S₀ k p = csus_baryCoords K₀ p u₀ := by
      unfold sdch_alpha
      refine Finset.sum_eq_single u₀ ?_ (fun hnot => absurd hu₀_mem hnot)
      intro b hb hb_ne
      by_contra hne0
      have hb_pos : 0 < csus_baryCoords K₀ p b :=
        lt_of_le_of_ne (hw_nn b) (Ne.symm hne0)
      exact hb_ne (hAll_eq b hb hb_pos)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hSimp_eq]; exact hSd_mem u₀
    · rw [hSimp_eq]; exact hu₀_sub
    · rw [hSimp_eq]; exact hu₀_card
    · rw [hPos_eq, hSimp_eq, hBaryPt_eq u₀]
    · exact ⟨u₀, hu₀_mem, hu₀_pos, hSimp_eq.symm, hPos_eq.symm⟩
    · intro u hu hw_pos
      have hu_eq : u = u₀ := hAll_eq u hu hw_pos
      subst hu_eq
      exact ⟨hSimp_eq.symm, hPos_eq.symm, hAlpha_eq.symm⟩
  have hSuppAlg : sdch_IsSuppAlg F_core K₀ V_S₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have hpW : p ∈ W_core := hF_sub hp
      obtain ⟨hw_carr, hw_geom⟩ := hBary_right p hpW
      obtain ⟨hw_nn, hw_sum, _⟩ := (hFlag_iff (csus_baryCoords K₀ p)).mp hw_carr
      have hw_full : ∀ u : Fin K₁.n, 0 < csus_baryCoords K₀ p u → u ∈ V_S₁ :=
        (hFull (csus_baryCoords K₀ p) hw_carr).mp (by rwa [hw_geom])
      have hw_out : ∀ u : Fin K₁.n, u ∉ V_S₁ → csus_baryCoords K₀ p u = 0 := by
        intro u hu_not
        by_contra hne0
        exact hu_not (hw_full u (lt_of_le_of_ne (hw_nn u) (Ne.symm hne0)))
      have ha_nn : ∀ k : ℕ, 0 ≤ sdch_alpha K₀ V_S₀ k p :=
        fun k => Finset.sum_nonneg fun u _ => hw_nn u
      have hSum123 : sdch_alpha K₀ V_S₀ 1 p + sdch_alpha K₀ V_S₀ 2 p +
          sdch_alpha K₀ V_S₀ 3 p = 1 := by
        have hsub_sum : ∑ u ∈ V_S₁, csus_baryCoords K₀ p u = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ V_S₁) (fun u _ hu => hw_out u hu)]
          exact hw_sum
        rw [hVS1_union, Finset.sum_union hDisj12_3, Finset.sum_union hDisj12] at hsub_sum
        exact hsub_sum
      have hPart_geom : ∀ k : ℕ,
          ∑ u ∈ sdch_VS1k K₀ V_S₀ k, csus_baryCoords K₀ p u • K₁.pos u =
            sdch_alpha K₀ V_S₀ k p • sdch_suppPos K₀ V_S₀ k p := by
        intro k
        rcases lt_or_eq_of_le (ha_nn k) with hpos | hzero
        · obtain ⟨_, _, _, _, ⟨u₀, hu₀_mem, hu₀_pos, hdef_u₀, hpos_u₀⟩, huniq⟩ := hUniq_k p hp k hpos
          rw [Finset.sum_eq_single u₀]
          · rw [(huniq u₀ hu₀_mem hu₀_pos).2.2, hpos_u₀]
          · intro b hb hb_ne
            by_contra hne
            have hb_w_ne : csus_baryCoords K₀ p b ≠ 0 := fun hz => hne (by simp [hz])
            have hb_pos : 0 < csus_baryCoords K₀ p b := lt_of_le_of_ne (hw_nn b) (Ne.symm hb_w_ne)
            have hsd_eq : sdSimplexDef K₀ b = sdSimplexDef K₀ u₀ :=
              (huniq b hb hb_pos).1.trans hdef_u₀.symm
            exact hb_ne (hSd_inj hsd_eq)
          · intro hnot; exact absurd hu₀_mem hnot
        · rw [← hzero, zero_smul]
          refine Finset.sum_eq_zero fun u hu => ?_
          have hle : csus_baryCoords K₀ p u ≤ sdch_alpha K₀ V_S₀ k p :=
            Finset.single_le_sum (fun b _ => hw_nn b) hu
          have hz : csus_baryCoords K₀ p u = 0 := le_antisymm (by linarith) (hw_nn u)
          simp [hz]
      refine ⟨ha_nn 1, ha_nn 2, ha_nn 3, hSum123, ?_⟩
      calc p = K₁.geomMap (csus_baryCoords K₀ p) := hw_geom.symm
        _ = ∑ u ∈ V_S₁, csus_baryCoords K₀ p u • K₁.pos u := by
            unfold CombMan3.geomMap
            symm
            refine Finset.sum_subset (Finset.subset_univ V_S₁) (fun u _ hu => ?_)
            simp [hw_out u hu]
        _ = sdch_alpha K₀ V_S₀ 1 p • sdch_suppPos K₀ V_S₀ 1 p +
            sdch_alpha K₀ V_S₀ 2 p • sdch_suppPos K₀ V_S₀ 2 p +
            sdch_alpha K₀ V_S₀ 3 p • sdch_suppPos K₀ V_S₀ 3 p := by
            rw [hVS1_union, Finset.sum_union hDisj12_3, Finset.sum_union hDisj12,
              hPart_geom 1, hPart_geom 2, hPart_geom 3]
    · intro p hp k _ hpos
      exact hUniq_k p hp k hpos
    · intro p hp k₁ k₂ _ _ hk_le hpos₁ hpos₂
      have hpW : p ∈ W_core := hF_sub hp
      obtain ⟨_, _, hw_chain⟩ := (hFlag_iff (csus_baryCoords K₀ p)).mp (hBary_right p hpW).1
      obtain ⟨_, _, hcard₁, _, ⟨u₁, _, hu₁_pos, hdef₁, _⟩, _⟩ := hUniq_k p hp k₁ hpos₁
      obtain ⟨_, _, hcard₂, _, ⟨u₂, _, hu₂_pos, hdef₂, _⟩, _⟩ := hUniq_k p hp k₂ hpos₂
      rw [← hdef₁, ← hdef₂]
      rcases hw_chain u₁ u₂ hu₁_pos hu₂_pos with hsub | hsub
      · exact hsub
      · have heq : sdSimplexDef K₀ u₂ = sdSimplexDef K₀ u₁ :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hdef₁, hdef₂]; omega)
        rw [heq]
  have hCont_geom : Continuous K₁.geomMap :=
    continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).smul continuous_const
  have hCont_pi0 : ContinuousOn (csus_pi0Fn K₀ V_S₀) S_eps := by
    let g_lin : (Fin K₁.n → ℝ) → (Fin K₁.n → ℝ) :=
      fun w u => if u ∈ V_S₁ then w u / (1 - ε₀) else 0
    have hCont_glin : Continuous g_lin := by
      refine continuous_pi fun u => ?_
      by_cases hu : u ∈ V_S₁
      · simp only [g_lin, if_pos hu]
        exact (continuous_apply u : Continuous fun w : Fin (sdCombMan K₀).n → ℝ => w u).div_const
          (1 - ε₀)
      · simp only [g_lin, if_neg hu]
        exact continuous_const
    have hCont_comp : ContinuousOn (fun z => K₁.geomMap (g_lin (csus_baryCoords K₀ z))) S_eps :=
      (hCont_geom.comp hCont_glin).comp_continuousOn (hCont_bary.mono fun z hz => (hSeps z hz).1)
    refine hCont_comp.congr fun z hz => ?_
    dsimp only [csus_pi0Fn, g_lin, K₁, V_S₁]
    rw [(hSeps z hz).2]
  have hCont_alpha : ∀ k : ℕ, ContinuousOn (sdch_alpha K₀ V_S₀ k) F_core := by
    intro k
    have hCont_sum : Continuous (fun w : Fin K₁.n → ℝ => ∑ u ∈ sdch_VS1k K₀ V_S₀ k, w u) :=
      continuous_finsetSum (sdch_VS1k K₀ V_S₀ k) fun u _ => continuous_apply u
    exact hCont_sum.comp_continuousOn (hCont_bary.mono hF_sub)
  exact ⟨hSuppAlg, hCont_pi0, hCont_alpha⟩

 have test_s4 (W_core F_core : Set R3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (Φ_col : R3 → R3)
    (c r₁' r₂' δ_col η₀ sgn ε₀ : ℝ)
    (q₀ : Finset (Fin K₀.n) → R3) (H_B : Finset (Fin K₀.n) → ℝ × R3 → R3)
    (_hF_sub : F_core ⊆ W_core)
    (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hSys : sdch_IsBlockContrSys K₀ V_S₀ sideOfSimp sgn q₀ H_B)
    (hSuppAlg : sdch_IsSuppAlg F_core K₀ V_S₀)
    (hFull : ∀ w ∈ (sdCombMan K₀).carrier, (sdCombMan K₀).geomMap w ∈ F_core ↔
      ∀ u : Fin (sdCombMan K₀).n, 0 < w u → u ∈ csus_VS1 K₀ V_S₀)
    (_hBary_right : ∀ y ∈ W_core, csus_baryCoords K₀ y ∈ (sdCombMan K₀).carrier ∧
      (sdCombMan K₀).geomMap (csus_baryCoords K₀ y) = y)
    (hBary_left : ∀ w ∈ (sdCombMan K₀).carrier, csus_baryCoords K₀ ((sdCombMan K₀).geomMap w) = w)
    (hFlag_iff : ∀ w : Fin (sdCombMan K₀).n → ℝ, w ∈ (sdCombMan K₀).carrier ↔
      (∀ u : Fin (sdCombMan K₀).n, 0 ≤ w u) ∧
      (∑ u : Fin (sdCombMan K₀).n, w u = 1) ∧
      (∀ u₁ u₂ : Fin (sdCombMan K₀).n, 0 < w u₁ → 0 < w u₂ →
        sdSimplexDef K₀ u₁ ⊆ sdSimplexDef K₀ u₂ ∨
          sdSimplexDef K₀ u₂ ⊆ sdSimplexDef K₀ u₁))
    (hCard : ∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → 1 ≤ σ.card ∧ σ.card ≤ 3)
    (hBlock_mono : ∀ σ₁ σ₂ : Finset (Fin K₀.n), σ₁ ⊆ σ₂ →
      csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₂ ⊆
        csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₁)
    (hBlock_tri_uniq : ∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → σ.card = 3 →
      ∀ q₁ ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ,
      ∀ q₂ ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ, q₁ = q₂)
    (hJoin_fwd : ∀ (p q : R3) (σ : Finset (Fin K₀.n)),
      p ∈ F_core →
      σ ∈ sdVertFinset K₀ →
      σ ⊆ V_S₀ →
      (∀ u : Fin (sdCombMan K₀).n, 0 < csus_baryCoords K₀ p u → sdSimplexDef K₀ u ⊆ σ) →
      q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ →
      let z := (1 - ε₀) • p + ε₀ • q
      z ∈ W_core ∧
      csus_baryCoords K₀ z = (1 - ε₀) • csus_baryCoords K₀ p + ε₀ • csus_baryCoords K₀ q ∧
      csus_f2 K₀ V_S₀ z = ε₀ ∧
      csus_pi0Fn K₀ V_S₀ z = p ∧
      0 < sgn * csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp z)
    (hJoin_rev : ∀ z ∈ W_core,
      csus_f2 K₀ V_S₀ z = ε₀ →
      0 < sgn * csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp z →
      let p := csus_pi0Fn K₀ V_S₀ z
      let q := p + ε₀⁻¹ • (z - p)
      p ∈ F_core ∧
      z = (1 - ε₀) • p + ε₀ • q ∧
      ∃ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ ∧
        (∃ u : Fin (sdCombMan K₀).n, 0 < csus_baryCoords K₀ p u ∧ sdSimplexDef K₀ u = σ) ∧
        (∀ u : Fin (sdCombMan K₀).n, 0 < csus_baryCoords K₀ p u → sdSimplexDef K₀ u ⊆ σ) ∧
        q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ) :
    let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
    let π₀ := csus_pi0Fn K₀ V_S₀
    let S_eps := {z : R3 | z ∈ W_core ∧ csus_f2 K₀ V_S₀ z = ε₀ ∧ 0 < sgn * Φ_bic z}
    Set.MapsTo (sdch_jSimp K₀ V_S₀ q₀ H_B ε₀) F_core S_eps ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_eps, sdch_HSimp K₀ V_S₀ q₀ H_B ε₀ (u, z) ∈ S_eps) ∧
    (∀ z ∈ S_eps, sdch_HSimp K₀ V_S₀ q₀ H_B ε₀ (0, z) = z ∧
      sdch_HSimp K₀ V_S₀ q₀ H_B ε₀ (1, z) = sdch_jSimp K₀ V_S₀ q₀ H_B ε₀ (π₀ z)) := by
  dsimp only
  let K₁ := sdCombMan K₀
  let V_S₁ := csus_VS1 K₀ V_S₀
  let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
  let π₀ := csus_pi0Fn K₀ V_S₀
  let S_eps := {z : R3 | z ∈ W_core ∧ csus_f2 K₀ V_S₀ z = ε₀ ∧ 0 < sgn * Φ_bic z}
  have hGeom_add : ∀ w₁ w₂ : Fin K₁.n → ℝ,
      K₁.geomMap (w₁ + w₂) = K₁.geomMap w₁ + K₁.geomMap w₂ := by
    intro w₁ w₂
    unfold CombMan3.geomMap
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hSlot : ∀ (p : R3) (_ : p ∈ F_core) (σ_top : Finset (Fin K₀.n))
      (k : ℕ) (_ : k = 1 ∨ k = 2 ∨ k = 3) (c : ℝ) (_ : 0 ≤ c),
      (0 < c → 0 < sdch_alpha K₀ V_S₀ k p ∧ sdch_suppSimp K₀ V_S₀ k p ⊆ σ_top) →
      ∃ w_k : Fin K₁.n → ℝ,
        (∀ u : Fin K₁.n, 0 ≤ w_k u) ∧
        (∑ u : Fin K₁.n, w_k u = c) ∧
        K₁.geomMap w_k = c • sdch_suppPos K₀ V_S₀ k p ∧
        (∀ u : Fin K₁.n, 0 < w_k u →
          0 < sdch_alpha K₀ V_S₀ k p ∧
          sdSimplexDef K₀ u = sdch_suppSimp K₀ V_S₀ k p ∧
          sdSimplexDef K₀ u ⊆ σ_top) := by
    intro p hp σ_top k hk c hc himp
    rcases lt_or_eq_of_le hc with hc_pos | rfl
    · obtain ⟨ha_pos, hsub_top⟩ := himp hc_pos
      obtain ⟨_, _, _, _, ⟨u_k, _, _, hdef_uk, hpos_uk⟩, _⟩ :=
        hSuppAlg.2.1 p hp k hk ha_pos
      refine ⟨fun u => if u = u_k then c else 0, ?_, ?_, ?_, ?_⟩
      · intro u; by_cases h : u = u_k <;> simp [h, le_of_lt hc_pos]
      · simp
      · unfold CombMan3.geomMap
        simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact congrArg (c • ·) hpos_uk
      · intro u hu
        by_cases h : u = u_k
        · rw [h]; exact ⟨ha_pos, hdef_uk, hdef_uk.symm ▸ hsub_top⟩
        · simp [h] at hu
    · refine ⟨0, fun _ => le_rfl, by simp, by simp [CombMan3.geomMap], ?_⟩
      intro u hu; exact absurd hu (lt_irrefl 0)
  have hComb3Join : ∀ (p : R3) (_ : p ∈ F_core) (σ_top : Finset (Fin K₀.n))
      (_ : σ_top ∈ sdVertFinset K₀) (_ : σ_top ⊆ V_S₀)
      (Q : R3) (_ : Q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ_top)
      (c₁ c₂ c₃ : ℝ),
      0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₁ + c₂ + c₃ = 1 →
      (0 < c₁ → 0 < sdch_alpha K₀ V_S₀ 1 p ∧ sdch_suppSimp K₀ V_S₀ 1 p ⊆ σ_top) →
      (0 < c₂ → 0 < sdch_alpha K₀ V_S₀ 2 p ∧ sdch_suppSimp K₀ V_S₀ 2 p ⊆ σ_top) →
      (0 < c₃ → 0 < sdch_alpha K₀ V_S₀ 3 p ∧ sdch_suppSimp K₀ V_S₀ 3 p ⊆ σ_top) →
      sdch_joinPt ε₀ (c₁ • sdch_suppPos K₀ V_S₀ 1 p +
        c₂ • sdch_suppPos K₀ V_S₀ 2 p + c₃ • sdch_suppPos K₀ V_S₀ 3 p, Q) ∈ S_eps := by
    intro p hp σ_top hσ_mem hσ_sub Q hQ c₁ c₂ c₃ hc₁ hc₂ hc₃ hcsum h1 h2 h3
    obtain ⟨w₁, hw₁_nn, hw₁_sum, hw₁_geom, hw₁_supp⟩ :=
      hSlot p hp σ_top 1 (Or.inl rfl) c₁ hc₁ h1
    obtain ⟨w₂, hw₂_nn, hw₂_sum, hw₂_geom, hw₂_supp⟩ :=
      hSlot p hp σ_top 2 (Or.inr (Or.inl rfl)) c₂ hc₂ h2
    obtain ⟨w₃, hw₃_nn, hw₃_sum, hw₃_geom, hw₃_supp⟩ :=
      hSlot p hp σ_top 3 (Or.inr (Or.inr rfl)) c₃ hc₃ h3
    let w_P : Fin K₁.n → ℝ := w₁ + w₂ + w₃
    have hwP_nn : ∀ u : Fin K₁.n, 0 ≤ w_P u :=
      fun u => add_nonneg (add_nonneg (hw₁_nn u) (hw₂_nn u)) (hw₃_nn u)
    have hwP_sum : ∑ u : Fin K₁.n, w_P u = 1 := by
      simp only [w_P, Pi.add_apply, Finset.sum_add_distrib, hw₁_sum, hw₂_sum, hw₃_sum, hcsum]
    have hwP_pos : ∀ u : Fin K₁.n, 0 < w_P u →
        ∃ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3) ∧
          0 < sdch_alpha K₀ V_S₀ k p ∧
          sdSimplexDef K₀ u = sdch_suppSimp K₀ V_S₀ k p ∧
          sdSimplexDef K₀ u ⊆ σ_top := by
      intro u hu
      have h_or : 0 < w₁ u ∨ 0 < w₂ u ∨ 0 < w₃ u := by
        by_contra hno
        push_neg at hno
        have hle : w₁ u + w₂ u + w₃ u ≤ 0 := by linarith
        exact not_lt_of_ge hle hu
      rcases h_or with h1u | h2u | h3u
      · exact ⟨1, Or.inl rfl, hw₁_supp u h1u⟩
      · exact ⟨2, Or.inr (Or.inl rfl), hw₂_supp u h2u⟩
      · exact ⟨3, Or.inr (Or.inr rfl), hw₃_supp u h3u⟩
    have hwP_carr : w_P ∈ K₁.carrier := by
      rw [hFlag_iff]
      refine ⟨hwP_nn, hwP_sum, ?_⟩
      intro u₁ u₂ hu₁ hu₂
      obtain ⟨k₁, hk₁, ha₁, hdef₁, _⟩ := hwP_pos u₁ hu₁
      obtain ⟨k₂, hk₂, ha₂, hdef₂, _⟩ := hwP_pos u₂ hu₂
      rw [hdef₁, hdef₂]
      rcases le_total k₁ k₂ with hle | hle
      · exact Or.inl (hSuppAlg.2.2 p hp k₁ k₂ hk₁ hk₂ hle ha₁ ha₂)
      · exact Or.inr (hSuppAlg.2.2 p hp k₂ k₁ hk₂ hk₁ hle ha₂ ha₁)
    have hP_F : K₁.geomMap w_P ∈ F_core := by
      rw [hFull w_P hwP_carr]
      intro u hu
      obtain ⟨_, _, _, _, hsub_top⟩ := hwP_pos u hu
      simp only [csus_VS1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hsub_top.trans hσ_sub
    have hBary_P : csus_baryCoords K₀ (K₁.geomMap w_P) = w_P := hBary_left w_P hwP_carr
    have hSupp_P : ∀ u : Fin K₁.n, 0 < csus_baryCoords K₀ (K₁.geomMap w_P) u →
        sdSimplexDef K₀ u ⊆ σ_top := by
      rw [hBary_P]
      intro u hu
      obtain ⟨_, _, _, _, hsub_top⟩ := hwP_pos u hu
      exact hsub_top
    have hGeom_P : K₁.geomMap w_P = c₁ • sdch_suppPos K₀ V_S₀ 1 p +
        c₂ • sdch_suppPos K₀ V_S₀ 2 p + c₃ • sdch_suppPos K₀ V_S₀ 3 p := by
      dsimp only [w_P]
      rw [hGeom_add, hGeom_add, hw₁_geom, hw₂_geom, hw₃_geom]
    obtain ⟨hz_W, _, hf2_z, _, hbic_z⟩ :=
      hJoin_fwd (K₁.geomMap w_P) Q σ_top hP_F hσ_mem hσ_sub hSupp_P hQ
    rw [hGeom_P] at hz_W hf2_z hbic_z
    exact ⟨hz_W, hf2_z, hbic_z⟩

  have hP1Q1_spec : ∀ p ∈ F_core, 0 < sdch_sVal K₀ V_S₀ p →
      ∃ (c₂ c₃ : ℝ) (σ_star : Finset (Fin K₀.n)),
        0 ≤ c₂ ∧ 0 ≤ c₃ ∧ c₂ + c₃ = 1 ∧
        σ_star ∈ sdVertFinset K₀ ∧ σ_star ⊆ V_S₀ ∧
        (sdch_p1q1 K₀ V_S₀ q₀ H_B p).1 =
          c₂ • sdch_suppPos K₀ V_S₀ 2 p + c₃ • sdch_suppPos K₀ V_S₀ 3 p ∧
        (sdch_p1q1 K₀ V_S₀ q₀ H_B p).2 ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ_star ∧
        (0 < sdch_alpha K₀ V_S₀ 1 p → sdch_suppSimp K₀ V_S₀ 1 p ⊆ σ_star) ∧
        (0 < c₂ → 0 < sdch_alpha K₀ V_S₀ 2 p ∧ sdch_suppSimp K₀ V_S₀ 2 p ⊆ σ_star) ∧
        (0 < c₃ → 0 < sdch_alpha K₀ V_S₀ 3 p ∧ sdch_suppSimp K₀ V_S₀ 3 p ⊆ σ_star) := by
    intro p hp hs_pos
    obtain ⟨_, ha2_nn, ha3_nn, _, _⟩ := hSuppAlg.1 p hp
    have hs_eq : sdch_sVal K₀ V_S₀ p = sdch_alpha K₀ V_S₀ 2 p + sdch_alpha K₀ V_S₀ 3 p := rfl
    by_cases ha3 : sdch_alpha K₀ V_S₀ 3 p ≤ 0
    · have ha3_z : sdch_alpha K₀ V_S₀ 3 p = 0 := le_antisymm ha3 ha3_nn
      have ha2_pos : 0 < sdch_alpha K₀ V_S₀ 2 p := by linarith
      obtain ⟨hσ2_mem, hσ2_sub, _, _, _, _⟩ :=
        hSuppAlg.2.1 p hp 2 (Or.inr (Or.inl rfl)) ha2_pos
      refine ⟨1, 0, sdch_suppSimp K₀ V_S₀ 2 p, by norm_num, by norm_num, by norm_num,
        hσ2_mem, hσ2_sub, ?_, ?_, ?_, ?_, ?_⟩
      · unfold sdch_p1q1; rw [if_pos ha3]; simp
      · unfold sdch_p1q1; rw [if_pos ha3]; exact (hSys _ hσ2_mem hσ2_sub).1
      · intro ha1_pos
        exact hSuppAlg.2.2 p hp 1 2 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by omega) ha1_pos ha2_pos
      · intro _; exact ⟨ha2_pos, Finset.Subset.rfl⟩
      · intro h; linarith
    · have ha3_pos : 0 < sdch_alpha K₀ V_S₀ 3 p := lt_of_not_ge ha3
      obtain ⟨hσ3_mem, hσ3_sub, _, _, _, _⟩ :=
        hSuppAlg.2.1 p hp 3 (Or.inr (Or.inr rfl)) ha3_pos
      let s1 := sdch_alpha K₀ V_S₀ 3 p / sdch_sVal K₀ V_S₀ p
      have hs1_nn : 0 ≤ s1 := div_nonneg (le_of_lt ha3_pos) (le_of_lt hs_pos)
      have hs1_le1 : s1 ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (le_of_lt hs_pos)
      by_cases hs1 : s1 ≤ 1 / 2
      · have ha2_pos : 0 < sdch_alpha K₀ V_S₀ 2 p := by
          have hmul : sdch_alpha K₀ V_S₀ 3 p ≤ (1 / 2) * sdch_sVal K₀ V_S₀ p :=
            (div_le_iff₀ hs_pos).mp hs1
          linarith
        obtain ⟨hσ2_mem, hσ2_sub, _, _, _, _⟩ :=
          hSuppAlg.2.1 p hp 2 (Or.inr (Or.inl rfl)) ha2_pos
        have hsub23 : sdch_suppSimp K₀ V_S₀ 2 p ⊆ sdch_suppSimp K₀ V_S₀ 3 p :=
          hSuppAlg.2.2 p hp 2 3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by omega)
            ha2_pos ha3_pos
        have hq3_in2 : q₀ (sdch_suppSimp K₀ V_S₀ 3 p) ∈
            csus_blockCarrier K₀ V_S₀ sideOfSimp sgn (sdch_suppSimp K₀ V_S₀ 2 p) :=
          hBlock_mono _ _ hsub23 (hSys _ hσ3_mem hσ3_sub).1
        refine ⟨1, 0, sdch_suppSimp K₀ V_S₀ 2 p, by norm_num, by norm_num, by norm_num,
          hσ2_mem, hσ2_sub, ?_, ?_, ?_, ?_, ?_⟩
        · unfold sdch_p1q1; rw [if_neg ha3, if_pos hs1]; simp
        · unfold sdch_p1q1; rw [if_neg ha3, if_pos hs1]
          exact (hSys _ hσ2_mem hσ2_sub).2.2.1 (1 - 2 * s1) ⟨by linarith, by linarith⟩ _ hq3_in2
        · intro ha1_pos
          exact hSuppAlg.2.2 p hp 1 2 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by omega) ha1_pos ha2_pos
        · intro _; exact ⟨ha2_pos, Finset.Subset.rfl⟩
        · intro h; linarith
      · refine ⟨2 - 2 * s1, 2 * s1 - 1, sdch_suppSimp K₀ V_S₀ 3 p,
          by linarith, by linarith, by ring, hσ3_mem, hσ3_sub, ?_, ?_, ?_, ?_, ?_⟩
        · unfold sdch_p1q1; rw [if_neg ha3, if_neg hs1]
        · unfold sdch_p1q1; rw [if_neg ha3, if_neg hs1]; exact (hSys _ hσ3_mem hσ3_sub).1
        · intro ha1_pos
          exact hSuppAlg.2.2 p hp 1 3 (Or.inl rfl) (Or.inr (Or.inr rfl)) (by omega) ha1_pos ha3_pos
        · intro hc2_pos
          have hs1_lt1 : s1 < 1 := by linarith
          have ha3_lt_s : sdch_alpha K₀ V_S₀ 3 p < sdch_sVal K₀ V_S₀ p :=
            (div_lt_one hs_pos).mp hs1_lt1
          have ha2_pos : 0 < sdch_alpha K₀ V_S₀ 2 p := by linarith
          exact ⟨ha2_pos, hSuppAlg.2.2 p hp 2 3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
            (by omega) ha2_pos ha3_pos⟩
        · intro _; exact ⟨ha3_pos, Finset.Subset.rfl⟩

  have hH1_spec : ∀ p ∈ F_core, 0 < sdch_sVal K₀ V_S₀ p → ∀ q : R3,
      (sdch_alpha K₀ V_S₀ 3 p ≤ 0 →
        q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn (sdch_suppSimp K₀ V_S₀ 2 p)) →
      (0 < sdch_alpha K₀ V_S₀ 3 p → q = q₀ (sdch_suppSimp K₀ V_S₀ 3 p)) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∃ (d₂ d₃ : ℝ) (σ_d : Finset (Fin K₀.n)),
          0 ≤ d₂ ∧ 0 ≤ d₃ ∧ d₂ + d₃ = 1 ∧
          σ_d ∈ sdVertFinset K₀ ∧ σ_d ⊆ V_S₀ ∧
          (sdch_H1 K₀ V_S₀ H_B t p q).1 =
            d₂ • sdch_suppPos K₀ V_S₀ 2 p + d₃ • sdch_suppPos K₀ V_S₀ 3 p ∧
          (sdch_H1 K₀ V_S₀ H_B t p q).2 ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ_d ∧
          (0 < sdch_alpha K₀ V_S₀ 1 p → sdch_suppSimp K₀ V_S₀ 1 p ⊆ σ_d) ∧
          (0 < d₂ → 0 < sdch_alpha K₀ V_S₀ 2 p ∧ sdch_suppSimp K₀ V_S₀ 2 p ⊆ σ_d) ∧
          (0 < d₃ → 0 < sdch_alpha K₀ V_S₀ 3 p ∧ sdch_suppSimp K₀ V_S₀ 3 p ⊆ σ_d)) ∧
        (t = 1 → (sdch_H1 K₀ V_S₀ H_B t p q).2 = (sdch_p1q1 K₀ V_S₀ q₀ H_B p).2) := by
    intro p hp hs_pos q hq_a3_0 hq_a3_pos t ht
    obtain ⟨_, ha2_nn, ha3_nn, _, _⟩ := hSuppAlg.1 p hp
    have hs_eq : sdch_sVal K₀ V_S₀ p = sdch_alpha K₀ V_S₀ 2 p + sdch_alpha K₀ V_S₀ 3 p := rfl
    by_cases ha3 : sdch_alpha K₀ V_S₀ 3 p ≤ 0
    · have ha3_z : sdch_alpha K₀ V_S₀ 3 p = 0 := le_antisymm ha3 ha3_nn
      have ha2_pos : 0 < sdch_alpha K₀ V_S₀ 2 p := by linarith
      obtain ⟨hσ2_mem, hσ2_sub, _, _, _, _⟩ :=
        hSuppAlg.2.1 p hp 2 (Or.inr (Or.inl rfl)) ha2_pos
      have hq_in2 : q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn (sdch_suppSimp K₀ V_S₀ 2 p) :=
        hq_a3_0 ha3
      refine ⟨⟨1, 0, sdch_suppSimp K₀ V_S₀ 2 p, by norm_num, by norm_num, by norm_num,
        hσ2_mem, hσ2_sub, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · unfold sdch_H1; rw [if_pos ha3]; split_ifs <;> simp
      · unfold sdch_H1; rw [if_pos ha3]; split_ifs with ht_le
        · exact hq_in2
        · exact (hSys _ hσ2_mem hσ2_sub).2.2.1 (2 * t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
            q hq_in2
      · intro ha1_pos
        exact hSuppAlg.2.2 p hp 1 2 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by omega) ha1_pos ha2_pos
      · intro _; exact ⟨ha2_pos, Finset.Subset.rfl⟩
      · intro h; linarith
      · rintro rfl
        unfold sdch_H1 sdch_p1q1
        rw [if_pos ha3, if_pos ha3, if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
        dsimp only
        norm_num
        exact ((hSys _ hσ2_mem hσ2_sub).2.2.2 q hq_in2).2
    · have ha3_pos : 0 < sdch_alpha K₀ V_S₀ 3 p := lt_of_not_ge ha3
      have hq_eq : q = q₀ (sdch_suppSimp K₀ V_S₀ 3 p) := hq_a3_pos ha3_pos
      obtain ⟨hσ3_mem, hσ3_sub, _, _, _, _⟩ :=
        hSuppAlg.2.1 p hp 3 (Or.inr (Or.inr rfl)) ha3_pos
      have hq_in3 : q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn (sdch_suppSimp K₀ V_S₀ 3 p) := by
        rw [hq_eq]; exact (hSys _ hσ3_mem hσ3_sub).1
      let s1 := sdch_alpha K₀ V_S₀ 3 p / sdch_sVal K₀ V_S₀ p
      have hs1_nn : 0 ≤ s1 := div_nonneg (le_of_lt ha3_pos) (le_of_lt hs_pos)
      have hs1_le1 : s1 ≤ 1 := div_le_one_of_le₀ (by linarith) (le_of_lt hs_pos)
      by_cases hs1 : s1 ≤ 1 / 2
      · have ha2_pos : 0 < sdch_alpha K₀ V_S₀ 2 p := by
          have hmul : sdch_alpha K₀ V_S₀ 3 p ≤ (1 / 2) * sdch_sVal K₀ V_S₀ p :=
            (div_le_iff₀ hs_pos).mp hs1
          linarith
        obtain ⟨hσ2_mem, hσ2_sub, _, _, _, _⟩ :=
          hSuppAlg.2.1 p hp 2 (Or.inr (Or.inl rfl)) ha2_pos
        have hsub23 : sdch_suppSimp K₀ V_S₀ 2 p ⊆ sdch_suppSimp K₀ V_S₀ 3 p :=
          hSuppAlg.2.2 p hp 2 3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by omega)
            ha2_pos ha3_pos
        refine ⟨?_, ?_⟩
        · by_cases ht_le : t ≤ 1 / 2
          · let s1_t := (1 - 2 * t) * s1
            have hs1t_nn : 0 ≤ s1_t := mul_nonneg (by linarith [ht.1]) hs1_nn
            have hs1t_le : s1_t ≤ 1 := by nlinarith [ht.1]
            refine ⟨1 - s1_t, s1_t, sdch_suppSimp K₀ V_S₀ 3 p,
              by linarith, hs1t_nn, by ring, hσ3_mem, hσ3_sub, ?_, ?_, ?_, ?_, ?_⟩
            · unfold sdch_H1; rw [if_neg ha3, if_pos hs1, if_pos ht_le]
            · unfold sdch_H1; rw [if_neg ha3, if_pos hs1, if_pos ht_le]; exact hq_in3
            · intro ha1_pos
              exact hSuppAlg.2.2 p hp 1 3 (Or.inl rfl) (Or.inr (Or.inr rfl)) (by omega)
                ha1_pos ha3_pos
            · intro _; exact ⟨ha2_pos, hsub23⟩
            · intro _; exact ⟨ha3_pos, Finset.Subset.rfl⟩
          · have hq_in2 : q ∈
                csus_blockCarrier K₀ V_S₀ sideOfSimp sgn (sdch_suppSimp K₀ V_S₀ 2 p) :=
              hBlock_mono _ _ hsub23 hq_in3
            refine ⟨1, 0, sdch_suppSimp K₀ V_S₀ 2 p, by norm_num, by norm_num, by norm_num,
              hσ2_mem, hσ2_sub, ?_, ?_, ?_, ?_, ?_⟩
            · unfold sdch_H1; rw [if_neg ha3, if_pos hs1, if_neg ht_le]; simp
            · unfold sdch_H1; rw [if_neg ha3, if_pos hs1, if_neg ht_le]
              exact (hSys _ hσ2_mem hσ2_sub).2.2.1 ((2 * t - 1) * (1 - 2 * s1))
                ⟨mul_nonneg (by linarith) (by linarith), by nlinarith [ht.2]⟩ q hq_in2
            · intro ha1_pos
              exact hSuppAlg.2.2 p hp 1 2 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by omega)
                ha1_pos ha2_pos
            · intro _; exact ⟨ha2_pos, Finset.Subset.rfl⟩
            · intro h; linarith
        · rintro rfl
          unfold sdch_H1 sdch_p1q1
          rw [if_neg ha3, if_pos hs1, if_neg ha3, if_pos hs1,
            if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
          dsimp only
          rw [hq_eq]
          congr 2; ring
      · refine ⟨?_, ?_⟩
        · by_cases ht_le : t ≤ 1 / 2
          · let s1_t := (1 - 2 * t) * s1 + (2 * t) * (2 * s1 - 1)
            have hs1t_nn : 0 ≤ s1_t := by nlinarith [ht.1]
            have hs1t_le : s1_t ≤ 1 := by nlinarith [ht.1]
            refine ⟨1 - s1_t, s1_t, sdch_suppSimp K₀ V_S₀ 3 p,
              by linarith, hs1t_nn, by ring, hσ3_mem, hσ3_sub, ?_, ?_, ?_, ?_, ?_⟩
            · unfold sdch_H1; rw [if_neg ha3, if_neg hs1, if_pos ht_le]
            · unfold sdch_H1; rw [if_neg ha3, if_neg hs1, if_pos ht_le]; exact hq_in3
            · intro ha1_pos
              exact hSuppAlg.2.2 p hp 1 3 (Or.inl rfl) (Or.inr (Or.inr rfl)) (by omega)
                ha1_pos ha3_pos
            · intro hd2_pos
              have hs1_lt1 : s1 < 1 := by nlinarith [ht.1]
              have ha3_lt_s : sdch_alpha K₀ V_S₀ 3 p < sdch_sVal K₀ V_S₀ p :=
                (div_lt_one hs_pos).mp hs1_lt1
              have ha2_pos : 0 < sdch_alpha K₀ V_S₀ 2 p := by linarith
              exact ⟨ha2_pos, hSuppAlg.2.2 p hp 2 3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
                (by omega) ha2_pos ha3_pos⟩
            · intro _; exact ⟨ha3_pos, Finset.Subset.rfl⟩
          · refine ⟨2 - 2 * s1, 2 * s1 - 1, sdch_suppSimp K₀ V_S₀ 3 p,
              by linarith, by linarith, by ring, hσ3_mem, hσ3_sub, ?_, ?_, ?_, ?_, ?_⟩
            · unfold sdch_H1; rw [if_neg ha3, if_neg hs1, if_neg ht_le]
            · unfold sdch_H1; rw [if_neg ha3, if_neg hs1, if_neg ht_le]; exact hq_in3
            · intro ha1_pos
              exact hSuppAlg.2.2 p hp 1 3 (Or.inl rfl) (Or.inr (Or.inr rfl)) (by omega)
                ha1_pos ha3_pos
            · intro hd2_pos
              have hs1_lt1 : s1 < 1 := by linarith
              have ha3_lt_s : sdch_alpha K₀ V_S₀ 3 p < sdch_sVal K₀ V_S₀ p :=
                (div_lt_one hs_pos).mp hs1_lt1
              have ha2_pos : 0 < sdch_alpha K₀ V_S₀ 2 p := by linarith
              exact ⟨ha2_pos, hSuppAlg.2.2 p hp 2 3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
                (by omega) ha2_pos ha3_pos⟩
            · intro _; exact ⟨ha3_pos, Finset.Subset.rfl⟩
        · rintro rfl
          unfold sdch_H1 sdch_p1q1
          rw [if_neg ha3, if_neg hs1, if_neg ha3, if_neg hs1,
            if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
          exact hq_eq

  have hMaps_j : Set.MapsTo (sdch_jSimp K₀ V_S₀ q₀ H_B ε₀) F_core S_eps := by
    intro p hp
    obtain ⟨ha1_nn, ha2_nn, ha3_nn, ha_sum, _⟩ := hSuppAlg.1 p hp
    let s := sdch_sVal K₀ V_S₀ p
    have hs_eq : s = sdch_alpha K₀ V_S₀ 2 p + sdch_alpha K₀ V_S₀ 3 p := rfl
    have ha1_eq : sdch_alpha K₀ V_S₀ 1 p = 1 - s := by linarith
    by_cases hs13 : s ≤ 1 / 3
    · have ha1_pos : 0 < sdch_alpha K₀ V_S₀ 1 p := by linarith
      obtain ⟨hσ1_mem, hσ1_sub, _, _, _, _⟩ := hSuppAlg.2.1 p hp 1 (Or.inl rfl) ha1_pos
      unfold sdch_jSimp
      dsimp only
      rw [if_pos hs13]
      simpa using hComb3Join p hp (sdch_suppSimp K₀ V_S₀ 1 p) hσ1_mem hσ1_sub
        (q₀ (sdch_suppSimp K₀ V_S₀ 1 p)) (hSys _ hσ1_mem hσ1_sub).1
        1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨ha1_pos, Finset.Subset.rfl⟩) (fun h => by linarith) (fun h => by linarith)
    · have hs_pos : 0 < s := by linarith
      obtain ⟨c₂, c₃, σ_star, hc₂, hc₃, hc_sum, hσs_mem, hσs_sub, hp1_eq, hq1_mem,
        h1_sub, h2_imp, h3_imp⟩ := hP1Q1_spec p hp hs_pos
      by_cases hs23 : s ≤ 2 / 3
      · have ha1_pos : 0 < sdch_alpha K₀ V_S₀ 1 p := by linarith
        obtain ⟨hσ1_mem, hσ1_sub, _, _, _, _⟩ := hSuppAlg.2.1 p hp 1 (Or.inl rfl) ha1_pos
        have hq1_in1 : (sdch_p1q1 K₀ V_S₀ q₀ H_B p).2 ∈
            csus_blockCarrier K₀ V_S₀ sideOfSimp sgn (sdch_suppSimp K₀ V_S₀ 1 p) :=
          hBlock_mono _ _ (h1_sub ha1_pos) hq1_mem
        have hQ_mem : H_B (sdch_suppSimp K₀ V_S₀ 1 p)
            (2 - 3 * s, (sdch_p1q1 K₀ V_S₀ q₀ H_B p).2) ∈
            csus_blockCarrier K₀ V_S₀ sideOfSimp sgn (sdch_suppSimp K₀ V_S₀ 1 p) :=
          (hSys _ hσ1_mem hσ1_sub).2.2.1 (2 - 3 * s) ⟨by linarith, by linarith⟩ _ hq1_in1
        unfold sdch_jSimp
        dsimp only
        rw [if_neg hs13, if_pos hs23]
        simpa using hComb3Join p hp (sdch_suppSimp K₀ V_S₀ 1 p) hσ1_mem hσ1_sub _ hQ_mem
          1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (fun _ => ⟨ha1_pos, Finset.Subset.rfl⟩) (fun h => by linarith) (fun h => by linarith)
      · have hs_le1 : s ≤ 1 := by linarith
        unfold sdch_jSimp
        dsimp only
        rw [if_neg hs13, if_neg hs23]
        have hP_eq : (3 - 3 * s) • sdch_suppPos K₀ V_S₀ 1 p +
            (3 * s - 2) • (sdch_p1q1 K₀ V_S₀ q₀ H_B p).1 =
            (3 - 3 * s) • sdch_suppPos K₀ V_S₀ 1 p +
            ((3 * s - 2) * c₂) • sdch_suppPos K₀ V_S₀ 2 p +
            ((3 * s - 2) * c₃) • sdch_suppPos K₀ V_S₀ 3 p := by
          rw [hp1_eq, smul_add, smul_smul, smul_smul, ← add_assoc]
        rw [hP_eq]
        refine hComb3Join p hp σ_star hσs_mem hσs_sub _ hq1_mem
          (3 - 3 * s) ((3 * s - 2) * c₂) ((3 * s - 2) * c₃)
          (by linarith) (mul_nonneg (by linarith) hc₂) (mul_nonneg (by linarith) hc₃)
          (by nlinarith) ?_ ?_ ?_
        · intro hpos; have ha1_pos : 0 < sdch_alpha K₀ V_S₀ 1 p := by linarith
          exact ⟨ha1_pos, h1_sub ha1_pos⟩
        · intro hpos
          have hc₂_pos : 0 < c₂ := pos_of_mul_pos_right hpos (by linarith)
          exact h2_imp hc₂_pos
        · intro hpos
          have hc₃_pos : 0 < c₃ := pos_of_mul_pos_right hpos (by linarith)
          exact h3_imp hc₃_pos

  
  have hUnpack_z : ∀ z ∈ S_eps,
      let p := π₀ z
      let q := p + ε₀⁻¹ • (z - p)
      p ∈ F_core ∧
      z = (1 - ε₀) • p + ε₀ • q ∧
      (sdch_alpha K₀ V_S₀ 3 p ≤ 0 → 0 < sdch_sVal K₀ V_S₀ p →
        q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn (sdch_suppSimp K₀ V_S₀ 2 p)) ∧
      (0 < sdch_alpha K₀ V_S₀ 3 p → q = q₀ (sdch_suppSimp K₀ V_S₀ 3 p)) ∧
      ∃ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ ∧
        q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ ∧
        (∀ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3) → 0 < sdch_alpha K₀ V_S₀ k p →
          sdch_suppSimp K₀ V_S₀ k p ⊆ σ) := by
    intro z hz
    obtain ⟨hp, hz_eq, σ, hσ_mem, hσ_sub, ⟨u_m, hu_m_pos, hu_m_def⟩, hsupp_σ, hq_mem⟩ :=
      hJoin_rev z hz.1 hz.2.1 hz.2.2
    let p := π₀ z
    let q := p + ε₀⁻¹ • (z - p)
    have h_k_sub : ∀ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3) → 0 < sdch_alpha K₀ V_S₀ k p →
        sdch_suppSimp K₀ V_S₀ k p ⊆ σ := by
      intro k hk ha_pos
      obtain ⟨_, _, _, _, ⟨u_k, _, hu_k_pos, hdef_uk, _⟩, _⟩ := hSuppAlg.2.1 p hp k hk ha_pos
      rw [← hdef_uk]
      exact hsupp_σ u_k hu_k_pos
    have hσ_card := hCard σ hσ_mem hσ_sub
    have hu_m_VS1 : u_m ∈ V_S₁ := by
      simp only [V_S₁, csus_VS1, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hu_m_def]; exact hσ_sub
    refine ⟨hp, hz_eq, ?_, ?_, σ, hσ_mem, hσ_sub, hq_mem, h_k_sub⟩
    · intro ha3_le hs_pos
      obtain ⟨_, ha2_nn, ha3_nn, _, _⟩ := hSuppAlg.1 p hp
      have ha2_pos : 0 < sdch_alpha K₀ V_S₀ 2 p := by
        have : sdch_sVal K₀ V_S₀ p = sdch_alpha K₀ V_S₀ 2 p + sdch_alpha K₀ V_S₀ 3 p := rfl
        linarith
      have hsub2 : sdch_suppSimp K₀ V_S₀ 2 p ⊆ σ := h_k_sub 2 (Or.inr (Or.inl rfl)) ha2_pos
      have hcard2 : (sdch_suppSimp K₀ V_S₀ 2 p).card = 2 :=
        (hSuppAlg.2.1 p hp 2 (Or.inr (Or.inl rfl)) ha2_pos).2.2.1
      have hnot3 : σ.card ≠ 3 := by
        intro hc3
        have hu_m_3 : u_m ∈ sdch_VS1k K₀ V_S₀ 3 :=
          Finset.mem_filter.mpr ⟨hu_m_VS1, by rw [hu_m_def, hc3]⟩
        have hw_nn : ∀ u, 0 ≤ csus_baryCoords K₀ p u :=
          ((hFlag_iff _).mp (_hBary_right p (_hF_sub hp)).1).1
        have ha3_ge : csus_baryCoords K₀ p u_m ≤ sdch_alpha K₀ V_S₀ 3 p :=
          Finset.single_le_sum (fun b _ => hw_nn b) hu_m_3
        linarith
      have hσ_eq : sdch_suppSimp K₀ V_S₀ 2 p = σ :=
        Finset.eq_of_subset_of_card_le hsub2 (by omega)
      rwa [hσ_eq]
    · intro ha3_pos
      have hsub3 : sdch_suppSimp K₀ V_S₀ 3 p ⊆ σ := h_k_sub 3 (Or.inr (Or.inr rfl)) ha3_pos
      obtain ⟨hσ3_mem, hσ3_sub, hcard3, _, _, _⟩ :=
        hSuppAlg.2.1 p hp 3 (Or.inr (Or.inr rfl)) ha3_pos
      have hσ_eq : sdch_suppSimp K₀ V_S₀ 3 p = σ :=
        Finset.eq_of_subset_of_card_le hsub3 (by omega)
      have hq_in3 : q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn (sdch_suppSimp K₀ V_S₀ 3 p) := by
        rwa [hσ_eq]
      exact hBlock_tri_uniq _ hσ3_mem hσ3_sub hcard3 q hq_in3 _ (hSys _ hσ3_mem hσ3_sub).1

  have hVec1 : ∀ (x b₁ b₂ b₃ : R3) (c₁ c₂ c₃ γ : ℝ),
      x = c₁ • b₁ + c₂ • b₂ + c₃ • b₃ →
      (1 - γ) • x + γ • b₁ =
        ((1 - γ) * c₁ + γ) • b₁ + ((1 - γ) * c₂) • b₂ + ((1 - γ) * c₃) • b₃ := by
    rintro _ b₁ b₂ b₃ c₁ c₂ c₃ γ rfl
    simp only [smul_add, smul_smul, add_smul]
    abel
  have hVec2 : ∀ (x b₁ b₂ b₃ : R3) (c₁ c₂ c₃ s : ℝ),
      x = c₁ • b₁ + c₂ • b₂ + c₃ • b₃ → c₁ = 1 - s →
      s⁻¹ • (x - (1 - s) • b₁) = (s⁻¹ * c₂) • b₂ + (s⁻¹ * c₃) • b₃ := by
    rintro _ b₁ b₂ b₃ _ c₂ c₃ s rfl rfl
    have h : ((1 - s) • b₁ + c₂ • b₂ + c₃ • b₃) - (1 - s) • b₁ = c₂ • b₂ + c₃ • b₃ := by abel
    rw [h, smul_add, smul_smul, smul_smul]
  have hVec3 : ∀ (x y b₁ b₂ b₃ : R3) (c₁ c₂ c₃ m s : ℝ),
      x = c₁ • b₁ + c₂ • b₂ + c₃ • b₃ →
      y = (s⁻¹ * c₂) • b₂ + (s⁻¹ * c₃) • b₃ →
      ∀ γ : ℝ, (1 - γ) • x + γ • ((1 - m) • b₁ + m • y) =
        ((1 - γ) * c₁ + γ * (1 - m)) • b₁ +
        ((1 - γ + γ * m * s⁻¹) * c₂) • b₂ +
        ((1 - γ + γ * m * s⁻¹) * c₃) • b₃ := by
    rintro _ _ b₁ b₂ b₃ c₁ c₂ c₃ m s rfl rfl γ
    calc (1 - γ) • (c₁ • b₁ + c₂ • b₂ + c₃ • b₃) +
           γ • ((1 - m) • b₁ + m • ((s⁻¹ * c₂) • b₂ + (s⁻¹ * c₃) • b₃))
        = (((1 - γ) * c₁) • b₁ + (γ * (1 - m)) • b₁) +
          (((1 - γ) * c₂) • b₂ + (γ * (m * (s⁻¹ * c₂))) • b₂) +
          (((1 - γ) * c₃) • b₃ + (γ * (m * (s⁻¹ * c₃))) • b₃) := by
            simp only [smul_add, smul_smul]; abel
      _ = ((1 - γ) * c₁ + γ * (1 - m)) • b₁ +
          ((1 - γ + γ * m * s⁻¹) * c₂) • b₂ +
          ((1 - γ + γ * m * s⁻¹) * c₃) • b₃ := by
            simp only [← add_smul]
            rw [show (1 - γ) * c₂ + γ * (m * (s⁻¹ * c₂)) = (1 - γ + γ * m * s⁻¹) * c₂ by ring,
                show (1 - γ) * c₃ + γ * (m * (s⁻¹ * c₃)) = (1 - γ + γ * m * s⁻¹) * c₃ by ring]
  have hMaps_H : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_eps,
      sdch_HSimp K₀ V_S₀ q₀ H_B ε₀ (u, z) ∈ S_eps := by
    intro u hu z hz
    obtain ⟨hp, _, hq_a3_0, hq_a3_pos, σ, hσ_mem, hσ_sub, hq_mem, h_k_sub⟩ := hUnpack_z z hz
    let p := π₀ z
    let q := p + ε₀⁻¹ • (z - p)
    obtain ⟨ha1_nn, ha2_nn, ha3_nn, ha_sum, hp_exp⟩ := hSuppAlg.1 p hp
    let a1 := sdch_alpha K₀ V_S₀ 1 p
    let a2 := sdch_alpha K₀ V_S₀ 2 p
    let a3 := sdch_alpha K₀ V_S₀ 3 p
    let s := sdch_sVal K₀ V_S₀ p
    have hs_eq : s = a2 + a3 := rfl
    have ha1_eq : a1 = 1 - s := by linarith
    have hs_le1 : s ≤ 1 := by linarith
    by_cases hs16 : s ≤ 1 / 6
    · have ha1_pos : 0 < a1 := by linarith
      obtain ⟨hσ1_mem, hσ1_sub, _, _, _, _⟩ := hSuppAlg.2.1 p hp 1 (Or.inl rfl) ha1_pos
      have hq_in1 : q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn (sdch_suppSimp K₀ V_S₀ 1 p) :=
        hBlock_mono _ _ (h_k_sub 1 (Or.inl rfl) ha1_pos) hq_mem
      unfold sdch_HSimp
      dsimp only
      rw [if_pos hs16]
      by_cases hu13 : u ≤ 1 / 3
      · rw [if_pos hu13]
        have hP_eq := hVec1 p (sdch_suppPos K₀ V_S₀ 1 p) (sdch_suppPos K₀ V_S₀ 2 p)
          (sdch_suppPos K₀ V_S₀ 3 p) a1 a2 a3 (3 * u) hp_exp
        rw [hP_eq]
        refine hComb3Join p hp σ hσ_mem hσ_sub q hq_mem
          ((1 - 3 * u) * a1 + 3 * u) ((1 - 3 * u) * a2) ((1 - 3 * u) * a3)
          (by nlinarith [hu.1]) (mul_nonneg (by linarith) ha2_nn) (mul_nonneg (by linarith) ha3_nn)
          (by nlinarith)
          (fun _ => ⟨ha1_pos, h_k_sub 1 (Or.inl rfl) ha1_pos⟩)
          (fun h => by
            have ha2_p : 0 < a2 := by nlinarith
            exact ⟨ha2_p, h_k_sub 2 (Or.inr (Or.inl rfl)) ha2_p⟩)
          (fun h => by
            have ha3_p : 0 < a3 := by nlinarith
            exact ⟨ha3_p, h_k_sub 3 (Or.inr (Or.inr rfl)) ha3_p⟩)
      · rw [if_neg hu13]
        by_cases hu23 : u ≤ 2 / 3
        · rw [if_pos hu23]
          simpa using hComb3Join p hp (sdch_suppSimp K₀ V_S₀ 1 p) hσ1_mem hσ1_sub q hq_in1
            1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (fun _ => ⟨ha1_pos, Finset.Subset.rfl⟩) (fun h => by linarith) (fun h => by linarith)
        · rw [if_neg hu23]
          have hQ : H_B (sdch_suppSimp K₀ V_S₀ 1 p) (3 * u - 2, q) ∈
              csus_blockCarrier K₀ V_S₀ sideOfSimp sgn (sdch_suppSimp K₀ V_S₀ 1 p) :=
            (hSys _ hσ1_mem hσ1_sub).2.2.1 (3 * u - 2) ⟨by linarith, by linarith [hu.2]⟩ q hq_in1
          simpa using hComb3Join p hp (sdch_suppSimp K₀ V_S₀ 1 p) hσ1_mem hσ1_sub _ hQ
            1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (fun _ => ⟨ha1_pos, Finset.Subset.rfl⟩) (fun h => by linarith) (fun h => by linarith)
    · have hs_pos : 0 < s := by linarith
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      let m_s := max (0 : ℝ) (3 * s - 2)
      let lam := min (1 : ℝ) (6 * s - 1)
      have hms_nn : 0 ≤ m_s := le_max_left 0 _
      have hms_le1 : m_s ≤ 1 := max_le (by norm_num) (by linarith)
      have hms_imp_a1 : 0 < 1 - m_s → 0 < a1 := by
        intro hpos
        have hlt : 3 * s - 2 < 1 := lt_of_le_of_lt (le_max_right 0 (3 * s - 2)) (by linarith)
        linarith
      have hlam_nn : 0 ≤ lam := le_min (by norm_num) (by linarith)
      have hlam_le1 : lam ≤ 1 := min_le_left 1 _
      unfold sdch_HSimp
      dsimp only
      rw [if_neg hs16]
      by_cases hu13 : u ≤ 1 / 3
      · rw [if_pos hu13]
        have hp_bdry_eq := hVec2 p (sdch_suppPos K₀ V_S₀ 1 p) (sdch_suppPos K₀ V_S₀ 2 p)
          (sdch_suppPos K₀ V_S₀ 3 p) a1 a2 a3 s hp_exp ha1_eq
        have hP_eq := hVec3 p (s⁻¹ • (p - (1 - s) • sdch_suppPos K₀ V_S₀ 1 p))
          (sdch_suppPos K₀ V_S₀ 1 p) (sdch_suppPos K₀ V_S₀ 2 p) (sdch_suppPos K₀ V_S₀ 3 p)
          a1 a2 a3 m_s s hp_exp hp_bdry_eq (3 * u)
        rw [hP_eq]
        have hfac_nn : 0 ≤ 1 - 3 * u + (3 * u) * m_s * s⁻¹ :=
          add_nonneg (by linarith)
            (mul_nonneg (mul_nonneg (by linarith [hu.1]) hms_nn) (inv_nonneg.mpr (le_of_lt hs_pos)))
        refine hComb3Join p hp σ hσ_mem hσ_sub q hq_mem
          ((1 - 3 * u) * a1 + (3 * u) * (1 - m_s))
          ((1 - 3 * u + (3 * u) * m_s * s⁻¹) * a2)
          ((1 - 3 * u + (3 * u) * m_s * s⁻¹) * a3)
          (add_nonneg (mul_nonneg (by linarith) ha1_nn)
            (mul_nonneg (by linarith [hu.1]) (by linarith)))
          (mul_nonneg hfac_nn ha2_nn)
          (mul_nonneg hfac_nn ha3_nn)
          (by
            have hmul_s : s⁻¹ * (a2 + a3) = 1 := inv_mul_cancel₀ hs_ne
            calc ((1 - 3 * u) * a1 + (3 * u) * (1 - m_s)) +
                ((1 - 3 * u + (3 * u) * m_s * s⁻¹) * a2) +
                ((1 - 3 * u + (3 * u) * m_s * s⁻¹) * a3)
                = (1 - 3 * u) * (a1 + a2 + a3) + (3 * u) * (1 - m_s) +
                    (3 * u) * m_s * (s⁻¹ * (a2 + a3)) := by ring
              _ = (1 - 3 * u) * 1 + (3 * u) * (1 - m_s) + (3 * u) * m_s * 1 := by
                    rw [ha_sum, hmul_s]
              _ = 1 := by ring)
          (fun hc1 => by
            have ha1_p : 0 < a1 := by
              by_cases h1m : 0 < 1 - m_s
              · exact hms_imp_a1 h1m
              · nlinarith [hu.1]
            exact ⟨ha1_p, h_k_sub 1 (Or.inl rfl) ha1_p⟩)
          (fun hc2 => by
            have ha2_p : 0 < a2 := pos_of_mul_pos_right hc2 hfac_nn
            exact ⟨ha2_p, h_k_sub 2 (Or.inr (Or.inl rfl)) ha2_p⟩)
          (fun hc3 => by
            have ha3_p : 0 < a3 := pos_of_mul_pos_right hc3 hfac_nn
            exact ⟨ha3_p, h_k_sub 3 (Or.inr (Or.inr rfl)) ha3_p⟩)
      · rw [if_neg hu13]
        by_cases hu23 : u ≤ 2 / 3
        · rw [if_pos hu23]
          have ht_Icc : (3 * u - 1) * lam ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg (by linarith) hlam_nn, by nlinarith⟩
          obtain ⟨⟨d₂, d₃, σ_d, hd₂, hd₃, hd_sum, hσd_mem, hσd_sub, hPd_eq, hQd_mem,
            h1_d, h2_d, h3_d⟩, _⟩ :=
            hH1_spec p hp hs_pos q (fun ha3_le => hq_a3_0 ha3_le hs_pos) hq_a3_pos _ ht_Icc
          have hP_eq : (1 - m_s) • sdch_suppPos K₀ V_S₀ 1 p +
              m_s • (sdch_H1 K₀ V_S₀ H_B ((3 * u - 1) * lam) p q).1 =
              (1 - m_s) • sdch_suppPos K₀ V_S₀ 1 p +
              (m_s * d₂) • sdch_suppPos K₀ V_S₀ 2 p +
              (m_s * d₃) • sdch_suppPos K₀ V_S₀ 3 p := by
            rw [hPd_eq, smul_add, smul_smul, smul_smul, ← add_assoc]
          rw [hP_eq]
          exact hComb3Join p hp σ_d hσd_mem hσd_sub _ hQd_mem
            (1 - m_s) (m_s * d₂) (m_s * d₃)
            (by linarith) (mul_nonneg hms_nn hd₂) (mul_nonneg hms_nn hd₃) (by nlinarith)
            (fun hc1 => ⟨hms_imp_a1 hc1, h1_d (hms_imp_a1 hc1)⟩)
            (fun hc2 => h2_d (pos_of_mul_pos_right hc2 hms_nn))
            (fun hc3 => h3_d (pos_of_mul_pos_right hc3 hms_nn))
        · rw [if_neg hu23]
          by_cases hs23 : 2 / 3 ≤ s
          · rw [if_pos hs23]
            obtain ⟨c₂, c₃, σ_star, hc₂, hc₃, hc_sum, hσs_mem, hσs_sub, hp1_eq, hq1_mem,
              h1_sub, h2_imp, h3_imp⟩ := hP1Q1_spec p hp hs_pos
            have hP_eq : (3 - 3 * s) • sdch_suppPos K₀ V_S₀ 1 p +
                (3 * s - 2) • (sdch_p1q1 K₀ V_S₀ q₀ H_B p).1 =
                (3 - 3 * s) • sdch_suppPos K₀ V_S₀ 1 p +
                ((3 * s - 2) * c₂) • sdch_suppPos K₀ V_S₀ 2 p +
                ((3 * s - 2) * c₃) • sdch_suppPos K₀ V_S₀ 3 p := by
              rw [hp1_eq, smul_add, smul_smul, smul_smul, ← add_assoc]
            rw [hP_eq]
            exact hComb3Join p hp σ_star hσs_mem hσs_sub _ hq1_mem
              (3 - 3 * s) ((3 * s - 2) * c₂) ((3 * s - 2) * c₃)
              (by linarith) (mul_nonneg (by linarith) hc₂) (mul_nonneg (by linarith) hc₃)
              (by nlinarith)
              (fun hc1 => by
                have ha1_p : 0 < a1 := by linarith
                exact ⟨ha1_p, h1_sub ha1_p⟩)
              (fun hc2 => h2_imp (pos_of_mul_pos_right hc2 (by linarith)))
              (fun hc3 => h3_imp (pos_of_mul_pos_right hc3 (by linarith)))
          · rw [if_neg hs23]
            have ha1_pos : 0 < a1 := by linarith
            obtain ⟨hσ1_mem, hσ1_sub, _, _, _, _⟩ := hSuppAlg.2.1 p hp 1 (Or.inl rfl) ha1_pos
            obtain ⟨⟨_, _, σ_d, _, _, _, _, _, _, hQmid_mem, h1_d, _, _⟩, _⟩ :=
              hH1_spec p hp hs_pos q (fun ha3_le => hq_a3_0 ha3_le hs_pos) hq_a3_pos
                lam ⟨hlam_nn, hlam_le1⟩
            have hQmid_in1 : (sdch_H1 K₀ V_S₀ H_B lam p q).2 ∈
                csus_blockCarrier K₀ V_S₀ sideOfSimp sgn (sdch_suppSimp K₀ V_S₀ 1 p) :=
              hBlock_mono _ _ (h1_d ha1_pos) hQmid_mem
            have hmin_nn : 0 ≤ min (1 : ℝ) (2 - 3 * s) := le_min (by norm_num) (by linarith)
            have hmin_le1 : min (1 : ℝ) (2 - 3 * s) ≤ 1 := min_le_left 1 _
            have hQ_mem : H_B (sdch_suppSimp K₀ V_S₀ 1 p)
                ((3 * u - 2) * min (1 : ℝ) (2 - 3 * s), (sdch_H1 K₀ V_S₀ H_B lam p q).2) ∈
                csus_blockCarrier K₀ V_S₀ sideOfSimp sgn (sdch_suppSimp K₀ V_S₀ 1 p) :=
              (hSys _ hσ1_mem hσ1_sub).2.2.1 _
                ⟨mul_nonneg (by linarith) hmin_nn, by nlinarith [hu.2]⟩ _ hQmid_in1
            simpa using hComb3Join p hp (sdch_suppSimp K₀ V_S₀ 1 p) hσ1_mem hσ1_sub _ hQ_mem
              1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (fun _ => ⟨ha1_pos, Finset.Subset.rfl⟩) (fun h => by linarith) (fun h => by linarith)

  have hEnd_H : ∀ z ∈ S_eps, sdch_HSimp K₀ V_S₀ q₀ H_B ε₀ (0, z) = z ∧
      sdch_HSimp K₀ V_S₀ q₀ H_B ε₀ (1, z) = sdch_jSimp K₀ V_S₀ q₀ H_B ε₀ (π₀ z) := by
    intro z hz
    obtain ⟨hp, hz_eq, hq_a3_0, hq_a3_pos, σ, hσ_mem, hσ_sub, hq_mem, h_k_sub⟩ := hUnpack_z z hz
    let p := π₀ z
    let q := p + ε₀⁻¹ • (z - p)
    obtain ⟨ha1_nn, ha2_nn, ha3_nn, ha_sum, _⟩ := hSuppAlg.1 p hp
    let s := sdch_sVal K₀ V_S₀ p
    have hs_eq : s = sdch_alpha K₀ V_S₀ 2 p + sdch_alpha K₀ V_S₀ 3 p := rfl
    have ha1_eq : sdch_alpha K₀ V_S₀ 1 p = 1 - s := by linarith
    refine ⟨?_, ?_⟩
    · unfold sdch_HSimp
      dsimp only
      by_cases hs16 : s ≤ 1 / 6
      · rw [if_pos hs16, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 3)]
        simp only [mul_zero, sub_zero, one_smul, zero_smul, add_zero]
        exact hz_eq.symm
      · rw [if_neg hs16, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 3)]
        simp only [mul_zero, sub_zero, one_smul, zero_smul, add_zero]
        exact hz_eq.symm
    · unfold sdch_HSimp sdch_jSimp
      dsimp only
      have h1_not13 : ¬ ((1 : ℝ) ≤ 1 / 3) := by norm_num
      have h1_not23 : ¬ ((1 : ℝ) ≤ 2 / 3) := by norm_num
      by_cases hs16 : s ≤ 1 / 6
      · have hs13 : s ≤ 1 / 3 := by linarith
        have ha1_pos : 0 < sdch_alpha K₀ V_S₀ 1 p := by linarith
        obtain ⟨hσ1_mem, hσ1_sub, _, _, _, _⟩ := hSuppAlg.2.1 p hp 1 (Or.inl rfl) ha1_pos
        have hq_in1 : q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn (sdch_suppSimp K₀ V_S₀ 1 p) :=
          hBlock_mono _ _ (h_k_sub 1 (Or.inl rfl) ha1_pos) hq_mem
        rw [if_pos hs16, if_neg h1_not13, if_neg h1_not23, if_pos hs13]
        congr 1; congr 1
        norm_num
        exact ((hSys _ hσ1_mem hσ1_sub).2.2.2 q hq_in1).2
      · have hs_pos : 0 < s := by linarith
        rw [if_neg hs16, if_neg h1_not13, if_neg h1_not23]
        by_cases hs13 : s ≤ 1 / 3
        · have hs_not23 : ¬ (2 / 3 ≤ s) := by linarith
          have ha1_pos : 0 < sdch_alpha K₀ V_S₀ 1 p := by linarith
          obtain ⟨hσ1_mem, hσ1_sub, _, _, _, _⟩ := hSuppAlg.2.1 p hp 1 (Or.inl rfl) ha1_pos
          let lam := min (1 : ℝ) (6 * s - 1)
          have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨le_min (by norm_num) (by linarith), min_le_left 1 _⟩
          obtain ⟨⟨_, _, σ_d, _, _, _, _, _, _, hQmid_mem, h1_d, _, _⟩, _⟩ :=
            hH1_spec p hp hs_pos q (fun ha3_le => hq_a3_0 ha3_le hs_pos) hq_a3_pos lam hlam_Icc
          have hQmid_in1 : (sdch_H1 K₀ V_S₀ H_B lam p q).2 ∈
              csus_blockCarrier K₀ V_S₀ sideOfSimp sgn (sdch_suppSimp K₀ V_S₀ 1 p) :=
            hBlock_mono _ _ (h1_d ha1_pos) hQmid_mem
          rw [if_neg hs_not23, if_pos hs13]
          have hmin1 : min (1 : ℝ) (2 - 3 * s) = 1 := min_eq_left (by linarith)
          congr 1; congr 1
          rw [hmin1]; norm_num
          exact ((hSys _ hσ1_mem hσ1_sub).2.2.2 _ hQmid_in1).2
        · rw [if_neg hs13]
          by_cases hs_ge23 : 2 / 3 ≤ s
          · rw [if_pos hs_ge23]
            by_cases hs_le23 : s ≤ 2 / 3
            · have hs_eq23 : s = 2 / 3 := le_antisymm hs_le23 hs_ge23
              have ha1_pos : 0 < sdch_alpha K₀ V_S₀ 1 p := by linarith
              obtain ⟨hσ1_mem, hσ1_sub, _, _, _, _⟩ := hSuppAlg.2.1 p hp 1 (Or.inl rfl) ha1_pos
              obtain ⟨_, _, σ_star, _, _, _, _, _, _, hq1_mem, h1_sub, _, _⟩ :=
                hP1Q1_spec p hp hs_pos
              have hq1_in1 : (sdch_p1q1 K₀ V_S₀ q₀ H_B p).2 ∈
                  csus_blockCarrier K₀ V_S₀ sideOfSimp sgn (sdch_suppSimp K₀ V_S₀ 1 p) :=
                hBlock_mono _ _ (h1_sub ha1_pos) hq1_mem
              rw [if_pos hs_le23]
              dsimp only [π₀]
              rw [show sdch_sVal K₀ V_S₀ (csus_pi0Fn K₀ V_S₀ z) = 2 / 3 from hs_eq23]
              congr 1; ext1
              · norm_num
              · norm_num
                exact (((hSys _ hσ1_mem hσ1_sub).2.2.2 _ hq1_in1).1).symm
            · rw [if_neg hs_le23]
          · have hs_le23 : s ≤ 2 / 3 := le_of_not_ge hs_ge23
            rw [if_neg hs_ge23, if_pos hs_le23]
            have hlam_eq1 : min (1 : ℝ) (6 * s - 1) = 1 := min_eq_left (by linarith)
            have hmin_eq : min (1 : ℝ) (2 - 3 * s) = 2 - 3 * s := min_eq_right (by linarith)
            have hH1_1 : (sdch_H1 K₀ V_S₀ H_B 1 p q).2 = (sdch_p1q1 K₀ V_S₀ q₀ H_B p).2 :=
              (hH1_spec p hp hs_pos q (fun ha3_le => hq_a3_0 ha3_le hs_pos) hq_a3_pos
                1 ⟨by norm_num, by norm_num⟩).2 rfl
            dsimp only [π₀, p, q, s] at hlam_eq1 hmin_eq hH1_1 ⊢
            rw [hlam_eq1, hmin_eq, hH1_1]
            rw [show (3 * (1 : ℝ) - 2) * (2 - 3 * sdch_sVal K₀ V_S₀ (csus_pi0Fn K₀ V_S₀ z)) =
              2 - 3 * sdch_sVal K₀ V_S₀ (csus_pi0Fn K₀ V_S₀ z) by ring]

  exact ⟨hMaps_j, hMaps_H, hEnd_H⟩

 have test_s5 (W_core F_core : Set R3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (Φ_col : R3 → R3)
    (c r₁' r₂' δ_col η₀ sgn ε₀ : ℝ)
    (q₀ : Finset (Fin K₀.n) → R3) (H_B : Finset (Fin K₀.n) → ℝ × R3 → R3)
    (hF_sub : F_core ⊆ W_core)
    (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hSys : sdch_IsBlockContrSys K₀ V_S₀ sideOfSimp sgn q₀ H_B)
    (hSuppAlg : sdch_IsSuppAlg F_core K₀ V_S₀)
    (hFull : ∀ w ∈ (sdCombMan K₀).carrier, (sdCombMan K₀).geomMap w ∈ F_core ↔
      ∀ u : Fin (sdCombMan K₀).n, 0 < w u → u ∈ csus_VS1 K₀ V_S₀)
    (hBary_right : ∀ y ∈ W_core, csus_baryCoords K₀ y ∈ (sdCombMan K₀).carrier ∧
      (sdCombMan K₀).geomMap (csus_baryCoords K₀ y) = y)
    (hBary_left : ∀ w ∈ (sdCombMan K₀).carrier, csus_baryCoords K₀ ((sdCombMan K₀).geomMap w) = w)
    (hFlag_iff : ∀ w : Fin (sdCombMan K₀).n → ℝ, w ∈ (sdCombMan K₀).carrier ↔
      (∀ u : Fin (sdCombMan K₀).n, 0 ≤ w u) ∧
      (∑ u : Fin (sdCombMan K₀).n, w u = 1) ∧
      (∀ u₁ u₂ : Fin (sdCombMan K₀).n, 0 < w u₁ → 0 < w u₂ →
        sdSimplexDef K₀ u₁ ⊆ sdSimplexDef K₀ u₂ ∨
          sdSimplexDef K₀ u₂ ⊆ sdSimplexDef K₀ u₁))
    (hBlock_card_comp : ∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ →
      1 ≤ σ.card ∧ σ.card ≤ 3 ∧ IsCompact (csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ))
    (hBlock_mono : ∀ σ₁ σ₂ : Finset (Fin K₀.n), σ₁ ⊆ σ₂ →
      csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₂ ⊆
        csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₁)
    (hBlock_tri_uniq : ∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → σ.card = 3 →
      ∀ q₁ ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ,
      ∀ q₂ ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ, q₁ = q₂)
    (hJoin_fwd : ∀ (p q : R3) (σ : Finset (Fin K₀.n)),
      p ∈ F_core →
      σ ∈ sdVertFinset K₀ →
      σ ⊆ V_S₀ →
      (∀ u : Fin (sdCombMan K₀).n, 0 < csus_baryCoords K₀ p u → sdSimplexDef K₀ u ⊆ σ) →
      q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ →
      let z := (1 - ε₀) • p + ε₀ • q
      z ∈ W_core ∧
      csus_baryCoords K₀ z = (1 - ε₀) • csus_baryCoords K₀ p + ε₀ • csus_baryCoords K₀ q ∧
      csus_f2 K₀ V_S₀ z = ε₀ ∧
      csus_pi0Fn K₀ V_S₀ z = p ∧
      0 < sgn * csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp z)
    (hJoin_rev : ∀ z ∈ W_core,
      csus_f2 K₀ V_S₀ z = ε₀ →
      0 < sgn * csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp z →
      let p := csus_pi0Fn K₀ V_S₀ z
      let q := p + ε₀⁻¹ • (z - p)
      p ∈ F_core ∧
      z = (1 - ε₀) • p + ε₀ • q ∧
      ∃ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ ∧
        (∃ u : Fin (sdCombMan K₀).n, 0 < csus_baryCoords K₀ p u ∧ sdSimplexDef K₀ u = σ) ∧
        (∀ u : Fin (sdCombMan K₀).n, 0 < csus_baryCoords K₀ p u → sdSimplexDef K₀ u ⊆ σ) ∧
        q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ) :
    let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
    let π₀ := csus_pi0Fn K₀ V_S₀
    let S_eps := {z : R3 | z ∈ W_core ∧ csus_f2 K₀ V_S₀ z = ε₀ ∧ 0 < sgn * Φ_bic z}
    (F_core =
      ((((⋃ x : ↥(sdch_I1 K₀ V_S₀), sdch_F1 K₀ x.1) ∪
         (⋃ x : ↥(sdch_I2 K₀ V_S₀), sdch_F2Le K₀ V_S₀ x.1.1 x.1.2)) ∪
         (⋃ x : ↥(sdch_I2 K₀ V_S₀), sdch_F2Ge K₀ V_S₀ x.1.1 x.1.2)) ∪
         (⋃ x : ↥(sdch_I3 K₀ V_S₀), sdch_F3Le K₀ V_S₀ x.1.1 x.1.2.1 x.1.2.2)) ∪
         (⋃ x : ↥(sdch_I3 K₀ V_S₀), sdch_F3Ge K₀ V_S₀ x.1.1 x.1.2.1 x.1.2.2)) ∧
    (S_eps =
      ((((⋃ x : ↥(sdch_I1 K₀ V_S₀), sdch_Sig1 K₀ V_S₀ sideOfSimp sgn ε₀ x.1) ∪
         (⋃ x : ↥(sdch_I2 K₀ V_S₀), sdch_Sig2Le K₀ V_S₀ sideOfSimp sgn ε₀ x.1.1 x.1.2)) ∪
         (⋃ x : ↥(sdch_I2 K₀ V_S₀), sdch_Sig2Ge K₀ V_S₀ sideOfSimp sgn ε₀ x.1.1 x.1.2)) ∪
         (⋃ x : ↥(sdch_I3 K₀ V_S₀), sdch_Sig3Le K₀ V_S₀ q₀ ε₀ x.1.1 x.1.2.1 x.1.2.2)) ∪
         (⋃ x : ↥(sdch_I3 K₀ V_S₀), sdch_Sig3Ge K₀ V_S₀ q₀ ε₀ x.1.1 x.1.2.1 x.1.2.2)) ∧
    (∀ v ∈ sdch_I1 K₀ V_S₀,
      IsCompact (sdch_F1 K₀ v) ∧
      IsCompact (sdch_Sig1 K₀ V_S₀ sideOfSimp sgn ε₀ v) ∧
      sdch_F1 K₀ v ⊆ F_core ∧
      sdch_Sig1 K₀ V_S₀ sideOfSimp sgn ε₀ v ⊆ S_eps ∧
      (∀ p ∈ sdch_F1 K₀ v,
        sdch_sVal K₀ V_S₀ p ≤ 1 / 6 ∧
        sdch_suppSimp K₀ V_S₀ 1 p = {v} ∧
        sdch_suppPos K₀ V_S₀ 1 p = sdch_baryPt K₀ {v}) ∧
      (∀ z ∈ sdch_Sig1 K₀ V_S₀ sideOfSimp sgn ε₀ v,
        π₀ z ∈ sdch_F1 K₀ v ∧
        π₀ z + ε₀⁻¹ • (z - π₀ z) ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn {v})) ∧
    (∀ x ∈ sdch_I2 K₀ V_S₀,
      let v := x.1; let σ₂ := x.2
      {v} ∈ sdVertFinset K₀ ∧ {v} ⊆ V_S₀ ∧ σ₂ ∈ sdVertFinset K₀ ∧ σ₂ ⊆ V_S₀ ∧ {v} ⊆ σ₂ ∧
      IsCompact (sdch_F2Le K₀ V_S₀ v σ₂) ∧
      IsCompact (sdch_F2Ge K₀ V_S₀ v σ₂) ∧
      IsCompact (sdch_Sig2Le K₀ V_S₀ sideOfSimp sgn ε₀ v σ₂) ∧
      IsCompact (sdch_Sig2Ge K₀ V_S₀ sideOfSimp sgn ε₀ v σ₂) ∧
      sdch_F2Le K₀ V_S₀ v σ₂ ⊆ F_core ∧
      sdch_F2Ge K₀ V_S₀ v σ₂ ⊆ F_core ∧
      sdch_Sig2Le K₀ V_S₀ sideOfSimp sgn ε₀ v σ₂ ⊆ S_eps ∧
      sdch_Sig2Ge K₀ V_S₀ sideOfSimp sgn ε₀ v σ₂ ⊆ S_eps ∧
      (∀ p ∈ sdch_F2Le K₀ V_S₀ v σ₂,
        sdch_sVal K₀ V_S₀ p ≤ 1 / 6 ∧
        sdch_suppSimp K₀ V_S₀ 1 p = {v} ∧
        sdch_suppPos K₀ V_S₀ 1 p = sdch_baryPt K₀ {v}) ∧
      (∀ z ∈ sdch_Sig2Le K₀ V_S₀ sideOfSimp sgn ε₀ v σ₂,
        π₀ z ∈ sdch_F2Le K₀ V_S₀ v σ₂ ∧
        π₀ z + ε₀⁻¹ • (z - π₀ z) ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn {v}) ∧
      (∀ p ∈ sdch_F2Ge K₀ V_S₀ v σ₂,
        1 / 6 ≤ sdch_sVal K₀ V_S₀ p ∧
        (0 < sdch_alpha K₀ V_S₀ 1 p →
          sdch_suppSimp K₀ V_S₀ 1 p = {v} ∧ sdch_suppPos K₀ V_S₀ 1 p = sdch_baryPt K₀ {v}) ∧
        (0 < sdch_alpha K₀ V_S₀ 2 p →
          sdch_suppSimp K₀ V_S₀ 2 p = σ₂ ∧ sdch_suppPos K₀ V_S₀ 2 p = sdch_baryPt K₀ σ₂) ∧
        (0 < sdch_alpha K₀ V_S₀ 3 p →
          sdch_suppSimp K₀ V_S₀ 3 p = σ₂ ∧ sdch_suppPos K₀ V_S₀ 3 p = sdch_baryPt K₀ σ₂)) ∧
      (∀ z ∈ sdch_Sig2Ge K₀ V_S₀ sideOfSimp sgn ε₀ v σ₂,
        π₀ z ∈ sdch_F2Ge K₀ V_S₀ v σ₂ ∧
        π₀ z + ε₀⁻¹ • (z - π₀ z) ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₂ ∧
        (0 < sdch_alpha K₀ V_S₀ 3 (π₀ z) → π₀ z + ε₀⁻¹ • (z - π₀ z) = q₀ σ₂))) ∧
    (∀ x ∈ sdch_I3 K₀ V_S₀,
      let v := x.1; let σ₂ := x.2.1; let σ₃ := x.2.2
      {v} ∈ sdVertFinset K₀ ∧ {v} ⊆ V_S₀ ∧
      σ₂ ∈ sdVertFinset K₀ ∧ σ₂ ⊆ V_S₀ ∧
      σ₃ ∈ sdVertFinset K₀ ∧ σ₃ ⊆ V_S₀ ∧
      {v} ⊆ σ₂ ∧ σ₂ ⊆ σ₃ ∧
      IsCompact (sdch_F3Le K₀ V_S₀ v σ₂ σ₃) ∧
      IsCompact (sdch_F3Ge K₀ V_S₀ v σ₂ σ₃) ∧
      IsCompact (sdch_Sig3Le K₀ V_S₀ q₀ ε₀ v σ₂ σ₃) ∧
      IsCompact (sdch_Sig3Ge K₀ V_S₀ q₀ ε₀ v σ₂ σ₃) ∧
      sdch_F3Le K₀ V_S₀ v σ₂ σ₃ ⊆ F_core ∧
      sdch_F3Ge K₀ V_S₀ v σ₂ σ₃ ⊆ F_core ∧
      sdch_Sig3Le K₀ V_S₀ q₀ ε₀ v σ₂ σ₃ ⊆ S_eps ∧
      sdch_Sig3Ge K₀ V_S₀ q₀ ε₀ v σ₂ σ₃ ⊆ S_eps ∧
      (∀ p ∈ sdch_F3Le K₀ V_S₀ v σ₂ σ₃,
        sdch_sVal K₀ V_S₀ p ≤ 1 / 6 ∧
        sdch_suppSimp K₀ V_S₀ 1 p = {v} ∧
        sdch_suppPos K₀ V_S₀ 1 p = sdch_baryPt K₀ {v}) ∧
      (∀ z ∈ sdch_Sig3Le K₀ V_S₀ q₀ ε₀ v σ₂ σ₃,
        π₀ z ∈ sdch_F3Le K₀ V_S₀ v σ₂ σ₃ ∧
        π₀ z + ε₀⁻¹ • (z - π₀ z) ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn {v}) ∧
      (∀ p ∈ sdch_F3Ge K₀ V_S₀ v σ₂ σ₃,
        1 / 6 ≤ sdch_sVal K₀ V_S₀ p ∧
        (0 < sdch_alpha K₀ V_S₀ 1 p →
          sdch_suppSimp K₀ V_S₀ 1 p = {v} ∧ sdch_suppPos K₀ V_S₀ 1 p = sdch_baryPt K₀ {v}) ∧
        (0 < sdch_alpha K₀ V_S₀ 2 p →
          sdch_suppSimp K₀ V_S₀ 2 p = σ₂ ∧ sdch_suppPos K₀ V_S₀ 2 p = sdch_baryPt K₀ σ₂) ∧
        (0 < sdch_alpha K₀ V_S₀ 3 p →
          sdch_suppSimp K₀ V_S₀ 3 p = σ₃ ∧ sdch_suppPos K₀ V_S₀ 3 p = sdch_baryPt K₀ σ₃)) ∧
      (∀ z ∈ sdch_Sig3Ge K₀ V_S₀ q₀ ε₀ v σ₂ σ₃,
        π₀ z ∈ sdch_F3Ge K₀ V_S₀ v σ₂ σ₃ ∧
        π₀ z + ε₀⁻¹ • (z - π₀ z) ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₂ ∧
        (0 < sdch_alpha K₀ V_S₀ 3 (π₀ z) → π₀ z + ε₀⁻¹ • (z - π₀ z) = q₀ σ₃))) := by
  dsimp only
  let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
  let π₀ := csus_pi0Fn K₀ V_S₀
  let S_eps := {z : R3 | z ∈ W_core ∧ csus_f2 K₀ V_S₀ z = ε₀ ∧ 0 < sgn * Φ_bic z}
  have hDown : ∀ {τ σ : Finset (Fin K₀.n)},
      τ.Nonempty → τ ⊆ σ → σ ∈ sdVertFinset K₀ → τ ∈ sdVertFinset K₀ := by
    intro τ σ hne hsub hσ
    rcases Finset.mem_filter.mp hσ with ⟨_, _, t, ht, ht_sub⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hne, t, ht, hsub.trans ht_sub⟩
  have hCont_geom : Continuous (sdCombMan K₀).geomMap :=
    continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).smul continuous_const
  have hCont_join : Continuous (sdch_joinPt ε₀) :=
    (continuous_fst.const_smul (1 - ε₀)).add (continuous_snd.const_smul ε₀)
  have hCont_wSVal : Continuous (sdch_wSVal K₀ V_S₀) :=
    (continuous_finsetSum _ fun u _ => continuous_apply u).add
      (continuous_finsetSum _ fun u _ => continuous_apply u)
  have hComp_chain : ∀ S : Set (Finset (Fin K₀.n)), IsCompact (sdch_chainSet K₀ S) := by
    intro S
    let Box : Set (Fin (sdCombMan K₀).n → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
    have hComp_Box : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
    have hEq_cl : sdch_chainSet K₀ S =
        ((⋂ u : Fin (sdCombMan K₀).n, {w | (0 : ℝ) ≤ w u}) ∩
          {w | (∑ u : Fin (sdCombMan K₀).n, w u) = 1}) ∩
        (⋂ u : Fin (sdCombMan K₀).n, ⋂ (_ : sdSimplexDef K₀ u ∉ S), {w | w u = 0}) := by
      ext w
      simp [sdch_chainSet, and_assoc]
    have hCl : IsClosed (sdch_chainSet K₀ S) := by
      rw [hEq_cl]
      exact ((isClosed_iInter fun u => isClosed_le continuous_const (continuous_apply u)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun u _ => continuous_apply u)
          continuous_const)).inter
        (isClosed_iInter fun u => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply u) continuous_const)
    refine IsCompact.of_isClosed_subset hComp_Box hCl ?_
    intro w hw u _
    refine ⟨hw.1 u, ?_⟩
    calc w u ≤ ∑ i : Fin (sdCombMan K₀).n, w i :=
          Finset.single_le_sum (fun i _ => hw.1 i) (Finset.mem_univ u)
      _ = 1 := hw.2.1
  have hComp_chain_le : ∀ S : Set (Finset (Fin K₀.n)),
      IsCompact ((sdCombMan K₀).geomMap ''
        {w ∈ sdch_chainSet K₀ S | sdch_wSVal K₀ V_S₀ w ≤ 1 / 6}) :=
    fun S => ((hComp_chain S).inter_right (isClosed_le hCont_wSVal continuous_const)).image
      hCont_geom
  have hComp_chain_ge : ∀ S : Set (Finset (Fin K₀.n)),
      IsCompact ((sdCombMan K₀).geomMap ''
        {w ∈ sdch_chainSet K₀ S | 1 / 6 ≤ sdch_wSVal K₀ V_S₀ w}) :=
    fun S => ((hComp_chain S).inter_right (isClosed_le continuous_const hCont_wSVal)).image
      hCont_geom

  have hChainMem : ∀ (S : Set (Finset (Fin K₀.n))) (σ_max : Finset (Fin K₀.n)),
      σ_max ∈ sdVertFinset K₀ → σ_max ⊆ V_S₀ →
      (∀ τ ∈ S, τ ⊆ σ_max) →
      (∀ τ₁ ∈ S, ∀ τ₂ ∈ S, τ₁ ⊆ τ₂ ∨ τ₂ ⊆ τ₁) →
      ∀ w ∈ sdch_chainSet K₀ S,
        let p := (sdCombMan K₀).geomMap w
        p ∈ F_core ∧
        csus_baryCoords K₀ p = w ∧
        sdch_sVal K₀ V_S₀ p = sdch_wSVal K₀ V_S₀ w ∧
        (∀ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3) → 0 < sdch_alpha K₀ V_S₀ k p →
          sdch_suppSimp K₀ V_S₀ k p ∈ S ∧
          (sdch_suppSimp K₀ V_S₀ k p).card = k ∧
          sdch_suppPos K₀ V_S₀ k p = sdch_baryPt K₀ (sdch_suppSimp K₀ V_S₀ k p)) ∧
        (∀ q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ_max,
          let z := sdch_joinPt ε₀ (p, q)
          z ∈ S_eps ∧ π₀ z = p ∧ π₀ z + ε₀⁻¹ • (z - π₀ z) = q) := by
    intro S σ_max hσm_mem hσm_sub hS_max hS_comp w hw
    have hw_in_S : ∀ u : Fin (sdCombMan K₀).n, 0 < w u → sdSimplexDef K₀ u ∈ S := by
      intro u hu
      by_contra hnot
      linarith [hw.2.2 u hnot]
    have hw_carr : w ∈ (sdCombMan K₀).carrier := by
      rw [hFlag_iff]
      exact ⟨hw.1, hw.2.1, fun u₁ u₂ hu₁ hu₂ => hS_comp _ (hw_in_S u₁ hu₁) _ (hw_in_S u₂ hu₂)⟩
    let p := (sdCombMan K₀).geomMap w
    have hp_F : p ∈ F_core := by
      rw [hFull w hw_carr]
      intro u hu
      simp only [csus_VS1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hS_max _ (hw_in_S u hu)).trans hσm_sub
    have hbary : csus_baryCoords K₀ p = w := hBary_left w hw_carr
    have hs_eq : sdch_sVal K₀ V_S₀ p = sdch_wSVal K₀ V_S₀ w := by
      unfold sdch_sVal sdch_alpha sdch_wSVal
      rw [hbary]
    refine ⟨hp_F, hbary, hs_eq, ?_, ?_⟩
    · intro k hk ha_pos
      obtain ⟨_, _, hcard, hbpt, ⟨u_k, _, hu_pos, hdef_uk, _⟩, _⟩ :=
        hSuppAlg.2.1 p hp_F k hk ha_pos
      rw [hbary] at hu_pos
      have hm := hw_in_S u_k hu_pos
      rw [hdef_uk] at hm
      exact ⟨hm, hcard, hbpt⟩
    · intro q hq
      have hsupp : ∀ u : Fin (sdCombMan K₀).n, 0 < csus_baryCoords K₀ p u →
          sdSimplexDef K₀ u ⊆ σ_max := by
        rw [hbary]
        intro u hu
        exact hS_max _ (hw_in_S u hu)
      obtain ⟨hz_W, _, hf2_z, hpi0_z, hbic_z⟩ :=
        hJoin_fwd p q σ_max hp_F hσm_mem hσm_sub hsupp hq
      let z := sdch_joinPt ε₀ (p, q)
      have hq_rec : π₀ z + ε₀⁻¹ • (z - π₀ z) = q := by
        dsimp only [π₀, z, sdch_joinPt]
        rw [hpi0_z]
        have hsub : (1 - ε₀) • p + ε₀ • q - p = ε₀ • (q - p) := by
          simp only [sub_smul, one_smul, smul_sub]; abel
        rw [hsub, smul_smul, inv_mul_cancel₀ (ne_of_gt hε₀.1), one_smul, add_sub_cancel]
      exact ⟨⟨hz_W, hf2_z, hbic_z⟩, hpi0_z, hq_rec⟩

  have hP1 : ∀ v ∈ sdch_I1 K₀ V_S₀,
      IsCompact (sdch_F1 K₀ v) ∧
      IsCompact (sdch_Sig1 K₀ V_S₀ sideOfSimp sgn ε₀ v) ∧
      sdch_F1 K₀ v ⊆ F_core ∧
      sdch_Sig1 K₀ V_S₀ sideOfSimp sgn ε₀ v ⊆ S_eps ∧
      (∀ p ∈ sdch_F1 K₀ v,
        sdch_sVal K₀ V_S₀ p ≤ 1 / 6 ∧
        sdch_suppSimp K₀ V_S₀ 1 p = {v} ∧
        sdch_suppPos K₀ V_S₀ 1 p = sdch_baryPt K₀ {v}) ∧
      (∀ z ∈ sdch_Sig1 K₀ V_S₀ sideOfSimp sgn ε₀ v,
        π₀ z ∈ sdch_F1 K₀ v ∧
        π₀ z + ε₀⁻¹ • (z - π₀ z) ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn {v}) := by
    intro v hv
    obtain ⟨hv_V, hv_sd⟩ := Finset.mem_filter.mp hv
    have hv_sub : ({v} : Finset (Fin K₀.n)) ⊆ V_S₀ := Finset.singleton_subset_iff.mpr hv_V
    have hComp_F1 : IsCompact (sdch_F1 K₀ v) := (hComp_chain _).image hCont_geom
    have hComp_B1 : IsCompact (csus_blockCarrier K₀ V_S₀ sideOfSimp sgn {v}) :=
      (hBlock_card_comp {v} hv_sd hv_sub).2.2
    have hComp_S1 : IsCompact (sdch_Sig1 K₀ V_S₀ sideOfSimp sgn ε₀ v) :=
      (hComp_F1.prod hComp_B1).image hCont_join
    have hBase_F1 : ∀ p ∈ sdch_F1 K₀ v,
        p ∈ F_core ∧
        sdch_sVal K₀ V_S₀ p ≤ 1 / 6 ∧
        sdch_suppSimp K₀ V_S₀ 1 p = {v} ∧
        sdch_suppPos K₀ V_S₀ 1 p = sdch_baryPt K₀ {v} ∧
        (∀ q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn {v},
          let z := sdch_joinPt ε₀ (p, q)
          z ∈ S_eps ∧ π₀ z = p ∧ π₀ z + ε₀⁻¹ • (z - π₀ z) = q) := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨hp_F, hbary, hs_eq, hk_in, hJ⟩ :=
        hChainMem {({v} : Finset (Fin K₀.n))} {v} hv_sd hv_sub
          (fun _ h => by rw [Set.mem_singleton_iff.mp h])
          (fun _ h1 _ h2 => Or.inl (by rw [Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp h2]))
          w hw
      have hwS0 : sdch_wSVal K₀ V_S₀ w = 0 := by
        unfold sdch_wSVal
        have hz2 : ∑ u ∈ sdch_VS1k K₀ V_S₀ 2, w u = 0 := by
          refine Finset.sum_eq_zero fun u hu => hw.2.2 u ?_
          intro h_eq
          have hc := (Finset.mem_filter.mp hu).2
          rw [Set.mem_singleton_iff.mp h_eq, Finset.card_singleton] at hc
          omega
        have hz3 : ∑ u ∈ sdch_VS1k K₀ V_S₀ 3, w u = 0 := by
          refine Finset.sum_eq_zero fun u hu => hw.2.2 u ?_
          intro h_eq
          have hc := (Finset.mem_filter.mp hu).2
          rw [Set.mem_singleton_iff.mp h_eq, Finset.card_singleton] at hc
          omega
        rw [hz2, hz3, add_zero]
      have hs_le : sdch_sVal K₀ V_S₀ ((sdCombMan K₀).geomMap w) ≤ 1 / 6 := by
        rw [hs_eq, hwS0]; norm_num
      have ha1_pos : 0 < sdch_alpha K₀ V_S₀ 1 ((sdCombMan K₀).geomMap w) := by
        have hsum := (hSuppAlg.1 _ hp_F).2.2.2.1
        have hs_def : sdch_sVal K₀ V_S₀ ((sdCombMan K₀).geomMap w) =
          sdch_alpha K₀ V_S₀ 2 ((sdCombMan K₀).geomMap w) +
          sdch_alpha K₀ V_S₀ 3 ((sdCombMan K₀).geomMap w) := rfl
        linarith
      obtain ⟨hm1, _, hbpt1⟩ := hk_in 1 (Or.inl rfl) ha1_pos
      have hsimp1 : sdch_suppSimp K₀ V_S₀ 1 ((sdCombMan K₀).geomMap w) = {v} :=
        Set.mem_singleton_iff.mp hm1
      rw [hsimp1] at hbpt1
      exact ⟨hp_F, hs_le, hsimp1, hbpt1, hJ⟩
    refine ⟨hComp_F1, hComp_S1, fun p hp => (hBase_F1 p hp).1, ?_,
      fun p hp => ⟨(hBase_F1 p hp).2.1, (hBase_F1 p hp).2.2.1, (hBase_F1 p hp).2.2.2.1⟩, ?_⟩
    · rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
      exact ((hBase_F1 p hp).2.2.2.2 q hq).1
    · rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
      obtain ⟨_, hpi, hq_rec⟩ := (hBase_F1 p hp).2.2.2.2 q hq
      rw [hq_rec, hpi]
      exact ⟨hp, hq⟩

  have hP2 : ∀ x ∈ sdch_I2 K₀ V_S₀,
      let v := x.1; let σ₂ := x.2
      {v} ∈ sdVertFinset K₀ ∧ {v} ⊆ V_S₀ ∧ σ₂ ∈ sdVertFinset K₀ ∧ σ₂ ⊆ V_S₀ ∧ {v} ⊆ σ₂ ∧
      IsCompact (sdch_F2Le K₀ V_S₀ v σ₂) ∧
      IsCompact (sdch_F2Ge K₀ V_S₀ v σ₂) ∧
      IsCompact (sdch_Sig2Le K₀ V_S₀ sideOfSimp sgn ε₀ v σ₂) ∧
      IsCompact (sdch_Sig2Ge K₀ V_S₀ sideOfSimp sgn ε₀ v σ₂) ∧
      sdch_F2Le K₀ V_S₀ v σ₂ ⊆ F_core ∧
      sdch_F2Ge K₀ V_S₀ v σ₂ ⊆ F_core ∧
      sdch_Sig2Le K₀ V_S₀ sideOfSimp sgn ε₀ v σ₂ ⊆ S_eps ∧
      sdch_Sig2Ge K₀ V_S₀ sideOfSimp sgn ε₀ v σ₂ ⊆ S_eps ∧
      (∀ p ∈ sdch_F2Le K₀ V_S₀ v σ₂,
        sdch_sVal K₀ V_S₀ p ≤ 1 / 6 ∧
        sdch_suppSimp K₀ V_S₀ 1 p = {v} ∧
        sdch_suppPos K₀ V_S₀ 1 p = sdch_baryPt K₀ {v}) ∧
      (∀ z ∈ sdch_Sig2Le K₀ V_S₀ sideOfSimp sgn ε₀ v σ₂,
        π₀ z ∈ sdch_F2Le K₀ V_S₀ v σ₂ ∧
        π₀ z + ε₀⁻¹ • (z - π₀ z) ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn {v}) ∧
      (∀ p ∈ sdch_F2Ge K₀ V_S₀ v σ₂,
        1 / 6 ≤ sdch_sVal K₀ V_S₀ p ∧
        (0 < sdch_alpha K₀ V_S₀ 1 p →
          sdch_suppSimp K₀ V_S₀ 1 p = {v} ∧ sdch_suppPos K₀ V_S₀ 1 p = sdch_baryPt K₀ {v}) ∧
        (0 < sdch_alpha K₀ V_S₀ 2 p →
          sdch_suppSimp K₀ V_S₀ 2 p = σ₂ ∧ sdch_suppPos K₀ V_S₀ 2 p = sdch_baryPt K₀ σ₂) ∧
        (0 < sdch_alpha K₀ V_S₀ 3 p →
          sdch_suppSimp K₀ V_S₀ 3 p = σ₂ ∧ sdch_suppPos K₀ V_S₀ 3 p = sdch_baryPt K₀ σ₂)) ∧
      (∀ z ∈ sdch_Sig2Ge K₀ V_S₀ sideOfSimp sgn ε₀ v σ₂,
        π₀ z ∈ sdch_F2Ge K₀ V_S₀ v σ₂ ∧
        π₀ z + ε₀⁻¹ • (z - π₀ z) ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₂ ∧
        (0 < sdch_alpha K₀ V_S₀ 3 (π₀ z) → π₀ z + ε₀⁻¹ • (z - π₀ z) = q₀ σ₂)) := by
    rintro ⟨v, σ₂⟩ hx
    obtain ⟨hx_prod, hv_in_σ₂⟩ := Finset.mem_filter.mp hx
    obtain ⟨hv_V, hσ₂_flt⟩ := Finset.mem_product.mp hx_prod
    obtain ⟨hσ₂_mem, hσ₂_sub, hσ₂_card⟩ := Finset.mem_filter.mp hσ₂_flt
    dsimp only at hv_in_σ₂ hv_V hσ₂_mem hσ₂_sub hσ₂_card
    have hv_sub_σ₂ : ({v} : Finset (Fin K₀.n)) ⊆ σ₂ := Finset.singleton_subset_iff.mpr hv_in_σ₂
    have hv_mem : ({v} : Finset (Fin K₀.n)) ∈ sdVertFinset K₀ :=
      hDown (Finset.singleton_nonempty v) hv_sub_σ₂ hσ₂_mem
    have hv_sub_V : ({v} : Finset (Fin K₀.n)) ⊆ V_S₀ := Finset.singleton_subset_iff.mpr hv_V
    let S₂ : Set (Finset (Fin K₀.n)) := {({v} : Finset (Fin K₀.n)), σ₂}
    have hS₂_max : ∀ τ ∈ S₂, τ ⊆ σ₂ := by
      rintro τ (rfl | rfl)
      · exact hv_sub_σ₂
      · exact Finset.Subset.rfl
    have hS₂_comp : ∀ τ₁ ∈ S₂, ∀ τ₂ ∈ S₂, τ₁ ⊆ τ₂ ∨ τ₂ ⊆ τ₁ := by
      rintro τ₁ (rfl | rfl) τ₂ (rfl | rfl)
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inl hv_sub_σ₂
      · exact Or.inr hv_sub_σ₂
      · exact Or.inl Finset.Subset.rfl
    have hComp_F2Le : IsCompact (sdch_F2Le K₀ V_S₀ v σ₂) := hComp_chain_le S₂
    have hComp_F2Ge : IsCompact (sdch_F2Ge K₀ V_S₀ v σ₂) := hComp_chain_ge S₂
    have hComp_B2 : IsCompact (csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₂) :=
      (hBlock_card_comp σ₂ hσ₂_mem hσ₂_sub).2.2
    have hComp_S2Le : IsCompact (sdch_Sig2Le K₀ V_S₀ sideOfSimp sgn ε₀ v σ₂) :=
      (hComp_F2Le.prod hComp_B2).image hCont_join
    have hComp_S2Ge : IsCompact (sdch_Sig2Ge K₀ V_S₀ sideOfSimp sgn ε₀ v σ₂) :=
      (hComp_F2Ge.prod hComp_B2).image hCont_join
    have hCard_pick2 : ∀ τ ∈ S₂,
        (τ.card = 1 → τ = {v}) ∧ (τ.card = 2 → τ = σ₂) ∧ τ.card ≠ 3 := by
      rintro τ (rfl | rfl)
      · refine ⟨fun _ => rfl, fun h => ?_, by simp⟩
        rw [Finset.card_singleton] at h; omega
      · refine ⟨fun h => by omega, fun _ => rfl, by omega⟩
    refine ⟨hv_mem, hv_sub_V, hσ₂_mem, hσ₂_sub, hv_sub_σ₂,
      hComp_F2Le, hComp_F2Ge, hComp_S2Le, hComp_S2Ge, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨w, ⟨hw, _⟩, rfl⟩
      exact (hChainMem S₂ σ₂ hσ₂_mem hσ₂_sub hS₂_max hS₂_comp w hw).1
    · rintro _ ⟨w, ⟨hw, _⟩, rfl⟩
      exact (hChainMem S₂ σ₂ hσ₂_mem hσ₂_sub hS₂_max hS₂_comp w hw).1
    · rintro _ ⟨⟨_, q⟩, ⟨⟨w, ⟨hw, _⟩, rfl⟩, hq⟩, rfl⟩
      exact ((hChainMem S₂ σ₂ hσ₂_mem hσ₂_sub hS₂_max hS₂_comp w hw).2.2.2.2 q hq).1
    · rintro _ ⟨⟨_, q⟩, ⟨⟨w, ⟨hw, _⟩, rfl⟩, hq⟩, rfl⟩
      exact ((hChainMem S₂ σ₂ hσ₂_mem hσ₂_sub hS₂_max hS₂_comp w hw).2.2.2.2 q hq).1
    · rintro _ ⟨w, ⟨hw, hw_le⟩, rfl⟩
      obtain ⟨hp_F, _, hs_eq, hk_in, _⟩ :=
        hChainMem S₂ σ₂ hσ₂_mem hσ₂_sub hS₂_max hS₂_comp w hw
      have hs_le : sdch_sVal K₀ V_S₀ ((sdCombMan K₀).geomMap w) ≤ 1 / 6 := by rwa [hs_eq]
      have ha1_pos : 0 < sdch_alpha K₀ V_S₀ 1 ((sdCombMan K₀).geomMap w) := by
        have hsum := (hSuppAlg.1 _ hp_F).2.2.2.1
        have hs_def : sdch_sVal K₀ V_S₀ ((sdCombMan K₀).geomMap w) =
          sdch_alpha K₀ V_S₀ 2 ((sdCombMan K₀).geomMap w) +
          sdch_alpha K₀ V_S₀ 3 ((sdCombMan K₀).geomMap w) := rfl
        linarith
      obtain ⟨hm1, hc1, hbpt1⟩ := hk_in 1 (Or.inl rfl) ha1_pos
      have hsimp1 := (hCard_pick2 _ hm1).1 hc1
      rw [hsimp1] at hbpt1
      exact ⟨hs_le, hsimp1, hbpt1⟩
    · rintro _ ⟨⟨_, q⟩, ⟨⟨w, ⟨hw, hw_le⟩, rfl⟩, hq⟩, rfl⟩
      obtain ⟨_, hpi, hq_rec⟩ :=
        (hChainMem S₂ σ₂ hσ₂_mem hσ₂_sub hS₂_max hS₂_comp w hw).2.2.2.2 q hq
      rw [hq_rec, hpi]
      exact ⟨⟨w, ⟨hw, hw_le⟩, rfl⟩, hBlock_mono _ _ hv_sub_σ₂ hq⟩
    · rintro _ ⟨w, ⟨hw, hw_ge⟩, rfl⟩
      obtain ⟨_, _, hs_eq, hk_in, _⟩ :=
        hChainMem S₂ σ₂ hσ₂_mem hσ₂_sub hS₂_max hS₂_comp w hw
      refine ⟨by rwa [hs_eq], ?_, ?_, ?_⟩
      · intro ha1
        obtain ⟨hm, hc, hbpt⟩ := hk_in 1 (Or.inl rfl) ha1
        have heq := (hCard_pick2 _ hm).1 hc
        rw [heq] at hbpt; exact ⟨heq, hbpt⟩
      · intro ha2
        obtain ⟨hm, hc, hbpt⟩ := hk_in 2 (Or.inr (Or.inl rfl)) ha2
        have heq := (hCard_pick2 _ hm).2.1 hc
        rw [heq] at hbpt; exact ⟨heq, hbpt⟩
      · intro ha3
        obtain ⟨hm, hc, _⟩ := hk_in 3 (Or.inr (Or.inr rfl)) ha3
        exact absurd hc (hCard_pick2 _ hm).2.2
    · rintro _ ⟨⟨_, q⟩, ⟨⟨w, ⟨hw, hw_ge⟩, rfl⟩, hq⟩, rfl⟩
      obtain ⟨_, _, _, hk_in, hJ⟩ :=
        hChainMem S₂ σ₂ hσ₂_mem hσ₂_sub hS₂_max hS₂_comp w hw
      obtain ⟨_, hpi, hq_rec⟩ := hJ q hq
      rw [hq_rec, hpi]
      refine ⟨⟨w, ⟨hw, hw_ge⟩, rfl⟩, hq, ?_⟩
      intro ha3
      obtain ⟨hm, hc, _⟩ := hk_in 3 (Or.inr (Or.inr rfl)) ha3
      exact absurd hc (hCard_pick2 _ hm).2.2

  have hP3 : ∀ x ∈ sdch_I3 K₀ V_S₀,
      let v := x.1; let σ₂ := x.2.1; let σ₃ := x.2.2
      {v} ∈ sdVertFinset K₀ ∧ {v} ⊆ V_S₀ ∧
      σ₂ ∈ sdVertFinset K₀ ∧ σ₂ ⊆ V_S₀ ∧
      σ₃ ∈ sdVertFinset K₀ ∧ σ₃ ⊆ V_S₀ ∧
      {v} ⊆ σ₂ ∧ σ₂ ⊆ σ₃ ∧
      IsCompact (sdch_F3Le K₀ V_S₀ v σ₂ σ₃) ∧
      IsCompact (sdch_F3Ge K₀ V_S₀ v σ₂ σ₃) ∧
      IsCompact (sdch_Sig3Le K₀ V_S₀ q₀ ε₀ v σ₂ σ₃) ∧
      IsCompact (sdch_Sig3Ge K₀ V_S₀ q₀ ε₀ v σ₂ σ₃) ∧
      sdch_F3Le K₀ V_S₀ v σ₂ σ₃ ⊆ F_core ∧
      sdch_F3Ge K₀ V_S₀ v σ₂ σ₃ ⊆ F_core ∧
      sdch_Sig3Le K₀ V_S₀ q₀ ε₀ v σ₂ σ₃ ⊆ S_eps ∧
      sdch_Sig3Ge K₀ V_S₀ q₀ ε₀ v σ₂ σ₃ ⊆ S_eps ∧
      (∀ p ∈ sdch_F3Le K₀ V_S₀ v σ₂ σ₃,
        sdch_sVal K₀ V_S₀ p ≤ 1 / 6 ∧
        sdch_suppSimp K₀ V_S₀ 1 p = {v} ∧
        sdch_suppPos K₀ V_S₀ 1 p = sdch_baryPt K₀ {v}) ∧
      (∀ z ∈ sdch_Sig3Le K₀ V_S₀ q₀ ε₀ v σ₂ σ₃,
        π₀ z ∈ sdch_F3Le K₀ V_S₀ v σ₂ σ₃ ∧
        π₀ z + ε₀⁻¹ • (z - π₀ z) ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn {v}) ∧
      (∀ p ∈ sdch_F3Ge K₀ V_S₀ v σ₂ σ₃,
        1 / 6 ≤ sdch_sVal K₀ V_S₀ p ∧
        (0 < sdch_alpha K₀ V_S₀ 1 p →
          sdch_suppSimp K₀ V_S₀ 1 p = {v} ∧ sdch_suppPos K₀ V_S₀ 1 p = sdch_baryPt K₀ {v}) ∧
        (0 < sdch_alpha K₀ V_S₀ 2 p →
          sdch_suppSimp K₀ V_S₀ 2 p = σ₂ ∧ sdch_suppPos K₀ V_S₀ 2 p = sdch_baryPt K₀ σ₂) ∧
        (0 < sdch_alpha K₀ V_S₀ 3 p →
          sdch_suppSimp K₀ V_S₀ 3 p = σ₃ ∧ sdch_suppPos K₀ V_S₀ 3 p = sdch_baryPt K₀ σ₃)) ∧
      (∀ z ∈ sdch_Sig3Ge K₀ V_S₀ q₀ ε₀ v σ₂ σ₃,
        π₀ z ∈ sdch_F3Ge K₀ V_S₀ v σ₂ σ₃ ∧
        π₀ z + ε₀⁻¹ • (z - π₀ z) ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₂ ∧
        (0 < sdch_alpha K₀ V_S₀ 3 (π₀ z) → π₀ z + ε₀⁻¹ • (z - π₀ z) = q₀ σ₃)) := by
    rintro ⟨v, σ₂, σ₃⟩ hx
    obtain ⟨hx_prod, hv_in_σ₂, hsub_23⟩ := Finset.mem_filter.mp hx
    obtain ⟨hv_V, h23_prod⟩ := Finset.mem_product.mp hx_prod
    obtain ⟨hσ₂_flt, hσ₃_flt⟩ := Finset.mem_product.mp h23_prod
    obtain ⟨hσ₂_mem, hσ₂_sub, hσ₂_card⟩ := Finset.mem_filter.mp hσ₂_flt
    obtain ⟨hσ₃_mem, hσ₃_sub, hσ₃_card⟩ := Finset.mem_filter.mp hσ₃_flt
    dsimp only at hv_in_σ₂ hsub_23 hv_V hσ₂_mem hσ₂_sub hσ₂_card hσ₃_mem hσ₃_sub hσ₃_card
    have hv_sub_σ₂ : ({v} : Finset (Fin K₀.n)) ⊆ σ₂ := Finset.singleton_subset_iff.mpr hv_in_σ₂
    have hv_mem : ({v} : Finset (Fin K₀.n)) ∈ sdVertFinset K₀ :=
      hDown (Finset.singleton_nonempty v) hv_sub_σ₂ hσ₂_mem
    have hv_sub_V : ({v} : Finset (Fin K₀.n)) ⊆ V_S₀ := Finset.singleton_subset_iff.mpr hv_V
    let S₃ : Set (Finset (Fin K₀.n)) := {({v} : Finset (Fin K₀.n)), σ₂, σ₃}
    have hS₃_max : ∀ τ ∈ S₃, τ ⊆ σ₃ := by
      rintro τ (rfl | rfl | rfl)
      · exact hv_sub_σ₂.trans hsub_23
      · exact hsub_23
      · exact Finset.Subset.rfl
    have hS₃_comp : ∀ τ₁ ∈ S₃, ∀ τ₂ ∈ S₃, τ₁ ⊆ τ₂ ∨ τ₂ ⊆ τ₁ := by
      rintro τ₁ (rfl | rfl | rfl) τ₂ (rfl | rfl | rfl)
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inl hv_sub_σ₂
      · exact Or.inl (hv_sub_σ₂.trans hsub_23)
      · exact Or.inr hv_sub_σ₂
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inl hsub_23
      · exact Or.inr (hv_sub_σ₂.trans hsub_23)
      · exact Or.inr hsub_23
      · exact Or.inl Finset.Subset.rfl
    have hComp_F3Le : IsCompact (sdch_F3Le K₀ V_S₀ v σ₂ σ₃) := hComp_chain_le S₃
    have hComp_F3Ge : IsCompact (sdch_F3Ge K₀ V_S₀ v σ₂ σ₃) := hComp_chain_ge S₃
    have hComp_S3Le : IsCompact (sdch_Sig3Le K₀ V_S₀ q₀ ε₀ v σ₂ σ₃) :=
      (hComp_F3Le.prod isCompact_singleton).image hCont_join
    have hComp_S3Ge : IsCompact (sdch_Sig3Ge K₀ V_S₀ q₀ ε₀ v σ₂ σ₃) :=
      (hComp_F3Ge.prod isCompact_singleton).image hCont_join
    have hq0_3 : q₀ σ₃ ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₃ :=
      (hSys σ₃ hσ₃_mem hσ₃_sub).1
    have hq0_in2 : q₀ σ₃ ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₂ :=
      hBlock_mono _ _ hsub_23 hq0_3
    have hq0_in1 : q₀ σ₃ ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn {v} :=
      hBlock_mono _ _ hv_sub_σ₂ hq0_in2
    have hCard_pick3 : ∀ τ ∈ S₃,
        (τ.card = 1 → τ = {v}) ∧ (τ.card = 2 → τ = σ₂) ∧ (τ.card = 3 → τ = σ₃) := by
      rintro τ (rfl | rfl | rfl)
      · refine ⟨fun _ => rfl, ?_, ?_⟩ <;> (intro h; rw [Finset.card_singleton] at h; omega)
      · refine ⟨fun h => by omega, fun _ => rfl, fun h => by omega⟩
      · refine ⟨fun h => by omega, fun h => by omega, fun _ => rfl⟩
    refine ⟨hv_mem, hv_sub_V, hσ₂_mem, hσ₂_sub, hσ₃_mem, hσ₃_sub, hv_sub_σ₂, hsub_23,
      hComp_F3Le, hComp_F3Ge, hComp_S3Le, hComp_S3Ge, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨w, ⟨hw, _⟩, rfl⟩
      exact (hChainMem S₃ σ₃ hσ₃_mem hσ₃_sub hS₃_max hS₃_comp w hw).1
    · rintro _ ⟨w, ⟨hw, _⟩, rfl⟩
      exact (hChainMem S₃ σ₃ hσ₃_mem hσ₃_sub hS₃_max hS₃_comp w hw).1
    · rintro _ ⟨⟨_, q⟩, ⟨⟨w, ⟨hw, _⟩, rfl⟩, hq_eq⟩, rfl⟩
      have hq_rfl : q = q₀ σ₃ := Set.mem_singleton_iff.mp hq_eq
      rw [hq_rfl]
      exact ((hChainMem S₃ σ₃ hσ₃_mem hσ₃_sub hS₃_max hS₃_comp w hw).2.2.2.2 (q₀ σ₃) hq0_3).1
    · rintro _ ⟨⟨_, q⟩, ⟨⟨w, ⟨hw, _⟩, rfl⟩, hq_eq⟩, rfl⟩
      have hq_rfl : q = q₀ σ₃ := Set.mem_singleton_iff.mp hq_eq
      rw [hq_rfl]
      exact ((hChainMem S₃ σ₃ hσ₃_mem hσ₃_sub hS₃_max hS₃_comp w hw).2.2.2.2 (q₀ σ₃) hq0_3).1
    · rintro _ ⟨w, ⟨hw, hw_le⟩, rfl⟩
      obtain ⟨hp_F, _, hs_eq, hk_in, _⟩ :=
        hChainMem S₃ σ₃ hσ₃_mem hσ₃_sub hS₃_max hS₃_comp w hw
      have hs_le : sdch_sVal K₀ V_S₀ ((sdCombMan K₀).geomMap w) ≤ 1 / 6 := by rwa [hs_eq]
      have ha1_pos : 0 < sdch_alpha K₀ V_S₀ 1 ((sdCombMan K₀).geomMap w) := by
        have hsum := (hSuppAlg.1 _ hp_F).2.2.2.1
        have hs_def : sdch_sVal K₀ V_S₀ ((sdCombMan K₀).geomMap w) =
          sdch_alpha K₀ V_S₀ 2 ((sdCombMan K₀).geomMap w) +
          sdch_alpha K₀ V_S₀ 3 ((sdCombMan K₀).geomMap w) := rfl
        linarith
      obtain ⟨hm1, hc1, hbpt1⟩ := hk_in 1 (Or.inl rfl) ha1_pos
      have hsimp1 := (hCard_pick3 _ hm1).1 hc1
      rw [hsimp1] at hbpt1
      exact ⟨hs_le, hsimp1, hbpt1⟩
    · rintro _ ⟨⟨_, q⟩, ⟨⟨w, ⟨hw, hw_le⟩, rfl⟩, hq_eq⟩, rfl⟩
      have hq_rfl : q = q₀ σ₃ := Set.mem_singleton_iff.mp hq_eq
      rw [hq_rfl]
      obtain ⟨_, hpi, hq_rec⟩ :=
        (hChainMem S₃ σ₃ hσ₃_mem hσ₃_sub hS₃_max hS₃_comp w hw).2.2.2.2 (q₀ σ₃) hq0_3
      rw [hq_rec, hpi]
      exact ⟨⟨w, ⟨hw, hw_le⟩, rfl⟩, hq0_in1⟩
    · rintro _ ⟨w, ⟨hw, hw_ge⟩, rfl⟩
      obtain ⟨_, _, hs_eq, hk_in, _⟩ :=
        hChainMem S₃ σ₃ hσ₃_mem hσ₃_sub hS₃_max hS₃_comp w hw
      refine ⟨by rwa [hs_eq], ?_, ?_, ?_⟩
      · intro ha1
        obtain ⟨hm, hc, hbpt⟩ := hk_in 1 (Or.inl rfl) ha1
        have heq := (hCard_pick3 _ hm).1 hc
        rw [heq] at hbpt; exact ⟨heq, hbpt⟩
      · intro ha2
        obtain ⟨hm, hc, hbpt⟩ := hk_in 2 (Or.inr (Or.inl rfl)) ha2
        have heq := (hCard_pick3 _ hm).2.1 hc
        rw [heq] at hbpt; exact ⟨heq, hbpt⟩
      · intro ha3
        obtain ⟨hm, hc, hbpt⟩ := hk_in 3 (Or.inr (Or.inr rfl)) ha3
        have heq := (hCard_pick3 _ hm).2.2 hc
        rw [heq] at hbpt; exact ⟨heq, hbpt⟩
    · rintro _ ⟨⟨_, q⟩, ⟨⟨w, ⟨hw, hw_ge⟩, rfl⟩, hq_eq⟩, rfl⟩
      have hq_rfl : q = q₀ σ₃ := Set.mem_singleton_iff.mp hq_eq
      rw [hq_rfl]
      obtain ⟨_, hpi, hq_rec⟩ :=
        (hChainMem S₃ σ₃ hσ₃_mem hσ₃_sub hS₃_max hS₃_comp w hw).2.2.2.2 (q₀ σ₃) hq0_3
      rw [hq_rec, hpi]
      exact ⟨⟨w, ⟨hw, hw_ge⟩, rfl⟩, hq0_in2, fun _ => rfl⟩

  
  have hExtendInSimp : ∀ (p : R3) (_ : p ∈ F_core) (σ : Finset (Fin K₀.n))
      (_ : σ ∈ sdVertFinset K₀) (_ : σ ⊆ V_S₀),
      (∀ u : Fin (sdCombMan K₀).n, 0 < csus_baryCoords K₀ p u → sdSimplexDef K₀ u ⊆ σ) →
      (σ.card = 1 → ∃ v ∈ sdch_I1 K₀ V_S₀, σ = {v} ∧ p ∈ sdch_F1 K₀ v) ∧
      (σ.card = 2 → ∃ v : Fin K₀.n, (v, σ) ∈ sdch_I2 K₀ V_S₀ ∧
        (p ∈ sdch_F2Le K₀ V_S₀ v σ ∨ p ∈ sdch_F2Ge K₀ V_S₀ v σ)) ∧
      (σ.card = 3 → ∃ (v : Fin K₀.n) (σ₂ : Finset (Fin K₀.n)),
        (v, (σ₂, σ)) ∈ sdch_I3 K₀ V_S₀ ∧
        (p ∈ sdch_F3Le K₀ V_S₀ v σ₂ σ ∨ p ∈ sdch_F3Ge K₀ V_S₀ v σ₂ σ)) := by
    intro p hp σ hσ_mem hσ_sub hsupp
    let w := csus_baryCoords K₀ p
    obtain ⟨hw_carr, hw_geom⟩ := hBary_right p (hF_sub hp)
    obtain ⟨hw_nn, hw_sum, _⟩ := (hFlag_iff w).mp hw_carr
    have hw_VS1 : ∀ u : Fin (sdCombMan K₀).n, 0 < w u → u ∈ csus_VS1 K₀ V_S₀ :=
      (hFull w hw_carr).mp (by rwa [hw_geom])
    have hk_eq_of_pos : ∀ k : ℕ, ∀ u : Fin (sdCombMan K₀).n, 0 < w u →
        (sdSimplexDef K₀ u).card = k →
        0 < sdch_alpha K₀ V_S₀ k p ∧ sdSimplexDef K₀ u = sdch_suppSimp K₀ V_S₀ k p := by
      intro k u hu_pos hu_card
      have hu_VS1k : u ∈ sdch_VS1k K₀ V_S₀ k := Finset.mem_filter.mpr ⟨hw_VS1 u hu_pos, hu_card⟩
      have ha_pos : 0 < sdch_alpha K₀ V_S₀ k p :=
        lt_of_lt_of_le hu_pos (Finset.single_le_sum (fun b _ => hw_nn b) hu_VS1k)
      have hk123 : k = 1 ∨ k = 2 ∨ k = 3 := by
        have hsub_V : sdSimplexDef K₀ u ⊆ V_S₀ := by
          simpa [csus_VS1] using hw_VS1 u hu_pos
        have hc := hBlock_card_comp (sdSimplexDef K₀ u) (((sdVertEquiv K₀).symm u).2) hsub_V
        omega
      exact ⟨ha_pos, ((hSuppAlg.2.1 p hp k hk123 ha_pos).2.2.2.2.2 u hu_VS1k hu_pos).1⟩
    have hPick_v : ∀ τ : Finset (Fin K₀.n), τ.Nonempty →
        (0 < sdch_alpha K₀ V_S₀ 1 p → sdch_suppSimp K₀ V_S₀ 1 p ⊆ τ) →
        ∃ v ∈ τ, (0 < sdch_alpha K₀ V_S₀ 1 p → sdch_suppSimp K₀ V_S₀ 1 p = {v}) := by
      intro τ hτ_ne h1_sub_τ
      by_cases ha1 : 0 < sdch_alpha K₀ V_S₀ 1 p
      · have hc1 : (sdch_suppSimp K₀ V_S₀ 1 p).card = 1 :=
          (hSuppAlg.2.1 p hp 1 (Or.inl rfl) ha1).2.2.1
        obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hc1
        have hv_in : v ∈ τ := Finset.singleton_subset_iff.mp (hv_eq ▸ h1_sub_τ ha1)
        exact ⟨v, hv_in, fun _ => hv_eq⟩
      · obtain ⟨v, hv_in⟩ := hτ_ne
        exact ⟨v, hv_in, fun h => absurd h ha1⟩
    have h1_sub_σ : 0 < sdch_alpha K₀ V_S₀ 1 p → sdch_suppSimp K₀ V_S₀ 1 p ⊆ σ := by
      intro ha1
      obtain ⟨_, _, _, _, ⟨u₁, _, hu₁_pos, hdef₁, _⟩, _⟩ := hSuppAlg.2.1 p hp 1 (Or.inl rfl) ha1
      exact hdef₁ ▸ hsupp u₁ hu₁_pos
    refine ⟨?_, ?_, ?_⟩
    · intro hcard1
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hv_I1 : v ∈ sdch_I1 K₀ V_S₀ :=
        Finset.mem_filter.mpr ⟨Finset.singleton_subset_iff.mp hσ_sub, hσ_mem⟩
      refine ⟨v, hv_I1, rfl, w, ⟨hw_nn, hw_sum, ?_⟩, hw_geom⟩
      intro u hu_not
      by_contra hne0
      have hu_pos : 0 < w u := lt_of_le_of_ne (hw_nn u) (Ne.symm hne0)
      have hne_sd : (sdSimplexDef K₀ u).Nonempty :=
        (Finset.mem_filter.mp ((sdVertEquiv K₀).symm u).2).2.1
      have heq : sdSimplexDef K₀ u = {v} :=
        Finset.eq_of_subset_of_card_le (hsupp u hu_pos)
          (by rw [Finset.card_singleton]; exact Finset.one_le_card.mpr hne_sd)
      exact hu_not (Set.mem_singleton_iff.mpr heq)
    · intro hcard2
      obtain ⟨v, hv_in, hv_eq1⟩ :=
        hPick_v σ (Finset.card_pos.mp (by omega)) h1_sub_σ
      have h_mem_I2 : (v, σ) ∈ sdch_I2 K₀ V_S₀ := by
        simp only [sdch_I2, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hσ_sub hv_in, hσ_mem, hσ_sub, hcard2⟩, hv_in⟩
      have hw_ch : w ∈ sdch_chainSet K₀ {({v} : Finset (Fin K₀.n)), σ} := by
        refine ⟨hw_nn, hw_sum, fun u hu_not => ?_⟩
        by_contra hne0
        have hu_pos : 0 < w u := lt_of_le_of_ne (hw_nn u) (Ne.symm hne0)
        have hsub_u : sdSimplexDef K₀ u ⊆ σ := hsupp u hu_pos
        have hc_le : (sdSimplexDef K₀ u).card ≤ 2 :=
          hcard2 ▸ Finset.card_le_card hsub_u
        have hne_sd : (sdSimplexDef K₀ u).Nonempty :=
          (Finset.mem_filter.mp ((sdVertEquiv K₀).symm u).2).2.1
        have hc_ge : 1 ≤ (sdSimplexDef K₀ u).card := Finset.one_le_card.mpr hne_sd
        have hc_or : (sdSimplexDef K₀ u).card = 1 ∨ (sdSimplexDef K₀ u).card = 2 := by omega
        rcases hc_or with hc1 | hc2
        · obtain ⟨ha1, hdef⟩ := hk_eq_of_pos 1 u hu_pos hc1
          exact hu_not (Or.inl (hdef.trans (hv_eq1 ha1)))
        · have heq : sdSimplexDef K₀ u = σ :=
            Finset.eq_of_subset_of_card_le hsub_u (by omega)
          exact hu_not (Or.inr heq)
      refine ⟨v, h_mem_I2, ?_⟩
      rcases le_total (sdch_wSVal K₀ V_S₀ w) (1 / 6) with hle | hge
      · exact Or.inl ⟨w, ⟨hw_ch, hle⟩, hw_geom⟩
      · exact Or.inr ⟨w, ⟨hw_ch, hge⟩, hw_geom⟩
    · intro hcard3
      have hPick_σ₂ : ∃ σ₂ : Finset (Fin K₀.n),
          σ₂ ⊆ σ ∧ σ₂.card = 2 ∧
          (0 < sdch_alpha K₀ V_S₀ 2 p → sdch_suppSimp K₀ V_S₀ 2 p = σ₂) ∧
          (0 < sdch_alpha K₀ V_S₀ 1 p → sdch_suppSimp K₀ V_S₀ 1 p ⊆ σ₂) := by
        by_cases ha2 : 0 < sdch_alpha K₀ V_S₀ 2 p
        · obtain ⟨_, _, hc2, _, ⟨u₂, _, hu₂_pos, hdef₂, _⟩, _⟩ :=
            hSuppAlg.2.1 p hp 2 (Or.inr (Or.inl rfl)) ha2
          refine ⟨sdch_suppSimp K₀ V_S₀ 2 p, hdef₂ ▸ hsupp u₂ hu₂_pos, hc2, fun _ => rfl, ?_⟩
          intro ha1
          exact hSuppAlg.2.2 p hp 1 2 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by omega) ha1 ha2
        · obtain ⟨v₁, hv₁_in, hv₁_eq1⟩ :=
            hPick_v σ (Finset.card_pos.mp (by omega)) h1_sub_σ
          have hc_er : (σ.erase v₁).card = 2 := by
            rw [Finset.card_erase_of_mem hv₁_in, hcard3]
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (σ.erase v₁).card by omega)
          obtain ⟨hx_ne, hx_in⟩ := Finset.mem_erase.mp hx
          refine ⟨{v₁, x}, ?_, Finset.card_pair hx_ne.symm, fun h => absurd h ha2, ?_⟩
          · intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact hv₁_in
            · rw [Finset.mem_singleton.mp hy']; exact hx_in
          · intro ha1
            rw [hv₁_eq1 ha1]
            exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v₁ {x})
      obtain ⟨σ₂, hsub_23, hc2, h2_eq, h1_sub_2⟩ := hPick_σ₂
      obtain ⟨v, hv_in_2, hv_eq1⟩ :=
        hPick_v σ₂ (Finset.card_pos.mp (by omega)) h1_sub_2
      have hσ₂_mem : σ₂ ∈ sdVertFinset K₀ :=
        hDown (Finset.card_pos.mp (by omega)) hsub_23 hσ_mem
      have hσ₂_sub : σ₂ ⊆ V_S₀ := hsub_23.trans hσ_sub
      have h_mem_I3 : (v, (σ₂, σ)) ∈ sdch_I3 K₀ V_S₀ := by
        simp only [sdch_I3, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hσ₂_sub hv_in_2, ⟨hσ₂_mem, hσ₂_sub, hc2⟩, ⟨hσ_mem, hσ_sub, hcard3⟩⟩,
          hv_in_2, hsub_23⟩
      have hw_ch : w ∈ sdch_chainSet K₀ {({v} : Finset (Fin K₀.n)), σ₂, σ} := by
        refine ⟨hw_nn, hw_sum, fun u hu_not => ?_⟩
        by_contra hne0
        have hu_pos : 0 < w u := lt_of_le_of_ne (hw_nn u) (Ne.symm hne0)
        have hsub_u : sdSimplexDef K₀ u ⊆ σ := hsupp u hu_pos
        have hc_le : (sdSimplexDef K₀ u).card ≤ 3 :=
          hcard3 ▸ Finset.card_le_card hsub_u
        have hne_sd : (sdSimplexDef K₀ u).Nonempty :=
          (Finset.mem_filter.mp ((sdVertEquiv K₀).symm u).2).2.1
        have hc_ge : 1 ≤ (sdSimplexDef K₀ u).card := Finset.one_le_card.mpr hne_sd
        have hc_or : (sdSimplexDef K₀ u).card = 1 ∨ (sdSimplexDef K₀ u).card = 2 ∨
            (sdSimplexDef K₀ u).card = 3 := by omega
        rcases hc_or with hc_1 | hc_2 | hc_3
        · obtain ⟨ha1, hdef⟩ := hk_eq_of_pos 1 u hu_pos hc_1
          exact hu_not (Or.inl (hdef.trans (hv_eq1 ha1)))
        · obtain ⟨ha2, hdef⟩ := hk_eq_of_pos 2 u hu_pos hc_2
          exact hu_not (Or.inr (Or.inl (hdef.trans (h2_eq ha2))))
        · have heq : sdSimplexDef K₀ u = σ :=
            Finset.eq_of_subset_of_card_le hsub_u (by omega)
          exact hu_not (Or.inr (Or.inr heq))
      refine ⟨v, σ₂, h_mem_I3, ?_⟩
      rcases le_total (sdch_wSVal K₀ V_S₀ w) (1 / 6) with hle | hge
      · exact Or.inl ⟨w, ⟨hw_ch, hle⟩, hw_geom⟩
      · exact Or.inr ⟨w, ⟨hw_ch, hge⟩, hw_geom⟩

  have hCov_F : F_core =
      ((((⋃ x : ↥(sdch_I1 K₀ V_S₀), sdch_F1 K₀ x.1) ∪
         (⋃ x : ↥(sdch_I2 K₀ V_S₀), sdch_F2Le K₀ V_S₀ x.1.1 x.1.2)) ∪
         (⋃ x : ↥(sdch_I2 K₀ V_S₀), sdch_F2Ge K₀ V_S₀ x.1.1 x.1.2)) ∪
         (⋃ x : ↥(sdch_I3 K₀ V_S₀), sdch_F3Le K₀ V_S₀ x.1.1 x.1.2.1 x.1.2.2)) ∪
         (⋃ x : ↥(sdch_I3 K₀ V_S₀), sdch_F3Ge K₀ V_S₀ x.1.1 x.1.2.1 x.1.2.2) := by
    apply Set.Subset.antisymm
    · intro p hp
      let w := csus_baryCoords K₀ p
      obtain ⟨hw_carr, hw_geom⟩ := hBary_right p (hF_sub hp)
      obtain ⟨hw_nn, hw_sum, hw_chain⟩ := (hFlag_iff w).mp hw_carr
      have hw_VS1 : ∀ u : Fin (sdCombMan K₀).n, 0 < w u → u ∈ csus_VS1 K₀ V_S₀ :=
        (hFull w hw_carr).mp (by rwa [hw_geom])
      let S_supp := Finset.univ.filter (fun u : Fin (sdCombMan K₀).n => 0 < w u)
      have hS_ne : S_supp.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hall0 : ∀ u, w u = 0 := by
          intro u
          by_contra hne0
          have hpos : 0 < w u := lt_of_le_of_ne (hw_nn u) (Ne.symm hne0)
          have hmem : u ∈ S_supp := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpos⟩
          rw [hemp] at hmem; exact Finset.notMem_empty u hmem
        have h0 : ∑ u, w u = 0 := Finset.sum_eq_zero fun u _ => hall0 u
        linarith
      obtain ⟨u_max, hu_max_mem, hu_max_ge⟩ :=
        Finset.exists_max_image S_supp (fun u => (sdSimplexDef K₀ u).card) hS_ne
      have hu_max_pos : 0 < w u_max := (Finset.mem_filter.mp hu_max_mem).2
      let σ := sdSimplexDef K₀ u_max
      have hσ_mem : σ ∈ sdVertFinset K₀ := ((sdVertEquiv K₀).symm u_max).2
      have hσ_sub : σ ⊆ V_S₀ := by
        simpa [csus_VS1, σ] using hw_VS1 u_max hu_max_pos
      have hsupp : ∀ u : Fin (sdCombMan K₀).n, 0 < w u → sdSimplexDef K₀ u ⊆ σ := by
        intro u hu_pos
        rcases hw_chain u u_max hu_pos hu_max_pos with hsub | hsub
        · exact hsub
        · have hle_c := hu_max_ge u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_pos⟩)
          exact (Finset.eq_of_subset_of_card_le hsub hle_c).symm ▸ Finset.Subset.rfl
      obtain ⟨hc_lo, hc_hi, _⟩ := hBlock_card_comp σ hσ_mem hσ_sub
      obtain ⟨hExt1, hExt2, hExt3⟩ := hExtendInSimp p hp σ hσ_mem hσ_sub hsupp
      have hc_or : σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3 := by omega
      rcases hc_or with hc1 | hc2 | hc3
      · obtain ⟨v, hv, _, hp_F1⟩ := hExt1 hc1
        exact Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hp_F1⟩))))
      · obtain ⟨v, hv2, hp_le | hp_ge⟩ := hExt2 hc2
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨(v, σ), hv2⟩, hp_le⟩))))
        · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨(v, σ), hv2⟩, hp_ge⟩)))
      · obtain ⟨v, σ₂, hv3, hp_le | hp_ge⟩ := hExt3 hc3
        · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨(v, (σ₂, σ)), hv3⟩, hp_le⟩))
        · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨(v, (σ₂, σ)), hv3⟩, hp_ge⟩)
    · rintro p ((((hp | hp) | hp) | hp) | hp)
      · rcases Set.mem_iUnion.mp hp with ⟨x, hx⟩; exact (hP1 x.1 x.2).2.2.1 hx
      · rcases Set.mem_iUnion.mp hp with ⟨x, hx⟩; exact (hP2 x.1 x.2).2.2.2.2.2.2.2.2.2.1 hx
      · rcases Set.mem_iUnion.mp hp with ⟨x, hx⟩; exact (hP2 x.1 x.2).2.2.2.2.2.2.2.2.2.2.1 hx
      · rcases Set.mem_iUnion.mp hp with ⟨x, hx⟩
        exact (hP3 x.1 x.2).2.2.2.2.2.2.2.2.2.2.2.2.1 hx
      · rcases Set.mem_iUnion.mp hp with ⟨x, hx⟩
        exact (hP3 x.1 x.2).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hx

  have hCov_S : S_eps =
      ((((⋃ x : ↥(sdch_I1 K₀ V_S₀), sdch_Sig1 K₀ V_S₀ sideOfSimp sgn ε₀ x.1) ∪
         (⋃ x : ↥(sdch_I2 K₀ V_S₀), sdch_Sig2Le K₀ V_S₀ sideOfSimp sgn ε₀ x.1.1 x.1.2)) ∪
         (⋃ x : ↥(sdch_I2 K₀ V_S₀), sdch_Sig2Ge K₀ V_S₀ sideOfSimp sgn ε₀ x.1.1 x.1.2)) ∪
         (⋃ x : ↥(sdch_I3 K₀ V_S₀), sdch_Sig3Le K₀ V_S₀ q₀ ε₀ x.1.1 x.1.2.1 x.1.2.2)) ∪
         (⋃ x : ↥(sdch_I3 K₀ V_S₀), sdch_Sig3Ge K₀ V_S₀ q₀ ε₀ x.1.1 x.1.2.1 x.1.2.2) := by
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨hp, hz_eq, σ, hσ_mem, hσ_sub, _, hsupp, hq⟩ :=
        hJoin_rev z hz.1 hz.2.1 hz.2.2
      let p := π₀ z
      let q := p + ε₀⁻¹ • (z - p)
      have hz_join : sdch_joinPt ε₀ (p, q) = z := hz_eq.symm
      obtain ⟨hc_lo, hc_hi, _⟩ := hBlock_card_comp σ hσ_mem hσ_sub
      obtain ⟨hExt1, hExt2, hExt3⟩ := hExtendInSimp p hp σ hσ_mem hσ_sub hsupp
      have hc_or : σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3 := by omega
      rcases hc_or with hc1 | hc2 | hc3
      · obtain ⟨v, hv, rfl, hp_F1⟩ := hExt1 hc1
        refine Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨v, hv⟩, ?_⟩))))
        exact ⟨(p, q), ⟨hp_F1, hq⟩, hz_join⟩
      · obtain ⟨v, hv2, hp_le | hp_ge⟩ := hExt2 hc2
        · refine Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨(v, σ), hv2⟩, ?_⟩))))
          exact ⟨(p, q), ⟨hp_le, hq⟩, hz_join⟩
        · refine Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨(v, σ), hv2⟩, ?_⟩)))
          exact ⟨(p, q), ⟨hp_ge, hq⟩, hz_join⟩
      · have hq_eq : q = q₀ σ :=
          hBlock_tri_uniq σ hσ_mem hσ_sub hc3 q hq (q₀ σ) (hSys σ hσ_mem hσ_sub).1
        obtain ⟨v, σ₂, hv3, hp_le | hp_ge⟩ := hExt3 hc3
        · refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨(v, (σ₂, σ)), hv3⟩, ?_⟩))
          exact ⟨(p, q), ⟨hp_le, hq_eq⟩, hz_join⟩
        · refine Or.inr (Set.mem_iUnion.mpr ⟨⟨(v, (σ₂, σ)), hv3⟩, ?_⟩)
          exact ⟨(p, q), ⟨hp_ge, hq_eq⟩, hz_join⟩
    · rintro z ((((hz | hz) | hz) | hz) | hz)
      · rcases Set.mem_iUnion.mp hz with ⟨x, hx⟩; exact (hP1 x.1 x.2).2.2.2.1 hx
      · rcases Set.mem_iUnion.mp hz with ⟨x, hx⟩; exact (hP2 x.1 x.2).2.2.2.2.2.2.2.2.2.2.2.1 hx
      · rcases Set.mem_iUnion.mp hz with ⟨x, hx⟩
        exact (hP2 x.1 x.2).2.2.2.2.2.2.2.2.2.2.2.2.1 hx
      · rcases Set.mem_iUnion.mp hz with ⟨x, hx⟩
        exact (hP3 x.1 x.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hx
      · rcases Set.mem_iUnion.mp hz with ⟨x, hx⟩
        exact (hP3 x.1 x.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hx

  exact ⟨hCov_F, hCov_S, hP1, hP2, hP3⟩

 have test_s6 (F_core S_eps : Set R3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn ε₀ : ℝ)
    (q₀ : Finset (Fin K₀.n) → R3) (H_B : Finset (Fin K₀.n) → ℝ × R3 → R3)
    (_hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hSys : sdch_IsBlockContrSys K₀ V_S₀ sideOfSimp sgn q₀ H_B)
    (hSuppAlg : sdch_IsSuppAlg F_core K₀ V_S₀)
    (hBlock_mono : ∀ σ₁ σ₂ : Finset (Fin K₀.n), σ₁ ⊆ σ₂ →
      csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₂ ⊆
        csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₁)
    (hCont_pi0 : ContinuousOn (csus_pi0Fn K₀ V_S₀) S_eps)
    (hCont_alpha : ∀ k : ℕ, ContinuousOn (sdch_alpha K₀ V_S₀ k) F_core) :
    (∀ (v : Fin K₀.n) (F_sub Sig_sub : Set R3),
      {v} ∈ sdVertFinset K₀ → {v} ⊆ V_S₀ →
      IsClosed Sig_sub → F_sub ⊆ F_core → Sig_sub ⊆ S_eps →
      (∀ p ∈ F_sub, sdch_sVal K₀ V_S₀ p ≤ 1 / 6 ∧
        sdch_suppSimp K₀ V_S₀ 1 p = {v} ∧
        sdch_suppPos K₀ V_S₀ 1 p = sdch_baryPt K₀ {v}) →
      (∀ z ∈ Sig_sub, csus_pi0Fn K₀ V_S₀ z ∈ F_sub ∧
        csus_pi0Fn K₀ V_S₀ z + ε₀⁻¹ • (z - csus_pi0Fn K₀ V_S₀ z) ∈
          csus_blockCarrier K₀ V_S₀ sideOfSimp sgn {v}) →
      ContinuousOn (sdch_jSimp K₀ V_S₀ q₀ H_B ε₀) F_sub ∧
      ContinuousOn (sdch_HSimp K₀ V_S₀ q₀ H_B ε₀) (Set.Icc (0 : ℝ) 1 ×ˢ Sig_sub)) ∧
    (∀ (v : Fin K₀.n) (σ₂ σ_top : Finset (Fin K₀.n)) (F_sub Sig_sub : Set R3),
      {v} ∈ sdVertFinset K₀ → {v} ⊆ V_S₀ →
      σ₂ ∈ sdVertFinset K₀ → σ₂ ⊆ V_S₀ →
      σ_top ∈ sdVertFinset K₀ → σ_top ⊆ V_S₀ →
      {v} ⊆ σ₂ → σ₂ ⊆ σ_top →
      IsClosed Sig_sub → F_sub ⊆ F_core → Sig_sub ⊆ S_eps →
      (∀ p ∈ F_sub, 1 / 6 ≤ sdch_sVal K₀ V_S₀ p ∧
        (0 < sdch_alpha K₀ V_S₀ 1 p →
          sdch_suppSimp K₀ V_S₀ 1 p = {v} ∧ sdch_suppPos K₀ V_S₀ 1 p = sdch_baryPt K₀ {v}) ∧
        (0 < sdch_alpha K₀ V_S₀ 2 p →
          sdch_suppSimp K₀ V_S₀ 2 p = σ₂ ∧ sdch_suppPos K₀ V_S₀ 2 p = sdch_baryPt K₀ σ₂) ∧
        (0 < sdch_alpha K₀ V_S₀ 3 p →
          sdch_suppSimp K₀ V_S₀ 3 p = σ_top ∧ sdch_suppPos K₀ V_S₀ 3 p = sdch_baryPt K₀ σ_top)) →
      (∀ z ∈ Sig_sub, csus_pi0Fn K₀ V_S₀ z ∈ F_sub ∧
        csus_pi0Fn K₀ V_S₀ z + ε₀⁻¹ • (z - csus_pi0Fn K₀ V_S₀ z) ∈
          csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₂ ∧
        (0 < sdch_alpha K₀ V_S₀ 3 (csus_pi0Fn K₀ V_S₀ z) →
          csus_pi0Fn K₀ V_S₀ z + ε₀⁻¹ • (z - csus_pi0Fn K₀ V_S₀ z) = q₀ σ_top)) →
      ContinuousOn (sdch_jSimp K₀ V_S₀ q₀ H_B ε₀) F_sub ∧
      ContinuousOn (sdch_HSimp K₀ V_S₀ q₀ H_B ε₀) (Set.Icc (0 : ℝ) 1 ×ˢ Sig_sub)) := by
  have hCont_join : Continuous (sdch_joinPt ε₀) :=
    (continuous_fst.const_smul (1 - ε₀)).add (continuous_snd.const_smul ε₀)
  have hSplit3 : ∀ Sig_sub : Set R3,
      ((Set.Icc (0 : ℝ) (1 / 3) ×ˢ Sig_sub) ∪ (Set.Icc (1 / 3 : ℝ) (2 / 3) ×ˢ Sig_sub)) ∪
        (Set.Icc (2 / 3 : ℝ) 1 ×ˢ Sig_sub) = Set.Icc (0 : ℝ) 1 ×ˢ Sig_sub := by
    intro Sig_sub
    ext ⟨u, z⟩
    simp only [Set.mem_union, Set.mem_prod, Set.mem_Icc]
    constructor
    · rintro ((⟨⟨h0, h1⟩, hz⟩ | ⟨⟨h0, h1⟩, hz⟩) | ⟨⟨h0, h1⟩, hz⟩) <;>
        exact ⟨⟨by linarith, by linarith⟩, hz⟩
    · rintro ⟨⟨h0, h1⟩, hz⟩
      by_cases hu1 : u ≤ 1 / 3
      · exact Or.inl (Or.inl ⟨⟨h0, hu1⟩, hz⟩)
      · by_cases hu2 : u ≤ 2 / 3
        · exact Or.inl (Or.inr ⟨⟨by linarith, hu2⟩, hz⟩)
        · exact Or.inr ⟨⟨by linarith, h1⟩, hz⟩
  refine ⟨?_, ?_⟩
  · 
    intro v F_sub Sig_sub hv_mem hv_sub hCl_Sig _hF_sub hSig_sub hF_prop hSig_prop
    let b_v := sdch_baryPt K₀ {v}
    let π₀ := csus_pi0Fn K₀ V_S₀
    let q_fn : R3 → R3 := fun z => π₀ z + ε₀⁻¹ • (z - π₀ z)
    have hCont_j : ContinuousOn (sdch_jSimp K₀ V_S₀ q₀ H_B ε₀) F_sub := by
      refine (continuousOn_const :
        ContinuousOn (fun _ : R3 => sdch_joinPt ε₀ (b_v, q₀ {v})) F_sub).congr fun p hp => ?_
      obtain ⟨hs_le, hsimp1, hpos1⟩ := hF_prop p hp
      unfold sdch_jSimp
      dsimp only
      rw [if_pos (show sdch_sVal K₀ V_S₀ p ≤ 1 / 3 by linarith), hpos1, hsimp1]
    have hCont_p_sig : ContinuousOn π₀ Sig_sub := hCont_pi0.mono hSig_sub
    have hCont_q_sig : ContinuousOn q_fn Sig_sub :=
      hCont_p_sig.add
        ((continuousOn_const : ContinuousOn (fun _ : R3 => ε₀⁻¹) Sig_sub).smul
          (continuousOn_id.sub hCont_p_sig))
    let A₁ := Set.Icc (0 : ℝ) (1 / 3) ×ˢ Sig_sub
    let A₂ := Set.Icc (1 / 3 : ℝ) (2 / 3) ×ˢ Sig_sub
    let A₃ := Set.Icc (2 / 3 : ℝ) 1 ×ˢ Sig_sub
    have hCl_A1 : IsClosed A₁ := isClosed_Icc.prod hCl_Sig
    have hCl_A2 : IsClosed A₂ := isClosed_Icc.prod hCl_Sig
    have hCl_A3 : IsClosed A₃ := isClosed_Icc.prod hCl_Sig
    have hCont_A1 : ContinuousOn (sdch_HSimp K₀ V_S₀ q₀ H_B ε₀) A₁ := by
      let f₁ : ℝ × R3 → R3 :=
        fun x => sdch_joinPt ε₀ ((1 - 3 * x.1) • π₀ x.2 + (3 * x.1) • b_v, q_fn x.2)
      have hf1 : ContinuousOn f₁ A₁ := by
        have hp2 : ContinuousOn (fun x : ℝ × R3 => π₀ x.2) A₁ :=
          hCont_p_sig.comp continuous_snd.continuousOn fun _ hx => hx.2
        have hq2 : ContinuousOn (fun x : ℝ × R3 => q_fn x.2) A₁ :=
          hCont_q_sig.comp continuous_snd.continuousOn fun _ hx => hx.2
        have hc1 : ContinuousOn (fun x : ℝ × R3 => 1 - 3 * x.1) A₁ :=
          continuousOn_const.sub (continuousOn_const.mul continuous_fst.continuousOn)
        have hc2 : ContinuousOn (fun x : ℝ × R3 => 3 * x.1) A₁ :=
          continuousOn_const.mul continuous_fst.continuousOn
        exact hCont_join.comp_continuousOn (((hc1.smul hp2).add (hc2.smul continuousOn_const)).prodMk hq2)
      refine hf1.congr ?_
      rintro ⟨u, z⟩ ⟨hu, hz⟩
      obtain ⟨hp_sub, _⟩ := hSig_prop z hz
      obtain ⟨hs_le, _, hpos1⟩ := hF_prop (π₀ z) hp_sub
      unfold sdch_HSimp; dsimp only
      rw [if_pos hs_le, if_pos hu.2, hpos1]
    have hCont_A2 : ContinuousOn (sdch_HSimp K₀ V_S₀ q₀ H_B ε₀) A₂ := by
      let f₂ : ℝ × R3 → R3 := fun x => sdch_joinPt ε₀ (b_v, q_fn x.2)
      have hf2 : ContinuousOn f₂ A₂ :=
        hCont_join.comp_continuousOn
          (continuousOn_const.prodMk (hCont_q_sig.comp continuous_snd.continuousOn fun _ hx => hx.2))
      refine hf2.congr ?_
      rintro ⟨u, z⟩ ⟨hu, hz⟩
      obtain ⟨hp_sub, _⟩ := hSig_prop z hz
      obtain ⟨hs_le, _, hpos1⟩ := hF_prop (π₀ z) hp_sub
      unfold sdch_HSimp; dsimp only
      rw [if_pos hs_le]
      by_cases hu13 : u ≤ 1 / 3
      · have heq : u = 1 / 3 := le_antisymm hu13 hu.1
        rw [if_pos hu13, heq, hpos1]
        dsimp only [f₂]
        congr 1; ext1
        · norm_num; rfl
        · rfl
      · rw [if_neg hu13, if_pos hu.2, hpos1]
    have hCont_A3 : ContinuousOn (sdch_HSimp K₀ V_S₀ q₀ H_B ε₀) A₃ := by
      let f₃ : ℝ × R3 → R3 :=
        fun x => sdch_joinPt ε₀ (b_v, H_B {v} (3 * x.1 - 2, q_fn x.2))
      have hf3 : ContinuousOn f₃ A₃ := by
        have ht : ContinuousOn (fun x : ℝ × R3 => 3 * x.1 - 2) A₃ :=
          (continuousOn_const.mul continuous_fst.continuousOn).sub continuousOn_const
        have hq2 : ContinuousOn (fun x : ℝ × R3 => q_fn x.2) A₃ :=
          hCont_q_sig.comp continuous_snd.continuousOn fun _ hx => hx.2
        have hHB : ContinuousOn (fun x : ℝ × R3 => H_B {v} (3 * x.1 - 2, q_fn x.2)) A₃ :=
          (hSys {v} hv_mem hv_sub).2.1.comp (ht.prodMk hq2) fun x hx =>
            ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, (hSig_prop x.2 hx.2).2⟩
        exact hCont_join.comp_continuousOn (continuousOn_const.prodMk hHB)
      refine hf3.congr ?_
      rintro ⟨u, z⟩ ⟨hu, hz⟩
      obtain ⟨hp_sub, hq_in⟩ := hSig_prop z hz
      obtain ⟨hs_le, hsimp1, hpos1⟩ := hF_prop (π₀ z) hp_sub
      unfold sdch_HSimp; dsimp only
      rw [if_pos hs_le]
      have hnot13 : ¬ (u ≤ 1 / 3) := by linarith [hu.1]
      rw [if_neg hnot13]
      by_cases hu23 : u ≤ 2 / 3
      · have heq : u = 2 / 3 := le_antisymm hu23 hu.1
        rw [if_pos hu23, hpos1]
        dsimp only [f₃]
        rw [heq]; norm_num
        exact congrArg (fun y => sdch_joinPt ε₀ (b_v, y))
          (((hSys {v} hv_mem hv_sub).2.2.2 (q_fn z) hq_in).1).symm
      · rw [if_neg hu23, hpos1, hsimp1]
    have hCont_H : ContinuousOn (sdch_HSimp K₀ V_S₀ q₀ H_B ε₀) (Set.Icc (0 : ℝ) 1 ×ˢ Sig_sub) := by
      rw [← hSplit3 Sig_sub]
      exact (hCont_A1.union_of_isClosed hCont_A2 hCl_A1 hCl_A2).union_of_isClosed
        hCont_A3 (hCl_A1.union hCl_A2) hCl_A3
    exact ⟨hCont_j, hCont_H⟩

  · 
    intro v σ₂ σ_top F_sub Sig_sub hv_mem hv_sub hσ₂_mem hσ₂_sub hσt_mem hσt_sub
      hsub_v2 hsub_2t hCl_Sig hF_sub hSig_sub hF_prop hSig_prop
    let b_1 := sdch_baryPt K₀ {v}
    let b_2 := sdch_baryPt K₀ σ₂
    let b_3 := sdch_baryPt K₀ σ_top
    let π₀ := csus_pi0Fn K₀ V_S₀
    let q_fn : R3 → R3 := fun z => π₀ z + ε₀⁻¹ • (z - π₀ z)
    let s_fn : R3 → ℝ := sdch_sVal K₀ V_S₀
    let s1_fn : R3 → ℝ := fun p => sdch_alpha K₀ V_S₀ 3 p / s_fn p
    have hq0_in2 : q₀ σ_top ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₂ :=
      hBlock_mono _ _ hsub_2t (hSys σ_top hσt_mem hσt_sub).1
    have hSmul1 : ∀ p ∈ F_sub, ∀ c : ℝ,
        (c ≠ 0 → 0 < sdch_alpha K₀ V_S₀ 1 p) → c • sdch_suppPos K₀ V_S₀ 1 p = c • b_1 := by
      intro p hp c h
      by_cases hc : c = 0
      · simp [hc]
      · rw [((hF_prop p hp).2.1 (h hc)).2]
    have hSmul2 : ∀ p ∈ F_sub, ∀ c : ℝ,
        (c ≠ 0 → 0 < sdch_alpha K₀ V_S₀ 2 p) → c • sdch_suppPos K₀ V_S₀ 2 p = c • b_2 := by
      intro p hp c h
      by_cases hc : c = 0
      · simp [hc]
      · rw [((hF_prop p hp).2.2.1 (h hc)).2]
    have hSmul3 : ∀ p ∈ F_sub, ∀ c : ℝ,
        (c ≠ 0 → 0 < sdch_alpha K₀ V_S₀ 3 p) → c • sdch_suppPos K₀ V_S₀ 3 p = c • b_3 := by
      intro p hp c h
      by_cases hc : c = 0
      · simp [hc]
      · rw [((hF_prop p hp).2.2.2 (h hc)).2]
    have hCont_a2_F : ContinuousOn (sdch_alpha K₀ V_S₀ 2) F_sub :=
      (hCont_alpha 2).mono hF_sub
    have hCont_a3_F : ContinuousOn (sdch_alpha K₀ V_S₀ 3) F_sub :=
      (hCont_alpha 3).mono hF_sub
    have hCont_s_F : ContinuousOn s_fn F_sub := hCont_a2_F.add hCont_a3_F
    have hs_ne0 : ∀ p ∈ F_sub, s_fn p ≠ 0 := by
      intro p hp; linarith [(hF_prop p hp).1]
    have hCont_s1_F : ContinuousOn s1_fn F_sub := hCont_a3_F.div hCont_s_F hs_ne0
    have hs1_Icc : ∀ p ∈ F_sub, s1_fn p ∈ Set.Icc (0 : ℝ) 1 := by
      intro p hp
      obtain ⟨_, ha2_nn, ha3_nn, _, _⟩ := hSuppAlg.1 p (hF_sub hp)
      have hs_pos : 0 < s_fn p := by linarith [(hF_prop p hp).1]
      have hs_def : s_fn p = sdch_alpha K₀ V_S₀ 2 p + sdch_alpha K₀ V_S₀ 3 p := rfl
      exact ⟨div_nonneg ha3_nn (le_of_lt hs_pos), div_le_one_of_le₀ (by linarith) (le_of_lt hs_pos)⟩

    
    let P1_fn : R3 → R3 := fun p =>
      let m1 := max (0 : ℝ) (2 * s1_fn p - 1)
      (1 - m1) • b_2 + m1 • b_3
    let Q1_fn : R3 → R3 := fun p =>
      H_B σ₂ (max (0 : ℝ) (1 - 2 * s1_fn p), q₀ σ_top)
    have hQ1_in2 : ∀ p ∈ F_sub, Q1_fn p ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₂ := by
      intro p hp
      have hs1_b := hs1_Icc p hp
      exact (hSys σ₂ hσ₂_mem hσ₂_sub).2.2.1 _
        ⟨le_max_left 0 _, max_le (by norm_num) (by linarith [hs1_b.1])⟩ _ hq0_in2
    have hP1Q1_eq : ∀ p ∈ F_sub,
        sdch_p1q1 K₀ V_S₀ q₀ H_B p = (P1_fn p, Q1_fn p) := by
      intro p hp
      obtain ⟨ha1_nn, ha2_nn, ha3_nn, _, _⟩ := hSuppAlg.1 p (hF_sub hp)
      have hs_pos : 0 < s_fn p := by linarith [(hF_prop p hp).1]
      have hs_def : s_fn p = sdch_alpha K₀ V_S₀ 2 p + sdch_alpha K₀ V_S₀ 3 p := rfl
      have hs1_b := hs1_Icc p hp
      unfold sdch_p1q1
      dsimp only
      by_cases ha3 : sdch_alpha K₀ V_S₀ 3 p ≤ 0
      · have ha3_z : sdch_alpha K₀ V_S₀ 3 p = 0 := le_antisymm ha3 ha3_nn
        have ha2_pos : 0 < sdch_alpha K₀ V_S₀ 2 p := by linarith
        have hs1_z : s1_fn p = 0 := by dsimp only [s1_fn]; rw [ha3_z, zero_div]
        rw [if_pos ha3]
        obtain ⟨hsimp2, hpos2⟩ := (hF_prop p hp).2.2.1 ha2_pos
        dsimp only [P1_fn, Q1_fn]
        rw [hpos2, hsimp2, hs1_z]
        norm_num
        exact ⟨rfl, (((hSys σ₂ hσ₂_mem hσ₂_sub).2.2.2 _ hq0_in2).2).symm⟩
      · have ha3_pos : 0 < sdch_alpha K₀ V_S₀ 3 p := lt_of_not_ge ha3
        obtain ⟨hsimp3, hpos3⟩ := (hF_prop p hp).2.2.2 ha3_pos
        rw [if_neg ha3]
        by_cases hs1 : s1_fn p ≤ 1 / 2
        · have ha2_pos : 0 < sdch_alpha K₀ V_S₀ 2 p := by
            have hmul := (div_le_iff₀ hs_pos).mp hs1
            linarith
          obtain ⟨hsimp2, hpos2⟩ := (hF_prop p hp).2.2.1 ha2_pos
          have hm1_z : max (0 : ℝ) (2 * s1_fn p - 1) = 0 := max_eq_left (by linarith)
          have ht1_eq : max (0 : ℝ) (1 - 2 * s1_fn p) = 1 - 2 * s1_fn p :=
            max_eq_right (by linarith)
          change (if s1_fn p ≤ 1 / 2 then _ else _) = _
          rw [if_pos hs1, hpos2, hsimp2, hsimp3]
          dsimp only [P1_fn, Q1_fn]
          rw [hm1_z, ht1_eq]; simp; exact ⟨rfl, rfl⟩
        · have hm1_eq : max (0 : ℝ) (2 * s1_fn p - 1) = 2 * s1_fn p - 1 :=
            max_eq_right (by linarith)
          have ht1_z : max (0 : ℝ) (1 - 2 * s1_fn p) = 0 := max_eq_left (by linarith)
          change (if s1_fn p ≤ 1 / 2 then _ else _) = _
          rw [if_neg hs1, hsimp3, hpos3]
          have h2_smul : (2 - 2 * s1_fn p) • sdch_suppPos K₀ V_S₀ 2 p =
              (2 - 2 * s1_fn p) • b_2 := by
            refine hSmul2 p hp _ fun hne => ?_
            have hs1_lt1 : s1_fn p < 1 := lt_of_le_of_ne hs1_b.2 (by intro heq; apply hne; linarith)
            have hlt := (div_lt_one hs_pos).mp hs1_lt1
            linarith
          rw [h2_smul]
          dsimp only [P1_fn, Q1_fn]
          rw [hm1_eq, ht1_z, ((hSys σ₂ hσ₂_mem hσ₂_sub).2.2.2 _ hq0_in2).1]
          congr 1; congr 2; ring

    
    have hCont_j : ContinuousOn (sdch_jSimp K₀ V_S₀ q₀ H_B ε₀) F_sub := by
      let ts_fn : R3 → ℝ := fun p => min (1 : ℝ) (max (0 : ℝ) (2 - 3 * s_fn p))
      let ms_fn : R3 → ℝ := fun p => max (0 : ℝ) (3 * s_fn p - 2)
      let j_ge : R3 → R3 := fun p =>
        sdch_joinPt ε₀ ((1 - ms_fn p) • b_1 + ms_fn p • P1_fn p, H_B {v} (ts_fn p, Q1_fn p))
      have hCont_P1 : ContinuousOn P1_fn F_sub := by
        have hm1 : ContinuousOn (fun p => max (0 : ℝ) (2 * s1_fn p - 1)) F_sub :=
          continuousOn_const.sup ((continuousOn_const.mul hCont_s1_F).sub continuousOn_const)
        exact ((continuousOn_const.sub hm1).smul continuousOn_const).add
          (hm1.smul continuousOn_const)
      have hCont_Q1 : ContinuousOn Q1_fn F_sub := by
        have ht1 : ContinuousOn (fun p => max (0 : ℝ) (1 - 2 * s1_fn p)) F_sub :=
          continuousOn_const.sup (continuousOn_const.sub (continuousOn_const.mul hCont_s1_F))
        exact (hSys σ₂ hσ₂_mem hσ₂_sub).2.1.comp (ht1.prodMk continuousOn_const) fun p hp =>
          ⟨⟨le_max_left 0 _, max_le (by norm_num) (by linarith [(hs1_Icc p hp).1])⟩, hq0_in2⟩
      have hCont_ts : ContinuousOn ts_fn F_sub :=
        continuousOn_const.inf
          (continuousOn_const.sup (continuousOn_const.sub (continuousOn_const.mul hCont_s_F)))
      have hCont_ms : ContinuousOn ms_fn F_sub :=
        continuousOn_const.sup ((continuousOn_const.mul hCont_s_F).sub continuousOn_const)
      have hCont_HBv : ContinuousOn (fun p => H_B {v} (ts_fn p, Q1_fn p)) F_sub :=
        (hSys {v} hv_mem hv_sub).2.1.comp (hCont_ts.prodMk hCont_Q1) fun p hp =>
          ⟨⟨le_min (by norm_num) (le_max_left 0 _), min_le_left 1 _⟩,
           hBlock_mono _ _ hsub_v2 (hQ1_in2 p hp)⟩
      have hCont_jge : ContinuousOn j_ge F_sub :=
        hCont_join.comp_continuousOn
          ((((continuousOn_const.sub hCont_ms).smul continuousOn_const).add
            (hCont_ms.smul hCont_P1)).prodMk hCont_HBv)
      refine hCont_jge.congr fun p hp => ?_
      obtain ⟨ha1_nn, ha2_nn, ha3_nn, ha_sum, _⟩ := hSuppAlg.1 p (hF_sub hp)
      have hs_def : s_fn p = sdch_alpha K₀ V_S₀ 2 p + sdch_alpha K₀ V_S₀ 3 p := rfl
      have ha1_eq : sdch_alpha K₀ V_S₀ 1 p = 1 - s_fn p := by linarith
      have hQ1_in1 : Q1_fn p ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn {v} :=
        hBlock_mono _ _ hsub_v2 (hQ1_in2 p hp)
      unfold sdch_jSimp; dsimp only
      change sdch_joinPt ε₀ (if s_fn p ≤ 1 / 3 then _ else _) = j_ge p
      by_cases hs13 : s_fn p ≤ 1 / 3
      · have ha1_pos : 0 < sdch_alpha K₀ V_S₀ 1 p := by linarith
        obtain ⟨hsimp1, hpos1⟩ := (hF_prop p hp).2.1 ha1_pos
        rw [if_pos hs13, hpos1, hsimp1]
        have hms0 : ms_fn p = 0 := max_eq_left (by linarith)
        have hts1 : ts_fn p = 1 :=
          min_eq_left (le_trans (by linarith : (1 : ℝ) ≤ 2 - 3 * s_fn p) (le_max_right 0 _))
        dsimp only [j_ge]
        rw [hms0, hts1, ((hSys {v} hv_mem hv_sub).2.2.2 _ hQ1_in1).2]
        simp [b_1]
      · rw [if_neg hs13, hP1Q1_eq p hp]
        by_cases hs23 : s_fn p ≤ 2 / 3
        · have ha1_pos : 0 < sdch_alpha K₀ V_S₀ 1 p := by linarith
          obtain ⟨hsimp1, hpos1⟩ := (hF_prop p hp).2.1 ha1_pos
          rw [if_pos hs23, hpos1, hsimp1]
          have hms0 : ms_fn p = 0 := max_eq_left (by linarith)
          have hts_eq : ts_fn p = 2 - 3 * s_fn p := by
            dsimp only [ts_fn]
            rw [max_eq_right (by linarith), min_eq_right (by linarith)]
          dsimp only [j_ge]
          rw [hms0, hts_eq]; simp [b_1]; rfl
        · rw [if_neg hs23]
          have hs_le1 : s_fn p ≤ 1 := by linarith
          have hms_eq : ms_fn p = 3 * s_fn p - 2 := max_eq_right (by linarith)
          have hts0 : ts_fn p = 0 := by
            dsimp only [ts_fn]
            rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
          have h1_smul : (3 - 3 * s_fn p) • sdch_suppPos K₀ V_S₀ 1 p =
              (1 - ms_fn p) • b_1 := by
            rw [hms_eq, show 1 - (3 * s_fn p - 2) = 3 - 3 * s_fn p by ring]
            exact hSmul1 p hp _ fun hne => by
              have hs_lt1 : s_fn p < 1 := lt_of_le_of_ne hs_le1 (fun heq => hne (by linarith))
              linarith
          dsimp only [j_ge]
          rw [h1_smul, hts0, ((hSys {v} hv_mem hv_sub).2.2.2 _ hQ1_in1).1, hms_eq]

    
    have hCont_p_sig : ContinuousOn π₀ Sig_sub := hCont_pi0.mono hSig_sub
    have hCont_q_sig : ContinuousOn q_fn Sig_sub :=
      hCont_p_sig.add
        ((continuousOn_const : ContinuousOn (fun _ : R3 => ε₀⁻¹) Sig_sub).smul
          (continuousOn_id.sub hCont_p_sig))
    have hCont_s_sig : ContinuousOn (fun z => s_fn (π₀ z)) Sig_sub :=
      hCont_s_F.comp hCont_p_sig fun z hz => (hSig_prop z hz).1
    have hCont_s1_sig : ContinuousOn (fun z => s1_fn (π₀ z)) Sig_sub :=
      hCont_s1_F.comp hCont_p_sig fun z hz => (hSig_prop z hz).1

    let Φ_H1 : ℝ × R3 → R3 × R3 :=
      fun tz => sdch_H1 K₀ V_S₀ H_B tz.1 (π₀ tz.2) (q_fn tz.2)
    have hΦH1_props : ContinuousOn Φ_H1 (Set.Icc (0 : ℝ) 1 ×ˢ Sig_sub) ∧
        (∀ tz ∈ Set.Icc (0 : ℝ) 1 ×ˢ Sig_sub,
          (Φ_H1 tz).2 ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₂) := by
      let B₁ := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Sig_sub
      let B₂ := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Sig_sub
      have hB_union : B₁ ∪ B₂ = Set.Icc (0 : ℝ) 1 ×ˢ Sig_sub := by
        ext ⟨t, z⟩
        simp only [B₁, B₂, Set.mem_union, Set.mem_prod, Set.mem_Icc]
        constructor
        · rintro (⟨⟨h0, h1⟩, hz⟩ | ⟨⟨h0, h1⟩, hz⟩) <;> exact ⟨⟨by linarith, by linarith⟩, hz⟩
        · rintro ⟨⟨h0, h1⟩, hz⟩
          by_cases ht : t ≤ 1 / 2
          · exact Or.inl ⟨⟨h0, ht⟩, hz⟩
          · exact Or.inr ⟨⟨by linarith, h1⟩, hz⟩
      let H1_le : ℝ × R3 → R3 × R3 := fun tz =>
        let s1 := s1_fn (π₀ tz.2)
        let s1_t := (1 - 2 * tz.1) * s1 + (2 * tz.1) * max (0 : ℝ) (2 * s1 - 1)
        ((1 - s1_t) • b_2 + s1_t • b_3, q_fn tz.2)
      let H1_ge : ℝ × R3 → R3 × R3 := fun tz =>
        let s1 := s1_fn (π₀ tz.2)
        let m1 := max (0 : ℝ) (2 * s1 - 1)
        let tb := (2 * tz.1 - 1) * max (0 : ℝ) (1 - 2 * s1)
        ((1 - m1) • b_2 + m1 • b_3, H_B σ₂ (tb, q_fn tz.2))
      have hCont_H1le : ContinuousOn H1_le B₁ := by
        have hs1 : ContinuousOn (fun tz : ℝ × R3 => s1_fn (π₀ tz.2)) B₁ :=
          hCont_s1_sig.comp continuous_snd.continuousOn fun _ hx => hx.2
        have hm : ContinuousOn (fun tz : ℝ × R3 => max (0 : ℝ) (2 * s1_fn (π₀ tz.2) - 1)) B₁ :=
          continuousOn_const.sup ((continuousOn_const.mul hs1).sub continuousOn_const)
        have hs1t : ContinuousOn (fun tz : ℝ × R3 =>
            (1 - 2 * tz.1) * s1_fn (π₀ tz.2) +
              (2 * tz.1) * max (0 : ℝ) (2 * s1_fn (π₀ tz.2) - 1)) B₁ :=
          ((continuousOn_const.sub (continuousOn_const.mul continuous_fst.continuousOn)).mul hs1).add
            ((continuousOn_const.mul continuous_fst.continuousOn).mul hm)
        exact (((continuousOn_const.sub hs1t).smul continuousOn_const).add
          (hs1t.smul continuousOn_const)).prodMk
          (hCont_q_sig.comp continuous_snd.continuousOn fun _ hx => hx.2)
      have hCont_H1ge : ContinuousOn H1_ge B₂ := by
        have hs1 : ContinuousOn (fun tz : ℝ × R3 => s1_fn (π₀ tz.2)) B₂ :=
          hCont_s1_sig.comp continuous_snd.continuousOn fun _ hx => hx.2
        have hm1 : ContinuousOn (fun tz : ℝ × R3 => max (0 : ℝ) (2 * s1_fn (π₀ tz.2) - 1)) B₂ :=
          continuousOn_const.sup ((continuousOn_const.mul hs1).sub continuousOn_const)
        have htb : ContinuousOn (fun tz : ℝ × R3 =>
            (2 * tz.1 - 1) * max (0 : ℝ) (1 - 2 * s1_fn (π₀ tz.2))) B₂ :=
          ((continuousOn_const.mul continuous_fst.continuousOn).sub continuousOn_const).mul
            (continuousOn_const.sup (continuousOn_const.sub (continuousOn_const.mul hs1)))
        have hq2 : ContinuousOn (fun tz : ℝ × R3 => q_fn tz.2) B₂ :=
          hCont_q_sig.comp continuous_snd.continuousOn fun _ hx => hx.2
        have hHB : ContinuousOn (fun tz : ℝ × R3 =>
            H_B σ₂ ((2 * tz.1 - 1) * max (0 : ℝ) (1 - 2 * s1_fn (π₀ tz.2)), q_fn tz.2)) B₂ :=
          (hSys σ₂ hσ₂_mem hσ₂_sub).2.1.comp (htb.prodMk hq2) fun tz htz => by
            have hs1_b := hs1_Icc (π₀ tz.2) (hSig_prop tz.2 htz.2).1
            have hm_le1 : max (0 : ℝ) (1 - 2 * s1_fn (π₀ tz.2)) ≤ 1 :=
              max_le (by norm_num) (by linarith [hs1_b.1])
            exact ⟨⟨mul_nonneg (by linarith [htz.1.1]) (le_max_left 0 _),
              by nlinarith [htz.1.2, le_max_left (0 : ℝ) (1 - 2 * s1_fn (π₀ tz.2))]⟩,
              (hSig_prop tz.2 htz.2).2.1⟩
        exact (((continuousOn_const.sub hm1).smul continuousOn_const).add
          (hm1.smul continuousOn_const)).prodMk hHB
      have hEq_B1 : Set.EqOn Φ_H1 H1_le B₁ := by
        rintro ⟨t, z⟩ ⟨ht, hz⟩
        obtain ⟨hp_sub, _⟩ := hSig_prop z hz
        let p := π₀ z
        obtain ⟨_, ha2_nn, ha3_nn, _, _⟩ := hSuppAlg.1 p (hF_sub hp_sub)
        have hs_pos : 0 < s_fn p := by linarith [(hF_prop p hp_sub).1]
        have hs_def : s_fn p = sdch_alpha K₀ V_S₀ 2 p + sdch_alpha K₀ V_S₀ 3 p := rfl
        have hs1_b := hs1_Icc p hp_sub
        dsimp only [Φ_H1]
        unfold sdch_H1; dsimp only
        by_cases ha3 : sdch_alpha K₀ V_S₀ 3 p ≤ 0
        · have ha3_z : sdch_alpha K₀ V_S₀ 3 p = 0 := le_antisymm ha3 ha3_nn
          have ha2_pos : 0 < sdch_alpha K₀ V_S₀ 2 p := by linarith
          have hs1_z : s1_fn p = 0 := by dsimp only [s1_fn]; rw [ha3_z, zero_div]
          rw [if_pos ha3, if_pos ht.2, ((hF_prop p hp_sub).2.2.1 ha2_pos).2]
          dsimp only [H1_le]
          change _ = ((1 - ((1 - 2 * t) * s1_fn p + (2 * t) * max 0 (2 * s1_fn p - 1))) • b_2 +
            ((1 - 2 * t) * s1_fn p + (2 * t) * max 0 (2 * s1_fn p - 1)) • b_3, q_fn z)
          rw [hs1_z]; norm_num; rfl
        · have ha3_pos : 0 < sdch_alpha K₀ V_S₀ 3 p := lt_of_not_ge ha3
          rw [if_neg ha3, ((hF_prop p hp_sub).2.2.2 ha3_pos).2]
          change (if s1_fn p ≤ 1 / 2 then _ else _) = _
          by_cases hs1 : s1_fn p ≤ 1 / 2
          · have ha2_pos : 0 < sdch_alpha K₀ V_S₀ 2 p := by
              have hmul := (div_le_iff₀ hs_pos).mp hs1
              linarith
            rw [if_pos hs1, if_pos ht.2, ((hF_prop p hp_sub).2.2.1 ha2_pos).2]
            have hm0 : max (0 : ℝ) (2 * s1_fn p - 1) = 0 := max_eq_left (by linarith)
            dsimp only [H1_le]
            change _ = ((1 - ((1 - 2 * t) * s1_fn p + (2 * t) * max 0 (2 * s1_fn p - 1))) • b_2 +
              ((1 - 2 * t) * s1_fn p + (2 * t) * max 0 (2 * s1_fn p - 1)) • b_3, q_fn z)
            rw [hm0]; simp; rfl
          · rw [if_neg hs1, if_pos ht.2]
            have hm_eq : max (0 : ℝ) (2 * s1_fn p - 1) = 2 * s1_fn p - 1 :=
              max_eq_right (by linarith)
            let s1_t := (1 - 2 * t) * s1_fn p + (2 * t) * (2 * s1_fn p - 1)
            have h2_smul : (1 - s1_t) • sdch_suppPos K₀ V_S₀ 2 p = (1 - s1_t) • b_2 := by
              refine hSmul2 p hp_sub _ fun hne => ?_
              have hs1_lt1 : s1_fn p < 1 := lt_of_le_of_ne hs1_b.2 (by
                intro heq; apply hne; dsimp only [s1_t]; rw [heq]; ring)
              have hlt := (div_lt_one hs_pos).mp hs1_lt1
              linarith
            rw [h2_smul]
            dsimp only [H1_le]
            change _ = ((1 - ((1 - 2 * t) * s1_fn p + (2 * t) * max 0 (2 * s1_fn p - 1))) • b_2 +
              ((1 - 2 * t) * s1_fn p + (2 * t) * max 0 (2 * s1_fn p - 1)) • b_3, q_fn z)
            rw [hm_eq]
      have hEq_B2 : Set.EqOn Φ_H1 H1_ge B₂ := by
        rintro ⟨t, z⟩ ⟨ht, hz⟩
        obtain ⟨hp_sub, hq_in2, _⟩ := hSig_prop z hz
        let p := π₀ z
        obtain ⟨_, ha2_nn, ha3_nn, _, _⟩ := hSuppAlg.1 p (hF_sub hp_sub)
        have hs_pos : 0 < s_fn p := by linarith [(hF_prop p hp_sub).1]
        have hs_def : s_fn p = sdch_alpha K₀ V_S₀ 2 p + sdch_alpha K₀ V_S₀ 3 p := rfl
        have hs1_b := hs1_Icc p hp_sub
        by_cases ht12 : t ≤ 1 / 2
        · have heq_t : t = 1 / 2 := le_antisymm ht12 ht.1
          have hmem_B1 : (t, z) ∈ B₁ := ⟨⟨by linarith [ht.1], ht12⟩, hz⟩
          rw [hEq_B1 hmem_B1]
          dsimp only [H1_le, H1_ge]
          rw [heq_t]; norm_num
          rw [((hSys σ₂ hσ₂_mem hσ₂_sub).2.2.2 (q_fn z) hq_in2).1]
        · dsimp only [Φ_H1]
          unfold sdch_H1; dsimp only
          by_cases ha3 : sdch_alpha K₀ V_S₀ 3 p ≤ 0
          · have ha3_z : sdch_alpha K₀ V_S₀ 3 p = 0 := le_antisymm ha3 ha3_nn
            have ha2_pos : 0 < sdch_alpha K₀ V_S₀ 2 p := by linarith
            have hs1_z : s1_fn p = 0 := by dsimp only [s1_fn]; rw [ha3_z, zero_div]
            obtain ⟨hsimp2, hpos2⟩ := (hF_prop p hp_sub).2.2.1 ha2_pos
            rw [if_pos ha3, if_neg ht12, hpos2, hsimp2]
            dsimp only [H1_ge]
            change _ = ((1 - max 0 (2 * s1_fn p - 1)) • b_2 + max 0 (2 * s1_fn p - 1) • b_3,
              H_B σ₂ ((2 * t - 1) * max 0 (1 - 2 * s1_fn p), q_fn z))
            rw [hs1_z]; norm_num; rfl
          · have ha3_pos : 0 < sdch_alpha K₀ V_S₀ 3 p := lt_of_not_ge ha3
            rw [if_neg ha3, ((hF_prop p hp_sub).2.2.2 ha3_pos).2]
            change (if s1_fn p ≤ 1 / 2 then _ else _) = _
            by_cases hs1 : s1_fn p ≤ 1 / 2
            · have ha2_pos : 0 < sdch_alpha K₀ V_S₀ 2 p := by
                have hmul := (div_le_iff₀ hs_pos).mp hs1
                linarith
              obtain ⟨hsimp2, hpos2⟩ := (hF_prop p hp_sub).2.2.1 ha2_pos
              rw [if_pos hs1, if_neg ht12, hpos2, hsimp2]
              have hm0 : max (0 : ℝ) (2 * s1_fn p - 1) = 0 := max_eq_left (by linarith)
              have ht_eq : max (0 : ℝ) (1 - 2 * s1_fn p) = 1 - 2 * s1_fn p :=
                max_eq_right (by linarith)
              dsimp only [H1_ge]
              change _ = ((1 - max 0 (2 * s1_fn p - 1)) • b_2 + max 0 (2 * s1_fn p - 1) • b_3,
                H_B σ₂ ((2 * t - 1) * max 0 (1 - 2 * s1_fn p), q_fn z))
              rw [hm0, ht_eq]; simp; exact ⟨rfl, rfl⟩
            · rw [if_neg hs1, if_neg ht12]
              have hm_eq : max (0 : ℝ) (2 * s1_fn p - 1) = 2 * s1_fn p - 1 :=
                max_eq_right (by linarith)
              have ht0 : max (0 : ℝ) (1 - 2 * s1_fn p) = 0 := max_eq_left (by linarith)
              have h2_smul : (2 - 2 * s1_fn p) • sdch_suppPos K₀ V_S₀ 2 p =
                  (2 - 2 * s1_fn p) • b_2 := by
                refine hSmul2 p hp_sub _ fun hne => ?_
                have hs1_lt1 : s1_fn p < 1 := lt_of_le_of_ne hs1_b.2 (fun heq => hne (by linarith))
                have hlt := (div_lt_one hs_pos).mp hs1_lt1
                linarith
              rw [h2_smul]
              dsimp only [H1_ge]
              change _ = ((1 - max 0 (2 * s1_fn p - 1)) • b_2 + max 0 (2 * s1_fn p - 1) • b_3,
                H_B σ₂ ((2 * t - 1) * max 0 (1 - 2 * s1_fn p), q_fn z))
              rw [hm_eq, ht0, mul_zero, ((hSys σ₂ hσ₂_mem hσ₂_sub).2.2.2 (q_fn z) hq_in2).1]
              congr 1; congr 2; ring
      refine ⟨?_, ?_⟩
      · rw [← hB_union]
        exact (hCont_H1le.congr hEq_B1).union_of_isClosed (hCont_H1ge.congr hEq_B2)
          (isClosed_Icc.prod hCl_Sig) (isClosed_Icc.prod hCl_Sig)
      · rintro tz htz
        rw [← hB_union] at htz
        rcases htz with hB1 | hB2
        · rw [hEq_B1 hB1]; exact (hSig_prop tz.2 hB1.2).2.1
        · rw [hEq_B2 hB2]
          have hs1_b := hs1_Icc (π₀ tz.2) (hSig_prop tz.2 hB2.2).1
          have hm_le1 : max (0 : ℝ) (1 - 2 * s1_fn (π₀ tz.2)) ≤ 1 :=
            max_le (by norm_num) (by linarith [hs1_b.1])
          exact (hSys σ₂ hσ₂_mem hσ₂_sub).2.2.1 _
            ⟨mul_nonneg (by linarith [hB2.1.1]) (le_max_left 0 _),
             by nlinarith [hB2.1.2, hm_le1, le_max_left (0 : ℝ) (1 - 2 * s1_fn (π₀ tz.2))]⟩
            _ (hSig_prop tz.2 hB2.2).2.1
    obtain ⟨hCont_ΦH1, hΦH1_in2⟩ := hΦH1_props

    
    let A₁ := Set.Icc (0 : ℝ) (1 / 3) ×ˢ Sig_sub
    let A₂ := Set.Icc (1 / 3 : ℝ) (2 / 3) ×ˢ Sig_sub
    let A₃ := Set.Icc (2 / 3 : ℝ) 1 ×ˢ Sig_sub
    have hCl_A1 : IsClosed A₁ := isClosed_Icc.prod hCl_Sig
    have hCl_A2 : IsClosed A₂ := isClosed_Icc.prod hCl_Sig
    have hCl_A3 : IsClosed A₃ := isClosed_Icc.prod hCl_Sig
    let ms_sig : R3 → ℝ := fun z => max (0 : ℝ) (3 * s_fn (π₀ z) - 2)
    let lam_sig : R3 → ℝ := fun z => min (1 : ℝ) (6 * s_fn (π₀ z) - 1)
    have hCont_ms_sig : ContinuousOn ms_sig Sig_sub :=
      continuousOn_const.sup ((continuousOn_const.mul hCont_s_sig).sub continuousOn_const)
    have hCont_lam_sig : ContinuousOn lam_sig Sig_sub :=
      continuousOn_const.inf ((continuousOn_const.mul hCont_s_sig).sub continuousOn_const)
    have hlam_Icc : ∀ z ∈ Sig_sub, lam_sig z ∈ Set.Icc (0 : ℝ) 1 := by
      intro z hz
      have hs_ge := (hF_prop (π₀ z) (hSig_prop z hz).1).1
      exact ⟨le_min (by norm_num) (by linarith), min_le_left 1 _⟩
    have h1ms_smul : ∀ z ∈ Sig_sub,
        (1 - ms_sig z) • sdch_suppPos K₀ V_S₀ 1 (π₀ z) = (1 - ms_sig z) • b_1 := by
      intro z hz
      have hp_sub := (hSig_prop z hz).1
      obtain ⟨ha1_nn, ha2_nn, ha3_nn, ha_sum, _⟩ := hSuppAlg.1 (π₀ z) (hF_sub hp_sub)
      have hs_def : s_fn (π₀ z) = sdch_alpha K₀ V_S₀ 2 (π₀ z) + sdch_alpha K₀ V_S₀ 3 (π₀ z) := rfl
      refine hSmul1 (π₀ z) hp_sub _ fun hne => ?_
      have hms_le1 : ms_sig z ≤ 1 := max_le (by norm_num) (by linarith)
      have hms_lt1 : ms_sig z < 1 := lt_of_le_of_ne hms_le1 (fun heq => hne (by linarith))
      have h3s : 3 * s_fn (π₀ z) - 2 < 1 := lt_of_le_of_lt (le_max_right 0 _) hms_lt1
      linarith
    have hp_bdry_form : ∀ p ∈ F_sub,
        (s_fn p)⁻¹ • (p - (1 - s_fn p) • sdch_suppPos K₀ V_S₀ 1 p) =
          (1 - s1_fn p) • b_2 + s1_fn p • b_3 := by
      intro p hp
      obtain ⟨ha1_nn, ha2_nn, ha3_nn, ha_sum, hp_exp⟩ := hSuppAlg.1 p (hF_sub hp)
      have hs_def : s_fn p = sdch_alpha K₀ V_S₀ 2 p + sdch_alpha K₀ V_S₀ 3 p := rfl
      have hs_ne : s_fn p ≠ 0 := hs_ne0 p hp
      have ha1_eq : sdch_alpha K₀ V_S₀ 1 p = 1 - s_fn p := by linarith
      have hp_b : p = (1 - s_fn p) • sdch_suppPos K₀ V_S₀ 1 p +
          sdch_alpha K₀ V_S₀ 2 p • b_2 + sdch_alpha K₀ V_S₀ 3 p • b_3 := by
        calc p = sdch_alpha K₀ V_S₀ 1 p • sdch_suppPos K₀ V_S₀ 1 p +
              sdch_alpha K₀ V_S₀ 2 p • sdch_suppPos K₀ V_S₀ 2 p +
              sdch_alpha K₀ V_S₀ 3 p • sdch_suppPos K₀ V_S₀ 3 p := hp_exp
          _ = (1 - s_fn p) • sdch_suppPos K₀ V_S₀ 1 p +
              sdch_alpha K₀ V_S₀ 2 p • b_2 + sdch_alpha K₀ V_S₀ 3 p • b_3 := by
            rw [← ha1_eq,
              hSmul2 p hp _ (fun hne => lt_of_le_of_ne ha2_nn (Ne.symm hne)),
              hSmul3 p hp _ (fun hne => lt_of_le_of_ne ha3_nn (Ne.symm hne))]
      have hsub : p - (1 - s_fn p) • sdch_suppPos K₀ V_S₀ 1 p =
          sdch_alpha K₀ V_S₀ 2 p • b_2 + sdch_alpha K₀ V_S₀ 3 p • b_3 := by
        calc p - (1 - s_fn p) • sdch_suppPos K₀ V_S₀ 1 p
            = ((1 - s_fn p) • sdch_suppPos K₀ V_S₀ 1 p +
                sdch_alpha K₀ V_S₀ 2 p • b_2 + sdch_alpha K₀ V_S₀ 3 p • b_3) -
              (1 - s_fn p) • sdch_suppPos K₀ V_S₀ 1 p := by rw [← hp_b]
          _ = sdch_alpha K₀ V_S₀ 2 p • b_2 + sdch_alpha K₀ V_S₀ 3 p • b_3 := by abel
      rw [hsub, smul_add, smul_smul, smul_smul]
      have h1 : (s_fn p)⁻¹ * sdch_alpha K₀ V_S₀ 2 p = 1 - s1_fn p := by
        dsimp only [s1_fn]
        field_simp [hs_ne]
        linarith
      have h2 : (s_fn p)⁻¹ * sdch_alpha K₀ V_S₀ 3 p = s1_fn p := by
        dsimp only [s1_fn]; ring
      rw [h1, h2]

    
    have hHSimp_gt_or_eq16 : ∀ z ∈ Sig_sub, s_fn (π₀ z) ≤ 1 / 6 →
        s_fn (π₀ z) = 1 / 6 ∧ ms_sig z = 0 ∧ lam_sig z = 0 ∧
        sdch_suppSimp K₀ V_S₀ 1 (π₀ z) = {v} ∧
        sdch_suppPos K₀ V_S₀ 1 (π₀ z) = b_1 := by
      intro z hz hs_le
      have hp_sub := (hSig_prop z hz).1
      have hs_eq16 : s_fn (π₀ z) = 1 / 6 := le_antisymm hs_le (hF_prop (π₀ z) hp_sub).1
      obtain ⟨_, _, _, ha_sum, _⟩ := hSuppAlg.1 (π₀ z) (hF_sub hp_sub)
      have hs_def : s_fn (π₀ z) = sdch_alpha K₀ V_S₀ 2 (π₀ z) + sdch_alpha K₀ V_S₀ 3 (π₀ z) := rfl
      have ha1_pos : 0 < sdch_alpha K₀ V_S₀ 1 (π₀ z) := by linarith
      obtain ⟨hsimp1, hpos1⟩ := (hF_prop (π₀ z) hp_sub).2.1 ha1_pos
      refine ⟨hs_eq16, ?_, ?_, hsimp1, hpos1⟩
      · dsimp only [ms_sig]; rw [hs_eq16]; norm_num
      · dsimp only [lam_sig]; rw [hs_eq16]; norm_num

    have hCont_A1 : ContinuousOn (sdch_HSimp K₀ V_S₀ q₀ H_B ε₀) A₁ := by
      let g₁ : ℝ × R3 → R3 := fun x =>
        let z := x.2
        let p_bd := (1 - s1_fn (π₀ z)) • b_2 + s1_fn (π₀ z) • b_3
        let p_tg := (1 - ms_sig z) • b_1 + ms_sig z • p_bd
        sdch_joinPt ε₀ ((1 - 3 * x.1) • π₀ z + (3 * x.1) • p_tg, q_fn z)
      have hg1 : ContinuousOn g₁ A₁ := by
        have hp2 : ContinuousOn (fun x : ℝ × R3 => π₀ x.2) A₁ :=
          hCont_p_sig.comp continuous_snd.continuousOn fun _ hx => hx.2
        have hq2 : ContinuousOn (fun x : ℝ × R3 => q_fn x.2) A₁ :=
          hCont_q_sig.comp continuous_snd.continuousOn fun _ hx => hx.2
        have hs1_2 : ContinuousOn (fun x : ℝ × R3 => s1_fn (π₀ x.2)) A₁ :=
          hCont_s1_sig.comp continuous_snd.continuousOn fun _ hx => hx.2
        have hms_2 : ContinuousOn (fun x : ℝ × R3 => ms_sig x.2) A₁ :=
          hCont_ms_sig.comp continuous_snd.continuousOn fun _ hx => hx.2
        have hpbd : ContinuousOn (fun x : ℝ × R3 =>
            (1 - s1_fn (π₀ x.2)) • b_2 + s1_fn (π₀ x.2) • b_3) A₁ :=
          ((continuousOn_const.sub hs1_2).smul continuousOn_const).add
            (hs1_2.smul continuousOn_const)
        have hptg : ContinuousOn (fun x : ℝ × R3 =>
            (1 - ms_sig x.2) • b_1 + ms_sig x.2 •
              ((1 - s1_fn (π₀ x.2)) • b_2 + s1_fn (π₀ x.2) • b_3)) A₁ :=
          ((continuousOn_const.sub hms_2).smul continuousOn_const).add (hms_2.smul hpbd)
        have hc1 : ContinuousOn (fun x : ℝ × R3 => 1 - 3 * x.1) A₁ :=
          continuousOn_const.sub (continuousOn_const.mul continuous_fst.continuousOn)
        have hc2 : ContinuousOn (fun x : ℝ × R3 => 3 * x.1) A₁ :=
          continuousOn_const.mul continuous_fst.continuousOn
        exact hCont_join.comp_continuousOn (((hc1.smul hp2).add (hc2.smul hptg)).prodMk hq2)
      refine hg1.congr ?_
      rintro ⟨u, z⟩ ⟨hu, hz⟩
      have hp_sub := (hSig_prop z hz).1
      unfold sdch_HSimp; dsimp only
      change sdch_joinPt ε₀ (if s_fn (π₀ z) ≤ 1 / 6 then _ else _) = g₁ (u, z)
      by_cases hs16 : s_fn (π₀ z) ≤ 1 / 6
      · obtain ⟨_, hms0, _, _, hpos1⟩ := hHSimp_gt_or_eq16 z hz hs16
        rw [if_pos hs16, if_pos hu.2, hpos1]
        dsimp only [g₁]
        rw [hms0]; simp; rfl
      · rw [if_neg hs16, if_pos hu.2, hp_bdry_form (π₀ z) hp_sub]
        dsimp only [g₁]
        congr 2; congr 1; congr 1; congr 1
        exact h1ms_smul z hz

    have hCont_A2 : ContinuousOn (sdch_HSimp K₀ V_S₀ q₀ H_B ε₀) A₂ := by
      let pqd_fn : ℝ × R3 → R3 × R3 :=
        fun x => Φ_H1 ((3 * x.1 - 1) * lam_sig x.2, x.2)
      let g₂ : ℝ × R3 → R3 := fun x =>
        sdch_joinPt ε₀ ((1 - ms_sig x.2) • b_1 + ms_sig x.2 • (pqd_fn x).1, (pqd_fn x).2)
      have hCont_pqd : ContinuousOn pqd_fn A₂ := by
        have ht : ContinuousOn (fun x : ℝ × R3 => (3 * x.1 - 1) * lam_sig x.2) A₂ :=
          ((continuousOn_const.mul continuous_fst.continuousOn).sub continuousOn_const).mul
            (hCont_lam_sig.comp continuous_snd.continuousOn fun _ hx => hx.2)
        exact hCont_ΦH1.comp (ht.prodMk continuous_snd.continuousOn) fun x hx =>
          ⟨⟨mul_nonneg (by linarith [hx.1.1]) (hlam_Icc x.2 hx.2).1,
            by nlinarith [hx.1.2, (hlam_Icc x.2 hx.2).1, (hlam_Icc x.2 hx.2).2]⟩, hx.2⟩
      have hg2 : ContinuousOn g₂ A₂ := by
        have hms_2 : ContinuousOn (fun x : ℝ × R3 => ms_sig x.2) A₂ :=
          hCont_ms_sig.comp continuous_snd.continuousOn fun _ hx => hx.2
        exact hCont_join.comp_continuousOn
          ((((continuousOn_const.sub hms_2).smul continuousOn_const).add
            (hms_2.smul (continuous_fst.comp_continuousOn hCont_pqd))).prodMk
            (continuous_snd.comp_continuousOn hCont_pqd))
      have hΦH1_zero : ∀ z ∈ Sig_sub,
          Φ_H1 (0, z) = ((1 - s1_fn (π₀ z)) • b_2 + s1_fn (π₀ z) • b_3, q_fn z) := by
        intro z hz
        have hp_sub := (hSig_prop z hz).1
        let p := π₀ z
        obtain ⟨_, ha2_nn, ha3_nn, _, _⟩ := hSuppAlg.1 p (hF_sub hp_sub)
        have hs_pos : 0 < s_fn p := by linarith [(hF_prop p hp_sub).1]
        have hs_def : s_fn p = sdch_alpha K₀ V_S₀ 2 p + sdch_alpha K₀ V_S₀ 3 p := rfl
        have hs1_b := hs1_Icc p hp_sub
        dsimp only [Φ_H1]
        unfold sdch_H1; dsimp only
        by_cases ha3 : sdch_alpha K₀ V_S₀ 3 p ≤ 0
        · have ha3_z : sdch_alpha K₀ V_S₀ 3 p = 0 := le_antisymm ha3 ha3_nn
          have ha2_pos : 0 < sdch_alpha K₀ V_S₀ 2 p := by linarith
          have hs1_z : s1_fn p = 0 := by dsimp only [s1_fn]; rw [ha3_z, zero_div]
          rw [if_pos ha3, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ((hF_prop p hp_sub).2.2.1 ha2_pos).2, hs1_z]
          simp; rfl
        · have ha3_pos : 0 < sdch_alpha K₀ V_S₀ 3 p := lt_of_not_ge ha3
          rw [if_neg ha3, ((hF_prop p hp_sub).2.2.2 ha3_pos).2]
          change (if s1_fn p ≤ 1 / 2 then _ else _) = _
          by_cases hs1 : s1_fn p ≤ 1 / 2
          · have ha2_pos : 0 < sdch_alpha K₀ V_S₀ 2 p := by
              have hmul := (div_le_iff₀ hs_pos).mp hs1
              linarith
            rw [if_pos hs1, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2),
              ((hF_prop p hp_sub).2.2.1 ha2_pos).2]
            norm_num; rfl
          · rw [if_neg hs1, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            norm_num
            congr 1
            refine hSmul2 p hp_sub _ fun hne => ?_
            have hs1_lt1 : s1_fn p < 1 := lt_of_le_of_ne hs1_b.2 (fun heq => hne (by linarith))
            have hlt := (div_lt_one hs_pos).mp hs1_lt1
            linarith
      refine hg2.congr ?_
      rintro ⟨u, z⟩ ⟨hu, hz⟩
      have hp_sub := (hSig_prop z hz).1
      unfold sdch_HSimp; dsimp only
      change sdch_joinPt ε₀ (if s_fn (π₀ z) ≤ 1 / 6 then _ else _) = g₂ (u, z)
      by_cases hs16 : s_fn (π₀ z) ≤ 1 / 6
      · obtain ⟨_, hms0, hlam0, _, hpos1⟩ := hHSimp_gt_or_eq16 z hz hs16
        rw [if_pos hs16]
        have hpqd0 : pqd_fn (u, z) = Φ_H1 (0, z) := by
          dsimp only [pqd_fn]; rw [hlam0, mul_zero]
        by_cases hu13 : u ≤ 1 / 3
        · have heq : u = 1 / 3 := le_antisymm hu13 hu.1
          rw [if_pos hu13, hpos1]
          dsimp only [g₂]
          rw [hms0, hpqd0, hΦH1_zero z hz, heq]; norm_num; rfl
        · rw [if_neg hu13, if_pos hu.2, hpos1]
          dsimp only [g₂]
          rw [hms0, hpqd0, hΦH1_zero z hz]; norm_num; rfl
      · rw [if_neg hs16]
        by_cases hu13 : u ≤ 1 / 3
        · have heq : u = 1 / 3 := le_antisymm hu13 hu.1
          rw [if_pos hu13, hp_bdry_form (π₀ z) hp_sub, h1ms_smul z hz]
          dsimp only [g₂, pqd_fn]
          rw [heq, show (3 * (1 / 3 : ℝ) - 1) * lam_sig z = 0 by ring, hΦH1_zero z hz]
          congr 1; ext1
          · rw [show (1 - 3 * (1 / 3 : ℝ)) = 0 by norm_num,
                show (3 * (1 / 3 : ℝ)) = 1 by norm_num,
                zero_smul, one_smul, zero_add]
          · rfl
        · rw [if_neg hu13, if_pos hu.2, h1ms_smul z hz]

    have hCont_A3 : ContinuousOn (sdch_HSimp K₀ V_S₀ q₀ H_B ε₀) A₃ := by
      let pqm_fn : R3 → R3 × R3 := fun z => Φ_H1 (lam_sig z, z)
      let tsu_fn : ℝ × R3 → ℝ :=
        fun x => (3 * x.1 - 2) * min (1 : ℝ) (max (0 : ℝ) (2 - 3 * s_fn (π₀ x.2)))
      let g₃ : ℝ × R3 → R3 := fun x =>
        sdch_joinPt ε₀ ((1 - ms_sig x.2) • b_1 + ms_sig x.2 • (pqm_fn x.2).1,
          H_B {v} (tsu_fn x, (pqm_fn x.2).2))
      have hCont_pqm : ContinuousOn pqm_fn Sig_sub :=
        hCont_ΦH1.comp (hCont_lam_sig.prodMk continuousOn_id) fun z hz => ⟨hlam_Icc z hz, hz⟩
      have hpqm_in1 : ∀ z ∈ Sig_sub,
          (pqm_fn z).2 ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn {v} :=
        fun z hz => hBlock_mono _ _ hsub_v2 (hΦH1_in2 (lam_sig z, z) ⟨hlam_Icc z hz, hz⟩)
      have hg3 : ContinuousOn g₃ A₃ := by
        have hms_2 : ContinuousOn (fun x : ℝ × R3 => ms_sig x.2) A₃ :=
          hCont_ms_sig.comp continuous_snd.continuousOn fun _ hx => hx.2
        have hpqm_2 : ContinuousOn (fun x : ℝ × R3 => pqm_fn x.2) A₃ :=
          hCont_pqm.comp continuous_snd.continuousOn fun _ hx => hx.2
        have hs_2 : ContinuousOn (fun x : ℝ × R3 => s_fn (π₀ x.2)) A₃ :=
          hCont_s_sig.comp continuous_snd.continuousOn fun _ hx => hx.2
        have htsu : ContinuousOn tsu_fn A₃ :=
          ((continuousOn_const.mul continuous_fst.continuousOn).sub continuousOn_const).mul
            (continuousOn_const.inf
              (continuousOn_const.sup (continuousOn_const.sub (continuousOn_const.mul hs_2))))
        have hHBv : ContinuousOn (fun x : ℝ × R3 => H_B {v} (tsu_fn x, (pqm_fn x.2).2)) A₃ :=
          (hSys {v} hv_mem hv_sub).2.1.comp
            (htsu.prodMk (continuous_snd.comp_continuousOn hpqm_2)) fun x hx => by
              have hm_nn : 0 ≤ min (1 : ℝ) (max (0 : ℝ) (2 - 3 * s_fn (π₀ x.2))) :=
                le_min (by norm_num) (le_max_left 0 _)
              have hm_le1 : min (1 : ℝ) (max (0 : ℝ) (2 - 3 * s_fn (π₀ x.2))) ≤ 1 :=
                min_le_left 1 _
              exact ⟨⟨mul_nonneg (by linarith [hx.1.1]) hm_nn, by nlinarith [hx.1.2]⟩,
                hpqm_in1 x.2 hx.2⟩
        exact hCont_join.comp_continuousOn
          ((((continuousOn_const.sub hms_2).smul continuousOn_const).add
            (hms_2.smul (continuous_fst.comp_continuousOn hpqm_2))).prodMk hHBv)
      have hΦH1_one : ∀ z ∈ Sig_sub, Φ_H1 (1, z) = (P1_fn (π₀ z), Q1_fn (π₀ z)) := by
        intro z hz
        obtain ⟨hp_sub, hq_in2, hq_a3⟩ := hSig_prop z hz
        let p := π₀ z
        obtain ⟨_, ha2_nn, ha3_nn, _, _⟩ := hSuppAlg.1 p (hF_sub hp_sub)
        have hs_pos : 0 < s_fn p := by linarith [(hF_prop p hp_sub).1]
        have hs_def : s_fn p = sdch_alpha K₀ V_S₀ 2 p + sdch_alpha K₀ V_S₀ 3 p := rfl
        have hs1_b := hs1_Icc p hp_sub
        have hnot12 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
        dsimp only [Φ_H1]
        unfold sdch_H1; dsimp only
        by_cases ha3 : sdch_alpha K₀ V_S₀ 3 p ≤ 0
        · have ha3_z : sdch_alpha K₀ V_S₀ 3 p = 0 := le_antisymm ha3 ha3_nn
          have ha2_pos : 0 < sdch_alpha K₀ V_S₀ 2 p := by linarith
          have hs1_z : s1_fn p = 0 := by dsimp only [s1_fn]; rw [ha3_z, zero_div]
          obtain ⟨hsimp2, hpos2⟩ := (hF_prop p hp_sub).2.2.1 ha2_pos
          rw [if_pos ha3, if_neg hnot12, hpos2, hsimp2]
          dsimp only [P1_fn, Q1_fn]
          rw [hs1_z]; norm_num
          rw [((hSys σ₂ hσ₂_mem hσ₂_sub).2.2.2 (q_fn z) hq_in2).2,
              ((hSys σ₂ hσ₂_mem hσ₂_sub).2.2.2 (q₀ σ_top) hq0_in2).2]
          exact ⟨rfl, rfl⟩
        · have ha3_pos : 0 < sdch_alpha K₀ V_S₀ 3 p := lt_of_not_ge ha3
          have hq_eq : q_fn z = q₀ σ_top := hq_a3 ha3_pos
          rw [if_neg ha3, ((hF_prop p hp_sub).2.2.2 ha3_pos).2, hq_eq]
          change (if s1_fn p ≤ 1 / 2 then _ else _) = _
          by_cases hs1 : s1_fn p ≤ 1 / 2
          · have ha2_pos : 0 < sdch_alpha K₀ V_S₀ 2 p := by
              have hmul := (div_le_iff₀ hs_pos).mp hs1
              linarith
            obtain ⟨hsimp2, hpos2⟩ := (hF_prop p hp_sub).2.2.1 ha2_pos
            rw [if_pos hs1, if_neg hnot12, hpos2, hsimp2]
            have hm0 : max (0 : ℝ) (2 * s1_fn p - 1) = 0 := max_eq_left (by linarith)
            have ht_eq : max (0 : ℝ) (1 - 2 * s1_fn p) = 1 - 2 * s1_fn p :=
              max_eq_right (by linarith)
            dsimp only [P1_fn, Q1_fn]
            rw [hm0, ht_eq]; norm_num; exact ⟨rfl, rfl⟩
          · rw [if_neg hs1, if_neg hnot12]
            have hm_eq : max (0 : ℝ) (2 * s1_fn p - 1) = 2 * s1_fn p - 1 :=
              max_eq_right (by linarith)
            have ht0 : max (0 : ℝ) (1 - 2 * s1_fn p) = 0 := max_eq_left (by linarith)
            have h2_smul : (2 - 2 * s1_fn p) • sdch_suppPos K₀ V_S₀ 2 p =
                (2 - 2 * s1_fn p) • b_2 := by
              refine hSmul2 p hp_sub _ fun hne => ?_
              have hs1_lt1 : s1_fn p < 1 := lt_of_le_of_ne hs1_b.2 (fun heq => hne (by linarith))
              have hlt := (div_lt_one hs_pos).mp hs1_lt1
              linarith
            rw [h2_smul]
            dsimp only [P1_fn, Q1_fn]
            rw [hm_eq, ht0, ((hSys σ₂ hσ₂_mem hσ₂_sub).2.2.2 _ hq0_in2).1]
            congr 1; congr 2; ring
      refine hg3.congr ?_
      rintro ⟨u, z⟩ ⟨hu, hz⟩
      obtain ⟨hp_sub, hq_in2, _⟩ := hSig_prop z hz
      have hq_in1 : q_fn z ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn {v} :=
        hBlock_mono _ _ hsub_v2 hq_in2
      have hnot13 : ¬ (u ≤ 1 / 3) := by linarith [hu.1]
      unfold sdch_HSimp; dsimp only
      change sdch_joinPt ε₀ (if s_fn (π₀ z) ≤ 1 / 6 then _ else _) = g₃ (u, z)
      by_cases hs16 : s_fn (π₀ z) ≤ 1 / 6
      · obtain ⟨hs_eq16, hms0, hlam0, hsimp1, hpos1⟩ := hHSimp_gt_or_eq16 z hz hs16
        rw [if_pos hs16, if_neg hnot13]
        have hpqm_q : (pqm_fn z).2 = q_fn z := by
          dsimp only [pqm_fn, Φ_H1]; rw [hlam0]
          have h012 : (0 : ℝ) ≤ 1 / 2 := by norm_num
          unfold sdch_H1; dsimp only
          by_cases h1 : sdch_alpha K₀ V_S₀ 3 (π₀ z) ≤ 0
          · rw [if_pos h1, if_pos h012]
          · rw [if_neg h1]
            by_cases h2 : sdch_alpha K₀ V_S₀ 3 (π₀ z) / sdch_sVal K₀ V_S₀ (π₀ z) ≤ 1 / 2
            · rw [if_pos h2, if_pos h012]
            · rw [if_neg h2, if_pos h012]
        have htsu_eq : tsu_fn (u, z) = 3 * u - 2 := by
          dsimp only [tsu_fn]; rw [hs_eq16]; norm_num
        by_cases hu23 : u ≤ 2 / 3
        · have heq : u = 2 / 3 := le_antisymm hu23 hu.1
          rw [if_pos hu23, hpos1]
          dsimp only [g₃]
          rw [hms0, hpqm_q, htsu_eq, heq]; norm_num
          rw [((hSys {v} hv_mem hv_sub).2.2.2 (q_fn z) hq_in1).1]
        · rw [if_neg hu23, hpos1, hsimp1]
          dsimp only [g₃]
          rw [hms0, hpqm_q, htsu_eq]; simp; rfl
      · rw [if_neg hs16, if_neg hnot13]
        by_cases hu23 : u ≤ 2 / 3
        · have heq : u = 2 / 3 := le_antisymm hu23 hu.1
          rw [if_pos hu23, h1ms_smul z hz]
          dsimp only [g₃, tsu_fn]
          rw [heq]; norm_num
          rw [((hSys {v} hv_mem hv_sub).2.2.2 _ (hpqm_in1 z hz)).1]
        · rw [if_neg hu23]
          by_cases hs23 : 2 / 3 ≤ s_fn (π₀ z)
          · rw [if_pos hs23, hP1Q1_eq (π₀ z) hp_sub]
            have hlam1 : lam_sig z = 1 := min_eq_left (by linarith)
            have hpqm_1 : pqm_fn z = (P1_fn (π₀ z), Q1_fn (π₀ z)) := by
              dsimp only [pqm_fn]; rw [hlam1, hΦH1_one z hz]
            have hms_eq : ms_sig z = 3 * s_fn (π₀ z) - 2 := max_eq_right (by linarith)
            have htsu0 : tsu_fn (u, z) = 0 := by
              dsimp only [tsu_fn]
              rw [max_eq_left (by linarith), min_eq_right (by norm_num), mul_zero]
            have h1_eq := h1ms_smul z hz
            rw [hms_eq, show 1 - (3 * s_fn (π₀ z) - 2) = 3 - 3 * s_fn (π₀ z) by ring] at h1_eq
            dsimp only [g₃]
            rw [hpqm_1, htsu0, ((hSys {v} hv_mem hv_sub).2.2.2 _ (by
              rw [← hpqm_1]; exact hpqm_in1 z hz)).1, hms_eq, h1_eq]
            congr 1; congr 1; congr 2; ring
          · rw [if_neg hs23]
            obtain ⟨_, _, _, ha_sum, _⟩ := hSuppAlg.1 (π₀ z) (hF_sub hp_sub)
            have hs_def : s_fn (π₀ z) =
              sdch_alpha K₀ V_S₀ 2 (π₀ z) + sdch_alpha K₀ V_S₀ 3 (π₀ z) := rfl
            have ha1_pos : 0 < sdch_alpha K₀ V_S₀ 1 (π₀ z) := by linarith
            obtain ⟨hsimp1, hpos1⟩ := (hF_prop (π₀ z) hp_sub).2.1 ha1_pos
            have hms0 : ms_sig z = 0 := max_eq_left (by linarith)
            have hmax_eq : max (0 : ℝ) (2 - 3 * s_fn (π₀ z)) = 2 - 3 * s_fn (π₀ z) :=
              max_eq_right (by linarith)
            rw [hpos1, hsimp1]
            dsimp only [g₃, tsu_fn]
            rw [hms0, hmax_eq]; simp; rfl
    have hCont_H : ContinuousOn (sdch_HSimp K₀ V_S₀ q₀ H_B ε₀) (Set.Icc (0 : ℝ) 1 ×ˢ Sig_sub) := by
      rw [← hSplit3 Sig_sub]
      exact (hCont_A1.union_of_isClosed hCont_A2 hCl_A1 hCl_A2).union_of_isClosed
        hCont_A3 (hCl_A1.union hCl_A2) hCl_A3
    exact ⟨hCont_j, hCont_H⟩

 intro W_core F_core K₀ V_S₀ sideOfSimp Φ_col c r₁' r₂' δ_col η₀ sgn ε₀
   hF_sub hε₀ _hsgn _K₁ _V_S₁ _Φ_bic _π₀ S_eps
   hBlocks hFull hCont_bary hBary_right hBary_left
   hFlag_iff hBlock_card_comp hBlock_mono hBlock_tri_uniq hJoin_fwd hJoin_rev
 let q₀ : Finset (Fin K₀.n) → R3 := fun σ =>
   letI := Classical.propDecidable
   if h : σ ∈ sdVertFinset K₀ ∧ σ ⊆ V_S₀ then
     Classical.choose (hBlocks σ h.1 h.2)
   else 0
 let H_B : Finset (Fin K₀.n) → ℝ × R3 → R3 := fun σ =>
   letI := Classical.propDecidable
   if h : σ ∈ sdVertFinset K₀ ∧ σ ⊆ V_S₀ then
     Classical.choose (Classical.choose_spec (hBlocks σ h.1 h.2))
   else fun x => x.2
 have hSys : sdch_IsBlockContrSys K₀ V_S₀ sideOfSimp sgn q₀ H_B := by
   intro σ hσ_mem hσ_sub
   have h : σ ∈ sdVertFinset K₀ ∧ σ ⊆ V_S₀ := ⟨hσ_mem, hσ_sub⟩
   have hq₀_eq : q₀ σ = Classical.choose (hBlocks σ h.1 h.2) := by
     dsimp only [q₀]; split_ifs; rfl
   have hHB_eq : H_B σ = Classical.choose (Classical.choose_spec (hBlocks σ h.1 h.2)) := by
     dsimp only [H_B]; split_ifs; rfl
   have hspec := Classical.choose_spec (Classical.choose_spec (hBlocks σ h.1 h.2))
   dsimp only
   rw [hq₀_eq, hHB_eq]
   exact hspec
 have hCard : ∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → 1 ≤ σ.card ∧ σ.card ≤ 3 :=
   fun σ h1 h2 => ⟨(hBlock_card_comp σ h1 h2).1, (hBlock_card_comp σ h1 h2).2.1⟩
 obtain ⟨hSuppAlg, hCont_pi0, hCont_alpha⟩ :=
   test_s3 W_core F_core S_eps K₀ V_S₀ ε₀ hF_sub hε₀
     hFull hCont_bary hBary_right hFlag_iff hCard (fun _ hz => ⟨hz.1, hz.2.1⟩)
 obtain ⟨hMaps_j, hMaps_H, hEnd_H⟩ :=
   test_s4 W_core F_core K₀ V_S₀ sideOfSimp Φ_col c r₁' r₂' δ_col η₀ sgn ε₀ q₀ H_B
     hF_sub hε₀ hSys hSuppAlg hFull hBary_right hBary_left hFlag_iff hCard
     hBlock_mono hBlock_tri_uniq hJoin_fwd hJoin_rev
 obtain ⟨hCov_F, hCov_S, hP1, hP2, hP3⟩ :=
   test_s5 W_core F_core K₀ V_S₀ sideOfSimp Φ_col c r₁' r₂' δ_col η₀ sgn ε₀ q₀ H_B
     hF_sub hε₀ hSys hSuppAlg hFull hBary_right hBary_left hFlag_iff
     hBlock_card_comp hBlock_mono hBlock_tri_uniq hJoin_fwd hJoin_rev
 obtain ⟨hMaster_le, hMaster_ge⟩ :=
   test_s6 F_core S_eps K₀ V_S₀ sideOfSimp sgn ε₀ q₀ H_B hε₀ hSys hSuppAlg
     hBlock_mono hCont_pi0 hCont_alpha
 let j_simp := sdch_jSimp K₀ V_S₀ q₀ H_B ε₀
 let H_simp := sdch_HSimp K₀ V_S₀ q₀ H_B ε₀
 have hGlueFin : ∀ {ι α β : Type} [TopologicalSpace α] [TopologicalSpace β] [Finite ι]
     (f : α → β) (A : ι → Set α),
     (∀ i, IsClosed (A i)) → (∀ i, ContinuousOn f (A i)) →
     IsClosed (⋃ i, A i) ∧ ContinuousOn f (⋃ i, A i) := by
   intro ι α β _ _ _ f A hCl hCont
   exact ⟨isClosed_iUnion_of_finite hCl,
     (locallyFinite_of_finite A).continuousOn_iUnion hCl hCont⟩
 have hGlue2 : ∀ {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
     (f : α → β) (A B : Set α),
     IsClosed A ∧ ContinuousOn f A → IsClosed B ∧ ContinuousOn f B →
     IsClosed (A ∪ B) ∧ ContinuousOn f (A ∪ B) := by
   rintro α β _ _ f A B ⟨hClA, hCA⟩ ⟨hClB, hCB⟩
   exact ⟨hClA.union hClB, hCA.union_of_isClosed hCB hClA hClB⟩
 have hPiece1 : ∀ x : ↥(sdch_I1 K₀ V_S₀),
     (IsClosed (sdch_F1 K₀ x.1) ∧ ContinuousOn j_simp (sdch_F1 K₀ x.1)) ∧
     (IsClosed (Set.Icc (0 : ℝ) 1 ×ˢ sdch_Sig1 K₀ V_S₀ sideOfSimp sgn ε₀ x.1) ∧
      ContinuousOn H_simp (Set.Icc (0 : ℝ) 1 ×ˢ sdch_Sig1 K₀ V_S₀ sideOfSimp sgn ε₀ x.1)) := by
   intro x
   obtain ⟨hx_V, hv_mem⟩ := Finset.mem_filter.mp x.2
   have hv_sub : ({x.1} : Finset (Fin K₀.n)) ⊆ V_S₀ := Finset.singleton_subset_iff.mpr hx_V
   obtain ⟨hCF, hCS, hSubF, hSubS, hFp, hSp⟩ := hP1 x.1 x.2
   obtain ⟨hCj, hCH⟩ := hMaster_le x.1 _ _ hv_mem hv_sub hCS.isClosed hSubF hSubS hFp hSp
   exact ⟨⟨hCF.isClosed, hCj⟩, ⟨isClosed_Icc.prod hCS.isClosed, hCH⟩⟩
 have hPiece2Le : ∀ x : ↥(sdch_I2 K₀ V_S₀),
     (IsClosed (sdch_F2Le K₀ V_S₀ x.1.1 x.1.2) ∧
      ContinuousOn j_simp (sdch_F2Le K₀ V_S₀ x.1.1 x.1.2)) ∧
     (IsClosed (Set.Icc (0 : ℝ) 1 ×ˢ sdch_Sig2Le K₀ V_S₀ sideOfSimp sgn ε₀ x.1.1 x.1.2) ∧
      ContinuousOn H_simp
        (Set.Icc (0 : ℝ) 1 ×ˢ sdch_Sig2Le K₀ V_S₀ sideOfSimp sgn ε₀ x.1.1 x.1.2)) := by
   intro x
   obtain ⟨hv_mem, hv_sub, _, _, _, hCF, _, hCS, _, hSubF, _, hSubS, _, hFp, hSp, _, _⟩ :=
     hP2 x.1 x.2
   obtain ⟨hCj, hCH⟩ := hMaster_le x.1.1 _ _ hv_mem hv_sub hCS.isClosed hSubF hSubS hFp hSp
   exact ⟨⟨hCF.isClosed, hCj⟩, ⟨isClosed_Icc.prod hCS.isClosed, hCH⟩⟩
 have hPiece2Ge : ∀ x : ↥(sdch_I2 K₀ V_S₀),
     (IsClosed (sdch_F2Ge K₀ V_S₀ x.1.1 x.1.2) ∧
      ContinuousOn j_simp (sdch_F2Ge K₀ V_S₀ x.1.1 x.1.2)) ∧
     (IsClosed (Set.Icc (0 : ℝ) 1 ×ˢ sdch_Sig2Ge K₀ V_S₀ sideOfSimp sgn ε₀ x.1.1 x.1.2) ∧
      ContinuousOn H_simp
        (Set.Icc (0 : ℝ) 1 ×ˢ sdch_Sig2Ge K₀ V_S₀ sideOfSimp sgn ε₀ x.1.1 x.1.2)) := by
   intro x
   obtain ⟨hv_mem, hv_sub, hσ₂_mem, hσ₂_sub, hsub_v2, _, hCF, _, hCS, _, hSubF, _, hSubS,
     _, _, hFp, hSp⟩ := hP2 x.1 x.2
   obtain ⟨hCj, hCH⟩ := hMaster_ge x.1.1 x.1.2 x.1.2 _ _
     hv_mem hv_sub hσ₂_mem hσ₂_sub hσ₂_mem hσ₂_sub hsub_v2 Finset.Subset.rfl
     hCS.isClosed hSubF hSubS hFp hSp
   exact ⟨⟨hCF.isClosed, hCj⟩, ⟨isClosed_Icc.prod hCS.isClosed, hCH⟩⟩
 have hPiece3Le : ∀ x : ↥(sdch_I3 K₀ V_S₀),
     (IsClosed (sdch_F3Le K₀ V_S₀ x.1.1 x.1.2.1 x.1.2.2) ∧
      ContinuousOn j_simp (sdch_F3Le K₀ V_S₀ x.1.1 x.1.2.1 x.1.2.2)) ∧
     (IsClosed (Set.Icc (0 : ℝ) 1 ×ˢ sdch_Sig3Le K₀ V_S₀ q₀ ε₀ x.1.1 x.1.2.1 x.1.2.2) ∧
      ContinuousOn H_simp
        (Set.Icc (0 : ℝ) 1 ×ˢ sdch_Sig3Le K₀ V_S₀ q₀ ε₀ x.1.1 x.1.2.1 x.1.2.2)) := by
   intro x
   obtain ⟨hv_mem, hv_sub, _, _, _, _, _, _, hCF, _, hCS, _, hSubF, _, hSubS, _,
     hFp, hSp, _, _⟩ := hP3 x.1 x.2
   obtain ⟨hCj, hCH⟩ := hMaster_le x.1.1 _ _ hv_mem hv_sub hCS.isClosed hSubF hSubS hFp hSp
   exact ⟨⟨hCF.isClosed, hCj⟩, ⟨isClosed_Icc.prod hCS.isClosed, hCH⟩⟩
 have hPiece3Ge : ∀ x : ↥(sdch_I3 K₀ V_S₀),
     (IsClosed (sdch_F3Ge K₀ V_S₀ x.1.1 x.1.2.1 x.1.2.2) ∧
      ContinuousOn j_simp (sdch_F3Ge K₀ V_S₀ x.1.1 x.1.2.1 x.1.2.2)) ∧
     (IsClosed (Set.Icc (0 : ℝ) 1 ×ˢ sdch_Sig3Ge K₀ V_S₀ q₀ ε₀ x.1.1 x.1.2.1 x.1.2.2) ∧
      ContinuousOn H_simp
        (Set.Icc (0 : ℝ) 1 ×ˢ sdch_Sig3Ge K₀ V_S₀ q₀ ε₀ x.1.1 x.1.2.1 x.1.2.2)) := by
   intro x
   obtain ⟨hv_mem, hv_sub, hσ₂_mem, hσ₂_sub, hσ₃_mem, hσ₃_sub, hsub_v2, hsub_23,
     _, hCF, _, hCS, _, hSubF, _, hSubS, _, _, hFp, hSp⟩ := hP3 x.1 x.2
   obtain ⟨hCj, hCH⟩ := hMaster_ge x.1.1 x.1.2.1 x.1.2.2 _ _
     hv_mem hv_sub hσ₂_mem hσ₂_sub hσ₃_mem hσ₃_sub hsub_v2 hsub_23
     hCS.isClosed hSubF hSubS hFp hSp
   exact ⟨⟨hCF.isClosed, hCj⟩, ⟨isClosed_Icc.prod hCS.isClosed, hCH⟩⟩
 have hCont_j : ContinuousOn j_simp F_core := by
   rw [hCov_F]
   exact (hGlue2 j_simp _ _
     (hGlue2 j_simp _ _
       (hGlue2 j_simp _ _
         (hGlue2 j_simp _ _
           (hGlueFin j_simp _ (fun x => (hPiece1 x).1.1) (fun x => (hPiece1 x).1.2))
           (hGlueFin j_simp _ (fun x => (hPiece2Le x).1.1) (fun x => (hPiece2Le x).1.2)))
         (hGlueFin j_simp _ (fun x => (hPiece2Ge x).1.1) (fun x => (hPiece2Ge x).1.2)))
       (hGlueFin j_simp _ (fun x => (hPiece3Le x).1.1) (fun x => (hPiece3Le x).1.2)))
     (hGlueFin j_simp _ (fun x => (hPiece3Ge x).1.1) (fun x => (hPiece3Ge x).1.2))).2
 have hCont_H : ContinuousOn H_simp (Set.Icc (0 : ℝ) 1 ×ˢ S_eps) := by
   dsimp only [S_eps, _Φ_bic]
   rw [hCov_S]
   simp only [Set.prod_union, Set.prod_iUnion]
   exact (hGlue2 H_simp _ _
     (hGlue2 H_simp _ _
       (hGlue2 H_simp _ _
         (hGlue2 H_simp _ _
           (hGlueFin H_simp _ (fun x => (hPiece1 x).2.1) (fun x => (hPiece1 x).2.2))
           (hGlueFin H_simp _ (fun x => (hPiece2Le x).2.1) (fun x => (hPiece2Le x).2.2)))
         (hGlueFin H_simp _ (fun x => (hPiece2Ge x).2.1) (fun x => (hPiece2Ge x).2.2)))
       (hGlueFin H_simp _ (fun x => (hPiece3Le x).2.1) (fun x => (hPiece3Le x).2.2)))
     (hGlueFin H_simp _ (fun x => (hPiece3Ge x).2.1) (fun x => (hPiece3Ge x).2.2))).2
 exact ⟨j_simp, H_simp, hCont_j, hMaps_j, hCont_H, hMaps_H, hEnd_H⟩


theorem csus_dual_cell_section_and_fiber_homotopy : ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (K_fcore : List AnnTri3) (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cells_core cells_MK : List PolyCell3) (S : List AnnTri3),
      IsCompact V_out →
      IsOpen O_sub →
      ContinuousOn Φ_col (V_out \ O_sub) →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      (sgn = 1 ∨ sgn = -1) →
      {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} ⊆
        compCoreShell V_out O_sub Φ_col r₁ r₂ →
      csus_IsDerivedCoreBase V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
        R_box η₀ cells_βin cells_βout K₀ V_S₀ K_fcore sideOfSimp →
      csus_IsBlendProps V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ K
        K₀ V_S₀ sideOfSimp cells_core cells_MK →
      csus_IsLevelSheetSpec V_out O_sub β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ sgn
        cells_βin cells_βout K K₀ V_S₀ sideOfSimp S →
      (let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
       let π₀ := csus_pi0Fn K₀ V_S₀
       ∃ (j_sgn : R3 → R3) (H_sec : ℝ × R3 → R3),
         IsPreconnected (annSurfCarrier S) ∧
         ContinuousOn j_sgn F_core ∧
         Set.MapsTo j_sgn F_core (annSurfCarrier S) ∧
         ContinuousOn H_sec (Set.Icc (0 : ℝ) 1 ×ˢ annSurfCarrier S) ∧
         (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ annSurfCarrier S, H_sec (u, y) ∈ annSurfCarrier S) ∧
         (∀ y ∈ annSurfCarrier S, H_sec (0, y) = y ∧ H_sec (1, y) = j_sgn (π₀ y))) :=
by
  intro V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn
    cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK S
    hComp_V hOpen_Osub hCont_Φcol hMaps_Φcol hc hδ_pos hδ_le
    hr₁_lo hr₁_r₁' hr₁'_hi hr₂'_lo hr₂'_r₂ hr₂_hi hsgn hFcore_sub
    hBase hBlend hSpec
  dsimp only
  let W_core : Set R3 := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core : Set R3 :=
    {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let Ψ_K : R3 → ℝ := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let Φ_bic : R3 → ℝ := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
  let π₀ : R3 → R3 := csus_pi0Fn K₀ V_S₀
  let ρ_out : R3 → R3 := csus_rhoOutFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let ε₀ : ℝ := η₀ / 3
  let S_eps : Set R3 := {z : R3 | z ∈ W_core ∧ csus_f2 K₀ V_S₀ z = ε₀ ∧ 0 < sgn * Φ_bic z}

  have hComp_Wcore : IsCompact W_core := by
    have hComp_W : IsCompact (V_out \ O_sub) := hComp_V.diff hOpen_Osub
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_dist : Continuous plTorusDist := by
      unfold plTorusDist
      exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
        (hCont_coord 2).abs)
    have hCont_g : ContinuousOn (fun y : R3 => plTorusDist (Φ_col y)) (V_out \ O_sub) :=
      hCont_dist.comp_continuousOn hCont_Φcol
    have hClosed_inter : IsClosed
        ((V_out \ O_sub) ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Icc r₁ r₂) :=
      hCont_g.preimage_isClosed_of_isClosed hComp_W.isClosed isClosed_Icc
    have hEq : W_core =
        (V_out \ O_sub) ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Icc r₁ r₂ := by
      ext y
      simp only [W_core, compCoreShell, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_Icc]
    rw [hEq]
    exact IsCompact.of_isClosed_subset hComp_W hClosed_inter Set.inter_subset_left

  rcases hBase with ⟨_, _, hη₀_pos, hη₀_le, _, _, _, _, _, hPreconn_Fcore, _, _, _,
    hK0_ne, _, hK0_det, _, _, _, _, hK1_det, hK1_inj, hK1_img,
    _, _, _, hK1_full, hSide_pm, hSide_mono, hTri_unique, _,
    hVS1_col, hOut_col, hTet_all, _, hBlocks, _⟩

  rcases hBlend with ⟨_, hCont_f2, _, hf2_bounds, _, hPsi_zero, _, hBic_abs, _,
    _, _, hCont_pi0, hMaps_pi0, _, hCont_rho, hMaps_rho, _, hRay_pos, hRay_neg, _⟩

  rcases hSpec with ⟨_, hCarr_S, _⟩

  have hBlock_ne : ∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ →
      (csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ).Nonempty := by
    intro σ hσ hσ_sub
    obtain ⟨q₀, _, hq₀, _⟩ := hBlocks σ hσ hσ_sub sgn hsgn
    exact ⟨q₀, hq₀⟩

  obtain ⟨⟨_, hCont_bary, hBary_right, hBary_left⟩, hFlag_iff,
      ⟨hBlock_card_comp, hBlock_mono, hBlock_tri_uniq⟩, hJoin_fwd, hJoin_rev⟩ :=
    csus_sd1_bary_homeo_and_join_rays W_core F_core K₀ V_S₀ sideOfSimp Φ_col
      c r₁' r₂' δ_col η₀ sgn hComp_Wcore hFcore_sub hsgn hK0_ne hK0_det
      hK1_inj hK1_img hK1_full hSide_pm hSide_mono hTri_unique hBlock_ne
      (fun y hy => (hf2_bounds y hy).2.1)

  have hTet_sub : ∀ t₁ ∈ (sdCombMan K₀).tets,
      let T : Tet3 :=
        ((sdCombMan K₀).pos t₁.1, (sdCombMan K₀).pos t₁.2.1,
         (sdCombMan K₀).pos t₁.2.2.1, (sdCombMan K₀).pos t₁.2.2.2)
      (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (polyCellSet (tetCell T))) ∧
      (∃ g_r : R3 →ᵃ[ℝ] ℝ,
        Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r (polyCellSet (tetCell T))) ∧
      (∃ g_th : R3 →ᵃ[ℝ] ℝ,
        Set.EqOn (csus_theta Φ_col r₁' r₂' δ_col) g_th (polyCellSet (tetCell T)) ∧
        ∀ y₁ ∈ polyCellSet (tetCell T), ∀ y₂ ∈ polyCellSet (tetCell T),
          |g_th y₁ - g_th y₂| ≤ 1 / 5) ∧
      ((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 ≤ 0) ∨
       (∀ y ∈ polyCellSet (tetCell T), 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 0 ≤ 1) ∨
       (∀ y ∈ polyCellSet (tetCell T), 1 ≤ (Φ_col y) 0)) ∧
      (∀ r_cut ∈ ([r₁, r₁', csus_rA r₁' δ_col, csus_rB r₁' δ_col,
                   csus_rC r₂' δ_col, csus_rD r₂' δ_col, r₂', r₂] : List ℝ),
        (∀ y ∈ polyCellSet (tetCell T), plTorusDist (Φ_col y) ≤ r_cut) ∨
        (∀ y ∈ polyCellSet (tetCell T), r_cut ≤ plTorusDist (Φ_col y))) := by
    intro t₁ ht₁
    rcases hTet_all t₁ ht₁ with ⟨hA, hgr, hgth, hx0, _, hrcut, _, _⟩
    exact ⟨hA, hgr, hgth, hx0, hrcut⟩

  obtain ⟨inv_ε, hCont_rho_Seps, hMaps_rho_Seps, hCont_inv, hMaps_inv, _, hRight_inv⟩ :=
    csus_eps0_star_ray_homeo V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ sgn K K₀ V_S₀
      sideOfSimp S hMaps_Φcol hc hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_hi hr₂'_lo hr₂'_r₂ hr₂_hi
      hsgn hη₀_pos hη₀_le hFcore_sub hK1_img hBary_right hBary_left hJoin_fwd hJoin_rev
      hK1_det hK1_full hVS1_col hOut_col hTet_sub hCont_f2 hf2_bounds hPsi_zero hBic_abs
      hCont_pi0 hCont_rho hMaps_rho hRay_pos hRay_neg hCarr_S

  have hε₀_Ioo : ε₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [ε₀]
    exact ⟨by linarith, by linarith⟩

  obtain ⟨j_simp, H_simp, hCont_jsimp, hMaps_jsimp, hCont_Hsimp, hMaps_Hsimp, hEnd_Hsimp⟩ :=
    csus_simplicial_dual_cell_homotopy W_core F_core K₀ V_S₀ sideOfSimp Φ_col
      c r₁' r₂' δ_col η₀ sgn ε₀ hFcore_sub hε₀_Ioo hsgn
      (fun σ hσ hσ_sub => hBlocks σ hσ hσ_sub sgn hsgn)
      hK1_full hCont_bary hBary_right hBary_left hFlag_iff
      hBlock_card_comp hBlock_mono hBlock_tri_uniq
      (fun p q σ hp hσ hσ_sub hsupp hq => by
        obtain ⟨hz_W, hbary_z, hf2_z, hpi0_z, _, hsgn_bic, _⟩ :=
          hJoin_fwd p q σ ε₀ hp hσ hσ_sub hsupp hq hε₀_Ioo
        exact ⟨hz_W, hbary_z, hf2_z, hpi0_z, hsgn_bic⟩)
      (fun z hz hf2_z hsgn_bic => by
        have hrev := hJoin_rev z hz (by rw [hf2_z]; exact hε₀_Ioo) hsgn_bic
        dsimp only at hrev ⊢
        rwa [hf2_z] at hrev)

  let j_sgn : R3 → R3 := fun p => ρ_out (j_simp p)
  let H_sec : ℝ × R3 → R3 := fun x => ρ_out (H_simp (x.1, inv_ε x.2))

  have hCont_jsgn : ContinuousOn j_sgn F_core :=
    hCont_rho_Seps.comp hCont_jsimp hMaps_jsimp

  have hMaps_jsgn : Set.MapsTo j_sgn F_core (annSurfCarrier S) :=
    hMaps_rho_Seps.comp hMaps_jsimp

  have hCont_gin : ContinuousOn (fun x : ℝ × R3 => (x.1, inv_ε x.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ annSurfCarrier S) :=
    continuous_fst.continuousOn.prodMk (hCont_inv.comp continuous_snd.continuousOn (fun _ hx => hx.2))

  have hMaps_gin : Set.MapsTo (fun x : ℝ × R3 => (x.1, inv_ε x.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ annSurfCarrier S) (Set.Icc (0 : ℝ) 1 ×ˢ S_eps) :=
    fun _ hx => ⟨hx.1, hMaps_inv hx.2⟩

  have hCont_Hsec : ContinuousOn H_sec (Set.Icc (0 : ℝ) 1 ×ˢ annSurfCarrier S) :=
    hCont_rho_Seps.comp (hCont_Hsimp.comp hCont_gin hMaps_gin)
      (fun _ hx => hMaps_Hsimp _ hx.1 _ (hMaps_inv hx.2))

  have hMaps_Hsec : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ annSurfCarrier S,
      H_sec (u, y) ∈ annSurfCarrier S :=
    fun u hu y hy => hMaps_rho_Seps (hMaps_Hsimp u hu (inv_ε y) (hMaps_inv hy))

  have hEnd_Hsec : ∀ y ∈ annSurfCarrier S, H_sec (0, y) = y ∧ H_sec (1, y) = j_sgn (π₀ y) := by
    intro y hy
    have hz_mem : inv_ε y ∈ S_eps := hMaps_inv hy
    obtain ⟨hH0, hH1⟩ := hEnd_Hsimp (inv_ε y) hz_mem
    obtain ⟨hρ_inv, hπ_inv⟩ := hRight_inv y hy
    refine ⟨?_, ?_⟩
    · dsimp only [H_sec, ρ_out]
      rw [hH0, hρ_inv]
    · dsimp only [H_sec, j_sgn, π₀]
      rw [hH1, hπ_inv]

  have hPreconn_S : IsPreconnected (annSurfCarrier S) := by
    by_cases hS_ne : (annSurfCarrier S).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hS_ne
      have hpi0_in_F : ∀ y ∈ annSurfCarrier S, π₀ y ∈ F_core := by
        intro y hy
        have hy_spec : y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * (1 / 2) := by
          rwa [hCarr_S] at hy
        have hPsi_eq : Ψ_K y = 1 / 2 := by
          have habs : |Φ_bic y| = Ψ_K y := hBic_abs y hy_spec.1 hy_spec.2.1
          rw [hy_spec.2.2] at habs
          rcases hsgn with rfl | rfl
          · norm_num at habs; exact habs.symm
          · norm_num at habs; exact habs.symm
        exact hMaps_pi0 ⟨hy_spec.1, le_of_eq hPsi_eq⟩
      let A₀ : Set R3 := j_sgn '' F_core
      have hPre_A0 : IsPreconnected A₀ := hPreconn_Fcore.image j_sgn hCont_jsgn
      let P : ↥(annSurfCarrier S) → Set R3 :=
        fun y => (fun u : ℝ => H_sec (u, y.1)) '' Set.Icc (0 : ℝ) 1
      have hPre_fam : ∀ y : ↥(annSurfCarrier S), IsPreconnected (A₀ ∪ P y) := by
        intro y
        have hCont_γ : ContinuousOn (fun u : ℝ => H_sec (u, y.1)) (Set.Icc (0 : ℝ) 1) :=
          hCont_Hsec.comp (continuous_id.continuousOn.prodMk continuous_const.continuousOn)
            (fun u hu => ⟨hu, y.2⟩)
        have hPre_Py : IsPreconnected (P y) := isPreconnected_Icc.image _ hCont_γ
        exact hPre_A0.union (j_sgn (π₀ y.1))
          ⟨π₀ y.1, hpi0_in_F y.1 y.2, rfl⟩
          ⟨1, ⟨by norm_num, by norm_num⟩, (hEnd_Hsec y.1 y.2).2⟩
          hPre_Py
      have hInter_ne : (⋂ y : ↥(annSurfCarrier S), (A₀ ∪ P y)).Nonempty :=
        ⟨j_sgn (π₀ y₀), Set.mem_iInter.mpr fun _ => Or.inl ⟨π₀ y₀, hpi0_in_F y₀ hy₀, rfl⟩⟩
      have hEq_union : (⋃ y : ↥(annSurfCarrier S), (A₀ ∪ P y)) = annSurfCarrier S := by
        ext z
        simp only [Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨y, hzA | ⟨u, hu, rfl⟩⟩
          · rcases hzA with ⟨p, hp, rfl⟩
            exact hMaps_jsgn hp
          · exact hMaps_Hsec u hu y.1 y.2
        · intro hz
          exact ⟨⟨z, hz⟩, Or.inr ⟨0, ⟨by norm_num, by norm_num⟩, (hEnd_Hsec z hz).1⟩⟩
      rw [← hEq_union]
      exact isPreconnected_iUnion hInter_ne hPre_fam
    · rw [Set.not_nonempty_iff_eq_empty.mp hS_ne]
      exact isPreconnected_empty

  exact ⟨j_sgn, H_sec, hPreconn_S, hCont_jsgn, hMaps_jsgn, hCont_Hsec, hMaps_Hsec, hEnd_Hsec⟩


theorem csus_bdry_edges_split_affine_cover_and_outer_ccw : ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (K_fcore : List AnnTri3) (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cells_core cells_MK : List PolyCell3) (S : List AnnTri3),
      IsCompact V_out →
      IsOpen O_sub →
      ContinuousOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      ContinuousOn β_in (plTorusShell (1 / 4) (5 / 16)) →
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
      (sgn = 1 ∨ sgn = -1) →
      csus_IsDerivedCoreBase V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
        R_box η₀ cells_βin cells_βout K₀ V_S₀ K_fcore sideOfSimp →
      csus_IsBlendProps V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ K
        K₀ V_S₀ sideOfSimp cells_core cells_MK →
      csus_IsLevelSheetSpec V_out O_sub β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ sgn
        cells_βin cells_βout K K₀ V_S₀ sideOfSimp S →
      (let c_s := c + sgn * η₀
       ∃ E_in E_out : List (R3 × R3),
         (∀ e : R3 × R3, e ∈ E_in ↔ e ∈ annBdryEdges S ∧ Φ_col e.1 ∈ planarFrameBdry c_s r₁) ∧
         E_in ≠ [] ∧
         E_out ≠ [] ∧
         E_in.Nodup ∧
         E_out.Nodup ∧
         (annBdryEdges S).Perm (E_in ++ E_out) ∧
         (∀ v : R3, (∃ e ∈ E_in, v = e.1 ∨ v = e.2) → ∀ e' ∈ E_out, v ≠ e'.1 ∧ v ≠ e'.2) ∧
         (∀ e ∈ E_in,
           e.1 ≠ e.2 ∧
           Φ_col e.1 ∈ planarFrameBdry c_s r₁ ∧
           Φ_col e.2 ∈ planarFrameBdry c_s r₁ ∧
           β_in '' segment ℝ (Φ_col e.1) (Φ_col e.2) = segment ℝ e.1 e.2 ∧
           (((Φ_col e.1) 0 - 2 ≤ (Φ_col e.1) 2 ∧ (Φ_col e.2) 0 - 2 ≤ (Φ_col e.2) 2) ∨
            ((Φ_col e.1) 2 ≤ (Φ_col e.1) 0 - 2 ∧ (Φ_col e.2) 2 ≤ (Φ_col e.2) 0 - 2)) ∧
           (((Φ_col e.1) 0 - 2 ≤ -((Φ_col e.1) 2) ∧ (Φ_col e.2) 0 - 2 ≤ -((Φ_col e.2) 2)) ∨
            (-((Φ_col e.1) 2) ≤ (Φ_col e.1) 0 - 2 ∧ -((Φ_col e.2) 2) ≤ (Φ_col e.2) 0 - 2)) ∧
           (∀ H ∈ cells_βin, ∀ h ∈ H,
             (∀ v ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), inner ℝ h.1 v ≤ h.2) ∨
             (∀ v ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), h.2 ≤ inner ℝ h.1 v))) ∧
         planarFrameBdry c_s r₁ = (⋃ e ∈ E_in, segment ℝ (Φ_col e.1) (Φ_col e.2)) ∧
         (∀ e₁ ∈ E_in, ∀ e₂ ∈ E_in, e₁ ≠ e₂ →
           Disjoint (openSegment ℝ (Φ_col e₁.1) (Φ_col e₁.2)) (segment ℝ (Φ_col e₂.1) (Φ_col e₂.2))) ∧
         (∀ e ∈ E_out,
           e.1 ≠ e.2 ∧
           Φ_col e.1 ∈ planarFrameBdry c_s r₂ ∧
           Φ_col e.2 ∈ planarFrameBdry c_s r₂ ∧
           β_out '' segment ℝ (Φ_col e.1) (Φ_col e.2) = segment ℝ e.1 e.2 ∧
           (0 < ((Φ_col e.1) 0 - 2) * (Φ_col e.2) 2 - (Φ_col e.1) 2 * ((Φ_col e.2) 0 - 2)) ∧
           (((Φ_col e.1) 0 - 2 ≤ (Φ_col e.1) 2 ∧ (Φ_col e.2) 0 - 2 ≤ (Φ_col e.2) 2) ∨
            ((Φ_col e.1) 2 ≤ (Φ_col e.1) 0 - 2 ∧ (Φ_col e.2) 2 ≤ (Φ_col e.2) 0 - 2)) ∧
           (((Φ_col e.1) 0 - 2 ≤ -((Φ_col e.1) 2) ∧ (Φ_col e.2) 0 - 2 ≤ -((Φ_col e.2) 2)) ∨
            (-((Φ_col e.1) 2) ≤ (Φ_col e.1) 0 - 2 ∧ -((Φ_col e.2) 2) ≤ (Φ_col e.2) 0 - 2)) ∧
           (∀ H ∈ cells_βout, ∀ h ∈ H,
             (∀ u ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), inner ℝ h.1 u ≤ h.2) ∨
             (∀ u ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), h.2 ≤ inner ℝ h.1 u))) ∧
         planarFrameBdry c_s r₂ = (⋃ e ∈ E_out, segment ℝ (Φ_col e.1) (Φ_col e.2)) ∧
         (∀ e₁ ∈ E_out, ∀ e₂ ∈ E_out, e₁ ≠ e₂ →
           Disjoint (openSegment ℝ (Φ_col e₁.1) (Φ_col e₁.2)) (segment ℝ (Φ_col e₂.1) (Φ_col e₂.2)))) :=
by
  classical
  intro V_out O_sub σ_ori β_out β_in Φ_col
    c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn cells_βin cells_βout
    K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK S
    _hComp_V _hOpen_Osub
    _hCont_βout _hInj_βout _hMaps_βout
    _hCont_βin _hInj_βin _hMaps_βin
    _hCont_Φcol _hMaps_Φcol hInv_βout hInv_βin
    _hc_Ioo hδ_pos hδ_le
    hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hsgn hBase hBlend hSpec
  dsimp only

  let c_s : ℝ := c + sgn * η₀
  let W_core : Set R3 := compCoreShell V_out O_sub Φ_col r₁ r₂

  obtain ⟨_, _, _, _, hc_s_fn,
      hPart_βin, hAff_βin, hPart_βout, hAff_βout,
      _, _, _, _,
      _, _, _, _, _,
      _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _,
      hColInv_Wcore, _, _⟩ := id hBase

  obtain ⟨_, _, _, _, _, _, _, _, hFlat_blend, _⟩ := id hBlend

  obtain ⟨hOri_S, hCarr_S, _, hBdryCarr_S, _, _, _, hTriZone_S, hBdryEdges_S⟩ := id hSpec

  have hc_s : c_s ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) := hc_s_fn sgn hsgn
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  have hr₁_r₂ : r₁ < r₂ := by linarith
  have hr₁_le_rB : r₁ ≤ csus_rB r₁' δ_col := by
    dsimp [csus_rB]
    linarith
  have hrC_le_r₂ : csus_rC r₂' δ_col ≤ r₂ := by
    dsimp [csus_rC]
    linarith
  have hrD_lt_r₂ : csus_rD r₂' δ_col < r₂ := by
    dsimp [csus_rD]
    linarith

  have hc_s_abs : |c_s| < 1 / 64 := abs_lt.mpr hc_s

  have hFrameEq : ∀ r_a r_b : ℝ, 1 / 4 ≤ r_a → r_a ≤ r_b → r_b ≤ 1 / 2 →
      {u : R3 | u ∈ plTorusShell r_a r_b ∧ 0 ≤ u 0 ∧ u 1 = c_s} = planarFrame c_s r_a r_b ∧
      ∀ u ∈ planarFrame c_s r_a r_b, plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
    intro r_a r_b _ _ hrb
    have hDistOnFrame : ∀ u ∈ planarFrame c_s r_a r_b,
        0 ≤ u 0 ∧ plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
      rintro u ⟨_, hhi, hu1⟩
      have hx_abs : |u 0 - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) (le_trans hhi hrb)
      have hu0_lo : 3 / 2 ≤ u 0 := by linarith [(abs_le.mp hx_abs).1]
      have hu1_abs : |u 1| < 1 / 64 := hu1 ▸ hc_s_abs
      have hmax01 : max (|u 0|) (|u 1|) = u 0 := by
        rw [abs_of_nonneg (by linarith)]
        exact max_eq_left (by linarith)
      refine ⟨by linarith, ?_⟩
      unfold plTorusDist
      rw [hmax01]
    refine ⟨Set.Subset.antisymm ?_ ?_, fun u hu => (hDistOnFrame u hu).2⟩
    · rintro u ⟨⟨hd_lo, hd_hi⟩, hu0, hu1⟩
      have hm_abs : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 :=
        le_trans (le_max_left _ _) (le_trans hd_hi hrb)
      have hm_lo : 3 / 2 ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp hm_abs).1]
      have hu1_abs : |u 1| < 1 / 64 := hu1 ▸ hc_s_abs
      have hu0_big : 3 / 2 ≤ |u 0| := by
        rcases le_max_iff.mp hm_lo with h0 | h1
        · exact h0
        · linarith
      have hmax01 : max (|u 0|) (|u 1|) = u 0 := by
        rw [max_eq_left (by linarith), abs_of_nonneg hu0]
      have hd_eq : plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
        unfold plTorusDist
        rw [hmax01]
      exact ⟨hd_eq ▸ hd_lo, hd_eq ▸ hd_hi, hu1⟩
    · intro u hu
      obtain ⟨hu0, hd_eq⟩ := hDistOnFrame u hu
      exact ⟨⟨hd_eq.symm ▸ hu.1, hd_eq.symm ▸ hu.2.1⟩, hu0, hu.2.2⟩

  have hBdryEq : ∀ r : ℝ, 1 / 4 ≤ r → r ≤ 1 / 2 →
      {u : R3 | u ∈ plTorusBdry r ∧ 0 ≤ u 0 ∧ u 1 = c_s} = planarFrameBdry c_s r := by
    intro r hr_lo hr_hi
    have hF := (hFrameEq r r hr_lo le_rfl hr_hi).1
    refine Set.Subset.antisymm ?_ ?_
    · rintro u ⟨hd, hu0, hu1⟩
      have hfr : u ∈ planarFrame c_s r r := by
        rw [← hF]
        exact ⟨⟨le_of_eq hd.symm, le_of_eq hd⟩, hu0, hu1⟩
      exact ⟨le_antisymm hfr.2.1 hfr.1, hfr.2.2⟩
    · rintro u ⟨hm, hu1⟩
      have hsh : u ∈ {w : R3 | w ∈ plTorusShell r r ∧ 0 ≤ w 0 ∧ w 1 = c_s} := by
        rw [hF]
        exact ⟨le_of_eq hm.symm, le_of_eq hm, hu1⟩
      exact ⟨le_antisymm hsh.1.2 hsh.1.1, hsh.2.1, hsh.2.2⟩

  have hBdryEq_r1 :
      {v : R3 | v ∈ plTorusBdry r₁ ∧ 0 ≤ v 0 ∧ v 1 = c_s} = planarFrameBdry c_s r₁ :=
    hBdryEq r₁ (by linarith) (by linarith)

  have hBdryEq_r2 :
      {u : R3 | u ∈ plTorusBdry r₂ ∧ 0 ≤ u 0 ∧ u 1 = c_s} = planarFrameBdry c_s r₂ :=
    hBdryEq r₂ (by linarith) (by linarith)

  have hCoreFrameEq :
      {u : R3 | u ∈ plTorusShell r₁ r₂ ∧ 0 ≤ u 0 ∧ u 1 = c_s} = planarFrame c_s r₁ r₂ :=
    (hFrameEq r₁ r₂ (by linarith) (le_of_lt hr₁_r₂) (by linarith)).1

  have hBdry1_shell : ∀ v ∈ planarFrameBdry c_s r₁,
      v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v = r₁ := by
    rintro v ⟨hmax, hv1⟩
    have hInF := hFrameEq (1 / 4) (5 / 16) (by norm_num) (by norm_num) (by norm_num)
    have hvF : v ∈ planarFrame c_s (1 / 4) (5 / 16) :=
      ⟨by rw [hmax]; linarith, by rw [hmax]; linarith, hv1⟩
    have hvS : v ∈ {u : R3 | u ∈ plTorusShell (1 / 4) (5 / 16) ∧ 0 ≤ u 0 ∧ u 1 = c_s} := by
      rwa [hInF.1]
    exact ⟨hvS.1, (hInF.2 v hvF).trans hmax⟩

  have hBdry2_shell : ∀ u ∈ planarFrameBdry c_s r₂,
      u ∈ plTorusShell (7 / 16) (1 / 2) ∧ plTorusDist u = r₂ := by
    rintro u ⟨hmax, hu1⟩
    have hOutF := hFrameEq (7 / 16) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have huF : u ∈ planarFrame c_s (7 / 16) (1 / 2) :=
      ⟨by rw [hmax]; linarith, by rw [hmax]; linarith, hu1⟩
    have huS : u ∈ {w : R3 | w ∈ plTorusShell (7 / 16) (1 / 2) ∧ 0 ≤ w 0 ∧ w 1 = c_s} := by
      rwa [hOutF.1]
    exact ⟨huS.1, (hOutF.2 u huF).trans hmax⟩

  have hDisj_bdry12 : ∀ u : R3,
      u ∈ planarFrameBdry c_s r₁ → u ∈ planarFrameBdry c_s r₂ → False := by
    rintro u ⟨hm1, _⟩ ⟨hm2, _⟩
    linarith

  let p_in : R3 × R3 → Bool := fun e => decide (Φ_col e.1 ∈ planarFrameBdry c_s r₁)
  let E_in : List (R3 × R3) := (annBdryEdges S).filter p_in
  let E_out : List (R3 × R3) := (annBdryEdges S).filter (fun e => !p_in e)

  have hEin_iff : ∀ e : R3 × R3,
      e ∈ E_in ↔ e ∈ annBdryEdges S ∧ Φ_col e.1 ∈ planarFrameBdry c_s r₁ := by
    intro e
    simp [E_in, p_in]

  have hEout_iff : ∀ e : R3 × R3,
      e ∈ E_out ↔ e ∈ annBdryEdges S ∧ Φ_col e.1 ∉ planarFrameBdry c_s r₁ := by
    intro e
    simp [E_out, p_in]

  have hBdry_nd : (annBdryEdges S).Nodup := by
    unfold annBdryEdges
    exact hOri_S.2.1.filter _

  have hEin_nd : E_in.Nodup := hBdry_nd.filter _
  have hEout_nd : E_out.Nodup := hBdry_nd.filter _
  have hPerm_S : (annBdryEdges S).Perm (E_in ++ E_out) :=
    (List.filter_append_perm p_in (annBdryEdges S)).symm

  have hEin_branch : ∀ e ∈ E_in,
      Φ_col e.1 ∈ planarFrameBdry c_s r₁ ∧ Φ_col e.2 ∈ planarFrameBdry c_s r₁ ∧
      (((Φ_col e.1) 0 - 2 ≤ (Φ_col e.1) 2 ∧ (Φ_col e.2) 0 - 2 ≤ (Φ_col e.2) 2) ∨
       ((Φ_col e.1) 2 ≤ (Φ_col e.1) 0 - 2 ∧ (Φ_col e.2) 2 ≤ (Φ_col e.2) 0 - 2)) ∧
      (((Φ_col e.1) 0 - 2 ≤ -((Φ_col e.1) 2) ∧ (Φ_col e.2) 0 - 2 ≤ -((Φ_col e.2) 2)) ∨
       (-((Φ_col e.1) 2) ≤ (Φ_col e.1) 0 - 2 ∧ -((Φ_col e.2) 2) ≤ (Φ_col e.2) 0 - 2)) ∧
      ∀ H ∈ cells_βin, ∀ h ∈ H,
        (∀ v ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), inner ℝ h.1 v ≤ h.2) ∨
        (∀ v ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), h.2 ≤ inner ℝ h.1 v) := by
    intro e he
    obtain ⟨he_bdry, he1_r1⟩ := (hEin_iff e).mp he
    rcases hBdryEdges_S e he_bdry with hIn | hOut
    · exact hIn
    · exact False.elim (hDisj_bdry12 (Φ_col e.1) he1_r1 hOut.1)

  have hEout_branch : ∀ e ∈ E_out,
      Φ_col e.1 ∈ planarFrameBdry c_s r₂ ∧ Φ_col e.2 ∈ planarFrameBdry c_s r₂ ∧
      (((Φ_col e.1) 0 - 2 ≤ (Φ_col e.1) 2 ∧ (Φ_col e.2) 0 - 2 ≤ (Φ_col e.2) 2) ∨
       ((Φ_col e.1) 2 ≤ (Φ_col e.1) 0 - 2 ∧ (Φ_col e.2) 2 ≤ (Φ_col e.2) 0 - 2)) ∧
      (((Φ_col e.1) 0 - 2 ≤ -((Φ_col e.1) 2) ∧ (Φ_col e.2) 0 - 2 ≤ -((Φ_col e.2) 2)) ∨
       (-((Φ_col e.1) 2) ≤ (Φ_col e.1) 0 - 2 ∧ -((Φ_col e.2) 2) ≤ (Φ_col e.2) 0 - 2)) ∧
      ∀ H ∈ cells_βout, ∀ h ∈ H,
        (∀ u ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), inner ℝ h.1 u ≤ h.2) ∨
        (∀ u ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), h.2 ≤ inner ℝ h.1 u) := by
    intro e he
    obtain ⟨he_bdry, hne1_r1⟩ := (hEout_iff e).mp he
    rcases hBdryEdges_S e he_bdry with hIn | hOut
    · exact False.elim (hne1_r1 hIn.1)
    · exact hOut

  have hDisj_verts : ∀ v : R3,
      (∃ e ∈ E_in, v = e.1 ∨ v = e.2) → ∀ e' ∈ E_out, v ≠ e'.1 ∧ v ≠ e'.2 := by
    rintro v ⟨e, he, hv⟩ e' he'
    have hv_r1 : Φ_col v ∈ planarFrameBdry c_s r₁ := by
      rcases hv with rfl | rfl
      · exact (hEin_branch e he).1
      · exact (hEin_branch e he).2.1
    obtain ⟨he'1_r2, he'2_r2, _⟩ := hEout_branch e' he'
    exact ⟨fun h => hDisj_bdry12 (Φ_col v) hv_r1 (h ▸ he'1_r2),
           fun h => hDisj_bdry12 (Φ_col v) hv_r1 (h ▸ he'2_r2)⟩

  have hMem_bdryEdges : ∀ e : R3 × R3,
      e ∈ annBdryEdges S ↔ e ∈ annDirEdges S ∧ (e.2, e.1) ∉ annDirEdges S := by
    intro e
    unfold annBdryEdges
    simp [List.mem_filter]

  have hDirEdge_tri : ∀ e ∈ annDirEdges S,
      e.1 ≠ e.2 ∧
      e.1 ∈ W_core ∧
      e.2 ∈ W_core ∧
      ∃ t ∈ S,
        (e = (t.1, t.2.1) ∨ e = (t.2.1, t.2.2) ∨ e = (t.2.2, t.1)) ∧
        e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
        e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro e he_dir
    unfold annDirEdges at he_dir
    rw [List.mem_flatMap] at he_dir
    rcases he_dir with ⟨t, ht, he_t⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
    have hnc : ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := hOri_S.2.2.1 t ht
    have hVerts : e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
        e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      rcases he_t with rfl | rfl | rfl <;> simp
    have hne : e.1 ≠ e.2 := by
      intro hEq
      rcases he_t with rfl | rfl | rfl
      · dsimp only at hEq
        refine hnc ((collinear_pair ℝ t.2.1 t.2.2).subset ?_)
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · rw [hEq]; exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · dsimp only at hEq
        refine hnc ((collinear_pair ℝ t.1 t.2.2).subset ?_)
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · rw [hEq]; exact Or.inr rfl
        · exact Or.inr rfl
      · dsimp only at hEq
        refine hnc ((collinear_pair ℝ t.1 t.2.1).subset ?_)
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [hEq]; exact Or.inl rfl
    have he1_carr : e.1 ∈ annSurfCarrier S := ⟨t, ht, subset_convexHull ℝ _ hVerts.1⟩
    have he2_carr : e.2 ∈ annSurfCarrier S := ⟨t, ht, subset_convexHull ℝ _ hVerts.2⟩
    rw [hCarr_S] at he1_carr he2_carr
    exact ⟨hne, he1_carr.1, he2_carr.1, t, ht, he_t, hVerts.1, hVerts.2⟩

  have hSideClass_seg : ∀ (r : ℝ) (u₁ u₂ : R3),
      0 < r →
      u₁ ∈ planarFrameBdry c_s r →
      u₂ ∈ planarFrameBdry c_s r →
      (((u₁ 0 - 2 ≤ u₁ 2 ∧ u₂ 0 - 2 ≤ u₂ 2) ∨ (u₁ 2 ≤ u₁ 0 - 2 ∧ u₂ 2 ≤ u₂ 0 - 2)) →
       ((u₁ 0 - 2 ≤ -(u₁ 2) ∧ u₂ 0 - 2 ≤ -(u₂ 2)) ∨ (-(u₁ 2) ≤ u₁ 0 - 2 ∧ -(u₂ 2) ≤ u₂ 0 - 2)) →
       (((u₁ 0 - 2 = r ∧ u₂ 0 - 2 = r) ∨
         (u₁ 2 = r ∧ u₂ 2 = r) ∨
         (u₁ 0 - 2 = -r ∧ u₂ 0 - 2 = -r) ∨
         (u₁ 2 = -r ∧ u₂ 2 = -r)) ∧
        segment ℝ u₁ u₂ ⊆ planarFrameBdry c_s r)) := by
    intro r u₁ u₂ hr ⟨hm1, hu1_1⟩ ⟨hm2, hu2_1⟩ hd1 hd2
    have hSides :
        (u₁ 0 - 2 = r ∧ u₂ 0 - 2 = r) ∨
        (u₁ 2 = r ∧ u₂ 2 = r) ∨
        (u₁ 0 - 2 = -r ∧ u₂ 0 - 2 = -r) ∨
        (u₁ 2 = -r ∧ u₂ 2 = -r) := by
      rcases hd1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases hd2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · right; right; left
        have hz1 : |u₁ 2| ≤ -(u₁ 0 - 2) := abs_le.mpr ⟨by linarith, by linarith⟩
        have hz2 : |u₂ 2| ≤ -(u₂ 0 - 2) := abs_le.mpr ⟨by linarith, by linarith⟩
        have hx1 : |u₁ 0 - 2| = -(u₁ 0 - 2) := abs_of_nonpos (by linarith [abs_nonneg (u₁ 2)])
        have hx2 : |u₂ 0 - 2| = -(u₂ 0 - 2) := abs_of_nonpos (by linarith [abs_nonneg (u₂ 2)])
        rw [hx1, max_eq_left hz1] at hm1
        rw [hx2, max_eq_left hz2] at hm2
        exact ⟨by linarith, by linarith⟩
      · right; left
        have hx1 : |u₁ 0 - 2| ≤ u₁ 2 := abs_le.mpr ⟨by linarith, h1a⟩
        have hx2 : |u₂ 0 - 2| ≤ u₂ 2 := abs_le.mpr ⟨by linarith, h1b⟩
        have hz1 : |u₁ 2| = u₁ 2 := abs_of_nonneg (by linarith [abs_nonneg (u₁ 0 - 2)])
        have hz2 : |u₂ 2| = u₂ 2 := abs_of_nonneg (by linarith [abs_nonneg (u₂ 0 - 2)])
        rw [hz1, max_eq_right hx1] at hm1
        rw [hz2, max_eq_right hx2] at hm2
        exact ⟨hm1, hm2⟩
      · right; right; right
        have hx1 : |u₁ 0 - 2| ≤ -(u₁ 2) := abs_le.mpr ⟨by linarith, h2a⟩
        have hx2 : |u₂ 0 - 2| ≤ -(u₂ 2) := abs_le.mpr ⟨by linarith, h2b⟩
        have hz1 : |u₁ 2| = -(u₁ 2) := abs_of_nonpos (by linarith [abs_nonneg (u₁ 0 - 2)])
        have hz2 : |u₂ 2| = -(u₂ 2) := abs_of_nonpos (by linarith [abs_nonneg (u₂ 0 - 2)])
        rw [hz1, max_eq_right hx1] at hm1
        rw [hz2, max_eq_right hx2] at hm2
        exact ⟨by linarith, by linarith⟩
      · left
        have hz1 : |u₁ 2| ≤ u₁ 0 - 2 := abs_le.mpr ⟨by linarith, h1a⟩
        have hz2 : |u₂ 2| ≤ u₂ 0 - 2 := abs_le.mpr ⟨by linarith, h1b⟩
        have hx1 : |u₁ 0 - 2| = u₁ 0 - 2 := abs_of_nonneg (by linarith [abs_nonneg (u₁ 2)])
        have hx2 : |u₂ 0 - 2| = u₂ 0 - 2 := abs_of_nonneg (by linarith [abs_nonneg (u₂ 2)])
        rw [hx1, max_eq_left hz1] at hm1
        rw [hx2, max_eq_left hz2] at hm2
        exact ⟨hm1, hm2⟩
    refine ⟨hSides, ?_⟩
    intro v hv
    rw [segment_eq_image₂] at hv
    rcases hv with ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
    dsimp only at ha hb hab
    have hb_eq : b = 1 - a := by linarith
    have hv0 : (a • u₁ + b • u₂) 0 - 2 = a * (u₁ 0 - 2) + b * (u₂ 0 - 2) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb_eq]
      ring
    have hv1 : (a • u₁ + b • u₂) 1 = c_s := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu1_1, hu2_1, hb_eq]
      ring
    have hv2 : (a • u₁ + b • u₂) 2 = a * u₁ 2 + b * u₂ 2 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hConvAbs : ∀ {t₁ t₂ : ℝ}, |t₁| ≤ r → |t₂| ≤ r → |a * t₁ + b * t₂| ≤ r := by
      intro t₁ t₂ ht1 ht2
      rcases abs_le.mp ht1 with ⟨h1lo, h1hi⟩
      rcases abs_le.mp ht2 with ⟨h2lo, h2hi⟩
      refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith
    have hx1_le : |u₁ 0 - 2| ≤ r := hm1 ▸ le_max_left _ _
    have hz1_le : |u₁ 2| ≤ r := hm1 ▸ le_max_right _ _
    have hx2_le : |u₂ 0 - 2| ≤ r := hm2 ▸ le_max_left _ _
    have hz2_le : |u₂ 2| ≤ r := hm2 ▸ le_max_right _ _
    have hvx_le : |(a • u₁ + b • u₂) 0 - 2| ≤ r := hv0 ▸ hConvAbs hx1_le hx2_le
    have hvz_le : |(a • u₁ + b • u₂) 2| ≤ r := hv2 ▸ hConvAbs hz1_le hz2_le
    refine ⟨?_, hv1⟩
    rcases hSides with ⟨hx1_eq, hx2_eq⟩ | ⟨hz1_eq, hz2_eq⟩ | ⟨hx1_eq, hx2_eq⟩ | ⟨hz1_eq, hz2_eq⟩
    · have hvx_eq : |(a • u₁ + b • u₂) 0 - 2| = r := by
        rw [hv0, hx1_eq, hx2_eq, show a * r + b * r = r by linear_combination r * hab]
        exact abs_of_pos hr
      exact le_antisymm (max_le hvx_le hvz_le) (hvx_eq ▸ le_max_left _ _)
    · have hvz_eq : |(a • u₁ + b • u₂) 2| = r := by
        rw [hv2, hz1_eq, hz2_eq, show a * r + b * r = r by linear_combination r * hab]
        exact abs_of_pos hr
      exact le_antisymm (max_le hvx_le hvz_le) (hvz_eq ▸ le_max_right _ _)
    · have hvx_eq : |(a • u₁ + b • u₂) 0 - 2| = r := by
        rw [hv0, hx1_eq, hx2_eq, show a * (-r) + b * (-r) = -r by linear_combination -r * hab,
          abs_neg]
        exact abs_of_pos hr
      exact le_antisymm (max_le hvx_le hvz_le) (hvx_eq ▸ le_max_left _ _)
    · have hvz_eq : |(a • u₁ + b • u₂) 2| = r := by
        rw [hv2, hz1_eq, hz2_eq, show a * (-r) + b * (-r) = -r by linear_combination -r * hab,
          abs_neg]
        exact abs_of_pos hr
      exact le_antisymm (max_le hvx_le hvz_le) (hvz_eq ▸ le_max_right _ _)

  have hCollarSegAff : ∀ (r_lo r_hi : ℝ) (β : R3 → R3) (cells_β : List PolyCell3) (u₁ u₂ : R3),
      segment ℝ u₁ u₂ ⊆ plTorusShell r_lo r_hi →
      IsPolyCellPartition (plTorusShell r_lo r_hi) cells_β →
      (∀ H ∈ cells_β, ∃ B : R3 →ᵃ[ℝ] R3,
        0 < σ_ori * LinearMap.det B.linear ∧ Set.EqOn β B (polyCellSet H)) →
      (∀ H ∈ cells_β, ∀ h ∈ H,
        (∀ v ∈ segment ℝ u₁ u₂, inner ℝ h.1 v ≤ h.2) ∨
        (∀ v ∈ segment ℝ u₁ u₂, h.2 ≤ inner ℝ h.1 v)) →
      β '' segment ℝ u₁ u₂ = segment ℝ (β u₁) (β u₂) ∧
      β '' openSegment ℝ u₁ u₂ = openSegment ℝ (β u₁) (β u₂) := by
    intro r_lo r_hi β cells_β u₁ u₂ hSeg_sh hPart hAff hCellSign
    let m : R3 := (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂
    have hm_seg : m ∈ segment ℝ u₁ u₂ := by
      rw [segment_eq_image₂]
      exact ⟨(1 / 2, 1 / 2), ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩
    have hm_sh : m ∈ plTorusShell r_lo r_hi := hSeg_sh hm_seg
    rw [hPart.2.2] at hm_sh
    rcases hm_sh with ⟨H₀, hH₀, hm_H₀⟩
    have hSeg_H₀ : segment ℝ u₁ u₂ ⊆ polyCellSet H₀ := by
      intro v hv h hh
      rcases hCellSign H₀ hH₀ h hh with hLe | hGe
      · exact hLe v hv
      · have hu1_ge : h.2 ≤ inner ℝ h.1 u₁ := hGe u₁ (left_mem_segment ℝ u₁ u₂)
        have hu2_ge : h.2 ≤ inner ℝ h.1 u₂ := hGe u₂ (right_mem_segment ℝ u₁ u₂)
        have hm_le : inner ℝ h.1 m ≤ h.2 := hm_H₀ h hh
        dsimp only [m] at hm_le
        rw [inner_add_right, inner_smul_right, inner_smul_right] at hm_le
        rw [segment_eq_image₂] at hv
        rcases hv with ⟨⟨a, b⟩, ⟨_, _, hab⟩, rfl⟩
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        have hu1_eq : inner ℝ h.1 u₁ = h.2 := by linarith
        have hu2_eq : inner ℝ h.1 u₂ = h.2 := by linarith
        rw [hu1_eq, hu2_eq]
        have hv_eq : a * h.2 + b * h.2 = h.2 := by linear_combination h.2 * hab
        linarith
    obtain ⟨B₀, _, hEqB₀⟩ := hAff H₀ hH₀
    have hβ1 : β u₁ = B₀ u₁ := hEqB₀ (hSeg_H₀ (left_mem_segment ℝ u₁ u₂))
    have hβ2 : β u₂ = B₀ u₂ := hEqB₀ (hSeg_H₀ (right_mem_segment ℝ u₁ u₂))
    have hImg_seg : β '' segment ℝ u₁ u₂ = segment ℝ (β u₁) (β u₂) := by
      rw [(hEqB₀.mono hSeg_H₀).image_eq, image_segment ℝ B₀ u₁ u₂, hβ1, hβ2]
    have hImg_open : β '' openSegment ℝ u₁ u₂ = openSegment ℝ (β u₁) (β u₂) := by
      have hOpen_H₀ : openSegment ℝ u₁ u₂ ⊆ polyCellSet H₀ :=
        (openSegment_subset_segment ℝ u₁ u₂).trans hSeg_H₀
      rw [(hEqB₀.mono hOpen_H₀).image_eq, image_openSegment ℝ B₀ u₁ u₂, hβ1, hβ2]
    exact ⟨hImg_seg, hImg_open⟩

  have hEin_segs : ∀ e ∈ E_in,
      e.1 ≠ e.2 ∧
      segment ℝ (Φ_col e.1) (Φ_col e.2) ⊆ planarFrameBdry c_s r₁ ∧
      β_in '' segment ℝ (Φ_col e.1) (Φ_col e.2) = segment ℝ e.1 e.2 ∧
      β_in '' openSegment ℝ (Φ_col e.1) (Φ_col e.2) = openSegment ℝ e.1 e.2 := by
    intro e he
    obtain ⟨hb1, hb2, hd1, hd2, hcells⟩ := hEin_branch e he
    have he_bdry : e ∈ annBdryEdges S := ((hEin_iff e).mp he).1
    obtain ⟨hne, he1_core, he2_core, _⟩ := hDirEdge_tri e ((hMem_bdryEdges e).mp he_bdry).1
    have hSeg_bdry : segment ℝ (Φ_col e.1) (Φ_col e.2) ⊆ planarFrameBdry c_s r₁ :=
      (hSideClass_seg r₁ (Φ_col e.1) (Φ_col e.2) hr₁_pos hb1 hb2 hd1 hd2).2
    have hSeg_sh : segment ℝ (Φ_col e.1) (Φ_col e.2) ⊆ plTorusShell (1 / 4) (5 / 16) :=
      fun v hv => (hBdry1_shell v (hSeg_bdry hv)).1
    obtain ⟨hImg_seg, hImg_open⟩ :=
      hCollarSegAff (1 / 4) (5 / 16) β_in cells_βin (Φ_col e.1) (Φ_col e.2)
        hSeg_sh hPart_βin hAff_βin hcells
    have hβ1 : β_in (Φ_col e.1) = e.1 :=
      (hColInv_Wcore e.1 he1_core).1 ((hBdry1_shell (Φ_col e.1) hb1).2.trans_le hr₁_le_rB)
    have hβ2 : β_in (Φ_col e.2) = e.2 :=
      (hColInv_Wcore e.2 he2_core).1 ((hBdry1_shell (Φ_col e.2) hb2).2.trans_le hr₁_le_rB)
    rw [hβ1, hβ2] at hImg_seg hImg_open
    exact ⟨hne, hSeg_bdry, hImg_seg, hImg_open⟩

  have hEout_segs : ∀ e ∈ E_out,
      e.1 ≠ e.2 ∧
      (((Φ_col e.1) 0 - 2 = r₂ ∧ (Φ_col e.2) 0 - 2 = r₂) ∨
       ((Φ_col e.1) 2 = r₂ ∧ (Φ_col e.2) 2 = r₂) ∨
       ((Φ_col e.1) 0 - 2 = -r₂ ∧ (Φ_col e.2) 0 - 2 = -r₂) ∨
       ((Φ_col e.1) 2 = -r₂ ∧ (Φ_col e.2) 2 = -r₂)) ∧
      segment ℝ (Φ_col e.1) (Φ_col e.2) ⊆ planarFrameBdry c_s r₂ ∧
      β_out '' segment ℝ (Φ_col e.1) (Φ_col e.2) = segment ℝ e.1 e.2 ∧
      β_out '' openSegment ℝ (Φ_col e.1) (Φ_col e.2) = openSegment ℝ e.1 e.2 := by
    intro e he
    obtain ⟨hb1, hb2, hd1, hd2, hcells⟩ := hEout_branch e he
    have he_bdry : e ∈ annBdryEdges S := ((hEout_iff e).mp he).1
    obtain ⟨hne, he1_core, he2_core, _⟩ := hDirEdge_tri e ((hMem_bdryEdges e).mp he_bdry).1
    obtain ⟨hSides, hSeg_bdry⟩ :=
      hSideClass_seg r₂ (Φ_col e.1) (Φ_col e.2) hr₂_pos hb1 hb2 hd1 hd2
    have hSeg_sh : segment ℝ (Φ_col e.1) (Φ_col e.2) ⊆ plTorusShell (7 / 16) (1 / 2) :=
      fun u hu => (hBdry2_shell u (hSeg_bdry hu)).1
    obtain ⟨hImg_seg, hImg_open⟩ :=
      hCollarSegAff (7 / 16) (1 / 2) β_out cells_βout (Φ_col e.1) (Φ_col e.2)
        hSeg_sh hPart_βout hAff_βout hcells
    have hβ1 : β_out (Φ_col e.1) = e.1 :=
      (hColInv_Wcore e.1 he1_core).2 (hrC_le_r₂.trans_eq (hBdry2_shell (Φ_col e.1) hb1).2.symm)
    have hβ2 : β_out (Φ_col e.2) = e.2 :=
      (hColInv_Wcore e.2 he2_core).2 (hrC_le_r₂.trans_eq (hBdry2_shell (Φ_col e.2) hb2).2.symm)
    rw [hβ1, hβ2] at hImg_seg hImg_open
    exact ⟨hne, hSides, hSeg_bdry, hImg_seg, hImg_open⟩

  have hBdryCarr_eq :
      annBdryCarrier S =
        (β_in '' planarFrameBdry c_s r₁) ∪ (β_out '' planarFrameBdry c_s r₂) := by
    rw [hBdryCarr_S, hBdryEq_r1, hBdryEq_r2]

  have hCov_Ein :
      planarFrameBdry c_s r₁ = (⋃ e ∈ E_in, segment ℝ (Φ_col e.1) (Φ_col e.2)) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro v hv
      have hy_carr : β_in v ∈ annBdryCarrier S := by
        rw [hBdryCarr_eq]
        exact Or.inl ⟨v, hv, rfl⟩
      rcases hy_carr with ⟨e, he_bdry, hy_seg⟩
      have he_mem : e ∈ E_in ++ E_out := hPerm_S.subset he_bdry
      rcases List.mem_append.mp he_mem with he_in | he_out
      · obtain ⟨_, hSeg_bdry, hImg_seg, _⟩ := hEin_segs e he_in
        rw [← hImg_seg] at hy_seg
        rcases hy_seg with ⟨w, hw_seg, hw_eq⟩
        have hv_eq : w = v := by
          calc w = Φ_col (β_in w) := (hInv_βin w (hBdry1_shell w (hSeg_bdry hw_seg)).1).symm
            _ = Φ_col (β_in v) := by rw [hw_eq]
            _ = v := hInv_βin v (hBdry1_shell v hv).1
        rw [← hv_eq]
        exact Set.mem_biUnion he_in hw_seg
      · exfalso
        obtain ⟨_, _, hSeg_bdry, hImg_seg, _⟩ := hEout_segs e he_out
        rw [← hImg_seg] at hy_seg
        rcases hy_seg with ⟨u, hu_seg, hu_eq⟩
        have huv : u = v := by
          calc u = Φ_col (β_out u) := (hInv_βout u (hBdry2_shell u (hSeg_bdry hu_seg)).1).symm
            _ = Φ_col (β_in v) := by rw [hu_eq]
            _ = v := hInv_βin v (hBdry1_shell v hv).1
        exact hDisj_bdry12 v hv (huv ▸ hSeg_bdry hu_seg)
    · intro v hv
      rw [Set.mem_iUnion₂] at hv
      rcases hv with ⟨e, he_in, hv_seg⟩
      exact (hEin_segs e he_in).2.1 hv_seg

  have hCov_Eout :
      planarFrameBdry c_s r₂ = (⋃ e ∈ E_out, segment ℝ (Φ_col e.1) (Φ_col e.2)) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro u hu
      have hy_carr : β_out u ∈ annBdryCarrier S := by
        rw [hBdryCarr_eq]
        exact Or.inr ⟨u, hu, rfl⟩
      rcases hy_carr with ⟨e, he_bdry, hy_seg⟩
      have he_mem : e ∈ E_in ++ E_out := hPerm_S.subset he_bdry
      rcases List.mem_append.mp he_mem with he_in | he_out
      · exfalso
        obtain ⟨_, hSeg_bdry, hImg_seg, _⟩ := hEin_segs e he_in
        rw [← hImg_seg] at hy_seg
        rcases hy_seg with ⟨v, hv_seg, hv_eq⟩
        have hvu : v = u := by
          calc v = Φ_col (β_in v) := (hInv_βin v (hBdry1_shell v (hSeg_bdry hv_seg)).1).symm
            _ = Φ_col (β_out u) := by rw [hv_eq]
            _ = u := hInv_βout u (hBdry2_shell u hu).1
        exact hDisj_bdry12 u (hvu ▸ hSeg_bdry hv_seg) hu
      · obtain ⟨_, _, hSeg_bdry, hImg_seg, _⟩ := hEout_segs e he_out
        rw [← hImg_seg] at hy_seg
        rcases hy_seg with ⟨w, hw_seg, hw_eq⟩
        have hu_eq : w = u := by
          calc w = Φ_col (β_out w) := (hInv_βout w (hBdry2_shell w (hSeg_bdry hw_seg)).1).symm
            _ = Φ_col (β_out u) := by rw [hw_eq]
            _ = u := hInv_βout u (hBdry2_shell u hu).1
        rw [← hu_eq]
        exact Set.mem_biUnion he_out hw_seg
    · intro u hu
      rw [Set.mem_iUnion₂] at hu
      rcases hu with ⟨e, he_out, hu_seg⟩
      exact (hEout_segs e he_out).2.2.1 hu_seg

  have hEastPt_bdry :
      ∀ r : ℝ, 0 < r → BraidClosure.mkR3 (2 + r) c_s 0 ∈ planarFrameBdry c_s r := by
    intro r hr
    let q : R3 := BraidClosure.mkR3 (2 + r) c_s 0
    have hq0 : q 0 = 2 + r := rfl
    have hq1 : q 1 = c_s := rfl
    have hq2 : q 2 = 0 := rfl
    refine ⟨?_, hq1⟩
    change max (|q 0 - 2|) (|q 2|) = r
    rw [hq0, hq2, add_sub_cancel_left, abs_zero, abs_of_pos hr]
    exact max_eq_left (le_of_lt hr)

  have hEin_ne : E_in ≠ [] := by
    intro hnil
    have hmem := hEastPt_bdry r₁ hr₁_pos
    rw [hCov_Ein, hnil] at hmem
    simp at hmem

  have hEout_ne : E_out ≠ [] := by
    intro hnil
    have hmem := hEastPt_bdry r₂ hr₂_pos
    rw [hCov_Eout, hnil] at hmem
    simp at hmem

  have hNonCollin_hull_inter : ∀ (p₀ p₁ p₂ : R3),
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      ∀ (X Y : Set R3), X ⊆ {p₀, p₁, p₂} → Y ⊆ {p₀, p₁, p₂} →
      convexHull ℝ X ∩ convexHull ℝ Y ⊆ convexHull ℝ (X ∩ Y) := by
    intro p₀ p₁ p₂ hnc X Y hX hY y ⟨hyX, hyY⟩
    let barySet : Set R3 → Set R3 := fun Z =>
      {z : R3 | ∃ w₀ w₁ w₂ : ℝ,
        0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        (0 < w₀ → p₀ ∈ Z) ∧ (0 < w₁ → p₁ ∈ Z) ∧ (0 < w₂ → p₂ ∈ Z) ∧
        z = w₀ • p₀ + w₁ • p₁ + w₂ • p₂}
    have hSub_bary : ∀ Z : Set R3, Z ⊆ {p₀, p₁, p₂} → convexHull ℝ Z ⊆ barySet Z := by
      intro Z hZ
      refine convexHull_min ?_ ?_
      · intro z hz
        rcases hZ hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
            fun _ => hz, fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
            fun h => absurd h (lt_irrefl 0), fun _ => hz, fun h => absurd h (lt_irrefl 0), by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
            fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), fun _ => hz, by simp⟩
      · rintro z₁ ⟨a₀, a₁, a₂, ha0, ha1, ha2, ha_sum, ha_p0, ha_p1, ha_p2, rfl⟩
          z₂ ⟨b₀, b₁, b₂, hb0, hb1, hb2, hb_sum, hb_p0, hb_p1, hb_p2, rfl⟩ α β hα hβ hαβ
        refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁, α * a₂ + β * b₂,
          by positivity, by positivity, by positivity,
          by linear_combination α * ha_sum + β * hb_sum + hαβ,
          fun hpos => ?_, fun hpos => ?_, fun hpos => ?_,
          by module⟩
        · by_contra hnp
          have h1 : a₀ = 0 := le_antisymm (le_of_not_gt (mt ha_p0 hnp)) ha0
          have h2 : b₀ = 0 := le_antisymm (le_of_not_gt (mt hb_p0 hnp)) hb0
          rw [h1, h2] at hpos; norm_num at hpos
        · by_contra hnp
          have h1 : a₁ = 0 := le_antisymm (le_of_not_gt (mt ha_p1 hnp)) ha1
          have h2 : b₁ = 0 := le_antisymm (le_of_not_gt (mt hb_p1 hnp)) hb1
          rw [h1, h2] at hpos; norm_num at hpos
        · by_contra hnp
          have h1 : a₂ = 0 := le_antisymm (le_of_not_gt (mt ha_p2 hnp)) ha2
          have h2 : b₂ = 0 := le_antisymm (le_of_not_gt (mt hb_p2 hnp)) hb2
          rw [h1, h2] at hpos; norm_num at hpos
    have hBary_sub : ∀ Z : Set R3, barySet Z ⊆ convexHull ℝ Z := by
      rintro Z _ ⟨w₀, w₁, w₂, hw0, hw1, hw2, hw_sum, hp0Z, hp1Z, hp2Z, rfl⟩
      have hTwo : ∀ {u₁ u₂ : R3} {c₁ c₂ : ℝ},
          0 ≤ c₁ → 0 ≤ c₂ → c₁ + c₂ = 1 → (0 < c₁ → u₁ ∈ Z) → (0 < c₂ → u₂ ∈ Z) →
          c₁ • u₁ + c₂ • u₂ ∈ convexHull ℝ Z := by
        intro u₁ u₂ c₁ c₂ hc1 hc2 hc_sum hu1 hu2
        rcases eq_or_lt_of_le hc1 with rfl | hc1_pos
        · have hc2_eq : c₂ = 1 := by linarith
          subst hc2_eq; simp only [zero_smul, one_smul, zero_add]
          exact subset_convexHull ℝ Z (hu2 zero_lt_one)
        · rcases eq_or_lt_of_le hc2 with rfl | hc2_pos
          · have hc1_eq : c₁ = 1 := by linarith
            subst hc1_eq; simp only [zero_smul, one_smul, add_zero]
            exact subset_convexHull ℝ Z (hu1 zero_lt_one)
          · exact convex_convexHull ℝ Z (subset_convexHull ℝ Z (hu1 hc1_pos))
              (subset_convexHull ℝ Z (hu2 hc2_pos)) hc1 hc2 hc_sum
      rcases eq_or_lt_of_le hw0 with rfl | hw0_pos
      · simp only [zero_smul, zero_add]
        exact hTwo hw1 hw2 (by linarith) hp1Z hp2Z
      · rcases eq_or_lt_of_le (add_nonneg hw1 hw2) with h12_zero | h12_pos
        · have hw1_z : w₁ = 0 := by linarith
          have hw2_z : w₂ = 0 := by linarith
          have hw0_1 : w₀ = 1 := by linarith
          rw [hw1_z, hw2_z, hw0_1]; simp only [one_smul, zero_smul, add_zero]
          exact subset_convexHull ℝ Z (hp0Z hw0_pos)
        · let s : ℝ := w₁ + w₂
          have hs_ne : s ≠ 0 := ne_of_gt h12_pos
          have hq_mem : (w₁ / s) • p₁ + (w₂ / s) • p₂ ∈ convexHull ℝ Z :=
            hTwo (div_nonneg hw1 (le_of_lt h12_pos)) (div_nonneg hw2 (le_of_lt h12_pos))
              (by dsimp [s]; rw [← add_div, div_self hs_ne])
              (fun h => hp1Z ((div_pos_iff_of_pos_right h12_pos).mp h))
              (fun h => hp2Z ((div_pos_iff_of_pos_right h12_pos).mp h))
          have hcomb := convex_convexHull ℝ Z (subset_convexHull ℝ Z (hp0Z hw0_pos)) hq_mem
            hw0 (le_of_lt h12_pos) (by linarith)
          have hEqVec : w₀ • p₀ + s • ((w₁ / s) • p₁ + (w₂ / s) • p₂) =
              w₀ • p₀ + w₁ • p₁ + w₂ • p₂ := by
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne,
                mul_div_cancel₀ _ hs_ne, add_assoc]
          rwa [← hEqVec]
    obtain ⟨a₀, a₁, a₂, ha0, ha1, ha2, ha_sum, ha_p0, ha_p1, ha_p2, hya⟩ :=
      hSub_bary X hX hyX
    obtain ⟨b₀, b₁, b₂, hb0, hb1, hb2, hb_sum, hb_p0, hb_p1, hb_p2, hyb⟩ :=
      hSub_bary Y hY hyY
    have hLin : (a₁ - b₁) • (p₁ - p₀) + (a₂ - b₂) • (p₂ - p₀) = 0 := by
      have ha0_eq : a₀ = 1 - a₁ - a₂ := by linarith
      have hb0_eq : b₀ = 1 - b₁ - b₂ := by linarith
      have heq : a₀ • p₀ + a₁ • p₁ + a₂ • p₂ = b₀ • p₀ + b₁ • p₁ + b₂ • p₂ :=
        hya.symm.trans hyb
      rw [ha0_eq, hb0_eq] at heq
      calc (a₁ - b₁) • (p₁ - p₀) + (a₂ - b₂) • (p₂ - p₀)
          = ((1 - a₁ - a₂) • p₀ + a₁ • p₁ + a₂ • p₂) -
            ((1 - b₁ - b₂) • p₀ + b₁ • p₁ + b₂ • p₂) := by module
        _ = 0 := sub_eq_zero.mpr heq
    have hc1_zero : a₁ - b₁ = 0 := by
      by_contra hc1
      apply hnc
      rw [collinear_iff_of_mem (Set.mem_insert p₀ _)]
      refine ⟨p₂ - p₀, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp_eq | hp_eq | hp_eq
      · rw [hp_eq]; exact ⟨0, by simp⟩
      · rw [hp_eq]
        refine ⟨-(a₂ - b₂) / (a₁ - b₁), ?_⟩
        have h1 : (a₁ - b₁) • (p₁ - p₀) = -(a₂ - b₂) • (p₂ - p₀) := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hLin
        have h2 := congr_arg ((a₁ - b₁)⁻¹ • ·) h1
        rw [inv_smul_smul₀ hc1, smul_smul, inv_mul_eq_div] at h2
        have h3 : p₁ = (-(a₂ - b₂) / (a₁ - b₁)) • (p₂ - p₀) + p₀ := eq_add_of_sub_eq h2
        simp [h3]
      · rw [hp_eq]; exact ⟨1, by simp⟩
    have hc2_zero : a₂ - b₂ = 0 := by
      by_contra hc2
      apply hnc
      rw [collinear_iff_of_mem (Set.mem_insert p₀ _)]
      refine ⟨p₁ - p₀, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp_eq | hp_eq | hp_eq
      · rw [hp_eq]; exact ⟨0, by simp⟩
      · rw [hp_eq]; exact ⟨1, by simp⟩
      · rw [hp_eq]
        refine ⟨-(a₁ - b₁) / (a₂ - b₂), ?_⟩
        have h1 : (a₂ - b₂) • (p₂ - p₀) = -(a₁ - b₁) • (p₁ - p₀) := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hLin
        have h2 := congr_arg ((a₂ - b₂)⁻¹ • ·) h1
        rw [inv_smul_smul₀ hc2, smul_smul, inv_mul_eq_div] at h2
        have h3 : p₂ = (-(a₁ - b₁) / (a₂ - b₂)) • (p₁ - p₀) + p₀ := eq_add_of_sub_eq h2
        simp [h3]
    have hb1_eq : b₁ = a₁ := by linarith
    have hb2_eq : b₂ = a₂ := by linarith
    have hb0_eq : b₀ = a₀ := by linarith
    exact hBary_sub (X ∩ Y) ⟨a₀, a₁, a₂, ha0, ha1, ha2, ha_sum,
      fun h => ⟨ha_p0 h, hb_p0 (hb0_eq ▸ h)⟩,
      fun h => ⟨ha_p1 h, hb_p1 (hb1_eq ▸ h)⟩,
      fun h => ⟨ha_p2 h, hb_p2 (hb2_eq ▸ h)⟩, hya⟩

  have hDisjBdry3D : ∀ e₁ ∈ annBdryEdges S, ∀ e₂ ∈ annBdryEdges S, e₁ ≠ e₂ →
      Disjoint (openSegment ℝ e₁.1 e₁.2) (segment ℝ e₂.1 e₂.2) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Set.disjoint_left]
    intro y hy1 hy2
    obtain ⟨he₁_dir, he₁_rev⟩ := (hMem_bdryEdges e₁).mp he₁
    obtain ⟨he₂_dir, _⟩ := (hMem_bdryEdges e₂).mp he₂
    obtain ⟨he₁_ne, _, _, t₁, ht₁, _, he₁_v1, he₁_v2⟩ := hDirEdge_tri e₁ he₁_dir
    obtain ⟨_, _, _, t₂, ht₂, _, he₂_v1, he₂_v2⟩ := hDirEdge_tri e₂ he₂_dir
    have hy_ne1 : y ≠ e₁.1 := fun h => he₁_ne (left_mem_openSegment_iff.mp (h ▸ hy1))
    have hy_ne2 : y ≠ e₁.2 := fun h => he₁_ne (right_mem_openSegment_iff.mp (h ▸ hy1))
    have hBoth_mem : ∀ W : Set R3,
        y ∈ convexHull ℝ (({e₁.1, e₁.2} : Set R3) ∩ W) → e₁.1 ∈ W ∧ e₁.2 ∈ W := by
      intro W hyW
      refine ⟨?_, ?_⟩
      · by_contra hnw1
        have hSub : ({e₁.1, e₁.2} : Set R3) ∩ W ⊆ {e₁.2} := by
          rintro x ⟨hx, hxW⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          rcases hx with rfl | rfl
          · exact False.elim (hnw1 hxW)
          · rfl
        have hy_s := convexHull_mono hSub hyW
        rw [convexHull_singleton] at hy_s
        exact hy_ne2 hy_s
      · by_contra hnw2
        have hSub : ({e₁.1, e₁.2} : Set R3) ∩ W ⊆ {e₁.1} := by
          rintro x ⟨hx, hxW⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          rcases hx with rfl | rfl
          · rfl
          · exact False.elim (hnw2 hxW)
        have hy_s := convexHull_mono hSub hyW
        rw [convexHull_singleton] at hy_s
        exact hy_ne1 hy_s
    let V₁ : Set R3 := {t₁.1, t₁.2.1, t₁.2.2}
    let V₂ : Set R3 := {t₂.1, t₂.2.1, t₂.2.2}
    have hSub_e1 : ({e₁.1, e₁.2} : Set R3) ⊆ V₁ := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact he₁_v1
      · exact he₁_v2
    have hSub_e2 : ({e₂.1, e₂.2} : Set R3) ⊆ V₂ := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact he₂_v1
      · exact he₂_v2
    have hy1_hull : y ∈ convexHull ℝ ({e₁.1, e₁.2} : Set R3) := by
      rw [convexHull_pair]
      exact openSegment_subset_segment ℝ e₁.1 e₁.2 hy1
    have hy2_hull : y ∈ convexHull ℝ ({e₂.1, e₂.2} : Set R3) := by
      rwa [convexHull_pair]
    have hy_t12 : y ∈ annTriSet t₁ ∩ annTriSet t₂ :=
      ⟨convexHull_mono hSub_e1 hy1_hull, convexHull_mono hSub_e2 hy2_hull⟩
    rw [hOri_S.2.2.2.1 t₁ ht₁ t₂ ht₂] at hy_t12
    have hy_step1 : y ∈ convexHull ℝ (({e₁.1, e₁.2} : Set R3) ∩ (V₁ ∩ V₂)) :=
      hNonCollin_hull_inter t₁.1 t₁.2.1 t₁.2.2 (hOri_S.2.2.1 t₁ ht₁)
        {e₁.1, e₁.2} (V₁ ∩ V₂) hSub_e1 Set.inter_subset_left ⟨hy1_hull, hy_t12⟩
    have hSub_inter : (({e₁.1, e₁.2} : Set R3) ∩ (V₁ ∩ V₂)) ⊆ ({e₁.1, e₁.2} : Set R3) ∩ V₂ :=
      fun _ hx => ⟨hx.1, hx.2.2⟩
    have hy_step1' : y ∈ convexHull ℝ (({e₁.1, e₁.2} : Set R3) ∩ V₂) :=
      convexHull_mono hSub_inter hy_step1
    obtain ⟨he1_V2, he2_V2⟩ := hBoth_mem V₂ hy_step1'
    have hSub_e1_V2 : ({e₁.1, e₁.2} : Set R3) ⊆ V₂ := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact he1_V2
      · exact he2_V2
    have hy_step2 : y ∈ convexHull ℝ (({e₁.1, e₁.2} : Set R3) ∩ {e₂.1, e₂.2}) :=
      hNonCollin_hull_inter t₂.1 t₂.2.1 t₂.2.2 (hOri_S.2.2.1 t₂ ht₂)
        {e₁.1, e₁.2} {e₂.1, e₂.2} hSub_e1_V2 hSub_e2 ⟨hy1_hull, hy2_hull⟩
    obtain ⟨hm1, hm2⟩ := hBoth_mem {e₂.1, e₂.2} hy_step2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2
    rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
    · exact he₁_ne (h11.trans h21.symm)
    · exact hne (Prod.ext h11 h22)
    · have hRev : (e₁.2, e₁.1) = e₂ := Prod.ext h21 h12
      rw [← hRev] at he₂_dir
      exact he₁_rev he₂_dir
    · exact he₁_ne (h12.trans h22.symm)

  have hDisjSeg_Ein : ∀ e₁ ∈ E_in, ∀ e₂ ∈ E_in, e₁ ≠ e₂ →
      Disjoint (openSegment ℝ (Φ_col e₁.1) (Φ_col e₁.2))
               (segment ℝ (Φ_col e₂.1) (Φ_col e₂.2)) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Set.disjoint_left]
    intro v hv1 hv2
    have hy1 : β_in v ∈ openSegment ℝ e₁.1 e₁.2 := by
      rw [← (hEin_segs e₁ he₁).2.2.2]
      exact ⟨v, hv1, rfl⟩
    have hy2 : β_in v ∈ segment ℝ e₂.1 e₂.2 := by
      rw [← (hEin_segs e₂ he₂).2.2.1]
      exact ⟨v, hv2, rfl⟩
    exact Set.disjoint_left.mp
      (hDisjBdry3D e₁ ((hEin_iff e₁).mp he₁).1 e₂ ((hEin_iff e₂).mp he₂).1 hne) hy1 hy2

  have hDisjSeg_Eout : ∀ e₁ ∈ E_out, ∀ e₂ ∈ E_out, e₁ ≠ e₂ →
      Disjoint (openSegment ℝ (Φ_col e₁.1) (Φ_col e₁.2))
               (segment ℝ (Φ_col e₂.1) (Φ_col e₂.2)) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Set.disjoint_left]
    intro u hu1 hu2
    have hy1 : β_out u ∈ openSegment ℝ e₁.1 e₁.2 := by
      rw [← (hEout_segs e₁ he₁).2.2.2.2]
      exact ⟨u, hu1, rfl⟩
    have hy2 : β_out u ∈ segment ℝ e₂.1 e₂.2 := by
      rw [← (hEout_segs e₂ he₂).2.2.2.1]
      exact ⟨u, hu2, rfl⟩
    exact Set.disjoint_left.mp
      (hDisjBdry3D e₁ ((hEout_iff e₁).mp he₁).1 e₂ ((hEout_iff e₂).mp he₂).1 hne) hy1 hy2

  have hCCW_Eout : ∀ e ∈ E_out,
      0 < ((Φ_col e.1) 0 - 2) * (Φ_col e.2) 2 - (Φ_col e.1) 2 * ((Φ_col e.2) 0 - 2) := by
    intro e he
    have he_bdry : e ∈ annBdryEdges S := ((hEout_iff e).mp he).1
    obtain ⟨_, _, _, t, ht, he_cases, he1_vt, _⟩ :=
      hDirEdge_tri e ((hMem_bdryEdges e).mp he_bdry).1
    obtain ⟨hb1, _⟩ := hEout_branch e he
    have he1_tri : e.1 ∈ annTriSet t := subset_convexHull ℝ _ he1_vt
    have he1_r2 : plTorusDist (Φ_col e.1) = r₂ := (hBdry2_shell (Φ_col e.1) hb1).2
    have hrD_t : ∀ y ∈ annTriSet t, csus_rD r₂' δ_col ≤ plTorusDist (Φ_col y) := by
      rcases (hTriZone_S t ht).2.1 with hLe | hGe
      · exfalso
        linarith [hLe e.1 he1_tri]
      · exact hGe
    have hDet_t :
        0 < ((Φ_col t.2.1) 0 - (Φ_col t.1) 0) * ((Φ_col t.2.2) 2 - (Φ_col t.1) 2) -
            ((Φ_col t.2.1) 2 - (Φ_col t.1) 2) * ((Φ_col t.2.2) 0 - (Φ_col t.1) 0) :=
      (hTriZone_S t ht).2.2 (Or.inr hrD_t)
    have hex_pd : ∃ p_d ∈ ({t.1, t.2.1, t.2.2} : Set R3),
        0 < (((Φ_col e.2) 0 - 2) - ((Φ_col e.1) 0 - 2)) * ((Φ_col p_d) 2 - (Φ_col e.1) 2) -
            ((Φ_col e.2) 2 - (Φ_col e.1) 2) * (((Φ_col p_d) 0 - 2) - ((Φ_col e.1) 0 - 2)) := by
      rcases he_cases with rfl | rfl | rfl
      · refine ⟨t.2.2, by simp, ?_⟩
        dsimp only
        have hEq :
            (((Φ_col t.2.1) 0 - 2) - ((Φ_col t.1) 0 - 2)) * ((Φ_col t.2.2) 2 - (Φ_col t.1) 2) -
              ((Φ_col t.2.1) 2 - (Φ_col t.1) 2) * (((Φ_col t.2.2) 0 - 2) - ((Φ_col t.1) 0 - 2)) =
            ((Φ_col t.2.1) 0 - (Φ_col t.1) 0) * ((Φ_col t.2.2) 2 - (Φ_col t.1) 2) -
              ((Φ_col t.2.1) 2 - (Φ_col t.1) 2) * ((Φ_col t.2.2) 0 - (Φ_col t.1) 0) := by ring
        linarith
      · refine ⟨t.1, by simp, ?_⟩
        dsimp only
        have hEq :
            (((Φ_col t.2.2) 0 - 2) - ((Φ_col t.2.1) 0 - 2)) * ((Φ_col t.1) 2 - (Φ_col t.2.1) 2) -
              ((Φ_col t.2.2) 2 - (Φ_col t.2.1) 2) * (((Φ_col t.1) 0 - 2) - ((Φ_col t.2.1) 0 - 2)) =
            ((Φ_col t.2.1) 0 - (Φ_col t.1) 0) * ((Φ_col t.2.2) 2 - (Φ_col t.1) 2) -
              ((Φ_col t.2.1) 2 - (Φ_col t.1) 2) * ((Φ_col t.2.2) 0 - (Φ_col t.1) 0) := by ring
        linarith
      · refine ⟨t.2.1, by simp, ?_⟩
        dsimp only
        have hEq :
            (((Φ_col t.1) 0 - 2) - ((Φ_col t.2.2) 0 - 2)) * ((Φ_col t.2.1) 2 - (Φ_col t.2.2) 2) -
              ((Φ_col t.1) 2 - (Φ_col t.2.2) 2) * (((Φ_col t.2.1) 0 - 2) - ((Φ_col t.2.2) 0 - 2)) =
            ((Φ_col t.2.1) 0 - (Φ_col t.1) 0) * ((Φ_col t.2.2) 2 - (Φ_col t.1) 2) -
              ((Φ_col t.2.1) 2 - (Φ_col t.1) 2) * ((Φ_col t.2.2) 0 - (Φ_col t.1) 0) := by ring
        linarith
    obtain ⟨p_d, hpd_vt, hDet_pd⟩ := hex_pd
    have hpd_tri : p_d ∈ annTriSet t := subset_convexHull ℝ _ hpd_vt
    have hpd_carr : p_d ∈ annSurfCarrier S := ⟨t, ht, hpd_tri⟩
    rw [hCarr_S] at hpd_carr
    obtain ⟨hpd_core, hpd_psi, hpd_bic⟩ := hpd_carr
    have hrD_pd : csus_rD r₂' δ_col ≤ plTorusDist (Φ_col p_d) := hrD_t p_d hpd_tri
    obtain ⟨hpd_0, hpd_1⟩ :=
      ((hFlat_blend p_d hpd_core (Or.inr hrD_pd)).2 sgn hsgn).mp ⟨hpd_psi, hpd_bic⟩
    have hpd_frame : Φ_col p_d ∈ planarFrame c_s r₁ r₂ := by
      rw [← hCoreFrameEq]
      exact ⟨⟨hpd_core.2.1, hpd_core.2.2⟩, hpd_0, hpd_1⟩
    let x₁ : ℝ := (Φ_col e.1) 0 - 2
    let z₁ : ℝ := (Φ_col e.1) 2
    let x₂ : ℝ := (Φ_col e.2) 0 - 2
    let z₂ : ℝ := (Φ_col e.2) 2
    let x_d : ℝ := (Φ_col p_d) 0 - 2
    let z_d : ℝ := (Φ_col p_d) 2
    change 0 < (x₂ - x₁) * (z_d - z₁) - (z₂ - z₁) * (x_d - x₁) at hDet_pd
    change 0 < x₁ * z₂ - z₁ * x₂
    have hxd_abs : |x_d| ≤ r₂ := le_trans (le_max_left _ _) hpd_frame.2.1
    have hzd_abs : |z_d| ≤ r₂ := le_trans (le_max_right _ _) hpd_frame.2.1
    obtain ⟨hxd_lo, hxd_hi⟩ := abs_le.mp hxd_abs
    obtain ⟨hzd_lo, hzd_hi⟩ := abs_le.mp hzd_abs
    rcases (hEout_segs e he).2.1 with
      ⟨hx1_eq, hx2_eq⟩ | ⟨hz1_eq, hz2_eq⟩ | ⟨hx1_eq, hx2_eq⟩ | ⟨hz1_eq, hz2_eq⟩
    · change x₁ = r₂ at hx1_eq
      change x₂ = r₂ at hx2_eq
      rw [hx1_eq, hx2_eq] at hDet_pd ⊢
      have hDet_eq : (r₂ - r₂) * (z_d - z₁) - (z₂ - z₁) * (x_d - r₂) =
          (z₂ - z₁) * (r₂ - x_d) := by ring
      rw [hDet_eq] at hDet_pd
      have hdz : 0 < z₂ - z₁ := by
        by_contra hle
        linarith [mul_nonpos_of_nonpos_of_nonneg (show z₂ - z₁ ≤ 0 by linarith)
          (show 0 ≤ r₂ - x_d by linarith)]
      rw [show r₂ * z₂ - z₁ * r₂ = r₂ * (z₂ - z₁) by ring]
      exact mul_pos hr₂_pos hdz
    · change z₁ = r₂ at hz1_eq
      change z₂ = r₂ at hz2_eq
      rw [hz1_eq, hz2_eq] at hDet_pd ⊢
      have hDet_eq : (x₂ - x₁) * (z_d - r₂) - (r₂ - r₂) * (x_d - x₁) =
          (x₁ - x₂) * (r₂ - z_d) := by ring
      rw [hDet_eq] at hDet_pd
      have hdx : 0 < x₁ - x₂ := by
        by_contra hle
        linarith [mul_nonpos_of_nonpos_of_nonneg (show x₁ - x₂ ≤ 0 by linarith)
          (show 0 ≤ r₂ - z_d by linarith)]
      rw [show x₁ * r₂ - r₂ * x₂ = r₂ * (x₁ - x₂) by ring]
      exact mul_pos hr₂_pos hdx
    · change x₁ = -r₂ at hx1_eq
      change x₂ = -r₂ at hx2_eq
      rw [hx1_eq, hx2_eq] at hDet_pd ⊢
      have hDet_eq : (-r₂ - -r₂) * (z_d - z₁) - (z₂ - z₁) * (x_d - -r₂) =
          (z₁ - z₂) * (x_d + r₂) := by ring
      rw [hDet_eq] at hDet_pd
      have hdz : 0 < z₁ - z₂ := by
        by_contra hle
        linarith [mul_nonpos_of_nonpos_of_nonneg (show z₁ - z₂ ≤ 0 by linarith)
          (show 0 ≤ x_d + r₂ by linarith)]
      rw [show (-r₂) * z₂ - z₁ * (-r₂) = r₂ * (z₁ - z₂) by ring]
      exact mul_pos hr₂_pos hdz
    · change z₁ = -r₂ at hz1_eq
      change z₂ = -r₂ at hz2_eq
      rw [hz1_eq, hz2_eq] at hDet_pd ⊢
      have hDet_eq : (x₂ - x₁) * (z_d - -r₂) - (-r₂ - -r₂) * (x_d - x₁) =
          (x₂ - x₁) * (z_d + r₂) := by ring
      rw [hDet_eq] at hDet_pd
      have hdx : 0 < x₂ - x₁ := by
        by_contra hle
        linarith [mul_nonpos_of_nonpos_of_nonneg (show x₂ - x₁ ≤ 0 by linarith)
          (show 0 ≤ z_d + r₂ by linarith)]
      rw [show x₁ * (-r₂) - (-r₂) * x₂ = r₂ * (x₂ - x₁) by ring]
      exact mul_pos hr₂_pos hdx

  refine ⟨E_in, E_out, hEin_iff, hEin_ne, hEout_ne, hEin_nd, hEout_nd, hPerm_S, hDisj_verts,
    ?_, hCov_Ein, hDisjSeg_Ein, ?_, hCov_Eout, hDisjSeg_Eout⟩
  · intro e he
    obtain ⟨hb1, hb2, hd1, hd2, hcells⟩ := hEin_branch e he
    obtain ⟨hne, _, hImg_seg, _⟩ := hEin_segs e he
    exact ⟨hne, hb1, hb2, hImg_seg, hd1, hd2, hcells⟩
  · intro e he
    obtain ⟨hb1, hb2, hd1, hd2, hcells⟩ := hEout_branch e he
    obtain ⟨hne, _, _, hImg_seg, _⟩ := hEout_segs e he
    exact ⟨hne, hb1, hb2, hImg_seg, hCCW_Eout e he, hd1, hd2, hcells⟩

