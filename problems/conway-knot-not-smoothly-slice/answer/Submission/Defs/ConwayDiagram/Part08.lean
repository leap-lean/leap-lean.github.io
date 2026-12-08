import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

open Classical in
noncomputable def tcncChartTaperHat (C : AlignedCollarChart) (δ : ℝ) (y : R3) : ℝ :=
  if y ∈ C.Ψ '' chartSlice C.S_trim (-δ) δ then
    min (C.baseHat (C.Ψ_inv y)) (max 0 ((2 / δ) * ((3 / 4 : ℝ) * δ - |(C.Ψ_inv y) 1|)))
  else 0


noncomputable def tcncCumulCeil (charts : List AlignedCollarChart) (δ : ℝ) : ℕ → R3 → ℝ
  | 0, _ => 0
  | j + 1, y =>
      if hj : j < charts.length then
        max (tcncCumulCeil charts δ j y) (tcncChartTaperHat (charts[j]'hj) δ y)
      else
        tcncCumulCeil charts δ j y

def csus_arr_IsTrimmedCoreSurf (V_out O_sub : Set R3) (σ_ori : ℝ)
    (β_out β_in Φ_col : R3 → R3) (c δ_col r₁ r₁' r₂' r₂ R_box : ℝ)
    (cells_βin cells_βout : List PolyCell3) (K K_fcore : List AnnTri3) : Prop :=
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  0 < R_box ∧ W_core ⊆ openCube3 R_box ∧
  IsCompact W_core ∧ closure (interior W_core) = W_core ∧
  (interior W_core = {y : R3 | y ∈ V_out \ O_sub ∧ r₁ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂}) ∧
  IsPolyCellPartition (plTorusShell (1 / 4) (5 / 16)) cells_βin ∧
  (∀ H ∈ cells_βin, ∃ B : R3 →ᵃ[ℝ] R3,
    0 < σ_ori * LinearMap.det B.linear ∧ Set.EqOn β_in B (polyCellSet H)) ∧
  IsPolyCellPartition (plTorusShell (7 / 16) (1 / 2)) cells_βout ∧
  (∀ H ∈ cells_βout, ∃ B : R3 →ᵃ[ℝ] R3,
    0 < σ_ori * LinearMap.det B.linear ∧ Set.EqOn β_out B (polyCellSet H)) ∧
  (∀ y ∈ W_core,
    (plTorusDist (Φ_col y) ≤ csus_rB r₁' δ_col → β_in (Φ_col y) = y) ∧
    (csus_rC r₂' δ_col ≤ plTorusDist (Φ_col y) → β_out (Φ_col y) = y)) ∧
  F_core.Nonempty ∧
  IsPreconnected F_core ∧
  K_fcore ≠ [] ∧
  IsOrientedTriSurf2 K_fcore ∧
  annSurfCarrier K_fcore = F_core ∧
  annBdryCarrier K_fcore =
    (β_in '' planarFrameBdry c r₁) ∪ (β_out '' planarFrameBdry c r₂) ∧
  annNegTwoChi K_fcore = annNegTwoChi K ∧
  (∀ t ∈ K_fcore,
    (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (annTriSet t)) ∧
    (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r (annTriSet t)) ∧
    r₁ < plTorusDist (Φ_col ((1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2))) ∧
    plTorusDist (Φ_col ((1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2))) < r₂ ∧
    ((∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ csus_rB r₁' δ_col) ∨
     (∀ y ∈ annTriSet t, csus_rB r₁' δ_col ≤ plTorusDist (Φ_col y))) ∧
    ((∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ csus_rC r₂' δ_col) ∨
     (∀ y ∈ annTriSet t, csus_rC r₂' δ_col ≤ plTorusDist (Φ_col y))) ∧
    (((∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ csus_rB r₁' δ_col) ∨
      (∀ y ∈ annTriSet t, csus_rC r₂' δ_col ≤ plTorusDist (Φ_col y))) →
      0 < ((Φ_col t.2.1) 0 - (Φ_col t.1) 0) * ((Φ_col t.2.2) 2 - (Φ_col t.1) 2) -
          ((Φ_col t.2.1) 2 - (Φ_col t.1) 2) * ((Φ_col t.2.2) 0 - (Φ_col t.1) 0)))


def csus_arr_IsFlagSd1Base (V_out O_sub : Set R3) (Φ_col : R3 → R3)
    (c δ_col r₁ r₁' r₂' r₂ R_box : ℝ)
    (cells_βin cells_βout : List PolyCell3) (K K_fcore : List AnnTri3)
    (planes : List (R3 × ℝ)) (chambers : Finset (ArrSign planes.length))
    (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n)) : Prop :=
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let K₀ := arrBuildCombMan3 planes R_box chambers
  let K₁ := sdCombMan K₀
  let V_S₁ := csus_VS1 K₀ V_S₀
  HasCubeGridPlanes planes R_box 1 ∧
  (∀ τ ∈ K_fcore, ∃ h_c h₀ h₁ h₂ : R3 × ℝ,
    h_c ∈ planes ∧ h₀ ∈ planes ∧ h₁ ∈ planes ∧ h₂ ∈ planes ∧
    annTriSet τ = {y : R3 | inner ℝ h_c.1 y = h_c.2 ∧
      h₀.2 ≤ inner ℝ h₀.1 y ∧ h₁.2 ≤ inner ℝ h₁.1 y ∧ h₂.2 ≤ inner ℝ h₂.1 y}) ∧
  chambers.Nonempty ∧
  (∀ τ ∈ chambers, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 ∧
    arrClosedFace planes R_box τ ⊆ W_core) ∧
  (∀ τ ∈ arrRealizable planes R_box, arrRank planes τ = 3 →
    (arrRelInt planes R_box τ ∩ W_core).Nonempty → τ ∈ chambers) ∧
  (∀ τ ∈ chambers,
    (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (arrClosedFace planes R_box τ)) ∧
    (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r (arrClosedFace planes R_box τ)) ∧
    ((∀ y ∈ arrClosedFace planes R_box τ, (Φ_col y) 1 ≤ c) ∨
     (∀ y ∈ arrClosedFace planes R_box τ, c ≤ (Φ_col y) 1)) ∧
    (∀ r_cut ∈ ([r₁, r₁', csus_rA r₁' δ_col, csus_rB r₁' δ_col,
                 csus_rC r₂' δ_col, csus_rD r₂' δ_col, r₂', r₂] : List ℝ),
      (∀ y ∈ arrClosedFace planes R_box τ, plTorusDist (Φ_col y) ≤ r_cut) ∨
      (∀ y ∈ arrClosedFace planes R_box τ, r_cut ≤ plTorusDist (Φ_col y)))) ∧
  K₀.tets ≠ [] ∧ (K₀.tets.map tetFinset).Nodup ∧
  (∀ t ∈ K₀.tets, 0 < det3Vec (K₀.pos t.2.1 - K₀.pos t.1)
    (K₀.pos t.2.2.1 - K₀.pos t.1) (K₀.pos t.2.2.2 - K₀.pos t.1)) ∧
  Set.InjOn K₀.geomMap K₀.carrier ∧
  K₀.geomMap '' K₀.carrier = W_core ∧
  K₁.tets ≠ [] ∧ (K₁.tets.map tetFinset).Nodup ∧
  (∀ t₁ ∈ K₁.tets, 0 < det3Vec (K₁.pos t₁.2.1 - K₁.pos t₁.1)
    (K₁.pos t₁.2.2.1 - K₁.pos t₁.1) (K₁.pos t₁.2.2.2 - K₁.pos t₁.1)) ∧
  Set.InjOn K₁.geomMap K₁.carrier ∧
  K₁.geomMap '' K₁.carrier = W_core ∧
  (∀ w ∈ K₀.carrier, sdPsi K₀ w ∈ K₁.carrier ∧ K₁.geomMap (sdPsi K₀ w) = K₀.geomMap w) ∧
  (∀ v : Fin K₀.n, v ∈ V_S₀ ↔ K₀.pos v ∈ F_core) ∧
  (∀ v : Fin K₀.n, v ∈ V_S₀ → arrRank planes (arrVertOf planes R_box chambers v) ≤ 2 ∧
    arrClosedFace planes R_box (arrVertOf planes R_box chambers v) ⊆ F_core) ∧
  (∀ u ∈ V_S₀, ∀ v : Fin K₀.n,
    arrSignLe (arrVertOf planes R_box chambers v) (arrVertOf planes R_box chambers u) → v ∈ V_S₀) ∧
  (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ →
    ∃ f : Finset (Fin K₀.n), f.card = 3 ∧ K₀.isSimplexOf f ∧ σ ⊆ f ∧ f ⊆ V_S₀) ∧
  (∀ w ∈ K₀.carrier, K₀.geomMap w ∈ F_core ↔ ∀ v : Fin K₀.n, 0 < w v → v ∈ V_S₀) ∧
  (∀ u : Fin K₁.n, u ∈ V_S₁ ↔ K₁.pos u ∈ F_core) ∧
  (∀ w ∈ K₁.carrier, K₁.geomMap w ∈ F_core ↔ ∀ u : Fin K₁.n, 0 < w u → u ∈ V_S₁) ∧
  (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f → f ⊆ V_S₀ →
    ∃ τ ∈ K_fcore,
      (∀ v ∈ f, K₀.pos v ∈ annTriSet τ) ∧
      ∃ t_a t_b : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
        t_a ∈ K₀.tets ∧ t_b ∈ K₀.tets ∧ t_a ≠ t_b ∧
        f ⊆ tetFinset t_a ∧ f ⊆ tetFinset t_b ∧
        (∀ t₀ ∈ K₀.tets, f ⊆ tetFinset t₀ → t₀ = t_a ∨ t₀ = t_b) ∧
        (∀ w_a ∈ tetFinset t_a \ f, ∀ w_b ∈ tetFinset t_b \ f,
          0 < det3Vec (τ.2.1 - τ.1) (K₀.pos w_a - τ.1) (τ.2.2 - τ.1) *
              (-det3Vec (τ.2.1 - τ.1) (K₀.pos w_b - τ.1) (τ.2.2 - τ.1)))) ∧
  (∀ u ∈ V_S₁,
    let z := K₁.pos u
    (plTorusDist (Φ_col z) ≤ csus_rB r₁' δ_col ∨ csus_rC r₂' δ_col ≤ plTorusDist (Φ_col z)) →
    3 / 2 ≤ (Φ_col z) 0 ∧ (Φ_col z) 1 = c) ∧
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
    ((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 1 ≤ c) ∨
     (∀ y ∈ polyCellSet (tetCell T), c ≤ (Φ_col y) 1)) ∧
    (∀ r_cut ∈ ([r₁, r₁', csus_rA r₁' δ_col, csus_rB r₁' δ_col,
                 csus_rC r₂' δ_col, csus_rD r₂' δ_col, r₂', r₂] : List ℝ),
      (∀ y ∈ polyCellSet (tetCell T), plTorusDist (Φ_col y) ≤ r_cut) ∨
      (∀ y ∈ polyCellSet (tetCell T), r_cut ≤ plTorusDist (Φ_col y))) ∧
    ((∀ y ∈ polyCellSet (tetCell T), plTorusDist (Φ_col y) ≤ csus_rB r₁' δ_col) →
      (((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
        (∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
       ((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
        (∀ y ∈ polyCellSet (tetCell T), -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2)) ∧
       ∀ H ∈ cells_βin, ∀ h ∈ H,
        (∀ y ∈ polyCellSet (tetCell T), inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
        (∀ y ∈ polyCellSet (tetCell T), h.2 ≤ inner ℝ h.1 (Φ_col y)))) ∧
    ((∀ y ∈ polyCellSet (tetCell T), csus_rC r₂' δ_col ≤ plTorusDist (Φ_col y)) →
      (((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
        (∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
       ((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
        (∀ y ∈ polyCellSet (tetCell T), -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2)) ∧
       ∀ H ∈ cells_βout, ∀ h ∈ H,
        (∀ y ∈ polyCellSet (tetCell T), inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
        (∀ y ∈ polyCellSet (tetCell T), h.2 ≤ inner ℝ h.1 (Φ_col y)))))


def csus_arr_IsTwoSidedLinkBase (V_out O_sub : Set R3) (Φ_col : R3 → R3)
    (c δ_col r₁ r₁' r₂' r₂ R_box η₀ : ℝ) (K : List AnnTri3)
    (planes : List (R3 × ℝ)) (chambers : Finset (ArrSign planes.length))
    (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
    (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ) : Prop :=
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let K₀ := arrBuildCombMan3 planes R_box chambers
  let K₁ := sdCombMan K₀
  let V_S₁ := csus_VS1 K₀ V_S₀
  0 < η₀ ∧ η₀ ≤ 1 / 1024 ∧
  (∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → c + sgn * η₀ ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64)) ∧
  (∀ s ∈ sdVertFinset K₀, (s ∩ V_S₀).Nonempty → ¬ (s ⊆ V_S₀) →
    (sideOfSimp s = 1 ∨ sideOfSimp s = -1)) ∧
  (∀ s₁ ∈ sdVertFinset K₀, ∀ s₂ ∈ sdVertFinset K₀,
    s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂) ∧
  (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f → f ⊆ V_S₀ →
    ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      ∃! t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
        t₀ ∈ K₀.tets ∧ f ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = sgn) ∧
  (∀ t₁ ∈ K₁.tets, (tetFinset t₁ ∩ V_S₁).Nonempty → ¬ (tetFinset t₁ ⊆ V_S₁) →
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ u ∈ tetFinset t₁ \ V_S₁, u ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn ∅) ∧
  (∀ u ∈ Finset.univ \ V_S₁,
    let z := K₁.pos u
    0 ≤ (Φ_col z) 0 →
    (plTorusDist (Φ_col z) ≤ csus_rB r₁' δ_col ∨ csus_rC r₂' δ_col ≤ plTorusDist (Φ_col z)) →
    4 * η₀ ≤ |(Φ_col z) 1 - c| ∧
      ((sdSimplexDef K₀ u ∩ V_S₀).Nonempty →
        0 < sideOfSimp (sdSimplexDef K₀ u) * ((Φ_col z) 1 - c))) ∧
  (∀ p ∈ F_core, ∀ ε : ℝ, 0 < ε →
    ∃ (V_p U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
      IsOpen V_p ∧ p ∈ V_p ∧ V_p ⊆ Metric.ball p ε ∧
      Disjoint U_pos U_neg ∧
      V_p ∩ (W_core \ F_core) = U_pos ∪ U_neg ∧
      (∀ t₀ ∈ K₀.tets, (tetFinset t₀ ∩ V_S₀).Nonempty →
        ∀ z ∈ simplexCarrier K₀.n (tetFinset t₀),
          K₀.geomMap z ∈ V_p ∩ (W_core \ F_core) →
          (sideOfSimp (tetFinset t₀) = 1 ↔ K₀.geomMap z ∈ U_pos) ∧
          (sideOfSimp (tetFinset t₀) = -1 ↔ K₀.geomMap z ∈ U_neg)) ∧
      y_pos ∈ U_pos ∧ ContinuousOn H_pos (Set.Icc (0 : ℝ) 1 ×ˢ U_pos) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_pos, H_pos (s, y) ∈ U_pos) ∧
      (∀ y ∈ U_pos, H_pos (0, y) = y ∧ H_pos (1, y) = y_pos) ∧
      y_neg ∈ U_neg ∧ ContinuousOn H_neg (Set.Icc (0 : ℝ) 1 ×ˢ U_neg) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_neg, H_neg (s, y) ∈ U_neg) ∧
      (∀ y ∈ U_neg, H_neg (0, y) = y ∧ H_neg (1, y) = y_neg)) ∧
  (∀ v₀ ∈ V_S₀, arrRank planes (arrVertOf planes R_box chambers v₀) = 0 →
    ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      letI := Classical.propDecidable
      let D_tets := (K₀.tets.filter
        (fun t => decide (v₀ ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn))).toFinset
      let D_verts := (Finset.univ : Finset (Fin K₀.n)).filter
        (fun w => w ≠ v₀ ∧ ∃ t ∈ D_tets, w ∈ tetFinset t)
      let D_edges := (Finset.univ : Finset (Finset (Fin K₀.n))).filter
        (fun e => e.card = 2 ∧ v₀ ∉ e ∧ ∃ t ∈ D_tets, e ⊆ tetFinset t)
      ∃ T_cap : List AnnTri3,
        IsOrientedTriSurf2 T_cap ∧
        annSurfCarrier T_cap = {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 1} ∧
        annBdryCarrier T_cap = {x : R3 | x ∈ plCubeBdry 1 ∧ x 1 = 0} ∧
        annNegTwoChi T_cap = (-2 : ℤ) * ((D_verts.card : ℤ) - (D_edges.card : ℤ) + (D_tets.card : ℤ)))

def csus_sls_TetSliceHyp : Prop :=
  ∀ (T : Tet3) (inV0 : Fin 4 → Bool) (ℓ_C ℓ_A ℓ_B : R3 →ᵃ[ℝ] ℝ) (target_sgn : ℝ),
    0 < tetDet T →
    (target_sgn = 1 ∨ target_sgn = -1) →
    (∃ i : Fin 4, inV0 i = true) →
    (∃ j : Fin 4, inV0 j = false) →
    (let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
     (∀ i : Fin 4, ℓ_C (vtx i) = if inV0 i then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) →
     (∀ i : Fin 4, inV0 i = true → ℓ_B (vtx i) < 0) →
     (∀ i j : Fin 4, inV0 i = true → inV0 j = false →
       3 / 10 ≤ ℓ_C (vtx j) - ℓ_C (vtx i) ∧
       3 / 10 ≤ ℓ_A (vtx j) - ℓ_A (vtx i) ∧
       3 / 10 ≤ ℓ_B (vtx j) - ℓ_B (vtx i)) →
     (∀ k : Fin 4, (3 / 2 : ℝ) * ℓ_C (vtx k) ≤ ℓ_B (vtx k) - ℓ_A (vtx k)) →
     ∃ tris_T : List AnnTri3,
       let Δ_T := polyCellSet (tetCell T)
       let L_max : R3 → ℝ := fun y => max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y)
       let V0_fin := (Finset.univ : Finset (Fin 4)).filter (fun i => inV0 i = true)
       let V1_fin := (Finset.univ : Finset (Fin 4)).filter (fun j => inV0 j = false)
       let ξ_T : R3 := ((V1_fin.card : ℝ)⁻¹ • ∑ j ∈ V1_fin, vtx j) -
         ((V0_fin.card : ℝ)⁻¹ • ∑ i ∈ V0_fin, vtx i)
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
            ((segment ℝ e.1 e.2 = {y ∈ F_m | ℓ_C y = 0 ∧ ℓ_A y ≤ 0}) ∨
             ((∃ y ∈ F_m, ℓ_A y = 0 ∧ ℓ_C y < 0 ∧ 0 ≤ ℓ_B y) ∧
              segment ℝ e.1 e.2 = {y ∈ F_m | ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y}) ∨
             ((∃ y ∈ F_m, ℓ_B y = 0 ∧ 0 < ℓ_A y) ∧
              segment ℝ e.1 e.2 = {y ∈ F_m | ℓ_B y = 0 ∧ 0 ≤ ℓ_A y})))) ∧
       (letI := Classical.decEq R3
        let V_int := (annSurfVerts tris_T).filter (fun v =>
          @decide (v ∈ interior Δ_T) (Classical.propDecidable _))
        let E_int := ((annDirEdges tris_T).toFinset.image (fun e => ({e.1, e.2} : Finset R3))).filter
          (fun s => @decide (∃ e ∈ annDirEdges tris_T, s = {e.1, e.2} ∧
            (1 / 2 : ℝ) • (e.1 + e.2) ∈ interior Δ_T) (Classical.propDecidable _))
        (V_int.length : ℤ) - (E_int.card : ℤ) + (tris_T.length : ℤ) = 1))


noncomputable def csus_sls_starTets (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ) :
    List (Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n ×
      Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n) :=
  letI := Classical.propDecidable
  let V_S₁ := csus_VS1 K₀ V_S₀
  let L_sgn := csus_blockVerts K₀ V_S₀ sideOfSimp sgn ∅
  (sdCombMan K₀).tets.filter (fun t =>
    decide ((tetFinset t ∩ V_S₁).Nonempty ∧ (tetFinset t ∩ L_sgn).Nonempty))


def csus_sls_IsFaceSliceSeg (F : Set R3) (ℓ_C ℓ_A ℓ_B : R3 →ᵃ[ℝ] ℝ) (I : Set R3) : Prop :=
  (I = {y ∈ F | ℓ_C y = 0 ∧ ℓ_A y ≤ 0}) ∨
  ((∃ y ∈ F, ℓ_A y = 0 ∧ ℓ_C y < 0 ∧ 0 ≤ ℓ_B y) ∧
   I = {y ∈ F | ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y}) ∨
  ((∃ y ∈ F, ℓ_B y = 0 ∧ 0 < ℓ_A y) ∧
   I = {y ∈ F | ℓ_B y = 0 ∧ 0 ≤ ℓ_A y})


def csus_sls_IsPreSurf (S : List AnnTri3) : Prop :=
  S.Nodup ∧
  (annDirEdges S).Nodup ∧
  (∀ t ∈ S, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) ∧
  (∀ t₁ ∈ S, ∀ t₂ ∈ S,
    annTriSet t₁ ∩ annTriSet t₂ =
      convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)))


def csus_sls_IsStarSliceSystem (V_out O_sub : Set R3) (σ_ori : ℝ) (Φ_col : R3 → R3)
    (c δ_col r₁ r₁' r₂' r₂ η₀ sgn : ℝ)
    (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)) (sideOfSimp : Finset (Fin K₀.n) → ℝ)
    (ℓ_C_of ℓ_A_of ℓ_B_of :
      (Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n ×
        Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n) → (R3 →ᵃ[ℝ] ℝ))
    (trisOf :
      (Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n ×
        Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n) → List AnnTri3) : Prop :=
  letI := Classical.propDecidable
  let K₁ := sdCombMan K₀
  let V_S₁ := csus_VS1 K₀ V_S₀
  let L_sgn := csus_blockVerts K₀ V_S₀ sideOfSimp sgn ∅
  let starTets := csus_sls_starTets K₀ V_S₀ sideOfSimp sgn
  let target_sgn := sgn * σ_ori
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let Ψ_K := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
  let M_K := {y : R3 | y ∈ W_core ∧ 1 / 2 ≤ Ψ_K y}
  let S := starTets.flatMap trisOf
  (∀ t₁ ∈ K₁.tets,
    let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
    polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
    polyCellSet (tetCell T) = K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) ∧
    interior (polyCellSet (tetCell T)) =
      K₁.geomMap '' {w ∈ simplexCarrier K₁.n (tetFinset t₁) | ∀ u ∈ tetFinset t₁, 0 < w u} ∧
    ((∃ y ∈ polyCellSet (tetCell T), Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * (1 / 2)) → t₁ ∈ starTets)) ∧
  (∀ t₁ ∈ starTets,
    let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
    let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
    let idx : Fin 4 → Fin K₁.n := ![t₁.1, t₁.2.1, t₁.2.2.1, t₁.2.2.2]
    let inV0 : Fin 4 → Bool := fun i => decide (idx i ∈ V_S₁)
    let Δ_T := polyCellSet (tetCell T)
    let ℓ_C := ℓ_C_of t₁
    let ℓ_A := ℓ_A_of t₁
    let ℓ_B := ℓ_B_of t₁
    let L_max : R3 → ℝ := fun y => max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y)
    let V0_fin := (Finset.univ : Finset (Fin 4)).filter (fun i => inV0 i = true)
    let V1_fin := (Finset.univ : Finset (Fin 4)).filter (fun j => inV0 j = false)
    let ξ_T : R3 := ((V1_fin.card : ℝ)⁻¹ • ∑ j ∈ V1_fin, vtx j) -
      ((V0_fin.card : ℝ)⁻¹ • ∑ i ∈ V0_fin, vtx i)
    let tris_T := trisOf t₁
    0 < tetDet T ∧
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
     (V_int.length : ℤ) - (E_int.card : ℤ) + (tris_T.length : ℤ) = 1)) ∧
  (∀ t₁ ∈ starTets, ∀ t₂ ∈ starTets, ∀ f : Finset (Fin K₁.n),
    f.card = 3 → f ⊆ tetFinset t₁ → f ⊆ tetFinset t₂ →
    let F := convexHull ℝ ((f.image K₁.pos) : Set R3)
    ∀ I : Set R3,
      csus_sls_IsFaceSliceSeg F (ℓ_C_of t₁) (ℓ_A_of t₁) (ℓ_B_of t₁) I ↔
        csus_sls_IsFaceSliceSeg F (ℓ_C_of t₂) (ℓ_A_of t₂) (ℓ_B_of t₂) I) ∧
  annSurfCarrier S = {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * (1 / 2)} ∧
  annSurfCarrier S ⊆ M_K \ interior M_K ∧
  (∀ t ∈ S, ∃ y ∈ annTriSet t, r₁ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂) ∧
  (∀ t ∈ S,
    ((∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ csus_rA r₁' δ_col) ∨
     (∀ y ∈ annTriSet t, csus_rA r₁' δ_col ≤ plTorusDist (Φ_col y))) ∧
    ((∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ csus_rD r₂' δ_col) ∨
     (∀ y ∈ annTriSet t, csus_rD r₂' δ_col ≤ plTorusDist (Φ_col y))) ∧
    (((∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ csus_rA r₁' δ_col) ∨
      (∀ y ∈ annTriSet t, csus_rD r₂' δ_col ≤ plTorusDist (Φ_col y))) →
      0 < ((Φ_col t.2.1) 0 - (Φ_col t.1) 0) * ((Φ_col t.2.2) 2 - (Φ_col t.1) 2) -
          ((Φ_col t.2.1) 2 - (Φ_col t.1) 2) * ((Φ_col t.2.2) 0 - (Φ_col t.1) 0)))

def csus_bce_OrderComplexSpec (K₀ : CombMan3) : Prop :=
  let K₁ := sdCombMan K₀
  ∀ E : Finset (Fin K₁.n),
    K₁.isSimplexOf E ↔
      E.Nonempty ∧
      ∀ u₁ ∈ E, ∀ u₂ ∈ E,
        sdSimplexDef K₀ u₁ ⊆ sdSimplexDef K₀ u₂ ∨
        sdSimplexDef K₀ u₂ ⊆ sdSimplexDef K₀ u₁


noncomputable def csus_bce_BlockEdges (K₀ : CombMan3)
    (B_verts : Finset (Fin (sdCombMan K₀).n)) :
    Finset (Finset (Fin (sdCombMan K₀).n)) :=
  letI := Classical.propDecidable
  let K₁ := sdCombMan K₀
  (Finset.univ : Finset (Finset (Fin K₁.n))).filter
    (fun e => e.card = 2 ∧ K₁.isSimplexOf e ∧ e ⊆ B_verts)


noncomputable def csus_bce_BlockTris (K₀ : CombMan3)
    (B_verts : Finset (Fin (sdCombMan K₀).n)) :
    Finset (Finset (Fin (sdCombMan K₀).n)) :=
  letI := Classical.propDecidable
  let K₁ := sdCombMan K₀
  (Finset.univ : Finset (Finset (Fin K₁.n))).filter
    (fun f => f.card = 3 ∧ K₁.isSimplexOf f ∧ f ⊆ B_verts)


def csus_bce_BlockGraphConn (K₀ : CombMan3)
    (B_verts : Finset (Fin (sdCombMan K₀).n)) : Prop :=
  B_verts.Nonempty ∧
  ∀ A : Finset (Fin (sdCombMan K₀).n),
    A.Nonempty → A ⊆ B_verts →
    (∀ u ∈ A, ∀ v ∈ B_verts, {u, v} ∈ csus_bce_BlockEdges K₀ B_verts → v ∈ A) →
    A = B_verts


def csus_bce_CubeCapEulerProp : Prop :=
  ∀ T_cap : List AnnTri3,
    IsOrientedTriSurf2 T_cap →
    annSurfCarrier T_cap = {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 1} →
    annBdryCarrier T_cap = {x : R3 | x ∈ plCubeBdry 1 ∧ x 1 = 0} →
    annNegTwoChi T_cap = -2


def csus_bce_ConvexPolyEulerProp : Prop :=
  ∀ (H_poly : List ((ℝ × ℝ) × ℝ)) (S_poly : List AnnTri3),
    H_poly ≠ [] →
    (∀ h ∈ H_poly, 0 < h.2) →
    (∀ u : R3, u 1 = 0 → (∀ h ∈ H_poly, dot2D h.1 (u 0, u 2) ≤ h.2) →
      |u 0| < 2 ∧ |u 2| < 2) →
    S_poly ≠ [] →
    IsOrientedTriSurf2 S_poly →
    annSurfCarrier S_poly =
      {u : R3 | u 1 = 0 ∧ ∀ h ∈ H_poly, dot2D h.1 (u 0, u 2) ≤ h.2} →
    annBdryCarrier S_poly =
      {u : R3 | u 1 = 0 ∧ ∀ h ∈ H_poly, dot2D h.1 (u 0, u 2) ≤ h.2} \
      {u : R3 | u 1 = 0 ∧ ∀ h ∈ H_poly, dot2D h.1 (u 0, u 2) < h.2} →
    annNegTwoChi S_poly = -2

def InjAffineTriSurfPushProp : Prop :=
  (∀ (p₀ p₁ p₂ : R3) (A : R3 →ᵃ[ℝ] R3),
    ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
    Set.InjOn A (convexHull ℝ ({p₀, p₁, p₂} : Set R3)) →
    ¬ Collinear ℝ ({A p₀, A p₁, A p₂} : Set R3)) ∧
  (∀ (S : List AnnTri3) (f : R3 → R3),
    IsOrientedTriSurf2 S →
    Set.InjOn f (annSurfCarrier S) →
    (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
    (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
     IsOrientedTriSurf2 S' ∧
     annSurfCarrier S' = f '' annSurfCarrier S ∧
     annBdryCarrier S' = f '' annBdryCarrier S ∧
     annNegTwoChi S' = annNegTwoChi S))


def PlanarSquareFrameZeroChiProp : Prop :=
  ∀ (c r₁ r₂ : ℝ) (T_cap : List AnnTri3),
    0 < r₁ →
    r₁ < r₂ →
    IsOrientedTriSurf2 T_cap →
    annSurfCarrier T_cap = planarFrame c r₁ r₂ →
    annBdryCarrier T_cap = planarFrameBdry c r₁ ∪ planarFrameBdry c r₂ →
    annNegTwoChi T_cap = 0


def TriSurfPartitionFansChiAddProp : Prop :=
  ∀ (S : List AnnTri3) (P : AnnTri3 → Bool),
    IsOrientedTriSurf2 S →
    (∀ v ∈ annSurfVerts S,
      (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
      (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
      (∀ w : R3, (v, w) ∉ annBdryEdges S) ∧
      (∃ u₁ u₂ : R3, ∀ x : R3, x ≠ v →
        (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧
          x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
        (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧
          x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
        x = u₁ ∨ x = u₂)) →
    (let S_lo := S.filter (fun t => P t)
     let S_hi := S.filter (fun t => !P t)
     IsOrientedTriSurf2 S_lo ∧
     IsOrientedTriSurf2 S_hi ∧
     annNegTwoChi S = annNegTwoChi S_lo + annNegTwoChi S_hi ∧
     (∀ v ∈ annSurfVerts S_lo, v ∈ annSurfVerts S_hi →
       ∃ x : R3, (v, x) ∈ annDirEdges S_lo ∧ (x, v) ∈ annDirEdges S_hi) ∧
     (∀ e : R3 × R3, e ∈ annBdryEdges S_lo ↔
       (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_lo) ∨
       (e ∈ annDirEdges S_lo ∧ (e.2, e.1) ∈ annDirEdges S_hi)) ∧
     (∀ e : R3 × R3, e ∈ annBdryEdges S_hi ↔
       (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_hi) ∨
       (e ∈ annDirEdges S_hi ∧ (e.2, e.1) ∈ annDirEdges S_lo)))


def GlobalPALatticeProp : Prop :=
  (∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c)) ∧
  (∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x)) ∧
  (∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
    IsGlobalPA (fun x => f x + g x) ∧
    IsGlobalPA (fun x => f x - g x) ∧
    IsGlobalPA (fun x => max (f x) (g x)) ∧
    IsGlobalPA (fun x => min (f x) (g x)))


def SqTubeCylZeroChiProp : Prop :=
  ∀ (x_lo x_hi : ℝ) (p : ℝ × ℝ) (r₀ : ℝ) (T_cyl : List AnnTri3),
    x_lo < x_hi →
    0 < r₀ →
    IsOrientedTriSurf2 T_cyl →
    annSurfCarrier T_cyl =
      {u : R3 | x_lo ≤ u 0 ∧ u 0 ≤ x_hi ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} →
    annBdryCarrier T_cyl =
      {u : R3 | (u 0 = x_lo ∨ u 0 = x_hi) ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} →
    annNegTwoChi T_cyl = 0


noncomputable def neckSliceBdryPt (p : ℝ × ℝ) (side : Fin 4) (x₀ sgn t_star : ℝ) : R3 :=
  if side.val = 0 ∨ side.val = 2 then
    BraidClosure.mkR3 x₀ (p.1 + sgn * (1 / 128)) t_star
  else
    BraidClosure.mkR3 x₀ t_star (p.2 + sgn * (1 / 128))

noncomputable def csus_tsl_triNormal (σ_ori : ℝ) (τ : AnnTri3) : R3 :=
  σ_ori • crossR3 (τ.2.2 - τ.1) (τ.2.1 - τ.1)


def csus_tsl_triRelInt (τ : AnnTri3) : Set R3 :=
  {y : R3 | y ∈ annTriSet τ ∧
    y ∉ segment ℝ τ.1 τ.2.1 ∧
    y ∉ segment ℝ τ.2.1 τ.2.2 ∧
    y ∉ segment ℝ τ.2.2 τ.1}


def csus_tsl_IsCalibratedHalfChart (W_core F_core : Set R3) (σ_ori : ℝ) (Φ_col : R3 → R3)
    (r₁ r₂ : ℝ) (K_fcore : List AnnTri3) (p : R3) (ε : ℝ)
    (V_p O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3)
    (H_pos H_neg : ℝ × R3 → R3) : Prop :=
  IsOpen V_p ∧ p ∈ V_p ∧ V_p ⊆ Metric.ball p ε ∧
  IsOpen O_pos ∧ IsOpen O_neg ∧ Disjoint O_pos O_neg ∧
  O_pos ⊆ V_p ∧ O_neg ⊆ V_p ∧
  U_pos = W_core ∩ O_pos ∧ U_neg = W_core ∩ O_neg ∧
  Disjoint U_pos U_neg ∧
  V_p ∩ (W_core \ F_core) = U_pos ∪ U_neg ∧
  y_pos ∈ U_pos ∧ ContinuousOn H_pos (Set.Icc (0 : ℝ) 1 ×ˢ U_pos) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_pos, H_pos (s, y) ∈ U_pos) ∧
  (∀ y ∈ U_pos, H_pos (0, y) = y ∧ H_pos (1, y) = y_pos) ∧
  y_neg ∈ U_neg ∧ ContinuousOn H_neg (Set.Icc (0 : ℝ) 1 ×ˢ U_neg) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_neg, H_neg (s, y) ∈ U_neg) ∧
  (∀ y ∈ U_neg, H_neg (0, y) = y ∧ H_neg (1, y) = y_neg) ∧
  (∀ τ ∈ K_fcore, ∀ q ∈ V_p ∩ csus_tsl_triRelInt τ,
    r₁ < plTorusDist (Φ_col q) → plTorusDist (Φ_col q) < r₂ →
    ∃ δ_q : ℝ, 0 < δ_q ∧ ∀ s ∈ Set.Ioo (0 : ℝ) δ_q,
      q + s • csus_tsl_triNormal σ_ori τ ∈ U_pos ∧
      q - s • csus_tsl_triNormal σ_ori τ ∈ U_neg)


def csus_tsl_IsInteriorConeChart (W_core F_core : Set R3) (σ_ori : ℝ) (Φ_col : R3 → R3)
    (r₁ r₂ : ℝ) (K_fcore : List AnnTri3) (p : R3) (ε : ℝ)
    (ρ : ℝ) (V_γ : List R3) (α_hat α_hat_inv : R3 → R3) (ε_p : ℝ)
    (V_p U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3) : Prop :=
  0 < ρ ∧
  {y : R3 | y - p ∈ closedCube3 ρ} ⊆ interior W_core ∩ Metric.ball p ε ∧
  V_p = {y : R3 | y - p ∈ openCube3 ρ} ∧
  SegmentSimple V_γ ∧ plEdgeUnion V_γ ⊆ plCubeBdry 1 ∧
  {y : R3 | y - p ∈ closedCube3 ρ} ∩ F_core =
    {y : R3 | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ plEdgeUnion V_γ, y = p + (s * ρ) • q} ∧
  IsPLHomeoOn (closedCube3 1) (closedCube3 1) α_hat α_hat_inv ∧
  α_hat 0 = 0 ∧
  α_hat '' openCube3 1 = openCube3 1 ∧
  α_hat '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} =
    {z : R3 | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ plEdgeUnion V_γ, z = s • q} ∧
  (ε_p = 1 ∨ ε_p = -1) ∧
  U_pos = {y : R3 | y ∈ V_p ∧ 0 < ε_p * (α_hat_inv (ρ⁻¹ • (y - p))) 1} ∧
  U_neg = {y : R3 | y ∈ V_p ∧ ε_p * (α_hat_inv (ρ⁻¹ • (y - p))) 1 < 0} ∧
  csus_tsl_IsCalibratedHalfChart W_core F_core σ_ori Φ_col r₁ r₂ K_fcore p ε
    V_p U_pos U_neg U_pos U_neg y_pos y_neg H_pos H_neg


def csus_tsl_IsCollarHalfChart (W_core F_core : Set R3) (σ_ori : ℝ) (Φ_col : R3 → R3)
    (c δ_col r₁ r₁' r₂' r₂ : ℝ) (K_fcore : List AnnTri3) (p : R3) (ε : ℝ)
    (V_p O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3)
    (H_pos H_neg : ℝ × R3 → R3) : Prop :=
  IsOpen V_p ∧ p ∈ V_p ∧ V_p ⊆ Metric.ball p ε ∧
  IsOpen O_pos ∧ IsOpen O_neg ∧ Disjoint O_pos O_neg ∧
  O_pos ⊆ V_p ∧ O_neg ⊆ V_p ∧
  (∀ y ∈ O_pos, c < (Φ_col y) 1) ∧
  (∀ y ∈ O_neg, (Φ_col y) 1 < c) ∧
  (plTorusDist (Φ_col p) < csus_rB r₁' δ_col →
    ∀ y ∈ V_p, plTorusDist (Φ_col y) < csus_rB r₁' δ_col) ∧
  (csus_rC r₂' δ_col < plTorusDist (Φ_col p) →
    ∀ y ∈ V_p, csus_rC r₂' δ_col < plTorusDist (Φ_col y)) ∧
  U_pos = W_core ∩ O_pos ∧ U_neg = W_core ∩ O_neg ∧
  Disjoint U_pos U_neg ∧
  V_p ∩ (W_core \ F_core) = U_pos ∪ U_neg ∧
  y_pos ∈ U_pos ∧ ContinuousOn H_pos (Set.Icc (0 : ℝ) 1 ×ˢ U_pos) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_pos, H_pos (s, y) ∈ U_pos) ∧
  (∀ y ∈ U_pos, H_pos (0, y) = y ∧ H_pos (1, y) = y_pos) ∧
  y_neg ∈ U_neg ∧ ContinuousOn H_neg (Set.Icc (0 : ℝ) 1 ×ˢ U_neg) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_neg, H_neg (s, y) ∈ U_neg) ∧
  (∀ y ∈ U_neg, H_neg (0, y) = y ∧ H_neg (1, y) = y_neg) ∧
  (∀ τ ∈ K_fcore, ∀ q ∈ V_p ∩ csus_tsl_triRelInt τ,
    r₁ < plTorusDist (Φ_col q) → plTorusDist (Φ_col q) < r₂ →
    (plTorusDist (Φ_col q) < csus_rB r₁' δ_col ∨ csus_rC r₂' δ_col < plTorusDist (Φ_col q)) →
    ∃ δ_q : ℝ, 0 < δ_q ∧ ∀ s ∈ Set.Ioo (0 : ℝ) δ_q,
      q + s • csus_tsl_triNormal σ_ori τ ∈ U_pos ∧
      q - s • csus_tsl_triNormal σ_ori τ ∈ U_neg)


def csus_tsl_IsCoherentSideSpec (V_out O_sub : Set R3) (Φ_col : R3 → R3)
    (c δ_col r₁ r₁' r₂' r₂ R_box η₀ : ℝ) (K : List AnnTri3)
    (planes : List (R3 × ℝ)) (chambers : Finset (ArrSign planes.length))
    (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
    (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ) : Prop :=
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let K₀ := arrBuildCombMan3 planes R_box chambers
  let K₁ := sdCombMan K₀
  let V_S₁ := csus_VS1 K₀ V_S₀
  0 < η₀ ∧ η₀ ≤ 1 / 1024 ∧
  (∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → c + sgn * η₀ ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64)) ∧
  (∀ s ∈ sdVertFinset K₀, (s ∩ V_S₀).Nonempty → ¬ (s ⊆ V_S₀) →
    (sideOfSimp s = 1 ∨ sideOfSimp s = -1)) ∧
  (∀ s₁ ∈ sdVertFinset K₀, ∀ s₂ ∈ sdVertFinset K₀,
    s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂) ∧
  (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f → f ⊆ V_S₀ →
    ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      ∃! t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
        t₀ ∈ K₀.tets ∧ f ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = sgn) ∧
  (∀ t₁ ∈ K₁.tets, (tetFinset t₁ ∩ V_S₁).Nonempty → ¬ (tetFinset t₁ ⊆ V_S₁) →
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ u ∈ tetFinset t₁ \ V_S₁, u ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn ∅) ∧
  (∀ u ∈ Finset.univ \ V_S₁,
    let z := K₁.pos u
    0 ≤ (Φ_col z) 0 →
    (plTorusDist (Φ_col z) ≤ csus_rB r₁' δ_col ∨ csus_rC r₂' δ_col ≤ plTorusDist (Φ_col z)) →
    4 * η₀ ≤ |(Φ_col z) 1 - c| ∧
      ((sdSimplexDef K₀ u ∩ V_S₀).Nonempty →
        0 < sideOfSimp (sdSimplexDef K₀ u) * ((Φ_col z) 1 - c))) ∧
  (∀ p ∈ F_core, ∀ ε : ℝ, 0 < ε →
    ∃ (V_p U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
      IsOpen V_p ∧ p ∈ V_p ∧ V_p ⊆ Metric.ball p ε ∧
      Disjoint U_pos U_neg ∧
      V_p ∩ (W_core \ F_core) = U_pos ∪ U_neg ∧
      (∀ t₀ ∈ K₀.tets, (tetFinset t₀ ∩ V_S₀).Nonempty →
        ∀ z ∈ simplexCarrier K₀.n (tetFinset t₀),
          K₀.geomMap z ∈ V_p ∩ (W_core \ F_core) →
          (sideOfSimp (tetFinset t₀) = 1 ↔ K₀.geomMap z ∈ U_pos) ∧
          (sideOfSimp (tetFinset t₀) = -1 ↔ K₀.geomMap z ∈ U_neg)) ∧
      y_pos ∈ U_pos ∧ ContinuousOn H_pos (Set.Icc (0 : ℝ) 1 ×ˢ U_pos) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_pos, H_pos (s, y) ∈ U_pos) ∧
      (∀ y ∈ U_pos, H_pos (0, y) = y ∧ H_pos (1, y) = y_pos) ∧
      y_neg ∈ U_neg ∧ ContinuousOn H_neg (Set.Icc (0 : ℝ) 1 ×ˢ U_neg) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_neg, H_neg (s, y) ∈ U_neg) ∧
      (∀ y ∈ U_neg, H_neg (0, y) = y ∧ H_neg (1, y) = y_neg))

def tst_IsLiftedPolyFan (Δ_T P : Set R3) (ξ_T : R3) (target_sgn : ℝ)
    (b : R3) (Q : List R3) : Prop :=
  let tris := pullbackStarTris b Q
  3 ≤ Q.length ∧
  Q.Nodup ∧
  b ∈ P ∧
  b ∈ interior Δ_T ∧
  (∀ q ∈ Q, q ∈ P ∧ q ∉ interior Δ_T) ∧
  P = annSurfCarrier tris ∧
  tris.Nodup ∧
  (annDirEdges tris).Nodup ∧
  (∀ τ ∈ tris,
    ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) ∧
    τ.1 = b ∧ τ.2.1 ∈ Q ∧ τ.2.2 ∈ Q ∧
    (annTriSet τ ∩ (Δ_T \ interior Δ_T) =
      segment ℝ τ.2.1 τ.2.2 ∩ (Δ_T \ interior Δ_T)) ∧
    0 < target_sgn * det3Vec (τ.2.1 - τ.1) ξ_T (τ.2.2 - τ.1)) ∧
  (∀ τ₁ ∈ tris, ∀ τ₂ ∈ tris,
    annTriSet τ₁ ∩ annTriSet τ₂ =
      convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3))) ∧
  (∀ L : R3 →ᵃ[ℝ] ℝ, (∀ y ∈ P, 0 ≤ L y) → 0 < L b →
    ({y ∈ P | L y = 0} = ∅ ∨
     (∃ q ∈ Q, {y ∈ P | L y = 0} = {q}) ∨
     (∃ i : Fin Q.length,
       {y ∈ P | L y = 0} =
         segment ℝ (Q[i.val]'i.isLt)
           (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))))

open Classical in
noncomputable def csus_mf_undirEdges (S : List AnnTri3) : Finset (Finset R3) :=
  ((annDirEdges S).toFinset).image (fun e => ({e.1, e.2} : Finset R3))


open Classical in
noncomputable def csus_mf_rankVerts (planes : List (R3 × ℝ)) (R_box : ℝ)
    (chambers : Finset (ArrSign planes.length))
    (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
    (k : ℕ) : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) :=
  V_S₀.filter (fun v => arrRank planes (arrVertOf planes R_box chambers v) = k)


open Classical in
noncomputable def csus_mf_cellVerts (planes : List (R3 × ℝ)) (S : List AnnTri3)
    (τ : ArrSign planes.length) : Finset R3 :=
  ((annSurfVerts S).toFinset).filter (fun q => arrPtSign planes q = τ)


open Classical in
noncomputable def csus_mf_cellEdges (planes : List (R3 × ℝ)) (S : List AnnTri3)
    (τ : ArrSign planes.length) : Finset (Finset R3) :=
  (((annDirEdges S).toFinset).filter
    (fun e => arrPtSign planes ((1 / 2 : ℝ) • (e.1 + e.2)) = τ)).image
    (fun e => ({e.1, e.2} : Finset R3))


open Classical in
noncomputable def csus_mf_cellTris (planes : List (R3 × ℝ)) (S : List AnnTri3)
    (τ : ArrSign planes.length) : List AnnTri3 :=
  S.filter (fun t => decide (arrPtSign planes (triCentroid t) = τ))


open Classical in
def csus_mf_OrientedSurfToolkitProp : Prop :=
  ∀ S : List AnnTri3, IsOrientedTriSurf2 S →
    annNegTwoChi S = (-2 : ℤ) *
      (((annSurfVerts S).toFinset.card : ℤ) -
       ((csus_mf_undirEdges S).card : ℤ) +
       (S.length : ℤ)) ∧
    (((annSurfVerts S).toFinset.filter
      (fun v => ∃ w : R3, (v, w) ∈ annBdryEdges S)).card =
        (annBdryEdges S).length) ∧
    (∀ e ∈ annDirEdges S,
      e.1 ≠ e.2 ∧
      e.1 ∈ (annSurfVerts S).toFinset ∧
      e.2 ∈ (annSurfVerts S).toFinset) ∧
    (∀ e₁ ∈ annDirEdges S, ∀ e₂ ∈ annDirEdges S,
      segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2 =
        convexHull ℝ (({e₁.1, e₁.2} : Set R3) ∩ {e₂.1, e₂.2})) ∧
    (∀ e ∈ annDirEdges S, ∀ q ∈ (annSurfVerts S).toFinset,
      q ∉ openSegment ℝ e.1 e.2) ∧
    (∀ t ∈ S, ∀ w₀ w₁ w₂ : ℝ,
      0 < w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
      ∀ q ∈ (annSurfVerts S).toFinset,
        q ≠ w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2) ∧
    (∀ t ∈ S, ∀ y ∈ annTriSet t,
      y ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∨
      y ∈ openSegment ℝ t.1 t.2.1 ∨
      y ∈ openSegment ℝ t.2.1 t.2.2 ∨
      y ∈ openSegment ℝ t.2.2 t.1 ∨
      ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        y = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2) ∧
    (∀ e ∈ annDirEdges S, ∀ t ∈ S,
      (1 / 2 : ℝ) • (e.1 + e.2) ∈ annTriSet t →
      (({e.1, e.2} : Set R3) ⊆ {t.1, t.2.1, t.2.2}))


def csus_mf_IsArrCutSurf (planes : List (R3 × ℝ)) (R_box : ℝ)
    (chambers : Finset (ArrSign planes.length))
    (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
    (F_core : Set R3) (K_fcore S_cut : List AnnTri3) : Prop :=
  let K₀ := arrBuildCombMan3 planes R_box chambers
  HasCubeGridPlanes planes R_box 1 ∧
  ArrPosetDiamondAndCarrierSpec planes R_box 1 ∧
  chambers.Nonempty ∧
  (∀ τ ∈ chambers, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 ∧
    arrClosedFace planes R_box τ ⊆ openCube3 R_box) ∧
  F_core ⊆ (⋃ τ ∈ chambers, arrClosedFace planes R_box τ) ∧
  (∀ v : Fin K₀.n, v ∈ V_S₀ ↔ K₀.pos v ∈ F_core) ∧
  (∀ v ∈ V_S₀, arrRank planes (arrVertOf planes R_box chambers v) ≤ 2 ∧
    arrClosedFace planes R_box (arrVertOf planes R_box chambers v) ⊆ F_core) ∧
  (∀ u ∈ V_S₀, ∀ v : Fin K₀.n,
    arrSignLe (arrVertOf planes R_box chambers v) (arrVertOf planes R_box chambers u) →
    v ∈ V_S₀) ∧
  (∀ τ_tri ∈ K_fcore, ∃ h_c h₀ h₁ h₂ : R3 × ℝ,
    h_c ∈ planes ∧ h₀ ∈ planes ∧ h₁ ∈ planes ∧ h₂ ∈ planes ∧
    annTriSet τ_tri = {y : R3 | inner ℝ h_c.1 y = h_c.2 ∧
      h₀.2 ≤ inner ℝ h₀.1 y ∧ h₁.2 ≤ inner ℝ h₁.1 y ∧ h₂.2 ≤ inner ℝ h₂.1 y}) ∧
  annSurfCarrier K_fcore = F_core ∧
  IsOrientedTriSurf2 S_cut ∧
  annSurfCarrier S_cut = F_core ∧
  (∀ t' ∈ S_cut, ∃ τ_tri ∈ K_fcore, annTriSet t' ⊆ annTriSet τ_tri) ∧
  (∀ t' ∈ S_cut, ∀ p ∈ planes,
    (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
    (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y))


open Classical in
def csus_mf_ArrStratSpec (planes : List (R3 × ℝ)) (R_box : ℝ)
    (chambers : Finset (ArrSign planes.length))
    (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
    (F_core : Set R3) (S_cut : List AnnTri3) : Prop :=
  (∀ y ∈ F_core, ∃ v ∈ V_S₀, arrPtSign planes y = arrVertOf planes R_box chambers v) ∧
  (∀ t' ∈ S_cut,
    let τ := arrPtSign planes (triCentroid t')
    (∃ v₂ ∈ csus_mf_rankVerts planes R_box chambers V_S₀ 2,
      arrVertOf planes R_box chambers v₂ = τ) ∧
    annTriSet t' ⊆ arrClosedFace planes R_box τ ∧
    (∀ w₀ w₁ w₂ : ℝ, 0 < w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
      arrPtSign planes (w₀ • t'.1 + w₁ • t'.2.1 + w₂ • t'.2.2) = τ)) ∧
  (∀ e ∈ annDirEdges S_cut,
    let τ := arrPtSign planes ((1 / 2 : ℝ) • (e.1 + e.2))
    (∃ v ∈ V_S₀, arrVertOf planes R_box chambers v = τ) ∧
    1 ≤ arrRank planes τ ∧ arrRank planes τ ≤ 2 ∧
    segment ℝ e.1 e.2 ⊆ arrClosedFace planes R_box τ ∧
    (∀ y ∈ openSegment ℝ e.1 e.2, arrPtSign planes y = τ)) ∧
  (((annSurfVerts S_cut).toFinset).card =
    ∑ v ∈ V_S₀, (csus_mf_cellVerts planes S_cut (arrVertOf planes R_box chambers v)).card) ∧
  ((csus_mf_undirEdges S_cut).card =
    ∑ v ∈ V_S₀, (csus_mf_cellEdges planes S_cut (arrVertOf planes R_box chambers v)).card) ∧
  (S_cut.length =
    ∑ v₂ ∈ csus_mf_rankVerts planes R_box chambers V_S₀ 2,
      (csus_mf_cellTris planes S_cut (arrVertOf planes R_box chambers v₂)).length) ∧
  (∀ v₀ ∈ csus_mf_rankVerts planes R_box chambers V_S₀ 0,
    let τ₀ := arrVertOf planes R_box chambers v₀
    csus_mf_cellVerts planes S_cut τ₀ = {arrBary planes R_box τ₀} ∧
    (csus_mf_cellEdges planes S_cut τ₀).card = 0) ∧
  (∀ v₁ ∈ csus_mf_rankVerts planes R_box chambers V_S₀ 1,
    let τ₁ := arrVertOf planes R_box chambers v₁
    (((csus_mf_cellVerts planes S_cut τ₁).card : ℤ) -
      ((csus_mf_cellEdges planes S_cut τ₁).card : ℤ) = -1) ∧
    (∀ q ∈ csus_mf_cellVerts planes S_cut τ₁,
      ((csus_mf_cellEdges planes S_cut τ₁).filter (fun u => q ∈ u)).card = 2) ∧
    (∀ v₀ ∈ csus_mf_rankVerts planes R_box chambers V_S₀ 0,
      arrSignLe (arrVertOf planes R_box chambers v₀) τ₁ →
      ((csus_mf_cellEdges planes S_cut τ₁).filter
        (fun u => arrBary planes R_box (arrVertOf planes R_box chambers v₀) ∈ u)).card = 1))

def pbSimplePolyArc2D (A : List (ℝ × ℝ)) : Prop :=
  2 ≤ A.length ∧
  (∀ i : Fin (A.length - 1),
    A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) ≠
      A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) ∧
  (∀ i j : Fin (A.length - 1), i.val + 1 = j.val →
    segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
        (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) ∩
      segment ℝ (A[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
        (A[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)) ⊆
      {A[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))}) ∧
  (∀ i j : Fin (A.length - 1), i.val + 2 ≤ j.val →
    Disjoint
      (segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
        (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)))
      (segment ℝ (A[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
        (A[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))))


def pbPrismExtDom (c₁ δ_x : ℝ) : Set R3 :=
  {u : R3 | |u 0| ≤ c₁ + (1 / 2 : ℝ) * δ_x ∧ |u 1| ≤ 1 ∧ |u 2| ≤ 1}


def pbPrismDom (c₁ : ℝ) : Set R3 :=
  {u : R3 | |u 0| ≤ c₁ ∧ |u 1| ≤ 1 ∧ |u 2| ≤ 1}


def pbPrismCoreBox (c_c : ℝ) : Set R3 :=
  {u : R3 | |u 0| ≤ c_c ∧ |u 1| ≤ 1 ∧ |u 2| ≤ 3 / 4}


def pbPrismChartSpec (h_tilde h_tilde_inv : R3 → R3)
    (c₁ δ_x R_m c_c c_d : ℝ) (side : Fin 4) (s_k ε : ℝ)
    (Ψ Ψ_inv : R3 → R3) (c_flat : ℝ) : Prop :=
  let p := neckCenter R_m side s_k
  let P_ext := pbPrismExtDom c₁ δ_x
  c_c ≤ c_flat ∧ c_flat < c_d ∧
  IsPLHomeoOn P_ext (Ψ '' P_ext) Ψ Ψ_inv ∧
  IsOpen (Ψ '' {u : R3 | |u 0| < c₁ + (1 / 2 : ℝ) * δ_x ∧ |u 1| < 1 ∧ |u 2| < 7 / 8}) ∧
  Ψ '' pbPrismDom c₁ ⊆
    h_tilde '' {v : R3 | |v 0| ≤ c₁ ∧ |v 1 - p.1| < 9 / 1024 ∧ |v 2 - p.2| < 9 / 1024} ∧
  (∀ u ∈ P_ext, c₁ < |u 0| → c₁ < |h_tilde_inv (Ψ u) 0|) ∧
  (∀ u ∈ P_ext, |u 0| ≤ c_c → |h_tilde_inv (Ψ u) 0| ≤ c_flat) ∧
  (∀ u ∈ pbPrismDom c₁, c_c ≤ |u 0| →
    (h_tilde_inv (Ψ u)) 0 = u 0 ∧
    (max (|h_tilde_inv (Ψ u) 1|) (|h_tilde_inv (Ψ u) 2|) = R_m ↔ u 1 = 0)) ∧
  (∀ u₀ ∈ Set.Icc (-c₁) c₁, ∀ u₂ ∈ Set.Icc (-1 : ℝ) 1, c_c ≤ |u₀| →
    Ψ (BraidClosure.mkR3 u₀ 0 u₂) =
      h_tilde (sqTubePerimPt u₀ (0, 0) R_m (neckCutPerimVal R_m side s_k (1 / 128 + ε * u₂)))) ∧
  (∀ u₀ ∈ Set.Icc (-c₁) c₁, ∀ u₂ ∈ Set.Icc (-1 : ℝ) 1,
    max (|h_tilde_inv (Ψ (BraidClosure.mkR3 u₀ (-1) u₂)) 1|)
        (|h_tilde_inv (Ψ (BraidClosure.mkR3 u₀ (-1) u₂)) 2|) < R_m - 3 / 512 ∧
    R_m + 3 / 512 <
      max (|h_tilde_inv (Ψ (BraidClosure.mkR3 u₀ 1 u₂)) 1|)
          (|h_tilde_inv (Ψ (BraidClosure.mkR3 u₀ 1 u₂)) 2|))


def pbInjAffineSurfProp : Prop :=
  ∀ (S : List AnnTri3) (f : R3 → R3),
    IsOrientedTriSurf2 S →
    Set.InjOn f (annSurfCarrier S) →
    (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
    (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
     IsOrientedTriSurf2 S' ∧
     annSurfCarrier S' = f '' annSurfCarrier S ∧
     annBdryCarrier S' = f '' annBdryCarrier S ∧
     annNegTwoChi S' = annNegTwoChi S)


def pbPartitionChiAddProp : Prop :=
  ∀ (S : List AnnTri3) (P : AnnTri3 → Bool),
    IsOrientedTriSurf2 S →
    (∀ v ∈ annSurfVerts S,
      (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
      (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
      (∀ w : R3, (v, w) ∉ annBdryEdges S) ∧
      (∃ u₁ u₂ : R3, ∀ x : R3, x ≠ v →
        (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧
          x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
        (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧
          x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
        x = u₁ ∨ x = u₂)) →
    (let S_lo := S.filter (fun t => P t)
     let S_hi := S.filter (fun t => !P t)
     IsOrientedTriSurf2 S_lo ∧
     IsOrientedTriSurf2 S_hi ∧
     annNegTwoChi S = annNegTwoChi S_lo + annNegTwoChi S_hi ∧
     (∀ v ∈ annSurfVerts S_lo, v ∈ annSurfVerts S_hi →
       ∃ x : R3, (v, x) ∈ annDirEdges S_lo ∧ (x, v) ∈ annDirEdges S_hi) ∧
     (∀ e : R3 × R3, e ∈ annBdryEdges S_lo ↔
       (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_lo) ∨
       (e ∈ annDirEdges S_lo ∧ (e.2, e.1) ∈ annDirEdges S_hi)) ∧
     (∀ e : R3 × R3, e ∈ annBdryEdges S_hi ↔
       (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_hi) ∨
       (e ∈ annDirEdges S_hi ∧ (e.2, e.1) ∈ annDirEdges S_lo)))


def pbCapAndClosedChiProp : Prop :=
  (∀ (Q : List (ℝ × ℝ)) (s : ℝ) (rev : Bool) (planes_dom : List (R3 × ℝ)),
    IsSimplePoly2D Q →
    (let Q3 := Q.map (fun q => BraidClosure.mkR3 q.1 q.2 s)
     (∀ i : Fin Q3.length, ∀ pl ∈ planes_dom,
       let a := Q3[i.val]'i.isLt
       let b := Q3[(i.val + 1) % Q3.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
       (∀ y ∈ segment ℝ a b, inner ℝ pl.1 y ≤ pl.2) ∨
       (∀ y ∈ segment ℝ a b, pl.2 ≤ inner ℝ pl.1 y)) →
     ∃ (D_Q : Set (ℝ × ℝ)) (T_cap : List AnnTri3),
       IsCompact D_Q ∧
       IsPreconnected D_Q ∧
       polyEdgeSet2D Q ⊆ D_Q ∧
       D_Q ⊆ convexHull ℝ {q : ℝ × ℝ | q ∈ Q} ∧
       (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Q → (x ∈ D_Q ↔ wRay Q x ≠ 0)) ∧
       T_cap ≠ [] ∧
       IsOrientedTriSurf2 T_cap ∧
       IsPreconnected (annSurfCarrier T_cap) ∧
       annSurfCarrier T_cap = (fun q : ℝ × ℝ => BraidClosure.mkR3 q.1 q.2 s) '' D_Q ∧
       (annBdryEdges T_cap).Perm (cycleDirEdges (if rev then Q3.reverse else Q3)) ∧
       annNegTwoChi T_cap = -2 ∧
       (∀ τ ∈ T_cap, ∀ pl ∈ planes_dom,
         (∀ y ∈ annTriSet τ, inner ℝ pl.1 y ≤ pl.2) ∨
         (∀ y ∈ annTriSet τ, pl.2 ≤ inner ℝ pl.1 y)))) ∧
  (∀ K₂ : List AnnTri3,
    K₂ ≠ [] →
    IsOrientedTriSurf2 K₂ →
    annBdryEdges K₂ = [] →
    IsPreconnected (annSurfCarrier K₂) →
    -4 ≤ annNegTwoChi K₂)


def pbIsValidCapOn (m : ℕ) (S_surf S_big Δ_union : Set R3)
    (cap : Fin 4 × Fin (128 * m - 1) × Set R3 × List R3) : Prop :=
  let D := cap.2.2.1
  let L := cap.2.2.2
  2 ≤ L.length ∧
  IsCompact D ∧
  IsPreconnected D ∧
  polyChain3D L ⊆ D ∧
  D ⊆ S_surf ∧
  IsClosed (S_surf \ (D \ polyChain3D L)) ∧
  Disjoint D Δ_union ∧
  polyChain3D L ⊆ S_big \ Δ_union

def TriSurfConformityAndChordProp : Prop :=
  (∀ (K : List AnnTri3),
    IsOrientedTriSurf2 K →
    ∀ v ∈ annSurfVerts K, ∀ t ∈ K, v ∈ annTriSet t → v ∈ ({t.1, t.2.1, t.2.2} : Set R3)) ∧
  (∀ (σ t : AnnTri3) (ℓ : R3 →ᵃ[ℝ] ℝ) (c : ℝ),
    ¬ Collinear ℝ ({σ.1, σ.2.1, σ.2.2} : Set R3) →
    annTriSet σ ⊆ annTriSet t →
    ℓ σ.1 = c → ℓ σ.2.1 = c → ℓ σ.2.2 = c →
    ℓ t.1 = c) ∧
  (∀ (K : List AnnTri3) (ϕ : R3 → ℝ) (t_star : ℝ),
    IsOrientedTriSurf2 K →
    (∀ t ∈ K, ∃ ℓ : R3 →ᵃ[ℝ] ℝ, Set.EqOn ϕ ℓ (annTriSet t)) →
    (∀ w ∈ annSurfVerts K, ϕ w ≠ t_star) →
    ∀ v ∈ annSurfCarrier K, ϕ v = t_star →
      (v ∈ annBdryCarrier K →
        ∃ q₁ : R3, q₁ ≠ v ∧
          segment ℝ v q₁ ⊆ {y : R3 | y ∈ annSurfCarrier K ∧ ϕ y = t_star} ∧
          ∀ t ∈ K, v ∈ annTriSet t → ∀ y ∈ annTriSet t, ϕ y = t_star → y ∈ segment ℝ v q₁) ∧
      (v ∉ annBdryCarrier K →
        ∃ q₁ q₂ : R3, q₁ ≠ v ∧ q₂ ≠ v ∧
          (∀ c : ℝ, 0 < c → q₂ - v ≠ c • (q₁ - v)) ∧
          segment ℝ v q₁ ⊆ {y : R3 | y ∈ annSurfCarrier K ∧ ϕ y = t_star} ∧
          segment ℝ v q₂ ⊆ {y : R3 | y ∈ annSurfCarrier K ∧ ϕ y = t_star} ∧
          ∀ t ∈ K, v ∈ annTriSet t → ∀ y ∈ annTriSet t, ϕ y = t_star →
            y ∈ segment ℝ v q₁ ∨ y ∈ segment ℝ v q₂))


def sliceAdjOn (K : List AnnTri3) (v w : R3) : Prop :=
  v ≠ w ∧ ((v, w) ∈ annDirEdges K ∨ (w, v) ∈ annDirEdges K)


open Classical in
noncomputable def sliceVertFinset (K : List AnnTri3) (ϕ : R3 → ℝ) (t_star : ℝ) : Finset R3 :=
  (annSurfVerts K).toFinset.filter (fun v => ϕ v = t_star)


open Classical in
noncomputable def sliceNbrFinset (K : List AnnTri3) (V_sub : Finset R3) (v : R3) : Finset R3 :=
  V_sub.filter (fun w => sliceAdjOn K v w)

noncomputable def sdch_VS1k (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)) (k : ℕ) :
    Finset (Fin (sdCombMan K₀).n) :=
  (csus_VS1 K₀ V_S₀).filter (fun u => (sdSimplexDef K₀ u).card = k)


noncomputable def sdch_alpha (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (k : ℕ) (p : R3) : ℝ :=
  ∑ u ∈ sdch_VS1k K₀ V_S₀ k, csus_baryCoords K₀ p u


noncomputable def sdch_sVal (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)) (p : R3) : ℝ :=
  sdch_alpha K₀ V_S₀ 2 p + sdch_alpha K₀ V_S₀ 3 p


noncomputable def sdch_suppSimp (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (k : ℕ) (p : R3) : Finset (Fin K₀.n) :=
  letI := Classical.propDecidable
  if h : ∃ (u : Fin (sdCombMan K₀).n), u ∈ sdch_VS1k K₀ V_S₀ k ∧ 0 < csus_baryCoords K₀ p u then
    sdSimplexDef K₀ (Classical.choose h)
  else ∅


noncomputable def sdch_suppPos (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (k : ℕ) (p : R3) : R3 :=
  letI := Classical.propDecidable
  if h : ∃ (u : Fin (sdCombMan K₀).n), u ∈ sdch_VS1k K₀ V_S₀ k ∧ 0 < csus_baryCoords K₀ p u then
    (sdCombMan K₀).pos (Classical.choose h)
  else 0


noncomputable def sdch_baryPt (K₀ : CombMan3) (σ : Finset (Fin K₀.n)) : R3 :=
  if h : σ ∈ sdVertFinset K₀ then
    (sdCombMan K₀).pos (sdVertEquiv K₀ ⟨σ, h⟩)
  else 0


noncomputable def sdch_joinPt (ε₀ : ℝ) (pq : R3 × R3) : R3 :=
  (1 - ε₀) • pq.1 + ε₀ • pq.2


noncomputable def sdch_p1q1 (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (q₀ : Finset (Fin K₀.n) → R3) (H_B : Finset (Fin K₀.n) → ℝ × R3 → R3)
    (p : R3) : R3 × R3 :=
  letI := Classical.propDecidable
  let a3 := sdch_alpha K₀ V_S₀ 3 p
  let s := sdch_sVal K₀ V_S₀ p
  let s1 := a3 / s
  let u2 := sdch_suppPos K₀ V_S₀ 2 p
  let u3 := sdch_suppPos K₀ V_S₀ 3 p
  let sig2 := sdch_suppSimp K₀ V_S₀ 2 p
  let sig3 := sdch_suppSimp K₀ V_S₀ 3 p
  if a3 ≤ 0 then
    (u2, q₀ sig2)
  else if s1 ≤ 1 / 2 then
    (u2, H_B sig2 (1 - 2 * s1, q₀ sig3))
  else
    ((2 - 2 * s1) • u2 + (2 * s1 - 1) • u3, q₀ sig3)


noncomputable def sdch_H1 (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (H_B : Finset (Fin K₀.n) → ℝ × R3 → R3)
    (t : ℝ) (p q : R3) : R3 × R3 :=
  letI := Classical.propDecidable
  let a3 := sdch_alpha K₀ V_S₀ 3 p
  let s := sdch_sVal K₀ V_S₀ p
  let s1 := a3 / s
  let u2 := sdch_suppPos K₀ V_S₀ 2 p
  let u3 := sdch_suppPos K₀ V_S₀ 3 p
  let sig2 := sdch_suppSimp K₀ V_S₀ 2 p
  if a3 ≤ 0 then
    if t ≤ 1 / 2 then (u2, q)
    else (u2, H_B sig2 (2 * t - 1, q))
  else if s1 ≤ 1 / 2 then
    if t ≤ 1 / 2 then
      let s1_t := (1 - 2 * t) * s1
      ((1 - s1_t) • u2 + s1_t • u3, q)
    else
      (u2, H_B sig2 ((2 * t - 1) * (1 - 2 * s1), q))
  else
    if t ≤ 1 / 2 then
      let s1_t := (1 - 2 * t) * s1 + (2 * t) * (2 * s1 - 1)
      ((1 - s1_t) • u2 + s1_t • u3, q)
    else
      ((2 - 2 * s1) • u2 + (2 * s1 - 1) • u3, q)


noncomputable def sdch_jSimp (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (q₀ : Finset (Fin K₀.n) → R3) (H_B : Finset (Fin K₀.n) → ℝ × R3 → R3)
    (ε₀ : ℝ) (p : R3) : R3 :=
  letI := Classical.propDecidable
  let s := sdch_sVal K₀ V_S₀ p
  let u1 := sdch_suppPos K₀ V_S₀ 1 p
  let sig1 := sdch_suppSimp K₀ V_S₀ 1 p
  let pq : R3 × R3 :=
    if s ≤ 1 / 3 then
      (u1, q₀ sig1)
    else if s ≤ 2 / 3 then
      let pq1 := sdch_p1q1 K₀ V_S₀ q₀ H_B p
      (u1, H_B sig1 (2 - 3 * s, pq1.2))
    else
      let pq1 := sdch_p1q1 K₀ V_S₀ q₀ H_B p
      ((3 - 3 * s) • u1 + (3 * s - 2) • pq1.1, pq1.2)
  sdch_joinPt ε₀ pq


noncomputable def sdch_HSimp (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (q₀ : Finset (Fin K₀.n) → R3) (H_B : Finset (Fin K₀.n) → ℝ × R3 → R3)
    (ε₀ : ℝ) (uz : ℝ × R3) : R3 :=
  letI := Classical.propDecidable
  let u := uz.1
  let z := uz.2
  let p := csus_pi0Fn K₀ V_S₀ z
  let q := p + ε₀⁻¹ • (z - p)
  let s := sdch_sVal K₀ V_S₀ p
  let u1 := sdch_suppPos K₀ V_S₀ 1 p
  let sig1 := sdch_suppSimp K₀ V_S₀ 1 p
  let pq : R3 × R3 :=
    if s ≤ 1 / 6 then
      if u ≤ 1 / 3 then
        ((1 - 3 * u) • p + (3 * u) • u1, q)
      else if u ≤ 2 / 3 then
        (u1, q)
      else
        (u1, H_B sig1 (3 * u - 2, q))
    else
      let p_bdry := s⁻¹ • (p - (1 - s) • u1)
      let m_s := max (0 : ℝ) (3 * s - 2)
      let lam := min (1 : ℝ) (6 * s - 1)
      if u ≤ 1 / 3 then
        let p_tgt := (1 - m_s) • u1 + m_s • p_bdry
        ((1 - 3 * u) • p + (3 * u) • p_tgt, q)
      else if u ≤ 2 / 3 then
        let pq_d := sdch_H1 K₀ V_S₀ H_B ((3 * u - 1) * lam) p q
        ((1 - m_s) • u1 + m_s • pq_d.1, pq_d.2)
      else
        if 2 / 3 ≤ s then
          let pq1 := sdch_p1q1 K₀ V_S₀ q₀ H_B p
          ((3 - 3 * s) • u1 + (3 * s - 2) • pq1.1, pq1.2)
        else
          let pq_mid := sdch_H1 K₀ V_S₀ H_B lam p q
          (u1, H_B sig1 ((3 * u - 2) * min (1 : ℝ) (2 - 3 * s), pq_mid.2))
  sdch_joinPt ε₀ pq


def sdch_IsBlockContrSys (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ)
    (q₀ : Finset (Fin K₀.n) → R3)
    (H_B : Finset (Fin K₀.n) → ℝ × R3 → R3) : Prop :=
  ∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ →
    let B_set := csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ
    q₀ σ ∈ B_set ∧
    ContinuousOn (H_B σ) (Set.Icc (0 : ℝ) 1 ×ˢ B_set) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ B_set, H_B σ (t, q) ∈ B_set) ∧
    (∀ q ∈ B_set, H_B σ (0, q) = q ∧ H_B σ (1, q) = q₀ σ)


def sdch_IsSuppAlg (F_core : Set R3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)) : Prop :=
  let K₁ := sdCombMan K₀
  (∀ p ∈ F_core,
    0 ≤ sdch_alpha K₀ V_S₀ 1 p ∧
    0 ≤ sdch_alpha K₀ V_S₀ 2 p ∧
    0 ≤ sdch_alpha K₀ V_S₀ 3 p ∧
    sdch_alpha K₀ V_S₀ 1 p + sdch_alpha K₀ V_S₀ 2 p + sdch_alpha K₀ V_S₀ 3 p = 1 ∧
    p = sdch_alpha K₀ V_S₀ 1 p • sdch_suppPos K₀ V_S₀ 1 p +
        sdch_alpha K₀ V_S₀ 2 p • sdch_suppPos K₀ V_S₀ 2 p +
        sdch_alpha K₀ V_S₀ 3 p • sdch_suppPos K₀ V_S₀ 3 p) ∧
  (∀ p ∈ F_core, ∀ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3) → 0 < sdch_alpha K₀ V_S₀ k p →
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
      csus_baryCoords K₀ p u = sdch_alpha K₀ V_S₀ k p)) ∧
  (∀ p ∈ F_core, ∀ k₁ k₂ : ℕ,
    (k₁ = 1 ∨ k₁ = 2 ∨ k₁ = 3) → (k₂ = 1 ∨ k₂ = 2 ∨ k₂ = 3) → k₁ ≤ k₂ →
    0 < sdch_alpha K₀ V_S₀ k₁ p → 0 < sdch_alpha K₀ V_S₀ k₂ p →
    sdch_suppSimp K₀ V_S₀ k₁ p ⊆ sdch_suppSimp K₀ V_S₀ k₂ p)


def sdch_I1 (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)) : Finset (Fin K₀.n) :=
  V_S₀.filter (fun v => ({v} : Finset (Fin K₀.n)) ∈ sdVertFinset K₀)


def sdch_I2 (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)) :
    Finset (Fin K₀.n × Finset (Fin K₀.n)) :=
  (V_S₀ ×ˢ (sdVertFinset K₀).filter (fun σ₂ => σ₂ ⊆ V_S₀ ∧ σ₂.card = 2)).filter
    (fun p => p.1 ∈ p.2)


def sdch_I3 (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)) :
    Finset (Fin K₀.n × Finset (Fin K₀.n) × Finset (Fin K₀.n)) :=
  (V_S₀ ×ˢ (((sdVertFinset K₀).filter (fun σ₂ => σ₂ ⊆ V_S₀ ∧ σ₂.card = 2)) ×ˢ
    ((sdVertFinset K₀).filter (fun σ₃ => σ₃ ⊆ V_S₀ ∧ σ₃.card = 3)))).filter
    (fun p => p.1 ∈ p.2.1 ∧ p.2.1 ⊆ p.2.2)


def sdch_chainSet (K₀ : CombMan3) (S : Set (Finset (Fin K₀.n))) :
    Set (Fin (sdCombMan K₀).n → ℝ) :=
  {w : Fin (sdCombMan K₀).n → ℝ |
    (∀ u : Fin (sdCombMan K₀).n, 0 ≤ w u) ∧
    (∑ u : Fin (sdCombMan K₀).n, w u = 1) ∧
    (∀ u : Fin (sdCombMan K₀).n, sdSimplexDef K₀ u ∉ S → w u = 0)}


noncomputable def sdch_wSVal (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (w : Fin (sdCombMan K₀).n → ℝ) : ℝ :=
  (∑ u ∈ sdch_VS1k K₀ V_S₀ 2, w u) + (∑ u ∈ sdch_VS1k K₀ V_S₀ 3, w u)


def sdch_F1 (K₀ : CombMan3) (v : Fin K₀.n) : Set R3 :=
  (sdCombMan K₀).geomMap '' sdch_chainSet K₀ {({v} : Finset (Fin K₀.n))}


def sdch_F2Le (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (v : Fin K₀.n) (σ₂ : Finset (Fin K₀.n)) : Set R3 :=
  (sdCombMan K₀).geomMap ''
    {w ∈ sdch_chainSet K₀ {({v} : Finset (Fin K₀.n)), σ₂} |
      sdch_wSVal K₀ V_S₀ w ≤ 1 / 6}


def sdch_F2Ge (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (v : Fin K₀.n) (σ₂ : Finset (Fin K₀.n)) : Set R3 :=
  (sdCombMan K₀).geomMap ''
    {w ∈ sdch_chainSet K₀ {({v} : Finset (Fin K₀.n)), σ₂} |
      1 / 6 ≤ sdch_wSVal K₀ V_S₀ w}


def sdch_F3Le (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (v : Fin K₀.n) (σ₂ σ₃ : Finset (Fin K₀.n)) : Set R3 :=
  (sdCombMan K₀).geomMap ''
    {w ∈ sdch_chainSet K₀ {({v} : Finset (Fin K₀.n)), σ₂, σ₃} |
      sdch_wSVal K₀ V_S₀ w ≤ 1 / 6}


def sdch_F3Ge (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (v : Fin K₀.n) (σ₂ σ₃ : Finset (Fin K₀.n)) : Set R3 :=
  (sdCombMan K₀).geomMap ''
    {w ∈ sdch_chainSet K₀ {({v} : Finset (Fin K₀.n)), σ₂, σ₃} |
      1 / 6 ≤ sdch_wSVal K₀ V_S₀ w}


def sdch_Sig1 (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn ε₀ : ℝ) (v : Fin K₀.n) : Set R3 :=
  sdch_joinPt ε₀ ''
    (sdch_F1 K₀ v ×ˢ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn {v})


def sdch_Sig2Le (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn ε₀ : ℝ)
    (v : Fin K₀.n) (σ₂ : Finset (Fin K₀.n)) : Set R3 :=
  sdch_joinPt ε₀ ''
    (sdch_F2Le K₀ V_S₀ v σ₂ ×ˢ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₂)


def sdch_Sig2Ge (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn ε₀ : ℝ)
    (v : Fin K₀.n) (σ₂ : Finset (Fin K₀.n)) : Set R3 :=
  sdch_joinPt ε₀ ''
    (sdch_F2Ge K₀ V_S₀ v σ₂ ×ˢ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₂)


def sdch_Sig3Le (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (q₀ : Finset (Fin K₀.n) → R3) (ε₀ : ℝ)
    (v : Fin K₀.n) (σ₂ σ₃ : Finset (Fin K₀.n)) : Set R3 :=
  sdch_joinPt ε₀ '' (sdch_F3Le K₀ V_S₀ v σ₂ σ₃ ×ˢ {q₀ σ₃})


def sdch_Sig3Ge (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (q₀ : Finset (Fin K₀.n) → R3) (ε₀ : ℝ)
    (v : Fin K₀.n) (σ₂ σ₃ : Finset (Fin K₀.n)) : Set R3 :=
  sdch_joinPt ε₀ '' (sdch_F3Ge K₀ V_S₀ v σ₂ σ₃ ×ˢ {q₀ σ₃})

noncomputable def csus_r0l_octPlanes (q₀ : R3) : List (R3 × ℝ) :=
  [(arrAxisVec 0, q₀ 0),
   (arrAxisVec 1, q₀ 1),
   (arrAxisVec 2, q₀ 2),
   (arrAxisVec 0 - arrAxisVec 1, q₀ 0 - q₀ 1),
   (arrAxisVec 0 + arrAxisVec 1, q₀ 0 + q₀ 1),
   (arrAxisVec 0 - arrAxisVec 2, q₀ 0 - q₀ 2),
   (arrAxisVec 0 + arrAxisVec 2, q₀ 0 + q₀ 2),
   (arrAxisVec 1 - arrAxisVec 2, q₀ 1 - q₀ 2),
   (arrAxisVec 1 + arrAxisVec 2, q₀ 1 + q₀ 2)]


noncomputable def csus_r0l_cubeUnitProj (q₀ y : R3) : R3 :=
  (cubeNorm3 (y - q₀))⁻¹ • (y - q₀)


def csus_r0l_OctProjAndEquatorSpec : Prop :=
  (∀ (S : List AnnTri3) (q₀ : R3),
    IsOrientedTriSurf2 S →
    q₀ ∉ annSurfCarrier S →
    (∀ y₁ ∈ annSurfCarrier S, ∀ y₂ ∈ annSurfCarrier S, ∀ s : ℝ,
      0 < s → y₂ - q₀ = s • (y₁ - q₀) → y₁ = y₂) →
    (∀ t ∈ S, ∀ p ∈ csus_r0l_octPlanes q₀,
      (∀ y ∈ annTriSet t, inner ℝ p.1 y ≤ p.2) ∨
      (∀ y ∈ annTriSet t, p.2 ≤ inner ℝ p.1 y)) →
    let g := csus_r0l_cubeUnitProj q₀
    let S_proj := S.map (fun t => (g t.1, g t.2.1, g t.2.2))
    IsOrientedTriSurf2 S_proj ∧
    annSurfCarrier S_proj = g '' annSurfCarrier S ∧
    annSurfCarrier S_proj ⊆ plCubeBdry 1 ∧
    annBdryCarrier S_proj = g '' annBdryCarrier S ∧
    annNegTwoChi S_proj = annNegTwoChi S) ∧
  (∀ T_cap : List AnnTri3,
    IsOrientedTriSurf2 T_cap →
    {x : R3 | x ∈ plCubeBdry 1 ∧ 0 < x 1} ⊆ annSurfCarrier T_cap →
    annSurfCarrier T_cap ⊆ {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 1} →
    annBdryCarrier T_cap ⊆ {x : R3 | x ∈ plCubeBdry 1 ∧ x 1 = 0} →
    annSurfCarrier T_cap = {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 1} ∧
    annBdryCarrier T_cap = {x : R3 | x ∈ plCubeBdry 1 ∧ x 1 = 0})


def csus_r0l_IsRawHalfLinkSpec (V_out O_sub : Set R3) (Φ_col : R3 → R3)
    (r₁ r₂ R_box : ℝ) (K : List AnnTri3)
    (planes : List (R3 × ℝ)) (chambers : Finset (ArrSign planes.length))
    (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ)
    (v₀ : Fin (arrBuildCombMan3 planes R_box chambers).n) (sgn : ℝ)
    (L_raw : List AnnTri3) : Prop :=
  letI := Classical.propDecidable
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let K₀ := arrBuildCombMan3 planes R_box chambers
  let p₀ := K₀.pos v₀
  let D_tets := (K₀.tets.filter
    (fun t => decide (v₀ ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn))).toFinset
  let D_verts := (Finset.univ : Finset (Fin K₀.n)).filter
    (fun w => w ≠ v₀ ∧ ∃ t ∈ D_tets, w ∈ tetFinset t)
  let D_edges := (Finset.univ : Finset (Finset (Fin K₀.n))).filter
    (fun e => e.card = 2 ∧ v₀ ∉ e ∧ ∃ t ∈ D_tets, e ⊆ tetFinset t)
  L_raw ≠ [] ∧
  IsOrientedTriSurf2 L_raw ∧
  annNegTwoChi L_raw = (-2 : ℤ) * ((D_verts.card : ℤ) - (D_edges.card : ℤ) + (D_tets.card : ℤ)) ∧
  p₀ ∉ annSurfCarrier L_raw ∧
  (∀ y₁ ∈ annSurfCarrier L_raw, ∀ y₂ ∈ annSurfCarrier L_raw, ∀ s : ℝ,
    0 < s → y₂ - p₀ = s • (y₁ - p₀) → y₁ = y₂) ∧
  annSurfCarrier L_raw ⊆ W_core ∧
  (∀ y ∈ annSurfCarrier L_raw,
    (y ∈ F_core → ∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • p₀ + θ • y ∈ F_core) ∧
    (y ∉ F_core → ∃ t₀ ∈ D_tets, ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
      ∃ z ∈ simplexCarrier K₀.n (tetFinset t₀),
        K₀.geomMap z = (1 - θ) • p₀ + θ • y ∧ K₀.geomMap z ∈ W_core \ F_core)) ∧
  (∀ t₀ ∈ D_tets, ∀ z ∈ simplexCarrier K₀.n (tetFinset t₀),
    K₀.geomMap z ≠ p₀ →
    ∃ y ∈ annSurfCarrier L_raw, ∃ Λ ∈ Set.Ioc (0 : ℝ) 1,
      K₀.geomMap z - p₀ = Λ • (y - p₀)) ∧
  (∀ τ ∈ L_raw, ∃ σ₃ ∈ chambers, ∃ t₀ ∈ D_tets,
    p₀ ∈ arrClosedFace planes R_box σ₃ ∧
    annTriSet τ ⊆ K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀) ∧
    K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀) ⊆ arrClosedFace planes R_box σ₃) ∧
  (∀ y ∈ annBdryCarrier L_raw,
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • p₀ + θ • y ∈ F_core) ∨
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • p₀ + θ • y ∈ W_core \ interior W_core))

def csus_coh_HasUnifiedHalfCharts (W_core F_core : Set R3) (σ_ori : ℝ) (Φ_col : R3 → R3)
    (c δ_col r₁ r₁' r₂' r₂ : ℝ) (K_fcore : List AnnTri3) : Prop :=
  (∀ p' ∈ F_core, ∀ p ∈ F_core, ∀ (ε' ε : ℝ),
    ∀ (V' O_pos' O_neg' U_pos' U_neg' : Set R3) (y_pos' y_neg' : R3) (H_pos' H_neg' : ℝ × R3 → R3),
    ∀ (V O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
      csus_tsl_IsCalibratedHalfChart W_core F_core σ_ori Φ_col r₁ r₂ K_fcore p' ε'
        V' O_pos' O_neg' U_pos' U_neg' y_pos' y_neg' H_pos' H_neg' →
      csus_tsl_IsCalibratedHalfChart W_core F_core σ_ori Φ_col r₁ r₂ K_fcore p ε
        V O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg →
      V' ⊆ V →
      U_pos' ⊆ U_pos ∧ U_neg' ⊆ U_neg) ∧
  (∀ p ∈ F_core, r₁ < plTorusDist (Φ_col p) → plTorusDist (Φ_col p) < r₂ →
    ∀ ε : ℝ, 0 < ε →
      ∃ (V_p U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
        Convex ℝ V_p ∧
        csus_tsl_IsCalibratedHalfChart W_core F_core σ_ori Φ_col r₁ r₂ K_fcore p ε
          V_p U_pos U_neg U_pos U_neg y_pos y_neg H_pos H_neg) ∧
  (∀ p ∈ F_core,
    (plTorusDist (Φ_col p) ≤ csus_rB r₁' δ_col ∨ csus_rC r₂' δ_col ≤ plTorusDist (Φ_col p)) →
    ∀ ε : ℝ, 0 < ε →
      ∃ (V_p O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
        (∀ y ∈ O_pos, c < (Φ_col y) 1) ∧
        (∀ y ∈ O_neg, (Φ_col y) 1 < c) ∧
        csus_tsl_IsCalibratedHalfChart W_core F_core σ_ori Φ_col r₁ r₂ K_fcore p ε
          V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg) ∧
  (∀ p ∈ F_core, ∀ ε : ℝ, 0 < ε →
    ∃ (V_p O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
      csus_tsl_IsCalibratedHalfChart W_core F_core σ_ori Φ_col r₁ r₂ K_fcore p ε
        V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg)


def csus_coh_IsTetCalibratedSide (W_core F_core : Set R3) (σ_ori : ℝ) (Φ_col : R3 → R3)
    (r₁ r₂ : ℝ) (K_fcore : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
    (sideOfSimp : Finset (Fin K₀.n) → ℝ) : Prop :=
  let K₁ := sdCombMan K₀
  let V_S₁ := csus_VS1 K₀ V_S₀
  (∀ s ∈ sdVertFinset K₀, (s ∩ V_S₀).Nonempty → ¬ (s ⊆ V_S₀) →
    (sideOfSimp s = 1 ∨ sideOfSimp s = -1)) ∧
  (∀ s₁ ∈ sdVertFinset K₀, ∀ s₂ ∈ sdVertFinset K₀,
    s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂) ∧
  (∀ t₁ ∈ K₁.tets, (tetFinset t₁ ∩ V_S₁).Nonempty → ¬ (tetFinset t₁ ⊆ V_S₁) →
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ u ∈ tetFinset t₁ \ V_S₁, u ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn ∅) ∧
  (∀ p ∈ F_core, ∀ ε : ℝ, 0 < ε →
    ∃ (V_p U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
      IsOpen V_p ∧ p ∈ V_p ∧ V_p ⊆ Metric.ball p ε ∧
      Disjoint U_pos U_neg ∧
      V_p ∩ (W_core \ F_core) = U_pos ∪ U_neg ∧
      (∀ t₀ ∈ K₀.tets, (tetFinset t₀ ∩ V_S₀).Nonempty →
        ∀ z ∈ simplexCarrier K₀.n (tetFinset t₀),
          K₀.geomMap z ∈ V_p ∩ (W_core \ F_core) →
          (sideOfSimp (tetFinset t₀) = 1 ↔ K₀.geomMap z ∈ U_pos) ∧
          (sideOfSimp (tetFinset t₀) = -1 ↔ K₀.geomMap z ∈ U_neg)) ∧
      y_pos ∈ U_pos ∧ ContinuousOn H_pos (Set.Icc (0 : ℝ) 1 ×ˢ U_pos) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_pos, H_pos (s, y) ∈ U_pos) ∧
      (∀ y ∈ U_pos, H_pos (0, y) = y ∧ H_pos (1, y) = y_pos) ∧
      y_neg ∈ U_neg ∧ ContinuousOn H_neg (Set.Icc (0 : ℝ) 1 ×ˢ U_neg) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_neg, H_neg (s, y) ∈ U_neg) ∧
      (∀ y ∈ U_neg, H_neg (0, y) = y ∧ H_neg (1, y) = y_neg)) ∧
  (∀ t₀ ∈ K₀.tets, (tetFinset t₀ ∩ V_S₀).Nonempty →
    tetFinset t₀ ∈ sdVertFinset K₀ ∧ ¬ (tetFinset t₀ ⊆ V_S₀) ∧
    ∀ p ∈ (K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀)) ∩ F_core,
    ∀ (ε r₀ : ℝ), 0 < r₀ →
    ∀ (V_p O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
      csus_tsl_IsCalibratedHalfChart W_core F_core σ_ori Φ_col r₁ r₂ K_fcore p ε
        V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg →
      Metric.ball p r₀ ⊆ V_p →
      ∀ z ∈ simplexCarrier K₀.n (tetFinset t₀),
        K₀.geomMap z ∈ Metric.ball p r₀ ∩ (W_core \ F_core) →
        (sideOfSimp (tetFinset t₀) = 1 ↔ K₀.geomMap z ∈ U_pos) ∧
        (sideOfSimp (tetFinset t₀) = -1 ↔ K₀.geomMap z ∈ U_neg))

def csus_ccb_PolySplitSpec : Prop :=
  ∀ (H : PolyCell3) (ps : List (R3 × ℝ)),
    (interior (polyCellSet H)).Nonempty →
    IsPolyCellPartition (polyCellSet H) (ocSplitPolyCellsMany ps [H]) ∧
    ∀ H' ∈ ocSplitPolyCellsMany ps [H], ∀ p ∈ ps,
      (∀ y ∈ polyCellSet H', inner ℝ p.1 y ≤ p.2) ∨
      (∀ y ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 y)


def csus_ccb_IsCramerBase (W_core F_core : Set R3)
    (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)) : Prop :=
  let K₁ := sdCombMan K₀
  IsPolyCellPartition W_core
    (K₁.tets.map (fun t₁ => tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2))) ∧
  ContinuousOn (csus_baryCoords K₀) W_core ∧
  ContinuousOn (csus_f2 K₀ V_S₀) W_core ∧
  (∀ y ∈ W_core,
    csus_baryCoords K₀ y ∈ K₁.carrier ∧
    K₁.geomMap (csus_baryCoords K₀ y) = y ∧
    0 ≤ csus_f2 K₀ V_S₀ y ∧
    csus_f2 K₀ V_S₀ y ≤ 1 ∧
    (csus_f2 K₀ V_S₀ y = 0 ↔ y ∈ F_core)) ∧
  (∀ t₁ ∈ K₁.tets,
    let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
    (∃ (w_f2 : R3) (d_f2 : ℝ),
      ∀ y ∈ polyCellSet (tetCell T), csus_f2 K₀ V_S₀ y = inner ℝ w_f2 y + d_f2) ∧
    (∀ y : R3,
      y ∈ polyCellSet (tetCell T) ↔
        ∃ w ∈ simplexCarrier K₁.n (tetFinset t₁), K₁.geomMap w = y) ∧
    (∀ y ∈ polyCellSet (tetCell T),
      csus_baryCoords K₀ y ∈ simplexCarrier K₁.n (tetFinset t₁) ∧
      K₁.geomMap (csus_baryCoords K₀ y) = y))


def csus_ccb_IsCoreScalarSpec (V_out O_sub : Set R3) (Φ_col : R3 → R3)
    (c δ_col r₁ r₁' r₂' r₂ η₀ : ℝ) (K : List AnnTri3)
    (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)) (sideOfSimp : Finset (Fin K₀.n) → ℝ)
    (cells_core : List PolyCell3) : Prop :=
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let K₁ := sdCombMan K₀
  let V_S₁ := csus_VS1 K₀ V_S₀
  let Ψ_K := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
  IsPolyCellPartition W_core cells_core ∧
  ContinuousOn Ψ_K W_core ∧
  (∀ y ∈ W_core, 0 ≤ csus_f2 K₀ V_S₀ y ∧ csus_f2 K₀ V_S₀ y ≤ Ψ_K y ∧ Ψ_K y ≤ 1) ∧
  (∀ H ∈ cells_core, ∃ (w : R3) (d : ℝ), ∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d) ∧
  (∀ y ∈ W_core, Ψ_K y = 0 ↔ y ∈ F_core) ∧
  ContinuousOn Φ_bic {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4} ∧
  (∀ y ∈ W_core, Ψ_K y ≤ 3 / 4 → |Φ_bic y| = Ψ_K y) ∧
  (∀ y ∈ W_core,
    (plTorusDist (Φ_col y) ≤ csus_rA r₁' δ_col ∨ csus_rD r₂' δ_col ≤ plTorusDist (Φ_col y)) →
    ((1 / 2 ≤ Ψ_K y ↔ (Φ_col y) 0 ≤ 0 ∨ η₀ ≤ |(Φ_col y) 1 - c|) ∧
     (∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
       (Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * (1 / 2) ↔
         0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c + sgn * η₀)))) ∧
  IsCompact W_core ∧
  (∀ t₁ ∈ K₁.tets,
    (tetFinset t₁ ∩ V_S₁).Nonempty → ¬ (tetFinset t₁ ⊆ V_S₁) →
    ∃ sgn_T : ℝ, (sgn_T = 1 ∨ sgn_T = -1) ∧
      ∀ y ∈ polyCellSet (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)),
        Φ_bic y = sgn_T * Ψ_K y)

def csus_dr_IsPASurfBij (X B X' B' : Set R3) : Prop :=
  ∃ (f : R3 → R3) (planes : List (R3 × ℝ)),
    Set.InjOn f X ∧
    f '' X = X' ∧
    f '' B = B' ∧
    ∀ C : Set R3, C ⊆ X → Convex ℝ C →
      (∀ p ∈ planes, (∀ y ∈ C, inner ℝ p.1 y ≤ p.2) ∨ (∀ y ∈ C, p.2 ≤ inner ℝ p.1 y)) →
      ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A C

noncomputable def csus_cbu_phiHalf (z : R3) : ℝ := z 1


noncomputable def csus_cbu_phiSide (x : R3) : ℝ := min (x 0) (x 1)


noncomputable def csus_cbu_phiOut (x : R3) : ℝ := min (x 0) (min (x 1) (x 2))


noncomputable def csus_cbu_phiIn (x : R3) : ℝ := min (max (x 0) (x 2)) (x 1)


def csus_cbu_IsConeLinkFor (φ : R3 → ℝ) (S : List AnnTri3) : Prop :=
  IsOrientedTriSurf2 S ∧
  (0 : R3) ∉ annSurfCarrier S ∧
  (∀ x₁ ∈ annSurfCarrier S, ∀ x₂ ∈ annSurfCarrier S, ∀ s : ℝ,
    0 < s → x₂ = s • x₁ → x₁ = x₂) ∧
  (∀ x ∈ annSurfCarrier S, 0 ≤ φ x) ∧
  (∀ x ∈ annBdryCarrier S, φ x = 0) ∧
  (∀ d : R3, 0 < φ d → ∃ s : ℝ, 0 < s ∧ s • d ∈ annSurfCarrier S)

noncomputable def csus_r0l_hlk_emitRaw (K₀ : CombMan3)
    (P_tet : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Bool) : List AnnTri3 :=
  (K₀.tets.filter P_tet).map (fun t => (K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2))


def csus_r0l_hlk_TetConnAt (K₀ : CombMan3)
    (D_tets : Finset (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n)) (w : Fin K₀.n) : Prop :=
  ∀ t_a ∈ D_tets, ∀ t_b ∈ D_tets, w ∈ tetFinset t_a → w ∈ tetFinset t_b →
    Relation.ReflTransGen
      (fun x y => x ∈ D_tets ∧ y ∈ D_tets ∧ w ∈ tetFinset x ∧ w ∈ tetFinset y ∧
        3 ≤ (tetFinset x ∩ tetFinset y).card)
      t_a t_b


def csus_r0l_hlk_CombPreSurfAndChiSpec (K₀ : CombMan3) (W_core F_core : Set R3)
    (v₀ : Fin K₀.n) (P_tet : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Bool) : Prop :=
  letI := Classical.propDecidable
  let p₀ := K₀.pos v₀
  let L_raw := csus_r0l_hlk_emitRaw K₀ P_tet
  let D_tets := (K₀.tets.filter P_tet).toFinset
  let D_verts := (Finset.univ : Finset (Fin K₀.n)).filter
    (fun w => w ≠ v₀ ∧ ∃ t ∈ D_tets, w ∈ tetFinset t)
  let D_edges := (Finset.univ : Finset (Finset (Fin K₀.n))).filter
    (fun e => e.card = 2 ∧ v₀ ∉ e ∧ ∃ t ∈ D_tets, e ⊆ tetFinset t)
  Function.Injective K₀.pos ∧
  (∀ t ∈ K₀.tets, (tetFinset t).card = 4) ∧
  L_raw.Nodup ∧
  (annDirEdges L_raw).Nodup ∧
  (∀ τ ∈ L_raw, ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3)) ∧
  (∀ τ₁ ∈ L_raw, ∀ τ₂ ∈ L_raw,
    annTriSet τ₁ ∩ annTriSet τ₂ =
      convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3))) ∧
  annNegTwoChi L_raw = (-2 : ℤ) * ((D_verts.card : ℤ) - (D_edges.card : ℤ) + (D_tets.card : ℤ)) ∧
  p₀ ∉ annSurfCarrier L_raw ∧
  (∀ y₁ ∈ annSurfCarrier L_raw, ∀ y₂ ∈ annSurfCarrier L_raw, ∀ s : ℝ,
    0 < s → y₂ - p₀ = s • (y₁ - p₀) → y₁ = y₂) ∧
  annSurfCarrier L_raw ⊆ W_core ∧
  (∀ y ∈ annSurfCarrier L_raw,
    (y ∈ F_core → ∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • p₀ + θ • y ∈ F_core) ∧
    (y ∉ F_core → ∃ t₀ ∈ D_tets, ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
      ∃ z ∈ simplexCarrier K₀.n (tetFinset t₀),
        K₀.geomMap z = (1 - θ) • p₀ + θ • y ∧ K₀.geomMap z ∈ W_core \ F_core)) ∧
  (∀ t₀ ∈ D_tets, ∀ z ∈ simplexCarrier K₀.n (tetFinset t₀),
    K₀.geomMap z ≠ p₀ →
    ∃ y ∈ annSurfCarrier L_raw, ∃ Λ ∈ Set.Ioc (0 : ℝ) 1,
      K₀.geomMap z - p₀ = Λ • (y - p₀))

def csus_rvf_stdConeSet : csus_rvf_StdCone2 → Set (ℝ × ℝ)
  | .full => Set.univ
  | .upperHalf => {q : ℝ × ℝ | 0 ≤ q.2}
  | .firstQuad => {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}
  | .reflexThreeQuad => {q : ℝ × ℝ | 0 ≤ q.1 ∨ 0 ≤ q.2}


def csus_rvf_startDir : csus_rvf_StdCone2 → ℝ × ℝ
  | .full => (0, 0)
  | .upperHalf => (1, 0)
  | .firstQuad => (1, 0)
  | .reflexThreeQuad => (0, -1)


def csus_rvf_endDir : csus_rvf_StdCone2 → ℝ × ℝ
  | .full => (0, 0)
  | .upperHalf => (-1, 0)
  | .firstQuad => (0, 1)
  | .reflexThreeQuad => (-1, 0)


def csus_rvf_posRay (d q : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ q = t • d


def csus_rvf_openSq2 (δ : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | |q.1| < δ ∧ |q.2| < δ}


def csus_rvf_cone2D (u w : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 ≤ det2D u q ∧ 0 ≤ det2D q w}


def csus_rvf_StdConeSpec : Prop :=
  (∀ (u w : ℝ × ℝ), 0 < det2D u w →
    IsClosed (csus_rvf_cone2D u w) ∧
    (∀ q : ℝ × ℝ,
      q = (det2D q w / det2D u w) • u + (det2D u q / det2D u w) • w ∧
      (q ∈ csus_rvf_cone2D u w ↔
        0 ≤ det2D q w / det2D u w ∧ 0 ≤ det2D u q / det2D u w))) ∧
  (∀ (δ : ℝ) (c_kind : csus_rvf_StdCone2), 0 < δ →
    let C_punc := (csus_rvf_openSq2 δ ∩ csus_rvf_stdConeSet c_kind) \ {(0, 0)}
    IsPreconnected C_punc ∧
    (c_kind = .full →
      ∀ u : ℝ × ℝ, u ≠ (0, 0) →
        ∃ p₀ ∈ C_punc, csus_rvf_posRay u p₀ ∧
          ∀ r : ℝ, 0 < r →
            (∃ q_p ∈ C_punc, q_p ∈ Metric.ball p₀ r ∧ 0 < det2D u q_p) ∧
            (∃ q_m ∈ C_punc, q_m ∈ Metric.ball p₀ r ∧ 0 < det2D q_m u)) ∧
    (c_kind ≠ .full →
      let d_s := csus_rvf_startDir c_kind
      let d_e := csus_rvf_endDir c_kind
      (δ / 2) • d_s ∈ C_punc ∧
      (δ / 2) • d_e ∈ C_punc ∧
      ¬ csus_rvf_posRay d_s d_e ∧
      (∀ u w : ℝ × ℝ, 0 < det2D u w →
        csus_rvf_openSq2 δ ∩ csus_rvf_cone2D u w ⊆ csus_rvf_stdConeSet c_kind →
        (((δ / 2) • d_s ∈ csus_rvf_cone2D u w → csus_rvf_posRay d_s u) ∧
         ¬ csus_rvf_posRay d_s w ∧
         ((δ / 2) • d_e ∈ csus_rvf_cone2D u w → csus_rvf_posRay d_e w) ∧
         ¬ csus_rvf_posRay d_e u)) ∧
      (∀ u ∈ csus_rvf_stdConeSet c_kind, u ≠ (0, 0) →
        ¬ csus_rvf_posRay d_s u →
        ¬ csus_rvf_posRay d_e u →
        ∃ p₀ ∈ C_punc, csus_rvf_posRay u p₀ ∧
          ∀ r : ℝ, 0 < r →
            (∃ q_p ∈ C_punc, q_p ∈ Metric.ball p₀ r ∧ 0 < det2D u q_p) ∧
            (∃ q_m ∈ C_punc, q_m ∈ Metric.ball p₀ r ∧ 0 < det2D q_m u))))


def csus_rvf_HasLocalPlanarChart (S : List AnnTri3) (v : R3) : Prop :=
  letI := Classical.propDecidable
  let K_v := S.filter (fun t => decide (v ∈ ({t.1, t.2.1, t.2.2} : Set R3)))
  ∃ (X_loc : Set R3) (P : R3 → ℝ × ℝ) (c_kind : csus_rvf_StdCone2) (δ : ℝ),
    0 < δ ∧
    v ∈ X_loc ∧
    X_loc ⊆ annSurfCarrier K_v ∧
    P v = (0, 0) ∧
    Set.InjOn P X_loc ∧
    (∀ t ∈ K_v,
      (∃ A : R3 →ᵃ[ℝ] ℝ × ℝ, Set.EqOn P A (annTriSet t)) ∧
      0 < det2D (P t.2.1 - P t.1) (P t.2.2 - P t.1) ∧
      ∀ y ∈ annTriSet t, P y ∈ csus_rvf_openSq2 δ → y ∈ X_loc) ∧
    csus_rvf_openSq2 δ ∩ (P '' X_loc) =
      csus_rvf_openSq2 δ ∩ csus_rvf_stdConeSet c_kind

noncomputable def spbEdgeLam (Ψ_inv : R3 → R3) (e : R3 × R3) (s : ℝ) : ℝ :=
  (s - (Ψ_inv e.1) 2) / ((Ψ_inv e.2) 2 - (Ψ_inv e.1) 2)


noncomputable def spbEdgePt3D (Ψ_inv : R3 → R3) (e : R3 × R3) (s : ℝ) : R3 :=
  let lam := spbEdgeLam Ψ_inv e s
  (1 - lam) • e.1 + lam • e.2


noncomputable def spbEdgePt2D (Ψ_inv : R3 → R3) (e : R3 × R3) (s : ℝ) : ℝ × ℝ :=
  let lam := spbEdgeLam Ψ_inv e s
  let u := (1 - lam) • Ψ_inv e.1 + lam • Ψ_inv e.2
  (u 0, u 1)


def spbTriVertSet (t : AnnTri3) : Set R3 :=
  {t.1, t.2.1, t.2.2}


def spbIsSignPlusCycle (K_cur : List AnnTri3) (Ψ_inv : R3 → R3)
    (t_lo t_hi : ℝ) (cyc_up : List (R3 × R3)) (cyc_tris : List AnnTri3) : Prop :=
  let M := cyc_up.length
  3 ≤ M ∧
  cyc_tris.length = M ∧
  cyc_up.Nodup ∧
  cyc_tris.Nodup ∧
  (∀ τ ∈ cyc_tris, τ ∈ K_cur ∧ ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ_inv B (annTriSet τ)) ∧
  (∀ (m : Fin M) (hm : m.val < cyc_tris.length),
    let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    let e_m := cyc_up[m.val]'m.isLt
    let e_mp1 := cyc_up[mp1.val]'mp1.isLt
    let τ_m := cyc_tris[m.val]'hm
    (Ψ_inv e_m.1) 2 < t_lo ∧ t_hi < (Ψ_inv e_m.2) 2 ∧
    (e_m.1, e_m.2) ∉ annBdryEdges K_cur ∧
    (e_m.2, e_m.1) ∉ annBdryEdges K_cur ∧
    ((e_m.1 = e_mp1.1 ∧
      (τ_m = (e_m.1, e_m.2, e_mp1.2) ∨
       τ_m = (e_m.2, e_mp1.2, e_m.1) ∨
       τ_m = (e_mp1.2, e_m.1, e_m.2))) ∨
     (e_m.2 = e_mp1.2 ∧
      (τ_m = (e_m.2, e_mp1.1, e_m.1) ∨
       τ_m = (e_mp1.1, e_m.1, e_m.2) ∨
       τ_m = (e_m.1, e_m.2, e_mp1.1)))) ∧
    (∀ t ∈ K_cur, t ∉ cyc_tris →
      ¬ ({e_m.1, e_m.2} : Set R3) ⊆ spbTriVertSet t))


noncomputable def spbEvalAffLoop2D (L : List ((ℝ × ℝ) × (ℝ × ℝ))) (δ : ℝ) : List (ℝ × ℝ) :=
  L.map (fun pd => pd.1 + δ • pd.2)

def msSlitVerts {n_V : ℕ} (αs : List (List (Fin n_V))) :
    List (Fin αs.length × ℕ × Fin n_V) :=
  (List.finRange αs.length).flatMap (fun j =>
    let α := αs[j.val]'j.isLt
    (List.finRange α.length).map (fun k => (j, k.val, α[k.val]'k.isLt)))


def msPi {n_V : ℕ} (αs : List (List (Fin n_V)))
    (u : Fin (n_V + (msSlitVerts αs).length)) : Fin n_V :=
  if h : u.val < n_V then
    ⟨u.val, h⟩
  else
    ((msSlitVerts αs)[u.val - n_V]'(by have := u.isLt; omega)).2.2


def msCloneL {n_V : ℕ} (αs : List (List (Fin n_V))) (v : Fin n_V) :
    Fin (n_V + (msSlitVerts αs).length) :=
  let sv := msSlitVerts αs
  match (List.finRange sv.length).find? (fun s => decide ((sv[s.val]'s.isLt).2.2 = v)) with
  | some s => Fin.natAdd n_V s
  | none => Fin.castAdd sv.length v


def msCorner {n_V : ℕ} (αs : List (List (Fin n_V)))
    (fan_L : Fin αs.length → ℕ → List (Fin n_V))
    (v : Fin n_V) (arr : Fin n_V × Fin n_V) :
    Fin (n_V + (msSlitVerts αs).length) :=
  let sv := msSlitVerts αs
  match (List.finRange sv.length).find? (fun s =>
      let q := sv[s.val]'s.isLt
      decide (q.2.2 = v ∧ arr ∈ combLinFanArrows (fan_L q.1 q.2.1))) with
  | some s => Fin.natAdd n_V s
  | none => Fin.castAdd sv.length v


def msSlitFinsetTris {n_V : ℕ} (tris : List (CombTri n_V))
    (αs : List (List (Fin n_V)))
    (fan_L : Fin αs.length → ℕ → List (Fin n_V)) :
    List (Finset (Fin (n_V + (msSlitVerts αs).length))) :=
  tris.map (fun τ =>
    {msCorner αs fan_L τ.1 (τ.2.1, τ.2.2),
     msCorner αs fan_L τ.2.1 (τ.2.2, τ.1),
     msCorner αs fan_L τ.2.2 (τ.1, τ.2.1)})


def msBaseStripCyc {n_V : ℕ} (c_bot c_top : List (Fin n_V))
    (hBot : 0 < c_bot.length) (hTop : 0 < c_top.length)
    (αs : List (List (Fin n_V))) (m_bot m_top : Fin αs.length → ℤ)
    (i : Fin αs.length) : List (Fin n_V) :=
  let i_nxt : Fin αs.length :=
    ⟨(i.val + 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  let m_lo_bot : ℤ := m_bot i
  let m_hi_bot : ℤ :=
    if i.val + 1 < αs.length then m_bot i_nxt
    else m_bot ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (c_bot.length : ℤ)
  let m_lo_top : ℤ := m_top i
  let m_hi_top : ℤ :=
    if i.val + 1 < αs.length then m_top i_nxt
    else m_top ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (c_top.length : ℤ)
  let hRev_top : 0 < c_top.reverse.length :=
    Nat.lt_of_lt_of_eq hTop c_top.length_reverse.symm
  let α_L := αs[i.val]'i.isLt
  let α_R := αs[i_nxt.val]'i_nxt.isLt
  let b_top_walk : List (Fin n_V) :=
    (List.range (m_hi_top - m_lo_top).toNat).map
      (fun r => cycGet c_top.reverse hRev_top (m_hi_top - (r : ℤ)))
  let b_bot_walk : List (Fin n_V) :=
    (List.range (m_hi_bot - m_lo_bot).toNat).map
      (fun r => cycGet c_bot hBot (m_lo_bot + (r : ℤ)))
  α_R.dropLast ++ b_top_walk ++ α_L.reverse.dropLast ++ b_bot_walk


def msStripCycSlit {n_V : ℕ} (c_bot c_top : List (Fin n_V))
    (hBot : 0 < c_bot.length) (hTop : 0 < c_top.length)
    (αs : List (List (Fin n_V))) (m_bot m_top : Fin αs.length → ℤ)
    (i : Fin αs.length) : List (Fin (n_V + (msSlitVerts αs).length)) :=
  let M_cl := (msSlitVerts αs).length
  let i_nxt : Fin αs.length :=
    ⟨(i.val + 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  let m_lo_bot : ℤ := m_bot i
  let m_hi_bot : ℤ :=
    if i.val + 1 < αs.length then m_bot i_nxt
    else m_bot ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (c_bot.length : ℤ)
  let m_lo_top : ℤ := m_top i
  let m_hi_top : ℤ :=
    if i.val + 1 < αs.length then m_top i_nxt
    else m_top ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (c_top.length : ℤ)
  let hRev_top : 0 < c_top.reverse.length :=
    Nat.lt_of_lt_of_eq hTop c_top.length_reverse.symm
  let α_L := αs[i.val]'i.isLt
  let α_R := αs[i_nxt.val]'i_nxt.isLt
  (α_R.dropLast.map (msCloneL αs)) ++
  [msCloneL αs (cycGet c_top.reverse hRev_top m_hi_top)] ++
  ((List.range ((m_hi_top - m_lo_top).toNat - 1)).map
    (fun r => Fin.castAdd M_cl (cycGet c_top.reverse hRev_top (m_hi_top - ((r + 1 : ℕ) : ℤ))))) ++
  (α_L.reverse.dropLast.map (Fin.castAdd M_cl)) ++
  ((List.range (m_hi_bot - m_lo_bot).toNat).map
    (fun r => Fin.castAdd M_cl (cycGet c_bot hBot (m_lo_bot + (r : ℤ)))))


def IsMultiArcCombInput (n_V : ℕ) (tris_K : List (CombTri n_V))
    (c_bot c_top : List (Fin n_V)) (hBot : 0 < c_bot.length) (hTop : 0 < c_top.length)
    (αs : List (List (Fin n_V))) (m_bot m_top : Fin αs.length → ℤ) : Prop :=
  0 < n_V ∧
  tris_K ≠ [] ∧
  tris_K.Nodup ∧
  (tris_K.map combTriFinset).Nodup ∧
  (∀ τ ∈ tris_K, (combTriFinset τ).card = 3) ∧
  (combDirEdges tris_K).Nodup ∧
  (∀ v : Fin n_V, (∃ τ ∈ tris_K, v ∈ combTriFinset τ) ∧ IsValidCombFan (combLinkArrows tris_K v) v) ∧
  3 ≤ c_bot.length ∧
  3 ≤ c_top.length ∧
  c_bot.Nodup ∧
  c_top.Nodup ∧
  (∀ x ∈ c_bot, x ∉ c_top) ∧
  (combBdryEdges tris_K).Perm (cycEdgeList c_bot ++ cycEdgeList c_top) ∧
  2 ≤ αs.length ∧
  (∀ j : Fin αs.length,
    let α := αs[j.val]'j.isLt
    2 ≤ α.length ∧
    α.Nodup ∧
    (∀ i : Fin (α.length - 1),
      let a := α[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))
      let b := α[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)
      (a, b) ∈ combDirEdges tris_K ∧ (b, a) ∈ combDirEdges tris_K) ∧
    (∀ k₁ k₂ : Fin α.length, k₁.val + 2 ≤ k₂.val →
      (α[k₁.val]'k₁.isLt, α[k₂.val]'k₂.isLt) ∉ combDirEdges tris_K ∧
      (α[k₂.val]'k₂.isLt, α[k₁.val]'k₁.isLt) ∉ combDirEdges tris_K) ∧
    (∀ k : Fin α.length, 0 < k.val → k.val + 1 < α.length →
      α[k.val]'k.isLt ∉ c_bot ∧ α[k.val]'k.isLt ∉ c_top)) ∧
  (∀ i j : Fin αs.length, i ≠ j →
    ∀ u ∈ αs[i.val]'i.isLt, u ∉ αs[j.val]'j.isLt) ∧
  StrictMono m_bot ∧
  (∀ (h0 : 0 < αs.length) (hL : αs.length - 1 < αs.length),
    m_bot ⟨αs.length - 1, hL⟩ < m_bot ⟨0, h0⟩ + (c_bot.length : ℤ)) ∧
  StrictMono m_top ∧
  (∀ (h0 : 0 < αs.length) (hL : αs.length - 1 < αs.length),
    m_top ⟨αs.length - 1, hL⟩ < m_top ⟨0, h0⟩ + (c_top.length : ℤ)) ∧
  (∀ j : Fin αs.length, ∀ h0 : 0 < (αs[j.val]'j.isLt).length,
    (αs[j.val]'j.isLt)[0]'h0 = cycGet c_bot hBot (m_bot j)) ∧
  (∀ j : Fin αs.length, ∀ hL : (αs[j.val]'j.isLt).length - 1 < (αs[j.val]'j.isLt).length,
    (αs[j.val]'j.isLt)[(αs[j.val]'j.isLt).length - 1]'hL =
      cycGet c_top.reverse (Nat.lt_of_lt_of_eq hTop c_top.length_reverse.symm) (m_top j))


def IsMultiArcFanSplit (n_V : ℕ) (tris_K : List (CombTri n_V))
    (c_bot c_top : List (Fin n_V)) (hBot : 0 < c_bot.length) (hTop : 0 < c_top.length)
    (αs : List (List (Fin n_V))) (m_bot m_top : Fin αs.length → ℤ)
    (fan_R fan_L : Fin αs.length → ℕ → List (Fin n_V)) : Prop :=
  let hRev_top : 0 < c_top.reverse.length :=
    Nat.lt_of_lt_of_eq hTop c_top.length_reverse.symm
  ∀ (j : Fin αs.length) (k : Fin (αs[j.val]'j.isLt).length),
    let α := αs[j.val]'j.isLt
    let v := α[k.val]'k.isLt
    let fR := fan_R j k.val
    let fL := fan_L j k.val
    ∃ (hR2 : 2 ≤ fR.length) (hL2 : 2 ≤ fL.length),
      fR.Nodup ∧
      v ∉ fR ∧
      fL.Nodup ∧
      v ∉ fL ∧
      (combLinkArrows tris_K v).Perm (combLinFanArrows fR ++ combLinFanArrows fL) ∧
      fR[0]'(by omega) =
        (if hk0 : k.val = 0 then cycGet c_bot hBot (m_bot j + 1)
         else α[k.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)) ∧
      fR[fR.length - 1]'(by omega) =
        (if hk1 : k.val + 1 < α.length then α[k.val + 1]'hk1
         else cycGet c_top.reverse hRev_top (m_top j + 1)) ∧
      fL[0]'(by omega) =
        (if hk1 : k.val + 1 < α.length then α[k.val + 1]'hk1
         else cycGet c_top.reverse hRev_top (m_top j - 1)) ∧
      fL[fL.length - 1]'(by omega) =
        (if hk0 : k.val = 0 then cycGet c_bot hBot (m_bot j - 1)
         else α[k.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)) ∧
      (∀ u : Fin n_V, u ∈ fR → u ∈ fL →
        (∃ _ : 0 < k.val, u = α[k.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)) ∨
        (∃ hk1 : k.val + 1 < α.length, u = α[k.val + 1]'hk1))

noncomputable def csus_arr2_radLevels (r₁ r₁' r₂' r₂ δ_col : ℝ) : List ℝ :=
  let r_a := csus_rA r₁' δ_col
  let r_b := csus_rB r₁' δ_col
  let r_c := csus_rC r₂' δ_col
  let r_d := csus_rD r₂' δ_col
  [r₁, r₁',
   r_a, r_a + (1 / 5 : ℝ) * (r_b - r_a), r_a + (2 / 5 : ℝ) * (r_b - r_a),
   r_a + (3 / 5 : ℝ) * (r_b - r_a), r_a + (4 / 5 : ℝ) * (r_b - r_a), r_b,
   r_c, r_c + (1 / 5 : ℝ) * (r_d - r_c), r_c + (2 / 5 : ℝ) * (r_d - r_c),
   r_c + (3 / 5 : ℝ) * (r_d - r_c), r_c + (4 / 5 : ℝ) * (r_d - r_c), r_d,
   r₂', r₂]


def csus_arr2_IsArrK0Base (V_out O_sub : Set R3) (Φ_col : R3 → R3)
    (c δ_col r₁ r₁' r₂' r₂ R_box : ℝ)
    (cells_βin cells_βout : List PolyCell3) (K K_fcore : List AnnTri3)
    (planes : List (R3 × ℝ)) (chambers : Finset (ArrSign planes.length))
    (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n)) : Prop :=
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let K₀ := arrBuildCombMan3 planes R_box chambers
  HasCubeGridPlanes planes R_box 1 ∧
  (∀ τ ∈ K_fcore, ∃ h_c h₀ h₁ h₂ : R3 × ℝ,
    h_c ∈ planes ∧ h₀ ∈ planes ∧ h₁ ∈ planes ∧ h₂ ∈ planes ∧
    annTriSet τ = {y : R3 | inner ℝ h_c.1 y = h_c.2 ∧
      h₀.2 ≤ inner ℝ h₀.1 y ∧ h₁.2 ≤ inner ℝ h₁.1 y ∧ h₂.2 ≤ inner ℝ h₂.1 y}) ∧
  chambers.Nonempty ∧
  (∀ τ ∈ chambers, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 ∧
    Convex ℝ (arrClosedFace planes R_box τ) ∧
    arrClosedFace planes R_box τ ⊆ W_core) ∧
  (∀ τ ∈ arrRealizable planes R_box, arrRank planes τ = 3 →
    (arrRelInt planes R_box τ ∩ W_core).Nonempty → τ ∈ chambers) ∧
  (∀ t₀ ∈ K₀.tets, ∃ τ ∈ chambers,
    ∀ v ∈ tetFinset t₀, K₀.pos v ∈ arrClosedFace planes R_box τ) ∧
  (∀ τ ∈ chambers,
    (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (arrClosedFace planes R_box τ)) ∧
    (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r (arrClosedFace planes R_box τ)) ∧
    ((∀ y ∈ arrClosedFace planes R_box τ, (Φ_col y) 0 ≤ 0) ∨
     (∀ y ∈ arrClosedFace planes R_box τ, 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 0 ≤ 1) ∨
     (∀ y ∈ arrClosedFace planes R_box τ, 1 ≤ (Φ_col y) 0)) ∧
    ((∀ y ∈ arrClosedFace planes R_box τ, (Φ_col y) 1 ≤ c) ∨
     (∀ y ∈ arrClosedFace planes R_box τ, c ≤ (Φ_col y) 1)) ∧
    (∀ r_cut ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col,
      (∀ y ∈ arrClosedFace planes R_box τ, plTorusDist (Φ_col y) ≤ r_cut) ∨
      (∀ y ∈ arrClosedFace planes R_box τ, r_cut ≤ plTorusDist (Φ_col y))) ∧
    ((∀ y ∈ arrClosedFace planes R_box τ, (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
     (∀ y ∈ arrClosedFace planes R_box τ, (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
    ((∀ y ∈ arrClosedFace planes R_box τ, (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
     (∀ y ∈ arrClosedFace planes R_box τ, -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2)) ∧
    (∀ H ∈ cells_βin, ∀ h ∈ H,
      (∀ y ∈ arrClosedFace planes R_box τ, inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
      (∀ y ∈ arrClosedFace planes R_box τ, h.2 ≤ inner ℝ h.1 (Φ_col y))) ∧
    (∀ H ∈ cells_βout, ∀ h ∈ H,
      (∀ y ∈ arrClosedFace planes R_box τ, inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
      (∀ y ∈ arrClosedFace planes R_box τ, h.2 ≤ inner ℝ h.1 (Φ_col y)))) ∧
  K₀.tets ≠ [] ∧ (K₀.tets.map tetFinset).Nodup ∧
  (∀ t ∈ K₀.tets, 0 < det3Vec (K₀.pos t.2.1 - K₀.pos t.1)
    (K₀.pos t.2.2.1 - K₀.pos t.1) (K₀.pos t.2.2.2 - K₀.pos t.1)) ∧
  Set.InjOn K₀.geomMap K₀.carrier ∧
  K₀.geomMap '' K₀.carrier = W_core ∧
  (∀ v : Fin K₀.n, v ∈ V_S₀ ↔ K₀.pos v ∈ F_core) ∧
  (∀ v : Fin K₀.n, v ∈ V_S₀ → arrRank planes (arrVertOf planes R_box chambers v) ≤ 2 ∧
    arrClosedFace planes R_box (arrVertOf planes R_box chambers v) ⊆ F_core) ∧
  (∀ u ∈ V_S₀, ∀ v : Fin K₀.n,
    arrSignLe (arrVertOf planes R_box chambers v) (arrVertOf planes R_box chambers u) → v ∈ V_S₀) ∧
  (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ →
    ∃ f : Finset (Fin K₀.n), f.card = 3 ∧ K₀.isSimplexOf f ∧ σ ⊆ f ∧ f ⊆ V_S₀) ∧
  (∀ w ∈ K₀.carrier, K₀.geomMap w ∈ F_core ↔ ∀ v : Fin K₀.n, 0 < w v → v ∈ V_S₀) ∧
  (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f → f ⊆ V_S₀ →
    ∃ τ ∈ K_fcore,
      (∀ v ∈ f, K₀.pos v ∈ annTriSet τ) ∧
      ∃ t_a t_b : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
        t_a ∈ K₀.tets ∧ t_b ∈ K₀.tets ∧ t_a ≠ t_b ∧
        f ⊆ tetFinset t_a ∧ f ⊆ tetFinset t_b ∧
        (∀ t₀ ∈ K₀.tets, f ⊆ tetFinset t₀ → t₀ = t_a ∨ t₀ = t_b) ∧
        (∀ w_a ∈ tetFinset t_a \ f, ∀ w_b ∈ tetFinset t_b \ f,
          0 < det3Vec (τ.2.1 - τ.1) (K₀.pos w_a - τ.1) (τ.2.2 - τ.1) *
              (-det3Vec (τ.2.1 - τ.1) (K₀.pos w_b - τ.1) (τ.2.2 - τ.1))))

def msSlitCombTris {n_V : ℕ} (tris : List (CombTri n_V))
    (αs : List (List (Fin n_V)))
    (fan_L : Fin αs.length → ℕ → List (Fin n_V)) :
    List (CombTri (n_V + (msSlitVerts αs).length)) :=
  tris.map (fun τ =>
    (msCorner αs fan_L τ.1 (τ.2.1, τ.2.2),
     msCorner αs fan_L τ.2.1 (τ.2.2, τ.1),
     msCorner αs fan_L τ.2.2 (τ.1, τ.2.1)))


def msModelBdryEdges {n_V : ℕ} (c_bot c_top : List (Fin n_V))
    (αs : List (List (Fin n_V))) :
    List (Fin (n_V + (msSlitVerts αs).length) × Fin (n_V + (msSlitVerts αs).length)) :=
  let M_cl := (msSlitVerts αs).length
  ((List.finRange αs.length).flatMap (fun j =>
    (combLinFanArrows (αs[j.val]'j.isLt)).map (fun e => (msCloneL αs e.1, msCloneL αs e.2)))) ++
  ((cycEdgeList c_top).map (fun e => (msCloneL αs e.1, Fin.castAdd M_cl e.2))) ++
  ((List.finRange αs.length).flatMap (fun j =>
    (combLinFanArrows (αs[j.val]'j.isLt)).map (fun e => (Fin.castAdd M_cl e.2, Fin.castAdd M_cl e.1)))) ++
  ((cycEdgeList c_bot).map (fun e => (Fin.castAdd M_cl e.1, msCloneL αs e.2)))

noncomputable def csus_k0_triCarrierPlane (τ : AnnTri3) : R3 × ℝ :=
  let n := crossR3 (τ.2.1 - τ.1) (τ.2.2 - τ.1)
  (n, inner ℝ n τ.1)


noncomputable def csus_k0_triEdgePlane0 (τ : AnnTri3) : R3 × ℝ :=
  let n := crossR3 (τ.2.1 - τ.1) (τ.2.2 - τ.1)
  let w₀ := crossR3 n (τ.2.1 - τ.1)
  (w₀, inner ℝ w₀ τ.1)


noncomputable def csus_k0_triEdgePlane1 (τ : AnnTri3) : R3 × ℝ :=
  let n := crossR3 (τ.2.1 - τ.1) (τ.2.2 - τ.1)
  let w₁ := crossR3 n (τ.2.2 - τ.2.1)
  (w₁, inner ℝ w₁ τ.2.1)


noncomputable def csus_k0_triEdgePlane2 (τ : AnnTri3) : R3 × ℝ :=
  let n := crossR3 (τ.2.1 - τ.1) (τ.2.2 - τ.1)
  let w₂ := crossR3 n (τ.1 - τ.2.2)
  (w₂, inner ℝ w₂ τ.2.2)


noncomputable def csus_k0_triPlanes (K_fcore : List AnnTri3) : List (R3 × ℝ) :=
  K_fcore.flatMap (fun τ =>
    [csus_k0_triCarrierPlane τ, csus_k0_triEdgePlane0 τ,
     csus_k0_triEdgePlane1 τ, csus_k0_triEdgePlane2 τ])


noncomputable def csus_k0_modelDomPlanes : List (R3 × ℝ) :=
  [(BraidClosure.mkR3 1 0 0, 0), (BraidClosure.mkR3 1 0 0, 2), (BraidClosure.mkR3 1 0 0, -2),
   (BraidClosure.mkR3 0 1 0, 0), (BraidClosure.mkR3 0 1 0, 2), (BraidClosure.mkR3 0 1 0, -2),
   (BraidClosure.mkR3 0 0 1, 0),
   (BraidClosure.mkR3 1 (-1) 0, 0), (BraidClosure.mkR3 1 1 0, 0),
   (BraidClosure.mkR3 1 0 (-1), 2), (BraidClosure.mkR3 1 0 1, 2),
   (BraidClosure.mkR3 1 0 (-1), -2), (BraidClosure.mkR3 1 0 1, -2),
   (BraidClosure.mkR3 0 1 (-1), 2), (BraidClosure.mkR3 0 1 1, 2),
   (BraidClosure.mkR3 0 1 (-1), -2), (BraidClosure.mkR3 0 1 1, -2)]


noncomputable def csus_k0_torusDistBranches : List (R3 × ℝ) :=
  [(BraidClosure.mkR3 1 0 0, -2), (BraidClosure.mkR3 (-1) 0 0, 2),
   (BraidClosure.mkR3 (-1) 0 0, -2), (BraidClosure.mkR3 1 0 0, 2),
   (BraidClosure.mkR3 0 1 0, -2), (BraidClosure.mkR3 0 (-1) 0, 2),
   (BraidClosure.mkR3 0 (-1) 0, -2), (BraidClosure.mkR3 0 1 0, 2),
   (BraidClosure.mkR3 0 0 1, 0), (BraidClosure.mkR3 0 0 (-1), 0)]


noncomputable def csus_k0_uPlanes (c r₁ r₁' r₂' r₂ δ_col : ℝ)
    (cells_βin cells_βout : List PolyCell3) : List (R3 × ℝ) :=
  csus_k0_modelDomPlanes ++
    [(BraidClosure.mkR3 1 0 0, 1), (BraidClosure.mkR3 0 1 0, c)] ++
    cells_βin.flatten ++ cells_βout.flatten ++
    (csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col).flatMap (fun r_cut =>
      csus_k0_torusDistBranches.map (fun b => (b.1, r_cut - b.2)))


noncomputable def csus_k0_buildPlanes (R_box c r₁ r₁' r₂' r₂ δ_col : ℝ)
    (cells_W cells_Φ cells_βin cells_βout : List PolyCell3)
    (A_of : PolyCell3 → (R3 →ᵃ[ℝ] R3)) (K_fcore : List AnnTri3) : List (R3 × ℝ) :=
  let uP := csus_k0_uPlanes c r₁ r₁' r₂' r₂ δ_col cells_βin cells_βout
  let pbP := cells_Φ.flatMap (fun H => uP.map (pullbackPlane3 (A_of H)))
  let raw := cells_W.flatten ++ cells_Φ.flatten ++ pbP ++ csus_k0_triPlanes K_fcore
  arrGridPlanes R_box 1 ++
    raw.filter (fun p => @decide (p.1 ≠ 0) (Classical.propDecidable _))


noncomputable def csus_k0_chambers (planes : List (R3 × ℝ)) (R_box : ℝ)
    (W_core : Set R3) : Finset (ArrSign planes.length) :=
  @Finset.filter _ (fun τ : ArrSign planes.length =>
    arrRank planes τ = 3 ∧ (arrRelInt planes R_box τ ∩ W_core).Nonempty)
    (Classical.decPred _) (arrRealizable planes R_box)


noncomputable def csus_k0_VS0 (planes : List (R3 × ℝ)) (R_box : ℝ)
    (chambers : Finset (ArrSign planes.length)) (F_core : Set R3) :
    Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) :=
  let K₀ := arrBuildCombMan3 planes R_box chambers
  @Finset.filter _ (fun v : Fin K₀.n => K₀.pos v ∈ F_core)
    (Classical.decPred _) Finset.univ

def spb_ssa_IsTriOrientPair (τ : AnnTri3) (e_in e_out : R3 × R3) : Prop :=
  (e_in.1 = e_out.1 ∧
    (τ = (e_in.1, e_in.2, e_out.2) ∨
     τ = (e_in.2, e_out.2, e_in.1) ∨
     τ = (e_out.2, e_in.1, e_in.2))) ∨
  (e_in.2 = e_out.2 ∧
    (τ = (e_in.2, e_out.1, e_in.1) ∨
     τ = (e_out.1, e_in.1, e_in.2) ∨
     τ = (e_in.1, e_in.2, e_out.1)))

noncomputable def spbExPieceAt (Ψ_inv : R3 → R3) (t_minus t_plus : ℝ)
    (e_m e_mp1 : R3 × R3) : List AnnTri3 :=
  let a_m := spbEdgePt3D Ψ_inv e_m t_minus
  let a_mp1 := spbEdgePt3D Ψ_inv e_mp1 t_minus
  let b_m := spbEdgePt3D Ψ_inv e_m t_plus
  let b_mp1 := spbEdgePt3D Ψ_inv e_mp1 t_plus
  if @decide (e_m.1 = e_mp1.1) (Classical.propDecidable _) then
    [(e_m.1, a_m, a_mp1), (b_m, e_m.2, e_mp1.2), (b_m, e_mp1.2, b_mp1)]
  else
    [(e_m.2, b_mp1, b_m), (a_mp1, e_mp1.1, e_m.1), (a_mp1, e_m.1, a_m)]


noncomputable def spbExRemSurf (K_cur : List AnnTri3) (Ψ_inv : R3 → R3)
    (t_minus t_plus : ℝ) (cyc_up : List (R3 × R3)) (cyc_tris : List AnnTri3) : List AnnTri3 :=
  let K_keep := K_cur.filter (fun t => @decide (t ∉ cyc_tris) (Classical.propDecidable _))
  let M := cyc_up.length
  let K_new := (List.finRange M).flatMap (fun m =>
    let mp1 : Fin M := ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    spbExPieceAt Ψ_inv t_minus t_plus (cyc_up[m.val]'m.isLt) (cyc_up[mp1.val]'mp1.isLt))
  K_keep ++ K_new

def pecsTetRefinesPos {a b : ℕ}
    (π : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
    (t' : Fin a × Fin a × Fin a × Fin a)
    (t : Fin b × Fin b × Fin b × Fin b) : Prop :=
  π '' zhSimplexCarrier a (zhTetFinset t') ⊆ zhSimplexCarrier b (zhTetFinset t) ∧
  let p : (Fin b → ℝ) → R3 := fun w => BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
  let q₀ := p (π (Pi.single t'.1 1))
  let q₁ := p (π (Pi.single t'.2.1 1))
  let q₂ := p (π (Pi.single t'.2.2.1 1))
  let q₃ := p (π (Pi.single t'.2.2.2 1))
  0 < det3Vec (q₁ - q₀) (q₂ - q₀) (q₃ - q₀)

noncomputable def pfgsEmitSecTris (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ)
    (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) :
    List ((Fin (kstCutEdges M u c).length × Fin (kstCutEdges M u c).length ×
           Fin (kstCutEdges M u c).length) × Bool) :=
  let s := zhTetFinset t
  let A := (List.finRange M.n).filter
    (fun v => @decide (v ∈ s ∧ u v < c) (Classical.propDecidable _))
  let Bp := (List.finRange M.n).filter
    (fun v => @decide (v ∈ s ∧ c < u v) (Classical.propDecidable _))
  let rawPar := kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2
  let edges := kstCutEdges M u c
  match A, Bp with
  | [a₀, a₁, a₂], [b] =>
      let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val a₂.val b.val % 2)
      match kstFindFin edges (a₀, b), kstFindFin edges (a₁, b), kstFindFin edges (a₂, b) with
      | some e₀, some e₁, some e₂ => [((e₀, e₁, e₂), posPar)]
      | _, _, _ => []
  | [a], [b₀, b₁, b₂] =>
      let posPar := decide (rawPar = kstInvCount4 a.val b₀.val b₁.val b₂.val % 2)
      match kstFindFin edges (a, b₀), kstFindFin edges (a, b₁), kstFindFin edges (a, b₂) with
      | some e₀, some e₁, some e₂ => [((e₀, e₁, e₂), posPar)]
      | _, _, _ => []
  | [a₀, a₁], [b₀, b₁] =>
      let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
      match kstFindFin edges (a₀, b₀), kstFindFin edges (a₀, b₁),
            kstFindFin edges (a₁, b₀), kstFindFin edges (a₁, b₁) with
      | some i₀₀, some i₀₁, some i₁₀, some i₁₁ =>
          [((i₀₀, i₁₀, i₁₁), !posPar), ((i₀₀, i₀₁, i₁₁), posPar)]
      | _, _, _, _ => []
  | _, _ => []


noncomputable def pfgsSecTris (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ) :
    List ((Fin (kstCutEdges M u c).length × Fin (kstCutEdges M u c).length ×
           Fin (kstCutEdges M u c).length) × Bool) :=
  M.tets.flatMap (pfgsEmitSecTris M u c)


noncomputable def pfgsEdgeCutVec {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (ab : Fin n × Fin n) :
    Fin n → ℝ :=
  ((u ab.2 - c) / (u ab.2 - u ab.1)) • Pi.single ab.1 (1 : ℝ) +
  ((c - u ab.1) / (u ab.2 - u ab.1)) • Pi.single ab.2 (1 : ℝ)


def pfgsTetOrientedFaces {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) :
    List (Fin n × Fin n × Fin n) :=
  [(t.2.1, t.2.2.1, t.2.2.2), (t.1, t.2.2.2, t.2.2.1),
   (t.1, t.2.1, t.2.2.2), (t.1, t.2.2.1, t.2.1)]


noncomputable def pfgsOrientedBdryFaces (N : ZHCombMan3) :
    List (Fin N.n × Fin N.n × Fin N.n) :=
  (N.tets.flatMap pfgsTetOrientedFaces).filter
    (fun f => @decide (N.isBdryFace {f.1, f.2.1, f.2.2}) (Classical.propDecidable _))


noncomputable def pfgsAnchorVert {a b : ℕ}
    (π : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) (target : Fin b → ℝ) : Option (Fin a) :=
  (List.finRange a).find? (fun x => @decide (π (Pi.single x 1) = target) (Classical.propDecidable _))


noncomputable def pfgsEdgeChain (N_raw N_pos : ZHCombMan3)
    (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ))
    (r₁ r₂ : Fin N_raw.n) : List (Fin N_pos.n) :=
  (((List.finRange N_pos.n).filter (fun x =>
    @decide ((∃ f : Finset (Fin N_pos.n), N_pos.isBdryFace f ∧ x ∈ f) ∧
      π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂})
      (Classical.propDecidable _))).mergeSort
    (fun x y => @decide ((π_pos (Pi.single x 1)) r₂ ≤ (π_pos (Pi.single y 1)) r₂)
      (Classical.propDecidable _)))


noncomputable def pfgsSpliceNumVerts (K_f : ZHCombMan3) (u_f : Fin K_f.n → ℝ)
    (c_in_g c_in_b c_out_b c_out_g : ℝ) (n_pos : ℕ) : ℕ :=
  (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
  (kstCutEdges K_f u_f c_in_b).length +
  n_pos +
  (kstCutEdges K_f u_f c_out_b).length +
  (kstOrigVerts K_f u_f c_out_g).length


noncomputable def pfgsInOrigIn (K_f : ZHCombMan3) (u_f : Fin K_f.n → ℝ)
    (c_in_g c_in_b c_out_b c_out_g : ℝ) (n_pos : ℕ)
    (j : Fin (kstOrigVerts K_f (-u_f) (-c_in_g)).length) :
    Fin (pfgsSpliceNumVerts K_f u_f c_in_g c_in_b c_out_b c_out_g n_pos) :=
  ⟨j.val, by have := j.isLt; dsimp [pfgsSpliceNumVerts]; omega⟩


noncomputable def pfgsInGuardIn (K_f : ZHCombMan3) (u_f : Fin K_f.n → ℝ)
    (c_in_g c_in_b c_out_b c_out_g : ℝ) (n_pos : ℕ)
    (e : Fin (kstCutEdges K_f u_f c_in_b).length) :
    Fin (pfgsSpliceNumVerts K_f u_f c_in_g c_in_b c_out_b c_out_g n_pos) :=
  ⟨(kstOrigVerts K_f (-u_f) (-c_in_g)).length + e.val,
   by have := e.isLt; dsimp [pfgsSpliceNumVerts]; omega⟩


noncomputable def pfgsInNpos (K_f : ZHCombMan3) (u_f : Fin K_f.n → ℝ)
    (c_in_g c_in_b c_out_b c_out_g : ℝ) (n_pos : ℕ)
    (u : Fin n_pos) :
    Fin (pfgsSpliceNumVerts K_f u_f c_in_g c_in_b c_out_b c_out_g n_pos) :=
  ⟨(kstOrigVerts K_f (-u_f) (-c_in_g)).length +
   (kstCutEdges K_f u_f c_in_b).length + u.val,
   by have := u.isLt; dsimp [pfgsSpliceNumVerts]; omega⟩


noncomputable def pfgsInGuardOut (K_f : ZHCombMan3) (u_f : Fin K_f.n → ℝ)
    (c_in_g c_in_b c_out_b c_out_g : ℝ) (n_pos : ℕ)
    (e : Fin (kstCutEdges K_f u_f c_out_b).length) :
    Fin (pfgsSpliceNumVerts K_f u_f c_in_g c_in_b c_out_b c_out_g n_pos) :=
  ⟨(kstOrigVerts K_f (-u_f) (-c_in_g)).length +
   (kstCutEdges K_f u_f c_in_b).length + n_pos + e.val,
   by have := e.isLt; dsimp [pfgsSpliceNumVerts]; omega⟩


noncomputable def pfgsInOrigOut (K_f : ZHCombMan3) (u_f : Fin K_f.n → ℝ)
    (c_in_g c_in_b c_out_b c_out_g : ℝ) (n_pos : ℕ)
    (j : Fin (kstOrigVerts K_f u_f c_out_g).length) :
    Fin (pfgsSpliceNumVerts K_f u_f c_in_g c_in_b c_out_b c_out_g n_pos) :=
  ⟨(kstOrigVerts K_f (-u_f) (-c_in_g)).length +
   (kstCutEdges K_f u_f c_in_b).length + n_pos +
   (kstCutEdges K_f u_f c_out_b).length + j.val,
   by have := j.isLt; dsimp [pfgsSpliceNumVerts]; omega⟩


noncomputable def pfgsVertCarr (K_f N_raw N_pos : ZHCombMan3) (u_f : Fin K_f.n → ℝ)
    (c_in_g c_in_b c_out_b c_out_g : ℝ)
    (π_raw : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
    (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ))
    (z : Fin (pfgsSpliceNumVerts K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n)) :
    Fin K_f.n → ℝ :=
  let V_in := (kstOrigVerts K_f (-u_f) (-c_in_g)).length
  let E_in := (kstCutEdges K_f u_f c_in_b).length
  let E_out := (kstCutEdges K_f u_f c_out_b).length
  let V_out := (kstOrigVerts K_f u_f c_out_g).length
  if h1 : z.val < V_in then
    Pi.single ((kstOrigVerts K_f (-u_f) (-c_in_g))[z.val]'h1) (1 : ℝ)
  else if h2 : z.val < V_in + E_in then
    pfgsEdgeCutVec u_f c_in_g
      ((kstCutEdges K_f u_f c_in_b)[z.val - V_in]'(by omega))
  else if h3 : z.val < V_in + E_in + N_pos.n then
    π_raw (π_pos (Pi.single ⟨z.val - (V_in + E_in), by omega⟩ (1 : ℝ)))
  else if h4 : z.val < V_in + E_in + N_pos.n + E_out then
    pfgsEdgeCutVec u_f c_out_g
      ((kstCutEdges K_f u_f c_out_b)[z.val - (V_in + E_in + N_pos.n)]'(by omega))
  else
    have h5 : z.val - (V_in + E_in + N_pos.n + E_out) < V_out := by
      have hz := z.isLt; dsimp [pfgsSpliceNumVerts] at hz; omega
    Pi.single ((kstOrigVerts K_f u_f c_out_g)[z.val - (V_in + E_in + N_pos.n + E_out)]'h5) (1 : ℝ)


noncomputable def pfgsSpliceProj (K_f N_raw N_pos : ZHCombMan3) (u_f : Fin K_f.n → ℝ)
    (c_in_g c_in_b c_out_b c_out_g : ℝ)
    (π_raw : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
    (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ)) :
    (Fin (pfgsSpliceNumVerts K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n) → ℝ) →ₗ[ℝ]
      (Fin K_f.n → ℝ) :=
  Fintype.linearCombination ℝ (pfgsVertCarr K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos)


noncomputable def pfgsMapRinVert (K_f : ZHCombMan3) (u_f : Fin K_f.n → ℝ)
    (c_in_g c_in_b c_out_b c_out_g : ℝ) (n_pos : ℕ)
    (z : Fin (kstNumVerts K_f (-u_f) (-c_in_g))) :
    Option (Fin (pfgsSpliceNumVerts K_f u_f c_in_g c_in_b c_out_b c_out_g n_pos)) :=
  let cutRin := kstCutEdges K_f (-u_f) (-c_in_g)
  if h : z.val < cutRin.length then
    let ba := cutRin[z.val]'h
    (kstFindFin (kstCutEdges K_f u_f c_in_b) (ba.2, ba.1)).map
      (pfgsInGuardIn K_f u_f c_in_g c_in_b c_out_b c_out_g n_pos)
  else
    have h' : z.val - cutRin.length < (kstOrigVerts K_f (-u_f) (-c_in_g)).length := by
      have hz := z.isLt; dsimp [cutRin, kstNumVerts] at h hz ⊢; omega
    some (pfgsInOrigIn K_f u_f c_in_g c_in_b c_out_b c_out_g n_pos ⟨z.val - cutRin.length, h'⟩)


noncomputable def pfgsMapRoutVert (K_f : ZHCombMan3) (u_f : Fin K_f.n → ℝ)
    (c_in_g c_in_b c_out_b c_out_g : ℝ) (n_pos : ℕ)
    (z : Fin (kstNumVerts K_f u_f c_out_g)) :
    Option (Fin (pfgsSpliceNumVerts K_f u_f c_in_g c_in_b c_out_b c_out_g n_pos)) :=
  let cutRout := kstCutEdges K_f u_f c_out_g
  if h : z.val < cutRout.length then
    let ab := cutRout[z.val]'h
    (kstFindFin (kstCutEdges K_f u_f c_out_b) ab).map
      (pfgsInGuardOut K_f u_f c_in_g c_in_b c_out_b c_out_g n_pos)
  else
    have h' : z.val - cutRout.length < (kstOrigVerts K_f u_f c_out_g).length := by
      have hz := z.isLt; dsimp [cutRout, kstNumVerts] at h hz ⊢; omega
    some (pfgsInOrigOut K_f u_f c_in_g c_in_b c_out_b c_out_g n_pos ⟨z.val - cutRout.length, h'⟩)


def pfgsLiftTetOpt {a b : ℕ} (f : Fin a → Option (Fin b))
    (t : Fin a × Fin a × Fin a × Fin a) : List (Fin b × Fin b × Fin b × Fin b) :=
  match f t.1, f t.2.1, f t.2.2.1, f t.2.2.2 with
  | some y₀, some y₁, some y₂, some y₃ => [(y₀, y₁, y₂, y₃)]
  | _, _, _, _ => []


noncomputable def pfgsCollarTets {N_tot E : ℕ}
    (K_f N_raw N_pos : ZHCombMan3) (u_f : Fin K_f.n → ℝ) (c_b : ℝ)
    (π_raw : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
    (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ))
    (cutList : List (Fin K_f.n × Fin K_f.n))
    (hLen : cutList.length = E)
    (secTris : List ((Fin E × Fin E × Fin E) × Bool))
    (inGuard : Fin E → Fin N_tot)
    (inNpos : Fin N_pos.n → Fin N_tot)
    (isInner : Bool) : List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
  let bdryN := pfgsOrientedBdryFaces N_pos
  secTris.flatMap (fun ⟨⟨e₀, e₁, e₂⟩, posPar⟩ =>
    let ab₀ := cutList[e₀.val]'(by have := e₀.isLt; omega)
    let ab₁ := cutList[e₁.val]'(by have := e₁.isLt; omega)
    let ab₂ := cutList[e₂.val]'(by have := e₂.isLt; omega)
    match pfgsAnchorVert π_raw (pfgsEdgeCutVec u_f c_b ab₀),
          pfgsAnchorVert π_raw (pfgsEdgeCutVec u_f c_b ab₁),
          pfgsAnchorVert π_raw (pfgsEdgeCutVec u_f c_b ab₂) with
    | some r₀, some r₁, some r₂ =>
        let effPar := if isInner then posPar else !posPar
        let g₀ := inGuard e₀
        let g₁ := inGuard e₁
        let g₂ := inGuard e₂
        let tet31 :=
          match pfgsAnchorVert π_pos (Pi.single r₂ (1 : ℝ)) with
          | some u₂ => [kstOrientFix (g₀, g₁, g₂, inNpos u₂) effPar]
          | none => []
        let subTris := bdryN.filter (fun f =>
          @decide (π_pos (Pi.single f.1 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} ∧
                   π_pos (Pi.single f.2.1 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂} ∧
                   π_pos (Pi.single f.2.2 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂})
            (Classical.propDecidable _))
        let tets13 := subTris.map (fun f => (g₀, inNpos f.1, inNpos f.2.2, inNpos f.2.1))
        let ev := pfgsEdgeChain N_raw N_pos π_pos r₁ r₂
        let tets22 := (List.range (ev.length - 1)).filterMap (fun k =>
          if hk : k + 1 < ev.length then
            some (kstOrientFix (g₀, g₁, inNpos (ev[k + 1]'hk),
              inNpos (ev[k]'(Nat.lt_of_succ_lt hk))) effPar)
          else none)
        tet31 ++ tets22 ++ tets13
    | _, _, _ => [])


noncomputable def pfgsSpliceMan3 (K_f N_raw N_pos : ZHCombMan3) (u_f : Fin K_f.n → ℝ)
    (c_in_g c_in_b c_out_b c_out_g : ℝ)
    (π_raw : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
    (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ)) : ZHCombMan3 where
  n := pfgsSpliceNumVerts K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
  tets :=
    let N_tot := pfgsSpliceNumVerts K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
    let ι_N := pfgsInNpos K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
    ((kstCutMan K_f (-u_f) (-c_in_g)).tets.flatMap
      (pfgsLiftTetOpt (pfgsMapRinVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n))) ++
    (@pfgsCollarTets N_tot (kstCutEdges K_f u_f c_in_b).length
      K_f N_raw N_pos u_f c_in_b π_raw π_pos
      (kstCutEdges K_f u_f c_in_b) rfl (pfgsSecTris K_f u_f c_in_b)
      (pfgsInGuardIn K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n) ι_N true) ++
    (N_pos.tets.map (pbtcMapTet ι_N)) ++
    (@pfgsCollarTets N_tot (kstCutEdges K_f u_f c_out_b).length
      K_f N_raw N_pos u_f c_out_b π_raw π_pos
      (kstCutEdges K_f u_f c_out_b) rfl (pfgsSecTris K_f u_f c_out_b)
      (pfgsInGuardOut K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n) ι_N false) ++
    ((kstCutMan K_f u_f c_out_g).tets.flatMap
      (pfgsLiftTetOpt (pfgsMapRoutVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n)))


def PFGSKstCutSpec (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ) : Prop :=
  let M_cut := kstCutMan M u c
  let π_cut := kstIotaCarr M u c
  let E := (kstCutEdges M u c).length
  let sec := pfgsSecTris M u c
  IsFC1CombMan3 M_cut ∧
  Set.InjOn π_cut M_cut.carrier ∧
  π_cut '' M_cut.carrier = {w ∈ M.carrier | c ≤ pecsLinEval u w} ∧
  π_cut '' M_cut.bdryCarrier =
    {w ∈ M.bdryCarrier | c ≤ pecsLinEval u w} ∪
    {w ∈ M.carrier | pecsLinEval u w = c} ∧
  (∀ t' ∈ M_cut.tets, ∃ t ∈ M.tets,
    π_cut '' zhSimplexCarrier M_cut.n (zhTetFinset t') ⊆
      zhSimplexCarrier M.n (zhTetFinset t)) ∧
  (∀ tp ∈ sec, tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2) ∧
  (sec.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))).Nodup ∧
  (∀ e : Fin E, ∃ tp ∈ sec, e ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))) ∧
  (∀ s₂ ∈ surf2Edges E (sec.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))),
    (sec.filter (fun tp =>
      decide (s₂ ⊆ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))))).length = 2) ∧
  (∀ tp₁ ∈ sec, ∀ tp₂ ∈ sec, tp₁ ≠ tp₂ → ∀ x y : Fin E,
    ¬ (pbtcTriHasDirEdge (if tp₁.2 then (tp₁.1.1, tp₁.1.2.2, tp₁.1.2.1) else tp₁.1) x y = true ∧
       pbtcTriHasDirEdge (if tp₂.2 then (tp₂.1.1, tp₂.1.2.2, tp₂.1.2.1) else tp₂.1) x y = true)) ∧
  (∀ e : Fin E,
    let trisE := sec.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))
    let lkEdges := (trisE.filter (fun f => decide (e ∈ f))).map (fun f => f \ {e})
    let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
    IsSimpleGraphConn lkVerts lkEdges ∧
    ∀ q ∈ lkVerts, (lkEdges.filter (fun s => decide (q ∈ s))).length = 2) ∧
  (∀ f : Finset (Fin M_cut.n),
    M_cut.isBdryFace f →
      (∀ z ∈ f, kstIsCut M u c z = true) ∨
      ((∀ z ∈ f, kstIsCut M u c z = false) ∧
       ∃ f_M : Finset (Fin M.n), M.isBdryFace f_M ∧ (∀ v ∈ f_M, c < u v) ∧
         π_cut '' zhSimplexCarrier M_cut.n f = zhSimplexCarrier M.n f_M)) ∧
  (∀ f_M : Finset (Fin M.n), M.isBdryFace f_M → (∀ v ∈ f_M, c < u v) →
    ∃ f : Finset (Fin M_cut.n),
      M_cut.isBdryFace f ∧ (∀ z ∈ f, kstIsCut M u c z = false) ∧
      π_cut '' zhSimplexCarrier M_cut.n f = zhSimplexCarrier M.n f_M) ∧
  (∀ f : Finset (Fin M_cut.n),
    (M_cut.isBdryFace f ∧ ∀ z ∈ f, kstIsCut M u c z = true) ↔
      ∃ tp ∈ sec,
        let z₀ : Fin M_cut.n := ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt (Nat.le_add_right _ _)⟩
        let z₁ : Fin M_cut.n := ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt (Nat.le_add_right _ _)⟩
        let z₂ : Fin M_cut.n := ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt (Nat.le_add_right _ _)⟩
        f = ({z₀, z₁, z₂} : Finset (Fin M_cut.n)) ∧
        ∃! t' : Fin M_cut.n × Fin M_cut.n × Fin M_cut.n × Fin M_cut.n,
          t' ∈ M_cut.tets ∧ f ⊆ zhTetFinset t' ∧
          (if tp.2 then zhTetHasOrientedFace t' z₀ z₂ z₁ = true
           else zhTetHasOrientedFace t' z₀ z₁ z₂ = true))


def PFGSPosBdrySubdivSpec (N_raw N_pos : ZHCombMan3)
    (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ)) : Prop :=
  (∀ r : Fin N_raw.n, ∃! u : Fin N_pos.n, π_pos (Pi.single u 1) = Pi.single r 1) ∧
  (∀ u : Fin N_pos.n,
    Pi.single u (1 : ℝ) ∈ N_pos.bdryCarrier ↔ π_pos (Pi.single u 1) ∈ N_raw.bdryCarrier) ∧
  (∀ f' ∈ pfgsOrientedBdryFaces N_pos,
    ∃! F_r : Finset (Fin N_raw.n),
      N_raw.isBdryFace F_r ∧
      π_pos '' zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2} ⊆
        zhSimplexCarrier N_raw.n F_r) ∧
  (∀ (r₀ r₁ r₂ : Fin N_raw.n)
     (t_r : Fin N_raw.n × Fin N_raw.n × Fin N_raw.n × Fin N_raw.n),
    N_raw.isBdryFace {r₀, r₁, r₂} →
    t_r ∈ N_raw.tets →
    zhTetHasOrientedFace t_r r₀ r₁ r₂ = true →
    (zhSimplexCarrier N_raw.n {r₀, r₁, r₂} =
      ⋃ f' ∈ (pfgsOrientedBdryFaces N_pos).filter (fun f =>
        @decide (∀ x ∈ [f.1, f.2.1, f.2.2],
          π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂})
          (Classical.propDecidable _)),
        π_pos '' zhSimplexCarrier N_pos.n {f'.1, f'.2.1, f'.2.2}) ∧
    (∀ f' ∈ pfgsOrientedBdryFaces N_pos,
      (∀ x ∈ [f'.1, f'.2.1, f'.2.2],
        π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂}) →
      let q := fun x : Fin N_pos.n =>
        ((π_pos (Pi.single x 1)) r₁, (π_pos (Pi.single x 1)) r₂)
      0 < ((q f'.2.1).1 - (q f'.1).1) * ((q f'.2.2).2 - (q f'.1).2) -
          ((q f'.2.1).2 - (q f'.1).2) * ((q f'.2.2).1 - (q f'.1).1))) ∧
  (∀ (r₀ r₁ r₂ : Fin N_raw.n)
     (t_r : Fin N_raw.n × Fin N_raw.n × Fin N_raw.n × Fin N_raw.n),
    N_raw.isBdryFace {r₀, r₁, r₂} →
    t_r ∈ N_raw.tets →
    zhTetHasOrientedFace t_r r₀ r₁ r₂ = true →
    let ev := pfgsEdgeChain N_raw N_pos π_pos r₁ r₂
    2 ≤ ev.length ∧
    ev.Nodup ∧
    (∀ h0 : 0 < ev.length, π_pos (Pi.single (ev[0]'h0) 1) = Pi.single r₁ 1) ∧
    (∀ hm : ev.length - 1 < ev.length,
      π_pos (Pi.single (ev[ev.length - 1]'hm) 1) = Pi.single r₂ 1) ∧
    (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
      (π_pos (Pi.single (ev[k]'(Nat.lt_of_succ_lt hk)) 1)) r₂ <
        (π_pos (Pi.single (ev[k + 1]'hk) 1)) r₂) ∧
    (zhSimplexCarrier N_raw.n {r₁, r₂} =
      ⋃ k ∈ Finset.range (ev.length - 1),
        if hk : k + 1 < ev.length then
          π_pos '' zhSimplexCarrier N_pos.n
            {ev[k]'(Nat.lt_of_succ_lt hk), ev[k + 1]'hk}
        else ∅) ∧
    (∀ k : ℕ, ∀ hk : k + 1 < ev.length,
      ∃! f' : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n,
        f' ∈ (pfgsOrientedBdryFaces N_pos).filter (fun f =>
          @decide (∀ x ∈ [f.1, f.2.1, f.2.2],
            π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂})
            (Classical.propDecidable _)) ∧
        pbtcTriHasDirEdge f' (ev[k]'(Nat.lt_of_succ_lt hk)) (ev[k + 1]'hk) = true) ∧
    (∀ f' ∈ (pfgsOrientedBdryFaces N_pos).filter (fun f =>
        @decide (∀ x ∈ [f.1, f.2.1, f.2.2],
          π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₀, r₁, r₂})
          (Classical.propDecidable _)),
      ∀ x y : Fin N_pos.n,
        pbtcTriHasDirEdge f' x y = true →
        π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} →
        π_pos (Pi.single y 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂} →
        ∃ k : ℕ, ∃ hk : k + 1 < ev.length,
          x = ev[k]'(Nat.lt_of_succ_lt hk) ∧ y = ev[k + 1]'hk))


def PFGSValidFourLevelData (K_f N_raw : ZHCombMan3) (u_f : Fin K_f.n → ℝ)
    (c_in_g c_in_b c_out_b c_out_g : ℝ)
    (π_raw : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
    (B_in_raw B_out_raw : Set (Fin N_raw.n → ℝ)) : Prop :=
  IsFC1CombMan3 K_f ∧
  IsFC1CombMan3 N_raw ∧
  c_in_g < c_in_b ∧ c_in_b < c_out_b ∧ c_out_b < c_out_g ∧
  (∀ v : Fin K_f.n, u_f v < c_in_g ∨ c_in_b < u_f v) ∧
  (∀ v : Fin K_f.n, u_f v < c_out_b ∨ c_out_g < u_f v) ∧
  (∀ t ∈ K_f.tets, ¬ ((∃ v₁ ∈ zhTetFinset t, u_f v₁ < c_in_b) ∧
                       (∃ v₂ ∈ zhTetFinset t, c_out_b < u_f v₂))) ∧
  (∀ f : Finset (Fin K_f.n), K_f.isBdryFace f →
    ∀ t ∈ K_f.tets, (∃ v ∈ f, v ∈ zhTetFinset t) →
      ∀ x ∈ zhTetFinset t, u_f x < c_in_g) ∧
  (∃ w_low ∈ K_f.carrier, pecsLinEval u_f w_low < c_in_g) ∧
  (∃ w_mid ∈ K_f.carrier, c_in_b < pecsLinEval u_f w_mid ∧ pecsLinEval u_f w_mid < c_out_b) ∧
  (∃ w_top ∈ K_f.carrier, c_out_g < pecsLinEval u_f w_top) ∧
  PFGSKstCutSpec K_f (-u_f) (-c_in_g) ∧
  PFGSKstCutSpec K_f u_f c_in_b ∧
  PFGSKstCutSpec K_f u_f c_out_b ∧
  PFGSKstCutSpec K_f u_f c_out_g ∧
  (let M_inb := kstCutMan K_f u_f c_in_b
   let π_inb := kstIotaCarr K_f u_f c_in_b
   let u_inb : Fin M_inb.n → ℝ := fun z => pecsLinEval u_f (π_inb (Pi.single z 1))
   PFGSKstCutSpec M_inb (-u_inb) (-c_out_b) ∧
   ∃ hN : N_raw = kstCutMan M_inb (-u_inb) (-c_out_b),
     ∀ z : Fin N_raw.n,
       π_raw (Pi.single z 1) =
         π_inb (kstIotaCarr M_inb (-u_inb) (-c_out_b)
           (Pi.single (Fin.cast (congrArg ZHCombMan3.n hN) z) 1))) ∧
  Set.InjOn π_raw N_raw.carrier ∧
  π_raw '' N_raw.carrier =
    {w ∈ K_f.carrier | c_in_b ≤ pecsLinEval u_f w ∧ pecsLinEval u_f w ≤ c_out_b} ∧
  B_in_raw ∪ B_out_raw = N_raw.bdryCarrier ∧
  Disjoint B_in_raw B_out_raw ∧
  (∀ w ∈ B_in_raw, pecsLinEval u_f (π_raw w) = c_in_b) ∧
  (∀ w ∈ B_out_raw, pecsLinEval u_f (π_raw w) = c_out_b) ∧
  (∀ w ∈ N_raw.carrier \ N_raw.bdryCarrier,
    c_in_b < pecsLinEval u_f (π_raw w) ∧ pecsLinEval u_f (π_raw w) < c_out_b)

noncomputable def pecsBandCrossEdges (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_star ε_star : ℝ) :
    List (Fin M.n × Fin M.n) :=
  ((List.finRange M.n).flatMap fun a => (List.finRange M.n).map fun b => (a, b)).filter
    (fun ab => @decide
      (u ab.1 < c_star - 2 * ε_star ∧ c_star + 2 * ε_star < u ab.2 ∧
        ∃ t ∈ M.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t)
      (Classical.propDecidable _))


noncomputable def pecsBandNumVerts (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_star ε_star : ℝ) : ℕ :=
  5 * (pecsBandCrossEdges M u c_star ε_star).length + M.n


noncomputable def pecsBandCutFin (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_star ε_star : ℝ)
    (r : Fin (pecsBandCrossEdges M u c_star ε_star).length) (m : Fin 5) :
    Fin (pecsBandNumVerts M u c_star ε_star) :=
  ⟨5 * r.val + m.val, by dsimp [pecsBandNumVerts]; omega⟩


noncomputable def pecsBandOrigFin (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_star ε_star : ℝ)
    (v : Fin M.n) : Fin (pecsBandNumVerts M u c_star ε_star) :=
  ⟨5 * (pecsBandCrossEdges M u c_star ε_star).length + v.val, by dsimp [pecsBandNumVerts]; omega⟩


noncomputable def pecsBandEmitTets (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_star ε_star : ℝ)
    (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) :
    List (Fin (pecsBandNumVerts M u c_star ε_star) × Fin (pecsBandNumVerts M u c_star ε_star) ×
          Fin (pecsBandNumVerts M u c_star ε_star) × Fin (pecsBandNumVerts M u c_star ε_star)) :=
  let E := pecsBandCrossEdges M u c_star ε_star
  let C := pecsBandCutFin M u c_star ε_star
  let O := pecsBandOrigFin M u c_star ε_star
  let s := zhTetFinset t
  let A := (List.finRange M.n).filter
    (fun v => @decide (v ∈ s ∧ u v < c_star - 2 * ε_star) (Classical.propDecidable _))
  let Bp := (List.finRange M.n).filter
    (fun v => @decide (v ∈ s ∧ c_star + 2 * ε_star < u v) (Classical.propDecidable _))
  let rawPar := kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2
  match A, Bp with
  | [_, _, _, _], [] => [(O t.1, O t.2.1, O t.2.2.1, O t.2.2.2)]
  | [], [_, _, _, _] => [(O t.1, O t.2.1, O t.2.2.1, O t.2.2.2)]
  | [a₀], [b₀, b₁, b₂] =>
      let posPar := decide (rawPar = kstInvCount4 a₀.val b₀.val b₁.val b₂.val % 2)
      match kstFindFin E (a₀, b₀), kstFindFin E (a₀, b₁), kstFindFin E (a₀, b₂) with
      | some r₀, some r₁, some r₂ =>
          [kstOrientFix (O a₀, C r₀ 0, C r₁ 0, C r₂ 0) posPar] ++
          (List.finRange 4).flatMap (fun m =>
            let m0 : Fin 5 := ⟨m.val, by omega⟩
            let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
            kstPrism3 (C r₀ m0, C r₁ m0, C r₂ m0) (C r₀ m1, C r₁ m1, C r₂ m1) posPar) ++
          kstPrism3 (C r₀ 4, C r₁ 4, C r₂ 4) (O b₀, O b₁, O b₂) posPar
      | _, _, _ => []
  | [a₀, a₁, a₂], [b₀] =>
      let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val a₂.val b₀.val % 2)
      match kstFindFin E (a₀, b₀), kstFindFin E (a₁, b₀), kstFindFin E (a₂, b₀) with
      | some r₀, some r₁, some r₂ =>
          kstPrism3 (C r₀ 0, C r₁ 0, C r₂ 0) (O a₀, O a₁, O a₂) (!posPar) ++
          (List.finRange 4).flatMap (fun m =>
            let m0 : Fin 5 := ⟨m.val, by omega⟩
            let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
            kstPrism3 (C r₀ m0, C r₁ m0, C r₂ m0) (C r₀ m1, C r₁ m1, C r₂ m1) posPar) ++
          [kstOrientFix (C r₀ 4, C r₁ 4, C r₂ 4, O b₀) posPar]
      | _, _, _ => []
  | [a₀, a₁], [b₀, b₁] =>
      let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
      match kstFindFin E (a₀, b₀), kstFindFin E (a₀, b₁),
            kstFindFin E (a₁, b₀), kstFindFin E (a₁, b₁) with
      | some r₀₀, some r₀₁, some r₁₀, some r₁₁ =>
          kstPrism3 (C r₀₀ 0, C r₀₁ 0, O a₀) (C r₁₀ 0, C r₁₁ 0, O a₁) posPar ++
          (List.finRange 4).flatMap (fun m =>
            let m0 : Fin 5 := ⟨m.val, by omega⟩
            let m1 : Fin 5 := ⟨m.val + 1, by omega⟩
            kstPrism3 (C r₀₀ m0, C r₀₁ m0, C r₁₁ m0) (C r₀₀ m1, C r₀₁ m1, C r₁₁ m1) posPar ++
            kstPrism3 (C r₀₀ m0, C r₁₀ m0, C r₁₁ m0) (C r₀₀ m1, C r₁₀ m1, C r₁₁ m1) (!posPar)) ++
          kstPrism3 (C r₀₀ 4, C r₁₀ 4, O b₀) (C r₀₁ 4, C r₁₁ 4, O b₁) posPar
      | _, _, _, _ => []
  | _, _ => []


noncomputable def pecsBandMan (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_star ε_star : ℝ) : ZHCombMan3 where
  n := pecsBandNumVerts M u c_star ε_star
  tets := M.tets.flatMap (pecsBandEmitTets M u c_star ε_star)


noncomputable def pecsBandVertImg (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_star ε_star : ℝ)
    (z : Fin (pecsBandNumVerts M u c_star ε_star)) : Fin M.n → ℝ :=
  let E := pecsBandCrossEdges M u c_star ε_star
  if h : z.val < 5 * E.length then
    have hr : z.val / 5 < E.length := by omega
    let ab := E[z.val / 5]'hr
    let c_m : ℝ := c_star + (((z.val % 5 : ℕ) : ℝ) - 2) * ε_star
    ((u ab.2 - c_m) / (u ab.2 - u ab.1)) • (Pi.single ab.1 (1 : ℝ) : Fin M.n → ℝ) +
    ((c_m - u ab.1) / (u ab.2 - u ab.1)) • (Pi.single ab.2 (1 : ℝ) : Fin M.n → ℝ)
  else
    have hv : z.val - 5 * E.length < M.n := by
      have hge : 5 * (pecsBandCrossEdges M u c_star ε_star).length ≤ z.val := Nat.le_of_not_lt h
      have hz : z.val < 5 * (pecsBandCrossEdges M u c_star ε_star).length + M.n := z.isLt
      dsimp [E]
      omega
    (Pi.single ⟨z.val - 5 * E.length, hv⟩ (1 : ℝ) : Fin M.n → ℝ)


noncomputable def pecsBandProj (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_star ε_star : ℝ) :
    (Fin (pecsBandMan M u c_star ε_star).n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ) :=
  Fintype.linearCombination ℝ (pecsBandVertImg M u c_star ε_star)


noncomputable def pecsBandGlobalBic (M : ZHCombMan3) (u : Fin M.n → ℝ) (c_star ε_star : ℝ)
    {n_S : ℕ} (ι_S : Fin n_S → Fin (pecsBandMan M u c_star ε_star).n)
    (q : (Fin n_S → ℝ) × ℝ) : Fin (pecsBandMan M u c_star ε_star).n → ℝ :=
  let R := (pecsBandCrossEdges M u c_star ε_star).length
  let C := pecsBandCutFin M u c_star ε_star
  let z₀ := pbtcPushLinear ι_S q.1
  let γ : Fin R → ℝ := fun r => z₀ (C r 2)
  let tailSum : Fin R → ℝ := fun r => ∑ i ∈ Finset.univ.filter (fun i : Fin R => r < i), γ i
  (∑ r : Fin R, γ r • (Pi.single (C r 0) (1 : ℝ) : Fin (pecsBandMan M u c_star ε_star).n → ℝ)) +
  ∑ m : Fin 4, ∑ r : Fin R,
    (max (0 : ℝ) (min (γ r) (max 0 (min 1 (q.2 - ((m.val : ℝ) - 2))) - tailSum r))) •
      ((Pi.single (C r ⟨m.val + 1, by omega⟩) (1 : ℝ) : Fin (pecsBandMan M u c_star ε_star).n → ℝ) -
       (Pi.single (C r ⟨m.val, by omega⟩) (1 : ℝ) : Fin (pecsBandMan M u c_star ε_star).n → ℝ))

def PFGSFHalfLinkDisk (N : ℕ) (D₂ : List (Finset (Fin N))) : Prop :=
  IsSimpleGraphConn (surf2Verts N D₂) D₂ ∧
  (∀ w ∈ surf2Verts N D₂,
    let lkE := (D₂.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
    let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
    IsSimpleGraphConn lkV lkE) ∧
  ((surf2Verts N D₂).card : ℤ) - ((surf2Edges N D₂).card : ℤ) + (D₂.length : ℤ) = 1


def PFGSFCollarData {N_tot E : ℕ}
    (K_f N_raw N_pos : ZHCombMan3) (u_f : Fin K_f.n → ℝ) (c_b : ℝ)
    (π_raw : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
    (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ))
    (cutList : List (Fin K_f.n × Fin K_f.n))
    (hLen : cutList.length = E)
    (secTris : List ((Fin E × Fin E × Fin E) × Bool))
    (inGuard : Fin E → Fin N_tot)
    (inNpos : Fin N_pos.n → Fin N_tot)
    (isInner : Bool)
    (B_comp : Set (Fin N_raw.n → ℝ)) : Prop :=
  Function.Injective inGuard ∧
  Function.Injective inNpos ∧
  (∀ (e : Fin E) (u : Fin N_pos.n), inGuard e ≠ inNpos u) ∧
  (∀ tp ∈ secTris, tp.1.1 < tp.1.2.1 ∧ tp.1.2.1 < tp.1.2.2) ∧
  (secTris.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))).Nodup ∧
  (∀ e : Fin E, ∃ tp ∈ secTris, e ∈ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))) ∧
  (∀ s₂ ∈ surf2Edges E (secTris.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))),
    (secTris.filter (fun tp =>
      decide (s₂ ⊆ ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E))))).length = 2) ∧
  (∀ tp₁ ∈ secTris, ∀ tp₂ ∈ secTris, tp₁ ≠ tp₂ → ∀ x y : Fin E,
    ¬ (pbtcTriHasDirEdge (if tp₁.2 then (tp₁.1.1, tp₁.1.2.2, tp₁.1.2.1) else tp₁.1) x y = true ∧
       pbtcTriHasDirEdge (if tp₂.2 then (tp₂.1.1, tp₂.1.2.2, tp₂.1.2.1) else tp₂.1) x y = true)) ∧
  (∀ e : Fin E,
    let trisE := secTris.map (fun tp => ({tp.1.1, tp.1.2.1, tp.1.2.2} : Finset (Fin E)))
    let lkEdges := (trisE.filter (fun f => decide (e ∈ f))).map (fun f => f \ {e})
    let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
    IsSimpleGraphConn lkVerts lkEdges ∧
    ∀ q ∈ lkVerts, (lkEdges.filter (fun s => decide (q ∈ s))).length = 2) ∧
  B_comp ⊆ N_raw.bdryCarrier ∧
  (∀ F_r : Finset (Fin N_raw.n),
    N_raw.isBdryFace F_r →
    (zhSimplexCarrier N_raw.n F_r ⊆ B_comp ∨ Disjoint (zhSimplexCarrier N_raw.n F_r) B_comp)) ∧
  (∃ r_of : Fin E → Fin N_raw.n,
    Function.Injective r_of ∧
    (∀ e : Fin E,
      pfgsAnchorVert π_raw
        (pfgsEdgeCutVec u_f c_b (cutList[e.val]'(by have := e.isLt; omega))) = some (r_of e) ∧
      π_raw (Pi.single (r_of e) 1) =
        pfgsEdgeCutVec u_f c_b (cutList[e.val]'(by have := e.isLt; omega)) ∧
      Pi.single (r_of e) (1 : ℝ) ∈ B_comp) ∧
    (∀ tp ∈ secTris,
      let r₀ := r_of tp.1.1
      let r₁ := r_of tp.1.2.1
      let r₂ := r_of tp.1.2.2
      let effPar := if isInner then tp.2 else !tp.2
      N_raw.isBdryFace ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) ∧
      zhSimplexCarrier N_raw.n ({r₀, r₁, r₂} : Finset (Fin N_raw.n)) ⊆ B_comp ∧
      ∃ t_r ∈ N_raw.tets,
        if effPar then zhTetHasOrientedFace t_r r₀ r₂ r₁ = true
        else zhTetHasOrientedFace t_r r₀ r₁ r₂ = true) ∧
    (∀ F_r : Finset (Fin N_raw.n),
      N_raw.isBdryFace F_r →
      zhSimplexCarrier N_raw.n F_r ⊆ B_comp →
      ∃ tp ∈ secTris, F_r = ({r_of tp.1.1, r_of tp.1.2.1, r_of tp.1.2.2} : Finset (Fin N_raw.n))))
